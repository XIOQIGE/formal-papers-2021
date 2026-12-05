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

public import Papers.arxiv_2102_06014.Formulations
public import Papers.arxiv_2102_06014.LowRankExtended
public import Papers.arxiv_2102_06014.SimultaneousSources

/-!
# FWI Using Both Low-Rank Extended Sources and Simultaneous Sources

Formalizes the combined extended and simultaneous sources method (``) of Sagi
Buchatsky and Eran Treister, *Full waveform inversion using extended and simultaneous sources*
(`arXiv:2102.06014v2`), combining low-rank sparse extended sources (``)
with randomized simultaneous-source trace estimation (``):

1. **Combined objective (``)**: `phiLowRankExtSimSrc`, Frobenius and
   reduced-factor forms, transfer/residual decomposition, columnwise `fwiMisfit` bridge,
   zero-extension reductions to `phiReduced`, and recovery of `phiLowRankExtSrc` at
   `X = Real.sqrt (Fintype.card S) • (1 : Matrix S S ℝ)`.
2. **Joint Gram matrix, unbiasedness, and `1 / |p|` variance**: `combinedGram`, Hermitian symmetry
   and PSD, `phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst`, exact unbiasedness and `1 / |p|`
   variance bounds for Rademacher (`IsRademacherMatrix`) and real Gaussian
   (`IsRealGaussianMatrix`) probes `X`.
3. **Stateless `ZHat₂ = Z₂ * ofRealMat X` and optimality (L429–431)**:
   `phiLowRankExtSimSrcHat`, `zHat2ExactOpt`, quadratic completion and unique global minimizer
   `isGlobalMin_zHat2_iff_eq`, `phiLowRankExtSimSrc_ge_hat_opt`, left-inverse surjectivity
   (`∃ XLeft, XLeft * X = 1`), and full-column-rank optimality equivalence and existence for `Z₂`.
4. **Combined ALM monotonicity and cost scaling (L431–443)**: `Z₁` subproblem
   decomposition and minimizer existence, `combined_alm_step_le` over `ZHat₂` -> `Z₁` -> `ZHat₂`
   -> `m` updates at fixed `X`, and strict cost/memory reductions in `p = nEs`, `2 * nEs < nS`.
5. **Concrete `Fin 2` witnesses & L431 discrepancy**: `combined_rademacher_fin_two_witness`,
   `combined_degenerate_witness_fin_two`, and `line431_unscaled_z1_counterexample_fin_two`.

## Main declarations

* `Papers.arxiv_2102_06014.phiLowRankExtSimSrc`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_eq_frobenius`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_eq_reduced_factors`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_eq_transfer_residual`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_zero_left`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_zero_right`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_zero_zero`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_scaled_one_eq_phiLowRankExtSrc`.
* `Papers.arxiv_2102_06014.combinedGram`,
  `Papers.arxiv_2102_06014.combinedGram_isHermitian`,
  `Papers.arxiv_2102_06014.combinedGram_posSemidef`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst`,
  `Papers.arxiv_2102_06014.integral_phiLowRankExtSimSrc_rademacher`,
  `Papers.arxiv_2102_06014.integral_phiLowRankExtSimSrc_gaussian`,
  `Papers.arxiv_2102_06014.variance_phiLowRankExtSimSrc_rademacher`,
  `Papers.arxiv_2102_06014.variance_phiLowRankExtSimSrc_rademacher_le`,
  `Papers.arxiv_2102_06014.variance_phiLowRankExtSimSrc_gaussian`,
  `Papers.arxiv_2102_06014.variance_phiLowRankExtSimSrc_gaussian_le`.
* `Papers.arxiv_2102_06014.phiLowRankExtSimSrcHat`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_eq_hat`,
  `Papers.arxiv_2102_06014.zHat2ExactOpt`, `Papers.arxiv_2102_06014.isGlobalMin_zHat2_iff_eq`,
  `Papers.arxiv_2102_06014.phiLowRankExtSimSrc_ge_hat_opt`,
  `Papers.arxiv_2102_06014.surjective_mul_ofRealMat_of_exists_leftInverse`,
  `Papers.arxiv_2102_06014.isGlobalMin_z2_simSrc_iff_of_surjective`,
  `Papers.arxiv_2102_06014.exists_isGlobalMin_z2_simSrc_of_surjective`.
* `Papers.arxiv_2102_06014.combined_alm_step_le`,
  `Papers.arxiv_2102_06014.combined_balanced_cost_and_mem`.
* `Papers.arxiv_2102_06014.combined_rademacher_fin_two_witness`,
  `Papers.arxiv_2102_06014.combined_degenerate_witness_fin_two`,
  `Papers.arxiv_2102_06014.line431_unscaled_z1_counterexample_fin_two`.

## Source correspondence

* `main.tex` (``):
  - `` (L414–422): `phiLowRankExtSimSrc` and deterministic identities.
  - `` + ``: `combinedGram`, unbiasedness,
    and `1 / |p|` variance theorems.
  - Alternating minimization (L429–431, L666): `phiLowRankExtSimSrcHat`, `zHat2ExactOpt`,
    optimality equivalences, and `combined_alm_step_le`.
  - Computational costs (L433–443): `combined_balanced_cost_and_mem`.

## Formalization notes

* Line 431 of `main.tex` states that the `Z₁` subproblem in
  `` remains the same as `` with `Ẑ₂` and
  `R̂_j = R_j X` replacing `Z₂` and `R_j`. Because the misfit in ``
  (L418) carries a `1 / p` factor while `β₁ ‖Z₁‖₁` (L420) does not, the `Z₁` subproblem
  minimizes `(1 / p) * problemZ1Obj ... (p * β₁) Z₁ Ẑ₂`, with effective `ℓ₁` weight `p * β₁`
  rather than `β₁`; refuted for `p = 2` on non-degenerate `2 × 2` data in
  `Papers.arxiv_2102_06014.line431_unscaled_z1_counterexample_fin_two`.
-/

public section

namespace Papers.arxiv_2102_06014

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix

private lemma re_ofReal_mul_c (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma ofRealMat_smul_eq {m n : Type*} (c : ℝ) (A : Matrix m n ℝ) :
    ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by ext i j; simp

private lemma hutchinsonMatrixEst_add_mat {n k : Type*} [Fintype n] [Fintype k]
    (A B : Matrix n n ℂ) (W : Matrix n k ℝ) :
    hutchinsonMatrixEst (A + B) W = hutchinsonMatrixEst A W + hutchinsonMatrixEst B W := by
  rw [hutchinsonMatrixEst_def, hutchinsonMatrixEst_def, hutchinsonMatrixEst_def, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_add, mul_add]

private lemma hutchinsonMatrixEst_sum_mat {ι n k : Type*} [Fintype n] [Fintype k]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (W : Matrix n k ℝ) :
    hutchinsonMatrixEst (∑ i ∈ s, f i) W = ∑ i ∈ s, hutchinsonMatrixEst (f i) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hutchinsonMatrixEst_add_mat, ih]

private lemma hutchinsonMatrixEst_smul_mat {n k : Type*} [Fintype n] [Fintype k]
    (c : ℂ) (A : Matrix n n ℂ) (W : Matrix n k ℝ) :
    hutchinsonMatrixEst (c • A) W = c * hutchinsonMatrixEst A W := by
  rw [hutchinsonMatrixEst_def, hutchinsonMatrixEst_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]; ring

private lemma transfer_mul_sub_residual_mul {N M S nEs p : Type*} [Fintype N] [DecidableEq N]
    [Fintype nEs] [Fintype S] (L : Matrix N N ℂ) (ωj : ℝ) (P : Matrix N M ℝ)
    (Q : Matrix N S ℂ) (dObsJ : Matrix M S ℂ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) :
    (ofRealMat P)ᵀ * (helmholtzOp L ωj m)⁻¹ * (Q * ofRealMat X + Z₁ * ZHat₂) -
        dObsJ * ofRealMat X =
      fwiTransfer L ωj P m * Z₁ * ZHat₂ - fwiResidual L ωj P Q dObsJ m * ofRealMat X := by
  rw [fwiTransfer_def, fwiResidual_def, fwiTransfer_def]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-! ### 1. Combined Extended and Simultaneous Sources (``) -/

section CombinedObjective

variable {N M S F nEs p : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S]
  [Fintype F] [Fintype nEs] [DecidableEq nEs] [Fintype p]

/-- Combined low-rank extended-source and simultaneous-source FWI objective
(``): `p⁻¹ ∑ j, ‖(Pᵀ H(m, ω j)⁻¹ (Q + Z₁ Z₂) - D_j^{obs}) X‖²_{Σ_j⁻¹}
+ β₁ ‖Z₁‖₁ + (β₂ / (2p)) ‖Z₂ X‖_F² + α R m`. -/
def phiLowRankExtSimSrc (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ) : ℝ :=
  (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
      (((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) * ofRealMat X) +
    β₁ * complexEntryL1Norm Z₁ +
    (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m

theorem phiLowRankExtSimSrc_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          (((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) *
            ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form of `phiLowRankExtSimSrc` replacing `weightedMatNormSq 1 (Z₂ * ofRealMat X)`
with `‖Z₂ * ofRealMat X‖ ^ 2`. -/
theorem phiLowRankExtSimSrc_eq_frobenius (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          (((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) *
            ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * ‖Z₂ * ofRealMat X‖ ^ 2 + α * R m := by
  rw [phiLowRankExtSimSrc_def, weightedMatNormSq_one_eq_frobenius]

/-- Nonnegativity of `phiLowRankExtSimSrc` under PSD `SigmaInv j`, `0 ≤ β₁, β₂, α`, `0 ≤ R m`. -/
theorem phiLowRankExtSimSrc_nonneg (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) {β₁ β₂ α : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hα : 0 ≤ α)
    {R : (N → ℝ) → ℝ} {m : N → ℝ} (hR : 0 ≤ R m) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ) :
    0 ≤ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X := by
  rw [phiLowRankExtSimSrc_def]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (mul_nonneg hα hR)
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg (hS j) _)
  · exact mul_nonneg hβ₁ (complexEntryL1Norm_nonneg Z₁)
  · exact mul_nonneg (div_nonneg hβ₂ (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
      (weightedMatNormSq_nonneg Matrix.PosSemidef.one _)

/-- Reduced-factor form of `phiLowRankExtSimSrc`, distributing `ofRealMat X` across `Q`, `Z₂`,
and `dObs j`. -/
theorem phiLowRankExtSimSrc_eq_reduced_factors (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ *
            (Q * ofRealMat X + Z₁ * (Z₂ * ofRealMat X)) - dObs j * ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m := by
  have hterm (j : F) :
      ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) * ofRealMat X =
        (ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ *
          (Q * ofRealMat X + Z₁ * (Z₂ * ofRealMat X)) - dObs j * ofRealMat X := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [phiLowRankExtSimSrc_def]; simp_rw [hterm]

/-- Transfer/residual decomposition of `phiLowRankExtSimSrc` in terms of `fwiTransfer`,
`fwiResidual`, and `Z₂ * ofRealMat X`. -/
theorem phiLowRankExtSimSrc_eq_transfer_residual (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          (fwiTransfer L (ω j) P m * Z₁ * (Z₂ * ofRealMat X) -
            fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m := by
  rw [phiLowRankExtSimSrc_eq_reduced_factors]
  simp_rw [transfer_mul_sub_residual_mul L _ P Q _ m Z₁ (Z₂ * ofRealMat X) X]

private lemma mat_misfit_eq_fwiMisfit_cols {r : Type*} [Fintype r] (L : Matrix N N ℂ)
    (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ) (Q Z : Matrix N r ℂ)
    (dObs : F → Matrix M r ℂ) (m : N → ℝ) :
    ∑ j : F, weightedMatNormSq (SigmaInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z) - dObs j) =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col Z.col
        (fun k j ↦ (dObs j).col k) m := by
  rw [fwiMisfit_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedMatNormSq_eq_sum_cols]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fwiMisfitTerm_def, fwiState_def]; congr 1; ext i
  simp only [Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply]

/-- Exact columnwise bridge between `phiLowRankExtSimSrc` and `fwiMisfit`. -/
theorem phiLowRankExtSimSrc_eq_fwiMisfit (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
          (Q * ofRealMat X).col (Z₁ * (Z₂ * ofRealMat X)).col
          (fun k j ↦ (dObs j * ofRealMat X).col k) m +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m := by
  rw [phiLowRankExtSimSrc_eq_reduced_factors, mat_misfit_eq_fwiMisfit_cols]

/-- Reduction of `phiLowRankExtSimSrc` at `Z₁ = 0`. -/
@[simp, grind =]
theorem phiLowRankExtSimSrc_zero_left (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m 0 Z₂ X =
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
          (Q * ofRealMat X).col 0 (fun k j ↦ (dObs j * ofRealMat X).col k) m +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) + α * R m := by
  rw [phiLowRankExtSimSrc_eq_fwiMisfit, Matrix.zero_mul]
  have hcol : (0 : Matrix N p ℂ).col = 0 := by ext k i; simp
  rw [hcol, complexEntryL1Norm_zero, mul_zero, add_zero]

/-- Reduction of `phiLowRankExtSimSrc` at `Z₂ = 0`. -/
@[simp, grind =]
theorem phiLowRankExtSimSrc_zero_right (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ 0 X =
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
          (Q * ofRealMat X).col 0 (fun k j ↦ (dObs j * ofRealMat X).col k) m +
        β₁ * complexEntryL1Norm Z₁ + α * R m := by
  rw [phiLowRankExtSimSrc_eq_fwiMisfit, Matrix.zero_mul, Matrix.mul_zero]
  have hcol : (0 : Matrix N p ℂ).col = 0 := by ext k i; simp
  rw [hcol, weightedMatNormSq_zero (1 : Matrix nEs nEs ℂ), mul_zero, add_zero]

/-- Reduction of `phiLowRankExtSimSrc` at `Z₁ = 0`, `Z₂ = 0` to `phiReduced` on the
simultaneous-source data plus `α * R m`. -/
theorem phiLowRankExtSimSrc_zero_zero (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m
        (0 : Matrix N nEs ℂ) (0 : Matrix nEs S ℂ) X =
      (Fintype.card p : ℝ)⁻¹ * phiReduced L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
          (Q * ofRealMat X).col (fun k j ↦ (dObs j * ofRealMat X).col k) 0 R m + α * R m := by
  rw [phiLowRankExtSimSrc_zero_left, Matrix.zero_mul,
    weightedMatNormSq_zero (1 : Matrix nEs nEs ℂ), mul_zero, add_zero, phiReduced_def,
    zero_mul, add_zero]

/-- Exact recovery of `phiLowRankExtSrc` at `X = Real.sqrt (Fintype.card S) • 1` (`Nonempty S`).
-/
theorem phiLowRankExtSimSrc_scaled_one_eq_phiLowRankExtSrc [Nonempty S] [DecidableEq S]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂
        (Real.sqrt (Fintype.card S) • (1 : Matrix S S ℝ)) =
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ := by
  have hs_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnorm_sq : ‖((Real.sqrt (Fintype.card S) : ℝ) : ℂ)‖ ^ 2 = (Fintype.card S : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hX : ofRealMat (Real.sqrt (Fintype.card S) • (1 : Matrix S S ℝ)) =
      ((Real.sqrt (Fintype.card S) : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
    rw [ofRealMat_smul_eq, ofRealMat_one]
  rw [phiLowRankExtSimSrc_def, phiLowRankExtSrc_def, hX]
  simp_rw [Matrix.mul_smul, Matrix.mul_one, weightedMatNormSq_smul, hnorm_sq, ← Finset.mul_sum]
  have h1 : (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * ∑ j : F, weightedMatNormSq
      (SigmaInv j) ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j)) =
      ∑ j : F, weightedMatNormSq (SigmaInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) := by
    rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  have h2 : (β₂ / (2 * (Fintype.card S : ℝ))) * ((Fintype.card S : ℝ) * weightedMatNormSq 1 Z₂) =
      (β₂ / 2) * weightedMatNormSq 1 Z₂ := by field_simp [hs_ne]
  rw [h1, h2]

/-- At `Z₁ = 0`, `Z₂ = 0`, and `X = Real.sqrt (Fintype.card S) • 1` (`Nonempty S`),
`phiLowRankExtSimSrc` coincides with `phiReduced`. -/
theorem phiLowRankExtSimSrc_zero_zero_scaled_one [Nonempty S] [DecidableEq S]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m
        (0 : Matrix N nEs ℂ) (0 : Matrix nEs S ℂ)
        (Real.sqrt (Fintype.card S) • (1 : Matrix S S ℝ)) =
      phiReduced L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (fun s j ↦ (dObs j).col s) α R m := by
  rw [phiLowRankExtSimSrc_scaled_one_eq_phiLowRankExtSrc, phiLowRankExtSrc_zero_zero,
    phiReduced_def]

end CombinedObjective

/-! ### 2. Joint Gram Matrix, Unbiasedness, and `1 / |p|` Variance Bounds -/

section CombinedGramAndStochastic

variable {N M S F nEs p : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype F]
  [Fintype nEs]

/-- Joint Gram matrix `∑ j, E_jᴴ Σ_j⁻¹ E_j + (β₂ / 2) • (Z₂ᴴ Z₂)` governing the simultaneous-source
trace estimator of `phiLowRankExtSimSrc`, where
`E_j = fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m`. -/
def combinedGram (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : Matrix S S ℂ :=
  (∑ j : F, (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)ᴴ *
      SigmaInv j * (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)) +
    ((β₂ / 2 : ℝ) : ℂ) • (Z₂ᴴ * Z₂)

theorem combinedGram_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂ =
      (∑ j : F, (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)ᴴ *
          SigmaInv j *
          (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)) +
        ((β₂ / 2 : ℝ) : ℂ) • (Z₂ᴴ * Z₂) := by rfl

@[simp, grind =]
theorem combinedGram_apply (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) (s₁ s₂ : S) :
    combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂ s₁ s₂ =
      (∑ j : F, ((fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)ᴴ *
        SigmaInv j *
        (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)) s₁ s₂) +
        ((β₂ / 2 : ℝ) : ℂ) * (Z₂ᴴ * Z₂) s₁ s₂ := by
  simp [combinedGram_def, Matrix.sum_apply]

/-- Hermitian symmetry of `combinedGram` whenever each `SigmaInv j` is Hermitian. -/
theorem combinedGram_isHermitian (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) :
    (combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂).IsHermitian := by
  rw [combinedGram_def]
  have hZ₂ : (Z₂ᴴ * Z₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact Matrix.IsHermitian.add
    (isSelfAdjoint_sum Finset.univ fun j _ ↦ Matrix.isHermitian_conjTranspose_mul_mul _ (hS j))
    (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hZ₂)

/-- Positive semidefiniteness of `combinedGram` when each `SigmaInv j` is PSD and `0 ≤ β₂`. -/
theorem combinedGram_posSemidef [Finite S] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) :
    (combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂).PosSemidef := by
  have := Fintype.ofFinite S
  rw [combinedGram_def]
  have hsum : (∑ j : F,
      (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)ᴴ *
        SigmaInv j *
        (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ (hS j).conjTranspose_mul_mul_same _
  have hZ₂ : (((β₂ / 2 : ℝ) : ℂ) • (Z₂ᴴ * Z₂)).PosSemidef := by
    rw [show ((β₂ / 2 : ℝ) : ℂ) • (Z₂ᴴ * Z₂) = (β₂ / 2) • (Z₂ᴴ * Z₂) by
      ext i j; simp [Complex.real_smul]]
    exact (Matrix.posSemidef_conjTranspose_mul_self Z₂).smul (div_nonneg hβ₂ zero_le_two)
  exact hsum.add hZ₂

/-- Exact trace-estimator bridge: `phiLowRankExtSimSrc` equals the real part of the multi-vector
Hutchinson estimator of `combinedGram` plus `β₁ ‖Z₁‖₁ + α R m`. -/
theorem phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst [Fintype S] [DecidableEq nEs] [Fintype p]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      (hutchinsonMatrixEst (combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂) X).re +
        β₁ * complexEntryL1Norm Z₁ + α * R m := by
  let E : F → Matrix M S ℂ :=
    fun j ↦ fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m
  have hmis : (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
        (((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j) *
          ofRealMat X) =
      ∑ j : F, (hutchinsonMatrixEst ((E j)ᴴ * SigmaInv j * E j) X).re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hEj : (ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j = E j := by
      dsimp only [E]; rw [fwiTransfer_def, fwiResidual_def, fwiTransfer_def]
      simp only [Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]; abel
    rw [hEj, weightedMatNormSq_def, ofRealMat_def,
      avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  have hreg : (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 (Z₂ * ofRealMat X) =
      (hutchinsonMatrixEst (((β₂ / 2 : ℝ) : ℂ) • (Z₂ᴴ * Z₂)) X).re := by
    have h1 : Z₂ᴴ * Z₂ = Z₂ᴴ * (1 : Matrix nEs nEs ℂ) * Z₂ := by rw [Matrix.mul_one]
    rw [hutchinsonMatrixEst_smul_mat, re_ofReal_mul_c, h1,
      ← avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst Z₂ (1 : Matrix nEs nEs ℂ) X,
      ← weightedMatNormSq_def, ← ofRealMat_def]; ring
  rw [phiLowRankExtSimSrc_def, hmis, hreg, combinedGram_def, hutchinsonMatrixEst_add_mat,
    hutchinsonMatrixEst_sum_mat, Complex.add_re, Complex.re_sum]; ring

/-- Deterministic trace identity: `(combinedGram ...).trace.re + β₁ ‖Z₁‖₁ + α R m` reproduces
`phiLowRankExtSrc`. -/
theorem re_trace_combinedGram_add_eq_phiLowRankExtSrc [Fintype S] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ)
    (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    (combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂).trace.re +
        β₁ * complexEntryL1Norm Z₁ + α * R m =
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ := by
  rw [combinedGram_def, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_sum, re_ofReal_mul_c, phiLowRankExtSrc_eq_transfer_residual]
  simp_rw [← weightedMatNormSq_def]
  have hZ₂ : (Z₂ᴴ * Z₂).trace.re = weightedMatNormSq 1 Z₂ := by
    rw [weightedMatNormSq_def, Matrix.mul_one]
  rw [hZ₂]; ring

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype S] [DecidableEq nEs]
  [Fintype p]

private lemma aestronglyMeasurable_re_hutchinsonMatrixEst (A : Matrix S S ℂ)
    {X : Ω → Matrix S p ℝ} (hmeas : ∀ s k, AEMeasurable (fun ω' ↦ X ω' s k) μ) :
    AEStronglyMeasurable (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) μ := by
  have heq : (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) =
      fun ω' ↦ (Fintype.card p : ℝ)⁻¹ * ∑ k : p, ∑ s₁ : S, ∑ s₂ : S,
        (A s₁ s₂).re * X ω' s₁ k * X ω' s₂ k := by
    funext ω'; rw [re_hutchinsonMatrixEst_eq_avg]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ reQuadFormReal_eq_sum A (fun s ↦ X ω' s k)
  rw [heq]
  exact ((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun s₁ _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun s₂ _ ↦
      ((hmeas s₁ k).const_mul _).mul (hmeas s₂ k)).const_mul _).aestronglyMeasurable

private lemma integrable_re_hutchinsonMatrixEst_rademacher (A : Matrix S S ℂ)
    {X : Ω → Matrix S p ℝ} (hX : IsRademacherMatrix μ X) :
    Integrable (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) μ := by
  have heq : (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) = fun ω' ↦
      (Fintype.card p : ℝ)⁻¹ * ∑ k : p, Complex.re (complexQuadForm A (fun s ↦ X ω' s k)) := by
    funext ω'; rw [re_hutchinsonMatrixEst_eq_avg]; simp_rw [reQuadFormReal_def]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_complexQuadForm A (hX.col k).1 (fun s ↦ hX.integrable_entry s k)
      (fun s ↦ hX.integrable_entry_pow s k 2)).re).const_mul _

private lemma integrable_re_hutchinsonMatrixEst_gaussian (A : Matrix S S ℂ)
    {X : Ω → Matrix S p ℝ} (hX : IsRealGaussianMatrix μ X) :
    Integrable (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) μ := by
  have heq : (fun ω' ↦ (hutchinsonMatrixEst A (X ω')).re) = fun ω' ↦
      (Fintype.card p : ℝ)⁻¹ * ∑ k : p, Complex.re (complexQuadForm A (fun s ↦ X ω' s k)) := by
    funext ω'; rw [re_hutchinsonMatrixEst_eq_avg]; simp_rw [reQuadFormReal_def]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_complexQuadForm A (hX.col k).iIndepFun (hX.col k).integrable_entry
      (fun s ↦ (hX.col k).integrable_entry_pow s 2)).re).const_mul _

private lemma variance_phiLowRankExtSimSrc_eq_re [IsProbabilityMeasure μ] {L : Matrix N N ℂ}
    {ω : F → ℝ} {P : Matrix N M ℝ} {SigmaInv : F → Matrix M M ℂ} {Q : Matrix N S ℂ}
    {dObs : F → Matrix M S ℂ} {β₁ β₂ α : ℝ} {R : (N → ℝ) → ℝ} {m : N → ℝ}
    {Z₁ : Matrix N nEs ℂ} {Z₂ : Matrix nEs S ℂ} {X : Ω → Matrix S p ℝ}
    (hmeas : ∀ s k, AEMeasurable (fun ω' ↦ X ω' s k) μ) :
    variance (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) μ =
      variance (fun ω' ↦
        (hutchinsonMatrixEst (combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂) (X ω')).re) μ := by
  let G := combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂
  have hfun : (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) =
      fun ω' ↦ (hutchinsonMatrixEst G (X ω')).re + (β₁ * complexEntryL1Norm Z₁ + α * R m) := by
    funext ω'; rw [phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst]; ring
  rw [hfun, variance_add_const (aestronglyMeasurable_re_hutchinsonMatrixEst G hmeas)]

variable [Nonempty p]

/-- **Rademacher unbiasedness of `phiLowRankExtSimSrc`**: for any nonempty `p` and Rademacher
probing matrix `X`, `E[phiLowRankExtSimSrc ... (X ω)] = phiLowRankExtSrc ...`. -/
theorem integral_phiLowRankExtSimSrc_rademacher (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Ω → Matrix S p ℝ}
    (hX : IsRademacherMatrix μ X) :
    ∫ ω', phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω') ∂μ =
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let G := combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂
  have hfun : (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) =
      fun ω' ↦ (hutchinsonMatrixEst G (X ω')).re + (β₁ * complexEntryL1Norm Z₁ + α * R m) := by
    funext ω'; rw [phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst]; ring
  rw [hfun, integral_add (integrable_re_hutchinsonMatrixEst_rademacher G hX) (integrable_const _),
    integral_const, probReal_univ, one_smul,
    integral_re_hutchinsonMatrixEst_rademacher_eq_re_trace G hX, ← add_assoc,
    re_trace_combinedGram_add_eq_phiLowRankExtSrc]

/-- **Real Gaussian unbiasedness of `phiLowRankExtSimSrc`**: for any nonempty `p` and real
standard Gaussian probing matrix `X`, `E[phiLowRankExtSimSrc ... (X ω)] = phiLowRankExtSrc ...`.
-/
theorem integral_phiLowRankExtSimSrc_gaussian (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    {X : Ω → Matrix S p ℝ} (hX : IsRealGaussianMatrix μ X) :
    ∫ ω', phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω') ∂μ =
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let G := combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂
  have hfun : (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) =
      fun ω' ↦ (hutchinsonMatrixEst G (X ω')).re + (β₁ * complexEntryL1Norm Z₁ + α * R m) := by
    funext ω'; rw [phiLowRankExtSimSrc_eq_re_hutchinsonMatrixEst]; ring
  rw [hfun, integral_add (integrable_re_hutchinsonMatrixEst_gaussian G hX) (integrable_const _),
    integral_const, probReal_univ, one_smul,
    integral_re_hutchinsonMatrixEst_gaussian_eq_re_trace G hX, ← add_assoc,
    re_trace_combinedGram_add_eq_phiLowRankExtSrc]

/-- **Exact `1 / |p|` Rademacher variance of `phiLowRankExtSimSrc`** for Hermitian `SigmaInv j`. -/
theorem variance_phiLowRankExtSimSrc_rademacher [DecidableEq S] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Ω → Matrix S p ℝ}
    (hX : IsRademacherMatrix μ X) :
    variance (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) μ =
      (2 * ∑ s₁ : S, ∑ s₂ : S,
        ((combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂).map Complex.re).offDiagPart s₁ s₂ ^ 2) /
        Fintype.card p := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [variance_phiLowRankExtSimSrc_eq_re hX.aemeasurable_entry]
  exact variance_re_hutchinsonMatrixEst_rademacher
    (combinedGram_isHermitian L ω P hS Q dObs β₂ m Z₁ Z₂) hX

open scoped Matrix.Norms.Frobenius in
/-- **Rademacher Frobenius variance upper bound** for `phiLowRankExtSimSrc` (`≤ 2 ‖G‖_F² / |p|`).
-/
theorem variance_phiLowRankExtSimSrc_rademacher_le (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Ω → Matrix S p ℝ}
    (hX : IsRademacherMatrix μ X) :
    variance (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) μ ≤
      2 * ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 / Fintype.card p := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [variance_phiLowRankExtSimSrc_eq_re hX.aemeasurable_entry]
  exact variance_re_hutchinsonMatrixEst_rademacher_le
    (combinedGram_isHermitian L ω P hS Q dObs β₂ m Z₁ Z₂) hX

/-- **Exact `1 / |p|` Gaussian variance of `phiLowRankExtSimSrc`** for Hermitian `SigmaInv j`. -/
theorem variance_phiLowRankExtSimSrc_gaussian (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Ω → Matrix S p ℝ}
    (hX : IsRealGaussianMatrix μ X) :
    variance (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) μ =
      (2 * ∑ s₁ : S, ∑ s₂ : S,
        ((combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂) s₁ s₂).re ^ 2) / Fintype.card p := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [variance_phiLowRankExtSimSrc_eq_re hX.aemeasurable_entry]
  exact variance_re_hutchinsonMatrixEst_gaussian
    (combinedGram_isHermitian L ω P hS Q dObs β₂ m Z₁ Z₂) hX

open scoped Matrix.Norms.Frobenius in
/-- **Gaussian Frobenius variance upper bound** for `phiLowRankExtSimSrc` (`≤ 2 ‖G‖_F² / |p|`). -/
theorem variance_phiLowRankExtSimSrc_gaussian_le (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Ω → Matrix S p ℝ}
    (hX : IsRealGaussianMatrix μ X) :
    variance (fun ω' ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ (X ω')) μ ≤
      2 * ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 / Fintype.card p := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  rw [variance_phiLowRankExtSimSrc_eq_re hX.aemeasurable_entry]
  exact variance_re_hutchinsonMatrixEst_gaussian_le
    (combinedGram_isHermitian L ω P hS Q dObs β₂ m Z₁ Z₂) hX

end Stochastic

end CombinedGramAndStochastic

/-! ### 3. Stateless Reduced Variable `ZHat₂ = Z₂ * X` and Optimality -/

section StatelessZHat2

variable {N M S F nEs p : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S]
  [Fintype F] [Fintype nEs] [DecidableEq nEs]

/-- Stateless reduced objective (``, L429) in `ZHat₂ = Z₂ * ofRealMat X`. -/
def phiLowRankExtSimSrcHat [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ)
    (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) : ℝ :=
  (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
      ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q * ofRealMat X + Z₁ * ZHat₂) -
        dObs j * ofRealMat X) +
    β₁ * complexEntryL1Norm Z₁ +
    (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 ZHat₂ + α * R m

theorem phiLowRankExtSimSrcHat_def [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ ZHat₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q * ofRealMat X + Z₁ * ZHat₂) -
            dObs j * ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 ZHat₂ + α * R m := by rfl

/-- Reduction of `phiLowRankExtSimSrc` to `phiLowRankExtSimSrcHat` at `ZHat₂ = Z₂ * ofRealMat X`.
-/
theorem phiLowRankExtSimSrc_eq_hat [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ X =
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ (Z₂ * ofRealMat X) X := by
  rw [phiLowRankExtSimSrc_eq_reduced_factors, phiLowRankExtSimSrcHat_def]

/-- Exact bridge relating `phiLowRankExtSimSrcHat` to `phiLowRankExtSrc` on the `p`-column
reduced data `(Q * ofRealMat X, dObs j * ofRealMat X)`. -/
theorem phiLowRankExtSimSrcHat_eq_phiLowRankExtSrc [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ ZHat₂ X =
      (Fintype.card p : ℝ)⁻¹ * phiLowRankExtSrc L ω P SigmaInv (Q * ofRealMat X)
          (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 R m Z₁ ZHat₂ +
        β₁ * complexEntryL1Norm Z₁ + α * R m := by
  rw [phiLowRankExtSimSrcHat_def, phiLowRankExtSrc_def]; simp only [zero_mul, add_zero, mul_add]
  ring

/-- Transfer/residual decomposition of `phiLowRankExtSimSrcHat`. -/
theorem phiLowRankExtSimSrcHat_eq_transfer_residual [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ ZHat₂ X =
      (Fintype.card p : ℝ)⁻¹ * ∑ j : F, weightedMatNormSq (SigmaInv j)
          (fwiTransfer L (ω j) P m * Z₁ * ZHat₂ -
            fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 ZHat₂ + α * R m := by
  rw [phiLowRankExtSimSrcHat_def]; simp_rw [transfer_mul_sub_residual_mul L _ P Q _ m Z₁ ZHat₂ X]

/-- Closed-form stateless minimizer `Ẑ₂*` (``, L429–430) obtained via
`z2ExactOpt` with reduced residual `R̂_j = R_j * ofRealMat X`. -/
def zHat2ExactOpt (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (X : Matrix S p ℝ) : Matrix nEs p ℂ :=
  z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
    (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) β₂ Z₁

theorem zHat2ExactOpt_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₂ : ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (X : Matrix S p ℝ) :
    zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X =
      z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) β₂ Z₁ := by rfl

omit [Fintype M] in
private lemma fwiResidual_mul_ofRealMat (L : Matrix N N ℂ) (ωj : ℝ) (P : Matrix N M ℝ)
    (Q : Matrix N S ℂ) (dObsJ : Matrix M S ℂ) (m : N → ℝ) (X : Matrix S p ℝ) :
    fwiResidual L ωj P Q dObsJ m * ofRealMat X =
      fwiResidual L ωj P (Q * ofRealMat X) (dObsJ * ofRealMat X) m := by
  rw [fwiResidual_def, fwiResidual_def, Matrix.sub_mul, Matrix.mul_assoc]

/-- Exact quadratic completion identity for `phiLowRankExtSimSrcHat` around `zHat2ExactOpt`. -/
theorem phiLowRankExtSimSrcHat_sub_eq [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (Reg : (N → ℝ) → ℝ)
    (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ)
    (hunit : IsUnit (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X -
        phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁
          (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) X =
      (Fintype.card p : ℝ)⁻¹ *
        weightedMatNormSq (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)
          (ZHat₂ - zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) := by
  have hres : (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) =
      fun j ↦ fwiResidual L (ω j) P (Q * ofRealMat X) (dObs j * ofRealMat X) m :=
    funext fun j ↦ fwiResidual_mul_ofRealMat L (ω j) P Q (dObs j) m X
  rw [phiLowRankExtSimSrcHat_eq_phiLowRankExtSrc, phiLowRankExtSimSrcHat_eq_phiLowRankExtSrc,
    show ((Fintype.card p : ℝ)⁻¹ * phiLowRankExtSrc L ω P SigmaInv (Q * ofRealMat X)
        (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 Reg m Z₁ ZHat₂ +
        β₁ * complexEntryL1Norm Z₁ + α * Reg m) -
      ((Fintype.card p : ℝ)⁻¹ * phiLowRankExtSrc L ω P SigmaInv (Q * ofRealMat X)
        (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 Reg m Z₁
        (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) +
        β₁ * complexEntryL1Norm Z₁ + α * Reg m) =
      (Fintype.card p : ℝ)⁻¹ * (phiLowRankExtSrc L ω P SigmaInv (Q * ofRealMat X)
          (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 Reg m Z₁ ZHat₂ -
        phiLowRankExtSrc L ω P SigmaInv (Q * ofRealMat X)
          (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 Reg m Z₁
          (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X)) by ring,
    zHat2ExactOpt_def, hres, phiLowRankExtSrc_sub_eq_z2 L ω P hS (Q * ofRealMat X)
      (fun j ↦ dObs j * ofRealMat X) 0 β₂ 0 Reg m Z₁ ZHat₂ hunit]

/-- Unique global minimizer iff characterization for `ZHat₂` (`Nonempty p`, PSD `SigmaInv j`,
`0 < β₂`). -/
theorem isGlobalMin_zHat2_iff_eq [Fintype p] [Nonempty p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ)
    (X : Matrix S p ℝ) :
    IsMinOn (fun ZHat ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat X)
        Set.univ ZHat₂ ↔ ZHat₂ = zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X := by
  let T := fun j ↦ fwiTransfer L (ω j) P m
  let ZHatOpt := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X
  have hHerm : ∀ j, (SigmaInv j).IsHermitian := fun j ↦ (hS j).isHermitian
  have hPD := z2NormalMat_posDef T hS hβ₂ Z₁
  have hunit := isUnit_z2NormalMat T hS hβ₂ Z₁
  have hp_pos : (0 : ℝ) < (Fintype.card p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [isMinOn_univ_iff]; constructor
  · intro hmin
    have hle := hmin ZHatOpt
    have hdiff := phiLowRankExtSimSrcHat_sub_eq L ω P hHerm Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X hunit
    have hnn := weightedMatNormSq_nonneg hPD.posSemidef (ZHat₂ - ZHatOpt)
    have h0 : (Fintype.card p : ℝ)⁻¹ *
        weightedMatNormSq (z2NormalMat T SigmaInv β₂ Z₁) (ZHat₂ - ZHatOpt) ≤ 0 := by linarith
    have hw0 : weightedMatNormSq (z2NormalMat T SigmaInv β₂ Z₁) (ZHat₂ - ZHatOpt) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hp_pos) hnn
    exact sub_eq_zero.mp ((weightedMatNormSq_eq_zero_iff hPD (ZHat₂ - ZHatOpt)).mp hw0)
  · rintro rfl ZHat
    have hdiff := phiLowRankExtSimSrcHat_sub_eq L ω P hHerm Q dObs β₁ β₂ α Reg m Z₁ ZHat X hunit
    have hnn := mul_nonneg hp_pos.le (weightedMatNormSq_nonneg hPD.posSemidef (ZHat - ZHatOpt))
    linarith

/-- Global lower bound on `phiLowRankExtSimSrcHat` attained at `zHat2ExactOpt`. -/
theorem phiLowRankExtSimSrcHat_zHat2ExactOpt_le [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁
        (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) X ≤
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X := by
  have hres : (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) =
      fun j ↦ fwiResidual L (ω j) P (Q * ofRealMat X) (dObs j * ofRealMat X) m :=
    funext fun j ↦ fwiResidual_mul_ofRealMat L (ω j) P Q (dObs j) m X
  rw [phiLowRankExtSimSrcHat_eq_phiLowRankExtSrc, phiLowRankExtSimSrcHat_eq_phiLowRankExtSrc,
    zHat2ExactOpt_def, hres]
  have hle := phiLowRankExtSrc_z2ExactOpt_le L ω P hS (Q * ofRealMat X)
    (fun j ↦ dObs j * ofRealMat X) 0 hβ₂ 0 Reg m Z₁ ZHat₂
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card p)))
  linarith

/-- Global lower bound: for any `Z₂`, `phiLowRankExtSimSrc ... Z₁ Z₂ X` is bounded below by
`phiLowRankExtSimSrcHat ... Z₁ (zHat2ExactOpt ...) X`. -/
theorem phiLowRankExtSimSrc_ge_hat_opt [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁
        (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) X ≤
      phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ X := by
  rw [phiLowRankExtSimSrc_eq_hat]
  exact phiLowRankExtSimSrcHat_zHat2ExactOpt_le L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁
    (Z₂ * ofRealMat X) X

omit [Fintype N] [DecidableEq N] [Fintype M] [Fintype F] [Fintype nEs] [DecidableEq nEs] in
/-- Full-column-rank criterion: if `X : Matrix S p ℝ` admits a left inverse `XLeft : Matrix p S ℝ`
(`XLeft * X = 1`), then `Z₂ ↦ Z₂ * ofRealMat X` is surjective (right inverse
`ZHat ↦ ZHat * ofRealMat XLeft`). -/
theorem surjective_mul_ofRealMat_of_exists_leftInverse [Finite p] [DecidableEq p]
    {X : Matrix S p ℝ} (hleft : ∃ XLeft : Matrix p S ℝ, XLeft * X = 1) :
    Function.Surjective (fun Z₂ : Matrix nEs S ℂ ↦ Z₂ * ofRealMat X) := by
  have := Fintype.ofFinite p
  obtain ⟨XLeft, hX⟩ := hleft; intro ZHat; refine ⟨ZHat * ofRealMat XLeft, ?_⟩
  dsimp only; rw [Matrix.mul_assoc, ofRealMat_mul, hX, ofRealMat_one, Matrix.mul_one]

/-- Exact optimality equivalence for `Z₂` in `phiLowRankExtSimSrc` whenever
`Z₂ ↦ Z₂ * ofRealMat X` is surjective: `Z₂` minimizes `phiLowRankExtSimSrc ... Z X` iff
`Z₂ * ofRealMat X = zHat2ExactOpt ...`. -/
theorem isGlobalMin_z2_simSrc_iff_of_surjective [Fintype p] [Nonempty p] (L : Matrix N N ℂ)
    (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Matrix S p ℝ}
    (hsurj : Function.Surjective (fun Z : Matrix nEs S ℂ ↦ Z * ofRealMat X)) :
    IsMinOn (fun Z ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X)
        Set.univ Z₂ ↔
      Z₂ * ofRealMat X = zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X := by
  constructor
  · intro hmin
    obtain ⟨Z₂Opt, hZ₂Opt⟩ := hsurj (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X)
    dsimp only at hZ₂Opt
    have hle := isMinOn_univ_iff.mp hmin Z₂Opt
    rw [phiLowRankExtSimSrc_eq_hat, phiLowRankExtSimSrc_eq_hat, hZ₂Opt] at hle
    have hHerm : ∀ j, (SigmaInv j).IsHermitian := fun j ↦ (hS j).isHermitian
    have hPD := z2NormalMat_posDef (fun j ↦ fwiTransfer L (ω j) P m) hS hβ₂ Z₁
    have hunit := isUnit_z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) hS hβ₂ Z₁
    have hdiff := phiLowRankExtSimSrcHat_sub_eq L ω P hHerm Q dObs β₁ β₂ α Reg m Z₁
      (Z₂ * ofRealMat X) X hunit
    have hp_pos : (0 : ℝ) < (Fintype.card p : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hnn := weightedMatNormSq_nonneg hPD.posSemidef
      (Z₂ * ofRealMat X - zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X)
    have h0 : (Fintype.card p : ℝ)⁻¹ *
        weightedMatNormSq (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)
          (Z₂ * ofRealMat X - zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) ≤ 0 := by linarith
    have hw0 : weightedMatNormSq (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)
        (Z₂ * ofRealMat X - zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hp_pos) hnn
    exact sub_eq_zero.mp ((weightedMatNormSq_eq_zero_iff hPD _).mp hw0)
  · intro heq; refine isMinOn_univ_iff.mpr fun Z ↦ ?_
    rw [phiLowRankExtSimSrc_eq_hat, heq]
    exact phiLowRankExtSimSrc_ge_hat_opt L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁ Z X

/-- Exact optimality equivalence for `Z₂` in `phiLowRankExtSimSrc` under `XLeft * X = 1`. -/
theorem isGlobalMin_z2_simSrc_iff_of_exists_leftInverse [Fintype p] [DecidableEq p] [Nonempty p]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) {X : Matrix S p ℝ}
    (hleft : ∃ XLeft : Matrix p S ℝ, XLeft * X = 1) :
    IsMinOn (fun Z ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X)
        Set.univ Z₂ ↔
      Z₂ * ofRealMat X = zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X :=
  isGlobalMin_z2_simSrc_iff_of_surjective L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁ Z₂
    (surjective_mul_ofRealMat_of_exists_leftInverse hleft)

/-- Existence of a global minimizer `Z₂` of `phiLowRankExtSimSrc` whenever `Z₂ ↦ Z₂ * ofRealMat X`
is surjective. -/
theorem exists_isGlobalMin_z2_simSrc_of_surjective [Fintype p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) {X : Matrix S p ℝ}
    (hsurj : Function.Surjective (fun Z : Matrix nEs S ℂ ↦ Z * ofRealMat X)) :
    ∃ Z₂ : Matrix nEs S ℂ,
      IsMinOn (fun Z ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X)
        Set.univ Z₂ := by
  obtain ⟨Z₂, hZ₂⟩ := hsurj (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X)
  dsimp only at hZ₂; refine ⟨Z₂, isMinOn_univ_iff.mpr fun Z ↦ ?_⟩
  rw [phiLowRankExtSimSrc_eq_hat, hZ₂]
  exact phiLowRankExtSimSrc_ge_hat_opt L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁ Z X

/-- Existence of a global minimizer `Z₂` of `phiLowRankExtSimSrc` under `XLeft * X = 1`. -/
theorem exists_isGlobalMin_z2_simSrc_of_exists_leftInverse [Fintype p] [DecidableEq p]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) {X : Matrix S p ℝ} (hleft : ∃ XLeft : Matrix p S ℝ, XLeft * X = 1) :
    ∃ Z₂ : Matrix nEs S ℂ,
      IsMinOn (fun Z ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X)
        Set.univ Z₂ :=
  exists_isGlobalMin_z2_simSrc_of_surjective L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁
    (surjective_mul_ofRealMat_of_exists_leftInverse hleft)

end StatelessZHat2

/-! ### 4. Combined ALM Monotonicity and Balanced Cost Scaling -/

section ALMAndCosts

variable {N M S F nEs p : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S]
  [Fintype F] [Fintype nEs] [DecidableEq nEs] [Fintype p]

/-- Exact `Z₁` LASSO subproblem decomposition for `phiLowRankExtSimSrcHat` (for nonempty `p`,
effective `ℓ₁` weight is `(Fintype.card p : ℝ) * β₁`). -/
theorem phiLowRankExtSimSrcHat_eq_problemZ1Obj_add [Nonempty p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X =
      (Fintype.card p : ℝ)⁻¹ * problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X)
          ((Fintype.card p : ℝ) * β₁) Z₁ ZHat₂ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 ZHat₂ + α * Reg m := by
  have hp : (Fintype.card p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [phiLowRankExtSimSrcHat_eq_transfer_residual, problemZ1Obj_def, mul_add]
  have hterm : (Fintype.card p : ℝ)⁻¹ * (((Fintype.card p : ℝ) * β₁) * complexEntryL1Norm Z₁) =
      β₁ * complexEntryL1Norm Z₁ := by field_simp [hp]
  rw [hterm]

/-- Global minimizer existence for `Z₁` in `phiLowRankExtSimSrcHat` when `0 < β₁` and
`∀ j, (SigmaInv j).PosSemidef`. -/
theorem exists_isGlobalMin_phiLowRankExtSimSrcHat_z1 [Nonempty p] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ) :
    ∃ Z₁ : Matrix N nEs ℂ,
      IsMinOn (fun Z ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z ZHat₂ X)
        Set.univ Z₁ := by
  have hpβ : 0 < (Fintype.card p : ℝ) * β₁ := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hβ₁
  obtain ⟨Z₁, hZ₁⟩ := exists_isGlobalMin_problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) hS
    (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) hpβ ZHat₂
  refine ⟨Z₁, isMinOn_univ_iff.mpr fun Z ↦ ?_⟩
  rw [phiLowRankExtSimSrcHat_eq_problemZ1Obj_add, phiLowRankExtSimSrcHat_eq_problemZ1Obj_add]
  have hmul := mul_le_mul_of_nonneg_left (isMinOn_univ_iff.mp hZ₁ Z)
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card p)))
  linarith

/-- Columnwise `fwiMisfit` representation of `phiLowRankExtSimSrcHat`. -/
theorem phiLowRankExtSimSrcHat_eq_fwiMisfit (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ)
    (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (ZHat₂ : Matrix nEs p ℂ)
    (X : Matrix S p ℝ) :
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X =
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
          (Q * ofRealMat X).col (Z₁ * ZHat₂).col (fun k j ↦ (dObs j * ofRealMat X).col k) m +
        β₁ * complexEntryL1Norm Z₁ +
        (β₂ / (2 * (Fintype.card p : ℝ))) * weightedMatNormSq 1 ZHat₂ + α * Reg m := by
  rw [phiLowRankExtSimSrcHat_def, mat_misfit_eq_fwiMisfit_cols]

/-- **One-cycle monotonicity of combined alternating minimization (``,
L425–431)**: at fixed simultaneous-source matrix `X`, alternating `ZHat₂` -> `Z₁` -> `ZHat₂` -> `m`
updates is non-increasing in `phiLowRankExtSimSrcHat`. -/
theorem combined_alm_step_le [Nonempty p] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ)
    {m m' : N → ℝ} {Z₁ Z₁' : Matrix N nEs ℂ} (ZHat₂ : Matrix nEs p ℂ) (X : Matrix S p ℝ)
    (hZ₁ : problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X)
      ((Fintype.card p : ℝ) * β₁) Z₁' (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) ≤
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X)
        ((Fintype.card p : ℝ) * β₁) Z₁ (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X))
    (hm : (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
        (Q * ofRealMat X).col (Z₁' * zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X).col
        (fun k j ↦ (dObs j * ofRealMat X).col k) m' + α * Reg m' ≤
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
        (Q * ofRealMat X).col (Z₁' * zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X).col
        (fun k j ↦ (dObs j * ofRealMat X).col k) m + α * Reg m) :
    let ZHat₂' := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' ZHat₂' X ≤
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂ X := by
  let ZHat₂₁ := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X
  let ZHat₂' := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X
  have h1 := phiLowRankExtSimSrcHat_zHat2ExactOpt_le L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁ ZHat₂ X
  have h2 : phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁' ZHat₂₁ X ≤
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat₂₁ X := by
    rw [phiLowRankExtSimSrcHat_eq_problemZ1Obj_add, phiLowRankExtSimSrcHat_eq_problemZ1Obj_add]
    have hmul := mul_le_mul_of_nonneg_left hZ₁
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card p)))
    linarith
  have h3 := phiLowRankExtSimSrcHat_zHat2ExactOpt_le L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁' ZHat₂₁ X
  have h4 : phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' ZHat₂' X ≤
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁' ZHat₂' X := by
    rw [phiLowRankExtSimSrcHat_eq_fwiMisfit, phiLowRankExtSimSrcHat_eq_fwiMisfit]; linarith [hm]
  exact h4.trans (h3.trans (h2.trans h1))

/-- Combined ALM step monotonicity starting from `Z₂ : Matrix nEs S ℂ`. -/
theorem combined_alm_step_le_of_z2 [Nonempty p] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ)
    {m m' : N → ℝ} {Z₁ Z₁' : Matrix N nEs ℂ} (Z₂ : Matrix nEs S ℂ) (X : Matrix S p ℝ)
    (hZ₁ : problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X)
      ((Fintype.card p : ℝ) * β₁) Z₁' (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X) ≤
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X)
        ((Fintype.card p : ℝ) * β₁) Z₁ (zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X))
    (hm : (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
        (Q * ofRealMat X).col (Z₁' * zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X).col
        (fun k j ↦ (dObs j * ofRealMat X).col k) m' + α * Reg m' ≤
      (Fintype.card p : ℝ)⁻¹ * fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j)
        (Q * ofRealMat X).col (Z₁' * zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X).col
        (fun k j ↦ (dObs j * ofRealMat X).col k) m + α * Reg m) :
    let ZHat₂' := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁' X
    phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' ZHat₂' X ≤
      phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ X := by
  rw [phiLowRankExtSimSrc_eq_hat]
  exact combined_alm_step_le L ω P hS Q dObs β₁ hβ₂ α Reg (Z₂ * ofRealMat X) X hZ₁ hm

omit [Fintype N] [DecidableEq N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
  [DecidableEq nEs] [Fintype p] in
/-- **Balanced combined cost and memory advantage (``, L431–443)**:
when `p = nEs`, `2 * nEs < nS`, `irlsIter ≤ cgIter`, and `0 < nf, cgIter, meshN, linSolve`, both
the joint `Z₁ + GN-SS` solve cost and `GN-SS` memory footprint are strictly below standard
full-source Gauss–Newton (`costGN`, `memGN`). -/
theorem combined_balanced_cost_and_mem {nf irlsIter cgIter nS nEs p meshN : ℕ} (hp : p = nEs)
    (hnf : 0 < nf) (hcg : 0 < cgIter) (hIter : irlsIter ≤ cgIter) (hEs : 2 * nEs < nS)
    (hN : 0 < meshN) (linSetup memSetup : ℝ) {linSolve : ℝ} (hSolve : 0 < linSolve) :
    costZ1ES nf irlsIter nEs linSolve + costGNSS nf cgIter p linSetup linSolve <
        costGN nf cgIter nS linSetup linSolve ∧
      memGNSS nf p meshN memSetup < memGN nf nS meshN memSetup := by
  subst hp
  have hBound : (irlsIter + cgIter) * p < cgIter * nS :=
    calc (irlsIter + cgIter) * p ≤ (cgIter + cgIter) * p :=
          Nat.mul_le_mul_right p (Nat.add_le_add_right hIter cgIter)
      _ = cgIter * (2 * p) := by ring
      _ < cgIter * nS := Nat.mul_lt_mul_of_pos_left hEs hcg
  exact ⟨costZ1ES_add_costGNSS_lt_costGN hnf hBound linSetup hSolve,
    memGNSS_lt_memGN hnf (by omega) hN memSetup⟩

omit [Fintype N] [DecidableEq N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
  [DecidableEq nEs] [Fintype p] in
/-- Balanced proportionality: when `p = nEs` and `irlsIter ≤ cgIter` (with nonnegative setup/solve
costs), the `Z₁` IRLS–CG solve cost is at most the simultaneous-source `GN-SS` cost. -/
theorem combined_balanced_costZ1ES_le_costGNSS (nf : ℕ) {irlsIter cgIter nEs p : ℕ}
    (hp : p = nEs) (hIter : irlsIter ≤ cgIter) {linSetup linSolve : ℝ}
    (hSetup : 0 ≤ linSetup) (hSolve : 0 ≤ linSolve) :
    costZ1ES nf irlsIter nEs linSolve ≤ costGNSS nf cgIter p linSetup linSolve := by
  subst hp; rw [costZ1ES_def, costGNSS_def]
  have hIterR : (irlsIter : ℝ) ≤ cgIter := by exact_mod_cast hIter
  have hmul : (irlsIter : ℝ) * 2 * p * linSolve ≤ cgIter * 2 * p * linSolve := by gcongr
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg nf)

end ALMAndCosts

/-! ### 5. Concrete `Fin 2` Witnesses and L431 Discrepancy Counterexample -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma fin_two_transfer_residual :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let HInv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ)
    fwiTransfer L 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) m = HInv ∧
      fwiResidual L 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 m =
        -HInv := by
  intro L m HInv
  have hmul : helmholtzOp L 1 m * HInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, m, HInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hInv : (helmholtzOp L 1 m)⁻¹ = HInv := Matrix.inv_eq_right_inv hmul
  have hT : fwiTransfer L 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) m = HInv := by
    rw [fwiTransfer_def, hInv]; simp [ofRealMat_one, Matrix.transpose_one]
  exact ⟨hT, by rw [fwiResidual_def, zero_sub, hT, Matrix.mul_one]⟩

private lemma fin_two_hadamard_leftInv :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
    ((1 / 2 : ℝ) • X₀) * X₀ = 1 := by
  intro X₀; ext i j; fin_cases i <;> fin_cases j <;>
    simp [X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- **Positive `Fin 2` witness**: on `Ω = Fin 2 × Fin 2 → ℝ` (`p = 2` Rademacher probes,
low-rank `nEs = 1 < 2`), `phiLowRankExtSimSrc` is an exact unbiased estimator of
`phiLowRankExtSrc`, satisfies `0 < Var ≤ ‖combinedGram‖_F^2 < 2 ‖combinedGram‖_F^2`, and at
`X₀ = [[1, 1], [1, -1]]` attains its unique stateless minimizer `zHat2ExactOpt` and realizes a
global `Z₂` minimizer for `phiLowRankExtSimSrc`. -/
theorem combined_rademacher_fin_two_witness :
    let Ω := Fin 2 × Fin 2 → ℝ
    let μ : Measure Ω := Measure.pi fun _ : Fin 2 × Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let X : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1; let dObs : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let m : Fin 2 → ℝ := fun _ ↦ 1; let β₁ : ℝ := 1; let β₂ : ℝ := 100; let α : ℝ := 1
    let Reg : (Fin 2 → ℝ) → ℝ := fun m' ↦ (1 / 2 : ℝ) * (m' ⬝ᵥ m')
    let Z₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Z₂ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let ZHat₂Opt := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X₀
    let Z₂Opt := ZHat₂Opt * ofRealMat ((1 / 2 : ℝ) • X₀)
    Nontrivial Ω ∧ IsRademacherMatrix μ X ∧
      (∫ ω', phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω') ∂μ =
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂) ∧
      0 < variance (fun ω' ↦
        phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ ∧
      variance (fun ω' ↦
          phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ ≤
        ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 ∧
      variance (fun ω' ↦
          phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ <
        2 * ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 ∧
      IsMinOn (fun ZHat ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat X₀)
        Set.univ ZHat₂Opt ∧
      (∀ ZHat, IsMinOn
        (fun Z ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X₀)
        Set.univ ZHat → ZHat = ZHat₂Opt) ∧
      IsMinOn (fun Z ↦ phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X₀)
        Set.univ Z₂Opt := by
  intro Ω μ X L ω P SigmaInv Q dObs m β₁ β₂ α Reg Z₁ Z₂ X₀ ZHat₂Opt Z₂Opt
  have hX : IsRademacherMatrix μ X := isRademacherMatrix_pi
  have hunb := integral_phiLowRankExtSimSrc_rademacher L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ hX
  have hvar_eq := variance_phiLowRankExtSimSrc_rademacher L ω P
    (fun _ ↦ Matrix.isHermitian_one) Q dObs β₁ β₂ α Reg m Z₁ Z₂ hX
  have hvar_le : variance (fun ω' ↦
      phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ ≤
      ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 := by
    have hle := variance_phiLowRankExtSimSrc_rademacher_le L ω P
      (fun _ ↦ Matrix.isHermitian_one) Q dObs β₁ β₂ α Reg m Z₁ Z₂ hX
    rw [Fintype.card_fin] at hle; exact hle.trans_eq (by ring)
  obtain ⟨hT0, hR0⟩ := fin_two_transfer_residual
  have hG01 : ((combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂) 0 1).re = 11 / 32 := by
    simp only [combinedGram_apply, Fin.sum_univ_one]
    dsimp only [L, ω, P, SigmaInv, Q, dObs, m, β₂, Z₁, Z₂]
    simp only [Pi.zero_apply]
    rw [hT0, hR0]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hvar_pos : 0 < variance (fun ω' ↦
      phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ := by
    rw [hvar_eq]; refine div_pos (mul_pos zero_lt_two ?_) (by norm_num)
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨1, Finset.mem_univ 1, ?_⟩⟩
    rw [Matrix.offDiagPart_apply_of_ne _ (by decide : (0 : Fin 2) ≠ 1), Matrix.map_apply, hG01]
    norm_num
  have hvar_strict : variance (fun ω' ↦
      phiLowRankExtSimSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ (X ω')) μ <
      2 * ‖combinedGram L ω P SigmaInv Q dObs β₂ m Z₁ Z₂‖ ^ 2 :=
    lt_of_le_of_lt hvar_le (lt_mul_of_one_lt_left (lt_of_lt_of_le hvar_pos hvar_le) one_lt_two)
  have hHat_min := (isGlobalMin_zHat2_iff_eq L ω P (fun _ ↦ Matrix.PosSemidef.one) Q dObs β₁
    (by norm_num) α Reg m Z₁ ZHat₂Opt X₀).mpr rfl
  have hHat_uniq : ∀ ZHat,
      IsMinOn (fun Z ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z X₀)
        Set.univ ZHat → ZHat = ZHat₂Opt :=
    fun ZHat hZ ↦ (isGlobalMin_zHat2_iff_eq L ω P (fun _ ↦ Matrix.PosSemidef.one) Q dObs β₁
      (by norm_num) α Reg m Z₁ ZHat X₀).mp hZ
  have hZ₂Opt_mul : Z₂Opt * ofRealMat X₀ = ZHat₂Opt := by
    dsimp only [Z₂Opt]
    rw [Matrix.mul_assoc, ofRealMat_mul, fin_two_hadamard_leftInv, ofRealMat_one, Matrix.mul_one]
  have hZ₂Opt_min := (isGlobalMin_z2_simSrc_iff_of_exists_leftInverse L ω P
    (fun _ ↦ Matrix.PosSemidef.one) Q dObs β₁ (by norm_num) α Reg m Z₁ Z₂Opt
    ⟨(1 / 2 : ℝ) • X₀, fin_two_hadamard_leftInv⟩).mpr hZ₂Opt_mul
  exact ⟨inferInstance, hX, hunb, hvar_pos, hvar_le, hvar_strict, hHat_min, hHat_uniq, hZ₂Opt_min⟩

/-- **Negative `Fin 2` witness**: (a) when `X₁ = 1` and `zHat2ExactOpt ≠ 0`, `0` fails to minimize
`phiLowRankExtSimSrcHat`; (b) at `X = 0`, `Z₂ ↦ Z₂ * ofRealMat 0` is not surjective
(`Z₂ * ofRealMat 0 = 1` has no solution); and (c) for `n_s = 1 < p = 2`, `X₂ = [1, 0]` satisfies
`X₂ * XRight = 1` yet `Z₂ ↦ Z₂ * ofRealMat X₂` is still not surjective. -/
theorem combined_degenerate_witness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1; let dObs : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let m : Fin 2 → ℝ := fun _ ↦ 1; let β₁ : ℝ := 1; let β₂ : ℝ := 2; let α : ℝ := 0
    let Reg : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let Z₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let XRight : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X₁ ≠ 0 ∧
      ¬ IsMinOn (fun ZHat ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat X₁)
        Set.univ 0 ∧
      ¬ (∃ Z₂ : Matrix (Fin 2) (Fin 2) ℂ,
          Z₂ * ofRealMat (0 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ Function.Surjective (fun Z₂ : Matrix (Fin 2) (Fin 2) ℂ ↦
          Z₂ * ofRealMat (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      X₂ * XRight = 1 ∧
      ¬ (∃ Z₂ : Matrix (Fin 2) (Fin 1) ℂ, Z₂ * ofRealMat X₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ Function.Surjective (fun Z₂ : Matrix (Fin 2) (Fin 1) ℂ ↦ Z₂ * ofRealMat X₂) := by
  intro L ω P SigmaInv Q dObs m β₁ β₂ α Reg Z₁ X₁ X₂ XRight
  obtain ⟨hT0, hR0⟩ := fin_two_transfer_residual
  have hOpt_ne : zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁ X₁ ≠ 0 := by
    intro h0
    have hmul := z2NormalMat_mul_z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X₁) β₂ Z₁
      (isUnit_z2NormalMat _ (fun _ ↦ Matrix.PosSemidef.one) (by norm_num) Z₁)
    rw [← zHat2ExactOpt_def, h0, Matrix.mul_zero] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.zero_apply, z2Rhs_def, Fin.sum_univ_one] at h00
    dsimp only [L, ω, P, SigmaInv, Q, dObs, m, Z₁, X₁] at h00
    simp only [Pi.zero_apply] at h00
    rw [hT0, hR0] at h00
    simp only [ofRealMat_one, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.neg_apply, Matrix.of_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hnot_min : ¬ IsMinOn (fun ZHat ↦
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ ZHat X₁) Set.univ 0 := by
    rw [isGlobalMin_zHat2_iff_eq L ω P (fun _ ↦ Matrix.PosSemidef.one) Q dObs β₁
      (by norm_num) α Reg m Z₁ 0 X₁]
    exact hOpt_ne.symm
  have hzero_no : ¬ ∃ Z₂ : Matrix (Fin 2) (Fin 2) ℂ,
      Z₂ * ofRealMat (0 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨Z₂, hZ₂⟩; have hof0 : ofRealMat (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext i j; simp
    rw [hof0, Matrix.mul_zero] at hZ₂; have h00 := congrFun (congrFun hZ₂ 0) 0; simp at h00
  have hXRight : X₂ * XRight = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [X₂, XRight, Matrix.mul_apply]
  have hX₂_no : ¬ ∃ Z₂ : Matrix (Fin 2) (Fin 1) ℂ,
      Z₂ * ofRealMat X₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨Z₂, hZ₂⟩; have h11 := congrFun (congrFun hZ₂ 1) 1; simp [X₂, Matrix.mul_apply] at h11
  exact ⟨hOpt_ne, hnot_min, hzero_no, fun hs ↦ hzero_no (hs 1), hXRight, hX₂_no,
    fun hs ↦ hX₂_no (hs 1)⟩

/-- **Discrepancy counterexample for line 431** satisfying all standing hypotheses (`0 < m`,
`0 < α`, `0 < β₁`, `0 < β₂`, `β₂ = 100 * β₁`, `n_es = 1 < n_s = 2`, non-diagonal discrete
Laplacian `L`, `Q = 1 ≠ 0`, Rademacher probe `X`, and exact stateless iterate
`ZHat₂ = zHat2ExactOpt ... Z₁Prev X = [[2, 0]]`): solving literal unscaled `problemZ1Obj`
(`+ β₁ ‖Z₁‖₁` without the `p = 2` scaling factor) yields `Z₁Lit = [[201/2], [201/2]]` (achieving
`phiLowRankExtSimSrcHat` value `1209/4`), whereas `Z₁Opt = [[100], [100]]` achieves
`302 = 1208/4 < 1209/4`. -/
theorem line431_unscaled_z1_counterexample_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let HInv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ)
    let dObs : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ HInv + Matrix.of fun _ _ ↦ (101 / 2 : ℂ)
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let β₁ : ℝ := 1
    let β₂ : ℝ := 100
    let α : ℝ := 1
    let Reg : (Fin 2 → ℝ) → ℝ := fun m' ↦ (1 / 2 : ℝ) * (m' ⬝ᵥ m')
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let Z₁Prev : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let ZHat₂ : Matrix (Fin 1) (Fin 2) ℂ := zHat2ExactOpt L ω P SigmaInv Q dObs β₂ m Z₁Prev X
    let Z₁Opt : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((100 : ℝ) : ℂ)
    let Z₁Lit : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((201 / 2 : ℝ) : ℂ)
    (∀ i, 0 < m i) ∧ 0 < α ∧ 0 < β₁ ∧ 0 < β₂ ∧ β₂ = 100 * β₁ ∧
      Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      IsMinOn (fun Z ↦ problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) β₁ Z ZHat₂)
        Set.univ Z₁Lit ∧
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Opt ZHat₂ X = (302 : ℝ) ∧
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Lit ZHat₂ X = (1209 / 4 : ℝ) ∧
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Opt ZHat₂ X <
        phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Lit ZHat₂ X ∧
      ¬ IsMinOn (fun Z ↦ phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z ZHat₂ X)
        Set.univ Z₁Lit := by
  intro L ω P SigmaInv Q HInv dObs m β₁ β₂ α Reg X Z₁Prev ZHat₂ Z₁Opt Z₁Lit
  obtain ⟨hT0, _⟩ := fin_two_transfer_residual
  have hT_eq : fwiTransfer L (ω 0) P m = HInv := hT0
  have hR_eq : fwiResidual L (ω 0) P Q (dObs 0) m = Matrix.of fun _ _ ↦ (101 / 2 : ℂ) := by
    rw [fwiResidual_def, hT_eq, show Q = 1 from rfl, Matrix.mul_one, show dObs 0 =
      HInv + Matrix.of fun _ _ ↦ (101 / 2 : ℂ) from rfl, add_sub_cancel_left]
  have hResHat : fwiResidual L (ω 0) P Q (dObs 0) m * ofRealMat X =
      Matrix.of fun _ j ↦ if j = 0 then (101 : ℂ) else 0 := by
    rw [hR_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hTZ : fwiTransfer L (ω 0) P m * Z₁Prev = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
    rw [hT_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [HInv, Z₁Prev, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hZHat₂ : ZHat₂ = Matrix.of fun _ j ↦ if j = 0 then (2 : ℂ) else 0 := by
    let T := fun j ↦ fwiTransfer L (ω j) P m
    let ResHat := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X
    have hN : z2NormalMat T SigmaInv β₂ Z₁Prev = (101 / 2 : ℂ) • 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [z2NormalMat_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one]
      rw [show T 0 * Z₁Prev = fwiTransfer L (ω 0) P m * Z₁Prev from rfl, hTZ]
      simp [SigmaInv, β₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
      norm_num
    have hinv : (z2NormalMat T SigmaInv β₂ Z₁Prev)⁻¹ = (2 / 101 : ℂ) • 1 := by
      rw [hN]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    have hrhs : z2Rhs T SigmaInv ResHat Z₁Prev =
        Matrix.of fun _ j ↦ if j = 0 then (101 : ℂ) else 0 := by
      rw [z2Rhs_def, Fin.sum_univ_one]
      have hTZ' : T 0 * Z₁Prev = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := hTZ
      have hRes' : ResHat 0 = Matrix.of fun _ j ↦ if j = 0 then (101 : ℂ) else 0 := hResHat
      rw [hTZ', hRes']
      ext i j; fin_cases i; fin_cases j <;>
        simp [SigmaInv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change z2ExactOpt T SigmaInv ResHat β₂ Z₁Prev = _
    rw [z2ExactOpt_def, hinv, hrhs]
    ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply]
  have hdiff_eval (Z : Matrix (Fin 2) (Fin 1) ℂ) :
      weightedMatNormSq (SigmaInv 0)
          (fwiTransfer L (ω 0) P m * Z * ZHat₂ -
            fwiResidual L (ω 0) P Q (dObs 0) m * ofRealMat X) =
        (((3 / 4 : ℝ) * (Z 0 0).re + (1 / 4 : ℝ) * (Z 1 0).re - 101) ^ 2 +
          ((3 / 4 : ℝ) * (Z 0 0).im + (1 / 4 : ℝ) * (Z 1 0).im) ^ 2) +
        (((1 / 4 : ℝ) * (Z 0 0).re + (3 / 4 : ℝ) * (Z 1 0).re - 101) ^ 2 +
          ((1 / 4 : ℝ) * (Z 0 0).im + (3 / 4 : ℝ) * (Z 1 0).im) ^ 2) := by
    have hmat : fwiTransfer L (ω 0) P m * Z * ZHat₂ -
        fwiResidual L (ω 0) P Q (dObs 0) m * ofRealMat X =
        Matrix.of fun i j ↦ if j = 0 then
          (if i = 0 then (3 / 4 : ℂ) * Z 0 0 + (1 / 4 : ℂ) * Z 1 0 - 101
            else (1 / 4 : ℂ) * Z 0 0 + (3 / 4 : ℂ) * Z 1 0 - 101) else 0 := by
      rw [hT_eq, hZHat₂, hResHat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [HInv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmat, show SigmaInv 0 = 1 from rfl, weightedMatNormSq_one]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hprob_eval (Z : Matrix (Fin 2) (Fin 1) ℂ) (c : ℝ) :
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) c Z ZHat₂ =
        (((3 / 4 : ℝ) * (Z 0 0).re + (1 / 4 : ℝ) * (Z 1 0).re - 101) ^ 2 +
          ((3 / 4 : ℝ) * (Z 0 0).im + (1 / 4 : ℝ) * (Z 1 0).im) ^ 2) +
        (((1 / 4 : ℝ) * (Z 0 0).re + (3 / 4 : ℝ) * (Z 1 0).re - 101) ^ 2 +
          ((1 / 4 : ℝ) * (Z 0 0).im + (3 / 4 : ℝ) * (Z 1 0).im) ^ 2) +
        c * (Real.sqrt ((Z 0 0).re ^ 2 + (Z 0 0).im ^ 2) +
          Real.sqrt ((Z 1 0).re ^ 2 + (Z 1 0).im ^ 2)) := by
    rw [problemZ1Obj_def, Fin.sum_univ_one, hdiff_eval, complexEntryL1Norm_eq_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Complex.norm_eq_sqrt_sq_add_sq]
  have hLit_min : IsMinOn (fun Z ↦ problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m * ofRealMat X) β₁ Z ZHat₂)
      Set.univ Z₁Lit := by
    refine isMinOn_univ_iff.mpr fun Z ↦ ?_
    rw [hprob_eval Z β₁, hprob_eval Z₁Lit β₁]
    have hZLit0 : Z₁Lit 0 0 = ((201 / 2 : ℝ) : ℂ) := rfl
    have hZLit1 : Z₁Lit 1 0 = ((201 / 2 : ℝ) : ℂ) := rfl
    rw [hZLit0, hZLit1]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      add_zero, β₁, one_mul]
    have hsq_lit : Real.sqrt ((201 / 2 : ℝ) ^ 2) = 201 / 2 := Real.sqrt_sq (by norm_num)
    have hle0 : (Z 0 0).re ≤ Real.sqrt ((Z 0 0).re ^ 2 + (Z 0 0).im ^ 2) :=
      (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have hle1 : (Z 1 0).re ≤ Real.sqrt ((Z 1 0).re ^ 2 + (Z 1 0).im ^ 2) :=
      (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    rw [hsq_lit]
    nlinarith [sq_nonneg ((Z 0 0).re + (Z 1 0).re - 201), sq_nonneg ((Z 0 0).re - (Z 1 0).re),
      sq_nonneg ((3 / 4 : ℝ) * (Z 0 0).im + (1 / 4 : ℝ) * (Z 1 0).im),
      sq_nonneg ((1 / 4 : ℝ) * (Z 0 0).im + (3 / 4 : ℝ) * (Z 1 0).im)]
  have hhat_eval (z : ℝ) (hz : 0 ≤ z) :
      phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m
          (Matrix.of fun _ _ ↦ (z : ℂ)) ZHat₂ X = (z - 101) ^ 2 + 2 * z + 101 := by
    rw [phiLowRankExtSimSrcHat_eq_problemZ1Obj_add, hprob_eval]
    have hZHat_norm : weightedMatNormSq (1 : Matrix (Fin 1) (Fin 1) ℂ) ZHat₂ = 4 := by
      rw [hZHat₂, weightedMatNormSq_one]
      simp [Fin.sum_univ_two]; norm_num
    have hreg_val : Reg m = 1 := by simp [Reg, m, dotProduct, Fin.sum_univ_two]; norm_num
    simp only [Matrix.of_apply, Complex.ofReal_re, Complex.ofReal_im,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, Real.sqrt_sq hz, Fintype.card_fin,
      hZHat_norm, hreg_val, β₁, β₂, α]
    ring
  have hOpt_val : phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Opt ZHat₂ X =
      (302 : ℝ) := by
    rw [show Z₁Opt = Matrix.of fun _ _ ↦ ((100 : ℝ) : ℂ) from rfl,
      hhat_eval 100 (by norm_num)]
    norm_num
  have hLit_val : phiLowRankExtSimSrcHat L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁Lit ZHat₂ X =
      (1209 / 4 : ℝ) := by
    rw [show Z₁Lit = Matrix.of fun _ _ ↦ ((201 / 2 : ℝ) : ℂ) from rfl,
      hhat_eval (201 / 2) (by norm_num)]
    norm_num
  refine ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [X], hLit_min, hOpt_val, hLit_val,
    by linarith, fun hmin ↦ ?_⟩
  have hle := isMinOn_univ_iff.mp hmin Z₁Opt; linarith

end Witnesses

end

end Papers.arxiv_2102_06014
