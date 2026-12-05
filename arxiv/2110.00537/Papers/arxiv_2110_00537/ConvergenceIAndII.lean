module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537, https://arxiv.org/abs/2110.00537. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2110_00537.Defs
public import Papers.arxiv_2110_00537.PresbAndSnss
public import Papers.arxiv_2110_00537.SpectralBounds
public import Papers.arxiv_2110_00537.SplittingIAndII

/-!
# Similarity Transforms, Spectral Bounds, and Convergence for Methods I and II

Similarity transformations, eigenvalue bounds, spectral-radius contractions, preconditioned
spectrum clustering, and unconditional convergence proofs for Methods I and II in Section 2 of
Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537`):

1. **Method I (`\label{Thm1}`, Eq. `\label{eq4}`, lines 227–279)**: similarity transforms
   (`methodIB_similarity_W₂`, `methodIB_similarity_hat`), eigenvalue and `ℓ²` operator norm
   contraction bound (`methodIB_eigenvalue_bound`), `1 / √2` bound under `‖Ŵ₁‖ ≤ 1 ∨ ‖Ŵ₂‖ ≤ 1`
   (`methodIB_eigenvalue_le_inv_sqrt_two`), `spectralRadius ℂ (methodIB W₁ W₂ T) < 1`,
   unconditional global convergence (`methodI_converges`), and unit-disk eigenvalue clustering for
   `(methodIM W₁ W₂ T)⁻¹ * systemMatrix W₁ W₂ T` (`methodI_precond_eigenvalue_dist_lt_one`).
2. **Method II (`\label{eq5}`–`\label{eq6}`, lines 281–301)**: equivalent scaled system
   (`methodII_system_eq_iff`), similarity to `methodIHat` (`methodIIB_similarity_hat`), shared
   eigenvalue bound (`methodIIB_eigenvalue_bound`), `spectralRadius < 1`, unconditional global
   convergence (`methodII_converges`), and unit-disk clustering
   (`methodII_precond_eigenvalue_dist_lt_one`).

## Main declarations

- `Papers.arxiv_2110_00537.methodIHat`, `Papers.arxiv_2110_00537.methodIHat_def`,
  `Papers.arxiv_2110_00537.methodIB_similarity_W₂`,
  `Papers.arxiv_2110_00537.methodIB_similarity_hat`,
  `Papers.arxiv_2110_00537.methodIB_eigenvalue_bound`,
  `Papers.arxiv_2110_00537.methodIB_eigenvalue_le_inv_sqrt_two`,
  `Papers.arxiv_2110_00537.spectralRadius_methodIB_lt_one`,
  `Papers.arxiv_2110_00537.methodI_converges`,
  `Papers.arxiv_2110_00537.methodI_precond_eigenvalue_dist_lt_one`.
- `Papers.arxiv_2110_00537.methodII_system_eq_iff`,
  `Papers.arxiv_2110_00537.methodIIB_similarity_hat`,
  `Papers.arxiv_2110_00537.methodIIB_eigenvalue_bound`,
  `Papers.arxiv_2110_00537.spectralRadius_methodIIB_lt_one`,
  `Papers.arxiv_2110_00537.methodII_converges`,
  `Papers.arxiv_2110_00537.methodII_precond_eigenvalue_dist_lt_one`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  - Theorem `\label{Thm1}`, Eq. `\label{eq4}`, and lines 230–279: `methodIHat`,
    `methodIB_similarity_W₂`, `methodIB_similarity_hat`, `methodIB_eigenvalue_bound`,
    `methodIB_eigenvalue_le_inv_sqrt_two`, `spectralRadius_methodIB_lt_one`,
    `methodI_converges`, `methodI_precond_eigenvalue_dist_lt_one`.
  - Eq. `\label{eq5}`–`\label{eq6}` and lines 281–301: `methodII_system_eq_iff`,
    `methodIIB_similarity_hat`, `methodIIB_eigenvalue_bound`, `spectralRadius_methodIIB_lt_one`,
    `methodII_converges`, `methodII_precond_eigenvalue_dist_lt_one`.

## Formalization Notes

- In `OA-MP-DKS.tex`, line 237 prints `T^{1/2} W₂ B W₂⁻¹ T^{-1/2}` instead of the exact
  similarity `T^{-1/2} W₂ B W₂⁻¹ T^{1/2}` (`methodIB_similarity_hat`).
- Line 276 writes `‖B‖` as shorthand for the similarity-transformed norm `‖B̂‖` (`methodIHat`);
  the `1 / √2` bound holds for `‖B̂‖` and all eigenvalues/spectral radius of `B`.
-/

public section

open Filter Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace Papers.arxiv_2110_00537

section SimilarityHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_of_isUnit {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (A * B) * (B⁻¹ * A⁻¹)
      = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [mul_inv_self_of_isUnit hB]
    _ = 1 := by rw [Matrix.mul_one, mul_inv_self_of_isUnit hA]

private lemma posDefInvSqrt_inv {T : Matrix n n ℂ} (hT : T.PosDef) :
    (posDefInvSqrt hT)⁻¹ = posDefSqrt hT :=
  Matrix.inv_eq_right_inv (posDefInvSqrt_mul_posDefSqrt hT)

private lemma scaledMat_inv_eq {W T : Matrix n n ℂ} (hW : W.PosDef) (hT : T.PosDef) :
    (scaledMat W hT)⁻¹ = posDefSqrt hT * W⁻¹ * posDefSqrt hT := by
  refine Matrix.inv_eq_right_inv ?_
  rw [scaledMat_def]
  calc (posDefInvSqrt hT * W * posDefInvSqrt hT) * (posDefSqrt hT * W⁻¹ * posDefSqrt hT)
      = posDefInvSqrt hT * W * (posDefInvSqrt hT * posDefSqrt hT) * W⁻¹ * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * (W * W⁻¹) * posDefSqrt hT := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * posDefSqrt hT := by
          rw [mul_inv_self_of_isUnit hW.isUnit, Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hT

private lemma posDefInvSqrt_conj_T_mul_inv {W T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefInvSqrt hT * (T * W⁻¹) * posDefSqrt hT = posDefSqrt hT * W⁻¹ * posDefSqrt hT := by
  calc posDefInvSqrt hT * (T * W⁻¹) * posDefSqrt hT
      = (posDefInvSqrt hT * (posDefSqrt hT * posDefSqrt hT)) * W⁻¹ * posDefSqrt hT := by
          rw [posDefSqrt_mul_self hT]
          simp only [Matrix.mul_assoc]
    _ = ((posDefInvSqrt hT * posDefSqrt hT) * posDefSqrt hT) * W⁻¹ * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefSqrt hT * W⁻¹ * posDefSqrt hT := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, Matrix.one_mul]

private lemma posDefInvSqrt_conj_inv_one_sub_I_smul_inv {W T : Matrix n n ℂ}
    (hW : W.PosDef) (hT : T.PosDef) :
    posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT =
      (1 - Complex.I • (scaledMat W hT)⁻¹)⁻¹ := by
  have hconj : posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹)) * posDefSqrt hT =
      1 - Complex.I • (scaledMat W hT)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, posDefInvSqrt_mul_posDefSqrt hT,
      mul_smul_comm, smul_mul_assoc, posDefInvSqrt_conj_T_mul_inv hT, scaledMat_inv_eq hW hT]
  have hS : IsUnit (1 - Complex.I • (T * W⁻¹)) := by
    have heq : 1 - Complex.I • (T * W⁻¹) =
        posDefSqrt hT * (1 - Complex.I • (scaledMat W hT)⁻¹) * posDefInvSqrt hT := by
      rw [← hconj]
      calc 1 - Complex.I • (T * W⁻¹)
          = (posDefSqrt hT * posDefInvSqrt hT) * (1 - Complex.I • (T * W⁻¹)) *
              (posDefSqrt hT * posDefInvSqrt hT) := by
              rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.one_mul, Matrix.mul_one]
        _ = posDefSqrt hT * (posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹)) * posDefSqrt hT) *
              posDefInvSqrt hT := by simp only [Matrix.mul_assoc]
    rw [heq]
    exact ((posDefSqrt_isUnit hT).mul
      (isUnit_one_sub_I_smul_inv (scaledMat_posDef hW hT))).mul (posDefInvSqrt_isUnit hT)
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (1 - Complex.I • (scaledMat W hT)⁻¹) *
          (posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT)
      = (posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹)) * posDefSqrt hT) *
          (posDefInvSqrt hT * (1 - Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT) := by
          rw [← hconj]
    _ = posDefInvSqrt hT * ((1 - Complex.I • (T * W⁻¹)) * (posDefSqrt hT * posDefInvSqrt hT) *
          (1 - Complex.I • (T * W⁻¹))⁻¹) * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * ((1 - Complex.I • (T * W⁻¹)) * (1 - Complex.I • (T * W⁻¹))⁻¹) *
          posDefSqrt hT := by
          rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * posDefSqrt hT := by
          rw [mul_inv_self_of_isUnit hS, Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hT

private lemma posDefInvSqrt_conj_inv_one_add_I_smul_inv {W T : Matrix n n ℂ}
    (hW : W.PosDef) (hT : T.PosDef) :
    posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT =
      (1 + Complex.I • (scaledMat W hT)⁻¹)⁻¹ := by
  have hconj : posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹)) * posDefSqrt hT =
      1 + Complex.I • (scaledMat W hT)⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, posDefInvSqrt_mul_posDefSqrt hT,
      mul_smul_comm, smul_mul_assoc, posDefInvSqrt_conj_T_mul_inv hT, scaledMat_inv_eq hW hT]
  have hS : IsUnit (1 + Complex.I • (T * W⁻¹)) := by
    have heq : 1 + Complex.I • (T * W⁻¹) =
        posDefSqrt hT * (1 + Complex.I • (scaledMat W hT)⁻¹) * posDefInvSqrt hT := by
      rw [← hconj]
      calc 1 + Complex.I • (T * W⁻¹)
          = (posDefSqrt hT * posDefInvSqrt hT) * (1 + Complex.I • (T * W⁻¹)) *
              (posDefSqrt hT * posDefInvSqrt hT) := by
              rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.one_mul, Matrix.mul_one]
        _ = posDefSqrt hT * (posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹)) * posDefSqrt hT) *
              posDefInvSqrt hT := by simp only [Matrix.mul_assoc]
    rw [heq]
    exact ((posDefSqrt_isUnit hT).mul
      (isUnit_one_add_I_smul_inv (scaledMat_posDef hW hT))).mul (posDefInvSqrt_isUnit hT)
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc (1 + Complex.I • (scaledMat W hT)⁻¹) *
          (posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT)
      = (posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹)) * posDefSqrt hT) *
          (posDefInvSqrt hT * (1 + Complex.I • (T * W⁻¹))⁻¹ * posDefSqrt hT) := by
          rw [← hconj]
    _ = posDefInvSqrt hT * ((1 + Complex.I • (T * W⁻¹)) * (posDefSqrt hT * posDefInvSqrt hT) *
          (1 + Complex.I • (T * W⁻¹))⁻¹) * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * ((1 + Complex.I • (T * W⁻¹)) * (1 + Complex.I • (T * W⁻¹))⁻¹) *
          posDefSqrt hT := by
          rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * posDefSqrt hT := by
          rw [mul_inv_self_of_isUnit hS, Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hT

private lemma eigenvalue_norm_le_l2_opNorm {B S B_hat : Matrix n n ℂ}
    (hS : IsUnit S) (hsim : S * B * S⁻¹ = B_hat)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : B *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖B_hat‖ := by
  let w : n → ℂ := S *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    have h := congr_arg (S⁻¹ *ᵥ ·) hw0
    rwa [mulVec_mulVec, inv_mul_self_of_isUnit hS, one_mulVec, mulVec_zero] at h
  have hBw : B_hat *ᵥ w = μ • w := by
    calc B_hat *ᵥ w
        = (S * B * S⁻¹) *ᵥ (S *ᵥ v) := by rw [← hsim]
      _ = ((S * B * S⁻¹) * S) *ᵥ v := by rw [mulVec_mulVec]
      _ = (S * B * (S⁻¹ * S)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = (S * B) *ᵥ v := by rw [inv_mul_self_of_isUnit hS, Matrix.mul_one]
      _ = S *ᵥ (B *ᵥ v) := by rw [← mulVec_mulVec]
      _ = μ • w := by rw [heig, mulVec_smul]
  let e : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm w
  have he_ne : e ≠ 0 := by
    intro he0
    apply hw_ne
    simpa [e] using congr_arg (EuclideanSpace.equiv n ℂ) he0
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hmul := B_hat.l2_opNorm_mulVec e
  have hBe : (EuclideanSpace.equiv n ℂ).symm (B_hat *ᵥ e) = μ • e := by
    have hcoe : (e : n → ℂ) = w := rfl
    rw [hcoe, hBw, map_smul]
  rw [hBe, norm_smul] at hmul
  exact le_of_mul_le_mul_right hmul he_pos

private lemma precond_eigenvalue_dist_lt_one_of_iter {A M N B_hat S : Matrix n n ℂ}
    (hsplit : A.IsMatrixSplitting M N) (hS : IsUnit S)
    (hsim : S * Matrix.splittingIterMatrix M N * S⁻¹ = B_hat) (hlt : ‖B_hat‖ < 1)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : (M⁻¹ * A) *ᵥ v = μ • v) :
    ‖μ - 1‖ < 1 := by
  have hBeig : Matrix.splittingIterMatrix M N *ᵥ v = (1 - μ) • v := by
    have hsub : (1 - Matrix.splittingIterMatrix M N) *ᵥ v = μ • v := by
      rwa [Matrix.one_sub_splittingIterMatrix hsplit]
    rw [sub_mulVec, one_mulVec] at hsub
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    exact hsub.symm
  have hle : ‖1 - μ‖ ≤ ‖B_hat‖ := eigenvalue_norm_le_l2_opNorm hS hsim hv hBeig
  rw [norm_sub_rev]
  exact hle.trans_lt hlt

end SimilarityHelpers

/-! ### 1. Method I Convergence and Spectral Bounds (`\label{Thm1}`, Eq. `\label{eq4}`) -/

section MethodIConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity-transformed iteration matrix
`B̂ = (I - i Ŵ₂⁻¹)⁻¹ (I + i Ŵ₁⁻¹)⁻¹` shared by Methods I and II. -/
noncomputable def methodIHat (W₁ W₂ : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef) :
    Matrix n n ℂ :=
  (1 - Complex.I • (scaledMat W₂ hT)⁻¹)⁻¹ * (1 + Complex.I • (scaledMat W₁ hT)⁻¹)⁻¹

/-- Definitional unfolding of `methodIHat`. -/
theorem methodIHat_def (W₁ W₂ : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef) :
    methodIHat W₁ W₂ hT =
      (1 - Complex.I • (scaledMat W₂ hT)⁻¹)⁻¹ * (1 + Complex.I • (scaledMat W₁ hT)⁻¹)⁻¹ := by
  rfl

/-- Similarity transformation `W₂ B W₂⁻¹ = (I - i T W₂⁻¹)⁻¹ (I + i T W₁⁻¹)⁻¹` for Method I
(`OA-MP-DKS.tex`, lines 232–233). -/
theorem methodIB_similarity_W₂ {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    W₂ * methodIB W₁ W₂ T * W₂⁻¹ =
      (1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹ := by
  have h1 : IsUnit (W₁ + Complex.I • T) := isUnit_add_I_smul hW₁.isHermitian hT
  have h2 : IsUnit (W₂ - Complex.I • T) := isUnit_sub_I_smul hW₂.isHermitian hT
  have hf2 : (1 - Complex.I • (T * W₂⁻¹))⁻¹ = W₂ * (W₂ - Complex.I • T)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (1 - Complex.I • (T * W₂⁻¹)) * (W₂ * (W₂ - Complex.I • T)⁻¹)
        = ((1 - Complex.I • (T * W₂⁻¹)) * W₂) * (W₂ - Complex.I • T)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (W₂ - Complex.I • (T * (W₂⁻¹ * W₂))) * (W₂ - Complex.I • T)⁻¹ := by
            rw [Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc T]
      _ = (W₂ - Complex.I • T) * (W₂ - Complex.I • T)⁻¹ := by
            rw [inv_mul_self_of_isUnit hW₂.isUnit, Matrix.mul_one]
      _ = 1 := mul_inv_self_of_isUnit h2
  have hf1 : (1 + Complex.I • (T * W₁⁻¹))⁻¹ = W₁ * (W₁ + Complex.I • T)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (1 + Complex.I • (T * W₁⁻¹)) * (W₁ * (W₁ + Complex.I • T)⁻¹)
        = ((1 + Complex.I • (T * W₁⁻¹)) * W₁) * (W₁ + Complex.I • T)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (W₁ + Complex.I • (T * (W₁⁻¹ * W₁))) * (W₁ + Complex.I • T)⁻¹ := by
            rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc T]
      _ = (W₁ + Complex.I • T) * (W₁ + Complex.I • T)⁻¹ := by
            rw [inv_mul_self_of_isUnit hW₁.isUnit, Matrix.mul_one]
      _ = 1 := mul_inv_self_of_isUnit h1
  rw [methodIB_eq h1 h2 hT.isUnit, hf2, hf1]
  calc W₂ * ((W₂ - Complex.I • T)⁻¹ * W₁ * (W₁ + Complex.I • T)⁻¹ * W₂) * W₂⁻¹
      = (W₂ * (W₂ - Complex.I • T)⁻¹) * (W₁ * (W₁ + Complex.I • T)⁻¹) * (W₂ * W₂⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (W₂ * (W₂ - Complex.I • T)⁻¹) * (W₁ * (W₁ + Complex.I • T)⁻¹) := by
          rw [mul_inv_self_of_isUnit hW₂.isUnit, Matrix.mul_one]

/-- Exact similarity transformation `(T⁻¹ᐟ² W₂) B (T⁻¹ᐟ² W₂)⁻¹ = B̂` for Method I (repairing the
inverted square-root exponents in `OA-MP-DKS.tex`, line 237). -/
theorem methodIB_similarity_hat {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    (posDefInvSqrt hT * W₂) * methodIB W₁ W₂ T * (posDefInvSqrt hT * W₂)⁻¹ =
      methodIHat W₁ W₂ hT := by
  have hS_inv : (posDefInvSqrt hT * W₂)⁻¹ = W₂⁻¹ * posDefSqrt hT := by
    rw [inv_mul_of_isUnit (posDefInvSqrt_isUnit hT) hW₂.isUnit, posDefInvSqrt_inv hT]
  rw [hS_inv]
  calc (posDefInvSqrt hT * W₂) * methodIB W₁ W₂ T * (W₂⁻¹ * posDefSqrt hT)
      = posDefInvSqrt hT * (W₂ * methodIB W₁ W₂ T * W₂⁻¹) * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * ((1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹) *
          posDefSqrt hT := by rw [methodIB_similarity_W₂ hW₁ hW₂ hT]
    _ = (posDefInvSqrt hT * (1 - Complex.I • (T * W₂⁻¹))⁻¹ * posDefSqrt hT) *
          (posDefInvSqrt hT * (1 + Complex.I • (T * W₁⁻¹))⁻¹ * posDefSqrt hT) := by
          calc posDefInvSqrt hT *
                  ((1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹) *
                  posDefSqrt hT
              = posDefInvSqrt hT * (1 - Complex.I • (T * W₂⁻¹))⁻¹ *
                  (posDefSqrt hT * posDefInvSqrt hT) * (1 + Complex.I • (T * W₁⁻¹))⁻¹ *
                  posDefSqrt hT := by
                  rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = methodIHat W₁ W₂ hT := by
          rw [posDefInvSqrt_conj_inv_one_sub_I_smul_inv hW₂ hT,
            posDefInvSqrt_conj_inv_one_add_I_smul_inv hW₁ hT, methodIHat_def]

/-- **Method I eigenvalue bound (Eq. `\label{eq4}`)**: every eigenvalue `μ` of `methodIB W₁ W₂ T`
satisfies `‖μ‖ ≤ ‖B̂‖ ≤ √((1 + ‖Ŵ₂‖⁻²)⁻¹ (1 + ‖Ŵ₁‖⁻²)⁻¹) < 1`. -/
theorem methodIB_eigenvalue_bound [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : methodIB W₁ W₂ T *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖methodIHat W₁ W₂ hT‖ ∧
      ‖methodIHat W₁ W₂ hT‖ ≤
        Real.sqrt ((1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹ *
          (1 + ‖scaledMat W₁ hT‖ ^ (-2 : ℤ))⁻¹) ∧
      Real.sqrt ((1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹ *
        (1 + ‖scaledMat W₁ hT‖ ^ (-2 : ℤ))⁻¹) < 1 := by
  have hS : IsUnit (posDefInvSqrt hT * W₂) := (posDefInvSqrt_isUnit hT).mul hW₂.isUnit
  have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
  have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
  exact ⟨eigenvalue_norm_le_l2_opNorm hS (methodIB_similarity_hat hW₁ hW₂ hT) hv heig,
    l2_opNorm_methodI_hat_le hW₁' hW₂',
    methodI_hat_bound_lt_one hW₁' hW₂'⟩

/-- **Half-norm bound (`OA-MP-DKS.tex`, line 276)**: if `‖Ŵ₁‖ ≤ 1` or `‖Ŵ₂‖ ≤ 1`, then
`‖B̂‖ ≤ 1 / √2` and every eigenvalue `μ` of `methodIB W₁ W₂ T` satisfies `‖μ‖ ≤ 1 / √2`. -/
theorem methodIB_eigenvalue_le_inv_sqrt_two [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef)
    (h : ‖scaledMat W₁ hT‖ ≤ 1 ∨ ‖scaledMat W₂ hT‖ ≤ 1) :
    ‖methodIHat W₁ W₂ hT‖ ≤ 1 / Real.sqrt 2 ∧
      ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → methodIB W₁ W₂ T *ᵥ v = μ • v → ‖μ‖ ≤ 1 / Real.sqrt 2 := by
  have hhat : ‖methodIHat W₁ W₂ hT‖ ≤ 1 / Real.sqrt 2 :=
    l2_opNorm_methodI_hat_le_inv_sqrt_two (scaledMat_posDef hW₁ hT) (scaledMat_posDef hW₂ hT) h
  refine ⟨hhat, fun μ v hv heig ↦ ?_⟩
  exact (methodIB_eigenvalue_bound hW₁ hW₂ hT hv heig).1.trans hhat

/-- The Method I iteration matrix `methodIB W₁ W₂ T` has spectral radius strictly less than `1`. -/
theorem spectralRadius_methodIB_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    spectralRadius ℂ (methodIB W₁ W₂ T) < 1 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · have hS : IsUnit (posDefInvSqrt hT * W₂) := (posDefInvSqrt_isUnit hT).mul hW₂.isUnit
    have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
    have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
    have hnorm : ‖(posDefInvSqrt hT * W₂) * methodIB W₁ W₂ T * (posDefInvSqrt hT * W₂)⁻¹‖ < 1 := by
      rw [methodIB_similarity_hat hW₁ hW₂ hT, methodIHat_def]
      exact (l2_opNorm_methodI_hat_le hW₁' hW₂').trans_lt (methodI_hat_bound_lt_one hW₁' hW₂')
    exact (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp
      ((Matrix.tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one _).mpr
        ⟨posDefInvSqrt hT * W₂, hS, hnorm⟩)

/-- **Theorem 1**: Method I converges unconditionally to
`(systemMatrix W₁ W₂ T)⁻¹ *ᵥ b` for every right-hand side `b` and initial guess `x₀`. -/
theorem methodI_converges {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) (b x₀ : n → ℂ) :
    Tendsto (fun k : ℕ ↦ (methodISweep W₁ W₂ T b)^[k] x₀)
      atTop (nhds ((systemMatrix W₁ W₂ T)⁻¹ *ᵥ b)) := by
  have h1 : IsUnit (W₁ + Complex.I • T) := isUnit_add_I_smul hW₁.isHermitian hT
  have h2 : IsUnit (W₂ - Complex.I • T) := isUnit_sub_I_smul hW₂.isHermitian hT
  have hsplit := methodI_isMatrixSplitting hW₁ hW₂ hT
  have hconv := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    hsplit (isUnit_systemMatrix hW₁ hW₂ hT)).mpr
    (by rw [← methodIB_def]; exact spectralRadius_methodIB_lt_one hW₁ hW₂ hT) b x₀
  have hfun : ∀ k : ℕ, (methodISweep W₁ W₂ T b)^[k] x₀ =
      (Matrix.splittingStep (methodIM W₁ W₂ T) (methodIN W₁ W₂ T) b)^[k] x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          methodISweep_eq_splittingStep h1 h2 hT.isUnit]
  exact hconv.congr fun k ↦ (hfun k).symm

/-- Every eigenvalue `μ` of the Method I preconditioned matrix `methodIM⁻¹ * systemMatrix` lies in
the open unit disk centered at `1` (`OA-MP-DKS.tex`, line 278). -/
theorem methodI_precond_eigenvalue_dist_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : ((methodIM W₁ W₂ T)⁻¹ * systemMatrix W₁ W₂ T) *ᵥ v = μ • v) :
    ‖μ - 1‖ < 1 := by
  by_cases hn : Nonempty n
  · have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
    have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
    have hlt : ‖methodIHat W₁ W₂ hT‖ < 1 := by
      rw [methodIHat_def]
      exact (l2_opNorm_methodI_hat_le hW₁' hW₂').trans_lt (methodI_hat_bound_lt_one hW₁' hW₂')
    exact precond_eigenvalue_dist_lt_one_of_iter (methodI_isMatrixSplitting hW₁ hW₂ hT)
      ((posDefInvSqrt_isUnit hT).mul hW₂.isUnit)
      (by rw [← methodIB_def]; exact methodIB_similarity_hat hW₁ hW₂ hT) hlt hv heig
  · exfalso
    apply hv
    funext i
    exact (not_nonempty_iff.mp hn).elim i

end MethodIConvergence

/-! ### 2. Method II Convergence and Spectrum Clustering (`\label{eq5}`–`\label{eq6}`) -/

section MethodIIConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Equivalence between `systemMatrix W₁ W₂ T *ᵥ x = b` and the Method II reformulation
`(T - i (W₁ - W₂)) *ᵥ x = -i b` (`OA-MP-DKS.tex`, line 283). -/
theorem methodII_system_eq_iff (W₁ W₂ T : Matrix n n ℂ) (b x : n → ℂ) :
    (T - Complex.I • (W₁ - W₂)) *ᵥ x = -(Complex.I • b) ↔ systemMatrix W₁ W₂ T *ᵥ x = b := by
  have hmat : Complex.I • (T - Complex.I • (W₁ - W₂)) = systemMatrix W₁ W₂ T := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm,
      systemMatrix_def]
  constructor
  · intro h
    have hmul := congr_arg (Complex.I • ·) h
    rw [← smul_mulVec, hmat, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      at hmul
    exact hmul
  · intro h
    have hmul := congr_arg (fun y ↦ -(Complex.I • y)) h
    have hlhs : -(Complex.I • (systemMatrix W₁ W₂ T *ᵥ x)) =
        (T - Complex.I • (W₁ - W₂)) *ᵥ x := by
      rw [← smul_mulVec, systemMatrix_def, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
        ← neg_mulVec, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rwa [hlhs] at hmul

/-- Exact similarity transformation `(T⁻¹ᐟ² W₂) B_II (T⁻¹ᐟ² W₂)⁻¹ = methodIHat W₁ W₂ hT` for
Method II (`OA-MP-DKS.tex`, line 297). -/
theorem methodIIB_similarity_hat {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    (posDefInvSqrt hT * W₂) * methodIIB W₁ W₂ T * (posDefInvSqrt hT * W₂)⁻¹ =
      methodIHat W₁ W₂ hT := by
  have h1 : IsUnit (T - Complex.I • W₁) := isUnit_T_sub_I_smul hW₁.isHermitian hT
  have h2 : IsUnit (T + Complex.I • W₂) := isUnit_T_add_I_smul hW₂.isHermitian hT
  have hf2 : (1 - Complex.I • (T * W₂⁻¹))⁻¹ =
      Complex.I • (W₂ * (T + Complex.I • W₂)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hW₂T : Complex.I • (W₂ - Complex.I • T) = T + Complex.I • W₂ := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    calc (1 - Complex.I • (T * W₂⁻¹)) * (Complex.I • (W₂ * (T + Complex.I • W₂)⁻¹))
        = Complex.I • (((1 - Complex.I • (T * W₂⁻¹)) * W₂) * (T + Complex.I • W₂)⁻¹) := by
            rw [mul_smul_comm, Matrix.mul_assoc]
      _ = (Complex.I • (W₂ - Complex.I • T)) * (T + Complex.I • W₂)⁻¹ := by
            rw [Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc T,
              inv_mul_self_of_isUnit hW₂.isUnit, Matrix.mul_one, smul_mul_assoc]
      _ = (T + Complex.I • W₂) * (T + Complex.I • W₂)⁻¹ := by rw [hW₂T]
      _ = 1 := mul_inv_self_of_isUnit h2
  have hf1 : (1 + Complex.I • (T * W₁⁻¹))⁻¹ =
      (-Complex.I) • (W₁ * (T - Complex.I • W₁)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hW₁T : (-Complex.I) • (W₁ + Complex.I • T) = T - Complex.I • W₁ := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
        add_comm, sub_eq_add_neg]
    calc (1 + Complex.I • (T * W₁⁻¹)) * ((-Complex.I) • (W₁ * (T - Complex.I • W₁)⁻¹))
        = (-Complex.I) • (((1 + Complex.I • (T * W₁⁻¹)) * W₁) * (T - Complex.I • W₁)⁻¹) := by
            rw [mul_smul_comm, Matrix.mul_assoc]
      _ = ((-Complex.I) • (W₁ + Complex.I • T)) * (T - Complex.I • W₁)⁻¹ := by
            rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc T,
              inv_mul_self_of_isUnit hW₁.isUnit, Matrix.mul_one, smul_mul_assoc]
      _ = (T - Complex.I • W₁) * (T - Complex.I • W₁)⁻¹ := by rw [hW₁T]
      _ = 1 := mul_inv_self_of_isUnit h1
  have hW₂_conj : W₂ * methodIIB W₁ W₂ T * W₂⁻¹ =
      (1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹ := by
    rw [methodIIB_eq h1 h2 hT.isUnit, hf2, hf1, smul_mul_smul_comm, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
    calc W₂ * ((T + Complex.I • W₂)⁻¹ * W₁ * (T - Complex.I • W₁)⁻¹ * W₂) * W₂⁻¹
        = (W₂ * (T + Complex.I • W₂)⁻¹) * (W₁ * (T - Complex.I • W₁)⁻¹) * (W₂ * W₂⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (W₂ * (T + Complex.I • W₂)⁻¹) * (W₁ * (T - Complex.I • W₁)⁻¹) := by
            rw [mul_inv_self_of_isUnit hW₂.isUnit, Matrix.mul_one]
  have hS_inv : (posDefInvSqrt hT * W₂)⁻¹ = W₂⁻¹ * posDefSqrt hT := by
    rw [inv_mul_of_isUnit (posDefInvSqrt_isUnit hT) hW₂.isUnit, posDefInvSqrt_inv hT]
  rw [hS_inv]
  calc (posDefInvSqrt hT * W₂) * methodIIB W₁ W₂ T * (W₂⁻¹ * posDefSqrt hT)
      = posDefInvSqrt hT * (W₂ * methodIIB W₁ W₂ T * W₂⁻¹) * posDefSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * ((1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹) *
          posDefSqrt hT := by rw [hW₂_conj]
    _ = (posDefInvSqrt hT * (1 - Complex.I • (T * W₂⁻¹))⁻¹ * posDefSqrt hT) *
          (posDefInvSqrt hT * (1 + Complex.I • (T * W₁⁻¹))⁻¹ * posDefSqrt hT) := by
          calc posDefInvSqrt hT *
                  ((1 - Complex.I • (T * W₂⁻¹))⁻¹ * (1 + Complex.I • (T * W₁⁻¹))⁻¹) *
                  posDefSqrt hT
              = posDefInvSqrt hT * (1 - Complex.I • (T * W₂⁻¹))⁻¹ *
                  (posDefSqrt hT * posDefInvSqrt hT) * (1 + Complex.I • (T * W₁⁻¹))⁻¹ *
                  posDefSqrt hT := by
                  rw [posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
    _ = methodIHat W₁ W₂ hT := by
          rw [posDefInvSqrt_conj_inv_one_sub_I_smul_inv hW₂ hT,
            posDefInvSqrt_conj_inv_one_add_I_smul_inv hW₁ hT, methodIHat_def]

/-- Method II eigenvalue bound matching Eq. `\label{eq4}` (`OA-MP-DKS.tex`, line 297). -/
theorem methodIIB_eigenvalue_bound [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : methodIIB W₁ W₂ T *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖methodIHat W₁ W₂ hT‖ ∧
      ‖methodIHat W₁ W₂ hT‖ ≤
        Real.sqrt ((1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹ *
          (1 + ‖scaledMat W₁ hT‖ ^ (-2 : ℤ))⁻¹) ∧
      Real.sqrt ((1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹ *
        (1 + ‖scaledMat W₁ hT‖ ^ (-2 : ℤ))⁻¹) < 1 := by
  have hS : IsUnit (posDefInvSqrt hT * W₂) := (posDefInvSqrt_isUnit hT).mul hW₂.isUnit
  have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
  have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
  exact ⟨eigenvalue_norm_le_l2_opNorm hS (methodIIB_similarity_hat hW₁ hW₂ hT) hv heig,
    l2_opNorm_methodI_hat_le hW₁' hW₂',
    methodI_hat_bound_lt_one hW₁' hW₂'⟩

/-- The Method II iteration matrix `methodIIB W₁ W₂ T` has spectral radius strictly less
than `1`. -/
theorem spectralRadius_methodIIB_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    spectralRadius ℂ (methodIIB W₁ W₂ T) < 1 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · have hS : IsUnit (posDefInvSqrt hT * W₂) := (posDefInvSqrt_isUnit hT).mul hW₂.isUnit
    have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
    have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
    have hnorm : ‖(posDefInvSqrt hT * W₂) * methodIIB W₁ W₂ T * (posDefInvSqrt hT * W₂)⁻¹‖ < 1 := by
      rw [methodIIB_similarity_hat hW₁ hW₂ hT, methodIHat_def]
      exact (l2_opNorm_methodI_hat_le hW₁' hW₂').trans_lt (methodI_hat_bound_lt_one hW₁' hW₂')
    exact (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp
      ((Matrix.tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one _).mpr
        ⟨posDefInvSqrt hT * W₂, hS, hnorm⟩)

/-- Method II converges unconditionally to `(systemMatrix W₁ W₂ T)⁻¹ *ᵥ b` for every `b` and `x₀`
(`OA-MP-DKS.tex`, line 297). -/
theorem methodII_converges {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) (b x₀ : n → ℂ) :
    Tendsto (fun k : ℕ ↦ (methodIISweep W₁ W₂ T b)^[k] x₀)
      atTop (nhds ((systemMatrix W₁ W₂ T)⁻¹ *ᵥ b)) := by
  have h1 : IsUnit (T - Complex.I • W₁) := isUnit_T_sub_I_smul hW₁.isHermitian hT
  have h2 : IsUnit (T + Complex.I • W₂) := isUnit_T_add_I_smul hW₂.isHermitian hT
  have hsplit := methodII_isMatrixSplitting hW₁ hW₂ hT
  have hconv := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    hsplit (isUnit_systemMatrix hW₁ hW₂ hT)).mpr
    (by rw [← methodIIB_def]; exact spectralRadius_methodIIB_lt_one hW₁ hW₂ hT) b x₀
  have hfun : ∀ k : ℕ, (methodIISweep W₁ W₂ T b)^[k] x₀ =
      (Matrix.splittingStep (methodIIM W₁ W₂ T) (methodIIN W₁ W₂ T) b)^[k] x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          methodIISweep_eq_splittingStep h1 h2 hT.isUnit]
  exact hconv.congr fun k ↦ (hfun k).symm

/-- Every eigenvalue `μ` of the Method II preconditioned matrix `methodIIM⁻¹ * systemMatrix` lies
in the open unit disk centered at `1`. -/
theorem methodII_precond_eigenvalue_dist_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : ((methodIIM W₁ W₂ T)⁻¹ * systemMatrix W₁ W₂ T) *ᵥ v = μ • v) :
    ‖μ - 1‖ < 1 := by
  by_cases hn : Nonempty n
  · have hW₁' : (scaledMat W₁ hT).PosDef := scaledMat_posDef hW₁ hT
    have hW₂' : (scaledMat W₂ hT).PosDef := scaledMat_posDef hW₂ hT
    have hlt : ‖methodIHat W₁ W₂ hT‖ < 1 := by
      rw [methodIHat_def]
      exact (l2_opNorm_methodI_hat_le hW₁' hW₂').trans_lt (methodI_hat_bound_lt_one hW₁' hW₂')
    exact precond_eigenvalue_dist_lt_one_of_iter (methodII_isMatrixSplitting hW₁ hW₂ hT)
      ((posDefInvSqrt_isUnit hT).mul hW₂.isUnit)
      (by rw [← methodIIB_def]; exact methodIIB_similarity_hat hW₁ hW₂ hT) hlt hv heig
  · exfalso
    apply hv
    funext i
    exact (not_nonempty_iff.mp hn).elim i

end MethodIIConvergence

end Papers.arxiv_2110_00537
