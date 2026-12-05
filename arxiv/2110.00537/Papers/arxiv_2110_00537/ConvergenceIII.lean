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
public import Papers.arxiv_2110_00537.SplittingIII

/-!
# Similarity Transform, Spectral Optimization, and Convergence for Method III

Similarity transformation, two-sided and one-sided eigenvalue bounds, optimal scaling parameter
minimization, spectral-radius contraction, preconditioned spectrum clustering, and unconditional
convergence proofs for Method III in Section 2 of Axelsson,
Pourbagher, and Salkuyeh (`arXiv:2110.00537`):

1. **Similarity transformation (`methodIIIB_similarity_hat`)**: conjugates the exact Method III
   iteration matrix `splittingIterMatrix methodIIIM methodIIINExact` by `T⁻¹ᐟ² (α T - i W₁)`
   into `methodIIIHat W₁ W₂ hT α`.
2. **Spectral bounds and parameter optimization**: two-sided bound `methodIIIB_eigenvalue_bound`
   (line 331), one-sided bound `methodIII_one_sided_hat_bound` (line 335), specialization at
   `α = 1` (`methodIII_bound_at_one`, line 343), asymptotic choice `α = ‖Ŵ₂‖`
   (`methodIII_bound_at_scaled_norm`, line 339), and global minimizer `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`
   (`methodIII_optimal_alpha`, line 337).
3. **Convergence and clustering**: `spectralRadius_methodIIIB_lt_one`, `methodIII_converges`, and
   `methodIII_precond_eigenvalue_dist_lt_one`.

## Main declarations

- `Papers.arxiv_2110_00537.methodIIIHat`, `Papers.arxiv_2110_00537.methodIIIHat_def`,
  `Papers.arxiv_2110_00537.methodIIIB_similarity_hat`,
  `Papers.arxiv_2110_00537.methodIIIB_eigenvalue_bound`,
  `Papers.arxiv_2110_00537.methodIII_one_sided_hat_bound`,
  `Papers.arxiv_2110_00537.methodIII_bound_at_one`,
  `Papers.arxiv_2110_00537.methodIII_optimal_alpha`,
  `Papers.arxiv_2110_00537.methodIII_bound_at_scaled_norm`,
  `Papers.arxiv_2110_00537.spectralRadius_methodIIIB_lt_one`,
  `Papers.arxiv_2110_00537.methodIII_converges`,
  `Papers.arxiv_2110_00537.methodIII_precond_eigenvalue_dist_lt_one`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  - Eq. `\label{MetIII}` and lines 303–345: `methodIIIHat`, `methodIIIB_similarity_hat`,
    `methodIIIB_eigenvalue_bound`, `methodIII_one_sided_hat_bound`, `methodIII_bound_at_one`,
    `methodIII_optimal_alpha`, `methodIII_bound_at_scaled_norm`, `spectralRadius_methodIIIB_lt_one`,
    `methodIII_converges`, `methodIII_precond_eigenvalue_dist_lt_one`.

## Formalization Notes

- Lines 331, 335, and 343 write `‖B‖` as shorthand for the similarity-transformed norm
  `‖B̂_III‖` (`methodIIIHat`); the sharp norm bounds hold for `‖B̂_III‖` and the eigenvalues and
  spectral radius of `B_III`.
- Line 337 prints `α = 1/2 + √(1/2 + ‖W₂‖²)` instead of `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`
  (`methodIII_optimal_alpha`).
-/

public section

open Filter Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace Papers.arxiv_2110_00537

section MethodIIIConvergence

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

private lemma invSqrt_mul_T_mul_invSqrt {T : Matrix n n ℂ} (hT : T.PosDef) :
    posDefInvSqrt hT * T * posDefInvSqrt hT = 1 := by
  symm
  calc (1 : Matrix n n ℂ)
      = (posDefInvSqrt hT * posDefSqrt hT) * (posDefSqrt hT * posDefInvSqrt hT) := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, posDefSqrt_mul_posDefInvSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * (posDefSqrt hT * posDefSqrt hT) * posDefInvSqrt hT := by
          simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * T * posDefInvSqrt hT := by rw [posDefSqrt_mul_self hT]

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

/-- Similarity-transformed Method III iteration matrix
`B̂_III = (((α - 1) I - i Ŵ₂) (α I + i Ŵ₂)⁻¹) (((α - 1) I + i Ŵ₁) (α I - i Ŵ₁)⁻¹)`. -/
noncomputable def methodIIIHat (W₁ W₂ : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef)
    (α : ℝ) : Matrix n n ℂ :=
  ((((α - 1 : ℝ) : ℂ) • 1 - Complex.I • scaledMat W₂ hT) *
      ((α : ℂ) • 1 + Complex.I • scaledMat W₂ hT)⁻¹) *
    ((((α - 1 : ℝ) : ℂ) • 1 + Complex.I • scaledMat W₁ hT) *
      ((α : ℂ) • 1 - Complex.I • scaledMat W₁ hT)⁻¹)

/-- Definitional unfolding of `methodIIIHat`. -/
theorem methodIIIHat_def (W₁ W₂ : Matrix n n ℂ) {T : Matrix n n ℂ} (hT : T.PosDef) (α : ℝ) :
    methodIIIHat W₁ W₂ hT α =
      ((((α - 1 : ℝ) : ℂ) • 1 - Complex.I • scaledMat W₂ hT) *
          ((α : ℂ) • 1 + Complex.I • scaledMat W₂ hT)⁻¹) *
        ((((α - 1 : ℝ) : ℂ) • 1 + Complex.I • scaledMat W₁ hT) *
          ((α : ℂ) • 1 - Complex.I • scaledMat W₁ hT)⁻¹) := by
  rfl

private lemma invSqrt_conj_linear_sub {W T : Matrix n n ℂ} (hT : T.PosDef) (c : ℝ) :
    posDefInvSqrt hT * ((c : ℂ) • T - Complex.I • W) * posDefInvSqrt hT =
      (c : ℂ) • (1 : Matrix n n ℂ) - Complex.I • scaledMat W hT := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
    invSqrt_mul_T_mul_invSqrt hT, mul_smul_comm, smul_mul_assoc, scaledMat_def]

private lemma invSqrt_conj_linear_add {W T : Matrix n n ℂ} (hT : T.PosDef) (c : ℝ) :
    posDefInvSqrt hT * ((c : ℂ) • T + Complex.I • W) * posDefInvSqrt hT =
      (c : ℂ) • (1 : Matrix n n ℂ) + Complex.I • scaledMat W hT := by
  rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
    invSqrt_mul_T_mul_invSqrt hT, mul_smul_comm, smul_mul_assoc, scaledMat_def]

private lemma sqrt_conj_inv_linear_add {W T : Matrix n n ℂ}
    (hW : W.PosDef) (hT : T.PosDef) {α : ℝ} (hα : α ≠ 0) :
    posDefSqrt hT * ((α : ℂ) • T + Complex.I • W)⁻¹ * posDefSqrt hT =
      ((α : ℂ) • (1 : Matrix n n ℂ) + Complex.I • scaledMat W hT)⁻¹ := by
  have hunit := isUnit_real_smul_add_I_smul hW.isHermitian hT hα
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← invSqrt_conj_linear_add hT α]
  calc (posDefInvSqrt hT * ((α : ℂ) • T + Complex.I • W) * posDefInvSqrt hT) *
          (posDefSqrt hT * ((α : ℂ) • T + Complex.I • W)⁻¹ * posDefSqrt hT)
      = posDefInvSqrt hT * (((α : ℂ) • T + Complex.I • W) *
          (posDefInvSqrt hT * posDefSqrt hT) * ((α : ℂ) • T + Complex.I • W)⁻¹) *
          posDefSqrt hT := by simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * (((α : ℂ) • T + Complex.I • W) *
          ((α : ℂ) • T + Complex.I • W)⁻¹) * posDefSqrt hT := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * posDefSqrt hT := by
          rw [mul_inv_self_of_isUnit hunit, Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hT

private lemma sqrt_conj_inv_linear_sub {W T : Matrix n n ℂ}
    (hW : W.PosDef) (hT : T.PosDef) {α : ℝ} (hα : α ≠ 0) :
    posDefSqrt hT * ((α : ℂ) • T - Complex.I • W)⁻¹ * posDefSqrt hT =
      ((α : ℂ) • (1 : Matrix n n ℂ) - Complex.I • scaledMat W hT)⁻¹ := by
  have hunit := isUnit_real_smul_sub_I_smul hW.isHermitian hT hα
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← invSqrt_conj_linear_sub hT α]
  calc (posDefInvSqrt hT * ((α : ℂ) • T - Complex.I • W) * posDefInvSqrt hT) *
          (posDefSqrt hT * ((α : ℂ) • T - Complex.I • W)⁻¹ * posDefSqrt hT)
      = posDefInvSqrt hT * (((α : ℂ) • T - Complex.I • W) *
          (posDefInvSqrt hT * posDefSqrt hT) * ((α : ℂ) • T - Complex.I • W)⁻¹) *
          posDefSqrt hT := by simp only [Matrix.mul_assoc]
    _ = posDefInvSqrt hT * (((α : ℂ) • T - Complex.I • W) *
          ((α : ℂ) • T - Complex.I • W)⁻¹) * posDefSqrt hT := by
          rw [posDefInvSqrt_mul_posDefSqrt hT, Matrix.mul_one]
    _ = posDefInvSqrt hT * posDefSqrt hT := by
          rw [mul_inv_self_of_isUnit hunit, Matrix.mul_one]
    _ = 1 := posDefInvSqrt_mul_posDefSqrt hT

/-- Exact similarity transformation `S * B_III * S⁻¹ = methodIIIHat W₁ W₂ hT α` for Method III
with `S = T⁻¹ᐟ² (α T - i W₁)` (`OA-MP-DKS.tex`, line 329). -/
theorem methodIIIB_similarity_hat {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    let S := posDefInvSqrt hT * ((α : ℂ) • T - Complex.I • W₁)
    IsUnit S ∧
      S * Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α) * S⁻¹ =
        methodIIIHat W₁ W₂ hT α := by
  intro S
  have hα_ne : α ≠ 0 := by linarith
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁) :=
    isUnit_real_smul_sub_I_smul hW₁.isHermitian hT hα_ne
  have h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂) :=
    isUnit_real_smul_add_I_smul hW₂.isHermitian hT hα_ne
  have hS : IsUnit S := (posDefInvSqrt_isUnit hT).mul h1
  have hS_inv : S⁻¹ = ((α : ℂ) • T - Complex.I • W₁)⁻¹ * posDefSqrt hT := by
    rw [show S = posDefInvSqrt hT * ((α : ℂ) • T - Complex.I • W₁) from rfl,
      inv_mul_of_isUnit (posDefInvSqrt_isUnit hT) h1, posDefInvSqrt_inv hT]
  refine ⟨hS, ?_⟩
  rw [hS_inv, methodIIIB_exact_eq h1 h2 hT.isUnit h12α]
  set A₁ : Matrix n n ℂ := (α : ℂ) • T - Complex.I • W₁
  set A₂ : Matrix n n ℂ := (α : ℂ) • T + Complex.I • W₂
  set B₁ : Matrix n n ℂ := ((α - 1 : ℝ) : ℂ) • T + Complex.I • W₁
  set B₂ : Matrix n n ℂ := ((α - 1 : ℝ) : ℂ) • T - Complex.I • W₂
  have hrhs :
      (posDefInvSqrt hT * B₂ * posDefInvSqrt hT) * (posDefSqrt hT * A₂⁻¹ * posDefSqrt hT) *
        ((posDefInvSqrt hT * B₁ * posDefInvSqrt hT) * (posDefSqrt hT * A₁⁻¹ * posDefSqrt hT)) =
      posDefInvSqrt hT * B₂ * A₂⁻¹ * B₁ * A₁⁻¹ * posDefSqrt hT := by
    calc (posDefInvSqrt hT * B₂ * posDefInvSqrt hT) * (posDefSqrt hT * A₂⁻¹ * posDefSqrt hT) *
            ((posDefInvSqrt hT * B₁ * posDefInvSqrt hT) * (posDefSqrt hT * A₁⁻¹ * posDefSqrt hT))
        = posDefInvSqrt hT * B₂ * (posDefInvSqrt hT * posDefSqrt hT) * A₂⁻¹ *
            (posDefSqrt hT * posDefInvSqrt hT) * B₁ * (posDefInvSqrt hT * posDefSqrt hT) *
            A₁⁻¹ * posDefSqrt hT := by simp only [Matrix.mul_assoc]
      _ = posDefInvSqrt hT * B₂ * A₂⁻¹ * B₁ * A₁⁻¹ * posDefSqrt hT := by
            rw [posDefInvSqrt_mul_posDefSqrt hT, posDefSqrt_mul_posDefInvSqrt hT,
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  have hmid : (posDefInvSqrt hT * A₁) * (A₁⁻¹ * B₂ * A₂⁻¹ * B₁) * (A₁⁻¹ * posDefSqrt hT) =
      (posDefInvSqrt hT * B₂ * posDefInvSqrt hT) * (posDefSqrt hT * A₂⁻¹ * posDefSqrt hT) *
        ((posDefInvSqrt hT * B₁ * posDefInvSqrt hT) * (posDefSqrt hT * A₁⁻¹ * posDefSqrt hT)) := by
    calc (posDefInvSqrt hT * A₁) * (A₁⁻¹ * B₂ * A₂⁻¹ * B₁) * (A₁⁻¹ * posDefSqrt hT)
        = posDefInvSqrt hT * (A₁ * A₁⁻¹) * B₂ * A₂⁻¹ * B₁ * A₁⁻¹ * posDefSqrt hT := by
            simp only [Matrix.mul_assoc]
      _ = posDefInvSqrt hT * B₂ * A₂⁻¹ * B₁ * A₁⁻¹ * posDefSqrt hT := by
            rw [mul_inv_self_of_isUnit h1, Matrix.mul_one]
      _ = _ := hrhs.symm
  rw [hmid, invSqrt_conj_linear_sub hT (α - 1), sqrt_conj_inv_linear_add hW₂ hT hα_ne,
    invSqrt_conj_linear_add hT (α - 1), sqrt_conj_inv_linear_sub hW₁ hT hα_ne, methodIIIHat_def]

/-- **Method III eigenvalue and norm bound (`OA-MP-DKS.tex`, line 331)**: for all `1 ≤ α`, every
eigenvalue `μ` of `B_III` satisfies
`‖μ‖ ≤ ‖B̂_III‖ ≤ √(((α - 1)² + ‖Ŵ₂‖²)/(α² + ‖Ŵ₂‖²)) √(((α - 1)² + ‖Ŵ₁‖²)/(α² + ‖Ŵ₁‖²)) < 1`. -/
theorem methodIIIB_eigenvalue_bound [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α)
      (methodIIINExact W₁ W₂ T α) *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖methodIIIHat W₁ W₂ hT α‖ ∧
      ‖methodIIIHat W₁ W₂ hT α‖ ≤
        Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) *
          Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₁ hT‖ ^ 2) / (α ^ 2 + ‖scaledMat W₁ hT‖ ^ 2)) ∧
      Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) *
        Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₁ hT‖ ^ 2) /
          (α ^ 2 + ‖scaledMat W₁ hT‖ ^ 2)) < 1 := by
  obtain ⟨hS, hsim⟩ := methodIIIB_similarity_hat hW₁ hW₂ hT hα
  exact ⟨eigenvalue_norm_le_l2_opNorm hS hsim hv heig,
    l2_opNorm_methodIII_hat_le (scaledMat_posDef hW₁ hT) (scaledMat_posDef hW₂ hT) hα,
    methodIII_hat_bound_lt_one (scaledMat W₁ hT) (scaledMat W₂ hT) hα⟩

/-- **One-sided Method III bound (`OA-MP-DKS.tex`, line 335)**: for all `1 ≤ α`,
`‖methodIIIHat W₁ W₂ hT α‖ ^ 2 ≤ ((α - 1)² + ‖Ŵ₂‖²)/(α² + ‖Ŵ₂‖²) = 1 - (2α - 1)/(α² + ‖Ŵ₂‖²)`.
-/
theorem methodIII_one_sided_hat_bound [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    ‖methodIIIHat W₁ W₂ hT α‖ ^ 2 ≤
      1 - (2 * α - 1) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) := by
  have hhat := l2_opNorm_methodIII_hat_le (scaledMat_posDef hW₁ hT) (scaledMat_posDef hW₂ hT) hα
  rw [← methodIIIHat_def] at hhat
  have hf1_nonneg : 0 ≤ Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₁ hT‖ ^ 2) /
      (α ^ 2 + ‖scaledMat W₁ hT‖ ^ 2)) := Real.sqrt_nonneg _
  have hf2_nonneg : 0 ≤ Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) /
      (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) := Real.sqrt_nonneg _
  have hf1_le : Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₁ hT‖ ^ 2) /
      (α ^ 2 + ‖scaledMat W₁ hT‖ ^ 2)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (methodIII_one_sided_bound_sq hα).2
  have hle_sqrt : ‖methodIIIHat W₁ W₂ hT α‖ ≤
      Real.sqrt (((α - 1) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) :=
    hhat.trans (by nlinarith)
  have hsq : ‖methodIIIHat W₁ W₂ hT α‖ ^ 2 ≤
      ((α - 1) ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
    rwa [Real.sq_sqrt (by positivity)] at hpow
  rwa [(methodIII_one_sided_bound_sq hα).1] at hsq

/-- Specialization at `α = 1` (`OA-MP-DKS.tex`, line 343):
`‖methodIIIHat W₁ W₂ hT 1‖ ≤ (√(1 + ‖Ŵ₂‖⁻²))⁻¹`. -/
theorem methodIII_bound_at_one [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    ‖methodIIIHat W₁ W₂ hT 1‖ ≤ (Real.sqrt (1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ)))⁻¹ := by
  have hsq := methodIII_one_sided_hat_bound hW₁ hW₂ hT le_rfl
  have hpos : 0 < ‖scaledMat W₂ hT‖ := posDef_l2_opNorm_pos (scaledMat_posDef hW₂ hT)
  have hz : ‖scaledMat W₂ hT‖ ^ (-2 : ℤ) = (‖scaledMat W₂ hT‖ ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
  have heq : 1 - (2 * (1 : ℝ) - 1) / (1 ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) =
      (1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹ := by
    rw [hz]
    field_simp [hpos.ne']
    ring
  rw [heq] at hsq
  calc ‖methodIIIHat W₁ W₂ hT 1‖ = Real.sqrt (‖methodIIIHat W₁ W₂ hT 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ))⁻¹) := Real.sqrt_le_sqrt hsq
    _ = (Real.sqrt (1 + ‖scaledMat W₂ hT‖ ^ (-2 : ℤ)))⁻¹ := Real.sqrt_inv _

/-- Global minimization of the one-sided Method III bound at `α₀ = 1/2 + √(1/4 + ‖Ŵ₂‖²)`
(repairing the `1/2` radicand and `‖W₂‖` typo in `OA-MP-DKS.tex`, line 337). -/
theorem methodIII_optimal_alpha {W₂ T : Matrix n n ℂ} (hT : T.PosDef) :
    let α₀ := 1 / 2 + Real.sqrt (1 / 4 + ‖scaledMat W₂ hT‖ ^ 2)
    1 ≤ α₀ ∧
      ∀ α : ℝ, 1 - (2 * α₀ - 1) / (α₀ ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) ≤
        1 - (2 * α - 1) / (α ^ 2 + ‖scaledMat W₂ hT‖ ^ 2) :=
  ⟨one_le_methodIII_minimizer _, fun α ↦ methodIII_minimizer_le ‖scaledMat W₂ hT‖ α⟩

/-- **Asymptotic-choice Method III contraction bound (`OA-MP-DKS.tex`, line 339)**: when
`1 ≤ ‖Ŵ₂‖`, setting `α = ‖Ŵ₂‖` gives `‖B̂_III‖ ≤ √(1 - ‖Ŵ₂‖ / (‖Ŵ₂‖² + ‖Ŵ₂‖²)) ≤
1 - (4 * ‖Ŵ₂‖)⁻¹`. -/
theorem methodIII_bound_at_scaled_norm [Nonempty n] {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) (hge : 1 ≤ ‖scaledMat W₂ hT‖) :
    ‖methodIIIHat W₁ W₂ hT ‖scaledMat W₂ hT‖‖ ≤
        Real.sqrt (1 - ‖scaledMat W₂ hT‖ /
          (‖scaledMat W₂ hT‖ ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) ∧
      Real.sqrt (1 - ‖scaledMat W₂ hT‖ /
          (‖scaledMat W₂ hT‖ ^ 2 + ‖scaledMat W₂ hT‖ ^ 2)) ≤
        1 - (4 * ‖scaledMat W₂ hT‖)⁻¹ := by
  set c : ℝ := ‖scaledMat W₂ hT‖
  have hc_pos : 0 < c := by linarith
  have hden_pos : 0 < c ^ 2 + c ^ 2 := by positivity
  have hsq : ‖methodIIIHat W₁ W₂ hT c‖ ^ 2 ≤ 1 - c / (c ^ 2 + c ^ 2) := by
    have h1 := methodIII_one_sided_hat_bound hW₁ hW₂ hT hge
    have hnum : c ≤ 2 * c - 1 := by linarith
    have hdiv : c / (c ^ 2 + c ^ 2) ≤ (2 * c - 1) / (c ^ 2 + c ^ 2) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    linarith
  have hrad_nn : 0 ≤ 1 - c / (c ^ 2 + c ^ 2) := by
    have hc_le : c ≤ c ^ 2 + c ^ 2 := by nlinarith
    have hle1 : c / (c ^ 2 + c ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hc_le
    linarith
  have hrhs_nn : 0 ≤ 1 - (4 * c)⁻¹ := by
    have h4c : (1 : ℝ) ≤ 4 * c := by linarith
    have hinv : (4 * c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4c
    linarith
  refine ⟨?_, ?_⟩
  · calc ‖methodIIIHat W₁ W₂ hT c‖ = Real.sqrt (‖methodIIIHat W₁ W₂ hT c‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 - c / (c ^ 2 + c ^ 2)) := Real.sqrt_le_sqrt hsq
  · rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    have hid : 1 - c / (c ^ 2 + c ^ 2) ≤ (1 - (4 * c)⁻¹) ^ 2 := by
      have hfrac : c / (c ^ 2 + c ^ 2) = 1 / (2 * c) := by
        field_simp [hc_pos.ne']
        ring
      have hsq_exp : (1 - (4 * c)⁻¹) ^ 2 = 1 - 1 / (2 * c) + (16 * c ^ 2)⁻¹ := by
        field_simp [hc_pos.ne']
        ring
      rw [hfrac, hsq_exp]
      have hnn : 0 ≤ (16 * c ^ 2)⁻¹ := by positivity
      linarith
    exact hid

/-- The Method III iteration matrix has spectral radius strictly less than `1` for all `1 ≤ α`. -/
theorem spectralRadius_methodIIIB_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    spectralRadius ℂ
      (Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α)) < 1 := by
  set B := Matrix.splittingIterMatrix (methodIIIM W₁ W₂ T α) (methodIIINExact W₁ W₂ T α)
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · simp [spectrum.SpectralRadius.of_subsingleton]
  · obtain ⟨hS, hsim⟩ := methodIIIB_similarity_hat hW₁ hW₂ hT hα
    have hnorm : ‖(posDefInvSqrt hT * ((α : ℂ) • T - Complex.I • W₁)) * B *
        (posDefInvSqrt hT * ((α : ℂ) • T - Complex.I • W₁))⁻¹‖ < 1 := by
      rw [hsim, methodIIIHat_def]
      exact (l2_opNorm_methodIII_hat_le (scaledMat_posDef hW₁ hT)
        (scaledMat_posDef hW₂ hT) hα).trans_lt
        (methodIII_hat_bound_lt_one (scaledMat W₁ hT) (scaledMat W₂ hT) hα)
    exact (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one B).mp
      ((Matrix.tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one B).mpr
        ⟨_, hS, hnorm⟩)

/-- Method III converges unconditionally to `(systemMatrix W₁ W₂ T)⁻¹ *ᵥ b` for every `1 ≤ α`,
right-hand side `b`, and initial guess `x₀` (`OA-MP-DKS.tex`, Section 2). -/
theorem methodIII_converges {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α)
    (b x₀ : n → ℂ) :
    Tendsto (fun k : ℕ ↦ (methodIIISweep W₁ W₂ T α b)^[k] x₀)
      atTop (nhds ((systemMatrix W₁ W₂ T)⁻¹ *ᵥ b)) := by
  have hα_ne : α ≠ 0 := by linarith
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have h1 : IsUnit ((α : ℂ) • T - Complex.I • W₁) :=
    isUnit_real_smul_sub_I_smul hW₁.isHermitian hT hα_ne
  have h2 : IsUnit ((α : ℂ) • T + Complex.I • W₂) :=
    isUnit_real_smul_add_I_smul hW₂.isHermitian hT hα_ne
  have hsplit := methodIII_isMatrixSplitting hW₁ hW₂ hT hα
  have hconv := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    hsplit (isUnit_systemMatrix hW₁ hW₂ hT)).mpr
    (spectralRadius_methodIIIB_lt_one hW₁ hW₂ hT hα) b x₀
  have hfun : ∀ k : ℕ, (methodIIISweep W₁ W₂ T α b)^[k] x₀ =
      (Matrix.splittingStep (methodIIIM W₁ W₂ T α)
        (methodIIINExact W₁ W₂ T α) b)^[k] x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          methodIIISweep_eq_splittingStep h1 h2 hT.isUnit h12α]
  exact hconv.congr fun k ↦ (hfun k).symm

/-- Every eigenvalue `μ` of the Method III preconditioned matrix `methodIIIM⁻¹ * systemMatrix`
lies in the open unit disk centered at `1` for all `1 ≤ α`. -/
theorem methodIII_precond_eigenvalue_dist_lt_one {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α : ℝ} (hα : 1 ≤ α)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : ((methodIIIM W₁ W₂ T α)⁻¹ * systemMatrix W₁ W₂ T) *ᵥ v = μ • v) :
    ‖μ - 1‖ < 1 := by
  by_cases hn : Nonempty n
  · obtain ⟨hS, hsim⟩ := methodIIIB_similarity_hat hW₁ hW₂ hT hα
    have hlt : ‖methodIIIHat W₁ W₂ hT α‖ < 1 := by
      rw [methodIIIHat_def]
      exact (l2_opNorm_methodIII_hat_le (scaledMat_posDef hW₁ hT)
        (scaledMat_posDef hW₂ hT) hα).trans_lt
        (methodIII_hat_bound_lt_one (scaledMat W₁ hT) (scaledMat W₂ hT) hα)
    exact precond_eigenvalue_dist_lt_one_of_iter (methodIII_isMatrixSplitting hW₁ hW₂ hT hα)
      hS hsim hlt hv heig
  · exfalso
    apply hv
    funext i
    exact (not_nonempty_iff.mp hn).elim i

end MethodIIIConvergence

end Papers.arxiv_2110_00537
