module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_10932.GaussianGW
public import Papers.arxiv_2110_10932.SubspaceDetour
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Covariance

/-!
# Auxiliary Basis, Schur Complement, and Gaussian Invariance Results

This module supplies the orthonormal subspace block-basis machinery, Schur-complement conditional
Gaussian disintegrations, matrix inverse identities, block-covariance identities, and
translation/isometry invariance lemmas for `Papers/arxiv_2110_10932/Gaussians.lean` (Section 3.3,
`neurips_2021.tex:312-367`, and Appendix A.2, `appendix.tex:91-271`).

## Main declarations

* `Papers.arxiv_2110_10932.orthBasisMatrix`, `orthBasisSwapMatrix`, `basisSubspace`,
  `basisSubspaceEquiv`, `orthBasisSubspaceEquiv`, `subspaceSchur`, `gaussianSubspaceCondMean`,
  `gaussian_subspace_marginals_and_cond`: orthonormal block-basis coordinates, orthogonal
  projections, Schur-complement conditional covariance, and regular conditional Gaussian kernels.
* `Papers.arxiv_2110_10932.det_ne_zero_of_mul_posDef_mul_transpose`,
  `inv_transpose_mul_inv_eq`, `blockLowerTriangular_mul_cov_mul_transpose`,
  `miFactorMatrix_mul_cov_mul_transpose`: matrix inverse and block-covariance identities for
  Proposition 3 and Proposition 4.
* `Papers.arxiv_2110_10932.gaussianRestrictedGWSq_eq_centered`,
  `gaussianRestrictedGWSq_optimal_affine`, `isGWOptimalCoupling_map_equiv`,
  `prod_multivariateGaussian_eq_fromBlocks`,
  `crossCovMatrix_map_sumEquivProd_multivariateGaussian`, `mkFiberMap`, `mkFiberKernel`,
  `mkSubspaceFiberVal`, `mkSubspaceFiberKernel`: translation/isometry equivariance, joint
  Gaussian product/cross-covariance identities, and conditional fiber kernels.

## Source correspondence

* `neurips_2021.tex:312-319`, `appendix.tex:91-99`: orthonormal block decomposition and Schur
  complement conditional Gaussian laws (`gaussian_subspace_marginals_and_cond`).
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory Matrix ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder

/-! ### 1. Orthonormal Subspace Block Basis and Conditional Gaussians -/

section SubspaceBlockBasis

/-- Concatenated orthonormal basis matrix `V_μ = [V_E | V_{E^\bot}]`. -/
def orthBasisMatrix {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin p) (Fin k ⊕ Fin r) ℝ :=
  Matrix.fromCols V_E V_Ebot

lemma orthBasisMatrix_def {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) :
    orthBasisMatrix V_E V_Ebot = Matrix.fromCols V_E V_Ebot := by rfl

/-- Swapped-block orthonormal basis matrix `[V_{E^\bot} | V_E]`, aligning the `E^\bot` block with
`Sum.inl` and the conditioning `E` block with `Sum.inr` in `EuclideanSpace.gaussianCondKernel`. -/
def orthBasisSwapMatrix {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin p) (Fin r ⊕ Fin k) ℝ :=
  Matrix.fromCols V_Ebot V_E

lemma orthBasisSwapMatrix_def {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) :
    orthBasisSwapMatrix V_E V_Ebot = Matrix.fromCols V_Ebot V_E := by rfl

/-- Subspace `E ⊆ ℝ^p` spanned by the columns of `V_E`. -/
def basisSubspace {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  LinearMap.range V_E.toEuclideanLin

lemma basisSubspace_def {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) :
    basisSubspace V_E = LinearMap.range V_E.toEuclideanLin := by rfl

lemma basisSubspace_eq_span_cols {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) :
    basisSubspace V_E =
      Submodule.span ℝ
        (Set.range fun j : Fin k ↦ V_E.toEuclideanLin (EuclideanSpace.single j 1)) := by
  rw [basisSubspace_def]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have hy : y = ∑ j : Fin k, y j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hy, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range_self _ _

/-- Schur complement `Σ / Σ_E = Σ_{E^\bot} - Σ_{E^\bot E} Σ_E⁻¹ Σ_{E E^\bot}` of `S` with respect
to `(V_E, V_{E^\bot})` (`neurips_2021.tex:317`). -/
def subspaceSchur {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  V_Ebotᵀ * S * V_Ebot -
    (V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹ * (V_Eᵀ * S * V_Ebot)

lemma subspaceSchur_def {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    subspaceSchur V_E V_Ebot S =
      V_Ebotᵀ * S * V_Ebot -
        (V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹ * (V_Eᵀ * S * V_Ebot) := by rfl

private lemma orthBasis_transpose_mul_eq {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ} :
    (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot =
      Matrix.fromBlocks (V_Eᵀ * V_E) (V_Eᵀ * V_Ebot) (V_Ebotᵀ * V_E) (V_Ebotᵀ * V_Ebot) := by
  rw [orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]

private lemma orthBasis_mul_transpose_eq {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ} :
    orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ =
      V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ := by
  rw [orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

lemma orthBasis_fst_orth {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    V_Eᵀ * V_E = 1 := by
  rw [orthBasis_transpose_mul_eq, ← Matrix.fromBlocks_one] at h
  exact congrArg Matrix.toBlocks₁₁ h

lemma orthBasis_snd_orth {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    V_Ebotᵀ * V_Ebot = 1 := by
  rw [orthBasis_transpose_mul_eq, ← Matrix.fromBlocks_one] at h
  exact congrArg Matrix.toBlocks₂₂ h

lemma orthBasis_fst_snd_zero {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    V_Eᵀ * V_Ebot = 0 := by
  rw [orthBasis_transpose_mul_eq, ← Matrix.fromBlocks_one] at h
  exact congrArg Matrix.toBlocks₁₂ h

lemma orthBasis_snd_fst_zero {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    V_Ebotᵀ * V_E = 0 := by
  rw [orthBasis_transpose_mul_eq, ← Matrix.fromBlocks_one] at h
  exact congrArg Matrix.toBlocks₂₁ h

lemma orthBasis_mul_transpose {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1) :
    V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ = 1 := by
  rwa [← orthBasis_mul_transpose_eq]

lemma orthBasisSwap_orth {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    (orthBasisSwapMatrix V_E V_Ebot)ᵀ * orthBasisSwapMatrix V_E V_Ebot = 1 := by
  rw [orthBasisSwapMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    orthBasis_snd_orth h, orthBasis_snd_fst_zero h, orthBasis_fst_snd_zero h, orthBasis_fst_orth h,
    Matrix.fromBlocks_one]

lemma orthBasisSwap_comp {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1) :
    orthBasisSwapMatrix V_E V_Ebot * (orthBasisSwapMatrix V_E V_Ebot)ᵀ = 1 := by
  rw [orthBasisSwapMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, add_comm]
  exact orthBasis_mul_transpose h

lemma card_eq_add_of_orth {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1) :
    p = k + r := by
  have htr : ((orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot).trace =
      (orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ).trace :=
    Matrix.trace_mul_comm _ _
  rw [h1, h2, Matrix.trace_one, Matrix.trace_one, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at htr
  exact_mod_cast htr.symm

lemma orthBasis_cov_eq_fromBlocks {p k r : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    (orthBasisMatrix V_E V_Ebot)ᵀ * S * orthBasisMatrix V_E V_Ebot =
      Matrix.fromBlocks (V_Eᵀ * S * V_E) (V_Eᵀ * S * V_Ebot)
        (V_Ebotᵀ * S * V_E) (V_Ebotᵀ * S * V_Ebot) := by
  rw [orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul,
    Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul,
    Matrix.fromCols_fromRows_eq_fromBlocks]

lemma toEuclideanLin_mul {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ)
    (x : EuclideanSpace ℝ ν) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  change (Matrix.toLpLin 2 2 (A * B)) x = (Matrix.toLpLin 2 2 A) ((Matrix.toLpLin 2 2 B) x)
  rw [Matrix.toLpLin_mul_same]
  rfl

lemma toEuclideanLin_add {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  change (Matrix.toLpLin 2 2 (A + B)) x = (Matrix.toLpLin 2 2 A) x + (Matrix.toLpLin 2 2 B) x
  rw [map_add, LinearMap.add_apply]

lemma toEuclideanLin_sub {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  change (Matrix.toLpLin 2 2 (A - B)) x = (Matrix.toLpLin 2 2 A) x - (Matrix.toLpLin 2 2 B) x
  rw [map_sub, LinearMap.sub_apply]

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h]
  simpa only [real_inner_comm] using LinearMap.adjoint_inner_right A.toEuclideanLin y x

lemma orthogonal_basisSubspace_eq {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1) :
    (basisSubspace V_E)ᗮ = basisSubspace V_Ebot := by
  have h12 : V_Ebotᵀ * V_E = 0 := orthBasis_snd_fst_zero h1
  have hcomp : V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ = 1 := orthBasis_mul_transpose h2
  ext y
  rw [Submodule.mem_orthogonal, basisSubspace_def, basisSubspace_def]
  constructor
  · intro hy
    have hVEy : V_Eᵀ.toEuclideanLin y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_toEuclideanLin_transpose, real_inner_comm]
      exact hy _ (LinearMap.mem_range_self _ _)
    refine ⟨V_Ebotᵀ.toEuclideanLin y, ?_⟩
    calc V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin y)
        = V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin y) +
            V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin y) := by rw [hVEy, map_zero, zero_add]
      _ = (V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ).toEuclideanLin y := by
            rw [map_add, LinearMap.add_apply, ← toEuclideanLin_mul, ← toEuclideanLin_mul]
      _ = y := by rw [hcomp, Matrix.toLpLin_one, LinearMap.id_apply]
  · rintro ⟨w, rfl⟩ _ ⟨u, rfl⟩
    rw [← inner_toEuclideanLin_transpose, ← toEuclideanLin_mul, h12, map_zero, LinearMap.zero_apply,
      inner_zero_left]

lemma orthogonalProjectionOnto_basisSubspace {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    ((basisSubspace V_E).orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin p)) =
      V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin x) := by
  have hcomp : V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ = 1 := orthBasis_mul_transpose h2
  have hmemE : V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin x) ∈ basisSubspace V_E :=
    LinearMap.mem_range_self _ _
  have hmemBot : V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin x) ∈ (basisSubspace V_E)ᗮ := by
    rw [orthogonal_basisSubspace_eq h1 h2]
    exact LinearMap.mem_range_self _ _
  have hsum : x = V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin x) +
      V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin x) := by
    calc x = (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x := by simp
      _ = (V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ).toEuclideanLin x := by rw [hcomp]
      _ = _ := by rw [map_add, LinearMap.add_apply, toEuclideanLin_mul, toEuclideanLin_mul]
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hmemE hmemBot hsum

lemma orthogonal_orthogonalProjectionOnto_basisSubspace {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    ((basisSubspace V_E)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin p)) =
      V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin x) := by
  have hcomp : V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ = 1 := orthBasis_mul_transpose h2
  have hmemE : V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin x) ∈ (basisSubspace V_E)ᗮᗮ :=
    (basisSubspace V_E).le_orthogonal_orthogonal (LinearMap.mem_range_self _ _)
  have hmemBot : V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin x) ∈ (basisSubspace V_E)ᗮ := by
    rw [orthogonal_basisSubspace_eq h1 h2]
    exact LinearMap.mem_range_self _ _
  have hsum : x = V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin x) +
      V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin x) := by
    calc x = (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x := by simp
      _ = (V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ).toEuclideanLin x := by rw [hcomp]
      _ = _ := by
        rw [map_add, LinearMap.add_apply, toEuclideanLin_mul, toEuclideanLin_mul, add_comm]
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hmemBot hmemE hsum

private lemma norm_orthCols_toEuclideanLin {p k : ℕ} {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : Vᵀ * V = 1) (y : EuclideanSpace ℝ (Fin k)) : ‖V.toEuclideanLin y‖ = ‖y‖ := by
  have hn : ‖V.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_toEuclideanLin_transpose, ← toEuclideanLin_mul, hV, Matrix.toLpLin_one,
      LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn

/-- Linear isometric equivalence `basisSubspace V_E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)` induced by
the orthonormal columns `V_E` (`V_Eᵀ * V_E = 1`). -/
def basisSubspaceEquiv {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) (hVE : V_Eᵀ * V_E = 1) :
    basisSubspace V_E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := V_Eᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin p))
  invFun y := ⟨V_E.toEuclideanLin y, LinearMap.mem_range_self _ y⟩
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  left_inv x := by
    apply Subtype.ext
    rcases x.2 with ⟨y, hy⟩
    change V_E.toEuclideanLin (V_Eᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin p))) = x
    rw [← hy, ← toEuclideanLin_mul, ← toEuclideanLin_mul, Matrix.mul_assoc, hVE, Matrix.mul_one]
  right_inv y := by
    change V_Eᵀ.toEuclideanLin (V_E.toEuclideanLin y) = y
    rw [← toEuclideanLin_mul, hVE, Matrix.toLpLin_one, LinearMap.id_apply]
  norm_map' x := by
    rcases x.2 with ⟨y, hy⟩
    change ‖V_Eᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin p))‖ = ‖(x : EuclideanSpace ℝ (Fin p))‖
    rw [← hy, ← toEuclideanLin_mul, hVE, Matrix.toLpLin_one, LinearMap.id_apply]
    exact (norm_orthCols_toEuclideanLin hVE y).symm

@[simp]
lemma basisSubspaceEquiv_apply {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) (hVE : V_Eᵀ * V_E = 1)
    (x : basisSubspace V_E) :
    basisSubspaceEquiv V_E hVE x = V_Eᵀ.toEuclideanLin (x : EuclideanSpace ℝ (Fin p)) := by rfl

@[simp]
lemma basisSubspaceEquiv_symm_coe {p k : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ) (hVE : V_Eᵀ * V_E = 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    ((basisSubspaceEquiv V_E hVE).symm y : EuclideanSpace ℝ (Fin p)) = V_E.toEuclideanLin y := by
  rfl

/-- Linear isometric equivalence `(basisSubspace V_E)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)` induced by
the complementary orthonormal columns `V_{E^\bot}`. -/
def orthBasisSubspaceEquiv {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1) :
    (basisSubspace V_E)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun z := V_Ebotᵀ.toEuclideanLin (z : EuclideanSpace ℝ (Fin p))
  invFun w := ⟨V_Ebot.toEuclideanLin w, by
    rw [orthogonal_basisSubspace_eq h1 h2]; exact LinearMap.mem_range_self _ w⟩
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  left_inv z := by
    apply Subtype.ext
    have hz : (z : EuclideanSpace ℝ (Fin p)) ∈ basisSubspace V_Ebot := by
      rw [← orthogonal_basisSubspace_eq h1 h2]; exact z.2
    rcases hz with ⟨w, hw⟩
    change V_Ebot.toEuclideanLin (V_Ebotᵀ.toEuclideanLin (z : EuclideanSpace ℝ (Fin p))) = z
    rw [← hw, ← toEuclideanLin_mul, ← toEuclideanLin_mul, Matrix.mul_assoc,
      orthBasis_snd_orth h1, Matrix.mul_one]
  right_inv w := by
    change V_Ebotᵀ.toEuclideanLin (V_Ebot.toEuclideanLin w) = w
    rw [← toEuclideanLin_mul, orthBasis_snd_orth h1, Matrix.toLpLin_one, LinearMap.id_apply]
  norm_map' z := by
    have hz : (z : EuclideanSpace ℝ (Fin p)) ∈ basisSubspace V_Ebot := by
      rw [← orthogonal_basisSubspace_eq h1 h2]; exact z.2
    rcases hz with ⟨w, hw⟩
    change ‖V_Ebotᵀ.toEuclideanLin (z : EuclideanSpace ℝ (Fin p))‖ =
      ‖(z : EuclideanSpace ℝ (Fin p))‖
    rw [← hw, ← toEuclideanLin_mul, orthBasis_snd_orth h1, Matrix.toLpLin_one, LinearMap.id_apply]
    exact (norm_orthCols_toEuclideanLin (orthBasis_snd_orth h1) w).symm

@[simp]
lemma orthBasisSubspaceEquiv_apply {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (z : (basisSubspace V_E)ᗮ) :
    orthBasisSubspaceEquiv V_E V_Ebot h1 h2 z =
      V_Ebotᵀ.toEuclideanLin (z : EuclideanSpace ℝ (Fin p)) := by rfl

@[simp]
lemma orthBasisSubspaceEquiv_symm_coe {p k r : ℕ} (V_E : Matrix (Fin p) (Fin k) ℝ)
    (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (w : EuclideanSpace ℝ (Fin r)) :
    ((orthBasisSubspaceEquiv V_E V_Ebot h1 h2).symm w : EuclideanSpace ℝ (Fin p)) =
      V_Ebot.toEuclideanLin w := by rfl

lemma basisSubspaceEquiv_orthogonalProjectionOnto {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    basisSubspaceEquiv V_E (orthBasis_fst_orth h1)
        ((basisSubspace V_E).orthogonalProjectionOnto x) = V_Eᵀ.toEuclideanLin x := by
  rw [basisSubspaceEquiv_apply, orthogonalProjectionOnto_basisSubspace h1 h2,
    ← toEuclideanLin_mul, orthBasis_fst_orth h1, Matrix.toLpLin_one, LinearMap.id_apply]

lemma orthBasisSubspaceEquiv_orthogonalProjectionOnto {p k r : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (x : EuclideanSpace ℝ (Fin p)) :
    orthBasisSubspaceEquiv V_E V_Ebot h1 h2
        ((basisSubspace V_E)ᗮ.orthogonalProjectionOnto x) = V_Ebotᵀ.toEuclideanLin x := by
  rw [orthBasisSubspaceEquiv_apply, orthogonal_orthogonalProjectionOnto_basisSubspace h1 h2,
    ← toEuclideanLin_mul, orthBasis_snd_orth h1, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma vecMul_transpose_injective_of_orth {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {V : Matrix m n ℝ} (hV : Vᵀ * V = 1) : Function.Injective Vᵀ.vecMul := by
  intro v₁ v₂ hv
  have h1 : V *ᵥ v₁ = V *ᵥ v₂ := by
    simpa [Matrix.vecMul_transpose] using hv
  have h2 := congrArg (Vᵀ *ᵥ ·) h1
  simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using h2

lemma posDef_subspaceCov {p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} (hS : S.PosDef) (hVE : V_Eᵀ * V_E = 1) :
    (V_Eᵀ * S * V_E).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hS.mul_mul_conjTranspose_same (B := V_Eᵀ) (vecMul_transpose_injective_of_orth hVE)

lemma posDef_orthBasis_cov {p k r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (hS : S.PosDef)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    ((orthBasisMatrix V_E V_Ebot)ᵀ * S * orthBasisMatrix V_E V_Ebot).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hS.mul_mul_conjTranspose_same (B := (orthBasisMatrix V_E V_Ebot)ᵀ)
      (vecMul_transpose_injective_of_orth h1)

lemma posDef_orthBasisSwap_cov {p k r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (hS : S.PosDef)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    ((orthBasisSwapMatrix V_E V_Ebot)ᵀ * S * orthBasisSwapMatrix V_E V_Ebot).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hS.mul_mul_conjTranspose_same (B := (orthBasisSwapMatrix V_E V_Ebot)ᵀ)
      (vecMul_transpose_injective_of_orth (orthBasisSwap_orth h1))

lemma orthBasisSwap_gaussianCondCov {p k r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (hS : S.PosDef) (hVE : V_Eᵀ * V_E = 1) :
    ((orthBasisSwapMatrix V_E V_Ebot)ᵀ * S * orthBasisSwapMatrix V_E V_Ebot).gaussianCondCov =
      subspaceSchur V_E V_Ebot S := by
  let V := orthBasisSwapMatrix V_E V_Ebot
  have hblk : Vᵀ * S * V = Matrix.fromBlocks (V_Ebotᵀ * S * V_Ebot) (V_Ebotᵀ * S * V_E)
      (V_Eᵀ * S * V_Ebot) (V_Eᵀ * S * V_E) := by
    rw [show V = Matrix.fromCols V_Ebot V_E from rfl, Matrix.transpose_fromCols,
      Matrix.fromRows_mul, Matrix.mul_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul,
      Matrix.fromCols_fromRows_eq_fromBlocks]
  have h22 : ((Vᵀ * S * V).submatrix Sum.inr Sum.inr).PosDef := by
    have heq : (Vᵀ * S * V).submatrix Sum.inr Sum.inr = V_Eᵀ * S * V_E := by
      rw [hblk]; ext i j; rfl
    rw [heq]; exact posDef_subspaceCov hS hVE
  rw [Matrix.gaussianCondCov_of_posDef h22, subspaceSchur_def, hblk]
  rfl

lemma posDef_subspaceSchur {p k r : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r) ℝ}
    (hS : S.PosDef)
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1) :
    (subspaceSchur V_E V_Ebot S).PosDef := by
  rw [← orthBasisSwap_gaussianCondCov hS (orthBasis_fst_orth h1)]
  exact (posDef_orthBasisSwap_cov hS h1).gaussianCondCov

private lemma orthBasisSwap_sumEquivProd_fst {p k r : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace.sumEquivProd ((orthBasisSwapMatrix V_E V_Ebot)ᵀ.toEuclideanLin x)).1 =
      V_Ebotᵀ.toEuclideanLin x := by
  ext i
  change ((orthBasisSwapMatrix V_E V_Ebot)ᵀ.toEuclideanLin x) (Sum.inl i) =
    (V_Ebotᵀ.toEuclideanLin x) i
  simp [orthBasisSwapMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma orthBasisSwap_sumEquivProd_snd {p k r : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace.sumEquivProd ((orthBasisSwapMatrix V_E V_Ebot)ᵀ.toEuclideanLin x)).2 =
      V_Eᵀ.toEuclideanLin x := by
  ext j
  change ((orthBasisSwapMatrix V_E V_Ebot)ᵀ.toEuclideanLin x) (Sum.inr j) =
    (V_Eᵀ.toEuclideanLin x) j
  simp [orthBasisSwapMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Gaussian Subspace Marginals and Conditional Kernels** (`neurips_2021.tex:315-319`,
`appendix.tex:97`): pushing `N(m, S)` forward by `(V_Eᵀ, V_{E^\bot}ᵀ)` yields the projected
marginal `N(V_Eᵀ m, S_E)` and conditional Gaussian law `N(m_{E^\bot|E}(x_E), S / S_E)` given by
the Schur complement `subspaceSchur V_E V_Ebot S`, matching `orthCondKernel (basisSubspace V_E) μ`
almost everywhere. -/
theorem gaussian_subspace_marginals_and_cond {p k r₁ : ℕ}
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    (h1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (h2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hS : S.PosDef) :
    let μ := multivariateGaussian m S
    let V_swap := orthBasisSwapMatrix V_E V_Ebot
    let m_swap := V_swapᵀ.toEuclideanLin m
    let S_swap := V_swapᵀ * S * V_swap
    let E := basisSubspace V_E
    let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth h1)
    let eEbot := orthBasisSubspaceEquiv V_E V_Ebot h1 h2
    μ.map V_Eᵀ.toEuclideanLin = multivariateGaussian (V_Eᵀ.toEuclideanLin m) (V_Eᵀ * S * V_E) ∧
      μ.map V_swapᵀ.toEuclideanLin = multivariateGaussian m_swap S_swap ∧
      (V_Eᵀ * S * V_E).PosDef ∧
      S_swap.PosDef ∧
      (subspaceSchur V_E V_Ebot S).PosDef ∧
      S_swap.gaussianCondCov = subspaceSchur V_E V_Ebot S ∧
      condDistrib (fun x ↦ V_Ebotᵀ.toEuclideanLin x) (fun x ↦ V_Eᵀ.toEuclideanLin x) μ =ᵐ[
        μ.map V_Eᵀ.toEuclideanLin] m_swap.gaussianCondKernel S_swap ∧
      (∀ x_E : EuclideanSpace ℝ (Fin k),
        m_swap.gaussianCondKernel S_swap x_E =
          multivariateGaussian
            (V_Ebotᵀ.toEuclideanLin m +
              ((V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹).toEuclideanLin
                (x_E - V_Eᵀ.toEuclideanLin m))
            (subspaceSchur V_E V_Ebot S)) ∧
      (μ.map E.orthogonalProjectionOnto).map eE =
        multivariateGaussian (V_Eᵀ.toEuclideanLin m) (V_Eᵀ * S * V_E) ∧
      ∀ᵐ xE ∂(μ.map E.orthogonalProjectionOnto),
        (orthCondKernel E μ xE).map eEbot = m_swap.gaussianCondKernel S_swap (eE xE) := by
  intro μ V_swap m_swap S_swap E eE eEbot
  have hVE : V_Eᵀ * V_E = 1 := orthBasis_fst_orth h1
  have hS_E : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS hVE
  have hS_swap : S_swap.PosDef := posDef_orthBasisSwap_cov hS h1
  have hSchur : (subspaceSchur V_E V_Ebot S).PosDef := posDef_subspaceSchur hS h1
  have hCondCov : S_swap.gaussianCondCov = subspaceSchur V_E V_Ebot S :=
    orthBasisSwap_gaussianCondCov hS hVE
  have hmapE : μ.map V_Eᵀ.toEuclideanLin =
      multivariateGaussian (V_Eᵀ.toEuclideanLin m) (V_Eᵀ * S * V_E) := by
    simpa only [add_zero, Matrix.transpose_transpose] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS.posSemidef V_Eᵀ 0
  have hmapSwap : μ.map V_swapᵀ.toEuclideanLin = multivariateGaussian m_swap S_swap := by
    simpa only [add_zero, Matrix.transpose_transpose] using
      TauCeti.Probability.map_affine_multivariateGaussian m hS.posSemidef V_swapᵀ 0
  have hX : HasLaw V_swapᵀ.toEuclideanLin (multivariateGaussian m_swap S_swap) μ :=
    ⟨by fun_prop, hmapSwap⟩
  have hcond_swap := TauCeti.Probability.condDistrib_multivariateGaussian
    V_swapᵀ.toEuclideanLin m_swap hX hS_swap.posSemidef
  have hfst_fun : (fun x ↦ (EuclideanSpace.sumEquivProd (V_swapᵀ.toEuclideanLin x)).1) =
      fun x ↦ V_Ebotᵀ.toEuclideanLin x := funext (orthBasisSwap_sumEquivProd_fst V_E V_Ebot)
  have hsnd_fun : (fun x ↦ (EuclideanSpace.sumEquivProd (V_swapᵀ.toEuclideanLin x)).2) =
      fun x ↦ V_Eᵀ.toEuclideanLin x := funext (orthBasisSwap_sumEquivProd_snd V_E V_Ebot)
  rw [hfst_fun, hsnd_fun] at hcond_swap
  have hker_eq : ∀ x_E : EuclideanSpace ℝ (Fin k),
      m_swap.gaussianCondKernel S_swap x_E =
        multivariateGaussian
          (V_Ebotᵀ.toEuclideanLin m +
            ((V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹).toEuclideanLin
              (x_E - V_Eᵀ.toEuclideanLin m))
          (subspaceSchur V_E V_Ebot S) := by
    intro x_E
    have h22 : (S_swap.submatrix Sum.inr Sum.inr).PosDef := by
      have heq : S_swap.submatrix Sum.inr Sum.inr = V_Eᵀ * S * V_E := by
        ext i j; simp [S_swap, V_swap, orthBasisSwapMatrix_def, Matrix.mul_apply]
      rw [heq]; exact hS_E
    rw [EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef m_swap h22 x_E, hCondCov]
    have hm1 : (EuclideanSpace.sumEquivProd m_swap).1 = V_Ebotᵀ.toEuclideanLin m :=
      orthBasisSwap_sumEquivProd_fst V_E V_Ebot m
    have hm2 : (EuclideanSpace.sumEquivProd m_swap).2 = V_Eᵀ.toEuclideanLin m :=
      orthBasisSwap_sumEquivProd_snd V_E V_Ebot m
    have h12 : S_swap.submatrix Sum.inl Sum.inr = V_Ebotᵀ * S * V_E := by
      ext i j; simp [S_swap, V_swap, orthBasisSwapMatrix_def, Matrix.mul_apply]
    have h22' : S_swap.submatrix Sum.inr Sum.inr = V_Eᵀ * S * V_E := by
      ext i j; simp [S_swap, V_swap, orthBasisSwapMatrix_def, Matrix.mul_apply]
    rw [hm1, hm2, h12, h22']
  have hprojE : (μ.map E.orthogonalProjectionOnto).map eE =
      multivariateGaussian (V_Eᵀ.toEuclideanLin m) (V_Eᵀ * S * V_E) := by
    rw [Measure.map_map (by fun_prop) E.orthogonalProjectionOnto.continuous.measurable, ← hmapE]
    refine congrArg (fun f ↦ μ.map f) ?_
    funext x
    exact basisSubspaceEquiv_orthogonalProjectionOnto h1 h2 x
  have horth_ae : ∀ᵐ xE ∂(μ.map E.orthogonalProjectionOnto),
      (orthCondKernel E μ xE).map eEbot = m_swap.gaussianCondKernel S_swap (eE xE) := by
    let η : Kernel E Eᗮ :=
      (m_swap.gaussianCondKernel S_swap).comap eE eE.continuous.measurable |>.map eEbot.symm
    have hcomp_prod : (μ.map E.orthogonalProjectionOnto) ⊗ₘ η = μ.map (subspaceProdEquiv E) := by
      let φ : E × Eᗮ ≃ᵐ EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin r₁) :=
        (eE.toHomeomorph.prodCongr eEbot.toHomeomorph).toMeasurableEquiv
      have hLHS : ((μ.map E.orthogonalProjectionOnto) ⊗ₘ η).map φ =
          (μ.map V_Eᵀ.toEuclideanLin) ⊗ₘ m_swap.gaussianCondKernel S_swap := by
        have hmap_eq : (μ.map E.orthogonalProjectionOnto).map eE = μ.map V_Eᵀ.toEuclideanLin := by
          rw [hprojE, hmapE]
        ext s hs
        rw [Measure.map_apply φ.measurable hs, Measure.compProd_apply (hs.preimage φ.measurable),
          Measure.compProd_apply hs, ← hmap_eq,
          lintegral_map (Kernel.measurable_kernel_prodMk_left hs) eE.continuous.measurable]
        refine lintegral_congr_ae (.of_forall fun xE ↦ ?_)
        dsimp only
        have hηx : η xE = (m_swap.gaussianCondKernel S_swap (eE xE)).map eEbot.symm := by
          simp only [η, Kernel.map_apply _ eEbot.symm.continuous.measurable,
            Kernel.comap_apply]
        rw [hηx, Measure.map_apply eEbot.symm.continuous.measurable
          (measurable_prodMk_left (hs.preimage φ.measurable))]
        congr 1
        ext w
        simp [φ]
      have hRHS : (μ.map (subspaceProdEquiv E)).map φ =
          (μ.map V_Eᵀ.toEuclideanLin) ⊗ₘ m_swap.gaussianCondKernel S_swap := by
        have hL : (φ ∘ subspaceProdEquiv E) =
            (fun y ↦ ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)) ∘
              V_swapᵀ.toEuclideanLin := by
          funext x
          rw [Function.comp_apply, subspaceProdEquiv_apply, Function.comp_apply,
            orthBasisSwap_sumEquivProd_fst, orthBasisSwap_sumEquivProd_snd]
          exact Prod.ext (basisSubspaceEquiv_orthogonalProjectionOnto h1 h2 x)
            (orthBasisSubspaceEquiv_orthogonalProjectionOnto h1 h2 x)
        rw [Measure.map_map φ.measurable (subspaceProdEquiv E).continuous.measurable, hL,
          ← Measure.map_map (by fun_prop) (by fun_prop), hmapSwap,
          m_swap.map_snd_fst_multivariateGaussian hS_swap.posSemidef, hmapE,
          orthBasisSwap_sumEquivProd_snd]
        congr 1
      have hφ := congrArg (Measure.map φ.symm) (hLHS.trans hRHS.symm)
      rw [Measure.map_map φ.symm.measurable φ.measurable,
        Measure.map_map φ.symm.measurable φ.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at hφ
      exact hφ
    have hη_eq : orthCondKernel E μ =ᵐ[μ.map E.orthogonalProjectionOnto] η := by
      have hfst_map : (μ.map (subspaceProdEquiv E)).map Prod.fst =
          μ.map E.orthogonalProjectionOnto := by
        rw [Measure.map_map measurable_fst (subspaceProdEquiv E).continuous.measurable]
        exact congrArg (fun f : EuclideanSpace ℝ (Fin p) → E ↦ μ.map f)
          (funext fun x ↦ by rw [Function.comp_apply, subspaceProdEquiv_apply])
      have heta : (fun z : E × Eᗮ ↦ (z.1, z.2)) = id := funext Prod.eta
      have hη_eq' : (μ.map (subspaceProdEquiv E)).map (fun z : E × Eᗮ ↦ (z.1, z.2)) =
          (μ.map (subspaceProdEquiv E)).map Prod.fst ⊗ₘ η := by
        rw [hfst_map, hcomp_prod, heta, Measure.map_id]
      have h := ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
        (μ := μ.map (subspaceProdEquiv E)) measurable_fst.aemeasurable
        measurable_snd.aemeasurable hη_eq'
      rw [hfst_map, ← orthCondKernel_def E μ] at h
      exact h
    filter_upwards [hη_eq] with xE hxE
    rw [hxE]
    have hηx : η xE = (m_swap.gaussianCondKernel S_swap (eE xE)).map eEbot.symm := by
      simp only [η, Kernel.map_apply _ eEbot.symm.continuous.measurable, Kernel.comap_apply]
    rw [hηx, Measure.map_map eEbot.continuous.measurable eEbot.symm.continuous.measurable,
      LinearIsometryEquiv.self_comp_symm, Measure.map_id]
  exact ⟨hmapE, hmapSwap, hS_E, hS_swap, hSchur, hCondCov, hcond_swap, hker_eq, hprojE, horth_ae⟩

end SubspaceBlockBasis

/-! ### 2. Matrix Inverse Identities and GW Translation/Isometry Equivariance -/

section MatrixAndGWHelpers

lemma det_ne_zero_of_mul_posDef_mul_transpose {k : ℕ}
    {S Λ : Matrix (Fin k) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hΛ : Λ.PosDef) (hcov : T * S * Tᵀ = Λ) : T.det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det hcov
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
  exact hΛ.det_pos.ne hdet

lemma inv_transpose_mul_inv_eq {k : ℕ}
    {S Λ : Matrix (Fin k) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (hΛ : Λ.PosDef) (hcov : T * S * Tᵀ = Λ) :
    (Tᵀ)⁻¹ * S⁻¹ = Λ⁻¹ * T := by
  have hTdet : T.det ≠ 0 := det_ne_zero_of_mul_posDef_mul_transpose hΛ hcov
  have hTu : IsUnit Tᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hΛu : IsUnit Λ.det := isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'
  have h1 : Λ * ((Tᵀ)⁻¹ * S⁻¹) = T := by
    calc Λ * ((Tᵀ)⁻¹ * S⁻¹)
        = (T * S * Tᵀ) * ((Tᵀ)⁻¹ * S⁻¹) := by rw [hcov]
      _ = T * S * ((Tᵀ * (Tᵀ)⁻¹) * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = T * (S * S⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hTu, Matrix.one_mul, Matrix.mul_assoc]
      _ = T := by rw [Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
  calc (Tᵀ)⁻¹ * S⁻¹
      = Λ⁻¹ * (Λ * ((Tᵀ)⁻¹ * S⁻¹)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΛu, Matrix.one_mul]
    _ = Λ⁻¹ * T := by rw [h1]

lemma posDef_inv_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (S⁻¹)ᵀ = S⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    hS.isHermitian.eq]

lemma isCoupling_isGaussian_affine_map {d₁ d₂ : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin d₁)) (m₂ : EuclideanSpace ℝ (Fin d₂))
    {S : Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {T : Matrix (Fin d₂) (Fin d₁) ℝ}
    (hS : S.PosSemidef) (hcov : T * S * Tᵀ = Λ) :
    let f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) :=
      fun x ↦ m₂ + T.toEuclideanLin (x - m₁)
    let γ := (multivariateGaussian m₁ S).map (fun x ↦ (x, f x))
    IsCoupling γ (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) ∧ IsGaussian γ := by
  intro f γ
  have hf_aff : f = fun x ↦ T.toEuclideanLin x + (m₂ - T.toEuclideanLin m₁) := by
    ext x j; simp only [f, map_sub]; abel_nf
  have hf_meas : Measurable f := by rw [hf_aff]; fun_prop
  have hpair_meas : Measurable (fun x ↦ (x, f x)) := measurable_id.prodMk hf_meas
  have hcoupl : IsCoupling γ (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, show γ = (multivariateGaussian m₁ S).map (fun x ↦ (x, f x)) from rfl,
        Measure.map_map measurable_fst hpair_meas]
      exact Measure.map_id
    · rw [Measure.snd, show γ = (multivariateGaussian m₁ S).map (fun x ↦ (x, f x)) from rfl,
        Measure.map_map measurable_snd hpair_meas]
      change (multivariateGaussian m₁ S).map f = multivariateGaussian m₂ Λ
      rw [hf_aff, TauCeti.Probability.map_affine_multivariateGaussian m₁ hS T
        (m₂ - T.toEuclideanLin m₁), hcov]
      congr 1; abel
  have hgauss : IsGaussian γ := by
    let E₁ := EuclideanSpace ℝ (Fin d₁)
    let E₂ := EuclideanSpace ℝ (Fin d₂)
    let L : E₁ →L[ℝ] E₁ × E₂ :=
      (ContinuousLinearMap.id ℝ E₁).prod T.toEuclideanLin.toContinuousLinearMap
    let c : E₁ × E₂ := (0, m₂ - T.toEuclideanLin m₁)
    have hmap : γ = ((multivariateGaussian m₁ S).map L).map (fun z ↦ c + z) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (fun g ↦ (multivariateGaussian m₁ S).map g) ?_
      funext x; apply Prod.ext
      · simp [L, c]
      · simp only [Function.comp_apply, L, c, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', Prod.snd_add]
        rw [add_comm (m₂ - T.toEuclideanLin m₁), ← congrFun hf_aff x]
    rw [hmap]
    infer_instance
  exact ⟨hcoupl, hgauss⟩

private lemma gromovWassersteinDistortion_distSq_map_add {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂))
    (γ : Measure (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    [SFinite γ] :
    gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂)
        (γ.map (fun z ↦ (a + z.1, b + z.2))) =
      gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂) γ := by
  let e : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ≃ᵐ
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
    ((Homeomorph.addLeft a).prodCongr (Homeomorph.addLeft b)).toMeasurableEquiv
  have he : (e : _ → _) = fun z ↦ (a + z.1, b + z.2) := rfl
  have hemb : MeasurableEmbedding (Prod.map (e : _ → _) (e : _ → _)) :=
    e.measurableEmbedding.prodMap e.measurableEmbedding
  rw [← he, gromovWassersteinDistortion_def, gromovWassersteinDistortion_def,
    Measure.map_prod_map γ γ e.measurable e.measurable, hemb.eLpNorm_map_measure]
  refine eLpNorm_congr_ae (.of_forall fun r ↦ ?_)
  simp [e, distSqKernel_apply, add_sub_add_left_eq_sub]

private lemma isGaussian_map_add {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂))
    (γ : Measure (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)))
    [IsGaussian γ] :
    IsGaussian (γ.map (fun z ↦ (a + z.1, b + z.2))) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      (a + z.1, b + z.2)) = fun z ↦ (a, b) + z := funext fun _ ↦ rfl
  rw [hfun]
  infer_instance

lemma gaussianRestrictedGWSq_eq_centered {d₁ d₂ : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin d₁)) (m₂ : EuclideanSpace ℝ (Fin d₂))
    {S : Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS : S.PosSemidef) (hΛ : Λ.PosSemidef) :
    gaussianRestrictedGWSq (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 S) (multivariateGaussian 0 Λ) := by
  have hle (u₁ : EuclideanSpace ℝ (Fin d₁)) (u₂ : EuclideanSpace ℝ (Fin d₂))
      (v₁ : EuclideanSpace ℝ (Fin d₁)) (v₂ : EuclideanSpace ℝ (Fin d₂)) :
      gaussianRestrictedGWSq (multivariateGaussian v₁ S) (multivariateGaussian v₂ Λ) ≤
        gaussianRestrictedGWSq (multivariateGaussian u₁ S) (multivariateGaussian u₂ Λ) := by
    refine le_gaussianRestrictedGWSq fun γ hγ hG ↦ ?_
    have _ := hG
    let γ' := γ.map (fun z ↦ ((v₁ - u₁) + z.1, (v₂ - u₂) + z.2))
    have hG' : IsGaussian γ' := isGaussian_map_add _ _ γ
    have hc' : IsCoupling γ' (multivariateGaussian v₁ S) (multivariateGaussian v₂ Λ) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, show γ' = _ from rfl, Measure.map_map measurable_fst (by fun_prop)]
        change γ.map (fun z ↦ (v₁ - u₁) + z.1) = _
        have hcomp : (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
            (v₁ - u₁) + z.1) = (fun x ↦ (1 : Matrix (Fin d₁) (Fin d₁) ℝ).toEuclideanLin x +
              (v₁ - u₁)) ∘ Prod.fst := by
          funext z; simp [add_comm]
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, hγ.fst_eq,
          TauCeti.Probability.map_affine_multivariateGaussian u₁ hS 1 (v₁ - u₁)]
        simp [add_sub_cancel]
      · rw [Measure.snd, show γ' = _ from rfl, Measure.map_map measurable_snd (by fun_prop)]
        change γ.map (fun z ↦ (v₂ - u₂) + z.2) = _
        have hcomp : (fun z : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
            (v₂ - u₂) + z.2) = (fun y ↦ (1 : Matrix (Fin d₂) (Fin d₂) ℝ).toEuclideanLin y +
              (v₂ - u₂)) ∘ Prod.snd := by
          funext z; simp [add_comm]
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, hγ.snd_eq,
          TauCeti.Probability.map_affine_multivariateGaussian u₂ hΛ 1 (v₂ - u₂)]
        simp [add_sub_cancel]
    have hdist : gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂) γ' =
        gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂) γ :=
      gromovWassersteinDistortion_distSq_map_add _ _ γ
    exact (gaussianRestrictedGWSq_le hc' hG').trans_eq (by rw [hdist])
  exact le_antisymm (hle 0 0 m₁ m₂) (hle m₁ m₂ 0 0)

lemma gaussianRestrictedGWSq_optimal_affine {d₁ d₂ : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin d₁)) (m₂ : EuclideanSpace ℝ (Fin d₂))
    {S : Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {T : Matrix (Fin d₂) (Fin d₁) ℝ}
    (hS : S.PosSemidef) (hΛ : Λ.PosSemidef) (hcov : T * S * Tᵀ = Λ)
    (hopt : gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂)
        ((multivariateGaussian 0 S).map (fun x ↦ (x, T.toEuclideanLin x))) ^ (2 : ℝ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 S) (multivariateGaussian 0 Λ)) :
    let γ := (multivariateGaussian m₁ S).map (fun x ↦ (x, m₂ + T.toEuclideanLin (x - m₁)))
    IsCoupling γ (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) ∧
      IsGaussian γ ∧
      gromovWassersteinDistortion 2 (distSqKernel d₁) (distSqKernel d₂) γ ^ (2 : ℝ) =
        gaussianRestrictedGWSq (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) := by
  intro γ
  obtain ⟨hcoupl, hgauss⟩ := isCoupling_isGaussian_affine_map m₁ m₂ hS hcov
  have hshift : γ = ((multivariateGaussian 0 S).map (fun x ↦ (x, T.toEuclideanLin x))).map
      (fun z ↦ (m₁ + z.1, m₂ + z.2)) := by
    have hm : multivariateGaussian m₁ S =
        (multivariateGaussian 0 S).map (fun x ↦ (1 : Matrix (Fin d₁) (Fin d₁) ℝ).toEuclideanLin x +
          m₁) := by
      rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS 1 m₁]
      simp
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    dsimp only [γ]
    rw [hm, Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (fun f ↦ (multivariateGaussian 0 S).map f) ?_
    funext x
    simp [add_comm m₁]
  refine ⟨hcoupl, hgauss, ?_⟩
  have h0 : IsGaussian ((multivariateGaussian 0 S).map (fun x ↦ (x, T.toEuclideanLin x))) := by
    simpa only [zero_add, sub_zero] using
      (isCoupling_isGaussian_affine_map (0 : EuclideanSpace ℝ (Fin d₁))
        (0 : EuclideanSpace ℝ (Fin d₂)) hS hcov).2
  rw [hshift, gromovWassersteinDistortion_distSq_map_add, hopt,
    gaussianRestrictedGWSq_eq_centered m₁ m₂ hS hΛ]

lemma isGWOptimalCoupling_map_equiv {X₁ X₂ Y₁ Y₂ Z : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [PseudoEMetricSpace Z]
    (e₁ : X₁ ≃ᵐ Y₁) (e₂ : X₂ ≃ᵐ Y₂)
    {p : ℝ≥0∞} {ωX₁ : X₁ × X₁ → Z} {ωX₂ : X₂ × X₂ → Z}
    {ωY₁ : Y₁ × Y₁ → Z} {ωY₂ : Y₂ × Y₂ → Z}
    (hω₁ : ∀ x x', ωY₁ (e₁ x, e₁ x') = ωX₁ (x, x'))
    (hω₂ : ∀ y y', ωY₂ (e₂ y, e₂ y') = ωX₂ (y, y'))
    {μ : Measure X₁} {ν : Measure X₂} [IsFiniteMeasure μ]
    {γ : Measure (X₁ × X₂)} :
    IsGWOptimalCoupling p ωX₁ ωX₂ γ μ ν ↔
      IsGWOptimalCoupling p ωY₁ ωY₂ (γ.map (Prod.map e₁ e₂)) (μ.map e₁) (ν.map e₂) := by
  let e : X₁ × X₂ ≃ᵐ Y₁ × Y₂ := e₁.prodCongr e₂
  have he : (e : X₁ × X₂ → Y₁ × Y₂) = Prod.map e₁ e₂ := rfl
  have hdist : ∀ π : Measure (X₁ × X₂), [SFinite π] →
      gromovWassersteinDistortion p ωY₁ ωY₂ (π.map (Prod.map e₁ e₂)) =
        gromovWassersteinDistortion p ωX₁ ωX₂ π := by
    intro π _
    have hemb : MeasurableEmbedding (Prod.map (e : X₁ × X₂ → Y₁ × Y₂) e) :=
      e.measurableEmbedding.prodMap e.measurableEmbedding
    rw [← he, gromovWassersteinDistortion_def, gromovWassersteinDistortion_def,
      Measure.map_prod_map π π e.measurable e.measurable, hemb.eLpNorm_map_measure]
    refine eLpNorm_congr_ae (.of_forall fun r ↦ ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, he, hω₁, hω₂]
  have hed : gromovWassersteinEDist p (μ.map e₁) ωY₁ (ν.map e₂) ωY₂ =
      gromovWassersteinEDist p μ ωX₁ ν ωX₂ := by
    refine le_antisymm ?_ ?_
    · refine le_gromovWassersteinEDist fun π hπ ↦ ?_
      have _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      exact (gromovWassersteinEDist_le ((isCoupling_map_prodMap_iff e₁ e₂).mpr hπ) p ωY₁ ωY₂)
        |>.trans_eq (hdist π)
    · refine le_gromovWassersteinEDist fun π' hπ' ↦ ?_
      let π := π'.map (Prod.map e₁.symm e₂.symm)
      have hπ : IsCoupling π μ ν := by
        rw [← isCoupling_map_prodMap_iff e₁ e₂]
        have hid : π.map (Prod.map e₁ e₂) = π' :=
          MeasurableEquiv.map_map_symm (ν := π') (e₁.prodCongr e₂)
        simpa only [hid] using hπ'
      have _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      have hid : π.map (Prod.map e₁ e₂) = π' :=
        MeasurableEquiv.map_map_symm (ν := π') (e₁.prodCongr e₂)
      exact (gromovWassersteinEDist_le hπ p ωX₁ ωX₂).trans_eq ((hdist π).symm.trans (by rw [hid]))
  rw [isGWOptimalCoupling_iff, isGWOptimalCoupling_iff, isCoupling_map_prodMap_iff e₁ e₂, hed]
  constructor
  · rintro ⟨hγ, hd⟩
    have _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
    exact ⟨hγ, (hdist γ).trans hd⟩
  · rintro ⟨hγ, hd⟩
    have _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
    exact ⟨hγ, (hdist γ).symm.trans hd⟩

end MatrixAndGWHelpers

/-! ### 3. Conditional Means, Joint Gaussian Blocks, and Covariance Factorizations -/

section GaussianAndBlockHelpers

/-- Conditional Gaussian mean
`m_{E^\bot|E}(x_E) = V_{E^\bot}ᵀ m + Σ_{E^\bot E} Σ_E⁻¹ (x_E - V_Eᵀ m)` along the orthonormal
subspace pair `(V_E, V_{E^\bot})`. -/
def gaussianSubspaceCondMean {p k r : ℕ} (m : EuclideanSpace ℝ (Fin p))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (x_E : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin r) :=
  V_Ebotᵀ.toEuclideanLin m +
    ((V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹).toEuclideanLin (x_E - V_Eᵀ.toEuclideanLin m)

lemma gaussianSubspaceCondMean_def {p k r : ℕ} (m : EuclideanSpace ℝ (Fin p))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (x_E : EuclideanSpace ℝ (Fin k)) :
    gaussianSubspaceCondMean m V_E V_Ebot S x_E =
      V_Ebotᵀ.toEuclideanLin m +
        ((V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹).toEuclideanLin (x_E - V_Eᵀ.toEuclideanLin m) :=
  by rfl

lemma continuous_gaussianSubspaceCondMean {p k r : ℕ} (m : EuclideanSpace ℝ (Fin p))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (gaussianSubspaceCondMean m V_E V_Ebot S) := by
  unfold gaussianSubspaceCondMean
  exact continuous_const.add
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))

lemma map_dirac_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α]
    (a : α) (ν : Measure β) [SFinite ν] (f : α × β → γ) (hf : Measurable f) :
    ((Measure.dirac a).prod ν).map f = ν.map (fun b ↦ f (a, b)) := by
  have hfb : Measurable (fun b ↦ f (a, b)) := hf.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hfb hs,
    Measure.prod_apply (hs.preimage hf), lintegral_dirac]
  rfl

lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hAs : ∀ i j, A j i = A i j := fun i j ↦ by
    simpa only [star_trivial] using hA.isHermitian.apply i j
  have hDs : ∀ i j, D j i = D i j := fun i j ↦ by
    simpa only [star_trivial] using hD.isHermitian.apply i j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hAs, hDs]
  · have hmul : (Matrix.fromBlocks A 0 0 D).mulVec x =
        Sum.elim (A.mulVec (x ∘ Sum.inl)) (D.mulVec (x ∘ Sum.inr)) := by
      ext i
      rcases i with i | i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hmul, star_trivial]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

lemma prod_multivariateGaussian_eq_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    {S : Matrix ι ι ℝ} {Λ : Matrix κ κ ℝ} (hS : S.PosSemidef) (hΛ : Λ.PosSemidef) :
    (multivariateGaussian m₁ S).prod (multivariateGaussian m₂ Λ) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S 0 0 Λ)).map EuclideanSpace.sumEquivProd := by
  let m := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let Γ := Matrix.fromBlocks S 0 0 Λ
  have hΓ : Γ.PosSemidef := posSemidef_fromBlocks_diag hS hΛ
  have hind : IndepFun (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m Γ) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hΓ]
    ext i j; rfl
  have hmap1 : (multivariateGaussian m Γ).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian m₁ S := by
    change (multivariateGaussian m Γ).map (fun x ↦ WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian m hΓ Sum.inl]
    congr 1
  have hmap2 : (multivariateGaussian m Γ).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian m₂ Λ := by
    change (multivariateGaussian m Γ).map (fun x ↦ WithLp.toLp 2 fun j ↦ x.ofLp (Sum.inr j)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian m hΓ Sum.inr]
    congr 1
  have heq := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
    (by fun_prop)).mp hind
  rw [hmap1, hmap2] at heq
  exact heq.symm

lemma crossCovMatrix_map_sumEquivProd_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (m₁ : EuclideanSpace ℝ ι) (m₂ : EuclideanSpace ℝ κ)
    {S : Matrix ι ι ℝ} {Λ : Matrix κ κ ℝ} {C : Matrix ι κ ℝ}
    (hΓ : (Matrix.fromBlocks S C Cᵀ Λ).PosSemidef) :
    crossCovMatrix ((multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
      (Matrix.fromBlocks S C Cᵀ Λ)).map EuclideanSpace.sumEquivProd) Prod.fst Prod.snd = C := by
  let m := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let Γ := Matrix.fromBlocks S C Cᵀ Λ
  ext i j
  rw [crossCovMatrix_apply,
    covariance_map (by fun_prop) (by fun_prop) EuclideanSpace.sumEquivProd.continuous.aemeasurable]
  have h1 : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.1 i) ∘
      EuclideanSpace.sumEquivProd =
      fun x ↦ ⟪EuclideanSpace.single (Sum.inl i) (1 : ℝ),
        (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ).toEuclideanLin x⟫_ℝ := by
    funext x
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have h2 : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.2 j) ∘
      EuclideanSpace.sumEquivProd =
      fun x ↦ ⟪EuclideanSpace.single (Sum.inr j) (1 : ℝ),
        (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ).toEuclideanLin x⟫_ℝ := by
    funext x
    simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [h1, h2, TauCeti.Probability.covariance_inner_matrix_multivariateGaussian m hΓ 1 1]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]

lemma blockLowerTriangular_mul_cov_mul_transpose {p q k r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {T_EF : Matrix (Fin k) (Fin k) ℝ} {T_bot : Matrix (Fin r₂) (Fin r₁) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F)
    (hTbot_cov : T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ = subspaceSchur V_F V_Fbot Λ) :
    let Vμ := orthBasisMatrix V_E V_Ebot
    let Vν := orthBasisMatrix V_F V_Fbot
    let C := ((V_Fbotᵀ * Λ * V_F) * (T_EFᵀ)⁻¹ - T_bot * (V_Ebotᵀ * S * V_E)) * (V_Eᵀ * S * V_E)⁻¹
    let B := Matrix.fromBlocks T_EF 0 C T_bot
    B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν := by
  intro Vμ Vν C B
  let S_E := V_Eᵀ * S * V_E
  let S_EEbot := V_Eᵀ * S * V_Ebot
  let S_EbotE := V_Ebotᵀ * S * V_E
  let S_Ebot := V_Ebotᵀ * S * V_Ebot
  let Λ_F := V_Fᵀ * Λ * V_F
  let Λ_FFbot := V_Fᵀ * Λ * V_Fbot
  let Λ_FbotF := V_Fbotᵀ * Λ * V_F
  let Λ_Fbot := V_Fbotᵀ * Λ * V_Fbot
  have hSE : S_E.PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : Λ_F.PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hSu : IsUnit S_E.det := isUnit_iff_ne_zero.mpr hSE.det_pos.ne'
  have hTdet : T_EF.det ≠ 0 := det_ne_zero_of_mul_posDef_mul_transpose hΛF hTEF_cov
  have hTu : IsUnit T_EFᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hΛ_symm : Λᵀ = Λ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΛ.isHermitian.eq
  have hSE_symm : S_Eᵀ = S_E := by
    simp only [S_E, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm, Matrix.mul_assoc]
  have hS12_symm : S_EbotEᵀ = S_EEbot := by
    simp only [S_EbotE, S_EEbot, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm,
      Matrix.mul_assoc]
  have hΛ12_symm : Λ_FbotFᵀ = Λ_FFbot := by
    simp only [Λ_FbotF, Λ_FFbot, Matrix.transpose_mul, Matrix.transpose_transpose, hΛ_symm,
      Matrix.mul_assoc]
  have hCS_add : C * S_E + T_bot * S_EbotE = Λ_FbotF * (T_EFᵀ)⁻¹ := by
    have hCS : C * S_E = Λ_FbotF * (T_EFᵀ)⁻¹ - T_bot * S_EbotE := by
      calc C * S_E
          = ((Λ_FbotF * (T_EFᵀ)⁻¹ - T_bot * S_EbotE) * S_E⁻¹) * S_E := rfl
        _ = (Λ_FbotF * (T_EFᵀ)⁻¹ - T_bot * S_EbotE) * (S_E⁻¹ * S_E) := Matrix.mul_assoc _ _ _
        _ = Λ_FbotF * (T_EFᵀ)⁻¹ - T_bot * S_EbotE := by
            rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
    rw [hCS, sub_add_cancel]
  have h21 : (C * S_E + T_bot * S_EbotE) * T_EFᵀ = Λ_FbotF := by
    rw [hCS_add, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTu, Matrix.mul_one]
  have h12 : T_EF * S_E * Cᵀ + T_EF * S_EEbot * T_botᵀ = Λ_FFbot := by
    have ht := congrArg Matrix.transpose h21
    simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.mul_add,
      Matrix.transpose_transpose, hSE_symm, hS12_symm, hΛ12_symm, Matrix.mul_assoc] using ht
  have hinv_rel : (T_EFᵀ)⁻¹ * S_E⁻¹ = Λ_F⁻¹ * T_EF := inv_transpose_mul_inv_eq hSE hΛF hTEF_cov
  have hC_alt : C = Λ_FbotF * Λ_F⁻¹ * T_EF - T_bot * S_EbotE * S_E⁻¹ := by
    dsimp only [C]
    rw [Matrix.sub_mul]
    congr 1
    calc Λ_FbotF * (T_EFᵀ)⁻¹ * S_E⁻¹ = Λ_FbotF * ((T_EFᵀ)⁻¹ * S_E⁻¹) := Matrix.mul_assoc _ _ _
      _ = Λ_FbotF * (Λ_F⁻¹ * T_EF) := by rw [hinv_rel]
      _ = Λ_FbotF * Λ_F⁻¹ * T_EF := (Matrix.mul_assoc _ _ _).symm
  have hCt_alt : Cᵀ = T_EFᵀ * Λ_F⁻¹ * Λ_FFbot - S_E⁻¹ * S_EEbot * T_botᵀ := by
    have ht := congrArg Matrix.transpose hC_alt
    simpa only [Matrix.transpose_sub, Matrix.transpose_mul, posDef_inv_transpose hΛF,
      posDef_inv_transpose hSE, hΛ12_symm, hS12_symm, Matrix.mul_assoc] using ht
  have h22 : (C * S_E + T_bot * S_EbotE) * Cᵀ + (C * S_EEbot + T_bot * S_Ebot) * T_botᵀ =
      Λ_Fbot := by
    have hterm1 : (C * S_E + T_bot * S_EbotE) * Cᵀ =
        Λ_FbotF * Λ_F⁻¹ * Λ_FFbot - Λ_FbotF * Λ_F⁻¹ * T_EF * S_EEbot * T_botᵀ := by
      rw [hCS_add, hCt_alt, Matrix.mul_sub]
      congr 1
      · calc Λ_FbotF * (T_EFᵀ)⁻¹ * (T_EFᵀ * Λ_F⁻¹ * Λ_FFbot)
            = Λ_FbotF * ((T_EFᵀ)⁻¹ * T_EFᵀ) * Λ_F⁻¹ * Λ_FFbot := by
              simp only [Matrix.mul_assoc]
          _ = Λ_FbotF * Λ_F⁻¹ * Λ_FFbot := by
              rw [Matrix.nonsing_inv_mul _ hTu, Matrix.mul_one]
      · calc Λ_FbotF * (T_EFᵀ)⁻¹ * (S_E⁻¹ * S_EEbot * T_botᵀ)
            = Λ_FbotF * ((T_EFᵀ)⁻¹ * S_E⁻¹) * S_EEbot * T_botᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Λ_FbotF * Λ_F⁻¹ * T_EF * S_EEbot * T_botᵀ := by
              rw [hinv_rel]; simp only [Matrix.mul_assoc]
    have hterm2 : (C * S_EEbot + T_bot * S_Ebot) * T_botᵀ =
        Λ_FbotF * Λ_F⁻¹ * T_EF * S_EEbot * T_botᵀ -
          T_bot * (S_EbotE * S_E⁻¹ * S_EEbot) * T_botᵀ + T_bot * S_Ebot * T_botᵀ := by
      rw [hC_alt, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    have hschur_F : Λ_FbotF * Λ_F⁻¹ * Λ_FFbot + subspaceSchur V_F V_Fbot Λ = Λ_Fbot := by
      rw [subspaceSchur_def]
      change Λ_FbotF * Λ_F⁻¹ * Λ_FFbot + (Λ_Fbot - Λ_FbotF * Λ_F⁻¹ * Λ_FFbot) = Λ_Fbot
      abel
    have hschur_E : T_bot * S_Ebot * T_botᵀ - T_bot * (S_EbotE * S_E⁻¹ * S_EEbot) * T_botᵀ =
        T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ := by
      rw [subspaceSchur_def, Matrix.mul_sub, Matrix.sub_mul]
    calc (C * S_E + T_bot * S_EbotE) * Cᵀ + (C * S_EEbot + T_bot * S_Ebot) * T_botᵀ
        = Λ_FbotF * Λ_F⁻¹ * Λ_FFbot +
            (T_bot * S_Ebot * T_botᵀ - T_bot * (S_EbotE * S_E⁻¹ * S_EEbot) * T_botᵀ) := by
          rw [hterm1, hterm2]; abel
      _ = Λ_FbotF * Λ_F⁻¹ * Λ_FFbot + subspaceSchur V_F V_Fbot Λ := by
          rw [hschur_E, hTbot_cov]
      _ = Λ_Fbot := hschur_F
  rw [orthBasis_cov_eq_fromBlocks V_E V_Ebot S, orthBasis_cov_eq_fromBlocks V_F V_Fbot Λ]
  change Matrix.fromBlocks T_EF 0 C T_bot *
      Matrix.fromBlocks S_E S_EEbot S_EbotE S_Ebot *
      (Matrix.fromBlocks T_EF 0 C T_bot)ᵀ =
    Matrix.fromBlocks Λ_F Λ_FFbot Λ_FbotF Λ_Fbot
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.transpose_zero]
  exact congr (congr (congr (congrArg Matrix.fromBlocks hTEF_cov) h12) h21) h22

lemma miFactorMatrix_mul_cov_mul_transpose {p q k k' r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k') ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {T_EF : Matrix (Fin k') (Fin k) ℝ}
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F) :
    let K := (V_F + V_Fbot * (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹) * T_EF * V_Eᵀ
    let L := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin r₂) ℝ)
      K V_Fbot
    let C := (V_E * (V_Eᵀ * S * V_E) + V_Ebot * (V_Ebotᵀ * S * V_E)) * T_EFᵀ *
      (V_Fᵀ + (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ * V_Fbotᵀ)
    L * Matrix.fromBlocks S 0 0 (subspaceSchur V_F V_Fbot Λ) * Lᵀ =
      Matrix.fromBlocks S C Cᵀ Λ := by
  intro K L C
  let Λ_F := V_Fᵀ * Λ * V_F
  let Λ_FFbot := V_Fᵀ * Λ * V_Fbot
  let Λ_FbotF := V_Fbotᵀ * Λ * V_F
  let Λ_Fbot := V_Fbotᵀ * Λ * V_Fbot
  let M := V_F + V_Fbot * Λ_FbotF * Λ_F⁻¹
  have hΛF : Λ_F.PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hΛu : IsUnit Λ_F.det := isUnit_iff_ne_zero.mpr hΛF.det_pos.ne'
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hΛ_symm : Λᵀ = Λ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΛ.isHermitian.eq
  have hΛ12_symm : Λ_FbotFᵀ = Λ_FFbot := by
    simp only [Λ_FbotF, Λ_FFbot, Matrix.transpose_mul, Matrix.transpose_transpose, hΛ_symm,
      Matrix.mul_assoc]
  have hSVE : V_E * (V_Eᵀ * S * V_E) + V_Ebot * (V_Ebotᵀ * S * V_E) = S * V_E := by
    calc V_E * (V_Eᵀ * S * V_E) + V_Ebot * (V_Ebotᵀ * S * V_E)
        = (V_E * V_Eᵀ + V_Ebot * V_Ebotᵀ) * S * V_E := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = S * V_E := by rw [orthBasis_mul_transpose hμ2, Matrix.one_mul]
  have hMt : Mᵀ = V_Fᵀ + Λ_F⁻¹ * Λ_FbotFᵀ * V_Fbotᵀ := by
    simp only [M, Matrix.transpose_add, Matrix.transpose_mul,
      posDef_inv_transpose hΛF, Matrix.mul_assoc]
  have hKM : K = M * T_EF * V_Eᵀ := by
    simp only [K, M, Λ_FbotF, Λ_F, Matrix.mul_assoc]
  have h12 : S * Kᵀ = C := by
    have hKt : Kᵀ = V_E * T_EFᵀ * Mᵀ := by
      rw [hKM]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hKt, hMt, ← Matrix.mul_assoc S _ _, ← Matrix.mul_assoc S _ _, ← hSVE]
  have h21 : K * S = Cᵀ := by
    calc K * S = (S * Kᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
      _ = Cᵀ := congrArg Matrix.transpose h12
  have h22 : K * S * Kᵀ + V_Fbot * subspaceSchur V_F V_Fbot Λ * V_Fbotᵀ = Λ := by
    have hKSKt : K * S * Kᵀ = M * Λ_F * Mᵀ := by
      calc K * S * Kᵀ
          = (M * T_EF * V_Eᵀ) * S * (V_E * T_EFᵀ * Mᵀ) := by
            rw [hKM]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = M * (T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ) * Mᵀ := by simp only [Matrix.mul_assoc]
        _ = M * Λ_F * Mᵀ := by rw [hTEF_cov]
    have hMΛ : M * Λ_F = V_F * Λ_F + V_Fbot * Λ_FbotF := by
      calc M * Λ_F
          = V_F * Λ_F + V_Fbot * Λ_FbotF * (Λ_F⁻¹ * Λ_F) := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = V_F * Λ_F + V_Fbot * Λ_FbotF := by rw [Matrix.nonsing_inv_mul _ hΛu, Matrix.mul_one]
    have hMΛMt : M * Λ_F * Mᵀ =
        V_F * Λ_F * V_Fᵀ + V_F * Λ_FFbot * V_Fbotᵀ + V_Fbot * Λ_FbotF * V_Fᵀ +
          V_Fbot * (Λ_FbotF * Λ_F⁻¹ * Λ_FFbot) * V_Fbotᵀ := by
      rw [hMΛ, hMt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      have hmid1 : V_F * Λ_F * (Λ_F⁻¹ * Λ_FbotFᵀ * V_Fbotᵀ) = V_F * Λ_FFbot * V_Fbotᵀ := by
        calc V_F * Λ_F * (Λ_F⁻¹ * Λ_FbotFᵀ * V_Fbotᵀ)
            = V_F * (Λ_F * Λ_F⁻¹) * Λ_FbotFᵀ * V_Fbotᵀ := by simp only [Matrix.mul_assoc]
          _ = V_F * Λ_FFbot * V_Fbotᵀ := by
              rw [Matrix.mul_nonsing_inv _ hΛu, Matrix.mul_one, hΛ12_symm]
      rw [hmid1, hΛ12_symm]
      simp only [Matrix.mul_assoc, add_assoc]
    have hschur : V_Fbot * subspaceSchur V_F V_Fbot Λ * V_Fbotᵀ =
        V_Fbot * Λ_Fbot * V_Fbotᵀ - V_Fbot * (Λ_FbotF * Λ_F⁻¹ * Λ_FFbot) * V_Fbotᵀ := by
      rw [subspaceSchur_def, Matrix.mul_sub, Matrix.sub_mul]
    have hsum : V_F * Λ_F * V_Fᵀ + V_F * Λ_FFbot * V_Fbotᵀ + V_Fbot * Λ_FbotF * V_Fᵀ +
        V_Fbot * Λ_Fbot * V_Fbotᵀ = Λ := by
      calc V_F * Λ_F * V_Fᵀ + V_F * Λ_FFbot * V_Fbotᵀ + V_Fbot * Λ_FbotF * V_Fᵀ +
          V_Fbot * Λ_Fbot * V_Fbotᵀ
          = (V_F * V_Fᵀ + V_Fbot * V_Fbotᵀ) * Λ * (V_F * V_Fᵀ + V_Fbot * V_Fbotᵀ) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc, Λ_F, Λ_FFbot, Λ_FbotF, Λ_Fbot]
            abel
        _ = Λ := by rw [orthBasis_mul_transpose hν2, Matrix.one_mul, Matrix.mul_one]
    calc K * S * Kᵀ + V_Fbot * subspaceSchur V_F V_Fbot Λ * V_Fbotᵀ
        = M * Λ_F * Mᵀ + V_Fbot * subspaceSchur V_F V_Fbot Λ * V_Fbotᵀ := by rw [hKSKt]
      _ = V_F * Λ_F * V_Fᵀ + V_F * Λ_FFbot * V_Fbotᵀ + V_Fbot * Λ_FbotF * V_Fᵀ +
          V_Fbot * Λ_Fbot * V_Fbotᵀ := by rw [hMΛMt, hschur]; abel
      _ = Λ := hsum
  have hLt : Lᵀ = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) Kᵀ 0 V_Fbotᵀ := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]
  rw [hLt, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  exact congr (congr (congr (congrArg Matrix.fromBlocks rfl) h12) h21) h22

end GaussianAndBlockHelpers

/-! ### 4. Conditional Fiber Maps and Kernels for Monge–Knothe -/

section ConditionalFiberKernels

/-- Fiberwise conditional affine transport map in `E^\bot → F^\bot` coordinates:
`x_{E^\bot} ↦ m_{F^\bot|F}(y_F) + T_bot (x_{E^\bot} - m_{E^\bot|E}(x_E))`. -/
def mkFiberMap {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (x_E y_F : EuclideanSpace ℝ (Fin k)) (x_Ebot : EuclideanSpace ℝ (Fin r₁)) :
    EuclideanSpace ℝ (Fin r₂) :=
  gaussianSubspaceCondMean mν V_F V_Fbot Λ y_F +
    T_bot.toEuclideanLin (x_Ebot - gaussianSubspaceCondMean mμ V_E V_Ebot S x_E)

lemma mkFiberMap_def {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (x_E y_F : EuclideanSpace ℝ (Fin k)) (x_Ebot : EuclideanSpace ℝ (Fin r₁)) :
    mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot x_E y_F x_Ebot =
      gaussianSubspaceCondMean mν V_F V_Fbot Λ y_F +
        T_bot.toEuclideanLin (x_Ebot - gaussianSubspaceCondMean mμ V_E V_Ebot S x_E) := by rfl

lemma continuous_mkFiberMap_comp {X : Type*} [TopologicalSpace X] {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    {f₁ f₂ : X → EuclideanSpace ℝ (Fin k)} {f₃ : X → EuclideanSpace ℝ (Fin r₁)}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    Continuous (fun x ↦
      mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot (f₁ x) (f₂ x) (f₃ x)) := by
  unfold mkFiberMap
  refine Continuous.add ((continuous_gaussianSubspaceCondMean mν V_F V_Fbot Λ).comp hf₂) ?_
  refine (LinearMap.continuous_of_finiteDimensional _).comp (Continuous.sub hf₃ ?_)
  exact (continuous_gaussianSubspaceCondMean mμ V_E V_Ebot S).comp hf₁

/-- Fiberwise conditional transport kernel on coordinate spaces `ℝ^{r₁} × ℝ^{r₂}` given
`(x_E, y_F) ∈ ℝ^k × ℝ^k`. -/
def mkFiberKernel {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) :=
  let V_swap_μ := orthBasisSwapMatrix V_E V_Ebot
  let κ_μ := (V_swap_μᵀ.toEuclideanLin mμ).gaussianCondKernel (V_swap_μᵀ * S * V_swap_μ)
  (Kernel.id.prod (κ_μ.comap Prod.fst measurable_fst)).map
    fun q ↦ (q.2, mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot q.1.1 q.1.2 q.2)

lemma mkFiberKernel_apply {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) (x_E y_F : EuclideanSpace ℝ (Fin k)) :
    let V_swap_μ := orthBasisSwapMatrix V_E V_Ebot
    let κ_μ := (V_swap_μᵀ.toEuclideanLin mμ).gaussianCondKernel (V_swap_μᵀ * S * V_swap_μ)
    mkFiberKernel mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot (x_E, y_F) =
      (κ_μ x_E).map (fun x_Ebot ↦
        (x_Ebot, mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot x_E y_F x_Ebot)) := by
  intro V_swap_μ κ_μ
  have hcont : Continuous (fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin r₁) ↦
      mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot w.1.1 w.1.2 w.2) :=
    continuous_mkFiberMap_comp mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
      (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
  have hmeas : Measurable (fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin r₁) ↦
      (w.2, mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot w.1.1 w.1.2 w.2)) :=
    (continuous_snd.prodMk hcont).measurable
  rw [mkFiberKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply]
  exact map_dirac_prod (x_E, y_F) (κ_μ x_E) _ hmeas

instance instIsMarkovKernelMkFiberKernel {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    IsMarkovKernel (mkFiberKernel mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot) := by
  have hcont : Continuous (fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin r₁) ↦
      mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot w.1.1 w.1.2 w.2) :=
    continuous_mkFiberMap_comp mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
      (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
  have hmeas : Measurable (fun w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin r₁) ↦
      (w.2, mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot w.1.1 w.1.2 w.2)) :=
    (continuous_snd.prodMk hcont).measurable
  rw [mkFiberKernel]
  exact Kernel.IsMarkovKernel.map _ hmeas

/-- Fiberwise conditional transport map `Eᗮ → Fᗮ` given `(xE, yF) ∈ E × F`. -/
def mkSubspaceFiberVal {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (p0 : basisSubspace V_E × basisSubspace V_F) (z : (basisSubspace V_E)ᗮ) :
    (basisSubspace V_F)ᗮ :=
  let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
  let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
  let eEbot := orthBasisSubspaceEquiv V_E V_Ebot hμ1 hμ2
  let eFbot := orthBasisSubspaceEquiv V_F V_Fbot hν1 hν2
  eFbot.symm (mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot (eE p0.1) (eF p0.2) (eEbot z))

lemma mkSubspaceFiberVal_def {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (p0 : basisSubspace V_E × basisSubspace V_F) (z : (basisSubspace V_E)ᗮ) :
    mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot p0 z =
      (orthBasisSubspaceEquiv V_F V_Fbot hν1 hν2).symm
        (mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
          (basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1) p0.1)
          (basisSubspaceEquiv V_F (orthBasis_fst_orth hν1) p0.2)
          (orthBasisSubspaceEquiv V_E V_Ebot hμ1 hμ2 z)) := by rfl

lemma continuous_mkSubspaceFiberVal_comp {X : Type*} [TopologicalSpace X] {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    {f₁ : X → basisSubspace V_E} {f₂ : X → basisSubspace V_F} {f₃ : X → (basisSubspace V_E)ᗮ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    Continuous (fun x ↦
      mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot (f₁ x, f₂ x) (f₃ x)) := by
  unfold mkSubspaceFiberVal
  refine (orthBasisSubspaceEquiv V_F V_Fbot hν1 hν2).symm.continuous.comp ?_
  exact continuous_mkFiberMap_comp mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
    ((basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)).continuous.comp hf₁)
    ((basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)).continuous.comp hf₂)
    ((orthBasisSubspaceEquiv V_E V_Ebot hμ1 hμ2).continuous.comp hf₃)

private lemma continuous_mkSubspaceFiberVal {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Continuous (fun w : (basisSubspace V_E × basisSubspace V_F) × (basisSubspace V_E)ᗮ ↦
      mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot w.1 w.2) :=
  continuous_mkSubspaceFiberVal_comp mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
    (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd

/-- Fiberwise conditional transport kernel on `Eᗮ × Fᗮ` given `(xE, yF) ∈ E × F`. -/
def mkSubspaceFiberKernel {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Kernel (basisSubspace V_E × basisSubspace V_F)
      ((basisSubspace V_E)ᗮ × (basisSubspace V_F)ᗮ) :=
  (Kernel.id.prod ((orthCondKernel (basisSubspace V_E)
      (multivariateGaussian mμ S)).comap Prod.fst measurable_fst)).map
    fun q ↦ (q.2, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot q.1 q.2)

lemma mkSubspaceFiberKernel_apply {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (p0 : basisSubspace V_E × basisSubspace V_F) :
    mkSubspaceFiberKernel mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot p0 =
      (orthCondKernel (basisSubspace V_E) (multivariateGaussian mμ S) p0.1).map fun z ↦
        (z, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot p0 z) := by
  have hval := continuous_mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
  have hmeas : Measurable (fun w :
      (basisSubspace V_E × basisSubspace V_F) × (basisSubspace V_E)ᗮ ↦
      (w.2, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot w.1 w.2)) :=
    (continuous_snd.prodMk hval).measurable
  rw [mkSubspaceFiberKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply]
  exact map_dirac_prod p0
    (orthCondKernel (basisSubspace V_E) (multivariateGaussian mμ S) p0.1) _ hmeas

instance instIsMarkovKernelMkSubspaceFiberKernel {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    IsMarkovKernel (mkSubspaceFiberKernel mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot) := by
  have hval := continuous_mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
  have hmeas : Measurable (fun w :
      (basisSubspace V_E × basisSubspace V_F) × (basisSubspace V_E)ᗮ ↦
      (w.2, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot w.1 w.2)) :=
    (continuous_snd.prodMk hval).measurable
  rw [mkSubspaceFiberKernel]
  exact Kernel.IsMarkovKernel.map _ hmeas

end ConditionalFiberKernels

end Papers.arxiv_2110_10932

end
