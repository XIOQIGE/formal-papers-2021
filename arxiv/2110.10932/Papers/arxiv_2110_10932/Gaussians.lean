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
public import Papers.arxiv_2110_10932.GaussiansAux
public import Papers.arxiv_2110_10932.SubspaceDetour
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Covariance

/-!
# Closed-Form Subspace Detour Couplings Between Gaussians

This module formalizes Section 3.3 (`neurips_2021.tex:312-367`) and Appendix A.2
(`appendix.tex:91-271`) of *Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`),
deriving explicit closed-form expressions for Monge–Knothe and Monge–Independent plans between
non-degenerate multivariate Gaussian measures.

## Main declarations

* `Papers.arxiv_2110_10932.mkCrossBlock`, `mkBlockMatrix`, `gaussianMKMatrix`, `gaussianMKMap`,
  `prop3_gaussian_mk_transport_map`, `exists_prop3_gaussian_mk_transport_map`: Proposition 3
  (`neurips_2021.tex:329-347`, `appendix.tex:101-188`), showing that the block lower-triangular
  affine Monge–Knothe map pushes `N(m_μ, Σ)` to `N(m_ν, Λ)` with optimal projected `(E, F)` and
  fiberwise conditional Gaussian-restricted `2`-GW couplings.
* `Papers.arxiv_2110_10932.miCrossCov`, `miJointCov`, `miFactorMatrix`,
  `prop4_gaussian_mi_covariance`, `exists_prop4_gaussian_mi_covariance`: Proposition 4
  (`neurips_2021.tex:356-363`, `appendix.tex:190-271`), showing that the centered
  Monge–Independent coupling `π_MI` is a degenerate multivariate Gaussian `N(0_{p+q}, Γ)` with
  explicit factorized cross-covariance `C`.

## Source correspondence

* `neurips_2021.tex:312-319`, `appendix.tex:91-99`: orthonormal block decomposition and Schur
  complement conditional Gaussian laws (`Papers/arxiv_2110_10932/GaussiansAux.lean`).
* `neurips_2021.tex:329-347`, `appendix.tex:101-188`: Proposition 3
  (`prop3_gaussian_mk_transport_map`, `exists_prop3_gaussian_mk_transport_map`).
* `neurips_2021.tex:356-363`, `appendix.tex:190-271`: Proposition 4
  (`prop4_gaussian_mi_covariance`, `exists_prop4_gaussian_mi_covariance`).

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory Matrix ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder

/-! ### 1. Proposition 3: Monge–Knothe Transport Map Between Gaussians -/

section MongeKnotheGaussians

/-- Off-diagonal coupling block `C = (Λ_{F^\bot F} (T_{E,F}ᵀ)⁻¹ - T_bot Σ_{E^\bot E}) Σ_E⁻¹`
in the block lower-triangular Monge–Knothe matrix (`neurips_2021.tex:345`,
`appendix.tex:148`). -/
def mkCrossBlock {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Matrix (Fin r₂) (Fin k) ℝ :=
  ((V_Fbotᵀ * Λ * V_F) * (T_EFᵀ)⁻¹ - T_bot * (V_Ebotᵀ * S * V_E)) * (V_Eᵀ * S * V_E)⁻¹

lemma mkCrossBlock_def {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
      ((V_Fbotᵀ * Λ * V_F) * (T_EFᵀ)⁻¹ - T_bot * (V_Ebotᵀ * S * V_E)) *
        (V_Eᵀ * S * V_E)⁻¹ := by rfl

/-- Block lower-triangular Monge–Knothe matrix `B = [[T_{E,F}, 0], [C, T_bot]]` expressed in the
orthonormal bases `(V_E, V_{E^\bot})` and `(V_F, V_{F^\bot})` (`neurips_2021.tex:332-335`,
`appendix.tex:116-119`). -/
def mkBlockMatrix {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Matrix (Fin k ⊕ Fin r₂) (Fin k ⊕ Fin r₁) ℝ :=
  Matrix.fromBlocks T_EF 0 (mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot) T_bot

lemma mkBlockMatrix_def {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
      Matrix.fromBlocks T_EF 0 (mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot) T_bot := by
  rfl

/-- Ambient `q × p` linear Monge–Knothe matrix `V_ν B V_μᵀ`. -/
def gaussianMKMatrix {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Matrix (Fin q) (Fin p) ℝ :=
  orthBasisMatrix V_F V_Fbot *
    mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot *
    (orthBasisMatrix V_E V_Ebot)ᵀ

lemma gaussianMKMatrix_def {p q k r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
      orthBasisMatrix V_F V_Fbot *
        mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot *
        (orthBasisMatrix V_E V_Ebot)ᵀ := by rfl

/-- Monge–Knothe affine transport map `T_MK(x) = m_ν + V_ν B V_μᵀ (x - m_μ)`
(`neurips_2021.tex:330`, `appendix.tex:186`). -/
def gaussianMKMap {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin q) :=
  mν + (gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot).toEuclideanLin (x - mμ)

lemma gaussianMKMap_def {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot = fun x ↦
      mν + (gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot).toEuclideanLin (x - mμ) := by
  rfl

@[simp]
lemma gaussianMKMap_apply {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot x =
      mν + (gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot).toEuclideanLin (x - mμ) := by
  rfl

lemma continuous_gaussianMKMap {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Continuous (gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot) := by
  rw [gaussianMKMap_def]
  fun_prop

lemma measurable_gaussianMKMap {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k) ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ) :
    Measurable (gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot) :=
  (continuous_gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot).measurable

private lemma mkCrossBlock_eq_sub_alt {p q k r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F) :
    mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
      (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹ * T_EF -
        T_bot * (V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹ := by
  have hSE : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : (V_Fᵀ * Λ * V_F).PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hinv := inv_transpose_mul_inv_eq hSE hΛF hTEF_cov
  rw [mkCrossBlock_def, Matrix.sub_mul]
  congr 1
  calc (V_Fbotᵀ * Λ * V_F) * (T_EFᵀ)⁻¹ * (V_Eᵀ * S * V_E)⁻¹
      = (V_Fbotᵀ * Λ * V_F) * ((T_EFᵀ)⁻¹ * (V_Eᵀ * S * V_E)⁻¹) := Matrix.mul_assoc _ _ _
    _ = (V_Fbotᵀ * Λ * V_F) * ((V_Fᵀ * Λ * V_F)⁻¹ * T_EF) := by rw [hinv]
    _ = (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹ * T_EF := (Matrix.mul_assoc _ _ _).symm

private lemma mkBlockMatrix_mul_cov_mul_transpose {p q k r₁ r₂ : ℕ}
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
    let B := mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
    B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν :=
  blockLowerTriangular_mul_cov_mul_transpose hμ1 hν1 hS hΛ hTEF_cov hTbot_cov

private lemma gaussianMKMatrix_mul_cov_mul_transpose {p q k r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {T_EF : Matrix (Fin k) (Fin k) ℝ} {T_bot : Matrix (Fin r₂) (Fin r₁) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F)
    (hTbot_cov : T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ = subspaceSchur V_F V_Fbot Λ) :
    let G := gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
    G * S * Gᵀ = Λ := by
  intro G
  let Vμ := orthBasisMatrix V_E V_Ebot
  let Vν := orthBasisMatrix V_F V_Fbot
  let B := mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
  have hmid : B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν :=
    mkBlockMatrix_mul_cov_mul_transpose hμ1 hν1 hS hΛ hTEF_cov hTbot_cov
  calc G * S * Gᵀ
      = (Vν * B * Vμᵀ) * S * (Vν * B * Vμᵀ)ᵀ := rfl
    _ = Vν * (B * (Vμᵀ * S * Vμ) * Bᵀ) * Vνᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Vν * (Vνᵀ * Λ * Vν) * Vνᵀ := by rw [hmid]
    _ = (Vν * Vνᵀ) * Λ * (Vν * Vνᵀ) := by simp only [Matrix.mul_assoc]
    _ = Λ := by rw [hν2, Matrix.one_mul, Matrix.mul_one]

private lemma fst_proj_mul_gaussianMKMatrix {p q k r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1) :
    V_Fᵀ * gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot = T_EF * V_Eᵀ := by
  have hVF := orthBasis_fst_orth hν1
  have hVFbot := orthBasis_fst_snd_zero hν1
  have h1 : V_Fᵀ * orthBasisMatrix V_F V_Fbot = Matrix.fromCols 1 0 := by
    rw [orthBasisMatrix_def, Matrix.mul_fromCols, hVF, hVFbot]
  have h2 : (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin r₂) ℝ)) *
      mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot = Matrix.fromCols T_EF 0 := by
    rw [mkBlockMatrix_def]
    ext i j
    rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [gaussianMKMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2,
    orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.zero_mul,
    add_zero]

private lemma snd_proj_mul_gaussianMKMatrix {p q k r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1) :
    V_Fbotᵀ * gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
      mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot * V_Eᵀ + T_bot * V_Ebotᵀ := by
  have hVFbot := orthBasis_snd_orth hν1
  have hVF0 := orthBasis_snd_fst_zero hν1
  have h1 : V_Fbotᵀ * orthBasisMatrix V_F V_Fbot = Matrix.fromCols 0 1 := by
    rw [orthBasisMatrix_def, Matrix.mul_fromCols, hVF0, hVFbot]
  have h2 : (Matrix.fromCols (0 : Matrix (Fin r₂) (Fin k) ℝ) (1 : Matrix (Fin r₂) (Fin r₂) ℝ)) *
      mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot =
        Matrix.fromCols (mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot) T_bot := by
    rw [mkBlockMatrix_def]
    ext i j
    rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [gaussianMKMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2,
    orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

/-- **Proposition 3 (Monge–Knothe closed-form between Gaussians)** (`neurips_2021.tex:329-347`,
`appendix.tex:101-188`): for non-degenerate Gaussians `μ = N(m_μ, Σ)` on `ℝ^p` and
`ν = N(m_ν, Λ)` on `ℝ^q` decomposed in orthonormal block bases `(V_E, V_{E^\bot})` and
`(V_F, V_{F^\bot})` with `dim E = k = dim F`, given `T_{E,F}` optimal for
`GGW₂²(N(0, Σ_E), N(0, Λ_F))` and `T_bot` optimal for `GGW₂²(N(0, Σ/Σ_E), N(0, Λ/Λ_F))`, the
block lower-triangular affine map `T_MK` satisfies:
1. `B (V_μᵀ Σ V_μ) Bᵀ = V_νᵀ Λ V_ν` and `V_ν B V_μᵀ Σ (V_ν B V_μᵀ)ᵀ = Λ`;
2. `μ.map T_MK = ν`, so `π_MK = (Id, T_MK)_# μ` is a Gaussian coupling of `μ` and `ν`;
3. `π_MK = mongeKnothePlan E F γ_EF γ_bot ∈ subspaceProjCouplings E F μ ν γ_EF`, where `γ_EF`
   maps under `(e_E, e_F)` to an optimal Gaussian-restricted `2`-GW coupling of the projected
   marginals;
4. for every `(x_E, y_F)`, the fiberwise conditional transport kernel attains
   `gaussianRestrictedGWSq` between `μ_{E^\bot|E}(x_E)` and `ν_{F^\bot|F}(y_F)`, and gives
   `condDistrib` of `π_MK` along `(V_Eᵀ, V_Fᵀ)` almost everywhere. -/
theorem prop3_gaussian_mk_transport_map {p q k r₁ r₂ : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k) ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (T_EF : Matrix (Fin k) (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F)
    (hTbot_cov : T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ = subspaceSchur V_F V_Fbot Λ)
    (hTEF_opt : gromovWassersteinDistortion 2 (distSqKernel k) (distSqKernel k)
        ((multivariateGaussian 0 (V_Eᵀ * S * V_E)).map (fun x ↦ (x, T_EF.toEuclideanLin x))) ^
          (2 : ℝ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 (V_Eᵀ * S * V_E))
        (multivariateGaussian 0 (V_Fᵀ * Λ * V_F)))
    (hTbot_opt : gromovWassersteinDistortion 2 (distSqKernel r₁) (distSqKernel r₂)
        ((multivariateGaussian 0 (subspaceSchur V_E V_Ebot S)).map
          (fun x ↦ (x, T_bot.toEuclideanLin x))) ^ (2 : ℝ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 (subspaceSchur V_E V_Ebot S))
        (multivariateGaussian 0 (subspaceSchur V_F V_Fbot Λ))) :
    let μ := multivariateGaussian mμ S
    let ν := multivariateGaussian mν Λ
    let Vμ := orthBasisMatrix V_E V_Ebot
    let Vν := orthBasisMatrix V_F V_Fbot
    let B := mkBlockMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
    let G := gaussianMKMatrix V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
    let T_MK := gaussianMKMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
    let π_MK := μ.map (fun x ↦ (x, T_MK x))
    let E := basisSubspace V_E
    let F := basisSubspace V_F
    let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
    let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
    let T_E : E → F := fun xE ↦
      eF.symm (V_Fᵀ.toEuclideanLin mν + T_EF.toEuclideanLin (eE xE - V_Eᵀ.toEuclideanLin mμ))
    let γ_EF := (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
    let γ_bot := mkSubspaceFiberKernel mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
    let V_swap_μ := orthBasisSwapMatrix V_E V_Ebot
    let V_swap_ν := orthBasisSwapMatrix V_F V_Fbot
    let κ_μ := (V_swap_μᵀ.toEuclideanLin mμ).gaussianCondKernel (V_swap_μᵀ * S * V_swap_μ)
    let κ_ν := (V_swap_νᵀ.toEuclideanLin mν).gaussianCondKernel (V_swap_νᵀ * Λ * V_swap_ν)
    let γ_bot_coord := mkFiberKernel mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
    B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν ∧
      G * S * Gᵀ = Λ ∧
      μ.map T_MK = ν ∧
      IsCoupling π_MK μ ν ∧
      IsGaussian π_MK ∧
      π_MK = mongeKnothePlan E F γ_EF γ_bot ∧
      π_MK ∈ subspaceProjCouplings E F μ ν γ_EF ∧
      (let γ_EF_coord := γ_EF.map (Prod.map eE eF)
       IsCoupling γ_EF_coord (multivariateGaussian (V_Eᵀ.toEuclideanLin mμ) (V_Eᵀ * S * V_E))
         (multivariateGaussian (V_Fᵀ.toEuclideanLin mν) (V_Fᵀ * Λ * V_F)) ∧
         IsGaussian γ_EF_coord ∧
         gromovWassersteinDistortion 2 (distSqKernel k) (distSqKernel k) γ_EF_coord ^ (2 : ℝ) =
           gaussianRestrictedGWSq (multivariateGaussian (V_Eᵀ.toEuclideanLin mμ) (V_Eᵀ * S * V_E))
             (multivariateGaussian (V_Fᵀ.toEuclideanLin mν) (V_Fᵀ * Λ * V_F))) ∧
      (∀ (x_E y_F : EuclideanSpace ℝ (Fin k)),
        IsCoupling (γ_bot_coord (x_E, y_F)) (κ_μ x_E) (κ_ν y_F) ∧
          IsGaussian (γ_bot_coord (x_E, y_F)) ∧
          gromovWassersteinDistortion 2 (distSqKernel r₁) (distSqKernel r₂)
              (γ_bot_coord (x_E, y_F)) ^ (2 : ℝ) =
            gaussianRestrictedGWSq (κ_μ x_E) (κ_ν y_F)) ∧
      (condDistrib (fun z ↦ (V_Ebotᵀ.toEuclideanLin z.1, V_Fbotᵀ.toEuclideanLin z.2))
        (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2)) π_MK =ᵐ[
          π_MK.map (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2))]
        γ_bot_coord) := by
  intro μ ν Vμ Vν B G T_MK π_MK E F eE eF T_E γ_EF γ_bot V_swap_μ V_swap_ν κ_μ κ_ν γ_bot_coord
  let eEbot := orthBasisSubspaceEquiv V_E V_Ebot hμ1 hμ2
  let eFbot := orthBasisSubspaceEquiv V_F V_Fbot hν1 hν2
  have hSE : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : (V_Fᵀ * Λ * V_F).PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hSchur_E : (subspaceSchur V_E V_Ebot S).PosDef := posDef_subspaceSchur hS hμ1
  have hSchur_F : (subspaceSchur V_F V_Fbot Λ).PosDef := posDef_subspaceSchur hΛ hν1
  have hB_cov : B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν :=
    mkBlockMatrix_mul_cov_mul_transpose hμ1 hν1 hS hΛ hTEF_cov hTbot_cov
  have hG_cov : G * S * Gᵀ = Λ :=
    gaussianMKMatrix_mul_cov_mul_transpose hμ1 hν1 hν2 hS hΛ hTEF_cov hTbot_cov
  obtain ⟨hcoupl, hgauss⟩ := isCoupling_isGaussian_affine_map mμ mν hS.posSemidef hG_cov
  have hmap_MK : μ.map T_MK = ν := by
    have hcomp : T_MK = Prod.snd ∘ (fun x ↦ (x, mν + G.toEuclideanLin (x - mμ))) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), ← Measure.snd, hcoupl.snd_eq]
  have hT_MK_fst (x : EuclideanSpace ℝ (Fin p)) :
      V_Fᵀ.toEuclideanLin (T_MK x) =
        V_Fᵀ.toEuclideanLin mν + T_EF.toEuclideanLin (V_Eᵀ.toEuclideanLin x -
          V_Eᵀ.toEuclideanLin mμ) := by
    simp only [T_MK, gaussianMKMap_apply, map_add, map_sub, ← toEuclideanLin_mul,
      fst_proj_mul_gaussianMKMatrix S Λ T_EF T_bot hν1]
  have hT_MK_snd (x : EuclideanSpace ℝ (Fin p)) :
      V_Fbotᵀ.toEuclideanLin (T_MK x) =
        mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
          (V_Eᵀ.toEuclideanLin x) (V_Fᵀ.toEuclideanLin (T_MK x)) (V_Ebotᵀ.toEuclideanLin x) := by
    have hC_alt := mkCrossBlock_eq_sub_alt T_EF T_bot hμ1 hν1 hS hΛ hTEF_cov
    have hproj := snd_proj_mul_gaussianMKMatrix (V_E := V_E) (V_Ebot := V_Ebot) S Λ T_EF T_bot hν1
    let L_F := (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹
    let L_E := (V_Ebotᵀ * S * V_E) * (V_Eᵀ * S * V_E)⁻¹
    have h1 : V_Fbotᵀ.toEuclideanLin (T_MK x) =
        V_Fbotᵀ.toEuclideanLin mν +
          ((L_F * T_EF - T_bot * L_E) * V_Eᵀ + T_bot * V_Ebotᵀ).toEuclideanLin (x - mμ) := by
      dsimp only [T_MK]
      rw [gaussianMKMap_apply mμ mν V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot x, map_add,
        ← toEuclideanLin_mul, hproj, hC_alt]
      simp only [L_F, L_E, Matrix.mul_assoc]
    have h2 : mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
          (V_Eᵀ.toEuclideanLin x) (V_Fᵀ.toEuclideanLin (T_MK x)) (V_Ebotᵀ.toEuclideanLin x) =
        V_Fbotᵀ.toEuclideanLin mν +
          (((L_F * T_EF) * V_Eᵀ).toEuclideanLin (x - mμ) +
            ((T_bot * V_Ebotᵀ).toEuclideanLin (x - mμ) -
              ((T_bot * L_E) * V_Eᵀ).toEuclideanLin (x - mμ))) := by
      rw [mkFiberMap_def, gaussianSubspaceCondMean_def, gaussianSubspaceCondMean_def, hT_MK_fst x,
        add_sub_cancel_left]
      simp_rw [← map_sub V_Eᵀ.toEuclideanLin]
      rw [sub_add_eq_sub_sub, ← map_sub V_Ebotᵀ.toEuclideanLin, map_sub T_bot.toEuclideanLin]
      simp only [L_F, L_E, ← toEuclideanLin_mul, Matrix.mul_assoc]
      rw [add_assoc]
    rw [h1, h2]
    simp only [L_F, L_E, Matrix.sub_mul, toEuclideanLin_add, toEuclideanLin_sub, Matrix.mul_assoc]
    abel
  have hμ_marg := gaussian_subspace_marginals_and_cond mμ hμ1 hμ2 hS
  have hν_marg := gaussian_subspace_marginals_and_cond mν hν1 hν2 hΛ
  have hTE_cont : Continuous T_E := by
    refine eF.symm.continuous.comp (continuous_const.add ?_)
    exact T_EF.toEuclideanLin.continuous_of_finiteDimensional.comp
      (eE.continuous.sub continuous_const)
  have hTE_meas : Measurable T_E := hTE_cont.measurable
  have h_TE_pair : Measurable (fun xE : E ↦ (xE, T_E xE)) := measurable_id.prodMk hTE_meas
  have hπ_MK_eq_MK : π_MK = mongeKnothePlan E F γ_EF γ_bot := by
    let ψ : E × Eᗮ → (E × F) × (Eᗮ × Fᗮ) := fun w ↦
      ((w.1, T_E w.1), (w.2, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
        (w.1, T_E w.1) w.2))
    have hψ_val_cont : Continuous (fun w : E × Eᗮ ↦
        mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot (w.1, T_E w.1) w.2) :=
      continuous_mkSubspaceFiberVal_comp mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
        continuous_fst (hTE_cont.comp continuous_fst) continuous_snd
    have hψ_cont : Continuous ψ :=
      (continuous_fst.prodMk (hTE_cont.comp continuous_fst)).prodMk
        (continuous_snd.prodMk hψ_val_cont)
    have hψ_meas : Measurable ψ := hψ_cont.measurable
    have hcomp_prod : ((μ.map E.orthogonalProjectionOnto) ⊗ₘ orthCondKernel E μ).map ψ =
        γ_EF ⊗ₘ γ_bot := by
      ext s hs
      rw [Measure.map_apply hψ_meas hs, Measure.compProd_apply hs,
        Measure.compProd_apply (hs.preimage hψ_meas),
        show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) h_TE_pair]
      refine lintegral_congr_ae (.of_forall fun xE ↦ ?_)
      dsimp only
      have h_fz : Measurable (fun z : Eᗮ ↦
          (z, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot (xE, T_E xE) z)) :=
        measurable_id.prodMk
          (continuous_mkSubspaceFiberVal_comp mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
            continuous_const continuous_const continuous_id).measurable
      rw [show γ_bot (xE, T_E xE) = _ from
          mkSubspaceFiberKernel_apply mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot (xE, T_E xE),
        Measure.map_apply h_fz (measurable_prodMk_left hs)]
      rfl
    have hsub_eq : (subspacePairEquiv E F).symm ∘ ψ ∘ subspaceProdEquiv E =
        fun x ↦ (x, T_MK x) := by
      funext x
      apply Prod.ext
      · simp only [Function.comp_apply, subspacePairEquiv_symm_apply, subspaceProdEquiv_apply, ψ,
          Submodule.coe_orthogonalProjectionOnto_apply,
          E.starProjection_add_starProjection_orthogonal]
      · simp only [Function.comp_apply, subspacePairEquiv_symm_apply, subspaceProdEquiv_apply, ψ]
        have h1 : (T_E (E.orthogonalProjectionOnto x) : EuclideanSpace ℝ (Fin q)) =
            V_F.toEuclideanLin (V_Fᵀ.toEuclideanLin (T_MK x)) := by
          dsimp only [T_E, eE, eF, E]
          rw [basisSubspaceEquiv_symm_coe, basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2,
            hT_MK_fst x]
        have h2 : (mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
              (E.orthogonalProjectionOnto x, T_E (E.orthogonalProjectionOnto x))
              (Eᗮ.orthogonalProjectionOnto x) : EuclideanSpace ℝ (Fin q)) =
            V_Fbot.toEuclideanLin (V_Fbotᵀ.toEuclideanLin (T_MK x)) := by
          have hTE_val : eF (T_E (E.orthogonalProjectionOnto x)) =
              V_Fᵀ.toEuclideanLin (T_MK x) := by
            dsimp only [T_E, eE, eF, E]
            rw [LinearIsometryEquiv.apply_symm_apply,
              basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2, hT_MK_fst x]
          dsimp only [E]
          rw [mkSubspaceFiberVal_def, orthBasisSubspaceEquiv_symm_coe,
            basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2,
            orthBasisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2, hTE_val, ← hT_MK_snd x]
        rw [h1, h2, ← toEuclideanLin_mul, ← toEuclideanLin_mul, ← toEuclideanLin_add,
          orthBasis_mul_transpose hν2, Matrix.toLpLin_one, LinearMap.id_apply]
    have hfin := hcomp_prod
    rw [compProd_orthCondKernel E μ,
      Measure.map_map hψ_meas (subspaceProdEquiv E).continuous.measurable] at hfin
    have hfin2 := congrArg (Measure.map (subspacePairEquiv E F).symm) hfin
    rw [Measure.map_map (subspacePairEquiv E F).symm.continuous.measurable
        (hψ_meas.comp (subspaceProdEquiv E).continuous.measurable),
      hsub_eq, ← mongeKnothePlan_def] at hfin2
    exact hfin2
  have hproj_mem : π_MK ∈ subspaceProjCouplings E F μ ν γ_EF := by
    rw [mem_subspaceProjCouplings_iff]
    refine ⟨hcoupl, ?_⟩
    rw [hπ_MK_eq_MK, mongeKnothePlan_def, Measure.map_map
      (E.orthogonalProjectionOnto.continuous.prodMap
        F.orthogonalProjectionOnto.continuous).measurable
      (subspacePairEquiv E F).symm.continuous.measurable]
    have hcomp : (Prod.map E.orthogonalProjectionOnto F.orthogonalProjectionOnto) ∘
        ((subspacePairEquiv E F).symm : (E × F) × (Eᗮ × Fᗮ) → _) = Prod.fst := by
      funext w; refine Prod.ext ?_ ?_ <;> simp
    rw [hcomp]
    exact Measure.fst_compProd γ_EF γ_bot
  have hγ_EF_coord_eq : γ_EF.map (Prod.map eE eF) =
      (multivariateGaussian (V_Eᵀ.toEuclideanLin mμ) (V_Eᵀ * S * V_E)).map
        (fun x_E ↦
          V_Fᵀ.toEuclideanLin mν + T_EF.toEuclideanLin (x_E - V_Eᵀ.toEuclideanLin mμ) |>
            fun y_F ↦ (x_E, y_F)) := by
    rw [show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl,
      Measure.map_map (eE.continuous.prodMap eF.continuous).measurable h_TE_pair,
      ← hμ_marg.2.2.2.2.2.2.2.2.1,
      Measure.map_map (by fun_prop) eE.continuous.measurable]
    refine congrArg (fun f ↦ (μ.map E.orthogonalProjectionOnto).map f) ?_
    funext xE
    dsimp only [Function.comp_apply, Prod.map_apply, T_E]
    rw [eF.apply_symm_apply]
  have hγ_EF_opt := gaussianRestrictedGWSq_optimal_affine
    (V_Eᵀ.toEuclideanLin mμ) (V_Fᵀ.toEuclideanLin mν) hSE.posSemidef hΛF.posSemidef hTEF_cov
    hTEF_opt
  rw [← hγ_EF_coord_eq] at hγ_EF_opt
  have hcond_opt (x_E y_F : EuclideanSpace ℝ (Fin k)) :
      IsCoupling (γ_bot_coord (x_E, y_F)) (κ_μ x_E) (κ_ν y_F) ∧
        IsGaussian (γ_bot_coord (x_E, y_F)) ∧
        gromovWassersteinDistortion 2 (distSqKernel r₁) (distSqKernel r₂)
            (γ_bot_coord (x_E, y_F)) ^ (2 : ℝ) =
          gaussianRestrictedGWSq (κ_μ x_E) (κ_ν y_F) := by
    have hμ_ker := hμ_marg.2.2.2.2.2.2.2.1 x_E
    have hν_ker := hν_marg.2.2.2.2.2.2.2.1 y_F
    have hopt_fib := gaussianRestrictedGWSq_optimal_affine
      (gaussianSubspaceCondMean mμ V_E V_Ebot S x_E)
      (gaussianSubspaceCondMean mν V_F V_Fbot Λ y_F)
      hSchur_E.posSemidef hSchur_F.posSemidef hTbot_cov hTbot_opt
    have hκμ_eq : κ_μ x_E =
        multivariateGaussian (gaussianSubspaceCondMean mμ V_E V_Ebot S x_E)
          (subspaceSchur V_E V_Ebot S) := by
      rw [gaussianSubspaceCondMean_def]
      exact hμ_ker
    have hκν_eq : κ_ν y_F =
        multivariateGaussian (gaussianSubspaceCondMean mν V_F V_Fbot Λ y_F)
          (subspaceSchur V_F V_Fbot Λ) := by
      rw [gaussianSubspaceCondMean_def]
      exact hν_ker
    rw [show γ_bot_coord (x_E, y_F) = _ from
        mkFiberKernel_apply mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot x_E y_F,
      show ((orthBasisSwapMatrix V_E V_Ebot)ᵀ.toEuclideanLin mμ).gaussianCondKernel
        ((orthBasisSwapMatrix V_E V_Ebot)ᵀ * S * orthBasisSwapMatrix V_E V_Ebot) x_E = κ_μ x_E
        from rfl,
      hκμ_eq, hκν_eq]
    simpa only [mkFiberMap_def] using hopt_fib
  have hcond_distrib :
      condDistrib (fun z ↦ (V_Ebotᵀ.toEuclideanLin z.1, V_Fbotᵀ.toEuclideanLin z.2))
        (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2)) π_MK =ᵐ[
          π_MK.map (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2))]
        γ_bot_coord := by
    let p_obs : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) →
        EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
      fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2)
    let p_lat : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) →
        EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂) :=
      fun z ↦ (V_Ebotᵀ.toEuclideanLin z.1, V_Fbotᵀ.toEuclideanLin z.2)
    have hpair_eq : π_MK.map (fun z ↦ (p_obs z, p_lat z)) =
        (π_MK.map p_obs) ⊗ₘ γ_bot_coord := by
      let Φ : (E × F) × (Eᗮ × Fᗮ) ≃ᵐ
          (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
            (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) :=
        ((eE.toHomeomorph.prodCongr eF.toHomeomorph).prodCongr
          (eEbot.toHomeomorph.prodCongr eFbot.toHomeomorph)).toMeasurableEquiv
      have hΦ_eq : (fun z ↦ (p_obs z, p_lat z)) = Φ ∘ subspacePairEquiv E F := by
        funext z
        rw [Function.comp_apply, subspacePairEquiv_apply]
        dsimp only [Φ, p_obs, p_lat, eE, eF, eEbot, eFbot, E, F]
        exact Prod.ext
          (Prod.ext (basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2 z.1).symm
            (basisSubspaceEquiv_orthogonalProjectionOnto hν1 hν2 z.2).symm)
          (Prod.ext (orthBasisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2 z.1).symm
            (orthBasisSubspaceEquiv_orthogonalProjectionOnto hν1 hν2 z.2).symm)
      have hmap_π : π_MK.map (fun z ↦ (p_obs z, p_lat z)) = (γ_EF ⊗ₘ γ_bot).map Φ := by
        rw [hΦ_eq, ← Measure.map_map Φ.measurable (subspacePairEquiv E F).continuous.measurable,
          hπ_MK_eq_MK, map_subspacePairEquiv_mongeKnothePlan]
      have hp_obs_eq : π_MK.map p_obs = γ_EF.map (Prod.map eE eF) := by
        have hcomp : p_obs = (Prod.map eE eF) ∘ (Prod.map E.orthogonalProjectionOnto
            F.orthogonalProjectionOnto) := by
          funext z
          exact Prod.ext (basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2 z.1).symm
            (basisSubspaceEquiv_orthogonalProjectionOnto hν1 hν2 z.2).symm
        rw [hcomp, ← Measure.map_map (eE.continuous.prodMap eF.continuous).measurable
          (E.orthogonalProjectionOnto.continuous.prodMap
            F.orthogonalProjectionOnto.continuous).measurable,
          (mem_subspaceProjCouplings_iff.mp hproj_mem).2]
      rw [hmap_π, hp_obs_eq]
      ext s hs
      have hfin_EF : IsFiniteMeasure γ_EF := by
        rw [show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl]
        infer_instance
      have h_fst_eq : γ_EF.map Prod.fst = μ.map E.orthogonalProjectionOnto := by
        rw [show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl,
          Measure.map_map measurable_fst h_TE_pair]
        exact Measure.map_id
      have h_ae_p : ∀ᵐ p ∂γ_EF,
          (orthCondKernel E μ p.1).map eEbot = κ_μ (eE p.1) := by
        refine ae_of_ae_map
          (p := fun xE : E ↦ (orthCondKernel E μ xE).map eEbot = κ_μ (eE xE))
          measurable_fst.aemeasurable ?_
        rw [h_fst_eq]
        exact hμ_marg.2.2.2.2.2.2.2.2.2
      rw [Measure.map_apply Φ.measurable hs, Measure.compProd_apply (hs.preimage Φ.measurable),
        Measure.compProd_apply hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
          (eE.continuous.prodMap eF.continuous).measurable]
      refine lintegral_congr_ae ?_
      filter_upwards [h_ae_p] with p hp
      dsimp only [Prod.map]
      have hbot_eq : (γ_bot p).map (Prod.map eEbot eFbot) = γ_bot_coord (eE p.1, eF p.2) := by
        have h_fz1 : Measurable (fun z : Eᗮ ↦
            (z, mkSubspaceFiberVal mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot p z)) :=
          measurable_id.prodMk
            (continuous_mkSubspaceFiberVal_comp mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot
              continuous_const continuous_const continuous_id).measurable
        have h_fz2 : Measurable (fun x_Ebot : EuclideanSpace ℝ (Fin r₁) ↦
            (x_Ebot, mkFiberMap mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
              (eE p.1) (eF p.2) x_Ebot)) :=
          measurable_id.prodMk (continuous_mkFiberMap_comp mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot
            continuous_const continuous_const continuous_id).measurable
        rw [show γ_bot p = _ from mkSubspaceFiberKernel_apply mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot p,
          show γ_bot_coord (eE p.1, eF p.2) = _ from
            mkFiberKernel_apply mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot (eE p.1) (eF p.2),
          Measure.map_map (eEbot.continuous.prodMap eFbot.continuous).measurable h_fz1,
          ← hp, Measure.map_map h_fz2 eEbot.continuous.measurable]
        refine congrArg (fun f ↦ (orthCondKernel E μ p.1).map f) ?_
        funext z
        dsimp only [Function.comp_apply, Prod.map_apply]
        rw [mkSubspaceFiberVal_def]
        exact Prod.ext rfl (eFbot.apply_symm_apply _)
      rw [← hbot_eq, Measure.map_apply (eEbot.continuous.prodMap eFbot.continuous).measurable
        (measurable_prodMk_left hs)]
      congr 1
    exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
      (μ := π_MK) (X := p_obs) (Y := p_lat) (by fun_prop) (by fun_prop) hpair_eq
  exact ⟨hB_cov, hG_cov, hmap_MK, hcoupl, hgauss, hπ_MK_eq_MK, hproj_mem,
    hγ_EF_opt, hcond_opt, hcond_distrib⟩

/-- Existence wrapper for **Proposition 3** (`neurips_2021.tex:329-347`): starting solely from
`q ≤ p`, `k = k'`, orthonormal block bases `(V_E, V_{E^\bot})` and `(V_F, V_{F^\bot})`, and
positive definite covariances `Σ, Λ`, there exist `T_{E,F}` and `T_bot` (from
`exists_antitone_spectral_decomp_of_posDef` and `salmonaMongeMatrix`) satisfying all conclusions of
`prop3_gaussian_mk_transport_map`. -/
theorem exists_prop3_gaussian_mk_transport_map {p q k k' r₁ r₂ : ℕ}
    (hqp : q ≤ p) (hkk : k = k')
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k') ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef) :
    let μ := multivariateGaussian mμ S
    let ν := multivariateGaussian mν Λ
    let Vμ := orthBasisMatrix V_E V_Ebot
    let Vν := orthBasisMatrix V_F V_Fbot
    let E := basisSubspace V_E
    let F := basisSubspace V_F
    let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
    let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
    let V_swap_μ := orthBasisSwapMatrix V_E V_Ebot
    let V_swap_ν := orthBasisSwapMatrix V_F V_Fbot
    let κ_μ := (V_swap_μᵀ.toEuclideanLin mμ).gaussianCondKernel (V_swap_μᵀ * S * V_swap_μ)
    let κ_ν := (V_swap_νᵀ.toEuclideanLin mν).gaussianCondKernel (V_swap_νᵀ * Λ * V_swap_ν)
    ∃ (T_EF : Matrix (Fin k') (Fin k) ℝ) (T_bot : Matrix (Fin r₂) (Fin r₁) ℝ)
      (C : Matrix (Fin r₂) (Fin k) ℝ)
      (γ_bot : Kernel (E × F) (Eᗮ × Fᗮ))
      (γ_bot_coord : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))
        (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂))),
      let B := Matrix.fromBlocks T_EF 0 C T_bot
      let G := Vν * B * Vμᵀ
      let T_MK : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) :=
        fun x ↦ mν + G.toEuclideanLin (x - mμ)
      let π_MK := μ.map (fun x ↦ (x, T_MK x))
      let T_E : E → F := fun xE ↦
        eF.symm (V_Fᵀ.toEuclideanLin mν + T_EF.toEuclideanLin (eE xE - V_Eᵀ.toEuclideanLin mμ))
      let γ_EF := (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
      T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F ∧
        T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ = subspaceSchur V_F V_Fbot Λ ∧
        (C * (V_Eᵀ * S * V_E) + T_bot * (V_Ebotᵀ * S * V_E)) * T_EFᵀ = V_Fbotᵀ * Λ * V_F ∧
        B * (Vμᵀ * S * Vμ) * Bᵀ = Vνᵀ * Λ * Vν ∧
        G * S * Gᵀ = Λ ∧
        μ.map T_MK = ν ∧
        IsCoupling π_MK μ ν ∧
        IsGaussian π_MK ∧
        π_MK = mongeKnothePlan E F γ_EF γ_bot ∧
        π_MK ∈ subspaceProjCouplings E F μ ν γ_EF ∧
        (let γ_EF_coord := γ_EF.map (Prod.map eE eF)
         IsCoupling γ_EF_coord (multivariateGaussian (V_Eᵀ.toEuclideanLin mμ) (V_Eᵀ * S * V_E))
           (multivariateGaussian (V_Fᵀ.toEuclideanLin mν) (V_Fᵀ * Λ * V_F)) ∧
           IsGaussian γ_EF_coord ∧
           gromovWassersteinDistortion 2 (distSqKernel k) (distSqKernel k') γ_EF_coord ^ (2 : ℝ) =
             gaussianRestrictedGWSq (multivariateGaussian (V_Eᵀ.toEuclideanLin mμ) (V_Eᵀ * S * V_E))
               (multivariateGaussian (V_Fᵀ.toEuclideanLin mν) (V_Fᵀ * Λ * V_F))) ∧
        (∀ (x_E : EuclideanSpace ℝ (Fin k)) (y_F : EuclideanSpace ℝ (Fin k')),
          IsCoupling (γ_bot_coord (x_E, y_F)) (κ_μ x_E) (κ_ν y_F) ∧
            IsGaussian (γ_bot_coord (x_E, y_F)) ∧
            gromovWassersteinDistortion 2 (distSqKernel r₁) (distSqKernel r₂)
                (γ_bot_coord (x_E, y_F)) ^ (2 : ℝ) =
              gaussianRestrictedGWSq (κ_μ x_E) (κ_ν y_F)) ∧
        (condDistrib (fun z ↦ (V_Ebotᵀ.toEuclideanLin z.1, V_Fbotᵀ.toEuclideanLin z.2))
          (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2)) π_MK =ᵐ[
            π_MK.map (fun z ↦ (V_Eᵀ.toEuclideanLin z.1, V_Fᵀ.toEuclideanLin z.2))]
          γ_bot_coord) := by
  subst hkk
  have hp : p = k + r₁ := card_eq_add_of_orth hμ1 hμ2
  have hq : q = k + r₂ := card_eq_add_of_orth hν1 hν2
  have hr : r₂ ≤ r₁ := by omega
  have hSE : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : (V_Fᵀ * Λ * V_F).PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hSchur_E : (subspaceSchur V_E V_Ebot S).PosDef := posDef_subspaceSchur hS hμ1
  have hSchur_F : (subspaceSchur V_F V_Fbot Λ).PosDef := posDef_subspaceSchur hΛ hν1
  obtain ⟨P_E, α_E, hPE, hαE_anti, hαE_pos, hSE_eq⟩ := exists_antitone_spectral_decomp_of_posDef hSE
  obtain ⟨P_F, β_F, hPF, hβF_anti, hβF_pos, hΛF_eq⟩ := exists_antitone_spectral_decomp_of_posDef hΛF
  obtain ⟨P_Eb, α_b, hPEb, hαb_anti, hαb_pos, hEb_eq⟩ :=
    exists_antitone_spectral_decomp_of_posDef hSchur_E
  obtain ⟨P_Fb, β_b, hPFb, hβb_anti, hβb_pos, hFb_eq⟩ :=
    exists_antitone_spectral_decomp_of_posDef hSchur_F
  let T_EF := salmonaMongeMatrix P_E P_F α_E β_F (fun _ ↦ 1)
  let T_bot := salmonaMongeMatrix P_Eb P_Fb α_b β_b (fun _ ↦ 1)
  have hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F := by
    rw [hSE_eq, hΛF_eq]
    exact salmonaMongeMatrix_mul_cov_mul_transpose le_rfl hPE hαE_pos (fun j ↦ (hβF_pos j).le)
      (fun _ ↦ one_pow 2)
  have hTbot_cov : T_bot * subspaceSchur V_E V_Ebot S * T_botᵀ = subspaceSchur V_F V_Fbot Λ := by
    rw [hEb_eq, hFb_eq]
    exact salmonaMongeMatrix_mul_cov_mul_transpose hr hPEb hαb_pos (fun j ↦ (hβb_pos j).le)
      (fun _ ↦ one_pow 2)
  have hTEF_opt := (gaussianRestrictedGW_optimal_mongeMap le_rfl (0 : EuclideanSpace ℝ (Fin k))
    (0 : EuclideanSpace ℝ (Fin k)) hSE_eq hΛF_eq hPE hPF hαE_anti hβF_anti hαE_pos
    (fun j ↦ (hβF_pos j).le) (fun _ ↦ one_pow 2)).2.2.1
  have hTbot_opt := (gaussianRestrictedGW_optimal_mongeMap hr (0 : EuclideanSpace ℝ (Fin r₁))
    (0 : EuclideanSpace ℝ (Fin r₂)) hEb_eq hFb_eq hPEb hPFb hαb_anti hβb_anti hαb_pos
    (fun j ↦ (hβb_pos j).le) (fun _ ↦ one_pow 2)).2.2.1
  have hTEF_opt' : gromovWassersteinDistortion 2 (distSqKernel k) (distSqKernel k)
      ((multivariateGaussian 0 (V_Eᵀ * S * V_E)).map (fun x ↦ (x, T_EF.toEuclideanLin x))) ^
        (2 : ℝ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 (V_Eᵀ * S * V_E))
        (multivariateGaussian 0 (V_Fᵀ * Λ * V_F)) := by
    simpa only [salmonaMongeMap_apply, zero_add, sub_zero] using hTEF_opt
  have hTbot_opt' : gromovWassersteinDistortion 2 (distSqKernel r₁) (distSqKernel r₂)
      ((multivariateGaussian 0 (subspaceSchur V_E V_Ebot S)).map
        (fun x ↦ (x, T_bot.toEuclideanLin x))) ^ (2 : ℝ) =
      gaussianRestrictedGWSq (multivariateGaussian 0 (subspaceSchur V_E V_Ebot S))
        (multivariateGaussian 0 (subspaceSchur V_F V_Fbot Λ)) := by
    simpa only [salmonaMongeMap_apply, zero_add, sub_zero] using hTbot_opt
  have hprop := prop3_gaussian_mk_transport_map mμ mν hμ1 hμ2 hν1 hν2 hS hΛ T_EF T_bot
    hTEF_cov hTbot_cov hTEF_opt' hTbot_opt'
  let C := mkCrossBlock V_E V_Ebot V_F V_Fbot S Λ T_EF T_bot
  have hC_rel :
      (C * (V_Eᵀ * S * V_E) + T_bot * (V_Ebotᵀ * S * V_E)) * T_EFᵀ = V_Fbotᵀ * Λ * V_F := by
    have hblk := hprop.1
    rw [orthBasis_cov_eq_fromBlocks V_E V_Ebot S, orthBasis_cov_eq_fromBlocks V_F V_Fbot Λ,
      mkBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hblk
    ext i j
    have hij := congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) hblk
    simpa only [C, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.transpose_zero,
      Matrix.fromBlocks_apply₂₁] using hij
  exact ⟨T_EF, T_bot, C, mkSubspaceFiberKernel mμ mν hμ1 hμ2 hν1 hν2 S Λ T_bot,
    mkFiberKernel mμ mν V_E V_Ebot V_F V_Fbot S Λ T_bot,
    hTEF_cov, hTbot_cov, hC_rel, hprop⟩

end MongeKnotheGaussians

/-! ### 2. Proposition 4: Monge–Independent Covariance Formula Between Centered Gaussians -/

section MongeIndependentGaussians

/-- Cross-covariance block
`C = (V_E Σ_E + V_{E^\bot} Σ_{E^\bot E}) T_{E,F}ᵀ (V_Fᵀ + Λ_F⁻¹ Λ_{F^\bot F}ᵀ V_{F^\bot}ᵀ)`
of the centered Monge–Independent Gaussian coupling (`neurips_2021.tex:360`,
`appendix.tex:267`). -/
def miCrossCov {p q k k' r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k') ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  (V_E * (V_Eᵀ * S * V_E) + V_Ebot * (V_Ebotᵀ * S * V_E)) * T_EFᵀ *
    (V_Fᵀ + (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ * V_Fbotᵀ)

lemma miCrossCov_def {p q k k' r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k') ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) :
    miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF =
      (V_E * (V_Eᵀ * S * V_E) + V_Ebot * (V_Ebotᵀ * S * V_E)) * T_EFᵀ *
        (V_Fᵀ + (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ * V_Fbotᵀ) := by rfl

/-- Joint `(p + q) × (p + q)` block covariance matrix `Γ = [[Σ, C], [Cᵀ, Λ]]` of the centered
Monge–Independent Gaussian coupling (`neurips_2021.tex:358`). -/
def miJointCov {p q k k' r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k') ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  let C := miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF
  Matrix.fromBlocks S C Cᵀ Λ

lemma miJointCov_def {p q k k' r₁ r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_Ebot : Matrix (Fin p) (Fin r₁) ℝ)
    (V_F : Matrix (Fin q) (Fin k') ℝ) (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) :
    miJointCov V_E V_Ebot V_F V_Fbot S Λ T_EF =
      Matrix.fromBlocks S (miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF)
        (miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF)ᵀ Λ := by rfl

/-- Block lower-triangular covariance factor `L = [[I_p, 0], [K, V_{F^\bot}]]` witnessing
`L * fromBlocks Σ 0 0 (Λ / Λ_F) * Lᵀ = miJointCov`. -/
def miFactorMatrix {p q k k' r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_F : Matrix (Fin q) (Fin k') ℝ)
    (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin r₂) ℝ :=
  let K := (V_F + V_Fbot * (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹) * T_EF * V_Eᵀ
  Matrix.fromBlocks 1 0 K V_Fbot

lemma miFactorMatrix_def {p q k k' r₂ : ℕ}
    (V_E : Matrix (Fin p) (Fin k) ℝ) (V_F : Matrix (Fin q) (Fin k') ℝ)
    (V_Fbot : Matrix (Fin q) (Fin r₂) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) :
    miFactorMatrix V_E V_F V_Fbot Λ T_EF =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0
        ((V_F + V_Fbot * (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹) * T_EF * V_Eᵀ)
        V_Fbot := by rfl

/-- Block representation of `miCrossCov` in the orthonormal bases `(V_E, V_{E^\bot})` and
`(V_F, V_{F^\bot})` (`appendix.tex:259-263`). -/
theorem miCrossCov_orthBasis_eq_fromBlocks {p q k k' r₁ r₂ : ℕ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k') ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (S : Matrix (Fin p) (Fin p) ℝ) (Λ : Matrix (Fin q) (Fin q) ℝ)
    (T_EF : Matrix (Fin k') (Fin k) ℝ) :
    let Vμ := orthBasisMatrix V_E V_Ebot
    let Vν := orthBasisMatrix V_F V_Fbot
    Vμᵀ * miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF * Vν =
      Matrix.fromBlocks ((V_Eᵀ * S * V_E) * T_EFᵀ)
        ((V_Eᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ)
        ((V_Ebotᵀ * S * V_E) * T_EFᵀ)
        ((V_Ebotᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ) := by
  let S_E := V_Eᵀ * S * V_E
  let S_EbotE := V_Ebotᵀ * S * V_E
  let R := (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ
  let M₁ := V_E * S_E + V_Ebot * S_EbotE
  let M₂ := V_Fᵀ + R * V_Fbotᵀ
  have hleft : (orthBasisMatrix V_E V_Ebot)ᵀ * M₁ = Matrix.fromRows S_E S_EbotE := by
    rw [orthBasisMatrix_def, Matrix.transpose_fromCols, Matrix.fromRows_mul]
    have h1 : V_Eᵀ * M₁ = S_E := by
      dsimp only [M₁]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, orthBasis_fst_orth hμ1, Matrix.one_mul,
        ← Matrix.mul_assoc, orthBasis_fst_snd_zero hμ1, Matrix.zero_mul, add_zero]
    have h2 : V_Ebotᵀ * M₁ = S_EbotE := by
      dsimp only [M₁]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, orthBasis_snd_fst_zero hμ1, Matrix.zero_mul,
        zero_add, ← Matrix.mul_assoc, orthBasis_snd_orth hμ1, Matrix.one_mul]
    rw [h1, h2]
  have hright : M₂ * orthBasisMatrix V_F V_Fbot = Matrix.fromCols 1 R := by
    rw [orthBasisMatrix_def, Matrix.mul_fromCols]
    have h1 : M₂ * V_F = 1 := by
      dsimp only [M₂]
      rw [Matrix.add_mul, orthBasis_fst_orth hν1, Matrix.mul_assoc, orthBasis_snd_fst_zero hν1,
        Matrix.mul_zero, add_zero]
    have h2 : M₂ * V_Fbot = R := by
      dsimp only [M₂]
      rw [Matrix.add_mul, orthBasis_fst_snd_zero hν1, zero_add, Matrix.mul_assoc,
        orthBasis_snd_orth hν1, Matrix.mul_one]
    rw [h1, h2]
  calc (orthBasisMatrix V_E V_Ebot)ᵀ * miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF *
        orthBasisMatrix V_F V_Fbot
      = ((orthBasisMatrix V_E V_Ebot)ᵀ * M₁) * T_EFᵀ * (M₂ * orthBasisMatrix V_F V_Fbot) := by
        rw [miCrossCov_def]
        simp only [M₁, M₂, R, S_E, S_EbotE, Matrix.mul_assoc]
    _ = (Matrix.fromRows S_E S_EbotE * T_EFᵀ) * Matrix.fromCols 1 R := by rw [hleft, hright]
    _ = Matrix.fromRows (S_E * T_EFᵀ) (S_EbotE * T_EFᵀ) * Matrix.fromCols 1 R := by
        rw [Matrix.fromRows_mul]
    _ = Matrix.fromBlocks (S_E * T_EFᵀ) (S_E * T_EFᵀ * R) (S_EbotE * T_EFᵀ)
          (S_EbotE * T_EFᵀ * R) := by
        rw [Matrix.fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
    _ = _ := by
        simp only [S_E, S_EbotE, R, Matrix.mul_assoc]

/-- **Proposition 4 (Monge–Independent closed-form between centered Gaussians)**
(`neurips_2021.tex:356-363`, `appendix.tex:190-271`): for centered non-degenerate Gaussians
`μ = N(0_p, Σ)` and `ν = N(0_q, Λ)` decomposed in orthonormal bases `(V_E, V_{E^\bot})` and
`(V_F, V_{F^\bot})`, given any linear transport matrix `T_{E,F} : ℝ^{k' × k}` satisfying
`T_{E,F} Σ_E T_{E,F}ᵀ = Λ_F` (for example, an optimal inner-GW or Gaussian-restricted GW Monge map),
the Monge–Independent coupling `π_MI = mongeIndependentPlan E F μ ν γ_EF` is the degenerate
multivariate Gaussian `N(0_{p+q}, Γ)` where `Γ = [[Σ, C], [Cᵀ, Λ]]`, `C = miCrossCov`,
`crossCovMatrix π_MI Prod.fst Prod.snd = C`, and `V_μᵀ C V_ν` matches the explicit 4-block form
in `appendix.tex:259-263`. -/
theorem prop4_gaussian_mi_covariance {p q k k' r₁ r₂ : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k') ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef)
    (T_EF : Matrix (Fin k') (Fin k) ℝ)
    (hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Λ
    let E := basisSubspace V_E
    let F := basisSubspace V_F
    let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
    let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
    let T_E : E → F := fun xE ↦ eF.symm (T_EF.toEuclideanLin (eE xE))
    let γ_EF := (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
    let π_MI := mongeIndependentPlan E F μ ν γ_EF
    let C := miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF
    let Γ := miJointCov V_E V_Ebot V_F V_Fbot S Λ T_EF
    Γ.PosSemidef ∧
      IsCoupling π_MI μ ν ∧
      IsGaussian π_MI ∧
      π_MI ∈ subspaceProjCouplings E F μ ν γ_EF ∧
      π_MI = (multivariateGaussian 0 Γ).map EuclideanSpace.sumEquivProd ∧
      crossCovMatrix π_MI Prod.fst Prod.snd = C ∧
      (orthBasisMatrix V_E V_Ebot)ᵀ * C * orthBasisMatrix V_F V_Fbot =
        Matrix.fromBlocks ((V_Eᵀ * S * V_E) * T_EFᵀ)
          ((V_Eᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ)
          ((V_Ebotᵀ * S * V_E) * T_EFᵀ)
          ((V_Ebotᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ) := by
  intro μ ν E F eE eF T_E γ_EF π_MI C Γ
  let eEbot := orthBasisSubspaceEquiv V_E V_Ebot hμ1 hμ2
  let eFbot := orthBasisSubspaceEquiv V_F V_Fbot hν1 hν2
  have hSE : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : (V_Fᵀ * Λ * V_F).PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  have hSchur_F : (subspaceSchur V_F V_Fbot Λ).PosDef := posDef_subspaceSchur hΛ hν1
  let S_bot := subspaceSchur V_F V_Fbot Λ
  let L := miFactorMatrix V_E V_F V_Fbot Λ T_EF
  let K := (V_F + V_Fbot * (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹) * T_EF * V_Eᵀ
  let L_F := (V_Fbotᵀ * Λ * V_F) * (V_Fᵀ * Λ * V_F)⁻¹
  have hdiag_psd : (Matrix.fromBlocks S 0 0 S_bot).PosSemidef :=
    posSemidef_fromBlocks_diag hS.posSemidef hSchur_F.posSemidef
  have hL_cov : L * Matrix.fromBlocks S 0 0 S_bot * Lᵀ = Γ := by
    dsimp only [Γ, L]
    rw [miJointCov_def, miCrossCov_def, miFactorMatrix_def]
    exact miFactorMatrix_mul_cov_mul_transpose hμ2 hν1 hν2 hS hΛ hTEF_cov
  have hΓ_psd : Γ.PosSemidef := by
    rw [← hL_cov]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_psd.mul_mul_conjTranspose_same L
  have hμ_marg := gaussian_subspace_marginals_and_cond (0 : EuclideanSpace ℝ (Fin p)) hμ1 hμ2 hS
  have hν_marg := gaussian_subspace_marginals_and_cond (0 : EuclideanSpace ℝ (Fin q)) hν1 hν2 hΛ
  have hTE_cont : Continuous T_E :=
    eF.symm.continuous.comp (T_EF.toEuclideanLin.continuous_of_finiteDimensional.comp eE.continuous)
  have hTE_meas : Measurable T_E := hTE_cont.measurable
  have h_TE_pair : Measurable (fun xE : E ↦ (xE, T_E xE)) := measurable_id.prodMk hTE_meas
  have hTE_map : (μ.map E.orthogonalProjectionOnto).map T_E = ν.map F.orthogonalProjectionOnto := by
    have h1 : ((μ.map E.orthogonalProjectionOnto).map T_E).map eF =
        multivariateGaussian 0 (V_Fᵀ * Λ * V_F) := by
      rw [Measure.map_map eF.continuous.measurable hTE_meas]
      have hcomp : eF ∘ T_E = T_EF.toEuclideanLin ∘ eE := by
        funext xE; simp only [Function.comp_apply, T_E, eF.apply_symm_apply]
      rw [hcomp, ← Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
        eE.continuous.measurable, hμ_marg.2.2.2.2.2.2.2.2.1, map_zero]
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k)) hSE.posSemidef T_EF 0
      simpa only [map_zero, zero_add, add_zero, hTEF_cov] using haff
    have h2 : (ν.map F.orthogonalProjectionOnto).map eF =
        multivariateGaussian 0 (V_Fᵀ * Λ * V_F) := by
      simpa only [map_zero] using hν_marg.2.2.2.2.2.2.2.2.1
    have h3 := congrArg (Measure.map eF.symm) (h1.trans h2.symm)
    simpa only [Measure.map_map eF.symm.continuous.measurable eF.continuous.measurable,
      LinearIsometryEquiv.symm_comp_self, Measure.map_id] using h3
  have hγEF : IsCoupling γ_EF (μ.map E.orthogonalProjectionOnto)
      (ν.map F.orthogonalProjectionOnto) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
        from rfl, Measure.map_map measurable_fst h_TE_pair]
      exact Measure.map_id
    · rw [Measure.snd, show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
        from rfl, Measure.map_map measurable_snd h_TE_pair]
      exact hTE_map
  have hproj_mem : π_MI ∈ subspaceProjCouplings E F μ ν γ_EF :=
    mongeIndependentPlan_mem_subspaceProjCouplings hγEF
  have hcoupl : IsCoupling π_MI μ ν := (mem_subspaceProjCouplings_iff.mp hproj_mem).1
  let η : Measure (EuclideanSpace ℝ (Fin r₂)) := multivariateGaussian 0 S_bot
  let φ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin r₂) →
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
    fun w ↦ (w.1, K.toEuclideanLin w.1 + V_Fbot.toEuclideanLin w.2)
  have hφ_cont : Continuous φ :=
    continuous_fst.prodMk
      ((K.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_fst).add
        (V_Fbot.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_snd))
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_comp : φ ∘ EuclideanSpace.sumEquivProd =
      EuclideanSpace.sumEquivProd ∘ L.toEuclideanLin := by
    funext u
    apply Prod.ext
    · ext i
      change u (Sum.inl i) = (L.toEuclideanLin u) (Sum.inl i)
      simp [L, miFactorMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
    · ext j
      change (K.toEuclideanLin (WithLp.toLp 2 fun i ↦ u (Sum.inl i)) +
          V_Fbot.toEuclideanLin (WithLp.toLp 2 fun i ↦ u (Sum.inr i))) j =
        ((miFactorMatrix V_E V_F V_Fbot Λ T_EF).toEuclideanLin u) (Sum.inr j)
      rw [miFactorMatrix_def]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      rfl
  have hGauss_push : (multivariateGaussian 0 Γ).map EuclideanSpace.sumEquivProd =
      (μ.prod η).map φ := by
    have hprod := prod_multivariateGaussian_eq_fromBlocks (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin r₂)) hS.posSemidef hSchur_F.posSemidef
    have hm0 : EuclideanSpace.sumEquivProd.symm
        ((0 : EuclideanSpace ℝ (Fin p)), (0 : EuclideanSpace ℝ (Fin r₂))) = 0 := by
      ext i; rcases i with i | i <;> rfl
    rw [hm0] at hprod
    have hL_aff : (multivariateGaussian 0 (Matrix.fromBlocks S 0 0 S_bot)).map
        L.toEuclideanLin = multivariateGaussian 0 Γ := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p ⊕ Fin r₂)) hdiag_psd L 0
      simpa only [map_zero, zero_add, add_zero, hL_cov] using h
    rw [hprod, Measure.map_map hφ_meas EuclideanSpace.sumEquivProd.continuous.measurable,
      hφ_comp, ← Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable
        (LinearMap.continuous_of_finiteDimensional _).measurable, hL_aff]
  let ψ : (E × Eᗮ) × EuclideanSpace ℝ (Fin r₂) → (E × F) × (Eᗮ × Fᗮ) := fun w ↦
    ((w.1.1, T_E w.1.1), (w.1.2, eFbot.symm (L_F.toEuclideanLin (eF (T_E w.1.1)) + w.2)))
  have hψ_cont : Continuous ψ := by
    refine ((continuous_fst.comp continuous_fst).prodMk
        (hTE_cont.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (eFbot.symm.continuous.comp ?_))
    exact (L_F.toEuclideanLin.continuous_of_finiteDimensional.comp
      (eF.continuous.comp (hTE_cont.comp (continuous_fst.comp continuous_fst)))).add continuous_snd
  have hψ_meas : Measurable ψ := hψ_cont.measurable
  have hψ_comp : (subspacePairEquiv E F : _ → _) ∘ φ ∘
      Prod.map (subspaceProdEquiv E).symm id = ψ := by
    funext w
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    let x := (subspaceProdEquiv E).symm w.1
    let y := K.toEuclideanLin x + V_Fbot.toEuclideanLin w.2
    have hx_E : E.orthogonalProjectionOnto x = w.1.1 := by
      simpa only [subspaceProdEquiv_apply] using
        congrArg Prod.fst ((subspaceProdEquiv E).apply_symm_apply w.1)
    have hx_Eb : Eᗮ.orthogonalProjectionOnto x = w.1.2 := by
      simpa only [subspaceProdEquiv_apply] using
        congrArg Prod.snd ((subspaceProdEquiv E).apply_symm_apply w.1)
    have hVEx : V_Eᵀ.toEuclideanLin x = eE w.1.1 := by
      rw [← basisSubspaceEquiv_orthogonalProjectionOnto hμ1 hμ2 x, hx_E]
    have hVFK : V_Fᵀ * K = T_EF * V_Eᵀ := by
      calc V_Fᵀ * K
          = (V_Fᵀ * V_F) * (T_EF * V_Eᵀ) +
              (V_Fᵀ * V_Fbot) * (L_F * T_EF * V_Eᵀ) := by
            dsimp only [K, L_F]
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = T_EF * V_Eᵀ := by
            rw [orthBasis_fst_orth hν1, orthBasis_fst_snd_zero hν1, Matrix.one_mul,
              Matrix.zero_mul, add_zero]
    have hVFbotK : V_Fbotᵀ * K = L_F * T_EF * V_Eᵀ := by
      calc V_Fbotᵀ * K
          = (V_Fbotᵀ * V_F) * (T_EF * V_Eᵀ) +
              (V_Fbotᵀ * V_Fbot) * (L_F * T_EF * V_Eᵀ) := by
            dsimp only [K, L_F]
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = L_F * T_EF * V_Eᵀ := by
            rw [orthBasis_snd_fst_zero hν1, orthBasis_snd_orth hν1, Matrix.zero_mul,
              Matrix.one_mul, zero_add]
    have hy_F : F.orthogonalProjectionOnto y = T_E w.1.1 := by
      apply eF.injective
      rw [basisSubspaceEquiv_orthogonalProjectionOnto hν1 hν2 y]
      dsimp only [y, T_E]
      rw [eF.apply_symm_apply, map_add, ← toEuclideanLin_mul, hVFK, ← toEuclideanLin_mul,
        orthBasis_fst_snd_zero hν1, map_zero, LinearMap.zero_apply, add_zero, toEuclideanLin_mul,
        hVEx]
    have hy_Fb : Fᗮ.orthogonalProjectionOnto y =
        eFbot.symm (L_F.toEuclideanLin (eF (T_E w.1.1)) + w.2) := by
      apply eFbot.injective
      rw [orthBasisSubspaceEquiv_orthogonalProjectionOnto hν1 hν2 y, eFbot.apply_symm_apply]
      dsimp only [y, T_E]
      rw [eF.apply_symm_apply, map_add, ← toEuclideanLin_mul, hVFbotK, ← toEuclideanLin_mul,
        orthBasis_snd_orth hν1, Matrix.toLpLin_one, LinearMap.id_apply, toEuclideanLin_mul,
        toEuclideanLin_mul, hVEx]
    rw [subspacePairEquiv_apply]
    exact Prod.ext (Prod.ext hx_E hy_F) (Prod.ext hx_Eb hy_Fb)
  have hpair_eq : ((μ.prod η).map φ).map (subspacePairEquiv E F) =
      γ_EF ⊗ₘ (orthCondKernel E μ ∥ₖ orthCondKernel F ν) := by
    have hμ_unfold : ((μ.map E.orthogonalProjectionOnto) ⊗ₘ orthCondKernel E μ).map
        (subspaceProdEquiv E).symm = μ := by
      rw [compProd_orthCondKernel E μ,
        Measure.map_map (subspaceProdEquiv E).symm.continuous.measurable
          (subspaceProdEquiv E).continuous.measurable,
        ContinuousLinearEquiv.symm_comp_self, Measure.map_id]
    have hprod_map : μ.prod η =
        (((μ.map E.orthogonalProjectionOnto) ⊗ₘ orthCondKernel E μ).prod η).map
          (Prod.map (subspaceProdEquiv E).symm id) := by
      rw [← Measure.map_prod_map _ _
          (subspaceProdEquiv E).symm.continuous.measurable measurable_id,
        hμ_unfold, Measure.map_id]
    rw [hprod_map, Measure.map_map hφ_meas
        ((subspaceProdEquiv E).symm.continuous.measurable.prodMap measurable_id),
      Measure.map_map (subspacePairEquiv E F).continuous.measurable
        (hφ_meas.comp ((subspaceProdEquiv E).symm.continuous.measurable.prodMap measurable_id)),
      hψ_comp]
    have h_ae_ν : ∀ᵐ xE ∂(μ.map E.orthogonalProjectionOnto),
        orthCondKernel F ν (T_E xE) =
          η.map (fun z ↦ eFbot.symm (L_F.toEuclideanLin (eF (T_E xE)) + z)) := by
      have h1 : ∀ᵐ xE ∂(μ.map E.orthogonalProjectionOnto),
          (orthCondKernel F ν (T_E xE)).map eFbot =
            ((orthBasisSwapMatrix V_F V_Fbot)ᵀ.toEuclideanLin 0).gaussianCondKernel
              ((orthBasisSwapMatrix V_F V_Fbot)ᵀ * Λ * orthBasisSwapMatrix V_F V_Fbot)
              (eF (T_E xE)) := by
        refine ae_of_ae_map (p := fun yF : F ↦
          (orthCondKernel F ν yF).map eFbot =
            ((orthBasisSwapMatrix V_F V_Fbot)ᵀ.toEuclideanLin 0).gaussianCondKernel
              ((orthBasisSwapMatrix V_F V_Fbot)ᵀ * Λ * orthBasisSwapMatrix V_F V_Fbot) (eF yF))
          hTE_meas.aemeasurable ?_
        rw [hTE_map]
        exact hν_marg.2.2.2.2.2.2.2.2.2
      filter_upwards [h1] with xE hxE
      simp only [map_zero] at hxE
      have hker := hν_marg.2.2.2.2.2.2.2.1 (eF (T_E xE))
      simp only [map_zero, zero_add, sub_zero] at hker
      have hmap_aff : η.map (fun z ↦ L_F.toEuclideanLin (eF (T_E xE)) + z) =
          multivariateGaussian (L_F.toEuclideanLin (eF (T_E xE))) S_bot := by
        have hcomp_aff : (fun z : EuclideanSpace ℝ (Fin r₂) ↦
            L_F.toEuclideanLin (eF (T_E xE)) + z) =
            fun z ↦ (1 : Matrix (Fin r₂) (Fin r₂) ℝ).toEuclideanLin z +
              L_F.toEuclideanLin (eF (T_E xE)) := by
          funext z; simp [add_comm]
        rw [hcomp_aff]
        simpa only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
          TauCeti.Probability.map_affine_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin r₂)) hSchur_F.posSemidef 1
            (L_F.toEuclideanLin (eF (T_E xE)))
      have hpush := congrArg (Measure.map eFbot.symm) (hxE.trans (hker.trans hmap_aff.symm))
      rwa [Measure.map_map eFbot.symm.continuous.measurable eFbot.continuous.measurable,
        LinearIsometryEquiv.symm_comp_self, Measure.map_id,
        Measure.map_map eFbot.symm.continuous.measurable (by fun_prop)] at hpush
    ext s hs
    have hmeas_outer : Measurable (fun w : E × Eᗮ ↦ η (Prod.mk w ⁻¹' (ψ ⁻¹' s))) :=
      (Kernel.const (E × Eᗮ) η).measurable_kernel_prodMk_left (hs.preimage hψ_meas)
    rw [Measure.map_apply hψ_meas hs, Measure.prod_apply (hs.preimage hψ_meas),
      Measure.lintegral_compProd hmeas_outer, Measure.compProd_apply hs,
      show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) h_TE_pair]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_ν] with xE hxE
    let g_xE : EuclideanSpace ℝ (Fin r₂) → Fᗮ :=
      fun z ↦ eFbot.symm (L_F.toEuclideanLin (eF (T_E xE)) + z)
    have hg_meas : Measurable g_xE := by fun_prop
    have hinner : ∀ xEbot : Eᗮ,
        η (Prod.mk (xE, xEbot) ⁻¹' (ψ ⁻¹' s)) =
          (orthCondKernel F ν (T_E xE))
            (Prod.mk xEbot ⁻¹' (Prod.mk (xE, T_E xE) ⁻¹' s)) := by
      intro xEbot
      rw [hxE, Measure.map_apply hg_meas
        (measurable_prodMk_left (measurable_prodMk_left hs))]
      rfl
    simp_rw [hinner]
    rw [← Measure.prod_apply (measurable_prodMk_left hs), Kernel.parallelComp_apply]
  have hπ_eq : π_MI = (multivariateGaussian 0 Γ).map EuclideanSpace.sumEquivProd := by
    have h := congrArg (Measure.map (subspacePairEquiv E F).symm) hpair_eq
    rw [Measure.map_map (subspacePairEquiv E F).symm.continuous.measurable
        (subspacePairEquiv E F).continuous.measurable,
      ContinuousLinearEquiv.symm_comp_self, Measure.map_id, ← mongeKnothePlan_def,
      ← mongeIndependentPlan_def] at h
    exact h.symm.trans hGauss_push.symm
  have hgauss : IsGaussian π_MI := by
    rw [hπ_eq]
    infer_instance
  have hcross : crossCovMatrix π_MI Prod.fst Prod.snd = C := by
    rw [hπ_eq]
    have hm0 : EuclideanSpace.sumEquivProd.symm
        ((0 : EuclideanSpace ℝ (Fin p)), (0 : EuclideanSpace ℝ (Fin q))) = 0 := by
      ext i; rcases i with i | i <;> rfl
    rw [← hm0]
    exact crossCovMatrix_map_sumEquivProd_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin q)) hΓ_psd
  exact ⟨hΓ_psd, hcoupl, hgauss, hproj_mem, hπ_eq, hcross,
    miCrossCov_orthBasis_eq_fromBlocks hμ1 hν1 S Λ T_EF⟩

/-- Existence wrapper for **Proposition 4** (`neurips_2021.tex:356-363`, `appendix.tex:190-271`):
assuming `k' ≤ k`, orthonormal bases `(V_E, V_{E^\bot})` and `(V_F, V_{F^\bot})`, and positive
definite covariances `Σ, Λ`, there exists an explicit Monge transport matrix
`T_{E,F} = salmonaMongeMatrix ...` optimal for **both** the centered inner-GW problem and the
Gaussian-restricted `2`-GW problem on `(E, F)`, such that the Monge–Independent plan
`π_MI ∈ gwSubspaceOptimalPlans` equals `N(0_{p+q}, Γ)` with the factorized cross-covariance
`miCrossCov`. -/
theorem exists_prop4_gaussian_mi_covariance {p q k k' r₁ r₂ : ℕ}
    (hkk : k' ≤ k)
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {V_E : Matrix (Fin p) (Fin k) ℝ} {V_Ebot : Matrix (Fin p) (Fin r₁) ℝ}
    {V_F : Matrix (Fin q) (Fin k') ℝ} {V_Fbot : Matrix (Fin q) (Fin r₂) ℝ}
    (hμ1 : (orthBasisMatrix V_E V_Ebot)ᵀ * orthBasisMatrix V_E V_Ebot = 1)
    (hμ2 : orthBasisMatrix V_E V_Ebot * (orthBasisMatrix V_E V_Ebot)ᵀ = 1)
    (hν1 : (orthBasisMatrix V_F V_Fbot)ᵀ * orthBasisMatrix V_F V_Fbot = 1)
    (hν2 : orthBasisMatrix V_F V_Fbot * (orthBasisMatrix V_F V_Fbot)ᵀ = 1)
    (hS : S.PosDef) (hΛ : Λ.PosDef) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
    let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Λ
    let E := basisSubspace V_E
    let F := basisSubspace V_F
    let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
    let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
    ∃ (T_EF : Matrix (Fin k') (Fin k) ℝ),
      let T_E : E → F := fun xE ↦ eF.symm (T_EF.toEuclideanLin (eE xE))
      let γ_EF := (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
      let π_MI := mongeIndependentPlan E F μ ν γ_EF
      let C := miCrossCov V_E V_Ebot V_F V_Fbot S Λ T_EF
      let Γ := miJointCov V_E V_Ebot V_F V_Fbot S Λ T_EF
      T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F ∧
        IsGWOptimalCoupling 2 (innerKernel k) (innerKernel k') (γ_EF.map (Prod.map eE eF))
          (multivariateGaussian 0 (V_Eᵀ * S * V_E)) (multivariateGaussian 0 (V_Fᵀ * Λ * V_F)) ∧
        π_MI ∈ gwSubspaceOptimalPlans E F (fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ)
          (fun z : F × F ↦ ⟪z.1, z.2⟫_ℝ) μ ν ∧
        gromovWassersteinDistortion 2 (distSqKernel k) (distSqKernel k')
            (γ_EF.map (Prod.map eE eF)) ^ (2 : ℝ) =
          gaussianRestrictedGWSq (multivariateGaussian 0 (V_Eᵀ * S * V_E))
            (multivariateGaussian 0 (V_Fᵀ * Λ * V_F)) ∧
        Γ.PosSemidef ∧
        IsCoupling π_MI μ ν ∧
        IsGaussian π_MI ∧
        π_MI ∈ subspaceProjCouplings E F μ ν γ_EF ∧
        π_MI = (multivariateGaussian 0 Γ).map EuclideanSpace.sumEquivProd ∧
        crossCovMatrix π_MI Prod.fst Prod.snd = C ∧
        (orthBasisMatrix V_E V_Ebot)ᵀ * C * orthBasisMatrix V_F V_Fbot =
          Matrix.fromBlocks ((V_Eᵀ * S * V_E) * T_EFᵀ)
            ((V_Eᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ)
            ((V_Ebotᵀ * S * V_E) * T_EFᵀ)
            ((V_Ebotᵀ * S * V_E) * T_EFᵀ * (V_Fᵀ * Λ * V_F)⁻¹ * (V_Fbotᵀ * Λ * V_F)ᵀ) := by
  have hSE : (V_Eᵀ * S * V_E).PosDef := posDef_subspaceCov hS (orthBasis_fst_orth hμ1)
  have hΛF : (V_Fᵀ * Λ * V_F).PosDef := posDef_subspaceCov hΛ (orthBasis_fst_orth hν1)
  obtain ⟨P_E, α_E, hPE, hαE_anti, hαE_pos, hSE_eq⟩ := exists_antitone_spectral_decomp_of_posDef hSE
  obtain ⟨P_F, β_F, hPF, hβF_anti, hβF_pos, hΛF_eq⟩ := exists_antitone_spectral_decomp_of_posDef hΛF
  let T_EF := salmonaMongeMatrix P_E P_F α_E β_F (fun _ ↦ 1)
  have hTEF_cov : T_EF * (V_Eᵀ * S * V_E) * T_EFᵀ = V_Fᵀ * Λ * V_F := by
    rw [hSE_eq, hΛF_eq]
    exact salmonaMongeMatrix_mul_cov_mul_transpose hkk hPE hαE_pos (fun j ↦ (hβF_pos j).le)
      (fun _ ↦ one_pow 2)
  have hprop := prop4_gaussian_mi_covariance hμ1 hμ2 hν1 hν2 hS hΛ T_EF hTEF_cov
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Λ
  let E := basisSubspace V_E
  let F := basisSubspace V_F
  let eE := basisSubspaceEquiv V_E (orthBasis_fst_orth hμ1)
  let eF := basisSubspaceEquiv V_F (orthBasis_fst_orth hν1)
  let T_E : E → F := fun xE ↦ eF.symm (T_EF.toEuclideanLin (eE xE))
  let γ_EF := (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE))
  have hμ_marg := gaussian_subspace_marginals_and_cond (0 : EuclideanSpace ℝ (Fin p)) hμ1 hμ2 hS
  have hν_marg := gaussian_subspace_marginals_and_cond (0 : EuclideanSpace ℝ (Fin q)) hν1 hν2 hΛ
  have hTE_cont : Continuous T_E :=
    eF.symm.continuous.comp (T_EF.toEuclideanLin.continuous_of_finiteDimensional.comp eE.continuous)
  have h_TE_pair : Measurable (fun xE : E ↦ (xE, T_E xE)) :=
    measurable_id.prodMk hTE_cont.measurable
  have hγ_coord_eq : γ_EF.map (Prod.map eE eF) =
      (multivariateGaussian 0 (V_Eᵀ * S * V_E)).map
        (fun x ↦ (x, salmonaMongeMap 0 0 P_E P_F α_E β_F (fun _ ↦ 1) x)) := by
    have hmonge_pair : Measurable
        (fun x ↦ (x, salmonaMongeMap 0 0 P_E P_F α_E β_F (fun _ ↦ 1) x)) :=
      measurable_id.prodMk (measurable_salmonaMongeMap 0 0 P_E P_F α_E β_F (fun _ ↦ 1))
    rw [show γ_EF = (μ.map E.orthogonalProjectionOnto).map (fun xE ↦ (xE, T_E xE)) from rfl,
      Measure.map_map (eE.continuous.prodMap eF.continuous).measurable h_TE_pair,
      show multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (V_Eᵀ * S * V_E) =
        (μ.map E.orthogonalProjectionOnto).map eE by
          simpa only [map_zero] using hμ_marg.2.2.2.2.2.2.2.2.1.symm,
      Measure.map_map hmonge_pair eE.continuous.measurable]
    refine congrArg (fun f ↦ (μ.map E.orthogonalProjectionOnto).map f) ?_
    funext xE
    simp only [Function.comp_apply, Prod.map_apply, T_E, eF.apply_symm_apply,
      salmonaMongeMap_apply, zero_add, sub_zero, T_EF]
  have hinner_opt := gaussianInnerGW_optimal_mongeMap hkk hSE_eq hΛF_eq hPE hPF hαE_anti hβF_anti
    hαE_pos (fun j ↦ (hβF_pos j).le) (fun _ ↦ one_pow 2)
  have hγ_inner_opt : IsGWOptimalCoupling 2 (innerKernel k) (innerKernel k')
      (γ_EF.map (Prod.map eE eF))
      (multivariateGaussian 0 (V_Eᵀ * S * V_E)) (multivariateGaussian 0 (V_Fᵀ * Λ * V_F)) := by
    rw [hγ_coord_eq, isGWOptimalCoupling_iff]
    exact ⟨hinner_opt.1, hinner_opt.2.2.1⟩
  have hsub_opt : mongeIndependentPlan E F μ ν γ_EF ∈
      gwSubspaceOptimalPlans E F (fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ)
        (fun z : F × F ↦ ⟪z.1, z.2⟫_ℝ) μ ν := by
    rw [mem_gwSubspaceOptimalPlans_iff_exists]
    refine ⟨γ_EF, ?_, hprop.2.2.2.1⟩
    rw [isGWOptimalCoupling_map_equiv eE.toHomeomorph.toMeasurableEquiv
        eF.toHomeomorph.toMeasurableEquiv
        (ωY₁ := innerKernel k) (ωY₂ := innerKernel k')
        (fun x x' ↦ by simp only [Homeomorph.toMeasurableEquiv_coe,
          LinearIsometryEquiv.coe_toHomeomorph, innerKernel_apply, eE.inner_map_map])
        (fun y y' ↦ by simp only [Homeomorph.toMeasurableEquiv_coe,
          LinearIsometryEquiv.coe_toHomeomorph, innerKernel_apply, eF.inner_map_map])]
    have he1 : (μ.map E.orthogonalProjectionOnto).map eE =
        multivariateGaussian 0 (V_Eᵀ * S * V_E) := by
      simpa only [map_zero] using hμ_marg.2.2.2.2.2.2.2.2.1
    have he2 : (ν.map F.orthogonalProjectionOnto).map eF =
        multivariateGaussian 0 (V_Fᵀ * Λ * V_F) := by
      simpa only [map_zero] using hν_marg.2.2.2.2.2.2.2.2.1
    simpa only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      he1, he2] using hγ_inner_opt
  have hggw_opt := (gaussianRestrictedGW_optimal_mongeMap hkk (0 : EuclideanSpace ℝ (Fin k))
    (0 : EuclideanSpace ℝ (Fin k')) hSE_eq hΛF_eq hPE hPF hαE_anti hβF_anti hαE_pos
    (fun j ↦ (hβF_pos j).le) (fun _ ↦ one_pow 2)).2.2.1
  rw [← hγ_coord_eq] at hggw_opt
  exact ⟨T_EF, hTEF_cov, hγ_inner_opt, hsub_opt, hggw_opt, hprop⟩

end MongeIndependentGaussians

end Papers.arxiv_2110_10932

end
