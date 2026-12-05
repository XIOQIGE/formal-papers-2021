module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import Papers.arxiv_2103_11122.ScattererLinearization
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Scatterer Linearized WLS Statistical Guarantees (CRLB Attainment and BLUE Optimality)

Formalization of Remark 1 finite-sample statistical guarantees for the first-order linearized
scatterer WLS estimator from `paper.tex` (`arXiv:2103.11122v1`):

* `scattererLinearizedWls`, `scattererLinearizedWls_eq_glsEstimator`: linearized estimator
  `x̃^s + ((G₀ T)ᵀ W (G₀ T))⁻¹ (G₀ T)ᵀ W (B₀ Δm)` and its exact bridge to
  `ProbabilityTheory.glsEstimator`.
* `integral_scattererLinearizedWls`, `integral_scattererLinearizedWls_gaussian`: unbiasedness under
  zero-mean integrable measurement noise and multivariate Gaussian distributions.
* `cov_scattererLinearizedWls_eq_crlb`, `cov_scattererLinearizedWls_gaussian_eq_crlb`: exact
  attainment of `crlbMatrix D₀ Q`.
* `scattererLinearizedWls_blue_optimal`: Aitken Gauss-Markov BLUE optimality over all linear
  unbiased estimators `C * D₀ = 1`.

## Source correspondence (`paper.tex`, `arXiv:2103.11122v1`)

* Section IV-B (`paper.tex:689, 696`) and Section IV-C (`paper.tex:755-764`, Remark 1).
* Appendix B (`\label{D}`, `paper.tex:1476-1579`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

private lemma isUnit_transpose_crlb {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det A).mp hA

/-- First-order linearized scatterer WLS estimator
`x̃^s + ((G₀ T)ᵀ W (G₀ T))⁻¹ (G₀ T)ᵀ W (B₀ Δm)` (`paper.tex:689, 756`). -/
noncomputable def scattererLinearizedWls
    (u uDot s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ)
    (bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ)
    (W : Matrix (Fin 4) (Fin 4) ℝ) (Δm : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
  let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
  let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
  stateVec4 s sDotMag + wlsEstimate W (G₀ * collinearTransform n_v) (B₀ *ᵥ Δm)

lemma scattererLinearizedWls_def
    (u uDot s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ)
    (bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ)
    (W : Matrix (Fin 4) (Fin 4) ℝ) (Δm : Fin 4 → ℝ) :
    scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ W Δm =
      let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
      let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
      stateVec4 s sDotMag + wlsEstimate W (G₀ * collinearTransform n_v) (B₀ *ᵥ Δm) := by rfl

@[simp] lemma scattererLinearizedWls_apply
    (u uDot s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ)
    (bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ)
    (W : Matrix (Fin 4) (Fin 4) ℝ) (Δm : Fin 4 → ℝ) (j : Fin 4) :
    scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ W Δm j =
      let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
      let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
      stateVec4 s sDotMag j + wlsEstimate W (G₀ * collinearTransform n_v) (B₀ *ᵥ Δm) j := by rfl

private lemma glsEstimator_linear_add {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {Ω : Matrix m m ℝ} (hΩ : Ω.PosDef) {X : Matrix m p ℝ} (hX : Function.Injective X.mulVec)
    (β : p → ℝ) (ε : m → ℝ) :
    ProbabilityTheory.glsEstimator Ω X (X *ᵥ β + ε) =
      β + ProbabilityTheory.glsEstimator Ω X ε := by
  have hdisp : ProbabilityTheory.glsDispersionMatrix Ω X *
      (Xᵀ * Ω⁻¹ * X) = 1 :=
    ProbabilityTheory.glsDispersionMatrix_mul_glsGramMatrix hΩ hX
  calc ProbabilityTheory.glsEstimator Ω X (X *ᵥ β + ε)
      = ProbabilityTheory.glsDispersionMatrix Ω X *ᵥ (Xᵀ *ᵥ (Ω⁻¹ *ᵥ (X *ᵥ β))) +
          ProbabilityTheory.glsEstimator Ω X ε := by
            simp [ProbabilityTheory.glsEstimator_def, Matrix.mulVec_add]
    _ = (ProbabilityTheory.glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X)) *ᵥ β +
          ProbabilityTheory.glsEstimator Ω X ε := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = β + ProbabilityTheory.glsEstimator Ω X ε := by
            rw [hdisp, Matrix.one_mulVec]

/-- With optimal weighting `W = (B₀ Q B₀ᵀ)⁻¹`, `scattererLinearizedWls` coincides with
`ProbabilityTheory.glsEstimator (scattererErrorCov B₀ Q) (G₀ * T) ((G₀ * T) *ᵥ x₀ + B₀ *ᵥ Δm)`. -/
theorem scattererLinearizedWls_eq_glsEstimator
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s) (hcos : Real.cos θ ≠ 0)
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    (Δm : Fin 4 → ℝ) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let T := collinearTransform n_v
    scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ (scattererErrorCov B₀ Q)⁻¹ Δm =
      ProbabilityTheory.glsEstimator (scattererErrorCov B₀ Q) (G₀ * T)
        ((G₀ * T) *ᵥ stateVec4 s sDotMag + B₀ *ᵥ Δm) := by
  intro m₀ G₀ B₀ T
  have hB : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  have hCov : (scattererErrorCov B₀ Q).PosDef := posDef_scattererErrorCov hQ hB
  let _ : Invertible (scattererErrorCov B₀ Q) := hCov.isUnit.invertible
  have hW_unit : IsUnit (scattererErrorCov B₀ Q)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr hCov.isUnit
  rw [scattererLinearizedWls_def]
  dsimp only
  rw [wlsEstimate_eq_glsEstimator hW_unit, Matrix.inv_inv_of_invertible,
    glsEstimator_linear_add hCov hGT]

/-- First-order unbiasedness (`paper.tex:756`): under zero-mean integrable measurement noise `Δm`,
the expectation of `scattererLinearizedWls` equals the true state `stateVec4 s sDotMag`. -/
theorem integral_scattererLinearizedWls
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s) (hcos : Real.cos θ ≠ 0)
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    (Δm : Ω' → Fin 4 → ℝ)
    (hΔm_int : ∀ i, Integrable (fun ω => Δm ω i) μ)
    (hΔm_mean : ∀ i, ∫ ω, Δm ω i ∂μ = 0) :
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    ∀ j : Fin 4,
      ∫ ω, scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
        (scattererErrorCov B₀ Q)⁻¹ (Δm ω) j ∂μ = stateVec4 s sDotMag j := by
  intro B₀ j
  let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
  let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
  let T := collinearTransform n_v
  let x₀ := stateVec4 s sDotMag
  let Ω := scattererErrorCov B₀ Q
  let ε : Ω' → Fin 4 → ℝ := fun ω => B₀ *ᵥ Δm ω
  let Y : Ω' → Fin 4 → ℝ := fun ω => (G₀ * T) *ᵥ x₀ + ε ω
  have hB : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  have hCov : Ω.PosDef := posDef_scattererErrorCov hQ hB
  have hε_int : ∀ i, Integrable (fun ω => ε ω i) μ := fun i => by
    simp only [ε, Matrix.mulVec, dotProduct]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ => (hΔm_int k).const_mul (B₀ i k)
  have hε_mean : ∀ i, ∫ ω, ε ω i ∂μ = 0 := fun i => by
    have hsum : (fun ω => ε ω i) = fun ω => ∑ k : Fin 4, B₀ i k * Δm ω k := by
      funext ω; simp [ε, Matrix.mulVec, dotProduct]
    rw [hsum, MeasureTheory.integral_finsetSum _ fun k _ => (hΔm_int k).const_mul (B₀ i k)]
    simp [integral_const_mul, hΔm_mean]
  have hlin_eq : (fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
      (scattererErrorCov B₀ Q)⁻¹ (Δm ω) j) =
      fun ω => ProbabilityTheory.glsEstimator Ω (G₀ * T) (Y ω) j := funext fun ω =>
    congrFun (scattererLinearizedWls_eq_glsEstimator hQ hsb hus hcos hGT (Δm ω)) j
  rw [hlin_eq]
  exact ProbabilityTheory.integral_glsEstimator Ω (G₀ * T) x₀ Y ε
    (fun _ _ => rfl) hε_int hε_mean hCov hGT j

/-- Gaussian instantiation of `integral_scattererLinearizedWls` on `multivariateGaussian 0 Q`. -/
theorem integral_scattererLinearizedWls_gaussian
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s) (hcos : Real.cos θ ≠ 0)
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec) :
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) Q
    ∀ j : Fin 4,
      ∫ ω, scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
        (scattererErrorCov B₀ Q)⁻¹ ω.ofLp j ∂μ = stateVec4 s sDotMag j := by
  intro B₀ μ j
  have hmem : ∀ i : Fin 4, MemLp (fun ω : EuclideanSpace ℝ (Fin 4) => ω i) 2 μ := fun i => by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
        (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hint : ∀ i : Fin 4, Integrable (fun ω : EuclideanSpace ℝ (Fin 4) => ω i) μ := fun i =>
    (hmem i).integrable one_le_two
  have hmean : ∀ i : Fin 4, ∫ ω : EuclideanSpace ℝ (Fin 4), ω i ∂μ = 0 := fun i => by
    rw [TauCeti.Probability.integral_eval_multivariateGaussian]; rfl
  exact integral_scattererLinearizedWls hQ hsb hus hcos hGT
    (fun ω : EuclideanSpace ℝ (Fin 4) => ω.ofLp) hint hmean j

/-- Remark 1 covariance attainment (`paper.tex:762`): under zero-mean `L²` noise with covariance
`Q`, the linearized scatterer WLS estimator achieves the exact CRLB covariance matrix. -/
theorem cov_scattererLinearizedWls_eq_crlb
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0)
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    (Δm : Ω' → Fin 4 → ℝ)
    (hΔm_mem : ∀ i, MemLp (fun ω => Δm ω i) 2 μ)
    (hΔm_cov : ∀ i i', cov[fun ω => Δm ω i, fun ω => Δm ω i'; μ] = Q i i') :
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    ∀ j k : Fin 4,
      cov[fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
          (scattererErrorCov B₀ Q)⁻¹ (Δm ω) j,
        fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
          (scattererErrorCov B₀ Q)⁻¹ (Δm ω) k; μ] = crlbMatrix D₀ Q j k := by
  intro B₀ D₀ j k
  let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
  let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
  let T := collinearTransform n_v
  let x₀ := stateVec4 s sDotMag
  let Ω := scattererErrorCov B₀ Q
  let ε : Ω' → Fin 4 → ℝ := fun ω => B₀ *ᵥ Δm ω
  let Y : Ω' → Fin 4 → ℝ := fun ω => (G₀ * T) *ᵥ x₀ + ε ω
  have hB : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  have hCov : Ω.PosDef := posDef_scattererErrorCov hQ hB
  have hε_mem : ∀ i, MemLp (fun ω => ε ω i) 2 μ := fun i => by
    simp only [ε, Matrix.mulVec, dotProduct]
    exact MeasureTheory.memLp_finsetSum Finset.univ fun r _ => (hΔm_mem r).const_mul (B₀ i r)
  have hε_cov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = Ω i i' := fun i i' => by
    have hsum : ∀ r : Fin 4, (fun ω => ε ω r) = fun ω => ∑ l : Fin 4, B₀ r l * Δm ω l :=
      fun r => funext fun ω => by simp [ε, Matrix.mulVec, dotProduct]
    rw [hsum i, hsum i', covariance_fun_sum_fun_sum
      (fun l => (hΔm_mem l).const_mul (B₀ i l))
      (fun l' => (hΔm_mem l').const_mul (B₀ i' l'))]
    have hterm : ∀ l l' : Fin 4,
        cov[fun ω => B₀ i l * Δm ω l, fun ω => B₀ i' l' * Δm ω l'; μ] =
          B₀ i l * Q l l' * B₀ i' l' := fun l l' => by
      rw [covariance_const_mul_left, covariance_const_mul_right, hΔm_cov l l']; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp [Ω, scattererErrorCov_def, Matrix.mul_apply, Finset.sum_mul]
  have hlin_eq : ∀ r : Fin 4,
      (fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ Ω⁻¹ (Δm ω) r) =
        fun ω => ProbabilityTheory.glsEstimator Ω (G₀ * T) (Y ω) r := fun r =>
    funext fun ω => congrFun (scattererLinearizedWls_eq_glsEstimator hQ hsb hus hcos hGT (Δm ω)) r
  rw [hlin_eq j, hlin_eq k, ProbabilityTheory.cov_glsEstimator Ω (G₀ * T) x₀ Y ε
    (fun _ _ => rfl) hε_mem hε_cov hCov hGT j k,
    ← (crlbMatrix_scatterer_eq (b₁ := b₁) (n_v := n_v) (sDotMag := sDotMag)
      hsb hus hdir hcos Q).1]

/-- Gaussian instantiation of `cov_scattererLinearizedWls_eq_crlb` on `multivariateGaussian 0 Q`. -/
theorem cov_scattererLinearizedWls_gaussian_eq_crlb
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0)
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec) :
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) Q
    ∀ j k : Fin 4,
      cov[fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
          (scattererErrorCov B₀ Q)⁻¹ ω.ofLp j,
        fun ω => scattererLinearizedWls u uDot s sDotMag bₙ b₁ n_v φ θ
          (scattererErrorCov B₀ Q)⁻¹ ω.ofLp k; μ] = crlbMatrix D₀ Q j k := by
  intro B₀ D₀ μ j k
  have hmem : ∀ i : Fin 4, MemLp (fun ω : EuclideanSpace ℝ (Fin 4) => ω i) 2 μ := fun i => by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
        (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hcov : ∀ i i' : Fin 4,
      cov[fun ω : EuclideanSpace ℝ (Fin 4) => ω i,
        fun ω : EuclideanSpace ℝ (Fin 4) => ω i'; μ] = Q i i' := fun i i' => by
    rw [← TauCeti.covMatrix_apply μ i i',
      TauCeti.Probability.covMatrix_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 4)) hQ.posSemidef]
  exact cov_scattererLinearizedWls_eq_crlb hQ hsb hus hdir hcos hGT
    (fun ω : EuclideanSpace ℝ (Fin 4) => ω.ofLp) hmem hcov j k

/-- Aitken BLUE optimality (`paper.tex:762`): for every linear unbiased estimator matrix
`C : Matrix (Fin 4) (Fin 4) ℝ` satisfying `C * D₀ = 1`, `C Q Cᵀ - crlbMatrix D₀ Q` is positive
semidefinite. -/
theorem scattererLinearizedWls_blue_optimal
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0)
    {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : C * scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ = 1) :
    (C * Q * Cᵀ -
      crlbMatrix (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ) Q).PosSemidef := by
  let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
  let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
  let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
  let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
  let T := collinearTransform n_v
  have hB : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  let _ : Invertible B₀ := hB.invertible
  let _ : Invertible B₀ᵀ := (isUnit_transpose_crlb hB).invertible
  have hCov : (scattererErrorCov B₀ Q).PosDef := posDef_scattererErrorCov hQ hB
  have hD_inj : Function.Injective D₀.mulVec := fun v₁ v₂ hv => by
    have hC' : C * D₀ = 1 := hC
    have h := congrArg (C *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC', Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    exact h
  have hGT_inj : Function.Injective (G₀ * T).mulVec :=
    (scattererMeasJacobian_injective_iff (b₁ := b₁) hsb hus hdir hcos).mp hD_inj
  have hBD : B₀ * D₀ = G₀ * T := scattererErrorJacobian_mul_measJacobian hsb hus hdir hcos
  have hC' : (C * B₀⁻¹) * (G₀ * T) = 1 := by
    rw [← hBD]
    calc (C * B₀⁻¹) * (B₀ * D₀)
        = C * (B₀⁻¹ * B₀) * D₀ := by simp only [Matrix.mul_assoc]
      _ = C * D₀ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = 1 := hC
  have hblue := ProbabilityTheory.aitken_blue_cov_sub_posSemidef hCov hGT_inj hC'
  have hcov_eq : (C * B₀⁻¹) * scattererErrorCov B₀ Q * (C * B₀⁻¹)ᵀ = C * Q * Cᵀ := by
    rw [scattererErrorCov_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc (C * B₀⁻¹) * (B₀ * Q * B₀ᵀ) * ((B₀ᵀ)⁻¹ * Cᵀ)
        = C * (B₀⁻¹ * B₀) * Q * (B₀ᵀ * (B₀ᵀ)⁻¹) * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * Q * Cᵀ := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
              Matrix.mul_one, Matrix.mul_one]
  rwa [hcov_eq,
    ← (crlbMatrix_scatterer_eq (b₁ := b₁) (n_v := n_v) (sDotMag := sDotMag)
      hsb hus hdir hcos Q).1] at hblue

end Papers.arxiv_2103_11122
