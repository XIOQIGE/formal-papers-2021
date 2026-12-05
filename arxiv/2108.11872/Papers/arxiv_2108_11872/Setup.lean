module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Random-Effects Linear Regression Setup, Spectral Shrinkers, and Excess Risk

Formalization of the random-effects linear regression setup, spectral shrinker estimators (ridge
regression and fixed-stepsize gradient descent), empirical spectral measure, bias-variance and
excess-risk decompositions, estimator grids, relative sub-optimality, and scaled grid distances.

## Main declarations

- `Papers.arxiv_2108_11872.LinearRegressionModel`: random-effects linear regression model
  $Y = X \beta_{\star} + \sigma \varepsilon$ with isotropic prior $\beta_{\star}$, independent
  isotropic noise $\varepsilon$, and noisy response `LinearRegressionModel.Y`.
- `Papers.arxiv_2108_11872.gaussianLinearModel`: concrete Gaussian inhabitant of
  `LinearRegressionModel` for arbitrary positive dimensions `n, d`, design matrix `X`, noise level
  `σ > 0`, and signal strength `ψ > 0`.
- `Papers.arxiv_2108_11872.LinearRegressionModel.sampleCov`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.eigenvalues`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.posEigenvalues`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.spectralMeasure`: empirical covariance matrix
  $n^{-1} X^{\mathsf{T}} X$, sorted eigenvalues, positive eigenvalues, and empirical spectral
  measure $\widehat{H}$.
- `Papers.arxiv_2108_11872.LinearRegressionModel.spectralShrinker`,
  `Papers.arxiv_2108_11872.ridgeShrinker`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.ridgeEstimator`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.gdIterate`,
  `Papers.arxiv_2108_11872.gdShrinker`: spectral shrinkers, ridge regression, and gradient descent
  iterates.
- `Papers.arxiv_2108_11872.LinearRegressionModel.expectedLoss`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.optLam`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.excessRisk`: expected squared estimation loss,
  optimal ridge regularization $\lambda_{\star}$, exact excess risk formula, and linear-Bayes
  optimality of $\lambda_{\star}$-ridge regression.
- `Papers.arxiv_2108_11872.LinearRegressionModel.classExcessRisk`,
  `Papers.arxiv_2108_11872.uniformRidgeGrid`, `Papers.arxiv_2108_11872.coarseRidgeGrid`,
  `Papers.arxiv_2108_11872.logRidgeGrid`, `Papers.arxiv_2108_11872.gdGrid`,
  `Papers.arxiv_2108_11872.LinearRegressionModel.relSuboptimality`,
  `Papers.arxiv_2108_11872.scaledDist`: finite estimator grids, relative sub-optimality, and
  scaled grid distance formulas.

## Source correspondence

- Random-effects linear model, spectral shrinkers, ridge regression, gradient descent, optimal
  ridge risk, excess risk decomposition, and relative sub-optimality: Section 1.2 and Appendix B.1.
- Uniform ridge grid, gradient descent grid, and scaled grid distance: Section 2.
- Logarithmic ridge grid and log-scaled distance: Appendix A.2 and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_11872

/-! ### Random-Effects Linear Regression Model and Gaussian Witness -/

/-- Random-effects linear regression model $Y = X \beta_{\star} + \sigma \varepsilon$ with
$n \ge 1$ observations, $d \ge 1$ features, zero-mean isotropic prior $\beta_{\star}$ with
covariance $(\psi / d) I_d$, and independent zero-mean isotropic noise $\varepsilon$ with
covariance $I_n$. -/
structure LinearRegressionModel (n d : ℕ) [NeZero n] [NeZero d]
    (Ω : Type*) [MeasurableSpace Ω] where
  /-- Underlying probability measure. -/
  P : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure P]
  /-- Fixed $n \times d$ design matrix $X$. -/
  X : Matrix (Fin n) (Fin d) ℝ
  /-- Random ground-truth regression vector $\beta_{\star}$. -/
  βStar : Ω → EuclideanSpace ℝ (Fin d)
  /-- Random observation noise vector $\varepsilon$. -/
  noise : Ω → EuclideanSpace ℝ (Fin n)
  /-- Noise standard deviation scale $\sigma > 0$. -/
  σ : ℝ
  /-- Signal strength parameter $\psi > 0$. -/
  ψ : ℝ
  hσ : 0 < σ
  hψ : 0 < ψ
  memLp_βStar : MemLp βStar 2 P
  memLp_noise : MemLp noise 2 P
  mean_βStar : ∫ ω, βStar ω ∂P = 0
  mean_noise : ∫ ω, noise ω ∂P = 0
  cov_βStar : TauCeti.covMatrix (P.map βStar) = (ψ / d) • 1
  cov_noise : TauCeti.covMatrix (P.map noise) = 1
  indep : IndepFun βStar noise P

scoped instance {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) : IsProbabilityMeasure M.P :=
  M.isProbabilityMeasure

section ModelBasics

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

/-- Noisy linear response $Y(\omega) = X \beta_{\star}(\omega) + \sigma \varepsilon(\omega)$. -/
def LinearRegressionModel.Y (M : LinearRegressionModel n d Ω) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  M.X.toEuclideanLin (M.βStar ω) + M.σ • M.noise ω

theorem LinearRegressionModel.Y_def (M : LinearRegressionModel n d Ω) :
    M.Y = fun ω => M.X.toEuclideanLin (M.βStar ω) + M.σ • M.noise ω :=
  rfl

@[simp, grind =]
theorem LinearRegressionModel.Y_apply (M : LinearRegressionModel n d Ω) (ω : Ω) :
    M.Y ω = M.X.toEuclideanLin (M.βStar ω) + M.σ • M.noise ω :=
  rfl

/-- The noisy response `M.Y` is square-integrable under `M.P`. -/
theorem LinearRegressionModel.memLp_Y (M : LinearRegressionModel n d Ω) :
    MemLp M.Y 2 M.P := by
  have h1 : MemLp (fun ω => M.X.toEuclideanLin.toContinuousLinearMap (M.βStar ω)) 2 M.P :=
    M.memLp_βStar.continuousLinearMap_comp M.X.toEuclideanLin.toContinuousLinearMap
  have h2 : MemLp (fun ω => M.σ • M.noise ω) 2 M.P := M.memLp_noise.const_smul M.σ
  change MemLp (fun ω => M.X.toEuclideanLin (M.βStar ω) + M.σ • M.noise ω) 2 M.P
  exact h1.add h2

/-- The noisy response `M.Y` is almost everywhere strongly measurable under `M.P`. -/
theorem LinearRegressionModel.aestronglyMeasurable_Y (M : LinearRegressionModel n d Ω) :
    AEStronglyMeasurable M.Y M.P :=
  M.memLp_Y.aestronglyMeasurable

/-- The noisy response `M.Y` is almost everywhere measurable under `M.P`. -/
theorem LinearRegressionModel.aemeasurable_Y (M : LinearRegressionModel n d Ω) :
    AEMeasurable M.Y M.P :=
  M.memLp_Y.aestronglyMeasurable.aemeasurable

/-- The noisy response `M.Y` has zero Bochner expectation under `M.P`. -/
theorem LinearRegressionModel.mean_Y (M : LinearRegressionModel n d Ω) :
    ∫ ω, M.Y ω ∂M.P = 0 := by
  have h1 : Integrable (fun ω => M.X.toEuclideanLin.toContinuousLinearMap (M.βStar ω)) M.P :=
    (M.memLp_βStar.continuousLinearMap_comp
      M.X.toEuclideanLin.toContinuousLinearMap).integrable one_le_two
  have h2 : Integrable (fun ω => M.σ • M.noise ω) M.P :=
    (M.memLp_noise.const_smul M.σ).integrable one_le_two
  change ∫ ω, M.X.toEuclideanLin.toContinuousLinearMap (M.βStar ω) + M.σ • M.noise ω ∂M.P = 0
  rw [integral_add h1 h2]
  have hi1 : ∫ ω, M.X.toEuclideanLin.toContinuousLinearMap (M.βStar ω) ∂M.P = 0 := by
    rw [M.X.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (M.memLp_βStar.integrable one_le_two), M.mean_βStar, map_zero]
  have hi2 : ∫ ω, M.σ • M.noise ω ∂M.P = 0 := by
    rw [integral_smul, M.mean_noise, smul_zero]
  rw [hi1, hi2, add_zero]

end ModelBasics

section GaussianWitness

/-- Concrete Gaussian inhabitant of `LinearRegressionModel` for arbitrary positive dimensions
`n, d`, design matrix `X`, noise scale `σ > 0`, and signal strength `ψ > 0`, constructed from
independent centered product Gaussian laws on `(Fin d → ℝ) × (Fin n → ℝ)`. -/
noncomputable def gaussianLinearModel (n d : ℕ) [NeZero n] [NeZero d]
    (X : Matrix (Fin n) (Fin d) ℝ) (σ ψ : ℝ) (hσ : 0 < σ) (hψ : 0 < ψ) :
    LinearRegressionModel n d ((Fin d → ℝ) × (Fin n → ℝ)) :=
  let vβ : NNReal := Real.toNNReal (ψ / d)
  let μ₁ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 vβ
  let μ₂ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have htoLp_sum : ∀ (m : ℕ) (x : Fin m → ℝ),
      WithLp.toLp 2 x = ∑ i : Fin m, x i • EuclideanSpace.single i (1 : ℝ) := by
    intro m x
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hcoord_mem : ∀ (m : ℕ) (v : NNReal) (i : Fin m),
      MemLp (fun x : Fin m → ℝ => x i • EuclideanSpace.single i (1 : ℝ)) 2
        (Measure.pi fun _ : Fin m => gaussianReal 0 v) := by
    intro m v i
    have hi : MemLp (fun x : Fin m → ℝ => x i) 2
        (Measure.pi fun _ : Fin m => gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
    exact hi.continuousLinearMap_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)))
  have hmem : ∀ (m : ℕ) (v : NNReal),
      MemLp (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) 2
        (Measure.pi fun _ : Fin m => gaussianReal 0 v) := by
    intro m v
    have hsum : (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) =
        ∑ i : Fin m, fun x : Fin m → ℝ => x i • EuclideanSpace.single i (1 : ℝ) := by
      ext x j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact memLp_finsetSum' Finset.univ fun i _ => hcoord_mem m v i
  have hmean : ∀ (m : ℕ) (v : NNReal),
      ∫ x : Fin m → ℝ, WithLp.toLp 2 x
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 v) = 0 := by
    intro m v
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 v
    simp_rw [htoLp_sum m]
    rw [integral_finsetSum Finset.univ fun i _ => (hcoord_mem m v i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_smul_const]
    have hi : ∫ x : Fin m → ℝ, x i ∂μ = 0 := by
      have hmp := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) i).hasLaw
      exact (hmp.integral_comp measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
    rw [hi, zero_smul]
  have hcov : ∀ (m : ℕ) (v : NNReal),
      TauCeti.covMatrix
        ((Measure.pi fun _ : Fin m => gaussianReal 0 v).map (WithLp.toLp 2)) =
        (v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro m v
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 v
    ext i j
    rw [TauCeti.covMatrix_apply]
    have hmeas : AEMeasurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) μ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).aemeasurable
    have hci : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) => z i)
        (μ.map (WithLp.toLp 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    have hcj : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin m) => z j)
        (μ.map (WithLp.toLp 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    rw [covariance_map hci hcj hmeas]
    change cov[fun x : Fin m → ℝ => x i, fun x : Fin m → ℝ => x j; μ] =
      ((v : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (μ := μ) (continuous_apply i).aemeasurable]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hvar := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) i).variance_fun_comp
        measurable_id.aemeasurable
      exact hvar.trans variance_id_gaussianReal
    · have hindep : IndepFun (fun x : Fin m → ℝ => x i) (fun x : Fin m → ℝ => x j) μ :=
        (iIndepFun_pi (fun _ : Fin m => measurable_id.aemeasurable)).indepFun hij
      have hmi : MemLp (fun x : Fin m → ℝ => x i) 2 μ :=
        (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)
      have hmj : MemLp (fun x : Fin m → ℝ => x j) 2 μ :=
        (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ j)
      rw [hindep.covariance_eq_zero hmi hmj]
      simp [hij]
  { P := μ₁.prod μ₂
    isProbabilityMeasure := inferInstance
    X := X
    βStar := fun ω => WithLp.toLp 2 ω.1
    noise := fun ω => WithLp.toLp 2 ω.2
    σ := σ
    ψ := ψ
    hσ := hσ
    hψ := hψ
    memLp_βStar := (hmem d vβ).comp_measurePreserving measurePreserving_fst
    memLp_noise := (hmem n 1).comp_measurePreserving measurePreserving_snd
    mean_βStar := by
      have hmp := (measurePreserving_fst (μ := μ₁) (ν := μ₂)).hasLaw
      exact (hmp.integral_comp
        (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).aestronglyMeasurable).trans (hmean d vβ)
    mean_noise := by
      have hmp := (measurePreserving_snd (μ := μ₁) (ν := μ₂)).hasLaw
      exact (hmp.integral_comp
        (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).aestronglyMeasurable).trans (hmean n 1)
    cov_βStar := by
      have hmap :
          (μ₁.prod μ₂).map (fun ω : (Fin d → ℝ) × (Fin n → ℝ) => WithLp.toLp 2 ω.1) =
            μ₁.map (WithLp.toLp 2) := by
        change (μ₁.prod μ₂).map ((WithLp.toLp 2) ∘ Prod.fst) = μ₁.map (WithLp.toLp 2)
        rw [← Measure.map_map (PiLp.continuous_toLp 2 _).measurable measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
      rw [hmap, hcov d vβ]
      have hvβ : (vβ : ℝ) = ψ / d := Real.coe_toNNReal (ψ / d) (by positivity)
      rw [hvβ]
    cov_noise := by
      have hmap :
          (μ₁.prod μ₂).map (fun ω : (Fin d → ℝ) × (Fin n → ℝ) => WithLp.toLp 2 ω.2) =
            μ₂.map (WithLp.toLp 2) := by
        change (μ₁.prod μ₂).map ((WithLp.toLp 2) ∘ Prod.snd) = μ₂.map (WithLp.toLp 2)
        rw [← Measure.map_map (PiLp.continuous_toLp 2 _).measurable measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [hmap, hcov n 1]
      simp only [NNReal.coe_one, one_smul]
    indep :=
      indepFun_prod₀ (PiLp.continuous_toLp 2 _).aemeasurable
        (PiLp.continuous_toLp 2 _).aemeasurable }

end GaussianWitness

/-! ### Empirical Covariance Matrix, Spectrum, and Spectral Measure -/

section SpectrumAndMeasure

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

/-- Un-centered empirical covariance matrix
$n^{-1} X^{\mathsf{T}} X \in \mathbb{R}^{d \times d}$. -/
def LinearRegressionModel.sampleCov (M : LinearRegressionModel n d Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • (M.Xᵀ * M.X)

theorem LinearRegressionModel.sampleCov_def (M : LinearRegressionModel n d Ω) :
    M.sampleCov = ((n : ℝ)⁻¹) • (M.Xᵀ * M.X) :=
  rfl

@[simp, grind =]
theorem LinearRegressionModel.sampleCov_apply (M : LinearRegressionModel n d Ω) (i j : Fin d) :
    M.sampleCov i j = (n : ℝ)⁻¹ * (M.Xᵀ * M.X) i j :=
  rfl

/-- The empirical covariance matrix `M.sampleCov` is positive semidefinite. -/
theorem LinearRegressionModel.posSemidef_sampleCov (M : LinearRegressionModel n d Ω) :
    M.sampleCov.PosSemidef := by
  have hgram : (M.Xᵀ * M.X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M.X
  exact hgram.smul (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)

/-- The empirical covariance matrix `M.sampleCov` is Hermitian (symmetric over `ℝ`). -/
theorem LinearRegressionModel.isHermitian_sampleCov (M : LinearRegressionModel n d Ω) :
    M.sampleCov.IsHermitian :=
  M.posSemidef_sampleCov.isHermitian

/-- Decreasingly sorted eigenvalues $s_0 \ge s_1 \ge \dots \ge s_{d-1} \ge 0$ of `M.sampleCov`. -/
def LinearRegressionModel.eigenvalues (M : LinearRegressionModel n d Ω) : Fin d → ℝ :=
  M.isHermitian_sampleCov.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin d).symm

theorem LinearRegressionModel.eigenvalues_def (M : LinearRegressionModel n d Ω) :
    M.eigenvalues = M.isHermitian_sampleCov.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin d).symm :=
  rfl

/-- All eigenvalues of `M.sampleCov` are nonnegative. -/
theorem LinearRegressionModel.eigenvalues_nonneg (M : LinearRegressionModel n d Ω) (i : Fin d) :
    0 ≤ M.eigenvalues i :=
  M.posSemidef_sampleCov.eigenvalues₀_nonneg _

/-- The sorted eigenvalues of `M.sampleCov` are antitone (decreasing). -/
theorem LinearRegressionModel.eigenvalues_antitone (M : LinearRegressionModel n d Ω) :
    Antitone M.eigenvalues := fun _ _ hij =>
  M.isHermitian_sampleCov.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

/-- The rank of `M.sampleCov` is at most the feature dimension `d`. -/
theorem LinearRegressionModel.rank_le_d (M : LinearRegressionModel n d Ω) :
    M.sampleCov.rank ≤ d := by
  simpa only [Fintype.card_fin] using M.sampleCov.rank_le_card_height

/-- The rank of `M.sampleCov` is at most the sample size `n`. -/
theorem LinearRegressionModel.rank_le_n (M : LinearRegressionModel n d Ω) :
    M.sampleCov.rank ≤ n := by
  have hfac : M.sampleCov = ((n : ℝ)⁻¹ • M.Xᵀ) * M.X := by
    rw [LinearRegressionModel.sampleCov_def, Matrix.smul_mul]
  rw [hfac]
  exact (Matrix.rank_mul_le_right _ M.X).trans (by simpa only [Fintype.card_fin] using
    M.X.rank_le_card_height)

/-- Sorted eigenvalues of `M.sampleCov` at indices `≥ M.sampleCov.rank` vanish. -/
theorem LinearRegressionModel.eigenvalues_eq_zero_of_rank_le (M : LinearRegressionModel n d Ω)
    {i : Fin d} (hi : M.sampleCov.rank ≤ i) :
    M.eigenvalues i = 0 :=
  M.posSemidef_sampleCov.eigenvalues₀_eq_zero_of_rank_le le_rfl _ hi

/-- Sorted eigenvalues of `M.sampleCov` at indices `< M.sampleCov.rank` are strictly positive. -/
theorem LinearRegressionModel.eigenvalues_pos_of_lt_rank (M : LinearRegressionModel n d Ω)
    {i : Fin d} (hi : (i : ℕ) < M.sampleCov.rank) :
    0 < M.eigenvalues i := by
  classical
  by_contra hle
  have hi0 : M.eigenvalues i = 0 :=
    le_antisymm (not_lt.mp hle) (M.eigenvalues_nonneg i)
  have hzero : ∀ j : Fin (Fintype.card (Fin d)),
      (i : ℕ) ≤ (j : ℕ) → M.isHermitian_sampleCov.eigenvalues₀ j = 0 := by
    intro j hij
    let j' : Fin d := Fin.cast (Fintype.card_fin d) j
    have hij' : i ≤ j' := Fin.mk_le_mk.mpr hij
    have hj' : M.eigenvalues j' = 0 :=
      le_antisymm ((M.eigenvalues_antitone hij').trans_eq hi0) (M.eigenvalues_nonneg j')
    simpa [LinearRegressionModel.eigenvalues, j'] using hj'
  have hcard : M.sampleCov.rank ≤ (i : ℕ) := by
    rw [M.isHermitian_sampleCov.rank_eq_card_non_zero_eigenvalues₀]
    let f : {j : Fin (Fintype.card (Fin d)) // M.isHermitian_sampleCov.eigenvalues₀ j ≠ 0} →
        Fin (i : ℕ) :=
      fun j => ⟨j.1.val, lt_of_not_ge fun hij => j.2 (hzero j.1 hij)⟩
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (Fin.ext (Fin.mk.inj hab))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  omega

/-- Strictly positive eigenvalues of `M.sampleCov`, indexed by `Fin M.sampleCov.rank`. -/
def LinearRegressionModel.posEigenvalues (M : LinearRegressionModel n d Ω)
    (i : Fin M.sampleCov.rank) : ℝ :=
  M.eigenvalues ⟨i.val, Nat.lt_of_lt_of_le i.isLt M.rank_le_d⟩

/-- Every indexed positive eigenvalue of `M.sampleCov` is strictly positive. -/
theorem LinearRegressionModel.posEigenvalues_pos (M : LinearRegressionModel n d Ω)
    (i : Fin M.sampleCov.rank) :
    0 < M.posEigenvalues i :=
  M.eigenvalues_pos_of_lt_rank i.isLt

/-- The indexed positive eigenvalues of `M.sampleCov` are antitone (decreasing). -/
theorem LinearRegressionModel.posEigenvalues_antitone (M : LinearRegressionModel n d Ω) :
    Antitone M.posEigenvalues := fun _ _ hij =>
  M.eigenvalues_antitone (Fin.mk_le_mk.mpr hij)

/-- Empirical spectral measure $\widehat{H}$ of `M.sampleCov`, putting mass $1/d$ at each
eigenvalue counted with multiplicity. -/
def LinearRegressionModel.spectralMeasure (M : LinearRegressionModel n d Ω) :
    ProbabilityMeasure ℝ :=
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  M.sampleCov.spectralMeasure M.isHermitian_sampleCov

open Finset in
/-- Cumulative distribution function of `M.spectralMeasure` at `t`. -/
theorem LinearRegressionModel.spectralMeasure_real_Iic (M : LinearRegressionModel n d Ω)
    (t : ℝ) :
    (M.spectralMeasure : Measure ℝ).real (Set.Iic t) =
      ((#{i | M.eigenvalues i ≤ t} : ℕ) : ℝ) / d := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have h := M.isHermitian_sampleCov.spectralMeasure_real_Iic t
  have hcard : #{j | M.isHermitian_sampleCov.eigenvalues₀ j ≤ t} = #{i | M.eigenvalues i ≤ t} := by
    refine Finset.card_bij
      (fun j _ => Fin.cast (Fintype.card_fin d) j)
      (fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcast : Fin.cast (Fintype.card_fin d).symm (Fin.cast (Fintype.card_fin d) j) = j :=
          Fin.ext rfl
        rw [LinearRegressionModel.eigenvalues, Function.comp_apply, hcast]
        exact (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ hab => Fin.cast_injective _ hab)
      (fun i hi => ⟨Fin.cast (Fintype.card_fin d).symm i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  simpa only [LinearRegressionModel.spectralMeasure, hcard, Fintype.card_fin] using h

/-- Integration against `M.spectralMeasure` equals the average over all `d` sorted eigenvalues. -/
theorem LinearRegressionModel.integral_spectralMeasure_eq_sum_eigenvalues
    (M : LinearRegressionModel n d Ω) (f : ℝ → ℝ) :
    ∫ x, f x ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, f (M.eigenvalues i) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  have h := Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀ M.sampleCov
    M.isHermitian_sampleCov f
  have hsum : ∑ j : Fin (Fintype.card (Fin d)), f (M.isHermitian_sampleCov.eigenvalues₀ j) =
      ∑ i : Fin d, f (M.eigenvalues i) := by
    refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin d)).toEquiv
      (fun j => f (M.isHermitian_sampleCov.eigenvalues₀ j))
      (fun i => f (M.eigenvalues i)) fun j => ?_
    simp [LinearRegressionModel.eigenvalues]
  simpa only [LinearRegressionModel.spectralMeasure, hsum, Fintype.card_fin, smul_eq_mul] using h

private lemma sum_fin_d_eq_pos_add_zero (M : LinearRegressionModel n d Ω) (f : ℝ → ℝ) :
    (∑ i : Fin d, f (M.eigenvalues i)) =
      (∑ i : Fin M.sampleCov.rank, f (M.posEigenvalues i)) +
        ((d - M.sampleCov.rank : ℕ) : ℝ) * f 0 := by
  have hrd : M.sampleCov.rank ≤ d := M.rank_le_d
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
    (fun i : Fin d => (i : ℕ) < M.sampleCov.rank)]
  congr 1
  · refine Finset.sum_bij
      (fun (i : Fin d)
        (hi : i ∈ Finset.univ.filter fun j : Fin d => (j : ℕ) < M.sampleCov.rank) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin M.sampleCov.rank))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hrd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · have hzero : ∀ i ∈ Finset.univ.filter (fun j : Fin d => ¬ (j : ℕ) < M.sampleCov.rank),
        f (M.eigenvalues i) = f 0 := fun i hi => by
      rw [M.eigenvalues_eq_zero_of_rank_le (not_lt.mp (Finset.mem_filter.mp hi).2)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hlt_card :
        (Finset.univ.filter fun j : Fin d => (j : ℕ) < M.sampleCov.rank).card =
          M.sampleCov.rank := by
      have hbij :
          (Finset.univ.filter fun j : Fin d => (j : ℕ) < M.sampleCov.rank).card =
            (Finset.univ : Finset (Fin M.sampleCov.rank)).card := by
        refine Finset.card_bij
          (fun (i : Fin d)
            (hi : i ∈ Finset.univ.filter fun j : Fin d => (j : ℕ) < M.sampleCov.rank) =>
            (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin M.sampleCov.rank))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hrd⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      simpa only [Finset.card_univ, Fintype.card_fin] using hbij
    have hpart := (Finset.univ : Finset (Fin d)).card_filter_add_card_filter_not
      (fun j : Fin d => (j : ℕ) < M.sampleCov.rank)
    rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hpart
    exact_mod_cast (by omega :
      (Finset.univ.filter fun j : Fin d => ¬ (j : ℕ) < M.sampleCov.rank).card =
        d - M.sampleCov.rank)

/-- Decomposition of an integral against `M.spectralMeasure` into the sum over strictly positive
eigenvalues and the zero-eigenvalue point mass of weight `(d - rank) / d`. -/
theorem LinearRegressionModel.integral_spectralMeasure_eq_pos_add_zero
    (M : LinearRegressionModel n d Ω) (f : ℝ → ℝ) :
    ∫ x, f x ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, f (M.posEigenvalues i) +
        (((d - M.sampleCov.rank : ℕ) : ℝ) / d) * f 0 := by
  rw [M.integral_spectralMeasure_eq_sum_eigenvalues f, sum_fin_d_eq_pos_add_zero]
  ring

/-- When `f 0 = 0`, integrating `f` against `M.spectralMeasure` reduces to the normalized sum over
the strictly positive eigenvalues of `M.sampleCov`. -/
theorem LinearRegressionModel.integral_spectralMeasure_of_zero_eq_zero
    (M : LinearRegressionModel n d Ω) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    ∫ x, f x ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, f (M.posEigenvalues i) := by
  rw [M.integral_spectralMeasure_eq_pos_add_zero f, hf0, mul_zero, add_zero]

end SpectrumAndMeasure

/-! ### Spectral Shrinkers, Ridge Regression, Gradient Descent, and Excess Risk -/

section EstimatorsAndRisk

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma toEuclideanLin_mul_apply {l m p : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  simp

private lemma matrix_smul_mul {l m p : ℕ} (c : ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    (c • A) * B = c • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private lemma matrix_mul_smul {l m p : ℕ} (c : ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    A * (c • B) = c • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]

/-- Spectral shrinker estimator $\widehat{\beta}_{\Phi} = \Phi(n^{-1} X^{\mathsf{T}} X)
(n^{-1} X^{\mathsf{T}} Y)$. -/
def LinearRegressionModel.spectralShrinker (M : LinearRegressionModel n d Ω)
    (Φ : ℝ → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (cfc Φ M.sampleCov).toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω))

theorem LinearRegressionModel.spectralShrinker_def (M : LinearRegressionModel n d Ω)
    (Φ : ℝ → ℝ) :
    M.spectralShrinker Φ = fun ω =>
      (cfc Φ M.sampleCov).toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)) :=
  rfl

@[simp, grind =]
theorem LinearRegressionModel.spectralShrinker_apply (M : LinearRegressionModel n d Ω)
    (Φ : ℝ → ℝ) (ω : Ω) :
    M.spectralShrinker Φ ω =
      (cfc Φ M.sampleCov).toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)) :=
  rfl

/-- Scalar shrinkage function $\Phi_{\lambda}(u) = (u + \lambda)^{-1}$ for ridge regression. -/
def ridgeShrinker (lam u : ℝ) : ℝ :=
  (u + lam)⁻¹

theorem ridgeShrinker_def (lam u : ℝ) :
    ridgeShrinker lam u = (u + lam)⁻¹ :=
  rfl

@[simp, grind =]
theorem ridgeShrinker_apply (lam u : ℝ) :
    ridgeShrinker lam u = (u + lam)⁻¹ :=
  rfl

/-- Ridge regression estimator $\widehat{\beta}_{\lambda} = (n^{-1} X^{\mathsf{T}} X +
\lambda I_d)^{-1} (n^{-1} X^{\mathsf{T}} Y)$. -/
def LinearRegressionModel.ridgeEstimator (M : LinearRegressionModel n d Ω)
    (lam : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (M.sampleCov + lam • 1)⁻¹.toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω))

theorem LinearRegressionModel.ridgeEstimator_def (M : LinearRegressionModel n d Ω)
    (lam : ℝ) :
    M.ridgeEstimator lam = fun ω =>
      (M.sampleCov + lam • 1)⁻¹.toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)) :=
  rfl

@[simp, grind =]
theorem LinearRegressionModel.ridgeEstimator_apply (M : LinearRegressionModel n d Ω)
    (lam : ℝ) (ω : Ω) :
    M.ridgeEstimator lam ω =
      (M.sampleCov + lam • 1)⁻¹.toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)) :=
  rfl

/-- Penalized ridge regression objective $n^{-1} \|X \beta - Y\|_2^2 + \lambda \|\beta\|_2^2$. -/
def LinearRegressionModel.ridgeObjective (M : LinearRegressionModel n d Ω)
    (lam : ℝ) (ω : Ω) (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ‖M.X.toEuclideanLin β - M.Y ω‖ ^ 2 + lam * ‖β‖ ^ 2

private lemma posDef_sampleCov_add_smul (M : LinearRegressionModel n d Ω)
    {lam : ℝ} (hlam : 0 < lam) :
    (M.sampleCov + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨M.isHermitian_sampleCov.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam)),
    fun x hx => ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ star x ⬝ᵥ (M.sampleCov *ᵥ x) :=
    M.posSemidef_sampleCov.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ x := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial, ← sq]
    refine Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  nlinarith

/-- For $\lambda > 0$, ridge regression agrees with the spectral shrinker `ridgeShrinker lam`. -/
theorem LinearRegressionModel.ridgeEstimator_eq_spectralShrinker
    (M : LinearRegressionModel n d Ω) {lam : ℝ} (hlam : 0 < lam) :
    M.ridgeEstimator lam = M.spectralShrinker (ridgeShrinker lam) := by
  ext ω : 1
  rw [LinearRegressionModel.ridgeEstimator_apply, LinearRegressionModel.spectralShrinker_apply]
  congr 2
  have hS := M.isHermitian_sampleCov
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ M.sampleCov) :=
    fun f => M.sampleCov.finite_real_spectrum.continuousOn f
  have hA_unit : IsUnit (M.sampleCov + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (posDef_sampleCov_add_smul M hlam).det_pos.ne'.isUnit
  have hden : ∀ x ∈ spectrum ℝ M.sampleCov, x + lam ≠ 0 := by
    intro x hx hxlam
    have hx_eq : x = -lam := eq_neg_of_add_eq_zero_left hxlam
    rw [spectrum.mem_iff] at hx
    apply hx
    have hneg : algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) x - M.sampleCov =
        -(M.sampleCov + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [hx_eq, Algebra.algebraMap_eq_smul_one, neg_smul]
      abel
    rw [hneg]
    exact hA_unit.neg
  have hpoly : cfc (fun u : ℝ => u + lam) M.sampleCov = M.sampleCov + lam • 1 := by
    rw [cfc_add M.sampleCov (fun u : ℝ => u) (fun _ => lam) (hcont _) (hcont _),
      cfc_id' ℝ M.sampleCov hS.isSelfAdjoint, cfc_const lam M.sampleCov hS.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [← hpoly, Matrix.nonsing_inv_eq_ringInverse,
    ← cfc_inv (fun u : ℝ => u + lam) M.sampleCov hden (hcont _) hS.isSelfAdjoint]
  rfl

/-- Variational optimality of ridge regression: for $\lambda > 0$, $\beta$ minimizes the ridge
objective globally if and only if $\beta = \widehat{\beta}_{\lambda}(\omega)$. -/
theorem LinearRegressionModel.isMinOn_ridgeObjective_iff_eq_ridgeEstimator
    (M : LinearRegressionModel n d Ω) {lam : ℝ} (hlam : 0 < lam) (ω : Ω)
    (β : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (M.ridgeObjective lam ω) Set.univ β ↔ β = M.ridgeEstimator lam ω := by
  set A : Matrix (Fin d) (Fin d) ℝ := M.sampleCov + lam • 1
  have hA_posDef : A.PosDef := posDef_sampleCov_add_smul M hlam
  have hA_unit : IsUnit A.det := hA_posDef.det_pos.ne'.isUnit
  set β₀ : EuclideanSpace ℝ (Fin d) := M.ridgeEstimator lam ω
  set rhs : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)
  have hnorm : A.toEuclideanLin β₀ = rhs := by
    change A.toEuclideanLin ((M.sampleCov + lam • 1)⁻¹.toEuclideanLin rhs) = rhs
    rw [toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A hA_unit, toEuclideanLin_one_apply]
  have hexpand : ∀ u : EuclideanSpace ℝ (Fin d),
      M.ridgeObjective lam ω u = M.ridgeObjective lam ω β₀ +
        ((n : ℝ)⁻¹ * ‖M.X.toEuclideanLin (u - β₀)‖ ^ 2 + lam * ‖u - β₀‖ ^ 2) := by
    intro u
    set δ : EuclideanSpace ℝ (Fin d) := u - β₀
    have hu : u = β₀ + δ := (add_sub_cancel β₀ u).symm
    have hX : M.X.toEuclideanLin u - M.Y ω =
        (M.X.toEuclideanLin β₀ - M.Y ω) + M.X.toEuclideanLin δ := by
      rw [hu, map_add]
      abel
    have hadj : (n : ℝ)⁻¹ * ⟪M.X.toEuclideanLin δ, M.X.toEuclideanLin β₀ - M.Y ω⟫ =
        ⟪δ, M.sampleCov.toEuclideanLin β₀ - rhs⟫ := by
      have h1 : ⟪M.X.toEuclideanLin δ, M.X.toEuclideanLin β₀ - M.Y ω⟫ =
          ⟪δ, M.Xᵀ.toEuclideanLin (M.X.toEuclideanLin β₀ - M.Y ω)⟫ := by
        have hXT : M.Xᴴ = M.Xᵀ := rfl
        rw [← LinearMap.adjoint_inner_right M.X.toEuclideanLin δ
          (M.X.toEuclideanLin β₀ - M.Y ω), ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hXT]
      rw [h1, ← inner_smul_right, ← LinearMap.smul_apply, ← map_smul Matrix.toEuclideanLin,
        map_sub, toEuclideanLin_mul_apply, matrix_smul_mul, ← LinearRegressionModel.sampleCov_def]
    have hcross : (n : ℝ)⁻¹ * (2 * ⟪M.X.toEuclideanLin β₀ - M.Y ω, M.X.toEuclideanLin δ⟫) +
        lam * (2 * ⟪β₀, δ⟫) = 0 := by
      rw [real_inner_comm (M.X.toEuclideanLin δ) (M.X.toEuclideanLin β₀ - M.Y ω),
        show (n : ℝ)⁻¹ * (2 * ⟪M.X.toEuclideanLin δ, M.X.toEuclideanLin β₀ - M.Y ω⟫) =
          2 * ((n : ℝ)⁻¹ * ⟪M.X.toEuclideanLin δ, M.X.toEuclideanLin β₀ - M.Y ω⟫) by ring,
        hadj, real_inner_comm δ β₀,
        show lam * (2 * ⟪δ, β₀⟫) = 2 * ⟪δ, lam • β₀⟫ by rw [inner_smul_right]; ring,
        ← mul_add, ← inner_add_right]
      have hzero : (M.sampleCov.toEuclideanLin β₀ - rhs) + lam • β₀ = 0 := by
        have hAeq : A.toEuclideanLin β₀ = M.sampleCov.toEuclideanLin β₀ + lam • β₀ := by
          dsimp [A]
          rw [map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply]
        rw [← hnorm, hAeq]
        abel
      rw [hzero, inner_zero_right, mul_zero]
    rw [LinearRegressionModel.ridgeObjective, LinearRegressionModel.ridgeObjective, hX,
      norm_add_sq_real]
    have hu_norm : ‖u‖ ^ 2 = ‖β₀‖ ^ 2 + 2 * ⟪β₀, δ⟫ + ‖δ‖ ^ 2 := by
      rw [hu, norm_add_sq_real]
    rw [hu_norm]
    linarith
  refine ⟨fun hmin => ?_, fun hβ u _ => ?_⟩
  · have hle : M.ridgeObjective lam ω β ≤ M.ridgeObjective lam ω β₀ := hmin (Set.mem_univ β₀)
    rw [hexpand β] at hle
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ‖M.X.toEuclideanLin (β - β₀)‖ ^ 2 := by positivity
    have hnorm0 : ‖β - β₀‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  · subst hβ
    change M.ridgeObjective lam ω β₀ ≤ M.ridgeObjective lam ω u
    rw [hexpand u]
    have hnonneg :
        0 ≤ (n : ℝ)⁻¹ * ‖M.X.toEuclideanLin (u - β₀)‖ ^ 2 + lam * ‖u - β₀‖ ^ 2 := by
      positivity
    linarith

/-- Recursive iterates $\widehat{\beta}_{\eta, t}$ of fixed-stepsize gradient descent initialized
at $\widehat{\beta}_{\eta, 0} = 0$. -/
def LinearRegressionModel.gdIterate (M : LinearRegressionModel n d Ω) (η : ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ => 0
  | t + 1 => fun ω =>
      M.gdIterate η t ω -
        (η * (n : ℝ)⁻¹) •
          M.Xᵀ.toEuclideanLin (M.X.toEuclideanLin (M.gdIterate η t ω) - M.Y ω)

/-- Scalar spectral shrinker $\Phi_{\eta, t}(u) = \eta \sum_{\ell = 0}^{t - 1} (1 - \eta u)^{\ell}$
associated with `t` iterations of gradient descent at stepsize `η`. -/
def gdShrinker (η : ℝ) (t : ℕ) (u : ℝ) : ℝ :=
  η * ∑ l ∈ Finset.range t, (1 - η * u) ^ l

theorem gdShrinker_def (η : ℝ) (t : ℕ) (u : ℝ) :
    gdShrinker η t u = η * ∑ l ∈ Finset.range t, (1 - η * u) ^ l :=
  rfl

@[simp, grind =]
theorem gdShrinker_apply (η : ℝ) (t : ℕ) (u : ℝ) :
    gdShrinker η t u = η * ∑ l ∈ Finset.range t, (1 - η * u) ^ l :=
  rfl

/-- Gradient descent at iteration `t` with stepsize `η` equals the spectral shrinker
`gdShrinker η t`. -/
theorem LinearRegressionModel.gdIterate_eq_spectralShrinker
    (M : LinearRegressionModel n d Ω) (η : ℝ) (t : ℕ) :
    M.gdIterate η t = M.spectralShrinker (gdShrinker η t) := by
  induction t with
  | zero =>
      ext ω : 1
      have h0 : gdShrinker η 0 = 0 := by
        ext u
        simp [gdShrinker]
      simp [LinearRegressionModel.gdIterate, LinearRegressionModel.spectralShrinker, h0]
  | succ t ih =>
      ext ω : 1
      change M.gdIterate η t ω -
          (η * (n : ℝ)⁻¹) •
            M.Xᵀ.toEuclideanLin (M.X.toEuclideanLin (M.gdIterate η t ω) - M.Y ω) =
        M.spectralShrinker (gdShrinker η (t + 1)) ω
      rw [ih, LinearRegressionModel.spectralShrinker_apply,
        LinearRegressionModel.spectralShrinker_apply]
      set b : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.Y ω)
      set K : Matrix (Fin d) (Fin d) ℝ := cfc (gdShrinker η t) M.sampleCov
      have hgrad : (η * (n : ℝ)⁻¹) •
          M.Xᵀ.toEuclideanLin (M.X.toEuclideanLin (K.toEuclideanLin b) - M.Y ω) =
          η • ((M.sampleCov * K).toEuclideanLin b - b) := by
        rw [map_sub, smul_sub, ← smul_smul, ← LinearMap.smul_apply,
          ← map_smul Matrix.toEuclideanLin, toEuclideanLin_mul_apply, matrix_smul_mul,
          ← LinearRegressionModel.sampleCov_def, toEuclideanLin_mul_apply]
        dsimp [b]
        rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, ← smul_smul η (n : ℝ)⁻¹,
          ← smul_sub]
      have hlhs : K.toEuclideanLin b -
          (η * (n : ℝ)⁻¹) •
            M.Xᵀ.toEuclideanLin (M.X.toEuclideanLin (K.toEuclideanLin b) - M.Y ω) =
          (K - η • (M.sampleCov * K) + η • 1).toEuclideanLin b := by
        rw [hgrad, map_add Matrix.toEuclideanLin, map_sub Matrix.toEuclideanLin,
          map_smul Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin]
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          toEuclideanLin_one_apply, smul_sub]
        abel
      rw [hlhs]
      refine congrArg (fun M' : Matrix (Fin d) (Fin d) ℝ => M'.toEuclideanLin b) ?_
      have hS := M.isHermitian_sampleCov
      have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ M.sampleCov) :=
        fun f => M.sampleCov.finite_real_spectrum.continuousOn f
      have hSK : M.sampleCov * K = cfc (fun u : ℝ => u * gdShrinker η t u) M.sampleCov :=
        hS.mul_cfc (gdShrinker η t)
      have hetaSK : η • (M.sampleCov * K) =
          cfc (fun u : ℝ => η * (u * gdShrinker η t u)) M.sampleCov := by
        rw [hSK, ← cfc_smul η (fun u : ℝ => u * gdShrinker η t u) M.sampleCov (hcont _)]
        rfl
      have heta1 : (η • (1 : Matrix (Fin d) (Fin d) ℝ)) =
          cfc (fun _ : ℝ => η) M.sampleCov := by
        rw [cfc_const η M.sampleCov hS.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
      rw [hetaSK, heta1, ← cfc_sub _ _ M.sampleCov (hcont _) (hcont _),
        ← cfc_add M.sampleCov _ _ (hcont _) (hcont _)]
      refine cfc_congr fun u _ => ?_
      simp only [gdShrinker, Finset.sum_range_succ', pow_zero]
      simp_rw [mul_add, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring

/-- Exact shrinkage residual identity $1 - u \Phi_{\eta, t}(u) = (1 - \eta u)^t$. -/
theorem one_sub_mul_gdShrinker (η : ℝ) (t : ℕ) (u : ℝ) :
    1 - u * gdShrinker η t u = (1 - η * u) ^ t := by
  induction t with
  | zero =>
      simp [gdShrinker]
  | succ t ih =>
      simp only [gdShrinker, Finset.sum_range_succ]
      rw [mul_add, mul_add, ← sub_sub]
      have h1 : 1 - u * (η * ∑ l ∈ Finset.range t, (1 - η * u) ^ l) = (1 - η * u) ^ t := ih
      rw [h1]
      ring

/-- Expected squared $\ell_2$ estimation loss
$\mathbb{E}[\|\widehat{\beta} - \beta_{\star}\|_2^2]$. -/
def LinearRegressionModel.expectedLoss (M : LinearRegressionModel n d Ω)
    (βHat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖βHat ω - M.βStar ω‖ ^ 2 ∂M.P

/-- Bayes-optimal ridge regularization parameter $\lambda_{\star} = \sigma^2 d / (\psi n)$. -/
def LinearRegressionModel.optLam (M : LinearRegressionModel n d Ω) : ℝ :=
  M.σ ^ 2 * d / (M.ψ * n)

theorem LinearRegressionModel.optLam_def (M : LinearRegressionModel n d Ω) :
    M.optLam = M.σ ^ 2 * d / (M.ψ * n) :=
  rfl

/-- The optimal ridge regularization parameter `M.optLam` is strictly positive. -/
theorem LinearRegressionModel.optLam_pos (M : LinearRegressionModel n d Ω) :
    0 < M.optLam := by
  have hσ := M.hσ
  have hψ := M.hψ
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [LinearRegressionModel.optLam_def]
  positivity

omit [NeZero d] in
private lemma isHermitian_cfc_real (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ) : (cfc f S).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [star_mul, star_star, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.star_apply, Matrix.diagonal_apply, eq_comm]
  split_ifs with h
  · rw [h]
    exact (star_trivial _).symm
  · rfl

private lemma sum_isHermitian_eigenvalues_eq (M : LinearRegressionModel n d Ω) (g : ℝ → ℝ) :
    (∑ i : Fin d, g (M.isHermitian_sampleCov.eigenvalues i)) =
      ∑ i : Fin d, g (M.eigenvalues i) := by
  have hS := M.isHermitian_sampleCov
  let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let e₂ := (Fin.castOrderIso (Fintype.card_fin d)).toEquiv
  rw [← Fintype.sum_equiv e₁ (fun j => g (hS.eigenvalues₀ j))
    (fun i => g (hS.eigenvalues i)) (fun j => by rw [hS.eigenvalues_apply_equivOfCardEq])]
  exact Fintype.sum_equiv e₂ (fun j => g (hS.eigenvalues₀ j))
    (fun i => g (M.eigenvalues i)) (fun _ => rfl)

/-- Exact spectral risk decomposition for any spectral shrinker $\widehat{\beta}_{\Phi}$:
$$\mathbb{E}[\|\widehat{\beta}_{\Phi} - \beta_{\star}\|_2^2] =
  \frac{\psi (d - r)}{d} + \frac{\psi}{d} \sum_{i = 1}^{r} (1 - \Phi(s_i) s_i)^2 +
  \frac{\sigma^2}{n} \sum_{i = 1}^{r} \Phi(s_i)^2 s_i.$$ -/
theorem LinearRegressionModel.expectedLoss_spectralShrinker
    (M : LinearRegressionModel n d Ω) (Φ : ℝ → ℝ) :
    M.expectedLoss (M.spectralShrinker Φ) =
      M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d +
        (M.ψ / d) * ∑ i : Fin M.sampleCov.rank,
          (1 - Φ (M.posEigenvalues i) * M.posEigenvalues i) ^ 2 +
        (M.σ ^ 2 / n) * ∑ i : Fin M.sampleCov.rank,
          Φ (M.posEigenvalues i) ^ 2 * M.posEigenvalues i := by
  set S : Matrix (Fin d) (Fin d) ℝ := M.sampleCov
  have hS : S.IsHermitian := M.isHermitian_sampleCov
  set K : Matrix (Fin d) (Fin d) ℝ := cfc Φ S
  have hK : K.IsHermitian := isHermitian_cfc_real S hS Φ
  set A : Matrix (Fin d) (Fin d) ℝ := K * S - 1
  set B : Matrix (Fin d) (Fin n) ℝ := (M.σ * (n : ℝ)⁻¹) • (K * M.Xᵀ)
  set U : Ω → EuclideanSpace ℝ (Fin d) := fun ω => A.toEuclideanLin (M.βStar ω)
  set V : Ω → EuclideanSpace ℝ (Fin d) := fun ω => B.toEuclideanLin (M.noise ω)
  have hdecomp : ∀ ω : Ω, M.spectralShrinker Φ ω - M.βStar ω = U ω + V ω := by
    intro ω
    have h1 : (cfc Φ M.sampleCov).toEuclideanLin (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin
        (M.X.toEuclideanLin (M.βStar ω))) = (K * S).toEuclideanLin (M.βStar ω) := by
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.mul_assoc K ((n : ℝ)⁻¹ • M.Xᵀ) M.X, matrix_smul_mul,
        ← LinearRegressionModel.sampleCov_def]
    have h2 : M.σ • (cfc Φ M.sampleCov).toEuclideanLin
        (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin (M.noise ω)) = V ω := by
      dsimp [V, B]
      rw [toEuclideanLin_mul_apply, ← LinearMap.smul_apply, ← map_smul Matrix.toEuclideanLin,
        matrix_mul_smul, smul_smul]
    rw [LinearRegressionModel.spectralShrinker_apply, LinearRegressionModel.Y_apply,
      map_add (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin), map_smul (((n : ℝ)⁻¹ • M.Xᵀ).toEuclideanLin),
      map_add ((cfc Φ M.sampleCov).toEuclideanLin), map_smul ((cfc Φ M.sampleCov).toEuclideanLin),
      h1, h2]
    dsimp [U, A]
    rw [map_sub Matrix.toEuclideanLin]
    simp only [LinearMap.sub_apply, toEuclideanLin_one_apply]
    abel
  have hU_mem : MemLp U 2 M.P :=
    M.memLp_βStar.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap
  have hV_mem : MemLp V 2 M.P :=
    M.memLp_noise.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hU_sq : Integrable (fun ω => ‖U ω‖ ^ 2) M.P :=
    (memLp_two_iff_integrable_sq_norm hU_mem.aestronglyMeasurable).1 hU_mem
  have hV_sq : Integrable (fun ω => ‖V ω‖ ^ 2) M.P :=
    (memLp_two_iff_integrable_sq_norm hV_mem.aestronglyMeasurable).1 hV_mem
  have hsum_uv : (fun ω => ⟪U ω, V ω⟫) =
      fun ω => ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i (U ω)) *
        (EuclideanSpace.proj (𝕜 := ℝ) i (V ω)) := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  have hUV_int : ∀ i : Fin d, Integrable
      (fun ω => (EuclideanSpace.proj (𝕜 := ℝ) i (U ω)) *
        (EuclideanSpace.proj (𝕜 := ℝ) i (V ω))) M.P := fun i =>
    (hU_mem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_mul
      (hV_mem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i))
  have hUV_in : Integrable (fun ω => ⟪U ω, V ω⟫) M.P := by
    rw [hsum_uv]
    exact integrable_finsetSum Finset.univ fun i _ => hUV_int i
  have hcross : ∫ ω, ⟪U ω, V ω⟫ ∂M.P = 0 := by
    rw [hsum_uv, integral_finsetSum Finset.univ fun i _ => hUV_int i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi_indep : IndepFun (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (U ω))
        (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (V ω)) M.P := by
      have hUc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (A.toEuclideanLin x) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          A.toEuclideanLin.continuous_of_finiteDimensional
      have hVc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => (B.toEuclideanLin y) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          B.toEuclideanLin.continuous_of_finiteDimensional
      exact M.indep.comp hUc.measurable hVc.measurable
    have hUi_aesm : AEStronglyMeasurable (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (U ω)) M.P :=
      ((hU_mem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable
        one_le_two).aestronglyMeasurable
    have hVi_aesm : AEStronglyMeasurable (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (V ω)) M.P :=
      ((hV_mem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable
        one_le_two).aestronglyMeasurable
    have hmul_eq : (fun ω => (EuclideanSpace.proj (𝕜 := ℝ) i (U ω)) *
        (EuclideanSpace.proj (𝕜 := ℝ) i (V ω))) =
        (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (U ω)) *
          (fun ω => EuclideanSpace.proj (𝕜 := ℝ) i (V ω)) := rfl
    rw [hmul_eq, hi_indep.integral_mul_eq_mul_integral hUi_aesm hVi_aesm]
    have hVi : ∫ ω, EuclideanSpace.proj (𝕜 := ℝ) i (V ω) ∂M.P = 0 := by
      have hVmean : ∫ ω, V ω ∂M.P = 0 := by
        change ∫ ω, B.toEuclideanLin.toContinuousLinearMap (M.noise ω) ∂M.P = 0
        rw [B.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
          (M.memLp_noise.integrable one_le_two), M.mean_noise, map_zero]
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hV_mem.integrable one_le_two),
        hVmean, map_zero]
    rw [hVi, mul_zero]
  have hEU : ∫ ω, ‖U ω‖ ^ 2 ∂M.P =
      (M.ψ / d) * ∑ i : Fin d, (1 - Φ (M.eigenvalues i) * M.eigenvalues i) ^ 2 := by
    have hquad : (fun ω => ‖U ω‖ ^ 2) = fun ω =>
        ⟪(Aᵀ * A).toEuclideanLin (M.βStar ω - ∫ ω', M.βStar ω' ∂M.P),
          M.βStar ω - ∫ ω', M.βStar ω' ∂M.P⟫ := by
      ext ω
      rw [M.mean_βStar, sub_zero]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin d) (Fin d) ℝ)
        (M.βStar ω)
      rw [toEuclideanLin_one_apply, Matrix.mul_one,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      rw [← real_inner_self_eq_norm_sq, h1, real_inner_comm]
    rw [hquad, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map
      M.memLp_βStar (Aᵀ * A), M.cov_βStar, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    congr 1
    have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ S) :=
      fun f => S.finite_real_spectrum.continuousOn f
    have h1_cfc : (1 : Matrix (Fin d) (Fin d) ℝ) = cfc (fun _ : ℝ => (1 : ℝ)) S := by
      rw [cfc_const (1 : ℝ) S hS.isSelfAdjoint, map_one]
    have hAcfc : A = cfc (fun u : ℝ => Φ u * u - 1) S := by
      dsimp [A, K]
      rw [hS.cfc_mul Φ]
      conv_lhs => rw [h1_cfc]
      rw [← cfc_sub (fun u => Φ u * u) (fun _ => (1 : ℝ)) S (hcont _) (hcont _)]
    have hAT : Aᵀ = A := by
      rw [hAcfc]
      exact (isHermitian_cfc_real S hS _).eq
    have hAA : Aᵀ * A = cfc (fun u : ℝ => (1 - Φ u * u) ^ 2) S := by
      rw [hAT, hAcfc, ← cfc_mul _ _ S (hcont _) (hcont _)]
      refine cfc_congr fun u _ => by ring
    rw [hAA, hS.trace_cfc]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact sum_isHermitian_eigenvalues_eq M fun u => (1 - Φ u * u) ^ 2
  have hEV : ∫ ω, ‖V ω‖ ^ 2 ∂M.P =
      (M.σ ^ 2 / n) * ∑ i : Fin d, Φ (M.eigenvalues i) ^ 2 * M.eigenvalues i := by
    have hquad : (fun ω => ‖V ω‖ ^ 2) = fun ω =>
        ⟪(Bᵀ * B).toEuclideanLin (M.noise ω - ∫ ω', M.noise ω' ∂M.P),
          M.noise ω - ∫ ω', M.noise ω' ∂M.P⟫ := by
      ext ω
      rw [M.mean_noise, sub_zero]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix (Fin d) (Fin d) ℝ)
        (M.noise ω)
      rw [toEuclideanLin_one_apply, Matrix.mul_one,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      rw [← real_inner_self_eq_norm_sq, h1, real_inner_comm]
    rw [hquad, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map
      M.memLp_noise (Bᵀ * B), M.cov_noise, Matrix.mul_one, Matrix.trace_mul_comm]
    have hKT : Kᵀ = K := hK.eq
    have hBBT : B * Bᵀ = (M.σ ^ 2 / n) • (K * S * K) := by
      dsimp [B]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hKT,
        matrix_smul_mul, matrix_mul_smul, smul_smul,
        show (M.σ * (n : ℝ)⁻¹) * (M.σ * (n : ℝ)⁻¹) = (M.σ ^ 2 / n) * (n : ℝ)⁻¹ by ring,
        ← smul_smul]
      congr 1
      rw [Matrix.mul_assoc K M.Xᵀ (M.X * K), ← Matrix.mul_assoc M.Xᵀ M.X K,
        ← matrix_mul_smul, ← matrix_smul_mul, ← LinearRegressionModel.sampleCov_def,
        ← Matrix.mul_assoc K M.sampleCov K]
    rw [hBBT, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ S) :=
      fun f => S.finite_real_spectrum.continuousOn f
    have hKSK : K * S * K = cfc (fun u : ℝ => Φ u ^ 2 * u) S := by
      dsimp [K]
      rw [hS.cfc_mul Φ, ← cfc_mul _ _ S (hcont _) (hcont _)]
      refine cfc_congr fun u _ => by ring
    rw [hKSK, hS.trace_cfc]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact sum_isHermitian_eigenvalues_eq M fun u => Φ u ^ 2 * u
  have hloss : M.expectedLoss (M.spectralShrinker Φ) =
      ∫ ω, ‖U ω‖ ^ 2 ∂M.P + ∫ ω, ‖V ω‖ ^ 2 ∂M.P := by
    rw [LinearRegressionModel.expectedLoss]
    have hpt : (fun ω => ‖M.spectralShrinker Φ ω - M.βStar ω‖ ^ 2) =
        fun ω => (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) + 2 * ⟪U ω, V ω⟫ := by
      ext ω
      rw [hdecomp ω, norm_add_sq_real]
      ring
    have hUV_sq : Integrable (fun ω => ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) M.P := hU_sq.add hV_sq
    rw [hpt, integral_add hUV_sq (hUV_in.const_mul 2), integral_add hU_sq hV_sq,
      integral_const_mul, hcross, mul_zero, add_zero]
  rw [hloss, hEU, hEV, sum_fin_d_eq_pos_add_zero M (fun u => (1 - Φ u * u) ^ 2),
    sum_fin_d_eq_pos_add_zero M (fun u => Φ u ^ 2 * u)]
  simp only [mul_zero, add_zero, sub_zero, one_pow, mul_one]
  ring

/-- Expected estimation loss of $\lambda_{\star}$-tuned ridge regression expressed as a spectral
Stieltjes integral against `M.spectralMeasure`. -/
theorem LinearRegressionModel.expectedLoss_optRidge_eq_integral
    (M : LinearRegressionModel n d Ω) :
    M.expectedLoss (M.spectralShrinker (ridgeShrinker M.optLam)) =
      M.ψ * M.optLam * ∫ s, (s + M.optLam)⁻¹ ∂(M.spectralMeasure : Measure ℝ) := by
  rw [M.expectedLoss_spectralShrinker, M.integral_spectralMeasure_eq_pos_add_zero]
  set lam := M.optLam
  have hlam : 0 < lam := M.optLam_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hψ : 0 < M.ψ := M.hψ
  have hvar : M.σ ^ 2 / n = M.ψ * lam / d := by
    dsimp [lam, LinearRegressionModel.optLam]
    field_simp
  have hsum : (M.ψ / d) * ∑ i : Fin M.sampleCov.rank,
      (1 - ridgeShrinker lam (M.posEigenvalues i) * M.posEigenvalues i) ^ 2 +
      (M.σ ^ 2 / n) * ∑ i : Fin M.sampleCov.rank,
        ridgeShrinker lam (M.posEigenvalues i) ^ 2 * M.posEigenvalues i =
      (M.ψ * lam / d) * ∑ i : Fin M.sampleCov.rank, (M.posEigenvalues i + lam)⁻¹ := by
    rw [hvar, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    simp only [ridgeShrinker_apply]
    field_simp
    ring
  rw [add_assoc, hsum, zero_add]
  have hlam_inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  calc
    M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d +
        (M.ψ * lam / d) * ∑ i : Fin M.sampleCov.rank, (M.posEigenvalues i + lam)⁻¹
      = M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d * (lam * lam⁻¹) +
          (M.ψ * lam / d) * ∑ i : Fin M.sampleCov.rank, (M.posEigenvalues i + lam)⁻¹ := by
        rw [hlam_inv, mul_one]
    _ = M.ψ * lam * ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, (M.posEigenvalues i + lam)⁻¹ +
          ((d - M.sampleCov.rank : ℕ) : ℝ) / d * lam⁻¹) := by ring

/-- Excess estimation risk $\mathcal{E}(\widehat{\beta}) =
\mathbb{E}[\|\widehat{\beta} - \beta_{\star}\|_2^2] -
\mathbb{E}[\|\widehat{\beta}_{\lambda_{\star}} - \beta_{\star}\|_2^2]$ relative to optimally tuned
ridge regression. -/
def LinearRegressionModel.excessRisk (M : LinearRegressionModel n d Ω)
    (βHat : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.expectedLoss βHat - M.expectedLoss (M.spectralShrinker (ridgeShrinker M.optLam))

/-- Definitional expansion of `M.excessRisk βHat`. -/
theorem LinearRegressionModel.excessRisk_apply (M : LinearRegressionModel n d Ω)
    (βHat : Ω → EuclideanSpace ℝ (Fin d)) :
    M.excessRisk βHat =
      M.expectedLoss βHat - M.expectedLoss (M.spectralShrinker (ridgeShrinker M.optLam)) :=
  rfl

/-- Exact spectral excess risk formula for any spectral shrinker $\widehat{\beta}_{\Phi}$:
$$\mathcal{E}(\widehat{\beta}_{\Phi}) =
  \frac{\psi \lambda_{\star}}{d} \sum_{i = 1}^{r}
    \left(\frac{1}{\lambda_{\star}} + \frac{1}{s_i}\right)
    \left(1 - \Phi(s_i) s_i - \frac{\lambda_{\star}}{\lambda_{\star} + s_i}\right)^2.$$ -/
theorem LinearRegressionModel.excessRisk_spectralShrinker
    (M : LinearRegressionModel n d Ω) (Φ : ℝ → ℝ) :
    M.excessRisk (M.spectralShrinker Φ) =
      (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          (1 - Φ (M.posEigenvalues i) * M.posEigenvalues i -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
  rw [LinearRegressionModel.excessRisk, M.expectedLoss_spectralShrinker Φ,
    M.expectedLoss_optRidge_eq_integral, M.integral_spectralMeasure_eq_pos_add_zero]
  set lam := M.optLam
  have hlam : 0 < lam := M.optLam_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hψ : 0 < M.ψ := M.hψ
  have hvar : M.σ ^ 2 / n = M.ψ * lam / d := by
    dsimp [lam, LinearRegressionModel.optLam]
    field_simp
  have hzero_term : M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d =
      M.ψ * lam * (((d - M.sampleCov.rank : ℕ) : ℝ) / d * (0 + lam)⁻¹) := by
    rw [zero_add]
    field_simp
  rw [mul_add, ← hzero_term, hvar]
  have hdiff : M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d +
      (M.ψ / d) * ∑ i : Fin M.sampleCov.rank,
        (1 - Φ (M.posEigenvalues i) * M.posEigenvalues i) ^ 2 +
      (M.ψ * lam / d) * ∑ i : Fin M.sampleCov.rank,
        Φ (M.posEigenvalues i) ^ 2 * M.posEigenvalues i -
      (M.ψ * lam * ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, (M.posEigenvalues i + lam)⁻¹) +
        M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d) =
      (M.ψ * lam / d) * ∑ i : Fin M.sampleCov.rank,
        (lam⁻¹ * (1 - Φ (M.posEigenvalues i) * M.posEigenvalues i) ^ 2 +
          Φ (M.posEigenvalues i) ^ 2 * M.posEigenvalues i -
          (M.posEigenvalues i + lam)⁻¹) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_comb :
        (∑ x : Fin M.sampleCov.rank,
          M.ψ / d * (1 - Φ (M.posEigenvalues x) * M.posEigenvalues x) ^ 2 +
          ∑ x : Fin M.sampleCov.rank,
            M.ψ * lam / d * (Φ (M.posEigenvalues x) ^ 2 * M.posEigenvalues x)) -
        ∑ x : Fin M.sampleCov.rank,
          M.ψ * lam * ((d : ℝ)⁻¹ * (M.posEigenvalues x + lam)⁻¹) =
        ∑ x : Fin M.sampleCov.rank,
          (M.ψ / d * (1 - Φ (M.posEigenvalues x) * M.posEigenvalues x) ^ 2 +
            M.ψ * lam / d * (Φ (M.posEigenvalues x) ^ 2 * M.posEigenvalues x) -
            M.ψ * lam * ((d : ℝ)⁻¹ * (M.posEigenvalues x + lam)⁻¹)) := by
      symm
      rw [Finset.sum_sub_distrib (G := ℝ), Finset.sum_add_distrib (M := ℝ)]
    set c₀ : ℝ := M.ψ * ((d - M.sampleCov.rank : ℕ) : ℝ) / d
    rw [add_assoc c₀, sub_add_eq_sub_sub, add_sub_assoc c₀, hsum_comb, add_sub_cancel_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hdiff]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
  field_simp
  ring

/-- The excess risk of any spectral shrinker is nonnegative. -/
theorem LinearRegressionModel.excessRisk_spectralShrinker_nonneg
    (M : LinearRegressionModel n d Ω) (Φ : ℝ → ℝ) :
    0 ≤ M.excessRisk (M.spectralShrinker Φ) := by
  rw [M.excessRisk_spectralShrinker Φ]
  have hlam : 0 < M.optLam := M.optLam_pos
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have hs : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
  positivity

/-- Optimally tuned ridge regression (`M.optLam`) achieves minimum expected loss among all spectral
shrinkers. -/
theorem LinearRegressionModel.expectedLoss_optRidge_le_spectralShrinker
    (M : LinearRegressionModel n d Ω) (Φ : ℝ → ℝ) :
    M.expectedLoss (M.spectralShrinker (ridgeShrinker M.optLam)) ≤
      M.expectedLoss (M.spectralShrinker Φ) := by
  have h := M.excessRisk_spectralShrinker_nonneg Φ
  rw [LinearRegressionModel.excessRisk] at h
  linarith

end EstimatorsAndRisk

/-! ### Estimator Classes, Grids, Relative Sub-Optimality, and Scaled Grid Distances -/

section ClassesAndGrids

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

private lemma sInf_coe_finset_eq_min' (S : Finset ℝ) (hS : S.Nonempty) :
    sInf (S : Set ℝ) = S.min' hS :=
  le_antisymm
    (csInf_le (Finset.bddBelow S) (Finset.mem_coe.mpr (Finset.min'_mem S hS)))
    (le_csInf (Finset.coe_nonempty.mpr hS) fun x hx => Finset.min'_le S x (Finset.mem_coe.mp hx))

/-- Best-in-class excess risk $\mathcal{E}(\mathcal{C}) = \inf_{\Phi \in \mathcal{C}}
\mathcal{E}(\widehat{\beta}_{\Phi})$ over a finite collection `C` of spectral shrinkers. -/
def LinearRegressionModel.classExcessRisk (M : LinearRegressionModel n d Ω)
    (C : Finset (ℝ → ℝ)) : ℝ :=
  sInf ((C : Set (ℝ → ℝ)).image fun Φ => M.excessRisk (M.spectralShrinker Φ))

/-- For a nonempty finite class `C`, `M.classExcessRisk C` equals the minimum excess risk over
`C`. -/
theorem LinearRegressionModel.classExcessRisk_eq_min' (M : LinearRegressionModel n d Ω)
    (C : Finset (ℝ → ℝ)) (hC : C.Nonempty) :
    M.classExcessRisk C =
      ((C.image fun Φ => M.excessRisk (M.spectralShrinker Φ)).min' (hC.image _)) := by
  rw [LinearRegressionModel.classExcessRisk, ← Finset.coe_image]
  exact sInf_coe_finset_eq_min' _ (hC.image _)

/-- A nonempty finite class `C` attains its `classExcessRisk` at some member `Φ ∈ C`. -/
theorem LinearRegressionModel.exists_mem_classExcessRisk_eq (M : LinearRegressionModel n d Ω)
    (C : Finset (ℝ → ℝ)) (hC : C.Nonempty) :
    ∃ Φ ∈ C, M.excessRisk (M.spectralShrinker Φ) = M.classExcessRisk C := by
  rw [M.classExcessRisk_eq_min' C hC]
  obtain ⟨Φ, hΦ, hmin⟩ := Finset.mem_image.mp
    (Finset.min'_mem (C.image fun Φ => M.excessRisk (M.spectralShrinker Φ)) (hC.image _))
  exact ⟨Φ, hΦ, hmin⟩

/-- Lower bound characterization for `M.classExcessRisk C` when `C` is nonempty. -/
theorem LinearRegressionModel.le_classExcessRisk_iff (M : LinearRegressionModel n d Ω)
    (C : Finset (ℝ → ℝ)) (hC : C.Nonempty) (a : ℝ) :
    a ≤ M.classExcessRisk C ↔ ∀ Φ ∈ C, a ≤ M.excessRisk (M.spectralShrinker Φ) := by
  rw [M.classExcessRisk_eq_min' C hC, Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Uniform ridge grid $\mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k)$ of `k` ridge shrinkers
with penalties uniformly spaced between `lamMin` and `1`. -/
def uniformRidgeGrid (lamMin : ℝ) (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun j : ℕ => ridgeShrinker (lamMin + (j : ℝ) * ((1 - lamMin) / (k - 1 : ℝ))))
    (Finset.range k)

/-- Coarse uniform ridge grid $\mathcal{C}^{\mathrm{Ridge}}(0, k)$ on $[0, 1]$. -/
def coarseRidgeGrid (k : ℕ) : Finset (ℝ → ℝ) :=
  uniformRidgeGrid 0 k

/-- Logarithmic ridge grid $\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)$ of `k` ridge
shrinkers with log-uniform penalties in $[\lambda_{\min}, 1]$. -/
def logRidgeGrid (lamMin : ℝ) (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun j : ℕ =>
      ridgeShrinker (Real.exp (-((j : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ)))))
    (Finset.range k)

/-- Gradient descent estimator class $\mathcal{C}^{\mathrm{GD}}(\eta, k)$ consisting of the first
`k` positive-iteration gradient descent shrinkers ($t = 1, \dots, k$) with stepsize `η`. -/
def gdGrid (η : ℝ) (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun j : ℕ => gdShrinker η (j + 1))
    (Finset.range k)

/-- `uniformRidgeGrid lamMin k` is nonempty whenever `1 ≤ k`. -/
theorem uniformRidgeGrid_nonempty (lamMin : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (uniformRidgeGrid lamMin k).Nonempty := by
  have hk0 : k ≠ 0 := by omega
  exact @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
    (Finset.nonempty_range_iff.mpr hk0) _

/-- `coarseRidgeGrid k` is nonempty whenever `1 ≤ k`. -/
theorem coarseRidgeGrid_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (coarseRidgeGrid k).Nonempty :=
  uniformRidgeGrid_nonempty 0 hk

/-- `logRidgeGrid lamMin k` is nonempty whenever `1 ≤ k`. -/
theorem logRidgeGrid_nonempty (lamMin : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (logRidgeGrid lamMin k).Nonempty := by
  have hk0 : k ≠ 0 := by omega
  exact @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
    (Finset.nonempty_range_iff.mpr hk0) _

/-- `gdGrid η k` is nonempty whenever `1 ≤ k`. -/
theorem gdGrid_nonempty (η : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (gdGrid η k).Nonempty := by
  have hk0 : k ≠ 0 := by omega
  exact @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
    (Finset.nonempty_range_iff.mpr hk0) _

/-- Relative sub-optimality $\mathcal{S}(\mathcal{C}_1, \mathcal{C}_2) =
\mathcal{E}(\mathcal{C}_1) / \mathcal{E}(\mathcal{C}_2)$ between two estimator classes. -/
def LinearRegressionModel.relSuboptimality (M : LinearRegressionModel n d Ω)
    (C₁ C₂ : Finset (ℝ → ℝ)) : ℝ :=
  M.classExcessRisk C₁ / M.classExcessRisk C₂

/-- Definitional expansion of `M.relSuboptimality C₁ C₂`. -/
theorem LinearRegressionModel.relSuboptimality_apply (M : LinearRegressionModel n d Ω)
    (C₁ C₂ : Finset (ℝ → ℝ)) :
    M.relSuboptimality C₁ C₂ = M.classExcessRisk C₁ / M.classExcessRisk C₂ :=
  rfl

/-- Distance from `a` to a finite set `Γ ⊆ ℝ`, scaled by `c`:
$\mathrm{Dist}_c(a, \Gamma) = c^{-1} \inf_{b \in \Gamma} |a - b|$. -/
def scaledDist (c a : ℝ) (Γ : Finset ℝ) : ℝ :=
  sInf ((Γ : Set ℝ).image fun b => |a - b|) / c

private lemma scaledDist_arith_range {x₀ δ a eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hδ : δ ≠ 0) (hj : j ≤ k - 2)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (ha : a = x₀ + (j + eps) * δ) :
    scaledDist |δ| a ((Finset.range k).image fun m : ℕ => x₀ + (m : ℝ) * δ) =
      min (1 - eps) eps := by
  set Γ : Finset ℝ := (Finset.range k).image fun m : ℕ => x₀ + (m : ℝ) * δ
  have hΓne : Γ.Nonempty := (Finset.nonempty_range_iff.mpr (by omega)).image _
  set D : Finset ℝ := Γ.image fun b => |a - b|
  have hDne : D.Nonempty := hΓne.image _
  have hsInf : sInf ((Γ : Set ℝ).image fun b => |a - b|) = D.min' hDne := by
    rw [← Finset.coe_image]
    exact sInf_coe_finset_eq_min' D hDne
  have hδpos : 0 < |δ| := abs_pos.mpr hδ
  have hmin_eq : D.min' hDne = min (1 - eps) eps * |δ| := by
    refine le_antisymm ?_ ?_
    · have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hj1_mem : j + 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hb1 : |a - (x₀ + (j : ℝ) * δ)| ∈ D :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj_mem)
      have hb2 : |a - (x₀ + ((j + 1 : ℕ) : ℝ) * δ)| ∈ D :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj1_mem)
      have h1 : |a - (x₀ + (j : ℝ) * δ)| = eps * |δ| := by
        rw [ha, show x₀ + (j + eps) * δ - (x₀ + (j : ℝ) * δ) = eps * δ by ring,
          abs_mul, abs_of_nonneg heps0]
      have h2 : |a - (x₀ + ((j + 1 : ℕ) : ℝ) * δ)| = (1 - eps) * |δ| := by
        rw [ha, Nat.cast_add, Nat.cast_one,
          show x₀ + (j + eps) * δ - (x₀ + ((j : ℝ) + 1) * δ) = -(1 - eps) * δ by ring,
          abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr heps1)]
      have hle1 : D.min' hDne ≤ eps * |δ| := h1 ▸ Finset.min'_le D _ hb1
      have hle2 : D.min' hDne ≤ (1 - eps) * |δ| := h2 ▸ Finset.min'_le D _ hb2
      rw [min_mul_of_nonneg _ _ hδpos.le]
      exact le_min hle2 hle1
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
      rw [ha, show x₀ + (j + eps) * δ - (x₀ + (m : ℝ) * δ) = ((j : ℝ) + eps - m) * δ by ring,
        abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδpos.le
      rcases le_or_gt m j with hmj | hjm
      · have hmj' : (m : ℝ) ≤ j := Nat.cast_le.mpr hmj
        exact (min_le_right (1 - eps) eps).trans ((by linarith : eps ≤ (j : ℝ) + eps - m).trans
          (le_abs_self _))
      · have hjm' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
        exact (min_le_left (1 - eps) eps).trans
          ((by linarith : 1 - eps ≤ -((j : ℝ) + eps - m)).trans (neg_le_abs _))
  rw [scaledDist, hsInf, hmin_eq, mul_div_cancel_right₀ _ hδpos.ne']

/-- Exact scaled distance from $a = \lambda_{\min} + (j + \varepsilon) \delta$ to the uniform grid
$\Gamma = \{\lambda_{\min} + m \delta : 0 \le m < k\}$ with
$\delta = (1 - \lambda_{\min}) / (k - 1)$ when $j \le k - 2$ and $\varepsilon \in [0, 1]$. -/
theorem scaledDist_uniformGrid {lamMin a eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlam : lamMin < 1) (hj : j ≤ k - 2)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (ha : a = lamMin + (j + eps) * ((1 - lamMin) / (k - 1 : ℝ))) :
    scaledDist ((1 - lamMin) / (k - 1 : ℝ)) a
      ((Finset.range k).image fun m : ℕ =>
        lamMin + (m : ℝ) * ((1 - lamMin) / (k - 1 : ℝ))) =
      min (1 - eps) eps := by
  set δ : ℝ := (1 - lamMin) / (k - 1 : ℝ)
  have hk1 : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hδpos : 0 < δ := div_pos (sub_pos.mpr hlam) hk1
  have h := scaledDist_arith_range hk hδpos.ne' hj heps0 heps1 ha
  rwa [abs_of_pos hδpos] at h

/-- Exact scaled distance in log-coordinates from $\log a = -(j + \varepsilon) \delta$ to
$\log(\Gamma)$ for the logarithmic grid $\Gamma = \{\exp(-m \delta) : 0 \le m < k\}$ with
$\delta = \log(1 / \lambda_{\min}) / (k - 1)$ when $0 < \lambda_{\min} < 1$, $j \le k - 2$, and
$\varepsilon \in [0, 1]$. -/
theorem scaledDist_logGrid {lamMin a eps : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlam0 : 0 < lamMin) (hlam1 : lamMin < 1) (hj : j ≤ k - 2)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (ha : Real.log a = -((j + eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ)))) :
    scaledDist (Real.log (1 / lamMin) / (k - 1 : ℝ)) (Real.log a)
      (((Finset.range k).image fun m : ℕ =>
        Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ)))).image
        Real.log) =
      min (1 - eps) eps := by
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  have hk1 : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlam0 hlam1)
  have hδpos : 0 < δ := div_pos hlog hk1
  have hset : (((Finset.range k).image fun m : ℕ =>
      Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ)))).image Real.log) =
      (Finset.range k).image fun m : ℕ => (0 : ℝ) + (m : ℝ) * (-δ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨m, hm, ?_⟩
      rw [Real.log_exp]
      dsimp [δ]
      ring
    · rintro ⟨m, hm, rfl⟩
      refine ⟨Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ))),
        ⟨m, hm, rfl⟩, ?_⟩
      rw [Real.log_exp]
      dsimp [δ]
      ring
  have ha' : Real.log a = (0 : ℝ) + (j + eps) * (-δ) := by
    rw [ha]
    dsimp [δ]
    ring
  rw [hset]
  have h := scaledDist_arith_range hk (neg_ne_zero.mpr hδpos.ne') hj heps0 heps1 ha'
  rwa [abs_neg, abs_of_pos hδpos] at h

end ClassesAndGrids

end Papers.arxiv_2108_11872
