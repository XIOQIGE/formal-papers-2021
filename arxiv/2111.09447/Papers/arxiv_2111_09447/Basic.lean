module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Independence
public import TauCeti.Probability.Distributions.Gaussian.Sum
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Normal Means Risk Estimation and Coupled Bootstrap Foundations

Foundational definitions, canonical probability spaces, covariance decompositions, and unbiasedness
theorems for risk and degrees-of-freedom estimation in the isotropic normal means model on
`EuclideanSpace ℝ (Fin n)`, formalized under standard Lean axioms:

1. **Normal means model & Efron's decomposition**: `normalMeansLaw`, `elevatedNormalLaw`, general
   and quadratic risk, prediction error, effective degrees of freedom, and Efron's covariance
   decomposition (both distribution-free isotropic and Gaussian).
2. **Bootstrap & coupled bootstrap estimators**: `bootstrapDraw`, `coupledDraw`, empirical
   bootstrap covariance, Breiman's noise covariance, Ye's bootstrap variance, and the Efron,
   Breiman–Ye (BY), and coupled bootstrap (CB) risk and degrees-of-freedom estimators.
3. **Canonical coupled-bootstrap probability space**: `CanonicalSpace n B` with `canonicalMeasure`,
   marginal-law and independence witnesses, and joint-law pushforward bridge.
4. **Bootstrap covariance split & linear smoothers**: law-of-total-covariance split into $A_\alpha$
   and $B_\alpha$, conditional/marginal unbiasedness of `bootstrapSampleCov` for $A_\alpha$, and
   trace formulas $A_\alpha = \alpha \sigma^2 \mathrm{tr}(S)$, $B_\alpha = \sigma^2 \mathrm{tr}(S)$
   giving exact unbiasedness of `byEstimator` for linear smoothers $g(y) = Sy$.
5. **Three-point identity & coupled-bootstrap unbiasedness**: three-point squared-loss identity,
   Gaussian independence of $(Y^{*b}, Y^{\dagger b})$, equivalence between single-draw CB
   integrability and $g \in L^2$, unbiasedness of `cbEstimator` and `cbDfEstimator` without
   smoothness assumptions, and distribution-free isotropic unbiasedness for linear smoothers.

## Main declarations

- `normalMeansLaw`, `elevatedNormalLaw`, `generalRisk`, `risk`, `elevatedRisk`,
  `predictionError_eq_risk_add`, `degreesOfFreedom`, `elevatedDegreesOfFreedom`,
  `efron_covariance_decomposition_isotropic`, `efron_covariance_decomposition`,
  `efron_covariance_decomposition_elevated`
- `bootstrapDraw`, `coupledDraw`, `bootstrapMeanCoord`, `bootstrapSampleCov`, `breimanSampleCov`,
  `yeSampleVar`, `efronEstimator`, `byEstimator`, `cbEstimator`, `cbDfEstimator`, `byDfEstimator`
- `CanonicalSpace`, `canonicalMeasure`, `canonicalY`, `canonicalNoise`, `hasLaw_canonicalY`,
  `hasLaw_canonicalNoise`, `iIndepFun_canonicalNoise`, `hasLaw_prod_canonicalMeasure`
- `optimismPartA`, `optimismPartB`, `sum_cov_bootstrap_eq_add`, `condExp_bootstrapSampleCov_ae_eq`,
  `integral_sum_bootstrapSampleCov`, `one_div_mul_integral_sum_bootstrapSampleCov`,
  `optimismPartA_linear`, `optimismPartB_linear`, `integral_byEstimator_linear`
- `three_point_sq_sub`, `three_point_sq_sub_of_iIndepFun`, `three_point_sq_iid`,
  `hasLaw_bootstrapDraw`, `hasLaw_coupledDraw`, `indepFun_bootstrapDraw_coupledDraw`,
  `integrable_cbEstimator_single_iff`, `integral_cbEstimator_eq_elevatedRisk`,
  `integral_cbEstimator_linear_of_isotropic`, `integral_cbDfEstimator_eq_elevatedDegreesOfFreedom`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_toarxiv.tex`): Sections
  1.1–1.5, 2.1, 5.2 & Appendix A (`\eqref{eq:data_model}`–`\eqref{eq:cb_risk}`,
  `\eqref{eq:cb_df}`, `\eqref{eq:by_df}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2111_09447

/-- Shorthand for Euclidean `n`-space `EuclideanSpace ℝ (Fin n)`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Normal means laws, risk, prediction error, degrees of freedom, and Efron's theorem -/

private lemma posSemidef_smul_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc
private lemma trace_smul_one {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * c := by simp [Matrix.trace_one, mul_comm]
private lemma memLp_coord_of_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {X : Ω → Euc n} (hX : MemLp X 2 μ) (i : Fin n) : MemLp (fun x ↦ X x i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

section NormalMeansModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- The isotropic normal means data law $N(\theta, \sigma^2 I_n)$ on `EuclideanSpace ℝ (Fin n)`. -/
def normalMeansLaw (θ : Euc n) (σ : ℝ) : Measure (Euc n) :=
  multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
theorem normalMeansLaw_def (θ : Euc n) (σ : ℝ) :
    normalMeansLaw θ σ = multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
instance instIsGaussianNormalMeansLaw (θ : Euc n) (σ : ℝ) : IsGaussian (normalMeansLaw θ σ) := by
  rw [normalMeansLaw_def]; infer_instance
instance instIsProbabilityMeasureNormalMeansLaw (θ : Euc n) (σ : ℝ) :
    IsProbabilityMeasure (normalMeansLaw θ σ) := by rw [normalMeansLaw_def]; infer_instance

/-- The noise-elevated isotropic normal law $N(\theta, (1 + \alpha)\sigma^2 I_n)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def elevatedNormalLaw (θ : Euc n) (σ α : ℝ) : Measure (Euc n) :=
  multivariateGaussian θ (((1 + α) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
theorem elevatedNormalLaw_def (θ : Euc n) (σ α : ℝ) :
    elevatedNormalLaw θ σ α =
      multivariateGaussian θ (((1 + α) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl
instance instIsGaussianElevatedNormalLaw (θ : Euc n) (σ α : ℝ) :
    IsGaussian (elevatedNormalLaw θ σ α) := by rw [elevatedNormalLaw_def]; infer_instance
instance instIsProbabilityMeasureElevatedNormalLaw (θ : Euc n) (σ α : ℝ) :
    IsProbabilityMeasure (elevatedNormalLaw θ σ α) := by rw [elevatedNormalLaw_def]; infer_instance
@[simp, grind =] theorem elevatedNormalLaw_zero (θ : Euc n) (σ : ℝ) :
    elevatedNormalLaw θ σ 0 = normalMeansLaw θ σ := by simp [elevatedNormalLaw, normalMeansLaw]

/-- When `0 ≤ 1 + α`, the elevated normal law at inflation `α` coincides with the normal means law
at standard deviation `Real.sqrt (1 + α) * σ`. -/
theorem elevatedNormalLaw_eq_normalMeansLaw_sqrt (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ 1 + α) :
    elevatedNormalLaw θ σ α = normalMeansLaw θ (Real.sqrt (1 + α) * σ) := by
  simp only [elevatedNormalLaw, normalMeansLaw, mul_pow, Real.sq_sqrt hα]

end NormalMeansModel

private lemma covMatrix_normalMeansLaw {n : ℕ} (θ : Euc n) (σ : ℝ) :
    TauCeti.covMatrix (normalMeansLaw θ σ) = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  TauCeti.Probability.covMatrix_multivariateGaussian θ (posSemidef_smul_one (sq_nonneg σ))
private lemma covMatrix_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ 1 + α) :
    TauCeti.covMatrix (elevatedNormalLaw θ σ α) =
      ((1 + α) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  TauCeti.Probability.covMatrix_multivariateGaussian θ
    (posSemidef_smul_one (mul_nonneg hα (sq_nonneg σ)))
private lemma integral_id_normalMeansLaw {n : ℕ} (θ : Euc n) (σ : ℝ) :
    ∫ y, y ∂normalMeansLaw θ σ = θ := by rw [normalMeansLaw_def, integral_id_multivariateGaussian]
private lemma integral_id_elevatedNormalLaw {n : ℕ} (θ : Euc n) (σ α : ℝ) :
    ∫ y, y ∂elevatedNormalLaw θ σ α = θ := by
  rw [elevatedNormalLaw_def, integral_id_multivariateGaussian]

section NormalMeansRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- Expected loss $\mathbb{E}[L(\theta, g(Y))]$ of an estimator $g$ under
$Y \sim N(\theta, \sigma^2 I_n)$ for an arbitrary loss function $L$. -/
def generalRisk (L : Euc n → Euc n → ℝ) (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) : ℝ :=
  ∫ y, L θ (g y) ∂normalMeansLaw θ σ
theorem generalRisk_def (L : Euc n → Euc n → ℝ) (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    generalRisk L θ σ g = ∫ y, L θ (g y) ∂normalMeansLaw θ σ := by rfl

/-- Quadratic risk $\mathbb{E}\|\theta - g(Y)\|_2^2$ of $g$ under
$Y \sim N(\theta, \sigma^2 I_n)$. -/
def risk (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) : ℝ := ∫ y, ‖θ - g y‖ ^ 2 ∂normalMeansLaw θ σ
theorem risk_def (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    risk θ σ g = ∫ y, ‖θ - g y‖ ^ 2 ∂normalMeansLaw θ σ := by rfl

/-- Quadratic risk is `generalRisk` specialized to squared Euclidean distance. -/
theorem risk_eq_generalRisk (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    risk θ σ g = generalRisk (fun a b ↦ ‖a - b‖ ^ 2) θ σ g := by rfl

private lemma norm_sub_sq_eq_sum_coord (u v : Euc n) :
    ‖u - v‖ ^ 2 = ∑ i : Fin n, (u i - v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Coordinatewise sum formula for `risk` when `g ∈ L²(normalMeansLaw θ σ)`. -/
theorem risk_eq_sum_coord_sq (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    (hg : MemLp g 2 (normalMeansLaw θ σ)) :
    risk θ σ g = ∑ i : Fin n, ∫ y, (θ i - g y i) ^ 2 ∂normalMeansLaw θ σ := by
  rw [risk_def]; simp_rw [norm_sub_sq_eq_sum_coord]
  exact integral_finsetSum _ fun i _ ↦
    ((memLp_const (θ i)).sub (memLp_coord_of_memLp hg i)).integrable_sq

/-- Noise-elevated quadratic risk $\mathbb{E}\|\theta - g(Y_\alpha)\|_2^2$ under
$Y_\alpha \sim N(\theta, (1 + \alpha)\sigma^2 I_n)$. -/
def elevatedRisk (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  ∫ y, ‖θ - g y‖ ^ 2 ∂elevatedNormalLaw θ σ α
theorem elevatedRisk_def (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    elevatedRisk θ σ α g = ∫ y, ‖θ - g y‖ ^ 2 ∂elevatedNormalLaw θ σ α := by rfl
@[simp, grind =] theorem elevatedRisk_zero (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    elevatedRisk θ σ 0 g = risk θ σ g := by simp [elevatedRisk, risk]

/-- When `0 ≤ 1 + α`, `elevatedRisk` equals `risk` at standard deviation `√(1 + α) * σ`. -/
theorem elevatedRisk_eq_risk_sqrt (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ 1 + α) (g : Euc n → Euc n) :
    elevatedRisk θ σ α g = risk θ (Real.sqrt (1 + α) * σ) g := by
  rw [elevatedRisk_def, risk_def, elevatedNormalLaw_eq_normalMeansLaw_sqrt θ σ hα]

/-- Prediction error decomposition against an independent test draw `Ytilde ~ normalMeansLaw θ σ`.
-/
theorem predictionError_eq_risk_add [IsProbabilityMeasure P] {θ : Euc n} {σ : ℝ}
    {Y Ytilde : Ω → Euc n} {g : Euc n → Euc n} (hindep : IndepFun Y Ytilde P)
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hYtilde : HasLaw Ytilde (normalMeansLaw θ σ) P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (normalMeansLaw θ σ)) :
    ∫ ω, ‖Ytilde ω - g (Y ω)‖ ^ 2 ∂P = risk θ σ g + (n : ℝ) * σ ^ 2 := by
  let Z₁ : Ω → Euc n := fun ω ↦ Ytilde ω - θ; let Z₂ : Ω → Euc n := fun ω ↦ θ - g (Y ω)
  have hYtilde_L2 : MemLp Ytilde 2 P := hYtilde.memLp IsGaussian.memLp_two_id
  have hZ₁ : MemLp Z₁ 2 P := hYtilde_L2.sub (memLp_const θ)
  have hZ₂ : MemLp Z₂ 2 P := (memLp_const θ).sub (hY.memLp_fun_comp hg)
  have hindZ : IndepFun Z₁ Z₂ P :=
    hindep.symm.comp (measurable_id.sub measurable_const) (measurable_const.sub hg_meas)
  have hZ₁_mean : ∫ ω, Z₁ ω ∂P = 0 := by
    rw [integral_sub (hYtilde_L2.integrable one_le_two) (integrable_const θ),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hYtilde, integral_const,
      probReal_univ, one_smul, sub_self]
  have hcross : ∫ ω, ⟪Z₁ ω, Z₂ ω⟫ ∂P = 0 := by
    have h := hindZ.integral_bilin (hZ₁.integrable one_le_two) (hZ₂.integrable one_le_two)
      (innerSL ℝ)
    rw [hZ₁_mean, map_zero] at h; exact h
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪Z₁ ω, Z₂ ω⟫) P :=
    (hindZ.integrable_bilin (hZ₁.integrable one_le_two) (hZ₂.integrable one_le_two)
      (innerSL ℝ)).const_mul 2
  have hZ₁_sq : ∫ ω, ‖Z₁ ω‖ ^ 2 ∂P = (n : ℝ) * σ ^ 2 := by
    have hcomp := hYtilde.integral_comp (f := fun y ↦ ‖y - θ‖ ^ 2)
      ((IsGaussian.memLp_two_id (μ := normalMeansLaw θ σ)).sub
        (memLp_const θ)).norm.integrable_sq.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    rw [hcomp, TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (normalMeansLaw θ σ) IsGaussian.memLp_two_id θ, integral_id_normalMeansLaw, sub_self,
      norm_zero, sq, zero_mul, zero_add, covMatrix_normalMeansLaw, trace_smul_one]
  have hZ₂_sq : ∫ ω, ‖Z₂ ω‖ ^ 2 ∂P = risk θ σ g :=
    hY.integral_comp (f := fun y ↦ ‖θ - g y‖ ^ 2)
      ((memLp_const θ).sub hg).norm.integrable_sq.aestronglyMeasurable
  have hpt (ω : Ω) : ‖Ytilde ω - g (Y ω)‖ ^ 2 = (‖Z₁ ω‖ ^ 2 + 2 * ⟪Z₁ ω, Z₂ ω⟫) + ‖Z₂ ω‖ ^ 2 := by
    rw [show Ytilde ω - g (Y ω) = Z₁ ω + Z₂ ω by simp [Z₁, Z₂], norm_add_sq_real]
  rw [integral_congr_ae (.of_forall hpt), integral_add (f := fun ω ↦ ‖Z₁ ω‖ ^ 2 + 2 * ⟪Z₁ ω, Z₂ ω⟫)
      (hZ₁.norm.integrable_sq.add hcross_int) hZ₂.norm.integrable_sq,
    integral_add hZ₁.norm.integrable_sq hcross_int, integral_const_mul, hZ₁_sq, hcross, hZ₂_sq]
  ring

/-- Effective degrees of freedom $\frac{1}{\sigma^2} \sum_{i=1}^n \mathrm{Cov}(Y_i, g_i(Y))$ under
`normalMeansLaw θ σ`. -/
def degreesOfFreedom (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) : ℝ :=
  (σ ^ 2)⁻¹ * ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ]
theorem degreesOfFreedom_def (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) : degreesOfFreedom θ σ g =
    (σ ^ 2)⁻¹ * ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ] := by rfl

/-- Effective degrees of freedom of $g$ at the inflated noise variance $(1 + \alpha)\sigma^2$. -/
def elevatedDegreesOfFreedom (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  ((1 + α) * σ ^ 2)⁻¹ *
    ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; elevatedNormalLaw θ σ α]
theorem elevatedDegreesOfFreedom_def (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    elevatedDegreesOfFreedom θ σ α g = ((1 + α) * σ ^ 2)⁻¹ *
      ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; elevatedNormalLaw θ σ α] := by rfl
@[simp, grind =] theorem elevatedDegreesOfFreedom_zero (θ : Euc n) (σ : ℝ) (g : Euc n → Euc n) :
    elevatedDegreesOfFreedom θ σ 0 g = degreesOfFreedom θ σ g := by
  simp [elevatedDegreesOfFreedom, degreesOfFreedom]

/-- Efron's covariance (optimism) decomposition for any isotropic random vector `Y` with mean `θ`
and covariance `(σ ^ 2) • 1` (no Gaussianity required). -/
theorem efron_covariance_decomposition_isotropic [IsProbabilityMeasure P] {θ : Euc n} {σ : ℝ}
    {Y : Ω → Euc n} {g : Euc n → Euc n} (hY : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = θ)
    (hcov : TauCeti.covMatrix (P.map Y) = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hg : MemLp (g ∘ Y) 2 P) : ∫ ω, ‖θ - g (Y ω)‖ ^ 2 ∂P = (∫ ω, ‖Y ω - g (Y ω)‖ ^ 2 ∂P) +
      2 * ∑ i : Fin n, cov[fun ω ↦ Y ω i, fun ω ↦ g (Y ω) i; P] - (n : ℝ) * σ ^ 2 := by
  let A : Ω → Euc n := fun ω ↦ Y ω - θ; let B : Ω → Euc n := fun ω ↦ g (Y ω) - θ
  have hA : MemLp A 2 P := hY.sub (memLp_const θ); have hB : MemLp B 2 P := hg.sub (memLp_const θ)
  have hAB : MemLp (fun ω ↦ Y ω - g (Y ω)) 2 P := hY.sub hg
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫) P := by
    refine ((hA.norm.integrable_mul hB.norm).mono'
      (hA.aestronglyMeasurable.inner hB.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)).const_mul 2
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (A ω) (B ω)
  have hA_sq : ∫ ω, ‖A ω‖ ^ 2 ∂P = (n : ℝ) * σ ^ 2 := by
    have hYm := hY.aestronglyMeasurable.aemeasurable
    have hmap : MemLp id 2 (P.map Y) := (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY
    have hm : ∫ y, y ∂(P.map Y) = θ := by
      simpa only [id_eq] using integral_map hYm aestronglyMeasurable_id |>.trans hmean
    calc
      ∫ ω, ‖Y ω - θ‖ ^ 2 ∂P = ∫ y, ‖y - θ‖ ^ 2 ∂(P.map Y) :=
        (integral_map hYm (hmap.sub (memLp_const θ)).norm.integrable_sq.aestronglyMeasurable).symm
      _ = ‖(∫ y, y ∂(P.map Y)) - θ‖ ^ 2 + (TauCeti.covMatrix (P.map Y)).trace :=
        TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hmap θ
      _ = (n : ℝ) * σ ^ 2 := by
        rw [hm, sub_self, norm_zero, sq, zero_mul, zero_add, hcov, trace_smul_one]
  have hinner_cov : ∫ ω, ⟪A ω, B ω⟫ ∂P =
      ∑ i : Fin n, cov[fun ω ↦ Y ω i, fun ω ↦ g (Y ω) i; P] := by
    have hpt_in (ω : Ω) : ⟪A ω, B ω⟫ = ∑ i : Fin n, A ω i * B ω i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hpt_in]
    rw [integral_finsetSum _ fun i _ ↦
      (show Integrable (fun ω ↦ A ω i * B ω i) P from
        (memLp_coord_of_memLp hA i).integrable_mul (memLp_coord_of_memLp hB i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hYi : MemLp (fun ω ↦ Y ω i) 2 P := memLp_coord_of_memLp hY i
    have hgYi : MemLp (fun ω ↦ g (Y ω) i) 2 P := memLp_coord_of_memLp hg i
    have hmean_i : ∫ ω, Y ω i ∂P = θ i := by
      rw [← hmean]
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hY.integrable one_le_two)
    have hcov_shift : cov[fun ω ↦ Y ω i, fun ω ↦ g (Y ω) i; P] =
        cov[fun ω ↦ Y ω i - θ i, fun ω ↦ g (Y ω) i - θ i; P] := by
      rw [← covariance_add_const_left (hYi.integrable one_le_two) (-θ i),
        ← covariance_add_const_right (hgYi.integrable one_le_two) (-θ i)]; rfl
    have hYi_sub : MemLp (fun ω ↦ Y ω i - θ i) 2 P := hYi.sub (memLp_const (θ i))
    have hgYi_sub : MemLp (fun ω ↦ g (Y ω) i - θ i) 2 P := hgYi.sub (memLp_const (θ i))
    rw [hcov_shift, covariance_eq_sub hYi_sub hgYi_sub,
      integral_sub (hYi.integrable one_le_two) (integrable_const (θ i)),
      hmean_i, integral_const, probReal_univ, one_smul, sub_self, zero_mul, sub_zero]; rfl
  have hpt (ω : Ω) : ‖θ - g (Y ω)‖ ^ 2 = (‖Y ω - g (Y ω)‖ ^ 2 + 2 * ⟪A ω, B ω⟫) - ‖A ω‖ ^ 2 := by
    have h1 : θ - g (Y ω) = -B ω := by simp [B]
    have h2 : Y ω - g (Y ω) = A ω - B ω := by simp [A, B]
    have h3 := norm_sub_sq_real (A ω) (B ω)
    rw [h1, norm_neg, h2, h3]; ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_sub (f := fun ω ↦ ‖Y ω - g (Y ω)‖ ^ 2 + 2 * ⟪A ω, B ω⟫)
      (hAB.norm.integrable_sq.add hinner_int) hA.norm.integrable_sq,
    integral_add hAB.norm.integrable_sq hinner_int, integral_const_mul, hinner_cov, hA_sq]

/-- Efron's covariance decomposition under the Gaussian normal means model `normalMeansLaw θ σ`. -/
theorem efron_covariance_decomposition (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    (hg : MemLp g 2 (normalMeansLaw θ σ)) :
    risk θ σ g =
      (∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ) +
        2 * ∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ] -
        (n : ℝ) * σ ^ 2 := by
  have h := efron_covariance_decomposition_isotropic (P := normalMeansLaw θ σ) (Y := id)
    IsGaussian.memLp_two_id (integral_id_normalMeansLaw θ σ)
    (by rw [Measure.map_id]; exact covMatrix_normalMeansLaw θ σ) hg
  simpa only [risk_def, id_eq, Function.comp_id] using h

/-- Efron's covariance decomposition under `normalMeansLaw θ σ` expressed via
`degreesOfFreedom θ σ g` when `σ ≠ 0`. -/
theorem efron_covariance_decomposition_df (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0) {g : Euc n → Euc n}
    (hg : MemLp g 2 (normalMeansLaw θ σ)) :
    risk θ σ g =
      (∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ) +
        2 * σ ^ 2 * degreesOfFreedom θ σ g - (n : ℝ) * σ ^ 2 := by
  rw [efron_covariance_decomposition θ σ hg, degreesOfFreedom_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]

/-- Efron's covariance decomposition at elevated noise level `(1 + α) * σ ^ 2` expressed via
`elevatedDegreesOfFreedom θ σ α g` when `0 < 1 + α` and `σ ≠ 0`. -/
theorem efron_covariance_decomposition_elevated (θ : Euc n) {σ α : ℝ}
    (hα : 0 < 1 + α) (hσ : σ ≠ 0) {g : Euc n → Euc n}
    (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    elevatedRisk θ σ α g =
      (∫ y, ‖y - g y‖ ^ 2 ∂elevatedNormalLaw θ σ α) +
        2 * σ ^ 2 * (1 + α) * elevatedDegreesOfFreedom θ σ α g -
        (n : ℝ) * σ ^ 2 * (1 + α) := by
  have hlaw := elevatedNormalLaw_eq_normalMeansLaw_sqrt θ σ hα.le
  have hg' : MemLp g 2 (normalMeansLaw θ (Real.sqrt (1 + α) * σ)) := hlaw ▸ hg
  rw [elevatedRisk_eq_risk_sqrt θ σ hα.le g, efron_covariance_decomposition θ _ hg',
    ← hlaw, mul_pow, Real.sq_sqrt hα.le, elevatedDegreesOfFreedom_def]
  have hden : (1 + α) * σ ^ 2 ≠ 0 := mul_ne_zero hα.ne' (pow_ne_zero 2 hσ)
  field_simp [hden]

end NormalMeansRisk

/-! ### 2. Bootstrap draws, risk estimators, and degrees-of-freedom estimators -/

section Estimators

variable {Ω : Type*} {n B : ℕ}

/-- Parametric bootstrap draw $Y^{*b} = Y + \sqrt{\alpha}\,\omega^b$. -/
@[expose] def bootstrapDraw (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (b : Fin B)
    (x : Ω) : Euc n :=
  Y x + Real.sqrt α • ω b x
theorem bootstrapDraw_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (b : Fin B) :
    bootstrapDraw α Y ω b = fun x ↦ Y x + Real.sqrt α • ω b x := by rfl
@[simp, grind =] theorem bootstrapDraw_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (b : Fin B) (x : Ω) : bootstrapDraw α Y ω b x = Y x + Real.sqrt α • ω b x := by rfl

/-- Coupled bootstrap test draw $Y^{\dagger b} = Y - (\sqrt{\alpha})^{-1} \omega^b$. -/
@[expose] def coupledDraw (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (b : Fin B)
    (x : Ω) : Euc n :=
  Y x - (Real.sqrt α)⁻¹ • ω b x
theorem coupledDraw_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (b : Fin B) :
    coupledDraw α Y ω b = fun x ↦ Y x - (Real.sqrt α)⁻¹ • ω b x := by rfl
@[simp, grind =] theorem coupledDraw_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (b : Fin B) (x : Ω) : coupledDraw α Y ω b x = Y x - (Real.sqrt α)⁻¹ • ω b x := by rfl

/-- Empirical mean $\bar{Y}_i^* = \frac{1}{B} \sum_{b=1}^B Y_i^{*b}$ of coordinate $i$. -/
@[expose] def bootstrapMeanCoord (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (i : Fin n)
    (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, bootstrapDraw α Y ω b x i
theorem bootstrapMeanCoord_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (i : Fin n) :
    bootstrapMeanCoord α Y ω i = fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, bootstrapDraw α Y ω b x i := by
      rfl
@[simp, grind =] theorem bootstrapMeanCoord_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (i : Fin n) (x : Ω) :
    bootstrapMeanCoord α Y ω i x = (B : ℝ)⁻¹ * ∑ b : Fin B, bootstrapDraw α Y ω b x i := by rfl

/-- Empirical bootstrap covariance $\widehat{\mathrm{Cov}}_i^* = \frac{1}{B-1} \sum_{b=1}^B
(Y_i^{*b} - \bar{Y}_i^*)\, g_i(Y^{*b})$ at coordinate $i$. -/
@[expose] def bootstrapSampleCov (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) : ℝ :=
  ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
    (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) * g (bootstrapDraw α Y ω b x) i
theorem bootstrapSampleCov_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) : bootstrapSampleCov α Y ω g i = fun x ↦
      ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
        (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) *
          g (bootstrapDraw α Y ω b x) i := by rfl
@[simp, grind =] theorem bootstrapSampleCov_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) : bootstrapSampleCov α Y ω g i x =
      ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
        (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) *
          g (bootstrapDraw α Y ω b x) i := by rfl

/-- Breiman's noise covariance estimator $\frac{1}{B-1} \sum_{b=1}^B (Y_i^{*b} - Y_i) g_i(Y^{*b})$.
-/
def breimanSampleCov (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) : ℝ :=
  ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (bootstrapDraw α Y ω b x i - Y x i) * g (bootstrapDraw α Y ω b x) i
theorem breimanSampleCov_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) : breimanSampleCov α Y ω g i = fun x ↦ ((B : ℝ) - 1)⁻¹ *
      ∑ b : Fin B, (bootstrapDraw α Y ω b x i - Y x i) * g (bootstrapDraw α Y ω b x) i := by rfl
@[simp, grind =] theorem breimanSampleCov_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (i : Fin n) (x : Ω) : breimanSampleCov α Y ω g i x = ((B : ℝ) - 1)⁻¹ *
      ∑ b : Fin B, (bootstrapDraw α Y ω b x i - Y x i) * g (bootstrapDraw α Y ω b x) i := by rfl

/-- Ye's empirical bootstrap variance $(s_i^*)^2 = \frac{1}{B-1} \sum_{b=1}^B
(Y_i^{*b} - \bar{Y}_i^*)^2$. -/
def yeSampleVar (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (i : Fin n) (x : Ω) : ℝ :=
  ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) ^ 2
theorem yeSampleVar_def (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (i : Fin n) :
    yeSampleVar α Y ω i = fun x ↦ ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
      (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) ^ 2 := by rfl
@[simp, grind =] theorem yeSampleVar_apply (α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (i : Fin n) (x : Ω) : yeSampleVar α Y ω i x = ((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
      (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) ^ 2 := by rfl

/-- Efron's parametric bootstrap risk estimator
$\|Y - g(Y)\|_2^2 + 2 \sum_{i=1}^n \widehat{\mathrm{Cov}}_i^* - n\sigma^2$. -/
def efronEstimator (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    ℝ := ‖Y x - g (Y x)‖ ^ 2 + 2 * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2
theorem efronEstimator_def (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    efronEstimator σ α Y ω g = fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
      2 * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2 := by rfl
@[simp, grind =] theorem efronEstimator_apply (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) : efronEstimator σ α Y ω g x = ‖Y x - g (Y x)‖ ^ 2 +
      2 * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2 := by rfl

/-- The Breiman–Ye (BY) parametric bootstrap risk estimator
$\|Y - g(Y)\|_2^2 + \frac{2}{\alpha} \sum_{i=1}^n \widehat{\mathrm{Cov}}_i^* - n\sigma^2$. -/
def byEstimator (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) : ℝ :=
  ‖Y x - g (Y x)‖ ^ 2 + (2 / α) * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2
theorem byEstimator_def (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    byEstimator σ α Y ω g = fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
      (2 / α) * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2 := by rfl
@[simp, grind =] theorem byEstimator_apply (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) : byEstimator σ α Y ω g x = ‖Y x - g (Y x)‖ ^ 2 +
      (2 / α) * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x - (n : ℝ) * σ ^ 2 := by rfl

/-- The coupled bootstrap (CB) risk estimator
$\frac{1}{B} \sum_{b=1}^B (\|Y^{\dagger b} - g(Y^{*b})\|_2^2 - \|\omega^b\|_2^2 / \alpha) -
n\sigma^2$. -/
@[expose] def cbEstimator (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n)
    (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * (∑ b : Fin B,
    (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α)) - (n : ℝ) * σ ^ 2
theorem cbEstimator_def (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    cbEstimator σ α Y ω g = fun x ↦ (B : ℝ)⁻¹ * (∑ b : Fin B,
      (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α)) -
      (n : ℝ) * σ ^ 2 := by rfl
@[simp, grind =] theorem cbEstimator_apply (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) : cbEstimator σ α Y ω g x = (B : ℝ)⁻¹ * (∑ b : Fin B,
      (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α)) -
      (n : ℝ) * σ ^ 2 := by rfl

/-- The coupled bootstrap degrees-of-freedom estimator targeting `elevatedDegreesOfFreedom`. -/
def cbDfEstimator (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    ℝ := (cbEstimator σ α Y ω g x -
    (B : ℝ)⁻¹ * (∑ b : Fin B, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) +
    (n : ℝ) * σ ^ 2 * (1 + α)) / (2 * σ ^ 2 * (1 + α))
theorem cbDfEstimator_def (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    cbDfEstimator σ α Y ω g = fun x ↦ (cbEstimator σ α Y ω g x -
      (B : ℝ)⁻¹ * (∑ b : Fin B, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) +
      (n : ℝ) * σ ^ 2 * (1 + α)) / (2 * σ ^ 2 * (1 + α)) := by rfl
@[simp, grind =] theorem cbDfEstimator_apply (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) : cbDfEstimator σ α Y ω g x = (cbEstimator σ α Y ω g x -
      (B : ℝ)⁻¹ * (∑ b : Fin B, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) +
      (n : ℝ) * σ ^ 2 * (1 + α)) / (2 * σ ^ 2 * (1 + α)) := by rfl

/-- The Breiman–Ye degrees-of-freedom estimator
$\frac{1}{\sigma^2 \alpha} \sum_{i=1}^n \widehat{\mathrm{Cov}}_i^*$. -/
def byDfEstimator (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    ℝ := (σ ^ 2 * α)⁻¹ * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x
theorem byDfEstimator_def (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    byDfEstimator σ α Y ω g = fun x ↦
      (σ ^ 2 * α)⁻¹ * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x := by rfl
@[simp, grind =] theorem byDfEstimator_apply (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) :
    byDfEstimator σ α Y ω g x = (σ ^ 2 * α)⁻¹ * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x := by
      rfl

end Estimators

/-! ### 3. Canonical coupled-bootstrap probability space -/

section CanonicalSpace

/-- Concrete product sample space `ℝ^n × (Fin B → ℝ^n)` for `(Y, ω)`. -/
abbrev CanonicalSpace (n B : ℕ) : Type := Euc n × (Fin B → Euc n)

/-- Product law $N(\theta, \sigma^2 I_n) \otimes \bigotimes_{b=1}^B N(0, \sigma^2 I_n)$ on
`CanonicalSpace n B`. -/
@[expose] def canonicalMeasure {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    Measure (CanonicalSpace n B) :=
  (normalMeansLaw θ σ).prod (Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ)
theorem canonicalMeasure_def {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    canonicalMeasure θ σ B =
      (normalMeansLaw θ σ).prod (Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ) := by rfl
instance instIsProbabilityMeasureCanonicalMeasure {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    IsProbabilityMeasure (canonicalMeasure θ σ B) := by rw [canonicalMeasure_def]; infer_instance

/-- First-coordinate observation variable `Y(y, z) = y` on `CanonicalSpace n B`. -/
@[expose] def canonicalY {n B : ℕ} (p : CanonicalSpace n B) : Euc n := p.1
theorem canonicalY_def {n B : ℕ} : canonicalY (n := n) (B := B) = Prod.fst := by rfl
@[simp, grind =] theorem canonicalY_apply {n B : ℕ} (p : CanonicalSpace n B) :
    canonicalY p = p.1 := by rfl

/-- `b`-th auxiliary noise vector `ω^b(y, z) = z b` on `CanonicalSpace n B`. -/
@[expose] def canonicalNoise {n B : ℕ} (b : Fin B) (p : CanonicalSpace n B) : Euc n := p.2 b
theorem canonicalNoise_def {n B : ℕ} (b : Fin B) : canonicalNoise (n := n) b = fun p ↦ p.2 b := by
  rfl
@[simp, grind =] theorem canonicalNoise_apply {n B : ℕ} (b : Fin B) (p : CanonicalSpace n B) :
    canonicalNoise b p = p.2 b := by rfl

/-- On `CanonicalSpace n B`, `canonicalY` has law `normalMeansLaw θ σ`. -/
theorem hasLaw_canonicalY {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    HasLaw (canonicalY (n := n) (B := B)) (normalMeansLaw θ σ) (canonicalMeasure θ σ B) := by
  rw [canonicalMeasure_def, canonicalY_def]; exact MeasureTheory.measurePreserving_fst.hasLaw

/-- On `CanonicalSpace n B`, each `canonicalNoise b` has law `normalMeansLaw 0 σ`. -/
theorem hasLaw_canonicalNoise {n : ℕ} (θ : Euc n) (σ : ℝ) {B : ℕ} (b : Fin B) :
    HasLaw (canonicalNoise (n := n) b) (normalMeansLaw 0 σ) (canonicalMeasure θ σ B) := by
  rw [canonicalMeasure_def]
  exact ((MeasureTheory.measurePreserving_eval (fun _ : Fin B ↦ normalMeansLaw (n := n) 0 σ) b).comp
    MeasureTheory.measurePreserving_snd).hasLaw

/-- `canonicalY` is independent of the full noise tuple `p ↦ (fun b ↦ canonicalNoise b p)`. -/
theorem indepFun_canonicalY_canonicalNoise_pi {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    IndepFun (canonicalY (n := n) (B := B)) (fun p b ↦ canonicalNoise b p)
      (canonicalMeasure θ σ B) := by
  rw [canonicalMeasure_def, canonicalY_def]; exact indepFun_prod measurable_id measurable_id

/-- `canonicalY` is independent of each individual noise draw `canonicalNoise b`. -/
theorem indepFun_canonicalY_canonicalNoise {n : ℕ} (θ : Euc n) (σ : ℝ) {B : ℕ} (b : Fin B) :
    IndepFun (canonicalY (n := n) (B := B)) (canonicalNoise b) (canonicalMeasure θ σ B) :=
  (indepFun_canonicalY_canonicalNoise_pi θ σ B).comp measurable_id (measurable_pi_apply b)

/-- The `B` auxiliary noise draws `canonicalNoise` are mutually independent. -/
theorem iIndepFun_canonicalNoise {n : ℕ} (θ : Euc n) (σ : ℝ) (B : ℕ) :
    iIndepFun (canonicalNoise (n := n) (B := B)) (canonicalMeasure θ σ B) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b ↦ (hasLaw_canonicalNoise θ σ b).aemeasurable]
  have hsnd : (fun (x : CanonicalSpace n B) (i : Fin B) ↦ canonicalNoise i x) = Prod.snd := rfl
  rw [hsnd, canonicalMeasure_def, MeasureTheory.measurePreserving_snd.map_eq]
  congr 1; ext b : 1; exact ((hasLaw_canonicalNoise θ σ b).map_eq).symm

/-- Joint-law pushforward bridge from any probability space `(Ω, P)` to `canonicalMeasure θ σ B`. -/
theorem hasLaw_prod_canonicalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ : ℝ} {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P) :
    HasLaw (fun x ↦ (Y x, fun b ↦ ω b x)) (canonicalMeasure θ σ B) P := by
  have hW_meas : AEMeasurable (fun x b ↦ ω b x) P :=
    AEMeasurable.of_eval fun b ↦ (hω b).aemeasurable
  have hW_map : P.map (fun x b ↦ ω b x) = Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ := by
    rw [hω_indep.map_fun_eq_pi_map fun b ↦ (hω b).aemeasurable]
    congr 1; ext b : 1; exact (hω b).map_eq
  refine ⟨hY.aemeasurable.prodMk hW_meas, ?_⟩
  rw [hYω.map_prod_eq_prod_map_map hY.aemeasurable hW_meas, hY.map_eq, hW_map, canonicalMeasure_def]

end CanonicalSpace

/-! ### 4. Bootstrap covariance decomposition and linear smoother identities -/

private lemma hasLaw_add_smul_normalMeans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {θ : Euc n} {σ c : ℝ} {Y Z : Ω → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hZ : HasLaw Z (normalMeansLaw 0 σ) P)
    (hind : IndepFun Y Z P) :
    HasLaw (fun x ↦ Y x + c • Z x)
      (multivariateGaussian θ (((1 + c ^ 2) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  have hcZ : HasLaw (fun x ↦ c • Z x)
      (multivariateGaussian 0 ((c ^ 2 * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Euc n) (Matrix.PosSemidef.one.smul (sq_nonneg σ)) 0 c
    simp only [zero_add, smul_zero, smul_smul] at hmap
    refine ⟨(measurable_const_smul c).comp_aemeasurable hZ.aemeasurable, ?_⟩
    change Measure.map ((fun z ↦ c • z) ∘ Z) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_smul c).aemeasurable
      hZ.aemeasurable, hZ.map_eq, normalMeansLaw_def, hmap]
  have hadd := (hind.comp measurable_id (measurable_const_smul c)).hasLaw_fun_add hY hcZ
  rw [normalMeansLaw_def,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian θ 0
      (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      (Matrix.PosSemidef.one.smul (mul_nonneg (sq_nonneg c) (sq_nonneg σ))),
    add_zero, ← add_smul, show σ ^ 2 + c ^ 2 * σ ^ 2 = (1 + c ^ 2) * σ ^ 2 by ring] at hadd
  exact hadd

section BootstrapCovarianceAndLinear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n B : ℕ}

private lemma hasLaw_prod_bootstrap (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    HasLaw (fun p : Euc n × Euc n ↦ p.1 + Real.sqrt α • p.2) (elevatedNormalLaw θ σ α)
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) := by
  simpa only [elevatedNormalLaw_def, Real.sq_sqrt hα] using
    hasLaw_add_smul_normalMeans (P := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ))
      MeasureTheory.measurePreserving_fst.hasLaw MeasureTheory.measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) (c := Real.sqrt α)

/-- First piece $A_\alpha = \sum_{i=1}^n \mathbb{E}[\mathrm{Cov}(Y_i^*, g_i(Y^*) \mid Y)]$ of the
elevated bootstrap covariance under the law of total covariance. -/
def optimismPartA (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  ∑ i : Fin n, ∫ y, cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
    fun z ↦ g (y + Real.sqrt α • z) i; normalMeansLaw 0 σ] ∂normalMeansLaw θ σ
theorem optimismPartA_def (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    optimismPartA θ σ α g = ∑ i : Fin n, ∫ y,
      cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
        fun z ↦ g (y + Real.sqrt α • z) i; normalMeansLaw 0 σ] ∂normalMeansLaw θ σ := by rfl

/-- Second piece $B_\alpha = \sum_{i=1}^n \mathrm{Cov}(Y_i, g_i(Y + \sqrt{\alpha}\,\omega))$ of the
elevated bootstrap covariance on
$(Y, \omega) \sim N(\theta, \sigma^2 I_n) \otimes N(0, \sigma^2 I_n)$. -/
def optimismPartB (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) : ℝ :=
  ∑ i : Fin n, cov[fun p : Euc n × Euc n ↦ p.1 i,
    fun p ↦ g (p.1 + Real.sqrt α • p.2) i; (normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)]
theorem optimismPartB_def (θ : Euc n) (σ α : ℝ) (g : Euc n → Euc n) :
    optimismPartB θ σ α g = ∑ i : Fin n,
      cov[fun p : Euc n × Euc n ↦ p.1 i, fun p ↦ g (p.1 + Real.sqrt α • p.2) i;
        (normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)] := by rfl

/-- Representation of `optimismPartB` on any probability space carrying independent
`Y ~ normalMeansLaw θ σ` and `ω₀ ~ normalMeansLaw 0 σ`. -/
theorem optimismPartB_eq_of_hasLaw [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    {Y ω₀ : Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω₀ : HasLaw ω₀ (normalMeansLaw 0 σ) P)
    (hind : IndepFun Y ω₀ P) (hg_meas : Measurable g) :
    optimismPartB θ σ α g =
      ∑ i : Fin n, cov[fun x ↦ Y x i, fun x ↦ g (Y x + Real.sqrt α • ω₀ x) i; P] := by
  have hprod : P.map (fun x ↦ (Y x, ω₀ x)) =
      (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ) := by
    rw [hind.map_prod_eq_prod_map_map hY.aemeasurable hω₀.aemeasurable, hY.map_eq, hω₀.map_eq]
  rw [optimismPartB_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf1 : Measurable (fun p : Euc n × Euc n ↦ p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst
  have hf2 : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  rw [← hprod, covariance_map hf1.aestronglyMeasurable hf2.aestronglyMeasurable
    (hY.aemeasurable.prodMk hω₀.aemeasurable)]; rfl

/-- Equivalence of `optimismPartB` with the covariance between `Y_i` and the conditional mean
`y ↦ ∫ z, g (y + √α • z) i ∂normalMeansLaw 0 σ`. -/
theorem optimismPartB_eq_cov_condMean (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    optimismPartB θ σ α g = ∑ i : Fin n, cov[fun y : Euc n ↦ y i,
      fun y ↦ ∫ z, g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ; normalMeansLaw θ σ] := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hfst : HasLaw Prod.fst (normalMeansLaw θ σ) Q := MeasureTheory.measurePreserving_fst.hasLaw
  have hgQ := (hasLaw_prod_bootstrap θ σ hα).memLp_fun_comp hg
  rw [optimismPartB_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp1 := memLp_coord_of_memLp (hfst.memLp IsGaussian.memLp_two_id) i
  have hgiQ := memLp_coord_of_memLp hgQ i
  let m : Euc n → ℝ := fun y ↦ ∫ z, g (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ
  have hgi_meas : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  have hm_L2 : MemLp m 2 (normalMeansLaw θ σ) := by
    have hm_sm : StronglyMeasurable m := hgi_meas.stronglyMeasurable.integral_prod_right'
    rw [memLp_two_iff_integrable_sq hm_sm.aestronglyMeasurable]
    refine hgiQ.integrable_sq.integral_prod_left.mono' (hm_sm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hgiQ.integrable_sq.prod_right_ae] with y hy2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hmem : MemLp (fun z ↦ g (y + Real.sqrt α • z) i) 2 (normalMeansLaw 0 σ) :=
      (memLp_two_iff_integrable_sq
        (hgi_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hy2
    have hvar := variance_nonneg (fun z ↦ g (y + Real.sqrt α • z) i) (normalMeansLaw 0 σ)
    rw [variance_eq_sub hmem] at hvar
    simpa [Pi.pow_apply, m] using sub_nonneg.1 hvar
  have hy_L2 : MemLp (fun y : Euc n ↦ y i) 2 (normalMeansLaw θ σ) :=
    memLp_coord_of_memLp IsGaussian.memLp_two_id i
  rw [covariance_eq_sub hp1 hgiQ, covariance_eq_sub hy_L2 hm_L2,
    integral_prod _ (hp1.integrable_mul hgiQ),
    integral_prod _ (hp1.integrable one_le_two), integral_prod _ (hgiQ.integrable one_le_two)]
  simp only [Pi.mul_apply, integral_const_mul, integral_const, probReal_univ, one_smul]; rfl

/-- Law-of-total-covariance decomposition of the elevated bootstrap covariance: for `0 ≤ α` and
measurable `g ∈ L²(elevatedNormalLaw θ σ α)`, the coordinate covariance sum under
`elevatedNormalLaw θ σ α` splits into `optimismPartA θ σ α g + optimismPartB θ σ α g`. -/
theorem sum_cov_bootstrap_eq_add (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    (∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; elevatedNormalLaw θ σ α]) =
      optimismPartA θ σ α g + optimismPartB θ σ α g := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hYstar := hasLaw_prod_bootstrap θ σ hα
  have hgQ := hYstar.memLp_fun_comp hg
  have hp1_vec : MemLp (Prod.fst : Euc n × Euc n → _) 2 Q :=
    MeasureTheory.measurePreserving_fst.hasLaw.memLp IsGaussian.memLp_two_id
  have hp2_vec : MemLp (Prod.snd : Euc n × Euc n → _) 2 Q :=
    MeasureTheory.measurePreserving_snd.hasLaw.memLp IsGaussian.memLp_two_id
  rw [optimismPartA_def, optimismPartB_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp1 := memLp_coord_of_memLp hp1_vec i
  have hp2 := (memLp_coord_of_memLp hp2_vec i).const_mul (Real.sqrt α)
  have hgiQ := memLp_coord_of_memLp hgQ i
  have hmap_cov : cov[fun y : Euc n ↦ y i, fun y ↦ g y i; elevatedNormalLaw θ σ α] =
      cov[fun p ↦ p.1 i + Real.sqrt α * p.2 i, fun p ↦ g (p.1 + Real.sqrt α • p.2) i; Q] := by
    rw [← hYstar.map_eq]
    exact covariance_map (X := fun y : Euc n ↦ y i) (Y := fun y : Euc n ↦ g y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hg_meas).aestronglyMeasurable
      hYstar.aemeasurable
  rw [hmap_cov, show (fun p : Euc n × Euc n ↦ p.1 i + Real.sqrt α * p.2 i) =
      (fun p ↦ p.1 i) + (fun p ↦ Real.sqrt α * p.2 i) from rfl,
    covariance_add_left hp1 hp2 hgiQ, add_comm]
  congr 1
  have hp2_mean : ∫ p, Real.sqrt α * p.2 i ∂Q = 0 := by
    rw [integral_const_mul,
      integral_prod _ ((memLp_coord_of_memLp hp2_vec i).integrable one_le_two)]
    simp [normalMeansLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian]
  rw [covariance_eq_sub hp2 hgiQ, hp2_mean, zero_mul, sub_zero,
    integral_prod _ (hp2.integrable_mul hgiQ)]
  have hgi_meas : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  refine integral_congr_ae ?_
  filter_upwards [hgiQ.integrable_sq.prod_right_ae] with y hy2
  have hmem_z : MemLp (fun z ↦ g (y + Real.sqrt α • z) i) 2 (normalMeansLaw 0 σ) :=
    (memLp_two_iff_integrable_sq
      (hgi_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hy2
  have hz_L2 : MemLp (fun z : Euc n ↦ Real.sqrt α * z i) 2 (normalMeansLaw 0 σ) :=
    (memLp_coord_of_memLp (IsGaussian.memLp_two_id (μ := normalMeansLaw 0 σ)) i).const_mul _
  have hz_mean : ∫ z : Euc n, Real.sqrt α * z i ∂normalMeansLaw 0 σ = 0 := by
    rw [integral_const_mul, normalMeansLaw_def,
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply, mul_zero]
  rw [covariance_const_add_left (hz_L2.integrable one_le_two) (y i),
    covariance_eq_sub hz_L2 hmem_z, hz_mean, zero_mul, sub_zero]
  simp only [Pi.mul_apply]

private lemma integral_sampleCov_pi {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {B : ℕ} (hB : 2 ≤ B) {u v : E → ℝ}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ∫ z : Fin B → E, (((B : ℝ) - 1)⁻¹ * ∑ b : Fin B,
        (u (z b) - (B : ℝ)⁻¹ * ∑ c : Fin B, u (z c)) * v (z b))
      ∂(Measure.pi fun _ : Fin B ↦ ν) = cov[u, v; ν] := by
  let μB := Measure.pi fun _ : Fin B ↦ ν
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB1 : (B : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have heval (b : Fin B) : HasLaw (Function.eval b) ν μB :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin B ↦ ν) b).hasLaw
  have hu_b (b : Fin B) : MemLp (fun z : Fin B → E ↦ u (z b)) 2 μB := (heval b).memLp_fun_comp hu
  have hv_b (b : Fin B) : MemLp (fun z : Fin B → E ↦ v (z b)) 2 μB := (heval b).memLp_fun_comp hv
  have hind_pi : iIndepFun (fun (b : Fin B) (z : Fin B → E) ↦ z b) μB :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmean_b : MemLp (fun z : Fin B → E ↦ (B : ℝ)⁻¹ * ∑ c : Fin B, u (z c)) 2 μB :=
    (memLp_finsetSum Finset.univ fun c _ ↦ hu_b c).const_mul (B : ℝ)⁻¹
  have hprod_int (b : Fin B) :
      Integrable (fun z : Fin B → E ↦ (u (z b) - (B : ℝ)⁻¹ * ∑ c : Fin B, u (z c)) * v (z b)) μB :=
    ((hu_b b).sub hmean_b).integrable_mul (hv_b b)
  rw [integral_const_mul, integral_finsetSum _ fun b _ ↦ hprod_int b]
  have hterm (b : Fin B) :
      ∫ z : Fin B → E, (u (z b) - (B : ℝ)⁻¹ * ∑ c : Fin B, u (z c)) * v (z b) ∂μB =
        (((B : ℝ) - 1) / (B : ℝ)) * cov[u, v; ν] := by
    have hpt (z : Fin B → E) :
        (u (z b) - (B : ℝ)⁻¹ * ∑ c : Fin B, u (z c)) * v (z b) =
          (1 - (B : ℝ)⁻¹) * (u (z b) * v (z b)) -
            (B : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase b, u (z c) * v (z b) := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ u (z c)) (Finset.mem_univ b),
        ← Finset.sum_mul]; ring
    have hdiag_int : Integrable (fun z : Fin B → E ↦ (1 - (B : ℝ)⁻¹) * (u (z b) * v (z b))) μB :=
      ((hu_b b).integrable_mul (hv_b b)).const_mul _
    have hoff_int : Integrable
        (fun z : Fin B → E ↦ (B : ℝ)⁻¹ * ∑ c ∈ Finset.univ.erase b, u (z c) * v (z b)) μB :=
      (integrable_finsetSum _ fun c _ ↦
        (show Integrable (fun z : Fin B → E ↦ u (z c) * v (z b)) μB from
          (hu_b c).integrable_mul (hv_b b))).const_mul _
    have hoff (c : Fin B) (hc : c ∈ Finset.univ.erase b) :
        ∫ z : Fin B → E, u (z c) * v (z b) ∂μB = (∫ w, u w ∂ν) * (∫ w, v w ∂ν) := by
      have hc_eq : ∫ z : Fin B → E, u (z c) ∂μB = ∫ w, u w ∂ν :=
        (heval c).integral_comp hu.aestronglyMeasurable
      have hb_eq : ∫ z : Fin B → E, v (z b) ∂μB = ∫ w, v w ∂ν :=
        (heval b).integral_comp hv.aestronglyMeasurable
      rw [(hind_pi.indepFun (Finset.ne_of_mem_erase hc)).integral_fun_comp_mul_comp
          (measurable_pi_apply c).aemeasurable (measurable_pi_apply b).aemeasurable
          (by rw [(heval c).map_eq]; exact hu.aestronglyMeasurable)
          (by rw [(heval b).map_eq]; exact hv.aestronglyMeasurable), hc_eq, hb_eq]
    have hcard : ((Finset.univ.erase b).card : ℝ) = (B : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hdiag_eq : ∫ z : Fin B → E, u (z b) * v (z b) ∂μB = ∫ w, (u * v) w ∂ν :=
      (heval b).integral_comp (f := u * v) (hu.integrable_mul hv).aestronglyMeasurable
    rw [integral_congr_ae (.of_forall hpt), integral_sub hdiag_int hoff_int,
      integral_const_mul, integral_const_mul, hdiag_eq,
      integral_finsetSum _ fun c _ ↦
        (show Integrable (fun z : Fin B → E ↦ u (z c) * v (z b)) μB from
          (hu_b c).integrable_mul (hv_b b)),
      Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul, hcard, covariance_eq_sub hu hv]
    field_simp [hB0]
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hB0, hB1]

private lemma measurable_bootstrapSampleCov_canonical (α : ℝ) {g : Euc n → Euc n}
    (hg_meas : Measurable g) (i : Fin n) :
    Measurable (bootstrapSampleCov α (canonicalY (n := n) (B := B)) canonicalNoise g i) := by
  simp only [bootstrapSampleCov_def, bootstrapMeanCoord_def, bootstrapDraw_def,
    canonicalY_def, canonicalNoise_def]
  refine Measurable.const_mul (Finset.measurable_sum _ fun b _ ↦ ?_) _
  have hdraw (c : Fin B) : Measurable (fun p : CanonicalSpace n B ↦ p.1 + Real.sqrt α • p.2 c) :=
    measurable_fst.add
      ((measurable_const_smul _).comp ((measurable_pi_apply c).comp measurable_snd))
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hdraw b)).sub
    ((Finset.measurable_sum _ fun c _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hdraw c)).const_mul _)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hg_meas.comp (hdraw b)))

private lemma integrable_bootstrapSampleCov_canonical {θ : Euc n} {σ α : ℝ} (hα : 0 ≤ α)
    {g : Euc n → Euc n} (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) (i : Fin n) :
    Integrable (bootstrapSampleCov α (canonicalY (n := n) (B := B)) canonicalNoise g i)
      (canonicalMeasure θ σ B) := by
  have hYb (b : Fin B) : HasLaw (bootstrapDraw α canonicalY canonicalNoise b)
      (elevatedNormalLaw θ σ α) (canonicalMeasure θ σ B) := by
    simpa only [bootstrapDraw_def, elevatedNormalLaw_def, Real.sq_sqrt hα] using
      hasLaw_add_smul_normalMeans (hasLaw_canonicalY θ σ B)
        (hasLaw_canonicalNoise θ σ b) (indepFun_canonicalY_canonicalNoise θ σ b) (c := Real.sqrt α)
  have hu_b (b : Fin B) := memLp_coord_of_memLp ((hYb b).memLp IsGaussian.memLp_two_id) i
  have hv_b (b : Fin B) := memLp_coord_of_memLp ((hYb b).memLp_fun_comp hg) i
  have hmean := (memLp_finsetSum Finset.univ fun c _ ↦ hu_b c).const_mul (B : ℝ)⁻¹
  exact (integrable_finsetSum _ fun b _ ↦ ((hu_b b).sub hmean).integrable_mul (hv_b b)).const_mul _

private lemma eval_bootstrapSampleCov_ae {θ : Euc n} {σ α : ℝ} (hB : 2 ≤ B) (hα : 0 ≤ α)
    {g : Euc n → Euc n} (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α))
    (i : Fin n) : ∀ᵐ y ∂normalMeansLaw θ σ, (∫ z : Fin B → Euc n,
      bootstrapSampleCov α (canonicalY (n := n) (B := B)) canonicalNoise g i (y, z)
        ∂Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ) =
      cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
        fun z ↦ g (y + Real.sqrt α • z) i; normalMeansLaw 0 σ] := by
  filter_upwards [(memLp_coord_of_memLp
      ((hasLaw_prod_bootstrap θ σ hα).memLp_fun_comp hg) i).integrable_sq.prod_right_ae] with y hgy
  have hgi_meas : Measurable (fun z : Euc n ↦ g (y + Real.sqrt α • z) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hg_meas.comp (measurable_const.add (measurable_const_smul _)))
  exact integral_sampleCov_pi hB
    ((memLp_const (y i)).add ((memLp_coord_of_memLp IsGaussian.memLp_two_id i).const_mul _))
    ((memLp_two_iff_integrable_sq hgi_meas.aestronglyMeasurable).2 hgy)

/-- Conditional unbiasedness of `bootstrapSampleCov`: conditioning on the observation σ-algebra
`MeasurableSpace.comap Y inferInstance`, `bootstrapSampleCov α Y ω g i` equals almost everywhere
the conditional bootstrap covariance given `Y`. -/
theorem condExp_bootstrapSampleCov_ae_eq [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 2 ≤ B) (hα : 0 ≤ α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) (i : Fin n) :
    P[bootstrapSampleCov α Y ω g i | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦ cov[fun z : Euc n ↦ Y x i + Real.sqrt α * z i,
        fun z ↦ g (Y x + Real.sqrt α • z) i; normalMeansLaw 0 σ] := by
  let f := bootstrapSampleCov α (canonicalY (n := n) (B := B)) canonicalNoise g i
  have hf_meas : Measurable f := measurable_bootstrapSampleCov_canonical α hg_meas i
  have hjoint := hasLaw_prod_canonicalMeasure hY hω hYω hω_indep
  have hf_int_P := hjoint.integrable_fun_comp (integrable_bootstrapSampleCov_canonical hα hg i)
  have hW_map : P.map (fun x b ↦ ω b x) = Measure.pi fun _ : Fin B ↦ normalMeansLaw 0 σ := by
    rw [hω_indep.map_fun_eq_pi_map fun b ↦ (hω b).aemeasurable]
    congr 1; ext b : 1; exact (hω b).map_eq
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := MeasurableSpace.comap Y inferInstance) hY_meas.comap_le (comap_measurable Y)
    (Measurable.of_eval hω_meas) hYω.symm hf_meas.stronglyMeasurable hf_int_P
  rw [hW_map] at hce
  have hae_y := eval_bootstrapSampleCov_ae (θ := θ) (σ := σ) hB hα hg_meas hg i
  filter_upwards [hce, ae_of_ae_map hY.aemeasurable (hY.map_eq.symm ▸ hae_y)] with x hx hgx
  exact hx.trans hgx

/-- Marginal expectation of the coordinate sum of `bootstrapSampleCov`: for `2 ≤ B` and `0 ≤ α`,
Efron's bootstrap covariance sum unbiasedly estimates `optimismPartA θ σ α g` ($A_\alpha$). -/
theorem integral_sum_bootstrapSampleCov [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 2 ≤ B) (hα : 0 ≤ α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, (∑ i : Fin n, bootstrapSampleCov α Y ω g i x) ∂P = optimismPartA θ σ α g := by
  have hjoint := hasLaw_prod_canonicalMeasure hY hω hYω hω_indep
  have hf_int_Q (i : Fin n) := integrable_bootstrapSampleCov_canonical (B := B) hα hg i
  have hf_int_P (i : Fin n) : Integrable (bootstrapSampleCov α Y ω g i) P :=
    hjoint.integrable_fun_comp (hf_int_Q i)
  rw [integral_finsetSum _ fun i _ ↦ hf_int_P i, optimismPartA_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : ∫ x, bootstrapSampleCov α Y ω g i x ∂P = ∫ p,
      bootstrapSampleCov α (canonicalY (n := n) (B := B)) canonicalNoise g i p
        ∂canonicalMeasure θ σ B :=
    hjoint.integral_comp (measurable_bootstrapSampleCov_canonical α hg_meas i).aestronglyMeasurable
  rw [htr, canonicalMeasure_def, integral_prod _ (hf_int_Q i)]
  exact integral_congr_ae (eval_bootstrapSampleCov_ae hB hα hg_meas hg i)

/-- Marginal expectation of the scaled Breiman–Ye bootstrap covariance term, for `2 ≤ B` and
`0 < α`. -/
theorem one_div_mul_integral_sum_bootstrapSampleCov [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 2 ≤ B) (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    (1 / α) * ∫ x, (∑ i : Fin n, bootstrapSampleCov α Y ω g i x) ∂P =
      optimismPartA θ σ α g / α := by
  rw [integral_sum_bootstrapSampleCov hB hα.le hY hω hYω hω_indep hg_meas hg, one_div_mul_eq_div]

private lemma sum_cov_toEuclideanLin_normalMeansLaw (θ : Euc n) (σ : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : (∑ i : Fin n, cov[fun y : Euc n ↦ y i,
      fun y ↦ (S.toEuclideanLin y) i; normalMeansLaw θ σ]) = σ ^ 2 * S.trace := by
  have hy (j : Fin n) : MemLp (fun y : Euc n ↦ y j) 2 (normalMeansLaw θ σ) :=
    memLp_coord_of_memLp IsGaussian.memLp_two_id j
  have hcov_ij (i j : Fin n) : cov[fun y : Euc n ↦ y i, fun y ↦ y j; normalMeansLaw θ σ] =
      if i = j then σ ^ 2 else 0 := by
    simpa [TauCeti.covMatrix_apply, Matrix.one_apply] using
      congrFun (congrFun (covMatrix_normalMeansLaw θ σ) i) j
  calc
    (∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ (S.toEuclideanLin y) i; normalMeansLaw θ σ])
      = ∑ i : Fin n, S i i * σ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlin : (fun y : Euc n ↦ (S.toEuclideanLin y) i) = fun y ↦ ∑ j : Fin n, S i j * y j :=
          by ext y; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [hlin, covariance_fun_sum_right (fun j ↦ (hy j).const_mul _) (hy i)]
        simp_rw [covariance_const_mul_right, hcov_ij i]; simp
    _ = σ ^ 2 * S.trace := by rw [← Finset.sum_mul, mul_comm]; rfl

/-- Exact formula for $A_\alpha$ on a linear smoother $g(y) = Sy$: for `0 ≤ α`,
`optimismPartA θ σ α (fun y ↦ S.toEuclideanLin y) = α * σ ^ 2 * S.trace`. -/
theorem optimismPartA_linear (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    optimismPartA θ σ α (fun y ↦ S.toEuclideanLin y) = α * σ ^ 2 * S.trace := by
  rw [optimismPartA_def]
  have hz (i : Fin n) : MemLp (fun z : Euc n ↦ z i) 2 (normalMeansLaw 0 σ) :=
    memLp_coord_of_memLp IsGaussian.memLp_two_id i
  have hSz (i : Fin n) : MemLp (fun z : Euc n ↦ (S.toEuclideanLin z) i) 2 (normalMeansLaw 0 σ) :=
    memLp_coord_of_memLp
      (S.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id) i
  have hconst (i : Fin n) (y : Euc n) :
      cov[fun z : Euc n ↦ y i + Real.sqrt α * z i,
          fun z ↦ (S.toEuclideanLin (y + Real.sqrt α • z)) i; normalMeansLaw 0 σ] =
        α * cov[fun z : Euc n ↦ z i, fun z ↦ (S.toEuclideanLin z) i; normalMeansLaw 0 σ] := by
    have hrhs : (fun z : Euc n ↦ (S.toEuclideanLin (y + Real.sqrt α • z)) i) =
        fun z ↦ (S.toEuclideanLin y) i + Real.sqrt α * (S.toEuclideanLin z) i := by
      ext z; simp [map_add, map_smul]
    rw [hrhs, covariance_const_add_left (((hz i).const_mul _).integrable one_le_two) (y i),
      covariance_const_add_right (((hSz i).const_mul _).integrable one_le_two)
        ((S.toEuclideanLin y) i),
      covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc, Real.mul_self_sqrt hα]
  simp_rw [hconst, integral_const, probReal_univ, one_smul, ← Finset.mul_sum,
    sum_cov_toEuclideanLin_normalMeansLaw 0 σ S]; ring

/-- Exact formula for $B_\alpha$ on a linear smoother $g(y) = Sy$:
`optimismPartB θ σ α (fun y ↦ S.toEuclideanLin y) = σ ^ 2 * S.trace`. -/
theorem optimismPartB_linear (θ : Euc n) (σ α : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    optimismPartB θ σ α (fun y ↦ S.toEuclideanLin y) = σ ^ 2 * S.trace := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hfst : HasLaw Prod.fst (normalMeansLaw θ σ) Q := MeasureTheory.measurePreserving_fst.hasLaw
  have hp1_vec := hfst.memLp IsGaussian.memLp_two_id
  have hp2_vec : MemLp (Prod.snd : Euc n × Euc n → _) 2 Q :=
    MeasureTheory.measurePreserving_snd.hasLaw.memLp IsGaussian.memLp_two_id
  have hSp1 : MemLp (fun p : Euc n × Euc n ↦ S.toEuclideanLin p.1) 2 Q :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' hp1_vec
  have hSp2 : MemLp (fun p : Euc n × Euc n ↦ S.toEuclideanLin p.2) 2 Q :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' hp2_vec
  rw [optimismPartB_def, ← sum_cov_toEuclideanLin_normalMeansLaw θ σ S]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : (fun p : Euc n × Euc n ↦ (S.toEuclideanLin (p.1 + Real.sqrt α • p.2)) i) =
      (fun p ↦ (S.toEuclideanLin p.1) i) + (fun p ↦ Real.sqrt α * (S.toEuclideanLin p.2) i) := by
    ext p; simp [map_add, map_smul]
  have hind_i : IndepFun (fun p : Euc n × Euc n ↦ p.1 i)
      (fun p ↦ Real.sqrt α * (S.toEuclideanLin p.2) i) Q :=
    (indepFun_prod measurable_id measurable_id).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        S.toEuclideanLin.toContinuousLinearMap.continuous.measurable).const_mul _)
  rw [hsplit, covariance_add_right (memLp_coord_of_memLp hp1_vec i)
    (memLp_coord_of_memLp hSp1 i) ((memLp_coord_of_memLp hSp2 i).const_mul _),
    hind_i.covariance_eq_zero (memLp_coord_of_memLp hp1_vec i)
      ((memLp_coord_of_memLp hSp2 i).const_mul _), add_zero, ← hfst.map_eq]
  exact (covariance_map (X := fun y : Euc n ↦ y i) (Y := fun y : Euc n ↦ (S.toEuclideanLin y) i)
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      S.toEuclideanLin.toContinuousLinearMap.continuous.measurable).aestronglyMeasurable
    hfst.aemeasurable).symm

/-- Exact unbiasedness of the Breiman–Ye risk estimator `byEstimator` for any linear smoother
`g(y) = Sy`, any noise inflation `0 < α`, and any bootstrap sample size `2 ≤ B`. -/
theorem integral_byEstimator_linear [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hB : 2 ≤ B) (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, byEstimator σ α Y ω (fun y ↦ S.toEuclideanLin y) x ∂P =
      risk θ σ (fun y ↦ S.toEuclideanLin y) := by
  let g : Euc n → Euc n := fun y ↦ S.toEuclideanLin y
  have hg_meas : Measurable g := S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hg_elev : MemLp g 2 (elevatedNormalLaw θ σ α) :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
  have hg_norm : MemLp g 2 (normalMeansLaw θ σ) :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' IsGaussian.memLp_two_id
  have htrain_int : Integrable (fun x ↦ ‖Y x - g (Y x)‖ ^ 2) P :=
    ((hY.memLp IsGaussian.memLp_two_id).sub (hY.memLp_fun_comp hg_norm)).norm.integrable_sq
  have hjoint := hasLaw_prod_canonicalMeasure hY hω hYω hω_indep
  have hcov_i (i : Fin n) :=
    hjoint.integrable_fun_comp (integrable_bootstrapSampleCov_canonical hα.le hg_elev i)
  have hsum_int : Integrable (fun x ↦ (2 / α) * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x) P :=
    (integrable_finsetSum _ fun i _ ↦ hcov_i i).const_mul (2 / α)
  have htrain_eq : ∫ x, ‖Y x - g (Y x)‖ ^ 2 ∂P = ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ :=
    hY.integral_comp (f := fun y ↦ ‖y - g y‖ ^ 2)
      (IsGaussian.memLp_two_id.sub hg_norm).norm.integrable_sq.aestronglyMeasurable
  rw [byEstimator_def, integral_sub (f := fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
      (2 / α) * ∑ i : Fin n, bootstrapSampleCov α Y ω g i x) (htrain_int.add hsum_int)
      (integrable_const _), integral_add htrain_int hsum_int, integral_const_mul, integral_const,
    probReal_univ, one_smul, htrain_eq,
    integral_sum_bootstrapSampleCov hB hα.le hY hω hYω hω_indep hg_meas hg_elev,
    optimismPartA_linear θ σ hα.le S, efron_covariance_decomposition θ σ hg_norm,
    sum_cov_toEuclideanLin_normalMeansLaw θ σ S]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]

end BootstrapCovarianceAndLinear

/-! ### 5. Three-point identity, coupled-bootstrap unbiasedness, and isotropic linear smoothers -/

section CoupledBootstrapUnbiasedness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n B : ℕ}

private lemma integral_norm_sub_comp_indep [IsProbabilityMeasure P] {U Z : Ω → Euc n}
    {g : Euc n → Euc n} (hUZ : IndepFun U Z P) (hZ : MemLp Z 2 P) (hg_meas : Measurable g)
    (hgU : MemLp (g ∘ U) 2 P) : ∫ x, ‖Z x - g (U x)‖ ^ 2 ∂P =
      (∫ x, ‖Z x‖ ^ 2 ∂P) - 2 * ⟪∫ x, g (U x) ∂P, ∫ x, Z x ∂P⟫ + ∫ x, ‖g (U x)‖ ^ 2 ∂P := by
  have hind : IndepFun (g ∘ U) Z P := hUZ.comp hg_meas measurable_id
  have hinner_int : Integrable (fun x ↦ 2 * ⟪g (U x), Z x⟫) P :=
    (hind.integrable_bilin (hgU.integrable one_le_two) (hZ.integrable one_le_two)
      (innerSL ℝ)).const_mul 2
  have hinner_eq : ∫ x, ⟪g (U x), Z x⟫ ∂P = ⟪∫ x, g (U x) ∂P, ∫ x, Z x ∂P⟫ :=
    hind.integral_bilin (hgU.integrable one_le_two) (hZ.integrable one_le_two) (innerSL ℝ)
  have hgU' : MemLp (fun x ↦ g (U x)) 2 P := hgU
  have hpt (x : Ω) : ‖Z x - g (U x)‖ ^ 2 = (‖Z x‖ ^ 2 - 2 * ⟪g (U x), Z x⟫) + ‖g (U x)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [integral_congr_ae (.of_forall hpt), integral_add (f := fun x ↦ ‖Z x‖ ^ 2 - 2 * ⟪g (U x), Z x⟫)
    (hZ.norm.integrable_sq.sub hinner_int) hgU'.norm.integrable_sq,
    integral_sub hZ.norm.integrable_sq hinner_int, integral_const_mul, hinner_eq]

/-- Three-point squared-error identity: if `U` is independent of `V` and independent of `W` on a
probability space, with `V, W, g ∘ U ∈ L²(P)` and measurable `g`, then the difference of expected
squared distances from `g(U)` to `V` and `W` equals the difference of raw second moments plus
`2 * ⟪E[g(U)], E[W] - E[V]⟫`. -/
theorem three_point_sq_sub [IsProbabilityMeasure P] {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P) :
    (∫ x, ‖V x - g (U x)‖ ^ 2 ∂P) - ∫ x, ‖W x - g (U x)‖ ^ 2 ∂P =
      (∫ x, ‖V x‖ ^ 2 ∂P) - (∫ x, ‖W x‖ ^ 2 ∂P) +
        2 * ⟪∫ x, g (U x) ∂P, (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ := by
  rw [integral_norm_sub_comp_indep hUV hV hg_meas hgU,
    integral_norm_sub_comp_indep hUW hW hg_meas hgU, inner_sub_right]; ring

/-- Mutual-independence specialization of `three_point_sq_sub` for `iIndepFun ![U, V, W] P`. -/
theorem three_point_sq_sub_of_iIndepFun [IsProbabilityMeasure P] {U V W : Ω → Euc n}
    {g : Euc n → Euc n} (hUVW : iIndepFun ![U, V, W] P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P) :
    (∫ x, ‖V x - g (U x)‖ ^ 2 ∂P) - ∫ x, ‖W x - g (U x)‖ ^ 2 ∂P =
      (∫ x, ‖V x‖ ^ 2 ∂P) - (∫ x, ‖W x‖ ^ 2 ∂P) +
        2 * ⟪∫ x, g (U x) ∂P, (∫ x, W x ∂P) - ∫ x, V x ∂P⟫ :=
  three_point_sq_sub (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 1))
    (by simpa using hUVW.indepFun (by decide : (0 : Fin 3) ≠ 2)) hV hW hg_meas hgU

/-- Equal-mean identically-distributed specialization of the three-point identity: if `U` is
independent of `V` and `W`, `E[V] = E[W]`, and `U` has the same distribution as `V`, then
`E[‖V - g(U)‖²] = E[‖W - g(U)‖²] + E[‖U‖²] - E[‖W‖²]`. -/
theorem three_point_sq_iid [IsProbabilityMeasure P] {U V W : Ω → Euc n} {g : Euc n → Euc n}
    (hUV : IndepFun U V P) (hUW : IndepFun U W P) (hV : MemLp V 2 P) (hW : MemLp W 2 P)
    (hg_meas : Measurable g) (hgU : MemLp (g ∘ U) 2 P)
    (hmean : ∫ x, V x ∂P = ∫ x, W x ∂P) (hid : IdentDistrib U V P P) :
    ∫ x, ‖V x - g (U x)‖ ^ 2 ∂P =
      (∫ x, ‖W x - g (U x)‖ ^ 2 ∂P) + (∫ x, ‖U x‖ ^ 2 ∂P) - ∫ x, ‖W x‖ ^ 2 ∂P := by
  have hsq := three_point_sq_sub hUV hUW hV hW hg_meas hgU
  have hUV_sq : ∫ x, ‖U x‖ ^ 2 ∂P = ∫ x, ‖V x‖ ^ 2 ∂P :=
    (hid.comp (continuous_norm.pow 2).measurable).integral_eq
  rw [← hmean, sub_self, inner_zero_right, mul_zero, add_zero, ← hUV_sq] at hsq; linarith

/-- Marginal law of each bootstrap draw `bootstrapDraw α Y ω b` (`0 ≤ α`). -/
theorem hasLaw_bootstrapDraw {θ : Euc n} {σ α : ℝ} (hα : 0 ≤ α) {Y : Ω → Euc n}
    {ω : Fin B → Ω → Euc n} (b : Fin B) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hωb : HasLaw (ω b) (normalMeansLaw 0 σ) P) (hind : IndepFun Y (ω b) P) :
    HasLaw (bootstrapDraw α Y ω b) (elevatedNormalLaw θ σ α) P := by
  simpa only [bootstrapDraw_def, elevatedNormalLaw_def, Real.sq_sqrt hα] using
    hasLaw_add_smul_normalMeans hY hωb hind (c := Real.sqrt α)

/-- Marginal law of each coupled draw `coupledDraw α Y ω b` (`0 < α`). -/
theorem hasLaw_coupledDraw {θ : Euc n} {σ α : ℝ} (hα : 0 < α) {Y : Ω → Euc n}
    {ω : Fin B → Ω → Euc n} (b : Fin B) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hωb : HasLaw (ω b) (normalMeansLaw 0 σ) P) (hind : IndepFun Y (ω b) P) :
    HasLaw (coupledDraw α Y ω b)
      (multivariateGaussian θ (((1 + α⁻¹) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  have h := hasLaw_add_smul_normalMeans hY hωb hind (c := -(Real.sqrt α)⁻¹)
  have hsq : (-(Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [neg_sq, inv_pow, Real.sq_sqrt hα.le]
  have hfun : (fun x ↦ Y x + (-(Real.sqrt α)⁻¹) • ω b x) = coupledDraw α Y ω b := by
    ext x; simp [coupledDraw, sub_eq_add_neg, neg_smul]
  rwa [hsq, hfun] at h

private lemma cov_inner_of_hasLaw_normalMeans
    {m : Euc n} {σ : ℝ} {Z : Ω → Euc n}
    (hZ : HasLaw Z (normalMeansLaw m σ) P) (u v : Euc n) :
    cov[fun x ↦ ⟪u, Z x⟫, fun x ↦ ⟪v, Z x⟫; P] = σ ^ 2 * ⟪u, v⟫ := by
  have hmap : cov[fun x ↦ ⟪u, Z x⟫, fun x ↦ ⟪v, Z x⟫; P] =
      cov[fun y : Euc n ↦ ⟪u, y⟫, fun y : Euc n ↦ ⟪v, y⟫; normalMeansLaw m σ] := by
    rw [← hZ.map_eq]
    exact (covariance_map (X := fun y : Euc n ↦ ⟪u, y⟫) (Y := fun y : Euc n ↦ ⟪v, y⟫)
      (innerSL ℝ u).continuous.aestronglyMeasurable
      (innerSL ℝ v).continuous.aestronglyMeasurable hZ.aemeasurable).symm
  rw [hmap, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    normalMeansLaw_def, covarianceBilin_multivariateGaussian (posSemidef_smul_one (sq_nonneg σ)),
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Marginal Gaussian independence of `(bootstrapDraw α Y ω b, coupledDraw α Y ω b)` for `0 < α`:
joint Gaussianity combined with exact cancellation of the cross-covariance makes `Y^{*b}` and
`Y^{\dagger b}` independent. -/
theorem indepFun_bootstrapDraw_coupledDraw [IsProbabilityMeasure P]
    {θ : Euc n} {σ α : ℝ} (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B)
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hωb : HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hind : IndepFun Y (ω b) P) :
    IndepFun (bootstrapDraw α Y ω b) (coupledDraw α Y ω b) P := by
  let fstL := ContinuousLinearMap.fst ℝ (Euc n) (Euc n)
  let sndL := ContinuousLinearMap.snd ℝ (Euc n) (Euc n)
  have hYg : HasGaussianLaw Y P := ⟨hY.aemeasurable, hY.map_eq.symm ▸ inferInstance⟩
  have hωg : HasGaussianLaw (ω b) P := ⟨hωb.aemeasurable, hωb.map_eq.symm ▸ inferInstance⟩
  have hpair : HasGaussianLaw (fun x ↦ (bootstrapDraw α Y ω b x, coupledDraw α Y ω b x)) P :=
    (hind.hasGaussianLaw hYg hωg).map_fun
      ((fstL + Real.sqrt α • sndL).prod (fstL - (Real.sqrt α)⁻¹ • sndL))
  refine hpair.indepFun_of_covariance_inner fun u v ↦ ?_
  have hYu : MemLp (fun x ↦ ⟪u, Y x⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hY.memLp IsGaussian.memLp_two_id)
  have hYv : MemLp (fun x ↦ ⟪v, Y x⟫) 2 P :=
    (innerSL ℝ v).comp_memLp' (hY.memLp IsGaussian.memLp_two_id)
  have hωu : MemLp (fun x ↦ ⟪u, ω b x⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hωb.memLp IsGaussian.memLp_two_id)
  have hωv : MemLp (fun x ↦ ⟪v, ω b x⟫) 2 P :=
    (innerSL ℝ v).comp_memLp' (hωb.memLp IsGaussian.memLp_two_id)
  have hYωv : cov[fun x ↦ ⟪u, Y x⟫, fun x ↦ ⟪v, ω b x⟫; P] = 0 :=
    (hind.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero hYu hωv
  have hωuY : cov[fun x ↦ ⟪u, ω b x⟫, fun x ↦ ⟪v, Y x⟫; P] = 0 :=
    (hind.symm.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero hωu hYv
  have h1 : (fun x ↦ ⟪u, bootstrapDraw α Y ω b x⟫) =
      (fun x ↦ ⟪u, Y x⟫) + fun x ↦ Real.sqrt α * ⟪u, ω b x⟫ := by
    ext x; simp [bootstrapDraw, inner_add_right, inner_smul_right]
  have h2 : (fun x ↦ ⟪v, coupledDraw α Y ω b x⟫) =
      (fun x ↦ ⟪v, Y x⟫) - fun x ↦ (Real.sqrt α)⁻¹ * ⟪v, ω b x⟫ := by
    ext x; simp [coupledDraw, inner_sub_right, inner_smul_right]
  rw [h1, h2, covariance_add_left hYu (hωu.const_mul _) (hYv.sub (hωv.const_mul _)),
    covariance_sub_right hYu hYv (hωv.const_mul _),
    covariance_sub_right (hωu.const_mul _) hYv (hωv.const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, hYωv, hωuY,
    cov_inner_of_hasLaw_normalMeans hY u v, cov_inner_of_hasLaw_normalMeans hωb u v, mul_zero,
    mul_zero, sub_zero, zero_sub, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα),
    one_mul, add_neg_cancel]

/-- Equivalence between integrability of a single CB summand and square-integrability of `g` under
`elevatedNormalLaw θ σ α` (with zero smoothness assumptions on `g`). -/
theorem integrable_cbEstimator_single_iff [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B) {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hωb : HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hind : IndepFun Y (ω b) P) (hg_meas : Measurable g) :
    Integrable (fun x ↦ ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 -
      ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2) P ↔ MemLp g 2 (elevatedNormalLaw θ σ α) := by
  have hU_law := hasLaw_bootstrapDraw hα.le b hY hωb hind
  have hW_L2 := (hasLaw_coupledDraw hα b hY hωb hind).memLp IsGaussian.memLp_two_id
  have hω_sq := (hωb.memLp IsGaussian.memLp_two_id).norm.integrable_sq.div_const α
  have hconst : Integrable (fun _ : Ω ↦ (n : ℝ) * σ ^ 2) P := integrable_const _
  have hdiff_aesm := hW_L2.aestronglyMeasurable.sub
    (hg_meas.aestronglyMeasurable.comp_aemeasurable hU_law.aemeasurable)
  constructor
  · intro hint
    have hdiff_L2 := (memLp_two_iff_integrable_sq_norm hdiff_aesm).2
      (((hint.add hconst).add hω_sq).congr (Eventually.of_forall fun _ ↦ by simp))
    have hgU_L2 : MemLp (fun x ↦ g (bootstrapDraw α Y ω b x)) 2 P := by
      convert hW_L2.sub hdiff_L2 using 1; ext x; simp
    have hg_map : MemLp g 2 (P.map (bootstrapDraw α Y ω b)) :=
      (memLp_map_measure_iff (hU_law.map_eq ▸ hg_meas.aestronglyMeasurable)
        hU_law.aemeasurable).2 hgU_L2
    rwa [hU_law.map_eq] at hg_map
  · exact fun hg_L2 ↦
      ((hW_L2.sub (hU_law.memLp_fun_comp hg_L2)).norm.integrable_sq.sub hω_sq).sub hconst

private lemma integral_norm_sq_of_hasLaw_gaussian
    {m : Euc n} {c : ℝ} (hc : 0 ≤ c) {Z : Ω → Euc n}
    (hZ : HasLaw Z (multivariateGaussian m (c • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    ∫ x, ‖Z x‖ ^ 2 ∂P = ‖m‖ ^ 2 + (n : ℝ) * c := by
  have hcomp := hZ.integral_comp (f := fun y : Euc n ↦ ‖y‖ ^ 2)
    IsGaussian.memLp_two_id.norm.integrable_sq.aestronglyMeasurable
  simp only [Function.comp_def] at hcomp
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian m (c • (1 : Matrix (Fin n) (Fin n) ℝ))) IsGaussian.memLp_two_id 0
  simp only [sub_zero, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian m (posSemidef_smul_one hc),
    trace_smul_one] at h
  exact hcomp.trans h

private lemma integral_cbEstimator_single [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (b : Fin B) {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hωb : HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hind : IndepFun Y (ω b) P) (hg_meas : Measurable g)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) ∂P =
      elevatedRisk θ σ α g + (n : ℝ) * σ ^ 2 := by
  let U := bootstrapDraw α Y ω b; let W := coupledDraw α Y ω b
  have hU_law := hasLaw_bootstrapDraw hα.le b hY hωb hind
  have hW_law := hasLaw_coupledDraw hα b hY hωb hind
  let Q := P.prod (elevatedNormalLaw θ σ α)
  let U' : Ω × Euc n → Euc n := fun p ↦ U p.1
  let V' : Ω × Euc n → Euc n := Prod.snd
  let W' : Ω × Euc n → Euc n := fun p ↦ W p.1
  have hfst_Q : HasLaw Prod.fst P Q := MeasureTheory.measurePreserving_fst.hasLaw
  have hU'_law : HasLaw U' (elevatedNormalLaw θ σ α) Q := hU_law.fun_comp hfst_Q
  have hV'_law : HasLaw V' (elevatedNormalLaw θ σ α) Q := MeasureTheory.measurePreserving_snd.hasLaw
  have hW'_law : HasLaw W'
      (multivariateGaussian θ (((1 + α⁻¹) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) Q :=
    hW_law.fun_comp hfst_Q
  have hU'V'_ind : IndepFun U' V' Q := indepFun_prod₀ hU_law.aemeasurable measurable_id.aemeasurable
  have hUW_pair := hU_law.aemeasurable.prodMk hW_law.aemeasurable
  have hU'W'_ind : IndepFun U' W' Q := indepFun_of_identDistrib_pair
    (indepFun_bootstrapDraw_coupledDraw hα b hY hωb hind)
    (((hasLaw_map hUW_pair).fun_comp hfst_Q).identDistrib (hasLaw_map hUW_pair)).symm
  have hVW_mean : ∫ p, V' p ∂Q = ∫ p, W' p ∂Q := by
    rw [TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
      (by rwa [elevatedNormalLaw_def] at hV'_law),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hW'_law]
  have h3pt := three_point_sq_iid hU'V'_ind hU'W'_ind (hV'_law.memLp IsGaussian.memLp_two_id)
    (hW'_law.memLp IsGaussian.memLp_two_id) hg_meas (hU'_law.memLp_comp hg)
    hVW_mean (hU'_law.identDistrib hV'_law)
  have h1α : 0 ≤ 1 + α := by linarith
  have hlaw_sqrt := elevatedNormalLaw_eq_normalMeansLaw_sqrt θ σ h1α
  have hpred := predictionError_eq_risk_add hU'V'_ind (hlaw_sqrt ▸ hU'_law) (hlaw_sqrt ▸ hV'_law)
    hg_meas (hlaw_sqrt ▸ hg)
  rw [← elevatedRisk_eq_risk_sqrt θ σ h1α g, mul_pow, Real.sq_sqrt h1α] at hpred
  have hW_L2 : MemLp W 2 P := hW_law.memLp IsGaussian.memLp_two_id
  have hgU_L2 : MemLp (fun x ↦ g (U x)) 2 P := hU_law.memLp_fun_comp hg
  have hWU : ∫ p, ‖W' p - g (U' p)‖ ^ 2 ∂Q = ∫ x, ‖W x - g (U x)‖ ^ 2 ∂P :=
    hfst_Q.integral_comp (f := fun x ↦ ‖W x - g (U x)‖ ^ 2)
      (hW_L2.sub hgU_L2).norm.integrable_sq.aestronglyMeasurable
  have hU_sq := integral_norm_sq_of_hasLaw_gaussian (mul_nonneg h1α (sq_nonneg σ))
    (by rwa [elevatedNormalLaw_def] at hU'_law)
  have hW_sq := integral_norm_sq_of_hasLaw_gaussian (mul_nonneg (by positivity) (sq_nonneg σ))
    hW'_law
  have hω_sq : ∫ x, ‖ω b x‖ ^ 2 / α ∂P = (n : ℝ) * σ ^ 2 / α := by
    rw [integral_div, integral_norm_sq_of_hasLaw_gaussian (sq_nonneg σ)
      (by rwa [normalMeansLaw_def] at hωb), norm_zero, sq, zero_mul, zero_add]
  have hW_sub_int : Integrable (fun x ↦ ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2)
      P := (hW_L2.sub hgU_L2).norm.integrable_sq
  rw [integral_sub hW_sub_int
    ((hωb.memLp IsGaussian.memLp_two_id).norm.integrable_sq.div_const α), hω_sq]
  rw [hpred, hWU, hU_sq, hW_sq] at h3pt
  have hdiv : (n : ℝ) * σ ^ 2 / α = (n : ℝ) * (α⁻¹ * σ ^ 2) := by field_simp [hα.ne']
  linarith

/-- Unbiasedness of the coupled bootstrap risk estimator `cbEstimator` for `elevatedRisk θ σ α g`:
for any measurable `g ∈ L²(elevatedNormalLaw θ σ α)`, any `0 < α`, and any `0 < B`,
`∫ x, cbEstimator σ α Y ω g x ∂P = elevatedRisk θ σ α g` without any smoothness assumptions on `g`.
-/
theorem integral_cbEstimator_eq_elevatedRisk [IsProbabilityMeasure P] {θ : Euc n} {σ α : ℝ}
    (hα : 0 < α) (hB : 0 < B) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : ∀ b, IndepFun Y (ω b) P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, cbEstimator σ α Y ω g x ∂P = elevatedRisk θ σ α g := by
  have hterm_int (b : Fin B) : Integrable
      (fun x ↦ ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) P :=
    (((integrable_cbEstimator_single_iff hα b hY (hω b) (hYω b) hg_meas).2 hg).add
      (integrable_const ((n : ℝ) * σ ^ 2))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
  have hsum_int : Integrable (fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B,
      (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α)) P :=
    (integrable_finsetSum Finset.univ fun b _ ↦ hterm_int b).const_mul (B : ℝ)⁻¹
  rw [cbEstimator_def, integral_sub hsum_int (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun b _ ↦ hterm_int b, integral_const, probReal_univ, one_smul,
    Finset.sum_congr rfl fun b _ ↦ integral_cbEstimator_single hα b hY (hω b) (hYω b) hg_meas hg,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  field_simp [hB0]; ring

private lemma trace_mul_vecMulVec_self (M : Matrix (Fin n) (Fin n) ℝ) (v : Euc n) :
    (M.transpose * M * Matrix.vecMulVec v.ofLp v.ofLp).trace = ‖M.toEuclideanLin v‖ ^ 2 := by
  have hnorm (w : Euc n) : ‖w‖ ^ 2 = ∑ t : Fin n, w t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun t _ ↦ by simp [sq_abs]
  rw [hnorm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq]
  calc
    (∑ i : Fin n, ∑ j : Fin n, (∑ t : Fin n, M t i * M t j) * (v j * v i))
      = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, M t i * M t j * (v j * v i) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : Fin n, ∑ t : Fin n, ∑ j : Fin n, M t i * M t j * (v j * v i) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n, M t i * M t j * (v j * v i) := Finset.sum_comm
    _ = ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n, (M t i * v i) * (M t j * v j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ t : Fin n, (∑ i : Fin n, M t i * v i) * (∑ j : Fin n, M t j * v j) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

private lemma integral_norm_toEuclideanLin_isotropic [IsProbabilityMeasure P]
    {m : Euc n} {c : ℝ} {Z : Ω → Euc n}
    (hZ : MemLp Z 2 P) (hmean : ∫ x, Z x ∂P = m)
    (hcov : TauCeti.covMatrix (P.map Z) = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, ‖M.toEuclideanLin (Z x)‖ ^ 2 ∂P =
      ‖M.toEuclideanLin m‖ ^ 2 + c * (M.transpose * M).trace := by
  rw [ProbabilityTheory.integral_norm_mulVec_sq hZ M,
    ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hZ, hmean, hcov,
    mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    trace_mul_vecMulVec_self, add_comm]

/-- Closed-form elevated quadratic risk of a linear smoother `g(y) = Sy` when `0 ≤ 1 + α`. -/
theorem elevatedRisk_linear (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ 1 + α)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    elevatedRisk θ σ α (fun y ↦ S.toEuclideanLin y) =
      ‖θ - S.toEuclideanLin θ‖ ^ 2 + (1 + α) * σ ^ 2 * (S.transpose * S).trace := by
  have hY : MemLp (fun y : Euc n ↦ y) 2 (elevatedNormalLaw θ σ α) := IsGaussian.memLp_two_id
  have hcov : TauCeti.covMatrix ((elevatedNormalLaw θ σ α).map id) =
      ((1 + α) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Measure.map_id]; exact covMatrix_elevatedNormalLaw θ σ hα
  have hSZ : MemLp (fun y : Euc n ↦ S.toEuclideanLin y) 2 (elevatedNormalLaw θ σ α) :=
    S.toEuclideanLin.toContinuousLinearMap.comp_memLp' hY
  have hS_mean : ∫ y, S.toEuclideanLin y ∂elevatedNormalLaw θ σ α = S.toEuclideanLin θ :=
    (S.toEuclideanLin.toContinuousLinearMap.integral_comp_comm (hY.integrable one_le_two)).trans
      (congrArg _ (integral_id_elevatedNormalLaw θ σ α))
  have hc := ProbabilityTheory.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    (memLp_const θ) hSZ
  simp only [integral_const, probReal_univ, one_smul, sub_self, zero_sub, norm_neg, hS_mean] at hc
  have hcent_S := ProbabilityTheory.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    hSZ (memLp_const (0 : Euc n))
  simp only [sub_zero, integral_const, probReal_univ, one_smul, hS_mean] at hcent_S
  have hS_sq := integral_norm_toEuclideanLin_isotropic hY (integral_id_elevatedNormalLaw θ σ α)
    hcov S
  rw [elevatedRisk_def, hc]; linarith

/-- Distribution-free unbiasedness of the coupled bootstrap estimator for linear smoothers: for
ANY square-integrable random vector `Y` with mean `θ` and isotropic covariance `(σ ^ 2) • 1` (no
Gaussianity assumed) and centered isotropic noise vectors `ω b` independent of `Y`, the CB
estimator has expectation `‖θ - S.toEuclideanLin θ‖ ^ 2 + (1 + α) * σ ^ 2 * (Sᵀ * S).trace`
(which equals `elevatedRisk θ σ α (fun y ↦ S.toEuclideanLin y)`). -/
theorem integral_cbEstimator_linear_of_isotropic [IsProbabilityMeasure P]
    {θ : Euc n} {σ α : ℝ} (hα : 0 < α) (hB : 0 < B)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    (hY : MemLp Y 2 P) (hY_mean : ∫ x, Y x ∂P = θ)
    (hY_cov : TauCeti.covMatrix (P.map Y) = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hω : ∀ b, MemLp (ω b) 2 P) (hω_mean : ∀ b, ∫ x, ω b x ∂P = 0)
    (hω_cov : ∀ b, TauCeti.covMatrix (P.map (ω b)) = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hYω : ∀ b, IndepFun Y (ω b) P) (S : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, cbEstimator σ α Y ω (fun y ↦ S.toEuclideanLin y) x ∂P =
      ‖θ - S.toEuclideanLin θ‖ ^ 2 + (1 + α) * σ ^ 2 * (S.transpose * S).trace := by
  let M₁ : Matrix (Fin n) (Fin n) ℝ := 1 - S
  let M₂ : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt α)⁻¹ • 1 + Real.sqrt α • S
  have hsingle (b : Fin B) : Integrable (fun x ↦
      ‖coupledDraw α Y ω b x - S.toEuclideanLin (bootstrapDraw α Y ω b x)‖ ^ 2 -
        ‖ω b x‖ ^ 2 / α) P ∧
      ∫ x, (‖coupledDraw α Y ω b x - S.toEuclideanLin (bootstrapDraw α Y ω b x)‖ ^ 2 -
        ‖ω b x‖ ^ 2 / α) ∂P =
        ‖θ - S.toEuclideanLin θ‖ ^ 2 + (1 + α) * σ ^ 2 * (S.transpose * S).trace +
          (n : ℝ) * σ ^ 2 := by
    let A : Ω → Euc n := fun x ↦ M₁.toEuclideanLin (Y x)
    let C : Ω → Euc n := fun x ↦ M₂.toEuclideanLin (ω b x)
    have hA_L2 : MemLp A 2 P := M₁.toEuclideanLin.toContinuousLinearMap.comp_memLp' hY
    have hC_L2 : MemLp C 2 P := M₂.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hω b)
    have hAC_eq (x : Ω) :
        coupledDraw α Y ω b x - S.toEuclideanLin (bootstrapDraw α Y ω b x) = A x - C x := by
      simp only [A, C, M₁, M₂, coupledDraw_apply, bootstrapDraw_apply, map_add, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply]; abel
    have hω_sq_int : Integrable (fun x ↦ ‖ω b x‖ ^ 2 / α) P := (hω b).norm.integrable_sq.div_const α
    refine ⟨by simp_rw [hAC_eq]; exact (hA_L2.sub hC_L2).norm.integrable_sq.sub hω_sq_int, ?_⟩
    have hind_AC : IndepFun A C P :=
      (hYω b).comp M₁.toEuclideanLin.toContinuousLinearMap.continuous.measurable
        M₂.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hC_mean : ∫ x, C x ∂P = 0 := by
      simpa only [C, LinearMap.coe_toContinuousLinearMap', hω_mean b, map_zero] using
        M₂.toEuclideanLin.toContinuousLinearMap.integral_comp_comm ((hω b).integrable one_le_two)
    have hcross_int : Integrable (fun x ↦ 2 * ⟪A x, C x⟫) P :=
      (hind_AC.integrable_bilin (hA_L2.integrable one_le_two) (hC_L2.integrable one_le_two)
        (innerSL ℝ)).const_mul 2
    have hcross_zero : ∫ x, ⟪A x, C x⟫ ∂P = 0 := by
      have h := hind_AC.integral_bilin (hA_L2.integrable one_le_two) (hC_L2.integrable one_le_two)
        (innerSL ℝ)
      rw [hC_mean, ContinuousLinearMap.map_zero] at h; exact h
    have hAC_sq : ∫ x, ‖A x - C x‖ ^ 2 ∂P = (∫ x, ‖A x‖ ^ 2 ∂P) + ∫ x, ‖C x‖ ^ 2 ∂P := by
      simp_rw [norm_sub_sq_real]
      rw [integral_add (f := fun x ↦ ‖A x‖ ^ 2 - 2 * ⟪A x, C x⟫)
          (hA_L2.norm.integrable_sq.sub hcross_int) hC_L2.norm.integrable_sq,
        integral_sub hA_L2.norm.integrable_sq hcross_int, integral_const_mul, hcross_zero]; ring
    have hω_val : ∫ x, ‖ω b x‖ ^ 2 / α ∂P = (n : ℝ) * σ ^ 2 / α := by
      have h1 := integral_norm_toEuclideanLin_isotropic (hω b) (hω_mean b) (hω_cov b) 1
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, norm_zero, zero_pow two_ne_zero, zero_add,
        Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h1
      rw [integral_div, h1, mul_comm]
    have htr₁ : (M₁.transpose * M₁).trace = (n : ℝ) - 2 * S.trace + (S.transpose * S).trace := by
      simp only [M₁, Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, one_mul, mul_one,
        Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose, Fintype.card_fin]; ring
    have hsq_pos : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
    have htr₂ : (M₂.transpose * M₂).trace =
        α⁻¹ * (n : ℝ) + 2 * S.trace + α * (S.transpose * S).trace := by
      have hmul : M₂.transpose * M₂ =
          α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + S + S.transpose + α • (S.transpose * S) := by
        simp only [M₂, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, add_mul,
          mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
        rw [show (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ by
            rw [← mul_inv, Real.mul_self_sqrt hα.le],
          inv_mul_cancel₀ hsq_pos, mul_inv_cancel₀ hsq_pos, Real.mul_self_sqrt hα.le,
          one_smul, one_smul]; abel
      rw [hmul]; simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_transpose, Fintype.card_fin, smul_eq_mul]; ring
    have hsub_int : Integrable (fun x ↦ ‖A x - C x‖ ^ 2) P := (hA_L2.sub hC_L2).norm.integrable_sq
    simp_rw [hAC_eq]
    rw [integral_sub hsub_int hω_sq_int, hAC_sq,
      integral_norm_toEuclideanLin_isotropic hY hY_mean hY_cov M₁,
      integral_norm_toEuclideanLin_isotropic (hω b) (hω_mean b) (hω_cov b) M₂,
      hω_val, show M₁.toEuclideanLin θ = θ - S.toEuclideanLin θ by simp [M₁],
      map_zero, norm_zero, sq (0 : ℝ), zero_mul, zero_add, htr₁, htr₂]
    have hdiv : (n : ℝ) * σ ^ 2 / α = σ ^ 2 * (α⁻¹ * (n : ℝ)) := by field_simp [hα.ne']
    linarith
  have hsum_int : Integrable (fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B,
      (‖coupledDraw α Y ω b x - S.toEuclideanLin (bootstrapDraw α Y ω b x)‖ ^ 2 -
        ‖ω b x‖ ^ 2 / α)) P :=
    (integrable_finsetSum Finset.univ fun b _ ↦ (hsingle b).1).const_mul (B : ℝ)⁻¹
  rw [cbEstimator_def, integral_sub hsum_int (integrable_const _), integral_const_mul,
    integral_finsetSum _ fun b _ ↦ (hsingle b).1, integral_const, probReal_univ, one_smul,
    Finset.sum_congr rfl fun b _ ↦ (hsingle b).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  field_simp [hB0]; ring

/-- Unbiasedness of the coupled bootstrap degrees-of-freedom estimator `cbDfEstimator` for
`elevatedDegreesOfFreedom θ σ α g` when `0 < σ`, `0 < α`, and `0 < B`. -/
theorem integral_cbDfEstimator_eq_elevatedDegreesOfFreedom [IsProbabilityMeasure P] {θ : Euc n}
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hB : 0 < B) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P) (hYω : ∀ b, IndepFun Y (ω b) P)
    (hg_meas : Measurable g) (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, cbDfEstimator σ α Y ω g x ∂P = elevatedDegreesOfFreedom θ σ α g := by
  have hcb_int : Integrable (cbEstimator σ α Y ω g) P := by
    have hterm (b : Fin B) : Integrable (fun x ↦
        ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) P :=
      (((integrable_cbEstimator_single_iff hα b hY (hω b) (hYω b) hg_meas).2 hg).add
        (integrable_const ((n : ℝ) * σ ^ 2))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
    exact ((integrable_finsetSum _ fun b _ ↦ hterm b).const_mul (B : ℝ)⁻¹).sub (integrable_const _)
  have hYb (b : Fin B) := hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω b)
  have htrain_b_int (b : Fin B) :
      Integrable (fun x ↦ ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) P :=
    (((hYb b).memLp IsGaussian.memLp_two_id).sub ((hYb b).memLp_fun_comp hg)).norm.integrable_sq
  have htrain_b_eq (b : Fin B) :
      ∫ x, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 ∂P =
        ∫ y, ‖y - g y‖ ^ 2 ∂elevatedNormalLaw θ σ α :=
    (hYb b).integral_comp (f := fun y ↦ ‖y - g y‖ ^ 2)
      (IsGaussian.memLp_two_id.sub hg).norm.integrable_sq.aestronglyMeasurable
  let trainAvg : Ω → ℝ :=
    fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2
  have htrain_int : Integrable trainAvg P :=
    (integrable_finsetSum _ fun b _ ↦ htrain_b_int b).const_mul (B : ℝ)⁻¹
  rw [cbDfEstimator_def]
  change ∫ x, (cbEstimator σ α Y ω g x - trainAvg x + (n : ℝ) * σ ^ 2 * (1 + α)) /
      (2 * σ ^ 2 * (1 + α)) ∂P = _
  rw [integral_div, integral_add (f := fun x ↦ cbEstimator σ α Y ω g x - trainAvg x)
      (hcb_int.sub htrain_int) (integrable_const _), integral_sub hcb_int htrain_int,
    integral_cbEstimator_eq_elevatedRisk hα hB hY hω hYω hg_meas hg,
    show ∫ x, trainAvg x ∂P = (B : ℝ)⁻¹ * ∑ b : Fin B,
        ∫ x, ‖bootstrapDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 ∂P by
      simp only [trainAvg]; rw [integral_const_mul, integral_finsetSum _ fun b _ ↦ htrain_b_int b],
    Finset.sum_congr rfl fun b _ ↦ htrain_b_eq b, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have h1α : 0 < 1 + α := by linarith
  have hden : 2 * σ ^ 2 * (1 + α) ≠ 0 := by positivity
  rw [efron_covariance_decomposition_elevated θ h1α hσ.ne' hg]; field_simp [hB0, hden]; ring

end CoupledBootstrapUnbiasedness

end Papers.arxiv_2111_09447
