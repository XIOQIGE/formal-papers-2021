module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2108_05091.TotalVariation

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Parametric Gamma and Beta Output Families for Active Fault Diagnosis

Moment-matching parameterizations, parameter-to-moment diffeomorphic bijections, exact mean and
variance recovery identities, and closed-form total-variation common-area upper bounds for Gamma
and Beta output probability distributions on $\mathbb{R}$, formalizing Remark III.4 and
Example III.5 of Ioannis Tzortzis and Marios M. Polycarpou, *Active Fault Diagnosis for a Class of
Nonlinear Uncertain Systems: A Distributionally Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `gammaPDFReal_eq_paper_formula`, `gammaShapeFromMoments`, `gammaShapeFromMoments_def`,
  `gammaRateFromMoments`, `gammaRateFromMoments_def`, `gammaShapeFromMoments_pos`,
  `gammaRateFromMoments_pos`, `gammaShapeFromMoments_div_gammaRateFromMoments`,
  `gammaShapeFromMoments_div_sq_gammaRateFromMoments`, `gammaShapeFromMoments_of_shape_rate`,
  `gammaRateFromMoments_of_shape_rate`:
  explicit positive-support Gamma density identity $b(by)^{a-1}e^{-by}/\Gamma(a)$ and closed-form
  inverse moment formulas $a = (\mu / \sigma)^2$, $b = \mu / \sigma^2$.
- `gammaMomentMeasure`, `gammaMomentMeasure_def`, `isProbabilityMeasure_gammaMomentMeasure`,
  `memLp_id_gammaMomentMeasure`, `integral_id_gammaMomentMeasure`,
  `variance_id_gammaMomentMeasure`, `gammaMomentMeasure_eq_withDensity`,
  `gammaMeasure_eq_gammaMomentMeasure`, `gammaMomentMeasure_ext_iff`, `gammaMomentEquiv`,
  `gammaMomentEquiv_apply`, `gammaMomentEquiv_symm_apply`:
  moment-parametrized Gamma probability law, exact mean/variance recovery, extensionality, and
  bundled bijection `(0, ∞) × (0, ∞) ≃ (0, ∞) × (0, ∞)` between shape-rate pairs `(a, b)` and
  mean-standard-deviation pairs `(μ, σ)`.
- `one_sub_probTvDist_gammaMomentMeasure_eq_densityCommonArea`,
  `one_sub_probTvDist_gammaMomentMeasure_le`,
  `pairwiseCommonArea_gammaMomentMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_gammaPDFReal_le`,
  `pairwiseCommonArea_gammaMomentMeasure_fin3_witness`:
  single-pair and $(n_f + 1)$-model common-area upper bounds for Gamma laws, explicit PDF-level
  index-range bound, and concrete three-model (`n_f = 2`) non-vacuity check.
- `betaMomentCone`, `betaMomentCone_def`, `mem_betaMomentCone_iff`,
  `mk_mem_betaMomentCone_of_shape_pos`, `moments_betaMeasure_mem_betaMomentCone`,
  `betaFirstShapeFromMoments`, `betaFirstShapeFromMoments_def`, `betaSecondShapeFromMoments`,
  `betaSecondShapeFromMoments_def`, `betaFirstShapeFromMoments_pos`,
  `betaSecondShapeFromMoments_pos`, `betaFirstShapeFromMoments_nonpos_of_le`,
  `betaFirstShapeFromMoments_pos_iff`, `betaFirstShapeFromMoments_of_shape_pos`,
  `betaSecondShapeFromMoments_of_shape_pos`:
  admissible open Beta moment cone $0 < \mu < 1$, $0 < \sigma$, $\sigma^2 < \mu(1 - \mu)$, inverse
  shape formulas $a = \mu(\mu - \mu^2 - \sigma^2)/\sigma^2$ and $b = a(1 - \mu)/\mu$, positivity,
  and variance-bound sharpness.
- `betaMomentMeasure`, `betaMomentMeasure_def`, `betaMomentMeasure_eq_zero_of_sq_eq`,
  `isProbabilityMeasure_betaMomentMeasure`, `memLp_id_betaMomentMeasure`,
  `integral_id_betaMomentMeasure`, `variance_id_betaMomentMeasure`,
  `betaMomentMeasure_eq_withDensity`, `betaMeasure_eq_betaMomentMeasure`,
  `betaMomentMeasure_ext_iff`, `betaMomentEquiv`, `betaMomentEquiv_apply`,
  `betaMomentEquiv_symm_apply`:
  moment-parametrized Beta probability law, boundary degeneracy at $\sigma^2 = \mu(1 - \mu)$,
  exact mean/variance recovery, extensionality, and bundled bijection between positive shape pairs
  `(a, b)` and Beta moment-cone pairs `(μ, σ) ∈ betaMomentCone`.
- `one_sub_probTvDist_betaMomentMeasure_eq_densityCommonArea`,
  `one_sub_probTvDist_betaMomentMeasure_le`,
  `pairwiseCommonArea_betaMomentMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_betaPDFReal_le`, `pairwiseCommonArea_betaMomentMeasure_fin3_witness`:
  single-pair and $(n_f + 1)$-model common-area upper bounds for Beta laws, explicit PDF-level
  index-range bound, and concrete three-model (`n_f = 2`) non-vacuity check.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`):
- Section III.A, Remark III.4 (lines 304–306) and Example III.5, ``, Gamma
  approximation (lines 307–315):
  `gammaPDFReal_eq_paper_formula`, `gammaShapeFromMoments`, `gammaRateFromMoments`,
  `gammaMomentMeasure`, `integral_id_gammaMomentMeasure`, `variance_id_gammaMomentMeasure`,
  `gammaMomentEquiv`, `one_sub_probTvDist_gammaMomentMeasure_le`,
  `pairwiseCommonArea_gammaMomentMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_gammaPDFReal_le`,
  `pairwiseCommonArea_gammaMomentMeasure_fin3_witness`.
- Section III.A, Remark III.4 (lines 304–306) and Example III.5, ``, Beta
  approximation (lines 316–320):
  `betaMomentCone`, `mk_mem_betaMomentCone_of_shape_pos`, `moments_betaMeasure_mem_betaMomentCone`,
  `betaFirstShapeFromMoments`, `betaSecondShapeFromMoments`,
  `betaFirstShapeFromMoments_nonpos_of_le`, `betaMomentMeasure`, `integral_id_betaMomentMeasure`,
  `variance_id_betaMomentMeasure`, `betaMomentEquiv`, `one_sub_probTvDist_betaMomentMeasure_le`,
  `pairwiseCommonArea_betaMomentMeasure_le_momentOverlapBound`,
  `sum_one_sub_probTvDist_betaPDFReal_le`,
  `pairwiseCommonArea_betaMomentMeasure_fin3_witness`.

## Formalization Notes

- None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_05091

/-! ### Section III.A: Gamma moment-matching parametrization and total-variation overlap bounds -/

section GammaMomentFamily

/-- On $(0, \infty)$ for positive shape $a > 0$ and rate $b > 0$, `gammaPDFReal a b y` agrees with
the factored density expression $b (b y)^{a - 1} \exp(-b y) / \Gamma(a)$. -/
theorem gammaPDFReal_eq_paper_formula {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    gammaPDFReal a b y = b * (b * y) ^ (a - 1) * Real.exp (-(b * y)) / Real.Gamma a := by
  have hGamma : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy.le, eq_div_iff hGamma,
    Real.mul_rpow hb.le hy.le]
  have hb_pow : b * b ^ (a - 1) = b ^ a := by
    calc b * b ^ (a - 1) = b ^ (1 : ℝ) * b ^ (a - 1) := by rw [Real.rpow_one]
      _ = b ^ (1 + (a - 1)) := (Real.rpow_add hb 1 (a - 1)).symm
      _ = b ^ a := by congr 1; ring
  calc b ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(b * y)) * Real.Gamma a
      = b ^ a / Real.Gamma a * Real.Gamma a * y ^ (a - 1) * Real.exp (-(b * y)) := by ring
    _ = b ^ a * y ^ (a - 1) * Real.exp (-(b * y)) := by rw [div_mul_cancel₀ _ hGamma]
    _ = b * b ^ (a - 1) * y ^ (a - 1) * Real.exp (-(b * y)) := by rw [hb_pow]
    _ = b * (b ^ (a - 1) * y ^ (a - 1)) * Real.exp (-(b * y)) := by ring

/-- Shape parameter $a = (\mu / \sigma)^2$ of the Gamma distribution matching mean $\mu$ and
standard deviation $\sigma$. -/
noncomputable def gammaShapeFromMoments (μ σ : ℝ) : ℝ :=
  (μ / σ) ^ 2

/-- Definitional unfolding of `gammaShapeFromMoments`. -/
theorem gammaShapeFromMoments_def (μ σ : ℝ) :
    gammaShapeFromMoments μ σ = (μ / σ) ^ 2 := by rfl

/-- Rate parameter $b = \mu / \sigma^2$ of the Gamma distribution matching mean $\mu$ and standard
deviation $\sigma$. -/
noncomputable def gammaRateFromMoments (μ σ : ℝ) : ℝ :=
  μ / σ ^ 2

/-- Definitional unfolding of `gammaRateFromMoments`. -/
theorem gammaRateFromMoments_def (μ σ : ℝ) :
    gammaRateFromMoments μ σ = μ / σ ^ 2 := by rfl

/-- Positivity of `gammaShapeFromMoments μ σ` for $\mu > 0$ and $\sigma > 0$. -/
theorem gammaShapeFromMoments_pos {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    0 < gammaShapeFromMoments μ σ := by
  rw [gammaShapeFromMoments_def]
  exact pow_pos (div_pos hμ hσ) 2

/-- Positivity of `gammaRateFromMoments μ σ` for $\mu > 0$ and $\sigma > 0$. -/
theorem gammaRateFromMoments_pos {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    0 < gammaRateFromMoments μ σ := by
  rw [gammaRateFromMoments_def]
  exact div_pos hμ (pow_pos hσ 2)

/-- Ratio identity `gammaShapeFromMoments μ σ / gammaRateFromMoments μ σ = μ` for nonzero
$\mu, \sigma$. -/
theorem gammaShapeFromMoments_div_gammaRateFromMoments {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0) :
    gammaShapeFromMoments μ σ / gammaRateFromMoments μ σ = μ := by
  rw [gammaShapeFromMoments_def, gammaRateFromMoments_def]
  field_simp

/-- Variance-ratio identity `gammaShapeFromMoments μ σ / (gammaRateFromMoments μ σ) ^ 2 = σ ^ 2`
for nonzero $\mu, \sigma$. -/
theorem gammaShapeFromMoments_div_sq_gammaRateFromMoments {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0) :
    gammaShapeFromMoments μ σ / gammaRateFromMoments μ σ ^ 2 = σ ^ 2 := by
  rw [gammaShapeFromMoments_def, gammaRateFromMoments_def]
  field_simp

/-- Evaluating `gammaShapeFromMoments` at the Gamma mean $a / b$ and standard deviation
$\sqrt{a} / b$ recovers the shape parameter $a > 0$. -/
theorem gammaShapeFromMoments_of_shape_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaShapeFromMoments (a / b) (√a / b) = a := by
  have hrt : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hb0 : b ≠ 0 := hb.ne'
  rw [gammaShapeFromMoments_def, div_div_div_cancel_right₀ hb0, div_pow, Real.sq_sqrt ha.le]
  field_simp

/-- Evaluating `gammaRateFromMoments` at the Gamma mean $a / b$ and standard deviation
$\sqrt{a} / b$ recovers the rate parameter $b > 0$. -/
theorem gammaRateFromMoments_of_shape_rate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaRateFromMoments (a / b) (√a / b) = b := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  rw [gammaRateFromMoments_def, div_pow, Real.sq_sqrt ha.le]
  field_simp

/-- Moment-parametrized Gamma measure on $\mathbb{R}$ with shape `gammaShapeFromMoments μ σ` and
rate `gammaRateFromMoments μ σ`. -/
noncomputable def gammaMomentMeasure (μ σ : ℝ) : Measure ℝ :=
  gammaMeasure (gammaShapeFromMoments μ σ) (gammaRateFromMoments μ σ)

/-- Definitional unfolding of `gammaMomentMeasure`. -/
theorem gammaMomentMeasure_def (μ σ : ℝ) :
    gammaMomentMeasure μ σ =
      gammaMeasure (gammaShapeFromMoments μ σ) (gammaRateFromMoments μ σ) := by rfl

/-- For $\mu > 0$ and $\sigma > 0$, `gammaMomentMeasure μ σ` is a probability measure on
$\mathbb{R}$. -/
theorem isProbabilityMeasure_gammaMomentMeasure {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    IsProbabilityMeasure (gammaMomentMeasure μ σ) := by
  rw [gammaMomentMeasure_def]
  exact isProbabilityMeasure_gammaMeasure
    (gammaShapeFromMoments_pos hμ hσ) (gammaRateFromMoments_pos hμ hσ)

/-- For $\mu > 0$ and $\sigma > 0$, the identity map belongs to $L^2(\mathrm{gammaMomentMeasure}\
\mu\ \sigma)$. -/
theorem memLp_id_gammaMomentMeasure {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    MemLp id 2 (gammaMomentMeasure μ σ) := by
  rw [gammaMomentMeasure_def]
  exact TauCeti.Probability.memLp_id_gammaMeasure
    (gammaShapeFromMoments_pos hμ hσ) (gammaRateFromMoments_pos hμ hσ)

/-- Exact first-moment recovery: for $\mu > 0$ and $\sigma > 0$, the mean of
`gammaMomentMeasure μ σ` equals $\mu$. -/
@[simp, grind =]
theorem integral_id_gammaMomentMeasure {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    ∫ y, y ∂gammaMomentMeasure μ σ = μ := by
  rw [gammaMomentMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure
      (gammaShapeFromMoments_pos hμ hσ) (gammaRateFromMoments_pos hμ hσ),
    gammaShapeFromMoments_div_gammaRateFromMoments hμ.ne' hσ.ne']

/-- Exact variance recovery: for $\mu > 0$ and $\sigma > 0$, the variance of
`gammaMomentMeasure μ σ` equals $\sigma^2$. -/
@[simp, grind =]
theorem variance_id_gammaMomentMeasure {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    variance id (gammaMomentMeasure μ σ) = σ ^ 2 := by
  rw [gammaMomentMeasure_def,
    TauCeti.Probability.variance_id_gammaMeasure
      (gammaShapeFromMoments_pos hμ hσ) (gammaRateFromMoments_pos hμ hσ),
    gammaShapeFromMoments_div_sq_gammaRateFromMoments hμ.ne' hσ.ne']

/-- Representation of `gammaMomentMeasure μ σ` as Lebesgue measure weighted by `gammaPDFReal`. -/
theorem gammaMomentMeasure_eq_withDensity (μ σ : ℝ) :
    gammaMomentMeasure μ σ =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal
          (gammaPDFReal (gammaShapeFromMoments μ σ) (gammaRateFromMoments μ σ) y)) := by
  rw [gammaMomentMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]

/-- Every positive-parameter Gamma law `gammaMeasure a b` ($a > 0, b > 0$) coincides with
`gammaMomentMeasure (a / b) (√a / b)`. -/
theorem gammaMeasure_eq_gammaMomentMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaMeasure a b = gammaMomentMeasure (a / b) (√a / b) := by
  rw [gammaMomentMeasure_def, gammaShapeFromMoments_of_shape_rate ha hb,
    gammaRateFromMoments_of_shape_rate ha hb]

/-- Two `gammaMomentMeasure` laws with positive means and standard deviations coincide if and only
if their means and standard deviations coincide. -/
theorem gammaMomentMeasure_ext_iff {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁) (hμ₂ : 0 < μ₂) (hσ₂ : 0 < σ₂) :
    gammaMomentMeasure μ₁ σ₁ = gammaMomentMeasure μ₂ σ₂ ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hμ : μ₁ = μ₂ := by
    calc μ₁ = ∫ y, y ∂gammaMomentMeasure μ₁ σ₁ := (integral_id_gammaMomentMeasure hμ₁ hσ₁).symm
      _ = ∫ y, y ∂gammaMomentMeasure μ₂ σ₂ := by rw [h]
      _ = μ₂ := integral_id_gammaMomentMeasure hμ₂ hσ₂
  have hv : σ₁ ^ 2 = σ₂ ^ 2 := by
    calc σ₁ ^ 2 = variance id (gammaMomentMeasure μ₁ σ₁) :=
          (variance_id_gammaMomentMeasure hμ₁ hσ₁).symm
      _ = variance id (gammaMomentMeasure μ₂ σ₂) := by rw [h]
      _ = σ₂ ^ 2 := variance_id_gammaMomentMeasure hμ₂ hσ₂
  exact ⟨hμ, (sq_eq_sq₀ hσ₁.le hσ₂.le).mp hv⟩

/-- Bundled bijection between positive Gamma shape-rate parameter pairs
$(a, b) \in (0, \infty) \times (0, \infty)$ and positive mean-standard-deviation pairs
$(\mu, \sigma) \in (0, \infty) \times (0, \infty)$, sending $(a, b) \mapsto (a / b, \sqrt{a} / b)$
with inverse $(\mu, \sigma) \mapsto ((\mu / \sigma)^2, \mu / \sigma^2)$. -/
noncomputable def gammaMomentEquiv :
    (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) ≃ (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) where
  toFun p :=
    (⟨(p.1 : ℝ) / (p.2 : ℝ), div_pos p.1.2 p.2.2⟩,
     ⟨√(p.1 : ℝ) / (p.2 : ℝ), div_pos (Real.sqrt_pos.mpr p.1.2) p.2.2⟩)
  invFun q :=
    (⟨gammaShapeFromMoments (q.1 : ℝ) (q.2 : ℝ), gammaShapeFromMoments_pos q.1.2 q.2.2⟩,
     ⟨gammaRateFromMoments (q.1 : ℝ) (q.2 : ℝ), gammaRateFromMoments_pos q.1.2 q.2.2⟩)
  left_inv p := by
    ext <;> dsimp
    · exact gammaShapeFromMoments_of_shape_rate p.1.2 p.2.2
    · exact gammaRateFromMoments_of_shape_rate p.1.2 p.2.2
  right_inv q := by
    have hμ : 0 < (q.1 : ℝ) := q.1.2
    have hσ : 0 < (q.2 : ℝ) := q.2.2
    ext <;> dsimp
    · exact gammaShapeFromMoments_div_gammaRateFromMoments hμ.ne' hσ.ne'
    · rw [gammaShapeFromMoments_def, gammaRateFromMoments_def,
        Real.sqrt_sq (div_pos hμ hσ).le]
      have hμ0 : (q.1 : ℝ) ≠ 0 := hμ.ne'
      have hσ0 : (q.2 : ℝ) ≠ 0 := hσ.ne'
      field_simp

@[simp, grind =]
theorem gammaMomentEquiv_apply (p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    gammaMomentEquiv p =
      (⟨(p.1 : ℝ) / (p.2 : ℝ), div_pos p.1.2 p.2.2⟩,
       ⟨√(p.1 : ℝ) / (p.2 : ℝ), div_pos (Real.sqrt_pos.mpr p.1.2) p.2.2⟩) := by rfl

@[simp, grind =]
theorem gammaMomentEquiv_symm_apply (q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    gammaMomentEquiv.symm q =
      (⟨gammaShapeFromMoments (q.1 : ℝ) (q.2 : ℝ), gammaShapeFromMoments_pos q.1.2 q.2.2⟩,
       ⟨gammaRateFromMoments (q.1 : ℝ) (q.2 : ℝ), gammaRateFromMoments_pos q.1.2 q.2.2⟩) := by
  rfl

private lemma integrable_gammaPDFReal_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gammaPDFReal a b) volume := by
  have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff (E := ℝ) ha hb
    (g := fun _ ↦ (1 : ℝ))).mp (by
      have hprob := isProbabilityMeasure_gammaMeasure ha hb
      exact integrable_const 1)
  simpa only [smul_eq_mul, mul_one] using h1

private lemma integral_gammaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, gammaPDFReal a b y = 1 := by
  have hprob : IsProbabilityMeasure (gammaMeasure a b) := isProbabilityMeasure_gammaMeasure ha hb
  have h1 := TauCeti.Probability.integral_gammaMeasure_eq ha hb (fun _ : ℝ ↦ (1 : ℝ))
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- Complementarity between normalized total variation distance on `gammaMomentMeasure` and the
Lebesgue common area of the corresponding `gammaPDFReal` densities for $\mu_i > 0, \sigma_i > 0$. -/
theorem one_sub_probTvDist_gammaMomentMeasure_eq_densityCommonArea {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁) (hμ₂ : 0 < μ₂) (hσ₂ : 0 < σ₂) :
    1 - probTvDist (gammaMomentMeasure μ₁ σ₁) (gammaMomentMeasure μ₂ σ₂) =
      densityCommonArea volume
        (gammaPDFReal (gammaShapeFromMoments μ₁ σ₁) (gammaRateFromMoments μ₁ σ₁))
        (gammaPDFReal (gammaShapeFromMoments μ₂ σ₂) (gammaRateFromMoments μ₂ σ₂)) := by
  have ha₁ := gammaShapeFromMoments_pos hμ₁ hσ₁
  have hb₁ := gammaRateFromMoments_pos hμ₁ hσ₁
  have ha₂ := gammaShapeFromMoments_pos hμ₂ hσ₂
  have hb₂ := gammaRateFromMoments_pos hμ₂ hσ₂
  rw [gammaMomentMeasure_eq_withDensity, gammaMomentMeasure_eq_withDensity]
  exact one_sub_probTvDist_withDensity_eq_densityCommonArea volume
    (measurable_gammaPDFReal _ _) (measurable_gammaPDFReal _ _)
    (gammaPDFReal_nonneg ha₁ hb₁) (gammaPDFReal_nonneg ha₂ hb₂)
    (integrable_gammaPDFReal_of_pos ha₁ hb₁) (integrable_gammaPDFReal_of_pos ha₂ hb₂)
    (integral_gammaPDFReal_eq_one ha₁ hb₁) (integral_gammaPDFReal_eq_one ha₂ hb₂)

/-- Single-pair closed-form moment overlap bound for two moment-matched Gamma probability laws with
positive means and standard deviations. -/
theorem one_sub_probTvDist_gammaMomentMeasure_le {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hσ₁ : 0 < σ₁) (hμ₂ : 0 < μ₂) (hσ₂ : 0 < σ₂) :
    1 - probTvDist (gammaMomentMeasure μ₁ σ₁) (gammaMomentMeasure μ₂ σ₂) ≤
      momentOverlapPair μ₁ σ₁ μ₂ σ₂ := by
  have hprob₁ : IsProbabilityMeasure (gammaMomentMeasure μ₁ σ₁) :=
    isProbabilityMeasure_gammaMomentMeasure hμ₁ hσ₁
  have hprob₂ : IsProbabilityMeasure (gammaMomentMeasure μ₂ σ₂) :=
    isProbabilityMeasure_gammaMomentMeasure hμ₂ hσ₂
  exact one_sub_probTvDist_le_momentOverlapPair
    (memLp_id_gammaMomentMeasure hμ₁ hσ₁)
    (memLp_id_gammaMomentMeasure hμ₂ hσ₂)
    (integral_id_gammaMomentMeasure hμ₁ hσ₁)
    (integral_id_gammaMomentMeasure hμ₂ hσ₂)
    (variance_id_gammaMomentMeasure hμ₁ hσ₁)
    (variance_id_gammaMomentMeasure hμ₂ hσ₂)
    (by positivity)

/-- Closed-form first- and second-moment upper bound on the pairwise common area across an
$(n_f + 1)$-family of moment-matched Gamma output distributions with positive means and standard
deviations. -/
theorem pairwiseCommonArea_gammaMomentMeasure_le_momentOverlapBound {n_f : ℕ}
    (μ σ : Fin (n_f + 1) → ℝ) (hμ : ∀ i, 0 < μ i) (hσ : ∀ i, 0 < σ i) :
    pairwiseCommonArea (fun i ↦ gammaMomentMeasure (μ i) (σ i)) ≤
      momentOverlapBound μ σ := by
  have hprob : ∀ i, IsProbabilityMeasure (gammaMomentMeasure (μ i) (σ i)) :=
    fun i ↦ isProbabilityMeasure_gammaMomentMeasure (hμ i) (hσ i)
  exact pairwiseCommonArea_le_momentOverlapBound
    (fun i ↦ gammaMomentMeasure (μ i) (σ i))
    (fun i ↦ memLp_id_gammaMomentMeasure (hμ i) (hσ i))
    (fun i ↦ integral_id_gammaMomentMeasure (hμ i) (hσ i))
    (fun i ↦ variance_id_gammaMomentMeasure (hμ i) (hσ i))
    (fun i _ _ ↦ by have := hσ i; positivity)

/-- Explicit index-range and density formulation of the Gamma pairwise common-area bound over
$0 \le i < j \le n_f$ for positive means and standard deviations. -/
theorem sum_one_sub_probTvDist_gammaPDFReal_le {n_f : ℕ} (μ σ : ℕ → ℝ)
    (hμ : ∀ i < n_f + 1, 0 < μ i) (hσ : ∀ i < n_f + 1, 0 < σ i) :
    (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 - probTvDist
          (volume.withDensity (fun y ↦ ENNReal.ofReal
            (gammaPDFReal (gammaShapeFromMoments (μ i) (σ i))
              (gammaRateFromMoments (μ i) (σ i)) y)))
          (volume.withDensity (fun y ↦ ENNReal.ofReal
            (gammaPDFReal (gammaShapeFromMoments (μ j) (σ j))
              (gammaRateFromMoments (μ j) (σ j)) y))))) ≤
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 / 2 + (2 * μ i * μ j + σ i ^ 2 + σ j ^ 2) /
          (2 * (μ i ^ 2 + μ j ^ 2 + σ i ^ 2 + σ j ^ 2))) := by
  have hlhs :
      (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
          (1 - probTvDist
            (volume.withDensity (fun y ↦ ENNReal.ofReal
              (gammaPDFReal (gammaShapeFromMoments (μ i) (σ i))
                (gammaRateFromMoments (μ i) (σ i)) y)))
            (volume.withDensity (fun y ↦ ENNReal.ofReal
              (gammaPDFReal (gammaShapeFromMoments (μ j) (σ j))
                (gammaRateFromMoments (μ j) (σ j)) y))))) =
        pairwiseCommonArea (fun i : Fin (n_f + 1) ↦ gammaMomentMeasure (μ i) (σ i)) := by
    rw [pairwiseCommonArea_eq_sum_range_Ico (fun k ↦ gammaMomentMeasure (μ k) (σ k))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gammaMomentMeasure_eq_withDensity (μ i) (σ i),
      gammaMomentMeasure_eq_withDensity (μ j) (σ j)]
  simp_rw [← momentOverlapPair_def]
  rw [hlhs, ← momentOverlapBound_eq_sum_range_Ico μ σ]
  exact pairwiseCommonArea_gammaMomentMeasure_le_momentOverlapBound
    (fun i ↦ μ i) (fun i ↦ σ i) (fun i ↦ hμ i i.2) (fun i ↦ hσ i i.2)

/-- Concrete non-vacuity witness on three distinct Gamma models (`n_f = 2`) with means
$\mu = (1, 2, 3)$ and standard deviations $\sigma = (1, 1, 1)$ (corresponding to
$\mathrm{Gamma}(1, 1)$, $\mathrm{Gamma}(4, 2)$, and $\mathrm{Gamma}(9, 3)$): all hypotheses hold
and the moment overlap bound equals $191 / 70 < 3 = \binom{3}{2}$. -/
theorem pairwiseCommonArea_gammaMomentMeasure_fin3_witness :
    let μ : Fin (2 + 1) → ℝ := ![1, 2, 3]
    let σ : Fin (2 + 1) → ℝ := ![1, 1, 1]
    (∀ i, 0 < μ i) ∧ (∀ i, 0 < σ i) ∧
      (∀ i j, i ≠ j →
        gammaMomentMeasure (μ i) (σ i) ≠ gammaMomentMeasure (μ j) (σ j)) ∧
      0 ≤ pairwiseCommonArea (fun i ↦ gammaMomentMeasure (μ i) (σ i)) ∧
      pairwiseCommonArea (fun i ↦ gammaMomentMeasure (μ i) (σ i)) ≤ 191 / 70 ∧
      momentOverlapBound μ σ = 191 / 70 := by
  intro μ σ
  have hμ : ∀ i, 0 < μ i := by
    intro i; fin_cases i <;> simp [μ]
  have hσ : ∀ i, 0 < σ i := by
    intro i; fin_cases i <;> simp [σ]
  have hprob : ∀ i, IsProbabilityMeasure (gammaMomentMeasure (μ i) (σ i)) :=
    fun i ↦ isProbabilityMeasure_gammaMomentMeasure (hμ i) (hσ i)
  have hdist : ∀ i j, i ≠ j →
      gammaMomentMeasure (μ i) (σ i) ≠ gammaMomentMeasure (μ j) (σ j) := by
    intro i j hij heq
    have hμ_eq := ((gammaMomentMeasure_ext_iff (hμ i) (hσ i) (hμ j) (hσ j)).mp heq).1
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  have hbound_val : momentOverlapBound μ σ = 191 / 70 := by
    have hμ_ext : μ = fun k : Fin 3 ↦ (fun n : ℕ ↦ (n + 1 : ℝ)) k.1 := by
      ext i; fin_cases i <;> norm_num [μ]
    have hσ_ext : σ = fun k : Fin 3 ↦ (fun _ : ℕ ↦ (1 : ℝ)) k.1 := by
      ext i; fin_cases i <;> norm_num [σ]
    rw [hμ_ext, hσ_ext,
      momentOverlapBound_eq_sum_range_Ico (n_f := 2)
        (fun n : ℕ ↦ (n + 1 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))]
    simp only [momentOverlapPair_def]
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top]
  exact ⟨hμ, hσ, hdist,
    pairwiseCommonArea_nonneg (fun i ↦ gammaMomentMeasure (μ i) (σ i)),
    hbound_val ▸ pairwiseCommonArea_gammaMomentMeasure_le_momentOverlapBound μ σ hμ hσ,
    hbound_val⟩

end GammaMomentFamily

/-! ### Section III.A: Beta moment-matching parametrization and total-variation overlap bounds -/

section BetaMomentFamily

/-- Admissible open moment cone
$\{(\mu, \sigma) \in \mathbb{R}^2 \mid 0 < \mu < 1,\; 0 < \sigma,\; \sigma^2 < \mu(1 - \mu)\}$
of mean and standard deviation pairs realized by non-degenerate Beta distributions on $(0, 1)$. -/
def betaMomentCone : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 ^ 2 < p.1 * (1 - p.1)}

/-- Definitional unfolding of `betaMomentCone`. -/
theorem betaMomentCone_def :
    betaMomentCone =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 ^ 2 < p.1 * (1 - p.1)} := by rfl

@[simp, grind =]
theorem mem_betaMomentCone_iff {p : ℝ × ℝ} :
    p ∈ betaMomentCone ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 ^ 2 < p.1 * (1 - p.1) := by rfl

/-- For positive shape parameters $a > 0$ and $b > 0$, the Beta mean $\mu = a / (a + b)$ and
standard deviation $\sigma = \sqrt{ab / ((a + b)^2 (a + b + 1))}$ belong to `betaMomentCone`. -/
theorem mk_mem_betaMomentCone_of_shape_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / (a + b), √(a * b / ((a + b) ^ 2 * (a + b + 1)))) ∈ betaMomentCone := by
  have hab : 0 < a + b := add_pos ha hb
  have hab1 : 0 < a + b + 1 := by linarith
  have hv : 0 < a * b / ((a + b) ^ 2 * (a + b + 1)) := by positivity
  rw [mem_betaMomentCone_iff]
  refine ⟨div_pos ha hab, (div_lt_one hab).mpr (lt_add_of_pos_right a hb),
    Real.sqrt_pos.mpr hv, ?_⟩
  rw [Real.sq_sqrt hv.le]
  have hprod : a / (a + b) * (1 - a / (a + b)) = a * b / (a + b) ^ 2 := by
    field_simp
    ring
  rw [hprod]
  exact div_lt_div_of_pos_left (mul_pos ha hb) (pow_pos hab 2)
    (lt_mul_of_one_lt_right (pow_pos hab 2) (by linarith))

/-- For positive shape parameters $a > 0$ and $b > 0$, the pair of mean and standard deviation of
`betaMeasure a b` belongs to `betaMomentCone`. -/
theorem moments_betaMeasure_mem_betaMomentCone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ y, y ∂betaMeasure a b, √(variance id (betaMeasure a b))) ∈ betaMomentCone := by
  rw [TauCeti.Probability.integral_id_betaMeasure ha hb,
    TauCeti.Probability.variance_id_betaMeasure ha hb]
  exact mk_mem_betaMomentCone_of_shape_pos ha hb

/-- First Beta shape parameter $a = \mu(\mu - \mu^2 - \sigma^2) / \sigma^2$ matching mean $\mu$
and standard deviation $\sigma$. -/
noncomputable def betaFirstShapeFromMoments (μ σ : ℝ) : ℝ :=
  μ * (μ - μ ^ 2 - σ ^ 2) / σ ^ 2

/-- Definitional unfolding of `betaFirstShapeFromMoments`. -/
theorem betaFirstShapeFromMoments_def (μ σ : ℝ) :
    betaFirstShapeFromMoments μ σ = μ * (μ - μ ^ 2 - σ ^ 2) / σ ^ 2 := by rfl

/-- Second Beta shape parameter $b = a(1 - \mu) / \mu$ matching mean $\mu$ and standard deviation
$\sigma$, where $a = \mathrm{betaFirstShapeFromMoments}(\mu, \sigma)$. -/
noncomputable def betaSecondShapeFromMoments (μ σ : ℝ) : ℝ :=
  betaFirstShapeFromMoments μ σ * (1 - μ) / μ

/-- Definitional unfolding of `betaSecondShapeFromMoments`. -/
theorem betaSecondShapeFromMoments_def (μ σ : ℝ) :
    betaSecondShapeFromMoments μ σ = betaFirstShapeFromMoments μ σ * (1 - μ) / μ := by rfl

/-- For $\mu > 0$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$, the first Beta shape parameter
`betaFirstShapeFromMoments μ σ` is strictly positive. -/
theorem betaFirstShapeFromMoments_pos {μ σ : ℝ} (hμ₀ : 0 < μ) (hσ : 0 < σ)
    (hvar : σ ^ 2 < μ * (1 - μ)) :
    0 < betaFirstShapeFromMoments μ σ := by
  rw [betaFirstShapeFromMoments_def]
  have hnum : 0 < μ - μ ^ 2 - σ ^ 2 := by nlinarith
  exact div_pos (mul_pos hμ₀ hnum) (pow_pos hσ 2)

/-- For $0 < \mu < 1$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$, the second Beta shape parameter
`betaSecondShapeFromMoments μ σ` is strictly positive. -/
theorem betaSecondShapeFromMoments_pos {μ σ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hσ : 0 < σ)
    (hvar : σ ^ 2 < μ * (1 - μ)) :
    0 < betaSecondShapeFromMoments μ σ := by
  have ha : 0 < betaFirstShapeFromMoments μ σ := betaFirstShapeFromMoments_pos hμ₀ hσ hvar
  rw [betaSecondShapeFromMoments_def]
  exact div_pos (mul_pos ha (sub_pos.mpr hμ₁)) hμ₀

/-- Sharpness of the variance upper bound $\sigma^2 < \mu(1 - \mu)$: whenever $\mu \ge 0$ and
$\mu(1 - \mu) \le \sigma^2$, the recovered shape parameter `betaFirstShapeFromMoments μ σ` is
nonpositive. -/
theorem betaFirstShapeFromMoments_nonpos_of_le {μ σ : ℝ}
    (hμ : 0 ≤ μ) (hvar : μ * (1 - μ) ≤ σ ^ 2) :
    betaFirstShapeFromMoments μ σ ≤ 0 := by
  rw [betaFirstShapeFromMoments_def]
  have hsub : μ - μ ^ 2 - σ ^ 2 ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ hsub) (sq_nonneg σ)

/-- Exact positivity criterion: for $\mu > 0$ and $\sigma > 0$,
`0 < betaFirstShapeFromMoments μ σ` holds if and only if $\sigma^2 < \mu(1 - \mu)$. -/
theorem betaFirstShapeFromMoments_pos_iff {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    0 < betaFirstShapeFromMoments μ σ ↔ σ ^ 2 < μ * (1 - μ) := by
  refine ⟨fun hpos ↦ ?_, betaFirstShapeFromMoments_pos hμ hσ⟩
  by_contra hle
  exact (not_le_of_gt hpos) (betaFirstShapeFromMoments_nonpos_of_le hμ.le (not_lt.mp hle))

private lemma betaShapes_sum_eq {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0) :
    betaFirstShapeFromMoments μ σ + betaSecondShapeFromMoments μ σ =
      (μ - μ ^ 2 - σ ^ 2) / σ ^ 2 := by
  rw [betaSecondShapeFromMoments_def, betaFirstShapeFromMoments_def]
  field_simp
  ring

private lemma betaShapes_sum_add_one_eq {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ≠ 0) :
    betaFirstShapeFromMoments μ σ + betaSecondShapeFromMoments μ σ + 1 =
      μ * (1 - μ) / σ ^ 2 := by
  rw [betaShapes_sum_eq hμ hσ]
  field_simp
  ring

/-- Evaluating `betaFirstShapeFromMoments` at the Beta mean $a / (a + b)$ and standard deviation
$\sqrt{ab / ((a + b)^2 (a + b + 1))}$ recovers $a > 0$ for $b > 0$. -/
theorem betaFirstShapeFromMoments_of_shape_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaFirstShapeFromMoments (a / (a + b))
      √(a * b / ((a + b) ^ 2 * (a + b + 1))) = a := by
  have hab : 0 < a + b := add_pos ha hb
  have hab1 : 0 < a + b + 1 := by linarith
  have hv : 0 < a * b / ((a + b) ^ 2 * (a + b + 1)) := by positivity
  rw [betaFirstShapeFromMoments_def, Real.sq_sqrt hv.le]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hab0 : a + b ≠ 0 := hab.ne'
  have hab10 : a + b + 1 ≠ 0 := hab1.ne'
  field_simp
  ring

/-- Evaluating `betaSecondShapeFromMoments` at the Beta mean $a / (a + b)$ and standard deviation
$\sqrt{ab / ((a + b)^2 (a + b + 1))}$ recovers $b > 0$ for $a > 0$. -/
theorem betaSecondShapeFromMoments_of_shape_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaSecondShapeFromMoments (a / (a + b))
      √(a * b / ((a + b) ^ 2 * (a + b + 1))) = b := by
  have hab : 0 < a + b := add_pos ha hb
  rw [betaSecondShapeFromMoments_def, betaFirstShapeFromMoments_of_shape_pos ha hb]
  have ha0 : a ≠ 0 := ha.ne'
  have hab0 : a + b ≠ 0 := hab.ne'
  field_simp
  ring

/-- Moment-parametrized Beta measure on $\mathbb{R}$ with shape parameters
`betaFirstShapeFromMoments μ σ` and `betaSecondShapeFromMoments μ σ`. -/
noncomputable def betaMomentMeasure (μ σ : ℝ) : Measure ℝ :=
  betaMeasure (betaFirstShapeFromMoments μ σ) (betaSecondShapeFromMoments μ σ)

/-- Definitional unfolding of `betaMomentMeasure`. -/
theorem betaMomentMeasure_def (μ σ : ℝ) :
    betaMomentMeasure μ σ =
      betaMeasure (betaFirstShapeFromMoments μ σ) (betaSecondShapeFromMoments μ σ) := by rfl

/-- At the Bernoulli variance boundary $\sigma^2 = \mu(1 - \mu)$, the first shape parameter
vanishes and `betaMomentMeasure μ σ` degenerates to the zero measure. -/
theorem betaMomentMeasure_eq_zero_of_sq_eq {μ σ : ℝ} (hvar : σ ^ 2 = μ * (1 - μ)) :
    betaMomentMeasure μ σ = 0 := by
  have ha0 : betaFirstShapeFromMoments μ σ = 0 := by
    rw [betaFirstShapeFromMoments_def, show μ - μ ^ 2 - σ ^ 2 = 0 by linarith, mul_zero, zero_div]
  rw [betaMomentMeasure_def, ha0, TauCeti.Probability.betaMeasure_zero_left]

/-- For $0 < \mu < 1$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$, `betaMomentMeasure μ σ` is a
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_betaMomentMeasure {μ σ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hσ : 0 < σ) (hvar : σ ^ 2 < μ * (1 - μ)) :
    IsProbabilityMeasure (betaMomentMeasure μ σ) := by
  rw [betaMomentMeasure_def]
  exact isProbabilityMeasureBeta (betaFirstShapeFromMoments_pos hμ₀ hσ hvar)
    (betaSecondShapeFromMoments_pos hμ₀ hμ₁ hσ hvar)

/-- For $0 < \mu < 1$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$, the identity map belongs to
$L^2(\mathrm{betaMomentMeasure}\ \mu\ \sigma)$. -/
theorem memLp_id_betaMomentMeasure {μ σ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hσ : 0 < σ) (hvar : σ ^ 2 < μ * (1 - μ)) :
    MemLp id 2 (betaMomentMeasure μ σ) := by
  rw [betaMomentMeasure_def]
  have hprob : IsProbabilityMeasure
      (betaMeasure (betaFirstShapeFromMoments μ σ) (betaSecondShapeFromMoments μ σ)) :=
    isProbabilityMeasureBeta (betaFirstShapeFromMoments_pos hμ₀ hσ hvar)
      (betaSecondShapeFromMoments_pos hμ₀ hμ₁ hσ hvar)
  exact memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _)
    measurable_id.aestronglyMeasurable 2

/-- Exact first-moment recovery: for $0 < \mu < 1$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$,
the mean of `betaMomentMeasure μ σ` equals $\mu$. -/
@[simp, grind =]
theorem integral_id_betaMomentMeasure {μ σ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hσ : 0 < σ) (hvar : σ ^ 2 < μ * (1 - μ)) :
    ∫ y, y ∂betaMomentMeasure μ σ = μ := by
  have ha := betaFirstShapeFromMoments_pos hμ₀ hσ hvar
  have hb := betaSecondShapeFromMoments_pos hμ₀ hμ₁ hσ hvar
  rw [betaMomentMeasure_def, TauCeti.Probability.integral_id_betaMeasure ha hb,
    betaShapes_sum_eq hμ₀.ne' hσ.ne', betaFirstShapeFromMoments_def]
  have hsub : μ - μ ^ 2 - σ ^ 2 ≠ 0 := by linarith
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp

/-- Exact variance recovery: for $0 < \mu < 1$, $\sigma > 0$, and $\sigma^2 < \mu(1 - \mu)$, the
variance of `betaMomentMeasure μ σ` equals $\sigma^2$. -/
@[simp, grind =]
theorem variance_id_betaMomentMeasure {μ σ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hσ : 0 < σ) (hvar : σ ^ 2 < μ * (1 - μ)) :
    variance id (betaMomentMeasure μ σ) = σ ^ 2 := by
  have ha := betaFirstShapeFromMoments_pos hμ₀ hσ hvar
  have hb := betaSecondShapeFromMoments_pos hμ₀ hμ₁ hσ hvar
  rw [betaMomentMeasure_def, TauCeti.Probability.variance_id_betaMeasure ha hb,
    betaShapes_sum_add_one_eq hμ₀.ne' hσ.ne', betaShapes_sum_eq hμ₀.ne' hσ.ne',
    betaSecondShapeFromMoments_def, betaFirstShapeFromMoments_def]
  have hsub : μ - μ ^ 2 - σ ^ 2 ≠ 0 := by linarith
  have h1μ : 1 - μ ≠ 0 := (sub_pos.mpr hμ₁).ne'
  have hμ_ne : μ ≠ 0 := hμ₀.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  field_simp

/-- Representation of `betaMomentMeasure μ σ` as Lebesgue measure weighted by `betaPDFReal`. -/
theorem betaMomentMeasure_eq_withDensity (μ σ : ℝ) :
    betaMomentMeasure μ σ =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal
          (betaPDFReal (betaFirstShapeFromMoments μ σ) (betaSecondShapeFromMoments μ σ) y)) := by
  rw [betaMomentMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]

/-- Every positive-shape Beta law `betaMeasure a b` ($a > 0, b > 0$) coincides with
`betaMomentMeasure` evaluated at its mean and standard deviation. -/
theorem betaMeasure_eq_betaMomentMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaMeasure a b =
      betaMomentMeasure (a / (a + b)) √(a * b / ((a + b) ^ 2 * (a + b + 1))) := by
  rw [betaMomentMeasure_def, betaFirstShapeFromMoments_of_shape_pos ha hb,
    betaSecondShapeFromMoments_of_shape_pos ha hb]

/-- Two `betaMomentMeasure` laws with $0 < \mu_i < 1$, $\sigma_i > 0$, and
$\sigma_i^2 < \mu_i(1 - \mu_i)$ coincide if and only if their means and standard deviations
coincide. -/
theorem betaMomentMeasure_ext_iff {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hσ₁ : 0 < σ₁) (hvar₁ : σ₁ ^ 2 < μ₁ * (1 - μ₁))
    (hμ₂₀ : 0 < μ₂) (hμ₂₁ : μ₂ < 1) (hσ₂ : 0 < σ₂) (hvar₂ : σ₂ ^ 2 < μ₂ * (1 - μ₂)) :
    betaMomentMeasure μ₁ σ₁ = betaMomentMeasure μ₂ σ₂ ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hμ : μ₁ = μ₂ := by
    calc μ₁ = ∫ y, y ∂betaMomentMeasure μ₁ σ₁ :=
          (integral_id_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁).symm
      _ = ∫ y, y ∂betaMomentMeasure μ₂ σ₂ := by rw [h]
      _ = μ₂ := integral_id_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂
  have hv : σ₁ ^ 2 = σ₂ ^ 2 := by
    calc σ₁ ^ 2 = variance id (betaMomentMeasure μ₁ σ₁) :=
          (variance_id_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁).symm
      _ = variance id (betaMomentMeasure μ₂ σ₂) := by rw [h]
      _ = σ₂ ^ 2 := variance_id_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂
  exact ⟨hμ, (sq_eq_sq₀ hσ₁.le hσ₂.le).mp hv⟩

/-- Bundled bijection between positive Beta shape parameter pairs
$(a, b) \in (0, \infty) \times (0, \infty)$ and admissible Beta mean-standard-deviation pairs
$(\mu, \sigma) \in \mathrm{betaMomentCone}$. -/
noncomputable def betaMomentEquiv :
    (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) ≃ betaMomentCone where
  toFun p :=
    ⟨((p.1 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)),
      √((p.1 : ℝ) * (p.2 : ℝ) /
        (((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 * ((p.1 : ℝ) + (p.2 : ℝ) + 1)))),
     mk_mem_betaMomentCone_of_shape_pos p.1.2 p.2.2⟩
  invFun q :=
    (⟨betaFirstShapeFromMoments (q : ℝ × ℝ).1 (q : ℝ × ℝ).2,
        betaFirstShapeFromMoments_pos q.2.1 q.2.2.2.1 q.2.2.2.2⟩,
     ⟨betaSecondShapeFromMoments (q : ℝ × ℝ).1 (q : ℝ × ℝ).2,
        betaSecondShapeFromMoments_pos q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2⟩)
  left_inv p := by
    ext <;> dsimp
    · exact betaFirstShapeFromMoments_of_shape_pos p.1.2 p.2.2
    · exact betaSecondShapeFromMoments_of_shape_pos p.1.2 p.2.2
  right_inv q := by
    rcases q with ⟨⟨μ, σ⟩, hμ₀, hμ₁, hσ, hvar⟩
    have ha := betaFirstShapeFromMoments_pos hμ₀ hσ hvar
    have hb := betaSecondShapeFromMoments_pos hμ₀ hμ₁ hσ hvar
    ext <;> dsimp
    · rw [← TauCeti.Probability.integral_id_betaMeasure ha hb, ← betaMomentMeasure_def,
        integral_id_betaMomentMeasure hμ₀ hμ₁ hσ hvar]
    · rw [← TauCeti.Probability.variance_id_betaMeasure ha hb, ← betaMomentMeasure_def,
        variance_id_betaMomentMeasure hμ₀ hμ₁ hσ hvar, Real.sqrt_sq hσ.le]

@[simp, grind =]
theorem betaMomentEquiv_apply (p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    betaMomentEquiv p =
      ⟨((p.1 : ℝ) / ((p.1 : ℝ) + (p.2 : ℝ)),
        √((p.1 : ℝ) * (p.2 : ℝ) /
          (((p.1 : ℝ) + (p.2 : ℝ)) ^ 2 * ((p.1 : ℝ) + (p.2 : ℝ) + 1)))),
       mk_mem_betaMomentCone_of_shape_pos p.1.2 p.2.2⟩ := by rfl

@[simp, grind =]
theorem betaMomentEquiv_symm_apply (q : betaMomentCone) :
    betaMomentEquiv.symm q =
      (⟨betaFirstShapeFromMoments (q : ℝ × ℝ).1 (q : ℝ × ℝ).2,
          betaFirstShapeFromMoments_pos (mem_betaMomentCone_iff.mp q.2).1
            (mem_betaMomentCone_iff.mp q.2).2.2.1 (mem_betaMomentCone_iff.mp q.2).2.2.2⟩,
       ⟨betaSecondShapeFromMoments (q : ℝ × ℝ).1 (q : ℝ × ℝ).2,
          betaSecondShapeFromMoments_pos (mem_betaMomentCone_iff.mp q.2).1
            (mem_betaMomentCone_iff.mp q.2).2.1 (mem_betaMomentCone_iff.mp q.2).2.2.1
            (mem_betaMomentCone_iff.mp q.2).2.2.2⟩) := by rfl

private lemma integrable_betaPDFReal_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) volume := by
  have h1 := (TauCeti.Probability.integrable_betaMeasure_iff (E := ℝ) ha hb
    (g := fun _ ↦ (1 : ℝ))).mp (by
      have hprob := isProbabilityMeasureBeta ha hb
      exact integrable_const 1)
  simpa only [smul_eq_mul, mul_one] using h1

private lemma integral_betaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, betaPDFReal a b y = 1 := by
  have hprob : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h1 := TauCeti.Probability.integral_betaMeasure_eq ha hb (fun _ : ℝ ↦ (1 : ℝ))
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- Complementarity between normalized total variation distance on `betaMomentMeasure` and the
Lebesgue common area of the corresponding `betaPDFReal` densities for $0 < \mu_i < 1$,
$\sigma_i > 0$, and $\sigma_i^2 < \mu_i(1 - \mu_i)$. -/
theorem one_sub_probTvDist_betaMomentMeasure_eq_densityCommonArea {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hσ₁ : 0 < σ₁) (hvar₁ : σ₁ ^ 2 < μ₁ * (1 - μ₁))
    (hμ₂₀ : 0 < μ₂) (hμ₂₁ : μ₂ < 1) (hσ₂ : 0 < σ₂) (hvar₂ : σ₂ ^ 2 < μ₂ * (1 - μ₂)) :
    1 - probTvDist (betaMomentMeasure μ₁ σ₁) (betaMomentMeasure μ₂ σ₂) =
      densityCommonArea volume
        (betaPDFReal (betaFirstShapeFromMoments μ₁ σ₁) (betaSecondShapeFromMoments μ₁ σ₁))
        (betaPDFReal (betaFirstShapeFromMoments μ₂ σ₂) (betaSecondShapeFromMoments μ₂ σ₂)) := by
  have ha₁ := betaFirstShapeFromMoments_pos hμ₁₀ hσ₁ hvar₁
  have hb₁ := betaSecondShapeFromMoments_pos hμ₁₀ hμ₁₁ hσ₁ hvar₁
  have ha₂ := betaFirstShapeFromMoments_pos hμ₂₀ hσ₂ hvar₂
  have hb₂ := betaSecondShapeFromMoments_pos hμ₂₀ hμ₂₁ hσ₂ hvar₂
  rw [betaMomentMeasure_eq_withDensity, betaMomentMeasure_eq_withDensity]
  exact one_sub_probTvDist_withDensity_eq_densityCommonArea volume
    (measurable_betaPDFReal _ _) (measurable_betaPDFReal _ _)
    (TauCeti.Probability.betaPDFReal_nonneg ha₁ hb₁)
    (TauCeti.Probability.betaPDFReal_nonneg ha₂ hb₂)
    (integrable_betaPDFReal_of_pos ha₁ hb₁) (integrable_betaPDFReal_of_pos ha₂ hb₂)
    (integral_betaPDFReal_eq_one ha₁ hb₁) (integral_betaPDFReal_eq_one ha₂ hb₂)

/-- Single-pair closed-form moment overlap bound for two moment-matched Beta probability laws with
$0 < \mu_i < 1$, $\sigma_i > 0$, and $\sigma_i^2 < \mu_i(1 - \mu_i)$. -/
theorem one_sub_probTvDist_betaMomentMeasure_le {μ₁ σ₁ μ₂ σ₂ : ℝ}
    (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hσ₁ : 0 < σ₁) (hvar₁ : σ₁ ^ 2 < μ₁ * (1 - μ₁))
    (hμ₂₀ : 0 < μ₂) (hμ₂₁ : μ₂ < 1) (hσ₂ : 0 < σ₂) (hvar₂ : σ₂ ^ 2 < μ₂ * (1 - μ₂)) :
    1 - probTvDist (betaMomentMeasure μ₁ σ₁) (betaMomentMeasure μ₂ σ₂) ≤
      momentOverlapPair μ₁ σ₁ μ₂ σ₂ := by
  have hprob₁ : IsProbabilityMeasure (betaMomentMeasure μ₁ σ₁) :=
    isProbabilityMeasure_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁
  have hprob₂ : IsProbabilityMeasure (betaMomentMeasure μ₂ σ₂) :=
    isProbabilityMeasure_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂
  exact one_sub_probTvDist_le_momentOverlapPair
    (memLp_id_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁)
    (memLp_id_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂)
    (integral_id_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁)
    (integral_id_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂)
    (variance_id_betaMomentMeasure hμ₁₀ hμ₁₁ hσ₁ hvar₁)
    (variance_id_betaMomentMeasure hμ₂₀ hμ₂₁ hσ₂ hvar₂)
    (by positivity)

/-- Closed-form first- and second-moment upper bound on the pairwise common area across an
$(n_f + 1)$-family of moment-matched Beta output distributions with $0 < \mu_i < 1$,
$\sigma_i > 0$, and $\sigma_i^2 < \mu_i(1 - \mu_i)$. -/
theorem pairwiseCommonArea_betaMomentMeasure_le_momentOverlapBound {n_f : ℕ}
    (μ σ : Fin (n_f + 1) → ℝ) (hμ₀ : ∀ i, 0 < μ i) (hμ₁ : ∀ i, μ i < 1)
    (hσ : ∀ i, 0 < σ i) (hvar : ∀ i, σ i ^ 2 < μ i * (1 - μ i)) :
    pairwiseCommonArea (fun i ↦ betaMomentMeasure (μ i) (σ i)) ≤
      momentOverlapBound μ σ := by
  have hprob : ∀ i, IsProbabilityMeasure (betaMomentMeasure (μ i) (σ i)) :=
    fun i ↦ isProbabilityMeasure_betaMomentMeasure (hμ₀ i) (hμ₁ i) (hσ i) (hvar i)
  exact pairwiseCommonArea_le_momentOverlapBound
    (fun i ↦ betaMomentMeasure (μ i) (σ i))
    (fun i ↦ memLp_id_betaMomentMeasure (hμ₀ i) (hμ₁ i) (hσ i) (hvar i))
    (fun i ↦ integral_id_betaMomentMeasure (hμ₀ i) (hμ₁ i) (hσ i) (hvar i))
    (fun i ↦ variance_id_betaMomentMeasure (hμ₀ i) (hμ₁ i) (hσ i) (hvar i))
    (fun i _ _ ↦ by have := hσ i; positivity)

/-- Explicit index-range and density formulation of the Beta pairwise common-area bound over
$0 \le i < j \le n_f$ for sequences satisfying $0 < \mu_i < 1$, $\sigma_i > 0$, and
$\sigma_i^2 < \mu_i(1 - \mu_i)$ for all $i < n_f + 1$. -/
theorem sum_one_sub_probTvDist_betaPDFReal_le {n_f : ℕ} (μ σ : ℕ → ℝ)
    (hμ₀ : ∀ i < n_f + 1, 0 < μ i) (hμ₁ : ∀ i < n_f + 1, μ i < 1)
    (hσ : ∀ i < n_f + 1, 0 < σ i) (hvar : ∀ i < n_f + 1, σ i ^ 2 < μ i * (1 - μ i)) :
    (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 - probTvDist
          (volume.withDensity (fun y ↦ ENNReal.ofReal
            (betaPDFReal (betaFirstShapeFromMoments (μ i) (σ i))
              (betaSecondShapeFromMoments (μ i) (σ i)) y)))
          (volume.withDensity (fun y ↦ ENNReal.ofReal
            (betaPDFReal (betaFirstShapeFromMoments (μ j) (σ j))
              (betaSecondShapeFromMoments (μ j) (σ j)) y))))) ≤
      ∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
        (1 / 2 + (2 * μ i * μ j + σ i ^ 2 + σ j ^ 2) /
          (2 * (μ i ^ 2 + μ j ^ 2 + σ i ^ 2 + σ j ^ 2))) := by
  have hlhs :
      (∑ i ∈ Finset.range n_f, ∑ j ∈ Finset.Ico (i + 1) (n_f + 1),
          (1 - probTvDist
            (volume.withDensity (fun y ↦ ENNReal.ofReal
              (betaPDFReal (betaFirstShapeFromMoments (μ i) (σ i))
                (betaSecondShapeFromMoments (μ i) (σ i)) y)))
            (volume.withDensity (fun y ↦ ENNReal.ofReal
              (betaPDFReal (betaFirstShapeFromMoments (μ j) (σ j))
                (betaSecondShapeFromMoments (μ j) (σ j)) y))))) =
        pairwiseCommonArea (fun i : Fin (n_f + 1) ↦ betaMomentMeasure (μ i) (σ i)) := by
    rw [pairwiseCommonArea_eq_sum_range_Ico (fun k ↦ betaMomentMeasure (μ k) (σ k))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [betaMomentMeasure_eq_withDensity (μ i) (σ i),
      betaMomentMeasure_eq_withDensity (μ j) (σ j)]
  simp_rw [← momentOverlapPair_def]
  rw [hlhs, ← momentOverlapBound_eq_sum_range_Ico μ σ]
  exact pairwiseCommonArea_betaMomentMeasure_le_momentOverlapBound
    (fun i ↦ μ i) (fun i ↦ σ i)
    (fun i ↦ hμ₀ i i.2) (fun i ↦ hμ₁ i i.2) (fun i ↦ hσ i i.2) (fun i ↦ hvar i i.2)

/-- Concrete non-vacuity witness on three distinct Beta models (`n_f = 2`) with means
$\mu = (1/4, 1/2, 3/4)$ and standard deviations $\sigma = (1/8, 1/8, 1/8)$ (corresponding to
$\mathrm{Beta}(11/4, 33/4)$, $\mathrm{Beta}(15/2, 15/2)$, and $\mathrm{Beta}(33/4, 11/4)$): all
moment-cone inequalities hold and the moment overlap bound equals
$5575 / 2079 < 3 = \binom{3}{2}$. -/
theorem pairwiseCommonArea_betaMomentMeasure_fin3_witness :
    let μ : Fin (2 + 1) → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let σ : Fin (2 + 1) → ℝ := ![1 / 8, 1 / 8, 1 / 8]
    (∀ i, (μ i, σ i) ∈ betaMomentCone) ∧
      (∀ i, 0 < μ i ∧ μ i < 1 ∧ 0 < σ i ∧ σ i ^ 2 < μ i * (1 - μ i)) ∧
      (∀ i j, i ≠ j →
        betaMomentMeasure (μ i) (σ i) ≠ betaMomentMeasure (μ j) (σ j)) ∧
      0 ≤ pairwiseCommonArea (fun i ↦ betaMomentMeasure (μ i) (σ i)) ∧
      pairwiseCommonArea (fun i ↦ betaMomentMeasure (μ i) (σ i)) ≤ 5575 / 2079 ∧
      momentOverlapBound μ σ = 5575 / 2079 := by
  intro μ σ
  have hineq : ∀ i, 0 < μ i ∧ μ i < 1 ∧ 0 < σ i ∧ σ i ^ 2 < μ i * (1 - μ i) := by
    intro i; fin_cases i <;> norm_num [μ, σ]
  have hcone : ∀ i, (μ i, σ i) ∈ betaMomentCone := fun i ↦ hineq i
  have hμ₀ : ∀ i, 0 < μ i := fun i ↦ (hineq i).1
  have hμ₁ : ∀ i, μ i < 1 := fun i ↦ (hineq i).2.1
  have hσ : ∀ i, 0 < σ i := fun i ↦ (hineq i).2.2.1
  have hvar : ∀ i, σ i ^ 2 < μ i * (1 - μ i) := fun i ↦ (hineq i).2.2.2
  have hprob : ∀ i, IsProbabilityMeasure (betaMomentMeasure (μ i) (σ i)) :=
    fun i ↦ isProbabilityMeasure_betaMomentMeasure (hμ₀ i) (hμ₁ i) (hσ i) (hvar i)
  have hdist : ∀ i j, i ≠ j →
      betaMomentMeasure (μ i) (σ i) ≠ betaMomentMeasure (μ j) (σ j) := by
    intro i j hij heq
    have hμ_eq := ((betaMomentMeasure_ext_iff
      (hμ₀ i) (hμ₁ i) (hσ i) (hvar i) (hμ₀ j) (hμ₁ j) (hσ j) (hvar j)).mp heq).1
    refine hij ?_
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [μ] at hμ_eq
  have hbound_val : momentOverlapBound μ σ = 5575 / 2079 := by
    have hμ_ext : μ = fun k : Fin 3 ↦ (fun n : ℕ ↦ ((n : ℝ) + 1) / 4) k.1 := by
      ext i; fin_cases i <;> norm_num [μ]
    have hσ_ext : σ = fun k : Fin 3 ↦ (fun _ : ℕ ↦ (1 / 8 : ℝ)) k.1 := by
      ext i; fin_cases i <;> norm_num [σ]
    rw [hμ_ext, hσ_ext,
      momentOverlapBound_eq_sum_range_Ico (n_f := 2)
        (fun n : ℕ ↦ ((n : ℝ) + 1) / 4) (fun _ : ℕ ↦ (1 / 8 : ℝ))]
    simp only [momentOverlapPair_def]
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top]
  exact ⟨hcone, hineq, hdist,
    pairwiseCommonArea_nonneg (fun i ↦ betaMomentMeasure (μ i) (σ i)),
    hbound_val ▸ pairwiseCommonArea_betaMomentMeasure_le_momentOverlapBound μ σ hμ₀ hμ₁ hσ hvar,
    hbound_val⟩

end BetaMomentFamily

end Papers.arxiv_2108_05091
