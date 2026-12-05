module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xingdong Feng, Yuan Gao, Jian Huang, Yuling Jiao, Xu Liu,
"Relative Entropy Gradient Sampler for Unnormalized Distributions",
arXiv:2110.02787 (v1), https://arxiv.org/abs/2110.02787.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2110_02787.BregmanRatioEstimation
public import Papers.arxiv_2110_02787.RelativeEntropyFlow

/-!
# Gaussian Mixture Benchmarks, Experimental Models, and Intended-Domain Non-Vacuity

This module formalizes the one-dimensional and multivariate Gaussian mixture benchmark densities
(Scenarios 1–16), the unequal-weight multimodal mixture configurations, the moment and cosine test
functions and Monte Carlo estimators, the autoregressive covariance family, the Bayesian logistic
regression posterior model, the LeakyReLU network activation, and joint intended-domain
non-vacuity theorems instantiating the relative entropy gradient flow and logarithmic Bregman score
optimality theory on concrete continuous densities over $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

* `Papers.arxiv_2110_02787.gaussianDensity1D`: the one-dimensional Gaussian
  density $f(x; m, \sigma^2) = (2\pi\sigma^2)^{-1/2}\exp(-(x-m)^2/(2\sigma^2))$, together with its
  Lebesgue integrability (`integrable_gaussianDensity1D`), first-moment integrability
  (`integrable_mul_gaussianDensity1D`), unit normalization
  (`normalizingConstant_gaussianDensity1D`), exact logarithmic density ratio
  (`trueLogDensityRatio_gaussianDensity1D_same_var`), exact REGS velocity drift
  (`deriv_trueLogDensityRatio_gaussianDensity1D_same_var`), and exact one-step mode transport
  (`eulerStep_gaussianDensity1D_mode`).
* `Papers.arxiv_2110_02787.isotropicGaussianDensity` and
  `Papers.arxiv_2110_02787.mixtureDensity`: $d$-dimensional isotropic Gaussian
  component densities on `EuclideanSpace ℝ (Fin d)` and finite weighted mixture densities.
* `Papers.arxiv_2110_02787.scenario1Density` through
  `Papers.arxiv_2110_02787.scenario11Density`, and
  `Papers.arxiv_2110_02787.scenario12Center` through
  `Papers.arxiv_2110_02787.scenario16Moon2`: the sixteen benchmark density and
  manifold center configurations from Appendix C, together with unequal-weight mixtures
  (`scenario4UnequalDensity`, `scenario5UnequalWeight`, `scenario5UnequalDensity`,
  `scenario9UnequalWeight`).
* `Papers.arxiv_2110_02787.testMoment1`,
  `Papers.arxiv_2110_02787.testMoment2`,
  `Papers.arxiv_2110_02787.testMGF`,
  `Papers.arxiv_2110_02787.testCosine`, and
  `Papers.arxiv_2110_02787.monteCarloEstimate`: experimental evaluation test
  functions and sample-average estimator.
* `Papers.arxiv_2110_02787.ar1CovarianceMatrix`: the $d \times d$ autoregressive
  covariance matrix $\Sigma_{i,j} = \rho^{|i-j|}$, with symmetry and unit diagonal.
* `Papers.arxiv_2110_02787.logisticSigmoid` and
  `Papers.arxiv_2110_02787.bayesianLogisticPosterior`: the logistic link function
  and unnormalized hierarchical Bayesian logistic regression posterior density.
* `Papers.arxiv_2110_02787.leakyReLU`: the LeakyReLU activation function and its
  continuity (`continuous_leakyReLU`).
* `Papers.arxiv_2110_02787.thm1_gaussianDensity1D_optimal`,
  `Papers.arxiv_2110_02787.bregmanLogScore_gaussianDensity1D_shift_sub`, and
  `Papers.arxiv_2110_02787.velocityField_normalizedDensity_scenario1_eq`:
  joint intended-domain non-vacuity and closed-form excess Bregman risk theorems on concrete
  Gaussian and bimodal Gaussian mixture densities over $(\mathbb{R}, \mathrm{volume})$.

## Source correspondence

* Section 6 (``, lines 524–919):
  * Section 6.1 (lines 531–782, Table ``):
    `scenario5UnequalWeight`, `sum_scenario5UnequalWeight`, `scenario5UnequalDensity`,
    `testMoment1`, `testMoment2`, `testCosine`, `monteCarloEstimate`.
  * Section 6.2 (lines 785–812, Figure ``): `ar1CovarianceMatrix`,
    `ar1CovarianceMatrix_isSymm`, `ar1CovarianceMatrix_diag`, `testMGF`.
  * Section 6.3 (lines 814–851): `logisticSigmoid`, `bayesianLogisticPosterior`,
    `bayesianLogisticPosterior_pos`.
* Appendix C (`Gaussian mixture distributions`, lines 996–1089):
  * Multivariate and 1D Gaussian density formula (lines 998–1002): `gaussianDensity1D`,
    `isotropicGaussianDensity`, `mixtureDensity`.
  * Scenarios 1–3 (lines 1011–1028): `scenario1Density`, `scenario2Density`, `scenario3Density`.
  * Scenarios 4–11 (lines 1030–1078): `scenario4Density`, `scenario5Mode`, `scenario5Density`,
    `scenario6Mode`, `scenario6Density`, `scenario7Mode`, `scenario7Density`, `scenario8Density`,
    `scenario9Mode`, `scenario9Density`, `scenario10Mode`, `scenario10Density`,
    `scenario11Mode`, `scenario11Density`.
  * Scenarios 12–16 (lines 1080–1089): `scenario12Center`, `scenario13InnerCenter`,
    `scenario13OuterCenter`, `scenario14Center`, `scenario15Center1`, `scenario15Center2`,
    `scenario16Moon1`, `scenario16Moon2`.
* Appendix D (`Experimental setting`, lines 1092–1239, Table ``):
  `leakyReLU`, `continuous_leakyReLU`.
* Appendix E (lines 1240–2182; Figure 8, lines 1615–1710; Figure 9, lines 1714–1809;
  Figure 10, lines 1812–1907): `scenario4UnequalDensity`, `scenario5UnequalWeight`,
  `scenario5UnequalDensity`, `scenario9UnequalWeight`, `sum_scenario9UnequalWeight`.
-/

public section

open Real MeasureTheory Filter Set
open scoped BigOperators Real

namespace Papers.arxiv_2110_02787

/-! ### 1D Gaussian density, exact Lebesgue normalization, and exact REGS velocity drift -/

section Gaussian1D

/-- The one-dimensional Gaussian probability density function with mean $m \in \mathbb{R}$ and
variance $\sigma^2 > 0$:
$$f(x; m, \sigma^2) = \frac{1}{\sqrt{2\pi\sigma^2}}
  \exp\left(-\frac{(x - m)^2}{2\sigma^2}\right).$$ -/
noncomputable def gaussianDensity1D (m σSq : ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * σSq))

lemma gaussianDensity1D_def (m σSq : ℝ) :
    gaussianDensity1D m σSq =
      fun x ↦ (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * σSq)) := by
  rfl

@[simp, grind =]
lemma gaussianDensity1D_apply (m σSq : ℝ) (x : ℝ) :
    gaussianDensity1D m σSq x =
      (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * σSq)) := by
  rfl

/-- For $\sigma^2 > 0$, the one-dimensional Gaussian density is strictly positive everywhere. -/
lemma gaussianDensity1D_pos {m σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    0 < gaussianDensity1D m σSq x := by
  rw [gaussianDensity1D_apply]
  have h2pi : 0 < 2 * Real.pi * σSq := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr h2pi)) (Real.exp_pos _)

/-- For $\sigma^2 > 0$, the one-dimensional Gaussian density is non-negative everywhere. -/
lemma gaussianDensity1D_nonneg {m σSq : ℝ} (hσ : 0 < σSq) (x : ℝ) :
    0 ≤ gaussianDensity1D m σSq x :=
  (gaussianDensity1D_pos hσ x).le

/-- For $\sigma^2 > 0$, `gaussianDensity1D m σSq` is integrable with respect to Lebesgue measure on
$\mathbb{R}$. -/
theorem integrable_gaussianDensity1D (m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    Integrable (gaussianDensity1D m σSq) volume := by
  have hb : 0 < (2 * σSq)⁻¹ := inv_pos.mpr (by positivity)
  have hbase : Integrable (fun y : ℝ ↦ Real.exp (-(2 * σSq)⁻¹ * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hshift : Integrable (fun x : ℝ ↦ Real.exp (-(2 * σSq)⁻¹ * (x - m) ^ 2)) volume :=
    hbase.comp_sub_right m
  have hcongr : gaussianDensity1D m σSq =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(2 * σSq)⁻¹ * (x - m) ^ 2) := by
    ext x
    rw [gaussianDensity1D_apply]
    ring_nf
  rw [hcongr]
  exact hshift.const_mul _

/-- For $\sigma^2 > 0$, $x \mapsto x \cdot f(x; m, \sigma^2)$ is integrable with respect to
Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_mul_gaussianDensity1D (m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    Integrable (fun x : ℝ ↦ x * gaussianDensity1D m σSq x) volume := by
  have hb : 0 < (2 * σSq)⁻¹ := inv_pos.mpr (by positivity)
  have hbase : Integrable (fun y : ℝ ↦ y * Real.exp (-(2 * σSq)⁻¹ * y ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq hb
  have hshift : Integrable
      (fun x : ℝ ↦ (x - m) * Real.exp (-(2 * σSq)⁻¹ * (x - m) ^ 2)) volume :=
    hbase.comp_sub_right m
  have hcentered : Integrable (fun x : ℝ ↦ (x - m) * gaussianDensity1D m σSq x) volume := by
    have hcongr : (fun x : ℝ ↦ (x - m) * gaussianDensity1D m σSq x) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σSq))⁻¹ *
          ((x - m) * Real.exp (-(2 * σSq)⁻¹ * (x - m) ^ 2)) := by
      ext x
      rw [gaussianDensity1D_apply]
      ring_nf
    rw [hcongr]
    exact hshift.const_mul _
  have hdecomp : (fun x : ℝ ↦ x * gaussianDensity1D m σSq x) =
      fun x : ℝ ↦ (x - m) * gaussianDensity1D m σSq x + m * gaussianDensity1D m σSq x := by
    ext x
    ring
  rw [hdecomp]
  exact hcentered.add ((integrable_gaussianDensity1D m hσ).const_mul m)

/-- The Lebesgue integral of `gaussianDensity1D m σSq` over $\mathbb{R}$ equals $1$ whenever
$\sigma^2 > 0$. -/
theorem integral_gaussianDensity1D (m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ∫ x, gaussianDensity1D m σSq x = 1 := by
  have hcongr : gaussianDensity1D m σSq =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(2 * σSq)⁻¹ * (x - m) ^ 2) := by
    ext x
    rw [gaussianDensity1D_apply]
    ring_nf
  rw [hcongr, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(2 * σSq)⁻¹ * y ^ 2)) m,
    integral_gaussian (2 * σSq)⁻¹]
  have hdiv : Real.pi / (2 * σSq)⁻¹ = 2 * Real.pi * σSq := by
    rw [div_inv_eq_mul]
    ring
  have h2pi : 0 < 2 * Real.pi * σSq := by positivity
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr h2pi).ne']

/-- The normalizing constant of `gaussianDensity1D m σSq` with respect to Lebesgue measure on
$\mathbb{R}$ is $1$. -/
theorem normalizingConstant_gaussianDensity1D (m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    normalizingConstant volume (gaussianDensity1D m σSq) = 1 := by
  rw [normalizingConstant_def, integral_gaussianDensity1D m hσ]

/-- Scaling `gaussianDensity1D m σSq` by $Z \in \mathbb{R}$ produces an unnormalized density with
normalizing constant $Z$. -/
theorem normalizingConstant_smul_gaussianDensity1D (Z m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    normalizingConstant volume (fun x ↦ Z * gaussianDensity1D m σSq x) = Z := by
  rw [normalizingConstant_def, integral_const_mul, integral_gaussianDensity1D m hσ, mul_one]

/-- Normalizing the scaled density $x \mapsto Z \cdot f(x; m, \sigma^2)$ with $Z \neq 0$ and
$\sigma^2 > 0$ recovers `gaussianDensity1D m σSq`. -/
theorem normalizedDensity_smul_gaussianDensity1D {Z : ℝ} (hZ : Z ≠ 0) (m : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) :
    normalizedDensity volume (fun x ↦ Z * gaussianDensity1D m σSq x) =
      gaussianDensity1D m σSq := by
  ext x
  rw [normalizedDensity_apply, normalizingConstant_smul_gaussianDensity1D Z m hσ,
    mul_div_cancel_left₀ _ hZ]

/-- Exact affine formula for the true logarithmic density ratio between an unnormalized 1D
Gaussian target $u(x) = Z f(x; m_u, \sigma^2)$ and a 1D Gaussian particle density
$q(x) = f(x; m_q, \sigma^2)$ of equal variance $\sigma^2 > 0$:
$$D^\star_{uq}(x) = \log Z + \frac{m_u - m_q}{\sigma^2} x + \frac{m_q^2 - m_u^2}{2\sigma^2}.$$ -/
theorem trueLogDensityRatio_gaussianDensity1D_same_var {m_u m_q σSq Z : ℝ}
    (hσ : 0 < σSq) (hZ : 0 < Z) (x : ℝ) :
    trueLogDensityRatio (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq) x =
      Real.log Z + (m_u - m_q) / σSq * x + (m_q ^ 2 - m_u ^ 2) / (2 * σSq) := by
  have h2pi : 0 < 2 * Real.pi * σSq := by positivity
  have hc_ne : (Real.sqrt (2 * Real.pi * σSq))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr h2pi).ne'
  rw [trueLogDensityRatio_apply, gaussianDensity1D_apply, gaussianDensity1D_apply]
  have hquot :
      Z * ((Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(x - m_u) ^ 2 / (2 * σSq))) /
          ((Real.sqrt (2 * Real.pi * σSq))⁻¹ * Real.exp (-(x - m_q) ^ 2 / (2 * σSq))) =
        Z * Real.exp (-(x - m_u) ^ 2 / (2 * σSq) - (-(x - m_q) ^ 2 / (2 * σSq))) := by
    rw [Real.exp_sub, mul_left_comm Z, mul_div_mul_left _ _ hc_ne, mul_div_assoc]
  rw [hquot, Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  field_simp
  ring

/-- The derivative of the true logarithmic density ratio between an unnormalized 1D Gaussian target
$u(x) = Z f(x; m_u, \sigma^2)$ and particle density $q(x) = f(x; m_q, \sigma^2)$ at $x$ is the
constant drift $(m_u - m_q) / \sigma^2$, independent of $Z$. -/
theorem hasDerivAt_trueLogDensityRatio_gaussianDensity1D_same_var {m_u m_q σSq Z : ℝ}
    (hσ : 0 < σSq) (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt
      (trueLogDensityRatio (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq))
      ((m_u - m_q) / σSq) x := by
  have hfun :
      trueLogDensityRatio (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq) =
        fun y ↦ (m_u - m_q) / σSq * y +
          (Real.log Z + (m_q ^ 2 - m_u ^ 2) / (2 * σSq)) := by
    ext y
    rw [trueLogDensityRatio_gaussianDensity1D_same_var hσ hZ y]
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id x).const_mul ((m_u - m_q) / σSq)).add_const
    (Real.log Z + (m_q ^ 2 - m_u ^ 2) / (2 * σSq))

/-- Pointwise derivative form of the 1D Gaussian REGS velocity field:
$\frac{d}{dx} D^\star_{uq}(x) = (m_u - m_q) / \sigma^2$. -/
theorem deriv_trueLogDensityRatio_gaussianDensity1D_same_var {m_u m_q σSq Z : ℝ}
    (hσ : 0 < σSq) (hZ : 0 < Z) (x : ℝ) :
    deriv
      (trueLogDensityRatio (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq))
      x = (m_u - m_q) / σSq :=
  (hasDerivAt_trueLogDensityRatio_gaussianDensity1D_same_var hσ hZ x).deriv

/-- A single forward Euler particle step of step size $s = \sigma^2$ along the exact 1D Gaussian
log-ratio velocity field $v \equiv (m_u - m_q) / \sigma^2$ transports the initial mean $m_q$
directly to the target mean $m_u$. -/
theorem eulerStep_gaussianDensity1D_mode {m_u m_q σSq : ℝ} (hσ : σSq ≠ 0) :
    eulerStep σSq (fun _ : ℝ ↦ (m_u - m_q) / σSq) m_q = m_u := by
  rw [eulerStep_apply, smul_eq_mul, mul_div_cancel₀ _ hσ, add_sub_cancel]

end Gaussian1D

/-! ### Multivariate isotropic Gaussian density and finite weighted mixtures -/

section MultivariateAndMixtures

/-- The $d$-dimensional isotropic Gaussian density on `EuclideanSpace ℝ (Fin d)` with mean vector
$m$ and scalar variance $\sigma^2 > 0$ ($\Sigma = \sigma^2 I_d$):
$$f(x; m, \sigma^2 I_d) = \frac{1}{(2\pi\sigma^2)^{d/2}}
  \exp\left(-\frac{\Vert x - m\Vert^2}{2\sigma^2}\right).$$ -/
noncomputable def isotropicGaussianDensity (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((2 * Real.pi * σSq) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σSq))

lemma isotropicGaussianDensity_def (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    isotropicGaussianDensity d m σSq =
      fun x ↦ ((2 * Real.pi * σSq) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σSq)) := by
  rfl

@[simp, grind =]
lemma isotropicGaussianDensity_apply (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianDensity d m σSq x =
      ((2 * Real.pi * σSq) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σSq)) := by
  rfl

/-- For $\sigma^2 > 0$, the $d$-dimensional isotropic Gaussian density is strictly positive
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
lemma isotropicGaussianDensity_pos (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) {σSq : ℝ}
    (hσ : 0 < σSq) (x : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicGaussianDensity d m σSq x := by
  rw [isotropicGaussianDensity_apply]
  have h2pi : 0 < 2 * Real.pi * σSq := by positivity
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos h2pi _)) (Real.exp_pos _)

/-- A finite weighted mixture density $\sum_{i \in \iota} w_i f_i(x)$ over an index type $\iota$. -/
noncomputable def mixtureDensity {ι α : Type*} [Fintype ι] (w : ι → ℝ) (comp : ι → α → ℝ)
    (x : α) : ℝ :=
  ∑ i : ι, w i * comp i x

lemma mixtureDensity_def {ι α : Type*} [Fintype ι] (w : ι → ℝ) (comp : ι → α → ℝ) :
    mixtureDensity w comp = fun x ↦ ∑ i : ι, w i * comp i x := by
  rfl

@[simp, grind =]
lemma mixtureDensity_apply {ι α : Type*} [Fintype ι] (w : ι → ℝ) (comp : ι → α → ℝ) (x : α) :
    mixtureDensity w comp x = ∑ i : ι, w i * comp i x := by
  rfl

/-- If all mixture weights $w_i$ and component values $f_i(x)$ are non-negative, the mixture
density is non-negative at $x$. -/
lemma mixtureDensity_nonneg {ι α : Type*} [Fintype ι] {w : ι → ℝ} {comp : ι → α → ℝ} {x : α}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ comp i x) :
    0 ≤ mixtureDensity w comp x := by
  rw [mixtureDensity_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hc i)

/-- Over a non-empty index set, if all mixture weights $w_i$ and component densities $f_i(x)$ are
strictly positive, then `mixtureDensity w comp x > 0`. -/
lemma mixtureDensity_pos {ι α : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {comp : ι → α → ℝ}
    {x : α} (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < comp i x) :
    0 < mixtureDensity w comp x := by
  rw [mixtureDensity_apply]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (hc i)) Finset.univ_nonempty

/-- A finite mixture of $\mu$-integrable component densities is $\mu$-integrable. -/
lemma integrable_mixtureDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (w : ι → ℝ) {comp : ι → α → ℝ} (hint : ∀ i, Integrable (comp i) μ) :
    Integrable (mixtureDensity w comp) μ := by
  rw [mixtureDensity_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (w i)

/-- The normalizing constant of a finite mixture of $\mu$-integrable component densities is the
weighted sum of the component normalizing constants. -/
lemma normalizingConstant_mixtureDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} (w : ι → ℝ) {comp : ι → α → ℝ} (hint : ∀ i, Integrable (comp i) μ) :
    normalizingConstant μ (mixtureDensity w comp) =
      ∑ i : ι, w i * normalizingConstant μ (comp i) := by
  rw [normalizingConstant_def, mixtureDensity_def,
    integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, normalizingConstant_def]

end MultivariateAndMixtures

/-! ### Benchmark Scenarios 1–3: 1D Gaussian mixture densities -/

section Benchmark1DScenarios

/-- Scenario 1 (*2Gaussians_1d1*): one-dimensional mixture of two Gaussians
$u(x) = \frac{1}{3} f(x; 1, 0.25) + \frac{2}{3} f(x; -2, 2)$. -/
noncomputable def scenario1Density (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * gaussianDensity1D 1 (1 / 4) x + (2 / 3 : ℝ) * gaussianDensity1D (-2) 2 x

lemma scenario1Density_def :
    scenario1Density =
      fun x ↦ (1 / 3 : ℝ) * gaussianDensity1D 1 (1 / 4) x +
        (2 / 3 : ℝ) * gaussianDensity1D (-2) 2 x := by
  rfl

@[simp, grind =]
lemma scenario1Density_apply (x : ℝ) :
    scenario1Density x =
      (1 / 3 : ℝ) * gaussianDensity1D 1 (1 / 4) x + (2 / 3 : ℝ) * gaussianDensity1D (-2) 2 x := by
  rfl

/-- `scenario1Density` is strictly positive everywhere on $\mathbb{R}$. -/
lemma scenario1Density_pos (x : ℝ) : 0 < scenario1Density x := by
  rw [scenario1Density_apply]
  have h1 : 0 < gaussianDensity1D 1 (1 / 4) x := gaussianDensity1D_pos (by norm_num) x
  have h2 : 0 < gaussianDensity1D (-2) 2 x := gaussianDensity1D_pos (by norm_num) x
  positivity

/-- `scenario1Density` is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_scenario1Density : Integrable scenario1Density volume := by
  rw [scenario1Density_def]
  exact ((integrable_gaussianDensity1D 1 (by norm_num)).const_mul (1 / 3)).add
    ((integrable_gaussianDensity1D (-2) (by norm_num)).const_mul (2 / 3))

/-- `scenario1Density` has unit normalizing constant over $(\mathbb{R}, \mathrm{volume})$. -/
theorem normalizingConstant_scenario1Density_eq_one :
    normalizingConstant volume scenario1Density = 1 := by
  rw [normalizingConstant_def, scenario1Density_def,
    integral_add ((integrable_gaussianDensity1D 1 (by norm_num)).const_mul (1 / 3))
      ((integrable_gaussianDensity1D (-2) (by norm_num)).const_mul (2 / 3)),
    integral_const_mul, integral_const_mul,
    integral_gaussianDensity1D 1 (by norm_num),
    integral_gaussianDensity1D (-2) (by norm_num)]
  norm_num

/-- Scenario 2 (*2Gaussians_1d2*): one-dimensional mixture of two Gaussians
$u(x) = \frac{1}{3} f(x; 3, 0.25) + \frac{2}{3} f(x; -3, 2)$. -/
noncomputable def scenario2Density (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * gaussianDensity1D 3 (1 / 4) x + (2 / 3 : ℝ) * gaussianDensity1D (-3) 2 x

lemma scenario2Density_def :
    scenario2Density =
      fun x ↦ (1 / 3 : ℝ) * gaussianDensity1D 3 (1 / 4) x +
        (2 / 3 : ℝ) * gaussianDensity1D (-3) 2 x := by
  rfl

@[simp, grind =]
lemma scenario2Density_apply (x : ℝ) :
    scenario2Density x =
      (1 / 3 : ℝ) * gaussianDensity1D 3 (1 / 4) x + (2 / 3 : ℝ) * gaussianDensity1D (-3) 2 x := by
  rfl

/-- `scenario2Density` is strictly positive everywhere on $\mathbb{R}$. -/
lemma scenario2Density_pos (x : ℝ) : 0 < scenario2Density x := by
  rw [scenario2Density_apply]
  have h1 : 0 < gaussianDensity1D 3 (1 / 4) x := gaussianDensity1D_pos (by norm_num) x
  have h2 : 0 < gaussianDensity1D (-3) 2 x := gaussianDensity1D_pos (by norm_num) x
  positivity

/-- `scenario2Density` is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_scenario2Density : Integrable scenario2Density volume := by
  rw [scenario2Density_def]
  exact ((integrable_gaussianDensity1D 3 (by norm_num)).const_mul (1 / 3)).add
    ((integrable_gaussianDensity1D (-3) (by norm_num)).const_mul (2 / 3))

/-- `scenario2Density` has unit normalizing constant over $(\mathbb{R}, \mathrm{volume})$. -/
theorem normalizingConstant_scenario2Density_eq_one :
    normalizingConstant volume scenario2Density = 1 := by
  rw [normalizingConstant_def, scenario2Density_def,
    integral_add ((integrable_gaussianDensity1D 3 (by norm_num)).const_mul (1 / 3))
      ((integrable_gaussianDensity1D (-3) (by norm_num)).const_mul (2 / 3)),
    integral_const_mul, integral_const_mul,
    integral_gaussianDensity1D 3 (by norm_num),
    integral_gaussianDensity1D (-3) (by norm_num)]
  norm_num

/-- Scenario 3 (*2Gaussians_1d3*): one-dimensional mixture of two Gaussians
$u(x) = \frac{1}{3} f(x; 3, 0.03) + \frac{2}{3} f(x; -3, 0.03)$. -/
noncomputable def scenario3Density (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * gaussianDensity1D 3 (3 / 100) x + (2 / 3 : ℝ) * gaussianDensity1D (-3) (3 / 100) x

lemma scenario3Density_def :
    scenario3Density =
      fun x ↦ (1 / 3 : ℝ) * gaussianDensity1D 3 (3 / 100) x +
        (2 / 3 : ℝ) * gaussianDensity1D (-3) (3 / 100) x := by
  rfl

@[simp, grind =]
lemma scenario3Density_apply (x : ℝ) :
    scenario3Density x =
      (1 / 3 : ℝ) * gaussianDensity1D 3 (3 / 100) x +
        (2 / 3 : ℝ) * gaussianDensity1D (-3) (3 / 100) x := by
  rfl

/-- `scenario3Density` is strictly positive everywhere on $\mathbb{R}$. -/
lemma scenario3Density_pos (x : ℝ) : 0 < scenario3Density x := by
  rw [scenario3Density_apply]
  have h1 : 0 < gaussianDensity1D 3 (3 / 100) x := gaussianDensity1D_pos (by norm_num) x
  have h2 : 0 < gaussianDensity1D (-3) (3 / 100) x := gaussianDensity1D_pos (by norm_num) x
  positivity

/-- `scenario3Density` is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_scenario3Density : Integrable scenario3Density volume := by
  rw [scenario3Density_def]
  exact ((integrable_gaussianDensity1D 3 (by norm_num)).const_mul (1 / 3)).add
    ((integrable_gaussianDensity1D (-3) (by norm_num)).const_mul (2 / 3))

/-- `scenario3Density` has unit normalizing constant over $(\mathbb{R}, \mathrm{volume})$. -/
theorem normalizingConstant_scenario3Density_eq_one :
    normalizingConstant volume scenario3Density = 1 := by
  rw [normalizingConstant_def, scenario3Density_def,
    integral_add ((integrable_gaussianDensity1D 3 (by norm_num)).const_mul (1 / 3))
      ((integrable_gaussianDensity1D (-3) (by norm_num)).const_mul (2 / 3)),
    integral_const_mul, integral_const_mul,
    integral_gaussianDensity1D 3 (by norm_num),
    integral_gaussianDensity1D (-3) (by norm_num)]
  norm_num

end Benchmark1DScenarios

/-! ### Benchmark Scenarios 4–16: 2D multi-mode Gaussian mixtures and curve centers -/

section Benchmark2DScenarios

/-- Helper constructor for a 2D vector $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

lemma vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by rfl

@[simp, grind =]
lemma vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

@[simp, grind =]
lemma vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Scenario 4 (*2Gaussians*): two-dimensional unnormalized mixture of 2 isotropic Gaussians at
$(r, 0)$ and $(-r, 0)$ with variance $\sigma^2$. -/
noncomputable def scenario4Density (r σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  isotropicGaussianDensity 2 (vec2 r 0) σSq x + isotropicGaussianDensity 2 (vec2 (-r) 0) σSq x

/-- Unequal-weight 2-Gaussian mixture with weights $(3/4, 1/4)$ at modes $(r, 0)$ and $(-r, 0)$. -/
noncomputable def scenario4UnequalDensity (r σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * isotropicGaussianDensity 2 (vec2 r 0) σSq x +
    (1 / 4 : ℝ) * isotropicGaussianDensity 2 (vec2 (-r) 0) σSq x

/-- For $\sigma^2 > 0$, `scenario4Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario4Density_pos (r : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario4Density r σSq x :=
  add_pos (isotropicGaussianDensity_pos 2 _ hσ x) (isotropicGaussianDensity_pos 2 _ hσ x)

/-- For $\sigma^2 > 0$, `scenario4UnequalDensity` is strictly positive everywhere on
$\mathbb{R}^2$. -/
lemma scenario4UnequalDensity_pos (r : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario4UnequalDensity r σSq x := by
  unfold scenario4UnequalDensity
  have h1 := isotropicGaussianDensity_pos 2 (vec2 r 0) hσ x
  have h2 := isotropicGaussianDensity_pos 2 (vec2 (-r) 0) hσ x
  positivity

/-- The $j$-th circular mode $\mu_j = r(\sin(2j\pi/8), \cos(2j\pi/8))$ ($j \in \mathrm{Fin}\,8$) of
the 8-Gaussian mixture benchmark (Scenario 5). -/
noncomputable def scenario5Mode (r : ℝ) (j : Fin 8) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (r * Real.sin (2 * (j.val : ℝ) * Real.pi / 8))
    (r * Real.cos (2 * (j.val : ℝ) * Real.pi / 8))

/-- Scenario 5 (*8Gaussians*): two-dimensional unnormalized mixture of 8 isotropic Gaussians
arranged on a circle of radius $r$ with variance $\sigma^2$. -/
noncomputable def scenario5Density (r σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 8, isotropicGaussianDensity 2 (scenario5Mode r j) σSq x

/-- For $\sigma^2 > 0$, `scenario5Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario5Density_pos (r : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario5Density r σSq x :=
  Finset.sum_pos (fun j _ ↦ isotropicGaussianDensity_pos 2 (scenario5Mode r j) hσ x)
    Finset.univ_nonempty

/-- The unequal mixture weights $(1, 1, 1, 1, 3, 3, 3, 3) / 16$ used for the 8-Gaussian mixture
evaluation. -/
noncomputable def scenario5UnequalWeight (j : Fin 8) : ℝ :=
  if j.val < 4 then 1 / 16 else 3 / 16

/-- All unequal weights in `scenario5UnequalWeight` are strictly positive. -/
lemma scenario5UnequalWeight_pos (j : Fin 8) : 0 < scenario5UnequalWeight j := by
  unfold scenario5UnequalWeight
  split_ifs <;> norm_num

/-- The unequal 8-Gaussian mixture weights $(1, 1, 1, 1, 3, 3, 3, 3) / 16$ sum to $1$. -/
theorem sum_scenario5UnequalWeight : ∑ j : Fin 8, scenario5UnequalWeight j = 1 := by
  rw [Fin.sum_univ_eight]
  dsimp [scenario5UnequalWeight]
  norm_num

/-- Two-dimensional 8-Gaussian mixture density with unequal weights
$(1, 1, 1, 1, 3, 3, 3, 3) / 16$. -/
noncomputable def scenario5UnequalDensity (r σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mixtureDensity scenario5UnequalWeight
    (fun j y ↦ isotropicGaussianDensity 2 (scenario5Mode r j) σSq y) x

/-- For $\sigma^2 > 0$, `scenario5UnequalDensity` is strictly positive everywhere on
$\mathbb{R}^2$. -/
lemma scenario5UnequalDensity_pos (r : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario5UnequalDensity r σSq x :=
  mixtureDensity_pos scenario5UnequalWeight_pos
    (fun j ↦ isotropicGaussianDensity_pos 2 (scenario5Mode r j) hσ x)

/-- The $(j, k)$-th grid mode $\mu_{jk} = 4(j - 1, k - 1)$ ($j, k \in \mathrm{Fin}\,3$,
corresponding to $1$-indexed $4(j-2, k-2)$ for $j, k \in \{1, 2, 3\}$) of Scenario 6. -/
noncomputable def scenario6Mode (j k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (4 * ((j.val : ℝ) - 1)) (4 * ((k.val : ℝ) - 1))

/-- Scenario 6 (*9Gaussians*): two-dimensional unnormalized $3 \times 3$ grid mixture of 9
isotropic Gaussians with variance $\sigma^2$. -/
noncomputable def scenario6Density (σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, isotropicGaussianDensity 2 (scenario6Mode j k) σSq x

/-- For $\sigma^2 > 0$, `scenario6Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario6Density_pos {σSq : ℝ} (hσ : 0 < σSq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario6Density σSq x :=
  Finset.sum_pos
    (fun j _ ↦ Finset.sum_pos
      (fun k _ ↦ isotropicGaussianDensity_pos 2 (scenario6Mode j k) hσ x) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- The $j$-th circular mode $\mu_j = 4(\sin(2j\pi/16), \cos(2j\pi/16))$ ($j \in \mathrm{Fin}\,16$)
of Scenario 7. -/
noncomputable def scenario7Mode (j : Fin 16) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (4 * Real.sin (2 * (j.val : ℝ) * Real.pi / 16))
    (4 * Real.cos (2 * (j.val : ℝ) * Real.pi / 16))

/-- Scenario 7 (*16Gaussians_1c*): two-dimensional unnormalized mixture of 16 isotropic Gaussians
on a circle of radius $4$ with variance $\sigma^2 = 0.03$. -/
noncomputable def scenario7Density (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 16, isotropicGaussianDensity 2 (scenario7Mode j) (3 / 100) x

/-- `scenario7Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario7Density_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < scenario7Density x :=
  Finset.sum_pos (fun j _ ↦ isotropicGaussianDensity_pos 2 (scenario7Mode j) (by norm_num) x)
    Finset.univ_nonempty

/-- Scenario 8 (*16Gaussians_2c*): two-dimensional unnormalized mixture of 16 isotropic Gaussians
on two concentric circles of radii $4$ and $2$ with variance $\sigma^2 = 0.03$. -/
noncomputable def scenario8Density (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scenario5Density 4 (3 / 100) x + scenario5Density 2 (3 / 100) x

/-- `scenario8Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario8Density_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < scenario8Density x :=
  add_pos (scenario5Density_pos 4 (by norm_num) x) (scenario5Density_pos 2 (by norm_num) x)

/-- The $(j, k)$-th grid mode $\mu_{jk} = 2(j - 2, k - 2)$ ($j, k \in \mathrm{Fin}\,5$,
corresponding to $1$-indexed $2(j-3, k-3)$ for $j, k \in \{1, \ldots, 5\}$) of Scenario 9. -/
noncomputable def scenario9Mode (j k : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * ((j.val : ℝ) - 2)) (2 * ((k.val : ℝ) - 2))

/-- Scenario 9 (*25Gaussians*): two-dimensional unnormalized $5 \times 5$ grid mixture of 25
isotropic Gaussians with variance $\sigma^2$. -/
noncomputable def scenario9Density (σSq : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 5, ∑ k : Fin 5, isotropicGaussianDensity 2 (scenario9Mode j k) σSq x

/-- For $\sigma^2 > 0$, `scenario9Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario9Density_pos {σSq : ℝ} (hσ : 0 < σSq) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < scenario9Density σSq x :=
  Finset.sum_pos
    (fun j _ ↦ Finset.sum_pos
      (fun k _ ↦ isotropicGaussianDensity_pos 2 (scenario9Mode j k) hσ x) Finset.univ_nonempty)
    Finset.univ_nonempty

/-- Unequal mixture weights for the 25-Gaussian mixture benchmark: $12$ components of weight
$1/51$ and $13$ components of weight $3/51$. -/
noncomputable def scenario9UnequalWeight (j : Fin 25) : ℝ :=
  if j.val < 12 then 1 / 51 else 3 / 51

/-- The 25 unequal mixture weights in `scenario9UnequalWeight` sum to $1$. -/
theorem sum_scenario9UnequalWeight : ∑ j : Fin 25, scenario9UnequalWeight j = 1 := by
  have hpart : (Finset.univ : Finset (Fin 25)).sum scenario9UnequalWeight =
      ∑ i ∈ Finset.range 25, (if i < 12 then (1 / 51 : ℝ) else 3 / 51) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if i < 12 then (1 / 51 : ℝ) else 3 / 51) 25]
    rfl
  rw [hpart]
  norm_num [Finset.sum_range_succ]

/-- The $(j, k)$-th grid mode $\mu_{jk} = \frac{3}{2}(j - 3, k - 3)$ ($j, k \in \mathrm{Fin}\,7$,
corresponding to $1$-indexed $\frac{3}{2}(j-4, k-4)$ for $j, k \in \{1, \ldots, 7\}$) of
Scenario 10. -/
noncomputable def scenario10Mode (j k : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((3 / 2 : ℝ) * ((j.val : ℝ) - 3)) ((3 / 2 : ℝ) * ((k.val : ℝ) - 3))

/-- Scenario 10 (*49Gaussians*): two-dimensional unnormalized $7 \times 7$ grid mixture of 49
isotropic Gaussians with variance $\sigma^2 = 0.03$. -/
noncomputable def scenario10Density (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 7, ∑ k : Fin 7, isotropicGaussianDensity 2 (scenario10Mode j k) (3 / 100) x

/-- `scenario10Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario10Density_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < scenario10Density x :=
  Finset.sum_pos
    (fun j _ ↦ Finset.sum_pos
      (fun k _ ↦ isotropicGaussianDensity_pos 2 (scenario10Mode j k) (by norm_num) x)
      Finset.univ_nonempty)
    Finset.univ_nonempty

/-- The $(j, k)$-th grid mode $\mu_{jk} = \frac{3}{2}(j - 4, k - 4)$ ($j, k \in \mathrm{Fin}\,9$,
corresponding to $1$-indexed $\frac{3}{2}(j-5, k-5)$ for $j, k \in \{1, \ldots, 9\}$) of
Scenario 11. -/
noncomputable def scenario11Mode (j k : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((3 / 2 : ℝ) * ((j.val : ℝ) - 4)) ((3 / 2 : ℝ) * ((k.val : ℝ) - 4))

/-- Scenario 11 (*81Gaussians*): two-dimensional unnormalized $9 \times 9$ grid mixture of 81
isotropic Gaussians with variance $\sigma^2 = 0.03$. -/
noncomputable def scenario11Density (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 9, ∑ k : Fin 9, isotropicGaussianDensity 2 (scenario11Mode j k) (3 / 100) x

/-- `scenario11Density` is strictly positive everywhere on $\mathbb{R}^2$. -/
lemma scenario11Density_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < scenario11Density x :=
  Finset.sum_pos
    (fun j _ ↦ Finset.sum_pos
      (fun k _ ↦ isotropicGaussianDensity_pos 2 (scenario11Mode j k) (by norm_num) x)
      Finset.univ_nonempty)
    Finset.univ_nonempty

/-- Scenario 12 (*1circle*) center point $\mu_i = 4(\cos(2i\pi/N), \sin(2i\pi/N))$ for
$N = 400$. -/
noncomputable def scenario12Center (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (4 * Real.cos (2 * (i : ℝ) * Real.pi / (N : ℝ)))
    (4 * Real.sin (2 * (i : ℝ) * Real.pi / (N : ℝ)))

/-- Scenario 13 (*2circles*) inner circle center point
$\mu_{1i} = 2(\cos(2i\pi/N), \sin(2i\pi/N))$. -/
noncomputable def scenario13InnerCenter (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * Real.cos (2 * (i : ℝ) * Real.pi / (N : ℝ)))
    (2 * Real.sin (2 * (i : ℝ) * Real.pi / (N : ℝ)))

/-- Scenario 13 (*2circles*) outer circle center point
$\mu_{2i} = 4(\cos(2i\pi/N), \sin(2i\pi/N))$. -/
noncomputable def scenario13OuterCenter (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  scenario12Center N i

/-- Scenario 14 (*1spiral*) center point
$\mu_i = \frac{4i\pi}{N}(\cos(4i\pi/N), \sin(4i\pi/N))$. -/
noncomputable def scenario14Center (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let θ := 4 * (i : ℝ) * Real.pi / (N : ℝ)
  vec2 (θ * Real.cos θ) (θ * Real.sin θ)

/-- Scenario 15 (*2spirals*) first branch center point
$\mu_{1i} = \frac{3i\pi}{N}(\cos(3i\pi/N), \sin(3i\pi/N))$. -/
noncomputable def scenario15Center1 (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let θ := 3 * (i : ℝ) * Real.pi / (N : ℝ)
  vec2 (θ * Real.cos θ) (θ * Real.sin θ)

/-- Scenario 15 (*2spirals*) second branch center point
$\mu_{2i} = -\frac{3i\pi}{N}(\cos(3i\pi/N), \sin(3i\pi/N))$. -/
noncomputable def scenario15Center2 (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  -scenario15Center1 N i

@[simp]
lemma scenario15Center2_eq_neg_scenario15Center1 (N i : ℕ) :
    scenario15Center2 N i = -scenario15Center1 N i := by
  rfl

/-- Scenario 16 (*moons*) first moon center point $\mu_{1i} = (8i/N - 6, 4\sin(i\pi/N))$. -/
noncomputable def scenario16Moon1 (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (8 * (i : ℝ) / (N : ℝ) - 6) (4 * Real.sin ((i : ℝ) * Real.pi / (N : ℝ)))

/-- Scenario 16 (*moons*) second moon center point $\mu_{2i} = (8i/N - 2, 4\sin(i\pi/N))$. -/
noncomputable def scenario16Moon2 (N i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (8 * (i : ℝ) / (N : ℝ) - 2) (4 * Real.sin ((i : ℝ) * Real.pi / (N : ℝ)))

/-- The two moon branches in Scenario 16 differ by the constant horizontal translation $(4, 0)$. -/
lemma scenario16Moon2_sub_scenario16Moon1 (N i : ℕ) :
    scenario16Moon2 N i - scenario16Moon1 N i = vec2 4 0 := by
  ext k
  fin_cases k <;> simp [scenario16Moon2, scenario16Moon1, vec2]
  ring

end Benchmark2DScenarios

/-! ### Test functions, Monte Carlo estimator, AR(1) covariance, Bayesian logistic regression,
and LeakyReLU activation -/

section ExperimentalModels

/-- First-moment directional test function $h(x) = \langle \alpha, x\rangle$. -/
noncomputable def testMoment1 {d : ℕ} (α x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ α x

/-- Second-moment directional test function $h(x) = \langle \alpha, x\rangle^2$. -/
noncomputable def testMoment2 {d : ℕ} (α x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (inner ℝ α x) ^ 2

/-- Moment-generating directional test function $h(x) = \exp(\langle \alpha, x\rangle)$. -/
noncomputable def testMGF {d : ℕ} (α x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (inner ℝ α x)

/-- Oscillatory cosine directional test function
$h(x) = 10 \cos(\langle \alpha, x\rangle + 1/2)$. -/
noncomputable def testCosine {d : ℕ} (α x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * Real.cos (inner ℝ α x + 1 / 2)

/-- Empirical Monte Carlo estimate $\frac{1}{n} \sum_{i=1}^n h(X_i)$ of $\mathbb{E}[h(X)]$ on an
$n$-particle ensemble $X : \mathrm{Fin}\,n \to E$. -/
noncomputable def monteCarloEstimate {E : Type*} {n : ℕ} (h : E → ℝ) (X : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, h (X i)

lemma monteCarloEstimate_def {E : Type*} {n : ℕ} (h : E → ℝ) (X : Fin n → E) :
    monteCarloEstimate h X = (n : ℝ)⁻¹ * ∑ i : Fin n, h (X i) := by
  rfl

@[simp, grind =]
lemma monteCarloEstimate_apply {E : Type*} {n : ℕ} (h : E → ℝ) (X : Fin n → E) :
    monteCarloEstimate h X = (n : ℝ)⁻¹ * ∑ i : Fin n, h (X i) := by
  rfl

/-- The $d \times d$ autoregressive Toeplitz covariance matrix $\Sigma_{i,j} = \rho^{|i - j|}$ used
in the high-dimensional multivariate Gaussian benchmark ($d \in [10, 300]$, $\rho = 0.7$). -/
def ar1CovarianceMatrix (d : ℕ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

@[simp, grind =]
lemma ar1CovarianceMatrix_apply (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    ar1CovarianceMatrix d ρ i j = ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rfl

/-- The autoregressive covariance matrix $\Sigma_{i,j} = \rho^{|i - j|}$ is symmetric. -/
theorem ar1CovarianceMatrix_isSymm (d : ℕ) (ρ : ℝ) :
    (ar1CovarianceMatrix d ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ar1CovarianceMatrix_apply]
  rw [← Int.natAbs_neg ((j : ℤ) - (i : ℤ)), neg_sub]

/-- Every diagonal entry of `ar1CovarianceMatrix d ρ` equals $1$. -/
theorem ar1CovarianceMatrix_diag (d : ℕ) (ρ : ℝ) (i : Fin d) :
    ar1CovarianceMatrix d ρ i i = 1 := by
  simp [ar1CovarianceMatrix_apply]

/-- The logistic sigmoid link function $\sigma(z) = (1 + e^{-z})^{-1}$. -/
noncomputable def logisticSigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

lemma logisticSigmoid_def : logisticSigmoid = fun z : ℝ ↦ (1 + Real.exp (-z))⁻¹ := by
  rfl

@[simp, grind =]
lemma logisticSigmoid_apply (z : ℝ) : logisticSigmoid z = (1 + Real.exp (-z))⁻¹ := by
  rfl

/-- The logistic sigmoid satisfies $0 < \sigma(z)$ for all $z \in \mathbb{R}$. -/
lemma logisticSigmoid_pos (z : ℝ) : 0 < logisticSigmoid z := by
  rw [logisticSigmoid_apply]
  have h : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_pos.mpr h

/-- The logistic sigmoid satisfies $\sigma(z) < 1$ for all $z \in \mathbb{R}$. -/
lemma logisticSigmoid_lt_one (z : ℝ) : logisticSigmoid z < 1 := by
  rw [logisticSigmoid_apply]
  have h : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ h

/-- Reflection identity $\sigma(z) + \sigma(-z) = 1$ for the logistic sigmoid. -/
lemma logisticSigmoid_add_neg_eq_one (z : ℝ) :
    logisticSigmoid z + logisticSigmoid (-z) = 1 := by
  rw [logisticSigmoid_apply, logisticSigmoid_apply, neg_neg]
  have h1 : 1 + Real.exp (-z) ≠ 0 := by linarith [Real.exp_pos (-z)]
  have h2 : 1 + Real.exp z ≠ 0 := by linarith [Real.exp_pos z]
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  linarith [hexp]

/-- Unnormalized hierarchical Bayesian logistic regression posterior density for regression weights
$\beta \in \mathbb{R}^d$ and precision parameter $\alpha > 0$ given $N$ binary observations
$(x_i, y_i) \in \mathbb{R}^d \times \{\mathrm{false}, \mathrm{true}\}$, combining:
* the Bernoulli-logistic likelihood $\prod_{i=1}^N \sigma(\langle x_i, \beta\rangle)^{y_i}
  \sigma(-\langle x_i, \beta\rangle)^{1 - y_i}$,
* the conditional Gaussian prior $\mathcal{N}(0, \alpha^{-1} I_d)$ density proportional to
  $\alpha^{d/2} \exp(-\frac{\alpha}{2} \Vert\beta\Vert^2)$, and
* the $\mathrm{Gamma}(1, 0.01)$ hyperprior density $0.01 \exp(-0.01 \alpha)$ on $\alpha > 0$. -/
noncomputable def bayesianLogisticPosterior {d N : ℕ}
    (xData : Fin N → EuclideanSpace ℝ (Fin d)) (yData : Fin N → Bool)
    (β : EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℝ :=
  (∏ i : Fin N,
      if yData i then logisticSigmoid (inner ℝ (xData i) β)
      else logisticSigmoid (-inner ℝ (xData i) β)) *
    (α ^ ((d : ℝ) / 2) * Real.exp (-α * ‖β‖ ^ 2 / 2)) *
    ((1 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * α))

/-- For any dataset and any precision parameter $\alpha > 0$, the unnormalized Bayesian logistic
regression posterior density `bayesianLogisticPosterior` is strictly positive. -/
theorem bayesianLogisticPosterior_pos {d N : ℕ}
    (xData : Fin N → EuclideanSpace ℝ (Fin d)) (yData : Fin N → Bool)
    (β : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 < α) :
    0 < bayesianLogisticPosterior xData yData β α := by
  unfold bayesianLogisticPosterior
  have hlik : 0 < ∏ i : Fin N,
      if yData i then logisticSigmoid (inner ℝ (xData i) β)
      else logisticSigmoid (-inner ℝ (xData i) β) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    split_ifs <;> exact logisticSigmoid_pos _
  have hprior : 0 < α ^ ((d : ℝ) / 2) * Real.exp (-α * ‖β‖ ^ 2 / 2) :=
    mul_pos (Real.rpow_pos_of_pos hα _) (Real.exp_pos _)
  have hhyper : 0 < (1 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * α) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  exact mul_pos (mul_pos hlik hprior) hhyper

/-- The LeakyReLU activation function (`if 0 ≤ z then z else a * z`, equal to $\max(z, a z)$
for negative-slope parameter $a \le 1$, e.g. $a = 0.2$ in Table 4). -/
noncomputable def leakyReLU (a z : ℝ) : ℝ :=
  if 0 ≤ z then z else a * z

lemma leakyReLU_def (a z : ℝ) : leakyReLU a z = if 0 ≤ z then z else a * z := by
  rfl

@[simp]
lemma leakyReLU_of_nonneg (a : ℝ) {z : ℝ} (hz : 0 ≤ z) : leakyReLU a z = z := by
  simp [leakyReLU, hz]

@[simp]
lemma leakyReLU_of_neg (a : ℝ) {z : ℝ} (hz : z < 0) : leakyReLU a z = a * z := by
  simp [leakyReLU, not_le.mpr hz]

/-- For every slope parameter $a \in \mathbb{R}$, `leakyReLU a` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_leakyReLU (a : ℝ) : Continuous (leakyReLU a) := by
  unfold leakyReLU
  refine continuous_if_le continuous_const continuous_id continuous_id.continuousOn
    (continuous_const.mul continuous_id).continuousOn ?_
  intro z hz
  rw [← hz, mul_zero]

end ExperimentalModels

/-! ### Joint intended-domain non-vacuity theorems on concrete continuous densities -/

section NonVacuity

private lemma integrable_smul_gaussian_mul_shifted_trueLogDensityRatio
    {m_u m_q m_w σSq Z : ℝ} (hσ : 0 < σSq) (hZ : 0 < Z) (c : ℝ) :
    Integrable
      (fun x : ℝ ↦ gaussianDensity1D m_w σSq x *
        (Z * gaussianDensity1D m_u σSq x / gaussianDensity1D m_w σSq x *
          (trueLogDensityRatio
            (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq) x + c)))
      volume := by
  have hcongr :
      (fun x : ℝ ↦ gaussianDensity1D m_w σSq x *
        (Z * gaussianDensity1D m_u σSq x / gaussianDensity1D m_w σSq x *
          (trueLogDensityRatio
            (fun y ↦ Z * gaussianDensity1D m_u σSq y) (gaussianDensity1D m_q σSq) x + c))) =
      fun x : ℝ ↦
        (Z * (Real.log Z + (m_q ^ 2 - m_u ^ 2) / (2 * σSq) + c)) *
            gaussianDensity1D m_u σSq x +
          (Z * ((m_u - m_q) / σSq)) * (x * gaussianDensity1D m_u σSq x) := by
    ext x
    have hw_ne : gaussianDensity1D m_w σSq x ≠ 0 := (gaussianDensity1D_pos hσ x).ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hw_ne,
      trueLogDensityRatio_gaussianDensity1D_same_var hσ hZ x]
    ring
  rw [hcongr]
  exact ((integrable_gaussianDensity1D m_u hσ).const_mul _).add
    ((integrable_mul_gaussianDensity1D m_u hσ).const_mul _)

/-- Exact closed-form excess logarithmic Bregman score for any constant shift $c \in \mathbb{R}$
of the true logarithmic density ratio between an unnormalized 1D Gaussian target
$u(x) = Z f(x; m_u, \sigma^2)$ and particle density $q(x) = f(x; m_q, \sigma^2)$ under reference
density $w(x) = f(x; m_w, \sigma^2)$ over $(\mathbb{R}, \mathrm{volume})$:
$$\mathfrak{B}(D^\star_{uq} + c) - \mathfrak{B}(D^\star_{uq}) = Z (e^c - 1 - c).$$ -/
theorem bregmanLogScore_gaussianDensity1D_shift_sub
    (m_u m_q m_w : ℝ) {σSq Z : ℝ} (hσ : 0 < σSq) (hZ : 0 < Z) (c : ℝ) :
    let u := fun x : ℝ ↦ Z * gaussianDensity1D m_u σSq x
    let q := gaussianDensity1D m_q σSq
    let w := gaussianDensity1D m_w σSq
    bregmanLogScore volume q u w (fun x ↦ trueLogDensityRatio u q x + c) -
        bregmanLogScore volume q u w (trueLogDensityRatio u q) =
      Z * expSubOneSub c := by
  intro u q w
  have hq : ∀ᵐ x ∂(volume : Measure ℝ), 0 < q x :=
    Eventually.of_forall fun x ↦ gaussianDensity1D_pos hσ x
  have hu : ∀ᵐ x ∂(volume : Measure ℝ), 0 < u x :=
    Eventually.of_forall fun x ↦ mul_pos hZ (gaussianDensity1D_pos hσ x)
  have hw : ∀ᵐ x ∂(volume : Measure ℝ), 0 < w x :=
    Eventually.of_forall fun x ↦ gaussianDensity1D_pos hσ x
  have hInt_u : Integrable u volume :=
    (integrable_gaussianDensity1D m_u hσ).const_mul Z
  have hInt_qD : Integrable (fun x ↦ q x * Real.exp (trueLogDensityRatio u q x + c)) volume := by
    have hcongr : (fun x ↦ q x * Real.exp (trueLogDensityRatio u q x + c)) =
        fun x ↦ Real.exp c * u x := by
      ext x
      have hux : 0 < u x := mul_pos hZ (gaussianDensity1D_pos hσ x)
      have hqx : 0 < q x := gaussianDensity1D_pos hσ x
      rw [Real.exp_add, ← mul_assoc, mul_exp_trueLogDensityRatio hux hqx, mul_comm]
    rw [hcongr]
    exact hInt_u.const_mul (Real.exp c)
  have hInt_wD : Integrable (fun x ↦ w x * (u x / w x * (trueLogDensityRatio u q x + c))) volume :=
    integrable_smul_gaussian_mul_shifted_trueLogDensityRatio hσ hZ c
  have hInt_wDstar : Integrable (fun x ↦ w x * (u x / w x * trueLogDensityRatio u q x)) volume := by
    simpa only [add_zero] using integrable_smul_gaussian_mul_shifted_trueLogDensityRatio
      (m_u := m_u) (m_q := m_q) (m_w := m_w) hσ hZ 0
  rw [bregmanLogScore_sub_trueLogDensityRatio volume hq hu hw hInt_qD hInt_u hInt_wD hInt_wDstar]
  simp only [add_sub_cancel_left, integral_mul_const]
  rw [← normalizingConstant_def, normalizingConstant_smul_gaussianDensity1D Z m_u hσ]

/-- **Intended-domain non-vacuity and optimality of the logarithmic Bregman score on 1D
Gaussians**: for any means $m_u, m_q, m_w \in \mathbb{R}$, variance $\sigma^2 > 0$, normalizing
constant $Z > 0$, and shift $c \in \mathbb{R}$, the continuous Gaussian densities
$u = Z f(\cdot; m_u, \sigma^2)$, $q = f(\cdot; m_q, \sigma^2)$, and
$w = f(\cdot; m_w, \sigma^2)$ on $(\mathbb{R}, \mathrm{volume})$ satisfy all positivity and
integrability hypotheses of `thm1_bregmanLogScore_ge` and `thm1_bregmanLogScore_eq_iff_ae_eq`,
yielding $\mathfrak{B}(D^\star_{uq}) \le \mathfrak{B}(D^\star_{uq} + c)$ with equality if and only
if $c = 0$. -/
theorem thm1_gaussianDensity1D_optimal
    (m_u m_q m_w : ℝ) {σSq Z : ℝ} (hσ : 0 < σSq) (hZ : 0 < Z) (c : ℝ) :
    let u := fun x : ℝ ↦ Z * gaussianDensity1D m_u σSq x
    let q := gaussianDensity1D m_q σSq
    let w := gaussianDensity1D m_w σSq
    bregmanLogScore volume q u w (trueLogDensityRatio u q) ≤
        bregmanLogScore volume q u w (fun x ↦ trueLogDensityRatio u q x + c) ∧
      (bregmanLogScore volume q u w (fun x ↦ trueLogDensityRatio u q x + c) =
        bregmanLogScore volume q u w (trueLogDensityRatio u q) ↔ c = 0) := by
  intro u q w
  have hsub := bregmanLogScore_gaussianDensity1D_shift_sub m_u m_q m_w hσ hZ c
  dsimp only at hsub
  constructor
  · rw [← sub_nonneg, hsub]
    exact mul_nonneg hZ.le (expSubOneSub_nonneg c)
  · rw [← sub_eq_zero, hsub, mul_eq_zero, or_iff_right hZ.ne', expSubOneSub_eq_zero_iff]

/-- Scaling the bimodal 1D Gaussian mixture `scenario1Density` by $Z \in \mathbb{R}$ gives an
unnormalized density with normalizing constant $Z$. -/
theorem normalizingConstant_smul_scenario1Density (Z : ℝ) :
    normalizingConstant volume (fun x ↦ Z * scenario1Density x) = Z := by
  rw [normalizingConstant_def, integral_const_mul, ← normalizingConstant_def,
    normalizingConstant_scenario1Density_eq_one, mul_one]

/-- **Intended-domain non-vacuity of normalizing-constant invariance for the bimodal 1D Gaussian
mixture**: for any $Z > 0$, any Gaussian particle density $q = f(\cdot; m_q, \sigma^2)$ with
$\sigma^2 > 0$, and the scaled bimodal target $u(x) = Z \cdot \mathrm{scenario1Density}(x)$ on
$(\mathbb{R}, \mathrm{volume})$, all hypotheses of `velocityField_normalizedDensity_eq` hold and
the relative entropy gradient flow velocity field satisfies
$\mathbf{v}(p, q)(x) = \mathbf{v}(u, q)(x) = \mathbf{v}(\mathrm{scenario1Density}, q)(x)$ for every
$x \in \mathbb{R}$. -/
theorem velocityField_normalizedDensity_scenario1_eq
    {Z m_q σSq : ℝ} (hZ : 0 < Z) (hσ : 0 < σSq) (x : ℝ) :
    let u := fun y : ℝ ↦ Z * scenario1Density y
    let q := gaussianDensity1D m_q σSq
    velocityField (normalizedDensity volume u) q x = velocityField u q x ∧
      velocityField (normalizedDensity volume u) q x = velocityField scenario1Density q x := by
  intro u q
  have hZ_norm : 0 < normalizingConstant volume u := by
    dsimp [u]
    rw [normalizingConstant_smul_scenario1Density Z]
    exact hZ
  have hu_pos : ∀ y, 0 < u y := fun y ↦ mul_pos hZ (scenario1Density_pos y)
  have hq_pos : ∀ y, 0 < q y := fun y ↦ gaussianDensity1D_pos hσ y
  have h1 : velocityField (normalizedDensity volume u) q x = velocityField u q x :=
    velocityField_normalizedDensity_eq x hZ_norm hu_pos hq_pos
  have hnorm_eq : normalizedDensity volume u = scenario1Density := by
    ext y
    dsimp [u]
    rw [normalizedDensity_apply, normalizingConstant_smul_scenario1Density Z,
      mul_div_cancel_left₀ _ hZ.ne']
  refine ⟨h1, ?_⟩
  rw [hnorm_eq]

end NonVacuity

end Papers.arxiv_2110_02787
