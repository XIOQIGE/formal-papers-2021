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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem Formulation and Relative Entropy Gradient Flow (`arXiv:2110.02787`, Sections 2–3)

This module formalizes Section 2 (*Problem formulation*) and Section 3 (*Relative entropy gradient
flow*) of Xingdong Feng, Yuan Gao, Jian Huang, Yuling Jiao, and Xu Liu,
*"Relative Entropy Gradient Sampler for Unnormalized Distributions"*, `arXiv:2110.02787v1`.

## Main declarations

* `normalizingConstant`: The normalizing constant
  $Z = \int_{\mathcal{X}} u(\mathbf{x})\,\mathrm{d}\mathbf{x}$ of an unnormalized density $u$ with
  respect to a reference measure $\mu$.
* `normalizedDensity`: The normalized target probability density
  $p(\mathbf{x}) = u(\mathbf{x}) / Z$, with non-negativity, positivity, reconstruction $u = Z p$,
  and unit-mass normalization (`integral_normalizedDensity_eq_one`).
* `relativeEntropy`: The relative entropy (Kullback–Leibler divergence) between densities
  $$\mathbb{D}_{\mathrm{re}}(q \Vert p)
    = \int_{\mathcal{X}} q(\mathbf{x}) \log\left(\frac{q(\mathbf{x})}{p(\mathbf{x})}\right)
      \mathrm{d}\mathbf{x}.$$
* `mul_log_div_add_sub_eq_mul_klFun` and `relativeEntropy_eq_integral_klFun`: Representation of
  $\mathbb{D}_{\mathrm{re}}(q \Vert p)$ as the $f$-divergence integral of
  `InformationTheory.klFun` ($t \mapsto t \log t + 1 - t$).
* `relativeEntropy_nonneg` and `relativeEntropy_eq_zero_iff_ae_eq`: Gibbs' inequality
  $\mathbb{D}_{\mathrm{re}}(q \Vert p) \ge 0$ and characterization of equality
  $\mathbb{D}_{\mathrm{re}}(q \Vert p) = 0 \iff q = p$ $\mu$-a.e.
* `relativeEntropyFunctional`: The energy functional
  $\mathcal{F}[q] := \mathbb{D}_{\mathrm{re}}(q \Vert p)$, its decomposition
  `relativeEntropyFunctional_normalizedDensity_eq` with respect to $u$ and $\log Z$, and its
  unique minimization at $q = p$ $\mu$-a.e. (`relativeEntropyFunctional_min_at_target`,
  `relativeEntropyFunctional_le_self_iff_ae_eq`).
* `firstVariation` and `hasDerivAt_relativeEntropyFunctional_perturbation`: The first variation
  $\frac{\delta \mathcal{F}[q]}{\delta q}(\mathbf{x}) = \log\frac{q(\mathbf{x})}{p(\mathbf{x})}$,
  proved as the rigorous Gâteaux directional derivative of $\mathcal{F}[q + \varepsilon h]$ at
  $\varepsilon = 0$ along mass-preserving perturbations $\int h\,\mathrm{d}\mu = 0$.
* `wassersteinGrad` and `wassersteinGradVec`: The relative entropy Wasserstein gradient
  $\nabla_{W_2}\mathcal{F}[q] := \nabla \frac{\delta \mathcal{F}[q]}{\delta q}
  = \nabla \log\frac{q}{p}$ represented both via the Fréchet derivative `fderiv ℝ` and as a
  Hilbert-space vector gradient via `gradient`, bridged by `toDual_wassersteinGradVec` and
  `norm_wassersteinGradVec`.
* `divergence`, `divergence_eq_sum_inner_fderiv`, and
  `integral_divergence_mul_eq_neg_integral_inner_gradient`: Trace-based divergence
  $\mathrm{Div}(F)(\mathbf{x}) = \mathrm{tr}(\mathrm{D}F(\mathbf{x}))$ and $d$-dimensional
  Euclidean integration by parts
  $\int_{\mathbb{R}^d} \mathrm{Div}(F)\,\varphi\,\mathrm{d}\mathbf{x}
  = -\int_{\mathbb{R}^d} \langle F, \nabla\varphi \rangle\,\mathrm{d}\mathbf{x}$.
* `IsRelativeEntropyContinuityEq`, `energyDissipationRate`,
  `hasDerivAt_relativeEntropyFunctional_of_continuityEq`,
  `deriv_relativeEntropyFunctional_of_continuityEq`, and
  `deriv_relativeEntropyFunctional_nonpos_of_continuityEq`: Equation (4) (``), the
  continuity equation $\partial_t q_t = \mathrm{Div}(q_t \nabla_{W_2}\mathcal{F}[q_t])$, and
  Equation (6) (``), the energy dissipation theorem
  $\partial_t \mathcal{F}[q_t] = -\mathbb{E}_{q_t}[\Vert \nabla_{W_2}\mathcal{F}[q_t]\Vert^2]
  \le 0$, together with `energyDissipationRate_nonpos`, `energyDissipationRate_eq_zero_iff`,
  `hasDerivAt_relativeEntropy_integrand`, and `integral_continuity_mul_firstVariation`.
* `IsParticleFlowTrajectory`, `velocityField`, and `velocityVectorField`: The particle evolution
  differential equation $\frac{\mathrm{d}X_t}{\mathrm{d}t} = \mathbf{v}_t(X_t)$ for $t \ge 0$ and
  the particle velocity field $\mathbf{v}_t = \nabla \log\frac{p}{q_t}$, satisfying
  $\mathbf{v}_t = -\nabla_{W_2}\mathcal{F}[q_t]$ (`velocityField_eq_neg_wassersteinGrad`,
  `velocityVectorField_eq_neg_wassersteinGradVec`), normalizing-constant invariance
  (`velocityField_normalizedDensity_eq`, `velocityVectorField_normalizedDensity_eq`), and
  equilibrium trajectory invariance (`isParticleFlowTrajectory_velocityVectorField_const_eq_zero`).

## Source correspondence

* Section 2 (``, lines 268–301):
  * Line 272 ($Z = \int_{\mathcal{X}} u(\mathbf{x})\,\mathrm{d}\mathbf{x}$): `normalizingConstant`.
  * Line 274 ($p(\mathbf{x}) = u(\mathbf{x}) / Z$): `normalizedDensity`,
    `unnormalized_eq_normalizingConstant_mul`, `integral_normalizedDensity_eq_one`.
  * Equation (1) (``, line 283): `relativeEntropy`.
  * Line 287 ($\mathbb{D}_{\mathrm{re}}(q \Vert p) \ge 0$ and
    $\mathbb{D}_{\mathrm{re}}(q \Vert p) = 0 \iff q = p$ a.e.): `relativeEntropy_nonneg`,
    `relativeEntropy_eq_zero_iff_ae_eq`.
  * Equation (2) (``, line 289): `relativeEntropyFunctional`,
    `relativeEntropyFunctional_normalizedDensity_eq`.
  * Equation (3) (``, lines 294–297): `relativeEntropyFunctional_min_at_target`,
    `relativeEntropyFunctional_le_self_iff_ae_eq`.
* Section 3 (``, lines 304–354):
  * Line 318 ($\frac{\delta \mathcal{F}[q_t]}{\delta q_t} = \log\frac{q_t}{p}$): `firstVariation`,
    `hasDerivAt_relativeEntropyFunctional_perturbation`.
  * Equation (5) (``, line 321): `wassersteinGrad`, `wassersteinGradVec`,
    `wassersteinGrad_eq_score_sub`.
  * Equations (4) and (6) (``, line 313; ``, line 326):
    `divergence`, `divergence_eq_sum_inner_fderiv`,
    `integral_divergence_mul_eq_neg_integral_inner_gradient`,
    `IsRelativeEntropyContinuityEq`, `energyDissipationRate`,
    `hasDerivAt_relativeEntropyFunctional_of_continuityEq`,
    `deriv_relativeEntropyFunctional_of_continuityEq`,
    `deriv_relativeEntropyFunctional_nonpos_of_continuityEq`, `energyDissipationRate_nonpos`,
    `energyDissipationRate_eq_zero_iff`, `hasDerivAt_relativeEntropy_integrand`,
    `integral_continuity_mul_firstVariation`.
  * Equation (7) (``, line 335): `IsParticleFlowTrajectory`,
    `isParticleFlowTrajectory_const_of_eq_zero`, `isParticleFlowTrajectory_const_zero`,
    `isParticleFlowTrajectory_velocityVectorField_const_eq_zero`.
  * Equation (8) (``, line 340): `velocityField`, `velocityVectorField`,
    `velocityField_eq_neg_wassersteinGrad`, `velocityVectorField_eq_neg_wassersteinGradVec`,
    `velocityField_eq_score_sub`.
  * Equation (9) (``, line 347): `log_normalizedDensity_div_eq`,
    `hasFDerivAt_log_normalizedDensity_div`, `velocityField_normalizedDensity_eq`,
    `velocityVectorField_normalizedDensity_eq`, `wassersteinGrad_normalizedDensity_eq`,
    `energyDissipationRate_normalizedDensity_eq`.
-/

public section

open MeasureTheory Filter

namespace Papers.arxiv_2110_02787

/-! ## Section 2: Problem formulation -/

section PointwiseKLFun

variable {α : Type*}

/-- Pointwise identity relating the relative entropy integrand $q(x)\log(q(x)/p(x))$ to Mathlib's
convex Kullback–Leibler generator `InformationTheory.klFun` ($t \mapsto t \log t + 1 - t$):
for $p(x) > 0$,
$$q(x) \log\frac{q(x)}{p(x)} + p(x) - q(x)
  = p(x)\,\mathrm{klFun}\left(\frac{q(x)}{p(x)}\right).$$ -/
lemma mul_log_div_add_sub_eq_mul_klFun {q p : α → ℝ} {x : α} (hp : 0 < p x) :
    q x * Real.log (q x / p x) + p x - q x = p x * InformationTheory.klFun (q x / p x) := by
  have hp_ne : p x ≠ 0 := hp.ne'
  rw [InformationTheory.klFun_apply]
  calc
    q x * Real.log (q x / p x) + p x - q x
        = p x * (q x / p x) * Real.log (q x / p x) + p x * 1 - p x * (q x / p x) := by
          rw [mul_div_cancel₀ _ hp_ne, mul_one]
    _ = p x * (q x / p x * Real.log (q x / p x) + 1 - q x / p x) := by ring

end PointwiseKLFun

section ProblemFormulation

variable {α : Type*} [MeasurableSpace α]

/-- The normalizing constant $Z = \int_{\mathcal{X}} u(\mathbf{x})\,\mathrm{d}\mathbf{x}$ of an
unnormalized probability density function $u : \mathcal{X} \to [0, \infty)$ with respect to a
reference measure `μ`. -/
noncomputable def normalizingConstant (μ : Measure α) (u : α → ℝ) : ℝ :=
  ∫ x, u x ∂μ

/-- Unfolding lemma for `normalizingConstant`. -/
lemma normalizingConstant_def (μ : Measure α) (u : α → ℝ) :
    normalizingConstant μ u = ∫ x, u x ∂μ := by
  rfl

/-- If an unnormalized density `u` is non-negative almost everywhere, then its normalizing constant
$Z = \int_{\mathcal{X}} u(\mathbf{x})\,\mathrm{d}\mathbf{x}$ is non-negative. -/
lemma normalizingConstant_nonneg {μ : Measure α} {u : α → ℝ} (hu : ∀ᵐ x ∂μ, 0 ≤ u x) :
    0 ≤ normalizingConstant μ u :=
  integral_nonneg_of_ae hu

/-- The normalized target probability density $p(\mathbf{x}) = u(\mathbf{x}) / Z$ associated with
an unnormalized density $u$ and its normalizing constant $Z = \int u\,\mathrm{d}\mu$. -/
noncomputable def normalizedDensity (μ : Measure α) (u : α → ℝ) (x : α) : ℝ :=
  u x / normalizingConstant μ u

/-- Unfolding lemma for `normalizedDensity`. -/
lemma normalizedDensity_def (μ : Measure α) (u : α → ℝ) :
    normalizedDensity μ u = fun x ↦ u x / normalizingConstant μ u := by
  rfl

lemma normalizedDensity_apply (μ : Measure α) (u : α → ℝ) (x : α) :
    normalizedDensity μ u x = u x / normalizingConstant μ u := by
  rfl

/-- When the normalizing constant is non-negative and `0 ≤ u x`, the normalized density is
non-negative at `x`. -/
lemma normalizedDensity_nonneg {μ : Measure α} {u : α → ℝ} {x : α}
    (hZ : 0 ≤ normalizingConstant μ u) (hu : 0 ≤ u x) :
    0 ≤ normalizedDensity μ u x :=
  div_nonneg hu hZ

/-- When the normalizing constant is strictly positive and `0 < u x`, the normalized density is
strictly positive at `x`. -/
lemma normalizedDensity_pos {μ : Measure α} {u : α → ℝ} {x : α}
    (hZ : 0 < normalizingConstant μ u) (hu : 0 < u x) :
    0 < normalizedDensity μ u x :=
  div_pos hu hZ

/-- Reconstructing the unnormalized density from the normalized density and normalizing constant:
$u(\mathbf{x}) = Z \cdot p(\mathbf{x})$ when $Z \ne 0$. -/
lemma unnormalized_eq_normalizingConstant_mul {μ : Measure α} {u : α → ℝ}
    (hZ : normalizingConstant μ u ≠ 0) (x : α) :
    u x = normalizingConstant μ u * normalizedDensity μ u x := by
  simp [normalizedDensity, mul_div_cancel₀ _ hZ]

/-- When the normalizing constant $Z = \int u\,\mathrm{d}\mu$ is non-zero, the normalized density
$p = u / Z$ integrates to $1$. -/
lemma integral_normalizedDensity_eq_one {μ : Measure α} {u : α → ℝ}
    (hZ : normalizingConstant μ u ≠ 0) :
    ∫ x, normalizedDensity μ u x ∂μ = 1 := by
  simp only [normalizedDensity, integral_div, ← normalizingConstant_def]
  exact div_self hZ

/-- The relative entropy (Kullback–Leibler divergence) between probability density functions
$q$ and $p$ with respect to a reference measure `μ`:
$$\mathbb{D}_{\mathrm{re}}(q \Vert p) = \int_{\mathcal{X}} q(\mathbf{x})
\log\left(\frac{q(\mathbf{x})}{p(\mathbf{x})}\right)\,\mathrm{d}\mathbf{x}.$$ -/
noncomputable def relativeEntropy (μ : Measure α) (q p : α → ℝ) : ℝ :=
  ∫ x, q x * Real.log (q x / p x) ∂μ

/-- Unfolding lemma for `relativeEntropy`. -/
lemma relativeEntropy_def (μ : Measure α) (q p : α → ℝ) :
    relativeEntropy μ q p = ∫ x, q x * Real.log (q x / p x) ∂μ := by
  rfl

/-- The relative entropy of any density `p` with itself is zero:
$\mathbb{D}_{\mathrm{re}}(p \Vert p) = 0$. -/
@[simp, grind =]
lemma relativeEntropy_self (μ : Measure α) (p : α → ℝ) :
    relativeEntropy μ p p = 0 := by
  unfold relativeEntropy
  have h : (fun x ↦ p x * Real.log (p x / p x)) = fun _ ↦ (0 : ℝ) := by
    ext x
    by_cases hx : p x = 0
    · simp [hx]
    · simp [div_self hx]
  rw [h, integral_zero]

/-- When $p > 0$ $\mu$-a.e. and $q$, $p$, and $q \log(q/p)$ are $\mu$-integrable, the non-negative
$f$-divergence integrand $x \mapsto p(x)\,\mathrm{klFun}(q(x)/p(x))$ is $\mu$-integrable. -/
lemma integrable_mul_klFun {μ : Measure α} {q p : α → ℝ}
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    Integrable (fun x ↦ p x * InformationTheory.klFun (q x / p x)) μ := by
  refine ((hlog_int.add hp_int).sub hq_int).congr ?_
  filter_upwards [hp_pos] with x hx
  exact mul_log_div_add_sub_eq_mul_klFun hx

/-- For probability densities $q, p$ ($\int q\,\mathrm{d}\mu = \int p\,\mathrm{d}\mu = 1$) with
$p > 0$ $\mu$-a.e., the relative entropy equals the $f$-divergence integral of
`InformationTheory.klFun`:
$$\mathbb{D}_{\mathrm{re}}(q \Vert p)
= \int_{\mathcal{X}} p(\mathbf{x})\,\mathrm{klFun}\left(\frac{q(\mathbf{x})}{p(\mathbf{x})}\right)
\,\mathrm{d}\mathbf{x}.$$ -/
lemma relativeEntropy_eq_integral_klFun {μ : Measure α} {q p : α → ℝ}
    (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    relativeEntropy μ q p = ∫ x, p x * InformationTheory.klFun (q x / p x) ∂μ := by
  have h_ae : (fun x ↦ p x * InformationTheory.klFun (q x / p x)) =ᵐ[μ]
      fun x ↦ (q x * Real.log (q x / p x) + p x) - q x := by
    filter_upwards [hp_pos] with x hx
    exact (mul_log_div_add_sub_eq_mul_klFun hx).symm
  have h_add_int : Integrable (fun x ↦ q x * Real.log (q x / p x) + p x) μ :=
    hlog_int.add hp_int
  rw [integral_congr_ae h_ae, integral_sub h_add_int hq_int,
    integral_add hlog_int hp_int, hp_one, hq_one, add_sub_cancel_right, relativeEntropy_def]

/-- **Gibbs' inequality for probability densities**:
for probability densities $q, p$ with $q \ge 0$ and $p > 0$ $\mu$-a.e.,
$\mathbb{D}_{\mathrm{re}}(q \Vert p) \ge 0$. -/
lemma relativeEntropy_nonneg {μ : Measure α} {q p : α → ℝ}
    (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x) (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    0 ≤ relativeEntropy μ q p := by
  rw [relativeEntropy_eq_integral_klFun hp_pos hq_one hp_one hq_int hp_int hlog_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hq_nonneg, hp_pos] with x hqx hpx
  exact mul_nonneg hpx.le (InformationTheory.klFun_nonneg (div_nonneg hqx hpx.le))

/-- **Equality in Gibbs' inequality for probability densities**:
for probability densities $q, p$ with $q \ge 0$ and $p > 0$ $\mu$-a.e.,
$\mathbb{D}_{\mathrm{re}}(q \Vert p) = 0 \iff q(\mathbf{x}) = p(\mathbf{x})$ for $\mu$-a.e.
$\mathbf{x}$. -/
lemma relativeEntropy_eq_zero_iff_ae_eq {μ : Measure α} {q p : α → ℝ}
    (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x) (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    relativeEntropy μ q p = 0 ↔ q =ᵐ[μ] p := by
  constructor
  · intro h_zero
    rw [relativeEntropy_eq_integral_klFun hp_pos hq_one hp_one hq_int hp_int hlog_int] at h_zero
    have h_nonneg : 0 ≤ᵐ[μ] fun x ↦ p x * InformationTheory.klFun (q x / p x) := by
      filter_upwards [hq_nonneg, hp_pos] with x hqx hpx
      exact mul_nonneg hpx.le (InformationTheory.klFun_nonneg (div_nonneg hqx hpx.le))
    have h_int := integrable_mul_klFun hp_pos hq_int hp_int hlog_int
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_zero
    filter_upwards [h_ae_zero, hq_nonneg, hp_pos] with x hx0 hqx hpx
    simp only [Pi.zero_apply] at hx0
    rcases mul_eq_zero.mp hx0 with hpx0 | hkl0
    · exact absurd hpx0 hpx.ne'
    · have h_div_one : q x / p x = 1 :=
        (InformationTheory.klFun_eq_zero_iff (div_nonneg hqx hpx.le)).mp hkl0
      exact (div_eq_one_iff_eq hpx.ne').mp h_div_one
  · intro h_eq
    unfold relativeEntropy
    have h_ae : (fun x ↦ q x * Real.log (q x / p x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h_eq, hp_pos] with x hqp hpx
      rw [hqp, div_self hpx.ne', Real.log_one, mul_zero]
    rw [integral_congr_ae h_ae, integral_zero]

/-- The relative entropy energy functional $\mathcal{F}[q] := \mathbb{D}_{\mathrm{re}}(q \Vert p)$
for a target density $p$. -/
noncomputable def relativeEntropyFunctional (μ : Measure α) (p : α → ℝ) (q : α → ℝ) : ℝ :=
  relativeEntropy μ q p

/-- Unfolding lemma for `relativeEntropyFunctional`. -/
lemma relativeEntropyFunctional_def (μ : Measure α) (p q : α → ℝ) :
    relativeEntropyFunctional μ p q = relativeEntropy μ q p := by
  rfl

lemma relativeEntropyFunctional_apply (μ : Measure α) (p q : α → ℝ) :
    relativeEntropyFunctional μ p q = relativeEntropy μ q p := by
  rfl

/-- At the target density $q = p$, the relative entropy functional evaluates to zero:
$\mathcal{F}[p] = 0$. -/
lemma relativeEntropyFunctional_self (μ : Measure α) (p : α → ℝ) :
    relativeEntropyFunctional μ p p = 0 :=
  relativeEntropy_self μ p

/-- Pointwise decomposition of the relative entropy integrand for an unnormalized target density
$u$ with normalizing constant $Z = \int u\,\mathrm{d}\mu$: when $Z > 0$, $q(x) > 0$, and $u(x) > 0$,
$$q(x) \log\frac{q(x)}{u(x)/Z} = q(x) \log\frac{q(x)}{u(x)} + q(x) \log Z.$$ -/
lemma mul_log_div_normalizedDensity {μ : Measure α} {u q : α → ℝ} {x : α}
    (hZ : 0 < normalizingConstant μ u) (hq : 0 < q x) (hu : 0 < u x) :
    q x * Real.log (q x / normalizedDensity μ u x) =
      q x * Real.log (q x / u x) + q x * Real.log (normalizingConstant μ u) := by
  rw [normalizedDensity_apply]
  have h_div : q x / (u x / normalizingConstant μ u) =
      (q x / u x) * normalizingConstant μ u := by
    rw [div_div_eq_mul_div, mul_div_right_comm]
  rw [h_div, Real.log_mul (div_pos hq hu).ne' hZ.ne', mul_add]

/-- Decomposition of the relative entropy functional $\mathcal{F}[q]$ for a normalized density
$p = u / Z$ into the unnormalized cross-entropy integral and $\log Z$:
$$\mathcal{F}[q] = \int_{\mathcal{X}} q(\mathbf{x}) \log\frac{q(\mathbf{x})}{u(\mathbf{x})}
\,\mathrm{d}\mathbf{x} + \log Z.$$ -/
lemma relativeEntropyFunctional_normalizedDensity_eq {μ : Measure α} {u q : α → ℝ}
    (hZ : 0 < normalizingConstant μ u)
    (hq_pos : ∀ᵐ x ∂μ, 0 < q x) (hu_pos : ∀ᵐ x ∂μ, 0 < u x)
    (hq_one : ∫ x, q x ∂μ = 1) (hq_int : Integrable q μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / u x)) μ) :
    relativeEntropyFunctional μ (normalizedDensity μ u) q =
      (∫ x, q x * Real.log (q x / u x) ∂μ) + Real.log (normalizingConstant μ u) := by
  rw [relativeEntropyFunctional_apply, relativeEntropy_def]
  have h_ae : (fun x ↦ q x * Real.log (q x / normalizedDensity μ u x)) =ᵐ[μ]
      fun x ↦ q x * Real.log (q x / u x) + q x * Real.log (normalizingConstant μ u) := by
    filter_upwards [hq_pos, hu_pos] with x hqx hux
    exact mul_log_div_normalizedDensity hZ hqx hux
  rw [integral_congr_ae h_ae, integral_add hlog_int (hq_int.mul_const _),
    integral_mul_const, hq_one, one_mul]

/-- **Minimization of the relative entropy functional at the target density**:
for any probability density $q$, $\mathcal{F}[p] \le \mathcal{F}[q]$. -/
lemma relativeEntropyFunctional_min_at_target {μ : Measure α} {q p : α → ℝ}
    (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x) (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    relativeEntropyFunctional μ p p ≤ relativeEntropyFunctional μ p q := by
  rw [relativeEntropyFunctional_self, relativeEntropyFunctional_def]
  exact relativeEntropy_nonneg hq_nonneg hp_pos hq_one hp_one hq_int hp_int hlog_int

/-- **Uniqueness of the minimizer of the relative entropy functional**:
$\mathcal{F}[q] \le \mathcal{F}[p]$ if and only if $q(\mathbf{x}) = p(\mathbf{x})$ for $\mu$-a.e.
$\mathbf{x}$. -/
lemma relativeEntropyFunctional_le_self_iff_ae_eq {μ : Measure α} {q p : α → ℝ}
    (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x) (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (hq_one : ∫ x, q x ∂μ = 1) (hp_one : ∫ x, p x ∂μ = 1)
    (hq_int : Integrable q μ) (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ) :
    relativeEntropyFunctional μ p q ≤ relativeEntropyFunctional μ p p ↔ q =ᵐ[μ] p := by
  rw [relativeEntropyFunctional_self, relativeEntropyFunctional_def]
  have h_nonneg := relativeEntropy_nonneg hq_nonneg hp_pos hq_one hp_one hq_int hp_int hlog_int
  have h_iff :=
    relativeEntropy_eq_zero_iff_ae_eq hq_nonneg hp_pos hq_one hp_one hq_int hp_int hlog_int
  exact ⟨fun hle ↦ h_iff.mp (le_antisymm hle h_nonneg), fun h_ae ↦ le_of_eq (h_iff.mpr h_ae)⟩

end ProblemFormulation

/-! ## Section 3: Relative entropy gradient flow -/

section RelativeEntropyGradientFlow

variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first variation $\frac{\delta \mathcal{F}[q]}{\delta q}(\mathbf{x})
= \log\frac{q(\mathbf{x})}{p(\mathbf{x})}$ of the relative entropy functional $\mathcal{F}$ at
density $q$ with respect to target density $p$. -/
noncomputable def firstVariation (p q : α → ℝ) (x : α) : ℝ :=
  Real.log (q x / p x)

/-- Unfolding lemma for `firstVariation`. -/
lemma firstVariation_def (p q : α → ℝ) :
    firstVariation p q = fun x ↦ Real.log (q x / p x) := by
  rfl

lemma firstVariation_apply (p q : α → ℝ) (x : α) :
    firstVariation p q x = Real.log (q x / p x) := by
  rfl

/-- At the target density $q = p$, the first variation vanishes wherever $p(\mathbf{x}) > 0$:
$\frac{\delta \mathcal{F}[p]}{\delta p}(\mathbf{x}) = 0$. -/
lemma firstVariation_self {p : α → ℝ} {x : α} (hp : 0 < p x) :
    firstVariation p p x = 0 := by
  rw [firstVariation_apply, div_self hp.ne', Real.log_one]

/-- The relative entropy Wasserstein gradient
$$\nabla_{W_2}\mathcal{F}[q](\mathbf{x})
  := \nabla \frac{\delta \mathcal{F}[q]}{\delta q}(\mathbf{x})
  = \nabla \log\frac{q(\mathbf{x})}{p(\mathbf{x})},$$
represented as the Fréchet derivative `fderiv ℝ (firstVariation p q) x : E →L[ℝ] ℝ`. -/
noncomputable def wassersteinGrad (p q : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (firstVariation p q) x

/-- Unfolding lemma for `wassersteinGrad`. -/
lemma wassersteinGrad_def (p q : E → ℝ) (x : E) :
    wassersteinGrad p q x = fderiv ℝ (firstVariation p q) x := by
  rfl

lemma wassersteinGrad_apply (p q : E → ℝ) (x : E) :
    wassersteinGrad p q x = fderiv ℝ (fun y ↦ Real.log (q y / p y)) x := by
  rfl

/-- At the target density $q = p$ with $p > 0$, the Wasserstein gradient vanishes identically:
$\nabla_{W_2}\mathcal{F}[p](\mathbf{x}) = 0$. -/
lemma wassersteinGrad_self {p : E → ℝ} (hp : ∀ y, 0 < p y) (x : E) :
    wassersteinGrad p p x = 0 := by
  have h : firstVariation p p = fun _ ↦ (0 : ℝ) := funext fun y ↦ firstVariation_self (hp y)
  rw [wassersteinGrad_def, h, fderiv_const_apply]

/-- The velocity field driving the particle evolution of the relative entropy gradient flow:
$$\mathbf{v}_t(\mathbf{x}) = \nabla \log\frac{p(\mathbf{x})}{q_t(\mathbf{x})}.$$ -/
noncomputable def velocityField (p q : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ Real.log (p y / q y)) x

/-- Unfolding lemma for `velocityField`. -/
lemma velocityField_def (p q : E → ℝ) (x : E) :
    velocityField p q x = fderiv ℝ (fun y ↦ Real.log (p y / q y)) x := by
  rfl

lemma velocityField_apply (p q : E → ℝ) (x : E) :
    velocityField p q x = fderiv ℝ (fun y ↦ Real.log (p y / q y)) x := by
  rfl

/-- At the target density $q = p$ with $p > 0$, the velocity field vanishes identically:
$\mathbf{v}(\mathbf{x}) = \nabla \log(p(\mathbf{x})/p(\mathbf{x})) = 0$. -/
lemma velocityField_self {p : E → ℝ} (hp : ∀ y, 0 < p y) (x : E) :
    velocityField p p x = 0 := by
  have h : (fun y ↦ Real.log (p y / p y)) = fun _ ↦ (0 : ℝ) := by
    ext y
    exact firstVariation_self (hp y)
  rw [velocityField_def, h, fderiv_const_apply]

/-- **Velocity field as the negative Wasserstein gradient**: for positive densities $p, q > 0$,
$$\mathbf{v}_t(\mathbf{x}) = -\nabla_{W_2}\mathcal{F}[q_t](\mathbf{x})
= \nabla \log\frac{p(\mathbf{x})}{q_t(\mathbf{x})}.$$ -/
lemma velocityField_eq_neg_wassersteinGrad {p q : E → ℝ}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (x : E) :
    velocityField p q x = - wassersteinGrad p q x := by
  rw [velocityField_def, wassersteinGrad_def]
  have h : (fun y ↦ Real.log (p y / q y)) = fun y ↦ - firstVariation p q y := by
    ext y
    rw [firstVariation_apply, Real.log_div (hp y).ne' (hq y).ne',
      Real.log_div (hq y).ne' (hp y).ne', neg_sub]
  rw [h, fderiv_fun_neg]

/-- Additive decomposition of the log-density ratio for a normalized density $p = u / Z$:
when $Z > 0$, $u(x) > 0$, and $q(x) > 0$,
$$\log\frac{p(\mathbf{x})}{q(\mathbf{x})} = \log\frac{u(\mathbf{x})}{q(\mathbf{x})} - \log Z.$$ -/
lemma log_normalizedDensity_div_eq [MeasurableSpace α] {μ : Measure α} {u q : α → ℝ} {x : α}
    (hZ : 0 < normalizingConstant μ u) (hu : 0 < u x) (hq : 0 < q x) :
    Real.log (normalizedDensity μ u x / q x) =
      Real.log (u x / q x) - Real.log (normalizingConstant μ u) := by
  rw [normalizedDensity_apply, div_right_comm, Real.log_div (div_pos hu hq).ne' hZ.ne']

/-- If $\mathbf{y} \mapsto \log(u(\mathbf{y})/q(\mathbf{y}))$ has Fréchet derivative `f'` at `x`,
then $\mathbf{y} \mapsto \log(p(\mathbf{y})/q(\mathbf{y}))$ with $p = u / Z$ has the exact same
Fréchet derivative `f'` at `x`. -/
lemma hasFDerivAt_log_normalizedDensity_div [MeasurableSpace E] {μ : Measure E} {u q : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E}
    (hZ : 0 < normalizingConstant μ u) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y)
    (hf' : HasFDerivAt (fun y ↦ Real.log (u y / q y)) f' x) :
    HasFDerivAt (fun y ↦ Real.log (normalizedDensity μ u y / q y)) f' x := by
  have h_eq : (fun y ↦ Real.log (normalizedDensity μ u y / q y)) =
      fun y ↦ Real.log (u y / q y) - Real.log (normalizingConstant μ u) := by
    ext y
    exact log_normalizedDensity_div_eq hZ (hu y) (hq y)
  rw [h_eq]
  exact hf'.sub_const (Real.log (normalizingConstant μ u))

/-- **Normalizing-constant invariance of the relative entropy flow velocity field**:
for $p = u / Z$ with normalizing constant $Z > 0$ and positive densities $u, q > 0$,
$$\mathbf{v}_t(\mathbf{x}) = \nabla \log\frac{p(\mathbf{x})}{q_t(\mathbf{x})}
= \nabla \log\frac{u(\mathbf{x})}{q_t(\mathbf{x})},$$
so the velocity field does not depend on the unknown normalizing constant $Z$. -/
lemma velocityField_normalizedDensity_eq [MeasurableSpace E] {μ : Measure E} {u q : E → ℝ} (x : E)
    (hZ : 0 < normalizingConstant μ u) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) :
    velocityField (normalizedDensity μ u) q x = velocityField u q x := by
  simp only [velocityField_def]
  have h_eq : (fun y ↦ Real.log (normalizedDensity μ u y / q y)) =
      fun y ↦ Real.log (u y / q y) - Real.log (normalizingConstant μ u) := by
    ext y
    exact log_normalizedDensity_div_eq hZ (hu y) (hq y)
  rw [h_eq, fderiv_sub_const]

/-- Normalizing-constant invariance of the Wasserstein gradient:
$\nabla_{W_2}\mathcal{F}[q] = \nabla \log(q/p) = \nabla \log(q/u)$ when $p = u / Z$ with $Z > 0$
and $u, q > 0$. -/
lemma wassersteinGrad_normalizedDensity_eq [MeasurableSpace E] {μ : Measure E} {u q : E → ℝ} (x : E)
    (hZ : 0 < normalizingConstant μ u) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) :
    wassersteinGrad (normalizedDensity μ u) q x = wassersteinGrad u q x := by
  have hp : ∀ y, 0 < normalizedDensity μ u y := fun y ↦ normalizedDensity_pos hZ (hu y)
  have h1 := velocityField_eq_neg_wassersteinGrad hp hq x
  have h2 := velocityField_eq_neg_wassersteinGrad hu hq x
  have h3 := velocityField_normalizedDensity_eq x hZ hu hq
  rw [h1, h2] at h3
  exact neg_inj.mp h3

/-- Score-difference formula for the velocity field: when $u, q > 0$ are differentiable at `x`,
$$\mathbf{v}(\mathbf{x}) = \nabla \log\frac{u(\mathbf{x})}{q(\mathbf{x})}
= \frac{\nabla u(\mathbf{x})}{u(\mathbf{x})} - \frac{\nabla q(\mathbf{x})}{q(\mathbf{x})}.$$ -/
lemma velocityField_eq_score_sub {u q : E → ℝ} {x : E}
    (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y)
    (hdu : DifferentiableAt ℝ u x) (hdq : DifferentiableAt ℝ q x) :
    velocityField u q x = (u x)⁻¹ • fderiv ℝ u x - (q x)⁻¹ • fderiv ℝ q x := by
  rw [velocityField_def]
  have h_eq : (fun y ↦ Real.log (u y / q y)) =
      fun y ↦ Real.log (u y) - Real.log (q y) := by
    ext y
    exact Real.log_div (hu y).ne' (hq y).ne'
  rw [h_eq, fderiv_fun_sub (hdu.log (hu x).ne') (hdq.log (hq x).ne'),
    fderiv.log hdu (hu x).ne', fderiv.log hdq (hq x).ne']

/-- Score-difference formula for the Wasserstein gradient: when $p, q > 0$ are differentiable at
`x`,
$$\nabla_{W_2}\mathcal{F}[q](\mathbf{x}) = \nabla \log\frac{q(\mathbf{x})}{p(\mathbf{x})}
= \frac{\nabla q(\mathbf{x})}{q(\mathbf{x})} - \frac{\nabla p(\mathbf{x})}{p(\mathbf{x})}.$$ -/
lemma wassersteinGrad_eq_score_sub {p q : E → ℝ} {x : E}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hdp : DifferentiableAt ℝ p x) (hdq : DifferentiableAt ℝ q x) :
    wassersteinGrad p q x = (q x)⁻¹ • fderiv ℝ q x - (p x)⁻¹ • fderiv ℝ p x :=
  velocityField_eq_score_sub hq hp hdq hdp

/-- The energy dissipation rate functional of the relative entropy gradient flow:
$$-\mathbb{E}_{q_t}\!\left[\left\Vert \nabla_{W_2}\mathcal{F}[q_t]\right\Vert^2\right]
= -\int_{\mathcal{X}} q_t(\mathbf{x})
\left\Vert \nabla_{W_2}\mathcal{F}[q_t](\mathbf{x})\right\Vert^2\,\mathrm{d}\mathbf{x}.$$ -/
noncomputable def energyDissipationRate [MeasurableSpace E] (μ : Measure E) (p q : E → ℝ) : ℝ :=
  - ∫ x, q x * ‖wassersteinGrad p q x‖ ^ 2 ∂μ

/-- Unfolding lemma for `energyDissipationRate`. -/
lemma energyDissipationRate_def [MeasurableSpace E] (μ : Measure E) (p q : E → ℝ) :
    energyDissipationRate μ p q = - ∫ x, q x * ‖wassersteinGrad p q x‖ ^ 2 ∂μ := by
  rfl

/-- At the target density $q = p$ with $p > 0$, the energy dissipation rate is zero:
$-\mathbb{E}_p[\Vert \nabla_{W_2}\mathcal{F}[p]\Vert^2] = 0$. -/
lemma energyDissipationRate_self [MeasurableSpace E] (μ : Measure E) {p : E → ℝ}
    (hp : ∀ y, 0 < p y) :
    energyDissipationRate μ p p = 0 := by
  rw [energyDissipationRate_def]
  have h : (fun x ↦ p x * ‖wassersteinGrad p p x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x
    rw [wassersteinGrad_self hp x, norm_zero, sq, mul_zero, mul_zero]
  rw [h, integral_zero, neg_zero]

/-- **Non-positivity of the energy dissipation rate**:
for any non-negative density $q_t \ge 0$ $\mu$-a.e.,
$-\mathbb{E}_{q_t}[\Vert \nabla_{W_2}\mathcal{F}[q_t]\Vert^2] \le 0$. -/
lemma energyDissipationRate_nonpos [MeasurableSpace E] {μ : Measure E} {p q : E → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) :
    energyDissipationRate μ p q ≤ 0 := by
  rw [energyDissipationRate_def, neg_nonpos]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hq] with x hqx
  exact mul_nonneg hqx (sq_nonneg _)

/-- **Characterization of zero energy dissipation**: for a strictly positive density $q > 0$
$\mu$-a.e., the energy dissipation rate vanishes if and only if the Wasserstein gradient
$\nabla_{W_2}\mathcal{F}[q]$ vanishes $\mu$-a.e. -/
lemma energyDissipationRate_eq_zero_iff [MeasurableSpace E] {μ : Measure E} {p q : E → ℝ}
    (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hint : Integrable (fun x ↦ q x * ‖wassersteinGrad p q x‖ ^ 2) μ) :
    energyDissipationRate μ p q = 0 ↔ ∀ᵐ x ∂μ, wassersteinGrad p q x = 0 := by
  rw [energyDissipationRate_def, neg_eq_zero]
  have h_nonneg : 0 ≤ᵐ[μ] fun x ↦ q x * ‖wassersteinGrad p q x‖ ^ 2 := by
    filter_upwards [hq] with x hqx
    exact mul_nonneg hqx.le (sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg_ae h_nonneg hint]
  constructor
  · intro h_zero
    filter_upwards [h_zero, hq] with x hx0 hqx
    simp only [Pi.zero_apply] at hx0
    rcases mul_eq_zero.mp hx0 with hqx0 | hnorm0
    · exact absurd hqx0 hqx.ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro h_grad
    filter_upwards [h_grad] with x hx0
    change q x * ‖wassersteinGrad p q x‖ ^ 2 = 0
    rw [hx0, norm_zero, sq, mul_zero, mul_zero]

/-- Normalizing-constant invariance of the energy dissipation rate: replacing $p = u / Z$ by the
unnormalized density $u$ leaves the dissipation rate unchanged. -/
lemma energyDissipationRate_normalizedDensity_eq [MeasurableSpace E] {μ : Measure E} {u q : E → ℝ}
    (hZ : 0 < normalizingConstant μ u) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) :
    energyDissipationRate μ (normalizedDensity μ u) q = energyDissipationRate μ u q := by
  simp only [energyDissipationRate_def]
  congr 2
  ext x
  rw [wassersteinGrad_normalizedDensity_eq x hZ hu hq]

/-- **Chain-rule time derivative of the relative entropy integrand** underlying the energy
dissipation identity: if $s \mapsto q_s(\mathbf{x})$ has time derivative
$\partial_t q_t(\mathbf{x}) = q'(\mathbf{x})$ at time $t$, with $q_t(\mathbf{x}) > 0$ and
$p(\mathbf{x}) > 0$, then
$$\frac{\partial}{\partial t}\left(q_t(\mathbf{x}) \log\frac{q_t(\mathbf{x})}{p(\mathbf{x})}\right)
= (\partial_t q_t(\mathbf{x}))
  \left(\frac{\delta \mathcal{F}[q_t]}{\delta q_t}(\mathbf{x}) + 1\right).$$ -/
lemma hasDerivAt_relativeEntropy_integrand {q : ℝ → α → ℝ} {q' p : α → ℝ} {t : ℝ} {x : α}
    (hq' : HasDerivAt (fun s ↦ q s x) (q' x) t) (hqt : 0 < q t x) (hp : 0 < p x) :
    HasDerivAt (fun s ↦ q s x * Real.log (q s x / p x))
      (q' x * (firstVariation p (q t) x + 1)) t := by
  have h_div : HasDerivAt (fun s ↦ q s x / p x) (q' x / p x) t := hq'.div_const (p x)
  have h_log : HasDerivAt (fun s ↦ Real.log (q s x / p x))
      ((q' x / p x) / (q t x / p x)) t := h_div.log (div_pos hqt hp).ne'
  have h_mul := hq'.mul h_log
  convert h_mul using 1
  rw [firstVariation_apply]
  have hqt_ne : q t x ≠ 0 := hqt.ne'
  have hp_ne : p x ≠ 0 := hp.ne'
  field_simp

/-- **Mass-conserving integral reduction for the time derivative of relative entropy**:
when $\partial_t q_t = q'$ satisfies mass conservation $\int q'\,\mathrm{d}\mu = 0$, the $+1$ term
in $\int (\partial_t q_t) \left(\frac{\delta \mathcal{F}[q_t]}{\delta q_t} + 1\right)\mathrm{d}\mu$
integrates to zero, yielding $\int (\partial_t q_t) \frac{\delta \mathcal{F}[q_t]}{\delta q_t}
\,\mathrm{d}\mu$. -/
lemma integral_continuity_mul_firstVariation [MeasurableSpace α] {μ : Measure α}
    {p q q' : α → ℝ}
    (hq'_zero : ∫ x, q' x ∂μ = 0)
    (hint_fv : Integrable (fun x ↦ q' x * firstVariation p q x) μ)
    (hint_q' : Integrable q' μ) :
    ∫ x, q' x * (firstVariation p q x + 1) ∂μ = ∫ x, q' x * firstVariation p q x ∂μ := by
  have h_eq : (fun x ↦ q' x * (firstVariation p q x + 1)) =
      fun x ↦ q' x * firstVariation p q x + q' x := by
    ext x
    ring
  rw [h_eq, integral_add hint_fv hint_q', hq'_zero, add_zero]

/-- A curve $X : \mathbb{R} \to E$ is a trajectory of the particle evolution ODE
$$\frac{\mathrm{d}X_t}{\mathrm{d}t} = \mathbf{v}_t(X_t), \quad t \ge 0$$
driven by a time-dependent velocity field $\mathbf{v} : \mathbb{R} \to E \to E$. -/
def IsParticleFlowTrajectory (v : ℝ → E → E) (X : ℝ → E) : Prop :=
  ∀ t ≥ 0, HasDerivAt X (v t (X t)) t

/-- Unfolding lemma for `IsParticleFlowTrajectory`. -/
lemma isParticleFlowTrajectory_def (v : ℝ → E → E) (X : ℝ → E) :
    IsParticleFlowTrajectory v X = ∀ t ≥ 0, HasDerivAt X (v t (X t)) t := by
  rfl

lemma isParticleFlowTrajectory_iff (v : ℝ → E → E) (X : ℝ → E) :
    IsParticleFlowTrajectory v X ↔ ∀ t ≥ 0, HasDerivAt X (v t (X t)) t := by
  rfl

/-- At an equilibrium point $x_0$ where the velocity field vanishes ($\mathbf{v}_t(x_0) = 0$ for
all $t \ge 0$, as occurs when $q_t = p$), the constant curve $X_t = x_0$ is a valid particle flow
trajectory. -/
lemma isParticleFlowTrajectory_const_of_eq_zero {v : ℝ → E → E} {x₀ : E}
    (hv : ∀ t ≥ 0, v t x₀ = 0) :
    IsParticleFlowTrajectory v (fun _ ↦ x₀) := by
  intro t ht
  rw [hv t ht]
  exact hasDerivAt_const t x₀

/-- For the zero velocity field $\mathbf{v}_t \equiv 0$ (corresponding to stationary target density
$q_t = p$), every constant curve $X_t = x_0$ satisfies `IsParticleFlowTrajectory`. -/
lemma isParticleFlowTrajectory_const_zero (x₀ : E) :
    IsParticleFlowTrajectory (fun _ _ ↦ (0 : E)) (fun _ ↦ x₀) :=
  isParticleFlowTrajectory_const_of_eq_zero (fun _ _ ↦ rfl)

end RelativeEntropyGradientFlow

section FirstVariationPerturbation

open scoped Topology

variable {α : Type*}

/-- **First-variation directional derivative of the relative entropy functional**:
for a mass-preserving perturbation $q + \varepsilon h$ ($\int_{\mathcal{X}} h\,\mathrm{d}\mu = 0$)
satisfying dominated-convergence regularity around $\varepsilon = 0$, the map
$\varepsilon \mapsto \mathcal{F}[q + \varepsilon h]$ is differentiable at $\varepsilon = 0$ with
Gâteaux derivative
$$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
  \mathcal{F}[q + \varepsilon h]
  = \int_{\mathcal{X}} h(\mathbf{x})\,\frac{\delta \mathcal{F}[q]}{\delta q}(\mathbf{x})
    \,\mathrm{d}\mu(\mathbf{x}).$$ -/
theorem hasDerivAt_relativeEntropyFunctional_perturbation [MeasurableSpace α]
    (μ : Measure α) {p q h : α → ℝ} {s : Set ℝ} {bound : α → ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hq_pos : ∀ᵐ x ∂μ, 0 < q x) (hp_pos : ∀ᵐ x ∂μ, 0 < p x)
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ (q x + ε * h x) * Real.log ((q x + ε * h x) / p x)) μ)
    (h_int₀ : Integrable (fun x ↦ q x * Real.log (q x / p x)) μ)
    (h_deriv_meas : AEStronglyMeasurable (fun x ↦ h x * (firstVariation p q x + 1)) μ)
    (h_pos_nhds : ∀ᵐ x ∂μ, ∀ ε ∈ s, 0 < q x + ε * h x)
    (h_bound : ∀ᵐ x ∂μ, ∀ ε ∈ s,
      ‖h x * (firstVariation p (fun y ↦ q y + ε * h y) x + 1)‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (hh_zero : ∫ x, h x ∂μ = 0)
    (hh_int : Integrable h μ) :
    Integrable (fun x ↦ h x * firstVariation p q x) μ ∧
      HasDerivAt (fun ε ↦ relativeEntropyFunctional μ p (fun x ↦ q x + ε * h x))
        (∫ x, h x * firstVariation p q x ∂μ) 0 := by
  let F : ℝ → α → ℝ := fun ε x ↦ (q x + ε * h x) * Real.log ((q x + ε * h x) / p x)
  let F' : ℝ → α → ℝ := fun ε x ↦ h x * (firstVariation p (fun y ↦ q y + ε * h y) x + 1)
  have hF_int₀ : Integrable (F 0) μ := by
    simp only [F, zero_mul, add_zero]
    exact h_int₀
  have hF'_meas₀ : AEStronglyMeasurable (F' 0) μ := by
    simp only [F', zero_mul, add_zero]
    exact h_deriv_meas
  have h_diff : ∀ᵐ x ∂μ, ∀ ε ∈ s, HasDerivAt (fun r ↦ F r x) (F' ε x) ε := by
    filter_upwards [hq_pos, hp_pos, h_pos_nhds] with x hqx hpx hx_pos ε hε
    have hq_deriv : HasDerivAt (fun r ↦ q x + r * h x) (h x) ε := by
      have h_id := (hasDerivAt_const ε (q x)).add ((hasDerivAt_id ε).mul_const (h x))
      simp only [zero_add, one_mul] at h_id
      exact h_id
    by_cases hε0 : ε = 0
    · subst hε0
      have hqt : 0 < q x + 0 * h x := by
        simp only [zero_mul, add_zero]
        exact hqx
      exact hasDerivAt_relativeEntropy_integrand (q := fun r y ↦ q y + r * h y) hq_deriv
        hqt hpx
    · exact hasDerivAt_relativeEntropy_integrand (q := fun r y ↦ q y + r * h y) hq_deriv
        (hx_pos ε hε) hpx
  obtain ⟨hF'_int, h_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas hF_int₀
    hF'_meas₀ h_bound h_bound_int h_diff
  have hF'_int₀ : Integrable (fun x ↦ h x * (firstVariation p q x + 1)) μ := by
    simp only [F', zero_mul, add_zero] at hF'_int
    exact hF'_int
  have h_fv_int : Integrable (fun x ↦ h x * firstVariation p q x) μ := by
    refine (hF'_int₀.sub hh_int).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  refine ⟨h_fv_int, ?_⟩
  have h_eq_int : ∫ x, F' 0 x ∂μ = ∫ x, h x * firstVariation p q x ∂μ := by
    simp only [F', zero_mul, add_zero]
    exact integral_continuity_mul_firstVariation hh_zero h_fv_int hh_int
  rw [h_eq_int] at h_deriv
  exact h_deriv

end FirstVariationPerturbation

section VectorGradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Vector-valued Wasserstein gradient of the relative entropy functional at `q`:
$$\nabla_{W_2}\mathcal{F}[q](\mathbf{x})
  = \nabla \frac{\delta \mathcal{F}[q]}{\delta q}(\mathbf{x})
  = \nabla \log\frac{q(\mathbf{x})}{p(\mathbf{x})} \in E.$$ -/
noncomputable def wassersteinGradVec (p q : E → ℝ) (x : E) : E :=
  gradient (firstVariation p q) x

/-- Unfolding lemma for `wassersteinGradVec`. -/
lemma wassersteinGradVec_def (p q : E → ℝ) (x : E) :
    wassersteinGradVec p q x = gradient (firstVariation p q) x := by
  rfl

/-- Vector-valued particle velocity field of the relative entropy gradient flow:
$$\mathbf{v}_t(\mathbf{x}) = \nabla \log\frac{p(\mathbf{x})}{q_t(\mathbf{x})} \in E.$$ -/
noncomputable def velocityVectorField (p q : E → ℝ) (x : E) : E :=
  gradient (fun y ↦ Real.log (p y / q y)) x

/-- Unfolding lemma for `velocityVectorField`. -/
lemma velocityVectorField_def (p q : E → ℝ) (x : E) :
    velocityVectorField p q x = gradient (fun y ↦ Real.log (p y / q y)) x := by
  rfl

/-- Fréchet–Riesz dual correspondence for the vector-valued Wasserstein gradient. -/
lemma toDual_wassersteinGradVec (p q : E → ℝ) (x : E) :
    (InnerProductSpace.toDual ℝ E) (wassersteinGradVec p q x) = wassersteinGrad p q x := by
  rw [wassersteinGradVec_def, wassersteinGrad_def, toDual_gradient]

/-- The Hilbert-space norm of `wassersteinGradVec` equals the dual operator norm of
`wassersteinGrad`. -/
lemma norm_wassersteinGradVec (p q : E → ℝ) (x : E) :
    ‖wassersteinGradVec p q x‖ = ‖wassersteinGrad p q x‖ := by
  rw [← toDual_wassersteinGradVec, LinearIsometryEquiv.norm_map]

/-- Fréchet–Riesz dual correspondence for the vector-valued velocity field. -/
lemma toDual_velocityVectorField (p q : E → ℝ) (x : E) :
    (InnerProductSpace.toDual ℝ E) (velocityVectorField p q x) = velocityField p q x := by
  rw [velocityVectorField_def, velocityField_def, toDual_gradient]

/-- The Hilbert-space norm of `velocityVectorField` equals the dual operator norm of
`velocityField`. -/
lemma norm_velocityVectorField (p q : E → ℝ) (x : E) :
    ‖velocityVectorField p q x‖ = ‖velocityField p q x‖ := by
  rw [← toDual_velocityVectorField, LinearIsometryEquiv.norm_map]

/-- At the target density $q = p$ with $p > 0$, the vector-valued Wasserstein gradient vanishes. -/
lemma wassersteinGradVec_self {p : E → ℝ} (hp : ∀ y, 0 < p y) (x : E) :
    wassersteinGradVec p p x = 0 := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_wassersteinGradVec, wassersteinGrad_self hp x, map_zero]

/-- At the target density $q = p$ with $p > 0$, the vector-valued velocity field vanishes. -/
lemma velocityVectorField_self {p : E → ℝ} (hp : ∀ y, 0 < p y) (x : E) :
    velocityVectorField p p x = 0 := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_velocityVectorField, velocityField_self hp x, map_zero]

/-- **Vector-valued velocity field as the negative Wasserstein gradient**: for positive densities
$p, q > 0$, $\mathbf{v}_t(\mathbf{x}) = -\nabla_{W_2}\mathcal{F}[q_t](\mathbf{x})$. -/
lemma velocityVectorField_eq_neg_wassersteinGradVec {p q : E → ℝ}
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (x : E) :
    velocityVectorField p q x = - wassersteinGradVec p q x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_neg, toDual_velocityVectorField, toDual_wassersteinGradVec,
    velocityField_eq_neg_wassersteinGrad hp hq x]

/-- **Vector-valued normalizing-constant invariance**: for $p = u / Z$ with $Z > 0$ and
$u, q > 0$, $\nabla \log(p / q) = \nabla \log(u / q)$ in $E$. -/
lemma velocityVectorField_normalizedDensity_eq [MeasurableSpace E] {μ : Measure E} {u q : E → ℝ}
    (x : E) (hZ : 0 < normalizingConstant μ u) (hu : ∀ y, 0 < u y) (hq : ∀ y, 0 < q y) :
    velocityVectorField (normalizedDensity μ u) q x = velocityVectorField u q x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_velocityVectorField, toDual_velocityVectorField,
    velocityField_normalizedDensity_eq x hZ hu hq]

/-- Bridging Equations (7) and (8): a curve $X_t$ is a particle flow trajectory for
$\mathbf{v}_t = \nabla \log(p / q_t)$ if and only if it is a trajectory for
$-\nabla_{W_2}\mathcal{F}[q_t]$. -/
lemma isParticleFlowTrajectory_velocityVectorField_iff_neg_wassersteinGradVec
    {p : E → ℝ} {q : ℝ → E → ℝ} {X : ℝ → E}
    (hp : ∀ y, 0 < p y) (hq : ∀ t ≥ 0, ∀ y, 0 < q t y) :
    IsParticleFlowTrajectory (fun t x ↦ velocityVectorField p (q t) x) X ↔
      IsParticleFlowTrajectory (fun t x ↦ - wassersteinGradVec p (q t) x) X := by
  constructor <;> intro h t ht
  · have := h t ht
    dsimp only at this ⊢
    rwa [velocityVectorField_eq_neg_wassersteinGradVec hp (hq t ht)] at this
  · have := h t ht
    dsimp only at this ⊢
    rwa [← velocityVectorField_eq_neg_wassersteinGradVec hp (hq t ht)] at this

/-- Constant particle trajectory at an equilibrium point where the vector-valued velocity field
vanishes for all $t \ge 0$. -/
lemma isParticleFlowTrajectory_velocityVectorField_const_of_eq_zero
    {p : E → ℝ} {q : ℝ → E → ℝ} {x₀ : E}
    (hv : ∀ t ≥ 0, velocityVectorField p (q t) x₀ = 0) :
    IsParticleFlowTrajectory (fun t x ↦ velocityVectorField p (q t) x) (fun _ ↦ x₀) :=
  isParticleFlowTrajectory_const_of_eq_zero hv

/-- Bridging Equations (7) and (8) at the target equilibrium $q_t = p$ with $p > 0$: the
velocity vector field vanishes via $\mathbf{v}_t = -\nabla_{W_2}\mathcal{F}[q_t]$, so every
constant curve $X_t = x_0$ is a particle flow trajectory. -/
lemma isParticleFlowTrajectory_velocityVectorField_const_eq_zero
    {p : E → ℝ} {q : ℝ → E → ℝ} {x₀ : E}
    (hp : ∀ y, 0 < p y) (hq : ∀ t ≥ 0, q t = p) :
    IsParticleFlowTrajectory (fun t x ↦ velocityVectorField p (q t) x) (fun _ ↦ x₀) := by
  refine isParticleFlowTrajectory_const_of_eq_zero fun t ht ↦ ?_
  rw [hq t ht, velocityVectorField_eq_neg_wassersteinGradVec hp hp x₀,
    wassersteinGradVec_self hp x₀, neg_zero]

end VectorGradientFlow

section DivergenceAndEnergyDissipation

open scoped Topology

/-- The divergence of a vector field $F : E \to E$ at `x`, defined as the linear-map trace of its
Fréchet derivative $\mathrm{Div}(F)(\mathbf{x}) = \mathrm{tr}(\mathrm{D}F(\mathbf{x}))$. -/
noncomputable def divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)

/-- Unfolding lemma for `divergence`. -/
lemma divergence_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x : E) :
    divergence F x = LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
  rfl

/-- In $d$-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`, the divergence of `F` equals
the sum of diagonal partial derivatives along the standard orthonormal basis:
$$\mathrm{Div}(F)(\mathbf{x})
  = \sum_{i=1}^d \langle \mathrm{D}F(\mathbf{x})\mathbf{e}_i, \mathbf{e}_i \rangle.$$ -/
lemma divergence_eq_sum_inner_fderiv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence F x = ∑ i : Fin d,
      inner ℝ (fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [divergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, real_inner_comm]
  rfl

private lemma integral_coordinate_ibp {n : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hF : ∀ x, DifferentiableAt ℝ F x)
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (i : Fin (n + 1))
    (h1 : Integrable (fun x ↦
      inner ℝ (F x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) * φ x) volume)
    (h2 : Integrable (fun x ↦
      inner ℝ (fderiv ℝ F x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) * φ x) volume)
    (h3 : Integrable (fun x ↦
      inner ℝ (F x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) volume) :
    ∫ x, inner ℝ (fderiv ℝ F x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) * φ x =
      - ∫ x, inner ℝ (F x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e_pi : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  let e_lp : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let ψ : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := e_pi.trans e_lp
  have he_pi : MeasurePreserving e_pi (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  have he_lp : MeasurePreserving e_lp volume volume := by
    refine ⟨e_lp.measurable, ?_⟩
    change Measure.map (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) volume = volume
    exact (PiLp.volume_preserving_toLp (Fin (n + 1))).map_eq
  have hψ : MeasurePreserving ψ (volume.prod volume) volume := he_lp.comp he_pi
  have h1' : Integrable
      (fun z : ℝ × (Fin n → ℝ) ↦ inner ℝ (F (ψ z)) (e i) * φ (ψ z)) (volume.prod volume) :=
    (hψ.integrable_comp_emb ψ.measurableEmbedding).mpr h1
  have h2' : Integrable
      (fun z : ℝ × (Fin n → ℝ) ↦ inner ℝ (fderiv ℝ F (ψ z) (e i)) (e i) * φ (ψ z))
      (volume.prod volume) :=
    (hψ.integrable_comp_emb ψ.measurableEmbedding).mpr h2
  have h3' : Integrable
      (fun z : ℝ × (Fin n → ℝ) ↦ inner ℝ (F (ψ z)) (e i) * fderiv ℝ φ (ψ z) (e i))
      (volume.prod volume) :=
    (hψ.integrable_comp_emb ψ.measurableEmbedding).mpr h3
  have h_ae_int : ∀ᵐ y : Fin n → ℝ,
      Integrable (fun r : ℝ ↦ inner ℝ (F (ψ (r, y))) (e i) * φ (ψ (r, y))) ∧
      Integrable (fun r : ℝ ↦ inner ℝ (fderiv ℝ F (ψ (r, y)) (e i)) (e i) * φ (ψ (r, y))) ∧
      Integrable (fun r : ℝ ↦ inner ℝ (F (ψ (r, y))) (e i) * fderiv ℝ φ (ψ (r, y)) (e i)) :=
    (h1'.prod_left_ae.and (h2'.prod_left_ae.and h3'.prod_left_ae))
  have h_ae_ibp : ∀ᵐ y : Fin n → ℝ,
      ∫ r : ℝ, inner ℝ (fderiv ℝ F (ψ (r, y)) (e i)) (e i) * φ (ψ (r, y)) =
        - ∫ r : ℝ, inner ℝ (F (ψ (r, y))) (e i) * fderiv ℝ φ (ψ (r, y)) (e i) := by
    filter_upwards [h_ae_int] with y ⟨hy1, hy2, hy3⟩
    have h_line (r : ℝ) : ψ (r, y) = ψ (0, y) + r • e i := by
      ext j
      simp only [ψ, e_pi, e_lp, e, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.coe_toLp,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hψ_deriv (r : ℝ) : HasDerivAt (fun s ↦ ψ (s, y)) (e i) r := by
      have h_eq : (fun s ↦ ψ (s, y)) = fun s ↦ ψ (0, y) + s • e i := funext h_line
      rw [h_eq]
      have h_d := (hasDerivAt_const r (ψ (0, y))).add ((hasDerivAt_id r).smul_const (e i))
      simp only [zero_add, one_smul] at h_d
      exact h_d
    have hu_deriv (r : ℝ) : HasDerivAt (fun s ↦ inner ℝ (F (ψ (s, y))) (e i))
        (inner ℝ (fderiv ℝ F (ψ (r, y)) (e i)) (e i)) r := by
      have hF_r := (hF (ψ (r, y))).hasFDerivAt.comp_hasDerivAt r (hψ_deriv r)
      let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (e i)
      have hL : HasDerivAt (fun s ↦ L (F (ψ (s, y)))) (L (fderiv ℝ F (ψ (r, y)) (e i))) r :=
        L.hasFDerivAt.comp_hasDerivAt r hF_r
      have h_fn : (fun s ↦ L (F (ψ (s, y)))) = fun s ↦ inner ℝ (F (ψ (s, y))) (e i) := by
        ext s
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      have h_val : L (fderiv ℝ F (ψ (r, y)) (e i)) =
          inner ℝ (fderiv ℝ F (ψ (r, y)) (e i)) (e i) := by
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [h_fn, h_val] at hL
      exact hL
    have hv_deriv (r : ℝ) : HasDerivAt (fun s ↦ φ (ψ (s, y)))
        (fderiv ℝ φ (ψ (r, y)) (e i)) r :=
      (hφ (ψ (r, y))).hasFDerivAt.comp_hasDerivAt r (hψ_deriv r)
    have h_ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun r _ ↦ hu_deriv r) (fun r _ ↦ hv_deriv r) hy3 hy2 hy1
    linarith
  rw [← hψ.integral_comp' (fun x ↦ inner ℝ (fderiv ℝ F x (e i)) (e i) * φ x),
    ← hψ.integral_comp' (fun x ↦ inner ℝ (F x) (e i) * fderiv ℝ φ x (e i)),
    integral_prod_symm _ h2', integral_prod_symm _ h3', ← integral_neg]
  exact integral_congr_ae h_ae_ibp

/-- **Euclidean integration by parts** for the divergence and gradient on
`EuclideanSpace ℝ (Fin d)`:
$$\int_{\mathbb{R}^d} \mathrm{Div}(F)(\mathbf{x})\,\varphi(\mathbf{x})\,\mathrm{d}\mathbf{x}
  = -\int_{\mathbb{R}^d} \langle F(\mathbf{x}), \nabla\varphi(\mathbf{x}) \rangle
    \,\mathrm{d}\mathbf{x}.$$ -/
theorem integral_divergence_mul_eq_neg_integral_inner_gradient {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ x, DifferentiableAt ℝ F x)
    (hφ : ∀ x, DifferentiableAt ℝ φ x)
    (h_prod_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (F x) (EuclideanSpace.basisFun (Fin d) ℝ i) * φ x) volume)
    (h_div_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) * φ x) volume)
    (h_grad_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (F x) (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ i)) volume) :
    ∫ x, divergence F x * φ x = - ∫ x, inner ℝ (F x) (gradient φ x) := by
  cases d with
  | zero =>
    have h_lhs (x : EuclideanSpace ℝ (Fin 0)) : divergence F x * φ x = 0 := by
      rw [divergence_eq_sum_inner_fderiv, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
    have h_rhs (x : EuclideanSpace ℝ (Fin 0)) : inner ℝ (F x) (gradient φ x) = 0 := by
      rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).sum_inner_mul_inner (F x) (gradient φ x),
        Finset.univ_eq_empty, Finset.sum_empty]
    simp_rw [h_lhs, h_rhs, integral_zero, neg_zero]
  | succ n =>
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have h_lhs (x : EuclideanSpace ℝ (Fin (n + 1))) :
        divergence F x * φ x = ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ F x (e i)) (e i) * φ x := by
      rw [divergence_eq_sum_inner_fderiv, Finset.sum_mul]
    have h_rhs (x : EuclideanSpace ℝ (Fin (n + 1))) :
        inner ℝ (F x) (gradient φ x) =
          ∑ i : Fin (n + 1), inner ℝ (F x) (e i) * fderiv ℝ φ x (e i) := by
      rw [← e.sum_inner_mul_inner (F x) (gradient φ x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [inner_gradient_right, starRingEnd_apply, star_trivial]
    simp_rw [h_lhs, h_rhs]
    rw [integral_finsetSum _ fun i _ ↦ h_div_int i,
      integral_finsetSum _ fun i _ ↦ h_grad_int i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_coordinate_ibp F φ hF hφ i (h_prod_int i) (h_div_int i) (h_grad_int i)

/-- **Equation (4) (``) — Relative entropy continuity equation**:
a time-dependent family of densities $\{q_t\}$ satisfies the Wasserstein gradient flow continuity
equation at time $t$ with time derivative $q'_t = \partial_t q_t$ when
$$\partial_t q_t(\mathbf{x})
  = \mathrm{Div}\left(q_t(\mathbf{x})\,\nabla_{W_2}\mathcal{F}[q_t](\mathbf{x})\right).$$ -/
def IsRelativeEntropyContinuityEq {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (q q' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : Prop :=
  (∀ x, HasDerivAt (fun s ↦ q s x) (q' t x) t) ∧
    ∀ x, q' t x = divergence (fun y ↦ q t y • wassersteinGradVec p (q t) y) x

/-- Unfolding lemma for `IsRelativeEntropyContinuityEq`. -/
lemma isRelativeEntropyContinuityEq_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (q q' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    IsRelativeEntropyContinuityEq p q q' t =
      ((∀ x, HasDerivAt (fun s ↦ q s x) (q' t x) t) ∧
        ∀ x, q' t x = divergence (fun y ↦ q t y • wassersteinGradVec p (q t) y) x) := by
  rfl

/-- **Equation (6) (``) — Energy dissipation theorem**:
along any density evolution $q_t$ on $\mathbb{R}^d$ satisfying the continuity equation
`IsRelativeEntropyContinuityEq` at time $t$, mass conservation $\int q'_t = 0$, Leibniz
dominated-convergence regularity, and Euclidean integration-by-parts integrability, the relative
entropy functional $\mathcal{F}[q_t]$ decays at rate
$$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{F}[q_t]
  = -\mathbb{E}_{q_t}\!\left[\left\Vert \nabla_{W_2}\mathcal{F}[q_t]\right\Vert^2\right].$$ -/
theorem hasDerivAt_relativeEntropyFunctional_of_continuityEq {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {q q' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {s : Set ℝ}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x)
    (hq_pos : ∀ x, 0 < q t x)
    (hcont : IsRelativeEntropyContinuityEq p q q' t)
    (hs : s ∈ 𝓝 t)
    (h_meas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ q r x * Real.log (q r x / p x)) volume)
    (h_int_t : Integrable (fun x ↦ q t x * Real.log (q t x / p x)) volume)
    (h_deriv_meas :
      AEStronglyMeasurable (fun x ↦ q' t x * (firstVariation p (q t) x + 1)) volume)
    (h_pos_nhds : ∀ᵐ x, ∀ r ∈ s, 0 < q r x)
    (hq_deriv_nhds : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u ↦ q u x) (q' r x) r)
    (h_bound : ∀ᵐ x, ∀ r ∈ s,
      ‖q' r x * (firstVariation p (q r) x + 1)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume)
    (hq'_zero : ∫ x, q' t x = 0)
    (hq'_int : Integrable (q' t) volume)
    (hF_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x)
    (hφ_diff : ∀ x, DifferentiableAt ℝ (firstVariation p (q t)) x)
    (h_prod_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_div_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (fderiv ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_grad_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ (firstVariation p (q t)) x
          (EuclideanSpace.basisFun (Fin d) ℝ i)) volume) :
    HasDerivAt (fun r ↦ relativeEntropyFunctional volume p (q r))
      (energyDissipationRate volume p (q t)) t := by
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦ q r x * Real.log (q r x / p x)
  let G' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r x ↦ q' r x * (firstVariation p (q r) x + 1)
  have h_diff : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u ↦ G u x) (G' r x) r := by
    filter_upwards [h_pos_nhds, hq_deriv_nhds] with x hx_pos hx_deriv r hr
    by_cases hrt : r = t
    · subst hrt
      exact hasDerivAt_relativeEntropy_integrand (hcont.1 x) (hq_pos x) (hp_pos x)
    · exact hasDerivAt_relativeEntropy_integrand (hx_deriv r hr) (hx_pos r hr) (hp_pos x)
  obtain ⟨hG'_int, h_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs h_meas h_int_t
    h_deriv_meas h_bound h_bound_int h_diff
  have hint_fv : Integrable (fun x ↦ q' t x * firstVariation p (q t) x) volume := by
    refine (hG'_int.sub hq'_int).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  have h_mass := integral_continuity_mul_firstVariation hq'_zero hint_fv hq'_int
  have h_eq_div : (fun x ↦ q' t x * firstVariation p (q t) x) =
      fun x ↦ divergence (fun y ↦ q t y • wassersteinGradVec p (q t) y) x *
        firstVariation p (q t) x := by
    ext x
    rw [hcont.2 x]
  have h_ibp := integral_divergence_mul_eq_neg_integral_inner_gradient hF_diff hφ_diff
    h_prod_int h_div_int h_grad_int
  have h_inner_eq : (fun x ↦ inner ℝ (q t x • wassersteinGradVec p (q t) x)
      (gradient (firstVariation p (q t)) x)) =
      fun x ↦ q t x * ‖wassersteinGrad p (q t) x‖ ^ 2 := by
    ext x
    rw [← wassersteinGradVec_def, inner_smul_left, real_inner_self_eq_norm_sq,
      norm_wassersteinGradVec]
    simp only [starRingEnd_apply, star_trivial]
  have h_rate : ∫ x, G' t x = energyDissipationRate volume p (q t) := by
    calc
      ∫ x, G' t x = ∫ x, q' t x * firstVariation p (q t) x := h_mass
      _ = ∫ x, divergence (fun y ↦ q t y • wassersteinGradVec p (q t) y) x *
            firstVariation p (q t) x := by rw [h_eq_div]
      _ = - ∫ x, inner ℝ (q t x • wassersteinGradVec p (q t) x)
            (gradient (firstVariation p (q t)) x) := h_ibp
      _ = - ∫ x, q t x * ‖wassersteinGrad p (q t) x‖ ^ 2 := by rw [h_inner_eq]
      _ = energyDissipationRate volume p (q t) := (energyDissipationRate_def _ _ _).symm
  rw [h_rate] at h_deriv
  exact h_deriv

/-- Corollary of Equation (6): exact `deriv` form of the energy dissipation identity
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{F}[q_t]
  = -\mathbb{E}_{q_t}[\Vert \nabla_{W_2}\mathcal{F}[q_t]\Vert^2]$. -/
theorem deriv_relativeEntropyFunctional_of_continuityEq {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {q q' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {s : Set ℝ}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x)
    (hq_pos : ∀ x, 0 < q t x)
    (hcont : IsRelativeEntropyContinuityEq p q q' t)
    (hs : s ∈ 𝓝 t)
    (h_meas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ q r x * Real.log (q r x / p x)) volume)
    (h_int_t : Integrable (fun x ↦ q t x * Real.log (q t x / p x)) volume)
    (h_deriv_meas :
      AEStronglyMeasurable (fun x ↦ q' t x * (firstVariation p (q t) x + 1)) volume)
    (h_pos_nhds : ∀ᵐ x, ∀ r ∈ s, 0 < q r x)
    (hq_deriv_nhds : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u ↦ q u x) (q' r x) r)
    (h_bound : ∀ᵐ x, ∀ r ∈ s,
      ‖q' r x * (firstVariation p (q r) x + 1)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume)
    (hq'_zero : ∫ x, q' t x = 0)
    (hq'_int : Integrable (q' t) volume)
    (hF_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x)
    (hφ_diff : ∀ x, DifferentiableAt ℝ (firstVariation p (q t)) x)
    (h_prod_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_div_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (fderiv ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_grad_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ (firstVariation p (q t)) x
          (EuclideanSpace.basisFun (Fin d) ℝ i)) volume) :
    deriv (fun r ↦ relativeEntropyFunctional volume p (q r)) t =
      energyDissipationRate volume p (q t) :=
  (hasDerivAt_relativeEntropyFunctional_of_continuityEq hp_pos hq_pos hcont hs h_meas h_int_t
    h_deriv_meas h_pos_nhds hq_deriv_nhds h_bound h_bound_int hq'_zero hq'_int hF_diff hφ_diff
    h_prod_int h_div_int h_grad_int).deriv

/-- Corollary of Equation (6): non-positivity of the time derivative of relative entropy along the
continuity equation, $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{F}[q_t] \le 0$. -/
theorem deriv_relativeEntropyFunctional_nonpos_of_continuityEq {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {q q' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {s : Set ℝ}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x)
    (hq_pos : ∀ x, 0 < q t x)
    (hcont : IsRelativeEntropyContinuityEq p q q' t)
    (hs : s ∈ 𝓝 t)
    (h_meas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ q r x * Real.log (q r x / p x)) volume)
    (h_int_t : Integrable (fun x ↦ q t x * Real.log (q t x / p x)) volume)
    (h_deriv_meas :
      AEStronglyMeasurable (fun x ↦ q' t x * (firstVariation p (q t) x + 1)) volume)
    (h_pos_nhds : ∀ᵐ x, ∀ r ∈ s, 0 < q r x)
    (hq_deriv_nhds : ∀ᵐ x, ∀ r ∈ s, HasDerivAt (fun u ↦ q u x) (q' r x) r)
    (h_bound : ∀ᵐ x, ∀ r ∈ s,
      ‖q' r x * (firstVariation p (q r) x + 1)‖ ≤ bound x)
    (h_bound_int : Integrable bound volume)
    (hq'_zero : ∫ x, q' t x = 0)
    (hq'_int : Integrable (q' t) volume)
    (hF_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x)
    (hφ_diff : ∀ x, DifferentiableAt ℝ (firstVariation p (q t)) x)
    (h_prod_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_div_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (fderiv ℝ (fun y ↦ q t y • wassersteinGradVec p (q t) y) x
        (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) * firstVariation p (q t) x) volume)
    (h_grad_int : ∀ i : Fin d, Integrable (fun x ↦
      inner ℝ (q t x • wassersteinGradVec p (q t) x)
        (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ (firstVariation p (q t)) x
          (EuclideanSpace.basisFun (Fin d) ℝ i)) volume) :
    deriv (fun r ↦ relativeEntropyFunctional volume p (q r)) t ≤ 0 := by
  rw [deriv_relativeEntropyFunctional_of_continuityEq hp_pos hq_pos hcont hs h_meas h_int_t
    h_deriv_meas h_pos_nhds hq_deriv_nhds h_bound h_bound_int hq'_zero hq'_int hF_diff hφ_diff
    h_prod_int h_div_int h_grad_int]
  exact energyDissipationRate_nonpos (ae_of_all _ fun x ↦ (hq_pos x).le)

end DivergenceAndEnergyDissipation

end Papers.arxiv_2110_02787
