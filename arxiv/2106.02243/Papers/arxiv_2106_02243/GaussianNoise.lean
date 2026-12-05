module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02243.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Canonical Gaussian Noise Model and AirComp Joint Probability Space

This module formalizes the probability-measure moment standardization for sensor measurements, the
canonical circularly symmetric complex white Gaussian receiver noise $\mathcal{CN}(0, \sigma^2
\mathbf{I}_M)$, and the canonical AirComp product probability space
$(\mathbf{x}, \mathbf{n}) \sim \mathcal{N}(0, \mathbf{I}_K) \times
\mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02243.integral_normalizedMeasurement_eq_zero`,
  `Papers.arxiv_2106_02243.integral_sq_normalizedMeasurement_eq_one`,
  `Papers.arxiv_2106_02243.integral_sq_sub_sum_measurement_eq`: measure-theoretic zero-mean,
  unit-variance, and MSE-scaling identities for affine measurement standardization.
* `Papers.arxiv_2106_02243.whiteComplexGaussianNoise`,
  `Papers.arxiv_2106_02243.isProbabilityMeasure_whiteComplexGaussianNoise`,
  `Papers.arxiv_2106_02243.posSemidef_noiseCov`: canonical circularly symmetric complex white
  Gaussian noise measure $\mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ on $\mathbb{C}^M$.
* `Papers.arxiv_2106_02243.integral_complexToRealVec_whiteComplexGaussianNoise`,
  `Papers.arxiv_2106_02243.integral_complexToRealVec_mul_whiteComplexGaussianNoise`,
  `Papers.arxiv_2106_02243.integral_mul_conj_whiteComplexGaussianNoise`: first- and second-order
  real/imaginary and complex conjugate moments of white complex Gaussian receiver noise.
* `Papers.arxiv_2106_02243.airCompMeasure`,
  `Papers.arxiv_2106_02243.isProbabilityMeasure_airCompMeasure`,
  `Papers.arxiv_2106_02243.sum_integral_normSq_mul_airCompMeasure`,
  `Papers.arxiv_2106_02243.integral_sq_fcOutput_sub_sum_airCompMeasure`: canonical joint
  probability space instantiating the transmit power and CMSE identities of `SystemModel`.

## Source correspondence

* Section II, Footnote 2 (lines 135–142): `integral_normalizedMeasurement_eq_zero`,
  `integral_sq_normalizedMeasurement_eq_one`, `integral_sq_sub_sum_measurement_eq`.
* Section II, Eqs. `\eqref{eq:rm_1}`, `\eqref{real_trans}`, and lines 165, 185:
  `whiteComplexGaussianNoise`, `integral_complexToRealVec_whiteComplexGaussianNoise`,
  `integral_complexToRealVec_mul_whiteComplexGaussianNoise`,
  `integral_mul_conj_whiteComplexGaussianNoise`.
* Section II, Eqs. `\eqref{eq:constraint}` and `\eqref{MSE}`–`\eqref{MSE_c}` (lines 158–205):
  `airCompMeasure`, `sum_integral_normSq_mul_airCompMeasure`,
  `integral_sq_fcOutput_sub_sum_airCompMeasure`.
-/

public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder

/-! ### Footnote 2: Probability-Measure Moment Standardization -/

/-- If a sensor measurement $x$ has mean $\mu_0$ on a probability space and $\delta \neq 0$, then
the normalized measurement $\bar{x} = (x - \mu_0) / \delta$ has mean zero. -/
theorem integral_normalizedMeasurement_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (μ₀ δ : ℝ) (hx : Integrable x μ)
    (hmean : ∫ ω, x ω ∂μ = μ₀) (hδ : δ ≠ 0) :
    ∫ ω, normalizedMeasurement μ₀ δ (x ω) ∂μ = 0 := by
  have hmul : ∀ ω : Ω, δ * normalizedMeasurement μ₀ δ (x ω) = x ω - μ₀ := fun ω ↦ by
    rw [normalizedMeasurement_def, mul_div_cancel₀ _ hδ]
  have hzero : δ * ∫ ω, normalizedMeasurement μ₀ δ (x ω) ∂μ = 0 := by
    rw [← integral_const_mul]
    simp_rw [hmul]
    rw [integral_sub hx (integrable_const μ₀), hmean, integral_const, probReal_univ, one_smul,
      sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hδ

/-- If a sensor measurement $x$ has centered second moment $\mathbb{E}[(x - \mu_0)^2] = \delta^2$
with $\delta \neq 0$, then the normalized measurement $\bar{x} = (x - \mu_0) / \delta$ has unit
second moment. -/
theorem integral_sq_normalizedMeasurement_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (μ₀ δ : ℝ) (hvar : ∫ ω, (x ω - μ₀) ^ 2 ∂μ = δ ^ 2) (hδ : δ ≠ 0) :
    ∫ ω, (normalizedMeasurement μ₀ δ (x ω)) ^ 2 ∂μ = 1 := by
  have hpoint : ∀ ω : Ω,
      (normalizedMeasurement μ₀ δ (x ω)) ^ 2 = (δ ^ 2)⁻¹ * (x ω - μ₀) ^ 2 := fun ω ↦ by
    rw [normalizedMeasurement_def, div_pow, div_eq_inv_mul]
  simp_rw [hpoint]
  rw [integral_const_mul, hvar, inv_mul_cancel₀ (pow_ne_zero 2 hδ)]

/-- Expected squared error equivalence between estimating the unnormalized sum $\sum_{k=1}^K x_k$
via $\delta s + K \mu_0$ and estimating the normalized sum $\sum_{k=1}^K \bar{x}_k$ via $s$. -/
theorem integral_sq_sub_sum_measurement_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (x : Fin K → Ω → ℝ) (s : Ω → ℝ) (μ₀ δ : ℝ) (hδ : δ ≠ 0) :
    ∫ ω, ((δ * s ω + (K : ℝ) * μ₀) - ∑ k : Fin K, x k ω) ^ 2 ∂μ =
      δ ^ 2 * ∫ ω, (s ω - ∑ k : Fin K, normalizedMeasurement μ₀ δ (x k ω)) ^ 2 ∂μ := by
  have hpoint : ∀ ω : Ω,
      ((δ * s ω + (K : ℝ) * μ₀) - ∑ k : Fin K, x k ω) ^ 2 =
        δ ^ 2 * (s ω - ∑ k : Fin K, normalizedMeasurement μ₀ δ (x k ω)) ^ 2 := fun ω ↦
    sq_sub_sum_measurement_eq (fun k ↦ x k ω) μ₀ δ (s ω) hδ
  simp_rw [hpoint]
  exact integral_const_mul _ _

/-! ### Canonical White Complex Gaussian Noise $\mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ -/

/-- Canonical circularly symmetric complex white Gaussian receiver noise measure
$\mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ across $M$ orthogonal frequency channels. -/
noncomputable def whiteComplexGaussianNoise (M : ℕ) (σ : ℝ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))

/-- Unfolding lemma for `whiteComplexGaussianNoise`. -/
theorem whiteComplexGaussianNoise_def (M : ℕ) (σ : ℝ) :
    whiteComplexGaussianNoise M σ =
      properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rfl

/-- `whiteComplexGaussianNoise M σ` is a probability measure. -/
theorem isProbabilityMeasure_whiteComplexGaussianNoise (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (whiteComplexGaussianNoise M σ) := by
  rw [whiteComplexGaussianNoise_def]
  infer_instance

/-- The noise covariance matrix $\sigma^2 \mathbf{I}_M \in \mathbb{C}^{M \times M}$ is positive
semidefinite for every $\sigma \in \mathbb{R}$. -/
theorem posSemidef_noiseCov (M : ℕ) (σ : ℝ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hfac : ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((σ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ *
        ((σ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, sq]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem integrable_mul_conj_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ) (m m' : Fin M) :
    Integrable (fun z : Fin M → ℂ ↦ z m * star (z m')) (whiteComplexGaussianNoise M σ) := by
  rw [whiteComplexGaussianNoise_def]
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) m m'

private theorem integrable_mul_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ) (m m' : Fin M) :
    Integrable (fun z : Fin M → ℂ ↦ z m * z m') (whiteComplexGaussianNoise M σ) := by
  rw [whiteComplexGaussianNoise_def]
  simpa using integrable_mul_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) m m'

/-- Complex conjugate second-moment identity
$\mathbb{E}[n_m \overline{n_{m'}}] = \sigma^2 \delta_{m, m'}$ for white complex Gaussian noise. -/
theorem integral_mul_conj_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ) (m m' : Fin M) :
    ∫ z, z m * star (z m') ∂whiteComplexGaussianNoise M σ =
      if m = m' then (σ ^ 2 : ℂ) else 0 := by
  rw [whiteComplexGaussianNoise_def]
  have h := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (posSemidef_noiseCov M σ) m m'
  simpa [Matrix.one_apply] using h

private theorem integral_mul_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ) (m m' : Fin M) :
    ∫ z, z m * z m' ∂whiteComplexGaussianNoise M σ = 0 := by
  rw [whiteComplexGaussianNoise_def]
  simpa using integral_mul_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (posSemidef_noiseCov M σ) m m'

private theorem integrable_eval_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ) (m : Fin M) :
    Integrable (fun z : Fin M → ℂ ↦ z m) (whiteComplexGaussianNoise M σ) := by
  rw [whiteComplexGaussianNoise_def, ← memLp_one_iff_integrable]
  exact memLp_apply_properComplexGaussianMeasure 0
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) m 1 (by simp)

private theorem integrable_complexToRealVec_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ)
    (m : Fin M) (i : Fin 2) :
    Integrable (fun z : Fin M → ℂ ↦ complexToRealVec (z m) i)
      (whiteComplexGaussianNoise M σ) := by
  have hz := integrable_eval_whiteComplexGaussianNoise σ m
  fin_cases i
  · exact Complex.reCLM.integrable_comp hz
  · exact Complex.imCLM.integrable_comp hz

/-- Each real and imaginary coordinate of `whiteComplexGaussianNoise M σ` has mean zero. -/
@[simp]
theorem integral_complexToRealVec_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ)
    (m : Fin M) (i : Fin 2) :
    ∫ z, complexToRealVec (z m) i ∂whiteComplexGaussianNoise M σ = 0 := by
  have hz_int : Integrable (fun z : Fin M → ℂ ↦ z) (whiteComplexGaussianNoise M σ) := by
    rw [integrable_pi_iff]
    exact fun j ↦ integrable_eval_whiteComplexGaussianNoise σ j
  have hm : ∫ z, z m ∂whiteComplexGaussianNoise M σ = 0 := by
    have hproj := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ) m) hz_int
    have hid : ∫ z, z ∂whiteComplexGaussianNoise M σ = 0 := by
      rw [whiteComplexGaussianNoise_def]
      exact integral_id_properComplexGaussianMeasure 0
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    simpa [hid] using hproj
  have hz := integrable_eval_whiteComplexGaussianNoise σ m
  fin_cases i
  · change ∫ z, Complex.reCLM (z m) ∂whiteComplexGaussianNoise M σ = 0
    rw [Complex.reCLM.integral_comp_comm hz, hm, map_zero]
  · change ∫ z, Complex.imCLM (z m) ∂whiteComplexGaussianNoise M σ = 0
    rw [Complex.imCLM.integral_comp_comm hz, hm, map_zero]

private theorem complexToRealVec_mul_eq (u v : ℂ) (i i' : Fin 2) :
    complexToRealVec u i * complexToRealVec v i' =
      match i, i' with
      | ⟨0, _⟩, ⟨0, _⟩ => (1 / 2 : ℝ) * (u * star v + u * v).re
      | ⟨0, _⟩, ⟨1, _⟩ => (1 / 2 : ℝ) * (u * v - u * star v).im
      | ⟨1, _⟩, ⟨0, _⟩ => (1 / 2 : ℝ) * (u * v + u * star v).im
      | ⟨1, _⟩, ⟨1, _⟩ => (1 / 2 : ℝ) * (u * star v - u * v).re := by
  fin_cases i <;> fin_cases i' <;>
    simp [complexToRealVec_apply_zero, complexToRealVec_apply_one] <;> ring

/-- Products of real/imaginary components of `whiteComplexGaussianNoise M σ` are integrable. -/
theorem integrable_complexToRealVec_mul_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ)
    (m m' : Fin M) (i i' : Fin 2) :
    Integrable (fun z ↦ complexToRealVec (z m) i * complexToRealVec (z m') i')
      (whiteComplexGaussianNoise M σ) := by
  have hconj := integrable_mul_conj_whiteComplexGaussianNoise σ m m'
  have hmul := integrable_mul_whiteComplexGaussianNoise σ m m'
  fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one]
  · convert (Complex.reCLM.integrable_comp (hconj.add hmul)).const_mul (1 / 2 : ℝ) using 1
    ext z; simpa using complexToRealVec_mul_eq (z m) (z m') 0 0
  · convert (Complex.imCLM.integrable_comp (hmul.sub hconj)).const_mul (1 / 2 : ℝ) using 1
    ext z; simpa using complexToRealVec_mul_eq (z m) (z m') 0 1
  · convert (Complex.imCLM.integrable_comp (hmul.add hconj)).const_mul (1 / 2 : ℝ) using 1
    ext z; simpa using complexToRealVec_mul_eq (z m) (z m') 1 0
  · convert (Complex.reCLM.integrable_comp (hconj.sub hmul)).const_mul (1 / 2 : ℝ) using 1
    ext z; simpa using complexToRealVec_mul_eq (z m) (z m') 1 1

/-- Real and imaginary parts of `whiteComplexGaussianNoise M σ` are uncorrelated across frequency
channels and components, each with variance $\sigma^2 / 2$. -/
theorem integral_complexToRealVec_mul_whiteComplexGaussianNoise {M : ℕ} (σ : ℝ)
    (m m' : Fin M) (i i' : Fin 2) :
    ∫ z, complexToRealVec (z m) i * complexToRealVec (z m') i' ∂whiteComplexGaussianNoise M σ =
      if m = m' ∧ i = i' then σ ^ 2 / 2 else 0 := by
  have hconj_int := integrable_mul_conj_whiteComplexGaussianNoise σ m m'
  have hmul_int := integrable_mul_whiteComplexGaussianNoise σ m m'
  have hconj_val := integral_mul_conj_whiteComplexGaussianNoise σ m m'
  have hmul_val := integral_mul_whiteComplexGaussianNoise σ m m'
  have hadd : Integrable (fun z : Fin M → ℂ ↦ z m * star (z m') + z m * z m')
      (whiteComplexGaussianNoise M σ) := hconj_int.add hmul_int
  have hsub : Integrable (fun z : Fin M → ℂ ↦ z m * star (z m') - z m * z m')
      (whiteComplexGaussianNoise M σ) := hconj_int.sub hmul_int
  have hadd' : Integrable (fun z : Fin M → ℂ ↦ z m * z m' + z m * star (z m'))
      (whiteComplexGaussianNoise M σ) := hmul_int.add hconj_int
  have hsub' : Integrable (fun z : Fin M → ℂ ↦ z m * z m' - z m * star (z m'))
      (whiteComplexGaussianNoise M σ) := hmul_int.sub hconj_int
  fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp_rw [show ∀ z : Fin M → ℂ,
        complexToRealVec (z m) 0 * complexToRealVec (z m') 0 =
          (1 / 2 : ℝ) * Complex.reCLM (z m * star (z m') + z m * z m') from
      fun z ↦ complexToRealVec_mul_eq (z m) (z m') 0 0]
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm hadd,
      integral_add hconj_int hmul_int, hconj_val, hmul_val, add_zero]
    by_cases h : m = m' <;> simp [h, ← Complex.ofReal_pow]; ring
  · simp_rw [show ∀ z : Fin M → ℂ,
        complexToRealVec (z m) 0 * complexToRealVec (z m') 1 =
          (1 / 2 : ℝ) * Complex.imCLM (z m * z m' - z m * star (z m')) from
      fun z ↦ complexToRealVec_mul_eq (z m) (z m') 0 1]
    rw [integral_const_mul, Complex.imCLM.integral_comp_comm hsub',
      integral_sub hmul_int hconj_int, hmul_val, hconj_val, zero_sub]
    by_cases h : m = m' <;> simp [h, ← Complex.ofReal_pow]
  · simp_rw [show ∀ z : Fin M → ℂ,
        complexToRealVec (z m) 1 * complexToRealVec (z m') 0 =
          (1 / 2 : ℝ) * Complex.imCLM (z m * z m' + z m * star (z m')) from
      fun z ↦ complexToRealVec_mul_eq (z m) (z m') 1 0]
    rw [integral_const_mul, Complex.imCLM.integral_comp_comm hadd',
      integral_add hmul_int hconj_int, hmul_val, hconj_val, zero_add]
    by_cases h : m = m' <;> simp [h, ← Complex.ofReal_pow]
  · simp_rw [show ∀ z : Fin M → ℂ,
        complexToRealVec (z m) 1 * complexToRealVec (z m') 1 =
          (1 / 2 : ℝ) * Complex.reCLM (z m * star (z m') - z m * z m') from
      fun z ↦ complexToRealVec_mul_eq (z m) (z m') 1 1]
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm hsub,
      integral_sub hconj_int hmul_int, hconj_val, hmul_val, sub_zero]
    by_cases h : m = m' <;> simp [h, ← Complex.ofReal_pow]; ring

/-! ### Canonical AirComp Joint Probability Space and Non-Vacuity -/

/-- Canonical AirComp joint probability measure
$(\mathbf{x}, \mathbf{n}) \sim \mathcal{N}(0, \mathbf{I}_K) \times
\mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ modeling independent standard normal sensor measurements
and circularly symmetric complex white Gaussian receiver noise. -/
noncomputable def airCompMeasure (K M : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin K) × (Fin M → ℂ)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)).prod
    (whiteComplexGaussianNoise M σ)

/-- Unfolding lemma for `airCompMeasure`. -/
theorem airCompMeasure_def (K M : ℕ) (σ : ℝ) :
    airCompMeasure K M σ =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)).prod
        (whiteComplexGaussianNoise M σ) := by
  rfl

/-- `airCompMeasure K M σ` is a probability measure. -/
theorem isProbabilityMeasure_airCompMeasure (K M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (airCompMeasure K M σ) := by
  rw [airCompMeasure_def]
  have := isProbabilityMeasure_whiteComplexGaussianNoise M σ
  infer_instance

private theorem memLp_signal_eval {K : ℕ} (k : Fin K) :
    MemLp (fun x : EuclideanSpace ℝ (Fin K) ↦ x k) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)) := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)) :=
    IsGaussian.memLp_id _ 2 (by simp)
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hid

private theorem integral_signal_eval {K : ℕ} (k : Fin K) :
    ∫ x : EuclideanSpace ℝ (Fin K), x k
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ) = 0 := by
  simpa using integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
    (1 : Matrix (Fin K) (Fin K) ℝ) k

private theorem integral_signal_mul_std {K : ℕ} (k j : Fin K) :
    ∫ x : EuclideanSpace ℝ (Fin K), x k * x j
      ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ) =
        if k = j then 1 else 0 := by
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin K)))
    (S := (1 : Matrix (Fin K) (Fin K) ℝ)) Matrix.PosSemidef.one k j
  rw [covariance_eq_sub (memLp_signal_eval k) (memLp_signal_eval j)] at hcov
  have hk := integral_signal_eval k
  have hj := integral_signal_eval j
  simp only [Pi.mul_apply, hk, hj, mul_zero, sub_zero, Matrix.one_apply] at hcov
  exact hcov

private theorem integral_airCompMeasure_prod_mul {K M : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (g : (Fin M → ℂ) → ℝ) :
    ∫ ω, f ω.1 * g ω.2 ∂airCompMeasure K M σ =
      (∫ x, f x ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
          (1 : Matrix (Fin K) (Fin K) ℝ)) *
        ∫ z, g z ∂whiteComplexGaussianNoise M σ := by
  rw [airCompMeasure_def]
  have := isProbabilityMeasure_whiteComplexGaussianNoise M σ
  exact integral_prod_mul f g

/-- Products of sensor measurement coordinates are integrable on `airCompMeasure K M σ`. -/
theorem integrable_signal_mul_airCompMeasure {K M : ℕ} (σ : ℝ) (k j : Fin K) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin K) × (Fin M → ℂ) ↦ ω.1 k * ω.1 j)
      (airCompMeasure K M σ) := by
  rw [airCompMeasure_def]
  have := isProbabilityMeasure_whiteComplexGaussianNoise M σ
  have hsig : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ x k * x j)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)) :=
    (memLp_signal_eval k).integrable_mul (memLp_signal_eval j)
  simpa using hsig.mul_prod (integrable_const (1 : ℝ))

/-- Sensor measurements on `airCompMeasure K M σ` are orthonormal:
$\mathbb{E}[x_k x_j] = \delta_{k, j}$. -/
theorem integral_signal_mul_airCompMeasure {K M : ℕ} (σ : ℝ) (k j : Fin K) :
    ∫ ω, ω.1 k * ω.1 j ∂airCompMeasure K M σ = if k = j then 1 else 0 := by
  have := isProbabilityMeasure_whiteComplexGaussianNoise M σ
  have h := integral_airCompMeasure_prod_mul (K := K) (M := M) σ
    (fun x ↦ x k * x j) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  rw [h, integral_signal_mul_std k j]

/-- Products of receiver noise real/imaginary coordinates are integrable on
`airCompMeasure K M σ`. -/
theorem integrable_noise_mul_airCompMeasure {K M : ℕ} (σ : ℝ)
    (m m' : Fin M) (i i' : Fin 2) :
    Integrable
      (fun ω : EuclideanSpace ℝ (Fin K) × (Fin M → ℂ) ↦
        complexToRealVec (ω.2 m) i * complexToRealVec (ω.2 m') i')
      (airCompMeasure K M σ) := by
  rw [airCompMeasure_def]
  have hnoise := integrable_complexToRealVec_mul_whiteComplexGaussianNoise σ m m' i i'
  simpa using (integrable_const (1 : ℝ)).mul_prod hnoise

/-- Receiver noise components on `airCompMeasure K M σ` are uncorrelated with variance
$\sigma^2 / 2$. -/
theorem integral_noise_mul_airCompMeasure {K M : ℕ} (σ : ℝ)
    (m m' : Fin M) (i i' : Fin 2) :
    ∫ ω, complexToRealVec (ω.2 m) i * complexToRealVec (ω.2 m') i' ∂airCompMeasure K M σ =
      if m = m' ∧ i = i' then σ ^ 2 / 2 else 0 := by
  have h := integral_airCompMeasure_prod_mul (K := K) (M := M) σ
    (fun _ ↦ (1 : ℝ)) (fun z ↦ complexToRealVec (z m) i * complexToRealVec (z m') i')
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  rw [h, integral_complexToRealVec_mul_whiteComplexGaussianNoise σ m m' i i']

/-- Cross-products of sensor measurements and receiver noise coordinates are integrable on
`airCompMeasure K M σ`. -/
theorem integrable_signal_noise_mul_airCompMeasure {K M : ℕ} (σ : ℝ)
    (k : Fin K) (m : Fin M) (i : Fin 2) :
    Integrable
      (fun ω : EuclideanSpace ℝ (Fin K) × (Fin M → ℂ) ↦ ω.1 k * complexToRealVec (ω.2 m) i)
      (airCompMeasure K M σ) := by
  rw [airCompMeasure_def]
  have hsig : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ x k)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (1 : Matrix (Fin K) (Fin K) ℝ)) :=
    (memLp_signal_eval k).integrable one_le_two
  have hnoise := integrable_complexToRealVec_whiteComplexGaussianNoise σ m i
  exact hsig.mul_prod hnoise

/-- Sensor measurements and receiver noise are uncorrelated on `airCompMeasure K M σ`. -/
@[simp]
theorem integral_signal_noise_mul_airCompMeasure {K M : ℕ} (σ : ℝ)
    (k : Fin K) (m : Fin M) (i : Fin 2) :
    ∫ ω, ω.1 k * complexToRealVec (ω.2 m) i ∂airCompMeasure K M σ = 0 := by
  rw [integral_airCompMeasure_prod_mul (f := fun x ↦ x k) (g := fun z ↦ complexToRealVec (z m) i),
    integral_signal_eval k, zero_mul]

/-- Instantiation of the expected transmit power identity
$\sum_{m=1}^M \mathbb{E}[|b_{km} x_k|^2] = \sum_{m=1}^M |\mathbf{b}_{km}|^2$ on the canonical
AirComp probability space `airCompMeasure K M σ`. -/
theorem sum_integral_normSq_mul_airCompMeasure {K M : ℕ} (σ : ℝ)
    (bk : Fin M → ℂ) (k : Fin K) :
    ∑ m : Fin M, ∫ ω, Complex.normSq (bk m * (ω.1 k : ℂ)) ∂airCompMeasure K M σ =
      sensorPower (fun m ↦ complexToRealVec (bk m)) := by
  refine sum_integral_normSq_mul_eq_sensorPower (airCompMeasure K M σ) bk (fun ω ↦ ω.1 k) ?_
  have h := integral_signal_mul_airCompMeasure (M := M) σ k k
  simpa [sq] using h

/-- Instantiation of the closed-form computation MSE identity
$\mathbb{E}[|r - \sum_{k=1}^K x_k|^2] = \mathrm{CMSE}$ on the canonical AirComp probability space
`airCompMeasure K M σ`. -/
theorem integral_sq_fcOutput_sub_sum_airCompMeasure {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    ∫ ω, (fcOutput g
        (realChannelOutput h b (fun k ↦ ω.1 k) (fun m ↦ complexToRealVec (ω.2 m))) -
        ∑ k : Fin K, ω.1 k) ^ 2 ∂airCompMeasure K M σ =
      cmse h σ g b :=
  integral_sq_fcOutput_sub_sum_eq_cmse (airCompMeasure K M σ) h σ g b
    (fun k ω ↦ ω.1 k) (fun m i ω ↦ complexToRealVec (ω.2 m) i)
    (fun k j ↦ integrable_signal_mul_airCompMeasure σ k j)
    (fun m m' i i' ↦ integrable_noise_mul_airCompMeasure σ m m' i i')
    (fun k m i ↦ integrable_signal_noise_mul_airCompMeasure σ k m i)
    (fun k j ↦ integral_signal_mul_airCompMeasure σ k j)
    (fun m m' i i' ↦ integral_noise_mul_airCompMeasure σ m m' i i')
    (fun k m i ↦ integral_signal_noise_mul_airCompMeasure σ k m i)

end Papers.arxiv_2106_02243
