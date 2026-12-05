module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muah Kim, Onur Günlü, Rafael F. Schaefer,
   "Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
   Communication", arXiv:2102.04737 (v1), https://arxiv.org/abs/2102.04737. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2102_04737.PrivacyAccounting

/-!
# Subsampled 1D Gaussian Mixture Privacy Analysis and Non-Asymptotic RDP Bounds

This module formalizes the subsampled one-dimensional Gaussian mixture analysis of Appendix A
(`\label{app:Theorem1proof}`, equations (14)–(23), lines 270–320) of Kim, Günlü, and Schaefer,
*Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
Communication* (`arXiv:2102.04737v1`), and proves genuine measure-theoretic Hellinger-integral,
Rényi-divergence, and $T$-round $(\varepsilon, \delta)$-LDP guarantees under standard Lean axioms:

1. **Subsampled 1D Gaussian densities and probability measures** (equations (14)–(15)):
   `refGaussianPDF`, `shiftGaussianPDF`, `subsampledGaussianPDF`, their positivity,
   measurability, integrability, and unit-integral identities, together with their measure-valued
   counterparts `refGaussianMeasure`, `shiftGaussianMeasure`, and `subsampledGaussianMeasure`
   (`isProbabilityMeasure_subsampledGaussianMeasure`, `refGaussianMeasure_eq_withDensity`,
   `shiftGaussianMeasure_eq_withDensity`, `subsampledGaussianMeasure_eq_withDensity`).
2. **Binomial moment expansion, exact $\chi^2$-divergence, and variance rescaling**
   (equations (18)–(22)): `change_of_measure_pow_succ`, `change_of_measure_binomial_sum`,
   `integral_subsampledGaussianPDF_term_zero`, `integral_subsampledGaussianPDF_term_one`,
   `refGaussianPDF_mul_ratio_pow_eq`, `integral_refGaussianPDF_mul_ratio_pow`,
   `integrable_refGaussianPDF_chiSq_shiftGaussianPDF`,
   `integral_refGaussianPDF_chiSq_shiftGaussianPDF` ($= \exp(4 / \sigma^2) - 1$),
   `integral_subsampledGaussianPDF_term_two_le`, `four_div_sq_le_exp_four_div_sq_sub_one`,
   `choose_two_mul_integral_subsampledGaussianPDF_term_two_le`, `subsampledRdpCost`,
   `subsampledRdpCost_eq_baseRdpCost`, and `subsampledRdpCost_order_eq_baseRdpCost`.
3. **Exact measure-theoretic Hellinger integrals, symmetric non-asymptotic RDP bounds,
   $T$-round $(\varepsilon, \delta)$-LDP, and benchmark witnesses**: `subsampledRdpUpperBound`,
   `subsampledRdpUpperBound_nonneg`, `subsampledRdpUpperBound_two`,
   `hellingerIntegral_subsampledGaussianMeasure_ref`,
   `hellingerIntegral_subsampledGaussianMeasure_ref_le`,
   `hellingerIntegral_ref_subsampledGaussianMeasure_le`, `renyiDiv_subsampledGaussianMeasure_le`,
   `renyiDiv_ref_subsampledGaussianMeasure_le`,
   `isApproxIndistinguishable_pi_subsampledGaussianMeasure`,
   `benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs`, and
   `exists_subsampledGaussianMeasure_benchmark_joint_witness`.

## Source correspondence

- `FL_LDP_ICASSP_latest_v11_LongerWebsiteversion.tex`:
  - Appendix A (`\label{app:Theorem1proof}`, lines 270–275, eqs. (14)–(15)): `refGaussianPDF`,
    `shiftGaussianPDF`, `subsampledGaussianPDF`, `refGaussianMeasure`, `shiftGaussianMeasure`,
    `subsampledGaussianMeasure`.
  - Appendix A (lines 276–309, eqs. (18)–(21)): `change_of_measure_pow_succ`,
    `change_of_measure_binomial_sum`, `integral_subsampledGaussianPDF_term_zero`,
    `integral_subsampledGaussianPDF_term_one`, `integral_subsampledGaussianPDF_term_two_le`,
    `integral_refGaussianPDF_chiSq_shiftGaussianPDF`,
    `choose_two_mul_integral_subsampledGaussianPDF_term_two_le`.
  - Appendix A (lines 310–320, eqs. (22)–(23)): `subsampledRdpCost`,
    `subsampledRdpCost_eq_baseRdpCost`, `subsampledRdpCost_order_eq_baseRdpCost`,
    `subsampledRdpUpperBound`, `hellingerIntegral_subsampledGaussianMeasure_ref`,
    `hellingerIntegral_ref_subsampledGaussianMeasure_le`, `renyiDiv_subsampledGaussianMeasure_le`,
    `renyiDiv_ref_subsampledGaussianMeasure_le`,
    `isApproxIndistinguishable_pi_subsampledGaussianMeasure`,
    `benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs`, and
    `exists_subsampledGaussianMeasure_benchmark_joint_witness`.

## Formalization Notes

Dropping higher-order terms in Appendix A (lines 303–318, equations (20)–(23)) underestimates the
exact order-$2$ Rényi divergence at benchmark parameters $\sigma = 1$, $q = 10^{-3}$ under
`ValidPrivacyRegime` (`benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs`), whereas
`subsampledRdpUpperBound` and `isApproxIndistinguishable_pi_subsampledGaussianMeasure` provide an
unconditional non-asymptotic repair witnessed at benchmark parameters by
`exists_subsampledGaussianMeasure_benchmark_joint_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2102_04737

/-! ### Subsampled 1D Gaussian Densities and Probability Measures -/

section SubsampledGaussianModel

/-- Reference one-dimensional Gaussian density $\mu_0$ of $\mathcal{N}(0, C^2 \sigma^2)$. -/
def refGaussianPDF (C σ z : ℝ) : ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (C ^ 2 * σ ^ 2)) z

/-- Unfolding lemma for `refGaussianPDF`. -/
lemma refGaussianPDF_def (C σ z : ℝ) :
    refGaussianPDF C σ z = gaussianPDFReal 0 (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by rfl

/-- Evaluation lemma for `refGaussianPDF`. -/
@[simp, grind =] lemma refGaussianPDF_apply (C σ z : ℝ) :
    refGaussianPDF C σ z = gaussianPDFReal 0 (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by rfl

/-- Shifted one-dimensional Gaussian density $\mu_1$ of $\mathcal{N}(2C, C^2 \sigma^2)$. -/
def shiftGaussianPDF (C σ z : ℝ) : ℝ :=
  gaussianPDFReal (2 * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z

/-- Unfolding lemma for `shiftGaussianPDF`. -/
lemma shiftGaussianPDF_def (C σ z : ℝ) :
    shiftGaussianPDF C σ z = gaussianPDFReal (2 * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by rfl

/-- Evaluation lemma for `shiftGaussianPDF`. -/
@[simp, grind =] lemma shiftGaussianPDF_apply (C σ z : ℝ) :
    shiftGaussianPDF C σ z = gaussianPDFReal (2 * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by rfl

/-- Subsampled one-dimensional Gaussian mixture density
$\mu(z) = (1 - q)\mu_0(z) + q\mu_1(z)$. -/
def subsampledGaussianPDF (C σ q z : ℝ) : ℝ :=
  (1 - q) * refGaussianPDF C σ z + q * shiftGaussianPDF C σ z

/-- Unfolding lemma for `subsampledGaussianPDF`. -/
lemma subsampledGaussianPDF_def (C σ q z : ℝ) :
    subsampledGaussianPDF C σ q z =
      (1 - q) * refGaussianPDF C σ z + q * shiftGaussianPDF C σ z := by rfl

private lemma toNNReal_sq_mul_sq_ne_zero {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    Real.toNNReal (C ^ 2 * σ ^ 2) ≠ 0 := by
  have hpos : 0 < C ^ 2 * σ ^ 2 := mul_pos (sq_pos_of_ne_zero hC) (sq_pos_of_ne_zero hσ)
  exact (Real.toNNReal_pos.mpr hpos).ne'

/-- Nonnegativity of `refGaussianPDF`. -/
lemma refGaussianPDF_nonneg (C σ z : ℝ) : 0 ≤ refGaussianPDF C σ z :=
  gaussianPDFReal_nonneg _ _ _

/-- Nonnegativity of `shiftGaussianPDF`. -/
lemma shiftGaussianPDF_nonneg (C σ z : ℝ) : 0 ≤ shiftGaussianPDF C σ z :=
  gaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `refGaussianPDF` when $C \ne 0$ and $\sigma \ne 0$. -/
lemma refGaussianPDF_pos {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (z : ℝ) :
    0 < refGaussianPDF C σ z :=
  gaussianPDFReal_pos 0 _ z (toNNReal_sq_mul_sq_ne_zero hC hσ)

/-- Strict positivity of `shiftGaussianPDF` when $C \ne 0$ and $\sigma \ne 0$. -/
lemma shiftGaussianPDF_pos {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (z : ℝ) :
    0 < shiftGaussianPDF C σ z :=
  gaussianPDFReal_pos (2 * C) _ z (toNNReal_sq_mul_sq_ne_zero hC hσ)

/-- Nonnegativity of `subsampledGaussianPDF` for $q \in [0, 1]$. -/
lemma subsampledGaussianPDF_nonneg {C σ q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (z : ℝ) :
    0 ≤ subsampledGaussianPDF C σ q z := by
  rw [subsampledGaussianPDF_def]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) (refGaussianPDF_nonneg C σ z))
    (mul_nonneg hq₀ (shiftGaussianPDF_nonneg C σ z))

/-- Strict positivity of `subsampledGaussianPDF` for $C \ne 0$, $\sigma \ne 0$, and
$q \in [0, 1]$. -/
lemma subsampledGaussianPDF_pos {C σ q : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (z : ℝ) : 0 < subsampledGaussianPDF C σ q z := by
  rw [subsampledGaussianPDF_def]
  rcases hq₁.lt_or_eq with hlt | rfl
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hlt) (refGaussianPDF_pos hC hσ z))
      (mul_nonneg hq₀ (shiftGaussianPDF_nonneg C σ z))
  · simpa using shiftGaussianPDF_pos hC hσ z

/-- Measurability of `refGaussianPDF C σ`. -/
lemma measurable_refGaussianPDF (C σ : ℝ) : Measurable (refGaussianPDF C σ) :=
  measurable_gaussianPDFReal 0 _

/-- Measurability of `shiftGaussianPDF C σ`. -/
lemma measurable_shiftGaussianPDF (C σ : ℝ) : Measurable (shiftGaussianPDF C σ) :=
  measurable_gaussianPDFReal (2 * C) _

/-- Measurability of `subsampledGaussianPDF C σ q`. -/
lemma measurable_subsampledGaussianPDF (C σ q : ℝ) :
    Measurable (subsampledGaussianPDF C σ q) := by
  change Measurable (fun z ↦ (1 - q) * refGaussianPDF C σ z + q * shiftGaussianPDF C σ z)
  exact ((measurable_refGaussianPDF C σ).const_mul (1 - q)).add
    ((measurable_shiftGaussianPDF C σ).const_mul q)

/-- Integrability of `refGaussianPDF C σ` with respect to Lebesgue measure. -/
lemma integrable_refGaussianPDF (C σ : ℝ) : Integrable (refGaussianPDF C σ) :=
  integrable_gaussianPDFReal 0 _

/-- Integrability of `shiftGaussianPDF C σ` with respect to Lebesgue measure. -/
lemma integrable_shiftGaussianPDF (C σ : ℝ) : Integrable (shiftGaussianPDF C σ) :=
  integrable_gaussianPDFReal (2 * C) _

/-- Integrability of `subsampledGaussianPDF C σ q` with respect to Lebesgue measure. -/
lemma integrable_subsampledGaussianPDF (C σ q : ℝ) :
    Integrable (subsampledGaussianPDF C σ q) := by
  change Integrable (fun z ↦ (1 - q) * refGaussianPDF C σ z + q * shiftGaussianPDF C σ z)
  exact ((integrable_refGaussianPDF C σ).const_mul (1 - q)).add
    ((integrable_shiftGaussianPDF C σ).const_mul q)

/-- Unit integral of `refGaussianPDF` for $C \ne 0$ and $\sigma \ne 0$. -/
theorem integral_refGaussianPDF {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    ∫ z, refGaussianPDF C σ z = 1 :=
  integral_gaussianPDFReal_eq_one 0 (toNNReal_sq_mul_sq_ne_zero hC hσ)

/-- Unit integral of `shiftGaussianPDF` for $C \ne 0$ and $\sigma \ne 0$. -/
theorem integral_shiftGaussianPDF {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    ∫ z, shiftGaussianPDF C σ z = 1 :=
  integral_gaussianPDFReal_eq_one (2 * C) (toNNReal_sq_mul_sq_ne_zero hC hσ)

/-- Unit integral of `subsampledGaussianPDF` for $C \ne 0$ and $\sigma \ne 0$. -/
theorem integral_subsampledGaussianPDF {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (q : ℝ) :
    ∫ z, subsampledGaussianPDF C σ q z = 1 := by
  have hfun : subsampledGaussianPDF C σ q =
      fun z ↦ (1 - q) * refGaussianPDF C σ z + q * shiftGaussianPDF C σ z := rfl
  rw [hfun, integral_add ((integrable_refGaussianPDF C σ).const_mul (1 - q))
      ((integrable_shiftGaussianPDF C σ).const_mul q),
    integral_const_mul, integral_const_mul,
    integral_refGaussianPDF hC hσ, integral_shiftGaussianPDF hC hσ]
  ring

/-- Difference identity $\mu_0(z) - \mu(z) = q(\mu_0(z) - \mu_1(z))$. -/
lemma refGaussianPDF_sub_subsampledGaussianPDF (C σ q z : ℝ) :
    refGaussianPDF C σ z - subsampledGaussianPDF C σ q z =
      q * (refGaussianPDF C σ z - shiftGaussianPDF C σ z) := by
  rw [subsampledGaussianPDF_def]; ring

/-- Lower domination $(1 - q)\mu_0(z) \le \mu(z)$ for $q \ge 0$. -/
lemma one_sub_mul_refGaussianPDF_le_subsampledGaussianPDF {C σ q : ℝ} (hq₀ : 0 ≤ q) (z : ℝ) :
    (1 - q) * refGaussianPDF C σ z ≤ subsampledGaussianPDF C σ q z := by
  rw [subsampledGaussianPDF_def]
  linarith [mul_nonneg hq₀ (shiftGaussianPDF_nonneg C σ z)]

/-- Reference one-dimensional Gaussian probability measure $\mathcal{N}(0, C^2 \sigma^2)$. -/
def refGaussianMeasure (C σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (C ^ 2 * σ ^ 2))

/-- Unfolding lemma for `refGaussianMeasure`. -/
lemma refGaussianMeasure_def (C σ : ℝ) :
    refGaussianMeasure C σ = gaussianReal 0 (Real.toNNReal (C ^ 2 * σ ^ 2)) := by rfl

/-- Shifted one-dimensional Gaussian probability measure $\mathcal{N}(2C, C^2 \sigma^2)$. -/
def shiftGaussianMeasure (C σ : ℝ) : Measure ℝ :=
  gaussianReal (2 * C) (Real.toNNReal (C ^ 2 * σ ^ 2))

/-- Unfolding lemma for `shiftGaussianMeasure`. -/
lemma shiftGaussianMeasure_def (C σ : ℝ) :
    shiftGaussianMeasure C σ = gaussianReal (2 * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) := by rfl

/-- Subsampled one-dimensional Gaussian mixture measure
$\mu = (1 - q)\mathcal{N}(0, C^2 \sigma^2) + q\mathcal{N}(2C, C^2 \sigma^2)$. -/
def subsampledGaussianMeasure (C σ q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • refGaussianMeasure C σ + ENNReal.ofReal q • shiftGaussianMeasure C σ

/-- Unfolding lemma for `subsampledGaussianMeasure`. -/
lemma subsampledGaussianMeasure_def (C σ q : ℝ) :
    subsampledGaussianMeasure C σ q =
      ENNReal.ofReal (1 - q) • refGaussianMeasure C σ +
        ENNReal.ofReal q • shiftGaussianMeasure C σ := by rfl

/-- `refGaussianMeasure C σ` is a probability measure. -/
theorem isProbabilityMeasure_refGaussianMeasure (C σ : ℝ) :
    IsProbabilityMeasure (refGaussianMeasure C σ) := by
  rw [refGaussianMeasure_def]; infer_instance

/-- `shiftGaussianMeasure C σ` is a probability measure. -/
theorem isProbabilityMeasure_shiftGaussianMeasure (C σ : ℝ) :
    IsProbabilityMeasure (shiftGaussianMeasure C σ) := by
  rw [shiftGaussianMeasure_def]; infer_instance

/-- `subsampledGaussianMeasure C σ q` is a probability measure for $q \in [0, 1]$. -/
theorem isProbabilityMeasure_subsampledGaussianMeasure {C σ q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    IsProbabilityMeasure (subsampledGaussianMeasure C σ q) := by
  have h0 := isProbabilityMeasure_refGaussianMeasure C σ
  have h1 := isProbabilityMeasure_shiftGaussianMeasure C σ
  refine ⟨?_⟩
  rw [subsampledGaussianMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hq₁) hq₀]
  norm_num

/-- Density representation of `refGaussianMeasure` with respect to Lebesgue measure. -/
theorem refGaussianMeasure_eq_withDensity {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    refGaussianMeasure C σ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z)) := by
  rw [refGaussianMeasure_def, gaussianReal_of_var_ne_zero 0 (toNNReal_sq_mul_sq_ne_zero hC hσ),
    gaussianPDF_def]
  rfl

/-- Density representation of `shiftGaussianMeasure` with respect to Lebesgue measure. -/
theorem shiftGaussianMeasure_eq_withDensity {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    shiftGaussianMeasure C σ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (shiftGaussianPDF C σ z)) := by
  rw [shiftGaussianMeasure_def,
    gaussianReal_of_var_ne_zero (2 * C) (toNNReal_sq_mul_sq_ne_zero hC hσ), gaussianPDF_def]
  rfl

/-- Density representation of `subsampledGaussianMeasure` with respect to Lebesgue measure. -/
theorem subsampledGaussianMeasure_eq_withDensity {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    subsampledGaussianMeasure C σ q =
      volume.withDensity (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z)) := by
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z)) :=
    (measurable_refGaussianPDF C σ).ennreal_ofReal
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (shiftGaussianPDF C σ z)) :=
    (measurable_shiftGaussianPDF C σ).ennreal_ofReal
  rw [subsampledGaussianMeasure_def, refGaussianMeasure_eq_withDensity hC hσ,
    shiftGaussianMeasure_eq_withDensity hC hσ, ← withDensity_smul _ hm0,
    ← withDensity_smul _ hm1, ← withDensity_add_left (hm0.const_smul _)]
  congr 1; funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, subsampledGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hq₁), ← ENNReal.ofReal_mul hq₀,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hq₁) (refGaussianPDF_nonneg C σ z))
      (mul_nonneg hq₀ (shiftGaussianPDF_nonneg C σ z))]

end SubsampledGaussianModel

/-! ### Binomial Moment Expansion, Exact $\chi^2$-Divergence, and Variance Rescaling -/

section BinomialExpansionAndChiSq

/-- Pointwise change-of-measure identity $a (a / b)^\alpha = b (a / b)^{\alpha + 1}$ for
$b \ne 0$. -/
theorem change_of_measure_pow_succ {a b : ℝ} (hb : b ≠ 0) (α : ℕ) :
    a * (a / b) ^ α = b * (a / b) ^ (α + 1) := by
  rw [pow_succ]; field_simp [hb]

/-- Pointwise binomial moment expansion of $a (a / b)^\alpha$ around $b$:
$a (a / b)^\alpha = \sum_{i=0}^{\alpha + 1} \binom{\alpha + 1}{i}\, b ((a - b) / b)^i$. -/
theorem change_of_measure_binomial_sum {a b : ℝ} (hb : b ≠ 0) (α : ℕ) :
    a * (a / b) ^ α =
      ∑ i ∈ Finset.range (α + 2),
        (Nat.choose (α + 1) i : ℝ) * (b * ((a - b) / b) ^ i) := by
  have hsplit : a / b = (a - b) / b + 1 := by field_simp [hb]; ring
  rw [change_of_measure_pow_succ hb α, hsplit, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_pow, mul_one]; ring

/-- Exact identity for the Gaussian density ratio power product:
$\mu_0(z) (\mu_1(z) / \mu_0(z))^j =
\exp\!\bigl(\frac{2 j (j - 1)}{\sigma^2}\bigr)\, \mathcal{N}(2 j C, C^2 \sigma^2)(z)$. -/
theorem refGaussianPDF_mul_ratio_pow_eq {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (j : ℕ) (z : ℝ) :
    refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j =
      Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) *
        gaussianPDFReal (2 * (j : ℝ) * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by
  set v : ℝ≥0 := Real.toNNReal (C ^ 2 * σ ^ 2)
  have hv_pos : 0 < C ^ 2 * σ ^ 2 := mul_pos (sq_pos_of_ne_zero hC) (sq_pos_of_ne_zero hσ)
  have hv_coe : (v : ℝ) = C ^ 2 * σ ^ 2 := Real.coe_toNNReal _ hv_pos.le
  have hnorm_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    have : 0 < 2 * Real.pi * (v : ℝ) := by rw [hv_coe]; positivity
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)
  simp only [refGaussianPDF_def, shiftGaussianPDF_def, gaussianPDFReal_def]
  rw [mul_div_mul_left _ _ hnorm_pos.ne', ← Real.exp_sub, ← Real.exp_nat_mul]
  have hmul : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * (v : ℝ))) *
      Real.exp ((j : ℝ) * (-(z - 2 * C) ^ 2 / (2 * (v : ℝ)) -
        -(z - 0) ^ 2 / (2 * (v : ℝ)))) =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(z - 0) ^ 2 / (2 * (v : ℝ)) +
          (j : ℝ) * (-(z - 2 * C) ^ 2 / (2 * (v : ℝ)) - -(z - 0) ^ 2 / (2 * (v : ℝ)))) := by
    rw [mul_assoc, ← Real.exp_add]
  have hrhs : Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) *
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(z - 2 * (j : ℝ) * C) ^ 2 / (2 * (v : ℝ)))) =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2 +
          -(z - 2 * (j : ℝ) * C) ^ 2 / (2 * (v : ℝ))) := by
    rw [mul_left_comm, ← Real.exp_add]
  rw [hmul, hrhs]
  congr 2
  rw [hv_coe]
  field_simp [hC, hσ]
  ring

/-- Integrability of $\mu_0(z) (\mu_1(z) / \mu_0(z))^j$ for every $j \in \mathbb{N}$. -/
theorem integrable_refGaussianPDF_mul_ratio_pow {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (j : ℕ) :
    Integrable
      (fun z ↦ refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) := by
  have hfun : (fun z ↦ refGaussianPDF C σ z *
      (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) =
      fun z ↦ Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) *
        gaussianPDFReal (2 * (j : ℝ) * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by
    funext z; exact refGaussianPDF_mul_ratio_pow_eq hC hσ j z
  rw [hfun]
  exact (integrable_gaussianPDFReal (2 * (j : ℝ) * C) _).const_mul _

/-- Exact Gaussian ratio power integral: for $C \ne 0$, $\sigma \ne 0$, and $j \in \mathbb{N}$,
$\int \mu_0(z) (\mu_1(z) / \mu_0(z))^j\, dz = \exp(2 j (j - 1) / \sigma^2)$. -/
theorem integral_refGaussianPDF_mul_ratio_pow {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (j : ℕ) :
    ∫ z, refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j =
      Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) := by
  have hfun : (fun z ↦ refGaussianPDF C σ z *
      (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) =
      fun z ↦ Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) *
        gaussianPDFReal (2 * (j : ℝ) * C) (Real.toNNReal (C ^ 2 * σ ^ 2)) z := by
    funext z; exact refGaussianPDF_mul_ratio_pow_eq hC hσ j z
  rw [hfun, integral_const_mul,
    integral_gaussianPDFReal_eq_one (2 * (j : ℝ) * C) (toNNReal_sq_mul_sq_ne_zero hC hσ), mul_one]

/-- Zeroth-order moment term in the binomial expansion equals $1$. -/
theorem integral_subsampledGaussianPDF_term_zero {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (q : ℝ) :
    ∫ z, subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ 0 = 1 := by
  simpa using integral_subsampledGaussianPDF hC hσ q

/-- First-order moment term in the binomial expansion equals $0$. -/
theorem integral_subsampledGaussianPDF_term_one {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ z, subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ 1 = 0 := by
  have hfun : (fun z ↦ subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ 1) =
      fun z ↦ refGaussianPDF C σ z - subsampledGaussianPDF C σ q z := by
    funext z
    have hpos := (subsampledGaussianPDF_pos hC hσ hq₀ hq₁ z).ne'
    rw [pow_one, mul_div_cancel₀ _ hpos]
  rw [hfun, integral_sub (integrable_refGaussianPDF C σ) (integrable_subsampledGaussianPDF C σ q),
    integral_refGaussianPDF hC hσ, integral_subsampledGaussianPDF hC hσ q, sub_self]

private lemma refGaussianPDF_chiSq_eq {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (z : ℝ) :
    refGaussianPDF C σ z *
        ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2 =
      refGaussianPDF C σ z - 2 * shiftGaussianPDF C σ z +
        refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ 2 := by
  have hpos := (refGaussianPDF_pos hC hσ z).ne'
  field_simp [hpos]
  ring

/-- Integrability of the $\chi^2$-divergence integrand
$\mu_0(z) ((\mu_0(z) - \mu_1(z)) / \mu_0(z))^2$. -/
theorem integrable_refGaussianPDF_chiSq_shiftGaussianPDF {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    Integrable (fun z ↦ refGaussianPDF C σ z *
      ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2) := by
  have hfun : (fun z ↦ refGaussianPDF C σ z *
        ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2) =
      fun z ↦ refGaussianPDF C σ z - 2 * shiftGaussianPDF C σ z +
        refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ 2 := by
    funext z; exact refGaussianPDF_chiSq_eq hC hσ z
  rw [hfun]
  exact ((integrable_refGaussianPDF C σ).sub
    ((integrable_shiftGaussianPDF C σ).const_mul 2)).add
    (integrable_refGaussianPDF_mul_ratio_pow hC hσ 2)

/-- Exact $\chi^2$-divergence between $\mathcal{N}(2C, C^2 \sigma^2)$ and
$\mathcal{N}(0, C^2 \sigma^2)$:
$\mathbb{E}_{z \sim \mu_0}[((\mu_0(z) - \mu_1(z)) / \mu_0(z))^2] = \exp(4 / \sigma^2) - 1$. -/
theorem integral_refGaussianPDF_chiSq_shiftGaussianPDF {C σ : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) :
    ∫ z, refGaussianPDF C σ z *
        ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2 =
      Real.exp (4 / σ ^ 2) - 1 := by
  have hfun : (fun z ↦ refGaussianPDF C σ z *
        ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2) =
      fun z ↦ (refGaussianPDF C σ z - 2 * shiftGaussianPDF C σ z) +
        refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ 2 := by
    funext z; exact refGaussianPDF_chiSq_eq hC hσ z
  have hsub : Integrable (fun z ↦ refGaussianPDF C σ z - 2 * shiftGaussianPDF C σ z) :=
    (integrable_refGaussianPDF C σ).sub ((integrable_shiftGaussianPDF C σ).const_mul 2)
  rw [hfun, integral_add hsub (integrable_refGaussianPDF_mul_ratio_pow hC hσ 2),
    integral_sub (integrable_refGaussianPDF C σ) ((integrable_shiftGaussianPDF C σ).const_mul 2),
    integral_const_mul, integral_refGaussianPDF hC hσ, integral_shiftGaussianPDF hC hσ,
    integral_refGaussianPDF_mul_ratio_pow hC hσ 2]
  norm_num; ring

private lemma subsampledGaussianPDF_term_two_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (z : ℝ) :
    subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ 2 ≤
      (q ^ 2 / (1 - q)) *
        (refGaussianPDF C σ z *
          ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2) := by
  have hμ0 : 0 < refGaussianPDF C σ z := refGaussianPDF_pos hC hσ z
  have hμ : 0 < subsampledGaussianPDF C σ q z := subsampledGaussianPDF_pos hC hσ hq₀ hq₁.le z
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hdom : (1 - q) * refGaussianPDF C σ z ≤ subsampledGaussianPDF C σ q z :=
    one_sub_mul_refGaussianPDF_le_subsampledGaussianPDF hq₀ z
  have hlhs : subsampledGaussianPDF C σ q z *
      ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
        subsampledGaussianPDF C σ q z) ^ 2 =
      q ^ 2 * (refGaussianPDF C σ z - shiftGaussianPDF C σ z) ^ 2 /
        subsampledGaussianPDF C σ q z := by
    rw [refGaussianPDF_sub_subsampledGaussianPDF]; field_simp [hμ.ne']
  have hrhs : (q ^ 2 / (1 - q)) *
      (refGaussianPDF C σ z *
        ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2) =
      q ^ 2 * (refGaussianPDF C σ z - shiftGaussianPDF C σ z) ^ 2 /
        ((1 - q) * refGaussianPDF C σ z) := by
    field_simp [h1q.ne', hμ0.ne']
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos h1q hμ0) hdom

private lemma integrable_subsampledGaussianPDF_term_two {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Integrable (fun z ↦ subsampledGaussianPDF C σ q z *
      ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
        subsampledGaussianPDF C σ q z) ^ 2) := by
  refine ((integrable_refGaussianPDF_chiSq_shiftGaussianPDF hC hσ).const_mul
    (q ^ 2 / (1 - q))).mono' ?_ ?_
  · exact ((measurable_subsampledGaussianPDF C σ q).mul
      ((((measurable_refGaussianPDF C σ).sub
        (measurable_subsampledGaussianPDF C σ q)).div
        (measurable_subsampledGaussianPDF C σ q)).pow_const 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (subsampledGaussianPDF_nonneg hq₀ hq₁.le z) (sq_nonneg _))]
    exact subsampledGaussianPDF_term_two_le hC hσ hq₀ hq₁ z

/-- Second-order moment comparison bound for the subsampled Gaussian mixture:
$\mathbb{E}_{z \sim \mu}[((\mu_0(z) - \mu(z)) / \mu(z))^2] \le
\frac{q^2}{1 - q} \mathbb{E}_{z \sim \mu_0}[((\mu_0(z) - \mu_1(z)) / \mu_0(z))^2]$. -/
theorem integral_subsampledGaussianPDF_term_two_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    ∫ z, subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ 2 ≤
      (q ^ 2 / (1 - q)) *
        ∫ z, refGaussianPDF C σ z *
          ((refGaussianPDF C σ z - shiftGaussianPDF C σ z) / refGaussianPDF C σ z) ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_subsampledGaussianPDF_term_two hC hσ hq₀ hq₁)
    ((integrable_refGaussianPDF_chiSq_shiftGaussianPDF hC hσ).const_mul (q ^ 2 / (1 - q)))
    (subsampledGaussianPDF_term_two_le hC hσ hq₀ hq₁)

/-- Elementary exponential lower bound $4 / \sigma^2 \le \exp(4 / \sigma^2) - 1$. -/
lemma four_div_sq_le_exp_four_div_sq_sub_one (σ : ℝ) :
    4 / σ ^ 2 ≤ Real.exp (4 / σ ^ 2) - 1 := by
  linarith [Real.add_one_le_exp (4 / σ ^ 2)]

/-- Weighted second-order moment bound:
$\binom{\alpha + 1}{2}\, \mathbb{E}_{z \sim \mu}[((\mu_0(z) - \mu(z)) / \mu(z))^2] \le
\binom{\alpha + 1}{2}\, \frac{q^2}{1 - q}\, (\exp(4 / \sigma^2) - 1)$. -/
theorem choose_two_mul_integral_subsampledGaussianPDF_term_two_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (α : ℕ) :
    (Nat.choose (α + 1) 2 : ℝ) *
        ∫ z, subsampledGaussianPDF C σ q z *
          ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
            subsampledGaussianPDF C σ q z) ^ 2 ≤
      (Nat.choose (α + 1) 2 : ℝ) * (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) := by
  have h := integral_subsampledGaussianPDF_term_two_le hC hσ hq₀ hq₁
  rw [integral_refGaussianPDF_chiSq_shiftGaussianPDF hC hσ] at h
  calc
    (Nat.choose (α + 1) 2 : ℝ) *
        ∫ z, subsampledGaussianPDF C σ q z *
          ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
            subsampledGaussianPDF C σ q z) ^ 2
      ≤ (Nat.choose (α + 1) 2 : ℝ) * ((q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (Nat.choose (α + 1) 2 : ℝ) * (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) := by ring

/-- Leading-order subsampled Gaussian RDP cost
$\gamma_k(\alpha) = \frac{2 q^2 (\alpha + 1)}{(1 - q) \sigma^2}$. -/
def subsampledRdpCost (α q σSq : ℝ) : ℝ :=
  2 * q ^ 2 * (α + 1) / ((1 - q) * σSq)

/-- Unfolding lemma for `subsampledRdpCost`. -/
lemma subsampledRdpCost_def (α q σSq : ℝ) :
    subsampledRdpCost α q σSq = 2 * q ^ 2 * (α + 1) / ((1 - q) * σSq) := by rfl

/-- Evaluation lemma for `subsampledRdpCost`. -/
@[simp, grind =] lemma subsampledRdpCost_apply (α q σSq : ℝ) :
    subsampledRdpCost α q σSq = 2 * q ^ 2 * (α + 1) / ((1 - q) * σSq) := by rfl

/-- Exact effective-variance rescaling identity for `subsampledRdpCost`:
$\gamma_k(\alpha) = \gamma_0\!\bigl(\alpha, \frac{(1 - q) \alpha}{4 q^2 (\alpha + 1)}
\sigma^2\bigr)$ for $\alpha \ne 0$ and $q \ne 0$. -/
theorem subsampledRdpCost_eq_baseRdpCost {α q σSq : ℝ} (hα : α ≠ 0) (hq : q ≠ 0) :
    subsampledRdpCost α q σSq =
      baseRdpCost α ((((1 - q) * α) / (4 * q ^ 2 * (α + 1))) * σSq) := by
  rw [subsampledRdpCost_def, baseRdpCost_def]
  rcases eq_or_ne (α + 1) 0 with hα1 | hα1
  · simp [hα1]
  rcases eq_or_ne (1 - q) 0 with hq1 | hq1
  · simp [hq1]
  rcases eq_or_ne σSq 0 with rfl | hσSq
  · simp
  field_simp [hα, hα1, hq, hq1, hσSq]
  ring

/-- Exact order-$\alpha$ scaling identity without the $\alpha / (\alpha + 1) \approx 1$
approximation: $\frac{2 q^2 \alpha}{(1 - q) \sigma^2} =
\gamma_0\!\bigl(\alpha, \frac{1 - q}{4 q^2} \sigma^2\bigr)$ for $q \ne 0$. -/
theorem subsampledRdpCost_order_eq_baseRdpCost {α q σSq : ℝ} (hq : q ≠ 0) :
    2 * q ^ 2 * α / ((1 - q) * σSq) = baseRdpCost α (((1 - q) / (4 * q ^ 2)) * σSq) := by
  rw [baseRdpCost_def]
  rcases eq_or_ne (1 - q) 0 with hq1 | hq1
  · simp [hq1]
  rcases eq_or_ne σSq 0 with rfl | hσSq
  · simp
  field_simp [hq, hq1, hσSq]
  ring

end BinomialExpansionAndChiSq

/-! ### Measure-Theoretic Hellinger Integrals, Symmetric RDP Bounds, and $T$-Round LDP -/

section MeasureTheoreticSubsampledRDP

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ z, (∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    have ht : ∀ i ∈ t, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_real t ht),
      ih ht, Finset.sum_insert ha]

/-- Non-asymptotic symmetric upper bound on the integer-order-$m$ ($m \ge 2$) Rényi divergence
between `subsampledGaussianMeasure C σ q` and `refGaussianMeasure C σ` (in both directions). -/
def subsampledRdpUpperBound (m : ℕ) (q σ : ℝ) : ℝ :=
  ((Nat.choose m 2 : ℝ) * (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) +
    ∑ i ∈ Finset.Icc 3 m,
      (Nat.choose m i : ℝ) * (q ^ i / (1 - q) ^ (i - 1)) *
        (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2))) / ((m : ℝ) - 1)

/-- Unfolding lemma for `subsampledRdpUpperBound`. -/
lemma subsampledRdpUpperBound_def (m : ℕ) (q σ : ℝ) :
    subsampledRdpUpperBound m q σ =
      ((Nat.choose m 2 : ℝ) * (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) +
        ∑ i ∈ Finset.Icc 3 m,
          (Nat.choose m i : ℝ) * (q ^ i / (1 - q) ^ (i - 1)) *
            (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2))) / ((m : ℝ) - 1) := by rfl

/-- Nonnegativity of `subsampledRdpUpperBound` for $q \in [0, 1)$ and $m \ge 2$. -/
theorem subsampledRdpUpperBound_nonneg {m : ℕ} {q σ : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hm : 2 ≤ m) :
    0 ≤ subsampledRdpUpperBound m q σ := by
  rw [subsampledRdpUpperBound_def]
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hm1 : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hexp : 0 ≤ Real.exp (4 / σ ^ 2) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg (by norm_num) (sq_nonneg σ)))
  refine div_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)) hm1.le
  have : 0 ≤ 1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2) := by positivity
  positivity

/-- At order $m = 2$, the higher-order sum vanishes and `subsampledRdpUpperBound 2 q σ` reduces
to $\frac{q^2}{1 - q}(\exp(4 / \sigma^2) - 1)$. -/
theorem subsampledRdpUpperBound_two (q σ : ℝ) :
    subsampledRdpUpperBound 2 q σ = (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) := by
  rw [subsampledRdpUpperBound_def]
  have hempty : Finset.Icc 3 2 = ∅ := by decide
  rw [hempty, Finset.sum_empty]
  norm_num

private lemma subsampledGaussianMeasure_eq_withDensity_ref {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    subsampledGaussianMeasure C σ q =
      (refGaussianMeasure C σ).withDensity
        (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z)) := by
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z)) :=
    (measurable_refGaussianPDF C σ).ennreal_ofReal
  have hmRatio :
      Measurable (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z)) :=
    ((measurable_subsampledGaussianPDF C σ q).div (measurable_refGaussianPDF C σ)).ennreal_ofReal
  rw [subsampledGaussianMeasure_eq_withDensity hC hσ hq₀ hq₁,
    refGaussianMeasure_eq_withDensity hC hσ, ← withDensity_mul volume hm0 hmRatio]
  congr 1; funext z
  simp only [Pi.mul_apply]
  have hμ0 := refGaussianPDF_pos hC hσ z
  rw [← ENNReal.ofReal_mul hμ0.le, mul_div_cancel₀ _ hμ0.ne']

private lemma refGaussianMeasure_eq_withDensity_subsampled {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    refGaussianMeasure C σ =
      (subsampledGaussianMeasure C σ q).withDensity
        (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z)) := by
  have hmμ : Measurable (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z)) :=
    (measurable_subsampledGaussianPDF C σ q).ennreal_ofReal
  have hmRatio :
      Measurable (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z)) :=
    ((measurable_refGaussianPDF C σ).div (measurable_subsampledGaussianPDF C σ q)).ennreal_ofReal
  rw [refGaussianMeasure_eq_withDensity hC hσ,
    subsampledGaussianMeasure_eq_withDensity hC hσ hq₀ hq₁,
    ← withDensity_mul volume hmμ hmRatio]
  congr 1; funext z
  simp only [Pi.mul_apply]
  have hμ := subsampledGaussianPDF_pos hC hσ hq₀ hq₁ z
  rw [← ENNReal.ofReal_mul hμ.le, mul_div_cancel₀ _ hμ.ne']

/-- Exact measure-theoretic Hellinger integral $H_m(\mu, \mu_0)$ for integer order $m \ge 2$:
$H_m(\mu, \mu_0) = 1 + \sum_{j=2}^m \binom{m}{j} (1 - q)^{m - j} q^j
\bigl(\exp(2 j (j - 1) / \sigma^2) - 1\bigr)$. -/
theorem hellingerIntegral_subsampledGaussianMeasure_ref {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    InformationTheory.hellingerIntegral (m : ℝ)
        (subsampledGaussianMeasure C σ q) (refGaussianMeasure C σ) =
      ENNReal.ofReal (1 + ∑ j ∈ Finset.Icc 2 m,
        (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j *
          (Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hprob0 := isProbabilityMeasure_refGaussianMeasure C σ
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z)) :=
    (measurable_refGaussianPDF C σ).ennreal_ofReal
  have hmRatio :
      Measurable (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z)) :=
    ((measurable_subsampledGaussianPDF C σ q).div (measurable_refGaussianPDF C σ)).ennreal_ofReal
  rw [subsampledGaussianMeasure_eq_withDensity_ref hC hσ hq₀ hq₁,
    InformationTheory.hellingerIntegral_withDensity hmRatio.aemeasurable hm_pos,
    refGaussianMeasure_eq_withDensity hC hσ,
    lintegral_withDensity_eq_lintegral_mul volume hm0 (hmRatio.pow_const (m : ℝ))]
  have hpt : (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z) *
        ENNReal.ofReal (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ (m : ℝ)) =
      fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z *
        (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m) := by
    funext z
    have hμ0 := refGaussianPDF_pos hC hσ z
    have hμ := subsampledGaussianPDF_pos hC hσ hq₀ hq₁ z
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hμ.le hμ0.le) hm_pos.le,
      Real.rpow_natCast, ← ENNReal.ofReal_mul hμ0.le]
  simp only [Pi.mul_apply]
  rw [hpt]
  have hexpand : ∀ z : ℝ,
      refGaussianPDF C σ z * (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j) *
            (refGaussianPDF C σ z *
              (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) := by
    intro z
    have hμ0 := (refGaussianPDF_pos hC hσ z).ne'
    have hratio : subsampledGaussianPDF C σ q z / refGaussianPDF C σ z =
        q * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) + (1 - q) := by
      rw [subsampledGaussianPDF_def]; field_simp [hμ0]; ring
    rw [hratio, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]; ring
  have hint_term : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun z ↦ ((Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j) *
        (refGaussianPDF C σ z *
          (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j)) :=
    fun j _ ↦ (integrable_refGaussianPDF_mul_ratio_pow hC hσ j).const_mul _
  have hint : Integrable (fun z ↦ refGaussianPDF C σ z *
      (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m) := by
    have hfun : (fun z ↦ refGaussianPDF C σ z *
          (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m) =
        fun z ↦ ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j) *
            (refGaussianPDF C σ z *
              (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) := by
      funext z; exact hexpand z
    rw [hfun]
    exact integrable_finset_sum_real _ hint_term
  have hnn : 0 ≤ᵐ[volume] (fun z ↦ refGaussianPDF C σ z *
      (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m) :=
    Filter.Eventually.of_forall fun z ↦
      mul_nonneg (refGaussianPDF_nonneg C σ z)
        (pow_nonneg (div_nonneg (subsampledGaussianPDF_nonneg hq₀ hq₁ z)
          (refGaussianPDF_nonneg C σ z)) m)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hint_eq : ∫ z, refGaussianPDF C σ z *
        (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j *
          Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) := by
    have hfun : (fun z ↦ refGaussianPDF C σ z *
          (subsampledGaussianPDF C σ q z / refGaussianPDF C σ z) ^ m) =
        fun z ↦ ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j) *
            (refGaussianPDF C σ z *
              (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ j) := by
      funext z; exact hexpand z
    rw [hfun, integral_finset_sum_real _ hint_term]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_refGaussianPDF_mul_ratio_pow hC hσ j]
  rw [hint_eq]
  have hbinom : ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j = 1 := by
    have h1 := add_pow q (1 - q) m
    rw [add_sub_cancel, one_pow] at h1
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h1.symm
  have hsplit_sum :
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j *
          Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) =
      (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j) +
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j *
          (Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsplit_sum, hbinom]
  congr 1
  have hsub : Finset.Icc 2 m ⊆ Finset.range (m + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  symm
  refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc] at hnot
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl <;> norm_num

/-- Non-asymptotic upper bound on the forward Hellinger integral $H_m(\mu, \mu_0)$ via
`subsampledRdpUpperBound`. -/
theorem hellingerIntegral_subsampledGaussianMeasure_ref_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {m : ℕ} (hm : 2 ≤ m) :
    InformationTheory.hellingerIntegral (m : ℝ)
        (subsampledGaussianMeasure C σ q) (refGaussianMeasure C σ) ≤
      ENNReal.ofReal (1 + ((m : ℝ) - 1) * subsampledRdpUpperBound m q σ) := by
  rw [hellingerIntegral_subsampledGaussianMeasure_ref hC hσ hq₀ hq₁.le hm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [subsampledRdpUpperBound_def, mul_div_cancel₀ _ hm1_ne]
  have hIcc : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hexp_nn : 0 ≤ Real.exp (4 / σ ^ 2) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (by norm_num) (sq_nonneg σ)))
    have hpow_le : (1 - q) ^ (m - 2) ≤ 1 := pow_le_one₀ h1q_pos.le h1q_le1
    have h1_le_inv : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ h1q_pos).mpr h1q_le1
    have hcoeff : (1 - q) ^ (m - 2) * q ^ 2 ≤ q ^ 2 / (1 - q) := by
      rw [div_eq_mul_inv, mul_comm (q ^ 2)]
      exact mul_le_mul_of_nonneg_right (hpow_le.trans h1_le_inv) (sq_nonneg q)
    have hnum : (2 : ℝ) * (2 : ℕ) * ((2 : ℕ) - 1) / σ ^ 2 = 4 / σ ^ 2 := by norm_num
    rw [hnum]
    calc
      (Nat.choose m 2 : ℝ) * (1 - q) ^ (m - 2) * q ^ 2 * (Real.exp (4 / σ ^ 2) - 1)
        = (Nat.choose m 2 : ℝ) * ((1 - q) ^ (m - 2) * q ^ 2) * (Real.exp (4 / σ ^ 2) - 1) := by
          ring
      _ ≤ (Nat.choose m 2 : ℝ) * (q ^ 2 / (1 - q)) * (Real.exp (4 / σ ^ 2) - 1) := by
          gcongr
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by
      have : 1 ≤ j := by omega
      exact_mod_cast this
    have hexp_nn : 0 ≤ Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1 := by
      refine sub_nonneg.mpr (Real.one_le_exp ?_)
      have : 0 ≤ (j : ℝ) - 1 := sub_nonneg.mpr hj_ge1
      positivity
    have hpow_le : (1 - q) ^ (m - j) ≤ 1 := pow_le_one₀ h1q_pos.le h1q_le1
    have hdenom_le1 : (1 - q) ^ (j - 1) ≤ 1 := pow_le_one₀ h1q_pos.le h1q_le1
    have hdenom_pos : 0 < (1 - q) ^ (j - 1) := pow_pos h1q_pos _
    have h1_le_inv : 1 ≤ ((1 - q) ^ (j - 1))⁻¹ := (one_le_inv₀ hdenom_pos).mpr hdenom_le1
    have hcoeff : (1 - q) ^ (m - j) * q ^ j ≤ q ^ j / (1 - q) ^ (j - 1) := by
      rw [div_eq_mul_inv, mul_comm (q ^ j)]
      exact mul_le_mul_of_nonneg_right (hpow_le.trans h1_le_inv) (pow_nonneg hq₀ j)
    have hexp_le : Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1 ≤
        1 + Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) := by linarith
    calc
      (Nat.choose m j : ℝ) * (1 - q) ^ (m - j) * q ^ j *
          (Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1)
        = (Nat.choose m j : ℝ) * ((1 - q) ^ (m - j) * q ^ j) *
            (Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2) - 1) := by ring
      _ ≤ (Nat.choose m j : ℝ) * (q ^ j / (1 - q) ^ (j - 1)) *
            (1 + Real.exp (2 * (j : ℝ) * ((j : ℝ) - 1) / σ ^ 2)) := by
          gcongr

private lemma abs_one_sub_pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    |1 - r| ^ i ≤ 1 + r ^ i := by
  rcases le_total r 1 with hr1 | hr1
  · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]
    have h1 : (1 - r) ^ i ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith)
    linarith [pow_nonneg hr i]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr1)]
    have h1 : (r - 1) ^ i ≤ r ^ i := pow_le_pow_left₀ (sub_nonneg.mpr hr1) (by linarith) i
    linarith

private lemma subsampledGaussianPDF_term_norm_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {i : ℕ} (hi : 1 ≤ i) (z : ℝ) :
    ‖subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ i‖ ≤
      (q ^ i / (1 - q) ^ (i - 1)) *
        (refGaussianPDF C σ z +
          refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i) := by
  have hμ0 : 0 < refGaussianPDF C σ z := refGaussianPDF_pos hC hσ z
  have hμ1 : 0 < shiftGaussianPDF C σ z := shiftGaussianPDF_pos hC hσ z
  have hμ : 0 < subsampledGaussianPDF C σ q z := subsampledGaussianPDF_pos hC hσ hq₀ hq₁.le z
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hdom : (1 - q) * refGaussianPDF C σ z ≤ subsampledGaussianPDF C σ q z :=
    one_sub_mul_refGaussianPDF_le_subsampledGaussianPDF hq₀ z
  have hdom_pow : ((1 - q) * refGaussianPDF C σ z) ^ (i - 1) ≤
      subsampledGaussianPDF C σ q z ^ (i - 1) :=
    pow_le_pow_left₀ (mul_pos h1q hμ0).le hdom (i - 1)
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  have hnorm_eq :
      ‖subsampledGaussianPDF C σ q z *
          ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
            subsampledGaussianPDF C σ q z) ^ i‖ =
        q ^ i * |refGaussianPDF C σ z - shiftGaussianPDF C σ z| ^ i /
          subsampledGaussianPDF C σ q z ^ (i - 1) := by
    rw [refGaussianPDF_sub_subsampledGaussianPDF, Real.norm_eq_abs, abs_mul,
      abs_of_pos hμ, abs_pow, abs_div, abs_of_pos hμ, abs_mul, abs_of_nonneg hq₀,
      div_pow, mul_pow]
    have hpow_split : subsampledGaussianPDF C σ q z ^ i =
        subsampledGaussianPDF C σ q z ^ (i - 1) * subsampledGaussianPDF C σ q z := by
      conv_lhs => rw [← hi_eq, pow_succ]
    rw [hpow_split]
    field_simp [hμ.ne', (pow_pos hμ (i - 1)).ne']
  rw [hnorm_eq]
  have hstep1 :
      q ^ i * |refGaussianPDF C σ z - shiftGaussianPDF C σ z| ^ i /
          subsampledGaussianPDF C σ q z ^ (i - 1) ≤
        q ^ i * |refGaussianPDF C σ z - shiftGaussianPDF C σ z| ^ i /
          ((1 - q) * refGaussianPDF C σ z) ^ (i - 1) :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos h1q hμ0) _) hdom_pow
  have hfact :
      q ^ i * |refGaussianPDF C σ z - shiftGaussianPDF C σ z| ^ i /
          ((1 - q) * refGaussianPDF C σ z) ^ (i - 1) =
        (q ^ i / (1 - q) ^ (i - 1)) *
          (refGaussianPDF C σ z *
            |1 - shiftGaussianPDF C σ z / refGaussianPDF C σ z| ^ i) := by
    have hsub_eq : refGaussianPDF C σ z - shiftGaussianPDF C σ z =
        refGaussianPDF C σ z * (1 - shiftGaussianPDF C σ z / refGaussianPDF C σ z) := by
      field_simp [hμ0.ne']
    rw [hsub_eq, abs_mul, abs_of_pos hμ0, mul_pow, mul_pow]
    have hpow_split : refGaussianPDF C σ z ^ i =
        refGaussianPDF C σ z ^ (i - 1) * refGaussianPDF C σ z := by
      conv_lhs => rw [← hi_eq, pow_succ]
    rw [hpow_split]
    field_simp [(pow_pos h1q (i - 1)).ne', (pow_pos hμ0 (i - 1)).ne']
  have hstep2 :
      refGaussianPDF C σ z * |1 - shiftGaussianPDF C σ z / refGaussianPDF C σ z| ^ i ≤
        refGaussianPDF C σ z +
          refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i := by
    have h1 := abs_one_sub_pow_le_one_add_pow (div_nonneg hμ1.le hμ0.le) i
    calc
      refGaussianPDF C σ z * |1 - shiftGaussianPDF C σ z / refGaussianPDF C σ z| ^ i
        ≤ refGaussianPDF C σ z * (1 + (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i) :=
          mul_le_mul_of_nonneg_left h1 hμ0.le
      _ = refGaussianPDF C σ z +
            refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i := by ring
  calc
    q ^ i * |refGaussianPDF C σ z - shiftGaussianPDF C σ z| ^ i /
        subsampledGaussianPDF C σ q z ^ (i - 1)
      ≤ (q ^ i / (1 - q) ^ (i - 1)) *
          (refGaussianPDF C σ z *
            |1 - shiftGaussianPDF C σ z / refGaussianPDF C σ z| ^ i) := hstep1.trans_eq hfact
    _ ≤ (q ^ i / (1 - q) ^ (i - 1)) *
          (refGaussianPDF C σ z +
            refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)

private lemma integrable_subsampledGaussianPDF_term {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (i : ℕ) :
    Integrable (fun z ↦ subsampledGaussianPDF C σ q z *
      ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
        subsampledGaussianPDF C σ q z) ^ i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using integrable_subsampledGaussianPDF C σ q
  · refine (((integrable_refGaussianPDF C σ).add
        (integrable_refGaussianPDF_mul_ratio_pow hC hσ i)).const_mul
      (q ^ i / (1 - q) ^ (i - 1))).mono' ?_ ?_
    · exact ((measurable_subsampledGaussianPDF C σ q).mul
        ((((measurable_refGaussianPDF C σ).sub
          (measurable_subsampledGaussianPDF C σ q)).div
          (measurable_subsampledGaussianPDF C σ q)).pow_const i)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall
        (subsampledGaussianPDF_term_norm_le hC hσ hq₀ hq₁ hi)

private lemma integral_subsampledGaussianPDF_term_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {i : ℕ} (hi : 1 ≤ i) :
    ∫ z, subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ i ≤
      (q ^ i / (1 - q) ^ (i - 1)) *
        (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2)) := by
  have hrhs_int : Integrable (fun z ↦ (q ^ i / (1 - q) ^ (i - 1)) *
      (refGaussianPDF C σ z +
        refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i)) :=
    ((integrable_refGaussianPDF C σ).add
      (integrable_refGaussianPDF_mul_ratio_pow hC hσ i)).const_mul _
  have hmono :
      ∫ z, subsampledGaussianPDF C σ q z *
          ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
            subsampledGaussianPDF C σ q z) ^ i ≤
        ∫ z, (q ^ i / (1 - q) ^ (i - 1)) *
          (refGaussianPDF C σ z +
            refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i) := by
    refine integral_mono (integrable_subsampledGaussianPDF_term hC hσ hq₀ hq₁ i) hrhs_int ?_
    intro z
    exact (le_abs_self _).trans (subsampledGaussianPDF_term_norm_le hC hσ hq₀ hq₁ hi z)
  calc
    ∫ z, subsampledGaussianPDF C σ q z *
        ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
          subsampledGaussianPDF C σ q z) ^ i
      ≤ ∫ z, (q ^ i / (1 - q) ^ (i - 1)) *
          (refGaussianPDF C σ z +
            refGaussianPDF C σ z * (shiftGaussianPDF C σ z / refGaussianPDF C σ z) ^ i) := hmono
    _ = (q ^ i / (1 - q) ^ (i - 1)) *
          (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2)) := by
        rw [integral_const_mul,
          integral_add (integrable_refGaussianPDF C σ)
            (integrable_refGaussianPDF_mul_ratio_pow hC hσ i),
          integral_refGaussianPDF hC hσ,
          integral_refGaussianPDF_mul_ratio_pow hC hσ i]

/-- Non-asymptotic upper bound on the reverse Hellinger integral $H_m(\mu_0, \mu)$ via
the binomial moment expansion and `subsampledRdpUpperBound`. -/
theorem hellingerIntegral_ref_subsampledGaussianMeasure_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {m : ℕ} (hm : 2 ≤ m) :
    InformationTheory.hellingerIntegral (m : ℝ)
        (refGaussianMeasure C σ) (subsampledGaussianMeasure C σ q) ≤
      ENNReal.ofReal (1 + ((m : ℝ) - 1) * subsampledRdpUpperBound m q σ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hprobμ := isProbabilityMeasure_subsampledGaussianMeasure (C := C) (σ := σ) hq₀ hq₁.le
  have hmμ : Measurable (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z)) :=
    (measurable_subsampledGaussianPDF C σ q).ennreal_ofReal
  have hmRatio :
      Measurable (fun z ↦ ENNReal.ofReal (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z)) :=
    ((measurable_refGaussianPDF C σ).div (measurable_subsampledGaussianPDF C σ q)).ennreal_ofReal
  rw [refGaussianMeasure_eq_withDensity_subsampled hC hσ hq₀ hq₁.le,
    InformationTheory.hellingerIntegral_withDensity hmRatio.aemeasurable hm_pos,
    subsampledGaussianMeasure_eq_withDensity hC hσ hq₀ hq₁.le,
    lintegral_withDensity_eq_lintegral_mul volume hmμ (hmRatio.pow_const (m : ℝ))]
  have hpt : (fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z) *
        ENNReal.ofReal (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ (m : ℝ)) =
      fun z ↦ ENNReal.ofReal (subsampledGaussianPDF C σ q z *
        (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m) := by
    funext z
    have hμ0 := refGaussianPDF_pos hC hσ z
    have hμ := subsampledGaussianPDF_pos hC hσ hq₀ hq₁.le z
    rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hμ0.le hμ.le) hm_pos.le,
      Real.rpow_natCast, ← ENNReal.ofReal_mul hμ.le]
  simp only [Pi.mul_apply]
  rw [hpt]
  set α : ℕ := m - 1
  have hα_succ : α + 1 = m := Nat.sub_add_cancel (by omega)
  have hα2 : α + 2 = m + 1 := by omega
  have hexpand : ∀ z : ℝ,
      subsampledGaussianPDF C σ q z *
          (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            (subsampledGaussianPDF C σ q z *
              ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
                subsampledGaussianPDF C σ q z) ^ i) := by
    intro z
    have hμ := (subsampledGaussianPDF_pos hC hσ hq₀ hq₁.le z).ne'
    have h1 := change_of_measure_pow_succ (a := refGaussianPDF C σ z) hμ α
    have h2 := change_of_measure_binomial_sum (a := refGaussianPDF C σ z) hμ α
    rw [hα_succ] at h1
    rw [hα_succ, hα2] at h2
    exact h1.symm.trans h2
  have hint_term : ∀ i ∈ Finset.range (m + 1),
      Integrable (fun z ↦ (Nat.choose m i : ℝ) *
        (subsampledGaussianPDF C σ q z *
          ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
            subsampledGaussianPDF C σ q z) ^ i)) :=
    fun i _ ↦ (integrable_subsampledGaussianPDF_term hC hσ hq₀ hq₁ i).const_mul _
  have hint : Integrable (fun z ↦ subsampledGaussianPDF C σ q z *
      (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m) := by
    have hfun : (fun z ↦ subsampledGaussianPDF C σ q z *
          (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m) =
        fun z ↦ ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            (subsampledGaussianPDF C σ q z *
              ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
                subsampledGaussianPDF C σ q z) ^ i) := by
      funext z; exact hexpand z
    rw [hfun]
    exact integrable_finset_sum_real _ hint_term
  have hnn : 0 ≤ᵐ[volume] (fun z ↦ subsampledGaussianPDF C σ q z *
      (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m) :=
    Filter.Eventually.of_forall fun z ↦
      mul_nonneg (subsampledGaussianPDF_nonneg hq₀ hq₁.le z)
        (pow_nonneg (div_nonneg (refGaussianPDF_nonneg C σ z)
          (subsampledGaussianPDF_nonneg hq₀ hq₁.le z)) m)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_eq :
      ∫ z, subsampledGaussianPDF C σ q z *
          (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            ∫ z, subsampledGaussianPDF C σ q z *
              ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
                subsampledGaussianPDF C σ q z) ^ i := by
    have hfun : (fun z ↦ subsampledGaussianPDF C σ q z *
          (refGaussianPDF C σ z / subsampledGaussianPDF C σ q z) ^ m) =
        fun z ↦ ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            (subsampledGaussianPDF C σ q z *
              ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
                subsampledGaussianPDF C σ q z) ^ i) := by
      funext z; exact hexpand z
    rw [hfun, integral_finset_sum_real _ hint_term]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [hint_eq]
  have hrange : Finset.range (m + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 m))) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot0 : (0 : ℕ) ∉ insert 1 (insert 2 (Finset.Icc 3 m)) := by simp
  have hnot1 : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 m) := by simp
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
  rw [hrange, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  rw [Nat.choose_zero_right, Nat.cast_one, one_mul,
    integral_subsampledGaussianPDF_term_zero hC hσ q,
    integral_subsampledGaussianPDF_term_one hC hσ hq₀ hq₁.le, mul_zero, zero_add]
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [subsampledRdpUpperBound_def, mul_div_cancel₀ _ hm1_ne]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have h2 := choose_two_mul_integral_subsampledGaussianPDF_term_two_le hC hσ hq₀ hq₁ α
    rwa [hα_succ] at h2
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := by omega
    calc
      (Nat.choose m i : ℝ) *
          ∫ z, subsampledGaussianPDF C σ q z *
            ((refGaussianPDF C σ z - subsampledGaussianPDF C σ q z) /
              subsampledGaussianPDF C σ q z) ^ i
        ≤ (Nat.choose m i : ℝ) *
            ((q ^ i / (1 - q) ^ (i - 1)) *
              (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (integral_subsampledGaussianPDF_term_le hC hσ hq₀ hq₁ hi1) (Nat.cast_nonneg _)
      _ = (Nat.choose m i : ℝ) * (q ^ i / (1 - q) ^ (i - 1)) *
            (1 + Real.exp (2 * (i : ℝ) * ((i : ℝ) - 1) / σ ^ 2)) := by ring

private lemma renyiDiv_le_of_hellingerIntegral_le_one_add {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} {α B : ℝ} (hα : 1 < α) (hB : 0 ≤ B)
    (hH : InformationTheory.hellingerIntegral α μ ν ≤ ENNReal.ofReal (1 + (α - 1) * B)) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal B := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : 0 < α - 1 := sub_pos.mpr hα
  have hpos : 0 < 1 + (α - 1) * B := by positivity
  rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne']
  have hlog : ENNReal.log (InformationTheory.hellingerIntegral α μ ν) ≤
      ((Real.log (1 + (α - 1) * B) : ℝ) : EReal) := by
    calc
      ENNReal.log (InformationTheory.hellingerIntegral α μ ν)
        ≤ ENNReal.log (ENNReal.ofReal (1 + (α - 1) * B)) := ENNReal.log_monotone hH
      _ = ((Real.log (1 + (α - 1) * B) : ℝ) : EReal) := ENNReal.log_ofReal_of_pos hpos
  have hlog_le : Real.log (1 + (α - 1) * B) ≤ (α - 1) * B := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hmul : (((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (InformationTheory.hellingerIntegral α μ ν) ≤ (B : EReal) := by
    calc
      (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (InformationTheory.hellingerIntegral α μ ν)
        ≤ (((α - 1)⁻¹ : ℝ) : EReal) * ((Real.log (1 + (α - 1) * B) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_pos.mpr hα₁).le)
      _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) * (((α - 1) * B : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mpr hlog_le)
            (EReal.coe_nonneg.mpr (inv_pos.mpr hα₁).le)
      _ = ((((α - 1)⁻¹ * ((α - 1) * B) : ℝ)) : EReal) := (EReal.coe_mul _ _).symm
      _ = (B : EReal) := by rw [inv_mul_cancel_left₀ hα₁.ne']
  exact (EReal.toENNReal_le_toENNReal hmul).trans_eq (by simp)

/-- **Forward non-asymptotic subsampled Gaussian Rényi divergence bound**: for $C \ne 0$,
$\sigma \ne 0$, $q \in [0, 1)$, and integer order $m \ge 2$,
$D_m(\mu_{\mathrm{sub}} \Vert \mu_0) \le \mathrm{subsampledRdpUpperBound}(m, q, \sigma)$. -/
theorem renyiDiv_subsampledGaussianMeasure_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {m : ℕ} (hm : 2 ≤ m) :
    InformationTheory.renyiDiv (ENNReal.ofReal (m : ℝ))
        (subsampledGaussianMeasure C σ q) (refGaussianMeasure C σ) ≤
      ENNReal.ofReal (subsampledRdpUpperBound m q σ) := by
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : 1 < m := by omega
    exact_mod_cast this
  exact renyiDiv_le_of_hellingerIntegral_le_one_add hm_gt1
    (subsampledRdpUpperBound_nonneg hq₀ hq₁ hm)
    (hellingerIntegral_subsampledGaussianMeasure_ref_le hC hσ hq₀ hq₁ hm)

/-- **Reverse non-asymptotic subsampled Gaussian Rényi divergence bound**: for $C \ne 0$,
$\sigma \ne 0$, $q \in [0, 1)$, and integer order $m \ge 2$,
$D_m(\mu_0 \Vert \mu_{\mathrm{sub}}) \le \mathrm{subsampledRdpUpperBound}(m, q, \sigma)$. -/
theorem renyiDiv_ref_subsampledGaussianMeasure_le {C σ q : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) {m : ℕ} (hm : 2 ≤ m) :
    InformationTheory.renyiDiv (ENNReal.ofReal (m : ℝ))
        (refGaussianMeasure C σ) (subsampledGaussianMeasure C σ q) ≤
      ENNReal.ofReal (subsampledRdpUpperBound m q σ) := by
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : 1 < m := by omega
    exact_mod_cast this
  exact renyiDiv_le_of_hellingerIntegral_le_one_add hm_gt1
    (subsampledRdpUpperBound_nonneg hq₀ hq₁ hm)
    (hellingerIntegral_ref_subsampledGaussianMeasure_le hC hσ hq₀ hq₁ hm)

/-- **End-to-end $T$-round subsampled 1D Gaussian $(\varepsilon, \delta)$-LDP guarantee**:
combining both symmetric subsampled Gaussian Rényi divergence bounds, $T$-fold product
composition, and the improved Balle–Barthe–Gaboardi / Asoodeh et al. RDP-to-DP conversion. -/
theorem isApproxIndistinguishable_pi_subsampledGaussianMeasure {T m : ℕ} {C σ q ε δ : ℝ}
    (hC : C ≠ 0) (hσ : σ ≠ 0) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hm : 2 ≤ m) (hδ : 0 < δ)
    (hε : (T : ℝ) * subsampledRdpUpperBound m q σ +
      (Real.log (δ⁻¹) - Real.log (m : ℝ)) / ((m : ℝ) - 1) +
      Real.log (1 - 1 / (m : ℝ)) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε δ
      (Measure.pi fun _ : Fin T ↦ subsampledGaussianMeasure C σ q)
      (Measure.pi fun _ : Fin T ↦ refGaussianMeasure C σ) := by
  have _ : IsProbabilityMeasure (subsampledGaussianMeasure C σ q) :=
    isProbabilityMeasure_subsampledGaussianMeasure hq₀ hq₁.le
  have _ : IsProbabilityMeasure (refGaussianMeasure C σ) :=
    isProbabilityMeasure_refGaussianMeasure C σ
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
    have : 1 < m := by omega
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm_gt1
  have hB_nn : 0 ≤ subsampledRdpUpperBound m q σ :=
    subsampledRdpUpperBound_nonneg hq₀ hq₁ hm
  exact isApproxIndistinguishable_of_renyiDiv_le_improved hm_gt1
    (mul_nonneg (Nat.cast_nonneg T) hB_nn) hδ
    (renyiDiv_pi_le_of_forall_le _ _ hm_pos hB_nn fun _ ↦
      renyiDiv_subsampledGaussianMeasure_le hC hσ hq₀ hq₁ hm)
    (renyiDiv_pi_le_of_forall_le _ _ hm_pos hB_nn fun _ ↦
      renyiDiv_ref_subsampledGaussianMeasure_le hC hσ hq₀ hq₁ hm)
    hε

/-- **Benchmark underestimation of the exact order-$2$ subsampled Gaussian Rényi divergence**: at
$\delta = 10^{-4}$, $q = 10^{-3}$, and $\sigma = 1$ inside `ValidPrivacyRegime`, the exact
order-$2$ Rényi divergence $D_2(\mu_{\mathrm{sub}} \Vert \mu_0)$ strictly exceeds both leading-order
quadratic cost approximations `baseRdpCost` and `subsampledRdpCost`. -/
theorem benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs :
    ∃ ε : ℝ, 0 < ε ∧ ValidPrivacyRegime ε (1e-4 : ℝ) (1e-3 : ℝ) 1 ∧
      ENNReal.ofReal (baseRdpCost 2 (((1 - (1e-3 : ℝ)) / (4 * (1e-3 : ℝ) ^ 2)) * (1 : ℝ) ^ 2)) <
        InformationTheory.renyiDiv (ENNReal.ofReal 2)
          (subsampledGaussianMeasure 1 1 1e-3) (refGaussianMeasure 1 1) ∧
      ENNReal.ofReal (subsampledRdpCost 2 (1e-3 : ℝ) ((1 : ℝ) ^ 2)) <
        InformationTheory.renyiDiv (ENNReal.ofReal 2)
          (subsampledGaussianMeasure 1 1 1e-3) (refGaussianMeasure 1 1) := by
  obtain ⟨ε, hε, hreg⟩ := exists_validPrivacyRegime_benchmark
  set x : ℝ := (1e-3 : ℝ) ^ 2 * (Real.exp 4 - 1)
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp4_gt : (16 : ℝ) < Real.exp 4 := by
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h2_lt_e (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hx_gt : (1.5e-5 : ℝ) < x := by
    dsimp only [x]
    nlinarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog_ge : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at hinv
    linarith
  have hinv_lt : (1 + x)⁻¹ < (1 + (1.5e-5 : ℝ))⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  have hlog_gt : (1e-5 : ℝ) < Real.log (1 + x) := by
    have hnum : (1e-5 : ℝ) < 1 - (1 + (1.5e-5 : ℝ))⁻¹ := by norm_num
    linarith
  have hlog_pos : 0 < Real.log (1 + x) := lt_trans (by norm_num) hlog_gt
  have hH2 : InformationTheory.hellingerIntegral (2 : ℝ)
        (subsampledGaussianMeasure 1 1 1e-3) (refGaussianMeasure 1 1) =
      ENNReal.ofReal (1 + x) := by
    have h := hellingerIntegral_subsampledGaussianMeasure_ref
      (C := 1) (σ := 1) (q := 1e-3) one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (m := 2) le_rfl
    have hIcc : Finset.Icc (2 : ℕ) 2 = {2} := by decide
    rw [hIcc, Finset.sum_singleton] at h
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, h]
    congr 1
    dsimp only [x]
    norm_num
  have hrenyi : InformationTheory.renyiDiv (ENNReal.ofReal 2)
        (subsampledGaussianMeasure 1 1 1e-3) (refGaussianMeasure 1 1) =
      ENNReal.ofReal (Real.log (1 + x)) := by
    rw [InformationTheory.renyiDiv_ofReal (by norm_num) (by norm_num), hH2,
      ENNReal.log_ofReal_of_pos h1x_pos]
    have hinv1 : (((2 : ℝ) - 1)⁻¹ : ℝ) = 1 := by norm_num
    rw [hinv1, EReal.coe_one, one_mul]
    simp
  refine ⟨ε, hε, hreg, ?_, ?_⟩
  · rw [hrenyi, ENNReal.ofReal_lt_ofReal_iff hlog_pos]
    have hbase : baseRdpCost 2 (((1 - (1e-3 : ℝ)) / (4 * (1e-3 : ℝ) ^ 2)) * (1 : ℝ) ^ 2) <
        (1e-5 : ℝ) := by
      rw [baseRdpCost_def]
      norm_num
    linarith
  · rw [hrenyi, ENNReal.ofReal_lt_ofReal_iff hlog_pos]
    have hsub : subsampledRdpCost 2 (1e-3 : ℝ) ((1 : ℝ) ^ 2) < (1e-5 : ℝ) := by
      rw [subsampledRdpCost_def]
      norm_num
    linarith

/-- **Non-vacuous benchmark joint witness for the non-asymptotic $T$-round subsampled Gaussian
LDP guarantee**: at $T = 70000$, $\delta = 10^{-4}$, $q = 10^{-3}$, and $\sigma = 5$, there exists
$\varepsilon > 0$ jointly satisfying `ValidPrivacyRegime` and
`InformationTheory.IsApproxIndistinguishable` for the $70000$-round product measures. -/
theorem exists_subsampledGaussianMeasure_benchmark_joint_witness :
    ∃ ε : ℝ, 0 < ε ∧ ValidPrivacyRegime ε (1e-4 : ℝ) (1e-3 : ℝ) 5 ∧
      InformationTheory.IsApproxIndistinguishable ε (1e-4 : ℝ)
        (Measure.pi fun _ : Fin 70000 ↦ subsampledGaussianMeasure 1 5 1e-3)
        (Measure.pi fun _ : Fin 70000 ↦ refGaussianMeasure 1 5) := by
  let r : ℝ :=
    (70000 : ℝ) * subsampledRdpUpperBound 2 (1e-3 : ℝ) 5 +
      (Real.log ((1e-4 : ℝ)⁻¹) - Real.log (2 : ℝ)) / ((2 : ℝ) - 1) +
      Real.log (1 - 1 / (2 : ℝ))
  let b : ℝ :=
    2 * Real.log ((1e-4 : ℝ)⁻¹) *
      max (1e-4 : ℝ) (1 / ((5 : ℝ) ^ 2 * Real.log (1 / ((1e-3 : ℝ) * 5))))
  let ε : ℝ := max r (b + 1)
  have hlog : 0 < Real.log ((1e-4 : ℝ)⁻¹) := Real.log_pos (by norm_num)
  have hmax : 0 < max (1e-4 : ℝ) (1 / ((5 : ℝ) ^ 2 * Real.log (1 / ((1e-3 : ℝ) * 5)))) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1e-4) (le_max_left _ _)
  have hb : 0 < b := mul_pos (mul_pos zero_lt_two hlog) hmax
  have hε_pos : 0 < ε := lt_of_lt_of_le (by linarith : 0 < b + 1) (le_max_right r (b + 1))
  have hreg : ValidPrivacyRegime ε (1e-4 : ℝ) (1e-3 : ℝ) 5 := by
    rw [validPrivacyRegime_iff]
    refine ⟨lt_of_lt_of_le (by linarith : b < b + 1) (le_max_right r (b + 1)),
      by norm_num, by norm_num⟩
  refine ⟨ε, hε_pos, hreg, ?_⟩
  exact isApproxIndistinguishable_pi_subsampledGaussianMeasure
    (T := 70000) (m := 2) (C := 1) (σ := 5) (q := 1e-3)
    one_ne_zero (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by simpa only [Nat.cast_ofNat] using le_max_left r (b + 1))

end MeasureTheoreticSubsampledRDP

end Papers.arxiv_2102_04737

end

end
