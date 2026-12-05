module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian He, Shifeng Huo, and Tianhui Yang,
   "An adaptive mixture-population Monte Carlo method for likelihood-free inference",
   arXiv:2112.00420 (v1), https://arxiv.org/abs/2112.00420v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Quantile

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Univariate $g$-and-$k$ Distribution, Mixture Prior, and Octile Summary Statistics

This module formalizes the $g$-and-$k$ distribution, its unconstrained parameter
reparameterization, the four-component Gaussian mixture prior density, and the octile summary
statistics studied in Section 4.1 (`\label{sec:num}`) of Zhijian He, Shifeng Huo, and Tianhui
Yang, *An adaptive mixture-population Monte Carlo method for likelihood-free inference*
(`MPMC-IL-arXiv.tex`, `arXiv:2112.00420v1`).

## Main declarations

- **Standard normal quantile**:
  - `stdNormalQuantile`, `strictMonoOn_stdNormalQuantile`,
    `map_stdNormalQuantile`: the standard normal quantile $z(u) = \Phi^{-1}(u)$,
    strict monotonicity on $(0, 1)$, and inverse transform sampling.
  - `strictMono_cdf_stdNormal`, `stdNormalQuantile_one_sub`:
    strict monotonicity of the standard normal CDF and reflection symmetry $z(1 - u) = -z(u)$.
- **Univariate $g$-and-$k$ transformation, quantile function, law, and monotonicity**:
  - `Papers.arxiv_2112_00420.one_sub_exp_div_one_add_exp_eq_tanh`,
    `Papers.arxiv_2112_00420.gAndKTransform`, `Papers.arxiv_2112_00420.gAndKTransform_eq_tanh`,
    `Papers.arxiv_2112_00420.gAndKQuantile`, `Papers.arxiv_2112_00420.gAndKMeasure`: the structural
    transformation $Q$, quantile function $u \mapsto Q(u \mid A, B, g, k)$, and induced law on
    $\mathbb{R}$.
  - `gAndKTransform_zero_zero`, `gAndKQuantile_zero_zero`,
    `Papers.arxiv_2112_00420.gAndKMeasure_zero_zero_eq_gaussianReal`: exact reduction to
    $\mathcal{N}(A, B^2)$ when $g = k = 0$.
  - `Papers.arxiv_2112_00420.strictMono_gAndKTransform_zero_skew`,
    `Papers.arxiv_2112_00420.strictMonoOn_gAndKQuantile_zero_skew`,
    `Papers.arxiv_2112_00420.not_monotone_gAndKTransform_of_lt_neg_half`: strict monotonicity across
    the full symmetric kurtosis range $k > -1/2$ and sharpness counterexample for $k < -1/2$.
  - `Papers.arxiv_2112_00420.strictMono_gAndKTransform`,
    `Papers.arxiv_2112_00420.strictMonoOn_gAndKQuantile`: strict monotonicity for all $B > 0$,
    $g \in \mathbb{R}$, and $k \ge 0$ via the Rayner–MacGillivray bound
    $\tanh u + u / \cosh^2 u < 5/4$.
- **Unconstrained parameterization and four-mode Gaussian mixture prior**:
  - `Papers.arxiv_2112_00420.GAndKParameters`, `Papers.arxiv_2112_00420.gAndKTrueParameters`,
    `Papers.arxiv_2112_00420.gAndKUnconstrainedEquiv`,
    `Papers.arxiv_2112_00420.gAndKUnconstrainedEquiv_trueParameters`,
    `Papers.arxiv_2112_00420.strictMonoOn_gAndKQuantile_trueParameters`: parameter domain
    $B > 0, k > -1/2$, unconstrained bijection $\theta = (A, \log B, g, \log(k + 1/2))$, and
    instantiation at $(3, 1, 2, 1/2) \mapsto (3, 0, 2, 0)$.
  - `Papers.arxiv_2112_00420.gAndKPriorShiftMatrix`, `Papers.arxiv_2112_00420.gAndKPriorMean`,
    `gAndKPriorWeights`, `isProbDist_gAndKPriorWeights`,
    `Papers.arxiv_2112_00420.gAndKPriorDensity`, `Papers.arxiv_2112_00420.gAndKPriorDensity_pos`,
    `Papers.arxiv_2112_00420.measurable_gAndKPriorDensity`,
    `Papers.arxiv_2112_00420.exists_bound_gAndKPriorDensity`,
    `integral_gAndKPriorDensity_eq_one`: four-component mixture prior density on
    $\mathbb{R}^4$, everywhere positivity, measurability, uniform boundedness, and unit integral.
- **Octile summary statistics**:
  - `Papers.arxiv_2112_00420.octileSummary`, `Papers.arxiv_2112_00420.octileSummary_scale_pos`,
    `Papers.arxiv_2112_00420.abs_octileSummary_skew_le_one`,
    `Papers.arxiv_2112_00420.octileSummary_kurtosis_nonneg`,
    `Papers.arxiv_2112_00420.octileSummary_skew_eq_zero_of_symm`,
    `octileSummary_affine`: four-dimensional octile summary $S(y)$, positivity,
    skewness bound, kurtosis nonnegativity, symmetry vanishing, and affine equivariance/invariance.
  - `Papers.arxiv_2112_00420.gAndKPopulationOctiles`,
    `Papers.arxiv_2112_00420.strictMono_gAndKPopulationOctiles`,
    `Papers.arxiv_2112_00420.octileSummary_gAndKPopulationOctiles_scale_pos`,
    `Papers.arxiv_2112_00420.abs_octileSummary_gAndKPopulationOctiles_skew_le_one`,
    `Papers.arxiv_2112_00420.octileSummary_gAndKPopulationOctiles_kurtosis_nonneg`,
    `Papers.arxiv_2112_00420.octileSummary_gAndKPopulationOctiles_zero_skew`: instantiation of the
    octile summary properties on the population octiles of the $g$-and-$k$ quantile function.

## Source correspondence

Corresponds to `MPMC-IL-arXiv.tex`, Section 4.1 (lines 578–680):
- Quantile function $Q(u \mid A, B, g, k)$ and $z(u) = \Phi^{-1}(u)$ (lines 580–585):
  `stdNormalQuantile`, `strictMonoOn_stdNormalQuantile`,
  `Papers.arxiv_2112_00420.map_stdNormalQuantile`, `Papers.arxiv_2112_00420.gAndKTransform`,
  `Papers.arxiv_2112_00420.gAndKTransform_eq_tanh`, `Papers.arxiv_2112_00420.gAndKQuantile`,
  `gAndKMeasure`, `gAndKMeasure_zero_zero_eq_gaussianReal`,
  `Papers.arxiv_2112_00420.strictMono_gAndKTransform_zero_skew`,
  `Papers.arxiv_2112_00420.not_monotone_gAndKTransform_of_lt_neg_half`,
  `strictMono_gAndKTransform`, `strictMonoOn_gAndKQuantile`.
- Unconstrained parameters $\theta = (A, \log B, g, \log(k + 1/2))$ and truth
  $\theta_0 = (3, 0, 2, 0)$ (lines 589–590): `Papers.arxiv_2112_00420.GAndKParameters`,
  `Papers.arxiv_2112_00420.gAndKTrueParameters`, `Papers.arxiv_2112_00420.gAndKUnconstrainedEquiv`,
  `Papers.arxiv_2112_00420.gAndKUnconstrainedEquiv_trueParameters`.
- Four-component Gaussian mixture prior
  $p(\theta) = \frac{1}{4}\sum_{d=1}^4 N(\theta \mid \mu_d, I_4)$ and shift matrix $R$
  (lines 591–604):
  `Papers.arxiv_2112_00420.gAndKPriorShiftMatrix`, `Papers.arxiv_2112_00420.gAndKPriorMean`,
  `gAndKPriorWeights`, `isProbDist_gAndKPriorWeights`,
  `Papers.arxiv_2112_00420.gAndKPriorDensity`, `Papers.arxiv_2112_00420.gAndKPriorDensity_pos`,
  `Papers.arxiv_2112_00420.measurable_gAndKPriorDensity`,
  `Papers.arxiv_2112_00420.exists_bound_gAndKPriorDensity`,
  `Papers.arxiv_2112_00420.integral_gAndKPriorDensity_eq_one`.
- Octile summary statistics (Eq. (28), lines 668–679):
  `Papers.arxiv_2112_00420.octileSummary`, `Papers.arxiv_2112_00420.octileSummary_scale_pos`,
  `Papers.arxiv_2112_00420.abs_octileSummary_skew_le_one`,
  `Papers.arxiv_2112_00420.octileSummary_kurtosis_nonneg`,
  `Papers.arxiv_2112_00420.octileSummary_skew_eq_zero_of_symm`,
  `Papers.arxiv_2112_00420.octileSummary_affine`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2112_00420

/-! ### Standard normal quantile -/

/-- The standard normal quantile function $z(u) = \Phi^{-1}(u)$. -/
noncomputable def stdNormalQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Unfolding formula for `ProbabilityTheory.stdNormalQuantile`. -/
lemma stdNormalQuantile_def : stdNormalQuantile = (gaussianReal 0 1).quantile :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.stdNormalQuantile`. -/
@[simp, grind =]
lemma stdNormalQuantile_apply (u : ℝ) : stdNormalQuantile u = (gaussianReal 0 1).quantile u :=
  rfl

/-- `ProbabilityTheory.stdNormalQuantile` is measurable. -/
@[fun_prop]
theorem measurable_stdNormalQuantile : Measurable stdNormalQuantile :=
  Measure.measurable_quantile (gaussianReal 0 1)

/-- The standard normal quantile function is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_stdNormalQuantile : StrictMonoOn stdNormalQuantile (Set.Ioo 0 1) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)

/-- Pushing forward the uniform distribution on $(0, 1)$ along `stdNormalQuantile` yields the
standard normal distribution $\mathcal{N}(0, 1)$. -/
theorem map_stdNormalQuantile :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map stdNormalQuantile = gaussianReal 0 1 :=
  Measure.map_quantile_volume_Ioo (gaussianReal 0 1)

/-- The cumulative distribution function of the standard normal law $\mathcal{N}(0, 1)$ is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_cdf_stdNormal : StrictMono (cdf (gaussianReal 0 1)) := by
  intro a b hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt, pos_iff_ne_zero]
  intro hzero
  have hvol : volume (Set.Ioc a b) = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hzero
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
  exact hab.not_ge hvol

/-- Reflection symmetry of the standard normal quantile function: $z(1 - u) = -z(u)$ for
$u \in (0, 1)$. -/
theorem stdNormalQuantile_one_sub {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdNormalQuantile (1 - u) = -stdNormalQuantile u := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : (gaussianReal 0 1).neg = gaussianReal 0 1 := by
    rw [Measure.neg_def, gaussianReal_map_neg, neg_zero]
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have hcdf1 : cdf (gaussianReal 0 1) (stdNormalQuantile (1 - u)) = 1 - u := by
    rw [stdNormalQuantile_apply]
    exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu'.1 hu'.2
  have hcdf2 : cdf (gaussianReal 0 1) (-stdNormalQuantile u) = 1 - u := by
    have hq : cdf (gaussianReal 0 1) (stdNormalQuantile u) = u := by
      rw [stdNormalQuantile_apply]
      exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu.1 hu.2
    have hneg_cdf : cdf (gaussianReal 0 1).neg (-stdNormalQuantile u) =
        1 - cdf (gaussianReal 0 1) (-(-stdNormalQuantile u)) :=
      Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton _)
    rw [hneg, neg_neg, hq] at hneg_cdf
    exact hneg_cdf
  exact strictMono_cdf_stdNormal.injective (hcdf1.trans hcdf2.symm)

/-! ### Univariate $g$-and-$k$ transformation, quantile function, and law -/

/-- The univariate $g$-and-$k$ structural transformation mapping a standard normal quantile $z$ to
$A + B \left[1 + \frac{4}{5} \frac{1 - e^{-gz}}{1 + e^{-gz}}\right](1 + z^2)^k z$. -/
noncomputable def gAndKTransform (A B g k z : ℝ) : ℝ :=
  A + B * (1 + (4 / 5 : ℝ) * ((1 - Real.exp (-g * z)) / (1 + Real.exp (-g * z)))) *
    (1 + z ^ 2) ^ k * z

/-- Unfolding formula for `ProbabilityTheory.gAndKTransform`. -/
lemma gAndKTransform_def (A B g k : ℝ) :
    gAndKTransform A B g k = fun z ↦
      A + B * (1 + (4 / 5 : ℝ) * ((1 - Real.exp (-g * z)) / (1 + Real.exp (-g * z)))) *
        (1 + z ^ 2) ^ k * z :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.gAndKTransform`. -/
@[simp low, grind =]
lemma gAndKTransform_apply (A B g k z : ℝ) :
    gAndKTransform A B g k z =
      A + B * (1 + (4 / 5 : ℝ) * ((1 - Real.exp (-g * z)) / (1 + Real.exp (-g * z)))) *
        (1 + z ^ 2) ^ k * z :=
  rfl

/-- The quantile function $Q(u \mid A, B, g, k)$ of the univariate $g$-and-$k$ distribution. -/
noncomputable def gAndKQuantile (A B g k u : ℝ) : ℝ :=
  gAndKTransform A B g k (stdNormalQuantile u)

/-- Unfolding formula for `ProbabilityTheory.gAndKQuantile`. -/
lemma gAndKQuantile_def (A B g k : ℝ) :
    gAndKQuantile A B g k = fun u ↦ gAndKTransform A B g k (stdNormalQuantile u) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.gAndKQuantile`. -/
@[simp low, grind =]
lemma gAndKQuantile_apply (A B g k u : ℝ) :
    gAndKQuantile A B g k u = gAndKTransform A B g k (stdNormalQuantile u) :=
  rfl

/-- Exponential-to-hyperbolic-tangent identity
$(1 - e^{-x}) / (1 + e^{-x}) = \tanh(x / 2)$. -/
theorem one_sub_exp_div_one_add_exp_eq_tanh (x : ℝ) :
    (1 - Real.exp (-x)) / (1 + Real.exp (-x)) = Real.tanh (x / 2) := by
  rw [Real.tanh_eq]
  have h1 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have hden1 : 1 + Real.exp (-x) ≠ 0 := ne_of_gt (by positivity)
  have hden2 : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := ne_of_gt (by positivity)
  rw [div_eq_div_iff hden1 hden2]
  calc
    (1 - Real.exp (-x)) * (Real.exp (x / 2) + Real.exp (-(x / 2)))
        = (Real.exp (x / 2) * Real.exp (-(x / 2)) - Real.exp (-(x / 2)) * Real.exp (-(x / 2))) *
            (Real.exp (x / 2) + Real.exp (-(x / 2))) := by rw [h1, h2]
    _ = (Real.exp (x / 2) - Real.exp (-(x / 2))) *
          (Real.exp (x / 2) * Real.exp (-(x / 2)) + Real.exp (-(x / 2)) * Real.exp (-(x / 2))) := by
        ring
    _ = (Real.exp (x / 2) - Real.exp (-(x / 2))) * (1 + Real.exp (-x)) := by rw [h1, h2]

/-- Hyperbolic-tangent form of `ProbabilityTheory.gAndKTransform`. -/
theorem gAndKTransform_eq_tanh (A B g k z : ℝ) :
    gAndKTransform A B g k z =
      A + B * (1 + (4 / 5 : ℝ) * Real.tanh (g * z / 2)) * (1 + z ^ 2) ^ k * z := by
  rw [gAndKTransform_apply, show -g * z = -(g * z) by ring,
    one_sub_exp_div_one_add_exp_eq_tanh (g * z)]

/-- At $g = k = 0$, the $g$-and-$k$ structural transformation reduces to the affine map
$z \mapsto A + B z$. -/
@[simp high]
theorem gAndKTransform_zero_zero (A B z : ℝ) : gAndKTransform A B 0 0 z = A + B * z := by
  simp [gAndKTransform_apply]

/-- At $g = k = 0$, the $g$-and-$k$ quantile function reduces to $u \mapsto A + B z(u)$. -/
@[simp high]
theorem gAndKQuantile_zero_zero (A B u : ℝ) :
    gAndKQuantile A B 0 0 u = A + B * stdNormalQuantile u := by
  simp [gAndKQuantile_apply]

/-- The $g$-and-$k$ structural transformation is continuous on $\mathbb{R}$ for every choice of
parameters `(A, B, g, k)`. -/
theorem continuous_gAndKTransform (A B g k : ℝ) : Continuous (gAndKTransform A B g k) := by
  have hfun : gAndKTransform A B g k = fun z ↦
      A + B * (1 + (4 / 5 : ℝ) * Real.tanh (g * z / 2)) * (1 + z ^ 2) ^ k * z :=
    funext (gAndKTransform_eq_tanh A B g k)
  rw [hfun]
  have h1 : Continuous fun z : ℝ ↦ (1 + z ^ 2) ^ k :=
    (continuous_const.add (continuous_id.pow 2)).rpow continuous_const fun z ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg z)).ne'
  have h2 : Continuous fun z : ℝ ↦ Real.tanh (g * z / 2) :=
    Real.continuous_tanh.comp ((continuous_const.mul continuous_id).div_const 2)
  exact continuous_const.add
    ((((continuous_const.mul (continuous_const.add (continuous_const.mul h2))).mul h1)).mul
      continuous_id)

/-- The $g$-and-$k$ structural transformation is measurable. -/
@[fun_prop]
theorem measurable_gAndKTransform (A B g k : ℝ) : Measurable (gAndKTransform A B g k) :=
  (continuous_gAndKTransform A B g k).measurable

/-- The $g$-and-$k$ quantile function is measurable. -/
@[fun_prop]
theorem measurable_gAndKQuantile (A B g k : ℝ) : Measurable (gAndKQuantile A B g k) :=
  (measurable_gAndKTransform A B g k).comp measurable_stdNormalQuantile

/-- The probability measure on $\mathbb{R}$ induced by pushing forward the uniform law on
$(0, 1)$ along `gAndKQuantile A B g k`. -/
noncomputable def gAndKMeasure (A B g k : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 1)).map (gAndKQuantile A B g k)

/-- Unfolding formula for `ProbabilityTheory.gAndKMeasure`. -/
lemma gAndKMeasure_def (A B g k : ℝ) :
    gAndKMeasure A B g k = (volume.restrict (Set.Ioo 0 1)).map (gAndKQuantile A B g k) :=
  rfl

/-- Every `ProbabilityTheory.gAndKMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureGAndKMeasure (A B g k : ℝ) :
    IsProbabilityMeasure (gAndKMeasure A B g k) :=
  ⟨by
    rw [gAndKMeasure_def, Measure.map_apply (measurable_gAndKQuantile A B g k) MeasurableSet.univ,
      Set.preimage_univ]
    simp⟩

/-- When $g = k = 0$, the $g$-and-$k$ distribution reduces to the normal distribution
$\mathcal{N}(A, B^2)$. -/
theorem gAndKMeasure_zero_zero_eq_gaussianReal (A B : ℝ) :
    gAndKMeasure A B 0 0 = gaussianReal A ⟨B ^ 2, sq_nonneg B⟩ := by
  have hcomp : gAndKQuantile A B 0 0 =
      ((fun z : ℝ ↦ A + z) ∘ (fun z : ℝ ↦ B * z)) ∘ stdNormalQuantile := by
    ext u
    simp
  rw [gAndKMeasure_def, hcomp, ← Measure.map_map (by fun_prop) measurable_stdNormalQuantile,
    map_stdNormalQuantile, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · simp only [mul_one]; rfl

/-! ### Monotonicity and domain sharpness -/

/-- For symmetric parameters ($g = 0$) with $B > 0$ and $k > -1/2$, the $g$-and-$k$ structural
transformation is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_gAndKTransform_zero_skew {A B k : ℝ} (hB : 0 < B) (hk : -1 / 2 < k) :
    StrictMono (gAndKTransform A B 0 k) := by
  let f : ℝ → ℝ := fun z ↦ (1 + z ^ 2) ^ k * z
  have hf_deriv (z : ℝ) :
      HasDerivAt f ((1 + z ^ 2) ^ (k - 1) * (1 + (1 + 2 * k) * z ^ 2)) z := by
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_id z).pow 2).const_add 1
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ k)
        (k * (1 + z ^ 2) ^ (k - 1) * (2 * z)) z := by
      convert hbase.rpow_const (p := k) (Or.inl (by positivity)) using 1
      ring
    have hmul := hrpow.fun_mul (hasDerivAt_id z)
    simp only [id_eq] at hmul
    convert hmul using 1
    have hsplit : (1 + z ^ 2) ^ k = (1 + z ^ 2) ^ (k - 1) * (1 + z ^ 2) := by
      have hpos : (0 : ℝ) < 1 + z ^ 2 := by positivity
      calc
        (1 + z ^ 2) ^ k = (1 + z ^ 2) ^ ((k - 1) + 1) := by ring_nf
        _ = (1 + z ^ 2) ^ (k - 1) * (1 + z ^ 2) ^ (1 : ℝ) := Real.rpow_add hpos (k - 1) 1
        _ = (1 + z ^ 2) ^ (k - 1) * (1 + z ^ 2) := by rw [Real.rpow_one]
    rw [hsplit]
    ring
  have hf_mono : StrictMono f := by
    refine strictMono_of_deriv_pos fun z ↦ ?_
    rw [(hf_deriv z).deriv]
    have h1 : 0 < (1 + z ^ 2) ^ (k - 1) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < 1 + (1 + 2 * k) * z ^ 2 := by
      have hpos_k : 0 < 1 + 2 * k := by linarith
      nlinarith [sq_nonneg z]
    exact mul_pos h1 h2
  intro z₁ z₂ hz
  have hlt : f z₁ < f z₂ := hf_mono hz
  have h1 : gAndKTransform A B 0 k z₁ = A + B * f z₁ := by
    simp [gAndKTransform_apply, f, mul_assoc]
  have h2 : gAndKTransform A B 0 k z₂ = A + B * f z₂ := by
    simp [gAndKTransform_apply, f, mul_assoc]
  rw [h1, h2]
  linarith [mul_lt_mul_of_pos_left hlt hB]

/-- For symmetric parameters ($g = 0$) with $B > 0$ and $k > -1/2$, the $g$-and-$k$ quantile
function is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_gAndKQuantile_zero_skew {A B k : ℝ} (hB : 0 < B) (hk : -1 / 2 < k) :
    StrictMonoOn (gAndKQuantile A B 0 k) (Set.Ioo 0 1) :=
  (strictMono_gAndKTransform_zero_skew hB hk).comp_strictMonoOn strictMonoOn_stdNormalQuantile

/-- Sharpness of the kurtosis lower bound $k > -1/2$: when $g = 0$, $B > 0$, and $k < -1/2$,
the structural transformation $z \mapsto Q(\Phi(z) \mid A, B, 0, k)$ fails to be monotone. -/
theorem not_monotone_gAndKTransform_of_lt_neg_half {A B k : ℝ} (hB : 0 < B)
    (hk : k < -1 / 2) : ¬ Monotone (gAndKTransform A B 0 k) := by
  intro hmono
  have hk2 : 2 * k + 1 < 0 := by linarith
  have hk_neg : k < 0 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k / (2 * k + 1)) 1)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    exact_mod_cast this.le
  have hn_k : (k / (2 * k + 1)) < n := (le_max_left _ _).trans_lt hn
  have hnk : (n : ℝ) * (2 * k + 1) < k := by
    have h := mul_lt_mul_of_neg_right hn_k hk2
    rwa [div_mul_cancel₀ _ hk2.ne] at h
  let z : ℝ := (2 : ℝ) ^ n
  have hz_gt : 1 < z := one_lt_pow₀ (by norm_num) (Nat.pos_of_ne_zero (by omega)).ne'
  have hz_pos : 0 < z := zero_lt_one.trans hz_gt
  have hsq : z ^ 2 < 1 + z ^ 2 := lt_one_add _
  have hrpow_lt : (1 + z ^ 2) ^ k < (z ^ 2) ^ k :=
    Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hz_pos) hsq hk_neg
  have hz2_pow : (z ^ 2) ^ k = (2 : ℝ) ^ ((2 * n : ℝ) * k) := by
    have h2 : z ^ 2 = (2 : ℝ) ^ (2 * n) := by
      dsimp [z]
      rw [← pow_mul, mul_comm]
    rw [h2, ← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_mul (by norm_num)]
    push_cast
    rfl
  have hz_pow : z = (2 : ℝ) ^ (n : ℝ) := by
    dsimp [z]
    rw [Real.rpow_natCast]
  have hfz : (1 + z ^ 2) ^ k * z < (2 : ℝ) ^ k := by
    calc
      (1 + z ^ 2) ^ k * z < (z ^ 2) ^ k * z := mul_lt_mul_of_pos_right hrpow_lt hz_pos
      _ = (2 : ℝ) ^ ((2 * n : ℝ) * k) * (2 : ℝ) ^ (n : ℝ) := by rw [hz2_pow, hz_pow]
      _ = (2 : ℝ) ^ ((2 * n : ℝ) * k + n) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((n : ℝ) * (2 * k + 1)) := by congr 1; ring
      _ < (2 : ℝ) ^ k := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hnk
  have hval_lt : gAndKTransform A B 0 k z < gAndKTransform A B 0 k 1 := by
    have h1 : gAndKTransform A B 0 k 1 = A + B * (2 : ℝ) ^ k := by
      simp only [gAndKTransform_apply, neg_zero, Real.exp_zero, sub_self, zero_div, mul_zero,
        add_zero, one_pow, one_add_one_eq_two, mul_one]
    have hz_eq : gAndKTransform A B 0 k z = A + B * ((1 + z ^ 2) ^ k * z) := by
      simp only [gAndKTransform_apply, neg_zero, zero_mul, Real.exp_zero, sub_self, zero_div,
        mul_zero, add_zero, mul_one, mul_assoc]
    rw [hz_eq, h1]
    linarith [mul_lt_mul_of_pos_left hfz hB]
  exact hval_lt.not_ge (hmono hz_gt.le)

/-- Helper Taylor bound: $\exp(12 / 5) > 11$, so $\frac{6}{5} \tanh(\frac{6}{5}) > 1$. -/
private lemma six_fifths_mul_tanh_gt_one :
    1 < (6 / 5 : ℝ) * Real.tanh (6 / 5) := by
  have hsum : (11 : ℝ) < ∑ i ∈ Finset.range 9, (12 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (11 : ℝ) < Real.exp (12 / 5) :=
    hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 9)
  have htanh : (5 / 6 : ℝ) < Real.tanh (6 / 5) := by
    rw [Real.tanh_eq]
    have h2 : Real.exp (6 / 5) * Real.exp (6 / 5) = Real.exp (12 / 5) := by
      rw [← Real.exp_add]
      ring_nf
    have hinv : Real.exp (6 / 5) * Real.exp (-(6 / 5)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (6 / 5) := Real.exp_pos _
    have hden_pos : 0 < Real.exp (6 / 5) + Real.exp (-(6 / 5)) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hmul : (5 / 6 : ℝ) * (Real.exp (6 / 5) + Real.exp (-(6 / 5))) * Real.exp (6 / 5) <
        (Real.exp (6 / 5) - Real.exp (-(6 / 5))) * Real.exp (6 / 5) := by
      have hL : (5 / 6 : ℝ) * (Real.exp (6 / 5) + Real.exp (-(6 / 5))) * Real.exp (6 / 5) =
          (5 / 6 : ℝ) * Real.exp (12 / 5) + 5 / 6 := by
        calc
          (5 / 6 : ℝ) * (Real.exp (6 / 5) + Real.exp (-(6 / 5))) * Real.exp (6 / 5)
              = (5 / 6 : ℝ) * (Real.exp (6 / 5) * Real.exp (6 / 5) +
                  Real.exp (6 / 5) * Real.exp (-(6 / 5))) := by ring
          _ = (5 / 6 : ℝ) * Real.exp (12 / 5) + 5 / 6 := by rw [h2, hinv]; ring
      have hR : (Real.exp (6 / 5) - Real.exp (-(6 / 5))) * Real.exp (6 / 5) =
          Real.exp (12 / 5) - 1 := by
        calc
          (Real.exp (6 / 5) - Real.exp (-(6 / 5))) * Real.exp (6 / 5)
              = Real.exp (6 / 5) * Real.exp (6 / 5) -
                  Real.exp (6 / 5) * Real.exp (-(6 / 5)) := by ring
          _ = Real.exp (12 / 5) - 1 := by rw [h2, hinv]
      rw [hL, hR]
      linarith
    exact lt_of_mul_lt_mul_right hmul hpos.le
  linarith

/-- Rayner–MacGillivray bound: $\tanh u + \frac{u}{\cosh^2 u} < \frac{5}{4}$ for all
$u \in \mathbb{R}$. -/
private lemma tanh_add_div_cosh_sq_lt (u : ℝ) :
    Real.tanh u + u / Real.cosh u ^ 2 < 5 / 4 := by
  let h : ℝ → ℝ := fun x ↦ Real.tanh x + x / Real.cosh x ^ 2
  change h u < 5 / 4
  rcases le_or_gt u 0 with hu | hu
  · have ht : Real.tanh u ≤ 0 := by
      simpa only [Real.tanh_zero] using Real.tanh_strictMono.monotone hu
    have hd : u / Real.cosh u ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (sq_nonneg _)
    linarith [show h u = Real.tanh u + u / Real.cosh u ^ 2 from rfl]
  · let m : ℝ → ℝ := fun x ↦ x * Real.tanh x
    have hm_cont : Continuous m := continuous_id.mul Real.continuous_tanh
    have hm_mono : MonotoneOn m (Set.Ici 0) := by
      intro x hx y hy hxy
      have htx : 0 ≤ Real.tanh x := Real.tanh_nonneg hx
      have hty : Real.tanh x ≤ Real.tanh y := Real.tanh_strictMono.monotone hxy
      exact mul_le_mul hxy hty htx hy
    have h_ivt : ∃ uStar ∈ Set.Icc (0 : ℝ) (6 / 5), m uStar = 1 := by
      have hm0 : m 0 ≤ 1 := by simp [m]
      have hm65 : 1 ≤ m (6 / 5) := six_fifths_mul_tanh_gt_one.le
      exact intermediate_value_Icc (by norm_num) hm_cont.continuousOn ⟨hm0, hm65⟩
    obtain ⟨uStar, huStar_mem, huStar_eq⟩ := h_ivt
    have hh_cont : Continuous h :=
      Real.continuous_tanh.add (continuous_id.div (Real.continuous_cosh.pow 2) fun x ↦
        (pow_pos (Real.cosh_pos x) 2).ne')
    have hh_deriv (x : ℝ) :
        HasDerivAt h (2 * (1 - m x) / Real.cosh x ^ 2) x := by
      have h1 : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := Real.hasDerivAt_tanh x
      have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      have hc2 : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 hc
      have h2 : HasDerivAt (fun y : ℝ ↦ y / Real.cosh y ^ 2)
          ((1 * Real.cosh x ^ 2 - x * (2 * Real.cosh x * Real.sinh x)) / (Real.cosh x ^ 2) ^ 2)
          x := by
        have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2)
            (2 * Real.cosh x * Real.sinh x) x := by
          simpa using (Real.hasDerivAt_cosh x).fun_pow 2
        exact (hasDerivAt_id x).div hden hc2
      convert h1.add h2 using 1
      dsimp [m]
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc]
      ring
    have h_le_uStar : h u ≤ h uStar := by
      rcases le_or_gt u uStar with huu | huu
      · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 uStar) hh_cont.continuousOn
          (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
          ⟨hu.le, huu⟩ ⟨huStar_mem.1, le_rfl⟩ huu
        rw [interior_Icc] at hx
        rw [(hh_deriv x).deriv]
        have hmx : m x ≤ 1 := huStar_eq ▸ hm_mono hx.1.le huStar_mem.1 hx.2.le
        exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmx)) (sq_nonneg _)
      · refine antitoneOn_of_deriv_nonpos (convex_Ici uStar) hh_cont.continuousOn
          (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr huu.le) huu.le
        rw [interior_Ici] at hx
        rw [(hh_deriv x).deriv]
        have hx_le : uStar ≤ x := (Set.mem_Ioi.mp hx).le
        have hmx : 1 ≤ m x := huStar_eq ▸ hm_mono huStar_mem.1 (huStar_mem.1.trans hx_le) hx_le
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hmx)) (sq_nonneg _)
    have hh_uStar : h uStar = uStar := by
      have hsq : 1 / Real.cosh uStar ^ 2 = 1 - Real.tanh uStar ^ 2 :=
        (Real.one_sub_tanh_sq uStar).symm
      have hmu : uStar * Real.tanh uStar = 1 := huStar_eq
      dsimp [h]
      rw [div_eq_mul_one_div, hsq]
      calc
        Real.tanh uStar + uStar * (1 - Real.tanh uStar ^ 2)
            = Real.tanh uStar + uStar - (uStar * Real.tanh uStar) * Real.tanh uStar := by ring
        _ = Real.tanh uStar + uStar - 1 * Real.tanh uStar := by rw [hmu]
        _ = uStar := by ring
    have huStar_lt : uStar < 5 / 4 := lt_of_le_of_lt huStar_mem.2 (by norm_num)
    exact lt_of_le_of_lt (h_le_uStar.trans_eq hh_uStar) huStar_lt

/-- Strict monotonicity of the core skewness factor $u \mapsto (1 + \frac{4}{5}\tanh u) u$. -/
private lemma strictMono_skew_core :
    StrictMono fun u : ℝ ↦ (1 + (4 / 5 : ℝ) * Real.tanh u) * u := by
  let φ : ℝ → ℝ := fun u ↦ (1 + (4 / 5 : ℝ) * Real.tanh u) * u
  refine strictMono_of_deriv_pos fun u ↦ ?_
  have hφ : HasDerivAt φ (1 + (4 / 5 : ℝ) * (Real.tanh u + u / Real.cosh u ^ 2)) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (4 / 5 : ℝ) * Real.tanh x)
        ((4 / 5 : ℝ) * (1 / Real.cosh u ^ 2)) u :=
      ((Real.hasDerivAt_tanh u).const_mul (4 / 5 : ℝ)).const_add 1
    have hmul := h1.fun_mul (hasDerivAt_id u)
    simp only [id_eq] at hmul
    convert hmul using 1
    ring
  rw [hφ.deriv]
  have hneg : -(5 / 4 : ℝ) < Real.tanh u + u / Real.cosh u ^ 2 := by
    have hbound := tanh_add_div_cosh_sq_lt (-u)
    rw [Real.tanh_neg, Real.cosh_neg, neg_div] at hbound
    linarith
  linarith

/-- For every $g \in \mathbb{R}$, the map $z \mapsto (1 + \frac{4}{5}\tanh(gz/2)) z$ is strictly
increasing on $\mathbb{R}$. -/
private lemma strictMono_skew_linear (g : ℝ) :
    StrictMono fun z : ℝ ↦ (1 + (4 / 5 : ℝ) * Real.tanh (g * z / 2)) * z := by
  rcases lt_trichotomy g 0 with hg | rfl | hg
  · intro z₁ z₂ hz
    have hlt : g * z₂ / 2 < g * z₁ / 2 := by nlinarith
    have hφ := strictMono_skew_core hlt
    have hcoeff : 2 / g < 0 := div_neg_of_pos_of_neg (by norm_num) hg
    have hmul : (2 / g) * ((1 + (4 / 5 : ℝ) * Real.tanh (g * z₁ / 2)) * (g * z₁ / 2)) <
        (2 / g) * ((1 + (4 / 5 : ℝ) * Real.tanh (g * z₂ / 2)) * (g * z₂ / 2)) :=
      mul_lt_mul_of_neg_left hφ hcoeff
    convert hmul using 1 <;> field_simp [hg.ne]
  · intro z₁ z₂ hz
    simpa using hz
  · intro z₁ z₂ hz
    have hlt : g * z₁ / 2 < g * z₂ / 2 := by nlinarith
    have hφ := strictMono_skew_core hlt
    have hcoeff : 0 < 2 / g := div_pos (by norm_num) hg
    have hmul : (2 / g) * ((1 + (4 / 5 : ℝ) * Real.tanh (g * z₁ / 2)) * (g * z₁ / 2)) <
        (2 / g) * ((1 + (4 / 5 : ℝ) * Real.tanh (g * z₂ / 2)) * (g * z₂ / 2)) :=
      mul_lt_mul_of_pos_left hφ hcoeff
    convert hmul using 1 <;> field_simp [hg.ne]

/-- For all $B > 0$, $g \in \mathbb{R}$, and $k \ge 0$, the $g$-and-$k$ structural transformation is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_gAndKTransform {A B g k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    StrictMono (gAndKTransform A B g k) := by
  let s : ℝ → ℝ := fun z ↦ (1 + (4 / 5 : ℝ) * Real.tanh (g * z / 2)) * z
  let q : ℝ → ℝ := fun z ↦ (1 + z ^ 2) ^ k
  have hs_mono : StrictMono s := strictMono_skew_linear g
  have hs_zero : s 0 = 0 := by simp [s]
  have hq_pos (z : ℝ) : 0 < q z := Real.rpow_pos_of_pos (by positivity) k
  have hsq_mono : StrictMono fun z ↦ s z * q z := by
    intro z₁ z₂ hz
    rcases lt_or_ge z₁ 0 with hz₁ | hz₁
    · rcases le_or_gt z₂ 0 with hz₂ | hz₂
      · have hs₂ : s z₂ ≤ 0 := hs_zero ▸ hs_mono.monotone hz₂
        have hs₁₂ : s z₁ < s z₂ := hs_mono hz
        have hq₂₁ : q z₂ ≤ q z₁ := by
          refine Real.rpow_le_rpow (by positivity) ?_ hk
          nlinarith
        have hneg_lt : 0 ≤ -s z₂ := neg_nonneg.mpr hs₂
        have hneg_s : -s z₂ < -s z₁ := neg_lt_neg hs₁₂
        have hprod : (-s z₂) * q z₂ < (-s z₁) * q z₁ :=
          calc
            (-s z₂) * q z₂ ≤ (-s z₂) * q z₁ := mul_le_mul_of_nonneg_left hq₂₁ hneg_lt
            _ < (-s z₁) * q z₁ := mul_lt_mul_of_pos_right hneg_s (hq_pos z₁)
        linarith
      · have hs₁_neg : s z₁ < 0 := hs_zero ▸ hs_mono hz₁
        have hs₂_pos : 0 < s z₂ := hs_zero ▸ hs_mono hz₂
        have h1 : s z₁ * q z₁ < 0 := mul_neg_of_neg_of_pos hs₁_neg (hq_pos z₁)
        have h2 : 0 < s z₂ * q z₂ := mul_pos hs₂_pos (hq_pos z₂)
        exact h1.trans h2
    · have hs₁ : 0 ≤ s z₁ := hs_zero ▸ hs_mono.monotone hz₁
      have hs₁₂ : s z₁ < s z₂ := hs_mono hz
      have hq₁₂ : q z₁ ≤ q z₂ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hk
        nlinarith
      calc
        s z₁ * q z₁ ≤ s z₁ * q z₂ := mul_le_mul_of_nonneg_left hq₁₂ hs₁
        _ < s z₂ * q z₂ := mul_lt_mul_of_pos_right hs₁₂ (hq_pos z₂)
  intro z₁ z₂ hz
  have h1 : gAndKTransform A B g k z₁ = A + B * (s z₁ * q z₁) := by
    rw [gAndKTransform_eq_tanh]
    dsimp [s, q]
    ring
  have h2 : gAndKTransform A B g k z₂ = A + B * (s z₂ * q z₂) := by
    rw [gAndKTransform_eq_tanh]
    dsimp [s, q]
    ring
  rw [h1, h2]
  linarith [mul_lt_mul_of_pos_left (hsq_mono hz) hB]

/-- For all $B > 0$, $g \in \mathbb{R}$, and $k \ge 0$, the $g$-and-$k$ quantile function is
strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_gAndKQuantile {A B g k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    StrictMonoOn (gAndKQuantile A B g k) (Set.Ioo 0 1) :=
  (strictMono_gAndKTransform hB hk).comp_strictMonoOn strictMonoOn_stdNormalQuantile

/-! ### Unconstrained parameterization and four-mode Gaussian mixture prior -/

/-- The valid parameter domain of the univariate $g$-and-$k$ distribution:
location $A \in \mathbb{R}$, scale $B > 0$, skewness $g \in \mathbb{R}$, and kurtosis $k > -1/2$.
-/
@[ext]
structure GAndKParameters where
  /-- Location parameter $A$. -/
  A : ℝ
  /-- Scale parameter $B > 0$. -/
  B : ℝ
  /-- Skewness parameter $g$. -/
  g : ℝ
  /-- Kurtosis parameter $k > -1/2$. -/
  k : ℝ
  /-- Strict positivity of the scale parameter $B$. -/
  hB : 0 < B
  /-- Lower bound $k > -1/2$ on the kurtosis parameter. -/
  hk : -1 / 2 < k

/-- The benchmark data-generating parameter vector $(A, B, g, k) = (3, 1, 2, 0.5)$ for the
$g$-and-$k$ distribution. -/
noncomputable def gAndKTrueParameters : GAndKParameters :=
  ⟨3, 1, 2, 1 / 2, by norm_num, by norm_num⟩

lemma gAndKTrueParameters_def :
    gAndKTrueParameters = ⟨3, 1, 2, 1 / 2, by norm_num, by norm_num⟩ := rfl

/-- Unconstrained reparameterization equivalence mapping `(A, B, g, k)` with $B > 0$ and
$k > -1/2$ to $\theta = (A, \log B, g, \log(k + 1/2)) \in \mathbb{R}^4$. -/
noncomputable def gAndKUnconstrainedEquiv : GAndKParameters ≃ EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.A, Real.log p.B, p.g, Real.log (p.k + 1 / 2)]
  invFun θ :=
    ⟨θ 0, Real.exp (θ 1), θ 2, Real.exp (θ 3) - 1 / 2, Real.exp_pos (θ 1),
      by linarith [Real.exp_pos (θ 3)]⟩
  left_inv p := by
    ext
    · simp
    · simpa using Real.exp_log p.hB
    · simp
    · have hkpos : 0 < p.k + 1 / 2 := by linarith [p.hk]
      simp only [Fin.isValue, Matrix.cons_val, one_div]
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.exp_log hkpos, add_sub_cancel_right]
  right_inv θ := by
    ext i
    fin_cases i <;> simp

/-- Unfolding formula for `ProbabilityTheory.gAndKUnconstrainedEquiv`. -/
lemma gAndKUnconstrainedEquiv_def :
    gAndKUnconstrainedEquiv =
      { toFun := fun p ↦ WithLp.toLp 2 ![p.A, Real.log p.B, p.g, Real.log (p.k + 1 / 2)]
        invFun := fun θ ↦
          ⟨θ 0, Real.exp (θ 1), θ 2, Real.exp (θ 3) - 1 / 2, Real.exp_pos (θ 1),
            by linarith [Real.exp_pos (θ 3)]⟩
        left_inv := gAndKUnconstrainedEquiv.left_inv
        right_inv := gAndKUnconstrainedEquiv.right_inv } :=
  rfl

/-- Forward evaluation of `ProbabilityTheory.gAndKUnconstrainedEquiv`. -/
@[simp, grind =]
lemma gAndKUnconstrainedEquiv_apply (p : GAndKParameters) :
    gAndKUnconstrainedEquiv p =
      WithLp.toLp 2 ![p.A, Real.log p.B, p.g, Real.log (p.k + 1 / 2)] :=
  rfl

/-- Inverse evaluation of `ProbabilityTheory.gAndKUnconstrainedEquiv`. -/
@[simp, grind =]
lemma gAndKUnconstrainedEquiv_symm_apply (θ : EuclideanSpace ℝ (Fin 4)) :
    gAndKUnconstrainedEquiv.symm θ =
      ⟨θ 0, Real.exp (θ 1), θ 2, Real.exp (θ 3) - 1 / 2, Real.exp_pos (θ 1),
        by linarith [Real.exp_pos (θ 3)]⟩ :=
  rfl

/-- Under `gAndKUnconstrainedEquiv`, the true parameters `(3, 1, 2, 1 / 2)` map to
$\theta_0 = (3, 0, 2, 0)$. -/
theorem gAndKUnconstrainedEquiv_trueParameters :
    gAndKUnconstrainedEquiv gAndKTrueParameters = WithLp.toLp 2 ![3, 0, 2, 0] := by
  ext i
  fin_cases i <;> simp [gAndKTrueParameters]
  norm_num

/-- At `gAndKTrueParameters`, the $g$-and-$k$ quantile function is strictly increasing on $(0, 1)$.
-/
theorem strictMonoOn_gAndKQuantile_trueParameters :
    StrictMonoOn
      (gAndKQuantile gAndKTrueParameters.A gAndKTrueParameters.B
        gAndKTrueParameters.g gAndKTrueParameters.k)
      (Set.Ioo 0 1) :=
  strictMonoOn_gAndKQuantile gAndKTrueParameters.hB (by norm_num [gAndKTrueParameters])

/-- The $4 \times 4$ shift matrix $R$ whose rows $R_d$ define the four component means
$\mu_d = \theta_0 + R_d$ of the four-mode $g$-and-$k$ Gaussian mixture prior. -/
noncomputable def gAndKPriorShiftMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2302 / 10000
    | 0, 1 => 9273 / 10000
    | 0, 2 => 13218 / 10000
    | 0, 3 => 3780 / 10000
    | 1, 0 => 885 / 10000
    | 1, 1 => 8739 / 10000
    | 1, 2 => -2305 / 10000
    | 1, 3 => -10796 / 10000
    | 2, 0 => -8671 / 10000
    | 2, 1 => 2077 / 10000
    | 2, 2 => -338 / 10000
    | 2, 3 => 4578 / 10000
    | 3, 0 => 3725 / 10000
    | 3, 1 => -10748 / 10000
    | 3, 2 => 2789 / 10000
    | 3, 3 => 5326 / 10000

/-- Unfolding formula for `ProbabilityTheory.gAndKPriorShiftMatrix`. -/
lemma gAndKPriorShiftMatrix_def :
    gAndKPriorShiftMatrix =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -2302 / 10000
        | 0, 1 => 9273 / 10000
        | 0, 2 => 13218 / 10000
        | 0, 3 => 3780 / 10000
        | 1, 0 => 885 / 10000
        | 1, 1 => 8739 / 10000
        | 1, 2 => -2305 / 10000
        | 1, 3 => -10796 / 10000
        | 2, 0 => -8671 / 10000
        | 2, 1 => 2077 / 10000
        | 2, 2 => -338 / 10000
        | 2, 3 => 4578 / 10000
        | 3, 0 => 3725 / 10000
        | 3, 1 => -10748 / 10000
        | 3, 2 => 2789 / 10000
        | 3, 3 => 5326 / 10000 :=
  rfl

/-- The $d$-th component mean $\mu_d = \theta_0 + R_d$ of the four-mode Gaussian mixture prior. -/
noncomputable def gAndKPriorMean (d : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  gAndKUnconstrainedEquiv gAndKTrueParameters + WithLp.toLp 2 (gAndKPriorShiftMatrix d)

/-- Unfolding formula for `ProbabilityTheory.gAndKPriorMean`. -/
lemma gAndKPriorMean_def (d : Fin 4) :
    gAndKPriorMean d =
      gAndKUnconstrainedEquiv gAndKTrueParameters + WithLp.toLp 2 (gAndKPriorShiftMatrix d) :=
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.gAndKPriorMean`. -/
@[simp, grind =]
lemma gAndKPriorMean_apply (d j : Fin 4) :
    gAndKPriorMean d j =
      gAndKUnconstrainedEquiv gAndKTrueParameters j + gAndKPriorShiftMatrix d j :=
  rfl

/-- Uniform weights $(1/4, 1/4, 1/4, 1/4)$ for the four-component mixture prior. -/
noncomputable def gAndKPriorWeights : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- Unfolding formula for `ProbabilityTheory.gAndKPriorWeights`. -/
lemma gAndKPriorWeights_def : gAndKPriorWeights = fun _ ↦ (1 / 4 : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gAndKPriorWeights`. -/
@[simp, grind =]
lemma gAndKPriorWeights_apply (d : Fin 4) : gAndKPriorWeights d = 1 / 4 := rfl

/-- The uniform weights `gAndKPriorWeights` form a finite probability distribution on `Fin 4`. -/
lemma isProbDist_gAndKPriorWeights : IsProbDist gAndKPriorWeights := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num, by norm_num⟩

/-- The four-component Gaussian mixture prior density
$p(\theta) = \frac{1}{4}\sum_{d=1}^{4} \mathcal{N}(\theta \mid \mu_d, I_4)$ on
$\mathbb{R}^4$. -/
noncomputable def gAndKPriorDensity : EuclideanSpace ℝ (Fin 4) → ℝ :=
  mixtureDensity gAndKPriorWeights fun d ↦
    TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
      (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Unfolding formula for `ProbabilityTheory.gAndKPriorDensity`. -/
lemma gAndKPriorDensity_def :
    gAndKPriorDensity =
      mixtureDensity gAndKPriorWeights fun d ↦
        TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
          (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.gAndKPriorDensity`. -/
@[simp, grind =]
lemma gAndKPriorDensity_apply (θ : EuclideanSpace ℝ (Fin 4)) :
    gAndKPriorDensity θ =
      ∑ d : Fin 4, (1 / 4 : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
          (1 : Matrix (Fin 4) (Fin 4) ℝ) θ :=
  rfl

/-- The four-component Gaussian mixture prior density is strictly positive at every
$\theta \in \mathbb{R}^4$. -/
theorem gAndKPriorDensity_pos (θ : EuclideanSpace ℝ (Fin 4)) : 0 < gAndKPriorDensity θ := by
  rw [gAndKPriorDensity_apply]
  refine Finset.sum_pos (fun d _ ↦ ?_) Finset.univ_nonempty
  refine mul_pos (by norm_num) ?_
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) (gAndKPriorMean d) θ

/-- The four-component Gaussian mixture prior density is measurable. -/
@[fun_prop]
theorem measurable_gAndKPriorDensity : Measurable gAndKPriorDensity := by
  have hfun : gAndKPriorDensity = fun θ ↦ ∑ d : Fin 4, (1 / 4 : ℝ) *
      TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ) θ :=
    funext gAndKPriorDensity_apply
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun d _ ↦
    measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)

/-- The four-component Gaussian mixture prior density is uniformly bounded above on
$\mathbb{R}^4$. -/
theorem exists_bound_gAndKPriorDensity : ∃ C > 0, ∀ θ, gAndKPriorDensity θ ≤ C := by
  refine ⟨(2 * Real.pi) ^ (-2 : ℝ), by positivity, fun θ ↦ ?_⟩
  rw [gAndKPriorDensity_apply]
  have hcomp (d : Fin 4) :
      TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ) θ ≤ (2 * Real.pi) ^ (-2 : ℝ) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : (1 : Matrix (Fin 4) (Fin 4) ℝ).det ^ (-(1 : ℝ) / 2) = 1 := by simp
    have hexp_le : Real.exp (-⟪θ - gAndKPriorMean d,
        (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹.toEuclideanLin (θ - gAndKPriorMean d)⟫ / 2) ≤ 1 := by
      rw [inv_one, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one,
        LinearMap.id_apply, real_inner_self_eq_norm_sq, Real.exp_le_one_iff]
      have hsq : 0 ≤ ‖θ - gAndKPriorMean d‖ ^ 2 := sq_nonneg _
      linarith
    have hcard : -(Fintype.card (Fin 4) : ℝ) / 2 = -2 := by norm_num
    rw [hdet, mul_one, hcard]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  calc
    ∑ d : Fin 4, (1 / 4 : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
          (1 : Matrix (Fin 4) (Fin 4) ℝ) θ
        ≤ ∑ _d : Fin 4, (1 / 4 : ℝ) * (2 * Real.pi) ^ (-2 : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hcomp d) (by norm_num)
    _ = (2 * Real.pi) ^ (-2 : ℝ) := by simp

/-- The four-component Gaussian mixture prior density integrates to $1$ over $\mathbb{R}^4$. -/
theorem integral_gAndKPriorDensity_eq_one : ∫ θ, gAndKPriorDensity θ = 1 := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef := Matrix.PosDef.one
  have hwith (d : Fin 4) :
      multivariateGaussian (gAndKPriorMean d) (1 : Matrix (Fin 4) (Fin 4) ℝ) =
        volume.withDensity fun θ ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
            (1 : Matrix (Fin 4) (Fin 4) ℝ) θ) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity h1 (gAndKPriorMean d)]
    simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  have hint_comp (d : Fin 4) :
      Integrable (TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ)) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (hwith d)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _))
  have hint_eq_one (d : Fin 4) :
      ∫ θ, TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ) θ = 1 := by
    have hmeas : (multivariateGaussian (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ)) Set.univ = 1 := measure_univ
    rw [hwith d, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmeas
    have hofReal : ENNReal.ofReal (∫ θ, TauCeti.Probability.multivariateGaussianPDFReal
        (gAndKPriorMean d) (1 : Matrix (Fin 4) (Fin 4) ℝ) θ) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_comp d)
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _))]
      simpa using hmeas
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _))
      zero_le_one).mp hofReal
  have hfun : gAndKPriorDensity = fun θ ↦ ∑ d : Fin 4, (1 / 4 : ℝ) *
      TauCeti.Probability.multivariateGaussianPDFReal (gAndKPriorMean d)
        (1 : Matrix (Fin 4) (Fin 4) ℝ) θ :=
    funext gAndKPriorDensity_apply
  rw [hfun, integral_finsetSum _ fun d _ ↦ (hint_comp d).const_mul (1 / 4 : ℝ)]
  simp only [integral_const_mul, hint_eq_one, mul_one]
  norm_num

/-! ### Octile summary statistics -/

/-- The four-dimensional octile summary statistic vector $S(y) = (S_A, S_B, S_g, S_k)$ from
`Fin 7 → ℝ` (representing the seven octiles $E_1, \dots, E_7$) into $\mathbb{R}^4$. -/
noncomputable def octileSummary (E : Fin 7 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![E 3, E 5 - E 1, (E 5 + E 1 - 2 * E 3) / (E 5 - E 1),
      (E 6 - E 4 + E 2 - E 0) / (E 5 - E 1)]

/-- Unfolding formula for `ProbabilityTheory.octileSummary`. -/
lemma octileSummary_def (E : Fin 7 → ℝ) :
    octileSummary E = WithLp.toLp 2
      ![E 3, E 5 - E 1, (E 5 + E 1 - 2 * E 3) / (E 5 - E 1),
        (E 6 - E 4 + E 2 - E 0) / (E 5 - E 1)] :=
  rfl

/-- Evaluation of the $0$-th (location) coordinate of `ProbabilityTheory.octileSummary`. -/
@[simp, grind =]
lemma octileSummary_zero (E : Fin 7 → ℝ) : octileSummary E 0 = E 3 :=
  rfl

/-- Evaluation of the $1$-st (scale) coordinate of `ProbabilityTheory.octileSummary`. -/
@[simp, grind =]
lemma octileSummary_one (E : Fin 7 → ℝ) : octileSummary E 1 = E 5 - E 1 :=
  rfl

/-- Evaluation of the $2$-nd (skewness) coordinate of `ProbabilityTheory.octileSummary`. -/
@[simp, grind =]
lemma octileSummary_two (E : Fin 7 → ℝ) :
    octileSummary E 2 = (E 5 + E 1 - 2 * E 3) / (E 5 - E 1) :=
  rfl

/-- Evaluation of the $3$-rd (kurtosis) coordinate of `ProbabilityTheory.octileSummary`. -/
@[simp, grind =]
lemma octileSummary_three (E : Fin 7 → ℝ) :
    octileSummary E 3 = (E 6 - E 4 + E 2 - E 0) / (E 5 - E 1) :=
  rfl

/-- Strict interquartile/inter-octile spread $E_2 < E_6$ gives strict positivity of the scale
summary $S_B = E_6 - E_2$. -/
theorem octileSummary_scale_pos {E : Fin 7 → ℝ} (hspread : E 1 < E 5) :
    0 < octileSummary E 1 :=
  sub_pos.mpr hspread

/-- For monotone octiles with strict spread $E_2 < E_6$, the skewness summary satisfies
$|S_g| \le 1$. -/
theorem abs_octileSummary_skew_le_one {E : Fin 7 → ℝ} (hE : Monotone E) (hspread : E 1 < E 5) :
    |octileSummary E 2| ≤ 1 := by
  rw [octileSummary_two, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hspread.ne')),
    abs_of_pos (sub_pos.mpr hspread)]
  have h13 : E 1 ≤ E 3 := hE (by decide)
  have h35 : E 3 ≤ E 5 := hE (by decide)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For monotone octiles with strict spread $E_2 < E_6$, the kurtosis summary satisfies
$S_k \ge 0$. -/
theorem octileSummary_kurtosis_nonneg {E : Fin 7 → ℝ} (hE : Monotone E) (hspread : E 1 < E 5) :
    0 ≤ octileSummary E 3 := by
  rw [octileSummary_three]
  have h02 : E 0 ≤ E 2 := hE (by decide)
  have h46 : E 4 ≤ E 6 := hE (by decide)
  exact div_nonneg (by linarith) (sub_nonneg.mpr hspread.le)

/-- When the octiles are symmetric around the median ($E_6 - E_4 = E_4 - E_2$), the skewness
summary vanishes ($S_g = 0$). -/
theorem octileSummary_skew_eq_zero_of_symm {E : Fin 7 → ℝ} (h : E 5 - E 3 = E 3 - E 1) :
    octileSummary E 2 = 0 := by
  rw [octileSummary_two, show E 5 + E 1 - 2 * E 3 = 0 by linarith, zero_div]

/-- Affine equivariance and invariance of `ProbabilityTheory.octileSummary` under strictly
increasing affine rescaling $y \mapsto a + b y$ ($b > 0$): $S_A$ transforms as $a + b S_A$,
$S_B$ scales as $b S_B$, and $S_g, S_k$ are invariant. -/
theorem octileSummary_affine (E : Fin 7 → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    octileSummary (fun j ↦ a + b * E j) =
      WithLp.toLp 2 ![a + b * octileSummary E 0, b * octileSummary E 1,
        octileSummary E 2, octileSummary E 3] := by
  ext i
  fin_cases i
  · simp
  · simp; ring
  · change octileSummary (fun j ↦ a + b * E j) 2 = octileSummary E 2
    simp only [octileSummary_two]
    have hnum : (a + b * E 5) + (a + b * E 1) - 2 * (a + b * E 3) =
        b * (E 5 + E 1 - 2 * E 3) := by ring
    have hden : (a + b * E 5) - (a + b * E 1) = b * (E 5 - E 1) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hb.ne']
  · change octileSummary (fun j ↦ a + b * E j) 3 = octileSummary E 3
    simp only [octileSummary_three]
    have hnum : (a + b * E 6) - (a + b * E 4) + (a + b * E 2) - (a + b * E 0) =
        b * (E 6 - E 4 + E 2 - E 0) := by ring
    have hden : (a + b * E 5) - (a + b * E 1) = b * (E 5 - E 1) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hb.ne']

/-- Population octiles $(Q(1/8), \dots, Q(7/8))$ of the univariate $g$-and-$k$ distribution. -/
noncomputable def gAndKPopulationOctiles (A B g k : ℝ) (j : Fin 7) : ℝ :=
  gAndKQuantile A B g k (((j : ℕ) + 1 : ℝ) / 8)

/-- Unfolding formula for `ProbabilityTheory.gAndKPopulationOctiles`. -/
lemma gAndKPopulationOctiles_def (A B g k : ℝ) :
    gAndKPopulationOctiles A B g k =
      fun j : Fin 7 ↦ gAndKQuantile A B g k (((j : ℕ) + 1 : ℝ) / 8) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.gAndKPopulationOctiles`. -/
@[simp, grind =]
lemma gAndKPopulationOctiles_apply (A B g k : ℝ) (j : Fin 7) :
    gAndKPopulationOctiles A B g k j = gAndKQuantile A B g k (((j : ℕ) + 1 : ℝ) / 8) :=
  rfl

private lemma octile_level_mem_Ioo (j : Fin 7) : (((j : ℕ) + 1 : ℝ) / 8) ∈ Set.Ioo 0 1 := by
  refine ⟨by positivity, ?_⟩
  have hj : (j : ℝ) + 1 < 8 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  linarith

/-- For $B > 0$ and $k \ge 0$, the population octiles of the $g$-and-$k$ distribution are strictly
increasing. -/
theorem strictMono_gAndKPopulationOctiles {A B g k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    StrictMono (gAndKPopulationOctiles A B g k) := by
  intro i j hij
  have hlt : (((i : ℕ) + 1 : ℝ) / 8) < (((j : ℕ) + 1 : ℝ) / 8) := by
    have : (i : ℝ) < j := Nat.cast_lt.mpr hij
    linarith
  exact strictMonoOn_gAndKQuantile hB hk (octile_level_mem_Ioo i) (octile_level_mem_Ioo j) hlt

/-- For $B > 0$ and $k \ge 0$, the scale octile summary of the $g$-and-$k$ population octiles is
strictly positive. -/
theorem octileSummary_gAndKPopulationOctiles_scale_pos {A B g k : ℝ} (hB : 0 < B) (hk : 0 ≤ k) :
    0 < octileSummary (gAndKPopulationOctiles A B g k) 1 :=
  octileSummary_scale_pos (strictMono_gAndKPopulationOctiles hB hk (by decide : (1 : Fin 7) < 5))

/-- For $B > 0$ and $k \ge 0$, the skewness octile summary of the $g$-and-$k$ population octiles
has absolute value at most $1$. -/
theorem abs_octileSummary_gAndKPopulationOctiles_skew_le_one {A B g k : ℝ}
    (hB : 0 < B) (hk : 0 ≤ k) :
    |octileSummary (gAndKPopulationOctiles A B g k) 2| ≤ 1 :=
  abs_octileSummary_skew_le_one (strictMono_gAndKPopulationOctiles hB hk).monotone
    (strictMono_gAndKPopulationOctiles hB hk (by decide : (1 : Fin 7) < 5))

/-- For $B > 0$ and $k \ge 0$, the kurtosis octile summary of the $g$-and-$k$ population octiles
is nonnegative. -/
theorem octileSummary_gAndKPopulationOctiles_kurtosis_nonneg {A B g k : ℝ}
    (hB : 0 < B) (hk : 0 ≤ k) :
    0 ≤ octileSummary (gAndKPopulationOctiles A B g k) 3 :=
  octileSummary_kurtosis_nonneg (strictMono_gAndKPopulationOctiles hB hk).monotone
    (strictMono_gAndKPopulationOctiles hB hk (by decide : (1 : Fin 7) < 5))

/-- In the symmetric case $g = 0$, the skewness octile summary of the $g$-and-$k$ population
octiles vanishes. -/
theorem octileSummary_gAndKPopulationOctiles_zero_skew (A B k : ℝ) :
    octileSummary (gAndKPopulationOctiles A B 0 k) 2 = 0 := by
  apply octileSummary_skew_eq_zero_of_symm
  have hz3 : stdNormalQuantile (1 / 2 : ℝ) = 0 := by
    have h := stdNormalQuantile_one_sub (u := (1 / 2 : ℝ)) (by norm_num)
    rw [stdNormalQuantile_apply]
    norm_num at h
    linarith
  have hz15 : stdNormalQuantile (3 / 4 : ℝ) = -stdNormalQuantile (1 / 4 : ℝ) := by
    have h := stdNormalQuantile_one_sub (u := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have h5 : gAndKPopulationOctiles A B 0 k 5 =
      A - B * (1 + stdNormalQuantile (1 / 4 : ℝ) ^ 2) ^ k * stdNormalQuantile (1 / 4 : ℝ) := by
    rw [gAndKPopulationOctiles_apply, show (((5 : Fin 7) : ℕ) + 1 : ℝ) / 8 = 3 / 4 by norm_num,
      gAndKQuantile_apply, gAndKTransform_apply, hz15]
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, zero_div, mul_zero, add_zero, mul_one,
      neg_sq]
    ring
  have h1 : gAndKPopulationOctiles A B 0 k 1 =
      A + B * (1 + stdNormalQuantile (1 / 4 : ℝ) ^ 2) ^ k * stdNormalQuantile (1 / 4 : ℝ) := by
    rw [gAndKPopulationOctiles_apply, show (((1 : Fin 7) : ℕ) + 1 : ℝ) / 8 = 1 / 4 by norm_num,
      gAndKQuantile_apply, gAndKTransform_apply]
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, zero_div, mul_zero, add_zero, mul_one]
  have h3 : gAndKPopulationOctiles A B 0 k 3 = A := by
    rw [gAndKPopulationOctiles_apply, show (((3 : Fin 7) : ℕ) + 1 : ℝ) / 8 = 1 / 2 by norm_num,
      gAndKQuantile_apply, gAndKTransform_apply, hz3]
    simp
  linarith

end Papers.arxiv_2112_00420
