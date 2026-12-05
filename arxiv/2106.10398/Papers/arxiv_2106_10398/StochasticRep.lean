module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2106_10398.Basic
public import Papers.arxiv_2106_10398.MomentsMGF
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Stochastic Representation and Tail Rates of the Bimodal Gumbel Model

This module formalizes Subsections 3.2 and 3.3 of `arXiv:2106.10398v1` ("On the bimodal Gumbel
model with application to environmental data" by Cira E. G. Otiniano, Roberto Vila, Pedro C. Brom,
and Marcelo Bourguignon), covering weighted Gumbel expressions, the stochastic representation
proposition and its errata, a repaired two-component mixture representation, and Klugman tail
rate comparisons.

## Main declarations

* `Papers.arxiv_2106_10398.weightedGumbelCDFExpr`: weighted Gumbel expression
  `\eqref{cdf-weighted}`.
* `Papers.arxiv_2106_10398.weightedGumbelCDFExpr_eq_expectation_ratio`: identity with the
  ratio of truncated and full Gumbel moments.
* `Papers.arxiv_2106_10398.weightedGumbelSqMeasure`: genuine probability measure for the `k = 2`
  weighted Gumbel law.
* `Papers.arxiv_2106_10398.weightedGumbelCDFExpr_one_lt_zero`,
  `Papers.arxiv_2106_10398.one_lt_weightedGumbelCDFExpr_one`: counterexamples refuting `k = 1`
  as a CDF.
* `Papers.arxiv_2106_10398.repWeight₁`, `repWeight₂`, `repWeight₃`,
  `Papers.arxiv_2106_10398.cdf_bgMeasure_eq_weighted_comb`: algebraic CDF decomposition.
* `Papers.arxiv_2106_10398.printedStochasticT`,
  `Papers.arxiv_2106_10398.not_hasLaw_mul_printedStochasticT`: refutation of the printed
  stochastic representation.
* `Papers.arxiv_2106_10398.bgQuadTiltedMeasure`, `bgMixtureWeights`,
  `Papers.arxiv_2106_10398.bgMeasure_eq_finiteMixtureMeasure`,
  `Papers.arxiv_2106_10398.hasLaw_bgMeasure_of_finiteMixture`: repaired 2-component mixture
  representation.
* `Papers.arxiv_2106_10398.klugmanRate`, `tendsto_neg_deriv_log_bgPDFReal`, and tail rate
  limits for inverse-gamma, log-normal, generalized Pareto, exponential, Gaussian, and
  quadratic-tilted Weibull and Gamma densities.

## Source correspondence

* Subsection 3.2 (`\eqref{cdf-weighted}`, lines 431–440): `weightedGumbelCDFExpr`,
  `weightedGumbelCDFExpr_eq_expectation_ratio`, `weightedGumbelCDFExpr_zero`,
  `weightedGumbelSqMeasure`, `isProbabilityMeasure_weightedGumbelSqMeasure`,
  `cdf_weightedGumbelSqMeasure_eq`.
* Subsection 3.2 (`\eqref{claim-stochastic-rep}`, lines 442–543): `repWeight₁`, `repWeight₂`,
  `repWeight₃`, `repWeight_sum_eq_one`, `cdf_bgMeasure_eq_weighted_comb`,
  `bgQuadTiltedMeasure`, `bgMixtureWeights`, `bgMeasure_eq_finiteMixtureMeasure`,
  `cdf_bgMeasure_eq_two_mixture`, `hasLaw_bgMeasure_of_finiteMixture`.
* Subsection 3.3 (lines 553–593): `klugmanRate`, `tendsto_neg_deriv_log_bgPDFReal`,
  `tendsto_neg_deriv_log_inverseGammaPDFReal`, `tendsto_neg_deriv_log_logNormalPDFReal`,
  `tendsto_neg_deriv_log_generalizedParetoPDFReal`, `tendsto_neg_deriv_log_exponentialPDFReal`,
  `tendsto_neg_deriv_log_gaussianPDFReal`, `tendsto_neg_deriv_log_quadTilted_weibullPDFReal_lt_one`,
  `tendsto_neg_deriv_log_quadTilted_weibullPDFReal_one`,
  `tendsto_neg_deriv_log_quadTilted_weibullPDFReal_gt_one`,
  `tendsto_neg_deriv_log_quadTilted_gammaPDFReal`.

## Formalization Notes

* Subsection 3.2 (`\eqref{cdf-weighted}`, lines 431–440): `F_{Y_1}` is not a valid CDF because
  `y` changes sign on `ℝ`; at `(μ, σ, x) = (0, 1, 0)` the formula is negative
  (`weightedGumbelCDFExpr_one_lt_zero`) and at `(-1, 1, 0)` it exceeds `1`
  (`one_lt_weightedGumbelCDFExpr_one`), so no probability measure has CDF
  `weightedGumbelCDFExpr 1 μ σ` whenever `μ + σγ ≠ 0` (and for `μ + σγ = 0` the denominator
  vanishes).
* Subsection 3.2 (`\eqref{claim-stochastic-rep}`, lines 452–466): the printed variable
  `T = ∑ k ∈ {1,2,3}, (1/k) Y_{k-1} δ_{W,k} δ_{W,l}` contains an unbound index `l` and equals `0`
  whenever `W ≠ l`, so `P(W * T = 0) ≥ 1 - p_l > 0`, whereas `bgMeasure μ σ δ {0} = 0`.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_10398

/-! ### Weighted Gumbel CDF expression and Gumbel moments -/

/-- The weighted Gumbel CDF expression of order `k`, defined as the binomial ratio of incomplete
logarithmic-exponential moments. -/
@[expose] def weightedGumbelCDFExpr (k : ℕ) (μ σ x : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i *
        incompleteLogExpMoment i (Real.exp (-((x - μ) / σ))) ⊤) /
    (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * incompleteLogExpMoment i 0 ⊤)

/-- Unfolding lemma for `weightedGumbelCDFExpr`. -/
theorem weightedGumbelCDFExpr_def (k : ℕ) (μ σ x : ℝ) :
    weightedGumbelCDFExpr k μ σ x =
      (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i *
            incompleteLogExpMoment i (Real.exp (-((x - μ) / σ))) ⊤) /
        (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * incompleteLogExpMoment i 0 ⊤) := rfl

private lemma gumbel_pow_mul_exp_neg_eq (k : ℕ) (μ σ v : ℝ) :
    (μ - σ * Real.log v) ^ k * Real.exp (-v) =
      ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * (-1 : ℝ) ^ i) *
          ((Real.log v) ^ i * Real.exp (-v)) := by
  have hpow := add_pow (-σ * Real.log v) μ k
  rw [show -σ * Real.log v + μ = μ - σ * Real.log v by ring] at hpow
  rw [hpow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, show (-σ) ^ i = σ ^ i * (-1 : ℝ) ^ i by rw [← mul_pow]; congr 1; ring]
  ring

/-- Every natural power `y ↦ y ^ k` is integrable under `gumbelMeasure μ σ`. -/
theorem integrable_pow_gumbelMeasure (k : ℕ) (μ σ : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ k) (TauCeti.Probability.gumbelMeasure μ σ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [TauCeti.Probability.gumbelMeasure_of_nonpos hσ]
  · rw [TauCeti.Probability.gumbelMeasure_of_pos hσ μ]
    have hmap := integrable_map_measure (μ := expMeasure 1)
      (f := fun e : ℝ ↦ μ - σ * Real.log e) (g := fun y : ℝ ↦ y ^ k)
      (by fun_prop) (by fun_prop)
    refine hmap.2 ?_
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos]
    have hsum : IntegrableOn
        (fun v : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * μ ^ (k - i) * σ ^ i * (-1 : ℝ) ^ i) *
            ((Real.log v) ^ i * Real.exp (-v))) (Ioi 0) :=
      integrable_finsetSum _ fun i _ ↦
        (integrableOn_log_pow_mul_exp_neg_Ioi i le_rfl).const_mul _
    refine hsum.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, smul_eq_mul, one_mul]
    rw [mul_comm, gumbel_pow_mul_exp_neg_eq]

/-- Expectation-ratio identity for `weightedGumbelCDFExpr`: `weightedGumbelCDFExpr k μ σ x`
equals `(∫ y in Iic x, y ^ k * gumbelPDFReal μ σ y) / ∫ y, y ^ k ∂gumbelMeasure μ σ`. -/
theorem weightedGumbelCDFExpr_eq_expectation_ratio (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    weightedGumbelCDFExpr k μ σ x =
      (∫ y in Set.Iic x, y ^ k * TauCeti.Probability.gumbelPDFReal μ σ y) /
        ∫ y, y ^ k ∂TauCeti.Probability.gumbelMeasure μ σ := by
  rw [weightedGumbelCDFExpr_def, setIntegral_Iic_pow_mul_gumbelPDFReal k hσ μ x,
    integral_pow_gumbelMeasure hσ μ k]

/-- At `k = 0`, `weightedGumbelCDFExpr 0 μ σ x` reduces to the standard Gumbel CDF. -/
theorem weightedGumbelCDFExpr_zero {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    weightedGumbelCDFExpr 0 μ σ x = cdf (TauCeti.Probability.gumbelMeasure μ σ) x := by
  rw [weightedGumbelCDFExpr_def, TauCeti.Probability.cdf_gumbelMeasure_eq hσ]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    tsub_zero, pow_zero, one_mul, mul_one,
    incompleteLogExpMoment_zero_top (Real.exp_pos _).le,
    incompleteLogExpMoment_zero_top le_rfl, neg_zero, Real.exp_zero, div_one]

/-- Second moment of the Gumbel law `E[Y^2] = σ^2 π^2 / 6 + (μ + σ γ)^2`. -/
theorem integral_sq_gumbelMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ =
      σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have hvar := variance_eq_sub (TauCeti.Probability.memLp_id_gumbelMeasure μ σ 2)
  have hmean := TauCeti.Probability.integral_id_gumbelMeasure hσ μ
  rw [TauCeti.Probability.variance_id_gumbelMeasure hσ μ] at hvar
  change (TauCeti.Probability.gumbelMeasure μ σ)[id] = _ at hmean
  rw [hmean] at hvar
  have h1 : (∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ) =
      ∫ y, ((id : ℝ → ℝ) ^ 2) y ∂TauCeti.Probability.gumbelMeasure μ σ := rfl
  linarith

/-- For `0 < σ`, the second moment `E[Y^2]` of a Gumbel law is strictly positive. -/
theorem integral_sq_gumbelMeasure_pos {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    0 < ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ := by
  rw [integral_sq_gumbelMeasure hσ μ]
  have h1 : 0 < σ ^ 2 * (Real.pi ^ 2 / 6) := by positivity
  linarith [sq_nonneg (μ + σ * Real.eulerMascheroniConstant)]

/-- Genuine probability measure for the `k = 2` weighted Gumbel distribution `Y_2`. -/
@[expose] def weightedGumbelSqMeasure (μ σ : ℝ) : Measure ℝ :=
  (TauCeti.Probability.gumbelMeasure μ σ).withDensity
    (fun y ↦ ENNReal.ofReal (y ^ 2 / ∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ))

/-- Unfolding lemma for `weightedGumbelSqMeasure`. -/
theorem weightedGumbelSqMeasure_def (μ σ : ℝ) :
    weightedGumbelSqMeasure μ σ =
      (TauCeti.Probability.gumbelMeasure μ σ).withDensity
        (fun y ↦ ENNReal.ofReal
          (y ^ 2 / ∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ)) := rfl

/-- For `0 < σ`, `weightedGumbelSqMeasure μ σ` is a probability measure. -/
theorem isProbabilityMeasure_weightedGumbelSqMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    IsProbabilityMeasure (weightedGumbelSqMeasure μ σ) := by
  constructor
  rw [weightedGumbelSqMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpos := integral_sq_gumbelMeasure_pos hσ μ
  have hint := (integrable_pow_gumbelMeasure 2 μ σ).div_const
    (∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ)
  have hnn : ∀ᵐ y ∂TauCeti.Probability.gumbelMeasure μ σ,
      0 ≤ y ^ 2 / ∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ :=
    ae_of_all _ fun y ↦ div_nonneg (sq_nonneg y) hpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, div_self hpos.ne',
    ENNReal.ofReal_one]

/-- Every singleton has zero `weightedGumbelSqMeasure`. -/
instance instNullSingletonClassWeightedGumbelSqMeasure (μ σ : ℝ) :
    NullSingletonClass (weightedGumbelSqMeasure μ σ) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous _ _
    (by rw [TauCeti.Probability.gumbelMeasure_eq_withDensity]; exact measure_singleton x)⟩

/-- For `0 < σ`, the CDF of `weightedGumbelSqMeasure μ σ` equals `weightedGumbelCDFExpr 2 μ σ`. -/
theorem cdf_weightedGumbelSqMeasure_eq {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    cdf (weightedGumbelSqMeasure μ σ) x = weightedGumbelCDFExpr 2 μ σ x := by
  let _ := isProbabilityMeasure_weightedGumbelSqMeasure hσ μ
  have hpos := integral_sq_gumbelMeasure_pos hσ μ
  have hint : IntegrableOn
      (fun y : ℝ ↦ y ^ 2 / ∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ)
      (Set.Iic x) (TauCeti.Probability.gumbelMeasure μ σ) :=
    ((integrable_pow_gumbelMeasure 2 μ σ).div_const _).integrableOn
  have hnn : ∀ᵐ y ∂(TauCeti.Probability.gumbelMeasure μ σ).restrict (Set.Iic x),
      0 ≤ y ^ 2 / ∫ z : ℝ, z ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ :=
    ae_of_all _ fun y ↦ div_nonneg (sq_nonneg y) hpos.le
  rw [cdf_eq_real, measureReal_def, weightedGumbelSqMeasure_def,
    withDensity_apply _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ div_nonneg (sq_nonneg y)
      hpos.le),
    integral_div, ← integral_indicator measurableSet_Iic,
    TauCeti.Probability.integral_gumbelMeasure_eq μ σ,
    weightedGumbelCDFExpr_eq_expectation_ratio 2 hσ μ x]
  congr 1
  rw [← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Set.Iic x
  · simp [hy, smul_eq_mul, mul_comm]
  · simp [hy]

/-! ### Erratum 2a: `weightedGumbelCDFExpr 1` is not a CDF -/

private lemma integrable_id_mul_gumbelPDFReal (μ σ : ℝ) :
    Integrable (fun y : ℝ ↦ y * TauCeti.Probability.gumbelPDFReal μ σ y) := by
  have h := (TauCeti.Probability.integrable_gumbelMeasure_iff μ σ).1
    (by simpa only [pow_one] using integrable_pow_gumbelMeasure 1 μ σ)
  exact h.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_Iic_zero_id_mul_gumbelPDFReal_neg {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ y in Set.Iic (0 : ℝ), y * TauCeti.Probability.gumbelPDFReal μ σ y < 0 := by
  have hneg_int : IntegrableOn (fun y : ℝ ↦ -(y * TauCeti.Probability.gumbelPDFReal μ σ y))
      (Set.Iic 0) :=
    (integrable_id_mul_gumbelPDFReal μ σ).neg.integrableOn
  have hnonneg : ∀ᵐ y ∂volume.restrict (Set.Iic (0 : ℝ)),
      0 ≤ -(y * TauCeti.Probability.gumbelPDFReal μ σ y) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    nlinarith [show y ≤ 0 from hy, TauCeti.Probability.gumbelPDFReal_nonneg μ σ y]
  have hpos : 0 < ∫ y in Set.Iic (0 : ℝ), -(y * TauCeti.Probability.gumbelPDFReal μ σ y) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hneg_int]
    refine lt_of_lt_of_le (by simp) (measure_mono (s := Set.Iio (0 : ℝ)) fun y hy ↦ ?_)
    refine ⟨?_, hy.le⟩
    simp only [Function.mem_support, neg_ne_zero, mul_ne_zero_iff]
    exact ⟨hy.ne, (TauCeti.Probability.gumbelPDFReal_pos hσ μ y).ne'⟩
  rw [integral_neg] at hpos; linarith

private lemma integral_Ioi_zero_id_mul_gumbelPDFReal_pos {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    0 < ∫ y in Set.Ioi (0 : ℝ), y * TauCeti.Probability.gumbelPDFReal μ σ y := by
  have hnonneg : ∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ y * TauCeti.Probability.gumbelPDFReal μ σ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg hy.le (TauCeti.Probability.gumbelPDFReal_nonneg μ σ y)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (integrable_id_mul_gumbelPDFReal μ σ).integrableOn]
  refine lt_of_lt_of_le (by simp) (measure_mono (s := Set.Ioi (0 : ℝ)) fun y hy ↦ ⟨?_, hy⟩)
  simp only [Function.mem_support, mul_ne_zero_iff]
  exact ⟨hy.ne', (TauCeti.Probability.gumbelPDFReal_pos hσ μ y).ne'⟩

private lemma integral_Iic_zero_id_mul_gumbelPDFReal_lt_mean {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ y in Set.Iic (0 : ℝ), y * TauCeti.Probability.gumbelPDFReal μ σ y <
      ∫ y : ℝ, y ∂TauCeti.Probability.gumbelMeasure μ σ := by
  have hsplit : (∫ y in Set.Iic (0 : ℝ), y * TauCeti.Probability.gumbelPDFReal μ σ y) +
      (∫ y in Set.Ioi (0 : ℝ), y * TauCeti.Probability.gumbelPDFReal μ σ y) =
      ∫ y : ℝ, y * TauCeti.Probability.gumbelPDFReal μ σ y := by
    rw [← compl_Iic]
    exact integral_add_compl measurableSet_Iic (integrable_id_mul_gumbelPDFReal μ σ)
  have hmean : ∫ y : ℝ, y * TauCeti.Probability.gumbelPDFReal μ σ y =
      ∫ y : ℝ, y ∂TauCeti.Probability.gumbelMeasure μ σ := by
    rw [TauCeti.Probability.integral_gumbelMeasure_eq μ σ]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
  linarith [integral_Ioi_zero_id_mul_gumbelPDFReal_pos hσ μ]

/-- Sign violation for `weightedGumbelCDFExpr 1`: whenever `0 < σ` and `0 < μ + σ * γ`,
`weightedGumbelCDFExpr 1 μ σ 0 < 0`. -/
theorem weightedGumbelCDFExpr_one_lt_zero_of_pos_mean {μ σ : ℝ} (hσ : 0 < σ)
    (hmean : 0 < μ + σ * Real.eulerMascheroniConstant) :
    weightedGumbelCDFExpr 1 μ σ 0 < 0 := by
  rw [weightedGumbelCDFExpr_eq_expectation_ratio 1 hσ μ 0]
  have hnum : ∫ y in Set.Iic (0 : ℝ), y ^ 1 * TauCeti.Probability.gumbelPDFReal μ σ y < 0 := by
    simpa only [pow_one] using integral_Iic_zero_id_mul_gumbelPDFReal_neg hσ μ
  have hden : 0 < ∫ y : ℝ, y ^ 1 ∂TauCeti.Probability.gumbelMeasure μ σ := by
    simpa only [pow_one, TauCeti.Probability.integral_id_gumbelMeasure hσ μ] using hmean
  exact div_neg_of_neg_of_pos hnum hden

/-- Upper-bound violation for `weightedGumbelCDFExpr 1`: whenever `0 < σ` and `μ + σ * γ < 0`,
`1 < weightedGumbelCDFExpr 1 μ σ 0`. -/
theorem one_lt_weightedGumbelCDFExpr_one_of_neg_mean {μ σ : ℝ} (hσ : 0 < σ)
    (hmean : μ + σ * Real.eulerMascheroniConstant < 0) :
    1 < weightedGumbelCDFExpr 1 μ σ 0 := by
  rw [weightedGumbelCDFExpr_eq_expectation_ratio 1 hσ μ 0]
  have hden : ∫ y : ℝ, y ^ 1 ∂TauCeti.Probability.gumbelMeasure μ σ < 0 := by
    simpa only [pow_one, TauCeti.Probability.integral_id_gumbelMeasure hσ μ] using hmean
  have hnum_lt : ∫ y in Set.Iic (0 : ℝ), y ^ 1 * TauCeti.Probability.gumbelPDFReal μ σ y <
      ∫ y : ℝ, y ^ 1 ∂TauCeti.Probability.gumbelMeasure μ σ := by
    simpa only [pow_one] using integral_Iic_zero_id_mul_gumbelPDFReal_lt_mean hσ μ
  rwa [one_lt_div_of_neg hden]

/-- Concrete negative witness for `F_{Y_1}`: at `(μ, σ, x) = (0, 1, 0)`,
`weightedGumbelCDFExpr 1 0 1 0 < 0`. -/
theorem weightedGumbelCDFExpr_one_lt_zero : weightedGumbelCDFExpr 1 0 1 0 < 0 :=
  weightedGumbelCDFExpr_one_lt_zero_of_pos_mean zero_lt_one
    (by linarith [Real.one_half_lt_eulerMascheroniConstant])

/-- Concrete `> 1` witness for `F_{Y_1}`: at `(μ, σ, x) = (-1, 1, 0)`,
`1 < weightedGumbelCDFExpr 1 (-1) 1 0`. -/
theorem one_lt_weightedGumbelCDFExpr_one : 1 < weightedGumbelCDFExpr 1 (-1) 1 0 :=
  one_lt_weightedGumbelCDFExpr_one_of_neg_mean zero_lt_one
    (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])

/-- Consequently, `weightedGumbelCDFExpr 1 0 1` cannot be the CDF of any probability measure. -/
theorem not_exists_probMeasure_cdf_eq_weightedGumbelCDFExpr_one :
    ¬ ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ∀ x, cdf P x = weightedGumbelCDFExpr 1 0 1 x := by
  rintro ⟨P, _, hcdf⟩; linarith [cdf_nonneg P 0, hcdf 0, weightedGumbelCDFExpr_one_lt_zero]

/-- More generally, whenever `0 < σ` and `μ + σ * γ ≠ 0`, `weightedGumbelCDFExpr 1 μ σ` cannot
be the CDF of any probability measure. -/
theorem not_exists_probMeasure_cdf_eq_weightedGumbelCDFExpr_one_of_ne {μ σ : ℝ} (hσ : 0 < σ)
    (hne : μ + σ * Real.eulerMascheroniConstant ≠ 0) :
    ¬ ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ∀ x, cdf P x = weightedGumbelCDFExpr 1 μ σ x := by
  rintro ⟨P, _, hcdf⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [cdf_le_one P 0, hcdf 0, one_lt_weightedGumbelCDFExpr_one_of_neg_mean hσ hlt]
  · linarith [cdf_nonneg P 0, hcdf 0, weightedGumbelCDFExpr_one_lt_zero_of_pos_mean hσ hgt]

/-! ### Signed algebraic weights and CDF decomposition (`\eqref{claim-stochastic-rep}`) -/

/-- First weight `p₁ = 2 / Z_δ` in the algebraic decomposition of `F_BG`. -/
@[expose] def repWeight₁ (μ σ δ : ℝ) : ℝ := 2 / partitionZ μ σ δ

/-- Second weight `p₂ = -2(μ + σγ)δ / Z_δ` in the algebraic decomposition of `F_BG`. -/
@[expose] def repWeight₂ (μ σ δ : ℝ) : ℝ :=
  -(2 * (μ + σ * Real.eulerMascheroniConstant) * δ) / partitionZ μ σ δ

/-- Third weight `p₃ = [σ^2 π^2 / 6 + (μ + σγ)^2] δ^2 / Z_δ` in the algebraic decomposition of
`F_BG`. -/
@[expose] def repWeight₃ (μ σ δ : ℝ) : ℝ :=
  (σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2) * δ ^ 2 /
    partitionZ μ σ δ

/-- Unfolding lemma for `repWeight₁`. -/
theorem repWeight₁_def (μ σ δ : ℝ) : repWeight₁ μ σ δ = 2 / partitionZ μ σ δ := rfl

/-- Unfolding lemma for `repWeight₂`. -/
theorem repWeight₂_def (μ σ δ : ℝ) :
    repWeight₂ μ σ δ = -(2 * (μ + σ * Real.eulerMascheroniConstant) * δ) / partitionZ μ σ δ :=
  rfl

/-- Unfolding lemma for `repWeight₃`. -/
theorem repWeight₃_def (μ σ δ : ℝ) :
    repWeight₃ μ σ δ =
      (σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2) * δ ^ 2 /
        partitionZ μ σ δ := rfl

/-- The three weights `p₁`, `p₂`, `p₃` always sum to `1`. -/
theorem repWeight_sum_eq_one (μ σ δ : ℝ) :
    repWeight₁ μ σ δ + repWeight₂ μ σ δ + repWeight₃ μ σ δ = 1 := by
  have hZ : partitionZ μ σ δ ≠ 0 := (partitionZ_pos μ σ δ).ne'
  rw [repWeight₁_def, repWeight₂_def, repWeight₃_def]
  have hnum :
      2 + -(2 * (μ + σ * Real.eulerMascheroniConstant) * δ) +
          (σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2) * δ ^ 2 =
        partitionZ μ σ δ := by rw [partitionZ_def]; ring
  rw [← add_div, ← add_div, hnum, div_self hZ]

/-- Under `0 < σ` and `[(0 < δ ∧ μ + σγ < 0) ∨ (δ < 0 ∧ 0 < μ + σγ)]`, all three weights
`p₁`, `p₂`, `p₃` are strictly positive. -/
theorem repWeight_pos {μ σ δ : ℝ} (hσ : 0 < σ)
    (hsign : (0 < δ ∧ μ + σ * Real.eulerMascheroniConstant < 0) ∨
      (δ < 0 ∧ 0 < μ + σ * Real.eulerMascheroniConstant)) :
    0 < repWeight₁ μ σ δ ∧ 0 < repWeight₂ μ σ δ ∧ 0 < repWeight₃ μ σ δ := by
  have hZ : 0 < partitionZ μ σ δ := partitionZ_pos μ σ δ
  have hδ : δ ≠ 0 := by rcases hsign with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hp1 : 0 < repWeight₁ μ σ δ := div_pos zero_lt_two hZ
  have hp2 : 0 < repWeight₂ μ σ δ := by
    rw [repWeight₂_def]; refine div_pos ?_ hZ
    rcases hsign with ⟨hδp, hm⟩ | ⟨hδn, hm⟩ <;> nlinarith
  have hp3 : 0 < repWeight₃ μ σ δ := by
    rw [repWeight₃_def]; refine div_pos ?_ hZ
    have hpi : 0 < σ ^ 2 * (Real.pi ^ 2 / 6) := by positivity
    exact mul_pos (by linarith [sq_nonneg (μ + σ * Real.eulerMascheroniConstant)])
      (sq_pos_of_ne_zero hδ)
  exact ⟨hp1, hp2, hp3⟩

private lemma cdf_bgMeasure_split_Iic {μ σ δ x : ℝ} (hσ : 0 < σ) :
    cdf (bgMeasure μ σ δ) x = (partitionZ μ σ δ)⁻¹ *
      (2 * (∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y) -
       2 * δ * (∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y) +
       δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  have hcdf_int : cdf (bgMeasure μ σ δ) x = ∫ y in Set.Iic x, bgPDFReal μ σ δ y := by
    rw [cdf_eq_real, measureReal_def, bgMeasure_def, withDensity_apply _ measurableSet_Iic]
    have hof : ∫⁻ y in Set.Iic x, bgPDF μ σ δ y =
        ENNReal.ofReal (∫ y in Set.Iic x, bgPDFReal μ σ δ y) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_bgPDFReal μ σ δ).integrableOn
        (ae_of_all _ (bgPDFReal_nonneg μ σ δ))]; rfl
    rw [hof, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun y _ ↦ bgPDFReal_nonneg μ σ δ y)]
  have h0_int : IntegrableOn (fun y : ℝ ↦ TauCeti.Probability.gumbelPDFReal μ σ y) (Set.Iic x) :=
    (TauCeti.Probability.integrable_gumbelPDFReal μ σ).integrableOn
  have h1_int : IntegrableOn
      (fun y : ℝ ↦ y * TauCeti.Probability.gumbelPDFReal μ σ y) (Set.Iic x) :=
    (integrable_id_mul_gumbelPDFReal μ σ).integrableOn
  have h2_int : IntegrableOn
      (fun y : ℝ ↦ y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) (Set.Iic x) := by
    have h := (TauCeti.Probability.integrable_gumbelMeasure_iff μ σ).1
      (integrable_pow_gumbelMeasure 2 μ σ)
    exact (h.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])).integrableOn
  have heq : EqOn (bgPDFReal μ σ δ) (fun y ↦ (partitionZ μ σ δ)⁻¹ *
      ((2 * TauCeti.Probability.gumbelPDFReal μ σ y -
        (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y)) +
        δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y))) (Set.Iic x) := by
    intro y _; rw [bgPDFReal_of_pos hσ]; ring
  have hadd := integral_add ((h0_int.const_mul 2).sub (h1_int.const_mul (2 * δ)))
    (h2_int.const_mul (δ ^ 2))
  have hsub := integral_sub (h0_int.const_mul 2) (h1_int.const_mul (2 * δ))
  have hc0 : ∫ y in Set.Iic x, 2 * TauCeti.Probability.gumbelPDFReal μ σ y =
      2 * ∫ y in Set.Iic x, TauCeti.Probability.gumbelPDFReal μ σ y := integral_const_mul _ _
  have hc1 : ∫ y in Set.Iic x, (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y) =
      (2 * δ) * ∫ y in Set.Iic x, y * TauCeti.Probability.gumbelPDFReal μ σ y :=
    integral_const_mul _ _
  have hc2 : ∫ y in Set.Iic x, δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) =
      δ ^ 2 * ∫ y in Set.Iic x, y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y :=
    integral_const_mul _ _
  rw [hcdf_int, setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul]
  congr 1
  change ∫ y in Set.Iic x,
      ((fun z ↦ 2 * TauCeti.Probability.gumbelPDFReal μ σ z) -
        fun z ↦ (2 * δ) * (z * TauCeti.Probability.gumbelPDFReal μ σ z)) y +
      δ ^ 2 * (y ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) = _
  rw [hadd]
  change (∫ y in Set.Iic x, 2 * TauCeti.Probability.gumbelPDFReal μ σ y -
      (2 * δ) * (y * TauCeti.Probability.gumbelPDFReal μ σ y)) + _ = _
  rw [hsub, hc0, hc1, hc2]

/-- Algebraic CDF decomposition of `bgMeasure μ σ δ` in terms of `weightedGumbelCDFExpr k` for
`k = 0, 1, 2`, valid whenever `0 < σ` and `μ + σ * γ ≠ 0`. -/
theorem cdf_bgMeasure_eq_weighted_comb {μ σ δ x : ℝ} (hσ : 0 < σ)
    (hne : μ + σ * Real.eulerMascheroniConstant ≠ 0) :
    cdf (bgMeasure μ σ δ) x =
      repWeight₁ μ σ δ * weightedGumbelCDFExpr 0 μ σ x +
        repWeight₂ μ σ δ * weightedGumbelCDFExpr 1 μ σ x +
        repWeight₃ μ σ δ * weightedGumbelCDFExpr 2 μ σ x := by
  rw [cdf_bgMeasure_split_Iic hσ, weightedGumbelCDFExpr_eq_expectation_ratio 0 hσ μ x,
    weightedGumbelCDFExpr_eq_expectation_ratio 1 hσ μ x,
    weightedGumbelCDFExpr_eq_expectation_ratio 2 hσ μ x]
  have hm0 : ∫ y : ℝ, y ^ 0 ∂TauCeti.Probability.gumbelMeasure μ σ = 1 := by
    let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ; simp
  have hm1 : ∫ y : ℝ, y ^ 1 ∂TauCeti.Probability.gumbelMeasure μ σ =
      μ + σ * Real.eulerMascheroniConstant := by
    simpa only [pow_one] using TauCeti.Probability.integral_id_gumbelMeasure hσ μ
  have hm2 : ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.gumbelMeasure μ σ =
      σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2 :=
    integral_sq_gumbelMeasure hσ μ
  have hm2_ne : (σ ^ 2 * (Real.pi ^ 2 / 6) + (μ + σ * Real.eulerMascheroniConstant) ^ 2) ≠ 0 := by
    rw [← hm2]; exact (integral_sq_gumbelMeasure_pos hσ μ).ne'
  rw [hm0, hm1, hm2, repWeight₁_def, repWeight₂_def, repWeight₃_def]
  simp only [pow_zero, one_mul, pow_one]
  field_simp [hne, hm2_ne, (partitionZ_pos μ σ δ).ne']; ring

/-- Boundary discrepancy when the `k = 1` Gumbel mean vanishes (`μ = -γ, σ = 1, δ = 1, x = 0`):
`repWeight₂ (-γ) 1 1 = 0`, so the unguarded weighted-CDF sum omits the nonzero linear term and
strictly differs from `cdf (bgMeasure (-γ) 1 1) 0`. -/
theorem weightedGumbelCDFExpr_one_denom_zero_counterexample :
    repWeight₁ (-Real.eulerMascheroniConstant) 1 1 *
        weightedGumbelCDFExpr 0 (-Real.eulerMascheroniConstant) 1 0 +
      repWeight₂ (-Real.eulerMascheroniConstant) 1 1 *
        weightedGumbelCDFExpr 1 (-Real.eulerMascheroniConstant) 1 0 +
      repWeight₃ (-Real.eulerMascheroniConstant) 1 1 *
        weightedGumbelCDFExpr 2 (-Real.eulerMascheroniConstant) 1 0 <
      cdf (bgMeasure (-Real.eulerMascheroniConstant) 1 1) 0 := by
  let μ : ℝ := -Real.eulerMascheroniConstant
  have hbg_eq := cdf_bgMeasure_split_Iic (μ := μ) (σ := 1) (δ := 1) (x := 0) zero_lt_one
  have hw2 : repWeight₂ μ 1 1 = 0 := by rw [repWeight₂_def]; simp [μ]
  have hw1_eval : repWeight₁ μ 1 1 * weightedGumbelCDFExpr 0 μ 1 0 =
      (partitionZ μ 1 1)⁻¹ *
        (2 * ∫ y in Set.Iic (0 : ℝ), TauCeti.Probability.gumbelPDFReal μ 1 y) := by
    rw [weightedGumbelCDFExpr_eq_expectation_ratio 0 zero_lt_one μ 0, repWeight₁_def]
    have hm0 : ∫ y : ℝ, y ^ 0 ∂TauCeti.Probability.gumbelMeasure μ 1 = 1 := by
      let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one μ; simp
    rw [hm0]; simp only [pow_zero, one_mul, div_one]; ring
  have hw3_eval : repWeight₃ μ 1 1 * weightedGumbelCDFExpr 2 μ 1 0 =
      (partitionZ μ 1 1)⁻¹ *
        ∫ y in Set.Iic (0 : ℝ), y ^ 2 * TauCeti.Probability.gumbelPDFReal μ 1 y := by
    rw [weightedGumbelCDFExpr_eq_expectation_ratio 2 zero_lt_one μ 0, repWeight₃_def,
      integral_sq_gumbelMeasure zero_lt_one μ]
    have hm2_ne :
        (1 ^ 2 * (Real.pi ^ 2 / 6) + (μ + 1 * Real.eulerMascheroniConstant) ^ 2) ≠ 0 := by
      rw [← integral_sq_gumbelMeasure zero_lt_one μ]
      exact (integral_sq_gumbelMeasure_pos zero_lt_one μ).ne'
    simp only [one_pow, mul_one] at hm2_ne ⊢; field_simp [hm2_ne, (partitionZ_pos μ 1 1).ne']
  rw [hw2, zero_mul, add_zero, hw1_eval, hw3_eval, hbg_eq]
  have hneg := integral_Iic_zero_id_mul_gumbelPDFReal_neg zero_lt_one μ
  have hZ : 0 < (partitionZ μ 1 1)⁻¹ := inv_pos.mpr (partitionZ_pos μ 1 1)
  simp only [mul_one, one_pow]; nlinarith

/-! ### Erratum 2b: Refutation of the printed stochastic representation -/

/-- Printed random variable `T = ∑ k ∈ {1,2,3}, (1/k) Y_{k-1} δ_{W,k} δ_{W,l}` with an unbound
index `l : ℕ`. -/
@[expose] def printedStochasticT {Ω : Type*} (l : ℕ) (W : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ ({1, 2, 3} : Finset ℕ),
    (1 / (k : ℝ)) * Y (k - 1) ω * (if W ω = k then 1 else 0) * (if W ω = l then 1 else 0)

/-- Whenever `W ω ≠ l`, the printed random variable `printedStochasticT l W Y ω` collapses to
`0`. -/
theorem printedStochasticT_eq_zero_of_ne {Ω : Type*} {l : ℕ} {W : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    {ω : Ω} (hne : W ω ≠ l) : printedStochasticT l W Y ω = 0 := by
  simp [printedStochasticT, hne]

/-- Whenever `W ω = l` and `l ∈ ({1, 2, 3} : Finset ℕ)`, `W ω * printedStochasticT l W Y ω`
equals `Y (l - 1) ω`. -/
theorem mul_printedStochasticT_of_eq {Ω : Type*} {l : ℕ} (hl : l ∈ ({1, 2, 3} : Finset ℕ))
    {W : Ω → ℕ} {Y : ℕ → Ω → ℝ} {ω : Ω} (heq : W ω = l) :
    (W ω : ℝ) * printedStochasticT l W Y ω = Y (l - 1) ω := by
  have hl_pos : (l : ℝ) ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num
  rw [printedStochasticT, Finset.sum_eq_single l]
  · simp only [heq, ↓reduceIte, mul_one]; field_simp [hl_pos]
  · intro k _ hk; simp [heq, hk.symm]
  · intro hmem; exact (hmem hl).elim

/-- For any fixed `l ∈ {1, 2, 3}` and any discrete variable `W` taking values in `{1, 2, 3}` with
`P(W = k) > 0` for `k ∈ {1, 2, 3}`, `W * printedStochasticT l W Y` vanishes on `{W ≠ l}`, which has
positive measure (`1 - P(W = l) ≥ P(W = k) > 0` for some `k ≠ l`), whereas
`bgMeasure μ σ δ {0} = 0`. Hence `W * printedStochasticT l W Y` never has law `bgMeasure μ σ δ`. -/
theorem not_hasLaw_mul_printedStochasticT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ σ δ : ℝ) {l : ℕ} (hl : l ∈ ({1, 2, 3} : Finset ℕ)) {W : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hpos : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 0 < P {ω | W ω = k}) :
    ¬ HasLaw (fun ω ↦ (W ω : ℝ) * printedStochasticT l W Y ω) (bgMeasure μ σ δ) P := by
  intro hlaw
  obtain ⟨k, hk_mem, hk_ne⟩ : ∃ k ∈ ({1, 2, 3} : Finset ℕ), k ≠ l := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨1, by simp, by decide⟩
  have hnull_P : P {ω | (W ω : ℝ) * printedStochasticT l W Y ω = 0} = 0 := by
    rw [hlaw.measure_eq (measurableSet_singleton (0 : ℝ))]; exact measure_singleton 0
  have hsub : {ω | W ω = k} ⊆ {ω | (W ω : ℝ) * printedStochasticT l W Y ω = 0} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [printedStochasticT_eq_zero_of_ne (hω ▸ hk_ne), mul_zero]
  have hle : P {ω | W ω = k} ≤ P {ω | (W ω : ℝ) * printedStochasticT l W Y ω = 0} :=
    measure_mono hsub
  rw [hnull_P] at hle; exact (hpos k hk_mem).not_ge hle

/-- Counterexample in the regime `(μ, σ, δ) = (-1, 1, 1)` (where `0 < δ` and `μ + σγ < 0`, so
`p₁, p₂, p₃ > 0`), showing that `W * printedStochasticT` cannot have law `bgMeasure (-1) 1 1`
when `W` has categorical masses `repWeight₁, repWeight₂, repWeight₃`. -/
theorem not_hasLaw_mul_printedStochasticT_at_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : ℕ} (hl : l ∈ ({1, 2, 3} : Finset ℕ)) {W : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hW1 : P {ω | W ω = 1} = ENNReal.ofReal (repWeight₁ (-1) 1 1))
    (hW2 : P {ω | W ω = 2} = ENNReal.ofReal (repWeight₂ (-1) 1 1))
    (hW3 : P {ω | W ω = 3} = ENNReal.ofReal (repWeight₃ (-1) 1 1)) :
    ¬ HasLaw (fun ω ↦ (W ω : ℝ) * printedStochasticT l W Y ω) (bgMeasure (-1) 1 1) P := by
  have hmean : (-1 : ℝ) + 1 * Real.eulerMascheroniConstant < 0 := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  obtain ⟨hp1, hp2, hp3⟩ := repWeight_pos zero_lt_one (Or.inl ⟨zero_lt_one, hmean⟩)
  refine not_hasLaw_mul_printedStochasticT (-1) 1 1 hl fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · simpa [hW1, ENNReal.ofReal_pos] using hp1
  · simpa [hW2, ENNReal.ofReal_pos] using hp2
  · simpa [hW3, ENNReal.ofReal_pos] using hp3

/-! ### Repaired two-component mixture representation -/

/-- Excess normalization constant `Z_δ - 1 = δ^2 σ^2 π^2 / 6 + (δμ + δσγ - 1)^2`. -/
@[expose] def partitionZExcess (μ σ δ : ℝ) : ℝ :=
  partitionZ μ σ δ - 1

/-- Unfolding lemma for `partitionZExcess`. -/
theorem partitionZExcess_def (μ σ δ : ℝ) :
    partitionZExcess μ σ δ = partitionZ μ σ δ - 1 := rfl

/-- Explicit quadratic-moment expression for `partitionZExcess`. -/
theorem partitionZExcess_eq (μ σ δ : ℝ) :
    partitionZExcess μ σ δ =
      δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6) +
        (δ * μ + δ * σ * Real.eulerMascheroniConstant - 1) ^ 2 := by
  rw [partitionZExcess_def, partitionZ_def]; ring

/-- For positive scale `0 < σ`, `1 < partitionZ μ σ δ` for all `μ, δ : ℝ`. -/
theorem one_lt_partitionZ {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) : 1 < partitionZ μ σ δ := by
  rw [partitionZ_def]
  rcases eq_or_ne δ 0 with rfl | hδ
  · norm_num
  · have h1 : 0 < δ ^ 2 * σ ^ 2 * (Real.pi ^ 2 / 6) := by positivity
    linarith [sq_nonneg (δ * μ + δ * σ * Real.eulerMascheroniConstant - 1)]

/-- For positive scale `0 < σ`, `0 < partitionZExcess μ σ δ` for all `μ, δ : ℝ`. -/
theorem partitionZExcess_pos {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) : 0 < partitionZExcess μ σ δ :=
  sub_pos.mpr (one_lt_partitionZ hσ μ δ)

/-- For all parameters, `0 ≤ partitionZExcess μ σ δ`. -/
theorem partitionZExcess_nonneg (μ σ δ : ℝ) : 0 ≤ partitionZExcess μ σ δ :=
  sub_nonneg.mpr (one_le_partitionZ μ σ δ)

/-- The quadratic-tilted Gumbel density `(1 - δy)^2 * gumbelPDFReal μ σ y / (Z_δ - 1)`. -/
@[expose] def bgQuadTiltedPDFReal (μ σ δ y : ℝ) : ℝ :=
  if 0 < σ then
    (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y / partitionZExcess μ σ δ
  else 0

/-- Unfolding lemma for `bgQuadTiltedPDFReal`. -/
theorem bgQuadTiltedPDFReal_def (μ σ δ y : ℝ) :
    bgQuadTiltedPDFReal μ σ δ y =
      if 0 < σ then
        (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y / partitionZExcess μ σ δ
      else 0 := rfl

/-- The `ℝ≥0∞`-valued quadratic-tilted Gumbel density. -/
@[expose] def bgQuadTiltedPDF (μ σ δ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bgQuadTiltedPDFReal μ σ δ y)

/-- The quadratic-tilted Gumbel measure on `ℝ`. -/
@[expose] def bgQuadTiltedMeasure (μ σ δ : ℝ) : Measure ℝ :=
  volume.withDensity (bgQuadTiltedPDF μ σ δ)

/-- Unfolding lemma for `bgQuadTiltedMeasure`. -/
theorem bgQuadTiltedMeasure_def (μ σ δ : ℝ) :
    bgQuadTiltedMeasure μ σ δ = volume.withDensity (bgQuadTiltedPDF μ σ δ) := rfl

/-- For nonpositive scale `σ ≤ 0`, `bgQuadTiltedPDFReal` vanishes everywhere. -/
@[simp]
theorem bgQuadTiltedPDFReal_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (μ δ y : ℝ) :
    bgQuadTiltedPDFReal μ σ δ y = 0 := by
  rw [bgQuadTiltedPDFReal_def, ite_eq_right (not_lt.mpr hσ)]

/-- For positive scale `0 < σ`, `bgQuadTiltedPDFReal` has its explicit formula. -/
@[simp]
theorem bgQuadTiltedPDFReal_of_pos {σ : ℝ} (hσ : 0 < σ) (μ δ y : ℝ) :
    bgQuadTiltedPDFReal μ σ δ y =
      (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y / partitionZExcess μ σ δ := by
  rw [bgQuadTiltedPDFReal_def, ite_eq_left hσ]

/-- `bgQuadTiltedPDFReal` is nonnegative everywhere. -/
theorem bgQuadTiltedPDFReal_nonneg (μ σ δ y : ℝ) : 0 ≤ bgQuadTiltedPDFReal μ σ δ y := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [bgQuadTiltedPDFReal_of_nonpos hσ]
  · rw [bgQuadTiltedPDFReal_of_pos hσ]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (TauCeti.Probability.gumbelPDFReal_nonneg μ σ y))
      (partitionZExcess_pos hσ μ δ).le

/-- `bgQuadTiltedPDFReal` is Borel measurable. -/
@[fun_prop]
theorem measurable_bgQuadTiltedPDFReal (μ σ δ : ℝ) : Measurable (bgQuadTiltedPDFReal μ σ δ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [show bgQuadTiltedPDFReal μ σ δ = fun _ ↦ 0 from
      funext (bgQuadTiltedPDFReal_of_nonpos hσ μ δ)]
    exact measurable_const
  · rw [show bgQuadTiltedPDFReal μ σ δ = fun y ↦
        (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y / partitionZExcess μ σ δ from
      funext (bgQuadTiltedPDFReal_of_pos hσ μ δ)]
    fun_prop

/-- `bgQuadTiltedPDF` is Borel measurable. -/
@[fun_prop]
theorem measurable_bgQuadTiltedPDF (μ σ δ : ℝ) : Measurable (bgQuadTiltedPDF μ σ δ) :=
  (measurable_bgQuadTiltedPDFReal μ σ δ).ennreal_ofReal

/-- For `0 < σ`, `(1 - δy)^2 * gumbelPDFReal μ σ y` integrates to `partitionZExcess μ σ δ`. -/
theorem integral_sq_one_sub_mul_gumbelPDFReal {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ y : ℝ, (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y =
      partitionZExcess μ σ δ := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  have h1 : Integrable (fun y : ℝ ↦ (1 - δ * y) ^ 2) (TauCeti.Probability.gumbelMeasure μ σ) := by
    have hint0 := integrable_const (μ := TauCeti.Probability.gumbelMeasure μ σ) (1 : ℝ)
    have hint1 : Integrable (fun y : ℝ ↦ y) (TauCeti.Probability.gumbelMeasure μ σ) := by
      simpa only [pow_one] using integrable_pow_gumbelMeasure 1 μ σ
    have hint2 := integrable_pow_gumbelMeasure 2 μ σ
    exact ((hint0.sub (hint1.const_mul (2 * δ))).add (hint2.const_mul (δ ^ 2))).congr
      (ae_of_all _ fun y ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hquad := integral_quad_gumbelMeasure hσ μ δ
  rw [TauCeti.Probability.integral_gumbelMeasure_eq μ σ] at hquad
  have hquad' : ∫ y : ℝ, TauCeti.Probability.gumbelPDFReal μ σ y * ((1 - δ * y) ^ 2 + 1) =
      partitionZ μ σ δ := hquad
  have h1' : Integrable (fun y : ℝ ↦ (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) :=
    ((TauCeti.Probability.integrable_gumbelMeasure_iff μ σ).1 h1).congr
      (ae_of_all _ fun y ↦ mul_comm _ _)
  have hadd_vol : ∫ y : ℝ, TauCeti.Probability.gumbelPDFReal μ σ y * ((1 - δ * y) ^ 2 + 1) =
      (∫ y : ℝ, (1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) +
        ∫ y : ℝ, TauCeti.Probability.gumbelPDFReal μ σ y := by
    rw [← integral_add h1' (TauCeti.Probability.integrable_gumbelPDFReal μ σ)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  rw [TauCeti.Probability.integral_gumbelPDFReal_eq_one hσ μ] at hadd_vol
  rw [partitionZExcess_def]
  linarith

/-- For `0 < σ`, `bgQuadTiltedPDFReal` integrates to `1`. -/
theorem integral_bgQuadTiltedPDFReal_eq_one {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    ∫ y : ℝ, bgQuadTiltedPDFReal μ σ δ y = 1 := by
  have heq : bgQuadTiltedPDFReal μ σ δ = fun y ↦
      (partitionZExcess μ σ δ)⁻¹ *
        ((1 - δ * y) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ y) := by
    ext y; rw [bgQuadTiltedPDFReal_of_pos hσ, div_eq_inv_mul]
  rw [heq, integral_const_mul, integral_sq_one_sub_mul_gumbelPDFReal hσ μ δ,
    inv_mul_cancel₀ (partitionZExcess_pos hσ μ δ).ne']

/-- `bgQuadTiltedPDFReal` is integrable for all parameters. -/
theorem integrable_bgQuadTiltedPDFReal (μ σ δ : ℝ) : Integrable (bgQuadTiltedPDFReal μ σ δ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [show bgQuadTiltedPDFReal μ σ δ = 0 from funext (bgQuadTiltedPDFReal_of_nonpos hσ μ δ)]
    exact integrable_zero ℝ ℝ volume
  · apply Integrable.of_integral_ne_zero
    rw [integral_bgQuadTiltedPDFReal_eq_one hσ μ δ]; exact one_ne_zero

/-- For `0 < σ`, `bgQuadTiltedMeasure μ σ δ` is a probability measure. -/
theorem isProbabilityMeasure_bgQuadTiltedMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    IsProbabilityMeasure (bgQuadTiltedMeasure μ σ δ) := by
  constructor
  rw [bgQuadTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_bgQuadTiltedPDFReal μ σ δ)
    (ae_of_all _ (bgQuadTiltedPDFReal_nonneg μ σ δ))
  rw [integral_bgQuadTiltedPDFReal_eq_one hσ μ δ, ENNReal.ofReal_one] at h
  simpa only [bgQuadTiltedPDF] using h.symm

/-- Every singleton has zero `bgQuadTiltedMeasure`. -/
instance instNullSingletonClassBgQuadTiltedMeasure (μ σ δ : ℝ) :
    NullSingletonClass (bgQuadTiltedMeasure μ σ δ) := by
  rw [bgQuadTiltedMeasure_def]; infer_instance

/-- Two-component `StdSimplex ℝ≥0 (Fin 2)` weights `(1 / Z_δ, (Z_δ - 1) / Z_δ)` for the
repaired mixture representation of the BG distribution. -/
@[expose] def bgMixtureWeights (μ σ δ : ℝ) : StdSimplex ℝ≥0 (Fin 2) :=
  StdSimplex.duple (0 : Fin 2) 1
    (s := ⟨1 / partitionZ μ σ δ, div_nonneg zero_le_one (partitionZ_pos μ σ δ).le⟩)
    (t := ⟨(partitionZ μ σ δ - 1) / partitionZ μ σ δ,
      div_nonneg (sub_nonneg.mpr (one_le_partitionZ μ σ δ)) (partitionZ_pos μ σ δ).le⟩)
    zero_le zero_le (by
      apply NNReal.coe_injective
      change 1 / partitionZ μ σ δ + (partitionZ μ σ δ - 1) / partitionZ μ σ δ = 1
      field_simp [(partitionZ_pos μ σ δ).ne']; ring)

/-- Component `0` weight of `bgMixtureWeights` is `1 / partitionZ μ σ δ`. -/
@[simp]
theorem bgMixtureWeights_apply_zero (μ σ δ : ℝ) :
    ((bgMixtureWeights μ σ δ).weights 0 : ℝ) = 1 / partitionZ μ σ δ := by
  change (((Finsupp.single (0 : Fin 2)
      (⟨1 / partitionZ μ σ δ, div_nonneg zero_le_one (partitionZ_pos μ σ δ).le⟩ : ℝ≥0) +
    Finsupp.single (1 : Fin 2)
      (⟨(partitionZ μ σ δ - 1) / partitionZ μ σ δ,
        div_nonneg (sub_nonneg.mpr (one_le_partitionZ μ σ δ)) (partitionZ_pos μ σ δ).le⟩ :
        ℝ≥0)) 0 : ℝ≥0) : ℝ) = 1 / partitionZ μ σ δ
  simp

/-- Component `1` weight of `bgMixtureWeights` is `(partitionZ μ σ δ - 1) / partitionZ μ σ δ`. -/
@[simp]
theorem bgMixtureWeights_apply_one (μ σ δ : ℝ) :
    ((bgMixtureWeights μ σ δ).weights 1 : ℝ) = partitionZExcess μ σ δ / partitionZ μ σ δ := by
  change (((Finsupp.single (0 : Fin 2)
      (⟨1 / partitionZ μ σ δ, div_nonneg zero_le_one (partitionZ_pos μ σ δ).le⟩ : ℝ≥0) +
    Finsupp.single (1 : Fin 2)
      (⟨(partitionZ μ σ δ - 1) / partitionZ μ σ δ,
        div_nonneg (sub_nonneg.mpr (one_le_partitionZ μ σ δ)) (partitionZ_pos μ σ δ).le⟩ :
        ℝ≥0)) 1 : ℝ≥0) : ℝ) = partitionZExcess μ σ δ / partitionZ μ σ δ
  simp [partitionZExcess_def]

/-- Component measures `(gumbelMeasure μ σ, bgQuadTiltedMeasure μ σ δ)` of the repaired
two-component mixture. -/
@[expose] def bgMixtureComponents (μ σ δ : ℝ) : Fin 2 → Measure ℝ
  | 0 => TauCeti.Probability.gumbelMeasure μ σ
  | 1 => bgQuadTiltedMeasure μ σ δ

/-- Repaired stochastic representation (measure level): for every `0 < σ` and `μ, δ : ℝ`,
`bgMeasure μ σ δ` equals the two-component finite mixture of `gumbelMeasure μ σ` and
`bgQuadTiltedMeasure μ σ δ` with weights `1 / Z_δ` and `(Z_δ - 1) / Z_δ`. -/
theorem bgMeasure_eq_finiteMixtureMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    bgMeasure μ σ δ =
      TauCeti.Probability.finiteMixtureMeasure (bgMixtureWeights μ σ δ)
        (bgMixtureComponents μ σ δ) := by
  rw [TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two]
  have hw0 : ((bgMixtureWeights μ σ δ).weights 0 : ℝ≥0∞) = ENNReal.ofReal (1 / partitionZ μ σ δ) :=
    by rw [← bgMixtureWeights_apply_zero]; exact ENNReal.ofReal_coe_nnreal.symm
  have hw1 : ((bgMixtureWeights μ σ δ).weights 1 : ℝ≥0∞) =
      ENNReal.ofReal (partitionZExcess μ σ δ / partitionZ μ σ δ) := by
    rw [← bgMixtureWeights_apply_one]; exact ENNReal.ofReal_coe_nnreal.symm
  simp only [bgMixtureComponents, hw0, hw1]
  have hcomp0 : ENNReal.ofReal (1 / partitionZ μ σ δ) • TauCeti.Probability.gumbelMeasure μ σ =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ)) := by
    rw [TauCeti.Probability.gumbelMeasure_eq_withDensity, ← withDensity_smul _
      (TauCeti.Probability.measurable_gumbelPDF μ σ)]
    congr 1; ext x
    rw [Pi.smul_apply, smul_eq_mul, TauCeti.Probability.gumbelPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one (partitionZ_pos μ σ δ).le)]
    congr 1; ring
  have hcomp1 : ENNReal.ofReal (partitionZExcess μ σ δ / partitionZ μ σ δ) •
        bgQuadTiltedMeasure μ σ δ =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((1 - δ * x) ^ 2 * TauCeti.Probability.gumbelPDFReal μ σ x / partitionZ μ σ δ)) := by
    rw [bgQuadTiltedMeasure_def, ← withDensity_smul _ (measurable_bgQuadTiltedPDF μ σ δ)]
    congr 1; ext x
    rw [Pi.smul_apply, smul_eq_mul, bgQuadTiltedPDF, bgQuadTiltedPDFReal_of_pos hσ,
      ← ENNReal.ofReal_mul (div_nonneg (partitionZExcess_nonneg μ σ δ) (partitionZ_pos μ σ δ).le)]
    congr 1; field_simp [(partitionZExcess_pos hσ μ δ).ne']
  rw [hcomp0, hcomp1, ← withDensity_add_left (by fun_prop), bgMeasure_def]
  congr 1; ext x
  rw [Pi.add_apply, bgPDF_eq_ofReal, bgPDFReal_of_pos hσ,
    ← ENNReal.ofReal_add (div_nonneg (TauCeti.Probability.gumbelPDFReal_nonneg μ σ x)
      (partitionZ_pos μ σ δ).le)
      (div_nonneg (mul_nonneg (sq_nonneg _) (TauCeti.Probability.gumbelPDFReal_nonneg μ σ x))
        (partitionZ_pos μ σ δ).le)]
  congr 1; ring

/-- Repaired CDF mixture formula: for all `0 < σ` and `μ, δ, x : ℝ`,
`cdf (bgMeasure μ σ δ) x` is the convex combination of the Gumbel CDF and the quadratic-tilted
Gumbel CDF with weights `1 / Z_δ` and `(Z_δ - 1) / Z_δ`. -/
theorem cdf_bgMeasure_eq_two_mixture {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    cdf (bgMeasure μ σ δ) x =
      (1 / partitionZ μ σ δ) * cdf (TauCeti.Probability.gumbelMeasure μ σ) x +
        (partitionZExcess μ σ δ / partitionZ μ σ δ) * cdf (bgQuadTiltedMeasure μ σ δ) x := by
  let _ := isProbabilityMeasure_bgMeasure hσ μ δ
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  let _ := isProbabilityMeasure_bgQuadTiltedMeasure hσ μ δ
  rw [bgMeasure_eq_finiteMixtureMeasure hσ μ δ, TauCeti.Probability.finiteMixtureMeasure_eq_bind]
  have hm : AEMeasurable (bgMixtureComponents μ σ δ)
      (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)) :=
    (measurable_of_finite _).aemeasurable
  have hprob : ∀ᵐ i ∂TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ),
      IsProbabilityMeasure (bgMixtureComponents μ σ δ i) := by
    refine ae_of_all _ fun i ↦ ?_; fin_cases i
    · exact TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
    · exact isProbabilityMeasure_bgQuadTiltedMeasure hσ μ δ
  rw [MeasureTheory.Measure.cdf_bind _ _ hm hprob x,
    TauCeti.Probability.integral_categoricalMeasure, Fin.sum_univ_two,
    bgMixtureWeights_apply_zero, bgMixtureWeights_apply_one]
  simp [bgMixtureComponents, smul_eq_mul]

/-- Repaired random-variable stochastic representation: if `B` has categorical law
`bgMixtureWeights μ σ δ`, `Y₀` has Gumbel law `gumbelMeasure μ σ`, `Y₁` has quadratic-tilted
Gumbel law `bgQuadTiltedMeasure μ σ δ`, and `B` is independent of `(Y₀, Y₁)`, then
`fun ω ↦ if B ω = 0 then Y₀ ω else Y₁ ω` has law `bgMeasure μ σ δ`. -/
theorem hasLaw_bgMeasure_of_finiteMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ σ δ : ℝ} (hσ : 0 < σ) {B : Ω → Fin 2} {Y₀ Y₁ : Ω → ℝ}
    (hB : HasLaw B (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)) P)
    (hY₀ : HasLaw Y₀ (TauCeti.Probability.gumbelMeasure μ σ) P)
    (hY₁ : HasLaw Y₁ (bgQuadTiltedMeasure μ σ δ) P)
    (hind : B ⟂ᵢ[P] (fun ω ↦ (Y₀ ω, Y₁ ω))) :
    HasLaw (fun ω ↦ if B ω = 0 then Y₀ ω else Y₁ ω) (bgMeasure μ σ δ) P := by
  let B' := hB.aemeasurable.mk B
  let Y₀' := hY₀.aemeasurable.mk Y₀
  let Y₁' := hY₁.aemeasurable.mk Y₁
  have hmB' : Measurable B' := hB.aemeasurable.measurable_mk
  have hmY₀' : Measurable Y₀' := hY₀.aemeasurable.measurable_mk
  have hmY₁' : Measurable Y₁' := hY₁.aemeasurable.measurable_mk
  have hB_ae : B =ᵐ[P] B' := hB.aemeasurable.ae_eq_mk
  have hY₀_ae : Y₀ =ᵐ[P] Y₀' := hY₀.aemeasurable.ae_eq_mk
  have hY₁_ae : Y₁ =ᵐ[P] Y₁' := hY₁.aemeasurable.ae_eq_mk
  have hm_ite : Measurable fun ω ↦ if B' ω = 0 then Y₀' ω else Y₁' ω :=
    Measurable.ite (hmB' (measurableSet_singleton 0)) hmY₀' hmY₁'
  have hae_ite : (fun ω ↦ if B ω = 0 then Y₀ ω else Y₁ ω) =ᵐ[P]
      (fun ω ↦ if B' ω = 0 then Y₀' ω else Y₁' ω) := by
    filter_upwards [hB_ae, hY₀_ae, hY₁_ae] with ω h1 h2 h3; simp [h1, h2, h3]
  refine (hasLaw_congr hae_ite).2 ⟨hm_ite.aemeasurable, ?_⟩
  have hB' : HasLaw B' (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)) P :=
    hB.congr hB_ae.symm
  have hY₀' : HasLaw Y₀' (TauCeti.Probability.gumbelMeasure μ σ) P := hY₀.congr hY₀_ae.symm
  have hY₁' : HasLaw Y₁' (bgQuadTiltedMeasure μ σ δ) P := hY₁.congr hY₁_ae.symm
  have hind' : B' ⟂ᵢ[P] (fun ω ↦ (Y₀' ω, Y₁' ω)) := hind.congr hB_ae (hY₀_ae.prodMk hY₁_ae)
  ext s hs
  rw [Measure.map_apply hm_ite hs, bgMeasure_eq_finiteMixtureMeasure hσ μ δ,
    TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  have hpre : (fun ω ↦ if B' ω = 0 then Y₀' ω else Y₁' ω) ⁻¹' s =
      (B' ⁻¹' {(0 : Fin 2)} ∩ (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (s ×ˢ Set.univ)) ∪
      (B' ⁻¹' {(1 : Fin 2)} ∩ (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (Set.univ ×ˢ s)) := by
    ext ω; rcases (by omega : B' ω = 0 ∨ B' ω = 1) with hBω | hBω <;> simp [hBω]
  have hdisj : Disjoint
      (B' ⁻¹' {(0 : Fin 2)} ∩ (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (s ×ˢ Set.univ))
      (B' ⁻¹' {(1 : Fin 2)} ∩ (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (Set.univ ×ˢ s)) := by
    rw [Set.disjoint_left]; intro ω h0 h1
    exact absurd ((by simpa using h0.1 : B' ω = 0).symm.trans (by simpa using h1.1 : B' ω = 1))
      (by decide)
  have hm1 : MeasurableSet (B' ⁻¹' {(1 : Fin 2)} ∩
      (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (Set.univ ×ˢ s)) :=
    (hmB' (measurableSet_singleton 1)).inter ((hmY₀'.prodMk hmY₁') (MeasurableSet.univ.prod hs))
  have hB0 : P (B' ⁻¹' {(0 : Fin 2)}) = ((bgMixtureWeights μ σ δ).weights 0 : ℝ≥0∞) := by
    rw [← Measure.map_apply hmB' (measurableSet_singleton 0), hB'.map_eq,
      TauCeti.Probability.categoricalMeasure_singleton]
  have hB1 : P (B' ⁻¹' {(1 : Fin 2)}) = ((bgMixtureWeights μ σ δ).weights 1 : ℝ≥0∞) := by
    rw [← Measure.map_apply hmB' (measurableSet_singleton 1), hB'.map_eq,
      TauCeti.Probability.categoricalMeasure_singleton]
  have hY0s : P ((fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (s ×ˢ Set.univ)) = bgMixtureComponents μ σ δ 0 s := by
    rw [show (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (s ×ˢ Set.univ) = Y₀' ⁻¹' s from by ext ω; simp,
      ← Measure.map_apply hmY₀' hs, hY₀'.map_eq]; rfl
  have hY1s : P ((fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (Set.univ ×ˢ s)) = bgMixtureComponents μ σ δ 1 s := by
    rw [show (fun ω ↦ (Y₀' ω, Y₁' ω)) ⁻¹' (Set.univ ×ˢ s) = Y₁' ⁻¹' s from by ext ω; simp,
      ← Measure.map_apply hmY₁' hs, hY₁'.map_eq]; rfl
  rw [hpre, measure_union hdisj hm1,
    hind'.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0)
      (hs.prod MeasurableSet.univ),
    hind'.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
      (MeasurableSet.univ.prod hs),
    hB0, hB1, hY0s, hY1s]

/-- Existence witness for the repaired stochastic representation on the canonical product space
`Fin 2 × (ℝ × ℝ)`: the selector `ω ↦ ω.1` and components `ω ↦ ω.2.1`, `ω ↦ ω.2.2` are
independent with the required laws and `ω ↦ if ω.1 = 0 then ω.2.1 else ω.2.2` has law
`bgMeasure μ σ δ`. -/
theorem exists_bgMeasure_finiteMixture_rep {μ σ δ : ℝ} (hσ : 0 < σ) :
    let P : Measure (Fin 2 × (ℝ × ℝ)) :=
      (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)).prod
        ((TauCeti.Probability.gumbelMeasure μ σ).prod (bgQuadTiltedMeasure μ σ δ))
    IsProbabilityMeasure P ∧
      HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.1)
        (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)) P ∧
      HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.2.1) (TauCeti.Probability.gumbelMeasure μ σ) P ∧
      HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.2.2) (bgQuadTiltedMeasure μ σ δ) P ∧
      (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.1) ⟂ᵢ[P] (fun ω ↦ ω.2) ∧
      HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ if ω.1 = 0 then ω.2.1 else ω.2.2)
        (bgMeasure μ σ δ) P := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hσ μ
  let _ := isProbabilityMeasure_bgQuadTiltedMeasure hσ μ δ
  let P : Measure (Fin 2 × (ℝ × ℝ)) :=
    (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)).prod
      ((TauCeti.Probability.gumbelMeasure μ σ).prod (bgQuadTiltedMeasure μ σ δ))
  have hB : HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.1)
      (TauCeti.Probability.categoricalMeasure (bgMixtureWeights μ σ δ)) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hY₀ : HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.2.1)
      (TauCeti.Probability.gumbelMeasure μ σ) P := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map measurable_fst measurable_snd]; simp [P]
  have hY₁ : HasLaw (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.2.2) (bgQuadTiltedMeasure μ σ δ) P := by
    refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← Measure.map_map measurable_snd measurable_snd]; simp [P]
  have hind : (fun ω : Fin 2 × (ℝ × ℝ) ↦ ω.1) ⟂ᵢ[P] (fun ω ↦ ω.2) :=
    indepFun_prod measurable_id measurable_id
  refine ⟨inferInstance, hB, hY₀, hY₁, hind,
    hasLaw_bgMeasure_of_finiteMixture hσ hB hY₀ hY₁ hind⟩

/-! ### Klugman tail rate and comparisons (Subsection 3.3) -/

/-- Klugman tail rate `\tau_X = -\lim_{x \to \infty} \frac{d}{dx} \ln f(x)`. For infinite-rate
distributions (`+\infty`, e.g. Normal or Weibull with `α > 1`), use `Tendsto ... atTop atTop`
directly. -/
@[expose] def klugmanRate (f : ℝ → ℝ) : ℝ :=
  -Filter.limUnder atTop (fun x ↦ deriv (Real.log ∘ f) x)

/-- Unfolding lemma for `klugmanRate`. -/
theorem klugmanRate_def (f : ℝ → ℝ) :
    klugmanRate f = -Filter.limUnder atTop (fun x ↦ deriv (Real.log ∘ f) x) := rfl

/-- When `-deriv (Real.log ∘ f) x → τ` as `x → ∞`, `klugmanRate f = τ`. -/
theorem klugmanRate_eq_of_tendsto {f : ℝ → ℝ} {τ : ℝ}
    (h : Tendsto (fun x ↦ -deriv (Real.log ∘ f) x) atTop (𝓝 τ)) : klugmanRate f = τ := by
  have hneg : Tendsto (fun x ↦ deriv (Real.log ∘ f) x) atTop (𝓝 (-τ)) := by simpa using h.neg
  rw [klugmanRate_def, hneg.limUnder_eq, neg_neg]

private lemma tendsto_quad_factor_deriv_nhds_zero (c₀ c₁ c₂ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun x : ℝ ↦ 2 * c₂ * (c₁ + c₂ * x) / (c₀ + (c₁ + c₂ * x) ^ 2)) atTop (𝓝 0) := by
  rcases eq_or_ne c₂ 0 with rfl | hc₂
  · simp
  · have hlin_abs : Tendsto (fun x : ℝ ↦ |c₁ + c₂ * x|) atTop atTop := by
      rcases lt_or_gt_of_ne hc₂ with h | h
      · exact tendsto_abs_atBot_atTop.comp
          (tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg h))
      · exact tendsto_abs_atTop_atTop.comp
          (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop h))
    have h1 : Tendsto (fun x : ℝ ↦ c₀ / (c₁ + c₂ * x)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [norm_div, Real.norm_eq_abs, abs_of_pos hc₀]
      exact tendsto_const_nhds.div_atTop hlin_abs
    have hden : Tendsto (fun x : ℝ ↦ (c₀ + (c₁ + c₂ * x) ^ 2) / (c₁ + c₂ * x)) atTop atTop ∨
        Tendsto (fun x : ℝ ↦ (c₀ + (c₁ + c₂ * x) ^ 2) / (c₁ + c₂ * x)) atTop atBot := by
      rcases lt_or_gt_of_ne hc₂ with h | h
      · right
        have hlin : Tendsto (fun x : ℝ ↦ c₁ + c₂ * x) atTop atBot :=
          tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg h)
        refine (h1.add_atBot hlin).congr' ?_
        filter_upwards [hlin.eventually_lt_atBot 0] with x hx; field_simp [hx.ne]
      · left
        have hlin : Tendsto (fun x : ℝ ↦ c₁ + c₂ * x) atTop atTop :=
          tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop h)
        refine (h1.add_atTop hlin).congr' ?_
        filter_upwards [hlin.eventually_gt_atTop 0] with x hx; field_simp [hx.ne']
    have hinv : Tendsto (fun x : ℝ ↦ (c₁ + c₂ * x) / (c₀ + (c₁ + c₂ * x) ^ 2)) atTop (𝓝 0) :=
      (hden.elim (fun h ↦ h.inv_tendsto_atTop) (fun h ↦ h.inv_tendsto_atBot)).congr
        fun x ↦ inv_div _ _
    simpa [mul_div_assoc] using hinv.const_mul (2 * c₂)

private lemma neg_deriv_log_quad_tilted_eq {f : ℝ → ℝ} {c₀ c₁ c₂ Z : ℝ}
    (hc₀ : 0 < c₀) (hZ : 0 < Z) (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_diff : ∀ᶠ x in atTop, DifferentiableAt ℝ f x) :
    ∀ᶠ x in atTop,
      -deriv (Real.log ∘ fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * f y / Z) x =
        -deriv (Real.log ∘ f) x - 2 * c₂ * (c₁ + c₂ * x) / (c₀ + (c₁ + c₂ * x) ^ 2) := by
  filter_upwards [hf_pos, hf_diff] with x hx_pos hx_diff
  have hq_pos : 0 < c₀ + (c₁ + c₂ * x) ^ 2 := by positivity
  have hquad : HasDerivAt (fun y : ℝ ↦ c₀ + (c₁ + c₂ * y) ^ 2) (2 * c₂ * (c₁ + c₂ * x)) x :=
    ((((hasDerivAt_id x).const_mul c₂).const_add c₁).pow 2 |>.const_add c₀).congr_deriv
      (by simp; ring)
  have hdiv : HasDerivAt (fun y : ℝ ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * f y / Z)
      (((2 * c₂ * (c₁ + c₂ * x)) * f x + (c₀ + (c₁ + c₂ * x) ^ 2) * deriv f x) / Z) x :=
    (hquad.mul hx_diff.hasDerivAt).div_const Z
  have hcomp : HasDerivAt (Real.log ∘ fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * f y / Z)
      ((((2 * c₂ * (c₁ + c₂ * x)) * f x + (c₀ + (c₁ + c₂ * x) ^ 2) * deriv f x) / Z) /
        ((c₀ + (c₁ + c₂ * x) ^ 2) * f x / Z)) x :=
    ((Real.hasDerivAt_log (div_pos (mul_pos hq_pos hx_pos) hZ).ne').comp x hdiv).congr_deriv
      (by ring)
  have hderiv_f : deriv (Real.log ∘ f) x = deriv f x / f x := by
    have h1 := ((Real.hasDerivAt_log hx_pos.ne').comp x hx_diff.hasDerivAt).deriv
    simpa [Function.comp_def, div_eq_inv_mul] using h1
  rw [hcomp.deriv, hderiv_f]; field_simp [hZ.ne', hq_pos.ne', hx_pos.ne']; ring

/-- General quadratic-tilt invariance for finite Klugman tail rates: multiplying an eventually
positive differentiable density `f` by any positive quadratic `c₀ + (c₁ + c₂ * x)^2` (`0 < c₀`)
and dividing by any normalization `0 < Z` preserves its Klugman tail rate limit `τ : ℝ`. -/
theorem tendsto_neg_deriv_log_quad_tilted_nhds {f : ℝ → ℝ} {c₀ c₁ c₂ Z τ : ℝ}
    (hc₀ : 0 < c₀) (hZ : 0 < Z) (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_diff : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (hlim : Tendsto (fun x ↦ -deriv (Real.log ∘ f) x) atTop (𝓝 τ)) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * f y / Z) x)
      atTop (𝓝 τ) := by
  have hsub : Tendsto
      (fun x ↦ -deriv (Real.log ∘ f) x -
        2 * c₂ * (c₁ + c₂ * x) / (c₀ + (c₁ + c₂ * x) ^ 2)) atTop (𝓝 τ) := by
    simpa only [sub_zero] using hlim.sub (tendsto_quad_factor_deriv_nhds_zero c₀ c₁ c₂ hc₀)
  exact hsub.congr' ((neg_deriv_log_quad_tilted_eq hc₀ hZ hf_pos hf_diff).mono fun _ h ↦ h.symm)

/-- General quadratic-tilt invariance for infinite (`+∞`) Klugman tail rates. -/
theorem tendsto_neg_deriv_log_quad_tilted_atTop {f : ℝ → ℝ} {c₀ c₁ c₂ Z : ℝ}
    (hc₀ : 0 < c₀) (hZ : 0 < Z) (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    (hf_diff : ∀ᶠ x in atTop, DifferentiableAt ℝ f x)
    (hlim : Tendsto (fun x ↦ -deriv (Real.log ∘ f) x) atTop atTop) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * f y / Z) x)
      atTop atTop := by
  have hsub : Tendsto
      (fun x ↦ -deriv (Real.log ∘ f) x -
        2 * c₂ * (c₁ + c₂ * x) / (c₀ + (c₁ + c₂ * x) ^ 2)) atTop atTop := by
    simpa only [sub_eq_add_neg, neg_zero] using
      hlim.atTop_add (tendsto_quad_factor_deriv_nhds_zero c₀ c₁ c₂ hc₀).neg
  exact hsub.congr' ((neg_deriv_log_quad_tilted_eq hc₀ hZ hf_pos hf_diff).mono fun _ h ↦ h.symm)

/-- Tail rate of the Gumbel density: `-deriv (Real.log ∘ gumbelPDFReal μ σ) x → 1 / σ` for all
`0 < σ`. -/
theorem tendsto_neg_deriv_log_gumbelPDFReal {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.gumbelPDFReal μ σ) x)
      atTop (𝓝 (1 / σ)) := by
  have heq : (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.gumbelPDFReal μ σ) x) =
      fun x ↦ 1 / σ - Real.exp (-((x - μ) / σ)) / σ := by
    ext x
    have hlog_eq : Real.log ∘ TauCeti.Probability.gumbelPDFReal μ σ =
        fun y ↦ -((y - μ) / σ) - Real.exp (-((y - μ) / σ)) - Real.log σ := by
      ext y; dsimp only [Function.comp_apply]
      rw [TauCeti.Probability.gumbelPDFReal_of_pos hσ, Real.log_div (by positivity) hσ.ne',
        Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]; ring
    have hlin : HasDerivAt (fun y : ℝ ↦ -((y - μ) / σ)) (-1 / σ) x :=
      (((hasDerivAt_id x).sub_const μ).div_const σ).neg.congr_deriv (by ring)
    have hderiv : HasDerivAt (fun y ↦ -((y - μ) / σ) - Real.exp (-((y - μ) / σ)) - Real.log σ)
        (-1 / σ - (-1 / σ) * Real.exp (-((x - μ) / σ))) x :=
      ((hlin.sub hlin.exp).sub_const (Real.log σ)).congr_deriv (by ring)
    rw [hlog_eq, hderiv.deriv]; ring
  rw [heq]
  have hneg : Tendsto (fun x : ℝ ↦ -((x - μ) / σ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-μ) tendsto_id).atTop_div_const hσ)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((x - μ) / σ)) / σ) atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hneg).div_const σ
  simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / σ)).sub hexp

/-- Tail rate of the BG density: for all `0 < σ` and `μ, δ : ℝ`,
`-deriv (Real.log ∘ bgPDFReal μ σ δ) x → 1 / σ`. -/
theorem tendsto_neg_deriv_log_bgPDFReal {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ bgPDFReal μ σ δ) x) atTop (𝓝 (1 / σ)) := by
  have heq : bgPDFReal μ σ δ = fun y ↦
      (1 + (1 + (-δ) * y) ^ 2) * TauCeti.Probability.gumbelPDFReal μ σ y / partitionZ μ σ δ := by
    ext y; rw [bgPDFReal_of_pos hσ]; ring
  rw [heq]
  refine tendsto_neg_deriv_log_quad_tilted_nhds zero_lt_one (partitionZ_pos μ σ δ)
    (Eventually.of_forall fun x ↦ TauCeti.Probability.gumbelPDFReal_pos hσ μ x)
    (Eventually.of_forall fun x ↦ ?_) (tendsto_neg_deriv_log_gumbelPDFReal hσ μ)
  rw [show TauCeti.Probability.gumbelPDFReal μ σ = fun y ↦
      Real.exp (-((y - μ) / σ)) * Real.exp (-Real.exp (-((y - μ) / σ))) / σ from
    funext (TauCeti.Probability.gumbelPDFReal_of_pos hσ μ)]
  fun_prop

/-- Exact Klugman rate `klugmanRate (bgPDFReal μ σ δ) = 1 / σ` for `0 < σ`. -/
theorem klugmanRate_bgPDFReal {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    klugmanRate (bgPDFReal μ σ δ) = 1 / σ :=
  klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_bgPDFReal hσ μ δ)

/-- Tail rate of the inverse-gamma density (`0 < a`, `0 < r`): `-deriv (Real.log ∘
inverseGammaPDFReal a r) x → 0`. -/
theorem tendsto_neg_deriv_log_inverseGammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.inverseGammaPDFReal a r) x)
      atTop (𝓝 0) := by
  have hev : ∀ᶠ x in atTop, -deriv (Real.log ∘ TauCeti.Probability.inverseGammaPDFReal a r) x =
      (a + 1) / x - r / x ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : (Real.log ∘ TauCeti.Probability.inverseGammaPDFReal a r) =ᶠ[𝓝 x]
        fun y ↦ Real.log (r ^ a / Real.Gamma a) + (-a - 1) * Real.log y - r / y := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp only [Function.comp_apply]
      rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hy,
        Real.log_mul (mul_pos (div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha))
          (Real.rpow_pos_of_pos hy _)).ne' (Real.exp_ne_zero _),
        Real.log_mul (div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha)).ne'
          (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hy, Real.log_exp]; ring
    have hdiv : HasDerivAt (fun y : ℝ ↦ r / y) (-r / x ^ 2) x :=
      ((hasDerivAt_const x r).div (hasDerivAt_id x) hx.ne').congr_deriv (by simp)
    have hderiv : HasDerivAt
        (fun y ↦ Real.log (r ^ a / Real.Gamma a) + (-a - 1) * Real.log y - r / y)
        ((-a - 1) / x - (-r / x ^ 2)) x :=
      (((Real.hasDerivAt_log hx.ne').const_mul (-a - 1)).const_add
        (Real.log (r ^ a / Real.Gamma a)) |>.sub hdiv).congr_deriv (by ring)
    rw [hloc.deriv_eq, hderiv.deriv]; ring
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h1 := tendsto_const_nhds.div_atTop hid (a := a + 1)
  have h2 := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) (a := r)
  have hsub : Tendsto (fun x : ℝ ↦ (a + 1) / x - r / x ^ 2) atTop (𝓝 0) := by
    simpa only [sub_zero] using h1.sub h2
  exact hsub.congr' (hev.mono fun _ h ↦ h.symm)

/-- Tail rate of the log-normal density (`0 < v`): `-deriv (Real.log ∘ logNormalPDFReal m v) x
→ 0`. -/
theorem tendsto_neg_deriv_log_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.logNormalPDFReal m v) x)
      atTop (𝓝 0) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hev : ∀ᶠ x in atTop, -deriv (Real.log ∘ TauCeti.Probability.logNormalPDFReal m v) x =
      1 / x + (Real.log x - m) / ((v : ℝ) * x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : (Real.log ∘ TauCeti.Probability.logNormalPDFReal m v) =ᶠ[𝓝 x]
        fun y ↦ -Real.log (√(2 * Real.pi * v)) - Real.log y -
          (Real.log y - m) ^ 2 / (2 * (v : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp only [Function.comp_apply]
      rw [TauCeti.Probability.logNormalPDFReal_of_pos hy m v,
        Real.log_mul (inv_ne_zero (mul_pos hy (Real.sqrt_pos.mpr (by positivity))).ne')
          (Real.exp_ne_zero _),
        Real.log_inv, Real.log_mul hy.ne' (Real.sqrt_pos.mpr (by positivity)).ne', Real.log_exp]
      ring
    have hlog := Real.hasDerivAt_log hx.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ (Real.log y - m) ^ 2 / (2 * (v : ℝ)))
        (2 * (Real.log x - m) * x⁻¹ / (2 * (v : ℝ))) x :=
      (((hlog.sub_const m).pow 2).div_const (2 * (v : ℝ))).congr_deriv (by simp)
    have hderiv : HasDerivAt (fun y ↦ -Real.log (√(2 * Real.pi * v)) - Real.log y -
        (Real.log y - m) ^ 2 / (2 * (v : ℝ)))
        (-x⁻¹ - 2 * (Real.log x - m) * x⁻¹ / (2 * (v : ℝ))) x :=
      ((hlog.const_sub (-Real.log (√(2 * Real.pi * v)))).sub hsq).congr_deriv (by ring)
    rw [hloc.deriv_eq, hderiv.deriv]; field_simp [hvpos.ne', hx.ne']; ring
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h1 := tendsto_const_nhds.div_atTop hid (a := (1 : ℝ))
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / ((v : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [pow_one, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop v 0 1 hvpos.ne'
  have hm_div := tendsto_const_nhds.div_atTop (hid.const_mul_atTop hvpos) (a := m)
  have h2 : Tendsto (fun x : ℝ ↦ (Real.log x - m) / ((v : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [sub_div, sub_zero] using hlog_div.sub hm_div
  have hadd : Tendsto (fun x : ℝ ↦ 1 / x + (Real.log x - m) / ((v : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact hadd.congr' (hev.mono fun _ h ↦ h.symm)

/-- Tail rate of the generalized Pareto density (`0 < s`, `0 < ξ`): `-deriv (Real.log ∘
generalizedParetoPDFReal s ξ) x → 0`. (Note: for `ξ = 0`, generalized Pareto is exponential with
rate `1 / s`, while for `ξ < 0` its support is bounded above by `-s / ξ`.) -/
theorem tendsto_neg_deriv_log_generalizedParetoPDFReal {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.generalizedParetoPDFReal s ξ) x)
      atTop (𝓝 0) := by
  have hev : ∀ᶠ x in atTop,
      -deriv (Real.log ∘ TauCeti.Probability.generalizedParetoPDFReal s ξ) x =
        (1 + ξ) / (s + ξ * x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : (Real.log ∘ TauCeti.Probability.generalizedParetoPDFReal s ξ) =ᶠ[𝓝 x]
        fun y ↦ (-ξ⁻¹ - 1) * Real.log (1 + ξ * y / s) - Real.log s := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp only [Function.comp_apply]
      have hb : 0 < 1 + ξ * y / s := by positivity
      rw [TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hξ.ne' hy hb,
        Real.log_div (Real.rpow_pos_of_pos hb _).ne' hs.ne', Real.log_rpow hb]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + ξ * y / s) (ξ / s) x :=
      ((((hasDerivAt_id x).const_mul ξ).div_const s).const_add 1).congr_deriv (by simp)
    have hb : 0 < 1 + ξ * x / s := by positivity
    have hderiv : HasDerivAt (fun y ↦ (-ξ⁻¹ - 1) * Real.log (1 + ξ * y / s) - Real.log s)
        ((-ξ⁻¹ - 1) * ((1 + ξ * x / s)⁻¹ * (ξ / s))) x :=
      (((Real.hasDerivAt_log hb.ne').comp x hlin).const_mul (-ξ⁻¹ - 1)).sub_const (Real.log s)
    rw [hloc.deriv_eq, hderiv.deriv]; field_simp [hs.ne', hξ.ne']; ring
  exact (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop
    (tendsto_id.const_mul_atTop hξ))).congr' (hev.mono fun _ h ↦ h.symm)

/-- Tail rate of the exponential density (`0 < r`): `-deriv (Real.log ∘ exponentialPDFReal r) x
→ r`. In particular, for `r = 1 / σ` the rate is `1 / σ`. -/
theorem tendsto_neg_deriv_log_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ ProbabilityTheory.exponentialPDFReal r) x)
      atTop (𝓝 r) := by
  have hev : ∀ᶠ x in atTop, -deriv (Real.log ∘ ProbabilityTheory.exponentialPDFReal r) x = r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : (Real.log ∘ ProbabilityTheory.exponentialPDFReal r) =ᶠ[𝓝 x]
        fun y ↦ Real.log r - r * y := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp only [Function.comp_apply]
      rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, ite_eq_left hy.le]
      simp [Real.rpow_one, Real.Gamma_one, Real.log_mul hr.ne' (Real.exp_ne_zero _)]; ring
    have hderiv : HasDerivAt (fun y : ℝ ↦ Real.log r - r * y) (-r) x :=
      ((hasDerivAt_id x).const_mul r).const_sub (Real.log r) |>.congr_deriv (by simp)
    rw [hloc.deriv_eq, hderiv.deriv, neg_neg]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Tail rate of the Gaussian density (`v ≠ 0`): `-deriv (Real.log ∘ gaussianPDFReal m v) x →
+∞`. -/
theorem tendsto_neg_deriv_log_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ ProbabilityTheory.gaussianPDFReal m v) x)
      atTop atTop := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have heq : (fun x ↦ -deriv (Real.log ∘ ProbabilityTheory.gaussianPDFReal m v) x) =
      fun x ↦ (x - m) / (v : ℝ) := by
    ext x
    have hlog_eq : Real.log ∘ ProbabilityTheory.gaussianPDFReal m v =
        fun y ↦ -Real.log (√(2 * Real.pi * v)) - (y - m) ^ 2 / (2 * (v : ℝ)) := by
      ext y; dsimp only [Function.comp_apply]
      rw [ProbabilityTheory.gaussianPDFReal,
        Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_ne_zero _),
        Real.log_inv, Real.log_exp]; ring
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2 / (2 * (v : ℝ)))
        (2 * (x - m) / (2 * (v : ℝ))) x :=
      ((((hasDerivAt_id x).sub_const m).pow 2).div_const (2 * (v : ℝ))).congr_deriv (by simp)
    have hderiv : HasDerivAt
        (fun y ↦ -Real.log (√(2 * Real.pi * v)) - (y - m) ^ 2 / (2 * (v : ℝ)))
        (-(2 * (x - m) / (2 * (v : ℝ)))) x :=
      (hsq.const_sub (-Real.log (√(2 * Real.pi * v)))).congr_deriv (by ring)
    rw [hlog_eq, hderiv.deriv]; field_simp [hvpos.ne']
  rw [heq]; exact (tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hvpos

private lemma weibullPDFReal_eventually_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ x in atTop, 0 < TauCeti.Probability.weibullPDFReal α σ x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [TauCeti.Probability.weibullPDFReal_of_pos hα hσ hx]; positivity

private lemma weibullPDFReal_eventually_differentiableAt {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ x in atTop, DifferentiableAt ℝ (TauCeti.Probability.weibullPDFReal α σ) x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hloc : TauCeti.Probability.weibullPDFReal α σ =ᶠ[𝓝 x]
      fun y ↦ (α / σ) * (y / σ) ^ (α - 1) * Real.exp (-(y / σ) ^ α) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact TauCeti.Probability.weibullPDFReal_of_pos hα hσ hy
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / σ) (1 / σ) x := by
    simpa using (hasDerivAt_id x).div_const σ
  have hp1 : DifferentiableAt ℝ (fun y : ℝ ↦ (y / σ) ^ (α - 1)) x :=
    (hdiv.rpow_const (p := α - 1) (Or.inl (div_pos hx hσ).ne')).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun y : ℝ ↦ Real.exp (-(y / σ) ^ α)) x :=
    (hdiv.rpow_const (p := α) (Or.inl (div_pos hx hσ).ne')).neg.exp.differentiableAt
  exact ((hp1.const_mul (α / σ)).mul hp2).congr_of_eventuallyEq hloc

private lemma neg_deriv_log_weibullPDFReal_eventually {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ x in atTop, -deriv (Real.log ∘ TauCeti.Probability.weibullPDFReal α σ) x =
      (α / σ) * (x / σ) ^ (α - 1) - (α - 1) / x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hloc : (Real.log ∘ TauCeti.Probability.weibullPDFReal α σ) =ᶠ[𝓝 x]
      fun y ↦ Real.log (α / σ) + (α - 1) * (Real.log y - Real.log σ) - (y / σ) ^ α := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    dsimp only [Function.comp_apply]
    rw [TauCeti.Probability.weibullPDFReal_of_pos hα hσ hy,
      Real.log_mul (mul_pos (div_pos hα hσ) (Real.rpow_pos_of_pos (div_pos hy hσ) _)).ne'
        (Real.exp_ne_zero _),
      Real.log_mul (div_pos hα hσ).ne' (Real.rpow_pos_of_pos (div_pos hy hσ) _).ne',
      Real.log_rpow (div_pos hy hσ), Real.log_div hy.ne' hσ.ne', Real.log_exp]; ring
  have hlog : HasDerivAt (fun y : ℝ ↦ (α - 1) * (Real.log y - Real.log σ)) ((α - 1) / x) x :=
    (((Real.hasDerivAt_log hx.ne').sub_const (Real.log σ)).const_mul (α - 1)).congr_deriv
      (by ring)
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / σ) (1 / σ) x := by
    simpa using (hasDerivAt_id x).div_const σ
  have hpow : HasDerivAt (fun y : ℝ ↦ (y / σ) ^ α) ((α / σ) * (x / σ) ^ (α - 1)) x :=
    (hdiv.rpow_const (Or.inl (div_pos hx hσ).ne')).congr_deriv (by ring)
  have hderiv : HasDerivAt
      (fun y ↦ Real.log (α / σ) + (α - 1) * (Real.log y - Real.log σ) - (y / σ) ^ α)
      ((α - 1) / x - (α / σ) * (x / σ) ^ (α - 1)) x :=
    ((hlog.const_add (Real.log (α / σ))).sub hpow).congr_deriv (by ring)
  rw [hloc.deriv_eq, hderiv.deriv]; ring

/-- Tail rate of the Weibull density for `0 < α < 1`: tends to `0`. -/
theorem tendsto_neg_deriv_log_weibullPDFReal_lt_one {α σ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hσ : 0 < σ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.weibullPDFReal α σ) x)
      atTop (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ ↦ (x / σ) ^ (α - 1)) atTop (𝓝 0) := by
    have hcomp := (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp
      (tendsto_id.atTop_div_const hσ)
    convert hcomp using 2 with x; simp [neg_sub]
  have h1 : Tendsto (fun x : ℝ ↦ (α / σ) * (x / σ) ^ (α - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrpow.const_mul (α / σ)
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h2 := tendsto_const_nhds.div_atTop hid (a := α - 1)
  have hsub : Tendsto (fun x : ℝ ↦ (α / σ) * (x / σ) ^ (α - 1) - (α - 1) / x) atTop (𝓝 0) := by
    simpa only [sub_zero] using h1.sub h2
  exact hsub.congr' ((neg_deriv_log_weibullPDFReal_eventually hα hσ).mono fun _ h ↦ h.symm)

/-- Tail rate of the Weibull density for `α = 1`: tends to `1 / σ`. -/
theorem tendsto_neg_deriv_log_weibullPDFReal_one {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.weibullPDFReal 1 σ) x)
      atTop (𝓝 (1 / σ)) := by
  have hev : ∀ᶠ x in atTop,
      -deriv (Real.log ∘ TauCeti.Probability.weibullPDFReal 1 σ) x = 1 / σ := by
    filter_upwards [neg_deriv_log_weibullPDFReal_eventually zero_lt_one hσ] with x hx
    rw [hx]; simp
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Tail rate of the Weibull density for `1 < α`: tends to `+∞`. -/
theorem tendsto_neg_deriv_log_weibullPDFReal_gt_one {α σ : ℝ} (hα1 : 1 < α) (hσ : 0 < σ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ TauCeti.Probability.weibullPDFReal α σ) x)
      atTop atTop := by
  have hα : 0 < α := zero_lt_one.trans hα1
  have h1 : Tendsto (fun x : ℝ ↦ (α / σ) * (x / σ) ^ (α - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp
      (tendsto_id.atTop_div_const hσ)).const_mul_atTop (div_pos hα hσ)
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h2 := (tendsto_const_nhds.div_atTop hid (a := α - 1)).neg
  have hsub : Tendsto (fun x : ℝ ↦ (α / σ) * (x / σ) ^ (α - 1) - (α - 1) / x) atTop atTop := by
    simpa only [sub_eq_add_neg, neg_zero] using h1.atTop_add h2
  exact hsub.congr' ((neg_deriv_log_weibullPDFReal_eventually hα hσ).mono fun _ h ↦ h.symm)

/-- Quadratic-tilted Weibull tail rate (`0 < α < 1`): multiplying `weibullPDFReal α σ` by any
positive quadratic `(c₀ + (c₁ + c₂ * x)^2) / Z` preserves the tail rate `0`. -/
theorem tendsto_neg_deriv_log_quadTilted_weibullPDFReal_lt_one {α σ c₀ c₁ c₂ Z : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hZ : 0 < Z) :
    Tendsto (fun x ↦ -deriv (Real.log ∘
        fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * TauCeti.Probability.weibullPDFReal α σ y / Z) x)
      atTop (𝓝 0) :=
  tendsto_neg_deriv_log_quad_tilted_nhds hc₀ hZ (weibullPDFReal_eventually_pos hα hσ)
    (weibullPDFReal_eventually_differentiableAt hα hσ)
    (tendsto_neg_deriv_log_weibullPDFReal_lt_one hα hα1 hσ)

/-- Quadratic-tilted Weibull tail rate (`α = 1`): preserves the tail rate `1 / σ`. -/
theorem tendsto_neg_deriv_log_quadTilted_weibullPDFReal_one {σ c₀ c₁ c₂ Z : ℝ}
    (hσ : 0 < σ) (hc₀ : 0 < c₀) (hZ : 0 < Z) :
    Tendsto (fun x ↦ -deriv (Real.log ∘
        fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * TauCeti.Probability.weibullPDFReal 1 σ y / Z) x)
      atTop (𝓝 (1 / σ)) :=
  tendsto_neg_deriv_log_quad_tilted_nhds hc₀ hZ (weibullPDFReal_eventually_pos zero_lt_one hσ)
    (weibullPDFReal_eventually_differentiableAt zero_lt_one hσ)
    (tendsto_neg_deriv_log_weibullPDFReal_one hσ)

/-- Quadratic-tilted Weibull tail rate (`1 < α`): preserves the tail rate `+∞`. -/
theorem tendsto_neg_deriv_log_quadTilted_weibullPDFReal_gt_one {α σ c₀ c₁ c₂ Z : ℝ}
    (hα1 : 1 < α) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hZ : 0 < Z) :
    Tendsto (fun x ↦ -deriv (Real.log ∘
        fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) * TauCeti.Probability.weibullPDFReal α σ y / Z) x)
      atTop atTop :=
  tendsto_neg_deriv_log_quad_tilted_atTop hc₀ hZ
    (weibullPDFReal_eventually_pos (zero_lt_one.trans hα1) hσ)
    (weibullPDFReal_eventually_differentiableAt (zero_lt_one.trans hα1) hσ)
    (tendsto_neg_deriv_log_weibullPDFReal_gt_one hα1 hσ)

/-- Tail rate of the Gamma density (`0 < α`, `0 < σ`) at rate `1 / σ`: tends to `1 / σ`. -/
theorem tendsto_neg_deriv_log_gammaPDFReal {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Tendsto (fun x ↦ -deriv (Real.log ∘ ProbabilityTheory.gammaPDFReal α (1 / σ)) x)
      atTop (𝓝 (1 / σ)) := by
  have hr : 0 < 1 / σ := one_div_pos.mpr hσ
  have hev : ∀ᶠ x in atTop,
      -deriv (Real.log ∘ ProbabilityTheory.gammaPDFReal α (1 / σ)) x =
        1 / σ - (α - 1) / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : (Real.log ∘ ProbabilityTheory.gammaPDFReal α (1 / σ)) =ᶠ[𝓝 x]
        fun y ↦ Real.log ((1 / σ) ^ α / Real.Gamma α) + (α - 1) * Real.log y - (1 / σ) * y := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      dsimp only [Function.comp_apply]
      rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hy.le,
        Real.log_mul (mul_pos (div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos hα))
          (Real.rpow_pos_of_pos hy _)).ne' (Real.exp_ne_zero _),
        Real.log_mul (div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos hα)).ne'
          (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hy, Real.log_exp]; ring
    have hlog := (Real.hasDerivAt_log hx.ne').const_mul (α - 1)
    have hlin : HasDerivAt (fun y : ℝ ↦ (1 / σ) * y) (1 / σ) x :=
      ((hasDerivAt_id x).const_mul (1 / σ)).congr_deriv (by ring)
    have hderiv : HasDerivAt
        (fun y ↦ Real.log ((1 / σ) ^ α / Real.Gamma α) + (α - 1) * Real.log y - (1 / σ) * y)
        ((α - 1) * x⁻¹ - (1 / σ)) x :=
      ((hlog.const_add (Real.log ((1 / σ) ^ α / Real.Gamma α))).sub hlin).congr_deriv (by ring)
    rw [hloc.deriv_eq, hderiv.deriv]; ring
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h2 := tendsto_const_nhds.div_atTop hid (a := α - 1)
  have hsub : Tendsto (fun x : ℝ ↦ 1 / σ - (α - 1) / x) atTop (𝓝 (1 / σ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / σ)).sub h2
  exact hsub.congr' (hev.mono fun _ h ↦ h.symm)

/-- Quadratic-tilted Gamma tail rate (`0 < α`, `0 < σ`): multiplying `gammaPDFReal α (1 / σ)` by
any positive quadratic `(c₀ + (c₁ + c₂ * x)^2) / Z` preserves the tail rate `1 / σ`. -/
theorem tendsto_neg_deriv_log_quadTilted_gammaPDFReal {α σ c₀ c₁ c₂ Z : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hZ : 0 < Z) :
    Tendsto (fun x ↦ -deriv (Real.log ∘
        fun y ↦ (c₀ + (c₁ + c₂ * y) ^ 2) *
          ProbabilityTheory.gammaPDFReal α (1 / σ) y / Z) x)
      atTop (𝓝 (1 / σ)) := by
  have hr : 0 < 1 / σ := one_div_pos.mpr hσ
  have hpos : ∀ᶠ x in atTop, 0 < ProbabilityTheory.gammaPDFReal α (1 / σ) x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ProbabilityTheory.gammaPDFReal_pos hα hr hx
  have hdiff : ∀ᶠ x in atTop, DifferentiableAt ℝ (ProbabilityTheory.gammaPDFReal α (1 / σ)) x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hloc : ProbabilityTheory.gammaPDFReal α (1 / σ) =ᶠ[𝓝 x]
        fun y ↦ (1 / σ) ^ α / Real.Gamma α * y ^ (α - 1) * Real.exp (-(1 / σ * y)) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hy.le]
    have hp1 : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (α - 1)) x :=
      ((hasDerivAt_id x).rpow_const (p := α - 1) (Or.inl hx.ne')).differentiableAt
    have hp2 : DifferentiableAt ℝ (fun y : ℝ ↦ Real.exp (-(1 / σ * y))) x := by fun_prop
    exact ((hp1.const_mul ((1 / σ) ^ α / Real.Gamma α)).mul hp2).congr_of_eventuallyEq hloc
  exact tendsto_neg_deriv_log_quad_tilted_nhds hc₀ hZ hpos hdiff
    (tendsto_neg_deriv_log_gammaPDFReal hα hσ)

/-- Exact `klugmanRate` comparison witnesses across heavy-, medium-, and light-tailed densities:
`0 = τ_{InvGamma} = τ_{LogNorm} = τ_{GenPareto(ξ>0)} = τ_{BWeibull(α<1)} < 1/σ = τ_{BG} =`
`τ_{BWeibull(α=1)} = τ_{BGamma} = τ_{exp(1/σ)}` (with `+∞` rates for `α > 1` Weibull and
Gaussian recorded as `atTop` limits above). -/
theorem klugmanRate_comparisons {a r m s ξ α σ c₀ c₁ c₂ Z : ℝ} {v : ℝ≥0}
    (ha : 0 < a) (hr : 0 < r) (hv : v ≠ 0) (hs : 0 < s) (hξ : 0 < ξ)
    (hα : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hZ : 0 < Z) (μ δ : ℝ) :
    klugmanRate (TauCeti.Probability.inverseGammaPDFReal a r) = 0 ∧
      klugmanRate (TauCeti.Probability.logNormalPDFReal m v) = 0 ∧
      klugmanRate (TauCeti.Probability.generalizedParetoPDFReal s ξ) = 0 ∧
      klugmanRate (fun y ↦
        (c₀ + (c₁ + c₂ * y) ^ 2) * TauCeti.Probability.weibullPDFReal α σ y / Z) = 0 ∧
      klugmanRate (bgPDFReal μ σ δ) = 1 / σ ∧
      klugmanRate (fun y ↦
        (c₀ + (c₁ + c₂ * y) ^ 2) * TauCeti.Probability.weibullPDFReal 1 σ y / Z) = 1 / σ ∧
      klugmanRate (fun y ↦
        (c₀ + (c₁ + c₂ * y) ^ 2) * ProbabilityTheory.gammaPDFReal a (1 / σ) y / Z) = 1 / σ ∧
      klugmanRate (ProbabilityTheory.exponentialPDFReal (1 / σ)) = 1 / σ ∧
      (0 : ℝ) < 1 / σ := by
  refine ⟨klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_inverseGammaPDFReal ha hr),
    klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_logNormalPDFReal m hv),
    klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_generalizedParetoPDFReal hs hξ),
    klugmanRate_eq_of_tendsto
      (tendsto_neg_deriv_log_quadTilted_weibullPDFReal_lt_one hα hα1 hσ hc₀ hZ),
    klugmanRate_bgPDFReal hσ μ δ,
    klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_quadTilted_weibullPDFReal_one hσ hc₀ hZ),
    klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_quadTilted_gammaPDFReal ha hσ hc₀ hZ),
    klugmanRate_eq_of_tendsto (tendsto_neg_deriv_log_exponentialPDFReal (one_div_pos.mpr hσ)),
    one_div_pos.mpr hσ⟩

end Papers.arxiv_2106_10398
end
