module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Ander Gray, "Why the
   1-Wasserstein distance is the area between the two marginal CDFs", arXiv:2111.03570,
   https://arxiv.org/abs/2111.03570. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2111_03570.CopulaTransport
public import Papers.arxiv_2111_03570.SupportBounds
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.StochasticOrder

/-!
# First-Order Stochastic Dominance and the 1-Wasserstein Distance

This module formalizes Section 3 of Marco De Angelis and Ander Gray, *"Why the 1-Wasserstein
distance is the area between the two marginal CDFs"* (`arXiv:2111.03570v1`), together with formal
counterexamples for the two mathematical errata in that section, proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2111_03570.QuantileDominates`,
  `Papers.arxiv_2111_03570.WeakQuantileDominates`,
  `Papers.arxiv_2111_03570.StochasticDominates`,
  `Papers.arxiv_2111_03570.weakQuantileDominates_iff_stochasticDominates`: strict interior
  quantile dominance, weak interior quantile dominance, and pointwise CDF dominance on `ℝ`,
  together with their order properties and coupling characterization.
* `Papers.arxiv_2111_03570.wassersteinOne_eq_lintegral_enorm_quantile_sub`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_copulaCoupling_frechetUpper`: attainment of
  `wassersteinOne` at the Fréchet–Hoeffding upper copula `Copula.frechetUpper` and its `L¹(0, 1)`
  quantile representation.
* `Papers.arxiv_2111_03570.wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates`,
  `Papers.arxiv_2111_03570.wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates`,
  `Papers.arxiv_2111_03570.wassersteinOne_toReal_eq_sub_of_weakQuantileDominates`,
  `Papers.arxiv_2111_03570.prop_dominance`,
  `Papers.arxiv_2111_03570.integral_id_le_of_weakQuantileDominates`,
  `Papers.arxiv_2111_03570.integral_id_lt_of_quantileDominates`: unconditional extended-real
  and repaired finite-mean formulas `W₁(μ, ν) = 𝔼[X] - 𝔼[Y]` under stochastic dominance.
* `Papers.arxiv_2111_03570.not_integrable_id_paretoMeasure_one`,
  `Papers.arxiv_2111_03570.not_integrable_id_shift_paretoMeasure_one`,
  `Papers.arxiv_2111_03570.quantile_paretoMeasure_one_one`,
  `Papers.arxiv_2111_03570.quantile_shift_paretoMeasure_one_one`,
  `Papers.arxiv_2111_03570.erratum_prop_dominance_infinite_mean`: counterexample to the
  unguarded finite-mean claim on `Pareto(1, 1)` and its unit shift `Pareto(1, 1) + 1`, where
  strict dominance holds and `W₁(μ, ν) = 1`, yet both first moments diverge (`Integrable id` fails
  for both marginals).
* `Papers.arxiv_2111_03570.erratum_def_dominance_boundary_zero`,
  `Papers.arxiv_2111_03570.erratum_def_dominance_ereal_boundary_zero`,
  `Papers.arxiv_2111_03570.erratum_def_dominance_normal_endpoints`: disproof of the literal
  closed-interval condition `u ∈ [0, 1]` at `u = 0` for all measures (in both `ℝ` and `EReal`)
  and at both `u = 0` and `u = 1` for unbounded-support Gaussians `N(1, 1)` and `N(0, 1)`.
* `Papers.arxiv_2111_03570.nonvacuity_dominance_uniform`: joint non-vacuity witnesses on
  overlapping (`Uniform(1, 4)` vs `Uniform(0, 2)`) and non-overlapping (`Uniform(3, 5)` vs
  `Uniform(0, 1)`) uniform distributions.

## Source correspondence

* Section 2, Theorem 2.1 (`\label{th:main}`, `\label{eq:main_integral}`):
  `wassersteinOne_eq_lintegral_enorm_quantile_sub`, `wassersteinOne_eq_copulaCoupling_frechetUpper`.
* Section 3, Definition 3.1 (repaired to `u ∈ (0, 1)`): `QuantileDominates`,
  `WeakQuantileDominates`, `StochasticDominates`, `weakQuantileDominates_iff_stochasticDominates`.
* Section 3, Proposition 3.2 (`\label{prop:dominance}`, repaired with `Integrable id` hypotheses):
  `wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates`,
  `wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates`,
  `wassersteinOne_toReal_eq_sub_of_weakQuantileDominates`, `prop_dominance`.

## Formalization notes

* **Erratum 1 (Section 3, Proposition 3.2, `\label{prop:dominance}`)**: The compiled paper asserts
  `W₁(X, Y) = 𝔼[X] - 𝔼[Y]` for any `X ≻ Y` without requiring `𝔼|X| < ∞` and `𝔼|Y| < ∞`. Taking
  `Y ~ Pareto(1, 1)` and `X = Y + 1` gives atomless probability laws with `F_X⁻¹(u) > F_Y⁻¹(u)`
  for all `u ∈ (0, 1)` and `W₁(X, Y) = 1 < ∞`, while `𝔼[X] = 𝔼[Y] = +∞` (formalized in
  `erratum_prop_dominance_infinite_mean`).
* **Erratum 2 (Section 3, Definition 3.1)**: The compiled paper defines `X ≻ Y` by
  `F_X⁻¹(u) > F_Y⁻¹(u)` for all `u ∈ [0, 1]`. At `u = 0`, `{x ∈ ℝ : F(x) ≥ 0} = ℝ` for every
  law, so `F_X⁻¹(0) = F_Y⁻¹(0)` (`-∞` in `EReal`, and the junk value `0` in `ℝ`); at `u = 1`, for
  unbounded-support laws such as `X ~ N(1, 1)` and `Y ~ N(0, 1)`, `{x ∈ ℝ : F(x) ≥ 1} = ∅`, so
  `F_X⁻¹(1) = F_Y⁻¹(1)` (`+∞` in `EReal`, and `0` in `ℝ`) even though strict dominance holds on
  `(0, 1)` and `W₁(X, Y) = 1` (formalized in `erratum_def_dominance_boundary_zero`,
  `erratum_def_dominance_ereal_boundary_zero`, and `erratum_def_dominance_normal_endpoints`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_03570

/-! ### 1. First-Order Quantile and CDF Stochastic Dominance -/

/-- Strict interior first-order quantile stochastic dominance: `μ` strictly dominates `ν` when
`ν.quantile u < μ.quantile u` for every probability level `u ∈ (0, 1)`. -/
def QuantileDominates (μ ν : Measure ℝ) : Prop :=
  ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u < μ.quantile u

/-- Definitional unfolding of `QuantileDominates`. -/
theorem quantileDominates_def (μ ν : Measure ℝ) :
    QuantileDominates μ ν ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u < μ.quantile u :=
  Iff.rfl

/-- Characterization of `QuantileDominates` via pointwise strict inequality of interior
quantiles. -/
@[simp, grind =]
theorem quantileDominates_iff (μ ν : Measure ℝ) :
    QuantileDominates μ ν ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u < μ.quantile u :=
  Iff.rfl

/-- Weak interior first-order quantile stochastic dominance: `μ` weakly dominates `ν` when
`ν.quantile u ≤ μ.quantile u` for every probability level `u ∈ (0, 1)`. -/
def WeakQuantileDominates (μ ν : Measure ℝ) : Prop :=
  ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u ≤ μ.quantile u

/-- Definitional unfolding of `WeakQuantileDominates`. -/
theorem weakQuantileDominates_def (μ ν : Measure ℝ) :
    WeakQuantileDominates μ ν ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u ≤ μ.quantile u :=
  Iff.rfl

/-- Characterization of `WeakQuantileDominates` via pointwise inequality of interior
quantiles. -/
@[simp, grind =]
theorem weakQuantileDominates_iff (μ ν : Measure ℝ) :
    WeakQuantileDominates μ ν ↔ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν.quantile u ≤ μ.quantile u :=
  Iff.rfl

/-- Classical first-order stochastic dominance in terms of cumulative distribution functions:
`μ` stochastically dominates `ν` when `cdf μ x ≤ cdf ν x` for all `x ∈ ℝ`. -/
def StochasticDominates (μ ν : Measure ℝ) : Prop :=
  ∀ x : ℝ, cdf μ x ≤ cdf ν x

/-- Definitional unfolding of `StochasticDominates`. -/
theorem stochasticDominates_def (μ ν : Measure ℝ) :
    StochasticDominates μ ν ↔ ∀ x : ℝ, cdf μ x ≤ cdf ν x :=
  Iff.rfl

/-- Characterization of `StochasticDominates` via reversed pointwise inequality of cumulative
distribution functions. -/
@[simp, grind =]
theorem stochasticDominates_iff (μ ν : Measure ℝ) :
    StochasticDominates μ ν ↔ ∀ x : ℝ, cdf μ x ≤ cdf ν x :=
  Iff.rfl

/-- Strict interior quantile dominance implies weak interior quantile dominance. -/
theorem QuantileDominates.weak {μ ν : Measure ℝ} (h : QuantileDominates μ ν) :
    WeakQuantileDominates μ ν :=
  fun u hu ↦ (h u hu).le

/-- Weak interior quantile dominance is equivalent to classical first-order CDF stochastic
dominance. -/
theorem weakQuantileDominates_iff_stochasticDominates (μ ν : Measure ℝ) :
    WeakQuantileDominates μ ν ↔ StochasticDominates μ ν := by
  rw [weakQuantileDominates_def, stochasticDominates_def,
    Measure.cdf_le_iff_quantile_le ν μ]
  simp [Set.mem_Ioo]

/-- Strict interior quantile dominance implies classical first-order CDF stochastic dominance. -/
theorem QuantileDominates.stochastic {μ ν : Measure ℝ} (h : QuantileDominates μ ν) :
    StochasticDominates μ ν :=
  (weakQuantileDominates_iff_stochasticDominates μ ν).mp h.weak

/-- Weak interior quantile dominance is reflexive. -/
theorem WeakQuantileDominates.refl (μ : Measure ℝ) : WeakQuantileDominates μ μ :=
  fun _ _ ↦ le_rfl

/-- Weak interior quantile dominance is transitive. -/
theorem WeakQuantileDominates.trans {μ ν ρ : Measure ℝ}
    (hμν : WeakQuantileDominates μ ν) (hνρ : WeakQuantileDominates ν ρ) :
    WeakQuantileDominates μ ρ :=
  fun u hu ↦ (hνρ u hu).trans (hμν u hu)

/-- Strict interior quantile dominance is irreflexive. -/
theorem QuantileDominates.irrefl (μ : Measure ℝ) : ¬ QuantileDominates μ μ :=
  fun h ↦ lt_irrefl _ (h (1 / 2) ⟨by norm_num, by norm_num⟩)

/-- Strict interior quantile dominance is transitive. -/
theorem QuantileDominates.trans {μ ν ρ : Measure ℝ}
    (hμν : QuantileDominates μ ν) (hνρ : QuantileDominates ν ρ) :
    QuantileDominates μ ρ :=
  fun u hu ↦ (hνρ u hu).trans (hμν u hu)

/-- Strict interior quantile dominance is asymmetric. -/
theorem QuantileDominates.asymm {μ ν : Measure ℝ}
    (hμν : QuantileDominates μ ν) : ¬ QuantileDominates ν μ :=
  fun hνμ ↦ QuantileDominates.irrefl μ (hμν.trans hνμ)

/-- Classical first-order CDF stochastic dominance is reflexive. -/
theorem StochasticDominates.refl (μ : Measure ℝ) : StochasticDominates μ μ :=
  fun _ ↦ le_rfl

/-- Classical first-order CDF stochastic dominance is transitive. -/
theorem StochasticDominates.trans {μ ν ρ : Measure ℝ}
    (hμν : StochasticDominates μ ν) (hνρ : StochasticDominates ν ρ) :
    StochasticDominates μ ρ :=
  fun x ↦ (hμν x).trans (hνρ x)

/-- Two real probability laws that mutually dominate one another are equal. -/
theorem StochasticDominates.antisymm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : StochasticDominates μ ν) (hνμ : StochasticDominates ν μ) : μ = ν :=
  Measure.eq_of_cdf_le_cdf_le μ ν hνμ hμν

/-- Coupling characterization of weak stochastic dominance: `WeakQuantileDominates μ ν` holds
if and only if `μ` and `ν` admit a coupling concentrated on `{(x, y) : y ≤ x}`. -/
theorem exists_isCoupling_ae_snd_le_fst_iff_weakQuantileDominates (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.2 ≤ z.1) ↔
      WeakQuantileDominates μ ν := by
  rw [weakQuantileDominates_iff_stochasticDominates, stochasticDominates_def,
    ← Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le ν μ]
  constructor
  · rintro ⟨π, hπ, hae⟩
    refine ⟨π.map Prod.swap, hπ.swap, ?_⟩
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_le measurable_fst measurable_snd)).mpr hae
  · rintro ⟨π', hπ', hae⟩
    refine ⟨π'.map Prod.swap, hπ'.swap, ?_⟩
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_le measurable_snd measurable_fst)).mpr hae

/-- Under weak quantile dominance, the Fréchet–Hoeffding upper copula coupling is concentrated
almost surely on `{(x, y) : y ≤ x}`. -/
theorem ae_snd_le_fst_copulaCoupling_frechetUpper_of_weakQuantileDominates
    {μ ν : Measure ℝ} (hdom : WeakQuantileDominates μ ν) :
    ∀ᵐ z ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper), z.2 ≤ z.1 := by
  rw [copulaCoupling_frechetUpper_eq_quantileCoupling, Measure.quantileCoupling_def]
  refine (ae_map_iff (μ.measurable_quantile.prodMk ν.measurable_quantile).aemeasurable
    (measurableSet_le measurable_snd measurable_fst)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hdom u hu

/-! ### 2. The 1-Wasserstein Distance Under Stochastic Dominance -/

/-- The `L¹` displacement under the Fréchet–Hoeffding upper copula coupling equals the
`L¹(0, 1)` distance between the marginal quantile functions. -/
theorem lintegral_enorm_sub_copulaCoupling_frechetUpper (μ ν : Measure ℝ) :
    ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  rw [copulaCoupling_frechetUpper_eq_quantileCoupling, Measure.quantileCoupling_def,
    lintegral_map (by fun_prop) (μ.measurable_quantile.prodMk ν.measurable_quantile)]

/-- For any two real probability laws, `wassersteinOne μ ν` equals the `L¹(0, 1)` distance
between their quantile functions. -/
theorem wassersteinOne_eq_lintegral_enorm_quantile_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ := by
  rw [wassersteinOne_def, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
    ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub]

/-- Attainment of the 1-Wasserstein infimum at the Fréchet–Hoeffding upper copula:
`wassersteinOne μ ν` equals the transport cost of `copulaCoupling μ ν Copula.frechetUpper`. -/
theorem wassersteinOne_eq_copulaCoupling_frechetUpper
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOne μ ν =
      ∫⁻ z, ‖z.1 - z.2‖ₑ ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper) :=
  (wassersteinOne_eq_lintegral_enorm_quantile_sub μ ν).trans
    (lintegral_enorm_sub_copulaCoupling_frechetUpper μ ν).symm

/-- Bochner integral identity for the expected `L¹` displacement under the Fréchet–Hoeffding
upper copula coupling in terms of the marginal quantile functions on `(0, 1)`. -/
theorem integral_abs_sub_copulaCoupling_frechetUpper (μ ν : Measure ℝ) :
    ∫ z, |z.1 - z.2| ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper) =
      ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
  rw [copulaCoupling_frechetUpper_eq_quantileCoupling, Measure.quantileCoupling_def,
    integral_map (μ.measurable_quantile.prodMk ν.measurable_quantile).aemeasurable
      (by fun_prop)]

/-- Real-valued quantile `L¹(0, 1)` identity for `wassersteinOne` when both marginals have finite
first moments. -/
theorem wassersteinOne_toReal_eq_integral_abs_quantile_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal =
      ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| := by
  have hπ := isCoupling_copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper
  have hint := integrable_abs_sub_of_isCoupling hμ hν hπ
  have hcongr : (∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ
      ∂copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper) =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1 - z.2|
      ∂copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper :=
    lintegral_congr fun z ↦ Real.eNorm_eq_ofReal_abs _
  rw [wassersteinOne_eq_copulaCoupling_frechetUpper, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    integral_abs_sub_copulaCoupling_frechetUpper]

/-- Unconditional extended-real 1-Wasserstein identity under weak quantile dominance: for any
two probability measures `μ` and `ν` with `WeakQuantileDominates μ ν` (with or without finite
first moments), `wassersteinOne μ ν = ∫⁻ u in (0, 1), ENNReal.ofReal (μ.quantile u - ν.quantile u)`.
-/
theorem wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν) :
    wassersteinOne μ ν =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u - ν.quantile u) := by
  rw [wassersteinOne_eq_lintegral_enorm_quantile_sub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (hdom u hu))]

/-- Unconditional extended-real 1-Wasserstein identity under strict quantile dominance. -/
theorem wassersteinOne_eq_lintegral_quantile_sub_of_quantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : QuantileDominates μ ν) :
    wassersteinOne μ ν =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (μ.quantile u - ν.quantile u) :=
  wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates μ ν hdom.weak

/-- Unconditional extended-real CDF-area identity under weak quantile dominance:
`wassersteinOne μ ν = ∫⁻ t : ℝ, ENNReal.ofReal (cdf ν t - cdf μ t)`. -/
theorem wassersteinOne_eq_lintegral_cdf_sub_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν) :
    wassersteinOne μ ν = ∫⁻ t : ℝ, ENNReal.ofReal (cdf ν t - cdf μ t) := by
  rw [wassersteinOne_def, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  refine lintegral_congr fun t ↦ ?_
  have hcdf : cdf μ t ≤ cdf ν t :=
    (weakQuantileDominates_iff_stochasticDominates μ ν).mp hdom t
  rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcdf)]

/-- Under weak quantile dominance and finite first moments, the extended 1-Wasserstein distance
equals `ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν)`. -/
theorem wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    wassersteinOne μ ν = ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) := by
  rw [wassersteinOne_eq_lintegral_quantile_sub_of_weakQuantileDominates μ ν hdom]
  have hqμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (μ.integrableOn_quantile_iff).mpr hμ
  have hqν : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (ν.integrableOn_quantile_iff).mpr hν
  have hqsub : IntegrableOn (fun u : ℝ ↦ μ.quantile u - ν.quantile u) (Set.Ioo (0 : ℝ) 1) :=
    hqμ.sub hqν
  have hnonneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      0 ≤ μ.quantile u - ν.quantile u :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ sub_nonneg.mpr (hdom u hu)
  rw [← ofReal_integral_eq_lintegral_ofReal hqsub hnonneg,
    integral_sub hqμ hqν, μ.setIntegral_quantile_eq_integral,
    ν.setIntegral_quantile_eq_integral]

/-- Under strict quantile dominance and finite first moments, the extended 1-Wasserstein distance
equals `ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν)`. -/
theorem wassersteinOne_eq_ofReal_sub
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : QuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    wassersteinOne μ ν = ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) :=
  wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates μ ν hdom.weak hμ hν

/-- First-order weak quantile dominance implies expectation ordering `𝔼[Y] ≤ 𝔼[X]` whenever
both marginals have finite first moments. -/
theorem integral_id_le_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ y, y ∂ν ≤ ∫ x, x ∂μ := by
  rw [← ν.setIntegral_quantile_eq_integral, ← μ.setIntegral_quantile_eq_integral]
  exact integral_mono_ae ((ν.integrableOn_quantile_iff).mpr hν)
    ((μ.integrableOn_quantile_iff).mpr hμ)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hdom u hu)

/-- Strict interior quantile dominance implies strict expectation ordering `𝔼[Y] < 𝔼[X]`
whenever both marginals have finite first moments. -/
theorem integral_id_lt_of_quantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : QuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ y, y ∂ν < ∫ x, x ∂μ := by
  have hqμ : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (μ.integrableOn_quantile_iff).mpr hμ
  have hqν : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) :=
    (ν.integrableOn_quantile_iff).mpr hν
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun u : ℝ ↦ μ.quantile u - ν.quantile u) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ sub_nonneg.mpr (hdom u hu).le
  have hpos_int : 0 < ∫ u in Set.Ioo (0 : ℝ) 1, (μ.quantile u - ν.quantile u) := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg (hqμ.sub hqν)]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (fun u : ℝ ↦ μ.quantile u - ν.quantile u) :=
      fun u hu ↦ sub_ne_zero.mpr (hdom u hu).ne'
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one]
      exact zero_lt_one
    exact hvol.trans_le (measure_mono hsub)
  rw [integral_sub hqμ hqν, μ.setIntegral_quantile_eq_integral,
    ν.setIntegral_quantile_eq_integral] at hpos_int
  linarith

/-- Repaired 1-Wasserstein identity under weak quantile dominance: when `μ` and `ν` are real
probability laws with finite first moments and `WeakQuantileDominates μ ν`, the real-valued
1-Wasserstein distance equals `𝔼[X] - 𝔼[Y]`. -/
theorem wassersteinOne_toReal_eq_sub_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal = ∫ x, x ∂μ - ∫ y, y ∂ν := by
  rw [wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates μ ν hdom hμ hν,
    ENNReal.toReal_ofReal
      (sub_nonneg.mpr (integral_id_le_of_weakQuantileDominates μ ν hdom hμ hν))]

/-- Repaired 1-Wasserstein identity under strict quantile dominance: when `μ` and `ν` are real
probability laws with finite first moments and `QuantileDominates μ ν`, the real-valued
1-Wasserstein distance equals `𝔼[X] - 𝔼[Y]`. -/
theorem prop_dominance
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : QuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (wassersteinOne μ ν).toReal = ∫ x, x ∂μ - ∫ y, y ∂ν :=
  wassersteinOne_toReal_eq_sub_of_weakQuantileDominates μ ν hdom.weak hμ hν

/-- Under weak quantile dominance and finite first moments, the signed area between the two
marginal cumulative distribution functions `∫ (F_ν(t) - F_μ(t)) dt` equals `𝔼[X] - 𝔼[Y]`. -/
theorem integral_cdf_sub_eq_of_weakQuantileDominates
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : WeakQuantileDominates μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ t : ℝ, cdf ν t - cdf μ t) = ∫ x, x ∂μ - ∫ y, y ∂ν := by
  have hmeas : Measurable (fun t : ℝ ↦ cdf ν t - cdf μ t) :=
    (monotone_cdf ν).measurable.sub (monotone_cdf μ).measurable
  have hnonneg : ∀ t : ℝ, 0 ≤ cdf ν t - cdf μ t := fun t ↦
    sub_nonneg.mpr ((weakQuantileDominates_iff_stochasticDominates μ ν).mp hdom t)
  have hint : Integrable (fun t : ℝ ↦ cdf ν t - cdf μ t) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
        (.of_forall hnonneg),
      ← wassersteinOne_eq_lintegral_cdf_sub_of_weakQuantileDominates μ ν hdom,
      wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates μ ν hdom hμ hν]
    exact ENNReal.ofReal_ne_top
  have hof : ENNReal.ofReal (∫ t : ℝ, cdf ν t - cdf μ t) =
      ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg),
      ← wassersteinOne_eq_lintegral_cdf_sub_of_weakQuantileDominates μ ν hdom,
      wassersteinOne_eq_ofReal_sub_of_weakQuantileDominates μ ν hdom hμ hν]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg)
    (sub_nonneg.mpr (integral_id_le_of_weakQuantileDominates μ ν hdom hμ hν))).mp hof

/-! ### 3. Location-Shift Quantiles and Compiled-Source Discrepancy Disproofs -/

private lemma cdf_map_add_const (ν : Measure ℝ) [IsProbabilityMeasure ν] (c x : ℝ) :
    cdf (ν.map (fun y : ℝ ↦ y + c)) x = cdf ν (x - c) := by
  have hprob : IsProbabilityMeasure (ν.map (fun y : ℝ ↦ y + c)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable (fun y : ℝ ↦ y + c)).aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, cdf_eq_real]
  congr 1
  ext y
  simp [le_sub_iff_add_le]

private lemma quantile_map_add_const (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (ν.map (fun y : ℝ ↦ y + c)).quantile u = ν.quantile u + c := by
  set μ := ν.map (fun y : ℝ ↦ y + c)
  refine le_antisymm ?_ ?_
  · rw [μ.quantile_le_iff hu.1 hu.2, cdf_map_add_const, add_sub_cancel_right]
    exact ν.le_cdf_quantile hu.2
  · rw [← le_sub_iff_add_le, ν.quantile_le_iff hu.1 hu.2, ← cdf_map_add_const]
    exact μ.le_cdf_quantile hu.2

private lemma nullSingletonClass_map_add_const (ν : Measure ℝ) [NullSingletonClass ν] (c : ℝ) :
    NullSingletonClass (ν.map (fun y : ℝ ↦ y + c)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have hpre : (fun y : ℝ ↦ y + c) ⁻¹' {x} = {x - c} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_singleton]

/-- Every Pareto distribution has no atoms. -/
theorem nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (ProbabilityTheory.paretoMeasure t r) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

/-- The standard Pareto(1, 1) distribution does not have a finite first moment. -/
theorem not_integrable_id_paretoMeasure_one :
    ¬ Integrable id (ProbabilityTheory.paretoMeasure 1 1) :=
  TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one zero_lt_one le_rfl

/-- The unit-shifted Pareto(1, 1) distribution does not have a finite first moment. -/
theorem not_integrable_id_shift_paretoMeasure_one :
    ¬ Integrable id ((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  intro hint
  have hint' : Integrable (fun y : ℝ ↦ y + 1) (ProbabilityTheory.paretoMeasure 1 1) :=
    (integrable_map_measure aestronglyMeasurable_id
      (by fun_prop : Measurable (fun y : ℝ ↦ y + 1)).aemeasurable).mp hint
  have hid : Integrable id (ProbabilityTheory.paretoMeasure 1 1) := by
    have hsub : (id : ℝ → ℝ) = fun y : ℝ ↦ (y + 1) - 1 := by
      ext y
      simp
    rw [hsub]
    exact hint'.sub (integrable_const (1 : ℝ))
  exact not_integrable_id_paretoMeasure_one hid

/-- Closed-form interior quantile `(1 - u) ^ (-1 : ℝ)` of `Pareto(1, 1)`. -/
theorem quantile_paretoMeasure_one_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.paretoMeasure 1 1).quantile u = (1 - u) ^ (-1 : ℝ) := by
  rw [TauCeti.Probability.quantile_paretoMeasure zero_lt_one zero_lt_one hu]
  norm_num

/-- Closed-form interior quantile `(1 - u) ^ (-1 : ℝ) + 1` of `Pareto(1, 1) + 1`. -/
theorem quantile_shift_paretoMeasure_one_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1)).quantile u =
      (1 - u) ^ (-1 : ℝ) + 1 := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  rw [quantile_map_add_const _ 1 hu, quantile_paretoMeasure_one_one hu]

/-- The unit-shifted Pareto(1, 1) law strictly quantile-dominates Pareto(1, 1) on `(0, 1)`. -/
theorem quantileDominates_shift_paretoMeasure_one :
    QuantileDominates
      ((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1))
      (ProbabilityTheory.paretoMeasure 1 1) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  intro u hu
  rw [quantile_map_add_const _ 1 hu]
  exact lt_add_one _

/-- The 1-Wasserstein distance between `Pareto(1, 1) + 1` and `Pareto(1, 1)` equals `1`. -/
theorem wassersteinOne_shift_paretoMeasure_one :
    wassersteinOne
      ((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1))
      (ProbabilityTheory.paretoMeasure 1 1) = 1 := by
  have hprob_ν : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hprob_μ : IsProbabilityMeasure
      ((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable (fun y : ℝ ↦ y + 1)).aemeasurable).mpr hprob_ν
  rw [wassersteinOne_eq_lintegral_quantile_sub_of_quantileDominates _ _
    quantileDominates_shift_paretoMeasure_one]
  have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (((ProbabilityTheory.paretoMeasure 1 1).map (fun y : ℝ ↦ y + 1)).quantile u -
        (ProbabilityTheory.paretoMeasure 1 1).quantile u) =
      ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [quantile_map_add_const _ 1 hu, add_sub_cancel_left, ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Counterexample to the unguarded finite-mean dominance formula: `μ = Pareto(1, 1) + 1` and
`ν = Pareto(1, 1)` are atomless real probability laws satisfying `QuantileDominates μ ν` and
`wassersteinOne μ ν = 1 < ∞`, yet both first moments diverge so `(wassersteinOne μ ν).toReal = 1`
while `∫ x, x ∂μ - ∫ y, y ∂ν = 0`. -/
theorem erratum_prop_dominance_infinite_mean :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      NullSingletonClass μ ∧ NullSingletonClass ν ∧ QuantileDominates μ ν ∧
      wassersteinOne μ ν = 1 ∧
      (wassersteinOne μ ν).toReal ≠ ∫ x, x ∂μ - ∫ y, y ∂ν := by
  let ν := ProbabilityTheory.paretoMeasure 1 1
  let μ := ν.map (fun y : ℝ ↦ y + 1)
  have hprob_ν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable (fun y : ℝ ↦ y + 1)).aemeasurable).mpr hprob_ν
  have hns_ν : NullSingletonClass ν := nullSingletonClass_paretoMeasure 1 1
  have hns_μ : NullSingletonClass μ := nullSingletonClass_map_add_const ν 1
  refine ⟨μ, ν, hprob_μ, hprob_ν, hns_μ, hns_ν, quantileDominates_shift_paretoMeasure_one,
    wassersteinOne_shift_paretoMeasure_one, ?_⟩
  have hzero1 : ∫ x : ℝ, x ∂μ = 0 :=
    integral_undef not_integrable_id_shift_paretoMeasure_one
  have hzero2 : ∫ y : ℝ, y ∂ν = 0 :=
    integral_undef not_integrable_id_paretoMeasure_one
  rw [wassersteinOne_shift_paretoMeasure_one, ENNReal.toReal_one, hzero1, hzero2, sub_zero]
  exact one_ne_zero

/-- Extended-real generalized inverse cumulative distribution function of a real measure `μ`
at level `u`, valued in `EReal` (`[-∞, +∞]`). -/
def erealQuantile (μ : Measure ℝ) (u : ℝ) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | u ≤ cdf μ x})

/-- Definitional unfolding of `erealQuantile`. -/
theorem erealQuantile_def (μ : Measure ℝ) (u : ℝ) :
    erealQuantile μ u = sInf (Real.toEReal '' {x : ℝ | u ≤ cdf μ x}) :=
  (rfl)

/-- For every measure `μ` on `ℝ`, the extended-real quantile at level `0` is `⊥` (`-∞`). -/
@[simp]
theorem erealQuantile_zero (μ : Measure ℝ) : erealQuantile μ 0 = ⊥ := by
  rw [erealQuantile_def]
  have huniv : {x : ℝ | (0 : ℝ) ≤ cdf μ x} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ cdf_nonneg μ x
  rw [huniv]
  refine le_antisymm ?_ bot_le
  have hle : ∀ x : ℝ, sInf (Real.toEReal '' Set.univ) ≤ (x : EReal) :=
    fun x ↦ sInf_le ⟨x, Set.mem_univ x, rfl⟩
  induction h : sInf (Real.toEReal '' Set.univ) with
  | bot => exact le_rfl
  | coe r =>
    have hr := hle (r - 1)
    rw [h, EReal.coe_le_coe_iff] at hr
    linarith
  | top =>
    have ht := hle 0
    rw [h] at ht
    exact absurd ht (not_le_of_gt (EReal.coe_lt_top 0))

/-- Whenever a measure `μ` on `ℝ` has `cdf μ x < 1` for all `x ∈ ℝ`, its extended-real quantile
at level `1` is `⊤` (`+∞`). -/
theorem erealQuantile_one_eq_top_of_cdf_lt_one (μ : Measure ℝ) (h : ∀ x : ℝ, cdf μ x < 1) :
    erealQuantile μ 1 = ⊤ := by
  rw [erealQuantile_def]
  have hemp : {x : ℝ | (1 : ℝ) ≤ cdf μ x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (h x).not_ge hx
  rw [hemp, Set.image_empty, sInf_empty]

/-- Disproof of the closed-interval dominance condition on `[0, 1]`: for *every* pair of measures
`μ` and `ν` on `ℝ`, `∀ u ∈ Set.Icc (0 : ℝ) 1, ν.quantile u < μ.quantile u` is false because
both quantiles equal `0` at `u = 0`. -/
theorem erratum_def_dominance_boundary_zero (μ ν : Measure ℝ) :
    ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, ν.quantile u < μ.quantile u := by
  intro h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  rw [ν.quantile_of_nonpos le_rfl, μ.quantile_of_nonpos le_rfl] at h0
  exact lt_irrefl 0 h0

/-- Disproof of the closed-interval dominance condition on `[0, 1]` in extended reals `EReal`:
for *every* pair of measures `μ` and `ν` on `ℝ`, `erealQuantile ν 0 = ⊥ = erealQuantile μ 0`,
so strict inequality at `u = 0` never holds even in `[-∞, +∞]`. -/
theorem erratum_def_dominance_ereal_boundary_zero (μ ν : Measure ℝ) :
    ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, erealQuantile ν u < erealQuantile μ u := by
  intro h
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  rw [erealQuantile_zero ν, erealQuantile_zero μ] at h0
  exact lt_irrefl ⊥ h0

/-- Every real Gaussian law with nonzero variance fails to have bounded support. -/
theorem not_hasBoundedSupport_gaussianReal_of_var_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasBoundedSupport (ProbabilityTheory.gaussianReal m v) := by
  rw [hasBoundedSupport_iff]
  rintro ⟨⟨x, hx⟩, _⟩
  exact (TauCeti.Probability.cdf_gaussianReal_pos m hv x).ne' hx

/-- At every interior level `u ∈ (0, 1)`, the quantile of `N(1, 1)` equals that of `N(0, 1)`
plus `1`. -/
theorem quantile_gaussianReal_one_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.gaussianReal 1 1).quantile u =
      (ProbabilityTheory.gaussianReal 0 1).quantile u + 1 := by
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun y : ℝ ↦ y + 1) =
      ProbabilityTheory.gaussianReal 1 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) 1
  rw [← hmap]
  exact quantile_map_add_const (ProbabilityTheory.gaussianReal 0 1) 1 hu

/-- Endpoint failure of closed-interval dominance for standard Gaussian laws: `μ = N(1, 1)` and
`ν = N(0, 1)` satisfy strict interior dominance `QuantileDominates μ ν` and
`(wassersteinOne μ ν).toReal = 𝔼[X] - 𝔼[Y] = 1`, yet neither has bounded support and their
quantiles coincide at both endpoints `u = 0` and `u = 1` in `EReal` (`⊥` and `⊤`), in `ℝ` (`0`),
and in one-sided `EReal` limits. -/
theorem erratum_def_dominance_normal_endpoints :
    QuantileDominates (ProbabilityTheory.gaussianReal 1 1)
      (ProbabilityTheory.gaussianReal 0 1) ∧
    ((wassersteinOne (ProbabilityTheory.gaussianReal 1 1)
      (ProbabilityTheory.gaussianReal 0 1)).toReal =
      ∫ x, x ∂ProbabilityTheory.gaussianReal 1 1 -
        ∫ y, y ∂ProbabilityTheory.gaussianReal 0 1) ∧
    (∫ x, x ∂ProbabilityTheory.gaussianReal 1 1 -
      ∫ y, y ∂ProbabilityTheory.gaussianReal 0 1 = 1) ∧
    ¬ HasBoundedSupport (ProbabilityTheory.gaussianReal 1 1) ∧
    ¬ HasBoundedSupport (ProbabilityTheory.gaussianReal 0 1) ∧
    erealQuantile (ProbabilityTheory.gaussianReal 1 1) 0 = ⊥ ∧
    erealQuantile (ProbabilityTheory.gaussianReal 0 1) 0 = ⊥ ∧
    erealQuantile (ProbabilityTheory.gaussianReal 1 1) 1 = ⊤ ∧
    erealQuantile (ProbabilityTheory.gaussianReal 0 1) 1 = ⊤ ∧
    (ProbabilityTheory.gaussianReal 1 1).quantile 0 = 0 ∧
    (ProbabilityTheory.gaussianReal 0 1).quantile 0 = 0 ∧
    (ProbabilityTheory.gaussianReal 1 1).quantile 1 = 0 ∧
    (ProbabilityTheory.gaussianReal 0 1).quantile 1 = 0 ∧
    Tendsto (fun u ↦ ((ProbabilityTheory.gaussianReal 1 1).quantile u : EReal))
      (𝓝[>] 0) (𝓝 ⊥) ∧
    Tendsto (fun u ↦ ((ProbabilityTheory.gaussianReal 0 1).quantile u : EReal))
      (𝓝[>] 0) (𝓝 ⊥) ∧
    Tendsto (fun u ↦ ((ProbabilityTheory.gaussianReal 1 1).quantile u : EReal))
      (𝓝[<] 1) (𝓝 ⊤) ∧
    Tendsto (fun u ↦ ((ProbabilityTheory.gaussianReal 0 1).quantile u : EReal))
      (𝓝[<] 1) (𝓝 ⊤) := by
  have hdom : QuantileDominates (ProbabilityTheory.gaussianReal 1 1)
      (ProbabilityTheory.gaussianReal 0 1) := fun u hu ↦ by
    rw [quantile_gaussianReal_one_one hu]
    exact lt_add_one _
  have hint1 : Integrable id (ProbabilityTheory.gaussianReal 1 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hint0 : Integrable id (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hw1 : (wassersteinOne (ProbabilityTheory.gaussianReal 1 1)
      (ProbabilityTheory.gaussianReal 0 1)).toReal =
      ∫ x, x ∂ProbabilityTheory.gaussianReal 1 1 -
        ∫ y, y ∂ProbabilityTheory.gaussianReal 0 1 :=
    prop_dominance _ _ hdom hint1 hint0
  have hmean : ∫ x, x ∂ProbabilityTheory.gaussianReal 1 1 -
      ∫ y, y ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
    rw [ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal,
      sub_zero]
  have hq1_one : (ProbabilityTheory.gaussianReal 1 1).quantile 1 = 0 := by
    rw [Measure.quantile_def]
    have hemp : {x : ℝ | 1 ≤ cdf (ProbabilityTheory.gaussianReal 1 1) x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        (TauCeti.Probability.cdf_gaussianReal_lt_one 1 one_ne_zero x).not_ge hx
    rw [hemp, Real.sInf_empty]
  have hq0_one : (ProbabilityTheory.gaussianReal 0 1).quantile 1 = 0 := by
    rw [Measure.quantile_def]
    have hemp : {x : ℝ | 1 ≤ cdf (ProbabilityTheory.gaussianReal 0 1) x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦
        (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).not_ge hx
    rw [hemp, Real.sInf_empty]
  refine ⟨hdom, hw1, hmean,
    not_hasBoundedSupport_gaussianReal_of_var_ne_zero 1 one_ne_zero,
    not_hasBoundedSupport_gaussianReal,
    erealQuantile_zero _, erealQuantile_zero _,
    erealQuantile_one_eq_top_of_cdf_lt_one _
      (TauCeti.Probability.cdf_gaussianReal_lt_one 1 one_ne_zero),
    erealQuantile_one_eq_top_of_cdf_lt_one _
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero),
    Measure.quantile_of_nonpos _ le_rfl, Measure.quantile_of_nonpos _ le_rfl,
    hq1_one, hq0_one,
    Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos _
      (TauCeti.Probability.cdf_gaussianReal_pos 1 one_ne_zero),
    Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos _
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero),
    Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one _
      (TauCeti.Probability.cdf_gaussianReal_lt_one 1 one_ne_zero),
    Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one _
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero)⟩

/-! ### 4. Joint Non-Vacuity Witnesses Across Copula, Dominance, and Support Regimes -/

/-- Every uniform distribution on an interval `[a, b]` has a finite first moment
(`Integrable id`). -/
theorem integrable_id_uniformMeasure (a b : ℝ) :
    Integrable id (TauCeti.Probability.uniformMeasure a b) :=
  TauCeti.Probability.integrable_uniformMeasure
    (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- Strict interior quantile dominance for uniform distributions when both endpoints are ordered
and at least one endpoint inequality is strict. -/
theorem quantileDominates_uniformMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (ha : a₂ ≤ a₁) (hb : b₂ ≤ b₁)
    (hstrict : a₂ < a₁ ∨ b₂ < b₁) :
    QuantileDominates (TauCeti.Probability.uniformMeasure a₁ b₁)
      (TauCeti.Probability.uniformMeasure a₂ b₂) := by
  intro u hu
  rw [TauCeti.Probability.quantile_uniformMeasure h₂ hu,
    TauCeti.Probability.quantile_uniformMeasure h₁ hu]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rcases hstrict with ha' | hb'
  · nlinarith
  · nlinarith

/-- Non-vacuity witness for overlapping supports: `Uniform(1, 4)` and `Uniform(0, 2)` have
overlapping bounded supports `[1, 4] ∩ [0, 2] = [1, 2]` (so non-overlapping range invariance does
not apply), yet `QuantileDominates` holds and yields `W₁ = 5/2 - 1 = 3/2`. -/
theorem nonvacuity_dominance_uniform_overlap :
    QuantileDominates (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2) ∧
    HasBoundedSupport (TauCeti.Probability.uniformMeasure 1 4) ∧
    HasBoundedSupport (TauCeti.Probability.uniformMeasure 0 2) ∧
    lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 1 4) <
      upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 2) ∧
    ((wassersteinOne (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2)).toReal =
      ∫ x, x ∂TauCeti.Probability.uniformMeasure 1 4 -
        ∫ y, y ∂TauCeti.Probability.uniformMeasure 0 2) ∧
    ((wassersteinOne (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2)).toReal = 3 / 2) := by
  have hprob1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (1 : ℝ)) (b := 4)
    (by norm_num)
  have hprob2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (0 : ℝ)) (b := 2)
    (by norm_num)
  have hdom : QuantileDominates (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2) :=
    quantileDominates_uniformMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have hoverlap : lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 1 4) <
      upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 2) := by
    rw [lowerSupportEndpoint_uniformMeasure (by norm_num),
      upperSupportEndpoint_uniformMeasure (by norm_num)]
    norm_num
  have hw1 : (wassersteinOne (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2)).toReal =
      ∫ x, x ∂TauCeti.Probability.uniformMeasure 1 4 -
        ∫ y, y ∂TauCeti.Probability.uniformMeasure 0 2 :=
    prop_dominance _ _ hdom (integrable_id_uniformMeasure 1 4) (integrable_id_uniformMeasure 0 2)
  have hval : (wassersteinOne (TauCeti.Probability.uniformMeasure 1 4)
      (TauCeti.Probability.uniformMeasure 0 2)).toReal = 3 / 2 := by
    rw [hw1, TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  exact ⟨hdom, hasBoundedSupport_uniformMeasure (by norm_num),
    hasBoundedSupport_uniformMeasure (by norm_num), hoverlap, hw1, hval⟩

/-- Non-vacuity witness for non-overlapping supports: `Uniform(3, 5)` and `Uniform(0, 1)` satisfy
both `QuantileDominates` and disjoint bounded supports
(`upperSupportEndpoint < lowerSupportEndpoint`), and both formulas yield `W₁ = 4 - 1/2 = 7/2` as
well as `𝔼_C |X - Y| = 7/2` for every copula `C`. -/
theorem nonvacuity_dominance_uniform_disjoint :
    QuantileDominates (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1) ∧
    HasBoundedSupport (TauCeti.Probability.uniformMeasure 3 5) ∧
    HasBoundedSupport (TauCeti.Probability.uniformMeasure 0 1) ∧
    upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 1) <
      lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 3 5) ∧
    ((wassersteinOne (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1)).toReal =
      ∫ x, x ∂TauCeti.Probability.uniformMeasure 3 5 -
        ∫ y, y ∂TauCeti.Probability.uniformMeasure 0 1) ∧
    ((wassersteinOne (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1)).toReal = 7 / 2) ∧
    (∀ C : ProbabilityTheory.Copula,
      ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling
        (TauCeti.Probability.uniformMeasure 3 5)
        (TauCeti.Probability.uniformMeasure 0 1) C) = 7 / 2) := by
  have hprob1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (3 : ℝ)) (b := 5)
    (by norm_num)
  have hprob2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (0 : ℝ)) (b := 1)
    (by norm_num)
  have hdom : QuantileDominates (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    quantileDominates_uniformMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have hsupp1 := hasBoundedSupport_uniformMeasure (a := (3 : ℝ)) (b := 5) (by norm_num)
  have hsupp2 := hasBoundedSupport_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hdisj : upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 1) <
      lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 3 5) := by
    rw [upperSupportEndpoint_uniformMeasure (by norm_num),
      lowerSupportEndpoint_uniformMeasure (by norm_num)]
    norm_num
  have hw1 : (wassersteinOne (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1)).toReal =
      ∫ x, x ∂TauCeti.Probability.uniformMeasure 3 5 -
        ∫ y, y ∂TauCeti.Probability.uniformMeasure 0 1 :=
    prop_dominance _ _ hdom (integrable_id_uniformMeasure 3 5) (integrable_id_uniformMeasure 0 1)
  have hval : (wassersteinOne (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1)).toReal = 7 / 2 := by
    rw [hw1, TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  have hcop : ∀ C : ProbabilityTheory.Copula,
      ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling
        (TauCeti.Probability.uniformMeasure 3 5)
        (TauCeti.Probability.uniformMeasure 0 1) C) = 7 / 2 := by
    intro C
    have hno := (prop_no_overlap (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1) hsupp1 hsupp2 (Or.inl hdisj)).1 C
    rw [ite_eq_left hdisj, TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at hno
    linarith
  exact ⟨hdom, hsupp1, hsupp2, hdisj, hw1, hval, hcop⟩

/-- Combined joint non-vacuity witness across overlapping and non-overlapping uniform laws:
`Uniform(1, 4)` vs `Uniform(0, 2)` satisfies quantile dominance with overlapping supports
(`W₁ = 3/2`), while `Uniform(3, 5)` vs `Uniform(0, 1)` satisfies both quantile dominance and
disjoint bounded supports (`W₁ = 7/2` across every copula coupling). -/
theorem nonvacuity_dominance_uniform :
    (QuantileDominates (TauCeti.Probability.uniformMeasure 1 4)
        (TauCeti.Probability.uniformMeasure 0 2) ∧
      lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 1 4) <
        upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 2) ∧
      (wassersteinOne (TauCeti.Probability.uniformMeasure 1 4)
        (TauCeti.Probability.uniformMeasure 0 2)).toReal = 3 / 2) ∧
    (QuantileDominates (TauCeti.Probability.uniformMeasure 3 5)
        (TauCeti.Probability.uniformMeasure 0 1) ∧
      upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 1) <
        lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 3 5) ∧
      (wassersteinOne (TauCeti.Probability.uniformMeasure 3 5)
        (TauCeti.Probability.uniformMeasure 0 1)).toReal = 7 / 2 ∧
      ∀ C : ProbabilityTheory.Copula,
        ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling
          (TauCeti.Probability.uniformMeasure 3 5)
          (TauCeti.Probability.uniformMeasure 0 1) C) = 7 / 2) :=
  ⟨⟨nonvacuity_dominance_uniform_overlap.1,
      nonvacuity_dominance_uniform_overlap.2.2.2.1,
      nonvacuity_dominance_uniform_overlap.2.2.2.2.2⟩,
    ⟨nonvacuity_dominance_uniform_disjoint.1,
      nonvacuity_dominance_uniform_disjoint.2.2.2.1,
      nonvacuity_dominance_uniform_disjoint.2.2.2.2.2.1,
      nonvacuity_dominance_uniform_disjoint.2.2.2.2.2.2⟩⟩

end Papers.arxiv_2111_03570

end

end
