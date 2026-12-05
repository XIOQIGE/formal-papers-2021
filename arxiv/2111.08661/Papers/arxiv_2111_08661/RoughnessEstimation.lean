module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08661.ChangeProbability
public import Papers.arxiv_2111_08661.FractionalBrownianRoughness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2111_08661.GaussianIncrementMixing
import Papers.arxiv_2111_08661.PowerSumAsymptotics
import TauCeti.Probability.Moments.Covariance

/-!
# Empirical Change-Probability and Hurst Estimators, Consistency, and Decay Thresholds

Formalization in Lean under standard Lean axioms of the empirical change-probability estimator
`\widehat{p}^{(N)}(\tau)` and delay-dependent Hurst estimator `\widehat{H}^{(N)}(\tau)` from
Section 2.4 of Gutjahr, Hale, Keller, Blum, and Winter (`arXiv:2111.08661v1`), including:

1. **Change-pattern indicator and empirical estimators**: definitions, evaluation APIs, bounds,
   increment zero-crossing equivalence, and invariance under strictly increasing transformations.
2. **Finite-sample expectation and asymptotic unbiasedness**: exact finite-sample mean
   `((N + 1) / N) * changeProb X P \tau` under pattern-occurrence stationarity and convergence to
   `changeProb X P \tau` as `N → ∞`.
3. **Strong consistency and `L¹` consistency**: via Maruyama ergodicity of zero-mean stationary
   Gaussian increment sequences (`GaussianIncrementMixing`), both under vanishing lag covariance and
   vanishing increment autocorrelation `incrAutocorr X P m → 0`, transfer to `hurstDelayEst` on
   `(0, 1)`, and specialization to fractional Brownian motion (`0 < H < 1`).
4. **Derivative of the Hurst transform**: explicit formula and nonvanishing on `Set.Ioo 0 1` for
   stochastic delta-method asymptotic normality (`RoughnessAsymptoticNormality`).
5. **Autocorrelation decay threshold**: equivalence of polynomial autocorrelation decay at exponent
   `β > 1 / 2` with `H < 3 / 4` under `(A5)` and for all `H ∈ (0, 1)` of fractional Brownian
   motion (including `H = 1 / 2`), square-summability of integer autocorrelations, and an
   unconditional witness for `β < 1 / 2` under `(A1)` and `(A3)`.

## Main declarations

- **Change-pattern indicator and empirical estimators**:
  `changeIndicatorAt`, `changeIndicatorAt_def`, `changeIndicatorAt_apply`,
  `changeIndicatorAt_zero_right`, `changeIndicatorAt_nonneg`, `changeIndicatorAt_le_one`,
  `changeIndicatorAt_eq_increment_indicator`, `changeIndicatorAt_comp_strictMono`,
  `changeProbEst`, `changeProbEst_def`, `changeProbEst_apply`, `changeProbEst_zero_right`,
  `changeProbEst_nonneg`, `changeProbEst_le_add_one_div`, `changeProbEst_comp_strictMono`,
  `hurstDelayEst`, `hurstDelayEst_def`, `hurstDelayEst_apply`, `hurstDelayEst_zero_right`,
  `hurstDelayEst_comp_strictMono`, `aemeasurable_changeIndicatorAt`, `aemeasurable_changeProbEst`,
  `aemeasurable_hurstDelayEst`, `integrable_changeIndicatorAt`, `integrable_changeProbEst`.
- **Expectation and asymptotic unbiasedness**:
  `integral_changeIndicatorAt`, `integral_changeProbEst_of_stationary_patterns`,
  `tendsto_integral_changeProbEst`.
- **Strong and `L¹` consistency**:
  `ae_tendsto_changeProbEst_of_tendsto_cov_zero`, `tendsto_l1_changeProbEst_of_tendsto_cov_zero`,
  `ae_tendsto_changeProbEst_of_tendsto_incrAutocorr_zero`,
  `tendsto_l1_changeProbEst_of_tendsto_incrAutocorr_zero`,
  `ae_tendsto_hurstDelayEst_of_tendsto_cov_zero`,
  `ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero`,
  `ae_tendsto_changeProbEst_of_isFractionalBrownianMotion`,
  `tendsto_l1_changeProbEst_of_isFractionalBrownianMotion`,
  `ae_tendsto_hurstDelayEst_of_isFractionalBrownianMotion`.
- **Derivative of `hurstTransform`**:
  `deriv_hurstTransform_eq`, `deriv_hurstTransform_ne_zero`.
- **Autocorrelation decay exponent and square-summability**:
  `exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff`,
  `summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero`,
  `summable_sq_incrAutocorr_of_tendsto_div_rpow`,
  `exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion`,
  `summable_sq_incrAutocorr_of_isFractionalBrownianMotion`,
  `not_summable_sq_incrAutocorr_of_isFractionalBrownianMotion`,
  `exists_lt_half_tendsto_abs_incrAutocorr_mul_rpow_zero`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`), Section 2.4
  (`Estimating roughness`, lines 414–433):
  - Empirical estimators `\widehat{p}^{(N)}(\tau)` and `\widehat{H}^{(N)}(\tau)` (lines 416–420,
    430): `changeIndicatorAt`, `changeProbEst`, `hurstDelayEst`, monotone invariance
    (`changeProbEst_comp_strictMono`, `hurstDelayEst_comp_strictMono`).
  - Asymptotic unbiasedness (lines 416–424): `integral_changeIndicatorAt`,
    `integral_changeProbEst_of_stationary_patterns`, `tendsto_integral_changeProbEst`.
  - Strong consistency under vanishing autocorrelation `c(\tau) \to 0` and for fBm
    (lines 421–424, 430): `ae_tendsto_changeProbEst_of_tendsto_cov_zero`,
    `tendsto_l1_changeProbEst_of_tendsto_cov_zero`,
    `ae_tendsto_changeProbEst_of_tendsto_incrAutocorr_zero`,
    `ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero`,
    `ae_tendsto_changeProbEst_of_isFractionalBrownianMotion`,
    `ae_tendsto_hurstDelayEst_of_isFractionalBrownianMotion`.
  - Derivative of `h` on `(0, 1)` for delta-method transfer (line 430):
    `deriv_hurstTransform_eq`, `deriv_hurstTransform_ne_zero` (asymptotic normality proved in
    `Papers.arxiv_2111_08661.RoughnessAsymptoticNormality`).
  - Decay condition `\label{eq:betacond}` vs. `(A5)` and `0 < H < 3 / 4` (lines 424–429):
    `exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff`,
    `summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero`,
    `exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion`,
    `exists_lt_half_tendsto_abs_incrAutocorr_mul_rpow_zero`.

## Formalization Notes

- **Decay exponent condition (`\label{eq:betacond}`, lines 424–429 of `arXiv:2111.08661v1`)**:
  The text states the condition `|c(\tau)| \cdot \tau^\beta \to 0` as `\tau \to \infty` for some
  `\beta < 0.5`, and notes that it is satisfied under `\label{a5}` when `0 < H < 0.75`. Under the
  literal inequality `\beta < 1 / 2`, every Gaussian process satisfying `\label{a1}` and
  `\label{a3}` satisfies `|c(\tau)| \cdot \tau^{-1} \to 0` unconditionally since `|c(\tau)| \le 1`
  (`exists_lt_half_tendsto_abs_incrAutocorr_mul_rpow_zero`). Reversing the inequality to
  `\beta > 1 / 2` yields square-summability of integer autocorrelations
  (`summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero`) and matches the threshold
  `H < 3 / 4` both under `\label{a5}`
  (`exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff`) and for every fractional Brownian
  motion with `0 < H < 1`
  (`exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_08661

/-! ### Change-pattern indicator and empirical estimators -/

section ChangePatternEstimator

variable {Ω : Type*}

/-- Pointwise change-pattern indicator at location `t` and delay `τ` for a real-valued process
`X : ℝ≥0 → Ω → ℝ`: equals `1` if `(X t ω, X (t + τ) ω, X (t + 2 * τ) ω)` forms either a strict
increase followed by a weak decrease or a weak decrease followed by a strict increase, and `0`
otherwise. -/
noncomputable def changeIndicatorAt (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) : ℝ :=
  ({ω' | X t ω' < X (t + τ) ω' ∧ X (t + 2 * τ) ω' ≤ X (t + τ) ω'}).indicator
      (fun _ ↦ (1 : ℝ)) ω +
    ({ω' | X (t + τ) ω' ≤ X t ω' ∧ X (t + τ) ω' < X (t + 2 * τ) ω'}).indicator
      (fun _ ↦ (1 : ℝ)) ω

/-- Definitional expansion of `changeIndicatorAt`. -/
theorem changeIndicatorAt_def (X : ℝ≥0 → Ω → ℝ) :
    changeIndicatorAt X = fun (t τ : ℝ≥0) (ω : Ω) ↦
      ({ω' | X t ω' < X (t + τ) ω' ∧ X (t + 2 * τ) ω' ≤ X (t + τ) ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω +
        ({ω' | X (t + τ) ω' ≤ X t ω' ∧ X (t + τ) ω' < X (t + 2 * τ) ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω :=
  rfl

/-- Pointwise evaluation formula for `changeIndicatorAt`. -/
@[grind =]
theorem changeIndicatorAt_apply (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) :
    changeIndicatorAt X t τ ω =
      ({ω' | X t ω' < X (t + τ) ω' ∧ X (t + 2 * τ) ω' ≤ X (t + τ) ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω +
        ({ω' | X (t + τ) ω' ≤ X t ω' ∧ X (t + τ) ω' < X (t + 2 * τ) ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω :=
  rfl

/-- At delay `τ = 0`, both change events are empty, so `changeIndicatorAt X t 0 ω = 0`. -/
@[simp, grind =]
theorem changeIndicatorAt_zero_right (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    changeIndicatorAt X t 0 ω = 0 := by
  simp [changeIndicatorAt_apply]

/-- `changeIndicatorAt` is always nonnegative. -/
theorem changeIndicatorAt_nonneg (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) :
    0 ≤ changeIndicatorAt X t τ ω := by
  rw [changeIndicatorAt_apply]
  exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `changeIndicatorAt` is always at most `1` because the two change-pattern events are
pointwise disjoint. -/
theorem changeIndicatorAt_le_one (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) :
    changeIndicatorAt X t τ ω ≤ 1 := by
  rw [changeIndicatorAt_apply]
  by_cases h1 : X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω
  · have h2 : ¬ (X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω) :=
      fun h ↦ not_le_of_gt h1.1 h.1
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
  · rw [Set.indicator_of_notMem h1, zero_add]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- Increment zero-crossing equivalence for `changeIndicatorAt`: expresses the change-pattern
indicator in terms of consecutive increments `X (t + τ) - X t` and `X (t + 2 * τ) - X (t + τ)`. -/
theorem changeIndicatorAt_eq_increment_indicator (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) :
    changeIndicatorAt X t τ ω =
      ({ω' | 0 < X (t + τ) ω' - X t ω' ∧ X (t + 2 * τ) ω' - X (t + τ) ω' ≤ 0}).indicator
          (fun _ ↦ (1 : ℝ)) ω +
        ({ω' | X (t + τ) ω' - X t ω' ≤ 0 ∧ 0 < X (t + 2 * τ) ω' - X (t + τ) ω'}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
  simp only [changeIndicatorAt_apply, sub_pos, sub_nonpos]

/-- Invariance of `changeIndicatorAt` under composition with any strictly increasing function
`φ`. -/
@[simp]
theorem changeIndicatorAt_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (t τ : ℝ≥0) (ω : Ω) :
    changeIndicatorAt (fun s ω' ↦ φ (X s ω')) t τ ω = changeIndicatorAt X t τ ω := by
  simp only [changeIndicatorAt_apply, hφ.lt_iff_lt, hφ.le_iff_le]

/-- Empirical **change-probability estimator** `\widehat{p}^{(N)}(τ)` at sample horizon `N` and
delay `τ`: `(1 / N) * ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X t τ ω`. -/
noncomputable def changeProbEst (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) τ ω

/-- Definitional expansion of `changeProbEst`. -/
theorem changeProbEst_def (X : ℝ≥0 → Ω → ℝ) :
    changeProbEst X = fun (N : ℕ) (τ : ℝ≥0) (ω : Ω) ↦
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) τ ω :=
  rfl

/-- Pointwise evaluation formula for `changeProbEst`. -/
@[grind =]
theorem changeProbEst_apply (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) :
    changeProbEst X N τ ω =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) τ ω :=
  rfl

/-- At delay `τ = 0`, `changeProbEst X N 0 ω = 0`. -/
@[simp, grind =]
theorem changeProbEst_zero_right (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) :
    changeProbEst X N 0 ω = 0 := by
  simp [changeProbEst_apply]

/-- `changeProbEst` is always nonnegative. -/
theorem changeProbEst_nonneg (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) :
    0 ≤ changeProbEst X N τ ω := by
  rw [changeProbEst_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ changeIndicatorAt_nonneg _ _ _ _)

/-- For `1 ≤ N`, `changeProbEst X N τ ω ≤ ((N : ℝ) + 1) / (N : ℝ)`. -/
theorem changeProbEst_le_add_one_div (X : ℝ≥0 → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (τ : ℝ≥0) (ω : Ω) :
    changeProbEst X N τ ω ≤ ((N : ℝ) + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [changeProbEst_apply, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  calc
    ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) τ ω
        ≤ ∑ _t ∈ Finset.range (N + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ changeIndicatorAt_le_one X (t : ℝ≥0) τ ω
    _ = (N : ℝ) + 1 := by simp

/-- Invariance of `changeProbEst` under composition with any strictly increasing function `φ`. -/
@[simp]
theorem changeProbEst_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) :
    changeProbEst (fun s ω' ↦ φ (X s ω')) N τ ω = changeProbEst X N τ ω := by
  simp only [changeProbEst_apply, changeIndicatorAt_comp_strictMono hφ]

/-- Empirical **delay-dependent Hurst estimator** `\widehat{H}^{(N)}(τ) = h(\widehat{p}^{(N)}(τ))`
defined by applying `hurstTransform` to `changeProbEst`. -/
noncomputable def hurstDelayEst (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) : ℝ :=
  hurstTransform (changeProbEst X N τ ω)

/-- Definitional expansion of `hurstDelayEst`. -/
theorem hurstDelayEst_def (X : ℝ≥0 → Ω → ℝ) :
    hurstDelayEst X = fun (N : ℕ) (τ : ℝ≥0) (ω : Ω) ↦ hurstTransform (changeProbEst X N τ ω) :=
  rfl

/-- Pointwise evaluation formula for `hurstDelayEst`. -/
@[grind =]
theorem hurstDelayEst_apply (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) :
    hurstDelayEst X N τ ω = hurstTransform (changeProbEst X N τ ω) :=
  rfl

/-- At delay `τ = 0`, `hurstDelayEst X N 0 ω = 1`. -/
@[simp, grind =]
theorem hurstDelayEst_zero_right (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (ω : Ω) :
    hurstDelayEst X N 0 ω = 1 := by
  rw [hurstDelayEst_apply, changeProbEst_zero_right, hurstTransform_zero]

/-- Invariance of `hurstDelayEst` under composition with any strictly increasing function `φ`. -/
@[simp]
theorem hurstDelayEst_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (τ : ℝ≥0) (ω : Ω) :
    hurstDelayEst (fun s ω' ↦ φ (X s ω')) N τ ω = hurstDelayEst X N τ ω := by
  simp only [hurstDelayEst_apply, changeProbEst_comp_strictMono hφ]

end ChangePatternEstimator

/-! ### Measurability, finite-sample expectation, and asymptotic unbiasedness -/

section ExpectationAndUnbiasedness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma nullMeasurableSet_changeUpDown {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {t τ : ℝ≥0}
    (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    NullMeasurableSet {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} P :=
  ((h1.prodMk h2).nullMeasurable (measurableSet_lt measurable_fst measurable_snd)).inter
    ((h3.prodMk h2).nullMeasurable (measurableSet_le measurable_fst measurable_snd))

private lemma nullMeasurableSet_changeDownUp {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {t τ : ℝ≥0}
    (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    NullMeasurableSet {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} P :=
  ((h2.prodMk h1).nullMeasurable (measurableSet_le measurable_fst measurable_snd)).inter
    ((h2.prodMk h3).nullMeasurable (measurableSet_lt measurable_fst measurable_snd))

/-- Borel measurability of `hurstTransform` everywhere on `ℝ`. -/
theorem measurable_hurstTransform : Measurable hurstTransform := by
  rw [hurstTransform_def]
  have harg : Measurable (fun x : ℝ ↦ Real.sin (Real.pi * (1 - x) / 2)) := by fun_prop
  have hlog : Measurable (fun x : ℝ ↦ Real.logb 2 (Real.sin (Real.pi * (1 - x) / 2))) := by
    simp only [Real.logb]
    exact (Real.measurable_log.comp harg).div_const (Real.log 2)
  exact measurable_const.add hlog

/-- Under `P`-a.e. measurability at `t`, `t + τ`, and `t + 2 * τ`, `changeIndicatorAt X t τ` is
`P`-a.e. measurable. -/
theorem aemeasurable_changeIndicatorAt {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {t τ : ℝ≥0}
    (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    AEMeasurable (changeIndicatorAt X t τ) P := by
  rw [changeIndicatorAt_def]
  exact ((aemeasurable_indicator_iff₀ (nullMeasurableSet_changeUpDown h1 h2 h3)).mpr
      aemeasurable_const).add
    ((aemeasurable_indicator_iff₀ (nullMeasurableSet_changeDownUp h1 h2 h3)).mpr
      aemeasurable_const)

/-- If all coordinates of `X` are `P`-a.e. measurable, then `changeProbEst X N τ` is `P`-a.e.
measurable. -/
theorem aemeasurable_changeProbEst {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P) (N : ℕ) (τ : ℝ≥0) :
    AEMeasurable (changeProbEst X N τ) P := by
  rw [changeProbEst_def]
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun t _ ↦ ?_)
  exact aemeasurable_changeIndicatorAt (hX _) (hX _) (hX _)

/-- If all coordinates of `X` are `P`-a.e. measurable, then `hurstDelayEst X N τ` is `P`-a.e.
measurable. -/
theorem aemeasurable_hurstDelayEst {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P) (N : ℕ) (τ : ℝ≥0) :
    AEMeasurable (hurstDelayEst X N τ) P := by
  rw [hurstDelayEst_def]
  exact measurable_hurstTransform.comp_aemeasurable (aemeasurable_changeProbEst hX N τ)

/-- On a finite measure space, `changeIndicatorAt X t τ` is integrable whenever the three sampled
coordinates `X t`, `X (t + τ)`, and `X (t + 2 * τ)` are `P`-a.e. measurable. -/
theorem integrable_changeIndicatorAt {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {t τ : ℝ≥0} (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    Integrable (changeIndicatorAt X t τ) P :=
  Integrable.of_bound (aemeasurable_changeIndicatorAt h1 h2 h3).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (changeIndicatorAt_nonneg X t τ ω)]
      exact changeIndicatorAt_le_one X t τ ω)

/-- On a finite measure space, `changeProbEst X N τ` is integrable whenever all coordinates of `X`
are `P`-a.e. measurable. -/
theorem integrable_changeProbEst {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P) (N : ℕ) (τ : ℝ≥0) :
    Integrable (changeProbEst X N τ) P := by
  rw [changeProbEst_def]
  exact (integrable_finsetSum _ fun t _ ↦
    integrable_changeIndicatorAt (hX _) (hX _) (hX _)).const_mul _

/-- Expectation of the change-pattern indicator at location `t` and delay `τ`:
`∫ ω, changeIndicatorAt X t τ ω ∂P = changeProbAt X P t τ`. -/
theorem integral_changeIndicatorAt {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {t τ : ℝ≥0} (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    ∫ ω, changeIndicatorAt X t τ ω ∂P = changeProbAt X P t τ := by
  have hs1 := nullMeasurableSet_changeUpDown h1 h2 h3
  have hs2 := nullMeasurableSet_changeDownUp h1 h2 h3
  have hi1 : Integrable
      (({ω' | X t ω' < X (t + τ) ω' ∧ X (t + 2 * τ) ω' ≤ X (t + τ) ω'}).indicator
        (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hs1
  have hi2 : Integrable
      (({ω' | X (t + τ) ω' ≤ X t ω' ∧ X (t + τ) ω' < X (t + 2 * τ) ω'}).indicator
        (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator₀ hs2
  rw [changeIndicatorAt_def, integral_add hi1 hi2, integral_indicator₀ hs1,
    integral_indicator₀ hs2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, changeProbAt_apply]

/-- **Finite-sample expectation of `\widehat{p}^{(N)}(τ)` under pattern-occurrence stationarity**:
for `1 ≤ N`, `∫ ω, changeProbEst X N τ ω ∂P = ((N + 1) / N) * changeProb X P τ`. -/
theorem integral_changeProbEst_of_stationary_patterns
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {τ : ℝ≥0}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P) (hN : 1 ≤ N)
    (hpat : ∀ t : ℕ, changeProbAt X P (t : ℝ≥0) τ = changeProb X P τ) :
    ∫ ω, changeProbEst X N τ ω ∂P = (((N : ℝ) + 1) / (N : ℝ)) * changeProb X P τ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [changeProbEst_def, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ integrable_changeIndicatorAt (hX _) (hX _) (hX _)]
  have hsum : ∑ t ∈ Finset.range (N + 1), ∫ ω, changeIndicatorAt X (t : ℝ≥0) τ ω ∂P =
      ((N : ℝ) + 1) * changeProb X P τ := by
    calc
      ∑ t ∈ Finset.range (N + 1), ∫ ω, changeIndicatorAt X (t : ℝ≥0) τ ω ∂P
          = ∑ t ∈ Finset.range (N + 1), changeProbAt X P (t : ℝ≥0) τ :=
            Finset.sum_congr rfl fun t _ ↦ integral_changeIndicatorAt (hX _) (hX _) (hX _)
      _ = ∑ _t ∈ Finset.range (N + 1), changeProb X P τ :=
            Finset.sum_congr rfl fun t _ ↦ hpat t
      _ = ((N : ℝ) + 1) * changeProb X P τ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            rfl
  rw [hsum]
  field_simp [hN_pos.ne']

private lemma tendsto_add_one_div_natCast :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hN_pos.ne']

/-- **Asymptotic unbiasedness of `\widehat{p}^{(N)}(τ)`**: under pattern-occurrence stationarity,
`∫ ω, changeProbEst X N τ ω ∂P → changeProb X P τ` as `N → ∞`. -/
theorem tendsto_integral_changeProbEst
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ≥0}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P)
    (hpat : ∀ t : ℕ, changeProbAt X P (t : ℝ≥0) τ = changeProb X P τ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, changeProbEst X N τ ω ∂P) atTop (𝓝 (changeProb X P τ)) := by
  have hratio : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) * changeProb X P τ)
      atTop (𝓝 (1 * changeProb X P τ)) :=
    tendsto_add_one_div_natCast.mul_const (changeProb X P τ)
  rw [one_mul] at hratio
  refine hratio.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  exact (integral_changeProbEst_of_stationary_patterns hX hN hpat).symm

end ExpectationAndUnbiasedness

/-! ### Strong consistency and L¹ consistency via Gaussian increment ergodicity -/

section Consistency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def changePatternBlock (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ({y : ℕ → ℝ | 0 < (∑ i ∈ Finset.range k, y i) ∧
      (∑ i ∈ Finset.range k, y (k + i)) ≤ 0}).indicator (fun _ ↦ (1 : ℝ)) x +
    ({y : ℕ → ℝ | (∑ i ∈ Finset.range k, y i) ≤ 0 ∧
      0 < (∑ i ∈ Finset.range k, y (k + i))}).indicator (fun _ ↦ (1 : ℝ)) x

private lemma measurable_changePatternBlock (k : ℕ) : Measurable (changePatternBlock k) := by
  have hu1 : Measurable (fun y : ℕ → ℝ ↦ ∑ i ∈ Finset.range k, y i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hu2 : Measurable (fun y : ℕ → ℝ ↦ ∑ i ∈ Finset.range k, y (k + i)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply (k + i)
  have hs1 : MeasurableSet
      {y : ℕ → ℝ | 0 < (∑ i ∈ Finset.range k, y i) ∧ (∑ i ∈ Finset.range k, y (k + i)) ≤ 0} :=
    (measurableSet_lt measurable_const hu1).inter (measurableSet_le hu2 measurable_const)
  have hs2 : MeasurableSet
      {y : ℕ → ℝ | (∑ i ∈ Finset.range k, y i) ≤ 0 ∧ 0 < (∑ i ∈ Finset.range k, y (k + i))} :=
    (measurableSet_le hu1 measurable_const).inter (measurableSet_lt measurable_const hu2)
  exact (measurable_const.indicator hs1).add (measurable_const.indicator hs2)

private lemma changePatternBlock_nonneg (k : ℕ) (x : ℕ → ℝ) : 0 ≤ changePatternBlock k x := by
  dsimp [changePatternBlock]
  exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

private lemma changePatternBlock_le_two (k : ℕ) (x : ℕ → ℝ) : changePatternBlock k x ≤ 2 := by
  dsimp [changePatternBlock]
  calc
    ({y : ℕ → ℝ | 0 < (∑ i ∈ Finset.range k, y i) ∧
        (∑ i ∈ Finset.range k, y (k + i)) ≤ 0}).indicator (fun _ ↦ (1 : ℝ)) x +
      ({y : ℕ → ℝ | (∑ i ∈ Finset.range k, y i) ≤ 0 ∧
        0 < (∑ i ∈ Finset.range k, y (k + i))}).indicator (fun _ ↦ (1 : ℝ)) x
        ≤ 1 + 1 := add_le_add
          (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
          (Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    _ = 2 := by norm_num

private lemma slidingBlockFactor_changePatternBlock_eq (X : ℝ≥0 → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    slidingBlockFactor (changePatternBlock k)
        (fun n ω' ↦ X ((n : ℝ≥0) + 1) ω' - X (n : ℝ≥0) ω') t ω =
      changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω := by
  let Y : ℕ → Ω → ℝ := fun n ω' ↦ X ((n : ℝ≥0) + 1) ω' - X (n : ℝ≥0) ω'
  have hsum1 : ∑ i ∈ Finset.range k, TauCeti.Probability.processShift Y t ω i =
      X ((t : ℝ≥0) + (k : ℝ≥0)) ω - X (t : ℝ≥0) ω := by
    have htel := Finset.sum_range_sub (fun i : ℕ ↦ X (((t + i : ℕ) : ℝ≥0)) ω) k
    simp_rw [← Nat.add_assoc] at htel
    have hsum_eq : ∑ i ∈ Finset.range k, TauCeti.Probability.processShift Y t ω i =
        ∑ i ∈ Finset.range k,
          (X (((t + i + 1 : ℕ) : ℝ≥0)) ω - X (((t + i : ℕ) : ℝ≥0)) ω) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.Probability.processShift_apply]
      dsimp [Y]
      push_cast
      rfl
    rw [hsum_eq, htel]
    push_cast
    simp
  have hsum2 : ∑ i ∈ Finset.range k, TauCeti.Probability.processShift Y t ω (k + i) =
      X ((t : ℝ≥0) + 2 * (k : ℝ≥0)) ω - X ((t : ℝ≥0) + (k : ℝ≥0)) ω := by
    have htel := Finset.sum_range_sub (fun i : ℕ ↦ X (((t + k + i : ℕ) : ℝ≥0)) ω) k
    simp_rw [← Nat.add_assoc] at htel
    have hsum_eq : ∑ i ∈ Finset.range k, TauCeti.Probability.processShift Y t ω (k + i) =
        ∑ i ∈ Finset.range k,
          (X (((t + k + i + 1 : ℕ) : ℝ≥0)) ω - X (((t + k + i : ℕ) : ℝ≥0)) ω) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.Probability.processShift_apply]
      dsimp [Y]
      push_cast
      simp only [add_assoc]
    rw [hsum_eq, htel]
    push_cast
    rw [two_mul, add_assoc]
    simp
  change changePatternBlock k (TauCeti.Probability.processShift Y t ω) =
    changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω
  rw [changeIndicatorAt_eq_increment_indicator]
  simp only [changePatternBlock, Set.indicator_apply, Set.mem_ofPred_eq, hsum1, hsum2]

private lemma isErgodicProcess_unitIncrement_of_tendsto_cov_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P])
      atTop (𝓝 0)) :
    IsErgodicProcess (fun n ω ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω) P := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω
  have hY_eq : ∀ n : ℕ, Y n = X ((n : ℝ≥0) + 1) - X (n : ℝ≥0) := fun _ ↦ rfl
  have hgpY : IsGaussianProcess Y P :=
    (isGaussianProcess_unitIncrement hgp).comp_right (fun n : ℕ ↦ (n : ℝ≥0))
  have hmeanY : ∀ n : ℕ, ∫ ω, Y n ω ∂P = 0 := fun n ↦ by
    dsimp [Y]
    rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable
      (hgp.hasGaussianLaw_eval _).integrable, hmean _, hmean _, sub_zero]
  have hcovY : ∀ m n : ℕ, cov[Y (n + m), Y n; P] = cov[Y m, Y 0; P] := fun m n ↦ by
    rw [hY_eq, hY_eq, hY_eq, hY_eq]
    have h := hstat (m : ℝ≥0) (n : ℝ≥0) 0
    simpa only [Nat.cast_add, Nat.cast_zero, zero_add] using h
  have hzeroY : Tendsto (fun m : ℕ ↦ cov[Y m, Y 0; P]) atTop (𝓝 0) := by
    have hcongr : (fun m : ℕ ↦ cov[Y m, Y 0; P]) =
        fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P] := by
      ext m
      rw [hY_eq m, hY_eq 0, Nat.cast_zero, zero_add]
    rw [hcongr]
    exact hzero
  exact isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero hgpY hmeanY hcovY hzeroY

private lemma integrable_changePatternBlock_unitIncrement
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (k : ℕ) :
    Integrable (fun ω ↦
      changePatternBlock k (fun n : ℕ ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω)) P := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω
  have hY_ae : AEMeasurable (fun ω (n : ℕ) ↦ Y n ω) P :=
    AEMeasurable.of_eval fun n ↦ (hgp.aemeasurable _).sub (hgp.aemeasurable _)
  refine Integrable.of_bound
    ((measurable_changePatternBlock k).comp_aemeasurable hY_ae).aestronglyMeasurable 2
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (changePatternBlock_nonneg k _)]
  exact changePatternBlock_le_two k _

private lemma integral_changePatternBlock_unitIncrement
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (k : ℕ) :
    ∫ ω, changePatternBlock k (fun n : ℕ ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω) ∂P =
      changeProb X P (k : ℝ≥0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hpt : (fun ω ↦ changePatternBlock k (fun n : ℕ ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω)) =
      fun ω ↦ changeIndicatorAt X 0 (k : ℝ≥0) ω := by
    ext ω
    have h0 := slidingBlockFactor_changePatternBlock_eq X k 0 ω
    rw [slidingBlockFactor_apply] at h0
    have hps : TauCeti.Probability.processShift
        (fun (n : ℕ) ω' ↦ X ((n : ℝ≥0) + 1) ω' - X (n : ℝ≥0) ω') 0 ω =
        fun n : ℕ ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω := by
      ext n
      rw [TauCeti.Probability.processShift_apply, zero_add]
    rw [hps] at h0
    simpa only [Nat.cast_zero] using h0
  rw [hpt, integral_changeIndicatorAt (hgp.aemeasurable _) (hgp.aemeasurable _)
    (hgp.aemeasurable _), changeProbAt_zero_left]

/-- **Strong consistency of `\widehat{p}^{(N)}(k)` under vanishing lag covariance**: for a
zero-mean Gaussian process with covariance-stationary unit increments whose lag covariance
`cov[X (m + 1) - X m, X 1 - X 0; P]` tends to `0`, `changeProbEst X N k ω → changeProb X P k`
`P`-almost surely as `N → ∞` for every `k : ℕ`. -/
theorem ae_tendsto_changeProbEst_of_tendsto_cov_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P])
      atTop (𝓝 0))
    (k : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ changeProbEst X N (k : ℝ≥0) ω) atTop (𝓝 (changeProb X P (k : ℝ≥0))) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω
  have herg := isErgodicProcess_unitIncrement_of_tendsto_cov_zero hgp hmean hstat hzero
  have hint := integrable_changePatternBlock_unitIncrement hgp k
  have hae := ae_tendsto_average_slidingBlock_of_isErgodicProcess herg
    (measurable_changePatternBlock k) hint
  rw [integral_changePatternBlock_unitIncrement hgp k] at hae
  filter_upwards [hae] with ω hω
  have hshift : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω)
      atTop (𝓝 (changeProb X P (k : ℝ≥0))) :=
    hω.comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto
      (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) *
        (((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω))
      atTop (𝓝 (1 * changeProb X P (k : ℝ≥0))) :=
    tendsto_add_one_div_natCast.mul hshift
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  rw [changeProbEst_apply]
  have hsum : ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω =
      ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω :=
    Finset.sum_congr rfl fun t _ ↦ slidingBlockFactor_changePatternBlock_eq X k t ω
  rw [hsum]
  push_cast
  field_simp [hN_pos.ne', hN1_pos.ne']

/-- **`L¹` consistency of `\widehat{p}^{(N)}(k)` under vanishing lag covariance**: under the same
hypotheses as `ae_tendsto_changeProbEst_of_tendsto_cov_zero`,
`∫ ω, |changeProbEst X N k ω - changeProb X P k| ∂P → 0` as `N → ∞`. -/
theorem tendsto_l1_changeProbEst_of_tendsto_cov_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P])
      atTop (𝓝 0))
    (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, |changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)| ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω
  have herg := isErgodicProcess_unitIncrement_of_tendsto_cov_zero hgp hmean hstat hzero
  have hint := integrable_changePatternBlock_unitIncrement hgp k
  have hl1 := tendsto_l1_average_slidingBlock_of_isErgodicProcess herg
    (measurable_changePatternBlock k) hint
  rw [integral_changePatternBlock_unitIncrement hgp k] at hl1
  have hl1_shift : Tendsto
      (fun N : ℕ ↦ ∫ ω,
        |((N + 1 : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω -
          changeProb X P (k : ℝ≥0)| ∂P)
      atTop (𝓝 0) :=
    hl1.comp (tendsto_add_atTop_nat 1)
  have hinv_N : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * |changeProb X P (k : ℝ≥0)|) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        |changeProb X P (k : ℝ≥0)|
  have hupper : Tendsto
      (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) *
        (∫ ω,
          |((N + 1 : ℕ) : ℝ)⁻¹ *
              ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω -
            changeProb X P (k : ℝ≥0)| ∂P) +
        (1 / (N : ℝ)) * |changeProb X P (k : ℝ≥0)|)
      atTop (𝓝 (1 * 0 + 0)) :=
    (tendsto_add_one_div_natCast.mul hl1_shift).add hinv_N
  rw [mul_zero, add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun N ↦ integral_nonneg fun ω ↦ abs_nonneg _) ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  let A : Ω → ℝ := fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
    ∑ t ∈ Finset.range (N + 1), slidingBlockFactor (changePatternBlock k) Y t ω
  let p : ℝ := changeProb X P (k : ℝ≥0)
  have hA_eq : ∀ ω, A ω = ((N + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω := fun ω ↦ by
    dsimp [A]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ slidingBlockFactor_changePatternBlock_eq X k t ω
  have hA_int : Integrable (fun ω ↦ |A ω - p|) P := by
    have hfun : A = fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω := funext hA_eq
    rw [hfun]
    have hsum_int : Integrable
        (fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) (k : ℝ≥0) ω) P :=
      (integrable_finsetSum _ fun t _ ↦
        integrable_changeIndicatorAt (hgp.aemeasurable _) (hgp.aemeasurable _)
          (hgp.aemeasurable _)).const_mul _
    exact (hsum_int.sub (integrable_const p)).abs
  have hpt : ∀ ω, |changeProbEst X N (k : ℝ≥0) ω - p| ≤
      (((N : ℝ) + 1) / (N : ℝ)) * |A ω - p| + (1 / (N : ℝ)) * |p| := fun ω ↦ by
    have hest : changeProbEst X N (k : ℝ≥0) ω = (((N : ℝ) + 1) / (N : ℝ)) * A ω := by
      rw [changeProbEst_apply, hA_eq ω]
      push_cast
      field_simp [hN_pos.ne', hN1_pos.ne']
    have hdecomp : changeProbEst X N (k : ℝ≥0) ω - p =
        (((N : ℝ) + 1) / (N : ℝ)) * (A ω - p) + (1 / (N : ℝ)) * p := by
      rw [hest]
      field_simp [hN_pos.ne']
      ring
    rw [hdecomp]
    have hpos1 : 0 ≤ ((N : ℝ) + 1) / (N : ℝ) := by positivity
    have hpos2 : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
    calc
      |(((N : ℝ) + 1) / (N : ℝ)) * (A ω - p) + (1 / (N : ℝ)) * p|
          ≤ |(((N : ℝ) + 1) / (N : ℝ)) * (A ω - p)| + |(1 / (N : ℝ)) * p| := abs_add_le _ _
      _ = (((N : ℝ) + 1) / (N : ℝ)) * |A ω - p| + (1 / (N : ℝ)) * |p| := by
            rw [abs_mul, abs_of_nonneg hpos1, abs_mul, abs_of_nonneg hpos2]
  have hint_est : Integrable (fun ω ↦ |changeProbEst X N (k : ℝ≥0) ω - p|) P :=
    ((integrable_changeProbEst hgp.aemeasurable N (k : ℝ≥0)).sub (integrable_const p)).abs
  have hint_rhs :
      Integrable (fun ω ↦ (((N : ℝ) + 1) / (N : ℝ)) * |A ω - p| + (1 / (N : ℝ)) * |p|) P :=
    (hA_int.const_mul _).add (integrable_const _)
  calc
    ∫ ω, |changeProbEst X N (k : ℝ≥0) ω - p| ∂P
        ≤ ∫ ω, ((((N : ℝ) + 1) / (N : ℝ)) * |A ω - p| + (1 / (N : ℝ)) * |p|) ∂P :=
          integral_mono hint_est hint_rhs hpt
    _ = (((N : ℝ) + 1) / (N : ℝ)) * (∫ ω, |A ω - p| ∂P) + (1 / (N : ℝ)) * |p| := by
          rw [integral_add (hA_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma cov_unitIncrement_eq_var_mul_incrAutocorr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P) (hX0 : X 0 =ᵐ[P] 0) (m : ℕ) :
    cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P] =
      Var[X 1; P] * incrAutocorr X P (m : ℝ≥0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsub1 : X 1 - X 0 =ᵐ[P] X 1 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have hcov_ae : cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P] =
      cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1; P] :=
    TauCeti.covariance_congr_ae EventuallyEq.rfl hsub1
  rw [hcov_ae, incrAutocorr_apply]
  rcases (variance_nonneg (X 1) P).eq_or_lt with hv0 | hv_pos
  · have hmem1 : MemLp (X 1) 2 P := (hgp.hasGaussianLaw_eval 1).memLp_two
    have hae_const : X 1 =ᵐ[P] fun _ ↦ ∫ ω, X 1 ω ∂P :=
      ae_eq_integral_of_variance_eq_zero hmem1 hv0.symm
    have hc0 : cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1; P] = 0 := by
      rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae_const, covariance_const_right]
    rw [hc0, ← hv0, zero_mul]
  · field_simp [hv_pos.ne']

/-- **Strong consistency of `\widehat{p}^{(N)}(k)` under vanishing increment autocorrelation**:
for a zero-mean Gaussian process with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, and
`incrAutocorr X P m → 0` as `m → ∞`, `changeProbEst X N k ω → changeProb X P k` `P`-almost
surely as `N → ∞` (valid even in the degenerate case `Var[X 1; P] = 0`). -/
theorem ae_tendsto_changeProbEst_of_tendsto_incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    (k : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ changeProbEst X N (k : ℝ≥0) ω) atTop (𝓝 (changeProb X P (k : ℝ≥0))) := by
  refine ae_tendsto_changeProbEst_of_tendsto_cov_zero hgp hmean hstat ?_ k
  simpa only [cov_unitIncrement_eq_var_mul_incrAutocorr hgp hX0, mul_zero] using
    hzero.const_mul Var[X 1; P]

/-- **`L¹` consistency of `\widehat{p}^{(N)}(k)` under vanishing increment autocorrelation**. -/
theorem tendsto_l1_changeProbEst_of_tendsto_incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, |changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)| ∂P)
      atTop (𝓝 0) := by
  refine tendsto_l1_changeProbEst_of_tendsto_cov_zero hgp hmean hstat ?_ k
  simpa only [cov_unitIncrement_eq_var_mul_incrAutocorr hgp hX0, mul_zero] using
    hzero.const_mul Var[X 1; P]

/-- **Strong consistency of `\widehat{H}^{(N)}(k)` under vanishing lag covariance**: when in
addition `changeProb X P k ∈ Set.Ioo 0 1`, `hurstDelayEst X N k ω → hurstDelay X P k`
`P`-almost surely as `N → ∞`. -/
theorem ae_tendsto_hurstDelayEst_of_tendsto_cov_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P])
      atTop (𝓝 0))
    {k : ℕ} (hp : changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ hurstDelayEst X N (k : ℝ≥0) ω) atTop (𝓝 (hurstDelay X P (k : ℝ≥0))) := by
  have hcont : ContinuousAt hurstTransform (changeProb X P (k : ℝ≥0)) :=
    (hasDerivAt_hurstTransform hp).continuousAt
  filter_upwards [ae_tendsto_changeProbEst_of_tendsto_cov_zero hgp hmean hstat hzero k] with ω hω
  simpa only [hurstDelayEst_apply, hurstDelay_apply, Function.comp_def] using
    hcont.tendsto.comp hω

/-- **Strong consistency of `\widehat{H}^{(N)}(k)` under vanishing increment autocorrelation**:
when `X 0 =ᵐ[P] 0`, `incrAutocorr X P m → 0`, and `changeProb X P k ∈ Set.Ioo 0 1`,
`hurstDelayEst X N k ω → hurstDelay X P k` `P`-almost surely as `N → ∞`. -/
theorem ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    {k : ℕ} (hp : changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ hurstDelayEst X N (k : ℝ≥0) ω) atTop (𝓝 (hurstDelay X P (k : ℝ≥0))) := by
  refine ae_tendsto_hurstDelayEst_of_tendsto_cov_zero hgp hmean hstat ?_ hp
  simpa only [cov_unitIncrement_eq_var_mul_incrAutocorr hgp hX0, mul_zero] using
    hzero.const_mul Var[X 1; P]

private lemma tendsto_incrAutocorr_zero_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0) := by
  have hdiv := (tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion hfbm hH0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hneg : 0 < -(2 * H - 2) := by linarith
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (2 * H - 2)) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_neg_atTop hneg).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, neg_neg] using hbase
  have hprod : Tendsto
      (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0) / (m : ℝ) ^ (2 * H - 2)) * (m : ℝ) ^ (2 * H - 2))
      atTop (𝓝 ((H * (2 * H - 1)) * 0)) :=
    hdiv.mul hrpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_ne : (m : ℝ) ^ (2 * H - 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  change (incrAutocorr X P (m : ℝ≥0) / ((m : ℝ≥0) : ℝ) ^ (2 * H - 2)) * (m : ℝ) ^ (2 * H - 2) =
    incrAutocorr X P (m : ℝ≥0)
  rw [NNReal.coe_natCast, div_mul_cancel₀ _ hr_ne]

/-- **Strong consistency of `\widehat{p}^{(N)}(k)` for fractional Brownian motion**: for any
`IsFractionalBrownianMotion H X P` with `0 < H < 1` and every `k : ℕ`,
`changeProbEst X N k ω → changeProb X P k` `P`-almost surely as `N → ∞`. -/
theorem ae_tendsto_changeProbEst_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1) (k : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ changeProbEst X N (k : ℝ≥0) ω) atTop (𝓝 (changeProb X P (k : ℝ≥0))) :=
  ae_tendsto_changeProbEst_of_tendsto_incrAutocorr_zero
    hfbm.isGaussianProcess (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval
    (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm)
    (tendsto_incrAutocorr_zero_of_isFractionalBrownianMotion hfbm hH0 hH1) k

/-- **`L¹` consistency of `\widehat{p}^{(N)}(k)` for fractional Brownian motion** (`0 < H < 1`). -/
theorem tendsto_l1_changeProbEst_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1) (k : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, |changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)| ∂P)
      atTop (𝓝 0) :=
  tendsto_l1_changeProbEst_of_tendsto_incrAutocorr_zero
    hfbm.isGaussianProcess (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval
    (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm)
    (tendsto_incrAutocorr_zero_of_isFractionalBrownianMotion hfbm hH0 hH1) k

/-- **Strong consistency of `\widehat{H}^{(N)}(k)` for fractional Brownian motion**: for any
`IsFractionalBrownianMotion H X P` with `0 < H < 1` and every positive integer delay `k ≥ 1`,
`hurstDelayEst X N k ω → H` `P`-almost surely as `N → ∞`. -/
theorem ae_tendsto_hurstDelayEst_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ hurstDelayEst X N (k : ℝ≥0) ω) atTop (𝓝 H) := by
  have hk_pos : (0 : ℝ≥0) < (k : ℝ≥0) := Nat.cast_pos.mpr hk
  have hp_mem : changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1 := by
    have hmem := changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion hfbm hH0 hH1 hk_pos
    exact ⟨hmem.1, hmem.2.trans (by norm_num)⟩
  have hhd_eq : hurstDelay X P (k : ℝ≥0) = H :=
    hurstDelay_eq_of_isFractionalBrownianMotion hfbm hH0 hk_pos
  simpa only [hhd_eq] using ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero
    hfbm.isGaussianProcess (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval
    (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm)
    (tendsto_incrAutocorr_zero_of_isFractionalBrownianMotion hfbm hH0 hH1) hp_mem

end Consistency

/-! ### Derivative of the Hurst transform -/

section HurstTransformDeriv

/-- Explicit formula for `deriv hurstTransform x` on `x ∈ Set.Ioo 0 1`. -/
theorem deriv_hurstTransform_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv hurstTransform x =
      -Real.pi * Real.cos (Real.pi * (1 - x) / 2) /
        (2 * Real.log 2 * Real.sin (Real.pi * (1 - x) / 2)) :=
  (hasDerivAt_hurstTransform hx).deriv

/-- On `Set.Ioo 0 1`, `deriv hurstTransform x` is nonzero (in fact strictly negative). -/
theorem deriv_hurstTransform_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv hurstTransform x ≠ 0 := by
  rw [deriv_hurstTransform_eq hx]
  have hang_pos : 0 < Real.pi * (1 - x) / 2 := by
    have : 0 < 1 - x := sub_pos.mpr hx.2
    positivity
  have hang_lt : Real.pi * (1 - x) / 2 < Real.pi / 2 := by
    have : 1 - x < 1 := by linarith [hx.1]
    exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right Real.pi_pos this) two_pos
  have hcos_pos : 0 < Real.cos (Real.pi * (1 - x) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hang_lt⟩
  have hsin_pos : 0 < Real.sin (Real.pi * (1 - x) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hang_pos (by linarith [Real.pi_pos])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hcos_pos.ne')
    (mul_ne_zero (mul_ne_zero two_ne_zero hlog2_pos.ne') hsin_pos.ne')

end HurstTransformDeriv

/-! ### Autocorrelation decay exponent and square-summability -/

section AutocorrelationDecay

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- When `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C ≠ 0`, existence of an exponent
`β > 1 / 2` with `|incrAutocorr X P τ| * τ ^ β → 0` is equivalent to `H < 3 / 4`. -/
theorem exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ} (hC : C ≠ 0)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    (∃ β > (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0)) ↔ H < 3 / 4 :=
  exists_gt_half_tendsto_abs_mul_rpow_zero_iff hC hc

/-- Polynomial autocorrelation decay `|incrAutocorr X P τ| * τ ^ β → 0` for some `β > 1 / 2`
implies square-summability of integer autocorrelations. -/
theorem summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : ∃ β > (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0)) :
    Summable (fun k : ℕ ↦ (incrAutocorr X P (k : ℝ≥0)) ^ 2) :=
  summable_sq_natCast_of_exists_gt_half_tendsto_zero h

/-- When `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C ≠ 0` and `H < 3 / 4`, the squared
integer increment autocorrelations `fun k : ℕ ↦ (incrAutocorr X P k) ^ 2` are summable. -/
theorem summable_sq_incrAutocorr_of_tendsto_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ} (hC : C ≠ 0)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hH : H < 3 / 4) :
    Summable (fun k : ℕ ↦ (incrAutocorr X P (k : ℝ≥0)) ^ 2) :=
  summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero
    ((exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff hC hc).mpr hH)

/-- **Autocorrelation decay threshold for fractional Brownian motion**: for every
`IsFractionalBrownianMotion H X P` with `0 < H < 1` (including `H = 1 / 2`), existence of
`β > 1 / 2` with `|incrAutocorr X P τ| * τ ^ β → 0` is equivalent to `H < 3 / 4`. -/
theorem exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1) :
    (∃ β > (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0)) ↔ H < 3 / 4 := by
  by_cases hhalf : H = 1 / 2
  · subst hhalf
    constructor
    · intro _; norm_num
    · intro _
      refine ⟨1, by norm_num, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
      rw [incrAutocorr_eq_zero_of_isFractionalBrownianMotion_half hfbm hτ, abs_zero, zero_mul]
  · have hC : H * (2 * H - 1) ≠ 0 := by
      refine mul_ne_zero hH0.ne' ?_
      intro h0
      exact hhalf (by linarith)
    exact exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff hC
      (tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion hfbm hH0)

/-- For fractional Brownian motion with `0 < H < 3 / 4`, integer increment autocorrelations are
square-summable. -/
theorem summable_sq_incrAutocorr_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH34 : H < 3 / 4) :
    Summable (fun k : ℕ ↦ (incrAutocorr X P (k : ℝ≥0)) ^ 2) :=
  summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero
    ((exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion
      hfbm hH0 (by linarith)).mpr hH34)

/-- Sharpness of `H < 3 / 4`: for fractional Brownian motion with `3 / 4 ≤ H < 1`, integer
increment autocorrelations are not square-summable. -/
theorem not_summable_sq_incrAutocorr_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hfbm : IsFractionalBrownianMotion H X P) (hH34 : 3 / 4 ≤ H) (hH1 : H < 1) :
    ¬ Summable (fun k : ℕ ↦ (incrAutocorr X P (k : ℝ≥0)) ^ 2) := by
  have hH0 : 0 < H := by linarith
  set C : ℝ := H * (2 * H - 1)
  have hC_pos : 0 < C := mul_pos hH0 (by linarith)
  have hc : Tendsto (fun k : ℕ ↦ incrAutocorr X P (k : ℝ≥0) / (k : ℝ) ^ (2 * H - 2))
      atTop (𝓝 C) := by
    simpa only [Function.comp_def, NNReal.coe_natCast] using
      (tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion hfbm hH0).comp
        (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hev := (hc.eventually (Ioi_mem_nhds (by linarith : C / 2 < C))).and (Ici_mem_atTop (1 : ℕ))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  have hnot_p : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ (4 * H - 4)) := by
    rw [Real.summable_nat_rpow]
    linarith
  intro hsum
  have hshift : Summable (fun j : ℕ ↦ (incrAutocorr X P ((j + N : ℕ) : ℝ≥0)) ^ 2) :=
    hsum.comp_injective (add_left_injective N)
  have hle : ∀ j : ℕ,
      (C / 2) ^ 2 * ((j + N : ℕ) : ℝ) ^ (4 * H - 4) ≤
        (incrAutocorr X P ((j + N : ℕ) : ℝ≥0)) ^ 2 := by
    intro j
    obtain ⟨hgt, hk1⟩ := hN (j + N) (Nat.le_add_left N j)
    have hk_pos : (0 : ℝ) < ((j + N : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
    have hrpow_pos : 0 < ((j + N : ℕ) : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hk_pos _
    have hlow : (C / 2) * ((j + N : ℕ) : ℝ) ^ (2 * H - 2) ≤
        incrAutocorr X P ((j + N : ℕ) : ℝ≥0) := by
      have hmul := mul_le_mul_of_nonneg_right hgt.le hrpow_pos.le
      rwa [div_mul_cancel₀ _ hrpow_pos.ne'] at hmul
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hrpow_pos.le) hlow 2
    have hrpow_sq : (((j + N : ℕ) : ℝ) ^ (2 * H - 2)) ^ 2 =
        ((j + N : ℕ) : ℝ) ^ (4 * H - 4) := by
      rw [← Real.rpow_natCast (((j + N : ℕ) : ℝ) ^ (2 * H - 2)) 2,
        ← Real.rpow_mul hk_pos.le]
      ring_nf
    calc
      (C / 2) ^ 2 * ((j + N : ℕ) : ℝ) ^ (4 * H - 4)
          = ((C / 2) * ((j + N : ℕ) : ℝ) ^ (2 * H - 2)) ^ 2 := by rw [mul_pow, hrpow_sq]
      _ ≤ (incrAutocorr X P ((j + N : ℕ) : ℝ≥0)) ^ 2 := hsq
  have hdom : Summable (fun j : ℕ ↦ (C / 2) ^ 2 * ((j + N : ℕ) : ℝ) ^ (4 * H - 4)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hle hshift
  have hsum_shift : Summable (fun j : ℕ ↦ ((j + N : ℕ) : ℝ) ^ (4 * H - 4)) := by
    have hinv_ne : (C / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    have hterm : (fun j : ℕ ↦ ((j + N : ℕ) : ℝ) ^ (4 * H - 4)) =
        fun j : ℕ ↦ ((C / 2) ^ 2)⁻¹ * ((C / 2) ^ 2 * ((j + N : ℕ) : ℝ) ^ (4 * H - 4)) := by
      ext j
      field_simp [hinv_ne]
    rw [hterm]
    exact hdom.mul_left ((C / 2) ^ 2)⁻¹
  exact hnot_p ((summable_nat_add_iff N).mp hsum_shift)

/-- Every Gaussian process with `X 0 =ᵐ[P] 0` and covariance-stationary unit increments satisfies
the `< 1 / 2` decay condition `∃ β < 1 / 2, |incrAutocorr X P τ| * τ ^ β → 0` unconditionally
(witnessed by `β = -1`). -/
theorem exists_lt_half_tendsto_abs_incrAutocorr_mul_rpow_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P]) :
    ∃ β < (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0) :=
  exists_lt_half_tendsto_abs_mul_rpow_zero_of_bdd (abs_incrAutocorr_le_one hgp hX0 hstat)

end AutocorrelationDecay

end Papers.arxiv_2111_08661
