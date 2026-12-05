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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import PaperLib.Probability.KacRiceOneDim.FirstMoment
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Change Probabilities, Scale-Dependent Hurst Exponents, and Gaussian Variance Scaling

Formalization in Lean under standard Lean axioms of change probabilities, pattern-occurrence
stationarity, the centered Gaussian arcsine formula, the Hurst transformation and delay-dependent
Hurst exponent, variance-ratio characterization, and the discrete increment-autocorrelation
variance identity from `arXiv:2111.08661v1`.

## Main declarations

- **Change probabilities and invariance**:
  `changeProbAt`, `changeProbAt_def`, `changeProbAt_apply`, `changeProb`, `changeProb_def`,
  `changeProb_apply`, `changeProbAt_zero_left`, `changeProbAt_zero_right`, `changeProb_zero`,
  `changeProbAt_nonneg`, `changeProb_nonneg`, `changeProbAt_le_one`, `changeProb_le_one`,
  `changeProbAt_eq_increment_zeroCrossing`, `changeProb_eq_increment_zeroCrossing`,
  `changeProbAt_comp_strictMono`, `changeProb_comp_strictMono`, `changeProbAt_comp_strictAnti`,
  `changeProb_comp_strictAnti`, `changeProbAt_congr`, `changeProb_congr`.
- **Pattern-occurrence stationarity and Gaussian arcsine formula**:
  `changeProbAt_eq_changeProb_of_identDistrib_increments`,
  `changeProbAt_natCast_eq_changeProb_of_isGaussianProcess`,
  `changeProb_eq_arcsin_of_isGaussianProcess`.
- **Hurst transformation and Hurst exponent of delay `τ`**:
  `hurstTransform`, `hurstTransform_def`, `hurstTransform_apply`, `hurstTransform_zero`,
  `hurstTransform_half`, `hurstTransform_two_thirds`, `strictAntiOn_hurstTransform_Ico`,
  `strictAntiOn_hurstTransform`, `image_hurstTransform_Ioo`, `hurstTransform_le_one`,
  `continuousOn_hurstTransform`, `hasDerivAt_hurstTransform`, `hurstDelay`, `hurstDelay_def`,
  `hurstDelay_apply`, `hurstDelay_zero`, `hurstDelay_comp_strictMono`,
  `hurstDelay_comp_strictAnti`, `hurstDelay_congr`, `hurstDelay_le_one`.
- **Gaussian variance-ratio formula, counterexample, and increment autocorrelation**:
  `covariance_self_two_mul_eq_half_variance`, `hurstDelay_eq_half_logb_variance_ratio`,
  `hurstDelay_eq_half_logb_variance_ratio_of_pos_variance`,
  `exists_gaussianProcess_propchar_counterexample`, `variance_natCast_eq_variance_two_mul_sub`,
  `incrAutocorr`, `incrAutocorr_def`, `incrAutocorr_apply`, `incrAutocorr_zero`,
  `incrAutocorr_zero_of_isGaussianProcess`, `abs_incrAutocorr_le_one`,
  `variance_natCast_eq_mul_sum_incrAutocorr`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
  - Section 1 (monotone transformation invariance, line 170) and Section 2.1 (`\label{sec:methods}`,
    Definition 1, lines 233–238): `changeProbAt`, `changeProb`, `changeProbAt_comp_strictMono`,
    `changeProb_comp_strictMono`, `changeProb_comp_strictAnti`,
    `changeProb_eq_increment_zeroCrossing`.
  - Pattern-occurrence stationarity (`\label{eq:stat}`, lines 240–245):
    `changeProbAt_eq_changeProb_of_identDistrib_increments`,
    `changeProbAt_natCast_eq_changeProb_of_isGaussianProcess`.
  - Centered Gaussian arcsine formula (`\label{eq:Gaussian-formula}`, lines 247–252):
    `changeProb_eq_arcsin_of_isGaussianProcess`.
  - Section 2.2 (`\label{sec:fbm}`, `\label{eq:h}`, Definition 2, lines 287–303):
    `hurstTransform`, `strictAntiOn_hurstTransform`, `image_hurstTransform_Ioo`,
    `hasDerivAt_hurstTransform`, `hurstDelay`.
  - Section 2.3 (`\label{sec:asymptoticProperties}`, Proposition 1 `\label{propchar}`,
    `\label{eq:CovVar}`, lines 310–357) and Appendix (`\label{eq:var-ac-rel}`, lines 803–807):
    `covariance_self_two_mul_eq_half_variance`, `hurstDelay_eq_half_logb_variance_ratio`,
    `hurstDelay_eq_half_logb_variance_ratio_of_pos_variance`,
    `exists_gaussianProcess_propchar_counterexample`,
    `variance_natCast_eq_variance_two_mul_sub`, `incrAutocorr`,
    `variance_natCast_eq_mul_sum_incrAutocorr`.

## Formalization Notes

- **Proposition 1 (`\label{propchar}`, lines 310–316 of `arXiv:2111.08661v1`)**: Under `(A1)`
  (`X_0 = 0` a.s.), `(A2)` (`E[X_t] = 0`), and `0 < \mathrm{Var}(X_\tau) =
  \mathrm{Var}(X_{2\tau} - X_\tau)`, the statement omits `0 < \mathrm{Var}(X_{2\tau})`. On
  `(ℝ, \mathcal{N}(0, 1))`, the centered Gaussian process
  `X_t(\omega) = \sin(\pi t / (2\tau)) \omega` satisfies `X_0 = 0`,
  `\mathrm{Var}(X_\tau) = \mathrm{Var}(X_{2\tau} - X_\tau) = 1`, and `\mathrm{Var}(X_{2\tau}) = 0`,
  yielding `p(\tau) = 1 \notin (0, 1)` where both `\log_2(\sin(\pi(1 - p(\tau))/2))` and
  `\log_2(\mathrm{Var}(X_{2\tau}) / \mathrm{Var}(X_\tau))` evaluate at `0`
  (`exists_gaussianProcess_propchar_counterexample`). Requiring `0 < \mathrm{Var}(X_{2\tau})` (for
  example via standing variance positivity `(A4)`) yields the exact variance-ratio identity across
  all remaining regimes including the collinear boundary `\mathrm{Var}(X_{2\tau}) =
  4\,\mathrm{Var}(X_\tau)` (`hurstDelay_eq_half_logb_variance_ratio`,
  `hurstDelay_eq_half_logb_variance_ratio_of_pos_variance`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2111_08661

/-! ### Shifted and base change probabilities and ordinal invariance -/

section ChangeProb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shifted **change probability** at location `t` and delay `τ` for a real-valued stochastic
process `X : ℝ≥0 → Ω → ℝ` under `P`: the sum of the probabilities of a strict upward step followed
by a non-strict downward step and a non-strict downward step followed by a strict upward step across
`(X t, X (t + τ), X (t + 2 * τ))`. -/
noncomputable def changeProbAt (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t τ : ℝ≥0) : ℝ :=
  P.real {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} +
    P.real {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω}

/-- Definitional expansion of `changeProbAt`. -/
theorem changeProbAt_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    changeProbAt X P = fun t τ ↦
      P.real {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} +
        P.real {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} :=
  rfl

/-- Pointwise evaluation formula for `changeProbAt`. -/
@[grind =]
theorem changeProbAt_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t τ : ℝ≥0) :
    changeProbAt X P t τ =
      P.real {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} +
        P.real {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} :=
  rfl

/-- **Change probability of delay `τ`** at location `0` for a real-valued stochastic process
`X : ℝ≥0 → Ω → ℝ` under `P`. -/
noncomputable def changeProb (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℝ :=
  P.real {ω | X 0 ω < X τ ω ∧ X (2 * τ) ω ≤ X τ ω} +
    P.real {ω | X τ ω ≤ X 0 ω ∧ X τ ω < X (2 * τ) ω}

/-- Definitional expansion of `changeProb`. -/
theorem changeProb_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    changeProb X P = fun τ ↦
      P.real {ω | X 0 ω < X τ ω ∧ X (2 * τ) ω ≤ X τ ω} +
        P.real {ω | X τ ω ≤ X 0 ω ∧ X τ ω < X (2 * τ) ω} :=
  rfl

/-- Pointwise evaluation formula for `changeProb`. -/
@[grind =]
theorem changeProb_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    changeProb X P τ =
      P.real {ω | X 0 ω < X τ ω ∧ X (2 * τ) ω ≤ X τ ω} +
        P.real {ω | X τ ω ≤ X 0 ω ∧ X τ ω < X (2 * τ) ω} :=
  rfl

/-- At location `t = 0`, `changeProbAt` coincides with `changeProb`. -/
@[simp, grind =]
theorem changeProbAt_zero_left (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    changeProbAt X P 0 τ = changeProb X P τ := by
  simp only [changeProbAt_apply, changeProb_apply, zero_add]

/-- At delay `τ = 0`, both change events are empty and `changeProbAt X P t 0 = 0`. -/
@[simp, grind =]
theorem changeProbAt_zero_right (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    changeProbAt X P t 0 = 0 := by
  simp [changeProbAt_apply]

/-- At delay `τ = 0`, `changeProb X P 0 = 0`. -/
@[simp, grind =]
theorem changeProb_zero (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    changeProb X P 0 = 0 := by
  rw [← changeProbAt_zero_left, changeProbAt_zero_right]

/-- `changeProbAt` is always nonnegative. -/
theorem changeProbAt_nonneg (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t τ : ℝ≥0) :
    0 ≤ changeProbAt X P t τ :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- `changeProb` is always nonnegative. -/
theorem changeProb_nonneg (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    0 ≤ changeProb X P τ := by
  rw [← changeProbAt_zero_left]
  exact changeProbAt_nonneg X P 0 τ

/-- Under a probability measure `P` and `P`-a.e. measurable coordinates at `t`, `t + τ`, and
`t + 2 * τ`, `changeProbAt X P t τ ≤ 1`. -/
theorem changeProbAt_le_one (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {t τ : ℝ≥0} (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P) :
    changeProbAt X P t τ ≤ 1 := by
  let A : Set Ω := {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω}
  let B : Set Ω := {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω}
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun ω hA hB ↦ not_le_of_gt hA.1 hB.1
  have hB_meas : NullMeasurableSet B P := by
    have hB1 : NullMeasurableSet {ω | X (t + τ) ω ≤ X t ω} P :=
      (h2.prodMk h1).nullMeasurable (measurableSet_le measurable_fst measurable_snd)
    have hB2 : NullMeasurableSet {ω | X (t + τ) ω < X (t + 2 * τ) ω} P :=
      (h2.prodMk h3).nullMeasurable (measurableSet_lt measurable_fst measurable_snd)
    exact hB1.inter hB2
  rw [changeProbAt_apply,
    ← measureReal_union₀ hB_meas hdisj.aedisjoint (measure_ne_top P _) (measure_ne_top P _)]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Under a probability measure `P` and `P`-a.e. measurable coordinates at `0`, `τ`, and `2 * τ`,
`changeProb X P τ ≤ 1`. -/
theorem changeProb_le_one (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : ℝ≥0} (h0 : AEMeasurable (X 0) P) (h1 : AEMeasurable (X τ) P)
    (h2 : AEMeasurable (X (2 * τ)) P) :
    changeProb X P τ ≤ 1 := by
  rw [← changeProbAt_zero_left]
  refine changeProbAt_le_one X P h0 ?_ ?_
  · simpa only [zero_add] using h1
  · simpa only [zero_add] using h2

/-- Increment (zero-crossing) reformulation of `changeProbAt` in terms of consecutive increments
`X (t + τ) - X t` and `X (t + 2 * τ) - X (t + τ)`. -/
theorem changeProbAt_eq_increment_zeroCrossing (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t τ : ℝ≥0) :
    changeProbAt X P t τ =
      P.real {ω | 0 < X (t + τ) ω - X t ω ∧ X (t + 2 * τ) ω - X (t + τ) ω ≤ 0} +
        P.real {ω | X (t + τ) ω - X t ω ≤ 0 ∧ 0 < X (t + 2 * τ) ω - X (t + τ) ω} := by
  simp only [changeProbAt_apply, sub_pos, sub_nonpos]

/-- Increment (zero-crossing) reformulation of `changeProb` in terms of
`(X τ - X 0, X (2 * τ) - X τ)`. -/
theorem changeProb_eq_increment_zeroCrossing (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    changeProb X P τ =
      P.real {ω | 0 < X τ ω - X 0 ω ∧ X (2 * τ) ω - X τ ω ≤ 0} +
        P.real {ω | X τ ω - X 0 ω ≤ 0 ∧ 0 < X (2 * τ) ω - X τ ω} := by
  simp only [changeProb_apply, sub_pos, sub_nonpos]

/-- Invariance of `changeProbAt` under composition with any strictly increasing function `φ`. -/
@[simp]
theorem changeProbAt_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t τ : ℝ≥0) :
    changeProbAt (fun s ω ↦ φ (X s ω)) P t τ = changeProbAt X P t τ := by
  simp only [changeProbAt_apply, hφ.lt_iff_lt, hφ.le_iff_le]

/-- Invariance of `changeProb` under composition with any strictly increasing function `φ`. -/
@[simp]
theorem changeProb_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    changeProb (fun t ω ↦ φ (X t ω)) P τ = changeProb X P τ := by
  simp only [changeProb_apply, hφ.lt_iff_lt, hφ.le_iff_le]

/-- Invariance of `changeProbAt` under composition with a strictly decreasing function `φ` when the
consecutive equality events at `(t, t + τ)` and `(t + τ, t + 2 * τ)` are `P`-null. -/
theorem changeProbAt_comp_strictAnti {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {t τ : ℝ≥0}
    (ht1 : P {ω | X t ω = X (t + τ) ω} = 0)
    (ht2 : P {ω | X (t + τ) ω = X (t + 2 * τ) ω} = 0) :
    changeProbAt (fun s ω ↦ φ (X s ω)) P t τ = changeProbAt X P t τ := by
  simp only [changeProbAt_apply, hφ.lt_iff_gt, hφ.le_iff_ge]
  have h1 : P.real {ω | X (t + τ) ω < X t ω ∧ X (t + τ) ω ≤ X (t + 2 * τ) ω} =
      P.real {ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} := by
    refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun ω ⟨⟨hA1, hA2⟩, hnot⟩ ↦ ?_) ht2
      exact hA2.eq_of_not_lt fun hlt ↦ hnot ⟨hA1.le, hlt⟩
    · refine measure_mono_null (fun ω ⟨⟨hB1, hB2⟩, hnot⟩ ↦ ?_) ht1
      exact (hB1.eq_of_not_lt fun hlt ↦ hnot ⟨hlt, hB2.le⟩).symm
  have h2 : P.real {ω | X t ω ≤ X (t + τ) ω ∧ X (t + 2 * τ) ω < X (t + τ) ω} =
      P.real {ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} := by
    refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun ω ⟨⟨hA1, hA2⟩, hnot⟩ ↦ ?_) ht1
      exact hA1.eq_of_not_lt fun hlt ↦ hnot ⟨hlt, hA2.le⟩
    · refine measure_mono_null (fun ω ⟨⟨hB1, hB2⟩, hnot⟩ ↦ ?_) ht2
      exact (hB2.eq_of_not_lt fun hlt ↦ hnot ⟨hB1.le, hlt⟩).symm
  rw [h1, h2, add_comm]

/-- Invariance of `changeProb` under composition with a strictly decreasing function `φ` when
`P {ω | X 0 ω = X τ ω} = 0` and `P {ω | X τ ω = X (2 * τ) ω} = 0`. -/
theorem changeProb_comp_strictAnti {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {τ : ℝ≥0}
    (h0 : P {ω | X 0 ω = X τ ω} = 0)
    (h1 : P {ω | X τ ω = X (2 * τ) ω} = 0) :
    changeProb (fun t ω ↦ φ (X t ω)) P τ = changeProb X P τ := by
  rw [← changeProbAt_zero_left, ← changeProbAt_zero_left]
  refine changeProbAt_comp_strictAnti hφ X P ?_ ?_
  · simpa only [zero_add] using h0
  · simpa only [zero_add] using h1

/-- Modification congruence for `changeProbAt`: processes that agree `P`-almost surely at `t`,
`t + τ`, and `t + 2 * τ` have equal shifted change probabilities. -/
theorem changeProbAt_congr {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {t τ : ℝ≥0}
    (h0 : X t =ᵐ[P] Y t) (h1 : X (t + τ) =ᵐ[P] Y (t + τ))
    (h2 : X (t + 2 * τ) =ᵐ[P] Y (t + 2 * τ)) :
    changeProbAt X P t τ = changeProbAt Y P t τ := by
  rw [changeProbAt_apply, changeProbAt_apply]
  have hev1 :
      ({ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} : Set Ω) =ᵐ[P]
        {ω | Y t ω < Y (t + τ) ω ∧ Y (t + 2 * τ) ω ≤ Y (t + τ) ω} := by
    filter_upwards [h0, h1, h2] with ω e0 e1 e2
    rw [e0, e1, e2]
  have hev2 :
      ({ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} : Set Ω) =ᵐ[P]
        {ω | Y (t + τ) ω ≤ Y t ω ∧ Y (t + τ) ω < Y (t + 2 * τ) ω} := by
    filter_upwards [h0, h1, h2] with ω e0 e1 e2
    rw [e0, e1, e2]
  rw [measureReal_congr hev1, measureReal_congr hev2]

/-- Modification congruence for `changeProb`: processes that agree `P`-almost surely at `0`, `τ`,
and `2 * τ` have equal change probabilities at delay `τ`. -/
theorem changeProb_congr {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {τ : ℝ≥0}
    (h0 : X 0 =ᵐ[P] Y 0) (h1 : X τ =ᵐ[P] Y τ) (h2 : X (2 * τ) =ᵐ[P] Y (2 * τ)) :
    changeProb X P τ = changeProb Y P τ := by
  rw [← changeProbAt_zero_left, ← changeProbAt_zero_left]
  refine changeProbAt_congr h0 ?_ ?_
  · simpa only [zero_add] using h1
  · simpa only [zero_add] using h2

end ChangeProb

/-! ### Pattern-occurrence stationarity and Gaussian process increment helpers -/

section Stationarity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If the consecutive increment pair `(X (t + τ) - X t, X (t + 2 * τ) - X (t + τ))` has the same
joint distribution under `P` as `(X τ - X 0, X (2 * τ) - X τ)`, then
`changeProbAt X P t τ = changeProb X P τ`. -/
theorem changeProbAt_eq_changeProb_of_identDistrib_increments
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {t τ : ℝ≥0}
    (h : IdentDistrib
      (fun ω ↦ (X (t + τ) ω - X t ω, X (t + 2 * τ) ω - X (t + τ) ω))
      (fun ω ↦ (X τ ω - X 0 ω, X (2 * τ) ω - X τ ω)) P P) :
    changeProbAt X P t τ = changeProb X P τ := by
  rw [changeProbAt_eq_increment_zeroCrossing, changeProb_eq_increment_zeroCrossing]
  let S₁ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 ≤ 0}
  let S₂ : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ 0 < p.2}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  have heq1 := congrArg ENNReal.toReal (h.measure_mem_eq hS₁)
  have heq2 := congrArg ENNReal.toReal (h.measure_mem_eq hS₂)
  exact congrArg₂ (· + ·) heq1 heq2

private lemma hasGaussianLaw_two_increments_toLp
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (a₀ a₁ a₂ : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![X a₁ ω - X a₀ ω, X a₂ ω - X a₁ ω]) P := by
  classical
  let I : Finset ℝ≥0 := {a₀, a₁, a₂}
  have ha₀ : a₀ ∈ I := by simp [I]
  have ha₁ : a₁ ∈ I := by simp [I]
  have ha₂ : a₂ ∈ I := by simp [I]
  let L₀ : (I → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun f := ![f ⟨a₁, ha₁⟩ - f ⟨a₀, ha₀⟩, f ⟨a₂, ha₂⟩ - f ⟨a₁, ha₁⟩]
      map_add' f g := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c f := by ext i; fin_cases i <;> simp <;> ring
      cont := by fun_prop }
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hmap := ((hgp.hasGaussianLaw I).map_fun L₀).map_equiv_fun e
  refine hmap.congr (.of_forall fun ω ↦ ?_)
  ext i
  fin_cases i <;> simp [L₀, e]

private lemma identDistrib_prod_of_centered_bivariate_gaussian
    {U₁ U₂ V₁ V₂ : Ω → ℝ} {P : Measure Ω}
    (hU : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![U₁ ω, U₂ ω]) P)
    (hV : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![V₁ ω, V₂ ω]) P)
    (hmU₁ : ∫ ω, U₁ ω ∂P = 0) (hmU₂ : ∫ ω, U₂ ω ∂P = 0)
    (hmV₁ : ∫ ω, V₁ ω ∂P = 0) (hmV₂ : ∫ ω, V₂ ω ∂P = 0)
    (hc11 : cov[U₁, U₁; P] = cov[V₁, V₁; P])
    (hc22 : cov[U₂, U₂; P] = cov[V₂, V₂; P])
    (hc12 : cov[U₁, U₂; P] = cov[V₁, V₂; P]) :
    IdentDistrib (fun ω ↦ (U₁ ω, U₂ ω)) (fun ω ↦ (V₁ ω, V₂ ω)) P P := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun x := x 1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hU₁ : MemLp U₁ 2 P := (hU.map_fun π₀).memLp_two
  have hU₂ : MemLp U₂ 2 P := (hU.map_fun π₁).memLp_two
  have hV₁ : MemLp V₁ 2 P := (hV.map_fun π₀).memLp_two
  have hV₂ : MemLp V₂ 2 P := (hV.map_fun π₁).memLp_two
  have hIdLp : IdentDistrib
      (fun ω ↦ WithLp.toLp 2 ![U₁ ω, U₂ ω])
      (fun ω ↦ WithLp.toLp 2 ![V₁ ω, V₂ ω]) P P := by
    refine ⟨hU.aemeasurable, hV.aemeasurable, Measure.ext_of_charFun (funext fun z ↦ ?_)⟩
    rw [hU.charFun_map_eq z, hV.charFun_map_eq z]
    have hlinU : (fun ω ↦ ⟪z, WithLp.toLp 2 ![U₁ ω, U₂ ω]⟫) =
        fun ω ↦ z 0 * U₁ ω + z 1 * U₂ ω := by
      ext ω
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    have hlinV : (fun ω ↦ ⟪z, WithLp.toLp 2 ![V₁ ω, V₂ ω]⟫) =
        fun ω ↦ z 0 * V₁ ω + z 1 * V₂ ω := by
      ext ω
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hlinU, hlinV]
    have hintU : ∫ ω, (z 0 * U₁ ω + z 1 * U₂ ω) ∂P = 0 := by
      rw [integral_add ((hU₁.integrable one_le_two).const_mul _)
        ((hU₂.integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, hmU₁, hmU₂]
      ring
    have hintV : ∫ ω, (z 0 * V₁ ω + z 1 * V₂ ω) ∂P = 0 := by
      rw [integral_add ((hV₁.integrable one_le_two).const_mul _)
        ((hV₂.integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, hmV₁, hmV₂]
      ring
    have hvar_eq :
        Var[fun ω ↦ z 0 * U₁ ω + z 1 * U₂ ω; P] =
          Var[fun ω ↦ z 0 * V₁ ω + z 1 * V₂ ω; P] := by
      rw [variance_fun_add (hU₁.const_mul _) (hU₂.const_mul _),
        variance_fun_add (hV₁.const_mul _) (hV₂.const_mul _),
        variance_const_mul, variance_const_mul, variance_const_mul, variance_const_mul,
        ← covariance_self hU₁.aemeasurable, ← covariance_self hU₂.aemeasurable,
        ← covariance_self hV₁.aemeasurable, ← covariance_self hV₂.aemeasurable,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        hc11, hc22, hc12]
    rw [hintU, hintV, hvar_eq]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
    (π₀.continuous.prodMk π₁.continuous).measurable
  exact hIdLp.comp hmeas

private lemma unit_increment_cov_shift
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s a b : ℝ≥0) :
    cov[X (s + a + 1) - X (s + a), X (s + b + 1) - X (s + b); P] =
      cov[X (a + 1) - X a, X (b + 1) - X b; P] := by
  rcases le_total b a with hba | hab
  · have ha : b + (a - b) = a := add_tsub_cancel_of_le hba
    have hsa : (s + b) + (a - b) = s + a := by rw [add_assoc, ha]
    have h := hstat (a - b) (s + b) b
    rwa [hsa, ha] at h
  · have hb : a + (b - a) = b := add_tsub_cancel_of_le hab
    have hsb : (s + a) + (b - a) = s + b := by rw [add_assoc, hb]
    rw [covariance_comm, covariance_comm (X (a + 1) - X a)]
    have h := hstat (b - a) (s + a) a
    rwa [hsb, hb] at h

private lemma natCast_increment_eq_sum_unit
    (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) :
    X (s + (n : ℝ≥0)) - X s =
      ∑ i ∈ Finset.range n, (X (s + (i : ℝ≥0) + 1) - X (s + (i : ℝ≥0))) := by
  ext ω
  rw [Finset.sum_apply]
  have htel := Finset.sum_range_sub (fun i : ℕ ↦ X (s + (i : ℝ≥0)) ω) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at htel
  exact htel.symm

private lemma cov_natCast_increments_shift
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s a b : ℝ≥0) (m n : ℕ) :
    cov[X (s + a + (m : ℝ≥0)) - X (s + a), X (s + b + (n : ℝ≥0)) - X (s + b); P] =
      cov[X (a + (m : ℝ≥0)) - X a, X (b + (n : ℝ≥0)) - X b; P] := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmem : ∀ u : ℝ≥0, MemLp (X (u + 1) - X u) 2 P :=
    fun u ↦ hgp.hasGaussianLaw_sub.memLp_two
  rw [natCast_increment_eq_sum_unit X (s + a) m,
    natCast_increment_eq_sum_unit X (s + b) n,
    natCast_increment_eq_sum_unit X a m,
    natCast_increment_eq_sum_unit X b n,
    covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _),
    covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [add_assoc] using unit_increment_cov_shift hstat s (a + i) (b + j)

/-- For a zero-mean Gaussian process whose unit increments `(X (t + 1) - X t)_{t ≥ 0}` have
shift-invariant covariances, pattern occurrences are stationary at all integer delays `n : ℕ`:
`changeProbAt X P t (n : ℝ≥0) = changeProb X P (n : ℝ≥0)`. -/
theorem changeProbAt_natCast_eq_changeProb_of_isGaussianProcess
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (t : ℝ≥0) (n : ℕ) :
    changeProbAt X P t (n : ℝ≥0) = changeProb X P (n : ℝ≥0) := by
  refine changeProbAt_eq_changeProb_of_identDistrib_increments ?_
  have hm_sub : ∀ u v : ℝ≥0, ∫ ω, (X u ω - X v ω) ∂P = 0 := fun u v ↦ by
    rw [integral_sub (hgp.hasGaussianLaw_eval u).integrable
      (hgp.hasGaussianLaw_eval v).integrable, hmean u, hmean v, sub_zero]
  have h2n : (2 : ℝ≥0) * (n : ℝ≥0) = (n : ℝ≥0) + (n : ℝ≥0) := two_mul _
  have ht2n : t + (2 : ℝ≥0) * (n : ℝ≥0) = t + (n : ℝ≥0) + (n : ℝ≥0) := by
    rw [h2n, add_assoc]
  refine identDistrib_prod_of_centered_bivariate_gaussian
    (hasGaussianLaw_two_increments_toLp hgp t (t + n) (t + 2 * n))
    (hasGaussianLaw_two_increments_toLp hgp 0 n (2 * n))
    (hm_sub _ _) (hm_sub _ _) (hm_sub _ _) (hm_sub _ _) ?_ ?_ ?_
  · have h := cov_natCast_increments_shift hgp hstat t 0 0 n n
    simp only [add_zero, zero_add] at h
    exact h
  · rw [ht2n, h2n]
    exact cov_natCast_increments_shift hgp hstat t n n n n
  · rw [ht2n, h2n]
    have h := cov_natCast_increments_shift hgp hstat t 0 n n n
    simp only [add_zero, zero_add] at h
    exact h

end Stationarity

/-! ### Centered Gaussian arcsine formula for change probabilities -/

section GaussianArcsin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma sq_covariance_le_variance_mul
    {Y₁ Y₂ : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    cov[Y₁, Y₂; P] ^ 2 ≤ Var[Y₁; P] * Var[Y₂; P] := by
  by_cases hu : Var[Y₁; P] = 0
  · have hquad : ∀ s : ℝ, 0 ≤ 2 * s * cov[Y₁, Y₂; P] + Var[Y₂; P] := fun s ↦ by
      have hv := variance_nonneg (s • Y₁ + Y₂) P
      rw [variance_add (hY₁.const_smul s) hY₂, variance_smul, covariance_smul_left, hu] at hv
      linarith
    have hc0 : cov[Y₁, Y₂; P] = 0 := by
      by_contra hne
      have hspec := hquad (-(Var[Y₂; P] + 1) / (2 * cov[Y₁, Y₂; P]))
      have hsimpl :
          2 * (-(Var[Y₂; P] + 1) / (2 * cov[Y₁, Y₂; P])) * cov[Y₁, Y₂; P] + Var[Y₂; P] = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hc0, hu]
  · have hu_pos : 0 < Var[Y₁; P] := lt_of_le_of_ne (variance_nonneg Y₁ P) (Ne.symm hu)
    have hv := variance_nonneg ((-cov[Y₁, Y₂; P] / Var[Y₁; P]) • Y₁ + Y₂) P
    rw [variance_add (hY₁.const_smul _) hY₂, variance_smul, covariance_smul_left] at hv
    have hmul : 0 ≤ Var[Y₁; P] *
        (((-cov[Y₁, Y₂; P] / Var[Y₁; P]) ^ 2 * Var[Y₁; P] +
          2 * ((-cov[Y₁, Y₂; P] / Var[Y₁; P]) * cov[Y₁, Y₂; P]) + Var[Y₂; P])) :=
      mul_nonneg hu_pos.le hv
    have hid : Var[Y₁; P] *
        (((-cov[Y₁, Y₂; P] / Var[Y₁; P]) ^ 2 * Var[Y₁; P] +
          2 * ((-cov[Y₁, Y₂; P] / Var[Y₁; P]) * cov[Y₁, Y₂; P]) + Var[Y₂; P])) =
        Var[Y₁; P] * Var[Y₂; P] - cov[Y₁, Y₂; P] ^ 2 := by
      field_simp [hu]
      ring
    linarith

private lemma arccos_div_pi_eq_one_sub_arcsin_sqrt {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    Real.arccos ρ / Real.pi = 1 - (2 / Real.pi) * Real.arcsin √(ρ / 2 + 1 / 2) := by
  set θ := Real.arccos ρ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg ρ
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi ρ
  have hcosθ : Real.cos θ = ρ := Real.cos_arccos hρ1 hρ2
  have hhalf : ρ / 2 + 1 / 2 = Real.cos (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcosθ] at h2
    linarith
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsqrt : √(ρ / 2 + 1 / 2) = Real.sin (Real.pi / 2 - θ / 2) := by
    rw [hhalf, Real.sqrt_sq hcos_nonneg, Real.sin_pi_div_two_sub]
  have harcsin : Real.arcsin √(ρ / 2 + 1 / 2) = Real.pi / 2 - θ / 2 := by
    rw [hsqrt]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
  rw [harcsin]
  field_simp [Real.pi_ne_zero]
  ring

private lemma measure_eq_zero_of_hasGaussianLaw_pos_var
    {Y : Ω → ℝ} {P : Measure Ω} (hY : HasGaussianLaw Y P) (hvar : 0 < Var[Y; P]) :
    P {ω | Y ω = 0} = 0 := by
  have hv_ne : Var[Y; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  have hns : NullSingletonClass (gaussianReal P[Y] Var[Y; P].toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  have hmap : P {ω | Y ω = 0} = (P.map Y) {0} :=
    (Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0)).symm
  rw [hmap, hY.map_eq_gaussianReal]
  exact @measure_singleton _ _ _ hns 0

private lemma changeProb_eq_measureReal_mul_lt_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {τ : ℝ≥0}
    (hY₁_meas : AEMeasurable (X τ - X 0) P)
    (hY₂_meas : AEMeasurable (X (2 * τ) - X τ) P)
    (hz₁ : P {ω | (X τ - X 0) ω = 0} = 0)
    (hz₂ : P {ω | (X (2 * τ) - X τ) ω = 0} = 0) :
    changeProb X P τ = P.real {ω | (X τ ω - X 0 ω) * (X (2 * τ) ω - X τ ω) < 0} := by
  let Y₁ : Ω → ℝ := X τ - X 0
  let Y₂ : Ω → ℝ := X (2 * τ) - X τ
  rw [changeProb_eq_increment_zeroCrossing]
  let E₁ : Set Ω := {ω | 0 < Y₁ ω ∧ Y₂ ω ≤ 0}
  let E₂ : Set Ω := {ω | Y₁ ω ≤ 0 ∧ 0 < Y₂ ω}
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_le_of_gt h1.1 h2.1
  have hE₂_meas : NullMeasurableSet E₂ P :=
    (hY₁_meas.nullMeasurable measurableSet_Iic).inter
      (hY₂_meas.nullMeasurable measurableSet_Ioi)
  change P.real E₁ + P.real E₂ = P.real {ω | Y₁ ω * Y₂ ω < 0}
  rw [← measureReal_union₀ hE₂_meas hdisj.aedisjoint (measure_ne_top P _) (measure_ne_top P _)]
  refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (fun ω ⟨heu, hnot⟩ ↦ ?_) (measure_union_null hz₁ hz₂)
    rcases heu with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · right
      exact hb.eq_of_not_lt fun hlt ↦ hnot (mul_neg_of_pos_of_neg ha hlt)
    · left
      exact ha.eq_of_not_lt fun hlt ↦ hnot (mul_neg_of_neg_of_pos hlt hb)
  · refine measure_mono_null (fun ω ⟨hmul, hnot⟩ ↦ ?_) (measure_empty (μ := P))
    rcases mul_neg_iff.mp (Set.mem_ofPred.mp hmul) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (hnot (Or.inl ⟨ha, hb.le⟩)).elim
    · exact (hnot (Or.inr ⟨ha.le, hb⟩)).elim

private lemma measureReal_mul_lt_zero_of_abs_corr_eq_one
    {Y₁ Y₂ : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hm₁ : ∫ ω, Y₁ ω ∂P = 0) (hm₂ : ∫ ω, Y₂ ω ∂P = 0)
    (hz₁ : P {ω | Y₁ ω = 0} = 0)
    (hvar1 : 0 < Var[Y₁; P]) (hvar2 : 0 < Var[Y₂; P])
    (hρ_eq : |cov[Y₁, Y₂; P] / √(Var[Y₁; P] * Var[Y₂; P])| = 1) :
    P.real {ω | Y₁ ω * Y₂ ω < 0} =
      Real.arccos (cov[Y₁, Y₂; P] / √(Var[Y₁; P] * Var[Y₂; P])) / Real.pi := by
  set u := Var[Y₁; P]
  set v := Var[Y₂; P]
  set w := cov[Y₁, Y₂; P]
  set ρ := w / √(u * v)
  have hsqrt_pos : 0 < √(u * v) := Real.sqrt_pos.mpr (mul_pos hvar1 hvar2)
  set σ₁ := √u
  set σ₂ := √v
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hvar1
  have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr hvar2
  have hσ_prod : √(u * v) = σ₁ * σ₂ := Real.sqrt_mul hvar1.le v
  rcases eq_or_eq_neg_of_abs_eq hρ_eq with hρ1 | hρ_neg1
  · have hw_eq : w = σ₁ * σ₂ := by
      have := (div_eq_one_iff_eq hsqrt_pos.ne').mp hρ1
      rwa [hσ_prod] at this
    let D : Ω → ℝ := (1 / σ₂) • Y₂ - (1 / σ₁) • Y₁
    have hD_mem : MemLp D 2 P := (hY₂.const_smul _).sub (hY₁.const_smul _)
    have hD_var : Var[D; P] = 0 := by
      rw [variance_sub (hY₂.const_smul _) (hY₁.const_smul _),
        variance_smul, variance_smul, covariance_smul_left, covariance_smul_right,
        covariance_comm Y₂ Y₁]
      change (1 / σ₂) ^ 2 * v - 2 * ((1 / σ₂) * ((1 / σ₁) * w)) + (1 / σ₁) ^ 2 * u = 0
      rw [hw_eq, ← Real.sq_sqrt hvar1.le, ← Real.sq_sqrt hvar2.le]
      field_simp [hσ₁.ne', hσ₂.ne']
      ring
    have hD_int : P[D] = 0 := by
      change ∫ ω, ((1 / σ₂) * Y₂ ω - (1 / σ₁) * Y₁ ω) ∂P = 0
      rw [integral_sub ((hY₂.integrable one_le_two).const_mul _)
        ((hY₁.integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, hm₁, hm₂]
      ring
    have hD_ae := ae_eq_integral_of_variance_eq_zero hD_mem hD_var
    have hnull : P {ω | Y₁ ω * Y₂ ω < 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hD_ae] with ω hω
      rw [hD_int] at hω
      change (1 / σ₂) * Y₂ ω - (1 / σ₁) * Y₁ ω = 0 at hω
      have hY₂_eq : Y₂ ω = (σ₂ / σ₁) * Y₁ ω := by
        have := congrArg (σ₂ * ·) hω
        field_simp [hσ₁.ne', hσ₂.ne'] at this ⊢
        linarith
      rw [hY₂_eq, not_lt]
      have : Y₁ ω * (σ₂ / σ₁ * Y₁ ω) = (σ₂ / σ₁) * Y₁ ω ^ 2 := by ring
      rw [this]
      positivity
    rw [measureReal_def, hnull, ENNReal.toReal_zero, hρ1, Real.arccos_one, zero_div]
  · have hw_eq : w = -(σ₁ * σ₂) := by
      have : w / (σ₁ * σ₂) = -1 := by rwa [← hσ_prod]
      have := (div_eq_iff (mul_ne_zero hσ₁.ne' hσ₂.ne')).mp this
      linarith
    let S : Ω → ℝ := (1 / σ₂) • Y₂ + (1 / σ₁) • Y₁
    have hS_mem : MemLp S 2 P := (hY₂.const_smul _).add (hY₁.const_smul _)
    have hS_var : Var[S; P] = 0 := by
      rw [variance_add (hY₂.const_smul _) (hY₁.const_smul _),
        variance_smul, variance_smul, covariance_smul_left, covariance_smul_right,
        covariance_comm Y₂ Y₁]
      change (1 / σ₂) ^ 2 * v + 2 * ((1 / σ₂) * ((1 / σ₁) * w)) + (1 / σ₁) ^ 2 * u = 0
      rw [hw_eq, ← Real.sq_sqrt hvar1.le, ← Real.sq_sqrt hvar2.le]
      field_simp [hσ₁.ne', hσ₂.ne']
      ring
    have hS_int : P[S] = 0 := by
      change ∫ ω, ((1 / σ₂) * Y₂ ω + (1 / σ₁) * Y₁ ω) ∂P = 0
      rw [integral_add ((hY₂.integrable one_le_two).const_mul _)
        ((hY₁.integrable one_le_two).const_mul _),
        integral_const_mul, integral_const_mul, hm₁, hm₂]
      ring
    have hS_ae := ae_eq_integral_of_variance_eq_zero hS_mem hS_var
    have hae_set : ({ω | Y₁ ω * Y₂ ω < 0} : Set Ω) =ᵐ[P] ({ω | Y₁ ω = 0} : Set Ω)ᶜ := by
      filter_upwards [hS_ae] with ω hω
      rw [hS_int] at hω
      change (1 / σ₂) * Y₂ ω + (1 / σ₁) * Y₁ ω = 0 at hω
      have hY₂_eq : Y₂ ω = -(σ₂ / σ₁) * Y₁ ω := by
        have := congrArg (σ₂ * ·) hω
        field_simp [hσ₁.ne', hσ₂.ne'] at this ⊢
        linarith
      have hprod : Y₁ ω * Y₂ ω = -(σ₂ / σ₁) * Y₁ ω ^ 2 := by rw [hY₂_eq]; ring
      have hratio : 0 < σ₂ / σ₁ := div_pos hσ₂ hσ₁
      constructor
      · intro hlt h0
        change Y₁ ω * Y₂ ω < 0 at hlt
        change Y₁ ω = 0 at h0
        rw [h0, zero_mul] at hlt
        exact lt_irrefl 0 hlt
      · intro hne
        change Y₁ ω ≠ 0 at hne
        rw [hprod]
        have hsq : 0 < Y₁ ω ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
    rw [measureReal_congr hae_set,
      measureReal_compl₀ (NullMeasurableSet.of_null hz₁), probReal_univ,
      measureReal_def, hz₁, ENNReal.toReal_zero, sub_zero,
      hρ_neg1, Real.arccos_neg_one, div_self Real.pi_ne_zero]

/-- **Gaussian arcsine formula for change probabilities**: for a zero-mean Gaussian process `X`
whose consecutive increments `X τ - X 0` and `X (2 * τ) - X τ` have strictly positive variances,
`changeProb X P τ = 1 - (2 / π) * arcsin √(Cov(X τ - X 0, X (2 * τ) - X τ) /
(2 * √(Var(X τ - X 0) * Var(X (2 * τ) - X τ))) + 1 / 2)`. -/
theorem changeProb_eq_arcsin_of_isGaussianProcess
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    {τ : ℝ≥0}
    (hvar1 : 0 < Var[X τ - X 0; P])
    (hvar2 : 0 < Var[X (2 * τ) - X τ; P]) :
    changeProb X P τ =
      1 - (2 / Real.pi) *
        Real.arcsin √(cov[X τ - X 0, X (2 * τ) - X τ; P] /
          (2 * √(Var[X τ - X 0; P] * Var[X (2 * τ) - X τ; P])) + 1 / 2) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let Y₁ : Ω → ℝ := X τ - X 0
  let Y₂ : Ω → ℝ := X (2 * τ) - X τ
  have hY₁ : HasGaussianLaw Y₁ P := hgp.hasGaussianLaw_sub
  have hY₂ : HasGaussianLaw Y₂ P := hgp.hasGaussianLaw_sub
  have hm₁ : ∫ ω, Y₁ ω ∂P = 0 := by
    change ∫ ω, (X τ ω - X 0 ω) ∂P = 0
    rw [integral_sub (hgp.hasGaussianLaw_eval τ).integrable
      (hgp.hasGaussianLaw_eval 0).integrable, hmean τ, hmean 0, sub_zero]
  have hm₂ : ∫ ω, Y₂ ω ∂P = 0 := by
    change ∫ ω, (X (2 * τ) ω - X τ ω) ∂P = 0
    rw [integral_sub (hgp.hasGaussianLaw_eval (2 * τ)).integrable
      (hgp.hasGaussianLaw_eval τ).integrable, hmean (2 * τ), hmean τ, sub_zero]
  have hz₁ : P {ω | Y₁ ω = 0} = 0 := measure_eq_zero_of_hasGaussianLaw_pos_var hY₁ hvar1
  have hz₂ : P {ω | Y₂ ω = 0} = 0 := measure_eq_zero_of_hasGaussianLaw_pos_var hY₂ hvar2
  have hcp_mul : changeProb X P τ = P.real {ω | Y₁ ω * Y₂ ω < 0} :=
    changeProb_eq_measureReal_mul_lt_zero hY₁.aemeasurable hY₂.aemeasurable hz₁ hz₂
  set u := Var[Y₁; P]
  set v := Var[Y₂; P]
  set w := cov[Y₁, Y₂; P]
  have hsqrt_pos : 0 < √(u * v) := Real.sqrt_pos.mpr (mul_pos hvar1 hvar2)
  set ρ := w / √(u * v)
  have hcs : w ^ 2 ≤ u * v := sq_covariance_le_variance_mul hY₁.memLp_two hY₂.memLp_two
  have habs_w : |w| ≤ √(u * v) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have habs_ρ : |ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_one hsqrt_pos).mpr habs_w
  have hρ_bounds : -1 ≤ ρ ∧ ρ ≤ 1 := abs_le.mp habs_ρ
  have hprob_arccos : P.real {ω | Y₁ ω * Y₂ ω < 0} = Real.arccos ρ / Real.pi := by
    rcases habs_ρ.lt_or_eq with hρ_lt | hρ_eq
    · have hYW : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![Y₁ ω, Y₂ ω]) P :=
        hasGaussianLaw_two_increments_toLp hgp 0 τ (2 * τ)
      have hu_int : u = ∫ ω, Y₁ ω ^ 2 ∂P := variance_of_integral_eq_zero hY₁.aemeasurable hm₁
      have hv_int : v = ∫ ω, Y₂ ω ^ 2 ∂P := variance_of_integral_eq_zero hY₂.aemeasurable hm₂
      have hw_int : w = ∫ ω, Y₁ ω * Y₂ ω ∂P := by
        rw [show w = cov[Y₁, Y₂; P] from rfl, covariance_eq_sub hY₁.memLp_two hY₂.memLp_two,
          hm₁, zero_mul, sub_zero]
        rfl
      have hmeas := measure_mul_lt_zero_of_hasGaussianLaw hYW hm₁ hm₂ hu_int hv_int hw_int
        hvar1 hvar2 hρ_lt
      rw [Measure.real_def, hmeas,
        ENNReal.toReal_ofReal (div_nonneg (Real.arccos_nonneg ρ) Real.pi_pos.le)]
    · exact measureReal_mul_lt_zero_of_abs_corr_eq_one hY₁.memLp_two hY₂.memLp_two hm₁ hm₂ hz₁
        hvar1 hvar2 hρ_eq
  rw [hcp_mul, hprob_arccos, arccos_div_pi_eq_one_sub_arcsin_sqrt hρ_bounds.1 hρ_bounds.2]
  have hdiv : ρ / 2 = w / (2 * √(u * v)) := by
    dsimp [ρ]
    ring
  rw [hdiv]

end GaussianArcsin

/-! ### Hurst transformation and scale-dependent Hurst exponent of delay `τ` -/

section HurstTransform

/-- The **Hurst transformation** `h(x) = 1 + log₂(sin(π (1 - x) / 2))` mapping change probabilities
`x ∈ (0, 1)` to Hurst exponents in `(-∞, 1)`. -/
noncomputable def hurstTransform (x : ℝ) : ℝ :=
  1 + Real.logb 2 (Real.sin (Real.pi * (1 - x) / 2))

/-- Definitional expansion of `hurstTransform`. -/
theorem hurstTransform_def :
    hurstTransform = fun x : ℝ ↦ 1 + Real.logb 2 (Real.sin (Real.pi * (1 - x) / 2)) :=
  rfl

/-- Pointwise evaluation formula for `hurstTransform`. -/
@[grind =]
theorem hurstTransform_apply (x : ℝ) :
    hurstTransform x = 1 + Real.logb 2 (Real.sin (Real.pi * (1 - x) / 2)) :=
  rfl

/-- At `x = 0`, `hurstTransform 0 = 1`. -/
@[simp, grind =]
theorem hurstTransform_zero : hurstTransform 0 = 1 := by
  rw [hurstTransform_apply, sub_zero, mul_one, Real.sin_pi_div_two, Real.logb_one, add_zero]

/-- At `x = 2⁻¹` (the standard Brownian change probability), `hurstTransform 2⁻¹ = 2⁻¹`. -/
@[simp, grind =]
theorem hurstTransform_half : hurstTransform 2⁻¹ = 2⁻¹ := by
  rw [hurstTransform_apply, show Real.pi * (1 - (2 : ℝ)⁻¹) / 2 = Real.pi / 4 by ring,
    Real.sin_pi_div_four, Real.logb_div (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero,
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos two_pos,
    Real.logb_self_eq_one one_lt_two]
  ring

/-- At `x = 2 / 3`, `hurstTransform (2 / 3) = 0`. -/
@[simp, grind =]
theorem hurstTransform_two_thirds : hurstTransform (2 / 3) = 0 := by
  rw [hurstTransform_apply, show Real.pi * (1 - 2 / 3) / 2 = Real.pi / 6 by ring,
    Real.sin_pi_div_six, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  ring

/-- `hurstTransform` is strictly decreasing on `[0, 1)`. -/
theorem strictAntiOn_hurstTransform_Ico : StrictAntiOn hurstTransform (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [hurstTransform_apply, hurstTransform_apply]
  have hv_pos : 0 < Real.pi * (1 - y) / 2 := by
    have : 0 < 1 - y := sub_pos.mpr hy.2
    positivity
  have hvu : Real.pi * (1 - y) / 2 < Real.pi * (1 - x) / 2 := by
    have : 1 - y < 1 - x := sub_lt_sub_left hxy 1
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this Real.pi_pos) two_pos
  have hu_le : Real.pi * (1 - x) / 2 ≤ Real.pi / 2 := by
    have : 1 - x ≤ 1 := by linarith [hx.1]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le this) zero_le_two
  have hsin_pos : 0 < Real.sin (Real.pi * (1 - y) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hv_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi * (1 - y) / 2) < Real.sin (Real.pi * (1 - x) / 2) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hu_le⟩ hvu
  have hlog_lt := Real.logb_lt_logb one_lt_two hsin_pos hsin_lt
  linarith

/-- `hurstTransform` is strictly decreasing on `(0, 2 / 3)`. -/
theorem strictAntiOn_hurstTransform : StrictAntiOn hurstTransform (Set.Ioo 0 (2 / 3)) :=
  strictAntiOn_hurstTransform_Ico.mono fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩

/-- `hurstTransform` is continuous on `[0, 1)`. -/
theorem continuousOn_hurstTransform : ContinuousOn hurstTransform (Set.Ico 0 1) := by
  rw [hurstTransform_def]
  have hsin : ContinuousOn (fun x : ℝ ↦ Real.sin (Real.pi * (1 - x) / 2)) (Set.Ico 0 1) :=
    (Continuous.continuousOn (by fun_prop))
  refine continuousOn_const.add (hsin.logb fun x hx ↦ ?_)
  have hpos : 0 < Real.pi * (1 - x) / 2 := by
    have : 0 < 1 - x := sub_pos.mpr hx.2
    positivity
  have hle : Real.pi * (1 - x) / 2 < Real.pi := by
    have : 1 - x ≤ 1 := by linarith [hx.1]
    have : Real.pi * (1 - x) / 2 ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le this) zero_le_two
    linarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hle).ne'

/-- `hurstTransform` maps `(0, 2 / 3)` bijectively onto `(0, 1)`. -/
theorem image_hurstTransform_Ioo : hurstTransform '' Set.Ioo 0 (2 / 3) = Set.Ioo 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
    have hx' : x ∈ Set.Ico 0 1 := ⟨hx.1.le, by linarith [hx.2]⟩
    have h23 : (2 / 3 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨?_, ?_⟩
    · rw [← hurstTransform_two_thirds]
      exact strictAntiOn_hurstTransform_Ico hx' h23 hx.2
    · rw [← hurstTransform_zero]
      exact strictAntiOn_hurstTransform_Ico h0 hx' hx.1
  · have hcont : ContinuousOn hurstTransform (Set.Icc 0 (2 / 3)) :=
      continuousOn_hurstTransform.mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hivt := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 2 / 3) (by norm_num) hcont
    simpa only [hurstTransform_two_thirds, hurstTransform_zero] using hivt

/-- On `[0, 1]`, `hurstTransform x ≤ 1`. -/
theorem hurstTransform_le_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) : hurstTransform x ≤ 1 := by
  rw [hurstTransform_apply]
  have hang0 : 0 ≤ Real.pi * (1 - x) / 2 := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  have hang_pi : Real.pi * (1 - x) / 2 ≤ Real.pi := by
    have : 1 - x ≤ 1 := by linarith [hx.1]
    have : Real.pi * (1 - x) / 2 ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le this) zero_le_two
    linarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (1 - x) / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hang0, hang_pi⟩
  have hlog : Real.logb 2 (Real.sin (Real.pi * (1 - x) / 2)) ≤ 0 :=
    (Real.logb_nonpos_iff' one_lt_two hsin_nonneg).mpr (Real.sin_le_one _)
  linarith

/-- Explicit derivative of `hurstTransform` on `(0, 1)`. -/
theorem hasDerivAt_hurstTransform {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt hurstTransform
      (-Real.pi * Real.cos (Real.pi * (1 - x) / 2) /
        (2 * Real.log 2 * Real.sin (Real.pi * (1 - x) / 2))) x := by
  have hang_pos : 0 < Real.pi * (1 - x) / 2 := by
    have : 0 < 1 - x := sub_pos.mpr hx.2
    positivity
  have hang_lt : Real.pi * (1 - x) / 2 < Real.pi := by
    have : 1 - x < 1 := by linarith [hx.1]
    have : Real.pi * (1 - x) / 2 < Real.pi / 2 :=
      div_lt_div_of_pos_right (mul_lt_of_lt_one_right Real.pi_pos this) two_pos
    linarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi * (1 - x) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt).ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * (1 - y) / 2) (-Real.pi / 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    refine ((h1.const_mul Real.pi).div_const 2).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * (1 - y) / 2))
      (Real.cos (Real.pi * (1 - x) / 2) * (-Real.pi / 2)) x :=
    hlin.sin
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.logb 2 (Real.sin (Real.pi * (1 - y) / 2)))
      ((Real.cos (Real.pi * (1 - x) / 2) * (-Real.pi / 2)) /
        Real.sin (Real.pi * (1 - x) / 2) / Real.log 2) x := by
    have h := (hsin.log hsin_ne).div_const (Real.log 2)
    simpa only [Real.log_div_log] using h
  refine (hlog.const_add 1).congr_deriv ?_
  ring

end HurstTransform

section HurstDelay

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **Hurst exponent of delay `τ`** of a real-valued stochastic process `X : ℝ≥0 → Ω → ℝ` under
`P`, defined by `H(τ) = hurstTransform (changeProb X P τ)`. -/
noncomputable def hurstDelay (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℝ :=
  hurstTransform (changeProb X P τ)

/-- Definitional expansion of `hurstDelay`. -/
theorem hurstDelay_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    hurstDelay X P = fun τ ↦ hurstTransform (changeProb X P τ) :=
  rfl

/-- Pointwise evaluation formula for `hurstDelay`. -/
@[grind =]
theorem hurstDelay_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    hurstDelay X P τ = hurstTransform (changeProb X P τ) :=
  rfl

/-- At delay `τ = 0`, `hurstDelay X P 0 = 1`. -/
@[simp, grind =]
theorem hurstDelay_zero (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    hurstDelay X P 0 = 1 := by
  rw [hurstDelay_apply, changeProb_zero, hurstTransform_zero]

/-- Invariance of `hurstDelay` under composition with any strictly increasing function `φ`. -/
@[simp]
theorem hurstDelay_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    hurstDelay (fun t ω ↦ φ (X t ω)) P τ = hurstDelay X P τ := by
  simp only [hurstDelay_apply, changeProb_comp_strictMono hφ]

/-- Invariance of `hurstDelay` under composition with a strictly decreasing function `φ` when
`P {ω | X 0 ω = X τ ω} = 0` and `P {ω | X τ ω = X (2 * τ) ω} = 0`. -/
theorem hurstDelay_comp_strictAnti {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {τ : ℝ≥0}
    (h0 : P {ω | X 0 ω = X τ ω} = 0)
    (h1 : P {ω | X τ ω = X (2 * τ) ω} = 0) :
    hurstDelay (fun t ω ↦ φ (X t ω)) P τ = hurstDelay X P τ := by
  rw [hurstDelay_apply, hurstDelay_apply, changeProb_comp_strictAnti hφ X P h0 h1]

/-- Modification congruence for `hurstDelay`: processes that agree `P`-almost surely at `0`, `τ`,
and `2 * τ` have equal delay-dependent Hurst exponents at delay `τ`. -/
theorem hurstDelay_congr {X Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {τ : ℝ≥0}
    (h0 : X 0 =ᵐ[P] Y 0) (h1 : X τ =ᵐ[P] Y τ) (h2 : X (2 * τ) =ᵐ[P] Y (2 * τ)) :
    hurstDelay X P τ = hurstDelay Y P τ := by
  rw [hurstDelay_apply, hurstDelay_apply, changeProb_congr h0 h1 h2]

/-- Under a probability measure `P` and `P`-a.e. measurable coordinates at `0`, `τ`, and `2 * τ`,
`hurstDelay X P τ ≤ 1`. -/
theorem hurstDelay_le_one (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {τ : ℝ≥0} (h0 : AEMeasurable (X 0) P) (h1 : AEMeasurable (X τ) P)
    (h2 : AEMeasurable (X (2 * τ)) P) :
    hurstDelay X P τ ≤ 1 :=
  hurstTransform_le_one ⟨changeProb_nonneg X P τ, changeProb_le_one X P h0 h1 h2⟩

end HurstDelay

/-! ### Variance-ratio characterization, counterexample, and increment autocorrelation -/

section VarianceScalingAndAutocorr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If `X τ` and `X (2 * τ)` lie in `L²(P)` under a finite measure `P` and
`Var[X τ; P] = Var[X (2 * τ) - X τ; P]`, then
`cov[X τ, X (2 * τ); P] = (1 / 2) * Var[X (2 * τ); P]`. -/
theorem covariance_self_two_mul_eq_half_variance
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {τ : ℝ≥0}
    (h1 : MemLp (X τ) 2 P) (h2 : MemLp (X (2 * τ)) 2 P)
    (heq : Var[X τ; P] = Var[X (2 * τ) - X τ; P]) :
    cov[X τ, X (2 * τ); P] = (1 / 2) * Var[X (2 * τ); P] := by
  have hsub := variance_sub h2 h1
  rw [← heq, covariance_comm] at hsub
  linarith

/-- **Variance-ratio characterization of `hurstDelay`**: for a zero-mean Gaussian process `X` with
`X 0 =ᵐ[P] 0`, `0 < Var[X τ; P]`, `Var[X τ; P] = Var[X (2 * τ) - X τ; P]`, and
`0 < Var[X (2 * τ); P]`, one has
`hurstDelay X P τ = (1 / 2) * log₂(Var[X (2 * τ); P] / Var[X τ; P])`. -/
theorem hurstDelay_eq_half_logb_variance_ratio
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    {τ : ℝ≥0}
    (hvar1 : 0 < Var[X τ; P])
    (heq : Var[X τ; P] = Var[X (2 * τ) - X τ; P])
    (hvar2 : 0 < Var[X (2 * τ); P]) :
    hurstDelay X P τ = (1 / 2) * Real.logb 2 (Var[X (2 * τ); P] / Var[X τ; P]) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmem_τ : MemLp (X τ) 2 P := (hgp.hasGaussianLaw_eval τ).memLp_two
  have hmem_2τ : MemLp (X (2 * τ)) 2 P := (hgp.hasGaussianLaw_eval (2 * τ)).memLp_two
  have hsub_ae : X τ - X 0 =ᵐ[P] X τ := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have hvar1' : 0 < Var[X τ - X 0; P] := by rwa [variance_congr hsub_ae]
  have hvar2' : 0 < Var[X (2 * τ) - X τ; P] := heq ▸ hvar1
  have hcp := changeProb_eq_arcsin_of_isGaussianProcess hgp hmean hvar1' hvar2'
  have hcov_ae : cov[X τ - X 0, X (2 * τ) - X τ; P] = cov[X τ, X (2 * τ) - X τ; P] :=
    TauCeti.covariance_congr_ae hsub_ae EventuallyEq.rfl
  have hcov_half := covariance_self_two_mul_eq_half_variance hmem_τ hmem_2τ heq
  have hcov_incr : cov[X τ, X (2 * τ) - X τ; P] =
      (1 / 2) * Var[X (2 * τ); P] - Var[X τ; P] := by
    rw [covariance_sub_right hmem_τ hmem_2τ hmem_τ, hcov_half, covariance_self hmem_τ.aemeasurable]
  have hdenom : √(Var[X τ - X 0; P] * Var[X (2 * τ) - X τ; P]) = Var[X τ; P] := by
    rw [variance_congr hsub_ae, ← heq, ← sq, Real.sqrt_sq hvar1.le]
  set q := Var[X (2 * τ); P] / (4 * Var[X τ; P])
  have hq_eq :
      cov[X τ - X 0, X (2 * τ) - X τ; P] /
          (2 * √(Var[X τ - X 0; P] * Var[X (2 * τ) - X τ; P])) + 1 / 2 = q := by
    rw [hcov_ae, hcov_incr, hdenom]
    dsimp [q]
    field_simp [hvar1.ne']
    ring
  have hq_pos : 0 < q := div_pos hvar2 (by positivity)
  have hq_le_one : q ≤ 1 := by
    have hcs := sq_covariance_le_variance_mul hmem_τ (hmem_2τ.sub hmem_τ)
    rw [← heq, ← sq, hcov_incr] at hcs
    have hupper := (abs_le_of_sq_le_sq' hcs hvar1.le).2
    dsimp [q]
    rw [div_le_one (by positivity)]
    linarith
  have hsqrt_le : √q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq_le_one
  have hsqrt_ge : -1 ≤ √q := by linarith [Real.sqrt_nonneg q]
  rw [hurstDelay_apply, hcp, hq_eq, hurstTransform_apply,
    show Real.pi * (1 - (1 - 2 / Real.pi * Real.arcsin √q)) / 2 = Real.arcsin √q by
      field_simp [Real.pi_ne_zero]; ring,
    Real.sin_arcsin hsqrt_ge hsqrt_le,
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hq_pos]
  have hq_split : q = (Var[X (2 * τ); P] / Var[X τ; P]) / 4 := by
    dsimp [q]
    ring
  have hlog4 : Real.logb 2 4 = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hq_split, Real.logb_div (div_pos hvar2 hvar1).ne' (by norm_num), hlog4]
  ring

/-- Corollary of `hurstDelay_eq_half_logb_variance_ratio` under standing variance positivity
`∀ t > 0, 0 < Var[X t; P]`. -/
theorem hurstDelay_eq_half_logb_variance_ratio_of_pos_variance
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {τ : ℝ≥0} (hτ : 0 < τ)
    (heq : Var[X τ; P] = Var[X (2 * τ) - X τ; P]) :
    hurstDelay X P τ = (1 / 2) * Real.logb 2 (Var[X (2 * τ); P] / Var[X τ; P]) :=
  hurstDelay_eq_half_logb_variance_ratio hgp hX0 hmean (hvar τ hτ) heq
    (hvar (2 * τ) (mul_pos two_pos hτ))

/-- **Counterexample when `Var[X (2 * τ); P] = 0` is not excluded**: for every delay `τ > 0`, on
`(ℝ, gaussianReal 0 1)` the centered Gaussian process
`X t ω = sin(π t / (2 τ)) * ω` satisfies `X 0 =ᵐ[P] 0`, `E[X t] = 0` for all `t`,
`Var[X τ; P] = Var[X (2 * τ) - X τ; P] = 1`, and `Var[X (2 * τ); P] = 0`, while
`changeProb X P τ = 1 ∉ (0, 1)` and
`hurstDelay X P τ ≠ (1 / 2) * log₂(Var[X (2 * τ); P] / Var[X τ; P])`. -/
theorem exists_gaussianProcess_propchar_counterexample {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ (P : Measure ℝ) (X : ℝ≥0 → ℝ → ℝ),
      IsGaussianProcess X P ∧
      X 0 =ᵐ[P] 0 ∧
      (∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0) ∧
      Var[X τ; P] = 1 ∧
      Var[X (2 * τ) - X τ; P] = 1 ∧
      Var[X (2 * τ); P] = 0 ∧
      changeProb X P τ = 1 ∧
      changeProb X P τ ∉ Set.Ioo 0 1 ∧
      hurstDelay X P τ ≠ (1 / 2) * Real.logb 2 (Var[X (2 * τ); P] / Var[X τ; P]) := by
  let P : Measure ℝ := gaussianReal 0 1
  let a : ℝ≥0 → ℝ := fun t ↦ Real.sin (Real.pi * (t : ℝ) / (2 * (τ : ℝ)))
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ a t * ω
  have hτ_coe : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have ha0 : a 0 = 0 := by simp [a]
  have haτ : a τ = 1 := by
    dsimp [a]
    rw [show Real.pi * (τ : ℝ) / (2 * (τ : ℝ)) = Real.pi / 2 by field_simp [hτ_coe.ne'],
      Real.sin_pi_div_two]
  have ha2τ : a (2 * τ) = 0 := by
    dsimp [a]
    rw [show Real.pi * (2 * (τ : ℝ)) / (2 * (τ : ℝ)) = Real.pi by field_simp [hτ_coe.ne'],
      Real.sin_pi]
  have hX0_eq : X 0 = 0 := by ext ω; simp [X, ha0]
  have hXτ_eq : X τ = id := by ext ω; simp [X, haτ]
  have hX2τ_eq : X (2 * τ) = 0 := by ext ω; simp [X, ha2τ]
  have hgp : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (a i)
    have hid : HasGaussianLaw (id : ℝ → ℝ) P := IsGaussian.hasGaussianLaw_id
    refine (hid.map_fun L).congr (.of_forall fun ω ↦ ?_)
    ext i
    simp [L, X, mul_comm]
  have hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0 := fun t ↦ by
    dsimp [X, P]
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hvar1 : Var[X τ; P] = 1 := by
    rw [hXτ_eq]
    simp [P, variance_id_gaussianReal]
  have hvar2 : Var[X (2 * τ); P] = 0 := by
    rw [hX2τ_eq, variance_zero]
  have hvar_sub : Var[X (2 * τ) - X τ; P] = 1 := by
    rw [hX2τ_eq, hXτ_eq, zero_sub, variance_neg]
    simp [P, variance_id_gaussianReal]
  have hcp : changeProb X P τ = 1 := by
    rw [changeProb_apply]
    have hE1 : {ω : ℝ | X 0 ω < X τ ω ∧ X (2 * τ) ω ≤ X τ ω} = Set.Ioi (0 : ℝ) := by
      ext ω
      simp only [X, ha0, haτ, ha2τ, zero_mul, one_mul, Set.mem_ofPred, Set.mem_Ioi]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
    have hE2 : {ω : ℝ | X τ ω ≤ X 0 ω ∧ X τ ω < X (2 * τ) ω} = Set.Iio (0 : ℝ) := by
      ext ω
      simp only [X, ha0, haτ, ha2τ, zero_mul, one_mul, Set.mem_ofPred, Set.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
    rw [hE1, hE2, ← measureReal_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ lt_asymm h1 h2)
      measurableSet_Iio (measure_ne_top P _) (measure_ne_top P _)]
    have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext ω
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hns : NullSingletonClass P := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hz0 : P ({0} : Set ℝ) = 0 := @measure_singleton _ _ _ hns 0
    rw [hunion, measureReal_compl (measurableSet_singleton 0), probReal_univ,
      measureReal_def, hz0, ENNReal.toReal_zero, sub_zero]
  have hnot_mem : changeProb X P τ ∉ Set.Ioo 0 1 := by
    rw [hcp]
    intro hmem
    exact lt_irrefl (1 : ℝ) hmem.2
  have hhd_ne : hurstDelay X P τ ≠ (1 / 2) * Real.logb 2 (Var[X (2 * τ); P] / Var[X τ; P]) := by
    rw [hurstDelay_apply, hcp, hurstTransform_apply, sub_self, mul_zero, zero_div,
      Real.sin_zero, Real.logb_zero, add_zero, hvar2, hvar1, zero_div, Real.logb_zero, mul_zero]
    exact one_ne_zero
  exact ⟨P, X, hgp, hX0_eq ▸ EventuallyEq.rfl, hmean, hvar1, hvar_sub, hvar2, hcp, hnot_mem, hhd_ne⟩

/-- For a Gaussian process with `X 0 =ᵐ[P] 0` whose unit increments `(X (t + 1) - X t)_{t ≥ 0}` have
shift-invariant covariances, `Var[X n; P] = Var[X (2 * n) - X n; P]` holds at every integer delay
`n : ℕ`. -/
theorem variance_natCast_eq_variance_two_mul_sub
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (n : ℕ) :
    Var[X (n : ℝ≥0); P] = Var[X (2 * (n : ℝ≥0)) - X (n : ℝ≥0); P] := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsub0 : X (n : ℝ≥0) =ᵐ[P] X (n : ℝ≥0) - X 0 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have h2n : (2 : ℝ≥0) * (n : ℝ≥0) = (n : ℝ≥0) + (n : ℝ≥0) := two_mul _
  rw [variance_congr hsub0, h2n,
    ← covariance_self hgp.hasGaussianLaw_sub.aemeasurable,
    ← covariance_self hgp.hasGaussianLaw_sub.aemeasurable]
  have hshift := cov_natCast_increments_shift hgp hstat (n : ℝ≥0) 0 0 n n
  simpa only [add_zero, zero_add] using hshift.symm

/-- The **unit-increment autocorrelation function** `c(τ) = Cov(X(τ + 1) - X(τ), X(1)) / Var(X(1))`
of a real-valued stochastic process `X : ℝ≥0 → Ω → ℝ` under `P`. -/
noncomputable def incrAutocorr (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℝ :=
  cov[X (τ + 1) - X τ, X 1; P] / Var[X 1; P]

/-- Definitional expansion of `incrAutocorr`. -/
theorem incrAutocorr_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    incrAutocorr X P = fun τ ↦ cov[X (τ + 1) - X τ, X 1; P] / Var[X 1; P] :=
  rfl

/-- Pointwise evaluation formula for `incrAutocorr`. -/
@[grind =]
theorem incrAutocorr_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    incrAutocorr X P τ = cov[X (τ + 1) - X τ, X 1; P] / Var[X 1; P] :=
  rfl

/-- At lag `τ = 0`, if `X 1` is `P`-a.e. measurable, `X 0 =ᵐ[P] 0`, and `0 < Var[X 1; P]`, then
`incrAutocorr X P 0 = 1`. -/
theorem incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX1 : AEMeasurable (X 1) P) (hX0 : X 0 =ᵐ[P] 0) (hvar : 0 < Var[X 1; P]) :
    incrAutocorr X P 0 = 1 := by
  rw [incrAutocorr_apply, zero_add]
  have hsub : X 1 - X 0 =ᵐ[P] X 1 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  rw [TauCeti.covariance_congr_ae hsub EventuallyEq.rfl, covariance_self hX1, div_self hvar.ne']

/-- At lag `τ = 0`, for a Gaussian process `X` with `X 0 =ᵐ[P] 0` and `0 < Var[X 1; P]`,
`incrAutocorr X P 0 = 1`. -/
theorem incrAutocorr_zero_of_isGaussianProcess
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P) (hX0 : X 0 =ᵐ[P] 0) (hvar : 0 < Var[X 1; P]) :
    incrAutocorr X P 0 = 1 :=
  incrAutocorr_zero (hgp.aemeasurable 1) hX0 hvar

/-- For a Gaussian process with `X 0 =ᵐ[P] 0` and covariance-stationary unit increments,
`|incrAutocorr X P τ| ≤ 1` for every lag `τ : ℝ≥0`. -/
theorem abs_incrAutocorr_le_one
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (τ : ℝ≥0) :
    |incrAutocorr X P τ| ≤ 1 := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  rw [incrAutocorr_apply]
  rcases (variance_nonneg (X 1) P).eq_or_lt with hv0 | hv_pos
  · simp [← hv0]
  · have hsub1 : X 1 - X 0 =ᵐ[P] X 1 := by
      filter_upwards [hX0] with ω hω
      simp [hω]
    have hvar_incr : Var[X (τ + 1) - X τ; P] = Var[X 1; P] := by
      rw [← covariance_self hgp.hasGaussianLaw_sub.aemeasurable,
        ← variance_congr hsub1,
        ← covariance_self hgp.hasGaussianLaw_sub.aemeasurable]
      simpa only [add_zero, zero_add] using unit_increment_cov_shift hstat τ 0 0
    have hcs := sq_covariance_le_variance_mul
      (hgp.hasGaussianLaw_sub (s := τ + 1) (t := τ)).memLp_two
      (hgp.hasGaussianLaw_eval 1).memLp_two
    rw [hvar_incr, ← sq] at hcs
    have habs : |cov[X (τ + 1) - X τ, X 1; P]| ≤ Var[X 1; P] := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hv_pos.le]
      exact Real.sqrt_le_sqrt hcs
    rw [abs_div, abs_of_pos hv_pos]
    exact (div_le_one hv_pos).mpr habs

private lemma sum_range_toeplitz (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g (if j ≤ i then i - j else j - i)) =
      (n : ℝ) * g 0 + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      rw [Finset.sum_range_succ]
      have hsplit :
          (∑ x ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
              g (if j ≤ x then x - j else j - x)) =
            (∑ x ∈ Finset.range n, ∑ j ∈ Finset.range n,
                g (if j ≤ x then x - j else j - x)) +
              ∑ x ∈ Finset.range n, g (n - x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.sum_range_succ]
        have hlt : x < n := Finset.mem_range.mp hx
        rw [ite_eq_right (not_le_of_gt hlt)]
      have hlast :
          (∑ j ∈ Finset.range (n + 1), g (if j ≤ n then n - j else j - n)) =
            (∑ j ∈ Finset.range n, g (n - j)) + g 0 := by
        rw [Finset.sum_range_succ, ite_eq_left le_rfl, Nat.sub_self]
        refine congrArg (· + g 0) (Finset.sum_congr rfl fun j hj ↦ ?_)
        rw [ite_eq_left (Finset.mem_range.mp hj).le]
      have hrefl : (∑ x ∈ Finset.range n, g (n - x)) = ∑ k ∈ Finset.Ico 1 (n + 1), g k := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hlt : x < n := Finset.mem_range.mp hx
        exact congrArg g (by omega)
      have hIco_ext :
          (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * g k) =
            ∑ k ∈ Finset.Ico 1 (n + 1), ((n : ℝ) - k) * g k := by
        rw [Finset.sum_Ico_succ_top hn1]
        simp
      rw [hsplit, hlast, ih, hrefl, hIco_ext]
      have hcomb :
          (∑ k ∈ Finset.Ico 1 (n + 1), ((n : ℝ) - k) * g k) +
              ∑ k ∈ Finset.Ico 1 (n + 1), g k =
            ∑ k ∈ Finset.Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - k) * g k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      push_cast at hcomb ⊢
      linarith

/-- **Discrete variance-autocorrelation identity**: for a Gaussian process `X` with `X 0 =ᵐ[P] 0`
and covariance-stationary unit increments, at every integer delay `n : ℕ` one has
`Var[X n; P] = Var[X 1; P] * (n + 2 * ∑ k ∈ Ico 1 n, (n - k) * incrAutocorr X P k)`. -/
theorem variance_natCast_eq_mul_sum_incrAutocorr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (n : ℕ) :
    Var[X (n : ℝ≥0); P] =
      Var[X 1; P] *
        ((n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0)) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsub0 : X (n : ℝ≥0) =ᵐ[P] X (0 + (n : ℝ≥0)) - X 0 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  have hsub1 : X 1 - X 0 =ᵐ[P] X 1 := by
    filter_upwards [hX0] with ω hω
    simp [hω]
  let g : ℕ → ℝ := fun k ↦ cov[X ((k : ℝ≥0) + 1) - X (k : ℝ≥0), X 1; P]
  have hg0 : g 0 = Var[X 1; P] := by
    dsimp [g]
    rw [Nat.cast_zero, zero_add, TauCeti.covariance_congr_ae hsub1 EventuallyEq.rfl,
      covariance_self (hgp.aemeasurable 1)]
  have hmem : ∀ u : ℝ≥0, MemLp (X (u + 1) - X u) 2 P :=
    fun u ↦ hgp.hasGaussianLaw_sub.memLp_two
  rw [variance_congr hsub0,
    ← covariance_self hgp.hasGaussianLaw_sub.aemeasurable,
    natCast_increment_eq_sum_unit X 0 n,
    covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _)]
  have hentry : ∀ i j : ℕ,
      cov[X (0 + (i : ℝ≥0) + 1) - X (0 + (i : ℝ≥0)),
          X (0 + (j : ℝ≥0) + 1) - X (0 + (j : ℝ≥0)); P] =
        g (if j ≤ i then i - j else j - i) := fun i j ↦ by
    simp only [zero_add]
    by_cases hji : j ≤ i
    · rw [ite_eq_left hji]
      have hi : (j : ℝ≥0) + ((i - j : ℕ) : ℝ≥0) = (i : ℝ≥0) := by
        exact_mod_cast Nat.add_sub_of_le hji
      have hsh := unit_increment_cov_shift hstat (j : ℝ≥0) ((i - j : ℕ) : ℝ≥0) 0
      rw [hi, add_zero, zero_add] at hsh
      rw [hsh]
      exact TauCeti.covariance_congr_ae EventuallyEq.rfl hsub1
    · rw [ite_eq_right hji, covariance_comm]
      have hij : i ≤ j := le_of_not_ge hji
      have hj : (i : ℝ≥0) + ((j - i : ℕ) : ℝ≥0) = (j : ℝ≥0) := by
        exact_mod_cast Nat.add_sub_of_le hij
      have hsh := unit_increment_cov_shift hstat (i : ℝ≥0) ((j - i : ℕ) : ℝ≥0) 0
      rw [hj, add_zero, zero_add] at hsh
      rw [hsh]
      exact TauCeti.covariance_congr_ae EventuallyEq.rfl hsub1
  simp_rw [hentry]
  rw [sum_range_toeplitz g n, hg0]
  rcases (variance_nonneg (X 1) P).eq_or_lt with hv0 | hv_pos
  · have hgk0 : ∀ k : ℕ, g k = 0 := fun k ↦ by
      have hcs := sq_covariance_le_variance_mul
        (hgp.hasGaussianLaw_sub (s := (k : ℝ≥0) + 1) (t := (k : ℝ≥0))).memLp_two
        (hgp.hasGaussianLaw_eval 1).memLp_two
      rw [← hv0, mul_zero] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    simp [← hv0, hgk0]
  · have hg_ac : ∀ k : ℕ, g k = Var[X 1; P] * incrAutocorr X P (k : ℝ≥0) := fun k ↦ by
      rw [incrAutocorr_apply]
      dsimp [g]
      field_simp [hv_pos.ne']
    simp_rw [hg_ac]
    have hsum_factor :
        (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * (Var[X 1; P] * incrAutocorr X P (k : ℝ≥0))) =
          Var[X 1; P] * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_factor]
    ring

end VarianceScalingAndAutocorr

end Papers.arxiv_2111_08661
