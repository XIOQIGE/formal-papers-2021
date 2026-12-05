module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2106_07706.UncertainSpectralMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Separable Spatial Correlation and Uncertain Spectrum Example

This module formalizes all six parts `(i)`–`(vi)` of Example 1 from
Subsection 3.3 of Christian Soize, *Stochastic elliptic operators defined by non-gaussian random
fields with uncertain spectrum* (`arXiv:2106.07706v1`), illustrating a concrete separable
triangular spectral density, its `sinc²` correlation function and exact spatial correlation
lengths `L_{cj} = π / K_j`, its dimensionless rescaling, its separable random amplitude
modulation, its exact moments and dispersion hyperparameter `δ_s² = ∏_{j=1}³ (1 + δ_j²) - 1`, and
its separable normalized spectral weights, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.separableTriangularFactor`,
  `Papers.arxiv_2106_07706.separableTriangularDensity`,
  `Papers.arxiv_2106_07706.tsupport_separableTriangularFactor`,
  `Papers.arxiv_2106_07706.integral_separableTriangularFactor`,
  `Papers.arxiv_2106_07706.isAdmissibleSpectralDensity_separableTriangular`: Example 1(i) 1D and
  3D triangular spectral densities, compact support `[-K_j, K_j]`, symmetry, unit mass, and full
  admissibility under Hypothesis 2.
* `Papers.arxiv_2106_07706.separableTriangularCorr1D`,
  `Papers.arxiv_2106_07706.separableTriangularCorr1D_eq_sinc_sq`,
  `Papers.arxiv_2106_07706.separableTriangularCorr1D_of_ne_zero`,
  `Papers.arxiv_2106_07706.spectralCorrelation_separableTriangular`,
  `Papers.arxiv_2106_07706.spatialCorrelationLength_separableTriangular_eq_pi_mul_zero`,
  `Papers.arxiv_2106_07706.spatialCorrelationLength_separableTriangular`: Example 1(ii) 1D
  directional correlation closed form, 3D factorization `ρ_G(ζ) = ∏_j ρ_j(ζ_j)`, and exact
  correlation length `L_{cj} = π s_j(0) = π / K_j`.
* `Papers.arxiv_2106_07706.unitTriangularFactor`,
  `Papers.arxiv_2106_07706.dimensionlessDensity_separableTriangular`,
  `Papers.arxiv_2106_07706.tsupport_unitTriangularFactor`,
  `Papers.arxiv_2106_07706.integral_unitTriangularFactor`,
  `Papers.arxiv_2106_07706.unitSampleWeight_unitTriangular`: Example 1(iii) dimensionless
  triangular factor, rescaling identity, and 1D midpoint weight factorization.
* `Papers.arxiv_2106_07706.separableModFactor1D`,
  `Papers.arxiv_2106_07706.separableModFactor`,
  `Papers.arxiv_2106_07706.separableHalfAmplitude1D`,
  `Papers.arxiv_2106_07706.separableFullAmplitude1D`,
  `Papers.arxiv_2106_07706.halfAmplitude_separable`,
  `Papers.arxiv_2106_07706.fullAmplitude_separable`,
  `Papers.arxiv_2106_07706.sum_fullAmplitude_separable_sq_pos`: Example 1(iv) separable
  modulation factors, quadrant-reflected amplitudes, and uniform denominator positivity on `𝒞_y`
  for `|δ_j| < 1 / √3`.
* `Papers.arxiv_2106_07706.integral_separableHalfAmplitude1D`,
  `Papers.arxiv_2106_07706.integral_separableHalfAmplitude1D_sq`,
  `Papers.arxiv_2106_07706.iIndepFun_separableHalfAmplitude1D`,
  `Papers.arxiv_2106_07706.integral_halfAmplitude_separable`,
  `Papers.arxiv_2106_07706.integral_halfAmplitude_separable_sq`,
  `Papers.arxiv_2106_07706.integral_sub_sqrt_halfAmplitude_separable_sq_div`,
  `Papers.arxiv_2106_07706.prod_one_add_sq_sub_one_pos`: Example 1(v) first and second moments
  of `A_{j, β̂_j}` and `A_{β̂}`, and exact dispersion identity `δ_s² = (∏_j (1 + δ_j²)) - 1 > 0`.
* `Papers.arxiv_2106_07706.separablePerturbedWeight1D`,
  `Papers.arxiv_2106_07706.perturbedSampleWeight_separable`: Example 1(vi) separable
  factorization `χ̃_β^Δ([y]) = ∏_{j=1}³ a_{j, β_j}([y])² (∑_{β'} a_{β'}([y])²)^{-1/3}`.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`):
  `\label{example:1}` parts `(i)`–`(vi)` (lines 682–707).

## Formalization Notes

* In `\label{example:1}`-(iv),(vi) (`arXiv:2106.07706v1`), strict positivity of the normalization
  denominator `∑_{β' ∈ ℬ} a_{β'}([y])²` across all `[y] ∈ 𝒞_y` holds whenever `|δ_j| < 1 / √3`
  (`sum_fullAmplitude_separable_sq_pos`), covering all numerical regimes `δ_unc ∈ {0.2, 0.3, 0.4}`
  in Section 6, whereas `δ_j ≥ 1 / √3` admits interior zeros in `𝒞_y`
  (`sum_fullAmplitude_sq_singularParamY` in `UncertainSpectralMeasure.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Separable Triangular Spectral Density (Example 1(i)) -/

/-- One-dimensional triangular spectral density factor
`s_j(k_j) = K_j⁻¹ max(1 - |k_j| / K_j, 0) = K_j⁻¹ (1 - |k_j| / K_j) 𝟏_{[-K_j, K_j]}(k_j)`. -/
def separableTriangularFactor (Kj k : ℝ) : ℝ :=
  Kj⁻¹ * max (1 - |k| / Kj) 0

theorem separableTriangularFactor_def (Kj k : ℝ) :
    separableTriangularFactor Kj k = Kj⁻¹ * max (1 - |k| / Kj) 0 := by
  unfold separableTriangularFactor; rfl

/-- Three-dimensional separable triangular spectral density `s(k) = ∏_{j=1}³ s_j(k_j)`. -/
def separableTriangularDensity (K : Fin 3 → ℝ) (k : Space3) : ℝ :=
  ∏ j : Fin 3, separableTriangularFactor (K j) (k j)

theorem separableTriangularDensity_def (K : Fin 3 → ℝ) (k : Space3) :
    separableTriangularDensity K k = ∏ j : Fin 3, separableTriangularFactor (K j) (k j) := by
  unfold separableTriangularDensity; rfl

/-- Indicator representation `s_j(k) = K_j⁻¹ (1 - |k| / K_j) 𝟏_{[-K_j, K_j]}(k)` for `0 < K_j`. -/
theorem separableTriangularFactor_eq_indicator {Kj : ℝ} (hKj : 0 < Kj) (k : ℝ) :
    separableTriangularFactor Kj k =
      (Icc (-Kj) Kj).indicator (fun x ↦ Kj⁻¹ * (1 - |x| / Kj)) k := by
  rw [separableTriangularFactor_def]
  by_cases hk : k ∈ Icc (-Kj) Kj
  · have habs : |k| / Kj ≤ 1 := (div_le_one hKj).mpr (abs_le.mpr hk)
    rw [indicator_of_mem hk, max_eq_left (by linarith)]
  · have habs : 1 < |k| / Kj :=
      (one_lt_div hKj).mpr (not_le.mp fun hle ↦ hk (abs_le.mp hle))
    rw [indicator_of_notMem hk, max_eq_right (by linarith), mul_zero]

/-- Even symmetry `s_j(-k) = s_j(k)` of the 1D triangular spectral factor. -/
@[simp]
theorem separableTriangularFactor_neg (Kj k : ℝ) :
    separableTriangularFactor Kj (-k) = separableTriangularFactor Kj k := by
  simp [separableTriangularFactor_def]

/-- Peak value `s_j(0) = K_j⁻¹` at the origin. -/
@[simp]
theorem separableTriangularFactor_zero (Kj : ℝ) :
    separableTriangularFactor Kj 0 = Kj⁻¹ := by
  simp [separableTriangularFactor_def]

/-- Nonnegativity `0 ≤ s_j(k)` for `0 ≤ K_j`. -/
theorem separableTriangularFactor_nonneg {Kj : ℝ} (hKj : 0 ≤ Kj) (k : ℝ) :
    0 ≤ separableTriangularFactor Kj k := by
  rw [separableTriangularFactor_def]
  exact mul_nonneg (inv_nonneg.mpr hKj) (le_max_right _ _)

/-- Strict positivity `0 < s_j(k)` on the open interval `(-K_j, K_j)` for `0 < K_j`. -/
theorem separableTriangularFactor_pos_of_abs_lt {Kj k : ℝ} (hKj : 0 < Kj) (hk : |k| < Kj) :
    0 < separableTriangularFactor Kj k := by
  rw [separableTriangularFactor_def]
  have hdiv : |k| / Kj < 1 := (div_lt_one hKj).mpr hk
  exact mul_pos (inv_pos.mpr hKj) (lt_max_of_lt_left (by linarith))

/-- Vanishing `s_j(k) = 0` outside `(-K_j, K_j)` (`Kj ≤ |k|`) for `0 < K_j`. -/
theorem separableTriangularFactor_eq_zero_of_le_abs {Kj k : ℝ} (hKj : 0 < Kj) (hk : Kj ≤ |k|) :
    separableTriangularFactor Kj k = 0 := by
  rw [separableTriangularFactor_def]
  have hdiv : 1 ≤ |k| / Kj := (one_le_div hKj).mpr hk
  rw [max_eq_right (by linarith), mul_zero]

/-- Continuity of `k ↦ separableTriangularFactor Kj k` on `ℝ`. -/
theorem continuous_separableTriangularFactor (Kj : ℝ) :
    Continuous (separableTriangularFactor Kj) := by
  unfold separableTriangularFactor; fun_prop

/-- Topological support `closure (support s_j) = [-K_j, K_j]` for `0 < K_j`. -/
theorem tsupport_separableTriangularFactor {Kj : ℝ} (hKj : 0 < Kj) :
    closure (Function.support (separableTriangularFactor Kj)) = Icc (-Kj) Kj := by
  apply Subset.antisymm
  · refine closure_minimal (fun k hk ↦ ?_) isClosed_Icc
    by_contra hnot
    exact hk (separableTriangularFactor_eq_zero_of_le_abs hKj
      (le_of_lt (not_le.mp fun hle ↦ hnot (abs_le.mp hle))))
  · intro k hk
    let seq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * k
    have htend : Tendsto seq atTop (𝓝 k) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [seq] using h1.mul_const k
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hsp : 0 < 1 - 1 / ((n : ℝ) + 2) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have hsl : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
    have hlt : |seq n| < Kj := by
      dsimp [seq]; rw [abs_mul, abs_of_pos hsp]
      nlinarith [abs_le.mpr hk, abs_nonneg k]
    exact (separableTriangularFactor_pos_of_abs_lt hKj hlt).ne'

/-- Unit total integral `∫_{ℝ} s_j(k_j) dk_j = 1` for `0 < K_j`. -/
theorem integral_separableTriangularFactor {Kj : ℝ} (hKj : 0 < Kj) :
    ∫ k : ℝ, separableTriangularFactor Kj k = 1 := by
  have hvan : ∀ k ∉ Icc (-Kj) Kj, separableTriangularFactor Kj k = 0 := fun k hk ↦
    separableTriangularFactor_eq_zero_of_le_abs hKj
      (le_of_lt (not_le.mp fun hle ↦ hk (abs_le.mp hle)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Kj ≤ Kj),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_separableTriangularFactor Kj).intervalIntegrable (-Kj) 0)
      ((continuous_separableTriangularFactor Kj).intervalIntegrable 0 Kj)]
  have hleft : ∫ k in (-Kj)..0, separableTriangularFactor Kj k = 1 / 2 := by
    have hcongr : ∫ k in (-Kj)..0, separableTriangularFactor Kj k =
        ∫ k in (-Kj)..0, Kj⁻¹ * (1 + k / Kj) := by
      refine intervalIntegral.integral_congr fun k hk ↦ ?_
      rw [uIcc_of_le (by linarith : -Kj ≤ 0)] at hk
      have hdiv : 0 ≤ 1 + k / Kj := by
        have : -1 ≤ k / Kj := (le_div_iff₀ hKj).mpr (by linarith [hk.1])
        linarith
      rw [separableTriangularFactor_def, abs_of_nonpos hk.2, neg_div, sub_neg_eq_add,
        max_eq_left hdiv]
    let FL : ℝ → ℝ := fun k ↦ Kj⁻¹ * (k + k ^ 2 / (2 * Kj))
    have hdL : ∀ k ∈ uIcc (-Kj) 0, HasDerivAt FL (Kj⁻¹ * (1 + k / Kj)) k := fun k _ ↦ by
      refine (((hasDerivAt_id k).fun_add
        (((hasDerivAt_pow 2 k).div_const (2 * Kj)))).const_mul Kj⁻¹).congr_deriv ?_
      have : Kj ≠ 0 := hKj.ne'
      field_simp; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [FL]; have : Kj ≠ 0 := hKj.ne'; field_simp; ring
  have hright : ∫ k in (0 : ℝ)..Kj, separableTriangularFactor Kj k = 1 / 2 := by
    have hcongr : ∫ k in (0 : ℝ)..Kj, separableTriangularFactor Kj k =
        ∫ k in (0 : ℝ)..Kj, Kj⁻¹ * (1 - k / Kj) := by
      refine intervalIntegral.integral_congr fun k hk ↦ ?_
      rw [uIcc_of_le hKj.le] at hk
      have hdiv : 0 ≤ 1 - k / Kj := by
        have : k / Kj ≤ 1 := (div_le_one hKj).mpr hk.2
        linarith
      rw [separableTriangularFactor_def, abs_of_nonneg hk.1, max_eq_left hdiv]
    let FR : ℝ → ℝ := fun k ↦ Kj⁻¹ * (k - k ^ 2 / (2 * Kj))
    have hdR : ∀ k ∈ uIcc 0 Kj, HasDerivAt FR (Kj⁻¹ * (1 - k / Kj)) k := fun k _ ↦ by
      refine (((hasDerivAt_id k).fun_sub
        (((hasDerivAt_pow 2 k).div_const (2 * Kj)))).const_mul Kj⁻¹).congr_deriv ?_
      have : Kj ≠ 0 := hKj.ne'
      field_simp; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [FR]; have : Kj ≠ 0 := hKj.ne'; field_simp; ring
  rw [hleft, hright]; norm_num

/-- Unit integral `∫_{[-K_j, K_j]} s_j(k_j) dk_j = 1` over `[-K_j, K_j]` for `0 < K_j`. -/
theorem integral_Icc_separableTriangularFactor {Kj : ℝ} (hKj : 0 < Kj) :
    ∫ k in Icc (-Kj) Kj, separableTriangularFactor Kj k = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk ↦
    separableTriangularFactor_eq_zero_of_le_abs hKj
      (le_of_lt (not_le.mp fun hle ↦ hk (abs_le.mp hle)))]
  exact integral_separableTriangularFactor hKj

/-- Even symmetry `s(-k) = s(k)` of the 3D separable triangular density. -/
@[simp]
theorem separableTriangularDensity_neg (K : Fin 3 → ℝ) (k : Space3) :
    separableTriangularDensity K (-k) = separableTriangularDensity K k := by
  simp [separableTriangularDensity_def]

/-- Quadrant symmetry `s(k_{{-j}}) = s(k)` of the 3D separable triangular density. -/
@[simp]
theorem separableTriangularDensity_quadrantFlip (K : Fin 3 → ℝ) (j : Fin 3) (k : Space3) :
    separableTriangularDensity K (quadrantFlip j k) = separableTriangularDensity K k := by
  simp only [separableTriangularDensity_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [quadrantFlip_apply_ne hij]

/-! ### 2. Directional Correlation and Spatial Correlation Length (Example 1(ii)) -/

/-- One-dimensional directional correlation function
`ρ_j(ζ_j) = ∫_{ℝ} cos(k_j ζ_j) s_j(k_j) dk_j` (`= ∫_{ℝ} e^{i k_j ζ_j} s_j(k_j) dk_j` by evenness
of `s_j`). -/
def separableTriangularCorr1D (Kj ζ : ℝ) : ℝ :=
  ∫ k : ℝ, Real.cos (k * ζ) * separableTriangularFactor Kj k

theorem separableTriangularCorr1D_def (Kj ζ : ℝ) :
    separableTriangularCorr1D Kj ζ =
      ∫ k : ℝ, Real.cos (k * ζ) * separableTriangularFactor Kj k := by
  unfold separableTriangularCorr1D; rfl

/-- Vanishing of the odd sine Fourier integral `∫_{ℝ} sin(k_j ζ_j) s_j(k_j) dk_j = 0`. -/
theorem integral_sin_mul_separableTriangularFactor (Kj ζ : ℝ) :
    ∫ k : ℝ, Real.sin (k * ζ) * separableTriangularFactor Kj k = 0 := by
  have hneg : ∫ k : ℝ, Real.sin ((-k) * ζ) * separableTriangularFactor Kj (-k) =
      ∫ k : ℝ, Real.sin (k * ζ) * separableTriangularFactor Kj k :=
    MeasureTheory.integral_neg_eq_self
      (fun k : ℝ ↦ Real.sin (k * ζ) * separableTriangularFactor Kj k) volume
  have hodd : (∫ k : ℝ, Real.sin ((-k) * ζ) * separableTriangularFactor Kj (-k)) =
      -(∫ k : ℝ, Real.sin (k * ζ) * separableTriangularFactor Kj k) := by
    have hfn : (fun k : ℝ ↦ Real.sin ((-k) * ζ) * separableTriangularFactor Kj (-k)) =
        fun k : ℝ ↦ -(Real.sin (k * ζ) * separableTriangularFactor Kj k) := by
      ext k; rw [separableTriangularFactor_neg, neg_mul, Real.sin_neg, neg_mul]
    rw [hfn, integral_neg]
  linarith

/-- Closed-form identity `ρ_j(ζ) = sinc(K_j ζ / 2)²` for all `ζ ∈ ℝ` and `0 < K_j`. -/
theorem separableTriangularCorr1D_eq_sinc_sq {Kj : ℝ} (hKj : 0 < Kj) (ζ : ℝ) :
    separableTriangularCorr1D Kj ζ = Real.sinc (Kj * ζ / 2) ^ 2 := by
  by_cases hζ : ζ = 0
  · subst hζ
    simpa [separableTriangularCorr1D_def, Real.sinc_zero] using
      integral_separableTriangularFactor hKj
  · have hKj_ne : Kj ≠ 0 := hKj.ne'
    have hvan : ∀ k ∉ Icc (-Kj) Kj, Real.cos (k * ζ) * separableTriangularFactor Kj k = 0 :=
      fun k hk ↦ by
        rw [separableTriangularFactor_eq_zero_of_le_abs hKj
          (le_of_lt (not_le.mp fun hle ↦ hk (abs_le.mp hle))), mul_zero]
    have hcont : Continuous fun k : ℝ ↦ Real.cos (k * ζ) * separableTriangularFactor Kj k :=
      (by fun_prop : Continuous fun k : ℝ ↦ Real.cos (k * ζ)).mul
        (continuous_separableTriangularFactor Kj)
    rw [separableTriangularCorr1D_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -Kj ≤ Kj),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-Kj) 0) (hcont.intervalIntegrable 0 Kj)]
    have hleft : ∫ k in (-Kj)..0, Real.cos (k * ζ) * separableTriangularFactor Kj k =
        (1 - Real.cos (Kj * ζ)) / (Kj ^ 2 * ζ ^ 2) := by
      have hcongr : ∫ k in (-Kj)..0, Real.cos (k * ζ) * separableTriangularFactor Kj k =
          ∫ k in (-Kj)..0, Kj⁻¹ * ((1 + k / Kj) * Real.cos (k * ζ)) := by
        refine intervalIntegral.integral_congr fun k hk ↦ ?_
        rw [uIcc_of_le (by linarith : -Kj ≤ 0)] at hk
        have hdiv : 0 ≤ 1 + k / Kj := by
          have : -1 ≤ k / Kj := (le_div_iff₀ hKj).mpr (by linarith [hk.1])
          linarith
        rw [separableTriangularFactor_def, abs_of_nonpos hk.2, neg_div, sub_neg_eq_add,
          max_eq_left hdiv]; ring
      let primL : ℝ → ℝ := fun k ↦
        Kj⁻¹ * ((1 + k / Kj) * Real.sin (k * ζ) / ζ + Real.cos (k * ζ) / (Kj * ζ ^ 2))
      have hdL : ∀ k ∈ uIcc (-Kj) 0,
          HasDerivAt primL (Kj⁻¹ * ((1 + k / Kj) * Real.cos (k * ζ))) k := fun k _ ↦ by
        have hlin : HasDerivAt (fun x ↦ 1 + x / Kj) (1 / Kj) k := by
          simpa using ((hasDerivAt_id k).div_const Kj).const_add 1
        have hsin : HasDerivAt (fun x ↦ Real.sin (x * ζ)) (Real.cos (k * ζ) * ζ) k := by
          simpa [one_mul] using ((hasDerivAt_id k).mul_const ζ).sin
        have hcos : HasDerivAt (fun x ↦ Real.cos (x * ζ)) (-Real.sin (k * ζ) * ζ) k := by
          simpa [one_mul] using ((hasDerivAt_id k).mul_const ζ).cos
        exact ((((hlin.fun_mul hsin).div_const ζ).fun_add
          (hcos.div_const (Kj * ζ ^ 2))).const_mul Kj⁻¹).congr_deriv (by field_simp; ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [primL]; simp only [zero_mul, neg_mul, Real.sin_zero, Real.cos_zero, Real.cos_neg]
      field_simp; ring
    have hright : ∫ k in (0 : ℝ)..Kj, Real.cos (k * ζ) * separableTriangularFactor Kj k =
        (1 - Real.cos (Kj * ζ)) / (Kj ^ 2 * ζ ^ 2) := by
      have hcongr : ∫ k in (0 : ℝ)..Kj, Real.cos (k * ζ) * separableTriangularFactor Kj k =
          ∫ k in (0 : ℝ)..Kj, Kj⁻¹ * ((1 - k / Kj) * Real.cos (k * ζ)) := by
        refine intervalIntegral.integral_congr fun k hk ↦ ?_
        rw [uIcc_of_le hKj.le] at hk
        have hdiv : 0 ≤ 1 - k / Kj := by
          have : k / Kj ≤ 1 := (div_le_one hKj).mpr hk.2
          linarith
        rw [separableTriangularFactor_def, abs_of_nonneg hk.1, max_eq_left hdiv]; ring
      let primR : ℝ → ℝ := fun k ↦
        Kj⁻¹ * ((1 - k / Kj) * Real.sin (k * ζ) / ζ - Real.cos (k * ζ) / (Kj * ζ ^ 2))
      have hdR : ∀ k ∈ uIcc 0 Kj,
          HasDerivAt primR (Kj⁻¹ * ((1 - k / Kj) * Real.cos (k * ζ))) k := fun k _ ↦ by
        have hlin : HasDerivAt (fun x ↦ 1 - x / Kj) (-(1 / Kj)) k := by
          simpa using ((hasDerivAt_id k).div_const Kj).const_sub 1
        have hsin : HasDerivAt (fun x ↦ Real.sin (x * ζ)) (Real.cos (k * ζ) * ζ) k := by
          simpa [one_mul] using ((hasDerivAt_id k).mul_const ζ).sin
        have hcos : HasDerivAt (fun x ↦ Real.cos (x * ζ)) (-Real.sin (k * ζ) * ζ) k := by
          simpa [one_mul] using ((hasDerivAt_id k).mul_const ζ).cos
        exact ((((hlin.fun_mul hsin).div_const ζ).fun_sub
          (hcos.div_const (Kj * ζ ^ 2))).const_mul Kj⁻¹).congr_deriv (by field_simp; ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [primR]; simp only [zero_mul, Real.sin_zero, Real.cos_zero]
      field_simp; ring
    have hu_ne : Kj * ζ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hKj_ne hζ) two_ne_zero
    have hcos2 : 1 - Real.cos (Kj * ζ) = 2 * Real.sin (Kj * ζ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (Kj * ζ / 2)
      have h2 := Real.sin_sq_add_cos_sq (Kj * ζ / 2)
      rw [show 2 * (Kj * ζ / 2) = Kj * ζ by ring] at h1
      linarith
    rw [hleft, hright, Real.sinc_of_ne_zero hu_ne, hcos2]
    field_simp; ring

/-- Zero-lag normalization `ρ_j(0) = 1` for `0 < K_j`. -/
@[simp]
theorem separableTriangularCorr1D_zero {Kj : ℝ} (hKj : 0 < Kj) :
    separableTriangularCorr1D Kj 0 = 1 := by
  rw [separableTriangularCorr1D_eq_sinc_sq hKj]; simp

/-- Explicit non-zero-lag closed form `ρ_j(ζ) = (sin(K_j ζ / 2) / (K_j ζ / 2))²` for `ζ ≠ 0`
and `0 < K_j`. -/
theorem separableTriangularCorr1D_of_ne_zero {Kj : ℝ} (hKj : 0 < Kj) {ζ : ℝ} (hζ : ζ ≠ 0) :
    separableTriangularCorr1D Kj ζ = (Real.sin (Kj * ζ / 2) / (Kj * ζ / 2)) ^ 2 := by
  rw [separableTriangularCorr1D_eq_sinc_sq hKj,
    Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hKj.ne' hζ) two_ne_zero)]

/-- Nonnegativity `0 ≤ ρ_j(ζ)` for `0 < K_j`. -/
theorem separableTriangularCorr1D_nonneg {Kj : ℝ} (hKj : 0 < Kj) (ζ : ℝ) :
    0 ≤ separableTriangularCorr1D Kj ζ := by
  rw [separableTriangularCorr1D_eq_sinc_sq hKj]; exact sq_nonneg _

/-- Separable factorization `ρ_G(ζ) = ∏_{j=1}³ ρ_j(ζ_j)` of the 3D spatial correlation function
for `0 < K_j`. -/
theorem spectralCorrelation_separableTriangular {K : Fin 3 → ℝ} (hK : ∀ j : Fin 3, 0 < K j)
    (ζ : Space3) :
    spectralCorrelation (separableTriangularDensity K) ζ =
      ∏ j : Fin 3, separableTriangularCorr1D (K j) (ζ j) := by
  rw [spectralCorrelation_def, integral_space3_eq_pi]
  let fc : Fin 3 → ℝ → ℝ := fun j u ↦ Real.cos (u * ζ j) * separableTriangularFactor (K j) u
  let fs : Fin 3 → ℝ → ℝ := fun j u ↦ Real.sin (u * ζ j) * separableTriangularFactor (K j) u
  let g0 : (Fin 3 → ℝ) → ℝ := fun x ↦ ∏ j : Fin 3, fc j (x j)
  let g1 : (Fin 3 → ℝ) → ℝ := fun x ↦ fc 0 (x 0) * fs 1 (x 1) * fs 2 (x 2)
  let g2 : (Fin 3 → ℝ) → ℝ := fun x ↦ fs 0 (x 0) * fc 1 (x 1) * fs 2 (x 2)
  let g3 : (Fin 3 → ℝ) → ℝ := fun x ↦ fs 0 (x 0) * fs 1 (x 1) * fc 2 (x 2)
  have hbox_cs : ∀ (F : (Fin 3 → ℝ) → ℝ), Continuous F →
      (∀ x : Fin 3 → ℝ, (∃ j : Fin 3, K j < |x j|) → F x = 0) → Integrable F volume :=
    fun F hF hvan ↦ hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun j ↦ isCompact_Icc (a := -K j) (b := K j))
        fun x hx j _ ↦ abs_le.mp (le_of_not_gt fun hgt ↦ hx (hvan x ⟨j, hgt⟩)))
  have hfc_van : ∀ (j : Fin 3) (u : ℝ), K j < |u| → fc j u = 0 := fun j u hu ↦ by
    dsimp [fc]; rw [separableTriangularFactor_eq_zero_of_le_abs (hK j) hu.le, mul_zero]
  have hfs_van : ∀ (j : Fin 3) (u : ℝ), K j < |u| → fs j u = 0 := fun j u hu ↦ by
    dsimp [fs]; rw [separableTriangularFactor_eq_zero_of_le_abs (hK j) hu.le, mul_zero]
  have hint0 : Integrable g0 volume := hbox_cs g0
    (by dsimp [g0, fc]; unfold separableTriangularFactor; fun_prop)
    fun x ⟨j, hj⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ j) (hfc_van j (x j) hj)
  have hint1 : Integrable g1 volume := hbox_cs g1
    (by dsimp [g1, fc, fs]; unfold separableTriangularFactor; fun_prop)
    fun x ⟨j, hj⟩ ↦ by
      fin_cases j <;> dsimp [g1]
      · rw [hfc_van 0 (x 0) hj]; ring
      · rw [hfs_van 1 (x 1) hj]; ring
      · rw [hfs_van 2 (x 2) hj]; ring
  have hint2 : Integrable g2 volume := hbox_cs g2
    (by dsimp [g2, fc, fs]; unfold separableTriangularFactor; fun_prop)
    fun x ⟨j, hj⟩ ↦ by
      fin_cases j <;> dsimp [g2]
      · rw [hfs_van 0 (x 0) hj]; ring
      · rw [hfc_van 1 (x 1) hj]; ring
      · rw [hfs_van 2 (x 2) hj]; ring
  have hint3 : Integrable g3 volume := hbox_cs g3
    (by dsimp [g3, fc, fs]; unfold separableTriangularFactor; fun_prop)
    fun x ⟨j, hj⟩ ↦ by
      fin_cases j <;> dsimp [g3]
      · rw [hfs_van 0 (x 0) hj]; ring
      · rw [hfs_van 1 (x 1) hj]; ring
      · rw [hfc_van 2 (x 2) hj]; ring
  have hexpand : (fun x : Fin 3 → ℝ ↦
      Real.cos (inner ℝ (WithLp.toLp 2 x) ζ) *
        separableTriangularDensity K (WithLp.toLp 2 x)) =
      fun x ↦ ((g0 x - g1 x) - g2 x) - g3 x := by
    ext x
    have hinner : inner ℝ (WithLp.toLp 2 x) ζ = x 0 * ζ 0 + x 1 * ζ 1 + x 2 * ζ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
    have htrig : Real.cos (x 0 * ζ 0 + x 1 * ζ 1 + x 2 * ζ 2) =
        Real.cos (x 0 * ζ 0) * Real.cos (x 1 * ζ 1) * Real.cos (x 2 * ζ 2) -
          Real.cos (x 0 * ζ 0) * Real.sin (x 1 * ζ 1) * Real.sin (x 2 * ζ 2) -
          Real.sin (x 0 * ζ 0) * Real.cos (x 1 * ζ 1) * Real.sin (x 2 * ζ 2) -
          Real.sin (x 0 * ζ 0) * Real.sin (x 1 * ζ 1) * Real.cos (x 2 * ζ 2) := by
      rw [Real.cos_add (x 0 * ζ 0 + x 1 * ζ 1) (x 2 * ζ 2),
        Real.cos_add (x 0 * ζ 0) (x 1 * ζ 1), Real.sin_add (x 0 * ζ 0) (x 1 * ζ 1)]
      ring
    rw [hinner, htrig, separableTriangularDensity_def, Fin.prod_univ_three]
    dsimp [g0, g1, g2, g3, fc, fs]; rw [Fin.prod_univ_three]; ring
  have hz1 : ∫ x : Fin 3 → ℝ, g1 x = 0 := by
    let f1 : Fin 3 → ℝ → ℝ := ![fc 0, fs 1, fs 2]
    rw [show g1 = fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, f1 j (x j) by
      ext x; rw [Fin.prod_univ_three]; dsimp [g1, f1],
      MeasureTheory.integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
    dsimp [f1, fs]; rw [integral_sin_mul_separableTriangularFactor]; ring
  have hz2 : ∫ x : Fin 3 → ℝ, g2 x = 0 := by
    let f2 : Fin 3 → ℝ → ℝ := ![fs 0, fc 1, fs 2]
    rw [show g2 = fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, f2 j (x j) by
      ext x; rw [Fin.prod_univ_three]; dsimp [g2, f2],
      MeasureTheory.integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
    dsimp [f2, fs]; rw [integral_sin_mul_separableTriangularFactor]; ring
  have hz3 : ∫ x : Fin 3 → ℝ, g3 x = 0 := by
    let f3 : Fin 3 → ℝ → ℝ := ![fs 0, fs 1, fc 2]
    rw [show g3 = fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, f3 j (x j) by
      ext x; rw [Fin.prod_univ_three]; dsimp [g3, f3],
      MeasureTheory.integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
    dsimp [f3, fs]; rw [integral_sin_mul_separableTriangularFactor]; ring
  have hint01 : Integrable (fun x ↦ g0 x - g1 x) volume := hint0.sub hint1
  have hint012 : Integrable (fun x ↦ (g0 x - g1 x) - g2 x) volume := hint01.sub hint2
  rw [hexpand, integral_sub hint012 hint3, integral_sub hint01 hint2,
    integral_sub hint0 hint1, hz1, hz2, hz3, sub_zero, sub_zero, sub_zero]
  dsimp [g0]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ rfl

private lemma integrableOn_sinc_mul_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun ζ : ℝ ↦ Real.sinc (c * ζ) ^ 2) (Ioi 0) volume := by
  have hcont : Continuous fun ζ : ℝ ↦ Real.sinc (c * ζ) ^ 2 :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union
    ((hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
    (c ^ (-2 : ℝ))).mono' hcont.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  have hcζ_pos : 0 < c * ζ := mul_pos hc hζ_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sinc_of_ne_zero hcζ_pos.ne',
    div_pow, mul_pow, Real.rpow_neg hc.le, Real.rpow_neg hζ_pos.le, Real.rpow_ofNat,
    Real.rpow_ofNat]
  have hsin_le : Real.sin (c * ζ) ^ 2 ≤ 1 := by
    have := abs_sin_le_one (c * ζ)
    nlinarith [abs_nonneg (Real.sin (c * ζ)), sq_abs (Real.sin (c * ζ))]
  calc Real.sin (c * ζ) ^ 2 / (c ^ 2 * ζ ^ 2)
      ≤ 1 / (c ^ 2 * ζ ^ 2) := div_le_div_of_nonneg_right hsin_le (by positivity)
    _ = (c ^ 2)⁻¹ * (ζ ^ 2)⁻¹ := by rw [one_div, mul_inv]

private lemma integral_Ioi_sinc_sq :
    ∫ u in Ioi (0 : ℝ), Real.sinc u ^ 2 = Real.pi / 2 := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.sinc u ^ 2) (Ioi 0) volume := by
    simpa using integrableOn_sinc_mul_sq zero_lt_one
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sinc u ^ 2) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.sinc u ^ 2)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  let F : ℝ → ℝ := fun u ↦ -Real.sin u * Real.sinc u
  let g : ℝ → ℝ := fun u ↦ Real.sinc u ^ 2 - 2 * Real.sinc (2 * u)
  have hF_cont : Continuous F :=
    Real.continuous_sin.neg.mul Real.continuous_sinc
  have hg_cont : Continuous g :=
    (Real.continuous_sinc.pow 2).sub
      (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (g x) x := fun x hx ↦ by
    have hev : F =ᶠ[𝓝 x] fun u : ℝ ↦ -Real.sin u ^ 2 / u := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      dsimp [F]; rw [Real.sinc_of_ne_zero (ne_of_gt hu)]; ring
    have hd1 : HasDerivAt (fun u : ℝ ↦ -Real.sin u ^ 2) (-(2 * Real.sin x ^ 1 * Real.cos x)) x :=
      ((Real.hasDerivAt_sin x).pow 2).neg
    have hd : HasDerivAt (fun u : ℝ ↦ -Real.sin u ^ 2 / u) (g x) x := by
      refine (hd1.div (hasDerivAt_id x) hx.ne').congr_deriv ?_
      dsimp [g]
      rw [Real.sinc_of_ne_zero hx.ne', Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hx.ne'),
        Real.sin_two_mul]
      field_simp; ring
    exact hd.congr_of_eventuallyEq hev
  have hR_eq : ∀ᶠ R : ℝ in atTop,
      (∫ u in (0 : ℝ)..R, Real.sinc u ^ 2) =
        (∫ x in (0 : ℝ)..(2 * R), Real.sinc x) - Real.sin R ^ 2 / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      hF_cont.continuousOn (fun x hx ↦ hF_deriv x hx.1) (hg_cont.intervalIntegrable 0 R)
    have hint_s1 : IntervalIntegrable (fun u : ℝ ↦ Real.sinc u ^ 2) volume 0 R :=
      (Real.continuous_sinc.pow 2).intervalIntegrable 0 R
    have hint_s2 : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.sinc (2 * u)) volume 0 R :=
      (continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 R
    dsimp only [g] at hftc
    rw [intervalIntegral.integral_sub hint_s1 hint_s2] at hftc
    have hcomp : ∫ u in (0 : ℝ)..R, 2 * Real.sinc (2 * u) =
        ∫ x in (0 : ℝ)..(2 * R), Real.sinc x := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sinc two_ne_zero, smul_eq_mul,
        mul_zero, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have hFR : F R - F 0 = -Real.sin R ^ 2 / R := by
      dsimp [F]; rw [Real.sin_zero, Real.sinc_of_ne_zero hR.ne']; ring
    rw [hcomp, hFR, neg_div] at hftc
    linarith
  have htend_2R : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..(2 * R), Real.sinc x) atTop
      (𝓝 (Real.pi / 2)) :=
    TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  have htend_rem : Tendsto (fun R : ℝ ↦ Real.sin R ^ 2 / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsin_le : Real.sin R ^ 2 ≤ 1 := by
      have := abs_sin_le_one R
      nlinarith [abs_nonneg (Real.sin R), sq_abs (Real.sin R)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hR.le), ← one_div]
    exact div_le_div_of_nonneg_right hsin_le hR.le
  have htend_rhs : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.sinc u ^ 2) atTop
      (𝓝 (Real.pi / 2)) := by
    simpa [sub_zero] using (htend_2R.sub htend_rem).congr' (hR_eq.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique htend_int htend_rhs

private lemma integral_Ioi_sinc_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ ζ in Ioi (0 : ℝ), Real.sinc (c * ζ) ^ 2 = c⁻¹ * (Real.pi / 2) := by
  have htend_lhs : Tendsto (fun R : ℝ ↦ ∫ ζ in (0 : ℝ)..R, Real.sinc (c * ζ) ^ 2) atTop
      (𝓝 (∫ ζ in Ioi (0 : ℝ), Real.sinc (c * ζ) ^ 2)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_sinc_mul_sq hc) tendsto_id
  have htend_u : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..(c * R), Real.sinc u ^ 2) atTop
      (𝓝 (Real.pi / 2)) := by
    rw [← integral_Ioi_sinc_sq]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (by simpa using integrableOn_sinc_mul_sq zero_lt_one)
      (Tendsto.const_mul_atTop hc tendsto_id)
  have htend_rhs : Tendsto (fun R : ℝ ↦ ∫ ζ in (0 : ℝ)..R, Real.sinc (c * ζ) ^ 2) atTop
      (𝓝 (c⁻¹ * (Real.pi / 2))) := by
    refine (htend_u.const_mul c⁻¹).congr fun R ↦ ?_
    symm
    simpa [mul_zero, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sinc u ^ 2) hc.ne'
        (a := 0) (b := R)
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma spectralCorrelation_separableTriangular_single {K : Fin 3 → ℝ}
    (hK : ∀ i : Fin 3, 0 < K i) (j : Fin 3) (ζ : ℝ) :
    spectralCorrelation (separableTriangularDensity K)
        (ζ • EuclideanSpace.single j (1 : ℝ)) = separableTriangularCorr1D (K j) ζ := by
  rw [spectralCorrelation_separableTriangular hK,
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ separableTriangularCorr1D (K i) ((ζ • EuclideanSpace.single j (1 : ℝ)) i))
      (Finset.mem_univ j)]
  have hj : (ζ • EuclideanSpace.single j (1 : ℝ)) j = ζ := by simp
  have her : ∏ i ∈ Finset.univ.erase j,
      separableTriangularCorr1D (K i) ((ζ • EuclideanSpace.single j (1 : ℝ)) i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hne, separableTriangularCorr1D_zero (hK i)]
  rw [hj, her, mul_one]

/-- Exact directional spatial correlation length `L_{cj} = π / K_j` for the separable triangular
spectral density (`0 < K_i`). -/
theorem spatialCorrelationLength_separableTriangular {K : Fin 3 → ℝ}
    (hK : ∀ i : Fin 3, 0 < K i) (j : Fin 3) :
    spatialCorrelationLength (separableTriangularDensity K) j = Real.pi / K j := by
  have hKj := hK j
  have hcongr : (fun ζ : ℝ ↦ |spectralCorrelation (separableTriangularDensity K)
      (ζ • EuclideanSpace.single j (1 : ℝ))|) =
      fun ζ : ℝ ↦ Real.sinc ((K j / 2) * ζ) ^ 2 := by
    ext ζ
    rw [spectralCorrelation_separableTriangular_single hK,
      abs_of_nonneg (separableTriangularCorr1D_nonneg hKj ζ),
      separableTriangularCorr1D_eq_sinc_sq hKj]
    ring_nf
  rw [spatialCorrelationLength_def, hcongr, integral_Ioi_sinc_mul_sq (half_pos hKj)]
  have : K j ≠ 0 := hKj.ne'
  field_simp

/-- Correlation-length peak relation `L_{cj} = π s_j(0)` (`\label{example:1}`-(ii)). -/
theorem spatialCorrelationLength_separableTriangular_eq_pi_mul_zero {K : Fin 3 → ℝ}
    (hK : ∀ i : Fin 3, 0 < K i) (j : Fin 3) :
    spatialCorrelationLength (separableTriangularDensity K) j =
      Real.pi * separableTriangularFactor (K j) 0 := by
  rw [spatialCorrelationLength_separableTriangular hK, separableTriangularFactor_zero,
    div_eq_mul_inv]

/-- Full admissibility `IsAdmissibleSpectralDensity Kmin Kmax K (separableTriangularDensity K)`
for `0 < K_j^min < K_j^max` and `K_j ∈ [K_j^min, K_j^max]` (`\label{example:1}`-(i),(ii)). -/
theorem isAdmissibleSpectralDensity_separableTriangular {Kmin Kmax K : Fin 3 → ℝ}
    (hKmin : ∀ j : Fin 3, 0 < Kmin j) (hKlt : ∀ j : Fin 3, Kmin j < Kmax j)
    (hKmem : ∀ j : Fin 3, K j ∈ Icc (Kmin j) (Kmax j)) :
    IsAdmissibleSpectralDensity Kmin Kmax K (separableTriangularDensity K) := by
  have hKpos : ∀ j : Fin 3, 0 < K j := fun j ↦ lt_of_lt_of_le (hKmin j) (hKmem j).1
  refine
    { kMin_pos := hKmin
      kMin_lt_kMax := hKlt
      k_mem := hKmem
      nonneg := fun k ↦ by
        rw [separableTriangularDensity_def]
        exact Finset.prod_nonneg fun j _ ↦ separableTriangularFactor_nonneg (hKpos j).le (k j)
      continuous_s := by
        unfold separableTriangularDensity separableTriangularFactor; fun_prop
      tsupport_eq := ?_
      integral_eq_one := ?_
      quadrant_symm := separableTriangularDensity_quadrantFlip K
      integrable_corr := ?_ }
  · apply Subset.antisymm
    · refine closure_minimal (fun k hk ↦ (mem_spectralClosedBox_iff K k).mpr fun j ↦ ?_)
        (isClosed_spectralClosedBox K)
      by_contra hj
      apply hk; rw [separableTriangularDensity_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (separableTriangularFactor_eq_zero_of_le_abs (hKpos j)
          (le_of_lt (not_le.mp fun hle ↦ hj (abs_le.mp hle))))
    · intro k hk; rw [mem_spectralClosedBox_iff] at hk
      let seq : ℕ → Space3 := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • k
      have htend : Tendsto seq atTop (𝓝 k) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [seq] using h1.smul_const k
      refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [Function.mem_support, separableTriangularDensity_def]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      have hsp : 0 < 1 - 1 / ((n : ℝ) + 2) :=
        sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      have hsl : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
      have habs : |seq n j| = (1 - 1 / ((n : ℝ) + 2)) * |k j| := by
        change |(1 - 1 / ((n : ℝ) + 2)) * k j| = _
        rw [abs_mul, abs_of_pos hsp]
      have h1 : (1 - 1 / ((n : ℝ) + 2)) * |k j| ≤ (1 - 1 / ((n : ℝ) + 2)) * K j :=
        mul_le_mul_of_nonneg_left (abs_le.mpr (hk j)) hsp.le
      have h2 : (1 - 1 / ((n : ℝ) + 2)) * K j < 1 * K j :=
        mul_lt_mul_of_pos_right hsl (hKpos j)
      exact (separableTriangularFactor_pos_of_abs_lt (hKpos j)
        (by rw [habs]; linarith)).ne'
  · rw [integral_space3_eq_pi, show (fun x : Fin 3 → ℝ ↦
        separableTriangularDensity K (WithLp.toLp 2 x)) =
        fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, separableTriangularFactor (K j) (x j) by
      ext x; simp [separableTriangularDensity_def],
      MeasureTheory.integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun j _ ↦ integral_separableTriangularFactor (hKpos j)
  · intro j
    have hcongr : (fun ζ : ℝ ↦ |spectralCorrelation (separableTriangularDensity K)
        (ζ • EuclideanSpace.single j (1 : ℝ))|) =
        fun ζ : ℝ ↦ Real.sinc ((K j / 2) * ζ) ^ 2 := by
      ext ζ
      rw [spectralCorrelation_separableTriangular_single hKpos,
        abs_of_nonneg (separableTriangularCorr1D_nonneg (hKpos j) ζ),
        separableTriangularCorr1D_eq_sinc_sq (hKpos j)]
      ring_nf
    rw [hcongr]
    exact integrableOn_sinc_mul_sq (half_pos (hKpos j))

/-! ### 3. Dimensionless Spectral Density and Midpoint Sampling (Example 1(iii)) -/

/-- One-dimensional dimensionless triangular factor `χ_j(τ_j) = max(1 - |τ_j|, 0)`. -/
def unitTriangularFactor (τ : ℝ) : ℝ :=
  max (1 - |τ|) 0

theorem unitTriangularFactor_def (τ : ℝ) :
    unitTriangularFactor τ = max (1 - |τ|) 0 := by
  unfold unitTriangularFactor; rfl

/-- Relation `χ_j(τ) = s_j(τ)` at unit cutoff `K_j = 1`. -/
theorem unitTriangularFactor_eq_separableTriangularFactor (τ : ℝ) :
    unitTriangularFactor τ = separableTriangularFactor 1 τ := by
  simp [unitTriangularFactor_def, separableTriangularFactor_def]

/-- Even symmetry `χ_j(-τ) = χ_j(τ)` of the dimensionless triangular factor. -/
@[simp]
theorem unitTriangularFactor_neg (τ : ℝ) :
    unitTriangularFactor (-τ) = unitTriangularFactor τ := by
  simp [unitTriangularFactor_def]

/-- Peak value `χ_j(0) = 1` at the origin. -/
@[simp]
theorem unitTriangularFactor_zero : unitTriangularFactor 0 = 1 := by
  simp [unitTriangularFactor_def]

/-- Nonnegativity `0 ≤ χ_j(τ)` of the dimensionless triangular factor. -/
theorem unitTriangularFactor_nonneg (τ : ℝ) : 0 ≤ unitTriangularFactor τ :=
  le_max_right _ _

/-- Topological support `closure (support χ_j) = [-1, 1]`. -/
theorem tsupport_unitTriangularFactor :
    closure (Function.support unitTriangularFactor) = Icc (-1) 1 := by
  simpa [funext unitTriangularFactor_eq_separableTriangularFactor] using
    tsupport_separableTriangularFactor zero_lt_one

/-- Unit total integral `∫_{ℝ} χ_j(τ_j) dτ_j = 1`. -/
theorem integral_unitTriangularFactor : ∫ τ : ℝ, unitTriangularFactor τ = 1 := by
  simpa [unitTriangularFactor_eq_separableTriangularFactor] using
    integral_separableTriangularFactor zero_lt_one

/-- Separable product representation `χ(τ) = ∏_{j=1}³ χ_j(τ_j)` of `unitTriangularDensity`. -/
theorem unitTriangularDensity_eq_prod (τ : Space3) :
    unitTriangularDensity τ = ∏ j : Fin 3, unitTriangularFactor (τ j) := by
  simp [unitTriangularFactor_def]

/-- Dimensionless rescaling `dimensionlessDensity K (separableTriangularDensity K) = χ` for
`0 < K_j` (`\label{example:1}`-(iii)). -/
theorem dimensionlessDensity_separableTriangular {K : Fin 3 → ℝ} (hK : ∀ j : Fin 3, 0 < K j) :
    dimensionlessDensity K (separableTriangularDensity K) = unitTriangularDensity := by
  ext τ
  rw [dimensionlessDensity_apply, separableTriangularDensity_def, unitTriangularDensity_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hKj := hK j
  have hKj_ne : K j ≠ 0 := hKj.ne'
  rw [separableTriangularFactor_def, WithLp.ofLp_toLp, abs_mul, abs_of_pos hKj,
    mul_div_cancel_left₀ _ hKj_ne, ← mul_assoc, mul_inv_cancel₀ hKj_ne, one_mul]

/-- One-dimensional dimensionless midpoint weight `χ_{j, β_j}^Δ = (2 / ν_s) χ_j(τ_{β_j})`. -/
def unitTriangularWeight1D (νh : ℕ) (b : Fin (2 * νh)) : ℝ :=
  (2 / (2 * (νh : ℝ))) * unitTriangularFactor (unitGridCoord νh b)

theorem unitTriangularWeight1D_def (νh : ℕ) (b : Fin (2 * νh)) :
    unitTriangularWeight1D νh b =
      (2 / (2 * (νh : ℝ))) * unitTriangularFactor (unitGridCoord νh b) := by
  unfold unitTriangularWeight1D; rfl

/-- Strict positivity `0 < χ_{j, b}^Δ` at every 1D midpoint sampling node. -/
theorem unitTriangularWeight1D_pos {νh : ℕ} (b : Fin (2 * νh)) :
    0 < unitTriangularWeight1D νh b := by
  have hb2 := b.2
  have hνh : 0 < νh := by omega
  have hτ := unitGridCoord_mem_Ioo b
  have habs : |unitGridCoord νh b| < 1 := abs_lt.mpr hτ
  rw [unitTriangularWeight1D_def, unitTriangularFactor_def]
  exact mul_pos (by positivity) (lt_max_of_lt_left (by linarith))

/-- Separable factorization `χ_β^Δ = ∏_{j=1}³ ((2 / ν_s) χ_j(τ_{β_j}))` of the 3D dimensionless
midpoint sample weights (`\label{example:1}`-(iii)). -/
theorem unitSampleWeight_unitTriangular (νh : ℕ) (β : SpectralGrid νh) :
    unitSampleWeight unitTriangularDensity νh β =
      ∏ j : Fin 3, ((2 / (2 * (νh : ℝ))) * unitTriangularFactor (unitGridCoord νh (β j))) := by
  rw [unitSampleWeight_def, unitTriangularDensity_eq_prod, Fin.prod_univ_three,
    Fin.prod_univ_three]
  simp only [unitGridPoint_apply]; ring

/-- Named 1D factor representation `χ_β^Δ = ∏_{j=1}³ χ_{j, β_j}^Δ`. -/
theorem unitSampleWeight_unitTriangular_eq_prod_1D (νh : ℕ) (β : SpectralGrid νh) :
    unitSampleWeight unitTriangularDensity νh β =
      ∏ j : Fin 3, unitTriangularWeight1D νh (β j) := by
  rw [unitSampleWeight_unitTriangular]
  exact Finset.prod_congr rfl fun j _ ↦ (unitTriangularWeight1D_def νh (β j)).symm

/-- Strict positivity `0 < χ_β^Δ` of every 3D dimensionless midpoint weight for
`unitTriangularDensity`. -/
theorem unitSampleWeight_unitTriangular_pos {νh : ℕ} (β : SpectralGrid νh) :
    0 < unitSampleWeight unitTriangularDensity νh β := by
  rw [unitSampleWeight_unitTriangular_eq_prod_1D]
  exact Finset.prod_pos fun j _ ↦ unitTriangularWeight1D_pos (β j)

/-! ### 4. Separable Modulation and Amplitudes (Example 1(iv)) -/

/-- One-dimensional affine modulation factor
`q_{j, β̂_j}([y]; δ_j) = 1 + √12 δ_j ([y]_{j, β̂_j} - 1 / 2)`. -/
def separableModFactor1D {νh : ℕ} (δj : ℝ) (b : Fin νh) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) : ℝ :=
  1 + √12 * δj * (y j b - 1 / 2)

theorem separableModFactor1D_def {νh : ℕ} (δj : ℝ) (b : Fin νh) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) :
    separableModFactor1D δj b y j = 1 + √12 * δj * (y j b - 1 / 2) := by
  unfold separableModFactor1D; rfl

/-- Three-dimensional separable modulation factor
`q_{β̂}([y]; δ) = ∏_{j=1}³ q_{j, β̂_j}([y]; δ_j)`. -/
def separableModFactor {νh : ℕ} (δ : Fin 3 → ℝ) (βh : HalfSpectralGrid νh)
    (y : Matrix (Fin 3) (Fin νh) ℝ) : ℝ :=
  ∏ j : Fin 3, separableModFactor1D (δ j) (βh j) y j

theorem separableModFactor_def {νh : ℕ} (δ : Fin 3 → ℝ) (βh : HalfSpectralGrid νh)
    (y : Matrix (Fin 3) (Fin νh) ℝ) :
    separableModFactor δ βh y = ∏ j : Fin 3, separableModFactor1D (δ j) (βh j) y j := by
  unfold separableModFactor; rfl

/-- Continuity of `y ↦ separableModFactor1D δj b y j` on `𝒞_y`. -/
theorem continuousOn_separableModFactor1D {νh : ℕ} (δj : ℝ) (b : Fin νh) (j : Fin 3) :
    ContinuousOn (fun y ↦ separableModFactor1D δj b y j) (paramSpaceY νh) := by
  unfold separableModFactor1D; exact Continuous.continuousOn (by fun_prop)

/-- Continuity of `y ↦ separableModFactor δ βh y` on `𝒞_y`. -/
theorem continuousOn_separableModFactor {νh : ℕ} (δ : Fin 3 → ℝ) (βh : HalfSpectralGrid νh) :
    ContinuousOn (separableModFactor δ βh) (paramSpaceY νh) := by
  unfold separableModFactor separableModFactor1D; exact Continuous.continuousOn (by fun_prop)

/-- Nominal evaluation `q_{j, b}([y̲]; δ_j) = 1` at the midpoint matrix `[y̲]`. -/
@[simp]
theorem separableModFactor1D_nominal {νh : ℕ} (δj : ℝ) (b : Fin νh) (j : Fin 3) :
    separableModFactor1D δj b (nominalParamY νh) j = 1 := by
  simp [separableModFactor1D_def]

/-- Nominal evaluation `q_{β̂}([y̲]; δ) = 1` at the midpoint matrix `[y̲]`. -/
@[simp]
theorem separableModFactor_nominal {νh : ℕ} (δ : Fin 3 → ℝ) (βh : HalfSpectralGrid νh) :
    separableModFactor δ βh (nominalParamY νh) = 1 := by
  simp [separableModFactor_def]

/-- One-dimensional half-grid spectral amplitude
`a_{j, β̂_j}([y]) = √(χ_{j, β̂_j}^Δ) q_{j, β̂_j}([y]; δ_j)`. -/
def separableHalfAmplitude1D {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ) (j : Fin 3)
    (bh : Fin νh) : ℝ :=
  √(unitTriangularWeight1D νh ⟨bh.1, by omega⟩) * separableModFactor1D δj bh y j

theorem separableHalfAmplitude1D_def {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (bh : Fin νh) :
    separableHalfAmplitude1D δj y j bh =
      √(unitTriangularWeight1D νh ⟨bh.1, by omega⟩) * separableModFactor1D δj bh y j := by
  unfold separableHalfAmplitude1D; rfl

/-- One-dimensional full-grid spectral amplitude `a_{j, β_j}([y])` defined by reflection onto the
half-grid `{0, …, ν̂_s - 1}`. -/
def separableFullAmplitude1D {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ) (j : Fin 3)
    (b : Fin (2 * νh)) : ℝ :=
  separableHalfAmplitude1D δj y j (foldToHalfIndex b)

theorem separableFullAmplitude1D_def {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (b : Fin (2 * νh)) :
    separableFullAmplitude1D δj y j b = separableHalfAmplitude1D δj y j (foldToHalfIndex b) := by
  unfold separableFullAmplitude1D; rfl

/-- On the lower half `{0, …, ν̂_s - 1}`, `a_{j, b}([y])` coincides with `a_{j, b}` on the
half-grid. -/
@[simp]
theorem separableFullAmplitude1D_of_lt {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (b : Fin (2 * νh)) (hb : b.1 < νh) :
    separableFullAmplitude1D δj y j b = separableHalfAmplitude1D δj y j ⟨b.1, hb⟩ := by
  simp [separableFullAmplitude1D_def, hb]

/-- Reflection identity `a_{j, b}([y]) = a_{j, 2 ν̂_s - 1 - b}([y])` on the upper half
`b ∈ {ν̂_s, …, 2 ν̂_s - 1}` (`0`-indexed counterpart of `2 ν̂_s + 1 - β_j` in
`\label{example:1}`-(iv)). -/
theorem separableFullAmplitude1D_of_ge {νh : ℕ} (δj : ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (b : Fin (2 * νh)) (hb : νh ≤ b.1) :
    separableFullAmplitude1D δj y j b =
      separableFullAmplitude1D δj y j ⟨2 * νh - 1 - b.1, by omega⟩ := by
  have hnot : ¬ b.1 < νh := not_lt.mpr hb
  have hlt : 2 * νh - 1 - b.1 < νh := by have := b.2; omega
  rw [separableFullAmplitude1D_def, foldToHalfIndex_def]
  simp only [hnot, ↓reduceDIte]
  rw [separableFullAmplitude1D_of_lt δj y j ⟨2 * νh - 1 - b.1, by omega⟩ hlt]

/-- Separable factorization `a_{β̂}([y]) = ∏_{j=1}³ a_{j, β̂_j}([y])` on the half-grid `ℬ̂`. -/
theorem halfAmplitude_separable {νh : ℕ} (δ : Fin 3 → ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (βh : HalfSpectralGrid νh) :
    halfAmplitude unitTriangularDensity (separableModFactor δ) y βh =
      ∏ j : Fin 3, separableHalfAmplitude1D (δ j) y j (βh j) := by
  rw [halfAmplitude_def, unitSampleWeight_unitTriangular_eq_prod_1D,
    Real.sqrt_prod Finset.univ fun j _ ↦ (unitTriangularWeight1D_pos _).le,
    separableModFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [embedHalfGrid_def]; dsimp only
  exact (separableHalfAmplitude1D_def (δ j) y j (βh j)).symm

/-- Separable factorization `a_β([y]) = ∏_{j=1}³ a_{j, β_j}([y])` on the full grid `ℬ`. -/
theorem fullAmplitude_separable {νh : ℕ} (δ : Fin 3 → ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (β : SpectralGrid νh) :
    fullAmplitude unitTriangularDensity (separableModFactor δ) y β =
      ∏ j : Fin 3, separableFullAmplitude1D (δ j) y j (β j) := by
  rw [fullAmplitude_def, halfAmplitude_separable]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [separableFullAmplitude1D_def, foldToHalfGrid_apply]

/-- Strict positivity `0 < q_{j, b}([y]; δ_j)` for all `[y] ∈ 𝒞_y` whenever `|δ_j| < 1 / √3`. -/
theorem separableModFactor1D_pos_of_abs_lt {νh : ℕ} {δj : ℝ} (hδ : |δj| < 1 / √3) (b : Fin νh)
    {y : Matrix (Fin 3) (Fin νh) ℝ} (hy : y ∈ paramSpaceY νh) (j : Fin 3) :
    0 < separableModFactor1D δj b y j := by
  have hy_jb := (mem_paramSpaceY_iff νh y).mp hy j b
  have habs_y : |y j b - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hy_jb.1], by linarith [hy_jb.2]⟩
  have hsqrt12 : (√12 : ℝ) = 2 * √3 := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]; norm_num
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_lt : |√12 * δj * (y j b - 1 / 2)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), hsqrt12]
    have hnn : 0 ≤ 2 * √3 * |δj| := mul_nonneg (mul_nonneg zero_le_two hsqrt3_pos.le) (abs_nonneg _)
    have h1 : 2 * √3 * |δj| * |y j b - 1 / 2| ≤ √3 * |δj| := by
      linarith [mul_le_mul_of_nonneg_left habs_y hnn]
    have h2 : √3 * |δj| < √3 * (1 / √3) := mul_lt_mul_of_pos_left hδ hsqrt3_pos
    have h3 : √3 * (1 / √3) = 1 := by field_simp
    linarith
  rw [separableModFactor1D_def]
  linarith [(abs_lt.mp hprod_lt).1]

/-- Strict positivity `0 < ∑_{β' ∈ ℬ} a_{β'}([y])²` across all `[y] ∈ 𝒞_y` when `0 < ν̂_s` and
`∀ j, |δ_j| < 1 / √3` (covering `0 < δ_j < 1 / √3`, e.g. `δ_unc ∈ {0.2, 0.3, 0.4}` in Section 6). -/
theorem sum_fullAmplitude_separable_sq_pos {νh : ℕ} (hνh : 0 < νh) {δ : Fin 3 → ℝ}
    (hδ : ∀ j : Fin 3, |δ j| < 1 / √3) {y : Matrix (Fin 3) (Fin νh) ℝ}
    (hy : y ∈ paramSpaceY νh) :
    0 < ∑ β' : SpectralGrid νh,
      fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2 := by
  let β₀ : SpectralGrid νh := fun _ ↦ ⟨0, by omega⟩
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨β₀, Finset.mem_univ β₀, sq_pos_of_pos ?_⟩
  rw [fullAmplitude_def, halfAmplitude_def, separableModFactor_def]
  exact mul_pos (Real.sqrt_pos.mpr (unitSampleWeight_unitTriangular_pos _))
    (Finset.prod_pos fun j _ ↦ separableModFactor1D_pos_of_abs_lt (hδ j) _ hy j)

/-! ### 5. Random Amplitudes, Moments, and Dispersion Hyperparameter (Example 1(v)) -/

/-- Mean value `E{A_{j, β̂_j}} = √(χ_{j, β̂_j}^Δ)` of the 1D random amplitude for `Uniform[0, 1]`
entry `[Y]_{j, β̂_j}`. -/
theorem integral_separableHalfAmplitude1D {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {νh : ℕ}
    (δj : ℝ) {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ} (j : Fin 3) (bh : Fin νh)
    (hUnif : pdf.IsUniform (fun ω ↦ Y ω j bh) (Icc (0 : ℝ) 1) P) :
    ∫ ω, separableHalfAmplitude1D δj (Y ω) j bh ∂P =
      √(unitTriangularWeight1D νh ⟨bh.1, by omega⟩) := by
  have hLaw : HasLaw (fun ω ↦ Y ω j bh) (TauCeti.Probability.uniformMeasure 0 1) P :=
    isUniform_Icc_iff_hasLaw_uniformMeasure.mp hUnif
  let f : ℝ → ℝ := fun x ↦
    √(unitTriangularWeight1D νh ⟨bh.1, by omega⟩) * (1 + √12 * δj * (x - 1 / 2))
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hmap := integral_map hLaw.aemeasurable hf_cont.measurable.aestronglyMeasurable
  rw [hLaw.map_eq] at hmap
  have hrew : (fun ω ↦ separableHalfAmplitude1D δj (Y ω) j bh) = fun ω ↦ f (Y ω j bh) := by
    ext ω; rw [separableHalfAmplitude1D_def, separableModFactor1D_def]
  rw [hrew, ← hmap, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  let F : ℝ → ℝ := fun x ↦
    √(unitTriangularWeight1D νh ⟨bh.1, by omega⟩) * (x + √12 * δj * (x ^ 2 / 2 - x / 2))
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f x) x := fun x _ ↦ by
    refine (((hasDerivAt_id x).fun_add
      ((((hasDerivAt_pow 2 x).div_const 2).fun_sub
        ((hasDerivAt_id x).div_const 2)).const_mul (√12 * δj))).const_mul _).congr_deriv ?_
    dsimp [f]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf_cont.intervalIntegrable 0 1)]
  dsimp [F]; simp

/-- Second moment `E{A_{j, β̂_j}²} = χ_{j, β̂_j}^Δ (1 + δ_j²)` of the 1D random amplitude for
`Uniform[0, 1]` entry `[Y]_{j, β̂_j}`. -/
theorem integral_separableHalfAmplitude1D_sq {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {νh : ℕ} (δj : ℝ) {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ} (j : Fin 3) (bh : Fin νh)
    (hUnif : pdf.IsUniform (fun ω ↦ Y ω j bh) (Icc (0 : ℝ) 1) P) :
    ∫ ω, separableHalfAmplitude1D δj (Y ω) j bh ^ 2 ∂P =
      unitTriangularWeight1D νh ⟨bh.1, by omega⟩ * (1 + δj ^ 2) := by
  have hLaw : HasLaw (fun ω ↦ Y ω j bh) (TauCeti.Probability.uniformMeasure 0 1) P :=
    isUniform_Icc_iff_hasLaw_uniformMeasure.mp hUnif
  let w1 : ℝ := unitTriangularWeight1D νh ⟨bh.1, by omega⟩
  have hw1_nn : 0 ≤ w1 := (unitTriangularWeight1D_pos _).le
  let g : ℝ → ℝ := fun x ↦ w1 * (1 + √12 * δj * (x - 1 / 2)) ^ 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hmap := integral_map hLaw.aemeasurable hg_cont.measurable.aestronglyMeasurable
  rw [hLaw.map_eq] at hmap
  have hrew : (fun ω ↦ separableHalfAmplitude1D δj (Y ω) j bh ^ 2) = fun ω ↦ g (Y ω j bh) := by
    ext ω
    rw [separableHalfAmplitude1D_def, separableModFactor1D_def, mul_pow, Real.sq_sqrt hw1_nn]
  rw [hrew, ← hmap, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  let G : ℝ → ℝ := fun x ↦
    w1 * (x + √12 * δj * (x ^ 2 - x) + 12 * δj ^ 2 * (x ^ 3 / 3 - x ^ 2 / 2 + x / 4))
  have hsq12 : (√12 : ℝ) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - u) (2 * x ^ 1 - 1) x :=
      (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id x)
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3 - u ^ 2 / 2 + u / 4)
        (3 * x ^ 2 / 3 - 2 * x ^ 1 / 2 + 1 / 4) x :=
      (((hasDerivAt_pow 3 x).div_const 3).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
        ((hasDerivAt_id x).div_const 4)
    refine ((((hasDerivAt_id x).fun_add (hp1.const_mul (√12 * δj))).fun_add
      (hp2.const_mul (12 * δj ^ 2))).const_mul w1).congr_deriv ?_
    dsimp [g]
    calc w1 * (1 + √12 * δj * (2 * x ^ 1 - 1) +
            12 * δj ^ 2 * (3 * x ^ 2 / 3 - 2 * x ^ 1 / 2 + 1 / 4))
        = w1 * (1 + 2 * √12 * δj * (x - 1 / 2) + (√12) ^ 2 * δj ^ 2 * (x - 1 / 2) ^ 2) := by
            rw [hsq12]; ring
      _ = w1 * (1 + √12 * δj * (x - 1 / 2)) ^ 2 := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable 0 1)]
  dsimp [G, w1]; rw [sub_zero, inv_one, one_mul]; ring

/-- Mutual independence of the `3 ν̂_s` 1D random amplitudes `{A_{j, β̂_j}}_{j, β̂_j}` induced by
the mutually independent entries of `[Y]`. -/
theorem iIndepFun_separableHalfAmplitude1D {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {νh : ℕ} (δ : Fin 3 → ℝ) {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hIndep : iIndepFun (fun jb : Fin 3 × Fin νh ↦ fun ω ↦ Y ω jb.1 jb.2) P) :
    iIndepFun (fun jb : Fin 3 × Fin νh ↦
      fun ω ↦ separableHalfAmplitude1D (δ jb.1) (Y ω) jb.1 jb.2) P := by
  let g : (Fin 3 × Fin νh) → ℝ → ℝ := fun jb x ↦
    √(unitTriangularWeight1D νh ⟨jb.2.1, by omega⟩) * (1 + √12 * δ jb.1 * (x - 1 / 2))
  have hg_meas : ∀ jb : Fin 3 × Fin νh, Measurable (g jb) := fun jb ↦ by dsimp [g]; fun_prop
  simpa [g, Function.comp_def, separableHalfAmplitude1D_def, separableModFactor1D_def] using
    hIndep.comp g hg_meas

/-- Mean value `E{A_{β̂}} = √(χ_{β̂}^Δ)` of the 3D separable random amplitude
(`\label{example:1}`-(v)). -/
theorem integral_halfAmplitude_separable {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {νh : ℕ} (δ : Fin 3 → ℝ) {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hIndep : iIndepFun (fun jb : Fin 3 × Fin νh ↦ fun ω ↦ Y ω jb.1 jb.2) P)
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (βh : HalfSpectralGrid νh) :
    ∫ ω, halfAmplitude unitTriangularDensity (separableModFactor δ) (Y ω) βh ∂P =
      √(unitSampleWeight unitTriangularDensity νh (embedHalfGrid βh)) := by
  have hInd3 : iIndepFun (fun j : Fin 3 ↦
      fun ω ↦ separableHalfAmplitude1D (δ j) (Y ω) j (βh j)) P :=
    (iIndepFun_separableHalfAmplitude1D δ hIndep).precomp
      (g := fun j : Fin 3 ↦ (j, βh j)) fun i k h ↦ congrArg Prod.fst h
  have hmeas3 : ∀ j : Fin 3,
      AEStronglyMeasurable (fun ω ↦ separableHalfAmplitude1D (δ j) (Y ω) j (βh j)) P := fun j ↦ by
    have hc : Continuous fun x : ℝ ↦
        √(unitTriangularWeight1D νh ⟨(βh j).1, by omega⟩) * (1 + √12 * δ j * (x - 1 / 2)) := by
      fun_prop
    exact ((hc.measurable.comp_aemeasurable (hUnif j (βh j)).aemeasurable).aestronglyMeasurable
      ).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp [separableHalfAmplitude1D_def, separableModFactor1D_def])
  simp_rw [halfAmplitude_separable]
  rw [hInd3.integral_fun_prod_eq_prod_integral hmeas3,
    unitSampleWeight_unitTriangular_eq_prod_1D,
    Real.sqrt_prod Finset.univ fun j _ ↦ (unitTriangularWeight1D_pos _).le]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [embedHalfGrid_def]; dsimp only
  exact integral_separableHalfAmplitude1D (δ j) j (βh j) (hUnif j (βh j))

/-- Second moment `E{A_{β̂}²} = χ_{β̂}^Δ ∏_{j=1}³ (1 + δ_j²)` of the 3D separable random amplitude
(`\label{example:1}`-(v)). -/
theorem integral_halfAmplitude_separable_sq {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {νh : ℕ} (δ : Fin 3 → ℝ) {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hIndep : iIndepFun (fun jb : Fin 3 × Fin νh ↦ fun ω ↦ Y ω jb.1 jb.2) P)
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (βh : HalfSpectralGrid νh) :
    ∫ ω, halfAmplitude unitTriangularDensity (separableModFactor δ) (Y ω) βh ^ 2 ∂P =
      unitSampleWeight unitTriangularDensity νh (embedHalfGrid βh) *
        ∏ j : Fin 3, (1 + (δ j) ^ 2) := by
  have hInd3 : iIndepFun (fun j : Fin 3 ↦
      fun ω ↦ separableHalfAmplitude1D (δ j) (Y ω) j (βh j) ^ 2) P := by
    have hbase := (iIndepFun_separableHalfAmplitude1D δ hIndep).precomp
      (g := fun j : Fin 3 ↦ (j, βh j)) fun i k h ↦ congrArg Prod.fst h
    simpa [Function.comp_def] using hbase.comp (fun _ x ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hmeas3 : ∀ j : Fin 3,
      AEStronglyMeasurable (fun ω ↦ separableHalfAmplitude1D (δ j) (Y ω) j (βh j) ^ 2) P :=
    fun j ↦ by
      have hc : Continuous fun x : ℝ ↦
          (√(unitTriangularWeight1D νh ⟨(βh j).1, by omega⟩) *
            (1 + √12 * δ j * (x - 1 / 2))) ^ 2 := by fun_prop
      exact ((hc.measurable.comp_aemeasurable (hUnif j (βh j)).aemeasurable).aestronglyMeasurable
        ).congr (Filter.Eventually.of_forall fun ω ↦ by
          simp [separableHalfAmplitude1D_def, separableModFactor1D_def])
  have hrew : (fun ω ↦ halfAmplitude unitTriangularDensity (separableModFactor δ) (Y ω) βh ^ 2) =
      fun ω ↦ ∏ j : Fin 3, separableHalfAmplitude1D (δ j) (Y ω) j (βh j) ^ 2 := by
    ext ω; rw [halfAmplitude_separable, Finset.prod_pow]
  rw [hrew, hInd3.integral_fun_prod_eq_prod_integral hmeas3,
    unitSampleWeight_unitTriangular_eq_prod_1D, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [embedHalfGrid_def]; dsimp only
  exact integral_separableHalfAmplitude1D_sq (δ j) j (βh j) (hUnif j (βh j))

/-- Exact normalized variance identity
`E{(A_{β̂} - √(χ_{β̂}^Δ))²} / χ_{β̂}^Δ = (∏_{j=1}³ (1 + δ_j²)) - 1`, independent of `β̂ ∈ ℬ̂`
(`\label{example:1}`-(v)). -/
theorem integral_sub_sqrt_halfAmplitude_separable_sq_div {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsProbabilityMeasure P] {νh : ℕ} (δ : Fin 3 → ℝ)
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hIndep : iIndepFun (fun jb : Fin 3 × Fin νh ↦ fun ω ↦ Y ω jb.1 jb.2) P)
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (βh : HalfSpectralGrid νh) :
    (∫ ω, (halfAmplitude unitTriangularDensity (separableModFactor δ) (Y ω) βh -
        √(unitSampleWeight unitTriangularDensity νh (embedHalfGrid βh))) ^ 2 ∂P) /
      unitSampleWeight unitTriangularDensity νh (embedHalfGrid βh) =
      (∏ j : Fin 3, (1 + (δ j) ^ 2)) - 1 := by
  let w : ℝ := unitSampleWeight unitTriangularDensity νh (embedHalfGrid βh)
  have hw_pos : 0 < w := unitSampleWeight_unitTriangular_pos (embedHalfGrid βh)
  let m : ℝ := √w
  let A : Θ → ℝ := fun ω ↦ halfAmplitude unitTriangularDensity (separableModFactor δ) (Y ω) βh
  have hLp : MemLp A 2 P :=
    memLp_halfAmplitude hUnif (continuousOn_separableModFactor δ βh)
  have hint_A2 : Integrable (fun ω ↦ A ω ^ 2) P := hLp.integrable_sq
  have hint_A : Integrable A P := hLp.integrable one_le_two
  have hint_2mA : Integrable (fun ω ↦ 2 * m * A ω) P := hint_A.const_mul (2 * m)
  have hint_sub : Integrable (fun ω ↦ A ω ^ 2 - 2 * m * A ω) P := hint_A2.sub hint_2mA
  have hexp : (fun ω ↦ (A ω - m) ^ 2) =
      fun ω ↦ (A ω ^ 2 - 2 * m * A ω) + m ^ 2 := by ext ω; ring
  have hint_num : ∫ ω, (A ω - m) ^ 2 ∂P = w * ((∏ j : Fin 3, (1 + (δ j) ^ 2)) - 1) := by
    rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub hint_A2 hint_2mA, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    dsimp [A, m, w]
    rw [integral_halfAmplitude_separable_sq δ hIndep hUnif βh,
      integral_halfAmplitude_separable δ hIndep hUnif βh, mul_assoc 2, ← sq,
      Real.sq_sqrt hw_pos.le]
    ring
  change (∫ ω, (A ω - m) ^ 2 ∂P) / w = _
  rw [hint_num, mul_div_cancel_left₀ _ hw_pos.ne']

/-- Strict positivity `0 < (∏_{j=1}³ (1 + δ_j²)) - 1` of the squared dispersion hyperparameter
`δ_s²` when `0 < δ_j` (`\label{example:1}`-(v)). -/
theorem prod_one_add_sq_sub_one_pos {δ : Fin 3 → ℝ} (hδ : ∀ j : Fin 3, 0 < δ j) :
    0 < (∏ j : Fin 3, (1 + (δ j) ^ 2)) - 1 := by
  have h0 : 0 < (δ 0) ^ 2 := sq_pos_of_pos (hδ 0)
  have h1 : 0 < (δ 1) ^ 2 := sq_pos_of_pos (hδ 1)
  have h2 : 0 < (δ 2) ^ 2 := sq_pos_of_pos (hδ 2)
  rw [Fin.prod_univ_three, show (1 + δ 0 ^ 2) * (1 + δ 1 ^ 2) * (1 + δ 2 ^ 2) - 1 =
    δ 0 ^ 2 + δ 1 ^ 2 + δ 2 ^ 2 + δ 0 ^ 2 * δ 1 ^ 2 + δ 0 ^ 2 * δ 2 ^ 2 +
      δ 1 ^ 2 * δ 2 ^ 2 + δ 0 ^ 2 * δ 1 ^ 2 * δ 2 ^ 2 by ring]
  positivity

/-! ### 6. Separable Discretized Dimensionless Spectral Weights (Example 1(vi)) -/

/-- One-dimensional normalized spectral weight factor
`χ̃_{j, β_j}^Δ([y]) = a_{j, β_j}([y])² (∑_{β' ∈ ℬ} a_{β'}([y])²)^{-1/3}`. -/
def separablePerturbedWeight1D {νh : ℕ} (δ : Fin 3 → ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (b : Fin (2 * νh)) : ℝ :=
  separableFullAmplitude1D (δ j) y j b ^ 2 *
    (∑ β' : SpectralGrid νh,
      fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2) ^ (-(1 / 3 : ℝ))

theorem separablePerturbedWeight1D_def {νh : ℕ} (δ : Fin 3 → ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (j : Fin 3) (b : Fin (2 * νh)) :
    separablePerturbedWeight1D δ y j b =
      separableFullAmplitude1D (δ j) y j b ^ 2 *
        (∑ β' : SpectralGrid νh,
          fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2) ^
          (-(1 / 3 : ℝ)) := by
  unfold separablePerturbedWeight1D; rfl

/-- Separable weight factorization
`χ̃_β^Δ([y]) = ∏_{j=1}³ (a_{j, β_j}([y])² (∑_{β' ∈ ℬ} a_{β'}([y])²)^{-1/3})` whenever the
denominator sum is strictly positive (`\label{example:1}`-(vi)). -/
theorem perturbedSampleWeight_separable {νh : ℕ} (δ : Fin 3 → ℝ) (y : Matrix (Fin 3) (Fin νh) ℝ)
    (β : SpectralGrid νh)
    (hpos : 0 < ∑ β' : SpectralGrid νh,
      fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2) :
    perturbedSampleWeight unitTriangularDensity (separableModFactor δ) y β =
      ∏ j : Fin 3,
        (separableFullAmplitude1D (δ j) y j (β j) ^ 2 *
          (∑ β' : SpectralGrid νh,
            fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2) ^
            (-(1 / 3 : ℝ))) := by
  let S : ℝ :=
    ∑ β' : SpectralGrid νh, fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2
  have hS_pos : 0 < S := hpos
  have hrpow : (S ^ (-(1 / 3 : ℝ))) ^ 3 = S⁻¹ := by
    rw [← Real.rpow_natCast (S ^ (-(1 / 3 : ℝ))) 3,
      ← Real.rpow_mul hS_pos.le (-(1 / 3 : ℝ)) (3 : ℕ),
      show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [perturbedSampleWeight_def, fullAmplitude_separable, ← Finset.prod_pow]
  change (∏ j : Fin 3, separableFullAmplitude1D (δ j) y j (β j) ^ 2) * S⁻¹ =
    ∏ j : Fin 3, (separableFullAmplitude1D (δ j) y j (β j) ^ 2 * S ^ (-(1 / 3 : ℝ)))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrpow]

/-- Named 1D factor representation `χ̃_β^Δ([y]) = ∏_{j=1}³ χ̃_{j, β_j}^Δ([y])` when the
denominator sum is positive. -/
theorem perturbedSampleWeight_separable_eq_prod_1D {νh : ℕ} (δ : Fin 3 → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh)
    (hpos : 0 < ∑ β' : SpectralGrid νh,
      fullAmplitude unitTriangularDensity (separableModFactor δ) y β' ^ 2) :
    perturbedSampleWeight unitTriangularDensity (separableModFactor δ) y β =
      ∏ j : Fin 3, separablePerturbedWeight1D δ y j (β j) := by
  rw [perturbedSampleWeight_separable δ y β hpos]
  exact Finset.prod_congr rfl fun j _ ↦ (separablePerturbedWeight1D_def δ y j (β j)).symm

/-- Unconditional separable weight factorization on `𝒞_y` for `0 < ν̂_s` and `|δ_j| < 1 / √3`. -/
theorem perturbedSampleWeight_separable_of_abs_lt {νh : ℕ} (hνh : 0 < νh) {δ : Fin 3 → ℝ}
    (hδ : ∀ j : Fin 3, |δ j| < 1 / √3) {y : Matrix (Fin 3) (Fin νh) ℝ}
    (hy : y ∈ paramSpaceY νh) (β : SpectralGrid νh) :
    perturbedSampleWeight unitTriangularDensity (separableModFactor δ) y β =
      ∏ j : Fin 3, separablePerturbedWeight1D δ y j (β j) :=
  perturbedSampleWeight_separable_eq_prod_1D δ y β (sum_fullAmplitude_separable_sq_pos hνh hδ hy)

end Papers.arxiv_2106_07706

end
