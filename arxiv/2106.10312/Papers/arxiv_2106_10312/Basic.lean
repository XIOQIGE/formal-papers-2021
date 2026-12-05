module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.CumulativePast.Basic
public import PaperLib.Probability.ConvexOrder.Decreasing
public import PaperLib.Statistics.Survival.Orderings

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Weighted Fractional Generalized Cumulative Past Entropy: Core Definitions and Basic Properties

Core definitions, stochastic-order preliminaries (Definition 1.1), nonnegativity, degeneracy,
nonadditivity (Eq. 2.2), fractional-order limits (Eqs. 2.3--2.4), symmetry identities
(Eqs. 2.5--2.6), weighted cumulative past entropy generating function `G_β(K)`, affine
transformation laws (Proposition 2.1, Eqs. 2.7--2.8), expectation representation via the mean
remaining past score (Proposition 2.2, Eqs. 2.12--2.13), normalized WFGCPE limits (Eq. 2.16), and
dynamic past-lifetime WFGCPE (Section 4, Eq. 4.1) for *Weighted Fractional Generalized Cumulative
Past Entropy* (`arXiv:2106.10312v2`).

## Main declarations

- `Papers.arxiv_2106_10312.stochOrderLe`, `Papers.arxiv_2106_10312.hazardRateLe`,
  `Papers.arxiv_2106_10312.dispersiveLe`, `Papers.arxiv_2106_10312.decreasingConvexOrder`:
  stochastic orders from Definition 1.1.
- `Papers.arxiv_2106_10312.wfCumPastEntropy`, `Papers.arxiv_2106_10312.fracCumPastEntropy`,
  `Papers.arxiv_2106_10312.weightedCumPastEntropy`, `Papers.arxiv_2106_10312.wfCumResEntropy`,
  `Papers.arxiv_2106_10312.wfCumPastEntropyGenFun`,
  `Papers.arxiv_2106_10312.normWfCumPastEntropy`,
  `Papers.arxiv_2106_10312.meanRemainingPastScore`,
  `Papers.arxiv_2106_10312.dynamicWfCumPastEntropy`:
  WFGCPE and companion information measures (Eqs. 1.5, 2.1, 2.6, 2.13--2.15, 4.1, and `G_β(K)`).
- `Papers.arxiv_2106_10312.wfCumPastEntropy_nonneg`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_dirac`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_nonadditive`,
  `Papers.arxiv_2106_10312.tendsto_wfCumPastEntropy_nhdsGT_zero_finite`,
  `Papers.arxiv_2106_10312.tendsto_wfCumPastEntropy_nhdsGT_zero_linear_finite`,
  `Papers.arxiv_2106_10312.tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div`,
  `Papers.arxiv_2106_10312.tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_infinite`,
  `Papers.arxiv_2106_10312.tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_symm_eq`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_symm_linear_eq`,
  `Papers.arxiv_2106_10312.hasDerivAt_wfCumPastEntropyGenFun_one`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_affine`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_linear`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_finite`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_linear_finite`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample`,
  `Papers.arxiv_2106_10312.wfCumPastEntropy_eq_expectation_score`,
  `Papers.arxiv_2106_10312.dynamicWfCumPastEntropy_eq_cond`:
  Section 2 and Section 4 structural theorems.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`):
- Definition 1.1 (`manuscript.tex:108-116`): `stochOrderLe`, `hazardRateLe`, `dispersiveLe`,
  `decreasingConvexOrder`.
- Eq. (2.1) & basic properties (`manuscript.tex:127-164`): `wfCumPastEntropy`,
  `wfCumPastEntropy_nonneg`, `wfCumPastEntropy_dirac`, `wfCumPastEntropy_nonadditive`,
  `tendsto_wfCumPastEntropy_nhdsGT_zero_finite`,
  `tendsto_wfCumPastEntropy_nhdsGT_zero_linear_finite`,
  `tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div`,
  `tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_infinite`,
  `tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample`.
- Eqs. (2.5)--(2.6) (`manuscript.tex:179-186`): `wfCumPastEntropy_symm_eq`,
  `wfCumPastEntropy_symm_linear_eq`.
- Weighted cumulative past entropy generating function `G_β(K)` (`manuscript.tex:194-200`):
  `wfCumPastEntropyGenFun`, `hasDerivAt_wfCumPastEntropyGenFun_one`.
- Proposition 2.1 (`manuscript.tex:212-220`) & Eq. (2.8)
  (`manuscript.tex:244-248`): `wfCumPastEntropy_affine`, `wfCumPastEntropy_affine_linear`,
  `wfCumPastEntropy_affine_finite`, `wfCumPastEntropy_affine_linear_finite`,
  `wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample`.
- Proposition 2.2 (`manuscript.tex:260-278`):
  `meanRemainingPastScore`, `wfCumPastEntropy_eq_expectation_score`.
- Eqs. (2.14)--(2.16) (`manuscript.tex:283-293`): `weightedCumPastEntropy`,
  `normWfCumPastEntropy`, `tendsto_normWfCumPastEntropy_nhdsGT_zero`,
  `tendsto_normWfCumPastEntropy_one`.
- Section 4 Eq. (4.1) (`manuscript.tex:760-764`): `dynamicWfCumPastEntropy`,
  `dynamicWfCumPastEntropy_eq_cond`.

## Formalization notes

- **Section 2 `γ → 0⁺, s = +∞` (`manuscript.tex:148,160`)**: general `ψ ≥ 0` does not always
  diverge to `+∞` unless `∫₀^∞ ψ(x) K(x) dx = ∞`
  (`tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div`); for `X ~ Exp(1)` and `ψ(x) = exp(-x)`,
  the limit is `1 / 2` (`tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample`).
- **Proposition 2.1 & Eq. (2.8) (`manuscript.tex:215,246`)**: holding a finite upper horizon `s`
  fixed fails when `b > 0` or `a ≠ 1`
  (`wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample`); the identities hold on `(0, ∞)`
  (`s = ⊤`) or on the transformed horizon `a * s + b`
  (`wfCumPastEntropy_affine_finite`, `wfCumPastEntropy_affine_linear_finite`).
See `Papers/arxiv_2106_10312/README.md` (`## Formalization Notes`) for all formalization notes.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Stochastic Order Preliminaries (Definition 1.1) -/

/-- Usual stochastic order `X₁ ≤_st X₂`, i.e., `K₂(x) ≤ K₁(x)` for all `x ∈ ℝ`
(Definition 1.1(i)). -/
def stochOrderLe (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.StochOrderLe μ ν

/-- Unfolding lemma for `stochOrderLe`. -/
lemma stochOrderLe_def (μ ν : Measure ℝ) :
    stochOrderLe μ ν ↔ ∀ x : ℝ, cdf ν x ≤ cdf μ x :=
  ProbabilityTheory.stochOrderLe_iff_cdf_le

/-- Hazard rate order `X₁ ≤_hr X₂`, i.e., `S₂(x) / S₁(x)` is nondecreasing on `{x ≥ 0 | S₁(x) > 0}`
(Definition 1.1(ii)). -/
def hazardRateLe (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.HazardRateLe μ ν

/-- Unfolding lemma for `hazardRateLe`. -/
lemma hazardRateLe_def (μ ν : Measure ℝ) :
    hazardRateLe μ ν ↔ ProbabilityTheory.HazardRateLe μ ν := Iff.rfl

/-- Dispersive order `X₁ ≤_disp X₂`, i.e., `K₁⁻¹(v) - K₁⁻¹(u) ≤ K₂⁻¹(v) - K₂⁻¹(u)` for all
`0 < u < v < 1` (Definition 1.1(iii)). -/
def dispersiveLe (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.DispersiveLe μ ν

/-- Unfolding lemma for `dispersiveLe`. -/
lemma dispersiveLe_def (μ ν : Measure ℝ) :
    dispersiveLe μ ν ↔
      ∀ ⦃u v : ℝ⦄, 0 < u → u < v → v < 1 →
        μ.quantile v - μ.quantile u ≤ ν.quantile v - ν.quantile u :=
  ProbabilityTheory.dispersiveLe_iff

/-- Decreasing convex order `X₁ ≤_dcx X₂`, i.e., `E[τ(X₁)] ≤ E[τ(X₂)]` for all nonincreasing
convex real-valued functions `τ` with finite expectations (Definition 1.1(iv)). -/
def decreasingConvexOrder (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.IsDecreasingConvexOrder μ ν

/-- Unfolding lemma for `decreasingConvexOrder`. -/
lemma decreasingConvexOrder_def (μ ν : Measure ℝ) :
    decreasingConvexOrder μ ν ↔ ProbabilityTheory.IsDecreasingConvexOrder μ ν := Iff.rfl

/-! ### 2. Core Definitions (Eqs. 1.5, 2.1, 2.6, 2.13--2.15, 4.1) -/

/-- Weighted fractional generalized cumulative past entropy `CPE_γ^ψ(X)` on `(0, s)` (Eq. 2.1). -/
def wfCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  InformationTheory.weightedFracCumPastEntropy μ ψ γ s

/-- Unfolding lemma for `wfCumPastEntropy`. -/
lemma wfCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    wfCumPastEntropy μ ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ :=
  InformationTheory.weightedFracCumPastEntropy_def μ ψ γ s

/-- Fractional generalized cumulative past entropy `CPE_γ(X)` (Eq. 1.5, case `ψ ≡ 1`). -/
def fracCumPastEntropy (μ : Measure ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  InformationTheory.cumPastEntropy μ γ s

/-- Unfolding lemma for `fracCumPastEntropy`. -/
lemma fracCumPastEntropy_def (μ : Measure ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    fracCumPastEntropy μ γ s = wfCumPastEntropy μ (fun _ ↦ 1) γ s :=
  InformationTheory.cumPastEntropy_def μ γ s

/-- Weighted cumulative past entropy `CPE^ψ(X)` (Eq. 2.14, case `γ = 1`). -/
def weightedCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) : ℝ :=
  InformationTheory.weightedCumPastEntropy μ ψ s

/-- Unfolding lemma for `weightedCumPastEntropy`. -/
lemma weightedCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) :
    weightedCumPastEntropy μ ψ s = wfCumPastEntropy μ ψ 1 s :=
  InformationTheory.weightedCumPastEntropy_def μ ψ s

/-- Weighted fractional generalized cumulative residual entropy `CRE_γ^ψ(X)` (Eq. 2.6). -/
def wfCumResEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  InformationTheory.weightedFracCumResEntropy μ ψ γ s

/-- Unfolding lemma for `wfCumResEntropy`. -/
lemma wfCumResEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    wfCumResEntropy μ ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s,
          ψ x * ProbabilityTheory.survivalFun μ x *
            (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ :=
  InformationTheory.weightedFracCumResEntropy_def μ ψ γ s

/-- Weighted cumulative past entropy generating function `G_β(K)` (`manuscript.tex:194-200`). -/
def wfCumPastEntropyGenFun (μ : Measure ℝ) (ψ : ℝ → ℝ) (s : ℝ≥0∞) (β : ℝ) : ℝ :=
  ∫ x in supportInterval s, ψ x * (cdf μ x) ^ β

/-- Normalized weighted fractional generalized cumulative past entropy `NCPE_γ^ψ(X)` (Eq. 2.15). -/
def normWfCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) : ℝ :=
  InformationTheory.normWeightedFracCumPastEntropy μ ψ γ s

/-- Unfolding lemma for `normWfCumPastEntropy`. -/
lemma normWfCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) :
    normWfCumPastEntropy μ ψ γ s =
      wfCumPastEntropy μ ψ γ s / (weightedCumPastEntropy μ ψ s) ^ γ :=
  InformationTheory.normWeightedFracCumPastEntropy_def μ ψ γ s

/-- Mean remaining past score `τ_γ^ψ(u)` (Eq. 2.13). -/
def meanRemainingPastScore (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) (u : ℝ) : ℝ :=
  InformationTheory.meanRemainingPastScore μ ψ γ s u

/-- Unfolding lemma for `meanRemainingPastScore`. -/
lemma meanRemainingPastScore_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (s : ℝ≥0∞) (u : ℝ) :
    meanRemainingPastScore μ ψ γ s u =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s ∩ Set.Ioi u, ψ x * (-Real.log (cdf μ x)) ^ γ :=
  InformationTheory.meanRemainingPastScore_def μ ψ γ s u

/-- Dynamic weighted fractional generalized cumulative past entropy `CPE_γ^ψ(X; t)`
(Section 4, Eq. 4.1). -/
def dynamicWfCumPastEntropy (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (t : ℝ) : ℝ :=
  InformationTheory.dynamicWeightedFracCumPastEntropy μ ψ γ t

/-- Unfolding lemma for `dynamicWfCumPastEntropy`. -/
lemma dynamicWfCumPastEntropy_def (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (t : ℝ) :
    dynamicWfCumPastEntropy μ ψ γ t =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) t,
          ψ x * (cdf μ x / cdf μ t) * (-Real.log (cdf μ x / cdf μ t)) ^ γ :=
  InformationTheory.dynamicWeightedFracCumPastEntropy_def μ ψ γ t

/-! ### 3. Basic Properties, Nonadditivity, Limits, Symmetry, and Affine Laws -/

/-- Nonnegativity of WFGCPE for `γ > 0` and nonnegative weight `ψ` on `(0, s)` (Section 2). -/
theorem wfCumPastEntropy_nonneg {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : 0 < γ) (hψ : ∀ x ∈ supportInterval s, 0 ≤ ψ x) :
    0 ≤ wfCumPastEntropy μ ψ γ s :=
  InformationTheory.weightedFracCumPastEntropy_nonneg (by linarith) hψ

/-- Degeneracy: WFGCPE vanishes identically for any point mass `Measure.dirac c` (`γ > 0`). -/
theorem wfCumPastEntropy_dirac (c : ℝ) (ψ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ≥0∞) :
    wfCumPastEntropy (Measure.dirac c) ψ γ s = 0 :=
  InformationTheory.weightedFracCumPastEntropy_dirac c ψ hγ s

private lemma uniform01_wfCumPastEntropy_one :
    weightedFracCumPastEntropy (TauCeti.Probability.uniformMeasure 0 1) (fun _ ↦ 1) 1 ⊤ =
      1 / 4 := by
  set μ := TauCeti.Probability.uniformMeasure 0 1
  rw [weightedFracCumPastEntropy_def, supportInterval_top]
  have hgam : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    norm_num [show (1 : ℝ) + 1 = 2 by norm_num]
  rw [hgam, one_mul]
  have hset : ∫ x in Set.Ioi (0 : ℝ), (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) =
      ∫ x in Set.Ioo (0 : ℝ) 1, x * (-Real.log x) := by
    have hae : (Set.Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) =ᵐ[volume]
        (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x * (-Real.log x)) := by
      filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hx1
      by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx01.1, Set.indicator_of_mem hx01]
        have hcdfx : cdf μ x = x := by
          rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
          split_ifs <;> linarith [hx01.1, hx01.2]
        simp [hcdfx]
      · rw [Set.indicator_of_notMem hx01]
        by_cases hx0 : 0 < x
        · have h1x : 1 < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hx01 ⟨hx0, h⟩) (Ne.symm hx1)
          have hcdf1 : cdf μ x = 1 := by
            rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
            split_ifs <;> linarith
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx0)]
          simp [hcdf1]
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx0)]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae hae
  have hderiv_all : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2) * Real.log t + t ^ 2 / 4) (x * (-Real.log x)) x := by
    intro x _
    by_cases hx0 : x = 0
    · have hlim : Tendsto (fun t : ℝ ↦ (-(t ^ 2 / 2) * Real.log t + t ^ 2 / 4 - 0) / (t - 0))
          (𝓝[≠] 0) (𝓝 0) := by
        have hsub : (fun t : ℝ ↦ (-(t ^ 2 / 2) * Real.log t + t ^ 2 / 4 - 0) / (t - 0)) =ᶠ[𝓝[≠] 0]
            (fun t : ℝ ↦ -(t * Real.log t) / 2 + t / 4) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          field_simp [ht]; ring
        rw [tendsto_congr' hsub]
        have h0 : Tendsto (fun t : ℝ ↦ -(t * Real.log t) / 2 + t / 4) (𝓝 0) (𝓝 0) := by
          convert ((Continuous.tendsto Real.continuous_mul_log 0).neg.div_const 2).add
            ((continuous_id.tendsto 0).div_const 4) using 2
          all_goals simp [id]
        exact h0.mono_left nhdsWithin_le_nhds
      rw [hx0, hasDerivAt_iff_tendsto_slope]
      convert hlim using 1
      · ext t; simp [slope_def_field]
      · simp
    · have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
        convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; simp [two_mul]
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (x / 2) x := by
        convert (hasDerivAt_pow 2 x).div_const 4 using 1; simp [two_mul]; ring
      convert (hd1.mul hd_log).add hd2 using 1
      field_simp [hx0]; ring
  have hint_neg_mul : IntervalIntegrable (fun x : ℝ ↦ x * (-Real.log x)) volume 0 1 :=
    ((Continuous.neg Real.continuous_mul_log).congr
      (fun x ↦ by simp [mul_neg])).intervalIntegrable 0 1
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all hint_neg_mul]
  norm_num

/-- Nonadditivity of WFGCPE (Eq. 2.2): there exist independent random variables `X` and `Y`
such that `CPE_1^x(X + Y) ≠ CPE_1^x(X) + CPE_1^x(Y)`. Specifically, for `X ~ Unif(0, 1)` and
`Y = 1` a.s. with `ψ(x) = x`, `γ = 1`, `s = ⊤`, one has `CPE_1^x(Y) = 0`, while
`CPE_1^x(X + 1) = CPE_1^x(X) + CPE_1^1(X) = CPE_1^x(X) + 1/4 ≠ CPE_1^x(X) + 0`. -/
theorem wfCumPastEntropy_nonadditive :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ),
      IndepFun X Y P ∧
      wfCumPastEntropy (P.map (X + Y)) (fun x ↦ x) 1 ⊤ ≠
        wfCumPastEntropy (P.map X) (fun x ↦ x) 1 ⊤ +
          wfCumPastEntropy (P.map Y) (fun x ↦ x) 1 ⊤ := by
  set μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hind : IndepFun id (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    rw [ProbabilityTheory.IndepFun_iff]
    rintro _ _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩
    by_cases h1 : (1 : ℝ) ∈ t
    · have hpre : ((fun _ : ℝ ↦ (1 : ℝ)) ⁻¹' t) = Set.univ :=
        Set.ext fun _ ↦ iff_of_true h1 trivial
      rw [hpre, Set.inter_univ, measure_univ, mul_one]
    · have hpre : ((fun _ : ℝ ↦ (1 : ℝ)) ⁻¹' t) = ∅ :=
        Set.ext fun _ ↦ iff_of_false h1 id
      rw [hpre, Set.inter_empty, measure_empty, mul_zero]
  refine ⟨ℝ, inferInstance, μ, inferInstance,
    id, fun _ ↦ (1 : ℝ), hind, ?_⟩
  have hμ0 : μ (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr hx.2.1.le hx.1
    simp [hemp]
  have hmap_id : μ.map id = μ := Measure.map_id
  have hmap_const : μ.map (fun _ : ℝ ↦ (1 : ℝ)) = Measure.dirac 1 := by
    simp [Measure.map_const]
  have hmap_add : μ.map (id + fun _ : ℝ ↦ (1 : ℝ)) = μ.map (fun x ↦ 1 * x + 1) := by
    congr 1; ext x; simp
  rw [hmap_id, hmap_const, hmap_add, wfCumPastEntropy_dirac 1 _ one_pos ⊤, add_zero]
  have haff := InformationTheory.weightedFracCumPastEntropy_map_affine hμ0 (fun x ↦ x) 1
    one_pos zero_le_one
  simp only [one_mul, wfCumPastEntropy] at haff ⊢
  rw [haff]
  have hsplit : weightedFracCumPastEntropy μ (fun x ↦ x + 1) 1 ⊤ =
      weightedFracCumPastEntropy μ (fun x ↦ x) 1 ⊤ +
        weightedFracCumPastEntropy μ (fun _ ↦ 1) 1 ⊤ := by
    simp only [weightedFracCumPastEntropy_def, supportInterval_top]
    have hint1 : IntegrableOn (fun x : ℝ ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))
        (Set.Ioi 0) := by
      have hae : (Set.Ioi (0 : ℝ)).indicator
          (fun x : ℝ ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) =ᵐ[volume]
          (Set.Ioo 0 1).indicator
            (fun x : ℝ ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) := by
        filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hx1
        by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx01.1, Set.indicator_of_mem hx01]
        · rw [Set.indicator_of_notMem hx01]
          by_cases hx0 : 0 < x
          · have h1x : 1 < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hx01 ⟨hx0, h⟩) (Ne.symm hx1)
            have hcdf1 : cdf μ x = 1 := by
              rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
              split_ifs <;> linarith
            rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx0)]
            simp [hcdf1]
          · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx0)]
      have hint_oo : IntegrableOn (fun x : ℝ ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))
          (Set.Ioo 0 1) := by
        refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
          (((continuous_id.measurable.mul (monotone_cdf μ).measurable).mul
            (((monotone_cdf μ).measurable.log.neg).pow_const 1)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hbd := InformationTheory.mul_neg_log_rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x)
          zero_le_one le_rfl
        have hnn : 0 ≤ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) :=
          mul_nonneg (mul_nonneg hx.1.le (cdf_nonneg μ x))
            (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) 1)
        have hmul_le : x * cdf μ x ≤ 1 * cdf μ x :=
          mul_le_mul_of_nonneg_right hx.2.le (cdf_nonneg μ x)
        rw [Real.norm_of_nonneg hnn]
        calc x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)
            ≤ (1 * cdf μ x) * (-Real.log (cdf μ x)) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_right hmul_le
                (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) 1)
          _ = cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) := by ring
          _ ≤ 1 := hbd
      rw [← integrable_indicator_iff measurableSet_Ioi]
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr hint_oo).congr hae.symm
    have hint2 : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))
        (Set.Ioi 0) := by
      have hae : (Set.Ioi (0 : ℝ)).indicator
          (fun x : ℝ ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) =ᵐ[volume]
          (Set.Ioo 0 1).indicator
            (fun x : ℝ ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) := by
        filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hx1
        by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx01.1, Set.indicator_of_mem hx01]
        · rw [Set.indicator_of_notMem hx01]
          by_cases hx0 : 0 < x
          · have h1x : 1 < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hx01 ⟨hx0, h⟩) (Ne.symm hx1)
            have hcdf1 : cdf μ x = 1 := by
              rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
              split_ifs <;> linarith
            rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx0)]
            simp [hcdf1]
          · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx0)]
      have hint_oo : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ))
          (Set.Ioo 0 1) := by
        refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
          (((continuous_const.measurable.mul (monotone_cdf μ).measurable).mul
            (((monotone_cdf μ).measurable.log.neg).pow_const 1)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
        have hbd := InformationTheory.mul_neg_log_rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x)
          zero_le_one le_rfl
        have hnn : 0 ≤ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) :=
          mul_nonneg (mul_nonneg zero_le_one (cdf_nonneg μ x))
            (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) 1)
        rw [Real.norm_of_nonneg hnn]
        simpa [one_mul] using hbd
      rw [← integrable_indicator_iff measurableSet_Ioi]
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr hint_oo).congr hae.symm
    have hfun : (fun x : ℝ ↦ (x + 1) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ)) =
        fun x : ℝ ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) +
          (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) := by
      ext x; ring
    rw [hfun, integral_add hint1 hint2, mul_add]
  rw [hsplit]
  intro heq
  have hzero : weightedFracCumPastEntropy μ (fun _ ↦ 1) 1 ⊤ = 0 := by linarith
  have hpos : 0 < weightedFracCumPastEntropy μ (fun _ ↦ 1) 1 ⊤ := by
    rw [uniform01_wfCumPastEntropy_one]; norm_num
  exact hpos.ne' hzero

/-- Limit as `γ → 0⁺` for bounded support `(0, s)` (`0 < s < ∞`, Eq. 2.3):
`lim_{γ → 0⁺} CPE_γ^ψ(X) = Ψ(s) - E[Ψ(X)]` where `Ψ' = ψ`. -/
theorem tendsto_wfCumPastEntropy_nhdsGT_zero_finite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ψ Ψ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hμ0 : μ (Set.Iio 0) = 0) (hμs : μ (Set.Ioi s) = 0)
    (hs_supp : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ x < 1)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) s, HasDerivAt Ψ (ψ x) x)
    (hψ : IntegrableOn ψ (Set.Ioo 0 s)) :
    Tendsto (fun γ : ℝ ↦ wfCumPastEntropy μ ψ γ (ENNReal.ofReal s))
      (𝓝[>] 0) (𝓝 (Ψ s - ∫ x, Ψ x ∂μ)) := by
  have h1 := InformationTheory.tendsto_weightedFracCumPastEntropy_nhdsGT_zero_of_finite
    hs hs_supp hψ
  have h2 := InformationTheory.setIntegral_mul_cdf_Ioo_eq_sub_integral hμ0 hμs hderiv hψ
  simpa only [wfCumPastEntropy, h2] using h1

/-- Linear-weight specialization `ψ(x) = x` of the `γ → 0⁺` limit on `(0, s)` (Eq. 2.4):
`lim_{γ → 0⁺} CPE_γ^x(X) = (s² - E[X²]) / 2`. -/
theorem tendsto_wfCumPastEntropy_nhdsGT_zero_linear_finite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (hμ0 : μ (Set.Iio 0) = 0) (hμs : μ (Set.Ioi s) = 0)
    (hs_supp : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ x < 1) :
    Tendsto (fun γ : ℝ ↦ wfCumPastEntropy μ (fun x ↦ x) γ (ENNReal.ofReal s))
      (𝓝[>] 0) (𝓝 ((s ^ 2 - ∫ x, x ^ 2 ∂μ) / 2)) := by
  have hlim := tendsto_wfCumPastEntropy_nhdsGT_zero_finite (Ψ := fun x ↦ x ^ 2 / 2)
    hs hμ0 hμs hs_supp
    (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; simp [two_mul])
    (continuousOn_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  rw [show (fun x : ℝ ↦ x) = id from rfl]
  convert hlim using 3
  rw [integral_div]
  ring

/-- Infinite-horizon divergence criterion as `γ → 0⁺` for a general measurable weight `ψ`
(repaired `manuscript.tex:148,160`): when `cdf μ x < 1` a.e. on `(0, ∞)` and
`∫⁻ x in Set.Ioi 0, ENNReal.ofReal (ψ x * cdf μ x) = ⊤`, the lower Lebesgue integral of
WFGCPE diverges to `⊤`. -/
theorem tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div {μ : Measure ℝ} {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hcdf_lt : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), cdf μ x < 1)
    (hdiv : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (ψ x * cdf μ x) = ⊤) :
    Tendsto (fun γ : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (γ + 1))⁻¹ * ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
      (𝓝[>] 0) (𝓝 ⊤) :=
  InformationTheory.tendsto_lintegral_weightedFracCumPastEntropy_nhdsGT_zero
    hψ_meas hcdf_lt hdiv

/-- Infinite-horizon divergence as `γ → 0⁺` for linear weight `ψ(x) = x` (Eq. 2.4):
for any nonnegative probability measure with `K(x) < 1` for all `x > 0`, the lower Lebesgue
integral of WFGCPE diverges to `+∞` as `γ → 0⁺`. -/
theorem tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_infinite {μ : Measure ℝ}
    (hcdf_lt : ∀ x > 0, cdf μ x < 1) :
    Tendsto (fun γ : ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (γ + 1))⁻¹ * x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
      (𝓝[>] 0) (𝓝 ⊤) :=
  InformationTheory.tendsto_lintegral_id_mul_cdf_nhdsGT_zero hcdf_lt

/-- Formalization note counterexample for the general-weight `γ → 0⁺, s = +∞` claim
(`manuscript.tex:148,160`): for `X ~ Exp(1)` (`μ = expMeasure 1`) and strictly positive weight
`ψ(x) = exp(-x)`, `lim_{γ → 0⁺} CPE_γ^ψ(X) = 1 / 2 < ∞`, refuting unconditional `+∞`
divergence. -/
theorem tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample :
    let μ := ProbabilityTheory.expMeasure (1 : ℝ)
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    IsProbabilityMeasure μ ∧ (∀ x : ℝ, 0 < ψ x) ∧
      Tendsto (fun γ : ℝ ↦ wfCumPastEntropy μ ψ γ ⊤) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  intro μ ψ
  have hprob : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  refine ⟨hprob, fun x ↦ Real.exp_pos (-x), ?_⟩
  simp_rw [wfCumPastEntropy_def, supportInterval_top]
  have hcdf_eq : ∀ x ∈ Set.Ioi (0 : ℝ), cdf μ x = 1 - Real.exp (-x) := fun x hx ↦ by
    dsimp only [μ]
    simp [ProbabilityTheory.cdf_expMeasure_eq one_pos x, hx.le]
  have hlim_val : ∫ x in Set.Ioi (0 : ℝ), ψ x * cdf μ x = 1 / 2 := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), ψ x * cdf μ x =
        ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Real.exp (-2 * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [hcdf_eq x hx]; dsimp only [ψ]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring_nf
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t) + Real.exp (-2 * t) / 2)
          (Real.exp (-x) - Real.exp (-2 * x)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp.fun_neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t) / 2) (-Real.exp (-2 * x)) x := by
        have h := (((hasDerivAt_id' x).const_mul (-2 : ℝ)).exp).div_const 2
        convert h using 1; simp; ring
      simpa [sub_eq_add_neg] using hd1.fun_add hd2
    have h0 : (-Real.exp (-0) + Real.exp (-2 * 0) / 2 : ℝ) = -1 / 2 := by norm_num
    have htop : Tendsto (fun t : ℝ ↦ -Real.exp (-t) + Real.exp (-2 * t) / 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 (-0)) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.neg
      have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) / 2) atTop (𝓝 (0 / 2)) := by
        simpa [neg_mul] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)).div_const
            2
      simpa using h1.add h2
    have hint_e1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hint_e2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Set.Ioi 0) := by
      refine hint_e1.mono' (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
    have hsub := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_e1.sub hint_e2) htop
    rw [hcongr, hsub, h0]; norm_num
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hgam : Tendsto (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hd : DifferentiableAt ℝ Real.Gamma (0 + 1) := Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      linarith
    have hcg : ContinuousAt (fun γ : ℝ ↦ Real.Gamma (γ + 1)) 0 :=
      hd.continuousAt.comp_of_eq (continuousAt_id.add continuousAt_const) rfl
    have hc : ContinuousAt (fun γ : ℝ ↦ (Real.Gamma (γ + 1))⁻¹) 0 := hcg.inv₀ (by simp)
    simpa [Real.Gamma_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hint_lim : Tendsto (fun γ : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (𝓝[>] 0) (𝓝 (∫ x in Set.Ioi (0 : ℝ), ψ x * cdf μ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ Real.exp (-x)) ?_ ?_ hint_exp ?_
    · exact Eventually.of_forall fun γ ↦
        (((Real.continuous_exp.comp continuous_id.neg).measurable.mul
          (monotone_cdf μ).measurable).mul
          (((monotone_cdf μ).measurable.log.neg).pow_const γ)).aestronglyMeasurable
    · refine eventually_nhdsWithin_iff.mpr (eventually_of_mem
        (Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) zero_lt_one) fun γ hγ_mem hγ_pos ↦ ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hγ0 : 0 < γ := hγ_pos
      have hγ1 : γ ≤ 1 := hγ_mem.2.le
      have hnn : 0 ≤ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (cdf_nonneg μ x))
          (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
      rw [Real.norm_of_nonneg hnn, mul_assoc]
      have hbase : cdf μ x * (-Real.log (cdf μ x)) ^ γ ≤ (γ / Real.exp 1) ^ γ :=
        InformationTheory.mul_neg_log_rpow_le_const (cdf_nonneg μ x) (cdf_le_one μ x) hγ0
      have hrpow_le1 : (γ / Real.exp 1) ^ γ ≤ 1 :=
        Real.rpow_le_one (div_nonneg hγ0.le (Real.exp_pos 1).le)
          ((div_le_one (Real.exp_pos 1)).mpr (by linarith [Real.add_one_lt_exp one_ne_zero]))
          hγ0.le
      calc ψ x * (cdf μ x * (-Real.log (cdf μ x)) ^ γ)
          ≤ ψ x * 1 := mul_le_mul_of_nonneg_left (hbase.trans hrpow_le1) (Real.exp_pos _).le
        _ = Real.exp (-x) := mul_one _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hcdf_pos : 0 < cdf μ x := by
        rw [hcdf_eq x hx, sub_pos, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hx
      have hcdf_lt1 : cdf μ x < 1 := by
        rw [hcdf_eq x hx]; linarith [Real.exp_pos (-x)]
      have hlog_pos : 0 < -Real.log (cdf μ x) := neg_pos.mpr (Real.log_neg hcdf_pos hcdf_lt1)
      have hpow : Tendsto (fun γ : ℝ ↦ (-Real.log (cdf μ x)) ^ γ) (𝓝[>] 0) (𝓝 1) := by
        have hct : ContinuousAt (fun γ : ℝ ↦ (-Real.log (cdf μ x)) ^ γ) 0 :=
          Real.continuousAt_const_rpow (a := -Real.log (cdf μ x)) hlog_pos.ne'
        simpa using hct.tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul hpow
  simpa [hlim_val] using hgam.mul hint_lim

/-- Symmetry identity on `(0, s)` (Eq. 2.5): if `K(s - x) = 1 - K(x)` for a.e. `x ∈ (0, s)`,
then `CPE_γ^ψ(X) = CRE_γ^{x ↦ ψ(s - x)}(X)`. -/
theorem wfCumPastEntropy_symm_eq {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ s : ℝ} (hs : 0 < s)
    (hsymm : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) s),
      cdf μ (s - x) = ProbabilityTheory.survivalFun μ x) :
    wfCumPastEntropy μ ψ γ (ENNReal.ofReal s) =
      wfCumResEntropy μ (fun x ↦ ψ (s - x)) γ (ENNReal.ofReal s) := by
  rw [wfCumPastEntropy_def, wfCumResEntropy_def, supportInterval_ofReal_of_pos hs]
  congr 1
  have hrefl : ∫ x in Set.Ioo (0 : ℝ) s, ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ =
      ∫ x in Set.Ioo (0 : ℝ) s, ψ (s - x) * cdf μ (s - x) * (-Real.log (cdf μ (s - x))) ^ γ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_comp_sub_left
        (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) s]
    simp
  rw [hrefl]
  exact setIntegral_congr_ae measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Ioo).mp hsymm).mono fun x hx hxmem ↦ by rw [hx hxmem])

/-- Linear-weight specialization `ψ(x) = x` of the symmetry identity (Eq. 2.6):
`CPE_γ^x(X) = s · CRE_γ(X) - CRE_γ^x(X)`. -/
theorem wfCumPastEntropy_symm_linear_eq {μ : Measure ℝ} {γ s : ℝ} (hs : 0 < s)
    (hsymm : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) s),
      cdf μ (s - x) = ProbabilityTheory.survivalFun μ x)
    (hint0 : IntegrableOn (fun x ↦ ProbabilityTheory.survivalFun μ x *
      (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ) (Set.Ioo 0 s))
    (hint1 : IntegrableOn (fun x ↦ x * ProbabilityTheory.survivalFun μ x *
      (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ) (Set.Ioo 0 s)) :
    wfCumPastEntropy μ (fun x ↦ x) γ (ENNReal.ofReal s) =
      s * wfCumResEntropy μ (fun _ ↦ 1) γ (ENNReal.ofReal s) -
        wfCumResEntropy μ (fun x ↦ x) γ (ENNReal.ofReal s) := by
  rw [wfCumPastEntropy_symm_eq hs hsymm, wfCumResEntropy_def, wfCumResEntropy_def,
    wfCumResEntropy_def, supportInterval_ofReal_of_pos hs]
  have hfun : (fun x : ℝ ↦ (s - x) * ProbabilityTheory.survivalFun μ x *
      (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ) =
      fun x : ℝ ↦ s * (ProbabilityTheory.survivalFun μ x *
        (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ) -
      x * ProbabilityTheory.survivalFun μ x *
        (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ γ := by
    ext x; ring
  have hsub_int := integral_sub (hint0.const_mul s) hint1
  rw [hfun]
  exact (congrArg ((Real.Gamma (γ + 1))⁻¹ * ·) hsub_int).trans (by rw [integral_const_mul]; ring_nf)

/-- Derivative of the weighted cumulative past entropy generating function `G_β(K)` at `β = 1`
(`manuscript.tex:198-200`): `(d/dβ) G_β(K) |_{β=1} = -CPE_1^ψ(X)`. -/
theorem hasDerivAt_wfCumPastEntropyGenFun_one {μ : Measure ℝ} {ψ : ℝ → ℝ} {s : ℝ≥0∞}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (supportInterval s)))
    {β₀ : ℝ} (hβ₀_pos : 0 < β₀) (hβ₀_lt : β₀ < 1)
    (hint₀ : IntegrableOn (fun x ↦ |ψ x| * (cdf μ x) ^ β₀) (supportInterval s))
    (hint₁ : IntegrableOn (fun x ↦ |ψ x| * (cdf μ x) ^ β₀ * |Real.log (cdf μ x)|)
      (supportInterval s)) :
    HasDerivAt (wfCumPastEntropyGenFun μ ψ s) (-wfCumPastEntropy μ ψ 1 s) 1 := by
  have hF_meas : ∀ᶠ β in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun x ↦ ψ x * (cdf μ x) ^ β)
        (volume.restrict (supportInterval s)) :=
    Eventually.of_forall fun β ↦
      hψ_meas.mul (((monotone_cdf μ).measurable.pow_const β).aestronglyMeasurable)
  have hF_int : Integrable (fun x ↦ ψ x * (cdf μ x) ^ (1 : ℝ))
      (volume.restrict (supportInterval s)) := by
    refine hint₀.mono'
      (hψ_meas.mul (((monotone_cdf μ).measurable.pow_const 1).aestronglyMeasurable)) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) 1)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (cdf_nonneg μ x) (cdf_le_one μ x) hβ₀_pos.le hβ₀_lt.le)
      (abs_nonneg (ψ x))
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ ψ x * (cdf μ x) ^ (1 : ℝ) * Real.log (cdf μ x))
      (volume.restrict (supportInterval s)) :=
    (hψ_meas.mul (((monotone_cdf μ).measurable.pow_const 1).aestronglyMeasurable)).mul
      ((monotone_cdf μ).measurable.log.aestronglyMeasurable)
  have h_bound : ∀ᵐ x ∂volume.restrict (supportInterval s), ∀ β ∈ Set.Ioi β₀,
      ‖ψ x * (cdf μ x) ^ β * Real.log (cdf μ x)‖ ≤
        |ψ x| * (cdf μ x) ^ β₀ * |Real.log (cdf μ x)| := by
    refine ae_of_all _ fun x β hβ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) β)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (cdf_nonneg μ x) (cdf_le_one μ x) hβ₀_pos.le hβ.le)
        (abs_nonneg (ψ x)))
      (abs_nonneg (Real.log (cdf μ x)))
  have h_diff : ∀ᵐ x ∂volume.restrict (supportInterval s), ∀ β ∈ Set.Ioi β₀,
      HasDerivAt (fun t ↦ ψ x * (cdf μ x) ^ t)
        (ψ x * (cdf μ x) ^ β * Real.log (cdf μ x)) β := by
    refine ae_of_all _ fun x β hβ ↦ ?_
    rcases (cdf_nonneg μ x).eq_or_lt with h0 | hpos
    · have h0' : cdf μ x = 0 := h0.symm
      have hev : (fun t ↦ ψ x * (cdf μ x) ^ t) =ᶠ[𝓝 β] (fun _ ↦ (0 : ℝ)) :=
        eventually_of_mem (Ioi_mem_nhds hβ) fun t ht ↦ by
          dsimp only
          rw [h0', Real.zero_rpow (hβ₀_pos.trans ht).ne', mul_zero]
      have hderiv0 : ψ x * (cdf μ x) ^ β * Real.log (cdf μ x) = 0 := by
        rw [h0', Real.zero_rpow (hβ₀_pos.trans hβ).ne', mul_zero, zero_mul]
      rw [hderiv0]
      exact (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq hev
    · have hderiv : ψ x * (Real.log (cdf μ x) * 1 * (cdf μ x) ^ β) =
          ψ x * (cdf μ x) ^ β * Real.log (cdf μ x) := by ring
      rw [← hderiv]
      exact (HasDerivAt.const_rpow hpos (hasDerivAt_id' β)).const_mul (ψ x)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β x ↦ ψ x * (cdf μ x) ^ β)
    (F' := fun β x ↦ ψ x * (cdf μ x) ^ β * Real.log (cdf μ x))
    (Ioi_mem_nhds hβ₀_lt) hF_meas hF_int hF'_meas h_bound hint₁ h_diff).2
  have hrhs : ∫ x in supportInterval s, ψ x * (cdf μ x) ^ (1 : ℝ) * Real.log (cdf μ x) =
      -wfCumPastEntropy μ ψ 1 s := by
    rw [wfCumPastEntropy_def]
    have hgam : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
      norm_num [show (1 : ℝ) + 1 = 2 by norm_num]
    rw [hgam, one_mul, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_supportInterval s) fun x _ ↦ ?_
    simp only [Real.rpow_one]
    ring
  rw [← hrhs]
  exact hmain

/-- Proposition 2.1 (`\label{eq2.7}`, affine transformation `Y = a X + b`, `a > 0`, `b ≥ 0`):
`CPE_γ^ψ(a X + b) = a · CPE_γ^{x ↦ ψ(a x + b)}(X)` on `(0, ∞)`. -/
theorem wfCumPastEntropy_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (ψ : ℝ → ℝ) (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    wfCumPastEntropy (μ.map fun x ↦ a * x + b) ψ γ ⊤ =
      a * wfCumPastEntropy μ (fun x ↦ ψ (a * x + b)) γ ⊤ :=
  InformationTheory.weightedFracCumPastEntropy_map_affine h0 ψ γ ha hb

/-- Linear-weight specialization `ψ(x) = x` of Proposition 2.1 (Eq. 2.8) on `(0, ∞)`:
`CPE_γ^x(a X + b) = a² CPE_γ^x(X) + a b · CPE_γ(X)`. -/
theorem wfCumPastEntropy_affine_linear {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hint1 : IntegrableOn (fun x ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioi 0))
    (hint0 : IntegrableOn (fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioi 0)) :
    wfCumPastEntropy (μ.map fun x ↦ a * x + b) (fun x ↦ x) γ ⊤ =
      a ^ 2 * wfCumPastEntropy μ (fun x ↦ x) γ ⊤ +
        a * b * fracCumPastEntropy μ γ ⊤ := by
  rw [wfCumPastEntropy_affine h0 (fun x ↦ x) γ ha hb, wfCumPastEntropy_def,
    wfCumPastEntropy_def, fracCumPastEntropy_def, wfCumPastEntropy_def, supportInterval_top]
  have hfun : (fun x : ℝ ↦ (a * x + b) * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =
      fun x : ℝ ↦ a * (x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) +
      b * ((1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ γ) := by
    ext x; ring
  have hint0' : IntegrableOn (fun x ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioi 0) :=
    hint0.congr_fun (fun x _ ↦ by ring) measurableSet_Ioi
  rw [hfun, integral_add (hint1.const_mul a) (hint0'.const_mul b), integral_const_mul,
    integral_const_mul]
  ring

private lemma cdf_map_affine_fin {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b y : ℝ) : cdf (μ.map fun x ↦ a * x + b) y = cdf μ ((y - b) / a) := by
  have hm : Measurable (fun x : ℝ ↦ a * x + b) := (measurable_const_mul a).add_const b
  let _ : IsProbabilityMeasure (μ.map fun x ↦ a * x + b) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [Measure.cdf_map μ _ hm.aemeasurable, cdf_eq_real]
  congr 2; ext x; simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h ↦ (le_div_iff₀ ha).mpr (by linarith), fun h ↦ by
    have := (le_div_iff₀ ha).mp h; linarith⟩

/-- Finite-horizon transformed Proposition 2.1 (`0 < s < ∞`, `a > 0`, `b ≥ 0`):
for a nonnegative law `μ` on `[0, ∞)`, transforming `X` by `a X + b` maps `(0, s)` onto
`(b, a s + b)` while `cdf (a X + b) = 0` on `(0, b)`, so
`CPE_γ^ψ(a X + b; a s + b) = a · CPE_γ^{x ↦ ψ(a x + b)}(X; s)`. -/
theorem wfCumPastEntropy_affine_finite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (ψ : ℝ → ℝ) (γ : ℝ) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 ≤ b) :
    wfCumPastEntropy (μ.map fun x ↦ a * x + b) ψ γ (ENNReal.ofReal (a * s + b)) =
      a * wfCumPastEntropy μ (fun x ↦ ψ (a * x + b)) γ (ENNReal.ofReal s) := by
  have hasb : 0 < a * s + b := by positivity
  rw [wfCumPastEntropy_def, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hasb,
    supportInterval_ofReal_of_pos hs, mul_left_comm]
  congr 1
  set g : ℝ → ℝ := fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ
  have hind : (Set.Ioo (0 : ℝ) (a * s + b)).indicator
      (fun y ↦ ψ y * cdf (μ.map fun x ↦ a * x + b) y *
        (-Real.log (cdf (μ.map fun x ↦ a * x + b) y)) ^ γ) =ᵐ[volume]
      fun y ↦ (Set.Ioo (0 : ℝ) s).indicator (fun x ↦ ψ (a * x + b) * g x) ((y - b) / a) := by
    filter_upwards [(Set.countable_singleton b).ae_notMem volume] with y hyb
    simp only [Set.indicator_apply, cdf_map_affine_fin ha b y]
    rcases lt_or_gt_of_ne hyb with hy_lt | hy_gt
    · have hy_div : (y - b) / a < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hy_lt) ha
      have hcdf0 : cdf μ ((y - b) / a) = 0 :=
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hy_div
      have hnmem : (y - b) / a ∉ Set.Ioo (0 : ℝ) s := fun h ↦ not_lt.mpr hy_div.le h.1
      simp [hnmem, hcdf0]
    · have hy0 : 0 < y := hb.trans_lt hy_gt
      have hy_div0 : 0 < (y - b) / a := div_pos (sub_pos.mpr hy_gt) ha
      have hlt_iff : y < a * s + b ↔ (y - b) / a < s := by
        rw [div_lt_iff₀ ha]; constructor <;> intro h <;> linarith
      by_cases hy_top : y < a * s + b
      · have hy_div_s : (y - b) / a < s := hlt_iff.mp hy_top
        simp [hy0, hy_top, hy_div0, hy_div_s, g, mul_assoc,
          show a * ((y - b) / a) + b = y by field_simp; ring]
      · have hnot : ¬ (y - b) / a < s := fun h ↦ hy_top (hlt_iff.mpr h)
        simp [hy_top, hnot]
  rw [← integral_indicator measurableSet_Ioo, integral_congr_ae hind,
    ← integral_indicator measurableSet_Ioo]
  set F : ℝ → ℝ := (Set.Ioo (0 : ℝ) s).indicator fun x ↦ ψ (a * x + b) * g x
  have hshift : ∫ y : ℝ, F ((y - b) / a) = ∫ z : ℝ, F (z / a) := by
    simpa [sub_eq_add_neg, add_comm] using
      (integral_add_right_eq_self (fun z : ℝ ↦ F (z / a)) (-b))
  have hscale : ∫ z : ℝ, F (z / a) = a * ∫ x : ℝ, F x := by
    have hinv := Measure.integral_comp_mul_left (g := fun z : ℝ ↦ F (z / a)) a
    rw [abs_inv, abs_of_pos ha, smul_eq_mul] at hinv
    have heq : ∫ x : ℝ, F (a * x / a) = ∫ x : ℝ, F x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [mul_div_cancel_left₀ _ ha.ne'])
    rw [heq] at hinv
    exact ((inv_mul_eq_iff_eq_mul₀ ha.ne').mp hinv.symm)
  rw [hshift, hscale]; congr 2; ext x; simp [F, g, mul_assoc]

/-- Linear-weight finite-horizon transformed Proposition 2.1 (`0 < s < ∞`):
`CPE_γ^x(a X + b; a s + b) = a² CPE_γ^x(X; s) + a b · CPE_γ(X; s)`. -/
theorem wfCumPastEntropy_affine_linear_finite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (γ : ℝ) {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b)
    (hint1 : IntegrableOn (fun x ↦ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s))
    (hint0 : IntegrableOn (fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s)) :
    wfCumPastEntropy (μ.map fun x ↦ a * x + b) (fun x ↦ x) γ (ENNReal.ofReal (a * s + b)) =
      a ^ 2 * wfCumPastEntropy μ (fun x ↦ x) γ (ENNReal.ofReal s) +
        a * b * fracCumPastEntropy μ γ (ENNReal.ofReal s) := by
  rw [wfCumPastEntropy_affine_finite h0 (fun x ↦ x) γ hs ha hb, wfCumPastEntropy_def,
    wfCumPastEntropy_def, fracCumPastEntropy_def, wfCumPastEntropy_def,
    supportInterval_ofReal_of_pos hs]
  have hfun : (fun x : ℝ ↦ (a * x + b) * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =
      fun x : ℝ ↦ a * (x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) +
      b * ((1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ γ) := by ext x; ring
  have hint0' : IntegrableOn (fun x ↦ (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (Set.Ioo 0 s) := hint0.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
  rw [hfun, integral_add (hint1.const_mul a) (hint0'.const_mul b), integral_const_mul,
    integral_const_mul]
  ring

/-- Formalization note counterexample for fixed finite horizon `s` in Proposition 2.1
(`manuscript.tex:215`): for `X ~ Unif(0, 1)`, `a = 1`, `b = 1`, `ψ ≡ 1`, `γ = 1`, and fixed
`s = 1`, `CPE_1^1(X + 1; 1) = 0 < 1 / 4 = 1 · CPE_1^1(X; 1)`, showing the finite-horizon claim
requires either `s = ∞` or the shifted upper bound `a s + b`. -/
theorem wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    wfCumPastEntropy (μ.map fun x ↦ 1 * x + 1) (fun _ ↦ 1) 1 (ENNReal.ofReal 1) <
      1 * wfCumPastEntropy μ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) := by
  intro μ
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hμ0 : μ (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr hx.2.1.le hx.1
    simp [hemp]
  have h_lhs : wfCumPastEntropy (μ.map fun x ↦ 1 * x + 1) (fun _ ↦ 1) 1 (ENNReal.ofReal 1) = 0 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos zero_lt_one]
    have hzero : ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) * cdf (μ.map fun y ↦ 1 * y + 1) x *
          (-Real.log (cdf (μ.map fun y ↦ 1 * y + 1) x)) ^ (1 : ℝ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hcdf : cdf (μ.map fun y ↦ 1 * y + 1) x = 0 := by
        rw [cdf_map_affine_fin one_pos 1 x]
        exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ hμ0 (by linarith [hx.2])
      rw [show (fun y : ℝ ↦ 1 * y + 1) = fun y ↦ y + 1 from funext fun y ↦ by rw [one_mul]]
        at hcdf ⊢
      rw [hcdf, mul_zero, zero_mul]
    rw [hzero, mul_zero]
  have h_rhs : wfCumPastEntropy μ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) = 1 / 4 := by
    have htop := InformationTheory.weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero
      (μ := μ) (b := 1) (by
        rw [TauCeti.Probability.uniformMeasure_apply,
          Set.disjoint_iff_inter_eq_empty.mp Set.Ioc_disjoint_Ioi_same.symm, measure_empty,
          mul_zero])
      (fun _ ↦ 1) one_ne_zero le_rfl
    rw [wfCumPastEntropy_def, ← InformationTheory.weightedFracCumPastEntropy_def, htop]
    exact uniform01_wfCumPastEntropy_one
  linarith

/-- Proposition 2.2 (`\label{prop2.2}`, Eqs. 2.12--2.13):
`CPE_γ^ψ(X) = E[τ_γ^ψ(X)]` for a nonnegative continuous random variable (`μ (Iic 0) = 0`). -/
theorem wfCumPastEntropy_eq_expectation_score {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic 0) = 0) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {s : ℝ≥0∞} (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x) {γ : ℝ} (hγ : 0 < γ)
    (hint : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s)) :
    wfCumPastEntropy μ ψ γ s = ∫ u, meanRemainingPastScore μ ψ γ s u ∂μ := by
  simp only [wfCumPastEntropy, meanRemainingPastScore]
  rw [InformationTheory.weightedFracCumPastEntropy_eq_integral_meanRemainingPastScore
    hμ0 hψ_meas hψ_nn hγ hint,
    setIntegral_congr_set (ae_eq_univ.mpr (by simpa using hμ0)), setIntegral_univ]

/-- Limit of normalized WFGCPE as `γ → 0⁺` on bounded support `(0, s)` (Eq. 2.16). -/
theorem tendsto_normWfCumPastEntropy_nhdsGT_zero {μ : Measure ℝ} {ψ : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hs_supp : ∀ x ∈ Set.Ioo (0 : ℝ) s, cdf μ x < 1)
    (hψ : IntegrableOn ψ (Set.Ioo 0 s))
    (hpos : 0 < weightedCumPastEntropy μ ψ (ENNReal.ofReal s)) :
    Tendsto (fun γ : ℝ ↦ normWfCumPastEntropy μ ψ γ (ENNReal.ofReal s))
      (𝓝[>] 0) (𝓝 (∫ x in Set.Ioo (0 : ℝ) s, ψ x * cdf μ x)) :=
  InformationTheory.tendsto_normWeightedFracCumPastEntropy_nhdsGT_zero hs hs_supp hψ hpos

/-- Limit of normalized WFGCPE as `γ → 1` (Eq. 2.16). -/
theorem tendsto_normWfCumPastEntropy_one {μ : Measure ℝ} {ψ : ℝ → ℝ} {s : ℝ≥0∞}
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (supportInterval s)))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h1 : γ₁ < 1) (h2 : 1 < γ₂)
    (hint₁ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₁)
      (supportInterval s))
    (hint₂ : IntegrableOn (fun x ↦ |ψ x| * cdf μ x * (-Real.log (cdf μ x)) ^ γ₂)
      (supportInterval s))
    (hpos : 0 < weightedCumPastEntropy μ ψ s) :
    Tendsto (fun γ : ℝ ↦ normWfCumPastEntropy μ ψ γ s) (𝓝 1) (𝓝 1) :=
  InformationTheory.tendsto_normWeightedFracCumPastEntropy_one
    hψ_meas hγ₁ h1 h2 hint₁ hint₂ hpos

/-- Dynamic WFGCPE conditional representation (Section 4, Eq. 4.1):
for `t > 0` with `K(t) > 0`, `CPE_γ^ψ(X; t) = CPE_γ^ψ(X | X ≤ t; t)`. -/
theorem dynamicWfCumPastEntropy_eq_cond {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ) (γ : ℝ) {t : ℝ} (ht : 0 < t) (hcdf : 0 < cdf μ t) :
    dynamicWfCumPastEntropy μ ψ γ t =
      wfCumPastEntropy (cond μ (Set.Iic t)) ψ γ (ENNReal.ofReal t) :=
  InformationTheory.dynamicWeightedFracCumPastEntropy_eq_weightedFracCumPastEntropy_cond
    ψ γ ht hcdf

end Papers.arxiv_2106_10312
