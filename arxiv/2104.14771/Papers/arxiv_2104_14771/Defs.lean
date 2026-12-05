module

/-
Source paper attribution (adapted work):
- Title: Bi-seasonal discrete time risk model with income rate two
- Authors: Alina Alencenovič, Andrius Grigutis
- Source: arXiv:2104.14771 (v1), https://arxiv.org/abs/2104.14771
  DOI: https://doi.org/10.1080/03610926.2022.2026962
- Copyright © 2021 Alina Alencenovič, Andrius Grigutis. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bi-Seasonal Discrete-Time Risk Model: Core Definitions and Foundational API

This module formalizes the core probability-theoretic definitions, canonical path-space law,
law-invariance principles, discrete convolution formulas, expectation-tail bridges, and support
scenario classifications for the bi-seasonal discrete-time risk model studied by Alencenovič and
Grigutis.

## Main declarations

- `Papers.arxiv_2104_14771.natPMF`, `Papers.arxiv_2104_14771.natCDF`,
  `Papers.arxiv_2104_14771.natTail`:
  probability mass function $x_u = \mathbb{P}(X = u)$, cumulative distribution function
  $X(u) = \sum_{i=0}^u x_i$, and survival tail $\overline{X}(u) = 1 - X(u)$ on `Measure ℕ`.
- `Papers.arxiv_2104_14771.natPMF_conv`, `Papers.arxiv_2104_14771.natPMF_conv_zero`,
  `Papers.arxiv_2104_14771.natPMF_conv_one`, `Papers.arxiv_2104_14771.natPMF_conv_two`,
  `Papers.arxiv_2104_14771.natPMF_conv_three`, `Papers.arxiv_2104_14771.natPMF_conv_four`,
  `Papers.arxiv_2104_14771.mul_natPMF_le_natPMF_conv`:
  discrete convolution mass formulas $s_u = \sum_{k=0}^u x_k y_{u-k}$ on `Measure ℕ`.
- `Papers.arxiv_2104_14771.lintegral_natCast_eq_tsum_Ioi`,
  `Papers.arxiv_2104_14771.integrable_natCast_iff_lintegral_lt_top`,
  `Papers.arxiv_2104_14771.integral_natCast_eq_toReal_lintegral`,
  `Papers.arxiv_2104_14771.ofReal_integral_natCast`,
  `Papers.arxiv_2104_14771.summable_natTail_iff_integrable`,
  `Papers.arxiv_2104_14771.tsum_natTail_eq_integral`,
  `Papers.arxiv_2104_14771.lintegral_natCast_conv`,
  `Papers.arxiv_2104_14771.integrable_natCast_conv_iff`,
  `Papers.arxiv_2104_14771.integral_natCast_conv`,
  `Papers.arxiv_2104_14771.lintegral_natCast_eq_four_iff_integral`,
  `Papers.arxiv_2104_14771.four_lt_lintegral_natCast_iff`,
  `Papers.arxiv_2104_14771.HasNetProfitCondition`:
  expectation, tail-sum $\sum_{u=0}^\infty \overline{X}(u) = \mathbb{E}X$, and net profit
  condition $\mathbb{E}S < 4$ APIs.
- `Papers.arxiv_2104_14771.biseasonalSurplus`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq`,
  `Papers.arxiv_2104_14771.biseasonalLaw`, `Papers.arxiv_2104_14771.canonicalClaimSeq`,
  `Papers.arxiv_2104_14771.biseasonalLaw_map_headPair_shiftTwo`,
  `Papers.arxiv_2104_14771.iIndepFun_pairSum_biseasonalLaw`:
  surplus process $W(t) = u + \kappa t - \sum_{i=1}^t Z_i$, alternating independent claim
  sequences, canonical infinite-product law on `ℕ → ℕ`, two-step shift factorization, and i.i.d.
  two-season sums.
- `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalEvent`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalEvent`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb`,
  `Papers.arxiv_2104_14771.biseasonalUltimateLimit`:
  finite-time survival probability $\varphi(u, T)$, ultimate-time survival probability
  $\varphi(u)$, running-maximum characterizations, law invariance, monotonicity, and the limit
  $\varphi(\infty) = \lim_{u \to \infty} \varphi(u)$.
- `Papers.arxiv_2104_14771.IsScenarioS1`, `Papers.arxiv_2104_14771.IsScenarioS2`,
  `Papers.arxiv_2104_14771.IsScenarioS3`, `Papers.arxiv_2104_14771.IsScenarioV1`,
  `Papers.arxiv_2104_14771.IsScenarioV2`, `Papers.arxiv_2104_14771.IsScenarioV3`,
  `Papers.arxiv_2104_14771.IsScenarioV4`:
  exhaustive and pairwise disjoint support classifications for $s_0 = s_1 = 0, s_2 > 0$ and
  $s_0 = s_1 = s_2 = 0, s_3 > 0$, with sign/vanishing identities for $s_2 - x_2 y_0$,
  $s_3 - x_3 y_0$, and $s_3 - x_3 y_0 - x_2 y_1$.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`):
- Surplus model Eq. (1) and alternating claim laws (Section 1, lines 116–123):
  `Papers.arxiv_2104_14771.biseasonalSurplus`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq`,
  `Papers.arxiv_2104_14771.biseasonalLaw`, `Papers.arxiv_2104_14771.canonicalClaimSeq`.
- Finite-time and ultimate-time survival probabilities and running maxima (Section 1,
  lines 130–135): `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalEvent`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalEvent`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalEvent_eq_sup'`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalEvent_eq_iSup_ereal`.
- Discrete PMF, CDF, tail, and convolution notation (Section 1, lines 139–142):
  `Papers.arxiv_2104_14771.natPMF`, `Papers.arxiv_2104_14771.natCDF`,
  `Papers.arxiv_2104_14771.natTail`, `Papers.arxiv_2104_14771.natPMF_conv`.
- Net profit condition $\mathbb{E}S < 4$ (Section 1, line 179):
  `Papers.arxiv_2104_14771.HasNetProfitCondition`.
- Monotonicity $\varphi(n) \le \varphi(n+1) \le 1$ and limit $\varphi(\infty)$ (Remark 1,
  Section 2 lines 295–297 and Section 3 line 504):
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_mono`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_le_one`,
  `Papers.arxiv_2104_14771.biseasonalUltimateLimit`,
  `Papers.arxiv_2104_14771.tendsto_biseasonalSurvivalProb_atTop`.
- Support scenarios `s.1`–`s.3` and `v.1`–`v.4` (Section 2, lines 378–386, 441–464):
  `Papers.arxiv_2104_14771.IsScenarioS1`–`IsScenarioS3`,
  `Papers.arxiv_2104_14771.IsScenarioV1`–`IsScenarioV4`,
  `Papers.arxiv_2104_14771.natPMF_conv_two_pos_iff_scenarios`,
  `Papers.arxiv_2104_14771.natPMF_conv_three_pos_iff_scenarios`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_14771

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Discrete PMF, CDF, and survival tail on `Measure ℕ` -/

/-- The probability mass function $x_u = \mu(\{u\})$ of a measure on `ℕ`. -/
noncomputable def natPMF (μ : Measure ℕ) (u : ℕ) : ℝ := μ.real {u}

/-- Defining formula for `natPMF`. -/
theorem natPMF_def (μ : Measure ℕ) (u : ℕ) : natPMF μ u = μ.real {u} := by rfl

/-- The cumulative distribution function $X(u) = \mu(\{0, \dots, u\})$ of a measure on `ℕ`. -/
noncomputable def natCDF (μ : Measure ℕ) (u : ℕ) : ℝ := μ.real (Set.Iic u)

/-- Defining formula for `natCDF`. -/
theorem natCDF_def (μ : Measure ℕ) (u : ℕ) : natCDF μ u = μ.real (Set.Iic u) := by rfl

/-- The discrete tail function $\overline{X}(u) = 1 - X(u)$ associated with `natCDF`. -/
noncomputable def natTail (μ : Measure ℕ) (u : ℕ) : ℝ := 1 - natCDF μ u

/-- Defining formula for `natTail`. -/
theorem natTail_def (μ : Measure ℕ) (u : ℕ) : natTail μ u = 1 - natCDF μ u := by rfl

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Point masses of `natPMF` are nonnegative. -/
theorem natPMF_nonneg (μ : Measure ℕ) (u : ℕ) : 0 ≤ natPMF μ u := measureReal_nonneg

/-- Under a probability measure on `ℕ`, every singleton mass `natPMF μ u` is at most `1`. -/
theorem natPMF_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) : natPMF μ u ≤ 1 :=
  measureReal_le_one_of_prob μ {u}

/-- For a finite measure on `ℕ`, casting `natPMF μ u` back to `ENNReal` recovers `μ {u}`. -/
@[simp, grind =] theorem ofReal_natPMF (μ : Measure ℕ) [IsFiniteMeasure μ] (u : ℕ) :
    ENNReal.ofReal (natPMF μ u) = μ {u} := ofReal_measureReal

/-- For a finite measure on `ℕ`, `natPMF μ u` is strictly positive if and only if `μ {u} ≠ 0`. -/
theorem natPMF_pos_iff_measure_ne_zero (μ : Measure ℕ) [IsFiniteMeasure μ] {u : ℕ} :
    0 < natPMF μ u ↔ μ {u} ≠ 0 := by
  rw [natPMF_def, measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, measure_lt_top μ {u}⟩⟩

/-- For a finite measure on `ℕ`, `natPMF μ u = 0` if and only if `μ {u} = 0`. -/
theorem natPMF_eq_zero_iff_measure_eq_zero (μ : Measure ℕ) [IsFiniteMeasure μ] {u : ℕ} :
    natPMF μ u = 0 ↔ μ {u} = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [natPMF_def, measureReal_def, h]⟩
  by_contra hne
  exact ((natPMF_pos_iff_measure_ne_zero μ).mpr hne).ne' h

/-- If `X : Ω → ℕ` has law `μ` under `P`, `P.real {ω | X ω = u}` equals `natPMF μ u`. -/
theorem natPMF_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {μ : Measure ℕ} (hX : HasLaw X μ P) (u : ℕ) : P.real {ω | X ω = u} = natPMF μ u := by
  have hpre : {ω | X ω = u} = X ⁻¹' {u} := rfl
  rw [natPMF_def, measureReal_def, measureReal_def, hpre,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton u), hX.map_eq]

/-- Under a probability measure on `ℕ`, the point masses `natPMF μ` sum to `1`. -/
theorem hasSum_natPMF (μ : Measure ℕ) [IsProbabilityMeasure μ] : HasSum (natPMF μ) 1 := by
  have htsum : (∑' u : ℕ, μ {u}) = 1 := by
    have h1 := lintegral_countable' (fun _ : ℕ ↦ (1 : ENNReal)) (μ := μ)
    simpa only [one_mul, lintegral_const, measure_univ] using h1.symm
  have hsum : Summable (natPMF μ) := by
    change Summable fun x ↦ (μ {x}).toReal
    exact ENNReal.summable_toReal (by simp [htsum])
  have hval : (∑' u : ℕ, natPMF μ u) = 1 := by
    simpa only [natPMF_def, measureReal_def, htsum, ENNReal.toReal_one] using
      (ENNReal.tsum_toReal_eq fun u : ℕ ↦ measure_ne_top μ {u}).symm
  exact hval ▸ hsum.hasSum

/-- Under a probability measure on `ℕ`, `natPMF μ` is summable. -/
theorem summable_natPMF (μ : Measure ℕ) [IsProbabilityMeasure μ] : Summable (natPMF μ) :=
  (hasSum_natPMF μ).summable

/-- Under a probability measure on `ℕ`, the total series of `natPMF μ` equals `1`. -/
@[simp, grind =] theorem tsum_natPMF (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∑' u : ℕ, natPMF μ u) = 1 := (hasSum_natPMF μ).tsum_eq

/-- Under a probability measure on `ℕ`, any finite sum of point masses is at most `1`. -/
theorem sum_natPMF_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : Finset ℕ) :
    ∑ i ∈ s, natPMF μ i ≤ 1 :=
  sum_le_hasSum s (fun i _ ↦ natPMF_nonneg μ i) (hasSum_natPMF μ)

/-- Under a probability measure on `ℕ`, any prefix sum over `Finset.range n` is at most `1`. -/
theorem sum_range_natPMF_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ i ∈ Finset.range n, natPMF μ i ≤ 1 := sum_natPMF_le_one μ (Finset.range n)

private lemma measureReal_coe_finset (μ : Measure ℕ) [IsFiniteMeasure μ] (s : Finset ℕ) :
    μ.real (s : Set ℕ) = ∑ i ∈ s, natPMF μ i := by
  rw [measureReal_def, ← sum_measure_singleton (μ := μ) (s := s),
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ {i}]
  rfl

/-- For a finite measure on `ℕ`, `natCDF μ u = ∑ i ∈ Finset.range (u + 1), natPMF μ i`. -/
theorem natCDF_eq_sum_range (μ : Measure ℕ) [IsFiniteMeasure μ] (u : ℕ) :
    natCDF μ u = ∑ i ∈ Finset.range (u + 1), natPMF μ i := by
  have hset : (Set.Iic u : Set ℕ) = ↑(Finset.range (u + 1)) := by
    ext i; simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_range]; omega
  rw [natCDF_def, hset, measureReal_coe_finset]

/-- At `0`, `natCDF μ 0 = natPMF μ 0`. -/
@[simp, grind =] theorem natCDF_zero (μ : Measure ℕ) : natCDF μ 0 = natPMF μ 0 := by
  have hset : (Set.Iic 0 : Set ℕ) = {0} := by ext i; simp
  rw [natCDF_def, natPMF_def, hset]

/-- One-step recurrence $X(u + 1) = X(u) + x_{u + 1}$ for `natCDF`. -/
theorem natCDF_succ (μ : Measure ℕ) [IsFiniteMeasure μ] (u : ℕ) :
    natCDF μ (u + 1) = natCDF μ u + natPMF μ (u + 1) := by
  rw [natCDF_eq_sum_range, Finset.sum_range_succ, ← natCDF_eq_sum_range]

/-- Difference identity $X(v) - X(u) = \sum_{i = u + 1}^v x_i$ for `u ≤ v`. -/
theorem natCDF_sub_natCDF (μ : Measure ℕ) [IsFiniteMeasure μ] {u v : ℕ} (huv : u ≤ v) :
    natCDF μ v - natCDF μ u = ∑ i ∈ Finset.Ioc u v, natPMF μ i := by
  have hdisj : Disjoint (Finset.Iic u) (Finset.Ioc u v) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega
  have hu : natCDF μ u = ∑ i ∈ Finset.Iic u, natPMF μ i := by
    rw [natCDF_def, ← Finset.coe_Iic, measureReal_coe_finset]
  have hv : natCDF μ v = ∑ i ∈ Finset.Iic v, natPMF μ i := by
    rw [natCDF_def, ← Finset.coe_Iic, measureReal_coe_finset]
  rw [hu, hv, ← Finset.Iic_union_Ioc_eq_Iic huv, Finset.sum_union hdisj]; ring

/-- `natCDF μ u` is always nonnegative. -/
theorem natCDF_nonneg (μ : Measure ℕ) (u : ℕ) : 0 ≤ natCDF μ u := measureReal_nonneg

/-- For a finite measure on `ℕ`, `natCDF μ` is monotone non-decreasing. -/
theorem natCDF_mono (μ : Measure ℕ) [IsFiniteMeasure μ] : Monotone (natCDF μ) :=
  fun _ _ huv ↦ measureReal_mono (Set.Iic_subset_Iic.mpr huv)

/-- Under a probability measure on `ℕ`, `natCDF μ u ≤ 1`. -/
theorem natCDF_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) : natCDF μ u ≤ 1 :=
  measureReal_le_one_of_prob μ (Set.Iic u)

/-- Under a probability measure on `ℕ`, `natCDF μ u` tends to `1` as `u → ∞`. -/
theorem tendsto_natCDF_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (natCDF μ) atTop (𝓝 1) :=
  ((hasSum_natPMF μ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun u ↦ (natCDF_eq_sum_range μ u).symm

/-- If `X : Ω → ℕ` has law `μ` under `P`, `P.real {ω | X ω ≤ u}` equals `natCDF μ u`. -/
theorem natCDF_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {μ : Measure ℕ} (hX : HasLaw X μ P) (u : ℕ) : P.real {ω | X ω ≤ u} = natCDF μ u := by
  have hpre : {ω | X ω ≤ u} = X ⁻¹' Set.Iic u := rfl
  rw [natCDF_def, measureReal_def, measureReal_def, hpre,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq]

/-- Under a probability measure on `ℕ`, `natTail μ u = μ.real (Set.Ioi u)`. -/
theorem natTail_eq_measureReal_Ioi (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) :
    natTail μ u = μ.real (Set.Ioi u) := by
  rw [natTail_def, natCDF_def, measureReal_def, measureReal_def, ← Set.compl_Iic,
    prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Partition-of-unity identity $\overline{X}(u) + X(u) = 1$. -/
theorem natTail_add_natCDF (μ : Measure ℕ) (u : ℕ) : natTail μ u + natCDF μ u = 1 :=
  sub_add_cancel 1 (natCDF μ u)

/-- Partition-of-unity identity $X(u) + \overline{X}(u) = 1$. -/
theorem natCDF_add_natTail (μ : Measure ℕ) (u : ℕ) : natCDF μ u + natTail μ u = 1 :=
  add_sub_cancel (natCDF μ u) 1

/-- One-step recurrence $\overline{X}(u + 1) = \overline{X}(u) - x_{u + 1}$ for `natTail`. -/
theorem natTail_succ (μ : Measure ℕ) [IsFiniteMeasure μ] (u : ℕ) :
    natTail μ (u + 1) = natTail μ u - natPMF μ (u + 1) := by
  rw [natTail_def, natTail_def, natCDF_succ]; ring

/-- Expansion $\overline{X}(0) = 1 - x_0$. -/
theorem natTail_zero (μ : Measure ℕ) : natTail μ 0 = 1 - natPMF μ 0 := by
  rw [natTail_def, natCDF_zero]

/-- Expansion $\overline{X}(1) = 1 - x_0 - x_1$. -/
theorem natTail_one (μ : Measure ℕ) [IsFiniteMeasure μ] :
    natTail μ 1 = 1 - natPMF μ 0 - natPMF μ 1 := by rw [natTail_succ μ 0, natTail_zero]

/-- Expansion $\overline{X}(2) = 1 - x_0 - x_1 - x_2$. -/
theorem natTail_two (μ : Measure ℕ) [IsFiniteMeasure μ] :
    natTail μ 2 = 1 - natPMF μ 0 - natPMF μ 1 - natPMF μ 2 := by rw [natTail_succ μ 1, natTail_one]

/-- Under a probability measure on `ℕ`, `natTail μ u` is nonnegative. -/
theorem natTail_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : ℕ) : 0 ≤ natTail μ u := by
  rw [natTail_def]; linarith [natCDF_le_one μ u]

/-- `natTail μ u` is at most `1`. -/
theorem natTail_le_one (μ : Measure ℕ) (u : ℕ) : natTail μ u ≤ 1 := by
  rw [natTail_def]; linarith [natCDF_nonneg μ u]

/-- For a finite measure on `ℕ`, `natTail μ` is antitone (non-increasing). -/
theorem natTail_antitone (μ : Measure ℕ) [IsFiniteMeasure μ] : Antitone (natTail μ) :=
  fun _ _ huv ↦ sub_le_sub_left (natCDF_mono μ huv) 1

/-- Under a probability measure on `ℕ`, `natTail μ u` tends to `0` as `u → ∞`. -/
theorem tendsto_natTail_atTop (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (natTail μ) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_natCDF_atTop μ)
  rw [sub_self] at h
  exact h.congr fun u ↦ (natTail_def μ u).symm

/-- If `X : Ω → ℕ` has law `μ` under a probability measure `P`, `P.real {ω | u < X ω}` equals
`natTail μ u`. -/
theorem natTail_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P) (u : ℕ) :
    P.real {ω | u < X ω} = natTail μ u := by
  have hcompl : ({ω | X ω ≤ u})ᶜ = {ω | u < X ω} := by ext ω; simp
  have hm : NullMeasurableSet {ω | X ω ≤ u} P :=
    hX.aemeasurable.nullMeasurable measurableSet_Iic
  rw [natTail_def, ← natCDF_eq_of_hasLaw hX u, ← hcompl, measureReal_def, measureReal_def,
    prob_compl_eq_one_sub₀ hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-! ### Discrete convolution formulas on `Measure ℕ` -/

section ConvFinite
variable (μX μY : Measure ℕ) [IsFiniteMeasure μX] [IsFiniteMeasure μY]

/-- Discrete convolution formula $s_u = \sum_{k=0}^u x_k y_{u - k}$ for finite measures on `ℕ`. -/
theorem natPMF_conv (u : ℕ) :
    natPMF (μX ∗ μY) u = ∑ k ∈ Finset.range (u + 1), natPMF μX k * natPMF μY (u - k) := by
  rw [natPMF_def, measureReal_def, Measure.conv_apply_singleton_nat μX μY u,
    ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← natPMF_def, ← natPMF_def]

/-- Convolution mass at `0`: $s_0 = x_0 y_0$. -/
@[simp, grind =] theorem natPMF_conv_zero : natPMF (μX ∗ μY) 0 = natPMF μX 0 * natPMF μY 0 := by
  rw [natPMF_conv]; simp

/-- Convolution mass at `1`: $s_1 = x_0 y_1 + x_1 y_0$. -/
theorem natPMF_conv_one :
    natPMF (μX ∗ μY) 1 = natPMF μX 0 * natPMF μY 1 + natPMF μX 1 * natPMF μY 0 := by
  rw [natPMF_conv]; simp [Finset.sum_range_succ]

/-- Convolution mass at `2`: $s_2 = x_0 y_2 + x_1 y_1 + x_2 y_0$. -/
theorem natPMF_conv_two : natPMF (μX ∗ μY) 2 =
    natPMF μX 0 * natPMF μY 2 + natPMF μX 1 * natPMF μY 1 + natPMF μX 2 * natPMF μY 0 := by
  rw [natPMF_conv]; simp [Finset.sum_range_succ]

/-- Convolution mass at `3`: $s_3 = x_0 y_3 + x_1 y_2 + x_2 y_1 + x_3 y_0$. -/
theorem natPMF_conv_three : natPMF (μX ∗ μY) 3 =
    natPMF μX 0 * natPMF μY 3 + natPMF μX 1 * natPMF μY 2 +
      natPMF μX 2 * natPMF μY 1 + natPMF μX 3 * natPMF μY 0 := by
  rw [natPMF_conv]; simp [Finset.sum_range_succ]

/-- Convolution mass at `4`: $s_4 = x_0 y_4 + x_1 y_3 + x_2 y_2 + x_3 y_1 + x_4 y_0$. -/
theorem natPMF_conv_four : natPMF (μX ∗ μY) 4 =
    natPMF μX 0 * natPMF μY 4 + natPMF μX 1 * natPMF μY 3 + natPMF μX 2 * natPMF μY 2 +
      natPMF μX 3 * natPMF μY 1 + natPMF μX 4 * natPMF μY 0 := by
  rw [natPMF_conv]; simp [Finset.sum_range_succ]

/-- Every individual summand $x_k y_{u - k}$ (`k ≤ u`) bounds `natPMF (μX ∗ μY) u` from below. -/
theorem mul_natPMF_le_natPMF_conv {k u : ℕ} (hku : k ≤ u) :
    natPMF μX k * natPMF μY (u - k) ≤ natPMF (μX ∗ μY) u := by
  rw [natPMF_conv]
  exact Finset.single_le_sum (f := fun j ↦ natPMF μX j * natPMF μY (u - j))
    (fun j _ ↦ mul_nonneg (natPMF_nonneg _ _) (natPMF_nonneg _ _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hku))

end ConvFinite

/-! ### Expectation, tail-sum bridges, and the net profit condition -/

/-- Layer-cake identity $\int m \, d\mu = \sum_{u=0}^\infty \mu((u, \infty))$ in `ENNReal`. -/
theorem lintegral_natCast_eq_tsum_Ioi (μ : Measure ℕ) :
    (∫⁻ m : ℕ, (m : ENNReal) ∂μ) = ∑' u : ℕ, μ (Set.Ioi u) := by
  have hpoint (m : ℕ) :
      (m : ENNReal) = ∑' u : ℕ, (Set.Ioi u).indicator (fun _ : ℕ ↦ (1 : ENNReal)) m := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · have h1 :
          ∑ u ∈ Finset.range m, (Set.Ioi u).indicator (fun _ : ℕ ↦ (1 : ENNReal)) m =
            ∑ _u ∈ Finset.range m, (1 : ENNReal) :=
        Finset.sum_congr rfl fun u hu ↦
          Set.indicator_of_mem (Set.mem_Ioi.mpr (Finset.mem_range.mp hu)) _
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_one]
    · intro u hu
      exact Set.indicator_of_notMem (fun hlt ↦ hu (Finset.mem_range.mpr hlt)) _
  calc
    (∫⁻ m : ℕ, (m : ENNReal) ∂μ)
        = ∫⁻ m : ℕ, (∑' u : ℕ, (Set.Ioi u).indicator (fun _ : ℕ ↦ (1 : ENNReal)) m) ∂μ :=
      lintegral_congr hpoint
    _ = ∑' u : ℕ, ∫⁻ m : ℕ, (Set.Ioi u).indicator (fun _ : ℕ ↦ (1 : ENNReal)) m ∂μ :=
      lintegral_tsum fun u ↦ (measurable_const.indicator measurableSet_Ioi).aemeasurable
    _ = ∑' u : ℕ, μ (Set.Ioi u) := by
      refine tsum_congr fun u ↦ ?_
      rw [lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ,
        one_mul]

/-- `m ↦ (m : ℝ)` is integrable against `μ : Measure ℕ` iff `∫⁻ m : ℕ, (m : ENNReal) ∂μ < ⊤`. -/
theorem integrable_natCast_iff_lintegral_lt_top (μ : Measure ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) μ ↔ (∫⁻ m : ℕ, (m : ENNReal) ∂μ) < ⊤ := by
  have hm : AEStronglyMeasurable (fun m : ℕ ↦ (m : ℝ)) μ :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  rw [Integrable, and_iff_right hm, HasFiniteIntegral]
  have heq : (fun m : ℕ ↦ (‖(m : ℝ)‖ₑ : ENNReal)) = fun m : ℕ ↦ (m : ENNReal) := by ext m; simp
  rw [heq]

/-- When `m ↦ (m : ℝ)` is integrable, `ENNReal.ofReal` of its integral equals `∫⁻ m, m ∂μ`. -/
theorem ofReal_integral_natCast {μ : Measure ℕ} (h : Integrable (fun m : ℕ ↦ (m : ℝ)) μ) :
    ENNReal.ofReal (∫ m : ℕ, (m : ℝ) ∂μ) = ∫⁻ m : ℕ, (m : ENNReal) ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all μ fun m ↦ Nat.cast_nonneg m)]
  exact lintegral_congr fun m ↦ ENNReal.ofReal_natCast m

/-- When `m ↦ (m : ℝ)` is integrable, its Bochner expectation is `(∫⁻ m, m ∂μ).toReal`. -/
theorem integral_natCast_eq_toReal_lintegral {μ : Measure ℕ}
    (h : Integrable (fun m : ℕ ↦ (m : ℝ)) μ) :
    (∫ m : ℕ, (m : ℝ) ∂μ) = (∫⁻ m : ℕ, (m : ENNReal) ∂μ).toReal := by
  rw [← ofReal_integral_natCast h,
    ENNReal.toReal_ofReal (integral_nonneg fun m ↦ Nat.cast_nonneg m)]

/-- Under a probability measure on `ℕ`, `natTail μ` is summable iff `m ↦ (m : ℝ)` is integrable. -/
theorem summable_natTail_iff_integrable (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (natTail μ) ↔ Integrable (fun m : ℕ ↦ (m : ℝ)) μ := by
  have hfun : natTail μ = fun u : ℕ ↦ (μ (Set.Ioi u)).toReal := by
    ext u; rw [natTail_eq_measureReal_Ioi, measureReal_def]
  rw [hfun, integrable_natCast_iff_lintegral_lt_top, lintegral_natCast_eq_tsum_Ioi,
    lt_top_iff_ne_top]
  refine ⟨fun hs htop ↦ ?_, ENNReal.summable_toReal⟩
  have hof : ∀ u : ℕ, ENNReal.ofReal ((μ (Set.Ioi u)).toReal) = μ (Set.Ioi u) :=
    fun u ↦ ENNReal.ofReal_toReal (measure_ne_top μ _)
  have htsum := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs
  simp_rw [hof] at htsum
  exact ENNReal.ofReal_ne_top (htsum.trans htop)

/-- Tail-sum expectation formula $\sum_{u=0}^\infty \overline{X}(u) = \mathbb{E}X$. -/
theorem tsum_natTail_eq_integral {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : Integrable (fun m : ℕ ↦ (m : ℝ)) μ) :
    (∑' u : ℕ, natTail μ u) = ∫ m : ℕ, (m : ℝ) ∂μ := by
  simp_rw [natTail_eq_measureReal_Ioi, measureReal_def]
  rw [← ENNReal.tsum_toReal_eq fun u ↦ measure_ne_top μ (Set.Ioi u),
    ← lintegral_natCast_eq_tsum_Ioi, integral_natCast_eq_toReal_lintegral h]

/-- Additivity of the `ENNReal` expectation under convolution of probability measures on `ℕ`. -/
theorem lintegral_natCast_conv (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) =
      (∫⁻ x : ℕ, (x : ENNReal) ∂μX) + ∫⁻ y : ℕ, (y : ENNReal) ∂μY := by
  rw [Measure.lintegral_conv (by fun_prop)]
  simp_rw [Nat.cast_add]
  have hinner (x : ℕ) : (∫⁻ y : ℕ, ((x : ENNReal) + (y : ENNReal)) ∂μY) =
      (x : ENNReal) + ∫⁻ y : ℕ, (y : ENNReal) ∂μY := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one]

/-- First-moment integrability of `μX ∗ μY` iff both `μX` and `μY` have finite first moments. -/
theorem integrable_natCast_conv_iff (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY) ↔
      Integrable (fun x : ℕ ↦ (x : ℝ)) μX ∧ Integrable (fun y : ℕ ↦ (y : ℝ)) μY := by
  simp only [integrable_natCast_iff_lintegral_lt_top, lintegral_natCast_conv, ENNReal.add_lt_top]

/-- Additivity $\mathbb{E}[X + Y] = \mathbb{E}X + \mathbb{E}Y$ for integrable laws on `ℕ`. -/
theorem integral_natCast_conv {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX : Integrable (fun x : ℕ ↦ (x : ℝ)) μX) (hY : Integrable (fun y : ℕ ↦ (y : ℝ)) μY) :
    (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = (∫ x : ℕ, (x : ℝ) ∂μX) + ∫ y : ℕ, (y : ℝ) ∂μY := by
  have hXY := (integrable_natCast_conv_iff μX μY).mpr ⟨hX, hY⟩
  rw [integral_natCast_eq_toReal_lintegral hXY, lintegral_natCast_conv,
    ENNReal.toReal_add ((integrable_natCast_iff_lintegral_lt_top μX).mp hX).ne
      ((integrable_natCast_iff_lintegral_lt_top μY).mp hY).ne,
    ← integral_natCast_eq_toReal_lintegral hX, ← integral_natCast_eq_toReal_lintegral hY]

/-- `∫⁻ m, m ∂μ = 4` iff `m ↦ (m : ℝ)` is integrable and `∫ m, (m : ℝ) ∂μ = 4`. -/
theorem lintegral_natCast_eq_four_iff_integral (μ : Measure ℕ) :
    (∫⁻ m : ℕ, (m : ENNReal) ∂μ) = 4 ↔
      Integrable (fun m : ℕ ↦ (m : ℝ)) μ ∧ (∫ m : ℕ, (m : ℝ) ∂μ) = 4 := by
  refine ⟨fun h4 ↦ ?_, fun ⟨hint, h4⟩ ↦ by rw [← ofReal_integral_natCast hint, h4]; norm_num⟩
  have hint : Integrable (fun m : ℕ ↦ (m : ℝ)) μ :=
    (integrable_natCast_iff_lintegral_lt_top μ).mpr (by rw [h4]; exact ENNReal.ofNat_lt_top)
  exact ⟨hint, by rw [integral_natCast_eq_toReal_lintegral hint, h4]; norm_num⟩

/-- `4 < ∫⁻ m, m ∂μ` iff `m ↦ (m : ℝ)` is non-integrable or has finite expectation above `4`. -/
theorem four_lt_lintegral_natCast_iff (μ : Measure ℕ) :
    4 < (∫⁻ m : ℕ, (m : ENNReal) ∂μ) ↔
      ¬ Integrable (fun m : ℕ ↦ (m : ℝ)) μ ∨ 4 < ∫ m : ℕ, (m : ℝ) ∂μ := by
  have h4 : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
  constructor
  · intro hgt
    by_cases hint : Integrable (fun m : ℕ ↦ (m : ℝ)) μ
    · rw [← ofReal_integral_natCast hint, h4,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at hgt
      exact Or.inr hgt
    · exact Or.inl hint
  · rintro (hnot | hgt)
    · rw [integrable_natCast_iff_lintegral_lt_top, not_lt, top_le_iff] at hnot
      exact hnot ▸ ENNReal.ofNat_lt_top
    · by_cases hint : Integrable (fun m : ℕ ↦ (m : ℝ)) μ
      · rw [← ofReal_integral_natCast hint, h4]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
      · rw [integrable_natCast_iff_lintegral_lt_top, not_lt, top_le_iff] at hint
        exact hint ▸ ENNReal.ofNat_lt_top

/-- The net profit condition $\mathbb{E}S < 4$ for the bi-seasonal risk model with income rate
two, expressed via the `ENNReal` expectation of `μX ∗ μY`. -/
def HasNetProfitCondition (μX μY : Measure ℕ) : Prop :=
  (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) < 4

/-- Defining characterization of `HasNetProfitCondition`. -/
theorem hasNetProfitCondition_def (μX μY : Measure ℕ) :
    HasNetProfitCondition μX μY ↔ (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) < 4 := by rfl

/-- Under `HasNetProfitCondition μX μY`, `μX ∗ μY` has finite first moment. -/
theorem HasNetProfitCondition.integrable {μX μY : Measure ℕ} (h : HasNetProfitCondition μX μY) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY) :=
  (integrable_natCast_iff_lintegral_lt_top (μX ∗ μY)).mpr
    ((hasNetProfitCondition_def μX μY).mp h |>.trans ENNReal.ofNat_lt_top)

/-- Under `HasNetProfitCondition μX μY`, the real expectation $\mathbb{E}S$ is below `4`. -/
theorem HasNetProfitCondition.integral_lt_four {μX μY : Measure ℕ}
    (h : HasNetProfitCondition μX μY) : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) < 4 := by
  have hlt : ENNReal.ofReal (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) < ENNReal.ofReal 4 := by
    rw [ofReal_integral_natCast h.integrable]
    have h' := (hasNetProfitCondition_def μX μY).mp h
    simpa using h'
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt

/-- Characterization of `HasNetProfitCondition` via integrability and $\mathbb{E}S < 4$. -/
theorem hasNetProfitCondition_iff_integral (μX μY : Measure ℕ) :
    HasNetProfitCondition μX μY ↔
      Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY) ∧ (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) < 4 := by
  refine ⟨fun h ↦ ⟨h.integrable, h.integral_lt_four⟩, fun ⟨hint, hlt⟩ ↦ ?_⟩
  have h4 : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
  rw [hasNetProfitCondition_def, ← ofReal_integral_natCast hint, h4]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt

/-- Negation of `HasNetProfitCondition` as `4 ≤ ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)`. -/
theorem not_hasNetProfitCondition_iff (μX μY : Measure ℕ) :
    ¬ HasNetProfitCondition μX μY ↔ 4 ≤ ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY) := by
  rw [hasNetProfitCondition_def, not_lt]

/-! ### Bi-seasonal risk model, canonical path law, and law invariance -/

/-- The discrete-time surplus process $W(t) = u + \kappa t - \sum_{i=1}^t Z_i(\omega)$. -/
def biseasonalSurplus (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℤ :=
  (u : ℤ) + (κ : ℤ) * (t : ℤ) - ∑ i ∈ Finset.Icc 1 t, (Z i ω : ℤ)

/-- Defining formula for `biseasonalSurplus`. -/
theorem biseasonalSurplus_def (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    biseasonalSurplus u κ Z t ω =
      (u : ℤ) + (κ : ℤ) * (t : ℤ) - ∑ i ∈ Finset.Icc 1 t, (Z i ω : ℤ) := by rfl

/-- At time `t = 0`, the surplus equals the initial reserve `u`. -/
@[simp, grind =] theorem biseasonalSurplus_zero (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (ω : Ω) :
    biseasonalSurplus u κ Z 0 ω = (u : ℤ) := by simp [biseasonalSurplus_def]

/-- At time `t = 1`, the surplus equals `u + κ - Z 1 ω`. -/
theorem biseasonalSurplus_one (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (ω : Ω) :
    biseasonalSurplus u κ Z 1 ω = (u : ℤ) + (κ : ℤ) - (Z 1 ω : ℤ) := by
  simp [biseasonalSurplus_def]

/-- One-step recursion $W(t + 1) = W(t) + \kappa - Z_{t + 1}$ for `biseasonalSurplus`. -/
theorem biseasonalSurplus_succ (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    biseasonalSurplus u κ Z (t + 1) ω =
      biseasonalSurplus u κ Z t ω + (κ : ℤ) - (Z (t + 1) ω : ℤ) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [biseasonalSurplus_def, biseasonalSurplus_def, hIcc,
    Finset.sum_insert (by simp : t + 1 ∉ Finset.Icc 1 t)]
  push_cast; ring

/-- Strict positivity $W(t) > 0$ holds if and only if $\sum_{i=1}^t Z_i(\omega) < u + \kappa t$. -/
theorem pos_biseasonalSurplus_iff {u κ t : ℕ} {Ω : Type*} {Z : ℕ → Ω → ℕ} {ω : Ω} :
    0 < biseasonalSurplus u κ Z t ω ↔ ∑ i ∈ Finset.Icc 1 t, Z i ω < u + κ * t := by
  rw [biseasonalSurplus_def, sub_pos]; norm_cast

/-- Strict positivity $W(t) > 0$ holds if and only if $\sum_{i=1}^t (Z_i(\omega) - \kappa) < u$. -/
theorem pos_biseasonalSurplus_iff_sum_sub_lt {u κ t : ℕ} {Ω : Type*} {Z : ℕ → Ω → ℕ} {ω : Ω} :
    0 < biseasonalSurplus u κ Z t ω ↔
      ∑ i ∈ Finset.Icc 1 t, ((Z i ω : ℤ) - (κ : ℤ)) < (u : ℤ) := by
  have hcard : (Finset.Icc 1 t).card = t := by rw [Nat.card_Icc]; omega
  rw [biseasonalSurplus_def, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    mul_comm (t : ℤ) (κ : ℤ)]
  omega

/-- Measurability of `biseasonalSurplus u κ Z t` when the claims `Z i` are measurable. -/
theorem measurable_biseasonalSurplus (u κ : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ i, Measurable (Z i)) (t : ℕ) :
    Measurable (biseasonalSurplus u κ Z t) :=
  measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_from_top.comp (hZ i))

/-- Predicate asserting that `(Z_k)_{k \ge 1}` is a mutually independent sequence of `ℕ`-valued
claims on `(Ω, P)` with odd-indexed claims having law `μX` and even-indexed claims having law
`μY`. -/
def IsBiseasonalClaimSeq {Ω : Type*} [MeasurableSpace Ω] (Z : ℕ → Ω → ℕ)
    (μX μY : Measure ℕ) (P : Measure Ω) : Prop :=
  iIndepFun (fun k : ℕ ↦ Z (k + 1)) P ∧
    (∀ i : ℕ, HasLaw (Z (2 * i + 1)) μX P) ∧
    (∀ i : ℕ, HasLaw (Z (2 * (i + 1))) μY P)

/-- Defining characterization of `IsBiseasonalClaimSeq`. -/
theorem isBiseasonalClaimSeq_def {Ω : Type*} [MeasurableSpace Ω] (Z : ℕ → Ω → ℕ)
    (μX μY : Measure ℕ) (P : Measure Ω) :
    IsBiseasonalClaimSeq Z μX μY P ↔
      iIndepFun (fun k : ℕ ↦ Z (k + 1)) P ∧
        (∀ i : ℕ, HasLaw (Z (2 * i + 1)) μX P) ∧
        (∀ i : ℕ, HasLaw (Z (2 * (i + 1))) μY P) := by rfl

section ClaimSeqAPI
variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω}

/-- Projection of mutual independence of `(Z (k + 1))_{k : ℕ}` from `IsBiseasonalClaimSeq`. -/
theorem IsBiseasonalClaimSeq.iIndepFun_succ (hZ : IsBiseasonalClaimSeq Z μX μY P) :
    iIndepFun (fun k : ℕ ↦ Z (k + 1)) P := hZ.1

/-- Projection of the odd-period marginal law `HasLaw (Z (2 * i + 1)) μX P`. -/
theorem IsBiseasonalClaimSeq.hasLaw_odd (hZ : IsBiseasonalClaimSeq Z μX μY P) (i : ℕ) :
    HasLaw (Z (2 * i + 1)) μX P := hZ.2.1 i

/-- Projection of the even-period marginal law `HasLaw (Z (2 * (i + 1))) μY P`. -/
theorem IsBiseasonalClaimSeq.hasLaw_even (hZ : IsBiseasonalClaimSeq Z μX μY P) (i : ℕ) :
    HasLaw (Z (2 * (i + 1))) μY P := hZ.2.2 i

/-- Unified marginal law for `Z (k + 1)` indexed by `k : ℕ`: `μX` for even `k`, `μY` for odd `k`. -/
theorem IsBiseasonalClaimSeq.hasLaw_succ (hZ : IsBiseasonalClaimSeq Z μX μY P) (k : ℕ) :
    HasLaw (Z (k + 1)) (if Even k then μX else μY) P := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    obtain ⟨i, rfl⟩ := hk
    have htwo : i + i + 1 = 2 * i + 1 := by omega
    simpa only [htwo] using hZ.hasLaw_odd i
  · simp only [hk, ↓reduceIte]
    have hodd : k % 2 = 1 := by rw [Nat.even_iff] at hk; omega
    have hk_eq : k + 1 = 2 * (k / 2 + 1) := by omega
    simpa only [hk_eq] using hZ.hasLaw_even (k / 2)

/-- Constructor for `IsBiseasonalClaimSeq` from full-sequence independence `iIndepFun Z P`. -/
theorem IsBiseasonalClaimSeq.of_iIndepFun (hindep : iIndepFun Z P)
    (hodd : ∀ i : ℕ, HasLaw (Z (2 * i + 1)) μX P)
    (heven : ∀ i : ℕ, HasLaw (Z (2 * (i + 1))) μY P) : IsBiseasonalClaimSeq Z μX μY P :=
  ⟨hindep.precomp (add_left_injective 1), hodd, heven⟩

end ClaimSeqAPI

/-- The canonical 0-indexed infinite-product measure on `ℕ → ℕ` whose even coordinates have law
`μX` and odd coordinates have law `μY`. -/
noncomputable def biseasonalLaw (μX μY : Measure ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun k : ℕ ↦ if Even k then μX else μY)

/-- Defining formula for `biseasonalLaw`. -/
theorem biseasonalLaw_def (μX μY : Measure ℕ) :
    biseasonalLaw μX μY = Measure.infinitePi (fun k : ℕ ↦ if Even k then μX else μY) := by rfl

private lemma isProbabilityMeasure_ite_even (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (k : ℕ) :
    IsProbabilityMeasure (if Even k then μX else μY) := by split_ifs <;> infer_instance

/-- When `μX` and `μY` are probability measures on `ℕ`, `biseasonalLaw μX μY` is a probability
measure on `ℕ → ℕ`. -/
instance instIsProbabilityMeasureBiseasonalLaw (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    IsProbabilityMeasure (biseasonalLaw μX μY) := by
  rw [biseasonalLaw_def]; have _ := isProbabilityMeasure_ite_even μX μY; infer_instance

/-- The canonical 1-indexed claim sequence on `ℕ → ℕ`, sending `0` to `0` and `k + 1` to `ω k`. -/
def canonicalClaimSeq (k : ℕ) (ω : ℕ → ℕ) : ℕ := if k = 0 then 0 else ω (k - 1)

/-- Defining formula for `canonicalClaimSeq`. -/
theorem canonicalClaimSeq_def (k : ℕ) (ω : ℕ → ℕ) :
    canonicalClaimSeq k ω = if k = 0 then 0 else ω (k - 1) := by rfl

/-- At `k = 0`, `canonicalClaimSeq 0 ω = 0`. -/
@[simp, grind =] theorem canonicalClaimSeq_zero (ω : ℕ → ℕ) : canonicalClaimSeq 0 ω = 0 := by rfl

/-- At `k + 1`, `canonicalClaimSeq (k + 1) ω = ω k`. -/
@[simp, grind =] theorem canonicalClaimSeq_succ (k : ℕ) (ω : ℕ → ℕ) :
    canonicalClaimSeq (k + 1) ω = ω k := by rfl

/-- Every coordinate `canonicalClaimSeq k` is measurable on `ℕ → ℕ`. -/
theorem measurable_canonicalClaimSeq (k : ℕ) : Measurable (canonicalClaimSeq k) := by
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

section CanonicalLaw
variable (μX μY : Measure ℕ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Marginal law of the `k`-th coordinate on `biseasonalLaw μX μY`. -/
theorem hasLaw_eval_biseasonalLaw (k : ℕ) :
    HasLaw (fun ω : ℕ → ℕ ↦ ω k) (if Even k then μX else μY) (biseasonalLaw μX μY) := by
  have _ := isProbabilityMeasure_ite_even μX μY; rw [biseasonalLaw_def]
  exact (measurePreserving_eval_infinitePi (fun j : ℕ ↦ if Even j then μX else μY) k).hasLaw

/-- `canonicalClaimSeq` is a bi-seasonal claim sequence under `biseasonalLaw μX μY`. -/
theorem isBiseasonalClaimSeq_canonicalClaimSeq :
    IsBiseasonalClaimSeq canonicalClaimSeq μX μY (biseasonalLaw μX μY) := by
  have _ := isProbabilityMeasure_ite_even μX μY
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [biseasonalLaw_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun j : ℕ ↦ if Even j then μX else μY)
  · change HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * i)) μX (biseasonalLaw μX μY)
    simpa only [even_two_mul i, ↓reduceIte] using hasLaw_eval_biseasonalLaw μX μY (2 * i)
  · have h2 : canonicalClaimSeq (2 * (i + 1)) = fun ω : ℕ → ℕ ↦ ω (2 * i + 1) := by
      ext ω; rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, canonicalClaimSeq_succ]
    rw [h2]
    simpa only [Nat.not_even_two_mul_add_one i, ↓reduceIte] using
      hasLaw_eval_biseasonalLaw μX μY (2 * i + 1)

/-- Splitting off `(ω 0, ω 1)` from the two-step shifted tail `fun k ↦ ω (k + 2)` pushes
`biseasonalLaw μX μY` onto `(μX.prod μY).prod (biseasonalLaw μX μY)`. -/
theorem biseasonalLaw_map_headPair_shiftTwo :
    (biseasonalLaw μX μY).map (fun ω : ℕ → ℕ ↦ ((ω 0, ω 1), fun k : ℕ ↦ ω (k + 2))) =
      (μX.prod μY).prod (biseasonalLaw μX μY) := by
  let P : ℕ → Measure ℕ := fun k ↦ if Even k then μX else μY
  have _ : ∀ k : ℕ, IsProbabilityMeasure (P k) := isProbabilityMeasure_ite_even μX μY
  let e : Fin 2 → ℕ := fun a ↦ a.1
  let g : ℕ → ℕ := fun k ↦ k + 2
  have hg : Function.Injective g := add_left_injective 2
  have heg : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨k, hk⟩; have := a.2; dsimp [e, g] at hk; omega
  have hshiftP : (fun b : ℕ ↦ P (g b)) = P := by ext b; dsimp [P, g]; simp [Nat.even_add]
  let φ : (Fin 2 → ℕ) → ℕ × ℕ := fun f ↦ (f 0, f 1)
  have hcomp : (fun ω : ℕ → ℕ ↦ ((ω 0, ω 1), fun k : ℕ ↦ ω (k + 2))) =
      Prod.map φ id ∘ (fun ω : ℕ → ℕ ↦ (fun a : Fin 2 ↦ ω (e a), fun b : ℕ ↦ ω (g b))) := rfl
  rw [biseasonalLaw_def, show (fun k : ℕ ↦ if Even k then μX else μY) = P from rfl, hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.infinitePi_map_pair_comp P hg heg, hshiftP,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hpair : φ ∘ (fun (x : ℕ → ℕ) (a : Fin 2) ↦ x (e a)) = fun x : ℕ → ℕ ↦ (x 0, x 1) := rfl
  rw [hpair, Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]
  simp [P]

/-- Under `biseasonalLaw μX μY`, the initial claim pair `(ω 0, ω 1)` has law `μX.prod μY`. -/
theorem hasLaw_headPair_biseasonalLaw :
    HasLaw (fun ω : ℕ → ℕ ↦ (ω 0, ω 1)) (μX.prod μY) (biseasonalLaw μX μY) := by
  let P : ℕ → Measure ℕ := fun k ↦ if Even k then μX else μY
  have _ : ∀ k : ℕ, IsProbabilityMeasure (P k) := isProbabilityMeasure_ite_even μX μY
  refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
  rw [biseasonalLaw_def, show (fun k : ℕ ↦ if Even k then μX else μY) = P from rfl,
    Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]
  simp [P]

/-- Two-step shift stationarity: `fun ω k ↦ ω (k + 2)` preserves `biseasonalLaw μX μY`. -/
theorem hasLaw_shiftTwo_biseasonalLaw :
    HasLaw (fun (ω : ℕ → ℕ) (k : ℕ) ↦ ω (k + 2)) (biseasonalLaw μX μY)
      (biseasonalLaw μX μY) := by
  let P : ℕ → Measure ℕ := fun k ↦ if Even k then μX else μY
  have _ : ∀ k : ℕ, IsProbabilityMeasure (P k) := isProbabilityMeasure_ite_even μX μY
  refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
  rw [biseasonalLaw_def, show (fun k : ℕ ↦ if Even k then μX else μY) = P from rfl,
    Measure.map_infinitePi_infinitePi_of_inj (f := fun k : ℕ ↦ k + 2) (add_left_injective 2)]
  congr 1 with k; dsimp [P]; simp [Nat.even_add]

/-- Under `biseasonalLaw μX μY`, `(ω 0, ω 1)` is independent of `fun k ↦ ω (k + 2)`. -/
theorem indepFun_headPair_shiftTwo_biseasonalLaw :
    IndepFun (fun ω : ℕ → ℕ ↦ (ω 0, ω 1)) (fun (ω : ℕ → ℕ) (k : ℕ) ↦ ω (k + 2))
      (biseasonalLaw μX μY) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hasLaw_headPair_biseasonalLaw μX μY).aemeasurable
    (hasLaw_shiftTwo_biseasonalLaw μX μY).aemeasurable,
    (hasLaw_headPair_biseasonalLaw μX μY).map_eq,
    (hasLaw_shiftTwo_biseasonalLaw μX μY).map_eq]
  exact biseasonalLaw_map_headPair_shiftTwo μX μY

/-- Each two-season sum `ω ↦ ω (2 * m) + ω (2 * m + 1)` has law `μX ∗ μY` under
`biseasonalLaw μX μY`. -/
theorem hasLaw_pairSum_biseasonalLaw (m : ℕ) :
    HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * m) + ω (2 * m + 1)) (μX ∗ μY) (biseasonalLaw μX μY) := by
  have _ := isProbabilityMeasure_ite_even μX μY
  have hind : IndepFun (fun ω : ℕ → ℕ ↦ ω (2 * m)) (fun ω : ℕ → ℕ ↦ ω (2 * m + 1))
      (biseasonalLaw μX μY) := by
    rw [biseasonalLaw_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun k : ℕ ↦ if Even k then μX else μY)).indepFun (by omega)
  have hX : HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * m)) μX (biseasonalLaw μX μY) := by
    simpa only [even_two_mul m, ↓reduceIte] using hasLaw_eval_biseasonalLaw μX μY (2 * m)
  have hY : HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * m + 1)) μY (biseasonalLaw μX μY) := by
    simpa only [Nat.not_even_two_mul_add_one m, ↓reduceIte] using
      hasLaw_eval_biseasonalLaw μX μY (2 * m + 1)
  exact hind.hasLaw_add hX hY

/-- Under `biseasonalLaw μX μY`, the two-season sums `fun m ω ↦ ω (2 * m) + ω (2 * m + 1)` are
mutually independent. -/
theorem iIndepFun_pairSum_biseasonalLaw :
    iIndepFun (fun (m : ℕ) (ω : ℕ → ℕ) ↦ ω (2 * m) + ω (2 * m + 1)) (biseasonalLaw μX μY) := by
  let P : ℕ → Measure ℕ := fun k ↦ if Even k then μX else μY
  let Q : Fin 2 → Measure ℕ := fun j ↦ if j.1 = 0 then μX else μY
  have _ : ∀ k : ℕ, IsProbabilityMeasure (P k) := isProbabilityMeasure_ite_even μX μY
  have _ : ∀ j : Fin 2, IsProbabilityMeasure (Q j) := fun j ↦ by
    dsimp [Q]; split_ifs <;> infer_instance
  let e : ℕ × Fin 2 ≃ ℕ :=
    { toFun := fun p ↦ 2 * p.1 + p.2.1
      invFun := fun n ↦ (n / 2, ⟨n % 2, Nat.mod_lt n (by decide)⟩)
      left_inv := fun ⟨m, ⟨r, hr⟩⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun n ↦ by simp; omega }
  have hPe : (fun p : ℕ × Fin 2 ↦ P (e p)) = fun p ↦ Q p.2 := by
    ext ⟨m, ⟨r, hr⟩⟩; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [P, Q, e]
  let ψ : (ℕ → ℕ) ≃ᵐ (ℕ × Fin 2 → ℕ) := (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℕ) e).symm
  let Φ : (ℕ → ℕ) → (ℕ → Fin 2 → ℕ) := ⇑(MeasurableEquiv.curry ℕ (Fin 2) ℕ) ∘ ⇑ψ
  have hΦ_meas : Measurable Φ := by fun_prop
  have hmapΦ :
      (biseasonalLaw μX μY).map Φ = Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi Q) := by
    have hstep1 :
        (Measure.infinitePi P).map ⇑ψ = Measure.infinitePi (fun p : ℕ × Fin 2 ↦ Q p.2) := by
      have hcong : (Measure.infinitePi (fun p : ℕ × Fin 2 ↦ Q p.2)).map
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℕ) e) = Measure.infinitePi P := by
        rw [← hPe]; exact Measure.infinitePi_map_piCongrLeft P e
      have hinv : ⇑ψ ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ ℕ) e) = id := by ext; simp [ψ]
      rw [← hcong, Measure.map_map (by fun_prop) (by fun_prop), hinv, Measure.map_id]
    rw [biseasonalLaw_def, show (fun k : ℕ ↦ if Even k then μX else μY) = P from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hstep1,
      Measure.infinitePi_map_curry (fun (_ : ℕ) (j : Fin 2) ↦ Q j)]
  let G : ℕ → (ℕ → Fin 2 → ℕ) → ℕ := fun m z ↦ z m 0 + z m 1
  have hG_indep : iIndepFun G (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi Q)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Measure.infinitePi Q)
      (X := fun (_ : ℕ) (u : Fin 2 → ℕ) ↦ u 0 + u 1) (fun _ ↦ by fun_prop)
  have hGΦ : (fun (m : ℕ) (ω : ℕ → ℕ) ↦ G m (Φ ω)) =
      fun (m : ℕ) (ω : ℕ → ℕ) ↦ ω (2 * m) + ω (2 * m + 1) := by
    ext m ω
    simp [G, Φ, ψ, MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rw [← hGΦ, iIndepFun_iff_map_fun_eq_infinitePi_map (fun m ↦ by fun_prop)]
  have hcomp : (fun (ω : ℕ → ℕ) (m : ℕ) ↦ G m (Φ ω)) = (fun z m ↦ G m z) ∘ Φ := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hΦ_meas, hmapΦ,
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun m ↦ by fun_prop)).mp hG_indep]
  congr 1 with m; rw [← hmapΦ, Measure.map_map (by fun_prop) hΦ_meas]; rfl

end CanonicalLaw

/-- Any bi-seasonal claim sequence `Z` pushes `(Z_1, Z_2, \dots)` onto `biseasonalLaw μX μY`. -/
theorem IsBiseasonalClaimSeq.hasLaw_shiftSucc {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    {μX μY : Measure ℕ} {P : Measure Ω} (hZ : IsBiseasonalClaimSeq Z μX μY P) :
    HasLaw (fun ω (k : ℕ) ↦ Z (k + 1) ω) (biseasonalLaw μX μY) P := by
  rw [biseasonalLaw_def]
  exact hZ.iIndepFun_succ.hasLaw_infinitePi hZ.hasLaw_succ
    (aemeasurable_pi_iff.mpr fun k ↦ (hZ.hasLaw_succ k).aemeasurable)

/-! ### Finite-time and ultimate-time survival events and probabilities -/

/-- The finite-time survival event $\bigcap_{t=1}^T \{W(t) > 0\}$. -/
def biseasonalFiniteSurvivalEvent (u κ T : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) : Set Ω :=
  ⋂ t ∈ Finset.Icc 1 T, {ω | 0 < biseasonalSurplus u κ Z t ω}

/-- Defining formula for `biseasonalFiniteSurvivalEvent`. -/
theorem biseasonalFiniteSurvivalEvent_def (u κ T : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalFiniteSurvivalEvent u κ T Z =
      ⋂ t ∈ Finset.Icc 1 T, {ω | 0 < biseasonalSurplus u κ Z t ω} := by rfl

/-- Membership characterization for `biseasonalFiniteSurvivalEvent`. -/
@[simp, grind =]
theorem mem_biseasonalFiniteSurvivalEvent {u κ T : ℕ} {Ω : Type*} {Z : ℕ → Ω → ℕ} {ω : Ω} :
    ω ∈ biseasonalFiniteSurvivalEvent u κ T Z ↔
      ∀ t, 1 ≤ t → t ≤ T → 0 < biseasonalSurplus u κ Z t ω := by
  simp [biseasonalFiniteSurvivalEvent_def]

/-- At horizon `T = 0`, the finite-time survival event is vacuously `Set.univ`. -/
@[simp, grind =] theorem biseasonalFiniteSurvivalEvent_zero (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalFiniteSurvivalEvent u κ 0 Z = Set.univ := by simp [biseasonalFiniteSurvivalEvent_def]

/-- One-step intersection decomposition for `biseasonalFiniteSurvivalEvent` at `T + 1`. -/
theorem biseasonalFiniteSurvivalEvent_succ (u κ T : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalFiniteSurvivalEvent u κ (T + 1) Z =
      biseasonalFiniteSurvivalEvent u κ T Z ∩ {ω | 0 < biseasonalSurplus u κ Z (T + 1) ω} := by
  ext ω; simp only [mem_biseasonalFiniteSurvivalEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun t ht1 htT ↦ h t ht1 (by omega), h (T + 1) (by omega) le_rfl⟩, ?_⟩
  rintro ⟨hT, hsucc⟩ t ht1 ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hsucc
  · exact hT t ht1 (Nat.lt_succ_iff.mp hlt)

/-- The ultimate-time survival event $\bigcap_{t \ge 1} \{W(t) > 0\}$. -/
def biseasonalSurvivalEvent (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) : Set Ω :=
  ⋂ t : {t : ℕ // 1 ≤ t}, {ω | 0 < biseasonalSurplus u κ Z t.1 ω}

/-- Defining formula for `biseasonalSurvivalEvent`. -/
theorem biseasonalSurvivalEvent_def (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z =
      ⋂ t : {t : ℕ // 1 ≤ t}, {ω | 0 < biseasonalSurplus u κ Z t.1 ω} := by rfl

/-- Membership characterization for `biseasonalSurvivalEvent`. -/
@[simp, grind =] theorem mem_biseasonalSurvivalEvent {u κ : ℕ} {Ω : Type*} {Z : ℕ → Ω → ℕ} {ω : Ω} :
    ω ∈ biseasonalSurvivalEvent u κ Z ↔ ∀ t, 1 ≤ t → 0 < biseasonalSurplus u κ Z t ω := by
  simp [biseasonalSurvivalEvent_def]

/-- Bounded-intersection representation of `biseasonalSurvivalEvent`. -/
theorem biseasonalSurvivalEvent_eq_biInter (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z =
      ⋂ (t : ℕ) (_ : 1 ≤ t), {ω | 0 < biseasonalSurplus u κ Z t ω} := by ext ω; simp

/-- Representation of `biseasonalSurvivalEvent` via positive-horizon finite-time events. -/
theorem biseasonalSurvivalEvent_eq_iInter_subtype_finite (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z =
      ⋂ T : {T : ℕ // 1 ≤ T}, biseasonalFiniteSurvivalEvent u κ T.1 Z := by
  ext ω
  simp only [mem_biseasonalSurvivalEvent, Set.mem_iInter, mem_biseasonalFiniteSurvivalEvent,
    Subtype.forall]
  exact ⟨fun h T _ t ht1 _ ↦ h t ht1, fun h t ht1 ↦ h t ht1 t ht1 le_rfl⟩

/-- Representation of `biseasonalSurvivalEvent` via horizons `T + 1`. -/
theorem biseasonalSurvivalEvent_eq_iInter_succ (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z =
      ⋂ T : ℕ, biseasonalFiniteSurvivalEvent u κ (T + 1) Z := by
  ext ω
  simp only [mem_biseasonalSurvivalEvent, Set.mem_iInter, mem_biseasonalFiniteSurvivalEvent]
  exact ⟨fun h T t ht1 _ ↦ h t ht1, fun h t ht1 ↦ h (t - 1) t ht1 (by omega)⟩

/-- Representation of `biseasonalSurvivalEvent` as the intersection over all `T : ℕ`. -/
theorem biseasonalSurvivalEvent_eq_iInter_finite (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z = ⋂ T : ℕ, biseasonalFiniteSurvivalEvent u κ T Z := by
  ext ω
  simp only [mem_biseasonalSurvivalEvent, Set.mem_iInter, mem_biseasonalFiniteSurvivalEvent]
  exact ⟨fun h _ t ht1 _ ↦ h t ht1, fun h t ht1 ↦ h t t ht1 le_rfl⟩

/-- Measurability of `biseasonalFiniteSurvivalEvent` when every claim `Z t` is measurable. -/
theorem measurableSet_biseasonalFiniteSurvivalEvent (u κ T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ t, Measurable (Z t)) :
    MeasurableSet (biseasonalFiniteSurvivalEvent u κ T Z) := by
  rw [biseasonalFiniteSurvivalEvent_def]
  exact Finset.measurableSet_biInter _ fun t _ ↦
    measurableSet_lt measurable_const (measurable_biseasonalSurplus u κ hZ t)

/-- Measurability of `biseasonalSurvivalEvent` when every claim `Z t` is measurable. -/
theorem measurableSet_biseasonalSurvivalEvent (u κ : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ t, Measurable (Z t)) :
    MeasurableSet (biseasonalSurvivalEvent u κ Z) := by
  rw [biseasonalSurvivalEvent_def]
  exact MeasurableSet.iInter fun t ↦
    measurableSet_lt measurable_const (measurable_biseasonalSurplus u κ hZ t.1)

/-- Running-maximum characterization of `biseasonalFiniteSurvivalEvent` for `1 ≤ T`:
$\bigcap_{t=1}^T \{W(t) > 0\} = \{\max_{1 \le t \le T} \sum_{i=1}^t (Z_i - \kappa) < u\}$. -/
theorem biseasonalFiniteSurvivalEvent_eq_sup' (u κ : ℕ) {T : ℕ} (hT : 1 ≤ T) {Ω : Type*}
    (Z : ℕ → Ω → ℕ) :
    biseasonalFiniteSurvivalEvent u κ T Z =
      {ω | (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∑ i ∈ Finset.Icc 1 t, ((Z i ω : ℤ) - (κ : ℤ))) < (u : ℤ)} := by
  ext ω; rw [mem_biseasonalFiniteSurvivalEvent, Set.mem_ofPred_eq, Finset.sup'_lt_iff]
  simp only [Finset.mem_Icc, and_imp, pos_biseasonalSurplus_iff_sum_sub_lt]

/-- Running-supremum characterization of `biseasonalSurvivalEvent` in `EReal`:
$\bigcap_{t \ge 1} \{W(t) > 0\} = \{\sup_{t \ge 1} \sum_{i=1}^t (Z_i - \kappa) < u\}$. -/
theorem biseasonalSurvivalEvent_eq_iSup_ereal (u κ : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) :
    biseasonalSurvivalEvent u κ Z =
      {ω | (⨆ t : {t : ℕ // 1 ≤ t},
        (((∑ i ∈ Finset.Icc 1 t.1, ((Z i ω : ℤ) - (κ : ℤ)) : ℤ) : ℝ) : EReal)) <
        (u : EReal)} := by
  ext ω; rw [mem_biseasonalSurvivalEvent, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hle :
        (⨆ t : {t : ℕ // 1 ≤ t},
          (((∑ i ∈ Finset.Icc 1 t.1, ((Z i ω : ℤ) - (κ : ℤ)) : ℤ) : ℝ) : EReal)) ≤
          ((((u : ℤ) - 1 : ℤ) : ℝ) : EReal) := by
      refine iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr ?_)
      have ht := pos_biseasonalSurplus_iff_sum_sub_lt.mp (h t.1 t.2); omega
    have hlt_u : ((((u : ℤ) - 1 : ℤ) : ℝ) : EReal) < (u : EReal) := by
      rw [← EReal.coe_natCast, EReal.coe_lt_coe_iff]; push_cast; linarith
    exact hle.trans_lt hlt_u
  · intro h t ht1
    rw [pos_biseasonalSurplus_iff_sum_sub_lt]
    have hle := le_iSup
      (fun s : {s : ℕ // 1 ≤ s} ↦
        (((∑ i ∈ Finset.Icc 1 s.1, ((Z i ω : ℤ) - (κ : ℤ)) : ℤ) : ℝ) : EReal))
      ⟨t, ht1⟩
    have hlt := hle.trans_lt h
    rw [← EReal.coe_natCast, EReal.coe_lt_coe_iff] at hlt
    exact Int.cast_lt.mp (by simpa only [Int.cast_natCast] using hlt)

/-- Finite-time survival probability $\varphi(u, T)$ of the bi-seasonal discrete-time risk model. -/
noncomputable def biseasonalFiniteSurvivalProb (μX μY : Measure ℕ) (κ u T : ℕ) : ℝ :=
  (biseasonalLaw μX μY).real (biseasonalFiniteSurvivalEvent u κ T canonicalClaimSeq)

/-- Defining formula for `biseasonalFiniteSurvivalProb`. -/
theorem biseasonalFiniteSurvivalProb_def (μX μY : Measure ℕ) (κ u T : ℕ) :
    biseasonalFiniteSurvivalProb μX μY κ u T =
      (biseasonalLaw μX μY).real (biseasonalFiniteSurvivalEvent u κ T canonicalClaimSeq) := by rfl

/-- Ultimate-time survival probability $\varphi(u)$ of the bi-seasonal discrete-time risk model. -/
noncomputable def biseasonalSurvivalProb (μX μY : Measure ℕ) (κ u : ℕ) : ℝ :=
  (biseasonalLaw μX μY).real (biseasonalSurvivalEvent u κ canonicalClaimSeq)

/-- Defining formula for `biseasonalSurvivalProb`. -/
theorem biseasonalSurvivalProb_def (μX μY : Measure ℕ) (κ u : ℕ) :
    biseasonalSurvivalProb μX μY κ u =
      (biseasonalLaw μX μY).real (biseasonalSurvivalEvent u κ canonicalClaimSeq) := by rfl

private lemma biseasonalSurplus_shiftSucc_eq (u κ t : ℕ) {Ω : Type*} (Z : ℕ → Ω → ℕ) (ω : Ω) :
    biseasonalSurplus u κ canonicalClaimSeq t (fun k : ℕ ↦ Z (k + 1) ω) =
      biseasonalSurplus u κ Z t ω := by
  simp only [biseasonalSurplus_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_eq : i = (i - 1) + 1 := by have := (Finset.mem_Icc.mp hi).1; omega
  conv_lhs => rw [hi_eq, canonicalClaimSeq_succ]
  rw [← hi_eq]

/-- Law invariance of finite-time survival probabilities across arbitrary probability spaces. -/
theorem IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (u κ T : ℕ) :
    P.real (biseasonalFiniteSurvivalEvent u κ T Z) =
      biseasonalFiniteSurvivalProb μX μY κ u T := by
  have hlaw := hZ.hasLaw_shiftSucc
  have hpre : biseasonalFiniteSurvivalEvent u κ T Z =
      (fun ω (k : ℕ) ↦ Z (k + 1) ω) ⁻¹' biseasonalFiniteSurvivalEvent u κ T canonicalClaimSeq := by
    ext ω; simp [biseasonalSurplus_shiftSucc_eq]
  have hm := measurableSet_biseasonalFiniteSurvivalEvent u κ T measurable_canonicalClaimSeq
  rw [biseasonalFiniteSurvivalProb_def, measureReal_def, measureReal_def, hpre,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm, hlaw.map_eq]

/-- Law invariance of ultimate-time survival probabilities across arbitrary probability spaces. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (u κ : ℕ) :
    P.real (biseasonalSurvivalEvent u κ Z) = biseasonalSurvivalProb μX μY κ u := by
  have hlaw := hZ.hasLaw_shiftSucc
  have hpre : biseasonalSurvivalEvent u κ Z =
      (fun ω (k : ℕ) ↦ Z (k + 1) ω) ⁻¹' biseasonalSurvivalEvent u κ canonicalClaimSeq := by
    ext ω; simp [biseasonalSurplus_shiftSucc_eq]
  have hm := measurableSet_biseasonalSurvivalEvent u κ measurable_canonicalClaimSeq
  rw [biseasonalSurvivalProb_def, measureReal_def, measureReal_def, hpre,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm, hlaw.map_eq]

/-! ### Monotonicity, bounds, and limit $\varphi(\infty)$ -/

/-- Finite-time survival probabilities are nonnegative. -/
theorem biseasonalFiniteSurvivalProb_nonneg (μX μY : Measure ℕ) (κ u T : ℕ) :
    0 ≤ biseasonalFiniteSurvivalProb μX μY κ u T := measureReal_nonneg

/-- Ultimate-time survival probabilities are nonnegative. -/
theorem biseasonalSurvivalProb_nonneg (μX μY : Measure ℕ) (κ u : ℕ) :
    0 ≤ biseasonalSurvivalProb μX μY κ u := measureReal_nonneg

section SurvivalProbBounds
variable (μX μY : Measure ℕ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- At horizon `T = 0`, `biseasonalFiniteSurvivalProb μX μY κ u 0 = 1`. -/
@[simp, grind =] theorem biseasonalFiniteSurvivalProb_zero (κ u : ℕ) :
    biseasonalFiniteSurvivalProb μX μY κ u 0 = 1 := by simp [biseasonalFiniteSurvivalProb_def]

/-- Finite-time survival probabilities are at most `1`. -/
theorem biseasonalFiniteSurvivalProb_le_one (κ u T : ℕ) :
    biseasonalFiniteSurvivalProb μX μY κ u T ≤ 1 :=
  measureReal_le_one_of_prob (biseasonalLaw μX μY) _

/-- Monotonicity of `biseasonalFiniteSurvivalProb` in the initial surplus `u`. -/
theorem biseasonalFiniteSurvivalProb_mono_u (κ T : ℕ) :
    Monotone (fun u ↦ biseasonalFiniteSurvivalProb μX μY κ u T) := by
  intro u v huv; refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_biseasonalFiniteSurvivalEvent] at hω ⊢
  intro t ht1 htT; have hlt := hω t ht1 htT; rw [biseasonalSurplus_def] at hlt ⊢; omega

/-- Antitonicity of `biseasonalFiniteSurvivalProb` in the time horizon `T`. -/
theorem biseasonalFiniteSurvivalProb_antitone_T (κ u : ℕ) :
    Antitone (biseasonalFiniteSurvivalProb μX μY κ u) := by
  intro T₁ T₂ hT; refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_biseasonalFiniteSurvivalEvent] at hω ⊢
  exact fun t ht1 htT₁ ↦ hω t ht1 (htT₁.trans hT)

/-- Ultimate-time survival probabilities are at most `1`. -/
theorem biseasonalSurvivalProb_le_one (κ u : ℕ) : biseasonalSurvivalProb μX μY κ u ≤ 1 :=
  measureReal_le_one_of_prob (biseasonalLaw μX μY) _

/-- Monotonicity $\varphi(u) \le \varphi(v)$ of `biseasonalSurvivalProb` in `u`. -/
theorem biseasonalSurvivalProb_mono (κ : ℕ) : Monotone (biseasonalSurvivalProb μX μY κ) := by
  intro u v huv; refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_biseasonalSurvivalEvent] at hω ⊢
  intro t ht1; have hlt := hω t ht1; rw [biseasonalSurplus_def] at hlt ⊢; omega

/-- For every horizon `T`, $\varphi(u) \le \varphi(u, T)$. -/
theorem biseasonalSurvivalProb_le_finiteSurvivalProb (κ u T : ℕ) :
    biseasonalSurvivalProb μX μY κ u ≤ biseasonalFiniteSurvivalProb μX μY κ u T := by
  refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_biseasonalSurvivalEvent] at hω; rw [mem_biseasonalFiniteSurvivalEvent]
  exact fun t ht1 _ ↦ hω t ht1

/-- Continuity from above: as $T \to \infty$, $\varphi(u, T) \to \varphi(u)$. -/
theorem tendsto_biseasonalFiniteSurvivalProb_atTop (κ u : ℕ) :
    Tendsto (biseasonalFiniteSurvivalProb μX μY κ u) atTop
      (𝓝 (biseasonalSurvivalProb μX μY κ u)) := by
  let A : ℕ → Set (ℕ → ℕ) := fun T ↦ biseasonalFiniteSurvivalEvent u κ T canonicalClaimSeq
  have hA_meas : ∀ T, NullMeasurableSet (A T) (biseasonalLaw μX μY) := fun T ↦
    (measurableSet_biseasonalFiniteSurvivalEvent u κ T
      measurable_canonicalClaimSeq).nullMeasurableSet
  have hA_anti : Antitone A := fun T₁ T₂ hT ω hω ↦ by
    rw [mem_biseasonalFiniteSurvivalEvent] at hω ⊢
    exact fun t ht1 htT₁ ↦ hω t ht1 (htT₁.trans hT)
  have htend := tendsto_measure_iInter_atTop hA_meas hA_anti
    ⟨0, measure_ne_top (biseasonalLaw μX μY) (A 0)⟩
  rw [← biseasonalSurvivalEvent_eq_iInter_finite u κ canonicalClaimSeq] at htend
  exact (ENNReal.tendsto_toReal
    (measure_ne_top (biseasonalLaw μX μY) (biseasonalSurvivalEvent u κ canonicalClaimSeq))).comp
    htend

end SurvivalProbBounds

private lemma biseasonalSurvivalProb_le_one_unconditional (μX μY : Measure ℕ) (κ u : ℕ) :
    biseasonalSurvivalProb μX μY κ u ≤ 1 := by
  by_cases h : IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY
  · obtain ⟨_, _⟩ := h; exact biseasonalSurvivalProb_le_one μX μY κ u
  · have hnot : ¬ ∀ k : ℕ, IsProbabilityMeasure (if Even k then μX else μY) :=
      fun hall ↦ h ⟨by simpa using hall 0, by simpa using hall 1⟩
    have hzero : biseasonalLaw μX μY = 0 := by simp [biseasonalLaw_def, Measure.infinitePi, hnot]
    simp [biseasonalSurvivalProb_def, hzero]

private lemma bddAbove_range_biseasonalSurvivalProb (μX μY : Measure ℕ) (κ : ℕ) :
    BddAbove (Set.range (biseasonalSurvivalProb μX μY κ)) :=
  ⟨1, by rintro _ ⟨u, rfl⟩; exact biseasonalSurvivalProb_le_one_unconditional μX μY κ u⟩

/-- The asymptotic survival limit $\varphi(\infty) = \sup_{u \in \mathbb{N}} \varphi(u)$. -/
noncomputable def biseasonalUltimateLimit (μX μY : Measure ℕ) (κ : ℕ) : ℝ :=
  ⨆ u : ℕ, biseasonalSurvivalProb μX μY κ u

/-- Defining formula for `biseasonalUltimateLimit`. -/
theorem biseasonalUltimateLimit_def (μX μY : Measure ℕ) (κ : ℕ) :
    biseasonalUltimateLimit μX μY κ = ⨆ u : ℕ, biseasonalSurvivalProb μX μY κ u := by rfl

/-- For every `u : ℕ`, $\varphi(u) \le \varphi(\infty)$. -/
theorem biseasonalSurvivalProb_le_ultimateLimit (μX μY : Measure ℕ) (κ u : ℕ) :
    biseasonalSurvivalProb μX μY κ u ≤ biseasonalUltimateLimit μX μY κ :=
  le_ciSup (bddAbove_range_biseasonalSurvivalProb μX μY κ) u

/-- The limit $\varphi(\infty)$ is nonnegative. -/
theorem biseasonalUltimateLimit_nonneg (μX μY : Measure ℕ) (κ : ℕ) :
    0 ≤ biseasonalUltimateLimit μX μY κ :=
  (biseasonalSurvivalProb_nonneg μX μY κ 0).trans
    (biseasonalSurvivalProb_le_ultimateLimit μX μY κ 0)

/-- The limit $\varphi(\infty)$ is at most `1`. -/
theorem biseasonalUltimateLimit_le_one (μX μY : Measure ℕ) (κ : ℕ) :
    biseasonalUltimateLimit μX μY κ ≤ 1 :=
  ciSup_le fun u ↦ biseasonalSurvivalProb_le_one_unconditional μX μY κ u

/-- Monotone convergence $\lim_{u \to \infty} \varphi(u) = \varphi(\infty)$. -/
theorem tendsto_biseasonalSurvivalProb_atTop (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (κ : ℕ) :
    Tendsto (biseasonalSurvivalProb μX μY κ) atTop (𝓝 (biseasonalUltimateLimit μX μY κ)) :=
  tendsto_atTop_ciSup (biseasonalSurvivalProb_mono μX μY κ)
    (bddAbove_range_biseasonalSurvivalProb μX μY κ)

/-! ### Support scenarios `s.1`–`s.3` for $s_0 = s_1 = 0, s_2 > 0$ -/

/-- Support scenario `s.1`: $x_0 = 0$, $y_0 = 0$, $x_1 > 0$, $y_1 > 0$. -/
def IsScenarioS1 (μX μY : Measure ℕ) : Prop :=
  natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ 0 < natPMF μX 1 ∧ 0 < natPMF μY 1

/-- Support scenario `s.2`: $x_0 > 0$, $y_0 = 0$, $y_1 = 0$, $y_2 > 0$. -/
def IsScenarioS2 (μX μY : Measure ℕ) : Prop :=
  0 < natPMF μX 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ 0 < natPMF μY 2

/-- Support scenario `s.3`: $x_0 = 0$, $y_0 > 0$, $x_1 = 0$, $x_2 > 0$. -/
def IsScenarioS3 (μX μY : Measure ℕ) : Prop :=
  natPMF μX 0 = 0 ∧ 0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧ 0 < natPMF μX 2

/-- Defining equality for `IsScenarioS1`. -/
theorem isScenarioS1_def (μX μY : Measure ℕ) : IsScenarioS1 μX μY =
    (natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ 0 < natPMF μX 1 ∧ 0 < natPMF μY 1) := by rfl

/-- Defining equality for `IsScenarioS2`. -/
theorem isScenarioS2_def (μX μY : Measure ℕ) : IsScenarioS2 μX μY =
    (0 < natPMF μX 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ 0 < natPMF μY 2) := by rfl

/-- Defining equality for `IsScenarioS3`. -/
theorem isScenarioS3_def (μX μY : Measure ℕ) : IsScenarioS3 μX μY =
    (natPMF μX 0 = 0 ∧ 0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧ 0 < natPMF μX 2) := by rfl

/-- Simp characterization of `IsScenarioS1`. -/
@[simp, grind =] theorem isScenarioS1_iff (μX μY : Measure ℕ) : IsScenarioS1 μX μY ↔
    natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ 0 < natPMF μX 1 ∧ 0 < natPMF μY 1 := by rfl

/-- Simp characterization of `IsScenarioS2`. -/
@[simp, grind =] theorem isScenarioS2_iff (μX μY : Measure ℕ) : IsScenarioS2 μX μY ↔
    0 < natPMF μX 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ 0 < natPMF μY 2 := by rfl

/-- Simp characterization of `IsScenarioS3`. -/
@[simp, grind =] theorem isScenarioS3_iff (μX μY : Measure ℕ) : IsScenarioS3 μX μY ↔
    natPMF μX 0 = 0 ∧ 0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧ 0 < natPMF μX 2 := by rfl

/-- Scenarios `s.1` and `s.2` are mutually exclusive. -/
theorem IsScenarioS1.not_isScenarioS2 {μX μY : Measure ℕ} (h : IsScenarioS1 μX μY) :
    ¬ IsScenarioS2 μX μY := fun h2 ↦ h2.1.ne' h.1

/-- Scenarios `s.1` and `s.3` are mutually exclusive. -/
theorem IsScenarioS1.not_isScenarioS3 {μX μY : Measure ℕ} (h : IsScenarioS1 μX μY) :
    ¬ IsScenarioS3 μX μY := fun h3 ↦ h3.2.1.ne' h.2.1

/-- Scenarios `s.2` and `s.3` are mutually exclusive. -/
theorem IsScenarioS2.not_isScenarioS3 {μX μY : Measure ℕ} (h : IsScenarioS2 μX μY) :
    ¬ IsScenarioS3 μX μY := fun h3 ↦ h.1.ne' h3.1

/-- Exhaustive decomposition of $s_0 = s_1 = 0, s_2 > 0$ into scenarios `s.1`, `s.2`, and `s.3`. -/
theorem natPMF_conv_two_pos_iff_scenarios (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    natPMF (μX ∗ μY) 0 = 0 ∧ natPMF (μX ∗ μY) 1 = 0 ∧ 0 < natPMF (μX ∗ μY) 2 ↔
      IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY ∨ IsScenarioS3 μX μY := by
  rw [natPMF_conv_zero, natPMF_conv_one, natPMF_conv_two]
  have hx0 := natPMF_nonneg μX 0; have hx1 := natPMF_nonneg μX 1; have hx2 := natPMF_nonneg μX 2
  have hy0 := natPMF_nonneg μY 0; have hy1 := natPMF_nonneg μY 1; have hy2 := natPMF_nonneg μY 2
  constructor
  · rintro ⟨hs0, hs1, hs2⟩
    rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_pos
    · rw [← hx0_eq] at hs1 hs2
      rcases eq_or_lt_of_le hy0 with hy0_eq | hy0_pos
      · rw [← hy0_eq] at hs2
        exact Or.inl ⟨hx0_eq.symm, hy0_eq.symm, by nlinarith, by nlinarith⟩
      · have hx1_eq : natPMF μX 1 = 0 := by nlinarith
        exact Or.inr (Or.inr ⟨hx0_eq.symm, hy0_pos, hx1_eq, by nlinarith⟩)
    · have hy0_eq : natPMF μY 0 = 0 := by nlinarith
      have hy1_eq : natPMF μY 1 = 0 := by nlinarith
      exact Or.inr (Or.inl ⟨hx0_pos, hy0_eq, hy1_eq, by nlinarith⟩)
  · rintro (⟨hx0_z, hy0_z, hx1_p, hy1_p⟩ | ⟨hx0_p, hy0_z, hy1_z, hy2_p⟩ |
        ⟨hx0_z, hy0_p, hx1_z, hx2_p⟩)
    · exact ⟨by simp [hx0_z], by simp [hx0_z, hy0_z], by nlinarith⟩
    · exact ⟨by simp [hy0_z], by simp [hy0_z, hy1_z], by nlinarith⟩
    · exact ⟨by simp [hx0_z], by simp [hx0_z, hx1_z], by nlinarith⟩

/-- General convolution difference identity $s_2 - x_2 y_0 = x_0 y_2 + x_1 y_1$. -/
theorem natPMF_conv_two_sub (μX μY : Measure ℕ) [IsFiniteMeasure μX] [IsFiniteMeasure μY] :
    natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 =
      natPMF μX 0 * natPMF μY 2 + natPMF μX 1 * natPMF μY 1 := by rw [natPMF_conv_two]; ring

section ScenarioSSub
variable {μX μY : Measure ℕ} [IsFiniteMeasure μX] [IsFiniteMeasure μY]

/-- Under scenario `s.1`, $s_2 - x_2 y_0 > 0$. -/
theorem IsScenarioS1.sub_pos (h : IsScenarioS1 μX μY) :
    0 < natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 := by
  rw [natPMF_conv_two_sub, h.1]; linarith [mul_pos h.2.2.1 h.2.2.2]

/-- Under scenario `s.2`, $s_2 - x_2 y_0 > 0$. -/
theorem IsScenarioS2.sub_pos (h : IsScenarioS2 μX μY) :
    0 < natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 := by
  rw [natPMF_conv_two_sub, h.2.2.1]; linarith [mul_pos h.1 h.2.2.2]

/-- Under scenario `s.1` or `s.2`, $s_2 - x_2 y_0 > 0$. -/
theorem sub_pos_of_isScenarioS1_or_s2 (h : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) :
    0 < natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 :=
  h.elim IsScenarioS1.sub_pos IsScenarioS2.sub_pos

/-- Under scenario `s.3`, $s_2 - x_2 y_0 = 0$. -/
theorem IsScenarioS3.sub_eq_zero (h : IsScenarioS3 μX μY) :
    natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0 = 0 := by
  rw [natPMF_conv_two_sub, h.1, h.2.2.1]; ring

end ScenarioSSub

/-! ### Support scenarios `v.1`–`v.4` for $s_0 = s_1 = s_2 = 0, s_3 > 0$ -/

/-- Support scenario `v.1`: $x_0 = 0$, $y_0 = 0$, $x_1 = 0$, $y_1 > 0$, $x_2 > 0$. -/
def IsScenarioV1 (μX μY : Measure ℕ) : Prop :=
  natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ natPMF μX 1 = 0 ∧ 0 < natPMF μY 1 ∧ 0 < natPMF μX 2

/-- Support scenario `v.2`: $x_0 = 0$, $y_0 = 0$, $y_1 = 0$, $x_1 > 0$, $y_2 > 0$. -/
def IsScenarioV2 (μX μY : Measure ℕ) : Prop :=
  natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ 0 < natPMF μX 1 ∧ 0 < natPMF μY 2

/-- Support scenario `v.3`: $x_0 = 0$, $y_0 > 0$, $x_1 = 0$, $x_2 = 0$, $x_3 > 0$. -/
def IsScenarioV3 (μX μY : Measure ℕ) : Prop :=
  natPMF μX 0 = 0 ∧ 0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧ natPMF μX 2 = 0 ∧ 0 < natPMF μX 3

/-- Support scenario `v.4`: $x_0 > 0$, $y_0 = 0$, $y_1 = 0$, $y_2 = 0$, $y_3 > 0$. -/
def IsScenarioV4 (μX μY : Measure ℕ) : Prop :=
  0 < natPMF μX 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ natPMF μY 2 = 0 ∧ 0 < natPMF μY 3

/-- Defining equality for `IsScenarioV1`. -/
theorem isScenarioV1_def (μX μY : Measure ℕ) : IsScenarioV1 μX μY = (natPMF μX 0 = 0 ∧
    natPMF μY 0 = 0 ∧ natPMF μX 1 = 0 ∧ 0 < natPMF μY 1 ∧ 0 < natPMF μX 2) := by rfl

/-- Defining equality for `IsScenarioV2`. -/
theorem isScenarioV2_def (μX μY : Measure ℕ) : IsScenarioV2 μX μY = (natPMF μX 0 = 0 ∧
    natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ 0 < natPMF μX 1 ∧ 0 < natPMF μY 2) := by rfl

/-- Defining equality for `IsScenarioV3`. -/
theorem isScenarioV3_def (μX μY : Measure ℕ) : IsScenarioV3 μX μY = (natPMF μX 0 = 0 ∧
    0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧ natPMF μX 2 = 0 ∧ 0 < natPMF μX 3) := by rfl

/-- Defining equality for `IsScenarioV4`. -/
theorem isScenarioV4_def (μX μY : Measure ℕ) : IsScenarioV4 μX μY = (0 < natPMF μX 0 ∧
    natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧ natPMF μY 2 = 0 ∧ 0 < natPMF μY 3) := by rfl

/-- Simp characterization of `IsScenarioV1`. -/
@[simp, grind =] theorem isScenarioV1_iff (μX μY : Measure ℕ) : IsScenarioV1 μX μY ↔
    natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ natPMF μX 1 = 0 ∧
      0 < natPMF μY 1 ∧ 0 < natPMF μX 2 := by rfl

/-- Simp characterization of `IsScenarioV2`. -/
@[simp, grind =] theorem isScenarioV2_iff (μX μY : Measure ℕ) : IsScenarioV2 μX μY ↔
    natPMF μX 0 = 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧
      0 < natPMF μX 1 ∧ 0 < natPMF μY 2 := by rfl

/-- Simp characterization of `IsScenarioV3`. -/
@[simp, grind =] theorem isScenarioV3_iff (μX μY : Measure ℕ) : IsScenarioV3 μX μY ↔
    natPMF μX 0 = 0 ∧ 0 < natPMF μY 0 ∧ natPMF μX 1 = 0 ∧
      natPMF μX 2 = 0 ∧ 0 < natPMF μX 3 := by rfl

/-- Simp characterization of `IsScenarioV4`. -/
@[simp, grind =] theorem isScenarioV4_iff (μX μY : Measure ℕ) : IsScenarioV4 μX μY ↔
    0 < natPMF μX 0 ∧ natPMF μY 0 = 0 ∧ natPMF μY 1 = 0 ∧
      natPMF μY 2 = 0 ∧ 0 < natPMF μY 3 := by rfl

/-- Scenarios `v.1` and `v.2` are mutually exclusive. -/
theorem IsScenarioV1.not_isScenarioV2 {μX μY : Measure ℕ} (h : IsScenarioV1 μX μY) :
    ¬ IsScenarioV2 μX μY := fun h2 ↦ h2.2.2.2.1.ne' h.2.2.1

/-- Scenarios `v.1` and `v.3` are mutually exclusive. -/
theorem IsScenarioV1.not_isScenarioV3 {μX μY : Measure ℕ} (h : IsScenarioV1 μX μY) :
    ¬ IsScenarioV3 μX μY := fun h3 ↦ h3.2.1.ne' h.2.1

/-- Scenarios `v.1` and `v.4` are mutually exclusive. -/
theorem IsScenarioV1.not_isScenarioV4 {μX μY : Measure ℕ} (h : IsScenarioV1 μX μY) :
    ¬ IsScenarioV4 μX μY := fun h4 ↦ h4.1.ne' h.1

/-- Scenarios `v.2` and `v.3` are mutually exclusive. -/
theorem IsScenarioV2.not_isScenarioV3 {μX μY : Measure ℕ} (h : IsScenarioV2 μX μY) :
    ¬ IsScenarioV3 μX μY := fun h3 ↦ h3.2.1.ne' h.2.1

/-- Scenarios `v.2` and `v.4` are mutually exclusive. -/
theorem IsScenarioV2.not_isScenarioV4 {μX μY : Measure ℕ} (h : IsScenarioV2 μX μY) :
    ¬ IsScenarioV4 μX μY := fun h4 ↦ h4.1.ne' h.1

/-- Scenarios `v.3` and `v.4` are mutually exclusive. -/
theorem IsScenarioV3.not_isScenarioV4 {μX μY : Measure ℕ} (h : IsScenarioV3 μX μY) :
    ¬ IsScenarioV4 μX μY := fun h4 ↦ h4.1.ne' h.1

/-- Exhaustive decomposition of $s_0 = s_1 = s_2 = 0, s_3 > 0$ into scenarios `v.1`–`v.4`. -/
theorem natPMF_conv_three_pos_iff_scenarios (μX μY : Measure ℕ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    natPMF (μX ∗ μY) 0 = 0 ∧ natPMF (μX ∗ μY) 1 = 0 ∧
        natPMF (μX ∗ μY) 2 = 0 ∧ 0 < natPMF (μX ∗ μY) 3 ↔
      IsScenarioV1 μX μY ∨ IsScenarioV2 μX μY ∨ IsScenarioV3 μX μY ∨ IsScenarioV4 μX μY := by
  rw [natPMF_conv_zero, natPMF_conv_one, natPMF_conv_two, natPMF_conv_three]
  have hx0 := natPMF_nonneg μX 0; have hx1 := natPMF_nonneg μX 1
  have hx2 := natPMF_nonneg μX 2; have hx3 := natPMF_nonneg μX 3
  have hy0 := natPMF_nonneg μY 0; have hy1 := natPMF_nonneg μY 1
  have hy2 := natPMF_nonneg μY 2; have hy3 := natPMF_nonneg μY 3
  constructor
  · rintro ⟨hs0, hs1, hs2, hs3⟩
    rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_pos
    · rw [← hx0_eq] at hs1 hs2 hs3
      rcases eq_or_lt_of_le hy0 with hy0_eq | hy0_pos
      · rw [← hy0_eq] at hs2 hs3
        rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
        · rw [← hx1_eq] at hs3
          exact Or.inl ⟨hx0_eq.symm, hy0_eq.symm, hx1_eq.symm, by nlinarith, by nlinarith⟩
        · have hy1_eq : natPMF μY 1 = 0 := by nlinarith
          rw [hy1_eq] at hs3
          exact Or.inr (Or.inl ⟨hx0_eq.symm, hy0_eq.symm, hy1_eq, hx1_pos, by nlinarith⟩)
      · have hx1_eq : natPMF μX 1 = 0 := by nlinarith
        have hx2_eq : natPMF μX 2 = 0 := by nlinarith
        exact Or.inr (Or.inr (Or.inl ⟨hx0_eq.symm, hy0_pos, hx1_eq, hx2_eq, by nlinarith⟩))
    · have hy0_eq : natPMF μY 0 = 0 := by nlinarith
      have hy1_eq : natPMF μY 1 = 0 := by nlinarith
      have hy2_eq : natPMF μY 2 = 0 := by nlinarith
      exact Or.inr (Or.inr (Or.inr ⟨hx0_pos, hy0_eq, hy1_eq, hy2_eq, by nlinarith⟩))
  · rintro (⟨hx0_z, hy0_z, hx1_z, hy1_p, hx2_p⟩ | ⟨hx0_z, hy0_z, hy1_z, hx1_p, hy2_p⟩ |
        ⟨hx0_z, hy0_p, hx1_z, hx2_z, hx3_p⟩ | ⟨hx0_p, hy0_z, hy1_z, hy2_z, hy3_p⟩)
    · exact ⟨by simp [hx0_z], by simp [hx0_z, hy0_z], by simp [hx0_z, hy0_z, hx1_z], by nlinarith⟩
    · exact ⟨by simp [hx0_z], by simp [hx0_z, hy0_z], by simp [hx0_z, hy0_z, hy1_z], by nlinarith⟩
    · exact ⟨by simp [hx0_z], by simp [hx0_z, hx1_z], by simp [hx0_z, hx1_z, hx2_z], by nlinarith⟩
    · exact ⟨by simp [hy0_z], by simp [hy0_z, hy1_z], by simp [hy0_z, hy1_z, hy2_z], by nlinarith⟩

/-- General convolution difference identity $s_3 - x_3 y_0 = x_0 y_3 + x_1 y_2 + x_2 y_1$. -/
theorem natPMF_conv_three_sub_one (μX μY : Measure ℕ)
    [IsFiniteMeasure μX] [IsFiniteMeasure μY] :
    natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 =
      natPMF μX 0 * natPMF μY 3 + natPMF μX 1 * natPMF μY 2 + natPMF μX 2 * natPMF μY 1 := by
  rw [natPMF_conv_three]; ring

/-- General convolution difference identity $s_3 - x_3 y_0 - x_2 y_1 = x_0 y_3 + x_1 y_2$. -/
theorem natPMF_conv_three_sub_two (μX μY : Measure ℕ)
    [IsFiniteMeasure μX] [IsFiniteMeasure μY] :
    natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 =
      natPMF μX 0 * natPMF μY 3 + natPMF μX 1 * natPMF μY 2 := by rw [natPMF_conv_three]; ring

section ScenarioVSub
variable {μX μY : Measure ℕ} [IsFiniteMeasure μX] [IsFiniteMeasure μY]

/-- Under scenario `v.1`, $s_3 - x_3 y_0 > 0$. -/
theorem IsScenarioV1.sub_one_pos (h : IsScenarioV1 μX μY) :
    0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 := by
  rw [natPMF_conv_three_sub_one, h.1, h.2.2.1]; linarith [mul_pos h.2.2.2.2 h.2.2.2.1]

/-- Under scenario `v.1`, $s_3 - x_3 y_0 - x_2 y_1 = 0$. -/
theorem IsScenarioV1.sub_two_eq_zero (h : IsScenarioV1 μX μY) :
    natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 = 0 := by
  rw [natPMF_conv_three_sub_two, h.1, h.2.2.1]; ring

/-- Under scenario `v.2`, $s_3 - x_3 y_0 > 0$. -/
theorem IsScenarioV2.sub_one_pos (h : IsScenarioV2 μX μY) :
    0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 := by
  rw [natPMF_conv_three_sub_one, h.1, h.2.2.1]; linarith [mul_pos h.2.2.2.1 h.2.2.2.2]

/-- Under scenario `v.2`, $s_3 - x_3 y_0 - x_2 y_1 > 0$. -/
theorem IsScenarioV2.sub_two_pos (h : IsScenarioV2 μX μY) :
    0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 := by
  rw [natPMF_conv_three_sub_two, h.1]; linarith [mul_pos h.2.2.2.1 h.2.2.2.2]

/-- Under scenario `v.3`, $s_3 - x_3 y_0 = 0$. -/
theorem IsScenarioV3.sub_one_eq_zero (h : IsScenarioV3 μX μY) :
    natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 = 0 := by
  rw [natPMF_conv_three_sub_one, h.1, h.2.2.1, h.2.2.2.1]; ring

/-- Under scenario `v.3`, $s_3 - x_3 y_0 - x_2 y_1 = 0$. -/
theorem IsScenarioV3.sub_two_eq_zero (h : IsScenarioV3 μX μY) :
    natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 = 0 := by
  rw [natPMF_conv_three_sub_two, h.1, h.2.2.1]; ring

/-- Under scenario `v.4`, $s_3 - x_3 y_0 > 0$. -/
theorem IsScenarioV4.sub_one_pos (h : IsScenarioV4 μX μY) :
    0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 := by
  rw [natPMF_conv_three_sub_one, h.2.2.1, h.2.2.2.1]; linarith [mul_pos h.1 h.2.2.2.2]

/-- Under scenario `v.4`, $s_3 - x_3 y_0 - x_2 y_1 > 0$. -/
theorem IsScenarioV4.sub_two_pos (h : IsScenarioV4 μX μY) :
    0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1 := by
  rw [natPMF_conv_three_sub_two, h.2.2.2.1]; linarith [mul_pos h.1 h.2.2.2.2]

end ScenarioVSub

end Papers.arxiv_2104_14771
