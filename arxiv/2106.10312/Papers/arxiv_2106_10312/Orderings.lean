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

public import «Papers».arxiv_2106_10312.Basic
public import «Papers».arxiv_2106_10312.Examples

import PaperLib.InformationTheory.Entropy.CumulativePast.Orderings
import PaperLib.Statistics.Survival.Defs
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Stochastic Orderings and Probabilistic Mean-Value Identity (Section 2.1)

Stochastic ordering results from Section 2.1 of *Weighted Fractional Generalized Cumulative Past
Entropy and Its Properties* (`arXiv:2106.10312v2`):
- **Section 2.1 DCX display (`manuscript.tex:327-330`)**: preservation of expected mean remaining
  past score under decreasing convex order `X₁ ≤_dcx X₂` for antitone weight `ψ`
  (`eq2_17_decreasingConvexOrder_score`), together with the Formalization note 4 counterexample
  (`eq2_17_dcx_erratum_counterexample`) refuting `X₁ ≤_dcx X₂ ⇒ CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)`.
- **Proposition 2.3*** (`\label{prop2.3*}`, `manuscript.tex:335-352`): `X₁ ≤_disp X₂` with
  `0 < cdf μ x` on `(0, ∞)` implies `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)` for increasing nonnegative `ψ`
  (`prop2_3_star_dispersiveLe` and bounded-horizon `prop2_3_star_dispersiveLe_bounded`), together
  with the Formalization note 5 counterexample (`prop2_3_star_erratum_counterexample`) documenting
  the omitted `0 < cdf μ` hypothesis and the fixed-finite-horizon `s = 1` failure.
- **Proposition 2.4** (`manuscript.tex:355-360`): `X₁ ≤_hr X₂` with `X₁` or `X₂` DFR implies
  `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)` on `(0, ∞)`.
- **Proposition 2.5** (`\label{prop2.5}`, `manuscript.tex:381-393`): probabilistic mean-value
  identity `CPE_γ^ψ(X₁) = E[τ_γ^ψ(X₂)] + E[(τ_γ^ψ)'(V)] (E[X₁] - E[X₂])` under `X₁ ≤_st X₂`
  with finite unequal means (`Integrable id μ₁`, `Integrable id μ₂`), `E[X₁] < E[X₂]`,
  `0 ≤ k_V(x)` (`manuscript.tex:388`), and lower bound `CPE_γ^ψ(X₁) ≥ E[τ_γ^ψ(X₂)]`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Section 2.1 (`manuscript.tex:326-397`).

## Formalization notes

- **Formalization note 4 (`manuscript.tex:327-330`)**: claims
  `X₁ ≤_dcx X₂ ⇒ E[τ_γ^ψ(X₁)] ≤ E[τ_γ^ψ(X₂)] ⇒ CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)` for decreasing `ψ`,
  whereas `E[τ_{1,γ}^ψ(X₂)]` uses `K₁` rather than `K₂` (`eq2_17_decreasingConvexOrder_score`).
  Refuted for `X₁ ~ Unif(1, 5)`, `X₂ ~ Unif(0, 1)`, `ψ(x) = 1 + exp(-x)`, `γ = 1` in
  `eq2_17_dcx_erratum_counterexample`.
- **Formalization note 5 (Proposition 2.3*, `manuscript.tex:335-352`)**: asserts
  `X₁ ≤_disp X₂ ⇒ X₁ ≤_st X₂` on `[0, ∞)` without assuming common left support
  (`∀ x > 0, 0 < K₁(x)`), and states the fixed horizon `(0, s)` conclusion
  (`prop2_3_star_erratum_counterexample`).
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Decreasing Convex Order, Dispersive Order, and Hazard Rate Order -/

/-- Section 2.1 DCX display (`manuscript.tex:327-330`, repaired inequality): if `X₁ ≤_dcx X₂`
on `[0, ∞)` and `ψ ≥ 0` is antitone on `supportInterval s`, then
`CPE_γ^ψ(X₁) = E[τ_{1,γ}^ψ(X₁)] ≤ E[τ_{1,γ}^ψ(X₂)]`. -/
theorem eq2_17_decreasingConvexOrder_score {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hdcx : decreasingConvexOrder μ ν)
    (hν0 : ν (Set.Iio 0) = 0) (hμ0' : μ (Set.Iic 0) = 0)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {s : ℝ≥0∞}
    (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hψ_anti : AntitoneOn ψ (supportInterval s))
    (hcdf_pos : ∀ x ∈ supportInterval s, 0 < cdf μ x)
    {γ : ℝ} (hγ : 0 < γ)
    (hint : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) (supportInterval s))
    (hint_cpe : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s))
    (hint_μ : Integrable (meanRemainingPastScore μ ψ γ s) μ)
    (hint_ν : Integrable (meanRemainingPastScore μ ψ γ s) ν) :
    wfCumPastEntropy μ ψ γ s ≤ ∫ u, meanRemainingPastScore μ ψ γ s u ∂ν := by
  have hμ0 : μ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμ0'
  rw [wfCumPastEntropy_eq_expectation_score hμ0' hψ_meas hψ_nn hγ hint_cpe]
  have hmean_eq : meanRemainingPastScore μ ψ γ s =
      InformationTheory.meanRemainingPastScore μ ψ γ s :=
    funext fun u ↦ meanRemainingPastScore_def μ ψ γ s u
  have hanti : AntitoneOn (meanRemainingPastScore μ ψ γ s) (Set.Ici 0) := by
    rw [hmean_eq]
    exact InformationTheory.antitoneOn_meanRemainingPastScore (by linarith) hψ_nn hint
  have hconv : ConvexOn ℝ (Set.Ici 0) (meanRemainingPastScore μ ψ γ s) := by
    rw [hmean_eq]
    exact InformationTheory.convexOn_meanRemainingPastScore hγ.le hψ_nn hψ_anti hcdf_pos hint
  rw [decreasingConvexOrder_def] at hdcx
  exact hdcx.integral_le_of_nonneg hμ0 hν0 hanti hconv hint_μ hint_ν

/-- Counterexample (Formalization note 4, `manuscript.tex:327-330`): for `X₁ ~ Unif(1, 5)`,
`X₂ ~ Unif(0, 1)`, strictly decreasing positive weight `ψ(x) = 1 + exp(-x)`, and `γ = 1` on
`(0, 6)` (or `(0, ∞)`), `X₁ ≤_dcx X₂` holds because `X₂ ≤_st X₁`, yet
`CPE_1^ψ(X₂) ≤ 1 / 2 < 1 ≤ CPE_1^ψ(X₁)`, refuting `X₁ ≤_dcx X₂ ⇒ CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)`. -/
theorem eq2_17_dcx_erratum_counterexample :
    let μ := TauCeti.Probability.uniformMeasure 1 5
    let ν := TauCeti.Probability.uniformMeasure 0 1
    let ψ : ℝ → ℝ := fun x ↦ 1 + Real.exp (-x)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    μ (Set.Iio 0) = 0 ∧ ν (Set.Iio 0) = 0 ∧
    μ (Set.Ioi 6) = 0 ∧ ν (Set.Ioi 6) = 0 ∧
    StrictAnti ψ ∧ (∀ x : ℝ, 0 < ψ x) ∧
    decreasingConvexOrder μ ν ∧
    wfCumPastEntropy ν ψ 1 (ENNReal.ofReal 6) < wfCumPastEntropy μ ψ 1 (ENNReal.ofReal 6) := by
  intro μ ν ψ
  have hprob_μ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have hprob_ν : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  have hμ0 : μ (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc 1 5 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (by linarith [hx.2.1]) hx.1
    simp [hemp]
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr hx.2.1.le hx.1
    simp [hemp]
  have hμ6 : μ (Set.Ioi 6) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Ioi (6 : ℝ) ∩ Set.Ioc 1 5 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (by linarith [hx.2.2]) hx.1
    simp [hemp]
  have hν6 : ν (Set.Ioi 6) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Ioi (6 : ℝ) ∩ Set.Ioc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (by linarith [hx.2.2]) hx.1
    simp [hemp]
  have hψ_anti : StrictAnti ψ := fun x y hxy ↦ by
    dsimp [ψ]; linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  have hψ_pos : ∀ x : ℝ, 0 < ψ x := fun x ↦ by dsimp [ψ]; positivity
  have hfm_unif : ∀ a b : ℝ, a < b →
      HasFiniteFirstMoment (TauCeti.Probability.uniformMeasure a b) := fun a b hab ↦ by
    have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
    refine ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    exact continuous_id.integrableOn_Ioc.smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  have hst_rev : ProbabilityTheory.IsStochasticallyDominated ν μ := by
    rw [ProbabilityTheory.isStochasticallyDominated_iff_cdf_le]
    intro x
    rcases le_or_gt x 1 with hx1 | hx1
    · have hcdf_μ : cdf μ x = 0 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 : ℝ) < 5), ite_eq_left hx1]
      rw [hcdf_μ]
      exact cdf_nonneg ν x
    · have hcdf_ν : cdf ν x = 1 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1),
          ite_eq_right (not_le.mpr (zero_lt_one.trans hx1)), ite_eq_left hx1.le]
      rw [hcdf_ν]
      exact cdf_le_one μ x
  have hdcx : decreasingConvexOrder μ ν := by
    rw [decreasingConvexOrder_def]
    exact hst_rev.isDecreasingConvexOrder (hfm_unif 1 5 (by norm_num)) (hfm_unif 0 1 (by norm_num))
  have htop_μ : wfCumPastEntropy μ ψ 1 (ENNReal.ofReal 6) = wfCumPastEntropy μ ψ 1 ⊤ := by
    rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
      ← InformationTheory.weightedFracCumPastEntropy_def,
      ← InformationTheory.weightedFracCumPastEntropy_def]
    exact InformationTheory.weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hμ6 ψ
      one_ne_zero le_rfl
  have htop_ν : wfCumPastEntropy ν ψ 1 (ENNReal.ofReal 6) = wfCumPastEntropy ν ψ 1 ⊤ := by
    rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
      ← InformationTheory.weightedFracCumPastEntropy_def,
      ← InformationTheory.weightedFracCumPastEntropy_def]
    exact InformationTheory.weightedFracCumPastEntropy_eq_top_of_measure_Ioi_eq_zero hν6 ψ
      one_ne_zero le_rfl
  have hbase_int : ∫ u in Set.Ioo (0 : ℝ) 1, u * (-Real.log u) ^ (1 : ℝ) = 1 / 4 := by
    have h1 := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (β := 1) (γ := 1)
      (by norm_num) zero_lt_one
    have hgam : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, inv_one]
    rw [hgam, one_mul] at h1
    convert h1 using 2
    · norm_num [Real.rpow_one]
    · rw [show ((1 : ℝ) + 1) ^ (-((1 : ℝ) + 1)) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by
        rw [Real.rpow_neg (by norm_num)]; norm_num]
      norm_num
  have hint_base : IntegrableOn (fun u : ℝ ↦ u * (-Real.log u) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
    by_contra hnot
    have h0 := hbase_int.symm.trans (integral_undef hnot)
    norm_num at h0
  have hgam2 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, inv_one]
  have hμ_ge : 1 ≤ wfCumPastEntropy μ ψ 1 (ENNReal.ofReal 6) := by
    rw [htop_μ, wfCumPastEntropy_uniformMeasure zero_le_one (by norm_num : (1 : ℝ) < 5)
      zero_lt_one ψ, hgam2, mul_one, show (5 : ℝ) - 1 = 4 by norm_num]
    have hint_ψμ : IntegrableOn
        (fun u : ℝ ↦ ψ (1 + 4 * u) * u * (-Real.log u) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
      refine (hint_base.const_mul 2).mono' ?_ ?_
      · refine (((continuous_const.add (Real.continuous_exp.comp
            (continuous_const.add (continuous_const.mul continuous_id)).neg)).measurable.mul
          continuous_id.measurable).mul
            ((Real.measurable_log.neg).pow_const 1)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_neg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_neg hu.1 hu.2).le
        have hψ_le : ψ (1 + 4 * u) ≤ 2 := by
          dsimp [ψ]
          linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -(1 + 4 * u) ≤ 0)]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_pos _).le hu.1.le)
          (Real.rpow_nonneg hu_neg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_right hψ_le (mul_nonneg hu.1.le (Real.rpow_nonneg hu_neg _))
    have hmono : ∫ u in Set.Ioo (0 : ℝ) 1, u * (-Real.log u) ^ (1 : ℝ) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, ψ (1 + 4 * u) * u * (-Real.log u) ^ (1 : ℝ) := by
      refine setIntegral_mono_on hint_base hint_ψμ measurableSet_Ioo fun u hu ↦ ?_
      have hu_neg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_neg hu.1 hu.2).le
      have hψ_ge : 1 ≤ ψ (1 + 4 * u) := by
        dsimp [ψ]; linarith [Real.exp_pos (-(1 + 4 * u))]
      calc u * (-Real.log u) ^ (1 : ℝ) = 1 * (u * (-Real.log u) ^ (1 : ℝ)) := (one_mul _).symm
        _ ≤ ψ (1 + 4 * u) * (u * (-Real.log u) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hψ_ge (mul_nonneg hu.1.le (Real.rpow_nonneg hu_neg _))
        _ = ψ (1 + 4 * u) * u * (-Real.log u) ^ (1 : ℝ) := by ring
    linarith [hbase_int]
  have hν_le : wfCumPastEntropy ν ψ 1 (ENNReal.ofReal 6) ≤ 1 / 2 := by
    rw [htop_ν, wfCumPastEntropy_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 1)
      zero_lt_one ψ, hgam2, sub_zero, one_mul, one_mul]
    have hint_ψν : IntegrableOn
        (fun u : ℝ ↦ ψ (0 + 1 * u) * u * (-Real.log u) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
      refine (hint_base.const_mul 2).mono' ?_ ?_
      · refine (((continuous_const.add (Real.continuous_exp.comp
            (continuous_const.add (continuous_const.mul continuous_id)).neg)).measurable.mul
          continuous_id.measurable).mul
            ((Real.measurable_log.neg).pow_const 1)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_neg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_neg hu.1 hu.2).le
        have hψ_le : ψ (0 + 1 * u) ≤ 2 := by
          dsimp [ψ]
          linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -(0 + 1 * u) ≤ 0)]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_pos _).le hu.1.le)
          (Real.rpow_nonneg hu_neg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_right hψ_le (mul_nonneg hu.1.le (Real.rpow_nonneg hu_neg _))
    have hmono : ∫ u in Set.Ioo (0 : ℝ) 1, ψ (0 + 1 * u) * u * (-Real.log u) ^ (1 : ℝ) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 * (u * (-Real.log u) ^ (1 : ℝ)) := by
      refine setIntegral_mono_on hint_ψν (hint_base.const_mul 2) measurableSet_Ioo fun u hu ↦ ?_
      have hu_neg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_neg hu.1 hu.2).le
      have hψ_le : ψ (0 + 1 * u) ≤ 2 := by
        dsimp [ψ]
        linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -(0 + 1 * u) ≤ 0)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hψ_le (mul_nonneg hu.1.le (Real.rpow_nonneg hu_neg _))
    rw [integral_const_mul, hbase_int] at hmono
    linarith
  exact ⟨hprob_μ, hprob_ν, hμ0, hν0, hμ6, hν6, hψ_anti, hψ_pos, hdcx, by linarith⟩

private lemma wfCumPastEntropy_le_of_dispersive_stoch {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hdisp : ProbabilityTheory.DispersiveLe μ ν) (hst : ProbabilityTheory.StochOrderLe μ ν)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) (Set.Ioi 0)) :
    wfCumPastEntropy μ ψ γ ⊤ ≤ wfCumPastEntropy ν ψ γ ⊤ := by
  rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def]
  exact InformationTheory.weightedFracCumPastEntropy_le_of_dispersiveLe_of_stochOrderLe
    hμ0 hν0 hdisp hst hψ_meas hψ_nn hψ_mono hγ hν_int

private lemma stochOrderLe_of_hazardRateLe_nullSingleton {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : ProbabilityTheory.HazardRateLe μ ν) : ProbabilityTheory.StochOrderLe μ ν :=
  ProbabilityTheory.stochOrderLe_of_hazardRateLe hμ0 hν0
    (ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero
      (by rw [← Set.Iio_union_right, measure_union_null hμ0 (measure_singleton 0)]))
    (ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero
      (by rw [← Set.Iio_union_right, measure_union_null hν0 (measure_singleton 0)]))
    hhr

/-- Proposition 2.3* (`\label{prop2.3*}`, `manuscript.tex:335-352`): for nonnegative probability
laws `μ, ν` with `0 < cdf μ x` for all `x > 0` and measurable nonnegative monotone weight `ψ` on
`(0, ∞)`, `X₁ ≤_disp X₂` implies `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)`. -/
theorem prop2_3_star_dispersiveLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hcdf_pos : ∀ x > 0, 0 < cdf μ x) (hdisp : dispersiveLe μ ν)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) (Set.Ioi 0)) :
    wfCumPastEntropy μ ψ γ ⊤ ≤ wfCumPastEntropy ν ψ γ ⊤ := by
  have hdisp' : ProbabilityTheory.DispersiveLe μ ν :=
    ProbabilityTheory.dispersiveLe_iff.mpr ((dispersiveLe_def μ ν).mp hdisp)
  have hst := InformationTheory.stochOrderLe_of_dispersiveLe_of_Iio_zero_of_cdf_pos
    hν0 hcdf_pos hdisp'
  exact wfCumPastEntropy_le_of_dispersive_stoch
    hμ0 hν0 hdisp' hst hψ_meas hψ_nn hψ_mono hγ hν_int

/-- Bounded-horizon Proposition 2.3* (`0 < b < ∞`, `ν (Ioi b) = 0`): when `ν` is supported in
`(0, b]` and `0 < cdf μ x` for all `x > 0`, `X₁ ≤_disp X₂` implies
`CPE_γ^ψ(X₁; b) ≤ CPE_γ^ψ(X₂; b)`. -/
theorem prop2_3_star_dispersiveLe_bounded {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {b : ℝ} (hνb : ν (Set.Ioi b) = 0) (hcdf_pos : ∀ x > 0, 0 < cdf μ x)
    (hdisp : dispersiveLe μ ν) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Set.Ioi 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) (Set.Ioo 0 b)) :
    wfCumPastEntropy μ ψ γ (ENNReal.ofReal b) ≤ wfCumPastEntropy ν ψ γ (ENNReal.ofReal b) := by
  have hdisp' : ProbabilityTheory.DispersiveLe μ ν :=
    ProbabilityTheory.dispersiveLe_iff.mpr ((dispersiveLe_def μ ν).mp hdisp)
  have hst := InformationTheory.stochOrderLe_of_dispersiveLe_of_Iio_zero_of_cdf_pos
    hν0 hcdf_pos hdisp'
  rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def]
  exact InformationTheory.weightedFracCumPastEntropy_ofReal_le_of_measure_Ioi_eq_zero
    hμ0 hν0 hνb hdisp' hst hψ_meas hψ_nn hψ_mono hγ hν_int

private lemma dispersiveLe_uniformMeasure {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hlen : b - a ≤ d - c) :
    dispersiveLe (TauCeti.Probability.uniformMeasure a b)
      (TauCeti.Probability.uniformMeasure c d) := by
  rw [dispersiveLe_def]
  intro u v hu0 huv hv1
  rw [TauCeti.Probability.quantile_uniformMeasure hab ⟨hu0, huv.trans hv1⟩,
    TauCeti.Probability.quantile_uniformMeasure hab ⟨hu0.trans huv, hv1⟩,
    TauCeti.Probability.quantile_uniformMeasure hcd ⟨hu0, huv.trans hv1⟩,
    TauCeti.Probability.quantile_uniformMeasure hcd ⟨hu0.trans huv, hv1⟩]
  nlinarith

private lemma uniformMeasure_Iio_zero_null {a b : ℝ} (ha : 0 ≤ a) :
    TauCeti.Probability.uniformMeasure a b (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc a b = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (ha.trans hx.2.1.le) hx.1
  simp [hemp]

/-- Counterexample for Proposition 2.3* (Formalization note 5, `manuscript.tex:335-352`):
1. Omitting `∀ x > 0, 0 < K₁(x)`: `μ₁ = Unif(10, 11)` and `ν₁ = Unif(0, 2)` satisfy
   `μ₁ ≤_disp ν₁`, yet `¬ (μ₁ ≤_st ν₁)` and `CPE_1^x(ν₁) = 4/9 < 47/18 = CPE_1^x(μ₁)`.
2. Fixed finite horizon `s = 1`: even with `0 < K₁(x)` for all `x > 0`, `μ₂ = Unif(0, 1)` and
   `ν₂ = Unif(0, 100)` satisfy `μ₂ ≤_disp ν₂` and `μ₂ ≤_st ν₂`, yet at `s = 1`, `ψ ≡ 1`, `γ = 1`,
   `CPE_1^1(ν₂; 1) ≤ 11/400 < 1/4 = CPE_1^1(μ₂; 1)`. -/
theorem prop2_3_star_erratum_counterexample :
    let μ₁ := TauCeti.Probability.uniformMeasure 10 11
    let ν₁ := TauCeti.Probability.uniformMeasure 0 2
    let μ₂ := TauCeti.Probability.uniformMeasure 0 1
    let ν₂ := TauCeti.Probability.uniformMeasure 0 100
    (IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      μ₁ (Set.Iio 0) = 0 ∧ ν₁ (Set.Iio 0) = 0 ∧
      dispersiveLe μ₁ ν₁ ∧ ¬ stochOrderLe μ₁ ν₁ ∧
      wfCumPastEntropy ν₁ (fun x ↦ x) 1 ⊤ < wfCumPastEntropy μ₁ (fun x ↦ x) 1 ⊤) ∧
    (IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      μ₂ (Set.Iio 0) = 0 ∧ ν₂ (Set.Iio 0) = 0 ∧
      (∀ x > 0, 0 < cdf μ₂ x) ∧ dispersiveLe μ₂ ν₂ ∧ stochOrderLe μ₂ ν₂ ∧
      wfCumPastEntropy ν₂ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) <
        wfCumPastEntropy μ₂ (fun _ ↦ 1) 1 (ENNReal.ofReal 1)) := by
  intro μ₁ ν₁ μ₂ ν₂
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (10 : ℝ) < 11)
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 100)
  have hdisp₁ : dispersiveLe μ₁ ν₁ :=
    dispersiveLe_uniformMeasure (by norm_num) (by norm_num) (by norm_num)
  have hnst₁ : ¬ stochOrderLe μ₁ ν₁ := fun hst ↦ by
    have h1 := (stochOrderLe_def μ₁ ν₁).mp hst 1
    have hcdf_μ : cdf μ₁ 1 = 0 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (10 : ℝ) < 11),
        ite_eq_left (by norm_num)]
    have hcdf_ν : cdf ν₁ 1 = 1 / 2 := by
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 2),
        ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; norm_num
    linarith
  have hm1 : ∫ u in Set.Ioo (0 : ℝ) 1, u * (-Real.log u) ^ (1 : ℝ) = 1 / 4 := by
    have h := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (β := 1) (γ := 1)
      (by norm_num) one_pos
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, inv_one, one_mul,
      Real.rpow_neg (by norm_num), show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
    norm_num at h
    simpa [Real.rpow_one] using h
  have hm2 : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (2 : ℝ) * (-Real.log u) ^ (1 : ℝ) = 1 / 9 := by
    have h := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (β := 2) (γ := 1)
      (by norm_num) one_pos
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, inv_one, one_mul,
      show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_neg (by norm_num),
      show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
    norm_num at h
    simpa using h
  have hint_m1 : IntegrableOn (fun u : ℝ ↦ u * (-Real.log u) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
    by_contra hnot; have h0 := hm1.symm.trans (integral_undef hnot); norm_num at h0
  have hint_m2 :
      IntegrableOn (fun u : ℝ ↦ u ^ (2 : ℝ) * (-Real.log u) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
    by_contra hnot; have h0 := hm2.symm.trans (integral_undef hnot); norm_num at h0
  have hgam2 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, inv_one]
  have hcpe_μ₁ : wfCumPastEntropy μ₁ (fun x ↦ x) 1 ⊤ = 47 / 18 := by
    rw [wfCumPastEntropy_uniformMeasure (by norm_num) (by norm_num : (10 : ℝ) < 11) one_pos _,
      hgam2, mul_one, show (11 : ℝ) - 10 = 1 by norm_num, one_mul]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (10 + 1 * u) * u * (-Real.log u) ^ (1 : ℝ) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (10 * (u * (-Real.log u) ^ (1 : ℝ)) + u ^ (2 : ℝ) * (-Real.log u) ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [Real.rpow_two]; ring
    rw [hcongr, integral_add (hint_m1.const_mul 10) hint_m2, integral_const_mul, hm1, hm2]
    norm_num
  have hcpe_ν₁ : wfCumPastEntropy ν₁ (fun x ↦ x) 1 ⊤ = 4 / 9 := by
    rw [wfCumPastEntropy_uniformMeasure le_rfl (by norm_num : (0 : ℝ) < 2) one_pos _,
      hgam2, mul_one, sub_zero]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, (0 + 2 * u) * u * (-Real.log u) ^ (1 : ℝ) =
        ∫ u in Set.Ioo (0 : ℝ) 1, 2 * (u ^ (2 : ℝ) * (-Real.log u) ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [Real.rpow_two]; ring
    rw [hcongr, integral_const_mul, hm2]; norm_num
  have hcdf_pos₂ : ∀ x > 0, 0 < cdf μ₂ x := fun x hx ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1),
      ite_eq_right (not_le.mpr hx)]
    split_ifs with h1 <;> linarith
  have hdisp₂ : dispersiveLe μ₂ ν₂ :=
    dispersiveLe_uniformMeasure (by norm_num) (by norm_num) (by norm_num)
  have hst₂ : stochOrderLe μ₂ ν₂ := (stochOrderLe_def μ₂ ν₂).mpr fun x ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1),
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 100)]
    split_ifs with hx0 hx1 hx100 <;> simp_all <;> linarith
  have hμ₂_val : wfCumPastEntropy μ₂ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) = 1 / 4 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos one_pos, hgam2, one_mul]
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ (1 : ℝ) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u * (-Real.log u) ^ (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hcdf : cdf μ₂ x = x := by
        rw [TauCeti.Probability.cdf_uniformMeasure one_pos, ite_eq_right (not_le.mpr hx.1),
          ite_eq_right (not_le.mpr hx.2)]; ring
      rw [hcdf, one_mul]
    rw [hcongr, hm1]
  have hν₂_val : wfCumPastEntropy ν₂ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) ≤ 11 / 400 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos one_pos, hgam2, one_mul]
    have hlog100 : Real.log 100 < 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (100 : ℝ) < (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (5 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hint_id : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioo 0 1) :=
      continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_lhs : IntegrableOn
        (fun x : ℝ ↦ (1 : ℝ) * cdf ν₂ x * (-Real.log (cdf ν₂ x)) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        (((continuous_const.measurable.mul (monotone_cdf ν₂).measurable).mul
          (((monotone_cdf ν₂).measurable.log.neg).pow_const 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      have hnn : 0 ≤ (1 : ℝ) * cdf ν₂ x * (-Real.log (cdf ν₂ x)) ^ (1 : ℝ) :=
        mul_nonneg (mul_nonneg zero_le_one (cdf_nonneg ν₂ x))
          (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg ν₂ x) 1)
      rw [Real.norm_of_nonneg hnn, one_mul]
      exact InformationTheory.mul_neg_log_rpow_le_one (cdf_nonneg ν₂ x) (cdf_le_one ν₂ x)
        zero_le_one le_rfl
    have hint_rhs : IntegrableOn (fun x : ℝ ↦
        (5 / 100 : ℝ) * x + (1 / 100 : ℝ) * (x * (-Real.log x) ^ (1 : ℝ))) (Set.Ioo 0 1) :=
      (hint_id.const_mul _).add (hint_m1.const_mul _)
    have hmono : ∫ x in Set.Ioo (0 : ℝ) 1,
          (1 : ℝ) * cdf ν₂ x * (-Real.log (cdf ν₂ x)) ^ (1 : ℝ) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1,
          ((5 / 100 : ℝ) * x + (1 / 100 : ℝ) * (x * (-Real.log x) ^ (1 : ℝ))) := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx ↦ ?_
      have hcdf : cdf ν₂ x = x / 100 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 100),
          ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr (by linarith [hx.2]))]
        ring
      rw [hcdf, one_mul, Real.rpow_one, Real.rpow_one,
        Real.log_div hx.1.ne' (by norm_num : (100 : ℝ) ≠ 0)]
      nlinarith [hx.1]
    have hid_val : ∫ x in Set.Ioo (0 : ℝ) 1, x = 1 / 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_id]; norm_num
    rw [integral_add (hint_id.const_mul _) (hint_m1.const_mul _), integral_const_mul,
      integral_const_mul, hid_val, hm1] at hmono
    linarith
  refine ⟨⟨inferInstance, inferInstance, uniformMeasure_Iio_zero_null (by norm_num),
      uniformMeasure_Iio_zero_null le_rfl, hdisp₁, hnst₁, by linarith [hcpe_μ₁, hcpe_ν₁]⟩,
    ⟨inferInstance, inferInstance, uniformMeasure_Iio_zero_null le_rfl,
      uniformMeasure_Iio_zero_null le_rfl, hcdf_pos₂, hdisp₂, hst₂, by linarith [hμ₂_val, hν₂_val]⟩⟩

/-- Proposition 2.4 (`manuscript.tex:355-360`, `X₁` DFR): if `X₁ ≤_hr X₂` and `X₁` has decreasing
failure rate (`IsDFR μ`), then `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)` on `(0, ∞)`. -/
theorem prop2_4_hazardRateLe_isDFR_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : hazardRateLe μ ν) [ProbabilityTheory.IsDFR μ]
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) (Set.Ioi 0)) :
    wfCumPastEntropy μ ψ γ ⊤ ≤ wfCumPastEntropy ν ψ γ ⊤ := by
  have hhr' : ProbabilityTheory.HazardRateLe μ ν := (hazardRateLe_def μ ν).mp hhr
  exact wfCumPastEntropy_le_of_dispersive_stoch hμ0 hν0
    (ProbabilityTheory.dispersiveLe_of_hazardRateLe_of_isDFR_left hμ0 hν0 hhr')
    (stochOrderLe_of_hazardRateLe_nullSingleton hμ0 hν0 hhr')
    hψ_meas hψ_nn hψ_mono hγ hν_int

/-- Proposition 2.4 (`manuscript.tex:355-360`, `X₂` DFR): if `X₁ ≤_hr X₂` and `X₂` has decreasing
failure rate (`IsDFR ν`), then `CPE_γ^ψ(X₁) ≤ CPE_γ^ψ(X₂)` on `(0, ∞)`. -/
theorem prop2_4_hazardRateLe_isDFR_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hhr : hazardRateLe μ ν) [ProbabilityTheory.IsDFR ν]
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hν_int : IntegrableOn (fun x ↦ ψ x * cdf ν x * (-Real.log (cdf ν x)) ^ γ) (Set.Ioi 0)) :
    wfCumPastEntropy μ ψ γ ⊤ ≤ wfCumPastEntropy ν ψ γ ⊤ := by
  have hhr' : ProbabilityTheory.HazardRateLe μ ν := (hazardRateLe_def μ ν).mp hhr
  exact wfCumPastEntropy_le_of_dispersive_stoch hμ0 hν0
    (ProbabilityTheory.dispersiveLe_of_hazardRateLe_of_isDFR_right hμ0 hν0 hhr')
    (stochOrderLe_of_hazardRateLe_nullSingleton hμ0 hν0 hhr')
    hψ_meas hψ_nn hψ_mono hγ hν_int

/-! ### 2. Probabilistic Mean-Value Identity (Proposition 2.5) -/

/-- Derivative `(τ_γ^ψ)'(x) = -(Γ(γ + 1))⁻¹ ψ(x) (-ln K₁(x))^γ` of the mean remaining past
score (Eq. 2.13). -/
def derivMeanRemainingPastScore (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ x : ℝ) : ℝ :=
  -((Real.Gamma (γ + 1))⁻¹ * ψ x * (-Real.log (cdf μ x)) ^ γ)

/-- Density `k_V(x) = (K̄₂(x) - K̄₁(x)) / (E[X₂] - E[X₁])` of the equilibrium/difference random
variable `V` in Proposition 2.5 (`manuscript.tex:388`). -/
def stochOrderDiffDensity (μ₁ μ₂ : Measure ℝ) (x : ℝ) : ℝ :=
  (ProbabilityTheory.survivalFun μ₂ x - ProbabilityTheory.survivalFun μ₁ x) /
    ((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁)

/-- Proposition 2.5 (`\label{prop2.5}`, `manuscript.tex:381-393`): for continuous nonnegative
variables with `X₁ ≤_st X₂` and unequal finite means (`Integrable id μ₁`, `Integrable id μ₂`),
`E[X₁] < E[X₂]`, `0 ≤ k_V(x)` everywhere,
`CPE_γ^ψ(X₁) = E[τ_γ^ψ(X₂)] + E[(τ_γ^ψ)'(V)] * (E[X₁] - E[X₂])`,
and consequently `E[τ_γ^ψ(X₂)] ≤ CPE_γ^ψ(X₁)`. -/
theorem prop2_5_probabilistic_mean_value {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂] (hμ₁0 : μ₁ (Set.Iic 0) = 0)
    (hμ₁_int : Integrable id μ₁) (hμ₂_int : Integrable id μ₂)
    (hst : stochOrderLe μ₁ μ₂) (hmean : (∫ y, y ∂μ₁) ≠ ∫ y, y ∂μ₂)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {s : ℝ≥0∞}
    (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x) {γ : ℝ} (hγ : 0 < γ)
    (hint₁ : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ₁ x)) ^ γ) (supportInterval s))
    (hint_prod₁ : IntegrableOn (fun x ↦ ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ)
      (supportInterval s)) :
    wfCumPastEntropy μ₁ ψ γ s =
      (∫ u, meanRemainingPastScore μ₁ ψ γ s u ∂μ₂) +
        (∫ x in supportInterval s,
          derivMeanRemainingPastScore μ₁ ψ γ x * stochOrderDiffDensity μ₁ μ₂ x) *
          ((∫ x, x ∂μ₁) - ∫ x, x ∂μ₂) ∧
    (∫ u, meanRemainingPastScore μ₁ ψ γ s u ∂μ₂) ≤ wfCumPastEntropy μ₁ ψ γ s ∧
    0 < (∫ x, x ∂μ₂) - ∫ x, x ∂μ₁ ∧
    (∀ x : ℝ, 0 ≤ stochOrderDiffDensity μ₁ μ₂ x) ∧
    ∫ x in Set.Ioi (0 : ℝ), stochOrderDiffDensity μ₁ μ₂ x = 1 := by
  have hdiff_ne : (∫ y, y ∂μ₂) - ∫ y, y ∂μ₁ ≠ 0 := sub_ne_zero.mpr hmean.symm
  have hcdf_le : ∀ x : ℝ, cdf μ₂ x ≤ cdf μ₁ x := (stochOrderLe_def μ₁ μ₂).mp hst
  have hint_prod₂ : IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ)
      (supportInterval s) := by
    refine hint_prod₁.mono'
      (((hψ_meas.mul (monotone_cdf μ₂).measurable).mul
        (((monotone_cdf μ₁).measurable.log.neg).pow_const γ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval s)] with x hx
    have hnn : 0 ≤ ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ :=
      mul_nonneg (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ₂ x))
        (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcdf_le x) (hψ_nn x hx))
      (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ)
  have hst' : ProbabilityTheory.IsStochasticallyDominated μ₁ μ₂ :=
    (ProbabilityTheory.isStochasticallyDominated_iff_cdf_le μ₁ μ₂).mpr hcdf_le
  have hfm₁ : HasFiniteFirstMoment μ₁ := hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ₁_int⟩
  have hfm₂ : HasFiniteFirstMoment μ₂ := hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ₂_int⟩
  have hmean_lt : (∫ y, y ∂μ₁) < ∫ y, y ∂μ₂ :=
    lt_of_le_of_ne (hst'.isDecreasingConvexOrder hfm₂ hfm₁).integral_id_ge hmean
  have hkV_nn : ∀ x : ℝ, 0 ≤ stochOrderDiffDensity μ₁ μ₂ x := fun x ↦ by
    refine div_nonneg ?_ (sub_pos.mpr hmean_lt).le
    rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.survivalFun_def]
    linarith [hcdf_le x]
  have hkV_int : ∫ x in Set.Ioi (0 : ℝ), stochOrderDiffDensity μ₁ μ₂ x = 1 := by
    have hμ₁_iio : μ₁ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμ₁0
    have hμ₂_iic : μ₂ (Set.Iic 0) = 0 := by
      have hc1 : cdf μ₁ 0 = 0 := by rw [cdf_eq_real, measureReal_eq_zero_iff]; exact hμ₁0
      have hc2 : cdf μ₂ 0 = 0 := le_antisymm ((hcdf_le 0).trans hc1.le) (cdf_nonneg μ₂ 0)
      rwa [cdf_eq_real, measureReal_eq_zero_iff] at hc2
    have hμ₂_iio : μ₂ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμ₂_iic
    have hS₁ := ProbabilityTheory.integrableOn_survivalFun_Ioi_zero hμ₁_int
    have hS₂ := ProbabilityTheory.integrableOn_survivalFun_Ioi_zero hμ₂_int
    have hI₁ := ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral hμ₁_iio hμ₁_int
    have hI₂ := ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral hμ₂_iio hμ₂_int
    simp_rw [stochOrderDiffDensity, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hS₂ hS₁, hI₂, hI₁, mul_inv_cancel₀ hdiff_ne]
  have hton₂ : ∫ u, meanRemainingPastScore μ₁ ψ γ s u ∂μ₂ =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s, ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ := by
    let g : ℝ → ℝ :=
      (supportInterval s).indicator (fun x ↦ ψ x * (-Real.log (cdf μ₁ x)) ^ γ)
    have hg_meas : Measurable g :=
      (hψ_meas.mul (((monotone_cdf μ₁).measurable.log.neg).pow_const γ)).indicator
        (measurableSet_supportInterval s)
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
      dsimp only [g]
      by_cases hx : x ∈ supportInterval s
      · rw [Set.indicator_of_mem hx]
        exact mul_nonneg (hψ_nn x hx)
          (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ)
      · rw [Set.indicator_of_notMem hx]
    have hK_meas : Measurable (Function.uncurry fun x u : ℝ ↦
        if u < x then ENNReal.ofReal (g x) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (hg_meas.comp measurable_fst).ennreal_ofReal measurable_const
    have hinner_u : ∀ u : ℝ,
        ENNReal.ofReal ((Real.Gamma (γ + 1)) * meanRemainingPastScore μ₁ ψ γ s u) =
          ∫⁻ x, if u < x then ENNReal.ofReal (g x) else 0 := fun u ↦ by
      rw [meanRemainingPastScore_def,
        mul_inv_cancel_left₀ (Real.Gamma_pos_of_pos (by linarith)).ne']
      have hind : (fun x : ℝ ↦ if u < x then ENNReal.ofReal (g x) else 0) =
          (supportInterval s ∩ Set.Ioi u).indicator
            (fun x ↦ ENNReal.ofReal (ψ x * (-Real.log (cdf μ₁ x)) ^ γ)) := by
        ext x
        by_cases hx : x ∈ supportInterval s ∩ Set.Ioi u
        · have hx' := (Set.mem_inter_iff _ _ _).mp hx
          rw [Set.indicator_of_mem hx]
          split_ifs with hux
          · dsimp only [g]; rw [Set.indicator_of_mem hx'.1]
          · exact False.elim (hux hx'.2)
        · rw [Set.indicator_of_notMem hx]
          by_cases hux : u < x
          · have hnot : x ∉ supportInterval s := fun h ↦ hx ⟨h, hux⟩
            simp [hux, hnot, g]
          · simp [hux]
      rw [hind, lintegral_indicator ((measurableSet_supportInterval s).inter measurableSet_Ioi),
        ← ofReal_integral_eq_lintegral_ofReal (hint₁.mono_set Set.inter_subset_left)
          (ae_restrict_of_forall_mem ((measurableSet_supportInterval s).inter measurableSet_Ioi)
            fun x hx ↦ mul_nonneg (hψ_nn x hx.1)
              (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ))]
    have hinner_x : ∀ x : ℝ,
        (∫⁻ u, (if u < x then ENNReal.ofReal (g x) else 0) ∂μ₂) =
          ENNReal.ofReal (g x * cdf μ₂ x) := fun x ↦ by
      have hind : (fun u : ℝ ↦ if u < x then ENNReal.ofReal (g x) else 0) =
          (Set.Iio x).indicator (fun _ ↦ ENNReal.ofReal (g x)) := by
        ext u; by_cases hu : u < x <;> simp [hu]
      have hIio : μ₂ (Set.Iio x) = μ₂ (Set.Iic x) := by
        rw [← Set.Iio_union_right,
          measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl))
            (measurableSet_singleton x),
          measure_singleton, add_zero]
      rw [hind, lintegral_indicator measurableSet_Iio, lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hIio,
        cdf_eq_real, Measure.real_def, ENNReal.ofReal_mul (hg_nn x),
        ENNReal.ofReal_toReal (measure_ne_top μ₂ _), mul_comm]
    have hscore_nn : ∀ u : ℝ, 0 ≤ meanRemainingPastScore μ₁ ψ γ s u := fun u ↦ by
      rw [meanRemainingPastScore_def]
      refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
        (setIntegral_nonneg ((measurableSet_supportInterval s).inter measurableSet_Ioi)
          fun x hx ↦ mul_nonneg (hψ_nn x hx.1)
            (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ))
    have hscore_meas : Measurable (meanRemainingPastScore μ₁ ψ γ s) := by
      have hpos_gam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
      have heq : meanRemainingPastScore μ₁ ψ γ s = fun u ↦
          (Real.Gamma (γ + 1))⁻¹ *
            (∫⁻ x, if u < x then ENNReal.ofReal (g x) else 0).toReal := by
        ext u
        rw [← hinner_u u, ENNReal.toReal_ofReal (mul_nonneg hpos_gam.le (hscore_nn u)),
          inv_mul_cancel_left₀ hpos_gam.ne']
      rw [heq]
      exact measurable_const.mul
        ((hK_meas.comp measurable_swap).lintegral_prod_right'.ennreal_toReal)
    have hlint_swap :
        ∫⁻ u, ENNReal.ofReal ((Real.Gamma (γ + 1)) * meanRemainingPastScore μ₁ ψ γ s u) ∂μ₂ =
          ∫⁻ x, ENNReal.ofReal (g x * cdf μ₂ x) := by
      simp_rw [hinner_u, ← hinner_x]
      exact lintegral_lintegral_swap (hK_meas.comp measurable_swap).aemeasurable
    have hboch1 :
        (∫⁻ u, ENNReal.ofReal
            ((Real.Gamma (γ + 1)) * meanRemainingPastScore μ₁ ψ γ s u) ∂μ₂).toReal =
          (Real.Gamma (γ + 1)) * ∫ u, meanRemainingPastScore μ₁ ψ γ s u ∂μ₂ := by
      have hpos_gam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [← integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun u ↦ mul_nonneg hpos_gam.le (hscore_nn u))
          (measurable_const.mul hscore_meas).aestronglyMeasurable,
        integral_const_mul]
    have hboch2 :
        (∫⁻ x, ENNReal.ofReal (g x * cdf μ₂ x)).toReal =
          ∫ x in supportInterval s, ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ := by
      have hmeas_gc : Measurable (fun x : ℝ ↦ g x * cdf μ₂ x) :=
        hg_meas.mul (monotone_cdf μ₂).measurable
      have hnn_gc : ∀ x : ℝ, 0 ≤ g x * cdf μ₂ x := fun x ↦ mul_nonneg (hg_nn x) (cdf_nonneg μ₂ x)
      rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_gc) hmeas_gc.aestronglyMeasurable,
        ← integral_indicator (measurableSet_supportInterval s)]
      congr 1; ext x
      by_cases hx : x ∈ supportInterval s
      · dsimp only [g]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · dsimp only [g]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    have heq_real := congr_arg ENNReal.toReal hlint_swap
    rw [hboch1, hboch2] at heq_real
    have hpos_gam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
    exact (eq_inv_mul_iff_mul_eq₀ hpos_gam.ne').mpr heq_real
  have h1 := wfCumPastEntropy_eq_expectation_score hμ₁0 hψ_meas hψ_nn hγ hint_prod₁
  rw [wfCumPastEntropy_def] at h1
  have hfun : (fun x : ℝ ↦ derivMeanRemainingPastScore μ₁ ψ γ x * stochOrderDiffDensity μ₁ μ₂ x *
      ((∫ y, y ∂μ₁) - ∫ y, y ∂μ₂)) =
      fun x : ℝ ↦ (Real.Gamma (γ + 1))⁻¹ *
        (ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ -
          ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ) := by
    ext x
    simp only [derivMeanRemainingPastScore, stochOrderDiffDensity,
      ProbabilityTheory.survivalFun_def]
    have hnum : ((1 - cdf μ₂ x) - (1 - cdf μ₁ x)) * ((∫ y, y ∂μ₁) - ∫ y, y ∂μ₂) =
        -(cdf μ₁ x - cdf μ₂ x) * ((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁) := by ring
    calc -((Real.Gamma (γ + 1))⁻¹ * ψ x * (-Real.log (cdf μ₁ x)) ^ γ) *
          (((1 - cdf μ₂ x) - (1 - cdf μ₁ x)) / ((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁)) *
          ((∫ y, y ∂μ₁) - ∫ y, y ∂μ₂)
        = -((Real.Gamma (γ + 1))⁻¹ * ψ x * (-Real.log (cdf μ₁ x)) ^ γ) *
            ((((1 - cdf μ₂ x) - (1 - cdf μ₁ x)) * ((∫ y, y ∂μ₁) - ∫ y, y ∂μ₂)) /
              ((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁)) := by ring
      _ = -((Real.Gamma (γ + 1))⁻¹ * ψ x * (-Real.log (cdf μ₁ x)) ^ γ) *
            (-(cdf μ₁ x - cdf μ₂ x) * (((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁) /
              ((∫ y, y ∂μ₂) - ∫ y, y ∂μ₁))) := by rw [hnum]; ring
      _ = (Real.Gamma (γ + 1))⁻¹ *
            (ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ -
              ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ) := by
          rw [div_self hdiff_ne]; ring
  have hdiff_int : (∫ x in supportInterval s,
      derivMeanRemainingPastScore μ₁ ψ γ x * stochOrderDiffDensity μ₁ μ₂ x) *
      ((∫ x, x ∂μ₁) - ∫ x, x ∂μ₂) =
      (Real.Gamma (γ + 1))⁻¹ *
        ((∫ x in supportInterval s, ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ) -
          ∫ x in supportInterval s, ψ x * cdf μ₂ x * (-Real.log (cdf μ₁ x)) ^ γ) := by
    rw [← integral_mul_const, hfun, integral_const_mul, integral_sub hint_prod₁ hint_prod₂]
  refine ⟨?_, ?_, sub_pos.mpr hmean_lt, hkV_nn, hkV_int⟩
  · rw [wfCumPastEntropy_def, hton₂, hdiff_int]
    ring
  · rw [wfCumPastEntropy_def, hton₂]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hint_prod₂ hint_prod₁ (measurableSet_supportInterval s) fun x hx ↦ ?_)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcdf_le x) (hψ_nn x hx))
      (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ)

end Papers.arxiv_2106_10312
