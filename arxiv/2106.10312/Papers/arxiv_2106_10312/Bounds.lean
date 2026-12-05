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
public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import PaperLib.Statistics.Survival.LogConcaveOrder

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.InformationTheory.Entropy.CumulativePast.Orderings
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Log-Concave Sum, Jensen, Endpoint, Differential-Entropy, and PRH Bounds (Section 2.2)

Analytical bounds from Section 2.2 of *Weighted Fractional Generalized Cumulative Past Entropy and
Its Properties* (`arXiv:2106.10312v2`):
- **Proposition 2.6** (`\label{prop2.4*}`, `manuscript.tex:401-409`): superadditivity bound
  `CPE_γ^ψ(X₁ + X₂) ≥ max {CPE_γ^ψ(X₁), CPE_γ^ψ(X₂)}` on `(0, ∞)` for independent log-concave
  variables, together with the Formalization note 5 fixed finite-horizon `s = 1` counterexample
  (`prop2_4_star_fixed_horizon_erratum_counterexample`).
- **Proposition 2.7** (`manuscript.tex:412-431`): Jensen power bounds for `ψ(x) = [ξ(x)]^γ`
  comparing `CPE_γ^ψ(X)` with `(s^{1 - γ} / Γ(γ + 1)) [CPE^ξ(X)]^γ`.
- **Proposition 2.8** (`manuscript.tex:433-448`): endpoint comparison `CPE_γ^ψ(X) ≷ ψ(s) CPE_γ(X)`
  for monotone or antitone `ψ` on `(0, s]`.
- **Proposition 2.9(i)–(iii)** (`manuscript.tex:450-466`): polynomial lower bound via
  `-ln u ≥ 1 - u`, repaired differential-entropy lower bound
  `CPE_γ^ψ(X) ≥ (D(γ) / Γ(γ + 1)) e^{H(X)}` using `InformationTheory.densityDiffEntropy` (with
  quantile equivalence `shannonLogNormConst_eq_quantile` and Formalization note 6 counterexample
  on `Unif(0, 1)` at `γ = 3`), and Jensen lower bound `CPE_γ^ψ(X) ≥ τ_γ^ψ(E[X])` for antitone `ψ`.
- **Proposition 2.10** (`manuscript.tex:469-483`): proportional reversed hazard bounds
  `CPE_γ^ψ(X₂) ≤ η^γ CPE_γ^ψ(X₁)` (`η ≥ 1`) and `≥ η^γ CPE_γ^ψ(X₁)` (`0 < η ≤ 1`).

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Section 2.2 (`manuscript.tex:399-483`).

## Formalization notes

- **Formalization note 5 (Proposition 2.6, `manuscript.tex:401-409`)**: fixed
  finite horizon `(0, s)` fails for independent `Unif(0, 1)` variables at `s = 1`, `ψ ≡ 1`, `γ = 1`
  (`prop2_4_star_fixed_horizon_erratum_counterexample`).
- **Formalization note 6 (Proposition 2.9(ii), `manuscript.tex:454`)**: omits the `1 / Γ(γ + 1)`
  prefactor in `CPE_γ^ψ(X) ≥ D(γ) e^{H(X)}`. The sharp inequality is proved in
  `prop2_8_ii_repaired` and the counterexample `Unif(0, 1)`, `ψ ≡ 1`, `γ = 3` is proved in
  `prop2_8_ii_erratum_counterexample`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2106_10312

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

private lemma uniformMeasure_Iio_zero_null {a b : ℝ} (ha : 0 ≤ a) :
    TauCeti.Probability.uniformMeasure a b (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hemp : Set.Iio (0 : ℝ) ∩ Set.Ioc a b = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (ha.trans hx.2.1.le) hx.1
  simp [hemp]

/-! ### 1. Independent Log-Concave Sums and Weight Transformations -/

/-- Proposition 2.6 (`\label{prop2.4*}`, `manuscript.tex:401-409`): if `X₁` and `X₂` are
independent nonnegative random variables with log-concave laws and `ψ ≥ 0` is measurable and
monotone on `(0, ∞)`, then `CPE_γ^ψ(X₁ + X₂) ≥ max {CPE_γ^ψ(X₁), CPE_γ^ψ(X₂)}` for `γ > 0`. -/
theorem prop2_4_star_indep_logConcave_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hindep : IndepFun X₁ X₂ P)
    (hX₁0 : (P.map X₁) (Set.Iio 0) = 0) (hX₂0 : (P.map X₂) (Set.Iio 0) = 0)
    (hlc₁ : IsLogConcaveMeasure (P.map X₁)) (hlc₂ : IsLogConcaveMeasure (P.map X₂))
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x)
    (hψ_mono : MonotoneOn ψ (Set.Ioi 0)) {γ : ℝ} (hγ : 0 < γ)
    (hsum_int : IntegrableOn
      (fun x ↦ ψ x * cdf (P.map (X₁ + X₂)) x * (-Real.log (cdf (P.map (X₁ + X₂)) x)) ^ γ)
      (Set.Ioi 0)) :
    max (wfCumPastEntropy (P.map X₁) ψ γ ⊤) (wfCumPastEntropy (P.map X₂) ψ γ ⊤) ≤
      wfCumPastEntropy (P.map (X₁ + X₂)) ψ γ ⊤ := by
  have : IsProbabilityMeasure (P.map X₁) :=
    ⟨by rw [Measure.map_apply hX₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map X₂) :=
    ⟨by rw [Measure.map_apply hX₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map (X₁ + X₂)) :=
    ⟨by rw [Measure.map_apply (hX₁.add hX₂) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae1 : ∀ᵐ ω ∂P, 0 ≤ X₁ ω := by
    have h0 := hX₁0
    rw [Measure.map_apply hX₁ measurableSet_Iio] at h0
    rw [ae_iff]; convert h0 using 2; ext ω; simp
  have hae2 : ∀ᵐ ω ∂P, 0 ≤ X₂ ω := by
    have h0 := hX₂0
    rw [Measure.map_apply hX₂ measurableSet_Iio] at h0
    rw [ae_iff]; convert h0 using 2; ext ω; simp
  have hsum0 : (P.map (X₁ + X₂)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply (hX₁.add hX₂) measurableSet_Iio]
    have hset : (X₁ + X₂) ⁻¹' Set.Iio 0 = {ω | ¬0 ≤ (X₁ + X₂) ω} := by ext ω; simp
    rw [hset, ← ae_iff]
    filter_upwards [hae1, hae2] with ω h1 h2
    simp only [Pi.add_apply]
    linarith
  have hst_of : ∀ (A : Ω → ℝ), Measurable A → (∀ᵐ ω ∂P, A ω ≤ (X₁ + X₂) ω) →
      ProbabilityTheory.StochOrderLe (P.map A) (P.map (X₁ + X₂)) := by
    intro A hA hAB
    exact ProbabilityTheory.stochOrderLe_iff_cdf_le.mpr fun t ↦ by
      rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
        Measure.map_apply (hX₁.add hX₂) measurableSet_Iic,
        Measure.map_apply hA measurableSet_Iic]
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hAB] with ω hle hlt
      exact le_trans hle (Set.mem_Iic.mp hlt)
  have hst1 := hst_of X₁ hX₁ (hae2.mono fun ω h2 ↦ le_add_of_nonneg_right h2)
  have hst2 := hst_of X₂ hX₂ (hae1.mono fun ω h1 ↦ le_add_of_nonneg_left h1)
  have hdisp1 : ProbabilityTheory.DispersiveLe (P.map X₁) (P.map (X₁ + X₂)) :=
    ProbabilityTheory.IndepFun.dispersiveLe_add_left
      hX₁.aemeasurable hX₂.aemeasurable hindep hlc₁
  have hdisp2 : ProbabilityTheory.DispersiveLe (P.map X₂) (P.map (X₁ + X₂)) :=
    ProbabilityTheory.IndepFun.dispersiveLe_add_right
      hX₁.aemeasurable hX₂.aemeasurable hindep hlc₂
  exact max_le
    (wfCumPastEntropy_le_of_dispersive_stoch
      hX₁0 hsum0 hdisp1 hst1 hψ_meas hψ_nn hψ_mono hγ hsum_int)
    (wfCumPastEntropy_le_of_dispersive_stoch
      hX₂0 hsum0 hdisp2 hst2 hψ_meas hψ_nn hψ_mono hγ hsum_int)

/-- Counterexample for fixed finite horizon `s = 1` in Proposition 2.6
(Formalization note 5, `manuscript.tex:401-409`): for independent
`X₁, X₂ ~ Unif(0, 1)` (log-concave on `[0, ∞)`), `ψ ≡ 1`, `γ = 1`, and fixed `s = 1`,
`CPE_1^1(X₁ + X₂; 1) = (ln 2)/6 + 1/9 < 1/4 = max {CPE_1^1(X₁; 1), CPE_1^1(X₂; 1)}`. -/
theorem prop2_4_star_fixed_horizon_erratum_counterexample :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let P := μ.prod μ
    let X₁ : ℝ × ℝ → ℝ := Prod.fst
    let X₂ : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ IndepFun X₁ X₂ P ∧
    IsLogConcaveMeasure (P.map X₁) ∧ IsLogConcaveMeasure (P.map X₂) ∧
    (P.map X₁) (Set.Iio 0) = 0 ∧ (P.map X₂) (Set.Iio 0) = 0 ∧
    wfCumPastEntropy (P.map (X₁ + X₂)) (fun _ ↦ 1) 1 (ENNReal.ofReal 1) <
      max (wfCumPastEntropy (P.map X₁) (fun _ ↦ 1) 1 (ENNReal.ofReal 1))
        (wfCumPastEntropy (P.map X₂) (fun _ ↦ 1) 1 (ENNReal.ofReal 1)) := by
  intro μ P X₁ X₂
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := inferInstance
  have hmap1 : P.map X₁ = μ := by simp [P, X₁]
  have hmap2 : P.map X₂ = μ := by simp [P, X₂]
  have hind : IndepFun X₁ X₂ P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable, hmap1, hmap2]
    exact Measure.map_id
  have hlc : IsLogConcaveMeasure μ :=
    ProbabilityTheory.isLogConcaveMeasure_uniformMeasure zero_lt_one
  have hconv : P.map (X₁ + X₂) = μ ∗ μ := rfl
  have hμ_eq : μ = volume.restrict (Set.Ioc 0 1) := by
    dsimp only [μ]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul]
  have hcdf_sum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf (P.map (X₁ + X₂)) x = x ^ 2 / 2 := fun x hx ↦ by
    rw [hconv, Measure.cdf_conv]
    have hcongr : ∫ y in Set.Ioc (0 : ℝ) 1, cdf μ (x - y) = ∫ y in Set.Ioc (0 : ℝ) x, (x - y) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy0x : y ∈ Set.Ioc (0 : ℝ) x
      · have hy01 : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hy0x.1, hy0x.2.trans hx.2.le⟩
        rw [Set.indicator_of_mem hy01, Set.indicator_of_mem hy0x]
        rcases eq_or_lt_of_le hy0x.2 with rfl | hyx
        · rw [sub_self, TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left le_rfl]
        · rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
            ite_eq_right (not_le.mpr (sub_pos.mpr hyx)),
            ite_eq_right (not_le.mpr (by linarith [hy0x.1, hx.2]))]
          ring
      · rw [Set.indicator_of_notMem hy0x]
        by_cases hy01 : y ∈ Set.Ioc (0 : ℝ) 1
        · have hxy : x < y := not_le.mp fun h ↦ hy0x ⟨hy01.1, h⟩
          rw [Set.indicator_of_mem hy01, TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
            ite_eq_left (by linarith)]
        · rw [Set.indicator_of_notMem hy01]
    have hint_eq : ∫ y, cdf μ (x - y) ∂μ = ∫ y in Set.Ioc (0 : ℝ) 1, cdf μ (x - y) := by
      let f : ℝ → ℝ := fun y ↦ cdf μ (x - y)
      change ∫ y, f y ∂μ = ∫ y in Set.Ioc (0 : ℝ) 1, f y
      rw [hμ_eq]
    have hint_diff : ∫ y in (0 : ℝ)..x, (x - y) = x ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ x) (g := fun y : ℝ ↦ y)
          intervalIntegrable_const (continuous_id.intervalIntegrable 0 x),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, smul_eq_mul]; ring
    rw [hint_eq, hcongr, ← intervalIntegral.integral_of_le hx.1.le, hint_diff]
  have hgam2 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one]
  have hm2 : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (2 : ℝ) * (-Real.log x) ^ (1 : ℝ) = 1 / 9 := by
    have h := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (β := 2) (γ := 1)
      (by norm_num) one_pos
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one, one_mul,
      show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_neg (by norm_num),
      show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num, ← one_div] at h
    exact h
  have hint_m2 :
      IntegrableOn (fun x : ℝ ↦ x ^ (2 : ℝ) * (-Real.log x) ^ (1 : ℝ)) (Set.Ioo 0 1) := by
    by_contra hnot; have h0 := hm2.symm.trans (integral_undef hnot); norm_num at h0
  have h_sum_val : wfCumPastEntropy (P.map (X₁ + X₂)) (fun _ ↦ 1) 1 (ENNReal.ofReal 1) =
      Real.log 2 / 6 + 1 / 9 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos one_pos, hgam2, one_mul]
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
          (1 : ℝ) * cdf (P.map (X₁ + X₂)) x * (-Real.log (cdf (P.map (X₁ + X₂)) x)) ^ (1 : ℝ) =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          ((Real.log 2 / 2) * x ^ 2 + x ^ (2 : ℝ) * (-Real.log x) ^ (1 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hcdf_sum x hx, one_mul, Real.rpow_one, Real.rpow_one, Real.rpow_two,
        Real.log_div (sq_pos_of_pos hx.1).ne' two_ne_zero, Real.log_pow]
      ring
    have hint_sq : IntegrableOn (fun x : ℝ ↦ (Real.log 2 / 2) * x ^ 2) (Set.Ioo 0 1) :=
      ((continuous_pow 2).const_mul _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hsq_val : ∫ x in Set.Ioo (0 : ℝ) 1, (Real.log 2 / 2) * x ^ 2 = Real.log 2 / 6 := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num; ring
    rw [hcongr, integral_add hint_sq hint_m2, hsq_val, hm2]
  have h_unif_val : wfCumPastEntropy μ (fun _ ↦ 1) 1 (ENNReal.ofReal 1) = 1 / 4 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos one_pos, hgam2, one_mul]
    have h1 := inv_gamma_mul_integral_Ioo_rpow_mul_neg_log_rpow (β := 1) (γ := 1)
      (by norm_num) one_pos
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one, one_mul,
      Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← one_div] at h1
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (1 : ℝ) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (1 : ℝ) * (-Real.log u) ^ (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hcdf : cdf μ x = x := by
        rw [TauCeti.Probability.cdf_uniformMeasure one_pos, ite_eq_right (not_le.mpr hx.1),
          ite_eq_right (not_le.mpr hx.2)]; ring
      rw [hcdf, one_mul, Real.rpow_one, Real.rpow_one]
    rw [hcongr, h1]
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ (4 : ℕ) < (Real.exp (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (3 / 4 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (2 : ℝ) ^ (4 : ℕ) < (27 / 10 : ℝ) ^ (3 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (3 : ℕ) := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    by_contra hge
    push Not at hge
    have hpow' : (Real.exp (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hge 4
    linarith
  refine ⟨inferInstance, hind, hmap1 ▸ hlc, hmap2 ▸ hlc,
    hmap1 ▸ uniformMeasure_Iio_zero_null le_rfl,
    hmap2 ▸ uniformMeasure_Iio_zero_null le_rfl, ?_⟩
  rw [hmap1, hmap2, h_unif_val, max_self, h_sum_val]
  linarith

/-- Proposition 2.7 (`manuscript.tex:412-431`, case `γ ≥ 1`): for `0 < s < ∞` and
`ψ(x) = [ξ(x)]^γ` with `ξ(x) ≥ 0` on `(0, s)`,
`CPE_γ^ψ(X) ≥ (s^{1 - γ} / Γ(γ + 1)) [CPE^ξ(X)]^γ`. -/
theorem prop2_6_rpow_weight_ge_one {μ : Measure ℝ} {ξ : ℝ → ℝ} {s γ : ℝ} (hs : 0 < s)
    (hγ : 1 ≤ γ) (hξ_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ ξ x)
    (hint1 : IntegrableOn (fun x ↦ ξ x * cdf μ x * (-Real.log (cdf μ x))) (Set.Ioo 0 s))
    (hintγ : IntegrableOn (fun x ↦ (ξ x * cdf μ x * (-Real.log (cdf μ x))) ^ γ) (Set.Ioo 0 s))
    (hint_lhs : IntegrableOn (fun x ↦ (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (Set.Ioo 0 s)) :
    (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
        (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ ≤
      wfCumPastEntropy μ (fun x ↦ (ξ x) ^ γ) γ (ENNReal.ofReal s) := by
  have hγ_pos : 0 < γ := by linarith
  set ν : Measure ℝ := (ENNReal.ofReal s)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) s)
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν, Real.volume_Ioo, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top]⟩
  set β : ℝ → ℝ := fun x ↦ ξ x * cdf μ x * (-Real.log (cdf μ x))
  have hβ_nn : ∀ᵐ x ∂ν, β x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← ae_iff]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    exact mul_nonneg (mul_nonneg (hξ_nn x hx) (cdf_nonneg μ x))
      (InformationTheory.neg_log_cdf_nonneg μ x)
  have hβ_int : Integrable β ν :=
    hint1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')
  have hβγ_int : Integrable ((fun t : ℝ ↦ t ^ γ) ∘ β) ν :=
    hintγ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')
  have hjensen := (convexOn_rpow hγ).map_integral_le
    (Real.continuous_rpow_const hγ_pos.le).continuousOn isClosed_Ici hβ_nn hβ_int hβγ_int
  have hν_int : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = s⁻¹ * ∫ x in Set.Ioo (0 : ℝ) s, f x := fun f ↦ by
    simp [ν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.le]
  rw [hν_int β, hν_int (fun x ↦ (β x) ^ γ)] at hjensen
  have hw_eq : weightedCumPastEntropy μ ξ (ENNReal.ofReal s) =
      ∫ x in Set.Ioo (0 : ℝ) s, β x := by
    rw [weightedCumPastEntropy_def, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs]
    have hgam2 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one]
    rw [hgam2, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [β, Real.rpow_one]
  rw [← hw_eq] at hjensen
  have hpoint : ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ ≤
      ∫ x in Set.Ioo (0 : ℝ) s, (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
    refine setIntegral_mono_on hintγ hint_lhs measurableSet_Ioo fun x hx ↦ ?_
    dsimp [β]
    rw [Real.mul_rpow (mul_nonneg (hξ_nn x hx) (cdf_nonneg μ x))
      (InformationTheory.neg_log_cdf_nonneg μ x),
      Real.mul_rpow (hξ_nn x hx) (cdf_nonneg μ x)]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hγ)
        (Real.rpow_nonneg (hξ_nn x hx) γ))
      (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
  rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs]
  have hw_nn : 0 ≤ weightedCumPastEntropy μ ξ (ENNReal.ofReal s) := by
    rw [weightedCumPastEntropy_def]
    exact wfCumPastEntropy_nonneg zero_lt_one fun x hx ↦ by
      rw [supportInterval_ofReal_of_pos hs] at hx; exact hξ_nn x hx
  have hscale : (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
      (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ =
      (Real.Gamma (γ + 1))⁻¹ *
        (s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
    have hs_pow : s * s ^ (-1 * γ) = s ^ (1 - γ) := by
      calc s * s ^ (-1 * γ) = s ^ (1 : ℝ) * s ^ (-1 * γ) := by rw [Real.rpow_one]
        _ = s ^ (1 + -1 * γ) := by rw [← Real.rpow_add hs]
        _ = s ^ (1 - γ) := by ring_nf
    calc (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
          (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ
        = (Real.Gamma (γ + 1))⁻¹ *
            ((s * s ^ (-1 * γ)) * (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
          rw [← hs_pow]; ring
      _ = (Real.Gamma (γ + 1))⁻¹ *
            (s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hs.le) hw_nn, ← Real.rpow_neg_one s,
            ← Real.rpow_mul hs.le]
          ring
  rw [hscale]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  calc s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ
      ≤ s * (s⁻¹ * ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ) :=
        mul_le_mul_of_nonneg_left hjensen hs.le
    _ = ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ := by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ ∫ x in Set.Ioo (0 : ℝ) s, (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ := hpoint

/-- Proposition 2.7 (`manuscript.tex:412-431`, case `0 < γ ≤ 1`): for `0 < s < ∞` and
`ψ(x) = [ξ(x)]^γ` with `ξ(x) ≥ 0` on `(0, s)`,
`CPE_γ^ψ(X) ≤ (s^{1 - γ} / Γ(γ + 1)) [CPE^ξ(X)]^γ`. -/
theorem prop2_6_rpow_weight_le_one {μ : Measure ℝ} {ξ : ℝ → ℝ} {s γ : ℝ} (hs : 0 < s)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hξ_nn : ∀ x ∈ Set.Ioo (0 : ℝ) s, 0 ≤ ξ x)
    (hint1 : IntegrableOn (fun x ↦ ξ x * cdf μ x * (-Real.log (cdf μ x))) (Set.Ioo 0 s))
    (hintγ : IntegrableOn (fun x ↦ (ξ x * cdf μ x * (-Real.log (cdf μ x))) ^ γ) (Set.Ioo 0 s))
    (hint_lhs : IntegrableOn (fun x ↦ (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (Set.Ioo 0 s)) :
    wfCumPastEntropy μ (fun x ↦ (ξ x) ^ γ) γ (ENNReal.ofReal s) ≤
      (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
        (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ := by
  set ν : Measure ℝ := (ENNReal.ofReal s)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) s)
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν, Real.volume_Ioo, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top]⟩
  set β : ℝ → ℝ := fun x ↦ ξ x * cdf μ x * (-Real.log (cdf μ x))
  have hβ_nn : ∀ᵐ x ∂ν, β x ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    rw [← ae_iff]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    exact mul_nonneg (mul_nonneg (hξ_nn x hx) (cdf_nonneg μ x))
      (InformationTheory.neg_log_cdf_nonneg μ x)
  have hβ_int : Integrable β ν :=
    hint1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')
  have hβγ_int : Integrable ((fun t : ℝ ↦ -(t ^ γ)) ∘ β) ν :=
    (hintγ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hs).ne')).neg
  have hjensen := (Real.concaveOn_rpow hγ0.le hγ1).neg.map_integral_le
    (Real.continuous_rpow_const hγ0.le).continuousOn.neg isClosed_Ici hβ_nn hβ_int hβγ_int
  have hν_int : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = s⁻¹ * ∫ x in Set.Ioo (0 : ℝ) s, f x := fun f ↦ by
    simp [ν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.le]
  rw [hν_int β] at hjensen
  dsimp only [Pi.neg_apply] at hjensen
  rw [integral_neg, hν_int (fun x ↦ (β x) ^ γ), neg_le_neg_iff] at hjensen
  have hw_eq : weightedCumPastEntropy μ ξ (ENNReal.ofReal s) =
      ∫ x in Set.Ioo (0 : ℝ) s, β x := by
    rw [weightedCumPastEntropy_def, wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs]
    have hgam2 : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, inv_one]
    rw [hgam2, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [β, Real.rpow_one]
  rw [← hw_eq] at hjensen
  have hpoint : ∫ x in Set.Ioo (0 : ℝ) s, (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ ≤
      ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ := by
    refine setIntegral_mono_on hint_lhs hintγ measurableSet_Ioo fun x hx ↦ ?_
    dsimp [β]
    rw [Real.mul_rpow (mul_nonneg (hξ_nn x hx) (cdf_nonneg μ x))
      (InformationTheory.neg_log_cdf_nonneg μ x),
      Real.mul_rpow (hξ_nn x hx) (cdf_nonneg μ x)]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hγ1)
        (Real.rpow_nonneg (hξ_nn x hx) γ))
      (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
  rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos hs]
  have hw_nn : 0 ≤ weightedCumPastEntropy μ ξ (ENNReal.ofReal s) := by
    rw [weightedCumPastEntropy_def]
    exact wfCumPastEntropy_nonneg zero_lt_one fun x hx ↦ by
      rw [supportInterval_ofReal_of_pos hs] at hx; exact hξ_nn x hx
  have hscale : (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
      (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ =
      (Real.Gamma (γ + 1))⁻¹ *
        (s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
    have hs_pow : s * s ^ (-1 * γ) = s ^ (1 - γ) := by
      calc s * s ^ (-1 * γ) = s ^ (1 : ℝ) * s ^ (-1 * γ) := by rw [Real.rpow_one]
        _ = s ^ (1 + -1 * γ) := by rw [← Real.rpow_add hs]
        _ = s ^ (1 - γ) := by ring_nf
    calc (s ^ (1 - γ) / Real.Gamma (γ + 1)) *
          (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ
        = (Real.Gamma (γ + 1))⁻¹ *
            ((s * s ^ (-1 * γ)) * (weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
          rw [← hs_pow]; ring
      _ = (Real.Gamma (γ + 1))⁻¹ *
            (s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hs.le) hw_nn, ← Real.rpow_neg_one s,
            ← Real.rpow_mul hs.le]
          ring
  rw [hscale]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  calc ∫ x in Set.Ioo (0 : ℝ) s, (ξ x) ^ γ * cdf μ x * (-Real.log (cdf μ x)) ^ γ
      ≤ ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ := hpoint
    _ = s * (s⁻¹ * ∫ x in Set.Ioo (0 : ℝ) s, (β x) ^ γ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ s * (s⁻¹ * weightedCumPastEntropy μ ξ (ENNReal.ofReal s)) ^ γ :=
        mul_le_mul_of_nonneg_left hjensen hs.le

/-- Proposition 2.8 (`manuscript.tex:433-448`, antitone weight): if `ψ` is antitone on `(0, s]`,
then `ψ(s) * CPE_γ(X) ≤ CPE_γ^ψ(X)` for `γ > 0`. -/
theorem prop2_7_antitone_lower {μ : Measure ℝ} {ψ : ℝ → ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hψ_anti : AntitoneOn ψ (Set.Ioc 0 s))
    (hint0 : IntegrableOn (fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s))
    (hintψ : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s)) :
    ψ s * fracCumPastEntropy μ γ (ENNReal.ofReal s) ≤
      wfCumPastEntropy μ ψ γ (ENNReal.ofReal s) := by
  rw [fracCumPastEntropy_def, wfCumPastEntropy_def, wfCumPastEntropy_def,
    supportInterval_ofReal_of_pos hs]
  have hmul : ψ s * ((Real.Gamma (γ + 1))⁻¹ *
      ∫ x in Set.Ioo (0 : ℝ) s, 1 * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s, ψ s * cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) s, 1 * cdf μ x * (-Real.log (cdf μ x)) ^ γ =
        ∫ x in Set.Ioo (0 : ℝ) s, cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hcongr, ← mul_assoc, mul_comm (ψ s), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
  have hint_s : IntegrableOn (fun x ↦ ψ s * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s) :=
    IntegrableOn.congr_fun (hint0.const_mul (ψ s)) (fun x _ ↦ by ring) measurableSet_Ioo
  rw [hmul]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint_s hintψ measurableSet_Ioo fun x hx ↦ ?_)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  have hbase : 0 ≤ cdf μ x * (-Real.log (cdf μ x)) ^ γ :=
    mul_nonneg (cdf_nonneg μ x) (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hψ_anti ⟨hx.1, hx.2.le⟩ ⟨hs, le_rfl⟩ hx.2.le) hbase

/-- Proposition 2.8 (`manuscript.tex:433-448`, monotone weight): if `ψ` is monotone on `(0, s]`,
then `CPE_γ^ψ(X) ≤ ψ(s) * CPE_γ(X)` for `γ > 0`. -/
theorem prop2_7_monotone_upper {μ : Measure ℝ} {ψ : ℝ → ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hψ_mono : MonotoneOn ψ (Set.Ioc 0 s))
    (hint0 : IntegrableOn (fun x ↦ cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s))
    (hintψ : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s)) :
    wfCumPastEntropy μ ψ γ (ENNReal.ofReal s) ≤
      ψ s * fracCumPastEntropy μ γ (ENNReal.ofReal s) := by
  rw [fracCumPastEntropy_def, wfCumPastEntropy_def, wfCumPastEntropy_def,
    supportInterval_ofReal_of_pos hs]
  have hmul : ψ s * ((Real.Gamma (γ + 1))⁻¹ *
      ∫ x in Set.Ioo (0 : ℝ) s, 1 * cdf μ x * (-Real.log (cdf μ x)) ^ γ) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in Set.Ioo (0 : ℝ) s, ψ s * cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) s, 1 * cdf μ x * (-Real.log (cdf μ x)) ^ γ =
        ∫ x in Set.Ioo (0 : ℝ) s, cdf μ x * (-Real.log (cdf μ x)) ^ γ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    rw [hcongr, ← mul_assoc, mul_comm (ψ s), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
  have hint_s : IntegrableOn (fun x ↦ ψ s * cdf μ x * (-Real.log (cdf μ x)) ^ γ) (Set.Ioo 0 s) :=
    IntegrableOn.congr_fun (hint0.const_mul (ψ s)) (fun x _ ↦ by ring) measurableSet_Ioo
  rw [hmul]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hintψ hint_s measurableSet_Ioo fun x hx ↦ ?_)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  have hbase : 0 ≤ cdf μ x * (-Real.log (cdf μ x)) ^ γ :=
    mul_nonneg (cdf_nonneg μ x) (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hψ_mono ⟨hx.1, hx.2.le⟩ ⟨hs, le_rfl⟩ hx.2.le) hbase

/-! ### 2. Proposition 2.9 (Including Repaired Differential-Entropy Bound) & Proposition 2.10 -/

/-- Proposition 2.9(i) (`manuscript.tex:453`): since `-ln u ≥ 1 - u` for `0 < u ≤ 1`,
`CPE_γ^ψ(X) ≥ (Γ(γ + 1))⁻¹ ∫_0^s ψ(x) K(x) [1 - K(x)]^γ dx` for `γ > 0` and `ψ ≥ 0`. -/
theorem prop2_8_i_one_sub_cdf_lower {μ : Measure ℝ} {ψ : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : 0 < γ) (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hint_low : IntegrableOn (fun x ↦ ψ x * cdf μ x * (1 - cdf μ x) ^ γ) (supportInterval s))
    (hint_high : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s)) :
    (Real.Gamma (γ + 1))⁻¹ *
        ∫ x in supportInterval s, ψ x * cdf μ x * (1 - cdf μ x) ^ γ ≤
      wfCumPastEntropy μ ψ γ s := by
  rw [wfCumPastEntropy_def]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint_low hint_high (measurableSet_supportInterval s) fun x hx ↦ ?_)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)
  rcases (cdf_nonneg μ x).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hψ_nn x hx) (cdf_nonneg μ x))
    have hlog : 1 - cdf μ x ≤ -Real.log (cdf μ x) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    exact Real.rpow_le_rpow (sub_nonneg.mpr (cdf_le_one μ x)) hlog hγ.le

/-- Log-normalization constant
`D(γ) = exp(∫_0^s k(x) ln [ψ(x) K(x) (-ln K(x))^γ] dx)` from Proposition 2.9(ii)
(`manuscript.tex:454`). -/
def shannonLogNormConst (μ : Measure ℝ) (ψ : ℝ → ℝ) (γ : ℝ) (k : ℝ → ℝ) (s : ℝ≥0∞) : ℝ :=
  Real.exp (∫ x in supportInterval s,
    k x * Real.log (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))

/-- Quantile equivalence for `D(γ)` in Proposition 2.9(ii) (`manuscript.tex:454`): when
`HasDerivAt (cdf μ) (k x) x` with `0 < k x` on `supportInterval s`, `StrictMonoOn (cdf μ)` on
`cdf μ ⁻¹' (0, 1)`, and `cdf μ '' supportInterval s = (0, 1)`, `shannonLogNormConst` equals
`exp(∫_0^1 ln[ψ(K⁻¹(u)) u (-ln u)^γ] du)`. -/
theorem shannonLogNormConst_eq_quantile {μ : Measure ℝ} {ψ k : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hk_pos : ∀ x ∈ supportInterval s, 0 < k x)
    (hderiv : ∀ x ∈ supportInterval s, HasDerivAt (cdf μ) (k x) x)
    (hcdf_strict : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hcdf_img : cdf μ '' supportInterval s = Set.Ioo 0 1) :
    shannonLogNormConst μ ψ γ k s =
      Real.exp (∫ u in Set.Ioo (0 : ℝ) 1,
        Real.log (ψ (μ.quantile u) * u * (-Real.log u) ^ γ)) := by
  rw [shannonLogNormConst]
  congr 1
  have hinj : InjOn (cdf μ) (supportInterval s) := fun x hx y hy hxy ↦
    hcdf_strict.injOn (hcdf_img ▸ Set.mem_image_of_mem _ hx)
      (hcdf_img ▸ Set.mem_image_of_mem _ hy) hxy
  rw [← hcdf_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_supportInterval s) (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun (measurableSet_supportInterval s) fun x hx ↦ ?_
  have hmem : cdf μ x ∈ Set.Ioo (0 : ℝ) 1 := hcdf_img ▸ Set.mem_image_of_mem _ hx
  rw [Measure.quantile_cdf μ hcdf_strict hmem, abs_of_pos (hk_pos x hx), smul_eq_mul]

/-- Proposition 2.9(ii) (`manuscript.tex:454`, repaired):
`CPE_γ^ψ(X) ≥ (D(γ) / Γ(γ + 1)) e^{H(X)}` for density `k` on `(0, s)`, using
`InformationTheory.densityDiffEntropy (volume.restrict (supportInterval s)) k`. -/
theorem prop2_8_ii_repaired {μ : Measure ℝ} {ψ k : ℝ → ℝ} {γ : ℝ} {s : ℝ≥0∞}
    (hγ : 0 < γ) (hk_meas : Measurable k)
    (hk_pos : ∀ x ∈ supportInterval s, 0 < k x)
    (hk_norm : ∫ x in supportInterval s, k x = 1)
    (hψ_pos : ∀ x ∈ supportInterval s, 0 < ψ x)
    (hcdf_Ioo : ∀ x ∈ supportInterval s, cdf μ x ∈ Set.Ioo (0 : ℝ) 1)
    (hint_log1 : IntegrableOn
      (fun x ↦ k x * Real.log (ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ))
      (supportInterval s))
    (hint_log2 : IntegrableOn (fun x ↦ k x * Real.log (k x)) (supportInterval s))
    (hint_cpe : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s)) :
    (shannonLogNormConst μ ψ γ k s / Real.Gamma (γ + 1)) *
        Real.exp (InformationTheory.densityDiffEntropy (volume.restrict (supportInterval s)) k) ≤
      wfCumPastEntropy μ ψ γ s := by
  have hint_k_on : IntegrableOn k (supportInterval s) := by
    by_contra hnot
    exact one_ne_zero (hk_norm.symm.trans (integral_undef hnot))
  set ν : Measure ℝ :=
    volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((supportInterval s).indicator k x))
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hind : (fun x : ℝ ↦ ENNReal.ofReal ((supportInterval s).indicator k x)) =
        (supportInterval s).indicator (fun x ↦ ENNReal.ofReal (k x)) := by
      ext x; by_cases hx : x ∈ supportInterval s <;> simp [hx]
    rw [hind, lintegral_indicator (measurableSet_supportInterval s),
      ← ofReal_integral_eq_lintegral_ofReal hint_k_on
        (ae_restrict_of_forall_mem (measurableSet_supportInterval s) fun x hx ↦ (hk_pos x hx).le),
      hk_norm, ENNReal.ofReal_one]⟩
  set W : ℝ → ℝ := fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ
  have hW_pos : ∀ x ∈ supportInterval s, 0 < W x := fun x hx ↦
    mul_pos (mul_pos (hψ_pos x hx) (hcdf_Ioo x hx).1)
      (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg (hcdf_Ioo x hx).1 (hcdf_Ioo x hx).2)) _)
  set f : ℝ → ℝ := fun x ↦ Real.log (W x / k x)
  have hf_int_on : IntegrableOn (fun x ↦ k x * f x) (supportInterval s) := by
    have hcongr : IntegrableOn
        (fun x ↦ k x * Real.log (W x) - k x * Real.log (k x)) (supportInterval s) :=
      hint_log1.sub hint_log2
    refine hcongr.congr_fun (fun x hx ↦ ?_) (measurableSet_supportInterval s)
    dsimp [f]
    rw [Real.log_div (hW_pos x hx).ne' (hk_pos x hx).ne']
    ring
  have hf_int : Integrable f ν := by
    dsimp only [ν]
    rw [integrable_withDensity_iff
      ((hk_meas.indicator (measurableSet_supportInterval s)).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ f x *
        (ENNReal.ofReal ((supportInterval s).indicator k x)).toReal) =
        (supportInterval s).indicator (fun x ↦ k x * f x) := by
      ext x
      by_cases hx : x ∈ supportInterval s
      · simp [hx, ENNReal.toReal_ofReal (hk_pos x hx).le, mul_comm]
      · simp [hx]
    rw [hcongr]
    exact (integrable_indicator_iff (measurableSet_supportInterval s)).mpr hf_int_on
  have hexpf_int : Integrable (Real.exp ∘ f) ν := by
    dsimp only [ν]
    rw [integrable_withDensity_iff
      ((hk_meas.indicator (measurableSet_supportInterval s)).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ (Real.exp ∘ f) x *
        (ENNReal.ofReal ((supportInterval s).indicator k x)).toReal) =
        (supportInterval s).indicator W := by
      ext x
      by_cases hx : x ∈ supportInterval s
      · dsimp [Function.comp_def, f]
        simp [hx, ENNReal.toReal_ofReal (hk_pos x hx).le,
          Real.exp_log (div_pos (hW_pos x hx) (hk_pos x hx)),
          div_mul_cancel₀ _ (hk_pos x hx).ne']
      · simp [hx]
    rw [hcongr]
    exact (integrable_indicator_iff (measurableSet_supportInterval s)).mpr hint_cpe
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hf_int hexpf_int
  have hLHS_eq : ∫ x, f x ∂ν =
      (∫ x in supportInterval s, k x * Real.log (W x)) +
        InformationTheory.densityDiffEntropy (volume.restrict (supportInterval s)) k := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul
      ((hk_meas.indicator (measurableSet_supportInterval s)).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦
        (ENNReal.ofReal ((supportInterval s).indicator k x)).toReal • f x) =
        (supportInterval s).indicator (fun x ↦ k x * f x) := by
      ext x
      by_cases hx : x ∈ supportInterval s
      · simp [hx, smul_eq_mul, ENNReal.toReal_ofReal (hk_pos x hx).le]
      · simp [hx]
    have hsplit : ∫ x in supportInterval s, k x * f x =
        (∫ x in supportInterval s, k x * Real.log (W x)) -
          ∫ x in supportInterval s, k x * Real.log (k x) := by
      rw [← integral_sub hint_log1 hint_log2]
      refine setIntegral_congr_fun (measurableSet_supportInterval s) fun x hx ↦ ?_
      dsimp [f]
      rw [Real.log_div (hW_pos x hx).ne' (hk_pos x hx).ne']
      ring
    rw [hcongr, integral_indicator (measurableSet_supportInterval s), hsplit,
      InformationTheory.densityDiffEntropy_def]
    ring
  have hRHS_eq : ∫ x, (Real.exp ∘ f) x ∂ν = ∫ x in supportInterval s, W x := by
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul
      ((hk_meas.indicator (measurableSet_supportInterval s)).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦
        (ENNReal.ofReal ((supportInterval s).indicator k x)).toReal • (Real.exp ∘ f) x) =
        (supportInterval s).indicator W := by
      ext x
      by_cases hx : x ∈ supportInterval s
      · dsimp [Function.comp_def, f]
        simp [hx, ENNReal.toReal_ofReal (hk_pos x hx).le,
          Real.exp_log (div_pos (hW_pos x hx) (hk_pos x hx)),
          mul_div_cancel₀ _ (hk_pos x hx).ne']
      · simp [hx]
    rw [hcongr, integral_indicator (measurableSet_supportInterval s)]
  change Real.exp (∫ x, f x ∂ν) ≤ ∫ x, (Real.exp ∘ f) x ∂ν at hjensen
  rw [hLHS_eq, hRHS_eq, Real.exp_add] at hjensen
  rw [wfCumPastEntropy_def]
  calc (shannonLogNormConst μ ψ γ k s / Real.Gamma (γ + 1)) *
        Real.exp (InformationTheory.densityDiffEntropy (volume.restrict (supportInterval s)) k)
      = (Real.Gamma (γ + 1))⁻¹ *
          ((Real.exp (∫ x in supportInterval s, k x * Real.log (W x))) *
            Real.exp
              (InformationTheory.densityDiffEntropy (volume.restrict (supportInterval s)) k)) := by
          rw [shannonLogNormConst]; ring
    _ ≤ (Real.Gamma (γ + 1))⁻¹ * ∫ x in supportInterval s, W x :=
          mul_le_mul_of_nonneg_left hjensen
            (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)

private lemma exp_neg_image_Ioi_bounds :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
    rw [neg_neg, Real.exp_log hu0]

/-- Counterexample (Formalization note 6, Proposition 2.9(ii), `manuscript.tex:454`): for
`X ~ Unif(0, 1)`, `ψ ≡ 1`, `γ = 3`, `s = 1`,
`CPE_3^1(X) = 1 / 16 < exp(-1 - 3 γ_Euler) = D(3) e^{H(X)}`, refuting the paper's unscaled bound
`CPE_γ^ψ(X) ≥ D(γ) e^{H(X)}`. -/
theorem prop2_8_ii_erratum_counterexample :
    wfCumPastEntropy (TauCeti.Probability.uniformMeasure 0 1) (fun _ ↦ 1) 3 (ENNReal.ofReal 1) <
      shannonLogNormConst (TauCeti.Probability.uniformMeasure 0 1) (fun _ ↦ 1) 3
        (fun _ ↦ 1) (ENNReal.ofReal 1) *
        Real.exp
          (InformationTheory.densityDiffEntropy
            (volume.restrict (supportInterval (ENNReal.ofReal 1))) (fun _ ↦ 1)) := by
  set μ := TauCeti.Probability.uniformMeasure 0 1
  have hcpe : wfCumPastEntropy μ (fun _ ↦ 1) 3 (ENNReal.ofReal 1) = 1 / 16 := by
    rw [wfCumPastEntropy_def, supportInterval_ofReal_of_pos zero_lt_one]
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) * cdf μ x * (-Real.log (cdf μ x)) ^ (3 : ℝ) =
        ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (1 : ℝ) * (-Real.log x) ^ (3 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hcdf : cdf μ x = x := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
          ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]
        ring
      rw [hcdf, one_mul, Real.rpow_one]
    have hjac : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (1 : ℝ) * (-Real.log x) ^ (3 : ℝ) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * t)) * t ^ (3 : ℝ) := by
      rw [← exp_neg_image_Ioi_bounds, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
        (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h))]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg,
        ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hcongr, hjac, integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < 3) zero_lt_two,
      show (3 : ℝ) + 1 = ((3 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hH : InformationTheory.densityDiffEntropy
      (volume.restrict (supportInterval (ENNReal.ofReal 1))) (fun _ ↦ 1) = 0 := by
    simp [InformationTheory.densityDiffEntropy_def]
  have hD : shannonLogNormConst μ (fun _ ↦ 1) 3 (fun _ ↦ 1) (ENNReal.ofReal 1) =
      Real.exp (-1 - 3 * Real.eulerMascheroniConstant) := by
    rw [shannonLogNormConst, supportInterval_ofReal_of_pos zero_lt_one]
    congr 1
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) * Real.log (1 * cdf μ x * (-Real.log (cdf μ x)) ^ (3 : ℝ)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (Real.log x + 3 * Real.log (-Real.log x)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hcdf : cdf μ x = x := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
          ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]
        ring
      have hlog_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
      rw [hcdf, one_mul, one_mul, Real.log_mul hx.1.ne' (Real.rpow_pos_of_pos hlog_pos 3).ne',
        Real.log_rpow hlog_pos]
    have hjac_log : ∫ x in Set.Ioo (0 : ℝ) 1, Real.log x = -1 := by
      rw [← exp_neg_image_Ioi_bounds, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
        (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h))]
      have h1 : ∫ t in Set.Ioi (0 : ℝ), |Real.exp (-t) * -1| • Real.log (Real.exp (-t)) =
          -(∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 * t)) * t ^ (1 : ℝ)) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (Real.exp_pos _), smul_eq_mul,
          Real.log_exp, Real.rpow_one, one_mul]; ring
      rw [h1, integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < 1) zero_lt_one,
        show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, Real.rpow_two]
      norm_num
    have hint_log : IntegrableOn Real.log (Set.Ioo 0 1) := by
      by_contra hnot
      exact (by norm_num : (-1 : ℝ) ≠ 0) (hjac_log.symm.trans (integral_undef hnot))
    have hjac_loglog : ∫ x in Set.Ioo (0 : ℝ) 1, Real.log (-Real.log x) =
        -Real.eulerMascheroniConstant := by
      rw [← exp_neg_image_Ioi_bounds, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
        (fun t₁ _ t₂ _ h ↦ neg_inj.mp (Real.exp_injective h)),
        Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [abs_mul, abs_neg, abs_one, mul_one, abs_of_pos (Real.exp_pos _), smul_eq_mul,
        Real.log_exp, neg_neg, mul_comm]
    have hint_loglog : IntegrableOn (fun x : ℝ ↦ Real.log (-Real.log x)) (Set.Ioo 0 1) := by
      by_contra hnot
      have h0 : -Real.eulerMascheroniConstant = 0 := hjac_loglog.symm.trans (integral_undef hnot)
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    rw [hcongr, integral_add hint_log (hint_loglog.const_mul 3), integral_const_mul,
      hjac_log, hjac_loglog]
    ring
  rw [hcpe, hH, Real.exp_zero, mul_one, hD]
  have heul : Real.eulerMascheroniConstant < 29 / 50 := by
    linarith [Real.eulerMascheroniConstant_lt_d6]
  have hexp_lt : Real.exp (11 / 4 : ℝ) < 16 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp (11 / 4 : ℝ)) ^ (4 : ℕ) < (16 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (11 / 4 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (Real.exp 1) ^ (11 : ℕ) < (272 / 100 : ℝ) ^ (11 : ℕ) :=
            pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < (16 : ℝ) ^ (4 : ℕ) := by norm_num
    by_contra hge
    push Not at hge
    have hpow' : (16 : ℝ) ^ (4 : ℕ) ≤ (Real.exp (11 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have hinv : (1 / 16 : ℝ) < Real.exp (-(11 / 4 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) hexp_lt
  exact hinv.trans (Real.exp_lt_exp.mpr (by linarith))

/-- Proposition 2.9(iii) (`manuscript.tex:455`): if `ψ ≥ 0` is antitone on `supportInterval s` and
`X` is nonnegative with finite mean `E[X]`, then `CPE_γ^ψ(X) ≥ τ_γ^ψ(E[X])`. -/
theorem prop2_8_iii_jensen_mean_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic 0) = 0) (hmean_int : Integrable id μ)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {s : ℝ≥0∞}
    (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hψ_anti : AntitoneOn ψ (supportInterval s))
    (hcdf_pos : ∀ x ∈ supportInterval s, 0 < cdf μ x)
    {γ : ℝ} (hγ : 0 < γ)
    (hint : IntegrableOn (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) (supportInterval s))
    (hint_cpe : IntegrableOn (fun x ↦ ψ x * cdf μ x * (-Real.log (cdf μ x)) ^ γ)
      (supportInterval s)) :
    meanRemainingPastScore μ ψ γ s (∫ x, x ∂μ) ≤ wfCumPastEntropy μ ψ γ s := by
  have hmean_eq : meanRemainingPastScore μ ψ γ s =
      InformationTheory.meanRemainingPastScore μ ψ γ s :=
    funext fun u ↦ meanRemainingPastScore_def μ ψ γ s u
  have hconv : ConvexOn ℝ (Set.Ici 0) (meanRemainingPastScore μ ψ γ s) := by
    rw [hmean_eq]
    exact InformationTheory.convexOn_meanRemainingPastScore hγ.le hψ_nn hψ_anti hcdf_pos hint
  have hcont : Continuous (meanRemainingPastScore μ ψ γ s) := by
    rw [continuous_iff_seqContinuous]
    intro u u₀ hu
    dsimp only [Function.comp_def]
    simp_rw [meanRemainingPastScore_def]
    refine tendsto_const_nhds.mul ?_
    have hrewrite : ∀ v : ℝ,
        ∫ x in supportInterval s ∩ Set.Ioi v, ψ x * (-Real.log (cdf μ x)) ^ γ =
          ∫ x, (supportInterval s ∩ Set.Ioi v).indicator
            (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) x := fun v ↦
      (integral_indicator ((measurableSet_supportInterval s).inter measurableSet_Ioi)).symm
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |(supportInterval s).indicator (fun x ↦ ψ x * (-Real.log (cdf μ x)) ^ γ) x|)
      ?_ ?_ ?_ ?_
    · intro n
      exact ((hψ_meas.mul (((monotone_cdf μ).measurable.log.neg).pow_const γ)).indicator
        ((measurableSet_supportInterval s).inter measurableSet_Ioi)).aestronglyMeasurable
    · exact ((integrable_indicator_iff (measurableSet_supportInterval s)).mpr hint).abs
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ supportInterval s
      · by_cases hxu : u n < x
        · simp [hx, hxu]
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_notMem (fun h ↦ hxu ((Set.mem_inter_iff _ _ _).mp h).2), abs_zero]
          positivity
      · have hnot : x ∉ supportInterval s ∩ Set.Ioi (u n) := fun h ↦ hx h.1
        simp [hx, hnot]
    · filter_upwards [(Set.countable_singleton u₀).ae_notMem volume] with x hxu₀
      by_cases hx : x ∈ supportInterval s
      · rcases lt_or_gt_of_ne (Ne.symm hxu₀) with hlt | hgt
        · have hev : ∀ᶠ n in atTop, u n < x := hu.eventually (eventually_lt_nhds hlt)
          have hmem0 : x ∈ supportInterval s ∩ Set.Ioi u₀ :=
            (Set.mem_inter_iff _ _ _).mpr ⟨hx, hlt⟩
          rw [Set.indicator_of_mem hmem0]
          exact tendsto_const_nhds.congr'
            (hev.mono fun n hn ↦
              (Set.indicator_of_mem
                ((Set.mem_inter_iff x (supportInterval s) (Set.Ioi (u n))).mpr ⟨hx, hn⟩)
                _).symm)
        · have hev : ∀ᶠ n in atTop, ¬ u n < x :=
            (hu.eventually (eventually_gt_nhds hgt)).mono fun n hn ↦ not_lt.mpr hn.le
          have hnot0 : x ∉ supportInterval s ∩ Set.Ioi u₀ :=
            fun h ↦ not_lt.mpr hgt.le ((Set.mem_inter_iff _ _ _).mp h).2
          rw [Set.indicator_of_notMem hnot0]
          exact tendsto_const_nhds.congr'
            (hev.mono fun n hn ↦
              (Set.indicator_of_notMem (fun h ↦ hn ((Set.mem_inter_iff _ _ _).mp h).2) _).symm)
      · have hnot0 : x ∉ supportInterval s ∩ Set.Ioi u₀ :=
          fun h ↦ hx ((Set.mem_inter_iff _ _ _).mp h).1
        rw [Set.indicator_of_notMem hnot0]
        exact tendsto_const_nhds.congr'
          (Eventually.of_forall fun _ ↦
            (Set.indicator_of_notMem (fun h ↦ hx ((Set.mem_inter_iff _ _ _).mp h).1) _).symm)
  have hint_score : Integrable (meanRemainingPastScore μ ψ γ s) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((Real.Gamma (γ + 1))⁻¹ * ∫ x in supportInterval s, ψ x * (-Real.log (cdf μ x)) ^ γ)
      (ae_of_all _ fun u ↦ ?_)
    have hgam_nn : 0 ≤ (Real.Gamma (γ + 1))⁻¹ :=
      inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le
    have hnn : 0 ≤ meanRemainingPastScore μ ψ γ s u := by
      rw [meanRemainingPastScore_def]
      exact mul_nonneg hgam_nn
        (setIntegral_nonneg ((measurableSet_supportInterval s).inter measurableSet_Ioi)
          fun x hx ↦ mul_nonneg (hψ_nn x hx.1)
            (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ))
    rw [Real.norm_of_nonneg hnn, meanRemainingPastScore_def]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint
        (ae_restrict_of_forall_mem (measurableSet_supportInterval s)
          fun x hx ↦ mul_nonneg (hψ_nn x hx)
            (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ x) γ))
        Set.inter_subset_left.eventuallySubset)
      hgam_nn
  have hμ_Ici : ∀ᵐ x ∂μ, (id x : ℝ) ∈ Set.Ici (0 : ℝ) := by
    have h0 : μ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hμ0
    rw [ae_iff]; convert h0 using 2; ext x; simp
  have hjensen := hconv.map_integral_le hcont.continuousOn isClosed_Ici hμ_Ici hmean_int
    (by simpa [Function.comp_def] using hint_score)
  rw [wfCumPastEntropy_eq_expectation_score hμ0 hψ_meas hψ_nn hγ hint_cpe]
  simpa [Function.comp_def] using hjensen

/-- Proposition 2.10 (`manuscript.tex:469-483`, case `η ≥ 1`): under the proportional reversed
hazard model `K₂(x) = [K₁(x)]^η`, `CPE_γ^ψ(X₂) ≤ η^γ CPE_γ^ψ(X₁)` for `η ≥ 1` and `γ > 0`. -/
theorem prop2_9_prh_ge_one {μ₁ μ₂ : Measure ℝ} {ψ : ℝ → ℝ} {η γ : ℝ} {s : ℝ≥0∞}
    (hη : 1 ≤ η) (hγ : 0 < γ)
    (hprh : ∀ x ∈ supportInterval s, cdf μ₂ x = (cdf μ₁ x) ^ η)
    (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hint₂ : IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ) (supportInterval s))
    (hint₁ : IntegrableOn (fun x ↦ ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ)
      (supportInterval s)) :
    wfCumPastEntropy μ₂ ψ γ s ≤ η ^ γ * wfCumPastEntropy μ₁ ψ γ s := by
  have hη_pos : 0 < η := by linarith
  have hgam_nn : 0 ≤ (Real.Gamma (γ + 1))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)).le
  rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
    ← mul_assoc, mul_comm (η ^ γ) (Real.Gamma (γ + 1))⁻¹,
    mul_assoc (Real.Gamma (γ + 1))⁻¹, ← integral_const_mul (η ^ γ)]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hint₂ (hint₁.const_mul (η ^ γ)) (measurableSet_supportInterval s)
      fun x hx ↦ ?_) hgam_nn
  rw [hprh x hx]
  rcases (cdf_nonneg μ₁ x).eq_or_lt with h0 | hpos
  · simp [← h0, Real.zero_rpow hη_pos.ne']
  · have hlog : (-Real.log ((cdf μ₁ x) ^ η)) ^ γ = η ^ γ * (-Real.log (cdf μ₁ x)) ^ γ := by
      rw [Real.log_rpow hpos, neg_mul_eq_mul_neg,
        Real.mul_rpow hη_pos.le (InformationTheory.neg_log_cdf_nonneg μ₁ x)]
    rw [hlog]
    have hpow_le : (cdf μ₁ x) ^ η ≤ cdf μ₁ x :=
      Real.rpow_le_self_of_le_one hpos.le (cdf_le_one μ₁ x) hη
    calc ψ x * (cdf μ₁ x) ^ η * (η ^ γ * (-Real.log (cdf μ₁ x)) ^ γ)
        = η ^ γ * (ψ x * (cdf μ₁ x) ^ η * (-Real.log (cdf μ₁ x)) ^ γ) := by ring
      _ ≤ η ^ γ * (ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (hψ_nn x hx))
              (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ))
            (Real.rpow_nonneg hη_pos.le _)

/-- Proposition 2.10 (`manuscript.tex:469-483`, case `0 < η ≤ 1`): under the proportional reversed
hazard model `K₂(x) = [K₁(x)]^η`, `CPE_γ^ψ(X₂) ≥ η^γ CPE_γ^ψ(X₁)` for `0 < η ≤ 1` and `γ > 0`. -/
theorem prop2_9_prh_le_one {μ₁ μ₂ : Measure ℝ} {ψ : ℝ → ℝ} {η γ : ℝ} {s : ℝ≥0∞}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ : 0 < γ)
    (hprh : ∀ x ∈ supportInterval s, cdf μ₂ x = (cdf μ₁ x) ^ η)
    (hψ_nn : ∀ x ∈ supportInterval s, 0 ≤ ψ x)
    (hint₁ : IntegrableOn (fun x ↦ ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ) (supportInterval s))
    (hint₂ : IntegrableOn (fun x ↦ ψ x * cdf μ₂ x * (-Real.log (cdf μ₂ x)) ^ γ)
      (supportInterval s)) :
    η ^ γ * wfCumPastEntropy μ₁ ψ γ s ≤ wfCumPastEntropy μ₂ ψ γ s := by
  have hgam_nn : 0 ≤ (Real.Gamma (γ + 1))⁻¹ :=
    inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)).le
  rw [wfCumPastEntropy_def, wfCumPastEntropy_def,
    ← mul_assoc, mul_comm (η ^ γ), mul_assoc, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (hint₁.const_mul (η ^ γ)) hint₂ (measurableSet_supportInterval s)
      fun x hx ↦ ?_) hgam_nn
  rw [hprh x hx]
  rcases (cdf_nonneg μ₁ x).eq_or_lt with h0 | hpos
  · simp [← h0, Real.zero_rpow hη0.ne']
  · have hlog : (-Real.log ((cdf μ₁ x) ^ η)) ^ γ = η ^ γ * (-Real.log (cdf μ₁ x)) ^ γ := by
      rw [Real.log_rpow hpos, neg_mul_eq_mul_neg,
        Real.mul_rpow hη0.le (InformationTheory.neg_log_cdf_nonneg μ₁ x)]
    rw [hlog]
    have hpow_ge : cdf μ₁ x ≤ (cdf μ₁ x) ^ η :=
      Real.self_le_rpow_of_le_one hpos.le (cdf_le_one μ₁ x) hη1
    calc η ^ γ * (ψ x * cdf μ₁ x * (-Real.log (cdf μ₁ x)) ^ γ)
        ≤ η ^ γ * (ψ x * (cdf μ₁ x) ^ η * (-Real.log (cdf μ₁ x)) ^ γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_ge (hψ_nn x hx))
              (Real.rpow_nonneg (InformationTheory.neg_log_cdf_nonneg μ₁ x) γ))
            (Real.rpow_nonneg hη0.le _)
      _ = ψ x * (cdf μ₁ x) ^ η * (η ^ γ * (-Real.log (cdf μ₁ x)) ^ γ) := by ring

end Papers.arxiv_2106_10312
