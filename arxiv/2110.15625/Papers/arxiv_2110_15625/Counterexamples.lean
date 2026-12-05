module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Fowlie, "Neyman-Pearson lemma for
   Bayes factors", arXiv:2110.15625, https://arxiv.org/abs/2110.15625, DOI:
   https://doi.org/10.1080/03610926.2021.2007265. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15625.Examples

/-!
# Shared-Carrier Measure-Theoretic Counterexamples for Omitted Support & Calibration Conditions

Every theorem in this module operates directly on the **exact shared definitions** from
`Papers.arxiv_2110_15625.Defs` and `Papers.arxiv_2110_15625.Examples` (`bayesFactor`,
`maxNullBayesFactor`, `marginalDensity`, `priorPredictiveMeasure`, `expectedType1Error`,
`regionType1Error`, `gaussianLocLaw`, `IsUMPTest`, `statThresholdTest`) over normalized probability
measures (`IsProbabilityMeasure`), certifying sharpness of the measure-theoretic hypotheses in
`BayesFactorNP.lean` and `KarlinRubinBayesFactor.lean`:

1. `counterexample_gibbs_log_bf_alt_support_zero`: in eq. `(3.6)` (`main.tex:194-206`), if the
   alternative marginal density `marginalDensity L₁ π₁` vanishes on a set of positive `P̄₀`-mass,
   the expected log-Bayes-factor difference `∫ (log B - log B̂) dP̄₀` can be strictly positive,
   showing necessity of `0 < marginalDensity L₁ π₁` on `{m₀ > 0}` in
   `expected_log_bayesFactor_sub_le_zero`.
2. `counterexample_gibbs_log_bf_null_support_zero`: even with `0 < marginalDensity L₁ π₁` globally,
   if `L₀ θHat₀` vanishes on a set of positive `P̄₀`-mass (`P̄₀ ¬≪ P₀ θHat₀`), the integral can
   again be strictly positive (`> 0`), showing necessity of `0 < L₀ θHat₀` on `{m₀ > 0}`.
3. `counterexample_appendix_kr_bayesFactor_outside_null_support`: on the normalized `Uniform(0, θ)`
   `TP₂` scale family on `(ℝ, volume)`, `bayesFactor g π₀ g π₁` drops to `0` outside the null
   marginal support `{u | 0 < marginalDensity g π₀ u}` (`¬ Monotone`), showing necessity of
   restricting Appendix A (`eq. (A.6)`, `main.tex:293-308`) to the positive null marginal support as
   in `monotoneOn_bayesFactor_of_mlr`.
4. `counterexample_ump_level_bar_alpha_interior_prior`: on `gaussianLocLaw`, calibrating the right
   half-ray test `statThresholdTest id 0 1` by expected Type-I error `αBar` (`eq. (3.2)`) under an
   interior null prior `π₀ = δ_{-1}` fails frequentist `IsUMPTest` over `H₀ : θ ≤ 0` at level `αBar`
   because boundary Type-I error at `θ = 0` strictly exceeds `αBar`, showing why frequentist
   `IsUMPTest` requires boundary calibration `eq. (3.4)` (`generalized_karlin_rubin_ump_max_size`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-- **Counterexample 1 — Necessity of Positive Alternative Marginal Support in Eq. `(3.6)`
(`main.tex:194-206`)**: on `(Bool, Measure.count)`, there exist normalized probability models
`P₀ : Bool → Measure Bool` and `P₁ : Unit → Measure Bool` with strictly positive null densities
`L₀ θ₀ b > 0`, least-favorable boundary `θHat₀ = false` maximizing Type-I error on `R = {false}`,
and `π₀ = δ_{true}`, `π₁ = δ_{()}`, such that `marginalDensity L₁ π₁ true = 0` and
`∫ b, (log B(b) - log B̂(b)) dP̄₀(b) = (1 / 4) * log 3 > 0`. -/
theorem counterexample_gibbs_log_bf_alt_support_zero :
    let L₀ : Bool → Bool → ℝ := fun θ b ↦
      match θ, b with
      | false, false => 3 / 4
      | false, true => 1 / 4
      | true, false => 1 / 4
      | true, true => 3 / 4
    let L₁ : Unit → Bool → ℝ := fun _ b ↦ if b then 0 else 1
    let P₀ : Bool → Measure Bool := fun θ ↦
      (Measure.count : Measure Bool).withDensity (fun b ↦ ENNReal.ofReal (L₀ θ b))
    let P₁ : Unit → Measure Bool := fun u ↦
      (Measure.count : Measure Bool).withDensity (fun b ↦ ENNReal.ofReal (L₁ u b))
    let π₀ : Measure Bool := Measure.dirac true
    let π₁ : Measure Unit := Measure.dirac ()
    (∀ θ, IsProbabilityMeasure (P₀ θ)) ∧
    (∀ u, IsProbabilityMeasure (P₁ u)) ∧
    (∀ θ b, 0 < L₀ θ b) ∧
    (∀ θ, regionType1Error (P₀ θ) {false} ≤ regionType1Error (P₀ false) {false}) ∧
    0 < ∫ b, (Real.log (bayesFactor L₀ π₀ L₁ π₁ b) -
      Real.log (maxNullBayesFactor L₀ false L₁ π₁ b)) ∂(priorPredictiveMeasure P₀ π₀) := by
  intro L₀ L₁ P₀ P₁ π₀ π₁
  have hP₀_prob : ∀ θ, IsProbabilityMeasure (P₀ θ) := by
    intro θ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fintype.sum_bool]
    simp_rw [Measure.count_singleton, mul_one]
    cases θ <;>
      (dsimp only [L₀]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hP₁_prob : ∀ u, IsProbabilityMeasure (P₁ u) := by
    intro u
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fintype.sum_bool]
    simp [L₁]
  have hL₀_pos : ∀ θ b, 0 < L₀ θ b := by
    intro θ b
    cases θ <;> cases b <;> norm_num [L₀]
  have hmax : ∀ θ, regionType1Error (P₀ θ) {false} ≤ regionType1Error (P₀ false) {false} := by
    intro θ
    rw [regionType1Error_def, regionType1Error_def, measureReal_def, measureReal_def,
      withDensity_apply _ (measurableSet_singleton false),
      withDensity_apply _ (measurableSet_singleton false),
      lintegral_singleton, lintegral_singleton, Measure.count_singleton, mul_one, mul_one]
    cases θ <;> norm_num [L₀]
  refine ⟨hP₀_prob, hP₁_prob, hL₀_pos, hmax, ?_⟩
  have hP₀_meas : Measurable P₀ := measurable_of_countable P₀
  rw [priorPredictiveMeasure_dirac hP₀_meas true,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  dsimp only [π₀, π₁]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
    bayesFactor_apply, maxNullBayesFactor_apply, marginalDensity_dirac, L₀, L₁, ↓reduceIte,
    Bool.false_eq_true]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hdiv_t1 : (0 : ℝ) / (3 / 4) = 0 := by norm_num
  have hdiv_t2 : (0 : ℝ) / (1 / 4) = 0 := by norm_num
  have hdiv_f1 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
  have hdiv_f2 : (1 : ℝ) / (3 / 4) = 4 / 3 := by norm_num
  rw [hdiv_t1, hdiv_t2, hdiv_f1, hdiv_f2, sub_self, mul_zero, zero_add,
    ← Real.log_div (by norm_num) (by norm_num)]
  have hdiv : (4 : ℝ) / (4 / 3) = 3 := by norm_num
  rw [hdiv]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **Counterexample 2 — Necessity of Positive Point-Null Support (`P̄₀ ≪ P₀ θHat₀`) in Eq. `(3.6)`
(`main.tex:194-206`)**: even with strictly positive alternative density `L₁ () b = 1/2 > 0`
everywhere on `(Bool, Measure.count)`, when `L₀ false true = 0` while `marginalDensity L₀ π₀ true =
1/2 > 0`, `θHat₀ = false` still maximizes Type-I error on `R = {false}` (`1 ≥ 1/2`), yet
`∫ b, (log B(b) - log B̂(b)) dP̄₀(b) = (1 / 2) * log 2 > 0`. -/
theorem counterexample_gibbs_log_bf_null_support_zero :
    let L₀ : Bool → Bool → ℝ := fun θ b ↦
      match θ, b with
      | false, false => 1
      | false, true => 0
      | true, false => 1 / 2
      | true, true => 1 / 2
    let L₁ : Unit → Bool → ℝ := fun _ _ ↦ 1 / 2
    let P₀ : Bool → Measure Bool := fun θ ↦
      (Measure.count : Measure Bool).withDensity (fun b ↦ ENNReal.ofReal (L₀ θ b))
    let P₁ : Unit → Measure Bool := fun u ↦
      (Measure.count : Measure Bool).withDensity (fun b ↦ ENNReal.ofReal (L₁ u b))
    let π₀ : Measure Bool := Measure.dirac true
    let π₁ : Measure Unit := Measure.dirac ()
    (∀ θ, IsProbabilityMeasure (P₀ θ)) ∧
    (∀ u, IsProbabilityMeasure (P₁ u)) ∧
    (∀ b, 0 < marginalDensity L₁ π₁ b) ∧
    (∀ b, 0 < marginalDensity L₀ π₀ b) ∧
    (∀ θ, regionType1Error (P₀ θ) {false} ≤ regionType1Error (P₀ false) {false}) ∧
    0 < ∫ b, (Real.log (bayesFactor L₀ π₀ L₁ π₁ b) -
      Real.log (maxNullBayesFactor L₀ false L₁ π₁ b)) ∂(priorPredictiveMeasure P₀ π₀) := by
  intro L₀ L₁ P₀ P₁ π₀ π₁
  have hP₀_prob : ∀ θ, IsProbabilityMeasure (P₀ θ) := by
    intro θ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fintype.sum_bool]
    simp_rw [Measure.count_singleton, mul_one]
    cases θ <;>
      (dsimp only [L₀]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hP₁_prob : ∀ u, IsProbabilityMeasure (P₁ u) := by
    intro u
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fintype.sum_bool]
    simp_rw [Measure.count_singleton, mul_one]
    dsimp only [L₁]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hm₁_pos : ∀ b, 0 < marginalDensity L₁ π₁ b := fun b ↦ by
    rw [marginalDensity_dirac]
    norm_num [L₁]
  have hm₀_pos : ∀ b, 0 < marginalDensity L₀ π₀ b := fun b ↦ by
    rw [marginalDensity_dirac]
    cases b <;> norm_num [L₀]
  have hmax : ∀ θ, regionType1Error (P₀ θ) {false} ≤ regionType1Error (P₀ false) {false} := by
    intro θ
    rw [regionType1Error_def, regionType1Error_def, measureReal_def, measureReal_def,
      withDensity_apply _ (measurableSet_singleton false),
      withDensity_apply _ (measurableSet_singleton false),
      lintegral_singleton, lintegral_singleton, Measure.count_singleton, mul_one, mul_one]
    cases θ <;> norm_num [L₀]
  refine ⟨hP₀_prob, hP₁_prob, hm₁_pos, hm₀_pos, hmax, ?_⟩
  have hP₀_meas : Measurable P₀ := measurable_of_countable P₀
  rw [priorPredictiveMeasure_dirac hP₀_meas true,
    integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  dsimp only [π₀, π₁]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
    bayesFactor_apply, maxNullBayesFactor_apply, marginalDensity_dirac, L₀, L₁]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have hdiv_t1 : (1 / 2 : ℝ) / (1 / 2) = 1 := by norm_num
  have hdiv_f2 : (1 / 2 : ℝ) / 1 = 2⁻¹ := by norm_num
  rw [hdiv_t1, div_zero, hdiv_f2, Real.log_one, Real.log_zero, sub_self, mul_zero, zero_add,
    zero_sub, Real.log_inv, neg_neg]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **Counterexample 3 — Necessity of Positive Null Marginal Support in Appendix A (`eq. (A.6)`,
`main.tex:293-308`)**: the normalized `Uniform(0, θ)` scale family `g θ t = θ⁻¹ · 1_{(0, θ)}(t)` on
`(ℝ, volume)` (`θ > 0`) satisfies the global `TP₂` / MLR inequality `g θ t * g θ' t' ≤ g θ t' *
g θ' t` for all `θ' ≤ θ` and `t ≤ t'`, yet for `θC = 1`, `π₀ = δ_1`, `π₁ = δ_2`,
`bayesFactor g π₀ g π₁ (3 / 2) = 0 < 1 / 2 = bayesFactor g π₀ g π₁ (1 / 2)` (`¬ Monotone`), showing
why `monotoneOn_bayesFactor_of_mlr` restricts to `{u | 0 < marginalDensity g π₀ u}`. -/
theorem counterexample_appendix_kr_bayesFactor_outside_null_support :
    let g : {θ : ℝ // θ > 0} → ℝ → ℝ := fun θ t ↦
      (Ioo (0 : ℝ) θ.1).indicator (fun _ ↦ 1 / θ.1) t
    let θC : {θ : ℝ // θ > 0} := ⟨1, zero_lt_one⟩
    let θ₁ : {θ : ℝ // θ > 0} := ⟨2, zero_lt_two⟩
    let π₀ : Measure {θ : ℝ // θ > 0} := Measure.dirac θC
    let π₁ : Measure {θ : ℝ // θ > 0} := Measure.dirac θ₁
    (∀ θ, IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (g θ t)))) ∧
    (∀ ⦃θ' θ : {θ : ℝ // θ > 0}⦄, θ' ≤ θ → ∀ ⦃t t' : ℝ⦄, t ≤ t' →
      g θ t * g θ' t' ≤ g θ t' * g θ' t) ∧
    bayesFactor g π₀ g π₁ (3 / 2) < bayesFactor g π₀ g π₁ (1 / 2) ∧
    ¬ Monotone (bayesFactor g π₀ g π₁) := by
  intro g θC θ₁ π₀ π₁
  have hg_prob : ∀ θ, IsProbabilityMeasure
      (volume.withDensity (fun t ↦ ENNReal.ofReal (g θ t))) := by
    intro θ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have heq : (fun t : ℝ ↦ ENNReal.ofReal (g θ t)) =
        (Ioo (0 : ℝ) θ.1).indicator (fun _ ↦ ENNReal.ofReal (1 / θ.1)) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) θ.1 <;> simp [g, ht]
    rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one θ.2.le), one_div_mul_cancel θ.2.ne',
      ENNReal.ofReal_one]
  have htp2 : ∀ ⦃θ' θ : {θ : ℝ // θ > 0}⦄, θ' ≤ θ → ∀ ⦃t t' : ℝ⦄, t ≤ t' →
      g θ t * g θ' t' ≤ g θ t' * g θ' t := by
    intro θ' θ hθ t t' htt'
    have hθ_val : θ'.1 ≤ θ.1 := hθ
    have hg_nn : ∀ (η : {θ : ℝ // θ > 0}) (u : ℝ), 0 ≤ g η u := fun η u ↦ by
      by_cases hu : u ∈ Ioo (0 : ℝ) η.1
      · simp [g, hu, η.2.le]
      · simp [g, hu]
    by_cases ht' : t' ∈ Ioo (0 : ℝ) θ'.1
    · have ht'_θ : t' ∈ Ioo (0 : ℝ) θ.1 := ⟨ht'.1, lt_of_lt_of_le ht'.2 hθ_val⟩
      by_cases ht : t ∈ Ioo (0 : ℝ) θ.1
      · have ht_θ' : t ∈ Ioo (0 : ℝ) θ'.1 := ⟨ht.1, lt_of_le_of_lt htt' ht'.2⟩
        simp [g, ht, ht', ht'_θ, ht_θ', mul_comm]
      · simp only [g, indicator_of_notMem ht, zero_mul]
        exact mul_nonneg (hg_nn θ t') (hg_nn θ' t)
    · simp only [g, indicator_of_notMem ht', mul_zero]
      exact mul_nonneg (hg_nn θ t') (hg_nn θ' t)
  have hbf_lt : bayesFactor g π₀ g π₁ (3 / 2) < bayesFactor g π₀ g π₁ (1 / 2) := by
    rw [bayesFactor_apply, bayesFactor_apply, marginalDensity_dirac, marginalDensity_dirac,
      marginalDensity_dirac, marginalDensity_dirac]
    have h1 : g θ₁ (3 / 2) = 1 / 2 := by
      dsimp only [g, θ₁]
      rw [indicator_of_mem (show (3 / 2 : ℝ) ∈ Ioo 0 2 by norm_num)]
    have h2 : g θC (3 / 2) = 0 := by
      dsimp only [g, θC]
      rw [indicator_of_notMem (show (3 / 2 : ℝ) ∉ Ioo 0 1 by norm_num)]
    have h3 : g θ₁ (1 / 2) = 1 / 2 := by
      dsimp only [g, θ₁]
      rw [indicator_of_mem (show (1 / 2 : ℝ) ∈ Ioo 0 2 by norm_num)]
    have h4 : g θC (1 / 2) = 1 := by
      dsimp only [g, θC]
      rw [indicator_of_mem (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)]
      norm_num
    rw [h1, h2, h3, h4]
    norm_num
  refine ⟨hg_prob, htp2, hbf_lt, fun hmono ↦ ?_⟩
  have hle := hmono (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
  linarith

/-- **Counterexample 4 — Expected Null Size `αBar` (Eq. `(3.2)`) vs. Boundary Size `αHat` (Eq.
`(3.4)`) for Frequentist `IsUMPTest` (`main.tex:173, 182, 240-245`)**: on the Gaussian location
family `gaussianLocLaw` (`Θ₀ = (-∞, 0]`, `Θ₁ = (0, ∞)`), calibrating `φStar = statThresholdTest id
0 1` by `αBar = expectedType1Error gaussianLocLaw (Measure.dirac (-1)) φStar` under the interior
null prior `δ_{-1}` does **not** satisfy frequentist `IsUMPTest ... αBar φStar`, because boundary
Type-I error at `θ = 0` strictly exceeds `αBar`. -/
theorem counterexample_ump_level_bar_alpha_interior_prior :
    let φStar : ℝ → ℝ := statThresholdTest id 0 1
    let π₀ : Measure ℝ := Measure.dirac (-1)
    let αBar : ℝ := expectedType1Error gaussianLocLaw π₀ φStar
    (∀ᵐ θ' ∂π₀, θ' ≤ (0 : ℝ)) ∧
    αBar < pointNullType1Error gaussianLocLaw 0 φStar ∧
    ¬ IsUMPTest gaussianLocLaw {θ : ℝ | θ ≤ 0} {θ : ℝ | 0 < θ} αBar φStar := by
  intro φStar π₀ αBar
  have hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ (0 : ℝ) := by
    rw [ae_iff]
    have hset : {θ' : ℝ | ¬θ' ≤ 0} = Ioi (0 : ℝ) := by
      ext θ'
      simp
    rw [hset, Measure.dirac_apply' (-1) measurableSet_Ioi]
    simp
  have hφ_ind : φStar = (Ici (0 : ℝ)).indicator 1 := by
    ext x
    simp only [φStar, statThresholdTest_apply, id_eq]
    by_cases hx0 : (0 : ℝ) < x
    · rw [ite_eq_left hx0, indicator_of_mem (le_of_lt hx0), Pi.one_apply]
    · rw [ite_eq_right hx0]
      by_cases hxeq : x = 0
      · subst hxeq
        simp
      · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hxeq
        rw [ite_eq_right hxeq, indicator_of_notMem (not_le_of_gt hlt)]
  have hpow_neg1 : testPower φStar (gaussianLocLaw (-1)) = gaussianSurvivalPVal 1 := by
    rw [hφ_ind, testPower_indicator_one measurableSet_Ici]
    have hshift : gaussianLocLaw (-1) = (gaussianReal 0 1).map (· + (-1 : ℝ)) := by
      rw [gaussianLocLaw_def]
      simpa using (gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)).symm
    rw [hshift, map_measureReal_apply (measurable_add_const (-1 : ℝ)) measurableSet_Ici]
    have hpre : (fun x : ℝ ↦ x + (-1 : ℝ)) ⁻¹' Ici (0 : ℝ) = Ici (1 : ℝ) := by
      ext x
      simp only [mem_preimage, mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hpre, ← gaussianSurvivalPVal_def]
  have hpow_zero : testPower φStar (gaussianLocLaw 0) = gaussianSurvivalPVal 0 := by
    rw [hφ_ind, testPower_indicator_one measurableSet_Ici, gaussianLocLaw_def,
      ← gaussianSurvivalPVal_def]
  have hlt : αBar < pointNullType1Error gaussianLocLaw 0 φStar := by
    dsimp only [αBar, π₀]
    rw [expectedType1Error_dirac, pointNullType1Error_def, pointNullType1Error_def,
      hpow_neg1, hpow_zero]
    exact strictAnti_gaussianSurvivalPVal zero_lt_one
  refine ⟨hsupp₀, hlt, fun hump ↦ ?_⟩
  rw [isUMPTest_iff] at hump
  have hle := hump.2.1 0 (le_rfl : (0 : ℝ) ≤ 0)
  rw [pointNullType1Error_def] at hlt
  linarith

end Papers.arxiv_2110_15625

end
