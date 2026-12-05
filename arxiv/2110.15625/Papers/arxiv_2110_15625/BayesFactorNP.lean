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

public import Papers.arxiv_2110_15625.SimpleNeymanPearson

/-!
# Section 3: The Neyman–Pearson Lemma for Bayes Factors and Gibbs' Inequality

Formalizes Section 3 (`\label{sec:np_for_bf}`, `main.tex:165-211`) and the Section 5 frequentist
synthesis (`main.tex:249-252`) of Andrew Fowlie, *Neyman-Pearson lemma for Bayes factors*
(`arXiv:2110.15625`):

1. **Prior predictive measure & Tonelli–Fubini density representation (`main.tex:167-177`,
   eqs. `(3.1)`–`(3.3)`)**: marginalizing a parametric density model `(L, π)` produces the prior
   predictive measure `priorPredictiveMeasure P π` with density `marginalDensity L π`, and its
   rejection probability equals the prior-expected error rate / power.
2. **The Neyman–Pearson lemma for Bayes factors (`main.tex:171-177, 249-251`)**: the Bayes-factor
   contour `R = {D : B(D) ≥ B₀}` (and randomized quantile-calibrated Bayes-factor tests at every
   `αBar ∈ [0, 1]`) maximizes expected power `1 - β̄` for a fixed expected Type-I error rate `αBar`.
3. **Prior weight-function interpretation (`main.tex:178`)**: normalizing a positive parameter
   weight function `w` into a prior makes the resulting Bayes factor maximize `w`-weighted power.
4. **Maximum Type-I error rate `α̂`, Dirac prior equivalence, and simple-null reduction
   (`\label{eq:hat_alpha}`, `main.tex:180-192, 210-211`,
   eqs. `(3.4)`–`(3.5)`)**.
5. **Gibbs' inequality for expected log-Bayes factors under `H₀` (`main.tex:192-208`,
   eq. `(3.6)`)**: both the exact density-integral inequality (with strict `< 0` characterization)
   and its exact identification with `-klDiv P̄₀ P̂₀`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Iterated Expectation & Tonelli–Fubini Prior Predictive Bridges (Eqs. 3.1–3.3) -/

/-- Fubini/bind identity for the rejection probability of any randomized test `φ` under the prior
predictive measure `priorPredictiveMeasure P π` (`\label{eq:bar_alpha}`, `main.tex:173-175`). -/
theorem testPower_priorPredictiveMeasure_eq {Θ D : Type*}
    [MeasurableSpace Θ] [MeasurableSpace D]
    {P : Θ → Measure D} {π : Measure Θ} [IsFiniteMeasure π]
    [∀ θ, IsProbabilityMeasure (P θ)]
    (hP_meas : AEMeasurable P π) {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ (priorPredictiveMeasure P π) = ∫ θ, testPower φ (P θ) ∂π := by
  have hfin : IsFiniteMeasure (π.bind P) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hP_meas]
    simp [measure_lt_top π univ]
  have hint : Integrable φ (π.bind P) := @IsRandomizedTest.integrable D _ φ hφ (π.bind P) hfin
  rw [testPower_def, priorPredictiveMeasure_def, Measure.integral_bind hP_meas hint]
  simp_rw [← testPower_def]

/-- Equation `(3.2)` (`\label{eq:bar_alpha}`, `main.tex:173`): the Type-I error rate of `φ` under
the null prior predictive measure equals `expectedType1Error P₀ π₀ φ`. -/
theorem testPower_priorPredictive_eq_expectedType1Error {Θ₀ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace D]
    {P₀ : Θ₀ → Measure D} {π₀ : Measure Θ₀} [IsFiniteMeasure π₀]
    [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)]
    (hP₀ : AEMeasurable P₀ π₀) {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ (priorPredictiveMeasure P₀ π₀) = expectedType1Error P₀ π₀ φ := by
  rw [expectedType1Error_def]
  exact testPower_priorPredictiveMeasure_eq hP₀ hφ

/-- Equation `(3.3)` (`main.tex:174`): the power of `φ` under the alternative prior predictive
measure equals `expectedPower P₁ π₁ φ` (`1 - β̄`). -/
theorem testPower_priorPredictive_eq_expectedPower {Θ₁ D : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace D]
    {P₁ : Θ₁ → Measure D} {π₁ : Measure Θ₁} [IsFiniteMeasure π₁]
    [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₁ : AEMeasurable P₁ π₁) {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ (priorPredictiveMeasure P₁ π₁) = expectedPower P₁ π₁ φ := by
  rw [expectedPower_def]
  exact testPower_priorPredictiveMeasure_eq hP₁ hφ

/-- Region-level form of eq. `(3.2)` (`\label{eq:bar_alpha}`, `main.tex:173`):
`P(R | H₀) = ∫ P(R | H₀, θ₀) dπ₀(θ₀)`. -/
theorem regionType1Error_priorPredictive_eq {Θ₀ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace D]
    {P₀ : Θ₀ → Measure D} {π₀ : Measure Θ₀}
    [∀ θ₀, IsFiniteMeasure (P₀ θ₀)]
    (hP₀ : AEMeasurable P₀ π₀) {R : Set D} (hR : MeasurableSet R) :
    regionType1Error (priorPredictiveMeasure P₀ π₀) R =
      ∫ θ₀, regionType1Error (P₀ θ₀) R ∂π₀ := by
  simp_rw [regionType1Error_def]
  rw [priorPredictiveMeasure_def,
    Measure.bind_apply_real hP₀ hR (ae_of_all π₀ fun θ₀ ↦ measure_ne_top (P₀ θ₀) R)]

/-- Region-level form of eq. `(3.3)` (`main.tex:174`):
`P(R | H₁) = ∫ P(R | H₁, θ₁) dπ₁(θ₁)`. -/
theorem regionPower_priorPredictive_eq {Θ₁ D : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace D]
    {P₁ : Θ₁ → Measure D} {π₁ : Measure Θ₁}
    [∀ θ₁, IsFiniteMeasure (P₁ θ₁)]
    (hP₁ : AEMeasurable P₁ π₁) {R : Set D} (hR : MeasurableSet R) :
    regionPower (priorPredictiveMeasure P₁ π₁) R =
      ∫ θ₁, regionPower (P₁ θ₁) R ∂π₁ := by
  simp_rw [regionPower_def]
  rw [priorPredictiveMeasure_def,
    Measure.bind_apply_real hP₁ hR (ae_of_all π₁ fun θ₁ ↦ measure_ne_top (P₁ θ₁) R)]

/-- Measurability of a parametric `withDensity` family `θ ↦ ν.withDensity (ofReal ∘ L θ)` over an
s-finite reference measure `ν`. -/
theorem measurable_withDensity_parametric {Θ D : Type*}
    [MeasurableSpace Θ] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν] {L : Θ → D → ℝ} (hL : Measurable (Function.uncurry L)) :
    Measurable (fun θ ↦ ν.withDensity (fun d ↦ ENNReal.ofReal (L θ d))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_ind : Measurable (fun p : Θ × D ↦
      s.indicator (fun x ↦ ENNReal.ofReal (L p.1 x)) p.2) := by
    have h1 : Measurable (fun p : Θ × D ↦ ENNReal.ofReal (L p.1 p.2)) := hL.ennreal_ofReal
    have h2 : MeasurableSet (univ ×ˢ s : Set (Θ × D)) := MeasurableSet.univ.prod hs
    have heq : (fun p : Θ × D ↦ s.indicator (fun x ↦ ENNReal.ofReal (L p.1 x)) p.2) =
        (univ ×ˢ s).indicator (fun p : Θ × D ↦ ENNReal.ofReal (L p.1 p.2)) := by
      ext ⟨θ, d⟩
      by_cases hd : d ∈ s <;> simp [hd]
    rw [heq]
    exact h1.indicator h2
  have h_lint := h_ind.lintegral_prod_right' (ν := ν)
  have hcoe : (fun θ ↦ (ν.withDensity (fun d ↦ ENNReal.ofReal (L θ d))) s) =
      fun θ ↦ ∫⁻ d, s.indicator (fun x ↦ ENNReal.ofReal (L θ x)) d ∂ν := by
    ext θ
    rw [withDensity_apply _ hs, lintegral_indicator hs]
  rwa [hcoe]

/-- Joint measurability and s-finiteness of `π` imply measurability of `marginalDensity L π`. -/
theorem measurable_marginalDensity {Θ D : Type*}
    [MeasurableSpace Θ] [MeasurableSpace D]
    {L : Θ → D → ℝ} (hL : Measurable (Function.uncurry L))
    (π : Measure Θ) [SFinite π] :
    Measurable (marginalDensity L π) := by
  rw [marginalDensity_def]
  have hsm : StronglyMeasurable (fun p : Θ × D ↦ L p.1 p.2) := hL.stronglyMeasurable
  exact (hsm.integral_prod_left' (μ := π)).measurable

/-- **Tonelli–Fubini Prior Predictive Density Theorem (`main.tex:167-171`, eq. `(3.1)`)**:
if `P θ = ν.withDensity (ofReal ∘ L θ)` is a family of probability measures with jointly measurable
nonnegative likelihoods `L` and probability prior `π`, then `priorPredictiveMeasure P π` has
`ν`-density `marginalDensity L π`. -/
theorem priorPredictiveMeasure_eq_withDensity_marginalDensity {Θ D : Type*}
    [MeasurableSpace Θ] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν] {L : Θ → D → ℝ}
    (hL_meas : Measurable (Function.uncurry L)) (hL_nonneg : ∀ θ d, 0 ≤ L θ d)
    (π : Measure Θ) [IsProbabilityMeasure π]
    {P : Θ → Measure D} [∀ θ, IsProbabilityMeasure (P θ)]
    (hP : ∀ θ, P θ = ν.withDensity (fun d ↦ ENNReal.ofReal (L θ d))) :
    priorPredictiveMeasure P π =
      ν.withDensity (fun d ↦ ENNReal.ofReal (marginalDensity L π d)) := by
  have hP_eq : P = fun θ ↦ ν.withDensity (fun d ↦ ENNReal.ofReal (L θ d)) := funext hP
  have hP_meas : Measurable P := hP_eq ▸ measurable_withDensity_parametric ν hL_meas
  let M : D → ℝ≥0∞ := fun d ↦ ∫⁻ θ, ENNReal.ofReal (L θ d) ∂π
  have hbind_M : priorPredictiveMeasure P π = ν.withDensity M := by
    ext s hs
    rw [priorPredictiveMeasure_def, Measure.bind_apply hs hP_meas.aemeasurable,
      withDensity_apply _ hs]
    simp_rw [hP, withDensity_apply _ hs]
    exact lintegral_lintegral_swap (μ := π) (ν := ν.restrict s)
      hL_meas.ennreal_ofReal.aemeasurable
  have hprob : IsProbabilityMeasure (priorPredictiveMeasure P π) :=
    isProbabilityMeasure_priorPredictiveMeasure hP_meas.aemeasurable
  have hM_meas : Measurable M := hL_meas.ennreal_ofReal.lintegral_prod_left'
  have hM_int : ∫⁻ d, M d ∂ν ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hbind_M]
    exact @measure_ne_top D _ (priorPredictiveMeasure P π) ⟨hprob.measure_univ ▸ ENNReal.one_lt_top⟩
      univ
  have hM_ae_lt_top : ∀ᵐ d ∂ν, M d < ⊤ := ae_lt_top hM_meas hM_int
  rw [hbind_M]
  refine withDensity_congr_ae (hM_ae_lt_top.mono fun d hd ↦ ?_)
  have hL_d_meas : Measurable (fun θ ↦ L θ d) :=
    hL_meas.comp (measurable_id.prodMk measurable_const)
  have hL_d_int : Integrable (fun θ ↦ L θ d) π := by
    refine ⟨hL_d_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun θ ↦ ‖L θ d‖ₑ) = fun θ ↦ ENNReal.ofReal (L θ d) :=
      funext fun θ ↦ Real.eNorm_of_nonneg (hL_nonneg θ d)
    rw [HasFiniteIntegral, henorm]
    exact hd
  dsimp only
  rw [marginalDensity_apply,
    ofReal_integral_eq_lintegral_ofReal hL_d_int (ae_of_all π fun θ ↦ hL_nonneg θ d)]

/-- Strictly positive component likelihoods `L₀ θ₀ d > 0` (`ν`-a.e.) yield a strictly positive
marginal density `marginalDensity L₀ π₀ d > 0` (`ν`-a.e.) under any probability prior `π₀`. -/
theorem ae_marginalDensity_pos_of_pos {Θ₀ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν] {L₀ : Θ₀ → D → ℝ}
    (hL₀_meas : Measurable (Function.uncurry L₀))
    (hL₀_nonneg : ∀ θ₀ d, 0 ≤ L₀ θ₀ d)
    (hL₀_pos : ∀ θ₀, ∀ᵐ d ∂ν, 0 < L₀ θ₀ d)
    (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀]
    {P₀ : Θ₀ → Measure D} [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)]
    (hP₀ : ∀ θ₀, P₀ θ₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d))) :
    ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d := by
  let E : Set (Θ₀ × D) := {p | L₀ p.1 p.2 ≤ 0}
  have hE_meas : MeasurableSet E := measurableSet_le hL₀_meas measurable_const
  have h_ind_meas : Measurable (E.indicator (1 : (Θ₀ × D) → ℝ≥0∞)) :=
    measurable_const.indicator hE_meas
  have hswap : ∫⁻ d, (∫⁻ θ₀, E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d) ∂π₀) ∂ν = 0 := by
    rw [← lintegral_lintegral_swap
      (f := fun θ₀ d ↦ E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d)) h_ind_meas.aemeasurable]
    have hzero : ∀ θ₀ : Θ₀, ∫⁻ d, E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d) ∂ν = 0 := by
      intro θ₀
      have heq : (fun d ↦ E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d)) =
          {d | L₀ θ₀ d ≤ 0}.indicator 1 := by
        ext d
        by_cases hd : L₀ θ₀ d ≤ 0 <;> simp [E, hd]
      have hs_meas : MeasurableSet {d | L₀ θ₀ d ≤ 0} :=
        measurableSet_le (hL₀_meas.comp (measurable_const.prodMk measurable_id)) measurable_const
      rw [heq, lintegral_indicator_one hs_meas]
      simpa only [not_lt] using ae_iff.mp (hL₀_pos θ₀)
    simp [hzero]
  have hae_null : ∀ᵐ d ∂ν, ∫⁻ θ₀, E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d) ∂π₀ = 0 :=
    (lintegral_eq_zero_iff h_ind_meas.lintegral_prod_left').mp hswap
  have hP₀_eq : P₀ = fun θ₀ ↦ ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d)) := funext hP₀
  have hP₀_meas : Measurable P₀ := hP₀_eq ▸ measurable_withDensity_parametric ν hL₀_meas
  have hprob : IsProbabilityMeasure (priorPredictiveMeasure P₀ π₀) :=
    isProbabilityMeasure_priorPredictiveMeasure hP₀_meas.aemeasurable
  let M : D → ℝ≥0∞ := fun d ↦ ∫⁻ θ₀, ENNReal.ofReal (L₀ θ₀ d) ∂π₀
  have hbind_M : priorPredictiveMeasure P₀ π₀ = ν.withDensity M := by
    ext s hs
    rw [priorPredictiveMeasure_def, Measure.bind_apply hs hP₀_meas.aemeasurable,
      withDensity_apply _ hs]
    simp_rw [hP₀, withDensity_apply _ hs]
    exact lintegral_lintegral_swap (μ := π₀) (ν := ν.restrict s)
      hL₀_meas.ennreal_ofReal.aemeasurable
  have hM_int : ∫⁻ d, M d ∂ν ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hbind_M]
    exact @measure_ne_top D _ (priorPredictiveMeasure P₀ π₀)
      ⟨hprob.measure_univ ▸ ENNReal.one_lt_top⟩ univ
  have hM_lt_top : ∀ᵐ d ∂ν, M d < ⊤ :=
    ae_lt_top hL₀_meas.ennreal_ofReal.lintegral_prod_left' hM_int
  filter_upwards [hae_null, hM_lt_top] with d hd_null hd_fin
  have hL_d_meas : Measurable (fun θ₀ ↦ L₀ θ₀ d) :=
    hL₀_meas.comp (measurable_id.prodMk measurable_const)
  have hL_d_int : Integrable (fun θ₀ ↦ L₀ θ₀ d) π₀ := by
    refine ⟨hL_d_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun θ₀ ↦ ‖L₀ θ₀ d‖ₑ) = fun θ₀ ↦ ENNReal.ofReal (L₀ θ₀ d) :=
      funext fun θ₀ ↦ Real.eNorm_of_nonneg (hL₀_nonneg θ₀ d)
    rw [HasFiniteIntegral, henorm]
    exact hd_fin
  have hle_zero : π₀ {θ₀ | L₀ θ₀ d ≤ 0} = 0 := by
    have heq : {θ₀ | L₀ θ₀ d ≤ 0}.indicator (1 : Θ₀ → ℝ≥0∞) =
        fun θ₀ ↦ E.indicator (1 : (Θ₀ × D) → ℝ≥0∞) (θ₀, d) := by
      ext θ₀
      by_cases h : L₀ θ₀ d ≤ 0 <;> simp [E, h]
    rw [← lintegral_indicator_one (measurableSet_le hL_d_meas measurable_const), heq]
    exact hd_null
  rw [marginalDensity_apply,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all π₀ fun θ₀ ↦ hL₀_nonneg θ₀ d) hL_d_int]
  have hsupp_sub : {θ₀ | 0 < L₀ θ₀ d} ⊆ Function.support (fun θ₀ ↦ L₀ θ₀ d) :=
    fun θ₀ hpos ↦ hpos.ne'
  have hpos_meas_one : π₀ {θ₀ | 0 < L₀ θ₀ d} = 1 := by
    have hcompl : {θ₀ | 0 < L₀ θ₀ d} = {θ₀ | L₀ θ₀ d ≤ 0}ᶜ := by
      ext θ₀
      simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_le hL_d_meas measurable_const), hle_zero,
      tsub_zero]
  exact lt_of_lt_of_le zero_lt_one (hpos_meas_one ▸ measure_mono hsupp_sub)

/-! ### 2. The Neyman–Pearson Lemma for Bayes Factors (Section 3) -/

/-- **Neyman–Pearson Lemma for Bayes Factors — Prior Predictive Optimality
(`\label{sec:np_for_bf}`, `main.tex:171-177, 249-251`)**: the Bayes-factor contour
`R = bfContourRegion L₀ π₀ L₁ π₁ B₀` is most powerful (`IsMostPowerfulTest`) between the null and
alternative prior predictive measures at its achieved expected Type-I error rate. -/
theorem isMostPowerfulTest_bfContourRegion {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν]
    {L₀ : Θ₀ → D → ℝ} {L₁ : Θ₁ → D → ℝ}
    (hL₀_meas : Measurable (Function.uncurry L₀)) (hL₁_meas : Measurable (Function.uncurry L₁))
    (hL₀_nonneg : ∀ θ₀ d, 0 ≤ L₀ θ₀ d) (hL₁_nonneg : ∀ θ₁ d, 0 ≤ L₁ θ₁ d)
    (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀]
    (π₁ : Measure Θ₁) [IsProbabilityMeasure π₁]
    {P₀ : Θ₀ → Measure D} [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)]
    {P₁ : Θ₁ → Measure D} [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₀ : ∀ θ₀, P₀ θ₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d)))
    (hP₁ : ∀ θ₁, P₁ θ₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₁ θ₁ d)))
    (hm₀_pos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d) (B₀ : ℝ) :
    IsMostPowerfulTest (priorPredictiveMeasure P₀ π₀) (priorPredictiveMeasure P₁ π₁)
      (regionType1Error (priorPredictiveMeasure P₀ π₀) (bfContourRegion L₀ π₀ L₁ π₁ B₀))
      ((bfContourRegion L₀ π₀ L₁ π₁ B₀).indicator 1) := by
  have hP₀_eq : P₀ = fun θ₀ ↦ ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d)) := funext hP₀
  have hP₁_eq : P₁ = fun θ₁ ↦ ν.withDensity (fun d ↦ ENNReal.ofReal (L₁ θ₁ d)) := funext hP₁
  have hP₀_meas : Measurable P₀ := hP₀_eq ▸ measurable_withDensity_parametric ν hL₀_meas
  have hP₁_meas : Measurable P₁ := hP₁_eq ▸ measurable_withDensity_parametric ν hL₁_meas
  have hprob₀ : IsProbabilityMeasure (priorPredictiveMeasure P₀ π₀) :=
    isProbabilityMeasure_priorPredictiveMeasure hP₀_meas.aemeasurable
  have hprob₁ : IsProbabilityMeasure (priorPredictiveMeasure P₁ π₁) :=
    isProbabilityMeasure_priorPredictiveMeasure hP₁_meas.aemeasurable
  have hrep₀ := priorPredictiveMeasure_eq_withDensity_marginalDensity ν hL₀_meas hL₀_nonneg π₀ hP₀
  have hrep₁ := priorPredictiveMeasure_eq_withDensity_marginalDensity ν hL₁_meas hL₁_nonneg π₁ hP₁
  rw [bfContourRegion_def]
  exact @isMostPowerfulTest_lrContourRegion D _ ν
    (priorPredictiveMeasure P₀ π₀) (priorPredictiveMeasure P₁ π₁) hprob₀ hprob₁
    (marginalDensity L₀ π₀) (marginalDensity L₁ π₁) hrep₀ hrep₁
    (measurable_marginalDensity hL₀_meas π₀) (measurable_marginalDensity hL₁_meas π₁)
    hm₀_pos (ae_of_all ν (marginalDensity_nonneg π₁ hL₁_nonneg)) B₀

/-- **Neyman–Pearson Lemma for Bayes Factors — Expected Error-Rate Form
(`\label{eq:bar_alpha}`, `main.tex:171-177, 249-251`)**: among all randomized tests `φ` whose
expected Type-I error rate `ᾱ = expectedType1Error P₀ π₀ φ` is at most that of the Bayes-factor
contour `R = {D : B(D) ≥ B₀}`, `R` maximizes the expected power `1 - β̄ = expectedPower P₁ π₁`. -/
theorem bfContourRegion_maximizes_expectedPower {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν]
    {L₀ : Θ₀ → D → ℝ} {L₁ : Θ₁ → D → ℝ}
    (hL₀_meas : Measurable (Function.uncurry L₀)) (hL₁_meas : Measurable (Function.uncurry L₁))
    (hL₀_nonneg : ∀ θ₀ d, 0 ≤ L₀ θ₀ d) (hL₁_nonneg : ∀ θ₁ d, 0 ≤ L₁ θ₁ d)
    (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀]
    (π₁ : Measure Θ₁) [IsProbabilityMeasure π₁]
    {P₀ : Θ₀ → Measure D} [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)]
    {P₁ : Θ₁ → Measure D} [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₀ : ∀ θ₀, P₀ θ₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d)))
    (hP₁ : ∀ θ₁, P₁ θ₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₁ θ₁ d)))
    (hm₀_pos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d)
    (B₀ : ℝ) {φ : D → ℝ} (hφ : IsRandomizedTest φ)
    (hsize : expectedType1Error P₀ π₀ φ ≤
      expectedType1Error P₀ π₀ ((bfContourRegion L₀ π₀ L₁ π₁ B₀).indicator 1)) :
    expectedPower P₁ π₁ φ ≤
      expectedPower P₁ π₁ ((bfContourRegion L₀ π₀ L₁ π₁ B₀).indicator 1) := by
  have hP₀_meas : Measurable P₀ :=
    (funext hP₀) ▸ measurable_withDensity_parametric ν hL₀_meas
  have hP₁_meas : Measurable P₁ :=
    (funext hP₁) ▸ measurable_withDensity_parametric ν hL₁_meas
  let R := bfContourRegion L₀ π₀ L₁ π₁ B₀
  have hR_meas : MeasurableSet R := by
    dsimp only [R]
    rw [bfContourRegion_def]
    exact measurableSet_lrContourRegion (measurable_marginalDensity hL₀_meas π₀)
      (measurable_marginalDensity hL₁_meas π₁) B₀
  have hindR : IsRandomizedTest (R.indicator 1) := isRandomizedTest_indicator_one hR_meas
  have hmp := isMostPowerfulTest_iff.mp (isMostPowerfulTest_bfContourRegion ν
    hL₀_meas hL₁_meas hL₀_nonneg hL₁_nonneg π₀ π₁ hP₀ hP₁ hm₀_pos B₀)
  rw [← testPower_priorPredictive_eq_expectedType1Error hP₀_meas.aemeasurable hφ,
    ← testPower_priorPredictive_eq_expectedType1Error hP₀_meas.aemeasurable hindR,
    testPower_indicator_eq_regionType1Error _ hR_meas] at hsize
  have hpow := hmp.2.2 φ hφ hsize
  rwa [testPower_priorPredictive_eq_expectedPower hP₁_meas.aemeasurable hφ,
    testPower_priorPredictive_eq_expectedPower hP₁_meas.aemeasurable hindR] at hpow

/-- **Measure-Theoretic Bayes-Factor Exact-Size Existence (`main.tex:171-177`)**: for any
measurable probability-measure families `P₀, P₁`, any probability priors `π₀, π₁`, and any target
expected Type-I error rate `αBar ∈ [0, 1]`, there exists a randomized Bayes-factor threshold test
with exact `expectedType1Error P₀ π₀ φStar = αBar` maximizing `expectedPower P₁ π₁`. -/
theorem exists_bayesFactor_test_exact_expectedType1Error {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    {P₀ : Θ₀ → Measure D} {P₁ : Θ₁ → Measure D}
    [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)] [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₀ : Measurable P₀) (hP₁ : Measurable P₁)
    (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀]
    (π₁ : Measure Θ₁) [IsProbabilityMeasure π₁]
    {αBar : ℝ} (hαBar : αBar ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : D → ℝ, IsRandomizedTest φStar ∧
      expectedType1Error P₀ π₀ φStar = αBar ∧
      ∀ φ, IsRandomizedTest φ → expectedType1Error P₀ π₀ φ ≤ αBar →
        expectedPower P₁ π₁ φ ≤ expectedPower P₁ π₁ φStar := by
  have hprob₀ : IsProbabilityMeasure (priorPredictiveMeasure P₀ π₀) :=
    isProbabilityMeasure_priorPredictiveMeasure hP₀.aemeasurable
  have hprob₁ : IsProbabilityMeasure (priorPredictiveMeasure P₁ π₁) :=
    isProbabilityMeasure_priorPredictiveMeasure hP₁.aemeasurable
  obtain ⟨φStar, hmp, hsize_eq⟩ := @exists_isMostPowerfulTest_and_testPower_eq D _
    (priorPredictiveMeasure P₀ π₀) (priorPredictiveMeasure P₁ π₁) hprob₀ hprob₁ αBar hαBar
  obtain ⟨hφStar, _, hopt⟩ := isMostPowerfulTest_iff.mp hmp
  refine ⟨φStar, hφStar, ?_, fun φ hφ hle ↦ ?_⟩
  · rwa [← testPower_priorPredictive_eq_expectedType1Error hP₀.aemeasurable hφStar]
  · rw [← testPower_priorPredictive_eq_expectedPower hP₁.aemeasurable hφ,
      ← testPower_priorPredictive_eq_expectedPower hP₁.aemeasurable hφStar]
    apply hopt φ hφ
    rwa [testPower_priorPredictive_eq_expectedType1Error hP₀.aemeasurable hφ]

/-! ### 3. Parameter Weight-Function Interpretation of Priors (Section 3, `main.tex:178`) -/

/-- Normalized weight prior `f(θ₁) = w(θ₁) p(θ₁ | H₁) / ∫ w(θ) p(θ | H₁) dθ` (`main.tex:178`). -/
def reweightedPrior {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) (w : Θ → ℝ) : Measure Θ :=
  π.withDensity (fun θ ↦ ENNReal.ofReal (w θ / ∫ ϑ, w ϑ ∂π))

lemma reweightedPrior_def {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) (w : Θ → ℝ) :
    reweightedPrior π w = π.withDensity (fun θ ↦ ENNReal.ofReal (w θ / ∫ ϑ, w ϑ ∂π)) := by rfl

theorem isProbabilityMeasure_reweightedPrior {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) {w : Θ → ℝ} (hw_nn : ∀ θ, 0 ≤ w θ)
    (hw_int : Integrable w π) (hw_pos : 0 < ∫ ϑ, w ϑ ∂π) :
    IsProbabilityMeasure (reweightedPrior π w) := by
  refine ⟨?_⟩
  rw [reweightedPrior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hd_int : Integrable (fun θ ↦ w θ / ∫ ϑ, w ϑ ∂π) π := hw_int.div_const _
  have hd_nn : 0 ≤ᵐ[π] fun θ ↦ w θ / ∫ ϑ, w ϑ ∂π :=
    ae_of_all π fun θ ↦ div_nonneg (hw_nn θ) hw_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn, integral_div,
    div_self hw_pos.ne', ENNReal.ofReal_one]

/-- Expected power under `reweightedPrior π₁ w` equals the normalized `w`-weighted expected power
(`main.tex:178`). -/
theorem expectedPower_reweightedPrior_eq {Θ₁ D : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace D]
    (P₁ : Θ₁ → Measure D) (π₁ : Measure Θ₁) {w : Θ₁ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ θ₁, 0 ≤ w θ₁) (hw_pos : 0 < ∫ ϑ, w ϑ ∂π₁)
    (φ : D → ℝ) :
    expectedPower P₁ (reweightedPrior π₁ w) φ =
      (∫ θ₁, w θ₁ * testPower φ (P₁ θ₁) ∂π₁) / ∫ ϑ, w ϑ ∂π₁ := by
  have hd_meas : Measurable (fun θ₁ ↦ ENNReal.ofReal (w θ₁ / ∫ ϑ, w ϑ ∂π₁)) :=
    (hw_meas.div_const _).ennreal_ofReal
  rw [expectedPower_def, reweightedPrior_def,
    integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all π₁ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_div]
  refine integral_congr_ae (ae_of_all π₁ fun θ₁ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (hw_nn θ₁) hw_pos.le), smul_eq_mul, div_mul_eq_mul_div]

/-! ### 4. Maximum Type-I Error Rate `α̂` and Simple-Null Reduction (`main.tex:180-192, 210-211`) -/

/-- **Maximum Type-I Error Rate Optimality (`\label{eq:hat_alpha}`,
`main.tex:180-192`)**: if `θHat₀ ∈ S₀` attains the maximum Type-I error rate of
`R = maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀` across `S₀ ⊆ Θ₀`, then `R` has worst-case null size
at most `α̂ = regionType1Error (P₀ θHat₀) R` across `S₀` and maximizes `expectedPower P₁ π₁` over
all randomized tests `φ` satisfying `∀ θ₀ ∈ S₀, testPower φ (P₀ θ₀) ≤ α̂`. -/
theorem maxNullBfContourRegion_maximizes_expectedPower {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [MeasurableSpace Θ₁] [MeasurableSpace D]
    (ν : Measure D) [SFinite ν]
    {L₀ : Θ₀ → D → ℝ} {L₁ : Θ₁ → D → ℝ}
    (hL₀_meas : Measurable (Function.uncurry L₀)) (hL₁_meas : Measurable (Function.uncurry L₁))
    (hL₀_nonneg : ∀ θ₀ d, 0 ≤ L₀ θ₀ d) (hL₁_nonneg : ∀ θ₁ d, 0 ≤ L₁ θ₁ d)
    {S₀ : Set Θ₀} {θHat₀ : Θ₀} (hθHat₀ : θHat₀ ∈ S₀)
    (π₁ : Measure Θ₁) [IsProbabilityMeasure π₁]
    {P₀ : Θ₀ → Measure D} [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)]
    {P₁ : Θ₁ → Measure D} [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₀ : ∀ θ₀, P₀ θ₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θ₀ d)))
    (hP₁ : ∀ θ₁, P₁ θ₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₁ θ₁ d)))
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < L₀ θHat₀ d) (B₀ : ℝ)
    (hmax_null : ∀ θ₀ ∈ S₀,
      regionType1Error (P₀ θ₀) (maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀) ≤
        regionType1Error (P₀ θHat₀) (maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀)) :
    let R := maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀
    let αHat := regionType1Error (P₀ θHat₀) R
    (∀ θ₀ ∈ S₀, regionType1Error (P₀ θ₀) R ≤ αHat) ∧
      ∀ φ, IsRandomizedTest φ → (∀ θ₀ ∈ S₀, testPower φ (P₀ θ₀) ≤ αHat) →
        expectedPower P₁ π₁ φ ≤ expectedPower P₁ π₁ (R.indicator 1) := by
  let R := maxNullBfContourRegion L₀ θHat₀ L₁ π₁ B₀
  let αHat := regionType1Error (P₀ θHat₀) R
  refine ⟨hmax_null, fun φ hφ hsize ↦ ?_⟩
  have hm₀_pos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ (Measure.dirac θHat₀) d := by
    filter_upwards [hp₀_pos] with d hd
    rwa [marginalDensity_dirac]
  have hR_eq : R = bfContourRegion L₀ (Measure.dirac θHat₀) L₁ π₁ B₀ :=
    (bfContourRegion_dirac_left_eq L₀ θHat₀ L₁ π₁ B₀).symm
  have hR_meas : MeasurableSet R := by
    dsimp only [R]
    rw [maxNullBfContourRegion_def]
    exact measurableSet_lrContourRegion
      (hL₀_meas.comp (measurable_const.prodMk measurable_id))
      (measurable_marginalDensity hL₁_meas π₁) B₀
  have hsize_dirac : expectedType1Error P₀ (Measure.dirac θHat₀) φ ≤
      expectedType1Error P₀ (Measure.dirac θHat₀) (R.indicator 1) := by
    rw [expectedType1Error_dirac, expectedType1Error_dirac,
      pointNullType1Error_def, pointNullType1Error_def,
      testPower_indicator_eq_regionType1Error (P₀ θHat₀) hR_meas]
    exact hsize θHat₀ hθHat₀
  rw [hR_eq] at hsize_dirac
  rw [← bfContourRegion_dirac_left_eq L₀ θHat₀ L₁ π₁ B₀]
  exact bfContourRegion_maximizes_expectedPower ν hL₀_meas hL₁_meas hL₀_nonneg hL₁_nonneg
    (Measure.dirac θHat₀) π₁ hP₀ hP₁ hm₀_pos B₀ hφ hsize_dirac

/-- **Simple Null Hypothesis Reduction (`main.tex:210-211, 251`)**: when `Θ₀` is a singleton
parameter space (`Subsingleton Θ₀`), every probability prior `π₀` on `Θ₀` equals `Measure.dirac θ₀`,
so `ᾱ = α̂ = α` (`expectedType1Error = pointNullType1Error = testPower`) and `bayesFactor` equals
`maxNullBayesFactor`. -/
theorem simple_null_error_rates_and_bf_eq {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀] [Subsingleton Θ₀]
    [MeasurableSpace Θ₁] [MeasurableSpace D]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀] (θ₀ : Θ₀)
    (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁)
    (P₀ : Θ₀ → Measure D) (φ : D → ℝ) :
    π₀ = Measure.dirac θ₀ ∧
      expectedType1Error P₀ π₀ φ = pointNullType1Error P₀ θ₀ φ ∧
      pointNullType1Error P₀ θ₀ φ = testPower φ (P₀ θ₀) ∧
      bayesFactor L₀ π₀ L₁ π₁ = maxNullBayesFactor L₀ θ₀ L₁ π₁ := by
  have hπ₀ : π₀ = Measure.dirac θ₀ := by
    ext s hs
    by_cases hθ : θ₀ ∈ s
    · have hs_univ : s = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x θ₀ ▸ hθ
      rw [hs_univ, measure_univ, measure_univ]
    · have hs_empty : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦
        hθ (Subsingleton.elim x θ₀ ▸ hx)
      rw [hs_empty, measure_empty, measure_empty]
  refine ⟨hπ₀, ?_, pointNullType1Error_def P₀ θ₀ φ, ?_⟩
  · rw [hπ₀, expectedType1Error_dirac]
  · rw [hπ₀, bayesFactor_dirac_left_eq_maxNullBayesFactor]

/-! ### 5. Gibbs' Inequality for Expected Log-Bayes Factors under `H₀` (`main.tex:192-208`) -/

/-- **Gibbs' Inequality for Expected Log-Bayes Factors (`main.tex:192-208`, eq. `(3.6)`)**:
under the null prior predictive density `m₀ = marginalDensity L₀ π₀`, whenever `m₀ d > 0` implies
both `L₀ θHat₀ d > 0` and `marginalDensity L₁ π₁ d > 0` (`ν`-a.e.) and the log-Bayes-factor
difference is integrable under `m₀ · ν`, the expected log-preference for `H₁` from `bayesFactor`
never exceeds that from `maxNullBayesFactor`:
`∫ (log B(D) - log B̂(D)) p(D | H₀) dν(D) ≤ 0`. -/
theorem expected_log_bayesFactor_sub_le_zero {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    {ν PBar₀ PHat₀ : Measure D} [IsProbabilityMeasure PBar₀] [IsProbabilityMeasure PHat₀]
    {L₀ : Θ₀ → D → ℝ} (π₀ : Measure Θ₀) (θHat₀ : Θ₀)
    {L₁ : Θ₁ → D → ℝ} (π₁ : Measure Θ₁)
    (hL₀_meas : Measurable (marginalDensity L₀ π₀))
    (hHat_meas : Measurable (L₀ θHat₀))
    (hL₀_nn : ∀ θ₀ d, 0 ≤ L₀ θ₀ d)
    (hPBar₀ : PBar₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (marginalDensity L₀ π₀ d)))
    (hPHat₀ : PHat₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θHat₀ d)))
    (hpos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d →
      0 < L₀ θHat₀ d ∧ 0 < marginalDensity L₁ π₁ d)
    (hint : Integrable (fun d ↦
      (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) - Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
        marginalDensity L₀ π₀ d) ν) :
    ∫ d, (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
        marginalDensity L₀ π₀ d ∂ν ≤ 0 := by
  let m₀ := marginalDensity L₀ π₀
  let m₁ := marginalDensity L₁ π₁
  let pHat₀ := L₀ θHat₀
  have hm₀_nn : ∀ d, 0 ≤ m₀ d := marginalDensity_nonneg π₀ hL₀_nn
  have hpHat_nn : ∀ d, 0 ≤ pHat₀ d := hL₀_nn θHat₀
  have hm₀_int : Integrable m₀ ν := by
    refine ⟨hL₀_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun d ↦ ‖m₀ d‖ₑ) = fun d ↦ ENNReal.ofReal (m₀ d) :=
      funext fun d ↦ Real.eNorm_of_nonneg (hm₀_nn d)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hPBar₀]
    exact measure_lt_top PBar₀ univ
  have hpHat_int : Integrable pHat₀ ν := by
    refine ⟨hHat_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun d ↦ ‖pHat₀ d‖ₑ) = fun d ↦ ENNReal.ofReal (pHat₀ d) :=
      funext fun d ↦ Real.eNorm_of_nonneg (hpHat_nn d)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hPHat₀]
    exact measure_lt_top PHat₀ univ
  have h_one_m₀ : ∫ d, m₀ d ∂ν = 1 := by
    have h := @probReal_univ D _ PBar₀ _
    rw [measureReal_def, hPBar₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm₀_int (ae_of_all ν hm₀_nn),
      ENNReal.toReal_ofReal (integral_nonneg hm₀_nn)] at h
    exact h
  have h_one_pHat : ∫ d, pHat₀ d ∂ν = 1 := by
    have h := @probReal_univ D _ PHat₀ _
    rw [measureReal_def, hPHat₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpHat_int (ae_of_all ν hpHat_nn),
      ENNReal.toReal_ofReal (integral_nonneg hpHat_nn)] at h
    exact h
  have hae_le : ∀ᵐ d ∂ν,
      (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) * m₀ d ≤ pHat₀ d - m₀ d := by
    filter_upwards [hpos] with d hd
    rcases eq_or_lt_of_le (hm₀_nn d) with hm₀_zero | hm₀_pos
    · rw [← hm₀_zero, mul_zero, sub_zero]
      exact hpHat_nn d
    · obtain ⟨hpHat_pos, hm₁_pos⟩ := hd hm₀_pos
      have hlog_eq : Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
          Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d) = Real.log (pHat₀ d / m₀ d) := by
        rw [bayesFactor_apply, maxNullBayesFactor_apply,
          Real.log_div hm₁_pos.ne' hm₀_pos.ne', Real.log_div hm₁_pos.ne' hpHat_pos.ne',
          Real.log_div hpHat_pos.ne' hm₀_pos.ne']
        ring
      rw [hlog_eq]
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpHat_pos hm₀_pos)
      calc Real.log (pHat₀ d / m₀ d) * m₀ d
          ≤ (pHat₀ d / m₀ d - 1) * m₀ d := mul_le_mul_of_nonneg_right hlog_le hm₀_pos.le
        _ = pHat₀ d - m₀ d := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hm₀_pos.ne']
  calc ∫ d, (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
          Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) * m₀ d ∂ν
      ≤ ∫ d, (pHat₀ d - m₀ d) ∂ν := integral_mono_ae hint (hpHat_int.sub hm₀_int) hae_le
    _ = ∫ d, pHat₀ d ∂ν - ∫ d, m₀ d ∂ν := integral_sub hpHat_int hm₀_int
    _ = 0 := by rw [h_one_pHat, h_one_m₀, sub_self]

/-- **Strict Gibbs Inequality Characterization (`main.tex:192-208`, eq. `(3.6)`)**: equality holds
in `expected_log_bayesFactor_sub_le_zero` if and only if `marginalDensity L₀ π₀ =ᵐ[ν] L₀ θHat₀`;
consequently, whenever `¬ (marginalDensity L₀ π₀ =ᵐ[ν] L₀ θHat₀)`, the expected log-Bayes-factor
difference is strictly negative (`< 0`). -/
theorem expected_log_bayesFactor_sub_lt_zero_of_not_ae_eq {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    {ν PBar₀ PHat₀ : Measure D} [IsProbabilityMeasure PBar₀] [IsProbabilityMeasure PHat₀]
    {L₀ : Θ₀ → D → ℝ} (π₀ : Measure Θ₀) (θHat₀ : Θ₀)
    {L₁ : Θ₁ → D → ℝ} (π₁ : Measure Θ₁)
    (hL₀_meas : Measurable (marginalDensity L₀ π₀))
    (hHat_meas : Measurable (L₀ θHat₀))
    (hL₀_nn : ∀ θ₀ d, 0 ≤ L₀ θ₀ d)
    (hPBar₀ : PBar₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (marginalDensity L₀ π₀ d)))
    (hPHat₀ : PHat₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θHat₀ d)))
    (hpos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d →
      0 < L₀ θHat₀ d ∧ 0 < marginalDensity L₁ π₁ d)
    (hint : Integrable (fun d ↦
      (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) - Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
        marginalDensity L₀ π₀ d) ν)
    (hne : ¬ (marginalDensity L₀ π₀ =ᵐ[ν] L₀ θHat₀)) :
    ∫ d, (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
        marginalDensity L₀ π₀ d ∂ν < 0 := by
  have hle := expected_log_bayesFactor_sub_le_zero π₀ θHat₀ π₁ hL₀_meas hHat_meas hL₀_nn
    hPBar₀ hPHat₀ hpos hint
  refine lt_of_le_of_ne hle fun heq_zero ↦ hne ?_
  let m₀ := marginalDensity L₀ π₀
  let pHat₀ := L₀ θHat₀
  let g : D → ℝ := fun d ↦
    (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) - Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
      m₀ d
  have hm₀_nn : ∀ d, 0 ≤ m₀ d := marginalDensity_nonneg π₀ hL₀_nn
  have hpHat_nn : ∀ d, 0 ≤ pHat₀ d := hL₀_nn θHat₀
  have hm₀_int : Integrable m₀ ν := by
    refine ⟨hL₀_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun d ↦ ‖m₀ d‖ₑ) = fun d ↦ ENNReal.ofReal (m₀ d) :=
      funext fun d ↦ Real.eNorm_of_nonneg (hm₀_nn d)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hPBar₀]
    exact measure_lt_top PBar₀ univ
  have hpHat_int : Integrable pHat₀ ν := by
    refine ⟨hHat_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun d ↦ ‖pHat₀ d‖ₑ) = fun d ↦ ENNReal.ofReal (pHat₀ d) :=
      funext fun d ↦ Real.eNorm_of_nonneg (hpHat_nn d)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hPHat₀]
    exact measure_lt_top PHat₀ univ
  have h_one_m₀ : ∫ d, m₀ d ∂ν = 1 := by
    have h := @probReal_univ D _ PBar₀ _
    rw [measureReal_def, hPBar₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm₀_int (ae_of_all ν hm₀_nn),
      ENNReal.toReal_ofReal (integral_nonneg hm₀_nn)] at h
    exact h
  have h_one_pHat : ∫ d, pHat₀ d ∂ν = 1 := by
    have h := @probReal_univ D _ PHat₀ _
    rw [measureReal_def, hPHat₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpHat_int (ae_of_all ν hpHat_nn),
      ENNReal.toReal_ofReal (integral_nonneg hpHat_nn)] at h
    exact h
  let Δ : D → ℝ := fun d ↦ (pHat₀ d - m₀ d) - g d
  have hΔ_int : Integrable Δ ν := (hpHat_int.sub hm₀_int).sub hint
  have hΔ_nn : 0 ≤ᵐ[ν] Δ := by
    filter_upwards [hpos] with d hd
    dsimp only [Pi.zero_apply, Δ, g]
    rcases eq_or_lt_of_le (hm₀_nn d) with hm₀_zero | hm₀_pos
    · rw [← hm₀_zero, mul_zero, sub_zero, sub_zero]
      exact hpHat_nn d
    · obtain ⟨hpHat_pos, hm₁_pos⟩ := hd hm₀_pos
      have hlog_eq : Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
          Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d) = Real.log (pHat₀ d / m₀ d) := by
        rw [bayesFactor_apply, maxNullBayesFactor_apply,
          Real.log_div hm₁_pos.ne' hm₀_pos.ne', Real.log_div hm₁_pos.ne' hpHat_pos.ne',
          Real.log_div hpHat_pos.ne' hm₀_pos.ne']
        ring
      rw [hlog_eq]
      have hle_pt := mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (div_pos hpHat_pos hm₀_pos)) hm₀_pos.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hm₀_pos.ne'] at hle_pt
      linarith
  have hΔ_int_zero : ∫ d, Δ d ∂ν = 0 := by
    dsimp only [Δ]
    rw [integral_sub (f := fun d ↦ pHat₀ d - m₀ d) (g := g) (hpHat_int.sub hm₀_int) hint,
      integral_sub hpHat_int hm₀_int,
      h_one_pHat, h_one_m₀, sub_self, zero_sub, neg_eq_zero]
    exact heq_zero
  have hΔ_ae_zero : Δ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hΔ_int_zero
  filter_upwards [hΔ_ae_zero, hpos] with d hd_zero hd_pos
  dsimp only [Δ, g, Pi.zero_apply] at hd_zero
  rcases eq_or_lt_of_le (hm₀_nn d) with hm₀_zero | hm₀_pos
  · change m₀ d = pHat₀ d
    rw [← hm₀_zero] at hd_zero ⊢
    linarith
  · obtain ⟨hpHat_pos, hm₁_pos⟩ := hd_pos hm₀_pos
    have hlog_eq : Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d) = Real.log (pHat₀ d / m₀ d) := by
      rw [bayesFactor_apply, maxNullBayesFactor_apply,
        Real.log_div hm₁_pos.ne' hm₀_pos.ne', Real.log_div hm₁_pos.ne' hpHat_pos.ne',
        Real.log_div hpHat_pos.ne' hm₀_pos.ne']
      ring
    rw [hlog_eq] at hd_zero
    by_contra hne_d
    have hratio_ne : pHat₀ d / m₀ d ≠ 1 := by
      intro hr1
      exact hne_d ((div_eq_one_iff_eq hm₀_pos.ne').mp hr1).symm
    have hstrict := mul_lt_mul_of_pos_right
      (Real.log_lt_sub_one_of_pos (div_pos hpHat_pos hm₀_pos) hratio_ne) hm₀_pos
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hm₀_pos.ne'] at hstrict
    linarith

/-- **Kullback–Leibler Divergence Representation of Eq. `(3.6)` (`main.tex:192-208`)**:
for probability measures `PBar₀, PHat₀` with positive `ν`-densities `m₀ = marginalDensity L₀ π₀` and
`pHat₀ = L₀ θHat₀` and positive alternative marginal density `m₁ = marginalDensity L₁ π₁`
(`ν`-a.e.), the expected log-Bayes-factor difference equals `-(klDiv PBar₀ PHat₀).toReal`. -/
theorem expected_log_bayesFactor_sub_eq_neg_klDiv {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    {ν PBar₀ PHat₀ : Measure D}
    [IsProbabilityMeasure PBar₀] [IsProbabilityMeasure PHat₀]
    {L₀ : Θ₀ → D → ℝ} (π₀ : Measure Θ₀) (θHat₀ : Θ₀)
    {L₁ : Θ₁ → D → ℝ} (π₁ : Measure Θ₁)
    (hL₀_meas : Measurable (marginalDensity L₀ π₀))
    (hHat_meas : Measurable (L₀ θHat₀))
    (hm₀_pos : ∀ᵐ d ∂ν, 0 < marginalDensity L₀ π₀ d)
    (hpHat_pos : ∀ᵐ d ∂ν, 0 < L₀ θHat₀ d)
    (hm₁_pos : ∀ᵐ d ∂ν, 0 < marginalDensity L₁ π₁ d)
    (hPBar₀ : PBar₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (marginalDensity L₀ π₀ d)))
    (hPHat₀ : PHat₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (L₀ θHat₀ d))) :
    ∫ d, (Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) *
        marginalDensity L₀ π₀ d ∂ν =
      -(klDiv PBar₀ PHat₀).toReal := by
  let m₀ := marginalDensity L₀ π₀
  let pHat₀ := L₀ θHat₀
  have hquot : PBar₀ = PHat₀.withDensity
      (fun d ↦ ENNReal.ofReal (if 0 < pHat₀ d then m₀ d / pHat₀ d else 0)) :=
    withDensity_eq_withDensity_div hPHat₀ hPBar₀ hHat_meas hL₀_meas hpHat_pos
  have hac : PBar₀ ≪ PHat₀ := hquot ▸ withDensity_absolutelyContinuous _ _
  have h_kl := toReal_klDiv_of_measure_eq hac
    (by rw [measure_univ, measure_univ] : PBar₀ univ = PHat₀ univ)
  have hm_quot : Measurable (fun d ↦ ENNReal.ofReal (if 0 < pHat₀ d then m₀ d / pHat₀ d else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_const hHat_meas)
      (hL₀_meas.div hHat_meas) measurable_const).ennreal_ofReal
  have hrn : PBar₀.rnDeriv PHat₀ =ᵐ[PHat₀]
      fun d ↦ ENNReal.ofReal (if 0 < pHat₀ d then m₀ d / pHat₀ d else 0) :=
    hquot ▸ Measure.rnDeriv_withDensity PHat₀ hm_quot
  have hac_ν : PBar₀ ≪ ν := hPBar₀ ▸ withDensity_absolutelyContinuous _ _
  have hllr_ae : llr PBar₀ PHat₀ =ᵐ[PBar₀]
      fun d ↦ -(Real.log (bayesFactor L₀ π₀ L₁ π₁ d) -
        Real.log (maxNullBayesFactor L₀ θHat₀ L₁ π₁ d)) := by
    filter_upwards [hac.ae_le hrn, hac_ν hm₀_pos, hac_ν hpHat_pos, hac_ν hm₁_pos]
      with d hdrn hd0 hdHat hd1
    rw [llr, hdrn, ite_eq_left hdHat,
      ENNReal.toReal_ofReal (div_nonneg hd0.le hdHat.le),
      bayesFactor_apply, maxNullBayesFactor_apply,
      Real.log_div hd0.ne' hdHat.ne',
      Real.log_div hd1.ne' hd0.ne',
      Real.log_div hd1.ne' hdHat.ne']
    ring
  rw [h_kl, integral_congr_ae hllr_ae, integral_neg, neg_neg, hPBar₀,
    integral_withDensity_eq_integral_toReal_smul hL₀_meas.ennreal_ofReal
      (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hm₀_pos.mono fun d hd0 ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hd0.le, smul_eq_mul, mul_comm]

end Papers.arxiv_2110_15625

end
