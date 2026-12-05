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

public import Papers.arxiv_2110_15625.Defs

/-!
# Sections 1 & 2: Significance Testing, Weighted Error Sums, and the Neyman–Pearson Lemma

Formalizes the mathematical claims in Sections 1 and 2 of Andrew Fowlie,
*Neyman-Pearson lemma for Bayes factors* (`arXiv:2110.15625`):

1. **Uniform *p*-value calibration (`main.tex:117`)**: rejecting `H₀` when `p < α` has exact
   Type-I error rate `α` whenever the *p*-value is uniformly distributed on `[0, 1]` under `H₀`.
2. **Bayesian posterior-odds update (`main.tex:121-125`, eq. `(1.1)`)**: posterior model odds equal
   the Bayes factor times prior model odds.
3. **Power maximization vs. Type-II error minimization (`main.tex:135-139`, eqs. `(1.3)`–`(1.4)`)**
   and **weighted error sum equivalence (`\label{eq:weighted_sum}`, `main.tex:141-146`,
   eq. `(1.5)`)**: for `w₂ > 0`, any region or test minimizing `W = w₁ α + w₂ β` maximizes power
   `1 - β` at its achieved size `α'`, and for `w₁ ≥ 0, w₂ > 0` the likelihood-ratio threshold at
   `lam₀ = w₁ / w₂` minimizes `W`.
4. **The simple Neyman–Pearson lemma (`\label{sec:np}`, `main.tex:149-158`, eq. `(2.1)`)**:
   optimality, exact-size calibration under atomless likelihood ratios (and randomized quantile
   calibration in general), and almost-everywhere contour uniqueness of
   `R = {D : λ(D) ≥ lam₀}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Uniform p-Value Type-I Error Rate and Bayes Odds Update (Section 1) -/

/-- If a *p*-value statistic `pval : D → ℝ` is uniformly distributed on `[0, 1]` under `P₀`, then
rejecting `H₀` when `pval < α` yields exact Type-I error rate `α` for every `α ∈ [0, 1]`
(`main.tex:117`). -/
theorem regionType1Error_pValueRejectRegion_of_uniform {D : Type*} [MeasurableSpace D]
    {P₀ : Measure D} {pval : D → ℝ} (hpval : Measurable pval)
    (hunif : P₀.map pval = volume.restrict (Icc (0 : ℝ) 1))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    regionType1Error P₀ (pValueRejectRegion pval α) = α := by
  rw [regionType1Error_def, pValueRejectRegion_eq_preimage,
    ← map_measureReal_apply hpval measurableSet_Iio, hunif,
    measureReal_restrict_apply measurableSet_Iio]
  have hinter : Iio α ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) α := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hα.2⟩⟩
  rw [hinter, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hα.1]

/-- **Bayes' Rule Odds Update (`main.tex:121-125`, eq. `(1.1)`)**: multiplying prior model odds
`pH₁ / pH₀` by the Bayes factor `B(D)` yields the normalized posterior model odds. -/
theorem posterior_odds_eq_bayesFactor_mul_prior_odds {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    (L₀ : Θ₀ → D → ℝ) (π₀ : Measure Θ₀) (L₁ : Θ₁ → D → ℝ) (π₁ : Measure Θ₁)
    (d : D) {pH₀ pH₁ : ℝ} (hpH₀ : 0 < pH₀) (hpH₁ : 0 ≤ pH₁)
    (hm₀ : 0 < marginalDensity L₀ π₀ d) (hm₁ : 0 ≤ marginalDensity L₁ π₁ d) :
    let Z := marginalDensity L₀ π₀ d * pH₀ + marginalDensity L₁ π₁ d * pH₁
    (marginalDensity L₁ π₁ d * pH₁ / Z) / (marginalDensity L₀ π₀ d * pH₀ / Z) =
      bayesFactor L₀ π₀ L₁ π₁ d * (pH₁ / pH₀) := by
  intro Z
  have hZ_pos : 0 < Z := add_pos_of_pos_of_nonneg (mul_pos hm₀ hpH₀) (mul_nonneg hm₁ hpH₁)
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hm₀_ne : marginalDensity L₀ π₀ d ≠ 0 := hm₀.ne'
  have hpH₀_ne : pH₀ ≠ 0 := hpH₀.ne'
  rw [bayesFactor_apply, div_div_div_cancel_right₀ hZ_ne, mul_div_mul_comm]

/-! ### 2. Type-II Error Minimization and Weighted Error Sum Equivalence (Section 1) -/

/-- Maximizing test power `1 - β` at level `α` is equivalent to minimizing Type-II error rate
`β = 1 - testPower φ P₁` (`main.tex:135-139`). -/
theorem isMostPowerfulTest_iff_min_type2Error {D : Type*} [MeasurableSpace D]
    (P₀ P₁ : Measure D) (α : ℝ) (φStar : D → ℝ) :
    IsMostPowerfulTest P₀ P₁ α φStar ↔
      IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
        ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α →
          1 - testPower φStar P₁ ≤ 1 - testPower φ P₁ := by
  rw [isMostPowerfulTest_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun φ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Region-level equivalence between maximizing power `1 - β = P(R | H₁)` and minimizing Type-II
error rate `β = 1 - P(R | H₁)` (`main.tex:135-139`). -/
theorem regionPower_le_iff_regionType2Error_le {D : Type*} [MeasurableSpace D]
    (P₁ : Measure D) (R RStar : Set D) :
    regionPower P₁ R ≤ regionPower P₁ RStar ↔
      regionType2Error P₁ RStar ≤ regionType2Error P₁ R := by
  rw [regionType2Error_def, regionType2Error_def]
  constructor <;> intro h <;> linarith

/-- **Weighted Error Sum Fixed-Size Optimality (`main.tex:141-146`, eq. `(1.5)`)**: if `0 < w₂`
and a rejection region `RStar` minimizes `W = w₁ α + w₂ β` over all measurable regions, then
among all measurable regions `R` of the same Type-I size `α' = regionType1Error P₀ RStar`, `RStar`
maximizes power `1 - β = regionPower P₁`. -/
theorem maximizes_regionPower_of_min_regionWeightedErrorSum {D : Type*} [MeasurableSpace D]
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) {P₀ P₁ : Measure D}
    {RStar : Set D} (hRStar : MeasurableSet RStar)
    (hmin : ∀ R, MeasurableSet R →
      regionWeightedErrorSum w₁ w₂ P₀ P₁ RStar ≤ regionWeightedErrorSum w₁ w₂ P₀ P₁ R)
    {R : Set D} (hR : MeasurableSet R)
    (hsize : regionType1Error P₀ R = regionType1Error P₀ RStar) :
    regionPower P₁ R ≤ regionPower P₁ RStar := by
  have _ := hRStar
  have hle := hmin R hR
  rw [regionWeightedErrorSum_def, regionWeightedErrorSum_def, hsize,
    regionType2Error_def, regionType2Error_def] at hle
  have hmul : w₂ * (regionPower P₁ R - regionPower P₁ RStar) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hmul hw₂]

/-- **Weighted Error Sum Most-Powerful Optimality (`main.tex:141-146`, eq. `(1.5)`)**: when
`0 ≤ w₁` and `0 < w₂`, any randomized test `φStar` minimizing `weightedErrorSum w₁ w₂ P₀ P₁` is
most powerful (`IsMostPowerfulTest`) at its achieved size `α' = testPower φStar P₀`. -/
theorem isMostPowerfulTest_of_min_weightedErrorSum {D : Type*} [MeasurableSpace D]
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 < w₂) {P₀ P₁ : Measure D}
    {φStar : D → ℝ} (hφStar : IsRandomizedTest φStar)
    (hmin : ∀ φ, IsRandomizedTest φ →
      weightedErrorSum w₁ w₂ P₀ P₁ φStar ≤ weightedErrorSum w₁ w₂ P₀ P₁ φ) :
    IsMostPowerfulTest P₀ P₁ (testPower φStar P₀) φStar := by
  rw [isMostPowerfulTest_iff]
  refine ⟨hφStar, le_rfl, fun φ hφ hsize ↦ ?_⟩
  have hle := hmin φ hφ
  rw [weightedErrorSum_def, weightedErrorSum_def] at hle
  have hw₁_term : 0 ≤ w₁ * (testPower φStar P₀ - testPower φ P₀) :=
    mul_nonneg hw₁ (sub_nonneg.mpr hsize)
  have hmul : w₂ * (testPower φ P₁ - testPower φStar P₁) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hmul hw₂]

/-- Conversely, for arbitrary finite measures `P₀, P₁`, `0 ≤ w₁`, `0 < w₂`, and `γ ∈ [0, 1]`, the
Neyman–Pearson threshold test `npTest P₀ P₁ (w₁ / w₂) γ` minimizes `weightedErrorSum w₁ w₂ P₀ P₁`
over all randomized tests (`\label{eq:weighted_sum}`, `main.tex:143-146`). -/
theorem weightedErrorSum_npTest_le {D : Type*} [MeasurableSpace D]
    (P₀ P₁ : Measure D) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    weightedErrorSum w₁ w₂ P₀ P₁ (npTest P₀ P₁ (w₁ / w₂) γ) ≤
      weightedErrorSum w₁ w₂ P₀ P₁ φ := by
  have hex := npTest_excess_power_le P₀ P₁ (w₁ / w₂) hγ hφ
  have hmul := mul_le_mul_of_nonneg_left hex hw₂.le
  have hcancel : w₂ * (w₁ / w₂ * (testPower (npTest P₀ P₁ (w₁ / w₂) γ) P₀ - testPower φ P₀)) =
      w₁ * (testPower (npTest P₀ P₁ (w₁ / w₂) γ) P₀ - testPower φ P₀) := by
    rw [← mul_assoc, mul_div_cancel₀ w₁ hw₂.ne']
  rw [hcancel] at hmul
  rw [weightedErrorSum_def, weightedErrorSum_def]
  linarith

/-! ### 3. The Simple Neyman–Pearson Lemma for Likelihood-Ratio Contours (Section 2) -/

private lemma integrable_density_of_withDensity_prob {D : Type*} [MeasurableSpace D]
    {ν P : Measure D} [IsFiniteMeasure P] {p : D → ℝ}
    (hP : P = ν.withDensity (fun d ↦ ENNReal.ofReal (p d)))
    (hp_meas : Measurable p) (hp_nonneg : 0 ≤ᵐ[ν] p) :
    Integrable p ν := by
  refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
  have henorm : (fun d ↦ ‖p d‖ₑ) =ᵐ[ν] fun d ↦ ENNReal.ofReal (p d) :=
    hp_nonneg.mono fun _ hd ↦ Real.eNorm_of_nonneg hd
  have hlint : ∫⁻ d, ‖p d‖ₑ ∂ν = P univ := by
    rw [lintegral_congr_ae henorm, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hP]
  rw [HasFiniteIntegral, hlint]
  exact measure_lt_top P univ

private lemma testPower_eq_integral_mul_density {D : Type*} [MeasurableSpace D]
    {ν P : Measure D} {p : D → ℝ}
    (hP : P = ν.withDensity (fun d ↦ ENNReal.ofReal (p d)))
    (hp_meas : Measurable p) (hp_nonneg : 0 ≤ᵐ[ν] p) (φ : D → ℝ) :
    testPower φ P = ∫ d, φ d * p d ∂ν := by
  rw [testPower_def, hP, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hp_nonneg.mono fun d hd ↦ ?_)
  change (ENNReal.ofReal (p d)).toReal • φ d = φ d * p d
  rw [ENNReal.toReal_ofReal hd, smul_eq_mul, mul_comm]

/-- **Simple Neyman–Pearson Excess-Power Identity (`\label{sec:np}`, `main.tex:151-156`)**:
for densities `p₀, p₁` against `ν` with `p₀ > 0` `ν`-a.e. and `p₁ ≥ 0` `ν`-a.e., the indicator of
`lrContourRegion p₀ p₁ lam₀` satisfies `lam₀ (α(R) - β_φ(P₀)) ≤ (1 - β(R)) - β_φ(P₁)` for every
randomized test `φ` and every `lam₀ ∈ ℝ`. -/
theorem lrContourRegion_excess_power_le {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁)
    (lam₀ : ℝ) {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    let R := lrContourRegion p₀ p₁ lam₀
    lam₀ * (regionType1Error P₀ R - testPower φ P₀) ≤
      regionPower P₁ R - testPower φ P₁ := by
  intro R
  have hR_meas : MeasurableSet R := measurableSet_lrContourRegion hp₀_meas hp₁_meas lam₀
  have hp₀_nn : 0 ≤ᵐ[ν] p₀ := hp₀_pos.mono fun _ h ↦ h.le
  have hp₀_int : Integrable p₀ ν := integrable_density_of_withDensity_prob hP₀ hp₀_meas hp₀_nn
  have hp₁_int : Integrable p₁ ν := integrable_density_of_withDensity_prob hP₁ hp₁_meas hp₁_nonneg
  let indR : D → ℝ := R.indicator 1
  have hindR : IsRandomizedTest indR := isRandomizedTest_indicator_one hR_meas
  have hbdd : ∀ {ψ q : D → ℝ}, IsRandomizedTest ψ → Integrable q ν →
      Integrable (fun d ↦ ψ d * q d) ν := fun hψ hq ↦
    hq.bdd_mul hψ.measurable.aestronglyMeasurable
      (ae_of_all ν fun d ↦ by rw [Real.norm_of_nonneg (hψ.nonneg d)]; exact hψ.le_one d)
  have hi_R1 := hbdd hindR hp₁_int
  have hi_φ1 := hbdd hφ hp₁_int
  have hi_R0 := hbdd hindR hp₀_int
  have hi_φ0 := hbdd hφ hp₀_int
  have hae_nonneg : ∀ᵐ d ∂ν,
      0 ≤ (indR d - φ d) * (p₁ d - lam₀ * p₀ d) := by
    filter_upwards [hp₀_pos] with d hd0
    have hiff : lam₀ * p₀ d ≤ p₁ d ↔ d ∈ R := by
      rw [mem_lrContourRegion_iff, simpleLikelihoodRatio_apply, le_div_iff₀ hd0]
    by_cases hdR : d ∈ R
    · have hind_val : indR d = 1 := indicator_of_mem hdR 1
      rw [hind_val]
      exact mul_nonneg (sub_nonneg.mpr (hφ.le_one d)) (sub_nonneg.mpr (hiff.mpr hdR))
    · have hind_val : indR d = 0 := indicator_of_notMem hdR 1
      rw [hind_val, zero_sub]
      have hlt : p₁ d < lam₀ * p₀ d := lt_of_not_ge (mt hiff.mp hdR)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg d)) (sub_nonpos.mpr hlt.le)
  have hint_nonneg : 0 ≤ ∫ d, (indR d - φ d) * (p₁ d - lam₀ * p₀ d) ∂ν :=
    integral_nonneg_of_ae hae_nonneg
  have hint_eq : ∫ d, (indR d - φ d) * (p₁ d - lam₀ * p₀ d) ∂ν =
      (regionPower P₁ R - testPower φ P₁) - lam₀ * (regionType1Error P₀ R - testPower φ P₀) := by
    calc ∫ d, (indR d - φ d) * (p₁ d - lam₀ * p₀ d) ∂ν
        = ∫ d, ((indR d * p₁ d - φ d * p₁ d) - lam₀ * (indR d * p₀ d - φ d * p₀ d)) ∂ν := by
            congr 1 with d
            ring
      _ = (∫ d, (indR d * p₁ d - φ d * p₁ d) ∂ν) -
            ∫ d, lam₀ * (indR d * p₀ d - φ d * p₀ d) ∂ν :=
            integral_sub (hi_R1.sub hi_φ1) ((hi_R0.sub hi_φ0).const_mul lam₀)
      _ = (regionPower P₁ R - testPower φ P₁) -
            lam₀ * (regionType1Error P₀ R - testPower φ P₀) := by
            rw [integral_sub hi_R1 hi_φ1, integral_const_mul, integral_sub hi_R0 hi_φ0,
              ← testPower_eq_integral_mul_density hP₁ hp₁_meas hp₁_nonneg indR,
              ← testPower_eq_integral_mul_density hP₁ hp₁_meas hp₁_nonneg φ,
              ← testPower_eq_integral_mul_density hP₀ hp₀_meas hp₀_nn indR,
              ← testPower_eq_integral_mul_density hP₀ hp₀_meas hp₀_nn φ,
              testPower_indicator_eq_regionPower P₁ hR_meas,
              testPower_indicator_eq_regionType1Error P₀ hR_meas]
  rw [hint_eq] at hint_nonneg
  linarith

/-- **The Simple Neyman–Pearson Lemma (`\label{sec:np}`, `main.tex:151-156`, eq. `(2.1)`)**:
for probability measures `P₀, P₁` with densities `p₀, p₁` against `ν` (`p₀ > 0` `ν`-a.e.,
`p₁ ≥ 0` `ν`-a.e.), the likelihood-ratio contour `R = {D : λ(D) ≥ lam₀}` is most powerful at its
achieved size `α = regionType1Error P₀ R` whenever `0 ≤ lam₀` (in fact for every `lam₀ ∈ ℝ`). -/
theorem isMostPowerfulTest_lrContourRegion {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁) (lam₀ : ℝ) :
    IsMostPowerfulTest P₀ P₁
      (regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀))
      ((lrContourRegion p₀ p₁ lam₀).indicator 1) := by
  let R := lrContourRegion p₀ p₁ lam₀
  have hR_meas : MeasurableSet R := measurableSet_lrContourRegion hp₀_meas hp₁_meas lam₀
  rw [isMostPowerfulTest_iff]
  refine ⟨isRandomizedTest_indicator_one hR_meas, ?_, fun φ hφ hsize ↦ ?_⟩
  · rw [testPower_indicator_eq_regionType1Error P₀ hR_meas]
  · rw [testPower_indicator_eq_regionPower P₁ hR_meas]
    rcases le_or_gt 0 lam₀ with hlam₀ | hlam₀
    · have hex := lrContourRegion_excess_power_le hP₀ hP₁ hp₀_meas hp₁_meas hp₀_pos hp₁_nonneg
        lam₀ hφ
      linarith [mul_nonneg hlam₀ (sub_nonneg.mpr hsize)]
    · have hR_ae : ∀ᵐ d ∂ν, d ∈ R := by
        filter_upwards [hp₀_pos, hp₁_nonneg] with d hd0 hd1
        rw [mem_lrContourRegion_iff, simpleLikelihoodRatio_apply]
        exact hlam₀.le.trans (div_nonneg hd1 hd0.le)
      have hac₁ : P₁ ≪ ν := hP₁ ▸ withDensity_absolutelyContinuous _ _
      have hind_ae : R.indicator (1 : D → ℝ) =ᵐ[P₁] 1 := by
        filter_upwards [hac₁ hR_ae] with d hd
        exact indicator_of_mem hd 1
      have hpow₁ : regionPower P₁ R = 1 := by
        rw [← testPower_indicator_eq_regionPower P₁ hR_meas, testPower_def,
          integral_congr_ae hind_ae, Pi.one_def, integral_const, smul_eq_mul, mul_one,
          probReal_univ]
      rw [hpow₁]
      exact hφ.testPower_le_one P₁

/-- Region-level corollary of the Neyman–Pearson lemma (`main.tex:151-156`): among all measurable
rejection regions `R'` with `regionType1Error P₀ R' ≤ regionType1Error P₀ R`, the likelihood-ratio
contour `R = lrContourRegion p₀ p₁ lam₀` maximizes `regionPower P₁`. -/
theorem lrContourRegion_maximizes_regionPower {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁)
    (lam₀ : ℝ) {R' : Set D} (hR' : MeasurableSet R')
    (hsize : regionType1Error P₀ R' ≤ regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀)) :
    regionPower P₁ R' ≤ regionPower P₁ (lrContourRegion p₀ p₁ lam₀) := by
  have hmp := isMostPowerfulTest_iff.mp
    (isMostPowerfulTest_lrContourRegion hP₀ hP₁ hp₀_meas hp₁_meas hp₀_pos hp₁_nonneg lam₀)
  have hR_meas := measurableSet_lrContourRegion hp₀_meas hp₁_meas lam₀
  have hle := hmp.2.2 (R'.indicator 1) (isRandomizedTest_indicator_one hR')
    (by rwa [testPower_indicator_eq_regionType1Error P₀ hR'])
  rwa [testPower_indicator_eq_regionPower P₁ hR', testPower_indicator_eq_regionPower P₁ hR_meas]
    at hle

/-- Likelihood-ratio contour minimization of the weighted error sum `W = w₁ α + w₂ β`
(`\label{eq:weighted_sum}`, `main.tex:143-146`). -/
theorem regionWeightedErrorSum_lrContourRegion_le {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁)
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) {R' : Set D} (hR' : MeasurableSet R') :
    regionWeightedErrorSum w₁ w₂ P₀ P₁ (lrContourRegion p₀ p₁ (w₁ / w₂)) ≤
      regionWeightedErrorSum w₁ w₂ P₀ P₁ R' := by
  have hex := lrContourRegion_excess_power_le hP₀ hP₁ hp₀_meas hp₁_meas hp₀_pos hp₁_nonneg
    (w₁ / w₂) (isRandomizedTest_indicator_one hR')
  rw [testPower_indicator_eq_regionType1Error P₀ hR', testPower_indicator_eq_regionPower P₁ hR']
    at hex
  have hmul := mul_le_mul_of_nonneg_left hex hw₂.le
  rw [← mul_assoc, mul_div_cancel₀ w₁ hw₂.ne'] at hmul
  rw [regionWeightedErrorSum_def, regionWeightedErrorSum_def,
    regionType2Error_def, regionType2Error_def]
  linarith

/-- **Non-Randomized Contour Exact-Size Calibration (`main.tex:155-156`)**: if `α ∈ (0, 1)` and
the `(1 - α)`-quantile `lam₀` of `simpleLikelihoodRatio p₀ p₁` under `P₀` has zero atom mass
`P₀({λ = lam₀}) = 0`, then `R = lrContourRegion p₀ p₁ lam₀` has exact Type-I error rate `α` and is
most powerful at level `α`. -/
theorem lrContourRegion_exact_size_of_no_atom {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hatom : P₀.real {d | simpleLikelihoodRatio p₀ p₁ d =
      (P₀.map (simpleLikelihoodRatio p₀ p₁)).quantile (1 - α)} = 0) :
    let lam₀ := (P₀.map (simpleLikelihoodRatio p₀ p₁)).quantile (1 - α)
    regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀) = α ∧
      IsMostPowerfulTest P₀ P₁ α ((lrContourRegion p₀ p₁ lam₀).indicator 1) := by
  let lam₀ := (P₀.map (simpleLikelihoodRatio p₀ p₁)).quantile (1 - α)
  have hlam_meas : Measurable (simpleLikelihoodRatio p₀ p₁) :=
    measurable_simpleLikelihoodRatio hp₀_meas hp₁_meas
  let μL := P₀.map (simpleLikelihoodRatio p₀ p₁)
  have _ : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hlam_meas.aemeasurable).mpr inferInstance
  have hIio : μL.real (Iio lam₀) ≤ 1 - α := μL.measureReal_Iio_quantile_le (sub_pos.mpr hα.2)
  have hIic : 1 - α ≤ μL.real (Iic lam₀) := by
    have h := μL.le_cdf_quantile (sub_lt_self 1 hα.1)
    rwa [cdf_eq_real] at h
  have hatom_map : μL.real {lam₀} = 0 := by
    rw [map_measureReal_apply hlam_meas (measurableSet_singleton lam₀)]
    exact hatom
  have hIic_eq : μL.real (Iic lam₀) = μL.real (Iio lam₀) + μL.real {lam₀} := by
    have hunion : Iic lam₀ = Iio lam₀ ∪ {lam₀} := Iio_union_right.symm
    rw [hunion, measureReal_union (by simp) (measurableSet_singleton lam₀)]
  have hIci_eq : μL.real (Ici lam₀) = 1 - μL.real (Iio lam₀) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have hsize : regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀) = α := by
    rw [regionType1Error_def, lrContourRegion_eq_preimage,
      ← map_measureReal_apply hlam_meas measurableSet_Ici]
    change μL.real (Ici lam₀) = α
    linarith
  refine ⟨hsize, ?_⟩
  have hmp := isMostPowerfulTest_lrContourRegion hP₀ hP₁ hp₀_meas hp₁_meas hp₀_pos hp₁_nonneg lam₀
  rwa [hsize] at hmp

/-- **Almost-Everywhere Uniqueness of Likelihood-Ratio Contours (`main.tex:155`)**: when `0 < lam₀`,
any randomized test `φ` of Type-I error at most `regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀)`
that attains the maximal power `regionPower P₁ (lrContourRegion p₀ p₁ lam₀)` has exact Type-I error
`regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀)` and agrees `ν`-almost everywhere with
`(lrContourRegion p₀ p₁ lam₀).indicator 1` away from the boundary `{λ(D) = lam₀}`. -/
theorem ae_eq_lrContourRegion_of_max_power {D : Type*} [MeasurableSpace D]
    {ν P₀ P₁ : Measure D} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p₀ p₁ : D → ℝ}
    (hP₀ : P₀ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₀ d)))
    (hP₁ : P₁ = ν.withDensity (fun d ↦ ENNReal.ofReal (p₁ d)))
    (hp₀_meas : Measurable p₀) (hp₁_meas : Measurable p₁)
    (hp₀_pos : ∀ᵐ d ∂ν, 0 < p₀ d) (hp₁_nonneg : 0 ≤ᵐ[ν] p₁)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) {φ : D → ℝ} (hφ : IsRandomizedTest φ)
    (hsize : testPower φ P₀ ≤ regionType1Error P₀ (lrContourRegion p₀ p₁ lam₀))
    (hpow : testPower φ P₁ = regionPower P₁ (lrContourRegion p₀ p₁ lam₀)) :
    let R := lrContourRegion p₀ p₁ lam₀
    testPower φ P₀ = regionType1Error P₀ R ∧
      ∀ᵐ d ∂ν, simpleLikelihoodRatio p₀ p₁ d ≠ lam₀ → φ d = R.indicator 1 d := by
  intro R
  have hex := lrContourRegion_excess_power_le hP₀ hP₁ hp₀_meas hp₁_meas hp₀_pos hp₁_nonneg lam₀ hφ
  have hdiff_nonpos : regionType1Error P₀ R - testPower φ P₀ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hpow]) hlam₀
  have heq₀ : testPower φ P₀ = regionType1Error P₀ R := by linarith
  refine ⟨heq₀, ?_⟩
  have hR_meas : MeasurableSet R := measurableSet_lrContourRegion hp₀_meas hp₁_meas lam₀
  have hp₀_nn : 0 ≤ᵐ[ν] p₀ := hp₀_pos.mono fun _ h ↦ h.le
  have hp₀_int : Integrable p₀ ν := integrable_density_of_withDensity_prob hP₀ hp₀_meas hp₀_nn
  have hp₁_int : Integrable p₁ ν := integrable_density_of_withDensity_prob hP₁ hp₁_meas hp₁_nonneg
  let indR : D → ℝ := R.indicator 1
  have hindR : IsRandomizedTest indR := isRandomizedTest_indicator_one hR_meas
  have hbdd : ∀ {ψ q : D → ℝ}, IsRandomizedTest ψ → Integrable q ν →
      Integrable (fun d ↦ ψ d * q d) ν := fun hψ hq ↦
    hq.bdd_mul hψ.measurable.aestronglyMeasurable
      (ae_of_all ν fun d ↦ by rw [Real.norm_of_nonneg (hψ.nonneg d)]; exact hψ.le_one d)
  let Δ : D → ℝ := fun d ↦ (indR d - φ d) * (p₁ d - lam₀ * p₀ d)
  have hΔ_int : Integrable Δ ν := by
    refine (((hbdd hindR hp₁_int).sub (hbdd hφ hp₁_int)).sub
      (((hbdd hindR hp₀_int).sub (hbdd hφ hp₀_int)).const_mul lam₀)).congr
      (ae_of_all ν fun d ↦ ?_)
    dsimp only [Pi.sub_apply, Δ]
    ring
  have hΔ_nn : 0 ≤ᵐ[ν] Δ := by
    filter_upwards [hp₀_pos] with d hd0
    dsimp only [Pi.zero_apply, Δ]
    have hiff : lam₀ * p₀ d ≤ p₁ d ↔ d ∈ R := by
      rw [mem_lrContourRegion_iff, simpleLikelihoodRatio_apply, le_div_iff₀ hd0]
    by_cases hdR : d ∈ R
    · rw [show indR d = 1 from indicator_of_mem hdR 1]
      exact mul_nonneg (sub_nonneg.mpr (hφ.le_one d)) (sub_nonneg.mpr (hiff.mpr hdR))
    · rw [show indR d = 0 from indicator_of_notMem hdR 1, zero_sub]
      have hlt : p₁ d < lam₀ * p₀ d := lt_of_not_ge (mt hiff.mp hdR)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg d)) (sub_nonpos.mpr hlt.le)
  have hΔ_zero : ∫ d, Δ d ∂ν = 0 := by
    have hi_R1 := hbdd hindR hp₁_int
    have hi_φ1 := hbdd hφ hp₁_int
    have hi_R0 := hbdd hindR hp₀_int
    have hi_φ0 := hbdd hφ hp₀_int
    calc ∫ d, Δ d ∂ν
        = ∫ d, ((indR d * p₁ d - φ d * p₁ d) - lam₀ * (indR d * p₀ d - φ d * p₀ d)) ∂ν := by
            congr 1 with d
            dsimp only [Δ]
            ring
      _ = (∫ d, (indR d * p₁ d - φ d * p₁ d) ∂ν) -
            ∫ d, lam₀ * (indR d * p₀ d - φ d * p₀ d) ∂ν :=
            integral_sub (hi_R1.sub hi_φ1) ((hi_R0.sub hi_φ0).const_mul lam₀)
      _ = (regionPower P₁ R - testPower φ P₁) -
            lam₀ * (regionType1Error P₀ R - testPower φ P₀) := by
            rw [integral_sub hi_R1 hi_φ1, integral_const_mul, integral_sub hi_R0 hi_φ0,
              ← testPower_eq_integral_mul_density hP₁ hp₁_meas hp₁_nonneg indR,
              ← testPower_eq_integral_mul_density hP₁ hp₁_meas hp₁_nonneg φ,
              ← testPower_eq_integral_mul_density hP₀ hp₀_meas hp₀_nn indR,
              ← testPower_eq_integral_mul_density hP₀ hp₀_meas hp₀_nn φ,
              testPower_indicator_eq_regionPower P₁ hR_meas,
              testPower_indicator_eq_regionType1Error P₀ hR_meas]
      _ = 0 := by rw [hpow, heq₀]; ring
  have hae_zero : Δ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hΔ_zero
  filter_upwards [hae_zero, hp₀_pos] with d hd_eq hd0 hne
  dsimp only [Δ, Pi.zero_apply] at hd_eq
  have hfactor_ne : p₁ d - lam₀ * p₀ d ≠ 0 := by
    intro hsub
    apply hne
    rw [simpleLikelihoodRatio_apply, div_eq_iff hd0.ne']
    linarith
  have hsub_zero : indR d - φ d = 0 := (mul_eq_zero.mp hd_eq).resolve_right hfactor_ne
  linarith

end Papers.arxiv_2110_15625

end
