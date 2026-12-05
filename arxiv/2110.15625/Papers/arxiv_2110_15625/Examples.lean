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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_15625.KarlinRubinBayesFactor

/-!
# Concrete Statistical Instantiations: Gaussian Location and Multi-Sample Bernoulli Models

This module instantiates the definitions and theorems of Fowlie (`arXiv:2110.15625`) on genuine
measure-theoretic statistical families:

1. **Uniform and Gaussian *p*-Value Rejection Regions (`main.tex:117-121, 133`)**:
   - Exact Type-I error `α` on `volume.restrict (Icc 0 1)` (`uniform_pValueRejectRegion_type1`).
   - Strictly decreasing one-sided Gaussian survival *p*-value `gaussianSurvivalPVal` on
     `gaussianReal 0 1` matching half-ray threshold rejection (`gaussian_pValueRejectRegion_eq`).
2. **Unit-Variance Continuous Gaussian Location Family `N(θ, 1)` on `(ℝ, volume)`**:
   - Simple likelihood ratio formula, half-ray contours, Neyman–Pearson optimality, weighted error
     sum minimization, and atomless quantile calibration (`main.tex:139-160`).
   - **Non-existence of a two-sided UMP test** for `H₀ : θ = 0` vs `H₁ : θ ≠ 0` at every threshold
     `c ∈ ℝ` (`gaussianLoc_not_exists_twoSided_ump`, `main.tex:157, 214`).
   - Strict MLR, universal strict monotonicity of the Bayes factor `B(x)` for arbitrary probability
     priors on `(-∞, θC]` vs `(θC, ∞)`, composite Bayes-factor optimality, weight-function
     reweighting (`reweightedPrior`), one-sided UMP optimality (`IsUMPTest`), prior-sensitivity of
     the observed Bayes factor value despite invariant frequentist threshold test (`main.tex:245`),
     and strict Gibbs log-Bayes-factor inequality `< 0` (`main.tex:194-206`).
3. **Multi-Sample i.i.d. Bernoulli Trials on `Fin n → Bool` (`main.tex:216-245`)**:
   - Genuine dimension-reducing sufficient statistic `bernoulliCountTrue` (explicitly non-injective
     for `n = 2`) proved sufficient via `ProbabilityTheory.isSufficientStatistic_of_factorization`.
   - Full-data-to-sufficient-statistic Bayes-factor reduction (`eq. (4.4)`), monotonicity of `B(T)`
     across the sample range `[0, n]` for arbitrary priors on `(0, θC]` vs `(θC, 1)`, generalized
     Karlin–Rubin optimality, and full-sample-space `IsUMPTest`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Concrete p-Value Threshold Calibration (Section 1, `main.tex:117-121, 133`) -/

/-- On the uniform probability space `volume.restrict (Icc 0 1)`, the identity *p*-value `id`
satisfies exact Type-I error `regionType1Error ... (pValueRejectRegion id α) = α` for every
`α ∈ [0, 1]` (`main.tex:117-121`). -/
theorem uniform_pValueRejectRegion_type1 {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    regionType1Error (volume.restrict (Icc (0 : ℝ) 1)) (pValueRejectRegion id α) = α :=
  regionType1Error_pValueRejectRegion_of_uniform measurable_id Measure.map_id hα

/-- Right-tail survival *p*-value `p(x) = P(X ≥ x | H₀)` under the standard normal null law
`gaussianReal 0 1` (`main.tex:117`). -/
def gaussianSurvivalPVal (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ici x)

lemma gaussianSurvivalPVal_def (x : ℝ) :
    gaussianSurvivalPVal x = (gaussianReal 0 1).real (Ici x) := by rfl

/-- The standard normal survival *p*-value `gaussianSurvivalPVal` is strictly decreasing on `ℝ`. -/
theorem strictAnti_gaussianSurvivalPVal : StrictAnti gaussianSurvivalPVal := by
  intro c x hcx
  dsimp only [gaussianSurvivalPVal]
  have hunion : Ici c = Ico c x ∪ Ici x := (Ico_union_Ici_eq_Ici hcx.le).symm
  have hdisj : Disjoint (Ico c x) (Ici x) :=
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ not_le_of_gt hu₁.2 hu₂
  rw [hunion, measureReal_union hdisj measurableSet_Ici]
  have hvol_ne : volume (Ico c x) ≠ 0 := by
    rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcx)).ne'
  have hg_ne : gaussianReal 0 1 (Ico c x) ≠ 0 := fun h0 ↦
    hvol_ne (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
  have hpos : 0 < (gaussianReal 0 1).real (Ico c x) :=
    ENNReal.toReal_pos hg_ne (measure_ne_top _ _)
  linarith

/-- For every threshold `c : ℝ`, the Gaussian *p*-value rejection region
`pValueRejectRegion gaussianSurvivalPVal (gaussianSurvivalPVal c)` equals `Ioi c` and has the same
null Type-I error rate as the closed half-ray `Ici c` (`main.tex:117, 133, 155`). -/
theorem gaussian_pValueRejectRegion_eq (c : ℝ) :
    pValueRejectRegion gaussianSurvivalPVal (gaussianSurvivalPVal c) = Ioi c ∧
      regionType1Error (gaussianReal 0 1)
        (pValueRejectRegion gaussianSurvivalPVal (gaussianSurvivalPVal c)) =
        regionType1Error (gaussianReal 0 1) (Ici c) := by
  have hset : pValueRejectRegion gaussianSurvivalPVal (gaussianSurvivalPVal c) = Ioi c := by
    ext x
    rw [mem_pValueRejectRegion_iff, mem_Ioi]
    exact strictAnti_gaussianSurvivalPVal.lt_iff_gt
  refine ⟨hset, ?_⟩
  rw [hset, regionType1Error_def, regionType1Error_def]
  have hunion : Ici c = {c} ∪ Ioi c := by
    ext x
    simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun hx ↦ hx.symm.le) le_of_lt⟩
  have hdisj : Disjoint ({c} : Set ℝ) (Ioi c) := by simp
  have h_atom : (gaussianReal 0 1).real {c} = 0 := by
    have h0 : gaussianReal 0 1 {c} = 0 :=
      @measure_singleton ℝ _ (gaussianReal 0 1) (nullSingletonClass_gaussianReal one_ne_zero) c
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [hunion, measureReal_union hdisj measurableSet_Ioi, h_atom, zero_add]

/-! ### 2. Continuous Unit-Variance Gaussian Location Family `N(θ, 1)` on `(ℝ, volume)` -/

/-- Unit-variance Gaussian location family `P_θ = N(θ, 1)` on `(ℝ, volume)`. -/
def gaussianLocLaw (θ : ℝ) : Measure ℝ :=
  gaussianReal θ 1

lemma gaussianLocLaw_def (θ : ℝ) : gaussianLocLaw θ = gaussianReal θ 1 := by rfl

/-- Lebesgue density `x ↦ (2π)^{-1/2} exp(-(x - θ)^2 / 2)` of `gaussianLocLaw θ`. -/
def gaussianLocDensity (θ x : ℝ) : ℝ :=
  gaussianPDFReal θ 1 x

local instance instIsProbabilityMeasureGaussianLocLaw (θ : ℝ) :
    IsProbabilityMeasure (gaussianLocLaw θ) := by
  dsimp only [gaussianLocLaw]
  infer_instance

lemma gaussianLocLaw_eq_withDensity (θ : ℝ) :
    gaussianLocLaw θ = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianLocDensity θ x)) := by
  rw [gaussianLocLaw, gaussianReal_of_var_ne_zero θ one_ne_zero]
  rfl

lemma measurable_gaussianLocLaw : Measurable gaussianLocLaw := by
  have heq : gaussianLocLaw = fun θ : ℝ ↦ gaussianReal.uncurry (θ, (1 : ℝ≥0)) := rfl
  rw [heq]
  exact measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

lemma measurable_uncurry_gaussianLocDensity : Measurable (Function.uncurry gaussianLocDensity) := by
  have heq : Function.uncurry gaussianLocDensity =
      (fun p : ℝ × ℝ≥0 × ℝ ↦ gaussianPDFReal p.1 p.2.1 p.2.2) ∘
        fun q : ℝ × ℝ ↦ (q.1, (1 : ℝ≥0), q.2) := rfl
  rw [heq]
  exact measurable_uncurry_gaussianPDFReal.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

lemma measurable_gaussianLocDensity (θ : ℝ) : Measurable (gaussianLocDensity θ) :=
  measurable_gaussianPDFReal θ 1

lemma gaussianLocDensity_pos (θ x : ℝ) : 0 < gaussianLocDensity θ x :=
  gaussianPDFReal_pos θ 1 x one_ne_zero

lemma gaussianLocDensity_le_const (θ x : ℝ) : gaussianLocDensity θ x ≤ (√(2 * Real.pi))⁻¹ := by
  rw [gaussianLocDensity, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  have hexp : Real.exp (-(x - θ) ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ (x - θ) ^ 2 := sq_nonneg (x - θ)
    linarith
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(x - θ) ^ 2 / 2)
      ≤ (√(2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (√(2 * Real.pi))⁻¹ := mul_one _

lemma integrable_param_gaussianLocDensity (π : Measure ℝ) [IsFiniteMeasure π] (x : ℝ) :
    Integrable (fun θ ↦ gaussianLocDensity θ x) π := by
  have hmeas : Measurable (fun θ ↦ gaussianLocDensity θ x) :=
    measurable_uncurry_gaussianLocDensity.comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (√(2 * Real.pi))⁻¹).mono' hmeas.aestronglyMeasurable ?_
  exact ae_of_all π fun θ ↦ by
    rw [Real.norm_of_nonneg (gaussianLocDensity_pos θ x).le]
    exact gaussianLocDensity_le_const θ x

/-- Closed-form simple likelihood ratio `λ(x) = exp((θ₁ - θ₀) x - (θ₁² - θ₀²) / 2)` for `N(θ₁, 1)`
against `N(θ₀, 1)` (`main.tex:153`, eq. `(2.1)`). -/
theorem gaussianLoc_simpleLikelihoodRatio (θ₀ θ₁ x : ℝ) :
    simpleLikelihoodRatio (gaussianLocDensity θ₀) (gaussianLocDensity θ₁) x =
      Real.exp ((θ₁ - θ₀) * x - (θ₁ ^ 2 - θ₀ ^ 2) / 2) := by
  rw [simpleLikelihoodRatio_apply, gaussianLocDensity, gaussianLocDensity, gaussianPDFReal,
    gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  have hc_ne : (√(2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub]
  congr 1
  ring

theorem strictMono_gaussianLoc_lr {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) :
    StrictMono (simpleLikelihoodRatio (gaussianLocDensity θ₀) (gaussianLocDensity θ₁)) := by
  intro x y hxy
  rw [gaussianLoc_simpleLikelihoodRatio, gaussianLoc_simpleLikelihoodRatio, Real.exp_lt_exp]
  have hmul : (θ₁ - θ₀) * x < (θ₁ - θ₀) * y := mul_lt_mul_of_pos_left hxy (sub_pos.mpr hθ)
  linarith

theorem monotone_gaussianLoc_lr {θ₀ θ₁ : ℝ} (hθ : θ₀ ≤ θ₁) :
    Monotone (simpleLikelihoodRatio (gaussianLocDensity θ₀) (gaussianLocDensity θ₁)) := by
  intro x y hxy
  rw [gaussianLoc_simpleLikelihoodRatio, gaussianLoc_simpleLikelihoodRatio, Real.exp_le_exp]
  have hmul : (θ₁ - θ₀) * x ≤ (θ₁ - θ₀) * y := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hθ)
  linarith

/-- The Gaussian location family `N(θ, 1)` satisfies `HasMonotoneLikelihoodRatio` on `(ℝ, volume)`
with sufficient statistic `id` (eq. `(4.2)`, `main.tex:220`). -/
theorem gaussianLoc_hasMonotoneLikelihoodRatio :
    HasMonotoneLikelihoodRatio volume id gaussianLocDensity := by
  rw [hasMonotoneLikelihoodRatio_iff]
  intro θ₀ θ₁ hθ
  refine ⟨simpleLikelihoodRatio (gaussianLocDensity θ₀) (gaussianLocDensity θ₁),
    monotone_gaussianLoc_lr hθ, ?_, ae_of_all _ fun x ↦ ?_⟩
  · intro x
    rw [gaussianLoc_simpleLikelihoodRatio]
    exact Real.exp_nonneg _
  · dsimp only [id_eq]
    rw [simpleLikelihoodRatio_apply, div_mul_cancel₀ _ (gaussianLocDensity_pos θ₀ x).ne']

/-- Right-tail and left-tail likelihood-ratio contours for `N(1, 1)` and `N(-1, 1)` against
`N(0, 1)` (`main.tex:155`). -/
theorem gaussianLoc_lrContourRegion_tails (c : ℝ) :
    lrContourRegion (gaussianLocDensity 0) (gaussianLocDensity 1) (Real.exp (c - 1 / 2)) =
      Ici c ∧
    lrContourRegion (gaussianLocDensity 0) (gaussianLocDensity (-1)) (Real.exp (c - 1 / 2)) =
      Iic (-c) := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [mem_lrContourRegion_iff, gaussianLoc_simpleLikelihoodRatio, Real.exp_le_exp, mem_Ici]
    constructor <;> intro h <;> linarith
  · ext x
    rw [mem_lrContourRegion_iff, gaussianLoc_simpleLikelihoodRatio, Real.exp_le_exp, mem_Iic]
    constructor <;> intro h <;> linarith

/-- **Simple Neyman–Pearson & Weighted Error Optimality for Gaussian Location
(`main.tex:143-160`)**: for any `c ∈ ℝ` and `w₂ > 0`, the half-ray `Ici c` simultaneously maximizes
frequentist power `regionPower (gaussianLocLaw 1)` (equivalently minimizes `regionType2Error`) at
Type-I level `regionType1Error (gaussianLocLaw 0) (Ici c)` and minimizes the weighted error sum
`regionWeightedErrorSum (w₂ * Real.exp (c - 1 / 2)) w₂` among all measurable rejection regions. -/
theorem gaussianLoc_rightTail_mp_and_min_weighted_error (c : ℝ) {w₂ : ℝ} (hw₂ : 0 < w₂) :
    (∀ R : Set ℝ, MeasurableSet R →
      regionType1Error (gaussianLocLaw 0) R ≤ regionType1Error (gaussianLocLaw 0) (Ici c) →
      regionPower (gaussianLocLaw 1) R ≤ regionPower (gaussianLocLaw 1) (Ici c) ∧
        regionType2Error (gaussianLocLaw 1) (Ici c) ≤ regionType2Error (gaussianLocLaw 1) R) ∧
    (∀ φ : ℝ → ℝ, IsRandomizedTest φ →
      weightedErrorSum (w₂ * Real.exp (c - 1 / 2)) w₂ (gaussianLocLaw 0) (gaussianLocLaw 1)
        ((Ici c).indicator 1) ≤
      weightedErrorSum (w₂ * Real.exp (c - 1 / 2)) w₂ (gaussianLocLaw 0) (gaussianLocLaw 1) φ) ∧
    (∀ R : Set ℝ, MeasurableSet R →
      regionWeightedErrorSum (w₂ * Real.exp (c - 1 / 2)) w₂
        (gaussianLocLaw 0) (gaussianLocLaw 1) (Ici c) ≤
      regionWeightedErrorSum (w₂ * Real.exp (c - 1 / 2)) w₂
        (gaussianLocLaw 0) (gaussianLocLaw 1) R) := by
  have hR_eq := (gaussianLoc_lrContourRegion_tails c).1
  refine ⟨fun R hR hsize ↦ ?_, fun φ hφ ↦ ?_, fun R hR ↦ ?_⟩
  · have hpow : regionPower (gaussianLocLaw 1) R ≤ regionPower (gaussianLocLaw 1) (Ici c) := by
      rw [← hR_eq] at hsize ⊢
      exact lrContourRegion_maximizes_regionPower
        (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
        (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
        (ae_of_all _ (gaussianLocDensity_pos 0))
        (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le)
        (Real.exp (c - 1 / 2)) hR hsize
    exact ⟨hpow, by rw [regionType2Error_def, regionType2Error_def]; linarith⟩
  · have hex := lrContourRegion_excess_power_le
      (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
      (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
      (ae_of_all _ (gaussianLocDensity_pos 0))
      (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le)
      (Real.exp (c - 1 / 2)) hφ
    dsimp only at hex
    rw [hR_eq, ← testPower_indicator_eq_regionType1Error _ measurableSet_Ici,
      ← testPower_indicator_eq_regionPower _ measurableSet_Ici] at hex
    rw [weightedErrorSum_def, weightedErrorSum_def]
    nlinarith
  · rw [← hR_eq]
    have hmin := regionWeightedErrorSum_lrContourRegion_le
      (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
      (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
      (ae_of_all _ (gaussianLocDensity_pos 0))
      (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le)
      (w₁ := w₂ * Real.exp (c - 1 / 2)) hw₂ hR
    rwa [mul_div_cancel_left₀ _ hw₂.ne'] at hmin

/-- **Exact Atomless Quantile Size Calibration (`main.tex:155`)**: for every `α ∈ (0, 1)`, there
exists a likelihood-ratio threshold `lam₀` whose contour region achieves exact Type-I error `α` and
is most powerful (`IsMostPowerfulTest`) for `N(0, 1)` vs `N(1, 1)`. -/
theorem gaussianLoc_exists_lrContourRegion_exact_size {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ lam₀ : ℝ,
      regionType1Error (gaussianLocLaw 0)
        (lrContourRegion (gaussianLocDensity 0) (gaussianLocDensity 1) lam₀) = α ∧
      IsMostPowerfulTest (gaussianLocLaw 0) (gaussianLocLaw 1) α
        ((lrContourRegion (gaussianLocDensity 0) (gaussianLocDensity 1) lam₀).indicator 1) := by
  let lr := simpleLikelihoodRatio (gaussianLocDensity 0) (gaussianLocDensity 1)
  let lam₀ := ((gaussianLocLaw 0).map lr).quantile (1 - α)
  have hatom : (gaussianLocLaw 0).real {x : ℝ | lr x = lam₀} = 0 := by
    have h0 : gaussianLocLaw 0 {x : ℝ | lr x = lam₀} = 0 := by
      by_cases hex : ∃ x₀ : ℝ, lr x₀ = lam₀
      · obtain ⟨x₀, hx₀⟩ := hex
        have hsub : {x : ℝ | lr x = lam₀} ⊆ {x₀} := fun x hx ↦
          mem_singleton_iff.mpr ((strictMono_gaussianLoc_lr zero_lt_one).injective
            (hx.trans hx₀.symm))
        exact measure_mono_null hsub
          (@measure_singleton ℝ _ (gaussianLocLaw 0)
            (nullSingletonClass_gaussianReal one_ne_zero) x₀)
      · have hemp : {x : ℝ | lr x = lam₀} = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ hex ⟨x, hx⟩
        rw [hemp, measure_empty]
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  exact ⟨lam₀, lrContourRegion_exact_size_of_no_atom
    (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
    (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
    (ae_of_all _ (gaussianLocDensity_pos 0))
    (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le) hα hatom⟩

/-- **Non-Existence of a Two-Sided Uniformly Most Powerful Test (`main.tex:157, 214`)**:
in the continuous Gaussian location model `N(θ, 1)`, for every threshold `c ∈ ℝ` (corresponding to
every interior size `α = P₀(X ≥ c) ∈ (0, 1)`), no randomized test `φ` is uniformly most powerful
(`IsUMPTest`) for the two-sided problem `H₀ : θ = 0` versus `H₁ : θ ≠ 0`. -/
theorem gaussianLoc_not_exists_twoSided_ump (c : ℝ) :
    ¬ ∃ φ : ℝ → ℝ,
      IsUMPTest gaussianLocLaw ({0} : Set ℝ) {θ : ℝ | θ ≠ 0}
        (regionType1Error (gaussianLocLaw 0) (Ici c)) φ := by
  rintro ⟨φ, hump⟩
  rw [isUMPTest_iff] at hump
  obtain ⟨hφ, hsize_all, hopt⟩ := hump
  have hsize₀ : testPower φ (gaussianLocLaw 0) ≤ regionType1Error (gaussianLocLaw 0) (Ici c) :=
    hsize_all 0 (mem_singleton 0)
  obtain ⟨hR_eq, hL_eq⟩ := gaussianLoc_lrContourRegion_tails c
  have hφR_rand : IsRandomizedTest ((Ici c).indicator (1 : ℝ → ℝ)) :=
    isRandomizedTest_indicator_one measurableSet_Ici
  have hφR_size : ∀ θ₀ ∈ ({0} : Set ℝ),
      testPower ((Ici c).indicator 1) (gaussianLocLaw θ₀) ≤
        regionType1Error (gaussianLocLaw 0) (Ici c) := by
    intro θ₀ hθ₀
    rw [mem_singleton_iff.mp hθ₀, testPower_indicator_eq_regionType1Error _ measurableSet_Ici]
  have hpow1_ge : regionPower (gaussianLocLaw 1) (Ici c) ≤ testPower φ (gaussianLocLaw 1) := by
    rw [← testPower_indicator_eq_regionPower _ measurableSet_Ici]
    exact hopt _ hφR_rand hφR_size 1 one_ne_zero
  have hpow1_le : testPower φ (gaussianLocLaw 1) ≤ regionPower (gaussianLocLaw 1) (Ici c) := by
    have hex := lrContourRegion_excess_power_le
      (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
      (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
      (ae_of_all _ (gaussianLocDensity_pos 0))
      (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le) (Real.exp (c - 1 / 2)) hφ
    dsimp only at hex
    rw [hR_eq] at hex
    linarith [mul_nonneg (Real.exp_nonneg (c - 1 / 2)) (sub_nonneg.mpr hsize₀)]
  have hae_R_raw := (ae_eq_lrContourRegion_of_max_power
    (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity 1)
    (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity 1)
    (ae_of_all _ (gaussianLocDensity_pos 0))
    (ae_of_all _ fun x ↦ (gaussianLocDensity_pos 1 x).le)
    (Real.exp_pos (c - 1 / 2)) hφ (hR_eq.symm ▸ hsize₀)
    (hR_eq.symm ▸ le_antisymm hpow1_le hpow1_ge)).2
  have hsymm_size :
      regionType1Error (gaussianLocLaw 0) (Iic (-c)) =
        regionType1Error (gaussianLocLaw 0) (Ici c) := by
    rw [regionType1Error_def, regionType1Error_def]
    have hmap_neg : (gaussianLocLaw 0).map (fun x : ℝ ↦ -x) = gaussianLocLaw 0 := by
      simpa [gaussianLocLaw] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    conv_lhs => rw [← hmap_neg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (-c) = Ici c := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_Ici, neg_le_neg_iff]
    rw [hpre]
  have hφL_rand : IsRandomizedTest ((Iic (-c)).indicator (1 : ℝ → ℝ)) :=
    isRandomizedTest_indicator_one measurableSet_Iic
  have hφL_size : ∀ θ₀ ∈ ({0} : Set ℝ),
      testPower ((Iic (-c)).indicator 1) (gaussianLocLaw θ₀) ≤
        regionType1Error (gaussianLocLaw 0) (Ici c) := by
    intro θ₀ hθ₀
    rw [mem_singleton_iff.mp hθ₀, testPower_indicator_eq_regionType1Error _ measurableSet_Iic,
      hsymm_size]
  have hneg1_ne : (-1 : ℝ) ≠ 0 := by norm_num
  have hpowL_ge :
      regionPower (gaussianLocLaw (-1)) (Iic (-c)) ≤ testPower φ (gaussianLocLaw (-1)) := by
    rw [← testPower_indicator_eq_regionPower _ measurableSet_Iic]
    exact hopt _ hφL_rand hφL_size (-1) hneg1_ne
  have hsize₀_L : testPower φ (gaussianLocLaw 0) ≤
      regionType1Error (gaussianLocLaw 0) (Iic (-c)) := hsymm_size.symm ▸ hsize₀
  have hpowL_le :
      testPower φ (gaussianLocLaw (-1)) ≤ regionPower (gaussianLocLaw (-1)) (Iic (-c)) := by
    have hex := lrContourRegion_excess_power_le
      (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity (-1))
      (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity (-1))
      (ae_of_all _ (gaussianLocDensity_pos 0))
      (ae_of_all _ fun x ↦ (gaussianLocDensity_pos (-1) x).le) (Real.exp (c - 1 / 2)) hφ
    dsimp only at hex
    rw [hL_eq] at hex
    linarith [mul_nonneg (Real.exp_nonneg (c - 1 / 2)) (sub_nonneg.mpr hsize₀_L)]
  have hae_L_raw := (ae_eq_lrContourRegion_of_max_power
    (gaussianLocLaw_eq_withDensity 0) (gaussianLocLaw_eq_withDensity (-1))
    (measurable_gaussianLocDensity 0) (measurable_gaussianLocDensity (-1))
    (ae_of_all _ (gaussianLocDensity_pos 0))
    (ae_of_all _ fun x ↦ (gaussianLocDensity_pos (-1) x).le)
    (Real.exp_pos (c - 1 / 2)) hφ (hL_eq.symm ▸ hsize₀_L)
    (hL_eq.symm ▸ le_antisymm hpowL_le hpowL_ge)).2
  let a : ℝ := max c (-c)
  have hIoo_ne : volume (Ioo a (a + 1)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hae_false : ∀ᵐ x ∂volume, x ∉ Ioo a (a + 1) := by
    filter_upwards [hae_R_raw, hae_L_raw] with x hxR hxL hmem
    have hxc : c < x := lt_of_le_of_lt (le_max_left c (-c)) hmem.1
    have hxnc : -c < x := lt_of_le_of_lt (le_max_right c (-c)) hmem.1
    have hneR : simpleLikelihoodRatio (gaussianLocDensity 0) (gaussianLocDensity 1) x ≠
        Real.exp (c - 1 / 2) := by
      rw [gaussianLoc_simpleLikelihoodRatio]
      exact (Real.exp_lt_exp.mpr (by linarith)).ne'
    have hneL : simpleLikelihoodRatio (gaussianLocDensity 0) (gaussianLocDensity (-1)) x ≠
        Real.exp (c - 1 / 2) := by
      rw [gaussianLoc_simpleLikelihoodRatio]
      exact (Real.exp_lt_exp.mpr (by linarith)).ne
    have h1 : φ x = 1 := by
      rw [hxR hneR, hR_eq, indicator_of_mem (le_of_lt hxc), Pi.one_apply]
    have h0 : φ x = 0 := by
      rw [hxL hneL, hL_eq, indicator_of_notMem (not_le_of_gt hxnc)]
    linarith
  rw [ae_iff] at hae_false
  exact hIoo_ne (by simpa only [Classical.not_not, ofPred_mem_eq] using hae_false)

/-- **Universal Strict Monotonicity of Gaussian Bayes Factors (`main.tex:243, 293-308`)**:
for any threshold `θC ∈ ℝ` and **arbitrary** probability priors `π₀` supported on `(-∞, θC]` and
`π₁` supported on `(θC, ∞)`, the composite Gaussian Bayes factor `bayesFactor` is strictly
increasing on all of `ℝ`. -/
theorem gaussianLoc_strictMono_bayesFactor (θC : ℝ)
    {π₀ π₁ : Measure ℝ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ) :
    StrictMono (bayesFactor gaussianLocDensity π₀ gaussianLocDensity π₁) :=
  strictMono_bayesFactor_of_strict_mlr gaussianLocDensity_pos hsupp₀ hsupp₁
    (fun θ' θ hθ' hθ ↦
      simpleLikelihoodRatio_def (gaussianLocDensity θ') (gaussianLocDensity θ) ▸
        strictMono_gaussianLoc_lr (lt_of_le_of_lt hθ' hθ))
    (integrable_param_gaussianLocDensity π₀) (integrable_param_gaussianLocDensity π₁)

/-- **Composite Gaussian Bayes-Factor Contour Equivalence, Optimality & Prior Sensitivity
(`main.tex:171-191, 243-246`)**:
1. For any probability priors `π₀` on `(-∞, θC]` and `π₁` on `(θC, ∞)`, the Bayes-factor contour
   `bfContourRegion ... (B(T₀))` coincides identically with the prior-independent half-ray `Ici T₀`
   and maximizes `expectedPower` (equivalently minimizes `expectedType2Error`) at expected level
   `expectedType1Error`.
2. Yet the numerical Bayes factor `B(0)` itself strictly depends on the alternative prior `π₁`
   (`bayesFactor ... (dirac 1) 0 ≠ bayesFactor ... (dirac 2) 0`), formalizing `main.tex:244-246`. -/
theorem gaussianLoc_bfContour_optimal_and_prior_sensitive (θC T₀ : ℝ)
    {π₀ π₁ : Measure ℝ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ) :
    let B₀ := bayesFactor gaussianLocDensity π₀ gaussianLocDensity π₁ T₀
    bfContourRegion gaussianLocDensity π₀ gaussianLocDensity π₁ B₀ = Ici T₀ ∧
    (∀ R : Set ℝ, MeasurableSet R →
      expectedType1Error gaussianLocLaw π₀ (R.indicator 1) ≤
        expectedType1Error gaussianLocLaw π₀ ((Ici T₀).indicator 1) →
      expectedPower gaussianLocLaw π₁ (R.indicator 1) ≤
        expectedPower gaussianLocLaw π₁ ((Ici T₀).indicator 1) ∧
      expectedType2Error gaussianLocLaw π₁ ((Ici T₀).indicator 1) ≤
        expectedType2Error gaussianLocLaw π₁ (R.indicator 1)) ∧
    bayesFactor gaussianLocDensity (Measure.dirac 0) gaussianLocDensity (Measure.dirac 1) 0 ≠
      bayesFactor gaussianLocDensity (Measure.dirac 0) gaussianLocDensity (Measure.dirac 2) 0 := by
  intro B₀
  have hstrict := gaussianLoc_strictMono_bayesFactor θC hsupp₀ hsupp₁
  have hcontour : bfContourRegion gaussianLocDensity π₀ gaussianLocDensity π₁ B₀ = Ici T₀ := by
    ext d
    rw [mem_bfContourRegion_iff, mem_Ici]
    exact hstrict.le_iff_le
  refine ⟨hcontour, fun R hR hsize ↦ ?_, ?_⟩
  · have hm₀_pos : ∀ᵐ d ∂volume, 0 < marginalDensity gaussianLocDensity π₀ d :=
      ae_marginalDensity_pos_of_pos volume measurable_uncurry_gaussianLocDensity
        (fun θ x ↦ (gaussianLocDensity_pos θ x).le)
        (fun θ ↦ ae_of_all _ (gaussianLocDensity_pos θ)) π₀ gaussianLocLaw_eq_withDensity
    have hpow := bfContourRegion_maximizes_expectedPower volume
      measurable_uncurry_gaussianLocDensity measurable_uncurry_gaussianLocDensity
      (fun θ x ↦ (gaussianLocDensity_pos θ x).le) (fun θ x ↦ (gaussianLocDensity_pos θ x).le)
      π₀ π₁ gaussianLocLaw_eq_withDensity gaussianLocLaw_eq_withDensity hm₀_pos B₀
      (isRandomizedTest_indicator_one hR) (hcontour.symm ▸ hsize)
    rw [hcontour] at hpow
    exact ⟨hpow, by rw [expectedType2Error_def, expectedType2Error_def]; linarith⟩
  · rw [bayesFactor_apply, bayesFactor_apply, marginalDensity_dirac, marginalDensity_dirac,
      marginalDensity_dirac, ← simpleLikelihoodRatio_apply, ← simpleLikelihoodRatio_apply,
      gaussianLoc_simpleLikelihoodRatio, gaussianLoc_simpleLikelihoodRatio]
    intro heq
    have hexp := Real.exp_injective heq
    norm_num at hexp

/-- **One-Sided Gaussian Karlin–Rubin UMP & Point-Null Bayes-Factor Optimality
(`main.tex:185-228`)**: for any `θC, T₀ ∈ ℝ` and alternative prior `π₁` supported on `(θC, ∞)`,
`statThresholdTest id T₀ 1` is `IsUMPTest` for `H₀ : θ ≤ θC` vs `H₁ : θ > θC`, and
`maxNullBfContourRegion` at `B̂(T₀)` maximizes `expectedPower` across all tests bounded by
`αHat` on `{θ ≤ θC}`. -/
theorem gaussianLoc_oneSided_ump_and_maxNullBf (θC T₀ : ℝ)
    {π₁ : Measure ℝ} [IsProbabilityMeasure π₁] (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ) :
    let BHat₀ := maxNullBayesFactor gaussianLocDensity θC gaussianLocDensity π₁ T₀
    let R := maxNullBfContourRegion gaussianLocDensity θC gaussianLocDensity π₁ BHat₀
    IsUMPTest gaussianLocLaw {θ | θ ≤ θC} {θ | θC < θ}
      (pointNullType1Error gaussianLocLaw θC (statThresholdTest id T₀ 1))
      (statThresholdTest id T₀ 1) ∧
    ∀ φ : ℝ → ℝ, IsRandomizedTest φ →
      (∀ θ₀ ≤ θC, testPower φ (gaussianLocLaw θ₀) ≤ regionType1Error (gaussianLocLaw θC) R) →
      expectedPower gaussianLocLaw π₁ φ ≤ expectedPower gaussianLocLaw π₁ (R.indicator 1) := by
  intro BHat₀ R
  have hkr := classical_karlin_rubin_ump_of_sufficient_mlr
    measurable_id (isSufficientStatistic_id gaussianLocLaw)
    measurable_gaussianLocDensity (fun θ x ↦ (gaussianLocDensity_pos θ x).le)
    (fun θ ↦ by rw [Measure.map_id]; exact gaussianLocLaw_eq_withDensity θ)
    gaussianLoc_hasMonotoneLikelihoodRatio θC T₀
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  refine ⟨hkr.2, ?_⟩
  have hsupp_dirac : ∀ᵐ θ' ∂(Measure.dirac θC), θ' ≤ θC := by
    rw [ae_iff]
    have hset : {θ' : ℝ | ¬θ' ≤ θC} = Ioi θC := by ext; simp
    rw [hset, Measure.dirac_apply' θC measurableSet_Ioi]
    simp
  have hstrict := gaussianLoc_strictMono_bayesFactor θC hsupp_dirac hsupp₁
  have hR_Ici : R = Ici T₀ := by
    dsimp only [R, BHat₀]
    rw [← bfContourRegion_dirac_left_eq, ← bayesFactor_dirac_left_eq_maxNullBayesFactor]
    ext d
    rw [mem_bfContourRegion_iff, mem_Ici]
    exact hstrict.le_iff_le
  have hφ_ind : statThresholdTest (id : ℝ → ℝ) T₀ 1 = (Ici T₀).indicator 1 := by
    ext x
    simp only [statThresholdTest_apply, id_eq]
    by_cases hgt : T₀ < x
    · rw [ite_eq_left hgt, indicator_of_mem (le_of_lt hgt), Pi.one_apply]
    · rw [ite_eq_right hgt]
      by_cases heq : x = T₀
      · subst heq; simp
      · rw [ite_eq_right heq,
          indicator_of_notMem (not_le_of_gt (lt_of_le_of_ne (not_lt.mp hgt) heq))]
  have hmax_null : ∀ θ₀ ∈ {θ : ℝ | θ ≤ θC},
      regionType1Error (gaussianLocLaw θ₀) R ≤ regionType1Error (gaussianLocLaw θC) R := by
    intro θ₀ hθ₀
    have hpow := hkr.1 θ₀ hθ₀
    rwa [pointNullType1Error_def, hφ_ind,
      testPower_indicator_eq_regionType1Error _ measurableSet_Ici,
      testPower_indicator_eq_regionType1Error _ measurableSet_Ici, ← hR_Ici] at hpow
  have hmem_θC : θC ∈ {θ : ℝ | θ ≤ θC} := by rw [mem_ofPred_eq]
  exact (maxNullBfContourRegion_maximizes_expectedPower volume
    measurable_uncurry_gaussianLocDensity measurable_uncurry_gaussianLocDensity
    (fun θ x ↦ (gaussianLocDensity_pos θ x).le) (fun θ x ↦ (gaussianLocDensity_pos θ x).le)
    hmem_θC π₁ gaussianLocLaw_eq_withDensity
    gaussianLocLaw_eq_withDensity (ae_of_all _ (gaussianLocDensity_pos θC)) BHat₀ hmax_null).2

/-- **Gaussian Weight-Function Reweighting (`main.tex:178-179`)**: reweighting any alternative prior
`π₁` by the Gaussian weight `w(θ) = exp(-θ² / 2)` transforms expected power under `reweightedPrior`
into normalized `w`-weighted power. -/
theorem gaussianLoc_reweightedPrior_power (π₁ : Measure ℝ) [IsProbabilityMeasure π₁] (φ : ℝ → ℝ) :
    let w : ℝ → ℝ := fun θ ↦ Real.exp (-θ ^ 2 / 2)
    expectedPower gaussianLocLaw (reweightedPrior π₁ w) φ =
      (∫ θ, w θ * testPower φ (gaussianLocLaw θ) ∂π₁) / ∫ θ, w θ ∂π₁ := by
  intro w
  have hw_int : Integrable w π₁ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all π₁ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg θ]
  have hw_pos : 0 < ∫ θ, w θ ∂π₁ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all π₁ fun θ ↦ Real.exp_nonneg _) hw_int]
    have hsupp : Function.support w = univ := by
      ext θ
      simp [w, (Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  exact expectedPower_reweightedPrior_eq gaussianLocLaw π₁ (by fun_prop)
    (fun θ ↦ Real.exp_nonneg _) hw_pos φ

/-- **Strict Gibbs Log-Bayes-Factor Inequality on `N(θ, 1)` (eq. `(3.6)`, `main.tex:194-206`)**:
for the non-degenerate two-point null prior `π₀ = (1/2) δ_{-1} + (1/2) δ_0` on `(-∞, 0]` and the
least-favorable boundary `θHat₀ = 0`, the expected log-Bayes-factor difference under `P̄₀` is
strictly negative (`< 0`). -/
theorem gaussianLoc_strict_gibbs_log_bayesFactor :
    let π₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 0
    let π₁ : Measure ℝ := Measure.dirac 1
    let logB := fun x ↦ Real.log (bayesFactor gaussianLocDensity π₀ gaussianLocDensity π₁ x)
    let logBHat := fun x ↦
      Real.log (maxNullBayesFactor gaussianLocDensity 0 gaussianLocDensity π₁ x)
    ∫ x, (logB x - logBHat x) ∂(priorPredictiveMeasure gaussianLocLaw π₀) < 0 := by
  intro π₀ π₁ logB logBHat
  have hπ₀_prob : IsProbabilityMeasure π₀ := by
    refine ⟨?_⟩
    simp only [π₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have h2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have h2_toReal : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hm₀_val : ∀ x : ℝ, marginalDensity gaussianLocDensity π₀ x =
      (1 / 2 : ℝ) * gaussianLocDensity (-1) x + (1 / 2 : ℝ) * gaussianLocDensity 0 x := by
    intro x
    have hint : ∀ a : ℝ, Integrable (fun θ ↦ gaussianLocDensity θ x) (Measure.dirac a) :=
      fun a ↦ integrable_dirac (by simp)
    rw [marginalDensity_apply,
      integral_add_measure ((hint (-1)).smul_measure h2_ne_top)
        ((hint 0).smul_measure h2_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      integral_dirac, integral_dirac, h2_toReal]
  have hm₀_lt : ∀ x > (0 : ℝ),
      marginalDensity gaussianLocDensity π₀ x < gaussianLocDensity 0 x := by
    intro x hx
    have hlt_dens : gaussianLocDensity (-1) x < gaussianLocDensity 0 x := by
      rw [gaussianLocDensity, gaussianLocDensity, gaussianPDFReal, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      nlinarith
    linarith [hm₀_val x]
  have hnot_ae : ¬ (marginalDensity gaussianLocDensity π₀ =ᵐ[volume] gaussianLocDensity 0) := by
    intro hae
    have hIoo_ne : volume (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Real.volume_Ioo]
      norm_num
    have hae_out : ∀ᵐ x ∂volume, x ∉ Ioo (0 : ℝ) 1 := by
      filter_upwards [hae] with x hx hmem
      exact (hm₀_lt x hmem.1).ne hx
    rw [ae_iff] at hae_out
    exact hIoo_ne (by simpa only [Classical.not_not, ofPred_mem_eq] using hae_out)
  have hPBar₀_prob : IsProbabilityMeasure (priorPredictiveMeasure gaussianLocLaw π₀) :=
    @isProbabilityMeasure_priorPredictiveMeasure ℝ ℝ _ _ gaussianLocLaw π₀
      measurable_gaussianLocLaw.aemeasurable hπ₀_prob _
  have hPBar₀_dens : priorPredictiveMeasure gaussianLocLaw π₀ =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (marginalDensity gaussianLocDensity π₀ x)) :=
    @priorPredictiveMeasure_eq_withDensity_marginalDensity ℝ ℝ _ _ volume _ gaussianLocDensity
      measurable_uncurry_gaussianLocDensity (fun θ x ↦ (gaussianLocDensity_pos θ x).le)
      π₀ hπ₀_prob gaussianLocLaw _ gaussianLocLaw_eq_withDensity
  have hbind_eq : priorPredictiveMeasure gaussianLocLaw π₀ =
      (2⁻¹ : ℝ≥0∞) • gaussianLocLaw (-1) + (2⁻¹ : ℝ≥0∞) • gaussianLocLaw 0 := by
    ext s hs
    have hms : Measurable (fun θ : ℝ ↦ gaussianLocLaw θ s) :=
      (Measure.measurable_coe hs).comp measurable_gaussianLocLaw
    rw [priorPredictiveMeasure_def, Measure.bind_apply hs measurable_gaussianLocLaw.aemeasurable,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hms, lintegral_dirac' _ hms, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hint_dom : Integrable (fun x : ℝ ↦ |x| + 1 / 2)
      (priorPredictiveMeasure gaussianLocLaw π₀) := by
    have hint_g : ∀ μ : ℝ, Integrable (fun x : ℝ ↦ |x| + 1 / 2) (gaussianLocLaw μ) := fun μ ↦ by
      have hid : Integrable (id : ℝ → ℝ) (gaussianLocLaw μ) :=
        memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := μ) (v := 1) 1)
      exact hid.norm.add (integrable_const _)
    rw [hbind_eq]
    exact (hint_g (-1)).smul_measure h2_ne_top |>.add_measure
      ((hint_g 0).smul_measure h2_ne_top)
  have hm₀_pos : ∀ x : ℝ, 0 < marginalDensity gaussianLocDensity π₀ x := fun x ↦ by
    rw [hm₀_val x]
    linarith [gaussianLocDensity_pos (-1) x, gaussianLocDensity_pos 0 x]
  have hlog_diff_eq : ∀ x : ℝ, logB x - logBHat x =
      Real.log (gaussianLocDensity 0 x / marginalDensity gaussianLocDensity π₀ x) := by
    intro x
    dsimp only [logB, logBHat]
    have hm₁_pos : 0 < marginalDensity gaussianLocDensity π₁ x := by
      rw [marginalDensity_dirac]
      exact gaussianLocDensity_pos 1 x
    rw [bayesFactor_apply, maxNullBayesFactor_apply,
      Real.log_div hm₁_pos.ne' (hm₀_pos x).ne',
      Real.log_div hm₁_pos.ne' (gaussianLocDensity_pos 0 x).ne',
      Real.log_div (gaussianLocDensity_pos 0 x).ne' (hm₀_pos x).ne']
    ring
  have hm₀_meas := measurable_marginalDensity measurable_uncurry_gaussianLocDensity π₀
  have hdiff_int_PBar : Integrable (fun x ↦ logB x - logBHat x)
      (priorPredictiveMeasure gaussianLocLaw π₀) := by
    have hmeas_diff : Measurable (fun x ↦ logB x - logBHat x) := by
      simp_rw [hlog_diff_eq]
      exact ((measurable_gaussianLocDensity 0).div hm₀_meas).log
    refine hint_dom.mono' hmeas_diff.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [hlog_diff_eq x,
      ← inv_div (marginalDensity gaussianLocDensity π₀ x) (gaussianLocDensity 0 x),
      Real.log_inv]
    have hrat_val : marginalDensity gaussianLocDensity π₀ x / gaussianLocDensity 0 x =
        (1 / 2 : ℝ) * Real.exp (-x - 1 / 2) + 1 / 2 := by
      have hlr := gaussianLoc_simpleLikelihoodRatio 0 (-1) x
      rw [simpleLikelihoodRatio_apply] at hlr
      have hring : (-1 - (0 : ℝ)) * x - ((-1 : ℝ) ^ 2 - 0 ^ 2) / 2 = -x - 1 / 2 := by ring
      rw [hring] at hlr
      rw [hm₀_val x, add_div, mul_div_assoc, hlr, mul_div_cancel_right₀ _
        (gaussianLocDensity_pos 0 x).ne']
    rw [hrat_val, Real.norm_eq_abs, abs_neg, abs_le]
    have hlow_exp : Real.exp (-|x| - 1 / 2) ≤ (1 / 2 : ℝ) * Real.exp (-x - 1 / 2) + 1 / 2 := by
      have h1 : Real.exp (-|x| - 1 / 2) ≤ Real.exp (-x - 1 / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_abs_self x])
      have h2 : Real.exp (-|x| - 1 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
      linarith
    have hhigh_exp : (1 / 2 : ℝ) * Real.exp (-x - 1 / 2) + 1 / 2 ≤ Real.exp (|x| + 1 / 2) := by
      have h1 : Real.exp (-x - 1 / 2) ≤ Real.exp (|x| + 1 / 2) :=
        Real.exp_le_exp.mpr (by linarith [neg_le_abs x])
      have h2 : (1 : ℝ) ≤ Real.exp (|x| + 1 / 2) :=
        Real.one_le_exp (by linarith [abs_nonneg x])
      linarith
    refine ⟨?_, ?_⟩
    · have hle := Real.log_le_log (Real.exp_pos _) hlow_exp
      rw [Real.log_exp] at hle
      linarith
    · have hpos_mid : 0 < (1 / 2 : ℝ) * Real.exp (-x - 1 / 2) + 1 / 2 := by positivity
      have hle := Real.log_le_log hpos_mid hhigh_exp
      rw [Real.log_exp] at hle
      exact hle
  have hint_vol : Integrable
      (fun x ↦ (logB x - logBHat x) * marginalDensity gaussianLocDensity π₀ x) volume := by
    rw [hPBar₀_dens,
      integrable_withDensity_iff_integrable_smul' hm₀_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hdiff_int_PBar
    refine hdiff_int_PBar.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hm₀_pos x).le, smul_eq_mul, mul_comm]
  have hint_eq : ∫ x, (logB x - logBHat x) ∂(priorPredictiveMeasure gaussianLocLaw π₀) =
      ∫ x, (logB x - logBHat x) * marginalDensity gaussianLocDensity π₀ x ∂volume := by
    rw [hPBar₀_dens,
      integral_withDensity_eq_integral_toReal_smul hm₀_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    rw [ENNReal.toReal_ofReal (hm₀_pos x).le, smul_eq_mul, mul_comm]
  rw [hint_eq]
  exact @expected_log_bayesFactor_sub_lt_zero_of_not_ae_eq ℝ ℝ ℝ _ _ _ volume
    (priorPredictiveMeasure gaussianLocLaw π₀) (gaussianLocLaw 0) hPBar₀_prob inferInstance
    gaussianLocDensity π₀ 0 gaussianLocDensity π₁ hm₀_meas (measurable_gaussianLocDensity 0)
    (fun θ x ↦ (gaussianLocDensity_pos θ x).le) hPBar₀_dens (gaussianLocLaw_eq_withDensity 0)
    (ae_of_all _ fun x _ ↦ ⟨gaussianLocDensity_pos 0 x, by
      rw [marginalDensity_dirac]
      exact gaussianLocDensity_pos 1 x⟩)
    hint_vol hnot_ae

/-! ### 3. Multi-Sample i.i.d. Bernoulli Family on `Fin n → Bool` (`main.tex:216-245`) -/

/-- Sample success count `T(x) = #{i | x_i = true}` for `n` i.i.d. Bernoulli trials on
`Fin n → Bool` (`main.tex:216-232`). -/
def bernoulliCountTrue {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then 1 else 0

/-- For `n = 2` trials, `bernoulliCountTrue` is strictly non-injective (`![true, false]` and
`![false, true]` both have count `1`), certifying genuine dimension reduction. -/
theorem bernoulliCountTrue_not_injective_fin2 :
    ¬ Function.Injective (@bernoulliCountTrue 2) := by
  intro hinj
  let x₁ : Fin 2 → Bool := ![true, false]
  let x₂ : Fin 2 → Bool := ![false, true]
  have hval : bernoulliCountTrue x₁ = bernoulliCountTrue x₂ := by
    rw [bernoulliCountTrue, bernoulliCountTrue, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [x₁, x₂]
  have h0 := congrFun (hinj hval) 0
  simp [x₁, x₂] at h0

lemma bernoulliCountTrue_mem_Icc {n : ℕ} (x : Fin n → Bool) :
    bernoulliCountTrue x ∈ Icc (0 : ℝ) n := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num, ?_⟩
  calc (∑ i : Fin n, if x i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

/-- Exponential-family statistic factor `g_n(θ, t) = exp(t log(θ / (1 - θ)) + n log(1 - θ))` for
`θ ∈ (0, 1)` (`main.tex:232`, eq. `(4.4)`). -/
def bernoulliStatDensity (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) (t : ℝ) : ℝ :=
  Real.exp (t * Real.log (θ.1 / (1 - θ.1)) + (n : ℝ) * Real.log (1 - θ.1))

lemma bernoulliStatDensity_pos (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) (t : ℝ) :
    0 < bernoulliStatDensity n θ t :=
  Real.exp_pos _

lemma measurable_uncurry_bernoulliStatDensity (n : ℕ) :
    Measurable (Function.uncurry (bernoulliStatDensity n)) := by
  have heq : Function.uncurry (bernoulliStatDensity n) =
      fun p : {θ : ℝ // 0 < θ ∧ θ < 1} × ℝ ↦
        Real.exp (p.2 * Real.log (p.1.1 / (1 - p.1.1)) + (n : ℝ) * Real.log (1 - p.1.1)) := rfl
  rw [heq]
  fun_prop

lemma bernoulliStatDensity_countTrue_eq_prod (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1})
    (x : Fin n → Bool) :
    bernoulliStatDensity n θ (bernoulliCountTrue x) =
      ∏ i : Fin n, (if x i then θ.1 else 1 - θ.1) := by
  have hθ0 : 0 < θ.1 := θ.2.1
  have hθ1 : 0 < 1 - θ.1 := sub_pos.mpr θ.2.2
  have hterm : ∀ i : Fin n,
      Real.exp ((if x i then (1 : ℝ) else 0) * Real.log (θ.1 / (1 - θ.1)) +
        Real.log (1 - θ.1)) = if x i then θ.1 else 1 - θ.1 := by
    intro i
    cases x i
    · simp [Real.exp_log hθ1]
    · simp only [↓reduceIte, one_mul, Real.exp_add, Real.exp_log (div_pos hθ0 hθ1),
        Real.exp_log hθ1, div_mul_cancel₀ _ hθ1.ne']
  rw [bernoulliStatDensity, bernoulliCountTrue, Finset.sum_mul]
  have hsum : (∑ i : Fin n, (if x i then (1 : ℝ) else 0) * Real.log (θ.1 / (1 - θ.1))) +
      (n : ℝ) * Real.log (1 - θ.1) =
    ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) * Real.log (θ.1 / (1 - θ.1)) +
      Real.log (1 - θ.1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ hterm i

lemma sum_bernoulliStatDensity_countTrue_eq_one (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) :
    (∑ x : Fin n → Bool, bernoulliStatDensity n θ (bernoulliCountTrue x)) = 1 := by
  simp_rw [bernoulliStatDensity_countTrue_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then θ.1 else 1 - θ.1)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Probability measure of `n` i.i.d. Bernoulli(`θ`) trials on `Fin n → Bool`, constructed as a
genuine `Measure.count.withDensity` model. -/
def bernoulliSampleLaw (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) : Measure (Fin n → Bool) :=
  (Measure.count : Measure (Fin n → Bool)).withDensity
    (fun x ↦ ENNReal.ofReal (bernoulliStatDensity n θ (bernoulliCountTrue x)))

local instance instIsProbabilityMeasureBernoulliSampleLaw (n : ℕ)
    (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) : IsProbabilityMeasure (bernoulliSampleLaw n θ) := by
  refine ⟨?_⟩
  rw [bernoulliSampleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fintype]
  simp_rw [Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ (bernoulliStatDensity_pos n θ (bernoulliCountTrue x)).le),
    sum_bernoulliStatDensity_countTrue_eq_one, ENNReal.ofReal_one]

lemma bernoulliSampleLaw_singleton (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) (x : Fin n → Bool) :
    bernoulliSampleLaw n θ {x} =
      ENNReal.ofReal (bernoulliStatDensity n θ (bernoulliCountTrue x)) := by
  rw [bernoulliSampleLaw, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

/-- **Fisher–Neyman Sufficiency of Sample Count (`ProbabilityTheory.IsSufficientStatistic`)**:
for every sample size `n`, `bernoulliCountTrue` is a sufficient statistic for `bernoulliSampleLaw n`
(`main.tex:216-232`). -/
theorem isSufficientStatistic_bernoulliCountTrue (n : ℕ) :
    IsSufficientStatistic (bernoulliSampleLaw n) bernoulliCountTrue := by
  refine isSufficientStatistic_of_factorization (measurable_of_countable _)
    ⟨fun _ ↦ 1, fun θ t ↦ ENNReal.ofReal (bernoulliStatDensity n θ t),
      fun _ ↦ ENNReal.one_ne_top, fun θ x ↦ ?_⟩
  rw [one_mul, bernoulliSampleLaw_singleton]

lemma map_bernoulliSampleLaw_eq_withDensity (n : ℕ) (θ : {θ : ℝ // 0 < θ ∧ θ < 1}) :
    (bernoulliSampleLaw n θ).map bernoulliCountTrue =
      ((Measure.count : Measure (Fin n → Bool)).map bernoulliCountTrue).withDensity
        (fun t ↦ ENNReal.ofReal (bernoulliStatDensity n θ t)) := by
  have hT : Measurable (@bernoulliCountTrue n) := measurable_of_countable _
  have hg : Measurable (fun t ↦ ENNReal.ofReal (bernoulliStatDensity n θ t)) := by
    unfold bernoulliStatDensity
    fun_prop
  ext A hA
  rw [Measure.map_apply hT hA, bernoulliSampleLaw, withDensity_apply _ (hT hA),
    withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator (hT hA),
    lintegral_map (hg.indicator hA) hT]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : bernoulliCountTrue x ∈ A <;> simp [hx]

theorem strictMono_bernoulliStatDensity_lr (n : ℕ)
    {θ' θ : {θ : ℝ // 0 < θ ∧ θ < 1}} (hθ : θ' < θ) :
    StrictMono (simpleLikelihoodRatio (bernoulliStatDensity n θ') (bernoulliStatDensity n θ)) := by
  intro t₁ t₂ ht
  rw [simpleLikelihoodRatio_apply, simpleLikelihoodRatio_apply, bernoulliStatDensity,
    bernoulliStatDensity, bernoulliStatDensity, bernoulliStatDensity, ← Real.exp_sub,
    ← Real.exp_sub, Real.exp_lt_exp]
  have hlt_val : θ'.1 < θ.1 := hθ
  have h1_sub : 0 < 1 - θ.1 := sub_pos.mpr θ.2.2
  have h1_sub' : 0 < 1 - θ'.1 := sub_pos.mpr θ'.2.2
  have hodds : θ'.1 / (1 - θ'.1) < θ.1 / (1 - θ.1) := by
    rw [div_lt_div_iff₀ h1_sub' h1_sub]
    nlinarith
  have hlog : Real.log (θ'.1 / (1 - θ'.1)) < Real.log (θ.1 / (1 - θ.1)) :=
    Real.log_lt_log (div_pos θ'.2.1 h1_sub') hodds
  have hmul : t₁ * (Real.log (θ.1 / (1 - θ.1)) - Real.log (θ'.1 / (1 - θ'.1))) <
      t₂ * (Real.log (θ.1 / (1 - θ.1)) - Real.log (θ'.1 / (1 - θ'.1))) :=
    mul_lt_mul_of_pos_right ht (sub_pos.mpr hlog)
  linarith

theorem bernoulliStatDensity_hasMonotoneLikelihoodRatio (n : ℕ) :
    HasMonotoneLikelihoodRatio ((Measure.count : Measure (Fin n → Bool)).map bernoulliCountTrue)
      id (bernoulliStatDensity n) := by
  rw [hasMonotoneLikelihoodRatio_iff]
  intro θ' θ hθ
  refine ⟨simpleLikelihoodRatio (bernoulliStatDensity n θ') (bernoulliStatDensity n θ), ?_, ?_,
    ae_of_all _ fun t ↦ ?_⟩
  · rcases eq_or_lt_of_le hθ with rfl | hlt
    · intro t₁ t₂ _
      simp [simpleLikelihoodRatio_apply, (bernoulliStatDensity_pos n θ' _).ne']
    · exact (strictMono_bernoulliStatDensity_lr n hlt).monotone
  · intro t
    rw [simpleLikelihoodRatio_apply]
    exact div_nonneg (bernoulliStatDensity_pos n θ t).le (bernoulliStatDensity_pos n θ' t).le
  · dsimp only [id_eq]
    rw [simpleLikelihoodRatio_apply, div_mul_cancel₀ _ (bernoulliStatDensity_pos n θ' t).ne']

lemma integrable_bernoulliStatDensity_on_Icc (n : ℕ)
    (π : Measure {θ : ℝ // 0 < θ ∧ θ < 1}) [IsFiniteMeasure π]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) :
    Integrable (fun θ ↦ bernoulliStatDensity n θ t) π := by
  have hmeas : Measurable (fun θ ↦ bernoulliStatDensity n θ t) :=
    (measurable_uncurry_bernoulliStatDensity n).comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all π fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (bernoulliStatDensity_pos n θ t).le, bernoulliStatDensity,
    Real.exp_le_one_iff, Real.log_div θ.2.1.ne' (sub_pos.mpr θ.2.2).ne']
  have hlog₀ : Real.log θ.1 ≤ 0 := Real.log_nonpos θ.2.1.le θ.2.2.le
  have h1_le : 1 - θ.1 ≤ 1 := by linarith [θ.2.1]
  have hlog₁ : Real.log (1 - θ.1) ≤ 0 := Real.log_nonpos (sub_pos.mpr θ.2.2).le h1_le
  have heq : t * (Real.log θ.1 - Real.log (1 - θ.1)) + (n : ℝ) * Real.log (1 - θ.1) =
      t * Real.log θ.1 + ((n : ℝ) - t) * Real.log (1 - θ.1) := by ring
  rw [heq]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1 hlog₀)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hlog₁)

/-- **Multi-Sample Bernoulli Sufficient-Statistic Bayes-Factor Factorization, Monotonicity &
Full-Sample-Space Karlin–Rubin UMP (`main.tex:216-245`, eq. `(4.4)`)**:
for any sample size `n : ℕ`, threshold `θC ∈ (0, 1)`, and probability priors `π₀` on `(0, θC]` and
`π₁` on `(θC, 1)`:
1. The full-sample Bayes factor depends on `x : Fin n → Bool` solely through the sufficient
   statistic `bernoulliCountTrue x` (`bayesFactor_eq_comp_sufficient`);
2. `bayesFactor (bernoulliStatDensity n) π₀ (bernoulliStatDensity n) π₁` is monotone on `[0, n]`
   (`MonotoneOn`); and
3. Every threshold test `statThresholdTest bernoulliCountTrue T₀ γ` (`γ ∈ [0, 1]`) is uniformly
   most powerful (`IsUMPTest`) on the full sample space `Fin n → Bool`. -/
theorem bernoulli_bayesFactor_factorization_and_ump (n : ℕ)
    (θC : {θ : ℝ // 0 < θ ∧ θ < 1})
    {π₀ π₁ : Measure {θ : ℝ // 0 < θ ∧ θ < 1}}
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ)
    (T₀ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let L := fun θ (x : Fin n → Bool) ↦ bernoulliStatDensity n θ (bernoulliCountTrue x)
    (∀ x : Fin n → Bool,
      bayesFactor L π₀ L π₁ x =
        bayesFactor (bernoulliStatDensity n) π₀ (bernoulliStatDensity n) π₁
          (bernoulliCountTrue x)) ∧
    MonotoneOn (bayesFactor (bernoulliStatDensity n) π₀ (bernoulliStatDensity n) π₁)
      (Icc (0 : ℝ) n) ∧
    IsUMPTest (bernoulliSampleLaw n) {θ | θ ≤ θC} {θ | θC < θ}
      (pointNullType1Error (bernoulliSampleLaw n) θC
        (statThresholdTest bernoulliCountTrue T₀ γ))
      (statThresholdTest bernoulliCountTrue T₀ γ) := by
  intro L
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · exact bayesFactor_eq_comp_sufficient (T := bernoulliCountTrue) (h := fun _ ↦ 1)
      (g₀ := bernoulliStatDensity n) (g₁ := bernoulliStatDensity n) π₀ π₁
      (fun θ d ↦ (one_mul _).symm) (fun θ d ↦ (one_mul _).symm) (d := x) one_ne_zero
  · have hm₀_pos : ∀ u ∈ Icc (0 : ℝ) n,
        0 < marginalDensity (bernoulliStatDensity n) π₀ u := fun u hu ↦ by
      have hint := integrable_bernoulliStatDensity_on_Icc n π₀ hu
      rw [marginalDensity_apply,
        integral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun θ ↦ (bernoulliStatDensity_pos n θ u).le) hint]
      have hsupp_univ : Function.support (fun θ ↦ bernoulliStatDensity n θ u) = univ := by
        ext θ
        simp [(bernoulliStatDensity_pos n θ u).ne']
      rw [hsupp_univ, measure_univ]
      exact zero_lt_one
    refine monotoneOn_bayesFactor_of_mlr hsupp₀ hsupp₁ (fun θ' θ hθ' hθ t t' htt' ↦ ?_)
      (fun u hu ↦ integrable_bernoulliStatDensity_on_Icc n π₀ hu)
      (fun u hu ↦ integrable_bernoulliStatDensity_on_Icc n π₁ hu) hm₀_pos
    have hlt : θ' < θ := lt_of_le_of_lt hθ' hθ
    have hmono := (strictMono_bernoulliStatDensity_lr n hlt).monotone htt'
    rw [simpleLikelihoodRatio_apply, simpleLikelihoodRatio_apply] at hmono
    exact (tp2_and_weighted_product_of_mlr (bernoulliStatDensity n)
      (bernoulliStatDensity_pos n θ' t) (bernoulliStatDensity_pos n θ' t')
      hmono le_rfl le_rfl).1
  · exact (classical_karlin_rubin_ump_of_sufficient_mlr
      (measurable_of_countable _) (isSufficientStatistic_bernoulliCountTrue n)
      (fun θ ↦ (measurable_uncurry_bernoulliStatDensity n).comp
        (measurable_const.prodMk measurable_id))
      (fun θ t ↦ (bernoulliStatDensity_pos n θ t).le)
      (map_bernoulliSampleLaw_eq_withDensity n)
      (bernoulliStatDensity_hasMonotoneLikelihoodRatio n) θC T₀ hγ).2

end Papers.arxiv_2110_15625

end
