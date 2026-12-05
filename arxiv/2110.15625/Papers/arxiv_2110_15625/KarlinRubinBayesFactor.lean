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

public import Papers.arxiv_2110_15625.BayesFactorNP

/-!
# Section 4 & Appendix A: The Karlin–Rubin Theorem for Bayes Factors

Formalizes Section 4 (`\label{sec:kr_for_bf}`, `main.tex:212-246`), Section 5 (`main.tex:253`),
and Appendix A (`\label{app:kr}`, `main.tex:259-309`) of Andrew Fowlie,
*Neyman-Pearson lemma for Bayes factors* (`arXiv:2110.15625`):

1. **Statistical sufficiency & Rao–Blackwell power projection**: for any sufficient statistic
   `T : D → S` (`ProbabilityTheory.IsSufficientStatistic P T`), every randomized test on `D`
   projects via the parameter-free Markov kernel `κ` to a randomized test on `S` with identical
   power function across all `θ`, and Fisher–Neyman factorization makes `B(D) = B(T(D))`
   (`\label{eq:kr_bf}`, eq. `(4.4)`).
2. **Appendix A (`\label{app:kr}`, eqs. `(A.1)`–`(A.6)`)**: monotone likelihood ratios imply the
   `TP₂` cross-product inequality (`eqs. (A.2)–(A.4)`), the unconditional integrated marginal
   `TP₂` inequality (`eq. (A.5)`), and monotonicity (plus strict monotonicity under strict MLR)
   of the Bayes factor `B(T)` for arbitrary prior distributions on `{θ ≤ θC}` and `{θ > θC}`
   (`eq. (A.6)`).
3. **Recasting MLR via universal Bayes-factor monotonicity (`main.tex:239, 253`)**: equivalence
   between pairwise MLR across `θC` and monotonicity of `B(T)` for all priors on `{θ ≤ θC}` and
   `{θ > θC}`.
4. **Generalised & classical Karlin–Rubin theorems (`main.tex:220-246, 253`)**:
   - Under expected null size `αBar` (eq. `(3.2)`), `statThresholdTest T T₀ γ` simultaneously
     maximizes expected power for **every** alternative prior `π₁` (and pointwise for every
     `θ₁ ∈ Θ₁`).
   - Under boundary / maximum null size `αHat` (eq. `(3.4)`), `statThresholdTest T T₀ γ` is
     uniformly most powerful (`ProbabilityTheory.IsUMPTest`) on the full sample space `D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15625

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Sufficient-Statistic Power Reduction and Bayes-Factor Factorization -/

/-- Pulling a measurable randomized test `ψ : S → ℝ` back along `T : D → S` preserves
`IsRandomizedTest`. -/
theorem isRandomizedTest_comp_stat {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]
    {T : D → S} (hT : Measurable T) {ψ : S → ℝ} (hψ : IsRandomizedTest ψ) :
    IsRandomizedTest (ψ ∘ T) := by
  rw [isRandomizedTest_iff] at hψ ⊢
  exact ⟨hψ.1.comp hT, fun d ↦ hψ.2 (T d)⟩

/-- Power of a pulled-back test `ψ ∘ T` equals power of `ψ` under the pushed-forward law
`μ.map T`. -/
theorem testPower_comp_stat_eq_map {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]
    {T : D → S} (hT : Measurable T) {ψ : S → ℝ} (hψ : Measurable ψ) (μ : Measure D) :
    testPower (ψ ∘ T) μ = testPower ψ (μ.map T) := by
  rw [testPower_def, testPower_def, integral_map hT.aemeasurable hψ.aestronglyMeasurable]
  rfl

/-- `statThresholdTest T T₀ γ` is the pullback of `statThresholdTest id T₀ γ` along `T`. -/
theorem statThresholdTest_eq_comp_id {D : Type*} (T : D → ℝ) (T₀ γ : ℝ) :
    statThresholdTest T T₀ γ = (statThresholdTest id T₀ γ) ∘ T := by
  ext d
  simp [statThresholdTest_apply]

/-- **Sufficient-Statistic Markov Projection (`ProbabilityTheory.IsSufficientStatistic`)**: if
`T : D → S` is sufficient for `P : Θ → Measure D`, then every randomized test `φ : D → ℝ` on the
full sample space admits a `T`-space randomized test `ψ : S → ℝ` with identical power at every
parameter `θ : Θ`. -/
theorem exists_stat_test_power_eq_of_isSufficientStatistic {Θ D S : Type*}
    [MeasurableSpace D] [MeasurableSpace S]
    {P : Θ → Measure D} [∀ θ, IsFiniteMeasure (P θ)]
    {T : D → S} (hsuff : IsSufficientStatistic P T)
    {φ : D → ℝ} (hφ : IsRandomizedTest φ) :
    ∃ ψ : S → ℝ, IsRandomizedTest ψ ∧
      ∀ θ : Θ, testPower φ (P θ) = testPower ψ ((P θ).map T) := by
  obtain ⟨κ, hκ_markov, hP_rec⟩ := isSufficientStatistic_iff.mp hsuff
  let ψ : S → ℝ := fun s ↦ ∫ d, φ d ∂(κ s)
  have hψ_rand : IsRandomizedTest ψ := by
    rw [isRandomizedTest_iff]
    refine ⟨(hφ.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable, fun s ↦ ?_⟩
    have hprob_s : IsProbabilityMeasure (κ s) := hκ_markov.isProbabilityMeasure s
    dsimp only [ψ]
    rw [← testPower_def]
    exact @IsRandomizedTest.testPower_mem_Icc D _ φ hφ (κ s) hprob_s
  refine ⟨ψ, hψ_rand, fun θ ↦ ?_⟩
  have hint : Integrable φ (κ ∘ₘ ((P θ).map T)) := by
    rw [hP_rec θ]
    exact hφ.integrable (P θ)
  calc testPower φ (P θ)
      = testPower φ (κ ∘ₘ ((P θ).map T)) := congrArg (testPower φ) (hP_rec θ).symm
    _ = ∫ d, φ d ∂(κ ∘ₘ ((P θ).map T)) := by rw [testPower_def]
    _ = ∫ s, (∫ d, φ d ∂(κ s)) ∂((P θ).map T) := Measure.integral_bind κ.aemeasurable hint
    _ = testPower ψ ((P θ).map T) := by rw [testPower_def]

/-- Lifting `IsUMPTest` from the pushed-forward distribution family `θ ↦ (P θ).map T` of a
sufficient statistic `T` to the full sample space `D`. -/
theorem isUMPTest_comp_of_isSufficientStatistic {Θ D S : Type*}
    [MeasurableSpace D] [MeasurableSpace S]
    {P : Θ → Measure D} [∀ θ, IsFiniteMeasure (P θ)]
    {T : D → S} (hT : Measurable T) (hsuff : IsSufficientStatistic P T)
    {Θ₀ Θ₁ : Set Θ} {α : ℝ} {ψStar : S → ℝ}
    (hump : IsUMPTest (fun θ ↦ (P θ).map T) Θ₀ Θ₁ α ψStar) :
    IsUMPTest P Θ₀ Θ₁ α (ψStar ∘ T) := by
  obtain ⟨hψStar, hsizeStar, hoptStar⟩ := isUMPTest_iff.mp hump
  rw [isUMPTest_iff]
  refine ⟨isRandomizedTest_comp_stat hT hψStar, fun θ₀ hθ₀ ↦ ?_, fun φ hφ hsize θ₁ hθ₁ ↦ ?_⟩
  · rw [testPower_comp_stat_eq_map hT hψStar.measurable]
    exact hsizeStar θ₀ hθ₀
  · obtain ⟨ψ, hψ, hpow_eq⟩ := exists_stat_test_power_eq_of_isSufficientStatistic hsuff hφ
    rw [hpow_eq θ₁, testPower_comp_stat_eq_map hT hψStar.measurable]
    refine hoptStar ψ hψ (fun θ₀ hθ₀ ↦ ?_) θ₁ hθ₁
    rw [← hpow_eq θ₀]
    exact hsize θ₀ hθ₀

/-- **Fisher–Neyman Factorization Invariance of the Bayes Factor (`\label{eq:kr_bf}`,
`main.tex:230-238`, eq. `(4.4)`)**: if the data likelihoods factorize as
`L₀ θ₀ d = h d * g₀ θ₀ (T d)` and `L₁ θ₁ d = h d * g₁ θ₁ (T d)` with `h d ≠ 0`, then the
data-space Bayes factor equals the sufficient-statistic Bayes factor `B(T(d))`. -/
theorem bayesFactor_eq_comp_sufficient {Θ₀ Θ₁ D S : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    {T : D → S} {h : D → ℝ}
    {L₀ : Θ₀ → D → ℝ} {L₁ : Θ₁ → D → ℝ}
    {g₀ : Θ₀ → S → ℝ} {g₁ : Θ₁ → S → ℝ}
    (π₀ : Measure Θ₀) (π₁ : Measure Θ₁)
    (hfac₀ : ∀ θ₀ d, L₀ θ₀ d = h d * g₀ θ₀ (T d))
    (hfac₁ : ∀ θ₁ d, L₁ θ₁ d = h d * g₁ θ₁ (T d))
    {d : D} (hh : h d ≠ 0) :
    bayesFactor L₀ π₀ L₁ π₁ d = bayesFactor g₀ π₀ g₁ π₁ (T d) := by
  rw [bayesFactor_apply, bayesFactor_apply, marginalDensity_apply, marginalDensity_apply,
    marginalDensity_apply, marginalDensity_apply]
  simp_rw [hfac₀, hfac₁, integral_const_mul]
  exact mul_div_mul_left _ _ hh

/-! ### 2. Appendix A: Monotone Likelihood Ratio Conditions for Bayes Factors -/

private lemma integral_pos_of_ae_pos_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_int : Integrable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hf_int, pos_iff_ne_zero]
  intro hsupp_zero
  have hae_zero : ∀ᵐ x ∂μ, f x = 0 := by
    rw [ae_iff]
    simpa [Function.support] using hsupp_zero
  have hae_false : ∀ᵐ _ ∂μ, False := by
    filter_upwards [hpos, hae_zero] with x hx0 hxz
    exact hx0.ne' hxz
  have hfalse_zero : μ univ = 0 := by simpa using ae_iff.mp hae_false
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans hfalse_zero)

/-- **Appendix A Cross-Product Rearrangement (`main.tex:270-281`, eqs. `(A.2)`–`(A.4)`)**:
if the likelihood ratio `t ↦ g θ t / g θ' t` is non-decreasing (`g θ t / g θ' t ≤ g θ t' / g θ' t'`)
with positive denominators `g θ' t > 0` and `g θ' t' > 0`, then `g` satisfies the `TP₂`
cross-product inequality `g θ t * g θ' t' ≤ g θ t' * g θ' t` and the prior-weighted product
inequality `(g θ t * p₁) * (g θ' t' * p₀) ≤ (g θ t' * p₁) * (g θ' t * p₀)` for `p₀, p₁ ≥ 0`. -/
theorem tp2_and_weighted_product_of_mlr {Θ : Type*}
    (g : Θ → ℝ → ℝ) {θ' θ : Θ} {t t' : ℝ}
    (hg_pos : 0 < g θ' t) (hg_pos' : 0 < g θ' t')
    (hmlr : g θ t / g θ' t ≤ g θ t' / g θ' t')
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) :
    g θ t * g θ' t' ≤ g θ t' * g θ' t ∧
      (g θ t * p₁) * (g θ' t' * p₀) ≤ (g θ t' * p₁) * (g θ' t * p₀) := by
  have htp2 : g θ t * g θ' t' ≤ g θ t' * g θ' t := (div_le_div_iff₀ hg_pos hg_pos').mp hmlr
  refine ⟨htp2, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right htp2 (mul_nonneg hp₁ hp₀)
  linarith

/-- **Appendix A Integrated Marginal `TP₂` Inequality (`main.tex:282-291`, eq. `(A.5)`)**:
for any preordered parameter space `Θ`, boundary `θC : Θ`, null prior `π₀` supported on
`{θ' | θ' ≤ θC}`, and alternative prior `π₁` supported on `{θ | θC < θ}`, if `g` satisfies
`g θ t * g θ' t' ≤ g θ t' * g θ' t` whenever `θ' ≤ θC < θ`, then
`marginalDensity g π₁ t * marginalDensity g π₀ t' ≤
marginalDensity g π₁ t' * marginalDensity g π₀ t`. -/
theorem marginal_tp2_of_mlr {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
    {g : Θ → ℝ → ℝ}
    {θC : Θ} {π₀ π₁ : Measure Θ}
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ)
    {t t' : ℝ}
    (htp2 : ∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → g θ t * g θ' t' ≤ g θ t' * g θ' t)
    (hint₀_t : Integrable (fun θ' ↦ g θ' t) π₀)
    (hint₀_t' : Integrable (fun θ' ↦ g θ' t') π₀)
    (hint₁_t : Integrable (fun θ ↦ g θ t) π₁)
    (hint₁_t' : Integrable (fun θ ↦ g θ t') π₁) :
    marginalDensity g π₁ t * marginalDensity g π₀ t' ≤
      marginalDensity g π₁ t' * marginalDensity g π₀ t := by
  rw [marginalDensity_apply, marginalDensity_apply, marginalDensity_apply, marginalDensity_apply,
    ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae (hint₁_t.mul_const _) (hint₁_t'.mul_const _) (hsupp₁.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae (hint₀_t'.const_mul (g θ t)) (hint₀_t.const_mul (g θ t'))
    (hsupp₀.mono fun θ' hθ' ↦ htp2 hθ' hθ)

/-- **Appendix A Monotonicity of the Bayes Factor on the Null Marginal Support
(`\label{app:kr}`, `main.tex:292-308`, eq. `(A.6)`)**: on any set `U ⊆ ℝ` where `θ ↦ g θ u` is
integrable under `π₀` and `π₁` and `0 < marginalDensity g π₀ u`, the `TP₂` / MLR condition implies
`MonotoneOn (bayesFactor g π₀ g π₁) U` for arbitrary priors `π₀` on `{θ ≤ θC}` and `π₁` on
`{θ > θC}`. -/
theorem monotoneOn_bayesFactor_of_mlr {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
    {g : Θ → ℝ → ℝ}
    {θC : Θ} {π₀ π₁ : Measure Θ}
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ)
    (htp2 : ∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → ∀ ⦃t t' : ℝ⦄, t ≤ t' →
      g θ t * g θ' t' ≤ g θ t' * g θ' t)
    {U : Set ℝ}
    (hint₀ : ∀ u ∈ U, Integrable (fun θ' ↦ g θ' u) π₀)
    (hint₁ : ∀ u ∈ U, Integrable (fun θ ↦ g θ u) π₁)
    (hm₀_pos : ∀ u ∈ U, 0 < marginalDensity g π₀ u) :
    MonotoneOn (bayesFactor g π₀ g π₁) U := by
  intro t ht t' ht' htt'
  rw [bayesFactor_apply, bayesFactor_apply,
    div_le_div_iff₀ (hm₀_pos t ht) (hm₀_pos t' ht')]
  exact marginal_tp2_of_mlr hsupp₀ hsupp₁
    (fun θ' θ hθ' hθ ↦ htp2 hθ' hθ htt')
    (hint₀ t ht) (hint₀ t' ht') (hint₁ t ht) (hint₁ t' ht')

/-- **Appendix A Global Monotonicity of the Bayes Factor (`\label{app:kr}`, `main.tex:292-308`)**:
for strictly positive statistic densities `g θ u > 0`, pairwise MLR across `θC` implies global
`Monotone (bayesFactor g π₀ g π₁)` for all probability priors `π₀` supported on `{θ ≤ θC}` and
`π₁` supported on `{θ > θC}`. -/
theorem monotone_bayesFactor_of_mlr {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
    {g : Θ → ℝ → ℝ} (hg_pos : ∀ θ u, 0 < g θ u)
    {θC : Θ} {π₀ π₁ : Measure Θ} [IsProbabilityMeasure π₀]
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ)
    (hmlr : ∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → Monotone (fun u ↦ g θ u / g θ' u))
    (hint₀ : ∀ u, Integrable (fun θ' ↦ g θ' u) π₀)
    (hint₁ : ∀ u, Integrable (fun θ ↦ g θ u) π₁) :
    Monotone (bayesFactor g π₀ g π₁) := by
  have hm₀_pos : ∀ u, 0 < marginalDensity g π₀ u := fun u ↦ by
    rw [marginalDensity_apply]
    exact integral_pos_of_ae_pos_prob (hint₀ u) (ae_of_all π₀ fun θ' ↦ hg_pos θ' u)
  have htp2 : ∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → ∀ ⦃t t' : ℝ⦄, t ≤ t' →
      g θ t * g θ' t' ≤ g θ t' * g θ' t := by
    intro θ' θ hθ' hθ t t' htt'
    exact (tp2_and_weighted_product_of_mlr g (hg_pos θ' t) (hg_pos θ' t')
      (hmlr hθ' hθ htt') le_rfl le_rfl).1
  have hmono_on := monotoneOn_bayesFactor_of_mlr hsupp₀ hsupp₁ htp2
    (U := univ) (fun u _ ↦ hint₀ u) (fun u _ ↦ hint₁ u) (fun u _ ↦ hm₀_pos u)
  exact monotoneOn_univ.mp hmono_on

/-- **Strict Monotonicity of the Bayes Factor under Strict MLR (`main.tex:243, 293-308`)**:
if `t ↦ g θ t / g θ' t` is strictly increasing whenever `θ' ≤ θC < θ`, then `bayesFactor g π₀ g π₁`
is strictly increasing (`StrictMono`) for all probability priors `π₀` on `{θ ≤ θC}` and `π₁` on
`{θ > θC}`. -/
theorem strictMono_bayesFactor_of_strict_mlr {Θ : Type*} [Preorder Θ] [MeasurableSpace Θ]
    {g : Θ → ℝ → ℝ} (hg_pos : ∀ θ u, 0 < g θ u)
    {θC : Θ} {π₀ π₁ : Measure Θ} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (hsupp₀ : ∀ᵐ θ' ∂π₀, θ' ≤ θC) (hsupp₁ : ∀ᵐ θ ∂π₁, θC < θ)
    (hmlr : ∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → StrictMono (fun u ↦ g θ u / g θ' u))
    (hint₀ : ∀ u, Integrable (fun θ' ↦ g θ' u) π₀)
    (hint₁ : ∀ u, Integrable (fun θ ↦ g θ u) π₁) :
    StrictMono (bayesFactor g π₀ g π₁) := by
  intro t t' htt'
  have hm₀_pos : ∀ u, 0 < marginalDensity g π₀ u := fun u ↦ by
    rw [marginalDensity_apply]
    exact integral_pos_of_ae_pos_prob (hint₀ u) (ae_of_all π₀ fun θ' ↦ hg_pos θ' u)
  rw [bayesFactor_apply, bayesFactor_apply, div_lt_div_iff₀ (hm₀_pos t) (hm₀_pos t')]
  let diffOuter : Θ → ℝ := fun θ ↦
    g θ t' * marginalDensity g π₀ t - g θ t * marginalDensity g π₀ t'
  have hdiffOuter_int : Integrable diffOuter π₁ :=
    ((hint₁ t').mul_const _).sub ((hint₁ t).mul_const _)
  have hdiffOuter_pos : ∀ᵐ θ ∂π₁, 0 < diffOuter θ := by
    filter_upwards [hsupp₁] with θ hθ
    dsimp only [diffOuter]
    rw [marginalDensity_apply, marginalDensity_apply, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hint₀ t).const_mul _) ((hint₀ t').const_mul _)]
    refine integral_pos_of_ae_pos_prob (((hint₀ t).const_mul _).sub ((hint₀ t').const_mul _)) ?_
    filter_upwards [hsupp₀] with θ' hθ'
    have hlt := (div_lt_div_iff₀ (hg_pos θ' t) (hg_pos θ' t')).mp (hmlr hθ' hθ htt')
    linarith
  have hpos_int := integral_pos_of_ae_pos_prob hdiffOuter_int hdiffOuter_pos
  dsimp only [diffOuter] at hpos_int
  rw [integral_sub ((hint₁ t').mul_const _) ((hint₁ t).mul_const _),
    integral_mul_const, integral_mul_const, ← marginalDensity_apply, ← marginalDensity_apply]
    at hpos_int
  linarith

/-! ### 3. Recasting MLR via Universal Bayes-Factor Monotonicity (`main.tex:239, 243, 253`) -/

/-- **Equivalence Between Pairwise MLR Across `θC` and Universal Bayes-Factor Monotonicity
(`main.tex:239, 243, 253`)**: for a strictly positive statistic-density family `g : Θ → ℝ → ℝ`,
pairwise monotonicity of `u ↦ g θ u / g θ' u` across `θ' ≤ θC < θ` holds if and only if
`bayesFactor g π₀ g π₁` is monotone for every pair of probability priors `π₀` on `{θ ≤ θC}` and
`π₁` on `{θ > θC}` with integrable component likelihoods. -/
theorem mlr_across_boundary_iff_forall_prior_bayesFactor_monotone {Θ : Type*}
    [Preorder Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {g : Θ → ℝ → ℝ} (hg_pos : ∀ θ u, 0 < g θ u) (θC : Θ) :
    (∀ ⦃θ' θ : Θ⦄, θ' ≤ θC → θC < θ → Monotone (fun u ↦ g θ u / g θ' u)) ↔
      ∀ (π₀ π₁ : Measure Θ), IsProbabilityMeasure π₀ →
        (∀ᵐ θ' ∂π₀, θ' ≤ θC) → (∀ᵐ θ ∂π₁, θC < θ) →
        (∀ u, Integrable (fun θ' ↦ g θ' u) π₀) →
        (∀ u, Integrable (fun θ ↦ g θ u) π₁) →
        Monotone (bayesFactor g π₀ g π₁) := by
  refine ⟨fun hmlr π₀ π₁ hπ₀ hsupp₀ hsupp₁ hint₀ hint₁ ↦
    @monotone_bayesFactor_of_mlr Θ _ _ g hg_pos θC π₀ π₁ hπ₀ hsupp₀ hsupp₁ hmlr hint₀ hint₁,
    fun hbf θ' θ hθ' hθ ↦ ?_⟩
  have hae_eq : ∀ a : Θ, ∀ᵐ x ∂(Measure.dirac a), x = a := fun a ↦ by
    rw [ae_iff]
    have hset : {x : Θ | ¬x = a} = ({a} : Set Θ)ᶜ := rfl
    rw [hset, Measure.dirac_apply' a (measurableSet_singleton a).compl]
    simp
  have hsupp₀ : ∀ᵐ x ∂(Measure.dirac θ'), x ≤ θC := (hae_eq θ').mono fun x hx ↦ hx ▸ hθ'
  have hsupp₁ : ∀ᵐ x ∂(Measure.dirac θ), θC < x := (hae_eq θ).mono fun x hx ↦ hx ▸ hθ
  have hint₀ : ∀ u, Integrable (fun x ↦ g x u) (Measure.dirac θ') :=
    fun u ↦ integrable_dirac (by simp)
  have hint₁ : ∀ u, Integrable (fun x ↦ g x u) (Measure.dirac θ) :=
    fun u ↦ integrable_dirac (by simp)
  have hmono := hbf (Measure.dirac θ') (Measure.dirac θ) inferInstance hsupp₀ hsupp₁ hint₀ hint₁
  have heq : bayesFactor g (Measure.dirac θ') g (Measure.dirac θ) =
      fun u ↦ g θ u / g θ' u := by
    ext u
    rw [bayesFactor_apply, marginalDensity_dirac, marginalDensity_dirac]
  rwa [heq] at hmono

/-- **Bayes-Factor Contour Equivalence (`main.tex:243`)**: when the statistic-space Bayes factor
`B(T)` is strictly increasing (`StrictMono`), the Bayes-factor contour `{d | B(T₀) ≤ B(T(d))}`
equals the statistic threshold region `{d | T₀ ≤ T(d)}`. -/
theorem bfContour_eq_statThreshold_of_strictMono {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
    {T : D → ℝ} {g₀ : Θ₀ → ℝ → ℝ} {g₁ : Θ₁ → ℝ → ℝ}
    {π₀ : Measure Θ₀} {π₁ : Measure Θ₁}
    (hstrict : StrictMono (bayesFactor g₀ π₀ g₁ π₁)) (T₀ : ℝ) :
    {d : D | bayesFactor g₀ π₀ g₁ π₁ T₀ ≤ bayesFactor g₀ π₀ g₁ π₁ (T d)} =
      {d : D | T₀ ≤ T d} := by
  ext d
  exact hstrict.le_iff_le

/-! ### 4. Generalised and Classical Karlin–Rubin Theorems -/

/-- **Generalised Karlin–Rubin Theorem — Expected Null Size `αBar` Form (`main.tex:239-245, 253`)**:
suppose `T : D → ℝ` is a measurable sufficient statistic for the combined experiment
`Sum.elim P₀ P₁`, the pushed-forward statistic laws have `νT`-densities `g₀, g₁`, and for the
chosen null prior `π₀` on `Θ₀`, every alternative parameter `θ₁ : Θ₁` has a monotone non-decreasing
statistic-space density ratio `b_{θ₁}(t)` against `marginalDensity g₀ π₀ t`. Then for any `T₀ ∈ ℝ`
and `γ ∈ [0, 1]`, the statistic threshold test `statThresholdTest T T₀ γ` on `D`:
1. Pointwise maximizes frequentist power `testPower φ (P₁ θ₁)` for **every** `θ₁ : Θ₁` among all
   randomized tests `φ : D → ℝ` satisfying `expectedType1Error P₀ π₀ φ ≤ αBar`; and
2. Simultaneously maximizes `expectedPower P₁ π₁` for **every** probability prior `π₁` on `Θ₁`
   among all randomized tests `φ : D → ℝ` satisfying `expectedType1Error P₀ π₀ φ ≤ αBar`. -/
theorem generalized_karlin_rubin_expected_size {Θ₀ Θ₁ D : Type*}
    [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace D]
    {P₀ : Θ₀ → Measure D} {P₁ : Θ₁ → Measure D}
    [∀ θ₀, IsProbabilityMeasure (P₀ θ₀)] [∀ θ₁, IsProbabilityMeasure (P₁ θ₁)]
    (hP₁_meas : Measurable P₁)
    {T : D → ℝ} (hT : Measurable T)
    (hsuff : IsSufficientStatistic (Sum.elim P₀ P₁) T)
    {νT : Measure ℝ} [SFinite νT]
    {g₀ : Θ₀ → ℝ → ℝ} {g₁ : Θ₁ → ℝ → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀)) (hg₀_nn : ∀ θ₀ t, 0 ≤ g₀ θ₀ t)
    (hg₁_meas : ∀ θ₁, Measurable (g₁ θ₁)) (hg₁_nn : ∀ θ₁ t, 0 ≤ g₁ θ₁ t)
    (hmap₀ : ∀ θ₀, (P₀ θ₀).map T = νT.withDensity (fun t ↦ ENNReal.ofReal (g₀ θ₀ t)))
    (hmap₁ : ∀ θ₁, (P₁ θ₁).map T = νT.withDensity (fun t ↦ ENNReal.ofReal (g₁ θ₁ t)))
    (π₀ : Measure Θ₀) [IsProbabilityMeasure π₀]
    (hmono_bf : ∀ θ₁ : Θ₁, ∃ b : ℝ → ℝ, Monotone b ∧ (∀ t, 0 ≤ b t) ∧
      g₁ θ₁ =ᵐ[νT] fun t ↦ b t * marginalDensity g₀ π₀ t)
    (T₀ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let φStar := statThresholdTest T T₀ γ
    let αBar := expectedType1Error P₀ π₀ φStar
    (∀ φ, IsRandomizedTest φ → expectedType1Error P₀ π₀ φ ≤ αBar →
      ∀ θ₁ : Θ₁, testPower φ (P₁ θ₁) ≤ testPower φStar (P₁ θ₁)) ∧
    (∀ (π₁ : Measure Θ₁), IsProbabilityMeasure π₁ →
      ∀ φ, IsRandomizedTest φ → expectedType1Error P₀ π₀ φ ≤ αBar →
        expectedPower P₁ π₁ φ ≤ expectedPower P₁ π₁ φStar) := by
  let φStar := statThresholdTest T T₀ γ
  let αBar := expectedType1Error P₀ π₀ φStar
  let QT₀ : Θ₀ → Measure ℝ := fun θ₀ ↦ (P₀ θ₀).map T
  have hQT₀_prob : ∀ θ₀, IsProbabilityMeasure (QT₀ θ₀) := fun θ₀ ↦
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hQT₁_prob : ∀ θ₁, IsProbabilityMeasure ((P₁ θ₁).map T) := fun θ₁ ↦
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hQT₀_eq : QT₀ = fun θ₀ ↦ νT.withDensity (fun t ↦ ENNReal.ofReal (g₀ θ₀ t)) := funext hmap₀
  have hQT₀_meas : Measurable QT₀ := hQT₀_eq ▸ measurable_withDensity_parametric νT hg₀_meas
  let QBar₀ : Measure ℝ := priorPredictiveMeasure QT₀ π₀
  have hQBar₀_prob : IsProbabilityMeasure QBar₀ :=
    @isProbabilityMeasure_priorPredictiveMeasure Θ₀ ℝ _ _ QT₀ π₀ hQT₀_meas.aemeasurable _ hQT₀_prob
  have hQBar₀_dens : QBar₀ =
      νT.withDensity (fun t ↦ ENNReal.ofReal (marginalDensity g₀ π₀ t)) :=
    @priorPredictiveMeasure_eq_withDensity_marginalDensity Θ₀ ℝ _ _ νT _ g₀
      hg₀_meas hg₀_nn π₀ _ QT₀ hQT₀_prob hmap₀
  have hm₀_meas : Measurable (marginalDensity g₀ π₀) := measurable_marginalDensity hg₀_meas π₀
  have hm₀_nn : ∀ t, 0 ≤ marginalDensity g₀ π₀ t := marginalDensity_nonneg π₀ hg₀_nn
  have hm₀_int : Integrable (marginalDensity g₀ π₀) νT := by
    refine ⟨hm₀_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun t ↦ ‖marginalDensity g₀ π₀ t‖ₑ) =
        fun t ↦ ENNReal.ofReal (marginalDensity g₀ π₀ t) :=
      funext fun t ↦ Real.eNorm_of_nonneg (hm₀_nn t)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hQBar₀_dens]
    exact @measure_lt_top ℝ _ QBar₀ ⟨hQBar₀_prob.measure_univ ▸ ENNReal.one_lt_top⟩ univ
  have hfin_sum : ∀ s : Θ₀ ⊕ Θ₁, IsFiniteMeasure (Sum.elim P₀ P₁ s) := by
    rintro (θ₀ | θ₁) <;> dsimp <;> infer_instance
  let ψStar : ℝ → ℝ := statThresholdTest id T₀ γ
  have hψStar_rand : IsRandomizedTest ψStar :=
    isRandomizedTest_statThresholdTest measurable_id T₀ hγ
  have hφStar_eq : φStar = ψStar ∘ T := statThresholdTest_eq_comp_id T T₀ γ
  have hφStar_rand : IsRandomizedTest φStar := isRandomizedTest_statThresholdTest hT T₀ hγ
  have hpointwise : ∀ φ, IsRandomizedTest φ → expectedType1Error P₀ π₀ φ ≤ αBar →
      ∀ θ₁ : Θ₁, testPower φ (P₁ θ₁) ≤ testPower φStar (P₁ θ₁) := by
    intro φ hφ hsize θ₁
    obtain ⟨ψ, hψ_rand, hpow_eq⟩ :=
      @exists_stat_test_power_eq_of_isSufficientStatistic (Θ₀ ⊕ Θ₁) D ℝ _ _
        (Sum.elim P₀ P₁) hfin_sum T hsuff φ hφ
    have hψ_QBar₀ : testPower ψ QBar₀ ≤ testPower ψStar QBar₀ := by
      have h1 : testPower ψ QBar₀ = expectedType1Error P₀ π₀ φ := by
        rw [@testPower_priorPredictiveMeasure_eq Θ₀ ℝ _ _ QT₀ π₀ _ hQT₀_prob
          hQT₀_meas.aemeasurable ψ hψ_rand, expectedType1Error_def]
        congr 1 with θ₀
        exact (hpow_eq (Sum.inl θ₀)).symm
      have h2 : testPower ψStar QBar₀ = αBar := by
        rw [@testPower_priorPredictiveMeasure_eq Θ₀ ℝ _ _ QT₀ π₀ _ hQT₀_prob
          hQT₀_meas.aemeasurable ψStar hψStar_rand]
        dsimp only [αBar]
        rw [expectedType1Error_def]
        congr 1 with θ₀
        rw [hφStar_eq, testPower_comp_stat_eq_map hT hψStar_rand.measurable]
      linarith
    obtain ⟨b, hb_mono, hb_nn, hb_ae⟩ := hmono_bf θ₁
    have hg₁_int : Integrable (g₁ θ₁) νT := by
      refine ⟨(hg₁_meas θ₁).aestronglyMeasurable, ?_⟩
      have henorm : (fun t ↦ ‖g₁ θ₁ t‖ₑ) = fun t ↦ ENNReal.ofReal (g₁ θ₁ t) :=
        funext fun t ↦ Real.eNorm_of_nonneg (hg₁_nn θ₁ t)
      rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hmap₁ θ₁]
      exact @measure_lt_top ℝ _ ((P₁ θ₁).map T)
        ⟨(hQT₁_prob θ₁).measure_univ ▸ ENNReal.one_lt_top⟩ univ
    have hex := statThresholdTest_excess_power_le measurable_id hm₀_nn hm₀_int hg₁_int
      (fun u _ ↦ hQBar₀_dens ▸ testPower_withDensity_ofReal νT hm₀_meas hm₀_nn u)
      (fun u _ ↦ hmap₁ θ₁ ▸ testPower_withDensity_ofReal νT (hg₁_meas θ₁) (hg₁_nn θ₁) u)
      hb_mono hb_ae T₀ hγ hψ_rand
    have hle_map : testPower ψ ((P₁ θ₁).map T) ≤ testPower ψStar ((P₁ θ₁).map T) := by
      linarith [mul_nonneg (hb_nn T₀) (sub_nonneg.mpr hψ_QBar₀)]
    calc testPower φ (P₁ θ₁)
        = testPower ψ ((P₁ θ₁).map T) := hpow_eq (Sum.inr θ₁)
      _ ≤ testPower ψStar ((P₁ θ₁).map T) := hle_map
      _ = testPower φStar (P₁ θ₁) := by
          rw [hφStar_eq, testPower_comp_stat_eq_map hT hψStar_rand.measurable]
  refine ⟨hpointwise, fun π₁ hπ₁ φ hφ hsize ↦ ?_⟩
  rw [expectedPower_def, expectedPower_def]
  have hint_φ : Integrable (fun θ₁ ↦ testPower φ (P₁ θ₁)) π₁ := by
    have hP₁_prob : IsProbabilityMeasure (π₁.bind P₁) :=
      priorPredictiveMeasure_def P₁ π₁ ▸
        @isProbabilityMeasure_priorPredictiveMeasure Θ₁ D _ _ P₁ π₁ hP₁_meas.aemeasurable hπ₁ _
    have hint_bind : Integrable φ (π₁.bind P₁) :=
      @IsRandomizedTest.integrable D _ φ hφ (π₁.bind P₁)
        ⟨hP₁_prob.measure_univ ▸ ENNReal.one_lt_top⟩
    simp_rw [testPower_def]
    exact Measure.integrable_integral_bind hP₁_meas hint_bind
  have hint_Star : Integrable (fun θ₁ ↦ testPower φStar (P₁ θ₁)) π₁ := by
    have hP₁_prob : IsProbabilityMeasure (π₁.bind P₁) :=
      priorPredictiveMeasure_def P₁ π₁ ▸
        @isProbabilityMeasure_priorPredictiveMeasure Θ₁ D _ _ P₁ π₁ hP₁_meas.aemeasurable hπ₁ _
    have hint_bind : Integrable φStar (π₁.bind P₁) :=
      @IsRandomizedTest.integrable D _ φStar hφStar_rand (π₁.bind P₁)
        ⟨hP₁_prob.measure_univ ▸ ENNReal.one_lt_top⟩
    simp_rw [testPower_def]
    exact Measure.integrable_integral_bind hP₁_meas hint_bind
  exact integral_mono hint_φ hint_Star (hpointwise φ hφ hsize)

/-- **Generalised Karlin–Rubin Theorem — Boundary / Maximum Null Size `αHat` UMP Form
(`\label{sec:kr_for_bf}`, `main.tex:224-228, 240-245`)**: if `T : D → ℝ` is a measurable
sufficient statistic for `P : Θ → Measure D`, `θC ∈ Θ₀` attains the maximum Type-I error rate of
`statThresholdTest T T₀ γ` over `Θ₀`, and for every `θ₁ ∈ Θ₁` the point-null Bayes factor
`g θ₁ t / g θC t` is monotone non-decreasing in `t`, then `statThresholdTest T T₀ γ` is uniformly
most powerful (`IsUMPTest`) on the full sample space `D`. -/
theorem generalized_karlin_rubin_ump_max_size {Θ D : Type*}
    [MeasurableSpace D]
    {P : Θ → Measure D} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : D → ℝ} (hT : Measurable T) (hsuff : IsSufficientStatistic P T)
    {νT : Measure ℝ} {g : Θ → ℝ → ℝ}
    (hg_meas : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ t, 0 ≤ g θ t)
    (hmap : ∀ θ, (P θ).map T = νT.withDensity (fun t ↦ ENNReal.ofReal (g θ t)))
    {Θ₀ Θ₁ : Set Θ} {θC : Θ} (hθC : θC ∈ Θ₀)
    (T₀ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hmax_null : ∀ θ₀ ∈ Θ₀,
      testPower (statThresholdTest T T₀ γ) (P θ₀) ≤
        testPower (statThresholdTest T T₀ γ) (P θC))
    (hmono_bf : ∀ θ₁ ∈ Θ₁, ∃ b : ℝ → ℝ, Monotone b ∧ (∀ t, 0 ≤ b t) ∧
      g θ₁ =ᵐ[νT] fun t ↦ b t * g θC t) :
    IsUMPTest P Θ₀ Θ₁ (pointNullType1Error P θC (statThresholdTest T T₀ γ))
      (statThresholdTest T T₀ γ) := by
  rw [pointNullType1Error_def, statThresholdTest_eq_comp_id T T₀ γ]
  refine isUMPTest_comp_of_isSufficientStatistic hT hsuff ?_
  let ψStar := statThresholdTest id T₀ γ
  have hψStar : IsRandomizedTest ψStar := isRandomizedTest_statThresholdTest measurable_id T₀ hγ
  have hg_int : ∀ θ, Integrable (g θ) νT := fun θ ↦ by
    have hQT_prob : IsProbabilityMeasure ((P θ).map T) :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
    refine ⟨(hg_meas θ).aestronglyMeasurable, ?_⟩
    have henorm : (fun t ↦ ‖g θ t‖ₑ) = fun t ↦ ENNReal.ofReal (g θ t) :=
      funext fun t ↦ Real.eNorm_of_nonneg (hg_nn θ t)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hmap θ]
    exact @measure_lt_top ℝ _ ((P θ).map T) ⟨hQT_prob.measure_univ ▸ ENNReal.one_lt_top⟩ univ
  rw [isUMPTest_iff]
  refine ⟨hψStar, fun θ₀ hθ₀ ↦ ?_, fun ψ hψ hsize θ₁ hθ₁ ↦ ?_⟩
  · rw [← testPower_comp_stat_eq_map hT hψStar.measurable,
      ← statThresholdTest_eq_comp_id T T₀ γ]
    exact hmax_null θ₀ hθ₀
  · obtain ⟨b, hb_mono, hb_nn, hb_ae⟩ := hmono_bf θ₁ hθ₁
    have hex := statThresholdTest_excess_power_le measurable_id
      (hg_nn θC) (hg_int θC) (hg_int θ₁)
      (fun u _ ↦ hmap θC ▸ testPower_withDensity_ofReal νT (hg_meas θC) (hg_nn θC) u)
      (fun u _ ↦ hmap θ₁ ▸ testPower_withDensity_ofReal νT (hg_meas θ₁) (hg_nn θ₁) u)
      hb_mono hb_ae T₀ hγ hψ
    have hc_le : testPower ψ ((P θC).map T) ≤ testPower ψStar ((P θC).map T) := by
      have h := hsize θC hθC
      rwa [testPower_comp_stat_eq_map hT hψStar.measurable] at h
    linarith [mul_nonneg (hb_nn T₀) (sub_nonneg.mpr hc_le)]

/-- **Classical One-Sided Karlin–Rubin Theorem on Full Sample Space via Sufficient Statistic
(`\label{eq:kr_H}`, `main.tex:216-228`, eqs. `(4.1)`–`(4.3)`)**:
when `(Θ, ≤)` is preordered, `T : D → ℝ` is sufficient for `P : Θ → Measure D`, and the statistic
densities `g : Θ → ℝ → ℝ` satisfy `HasMonotoneLikelihoodRatio νT id g`, the threshold test
`statThresholdTest T T₀ γ` achieves maximum null Type-I error at `θC` across `{θ | θ ≤ θC}` and is
uniformly most powerful (`IsUMPTest`) against `{θ | θC < θ}` on the full sample space `D`. -/
theorem classical_karlin_rubin_ump_of_sufficient_mlr {Θ D : Type*}
    [Preorder Θ] [MeasurableSpace D]
    {P : Θ → Measure D} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : D → ℝ} (hT : Measurable T) (hsuff : IsSufficientStatistic P T)
    {νT : Measure ℝ} {g : Θ → ℝ → ℝ}
    (hg_meas : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ t, 0 ≤ g θ t)
    (hmap : ∀ θ, (P θ).map T = νT.withDensity (fun t ↦ ENNReal.ofReal (g θ t)))
    (hmlr : HasMonotoneLikelihoodRatio νT id g)
    (θC : Θ) (T₀ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (∀ θ₀ ≤ θC, testPower (statThresholdTest T T₀ γ) (P θ₀) ≤
      pointNullType1Error P θC (statThresholdTest T T₀ γ)) ∧
    IsUMPTest P {θ | θ ≤ θC} {θ | θC < θ}
      (pointNullType1Error P θC (statThresholdTest T T₀ γ))
      (statThresholdTest T T₀ γ) := by
  have hQT_prob : ∀ θ, IsProbabilityMeasure ((P θ).map T) := fun θ ↦
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hg_int : ∀ θ, Integrable (g θ) νT := fun θ ↦ by
    refine ⟨(hg_meas θ).aestronglyMeasurable, ?_⟩
    have henorm : (fun t ↦ ‖g θ t‖ₑ) = fun t ↦ ENNReal.ofReal (g θ t) :=
      funext fun t ↦ Real.eNorm_of_nonneg (hg_nn θ t)
    rw [HasFiniteIntegral, henorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hmap θ]
    exact @measure_lt_top ℝ _ ((P θ).map T) ⟨(hQT_prob θ).measure_univ ▸ ENNReal.one_lt_top⟩ univ
  have hmono_pow := @monotone_testPower_statThresholdTest Θ ℝ _ _ νT id measurable_id
    (fun θ ↦ (P θ).map T) hQT_prob g hg_nn hg_int
    (fun θ u _ ↦ hmap θ ▸ testPower_withDensity_ofReal νT (hg_meas θ) (hg_nn θ) u)
    hmlr T₀ γ hγ
  have hψStar := isRandomizedTest_statThresholdTest measurable_id T₀ hγ
  have hmax_null : ∀ θ₀ ∈ {θ : Θ | θ ≤ θC},
      testPower (statThresholdTest T T₀ γ) (P θ₀) ≤
        testPower (statThresholdTest T T₀ γ) (P θC) := by
    intro θ₀ hθ₀
    rw [statThresholdTest_eq_comp_id T T₀ γ,
      testPower_comp_stat_eq_map hT hψStar.measurable,
      testPower_comp_stat_eq_map hT hψStar.measurable]
    exact hmono_pow hθ₀
  refine ⟨fun θ₀ hθ₀ ↦ ?_, generalized_karlin_rubin_ump_max_size hT hsuff hg_meas hg_nn hmap
    (le_rfl : θC ∈ {θ : Θ | θ ≤ θC}) T₀ hγ hmax_null fun θ₁ hθ₁ ↦ ?_⟩
  · rw [pointNullType1Error_def]
    exact hmax_null θ₀ hθ₀
  · exact (hasMonotoneLikelihoodRatio_iff.mp hmlr) (le_of_lt hθ₁)

end Papers.arxiv_2110_15625

end
