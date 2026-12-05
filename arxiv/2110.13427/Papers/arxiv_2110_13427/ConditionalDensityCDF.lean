
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Nogales, "Optimal Bayesian Estimation
   of a Regression Curve, a Conditional Density and a Conditional Distribution",
   arXiv:2110.13427v1, https://arxiv.org/abs/2110.13427v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2110_13427.TotalVariationRisk

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Bayes Estimators of Conditional Densities and Conditional Distribution Functions

This module formalizes Sections 4 and 5 of A. G. Nogales, *Optimal Bayesian Estimation of a
Regression Curve, a Conditional Density and a Conditional Distribution* (`arXiv:2110.13427v1`).

## Main declarations

- `Papers.arxiv_2110_13427.scheffe_tv_eq_integral_abs`,
  `Papers.arxiv_2110_13427.scheffe_tv_eq_half_integral_abs`: Scheffé's identity relating total
  variation distance to the $L^1(\mu)$ distance of densities.
- `Papers.arxiv_2110_13427.paramMarginalDensity`, `Papers.arxiv_2110_13427.paramCondDensity`,
  `Papers.arxiv_2110_13427.bayesJointDensity`, `Papers.arxiv_2110_13427.bayesMarginalDensity`,
  `Papers.arxiv_2110_13427.bayesCondDensity`: true and posterior predictive joint, marginal,
  and conditional densities.
- `Papers.arxiv_2110_13427.posteriorPredictive_eq_withDensity_bayesJointDensity`,
  `Papers.arxiv_2110_13427.bayesCondDensity_l1_sq_quasi_optimal`: Theorem 2, identifying
  ${f_{n,x'}^*}^{X_2 \mid X_1 = x_1}$ as the conditional density of the posterior predictive
  distribution and establishing universal factor-4 $L^1(\mu_2)$-squared Bayes quasi-optimality.
- `Papers.arxiv_2110_13427.paramCondCDF`, `Papers.arxiv_2110_13427.bayesCondCDF`,
  `Papers.arxiv_2110_13427.condExp_paramCondCDF_eq`,
  `Papers.arxiv_2110_13427.bayesCondCDF_pointwise_optimal`,
  `Papers.arxiv_2110_13427.kolmogorov_two_point_eq`,
  `Papers.arxiv_2110_13427.bayesCondCDF_kolmogorov_sq_optimal_two_point`,
  `Papers.arxiv_2110_13427.kolmogorov_eq_iSup_rat`,
  `Papers.arxiv_2110_13427.bayesCondCDF_kolmogorov_sq_quasi_optimal`: Section 5 & Theorem 3,
  establishing pointwise $L^2(\Pi_n)$ optimality, exact $L^\infty$-squared
  (Kolmogorov) optimality on two-point supports, and universal factor-4 Kolmogorov
  quasi-optimality.

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 4 (`Bayes estimator of
  the conditional density`, lines 268–317, including Theorem 2 at lines 305–317) and Section 5
  (`Bayes estimator of the conditional distribution function`, lines 320–353, including Theorem 3
  at lines 348–352).

## Formalization notes

- In Theorems 2 and 3 (lines 305–317, 348–353), interchanging the supremum over test functions or
  thresholds with conditional expectation fails with constant $1$ when $|\Omega_2| \ge 3$ (see
  `README.md`, `## Formalization Notes`), whereas exact constant-$1$ optimality holds pointwise or
  on two-point supports and universal factor-4 quasi-optimality holds in full generality.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2110_13427

/-! ### Section 4 & Theorem 2: Bayes Estimation of the Conditional Density -/

section ConditionalDensity

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- **Scheffé's identity**: For two probability measures $P_1, P_2$ with densities $p_1, p_2$
with respect to a $\sigma$-finite measure $\mu$, total variation distance equals
$\int |p_1 - p_2|\,d\mu$. -/
theorem scheffe_tv_eq_integral_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p₁ p₂ : Ω → ℝ} (hp₁_meas : Measurable p₁) (hp₂_meas : Measurable p₂)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₂_nonneg : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : Integrable p₁ μ) (hp₂_int : Integrable p₂ μ)
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
    (hP₂ : P₂ = μ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))) :
    tvDist P₁ P₂ = ∫ x, |p₁ x - p₂ x| ∂μ := by
  have hreal1 : ∀ {B : Set Ω}, MeasurableSet B → P₁.real B = ∫ x in B, p₁ x ∂μ := fun {B} hB ↦ by
    rw [hP₁, measureReal_def, withDensity_apply _ hB,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp₁_nonneg)
        hp₁_meas.aestronglyMeasurable.restrict]
  have hreal2 : ∀ {B : Set Ω}, MeasurableSet B → P₂.real B = ∫ x in B, p₂ x ∂μ := fun {B} hB ↦ by
    rw [hP₂, measureReal_def, withDensity_apply _ hB,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp₂_nonneg)
        hp₂_meas.aestronglyMeasurable.restrict]
  have hint_part : ∀ {U : Set Ω} {ρ₁ ρ₂ : Measure Ω} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
      {q₁ q₂ : Ω → ℝ}, MeasurableSet U →
      (∀ {B : Set Ω}, MeasurableSet B → ρ₁.real B = ∫ x in B, q₁ x ∂μ) →
      (∀ {B : Set Ω}, MeasurableSet B → ρ₂.real B = ∫ x in B, q₂ x ∂μ) →
      Integrable q₁ μ → Integrable q₂ μ →
      ρ₁.restrict U ≤ ρ₂.restrict U →
      ∫ x in U, |q₁ x - q₂ x| ∂μ = ρ₂.real U - ρ₁.real U := by
    intro U ρ₁ ρ₂ _ _ q₁ q₂ hU hr1 hr2 hq1 hq2 hleU
    have hnonneg : 0 ≤ᵐ[μ.restrict U] fun x ↦ q₂ x - q₁ x := by
      refine ae_nonneg_of_forall_setIntegral_nonneg (hq2.sub hq1).integrableOn fun T hT _ ↦ ?_
      rw [Measure.restrict_restrict hT, integral_sub hq2.integrableOn hq1.integrableOn,
        ← hr2 (hT.inter hU), ← hr1 (hT.inter hU), measureReal_def, measureReal_def]
      have hle := hleU (T ∩ U)
      rw [Measure.restrict_apply (hT.inter hU), Measure.restrict_apply (hT.inter hU),
        Set.inter_assoc, Set.inter_self] at hle
      linarith [ENNReal.toReal_mono (measure_ne_top ρ₂ _) hle]
    have hcongr : ∫ x in U, |q₁ x - q₂ x| ∂μ = ∫ x in U, (q₂ x - q₁ x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hnonneg] with x hx; rw [abs_sub_comm, abs_of_nonneg hx]
    rw [hcongr, integral_sub hq2.integrableOn hq1.integrableOn, ← hr2 hU, ← hr1 hU]
  obtain ⟨S, hS_decomp⟩ := MeasureTheory.exists_isHahnDecomposition P₁ P₂
  have hS : MeasurableSet S := hS_decomp.measurableSet
  have hint_S := hint_part hS hreal1 hreal2 hp₁_int hp₂_int hS_decomp.le_on
  have hint_Sc : ∫ x in Sᶜ, |p₁ x - p₂ x| ∂μ = P₁.real Sᶜ - P₂.real Sᶜ := by
    simpa only [abs_sub_comm] using
      hint_part hS.compl hreal2 hreal1 hp₂_int hp₁_int hS_decomp.ge_on_compl
  have habs_int : Integrable (fun x ↦ |p₁ x - p₂ x|) μ := (hp₁_int.sub hp₂_int).abs
  rw [← integral_add_compl hS habs_int, hint_S, hint_Sc, hS_decomp.tvDist_eq]

/-- **Scheffé's identity (supremum form, line 282)**:
$\sup_{A \in \mathcal{A}} |P_1(A) - P_2(A)| = \frac{1}{2} \int |p_1 - p_2|\,d\mu$. -/
theorem scheffe_tv_eq_half_integral_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p₁ p₂ : Ω → ℝ} (hp₁_meas : Measurable p₁) (hp₂_meas : Measurable p₂)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₂_nonneg : ∀ x, 0 ≤ p₂ x)
    (hp₁_int : Integrable p₁ μ) (hp₂_int : Integrable p₂ μ)
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
    (hP₂ : P₂ = μ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x))) :
    (⨆ (A : Set Ω) (_ : MeasurableSet A), |P₁.real A - P₂.real A|) =
      (1 / 2 : ℝ) * ∫ x, |p₁ x - p₂ x| ∂μ := by
  rw [tvDist_half_eq_iSup_abs, scheffe_tv_eq_integral_abs μ hp₁_meas hp₂_meas hp₁_nonneg
    hp₂_nonneg hp₁_int hp₂_int hP₁ hP₂]
  ring

/-- Marginal $\mu_1$-density
$f_{\theta, X_1}(x_1) = \int_{\Omega_2} f_\theta(x_1, x_2)\,d\mu_2(x_2)$ (line 271). -/
@[expose] noncomputable def paramMarginalDensity (μ₂ : Measure Ω₂)
    (f : Θ → Ω₁ × Ω₂ → ℝ) (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂, f θ (x₁, x₂) ∂μ₂

/-- Conditional $\mu_2$-density $f_\theta^{X_2 \mid X_1 = x_1}(x_2) =
f_\theta(x_1, x_2) / f_{\theta, X_1}(x_1)$ (line 271). -/
@[expose] noncomputable def paramCondDensity (μ₂ : Measure Ω₂)
    (f : Θ → Ω₁ × Ω₂ → ℝ) (θ : Θ) (x₁ : Ω₁) (x₂ : Ω₂) : ℝ :=
  f θ (x₁, x₂) / paramMarginalDensity μ₂ f θ x₁

/-- Posterior predictive joint density
$f_{n,x'}^*(x_1, x_2) = \int_\Theta f_\theta(x_1, x_2) r_{n,x'}^*(\theta)\,dQ(\theta)$
(line 298). -/
@[expose] noncomputable def bayesJointDensity (n : ℕ) (Q : Measure Θ)
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ) (f : Θ → Ω₁ × Ω₂ → ℝ)
    (x' : Fin n → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) : ℝ :=
  ∫ θ, f θ (x₁, x₂) * r_post x' θ ∂Q

/-- First marginal of the posterior predictive density
$f_{n,x',1}^*(x_1) = \int_{\Omega_2} f_{n,x'}^*(x_1, t)\,d\mu_2(t)$ (line 301). -/
@[expose] noncomputable def bayesMarginalDensity (n : ℕ) (Q : Measure Θ) (μ₂ : Measure Ω₂)
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ) (f : Θ → Ω₁ × Ω₂ → ℝ)
    (x' : Fin n → Ω₁ × Ω₂) (x₁ : Ω₁) : ℝ :=
  ∫ t, bayesJointDensity n Q r_post f x' x₁ t ∂μ₂

/-- Posterior predictive conditional density
${f_{n,x'}^*}^{X_2 \mid X_1 = x_1}(x_2) = f_{n,x'}^*(x_1, x_2) / f_{n,x',1}^*(x_1)$
(line 305). -/
@[expose] noncomputable def bayesCondDensity (n : ℕ) (Q : Measure Θ) (μ₂ : Measure Ω₂)
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ) (f : Θ → Ω₁ × Ω₂ → ℝ)
    (x' : Fin n → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) : ℝ :=
  bayesJointDensity n Q r_post f x' x₁ x₂ /
    bayesMarginalDensity n Q μ₂ r_post f x' x₁

/-- Line 298: The posterior predictive distribution ${R_{n,x'}^*}^R$ has
$(\mu_1 \times \mu_2)$-density
$f_{n,x'}^*(x_1, x_2) = \int_\Theta f_\theta(x_1, x_2) r_{n,x'}^*(\theta)\,dQ(\theta)$. -/
theorem posteriorPredictive_eq_withDensity_bayesJointDensity
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (μ₁ : Measure Ω₁) [SigmaFinite μ₁] (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (f : Θ → Ω₁ × Ω₂ → ℝ)
    (hf_meas : Measurable (Function.uncurry fun θ (x : Ω₁ × Ω₂) ↦ f θ x))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR_dens : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ)
    (hr_meas : Measurable (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (θ : Θ) ↦ r_post x' θ))
    (hr_nonneg : ∀ x' θ, 0 ≤ r_post x' θ)
    (hpost_dens : ∀ x', R_post x' = Q.withDensity (fun θ ↦ ENNReal.ofReal (r_post x' θ)))
    (x' : Fin n → Ω₁ × Ω₂) :
    posteriorPredictive R R_post x' =
      (μ₁.prod μ₂).withDensity
        (fun x ↦ ENNReal.ofReal (bayesJointDensity n Q r_post f x' x.1 x.2)) := by
  ext A hA
  rw [posteriorPredictive_apply' R R_post x' hA, hpost_dens x', withDensity_apply _ hA]
  have hr_x'_meas : Measurable (fun θ ↦ ENNReal.ofReal (r_post x' θ)) :=
    (hr_meas.comp (measurable_prodMk_left (x := x'))).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hr_x'_meas (Kernel.measurable_coe R hA)]
  dsimp only [Pi.mul_apply]
  have hstep : ∀ (S : Set (Ω₁ × Ω₂)), MeasurableSet S →
      (∫⁻ θ, ENNReal.ofReal (r_post x' θ) * R θ S ∂Q) =
        ∫⁻ θ, ∫⁻ x in S, ENNReal.ofReal (f θ x * r_post x' θ) ∂(μ₁.prod μ₂) ∂Q := by
    intro S hS
    refine lintegral_congr fun θ ↦ ?_
    have hfθ : Measurable (fun x : Ω₁ × Ω₂ ↦ ENNReal.ofReal (f θ x)) :=
      (hf_meas.comp (measurable_prodMk_left (x := θ))).ennreal_ofReal
    rw [hR_dens θ, withDensity_apply _ hS, ← lintegral_const_mul _ hfθ]
    refine setLIntegral_congr_fun hS fun x _ ↦ ?_
    rw [mul_comm, ← ENNReal.ofReal_mul (hf_nonneg θ x)]
  have hjoint_meas : Measurable (Function.uncurry fun θ (x : Ω₁ × Ω₂) ↦
      ENNReal.ofReal (f θ x * r_post x' θ)) :=
    ((hf_meas.mul ((hr_meas.comp (measurable_prodMk_left (x := x'))).comp
      measurable_fst)).ennreal_ofReal)
  rw [hstep A hA, lintegral_lintegral_swap hjoint_meas.aemeasurable]
  have htot_lt_top :
      (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (f θ x * r_post x' θ) ∂Q ∂(μ₁.prod μ₂)) < ∞ := by
    have huniv : posteriorPredictive R R_post x' Set.univ = 1 := measure_univ
    rw [posteriorPredictive_apply' R R_post x' MeasurableSet.univ, hpost_dens x',
      lintegral_withDensity_eq_lintegral_mul _ hr_x'_meas
        (Kernel.measurable_coe R MeasurableSet.univ)] at huniv
    dsimp only [Pi.mul_apply] at huniv
    rw [hstep _ MeasurableSet.univ] at huniv
    simp_rw [setLIntegral_univ] at huniv
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable] at huniv
    rw [huniv]; exact ENNReal.one_lt_top
  have hae_fin : ∀ᵐ x ∂(μ₁.prod μ₂),
      (∫⁻ θ, ENNReal.ofReal (f θ x * r_post x' θ) ∂Q) < ∞ :=
    ae_lt_top hjoint_meas.lintegral_prod_left' htot_lt_top.ne
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae_fin] with x hx
  have hfx_nn : ∀ θ, 0 ≤ f θ (x.1, x.2) * r_post x' θ :=
    fun θ ↦ mul_nonneg (hf_nonneg θ _) (hr_nonneg x' θ)
  have hfx_int : Integrable (fun θ ↦ f θ (x.1, x.2) * r_post x' θ) Q :=
    ⟨((hf_meas.comp (measurable_prodMk_right (y := x))).mul
      (hr_meas.comp (measurable_prodMk_left (x := x')))).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_ofReal (ae_of_all Q hfx_nn)]; exact hx⟩
  rw [bayesJointDensity, ofReal_integral_eq_lintegral_ofReal hfx_int (ae_of_all Q hfx_nn)]

/-- Unified bivariate density disintegration: if `K : Kernel α (Ω₁ × Ω₂)` has density `h a`
with respect to `μ₁.prod μ₂`, then `condDistrib` of `q.2.2` given `(q.1, q.2.1)` under `P₀ ⊗ₘ K`
equals `μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (h a (x₁, x₂) / ∫ t, h a (x₁, t) ∂μ₂))` a.e. -/
private lemma condDistrib_ae_eq_withDensity_of_bivariate_density
    {α : Type*} [MeasurableSpace α] (P₀ : Measure α) [IsProbabilityMeasure P₀]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (K : Kernel α (Ω₁ × Ω₂)) [IsMarkovKernel K]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (h : α → Ω₁ × Ω₂ → ℝ)
    (hh_meas : Measurable (Function.uncurry fun a (x : Ω₁ × Ω₂) ↦ h a x))
    (hh_nonneg : ∀ a x, 0 ≤ h a x)
    (hK_dens : ∀ a, K a = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (h a x))) :
    let h_cond : α → Ω₁ → Ω₂ → ℝ :=
      fun a x₁ x₂ ↦ h a (x₁, x₂) / ∫ t, h a (x₁, t) ∂μ₂
    (∀ a x₁ x₂, 0 ≤ h_cond a x₁ x₂) ∧
    (condDistrib (fun q : α × Ω₁ × Ω₂ ↦ q.2.2) (fun q : α × Ω₁ × Ω₂ ↦ (q.1, q.2.1)) (P₀ ⊗ₘ K) =ᵐ[
      (P₀ ⊗ₘ K).map (fun q : α × Ω₁ × Ω₂ ↦ (q.1, q.2.1))]
      fun p : α × Ω₁ ↦ μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (h_cond p.1 p.2 x₂))) ∧
    (∀ᵐ p ∂((P₀ ⊗ₘ K).map (fun q : α × Ω₁ × Ω₂ ↦ (q.1, q.2.1))),
      IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (h_cond p.1 p.2 x₂))) ∧
      Integrable (fun x₂ ↦ h_cond p.1 p.2 x₂) μ₂) := by
  intro h_cond
  have hassoc : Measurable (fun q : (α × Ω₁) × Ω₂ ↦ (q.1.1, (q.1.2, q.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hh_reassoc : Measurable (Function.uncurry fun (p : α × Ω₁) (x₂ : Ω₂) ↦ h p.1 (p.2, x₂)) :=
    hh_meas.comp hassoc
  have hh_sec : ∀ a x₁, Measurable (fun x₂ ↦ h a (x₁, x₂)) :=
    fun a x₁ ↦ hh_reassoc.comp (measurable_prodMk_left (x := (a, x₁)))
  have hcond_nn : ∀ a x₁ x₂, 0 ≤ h_cond a x₁ x₂ := fun a x₁ x₂ ↦
    div_nonneg (hh_nonneg a _) (integral_nonneg fun _ ↦ hh_nonneg a _)
  have hmarg_meas : Measurable (Function.uncurry fun a x₁ ↦ ∫ t, h a (x₁, t) ∂μ₂) :=
    hh_reassoc.stronglyMeasurable.integral_prod_right'.measurable
  have hcond_meas : Measurable (Function.uncurry fun (p : α × Ω₁) (x₂ : Ω₂) ↦ h_cond p.1 p.2 x₂) :=
    hh_reassoc.div (hmarg_meas.comp measurable_fst)
  have hle_one : ∀ a x₁, (∫⁻ x₂, ENNReal.ofReal (h_cond a x₁ x₂) ∂μ₂) ≤ 1 := by
    intro a x₁
    set c : ℝ := ∫ t, h a (x₁, t) ∂μ₂
    rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ hh_nonneg a _ : 0 ≤ c) with hc0 | hc_pos
    · simp [show ∀ x₂, h_cond a x₁ x₂ = 0 from fun x₂ ↦ by simp [h_cond, ← hc0]]
    · have hint : Integrable (fun t ↦ h a (x₁, t)) μ₂ := by
        by_contra hni; simp [integral_undef hni] at hc_pos
      have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ₂ fun _ ↦ hh_nonneg a _)
      have hdiv : ∀ x₂, ENNReal.ofReal (h_cond a x₁ x₂) =
          ENNReal.ofReal (h a (x₁, x₂)) / ENNReal.ofReal c :=
        fun _ ↦ ENNReal.ofReal_div_of_pos hc_pos
      simp_rw [hdiv, div_eq_mul_inv]
      rw [lintegral_mul_const _ (hh_sec a x₁).ennreal_ofReal, ← hof, ← div_eq_mul_inv]
      exact ENNReal.div_self_le_one
  let κ : Kernel (α × Ω₁) Ω₂ :=
    { toFun := fun p ↦ μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (h_cond p.1 p.2 x₂))
      measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
        simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
        exact Measurable.lintegral_prod_right' (ν := μ₂)
          ((hcond_meas.ennreal_ofReal).indicator (hA.preimage measurable_snd)) }
  have hκ_fin : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun p ↦ by
    dsimp [κ]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hle_one _ _⟩⟩
  let ν : Measure (α × Ω₁ × Ω₂) := P₀ ⊗ₘ K
  let U : α × Ω₁ × Ω₂ → α × Ω₁ := fun q ↦ (q.1, q.2.1)
  let V : α × Ω₁ × Ω₂ → Ω₂ := fun q ↦ q.2.2
  have hU : Measurable U := measurable_fst.prodMk measurable_snd.fst
  have hV : Measurable V := measurable_snd.snd
  have hdisint : ν.map (fun q ↦ (U q, V q)) = (ν.map U) ⊗ₘ κ := by
    refine Measure.ext_prod fun {B A₂} hB hA₂ ↦ ?_
    rw [Measure.map_apply (hU.prodMk hV) (hB.prod hA₂), Measure.compProd_apply_prod hB hA₂,
      setLIntegral_map hB (Kernel.measurable_coe κ hA₂) hU]
    have hpre1 : (fun q ↦ (U q, V q)) ⁻¹' (B ×ˢ A₂) =
        {q | (q.1, q.2.1) ∈ B ∧ q.2.2 ∈ A₂} := by ext q; simp [U, V]
    have hmeas1 : MeasurableSet {q : α × Ω₁ × Ω₂ | (q.1, q.2.1) ∈ B ∧ q.2.2 ∈ A₂} :=
      (hB.preimage hU).inter (hA₂.preimage hV)
    have hind1 : Measurable
        ({q : α × Ω₁ × Ω₂ | (q.1, q.2.1) ∈ B ∧ q.2.2 ∈ A₂}.indicator (1 : α × Ω₁ × Ω₂ → ℝ≥0∞)) :=
      measurable_const.indicator hmeas1
    have hmeas2 : Measurable (fun q : α × Ω₁ × Ω₂ ↦ (U ⁻¹' B).indicator (fun q ↦ κ (U q) A₂) q) :=
      ((Kernel.measurable_coe κ hA₂).comp hU).indicator (hB.preimage hU)
    rw [hpre1, ← lintegral_indicator_one hmeas1, Measure.lintegral_compProd hind1,
      ← lintegral_indicator (hB.preimage hU), Measure.lintegral_compProd hmeas2]
    refine lintegral_congr fun a ↦ ?_
    have hfa : Measurable (fun x : Ω₁ × Ω₂ ↦ ENNReal.ofReal (h a x)) :=
      (hh_meas.comp (measurable_prodMk_left (x := a))).ennreal_ofReal
    have hK_tot : (∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) ∂μ₂ ∂μ₁) = 1 := by
      have h1 : K a Set.univ = 1 := measure_univ
      rwa [hK_dens a, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_prod _ hfa.aemeasurable] at h1
    have hae_x₁ : ∀ᵐ x₁ ∂μ₁, (∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) ∂μ₂) < ∞ :=
      ae_lt_top (Measurable.lintegral_prod_right' (ν := μ₂) hfa)
        (by rw [hK_tot]; exact ENNReal.one_ne_top)
    have hK_prod : ∀ (g : Ω₁ × Ω₂ → ℝ≥0∞), Measurable g →
        (∫⁻ x, g x ∂(K a)) =
          ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) * g (x₁, x₂) ∂μ₂ ∂μ₁ := fun g hg ↦ by
      rw [hK_dens a, lintegral_withDensity_eq_lintegral_mul _ hfa hg,
        lintegral_prod _ (hfa.mul hg).aemeasurable]
      rfl
    rw [hK_prod
          (fun b : Ω₁ × Ω₂ ↦ {q : α × Ω₁ × Ω₂ | (q.1, q.2.1) ∈ B ∧ q.2.2 ∈ A₂}.indicator 1 (a, b))
          (hind1.comp (measurable_prodMk_left (x := a))),
      hK_prod (fun b : Ω₁ × Ω₂ ↦ (U ⁻¹' B).indicator (fun q ↦ (κ (U q)) A₂) (a, b))
        (hmeas2.comp (measurable_prodMk_left (x := a)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_x₁] with x₁ hx₁_fin
    by_cases hx₁ : (a, x₁) ∈ B
    · have hL : (∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) *
          {q : α × Ω₁ × Ω₂ | (q.1, q.2.1) ∈ B ∧ q.2.2 ∈ A₂}.indicator 1 (a, x₁, x₂) ∂μ₂) =
          ∫⁻ x₂ in A₂, ENNReal.ofReal (h a (x₁, x₂)) ∂μ₂ := by
        rw [← lintegral_indicator hA₂]
        exact lintegral_congr fun x₂ ↦ by by_cases hx₂ : x₂ ∈ A₂ <;> simp [hx₁, hx₂]
      have hR : (∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) *
          (U ⁻¹' B).indicator (fun q ↦ (κ (U q)) A₂) (a, x₁, x₂) ∂μ₂) =
          (∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) ∂μ₂) * κ (a, x₁) A₂ := by
        rw [← lintegral_mul_const _ (hh_sec a x₁).ennreal_ofReal]
        exact lintegral_congr fun x₂ ↦ by simp [U, hx₁]
      rw [hL, hR]
      set I₁ : ℝ≥0∞ := ∫⁻ x₂, ENNReal.ofReal (h a (x₁, x₂)) ∂μ₂
      rcases eq_or_ne I₁ 0 with hI0 | hI_ne0
      · have hle0 := (setLIntegral_le_lintegral A₂
          (fun x₂ ↦ ENNReal.ofReal (h a (x₁, x₂)))).trans_eq hI0
        rw [hI0]; simp [nonpos_iff_eq_zero.mp hle0]
      · have hint : Integrable (fun x₂ ↦ h a (x₁, x₂)) μ₂ :=
          ⟨(hh_sec a x₁).aestronglyMeasurable, by
            rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ₂ fun _ ↦ hh_nonneg a _)]
            exact hx₁_fin⟩
        have hI_eq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ₂ fun _ ↦ hh_nonneg a _)
        have hc_pos : 0 < ∫ t, h a (x₁, t) ∂μ₂ := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ₂ fun _ ↦ hh_nonneg a _)
            (hh_sec a x₁).aestronglyMeasurable]
          exact ENNReal.toReal_pos hI_ne0 hx₁_fin.ne
        dsimp [κ]; rw [withDensity_apply _ hA₂]
        have hdiv : ∀ x₂, ENNReal.ofReal (h_cond a x₁ x₂) =
            ENNReal.ofReal (h a (x₁, x₂)) / I₁ :=
          fun _ ↦ by rw [ENNReal.ofReal_div_of_pos hc_pos, hI_eq]
        simp_rw [hdiv, div_eq_mul_inv]
        rw [lintegral_mul_const _ (hh_sec a x₁).ennreal_ofReal, ← div_eq_mul_inv,
          ENNReal.mul_div_cancel hI_ne0 hx₁_fin.ne]
    · simp [hx₁, U]
  have hc_ae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hU hV hdisint
  refine ⟨hcond_nn, hc_ae, ?_⟩
  filter_upwards [hc_ae] with p hp
  have hprob : IsProbabilityMeasure (κ p) := hp ▸ inferInstance
  refine ⟨hprob, ⟨(hcond_meas.comp (measurable_prodMk_left (x := p))).aestronglyMeasurable, ?_⟩⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ₂ fun _ ↦ hcond_nn p.1 p.2 _)]
  have huniv : κ p Set.univ = 1 := measure_univ
  dsimp [κ] at huniv
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  rw [huniv]; exact ENNReal.one_lt_top

private lemma paramCondDistrib_ae_eq_withDensity
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (f : Θ → Ω₁ × Ω₂ → ℝ)
    (hf_meas : Measurable (Function.uncurry fun θ (x : Ω₁ × Ω₂) ↦ f θ x))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR_dens : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    ∀ᵐ ω ∂(extendedJointMeasure R n Q),
      paramCondDistrib R Q (paramProj ω, futureFst ω) =
        μ₂.withDensity (fun x₂ ↦
          ENNReal.ofReal (paramCondDensity μ₂ f (paramProj ω) (futureFst ω) x₂)) ∧
      IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦
        ENNReal.ofReal (paramCondDensity μ₂ f (paramProj ω) (futureFst ω) x₂))) ∧
      Integrable (fun x₂ ↦ paramCondDensity μ₂ f (paramProj ω) (futureFst ω) x₂) μ₂ := by
  have hmain := condDistrib_ae_eq_withDensity_of_bivariate_density Q R μ₁ μ₂ f hf_meas hf_nonneg
    hR_dens
  have hmap : (extendedJointMeasure R n Q).map (fun ω ↦ (paramProj ω, futureFst ω)) =
      (Q ⊗ₘ R).map (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) := by
    rw [show (fun ω ↦ (paramProj ω, futureFst ω)) =
      (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) ∘ fun ω ↦ (paramProj ω, futureProj ω) from rfl,
      ← Measure.map_map (measurable_fst.prodMk measurable_snd.fst)
        (measurable_paramProj.prodMk measurable_futureProj),
      extendedJointMeasure_map_paramProj_futureProj]
  have hae_map : ∀ᵐ p ∂((extendedJointMeasure R n Q).map (fun ω ↦ (paramProj ω, futureFst ω))),
      paramCondDistrib R Q p =
        μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (paramCondDensity μ₂ f p.1 p.2 x₂)) ∧
      IsProbabilityMeasure
        (μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (paramCondDensity μ₂ f p.1 p.2 x₂))) ∧
      Integrable (fun x₂ ↦ paramCondDensity μ₂ f p.1 p.2 x₂) μ₂ := by
    rw [hmap]
    filter_upwards [hmain.2.1, hmain.2.2] with p hp1 hp2
    exact ⟨hp1, hp2.1, hp2.2⟩
  exact ae_of_ae_map (measurable_paramProj.prodMk measurable_futureFst).aemeasurable hae_map

private lemma bayesCondDistrib_ae_eq_withDensity
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (μ₁ : Measure Ω₁) [SigmaFinite μ₁] (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (f : Θ → Ω₁ × Ω₂ → ℝ)
    (hf_meas : Measurable (Function.uncurry fun θ (x : Ω₁ × Ω₂) ↦ f θ x))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR_dens : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ)
    (hr_meas : Measurable (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (θ : Θ) ↦ r_post x' θ))
    (hr_nonneg : ∀ x' θ, 0 ≤ r_post x' θ)
    (hpost_dens : ∀ x', R_post x' = Q.withDensity (fun θ ↦ ENNReal.ofReal (r_post x' θ))) :
    ∀ᵐ ω ∂(extendedJointMeasure R n Q),
      bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω) =
        μ₂.withDensity (fun x₂ ↦
          ENNReal.ofReal (bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) x₂)) ∧
      IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦
        ENNReal.ofReal (bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) x₂))) ∧
      Integrable (fun x₂ ↦
        bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) x₂) μ₂ := by
  let bj : (Fin n → Ω₁ × Ω₂) → Ω₁ × Ω₂ → ℝ :=
    fun x' x ↦ bayesJointDensity n Q r_post f x' x.1 x.2
  have hbj_meas : Measurable (Function.uncurry bj) :=
    (((hf_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  have hmain := condDistrib_ae_eq_withDensity_of_bivariate_density (priorPredictive R n Q)
    (posteriorPredictive R R_post) μ₁ μ₂ bj hbj_meas
    (fun x' x ↦ integral_nonneg fun θ ↦ mul_nonneg (hf_nonneg θ x) (hr_nonneg x' θ))
    (posteriorPredictive_eq_withDensity_bayesJointDensity R n Q R_post μ₁ μ₂ f hf_meas hf_nonneg
      hR_dens r_post hr_meas hr_nonneg hpost_dens)
  have hmap : (extendedJointMeasure R n Q).map (fun ω ↦ (sampleProj ω, futureFst ω)) =
      ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post).map
        (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ (q.1, q.2.1)) := by
    rw [show (fun ω ↦ (sampleProj ω, futureFst ω)) =
      (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ (q.1, q.2.1)) ∘
        fun ω ↦ (sampleProj ω, futureProj ω) from rfl,
      ← Measure.map_map (measurable_fst.prodMk measurable_snd.fst)
        (measurable_sampleProj.prodMk measurable_futureProj),
      extendedJointMeasure_map_sampleProj_futureProj R n Q R_post hpost]
  have hae_map : ∀ᵐ q ∂((extendedJointMeasure R n Q).map (fun ω ↦ (sampleProj ω, futureFst ω))),
      bayesCondDistrib R n Q R_post q =
        μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (bayesCondDensity n Q μ₂ r_post f q.1 q.2 x₂)) ∧
      IsProbabilityMeasure
        (μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (bayesCondDensity n Q μ₂ r_post f q.1 q.2 x₂))) ∧
      Integrable (fun x₂ ↦ bayesCondDensity n Q μ₂ r_post f q.1 q.2 x₂) μ₂ := by
    rw [hmap]
    filter_upwards [hmain.2.1, hmain.2.2] with q hq1 hq2
    exact ⟨hq1, hq2.1, hq2.2⟩
  exact ae_of_ae_map (measurable_sampleProj.prodMk measurable_futureFst).aemeasurable hae_map

private noncomputable def densityKernel {n : ℕ} (μ₂ : Measure Ω₂) [SFinite μ₂]
    (m : (Fin n → Ω₁ × Ω₂) → Ω₁ → Ω₂ → ℝ)
    (hm_meas : Measurable (Function.uncurry fun (p : (Fin n → Ω₁ × Ω₂) × Ω₁) (x₂ : Ω₂) ↦
      m p.1 p.2 x₂)) :
    Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂ where
  toFun p := μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (m p.1 p.2 x₂))
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    exact Measurable.lintegral_prod_right' (ν := μ₂)
      ((hm_meas.ennreal_ofReal).indicator (hA.preimage measurable_snd))

/-- **Theorem 2 (lines 305–317)**: On any countably generated standard Borel space $\Omega_2$,
the posterior predictive conditional density ${f_{n,x'}^*}^{X_2 \mid X_1 = x_1}$ achieves
$L^1(\mu_2)$-squared Bayes risk within the universal factor $4$ of the infimum over all
conditional density estimators $m$. -/
theorem bayesCondDensity_l1_sq_quasi_optimal
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (μ₁ : Measure Ω₁) [SigmaFinite μ₁] (μ₂ : Measure Ω₂) [SigmaFinite μ₂]
    (f : Θ → Ω₁ × Ω₂ → ℝ)
    (hf_meas : Measurable (Function.uncurry fun θ (x : Ω₁ × Ω₂) ↦ f θ x))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR_dens : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x)))
    (r_post : (Fin n → Ω₁ × Ω₂) → Θ → ℝ)
    (hr_meas : Measurable (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (θ : Θ) ↦ r_post x' θ))
    (hr_nonneg : ∀ x' θ, 0 ≤ r_post x' θ)
    (hpost_dens : ∀ x', R_post x' = Q.withDensity (fun θ ↦ ENNReal.ofReal (r_post x' θ)))
    (m : (Fin n → Ω₁ × Ω₂) → Ω₁ → Ω₂ → ℝ)
    (hm_meas : Measurable (Function.uncurry fun (p : (Fin n → Ω₁ × Ω₂) × Ω₁) (x₂ : Ω₂) ↦
      m p.1 p.2 x₂))
    (hm_nonneg : ∀ x' x₁ x₂, 0 ≤ m x' x₁ x₂)
    (hm_prob : ∀ x' x₁, (∫⁻ x₂, ENNReal.ofReal (m x' x₁ x₂) ∂μ₂) = 1) :
    ∫ ω, (∫ t, |bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) t -
      paramCondDensity μ₂ f (paramProj ω) (futureFst ω) t| ∂μ₂) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    4 * ∫ ω, (∫ t, |m (sampleProj ω) (futureFst ω) t -
      paramCondDensity μ₂ f (paramProj ω) (futureFst ω) t| ∂μ₂) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  let M_est := densityKernel μ₂ m hm_meas
  have hM_markov : IsMarkovKernel M_est := ⟨fun p ↦ ⟨by
    dsimp [M_est, densityKernel]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hm_prob p.1 p.2⟩⟩
  have hae_param := paramCondDistrib_ae_eq_withDensity R n Q μ₁ μ₂ f hf_meas hf_nonneg hR_dens
  have hae_bayes := bayesCondDistrib_ae_eq_withDensity R n Q R_post hpost μ₁ μ₂ f hf_meas
    hf_nonneg hR_dens r_post hr_meas hr_nonneg hpost_dens
  have hparam_meas : ∀ θ x₁, Measurable (fun t ↦ paramCondDensity μ₂ f θ x₁ t) := fun θ x₁ ↦
    ((hf_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).comp
      (measurable_prodMk_left (x := (θ, x₁)))).div_const _
  have hbj_meas : Measurable (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) ↦
      bayesJointDensity n Q r_post f x' x.1 x.2) :=
    (((hf_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  have hbayes_meas : ∀ x' x₁, Measurable (fun t ↦ bayesCondDensity n Q μ₂ r_post f x' x₁ t) :=
    fun x' x₁ ↦ ((hbj_meas.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).comp
      (measurable_prodMk_left (x := (x', x₁)))).div_const _
  have hL : ∫ ω, (∫ t, |bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) t -
      paramCondDensity μ₂ f (paramProj ω) (futureFst ω) t| ∂μ₂) ^ 2
      ∂(extendedJointMeasure R n Q) =
      ∫ ω, tvDist (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω))
        (paramCondDistrib R Q (paramProj ω, futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_param, hae_bayes] with ω ⟨hp1, hp2, hp3⟩ ⟨hb1, hb2, hb3⟩
    have h1 : IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦
        ENNReal.ofReal (bayesCondDensity n Q μ₂ r_post f (sampleProj ω) (futureFst ω) x₂))) := hb2
    have h2 : IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦
        ENNReal.ofReal (paramCondDensity μ₂ f (paramProj ω) (futureFst ω) x₂))) := hp2
    rw [hb1, hp1, scheffe_tv_eq_integral_abs μ₂ (hbayes_meas _ _) (hparam_meas _ _)
      (fun _ ↦ div_nonneg (integral_nonneg fun θ ↦ mul_nonneg (hf_nonneg θ _) (hr_nonneg _ θ))
        (integral_nonneg fun _ ↦
          integral_nonneg fun θ ↦ mul_nonneg (hf_nonneg θ _) (hr_nonneg _ θ)))
      (fun _ ↦ div_nonneg (hf_nonneg _ _) (integral_nonneg fun _ ↦ hf_nonneg _ _))
      hb3 hp3 rfl rfl]
  have hR : ∫ ω, (∫ t, |m (sampleProj ω) (futureFst ω) t -
      paramCondDensity μ₂ f (paramProj ω) (futureFst ω) t| ∂μ₂) ^ 2
      ∂(extendedJointMeasure R n Q) =
      ∫ ω, tvDist (M_est (sampleProj ω, futureFst ω))
        (paramCondDistrib R Q (paramProj ω, futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_param] with ω ⟨hp1, hp2, hp3⟩
    have h1 : IsProbabilityMeasure (μ₂.withDensity (fun x ↦
        ENNReal.ofReal (m (sampleProj ω) (futureFst ω) x))) :=
      hM_markov.isProbabilityMeasure (sampleProj ω, futureFst ω)
    have h2 : IsProbabilityMeasure (μ₂.withDensity (fun x₂ ↦
        ENNReal.ofReal (paramCondDensity μ₂ f (paramProj ω) (futureFst ω) x₂))) := hp2
    have hm_sec : Measurable (fun t ↦ m (sampleProj ω) (futureFst ω) t) :=
      hm_meas.comp (measurable_prodMk_left (x := (sampleProj ω, futureFst ω)))
    have hm_int : Integrable (fun t ↦ m (sampleProj ω) (futureFst ω) t) μ₂ :=
      ⟨hm_sec.aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ₂ fun _ ↦ hm_nonneg _ _ _), hm_prob]
           exact ENNReal.one_lt_top⟩
    have hM_eq : M_est (sampleProj ω, futureFst ω) =
        μ₂.withDensity (fun x ↦ ENNReal.ofReal (m (sampleProj ω) (futureFst ω) x)) := rfl
    rw [hM_eq, hp1, scheffe_tv_eq_integral_abs μ₂ hm_sec
      (hparam_meas _ _) (fun _ ↦ hm_nonneg _ _ _)
      (fun _ ↦ div_nonneg (hf_nonneg _ _) (integral_nonneg fun _ ↦ hf_nonneg _ _))
      hm_int hp3 rfl rfl]
  rw [hL, hR]
  exact bayesCondDistrib_tv_sq_quasi_optimal R n Q R_post hpost M_est

end ConditionalDensity

/-! ### Section 5 & Theorem 3: Bayes Estimation of the Conditional Distribution Function -/

section ConditionalCDF

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

/-- True conditional distribution function
$F_\theta(x_1, t) = P_\theta(X_2 \le t \mid X_1 = x_1)$
$= R_\theta^{\pi_2 \mid \pi_1 = x_1}((-\infty, t])$ (line 323). -/
@[expose] noncomputable def paramCondCDF (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (θ : Θ) (x₁ : Ω₁) (t : ℝ) : ℝ :=
  (paramCondDistrib R Q (θ, x₁)).real (Set.Iic t)

/-- Posterior predictive conditional distribution function
$F_n^*(x', x_1, t) = ({R_{n,x'}^*}^R)^{\pi_2 \mid \pi_1 = x_1}((-\infty, t])$ (line 349). -/
@[expose] noncomputable def bayesCondCDF (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (x' : Fin n → Ω₁ × ℝ) (x₁ : Ω₁) (t : ℝ) : ℝ :=
  (bayesCondDistrib R n Q R_post (x', x₁)).real (Set.Iic t)

lemma paramCondCDF_eq_cdf (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (θ : Θ) (x₁ : Ω₁) (t : ℝ) :
    paramCondCDF R Q θ x₁ t = ProbabilityTheory.cdf (paramCondDistrib R Q (θ, x₁)) t :=
  (ProbabilityTheory.cdf_eq_real _ t).symm

lemma bayesCondCDF_eq_cdf (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (x' : Fin n → Ω₁ × ℝ) (x₁ : Ω₁) (t : ℝ) :
    bayesCondCDF R n Q R_post x' x₁ t =
      ProbabilityTheory.cdf (bayesCondDistrib R n Q R_post (x', x₁)) t :=
  (ProbabilityTheory.cdf_eq_real _ t).symm

/-- Conditional expectation of $F_\theta(x_1, t)$ given $(\pi', \pi_1)$ under $\Pi_n$ equals
$F_n^*(x', x_1, t)$ almost everywhere. -/
theorem condExp_paramCondCDF_eq
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post) (t : ℝ) :
    (extendedJointMeasure R n Q)[
      fun ω ↦ paramCondCDF R Q (paramProj ω) (futureFst ω) t |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[
      extendedJointMeasure R n Q]
      fun ω ↦ bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t :=
  condExp_paramCondDistrib_real_eq R n Q R_post hpost measurableSet_Iic

/-- **Theorem 3 (pointwise $L^2(\Pi_n)$ Bayes optimality)**: For every threshold $t \in \mathbb{R}$
and every Markov kernel estimator $M$, $F_n^*(x', x_1, t) = M_n^*(x', x_1, (-\infty, t])$
minimizes the pointwise squared-error Bayes risk under $\Pi_n$. -/
theorem bayesCondCDF_pointwise_optimal
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × ℝ) × Ω₁) ℝ) [IsMarkovKernel M] (t : ℝ) :
    ∫ ω, (bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    ∫ ω, ((M (sampleProj ω, futureFst ω)).real (Set.Iic t) -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t) ^ 2
      ∂(extendedJointMeasure R n Q) :=
  bayesCondDistrib_pointwise_optimal R n Q R_post hpost M measurableSet_Iic

/-- On any two-point support $\{a, b\} \subset \mathbb{R}$ ($a < b$), Kolmogorov distance
between probability measures equals $|\mu((-\infty, a]) - \nu((-\infty, a])|$. -/
lemma kolmogorov_two_point_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a < b) (hμ : μ ({a, b}ᶜ) = 0) (hν : ν ({a, b}ᶜ) = 0) :
    (⨆ t : ℝ, |μ.real (Set.Iic t) - ν.real (Set.Iic t)|) =
      |μ.real (Set.Iic a) - ν.real (Set.Iic a)| := by
  have hab_m : MeasurableSet ({a, b} : Set ℝ) := (measurableSet_singleton b).insert a
  have hreal_inter : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      ρ ({a, b}ᶜ) = 0 → ∀ t : ℝ, ρ.real (Set.Iic t) = ρ.real ({a, b} ∩ Set.Iic t) := by
    intro ρ _ hρ t
    have hsplit : ρ (Set.Iic t) = ρ (Set.Iic t ∩ {a, b}) + ρ (Set.Iic t \ {a, b}) :=
      (measure_inter_add_sdiff (Set.Iic t) hab_m).symm
    have h0 : ρ (Set.Iic t \ {a, b}) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hρ
    rw [measureReal_def, measureReal_def, hsplit, h0, add_zero, Set.inter_comm]
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ |μ.real (Set.Iic t) - ν.real (Set.Iic t)|) :=
    ⟨2, by rintro _ ⟨t, rfl⟩; rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := μ) (s := Set.Iic t),
        measureReal_nonneg (μ := ν) (s := Set.Iic t),
        (measureReal_mono (Set.subset_univ (Set.Iic t)) (μ := μ)).trans_eq probReal_univ,
        (measureReal_mono (Set.subset_univ (Set.Iic t)) (μ := ν)).trans_eq probReal_univ]⟩
  refine le_antisymm (ciSup_le fun t ↦ ?_) (le_ciSup hbdd a)
  rw [hreal_inter μ hμ t, hreal_inter ν hν t, hreal_inter μ hμ a, hreal_inter ν hν a]
  by_cases hta : t < a
  · have h1 : ({a, b} : Set ℝ) ∩ Set.Iic t = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro (rfl | rfl) <;> linarith
    simp [h1]
  · push Not at hta
    by_cases htb : t < b
    · have heq : ∀ s : ℝ, a ≤ s → s < b → ({a, b} : Set ℝ) ∩ Set.Iic s = {a} := by
        intro s hsa hsb; ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]
        exact ⟨fun ⟨hx, hxs⟩ ↦ hx.elim id (fun h ↦ by linarith), fun h ↦ ⟨Or.inl h, h ▸ hsa⟩⟩
      rw [heq t hta htb, heq a le_rfl hab]
    · push Not at htb
      have h1 : ({a, b} : Set ℝ) ∩ Set.Iic t = {a, b} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx.elim (fun h ↦ h ▸ hta) (fun h ↦ h ▸ htb)⟩⟩
      have huniv : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ ({a, b}ᶜ) = 0 →
          ρ.real {a, b} = 1 := by
        intro ρ _ hρ
        have h := measureReal_add_measureReal_compl (μ := ρ) hab_m
        simp only [measureReal_def, hρ, ENNReal.toReal_zero, add_zero] at h
        rw [measureReal_def, h, ← measureReal_def, probReal_univ]
      rw [h1, huniv μ hμ, huniv ν hν]; simp

/-- **Theorem 3 (exact $L^\infty$-squared Bayes optimality on two-point supports)**: When the
conditional distributions are supported on $\{a, b\} \subset \mathbb{R}$, $F_n^*$ achieves exact
minimum $L^\infty$-squared (Kolmogorov) Bayes risk over all Markov kernel estimators $M$. -/
theorem bayesCondCDF_kolmogorov_sq_optimal_two_point
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × ℝ) × Ω₁) ℝ) [IsMarkovKernel M]
    {a b : ℝ} (hab : a < b)
    (hsupp_param : ∀ θ x₁, paramCondDistrib R Q (θ, x₁) ({a, b}ᶜ) = 0)
    (hsupp_bayes : ∀ x' x₁, bayesCondDistrib R n Q R_post (x', x₁) ({a, b}ᶜ) = 0)
    (hsupp_M : ∀ x' x₁, M (x', x₁) ({a, b}ᶜ) = 0) :
    ∫ ω, (⨆ t : ℝ, |bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    ∫ ω, (⨆ t : ℝ, |(M (sampleProj ω, futureFst ω)).real (Set.Iic t) -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  have h1 : ∀ ω, (⨆ t : ℝ, |bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2 =
      (bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) a -
        paramCondCDF R Q (paramProj ω) (futureFst ω) a) ^ 2 := fun ω ↦ by
    dsimp only [bayesCondCDF, paramCondCDF]
    rw [kolmogorov_two_point_eq _ _ hab (hsupp_bayes _ _) (hsupp_param _ _), sq_abs]
  have h2 : ∀ ω, (⨆ t : ℝ, |(M (sampleProj ω, futureFst ω)).real (Set.Iic t) -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2 =
      ((M (sampleProj ω, futureFst ω)).real (Set.Iic a) -
        paramCondCDF R Q (paramProj ω) (futureFst ω) a) ^ 2 := fun ω ↦ by
    dsimp only [paramCondCDF]
    rw [kolmogorov_two_point_eq _ _ hab (hsupp_M _ _) (hsupp_param _ _), sq_abs]
  simp_rw [h1, h2]
  exact bayesCondCDF_pointwise_optimal R n Q R_post hpost M a

/-- Kolmogorov distance between probability measures on $\mathbb{R}$ equals the countable
supremum over rational thresholds $q \in \mathbb{Q}$. -/
theorem kolmogorov_eq_iSup_rat (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (⨆ t : ℝ, |μ.real (Set.Iic t) - ν.real (Set.Iic t)|) =
      ⨆ q : ℚ, |μ.real (Set.Iic (q : ℝ)) - ν.real (Set.Iic (q : ℝ))| := by
  have hbdd : ∀ (ι : Type) (f : ι → ℝ),
      BddAbove (Set.range fun i ↦ |μ.real (Set.Iic (f i)) - ν.real (Set.Iic (f i))|) :=
    fun _ f ↦ ⟨2, by rintro _ ⟨i, rfl⟩; rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := μ) (s := Set.Iic (f i)),
        measureReal_nonneg (μ := ν) (s := Set.Iic (f i)),
        (measureReal_mono (Set.subset_univ (Set.Iic (f i))) (μ := μ)).trans_eq probReal_univ,
        (measureReal_mono (Set.subset_univ (Set.Iic (f i))) (μ := ν)).trans_eq probReal_univ]⟩
  refine le_antisymm (ciSup_le fun t ↦ ?_)
    (ciSup_le fun q ↦ le_ciSup (hbdd ℝ id) (q : ℝ))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hrc : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      Filter.Tendsto (fun k : ℕ ↦ ρ.real (Set.Iic (t + 1 / ((k : ℝ) + 1))))
        Filter.atTop (nhds (ρ.real (Set.Iic t))) := by
    intro ρ _
    have hinter : (⋂ k : ℕ, Set.Iic (t + 1 / ((k : ℝ) + 1))) = Set.Iic t := by
      ext x; simp only [Set.mem_iInter, Set.mem_Iic]
      refine ⟨fun hx ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_,
        fun hxt k ↦ le_add_of_le_of_nonneg hxt (by positivity)⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 / ((k : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hk_pos]; have := (div_lt_iff₀ hδ).mp hk; nlinarith
      linarith [hx k]
    have hanti : Antitone (fun k : ℕ ↦ Set.Iic (t + 1 / ((k : ℝ) + 1))) := fun i j hij ↦ by
      refine Set.Iic_subset_Iic.mpr ?_
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
      linarith [div_le_div_of_nonneg_left zero_le_one hi hij']
    have htend := tendsto_measure_iInter_atTop (μ := ρ)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
    rw [hinter] at htend
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp htend
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hrc μ) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hrc ν) (ε / 2) (half_pos hε)
  let k := max N₁ N₂
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (show t < t + 1 / ((k : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  have hq_approx : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      |ρ.real (Set.Iic (t + 1 / ((k : ℝ) + 1))) - ρ.real (Set.Iic t)| < ε / 2 →
      |ρ.real (Set.Iic (q : ℝ)) - ρ.real (Set.Iic t)| < ε / 2 := by
    intro ρ _ hkρ
    have hle1 : ρ.real (Set.Iic t) ≤ ρ.real (Set.Iic (q : ℝ)) :=
      measureReal_mono (Set.Iic_subset_Iic.mpr hq_lo.le)
    have hle2 : ρ.real (Set.Iic (q : ℝ)) ≤ ρ.real (Set.Iic (t + 1 / ((k : ℝ) + 1))) :=
      measureReal_mono (Set.Iic_subset_Iic.mpr hq_hi.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    rw [abs_of_nonneg (sub_nonneg.mpr (hle1.trans hle2))] at hkρ
    linarith
  have hq_μ := hq_approx μ (by simpa [Real.dist_eq] using hN₁ k (le_max_left N₁ N₂))
  have hq_ν := hq_approx ν (by simpa [Real.dist_eq] using hN₂ k (le_max_right N₁ N₂))
  have htri1 := abs_sub_le (μ.real (Set.Iic t)) (μ.real (Set.Iic (q : ℝ))) (ν.real (Set.Iic t))
  have htri2 := abs_sub_le
    (μ.real (Set.Iic (q : ℝ))) (ν.real (Set.Iic (q : ℝ))) (ν.real (Set.Iic t))
  have hswap := abs_sub_comm (μ.real (Set.Iic t)) (μ.real (Set.Iic (q : ℝ)))
  have hq_le := le_ciSup (hbdd ℚ (fun r : ℚ ↦ (r : ℝ))) q
  linarith

/-- **Theorem 3 (universal $L^\infty$-squared / Kolmogorov quasi-optimality)**:
The posterior predictive conditional distribution function $F_n^*(x', x_1, t) =
({R_{n,x'}^*}^R)^{\pi_2 \mid \pi_1 = x_1}((-\infty, t])$ achieves $L^\infty$-squared (Kolmogorov)
Bayes risk within the universal factor $4$ of the infimum over all Markov kernel estimators $M$. -/
theorem bayesCondCDF_kolmogorov_sq_quasi_optimal
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × ℝ) × Ω₁) ℝ) [IsMarkovKernel M] :
    ∫ ω, (⨆ t : ℝ, |bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    4 * ∫ ω, (⨆ t : ℝ, |(M (sampleProj ω, futureFst ω)).real (Set.Iic t) -
      paramCondCDF R Q (paramProj ω) (futureFst ω) t|) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  let P := extendedJointMeasure R n Q
  let Y : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ → (Fin n → Ω₁ × ℝ) × Ω₁ :=
    fun ω ↦ (sampleProj ω, futureFst ω)
  have hY : Measurable Y := measurable_sampleProj.prodMk measurable_futureFst
  have hL_rew : ∀ ω,
      (⨆ t : ℝ, |bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) t -
        paramCondCDF R Q (paramProj ω) (futureFst ω) t|) =
      ⨆ q : ℚ, |bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) (q : ℝ) -
        paramCondCDF R Q (paramProj ω) (futureFst ω) (q : ℝ)| :=
    fun ω ↦ kolmogorov_eq_iSup_rat (bayesCondDistrib R n Q R_post _) (paramCondDistrib R Q _)
  have hR_rew : ∀ ω,
      (⨆ t : ℝ, |(M (sampleProj ω, futureFst ω)).real (Set.Iic t) -
        paramCondCDF R Q (paramProj ω) (futureFst ω) t|) =
      ⨆ q : ℚ, |(M (sampleProj ω, futureFst ω)).real (Set.Iic (q : ℝ)) -
        paramCondCDF R Q (paramProj ω) (futureFst ω) (q : ℝ)| :=
    fun ω ↦ kolmogorov_eq_iSup_rat (M _) (paramCondDistrib R Q _)
  simp_rw [hL_rew, hR_rew]
  exact l2_countable_sup_quasi_optimal (ι := ℚ) P hY.comap_le
    (fun q ω ↦ paramCondCDF R Q (paramProj ω) (futureFst ω) (q : ℝ))
    (fun q ω ↦ (M (sampleProj ω, futureFst ω)).real (Set.Iic (q : ℝ)))
    (fun q ω ↦ bayesCondCDF R n Q R_post (sampleProj ω) (futureFst ω) (q : ℝ))
    (fun _ ↦ (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal.comp
      (measurable_paramProj.prodMk measurable_futureFst))
    (fun _ ↦ (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal.comp hY)
    (fun _ ↦ (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal.comp hY)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun q ↦ condExp_paramCondDistrib_real_sub_eq R n Q R_post hpost M measurableSet_Iic)

end ConditionalCDF

end Papers.arxiv_2110_13427
