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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2110_13427.Framework

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Bayes Estimator of a Regression Curve

This module formalizes Section 6 (Bayes estimator of a regression curve) of
A. G. Nogales, *Optimal Bayesian Estimation of a Regression Curve, a Conditional Density and a
Conditional Distribution* (`arXiv:2110.13427v1`).

## Main declarations

- `Papers.arxiv_2110_13427.paramRegressionCurve`: the true regression curve
  $r_\theta(x_1) := E_\theta(X_2 \mid X_1 = x_1)$ defined via the regular conditional distribution
  under $Q \otimes R$.
- `Papers.arxiv_2110_13427.bayesRegressionCurve`: the posterior predictive regression curve
  $m_n^*(x', x_1) := E_{{R_{n,x'}^*}^R}(\pi_2 \mid \pi_1 = x_1)$ defined via the regular
  conditional distribution under $\beta_{12,n,Q}^* \otimes {R_n^*}^R$.
- `Papers.arxiv_2110_13427.condExp_futureSnd_ae_eq_bayesRegressionCurve`,
  `Papers.arxiv_2110_13427.condExp_paramRegressionCurve_ae_eq_bayesRegressionCurve`:
  tower and conditional expectation identities identifying $m_n^*(\pi', \pi_1)$ with both
  $E_{\Pi_n}(\pi_2 \mid \pi', \pi_1)$ and $E_{\Pi_n}(r_q(\pi_1) \mid \pi', \pi_1)$.
- `Papers.arxiv_2110_13427.bayesRegressionCurve_pythagoras`,
  `Papers.arxiv_2110_13427.bayesRegressionCurve_isBayesEstimator`,
  `Papers.arxiv_2110_13427.bayesRegressionCurve_ae_unique`,
  `Papers.arxiv_2110_13427.bayesRisk_regressionCurve_eq_iterated`:
  Theorem 4 (Pythagorean excess risk identity, quadratic Bayes optimality of $m_n^*$, almost
  everywhere uniqueness, and frequentist-to-Bayesian risk decomposition).
- `Papers.arxiv_2110_13427.bayesRegressionCurve_ae_eq_integral_div`:
  density quotient representation of $m_n^*(x', x_1)$ when $R_\theta$ and $R_{n,x'}^*$ admit
  densities with respect to $\mu_1 \times \mu_2$ and $Q$.

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 6 (`Bayes estimator of a
  regression curve`, lines 355–394), including Theorem 4 (lines 377–381) and the
  density Remark (lines 384–393).

## Formalization notes

None in Section 6; see `README.md` (`## Formalization Notes`) for notes on other sections.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_13427

section RegressionCurveDefs

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

/-- The regression curve $r_\theta(x_1) := E_\theta(X_2 \mid X_1 = x_1)$ of $X_2$ given $X_1 = x_1$
under the joint experiment measure $Q \otimes R$. -/
noncomputable def paramRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂, x₂ ∂(condDistrib (fun p : Θ × Ω₁ × ℝ ↦ p.2.2) (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1))
    (Q ⊗ₘ R) (θ, x₁))

/-- The Bayes regression curve $m_n^*(x', x_1) := E_{{R_{n,x'}^*}^R}(\pi_2 \mid \pi_1 = x_1)$
with respect to the posterior predictive distribution ${R_{n,x'}^*}^R$. -/
noncomputable def bayesRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (x' : Fin n → Ω₁ × ℝ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂, x₂ ∂(condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
    (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))
    ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post) (x', x₁))

lemma paramRegressionCurve_apply (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (θ : Θ) (x₁ : Ω₁) :
    paramRegressionCurve R Q θ x₁ =
      ∫ x₂, x₂ ∂(condDistrib (fun p : Θ × Ω₁ × ℝ ↦ p.2.2) (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1))
        (Q ⊗ₘ R) (θ, x₁)) := by
  unfold paramRegressionCurve
  rfl

lemma bayesRegressionCurve_apply (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (x' : Fin n → Ω₁ × ℝ) (x₁ : Ω₁) :
    bayesRegressionCurve R n Q R_post x' x₁ =
      ∫ x₂, x₂ ∂(condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))
        ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post) (x', x₁)) := by
  unfold bayesRegressionCurve
  rfl

/-- Joint strong measurability of `(θ, x₁) ↦ paramRegressionCurve R Q θ x₁`. -/
lemma stronglyMeasurable_uncurry_paramRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    StronglyMeasurable (Function.uncurry (paramRegressionCurve R Q)) := by
  have h : Function.uncurry (paramRegressionCurve R Q) = fun p : Θ × Ω₁ ↦ ∫ x₂, Prod.snd (p, x₂)
      ∂(condDistrib (fun q : Θ × Ω₁ × ℝ ↦ q.2.2) (fun q : Θ × Ω₁ × ℝ ↦ (q.1, q.2.1))
        (Q ⊗ₘ R) p) := by
    ext ⟨θ, x₁⟩
    exact paramRegressionCurve_apply R Q θ x₁
  rw [h]
  exact StronglyMeasurable.integral_condDistrib measurable_snd.stronglyMeasurable

/-- Joint strong measurability of `(x', x₁) ↦ bayesRegressionCurve R n Q R_post x' x₁`. -/
lemma stronglyMeasurable_uncurry_bayesRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post] :
    StronglyMeasurable (Function.uncurry (bayesRegressionCurve R n Q R_post)) := by
  have h : Function.uncurry (bayesRegressionCurve R n Q R_post) =
      fun p : (Fin n → Ω₁ × ℝ) × Ω₁ ↦ ∫ x₂, Prod.snd (p, x₂)
        ∂(condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
          (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))
          ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post) p) := by
    ext ⟨x', x₁⟩
    exact bayesRegressionCurve_apply R n Q R_post x' x₁
  rw [h]
  exact StronglyMeasurable.integral_condDistrib measurable_snd.stronglyMeasurable

end RegressionCurveDefs

section ConditionalExpectation

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

private lemma condDistrib_futureSnd_ae_eq (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post) :
    condDistrib (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n))
      (fun ω ↦ (sampleProj ω, futureFst ω)) (extendedJointMeasure R n Q) =ᵐ[
        (extendedJointMeasure R n Q).map (fun ω ↦ (sampleProj ω, futureFst ω))]
      condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))
        ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post) := by
  let μ := extendedJointMeasure R n Q
  let ρ := (priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post
  let π₁ : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ → (Fin n → Ω₁ × ℝ) × Ω₁ := fun q ↦ (q.1, q.2.1)
  let π₂ : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ → ℝ := fun q ↦ q.2.2
  have hρ_map : μ.map (fun ω ↦ (sampleProj ω, futureProj ω)) = ρ :=
    extendedJointMeasure_map_sampleProj_futureProj R n Q R_post hpost
  have h1 : μ.map (fun ω ↦ ((sampleProj ω, futureFst ω), futureSnd ω)) =
      ρ.map (fun q ↦ (π₁ q, π₂ q)) := by
    have hcomp : (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦
        ((sampleProj ω, futureFst ω), futureSnd ω)) =
        (fun q ↦ (π₁ q, π₂ q)) ∘ (fun ω ↦ (sampleProj ω, futureProj ω)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hρ_map]
  have h2 : μ.map (fun ω ↦ (sampleProj ω, futureFst ω)) = ρ.map π₁ := by
    have hcomp : (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) =
        π₁ ∘ (fun ω ↦ (sampleProj ω, futureProj ω)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hρ_map]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  rw [h1, h2]
  exact (compProd_map_condDistrib (by fun_prop) (by fun_prop)).symm

/-- Conditional expectation identity:
$E_{\Pi_n}(\pi_2 \mid \pi' = x', \pi_1 = x_1) = m_n^*(x', x_1)$ almost surely under $\Pi_n$. -/
theorem condExp_futureSnd_ae_eq_bayesRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q)) :
    (extendedJointMeasure R n Q)[futureSnd |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[
        extendedJointMeasure R n Q]
      fun ω ↦ bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) := by
  have hX₂_int : Integrable (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n))
      (extendedJointMeasure R n Q) :=
    hX₂.integrable one_le_two
  refine (condExp_ae_eq_integral_condDistrib' (by fun_prop) hX₂_int).trans ?_
  have hae := ae_of_ae_map (by fun_prop : AEMeasurable
    (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))
    (extendedJointMeasure R n Q)) (condDistrib_futureSnd_ae_eq R n Q R_post hpost)
  filter_upwards [hae] with ω hω
  simp only [bayesRegressionCurve_apply, hω]

/-- Under $\Pi_n$, $E_{\Pi_n}(r_q(\pi_1) \mid \pi', \pi_1) = m_n^*(\pi', \pi_1)$ almost surely. -/
theorem condExp_paramRegressionCurve_ae_eq_bayesRegressionCurve
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q)) :
    (extendedJointMeasure R n Q)[fun ω ↦ paramRegressionCurve R Q (paramProj ω) (futureFst ω) |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[
        extendedJointMeasure R n Q]
      fun ω ↦ bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) := by
  let μ := extendedJointMeasure R n Q
  have hm₁ : MeasurableSpace.comap
      (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance ≤
      Prod.instMeasurableSpace :=
    (by fun_prop : Measurable
      (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))).comap_le
  have hm₀ : MeasurableSpace.comap (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1)) inferInstance ≤
      Prod.instMeasurableSpace :=
    (by fun_prop : Measurable (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1))).comap_le
  have hmap_qR : μ.map (fun ω ↦ (paramProj ω, futureProj ω)) = Q ⊗ₘ R :=
    extendedJointMeasure_map_paramProj_futureProj R n Q
  have hX₂_int : Integrable (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) μ :=
    hX₂.integrable one_le_two
  have hqR_int : Integrable (fun p : Θ × Ω₁ × ℝ ↦ p.2.2) (Q ⊗ₘ R) := by
    have hcomp : Integrable ((fun p : Θ × Ω₁ × ℝ ↦ p.2.2) ∘
        fun ω ↦ (paramProj ω, futureProj ω)) μ := hX₂_int
    have h1 := (integrable_map_measure (by rw [hmap_qR]; exact (by fun_prop :
      Measurable (fun p : Θ × Ω₁ × ℝ ↦ p.2.2)).aestronglyMeasurable) (by fun_prop)).mpr hcomp
    rwa [hmap_qR] at h1
  have hcond_qR : (Q ⊗ₘ R)[fun p : Θ × Ω₁ × ℝ ↦ p.2.2 |
      MeasurableSpace.comap (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1)) inferInstance] =ᵐ[Q ⊗ₘ R]
      fun p ↦ paramRegressionCurve R Q p.1 p.2.1 :=
    condExp_ae_eq_integral_condDistrib' (by fun_prop) hqR_int
  have hr₀_int_qR : Integrable (fun p : Θ × Ω₁ × ℝ ↦ paramRegressionCurve R Q p.1 p.2.1)
      (Q ⊗ₘ R) :=
    integrable_condExp.congr hcond_qR
  have hr₀_int : Integrable (fun ω ↦ paramRegressionCurve R Q (paramProj ω) (futureFst ω)) μ := by
    have hcomp : Integrable ((fun p : Θ × Ω₁ × ℝ ↦ paramRegressionCurve R Q p.1 p.2.1) ∘
        fun ω ↦ (paramProj ω, futureProj ω)) μ := by
      refine (integrable_map_measure ?_ (by fun_prop)).mp (hmap_qR.symm ▸ hr₀_int_qR)
      rw [hmap_qR]
      exact hr₀_int_qR.aestronglyMeasurable
    exact hcomp
  refine Filter.EventuallyEq.trans ?_
    (condExp_futureSnd_ae_eq_bayesRegressionCurve R n Q R_post hpost hX₂)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₁ hX₂_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  rintro s ⟨B, hB, rfl⟩ _
  rw [setIntegral_condExp hm₁ hr₀_int ⟨B, hB, rfl⟩]
  set E := (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) ⁻¹' B
  have hE : MeasurableSet E := (by fun_prop : Measurable
    (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))) hB
  let w : Θ × Ω₁ → ℝ := fun p ↦ (sampleKernel R n p.1).real {x' | (x', p.2) ∈ B}
  have hw_meas : Measurable w := by
    have hK_meas : Measurable (fun p : Θ × Ω₁ ↦
        (Kernel.prodMkRight Ω₁ (sampleKernel R n) p) {x' | (x', p.2) ∈ B}) := by
      have hset : MeasurableSet {q : (Θ × Ω₁) × (Fin n → Ω₁ × ℝ) | (q.2, q.1.2) ∈ B} :=
        (by fun_prop : Measurable
          (fun q : (Θ × Ω₁) × (Fin n → Ω₁ × ℝ) ↦ (q.2, q.1.2))) hB
      exact Kernel.measurable_kernel_prodMk_left hset
    exact hK_meas.ennreal_toReal
  have hw_bdd : ∀ p, ‖w p‖ ≤ 1 := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hfubini : ∀ {g : Θ × Ω₁ × ℝ → ℝ},
      Integrable (fun ω ↦ g (paramProj ω, futureProj ω)) μ →
      Integrable g (Q ⊗ₘ R) →
      ∫ ω in E, g (paramProj ω, futureProj ω) ∂μ =
        ∫ p, w (p.1, p.2.1) * g p ∂(Q ⊗ₘ R) := by
    intro g hg_μ hg_qR
    have hwg_qR : Integrable (fun p : Θ × Ω₁ × ℝ ↦ w (p.1, p.2.1) * g p) (Q ⊗ₘ R) :=
      hg_qR.bdd_mul ((hw_meas.comp (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ hw_bdd (p.1, p.2.1))
    rw [← integral_indicator hE, integral_extendedJointMeasure R n Q (hg_μ.indicator hE),
      Measure.integral_compProd hwg_qR]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.integrable_compProd_iff hg_qR.1).mp hg_qR |>.1] with θ hθ
    have hprod_int : Integrable (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ g (θ, q.2))
        ((sampleKernel R n θ).prod (R θ)) :=
      hθ.comp_snd (μ := sampleKernel R n θ)
    have hset_q : MeasurableSet {q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ | (q.1, q.2.1) ∈ B} :=
      (by fun_prop : Measurable
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))) hB
    have hind_int : Integrable
        ({q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ | (q.1, q.2.1) ∈ B}.indicator (fun q ↦ g (θ, q.2)))
        ((sampleKernel R n θ).prod (R θ)) :=
      hprod_int.indicator hset_q
    have hrew : ∀ x' x, E.indicator (fun ω ↦ g (paramProj ω, futureProj ω)) (x', x, θ) =
        {q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ | (q.1, q.2.1) ∈ B}.indicator
          (fun q ↦ g (θ, q.2)) (x', x) := by
      intro x' x
      by_cases hx : (x', x.1) ∈ B <;> simp [E, hx]
    simp_rw [hrew]
    rw [← integral_prod _ hind_int, integral_prod_symm _ hind_int]
    refine integral_congr_ae (ae_of_all (R θ) fun x ↦ ?_)
    have hslice : ∀ x' : Fin n → Ω₁ × ℝ,
        {q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ | (q.1, q.2.1) ∈ B}.indicator
          (fun q ↦ g (θ, q.2)) (x', x) =
        {x' | (x', x.1) ∈ B}.indicator (fun _ ↦ g (θ, x)) x' := by
      intro x'
      by_cases hx : (x', x.1) ∈ B <;> simp [hx]
    simp_rw [hslice]
    have hslice_meas : MeasurableSet {x' : Fin n → Ω₁ × ℝ | (x', x.1) ∈ B} :=
      (by fun_prop : Measurable (fun x' : Fin n → Ω₁ × ℝ ↦ (x', x.1))) hB
    rw [integral_indicator_const _ hslice_meas, smul_eq_mul]
  have h1 := hfubini hr₀_int hr₀_int_qR
  have h2 := hfubini hX₂_int hqR_int
  have hw_m₀ : StronglyMeasurable[
      MeasurableSpace.comap (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1)) inferInstance]
      (fun p : Θ × Ω₁ × ℝ ↦ w (p.1, p.2.1)) :=
    hw_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hwg_int : Integrable (fun p : Θ × Ω₁ × ℝ ↦ w (p.1, p.2.1) * p.2.2) (Q ⊗ₘ R) :=
    hqR_int.bdd_mul ((hw_meas.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ hw_bdd (p.1, p.2.1))
  have hpull : ∫ p, w (p.1, p.2.1) * p.2.2 ∂(Q ⊗ₘ R) =
      ∫ p, w (p.1, p.2.1) * paramRegressionCurve R Q p.1 p.2.1 ∂(Q ⊗ₘ R) := by
    rw [← integral_condExp hm₀]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hw_m₀ hwg_int hqR_int, hcond_qR]
      with p hp1 hp2
    simp only [Pi.mul_apply, hp2] at hp1
    exact hp1
  change ∫ ω in E, paramRegressionCurve R Q (paramProj ω, futureProj ω).1
      (paramProj ω, futureProj ω).2.1 ∂μ =
    ∫ ω in E, (paramProj ω, futureProj ω).2.2 ∂μ
  rw [h1, h2, hpull]

/-- Square-integrability of $m_n^*(\pi', \pi_1)$ under $\Pi_n$. -/
lemma memLp_bayesRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q)) :
    MemLp (fun ω ↦ bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω)) 2
      (extendedJointMeasure R n Q) :=
  (hX₂.condExp one_le_two).ae_eq
    (condExp_futureSnd_ae_eq_bayesRegressionCurve R n Q R_post hpost hX₂)

/-- Square-integrability of $r_q(\pi_1)$ under $\Pi_n$. -/
lemma memLp_paramRegressionCurve (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q)) :
    MemLp (fun ω ↦ paramRegressionCurve R Q (paramProj ω) (futureFst ω)) 2
      (extendedJointMeasure R n Q) := by
  have hmap_qR : (extendedJointMeasure R n Q).map (fun ω ↦ (paramProj ω, futureProj ω)) =
      Q ⊗ₘ R :=
    extendedJointMeasure_map_paramProj_futureProj R n Q
  have hX₂_qR : MemLp (fun p : Θ × Ω₁ × ℝ ↦ p.2.2) 2 (Q ⊗ₘ R) := by
    have hcomp : MemLp ((fun p : Θ × Ω₁ × ℝ ↦ p.2.2) ∘
        fun ω ↦ (paramProj ω, futureProj ω)) 2 (extendedJointMeasure R n Q) := hX₂
    have h1 := (memLp_map_measure_iff (by rw [hmap_qR]; exact (by fun_prop :
      Measurable (fun p : Θ × Ω₁ × ℝ ↦ p.2.2)).aestronglyMeasurable) (by fun_prop)).mpr hcomp
    rwa [hmap_qR] at h1
  have hcond : (Q ⊗ₘ R)[fun p : Θ × Ω₁ × ℝ ↦ p.2.2 |
      MeasurableSpace.comap (fun p : Θ × Ω₁ × ℝ ↦ (p.1, p.2.1)) inferInstance] =ᵐ[Q ⊗ₘ R]
      fun p ↦ paramRegressionCurve R Q p.1 p.2.1 :=
    condExp_ae_eq_integral_condDistrib' (by fun_prop) (hX₂_qR.integrable one_le_two)
  have hr₀_qR : MemLp (fun p : Θ × Ω₁ × ℝ ↦ paramRegressionCurve R Q p.1 p.2.1) 2 (Q ⊗ₘ R) :=
    (hX₂_qR.condExp one_le_two).ae_eq hcond
  have hcomp : MemLp ((fun p : Θ × Ω₁ × ℝ ↦ paramRegressionCurve R Q p.1 p.2.1) ∘
      fun ω ↦ (paramProj ω, futureProj ω)) 2 (extendedJointMeasure R n Q) := by
    refine (memLp_map_measure_iff ?_ (by fun_prop)).mp (hmap_qR.symm ▸ hr₀_qR)
    rw [hmap_qR]
    exact hr₀_qR.aestronglyMeasurable
  exact hcomp

end ConditionalExpectation

section Theorem4

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

/-- **Pythagorean excess risk identity** for regression curve estimation: for any measurable
estimator $m(x', x_1)$ in $L^2(\Pi_n)$,
$$E_{\Pi_n}[(m(\pi', \pi_1) - r_q(\pi_1))^2] =
  E_{\Pi_n}[(m(\pi', \pi_1) - m_n^*(\pi', \pi_1))^2] +
  E_{\Pi_n}[(m_n^*(\pi', \pi_1) - r_q(\pi_1))^2].$$ -/
theorem bayesRegressionCurve_pythagoras (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q))
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm : Measurable (Function.uncurry m))
    (hm_lp : MemLp (fun ω ↦ m (sampleProj ω) (futureFst ω)) 2 (extendedJointMeasure R n Q)) :
    ∫ ω, (m (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2 ∂(extendedJointMeasure R n Q) =
      ∫ ω, (m (sampleProj ω) (futureFst ω) -
        bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) +
      ∫ ω, (bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) := by
  let μ := extendedJointMeasure R n Q
  have hm₁ : MeasurableSpace.comap
      (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance ≤
      Prod.instMeasurableSpace :=
    (by fun_prop : Measurable
      (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))).comap_le
  let M : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ → ℝ := fun ω ↦ m (sampleProj ω) (futureFst ω)
  let B : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ → ℝ :=
    fun ω ↦ bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω)
  let R₀ : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ → ℝ :=
    fun ω ↦ paramRegressionCurve R Q (paramProj ω) (futureFst ω)
  have hB_lp : MemLp B 2 μ := memLp_bayesRegressionCurve R n Q R_post hpost hX₂
  have hR₀_lp : MemLp R₀ 2 μ := memLp_paramRegressionCurve R n Q hX₂
  have hMB_lp : MemLp (M - B) 2 μ := hm_lp.sub hB_lp
  have hBR₀_lp : MemLp (B - R₀) 2 μ := hB_lp.sub hR₀_lp
  have hsq1 : Integrable (fun ω ↦ (M ω - B ω) ^ 2) μ := by
    convert hMB_lp.integrable_mul hMB_lp using 1
    ext ω; simp [sq]
  have hsq2 : Integrable (fun ω ↦ (B ω - R₀ ω) ^ 2) μ := by
    convert hBR₀_lp.integrable_mul hBR₀_lp using 1
    ext ω; simp [sq]
  have hcross_int : Integrable (fun ω ↦ (M ω - B ω) * (B ω - R₀ ω)) μ :=
    hMB_lp.integrable_mul hBR₀_lp
  have hM_m₁ : StronglyMeasurable[
      MeasurableSpace.comap
        (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance] M :=
    hm.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hB_m₁ : StronglyMeasurable[
      MeasurableSpace.comap
        (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance] B :=
    (stronglyMeasurable_uncurry_bayesRegressionCurve R n Q R_post).comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hMB_m₁ : StronglyMeasurable[
      MeasurableSpace.comap
        (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance]
      (M - B) :=
    hM_m₁.sub hB_m₁
  have hcond_diff : μ[B - R₀ |
      MeasurableSpace.comap
        (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[μ]
      0 := by
    refine (condExp_sub (hB_lp.integrable one_le_two) (hR₀_lp.integrable one_le_two) _).trans ?_
    have hBB : μ[B |
        MeasurableSpace.comap
          (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω)) inferInstance] =
        B :=
      condExp_of_stronglyMeasurable hm₁ hB_m₁ (hB_lp.integrable one_le_two)
    have hBR := condExp_paramRegressionCurve_ae_eq_bayesRegressionCurve R n Q R_post hpost hX₂
    filter_upwards [hBR] with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hBB, hω, sub_self]
  have horth : ∫ ω, (M ω - B ω) * (B ω - R₀ ω) ∂μ = 0 := by
    have hmul_eq : (fun ω ↦ (M ω - B ω) * (B ω - R₀ ω)) =
        (M - B) * (fun ω ↦ B ω - R₀ ω) := rfl
    rw [hmul_eq, ← integral_condExp hm₁]
    have hp := condExp_mul_of_stronglyMeasurable_left hMB_m₁ hcross_int
      (hBR₀_lp.integrable one_le_two)
    have hzero : μ[(M - B) * (fun ω ↦ B ω - R₀ ω) |
        MeasurableSpace.comap
          (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))
          inferInstance] =ᵐ[μ] 0 := by
      filter_upwards [hp, hcond_diff] with ω hω1 hω2
      have hω2' : μ[fun ω ↦ B ω - R₀ ω |
          MeasurableSpace.comap
            (fun ω : (Fin n → Ω₁ × ℝ) × (Ω₁ × ℝ) × Θ ↦ (sampleProj ω, futureFst ω))
            inferInstance] ω = 0 := hω2
      simp only [Pi.mul_apply, Pi.zero_apply] at hω1 ⊢
      rw [hω1, hω2', mul_zero]
    rw [integral_congr_ae hzero]
    exact integral_zero _ _
  have hexpand : (fun ω ↦ (M ω - R₀ ω) ^ 2) = fun ω ↦
      ((M ω - B ω) ^ 2 + 2 * ((M ω - B ω) * (B ω - R₀ ω))) + (B ω - R₀ ω) ^ 2 := by
    funext ω; ring
  have h1 := integral_add (hsq1.add (hcross_int.const_mul 2)) hsq2
  have h2 := integral_add hsq1 (hcross_int.const_mul 2)
  change ∫ ω, ((M ω - B ω) ^ 2 + 2 * ((M ω - B ω) * (B ω - R₀ ω))) + (B ω - R₀ ω) ^ 2 ∂μ =
    ∫ ω, (M ω - B ω) ^ 2 + 2 * ((M ω - B ω) * (B ω - R₀ ω)) ∂μ +
      ∫ ω, (B ω - R₀ ω) ^ 2 ∂μ at h1
  change ∫ ω, (M ω - B ω) ^ 2 + 2 * ((M ω - B ω) * (B ω - R₀ ω)) ∂μ =
    ∫ ω, (M ω - B ω) ^ 2 ∂μ + ∫ ω, 2 * ((M ω - B ω) * (B ω - R₀ ω)) ∂μ at h2
  change ∫ ω, (M ω - R₀ ω) ^ 2 ∂μ = ∫ ω, (M ω - B ω) ^ 2 ∂μ + ∫ ω, (B ω - R₀ ω) ^ 2 ∂μ
  rw [hexpand, h1, h2, integral_const_mul, horth, mul_zero, add_zero]

/-- **Theorem 4 (lines 377–381)**: The regression curve
$m_n^*(x', x_1) := E_{{R_{n,x'}^*}^R}(\pi_2 \mid \pi_1 = x_1)$ with respect to the posterior
predictive distribution is the Bayes estimator of $r_\theta(x_1) := E_\theta(X_2 \mid X_1 = x_1)$
for the squared error loss function. -/
theorem bayesRegressionCurve_isBayesEstimator (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q))
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm : Measurable (Function.uncurry m))
    (hm_lp : MemLp (fun ω ↦ m (sampleProj ω) (futureFst ω)) 2 (extendedJointMeasure R n Q)) :
    ∫ ω, (bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2 ∂(extendedJointMeasure R n Q) ≤
      ∫ ω, (m (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) := by
  rw [bayesRegressionCurve_pythagoras R n Q R_post hpost hX₂ hm hm_lp]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Almost-everywhere uniqueness of the Bayes regression curve**: an estimator $m(x', x_1)$
achieves the minimal Bayes risk of $m_n^*$ if and only if $m(\pi', \pi_1) = m_n^*(\pi', \pi_1)$
almost surely under $\Pi_n$. -/
theorem bayesRegressionCurve_ae_unique (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q))
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm : Measurable (Function.uncurry m))
    (hm_lp : MemLp (fun ω ↦ m (sampleProj ω) (futureFst ω)) 2 (extendedJointMeasure R n Q)) :
    ∫ ω, (m (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2 ∂(extendedJointMeasure R n Q) =
      ∫ ω, (bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2
        ∂(extendedJointMeasure R n Q) ↔
      ∀ᵐ ω ∂(extendedJointMeasure R n Q),
        m (sampleProj ω) (futureFst ω) =
          bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω) := by
  let μ := extendedJointMeasure R n Q
  have hB_lp := memLp_bayesRegressionCurve R n Q R_post hpost hX₂
  have hsq : Integrable (fun ω ↦ (m (sampleProj ω) (futureFst ω) -
      bayesRegressionCurve R n Q R_post (sampleProj ω) (futureFst ω)) ^ 2) μ := by
    convert (hm_lp.sub hB_lp).integrable_mul (hm_lp.sub hB_lp) using 1
    ext ω; simp [sq]
  rw [bayesRegressionCurve_pythagoras R n Q R_post hpost hX₂ hm hm_lp, add_eq_right,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun _ ↦ sq_nonneg _) hsq]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]

/-- **Frequentist-to-Bayesian risk decomposition (lines 364–372)**: the Bayes risk under $\Pi_n$
equals the prior expectation of the frequentist $L^2(P_\theta^{X_1})$ integrated squared error:
$$E_{\Pi_n}[(m(\pi', \pi_1) - r_q(\pi_1))^2] =
  \int_\Theta \int_{(\Omega_1 \times \mathbb{R})^n} \int_{\Omega_1}
    (m(x', x_1) - r_\theta(x_1))^2 \, dR_\theta^{\pi_1}(x_1)\, dR_\theta^n(x')\, dQ(\theta).$$ -/
theorem bayesRisk_regressionCurve_eq_iterated (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hX₂ : MemLp (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := ℝ) (n := n)) 2
      (extendedJointMeasure R n Q))
    {m : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ} (hm : Measurable (Function.uncurry m))
    (hm_lp : MemLp (fun ω ↦ m (sampleProj ω) (futureFst ω)) 2 (extendedJointMeasure R n Q)) :
    ∫ ω, (m (sampleProj ω) (futureFst ω) -
        paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2 ∂(extendedJointMeasure R n Q) =
      ∫ θ, ∫ x', ∫ x₁, (m x' x₁ - paramRegressionCurve R Q θ x₁) ^ 2
        ∂((R θ).map Prod.fst) ∂(sampleKernel R n θ) ∂Q := by
  have hR₀_lp := memLp_paramRegressionCurve R n Q hX₂
  have hsq : Integrable (fun ω ↦ (m (sampleProj ω) (futureFst ω) -
      paramRegressionCurve R Q (paramProj ω) (futureFst ω)) ^ 2)
      (extendedJointMeasure R n Q) := by
    convert (hm_lp.sub hR₀_lp).integrable_mul (hm_lp.sub hR₀_lp) using 1
    ext ω; simp [sq]
  rw [integral_extendedJointMeasure R n Q hsq]
  refine integral_congr_ae (ae_of_all Q fun θ ↦ integral_congr_ae (ae_of_all _ fun x' ↦ ?_))
  have hsm : StronglyMeasurable (fun x₁ : Ω₁ ↦ (m x' x₁ - paramRegressionCurve R Q θ x₁) ^ 2) := by
    have hm_x' : StronglyMeasurable (fun x₁ : Ω₁ ↦ m x' x₁) :=
      hm.stronglyMeasurable.comp_measurable measurable_prodMk_left
    have hr_θ : StronglyMeasurable (fun x₁ : Ω₁ ↦ paramRegressionCurve R Q θ x₁) :=
      (stronglyMeasurable_uncurry_paramRegressionCurve R Q).comp_measurable measurable_prodMk_left
    exact (hm_x'.sub hr_θ).pow 2
  exact (integral_map measurable_fst.aemeasurable hsm.aestronglyMeasurable).symm

end Theorem4

section DensityRemark

variable {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]

private lemma setLIntegral_prod_rect {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) {s : Set α} (hs : MeasurableSet s)
    {t : Set β} (ht : MeasurableSet t) :
    ∫⁻ p in s ×ˢ t, g p ∂(μ.prod ν) = ∫⁻ a in s, ∫⁻ b in t, g (a, b) ∂ν ∂μ := by
  rw [← lintegral_indicator (hs.prod ht), lintegral_prod _ (hg.indicator (hs.prod ht)).aemeasurable,
    ← lintegral_indicator hs]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ s
  · simp only [Set.indicator_of_mem ha, ← lintegral_indicator ht]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : b ∈ t <;> simp [ha, hb]
  · simp [ha]

/-- **Remark (lines 384–393)**: when $R_\theta$ has density $f_\theta(x_1, x_2)$ with respect to a
product of $\sigma$-finite measures $\mu_1 \times \mu_2$ and $R_{n,x'}^*$ has $Q$-density
$r_{n,x'}^*(\theta)$, the Bayes regression curve admits the density quotient representation
$$m_n^*(x', x_1) =
  \frac{\int_{\mathbb{R}} x_2 \int_\Theta f_\theta(x_1, x_2) r_{n,x'}^*(\theta)\, dQ(\theta)\,
    d\mu_2(x_2)}
       {\int_{\mathbb{R}} \int_\Theta f_\theta(x_1, x_2) r_{n,x'}^*(\theta)\, dQ(\theta)\,
    d\mu_2(x_2)}$$
for $(\beta_{12,n,Q}^* \otimes ({R_n^*}^R)^{\pi_1})$-almost every $(x', x_1)$. -/
theorem bayesRegressionCurve_ae_eq_integral_div (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × ℝ) Θ) [IsMarkovKernel R_post]
    {μ₁ : Measure Ω₁} [SigmaFinite μ₁] {μ₂ : Measure ℝ} [SigmaFinite μ₂]
    {f : Θ → Ω₁ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : Θ × Ω₁ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hf_nonneg : ∀ θ x₁ x₂, 0 ≤ f θ x₁ x₂)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x.1 x.2)))
    {r_post : (Fin n → Ω₁ × ℝ) → Θ → ℝ}
    (hr_meas : Measurable (Function.uncurry r_post))
    (hr_nonneg : ∀ x' θ, 0 ≤ r_post x' θ)
    (hR_post : ∀ x', R_post x' = Q.withDensity (fun θ ↦ ENNReal.ofReal (r_post x' θ))) :
    ∀ᵐ p ∂((priorPredictive R n Q) ⊗ₘ (posteriorPredictive R R_post).map Prod.fst),
      bayesRegressionCurve R n Q R_post p.1 p.2 =
        (∫ x₂, x₂ * (∫ θ, f θ p.2 x₂ * r_post p.1 θ ∂Q) ∂μ₂) /
          (∫ x₂, (∫ θ, f θ p.2 x₂ * r_post p.1 θ ∂Q) ∂μ₂) := by
  let β := priorPredictive R n Q
  let P_pred := posteriorPredictive R R_post
  let ρ := β ⊗ₘ P_pred
  let ν := β ⊗ₘ P_pred.map Prod.fst
  let f_pred : (Fin n → Ω₁ × ℝ) → Ω₁ → ℝ → ℝ :=
    fun x' x₁ x₂ ↦ ∫ θ, f θ x₁ x₂ * r_post x' θ ∂Q
  have hprod_meas : Measurable
      (fun a : (((Fin n → Ω₁ × ℝ) × Ω₁) × ℝ) × Θ ↦
        f a.2 a.1.1.2 a.1.2 * r_post a.1.1.1 a.2) := by
    have h1 : Measurable (fun a : (((Fin n → Ω₁ × ℝ) × Ω₁) × ℝ) × Θ ↦
        f a.2 a.1.1.2 a.1.2) :=
      hf_meas.comp (measurable_snd.prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)))
    have h2 : Measurable (fun a : (((Fin n → Ω₁ × ℝ) × Ω₁) × ℝ) × Θ ↦
        r_post a.1.1.1 a.2) :=
      hr_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)
    exact h1.mul h2
  have hf_pred_meas : Measurable (fun q : ((Fin n → Ω₁ × ℝ) × Ω₁) × ℝ ↦ f_pred q.1.1 q.1.2 q.2) :=
    (StronglyMeasurable.integral_prod_right' hprod_meas.stronglyMeasurable).measurable
  have hf_pred_nonneg : ∀ x' x₁ x₂, 0 ≤ f_pred x' x₁ x₂ := fun x' x₁ x₂ ↦
    integral_nonneg fun θ ↦ mul_nonneg (hf_nonneg θ x₁ x₂) (hr_nonneg x' θ)
  have hP_pred_set : ∀ (x' : Fin n → Ω₁ × ℝ) {A : Set (Ω₁ × ℝ)}, MeasurableSet A →
      P_pred x' A =
        ∫⁻ x in A, ∫⁻ θ, ENNReal.ofReal (f θ x.1 x.2 * r_post x' θ) ∂Q ∂(μ₁.prod μ₂) := by
    intro x' A hA
    have hr_x' : Measurable (fun θ ↦ r_post x' θ) := hr_meas.comp measurable_prodMk_left
    rw [posteriorPredictive_apply' R R_post x' hA, hR_post x',
      lintegral_withDensity_eq_lintegral_mul Q (Measurable.ennreal_ofReal hr_x')
        (Kernel.measurable_coe R hA)]
    have h1 : ∀ θ, ((fun x ↦ ENNReal.ofReal (r_post x' x)) * fun a ↦ R a A) θ =
        ∫⁻ x in A, ENNReal.ofReal (f θ x.1 x.2 * r_post x' θ) ∂(μ₁.prod μ₂) := by
      intro θ
      have hf_θ : Measurable (fun x : Ω₁ × ℝ ↦ f θ x.1 x.2) :=
        hf_meas.comp measurable_prodMk_left
      simp only [Pi.mul_apply]
      rw [mul_comm, hR θ, withDensity_apply _ hA,
        ← lintegral_mul_const _ (Measurable.ennreal_ofReal hf_θ)]
      refine setLIntegral_congr_fun hA fun x _ ↦ ?_
      rw [ENNReal.ofReal_mul (hf_nonneg θ x.1 x.2)]
    rw [lintegral_congr h1]
    have hjoint_x' : Measurable (fun p : Θ × Ω₁ × ℝ ↦
        ENNReal.ofReal (f p.1 p.2.1 p.2.2 * r_post x' p.1)) :=
      Measurable.ennreal_ofReal (hf_meas.mul (hr_x'.comp measurable_fst))
    exact lintegral_lintegral_swap hjoint_x'.aemeasurable
  have hP_pred_ofReal : ∀ x' : Fin n → Ω₁ × ℝ,
      ∀ᵐ x ∂(μ₁.prod μ₂),
        ENNReal.ofReal (f_pred x' x.1 x.2) =
          ∫⁻ θ, ENNReal.ofReal (f θ x.1 x.2 * r_post x' θ) ∂Q := by
    intro x'
    have hr_x' : Measurable (fun θ ↦ r_post x' θ) := hr_meas.comp measurable_prodMk_left
    have hjoint_x' : Measurable (fun p : (Ω₁ × ℝ) × Θ ↦
        f p.2 p.1.1 p.1.2 * r_post x' p.2) :=
      (hf_meas.comp (measurable_snd.prodMk measurable_fst)).mul (hr_x'.comp measurable_snd)
    have hfin_tot :
        ∫⁻ x, ∫⁻ θ, ENNReal.ofReal (f θ x.1 x.2 * r_post x' θ) ∂Q ∂(μ₁.prod μ₂) < ⊤ := by
      rw [← setLIntegral_univ, ← hP_pred_set x' MeasurableSet.univ]
      exact measure_lt_top (P_pred x') univ
    have hae_fin : ∀ᵐ x ∂(μ₁.prod μ₂),
        ∫⁻ θ, ENNReal.ofReal (f θ x.1 x.2 * r_post x' θ) ∂Q < ⊤ :=
      ae_lt_top (Measurable.lintegral_prod_right' (Measurable.ennreal_ofReal hjoint_x')) hfin_tot.ne
    filter_upwards [hae_fin] with x hx
    have hint_θ : Integrable (fun θ ↦ f θ x.1 x.2 * r_post x' θ) Q := by
      refine ⟨(hjoint_x'.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
      simpa only [hasFiniteIntegral_iff_eNorm,
        Real.eNorm_eq_ofReal (mul_nonneg (hf_nonneg _ x.1 x.2) (hr_nonneg x' _))] using hx
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ
      (ae_of_all Q fun θ ↦ mul_nonneg (hf_nonneg θ x.1 x.2) (hr_nonneg x' θ))]
  have hP_pred_dens : ∀ (x' : Fin n → Ω₁ × ℝ) {A : Set (Ω₁ × ℝ)}, MeasurableSet A →
      P_pred x' A = ∫⁻ x in A, ENNReal.ofReal (f_pred x' x.1 x.2) ∂(μ₁.prod μ₂) := by
    intro x' A hA
    rw [hP_pred_set x' hA]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hP_pred_ofReal x')] with x hx using hx.symm
  let Z : (Fin n → Ω₁ × ℝ) × Ω₁ → ℝ≥0∞ :=
    fun p ↦ ∫⁻ x₂, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂μ₂
  have hZ_meas : Measurable Z :=
    (Measurable.ennreal_ofReal hf_pred_meas).lintegral_prod_right'
  have hν_eq : ν = (β.prod μ₁).withDensity Z := by
    refine Measure.ext_prod fun {B} {C} hB hC ↦ ?_
    rw [withDensity_apply Z (hB.prod hC),
      Measure.compProd_apply_prod hB hC, setLIntegral_prod_rect β μ₁ hZ_meas hB hC]
    refine setLIntegral_congr_fun hB fun x' _ ↦ ?_
    have hf_x' : Measurable (fun x : Ω₁ × ℝ ↦ ENNReal.ofReal (f_pred x' x.1 x.2)) :=
      Measurable.ennreal_ofReal (hf_pred_meas.comp
        (by fun_prop : Measurable (fun x : Ω₁ × ℝ ↦ ((x', x.1), x.2))))
    have hfst_pre : (Prod.fst (α := Ω₁) (β := ℝ)) ⁻¹' C = C ×ˢ Set.univ := by
      ext x; simp
    rw [Kernel.map_apply' _ measurable_fst _ hC, hfst_pre,
      hP_pred_dens x' (hC.prod MeasurableSet.univ),
      setLIntegral_prod_rect μ₁ μ₂ hf_x' hC MeasurableSet.univ]
    refine setLIntegral_congr_fun hC fun x₁ _ ↦ ?_
    simp [Z]
  have hae_Z : ∀ᵐ p ∂ν, 0 < Z p ∧ Z p < ⊤ := by
    have hZ_lt_top : ∀ᵐ p ∂(β.prod μ₁), Z p < ⊤ := by
      refine ae_lt_top hZ_meas ?_
      rw [← setLIntegral_univ, ← withDensity_apply Z MeasurableSet.univ, ← hν_eq]
      exact measure_ne_top ν univ
    have hZ_lt_top_ν : ∀ᵐ p ∂ν, Z p < ⊤ := by
      rw [hν_eq]
      exact withDensity_absolutelyContinuous _ _ hZ_lt_top
    have hZ_pos_ν : ∀ᵐ p ∂ν, 0 < Z p := by
      rw [ae_iff, hν_eq, withDensity_apply_eq_zero hZ_meas]
      have hempty : {p | Z p ≠ 0} ∩ {p | ¬ 0 < Z p} = ∅ := by
        ext p
        exact ⟨fun ⟨h1, h2⟩ ↦ (h1 (nonpos_iff_eq_zero.mp (not_lt.mp h2))).elim, False.elim⟩
      rw [hempty, measure_empty]
    exact hZ_pos_ν.and hZ_lt_top_ν
  let S : Set ((Fin n → Ω₁ × ℝ) × Ω₁) := {p | 0 < Z p ∧ Z p < ⊤}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hZ_meas).inter (measurableSet_lt hZ_meas measurable_const)
  let κ : Kernel ((Fin n → Ω₁ × ℝ) × Ω₁) ℝ :=
    { toFun := fun p ↦ if p ∈ S
        then μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p)
        else Measure.dirac 0
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
        have h_eq : (fun p : (Fin n → Ω₁ × ℝ) × Ω₁ ↦
            (if p ∈ S then μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p)
              else Measure.dirac 0) C) =
            fun p ↦ if p ∈ S
              then ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p ∂μ₂
              else Measure.dirac 0 C := by
          ext p
          split_ifs with hp
          · exact withDensity_apply _ hC
          · rfl
        rw [h_eq]
        refine Measurable.ite hS_meas ?_ measurable_const
        have hsub : (fun p : (Fin n → Ω₁ × ℝ) × Ω₁ ↦
            ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p ∂μ₂) =
            fun p ↦ ∫⁻ x₂, ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p ∂(μ₂.restrict C) := rfl
        rw [hsub]
        exact ((Measurable.ennreal_ofReal hf_pred_meas).div
          (hZ_meas.comp measurable_fst)).lintegral_prod_right' }
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun p ↦ ⟨?_⟩⟩
    change (if p ∈ S then μ₂.withDensity (fun x₂ ↦ ENNReal.ofReal (f_pred p.1 p.2 x₂) / Z p)
      else Measure.dirac 0) univ = 1
    split_ifs with hp
    · have hf_p : Measurable (fun x₂ : ℝ ↦ ENNReal.ofReal (f_pred p.1 p.2 x₂)) :=
        Measurable.ennreal_ofReal (hf_pred_meas.comp measurable_prodMk_left)
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const _ hf_p]
      exact ENNReal.mul_inv_cancel hp.1.ne' hp.2.ne
    · simp
  have hρ_compProd : ρ.map (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ ((q.1, q.2.1), q.2.2)) =
      ν ⊗ₘ κ := by
    refine Measure.ext_prod fun {B} {C} hB hC ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hB.prod hC), Measure.compProd_apply_prod hB hC,
      Measure.compProd_apply]
    swap
    · exact (by fun_prop : Measurable
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ ((q.1, q.2.1), q.2.2))) (hB.prod hC)
    have hZ_lt_top : ∀ᵐ p ∂(β.prod μ₁), Z p < ⊤ := by
      refine ae_lt_top hZ_meas ?_
      rw [← setLIntegral_univ, ← withDensity_apply Z MeasurableSet.univ, ← hν_eq]
      exact measure_ne_top ν univ
    have h_rhs : ∫⁻ p in B, κ p C ∂ν =
        ∫⁻ p in B, ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂μ₂ ∂(β.prod μ₁) := by
      rw [hν_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hZ_meas
        (Kernel.measurable_coe κ hC) hB]
      change ∫⁻ p in B, Z p * κ p C ∂(β.prod μ₁) = _
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hZ_lt_top] with p hp_top
      by_cases hZ0 : Z p = 0
      · have hle : ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂μ₂ ≤ Z p :=
          setLIntegral_le_lintegral _ _
        rw [hZ0, zero_mul, nonpos_iff_eq_zero.mp (hle.trans hZ0.le)]
      · have hpS : p ∈ S := ⟨pos_iff_ne_zero.mpr hZ0, hp_top⟩
        have hf_p : Measurable (fun x₂ : ℝ ↦ ENNReal.ofReal (f_pred p.1 p.2 x₂)) :=
          Measurable.ennreal_ofReal (hf_pred_meas.comp measurable_prodMk_left)
        simp only [κ, Kernel.coe_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hpS h),
          withDensity_apply _ hC]
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ hf_p,
          mul_comm _ (Z p)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hZ0 hp_top.ne, one_mul]
    have hinner_meas : Measurable (fun p : (Fin n → Ω₁ × ℝ) × Ω₁ ↦
        ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂μ₂) := by
      have hsub : (fun p : (Fin n → Ω₁ × ℝ) × Ω₁ ↦
          ∫⁻ x₂ in C, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂μ₂) =
          fun p ↦ ∫⁻ x₂, ENNReal.ofReal (f_pred p.1 p.2 x₂) ∂(μ₂.restrict C) := rfl
      rw [hsub]
      exact (Measurable.ennreal_ofReal hf_pred_meas).lintegral_prod_right'
    rw [h_rhs, ← lintegral_indicator hB, lintegral_prod _ (hinner_meas.indicator hB).aemeasurable]
    refine lintegral_congr fun x' ↦ ?_
    have hslice : Prod.mk x' ⁻¹'
        ((fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ ((q.1, q.2.1), q.2.2)) ⁻¹' (B ×ˢ C)) =
        {x₁ | (x', x₁) ∈ B} ×ˢ C := by
      ext x; simp
    have hslice_meas : MeasurableSet {x₁ | (x', x₁) ∈ B} :=
      (by fun_prop : Measurable (fun x₁ : Ω₁ ↦ (x', x₁))) hB
    have hf_x' : Measurable (fun x : Ω₁ × ℝ ↦ ENNReal.ofReal (f_pred x' x.1 x.2)) :=
      Measurable.ennreal_ofReal (hf_pred_meas.comp
        (by fun_prop : Measurable (fun x : Ω₁ × ℝ ↦ ((x', x.1), x.2))))
    rw [hslice, hP_pred_dens x' (hslice_meas.prod hC),
      setLIntegral_prod_rect μ₁ μ₂ hf_x' hslice_meas hC, ← lintegral_indicator hslice_meas]
    refine lintegral_congr fun x₁ ↦ ?_
    by_cases hx₁ : x₁ ∈ {x₁ | (x', x₁) ∈ B}
    · have hx₁' : (x', x₁) ∈ B := hx₁
      simp [hx₁, hx₁']
    · have hx₁' : (x', x₁) ∉ B := hx₁
      simp [hx₁, hx₁']
  have hν_map : ρ.map (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1)) = ν := by
    refine Measure.ext_prod fun {B₁} {B₂} hB₁ hB₂ ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hB₁.prod hB₂),
      Measure.compProd_apply ((by fun_prop : Measurable
        (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))) (hB₁.prod hB₂)),
      Measure.compProd_apply_prod hB₁ hB₂, ← lintegral_indicator hB₁]
    refine lintegral_congr fun x' ↦ ?_
    by_cases hx' : x' ∈ B₁
    · simp only [Set.indicator_of_mem hx', Kernel.map_apply' _ measurable_fst _ hB₂]
      congr 1
      ext x; simp [hx']
    · simp only [Set.indicator_of_notMem hx']
      have hempty : Prod.mk x' ⁻¹'
          ((fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1)) ⁻¹' (B₁ ×ˢ B₂)) = ∅ := by
        ext x; simp [hx']
      simp [hempty]
  have hcd : condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
      (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1)) ρ =ᵐ[ν] κ := by
    have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (μ := ρ)
      (X := fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1))
      (Y := fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
      (κ := κ) (by fun_prop) (by fun_prop) (by rw [hν_map, hρ_compProd])
    rwa [hν_map] at h1
  filter_upwards [hcd, hae_Z] with p hp_cd ⟨hZ_pos, hZ_top⟩
  have hpS : p ∈ S := ⟨hZ_pos, hZ_top⟩
  have hf_int_μ₂ : Integrable (fun x₂ ↦ f_pred p.1 p.2 x₂) μ₂ := by
    refine ⟨(hf_pred_meas.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_eNorm,
      Real.eNorm_eq_ofReal (hf_pred_nonneg p.1 p.2 _)] using hZ_top
  have hZ_eq : Z p = ENNReal.ofReal (∫ x₂, f_pred p.1 p.2 x₂ ∂μ₂) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int_μ₂
      (ae_of_all μ₂ fun x₂ ↦ hf_pred_nonneg p.1 p.2 x₂)).symm
  set D : ℝ := ∫ x₂, f_pred p.1 p.2 x₂ ∂μ₂
  have hD_pos : 0 < D := by
    rw [hZ_eq] at hZ_pos
    exact ENNReal.ofReal_pos.mp hZ_pos
  have hk_eq : condDistrib (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ q.2.2)
      (fun q : (Fin n → Ω₁ × ℝ) × Ω₁ × ℝ ↦ (q.1, q.2.1)) ρ p =
      μ₂.withDensity (fun x₂ ↦ ↑(Real.toNNReal (f_pred p.1 p.2 x₂ / D))) := by
    rw [hp_cd]
    simp only [κ, Kernel.coe_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hpS h), hZ_eq]
    congr 1 with x₂
    rw [← ENNReal.ofReal_div_of_pos hD_pos,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg (hf_pred_nonneg p.1 p.2 x₂) hD_pos.le)]
    congr 1
    exact (Real.toNNReal_of_nonneg (div_nonneg (hf_pred_nonneg p.1 p.2 x₂) hD_pos.le)).symm
  have hnn_meas : Measurable (fun x₂ : ℝ ↦ Real.toNNReal (f_pred p.1 p.2 x₂ / D)) :=
    ((hf_pred_meas.comp measurable_prodMk_left).div_const D).real_toNNReal
  rw [bayesRegressionCurve_apply, hk_eq,
    integral_withDensity_eq_integral_smul hnn_meas]
  have hrew_int : (fun x₂ ↦ Real.toNNReal (f_pred p.1 p.2 x₂ / D) • x₂) =
      fun x₂ ↦ (x₂ * f_pred p.1 p.2 x₂) * D⁻¹ := by
    ext x₂
    rw [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (div_nonneg (hf_pred_nonneg p.1 p.2 x₂) hD_pos.le)]
    ring
  rw [hrew_int, integral_mul_const, div_eq_mul_inv]

end DensityRemark

end Papers.arxiv_2110_13427
