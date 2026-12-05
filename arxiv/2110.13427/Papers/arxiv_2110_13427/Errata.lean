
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

public import Papers.arxiv_2110_13427.ConditionalDensityCDF
public import Papers.arxiv_2110_13427.Examples

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Posterior

/-!
# Counterexamples for Formalization Notes on `arXiv:2110.13427v1`

This module formalizes concrete, standing-assumption-compliant counterexamples to the mathematical
discrepancies documented in `README.md` (`## Formalization Notes`) for A. G. Nogales, *Optimal
Bayesian Estimation of a Regression Curve, a Conditional Density and a Conditional Distribution*
(`arXiv:2110.13427v1`):

1. **Theorems 1, 2, and 3 (lines 240–254, 305–317, 348–353)**: interchanging the supremum over
   events, $L^1$ test functions, or CDF thresholds with conditional expectation fails with
   constant $1$ as soon as $|\Omega_2| \ge 3$. On $\Omega_2 = \mathrm{Fin}\,3$ (and its image
   $\{0, 1, 2\} \subset \mathbb{R}$) with $n = 0$, $\Omega_1 = \mathrm{Unit}$, prior
   $Q = \frac{3}{5}\delta_0 + \frac{1}{5}\delta_1 + \frac{1}{5}\delta_2$, and sampling kernel
   $R(\theta) = \delta_{(*, \theta)}$, we compute the exact Bayes risks and exhibit explicit
   Markov kernel / density / CDF estimators with strictly smaller Bayes risk than the posterior
   predictive estimators ($0.343 < 0.352$ in squared TV, $1.372 < 1.408$ in $L^1$-squared
   density risk, and $0.286 < 0.296$ in Kolmogorov $L^\infty$-squared risk).
2. **Example 2 (lines 484–502)**: in the Bernoulli–Beta sequential coin model, the paper's
   stated posterior predictive exponent at line 484 and conditional PMF formulas at lines 497–502
   do not match the true conditional distribution of $X_2 \mid X_1 = k_1$ (verified at $n = 1$,
   $k' = ((0, 0))$).
3. **Example 3 (lines 535, 593, 595, 616, 627)**: in the bivariate normal conjugate model,
   several intermediate algebraic expressions contain typographical slips (verified at
   $\sigma = 1, \rho = 1/2, \tau = 1, n = 0$).

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Theorem 1 (lines 240–254),
  Theorem 2 (lines 305–317), Theorem 3 (lines 348–353), Example 2 (lines 484–502), and
  Example 3 (lines 535, 593, 595, 616, 627).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_13427

section ThreePointCounterexample

/-- Discrete (top) measurable space on `Unit` used in the three-point counterexample. -/
local instance instMeasurableSpaceUnit : MeasurableSpace Unit := ⊤

/-- Asymmetric three-point prior
$Q_3 = \frac{3}{5}\delta_0 + \frac{1}{5}\delta_1 + \frac{1}{5}\delta_2$ on `Fin 3`. -/
noncomputable def threePointPrior : Measure (Fin 3) :=
  ENNReal.ofReal (3 / 5) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 5) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 5) • Measure.dirac 2

instance instIsProbabilityMeasureThreePointPrior : IsProbabilityMeasure threePointPrior where
  measure_univ := by
    simp only [threePointPrior, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

lemma isProbabilityMeasure_threePointPrior : IsProbabilityMeasure threePointPrior := inferInstance

/-- Deterministic sampling kernel $R_3(\theta) = \delta_{(*, \theta)}$ on `Unit × Fin 3`. -/
noncomputable def threePointKernel : Kernel (Fin 3) (Unit × Fin 3) :=
  Kernel.deterministic (fun θ : Fin 3 ↦ ((), θ)) (by fun_prop)

instance : IsMarkovKernel threePointKernel := by
  dsimp [threePointKernel]
  infer_instance

/-- Competitor three-point distribution $M_{\mathrm{alt}} = \frac{7}{10}\delta_0 +
\frac{3}{20}\delta_1 + \frac{3}{20}\delta_2$ on `Fin 3` beating $M_0^*$ in squared TV risk. -/
noncomputable def threePointAltMeasure : Measure (Fin 3) :=
  ENNReal.ofReal (7 / 10) • Measure.dirac 0 +
    ENNReal.ofReal (3 / 20) • Measure.dirac 1 +
    ENNReal.ofReal (3 / 20) • Measure.dirac 2

instance instIsProbabilityMeasureThreePointAltMeasure :
    IsProbabilityMeasure threePointAltMeasure where
  measure_univ := by
    simp only [threePointAltMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

lemma isProbabilityMeasure_threePointAltMeasure : IsProbabilityMeasure threePointAltMeasure :=
  inferInstance

/-- Constant Markov kernel returning `threePointAltMeasure`. -/
noncomputable def threePointAltKernel : Kernel ((Fin 0 → Unit × Fin 3) × Unit) (Fin 3) :=
  Kernel.const _ threePointAltMeasure

instance : IsMarkovKernel threePointAltKernel := by
  have := isProbabilityMeasure_threePointAltMeasure
  dsimp [threePointAltKernel]
  infer_instance

private lemma integral_threePointPrior (f : Fin 3 → ℝ) :
    ∫ θ, f θ ∂threePointPrior = (3 / 5 : ℝ) * f 0 + (1 / 5 : ℝ) * f 1 + (1 / 5 : ℝ) * f 2 := by
  have := isProbabilityMeasure_threePointPrior
  rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_three]
  simp [threePointPrior, measureReal_def, Fin.isValue]
  norm_num

private lemma threePoint_condDistrib_param :
    ∀ᵐ ω ∂(extendedJointMeasure threePointKernel 0 threePointPrior),
      paramCondDistrib threePointKernel threePointPrior (paramProj ω, futureFst ω) =
        Measure.dirac (paramProj ω) := by
  have := isProbabilityMeasure_threePointPrior
  have hcd : condDistrib (fun p : Fin 3 × Unit × Fin 3 ↦ p.2.2)
      (fun p : Fin 3 × Unit × Fin 3 ↦ (p.1, p.2.1))
      (threePointPrior ⊗ₘ threePointKernel) =ᵐ[
        (threePointPrior ⊗ₘ threePointKernel).map
          (fun p : Fin 3 × Unit × Fin 3 ↦ (p.1, p.2.1))]
      Kernel.deterministic (fun q : Fin 3 × Unit ↦ q.1)
        (@measurable_fst (Fin 3) Unit _ instMeasurableSpaceUnit) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (measurable_fst.prodMk measurable_snd.fst) measurable_snd.snd ?_
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hB.prod hC), Measure.compProd_apply_prod hB hC,
      setLIntegral_map hB (Kernel.measurable_coe _ hC) (by fun_prop),
      Measure.compProd_apply]
    swap
    · exact (by fun_prop : Measurable
        (fun p : Fin 3 × Unit × Fin 3 ↦ ((p.1, p.2.1), p.2.2))) (hB.prod hC)
    rw [← lintegral_indicator (hB.preimage (by fun_prop)),
      Measure.lintegral_compProd (by fun_prop)]
    refine lintegral_congr fun θ ↦ ?_
    simp only [threePointKernel, Kernel.deterministic_apply, Measure.dirac_apply]
    by_cases hθB : (θ, ()) ∈ B <;> by_cases hθC : θ ∈ C <;> simp [hθB, hθC]
  have hmap : (extendedJointMeasure threePointKernel 0 threePointPrior).map
      (fun ω ↦ (paramProj ω, futureFst ω)) =
      (threePointPrior ⊗ₘ threePointKernel).map
        (fun p : Fin 3 × Unit × Fin 3 ↦ (p.1, p.2.1)) := by
    rw [show (fun ω ↦ (paramProj ω, futureFst ω)) =
      (fun p : Fin 3 × Unit × Fin 3 ↦ (p.1, p.2.1)) ∘ fun ω ↦ (paramProj ω, futureProj ω) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      extendedJointMeasure_map_paramProj_futureProj]
  have hae := ae_of_ae_map (by fun_prop : AEMeasurable
    (fun ω : (Fin 0 → Unit × Fin 3) × (Unit × Fin 3) × Fin 3 ↦ (paramProj ω, futureFst ω))
    (extendedJointMeasure threePointKernel 0 threePointPrior)) (hmap ▸ hcd)
  filter_upwards [hae] with ω hω
  rw [paramCondDistrib_def, hω, Kernel.deterministic_apply]

private lemma threePoint_condDistrib_bayes :
    ∀ᵐ ω ∂(extendedJointMeasure threePointKernel 0 threePointPrior),
      bayesCondDistrib threePointKernel 0 threePointPrior
        ((sampleKernel threePointKernel 0)†threePointPrior) (sampleProj ω, futureFst ω) =
        threePointPrior := by
  have := isProbabilityMeasure_threePointPrior
  let R_post := (sampleKernel threePointKernel 0)†threePointPrior
  have hpost : IsPosteriorKernel threePointKernel 0 threePointPrior R_post :=
    isPosteriorKernel_posterior threePointKernel 0 threePointPrior
  let β := priorPredictive threePointKernel 0 threePointPrior
  let P_pred := posteriorPredictive threePointKernel R_post
  have hP_pred_univ : P_pred = Kernel.const _ (threePointPrior.map (fun θ : Fin 3 ↦ ((), θ))) := by
    ext x' A hA
    rw [posteriorPredictive_apply' threePointKernel R_post x' hA, Kernel.const_apply,
      Measure.map_apply (by fun_prop) hA]
    have hx' : x' = default := Subsingleton.elim _ _
    subst hx'
    let A₀ : Set (Fin 3) := (fun θ : Fin 3 ↦ ((), θ)) ⁻¹' A
    have hA₀ : MeasurableSet A₀ := hA.preimage (by fun_prop)
    have h1 : ∀ (B : Set (Fin 0 → Unit × Fin 3)), MeasurableSet B →
        ∫⁻ y in B, R_post y A₀ ∂β = ∫⁻ y in B, threePointPrior A₀ ∂β := by
      intro B hB
      by_cases h0 : default ∈ B
      · have hB_eq : B = Set.univ := by
          ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim y default ▸ h0⟩
        subst hB_eq
        rw [setLIntegral_univ, setLIntegral_univ]
        have hbp := hpost.apply_prod MeasurableSet.univ hA₀
        rw [setLIntegral_univ] at hbp
        rw [← hbp]
        have hβ_univ : β Set.univ = 1 := measure_univ
        rw [lintegral_const, hβ_univ, mul_one, ← setLIntegral_one A₀]
        refine setLIntegral_congr_fun hA₀ fun θ _ ↦ ?_
        simp
      · have hB_eq : B = ∅ := by
          ext y; exact ⟨fun hy ↦ absurd (Subsingleton.elim y default ▸ hy) h0, False.elim⟩
        subst hB_eq; simp
    have hae := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := β)
      (Kernel.measurable_coe R_post hA₀) measurable_const fun B hB _ ↦ h1 B hB
    have hβ_ne : β {default} ≠ 0 := by
      have huniv : β Set.univ = 1 := measure_univ
      have heq : (Set.univ : Set (Fin 0 → Unit × Fin 3)) = {default} := by
        ext y; simp [Subsingleton.elim y default]
      rw [heq] at huniv; rw [huniv]; exact one_ne_zero
    have hdef : R_post default A₀ = threePointPrior A₀ := by
      by_contra hne
      exact hβ_ne (measure_mono_null (fun y hy ↦ by
        simp only [Set.mem_singleton_iff] at hy; subst hy; exact hne) (ae_iff.mp hae))
    have hstep : (∫⁻ θ, threePointKernel θ A ∂R_post default) = R_post default A₀ := by
      rw [← lintegral_indicator_one hA₀]
      refine lintegral_congr fun θ ↦ ?_
      simp only [threePointKernel, Kernel.deterministic_apply, Measure.dirac_apply]
      by_cases hθ : ((), θ) ∈ A <;> simp [A₀, hθ]
    rw [hstep, hdef]
  have hcd : condDistrib (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ q.2.2)
      (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ (q.1, q.2.1))
      (β ⊗ₘ P_pred) =ᵐ[(β ⊗ₘ P_pred).map
        (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ (q.1, q.2.1))]
      Kernel.const _ threePointPrior := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (measurable_fst.prodMk measurable_snd.fst) measurable_snd.snd ?_
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hB.prod hC), Measure.compProd_apply_prod hB hC,
      setLIntegral_map hB (Kernel.measurable_coe (Kernel.const _ threePointPrior) hC)
        (measurable_fst.prodMk measurable_snd.fst),
      Measure.compProd_apply]
    swap
    · exact (by fun_prop : Measurable
        (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ ((q.1, q.2.1), q.2.2))) (hB.prod hC)
    simp only [Kernel.const_apply, setLIntegral_const]
    rw [Measure.compProd_apply (hB.preimage (measurable_fst.prodMk measurable_snd.fst)),
      ← lintegral_const_mul' _ _ (measure_ne_top threePointPrior C)]
    refine lintegral_congr fun x' ↦ ?_
    rw [hP_pred_univ]
    simp only [Kernel.const_apply]
    rw [Measure.map_apply (by fun_prop)
      (((hB.prod hC).preimage (by fun_prop)).preimage measurable_prodMk_left),
      Measure.map_apply (by fun_prop)
        ((hB.preimage (by fun_prop)).preimage measurable_prodMk_left)]
    by_cases hx'B : (x', ()) ∈ B
    · have hpre1 : (fun θ : Fin 3 ↦ ((), θ)) ⁻¹'
          (Prod.mk x' ⁻¹' ((fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦
            ((q.1, q.2.1), q.2.2)) ⁻¹' (B ×ˢ C))) = C := by
        ext θ; simp [hx'B]
      have hpre2 : (fun θ : Fin 3 ↦ ((), θ)) ⁻¹'
          (Prod.mk x' ⁻¹' ((fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦
            (q.1, q.2.1)) ⁻¹' B)) = Set.univ := by
        ext θ; simp [hx'B]
      rw [hpre1, hpre2, measure_univ, mul_one]
    · have hpre1 : (fun θ : Fin 3 ↦ ((), θ)) ⁻¹'
          (Prod.mk x' ⁻¹' ((fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦
            ((q.1, q.2.1), q.2.2)) ⁻¹' (B ×ˢ C))) = ∅ := by
        ext θ; simp [hx'B]
      have hpre2 : (fun θ : Fin 3 ↦ ((), θ)) ⁻¹'
          (Prod.mk x' ⁻¹' ((fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦
            (q.1, q.2.1)) ⁻¹' B)) = ∅ := by
        ext θ; simp [hx'B]
      rw [hpre1, hpre2, measure_empty, mul_zero]
  have hmap : (extendedJointMeasure threePointKernel 0 threePointPrior).map
      (fun ω ↦ (sampleProj ω, futureFst ω)) =
      (β ⊗ₘ P_pred).map (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ (q.1, q.2.1)) := by
    rw [show (fun ω ↦ (sampleProj ω, futureFst ω)) =
      (fun q : (Fin 0 → Unit × Fin 3) × Unit × Fin 3 ↦ (q.1, q.2.1)) ∘
        fun ω ↦ (sampleProj ω, futureProj ω) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      extendedJointMeasure_map_sampleProj_futureProj
        threePointKernel 0 threePointPrior R_post hpost]
  have hae := ae_of_ae_map (by fun_prop : AEMeasurable
    (fun ω : (Fin 0 → Unit × Fin 3) × (Unit × Fin 3) × Fin 3 ↦ (sampleProj ω, futureFst ω))
    (extendedJointMeasure threePointKernel 0 threePointPrior)) (hmap ▸ hcd)
  filter_upwards [hae] with ω hω
  rw [bayesCondDistrib_def, hω, Kernel.const_apply]

private lemma tvDist_threePointPrior_dirac (θ : Fin 3) :
    tvDist threePointPrior (Measure.dirac θ) / 2 =
      if θ = 0 then 2 / 5 else 4 / 5 := by
  classical
  have := isProbabilityMeasure_threePointPrior
  rw [tvDist_eq_two_mul_iSup_abs threePointPrior (Measure.dirac θ),
    mul_div_cancel_left₀ _ two_ne_zero]
  have hbdd : BddAbove (Set.range fun A : Set (Fin 3) ↦
      ⨆ (_ : MeasurableSet A), |threePointPrior.real A - (Measure.dirac θ).real A|) :=
    ⟨2, by rintro _ ⟨A, rfl⟩; simp only [ciSup_pos (MeasurableSpace.measurableSet_top), abs_le]
           constructor <;> linarith [measureReal_nonneg (μ := threePointPrior) (s := A),
             measureReal_nonneg (μ := Measure.dirac θ) (s := A),
             (measureReal_mono (μ := threePointPrior) (Set.subset_univ A)).trans_eq probReal_univ,
             (measureReal_mono (μ := Measure.dirac θ) (Set.subset_univ A)).trans_eq probReal_univ]⟩
  have hval : ∀ A : Set (Fin 3),
      |threePointPrior.real A - (Measure.dirac θ).real A| ≤
        if θ = 0 then 2 / 5 else 4 / 5 := by
    intro A
    have hμA : threePointPrior.real A =
        (if (0 : Fin 3) ∈ A then 3 / 5 else 0) +
        (if (1 : Fin 3) ∈ A then 1 / 5 else 0) +
        (if (2 : Fin 3) ∈ A then 1 / 5 else 0) := by
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
        by_cases h2 : (2 : Fin 3) ∈ A <;>
        simp only [threePointPrior, measureReal_def, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply, Set.indicator_apply, h0, h1, h2, ↓reduceIte, Pi.one_apply,
          mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 5),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5)] <;> norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    have hδA : (Measure.dirac θ).real A = if θ ∈ A then 1 else 0 := by
      by_cases hθ : θ ∈ A <;> simp [measureReal_def, hθ]
    rw [hμA, hδA]
    fin_cases θ <;>
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A <;> simp_all <;> norm_num
  refine le_antisymm (ciSup_le fun A ↦ ?_) ?_
  · simp only [ciSup_pos (MeasurableSpace.measurableSet_top)]
    exact hval A
  · calc (if θ = 0 then (2 / 5 : ℝ) else 4 / 5)
      _ = |threePointPrior.real {θ} - (Measure.dirac θ).real {θ}| := by
          fin_cases θ <;> simp [threePointPrior, measureReal_def] <;> norm_num
      _ = ⨆ (_ : MeasurableSet ({θ} : Set (Fin 3))),
            |threePointPrior.real {θ} - (Measure.dirac θ).real {θ}| :=
          (ciSup_pos (f := fun _ : MeasurableSet ({θ} : Set (Fin 3)) ↦
            |threePointPrior.real {θ} - (Measure.dirac θ).real {θ}|)
            (measurableSet_singleton θ)).symm
      _ ≤ ⨆ (A : Set (Fin 3)) (_ : MeasurableSet A),
            |threePointPrior.real A - (Measure.dirac θ).real A| :=
          le_ciSup hbdd {θ}

private lemma tvDist_threePointAlt_dirac (θ : Fin 3) :
    tvDist threePointAltMeasure (Measure.dirac θ) / 2 =
      if θ = 0 then 3 / 10 else 17 / 20 := by
  classical
  have := isProbabilityMeasure_threePointAltMeasure
  rw [tvDist_eq_two_mul_iSup_abs threePointAltMeasure (Measure.dirac θ),
    mul_div_cancel_left₀ _ two_ne_zero]
  have hbdd : BddAbove (Set.range fun A : Set (Fin 3) ↦
      ⨆ (_ : MeasurableSet A), |threePointAltMeasure.real A - (Measure.dirac θ).real A|) :=
    ⟨2, by rintro _ ⟨A, rfl⟩; simp only [ciSup_pos (MeasurableSpace.measurableSet_top), abs_le]
           constructor <;> linarith [measureReal_nonneg (μ := threePointAltMeasure) (s := A),
             measureReal_nonneg (μ := Measure.dirac θ) (s := A),
             (measureReal_mono (μ := threePointAltMeasure) (Set.subset_univ A)).trans_eq
               probReal_univ,
             (measureReal_mono (μ := Measure.dirac θ) (Set.subset_univ A)).trans_eq probReal_univ]⟩
  have hval : ∀ A : Set (Fin 3),
      |threePointAltMeasure.real A - (Measure.dirac θ).real A| ≤
        if θ = 0 then 3 / 10 else 17 / 20 := by
    intro A
    have hμA : threePointAltMeasure.real A =
        (if (0 : Fin 3) ∈ A then 7 / 10 else 0) +
        (if (1 : Fin 3) ∈ A then 3 / 20 else 0) +
        (if (2 : Fin 3) ∈ A then 3 / 20 else 0) := by
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
        by_cases h2 : (2 : Fin 3) ∈ A <;>
        simp only [threePointAltMeasure, measureReal_def, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply, Set.indicator_apply, h0, h1, h2, ↓reduceIte, Pi.one_apply,
          mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 10),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 20)] <;> norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    have hδA : (Measure.dirac θ).real A = if θ ∈ A then 1 else 0 := by
      by_cases hθ : θ ∈ A <;> simp [measureReal_def, hθ]
    rw [hμA, hδA]
    fin_cases θ <;>
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A <;> simp_all <;> norm_num
  refine le_antisymm (ciSup_le fun A ↦ ?_) ?_
  · simp only [ciSup_pos (MeasurableSpace.measurableSet_top)]
    exact hval A
  · calc (if θ = 0 then (3 / 10 : ℝ) else 17 / 20)
      _ = |threePointAltMeasure.real {θ} - (Measure.dirac θ).real {θ}| := by
          fin_cases θ <;> simp [threePointAltMeasure, measureReal_def] <;> norm_num
      _ = ⨆ (_ : MeasurableSet ({θ} : Set (Fin 3))),
            |threePointAltMeasure.real {θ} - (Measure.dirac θ).real {θ}| :=
          (ciSup_pos (f := fun _ : MeasurableSet ({θ} : Set (Fin 3)) ↦
            |threePointAltMeasure.real {θ} - (Measure.dirac θ).real {θ}|)
            (measurableSet_singleton θ)).symm
      _ ≤ ⨆ (A : Set (Fin 3)) (_ : MeasurableSet A),
            |threePointAltMeasure.real A - (Measure.dirac θ).real A| :=
          le_ciSup hbdd {θ}

/-- **Counterexample to literal Theorem 1 (lines 240–254)**:
On the discrete space $\Omega_2 = \mathrm{Fin}\,3$ with $n = 0$ and $\Omega_1 = \mathrm{Unit}$,
prior $Q = \frac{3}{5}\delta_0 + \frac{1}{5}\delta_1 + \frac{1}{5}\delta_2$, and sampling kernel
$R(\theta) = \delta_{(*, \theta)}$, the posterior predictive conditional distribution $M_0^*$ has
squared total-variation Bayes risk $\frac{44}{125} = 0.352$, whereas `threePointAltKernel`
achieves strictly smaller Bayes risk $\frac{343}{1000} = 0.343$. -/
theorem erratum_theo1_tv_counterexample :
    let := isProbabilityMeasure_threePointPrior
    let R_post := (sampleKernel threePointKernel 0)†threePointPrior
    (∫ ω, (tvDist (bayesCondDistrib threePointKernel 0 threePointPrior R_post
        (sampleProj ω, futureFst ω))
      (paramCondDistrib threePointKernel threePointPrior (paramProj ω, futureFst ω)) / 2) ^ 2
      ∂(extendedJointMeasure threePointKernel 0 threePointPrior) = 44 / 125) ∧
    (∫ ω, (tvDist (threePointAltKernel (sampleProj ω, futureFst ω))
      (paramCondDistrib threePointKernel threePointPrior (paramProj ω, futureFst ω)) / 2) ^ 2
      ∂(extendedJointMeasure threePointKernel 0 threePointPrior) = 343 / 1000) ∧
    (343 / 1000 : ℝ) < 44 / 125 := by
  have := isProbabilityMeasure_threePointPrior
  dsimp only
  have h1 : ∀ᵐ ω ∂(extendedJointMeasure threePointKernel 0 threePointPrior),
      (tvDist (bayesCondDistrib threePointKernel 0 threePointPrior
          ((sampleKernel threePointKernel 0)†threePointPrior) (sampleProj ω, futureFst ω))
        (paramCondDistrib threePointKernel threePointPrior (paramProj ω, futureFst ω)) / 2) ^ 2 =
        (if paramProj ω = 0 then (2 / 5 : ℝ) else 4 / 5) ^ 2 := by
    filter_upwards [threePoint_condDistrib_param, threePoint_condDistrib_bayes] with ω hp hb
    rw [hp, hb, tvDist_threePointPrior_dirac]
  have h2 : ∀ᵐ ω ∂(extendedJointMeasure threePointKernel 0 threePointPrior),
      (tvDist (threePointAltKernel (sampleProj ω, futureFst ω))
        (paramCondDistrib threePointKernel threePointPrior (paramProj ω, futureFst ω)) / 2) ^ 2 =
        (if paramProj ω = 0 then (3 / 10 : ℝ) else 17 / 20) ^ 2 := by
    filter_upwards [threePoint_condDistrib_param] with ω hp
    rw [hp, threePointAltKernel, Kernel.const_apply, tvDist_threePointAlt_dirac]
  have hmap_q : (extendedJointMeasure threePointKernel 0 threePointPrior).map paramProj =
      threePointPrior :=
    extendedJointMeasure_map_paramProj threePointKernel 0 threePointPrior
  rw [integral_congr_ae h1, integral_congr_ae h2]
  have hint1 : (∫ ω, (if paramProj ω = 0 then (2 / 5 : ℝ) else 4 / 5) ^ 2
      ∂(extendedJointMeasure threePointKernel 0 threePointPrior)) =
      ∫ θ, (if θ = 0 then (2 / 5 : ℝ) else 4 / 5) ^ 2 ∂threePointPrior := by
    have hf1 : AEStronglyMeasurable (fun θ : Fin 3 ↦ (if θ = 0 then (2 / 5 : ℝ) else 4 / 5) ^ 2)
        ((extendedJointMeasure threePointKernel 0 threePointPrior).map paramProj) := by fun_prop
    have hmap_int := integral_map (by fun_prop) hf1
    rw [hmap_q] at hmap_int
    exact hmap_int.symm
  have hint2 : (∫ ω, (if paramProj ω = 0 then (3 / 10 : ℝ) else 17 / 20) ^ 2
      ∂(extendedJointMeasure threePointKernel 0 threePointPrior)) =
      ∫ θ, (if θ = 0 then (3 / 10 : ℝ) else 17 / 20) ^ 2 ∂threePointPrior := by
    have hf2 : AEStronglyMeasurable (fun θ : Fin 3 ↦ (if θ = 0 then (3 / 10 : ℝ) else 17 / 20) ^ 2)
        ((extendedJointMeasure threePointKernel 0 threePointPrior).map paramProj) := by fun_prop
    have hmap_int := integral_map (by fun_prop) hf2
    rw [hmap_q] at hmap_int
    exact hmap_int.symm
  rw [hint1, hint2, integral_threePointPrior, integral_threePointPrior]
  refine ⟨?_, ?_, by norm_num⟩ <;> simp <;> norm_num

/-- **Counterexample to literal Theorem 2 (lines 305–317)**:
On $\Omega_2 = \mathrm{Fin}\,3$ equipped with counting measure $\mu_2 = \mathrm{Measure.count}$,
the posterior predictive conditional density $p_0^*(x) = \frac{3}{5}\mathbf{1}_{x=0} +
\frac{1}{5}\mathbf{1}_{x=1} + \frac{1}{5}\mathbf{1}_{x=2}$ has $L^1(\mu_2)$-squared Bayes risk
$\frac{176}{125} = 1.408$, whereas $p_{\mathrm{alt}}(x) = \frac{7}{10}\mathbf{1}_{x=0} +
\frac{3}{20}\mathbf{1}_{x=1} + \frac{3}{20}\mathbf{1}_{x=2}$ achieves strictly smaller Bayes risk
$\frac{343}{250} = 1.372$. -/
theorem erratum_theo2_l1_counterexample :
    let p_post : Fin 3 → ℝ := fun x ↦ if x = 0 then 3 / 5 else 1 / 5
    let p_alt : Fin 3 → ℝ := fun x ↦ if x = 0 then 7 / 10 else 3 / 20
    let p_true : Fin 3 → Fin 3 → ℝ := fun θ x ↦ if x = θ then 1 else 0
    (∫ θ, (∫ x, |p_post x - p_true θ x| ∂Measure.count) ^ 2 ∂threePointPrior = 176 / 125) ∧
    (∫ θ, (∫ x, |p_alt x - p_true θ x| ∂Measure.count) ^ 2 ∂threePointPrior = 343 / 250) ∧
    (343 / 250 : ℝ) < 176 / 125 := by
  dsimp only
  have h1 : ∀ θ : Fin 3,
      (∫ x, |(if x = 0 then (3 / 5 : ℝ) else 1 / 5) - (if x = θ then 1 else 0)|
        ∂Measure.count) ^ 2 =
        4 * (if θ = 0 then (2 / 5 : ℝ) else 4 / 5) ^ 2 := by
    intro θ
    rw [integral_count]
    fin_cases θ <;> simp [Fin.sum_univ_three] <;> norm_num
  have h2 : ∀ θ : Fin 3,
      (∫ x, |(if x = 0 then (7 / 10 : ℝ) else 3 / 20) - (if x = θ then 1 else 0)|
        ∂Measure.count) ^ 2 =
        4 * (if θ = 0 then (3 / 10 : ℝ) else 17 / 20) ^ 2 := by
    intro θ
    rw [integral_count]
    fin_cases θ <;> simp [Fin.sum_univ_three] <;> norm_num
  simp_rw [h1, h2]
  rw [integral_threePointPrior, integral_threePointPrior]
  refine ⟨?_, ?_, by norm_num⟩ <;> simp <;> norm_num

/-- **Counterexample to literal Theorem 3 (lines 348–353)**:
Embedding $\mathrm{Fin}\,3 \hookrightarrow \mathbb{R}$ as $\{0, 1, 2\}$ with prior
$Q = \frac{3}{5}\delta_0 + \frac{1}{5}\delta_1 + \frac{1}{5}\delta_2$ and $P_\theta =
\delta_\theta$, the posterior predictive distribution function
$F_0^*(t) = \frac{3}{5}\mathbf{1}_{t \ge 0} + \frac{1}{5}\mathbf{1}_{t \ge 1} +
\frac{1}{5}\mathbf{1}_{t \ge 2}$ has $L^\infty$-squared (Kolmogorov) Bayes risk
$\frac{37}{125} = 0.296$, whereas
$F_{\mathrm{alt}}(t) = \frac{13}{20}\mathbf{1}_{t \ge 0} + \frac{3}{20}\mathbf{1}_{t \ge 1} +
\frac{1}{5}\mathbf{1}_{t \ge 2}$ achieves strictly smaller Bayes risk $\frac{143}{500} = 0.286$. -/
theorem erratum_theo3_kolmogorov_counterexample :
    let F_post : ℝ → ℝ := fun t ↦
      (if 0 ≤ t then 3 / 5 else 0) + (if 1 ≤ t then 1 / 5 else 0) + (if 2 ≤ t then 1 / 5 else 0)
    let F_alt : ℝ → ℝ := fun t ↦
      (if 0 ≤ t then 13 / 20 else 0) + (if 1 ≤ t then 3 / 20 else 0) + (if 2 ≤ t then 1 / 5 else 0)
    let F_true : Fin 3 → ℝ → ℝ := fun θ t ↦ if (θ : ℝ) ≤ t then 1 else 0
    (∫ θ, (⨆ t : ℝ, |F_post t - F_true θ t|) ^ 2 ∂threePointPrior = 37 / 125) ∧
    (∫ θ, (⨆ t : ℝ, |F_alt t - F_true θ t|) ^ 2 ∂threePointPrior = 143 / 500) ∧
    (143 / 500 : ℝ) < 37 / 125 := by
  dsimp only
  let F_post : ℝ → ℝ := fun t ↦
    (if 0 ≤ t then 3 / 5 else 0) + (if 1 ≤ t then 1 / 5 else 0) + (if 2 ≤ t then 1 / 5 else 0)
  let F_alt : ℝ → ℝ := fun t ↦
    (if 0 ≤ t then 13 / 20 else 0) + (if 1 ≤ t then 3 / 20 else 0) + (if 2 ≤ t then 1 / 5 else 0)
  let F_true : Fin 3 → ℝ → ℝ := fun θ t ↦ if (θ : ℝ) ≤ t then 1 else 0
  have hinterval : ∀ (f : ℝ → ℝ) (c0 c1 c2 c3 : ℝ),
      (∀ t < 0, f t = c0) → (∀ t, 0 ≤ t → t < 1 → f t = c1) →
      (∀ t, 1 ≤ t → t < 2 → f t = c2) → (∀ t, 2 ≤ t → f t = c3) →
      ∀ t : ℝ, f t ≤ max (max c0 c1) (max c2 c3) := by
    intro f c0 c1 c2 c3 h0 h1 h2 h3 t
    by_cases ht0 : t < 0
    · rw [h0 t ht0]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · push Not at ht0
      by_cases ht1 : t < 1
      · rw [h1 t ht0 ht1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      · push Not at ht1
        by_cases ht2 : t < 2
        · rw [h2 t ht1 ht2]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        · push Not at ht2
          rw [h3 t ht2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hsup_post : ∀ θ : Fin 3,
      (⨆ t : ℝ, |F_post t - F_true θ t|) =
        match θ with | 0 => 2 / 5 | 1 => 3 / 5 | 2 => 4 / 5 := by
    intro θ
    have hbdd : BddAbove (Set.range fun t : ℝ ↦ |F_post t - F_true θ t|) :=
      ⟨2, by rintro _ ⟨t, rfl⟩; simp only [F_post, F_true]; split_ifs <;> norm_num⟩
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · fin_cases θ
      · refine (hinterval (fun t ↦ |F_post t - F_true 0 t|) (0 : ℝ) (2 / 5) (1 / 5) 0
          (fun s hs ↦ by simp [F_post, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_post, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
      · refine (hinterval (fun t ↦ |F_post t - F_true 1 t|) (0 : ℝ) (3 / 5) (1 / 5) 0
          (fun s hs ↦ by simp [F_post, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_post, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
      · refine (hinterval (fun t ↦ |F_post t - F_true 2 t|) (0 : ℝ) (3 / 5) (4 / 5) 0
          (fun s hs ↦ by simp [F_post, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_post, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_post, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
    · fin_cases θ
      · calc (2 / 5 : ℝ) = |F_post 0 - F_true 0 0| := by simp [F_post, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_post t - F_true 0 t| := le_ciSup hbdd 0
      · calc (3 / 5 : ℝ) = |F_post 0 - F_true 1 0| := by simp [F_post, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_post t - F_true 1 t| := le_ciSup hbdd 0
      · calc (4 / 5 : ℝ) = |F_post 1 - F_true 2 1| := by simp [F_post, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_post t - F_true 2 t| := le_ciSup hbdd 1
  have hsup_alt : ∀ θ : Fin 3,
      (⨆ t : ℝ, |F_alt t - F_true θ t|) =
        match θ with | 0 => 7 / 20 | 1 => 13 / 20 | 2 => 4 / 5 := by
    intro θ
    have hbdd : BddAbove (Set.range fun t : ℝ ↦ |F_alt t - F_true θ t|) :=
      ⟨2, by rintro _ ⟨t, rfl⟩; simp only [F_alt, F_true]; split_ifs <;> norm_num⟩
    refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
    · fin_cases θ
      · refine (hinterval (fun t ↦ |F_alt t - F_true 0 t|) (0 : ℝ) (7 / 20) (1 / 5) 0
          (fun s hs ↦ by simp [F_alt, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_alt, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
      · refine (hinterval (fun t ↦ |F_alt t - F_true 1 t|) (0 : ℝ) (13 / 20) (1 / 5) 0
          (fun s hs ↦ by simp [F_alt, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_alt, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
      · refine (hinterval (fun t ↦ |F_alt t - F_true 2 t|) (0 : ℝ) (13 / 20) (4 / 5) 0
          (fun s hs ↦ by simp [F_alt, F_true, not_le.mpr hs,
            not_le.mpr (by linarith : s < 1), not_le.mpr (by linarith : s < 2)])
          (fun s hs0 hs1 ↦ by
            simp [F_alt, F_true, hs0, not_le.mpr hs1, not_le.mpr (by linarith : s < 2)]
            norm_num)
          (fun s hs1 hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s), hs1, not_le.mpr hs2]
            norm_num)
          (fun s hs2 ↦ by
            simp [F_alt, F_true, (by linarith : (0 : ℝ) ≤ s),
              (by linarith : (1 : ℝ) ≤ s), hs2]
            norm_num) t).trans_eq (by norm_num)
    · fin_cases θ
      · calc (7 / 20 : ℝ) = |F_alt 0 - F_true 0 0| := by simp [F_alt, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_alt t - F_true 0 t| := le_ciSup hbdd 0
      · calc (13 / 20 : ℝ) = |F_alt 0 - F_true 1 0| := by simp [F_alt, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_alt t - F_true 1 t| := le_ciSup hbdd 0
      · calc (4 / 5 : ℝ) = |F_alt 1 - F_true 2 1| := by simp [F_alt, F_true]; norm_num
          _ ≤ ⨆ t : ℝ, |F_alt t - F_true 2 t| := le_ciSup hbdd 1
  change (∫ θ, (⨆ t : ℝ, |F_post t - F_true θ t|) ^ 2 ∂threePointPrior = 37 / 125) ∧
    (∫ θ, (⨆ t : ℝ, |F_alt t - F_true θ t|) ^ 2 ∂threePointPrior = 143 / 500) ∧
    (143 / 500 : ℝ) < 37 / 125
  simp_rw [hsup_post, hsup_alt]
  rw [integral_threePointPrior, integral_threePointPrior]
  refine ⟨?_, ?_, by norm_num⟩ <;> simp <;> norm_num

end ThreePointCounterexample

section ExampleErrata

/-- **Counterexample to Example 2 conditional PMF formulas (lines 497–502)**:
At sample size $n = 1$ with observation $k' = ((0, 0))$, the paper's formula yields
$\frac{4}{6}, \frac{2}{6}, \frac{5}{7}, \frac{2}{7}$, disagreeing with the true Bayes conditional
probabilities $\frac{2}{5}, \frac{3}{5}, \frac{2}{5}, \frac{3}{5}$. -/
theorem erratum_example2_condPMF_counterexample :
    let k' : Fin 1 → Bool × Bool := fun _ ↦ (false, false)
    let paperFormula (k₁ k₂ : Bool) : ℝ :=
      match k₁, k₂ with
      | false, false => (2 * 1 + 2 : ℝ) / (2 * 1 + countSndFalse k' + 2 * count01 k' + 3)
      | false, true  => (countSndFalse k' + 2 * count01 k' + 1 : ℝ) /
          (2 * 1 + countSndFalse k' + 2 * count01 k' + 3)
      | true, false  => (2 * 1 + 3 : ℝ) / (2 * 1 + countSndFalse k' + 2 * count01 k' + 4)
      | true, true   => (countSndFalse k' + 2 * count01 k' + 1 : ℝ) /
          (2 * 1 + countSndFalse k' + 2 * count01 k' + 4)
    coinBayesCondPMF 1 k' false false = 2 / 5 ∧ paperFormula false false = 2 / 3 ∧
    coinBayesCondPMF 1 k' false true  = 3 / 5 ∧ paperFormula false true  = 1 / 3 ∧
    coinBayesCondPMF 1 k' true  false = 2 / 5 ∧ paperFormula true  false = 5 / 7 ∧
    coinBayesCondPMF 1 k' true  true  = 3 / 5 ∧ paperFormula true  true  = 2 / 7 := by
  dsimp only
  have hc00 : count00 (fun _ : Fin 1 ↦ (false, false)) = 1 := by decide
  have hc01 : count01 (fun _ : Fin 1 ↦ (false, false)) = 0 := by decide
  have hc10 : count10 (fun _ : Fin 1 ↦ (false, false)) = 0 := by decide
  have hc11 : count11 (fun _ : Fin 1 ↦ (false, false)) = 0 := by decide
  have ha : coinAlpha (fun _ : Fin 1 ↦ (false, false)) = 1 := by
    rw [coinAlpha_def, countSndFalse_def, hc00, hc10, hc11]
  have hb : coinBeta (fun _ : Fin 1 ↦ (false, false)) = 1 := by
    rw [coinBeta_def, countSndFalse_def, hc00, hc10, hc01]
  have hsf : countSndFalse (fun _ : Fin 1 ↦ (false, false)) = 1 := by
    rw [countSndFalse_def, hc00, hc10]
  simp only [coinBayesCondPMF_false_false, coinBayesCondPMF_false_true,
    coinBayesCondPMF_true_false, coinBayesCondPMF_true_true, ha, hb, hsf, hc01]
  norm_num

/-- **Counterexample to Example 3 algebraic expressions (lines 535, 593, 595, 616, 627)**:
Evaluated at $\sigma = 1, \rho = 1/2, \tau = 1, n = 0$:
1. Line 535 variance $\sigma^2\sqrt{1 - \rho^2} = \frac{\sqrt{3}}{2} \ne
   \frac{3}{4} = \sigma^2(1 - \rho^2)$.
2. Line 593 $A_2 = \frac{(n+1)(1+\rho)}{\sigma^2} + \frac{1}{2\tau^2} = 2 \ne \frac{7}{6}$.
3. Line 616 $\rho_1 = \frac{B_3}{2 A_3} = -\frac{3}{4} \ne \frac{3}{4}$.
4. Line 627 denominator $2(1-\rho_1)(1+\rho)^2\sigma^2 a_0 = \frac{9}{2} \ne \frac{3}{2}$. -/
theorem erratum_example3_algebra_counterexample :
    let σ : ℝ := 1
    let ρ : ℝ := 1 / 2
    let τ : ℝ := 1
    let n : ℕ := 0
    let D := 2 * (n + 1 : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)
    let A3 := 1 / (2 * σ ^ 2 * (1 - ρ ^ 2)) - τ ^ 2 / (2 * σ ^ 2 * (1 + ρ) * D)
    let B3 := -ρ / (σ ^ 2 * (1 - ρ ^ 2)) - τ ^ 2 / (σ ^ 2 * (1 + ρ) * D)
    let a0 := 2 * (n + 1 : ℝ) * (1 + ρ) + σ ^ 2 / τ ^ 2
    (σ ^ 2 * (1 - ρ ^ 2) = 3 / 4 ∧ σ ^ 2 * Real.sqrt (1 - ρ ^ 2) ≠ 3 / 4) ∧
    ((n + 1 : ℝ) / (σ ^ 2 * (1 + ρ)) + 1 / (2 * τ ^ 2) = 7 / 6 ∧
      (n + 1 : ℝ) * (1 + ρ) / σ ^ 2 + 1 / (2 * τ ^ 2) = 2) ∧
    (normalPostPredRho σ ρ τ n = 3 / 4 ∧ B3 / (2 * A3) = -3 / 4) ∧
    (2 * (n : ℝ) + (1 + ρ) * (σ ^ 2 / τ ^ 2) = 3 / 2 ∧
      2 * (1 - normalPostPredRho σ ρ τ n) * (1 + ρ) ^ 2 * σ ^ 2 * a0 = 9 / 2) := by
  dsimp only
  have hrho : normalPostPredRho 1 (1 / 2) 1 0 = 3 / 4 := by
    rw [normalPostPredRho_def]; simp only [Nat.cast_zero]; norm_num
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 3 / 4 := by
    intro h
    have hsq : (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 = (3 / 4 : ℝ) ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨⟨by norm_num, by simpa using hsqrt⟩,
    ⟨by simp only [Nat.cast_zero]; norm_num, by simp only [Nat.cast_zero]; norm_num⟩,
    ⟨hrho, by simp only [Nat.cast_zero]; norm_num⟩,
    ⟨by simp only [Nat.cast_zero]; norm_num, by rw [hrho]; simp only [Nat.cast_zero]; norm_num⟩⟩

end ExampleErrata

end Papers.arxiv_2110_13427
