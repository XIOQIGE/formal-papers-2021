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

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Papers.arxiv_2110_13427.Framework

import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Bayes Estimator of the Conditional Distribution

This module formalizes Section 3 (Bayes estimator of the conditional distribution) of
A. G. Nogales, *Optimal Bayesian Estimation of a Regression Curve, a Conditional Density and a
Conditional Distribution* (`arXiv:2110.13427v1`).

## Main declarations

- `Papers.arxiv_2110_13427.paramCondDistrib`, `Papers.arxiv_2110_13427.bayesCondDistrib`:
  the true conditional distribution kernel $P_\theta^{X_2 \mid X_1 = x_1}$ and posterior predictive
  conditional distribution kernel $M_n^*(x', x_1, \cdot)$.
- `Papers.arxiv_2110_13427.condExp_paramCondDistrib_real_eq`,
  `Papers.arxiv_2110_13427.condExp_paramCondDistrib_real_sub_eq`:
  Lemma 1, identifying the conditional expectation of
  $H_{A_2}(x', x_1, \theta) := P_\theta^{X_2 \mid X_1 = x_1}(A_2)$ given $(\pi', \pi_1)$ under
  $\Pi_n$ with $M_n^*(\pi', \pi_1, A_2)$.
- `Papers.arxiv_2110_13427.tvDist_eq_two_mul_iSup_abs`,
  `Papers.arxiv_2110_13427.tvDist_half_eq_iSup_abs`,
  `Papers.arxiv_2110_13427.bayesCondDistrib_pointwise_optimal`:
  total variation supremum identity and eventwise $L^2(\Pi_n)$ Bayes optimality of $M_n^*$.
  Global binary and universal factor-4 total-variation bounds appear in
  `Papers.arxiv_2110_13427.TotalVariationRisk`.

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 3 (`Bayes estimator of
  the conditional distribution`, lines 208–266), including Theorem 1 (lines
  240–254) and Lemma 1 (lines 262–265).

## Formalization notes

- In Theorem 1 (lines 240–254), interchanging $\sup_{A_2 \in \mathcal{A}_2}$ with conditional
  expectation holds with constant $1$ eventwise (and on binary spaces), and up to the universal
  factor $4$ on arbitrary countably generated standard Borel spaces; see
  `Papers.arxiv_2110_13427.TotalVariationRisk` and `README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2110_13427

section CondDistribKernels

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₂]

/-- Regular conditional distribution kernel
$P_\theta^{X_2 \mid X_1 = x_1} = R_\theta^{\pi_2 \mid \pi_1 = x_1}$ extracted from $Q \otimes R$. -/
@[expose] noncomputable def paramCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] : Kernel (Θ × Ω₁) Ω₂ :=
  condDistrib (fun p : Θ × Ω₁ × Ω₂ ↦ p.2.2) (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) (Q ⊗ₘ R)

/-- Posterior predictive conditional distribution kernel
$M_n^*(x', x_1, \cdot) = ({R_{n,x'}^*}^R)^{\pi_2 \mid \pi_1 = x_1}$ extracted from
$\beta_{12,n,Q}^* \otimes {R_n^*}^R$. -/
@[expose] noncomputable def bayesCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post] :
    Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂ :=
  condDistrib (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ q.2.2)
    (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ (q.1, q.2.1))
    ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post)

lemma paramCondDistrib_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    paramCondDistrib R Q =
      condDistrib (fun p : Θ × Ω₁ × Ω₂ ↦ p.2.2) (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1))
        (Q ⊗ₘ R) := rfl

lemma bayesCondDistrib_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post] :
    bayesCondDistrib R n Q R_post =
      condDistrib (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ q.2.2)
        (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ (q.1, q.2.1))
        ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post) := rfl

instance instIsMarkovKernelParamCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] : IsMarkovKernel (paramCondDistrib R Q) := by
  rw [paramCondDistrib_def]
  infer_instance

instance instIsMarkovKernelBayesCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post] :
    IsMarkovKernel (bayesCondDistrib R n Q R_post) := by
  rw [bayesCondDistrib_def]
  infer_instance

/-- Disintegration of $Q \otimes R$ through `paramCondDistrib R Q`. -/
lemma compProd_paramCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    ((Q ⊗ₘ R).map (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1))) ⊗ₘ paramCondDistrib R Q =
      (Q ⊗ₘ R).map (fun p : Θ × Ω₁ × Ω₂ ↦ ((p.1, p.2.1), p.2.2)) :=
  compProd_map_condDistrib (by fun_prop) (by fun_prop)

/-- Disintegration of $\beta_{12,n,Q}^* \otimes {R_n^*}^R$ through `bayesCondDistrib`. -/
lemma compProd_bayesCondDistrib (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post] :
    (((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post).map
        (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ (q.1, q.2.1))) ⊗ₘ
      bayesCondDistrib R n Q R_post =
      ((priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post).map
        (fun q : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ ↦ ((q.1, q.2.1), q.2.2)) :=
  compProd_map_condDistrib (by fun_prop) (by fun_prop)

/-- Fiberwise disintegration of $R_\theta$ for $Q$-almost every $\theta$:
$R_\theta^{\pi_1} \otimes P_\theta^{X_2 \mid X_1} = R_\theta$. -/
lemma paramCondDistrib_ae_compProd [StandardBorelSpace Ω₁]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    ∀ᵐ θ ∂Q, ((R θ).map Prod.fst) ⊗ₘ
      Kernel.comap (paramCondDistrib R Q) (Prod.mk θ) measurable_prodMk_left = R θ := by
  have hfiber : ∀ θ : Θ,
      IsMarkovKernel (Kernel.comap (paramCondDistrib R Q) (Prod.mk θ) measurable_prodMk_left) :=
    fun θ ↦ ⟨fun x₁ ↦ by simp only [Kernel.coe_comap, Function.comp_apply]; infer_instance⟩
  let κ : Kernel Θ (Ω₁ × Ω₂) :=
    { toFun := fun θ ↦ ((R θ).map Prod.fst) ⊗ₘ
        Kernel.comap (paramCondDistrib R Q) (Prod.mk θ) measurable_prodMk_left
      measurable' := by
        refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
          generateFrom_prod.symm isPiSystem_prod ?_
        rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
        have heq : (fun θ ↦ (((R θ).map Prod.fst) ⊗ₘ
            Kernel.comap (paramCondDistrib R Q) (Prod.mk θ) measurable_prodMk_left) (A₁ ×ˢ A₂)) =
            fun θ ↦ ∫⁻ x, A₁.indicator (fun x₁ ↦ paramCondDistrib R Q (θ, x₁) A₂) x.1
              ∂(R θ) := by
          ext θ
          rw [Measure.compProd_apply_prod hA₁ hA₂, ← lintegral_indicator hA₁]
          simp only [Kernel.comap_apply]
          exact lintegral_map (((Kernel.measurable_coe _ hA₂).comp measurable_prodMk_left).indicator
            hA₁) measurable_fst
        rw [heq]
        refine Measurable.lintegral_kernel_prod_right ?_
        exact ((Kernel.measurable_coe _ hA₂).comp (by fun_prop)).indicator
          (hA₁.preimage (by fun_prop)) }
  have hκ : IsMarkovKernel κ := ⟨fun θ ↦ by dsimp [κ]; infer_instance⟩
  have hf1 : Measurable (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf2 : Measurable (fun p : Θ × Ω₁ × Ω₂ ↦ ((p.1, p.2.1), p.2.2)) :=
    hf1.prodMk (measurable_snd.comp measurable_snd)
  have hcomp : Q ⊗ₘ κ = Q ⊗ₘ R := by
    refine Measure.ext_prod fun {T A} hT hA ↦ ?_
    rw [Measure.compProd_apply_prod hT hA, Measure.compProd_apply_prod hT hA]
    let S : Set ((Θ × Ω₁) × Ω₂) := {q | q.1.1 ∈ T ∧ (q.1.2, q.2) ∈ A}
    have hS : MeasurableSet S :=
      (hT.preimage (measurable_fst.comp measurable_fst)).inter
        (hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h1 : ∫⁻ θ in T, κ θ A ∂Q =
        (((Q ⊗ₘ R).map (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1))) ⊗ₘ paramCondDistrib R Q) S := by
      rw [Measure.compProd_apply hS]
      have hmap : (Q ⊗ₘ R).map (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) =
          Q ⊗ₘ (R.map Prod.fst) := by
        have hcomp2 : (fun p : Θ × Ω₁ × Ω₂ ↦ (p.1, p.2.1)) =
            Prod.map id (Prod.fst (α := Ω₁) (β := Ω₂)) := rfl
        rw [hcomp2, ← Measure.compProd_map measurable_fst]
      have hrew : (fun a : Θ × Ω₁ ↦ ((paramCondDistrib R Q) a) (Prod.mk a ⁻¹' S)) =
          fun a : Θ × Ω₁ ↦ ∫⁻ b : Ω₂, S.indicator (1 : (Θ × Ω₁) × Ω₂ → ℝ≥0∞) (a, b)
            ∂((paramCondDistrib R Q) a) := by
        ext a
        rw [← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
        exact lintegral_congr fun _ ↦ rfl
      rw [hmap, hrew, Measure.lintegral_compProd
        (f := fun a : Θ × Ω₁ ↦ ∫⁻ b : Ω₂, S.indicator (1 : (Θ × Ω₁) × Ω₂ → ℝ≥0∞) (a, b)
          ∂((paramCondDistrib R Q) a))
        ((measurable_const.indicator hS).lintegral_kernel_prod_right')]
      refine (lintegral_indicator hT _).symm.trans ?_
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ T
      · simp only [Set.indicator_of_mem hθ]
        change (Measure.map Prod.fst (R θ) ⊗ₘ
            Kernel.comap (paramCondDistrib R Q) (Prod.mk θ) measurable_prodMk_left) A = _
        rw [Measure.compProd_apply hA, Kernel.map_apply _ measurable_fst]
        refine lintegral_congr fun x₁ ↦ ?_
        have hpre2 : (fun x₂ : Ω₂ ↦ S.indicator (1 : (Θ × Ω₁) × Ω₂ → ℝ≥0∞) ((θ, x₁), x₂)) =
            (Prod.mk x₁ ⁻¹' A).indicator 1 := by
          ext x₂; by_cases hx : (x₁, x₂) ∈ A <;> simp [S, hθ, hx]
        simp only [Kernel.comap_apply, hpre2,
          lintegral_indicator_one (hA.preimage measurable_prodMk_left)]
      · simp [S, hθ]
    have hpre : (fun p : Θ × Ω₁ × Ω₂ ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' S = T ×ˢ A := by
      ext ⟨θ, x₁, x₂⟩; simp [S]
    rw [h1, compProd_paramCondDistrib, Measure.map_apply hf2 hS, hpre,
      Measure.compProd_apply (hT.prod hA), ← lintegral_indicator hT (fun θ ↦ (R θ) A)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ T
    · simp only [Set.indicator_of_mem hθ]
      have hpre2 : Prod.mk θ ⁻¹' (T ×ˢ A) = A := by ext x; simp [hθ]
      rw [hpre2]
    · simp only [Set.indicator_of_notMem hθ]
      have hpre2 : Prod.mk θ ⁻¹' (T ×ˢ A) = ∅ := by ext x; simp [hθ]
      rw [hpre2, measure_empty]
  have hne : Nonempty (Ω₁ × Ω₂) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set (Θ × Ω₁ × Ω₂)) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : (Q ⊗ₘ R) Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  have : Nonempty (Ω₁ × Ω₂) := hne
  have hfst : (Q ⊗ₘ R).map Prod.fst = Q := Measure.fst_compProd Q R
  have hc1 : condDistrib Prod.snd Prod.fst (Q ⊗ₘ R) =ᵐ[Q] κ := by
    have := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := Q ⊗ₘ R) (κ := κ)
      measurable_fst measurable_snd (by rw [hfst, hcomp]; exact Measure.map_id)
    rwa [hfst] at this
  have hc2 : condDistrib Prod.snd Prod.fst (Q ⊗ₘ R) =ᵐ[Q] R := by
    have := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := Q ⊗ₘ R) (κ := R)
      measurable_fst measurable_snd (by rw [hfst]; exact Measure.map_id)
    rwa [hfst] at this
  filter_upwards [hc1, hc2] with θ hθ1 hθ2
  exact hθ1.symm.trans hθ2

/-- Fiberwise disintegration of the posterior predictive distribution ${R_{n,x'}^*}^R$ for
$\beta_{12,n,Q}^*$-almost every $x'$. -/
lemma bayesCondDistrib_ae_compProd [StandardBorelSpace Ω₁]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post] :
    ∀ᵐ x' ∂(priorPredictive R n Q), ((posteriorPredictive R R_post x').map Prod.fst) ⊗ₘ
      Kernel.comap (bayesCondDistrib R n Q R_post) (Prod.mk x') measurable_prodMk_left =
      posteriorPredictive R R_post x' := by
  simpa only [bayesCondDistrib_def, paramCondDistrib_def] using
    paramCondDistrib_ae_compProd (posteriorPredictive R R_post) (priorPredictive R n Q)

end CondDistribKernels

/-! ### Lemma 1: Conditional Expectation of $H_{A_2}(x', x_1, \theta)$ -/

section Lemma1

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₂]

/-- **Lemma 1**: For every measurable event $A_2 \in \mathcal{A}_2$, the
conditional expectation under $\Pi_n$ of
$H_{A_2}(x', x_1, \theta) := P_\theta^{X_2 \mid X_1 = x_1}(A_2)$ given $(\pi', \pi_1) = (x', x_1)$
equals $M_n^*(x', x_1, A_2)$ almost everywhere. -/
theorem condExp_paramCondDistrib_real_eq
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    (extendedJointMeasure R n Q)[
      fun ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂ |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[
      extendedJointMeasure R n Q]
      fun ω ↦ (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω)).real A₂ := by
  let P := extendedJointMeasure R n Q
  let Y : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → (Fin n → Ω₁ × Ω₂) × Ω₁ :=
    fun ω ↦ (sampleProj ω, futureFst ω)
  have hY : Measurable Y := by fun_prop
  let φ_param : Θ × Ω₁ → ℝ := fun p ↦ (paramCondDistrib R Q p).real A₂
  let φ_bayes : (Fin n → Ω₁ × Ω₂) × Ω₁ → ℝ :=
    fun z ↦ (bayesCondDistrib R n Q R_post z).real A₂
  have hφ_param_meas : Measurable φ_param := (Kernel.measurable_coe _ hA₂).ennreal_toReal
  have hφ_bayes_meas : Measurable φ_bayes := (Kernel.measurable_coe _ hA₂).ennreal_toReal
  have hH_int : Integrable (fun ω ↦ φ_param (paramProj ω, futureFst ω)) P := by
    refine Integrable.of_bound (hφ_param_meas.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hg_int : Integrable (fun ω ↦ φ_bayes (Y ω)) P := by
    refine Integrable.of_bound (hφ_bayes_meas.comp hY).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hH_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ ?_).symm
  · rintro s ⟨B, hB, rfl⟩ _
    let ν : Measure ((Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂) :=
      (priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post
    let U : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ → (Fin n → Ω₁ × Ω₂) × Ω₁ :=
      fun q ↦ (q.1, q.2.1)
    let V : (Fin n → Ω₁ × Ω₂) × Ω₁ × Ω₂ → Ω₂ := fun q ↦ q.2.2
    have hU : Measurable U := by fun_prop
    have hV : Measurable V := by fun_prop
    have hmapY : P.map Y = ν.map U := by
      have hcomp : Y = U ∘ fun ω ↦ (sampleProj ω, futureProj ω) := rfl
      rw [hcomp, ← Measure.map_map hU (by fun_prop),
        extendedJointMeasure_map_sampleProj_futureProj R n Q R_post hpost]
    have hLHS : ∫ ω in Y ⁻¹' B, φ_bayes (Y ω) ∂P =
        (P (Y ⁻¹' B ∩ futureSnd ⁻¹' A₂)).toReal := by
      rw [← setIntegral_map hB hφ_bayes_meas.aestronglyMeasurable hY.aemeasurable, hmapY]
      simp_rw [φ_bayes, bayesCondDistrib_def, measureReal_def]
      rw [integral_toReal ((Kernel.measurable_coe _ hA₂).aemeasurable)
        (ae_of_all _ fun _ ↦ measure_lt_top _ _),
        setLIntegral_map hB (Kernel.measurable_coe _ hA₂) hU,
        setLIntegral_preimage_condDistrib hU hV.aemeasurable hA₂ hB]
      have hmap_pair : ν (U ⁻¹' B ∩ V ⁻¹' A₂) = P (Y ⁻¹' B ∩ futureSnd ⁻¹' A₂) := by
        have hpre : (fun ω ↦ (sampleProj ω, futureProj ω)) ⁻¹' (U ⁻¹' B ∩ V ⁻¹' A₂) =
            Y ⁻¹' B ∩ futureSnd ⁻¹' A₂ := by
          ext ⟨x', x, θ⟩; simp [Y, U, V]
        rw [← hpre, ← Measure.map_apply (measurable_sampleProj.prodMk measurable_futureProj)
          ((hB.preimage hU).inter (hA₂.preimage hV)) (s := U ⁻¹' B ∩ V ⁻¹' A₂),
          extendedJointMeasure_map_sampleProj_futureProj R n Q R_post hpost]
      rw [hmap_pair]
    have hRHS : ∫ ω in Y ⁻¹' B, φ_param (paramProj ω, futureFst ω) ∂P =
        (P (Y ⁻¹' B ∩ futureSnd ⁻¹' A₂)).toReal := by
      simp_rw [φ_param, measureReal_def]
      have hmeas_param : Measurable (fun ω ↦ paramCondDistrib R Q (paramProj ω, futureFst ω) A₂) :=
        (Kernel.measurable_coe _ hA₂).comp
          ((measurable_paramProj (n := n) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Θ := Θ)).prodMk
            measurable_futureFst)
      rw [integral_toReal hmeas_param.aemeasurable.restrict
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      have hLHS_enorm :
          (∫⁻ ω in Y ⁻¹' B, paramCondDistrib R Q (paramProj ω, futureFst ω) A₂ ∂P) =
            P (Y ⁻¹' B ∩ futureSnd ⁻¹' A₂) := by
        dsimp only [P]
        rw [← lintegral_indicator (hB.preimage hY),
          lintegral_extendedJointMeasure R n Q (hmeas_param.indicator (hB.preimage hY))]
        let μ₀ : Measure (Θ × Ω₁ × Ω₂) := Q ⊗ₘ R
        let U₀ : Θ × Ω₁ × Ω₂ → Θ × Ω₁ := fun p ↦ (p.1, p.2.1)
        let V₀ : Θ × Ω₁ × Ω₂ → Ω₂ := fun p ↦ p.2.2
        have hU₀ : Measurable U₀ := by fun_prop
        let ψ : Θ × Ω₁ → ℝ≥0∞ :=
          fun u ↦ ∫⁻ x', (Y ⁻¹' B).indicator (1 : ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) → ℝ≥0∞)
            (x', (u.2, Classical.arbitrary Ω₂), u.1) ∂(sampleKernel R n u.1)
        have hψ_meas : Measurable ψ := by
          dsimp only [ψ]
          let κ_u : Kernel (Θ × Ω₁) (Fin n → Ω₁ × Ω₂) :=
            Kernel.comap (sampleKernel R n) Prod.fst measurable_fst
          change Measurable (fun u : Θ × Ω₁ ↦
            ∫⁻ x', (Y ⁻¹' B).indicator 1 (x', (u.2, Classical.arbitrary Ω₂), u.1) ∂κ_u u)
          refine Measurable.lintegral_kernel_prod_right (κ := κ_u) ?_
          exact (measurable_const.indicator (hB.preimage hY)).comp (by fun_prop)
        have hswap_gen : ∀ (g : Θ × Ω₁ × Ω₂ → ℝ≥0∞), Measurable g →
            (∫⁻ θ, ∫⁻ x', ∫⁻ x, (Y ⁻¹' B).indicator (fun ω ↦ g (paramProj ω, futureProj ω))
              (x', x, θ) ∂(R θ) ∂(sampleKernel R n θ) ∂Q) =
            ∫⁻ p, ψ (U₀ p) * g p ∂μ₀ := by
          intro g hg
          dsimp only [μ₀]
          rw [Measure.lintegral_compProd (f := fun p : Θ × Ω₁ × Ω₂ ↦ ψ (U₀ p) * g p)
            (hψ_meas.comp hU₀ |>.mul hg)]
          refine lintegral_congr fun θ ↦ ?_
          rw [lintegral_lintegral_swap
            (f := fun x' x ↦ (Y ⁻¹' B).indicator (fun ω ↦ g (paramProj ω, futureProj ω))
              (x', x, θ))
            (((hg.comp (measurable_paramProj.prodMk measurable_futureProj)).indicator
              (hB.preimage hY)).comp
              (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable]
          refine lintegral_congr fun x ↦ ?_
          have hψ_eq : ψ (θ, x.1) =
              ∫⁻ x', (Y ⁻¹' B).indicator (1 : ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) → ℝ≥0∞)
                (x', x, θ) ∂(sampleKernel R n θ) := by
            refine lintegral_congr fun x' ↦ ?_
            by_cases hx : (x', x.1) ∈ B <;> simp [Y, hx]
          rw [hψ_eq, ← lintegral_mul_const (g (θ, x))
            (f := fun x' : Fin n → Ω₁ × Ω₂ ↦ (Y ⁻¹' B).indicator 1 (x', x, θ))
            ((measurable_const.indicator (hB.preimage hY)).comp
              (measurable_id.prodMk measurable_const))]
          refine lintegral_congr fun x' ↦ ?_
          by_cases hx : (x', x.1) ∈ B <;> simp [Y, hx]
        have hstep1 := hswap_gen (fun p ↦ paramCondDistrib R Q (U₀ p) A₂)
          ((Kernel.measurable_coe _ hA₂).comp hU₀)
        have hstep2 :
            (∫⁻ p, ψ (U₀ p) * paramCondDistrib R Q (U₀ p) A₂ ∂μ₀) =
            ∫⁻ p, ψ (U₀ p) * (V₀ ⁻¹' A₂).indicator (1 : (Θ × Ω₁ × Ω₂) → ℝ≥0∞) p ∂μ₀ := by
          dsimp only [μ₀]
          rw [← lintegral_map (f := fun u : Θ × Ω₁ ↦ ψ u * paramCondDistrib R Q u A₂)
            (hψ_meas.mul (Kernel.measurable_coe _ hA₂)) hU₀]
          have hint1 : ∀ u : Θ × Ω₁, ψ u * paramCondDistrib R Q u A₂ =
              ∫⁻ y, ψ u * A₂.indicator (1 : Ω₂ → ℝ≥0∞) y ∂(paramCondDistrib R Q u) := by
            intro u
            rw [lintegral_const_mul (ψ u) (f := A₂.indicator (1 : Ω₂ → ℝ≥0∞))
              (measurable_const.indicator hA₂), lintegral_indicator_one hA₂, mul_comm]
          simp_rw [hint1]
          have huncurry : Measurable (Function.uncurry
              fun (u : Θ × Ω₁) (y : Ω₂) ↦ ψ u * A₂.indicator (1 : Ω₂ → ℝ≥0∞) y) :=
            (hψ_meas.comp measurable_fst).mul
              ((measurable_const.indicator hA₂).comp measurable_snd)
          change (∫⁻ (a : Θ × Ω₁), ∫⁻ (y : Ω₂),
            Function.uncurry (fun u y ↦ ψ u * A₂.indicator (1 : Ω₂ → ℝ≥0∞) y) (a, y)
            ∂(paramCondDistrib R Q) a ∂Measure.map U₀ (Q ⊗ₘ R)) = _
          rw [← Measure.lintegral_compProd huncurry, compProd_paramCondDistrib,
            lintegral_map huncurry (by fun_prop)]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p.2.2 ∈ A₂ <;> simp [U₀, V₀, hp]
        change (∫⁻ θ, ∫⁻ x', ∫⁻ x, (Y ⁻¹' B).indicator
          (fun ω ↦ paramCondDistrib R Q (U₀ (paramProj ω, futureProj ω)) A₂)
          (x', x, θ) ∂(R θ) ∂(sampleKernel R n θ) ∂Q) = _
        rw [hstep1, hstep2,
          ← hswap_gen (fun p : Θ × Ω₁ × Ω₂ ↦ (V₀ ⁻¹' A₂).indicator 1 p)
            (measurable_const.indicator (hA₂.preimage (measurable_snd.comp measurable_snd))),
          ← lintegral_indicator_one ((hB.preimage hY).inter (hA₂.preimage measurable_futureSnd)),
          lintegral_extendedJointMeasure R n Q
            (f := (Y ⁻¹' B ∩ futureSnd ⁻¹' A₂).indicator 1)
            (measurable_const.indicator
              ((hB.preimage hY).inter (hA₂.preimage measurable_futureSnd)))]
        refine lintegral_congr fun θ ↦ lintegral_congr fun x' ↦ lintegral_congr fun x ↦ ?_
        by_cases hx : (x', x.1) ∈ B <;> by_cases hx₂ : x.2 ∈ A₂ <;> simp [Y, V₀, hx, hx₂]
      rw [hLHS_enorm]
    exact hLHS.trans hRHS.symm
  · exact (hφ_bayes_meas.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- Conditional expectation of the residual
$P_\theta^{X_2 \mid X_1 = x_1}(A_2) - M(x', x_1, A_2)$ given $(\pi', \pi_1)$ under $\Pi_n$. -/
lemma condExp_paramCondDistrib_real_sub_eq
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂) [IsMarkovKernel M]
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    (extendedJointMeasure R n Q)[
      fun ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂ -
        (M (sampleProj ω, futureFst ω)).real A₂ |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =ᵐ[
      extendedJointMeasure R n Q]
      fun ω ↦ (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω)).real A₂ -
        (M (sampleProj ω, futureFst ω)).real A₂ := by
  let P := extendedJointMeasure R n Q
  let Y : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → (Fin n → Ω₁ × Ω₂) × Ω₁ :=
    fun ω ↦ (sampleProj ω, futureFst ω)
  have hY : Measurable Y := by fun_prop
  have hH_int : Integrable
      (fun ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂) P := by
    refine Integrable.of_bound
      (((Kernel.measurable_coe _ hA₂).ennreal_toReal.comp (by fun_prop)).aestronglyMeasurable)
      1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hM_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun ω ↦ (M (Y ω)).real A₂) :=
    ((Kernel.measurable_coe _ hA₂).ennreal_toReal.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hM_int : Integrable (fun ω ↦ (M (Y ω)).real A₂) P := by
    refine Integrable.of_bound
      (hM_meas.mono hY.comap_le).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsub := condExp_sub hH_int hM_int (MeasurableSpace.comap Y inferInstance)
  have hfix : (extendedJointMeasure R n Q)[fun ω ↦ (M (sampleProj ω, futureFst ω)).real A₂ |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] =
      fun ω ↦ (M (sampleProj ω, futureFst ω)).real A₂ :=
    condExp_of_stronglyMeasurable hY.comap_le hM_meas hM_int
  have hlem := condExp_paramCondDistrib_real_eq R n Q R_post hpost hA₂
  filter_upwards [hsub, hlem] with ω h1 h2
  change (extendedJointMeasure R n Q)[
      (fun ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂) -
      (fun ω ↦ (M (sampleProj ω, futureFst ω)).real A₂) |
      MeasurableSpace.comap (fun ω ↦ (sampleProj ω, futureFst ω)) inferInstance] ω = _
  rw [h1]
  simp only [Pi.sub_apply]
  rw [h2, hfix]

end Lemma1

/-! ### Section 3 & Theorem 1: Bayes Estimation of the Conditional Distribution -/

section TotalVariationSupremum

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_measureReal_sub_le_tvDist_of_measurableSet (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDist μ ν := by
  obtain ⟨S, hS_decomp⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hS : MeasurableSet S := hS_decomp.measurableSet
  have htv : tvDist μ ν = ν.real S - μ.real S + (μ.real Sᶜ - ν.real Sᶜ) := hS_decomp.tvDist_eq
  have hle_on : μ.real (A ∩ S) ≤ ν.real (A ∩ S) := by
    have h1 : μ.restrict S A ≤ ν.restrict S A := hS_decomp.le_on A
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA] at h1
    exact ENNReal.toReal_mono (measure_ne_top ν _) h1
  have hge_on : ν.real (A ∩ Sᶜ) ≤ μ.real (A ∩ Sᶜ) := by
    have h1 : ν.restrict Sᶜ A ≤ μ.restrict Sᶜ A := hS_decomp.ge_on_compl A
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA] at h1
    exact ENNReal.toReal_mono (measure_ne_top μ _) h1
  have hmono_sub : ∀ {ρ₁ ρ₂ : Measure Ω} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
      {T : Set Ω}, MeasurableSet T → ρ₁.restrict T ≤ ρ₂.restrict T →
      ρ₂.real (A ∩ T) - ρ₁.real (A ∩ T) ≤ ρ₂.real T - ρ₁.real T := by
    intro ρ₁ ρ₂ _ _ T hT hleT
    have h1 : ρ₁.real (A ∩ T) + ρ₁.real (T \ A) = ρ₁.real T := by
      rw [Set.inter_comm A T,
        ← measureReal_union disjoint_inf_sdiff (hT.diff hA), Set.inter_union_sdiff]
    have h2 : ρ₂.real (A ∩ T) + ρ₂.real (T \ A) = ρ₂.real T := by
      rw [Set.inter_comm A T,
        ← measureReal_union disjoint_inf_sdiff (hT.diff hA), Set.inter_union_sdiff]
    have hdiff : ρ₁.real (T \ A) ≤ ρ₂.real (T \ A) := by
      have h := hleT (T \ A)
      have hsub : T \ A ∩ T = T \ A := Set.inter_eq_left.mpr Set.sdiff_subset
      rw [Measure.restrict_apply (hT.diff hA), Measure.restrict_apply (hT.diff hA), hsub] at h
      exact ENNReal.toReal_mono (measure_ne_top ρ₂ _) h
    linarith
  have hmono1 := hmono_sub hS hS_decomp.le_on
  have hmono2 := hmono_sub hS.compl hS_decomp.ge_on_compl
  have hsplit_μ : μ.real A = μ.real (A ∩ S) + μ.real (A ∩ Sᶜ) := by
    rw [← measureReal_inter_add_sdiff hS, Set.sdiff_eq]
  have hsplit_ν : ν.real A = ν.real (A ∩ S) + ν.real (A ∩ Sᶜ) := by
    rw [← measureReal_inter_add_sdiff hS, Set.sdiff_eq]
  rw [hsplit_μ, hsplit_ν, htv, abs_le]
  constructor <;> linarith

/-- For probability measures $\mu, \nu$, total variation distance equals
$2 \sup_{A \in \mathcal{A}} |\mu(A) - \nu(A)|$. -/
theorem tvDist_eq_two_mul_iSup_abs (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν = 2 * ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
  obtain ⟨S, hS_decomp⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hS : MeasurableSet S := hS_decomp.measurableSet
  have htv : tvDist μ ν = ν.real S - μ.real S + (μ.real Sᶜ - ν.real Sᶜ) := hS_decomp.tvDist_eq
  have hμc : μ.real Sᶜ = 1 - μ.real S := by
    rw [measureReal_compl hS, probReal_univ]
  have hνc : ν.real Sᶜ = 1 - ν.real S := by
    rw [measureReal_compl hS, probReal_univ]
  have htv_S : tvDist μ ν = 2 * (ν.real S - μ.real S) := by linarith
  have hnn : 0 ≤ ν.real S - μ.real S := by linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  have habs_S : |μ.real S - ν.real S| = ν.real S - μ.real S := by
    rw [abs_sub_comm, abs_of_nonneg hnn]
  have hbound_A : ∀ A : Set Ω,
      (⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) ≤ tvDist μ ν / 2 := by
    intro A
    by_cases hA : MeasurableSet A
    · simp only [ciSup_pos hA]
      have h1 : |μ.real A - ν.real A| ≤ tvDist (μ.restrict A) (ν.restrict A) := by
        simpa [Measure.restrict_apply_univ] using
          abs_measureReal_sub_le_tvDist_of_measurableSet (μ.restrict A) (ν.restrict A)
            MeasurableSet.univ
      have h2 : |μ.real Aᶜ - ν.real Aᶜ| ≤ tvDist (μ.restrict Aᶜ) (ν.restrict Aᶜ) := by
        simpa [Measure.restrict_apply_univ] using
          abs_measureReal_sub_le_tvDist_of_measurableSet (μ.restrict Aᶜ) (ν.restrict Aᶜ)
            MeasurableSet.univ
      have hcompl_eq : |μ.real Aᶜ - ν.real Aᶜ| = |μ.real A - ν.real A| := by
        rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ,
          show (1 - μ.real A) - (1 - ν.real A) = -(μ.real A - ν.real A) by ring, abs_neg]
      have hadd := tvDist_restrict_add_compl (μ := μ) (ν := ν) hA
      linarith
    · simp only [hA, Real.iSup_of_isEmpty]
      exact div_nonneg tvDist_nonneg (by norm_num)
  have hbdd : BddAbove (Set.range fun A : Set Ω ↦
      ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) :=
    ⟨tvDist μ ν / 2, by rintro _ ⟨A, rfl⟩; exact hbound_A A⟩
  have hle1 : 2 * ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| ≤ tvDist μ ν := by
    linarith [ciSup_le hbound_A]
  have hle2 : tvDist μ ν ≤ 2 * ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
    have hS_le : |μ.real S - ν.real S| ≤
        ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
      calc |μ.real S - ν.real S|
        _ = ⨆ (_ : MeasurableSet S), |μ.real S - ν.real S| :=
            (ciSup_pos (f := fun _ : MeasurableSet S ↦ |μ.real S - ν.real S|) hS).symm
        _ ≤ ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| := le_ciSup hbdd S
    linarith
  exact le_antisymm hle2 hle1

lemma tvDist_half_eq_iSup_abs (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A|) = tvDist μ ν / 2 := by
  linarith [tvDist_eq_two_mul_iSup_abs μ ν]

end TotalVariationSupremum

section Theorem1

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₂]

/-- **Theorem 1 (eventwise $L^2(\Pi_n)$ Bayes optimality)**: For every measurable event
$A_2 \in \mathcal{A}_2$ and every Markov kernel estimator $M$, $M_n^*$ uniquely minimizes the
eventwise squared-error Bayes risk under $\Pi_n$. -/
theorem bayesCondDistrib_pointwise_optimal
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂) [IsMarkovKernel M]
    {A₂ : Set Ω₂} (hA₂ : MeasurableSet A₂) :
    ∫ ω, ((bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω)).real A₂ -
      (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    ∫ ω, ((M (sampleProj ω, futureFst ω)).real A₂ -
      (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  let P := extendedJointMeasure R n Q
  let Y : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → (Fin n → Ω₁ × Ω₂) × Ω₁ :=
    fun ω ↦ (sampleProj ω, futureFst ω)
  have hY : Measurable Y := by fun_prop
  let H : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real A₂
  let g : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun ω ↦ (M (Y ω)).real A₂
  have hH_mem : MemLp H 2 P :=
    MemLp.of_bound (((Kernel.measurable_coe _ hA₂).ennreal_toReal.comp
      (by fun_prop)).aestronglyMeasurable) 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] g :=
    ((Kernel.measurable_coe _ hA₂).ennreal_toReal.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_mem : MemLp g 2 P :=
    MemLp.of_bound ((hg_meas.mono hY.comap_le).aestronglyMeasurable) 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hproj := ProbabilityTheory.integral_sub_condExp_sq_le
    (m := MeasurableSpace.comap Y inferInstance) hY.comap_le hH_mem
    hg_meas.aestronglyMeasurable
  have hce := condExp_paramCondDistrib_real_eq R n Q R_post hpost hA₂
  have hL : ∫ ω, ((bayesCondDistrib R n Q R_post (Y ω)).real A₂ - H ω) ^ 2 ∂P =
      ∫ ω, (H ω - P[H | MeasurableSpace.comap Y inferInstance] ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    dsimp only [H, Y] at hω ⊢
    rw [hω]
    ring
  have hR : ∫ ω, ((M (Y ω)).real A₂ - H ω) ^ 2 ∂P = ∫ ω, (H ω - g ω) ^ 2 ∂P := by
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only [H, g, Y]
    ring
  rw [hL, hR]
  exact hproj hg_mem

end Theorem1

end Papers.arxiv_2110_13427
