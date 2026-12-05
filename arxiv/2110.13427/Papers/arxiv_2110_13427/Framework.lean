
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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Bayesian Statistical Framework and Posterior Predictive Distributions

This module formalizes Section 2 (The framework) of A. G. Nogales,
*Optimal Bayesian Estimation of a Regression Curve, a Conditional Density and a Conditional
Distribution* (`arXiv:2110.13427v1`).

## Main declarations

- `Papers.arxiv_2110_13427.sampleKernel`: the $n$-fold product sampling Markov kernel $R^n$ on
  $(\Omega_1 \times \Omega_2)^n$.
- `Papers.arxiv_2110_13427.jointSampleParam`, `Papers.arxiv_2110_13427.priorPredictive`:
  the joint parameter-sample measure $\Pi_{12,n} = Q \otimes R^n$ and prior predictive distribution
  $\beta_{12,n,Q}^* = R^n \circ_m Q$.
- `Papers.arxiv_2110_13427.IsPosteriorKernel`,
  `Papers.arxiv_2110_13427.isPosteriorKernel_posterior`:
  the Bayes disintegration predicate for a posterior Markov kernel $R_n^*$ and its canonical
  instantiation via `ProbabilityTheory.posterior`.
- `Papers.arxiv_2110_13427.posteriorPredictive`,
  `Papers.arxiv_2110_13427.posteriorPredictiveSample`:
  the posterior predictive Markov kernels ${R_n^*}^R = R \circ_k R_n^*$ and
  ${R_n^*}^{R^n} = R^n \circ_k R_n^*$.
- `Papers.arxiv_2110_13427.extendedJointMeasure`: the extended joint probability measure $\Pi_n$
  on $(\Omega_1 \times \Omega_2)^n \times (\Omega_1 \times \Omega_2) \times \Theta$ together with
  Proposition 1 (all marginals, Fubini integral identities, and regular conditional distributions).

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 2 (`The framework`,
  lines 96–206), including Display (1), Display (2), Display (3), and Proposition 1 (lines 191–203).

## Formalization notes

None in Section 2; see `README.md` (`## Formalization Notes`) for notes on other sections.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_13427

section Projections

variable {Θ Ω₁ Ω₂ : Type*} {n : ℕ}

/-- Projection $\pi'(x', x, \theta) = x'$ onto the $n$-sample coordinate. -/
@[expose] def sampleProj (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Fin n → Ω₁ × Ω₂ := ω.1

/-- Projection $\pi'_i(x', x, \theta) = x'_i$ onto the $i$-th sample observation. -/
@[expose] def sampleCoordProj (i : Fin n) (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ :=
  ω.1 i

/-- Projection $\pi(x', x, \theta) = x$ onto the future observation pair. -/
@[expose] def futureProj (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ × Ω₂ := ω.2.1

/-- Projection $\pi_1(x', x, \theta) = x_1$ onto the first coordinate of the future pair. -/
@[expose] def futureFst (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₁ := ω.2.1.1

/-- Projection $\pi_2(x', x, \theta) = x_2$ onto the second coordinate of the future pair. -/
@[expose] def futureSnd (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Ω₂ := ω.2.1.2

/-- Projection $q(x', x, \theta) = \theta$ onto the parameter space. -/
@[expose] def paramProj (ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) : Θ := ω.2.2

/-- First coordinate projection $x' \mapsto x'_0$ on a nonempty finite sample. -/
@[expose] def firstSampleProj (x' : Fin (n + 1) → Ω₁ × Ω₂) : Ω₁ × Ω₂ := x' 0

@[simp] lemma sampleProj_apply (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    sampleProj (x', x, θ) = x' := rfl

@[simp] lemma sampleCoordProj_apply (i : Fin n) (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    sampleCoordProj i (x', x, θ) = x' i := rfl

@[simp] lemma futureProj_apply (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    futureProj (x', x, θ) = x := rfl

@[simp] lemma futureFst_apply (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    futureFst (x', x, θ) = x.1 := rfl

@[simp] lemma futureSnd_apply (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    futureSnd (x', x, θ) = x.2 := rfl

@[simp] lemma paramProj_apply (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) (θ : Θ) :
    paramProj (x', x, θ) = θ := rfl

@[simp] lemma firstSampleProj_apply (x' : Fin (n + 1) → Ω₁ × Ω₂) :
    firstSampleProj x' = x' 0 := rfl

section Measurable

variable [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

@[fun_prop] lemma measurable_sampleProj :
    Measurable (sampleProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) := measurable_fst

@[fun_prop] lemma measurable_sampleCoordProj (i : Fin n) :
    Measurable (sampleCoordProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n) i) :=
  (measurable_pi_apply i).comp measurable_fst

@[fun_prop] lemma measurable_futureProj :
    Measurable (futureProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) :=
  measurable_fst.comp measurable_snd

@[fun_prop] lemma measurable_futureFst :
    Measurable (futureFst (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) :=
  measurable_fst.comp (measurable_fst.comp measurable_snd)

@[fun_prop] lemma measurable_futureSnd :
    Measurable (futureSnd (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) :=
  measurable_snd.comp (measurable_fst.comp measurable_snd)

@[fun_prop] lemma measurable_paramProj :
    Measurable (paramProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) :=
  measurable_snd.comp measurable_snd

@[fun_prop] lemma measurable_firstSampleProj :
    Measurable (firstSampleProj (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) :=
  measurable_pi_apply 0

end Measurable

end Projections

section Experiment

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The $n$-fold i.i.d. product sampling Markov kernel
$R^n(\theta, \cdot) = \bigotimes_{i=1}^n R_\theta$ on $(\Omega_1 \times \Omega_2)^n$. -/
@[expose] noncomputable def sampleKernel (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    Kernel Θ (Fin n → Ω₁ × Ω₂) where
  toFun θ := Measure.pi (fun _ : Fin n ↦ R θ)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    have heq : (fun θ ↦ Measure.pi (fun _ : Fin n ↦ R θ) (Set.univ.pi s)) =
        fun θ ↦ ∏ i : Fin n, R θ (s i) := by
      ext θ
      exact Measure.pi_pi (fun _ : Fin n ↦ R θ) s
    rw [heq]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ Kernel.measurable_coe R (hs i trivial)

/-- Definitional evaluation of `sampleKernel`. -/
@[simp] lemma sampleKernel_apply (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) (θ : Θ) :
    sampleKernel R n θ = Measure.pi (fun _ : Fin n ↦ R θ) := rfl

instance instIsMarkovKernelSampleKernel (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) :
    IsMarkovKernel (sampleKernel R n) where
  isProbabilityMeasure θ := by
    rw [sampleKernel_apply]
    infer_instance

/-- Rectangle evaluation of `sampleKernel`: $R^n(\theta, \prod_i A_i) = \prod_i R_\theta(A_i)$. -/
lemma sampleKernel_apply_univ_pi (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (θ : Θ) (s : Fin n → Set (Ω₁ × Ω₂)) :
    sampleKernel R n θ (Set.univ.pi s) = ∏ i : Fin n, R θ (s i) :=
  Measure.pi_pi (fun _ : Fin n ↦ R θ) s

/-- Pushing forward $R^{n+1}(\theta, \cdot)$ along the first coordinate recovers $R_\theta$. -/
lemma sampleKernel_succ_map_zero (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) (θ : Θ) :
    (sampleKernel R (n + 1) θ).map (firstSampleProj (n := n)) = R θ := by
  ext s hs
  rw [Measure.map_apply measurable_firstSampleProj hs, sampleKernel_apply]
  have hpre : (firstSampleProj (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) ⁻¹' s =
      Set.univ.pi (Function.update (fun _ : Fin (n + 1) ↦ Set.univ) 0 s) := by
    ext x'
    simp only [firstSampleProj, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hi : i = 0
      · subst hi; simp [h]
      · simp [hi]
    · intro h
      simpa using h 0
  rw [hpre, Measure.pi_pi]
  simp [Fin.prod_univ_succ]

/-- Joint distribution $\Pi_{12,n} = Q \otimes R^n$ of the parameter and an $n$-sample. -/
noncomputable abbrev jointSampleParam (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) : Measure (Θ × (Fin n → Ω₁ × Ω₂)) :=
  Q ⊗ₘ sampleKernel R n

/-- Prior predictive distribution $\beta_{12,n,Q}^* = R^n \circ_m Q$ of an $n$-sample. -/
noncomputable abbrev priorPredictive (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) : Measure (Fin n → Ω₁ × Ω₂) :=
  (sampleKernel R n) ∘ₘ Q

/-- Joint distribution $\Pi_{12,1} = Q \otimes R$ of the parameter and a single observation. -/
noncomputable abbrev jointObsParam (R : Kernel Θ (Ω₁ × Ω₂)) (Q : Measure Θ) :
    Measure (Θ × (Ω₁ × Ω₂)) :=
  Q ⊗ₘ R

/-- Single-observation prior predictive distribution $\beta_{12,1,Q}^* = R \circ_m Q$. -/
noncomputable abbrev singlePriorPredictive (R : Kernel Θ (Ω₁ × Ω₂)) (Q : Measure Θ) :
    Measure (Ω₁ × Ω₂) :=
  R ∘ₘ Q

lemma jointSampleParam_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) (Q : Measure Θ) :
    jointSampleParam R n Q = Q ⊗ₘ sampleKernel R n := rfl

lemma priorPredictive_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ) (Q : Measure Θ) :
    priorPredictive R n Q = (sampleKernel R n) ∘ₘ Q := rfl

lemma jointObsParam_def (R : Kernel Θ (Ω₁ × Ω₂)) (Q : Measure Θ) :
    jointObsParam R Q = Q ⊗ₘ R := rfl

lemma singlePriorPredictive_def (R : Kernel Θ (Ω₁ × Ω₂)) (Q : Measure Θ) :
    singlePriorPredictive R Q = R ∘ₘ Q := rfl

/-- Rectangle evaluation
$\Pi_{12,n}(T \times A'_{12,n}) = \int_T R_\theta^n(A'_{12,n})\,dQ(\theta)$. -/
lemma jointSampleParam_apply_prod (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {T : Set Θ} (hT : MeasurableSet T) {A : Set (Fin n → Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    jointSampleParam R n Q (T ×ˢ A) = ∫⁻ θ in T, sampleKernel R n θ A ∂Q := by
  rw [jointSampleParam_def, Measure.compProd_apply_prod hT hA]

/-- Prior predictive evaluation
$\beta_{12,n,Q}^*(A'_{12,n}) = \int_\Theta R_\theta^n(A'_{12,n})\,dQ(\theta)$. -/
lemma priorPredictive_apply (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ)
    {A : Set (Fin n → Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    priorPredictive R n Q A = ∫⁻ θ, sampleKernel R n θ A ∂Q := by
  rw [priorPredictive_def, Measure.bind_apply hA (Kernel.aemeasurable _)]

/-- A Markov kernel $R_n^* : (\Omega_1 \times \Omega_2)^n \to \Theta$ is a **posterior kernel**
for sampling model $R^n$ and prior $Q$ if it disintegrates the joint parameter-sample measure:
$\beta_{12,n,Q}^* \otimes R_n^* = (Q \otimes R^n).\mathrm{map}\,\mathrm{swap}$. -/
def IsPosteriorKernel (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) : Prop :=
  (priorPredictive R n Q) ⊗ₘ R_post = (jointSampleParam R n Q).map Prod.swap

/-- Unfolding characterization of `IsPosteriorKernel`. -/
@[simp, grind =] lemma isPosteriorKernel_iff (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) :
    IsPosteriorKernel R n Q R_post ↔
      (priorPredictive R n Q) ⊗ₘ R_post = (jointSampleParam R n Q).map Prod.swap :=
  Iff.rfl

/-- Single-observation posterior kernel predicate for $R$ and prior $Q$. -/
def IsSinglePosteriorKernel (R : Kernel Θ (Ω₁ × Ω₂))
    (Q : Measure Θ) (R_post₁ : Kernel (Ω₁ × Ω₂) Θ) : Prop :=
  (singlePriorPredictive R Q) ⊗ₘ R_post₁ = (jointObsParam R Q).map Prod.swap

@[simp, grind =] lemma isSinglePosteriorKernel_iff (R : Kernel Θ (Ω₁ × Ω₂))
    (Q : Measure Θ) (R_post₁ : Kernel (Ω₁ × Ω₂) Θ) :
    IsSinglePosteriorKernel R Q R_post₁ ↔
      (singlePriorPredictive R Q) ⊗ₘ R_post₁ = (jointObsParam R Q).map Prod.swap :=
  Iff.rfl

/-- Mathlib's canonical posterior kernel `(sampleKernel R n)†Q` satisfies `IsPosteriorKernel`
whenever `Θ` is a nonempty standard Borel space. -/
lemma isPosteriorKernel_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    IsPosteriorKernel R n Q ((sampleKernel R n)†Q) :=
  compProd_posterior_eq_map_swap

/-- Mathlib's canonical posterior kernel `R†Q` satisfies `IsSinglePosteriorKernel`
whenever `Θ` is a nonempty standard Borel space. -/
lemma isSinglePosteriorKernel_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    IsSinglePosteriorKernel R Q (R†Q) :=
  compProd_posterior_eq_map_swap

/-- Rectangle Bayes identity:
$\int_T R_\theta^n(A'_{12,n})\,dQ(\theta) =
 \int_{A'_{12,n}} R_{n,x'}^*(T)\,d\beta_{12,n,Q}^*(x')$. -/
lemma IsPosteriorKernel.apply_prod {R : Kernel Θ (Ω₁ × Ω₂)} [IsMarkovKernel R] {n : ℕ}
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ} [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    {A : Set (Fin n → Ω₁ × Ω₂)} (hA : MeasurableSet A) {T : Set Θ} (hT : MeasurableSet T) :
    ∫⁻ θ in T, sampleKernel R n θ A ∂Q = ∫⁻ x' in A, R_post x' T ∂(priorPredictive R n Q) := by
  have h1 : ((priorPredictive R n Q) ⊗ₘ R_post) (A ×ˢ T) =
      ∫⁻ x' in A, R_post x' T ∂(priorPredictive R n Q) :=
    Measure.compProd_apply_prod hA hT
  have h2 : ((jointSampleParam R n Q).map Prod.swap) (A ×ˢ T) =
      ∫⁻ θ in T, sampleKernel R n θ A ∂Q := by
    rw [Measure.map_apply measurable_swap (hA.prod hT), Set.preimage_swap_prod,
      jointSampleParam_apply_prod R n Q hT hA]
  rw [← h2, ← hpost, h1]

/-- Extended-real Fubini disintegration under a posterior kernel:
$\int_\Theta \int R_\theta^n(dx') g(x', \theta)\,dQ(\theta) =
 \int \int_\Theta g(x', \theta)\,dR_{n,x'}^*(\theta)\,d\beta_{12,n,Q}^*(x')$. -/
lemma IsPosteriorKernel.lintegral_eq {R : Kernel Θ (Ω₁ × Ω₂)} [IsMarkovKernel R] {n : ℕ}
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ} [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    {g : (Fin n → Ω₁ × Ω₂) → Θ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ θ, ∫⁻ x', g x' θ ∂(sampleKernel R n θ) ∂Q =
      ∫⁻ x', ∫⁻ θ, g x' θ ∂(R_post x') ∂(priorPredictive R n Q) := by
  have hswap : ∫⁻ θ, ∫⁻ x', g x' θ ∂(sampleKernel R n θ) ∂Q =
      ∫⁻ p, Function.uncurry g p.swap ∂(jointSampleParam R n Q) :=
    (Measure.lintegral_compProd (hg.comp measurable_swap)).symm
  have hmap : ∫⁻ p, Function.uncurry g p.swap ∂(jointSampleParam R n Q) =
      ∫⁻ q, Function.uncurry g q ∂((jointSampleParam R n Q).map Prod.swap) :=
    (lintegral_map hg measurable_swap).symm
  rw [hswap, hmap, ← hpost]
  simpa only [Function.uncurry_apply_pair] using Measure.lintegral_compProd hg

/-- Bochner integral disintegration under a posterior kernel. -/
lemma IsPosteriorKernel.integral_eq {R : Kernel Θ (Ω₁ × Ω₂)} [IsMarkovKernel R] {n : ℕ}
    {Q : Measure Θ} [IsProbabilityMeasure Q]
    {R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ} [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    {g : (Fin n → Ω₁ × Ω₂) → Θ → ℝ}
    (hg : Integrable (Function.uncurry g) ((priorPredictive R n Q) ⊗ₘ R_post)) :
    ∫ θ, ∫ x', g x' θ ∂(sampleKernel R n θ) ∂Q =
      ∫ x', ∫ θ, g x' θ ∂(R_post x') ∂(priorPredictive R n Q) := by
  have hg_swap : Integrable (fun p : Θ × (Fin n → Ω₁ × Ω₂) ↦ g p.2 p.1)
      (jointSampleParam R n Q) := by
    have hg' : Integrable (Function.uncurry g) ((jointSampleParam R n Q).map Prod.swap) := by
      rwa [← hpost]
    exact (integrable_map_measure hg'.1 measurable_swap.aemeasurable).mp hg'
  have h1 : ∫ θ, ∫ x', g x' θ ∂(sampleKernel R n θ) ∂Q =
      ∫ p, g p.2 p.1 ∂(jointSampleParam R n Q) :=
    (Measure.integral_compProd hg_swap).symm
  have h2 : ∫ p, g p.2 p.1 ∂(jointSampleParam R n Q) =
      ∫ q, Function.uncurry g q ∂((jointSampleParam R n Q).map Prod.swap) :=
    (integral_map measurable_swap.aemeasurable (hpost ▸ hg).1).symm
  rw [h1, h2, ← hpost]
  simpa only [Function.uncurry_apply_pair] using Measure.integral_compProd hg

/-- The **posterior predictive distribution** ${R_n^*}^R = R \circ_k R_n^*$ on
$\mathcal{A}_1 \times \mathcal{A}_2$. -/
noncomputable abbrev posteriorPredictive (R : Kernel Θ (Ω₁ × Ω₂)) {n : ℕ}
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) : Kernel (Fin n → Ω₁ × Ω₂) (Ω₁ × Ω₂) :=
  R ∘ₖ R_post

/-- The $n$-sample **posterior predictive distribution** ${R_n^*}^{R^n} = R^n \circ_k R_n^*$ on
$(\mathcal{A}_1 \times \mathcal{A}_2)^n$. -/
noncomputable abbrev posteriorPredictiveSample (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) : Kernel (Fin n → Ω₁ × Ω₂) (Fin n → Ω₁ × Ω₂) :=
  sampleKernel R n ∘ₖ R_post

lemma posteriorPredictive_def (R : Kernel Θ (Ω₁ × Ω₂)) {n : ℕ}
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) :
    posteriorPredictive R R_post = R ∘ₖ R_post := rfl

lemma posteriorPredictiveSample_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) :
    posteriorPredictiveSample R n R_post = sampleKernel R n ∘ₖ R_post := rfl

/-- Set evaluation of the posterior predictive distribution:
${R_n^*}^R(x', A_{12}) = \int_\Theta R_\theta(A_{12})\,dR_{n,x'}^*(\theta)$. -/
lemma posteriorPredictive_apply' (R : Kernel Θ (Ω₁ × Ω₂)) {n : ℕ}
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ)
    (x' : Fin n → Ω₁ × Ω₂) {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    posteriorPredictive R R_post x' A = ∫⁻ θ, R θ A ∂(R_post x') :=
  Kernel.comp_apply' R R_post x' hA

/-- Extended-real integral under the posterior predictive distribution. -/
lemma posteriorPredictive_lintegral (R : Kernel Θ (Ω₁ × Ω₂)) {n : ℕ}
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ)
    (x' : Fin n → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(posteriorPredictive R R_post x') = ∫⁻ θ, ∫⁻ x, f x ∂(R θ) ∂(R_post x') :=
  Kernel.lintegral_comp R R_post x' hf

/-- Bochner integral under the posterior predictive distribution. -/
lemma posteriorPredictive_integral (R : Kernel Θ (Ω₁ × Ω₂)) {n : ℕ}
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ)
    (x' : Fin n → Ω₁ × Ω₂) {f : Ω₁ × Ω₂ → ℝ}
    (hf : Integrable f (posteriorPredictive R R_post x')) :
    ∫ x, f x ∂(posteriorPredictive R R_post x') = ∫ θ, ∫ x, f x ∂(R θ) ∂(R_post x') :=
  Kernel.integral_comp hf

/-- Marginalizing the $(n+1)$-sample posterior predictive distribution onto its first observation
recovers the single-observation posterior predictive distribution:
$\big[{R_{n+1,x'}^*}^{R^{n+1}}\big]^{\pi'_0} = {R_{n+1,x'}^*}^R$. -/
lemma posteriorPredictiveSample_succ_map_zero (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (R_post : Kernel (Fin (n + 1) → Ω₁ × Ω₂) Θ)
    (x' : Fin (n + 1) → Ω₁ × Ω₂) :
    (posteriorPredictiveSample R (n + 1) R_post x').map (firstSampleProj (n := n)) =
      posteriorPredictive R R_post x' := by
  ext s hs
  rw [Measure.map_apply measurable_firstSampleProj hs,
    posteriorPredictiveSample_def, Kernel.comp_apply' _ _ _ (measurable_firstSampleProj hs),
    posteriorPredictive_apply' R R_post x' hs]
  congr with θ
  rw [← Measure.map_apply measurable_firstSampleProj hs, sampleKernel_succ_map_zero]

/-- The extended joint probability measure $\Pi_n$ on
$(\Omega_1 \times \Omega_2)^n \times (\Omega_1 \times \Omega_2) \times \Theta$ defined by
$\Pi_n(A'_{12,n} \times A_{12} \times T) =
 \int_T R_\theta(A_{12})\,R_\theta^n(A'_{12,n})\,dQ(\theta)$. -/
noncomputable abbrev extendedJointMeasure (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) : Measure ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
  (Q ⊗ₘ ((sampleKernel R n) ×ₖ R)).map (fun p ↦ (p.2.1, p.2.2, p.1))

lemma extendedJointMeasure_def (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) :
    extendedJointMeasure R n Q =
      (Q ⊗ₘ ((sampleKernel R n) ×ₖ R)).map (fun p ↦ (p.2.1, p.2.2, p.1)) := rfl

/-- Display (2): rectangle evaluation
$\Pi_n(A'_{12,n} \times (A_{12} \times T)) =
 \int_T R_\theta(A_{12})\,R_\theta^n(A'_{12,n})\,dQ(\theta)$. -/
lemma extendedJointMeasure_apply_prod (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {A' : Set (Fin n → Ω₁ × Ω₂)} (hA' : MeasurableSet A')
    {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A)
    {T : Set Θ} (hT : MeasurableSet T) :
    extendedJointMeasure R n Q (A' ×ˢ (A ×ˢ T)) =
      ∫⁻ θ in T, R θ A * sampleKernel R n θ A' ∂Q := by
  rw [extendedJointMeasure_def, Measure.map_apply (by fun_prop) (hA'.prod (hA.prod hT))]
  have hpre : (fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ (p.2.1, p.2.2, p.1)) ⁻¹'
      (A' ×ˢ (A ×ˢ T)) = T ×ˢ (A' ×ˢ A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hpre, Measure.compProd_apply_prod hT (hA'.prod hA)]
  refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
  rw [Kernel.prod_apply_prod, mul_comm]

/-- Display (3) in `ℝ≥0∞`: iterated Fubini integration with respect to $\Pi_n$. -/
lemma lintegral_extendedJointMeasure (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {f : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(extendedJointMeasure R n Q) =
      ∫⁻ θ, ∫⁻ x', ∫⁻ x, f (x', x, θ) ∂(R θ) ∂(sampleKernel R n θ) ∂Q := by
  have hf' : Measurable (fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ f (p.2.1, p.2.2, p.1)) :=
    hf.comp (by fun_prop)
  rw [extendedJointMeasure_def, lintegral_map hf (by fun_prop), Measure.lintegral_compProd hf']
  refine lintegral_congr fun θ ↦ ?_
  have hf'' : Measurable
      (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (x : Ω₁ × Ω₂) ↦ f (x', x, θ)) :=
    hf.comp (by fun_prop)
  dsimp only
  rw [Kernel.prod_apply]
  exact lintegral_prod (Function.uncurry fun x' x ↦ f (x', x, θ)) hf''.aemeasurable

/-- Display (3) for Bochner-integrable functions:
$\int f\,d\Pi_n = \int_\Theta \int_{(\Omega_1\times\Omega_2)^n} \int_{\Omega_1\times\Omega_2}
 f(x', x, \theta)\,dR_\theta(x)\,dR_\theta^n(x')\,dQ(\theta)$. -/
lemma integral_extendedJointMeasure (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {f : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ}
    (hf : Integrable f (extendedJointMeasure R n Q)) :
    ∫ ω, f ω ∂(extendedJointMeasure R n Q) =
      ∫ θ, ∫ x', ∫ x, f (x', x, θ) ∂(R θ) ∂(sampleKernel R n θ) ∂Q := by
  have hf_pull : Integrable
      (Function.uncurry fun (θ : Θ) (q : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦ f (q.1, q.2, θ))
      (Q ⊗ₘ ((sampleKernel R n) ×ₖ R)) :=
    (integrable_map_measure hf.1 (by fun_prop)).mp hf
  rw [extendedJointMeasure_def, integral_map (by fun_prop) hf.1]
  refine (Measure.integral_compProd hf_pull).trans (integral_congr_ae ?_)
  filter_upwards [(Measure.integrable_compProd_iff hf_pull.1).mp hf_pull |>.1] with θ hθ
  simp only [Function.uncurry_apply_pair, Kernel.prod_apply] at hθ ⊢
  exact integral_prod _ hθ

/-- Marginal integral identity (line 185) for a function $h(x, \theta)$ of the future pair and
parameter: $\int h(x, \theta)\,d\Pi_n = \int_\Theta \int_{\Omega_1 \times \Omega_2}
 h(x, \theta)\,dR_\theta(x)\,dQ(\theta)$. -/
lemma integral_extendedJointMeasure_future_param (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {h : (Ω₁ × Ω₂) × Θ → ℝ}
    (hh : Integrable (fun ω ↦ h (futureProj ω, paramProj ω)) (extendedJointMeasure R n Q)) :
    ∫ ω, h (futureProj ω, paramProj ω) ∂(extendedJointMeasure R n Q) =
      ∫ θ, ∫ x, h (x, θ) ∂(R θ) ∂Q := by
  rw [integral_extendedJointMeasure R n Q hh]
  refine integral_congr_ae (ae_of_all Q fun θ ↦ ?_)
  simp [integral_const, probReal_univ]

/-! ### Proposition 1: Marginals and Regular Conditional Distributions of $\Pi_n$ -/

/-- Proposition 1: $\Pi_n^{(q, \pi')} = \Pi_{12,n}$. -/
lemma extendedJointMeasure_map_paramProj_sampleProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map (fun ω ↦ (paramProj ω, sampleProj ω)) =
      jointSampleParam R n Q := by
  rw [extendedJointMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    jointSampleParam_def]
  have hcomp : ((fun ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (paramProj ω, sampleProj ω)) ∘
      fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ (p.2.1, p.2.2, p.1)) =
      Prod.map id (Prod.fst (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)) := by
    ext p <;> rfl
  rw [hcomp]
  calc Measure.map (Prod.map id (Prod.fst (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)))
        (Q ⊗ₘ ((sampleKernel R n) ×ₖ R))
    _ = Q ⊗ₘ ((sampleKernel R n) ×ₖ R).map Prod.fst := (Measure.compProd_map measurable_fst).symm
    _ = Q ⊗ₘ sampleKernel R n := by
      congr 1
      ext θ s hs
      rw [Kernel.map_apply' _ measurable_fst _ hs, Kernel.prod_apply]
      have hpre : (Prod.fst (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)) ⁻¹' s = s ×ˢ Set.univ := by
        ext x; simp
      rw [hpre, Measure.prod_prod]
      simp

/-- Proposition 1: $\Pi_n^{(\pi', q)} = \Pi_{12,n}.\mathrm{map}\,\mathrm{swap}$. -/
lemma extendedJointMeasure_map_sampleProj_paramProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map (fun ω ↦ (sampleProj ω, paramProj ω)) =
      (jointSampleParam R n Q).map Prod.swap := by
  have hcomp : (fun ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (sampleProj ω, paramProj ω)) =
      Prod.swap ∘ fun ω ↦ (paramProj ω, sampleProj ω) := by
    ext ω <;> rfl
  rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop),
    extendedJointMeasure_map_paramProj_sampleProj]

/-- Proposition 1: $\Pi_n^{(q, \pi)} = \Pi_{12,1}$. -/
lemma extendedJointMeasure_map_paramProj_futureProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map (fun ω ↦ (paramProj ω, futureProj ω)) =
      jointObsParam R Q := by
  rw [extendedJointMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    jointObsParam_def]
  have hcomp : ((fun ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (paramProj ω, futureProj ω)) ∘
      fun p : Θ × (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ (p.2.1, p.2.2, p.1)) =
      Prod.map id (Prod.snd (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)) := by
    ext p <;> rfl
  rw [hcomp]
  calc Measure.map (Prod.map id (Prod.snd (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)))
        (Q ⊗ₘ ((sampleKernel R n) ×ₖ R))
    _ = Q ⊗ₘ ((sampleKernel R n) ×ₖ R).map Prod.snd := (Measure.compProd_map measurable_snd).symm
    _ = Q ⊗ₘ R := by
      congr 1
      ext θ s hs
      rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.prod_apply]
      have hpre : (Prod.snd (α := Fin n → Ω₁ × Ω₂) (β := Ω₁ × Ω₂)) ⁻¹' s = Set.univ ×ˢ s := by
        ext x; simp
      rw [hpre, Measure.prod_prod]
      simp

/-- Proposition 1: $\Pi_n^{(\pi, q)} = \Pi_{12,1}.\mathrm{map}\,\mathrm{swap}$. -/
lemma extendedJointMeasure_map_futureProj_paramProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map (fun ω ↦ (futureProj ω, paramProj ω)) =
      (jointObsParam R Q).map Prod.swap := by
  have hcomp : (fun ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (futureProj ω, paramProj ω)) =
      Prod.swap ∘ fun ω ↦ (paramProj ω, futureProj ω) := by
    ext ω <;> rfl
  rw [hcomp, ← Measure.map_map measurable_swap (by fun_prop),
    extendedJointMeasure_map_paramProj_futureProj]

/-- Proposition 1: $\Pi_n^q = Q$. -/
lemma extendedJointMeasure_map_paramProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map paramProj = Q := by
  have hcomp : (paramProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) =
      Prod.fst ∘ fun ω ↦ (paramProj ω, sampleProj ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop),
    extendedJointMeasure_map_paramProj_sampleProj]
  exact Measure.fst_compProd Q (sampleKernel R n)

/-- Proposition 1: $\Pi_n^{\pi'} = \beta_{12,n,Q}^*$. -/
lemma extendedJointMeasure_map_sampleProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map sampleProj = priorPredictive R n Q := by
  have hcomp : (sampleProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) =
      Prod.snd ∘ fun ω ↦ (paramProj ω, sampleProj ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop),
    extendedJointMeasure_map_paramProj_sampleProj]
  exact Measure.snd_compProd Q (sampleKernel R n)

/-- Proposition 1: $\Pi_n^{\pi} = \beta_{12,1,Q}^*$. -/
lemma extendedJointMeasure_map_futureProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    (extendedJointMeasure R n Q).map futureProj = singlePriorPredictive R Q := by
  have hcomp : (futureProj (Θ := Θ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (n := n)) =
      Prod.snd ∘ fun ω ↦ (paramProj ω, futureProj ω) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop),
    extendedJointMeasure_map_paramProj_futureProj]
  exact Measure.snd_compProd Q R

/-- Proposition 1: regular conditional distribution $\Pi_n^{\pi' \mid q = \theta} = R_\theta^n$. -/
lemma condDistrib_sampleProj_paramProj [StandardBorelSpace Ω₁] [Nonempty Ω₁]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    condDistrib sampleProj paramProj (extendedJointMeasure R n Q) =ᵐ[Q] sampleKernel R n := by
  have hmap : (extendedJointMeasure R n Q).map paramProj = Q :=
    extendedJointMeasure_map_paramProj R n Q
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := extendedJointMeasure R n Q) measurable_paramProj measurable_sampleProj
    (by rw [hmap, extendedJointMeasure_map_paramProj_sampleProj, jointSampleParam_def])
  rwa [hmap] at h1

/-- Proposition 1: regular conditional distribution $\Pi_n^{\pi \mid q = \theta} = R_\theta$. -/
lemma condDistrib_futureProj_paramProj [StandardBorelSpace Ω₁] [Nonempty Ω₁]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    condDistrib futureProj paramProj (extendedJointMeasure R n Q) =ᵐ[Q] R := by
  have hmap : (extendedJointMeasure R n Q).map paramProj = Q :=
    extendedJointMeasure_map_paramProj R n Q
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := extendedJointMeasure R n Q) measurable_paramProj measurable_futureProj
    (by rw [hmap, extendedJointMeasure_map_paramProj_futureProj, jointObsParam_def])
  rwa [hmap] at h1

/-- Proposition 1: regular conditional distribution $\Pi_n^{q \mid \pi' = x'} = R_{n,x'}^*$. -/
lemma condDistrib_paramProj_sampleProj [StandardBorelSpace Θ] [Nonempty Θ]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post) :
    condDistrib paramProj sampleProj (extendedJointMeasure R n Q) =ᵐ[priorPredictive R n Q]
      R_post := by
  have hmap : (extendedJointMeasure R n Q).map sampleProj = priorPredictive R n Q :=
    extendedJointMeasure_map_sampleProj R n Q
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := extendedJointMeasure R n Q) measurable_sampleProj measurable_paramProj
    (by rw [hmap, extendedJointMeasure_map_sampleProj_paramProj, hpost])
  rwa [hmap] at h1

/-- Proposition 1: regular conditional distribution $\Pi_n^{q \mid \pi = x} = R_{1,x}^*$. -/
lemma condDistrib_paramProj_futureProj [StandardBorelSpace Θ] [Nonempty Θ]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post₁ : Kernel (Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post₁]
    (hpost₁ : IsSinglePosteriorKernel R Q R_post₁) :
    condDistrib paramProj futureProj (extendedJointMeasure R n Q) =ᵐ[singlePriorPredictive R Q]
      R_post₁ := by
  have hmap : (extendedJointMeasure R n Q).map futureProj = singlePriorPredictive R Q :=
    extendedJointMeasure_map_futureProj R n Q
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := extendedJointMeasure R n Q) measurable_futureProj measurable_paramProj
    (by rw [hmap, extendedJointMeasure_map_futureProj_paramProj, hpost₁])
  rwa [hmap] at h1

/-- Joint law of $(\pi', \pi)$ under $\Pi_n$ equals $\beta_{12,n,Q}^* \otimes {R_n^*}^R$. -/
lemma extendedJointMeasure_map_sampleProj_futureProj (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post) :
    (extendedJointMeasure R n Q).map (fun ω ↦ (sampleProj ω, futureProj ω)) =
      (priorPredictive R n Q) ⊗ₘ posteriorPredictive R R_post := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
    ← lintegral_indicator_one (hs.preimage (by fun_prop))]
  refine (lintegral_extendedJointMeasure R n Q
    (measurable_const.indicator (hs.preimage (by fun_prop)))).trans ?_
  have hrhs : ∀ x', posteriorPredictive R R_post x' (Prod.mk x' ⁻¹' s) =
      ∫⁻ θ, R θ (Prod.mk x' ⁻¹' s) ∂(R_post x') := fun x' ↦
    posteriorPredictive_apply' R R_post x' (hs.preimage measurable_prodMk_left)
  simp_rw [hrhs]
  have hs_meas : Measurable
      (Function.uncurry fun (p : (Fin n → Ω₁ × Ω₂) × Θ) (x : Ω₁ × Ω₂) ↦
        s.indicator (1 : ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) → ℝ≥0∞) (p.1, x)) :=
    (measurable_const.indicator hs).comp (by fun_prop)
  have hmeas_g : Measurable (Function.uncurry
      fun (x' : Fin n → Ω₁ × Ω₂) (θ : Θ) ↦ R θ (Prod.mk x' ⁻¹' s)) := by
    have : (Function.uncurry fun (x' : Fin n → Ω₁ × Ω₂) (θ : Θ) ↦ R θ (Prod.mk x' ⁻¹' s)) =
        fun p : (Fin n → Ω₁ × Ω₂) × Θ ↦
          ∫⁻ x, s.indicator (1 : ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) → ℝ≥0∞) (p.1, x)
            ∂(Kernel.prodMkLeft (Fin n → Ω₁ × Ω₂) R p) := by
      ext ⟨x', θ⟩
      simp only [Function.uncurry_apply_pair, Kernel.prodMkLeft_apply]
      rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
      rfl
    rw [this]
    exact hs_meas.lintegral_kernel_prod_right'
  rw [← hpost.lintegral_eq hmeas_g]
  refine lintegral_congr fun θ ↦ lintegral_congr fun x' ↦ ?_
  have hset : ∀ x : Ω₁ × Ω₂,
      ((fun ω : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (sampleProj ω, futureProj ω)) ⁻¹' s).indicator
        (1 : ((Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) → ℝ≥0∞) (x', x, θ) =
      (Prod.mk x' ⁻¹' s).indicator (1 : (Ω₁ × Ω₂) → ℝ≥0∞) x := by
    intro x
    by_cases hx : (x', x) ∈ s <;> simp [hx]
  refine (lintegral_congr hset).trans ?_
  rw [lintegral_indicator_one (hs.preimage measurable_prodMk_left)]

/-- Regular conditional distribution of the future pair $\pi$ given the $n$-sample $\pi' = x'$
under $\Pi_n$ is the posterior predictive kernel ${R_{n,x'}^*}^R$. -/
lemma condDistrib_futureProj_sampleProj [StandardBorelSpace Ω₁] [Nonempty Ω₁]
    [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post) :
    condDistrib futureProj sampleProj (extendedJointMeasure R n Q) =ᵐ[priorPredictive R n Q]
      posteriorPredictive R R_post := by
  have hmap : (extendedJointMeasure R n Q).map sampleProj = priorPredictive R n Q :=
    extendedJointMeasure_map_sampleProj R n Q
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := extendedJointMeasure R n Q) measurable_sampleProj measurable_futureProj
    (by rw [hmap, extendedJointMeasure_map_sampleProj_futureProj R n Q R_post hpost])
  rwa [hmap] at h1

end Experiment

end Papers.arxiv_2110_13427
