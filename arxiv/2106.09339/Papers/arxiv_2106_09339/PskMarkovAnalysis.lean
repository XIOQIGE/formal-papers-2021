module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.MarkovAnalysis

import TauCeti.Probability.Moments.Variance

/-!
# Joint state-count Markov chain for PSK-tau-ROCK

Discrete-time joint `(X_n, counts_n)` Markov kernel and path law for PSK-$\tau$-ROCK on the
reversible isomerization system (Section 4, ``, ``) of
`arXiv:2106.09339v1`.

## Main declarations

* `Papers.arxiv_2106_09339.pskTauRockIsomKernel`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_map_eval`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_map_fst`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_ae_step`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_variance_eq`,
  `Papers.arxiv_2106_09339.pskTauRockIsomChain_post_stability`:
  joint state-count Markov chain for PSK-$\tau$-ROCK, marginal coupling to `skTauRockIsomChain`,
  exact postprocessed variance decomposition, and unconditional stability of mean and variance.

## Formalization notes

* All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`). For the clamped-chain asymptotic variance disproofs of Theorems 4.3 and 4.5,
  see `Papers.arxiv_2106_09339.ClampedDisproofs`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Polynomial Polynomial.Chebyshev ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

/-! ### Joint state-count Markov chain for PSK-tau-ROCK -/

/-- Joint Markov transition kernel on `ℝ × (Fin 2 → ℕ)` advancing the state via
`skTauRockIsomUpdate` and resampling fresh Poisson counts at the updated state. -/
noncomputable def pskTauRockIsomKernel (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    Kernel (ℝ × (Fin 2 → ℕ)) (ℝ × (Fin 2 → ℕ)) :=
  (Kernel.deterministic
    (fun p : ℝ × (Fin 2 → ℕ) ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2)
    (measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ)) ⊗ₖ
    ((isomPoissonKernel c₁ c₂ XT τ).prodMkLeft (ℝ × (Fin 2 → ℕ)))

theorem pskTauRockIsomKernel_def (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    pskTauRockIsomKernel c₁ c₂ XT s ε τ =
      (Kernel.deterministic
        (fun p : ℝ × (Fin 2 → ℕ) ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2)
        (measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ)) ⊗ₖ
        ((isomPoissonKernel c₁ c₂ XT τ).prodMkLeft (ℝ × (Fin 2 → ℕ))) := by rfl

instance instIsMarkovKernelPskTauRockIsomKernel (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    IsMarkovKernel (pskTauRockIsomKernel c₁ c₂ XT s ε τ) := by
  rw [pskTauRockIsomKernel_def]; infer_instance

/-- Path law of the joint `(X_n, counts_n)` PSK-τ-ROCK Markov chain with initial state law `ν`. -/
noncomputable def pskTauRockIsomChain (ν : Measure ℝ) (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    Measure (ℕ → ℝ × (Fin 2 → ℕ)) :=
  TauCeti.Probability.markovChainLaw (ν ⊗ₘ isomPoissonKernel c₁ c₂ XT τ)
    (pskTauRockIsomKernel c₁ c₂ XT s ε τ)

theorem pskTauRockIsomChain_def (ν : Measure ℝ) (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    pskTauRockIsomChain ν c₁ c₂ XT s ε τ =
      TauCeti.Probability.markovChainLaw (ν ⊗ₘ isomPoissonKernel c₁ c₂ XT τ)
        (pskTauRockIsomKernel c₁ c₂ XT s ε τ) := by rfl

instance instIsProbabilityMeasurePskTauRockIsomChain (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    IsProbabilityMeasure (pskTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  rw [pskTauRockIsomChain_def]; infer_instance

private lemma pskTauRockIsomKernel_comp_compProd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    pskTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) =
      (skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μ) ⊗ₘ isomPoissonKernel c₁ c₂ XT τ := by
  let f : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2
  have hf := measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ
  have hmap_f : (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ).map f =
      skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μ := by
    ext T hT
    rw [Measure.map_apply hf hT, Measure.compProd_apply (hf hT),
      Measure.bind_apply hT (Kernel.aemeasurable _)]
    congr 1 with x
    rw [skTauRockIsomKernel_def, Kernel.map_apply' _ hf _ hT, Kernel.id_prod_apply' _ _ (hf hT)]
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.compProd_apply hS, ← hmap_f,
    MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  congr 1 with p
  rw [pskTauRockIsomKernel_def, Kernel.compProd_apply hS, Kernel.deterministic_apply]
  simp_rw [Kernel.prodMkLeft_apply]
  exact lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hS)

/-- Joint law of `(X_n, counts_n)` under `pskTauRockIsomChain`. -/
theorem pskTauRockIsomChain_map_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (c₁ c₂ XT : ℝ)
    (s : ℕ) (ε τ : ℝ) (n : ℕ) :
    (pskTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ ω n) =
      ((skTauRockIsomChain ν c₁ c₂ XT s ε τ).map fun ω ↦ ω n) ⊗ₘ
        isomPoissonKernel c₁ c₂ XT τ := by
  induction n with
  | zero =>
    rw [pskTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      skTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
  | succ n ih =>
    rw [pskTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      skTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      ← pskTauRockIsomChain_def, ← skTauRockIsomChain_def, ih]
    exact pskTauRockIsomKernel_comp_compProd _ c₁ c₂ XT s ε τ

/-- First coordinate `(ω n).1` of `pskTauRockIsomChain` has the same marginal law as
`skTauRockIsomChain`. -/
theorem pskTauRockIsomChain_map_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (c₁ c₂ XT : ℝ)
    (s : ℕ) (ε τ : ℝ) (n : ℕ) :
    (pskTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ (ω n).1) =
      (skTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ ω n) := by
  have hcomp : (fun ω : ℕ → ℝ × (Fin 2 → ℕ) ↦ (ω n).1) = Prod.fst ∘ (fun ω ↦ ω n) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply n),
    pskTauRockIsomChain_map_eval, ← Measure.fst, Measure.fst_compProd]

/-- Almost surely under `pskTauRockIsomChain`, `(ω (n + 1)).1` equals `skTauRockIsomUpdate`. -/
theorem pskTauRockIsomChain_ae_step (ν : Measure ℝ) [IsProbabilityMeasure ν] (c₁ c₂ XT : ℝ)
    (s : ℕ) (ε τ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂(pskTauRockIsomChain ν c₁ c₂ XT s ε τ),
      (ω (n + 1)).1 = skTauRockIsomUpdate c₁ c₂ XT s ε τ (ω n).1 (ω n).2 := by
  let f : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2
  have hf := measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ
  let E : Set ((ℝ × (Fin 2 → ℕ)) × (ℝ × (Fin 2 → ℕ))) := {q | q.2.1 ≠ f q.1}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (hf.comp measurable_fst)).compl
  have hpair : (pskTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ (ω n, ω (n + 1))) =
      ((pskTauRockIsomChain ν c₁ c₂ XT s ε τ).map fun ω ↦ ω n) ⊗ₘ
        pskTauRockIsomKernel c₁ c₂ XT s ε τ := by
    rw [pskTauRockIsomChain_def]; exact TauCeti.Probability.markovChainLaw_map_pair_succ _ _ n
  have hzero_pair :
      ((pskTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ (ω n, ω (n + 1)))) E = 0 := by
    rw [hpair, Measure.compProd_apply hE]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE)).mpr
      (ae_of_all _ fun p ↦ ?_)
    rw [pskTauRockIsomKernel_def]
    simp_rw [Kernel.compProd_apply (measurable_prodMk_left hE), Kernel.deterministic_apply,
      Kernel.prodMkLeft_apply]
    rw [lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left (measurable_prodMk_left hE))]
    have hpre : Prod.mk (f p) ⁻¹' (Prod.mk p ⁻¹' E) = ∅ := by ext c; simp [E]
    rw [hpre, measure_empty]; rfl
  have hzero_pre :
      (pskTauRockIsomChain ν c₁ c₂ XT s ε τ) ((fun ω ↦ (ω n, ω (n + 1))) ⁻¹' E) = 0 := by
    rwa [← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hE]
  rw [ae_iff, show {ω : ℕ → ℝ × (Fin 2 → ℕ) | ¬(ω (n + 1)).1 = f (ω n)} =
      (fun ω ↦ (ω n, ω (n + 1))) ⁻¹' E from rfl]; exact hzero_pre

private lemma compProd_post_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (c₁ c₂ XT τ α : ℝ) (hμ : MemLp id 2 μ) :
    let φ : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ isomClampedNoise c₁ c₂ XT τ p.1 p.2
    let ψ : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ p.1 + α * φ p
    ∫ p, ψ p ∂(μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) = ∫ x, x ∂μ ∧
      ProbabilityTheory.variance ψ (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) =
        ProbabilityTheory.variance id μ +
          α ^ 2 * ∫ x, (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) ∂μ := by
  dsimp only
  let φ : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ isomClampedNoise c₁ c₂ XT τ p.1 p.2
  have hφ := measurable_isomClampedNoise c₁ c₂ XT τ
  have hmem : MemLp φ 2 (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) := by
    rw [memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs, sq_abs]; rw [Measure.integrable_compProd_iff (by fun_prop)]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
          (memLp_isomClampedNoise_isomPoissonKernel c₁ c₂ XT τ x)
    · rw [show (fun x ↦ ∫ c, ‖φ (x, c) ^ 2‖ ∂(isomPoissonKernel c₁ c₂ XT τ x)) = fun x ↦
          max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 from funext fun x ↦ by
          rw [show (fun c ↦ ‖φ (x, c) ^ 2‖) = fun c ↦ φ (x, c) ^ 2 from
              funext fun c ↦ Real.norm_of_nonneg (sq_nonneg _)]
          exact integral_sq_isomClampedNoise_isomPoissonKernel c₁ c₂ XT τ x]
      exact integrable_clampedRates c₁ c₂ XT τ (hμ.integrable one_le_two)
  have h0 : ∫ p, φ p ∂(μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) = 0 := by
    rw [Measure.integral_compProd (hmem.integrable one_le_two)]
    simp_rw [φ, integral_isomClampedNoise_isomPoissonKernel, integral_zero]
  have hfst : MemLp (Prod.fst : ℝ × (Fin 2 → ℕ) → ℝ) 2 (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) := by
    simpa only [Function.id_comp] using
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (by rw [← Measure.fst, Measure.fst_compProd]; exact hμ)
  have hmul_int : Integrable (fun p : ℝ × (Fin 2 → ℕ) ↦ p.1 * φ p)
      (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) := hfst.integrable_mul hmem
  have horth : ∫ p, p.1 * φ p ∂(μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) = 0 := by
    rw [Measure.integral_compProd hmul_int]
    simp_rw [φ, integral_const_mul, integral_isomClampedNoise_isomPoissonKernel, mul_zero,
      integral_zero]
  have hfst_int : ∫ p : ℝ × (Fin 2 → ℕ), p.1 ∂(μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) = ∫ x, x ∂μ := by
    have hmap_fst : (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ).map Prod.fst = μ := by
      rw [← Measure.fst, Measure.fst_compProd]
    simpa only [id_eq] using (integral_map measurable_fst.aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable id _)).symm.trans (by rw [hmap_fst]; rfl)
  have hfst_var : ProbabilityTheory.variance (Prod.fst : ℝ × (Fin 2 → ℕ) → ℝ)
      (μ ⊗ₘ isomPoissonKernel c₁ c₂ XT τ) = ProbabilityTheory.variance id μ := by
    rw [← Function.id_comp (Prod.fst : ℝ × (Fin 2 → ℕ) → ℝ),
      ← ProbabilityTheory.variance_map measurable_id.aemeasurable measurable_fst.aemeasurable,
      ← Measure.fst, Measure.fst_compProd]
  refine ⟨?_, ?_⟩
  · rw [integral_add (hfst.integrable one_le_two) ((hmem.integrable one_le_two).const_mul _),
      integral_const_mul, h0, mul_zero, add_zero, hfst_int]
  · rw [variance_add_mul_orth α hfst hmem h0 horth, hfst_var,
      ProbabilityTheory.variance_of_integral_eq_zero hmem.aemeasurable h0,
      Measure.integral_compProd hmem.integrable_sq]
    simp_rw [φ, integral_sq_isomClampedNoise_isomPoissonKernel]

/-- Exact variance decomposition of postprocessed iterates `X̄_n` on `pskTauRockIsomChain` into
the state variance of `skTauRockIsomChain` plus `α²` times the expected clamped rate sum. -/
theorem pskTauRockIsomChain_variance_eq {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (n : ℕ) :
    let P := pskTauRockIsomChain ν c₁ c₂ XT s ε τ
    let XBar : ℕ → (ℕ → ℝ × (Fin 2 → ℕ)) → ℝ := fun n ω ↦
      pskScalarPostprocess s ε (ω n).1 (isomClampedNoise c₁ c₂ XT τ (ω n).1 (ω n).2)
    ProbabilityTheory.variance (XBar n) P =
      ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) +
        pskAlpha s ε ^ 2 *
          ∫ ω, (max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0)
            ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  dsimp only
  set P := pskTauRockIsomChain ν c₁ c₂ XT s ε τ; set Ps := skTauRockIsomChain ν c₁ c₂ XT s ε τ
  let ψ : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ p.1 + pskAlpha s ε * isomClampedNoise c₁ c₂ XT τ p.1 p.2
  have hψ_meas : Measurable ψ := measurable_fst.add
    (measurable_const.mul (measurable_isomClampedNoise c₁ c₂ XT τ))
  have hμn_mem : MemLp id 2 (Ps.map fun ω ↦ ω n) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mpr
      (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)
  have hXBar_eq : (fun ω : ℕ → ℝ × (Fin 2 → ℕ) ↦
      pskScalarPostprocess s ε (ω n).1 (isomClampedNoise c₁ c₂ XT τ (ω n).1 (ω n).2)) =
      ψ ∘ fun ω ↦ ω n := funext fun ω ↦ pskScalarPostprocess_def s ε (ω n).1 _
  rw [hXBar_eq, ← ProbabilityTheory.variance_map hψ_meas.aemeasurable
      (measurable_pi_apply n).aemeasurable, pskTauRockIsomChain_map_eval,
    (compProd_post_moments c₁ c₂ XT τ (pskAlpha s ε) hμn_mem).2,
    ProbabilityTheory.variance_map measurable_id.aemeasurable
      (measurable_pi_apply n).aemeasurable, Function.id_comp,
    integral_map (μ := Ps) (measurable_pi_apply n).aemeasurable
      (measurable_clampedRates c₁ c₂ XT τ).aestronglyMeasurable]

/-- Postprocessed iterates `X̄_n` on `pskTauRockIsomChain` have expectation converging to
`stationaryMean c₁ c₂ XT` and absolutely stable mean and variance under `τ ρ ≤ β s²`, `ε > 0`,
`τ > 0`, and `c₁ + c₂ > 0`. -/
theorem pskTauRockIsomChain_post_stability {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    let P := pskTauRockIsomChain ν c₁ c₂ XT s ε τ
    let XBar : ℕ → (ℕ → ℝ × (Fin 2 → ℕ)) → ℝ := fun n ω ↦
      pskScalarPostprocess s ε (ω n).1 (isomClampedNoise c₁ c₂ XT τ (ω n).1 (ω n).2)
    IsAbsStableMeanAndVar XBar P ∧
      Tendsto (fun n ↦ ∫ ω, XBar n ω ∂P) atTop (𝓝 (stationaryMean c₁ c₂ XT)) := by
  dsimp only
  set P := pskTauRockIsomChain ν c₁ c₂ XT s ε τ; set Ps := skTauRockIsomChain ν c₁ c₂ XT s ε τ
  let ψ : ℝ × (Fin 2 → ℕ) → ℝ := fun p ↦ p.1 + pskAlpha s ε * isomClampedNoise c₁ c₂ XT τ p.1 p.2
  let XBar : ℕ → (ℕ → ℝ × (Fin 2 → ℕ)) → ℝ := fun n ω ↦
    pskScalarPostprocess s ε (ω n).1 (isomClampedNoise c₁ c₂ XT τ (ω n).1 (ω n).2)
  have hψ_meas : Measurable ψ := measurable_fst.add
    (measurable_const.mul (measurable_isomClampedNoise c₁ c₂ XT τ))
  have hμn_mem : ∀ n, MemLp id 2 (Ps.map fun ω ↦ ω n) := fun n ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mpr
      (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)
  have hmom := fun n ↦ compProd_post_moments c₁ c₂ XT τ (pskAlpha s ε) (hμn_mem n)
  have hmap_n : ∀ n, P.map (fun ω ↦ ω n) = (Ps.map fun ω ↦ ω n) ⊗ₘ isomPoissonKernel c₁ c₂ XT τ :=
    pskTauRockIsomChain_map_eval ν c₁ c₂ XT s ε τ
  have hXBar_eq : ∀ n, XBar n = ψ ∘ fun ω ↦ ω n := fun n ↦ by
    funext ω; exact pskScalarPostprocess_def s ε (ω n).1 _
  have hXBar_mean : ∀ n, ∫ ω, XBar n ω ∂P = ∫ ω, ω n ∂Ps := fun n ↦ by
    rw [hXBar_eq n, show ∫ ω, (ψ ∘ fun ω ↦ ω n) ω ∂P = ∫ p, ψ p ∂(P.map fun ω ↦ ω n) from
        (integral_map (measurable_pi_apply n).aemeasurable hψ_meas.aestronglyMeasurable).symm,
      hmap_n n, (hmom n).1]
    simpa only [id_eq] using
      integral_map (μ := Ps) (measurable_pi_apply n).aemeasurable aestronglyMeasurable_id
  have hX_abs := skTauRockIsomChain_isAbsStableMeanAndVar (XT := XT) hsum hs hε hτ hstab hν
  have hX_mean := skTauRockIsomChain_tendsto_mean (XT := XT) hsum hs hε hτ hstab hν
  have hXBar_tend : Tendsto (fun n ↦ ∫ ω, XBar n ω ∂P) atTop (𝓝 (stationaryMean c₁ c₂ XT)) :=
    hX_mean.congr fun n ↦ (hXBar_mean n).symm
  rw [isAbsStableMeanAndVar_def] at hX_abs
  obtain ⟨M0, hM0⟩ := bounded_of_tendsto hX_mean; obtain ⟨M1, hM1⟩ := hX_abs.2
  refine ⟨(isAbsStableMeanAndVar_def _ _).mpr ⟨bounded_of_tendsto hXBar_tend,
      ⟨M1 + pskAlpha s ε ^ 2 * ((|c₁ * τ| + |c₂ * τ|) * (Real.sqrt M1 + M0) + |c₂ * XT * τ|),
      fun n ↦ ?_⟩⟩, hXBar_tend⟩
  have hm1 : ProbabilityTheory.variance (fun ω ↦ ω n) Ps ≤ M1 := hM1 n
  have hsqrt : Real.sqrt (ProbabilityTheory.variance (fun ω ↦ ω n) Ps) ≤ Real.sqrt M1 :=
    Real.sqrt_le_sqrt hm1
  have hm0 : |∫ ω, ω n ∂Ps| ≤ M0 := hM0 n
  have hint_le : ∫ ω, (max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0) ∂Ps ≤
      (|c₁ * τ| + |c₂ * τ|) * (Real.sqrt M1 + M0) + |c₂ * XT * τ| :=
    (integral_clampedRates_le c₁ c₂ XT τ (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)).trans
      (by gcongr)
  rw [pskTauRockIsomChain_variance_eq hsum hs hε τ hν n]
  linarith [hm1, mul_le_mul_of_nonneg_left hint_le (sq_nonneg (pskAlpha s ε))]

end Papers.arxiv_2106_09339
