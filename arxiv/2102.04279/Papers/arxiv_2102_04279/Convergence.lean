module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2102_04279.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Diffusion.LogConcaveGibbs
import PaperLib.Probability.Diffusion.OverdampedLangevinInvariance
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2102_04279.CEnLMCError
import Papers.arxiv_2102_04279.LMCConvergence

/-!
# Wasserstein-1 and Weak Convergence of Constrained Ensemble Langevin Monte Carlo

Proves `W₁` marginal convergence and empirical weak convergence of Constrained Ensemble Langevin
Monte Carlo (CEnLMC) toward the target strongly log-concave Gibbs measure
`MeasureTheory.gibbsMeasure volume 1 f`, together with a `d = 2, N = 2` joint non-vacuity witness.

## Main declarations

* `cEnLMC_wasserstein1_le`: finite-distance and quantitative `W₁` bound between the particle
  marginal law `q^m_i` and `MeasureTheory.gibbsMeasure volume 1 f`.
* `cEnLMC_weak_convergence_le`: integrability and `L¹` empirical-average convergence bound for
  Lipschitz observables `g` against `MeasureTheory.gibbsMeasure volume 1 f`.
* `cEnLMC_convergence_nonvacuous`: `d = 2, N = 2` joint satisfiability witness with
  `f(x) = ‖x‖^2 / 2`, `q0 = stdGaussian`, and `g(x) = ‖x‖`.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* Theorem 3.3, Part 1 (`thm:convergenceofCEnLMC`, `eqn:convergenceofCEnLMC`) ->
  `cEnLMC_wasserstein1_le`.
* Theorem 3.3, Part 2 (`thm:convergenceofCEnLMC`, `eqn:convergenceofCEnLMC2`) ->
  `cEnLMC_weak_convergence_le`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Private Law-Invariance, Moment, and Coupled Distance Helpers -/

private lemma map_cEnLMCPos_eq_canonical {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hgf : Measurable (gradient f))
    (h η R1 R2 Mf Nstar : ℝ) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) :
    P.map (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m) =
      (Measure.pi fun _ : Fin N ↦
        q0.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun z ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ (z j).1) (fun k j ↦ (z j).2 k) m) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : (Fin N → E × (ℕ → E)) → (Fin N → E) := fun z ↦
    cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ (z j).1) (fun k j ↦ (z j).2 k) m
  have hφ : Measurable φ := measurable_cEnLMCPos hf hgf h η R1 R2 Mf Nstar
    (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
    (fun k j ↦ (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply j))) m
  have hstream_meas : ∀ j : Fin N, Measurable (fun ω ↦ (x0 j ω, fun k ↦ ξ k j ω)) := fun j ↦
    (hNoise.measurable_x0 j).prodMk (measurable_pi_iff.mpr fun k ↦ hNoise.measurable_xi k j)
  have hpi : P.map (fun ω (j : Fin N) ↦ (x0 j ω, fun k ↦ ξ k j ω)) =
      Measure.pi fun _ : Fin N ↦ q0.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian E) := by
    rw [hNoise.iIndepFun_particleStreams.map_fun_eq_pi_map fun j ↦ (hstream_meas j).aemeasurable]
    congr 1; ext1 j
    exact (hNoise.hasLaw_particleStream j).map_eq
  rw [show (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m) =
      φ ∘ fun ω (j : Fin N) ↦ (x0 j ω, fun k ↦ ξ k j ω) from rfl,
    ← Measure.map_map hφ (measurable_pi_iff.mpr hstream_meas), hpi]

private lemma map_cEnLMCPos_vec_eq_of_isParticleNoise {d N : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0₁ : Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)} {ξ₁ : ℕ → Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {P₁ : Measure Ω₁} (hNoise₁ : IsParticleNoise q0 x0₁ ξ₁ P₁)
    {x0₂ : Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)} {ξ₂ : ℕ → Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)}
    {P₂ : Measure Ω₂} (hNoise₂ : IsParticleNoise q0 x0₂ ξ₂ P₂) (m : ℕ) :
    P₁.map (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0₁ j ω) (fun k j ↦ ξ₁ k j ω) m) =
      P₂.map (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0₂ j ω) (fun k j ↦ ξ₂ k j ω) m) :=
  (map_cEnLMCPos_eq_canonical hf hgf h η R1 R2 Mf Nstar hNoise₁ m).trans
    (map_cEnLMCPos_eq_canonical hf hgf h η R1 R2 Mf Nstar hNoise₂ m).symm

private lemma map_cEnLMCPos_eq_of_isParticleNoise {d N : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hgf : Measurable (gradient f)) (h η R1 R2 Mf Nstar : ℝ)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0₁ : Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)} {ξ₁ : ℕ → Fin N → Ω₁ → EuclideanSpace ℝ (Fin d)}
    {P₁ : Measure Ω₁} (hNoise₁ : IsParticleNoise q0 x0₁ ξ₁ P₁)
    {x0₂ : Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)} {ξ₂ : ℕ → Fin N → Ω₂ → EuclideanSpace ℝ (Fin d)}
    {P₂ : Measure Ω₂} (hNoise₂ : IsParticleNoise q0 x0₂ ξ₂ P₂) (m : ℕ) (i : Fin N) :
    P₁.map (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0₁ j ω) (fun k j ↦ ξ₁ k j ω) m i) =
      P₂.map (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0₂ j ω) (fun k j ↦ ξ₂ k j ω) m i) := by
  have hm₁ := measurable_cEnLMCPos hf hgf h η R1 R2 Mf Nstar
    hNoise₁.measurable_x0 hNoise₁.measurable_xi m
  have hm₂ := measurable_cEnLMCPos hf hgf h η R1 R2 Mf Nstar
    hNoise₂.measurable_x0 hNoise₂.measurable_xi m
  rw [show (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0₁ j ω) (fun k j ↦ ξ₁ k j ω) m i) =
      (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ v i) ∘ fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0₁ j ω) (fun k j ↦ ξ₁ k j ω) m from rfl,
    show (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0₂ j ω) (fun k j ↦ ξ₂ k j ω) m i) =
      (fun v : Fin N → EuclideanSpace ℝ (Fin d) ↦ v i) ∘ fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0₂ j ω) (fun k j ↦ ξ₂ k j ω) m from rfl,
    ← Measure.map_map (measurable_pi_apply i) hm₁, ← Measure.map_map (measurable_pi_apply i) hm₂,
    map_cEnLMCPos_vec_eq_of_isParticleNoise hf hgf h η R1 R2 Mf Nstar hNoise₁ hNoise₂ m]

private lemma memLp_two_of_lipschitzWith_gibbsMeasure {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ f) {g : EuclideanSpace ℝ (Fin d) → ℝ} {Kg : ℝ≥0}
    (hg_lip : LipschitzWith Kg g) :
    MemLp g 2 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) := by
  let p := MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 f
  have : IsProbabilityMeasure p := isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have hp2 : TauCeti.HasFiniteMoment 2 p :=
    hasFiniteMoment_two_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have hnorm_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) p :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hp2.memLp_id
  have hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) p := by
    refine ((integrable_const (2 * ‖g 0‖ ^ 2)).add (hnorm_sq.const_mul (2 * (Kg : ℝ) ^ 2))).mono'
      (hg_lip.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hdist : ‖g x - g 0‖ ≤ (Kg : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm, sub_zero] using hg_lip.dist_le_mul x 0
    have hgx : ‖g x‖ ≤ ‖g 0‖ + (Kg : ℝ) * ‖x‖ := by
      have := norm_add_le (g x - g 0) (g 0)
      rw [sub_add_cancel] at this; linarith
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : ‖g x‖ ^ 2 ≤ (‖g 0‖ + (Kg : ℝ) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgx 2
    nlinarith [sq_nonneg (‖g 0‖ - (Kg : ℝ) * ‖x‖)]
  exact (memLp_two_iff_integrable_sq_norm hg_lip.continuous.aestronglyMeasurable).mpr hg_sq

private lemma coupled_cEnLMC_dist_langevinFlow_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 y0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {B : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 (fun m i ω ↦
      (1 / √h) • (B i (((m : ℝ) + 1) * h) ω - B i ((m : ℝ) * h) ω)) P)
    (hB : ∀ i, IsStandardBrownianVec (B i) P)
    (hy0_law : ∀ i, HasLaw (y0 i) (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P)
    (hyB_indep : ∀ i, IndepFun (y0 i) (fun ω (s : ℝ) ↦ B i s ω) P)
    (hInt0 : ∀ i, Integrable (fun ω ↦ ‖x0 i ω - y0 i ω‖) P)
    (hInt0_eq : ∀ i, ∫ ω, ‖x0 i ω - y0 i ω‖ ∂P = (TauCeti.wassersteinEDist 1 q0
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f)).toReal)
    (hlmc : ∀ m i ω, lmcPos f h (fun j ↦ x0 j ω)
      (fun k j ↦ (1 / √h) • (B j (((k : ℝ) + 1) * h) ω - B j ((k : ℝ) * h) ω)) m i =
        lmcSingle f h (x0 i) (B i) m ω)
    (m : ℕ) (i : Fin N) :
    let ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k j ω ↦ (1 / √h) • (B j (((k : ℝ) + 1) * h) ω - B j ((k : ℝ) * h) ω)
    let p := MeasureTheory.gibbsMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 f
    Integrable (fun ω ↦ ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖) P ∧
      ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖ ∂P ≤
        Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
          (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
          √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
            Real.exp (R2 * (R2 + R1) / (2 * h)) := by
  intro ξ p
  have hxz := cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL
    hf_diff hf_lip hf_sc hf_min hNoise m i
  have hzy := lmc_dist_stationary_langevin_le hμ hL hh hhL hf_diff hf_sc hf_lip (hB i)
    (hNoise.hasLaw_x0 i).aemeasurable (hy0_law i) (hyB_indep i) (hInt0 i) m
  have hy_law : HasLaw (fun ω ↦ langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω) p P := by
    simpa only [← langevinFlow_def] using ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure
      hμ hL.le hf_diff hf_sc hf_lip (hB i) (hy0_law i) (hyB_indep i) (by positivity)
  have hx_meas : Measurable (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar
      (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) :=
    (measurable_pi_apply i).comp (measurable_cEnLMCPos hf_diff.continuous.measurable
      hf_lip.continuous.measurable h η R1 R2 Mf Nstar hNoise.measurable_x0 hNoise.measurable_xi m)
  have hlmc_fn : (fun ω ↦ ‖lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
      langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖) =
      fun ω ↦ ‖lmcSingle f h (x0 i) (B i) m ω - langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖ :=
    funext fun ω ↦ by rw [hlmc m i ω]
  have hzy' : Integrable (fun ω ↦ ‖lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
      langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖) P ∧
      ∫ ω, ‖lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖ ∂P ≤
      Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
        5 * (L / μ) * √(h * (d : ℝ)) := by
    rw [hlmc_fn, ← hInt0_eq i]; exact hzy
  have htri : ∀ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
      langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖ ≤
      ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ +
      ‖lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖ := fun ω ↦ norm_sub_le_norm_sub_add_norm_sub
    _ (lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) _
  have hxy_int : Integrable (fun ω ↦ ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω)
      (fun k j ↦ ξ k j ω) m i - langevinFlow f (B i) (y0 i) ((m : ℝ) * h) ω‖) P :=
    (hxz.1.add hzy'.1).mono'
      (hx_meas.aemeasurable.sub hy_law.aemeasurable).norm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]; exact htri ω)
  refine ⟨hxy_int, ?_⟩
  have hmono := integral_mono hxy_int (hxz.1.add hzy'.1) htri
  rw [Pi.add_def, integral_add hxz.1 hzy'.1] at hmono
  linarith [hxz.2, hzy'.2]

private lemma sq_integral_abs_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫ ω, |U ω| ∂P) ^ 2 ≤ ∫ ω, (U ω) ^ 2 ∂P := by
  have hU_int : Integrable (fun ω ↦ |U ω|) P := (hU.integrable one_le_two).abs
  have hU_sq : Integrable (fun ω ↦ (U ω) ^ 2) P := hU.integrable_sq
  let I := ∫ ω, |U ω| ∂P
  have hnn : 0 ≤ ∫ ω, ((U ω) ^ 2 - (2 * I) * |U ω| + I ^ 2) ∂P := integral_nonneg (μ := P)
    fun ω ↦ show (0 : ℝ) ≤ (U ω) ^ 2 - (2 * I) * |U ω| + I ^ 2 by
      nlinarith [sq_nonneg (|U ω| - I), sq_abs (U ω)]
  rw [integral_add (f := fun ω ↦ (U ω) ^ 2 - (2 * I) * |U ω|) (g := fun _ ↦ I ^ 2)
      (hU_sq.sub (hU_int.const_mul (2 * I))) (integrable_const (I ^ 2)),
    integral_sub hU_sq (hU_int.const_mul (2 * I)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ (∫ ω, (U ω) ^ 2 ∂P) - 2 * I * I + I ^ 2 at hnn
  nlinarith

/-! ### Theorem 3.3: $W_1$ and Weak Convergence of CEnLMC -/

/-- Wasserstein-1 marginal convergence of Constrained Ensemble Langevin Monte Carlo: for a
`μ`-strongly convex, `L`-smooth potential `f` with `0 < h ≤ 1 / L` and initial distribution `q0` of
finite first moment, the `m`-th iterate marginal `q^m_i` lies at finite `W_1` distance from the
target Gibbs measure `p = gibbsMeasure volume 1 f`, bounded by the exponentially decaying initial
Wasserstein error plus the discretization and ensemble gradient approximation errors. -/
theorem cEnLMC_wasserstein1_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hq0 : TauCeti.HasFiniteMoment 1 q0)
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let q_mi := P.map
      (fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i)
    let p := MeasureTheory.gibbsMeasure (volume : Measure _) 1 f
    TauCeti.wassersteinEDist 1 q_mi p ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 q_mi p).toReal ≤
        Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
          (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
          √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
            Real.exp (R2 * (R2 + R1) / (2 * h)) := by
  intro q_mi p
  obtain ⟨Ω', mΩ', P', x0', y0', B', hNoise', hB', hy0_law', hyB_indep', _,
      hInt0', hInt0_eq', hlmc_eq'⟩ :=
    exists_coupled_cEnLMC_langevin (N := N) hμ hf_sc hq0 hh
  let _ : MeasurableSpace Ω' := mΩ'
  let ξ' : ℕ → Fin N → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun k j ω ↦ (1 / √h) • (B' j (((k : ℝ) + 1) * h) ω - B' j ((k : ℝ) * h) ω)
  let X' : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦
    cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0' j ω) (fun k j ↦ ξ' k j ω) m i
  let Y' : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦ langevinFlow f (B' i) (y0' i) ((m : ℝ) * h) ω
  have hX'_meas : Measurable X' := (measurable_pi_apply i).comp (measurable_cEnLMCPos
    hf_diff.continuous.measurable hf_lip.continuous.measurable h η R1 R2 Mf Nstar
    hNoise'.measurable_x0 hNoise'.measurable_xi m)
  have hq_eq : P'.map X' = q_mi := map_cEnLMCPos_eq_of_isParticleNoise
    hf_diff.continuous.measurable hf_lip.continuous.measurable h η R1 R2 Mf Nstar
    hNoise' hNoise m i
  have hY'_law : HasLaw Y' p P' := by
    simpa only [Y', ← langevinFlow_def] using ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure
      hμ hL.le hf_diff hf_sc hf_lip (hB' i) (hy0_law' i) (hyB_indep' i) (by positivity)
  have hXY_meas : AEMeasurable (fun ω ↦ (X' ω, Y' ω)) P' :=
    hX'_meas.aemeasurable.prodMk hY'_law.aemeasurable
  let γ := P'.map (fun ω ↦ (X' ω, Y' ω))
  have hγ : TauCeti.IsCoupling γ q_mi p :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hX'_meas.aemeasurable hY'_law.aemeasurable
      hq_eq hY'_law.map_eq
  have hW_le_lint : TauCeti.wassersteinEDist 1 q_mi p ≤ ∫⁻ ω, edist (X' ω) (Y' ω) ∂P' := by
    have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist one_ne_zero
      ENNReal.one_ne_top hγ
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
    exact h1.trans_eq (lintegral_map' measurable_edist.aemeasurable hXY_meas)
  have hdist := coupled_cEnLMC_dist_langevinFlow_le hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL
    hf_diff hf_lip hf_sc hf_min hNoise' hB' hy0_law' hyB_indep' hInt0' hInt0_eq' hlmc_eq' m i
  have hlint_eq : ∫⁻ ω, edist (X' ω) (Y' ω) ∂P' = ENNReal.ofReal (∫ ω, ‖X' ω - Y' ω‖ ∂P') := by
    rw [ofReal_integral_eq_lintegral_ofReal hdist.1 (.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun ω ↦ by rw [edist_dist, dist_eq_norm]
  have hW_le_ofReal : TauCeti.wassersteinEDist 1 q_mi p ≤
      ENNReal.ofReal (∫ ω, ‖X' ω - Y' ω‖ ∂P') := hW_le_lint.trans_eq hlint_eq
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_le_ofReal, ?_⟩
  exact (ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)
    hW_le_ofReal).trans hdist.2

/-- Weak empirical convergence of Constrained Ensemble Langevin Monte Carlo: for a `μ`-strongly
convex, `L`-smooth potential `f` with `0 < h ≤ 1 / L`, initial distribution `q0` of finite first
moment, `N > 0` particles, and any `Kg`-Lipschitz test function `g`, the empirical expectation
error `|(1/N) ∑ᵢ g(x^m_i) - ∫ g dp|` is `P`-integrable and bounded by `Kg` times the `W_1` error
bound plus `σ_g / √N`, where `σ_g = √(∫ (g - ∫ g dp)^2 dp)` is the Gibbs standard deviation. -/
theorem cEnLMC_weak_convergence_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hN : 0 < N) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1)
    (hηR2 : η ≤ R2) (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hq0 : TauCeti.HasFiniteMoment 1 q0)
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} (hNoise : IsParticleNoise q0 x0 ξ P)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {Kg : ℝ≥0} (hg_lip : LipschitzWith Kg g) (m : ℕ) :
    let p := MeasureTheory.gibbsMeasure (volume : Measure _) 1 f
    let σg := √(∫ x, (g x - ∫ y, g y ∂p) ^ 2 ∂p)
    Integrable (fun ω ↦ |(N : ℝ)⁻¹ * ∑ i : Fin N, g (cEnLMCPos f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) - ∫ y, g y ∂p|) P ∧
      ∫ ω, |(N : ℝ)⁻¹ * ∑ i : Fin N, g (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i) - ∫ y, g y ∂p| ∂P ≤
        (Kg : ℝ) * (Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
          (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
          √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
            Real.exp (R2 * (R2 + R1) / (2 * h))) + σg / √(N : ℝ) := by
  intro p σg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure p := isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have hg_mem2 : MemLp g 2 p := memLp_two_of_lipschitzWith_gibbsMeasure hμ hf_sc hg_lip
  obtain ⟨Ω', mΩ', P', x0', y0', B', hNoise', hB', hy0_law', hyB_indep', hyB_iIndep',
      hInt0', hInt0_eq', hlmc_eq'⟩ :=
    exists_coupled_cEnLMC_langevin (N := N) hμ hf_sc hq0 hh
  let _ : MeasurableSpace Ω' := mΩ'
  have : IsProbabilityMeasure P' := hNoise'.isProbabilityMeasure
  let ξ' : ℕ → Fin N → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun k j ω ↦ (1 / √h) • (B' j (((k : ℝ) + 1) * h) ω - B' j ((k : ℝ) * h) ω)
  let Xvec : Ω → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m
  let Xvec' : Ω' → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0' j ω) (fun k j ↦ ξ' k j ω) m
  have hXvec_meas : Measurable Xvec := measurable_cEnLMCPos hf_diff.continuous.measurable
    hf_lip.continuous.measurable h η R1 R2 Mf Nstar hNoise.measurable_x0 hNoise.measurable_xi m
  have hXvec'_meas : Measurable Xvec' := measurable_cEnLMCPos hf_diff.continuous.measurable
    hf_lip.continuous.measurable h η R1 R2 Mf Nstar hNoise'.measurable_x0 hNoise'.measurable_xi m
  have hvec_eq : P.map Xvec = P'.map Xvec' := map_cEnLMCPos_vec_eq_of_isParticleNoise
    hf_diff.continuous.measurable hf_lip.continuous.measurable h η R1 R2 Mf Nstar
    hNoise hNoise' m
  let μg : ℝ := ∫ y, g y ∂p
  let ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun v ↦ |(N : ℝ)⁻¹ * ∑ i : Fin N, g (v i) - μg|
  have hψ_meas : Measurable ψ := (((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    hg_lip.continuous.measurable.comp (measurable_pi_apply i))).sub measurable_const).norm)
  let Y' : Fin N → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ langevinFlow f (B' i) (y0' i) ((m : ℝ) * h) ω
  have hY'_law : ∀ i, HasLaw (Y' i) p P' := fun i ↦ by
    simpa only [Y', ← langevinFlow_def] using ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure
      hμ hL.le hf_diff hf_sc hf_lip (hB' i) (hy0_law' i) (hyB_indep' i) (by positivity)
  have hgY_mem2 : ∀ i, MemLp (fun ω ↦ g (Y' i ω)) 2 P' := fun i ↦
    ((hY'_law i).map_eq.symm ▸ hg_mem2).comp_of_map (hY'_law i).aemeasurable
  have hgY_int_eq : ∀ i, ∫ ω, g (Y' i ω) ∂P' = μg := fun i ↦
    (hY'_law i).integral_comp hg_lip.continuous.aestronglyMeasurable
  let S : Ω' → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (Y' i ω)
  have hS_mem2 : MemLp S 2 P' :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hgY_mem2 i).const_mul (N : ℝ)⁻¹
  have hS_int : ∫ ω, S ω ∂P' = μg := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hgY_mem2 i).integrable one_le_two]
    simp_rw [hgY_int_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  let U : Ω' → ℝ := fun ω ↦ S ω - μg
  have hU_mem2 : MemLp U 2 P' := hS_mem2.sub (memLp_const μg)
  have hU_var : ∫ ω, (U ω) ^ 2 ∂P' = Var[g; p] / (N : ℝ) := by
    have hU_eq : ∫ ω, (U ω) ^ 2 ∂P' = Var[S; P'] := by
      rw [variance_eq_integral hS_mem2.aemeasurable, hS_int]
    have hS_var : Var[S; P'] = ((N : ℝ)⁻¹) ^ 2 * Var[∑ i : Fin N, fun ω ↦ g (Y' i ω); P'] := by
      rw [show S = fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, fun ω ↦ g (Y' i ω)) ω from by
        ext ω; simp [S, Finset.sum_apply]]
      exact variance_const_mul (N : ℝ)⁻¹ (∑ i : Fin N, fun ω ↦ g (Y' i ω)) P'
    have hgY_ind : iIndepFun (fun i ω ↦ g (Y' i ω)) P' :=
      (iIndepFun_langevinFlow hL.le hf_lip (fun i ↦ (hB' i).continuous_path) hyB_iIndep'
        ((m : ℝ) * h)).comp (fun _ ↦ g) (fun _ ↦ hg_lip.continuous.measurable)
    have hsum_var : Var[∑ i : Fin N, fun ω ↦ g (Y' i ω); P'] =
        ∑ i : Fin N, Var[fun ω ↦ g (Y' i ω); P'] :=
      IndepFun.variance_sum (fun i _ ↦ hgY_mem2 i) (fun i _ j _ hij ↦ hgY_ind.indepFun hij)
    have hvar_i : ∀ i : Fin N, Var[fun ω ↦ g (Y' i ω); P'] = Var[g; p] := fun i ↦ by
      have hm := variance_map (μ := P') (Y := Y' i) (X := g)
        ((hY'_law i).map_eq.symm ▸ hg_mem2.aemeasurable) (hY'_law i).aemeasurable
      rw [(hY'_law i).map_eq] at hm
      exact hm.symm
    rw [hU_eq, hS_var, hsum_var]
    simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hU_abs_le : ∫ ω, |U ω| ∂P' ≤ σg / √(N : ℝ) := by
    have hsq := (sq_integral_abs_le_integral_sq hU_mem2).trans_eq hU_var
    have hvar_eq : Var[g; p] = ∫ x, (g x - μg) ^ 2 ∂p :=
      variance_eq_integral hg_mem2.aemeasurable
    have hσ_eq : √(Var[g; p] / (N : ℝ)) = σg / √(N : ℝ) := by
      rw [Real.sqrt_div (variance_nonneg g p), hvar_eq]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq hσ_eq
  have hdist : ∀ i : Fin N,
      Integrable (fun ω ↦ ‖Xvec' ω i - Y' i ω‖) P' ∧
        ∫ ω, ‖Xvec' ω i - Y' i ω‖ ∂P' ≤
          Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
            (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
            √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
              Real.exp (R2 * (R2 + R1) / (2 * h)) := fun i ↦
    coupled_cEnLMC_dist_langevinFlow_le hd hh hhL hη hR1 hηR2 hMf hNstar hμ hL
      hf_diff hf_lip hf_sc hf_min hNoise' hB' hy0_law' hyB_indep' hInt0' hInt0_eq' hlmc_eq' m i
  let Dsum : Ω' → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (Kg : ℝ) * ‖Xvec' ω i - Y' i ω‖
  have hDsum_int : Integrable Dsum P' :=
    (integrable_finsetSum _ fun i _ ↦ (hdist i).1.const_mul (Kg : ℝ)).const_mul (N : ℝ)⁻¹
  have hpt : ∀ ω, ψ (Xvec' ω) ≤ Dsum ω + |U ω| := fun ω ↦ by
    have hsplit : (N : ℝ)⁻¹ * ∑ i : Fin N, g (Xvec' ω i) - μg =
        ((N : ℝ)⁻¹ * ∑ i : Fin N, (g (Xvec' ω i) - g (Y' i ω))) + U ω := by
      dsimp only [U, S]
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    have hfirst : |(N : ℝ)⁻¹ * ∑ i : Fin N, (g (Xvec' ω i) - g (Y' i ω))| ≤ Dsum ω := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hN_pos.le)
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hg_lip.dist_le_mul (Xvec' ω i) (Y' i ω)
    dsimp only [ψ]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hfirst le_rfl)
  have hψ'_int : Integrable (fun ω ↦ ψ (Xvec' ω)) P' := by
    refine (hDsum_int.add (hU_mem2.integrable one_le_two).abs).mono'
      (hψ_meas.comp hXvec'_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (abs_nonneg _)]
    exact hpt ω
  have hψ'_le : ∫ ω, ψ (Xvec' ω) ∂P' ≤
      (Kg : ℝ) * (Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
        (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
        √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
          Real.exp (R2 * (R2 + R1) / (2 * h))) + σg / √(N : ℝ) := by
    have hmono := integral_mono hψ'_int (hDsum_int.add (hU_mem2.integrable one_le_two).abs) hpt
    rw [Pi.add_def, integral_add hDsum_int (hU_mem2.integrable one_le_two).abs] at hmono
    have hD_le : ∫ ω, Dsum ω ∂P' ≤
        (Kg : ℝ) * (Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0 p).toReal +
          (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
          √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
            Real.exp (R2 * (R2 + R1) / (2 * h))) := by
      dsimp only [Dsum]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hdist i).1.const_mul (Kg : ℝ)]
      simp_rw [integral_const_mul]
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, (Kg : ℝ) * ∫ ω, ‖Xvec' ω i - Y' i ω‖ ∂P'
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (Kg : ℝ) * (Real.exp (-μ * h * (m : ℝ) / 2) *
              (TauCeti.wassersteinEDist 1 q0 p).toReal +
              (5 * (L / μ) * √(h * (d : ℝ)) + (L / μ) * η * (d : ℝ)) +
              √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
                Real.exp (R2 * (R2 + R1) / (2 * h))) := by
            gcongr with i; exact (hdist i).2
        _ = _ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN_pos.ne', one_mul]
    exact hmono.trans (add_le_add hD_le hU_abs_le)
  have hψ_int : Integrable (fun ω ↦ ψ (Xvec ω)) P := by
    change Integrable (ψ ∘ Xvec) P
    rw [← integrable_map_measure hψ_meas.aestronglyMeasurable hXvec_meas.aemeasurable, hvec_eq,
      integrable_map_measure hψ_meas.aestronglyMeasurable hXvec'_meas.aemeasurable]
    exact hψ'_int
  have hψ_eq : ∫ ω, ψ (Xvec ω) ∂P = ∫ ω, ψ (Xvec' ω) ∂P' := by
    rw [← integral_map hXvec_meas.aemeasurable hψ_meas.aestronglyMeasurable, hvec_eq,
      integral_map hXvec'_meas.aemeasurable hψ_meas.aestronglyMeasurable]
  exact ⟨hψ_int, hψ_eq ▸ hψ'_le⟩

/-- Non-degenerate (`d = 2, N = 2`) joint satisfiability witness confirming that all hypotheses
of the `W_1` and weak convergence bounds hold simultaneously for `f(x) = ‖x‖^2 / 2` (`μ = L = 1`),
`q0 = stdGaussian`, and `g(x) = ‖x‖` (`Kg = 1`). -/
theorem cEnLMC_convergence_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x0 : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsParticleNoise (stdGaussian (EuclideanSpace ℝ (Fin 2))) x0 ξ P ∧
      TauCeti.HasFiniteMoment 1 (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      Differentiable ℝ f ∧ LipschitzWith ⟨1, zero_le_one⟩ (gradient f) ∧
      StrongConvexOn Set.univ 1 f ∧ (∀ x, 0 ≤ f x) ∧ LipschitzWith ⟨1, zero_le_one⟩ g ∧
      (0 : ℕ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 1 ∧ (0 : ℝ) < 1 / 4 ∧
      (0 : ℝ) ≤ 1 ∧ (1 / 4 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨Ω, mΩ, P, x0, ξ, hNoise⟩ := exists_isParticleNoise 2 2 (stdGaussian E)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hf_grad : ∀ x : E, HasGradientAt f x x := fun x ↦ by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hfd : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ)
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp only [f]; ring)
      ).congr_fderiv (by ext v; simp [smul_eq_mul, nsmul_eq_mul])
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_grad x).differentiableAt
  have hgrad_id : gradient f = id := funext fun x ↦ (hf_grad x).gradient
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    simpa [f, div_eq_inv_mul] using TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 1
  have hmom : TauCeti.HasFiniteMoment 1 (stdGaussian E) := by
    rw [← gibbsMeasure_half_norm_sq_eq_stdGaussian_of_inner]
    exact hasFiniteMoment_one_gibbsMeasure_of_strongConvexOn zero_lt_one
      (TauCeti.strongConvexOn_half_mul_norm_sq 1)
  have hg_lip : LipschitzWith ⟨1, zero_le_one⟩ (fun x : E ↦ ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm]
      exact (abs_norm_sub_norm_le x y).trans_eq (one_mul _).symm
  exact ⟨Ω, mΩ, P, x0, ξ, f, fun x ↦ ‖x‖, hNoise, hmom, hf_diff, hgrad_id ▸ LipschitzWith.id,
    hf_sc, fun x ↦ by dsimp only [f]; positivity, hg_lip, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end Papers.arxiv_2102_04279
