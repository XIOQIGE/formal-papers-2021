/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Caratheodory
public import Papers.arxiv_2103_07553.Moduli

import TauCeti.Probability.Independence.InfinitePi

/-!
# Consistency of Optimal Values and Optimal Solution Sets for Smooth Estimators

Complete formalization of Section 2.1 of Dentcheva and Lin, *"Bias Reduction in Sample-Based
Optimization"* (`arXiv:2103.07553v1`), at natural metric, normed, and measure-theoretic generality:

1. **Modulus Vanishing, Continuity, Carathéodory Bridges, and Objective Regularity**: automatic
   `ω x 0 = 0`, spatial continuity/measurability, `IsCaratheodoryFamilyOn` upgrades, and
   `ContinuousOn` / integrability of `expectedObjective`, `saaObjective`,
   `smoothedSampleObjective`, and `kernelSampleObjective`.
2. **Measurability, `Integrable`, and `MemLp` of `saaOptVal` and `kernelOptVal`**: countable-dense
   `sInf` reduction on compact pseudometric decision sets yielding Borel measurability, $L^1(\mu)$,
   and $L^p(\mu)$ (`MemLp`, including $p = 2$) bounds.
3. **Uniform Strong Laws for Measure-Smoothed and Kernel-Smoothed Objectives**: almost-sure uniform
   convergence (`TendstoUniformlyOn` and `sSup` discrepancy vanishing) for measure-smoothed
   estimators and for kernel-smoothed estimators under both $x$-dependent `HasUniformKernelModulus`
   (via Etemadi's SLLN at reciprocal scales and DCT) and $x$-independent $K$-integrable moduli.
4. **Deterministic Perturbation Theory, Optimal-Value / Optimal-Set Consistency, and `[Nontrivial]`
   Witness**: deterministic stability of `sInf` and argmin `excessDist`, almost-sure consistency of
   `smoothOptVal`/`smoothOptSet` and `kernelOptVal`/`kernelOptSet`, and an active `[Nontrivial]`
   witness (`exists_nontrivial_kernel_consistency_witness`).

## Main declarations

* `modulus_zero_eq_zero`,
  `IsMeasureAdaptedModulus.zero_eq_zero`,
  `IsKernelIntegrableModulus.zero_eq_zero`,
  `IsMeasureAdaptedModulus.continuous`,
  `IsKernelIntegrableModulus.continuous`,
  `HasUniformAdaptedModulus.isCaratheodoryFamilyOn`,
  `HasUniformKernelModulus.isCaratheodoryFamilyOn`,
  `continuousOn_saaObjective`,
  `continuousOn_smoothedSampleObjective`,
  `continuousOn_kernelSampleObjective`.
* `measurable_saaOptVal`, `integrable_saaOptVal`,
  `memLp_saaOptVal`, `measurable_kernelOptVal`,
  `integrable_kernelOptVal`, `memLp_kernelOptVal`.
* `tendsto_sSup_abs_sub_of_tendstoUniformlyOn`,
  `ae_tendstoUniformlyOn_saaObjective`,
  `ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus`,
  `ae_tendsto_sSup_smoothedSampleObjective_of_isProperApproxConvIdentity`,
  `ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus`,
  `ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus`,
  `ae_tendsto_sSup_inv_pow_sum_integral_of_uniformModulus`.
* `tendsto_sInf_image_of_tendstoUniformlyOn`,
  `tendsto_excessDist_isMinOn_of_tendstoUniformlyOn`,
  `ae_tendsto_smoothOptVal_and_excessDist_of_isProperApproxConvIdentity`,
  `ae_tendsto_kernelOptVal_and_excessDist_of_uniformModulus`,
  `ae_tendsto_kernelOptVal_and_excessDist_of_hasUniformKernelModulus`,
  `exists_nontrivial_kernel_consistency_witness`.

## Source correspondence

* `main.tex`:
  - lines 206–237 & 294: `modulus_zero_eq_zero`,
    `IsKernelIntegrableModulus.isMeasureAdaptedModulus_rescaledKernelMeasure`,
    `isKernelIntegrableModulus_of_holder_hasPosFiniteSecondMoment`.
  - `` (lines 238–281):
    `ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus`,
    `ae_tendsto_sSup_smoothedSampleObjective_of_isProperApproxConvIdentity`,
    `ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus`.
  - `` (lines 297–327):
    `ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus`,
    `ae_tendsto_sSup_kernelSampleObjective_of_uniformModulus`,
    `ae_tendsto_sSup_inv_pow_sum_integral_of_uniformModulus`.
  - `` (lines 336–374):
    `tendsto_sInf_image_of_tendstoUniformlyOn`,
    `tendsto_excessDist_isMinOn_of_tendstoUniformlyOn`,
    `ae_tendsto_smoothOptVal_and_excessDist_of_isProperApproxConvIdentity`,
    `ae_tendsto_kernelOptVal_and_excessDist_of_uniformModulus`,
    `ae_tendsto_kernelOptVal_and_excessDist_of_hasUniformKernelModulus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07553

/-! ### 1. Modulus Vanishing, Spatial Continuity, Carathéodory Bridges, and Objective Regularity -/

section ModulusAndCaratheodory

/-- Any function $w : \mathbb{R} \to \mathbb{R}$ nonnegative at $0$, nondecreasing on $[0, \infty)$,
and right-vanishing at $0$ satisfies $w(0) = 0$. -/
theorem modulus_zero_eq_zero {w : ℝ → ℝ} (hw0 : 0 ≤ w 0) (hmono : MonotoneOn w (Ici 0))
    (hlim : Tendsto w (𝓝[>] 0) (𝓝 0)) : w 0 = 0 :=
  le_antisymm
    (ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun _ ht ↦ hmono le_rfl (le_of_lt ht) (le_of_lt ht)))
    hw0

private lemma tendsto_nhdsWithin_Ici_zero_of_zero_eq_zero {w : ℝ → ℝ} (hw0 : w 0 = 0)
    (hlim : Tendsto w (𝓝[>] 0) (𝓝 0)) : Tendsto w (𝓝[≥] 0) (𝓝 0) := by
  rw [← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
  exact ⟨hlim, by rw [nhdsWithin_singleton]; simpa [hw0] using tendsto_pure_nhds w (0 : ℝ)⟩

private lemma measurable_modulus_scale_norm {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E] {w : ℝ → ℝ} (hmono : MonotoneOn w (Ici 0)) {c : ℝ} (hc : 0 ≤ c) :
    Measurable fun z : E ↦ w (c * ‖z‖) := by
  have hm : Measurable fun t : ℝ ↦ w (max 0 t) :=
    (show Monotone fun t : ℝ ↦ w (max 0 t) from fun a b hab ↦
      hmono (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)).measurable
  have heq : (fun z : E ↦ w (c * ‖z‖)) = (fun t ↦ w (max 0 t)) ∘ fun z ↦ c * ‖z‖ := by
    ext z; simp [max_eq_right (mul_nonneg hc (norm_nonneg z))]
  exact heq ▸ hm.comp (measurable_const.mul continuous_norm.measurable)

private lemma integrable_modulus_scale_mul_kernel {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEStronglyMeasurable K volume) {w : ℝ → ℝ} {h₀ c : ℝ}
    (hh₀ : 0 ≤ h₀) (hc0 : 0 ≤ c) (hch₀ : c ≤ h₀) (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hw_mono : MonotoneOn w (Ici 0)) (hw_int : Integrable (fun z ↦ w (h₀ * ‖z‖) * K z) volume) :
    Integrable (fun z ↦ w (c * ‖z‖) * K z) volume := by
  refine hw_int.mono'
    ((measurable_modulus_scale_norm hw_mono hc0).aestronglyMeasurable.mul hK_meas)
    (ae_of_all _ fun z ↦ ?_)
  have h1 : 0 ≤ c * ‖z‖ := mul_nonneg hc0 (norm_nonneg z)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg _ h1), abs_of_nonneg (hK_nonneg z)]
  exact mul_le_mul_of_nonneg_right
    (hw_mono h1 (mul_nonneg hh₀ (norm_nonneg z)) (mul_le_mul_of_nonneg_right hch₀ (norm_nonneg z)))
    (hK_nonneg z)

private lemma continuous_of_norm_modulus {E : Type*} [NormedAddCommGroup E] {g : E → ℝ}
    {ω : E → ℝ → ℝ} (hlim : ∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) : Continuous g := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlim x) ε hε
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  by_cases hyx : y = x
  · simp [hyx, hε]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hω_lt : dist (ω x ‖y - x‖) 0 < ε :=
      hδ hpos (by simpa [Real.dist_eq, abs_of_pos hpos, dist_eq_norm] using hy)
    rw [Real.dist_eq, sub_zero] at hω_lt
    have hstep := hbound x (y - x); rw [add_sub_cancel] at hstep; rw [Real.dist_eq]
    exact hstep.trans_lt ((le_abs_self _).trans_lt hω_lt)

section MeasureAdaptedBridges
variable {Θ E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
  {ν : ℕ → Measure E} {U : Set Θ} {F : Θ → E → ℝ} {g : E → ℝ} {ω : E → ℝ → ℝ}
/-- Every measure-adapted modulus $\omega$ vanishes identically at $t = 0$. -/
theorem IsMeasureAdaptedModulus.zero_eq_zero (h : IsMeasureAdaptedModulus ν g ω) (x : E) :
    ω x 0 = 0 := by
  rcases isMeasureAdaptedModulus_iff.mp h with ⟨hnonneg, hlim, hmono, _, _⟩
  exact modulus_zero_eq_zero (hnonneg x 0 le_rfl) (hmono x) (hlim x)
/-- Every uniform measure-adapted modulus $\omega$ vanishes identically at $t = 0$. -/
theorem HasUniformAdaptedModulus.zero_eq_zero (h : HasUniformAdaptedModulus ν U F ω) (x : E) :
    ω x 0 = 0 := by
  rcases hasUniformAdaptedModulus_iff.mp h with ⟨hnonneg, hlim, hmono, _, _⟩
  exact modulus_zero_eq_zero (hnonneg x 0 le_rfl) (hmono x) (hlim x)
/-- Any function admitting a measure-adapted modulus of continuity is continuous on $E$. -/
theorem IsMeasureAdaptedModulus.continuous (h : IsMeasureAdaptedModulus ν g ω) : Continuous g := by
  rcases isMeasureAdaptedModulus_iff.mp h with ⟨_, hlim, _, hbound, _⟩
  exact continuous_of_norm_modulus hlim hbound
/-- On `[OpensMeasurableSpace E]`, a function with a measure-adapted modulus is Borel measurable. -/
theorem IsMeasureAdaptedModulus.measurable [OpensMeasurableSpace E]
    (h : IsMeasureAdaptedModulus ν g ω) : Measurable g := h.continuous.measurable
/-- A parametric family with a uniform $x$-independent norm modulus and parameter continuity is
a Carathéodory family under every measure $P$ on $E$. -/
theorem isCaratheodoryFamilyOn_of_uniformModulus [TopologicalSpace Θ] [OpensMeasurableSpace E]
    (P : Measure E) {w : ℝ → ℝ} (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) : IsCaratheodoryFamilyOn P U F :=
  isCaratheodoryFamilyOn_iff.mpr
    ⟨fun u hu ↦
      (continuous_of_norm_modulus (fun _ ↦ hw_lim) (hw_bound u hu)).measurable.aemeasurable,
      hcont⟩
/-- Combining `HasUniformAdaptedModulus` with parameter continuity yields
`IsCaratheodoryFamilyOn`. -/
theorem HasUniformAdaptedModulus.isCaratheodoryFamilyOn [TopologicalSpace Θ]
    [OpensMeasurableSpace E] (hmod : HasUniformAdaptedModulus ν U F ω)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (P : Measure E) :
    IsCaratheodoryFamilyOn P U F :=
  isCaratheodoryFamilyOn_iff.mpr
    ⟨fun _ hu ↦ (hmod.isMeasureAdaptedModulus hu).measurable.aemeasurable, hcont⟩
end MeasureAdaptedBridges

section KernelModulusBridges
variable {Θ : Type*} {m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ} {h₀ : ℝ} {U : Set Θ}
  {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
/-- Every kernel-integrable modulus $\omega$ vanishes identically at $t = 0$. -/
theorem IsKernelIntegrableModulus.zero_eq_zero (h : IsKernelIntegrableModulus K h₀ g ω)
    (x : EuclideanSpace ℝ (Fin m)) : ω x 0 = 0 := by
  rcases isKernelIntegrableModulus_iff.mp h with ⟨_, hnonneg, hlim, hmono, _, _⟩
  exact modulus_zero_eq_zero (hnonneg x 0 le_rfl) (hmono x) (hlim x)
/-- Every uniform kernel-integrable modulus $\omega$ vanishes identically at $t = 0$. -/
theorem HasUniformKernelModulus.zero_eq_zero (h : HasUniformKernelModulus P K h₀ U F ω)
    (x : EuclideanSpace ℝ (Fin m)) : ω x 0 = 0 := by
  rcases hasUniformKernelModulus_iff.mp h with ⟨_, hnonneg, hlim, hmono, _, _, _⟩
  exact modulus_zero_eq_zero (hnonneg x 0 le_rfl) (hmono x) (hlim x)
/-- Any function admitting a kernel-integrable modulus is continuous on $\mathbb{R}^m$. -/
theorem IsKernelIntegrableModulus.continuous (h : IsKernelIntegrableModulus K h₀ g ω) :
    Continuous g := by
  rcases isKernelIntegrableModulus_iff.mp h with ⟨_, _, hlim, _, hbound, _⟩
  exact continuous_of_norm_modulus hlim hbound
/-- Any function admitting a kernel-integrable modulus is Borel measurable on $\mathbb{R}^m$. -/
theorem IsKernelIntegrableModulus.measurable (h : IsKernelIntegrableModulus K h₀ g ω) :
    Measurable g := h.continuous.measurable
/-- Combining `HasUniformKernelModulus` with parameter continuity yields
`IsCaratheodoryFamilyOn`. -/
theorem HasUniformKernelModulus.isCaratheodoryFamilyOn [TopologicalSpace Θ]
    (hmod : HasUniformKernelModulus P K h₀ U F ω) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) :
    IsCaratheodoryFamilyOn P U F :=
  isCaratheodoryFamilyOn_iff.mpr
    ⟨fun _ hu ↦ (hmod.isKernelIntegrableModulus hu).measurable.aemeasurable, hcont⟩
/-- Rescaled-kernel modulus bridge requiring neither an explicit `ω x 0 = 0` hypothesis nor
bandwidth nonnegativity (`h_N → 0`). -/
theorem IsKernelIntegrableModulus.isMeasureAdaptedModulus_rescaledKernelMeasure
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEStronglyMeasurable K volume)
    (hmod : IsKernelIntegrableModulus K h₀ g ω) {h : ℕ → ℝ} (hh_tendsto : Tendsto h atTop (𝓝 0)) :
    IsMeasureAdaptedModulus (fun N ↦ rescaledKernelMeasure K (h N)) g ω := by
  have hh_abs : Tendsto (fun N ↦ |h N|) atTop (𝓝 0) := by simpa using hh_tendsto.abs
  have hadapt_abs :=
    Papers.arxiv_2103_07553.isMeasureAdaptedModulus_rescaledKernelMeasure hK_nonneg
      hK_meas hmod hmod.zero_eq_zero (Eventually.of_forall fun N ↦ abs_nonneg (h N)) hh_abs
  rcases isMeasureAdaptedModulus_iff.mp hadapt_abs with
    ⟨hω_nonneg, hω_lim, hω_mono, hg_bound, hint_abs⟩
  refine isMeasureAdaptedModulus_iff.mpr ⟨hω_nonneg, hω_lim, hω_mono, hg_bound, fun x ↦ ?_⟩
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ ω x ‖z‖ := by
    simpa using measurable_modulus_scale_norm (E := EuclideanSpace ℝ (Fin m)) (hω_mono x)
      zero_le_one
  refine ⟨?_, (hint_abs x).2.congr fun N ↦ ?_⟩
  · filter_upwards [(hint_abs x).1] with N hN
    rw [integrable_rescaledKernelMeasure_iff hK_nonneg hK_meas.aemeasurable (h N)
      hm1.aestronglyMeasurable]
    rw [integrable_rescaledKernelMeasure_iff hK_nonneg hK_meas.aemeasurable |h N|
      hm1.aestronglyMeasurable] at hN
    exact hN.congr (ae_of_all _ fun z ↦ by simp [norm_smul])
  · rw [integral_rescaledKernelMeasure hK_nonneg hK_meas.aemeasurable |h N|
      hm1.aestronglyMeasurable,
      integral_rescaledKernelMeasure hK_nonneg hK_meas.aemeasurable (h N)
        hm1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [norm_smul])
end KernelModulusBridges

section ObjectiveContinuity
variable {Θ : Type*}
/-- Dominated-convergence continuity of `expectedObjective P F` on $U$ for a Carathéodory family. -/
theorem continuousOn_expectedObjective {X : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace X] {P : Measure X} {U : Set Θ} {F : Θ → X → ℝ} {g : X → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ᵐ x ∂P, |F u x| ≤ g x) : ContinuousOn (expectedObjective P F) U :=
  funext (expectedObjective_apply P F) ▸ hF.continuousOn_integral hg hdom
/-- Under parameter continuity, `saaObjective ξ F` is continuous on $U$ for every sample $\xi$. -/
theorem continuousOn_saaObjective {X : Type*} [TopologicalSpace Θ] {U : Set Θ} {F : Θ → X → ℝ}
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {N : ℕ} (ξ : Fin N → X) :
    ContinuousOn (saaObjective ξ F) U :=
  funext (saaObjective_apply ξ F) ▸
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont (ξ i))

section SmoothedRegularity
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
/-- Under a finite smoothing measure $\mu_s$ and $|F_u(x + z) - F_u(x)| \le w(‖z‖)$ with
$z \mapsto w(‖z‖)$ integrable under $\mu_s$, $z \mapsto F_u(x + z)$ is $\mu_s$-integrable. -/
theorem integrable_shift_of_modulus {μ_s : Measure E} [IsFiniteMeasure μ_s] {F_u : E → ℝ}
    (hmeas : Measurable F_u) {x : E} {w : ℝ → ℝ} (hbound : ∀ z, |F_u (x + z) - F_u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖) μ_s) : Integrable (fun z ↦ F_u (x + z)) μ_s := by
  have hadd : Measurable fun z : E ↦ x + z := (continuous_const.add continuous_id).measurable
  refine ((integrable_const |F_u x|).add hw_int).mono'
    (hmeas.comp hadd).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have htri : |F_u (x + z)| ≤ |F_u x| + |F_u (x + z) - F_u x| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel] using norm_add_le (F_u x) (F_u (x + z) - F_u x)
  linarith [hbound z]
/-- Under parameter continuity and a finite smoothing measure $\mu_s$, `smoothedSampleObjective` is
continuous on $U$ whenever $z \mapsto \omega(\xi_i, ‖z‖)$ is $\mu_s$-integrable. -/
theorem continuousOn_smoothedSampleObjective [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {μ_s : Measure E} [IsFiniteMeasure μ_s] {U : Set Θ} {F : Θ → E → ℝ} {ω : E → ℝ → ℝ}
    (hF_meas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {N : ℕ}
    {ξ : Fin N → E}
    (hbound : ∀ i : Fin N, ∀ u ∈ U, ∀ z, |F u (ξ i + z) - F u (ξ i)| ≤ ω (ξ i) ‖z‖)
    (hω_int : ∀ i : Fin N, Integrable (fun z ↦ ω (ξ i) ‖z‖) μ_s) :
    ContinuousOn (smoothedSampleObjective μ_s ξ F) U := by
  have hterm : ∀ i : Fin N, ContinuousOn (fun u ↦ ∫ z, F u (ξ i + z) ∂μ_s) U := fun i ↦ by
    have hadd_i : Measurable fun z : E ↦ ξ i + z := (continuous_const.add continuous_id).measurable
    let G : Θ → E → ℝ := fun u z ↦ F u (ξ i + z) - F u (ξ i)
    have hG_car : IsCaratheodoryFamilyOn μ_s U G := isCaratheodoryFamilyOn_iff.mpr
      ⟨fun u hu ↦ (((hF_meas u hu).comp hadd_i).sub measurable_const).aemeasurable,
       fun z ↦ (hcont (ξ i + z)).sub (hcont (ξ i))⟩
    have hG_cont : ContinuousOn (fun u ↦ ∫ z, G u z ∂μ_s) U :=
      hG_car.continuousOn_integral (hω_int i) (fun u hu ↦ ae_of_all _ (hbound i u hu))
    have hbase_cont : ContinuousOn (fun u ↦ ∫ _z, F u (ξ i) ∂μ_s) U :=
      (show (fun u ↦ ∫ _z, F u (ξ i) ∂μ_s) = fun u ↦ μ_s.real univ * F u (ξ i) by
        ext u; simp [smul_eq_mul]) ▸ continuousOn_const.mul (hcont (ξ i))
    refine (hG_cont.add hbase_cont).congr fun u hu ↦ ?_
    dsimp only [Pi.add_apply, G]
    rw [integral_sub (integrable_shift_of_modulus (hF_meas u hu) (hbound i u hu) (hω_int i))
      (integrable_const _), sub_add_cancel]
  exact funext (smoothedSampleObjective_apply μ_s ξ F) ▸
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hterm i)
/-- Under `HasUniformAdaptedModulus ν U F ω`, `smoothedSampleObjective (ν k) ξ F` is eventually
continuous on $U$ with integrable shifted integrands for every fixed sample $\xi$. -/
theorem HasUniformAdaptedModulus.eventually_continuousOn_smoothedSampleObjective
    [TopologicalSpace Θ] [FirstCountableTopology Θ] {ν : ℕ → Measure E}
    (hprob : ∀ k, IsProbabilityMeasure (ν k)) {U : Set Θ} {F : Θ → E → ℝ} {ω : E → ℝ → ℝ}
    (hmod : HasUniformAdaptedModulus ν U F ω) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {N : ℕ} (ξ : Fin N → E) :
    ∀ᶠ k in atTop, ContinuousOn (smoothedSampleObjective (ν k) ξ F) U ∧
      ∀ i : Fin N, ∀ u ∈ U, Integrable (fun z ↦ F u (ξ i + z)) (ν k) := by
  rcases hasUniformAdaptedModulus_iff.mp hmod with ⟨_, _, _, hbound, hadapt⟩
  have hF_meas : ∀ u ∈ U, Measurable (F u) :=
    fun u hu ↦ (hmod.isMeasureAdaptedModulus hu).measurable
  filter_upwards [eventually_all.mpr fun i ↦ (hadapt (ξ i)).1] with k hk
  have : IsProbabilityMeasure (ν k) := hprob k
  exact ⟨continuousOn_smoothedSampleObjective hF_meas hcont
      (fun i u hu z ↦ hbound u hu (ξ i) z) hk,
    fun i u hu ↦ integrable_shift_of_modulus (hF_meas u hu) (hbound u hu (ξ i)) (hk i)⟩
end SmoothedRegularity

section KernelRegularity
variable {m : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
/-- Under $K \ge 0$, `Integrable K volume`, and $|F_u(x + z) - F_u(x)| \le \omega(x, ‖z‖)$ with
$z \mapsto \omega(x, |h|\,‖z‖) K(z)$ integrable, $z \mapsto F_u(x + h z) K(z)$ is integrable. -/
theorem integrable_kernel_shift_of_modulus (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume)
    {F_u : EuclideanSpace ℝ (Fin m) → ℝ} (hmeas : Measurable F_u)
    {x : EuclideanSpace ℝ (Fin m)} {h : ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hbound : ∀ z, |F_u (x + z) - F_u x| ≤ ω x ‖z‖)
    (hω_int : Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume) :
    Integrable (fun z ↦ F_u (x + h • z) * K z) volume := by
  have hm_shift : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ F_u (x + h • z) :=
    hmeas.comp ((measurable_const_add x).comp (continuous_const_smul h).measurable)
  refine ((hK_int.const_mul |F_u x|).add hω_int).mono'
    (hm_shift.aestronglyMeasurable.mul hK_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg z)]
  dsimp only [Pi.add_apply]; rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hK_nonneg z)
  have hb := hbound (h • z); rw [norm_smul, Real.norm_eq_abs] at hb
  have htri : |F_u (x + h • z)| ≤ |F_u x| + |F_u (x + h • z) - F_u x| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel] using
      norm_add_le (F_u x) (F_u (x + h • z) - F_u x)
  linarith
/-- Under parameter continuity, $K \ge 0$, `Integrable K volume`, measurable $F(u, \cdot)$, and
integrable $z \mapsto \omega(\xi_i, |h|\,‖z‖) K(z)$, `kernelSampleObjective K h ξ F` is continuous
on $U$. -/
theorem continuousOn_kernelSampleObjective [TopologicalSpace Θ] [FirstCountableTopology Θ]
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume) {h : ℝ} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hF_meas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {N : ℕ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin m)}
    (hbound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖)
    (hω_int : ∀ i : Fin N, Integrable (fun z ↦ ω (ξ i) (|h| * ‖z‖) * K z) volume) :
    ContinuousOn (kernelSampleObjective K h ξ F) U := by
  have hterm : ∀ i : Fin N, ContinuousOn (fun u ↦ ∫ z, F u (ξ i + h • z) * K z ∂volume) U :=
    fun i ↦ by
      let G : Θ → EuclideanSpace ℝ (Fin m) → ℝ :=
        fun u z ↦ (F u (ξ i + h • z) - F u (ξ i)) * K z
      have hG_car : IsCaratheodoryFamilyOn volume U G := isCaratheodoryFamilyOn_iff.mpr
        ⟨fun u hu ↦ ((((hF_meas u hu).comp ((measurable_const_add (ξ i)).comp
          (continuous_const_smul h).measurable)).sub measurable_const).aemeasurable).mul
            hK_int.aemeasurable,
         fun z ↦ ((hcont (ξ i + h • z)).sub (hcont (ξ i))).mul continuousOn_const⟩
      have hG_cont : ContinuousOn (fun u ↦ ∫ z, G u z ∂volume) U :=
        hG_car.continuousOn_integral (hω_int i) fun u hu ↦ ae_of_all _ fun z ↦ by
          dsimp [G]; rw [abs_mul, abs_of_nonneg (hK_nonneg z)]
          have hb := hbound u hu (ξ i) (h • z); rw [norm_smul, Real.norm_eq_abs] at hb
          exact mul_le_mul_of_nonneg_right hb (hK_nonneg z)
      have hbase_cont : ContinuousOn (fun u ↦ ∫ z, F u (ξ i) * K z ∂volume) U :=
        (show (fun u ↦ ∫ z, F u (ξ i) * K z ∂volume) = fun u ↦ F u (ξ i) * ∫ z, K z ∂volume from
          funext fun _ ↦ integral_const_mul _ _) ▸ (hcont (ξ i)).mul continuousOn_const
      refine (hG_cont.add hbase_cont).congr fun u hu ↦ ?_
      have hsub_eq : (fun z ↦ G u z) =
          fun z ↦ F u (ξ i + h • z) * K z - F u (ξ i) * K z := by ext z; dsimp [G]; ring
      dsimp only [Pi.add_apply]
      rw [hsub_eq, integral_sub
        (integrable_kernel_shift_of_modulus hK_nonneg hK_int (hF_meas u hu)
          (hbound u hu (ξ i)) (hω_int i))
        (hK_int.const_mul (F u (ξ i))), sub_add_cancel]
  exact funext (kernelSampleObjective_apply K h ξ F) ▸
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hterm i)
/-- Under `HasUniformKernelModulus P K h₀ U F ω`, parameter continuity, $K \ge 0$,
`Integrable K volume`, and $|h| \le h_0$, `kernelSampleObjective K h ξ F` is continuous on $U$ with
Lebesgue-integrable shifted kernel integrands. -/
theorem HasUniformKernelModulus.continuousOn_and_integrable_kernelSampleObjective
    [TopologicalSpace Θ] [FirstCountableTopology Θ] {P : Measure (EuclideanSpace ℝ (Fin m))}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume) {h₀ h : ℝ} (hh : |h| ≤ h₀)
    {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} (hmod : HasUniformKernelModulus P K h₀ U F ω)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (kernelSampleObjective K h ξ F) U ∧
      ∀ i : Fin N, ∀ u ∈ U, Integrable (fun z ↦ F u (ξ i + h • z) * K z) volume := by
  rcases hasUniformKernelModulus_iff.mp hmod with
    ⟨hh₀, hω_nonneg, _, hω_mono, hbound, hω_int_h₀, _⟩
  have hF_meas : ∀ u ∈ U, Measurable (F u) :=
    fun u hu ↦ (hmod.isKernelIntegrableModulus hu).measurable
  have hω_int_h : ∀ x, Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume := fun x ↦
    integrable_modulus_scale_mul_kernel hK_nonneg hK_int.aestronglyMeasurable hh₀.le
      (abs_nonneg h) hh (hω_nonneg x) (hω_mono x) (hω_int_h₀ x)
  exact ⟨continuousOn_kernelSampleObjective hK_nonneg hK_int hF_meas hcont hbound
      (fun i ↦ hω_int_h (ξ i)),
    fun i u hu ↦ integrable_kernel_shift_of_modulus hK_nonneg hK_int (hF_meas u hu)
      (hbound u hu (ξ i)) (hω_int_h (ξ i))⟩
end KernelRegularity
end ObjectiveContinuity
end ModulusAndCaratheodory

/-! ### 2. Measurability, `Integrable`, and `MemLp` of `saaOptVal` and `kernelOptVal` -/

private lemma abs_sInf_image_le {Θ : Type*} {U : Set Θ} (hUne : U.Nonempty) {φ : Θ → ℝ} {M : ℝ}
    (hdom : ∀ u ∈ U, |φ u| ≤ M) : |sInf (φ '' U)| ≤ M := by
  rcases hUne with ⟨u₀, hu₀⟩
  exact abs_le.mpr
    ⟨le_csInf ⟨φ u₀, u₀, hu₀, rfl⟩ (forall_mem_image.mpr fun u hu ↦ neg_le_of_abs_le (hdom u hu)),
     (csInf_le ⟨-M, forall_mem_image.mpr fun u hu ↦ neg_le_of_abs_le (hdom u hu)⟩
       ⟨u₀, hu₀, rfl⟩).trans (le_of_abs_le (hdom u₀ hu₀))⟩

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = 0 := by ext; simp
    exact hz ▸ MemLp.zero
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ae_eq
      (Eventually.of_forall fun _ ↦ (Finset.sum_insert ha).symm)

section OptValIntegrability
variable {Θ : Type*} [PseudoMetricSpace Θ]

private lemma measurable_sInf_on_isCompact {Ω : Type*} [MeasurableSpace Ω] {U : Set Θ}
    (hU : IsCompact U) {Φ : Ω → Θ → ℝ} (hcont : ∀ ω, ContinuousOn (Φ ω) U)
    (hmeas : ∀ u ∈ U, Measurable fun ω ↦ Φ ω u) : Measurable fun ω ↦ sInf (Φ ω '' U) := by
  have : TopologicalSpace.SeparableSpace ↥U := hU.totallyBounded.isSeparable.separableSpace
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense ↥U
  let D : Set Θ := Subtype.val '' D₀
  have hD_sub : D ⊆ U := Subtype.coe_image_subset U D₀
  have hsInf : ∀ ω, sInf (Φ ω '' U) = sInf ((fun u ↦ Φ ω u) '' D) := fun ω ↦ by
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · rw [subset_empty_iff.mp hD_sub]
    · have : Nonempty ↥U := hUne.to_subtype
      have hD_ne : D.Nonempty := hD₀_dense.nonempty.image Subtype.val
      have hbddU : BddBelow (Φ ω '' U) := (hU.image_of_continuousOn (hcont ω)).bddBelow
      have hbddD : BddBelow (Φ ω '' D) := hbddU.mono (image_mono hD_sub)
      let ψ : ↥U → ℝ := U.domRestrict (Φ ω)
      have hsub_cl : closure D₀ ⊆ ψ ⁻¹' Ici (sInf (Φ ω '' D)) :=
        closure_minimal (fun y hy ↦ csInf_le hbddD ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩)
          (isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont ω)))
      have hle_U : ∀ u ∈ U, sInf (Φ ω '' D) ≤ Φ ω u := fun u hu ↦
        hsub_cl (by simp [hD₀_dense.closure_eq] : (⟨u, hu⟩ : ↥U) ∈ closure D₀)
      exact le_antisymm
        (csInf_le_csInf hbddU (hD_ne.image (Φ ω)) (image_mono hD_sub))
        (le_csInf (hUne.image (Φ ω)) (forall_mem_image.mpr hle_U))
  exact (funext hsInf) ▸
    Measurable.sInf (hD₀_count.image Subtype.val) fun u hu ↦ hmeas u (hD_sub hu)

private lemma memLp_sInf_sampleAvg {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Measure X} {p : ℝ≥0∞} {U : Set Θ} (hU : IsCompact U)
    {Φ : Ω → Θ → ℝ} (hm : Measurable fun ω ↦ sInf (Φ ω '' U))
    {N : ℕ} {X_seq : Fin N → Ω → X} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P) {envP : X → ℝ} (henv : MemLp envP p P)
    (hdom : U.Nonempty → ∀ ω, ∀ u ∈ U, |Φ ω u| ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, envP (X_seq i ω)) :
    MemLp (fun ω ↦ sInf (Φ ω '' U)) p μ := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have hz : (fun ω : Ω ↦ sInf (Φ ω '' (∅ : Set Θ))) = 0 := by ext; simp
    exact hz ▸ MemLp.zero
  · have hmem_i : ∀ i : Fin N, MemLp (fun ω ↦ envP (X_seq i ω)) p μ := fun i ↦ by
      simpa [Function.comp_def] using
        (memLp_map_measure_iff ((hident i).symm ▸ henv.aestronglyMeasurable)
          (hX i).aemeasurable).mp ((hident i).symm ▸ henv)
    refine ((memLp_finset_sum Finset.univ fun i _ ↦ hmem_i i).const_mul (N : ℝ)⁻¹).mono'
      hm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_sInf_image_le hUne (hdom hUne ω))

section SAAOptVal
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
/-- On compact $U$, `ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F` is Borel measurable. -/
theorem measurable_saaOptVal {U : Set Θ} (hU : IsCompact U) {F : Θ → X → ℝ}
    (hF_meas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {N : ℕ} {X_seq : Fin N → Ω → X} (hX : ∀ i, Measurable (X_seq i)) :
    Measurable fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F := by
  simp_rw [saaOptVal_def]
  refine measurable_sInf_on_isCompact hU (fun ω ↦ continuousOn_saaObjective hcont _) fun u hu ↦ ?_
  exact (funext fun _ ↦ saaObjective_apply _ F u) ▸ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hF_meas u hu).comp (hX i))
/-- On compact $U$, `saaOptVal` belongs to `MemLp · p μ` (including $p = 2$) under `MemLp g p P`. -/
theorem memLp_saaOptVal {μ : Measure Ω} {P : Measure X} {p : ℝ≥0∞} {U : Set Θ}
    (hU : IsCompact U) {F : Θ → X → ℝ} {g : X → ℝ} (hF_meas : ∀ u ∈ U, Measurable (F u))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hg : MemLp g p P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {N : ℕ} {X_seq : Fin N → Ω → X}
    (hX : ∀ i, Measurable (X_seq i)) (hident : ∀ i, μ.map (X_seq i) = P) :
    MemLp (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) p μ := by
  have hm := measurable_saaOptVal hU hF_meas hcont hX
  simp_rw [saaOptVal_def] at hm ⊢
  refine memLp_sInf_sampleAvg hU hm hX hident hg fun _ ω u hu ↦ ?_
  rw [saaObjective_apply, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hdom u hu (X_seq i ω)))
    (by positivity)
/-- On compact $U$, `saaOptVal` is $\mu$-integrable under `Integrable g P`. -/
theorem integrable_saaOptVal {μ : Measure Ω} {P : Measure X} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → X → ℝ} {g : X → ℝ} (hF_meas : ∀ u ∈ U, Measurable (F u))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {N : ℕ} {X_seq : Fin N → Ω → X}
    (hX : ∀ i, Measurable (X_seq i)) (hident : ∀ i, μ.map (X_seq i) = P) :
    Integrable (fun ω ↦ saaOptVal (fun i ↦ X_seq i ω) U F) μ :=
  memLp_one_iff_integrable.mp
    (memLp_saaOptVal hU hF_meas hcont (memLp_one_iff_integrable.mpr hg) hdom hX hident)
end SAAOptVal

section KernelOptVal
variable {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]

private lemma measurable_integral_kernel_shift {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_meas : AEStronglyMeasurable K volume) {F_u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hFu : Measurable F_u) (h : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ ∫ z, F_u (x + h • z) * K z ∂volume := by
  let K₀ : EuclideanSpace ℝ (Fin m) → ℝ := hK_meas.mk K
  have hprod_meas : Measurable
      fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        F_u (p.1 + h • p.2) * K₀ p.2 :=
    (hFu.comp (continuous_fst.add ((continuous_const_smul h).comp continuous_snd)).measurable).mul
      (hK_meas.measurable_mk.comp measurable_snd)
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ ∫ z, F_u (x + h • z) * K z ∂volume) =
      fun x ↦ ∫ z, F_u (x + h • z) * K₀ z ∂volume :=
    funext fun x ↦ integral_congr_ae
      (hK_meas.ae_eq_mk.mono fun z hz ↦ congrArg (F_u (x + h • z) * ·) hz)
  exact heq ▸ hprod_meas.stronglyMeasurable.integral_prod_right'.measurable

private lemma abs_integral_kernel_shift_le {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume)
    {F_u : EuclideanSpace ℝ (Fin m) → ℝ} (hFu : Measurable F_u)
    {x : EuclideanSpace ℝ (Fin m)} {h gx : ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hdom : |F_u x| ≤ gx) (hbound : ∀ z, |F_u (x + z) - F_u x| ≤ ω x ‖z‖)
    (hω_vol : Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume) :
    |∫ z, F_u (x + h • z) * K z ∂volume| ≤
      (∫ z, K z ∂volume) * gx + ∫ z, ω x (|h| * ‖z‖) * K z ∂volume := by
  have hint_prod := integrable_kernel_shift_of_modulus hK_nonneg hK_int hFu hbound hω_vol
  have hle_int : ∫ z, ‖F_u (x + h • z) * K z‖ ∂volume ≤
      ∫ z, (gx * K z + ω x (|h| * ‖z‖) * K z) ∂volume := by
    refine integral_mono hint_prod.norm ((hK_int.const_mul gx).add hω_vol) fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg z), ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hK_nonneg z)
    have hb := hbound (h • z); rw [norm_smul, Real.norm_eq_abs] at hb
    have htri : |F_u (x + h • z)| ≤ |F_u x| + |F_u (x + h • z) - F_u x| := by
      simpa only [Real.norm_eq_abs, add_sub_cancel] using
        norm_add_le (F_u x) (F_u (x + h • z) - F_u x)
    linarith
  have hrhs : ∫ z, (gx * K z + ω x (|h| * ‖z‖) * K z) ∂volume =
      (∫ z, K z ∂volume) * gx + ∫ z, ω x (|h| * ‖z‖) * K z ∂volume := by
    rw [integral_add (hK_int.const_mul gx) hω_vol, integral_const_mul, mul_comm]
  rw [← Real.norm_eq_abs, ← hrhs]
  exact (norm_integral_le_integral_norm _).trans hle_int

/-- On compact $U$, `ω₀ ↦ kernelOptVal K h (fun i ↦ X_seq i ω₀) U F` is Borel measurable. -/
theorem measurable_kernelOptVal {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume) {h : ℝ} {U : Set Θ}
    (hU : IsCompact U) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} (hF_meas : ∀ u ∈ U, Measurable (F u))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    (hmod : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖)
    (hω_vol : ∀ x, Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume)
    {N : ℕ} {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i, Measurable (X_seq i)) :
    Measurable fun ω₀ ↦ kernelOptVal K h (fun i ↦ X_seq i ω₀) U F := by
  simp_rw [kernelOptVal_def]
  refine measurable_sInf_on_isCompact hU
    (fun ω₀ ↦ continuousOn_kernelSampleObjective hK_nonneg hK_int hF_meas hcont hmod
      fun i ↦ hω_vol (X_seq i ω₀)) fun u hu ↦ ?_
  exact (funext fun _ ↦ kernelSampleObjective_apply K h _ F u) ▸ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_integral_kernel_shift hK_int.aestronglyMeasurable (hF_meas u hu) h).comp (hX i))
/-- On compact $U$, `kernelOptVal` belongs to `MemLp · p μ` (including $p = 2$) under `MemLp g p P`
and `MemLp (fun x ↦ ∫ z, ω x (|h| * ‖z‖) * K z ∂volume) p P`. -/
theorem memLp_kernelOptVal {μ : Measure Ω} {P : Measure (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume)
    {h : ℝ} {U : Set Θ} (hU : IsCompact U) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hF_meas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    (hg : MemLp g p P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hmod : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖)
    (hω_vol : ∀ x, Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume)
    (hω_P : MemLp (fun x ↦ ∫ z, ω x (|h| * ‖z‖) * K z ∂volume) p P)
    {N : ℕ} {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P) :
    MemLp (fun ω₀ ↦ kernelOptVal K h (fun i ↦ X_seq i ω₀) U F) p μ := by
  have hm := measurable_kernelOptVal hK_nonneg hK_int hU hF_meas hcont hmod hω_vol hX
  simp_rw [kernelOptVal_def] at hm ⊢
  refine memLp_sInf_sampleAvg hU hm hX hident ((hg.const_mul (∫ z, K z ∂volume)).add hω_P)
    fun _ ω₀ u hu ↦ ?_
  rw [kernelSampleObjective_apply, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      abs_integral_kernel_shift_le hK_nonneg hK_int (hF_meas u hu)
        (hdom u hu (X_seq i ω₀)) (hmod u hu (X_seq i ω₀)) (hω_vol (X_seq i ω₀))))
    (by positivity)
/-- On compact $U$, `kernelOptVal` is $\mu$-integrable under `Integrable g P` and
`Integrable (fun x ↦ ∫ z, ω x (|h| * ‖z‖) * K z ∂volume) P`. -/
theorem integrable_kernelOptVal {μ : Measure Ω} {P : Measure (EuclideanSpace ℝ (Fin m))}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume)
    {h : ℝ} {U : Set Θ} (hU : IsCompact U) {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hF_meas : ∀ u ∈ U, Measurable (F u)) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hmod : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖)
    (hω_vol : ∀ x, Integrable (fun z ↦ ω x (|h| * ‖z‖) * K z) volume)
    (hω_P : Integrable (fun x ↦ ∫ z, ω x (|h| * ‖z‖) * K z ∂volume) P)
    {N : ℕ} {X_seq : Fin N → Ω → EuclideanSpace ℝ (Fin m)} (hX : ∀ i, Measurable (X_seq i))
    (hident : ∀ i, μ.map (X_seq i) = P) :
    Integrable (fun ω₀ ↦ kernelOptVal K h (fun i ↦ X_seq i ω₀) U F) μ :=
  memLp_one_iff_integrable.mp (memLp_kernelOptVal hK_nonneg hK_int hU hF_meas hcont
    (memLp_one_iff_integrable.mpr hg) hdom hmod hω_vol (memLp_one_iff_integrable.mpr hω_P)
    hX hident)
end KernelOptVal
end OptValIntegrability

/-! ### 3. Uniform Strong Laws for Smooth & Kernel Sample Objectives -/

section UniformConsistency

/-- Uniform convergence on $U$ implies convergence of $\sup_{u \in U} |f(u) - f_n(u)| \to 0$
(including when $U = \emptyset$). -/
theorem tendsto_sSup_abs_sub_of_tendstoUniformlyOn {Θ ι : Type*} {l : Filter ι} {U : Set Θ}
    {f_N : ι → Θ → ℝ} {f : Θ → ℝ} (h : TendstoUniformlyOn f_N f l U) :
    Tendsto (fun n ↦ sSup ((fun u ↦ |f u - f_N n u|) '' U)) l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦
    hc.trans_le (Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ abs_nonneg _)), fun ε hε ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp [hε]
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / 2) (half_pos hε)] with n hn
    refine (csSup_le (hUne.image _) (forall_mem_image.mpr fun u hu ↦ ?_)).trans_lt (half_lt_self hε)
    have hlt := hn u hu; rw [Real.dist_eq] at hlt; exact hlt.le

/-- **SAA Uniform Strong Law of Large Numbers**: along any pairwise independent sequence with law
$P$, `saaObjective (fun i : Fin N ↦ X_seq i ω) F` converges uniformly on compact $U$ to
`expectedObjective P F` $\mu$-almost surely. -/
theorem ae_tendstoUniformlyOn_saaObjective {Θ X Ω : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure X} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → X → ℝ} {g : X → ℝ} (hF : IsCaratheodoryFamilyOn P U F) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {μ : Measure Ω} {X_seq : ℕ → Ω → X}
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ saaObjective (fun i : Fin N ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U := by
  filter_upwards [hF.ae_tendstoUniformlyOn_range_avg_of_isCompact hU hg hdom hX hmap hindep]
    with ω hω
  have h1 : (fun (N : ℕ) (u : Θ) ↦ saaObjective (fun i : Fin N ↦ X_seq i ω) F u) =
      fun (N : ℕ) (u : Θ) ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F u (X_seq i ω) := by
    ext N u; rw [saaObjective_apply, Fin.sum_univ_eq_sum_range (fun i ↦ F u (X_seq i ω))]
  rwa [h1, funext (expectedObjective_apply P F)]

private lemma ae_tendsto_fin_avg_of_integrable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure α} {μ : Measure Ω} {X_seq : ℕ → Ω → α}
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) {g : α → ℝ} (hg : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, g (X_seq i ω))
      atTop (𝓝 (∫ a, g a ∂P)) := by
  filter_upwards [ae_tendsto_empiricalExpectation_sub_integral_zero hX hmap hindep hg] with ω hω
  have hlim : Tendsto
      (fun n : ℕ ↦ empiricalExpectation (fun k : Fin (n + 1) ↦ X_seq k ω) g)
      atTop (𝓝 (∫ a, g a ∂P)) := by simpa using hω.add_const (∫ a, g a ∂P)
  rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := hlim ε hε
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  have hpred : N₀ ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N₀) hN)
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))
  have hstep := hN₀ (N - 1) hpred
  rwa [empiricalExpectation_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ g (X_seq i ω)), hsucc,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ g (X_seq i ω))] at hstep

private lemma abs_saaObjective_sub_smoothedSampleObjective_le {Θ E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {μ_s : Measure E} [IsProbabilityMeasure μ_s]
    {U : Set Θ} {F : Θ → E → ℝ} {w : ℝ → ℝ} (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖) μ_s) {N : ℕ} (hN : 0 < N) (ξ : Fin N → E) {u : Θ}
    (hu : u ∈ U) :
    |saaObjective ξ F u - smoothedSampleObjective μ_s ξ F u| ≤ ∫ z, w ‖z‖ ∂μ_s := by
  have hFu_meas : Measurable (F u) :=
    (continuous_of_norm_modulus (fun _ ↦ hw_lim) (hw_bound u hu)).measurable
  have hterm : ∀ i : Fin N, |F u (ξ i) - ∫ z, F u (ξ i + z) ∂μ_s| ≤ ∫ z, w ‖z‖ ∂μ_s := fun i ↦ by
    have hint_shift := integrable_shift_of_modulus hFu_meas (hw_bound u hu (ξ i)) hw_int
    have hconst_eq : F u (ξ i) = ∫ _z, F u (ξ i) ∂μ_s := by simp
    have hdiff_meas : Measurable fun z : E ↦ F u (ξ i) - F u (ξ i + z) :=
      measurable_const.sub (hFu_meas.comp (continuous_const.add continuous_id).measurable)
    have hint_norm : Integrable (fun z ↦ ‖F u (ξ i) - F u (ξ i + z)‖) μ_s :=
      hw_int.mono' hdiff_meas.norm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_sub_comm]
        exact hw_bound u hu (ξ i) z)
    rw [hconst_eq, ← integral_sub (integrable_const _) hint_shift, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hint_norm hw_int fun z ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hw_bound u hu (ξ i) z)
  rw [saaObjective_apply, smoothedSampleObjective_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

section MeasureSmoothedUniformSLLN
variable {Θ E Ω : Type*} [PseudoMetricSpace Θ] [MeasurableSpace E] [NormedAddCommGroup E]
  [BorelSpace E] [MeasurableSpace Ω] {ν : ℕ → Measure E} {P : Measure E} {U : Set Θ}
  {F : Θ → E → ℝ} {g : E → ℝ} {w : ℝ → ℝ} {μ : Measure Ω} {X_seq : ℕ → Ω → E}
/-- **Uniform Strong Law for Measure-Smoothed Sample Objectives** (normed Borel space form). -/
theorem ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus
    (hprob : ∀ N, IsProbabilityMeasure (ν N)) (hU : IsCompact U)
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : ∀ᶠ N in atTop, Integrable (fun z ↦ w ‖z‖) (ν N))
    (hw_tendsto : Tendsto (fun N ↦ ∫ z, w ‖z‖ ∂ν N) atTop (𝓝 0))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ smoothedSampleObjective (ν N) (fun i : Fin N ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U := by
  have hcar := isCaratheodoryFamilyOn_of_uniformModulus P hw_lim hw_bound hcont
  filter_upwards [ae_tendstoUniformlyOn_saaObjective hU hcar hg hdom hX hmap hindep] with ω hω
  rw [Metric.tendstoUniformlyOn_iff] at hω ⊢; intro ε hε
  filter_upwards [hω (ε / 2) (half_pos hε), hw_int,
    (tendsto_order.mp hw_tendsto).2 (ε / 2) (half_pos hε), eventually_gt_atTop 0]
    with N hN_saa hN_int hN_w hN_pos u hu
  have : IsProbabilityMeasure (ν N) := hprob N
  have hbias := abs_saaObjective_sub_smoothedSampleObjective_le hw_lim hw_bound hN_int hN_pos
    (fun i : Fin N ↦ X_seq i ω) hu
  have hsaa := hN_saa u hu; rw [Real.dist_eq] at hsaa ⊢
  exact (abs_sub_le _ (saaObjective (fun i : Fin N ↦ X_seq i ω) F u) _).trans_lt
    ((add_lt_add hsaa (hbias.trans_lt hN_w)).trans_eq (add_halves ε))
/-- Supremum-discrepancy form of
`ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus`. -/
theorem ae_tendsto_sSup_smoothedSampleObjective_of_uniformModulus
    (hprob : ∀ N, IsProbabilityMeasure (ν N)) (hU : IsCompact U)
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : ∀ᶠ N in atTop, Integrable (fun z ↦ w ‖z‖) (ν N))
    (hw_tendsto : Tendsto (fun N ↦ ∫ z, w ‖z‖ ∂ν N) atTop (𝓝 0))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ sSup ((fun u ↦ |expectedObjective P F u -
      smoothedSampleObjective (ν N) (fun i : Fin N ↦ X_seq i ω) F u|) '' U)) atTop (𝓝 0) := by
  filter_upwards [ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus hprob hU hw_lim
    hw_bound hw_int hw_tendsto hcont hg hdom hX hmap hindep] with _ hω
  exact tendsto_sSup_abs_sub_of_tendstoUniformlyOn hω
end MeasureSmoothedUniformSLLN

section EuclideanUniformSLLN
variable {Θ Ω : Type*} {m : ℕ} [PseudoMetricSpace Θ] [MeasurableSpace Ω]
  {P : Measure (EuclideanSpace ℝ (Fin m))} {K : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set Θ}
  {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {μ : Measure Ω}
  {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
/-- **Uniform Consistency for Proper Approximate Convolution Identities**: under
`IsProperApproxConvIdentity ν` and `HasUniformAdaptedModulus ν U F (fun _ ↦ w)`,
`smoothedSampleObjective (ν N)` converges uniformly on compact $U$ to `expectedObjective P F`
$\mu$-almost surely. -/
theorem ae_tendstoUniformlyOn_smoothedSampleObjective_of_isProperApproxConvIdentity
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))} (hν : IsProperApproxConvIdentity ν)
    (hU : IsCompact U) {w : ℝ → ℝ} (hc1 : HasUniformAdaptedModulus ν U F (fun _ ↦ w))
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ smoothedSampleObjective (ν N) (fun i : Fin N ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U := by
  rcases hasUniformAdaptedModulus_iff.mp hc1 with ⟨_, hw_lim, _, hw_bound, hw_adapt⟩
  exact ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus
    (isProperApproxConvIdentity_iff.mp hν).1 hU (hw_lim 0) hw_bound (hw_adapt 0).1 (hw_adapt 0).2
    hcont hg hdom hX hmap hindep
/-- Supremum-discrepancy form under `IsProperApproxConvIdentity ν`. -/
theorem ae_tendsto_sSup_smoothedSampleObjective_of_isProperApproxConvIdentity
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))} (hν : IsProperApproxConvIdentity ν)
    (hU : IsCompact U) {w : ℝ → ℝ} (hc1 : HasUniformAdaptedModulus ν U F (fun _ ↦ w))
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ sSup ((fun u ↦ |expectedObjective P F u -
      smoothedSampleObjective (ν N) (fun i : Fin N ↦ X_seq i ω) F u|) '' U)) atTop (𝓝 0) := by
  filter_upwards [ae_tendstoUniformlyOn_smoothedSampleObjective_of_isProperApproxConvIdentity hν hU
    hc1 hg hdom hcont hX hmap hindep] with _ hω
  exact tendsto_sSup_abs_sub_of_tendstoUniformlyOn hω

/-- **Generalized Uniform Strong Law for Kernel-Smoothed Objectives under $x$-Dependent Moduli**:
if $K \ge 0$ is a normalized Lebesgue density ($\int_{\mathbb{R}^m} K = 1$),
`HasUniformKernelModulus P K h₀ U F ω` holds with jointly measurable $\omega$, and $h_N \to 0$,
then `kernelSampleObjective K (h N)` converges uniformly on compact $U$ to `expectedObjective P F`
$\mu$-almost surely. -/
theorem ae_tendstoUniformlyOn_kernelSampleObjective_of_density_modulus
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume) (hK_one : ∫ z, K z ∂volume = 1)
    {h₀ : ℝ} (hU : IsCompact U) {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hmod : HasUniformKernelModulus P K h₀ U F ω) (hω_meas : Measurable (Function.uncurry ω))
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω₀ ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω₀) F u)
      (expectedObjective P F) atTop U := by
  have hω_zero := hmod.zero_eq_zero
  have hcar := hmod.isCaratheodoryFamilyOn hcont
  rcases hasUniformKernelModulus_iff.mp hmod with
    ⟨hh₀, hω_nonneg, hω_lim, hω_mono, hF_bound, hω_vol, hω_P⟩
  let δ : ℕ → ℝ := fun k ↦ h₀ / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos hh₀ (by positivity)
  have hδ_le : ∀ k, δ k ≤ h₀ := fun k ↦ div_le_self hh₀.le (by linarith)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let Ψ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦ ∫ z, ω x (δ k * ‖z‖) * K z ∂volume
  have hω_vol_scale : ∀ c : ℝ, 0 ≤ c → c ≤ h₀ →
      ∀ x, Integrable (fun z ↦ ω x (c * ‖z‖) * K z) volume := fun c hc0 hch₀ x ↦
    integrable_modulus_scale_mul_kernel hK_nonneg hK_int.aestronglyMeasurable hh₀.le hc0 hch₀
      (hω_nonneg x) (hω_mono x) (hω_vol x)
  have hΨ_meas : ∀ k, Measurable (Ψ k) := fun k ↦ by
    let K₀ := hK_int.aestronglyMeasurable.mk K
    have hprod : Measurable
        fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          ω p.1 (δ k * ‖p.2‖) * K₀ p.2 :=
      (hω_meas.comp (measurable_fst.prodMk
        (measurable_const.mul (continuous_norm.measurable.comp measurable_snd)))).mul
        (hK_int.aestronglyMeasurable.measurable_mk.comp measurable_snd)
    have heq : Ψ k = fun x ↦ ∫ z, ω x (δ k * ‖z‖) * K₀ z ∂volume := funext fun x ↦
      integral_congr_ae (hK_int.aestronglyMeasurable.ae_eq_mk.mono fun z hz ↦
        congrArg (ω x (δ k * ‖z‖) * ·) hz)
    exact heq ▸ hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hΨ_nonneg : ∀ k x, 0 ≤ Ψ k x := fun k x ↦ integral_nonneg fun z ↦
    mul_nonneg (hω_nonneg x _ (mul_nonneg (hδ_pos k).le (norm_nonneg z))) (hK_nonneg z)
  have hΨ_le_h₀ : ∀ k x, Ψ k x ≤ ∫ z, ω x (h₀ * ‖z‖) * K z ∂volume := fun k x ↦
    integral_mono (hω_vol_scale (δ k) (hδ_pos k).le (hδ_le k) x) (hω_vol x) fun z ↦
      mul_le_mul_of_nonneg_right (hω_mono x (mul_nonneg (hδ_pos k).le (norm_nonneg z))
        (mul_nonneg hh₀.le (norm_nonneg z))
        (mul_le_mul_of_nonneg_right (hδ_le k) (norm_nonneg z))) (hK_nonneg z)
  have hΨ_int : ∀ k, Integrable (Ψ k) P := fun k ↦
    hω_P.mono' (hΨ_meas k).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_nonneg k x)]; exact hΨ_le_h₀ k x)
  have hΨ_pt_zero : ∀ x, Tendsto (fun k ↦ Ψ k x) atTop (𝓝 0) := fun x ↦ by
    rw [show (0 : ℝ) = ∫ _z : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂volume by simp]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ω x (h₀ * ‖z‖) * K z)
      (fun k ↦ (hω_vol_scale (δ k) (hδ_pos k).le (hδ_le k) x).aestronglyMeasurable) (hω_vol x)
      (fun k ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · have h1 : 0 ≤ δ k * ‖z‖ := mul_nonneg (hδ_pos k).le (norm_nonneg z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nonneg x _ h1), abs_of_nonneg (hK_nonneg z)]
      exact mul_le_mul_of_nonneg_right (hω_mono x h1 (mul_nonneg hh₀.le (norm_nonneg z))
        (mul_le_mul_of_nonneg_right (hδ_le k) (norm_nonneg z))) (hK_nonneg z)
    · have hlim_x := tendsto_nhdsWithin_Ici_zero_of_zero_eq_zero (hω_zero x) (hω_lim x)
      have hmul_tend : Tendsto (fun k ↦ δ k * ‖z‖) atTop (𝓝 0) := by
        simpa using hδ_tend.mul_const ‖z‖
      have hmem : ∀ᶠ k in atTop, δ k * ‖z‖ ∈ Ici (0 : ℝ) :=
        Eventually.of_forall fun k ↦ mul_nonneg (hδ_pos k).le (norm_nonneg z)
      simpa using (hlim_x.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul_tend hmem)).mul_const (K z)
  have hΨ_int_zero : Tendsto (fun k ↦ ∫ x, Ψ k x ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂P by simp]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ ∫ z, ω x (h₀ * ‖z‖) * K z ∂volume)
      (fun k ↦ (hΨ_int k).aestronglyMeasurable) hω_P
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_nonneg k x)]; exact hΨ_le_h₀ k x)
      (ae_of_all _ hΨ_pt_zero)
  have hae_Ψ : ∀ᵐ ω₀ ∂μ, ∀ k : ℕ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Ψ k (X_seq i ω₀))
        atTop (𝓝 (∫ x, Ψ k x ∂P)) :=
    ae_all_iff.mpr fun k ↦ ae_tendsto_fin_avg_of_integrable hX hmap hindep (hΨ_int k)
  filter_upwards [ae_tendstoUniformlyOn_saaObjective hU hcar hg hdom hX hmap hindep, hae_Ψ]
    with ω₀ hω₀_saa hω₀_Ψ
  rw [Metric.tendstoUniformlyOn_iff] at hω₀_saa ⊢; intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hΨ_int_zero).2 (ε / 3) (by positivity)).exists
  have hh_abs : Tendsto (fun N ↦ |h N|) atTop (𝓝 0) := by simpa using hh.abs
  filter_upwards [hω₀_saa (ε / 2) (half_pos hε), hh_abs.eventually (Iic_mem_nhds (hδ_pos k)),
    (tendsto_order.mp (hω₀_Ψ k)).2 (ε / 2) (by linarith)] with N hN_saa hN_h hN_Ψ u hu
  have hFu_meas := (hmod.isKernelIntegrableModulus hu).measurable
  have hterm : ∀ i : Fin N,
      |F u (X_seq i ω₀) - ∫ z, F u (X_seq i ω₀ + h N • z) * K z ∂volume| ≤ Ψ k (X_seq i ω₀) :=
    fun i ↦ by
      let x := X_seq i ω₀
      have hint_shift := integrable_kernel_shift_of_modulus hK_nonneg hK_int hFu_meas
        (hF_bound u hu x) (hω_vol_scale |h N| (abs_nonneg _) (hN_h.trans (hδ_le k)) x)
      have hint_const : Integrable (fun z ↦ F u x * K z) volume := hK_int.const_mul (F u x)
      have hconst_eq : F u x = ∫ z, F u x * K z ∂volume := by
        rw [integral_const_mul, hK_one, mul_one]
      have hle_int : ∫ z, ‖F u x * K z - F u (x + h N • z) * K z‖ ∂volume ≤ Ψ k x := by
        refine integral_mono (hint_const.sub hint_shift).norm
          (hω_vol_scale (δ k) (hδ_pos k).le (hδ_le k) x) fun z ↦ ?_
        rw [Real.norm_eq_abs, show F u x * K z - F u (x + h N • z) * K z =
          (F u x - F u (x + h N • z)) * K z by ring, abs_mul, abs_of_nonneg (hK_nonneg z),
          abs_sub_comm]
        have hb := hF_bound u hu x (h N • z); rw [norm_smul, Real.norm_eq_abs] at hb
        exact mul_le_mul_of_nonneg_right (hb.trans (hω_mono x
          (mul_nonneg (abs_nonneg _) (norm_nonneg z)) (mul_nonneg (hδ_pos k).le (norm_nonneg z))
          (mul_le_mul_of_nonneg_right hN_h (norm_nonneg z)))) (hK_nonneg z)
      rw [hconst_eq, ← integral_sub hint_const hint_shift, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans hle_int
  have hbias : |saaObjective (fun i : Fin N ↦ X_seq i ω₀) F u -
      kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω₀) F u| ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, Ψ k (X_seq i ω₀) := by
    rw [saaObjective_apply, kernelSampleObjective_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)) (by positivity)
  have hsaa := hN_saa u hu; rw [Real.dist_eq] at hsaa ⊢
  exact (abs_sub_le _ (saaObjective (fun i : Fin N ↦ X_seq i ω₀) F u) _).trans_lt
    ((add_lt_add hsaa (hbias.trans_lt hN_Ψ)).trans_eq (add_halves ε))
/-- `IsSymmetricDensityKernel` specialization of
`ae_tendstoUniformlyOn_kernelSampleObjective_of_density_modulus`. -/
theorem ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus
    (hK : IsSymmetricDensityKernel K) {h₀ : ℝ} (hU : IsCompact U)
    {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} (hmod : HasUniformKernelModulus P K h₀ U F ω)
    (hω_meas : Measurable (Function.uncurry ω)) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω₀ ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω₀) F u)
      (expectedObjective P F) atTop U :=
  ae_tendstoUniformlyOn_kernelSampleObjective_of_density_modulus hK.nonneg hK.integrable
    hK.integral_eq_one hU hmod hω_meas hg hdom hcont hh hX hmap hindep
/-- Supremum-discrepancy form of
`ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus`. -/
theorem ae_tendsto_sSup_kernelSampleObjective_of_hasUniformKernelModulus
    (hK : IsSymmetricDensityKernel K) {h₀ : ℝ} (hU : IsCompact U)
    {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} (hmod : HasUniformKernelModulus P K h₀ U F ω)
    (hω_meas : Measurable (Function.uncurry ω)) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω₀ ∂μ, Tendsto (fun N ↦ sSup ((fun u ↦ |expectedObjective P F u -
      kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω₀) F u|) '' U)) atTop (𝓝 0) := by
  filter_upwards [ae_tendstoUniformlyOn_kernelSampleObjective_of_hasUniformKernelModulus hK hU hmod
    hω_meas hg hdom hcont hh hX hmap hindep] with _ hω₀
  exact tendsto_sSup_abs_sub_of_tendstoUniformlyOn hω₀

private lemma integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 2) : Integrable (fun z ↦ ‖z‖ ^ α * K z) volume := by
  have hK2_iff := hasPosFiniteSecondMoment_iff.mp hK2
  have hint_sq : Integrable (fun z ↦ ‖z‖ ^ 2 * K z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2 * K z) =
        fun z ↦ ∑ j : Fin m, (z.ofLp j) ^ 2 * K z := by
      ext z
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    exact heq ▸ integrable_finsetSum Finset.univ fun j _ ↦ (hK2_iff j).1
  refine (hK.integrable.add hint_sq).mono'
    ((continuous_norm.measurable.pow_const α).aestronglyMeasurable.mul
      hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) α),
    abs_of_nonneg (hK.nonneg z)]
  dsimp only [Pi.add_apply]
  have h1 : K z + ‖z‖ ^ 2 * K z = (1 + ‖z‖ ^ 2) * K z := by ring
  rw [h1]; refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z)
  by_cases hz : ‖z‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg z) hz hα.1).trans
      (le_add_of_nonneg_right (sq_nonneg ‖z‖))
  · push Not at hz
    exact ((Real.rpow_le_rpow_of_exponent_le hz.le hα.2).trans_eq (Real.rpow_two ‖z‖)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Under `IsSymmetricDensityKernel K` and `HasPosFiniteSecondMoment K`, any $\alpha$-Hölder
function ($\alpha \in (0, 2]$) admits the kernel-integrable modulus $L \max(0, t)^\alpha$. -/
theorem isKernelIntegrableModulus_of_holder_hasPosFiniteSecondMoment
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K) {h₀ : ℝ} (hh₀ : 0 < h₀)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {L α : ℝ} (hL : 0 ≤ L) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hholder : ∀ x z, |f (x + z) - f x| ≤ L * ‖z‖ ^ α) :
    IsKernelIntegrableModulus K h₀ f (fun _ t ↦ L * (max 0 t) ^ α) := by
  have hunif : HasUniformKernelModulus (0 : Measure (EuclideanSpace ℝ (Fin m))) K h₀ {()}
      (fun _ x ↦ f x) (fun _ t ↦ L * (max 0 t) ^ α) :=
    hasUniformKernelModulus_of_holder hh₀ (fun _ ↦ hL) (integrable_const L) hα0
      (fun _ _ x z ↦ hholder x z)
      (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2 ⟨hα0.le, hα2⟩)
  exact hunif.isKernelIntegrableModulus (mem_singleton ())

/-- Dominated-convergence vanishing $\int_{\mathbb{R}^m} w(|h_N|\,‖z‖) K(z)\,dz \to 0$ as
$h_N \to 0$ for an $x$-independent $K$-integrable nondecreasing modulus $w$. -/
theorem tendsto_integral_modulus_mul_kernel_zero (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEStronglyMeasurable K volume) {w : ℝ → ℝ} (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hw_mono : MonotoneOn w (Ici 0)) (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ z, w (|h N| * ‖z‖) * K z ∂volume) atTop (𝓝 0) := by
  have hmod0 : IsKernelIntegrableModulus K 1 (fun _ ↦ (0 : ℝ)) (fun _ t ↦ w t) :=
    isKernelIntegrableModulus_iff.mpr ⟨zero_lt_one, fun _ t ht ↦ hw_nonneg t ht, fun _ ↦ hw_lim,
      fun _ ↦ hw_mono, fun _ z ↦ by simpa using hw_nonneg ‖z‖ (norm_nonneg z),
      fun _ ↦ by simpa using hw_int⟩
  have hadapt := ((isMeasureAdaptedModulus_iff.mp
    (hmod0.isMeasureAdaptedModulus_rescaledKernelMeasure hK_nonneg hK_meas hh)).2.2.2.2 0).2
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ w ‖z‖ := by
    simpa using measurable_modulus_scale_norm (E := EuclideanSpace ℝ (Fin m)) hw_mono zero_le_one
  have heq : (fun N ↦ ∫ z, w ‖z‖ ∂rescaledKernelMeasure K (h N)) =
      fun N ↦ ∫ z, w (|h N| * ‖z‖) * K z ∂volume := funext fun N ↦ by
    rw [integral_rescaledKernelMeasure hK_nonneg hK_meas.aemeasurable (h N)
      hm1.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [norm_smul])
  rwa [heq] at hadapt

/-- **Uniform Consistency for Kernel-Smoothed Objectives under Uniform $K$-Integrable Moduli**:
given `IsSymmetricDensityKernel K`, $h_N \to 0$, compact $U$, parameter-continuous $F$, integrable
envelope $g$, and an $x$-independent $K$-integrable nondecreasing modulus $w$,
`kernelSampleObjective K (h N)` converges uniformly on $U$ to `expectedObjective P F` $\mu$-a.s. -/
theorem ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus
    (hK : IsSymmetricDensityKernel K) (hU : IsCompact U) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t) (hw_mono : MonotoneOn w (Ici 0))
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (u : Θ) ↦ kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U := by
  have hν := isProperApproxConvIdentity_rescaledKernelMeasure hK.nonneg
    hK.integrable.aestronglyMeasurable hK.integral_eq_one hh
  have hmod0 : IsKernelIntegrableModulus K 1 (fun _ ↦ (0 : ℝ)) (fun _ t ↦ w t) :=
    isKernelIntegrableModulus_iff.mpr ⟨zero_lt_one, fun _ t ht ↦ hw_nonneg t ht, fun _ ↦ hw_lim,
      fun _ ↦ hw_mono, fun _ z ↦ by simpa using hw_nonneg ‖z‖ (norm_nonneg z),
      fun _ ↦ by simpa using hw_int⟩
  have hadapt0 := hmod0.isMeasureAdaptedModulus_rescaledKernelMeasure hK.nonneg
    hK.integrable.aestronglyMeasurable hh
  have hc1 : HasUniformAdaptedModulus (fun N ↦ rescaledKernelMeasure K (h N)) U F (fun _ ↦ w) :=
    hasUniformAdaptedModulus_iff.mpr ⟨fun _ t ht ↦ hw_nonneg t ht, fun _ ↦ hw_lim, fun _ ↦ hw_mono,
      hw_bound, (isMeasureAdaptedModulus_iff.mp hadapt0).2.2.2.2⟩
  filter_upwards [ae_tendstoUniformlyOn_smoothedSampleObjective_of_isProperApproxConvIdentity hν hU
    hc1 hg hdom hcont hX hmap hindep] with ω hω
  exact hω.congr (Eventually.of_forall fun N u hu ↦
    smoothedSampleObjective_rescaledKernelMeasure_eq_kernelSampleObjective hK.nonneg
      hK.integrable.aemeasurable (h N) (fun i : Fin N ↦ X_seq i ω) F u
      (continuous_of_norm_modulus (fun _ ↦ hw_lim) (hw_bound u hu)).measurable)
/-- Supremum-discrepancy form of `ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus`. -/
theorem ae_tendsto_sSup_kernelSampleObjective_of_uniformModulus
    (hK : IsSymmetricDensityKernel K) (hU : IsCompact U) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t) (hw_mono : MonotoneOn w (Ici 0))
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ sSup ((fun u ↦ |expectedObjective P F u -
      kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω) F u|) '' U)) atTop (𝓝 0) := by
  filter_upwards [ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus hK hU hw_nonneg
    hw_mono hw_lim hw_bound hw_int hg hdom hcont hh hX hmap hindep] with _ hω
  exact tendsto_sSup_abs_sub_of_tendstoUniformlyOn hω
/-- Convolution-density form of uniform kernel consistency for positive bandwidths $h_N > 0$
(carrying the $m$-dimensional Jacobian factor $h_N^{-m}$). -/
theorem ae_tendsto_sSup_inv_pow_sum_integral_of_uniformModulus
    (hK : IsSymmetricDensityKernel K) (hU : IsCompact U) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t) (hw_mono : MonotoneOn w (Ici 0))
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh_pos : ∀ N, 0 < h N) (hh : Tendsto h atTop (𝓝 0))
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ sSup ((fun u ↦ |expectedObjective P F u -
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (h N ^ m)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ω)) ∂volume|) '' U))
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_sSup_kernelSampleObjective_of_uniformModulus hK hU hw_nonneg hw_mono
    hw_lim hw_bound hw_int hg hdom hcont hh hX hmap hindep] with ω hω
  have heq : (fun N : ℕ ↦ sSup ((fun u ↦ |expectedObjective P F u -
        kernelSampleObjective K (h N) (fun i : Fin N ↦ X_seq i ω) F u|) '' U)) =
      fun N : ℕ ↦ sSup ((fun u ↦ |expectedObjective P F u -
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (h N ^ m)⁻¹ * ∫ z, F u z * K ((h N)⁻¹ • (z - X_seq i ω)) ∂volume|) '' U) := by
    ext N; congr 1; ext y; simp only [mem_image]; constructor <;>
      (rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by
        rw [kernelSampleObjective_eq_inv_pow_sum_integral K (hh_pos N)
          (fun i : Fin N ↦ X_seq i ω) F u]⟩)
  rwa [heq] at hω
end EuclideanUniformSLLN
end UniformConsistency

/-! ### 4. Deterministic Perturbation Theory, Optimal-Value / Optimal-Set Consistency & Witness -/

section OptimalValueAndSetConsistency
section DeterministicPerturbation
variable {Θ ι : Type*} [PseudoMetricSpace Θ]
/-- **Deterministic Optimal-Value Stability under Uniform Convergence** on compact $U$ (valid even
when $U = \emptyset$). -/
theorem tendsto_sInf_image_of_tendstoUniformlyOn {l : Filter ι} {U : Set Θ} {f_N : ι → Θ → ℝ}
    {f : Θ → ℝ} (hU : IsCompact U) (hf : ContinuousOn f U)
    (hunif : TendstoUniformlyOn f_N f l U) :
    Tendsto (fun n ↦ sInf (f_N n '' U)) l (𝓝 (sInf (f '' U))) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp only [image_empty]; exact tendsto_const_nhds
  · rcases (hU.image_of_continuousOn hf).bddBelow with ⟨m, hm⟩
    have hbdd_f : BddBelow (f '' U) := ⟨m, hm⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
    have hbdd_n : BddBelow (f_N n '' U) := ⟨m - ε / 2, forall_mem_image.mpr fun u hu ↦ by
      have hlt := hn u hu; rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).2, hm ⟨u, hu, rfl⟩]⟩
    have h1 : sInf (f '' U) - ε / 2 ≤ sInf (f_N n '' U) :=
      le_csInf (hUne.image (f_N n)) (forall_mem_image.mpr fun u hu ↦ by
        have hlt := hn u hu; rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2, csInf_le hbdd_f ⟨u, hu, rfl⟩])
    have h2 : sInf (f_N n '' U) - ε / 2 ≤ sInf (f '' U) :=
      le_csInf (hUne.image f) (forall_mem_image.mpr fun u hu ↦ by
        have hlt := hn u hu; rw [Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).1, csInf_le hbdd_n ⟨u, hu, rfl⟩])
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [half_lt_self hε]
/-- Upper bound `excessDist A B ≤ c` for any sets $A, B \subseteq \Theta$ and $c \ge 0$. -/
theorem excessDist_le_of_forall_infDist_le {A B : Set Θ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ A, Metric.infDist x B ≤ c) : excessDist A B ≤ c := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using hc
  · rw [excessDist_def]; exact csSup_le (hAne.image _) (forall_mem_image.mpr h)
/-- **Deterministic Optimal-Set Outer Semicontinuity under Uniform Convergence** on compact $U$:
$\mathsf{D}(\arg\min_U f_n,\, \arg\min_U f) \to 0$ (valid even when $U = \emptyset$). -/
theorem tendsto_excessDist_isMinOn_of_tendstoUniformlyOn {l : Filter ι} {U : Set Θ}
    {f_N : ι → Θ → ℝ} {f : Θ → ℝ} (hU : IsCompact U) (hf : ContinuousOn f U)
    (hunif : TendstoUniformlyOn f_N f l U) :
    Tendsto (fun n ↦ excessDist {u ∈ U | IsMinOn (f_N n) U u} {u ∈ U | IsMinOn f U u})
      l (𝓝 0) := by
  let S : Set Θ := {u ∈ U | IsMinOn f U u}
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun _ ↦ hc.trans_le (excessDist_nonneg _ _),
    fun ε hε ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp [hε]
  · obtain ⟨u_min, hu_min_U, hu_min⟩ := hU.exists_isMinOn hUne hf
    let K_ε : Set Θ := U ∩ {u | ε / 2 ≤ Metric.infDist u S}
    have hK_ε : IsCompact K_ε :=
      hU.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
    rcases K_ε.eq_empty_or_nonempty with hKemp | hKne
    · refine Eventually.of_forall fun _ ↦
        (excessDist_le_of_forall_infDist_le (half_pos hε).le fun u hu ↦ ?_).trans_lt
          (half_lt_self hε)
      by_contra hgt; push Not at hgt
      have hmem : u ∈ K_ε := ⟨hu.1, hgt.le⟩
      rwa [hKemp] at hmem
    · obtain ⟨u₁, hu₁K, hu₁_min⟩ := hK_ε.exists_isMinOn hKne (hf.mono inter_subset_left)
      have hstrict : f u_min < f u₁ := by
        by_contra hle; push Not at hle
        have hu₁S : u₁ ∈ S := ⟨hu₁K.1, fun v hv ↦ hle.trans (hu_min hv)⟩
        have hdist0 : Metric.infDist u₁ S = 0 := Metric.infDist_zero_of_mem hu₁S
        have hge : ε / 2 ≤ Metric.infDist u₁ S := hu₁K.2
        linarith [hge, hdist0, half_pos hε]
      let δ : ℝ := (f u₁ - f u_min) / 2
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ (by dsimp [δ]; linarith)] with n hn
      refine (excessDist_le_of_forall_infDist_le (half_pos hε).le fun u hu ↦ ?_).trans_lt
        (half_lt_self hε)
      by_contra hgt; push Not at hgt
      have hf_ge : f u₁ ≤ f u := hu₁_min ⟨hu.1, hgt.le⟩
      have hfn_le : f_N n u ≤ f_N n u_min := hu.2 hu_min_U
      have h1 := hn u hu.1; have h2 := hn u_min hu_min_U
      rw [Real.dist_eq] at h1 h2
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1, show 2 * δ = f u₁ - f u_min by ring]
end DeterministicPerturbation

section StochasticConsistency
variable {Θ : Type*} [PseudoMetricSpace Θ]

private lemma ae_tendsto_sInf_and_excessDist_of_unif {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {P : Measure X} {μ : Measure Ω} {U : Set Θ} (hU : IsCompact U)
    {F : Θ → X → ℝ} {g : X → ℝ} (hF : IsCaratheodoryFamilyOn P U F) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {Φ : Ω → ℕ → Θ → ℝ}
    (hunif : ∀ᵐ ω ∂μ, TendstoUniformlyOn (Φ ω) (expectedObjective P F) atTop U) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ sInf (Φ ω N '' U)) atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist {u ∈ U | IsMinOn (Φ ω N) U u} (stochOptSet P U F))
        atTop (𝓝 0) := by
  have hcont_exp := continuousOn_expectedObjective hF hg fun u hu ↦ ae_of_all _ (hdom u hu)
  filter_upwards [hunif] with ω hω
  rw [stochOptVal_def, stochOptSet_def]
  exact ⟨tendsto_sInf_image_of_tendstoUniformlyOn hU hcont_exp hω,
    tendsto_excessDist_isMinOn_of_tendstoUniformlyOn hU hcont_exp hω⟩

/-- **SAA Optimal-Value and Optimal-Set Strong Consistency**. -/
theorem ae_tendsto_saaOptVal_and_excessDist {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure X} {U : Set Θ} (hU : IsCompact U) {F : Θ → X → ℝ} {g : X → ℝ}
    (hF : IsCaratheodoryFamilyOn P U F) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {μ : Measure Ω} {X_seq : ℕ → Ω → X}
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ saaOptVal (fun i : Fin N ↦ X_seq i ω) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (saaOptSet (fun i : Fin N ↦ X_seq i ω) U F)
        (stochOptSet P U F)) atTop (𝓝 0) := by
  simp_rw [saaOptVal_def, saaOptSet_def]
  exact ae_tendsto_sInf_and_excessDist_of_unif hU hF hg hdom
    (ae_tendstoUniformlyOn_saaObjective hU hF hg hdom hX hmap hindep)
/-- **Strong Consistency of Optimal Values and Optimal Solution Sets for Measure-Smoothed
Estimators** (general normed Borel space form). -/
theorem ae_tendsto_smoothOptVal_and_excessDist_of_uniformModulus {E Ω : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [MeasurableSpace Ω]
    {ν : ℕ → Measure E} (hprob : ∀ N, IsProbabilityMeasure (ν N)) {P : Measure E} {U : Set Θ}
    (hU : IsCompact U) {F : Θ → E → ℝ} {g : E → ℝ} {w : ℝ → ℝ}
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : ∀ᶠ N in atTop, Integrable (fun z ↦ w ‖z‖) (ν N))
    (hw_tendsto : Tendsto (fun N ↦ ∫ z, w ‖z‖ ∂ν N) atTop (𝓝 0))
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) {μ : Measure Ω} {X_seq : ℕ → Ω → E}
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ smoothOptVal (ν N) (fun i : Fin N ↦ X_seq i ω) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (smoothOptSet (ν N) (fun i : Fin N ↦ X_seq i ω) U F)
        (stochOptSet P U F)) atTop (𝓝 0) := by
  simp_rw [smoothOptVal_def, smoothOptSet_def]
  exact ae_tendsto_sInf_and_excessDist_of_unif hU
    (isCaratheodoryFamilyOn_of_uniformModulus P hw_lim hw_bound hcont) hg hdom
    (ae_tendstoUniformlyOn_smoothedSampleObjective_of_uniformModulus hprob hU hw_lim hw_bound
      hw_int hw_tendsto hcont hg hdom hX hmap hindep)

section EuclideanStochasticConsistency
variable {Ω : Type*} {m : ℕ} [MeasurableSpace Ω] {P : Measure (EuclideanSpace ℝ (Fin m))}
  {K : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set Θ} {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ}
  {g : EuclideanSpace ℝ (Fin m) → ℝ} {μ : Measure Ω} {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
/-- **Strong Consistency of Optimal Values and Optimal Solution Sets for Proper Approximate
Convolution Identities** under `IsProperApproxConvIdentity ν` and `HasUniformAdaptedModulus`. -/
theorem ae_tendsto_smoothOptVal_and_excessDist_of_isProperApproxConvIdentity
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin m))} (hν : IsProperApproxConvIdentity ν)
    (hU : IsCompact U) {w : ℝ → ℝ} (hc1 : HasUniformAdaptedModulus ν U F (fun _ ↦ w))
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ smoothOptVal (ν N) (fun i : Fin N ↦ X_seq i ω) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (smoothOptSet (ν N) (fun i : Fin N ↦ X_seq i ω) U F)
        (stochOptSet P U F)) atTop (𝓝 0) := by
  rcases hasUniformAdaptedModulus_iff.mp hc1 with ⟨_, hw_lim, _, hw_bound, hw_adapt⟩
  exact ae_tendsto_smoothOptVal_and_excessDist_of_uniformModulus
    (isProperApproxConvIdentity_iff.mp hν).1 hU (hw_lim 0) hw_bound (hw_adapt 0).1 (hw_adapt 0).2
    hcont hg hdom hX hmap hindep
/-- **Strong Consistency of Kernel Optimal Values and Optimal Solution Sets** ($x$-independent
$K$-integrable modulus version). -/
theorem ae_tendsto_kernelOptVal_and_excessDist_of_uniformModulus
    (hK : IsSymmetricDensityKernel K) (hU : IsCompact U) {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t) (hw_mono : MonotoneOn w (Ici 0))
    (hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hw_bound : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ w ‖z‖)
    (hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ kernelOptVal K (h N) (fun i : Fin N ↦ X_seq i ω) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (kernelOptSet K (h N) (fun i : Fin N ↦ X_seq i ω) U F)
        (stochOptSet P U F)) atTop (𝓝 0) := by
  simp_rw [kernelOptVal_def, kernelOptSet_def]
  exact ae_tendsto_sInf_and_excessDist_of_unif hU
    (isCaratheodoryFamilyOn_of_uniformModulus P hw_lim hw_bound hcont) hg hdom
    (ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus hK hU hw_nonneg hw_mono hw_lim
      hw_bound hw_int hg hdom hcont hh hX hmap hindep)
/-- **Strong Consistency of Kernel Optimal Values and Optimal Solution Sets under
`HasUniformKernelModulus`** (general normalized nonnegative density $K$, $x$-dependent modulus). -/
theorem ae_tendsto_kernelOptVal_and_excessDist_of_density_modulus
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_int : Integrable K volume) (hK_one : ∫ z, K z ∂volume = 1)
    {h₀ : ℝ} (hU : IsCompact U) {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hmod : HasUniformKernelModulus P K h₀ U F ω) (hω_meas : Measurable (Function.uncurry ω))
    (hg : Integrable g P) (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x)
    (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hX : ∀ n, Measurable (X_seq n)) (hmap : ∀ n, μ.map (X_seq n) = P)
    (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω₀ ∂μ,
      Tendsto (fun N ↦ kernelOptVal K (h N) (fun i : Fin N ↦ X_seq i ω₀) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (kernelOptSet K (h N) (fun i : Fin N ↦ X_seq i ω₀) U F)
        (stochOptSet P U F)) atTop (𝓝 0) := by
  simp_rw [kernelOptVal_def, kernelOptSet_def]
  exact ae_tendsto_sInf_and_excessDist_of_unif hU (hmod.isCaratheodoryFamilyOn hcont) hg hdom
    (ae_tendstoUniformlyOn_kernelSampleObjective_of_density_modulus hK_nonneg hK_int hK_one hU
      hmod hω_meas hg hdom hcont hh hX hmap hindep)
/-- `IsSymmetricDensityKernel` specialization of
`ae_tendsto_kernelOptVal_and_excessDist_of_density_modulus` for $x$-dependent moduli. -/
theorem ae_tendsto_kernelOptVal_and_excessDist_of_hasUniformKernelModulus
    (hK : IsSymmetricDensityKernel K) {h₀ : ℝ} (hU : IsCompact U)
    {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} (hmod : HasUniformKernelModulus P K h₀ U F ω)
    (hω_meas : Measurable (Function.uncurry ω)) (hg : Integrable g P)
    (hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x) (hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hX : ∀ n, Measurable (X_seq n))
    (hmap : ∀ n, μ.map (X_seq n) = P) (hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j) :
    ∀ᵐ ω₀ ∂μ,
      Tendsto (fun N ↦ kernelOptVal K (h N) (fun i : Fin N ↦ X_seq i ω₀) U F)
        atTop (𝓝 (stochOptVal P U F)) ∧
      Tendsto (fun N ↦ excessDist (kernelOptSet K (h N) (fun i : Fin N ↦ X_seq i ω₀) U F)
        (stochOptSet P U F)) atTop (𝓝 0) :=
  ae_tendsto_kernelOptVal_and_excessDist_of_density_modulus hK.nonneg hK.integrable
    hK.integral_eq_one hU hmod hω_meas hg hdom hcont hh hX hmap hindep
end EuclideanStochasticConsistency
end StochasticConsistency

/-! ### 5. Active `[Nontrivial]` Non-Vacuity Witness -/

section Witness
/-- Concrete `[Nontrivial]` instantiation of kernel-smoothed uniform objective convergence and
optimal-value / optimal-set strong consistency on `EuclideanSpace ℝ (Fin 1)` over $U = [-1, 1]$ with
$K = K_{\mathrm{ball}}$, $P = \nu_{K, 1}$, canonical i.i.d. product measure $\mu = P^{\otimes
\mathbb{N}}$, bandwidths $h_N = (N + 1)^{-1}$, and non-separable loss $F(u, x) = u^2 + u x_0$,
whose population objective is $\mathbb{E}[F(u, X)] = u^2$ with $\theta = 0$ and $S = \{0\}$. -/
theorem exists_nontrivial_kernel_consistency_witness :
    let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := rescaledKernelMeasure K 1
    let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) := Measure.infinitePi (fun _ : ℕ ↦ P)
    let U : Set ℝ := Icc (-1 : ℝ) 1
    let h : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
    Nontrivial ℝ ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧
      ∃ F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
        (F '' U).Nontrivial ∧ stochOptVal P U F = 0 ∧ stochOptSet P U F = {0} ∧
        (∀ᵐ ω ∂μ, TendstoUniformlyOn
          (fun N u ↦ kernelSampleObjective K (h N) (fun i : Fin N ↦ ω i) F u)
          (expectedObjective P F) atTop U) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun N ↦
          kernelOptVal K (h N) (fun i : Fin N ↦ ω i) U F) atTop (𝓝 0) ∧
          Tendsto (fun N ↦
            excessDist (kernelOptSet K (h N) (fun i : Fin N ↦ ω i) U F) {0}) atTop (𝓝 0)) := by
  let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 1
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 1
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := rescaledKernelMeasure K 1
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_rescaledKernelMeasure hK.nonneg hK.integral_eq_one 1
  let μ : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) := Measure.infinitePi (fun _ : ℕ ↦ P)
  have hμ : IsProbabilityMeasure μ := inferInstance
  let U : Set ℝ := Icc (-1 : ℝ) 1
  let h : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
  have hh_tend : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun u x ↦ u ^ 2 + u * x.ofLp 0
  have hnt_E : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, EuclideanSpace.single 0 1, fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq; norm_num at h0⟩
  have hF_nt : (F '' U).Nontrivial :=
    ⟨F 0, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩,
     F 1, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩,
     fun heq ↦ by have h0 := congrFun heq 0; norm_num [F] at h0⟩
  let w : ℝ → ℝ := fun t ↦ max 0 t
  have hw_nonneg : ∀ t, 0 ≤ t → 0 ≤ w t := fun _ _ ↦ le_max_left 0 _
  have hw_mono : MonotoneOn w (Ici 0) := fun _ _ _ _ hab ↦ max_le_max_left 0 hab
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous w := continuous_const.max continuous_id
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [w] using hc.tendsto 0)
  have hw_bound : ∀ u ∈ U, ∀ x z : EuclideanSpace ℝ (Fin 1), |F u (x + z) - F u x| ≤ w ‖z‖ :=
    fun u hu x z ↦ by
      have hsub : F u (x + z) - F u x = u * z.ofLp 0 := by dsimp [F]; simp; ring
      have hz0 : |z.ofLp 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
      rw [hsub, abs_mul]
      exact ((mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)).trans
        (by simpa using hz0)).trans (le_max_right 0 ‖z‖)
  have hw_int : Integrable (fun z ↦ w ‖z‖ * K z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ w ‖z‖ * K z) = fun z ↦ ‖z‖ ^ (1 : ℝ) * K z := by
      ext z; simp [w]
    exact heq ▸ integrable_rpow_norm_mul_uniformBallKernel 1 zero_le_one
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + ‖x‖
  have hg_meas : Measurable g := measurable_const.add continuous_norm.measurable
  have hg_int : Integrable g P := by
    dsimp only [P]
    rw [integrable_rescaledKernelMeasure_iff hK.nonneg hK.integrable.aemeasurable 1
      hg_meas.aestronglyMeasurable]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g ((1 : ℝ) • z) * K z) =
        fun z ↦ K z + ‖z‖ ^ (1 : ℝ) * K z := by ext z; simp [g]; ring
    exact heq ▸ hK.integrable.add (integrable_rpow_norm_mul_uniformBallKernel 1 zero_le_one)
  have hdom : ∀ u ∈ U, ∀ x, |F u x| ≤ g x := fun u hu x ↦ by
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hx0 : |x.ofLp 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hmul : |u * x.ofLp 0| ≤ ‖x‖ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)).trans (by simpa using hx0)
    dsimp [F, g]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg u)]; linarith)
  have hcont : ∀ x, ContinuousOn (fun u ↦ F u x) U := fun _ ↦
    ((continuous_id.pow 2).add (continuous_id.mul continuous_const)).continuousOn
  have hexp : ∀ u : ℝ, expectedObjective P F u = u ^ 2 := fun u ↦ by
    rw [expectedObjective_apply]
    change ∫ x, F u x ∂rescaledKernelMeasure K 1 = u ^ 2
    rw [integral_rescaledKernelMeasure_of_ne_zero hK.nonneg hK.integrable.aemeasurable
      one_ne_zero (F u)]
    have hint_lin : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 * K z) volume := by
      refine (integrable_rpow_norm_mul_uniformBallKernel 1 zero_le_one).mono'
        ((PiLp.continuous_apply 2 _ 0).measurable.aestronglyMeasurable.mul
          hK.integrable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg z), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) (hK.nonneg z)
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ F u ((1 : ℝ) • z) * K z) =
        fun z ↦ u ^ 2 * K z + u * (z.ofLp 0 * K z) := by ext z; simp [F]; ring
    rw [heq, integral_add (hK.integrable.const_mul (u ^ 2)) (hint_lin.const_mul u),
      integral_const_mul, integral_const_mul, hK.integral_eq_one,
      hK.integral_coord_mul_eq_zero 0, mul_one, mul_zero, add_zero]
  have hopt_set : stochOptSet P U F = {0} := by
    ext u; rw [mem_stochOptSet_iff, mem_singleton_iff]; constructor
    · rintro ⟨_, hmin⟩
      have hle : expectedObjective P F u ≤ expectedObjective P F 0 :=
        isMinOn_iff.mp hmin 0 ⟨by norm_num, by norm_num⟩
      rw [hexp u, hexp 0] at hle; nlinarith [sq_nonneg u]
    · rintro rfl; refine ⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.mpr fun v _ ↦ ?_⟩
      rw [hexp 0, hexp v]; nlinarith [sq_nonneg v]
  have hopt_val : stochOptVal P U F = 0 := by
    have hmem0 : (0 : ℝ) ∈ stochOptSet P U F := by rw [hopt_set]; exact rfl
    rw [← expectedObjective_eq_stochOptVal_of_mem_stochOptSet hmem0, hexp 0]; ring
  let X_seq : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ ω n
  have hX : ∀ n, Measurable (X_seq n) := fun n ↦ measurable_pi_apply n
  have hmap : ∀ n, μ.map (X_seq n) = P :=
    fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq
  have hindep : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij
  have hunif := ae_tendstoUniformlyOn_kernelSampleObjective_of_uniformModulus hK isCompact_Icc
    hw_nonneg hw_mono hw_lim hw_bound hw_int hg_int hdom hcont hh_tend hX hmap hindep
  have hcons := ae_tendsto_kernelOptVal_and_excessDist_of_uniformModulus hK isCompact_Icc
    hw_nonneg hw_mono hw_lim hw_bound hw_int hg_int hdom hcont hh_tend hX hmap hindep
  rw [hopt_val, hopt_set] at hcons
  exact ⟨inferInstance, hnt_E, hK, hK2, hP, hμ, F, hF_nt, hopt_val, hopt_set, hunif, hcons⟩
end Witness
end OptimalValueAndSetConsistency
end Papers.arxiv_2103_07553
end
