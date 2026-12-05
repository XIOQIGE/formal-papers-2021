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

public import Papers.arxiv_2103_07553.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Adapted Moduli of Continuity, Symmetric Kernels, and Kernel Witnesses

Measure-adapted and kernel-integrable moduli of continuity, symmetric density kernel and second
moment properties `(k1)`–`(k2)`, fractional absolute moments, and explicit `[Nontrivial]` positive
and negative kernel witnesses from Sections 2.1 and 5 of Dentcheva and Lin, *"Bias Reduction in
Sample-Based Optimization"* (`arXiv:2103.07553v1`).

## Main declarations

* `IsMeasureAdaptedModulus`, `HasUniformAdaptedModulus`, `IsKernelIntegrableModulus`,
  `HasUniformKernelModulus`, `isMeasureAdaptedModulus_rescaledKernelMeasure`: measure-adapted and
  kernel-integrable moduli of continuity and rescaled-kernel bridges.
* `IsSymmetricDensityKernel`, `HasPosFiniteSecondMoment`, `kernelAbsMoment`: symmetric density
  kernels `(k1)`, positive finite second moments `(k2)`, and absolute moments `\bar{m}_\alpha(K)`.
* `uniformBallKernel`, `epanechnikovKernel1D`, `shiftedBoxKernel1D`, `heavyTailedSymKernel1D`:
  positive and negative separation witnesses on `EuclideanSpace ℝ (Fin m)` and
  `EuclideanSpace ℝ (Fin 1)`.

## Source correspondence

* `main.tex` (`arXiv:2103.07553v1`): lines 206–237 & 283–327
  (Definition 1, `(k1)`, `(k2)`, `\bar{m}_\alpha(K)`, `(c1k)`) and lines 643–649 & 925–980
  (uniform ball and Epanechnikov kernels).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2103_07553

/-! ### 3. Adapted & Kernel-Integrable Moduli of Continuity and Symmetric Kernels -/

section ModuliOfContinuity

variable {Θ E : Type*}

section MeasureAdapted

variable [MeasurableSpace E] [NormedAddCommGroup E]

/-- A function $\omega : E \times \mathbb{R} \to \mathbb{R}$ is a **modulus of continuity of
$g : E \to \mathbb{R}$ adapted to $\{\nu_N\}$** if $\omega \ge 0$ on $[0, \infty)$,
$\lim_{t \to 0^+} \omega(x, t) = 0$, $t \mapsto \omega(x, t)$ is nondecreasing on $[0, \infty)$,
$|g(x + z) - g(x)| \le \omega(x, ‖z‖)$, and $\int_E \omega(x, ‖z‖)\,d\nu_N(z) \to 0$ with eventual
integrability. -/
def IsMeasureAdaptedModulus (ν : ℕ → Measure E) (g : E → ℝ) (ω : E → ℝ → ℝ) : Prop :=
  (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
    (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
      Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0))

theorem isMeasureAdaptedModulus_def (ν : ℕ → Measure E) (g : E → ℝ) (ω : E → ℝ → ℝ) :
    IsMeasureAdaptedModulus ν g ω =
      ((∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
        (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
          Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0))) := rfl

@[simp, grind =]
theorem isMeasureAdaptedModulus_iff {ν : ℕ → Measure E} {g : E → ℝ} {ω : E → ℝ → ℝ} :
    IsMeasureAdaptedModulus ν g ω ↔
      (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
        (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
          Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0)) := Iff.rfl

/-- Uniform adapted modulus condition for a parametrized objective $F : \Theta \times E \to
\mathbb{R}$ over a decision set $U \subseteq \Theta$. -/
def HasUniformAdaptedModulus (ν : ℕ → Measure E) (U : Set Θ) (F : Θ → E → ℝ)
    (ω : E → ℝ → ℝ) : Prop :=
  (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
    (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
      Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0))

theorem hasUniformAdaptedModulus_def (ν : ℕ → Measure E) (U : Set Θ) (F : Θ → E → ℝ)
    (ω : E → ℝ → ℝ) :
    HasUniformAdaptedModulus ν U F ω =
      ((∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
        (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
          Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0))) := rfl

@[simp, grind =]
theorem hasUniformAdaptedModulus_iff {ν : ℕ → Measure E} {U : Set Θ} {F : Θ → E → ℝ}
    {ω : E → ℝ → ℝ} :
    HasUniformAdaptedModulus ν U F ω ↔
      (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
        (∀ x, (∀ᶠ N in atTop, Integrable (fun z ↦ ω x ‖z‖) (ν N)) ∧
          Tendsto (fun N ↦ ∫ z, ω x ‖z‖ ∂ν N) atTop (𝓝 0)) := Iff.rfl

/-- Every member $F(u, \cdot)$ ($u \in U$) of a family with `HasUniformAdaptedModulus ν U F ω`
satisfies `IsMeasureAdaptedModulus ν (F u) ω`. -/
theorem HasUniformAdaptedModulus.isMeasureAdaptedModulus {ν : ℕ → Measure E} {U : Set Θ}
    {F : Θ → E → ℝ} {ω : E → ℝ → ℝ} (h : HasUniformAdaptedModulus ν U F ω) {u : Θ} (hu : u ∈ U) :
    IsMeasureAdaptedModulus ν (F u) ω := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 u hu, h.2.2.2.2⟩

end MeasureAdapted

section KernelModulusAndMoments

variable {m : ℕ}

/-- Kernel-integrable modulus of continuity of $g : \mathbb{R}^m \to \mathbb{R}$ at scale $h_0 > 0$:
$\int_{\mathbb{R}^m} \omega(x, h_0 ‖z‖) K(z)\,dz < \infty$ for every $x \in \mathbb{R}^m$. -/
def IsKernelIntegrableModulus (K : EuclideanSpace ℝ (Fin m) → ℝ) (h₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) : Prop :=
  0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
    (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume)

theorem isKernelIntegrableModulus_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (h₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) :
    IsKernelIntegrableModulus K h₀ g ω =
      (0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
        (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume)) := rfl

@[simp, grind =]
theorem isKernelIntegrableModulus_iff {K : EuclideanSpace ℝ (Fin m) → ℝ} {h₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} :
    IsKernelIntegrableModulus K h₀ g ω ↔
      0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ x z, |g (x + z) - g x| ≤ ω x ‖z‖) ∧
        (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume) := Iff.rfl

/-- Condition `(c1k)` of Dentcheva–Lin: uniform kernel-integrable modulus of continuity of
$F$ over $U$ at scale $h_0 > 0$ with $\mathbb{E}[\int \omega(X, h_0 ‖z‖) K(z)\,dz] < \infty$. -/
def HasUniformKernelModulus (P : Measure (EuclideanSpace ℝ (Fin m)))
    (K : EuclideanSpace ℝ (Fin m) → ℝ) (h₀ : ℝ) (U : Set Θ)
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) : Prop :=
  0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
    (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume) ∧
    Integrable (fun x ↦ ∫ z, ω x (h₀ * ‖z‖) * K z ∂volume) P

theorem hasUniformKernelModulus_def (P : Measure (EuclideanSpace ℝ (Fin m)))
    (K : EuclideanSpace ℝ (Fin m) → ℝ) (h₀ : ℝ) (U : Set Θ)
    (F : Θ → EuclideanSpace ℝ (Fin m) → ℝ) (ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) :
    HasUniformKernelModulus P K h₀ U F ω =
      (0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
        (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume) ∧
        Integrable (fun x ↦ ∫ z, ω x (h₀ * ‖z‖) * K z ∂volume) P) := rfl

@[simp, grind =]
theorem hasUniformKernelModulus_iff {P : Measure (EuclideanSpace ℝ (Fin m))}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {h₀ : ℝ} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} :
    HasUniformKernelModulus P K h₀ U F ω ↔
      0 < h₀ ∧ (∀ x t, 0 ≤ t → 0 ≤ ω x t) ∧ (∀ x, Tendsto (ω x) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x, MonotoneOn (ω x) (Ici 0)) ∧ (∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ω x ‖z‖) ∧
        (∀ x, Integrable (fun z ↦ ω x (h₀ * ‖z‖) * K z) volume) ∧
        Integrable (fun x ↦ ∫ z, ω x (h₀ * ‖z‖) * K z ∂volume) P := Iff.rfl

/-- Every member $F(u, \cdot)$ ($u \in U$) of a family satisfying `HasUniformKernelModulus`
satisfies `IsKernelIntegrableModulus`. -/
theorem HasUniformKernelModulus.isKernelIntegrableModulus {P : Measure (EuclideanSpace ℝ (Fin m))}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {h₀ : ℝ} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (h : HasUniformKernelModulus P K h₀ U F ω) {u : Θ} (hu : u ∈ U) :
    IsKernelIntegrableModulus K h₀ (F u) ω :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1 u hu, h.2.2.2.2.2.1⟩

/-- Dominated-convergence bridge for rescaled kernel measures: if $\omega$ is a kernel-integrable
modulus of continuity at scale $h_0 > 0$ with $\omega(x, 0) = 0$ for a nonnegative
`AEStronglyMeasurable` kernel $K$ and $0 \le h_N \to 0$, then $\omega$ is adapted to
`rescaledKernelMeasure K (h N)`. -/
theorem isMeasureAdaptedModulus_rescaledKernelMeasure
    {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : AEStronglyMeasurable K volume) {h₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hmod : IsKernelIntegrableModulus K h₀ g ω) (hω_zero : ∀ x, ω x 0 = 0)
    {h : ℕ → ℝ} (hh_nonneg : ∀ᶠ N in atTop, 0 ≤ h N) (hh_tendsto : Tendsto h atTop (𝓝 0)) :
    IsMeasureAdaptedModulus (fun N ↦ rescaledKernelMeasure K (h N)) g ω := by
  rcases hmod with ⟨hh₀, hω_nonneg, hω_lim, hω_mono, hg_bound, hint_h₀⟩
  refine ⟨hω_nonneg, hω_lim, hω_mono, hg_bound, fun x ↦ ?_⟩
  have hh_le : ∀ᶠ N in atTop, h N ≤ h₀ := hh_tendsto.eventually (Iic_mem_nhds hh₀)
  have hmeas_ωx : Measurable fun t : ℝ ↦ ω x (max 0 t) :=
    (show Monotone fun t : ℝ ↦ ω x (max 0 t) from fun a b hab ↦
      hω_mono x (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)).measurable
  have hmeas_norm_ω : ∀ c : ℝ, 0 ≤ c →
      Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ ω x (c * ‖z‖) := fun c hc ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ω x (c * ‖z‖)) =
        (fun t ↦ ω x (max 0 t)) ∘ (fun z ↦ c * ‖z‖) := by
      ext z; simp [max_eq_right (mul_nonneg hc (norm_nonneg z))]
    exact heq ▸ hmeas_ωx.comp (measurable_const.mul continuous_norm.measurable)
  have hev_int_vol : ∀ᶠ N in atTop, Integrable (fun z ↦ ω x (h N * ‖z‖) * K z) volume := by
    filter_upwards [hh_nonneg, hh_le] with N hN0 hNh₀
    refine (hint_h₀ x).mono' ((hmeas_norm_ω (h N) hN0).aestronglyMeasurable.mul hK_meas) ?_
    filter_upwards with z
    have h1 : 0 ≤ h N * ‖z‖ := mul_nonneg hN0 (norm_nonneg z)
    have h2 : 0 ≤ h₀ * ‖z‖ := mul_nonneg hh₀.le (norm_nonneg z)
    have hle_ω : ω x (h N * ‖z‖) ≤ ω x (h₀ * ‖z‖) :=
      hω_mono x h1 h2 (mul_le_mul_of_nonneg_right hNh₀ (norm_nonneg z))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nonneg x _ h1), abs_of_nonneg (hK_nonneg z)]
    exact mul_le_mul_of_nonneg_right hle_ω (hK_nonneg z)
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ ω x ‖z‖ := by
    simpa using hmeas_norm_ω 1 zero_le_one
  have hev_int_nu : ∀ᶠ N in atTop,
      Integrable (fun z ↦ ω x ‖z‖) (rescaledKernelMeasure K (h N)) := by
    filter_upwards [hh_nonneg, hev_int_vol] with N hN0 hintN
    rw [integrable_rescaledKernelMeasure_iff hK_nonneg hK_meas.aemeasurable (h N)
      hm1.aestronglyMeasurable]
    exact hintN.congr (ae_of_all _ fun z ↦ by simp [norm_smul, Real.norm_of_nonneg hN0])
  refine ⟨hev_int_nu, ?_⟩
  let h_clamp : ℕ → ℝ := fun N ↦ min h₀ (max 0 (h N))
  have hev_eq : (fun N ↦ ∫ z, ω x ‖z‖ ∂rescaledKernelMeasure K (h N)) =ᶠ[atTop]
      fun N ↦ ∫ z, ω x (h_clamp N * ‖z‖) * K z ∂volume := by
    filter_upwards [hh_nonneg, hh_le] with N hN0 hNh₀
    rw [integral_rescaledKernelMeasure hK_nonneg hK_meas.aemeasurable (h N)
      hm1.aestronglyMeasurable]
    have hcl : h_clamp N = h N := by simp [h_clamp, max_eq_right hN0, min_eq_right hNh₀]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp [norm_smul, Real.norm_of_nonneg hN0, hcl])
  rw [tendsto_congr' hev_eq]
  have hzero_int : (0 : ℝ) = ∫ _z : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂volume := by simp
  rw [hzero_int]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ω x (h₀ * ‖z‖) * K z)
    (fun N ↦ ((hmeas_norm_ω (h_clamp N)
      (le_min hh₀.le (le_max_left 0 (h N)))).aestronglyMeasurable).mul hK_meas)
    (hint_h₀ x) (fun N ↦ ?_) ?_
  · filter_upwards with z
    have hc0 : 0 ≤ h_clamp N := le_min hh₀.le (le_max_left 0 (h N))
    have h1 : 0 ≤ h_clamp N * ‖z‖ := mul_nonneg hc0 (norm_nonneg z)
    have hle_ω : ω x (h_clamp N * ‖z‖) ≤ ω x (h₀ * ‖z‖) :=
      hω_mono x h1 (mul_nonneg hh₀.le (norm_nonneg z))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg z))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nonneg x _ h1), abs_of_nonneg (hK_nonneg z)]
    exact mul_le_mul_of_nonneg_right hle_ω (hK_nonneg z)
  · filter_upwards with z
    have hm0 : Tendsto (fun N ↦ max (0 : ℝ) (h N)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hh_tendsto
    have hmin0 : Tendsto h_clamp atTop (𝓝 0) := by
      simpa [h_clamp, min_eq_right hh₀.le] using (tendsto_const_nhds (x := h₀)).min hm0
    have hclamp_tend : Tendsto (fun N ↦ h_clamp N * ‖z‖) atTop (𝓝 0) := by
      simpa using hmin0.mul_const ‖z‖
    have hlim_x : Tendsto (ω x) (𝓝[≥] 0) (𝓝 0) := by
      rw [← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
      refine ⟨hω_lim x, ?_⟩
      rw [nhdsWithin_singleton]; have hpure := tendsto_pure_nhds (ω x) (0 : ℝ)
      rwa [hω_zero x] at hpure
    have hmem : ∀ᶠ N in atTop, h_clamp N * ‖z‖ ∈ Ici (0 : ℝ) := Eventually.of_forall fun N ↦
      mul_nonneg (le_min hh₀.le (le_max_left 0 (h N))) (norm_nonneg z)
    simpa using (hlim_x.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hclamp_tend hmem)).mul_const (K z)

/-- Uniform version of `isMeasureAdaptedModulus_rescaledKernelMeasure`: if `(c1k)`
(`HasUniformKernelModulus P K h₀ U F ω`) holds with $\omega(x, 0) = 0$ and $0 \le h_N \to 0$, then
`HasUniformAdaptedModulus (fun N ↦ rescaledKernelMeasure K (h N)) U F ω` holds. -/
theorem HasUniformKernelModulus.hasUniformAdaptedModulus_rescaledKernelMeasure
    {P : Measure (EuclideanSpace ℝ (Fin m))} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : AEStronglyMeasurable K volume) {h₀ : ℝ} {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {ω : EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hmod : HasUniformKernelModulus P K h₀ U F ω) (hω_zero : ∀ x, ω x 0 = 0)
    {h : ℕ → ℝ} (hh_nonneg : ∀ᶠ N in atTop, 0 ≤ h N) (hh_tendsto : Tendsto h atTop (𝓝 0)) :
    HasUniformAdaptedModulus (fun N ↦ rescaledKernelMeasure K (h N)) U F ω := by
  rcases hmod with ⟨hh₀, hω_nonneg, hω_lim, hω_mono, hF_bound, hint_h₀, _hintP⟩
  have hzero_mod : IsKernelIntegrableModulus K h₀ (fun _ ↦ (0 : ℝ)) ω :=
    ⟨hh₀, hω_nonneg, hω_lim, hω_mono,
      fun x z ↦ by simpa using hω_nonneg x ‖z‖ (norm_nonneg z), hint_h₀⟩
  have hadapt := isMeasureAdaptedModulus_rescaledKernelMeasure hK_nonneg hK_meas hzero_mod
    hω_zero hh_nonneg hh_tendsto
  exact ⟨hω_nonneg, hω_lim, hω_mono, hF_bound, hadapt.2.2.2.2⟩

/-- Assumption `(k1)` of Dentcheva–Lin: $K : \mathbb{R}^m \to \mathbb{R}$ is a symmetric
probability density kernel, i.e., Lebesgue integrable, nonnegative everywhere, normalized
($\int_{\mathbb{R}^m} K(z)\,dz = 1$), and centrally symmetric ($K(-z) = K(z)$). -/
def IsSymmetricDensityKernel (K : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  Integrable K volume ∧ (∀ z, 0 ≤ K z) ∧ (∫ z, K z ∂volume = 1) ∧ (∀ z, K (-z) = K z)

theorem isSymmetricDensityKernel_def (K : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsSymmetricDensityKernel K =
      (Integrable K volume ∧ (∀ z, 0 ≤ K z) ∧ (∫ z, K z ∂volume = 1) ∧ (∀ z, K (-z) = K z)) := rfl

@[simp, grind =]
theorem isSymmetricDensityKernel_iff {K : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsSymmetricDensityKernel K ↔
      Integrable K volume ∧ (∀ z, 0 ≤ K z) ∧ (∫ z, K z ∂volume = 1) ∧ (∀ z, K (-z) = K z) :=
  Iff.rfl

theorem IsSymmetricDensityKernel.integrable {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) : Integrable K volume := hK.1

theorem IsSymmetricDensityKernel.nonneg {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) (z : EuclideanSpace ℝ (Fin m)) : 0 ≤ K z := hK.2.1 z

theorem IsSymmetricDensityKernel.integral_eq_one {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) : ∫ z, K z ∂volume = 1 := hK.2.2.1

theorem IsSymmetricDensityKernel.symm {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) (z : EuclideanSpace ℝ (Fin m)) : K (-z) = K z := hK.2.2.2 z

/-- The first moment of any symmetric kernel vanishes: $\int_{\mathbb{R}^m} z_j K(z)\,dz = 0$. -/
theorem IsSymmetricDensityKernel.integral_coord_mul_eq_zero {K : EuclideanSpace ℝ (Fin m) → ℝ}
    (hK : IsSymmetricDensityKernel K) (j : Fin m) : ∫ z, z.ofLp j * K z ∂volume = 0 := by
  have hneg := integral_neg_eq_self (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j * K z) volume
  have hodd : (fun z : EuclideanSpace ℝ (Fin m) ↦ (-z).ofLp j * K (-z)) =
      fun z ↦ -(z.ofLp j * K z) := by ext z; simp [hK.symm z]
  rw [hodd, integral_neg] at hneg; linarith

/-- Assumption `(k2)` of Dentcheva–Lin: for every coordinate $j$, $\int z_j^2 K(z)\,dz$ is Lebesgue
integrable and strictly positive. -/
def HasPosFiniteSecondMoment (K : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ j : Fin m, Integrable (fun z ↦ (z.ofLp j) ^ 2 * K z) volume ∧
    0 < ∫ z, (z.ofLp j) ^ 2 * K z ∂volume

theorem hasPosFiniteSecondMoment_def (K : EuclideanSpace ℝ (Fin m) → ℝ) :
    HasPosFiniteSecondMoment K =
      (∀ j : Fin m, Integrable (fun z ↦ (z.ofLp j) ^ 2 * K z) volume ∧
        0 < ∫ z, (z.ofLp j) ^ 2 * K z ∂volume) := rfl

@[simp, grind =]
theorem hasPosFiniteSecondMoment_iff {K : EuclideanSpace ℝ (Fin m) → ℝ} :
    HasPosFiniteSecondMoment K ↔
      ∀ j : Fin m, Integrable (fun z ↦ (z.ofLp j) ^ 2 * K z) volume ∧
        0 < ∫ z, (z.ofLp j) ^ 2 * K z ∂volume := Iff.rfl

/-- Absolute $\alpha$-th moment $\bar{m}_\alpha(K) = \int_{\mathbb{R}^m} ‖z‖^\alpha K(z)\,dz$. -/
def kernelAbsMoment (K : EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ) : ℝ := ∫ z, ‖z‖ ^ α * K z ∂volume

theorem kernelAbsMoment_def (K : EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ) :
    kernelAbsMoment K α = ∫ z, ‖z‖ ^ α * K z ∂volume := rfl

@[simp, grind =]
theorem kernelAbsMoment_apply (K : EuclideanSpace ℝ (Fin m) → ℝ) (α : ℝ) :
    kernelAbsMoment K α = ∫ z, ‖z‖ ^ α * K z ∂volume := rfl

/-- For $K \ge 0$, `kernelAbsMoment K α ≥ 0` for all $\alpha \in \mathbb{R}$. -/
theorem kernelAbsMoment_nonneg {K : EuclideanSpace ℝ (Fin m) → ℝ} (hK : ∀ z, 0 ≤ K z) (α : ℝ) :
    0 ≤ kernelAbsMoment K α :=
  integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α) (hK z)

/-- At $\alpha = 0$, $\bar{m}_0(K) = \int_{\mathbb{R}^m} K(z)\,dz$. -/
theorem kernelAbsMoment_zero (K : EuclideanSpace ℝ (Fin m) → ℝ) :
    kernelAbsMoment K 0 = ∫ z, K z ∂volume := by simp [kernelAbsMoment_apply]

/-- Hölder modulus specialization: if $|F(u, x + z) - F(u, x)| \le L(x) ‖z‖^\alpha$ for $u \in U$
with $\alpha > 0$, $L \ge 0$ $P$-integrable, and $z \mapsto ‖z‖^\alpha K(z)$ Lebesgue integrable,
then $\omega(x, t) = L(x) \max(0, t)^\alpha$ satisfies `HasUniformKernelModulus P K h₀ U F ω` for
every reference scale $h_0 > 0$. -/
theorem hasUniformKernelModulus_of_holder {P : Measure (EuclideanSpace ℝ (Fin m))}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀) {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin m) → ℝ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (hL_nonneg : ∀ x, 0 ≤ L x) (hL_int : Integrable L P) {α : ℝ} (hα : 0 < α)
    (hF_holder : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ L x * ‖z‖ ^ α)
    (hK_moment : Integrable (fun z ↦ ‖z‖ ^ α * K z) volume) :
    HasUniformKernelModulus P K h₀ U F (fun x t ↦ L x * (max 0 t) ^ α) := by
  have heq_z : ∀ x, (fun z : EuclideanSpace ℝ (Fin m) ↦ L x * (max 0 (h₀ * ‖z‖)) ^ α * K z) =
      fun z ↦ (L x * h₀ ^ α) * (‖z‖ ^ α * K z) := fun x ↦ by
    ext z
    rw [max_eq_right (mul_nonneg hh₀.le (norm_nonneg z)), Real.mul_rpow hh₀.le (norm_nonneg z)]
    ring
  refine ⟨hh₀, fun x t _ ↦ mul_nonneg (hL_nonneg x) (Real.rpow_nonneg (le_max_left 0 t) α),
    fun x ↦ ?_, fun x a _ b _ hab ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left 0 a) (max_le_max_left 0 hab) hα.le) (hL_nonneg x),
    fun u hu x z ↦ by simpa [max_eq_right (norm_nonneg z)] using hF_holder u hu x z,
    fun x ↦ (heq_z x) ▸ hK_moment.const_mul (L x * h₀ ^ α), ?_⟩
  · have hcont0 : Continuous fun t : ℝ ↦ L x * (max 0 t) ^ α :=
      continuous_const.mul ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hα.le)
    have ht0 : Tendsto (fun t : ℝ ↦ L x * (max 0 t) ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using hcont0.tendsto 0
    exact tendsto_nhdsWithin_of_tendsto_nhds ht0
  · have heq_int : (fun x ↦ ∫ z, L x * (max 0 (h₀ * ‖z‖)) ^ α * K z ∂volume) =
        fun x ↦ L x * (h₀ ^ α * kernelAbsMoment K α) := by
      ext x; rw [heq_z x, integral_const_mul, kernelAbsMoment_apply, mul_assoc]
    exact heq_int ▸ hL_int.mul_const (h₀ ^ α * kernelAbsMoment K α)

end KernelModulusAndMoments

end ModuliOfContinuity

/-! ### 4. Explicit `[Nontrivial]` Kernel Witnesses and Hypothesis Separation -/

section KernelWitnesses

/-- Uniform ball kernel $K_{\mathrm{ball}}(z) = \mathrm{vol}(B(0, 1))^{-1}
\mathbf{1}_{\{‖z‖ \le 1\}}(z)$ on `EuclideanSpace ℝ (Fin m)`. -/
def uniformBallKernel (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ *
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ (1 : ℝ)) z

theorem uniformBallKernel_def (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    uniformBallKernel m z =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ *
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ (1 : ℝ)) z := rfl

@[simp, grind =]
theorem uniformBallKernel_apply (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    uniformBallKernel m z =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1))⁻¹ *
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ (1 : ℝ)) z := rfl

private theorem volume_real_unitClosedBall_pos (m : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).measure_lt_top.ne

/-- Positive witness 1a: for every dimension $m \in \mathbb{N}$, `uniformBallKernel m` is a
symmetric probability density kernel (`(k1)`). -/
theorem isSymmetricDensityKernel_uniformBallKernel (m : ℕ) :
    IsSymmetricDensityKernel (uniformBallKernel m) := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).measure_lt_top
  have hvol_pos : 0 < volume.real B := volume_real_unitClosedBall_pos m
  refine ⟨((integrableOn_const hB_fin.ne).integrable_indicator hB_meas).const_mul _,
    fun z ↦ mul_nonneg (inv_nonneg.mpr hvol_pos.le)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z), ?_, ?_⟩
  · simp_rw [uniformBallKernel_apply]
    rw [integral_const_mul, integral_indicator_const 1 measurableSet_closedBall, smul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hvol_pos.ne'
  · intro z
    have hmem : (-z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) ↔
        z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by simp
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · simp [uniformBallKernel_apply, hz, hmem.mpr hz]
    · simp [uniformBallKernel_apply, hz, hmem.not.mpr hz]

/-- Positive witness 1b: for every dimension $m \in \mathbb{N}$, `uniformBallKernel m` has strictly
positive finite second coordinate moments (`(k2)`). -/
theorem hasPosFiniteSecondMoment_uniformBallKernel (m : ℕ) :
    HasPosFiniteSecondMoment (uniformBallKernel m) := by
  intro j
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall 0 1
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hvol_pos : 0 < volume.real B := volume_real_unitClosedBall_pos m
  have hcont_f : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ (z.ofLp j) ^ 2 * (volume.real B)⁻¹ :=
    ((PiLp.continuous_apply 2 _ j).pow 2).mul continuous_const
  have hint_on : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin m) ↦ (z.ofLp j) ^ 2 * (volume.real B)⁻¹) B volume :=
    hcont_f.continuousOn.integrableOn_compact hB_compact
  have heq_f : (fun z : EuclideanSpace ℝ (Fin m) ↦ (z.ofLp j) ^ 2 * uniformBallKernel m z) =
      B.indicator (fun z ↦ (z.ofLp j) ^ 2 * (volume.real B)⁻¹) := by
    ext z; by_cases hz : z ∈ B <;> simp [uniformBallKernel_apply, B, hz, mul_comm]
  refine ⟨heq_f ▸ hint_on.integrable_indicator hB_meas, ?_⟩
  let z₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 / 2 : ℝ)
  have hz₀_norm : ‖z₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin m, ‖z₀.ofLp i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp [z₀]
      · intro i _ hij; simp [z₀, hij]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hsum, Real.sqrt_sq (by norm_num)]
  let U : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball z₀ (1 / 4)
  have hU_sub_B : U ⊆ B := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 := by linarith [hz.le, hz₀_norm]
  have hcoord_lb : ∀ z ∈ U, (1 / 16 : ℝ) * (volume.real B)⁻¹ ≤
      (z.ofLp j) ^ 2 * (volume.real B)⁻¹ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hdiff : |z.ofLp j - 1 / 2| < 1 / 4 := by
      have hz₀j : z₀.ofLp j = 1 / 2 := by simp [z₀]
      simpa [Real.norm_eq_abs, hz₀j] using (PiLp.norm_apply_le (z - z₀) j).trans_lt hz
    have hzj_ge : (1 / 4 : ℝ) ≤ z.ofLp j := by linarith [(abs_lt.mp hdiff).1]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hvol_pos.le)
  have hU_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ (by norm_num)).ne'
      ((measure_mono hU_sub_B).trans_lt hB_compact.measure_lt_top).ne
  rw [heq_f, integral_indicator hB_meas]
  calc
    0 < volume.real U * ((1 / 16 : ℝ) * (volume.real B)⁻¹) := by positivity
    _ = ∫ _z in U, (1 / 16 : ℝ) * (volume.real B)⁻¹ ∂volume := by simp [smul_eq_mul]
    _ ≤ ∫ z in U, (z.ofLp j) ^ 2 * (volume.real B)⁻¹ ∂volume :=
      setIntegral_mono_on
        (integrableOn_const ((measure_mono hU_sub_B).trans_lt hB_compact.measure_lt_top).ne)
        (hint_on.mono_set hU_sub_B) measurableSet_ball hcoord_lb
    _ ≤ ∫ z in B, (z.ofLp j) ^ 2 * (volume.real B)⁻¹ ∂volume :=
      setIntegral_mono_set hint_on
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hvol_pos.le))
        hU_sub_B.eventuallySubset

/-- For every $\alpha \ge 0$, $z \mapsto ‖z‖^\alpha K_{\mathrm{ball}}(z)$ is Lebesgue integrable on
`EuclideanSpace ℝ (Fin m)`. -/
theorem integrable_rpow_norm_mul_uniformBallKernel (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun z ↦ ‖z‖ ^ α * uniformBallKernel m z) volume := by
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ α * (volume.real B)⁻¹ :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul continuous_const
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ α * uniformBallKernel m z) =
      B.indicator (fun z ↦ ‖z‖ ^ α * (volume.real B)⁻¹) := by
    ext z; by_cases hz : z ∈ B <;> simp [uniformBallKernel_apply, B, hz, mul_comm]
  exact heq ▸ (hcont.continuousOn.integrableOn_compact
    (ProperSpace.isCompact_closedBall 0 1)).integrable_indicator measurableSet_closedBall

private theorem integral_euclideanSpace_fin_one (φ : ℝ → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 1), φ (z.ofLp 0) ∂volume = ∫ t : ℝ, φ t ∂volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  simpa [e] using hmp.integral_comp' φ

private theorem integrable_euclideanSpace_fin_one_iff (φ : ℝ → ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) volume ↔
      Integrable φ volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) = φ ∘ e := rfl
  rw [hfun]
  exact hmp.integrable_comp_emb e.measurableEmbedding

/-- Univariate Epanechnikov kernel
$K_{\mathrm{Ep}}(z) = \frac{3}{4}(1 - z_0^2)\,\mathbf{1}_{[-1,1]}(z_0)$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def epanechnikovKernel1D (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if |z.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (z.ofLp 0) ^ 2) else 0

theorem epanechnikovKernel1D_def (z : EuclideanSpace ℝ (Fin 1)) :
    epanechnikovKernel1D z =
      if |z.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (z.ofLp 0) ^ 2) else 0 := rfl

@[simp, grind =]
theorem epanechnikovKernel1D_apply (z : EuclideanSpace ℝ (Fin 1)) :
    epanechnikovKernel1D z =
      if |z.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - (z.ofLp 0) ^ 2) else 0 := rfl

/-- Positive witness 2a: the univariate Epanechnikov kernel `epanechnikovKernel1D` is a symmetric
probability density kernel (`(k1)`) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isSymmetricDensityKernel_epanechnikovKernel1D :
    IsSymmetricDensityKernel epanechnikovKernel1D := by
  have heq : epanechnikovKernel1D = fun z ↦
      (Icc (-1 : ℝ) 1).indicator (fun u ↦ (3 / 4 : ℝ) * (1 - u ^ 2)) (z.ofLp 0) := by
    ext z; simp [epanechnikovKernel1D_apply, Set.indicator_apply, abs_le]
  have hc : Continuous fun u : ℝ ↦ (3 / 4 : ℝ) * (1 - u ^ 2) := by fun_prop
  refine ⟨?_, ?_, ?_, fun z ↦ by simp [epanechnikovKernel1D_apply]⟩
  · rw [heq, integrable_euclideanSpace_fin_one_iff]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  · intro z
    rw [epanechnikovKernel1D_apply]
    split_ifs with hz
    · have hsq : (z.ofLp 0) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
      linarith
    · exact le_rfl
  · rw [heq, integral_euclideanSpace_fin_one, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let F : ℝ → ℝ := fun u ↦ (3 / 4 : ℝ) * (u - u ^ 3 / 3)
    have hderiv : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((3 / 4 : ℝ) * (1 - u ^ 2)) u := fun u _ ↦ by
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (u ^ 2) u := by
        convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
      exact ((hasDerivAt_id u).sub hd3).const_mul (3 / 4 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    norm_num [F]

private theorem sq_epanechnikovKernel1D_eq_indicator :
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2 * epanechnikovKernel1D z) =
      fun z ↦ (Icc (-1 : ℝ) 1).indicator (fun u ↦ (3 / 4 : ℝ) * (u ^ 2 - u ^ 4)) (z.ofLp 0) := by
  ext z
  by_cases hz : |z.ofLp 0| ≤ 1
  · simp [epanechnikovKernel1D_apply, hz, abs_le.mp hz]; ring
  · have hnmem : z.ofLp 0 ∉ Icc (-1 : ℝ) 1 := fun h ↦ hz (abs_le.mpr h)
    simp [epanechnikovKernel1D_apply, hz, hnmem]

/-- Exact second moment $\int_{\mathbb{R}} z_0^2 K_{\mathrm{Ep}}(z)\,dz = 1 / 5$ of the univariate
Epanechnikov kernel. -/
theorem integral_sq_epanechnikovKernel1D :
    ∫ z : EuclideanSpace ℝ (Fin 1), (z.ofLp 0) ^ 2 * epanechnikovKernel1D z ∂volume = 1 / 5 := by
  have hc : Continuous fun u : ℝ ↦ (3 / 4 : ℝ) * (u ^ 2 - u ^ 4) := by fun_prop
  rw [sq_epanechnikovKernel1D_eq_indicator, integral_euclideanSpace_fin_one,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let G : ℝ → ℝ := fun u ↦ (3 / 4 : ℝ) * (u ^ 3 / 3 - u ^ 5 / 5)
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt G ((3 / 4 : ℝ) * (u ^ 2 - u ^ 4)) u := fun u _ ↦ by
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring
    have hd5 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5) (u ^ 4) u := by
      convert (hasDerivAt_pow 5 u).div_const 5 using 1; ring
    exact (hd3.sub hd5).const_mul (3 / 4 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
  norm_num [G]

/-- Positive witness 2b: `epanechnikovKernel1D` satisfies `HasPosFiniteSecondMoment` (`(k2)`). -/
theorem hasPosFiniteSecondMoment_epanechnikovKernel1D :
    HasPosFiniteSecondMoment epanechnikovKernel1D := by
  intro j; obtain rfl : j = 0 := Subsingleton.elim j 0
  have hc : Continuous fun u : ℝ ↦ (3 / 4 : ℝ) * (u ^ 2 - u ^ 4) := by fun_prop
  refine ⟨?_, by rw [integral_sq_epanechnikovKernel1D]; norm_num⟩
  rw [sq_epanechnikovKernel1D_eq_indicator, integrable_euclideanSpace_fin_one_iff]
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

/-- Asymmetric shifted box kernel $\mathbf{1}_{[0, 1]}(z_0)$ on `EuclideanSpace ℝ (Fin 1)`. -/
def shiftedBoxKernel1D (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0)

theorem shiftedBoxKernel1D_def (z : EuclideanSpace ℝ (Fin 1)) :
    shiftedBoxKernel1D z = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0) := rfl

@[simp, grind =]
theorem shiftedBoxKernel1D_apply (z : EuclideanSpace ℝ (Fin 1)) :
    shiftedBoxKernel1D z = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0) := rfl

/-- Negative witness 1: `shiftedBoxKernel1D` is integrable, nonnegative, and normalized
($\int K = 1$), yet fails `IsSymmetricDensityKernel` because $K(-1/2) \ne K(1/2)$. -/
theorem not_isSymmetricDensityKernel_shiftedBoxKernel1D :
    Integrable shiftedBoxKernel1D volume ∧ (∀ z, 0 ≤ shiftedBoxKernel1D z) ∧
      (∫ z, shiftedBoxKernel1D z ∂volume = 1) ∧ ¬ IsSymmetricDensityKernel shiftedBoxKernel1D := by
  refine ⟨?_, fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_, ?_⟩
  · change Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (z.ofLp 0)) volume
    rw [integrable_euclideanSpace_fin_one_iff]
    exact (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  · simp_rw [shiftedBoxKernel1D_apply]
    rw [integral_euclideanSpace_fin_one, integral_indicator_const 1 measurableSet_Icc,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  · intro hsym
    let z₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have heq := hsym.symm z₀
    have hz₀0 : z₀.ofLp 0 = 1 / 2 := by simp [z₀]
    have hpos : shiftedBoxKernel1D z₀ = 1 := by
      rw [shiftedBoxKernel1D_apply, hz₀0, indicator_of_mem (by norm_num)]
    have hneg : shiftedBoxKernel1D (-z₀) = 0 := by
      rw [shiftedBoxKernel1D_apply, PiLp.neg_apply, hz₀0, indicator_of_notMem (by norm_num)]
    linarith

/-- Heavy-tailed symmetric density kernel $K_{\mathrm{Cauchy}}(z) = \frac{1}{2(1 + |z_0|)^2}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def heavyTailedSymKernel1D (z : EuclideanSpace ℝ (Fin 1)) : ℝ := (2 * (1 + |z.ofLp 0|) ^ 2)⁻¹

theorem heavyTailedSymKernel1D_def (z : EuclideanSpace ℝ (Fin 1)) :
    heavyTailedSymKernel1D z = (2 * (1 + |z.ofLp 0|) ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem heavyTailedSymKernel1D_apply (z : EuclideanSpace ℝ (Fin 1)) :
    heavyTailedSymKernel1D z = (2 * (1 + |z.ofLp 0|) ^ 2)⁻¹ := rfl

/-- Negative witness 2a: `heavyTailedSymKernel1D` satisfies `IsSymmetricDensityKernel` (`(k1)`). -/
theorem isSymmetricDensityKernel_heavyTailedSymKernel1D :
    IsSymmetricDensityKernel heavyTailedSymKernel1D := by
  have hderiv_pos : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) (((1 + x) ^ 2)⁻¹) x := fun x hx ↦ by
    have h1 : 1 + x ≠ 0 := by linarith [mem_Ici.mp hx]
    have hd : HasDerivAt (fun t : ℝ ↦ -((1 + t)⁻¹)) (-(-(1 : ℝ) / (1 + x) ^ 2)) x :=
      (((hasDerivAt_id' x).const_add 1).inv h1).neg
    have hval : -(-(1 : ℝ) / (1 + x) ^ 2) = ((1 + x) ^ 2)⁻¹ := by simp [div_eq_mul_inv]
    exact hval ▸ hd
  have htend_atTop : Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).neg
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ ((1 + x) ^ 2)⁻¹) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_pos (fun _ _ ↦ by positivity) htend_atTop
  have hval_Ioi : ∫ x in Ioi (0 : ℝ), ((1 + x) ^ 2)⁻¹ ∂volume = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_pos (fun _ _ ↦ by positivity) htend_atTop]
    norm_num
  have hint_Ici_abs : IntegrableOn (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) (Ici 0) volume :=
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hint_Ioi).congr_fun
      (fun x hx ↦ by simp [abs_of_nonneg (mem_Ici.mp hx)]) measurableSet_Ici
  have hmp : MeasurePreserving (Homeomorph.neg ℝ) volume volume := Measure.measurePreserving_neg _
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
  have hint_Iic : IntegrableOn (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) (Iic 0) volume := by
    have hcomp :=
      (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_Ici_abs
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iic
  have hint_all : Integrable (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union (hint_Ioi.congr_fun (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)
  let kc : ℝ → ℝ := fun x ↦ (2 * (1 + |x|) ^ 2)⁻¹
  have hmul : kc = fun x ↦ (2 : ℝ)⁻¹ * ((1 + |x|) ^ 2)⁻¹ := by ext x; simp [kc, mul_comm]
  have hkc_eq : heavyTailedSymKernel1D = fun z ↦ kc (z.ofLp 0) := rfl
  refine ⟨?_, fun _ ↦ by rw [heavyTailedSymKernel1D_apply]; positivity, ?_,
    fun _ ↦ by simp [heavyTailedSymKernel1D_apply]⟩
  · rw [hkc_eq, integrable_euclideanSpace_fin_one_iff, hmul]
    exact hint_all.const_mul (2 : ℝ)⁻¹
  · rw [hkc_eq, integral_euclideanSpace_fin_one, hmul, integral_const_mul]
    have hsplit : ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹ ∂volume =
        (∫ x in Iic (0 : ℝ), ((1 + |x|) ^ 2)⁻¹ ∂volume) +
        (∫ x in Ioi (0 : ℝ), ((1 + |x|) ^ 2)⁻¹ ∂volume) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have h_pos_eq : ∫ x in Ioi (0 : ℝ), ((1 + |x|) ^ 2)⁻¹ ∂volume = 1 :=
      (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [abs_of_pos hx]).trans hval_Ioi
    have h_neg_eq : ∫ x in Iic (0 : ℝ), ((1 + |x|) ^ 2)⁻¹ ∂volume = 1 := by
      let g_abs : ℝ → ℝ := fun y ↦ ((1 + |y|) ^ 2)⁻¹
      have hg_even : (fun x : ℝ ↦ ((1 + |x|) ^ 2)⁻¹) = fun x ↦ g_abs (Homeomorph.neg ℝ x) := by
        ext; simp [g_abs]
      rw [← hpre, hg_even, hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        g_abs, integral_Ici_eq_integral_Ioi]
      exact h_pos_eq
    rw [hsplit, h_neg_eq, h_pos_eq]; norm_num

/-- Negative witness 2b: `heavyTailedSymKernel1D` fails `HasPosFiniteSecondMoment` (`(k2)`). -/
theorem not_hasPosFiniteSecondMoment_heavyTailedSymKernel1D :
    ¬ HasPosFiniteSecondMoment heavyTailedSymKernel1D := by
  intro hsec
  have hint_real : Integrable (fun x : ℝ ↦ x ^ 2 * (2 * (1 + |x|) ^ 2)⁻¹) volume :=
    (integrable_euclideanSpace_fin_one_iff (fun x ↦ x ^ 2 * (2 * (1 + |x|) ^ 2)⁻¹)).mp (hsec 0).1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ)) (Ici 1) volume := by
    refine hint_real.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [mem_Ici] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by linarith : 0 < x),
      le_mul_inv_iff₀ (by positivity)]; nlinarith
  have htop := (integrableOn_const_iff (C := (1 / 8 : ℝ))).mp hconst_int |>.resolve_left
    (by norm_num)
  simp at htop

end KernelWitnesses

end Papers.arxiv_2103_07553
end
