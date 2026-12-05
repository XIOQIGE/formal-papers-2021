module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09445.KineticMoments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Minimal-Entropy ($M_N$) Primal–Dual Optimality and Legendre Duality

This module formalizes under standard Lean axioms the minimal-entropy primal–dual optimization
problem of Section 2 of
`main.tex` (`arXiv:2106.09445v1`), building on
`Papers.arxiv-2106.09445.KineticMoments`.

## Main declarations

* **Reconstructed density & primal–dual functionals**:
  `Papers.arxiv_2106_09445.reconstructedDensity`,
  `Papers.arxiv_2106_09445.mbReconstructedDensity`,
  `Papers.arxiv_2106_09445.mbDualPotential`,
  `Papers.arxiv_2106_09445.mbDualObjective`,
  `Papers.arxiv_2106_09445.mbMinEntropy`,
  `Papers.arxiv_2106_09445.mbOptimalMultiplier`.
* **Primal–dual optimality & Legendre duality**:
  `Papers.arxiv_2106_09445.mbEntropy_integral_le_of_momentVec_eq`,
  `Papers.arxiv_2106_09445.mbEntropy_integral_lt_of_not_ae_eq`,
  `Papers.arxiv_2106_09445.range_gradient_mbDualPotential_eq_interior_mbRealizableSet`,
  `Papers.arxiv_2106_09445.strictConvexOn_mbMinEntropy`,
  `Papers.arxiv_2106_09445.contDiffOn_one_mbMinEntropy`,
  `Papers.arxiv_2106_09445.hasGradientAt_mbMinEntropy`,
  `Papers.arxiv_2106_09445.momentVec_mbReconstructedDensity_mbOptimalMultiplier`,
  `Papers.arxiv_2106_09445.mbOptimalMultiplier_gradient_mbDualPotential`,
  `Papers.arxiv_2106_09445.isMaxOn_mbDualObjective_mbOptimalMultiplier`,
  `Papers.arxiv_2106_09445.eq_mbOptimalMultiplier_of_isMaxOn_mbDualObjective`,
  `Papers.arxiv_2106_09445.mbMinEntropy_eq_dual`,
  `Papers.arxiv_2106_09445.mbMinEntropy_eq_integral`,
  `Papers.arxiv_2106_09445.mbMinEntropy_le_integral_of_momentVec_eq`,
  `Papers.arxiv_2106_09445.mbMinEntropy_lt_integral_of_not_ae_eq`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`, lines 241–267):
* `\label{eq_entropyOCP}`: `mbMinEntropy_eq_integral`, `mbMinEntropy_le_integral_of_momentVec_eq`,
  `mbMinEntropy_lt_integral_of_not_ae_eq`.
* `\label{eq_entropyRecosntruction}`: `reconstructedDensity`, `mbReconstructedDensity`,
  `momentVec_mbReconstructedDensity_mbOptimalMultiplier`.
* `\label{eq_entropyDualOCP}`: `mbDualPotential`, `mbDualObjective`,
  `isMaxOn_mbDualObjective_mbOptimalMultiplier`,
  `eq_mbOptimalMultiplier_of_isMaxOn_mbDualObjective`.
* `\label{eq_entropyFunctionalH}` & `\label{eq_derivH}`: `mbMinEntropy`, `mbOptimalMultiplier`,
  `strictConvexOn_mbMinEntropy`, `contDiffOn_one_mbMinEntropy`, `hasGradientAt_mbMinEntropy`,
  `mbMinEntropy_eq_dual`.

## Formalization Notes

None (Section 2 erratum at `\label{eq_momentRT_lhS}` is documented in
`Papers.arxiv_2106_09445.MinimalEntropy`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2106_09445

section PrimalDualEntropy

variable {V : Type*} {N : ℕ}

/-- General entropy reconstruction $f(\alpha, v) = \eta_*'(\langle \alpha, m(v) \rangle)$. -/
def reconstructedDensity (ηDualDeriv : ℝ → ℝ) (m : V → MomentSpace N)
    (α : MomentSpace N) (v : V) : ℝ :=
  ηDualDeriv ⟪α, m v⟫_ℝ

theorem reconstructedDensity_def (ηDualDeriv : ℝ → ℝ) (m : V → MomentSpace N) :
    reconstructedDensity ηDualDeriv m = fun α v ↦ ηDualDeriv ⟪α, m v⟫_ℝ := rfl

@[simp, grind =]
theorem reconstructedDensity_apply (ηDualDeriv : ℝ → ℝ) (m : V → MomentSpace N)
    (α : MomentSpace N) (v : V) :
    reconstructedDensity ηDualDeriv m α v = ηDualDeriv ⟪α, m v⟫_ℝ := rfl

/-- Maxwell–Boltzmann exponential closure density
$f_u(v) = \exp\langle \alpha, m(v) \rangle > 0$. -/
def mbReconstructedDensity (m : V → MomentSpace N) (α : MomentSpace N) (v : V) : ℝ :=
  reconstructedDensity mbDualDeriv m α v

theorem mbReconstructedDensity_def (m : V → MomentSpace N) :
    mbReconstructedDensity m = fun α v ↦ Real.exp ⟪α, m v⟫_ℝ := rfl

@[simp, grind =]
theorem mbReconstructedDensity_apply (m : V → MomentSpace N) (α : MomentSpace N) (v : V) :
    mbReconstructedDensity m α v = Real.exp ⟪α, m v⟫_ℝ := rfl

/-- The Maxwell–Boltzmann reconstructed density `mbReconstructedDensity m α v` is strictly
positive everywhere. -/
theorem mbReconstructedDensity_pos (m : V → MomentSpace N) (α : MomentSpace N) (v : V) :
    0 < mbReconstructedDensity m α v := Real.exp_pos _

variable [MeasurableSpace V]

/-- Dual potential $h_*(\alpha) = \langle \eta_*(\alpha \cdot m) \rangle
= \int_M \exp\langle \alpha, m(v) \rangle\,d\mu(v)$. -/
def mbDualPotential (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (α : MomentSpace N) : ℝ :=
  TauCeti.laplacePotential μ M m α

theorem mbDualPotential_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    mbDualPotential μ M m = TauCeti.laplacePotential μ M m := rfl

@[simp, grind =]
theorem mbDualPotential_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (α : MomentSpace N) :
    mbDualPotential μ M m α = ∫ v in M, Real.exp ⟪α, m v⟫_ℝ ∂μ :=
  TauCeti.laplacePotential_apply μ M m α

/-- Dual objective $\alpha \mapsto \langle \alpha, u \rangle - h_*(\alpha)$ to be maximized over
$\alpha \in \mathbb{R}^{N+1}$. -/
def mbDualObjective (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u α : MomentSpace N) : ℝ :=
  ⟪α, u⟫_ℝ - mbDualPotential μ M m α

theorem mbDualObjective_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    mbDualObjective μ M m u = fun α ↦ ⟪α, u⟫_ℝ - mbDualPotential μ M m α := rfl

@[simp, grind =]
theorem mbDualObjective_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u α : MomentSpace N) :
    mbDualObjective μ M m u α = ⟪α, u⟫_ℝ - mbDualPotential μ M m α := rfl

/-- Minimal-entropy functional $h(u) = (h_*)^*(u)$ defined as the real representative of the
Legendre–Fenchel conjugate of `mbDualPotential`. -/
def mbMinEntropy (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (MomentSpace N))
    (fun α ↦ (mbDualPotential μ M m α : EReal)) u).toReal

theorem mbMinEntropy_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    mbMinEntropy μ M m = fun u ↦
      (TauCeti.fenchelConjugate (innerₗ (MomentSpace N))
        (fun α ↦ (mbDualPotential μ M m α : EReal)) u).toReal := rfl

@[simp, grind =]
theorem mbMinEntropy_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    mbMinEntropy μ M m u =
      (TauCeti.fenchelConjugate (innerₗ (MomentSpace N))
        (fun α ↦ (mbDualPotential μ M m α : EReal)) u).toReal := rfl

/-- Optimal Lagrange multiplier $\alpha_u(u) = \nabla h(u)$ recovering the dual maximizer. -/
def mbOptimalMultiplier (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) : MomentSpace N :=
  gradient (mbMinEntropy μ M m) u

theorem mbOptimalMultiplier_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    mbOptimalMultiplier μ M m = gradient (mbMinEntropy μ M m) := rfl

@[simp, grind =]
theorem mbOptimalMultiplier_apply (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    mbOptimalMultiplier μ M m u = gradient (mbMinEntropy μ M m) u := rfl

/-- Pointwise Fenchel–Young lower bound for any admissible kinetic density $g$ sharing moments
with `mbReconstructedDensity m α`: $\int_M \eta(f_\alpha)\,d\mu \le \int_M \eta(g)\,d\mu$. -/
theorem mbEntropy_integral_le_of_momentVec_eq (μ : Measure V) (M : Set V)
    (hM_meas : MeasurableSet M) (m : V → MomentSpace N) (α : MomentSpace N) (g : V → ℝ)
    (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ)
    (hf_smul : IntegrableOn (fun v ↦ mbReconstructedDensity m α v • m v) M μ)
    (hf_ent : IntegrableOn (fun v ↦ mbEntropy (mbReconstructedDensity m α v)) M μ)
    (hmom : momentVec μ M m g = momentVec μ M m (mbReconstructedDensity m α)) :
    (∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ) ≤ ∫ v in M, mbEntropy (g v) ∂μ := by
  have hf_int_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) M μ := by
    have heq : (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) =
        fun v ↦ (innerSL ℝ α) (mbReconstructedDensity m α v • m v) := by
      ext v; simp [innerSL_apply_apply, mul_comm]
    rw [heq]
    exact (innerSL ℝ α).integrable_comp hf_smul
  have hg_int_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v) M μ := by
    have heq : (fun v ↦ ⟪α, m v⟫_ℝ * g v) = fun v ↦ (innerSL ℝ α) (g v • m v) := by
      ext v; simp [innerSL_apply_apply, mul_comm]
    rw [heq]
    exact (innerSL ℝ α).integrable_comp hg_smul
  have h1 : (∫ v in M, ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v ∂μ) =
      ∫ v in M, ⟪α, m v⟫_ℝ * g v ∂μ := by
    rw [← inner_momentVec hf_smul α, ← inner_momentVec hg_smul α, hmom]
  have hf_exp : IntegrableOn (fun v ↦ mbDual ⟪α, m v⟫_ℝ) M μ := by
    have heq : (fun v ↦ mbDual ⟪α, m v⟫_ℝ) =
        fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v -
          mbEntropy (mbReconstructedDensity m α v) := by
      ext v
      have := mbEntropy_mbDualDeriv_add_mbDual ⟪α, m v⟫_ℝ
      dsimp only [mbReconstructedDensity, reconstructedDensity]
      linarith
    rw [heq]
    exact hf_int_inn.sub hf_ent
  have hle_pt : ∀ v ∈ M, ⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ ≤ mbEntropy (g v) := fun v hv ↦ by
    have hfy := mb_fenchel_young ⟪α, m v⟫_ℝ (hg_pos v hv)
    linarith
  have hle_int : (∫ v in M, (⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ) ∂μ) ≤
      ∫ v in M, mbEntropy (g v) ∂μ := by
    refine setIntegral_mono_on (hg_int_inn.sub hf_exp) hg_ent hM_meas hle_pt
  have hid_f : (∫ v in M, (⟪α, m v⟫_ℝ * mbReconstructedDensity m α v - mbDual ⟪α, m v⟫_ℝ) ∂μ) =
      ∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ := by
    refine setIntegral_congr_fun hM_meas fun v _ ↦ ?_
    have := mbEntropy_mbDualDeriv_add_mbDual ⟪α, m v⟫_ℝ
    dsimp only [mbReconstructedDensity, reconstructedDensity]
    linarith
  rw [← hid_f, integral_sub hf_int_inn hf_exp, h1, ← integral_sub hg_int_inn hf_exp]
  exact hle_int

/-- **Strict uniqueness of minimal-entropy reconstruction**: if $g > 0$ on $M$ has the same moment
vector as $f_\alpha$ and is not $\mu$-a.e. equal to $f_\alpha$ on $M$, then
$\int_M \eta(f_\alpha)\,d\mu < \int_M \eta(g)\,d\mu$. -/
theorem mbEntropy_integral_lt_of_not_ae_eq (μ : Measure V) (M : Set V)
    (hM_meas : MeasurableSet M) (m : V → MomentSpace N) (α : MomentSpace N) (g : V → ℝ)
    (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ)
    (hf_smul : IntegrableOn (fun v ↦ mbReconstructedDensity m α v • m v) M μ)
    (hf_ent : IntegrableOn (fun v ↦ mbEntropy (mbReconstructedDensity m α v)) M μ)
    (hmom : momentVec μ M m g = momentVec μ M m (mbReconstructedDensity m α))
    (hnae : ¬ (g =ᵐ[μ.restrict M] mbReconstructedDensity m α)) :
    (∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ) < ∫ v in M, mbEntropy (g v) ∂μ := by
  have hf_int_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) M μ := by
    have heq : (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) =
        fun v ↦ (innerSL ℝ α) (mbReconstructedDensity m α v • m v) := by
      ext v; simp [innerSL_apply_apply, mul_comm]
    rw [heq]
    exact (innerSL ℝ α).integrable_comp hf_smul
  have hg_int_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v) M μ := by
    have heq : (fun v ↦ ⟪α, m v⟫_ℝ * g v) = fun v ↦ (innerSL ℝ α) (g v • m v) := by
      ext v; simp [innerSL_apply_apply, mul_comm]
    rw [heq]
    exact (innerSL ℝ α).integrable_comp hg_smul
  have h1 : (∫ v in M, ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v ∂μ) =
      ∫ v in M, ⟪α, m v⟫_ℝ * g v ∂μ := by
    rw [← inner_momentVec hf_smul α, ← inner_momentVec hg_smul α, hmom]
  have hf_exp : IntegrableOn (fun v ↦ mbDual ⟪α, m v⟫_ℝ) M μ := by
    have heq : (fun v ↦ mbDual ⟪α, m v⟫_ℝ) =
        fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v -
          mbEntropy (mbReconstructedDensity m α v) := by
      ext v
      have := mbEntropy_mbDualDeriv_add_mbDual ⟪α, m v⟫_ℝ
      dsimp only [mbReconstructedDensity, reconstructedDensity]
      linarith
    rw [heq]
    exact hf_int_inn.sub hf_ent
  let Δ : V → ℝ := fun v ↦ mbEntropy (g v) - (⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ)
  have hΔ_int : Integrable Δ (μ.restrict M) := hg_ent.sub (hg_int_inn.sub hf_exp)
  have hΔ_nn : ∀ᵐ v ∂(μ.restrict M), 0 ≤ Δ v := by
    filter_upwards [ae_restrict_mem hM_meas] with v hv
    dsimp only [Δ]
    linarith [mb_fenchel_young ⟪α, m v⟫_ℝ (hg_pos v hv)]
  have hΔ_pos_supp : 0 < (μ.restrict M) (Function.support Δ) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae0 : Δ =ᵐ[μ.restrict M] 0 :=
      (ae_iff.2 (by simpa [Function.support] using h0))
    have hae_eq : g =ᵐ[μ.restrict M] mbReconstructedDensity m α := by
      filter_upwards [ae_restrict_mem hM_meas, hae0] with v hv hΔ0
      have hfy_eq : ⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ = mbEntropy (g v) := by
        dsimp only [Δ, Pi.zero_apply] at hΔ0; linarith
      exact (mb_fenchel_young_eq_iff (hg_pos v hv)).1 hfy_eq
    exact hnae hae_eq
  have hΔ_pos : 0 < ∫ v in M, Δ v ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hΔ_nn hΔ_int).2 hΔ_pos_supp
  have hid_f : (∫ v in M, (⟪α, m v⟫_ℝ * mbReconstructedDensity m α v - mbDual ⟪α, m v⟫_ℝ) ∂μ) =
      ∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ := by
    refine setIntegral_congr_fun hM_meas fun v _ ↦ ?_
    have := mbEntropy_mbDualDeriv_add_mbDual ⟪α, m v⟫_ℝ
    dsimp only [mbReconstructedDensity, reconstructedDensity]
    linarith
  have hdiff : (∫ v in M, mbEntropy (g v) ∂μ) -
      (∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ) = ∫ v in M, Δ v ∂μ := by
    have hsub1 : (∫ v in M, mbEntropy (g v) ∂μ) -
        (∫ v in M, (⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ) ∂μ) =
        ∫ v in M, (mbEntropy (g v) - (⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ)) ∂μ :=
      (integral_sub hg_ent (hg_int_inn.sub hf_exp)).symm
    have h1' : (∫ v in M, (⟪α, m v⟫_ℝ * g v - mbDual ⟪α, m v⟫_ℝ) ∂μ) =
        ∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ := by
      rw [← hid_f, integral_sub hf_int_inn hf_exp, h1, ← integral_sub hg_int_inn hf_exp]
    rw [← h1']
    exact hsub1
  linarith

section CompactLegendreDuality

variable [TopologicalSpace V] [OpensMeasurableSpace V]

/-- On compact `M`, `v ↦ mbReconstructedDensity m α v • m v` is integrable on `M`. -/
theorem integrableOn_mbReconstructed_smul {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    IntegrableOn (fun v ↦ mbReconstructedDensity m α v • m v) M μ := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hcont : ContinuousOn (fun v ↦ mbReconstructedDensity m α v • m v) M :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm)).smul hm
  exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin

/-- On compact `M`, `v ↦ mbEntropy (mbReconstructedDensity m α v)` is integrable on `M`. -/
theorem integrableOn_mbEntropy_reconstructed {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    IntegrableOn (fun v ↦ mbEntropy (mbReconstructedDensity m α v)) M μ := by
  have hfin : μ M ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict M) univ
  have hcont : ContinuousOn (fun v ↦ mbEntropy (mbReconstructedDensity m α v)) M := by
    have heq : EqOn (fun v ↦ mbEntropy (mbReconstructedDensity m α v))
        (fun v ↦ ⟪α, m v⟫_ℝ * Real.exp ⟪α, m v⟫_ℝ - Real.exp ⟪α, m v⟫_ℝ) M := fun v _ ↦ by
      simp [mbReconstructedDensity_apply, mbEntropy_def, Real.log_exp, mul_comm]
    have hc : ContinuousOn (fun v ↦ ⟪α, m v⟫_ℝ * Real.exp ⟪α, m v⟫_ℝ - Real.exp ⟪α, m v⟫_ℝ) M :=
      ((continuousOn_const.inner hm).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))).sub
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.inner hm))
    exact hc.congr heq
  exact hcont.integrableOn_of_subset_isCompact hM hM_meas Subset.rfl hfin

/-- On compact `M`, `mbReconstructedDensity m α` is integrable on `M`. -/
theorem integrableOn_mbReconstructed {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    IntegrableOn (mbReconstructedDensity m α) M μ :=
  TauCeti.integrableOn_exp_inner μ hM hM_meas hm α

/-- The gradient of `mbDualPotential μ M m` at `α` equals the moment vector of
`mbReconstructedDensity m α`. -/
theorem gradient_mbDualPotential {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    gradient (mbDualPotential μ M m) α = momentVec μ M m (mbReconstructedDensity m α) := by
  rw [mbDualPotential_def, TauCeti.gradient_laplacePotential hM hM_meas hm α, momentVec_def]
  rfl

/-- `mbDualPotential μ M m` is infinitely differentiable (`C^∞`) on `MomentSpace N`. -/
theorem contDiff_mbDualPotential {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) :
    ContDiff ℝ (⊤ : ℕ∞) (mbDualPotential μ M m) :=
  TauCeti.contDiff_laplacePotential hM hM_meas hm

/-- `mbDualPotential μ M m` is Fréchet differentiable everywhere on `MomentSpace N`. -/
theorem differentiable_mbDualPotential {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) :
    Differentiable ℝ (mbDualPotential μ M m) :=
  TauCeti.differentiable_laplacePotential hM hM_meas hm

/-- When `μ` charges nonempty relative open subsets of `M` and `m '' M` spans `MomentSpace N`,
`mbDualPotential μ M m` is strictly convex on `MomentSpace N`. -/
theorem strictConvexOn_mbDualPotential {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    StrictConvexOn ℝ univ (mbDualPotential μ M m) :=
  TauCeti.strictConvexOn_laplacePotential hM hM_meas hm hpos hspan

/-- Every gradient value $\nabla h_*(\alpha)$ lies in the Maxwell–Boltzmann realizable set. -/
theorem gradient_mbDualPotential_mem_mbRealizableSet {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {m : V → MomentSpace N} (hm : ContinuousOn m M) (α : MomentSpace N) :
    gradient (mbDualPotential μ M m) α ∈ mbRealizableSet μ M m := by
  rw [gradient_mbDualPotential hM hM_meas hm α]
  have hmeas_f : AEStronglyMeasurable (mbReconstructedDensity m α) (μ.restrict M) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.inner hm)).aestronglyMeasurable_of_subset_isCompact
      hM hM_meas Subset.rfl
  let fmk : V → ℝ := hmeas_f.mk (mbReconstructedDensity m α)
  let g : V → ℝ := fun v ↦ if 0 < fmk v then fmk v else 1
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const hmeas_f.stronglyMeasurable_mk.measurable)
      hmeas_f.stronglyMeasurable_mk.measurable measurable_const
  have hg_pos : ∀ v ∈ M, 0 < g v := fun v _ ↦ by
    dsimp only [g]; split_ifs with h <;> linarith
  have hae : g =ᵐ[μ.restrict M] mbReconstructedDensity m α := by
    filter_upwards [hmeas_f.ae_eq_mk] with v hv
    have hfpos : 0 < fmk v := by
      have h' : fmk v = mbReconstructedDensity m α v := hv.symm
      rw [h']; exact mbReconstructedDensity_pos m α v
    dsimp only [g]
    split_ifs
    exact hv.symm
  have hg_smul_ae : (fun v ↦ g v • m v) =ᵐ[μ.restrict M]
      fun v ↦ mbReconstructedDensity m α v • m v := by
    filter_upwards [hae] with v hv; rw [hv]
  have hg_ent_ae : (fun v ↦ mbEntropy (g v)) =ᵐ[μ.restrict M]
      fun v ↦ mbEntropy (mbReconstructedDensity m α v) := by
    filter_upwards [hae] with v hv; rw [hv]
  have hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ :=
    (integrableOn_mbReconstructed_smul hM hM_meas hm α).congr_fun_ae hg_smul_ae.symm
  have hg_int : IntegrableOn g M μ :=
    (integrableOn_mbReconstructed hM hM_meas hm α).congr_fun_ae hae.symm
  have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ :=
    (integrableOn_mbEntropy_reconstructed hM hM_meas hm α).congr_fun_ae hg_ent_ae.symm
  refine ⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, ?_⟩
  simpa only [momentVec_def] using integral_congr_ae hg_smul_ae

/-- **Image of the dual gradient equals the interior of the realizable set**:
$\mathrm{range}(\nabla h_*) = \mathrm{int}(\mathcal{R})$. -/
theorem range_gradient_mbDualPotential_eq_interior_mbRealizableSet {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    range (gradient (mbDualPotential μ M m)) = interior (mbRealizableSet μ M m) := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  refine Subset.antisymm ?_ ?_
  · exact interior_maximal
      (range_subset_iff.2 (gradient_mbDualPotential_mem_mbRealizableSet (μ := μ) hM hM_meas hm))
      (hsc.isOpen_range_gradient hdiff)
  · intro u hu
    rw [hsc.range_gradient_eq_interior_effectiveDomain hdiff]
    refine interior_mono ?_ hu
    rintro w ⟨g, _, hg_pos, hg_smul, _, hg_ent, rfl⟩
    rw [mem_ofPred_eq, mbDualPotential_def, TauCeti.fenchelConjugate_apply]
    have hbd : ∀ α : MomentSpace N,
        ((innerₗ (MomentSpace N) α (momentVec μ M m g) : ℝ) -
          TauCeti.laplacePotential μ M m α : EReal) ≤
          ((∫ v in M, mbEntropy (g v) ∂μ : ℝ) : EReal) := fun α ↦ by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hg_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * g v) M μ := by
        have heq : (fun v ↦ ⟪α, m v⟫_ℝ * g v) = fun v ↦ (innerSL ℝ α) (g v • m v) := by
          ext v; simp [innerSL_apply_apply, mul_comm]
        rw [heq]
        exact (innerSL ℝ α).integrable_comp hg_smul
      have hf_exp := TauCeti.integrableOn_exp_inner μ hM hM_meas hm α
      have hle_pt : ∀ v ∈ M, ⟪α, m v⟫_ℝ * g v - Real.exp ⟪α, m v⟫_ℝ ≤ mbEntropy (g v) :=
        fun v hv ↦ by
          have hfy := mb_fenchel_young ⟪α, m v⟫_ℝ (hg_pos v hv)
          rw [mbDual_def] at hfy
          linarith
      have hle_int : (∫ v in M, (⟪α, m v⟫_ℝ * g v - Real.exp ⟪α, m v⟫_ℝ) ∂μ) ≤
          ∫ v in M, mbEntropy (g v) ∂μ :=
        setIntegral_mono_on (hg_inn.sub hf_exp) hg_ent hM_meas hle_pt
      rw [integral_sub hg_inn hf_exp, ← inner_momentVec hg_smul α] at hle_int
      simpa only [innerₗ_apply_apply, TauCeti.laplacePotential_apply] using hle_int
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (iSup_le fun α ↦ by
      simpa only [← EReal.coe_sub] using hbd α)

/-- **Strict convexity of the minimal-entropy functional** on $\mathrm{int}(\mathcal{R})$. -/
theorem strictConvexOn_mbMinEntropy {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    StrictConvexOn ℝ (interior (mbRealizableSet μ M m)) (mbMinEntropy μ M m) := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
    hM hM_meas hpos hm hspan]
  exact hsc.strictConvexOn_fenchelConjugate_toReal hdiff

/-- **Legendre gradient identity**: for every $u \in \mathrm{int}(\mathcal{R})$,
$\nabla h(u) = \alpha_u(u)$ and $h$ is $C^1$ on $\mathrm{int}(\mathcal{R})$. -/
theorem contDiffOn_one_mbMinEntropy {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) :
    ContDiffOn ℝ 1 (mbMinEntropy μ M m) (interior (mbRealizableSet μ M m)) := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
    hM hM_meas hpos hm hspan]
  exact hsc.contDiffOn_one_fenchelConjugate_toReal hdiff

/-- On $\mathrm{int}(\mathcal{R})$, the gradient of `mbMinEntropy` equals `mbOptimalMultiplier`. -/
theorem hasGradientAt_mbMinEntropy {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    HasGradientAt (mbMinEntropy μ M m) (mbOptimalMultiplier μ M m u) u := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
    hM hM_meas hpos hm hspan] at hu
  rcases hu with ⟨α₀, rfl⟩
  have hgrad := hsc.hasGradientAt_fenchelConjugate_toReal hdiff α₀
  have hgr_eq : gradient (mbMinEntropy μ M m) (gradient (mbDualPotential μ M m) α₀) = α₀ := by
    simpa only [mbMinEntropy_def, mbDualPotential_def] using hgrad.gradient
  rw [mbOptimalMultiplier_apply, hgr_eq]
  exact hgrad

/-- **Moment consistency of the optimal multiplier**:
for every $u \in \mathrm{int}(\mathcal{R})$, $\langle m \exp(\alpha_u(u) \cdot m) \rangle = u$. -/
theorem momentVec_mbReconstructedDensity_mbOptimalMultiplier {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    momentVec μ M m (mbReconstructedDensity m (mbOptimalMultiplier μ M m u)) = u := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  rw [← range_gradient_mbDualPotential_eq_interior_mbRealizableSet (μ := μ)
    hM hM_meas hpos hm hspan] at hu
  have hinv := hsc.gradient_gradient_fenchelConjugate hdiff hu
  rw [← gradient_mbDualPotential (μ := μ) hM hM_meas hm]
  simpa only [mbOptimalMultiplier_def, mbMinEntropy_def, mbDualPotential_def] using hinv

/-- **Left Legendre inversion**: $\alpha_u(\nabla h_*(\alpha)) = \alpha$ for all $\alpha$. -/
theorem mbOptimalMultiplier_gradient_mbDualPotential {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤) (α : MomentSpace N) :
    mbOptimalMultiplier μ M m (gradient (mbDualPotential μ M m) α) = α := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  exact hsc.gradient_fenchelConjugate_gradient hdiff α

/-- **Dual optimality**: for $u \in \mathrm{int}(\mathcal{R})$,
$\alpha_u(u) = \nabla h(u)$ uniquely maximizes $\alpha \mapsto \langle \alpha, u \rangle -
h_*(\alpha)$. -/
theorem isMaxOn_mbDualObjective_mbOptimalMultiplier {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    IsMaxOn (mbDualObjective μ M m u) univ (mbOptimalMultiplier μ M m u) := by
  intro α _
  have hmom :=
    momentVec_mbReconstructedDensity_mbOptimalMultiplier (μ := μ) hM hM_meas hpos hm hspan hu
  have hgrad : gradient (mbDualPotential μ M m) (mbOptimalMultiplier μ M m u) = u := by
    rw [gradient_mbDualPotential (μ := μ) hM hM_meas hm, hmom]
  have hconv := (strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan).convexOn
  have hd := differentiable_mbDualPotential (μ := μ) hM hM_meas hm (mbOptimalMultiplier μ M m u)
  have hle := _root_.ConvexOn.inner_gradient_sub_le hconv hd α
  rw [hgrad] at hle
  rw [inner_sub_right] at hle
  dsimp only [Set.mem_ofPred_eq, mbDualObjective_apply]
  have h1 := real_inner_comm u α
  have h2 := real_inner_comm u (mbOptimalMultiplier μ M m u)
  linarith

/-- Strict uniqueness of the dual maximizer on $\mathbb{R}^{N+1}$. -/
theorem eq_mbOptimalMultiplier_of_isMaxOn_mbDualObjective {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m))
    {α : MomentSpace N} (hmax : IsMaxOn (mbDualObjective μ M m u) univ α) :
    α = mbOptimalMultiplier μ M m u := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hconc : StrictConcaveOn ℝ univ (mbDualObjective μ M m u) := by
    have hlin : ConcaveOn ℝ univ (fun β : MomentSpace N ↦ ⟪β, u⟫_ℝ) :=
      ((innerₗ (MomentSpace N)).flip u).concaveOn convex_univ
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlt := hsc.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    have hln := hlin.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
    simp only [mbDualObjective_apply, smul_eq_mul] at hlt hln ⊢
    linarith
  exact hconc.eq_of_isMaxOn hmax
    (isMaxOn_mbDualObjective_mbOptimalMultiplier hM hM_meas hpos hm hspan hu)
    (mem_univ _) (mem_univ _)

/-- **Dual value identity**: for $u \in \mathrm{int}(\mathcal{R})$,
$h(u) = \langle \alpha_u(u), u \rangle - h_*(\alpha_u(u))$. -/
theorem mbMinEntropy_eq_dual {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    mbMinEntropy μ M m u =
      ⟪mbOptimalMultiplier μ M m u, u⟫_ℝ -
        mbDualPotential μ M m (mbOptimalMultiplier μ M m u) := by
  have hsc := strictConvexOn_mbDualPotential (μ := μ) hM hM_meas hpos hm hspan
  have hdiff := differentiable_mbDualPotential (μ := μ) hM hM_meas hm
  have hmom := momentVec_mbReconstructedDensity_mbOptimalMultiplier hM hM_meas hpos hm hspan hu
  have hgrad : gradient (mbDualPotential μ M m) (mbOptimalMultiplier μ M m u) = u := by
    rw [gradient_mbDualPotential (μ := μ) hM hM_meas hm, hmom]
  have hfc := (hsc.fenchelConjugate_eq_iff_gradient_eq
    (hdiff (mbOptimalMultiplier μ M m u))).2 hgrad
  rw [mbMinEntropy_apply, hfc, EReal.toReal_coe]

/-- **Primal value & attainment identity**: for
$u \in \mathrm{int}(\mathcal{R})$, $h(u) = \int_M \eta(f_u)\,d\mu$ where
$f_u = \exp(\alpha_u(u) \cdot m)$, and $f_u$ is the unique strict minimizer over all positive $g$
realizing $u$. -/
theorem mbMinEntropy_eq_integral {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m)) :
    mbMinEntropy μ M m u =
      ∫ v in M, mbEntropy (mbReconstructedDensity m (mbOptimalMultiplier μ M m u) v) ∂μ := by
  set α := mbOptimalMultiplier μ M m u
  have hmom := momentVec_mbReconstructedDensity_mbOptimalMultiplier hM hM_meas hpos hm hspan hu
  have hf_smul := integrableOn_mbReconstructed_smul (μ := μ) hM hM_meas hm α
  have hf_exp := integrableOn_mbReconstructed (μ := μ) hM hM_meas hm α
  have hf_inn : IntegrableOn (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) M μ := by
    have heq : (fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v) =
        fun v ↦ (innerSL ℝ α) (mbReconstructedDensity m α v • m v) := by
      ext v; simp [innerSL_apply_apply, mul_comm]
    rw [heq]
    exact (innerSL ℝ α).integrable_comp hf_smul
  have hid : ∫ v in M, mbEntropy (mbReconstructedDensity m α v) ∂μ =
      ⟪α, u⟫_ℝ - mbDualPotential μ M m α := by
    have hpt : (fun v ↦ mbEntropy (mbReconstructedDensity m α v)) =
        fun v ↦ ⟪α, m v⟫_ℝ * mbReconstructedDensity m α v - mbReconstructedDensity m α v := by
      ext v
      simp [mbEntropy_def, mbReconstructedDensity_apply, Real.log_exp, mul_comm]
    rw [hpt, integral_sub hf_inn hf_exp, ← inner_momentVec hf_smul α, hmom,
      mbDualPotential_apply]
    rfl
  rw [hid, mbMinEntropy_eq_dual hM hM_meas hpos hm hspan hu]

/-- Primal lower bound: for any positive density `g` realizing `u ∈ int(R)`,
`mbMinEntropy μ M m u ≤ ∫ v in M, mbEntropy (g v) ∂μ`. -/
theorem mbMinEntropy_le_integral_of_momentVec_eq {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m))
    {g : V → ℝ} (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ)
    (hmom : momentVec μ M m g = u) :
    mbMinEntropy μ M m u ≤ ∫ v in M, mbEntropy (g v) ∂μ := by
  set α := mbOptimalMultiplier μ M m u
  have hmom_α := momentVec_mbReconstructedDensity_mbOptimalMultiplier hM hM_meas hpos hm hspan hu
  rw [mbMinEntropy_eq_integral hM hM_meas hpos hm hspan hu]
  exact mbEntropy_integral_le_of_momentVec_eq μ M hM_meas m α g hg_pos hg_smul hg_ent
    (integrableOn_mbReconstructed_smul hM hM_meas hm α)
    (integrableOn_mbEntropy_reconstructed hM hM_meas hm α) (hmom.trans hmom_α.symm)

/-- Strict primal uniqueness: any positive density `g` realizing `u ∈ int(R)` not `μ`-a.e. equal
to the optimal reconstruction strictly increases the kinetic entropy integral over
`mbMinEntropy μ M m u`. -/
theorem mbMinEntropy_lt_integral_of_not_ae_eq {μ : Measure V} {M : Set V}
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : ∀ U, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M))
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hspan : Submodule.span ℝ (m '' M) = ⊤)
    {u : MomentSpace N} (hu : u ∈ interior (mbRealizableSet μ M m))
    {g : V → ℝ} (hg_pos : ∀ v ∈ M, 0 < g v)
    (hg_smul : IntegrableOn (fun v ↦ g v • m v) M μ)
    (hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) M μ)
    (hmom : momentVec μ M m g = u)
    (hnae : ¬ (g =ᵐ[μ.restrict M] mbReconstructedDensity m (mbOptimalMultiplier μ M m u))) :
    mbMinEntropy μ M m u < ∫ v in M, mbEntropy (g v) ∂μ := by
  set α := mbOptimalMultiplier μ M m u
  have hmom_α := momentVec_mbReconstructedDensity_mbOptimalMultiplier hM hM_meas hpos hm hspan hu
  rw [mbMinEntropy_eq_integral hM hM_meas hpos hm hspan hu]
  exact mbEntropy_integral_lt_of_not_ae_eq μ M hM_meas m α g hg_pos hg_smul hg_ent
    (integrableOn_mbReconstructed_smul hM hM_meas hm α)
    (integrableOn_mbEntropy_reconstructed hM hM_meas hm α) (hmom.trans hmom_α.symm) hnae

end CompactLegendreDuality

end PrimalDualEntropy

end Papers.arxiv_2106_09445

end
