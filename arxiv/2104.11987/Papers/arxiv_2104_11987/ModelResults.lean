module

public import Papers.arxiv_2104_11987.CauchyProblem
public import Papers.arxiv_2104_11987.CriticalCase
public import Papers.arxiv_2104_11987.DiscreteStrong
public import Papers.arxiv_2104_11987.GeneralStrong
public import Papers.arxiv_2104_11987.NonsmoothProximal

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Strong

/-!
# Model Convergence Theorems and Non-Smooth `(IPATRE-NS)` Synthesis

This module synthesizes the continuous-time model convergence results, desired-state Tikhonov
translation, global Cauchy well-posedness specializations, and non-smooth `(IPATRE-NS)`
convergence theorem for Hedy Attouch and Szilárd Csaba László, *Convex optimization via inertial
algorithms with vanishing Tikhonov regularization: fast convergence to the minimum norm solution*
(`arXiv:2104.11987v1`, CC0 1.0). All abstract theorems operate on an arbitrary complete real Hilbert
space `H` without any finite-dimensionality assumption.

## Main declarations

* Cauchy-to-trajectory bridges and global well-posedness specializations:
  `Papers.«arxiv-2104.11987».IsTrigsCauchySol.isTrigsSol`,
  `Papers.«arxiv-2104.11987».isTrigsSol_iff_isTrigsCauchySol`,
  `Papers.«arxiv-2104.11987».critical_trigs_cauchy_well_posed`,
  `Papers.«arxiv-2104.11987».inv_rpow_trigs_cauchy_well_posed`,
  `Papers.«arxiv-2104.11987».heavyBall_cauchy_well_posed`.
* Global infimum and minimum-norm minimizer API:
  `Papers.«arxiv-2104.11987».bddBelow_range_of_mem_argminSet`,
  `Papers.«arxiv-2104.11987».ciInf_eq_of_mem_argminSet`,
  `Papers.«arxiv-2104.11987».ciInf_eq_apply_minNormMinimizer`.
* Continuous-time model convergence theorems and desired-state shift:
  `Papers.«arxiv-2104.11987».critical_trigs_model`,
  `Papers.«arxiv-2104.11987».inv_rpow_trigs_model`,
  `Papers.«arxiv-2104.11987».closestMinimizer`,
  `Papers.«arxiv-2104.11987».closestMinimizer_def`,
  `Papers.«arxiv-2104.11987».closestMinimizer_apply`,
  `Papers.«arxiv-2104.11987».existsUnique_closestMinimizer`,
  `Papers.«arxiv-2104.11987».closestMinimizer_mem`,
  `Papers.«arxiv-2104.11987».norm_closestMinimizer_sub_le`,
  `Papers.«arxiv-2104.11987».eq_closestMinimizer_of_mem_of_norm_sub_le`,
  `Papers.«arxiv-2104.11987».critical_trigs_desired_state_model`,
  `Papers.«arxiv-2104.11987».inv_rpow_trigs_desired_state_model`.
* Extended-real minimum-norm minimizer and non-smooth `(IPATRE-NS)` convergence:
  `Papers.«arxiv-2104.11987».minNormMinimizerEReal`,
  `Papers.«arxiv-2104.11987».minNormMinimizerEReal_def`,
  `Papers.«arxiv-2104.11987».iInf_eq_coe_toReal_of_isMinOn`,
  `Papers.«arxiv-2104.11987».isMinOn_minNormMinimizerEReal`,
  `Papers.«arxiv-2104.11987».norm_minNormMinimizerEReal_le`,
  `Papers.«arxiv-2104.11987».eq_minNormMinimizerEReal_of_isMinOn_of_norm_le`,
  `Papers.«arxiv-2104.11987».minNormMinimizerEReal_apply_ne_top`,
  `Papers.«arxiv-2104.11987».ipatre_ns_convergence_of_isMinOn`,
  `Papers.«arxiv-2104.11987».ipatre_ns_convergence`,
  `Papers.«arxiv-2104.11987».ipatre_ns_value_rate_Ioo`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`):
  - `\label{dyn-sc-a}`, `\label{Cauchy-weel-posed}` bridges and specializations:
    `Papers.«arxiv-2104.11987».IsTrigsCauchySol.isTrigsSol`,
    `Papers.«arxiv-2104.11987».isTrigsSol_iff_isTrigsCauchySol`,
    `Papers.«arxiv-2104.11987».critical_trigs_cauchy_well_posed`,
    `Papers.«arxiv-2104.11987».inv_rpow_trigs_cauchy_well_posed`,
    `Papers.«arxiv-2104.11987».heavyBall_cauchy_well_posed`.
  - `\label{DynSys-crit-model}`, `\label{RateConvergenceResult-model}`:
    `Papers.«arxiv-2104.11987».critical_trigs_model`.
  - `\label{thm:model}` and desired-state Tikhonov regularization `‖x - x_d‖^2`:
    `Papers.«arxiv-2104.11987».inv_rpow_trigs_model`,
    `Papers.«arxiv-2104.11987».closestMinimizer`,
    `Papers.«arxiv-2104.11987».existsUnique_closestMinimizer`,
    `Papers.«arxiv-2104.11987».critical_trigs_desired_state_model`,
    `Papers.«arxiv-2104.11987».inv_rpow_trigs_desired_state_model`.
  - `\label{non-smooth-prox}` (`(IPATRE-NS)` convergence theorem):
    `Papers.«arxiv-2104.11987».minNormMinimizerEReal`,
    `Papers.«arxiv-2104.11987».ipatre_ns_convergence_of_isMinOn`,
    `Papers.«arxiv-2104.11987».ipatre_ns_convergence`,
    `Papers.«arxiv-2104.11987».ipatre_ns_value_rate_Ioo`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Asymptotics Bornology Filter Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Cauchy-to-trajectory bridges and global well-posedness specializations -/

section CauchyBridges

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Every global solution `(x, v)` of the first-order `(TRIGS)` Cauchy problem yields a classical
second-order `(TRIGS)` solution trajectory `x` on `[t₀, +∞)`. -/
theorem IsTrigsCauchySol.isTrigsSol {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ v₀ : H}
    {x v : ℝ → H} (h : IsTrigsCauchySol g δ ε t₀ x₀ v₀ x v) :
    IsTrigsSol g δ ε t₀ x := by
  rw [isTrigsSol_iff]
  exact ⟨v, h.continuousOn_vel, fun t ht ↦ ⟨h.hasDerivWithinAt_pos ht, h.hasDerivWithinAt_vel ht⟩⟩

/-- Equivalence between the second-order `(TRIGS)` trajectory predicate `IsTrigsSol` and the
first-order Cauchy solution predicate `IsTrigsCauchySol` with canonical velocity
`derivWithin x (Ici t₀)` and initial data `(x t₀, derivWithin x (Ici t₀) t₀)`. -/
theorem isTrigsSol_iff_isTrigsCauchySol {g : H → H} {δ : ℝ} {ε : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → H} :
    IsTrigsSol g δ ε t₀ x ↔
      IsTrigsCauchySol g δ ε t₀ (x t₀) (derivWithin x (Ici t₀) t₀) x (derivWithin x (Ici t₀)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isTrigsSol⟩
  obtain ⟨v, hv_cont, hderiv⟩ := isTrigsSol_iff.mp h
  have hv_eq : ∀ t ∈ Ici t₀, derivWithin x (Ici t₀) t = v t := fun t ht ↦
    (hderiv t ht).1.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  exact isTrigsCauchySol_iff.mpr ⟨hv_cont.congr hv_eq, rfl, rfl, fun t ht ↦
    ⟨by rw [hv_eq t ht]; exact (hderiv t ht).1,
      by rw [hv_eq t ht]; exact ((hderiv t ht).2).congr hv_eq (hv_eq t ht)⟩⟩

end CauchyBridges

section CauchySpecializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma critical_damp_eq {α c t₀ : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀) {t : ℝ}
    (ht : t ∈ Ici t₀) : (α / Real.sqrt c) * Real.sqrt (c / t ^ 2) = α / t := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [Real.sqrt_div hc.le, Real.sqrt_sq ht_pos.le]
  field_simp [(Real.sqrt_pos.mpr hc).ne', ht_pos.ne']

private lemma inv_rpow_damp_eq {δ r t₀ : ℝ} (ht₀ : 0 < t₀) {t : ℝ} (ht : t ∈ Ici t₀) :
    δ * Real.sqrt (1 / t ^ r) = δ / t ^ (r / 2) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (Real.rpow_nonneg ht_pos.le _),
    ← Real.rpow_mul ht_pos.le, div_eq_mul_inv]
  congr 3; ring

/-- Global existence and uniqueness on `[t₀, +∞)` for the critical-case `(TRIGS)` Cauchy problem
`x''(t) + (α / t) • x'(t) + g(x(t)) + (c / t^2) • x(t) = 0` (`x(t₀) = x₀`, `x'(t₀) = v₀`) on any
complete real Hilbert space `H`. -/
theorem critical_trigs_cauchy_well_posed {f : H → ℝ} {g : H → H} {α c t₀ : ℝ}
    (hα : 0 ≤ α) (hc : 0 < c) (ht₀ : 0 < t₀) (hf : ∀ u, HasGradientAt f (g u) u)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hne : (argminSet f).Nonempty) (x₀ v₀ : H) :
    ∃ x v : ℝ → H,
      ContinuousOn v (Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t) ∧
      IsCriticalTrigsSol g α c t₀ x ∧
      ∀ x' v' : ℝ → H, ContinuousOn v' (Ici t₀) → x' t₀ = x₀ → v' t₀ = v₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x' (v' t) (Ici t₀) t ∧
          HasDerivWithinAt v' (-(α / t) • v' t - g (x' t) - (c / t ^ 2) • x' t) (Ici t₀) t) →
        EqOn x' x (Ici t₀) ∧ EqOn v' v (Ici t₀) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hε_anti : AntitoneOn (fun t : ℝ ↦ c / t ^ 2) (Ici t₀) := fun a ha _ _ hab ↦ by
    have ha_pos : 0 < a := ht₀.trans_le ha
    exact div_le_div_of_nonneg_left hc.le (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hab 2)
  have hε_diff : DifferentiableOn ℝ (fun t : ℝ ↦ c / t ^ 2) (Ici t₀) :=
    (differentiableOn_const c).div (differentiableOn_id.pow 2) fun _ ht ↦
      pow_ne_zero 2 (ht₀.trans_le ht).ne'
  obtain ⟨x, v, hsol, huniq⟩ := trigs_cauchy_well_posed (div_nonneg hα (Real.sqrt_nonneg c)) hf
    hg_lip ⟨xStar, mem_argminSet_iff.mp hxStar⟩ hε_anti (fun t _ ↦ div_nonneg hc.le (sq_nonneg t))
    hε_diff x₀ v₀
  have hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(α / t) • v t - g (x t) - (c / t ^ 2) • x t) (Ici t₀) t := fun t ht ↦
    ⟨hsol.hasDerivWithinAt_pos ht, by
      have hv := hsol.hasDerivWithinAt_vel ht; rwa [critical_damp_eq hc ht₀ ht] at hv⟩
  exact ⟨x, v, hsol.continuousOn_vel, hsol.apply_initial_pos, hsol.apply_initial_vel, hderiv,
    isCriticalTrigsSol_iff.mpr ⟨v, hsol.continuousOn_vel, hderiv⟩,
    fun x' v' hv' hx0' hv0' hd' ↦ huniq x' v' (isTrigsCauchySol_iff.mpr ⟨hv', hx0', hv0',
      fun t ht ↦ ⟨(hd' t ht).1, by rw [critical_damp_eq hc ht₀ ht]; exact (hd' t ht).2⟩⟩)⟩

/-- Global existence and uniqueness on `[t₀, +∞)` for the subcritical power-law `(TRIGS)` Cauchy
problem `x''(t) + (δ / t^(r / 2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` (`x(t₀) = x₀`,
`x'(t₀) = v₀`) on any complete real Hilbert space `H`. -/
theorem inv_rpow_trigs_cauchy_well_posed {f : H → ℝ} {g : H → H} {δ r t₀ : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (ht₀ : 0 < t₀) (hf : ∀ u, HasGradientAt f (g u) u)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (hne : (argminSet f).Nonempty) (x₀ v₀ : H) :
    ∃ x v : ℝ → H,
      ContinuousOn v (Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v (-(δ / t ^ (r / 2)) • v t - g (x t) - (1 / t ^ r) • x t) (Ici t₀) t) ∧
      IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x ∧
      ∀ x' v' : ℝ → H, ContinuousOn v' (Ici t₀) → x' t₀ = x₀ → v' t₀ = v₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x' (v' t) (Ici t₀) t ∧
          HasDerivWithinAt v'
            (-(δ / t ^ (r / 2)) • v' t - g (x' t) - (1 / t ^ r) • x' t) (Ici t₀) t) →
        EqOn x' x (Ici t₀) ∧ EqOn v' v (Ici t₀) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hε_anti : AntitoneOn (fun t : ℝ ↦ 1 / t ^ r) (Ici t₀) := fun a ha _ _ hab ↦
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (ht₀.trans_le ha) r)
      (Real.rpow_le_rpow (ht₀.trans_le ha).le hab hr.le)
  have hε_diff : DifferentiableOn ℝ (fun t : ℝ ↦ 1 / t ^ r) (Ici t₀) :=
    (differentiableOn_const 1).div
      (differentiableOn_id.rpow_const fun _ ht ↦ Or.inl (ht₀.trans_le ht).ne')
      fun _ ht ↦ (Real.rpow_pos_of_pos (ht₀.trans_le ht) r).ne'
  obtain ⟨x, v, hsol, huniq⟩ := trigs_cauchy_well_posed hδ hf hg_lip
    ⟨xStar, mem_argminSet_iff.mp hxStar⟩ hε_anti
    (fun _ ht ↦ one_div_nonneg.mpr (Real.rpow_nonneg (ht₀.trans_le ht).le r)) hε_diff x₀ v₀
  have hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(δ / t ^ (r / 2)) • v t - g (x t) - (1 / t ^ r) • x t) (Ici t₀) t :=
    fun t ht ↦ ⟨hsol.hasDerivWithinAt_pos ht, by
      have hv := hsol.hasDerivWithinAt_vel ht; rwa [inv_rpow_damp_eq ht₀ ht] at hv⟩
  exact ⟨x, v, hsol.continuousOn_vel, hsol.apply_initial_pos, hsol.apply_initial_vel, hderiv,
    hsol.isTrigsSol, fun x' v' hv' hx0' hv0' hd' ↦
      huniq x' v' (isTrigsCauchySol_iff.mpr ⟨hv', hx0', hv0', fun t ht ↦
        ⟨(hd' t ht).1, by rw [inv_rpow_damp_eq ht₀ ht]; exact (hd' t ht).2⟩⟩)⟩

private lemma hasGradientAt_half_mul_norm_sq (μ : ℝ) (u : H) :
    HasGradientAt (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) (μ • u) u := by
  have hinner := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
  have heq : (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) = fun w : H ↦ (μ / 2) * ⟪w, w⟫_ℝ := by
    ext w
    rw [real_inner_self_eq_norm_sq]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (hinner.const_mul (μ / 2)).congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm v u, smul_eq_mul]
  ring

/-- Global existence and uniqueness on `[t₀, +∞)` for the strongly convex Polyak heavy-ball Cauchy
problem `x''(t) + (2 * √μ) • x'(t) + g(x(t)) = 0` (`x(t₀) = x₀`, `x'(t₀) = v₀`) on any complete
real Hilbert space `H`. -/
theorem heavyBall_cauchy_well_posed {f : H → ℝ} {g : H → H} {μ : ℝ}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f)
    (hf : ∀ u, HasGradientAt f (g u) u)
    (hg_lip : ∀ s : Set H, Bornology.IsBounded s → ∃ L : ℝ≥0, LipschitzOnWith L g s)
    (t₀ : ℝ) (x₀ v₀ : H) :
    ∃ x v : ℝ → H,
      ContinuousOn v (Ici t₀) ∧ x t₀ = x₀ ∧ v t₀ = v₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v (-(2 * Real.sqrt μ) • v t - g (x t)) (Ici t₀) t) ∧
      IsHeavyBallSol g μ t₀ x ∧
      ∀ x' v' : ℝ → H, ContinuousOn v' (Ici t₀) → x' t₀ = x₀ → v' t₀ = v₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x' (v' t) (Ici t₀) t ∧
          HasDerivWithinAt v' (-(2 * Real.sqrt μ) • v' t - g (x' t)) (Ici t₀) t) →
        EqOn x' x (Ici t₀) ∧ EqOn v' v (Ici t₀) := by
  obtain ⟨xStar, hxStar, -⟩ := existsUnique_isMinOn_of_strongConvexOn_hilbert (H := H) hμ hf_sc hf
  let f_tilde : H → ℝ := fun u ↦ f (u + xStar) - (μ / 2) * ‖u‖ ^ 2
  let g_tilde : H → H := fun u ↦ g (u + xStar) - μ • u
  have hf_tilde : ∀ u : H, HasGradientAt f_tilde (g_tilde u) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf1 : HasFDerivAt (fun w : H ↦ f (w + xStar))
        (InnerProductSpace.toDual ℝ H (g (u + xStar))) u := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (hasGradientAt_iff_hasFDerivAt.mp (hf (u + xStar))).comp u
          ((hasFDerivAt_id u).add_const xStar)
    have hf2 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_mul_norm_sq μ u)
    change HasFDerivAt (fun w ↦ f (w + xStar) - (μ / 2) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ H (g (u + xStar) - μ • u)) u
    rw [map_sub]
    exact hf1.fun_sub hf2
  have hg_tilde_lip : ∀ s : Set H, Bornology.IsBounded s →
      ∃ L : ℝ≥0, LipschitzOnWith L g_tilde s := by
    intro s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    obtain ⟨Lg, hLg⟩ := hg_lip (closedBall (0 : H) (R + ‖xStar‖)) isBounded_closedBall
    refine ⟨Lg + μ.toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr fun u hu v hv ↦ ?_⟩
    have huB : u + xStar ∈ closedBall (0 : H) (R + ‖xStar‖) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le u xStar, hR u hu]
    have hvB : v + xStar ∈ closedBall (0 : H) (R + ‖xStar‖) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le v xStar, hR v hv]
    have hlip_g : ‖g (u + xStar) - g (v + xStar)‖ ≤ (Lg : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hLg.dist_le_mul _ huB _ hvB
    have hdiff_eq : g_tilde u - g_tilde v = (g (u + xStar) - g (v + xStar)) - μ • (u - v) := by
      dsimp only [g_tilde]
      module
    rw [hdiff_eq]
    calc ‖(g (u + xStar) - g (v + xStar)) - μ • (u - v)‖
      _ ≤ ‖g (u + xStar) - g (v + xStar)‖ + ‖μ • (u - v)‖ := norm_sub_le _ _
      _ ≤ (Lg : ℝ) * ‖u - v‖ + μ * ‖u - v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ.le]
        linarith
      _ = ((Lg + μ.toNNReal : ℝ≥0) : ℝ) * ‖u - v‖ := by
        push_cast
        rw [Real.coe_toNNReal μ hμ.le]
        ring
  have hg_xStar : g xStar = 0 := by
    have hloc : IsLocalMin f xStar := Eventually.of_forall fun y ↦ hxStar (mem_univ y)
    have h0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hasGradientAt_iff_hasFDerivAt.mp (hf xStar))
    exact (InnerProductSpace.toDual ℝ H).injective (h0.trans (map_zero _).symm)
  have hmin_tilde : IsMinOn f_tilde Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro u
    have hfd : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ H (g xStar)) Set.univ xStar :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf xStar)).hasFDerivWithinAt
    have hsc := StrongConvexOn.add_add_le_of_hasFDerivWithinAt hf_sc
      (mem_univ xStar) (mem_univ (u + xStar)) hfd
    simp only [InnerProductSpace.toDual_apply_apply, hg_xStar, inner_zero_left, add_zero,
      add_sub_cancel_right] at hsc
    simp only [f_tilde, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    linarith
  obtain ⟨y, v, hy, hy_uniq⟩ := trigs_cauchy_well_posed
    (by norm_num : (0 : ℝ) ≤ 2) hf_tilde hg_tilde_lip ⟨0, hmin_tilde⟩
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ hμ.le) (differentiableOn_const μ) (x₀ - xStar) v₀
  let x : ℝ → H := fun t ↦ y t + xStar
  have hx0 : x t₀ = x₀ := by dsimp only [x]; rw [hy.apply_initial_pos, sub_add_cancel]
  have hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
      HasDerivWithinAt v (-(2 * Real.sqrt μ) • v t - g (x t)) (Ici t₀) t := by
    intro t ht
    refine ⟨(hy.hasDerivWithinAt_pos ht).add_const xStar, ?_⟩
    have hv := hy.hasDerivWithinAt_vel ht
    have hrhs : -(2 * Real.sqrt μ) • v t - g_tilde (y t) - μ • y t =
        -(2 * Real.sqrt μ) • v t - g (x t) := by
      dsimp only [g_tilde, x]
      module
    rwa [hrhs] at hv
  refine ⟨x, v, hy.continuousOn_vel, hx0, hy.apply_initial_vel, hderiv,
    isHeavyBallSol_iff.mpr ⟨v, hy.continuousOn_vel, hderiv⟩, fun x' v' hv' hx0' hv0' hd' ↦ ?_⟩
  let y' : ℝ → H := fun t ↦ x' t - xStar
  have hy' : IsTrigsCauchySol g_tilde 2 (fun _ ↦ μ) t₀ (x₀ - xStar) v₀ y' v' := by
    rw [isTrigsCauchySol_iff]
    refine ⟨hv', by dsimp only [y']; rw [hx0'], hv0', fun t ht ↦ ⟨(hd' t ht).1.sub_const xStar, ?_⟩⟩
    have hrhs : -(2 * Real.sqrt μ) • v' t - g (x' t) =
        -(2 * Real.sqrt μ) • v' t - g_tilde (y' t) - μ • y' t := by
      dsimp only [g_tilde, y']
      rw [sub_add_cancel]
      module
    rw [← hrhs]
    exact (hd' t ht).2
  obtain ⟨hy_eq, hv_eq⟩ := hy_uniq y' v' hy'
  refine ⟨fun t ht ↦ ?_, hv_eq⟩
  dsimp only [x]
  rw [← hy_eq ht]
  dsimp only [y']
  exact (sub_add_cancel (x' t) xStar).symm

end CauchySpecializations

/-! ### Section 2: Global infimum and `minNormMinimizer` API -/

section GlobalInfimum

/-- Any function `f : H → ℝ` admitting a global minimizer `xStar ∈ argminSet f` is bounded below on
`H`. -/
theorem bddBelow_range_of_mem_argminSet {H : Type*} {f : H → ℝ} {xStar : H}
    (hxStar : xStar ∈ argminSet f) : BddBelow (range f) :=
  ⟨f xStar, forall_mem_range.mpr fun y ↦ isMinOn_univ_iff.mp (mem_argminSet_iff.mp hxStar) y⟩

/-- At any global minimizer `xStar ∈ argminSet f`, the global infimum `⨅ y : H, f y` equals
`f xStar`. -/
theorem ciInf_eq_of_mem_argminSet {H : Type*} {f : H → ℝ} {xStar : H}
    (hxStar : xStar ∈ argminSet f) : (⨅ y : H, f y) = f xStar := by
  have : Nonempty H := ⟨xStar⟩
  exact le_antisymm (ciInf_le (bddBelow_range_of_mem_argminSet hxStar) xStar)
    (le_ciInf fun y ↦ isMinOn_univ_iff.mp (mem_argminSet_iff.mp hxStar) y)

/-- For a convex continuous function `f : H → ℝ` on a complete real Hilbert space with nonempty
minimizer set, the global infimum `⨅ y : H, f y` is attained at `minNormMinimizer f`. -/
theorem ciInf_eq_apply_minNormMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f) (hne : (argminSet f).Nonempty) :
    (⨅ y : H, f y) = f (minNormMinimizer f) :=
  ciInf_eq_of_mem_argminSet (minNormMinimizer_mem hf_conv hf_cont hne)

end GlobalInfimum

/-! ### Section 3: Continuous-time model results and desired-state extension -/

section ModelTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Critical-case `(TRIGS)` model convergence theorem.** Let `f : H → ℝ` be convex and
differentiable with gradient `g` and nonempty minimizer set on a complete real Hilbert space `H`,
and let `x : ℝ → H` solve the critical-case `(TRIGS)` dynamic on `[t₀, +∞)` with `t₀ > 0` and
`c > 0`. Then:
* if `α = 3`, `f(x(t)) - ⨅ y, f y = O(log t / t^2)` as `t → +∞`;
* if `α > 3`, `f(x(t)) - ⨅ y, f y = O(1 / t^2)`, the trajectory `x '' [t₀, +∞)` is bounded,
  `‖deriv x t‖ = O(1 / t)`, `fun t ↦ ‖x t - minNormMinimizer f‖` is cobounded under `(· ≥ ·)` along
  `atTop` with `liminf_{t → +∞} ‖x(t) - minNormMinimizer f‖ = 0` and an explicit divergent time
  sequence along which `x(t_n) → minNormMinimizer f`, and `x(t)` converges strongly to
  `minNormMinimizer f` whenever `x(t)` eventually stays in `B(0, ‖minNormMinimizer f‖)` or in its
  complement. -/
theorem critical_trigs_model {f : H → ℝ} {g : H → H} {α c t₀ : ℝ} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hne : (argminSet f).Nonempty) (hsol : IsCriticalTrigsSol g α c t₀ x) :
    (α = 3 → (fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ Real.log t / t ^ 2)) ∧
      (3 < α →
        ((fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
        Bornology.IsBounded (x '' Ici t₀) ∧
        ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t)) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - minNormMinimizer f‖) ∧
        Filter.liminf (fun t ↦ ‖x t - minNormMinimizer f‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          Tendsto (fun n ↦ x (t n)) atTop (𝓝 (minNormMinimizer f))) ∧
        (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖minNormMinimizer f‖) ∨
          (∃ T ≥ t₀, ∀ t ≥ T, ‖minNormMinimizer f‖ ≤ ‖x t‖)) →
          Tendsto x atTop (𝓝 (minNormMinimizer f)))) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hxStar_mem : minNormMinimizer f ∈ argminSet f := minNormMinimizer_mem hf hf_cont hne
  have hxStar_min : IsMinOn f Set.univ (minNormMinimizer f) := mem_argminSet_iff.mp hxStar_mem
  have hmin_norm : ∀ y, IsMinOn f Set.univ y → ‖minNormMinimizer f‖ ≤ ‖y‖ :=
    fun _ hy ↦ norm_minNormMinimizer_le hf hf_cont (mem_argminSet_iff.mpr hy)
  rw [ciInf_eq_of_mem_argminSet hxStar_mem]
  have hrates := critical_trigs_convergence_rate ht₀ hc hf hg hxStar_min hsol
  refine ⟨hrates.1, fun hα ↦ ?_⟩
  obtain ⟨hrate2, hbdd, hvel⟩ := hrates.2 hα
  obtain ⟨hcobdd, hliminf, hsub, hstrong⟩ :=
    critical_trigs_strong_convergence ht₀ hc hα hf hg hxStar_min hmin_norm hsol
  exact ⟨hrate2, hbdd, hvel, hcobdd, hliminf, hsub, hstrong⟩

/-- **Subcritical power-law `(TRIGS)` model convergence theorem.** Let `f : H → ℝ` be convex and
differentiable with gradient `g` and nonempty minimizer set on a complete real Hilbert space `H`,
let `0 < δ`, `2 / 3 < r < 2`, and `0 < t₀`, and let `x : ℝ → H` solve
`x''(t) + (δ / t^(r / 2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` on `[t₀, +∞)`. Then
`f(x(t)) - ⨅ y, f y = O(1 / t^(3 * r / 2 - 1))`, `fun t ↦ ‖x t - minNormMinimizer f‖` is cobounded
under `(· ≥ ·)` along `atTop` with `liminf_{t → +∞} ‖x(t) - minNormMinimizer f‖ = 0` and an
explicit divergent time sequence along which `x(t_n) → minNormMinimizer f`, and `x(t)` converges
strongly to `minNormMinimizer f` whenever `x(t)` eventually stays in `B(0, ‖minNormMinimizer f‖)`
or in its complement. -/
theorem inv_rpow_trigs_model {f : H → ℝ} {g : H → H} {δ r t₀ : ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hr_gt : (2 : ℝ) / 3 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y) (hne : (argminSet f).Nonempty)
    (hsol : ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v
          (-(δ / t ^ (r / 2)) • v t - g (x t) - (1 / t ^ r) • x t) (Ici t₀) t) :
    ((fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ 1 / t ^ (3 * r / 2 - 1))) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - minNormMinimizer f‖) ∧
      Filter.liminf (fun t ↦ ‖x t - minNormMinimizer f‖) atTop = 0 ∧
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ x (t n)) atTop (𝓝 (minNormMinimizer f))) ∧
      (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖minNormMinimizer f‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖minNormMinimizer f‖ ≤ ‖x t‖)) →
        Tendsto x atTop (𝓝 (minNormMinimizer f))) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hxStar_mem : minNormMinimizer f ∈ argminSet f := minNormMinimizer_mem hf hf_cont hne
  have hsol' : IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x := (isTrigsSol_inv_rpow_iff ht₀).mpr hsol
  rw [ciInf_eq_of_mem_argminSet hxStar_mem]
  have hstr := trigs_inv_rpow_strong_convergence hδ hr_gt hr_lt ht₀ hf hg hxStar_mem
    (fun _ hy ↦ norm_minNormMinimizer_le hf hf_cont hy) hsol'
  exact ⟨trigs_inv_rpow_value_rate hδ hr_gt hr_lt ht₀ hf hg hxStar_mem hsol', hstr⟩

end ModelTheorems

section DesiredStateDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The global minimizer of `f : H → ℝ` closest in norm to a desired state `xd : H`, defined via the
translation `xd + minNormMinimizer (fun u ↦ f (u + xd))`. -/
noncomputable def closestMinimizer (f : H → ℝ) (xd : H) : H :=
  xd + minNormMinimizer (fun u ↦ f (u + xd))

/-- Definitional function equality for `closestMinimizer f`. -/
theorem closestMinimizer_def (f : H → ℝ) :
    closestMinimizer f = fun xd ↦ xd + minNormMinimizer (fun u ↦ f (u + xd)) := by
  unfold closestMinimizer
  rfl

/-- Pointwise evaluation formula for `closestMinimizer f xd`. -/
@[simp, grind =]
theorem closestMinimizer_apply (f : H → ℝ) (xd : H) :
    closestMinimizer f xd = xd + minNormMinimizer (fun u ↦ f (u + xd)) := by
  rw [closestMinimizer_def]

end DesiredStateDef

section ShiftHelpers

private lemma convexOn_shift {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ univ f) (xd : H) :
    ConvexOn ℝ univ (fun u : H ↦ f (u + xd)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a • u + b • v + xd = a • (u + xd) + b • (v + xd) := by
    calc a • u + b • v + xd = a • u + b • v + (a + b) • xd := by rw [hab, one_smul]
      _ = a • (u + xd) + b • (v + xd) := by rw [add_smul, smul_add, smul_add]; abel
  dsimp only; rw [hlin]
  exact hf.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma mem_argminSet_shift_iff {H : Type*} [AddCommGroup H] {f : H → ℝ} (xd u : H) :
    u ∈ argminSet (fun w ↦ f (w + xd)) ↔ u + xd ∈ argminSet f := by
  simp only [mem_argminSet_iff, isMinOn_univ_iff]
  exact ⟨fun h y ↦ by simpa only [sub_add_cancel] using h (y - xd), fun h z ↦ h (z + xd)⟩

private lemma nonempty_argminSet_shift {H : Type*} [AddCommGroup H] {f : H → ℝ}
    (hne : (argminSet f).Nonempty) (xd : H) :
    (argminSet (fun w ↦ f (w + xd))).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hne
  exact ⟨y₀ - xd, (mem_argminSet_shift_iff xd (y₀ - xd)).mpr (by rwa [sub_add_cancel])⟩

end ShiftHelpers

section DesiredStateTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a convex continuous function `f : H → ℝ` with nonempty minimizer set on a complete real
Hilbert space, `closestMinimizer f xd` belongs to `argminSet f`. -/
theorem closestMinimizer_mem {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) (hne : (argminSet f).Nonempty) (xd : H) :
    closestMinimizer f xd ∈ argminSet f := by
  rw [closestMinimizer_apply, add_comm]
  exact (mem_argminSet_shift_iff xd _).mp (minNormMinimizer_mem (convexOn_shift hf_conv xd)
    (hf_cont.comp (continuous_id.add continuous_const)) (nonempty_argminSet_shift hne xd))

/-- For a convex continuous function `f : H → ℝ` on a complete real Hilbert space,
`closestMinimizer f xd` has distance at most `‖y - xd‖` to `xd` among all `y ∈ argminSet f`. -/
theorem norm_closestMinimizer_sub_le {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) (xd : H) {y : H} (hy : y ∈ argminSet f) :
    ‖closestMinimizer f xd - xd‖ ≤ ‖y - xd‖ := by
  rw [closestMinimizer_apply, add_sub_cancel_left]
  exact norm_minNormMinimizer_le (convexOn_shift hf_conv xd)
    (hf_cont.comp (continuous_id.add continuous_const))
    ((mem_argminSet_shift_iff xd (y - xd)).mpr (by rwa [sub_add_cancel]))

/-- Uniqueness characterization of `closestMinimizer f xd`: any minimizer `x ∈ argminSet f` closest
to `xd` coincides with `closestMinimizer f xd`. -/
theorem eq_closestMinimizer_of_mem_of_norm_sub_le {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {xd x : H} (hx : x ∈ argminSet f)
    (hnorm : ∀ y ∈ argminSet f, ‖x - xd‖ ≤ ‖y - xd‖) :
    x = closestMinimizer f xd := by
  have hux : x - xd ∈ argminSet (fun w ↦ f (w + xd)) := by
    rwa [mem_argminSet_shift_iff, sub_add_cancel]
  have heq := eq_minNormMinimizer_of_mem_of_norm_le (convexOn_shift hf_conv xd)
    (hf_cont.comp (continuous_id.add continuous_const)) hux fun u hu ↦ by
      simpa only [add_sub_cancel_right] using hnorm (u + xd) ((mem_argminSet_shift_iff xd u).mp hu)
  rw [closestMinimizer_apply, ← heq]; abel

/-- Every convex continuous function `f : H → ℝ` with nonempty minimizer set on a complete real
Hilbert space admits a unique global minimizer closest in norm to a desired state `xd : H`. -/
theorem existsUnique_closestMinimizer {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) (hne : (argminSet f).Nonempty) (xd : H) :
    ∃! xStar : H, xStar ∈ argminSet f ∧ ∀ y ∈ argminSet f, ‖xStar - xd‖ ≤ ‖y - xd‖ :=
  ⟨closestMinimizer f xd,
    ⟨closestMinimizer_mem hf_conv hf_cont hne xd,
      fun _ hy ↦ norm_closestMinimizer_sub_le hf_conv hf_cont xd hy⟩,
    fun _ ⟨hy_mem, hy_le⟩ ↦ eq_closestMinimizer_of_mem_of_norm_sub_le hf_conv hf_cont hy_mem hy_le⟩

/-- **Desired-state critical-case `(TRIGS)` convergence theorem.** Replacing `‖x‖^2` by
`‖x - xd‖^2` in Tikhonov regularization yields the shifted critical-case inertial system
`x''(t) + (α / t) • x'(t) + g(x(t)) + (c / t^2) • (x(t) - xd) = 0`, whose trajectories enjoy the
same `O(log t / t^2)` (`α = 3`) and `O(1 / t^2)` (`α > 3`) value rates, coboundedness and
vanishing `liminf` of `‖x(t) - closestMinimizer f xd‖` with an explicit convergent time sequence,
and strong convergence toward `closestMinimizer f xd`. -/
theorem critical_trigs_desired_state_model {f : H → ℝ} {g : H → H} {xd : H} {α c t₀ : ℝ}
    {x : ℝ → H} (ht₀ : 0 < t₀) (hc : 0 < c)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hne : (argminSet f).Nonempty)
    (hsol : ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v
          (-(α / t) • v t - g (x t) - (c / t ^ 2) • (x t - xd)) (Ici t₀) t) :
    (α = 3 → (fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ Real.log t / t ^ 2)) ∧
      (3 < α →
        ((fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ 1 / t ^ 2)) ∧
        Bornology.IsBounded (x '' Ici t₀) ∧
        ((fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t)) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - closestMinimizer f xd‖) ∧
        Filter.liminf (fun t ↦ ‖x t - closestMinimizer f xd‖) atTop = 0 ∧
        (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          Tendsto (fun n ↦ x (t n)) atTop (𝓝 (closestMinimizer f xd))) ∧
        (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t - xd‖ < ‖closestMinimizer f xd - xd‖) ∨
          (∃ T ≥ t₀, ∀ t ≥ T, ‖closestMinimizer f xd - xd‖ ≤ ‖x t - xd‖)) →
          Tendsto x atTop (𝓝 (closestMinimizer f xd)))) := by
  let f_shift : H → ℝ := fun u ↦ f (u + xd)
  let g_shift : H → H := fun u ↦ g (u + xd)
  let u : ℝ → H := fun t ↦ x t - xd
  have hg_shift : ∀ w : H, HasGradientAt f_shift (g_shift w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hasGradientAt_iff_hasFDerivAt.mp (hg (w + xd))).comp w ((hasFDerivAt_id w).add_const xd)
  obtain ⟨v, hv_cont, hderiv⟩ := hsol
  have hu_sol : IsCriticalTrigsSol g_shift α c t₀ u := by
    rw [isCriticalTrigsSol_iff]
    refine ⟨v, hv_cont, fun t ht ↦ ⟨(hderiv t ht).1.sub_const xd, ?_⟩⟩
    dsimp only [g_shift, u]; rw [sub_add_cancel]; exact (hderiv t ht).2
  have hmod := critical_trigs_model ht₀ hc (convexOn_shift hf xd) hg_shift
    (nonempty_argminSet_shift hne xd) hu_sol
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hinf_eq : (⨅ w : H, f_shift w) = ⨅ y : H, f y := by
    rw [ciInf_eq_apply_minNormMinimizer (convexOn_shift hf xd)
        (hf_cont.comp (continuous_id.add continuous_const)) (nonempty_argminSet_shift hne xd),
      ciInf_eq_of_mem_argminSet (closestMinimizer_mem hf hf_cont hne xd),
      closestMinimizer_apply, add_comm]
  have hval_eq : (fun t ↦ f_shift (u t) - ⨅ w : H, f_shift w) = fun t ↦ f (x t) - ⨅ y : H, f y := by
    ext t; dsimp only [f_shift, u]; rw [sub_add_cancel, hinf_eq]
  rw [hval_eq] at hmod
  refine ⟨hmod.1, fun hα ↦ ?_⟩
  obtain ⟨hrate2, hubdd, huvel, hucobdd, huliminf, ⟨t_seq, ht_top, hut_lim⟩, hustrong⟩ := hmod.2 hα
  have hxbdd : Bornology.IsBounded (x '' Ici t₀) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hubdd
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖xd‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    calc ‖x t‖ = ‖u t + xd‖ := by dsimp only [u]; rw [sub_add_cancel]
      _ ≤ ‖u t‖ + ‖xd‖ := norm_add_le _ _
      _ ≤ M + ‖xd‖ := add_le_add_left (hM (u t) ⟨t, ht, rfl⟩) ‖xd‖
  have hxvel : (fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / t) := by
    refine huvel.congr' ((eventually_gt_atTop t₀).mono fun t ht ↦ ?_) EventuallyEq.rfl
    have hdx : HasDerivAt x (v t) t := ((hderiv t ht.le).1).hasDerivAt (Ici_mem_nhds ht)
    have hdu : HasDerivAt u (v t) t := hdx.sub_const xd
    dsimp only; rw [hdu.deriv, hdx.deriv]
  have hdiff_eq : (fun t ↦ ‖u t - minNormMinimizer f_shift‖) =
      fun t ↦ ‖x t - closestMinimizer f xd‖ := by
    ext t; rw [closestMinimizer_apply]; dsimp only [u, f_shift]; congr 1; abel
  rw [hdiff_eq] at hucobdd huliminf
  have hxsub : Tendsto (fun n ↦ x (t_seq n)) atTop (𝓝 (closestMinimizer f xd)) := by
    have hs := hut_lim.const_add xd
    rw [← closestMinimizer_apply] at hs
    exact hs.congr fun n ↦ by dsimp only [u]; abel
  refine ⟨hrate2, hxbdd, hxvel, hucobdd, huliminf, ⟨t_seq, ht_top, hxsub⟩, fun hcond ↦ ?_⟩
  have hucond : (∃ T ≥ t₀, ∀ t ≥ T, ‖u t‖ < ‖minNormMinimizer f_shift‖) ∨
      (∃ T ≥ t₀, ∀ t ≥ T, ‖minNormMinimizer f_shift‖ ≤ ‖u t‖) := by
    simpa only [closestMinimizer_apply, add_sub_cancel_left, u, f_shift] using hcond
  have hshift := (hustrong hucond).const_add xd
  rw [← closestMinimizer_apply] at hshift
  exact hshift.congr fun t ↦ by dsimp only [u]; abel

/-- **Desired-state subcritical power-law `(TRIGS)` convergence theorem.** Replacing `‖x‖^2` by
`‖x - xd‖^2` in subcritical power-law Tikhonov regularization (`2 / 3 < r < 2`, `δ > 0`) yields
the shifted inertial system
`x''(t) + (δ / t^(r / 2)) • x'(t) + g(x(t)) + (1 / t^r) • (x(t) - xd) = 0`, whose trajectories
satisfy `f(x(t)) - ⨅ y, f y = O(1 / t^(3 * r / 2 - 1))`, coboundedness and vanishing `liminf` of
`‖x(t) - closestMinimizer f xd‖` with an explicit convergent time sequence, and strong convergence
toward `closestMinimizer f xd`. -/
theorem inv_rpow_trigs_desired_state_model {f : H → ℝ} {g : H → H} {xd : H} {δ r t₀ : ℝ}
    {x : ℝ → H} (hδ : 0 < δ) (hr_gt : (2 : ℝ) / 3 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (g y) y)
    (hne : (argminSet f).Nonempty)
    (hsol : ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
        HasDerivWithinAt v
          (-(δ / t ^ (r / 2)) • v t - g (x t) - (1 / t ^ r) • (x t - xd)) (Ici t₀) t) :
    ((fun t ↦ f (x t) - ⨅ y : H, f y) =O[atTop] (fun t ↦ 1 / t ^ (3 * r / 2 - 1))) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - closestMinimizer f xd‖) ∧
      Filter.liminf (fun t ↦ ‖x t - closestMinimizer f xd‖) atTop = 0 ∧
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ x (t n)) atTop (𝓝 (closestMinimizer f xd))) ∧
      (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t - xd‖ < ‖closestMinimizer f xd - xd‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖closestMinimizer f xd - xd‖ ≤ ‖x t - xd‖)) →
        Tendsto x atTop (𝓝 (closestMinimizer f xd))) := by
  let f_shift : H → ℝ := fun u ↦ f (u + xd)
  let g_shift : H → H := fun u ↦ g (u + xd)
  let u : ℝ → H := fun t ↦ x t - xd
  have hg_shift : ∀ w : H, HasGradientAt f_shift (g_shift w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hasGradientAt_iff_hasFDerivAt.mp (hg (w + xd))).comp w ((hasFDerivAt_id w).add_const xd)
  obtain ⟨v, hv_cont, hderiv⟩ := hsol
  have hu_sol : ∃ v' : ℝ → H, ContinuousOn v' (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt u (v' t) (Ici t₀) t ∧
        HasDerivWithinAt v'
          (-(δ / t ^ (r / 2)) • v' t - g_shift (u t) - (1 / t ^ r) • u t) (Ici t₀) t := by
    refine ⟨v, hv_cont, fun t ht ↦ ⟨(hderiv t ht).1.sub_const xd, ?_⟩⟩
    dsimp only [g_shift, u]; rw [sub_add_cancel]; exact (hderiv t ht).2
  have hmod := inv_rpow_trigs_model hδ hr_gt hr_lt ht₀ (convexOn_shift hf xd) hg_shift
    (nonempty_argminSet_shift hne xd) hu_sol
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hg y).continuousAt
  have hinf_eq : (⨅ w : H, f_shift w) = ⨅ y : H, f y := by
    rw [ciInf_eq_apply_minNormMinimizer (convexOn_shift hf xd)
        (hf_cont.comp (continuous_id.add continuous_const)) (nonempty_argminSet_shift hne xd),
      ciInf_eq_of_mem_argminSet (closestMinimizer_mem hf hf_cont hne xd),
      closestMinimizer_apply, add_comm]
  have hval_eq : (fun t ↦ f_shift (u t) - ⨅ w : H, f_shift w) = fun t ↦ f (x t) - ⨅ y : H, f y := by
    ext t; dsimp only [f_shift, u]; rw [sub_add_cancel, hinf_eq]
  rw [hval_eq] at hmod
  obtain ⟨hrate, hucobdd, huliminf, ⟨t_seq, ht_top, hut_lim⟩, hustrong⟩ := hmod
  have hdiff_eq : (fun t ↦ ‖u t - minNormMinimizer f_shift‖) =
      fun t ↦ ‖x t - closestMinimizer f xd‖ := by
    ext t; rw [closestMinimizer_apply]; dsimp only [u, f_shift]; congr 1; abel
  rw [hdiff_eq] at hucobdd huliminf
  have hxsub : Tendsto (fun n ↦ x (t_seq n)) atTop (𝓝 (closestMinimizer f xd)) := by
    have hs := hut_lim.const_add xd
    rw [← closestMinimizer_apply] at hs
    exact hs.congr fun n ↦ by dsimp only [u]; abel
  refine ⟨hrate, hucobdd, huliminf, ⟨t_seq, ht_top, hxsub⟩, fun hcond ↦ ?_⟩
  have hucond : (∃ T ≥ t₀, ∀ t ≥ T, ‖u t‖ < ‖minNormMinimizer f_shift‖) ∨
      (∃ T ≥ t₀, ∀ t ≥ T, ‖minNormMinimizer f_shift‖ ≤ ‖u t‖) := by
    simpa only [closestMinimizer_apply, add_sub_cancel_left, u, f_shift] using hcond
  have hshift := (hustrong hucond).const_add xd
  rw [← closestMinimizer_apply] at hshift
  exact hshift.congr fun t ↦ by dsimp only [u]; abel

end DesiredStateTheory

/-! ### Section 4: Non-smooth `(IPATRE-NS)` convergence theorem -/

section MinNormMinimizerERealDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The canonical minimum-norm global minimizer of an extended-real objective `φ : H → EReal`,
defined via the unit-parameter Moreau envelope `minNormMinimizer (moreauEnv φ 1)`. -/
noncomputable def minNormMinimizerEReal (φ : H → EReal) : H :=
  minNormMinimizer (moreauEnv φ 1)

/-- Definitional characterization of `minNormMinimizerEReal`. -/
theorem minNormMinimizerEReal_def (φ : H → EReal) :
    minNormMinimizerEReal φ = minNormMinimizer (moreauEnv φ 1) := by
  unfold minNormMinimizerEReal
  rfl

end MinNormMinimizerERealDef

section ERealInfimum

/-- For a proper function `φ : H → EReal` (`φ z ≠ ⊥` everywhere and `∃ z₀, φ z₀ ≠ ⊤`), at any
global minimizer `xStar` of `φ` on `univ`, the global infimum `⨅ z : H, φ z` is finite and
satisfies `(⨅ z : H, φ z) = ((φ xStar).toReal : EReal)` and
`(⨅ z : H, φ z).toReal = (φ xStar).toReal`. -/
theorem iInf_eq_coe_toReal_of_isMinOn {H : Type*} {φ : H → EReal} {xStar : H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hmin : IsMinOn φ univ xStar) :
    (⨅ z : H, φ z) = ((φ xStar).toReal : EReal) ∧
      (⨅ z : H, φ z).toReal = (φ xStar).toReal := by
  obtain ⟨z₀, hz₀⟩ := hdom
  have hx_top : φ xStar ≠ ⊤ := ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hmin z₀)
  have hinf : (⨅ z : H, φ z) = φ xStar :=
    le_antisymm (iInf_le φ xStar) (le_iInf fun z ↦ isMinOn_univ_iff.mp hmin z)
  exact ⟨hinf.trans (EReal.coe_toReal hx_top (hbot xStar)).symm, by rw [hinf]⟩

end ERealInfimum

section NonsmoothConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a proper convex lower semicontinuous `φ : H → EReal` with nonempty minimizer set on a
complete real Hilbert space, `minNormMinimizerEReal φ` globally minimizes `φ`. -/
theorem isMinOn_minNormMinimizerEReal {φ : H → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hne : ∃ x₀ : H, IsMinOn φ univ x₀) :
    IsMinOn φ univ (minNormMinimizerEReal φ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_env : (argminSet (moreauEnv φ 1)).Nonempty :=
    ⟨x₀, mem_argminSet_iff.mpr ((isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one).mpr hx₀)⟩
  have hmem := minNormMinimizer_mem (convexOn_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (continuous_moreauEnv hbot hdom hconv hlsc zero_lt_one) hne_env
  rw [minNormMinimizerEReal_def]
  exact (isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one).mp (mem_argminSet_iff.mp hmem)

/-- `minNormMinimizerEReal φ` has norm at most that of every global minimizer `y` of `φ`. -/
theorem norm_minNormMinimizerEReal_le {φ : H → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {y : H} (hy : IsMinOn φ univ y) :
    ‖minNormMinimizerEReal φ‖ ≤ ‖y‖ := by
  rw [minNormMinimizerEReal_def]
  exact norm_minNormMinimizer_le (convexOn_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (continuous_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (mem_argminSet_iff.mpr ((isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one).mpr hy))

/-- Any global minimizer `x` of `φ` of minimum norm coincides with `minNormMinimizerEReal φ`. -/
theorem eq_minNormMinimizerEReal_of_isMinOn_of_norm_le {φ : H → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : IsMinOn φ univ x) (hnorm : ∀ y : H, IsMinOn φ univ y → ‖x‖ ≤ ‖y‖) :
    x = minNormMinimizerEReal φ := by
  rw [minNormMinimizerEReal_def]
  refine eq_minNormMinimizer_of_mem_of_norm_le
    (convexOn_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (continuous_moreauEnv hbot hdom hconv hlsc zero_lt_one)
    (mem_argminSet_iff.mpr ((isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one).mpr hx))
    fun y hy ↦ hnorm y ((isMinOn_moreauEnv_iff hbot hdom hconv hlsc zero_lt_one).mp
      (mem_argminSet_iff.mp hy))

/-- For a proper convex lower semicontinuous `φ : H → EReal` with nonempty minimizer set,
`φ (minNormMinimizerEReal φ)` is finite (`≠ ⊤`). -/
theorem minNormMinimizerEReal_apply_ne_top {φ : H → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hne : ∃ x₀ : H, IsMinOn φ univ x₀) :
    φ (minNormMinimizerEReal φ) ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hdom
  exact ne_top_of_le_ne_top hz₀
    (isMinOn_univ_iff.mp (isMinOn_minNormMinimizerEReal hbot ⟨z₀, hz₀⟩ hconv hlsc hne) z₀)

/-- **Fast convergence and strong convergence of `(IPATRE-NS)` (minimizer-witness form).** Let
`φ : H → EReal` be proper, convex, and lower semicontinuous on a complete real Hilbert space `H`,
let `xStar` be its minimum-norm global minimizer, let `0 < lam`, `3 < α`, and `0 < c`, and let
`x : ℕ → H` satisfy `IsIpatreNsSeq φ lam α c x`. Then:
* for every `s ∈ [1 / 2, 1)`,
  `(φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal = o(k^(-2s))`,
  `‖x k - x (k - 1)‖ = o(k^(-s))`, `‖x k - hilbertProx φ lam (x k)‖ = o(k^(-s))`, and the weighted
  series `∑ k^(2s - 1) ((φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal)`,
  `∑ k^(2s - 1) ‖x k - x (k - 1)‖^2`, and `∑ k^(2s) ‖x k - hilbertProx φ lam (x k)‖^2` converge;
* `fun k ↦ ‖x k - xStar‖` is cobounded under `(· ≥ ·)` along `atTop` with
  `liminf_{k → ∞} ‖x k - xStar‖ = 0` and a strictly monotone subsequence along which
  `x (l n) → xStar` strongly, and `x k → xStar` strongly whenever `x k` eventually stays in
  `B(0, ‖xStar‖)` or in its complement. -/
theorem ipatre_ns_convergence_of_isMinOn {φ : H → EReal} {lam α c : ℝ} {xStar : H} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hlam : 0 < lam) (hα : 3 < α) (hc : 0 < c)
    (hmin : IsMinOn φ univ xStar) (hminNorm : ∀ y, IsMinOn φ univ y → ‖xStar‖ ≤ ‖y‖)
    (hx : IsIpatreNsSeq φ lam α c x) :
    (∀ s ∈ Ico (1 / 2 : ℝ) 1,
      (((fun k : ℕ ↦ (φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal) =o[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * s)))) ∧
        ((fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))) ∧
        ((fun k : ℕ ↦ ‖x k - hilbertProx φ lam (x k)‖) =o[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-s)))) ∧
      (Summable (fun k : ℕ ↦
          (k : ℝ) ^ (2 * s - 1) * ((φ (hilbertProx φ lam (x k))).toReal - (φ xStar).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * ‖x k - x (k - 1)‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s) * ‖x k - hilbertProx φ lam (x k)‖ ^ 2))) ∧
    IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖x k - xStar‖) ∧
    liminf (fun k : ℕ ↦ ‖x k - xStar‖) atTop = 0 ∧
    (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun n ↦ x (l n)) atTop (𝓝 xStar)) ∧
    (((∃ K : ℕ, ∀ k ≥ K, ‖x k‖ < ‖xStar‖) ∨ (∃ K : ℕ, ∀ k ≥ K, ‖xStar‖ ≤ ‖x k‖)) →
      Tendsto x atTop (𝓝 xStar)) := by
  let f : H → ℝ := moreauEnv φ lam
  let g : H → H := fun z ↦ (1 / lam) • (z - hilbertProx φ lam z)
  have hf : ConvexOn ℝ univ f := convexOn_moreauEnv hbot hdom hconv hlsc hlam
  have hg : ∀ z, HasGradientAt f (g z) z := hasGradientAt_moreauEnv hbot hdom hconv hlsc hlam
  have hmin_f : IsMinOn f univ xStar :=
    (isMinOn_moreauEnv_iff hbot hdom hconv hlsc hlam).mpr hmin
  have hminNorm_f : ∀ y, IsMinOn f univ y → ‖xStar‖ ≤ ‖y‖ := fun y hy ↦
    hminNorm y ((isMinOn_moreauEnv_iff hbot hdom hconv hlsc hlam).mp hy)
  have hx_f : IsIpatreSeq g α c x :=
    isIpatreSeq_iff.mpr ((isIpatreNsSeq_iff_ipatre_moreauEnv hbot hdom hconv hlsc hlam).mp hx)
  refine ⟨fun s hs ↦ ?_, ipatre_strong_convergence hα hc hf hg hmin_f hminNorm_f hx_f⟩
  obtain ⟨ho_val, ho_vel, ho_grad, hsum_val, hsum_vel, hsum_grad⟩ :=
    ipatre_convergence_rates hα hc hf hg hmin_f hx_f hs
  exact ⟨⟨isLittleO_prox_excess_of_moreauEnv hbot hdom hconv hlsc hlam hmin ho_val, ho_vel,
      isLittleO_norm_sub_hilbertProx_of_grad hlam ho_grad⟩,
    ⟨summable_prox_excess_of_moreauEnv hbot hdom hconv hlsc hlam hmin hsum_val, hsum_vel,
      summable_norm_sub_hilbertProx_sq_of_grad hlam hsum_grad⟩⟩

/-- **Fast convergence and strong convergence of `(IPATRE-NS)` to the minimum-norm minimizer.** Let
`φ : H → EReal` be proper, convex, and lower semicontinuous with nonempty global minimizer set on a
complete real Hilbert space `H`, let `0 < lam`, `3 < α`, and `0 < c`, and let `x : ℕ → H` satisfy
`IsIpatreNsSeq φ lam α c x`. Then:
* for every `s ∈ [1 / 2, 1)`:
  1. `(φ (hilbertProx φ lam (x k))).toReal - (⨅ z, φ z).toReal = o(k^(-2s))`,
     `‖x k - x (k - 1)‖ = o(k^(-s))`, and `‖x k - hilbertProx φ lam (x k)‖ = o(k^(-s))`;
  2. `∑ k^(2s - 1) ((φ (hilbertProx φ lam (x k))).toReal - (⨅ z, φ z).toReal) < ∞`,
     `∑ k^(2s - 1) ‖x k - x (k - 1)‖^2 < ∞`, and
     `∑ k^(2s) ‖x k - hilbertProx φ lam (x k)‖^2 < ∞`;
* `fun k ↦ ‖x k - minNormMinimizerEReal φ‖` is cobounded under `(· ≥ ·)` along `atTop` with
  `liminf_{k → ∞} ‖x k - minNormMinimizerEReal φ‖ = 0` and a strictly monotone subsequence
  converging strongly to `minNormMinimizerEReal φ`, and `x k` converges strongly to
  `minNormMinimizerEReal φ` whenever `x k` eventually stays strictly inside the open ball
  `B(0, ‖minNormMinimizerEReal φ‖)` or in its complement. -/
theorem ipatre_ns_convergence {φ : H → EReal} {lam α c : ℝ} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hne : ∃ x₀ : H, IsMinOn φ univ x₀)
    (hlam : 0 < lam) (hα : 3 < α) (hc : 0 < c)
    (hx : IsIpatreNsSeq φ lam α c x) :
    (∀ s ∈ Ico (1 / 2 : ℝ) 1,
      (((fun k : ℕ ↦ (φ (hilbertProx φ lam (x k))).toReal - (⨅ z : H, φ z).toReal) =o[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * s)))) ∧
        ((fun k : ℕ ↦ ‖x k - x (k - 1)‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))) ∧
        ((fun k : ℕ ↦ ‖x k - hilbertProx φ lam (x k)‖) =o[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-s)))) ∧
      (Summable (fun k : ℕ ↦
          (k : ℝ) ^ (2 * s - 1) *
            ((φ (hilbertProx φ lam (x k))).toReal - (⨅ z : H, φ z).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * ‖x k - x (k - 1)‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s) * ‖x k - hilbertProx φ lam (x k)‖ ^ 2))) ∧
    IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖x k - minNormMinimizerEReal φ‖) ∧
    liminf (fun k : ℕ ↦ ‖x k - minNormMinimizerEReal φ‖) atTop = 0 ∧
    (∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun n ↦ x (l n)) atTop (𝓝 (minNormMinimizerEReal φ))) ∧
    (((∃ K : ℕ, ∀ k ≥ K, ‖x k‖ < ‖minNormMinimizerEReal φ‖) ∨
      (∃ K : ℕ, ∀ k ≥ K, ‖minNormMinimizerEReal φ‖ ≤ ‖x k‖)) →
      Tendsto x atTop (𝓝 (minNormMinimizerEReal φ))) := by
  have hmin := isMinOn_minNormMinimizerEReal hbot hdom hconv hlsc hne
  have hminNorm : ∀ y, IsMinOn φ univ y → ‖minNormMinimizerEReal φ‖ ≤ ‖y‖ :=
    fun _ hy ↦ norm_minNormMinimizerEReal_le hbot hdom hconv hlsc hy
  rw [(iInf_eq_coe_toReal_of_isMinOn hbot hdom hmin).2]
  exact ipatre_ns_convergence_of_isMinOn hbot hdom hconv hlsc hlam hα hc hmin hminNorm hx

/-- Objective value convergence rate across the full open interval `s ∈ (0, 1)` for `(IPATRE-NS)`:
for `0 < lam`, `3 < α`, `0 < c`, and any `s ∈ Ioo (0 : ℝ) 1`,
`(φ (hilbertProx φ lam (x k))).toReal - (⨅ z : H, φ z).toReal = o(k ^ (-2 * s))`. -/
theorem ipatre_ns_value_rate_Ioo {φ : H → EReal} {lam α c s : ℝ} {x : ℕ → H}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : ∃ z₀, φ z₀ ≠ ⊤)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hne : ∃ x₀ : H, IsMinOn φ univ x₀)
    (hlam : 0 < lam) (hα : 3 < α) (hc : 0 < c)
    (hx : IsIpatreNsSeq φ lam α c x) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (fun k : ℕ ↦ (φ (hilbertProx φ lam (x k))).toReal - (⨅ z : H, φ z).toReal) =o[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * s))) := by
  have h1 := ((ipatre_ns_convergence hbot hdom hconv hlsc hne hlam hα hc hx).1 (max s (1 / 2))
    ⟨le_max_right s (1 / 2), max_lt hs.2 (by norm_num)⟩).1.1
  refine h1.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (by linarith [le_max_left s (1 / 2 : ℝ)])

end NonsmoothConvergence

end Papers.arxiv_2104_11987
