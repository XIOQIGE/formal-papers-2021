module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00962.Defs
public import Papers.arxiv_2106_00962.ConvergentDynamics
public import Papers.arxiv_2106_00962.RegularizedJacobian

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform Convergence of the Regularized Nonlinear Damping System and Numerical Benchmarks

Formalization of Section 3 (`\label{sec:3}`, lines 387–398) and Section 3.1 (`\label{sec:3:sub:1}`,
Figures 4–5) of Michael Ruderman, *"Convergent dynamics of optimal nonlinear damping control"*
(`arXiv:2106.00962v1`), proved under standard Lean axioms.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2106_00962

/-! ### Repulsion from `e₂ = 0` and uniform Lyapunov stability -/

/-- At zero velocity error `e₂ = 0`, the regularized acceleration reduces to `-k * e₁`. -/
theorem regularizedNonlinearDampingAccel_zero_vel (k μ e₁ : ℝ) :
    regularizedNonlinearDampingAccel k μ e₁ 0 = -k * e₁ := by
  simp [regularizedNonlinearDampingAccel_apply]

/-- For `k > 0` and `e₁ ≠ 0`, the acceleration at `e₂ = 0` is nonzero (repulsion from `e₂ = 0`). -/
theorem regularizedNonlinearDampingAccel_zero_vel_ne_zero {k : ℝ} (hk : 0 < k) (μ : ℝ)
    {e₁ : ℝ} (he₁ : e₁ ≠ 0) :
    regularizedNonlinearDampingAccel k μ e₁ 0 ≠ 0 := by
  rw [regularizedNonlinearDampingAccel_zero_vel]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hk)) he₁

/-- For `k > 0`, the origin `(0, 0)` is the unique equilibrium of the regularized vector field. -/
theorem regularizedNonlinearDampingField_eq_zero_iff {k : ℝ} (hk : 0 < k) (μ : ℝ) (e : ℝ × ℝ) :
    regularizedNonlinearDampingField k μ e = (0, 0) ↔ e = (0, 0) := by
  rw [regularizedNonlinearDampingField_def, Prod.mk.injEq, Prod.ext_iff]
  refine ⟨fun ⟨he2, ha⟩ ↦ ⟨?_, he2⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rw [he2, regularizedNonlinearDampingAccel_zero_vel] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by linarith)

private lemma hasDerivAt_fst_comp {f : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f p t) :
    HasDerivAt (fun s ↦ (f s).1) p.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_snd_comp {f : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f p t) :
    HasDerivAt (fun s ↦ (f s).2) p.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf

private theorem eq_zero_of_hasDerivAt_smul_field_of_snd_eq_zero {k μ t₀ c : ℝ} (hk : 0 < k)
    (hc : c ≠ 0) {e : ℝ → ℝ × ℝ}
    (he : ∀ t ≥ t₀, HasDerivAt e (c • regularizedNonlinearDampingField k μ (e t)) t)
    (hvel : ∀ t ≥ t₀, (e t).2 = 0) :
    ∀ t ≥ t₀, e t = (0, 0) := by
  intro t ht
  have h2_ode : HasDerivWithinAt (fun s ↦ (e s).2)
      (c * regularizedNonlinearDampingAccel k μ (e t).1 (e t).2) (Ici t) t := by
    simpa [Function.comp_def, smul_eq_mul, regularizedNonlinearDampingField_snd] using
      (hasFDerivAt_snd.comp_hasDerivAt t (he t ht)).hasDerivWithinAt
  have h2_zero : HasDerivWithinAt (fun s ↦ (e s).2) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr
      (fun s hs ↦ hvel s (le_trans ht hs)) (hvel t ht)
  have hEq := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) h2_ode h2_zero
  rw [hvel t ht, regularizedNonlinearDampingAccel_zero_vel] at hEq
  have he1 : (e t).1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hc)).resolve_left (by linarith)
  exact Prod.ext he1 (hvel t ht)

/-- Any forward trajectory confined to `e₂ = 0` must be identically `(0, 0)`. -/
theorem eq_zero_of_hasDerivAt_regularizedNonlinearDampingField_of_snd_eq_zero {k μ t₀ : ℝ}
    (hk : 0 < k) {e : ℝ → ℝ × ℝ}
    (he : ∀ t ≥ t₀, HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t)
    (hvel : ∀ t ≥ t₀, (e t).2 = 0) :
    ∀ t ≥ t₀, e t = (0, 0) :=
  eq_zero_of_hasDerivAt_smul_field_of_snd_eq_zero hk one_ne_zero
    (fun t ht ↦ by simpa using he t ht) hvel

/-- Along any forward solution with `μ > 0`, the quadratic energy is antitone on `[t₀, ∞)`. -/
theorem regularizedDampingEnergy_antitoneOn {k μ t₀ : ℝ} (hμ : 0 < μ) {e : ℝ → ℝ × ℝ}
    (he : ∀ t ≥ t₀, HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t) :
    AntitoneOn (fun t ↦ regularizedDampingEnergy k (e t)) (Ici t₀) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (fun t ht ↦ (hasDerivAt_regularizedDampingEnergy (he t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_regularizedDampingEnergy
      (he t (le_of_lt (by simpa [interior_Ici] using ht)))).hasDerivWithinAt)
    (fun t _ ↦ regularizedDampingEnergyRate_nonpos hμ (e t).1 (e t).2)

/-- Along any forward solution with `μ > 0`, the energy never exceeds its initial value. -/
theorem regularizedDampingEnergy_le_initial {k μ t₀ : ℝ} (hμ : 0 < μ) {e : ℝ → ℝ × ℝ}
    (he : ∀ t ≥ t₀, HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    regularizedDampingEnergy k (e t) ≤ regularizedDampingEnergy k (e t₀) :=
  regularizedDampingEnergy_antitoneOn hμ he le_rfl ht ht

private theorem min_mul_norm_sq_le_energy {k : ℝ} (hk : 0 < k) (e : ℝ × ℝ) :
    (min k 1 / 2) * ‖e‖ ^ 2 ≤ regularizedDampingEnergy k e := by
  rw [regularizedDampingEnergy_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |e.1| |e.2| with hmax | hmax <;> rw [hmax, sq_abs]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left k 1) (sq_nonneg e.1), sq_nonneg e.2]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_right k 1) (sq_nonneg e.2), sq_nonneg e.1]

private theorem energy_le_add_one_mul_norm_sq {k : ℝ} (hk : 0 < k) (e : ℝ × ℝ) :
    regularizedDampingEnergy k e ≤ ((k + 1) / 2) * ‖e‖ ^ 2 := by
  rw [regularizedDampingEnergy_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : e.1 ^ 2 ≤ (max |e.1| |e.2|) ^ 2 := by
    rw [← sq_abs e.1]
    exact sq_le_sq' (by linarith [abs_nonneg e.1, le_max_left |e.1| |e.2|]) (le_max_left _ _)
  have h2 : e.2 ^ 2 ≤ (max |e.1| |e.2|) ^ 2 := by
    rw [← sq_abs e.2]
    exact sq_le_sq' (by linarith [abs_nonneg e.2, le_max_right |e.1| |e.2|]) (le_max_right _ _)
  nlinarith

/-- Coercivity bound: sublevel sets of the quadratic energy `V(e) ≤ C` are bounded in norm. -/
theorem norm_le_of_regularizedDampingEnergy_le {k C : ℝ} (hk : 0 < k) {e : ℝ × ℝ}
    (hV : regularizedDampingEnergy k e ≤ C) :
    ‖e‖ ≤ Real.sqrt (2 * C / min k 1) := by
  have hm : 0 < min k 1 := lt_min hk zero_lt_one
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hm).mpr
    (by linarith [min_mul_norm_sq_le_energy hk e]))

/-- Uniform Lyapunov stability of the origin for the regularized planar system. -/
theorem uniformLyapunovStable_regularizedNonlinearDampingField {k μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t₀ : ℝ) (e : ℝ → ℝ × ℝ),
      (∀ t ≥ t₀, HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t) →
        ‖e t₀‖ < δ → ∀ t ≥ t₀, ‖e t‖ < ε := by
  intro ε hε
  have hm : 0 < min k 1 := lt_min hk zero_lt_one
  have hk1 : 0 < k + 1 := by linarith
  refine ⟨ε * Real.sqrt (min k 1 / (k + 1)), by positivity, fun t₀ e he hinit t ht ↦ ?_⟩
  have hinit_sq : ‖e t₀‖ ^ 2 < (ε * Real.sqrt (min k 1 / (k + 1))) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (e t₀)]) hinit
  have hδ_sq : (ε * Real.sqrt (min k 1 / (k + 1))) ^ 2 = ε ^ 2 * (min k 1 / (k + 1)) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hm) (le_of_lt hk1))]
  have hstep : ((k + 1) / 2) * (ε ^ 2 * (min k 1 / (k + 1))) = (min k 1 / 2) * ε ^ 2 := by
    field_simp [ne_of_gt hk1]
  have hcomb : (min k 1 / 2) * ‖e t‖ ^ 2 < (min k 1 / 2) * ε ^ 2 := by
    nlinarith [min_mul_norm_sq_le_energy hk (e t), regularizedDampingEnergy_le_initial hμ he ht,
      energy_le_add_one_mul_norm_sq hk (e t₀), hinit_sq, hδ_sq, hstep]
  have hsq_lt : ‖e t‖ ^ 2 < ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (e t)]

/-! ### Forward LaSalle convergence and full Demidovich uniform convergence -/

private theorem isBounded_sublevel_energy {k C : ℝ} (hk : 0 < k) :
    Bornology.IsBounded {y : ℝ × ℝ | regularizedDampingEnergy k y ≤ C} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  exact ⟨Real.sqrt (2 * C / min k 1), fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_le_of_regularizedDampingEnergy_le hk hy⟩

private theorem continuous_dissipationRate {μ : ℝ} (hμ : 0 < μ) :
    Continuous (fun y : ℝ × ℝ ↦ |y.2| ^ 3 / (|y.1| + μ)) :=
  ((continuous_abs.comp continuous_snd).pow 3).div
    ((continuous_abs.comp continuous_fst).add continuous_const)
    fun y ↦ regularizedDampingDenom_ne_zero hμ y.1

private theorem snd_eq_zero_of_dissipation_eq_zero {μ : ℝ} (hμ : 0 < μ) {y : ℝ × ℝ}
    (h : |y.2| ^ 3 / (|y.1| + μ) = 0) : y.2 = 0 :=
  abs_eq_zero.mp (eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp h).resolve_right
    (regularizedDampingDenom_ne_zero hμ y.1)))

private theorem antitone_energy_of_global {k μ : ℝ} (hμ : 0 < μ) {p : ℝ → ℝ × ℝ}
    (hp : ∀ u : ℝ, HasDerivAt p (regularizedNonlinearDampingField k μ (p u)) u) :
    Antitone (fun u ↦ regularizedDampingEnergy k (p u)) :=
  antitone_of_deriv_nonpos
    (fun u ↦ (hasDerivAt_regularizedDampingEnergy (hp u)).differentiableAt)
    (fun u ↦ by
      rw [(hasDerivAt_regularizedDampingEnergy (hp u)).deriv]
      exact regularizedDampingEnergyRate_nonpos hμ (p u).1 (p u).2)

/-- Global forward convergence to `(0, 0)` of every forward solution of the regularized planar
system via LaSalle's invariance principle. -/
theorem tendsto_zero_of_hasDerivAt_regularizedNonlinearDampingField {k μ t₀ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) {e : ℝ → ℝ × ℝ}
    (he : ∀ t ≥ t₀, HasDerivAt e (regularizedNonlinearDampingField k μ (e t)) t) :
    Tendsto e atTop (𝓝 (0, 0)) := by
  let x : ℝ → ℝ × ℝ := fun s ↦ e (t₀ + s)
  have hx : ∀ s ≥ 0, HasDerivAt x (regularizedNonlinearDampingField k μ (x s)) s := fun s hs ↦ by
    have hshift : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    have he_at : HasDerivAt e (regularizedNonlinearDampingField k μ (x s)) (t₀ + s) :=
      he (t₀ + s) (by linarith)
    have he1 : HasDerivAt (fun u ↦ (e u).1) (regularizedNonlinearDampingField k μ (x s)).1
        (t₀ + s) :=
      HasFDerivAt.comp_hasDerivAt (t₀ + s)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x s)) he_at
    have he2 : HasDerivAt (fun u ↦ (e u).2) (regularizedNonlinearDampingField k μ (x s)).2
        (t₀ + s) :=
      HasFDerivAt.comp_hasDerivAt (t₀ + s)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x s)) he_at
    exact ((he1.comp s hshift).congr_deriv (mul_one _)).prodMk
      ((he2.comp s hshift).congr_deriv (mul_one _))
  have hlim : Tendsto x atTop (𝓝 (0, 0)) := by
    refine ODE.tendsto_of_lasalle_of_isBounded
      (continuous_regularizedNonlinearDampingField k hμ) hx
      (continuous_regularizedDampingEnergy k) (isBounded_sublevel_energy hk)
      (continuous_dissipationRate hμ)
      (fun y ↦ div_nonneg (by positivity) (le_of_lt (regularizedDampingDenom_pos hμ y.1)))
      (vd := fun s ↦ -(|(x s).2| ^ 3 / (|(x s).1| + μ)))
      (fun s hs ↦ ?_) (fun _ _ ↦ le_rfl)
      (fun z hz hz_in ↦ eq_zero_of_hasDerivAt_regularizedNonlinearDampingField_of_snd_eq_zero hk hz
        fun s hs ↦ snd_eq_zero_of_dissipation_eq_zero hμ (hz_in s hs).2)
    have hd := hasDerivAt_regularizedDampingEnergy (hx s hs)
    rw [regularizedDampingEnergyRate_eq_neg_abs_cube, neg_div] at hd
    exact hd.hasDerivWithinAt
  have hcomp := hlim.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  simpa [x, Function.comp_def, add_sub_cancel] using hcomp

private theorem norm_finTwo_eq_norm_prod (v : Fin 2 → ℝ) : ‖v‖ = ‖(v 0, v 1)‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i; fin_cases i
    · exact le_max_left ‖v 0‖ ‖v 1‖
    · exact le_max_right ‖v 0‖ ‖v 1‖
  · exact max_le (norm_le_pi_norm v 0) (norm_le_pi_norm v 1)

/-- Coordinate-pair form of a `Fin 2 → ℝ` forward solution of the regularized system. -/
theorem hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
    {k μ t₀ : ℝ} {e : ℝ → (Fin 2 → ℝ)}
    (he : IsNonautForwardSolution (regularizedNonlinearDampingVecField k μ) t₀ e) :
    ∀ t ≥ t₀, HasDerivAt (fun s ↦ (e s 0, e s 1))
      (regularizedNonlinearDampingField k μ (e t 0, e t 1)) t := by
  intro t ht
  have hpi := hasDerivAt_pi.mp (he t ht)
  have h0 : HasDerivAt (fun s ↦ e s 0) (e t 1) t := by
    simpa [regularizedNonlinearDampingVecField_apply_zero] using hpi 0
  have h1 : HasDerivAt (fun s ↦ e s 1)
      (regularizedNonlinearDampingAccel k μ (e t 0) (e t 1)) t := by
    simpa [regularizedNonlinearDampingVecField_apply_one] using hpi 1
  exact h0.prodMk h1

/-- Every forward solution of the `Fin 2 → ℝ` regularized system converges to `0`. -/
theorem tendsto_zero_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
    {k μ t₀ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {e : ℝ → (Fin 2 → ℝ)}
    (he : IsNonautForwardSolution (regularizedNonlinearDampingVecField k μ) t₀ e) :
    Tendsto e atTop (𝓝 0) := by
  have hpair := tendsto_zero_of_hasDerivAt_regularizedNonlinearDampingField hk hμ
    (hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField he)
  have hnorm : Tendsto (fun s ↦ ‖(e s 0, e s 1)‖) atTop (𝓝 0) := by
    simpa [norm_zero] using hpair.norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_finTwo_eq_norm_prod] using hnorm

/-- The zero trajectory is globally asymptotically stable for the regularized system. -/
theorem isGloballyAsymptoticallyStableNonautSolution_zero_regularizedNonlinearDampingVecField
    {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) :
    IsGloballyAsymptoticallyStableNonautSolution (regularizedNonlinearDampingVecField k μ)
      (fun _ ↦ 0) := by
  rw [isGloballyAsymptoticallyStableNonautSolution_iff]
  refine ⟨fun ε hε ↦ ?_, fun t₀ e he ↦ by
    simpa only [sub_zero] using
      tendsto_zero_of_isNonautForwardSolution_regularizedNonlinearDampingVecField hk hμ he⟩
  obtain ⟨δ, hδ, hstab⟩ := uniformLyapunovStable_regularizedNonlinearDampingField hk hμ ε hε
  refine ⟨δ, hδ, fun t₀ e he hinit t ht ↦ ?_⟩
  rw [sub_zero, norm_finTwo_eq_norm_prod] at hinit ⊢
  exact hstab t₀ (fun s ↦ (e s 0, e s 1))
    (hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField he) hinit t ht

/-- The zero trajectory is a Demidovich limit solution of the regularized system. -/
theorem isDemidovichLimitSolution_zero_regularizedNonlinearDampingVecField
    {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) :
    IsDemidovichLimitSolution (regularizedNonlinearDampingVecField k μ) (fun _ ↦ 0) := by
  rw [isDemidovichLimitSolution_iff, isBoundedNonautGlobalSolution_iff, isNonautGlobalSolution_iff]
  refine ⟨⟨fun t ↦ by
      simpa [regularizedNonlinearDampingVecField_zero] using hasDerivAt_const t (0 : Fin 2 → ℝ),
    0, le_rfl, fun _ ↦ by simp⟩,
    isGloballyAsymptoticallyStableNonautSolution_zero_regularizedNonlinearDampingVecField hk hμ⟩

/-- The regularized error system is Demidovich convergent for all `k > 0, μ > 0`. -/
theorem isConvergentSystem_regularizedNonlinearDampingVecField {k μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) :
    IsConvergentSystem (regularizedNonlinearDampingVecField k μ) :=
  ⟨fun _ ↦ 0, isDemidovichLimitSolution_zero_regularizedNonlinearDampingVecField hk hμ⟩

/-- Uniqueness of bounded global solutions on `(-∞, ∞)` via backward-time LaSalle invariance:
every bounded global solution of the regularized system is identically `0`. -/
theorem eq_zero_of_isBoundedNonautGlobalSolution_regularizedNonlinearDampingVecField
    {k μ : ℝ} (hk : 0 < k) (hμ : 0 < μ) {e : ℝ → (Fin 2 → ℝ)}
    (he : IsBoundedNonautGlobalSolution (regularizedNonlinearDampingVecField k μ) e) :
    e = fun _ ↦ 0 := by
  rcases he with ⟨hglob, M, hM, hbound⟩
  let p : ℝ → ℝ × ℝ := fun t ↦ (e t 0, e t 1)
  have hp : ∀ t : ℝ, HasDerivAt p (regularizedNonlinearDampingField k μ (p t)) t := fun t ↦
    hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
      (hglob.isNonautForwardSolution t) t le_rfl
  let L₀ : ℝ := ((k + 1) / 2) * M ^ 2 + 1
  have hp_lt : ∀ t : ℝ, regularizedDampingEnergy k (p t) < L₀ := fun t ↦ by
    have hnorm : ‖p t‖ ≤ M := by rw [← norm_finTwo_eq_norm_prod (e t)]; exact hbound t
    have hsq : ‖p t‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg (p t)]) hnorm
    have hmul : ((k + 1) / 2) * ‖p t‖ ^ 2 ≤ ((k + 1) / 2) * M ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    have hE := energy_le_add_one_mul_norm_sq hk (p t)
    dsimp only [L₀]
    linarith
  let f_rev : ℝ × ℝ → ℝ × ℝ := fun y ↦ -regularizedNonlinearDampingField k μ y
  let q : ℝ → ℝ × ℝ := fun s ↦ p (-s)
  let V_rev : ℝ × ℝ → ℝ := fun y ↦ |L₀ - regularizedDampingEnergy k y|
  have hq : ∀ s ≥ 0, HasDerivAt q (f_rev (q s)) s := fun s _ ↦ by
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
    have h1 := ((hasDerivAt_fst_comp (hp (-s))).comp s hneg).congr_deriv (by
      change (regularizedNonlinearDampingField k μ (p (-s))).1 * (-1) =
        (-regularizedNonlinearDampingField k μ (q s)).1
      simp [q])
    have h2 := ((hasDerivAt_snd_comp (hp (-s))).comp s hneg).congr_deriv (by
      change (regularizedNonlinearDampingField k μ (p (-s))).2 * (-1) =
        (-regularizedNonlinearDampingField k μ (q s)).2
      simp [q])
    exact h1.prodMk h2
  have hbdd_rev : Bornology.IsBounded {y : ℝ × ℝ | V_rev y ≤ V_rev (q 0)} :=
    (isBounded_sublevel_energy (k := k) (C := L₀ + V_rev (q 0)) hk).subset fun y hy ↦ by
      have habs : regularizedDampingEnergy k y - L₀ ≤ |L₀ - regularizedDampingEnergy k y| := by
        rw [abs_sub_comm]; exact le_abs_self _
      change |L₀ - regularizedDampingEnergy k y| ≤ V_rev (q 0) at hy
      change regularizedDampingEnergy k y ≤ L₀ + V_rev (q 0)
      linarith
  have hq_lim : Tendsto q atTop (𝓝 (0, 0)) := by
    refine ODE.tendsto_of_lasalle_of_isBounded
      (continuous_regularizedNonlinearDampingField k hμ).neg hq
      (continuous_const.sub (continuous_regularizedDampingEnergy k)).abs hbdd_rev
      (continuous_dissipationRate hμ)
      (fun y ↦ div_nonneg (by positivity) (le_of_lt (regularizedDampingDenom_pos hμ y.1)))
      (vd := fun s ↦ -(|(q s).2| ^ 3 / (|(q s).1| + μ)))
      (fun s _ ↦ ?_) (fun _ _ ↦ le_rfl)
      (fun z hz hz_in ↦ eq_zero_of_hasDerivAt_smul_field_of_snd_eq_zero hk (c := -1) (by norm_num)
        (fun s hs ↦ by simpa [f_rev] using hz s hs)
        (fun s hs ↦ snd_eq_zero_of_dissipation_eq_zero hμ (hz_in s hs).2))
    have hfun : ∀ u : ℝ,
        ((fun x ↦ |L₀ - regularizedDampingEnergy k x|) ∘ q) u =
          L₀ - regularizedDampingEnergy k (p (-u)) :=
      fun u ↦ abs_of_pos (sub_pos.mpr (hp_lt (-u)))
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
    have hE_neg : HasDerivAt (fun u ↦ regularizedDampingEnergy k (p (-u)))
        (-(regularizedDampingEnergyRate μ (p (-s)).1 (p (-s)).2)) s := by
      have hc := (hasDerivAt_regularizedDampingEnergy (hp (-s))).comp s hneg
      change HasDerivAt (fun u ↦ regularizedDampingEnergy k (p (-u))) _ s
      exact hc.congr_deriv (by ring)
    have hderiv : HasDerivWithinAt (fun u ↦ L₀ - regularizedDampingEnergy k (p (-u)))
        (-(|(q s).2| ^ 3 / (|(q s).1| + μ))) (Ici s) s := by
      have hsub : HasDerivAt (fun u ↦ L₀ - regularizedDampingEnergy k (p (-u)))
          (-(|(q s).2| ^ 3 / (|(q s).1| + μ))) s :=
        ((hasDerivAt_const s L₀).sub hE_neg).congr_deriv (by
          rw [zero_sub, neg_neg, regularizedDampingEnergyRate_eq_neg_abs_cube, neg_div])
      exact hsub.hasDerivWithinAt
    exact hderiv.congr (fun u _ ↦ hfun u) (hfun s)
  have hV_lim : Tendsto (fun s ↦ regularizedDampingEnergy k (p (-s))) atTop (𝓝 0) := by
    have hcont := (continuous_regularizedDampingEnergy k).tendsto (0, 0)
    rw [regularizedDampingEnergy_zero] at hcont
    exact hcont.comp hq_lim
  have hanti : Antitone (fun u ↦ regularizedDampingEnergy k (p u)) :=
    antitone_energy_of_global hμ hp
  funext t
  have hle0 : regularizedDampingEnergy k (p t) ≤ 0 := by
    refine ge_of_tendsto hV_lim (eventually_atTop.mpr ⟨-t, fun s hs ↦ ?_⟩)
    exact hanti (show -s ≤ t by linarith)
  have hp0 : p t = (0, 0) := (regularizedDampingEnergy_eq_zero_iff hk (p t)).mp
    (le_antisymm hle0 (regularizedDampingEnergy_nonneg (le_of_lt hk) (p t)))
  ext i; fin_cases i
  · exact congrArg Prod.fst hp0
  · exact congrArg Prod.snd hp0

/-- Full Demidovich uniform convergence of the regularized error system (Section 3, line 394):
the origin `0` is a Demidovich limit solution and the unique bounded global solution on `ℝ`. -/
theorem isUniformlyConvergentSystem_regularizedNonlinearDampingVecField {k μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) :
    IsUniformlyConvergentSystem (regularizedNonlinearDampingVecField k μ) :=
  ⟨fun _ ↦ 0, isDemidovichLimitSolution_zero_regularizedNonlinearDampingVecField hk hμ,
    fun _ he ↦ eq_zero_of_isBoundedNonautGlobalSolution_regularizedNonlinearDampingVecField
      hk hμ he⟩

/-- Any global solution of the regularized system with identically zero velocity error is `0`. -/
theorem eq_zero_of_isNonautGlobalSolution_regularizedNonlinearDampingVecField_of_vel_eq_zero
    {k μ : ℝ} (hk : 0 < k) {e : ℝ → (Fin 2 → ℝ)}
    (he : IsNonautGlobalSolution (regularizedNonlinearDampingVecField k μ) e)
    (hvel : ∀ t, e t 1 = 0) :
    e = fun _ ↦ 0 := by
  funext t
  have hp0 := eq_zero_of_hasDerivAt_regularizedNonlinearDampingField_of_snd_eq_zero hk
    (hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
      (he.isNonautForwardSolution t)) (fun s _ ↦ hvel s) t le_rfl
  ext i; fin_cases i
  · exact congrArg Prod.fst hp0
  · exact congrArg Prod.snd hp0

/-- Any global solution of the regularized system with constant quadratic energy is `0`. -/
theorem eq_zero_of_isNonautGlobalSolution_regularizedNonlinearDampingVecField_of_energy_const
    {k μ C : ℝ} (hk : 0 < k) (hμ : 0 < μ) {e : ℝ → (Fin 2 → ℝ)}
    (he : IsNonautGlobalSolution (regularizedNonlinearDampingVecField k μ) e)
    (hC : ∀ t, regularizedDampingEnergy k (e t 0, e t 1) = C) :
    e = fun _ ↦ 0 := by
  refine eq_zero_of_isNonautGlobalSolution_regularizedNonlinearDampingVecField_of_vel_eq_zero
    hk he fun t ↦ ?_
  have hd := hasDerivAt_regularizedDampingEnergy
    (hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
      (he.isNonautForwardSolution t) t le_rfl)
  have hconst : HasDerivAt (fun s ↦ regularizedDampingEnergy k (e s 0, e s 1)) 0 t := by
    rw [show (fun s ↦ regularizedDampingEnergy k (e s 0, e s 1)) = fun _ ↦ C from funext hC]
    exact hasDerivAt_const t C
  exact (regularizedDampingEnergyRate_eq_zero_iff hμ (e t 0) (e t 1)).mp (hd.unique hconst)

/-- Any periodic global solution of the regularized system with period `T > 0` is `0`. -/
theorem eq_zero_of_isNonautGlobalSolution_regularizedNonlinearDampingVecField_of_periodic
    {k μ T : ℝ} (hk : 0 < k) (hμ : 0 < μ) (hT : 0 < T) {e : ℝ → (Fin 2 → ℝ)}
    (he : IsNonautGlobalSolution (regularizedNonlinearDampingVecField k μ) e)
    (hper : ∀ t, e (t + T) = e t) :
    e = fun _ ↦ 0 := by
  have hanti := antitone_energy_of_global (k := k) hμ (p := fun u ↦ (e u 0, e u 1)) fun u ↦
    hasDerivAt_pair_of_isNonautForwardSolution_regularizedNonlinearDampingVecField
      (he.isNonautForwardSolution u) u le_rfl
  have hper_nat : ∀ (n : ℕ) (t : ℝ), e (t + (n : ℝ) * T) = e t := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih => intro t; push_cast; rw [add_mul, one_mul, ← add_assoc, hper, ih]
  refine eq_zero_of_isNonautGlobalSolution_regularizedNonlinearDampingVecField_of_energy_const
    (C := regularizedDampingEnergy k (e 0 0, e 0 1)) hk hμ he fun t ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (t / T)
  obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
  have htm : t ≤ (m : ℝ) * T := le_of_lt ((div_lt_iff₀ hT).mp hm)
  have htn : 0 ≤ t + (n : ℝ) * T := by linarith [(div_lt_iff₀ hT).mp hn]
  exact le_antisymm (by simpa [hper_nat n t] using hanti htn)
    (by have h0m : e ((m : ℝ) * T) = e 0 := by simpa using hper_nat m 0
        simpa [h0m] using hanti htm)

/-- Demidovich's uniform negative-definiteness criterion (Theorem 1) does not hold for the
regularized Jacobian because `J(k, μ, e₁, 0) = 0`. -/
theorem not_isUniformlyNegDefDemidovich_regularizedNonlinearDampingJacobian (k μ : ℝ) :
    ¬ IsUniformlyNegDefDemidovich (regularizedDampingMatrixP k)
        (fun x _ ↦ regularizedNonlinearDampingJacobian k μ (x 0) (x 1)) := by
  rw [isUniformlyNegDefDemidovich_iff]
  rintro ⟨c, hc, hle⟩
  have h0 := hle ![1, 0] 0 ![1, 0]
  have hJ : ![1, 0] ⬝ᵥ demidovichMatrix (regularizedDampingMatrixP k)
      (regularizedNonlinearDampingJacobian k μ 1 0) *ᵥ ![1, 0] = 0 := by
    rw [← regularizedDampingDemidovichJ_def]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    rw [norm_finTwo_eq_norm_prod]; simp [Prod.norm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hJ, hnorm, one_pow, mul_one] at h0
  linarith

/-! ### Global `C¹` tracking with finite transient phase `t ≤ τ` -/

/-- Global asymptotic tracking of any `C¹` reference `r` with finite transient phase `t ≤ τ` and
constant steady velocity `r_dot t = v_ref` for `t > τ`. -/
theorem tendsto_trackingErrorState_of_eventually_steady {k μ t₀ τ v_ref : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) {x₁ x₂ r r_dot : ℝ → ℝ}
    (hx₁ : ∀ t ≥ t₀, HasDerivAt x₁ (x₂ t) t)
    (hx₂ : ∀ t ≥ t₀, HasDerivAt x₂
      (regularizedNonlinearDampingAccel k μ (x₁ t - r t) (x₂ t - r_dot t)) t)
    (hr : ∀ t ≥ t₀, HasDerivAt r (r_dot t) t) (hsteady : ∀ t > τ, r_dot t = v_ref) :
    Tendsto (trackingErrorState x₁ x₂ r r_dot) atTop (𝓝 (0, 0)) :=
  tendsto_zero_of_hasDerivAt_regularizedNonlinearDampingField hk hμ (t₀ := max t₀ τ + 1)
    fun t ht ↦ hasDerivAt_trackingErrorState_of_eventually_steady hx₁ hx₂ hr hsteady t (by linarith)

/-! ### Section 3.1 numerical benchmarks (Figures 4 and 5) -/

/-- Benchmark proportional gain `k = 100` (Section 3.1). -/
def benchmarkGainK : ℝ := 100

/-- Definitional expansion of `benchmarkGainK`. -/
theorem benchmarkGainK_def : benchmarkGainK = 100 := rfl

/-- Benchmark regularization parameter `μ = 0.0001` (Section 3.1). -/
noncomputable def benchmarkRegMu : ℝ := 1 / 10000

/-- Definitional expansion of `benchmarkRegMu`. -/
theorem benchmarkRegMu_def : benchmarkRegMu = 1 / 10000 := rfl

/-- The benchmark parameters satisfy `μ < k`. -/
theorem benchmarkRegMu_lt_benchmarkGainK : benchmarkRegMu < benchmarkGainK := by
  rw [benchmarkRegMu_def, benchmarkGainK_def]; norm_num

/-- The Section 3.1 benchmark system `(k = 100, μ = 0.0001)` is uniformly convergent. -/
theorem isUniformlyConvergentSystem_benchmarkRegularizedNonlinearDamping :
    IsUniformlyConvergentSystem
      (regularizedNonlinearDampingVecField benchmarkGainK benchmarkRegMu) :=
  isUniformlyConvergentSystem_regularizedNonlinearDampingVecField
    (by rw [benchmarkGainK_def]; norm_num) (by rw [benchmarkRegMu_def]; norm_num)

/-- The five initial states of Figure 4: `(0.5, 50), (0.1, 20), (1, 0), (1.5, -30), (0.3, -20)`. -/
noncomputable def fig4InitialStates : Fin 5 → ℝ × ℝ :=
  ![(1 / 2, 50), (1 / 10, 20), (1, 0), (3 / 2, -30), (3 / 10, -20)]

/-- Definitional expansion of `fig4InitialStates`. -/
theorem fig4InitialStates_def :
    fig4InitialStates = ![(1 / 2, 50), (1 / 10, 20), (1, 0), (3 / 2, -30), (3 / 10, -20)] := rfl

/-- Linear ramp reference `r(t) = t` of Figure 4. -/
def linearRampReference (t : ℝ) : ℝ := t

/-- Definitional expansion of `linearRampReference`. -/
theorem linearRampReference_def : linearRampReference = fun t : ℝ ↦ t := rfl

/-- Pointwise evaluation of `linearRampReference`. -/
@[simp]
theorem linearRampReference_apply (t : ℝ) : linearRampReference t = t := rfl

/-- Global tracking convergence for the linear ramp reference `r(t) = t` of Figure 4. -/
theorem tendsto_trackingErrorState_linearRampReference {k μ t₀ : ℝ} (hk : 0 < k) (hμ : 0 < μ)
    {x₁ x₂ : ℝ → ℝ}
    (hx₁ : ∀ t ≥ t₀, HasDerivAt x₁ (x₂ t) t)
    (hx₂ : ∀ t ≥ t₀, HasDerivAt x₂
      (regularizedNonlinearDampingAccel k μ (x₁ t - linearRampReference t) (x₂ t - 1)) t) :
    Tendsto (trackingErrorState x₁ x₂ linearRampReference (fun _ ↦ 1)) atTop (𝓝 (0, 0)) :=
  tendsto_trackingErrorState_of_eventually_steady (τ := t₀) (v_ref := 1) hk hμ hx₁ hx₂
    (fun t _ ↦ by simpa [linearRampReference_def] using hasDerivAt_id' t) (fun _ _ ↦ rfl)

/-- Piecewise-linear ramp reference of Figure 5: `0` on `(-∞, 3/4]`, `t - 3/4` on `[3/4, 7/4]`,
and `1` on `[7/4, ∞)`. -/
noncomputable def fig5PiecewiseRamp (t : ℝ) : ℝ := max 0 (min 1 (t - 3 / 4))

/-- Definitional expansion of `fig5PiecewiseRamp`. -/
theorem fig5PiecewiseRamp_def :
    fig5PiecewiseRamp = fun t : ℝ ↦ max 0 (min 1 (t - 3 / 4)) := rfl

/-- Pointwise evaluation of `fig5PiecewiseRamp`. -/
@[simp]
theorem fig5PiecewiseRamp_apply (t : ℝ) :
    fig5PiecewiseRamp t = max 0 (min 1 (t - 3 / 4)) := rfl

/-- `fig5PiecewiseRamp` is globally continuous on `ℝ`. -/
theorem continuous_fig5PiecewiseRamp : Continuous fig5PiecewiseRamp := by
  rw [fig5PiecewiseRamp_def]; fun_prop

/-- `fig5PiecewiseRamp` equals `0` for `t ≤ 3 / 4`. -/
theorem fig5PiecewiseRamp_of_le {t : ℝ} (ht : t ≤ 3 / 4) : fig5PiecewiseRamp t = 0 := by
  rw [fig5PiecewiseRamp_apply, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- `fig5PiecewiseRamp` equals `t - 3 / 4` on `[3 / 4, 7 / 4]`. -/
theorem fig5PiecewiseRamp_of_mem_Icc {t : ℝ} (ht1 : 3 / 4 ≤ t) (ht2 : t ≤ 7 / 4) :
    fig5PiecewiseRamp t = t - 3 / 4 := by
  rw [fig5PiecewiseRamp_apply, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- `fig5PiecewiseRamp` equals `1` for `t ≥ 7 / 4`. -/
theorem fig5PiecewiseRamp_of_ge {t : ℝ} (ht : 7 / 4 ≤ t) : fig5PiecewiseRamp t = 1 := by
  rw [fig5PiecewiseRamp_apply, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- For `t > 7 / 4`, `fig5PiecewiseRamp` is constant (`= 1`) and has derivative `0`. -/
theorem hasDerivAt_fig5PiecewiseRamp_of_gt {t : ℝ} (ht : 7 / 4 < t) :
    HasDerivAt fig5PiecewiseRamp 0 t :=
  (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact fig5PiecewiseRamp_of_ge (le_of_lt hs))

/-- Tracking error converges to `(0, 0)` after the transient ramp `t ≤ 7 / 4` of Figure 5. -/
theorem tendsto_trackingErrorState_fig5PiecewiseRamp {k μ t₀ : ℝ} (hk : 0 < k) (hμ : 0 < μ)
    {x₁ x₂ r_dot : ℝ → ℝ}
    (hx₁ : ∀ t ≥ t₀, HasDerivAt x₁ (x₂ t) t)
    (hx₂ : ∀ t ≥ t₀, HasDerivAt x₂
      (regularizedNonlinearDampingAccel k μ
        (x₁ t - fig5PiecewiseRamp t) (x₂ t - r_dot t)) t)
    (hr_dot : ∀ t > 7 / 4, r_dot t = 0) :
    Tendsto (trackingErrorState x₁ x₂ fig5PiecewiseRamp r_dot) atTop (𝓝 (0, 0)) := by
  refine tendsto_zero_of_hasDerivAt_regularizedNonlinearDampingField hk hμ
    (t₀ := max t₀ (7 / 4) + 1) fun t ht ↦ ?_
  have ht₀ : t ≥ t₀ := by linarith [le_max_left t₀ (7 / 4 : ℝ)]
  have h74 : (7 / 4 : ℝ) < t := by linarith [le_max_right t₀ (7 / 4 : ℝ)]
  have hr : HasDerivAt fig5PiecewiseRamp (r_dot t) t := by
    rw [hr_dot t h74]; exact hasDerivAt_fig5PiecewiseRamp_of_gt h74
  have hrd : HasDerivAt r_dot 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds h74] with s hs; exact hr_dot s hs)
  exact hasDerivAt_trackingErrorState_of_steadyReference (hx₁ t ht₀) (hx₂ t ht₀) hr hrd

/-- Critically damped linear PD acceleration `-ω² e₁ - 2 ω e₂` (`ω = 10` gives `-100 e₁ - 20 e₂`).
-/
def criticallyDampedPDAccel (ω e₁ e₂ : ℝ) : ℝ := -(ω ^ 2) * e₁ - 2 * ω * e₂

/-- Definitional expansion of `criticallyDampedPDAccel`. -/
theorem criticallyDampedPDAccel_def (ω e₁ e₂ : ℝ) :
    criticallyDampedPDAccel ω e₁ e₂ = -(ω ^ 2) * e₁ - 2 * ω * e₂ := rfl

/-- Pointwise evaluation of `criticallyDampedPDAccel`. -/
@[simp]
theorem criticallyDampedPDAccel_apply (ω e₁ e₂ : ℝ) :
    criticallyDampedPDAccel ω e₁ e₂ = -(ω ^ 2) * e₁ - 2 * ω * e₂ := rfl

/-- Planar vector field `(e₂, -ω² e₁ - 2 ω e₂)` of the critically damped PD comparison system. -/
def criticallyDampedPDField (ω : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (e.2, criticallyDampedPDAccel ω e.1 e.2)

/-- Definitional expansion of `criticallyDampedPDField`. -/
theorem criticallyDampedPDField_def (ω : ℝ) (e : ℝ × ℝ) :
    criticallyDampedPDField ω e = (e.2, criticallyDampedPDAccel ω e.1 e.2) := rfl

/-- Closed-form trajectory of the critically damped PD comparison system from `(e₁₀, e₂₀)`. -/
noncomputable def criticallyDampedPDTraj (ω e₁₀ e₂₀ t : ℝ) : ℝ × ℝ :=
  ((e₁₀ + (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t),
    (e₂₀ - ω * (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t))

/-- Definitional expansion of `criticallyDampedPDTraj`. -/
theorem criticallyDampedPDTraj_def (ω e₁₀ e₂₀ t : ℝ) :
    criticallyDampedPDTraj ω e₁₀ e₂₀ t =
      ((e₁₀ + (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t),
        (e₂₀ - ω * (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t)) := rfl

/-- `criticallyDampedPDTraj` solves the critically damped linear PD ODE for all `t : ℝ`. -/
theorem hasDerivAt_criticallyDampedPDTraj (ω e₁₀ e₂₀ t : ℝ) :
    HasDerivAt (criticallyDampedPDTraj ω e₁₀ e₂₀)
      (criticallyDampedPDField ω (criticallyDampedPDTraj ω e₁₀ e₂₀ t)) t := by
  have hfun : criticallyDampedPDTraj ω e₁₀ e₂₀ =
      fun s ↦ ((e₁₀ + (e₂₀ + ω * e₁₀) * s) * Real.exp (-ω * s),
        (e₂₀ - ω * (e₂₀ + ω * e₁₀) * s) * Real.exp (-ω * s)) :=
    funext (criticallyDampedPDTraj_def ω e₁₀ e₂₀)
  rw [hfun, criticallyDampedPDField_def, criticallyDampedPDAccel_apply]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ω * s)) (-ω * Real.exp (-ω * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -ω * s) (-ω) t := by
      simpa using (hasDerivAt_id' t).const_mul (-ω)
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-ω * t)).comp t hlin
  have h1 : HasDerivAt (fun s : ℝ ↦ (e₁₀ + (e₂₀ + ω * e₁₀) * s) * Real.exp (-ω * s))
      ((e₂₀ - ω * (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ e₁₀ + (e₂₀ + ω * e₁₀) * s) (e₂₀ + ω * e₁₀) t := by
      simpa using ((hasDerivAt_id' t).const_mul (e₂₀ + ω * e₁₀)).const_add e₁₀
    convert ha.mul hexp using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (e₂₀ - ω * (e₂₀ + ω * e₁₀) * s) * Real.exp (-ω * s))
      (-(ω ^ 2) * ((e₁₀ + (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t)) -
        2 * ω * ((e₂₀ - ω * (e₂₀ + ω * e₁₀) * t) * Real.exp (-ω * t))) t := by
    have hb : HasDerivAt (fun s : ℝ ↦ e₂₀ - ω * (e₂₀ + ω * e₁₀) * s)
        (-(ω * (e₂₀ + ω * e₁₀))) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ ω * (e₂₀ + ω * e₁₀) * s)
          (ω * (e₂₀ + ω * e₁₀)) t := by
        simpa using (hasDerivAt_id' t).const_mul (ω * (e₂₀ + ω * e₁₀))
      convert (hasDerivAt_const t e₂₀).sub hmul using 1; ring
    convert hb.mul hexp using 1; ring
  exact h1.prodMk h2

/-- Every trajectory of the critically damped PD comparison system with `ω > 0` converges to
`(0, 0)` as `t → ∞`. -/
theorem tendsto_criticallyDampedPDTraj_atTop {ω : ℝ} (hω : 0 < ω) (e₁₀ e₂₀ : ℝ) :
    Tendsto (criticallyDampedPDTraj ω e₁₀ e₂₀) atTop (𝓝 (0, 0)) := by
  have hlin : Tendsto (fun t : ℝ ↦ ω * t) atTop atTop := Tendsto.const_mul_atTop hω tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ω * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have htexp : Tendsto (fun t : ℝ ↦ t * Real.exp (-ω * t)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ ω⁻¹ * ((ω * t) ^ 1 * Real.exp (-(ω * t)))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul
        ω⁻¹
    exact h2.congr fun t ↦ by rw [pow_one, neg_mul, ← mul_assoc, inv_mul_cancel_left₀ (ne_of_gt hω)]
  have hfun : criticallyDampedPDTraj ω e₁₀ e₂₀ =
      fun t ↦ (e₁₀ * Real.exp (-ω * t) + (e₂₀ + ω * e₁₀) * (t * Real.exp (-ω * t)),
        e₂₀ * Real.exp (-ω * t) - ω * (e₂₀ + ω * e₁₀) * (t * Real.exp (-ω * t))) := by
    funext t; rw [criticallyDampedPDTraj_def]; ext <;> ring
  rw [hfun]
  exact Tendsto.prodMk_nhds
    (by simpa using (hexp.const_mul e₁₀).add (htexp.const_mul (e₂₀ + ω * e₁₀)))
    (by simpa using (hexp.const_mul e₂₀).sub (htexp.const_mul (ω * (e₂₀ + ω * e₁₀))))

/-- Every Figure 4 benchmark initial state has `x₁ ≠ 0` and `(x₁, x₂) ≠ (0, 0)`. -/
theorem fig4InitialStates_ne_zero (i : Fin 5) :
    (fig4InitialStates i).1 ≠ 0 ∧ fig4InitialStates i ≠ (0, 0) := by
  rw [fig4InitialStates_def]
  fin_cases i <;> constructor <;> simp

/-- At `ω = 10` (`√k` for `k = 100`), the critically damped PD acceleration equals
`-100 * e₁ - 20 * e₂` (Section 3.1, line 494). -/
theorem criticallyDampedPDAccel_benchmark (e₁ e₂ : ℝ) :
    criticallyDampedPDAccel 10 e₁ e₂ = -100 * e₁ - 20 * e₂ := by
  rw [criticallyDampedPDAccel_def]
  ring

end Papers.arxiv_2106_00962
