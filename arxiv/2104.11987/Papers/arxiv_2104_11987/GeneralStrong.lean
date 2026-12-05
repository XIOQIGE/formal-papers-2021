module

public import Papers.arxiv_2104_11987.GeneralRates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Strong Convergence for General Regularization Schedules in (TRIGS)

This module establishes the general strong convergence theory to the minimum-norm minimizer for the
Tikhonov-regularized inertial gradient system (TRIGS)
$$\ddot{x}(t) + \delta \sqrt{\varepsilon(t)}\, \dot{x}(t) + \nabla f(x(t))
  + \varepsilon(t)\, x(t) = 0$$
on an arbitrary complete real Hilbert space `H`, following Hedy Attouch and Szilárd Csaba László,
*Convex optimization via inertial algorithms with vanishing Tikhonov regularization: fast
convergence to the minimum norm solution* (`arXiv:2104.11987v1`, CC0 1.0). All results hold without
finite-dimensionality assumptions on `H`.

Under the controlled decay condition `(CD)_K`, integrability of `ε(t)^(3 / 2)` on `[t₀, +∞)`, and
vanishing of `1 / (√(ε(t)) * exp (∫_{t₀}^t (δ - K) √(ε(s)) ds))` as `t → +∞`, we prove that every
global classical trajectory `x` satisfies `liminf_{t → +∞} ‖x(t) - x*‖ = 0`, and converges strongly
to the minimum-norm minimizer `x*` whenever `x(t)` eventually remains either inside the open ball
`B(0, ‖x*‖)` or in its complement. Specializing to the polynomial regularization schedules
`ε(t) = 1 / t^r` with `2 / 3 < r < 2` yields the corresponding strong convergence theorem for
subcritical power-law damping and Tikhonov decay.

## Main declarations

* Shifted Lyapunov energy functional and Tikhonov comparison:
  `Papers.«arxiv-2104.11987».trigsShiftedEnergy`,
  `Papers.«arxiv-2104.11987».trigsShiftedEnergy_def`,
  `Papers.«arxiv-2104.11987».trigsShiftedEnergy_apply`,
  `Papers.«arxiv-2104.11987».trigsShiftedEnergy_eq_tikhonovObj_sub_add`,
  `Papers.«arxiv-2104.11987».tikhonovObj_sub_le_trigsShiftedEnergy`,
  `Papers.«arxiv-2104.11987».trigsShiftedEnergy_nonneg_of_norm_le`.
* Asymptotic schedule lemmas under `(CD)_K` and `L^(3/2)` integrability:
  `Papers.«arxiv-2104.11987».HasControlledDecay.pos_of_mem_Ici`,
  `Papers.«arxiv-2104.11987».tendsto_zero_of_hasControlledDecay_of_integrableOn`.
* Strong convergence for general schedules `(CD)_K`:
  `Papers.«arxiv-2104.11987».trigs_general_tendsto_of_eventually_ge_norm`,
  `Papers.«arxiv-2104.11987».trigs_general_tendsto_of_eventually_le_norm`,
  `Papers.«arxiv-2104.11987».trigs_general_strong_convergence`.
* Power-law schedule `ε(t) = 1 / t^r` (`2 / 3 < r < 2`):
  `Papers.«arxiv-2104.11987».isTrigsSol_inv_rpow_iff`,
  `Papers.«arxiv-2104.11987».integrableOn_inv_rpow_three_halves`,
  `Papers.«arxiv-2104.11987».tendsto_inv_sqrt_mul_exp_integral_inv_rpow`,
  `Papers.«arxiv-2104.11987».trigs_inv_rpow_strong_convergence`.

## Source correspondence

* `main.tex` (`arXiv:2104.11987v1`, Section 4 `\label{sec:strong}`):
  - `\label{StrongConvergenceResult-a}`, `\label{strforgronwal1}`, `\label{strforgronwal2}`,
    `\label{forfstr}`, `\label{forfgeneral}`, `\label{forfstr1}`:
    `Papers.«arxiv-2104.11987».trigsShiftedEnergy`,
    `Papers.«arxiv-2104.11987».trigsShiftedEnergy_eq_tikhonovObj_sub_add`,
    `Papers.«arxiv-2104.11987».tikhonovObj_sub_le_trigsShiftedEnergy`,
    `Papers.«arxiv-2104.11987».tendsto_zero_of_hasControlledDecay_of_integrableOn`,
    `Papers.«arxiv-2104.11987».trigs_general_tendsto_of_eventually_ge_norm`,
    `Papers.«arxiv-2104.11987».trigs_general_tendsto_of_eventually_le_norm`,
    `Papers.«arxiv-2104.11987».trigs_general_strong_convergence`.
  - `\label{StrongRateConvergenceResult-bb}`:
    `Papers.«arxiv-2104.11987».isTrigsSol_inv_rpow_iff`,
    `Papers.«arxiv-2104.11987».integrableOn_inv_rpow_three_halves`,
    `Papers.«arxiv-2104.11987».tendsto_inv_sqrt_mul_exp_integral_inv_rpow`,
    `Papers.«arxiv-2104.11987».trigs_inv_rpow_strong_convergence`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11987

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Shifted Lyapunov energy functional -/

section ShiftedEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted Lyapunov energy functional for the strong-convergence analysis of (TRIGS):
`E(t) = trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2`. -/
noncomputable def trigsShiftedEnergy (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ)
    (x v : ℝ → H) (t : ℝ) : ℝ :=
  trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2

/-- Definitional equality for `trigsShiftedEnergy`. -/
theorem trigsShiftedEnergy_def (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ)
    (x v : ℝ → H) :
    trigsShiftedEnergy f xStar K ε x v =
      fun t ↦ trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2 := by
  unfold trigsShiftedEnergy
  rfl

/-- Evaluation lemma for `trigsShiftedEnergy`. -/
@[simp, grind =]
theorem trigsShiftedEnergy_apply (f : H → ℝ) (xStar : H) (K : ℝ) (ε : ℝ → ℝ)
    (x v : ℝ → H) (t : ℝ) :
    trigsShiftedEnergy f xStar K ε x v t =
      trigsLyapunov f xStar K ε x v t - (ε t / 2) * ‖xStar‖ ^ 2 := by
  rw [trigsShiftedEnergy_def]

/-- Decomposition of `trigsShiftedEnergy` into the Tikhonov objective difference
`f_{ε(t)}(x(t)) - f_{ε(t)}(xStar)` plus the quadratic kinetic-anchor term. -/
theorem trigsShiftedEnergy_eq_tikhonovObj_sub_add (f : H → ℝ) (xStar : H) (K : ℝ)
    (ε : ℝ → ℝ) (x v : ℝ → H) (t : ℝ) :
    trigsShiftedEnergy f xStar K ε x v t =
      (tikhonovObj f (ε t) (x t) - tikhonovObj f (ε t) xStar) +
        (1 / 2) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2 := by
  rw [trigsShiftedEnergy_apply, trigsLyapunov_apply, tikhonovObj_apply, tikhonovObj_apply]
  ring

/-- The Tikhonov objective difference `tikhonovObj f (ε t) (x t) - tikhonovObj f (ε t) xStar`
is bounded above by `trigsShiftedEnergy f xStar K ε x v t`. -/
theorem tikhonovObj_sub_le_trigsShiftedEnergy (f : H → ℝ) (xStar : H) (K : ℝ)
    (ε : ℝ → ℝ) (x v : ℝ → H) (t : ℝ) :
    tikhonovObj f (ε t) (x t) - tikhonovObj f (ε t) xStar ≤
      trigsShiftedEnergy f xStar K ε x v t := by
  rw [trigsShiftedEnergy_eq_tikhonovObj_sub_add]
  linarith [show (0 : ℝ) ≤ (1 / 2) * ‖(K * Real.sqrt (ε t)) • (x t - xStar) + v t‖ ^ 2 by
    positivity]

/-- When `xStar ∈ argminSet f`, `0 ≤ ε t`, and `‖xStar‖ ≤ ‖x t‖`, the shifted Lyapunov energy
`trigsShiftedEnergy f xStar K ε x v t` is nonnegative. -/
theorem trigsShiftedEnergy_nonneg_of_norm_le {f : H → ℝ} {xStar : H} {K : ℝ}
    {ε : ℝ → ℝ} {x v : ℝ → H} {t : ℝ}
    (hxStar : xStar ∈ argminSet f) (hε : 0 ≤ ε t) (hnorm : ‖xStar‖ ≤ ‖x t‖) :
    0 ≤ trigsShiftedEnergy f xStar K ε x v t := by
  have hf_le : f xStar ≤ f (x t) := (mem_argminSet_iff.mp hxStar) (mem_univ (x t))
  have hsq : ‖xStar‖ ^ 2 ≤ ‖x t‖ ^ 2 := by
    nlinarith [norm_nonneg xStar, norm_nonneg (x t)]
  have hquad : (ε t / 2) * ‖xStar‖ ^ 2 ≤ (ε t / 2) * ‖x t‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have htikh : 0 ≤ tikhonovObj f (ε t) (x t) - tikhonovObj f (ε t) xStar := by
    rw [tikhonovObj_apply, tikhonovObj_apply]
    linarith
  exact htikh.trans (tikhonovObj_sub_le_trigsShiftedEnergy f xStar K ε x v t)

end ShiftedEnergy

/-! ### Section 2: Asymptotic properties of controlled-decay schedules -/

section ScheduleProperties

/-- Under `HasControlledDecay δ K t₀ t₁ ε ε'`, the regularization schedule `ε` is strictly positive
on the entire interval `[t₀, +∞)`. -/
theorem HasControlledDecay.pos_of_mem_Ici {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t ∈ Ici t₀) :
    0 < ε t := by
  obtain ⟨ht₀₁, -, hanti, hε_pos₁, -, -, -⟩ := hasControlledDecay_iff.mp hcd
  rcases le_total t t₁ with htt₁ | ht₁t
  · exact lt_of_lt_of_le (hε_pos₁ t₁ self_mem_Ici) (hanti ht ht₀₁ htt₁)
  · exact hε_pos₁ t ht₁t

/-- Any schedule `ε` satisfying `HasControlledDecay δ K t₀ t₁ ε ε'` and
`IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀)` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_of_hasControlledDecay_of_integrableOn {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hε_int : IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀)) :
    Tendsto ε atTop (𝓝 0) := by
  obtain ⟨ht₀₁, -, hanti, hε_pos₁, -, -, -⟩ := hasControlledDecay_iff.mp hcd
  have hε_int₁ : IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₁) :=
    hε_int.mono_set (Ici_subset_Ici.mpr ht₀₁)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hex : ∃ T ≥ t₁, ε T < η := by
    by_contra hno
    push Not at hno
    set c : ℝ := η ^ (3 / 2 : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hη _
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Ici t₁) := by
      refine hε_int₁.mono' aestronglyMeasurable_const ?_
      refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_
      rw [Real.norm_of_nonneg hc_pos.le]
      exact Real.rpow_le_rpow hη.le (hno t ht) (by positivity)
    rw [integrableOn_const_iff, Real.volume_Ici] at hc_int
    rcases hc_int with hc_zero | hlt_top
    · exact hc_pos.ne' (eNorm_eq_zero.mp hc_zero)
    · exact lt_irrefl _ hlt_top
  obtain ⟨T, hT₁, hεT⟩ := hex
  refine ⟨T, fun t ht ↦ ?_⟩
  have hεt_pos : 0 < ε t := hε_pos₁ t (hT₁.trans ht)
  have hεt_le : ε t ≤ ε T := hanti (ht₀₁.trans hT₁) (ht₀₁.trans (hT₁.trans ht)) ht
  rw [Real.dist_eq, sub_zero, abs_of_pos hεt_pos]
  exact hεt_le.trans_lt hεT

private lemma intervalIntegrable_sub_mul_sqrt_eps {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') :
    IntervalIntegrable (fun s ↦ (δ - K) * Real.sqrt (ε s)) volume t₀ t₁ := by
  obtain ⟨ht₀₁, -, hanti, -, -, -, -⟩ := hasControlledDecay_iff.mp hcd
  have hsqrt_anti : AntitoneOn (fun s ↦ Real.sqrt (ε s)) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht₀₁]
    intro a ha b hb hab
    exact Real.sqrt_le_sqrt (hanti ha.1 hb.1 hab)
  exact hsqrt_anti.intervalIntegrable.const_mul (δ - K)

private lemma eps_mul_trigsFactor_eq {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ}
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε') {t : ℝ} (ht : t₁ ≤ t) :
    ε t * trigsFactor δ K t₁ ε ε' t =
      (Real.sqrt (ε t₁) * Real.exp (-(∫ s in t₀..t₁, (δ - K) * Real.sqrt (ε s)))) *
        (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))) := by
  obtain ⟨-, -, -, hε_pos₁, -, -, -⟩ := hasControlledDecay_iff.mp hcd
  have hεt_pos : 0 < ε t := hε_pos₁ t ht
  have hsqrt_t : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hεt_pos
  have hint01 : IntervalIntegrable (fun s ↦ (δ - K) * Real.sqrt (ε s)) volume t₀ t₁ :=
    intervalIntegrable_sub_mul_sqrt_eps hcd
  have hint1t : IntervalIntegrable (fun s ↦ (δ - K) * Real.sqrt (ε s)) volume t₁ t := by
    have hcont : ContinuousOn (fun s ↦ (δ - K) * Real.sqrt (ε s)) (Ici t₁) :=
      continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hcd.continuousOn_eps)
    exact (hcont.mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs.1)).intervalIntegrable
  have hsplit : (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s)) =
      (∫ s in t₀..t₁, (δ - K) * Real.sqrt (ε s)) +
        ∫ s in t₁..t, (δ - K) * Real.sqrt (ε s) :=
    (intervalIntegral.integral_add_adjacent_intervals hint01 hint1t).symm
  have hexp_eq :
      Real.exp (∫ s in t₁..t, (δ - K) * Real.sqrt (ε s)) =
        Real.exp (-(∫ s in t₀..t₁, (δ - K) * Real.sqrt (ε s))) *
          Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s)) := by
    rw [← Real.exp_add, hsplit]
    congr 1
    ring
  calc
    ε t * trigsFactor δ K t₁ ε ε' t =
        (Real.sqrt (ε t) * Real.sqrt (ε t)) *
          ((Real.sqrt (ε t₁) / Real.sqrt (ε t)) *
            Real.exp (∫ s in t₁..t, (δ - K) * Real.sqrt (ε s))) := by
      rw [Real.mul_self_sqrt hεt_pos.le, trigsFactor_eq hcd ht]
    _ = (Real.sqrt (ε t₁) * Real.exp (-(∫ s in t₀..t₁, (δ - K) * Real.sqrt (ε s)))) *
          (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))) := by
      rw [hexp_eq]
      field_simp [hsqrt_t.ne']

end ScheduleProperties

/-! ### Section 3: Strong convergence for general schedules `(CD)_K` -/

section GeneralStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Exterior-region strong convergence for general `(CD)_K` schedules.** Suppose `f : H → ℝ` is
convex with gradient `g` and minimum-norm global minimizer `xStar`, `0 < δ`, and `ε` satisfies
`HasControlledDecay δ K t₀ t₁ ε ε'` with `ε(t) → 0` and
`1 / (√(ε(t)) * exp (∫ s in t₀..t, (δ - K) * √(ε(s)))) → 0` as `t → +∞`. If a classical solution
`x` of (TRIGS) on `[t₀, +∞)` eventually satisfies `‖xStar‖ ≤ ‖x t‖`, then `x t → xStar` strongly as
`t → +∞`. -/
theorem trigs_general_tendsto_of_eventually_ge_norm {f : H → ℝ} {g : H → H} {xStar : H}
    {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hfactor_lim : Tendsto
      (fun t ↦ 1 / (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))))
      atTop (𝓝 0))
    (hsol : IsTrigsSol g δ ε t₀ x)
    (hge : ∀ᶠ t in atTop, ‖xStar‖ ≤ ‖x t‖) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨v, -, hderiv⟩ := isTrigsSol_iff.mp hsol
  obtain ⟨-, -, -, hε_pos₁, -, -, -⟩ := hasControlledDecay_iff.mp hcd
  obtain ⟨T, hT⟩ := eventually_atTop.mp hge
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
  set T₁ : ℝ := max T t₁
  have hT_le : T ≤ T₁ := le_max_left T t₁
  have ht₁_le : t₁ ≤ T₁ := le_max_right T t₁
  set E : ℝ → ℝ := trigsShiftedEnergy f xStar K ε x v
  set M : ℝ → ℝ := trigsFactor δ K t₁ ε ε'
  obtain ⟨E', hE'_d, hE'_ineq⟩ :=
    trigs_shifted_energy_deriv_le hδ hf_conv hg hxStar hcd hderiv
  have hE_d_T₁ : ∀ t ∈ Ici T₁, HasDerivWithinAt E (E' t) (Ici T₁) t := by
    intro t ht
    dsimp only [E]
    rw [trigsShiftedEnergy_def]
    exact (hE'_d t (ht₁_le.trans ht)).mono (Ici_subset_Ici.mpr ht₁_le)
  have hE_le_zero : ∀ t ∈ Ici T₁, E' t + trigsMu δ K ε ε' t * E t ≤ 0 := by
    intro t ht
    obtain ⟨hcoef_nonpos, hstep⟩ := hE'_ineq t (ht₁_le.trans ht)
    have hnorm_ge : ‖xStar‖ ≤ ‖x t‖ := hT t (hT_le.trans ht)
    have hsq_diff : 0 ≤ ‖x t‖ ^ 2 - ‖xStar‖ ^ 2 := by
      nlinarith [norm_nonneg xStar, norm_nonneg (x t)]
    have hrhs_nonpos :
        (1 / 4) * (ε' t + 2 * (δ - 2 * K) * (ε t) ^ (3 / 2 : ℝ)) *
          (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos hsq_diff
    dsimp only [E]
    rw [trigsShiftedEnergy_apply]
    exact hstep.trans hrhs_nonpos
  have hE_bound : ∀ t ≥ T₁, E t ≤ (M T₁ * E T₁) / M t := by
    intro t ht
    have hgron := le_of_hasDerivWithinAt_add_mul_le_of_factor
      hE_d_T₁
      ((continuousOn_trigsFactor hcd).mono (Ici_subset_Ici.mpr ht₁_le))
      (fun s hs ↦ hasDerivAt_trigsFactor hcd (lt_of_le_of_lt ht₁_le hs))
      (fun s _ ↦ trigsFactor_pos δ K t₁ ε ε' s)
      (continuousOn_const (c := (0 : ℝ)))
      hE_le_zero ht
    simpa only [zero_mul, intervalIntegral.integral_zero, add_zero] using hgron
  set xt : ℝ → H := fun t ↦ tikhonovMinimizer f (ε t)
  have hxt_lim : Tendsto xt atTop (𝓝 xStar) :=
    tendsto_tikhonovMinimizer_comp hf_conv hf_cont hxStar hmin_norm
      ((eventually_ge_atTop t₁).mono fun t ht ↦ hε_pos₁ t ht) hε_lim
  have hnorm_diff_lim : Tendsto (fun t ↦ ‖xStar‖ ^ 2 - ‖xt t‖ ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t ↦ ‖xt t‖ ^ 2) atTop (𝓝 (‖xStar‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hxt_lim
    have hsub := (tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub hsq
    rwa [sub_self] at hsub
  set I₀ : ℝ := ∫ s in t₀..t₁, (δ - K) * Real.sqrt (ε s)
  set C₂ : ℝ := 2 * (M T₁ * E T₁) * Real.exp I₀ / Real.sqrt (ε t₁)
  have hdecay_lim : Tendsto
      (fun t ↦ C₂ * (1 / (Real.sqrt (ε t) *
        Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hfactor_lim.const_mul C₂
  have hupper_lim : Tendsto
      (fun t ↦ C₂ * (1 / (Real.sqrt (ε t) *
        Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s)))) +
        (‖xStar‖ ^ 2 - ‖xt t‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hdecay_lim.add hnorm_diff_lim
  have hsq_diff_lim : Tendsto (fun t ↦ ‖x t - xt t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop T₁] with t ht
    have ht₁t : t₁ ≤ t := ht₁_le.trans ht
    have hεt_pos : 0 < ε t := hε_pos₁ t ht₁t
    have hεt₁_pos : 0 < ε t₁ := hε_pos₁ t₁ self_mem_Ici
    have hMt_pos : 0 < M t := trigsFactor_pos δ K t₁ ε ε' t
    have hexcess : (ε t / 2) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2) ≤ E t :=
      (tikhonovObj_sub_ge_excess hf_conv hf_cont hxStar hεt_pos (x t)).trans
        (tikhonovObj_sub_le_trigsShiftedEnergy f xStar K ε x v t)
    have hle_div : (ε t / 2) * (‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2) ≤
        (M T₁ * E T₁) / M t :=
      hexcess.trans (hE_bound t ht)
    have hmul_pos : 0 < ε t * M t := mul_pos hεt_pos hMt_pos
    have hstep : ‖x t - xt t‖ ^ 2 + ‖xt t‖ ^ 2 - ‖xStar‖ ^ 2 ≤
        2 * (M T₁ * E T₁) / (ε t * M t) := by
      rw [le_div_iff₀ hmul_pos]
      have h1 := (le_div_iff₀ hMt_pos).mp hle_div
      linarith
    have hdenom_eq : ε t * M t =
        (Real.sqrt (ε t₁) * Real.exp (-I₀)) *
          (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))) :=
      eps_mul_trigsFactor_eq hcd ht₁t
    have hquot_eq : 2 * (M T₁ * E T₁) / (ε t * M t) =
        C₂ * (1 / (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s)))) := by
      rw [hdenom_eq]
      simp only [C₂]
      have hsqrt_t₁_ne : Real.sqrt (ε t₁) ≠ 0 := (Real.sqrt_pos.mpr hεt₁_pos).ne'
      have hsqrt_t_ne : Real.sqrt (ε t) ≠ 0 := (Real.sqrt_pos.mpr hεt_pos).ne'
      have hexp_ne : Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s)) ≠ 0 :=
        (Real.exp_pos _).ne'
      have hexp_neg : Real.exp (-I₀) = (Real.exp I₀)⁻¹ := Real.exp_neg I₀
      rw [hexp_neg]
      field_simp [hsqrt_t₁_ne, hsqrt_t_ne, hexp_ne, (Real.exp_pos I₀).ne']
    rw [hquot_eq] at hstep
    linarith
  have hnorm_xt_lim : Tendsto (fun t ↦ ‖x t - xt t‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_diff_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hxt_sub_lim : Tendsto (fun t ↦ ‖xt t - xStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hxt_lim
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hnorm_xt_lim.add hxt_sub_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    simpa only [sub_add_sub_cancel] using norm_add_le (x t - xt t) (xt t - xStar)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Interior-ball strong convergence for general `(CD)_K` schedules.** Suppose `f : H → ℝ` is
convex with gradient `g` and minimum-norm global minimizer `xStar`, `0 < δ`, and `ε` satisfies
`HasControlledDecay δ K t₀ t₁ ε ε'` together with
`IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀)`. If a classical solution `x` of (TRIGS) on
`[t₀, +∞)` eventually satisfies `‖x t‖ ≤ ‖xStar‖`, then `x t → xStar` strongly as `t → +∞`. -/
theorem trigs_general_tendsto_of_eventually_le_norm {f : H → ℝ} {g : H → H} {xStar : H}
    {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hε_int : IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀))
    (hsol : IsTrigsSol g δ ε t₀ x)
    (hle : ∀ᶠ t in atTop, ‖x t‖ ≤ ‖xStar‖) :
    Tendsto x atTop (𝓝 xStar) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_hasControlledDecay_of_integrableOn hcd hε_int
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) :=
    trigs_general_value_tendsto_min hδ hf_conv hg hxStar hcd hε_lim hε_int hsol
  exact tendsto_minNormMinimizer_of_tendsto_val_of_norm_le
    hf_conv hf_cont hxStar hmin_norm hf_lim hle

/-- **General strong convergence to the minimum-norm minimizer for (TRIGS).** Let `f : H → ℝ` be
convex and differentiable with gradient `g` on a complete real Hilbert space `H`, let `xStar` be
its minimum-norm global minimizer, let `0 < δ`, and suppose `ε` satisfies
`HasControlledDecay δ K t₀ t₁ ε ε'`, `IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀)`, and
`1 / (√(ε(t)) * exp (∫ s in t₀..t, (δ - K) * √(ε(s)))) → 0` as `t → +∞`. Then for every global
classical solution `x` of (TRIGS) on `[t₀, +∞)`:
1. `fun t ↦ ‖x t - xStar‖` is cobounded under `(· ≥ ·)` along `atTop`,
   `Filter.liminf (fun t ↦ ‖x t - xStar‖) Filter.atTop = 0`, and there exists a sequence of times
   `t : ℕ → ℝ` diverging to `+∞` such that `x (t n) → xStar` strongly;
2. if there exists `T ≥ t₀` such that either `‖x t‖ < ‖xStar‖` for all `t ≥ T` or
   `‖xStar‖ ≤ ‖x t‖` for all `t ≥ T`, then `x t → xStar` strongly as `t → +∞`. -/
theorem trigs_general_strong_convergence {f : H → ℝ} {g : H → H} {xStar : H}
    {δ K t₀ t₁ : ℝ} {ε ε' : ℝ → ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    (hcd : HasControlledDecay δ K t₀ t₁ ε ε')
    (hε_int : IntegrableOn (fun t ↦ (ε t) ^ (3 / 2 : ℝ)) (Ici t₀))
    (hfactor_lim : Tendsto
      (fun t ↦ 1 / (Real.sqrt (ε t) * Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (ε s))))
      atTop (𝓝 0))
    (hsol : IsTrigsSol g δ ε t₀ x) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 ∧
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar)) ∧
      (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖)) →
        Tendsto x atTop (𝓝 xStar)) := by
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_zero_of_hasControlledDecay_of_integrableOn hcd hε_int
  have hstrong :
      ((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖)) →
      Tendsto x atTop (𝓝 xStar) := by
    rintro (⟨T, -, hlt⟩ | ⟨T, -, hge⟩)
    · exact trigs_general_tendsto_of_eventually_le_norm hδ hf_conv hg hxStar hmin_norm hcd hε_int
        hsol (eventually_atTop.mpr ⟨T, fun t ht ↦ (hlt t ht).le⟩)
    · exact trigs_general_tendsto_of_eventually_ge_norm hδ hf_conv hg hxStar hmin_norm hcd hε_lim
        hfactor_lim hsol (eventually_atTop.mpr ⟨T, hge⟩)
  have hsub : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar) := by
    by_cases hlt : ∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖
    · exact ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
        (hstrong (Or.inl hlt)).comp tendsto_natCast_atTop_atTop⟩
    · by_cases hge : ∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖
      · exact ⟨fun n : ℕ ↦ (n : ℝ), tendsto_natCast_atTop_atTop,
          (hstrong (Or.inr hge)).comp tendsto_natCast_atTop_atTop⟩
      · have hosc : ∀ T ≥ t₀, (∃ t ≥ T, ‖x t‖ < ‖xStar‖) ∧ (∃ s ≥ T, ‖xStar‖ ≤ ‖x s‖) := by
          intro T hT
          push Not at hlt hge
          exact ⟨hge T hT, hlt T hT⟩
        obtain ⟨t, -, ht_top, hnorm_eq⟩ := exists_seq_norm_eq_of_oscillating hsol.continuousOn hosc
        have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hg u).continuousAt
        have hf_lim : Tendsto (fun τ ↦ f (x τ)) atTop (𝓝 (f xStar)) :=
          trigs_general_value_tendsto_min hδ hf_conv hg hxStar hcd hε_lim hε_int hsol
        exact ⟨t, ht_top, tendsto_minNormMinimizer_of_tendsto_val_of_norm_le_seq hf_conv hf_cont
          hxStar hmin_norm (hf_lim.comp ht_top) (Eventually.of_forall fun n ↦ (hnorm_eq n).le)⟩
  obtain ⟨hcobdd, hliminf⟩ := liminf_norm_sub_eq_zero_of_exists_subseq hsub
  exact ⟨hcobdd, hliminf, hsub, hstrong⟩

end GeneralStrongConvergence

/-! ### Section 4: Power-law schedules `ε(t) = 1 / t^r` (`2 / 3 < r < 2`) -/

section InvRpowODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For `0 < t₀`, a trajectory `x : ℝ → H` solves `IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x` if and
only if it classically solves
`x''(t) + (δ / t^(r / 2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` on `[t₀, +∞)`. -/
theorem isTrigsSol_inv_rpow_iff {g : H → H} {δ r t₀ : ℝ} {x : ℝ → H} (ht₀ : 0 < t₀) :
    IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x ↔
      ∃ v : ℝ → H, ContinuousOn v (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t ∧
          HasDerivWithinAt v
            (-(δ / t ^ (r / 2)) • v t - g (x t) - (1 / t ^ r) • x t) (Ici t₀) t := by
  have hdamp : ∀ t ∈ Ici t₀, δ * Real.sqrt (1 / t ^ r) = δ / t ^ (r / 2) := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, div_eq_mul_inv]
    congr 3
    ring
  rw [isTrigsSol_iff]
  constructor
  · rintro ⟨v, hv_cont, hderiv⟩
    refine ⟨v, hv_cont, fun t ht ↦ ?_⟩
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    exact ⟨hx_d, by rwa [hdamp t ht] at hv_d⟩
  · rintro ⟨v, hv_cont, hderiv⟩
    refine ⟨v, hv_cont, fun t ht ↦ ?_⟩
    obtain ⟨hx_d, hv_d⟩ := hderiv t ht
    exact ⟨hx_d, by rwa [hdamp t ht]⟩

end InvRpowODE

section InvRpowSchedule

/-- For `(2 : ℝ) / 3 < r` and `0 < t₀`, the power-law function `t ↦ (1 / t ^ r) ^ (3 / 2)` is
integrable on `[t₀, +∞)`. -/
theorem integrableOn_inv_rpow_three_halves {r t₀ : ℝ}
    (hr_gt : (2 : ℝ) / 3 < r) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t ↦ (1 / t ^ r) ^ (3 / 2 : ℝ)) (Ici t₀) := by
  have hexp : -(3 * r / 2) < -1 := by linarith
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 / t ^ r) ^ (3 / 2 : ℝ)) (Ioi t₀) := by
    refine (integrableOn_Ioi_rpow_of_lt hexp ht₀).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht₀.trans ht
    dsimp only
    rw [one_div, ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le]
    congr 1
    ring
  rwa [IntegrableOn, restrict_Ioi_eq_restrict_Ici] at hIoi

/-- For `K < δ`, `r < 2`, and `0 < t₀`, the inverse integrating-factor weight
`1 / (√(1 / t^r) * exp (∫ s in t₀..t, (δ - K) * √(1 / s^r)))` converges to `0` as `t → +∞`. -/
theorem tendsto_inv_sqrt_mul_exp_integral_inv_rpow {δ K r t₀ : ℝ}
    (hK_lt : K < δ) (hr_lt : r < 2) (ht₀ : 0 < t₀) :
    Tendsto
      (fun t ↦ 1 / (Real.sqrt (1 / t ^ r) *
        Real.exp (∫ s in t₀..t, (δ - K) * Real.sqrt (1 / s ^ r))))
      atTop (𝓝 0) := by
  have hδK_pos : 0 < δ - K := sub_pos.mpr hK_lt
  have hq_pos : 0 < 1 - r / 2 := by linarith
  set A : ℝ := (δ - K) / (1 - r / 2)
  have hA_pos : 0 < A := div_pos hδK_pos hq_pos
  have hlim_exp : Tendsto (fun t : ℝ ↦ (t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) *
      Real.exp (-A * t ^ (1 - r / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / (2 * (1 - r / 2))) A hA_pos).comp
      (tendsto_rpow_atTop hq_pos)
  have hscale : Tendsto (fun t : ℝ ↦ Real.exp (A * t₀ ^ (1 - r / 2)) *
      ((t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) *
        Real.exp (-A * t ^ (1 - r / 2)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim_exp.const_mul (Real.exp (A * t₀ ^ (1 - r / 2)))
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hsqrt_t : Real.sqrt (1 / t ^ r) = (t ^ (r / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le]
    congr 2
    ring
  have hint_sqrt : (∫ s in t₀..t, (δ - K) * Real.sqrt (1 / s ^ r)) =
      A * (t ^ (1 - r / 2) - t₀ ^ (1 - r / 2)) := by
    have hcongr : EqOn (fun s ↦ (δ - K) * Real.sqrt (1 / s ^ r))
        (fun s ↦ (δ - K) * s ^ (-(r / 2))) (uIcc t₀ t) := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      have hs_pos : 0 < s := ht₀.trans_le hs.1
      dsimp only
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs_pos.le, ← Real.rpow_mul hs_pos.le]
      congr 2
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hpow := integral_rpow (a := t₀) (b := t) (r := -(r / 2)) (Or.inl (by linarith))
    have hexp : -(r / 2) + 1 = 1 - r / 2 := by ring
    rw [hexp] at hpow
    rw [hpow]
    simp only [A]
    ring
  have hp_comb : (t ^ (1 - r / 2)) ^ (r / (2 * (1 - r / 2))) = t ^ (r / 2) := by
    rw [← Real.rpow_mul ht_pos.le]
    congr 1
    field_simp [hq_pos.ne']
  have hexp_inv : (Real.exp (A * (t ^ (1 - r / 2) - t₀ ^ (1 - r / 2))))⁻¹ =
      Real.exp (A * t₀ ^ (1 - r / 2)) * Real.exp (-A * t ^ (1 - r / 2)) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hp_comb, hsqrt_t, hint_sqrt]
  have htr2_ne : t ^ (r / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  calc
    Real.exp (A * t₀ ^ (1 - r / 2)) * (t ^ (r / 2) * Real.exp (-A * t ^ (1 - r / 2))) =
        t ^ (r / 2) *
          (Real.exp (A * (t ^ (1 - r / 2) - t₀ ^ (1 - r / 2))))⁻¹ := by
      rw [hexp_inv]
      ring
    _ = 1 / ((t ^ (r / 2))⁻¹ *
          Real.exp (A * (t ^ (1 - r / 2) - t₀ ^ (1 - r / 2)))) := by
      field_simp [htr2_ne, (Real.exp_pos _).ne']

end InvRpowSchedule

section InvRpowStrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Strong convergence to the minimum-norm minimizer for power-law schedules `ε(t) = 1 / t^r`
(`2 / 3 < r < 2`).** Let `f : H → ℝ` be convex and differentiable with gradient `g` on a complete
real Hilbert space `H`, let `xStar` be its minimum-norm global minimizer, and let `0 < δ`,
`2 / 3 < r < 2`, and `0 < t₀`. Then for every global classical solution `x` on `[t₀, +∞)` of
`x''(t) + (δ / t^(r / 2)) • x'(t) + g(x(t)) + (1 / t^r) • x(t) = 0` (encoded via
`IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x`):
1. `fun t ↦ ‖x t - xStar‖` is cobounded under `(· ≥ ·)` along `atTop`,
   `Filter.liminf (fun t ↦ ‖x t - xStar‖) Filter.atTop = 0`, and there exists a sequence of times
   `t : ℕ → ℝ` diverging to `+∞` such that `x (t n) → xStar` strongly;
2. if there exists `T ≥ t₀` such that either `‖x t‖ < ‖xStar‖` for all `t ≥ T` or
   `‖xStar‖ ≤ ‖x t‖` for all `t ≥ T`, then `x t → xStar` strongly as `t → +∞`. -/
theorem trigs_inv_rpow_strong_convergence {f : H → ℝ} {g : H → H} {xStar : H}
    {δ r t₀ : ℝ} {x : ℝ → H}
    (hδ : 0 < δ) (hr_gt : (2 : ℝ) / 3 < r) (hr_lt : r < 2) (ht₀ : 0 < t₀)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hxStar : xStar ∈ argminSet f) (hmin_norm : ∀ y ∈ argminSet f, ‖xStar‖ ≤ ‖y‖)
    (hsol : IsTrigsSol g δ (fun t ↦ 1 / t ^ r) t₀ x) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 ∧
      (∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n ↦ x (t n)) atTop (𝓝 xStar)) ∧
      (((∃ T ≥ t₀, ∀ t ≥ T, ‖x t‖ < ‖xStar‖) ∨
        (∃ T ≥ t₀, ∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖)) →
        Tendsto x atTop (𝓝 xStar)) := by
  obtain ⟨K, hK⟩ := exists_isAdmissibleCDParam hδ
  obtain ⟨t₁, -, hcd⟩ := hasControlledDecay_inv_rpow hK (by linarith : 0 < r) hr_lt ht₀
  have hε_int := integrableOn_inv_rpow_three_halves hr_gt ht₀
  have hfactor_lim := tendsto_inv_sqrt_mul_exp_integral_inv_rpow hK.lt_delta hr_lt ht₀
  exact trigs_general_strong_convergence
    hδ hf_conv hg hxStar hmin_norm hcd hε_int hfactor_lim hsol

end InvRpowStrongConvergence

end Papers.arxiv_2104_11987
