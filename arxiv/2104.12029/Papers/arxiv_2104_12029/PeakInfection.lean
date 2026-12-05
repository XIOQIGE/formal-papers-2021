module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William G. Faris, "The SIR model of an
   epidemic", arXiv:2104.12029, https://arxiv.org/abs/2104.12029. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12029.SIRModel
public import Papers.arxiv_2104_12029.FinalSize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.DenselyOrdered

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Peak Infection Analysis, Phase-Plane Unimodality, and Peak Asymmetry in the SIR Model

This module formalizes the peak-infection analysis, removed-variable parameterization,
peak-asymmetry proof, and comparative statics of the classical SIR epidemic model following
Sections 1, 2, 3, 4, and 8 of William G. Faris, *"The SIR model of an epidemic"*
(`arXiv:2104.12029v1`).

When the initial effective reproduction number satisfies `r₀ * S₀ > 1`, the infected proportion `I`
increases strictly from `I₀ = 1 - S₀` to a unique global maximum at the time `τStar > 0` where
`r₀ * S τStar = 1` (and `dI/dτ = 0`), and decreases strictly thereafter toward `0`. At this peak,
the compartment proportions are given explicitly by `S* = 1 / r₀`,
`I* = 1 - 1 / r₀ + (1 / r₀) * log (1 / (r₀ * S₀))`, and
`R* = -(1 / r₀) * log (1 / (r₀ * S₀))`. Expressed as functions of the removed proportion `R`,
`S(R) = S₀ * exp (-r₀ * R)` and `I(R) = 1 - S₀ * exp (-r₀ * R) - R` satisfy `-dS/dR = r₀ * S`
and `dI/dR = r₀ * S - 1`, rising strictly from `1 - S₀` at `R = 0` to `I*` at `R*` and falling
strictly to `0` at `R_∞`.

Furthermore, at the rescaled peak time `τStar > 0`, the third derivative of `I` is strictly
positive: `I'''(τStar) = r₀ ^ 2 * (I τStar) ^ 3 > 0`. Consequently, there exist arbitrarily small
`δ ∈ (0, τStar)` with `I (τStar - δ) < I (τStar + δ)`, proving that `I` is not symmetric about
its peak in either rescaled time `τ` or physical time `t`.

When `r₀ * S₀ ≤ 1`, `I` decreases strictly from `t = 0`. Moreover, as `r₀` varies over
`(1 / S₀, ∞)` for fixed `S₀ ∈ (0, 1)`, `S*` decreases strictly from `S₀` to `0`, `I*` increases
strictly from `1 - S₀` to `1`, and `R*` rises strictly from `0` to its maximum `S₀ / exp 1` at
`r₀ = exp 1 / S₀` before falling strictly back to `0`, yielding `R* < 1 / exp 1`.

## Main declarations

* `peakSusceptible`, `peakInfected`, `peakRemoved`: closed-form peak values `S*`, `I*`, `R*`,
  conservation `S* + I* + R* = 1`, and basic inequalities for `r₀ * S₀ > 1`.
* `IsRescaledSIRSolution.existsUnique_peakTime`, `IsRescaledSIRSolution.s_at_peakTime`,
  `IsRescaledSIRSolution.r_at_peakTime`, `IsRescaledSIRSolution.i_at_peakTime`: existence and
  uniqueness of the rescaled peak time `τStar` and evaluation of `(S, I, R)` and `HasDerivAt I 0`
  at `τStar`.
* `IsRescaledSIRSolution.strictMonoOn_i_Icc_peakTime`,
  `IsRescaledSIRSolution.strictAntiOn_i_Ici_peakTime`, `IsRescaledSIRSolution.isMaxOn_i_peakTime`,
  `IsRescaledSIRSolution.strictAntiOn_i_of_le`, `IsRescaledSIRSolution.eventually_strictAntiOn_i`:
  unimodality of `I` when `r₀ * S₀ > 1` and monotone decay when `r₀ * S₀ ≤ 1`.
* `susceptibleOfRemoved`, `hasDerivAt_susceptibleOfRemoved`, `infectedOfRemoved`,
  `hasDerivAt_infectedOfRemoved`, `infectedOfRemoved_zero`, `infectedOfRemoved_peakRemoved`,
  `infectedOfRemoved_finalRemoved`, `strictMonoOn_infectedOfRemoved`,
  `strictAntiOn_infectedOfRemoved`, `infectedOfRemoved_unimodal`: phase-plane derivatives
  `-dS/dR = r₀ * S` and `dI/dR = r₀ * S - 1`, endpoint values, and unimodality on `[0, R_∞]`.
* `IsRescaledSIRSolution.hasDerivAt_secondDeriv_i_at_peakTime`,
  `IsRescaledSIRSolution.exists_i_sub_lt_i_add_peakTime`,
  `IsRescaledSIRSolution.not_symm_i_about_peakTime`: third derivative `r₀ ^ 2 * (I τStar) ^ 3` at
  the peak and asymmetry of `I` about `τStar`.
* `IsSIRSolution.existsUnique_peakTime`, `IsSIRSolution.s_at_peakTime`,
  `IsSIRSolution.r_at_peakTime`, `IsSIRSolution.i_at_peakTime`,
  `IsSIRSolution.strictMonoOn_i_Icc_peakTime`, `IsSIRSolution.strictAntiOn_i_Ici_peakTime`,
  `IsSIRSolution.isMaxOn_i_peakTime`, `IsSIRSolution.eventually_strictAntiOn_i`,
  `IsSIRSolution.exists_i_sub_lt_i_add_peakTime`, `IsSIRSolution.not_symm_i_about_peakTime`:
  physical-time transfers.
* `strictAntiOn_peakSusceptible`, `strictMonoOn_peakInfected`, `strictMonoOn_peakRemoved_Ioc`,
  `strictAntiOn_peakRemoved_Ici`, `isMaxOn_peakRemoved_exp_div`, `peakRemoved_le_div_exp`,
  `peakRemoved_lt_inv_exp`, and limit theorems as `r₀ → (1 / S₀)⁺` and `r₀ → ∞`: comparative
  statics of `(S*, I*, R*)` with respect to `r₀`.

## Source correspondence

* Section 1 & Section 8: asymmetry of `I` about its peak (`hasDerivAt_secondDeriv_i_at_peakTime`,
  `exists_i_sub_lt_i_add_peakTime`, `not_symm_i_about_peakTime`).
* Section 2: `-dS/dR = r₀ * S` (`hasDerivAt_susceptibleOfRemoved`), `dI/dR = r₀ * S - 1`
  (`hasDerivAt_infectedOfRemoved`), and unimodality of `I` in `R` and `τ`.
* Section 3: `susceptibleOfRemoved`, `infectedOfRemoved`, endpoint evaluations at `0` and `R_∞`,
  and `infectedOfRemoved_unimodal`.
* Section 4: `peakSusceptible`, `peakInfected`, `peakRemoved`, trajectory peak evaluations,
  comparative statics on `(1 / S₀, ∞)`, and the `1 / exp 1` upper bound on `R*`.
-/

public section

namespace Papers.arxiv_2104_12029

open Filter Set Topology

/-! ### Closed-form peak values and basic bounds -/

/-- Susceptible proportion `S* = 1 / r₀` at peak infection for basic reproduction number `r₀`. -/
@[expose] noncomputable def peakSusceptible (r₀ : ℝ) : ℝ := 1 / r₀

/-- Unfolding lemma for `peakSusceptible`. -/
@[simp, grind =]
theorem peakSusceptible_def (r₀ : ℝ) : peakSusceptible r₀ = 1 / r₀ := rfl

/-- Infected proportion `I* = 1 - 1 / r₀ + (1 / r₀) * log (1 / (r₀ * S₀))` at peak infection. -/
@[expose] noncomputable def peakInfected (r₀ S₀ : ℝ) : ℝ :=
  1 - 1 / r₀ + (1 / r₀) * Real.log (1 / (r₀ * S₀))

/-- Unfolding lemma for `peakInfected`. -/
@[simp, grind =]
theorem peakInfected_def (r₀ S₀ : ℝ) :
    peakInfected r₀ S₀ = 1 - 1 / r₀ + (1 / r₀) * Real.log (1 / (r₀ * S₀)) := rfl

/-- Removed proportion `R* = -(1 / r₀) * log (1 / (r₀ * S₀))` at peak infection. -/
@[expose] noncomputable def peakRemoved (r₀ S₀ : ℝ) : ℝ :=
  -(1 / r₀) * Real.log (1 / (r₀ * S₀))

/-- Unfolding lemma for `peakRemoved`. -/
@[simp, grind =]
theorem peakRemoved_def (r₀ S₀ : ℝ) :
    peakRemoved r₀ S₀ = -(1 / r₀) * Real.log (1 / (r₀ * S₀)) := rfl

/-- Conservation identity `S* + I* + R* = 1` for the closed-form peak values. -/
theorem peakSusceptible_add_peakInfected_add_peakRemoved (r₀ S₀ : ℝ) :
    peakSusceptible r₀ + peakInfected r₀ S₀ + peakRemoved r₀ S₀ = 1 := by
  simp only [peakSusceptible_def, peakInfected_def, peakRemoved_def]
  ring

/-- Alternative logarithmic form `peakRemoved r₀ S₀ = (1 / r₀) * log (r₀ * S₀)` for `r₀ > 0`
and `S₀ > 0`. -/
theorem peakRemoved_eq_log_div {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    peakRemoved r₀ S₀ = (1 / r₀) * Real.log (r₀ * S₀) := by
  rw [peakRemoved_def, Real.log_div one_ne_zero (mul_pos hr₀ hS₀).ne', Real.log_one, zero_sub]
  ring

/-- Positivity of `peakRemoved r₀ S₀` when `r₀ > 0`, `S₀ > 0`, and `r₀ * S₀ > 1`. -/
theorem peakRemoved_pos {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) (hprod : 1 < r₀ * S₀) :
    0 < peakRemoved r₀ S₀ := by
  rw [peakRemoved_eq_log_div hr₀ hS₀]
  exact mul_pos (one_div_pos.mpr hr₀) (Real.log_pos hprod)

/-- At peak infection with `r₀ > 0` and `r₀ * S₀ > 1`, `peakSusceptible r₀ < S₀`. -/
theorem peakSusceptible_lt_s₀ {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hprod : 1 < r₀ * S₀) :
    peakSusceptible r₀ < S₀ := by
  rw [peakSusceptible_def, div_lt_iff₀' hr₀]
  exact hprod

/-- At peak infection with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`, the peak removed
proportion satisfies `peakRemoved r₀ S₀ < finalRemoved r₀ S₀`. -/
theorem peakRemoved_lt_finalRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) : peakRemoved r₀ S₀ < finalRemoved r₀ S₀ := by
  have hfin_lt : finalSusceptible r₀ S₀ < 1 / r₀ := finalSusceptible_lt_inv hr₀ hS₀ hprod
  rw [finalSusceptible_eq_exp hr₀ hS₀] at hfin_lt
  have hpeak_eq : S₀ * Real.exp (-r₀ * peakRemoved r₀ S₀) = 1 / r₀ := by
    have harg : -r₀ * peakRemoved r₀ S₀ = -Real.log (r₀ * S₀) := by
      rw [peakRemoved_eq_log_div hr₀ hS₀.1]
      field_simp [hr₀.ne']
    rw [harg, Real.exp_neg, Real.exp_log (mul_pos hr₀ hS₀.1)]
    field_simp [hr₀.ne', hS₀.1.ne']
  rw [← hpeak_eq, mul_lt_mul_iff_right₀ hS₀.1, Real.exp_lt_exp] at hfin_lt
  nlinarith

/-- At peak infection with `r₀ > 0`, `S₀ > 0`, and `r₀ * S₀ > 1`, the peak infected proportion
exceeds `1 - S₀`. -/
theorem peakInfected_gt_i₀ {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) (hprod : 1 < r₀ * S₀) :
    1 - S₀ < peakInfected r₀ S₀ := by
  have hlog : Real.log (r₀ * S₀) < r₀ * S₀ - 1 :=
    Real.log_lt_sub_one_of_pos (mul_pos hr₀ hS₀) hprod.ne'
  have hR_lt : peakRemoved r₀ S₀ < S₀ - 1 / r₀ := by
    rw [peakRemoved_eq_log_div hr₀ hS₀]
    have hmul := mul_lt_mul_of_pos_left hlog (one_div_pos.mpr hr₀)
    have hrw : (1 / r₀) * (r₀ * S₀ - 1) = S₀ - 1 / r₀ := by
      field_simp [hr₀.ne']
    rwa [hrw] at hmul
  have hsum := peakSusceptible_add_peakInfected_add_peakRemoved r₀ S₀
  rw [peakSusceptible_def] at hsum
  linarith

/-! ### Peak time and unimodality along rescaled SIR trajectories -/

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `r₀ * S₀ > 1`, there is a unique rescaled
time `τStar > 0` at which `r₀ * S τStar = 1`. -/
theorem IsRescaledSIRSolution.existsUnique_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hprod : 1 < r₀ * S₀) :
    ∃! τStar ∈ Set.Ioi (0 : ℝ), r₀ * S τStar = 1 := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hfin_lt : finalSusceptible r₀ S₀ < 1 / r₀ := finalSusceptible_lt_inv hr₀ hS₀ hprod
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((h.tendsto_s_atTop hr₀ hS₀ hI₀) (Iio_mem_nhds hfin_lt))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hST : S T < 1 / r₀ := hT₀ T (le_max_left T₀ 1)
  have hS0 : 1 / r₀ < S 0 := by
    rw [h.s_zero, div_lt_iff₀' hr₀]
    exact hprod
  have hcont : ContinuousOn S (Set.Icc 0 T) := h.continuousOn_s.mono Icc_subset_Ici_self
  obtain ⟨τStar, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' hT_pos.le hcont ⟨hST.le, hS0.le⟩
  have hτ_pos : 0 < τStar := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    rintro rfl
    linarith
  have hpeak : r₀ * S τStar = 1 := by
    rw [hτ_eq, mul_one_div_cancel hr₀.ne']
  refine ⟨τStar, ⟨hτ_pos, hpeak⟩, ?_⟩
  rintro τ' ⟨hτ'_pos, hτ'_peak⟩
  have hS_eq : S τ' = S τStar := by
    have h1 : S τ' = 1 / r₀ := (eq_div_iff hr₀.ne').mpr (by linarith)
    linarith
  exact (h.strictAntiOn_s hr₀ hS₀.1 hI₀_pos).injOn hτ'_pos.le hτ_pos.le hS_eq

/-- At a rescaled peak time `τStar ≥ 0` with `r₀ * S τStar = 1`, `S τStar = peakSusceptible r₀` and
`HasDerivAt I 0 τStar`. -/
theorem IsRescaledSIRSolution.s_at_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    S τStar = peakSusceptible r₀ ∧ HasDerivAt I 0 τStar := by
  refine ⟨?_, ?_⟩
  · rw [peakSusceptible_def]
    exact (eq_div_iff hr₀.ne').mpr (by linarith)
  · have hd := h.hasDerivAt_i hτ
    have hzero : (r₀ * S τStar - 1) * I τStar = 0 := by rw [hpeak, sub_self, zero_mul]
    exact hzero ▸ hd

/-- At a rescaled peak time `τStar ≥ 0` with `r₀ * S τStar = 1`, `R τStar = peakRemoved r₀ S₀`. -/
theorem IsRescaledSIRSolution.r_at_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    R τStar = peakRemoved r₀ S₀ := by
  rw [h.r_eq_log hr₀.ne' hS₀ hτ, (h.s_at_peakTime hr₀ hτ hpeak).1,
    peakSusceptible_def, peakRemoved_def]
  congr 2
  ring

/-- At a rescaled peak time `τStar ≥ 0` with `r₀ * S τStar = 1`, `I τStar = peakInfected r₀ S₀`. -/
theorem IsRescaledSIRSolution.i_at_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : I₀ = 1 - S₀) {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    I τStar = peakInfected r₀ S₀ := by
  have hsum : S₀ + I₀ = 1 := by linarith
  have h1 := h.sum_eq_one hsum hτ
  have h2 := peakSusceptible_add_peakInfected_add_peakRemoved r₀ S₀
  rw [(h.s_at_peakTime hr₀ hτ hpeak).1, h.r_at_peakTime hr₀ hS₀ hτ hpeak] at h1
  linarith

/-- Before the peak time `τStar`, `I` increases strictly on `[0, τStar]`. -/
theorem IsRescaledSIRSolution.strictMonoOn_i_Icc_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τStar : ℝ} (hpeak : r₀ * S τStar = 1) :
    StrictMonoOn I (Set.Icc 0 τStar) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun τ ↦ (r₀ * S τ - 1) * I τ)
    (convex_Icc 0 τStar) (h.continuousOn_i.mono Icc_subset_Ici_self)
    (fun τ hτ_int ↦ ?_) (fun τ hτ_int ↦ ?_)
  · rw [interior_Icc] at hτ_int
    exact (h.hasDerivAt_i hτ_int.1.le).hasDerivWithinAt
  · rw [interior_Icc] at hτ_int
    have hS_lt : S τStar < S τ :=
      h.strictAntiOn_s hr₀ hS₀ hI₀ hτ_int.1.le (hτ_int.1.le.trans hτ_int.2.le) hτ_int.2
    have hmul_lt : 1 < r₀ * S τ := by
      rw [← hpeak]
      exact mul_lt_mul_of_pos_left hS_lt hr₀
    exact mul_pos (sub_pos.mpr hmul_lt) (h.i_pos hI₀ hτ_int.1.le)

/-- After the peak time `τStar ≥ 0`, `I` decreases strictly on `[τStar, ∞)`. -/
theorem IsRescaledSIRSolution.strictAntiOn_i_Ici_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    StrictAntiOn I (Set.Ici τStar) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun τ ↦ (r₀ * S τ - 1) * I τ)
    (convex_Ici τStar) (h.continuousOn_i.mono (Ici_subset_Ici.mpr hτ))
    (fun τ hτ_int ↦ ?_) (fun τ hτ_int ↦ ?_)
  · rw [interior_Ici] at hτ_int
    exact (h.hasDerivAt_i (hτ.trans hτ_int.le)).hasDerivWithinAt
  · rw [interior_Ici] at hτ_int
    have hS_lt : S τ < S τStar :=
      h.strictAntiOn_s hr₀ hS₀ hI₀ hτ (hτ.trans hτ_int.le) hτ_int
    have hmul_lt : r₀ * S τ < 1 := by
      rw [← hpeak]
      exact mul_lt_mul_of_pos_left hS_lt hr₀
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hmul_lt) (h.i_pos hI₀ (hτ.trans hτ_int.le))

/-- The peak time `τStar ≥ 0` is a global maximizer of `I` on `[0, ∞)`. -/
theorem IsRescaledSIRSolution.isMaxOn_i_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    IsMaxOn I (Set.Ici 0) τStar := by
  intro τ (hτ_nonneg : 0 ≤ τ)
  rcases le_total τ τStar with hle | hge
  · exact (h.strictMonoOn_i_Icc_peakTime hr₀ hS₀ hI₀ hpeak).monotoneOn
      ⟨hτ_nonneg, hle⟩ ⟨hτ, le_rfl⟩ hle
  · exact (h.strictAntiOn_i_Ici_peakTime hr₀ hS₀ hI₀ hτ hpeak).antitoneOn
      le_rfl hge hge

/-- Strict uniqueness of the peak maximizer: `I τ < I τStar` for every `τ ≥ 0` with `τ ≠ τStar`.
-/
theorem IsRescaledSIRSolution.i_lt_i_peakTime {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1)
    {τ : ℝ} (hτ_nonneg : 0 ≤ τ) (hne : τ ≠ τStar) :
    I τ < I τStar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h.strictMonoOn_i_Icc_peakTime hr₀ hS₀ hI₀ hpeak
      ⟨hτ_nonneg, hlt.le⟩ ⟨hτ, le_rfl⟩ hlt
  · exact h.strictAntiOn_i_Ici_peakTime hr₀ hS₀ hI₀ hτ hpeak
      le_rfl hgt.le hgt

/-- Any global maximizer `τ ≥ 0` of `I` on `[0, ∞)` equals `τStar`. -/
theorem IsRescaledSIRSolution.eq_peakTime_of_isMaxOn_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1)
    {τ : ℝ} (hτ_nonneg : 0 ≤ τ) (hmax : IsMaxOn I (Set.Ici 0) τ) :
    τ = τStar := by
  by_contra hne
  have hlt := h.i_lt_i_peakTime hr₀ hS₀ hI₀ hτ hpeak hτ_nonneg hne
  exact hlt.not_ge (hmax hτ)

/-- When `r₀ * S₀ ≤ 1` (`r₀ > 0`, `S₀ > 0`, `I₀ > 0`), `I` decreases strictly on `[0, ∞)`. -/
theorem IsRescaledSIRSolution.strictAntiOn_i_of_le {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) (hprod : r₀ * S₀ ≤ 1) :
    StrictAntiOn I (Set.Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun τ ↦ (r₀ * S τ - 1) * I τ)
    (convex_Ici 0) h.continuousOn_i (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [interior_Ici] at hτ
    exact (h.hasDerivAt_i hτ.le).hasDerivWithinAt
  · rw [interior_Ici] at hτ
    have hS_lt : S τ < S₀ := by
      rw [← h.s_zero]
      exact h.strictAntiOn_s hr₀ hS₀ hI₀ le_rfl hτ.le hτ
    have hmul_lt : r₀ * S τ < 1 :=
      (mul_lt_mul_of_pos_left hS_lt hr₀).trans_le hprod
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hmul_lt) (h.i_pos hI₀ hτ.le)

/-- For all `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, there exists `T ≥ 0` such that `I`
decreases strictly on `[T, ∞)`. -/
theorem IsRescaledSIRSolution.eventually_strictAntiOn_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    ∃ T ≥ 0, StrictAntiOn I (Set.Ici T) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  rcases le_or_gt (r₀ * S₀) 1 with hle | hgt
  · exact ⟨0, le_rfl, h.strictAntiOn_i_of_le hr₀ hS₀.1 hI₀_pos hle⟩
  · obtain ⟨τStar, ⟨hτ_pos, hpeak⟩, _⟩ := h.existsUnique_peakTime hr₀ hS₀ hI₀ hgt
    exact ⟨τStar, hτ_pos.le, h.strictAntiOn_i_Ici_peakTime hr₀ hS₀.1 hI₀_pos hτ_pos.le hpeak⟩

/-! ### Phase-plane parameterization and unimodality of `I` as a function of `R` -/

/-- Susceptible proportion `S` expressed as a function of the removed proportion `R`:
`susceptibleOfRemoved r₀ S₀ R = S₀ * exp (-r₀ * R)`. -/
@[expose] noncomputable def susceptibleOfRemoved (r₀ S₀ R : ℝ) : ℝ :=
  S₀ * Real.exp (-r₀ * R)

/-- Unfolding lemma for `susceptibleOfRemoved`. -/
@[simp, grind =]
theorem susceptibleOfRemoved_def (r₀ S₀ R : ℝ) :
    susceptibleOfRemoved r₀ S₀ R = S₀ * Real.exp (-r₀ * R) := rfl

/-- Derivative of `susceptibleOfRemoved r₀ S₀` with respect to `R` (matching `-dS/dR = r₀ * S`):
`HasDerivAt (susceptibleOfRemoved r₀ S₀) (-r₀ * susceptibleOfRemoved r₀ S₀ R) R`. -/
theorem hasDerivAt_susceptibleOfRemoved (r₀ S₀ R : ℝ) :
    HasDerivAt (susceptibleOfRemoved r₀ S₀) (-r₀ * susceptibleOfRemoved r₀ S₀ R) R := by
  have h0 : HasDerivAt (fun x ↦ -r₀ * x) (-r₀) R := by
    simpa using (hasDerivAt_id R).const_mul (-r₀)
  have h1 : HasDerivAt (susceptibleOfRemoved r₀ S₀) (S₀ * (Real.exp (-r₀ * R) * -r₀)) R :=
    (h0.exp).const_mul S₀
  refine h1.congr_deriv ?_
  rw [susceptibleOfRemoved_def]
  ring

/-- Infected proportion `I` expressed as a function of the removed proportion `R`:
`infectedOfRemoved r₀ S₀ R = 1 - S₀ * exp (-r₀ * R) - R`. -/
@[expose] noncomputable def infectedOfRemoved (r₀ S₀ R : ℝ) : ℝ :=
  1 - S₀ * Real.exp (-r₀ * R) - R

/-- Unfolding lemma for `infectedOfRemoved`. -/
@[simp, grind =]
theorem infectedOfRemoved_def (r₀ S₀ R : ℝ) :
    infectedOfRemoved r₀ S₀ R = 1 - S₀ * Real.exp (-r₀ * R) - R := rfl

/-- Derivative of `infectedOfRemoved r₀ S₀` with respect to `R` (matching `dI/dR = r₀ * S - 1`):
`HasDerivAt (infectedOfRemoved r₀ S₀) (r₀ * susceptibleOfRemoved r₀ S₀ R - 1) R`. -/
theorem hasDerivAt_infectedOfRemoved (r₀ S₀ R : ℝ) :
    HasDerivAt (infectedOfRemoved r₀ S₀) (r₀ * susceptibleOfRemoved r₀ S₀ R - 1) R := by
  have h1 : HasDerivAt (fun x ↦ 1 - susceptibleOfRemoved r₀ S₀ x - x)
      (0 - (-r₀ * susceptibleOfRemoved r₀ S₀ R) - 1) R :=
    ((hasDerivAt_const R 1).sub (hasDerivAt_susceptibleOfRemoved r₀ S₀ R)).sub (hasDerivAt_id R)
  have hfn : (fun x ↦ 1 - susceptibleOfRemoved r₀ S₀ x - x) = infectedOfRemoved r₀ S₀ := by
    ext x
    simp [susceptibleOfRemoved_def, infectedOfRemoved_def]
  rw [hfn] at h1
  refine h1.congr_deriv ?_
  ring

/-- Expanded derivative of `infectedOfRemoved r₀ S₀` with respect to `R`:
`HasDerivAt (infectedOfRemoved r₀ S₀) (r₀ * S₀ * Real.exp (-r₀ * R) - 1) R`. -/
theorem hasDerivAt_infectedOfRemoved_eq (r₀ S₀ R : ℝ) :
    HasDerivAt (infectedOfRemoved r₀ S₀) (r₀ * S₀ * Real.exp (-r₀ * R) - 1) R := by
  simpa [susceptibleOfRemoved_def, mul_assoc] using hasDerivAt_infectedOfRemoved r₀ S₀ R

/-- Initial value `infectedOfRemoved r₀ S₀ 0 = 1 - S₀`. -/
theorem infectedOfRemoved_zero (r₀ S₀ : ℝ) : infectedOfRemoved r₀ S₀ 0 = 1 - S₀ := by
  simp [infectedOfRemoved_def]

private lemma mul_exp_neg_mul_peakRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    r₀ * S₀ * Real.exp (-r₀ * peakRemoved r₀ S₀) = 1 := by
  have harg : -r₀ * peakRemoved r₀ S₀ = -Real.log (r₀ * S₀) := by
    rw [peakRemoved_eq_log_div hr₀ hS₀]
    field_simp [hr₀.ne']
  rw [harg, Real.exp_neg, Real.exp_log (mul_pos hr₀ hS₀)]
  field_simp [hr₀.ne', hS₀.ne']

/-- When `r₀ > 0` and `S₀ > 0`, `infectedOfRemoved r₀ S₀` increases strictly on
`[0, peakRemoved r₀ S₀]`. -/
theorem strictMonoOn_infectedOfRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    StrictMonoOn (infectedOfRemoved r₀ S₀) (Set.Icc 0 (peakRemoved r₀ S₀)) := by
  have hcont : Continuous (infectedOfRemoved r₀ S₀) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_infectedOfRemoved r₀ S₀ x).continuousAt
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun R ↦ r₀ * susceptibleOfRemoved r₀ S₀ R - 1)
    (convex_Icc 0 (peakRemoved r₀ S₀)) hcont.continuousOn
    (fun R _ ↦ (hasDerivAt_infectedOfRemoved r₀ S₀ R).hasDerivWithinAt) (fun R hR ↦ ?_)
  rw [interior_Icc] at hR
  have harg : -r₀ * peakRemoved r₀ S₀ < -r₀ * R :=
    mul_lt_mul_of_neg_left hR.2 (neg_lt_zero.mpr hr₀)
  have hmul : 1 < r₀ * susceptibleOfRemoved r₀ S₀ R := by
    rw [susceptibleOfRemoved_def, ← mul_assoc, ← mul_exp_neg_mul_peakRemoved hr₀ hS₀]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) (mul_pos hr₀ hS₀)
  exact sub_pos.mpr hmul

/-- When `r₀ > 0` and `S₀ > 0`, `infectedOfRemoved r₀ S₀` decreases strictly on
`[peakRemoved r₀ S₀, finalRemoved r₀ S₀]`. -/
theorem strictAntiOn_infectedOfRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    StrictAntiOn (infectedOfRemoved r₀ S₀)
      (Set.Icc (peakRemoved r₀ S₀) (finalRemoved r₀ S₀)) := by
  have hcont : Continuous (infectedOfRemoved r₀ S₀) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_infectedOfRemoved r₀ S₀ x).continuousAt
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun R ↦ r₀ * susceptibleOfRemoved r₀ S₀ R - 1)
    (convex_Icc (peakRemoved r₀ S₀) (finalRemoved r₀ S₀)) hcont.continuousOn
    (fun R _ ↦ (hasDerivAt_infectedOfRemoved r₀ S₀ R).hasDerivWithinAt) (fun R hR ↦ ?_)
  rw [interior_Icc] at hR
  have harg : -r₀ * R < -r₀ * peakRemoved r₀ S₀ :=
    mul_lt_mul_of_neg_left hR.1 (neg_lt_zero.mpr hr₀)
  have hmul : r₀ * susceptibleOfRemoved r₀ S₀ R < 1 := by
    rw [susceptibleOfRemoved_def, ← mul_assoc, ← mul_exp_neg_mul_peakRemoved hr₀ hS₀]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) (mul_pos hr₀ hS₀)
  exact sub_neg.mpr hmul

/-- Evaluation `infectedOfRemoved r₀ S₀ (peakRemoved r₀ S₀) = peakInfected r₀ S₀` for `r₀ > 0`
and `S₀ > 0`. -/
theorem infectedOfRemoved_peakRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    infectedOfRemoved r₀ S₀ (peakRemoved r₀ S₀) = peakInfected r₀ S₀ := by
  rw [infectedOfRemoved_def]
  have hmul : S₀ * Real.exp (-r₀ * peakRemoved r₀ S₀) = 1 / r₀ := by
    have h1 := mul_exp_neg_mul_peakRemoved hr₀ hS₀
    exact (eq_div_iff hr₀.ne').mpr (by linarith)
  have hsum := peakSusceptible_add_peakInfected_add_peakRemoved r₀ S₀
  rw [peakSusceptible_def] at hsum
  linarith

/-- Terminal value `infectedOfRemoved r₀ S₀ (finalRemoved r₀ S₀) = 0` when `r₀ > 0` and
`S₀ ∈ (0, 1)`. -/
theorem infectedOfRemoved_finalRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    infectedOfRemoved r₀ S₀ (finalRemoved r₀ S₀) = 0 := by
  rw [infectedOfRemoved_def, ← finalRemoved_eq hr₀ hS₀]
  ring

/-- Unimodality of `infectedOfRemoved r₀ S₀` on `[0, finalRemoved r₀ S₀]` when `r₀ > 0`,
`S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`: it rises strictly from `1 - S₀` at `R = 0` to its global maximum
at `peakRemoved r₀ S₀ ∈ (0, finalRemoved r₀ S₀)`, then falls strictly to `0` at
`finalRemoved r₀ S₀`. -/
theorem infectedOfRemoved_unimodal {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) :
    0 < peakRemoved r₀ S₀ ∧
      peakRemoved r₀ S₀ < finalRemoved r₀ S₀ ∧
      infectedOfRemoved r₀ S₀ 0 = 1 - S₀ ∧
      infectedOfRemoved r₀ S₀ (finalRemoved r₀ S₀) = 0 ∧
      StrictMonoOn (infectedOfRemoved r₀ S₀) (Set.Icc 0 (peakRemoved r₀ S₀)) ∧
      StrictAntiOn (infectedOfRemoved r₀ S₀)
        (Set.Icc (peakRemoved r₀ S₀) (finalRemoved r₀ S₀)) ∧
      IsMaxOn (infectedOfRemoved r₀ S₀) (Set.Icc 0 (finalRemoved r₀ S₀))
        (peakRemoved r₀ S₀) := by
  have hpos := peakRemoved_pos hr₀ hS₀.1 hprod
  have hlt := peakRemoved_lt_finalRemoved hr₀ hS₀ hprod
  have hmono := strictMonoOn_infectedOfRemoved hr₀ hS₀.1
  have hanti := strictAntiOn_infectedOfRemoved hr₀ hS₀.1
  refine ⟨hpos, hlt, infectedOfRemoved_zero r₀ S₀, infectedOfRemoved_finalRemoved hr₀ hS₀,
    hmono, hanti, ?_⟩
  intro R hR
  rcases le_total R (peakRemoved r₀ S₀) with hle | hge
  · exact hmono.monotoneOn ⟨hR.1, hle⟩ ⟨hpos.le, le_rfl⟩ hle
  · exact hanti.antitoneOn ⟨le_rfl, hlt.le⟩ ⟨hge, hR.2⟩ hge

/-! ### Asymmetry of `I` about its peak -/

private lemma IsRescaledSIRSolution.hasDerivAt_deriv_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ (r₀ * S s - 1) * I s)
      (I τ * ((r₀ * S τ - 1) ^ 2 - r₀ ^ 2 * S τ * I τ)) τ := by
  have hS := h.hasDerivAt_s hτ
  have hI := h.hasDerivAt_i hτ
  have hd := ((hS.const_mul r₀).sub_const 1).mul hI
  refine hd.congr_deriv ?_
  ring

private lemma IsRescaledSIRSolution.hasDerivAt_secondDeriv_i {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ I s * ((r₀ * S s - 1) ^ 2 - r₀ ^ 2 * S s * I s))
      (I τ * (r₀ * S τ - 1) ^ 3 - 4 * r₀ ^ 2 * S τ * I τ ^ 2 * (r₀ * S τ - 1) +
        r₀ ^ 3 * S τ * I τ ^ 3) τ := by
  have hS := h.hasDerivAt_s hτ
  have hI := h.hasDerivAt_i hτ
  have h1 : HasDerivAt (fun s ↦ (r₀ * S s - 1) ^ 2)
      (2 * (r₀ * S τ - 1) ^ 1 * (r₀ * (-r₀ * S τ * I τ))) τ :=
    ((hS.const_mul r₀).sub_const 1).pow 2
  have h2 : HasDerivAt (fun s ↦ r₀ ^ 2 * S s * I s)
      (r₀ ^ 2 * (-r₀ * S τ * I τ) * I τ + r₀ ^ 2 * S τ * ((r₀ * S τ - 1) * I τ)) τ :=
    (hS.const_mul (r₀ ^ 2)).mul hI
  have hd := hI.mul (h1.sub h2)
  refine hd.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- Along a rescaled SIR solution at a peak time `τStar ≥ 0` with `r₀ * S τStar = 1`, the
second derivative `I''(τ) = I τ * ((r₀ * S τ - 1) ^ 2 - r₀ ^ 2 * S τ * I τ)` has derivative
`r₀ ^ 2 * (I τStar) ^ 3` at `τStar`. -/
theorem IsRescaledSIRSolution.hasDerivAt_secondDeriv_i_at_peakTime
    {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ} (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R)
    {τStar : ℝ} (hτ : 0 ≤ τStar) (hpeak : r₀ * S τStar = 1) :
    HasDerivAt (fun τ ↦ I τ * ((r₀ * S τ - 1) ^ 2 - r₀ ^ 2 * S τ * I τ))
      (r₀ ^ 2 * (I τStar) ^ 3) τStar := by
  refine (h.hasDerivAt_secondDeriv_i hτ).congr_deriv ?_
  have hsub : r₀ * S τStar - 1 = 0 := sub_eq_zero.mpr hpeak
  rw [hsub]
  calc
    I τStar * (0 : ℝ) ^ 3 - 4 * r₀ ^ 2 * S τStar * I τStar ^ 2 * 0 +
        r₀ ^ 3 * S τStar * I τStar ^ 3
      = r₀ ^ 2 * (r₀ * S τStar) * I τStar ^ 3 := by ring
    _ = r₀ ^ 2 * 1 * I τStar ^ 3 := by rw [hpeak]
    _ = r₀ ^ 2 * I τStar ^ 3 := by ring

/-- Along a rescaled SIR solution at a peak time `τStar > 0` with `r₀ * S τStar = 1`, there exists
`δ ∈ (0, τStar)` such that `I (τStar - δ) < I (τStar + δ)`. -/
theorem IsRescaledSIRSolution.exists_i_sub_lt_i_add_peakTime
    {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ} (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R)
    (hr₀ : 0 < r₀) (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 < τStar)
    (hpeak : r₀ * S τStar = 1) :
    ∃ δ ∈ Set.Ioo 0 τStar, I (τStar - δ) < I (τStar + δ) := by
  let I1 : ℝ → ℝ := fun τ ↦ (r₀ * S τ - 1) * I τ
  let I2 : ℝ → ℝ := fun τ ↦ I τ * ((r₀ * S τ - 1) ^ 2 - r₀ ^ 2 * S τ * I τ)
  let g : ℝ → ℝ := fun δ ↦ I (τStar + δ) - I (τStar - δ)
  let g1 : ℝ → ℝ := fun δ ↦ I1 (τStar + δ) + I1 (τStar - δ)
  let g2 : ℝ → ℝ := fun δ ↦ I2 (τStar + δ) - I2 (τStar - δ)
  have hplus : ∀ δ : ℝ, HasDerivAt (fun x : ℝ ↦ τStar + x) 1 δ := fun δ ↦
    ((hasDerivAt_const δ τStar).add (hasDerivAt_id δ)).congr_deriv (zero_add 1)
  have hminus : ∀ δ : ℝ, HasDerivAt (fun x : ℝ ↦ τStar - x) (-1) δ := fun δ ↦
    ((hasDerivAt_const δ τStar).sub (hasDerivAt_id δ)).congr_deriv (zero_sub 1)
  have hd_g : ∀ δ ∈ Set.Icc 0 τStar, HasDerivAt g (g1 δ) δ := by
    intro δ hδ
    have hp : 0 ≤ τStar + δ := by linarith [hτ, hδ.1]
    have hm : 0 ≤ τStar - δ := by linarith [hδ.2]
    have hdp := (h.hasDerivAt_i hp).comp δ (hplus δ)
    have hdm := (h.hasDerivAt_i hm).comp δ (hminus δ)
    refine (hdp.sub hdm).congr_deriv ?_
    simp only [g1, I1]
    ring
  have hd_g1 : ∀ δ ∈ Set.Icc 0 τStar, HasDerivAt g1 (g2 δ) δ := by
    intro δ hδ
    have hp : 0 ≤ τStar + δ := by linarith [hτ, hδ.1]
    have hm : 0 ≤ τStar - δ := by linarith [hδ.2]
    have hdp := (h.hasDerivAt_deriv_i hp).comp δ (hplus δ)
    have hdm := (h.hasDerivAt_deriv_i hm).comp δ (hminus δ)
    refine (hdp.add hdm).congr_deriv ?_
    simp only [g2, I2]
    ring
  have hd_I2 := h.hasDerivAt_secondDeriv_i_at_peakTime hτ.le hpeak
  have hd_g2_0 : HasDerivAt g2 (2 * r₀ ^ 2 * (I τStar) ^ 3) 0 := by
    have hdp := (add_zero τStar ▸ hd_I2).comp (0 : ℝ) (hplus 0)
    have hdm := (sub_zero τStar ▸ hd_I2).comp (0 : ℝ) (hminus 0)
    refine (hdp.sub hdm).congr_deriv ?_
    ring
  have hg2_0 : g2 0 = 0 := by simp [g2]
  have hI_star_pos : 0 < I τStar := h.i_pos hI₀ hτ.le
  have hderiv_pos : 0 < 2 * r₀ ^ 2 * (I τStar) ^ 3 := by positivity
  have htend : Tendsto (slope g2 0) (𝓝[≠] 0) (𝓝 (2 * r₀ ^ 2 * (I τStar) ^ 3)) :=
    hasDerivAt_iff_tendsto_slope.mp hd_g2_0
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Ioi_mem_nhds hderiv_pos))
  let ε : ℝ := min (η / 2) (τStar / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hη_pos) (half_pos hτ)
  have hε_lt_τ : ε < τStar := (min_le_right _ _).trans_lt (half_lt_self hτ)
  have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hg2_pos : ∀ δ ∈ Set.Ioc 0 ε, 0 < g2 δ := by
    intro δ hδ
    have hδ_ne : δ ≠ 0 := hδ.1.ne'
    have hdist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
      exact hδ.2.trans_lt hε_lt_η
    have hslope : 0 < slope g2 0 δ := hη ⟨Metric.mem_ball.mpr hdist, hδ_ne⟩
    rw [slope_def_field, hg2_0, sub_zero, sub_zero] at hslope
    have hmul := mul_pos hslope hδ.1
    rwa [div_mul_cancel₀ _ hδ_ne] at hmul
  have hsub_Icc : Set.Icc 0 ε ⊆ Set.Icc 0 τStar := Set.Icc_subset_Icc_right hε_lt_τ.le
  have hg1_mono : StrictMonoOn g1 (Set.Icc 0 ε) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g2) (convex_Icc 0 ε)
      (fun δ hδ ↦ (hd_g1 δ (hsub_Icc hδ)).continuousAt.continuousWithinAt)
      (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
    · rw [interior_Icc] at hδ
      exact (hd_g1 δ (hsub_Icc ⟨hδ.1.le, hδ.2.le⟩)).hasDerivWithinAt
    · rw [interior_Icc] at hδ
      exact hg2_pos δ ⟨hδ.1, hδ.2.le⟩
  have hg1_0 : g1 0 = 0 := by
    simp [g1, I1, hpeak]
  have hg1_pos : ∀ δ ∈ Set.Ioc 0 ε, 0 < g1 δ := by
    intro δ hδ
    rw [← hg1_0]
    exact hg1_mono ⟨le_rfl, hε_pos.le⟩ ⟨hδ.1.le, hδ.2⟩ hδ.1
  have hg_mono : StrictMonoOn g (Set.Icc 0 ε) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g1) (convex_Icc 0 ε)
      (fun δ hδ ↦ (hd_g δ (hsub_Icc hδ)).continuousAt.continuousWithinAt)
      (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
    · rw [interior_Icc] at hδ
      exact (hd_g δ (hsub_Icc ⟨hδ.1.le, hδ.2.le⟩)).hasDerivWithinAt
    · rw [interior_Icc] at hδ
      exact hg1_pos δ ⟨hδ.1, hδ.2.le⟩
  have hg_0 : g 0 = 0 := by simp [g]
  have hg_ε : 0 < g ε := by
    rw [← hg_0]
    exact hg_mono ⟨le_rfl, hε_pos.le⟩ ⟨hε_pos.le, le_rfl⟩ hε_pos
  exact ⟨ε, ⟨hε_pos, hε_lt_τ⟩, sub_pos.mp hg_ε⟩

/-- Asymmetry of rescaled `I` about its peak time `τStar > 0`: `I` is not symmetric about
`τStar` on `[0, τStar]`. -/
theorem IsRescaledSIRSolution.not_symm_i_about_peakTime
    {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ} (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R)
    (hr₀ : 0 < r₀) (hI₀ : 0 < I₀) {τStar : ℝ} (hτ : 0 < τStar)
    (hpeak : r₀ * S τStar = 1) :
    ¬ (∀ δ ∈ Set.Icc 0 τStar, I (τStar - δ) = I (τStar + δ)) := by
  intro hsymm
  obtain ⟨δ, hδ, hlt⟩ := h.exists_i_sub_lt_i_add_peakTime hr₀ hI₀ hτ hpeak
  exact hlt.ne (hsymm δ ⟨hδ.1.le, hδ.2.le⟩)

/-! ### Physical-time peak and unimodality transfers -/

/-- When `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `(b / a) * S₀ > 1`, there is a
unique physical time `tStar > 0` at which `(b / a) * S tStar = 1`. -/
theorem IsSIRSolution.existsUnique_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hprod : 1 < (b / a) * S₀) :
    ∃! tStar ∈ Set.Ioi (0 : ℝ), (b / a) * S tStar = 1 := by
  obtain ⟨τStar, ⟨hτ_pos, hτ_peak⟩, hτ_uniq⟩ :=
    (h.rescaled ha).existsUnique_peakTime (div_pos hb ha) hS₀ hI₀ hprod
  refine ⟨τStar / a, ⟨div_pos hτ_pos ha, hτ_peak⟩, ?_⟩
  rintro tStar ⟨ht_pos, ht_peak⟩
  have hres_eq := hτ_uniq (a * tStar) ⟨mul_pos ha ht_pos, by simpa [mul_div_cancel_left₀ _ ha.ne']⟩
  exact (eq_div_iff ha.ne').mpr (by linarith)

/-- At a physical peak time `tStar ≥ 0` with `(b / a) * S tStar = 1`,
`S tStar = peakSusceptible (b / a)` and `HasDerivAt I 0 tStar`. -/
theorem IsSIRSolution.s_at_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    {tStar : ℝ} (ht : 0 ≤ tStar) (hpeak : (b / a) * S tStar = 1) :
    S tStar = peakSusceptible (b / a) ∧ HasDerivAt I 0 tStar := by
  have hres := (h.rescaled ha).s_at_peakTime (div_pos hb ha) (mul_nonneg ha.le ht)
    (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  refine ⟨by simpa [mul_div_cancel_left₀ _ ha.ne'] using hres.1, ?_⟩
  have hd := h.hasDerivAt_i ht
  have hzero : b * S tStar * I tStar - a * I tStar = 0 := by
    have hmul : b * S tStar = a := (div_eq_one_iff_eq ha.ne').mp (by linear_combination hpeak)
    rw [hmul, sub_self]
  exact hzero ▸ hd

/-- At a physical peak time `tStar ≥ 0` with `(b / a) * S tStar = 1`,
`R tStar = peakRemoved (b / a) S₀`. -/
theorem IsSIRSolution.r_at_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    {tStar : ℝ} (ht : 0 ≤ tStar) (hpeak : (b / a) * S tStar = 1) :
    R tStar = peakRemoved (b / a) S₀ := by
  have hres := (h.rescaled ha).r_at_peakTime (div_pos hb ha) hS₀ (mul_nonneg ha.le ht)
    (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hres

/-- At a physical peak time `tStar ≥ 0` with `(b / a) * S tStar = 1`,
`I tStar = peakInfected (b / a) S₀`. -/
theorem IsSIRSolution.i_at_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : I₀ = 1 - S₀) {tStar : ℝ} (ht : 0 ≤ tStar) (hpeak : (b / a) * S tStar = 1) :
    I tStar = peakInfected (b / a) S₀ := by
  have hres := (h.rescaled ha).i_at_peakTime (div_pos hb ha) hS₀ hI₀ (mul_nonneg ha.le ht)
    (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hres

/-- Before the physical peak time `tStar`, `I` increases strictly on `[0, tStar]`. -/
theorem IsSIRSolution.strictMonoOn_i_Icc_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {tStar : ℝ} (hpeak : (b / a) * S tStar = 1) :
    StrictMonoOn I (Set.Icc 0 tStar) := by
  have hres := (h.rescaled ha).strictMonoOn_i_Icc_peakTime (div_pos hb ha) hS₀ hI₀
    (τStar := a * tStar) (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub := hres ⟨mul_nonneg ha.le ht₁.1, mul_le_mul_of_nonneg_left ht₁.2 ha.le⟩
    ⟨mul_nonneg ha.le ht₂.1, mul_le_mul_of_nonneg_left ht₂.2 ha.le⟩
    (mul_lt_mul_of_pos_left hlt ha)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hsub

/-- After the physical peak time `tStar ≥ 0`, `I` decreases strictly on `[tStar, ∞)`. -/
theorem IsSIRSolution.strictAntiOn_i_Ici_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {tStar : ℝ} (ht : 0 ≤ tStar) (hpeak : (b / a) * S tStar = 1) :
    StrictAntiOn I (Set.Ici tStar) := by
  have hres := (h.rescaled ha).strictAntiOn_i_Ici_peakTime (div_pos hb ha) hS₀ hI₀
    (mul_nonneg ha.le ht) (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  intro t₁ ht₁ t₂ ht₂ hlt
  have hsub := hres (mul_le_mul_of_nonneg_left ht₁ ha.le) (mul_le_mul_of_nonneg_left ht₂ ha.le)
    (mul_lt_mul_of_pos_left hlt ha)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hsub

/-- The physical peak time `tStar ≥ 0` is a global maximizer of `I` on `[0, ∞)`. -/
theorem IsSIRSolution.isMaxOn_i_peakTime {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) {tStar : ℝ} (ht : 0 ≤ tStar) (hpeak : (b / a) * S tStar = 1) :
    IsMaxOn I (Set.Ici 0) tStar := by
  have hres := (h.rescaled ha).isMaxOn_i_peakTime (div_pos hb ha) hS₀ hI₀
    (mul_nonneg ha.le ht) (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  intro t (ht_nonneg : 0 ≤ t)
  have hsub := hres (mul_nonneg ha.le ht_nonneg)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hsub

/-- For all `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, there exists `T ≥ 0` such that
`I` decreases strictly on `[T, ∞)`. -/
theorem IsSIRSolution.eventually_strictAntiOn_i {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    ∃ T ≥ 0, StrictAntiOn I (Set.Ici T) := by
  obtain ⟨T, hT_nonneg, hanti⟩ := (h.rescaled ha).eventually_strictAntiOn_i (div_pos hb ha) hS₀ hI₀
  refine ⟨T / a, div_nonneg hT_nonneg ha.le, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  have h1 : T ≤ a * t₁ := (div_le_iff₀' ha).mp ht₁
  have h2 : T ≤ a * t₂ := (div_le_iff₀' ha).mp ht₂
  have hsub := hanti h1 h2 (mul_lt_mul_of_pos_left hlt ha)
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hsub

/-- Along a physical-time SIR solution at a peak time `tStar > 0` with `(b / a) * S tStar = 1`,
there exists `δ ∈ (0, tStar)` such that `I (tStar - δ) < I (tStar + δ)`. -/
theorem IsSIRSolution.exists_i_sub_lt_i_add_peakTime
    {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ} (h : IsSIRSolution b a S₀ I₀ S I R)
    (hb : 0 < b) (ha : 0 < a) (hI₀ : 0 < I₀) {tStar : ℝ} (ht : 0 < tStar)
    (hpeak : (b / a) * S tStar = 1) :
    ∃ δ ∈ Set.Ioo 0 tStar, I (tStar - δ) < I (tStar + δ) := by
  obtain ⟨δ', hδ', hlt⟩ := (h.rescaled ha).exists_i_sub_lt_i_add_peakTime (div_pos hb ha) hI₀
    (mul_pos ha ht) (by simpa [mul_div_cancel_left₀ _ ha.ne'] using hpeak)
  refine ⟨δ' / a, ⟨div_pos hδ'.1 ha, (div_lt_iff₀' ha).mpr hδ'.2⟩, ?_⟩
  have hsub : (a * tStar - δ') / a = tStar - δ' / a := by
    rw [sub_div, mul_div_cancel_left₀ _ ha.ne']
  have hadd : (a * tStar + δ') / a = tStar + δ' / a := by
    rw [add_div, mul_div_cancel_left₀ _ ha.ne']
  simpa [hsub, hadd] using hlt

/-- Asymmetry of physical-time `I` about its peak time `tStar > 0`: `I` is not symmetric about
`tStar` on `[0, tStar]`. -/
theorem IsSIRSolution.not_symm_i_about_peakTime
    {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ} (h : IsSIRSolution b a S₀ I₀ S I R)
    (hb : 0 < b) (ha : 0 < a) (hI₀ : 0 < I₀) {tStar : ℝ} (ht : 0 < tStar)
    (hpeak : (b / a) * S tStar = 1) :
    ¬ (∀ δ ∈ Set.Icc 0 tStar, I (tStar - δ) = I (tStar + δ)) := by
  intro hsymm
  obtain ⟨δ, hδ, hlt⟩ := h.exists_i_sub_lt_i_add_peakTime hb ha hI₀ ht hpeak
  exact hlt.ne (hsymm δ ⟨hδ.1.le, hδ.2.le⟩)

/-! ### Comparative statics of peak infection values -/

/-- For fixed `S₀ ∈ (0, 1)`, the peak susceptible proportion `peakSusceptible r₀` decreases
strictly as `r₀` varies over `(1 / S₀, ∞)`. -/
theorem strictAntiOn_peakSusceptible {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictAntiOn peakSusceptible (Set.Ioi (1 / S₀)) := by
  have hpos : 0 < 1 / S₀ := one_div_pos.mpr hS₀.1
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [peakSusceptible_def, one_div]
  exact inv_strictAnti₀ (hpos.trans hr₁) hlt

/-- For fixed `S₀ ∈ (0, 1)`, `peakSusceptible r₀` converges to `S₀` as `r₀ → (1 / S₀)⁺`. -/
theorem tendsto_peakSusceptible_nhdsWithin {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto peakSusceptible (𝓝[>] (1 / S₀)) (𝓝 S₀) := by
  have hfn : peakSusceptible = fun r : ℝ ↦ r⁻¹ :=
    funext fun r ↦ by simp [peakSusceptible_def]
  rw [hfn]
  have hne : (1 / S₀ : ℝ) ≠ 0 := (one_div_pos.mpr hS₀.1).ne'
  have hval : (1 / S₀ : ℝ)⁻¹ = S₀ := by simp
  conv_rhs => rw [← hval]
  exact (continuousAt_inv₀ hne).continuousWithinAt.tendsto

/-- As `r₀ → ∞`, `peakSusceptible r₀` converges to `0`. -/
theorem tendsto_peakSusceptible_atTop :
    Tendsto peakSusceptible atTop (𝓝 0) := by
  have hfn : peakSusceptible = fun r : ℝ ↦ 1 / r := funext fun r ↦ peakSusceptible_def r
  rw [hfn]
  exact tendsto_const_nhds.div_atTop tendsto_id

private lemma hasDerivAt_peakInfected {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    HasDerivAt (fun r ↦ peakInfected r S₀) (Real.log (r₀ * S₀) / r₀ ^ 2) r₀ := by
  have hprod_pos : 0 < r₀ * S₀ := mul_pos hr₀ hS₀
  have hev : (fun r ↦ peakInfected r S₀) =ᶠ[𝓝 r₀]
      fun r ↦ 1 - r⁻¹ - r⁻¹ * Real.log (r * S₀) := by
    filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
    have hsum := peakSusceptible_add_peakInfected_add_peakRemoved r S₀
    rw [peakSusceptible_def, peakRemoved_eq_log_div hr hS₀, one_div] at hsum
    linarith
  have hd_inv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(r₀ ^ 2)⁻¹) r₀ :=
    hasDerivAt_inv hr₀.ne'
  have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log (r * S₀)) (S₀ / (r₀ * S₀)) r₀ := by
    have hm : HasDerivAt (fun r : ℝ ↦ r * S₀) S₀ r₀ := by
      simpa using (hasDerivAt_id r₀).mul_const S₀
    exact hm.log hprod_pos.ne'
  have hd_mul : HasDerivAt (fun r : ℝ ↦ r⁻¹ * Real.log (r * S₀))
      (-(r₀ ^ 2)⁻¹ * Real.log (r₀ * S₀) + r₀⁻¹ * (S₀ / (r₀ * S₀))) r₀ :=
    hd_inv.mul hd_log
  have hd_all : HasDerivAt (fun r : ℝ ↦ 1 - r⁻¹ - r⁻¹ * Real.log (r * S₀))
      (0 - -(r₀ ^ 2)⁻¹ - (-(r₀ ^ 2)⁻¹ * Real.log (r₀ * S₀) + r₀⁻¹ * (S₀ / (r₀ * S₀)))) r₀ :=
    ((hasDerivAt_const r₀ 1).sub hd_inv).sub hd_mul
  refine (hd_all.congr_of_eventuallyEq hev).congr_deriv ?_
  have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
  have hS₀_ne : S₀ ≠ 0 := hS₀.ne'
  field_simp
  ring

/-- For fixed `S₀ ∈ (0, 1)`, the peak infected proportion `peakInfected r₀ S₀` increases strictly
as `r₀` varies over `(1 / S₀, ∞)`. -/
theorem strictMonoOn_peakInfected {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun r₀ ↦ peakInfected r₀ S₀) (Set.Ioi (1 / S₀)) := by
  have hpos : 0 < 1 / S₀ := one_div_pos.mpr hS₀.1
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun r₀ ↦ Real.log (r₀ * S₀) / r₀ ^ 2) (convex_Ioi (1 / S₀))
    (fun r₀ hr₀ ↦ (hasDerivAt_peakInfected (hpos.trans hr₀) hS₀.1).continuousAt.continuousWithinAt)
    (fun r₀ hr₀ ↦ ?_) (fun r₀ hr₀ ↦ ?_)
  · rw [interior_Ioi] at hr₀
    exact (hasDerivAt_peakInfected (hpos.trans hr₀) hS₀.1).hasDerivWithinAt
  · rw [interior_Ioi] at hr₀
    have hr₀_pos : 0 < r₀ := hpos.trans hr₀
    have h1 : 1 / S₀ < r₀ := hr₀
    have hprod : 1 < r₀ * S₀ := (div_lt_iff₀ hS₀.1).mp h1
    exact div_pos (Real.log_pos hprod) (sq_pos_of_pos hr₀_pos)

/-- For fixed `S₀ ∈ (0, 1)`, `peakInfected r₀ S₀` converges to `1 - S₀` as `r₀ → (1 / S₀)⁺`. -/
theorem tendsto_peakInfected_nhdsWithin {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun r₀ ↦ peakInfected r₀ S₀) (𝓝[>] (1 / S₀)) (𝓝 (1 - S₀)) := by
  have hr₀_pos : 0 < 1 / S₀ := one_div_pos.mpr hS₀.1
  have hcont : ContinuousAt (fun r₀ ↦ peakInfected r₀ S₀) (1 / S₀) :=
    (hasDerivAt_peakInfected hr₀_pos hS₀.1).continuousAt
  have hval : peakInfected (1 / S₀) S₀ = 1 - S₀ := by
    rw [peakInfected_def, one_div_one_div, one_div_mul_cancel hS₀.1.ne', div_one, Real.log_one,
      mul_zero, add_zero]
  rw [← hval]
  exact hcont.continuousWithinAt.tendsto

private lemma hasDerivAt_peakRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    HasDerivAt (fun r ↦ peakRemoved r S₀) ((1 - Real.log (r₀ * S₀)) / r₀ ^ 2) r₀ := by
  have hprod_pos : 0 < r₀ * S₀ := mul_pos hr₀ hS₀
  have hev : (fun r ↦ peakRemoved r S₀) =ᶠ[𝓝 r₀] fun r ↦ r⁻¹ * Real.log (r * S₀) := by
    filter_upwards [Ioi_mem_nhds hr₀] with r (hr : 0 < r)
    rw [peakRemoved_eq_log_div hr hS₀, one_div]
  have hd_inv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(r₀ ^ 2)⁻¹) r₀ :=
    hasDerivAt_inv hr₀.ne'
  have hd_log : HasDerivAt (fun r : ℝ ↦ Real.log (r * S₀)) (S₀ / (r₀ * S₀)) r₀ := by
    have hm : HasDerivAt (fun r : ℝ ↦ r * S₀) S₀ r₀ := by
      simpa using (hasDerivAt_id r₀).mul_const S₀
    exact hm.log hprod_pos.ne'
  have hd_mul := hd_inv.mul hd_log
  refine (hd_mul.congr_of_eventuallyEq hev).congr_deriv ?_
  have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
  have hS₀_ne : S₀ ≠ 0 := hS₀.ne'
  field_simp
  ring

/-- For fixed `S₀ ∈ (0, 1)`, the peak removed proportion `peakRemoved r₀ S₀` increases strictly
as `r₀` varies over `(1 / S₀, exp 1 / S₀]`. -/
theorem strictMonoOn_peakRemoved_Ioc {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun r₀ ↦ peakRemoved r₀ S₀) (Set.Ioc (1 / S₀) (Real.exp 1 / S₀)) := by
  have hpos : 0 < 1 / S₀ := one_div_pos.mpr hS₀.1
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun r₀ ↦ (1 - Real.log (r₀ * S₀)) / r₀ ^ 2)
    (convex_Ioc (1 / S₀) (Real.exp 1 / S₀))
    (fun r₀ hr₀ ↦ (hasDerivAt_peakRemoved (hpos.trans hr₀.1) hS₀.1).continuousAt.continuousWithinAt)
    (fun r₀ hr₀ ↦ ?_) (fun r₀ hr₀ ↦ ?_)
  · rw [interior_Ioc] at hr₀
    exact (hasDerivAt_peakRemoved (hpos.trans hr₀.1) hS₀.1).hasDerivWithinAt
  · rw [interior_Ioc] at hr₀
    have hr₀_pos : 0 < r₀ := hpos.trans hr₀.1
    have hprod_lt : r₀ * S₀ < Real.exp 1 := (lt_div_iff₀ hS₀.1).mp hr₀.2
    have hlog_lt : Real.log (r₀ * S₀) < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (mul_pos hr₀_pos hS₀.1) hprod_lt
    exact div_pos (sub_pos.mpr hlog_lt) (sq_pos_of_pos hr₀_pos)

/-- For fixed `S₀ ∈ (0, 1)`, the peak removed proportion `peakRemoved r₀ S₀` decreases strictly
as `r₀` varies over `[exp 1 / S₀, ∞)`. -/
theorem strictAntiOn_peakRemoved_Ici {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun r₀ ↦ peakRemoved r₀ S₀) (Set.Ici (Real.exp 1 / S₀)) := by
  have hpos : 0 < Real.exp 1 / S₀ := div_pos (Real.exp_pos 1) hS₀.1
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun r₀ ↦ (1 - Real.log (r₀ * S₀)) / r₀ ^ 2)
    (convex_Ici (Real.exp 1 / S₀))
    (fun r₀ hr₀ ↦
      (hasDerivAt_peakRemoved (hpos.trans_le hr₀) hS₀.1).continuousAt.continuousWithinAt)
    (fun r₀ hr₀ ↦ ?_) (fun r₀ hr₀ ↦ ?_)
  · rw [interior_Ici] at hr₀
    exact (hasDerivAt_peakRemoved (hpos.trans hr₀) hS₀.1).hasDerivWithinAt
  · rw [interior_Ici] at hr₀
    have hr₀_pos : 0 < r₀ := hpos.trans hr₀
    have hexp_lt : Real.exp 1 < r₀ * S₀ := (div_lt_iff₀ hS₀.1).mp hr₀
    have hlog_gt : 1 < Real.log (r₀ * S₀) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlog_gt) (sq_pos_of_pos hr₀_pos)

/-- For fixed `S₀ ∈ (0, 1)`, `peakRemoved r₀ S₀` attains its global maximum on `(1 / S₀, ∞)` at
`r₀ = exp 1 / S₀`. -/
theorem isMaxOn_peakRemoved_exp_div {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    IsMaxOn (fun r₀ ↦ peakRemoved r₀ S₀) (Set.Ioi (1 / S₀)) (Real.exp 1 / S₀) := by
  have hlt_exp : 1 / S₀ < Real.exp 1 / S₀ :=
    div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr zero_lt_one) hS₀.1
  intro r₀ (hr₀ : 1 / S₀ < r₀)
  rcases le_total r₀ (Real.exp 1 / S₀) with hle | hge
  · exact (strictMonoOn_peakRemoved_Ioc hS₀).monotoneOn
      ⟨hr₀, hle⟩ ⟨hlt_exp, le_rfl⟩ hle
  · exact (strictAntiOn_peakRemoved_Ici hS₀).antitoneOn le_rfl hge hge

/-- Value `peakRemoved (exp 1 / S₀) S₀ = S₀ / exp 1` at the maximizing basic reproduction
number. -/
theorem peakRemoved_exp_div {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    peakRemoved (Real.exp 1 / S₀) S₀ = S₀ / Real.exp 1 := by
  have hr₀ : 0 < Real.exp 1 / S₀ := div_pos (Real.exp_pos 1) hS₀.1
  rw [peakRemoved_eq_log_div hr₀ hS₀.1, div_mul_cancel₀ _ hS₀.1.ne', Real.log_exp]
  field_simp

/-- For fixed `S₀ ∈ (0, 1)`, `peakRemoved r₀ S₀` converges to `0` as `r₀ → (1 / S₀)⁺`. -/
theorem tendsto_peakRemoved_nhdsWithin {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun r₀ ↦ peakRemoved r₀ S₀) (𝓝[>] (1 / S₀)) (𝓝 0) := by
  have hr₀_pos : 0 < 1 / S₀ := one_div_pos.mpr hS₀.1
  have hcont : ContinuousAt (fun r₀ ↦ peakRemoved r₀ S₀) (1 / S₀) :=
    (hasDerivAt_peakRemoved hr₀_pos hS₀.1).continuousAt
  have hval : peakRemoved (1 / S₀) S₀ = 0 := by
    rw [peakRemoved_eq_log_div hr₀_pos hS₀.1, one_div_mul_cancel hS₀.1.ne', Real.log_one, mul_zero]
  rw [← hval]
  exact hcont.continuousWithinAt.tendsto

/-- For fixed `S₀ ∈ (0, 1)`, `peakRemoved r₀ S₀` converges to `0` as `r₀ → ∞`. -/
theorem tendsto_peakRemoved_atTop {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun r₀ ↦ peakRemoved r₀ S₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r₀ : ℝ ↦ Real.log r₀ / r₀) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun r₀ : ℝ ↦ Real.log S₀ / r₀) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hadd : Tendsto (fun r₀ : ℝ ↦ Real.log r₀ / r₀ + Real.log S₀ / r₀) atTop (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r₀ (hr₀ : 0 < r₀)
  rw [peakRemoved_eq_log_div hr₀ hS₀.1, Real.log_mul hr₀.ne' hS₀.1.ne']
  ring

/-- For fixed `S₀ ∈ (0, 1)`, `peakInfected r₀ S₀` converges to `1` as `r₀ → ∞`. -/
theorem tendsto_peakInfected_atTop {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun r₀ ↦ peakInfected r₀ S₀) atTop (𝓝 1) := by
  have hsub : Tendsto (fun r₀ : ℝ ↦ 1 - peakSusceptible r₀ - peakRemoved r₀ S₀) atTop
      (𝓝 (1 - 0 - 0)) :=
    (tendsto_const_nhds.sub tendsto_peakSusceptible_atTop).sub (tendsto_peakRemoved_atTop hS₀)
  have hzero : (1 - 0 - 0 : ℝ) = 1 := by ring
  rw [hzero] at hsub
  refine hsub.congr fun r₀ ↦ ?_
  linarith [peakSusceptible_add_peakInfected_add_peakRemoved r₀ S₀]

/-- Universal upper bound `peakRemoved r₀ S₀ ≤ S₀ / exp 1` for all `r₀ > 0` and `S₀ > 0`. -/
theorem peakRemoved_le_div_exp {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    peakRemoved r₀ S₀ ≤ S₀ / Real.exp 1 := by
  have hpos : 0 < r₀ * S₀ / Real.exp 1 := div_pos (mul_pos hr₀ hS₀) (Real.exp_pos 1)
  have hlog : Real.log (r₀ * S₀ / Real.exp 1) ≤ r₀ * S₀ / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (mul_pos hr₀ hS₀).ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hlog_le : Real.log (r₀ * S₀) ≤ r₀ * S₀ / Real.exp 1 := by linarith
  rw [peakRemoved_eq_log_div hr₀ hS₀]
  have hmul := mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hr₀).le
  have hrw : (1 / r₀) * (r₀ * S₀ / Real.exp 1) = S₀ / Real.exp 1 := by
    field_simp [hr₀.ne']
  rwa [hrw] at hmul

/-- Universal strict upper bound `peakRemoved r₀ S₀ < 1 / exp 1` for all `r₀ > 0` and
`S₀ ∈ (0, 1)`. -/
theorem peakRemoved_lt_inv_exp {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    peakRemoved r₀ S₀ < 1 / Real.exp 1 :=
  (peakRemoved_le_div_exp hr₀ hS₀.1).trans_lt
    (div_lt_div_of_pos_right hS₀.2 (Real.exp_pos 1))

end Papers.arxiv_2104_12029


