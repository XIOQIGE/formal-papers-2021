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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.DenselyOrdered

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Final Epidemic Size and Asymptotic Behavior in the SIR Model

This module formalizes the long-time asymptotic behavior and final-size equation of the classical
SIR epidemic model from William G. Faris, *"The SIR model of an epidemic"* (`arXiv:2104.12029v1`).

For a closed population with basic reproduction number `r₀ > 0` and initial proportions
`S₀ ∈ (0, 1)` and `I₀ = 1 - S₀`, the final removed proportion `R_∞` is the unique root in `(0, 1)`
of the transcendental equation `1 - R = S₀ * exp (-r₀ * R)`, and `S_∞ = 1 - R_∞`. As time
`t → ∞`, `R t → R_∞`, `S t → S_∞`, and `I t → 0`. Moreover, `R_∞` increases strictly toward `1`
as `r₀ → ∞`. When the effective reproduction number satisfies `r₀ * S₀ > 1`, `S_∞ < 1 / r₀`
(equivalently `1 - 1 / r₀ < R_∞`), and the fixed-point iteration
`R_{n+1} = 1 - S₀ * exp (-r₀ * R_n)` starting from `1 - 1 / r₀` increases strictly to `R_∞` (both
for `S₀ ∈ (0, 1)` and in the limiting case `S₀ = 1` with `r₀ > 1`).

## Main declarations

* `existsUnique_finalRemoved`, `finalRemoved`, `finalSusceptible`: existence, uniqueness, and
  definitions of the limiting removed and susceptible proportions `R_∞` and `S_∞`.
* `strictMonoOn_finalRemoved`, `strictAntiOn_finalSusceptible`, `tendsto_finalRemoved_atTop`:
  strict monotonicity of `R_∞` and strict antitonicity of `S_∞` with respect to `r₀ > 0`,
  together with `R_∞ → 1` as `r₀ → ∞`.
* `IsRescaledSIRSolution.r_lt_finalRemoved`, `IsRescaledSIRSolution.finalSusceptible_lt_s`,
  `IsRescaledSIRSolution.tendsto_r_atTop`, `IsRescaledSIRSolution.tendsto_s_atTop`,
  `IsRescaledSIRSolution.tendsto_i_atTop` (and physical-time `IsSIRSolution` transfers):
  strict bounds and long-time convergence along SIR trajectories.
* `finalSusceptible_lt_inv`, `one_sub_inv_lt_finalRemoved`, `limitFinalRemoved`,
  `strictMonoOn_limitFinalRemoved`, `tendsto_limitFinalRemoved_atTop`,
  `tendsto_finalRemoved_nhdsWithin_one`, `sirFixedPtIter`, `strictMono_sirFixedPtIter`,
  `tendsto_sirFixedPtIter`, `strictMono_sirFixedPtIter_one`, `tendsto_sirFixedPtIter_one`:
  sharp lower bound `1 - 1 / r₀ < R_∞`, limiting `S₀ = 1` final size, and monotone convergence
  of the fixed-point iteration.
-/

public section

namespace Papers.arxiv_2104_12029

open Filter Set Topology

/-! ### Auxiliary final-size function and uniqueness helpers -/

private noncomputable def finalSizeAux (r₀ S₀ R : ℝ) : ℝ :=
  S₀ * Real.exp (-r₀ * R) + R - 1

private lemma continuous_finalSizeAux (r₀ S₀ : ℝ) : Continuous (finalSizeAux r₀ S₀) := by
  unfold finalSizeAux
  fun_prop

private lemma hasDerivAt_finalSizeAux (r₀ S₀ R : ℝ) :
    HasDerivAt (finalSizeAux r₀ S₀) (1 - r₀ * S₀ * Real.exp (-r₀ * R)) R := by
  unfold finalSizeAux
  have h0 : HasDerivAt (fun x ↦ -r₀ * x) (-r₀) R := by
    simpa using (hasDerivAt_id R).const_mul (-r₀)
  have h1 : HasDerivAt (fun x ↦ S₀ * Real.exp (-r₀ * x))
      (S₀ * (Real.exp (-r₀ * R) * -r₀)) R :=
    (h0.exp).const_mul S₀
  have h2 : HasDerivAt (fun x ↦ S₀ * Real.exp (-r₀ * x) + x - 1)
      (S₀ * (Real.exp (-r₀ * R) * -r₀) + 1 - 0) R :=
    (h1.add (hasDerivAt_id R)).sub (hasDerivAt_const R 1)
  refine h2.congr_deriv ?_
  ring

private lemma strictMono_deriv_finalSizeAux {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀) :
    StrictMono (fun R ↦ 1 - r₀ * S₀ * Real.exp (-r₀ * R)) := by
  intro x y hxy
  have hexp : Real.exp (-r₀ * y) < Real.exp (-r₀ * x) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hr₀))
  have hmul : r₀ * S₀ * Real.exp (-r₀ * y) < r₀ * S₀ * Real.exp (-r₀ * x) :=
    mul_lt_mul_of_pos_left hexp (mul_pos hr₀ hS₀)
  linarith

private lemma lt_unique_pos_root_finalSizeAux {r₀ S₀ R₁ R₂ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hS₀_le : S₀ ≤ 1) (hR₁ : 0 < R₁) (h12 : R₁ < R₂)
    (hf1 : finalSizeAux r₀ S₀ R₁ = 0) (hf2 : finalSizeAux r₀ S₀ R₂ = 0) : False := by
  have hcont : Continuous (finalSizeAux r₀ S₀) := continuous_finalSizeAux r₀ S₀
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (finalSizeAux r₀ S₀)
    (fun x ↦ 1 - r₀ * S₀ * Real.exp (-r₀ * x)) hR₁ hcont.continuousOn
    (fun x _ ↦ hasDerivAt_finalSizeAux r₀ S₀ x)
  obtain ⟨c₂, hc₂, hderiv₂⟩ := exists_hasDerivAt_eq_zero h12 hcont.continuousOn
    (hf1.trans hf2.symm) (fun x _ ↦ hasDerivAt_finalSizeAux r₀ S₀ x)
  have hf0 : finalSizeAux r₀ S₀ 0 ≤ 0 := by
    simp only [finalSizeAux, mul_zero, Real.exp_zero, mul_one, add_zero]
    linarith
  have hderiv₁_nonneg : 0 ≤ 1 - r₀ * S₀ * Real.exp (-r₀ * c₁) := by
    rw [hslope₁, hf1, zero_sub, sub_zero]
    exact div_nonneg (neg_nonneg.mpr hf0) hR₁.le
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hlt := strictMono_deriv_finalSizeAux hr₀ hS₀ hc₁₂
  linarith

private lemma unique_pos_root_finalSizeAux {r₀ S₀ R₁ R₂ : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hS₀_le : S₀ ≤ 1) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hf1 : finalSizeAux r₀ S₀ R₁ = 0) (hf2 : finalSizeAux r₀ S₀ R₂ = 0) : R₁ = R₂ := by
  rcases lt_trichotomy R₁ R₂ with hlt | rfl | hgt
  · exact False.elim (lt_unique_pos_root_finalSizeAux hr₀ hS₀ hS₀_le hR₁ hlt hf1 hf2)
  · rfl
  · exact False.elim (lt_unique_pos_root_finalSizeAux hr₀ hS₀ hS₀_le hR₂ hgt hf2 hf1)

private lemma one_sub_inv_lt_root_finalSizeAux {r₀ S₀ R : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hS₀_le : S₀ ≤ 1) (hprod : 1 < r₀ * S₀) (hR : R ∈ Set.Ioo 0 1)
    (hfR : finalSizeAux r₀ S₀ R = 0) : 1 - 1 / r₀ < R := by
  let Rstar : ℝ := (1 / r₀) * Real.log (r₀ * S₀)
  have hlog_pos : 0 < Real.log (r₀ * S₀) := Real.log_pos hprod
  have hRstar_pos : 0 < Rstar := mul_pos (one_div_pos.mpr hr₀) hlog_pos
  have hlog_lt : Real.log (r₀ * S₀) < r₀ * S₀ - 1 :=
    Real.log_lt_sub_one_of_pos (mul_pos hr₀ hS₀) hprod.ne'
  have hRstar_lt_sub : Rstar < S₀ - 1 / r₀ := by
    have hmul := mul_lt_mul_of_pos_left hlog_lt (one_div_pos.mpr hr₀)
    have hrw : (1 / r₀) * (r₀ * S₀ - 1) = S₀ - 1 / r₀ := by
      field_simp [hr₀.ne']
    rwa [hrw] at hmul
  have hRstar_lt_one : Rstar < 1 := by linarith [one_div_pos.mpr hr₀]
  have hf_star : finalSizeAux r₀ S₀ Rstar < 0 := by
    have hexp_arg : -r₀ * Rstar = -Real.log (r₀ * S₀) := by
      dsimp [Rstar]
      field_simp [hr₀.ne']
    have hexp_val : S₀ * Real.exp (-r₀ * Rstar) = 1 / r₀ := by
      rw [hexp_arg, Real.exp_neg, Real.exp_log (mul_pos hr₀ hS₀)]
      field_simp [hr₀.ne', hS₀.ne']
    have hsub : finalSizeAux r₀ S₀ Rstar = 1 / r₀ + Rstar - 1 := by
      dsimp [finalSizeAux]
      rw [hexp_val]
    linarith
  have hf_one : 0 < finalSizeAux r₀ S₀ 1 := by
    simp only [finalSizeAux, mul_one, add_sub_cancel_right]
    exact mul_pos hS₀ (Real.exp_pos (-r₀))
  have hivt : (0 : ℝ) ∈ Set.Icc (finalSizeAux r₀ S₀ Rstar) (finalSizeAux r₀ S₀ 1) :=
    ⟨hf_star.le, hf_one.le⟩
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc hRstar_lt_one.le
    (continuous_finalSizeAux r₀ S₀).continuousOn hivt
  have hR'_pos : 0 < R' := hRstar_pos.trans_le hR'_mem.1
  have hRstar_lt_R' : Rstar < R' := by
    refine lt_of_le_of_ne hR'_mem.1 ?_
    rintro rfl
    linarith
  have hR_eq : R = R' :=
    unique_pos_root_finalSizeAux hr₀ hS₀ hS₀_le hR.1 hR'_pos hfR hR'_eq
  have hRstar_lt_R : Rstar < R := hR_eq ▸ hRstar_lt_R'
  have hexp_lt : S₀ * Real.exp (-r₀ * R) < 1 / r₀ := by
    have harg : -r₀ * R < -r₀ * Rstar :=
      mul_lt_mul_of_neg_left hRstar_lt_R (neg_lt_zero.mpr hr₀)
    have hexp := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hS₀
    have hexp_arg : -r₀ * Rstar = -Real.log (r₀ * S₀) := by
      dsimp [Rstar]
      field_simp [hr₀.ne']
    have hexp_val : S₀ * Real.exp (-r₀ * Rstar) = 1 / r₀ := by
      rw [hexp_arg, Real.exp_neg, Real.exp_log (mul_pos hr₀ hS₀)]
      field_simp [hr₀.ne', hS₀.ne']
    rwa [hexp_val] at hexp
  have h1R : 1 - R = S₀ * Real.exp (-r₀ * R) := by
    dsimp [finalSizeAux] at hfR
    linarith
  linarith

/-! ### Final-size equation and unique root -/

/-- For any basic reproduction number `r₀ > 0` and initial susceptible proportion `S₀ ∈ (0, 1)`,
the final-size equation `1 - R = S₀ * exp (-r₀ * R)` has a unique solution `R ∈ (0, 1)`. -/
theorem existsUnique_finalRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    ∃! R ∈ Set.Ioo (0 : ℝ) 1, 1 - R = S₀ * Real.exp (-r₀ * R) := by
  have hf0 : finalSizeAux r₀ S₀ 0 < 0 := by
    simp only [finalSizeAux, mul_zero, Real.exp_zero, mul_one, add_zero]
    linarith [hS₀.2]
  have hf1 : 0 < finalSizeAux r₀ S₀ 1 := by
    simp only [finalSizeAux, mul_one, add_sub_cancel_right]
    exact mul_pos hS₀.1 (Real.exp_pos (-r₀))
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_finalSizeAux r₀ S₀).continuousOn ⟨hf0.le, hf1.le⟩
  have hR_pos : 0 < R := by
    refine lt_of_le_of_ne hR_Icc.1 ?_
    rintro rfl
    linarith
  have hR_lt : R < 1 := by
    refine lt_of_le_of_ne hR_Icc.2 ?_
    rintro rfl
    linarith
  refine ⟨R, ⟨⟨hR_pos, hR_lt⟩, ?_⟩, ?_⟩
  · dsimp [finalSizeAux] at hR_eq
    linarith
  · rintro R' ⟨hR'_Ioo, hR'_eq⟩
    have hfR' : finalSizeAux r₀ S₀ R' = 0 := by
      dsimp [finalSizeAux]
      linarith
    exact unique_pos_root_finalSizeAux hr₀ hS₀.1 hS₀.2.le hR'_Ioo.1 hR_pos hfR' hR_eq

/-- The limiting removed proportion `R_∞` solving `1 - R = S₀ * exp (-r₀ * R)` in `(0, 1)` when
`r₀ > 0` and `S₀ ∈ (0, 1)`, and `0` otherwise. -/
@[expose] noncomputable def finalRemoved (r₀ S₀ : ℝ) : ℝ :=
  if h : 0 < r₀ ∧ S₀ ∈ Set.Ioo 0 1 then
    Classical.choose (existsUnique_finalRemoved h.1 h.2).exists
  else 0

/-- Unfolding lemma for `finalRemoved`. -/
theorem finalRemoved_def (r₀ S₀ : ℝ) :
    finalRemoved r₀ S₀ =
      if h : 0 < r₀ ∧ S₀ ∈ Set.Ioo 0 1 then
        Classical.choose (existsUnique_finalRemoved h.1 h.2).exists
      else 0 :=
  rfl

/-- The limiting susceptible proportion `S_∞ = 1 - R_∞`. -/
@[expose] noncomputable def finalSusceptible (r₀ S₀ : ℝ) : ℝ :=
  1 - finalRemoved r₀ S₀

/-- Unfolding lemma for `finalSusceptible`. -/
@[simp, grind =]
theorem finalSusceptible_def (r₀ S₀ : ℝ) :
    finalSusceptible r₀ S₀ = 1 - finalRemoved r₀ S₀ :=
  rfl

/-- The limiting removed proportion `finalRemoved r₀ S₀` lies in `(0, 1)` when `r₀ > 0` and
`S₀ ∈ (0, 1)`. -/
theorem finalRemoved_mem_Ioo {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    finalRemoved r₀ S₀ ∈ Set.Ioo 0 1 := by
  rw [finalRemoved_def, dite_eq_left ⟨hr₀, hS₀⟩]
  exact (Classical.choose_spec (existsUnique_finalRemoved hr₀ hS₀).exists).1

/-- Positivity of `finalRemoved r₀ S₀` when `r₀ > 0` and `S₀ ∈ (0, 1)`. -/
theorem finalRemoved_pos {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    0 < finalRemoved r₀ S₀ :=
  (finalRemoved_mem_Ioo hr₀ hS₀).1

/-- Strict upper bound `finalRemoved r₀ S₀ < 1` when `r₀ > 0` and `S₀ ∈ (0, 1)`. -/
theorem finalRemoved_lt_one {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    finalRemoved r₀ S₀ < 1 :=
  (finalRemoved_mem_Ioo hr₀ hS₀).2

/-- Transcendental final-size identity `1 - R_∞ = S₀ * exp (-r₀ * R_∞)` when `r₀ > 0` and
`S₀ ∈ (0, 1)`. -/
theorem finalRemoved_eq {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    1 - finalRemoved r₀ S₀ = S₀ * Real.exp (-r₀ * finalRemoved r₀ S₀) := by
  rw [finalRemoved_def, dite_eq_left ⟨hr₀, hS₀⟩]
  exact (Classical.choose_spec (existsUnique_finalRemoved hr₀ hS₀).exists).2

/-- Uniqueness characterization of `finalRemoved r₀ S₀` among nonnegative solutions of
`1 - R = S₀ * exp (-r₀ * R)`. -/
theorem eq_finalRemoved_of_nonneg {r₀ S₀ R : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hR : 0 ≤ R) (heq : 1 - R = S₀ * Real.exp (-r₀ * R)) :
    R = finalRemoved r₀ S₀ := by
  have hR_pos : 0 < R := by
    refine lt_of_le_of_ne hR ?_
    rintro rfl
    simp only [sub_zero, mul_zero, Real.exp_zero, mul_one] at heq
    linarith [hS₀.2]
  have hfR : finalSizeAux r₀ S₀ R = 0 := by
    dsimp [finalSizeAux]
    linarith
  have hf_fin : finalSizeAux r₀ S₀ (finalRemoved r₀ S₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [finalRemoved_eq hr₀ hS₀]
  exact unique_pos_root_finalSizeAux hr₀ hS₀.1 hS₀.2.le hR_pos
    (finalRemoved_pos hr₀ hS₀) hfR hf_fin

/-- Uniqueness characterization of `finalRemoved r₀ S₀` among solutions in `(0, 1)`. -/
theorem eq_finalRemoved_of_mem_Ioo {r₀ S₀ R : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hR : R ∈ Set.Ioo 0 1) (heq : 1 - R = S₀ * Real.exp (-r₀ * R)) :
    R = finalRemoved r₀ S₀ :=
  eq_finalRemoved_of_nonneg hr₀ hS₀ hR.1.le heq

/-- Positivity of `finalSusceptible r₀ S₀` when `r₀ > 0` and `S₀ ∈ (0, 1)`. -/
theorem finalSusceptible_pos {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    0 < finalSusceptible r₀ S₀ := by
  rw [finalSusceptible_def]
  linarith [finalRemoved_lt_one hr₀ hS₀]

/-- Strict upper bound `finalSusceptible r₀ S₀ < 1` when `r₀ > 0` and `S₀ ∈ (0, 1)`. -/
theorem finalSusceptible_lt_one {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    finalSusceptible r₀ S₀ < 1 := by
  rw [finalSusceptible_def]
  linarith [finalRemoved_pos hr₀ hS₀]

/-- Conservation identity `finalSusceptible r₀ S₀ + finalRemoved r₀ S₀ = 1`. -/
theorem finalSusceptible_add_finalRemoved (r₀ S₀ : ℝ) :
    finalSusceptible r₀ S₀ + finalRemoved r₀ S₀ = 1 := by
  rw [finalSusceptible_def, sub_add_cancel]

/-- Exponential formula `finalSusceptible r₀ S₀ = S₀ * exp (-r₀ * finalRemoved r₀ S₀)` when
`r₀ > 0` and `S₀ ∈ (0, 1)`. -/
theorem finalSusceptible_eq_exp {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    finalSusceptible r₀ S₀ = S₀ * Real.exp (-r₀ * finalRemoved r₀ S₀) := by
  rw [finalSusceptible_def, finalRemoved_eq hr₀ hS₀]

/-! ### Monotonicity and limit in the basic reproduction number -/

/-- For fixed `S₀ ∈ (0, 1)`, the limiting removed proportion `finalRemoved r₀ S₀` increases
strictly with `r₀` on `(0, ∞)`. -/
theorem strictMonoOn_finalRemoved {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun r₀ ↦ finalRemoved r₀ S₀) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  set R₁ : ℝ := finalRemoved r₁ S₀
  have hR₁_mem : R₁ ∈ Set.Ioo 0 1 := finalRemoved_mem_Ioo hr₁ hS₀
  have hR₁_eq : 1 - R₁ = S₀ * Real.exp (-r₁ * R₁) := finalRemoved_eq hr₁ hS₀
  have harg : -r₂ * R₁ < -r₁ * R₁ := mul_lt_mul_of_pos_right (neg_lt_neg hlt) hR₁_mem.1
  have hexp : S₀ * Real.exp (-r₂ * R₁) < 1 - R₁ := by
    rw [hR₁_eq]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hS₀.1
  have hf_R₁ : finalSizeAux r₂ S₀ R₁ < 0 := by
    dsimp [finalSizeAux]
    linarith
  have hf_one : 0 < finalSizeAux r₂ S₀ 1 := by
    simp only [finalSizeAux, mul_one, add_sub_cancel_right]
    exact mul_pos hS₀.1 (Real.exp_pos (-r₂))
  obtain ⟨R₂, hR₂_mem, hR₂_eq⟩ := intermediate_value_Icc hR₁_mem.2.le
    (continuous_finalSizeAux r₂ S₀).continuousOn ⟨hf_R₁.le, hf_one.le⟩
  have hR₁_lt_R₂ : R₁ < R₂ := by
    refine lt_of_le_of_ne hR₂_mem.1 ?_
    rintro rfl
    linarith
  have hR₂_lt_one : R₂ < 1 := by
    refine lt_of_le_of_ne hR₂_mem.2 ?_
    rintro rfl
    linarith
  have hR₂_Ioo : R₂ ∈ Set.Ioo 0 1 := ⟨hR₁_mem.1.trans hR₁_lt_R₂, hR₂_lt_one⟩
  have hR₂_fin : R₂ = finalRemoved r₂ S₀ := by
    refine eq_finalRemoved_of_mem_Ioo hr₂ hS₀ hR₂_Ioo ?_
    dsimp [finalSizeAux] at hR₂_eq
    linarith
  dsimp only
  rw [← hR₂_fin]
  exact hR₁_lt_R₂

/-- For fixed `S₀ ∈ (0, 1)`, the limiting susceptible proportion `finalSusceptible r₀ S₀`
decreases strictly with `r₀` on `(0, ∞)`. -/
theorem strictAntiOn_finalSusceptible {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun r₀ ↦ finalSusceptible r₀ S₀) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [finalSusceptible_def]
  exact sub_lt_sub_left (strictMonoOn_finalRemoved hS₀ hr₁ hr₂ hlt) 1

/-- For fixed `S₀ ∈ (0, 1)`, the limiting removed proportion `finalRemoved r₀ S₀` converges to
`1` as `r₀ → ∞`. -/
theorem tendsto_finalRemoved_atTop {S₀ : ℝ} (hS₀ : S₀ ∈ Set.Ioo 0 1) :
    Tendsto (fun r₀ ↦ finalRemoved r₀ S₀) atTop (𝓝 1) := by
  set c : ℝ := finalRemoved 1 S₀
  have hc_pos : 0 < c := finalRemoved_pos zero_lt_one hS₀
  have hlower_tendsto : Tendsto (fun r₀ ↦ 1 - S₀ * Real.exp (-r₀ * c)) atTop (𝓝 1) := by
    have hmul : Tendsto (fun r₀ ↦ -c * r₀) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
    have hexp : Tendsto (fun r₀ ↦ Real.exp (-r₀ * c)) atTop (𝓝 0) := by
      have h' := Real.tendsto_exp_atBot.comp hmul
      refine h'.congr fun r₀ ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      ring
    have hlim : Tendsto (fun r₀ ↦ 1 - S₀ * Real.exp (-r₀ * c)) atTop (𝓝 (1 - S₀ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp)
    simpa using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun r₀ hr₀ ↦ ?_⟩
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
    have hc_le : c ≤ finalRemoved r₀ S₀ :=
      (strictMonoOn_finalRemoved hS₀).monotoneOn zero_lt_one hr₀_pos hr₀
    have harg : -r₀ * finalRemoved r₀ S₀ ≤ -r₀ * c :=
      mul_le_mul_of_nonpos_left hc_le (neg_nonpos.mpr hr₀_pos.le)
    have hexp : S₀ * Real.exp (-r₀ * finalRemoved r₀ S₀) ≤ S₀ * Real.exp (-r₀ * c) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hS₀.1.le
    linarith [finalRemoved_eq hr₀_pos hS₀]
  · refine eventually_atTop.mpr ⟨1, fun r₀ hr₀ ↦ ?_⟩
    exact (finalRemoved_lt_one (zero_lt_one.trans_le hr₀) hS₀).le

/-! ### Long-time convergence along SIR trajectories -/

/-- Along a rescaled SIR solution with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the removed
proportion `R τ` remains strictly below `finalRemoved r₀ S₀` for all `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.r_lt_finalRemoved {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    R τ < finalRemoved r₀ S₀ := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  have hne : ∀ s ≥ 0, R s ≠ finalRemoved r₀ S₀ := by
    intro s hs heq
    have hI_pos := h.i_pos hI₀_pos hs
    have hI_eq := h.i_eq_of_r hsum hs
    rw [heq] at hI_eq
    linarith [finalRemoved_eq hr₀ hS₀]
  by_contra hle
  push Not at hle
  have hR0 : R 0 < finalRemoved r₀ S₀ := by
    rw [h.r_zero]
    exact finalRemoved_pos hr₀ hS₀
  have hcont : ContinuousOn R (Set.Icc 0 τ) := h.continuousOn_r.mono Icc_subset_Ici_self
  obtain ⟨τ₀, hτ₀, hRτ₀⟩ := intermediate_value_Icc hτ hcont ⟨hR0.le, hle⟩
  exact hne τ₀ hτ₀.1 hRτ₀

/-- Along a rescaled SIR solution with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the
susceptible proportion `S τ` remains strictly above `finalSusceptible r₀ S₀` for all `τ ≥ 0`. -/
theorem IsRescaledSIRSolution.finalSusceptible_lt_s {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    finalSusceptible r₀ S₀ < S τ := by
  rw [finalSusceptible_eq_exp hr₀ hS₀, h.s_eq_exp hτ]
  have harg : -r₀ * finalRemoved r₀ S₀ < -r₀ * R τ :=
    mul_lt_mul_of_neg_left (h.r_lt_finalRemoved hr₀ hS₀ hI₀ hτ) (neg_lt_zero.mpr hr₀)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hS₀.1

/-- Along a rescaled SIR solution with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the removed
proportion `R τ` converges to `finalRemoved r₀ S₀` as `τ → ∞`. -/
theorem IsRescaledSIRSolution.tendsto_r_atTop {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto R atTop (𝓝 (finalRemoved r₀ S₀)) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  let Rext : ℝ → ℝ := fun τ ↦ R (max τ 0)
  have hRext_mono : Monotone Rext := fun τ₁ τ₂ hτ ↦
    (h.strictMonoOn_r hI₀_pos).monotoneOn (le_max_right τ₁ 0) (le_max_right τ₂ 0)
      (max_le_max hτ le_rfl)
  have hRext_bdd : BddAbove (Set.range Rext) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact (h.r_lt_one hS₀.1 hI₀_pos hsum (le_max_right τ 0)).le
  set L : ℝ := iSup Rext
  have hRext_tendsto : Tendsto Rext atTop (𝓝 L) :=
    tendsto_atTop_ciSup hRext_mono hRext_bdd
  have hR_tendsto : Tendsto R atTop (𝓝 L) := by
    refine hRext_tendsto.congr' (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩)
    simp [Rext, max_eq_left hτ]
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hR_tendsto (eventually_atTop.mpr ⟨0, fun τ hτ ↦ h.r_nonneg hI₀_pos hτ⟩)
  set L_I : ℝ := 1 - S₀ * Real.exp (-r₀ * L) - L
  have hI_tendsto : Tendsto I atTop (𝓝 L_I) := by
    have hcont : Continuous (fun r : ℝ ↦ 1 - S₀ * Real.exp (-r₀ * r) - r) := by fun_prop
    have hcomp := hcont.continuousAt.tendsto.comp hR_tendsto
    refine hcomp.congr' (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩)
    exact (h.i_eq_of_r hsum hτ).symm
  have hL_I_nonneg : 0 ≤ L_I :=
    ge_of_tendsto hI_tendsto (eventually_atTop.mpr ⟨0, fun τ hτ ↦ (h.i_pos hI₀_pos hτ).le⟩)
  have hL_I_zero : L_I = 0 := by
    by_contra hne
    have hL_I_pos : 0 < L_I := lt_of_le_of_ne hL_I_nonneg (Ne.symm hne)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hI_tendsto (Ioi_mem_nhds (half_lt_self hL_I_pos)))
    let T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
    let τ : ℝ := T + 2 / L_I + 1
    have hT_lt_τ : T < τ := by
      have h2 : 0 < 2 / L_I := div_pos two_pos hL_I_pos
      linarith
    have hτ_nonneg : 0 ≤ τ := hT_nonneg.trans hT_lt_τ.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope R I hT_lt_τ
      (h.continuousOn_r.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_nonneg)))
      (fun s hs ↦ h.hasDerivAt_r (hT_nonneg.trans hs.1.le))
    have hc_ge : T₀ ≤ c := (le_max_left T₀ 0).trans hc.1.le
    have hIc : L_I / 2 < I c := hT₀ c hc_ge
    have hR_diff : R τ - R T = I c * (τ - T) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hT_lt_τ.ne')]
    have hprod_gt : 1 < (L_I / 2) * (τ - T) := by
      have hτT : τ - T = 2 / L_I + 1 := by ring
      rw [hτT]
      have hcalc : (L_I / 2) * (2 / L_I + 1) = 1 + L_I / 2 := by
        field_simp [hL_I_pos.ne']
      linarith [half_pos hL_I_pos]
    have hRτ_gt : 1 < R τ := by
      have hmul := mul_lt_mul_of_pos_right hIc (sub_pos.mpr hT_lt_τ)
      linarith [h.r_nonneg hI₀_pos hT_nonneg]
    exact hRτ_gt.not_gt (h.r_lt_one hS₀.1 hI₀_pos hsum hτ_nonneg)
  have hL_eq : L = finalRemoved r₀ S₀ := by
    refine eq_finalRemoved_of_nonneg hr₀ hS₀ hL_nonneg ?_
    dsimp [L_I] at hL_I_zero
    linarith
  exact hL_eq ▸ hR_tendsto

/-- Along a rescaled SIR solution with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the
susceptible proportion `S τ` converges to `finalSusceptible r₀ S₀` as `τ → ∞`. -/
theorem IsRescaledSIRSolution.tendsto_s_atTop {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto S atTop (𝓝 (finalSusceptible r₀ S₀)) := by
  have hcont : Continuous (fun r : ℝ ↦ S₀ * Real.exp (-r₀ * r)) := by fun_prop
  have hcomp := hcont.continuousAt.tendsto.comp (h.tendsto_r_atTop hr₀ hS₀ hI₀)
  rw [← finalSusceptible_eq_exp hr₀ hS₀] at hcomp
  refine hcomp.congr' (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩)
  exact (h.s_eq_exp hτ).symm

/-- Along a rescaled SIR solution with `r₀ > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`, the infected
proportion `I τ` converges to `0` as `τ → ∞`. -/
theorem IsRescaledSIRSolution.tendsto_i_atTop {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto I atTop (𝓝 0) := by
  have hsum : S₀ + I₀ = 1 := by linarith
  have hlim : Tendsto (fun τ ↦ 1 - S τ - R τ) atTop
      (𝓝 (1 - finalSusceptible r₀ S₀ - finalRemoved r₀ S₀)) :=
    (tendsto_const_nhds.sub (h.tendsto_s_atTop hr₀ hS₀ hI₀)).sub
      (h.tendsto_r_atTop hr₀ hS₀ hI₀)
  have hzero : (1 - finalSusceptible r₀ S₀ - finalRemoved r₀ S₀ : ℝ) = 0 := by
    rw [finalSusceptible_def]
    ring
  rw [hzero] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩)
  linarith [h.sum_eq_one hsum hτ]

/-! ### Physical-time long-time transfers -/

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`,
the removed proportion `R t` remains strictly below `finalRemoved (b / a) S₀` for all `t ≥ 0`. -/
theorem IsSIRSolution.r_lt_finalRemoved {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {t : ℝ} (ht : 0 ≤ t) :
    R t < finalRemoved (b / a) S₀ := by
  have hres := (h.rescaled ha).r_lt_finalRemoved (div_pos hb ha) hS₀ hI₀ (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`,
the susceptible proportion `S t` remains strictly above `finalSusceptible (b / a) S₀` for all
`t ≥ 0`. -/
theorem IsSIRSolution.finalSusceptible_lt_s {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) {t : ℝ} (ht : 0 ≤ t) :
    finalSusceptible (b / a) S₀ < S t := by
  have hres := (h.rescaled ha).finalSusceptible_lt_s (div_pos hb ha) hS₀ hI₀
    (mul_nonneg ha.le ht)
  simpa [mul_div_cancel_left₀ t ha.ne'] using hres

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`,
the removed proportion `R t` converges to `finalRemoved (b / a) S₀` as `t → ∞`. -/
theorem IsSIRSolution.tendsto_r_atTop {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto R atTop (𝓝 (finalRemoved (b / a) S₀)) := by
  have hres := (h.rescaled ha).tendsto_r_atTop (div_pos hb ha) hS₀ hI₀
  have hcomp := hres.comp (tendsto_id.const_mul_atTop ha)
  refine hcomp.congr fun t ↦ ?_
  simp [mul_div_cancel_left₀ t ha.ne']

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`,
the susceptible proportion `S t` converges to `finalSusceptible (b / a) S₀` as `t → ∞`. -/
theorem IsSIRSolution.tendsto_s_atTop {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto S atTop (𝓝 (finalSusceptible (b / a) S₀)) := by
  have hres := (h.rescaled ha).tendsto_s_atTop (div_pos hb ha) hS₀ hI₀
  have hcomp := hres.comp (tendsto_id.const_mul_atTop ha)
  refine hcomp.congr fun t ↦ ?_
  simp [mul_div_cancel_left₀ t ha.ne']

/-- Along a physical-time SIR solution with `b > 0`, `a > 0`, `S₀ ∈ (0, 1)`, and `I₀ = 1 - S₀`,
the infected proportion `I t` converges to `0` as `t → ∞`. -/
theorem IsSIRSolution.tendsto_i_atTop {b a S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsSIRSolution b a S₀ I₀ S I R) (hb : 0 < b) (ha : 0 < a)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) :
    Tendsto I atTop (𝓝 0) := by
  have hres := (h.rescaled ha).tendsto_i_atTop (div_pos hb ha) hS₀ hI₀
  have hcomp := hres.comp (tendsto_id.const_mul_atTop ha)
  refine hcomp.congr fun t ↦ ?_
  simp [mul_div_cancel_left₀ t ha.ne']

/-! ### Lower bound, limiting `S₀ = 1` final size, and fixed-point iteration -/

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`, the limiting removed proportion satisfies
`1 - 1 / r₀ < finalRemoved r₀ S₀`. -/
theorem one_sub_inv_lt_finalRemoved {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) : 1 - 1 / r₀ < finalRemoved r₀ S₀ := by
  have hf : finalSizeAux r₀ S₀ (finalRemoved r₀ S₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [finalRemoved_eq hr₀ hS₀]
  exact one_sub_inv_lt_root_finalSizeAux hr₀ hS₀.1 hS₀.2.le hprod
    (finalRemoved_mem_Ioo hr₀ hS₀) hf

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`, the limiting susceptible proportion
satisfies `finalSusceptible r₀ S₀ < 1 / r₀`. -/
theorem finalSusceptible_lt_inv {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) : finalSusceptible r₀ S₀ < 1 / r₀ := by
  rw [finalSusceptible_def]
  linarith [one_sub_inv_lt_finalRemoved hr₀ hS₀ hprod]

/-- For `r₀ > 1`, the limiting final-size equation `1 - R = exp (-r₀ * R)` has a unique root
`R ∈ (0, 1)`. -/
theorem existsUnique_limitFinalRemoved {r₀ : ℝ} (hr₀ : 1 < r₀) :
    ∃! R ∈ Set.Ioo (0 : ℝ) 1, 1 - R = Real.exp (-r₀ * R) := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hf0 : finalSizeAux r₀ 1 0 = 0 := by simp [finalSizeAux]
  have hd0 : HasDerivAt (finalSizeAux r₀ 1) (1 - r₀) 0 := by
    simpa using hasDerivAt_finalSizeAux r₀ 1 0
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd0
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), slope (finalSizeAux r₀ 1) 0 δ < 0 :=
    hslope (Iio_mem_nhds (sub_neg.mpr hr₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_dist : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    linarith [min_le_left (ε / 2) (1 / 2)]
  have hfδ : finalSizeAux r₀ 1 δ < 0 := by
    have hsp := hε hδ_dist hδ_pos.ne'
    rw [slope_def_field, hf0, sub_zero, sub_zero, div_neg_iff] at hsp
    rcases hsp with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · linarith
    · exact hneg
  have hf1 : 0 < finalSizeAux r₀ 1 1 := by
    simp only [finalSizeAux, one_mul, mul_one, add_sub_cancel_right]
    exact Real.exp_pos (-r₀)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hδ_lt_one.le
    (continuous_finalSizeAux r₀ 1).continuousOn ⟨hfδ.le, hf1.le⟩
  have hR_pos : 0 < R := hδ_pos.trans_le hR_Icc.1
  have hR_lt : R < 1 := by
    refine lt_of_le_of_ne hR_Icc.2 ?_
    rintro rfl
    linarith
  refine ⟨R, ⟨⟨hR_pos, hR_lt⟩, ?_⟩, ?_⟩
  · dsimp [finalSizeAux] at hR_eq
    linarith
  · rintro R' ⟨hR'_Ioo, hR'_eq⟩
    have hfR' : finalSizeAux r₀ 1 R' = 0 := by
      dsimp [finalSizeAux]
      linarith
    exact unique_pos_root_finalSizeAux hr₀_pos zero_lt_one le_rfl hR'_Ioo.1 hR_pos hfR' hR_eq

/-- The limiting removed proportion in the `S₀ = 1` approximation, solving `1 - R = exp (-r₀ * R)`
in `(0, 1)` when `r₀ > 1`, and `0` otherwise. -/
@[expose] noncomputable def limitFinalRemoved (r₀ : ℝ) : ℝ :=
  if h : 1 < r₀ then Classical.choose (existsUnique_limitFinalRemoved h).exists else 0

/-- Unfolding lemma for `limitFinalRemoved`. -/
theorem limitFinalRemoved_def (r₀ : ℝ) :
    limitFinalRemoved r₀ =
      if h : 1 < r₀ then Classical.choose (existsUnique_limitFinalRemoved h).exists else 0 :=
  rfl

/-- The limiting `S₀ = 1` removed proportion `limitFinalRemoved r₀` lies in `(0, 1)` when
`r₀ > 1`. -/
theorem limitFinalRemoved_mem_Ioo {r₀ : ℝ} (hr₀ : 1 < r₀) :
    limitFinalRemoved r₀ ∈ Set.Ioo 0 1 := by
  rw [limitFinalRemoved_def, dite_eq_left hr₀]
  exact (Classical.choose_spec (existsUnique_limitFinalRemoved hr₀).exists).1

/-- Positivity of `limitFinalRemoved r₀` when `r₀ > 1`. -/
theorem limitFinalRemoved_pos {r₀ : ℝ} (hr₀ : 1 < r₀) : 0 < limitFinalRemoved r₀ :=
  (limitFinalRemoved_mem_Ioo hr₀).1

/-- Strict upper bound `limitFinalRemoved r₀ < 1` when `r₀ > 1`. -/
theorem limitFinalRemoved_lt_one {r₀ : ℝ} (hr₀ : 1 < r₀) : limitFinalRemoved r₀ < 1 :=
  (limitFinalRemoved_mem_Ioo hr₀).2

/-- Transcendental identity `1 - limitFinalRemoved r₀ = exp (-r₀ * limitFinalRemoved r₀)` when
`r₀ > 1`. -/
theorem limitFinalRemoved_eq {r₀ : ℝ} (hr₀ : 1 < r₀) :
    1 - limitFinalRemoved r₀ = Real.exp (-r₀ * limitFinalRemoved r₀) := by
  rw [limitFinalRemoved_def, dite_eq_left hr₀]
  exact (Classical.choose_spec (existsUnique_limitFinalRemoved hr₀).exists).2

/-- Uniqueness characterization of `limitFinalRemoved r₀` among positive solutions of
`1 - R = exp (-r₀ * R)`. -/
theorem eq_limitFinalRemoved_of_pos {r₀ R : ℝ} (hr₀ : 1 < r₀) (hR : 0 < R)
    (heq : 1 - R = Real.exp (-r₀ * R)) : R = limitFinalRemoved r₀ := by
  have hfR : finalSizeAux r₀ 1 R = 0 := by
    dsimp [finalSizeAux]
    linarith
  have hf_lim : finalSizeAux r₀ 1 (limitFinalRemoved r₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [limitFinalRemoved_eq hr₀]
  exact unique_pos_root_finalSizeAux (zero_lt_one.trans hr₀) zero_lt_one le_rfl hR
    (limitFinalRemoved_pos hr₀) hfR hf_lim

/-- Uniqueness characterization of `limitFinalRemoved r₀` among solutions in `(0, 1)`. -/
theorem eq_limitFinalRemoved_of_mem_Ioo {r₀ R : ℝ} (hr₀ : 1 < r₀) (hR : R ∈ Set.Ioo 0 1)
    (heq : 1 - R = Real.exp (-r₀ * R)) : R = limitFinalRemoved r₀ :=
  eq_limitFinalRemoved_of_pos hr₀ hR.1 heq

/-- Sharp lower bound `1 - 1 / r₀ < limitFinalRemoved r₀` when `r₀ > 1`. -/
theorem one_sub_inv_lt_limitFinalRemoved {r₀ : ℝ} (hr₀ : 1 < r₀) :
    1 - 1 / r₀ < limitFinalRemoved r₀ := by
  have hf : finalSizeAux r₀ 1 (limitFinalRemoved r₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [limitFinalRemoved_eq hr₀]
  have hprod : (1 : ℝ) < r₀ * 1 := by simpa using hr₀
  exact one_sub_inv_lt_root_finalSizeAux (zero_lt_one.trans hr₀) zero_lt_one le_rfl hprod
    (limitFinalRemoved_mem_Ioo hr₀) hf

/-- The limiting `S₀ = 1` removed proportion `limitFinalRemoved r₀` increases strictly with `r₀`
on `(1, ∞)`. -/
theorem strictMonoOn_limitFinalRemoved : StrictMonoOn limitFinalRemoved (Set.Ioi 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  set R₁ : ℝ := limitFinalRemoved r₁
  have hR₁_mem : R₁ ∈ Set.Ioo 0 1 := limitFinalRemoved_mem_Ioo hr₁
  have hR₁_eq : 1 - R₁ = Real.exp (-r₁ * R₁) := limitFinalRemoved_eq hr₁
  have harg : -r₂ * R₁ < -r₁ * R₁ := mul_lt_mul_of_pos_right (neg_lt_neg hlt) hR₁_mem.1
  have hexp : Real.exp (-r₂ * R₁) < 1 - R₁ := by
    rw [hR₁_eq]
    exact Real.exp_lt_exp.mpr harg
  have hf_R₁ : finalSizeAux r₂ 1 R₁ < 0 := by
    dsimp [finalSizeAux]
    linarith
  have hf_one : 0 < finalSizeAux r₂ 1 1 := by
    simp only [finalSizeAux, one_mul, mul_one, add_sub_cancel_right]
    exact Real.exp_pos (-r₂)
  obtain ⟨R₂, hR₂_mem, hR₂_eq⟩ := intermediate_value_Icc hR₁_mem.2.le
    (continuous_finalSizeAux r₂ 1).continuousOn ⟨hf_R₁.le, hf_one.le⟩
  have hR₁_lt_R₂ : R₁ < R₂ := by
    refine lt_of_le_of_ne hR₂_mem.1 ?_
    rintro rfl
    linarith
  have hR₂_pos : 0 < R₂ := hR₁_mem.1.trans hR₁_lt_R₂
  have hR₂_lim : R₂ = limitFinalRemoved r₂ := by
    refine eq_limitFinalRemoved_of_pos hr₂ hR₂_pos ?_
    dsimp [finalSizeAux] at hR₂_eq
    linarith
  rw [← hR₂_lim]
  exact hR₁_lt_R₂

/-- The limiting `S₀ = 1` removed proportion `limitFinalRemoved r₀` converges to `1` as
`r₀ → ∞`. -/
theorem tendsto_limitFinalRemoved_atTop : Tendsto limitFinalRemoved atTop (𝓝 1) := by
  have hlower : Tendsto (fun r₀ : ℝ ↦ 1 - 1 / r₀) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r₀ : ℝ ↦ 1 / r₀) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · exact eventually_atTop.mpr ⟨2, fun r₀ hr₀ ↦
      (one_sub_inv_lt_limitFinalRemoved (by linarith)).le⟩
  · exact eventually_atTop.mpr ⟨2, fun r₀ hr₀ ↦
      (limitFinalRemoved_lt_one (by linarith)).le⟩

private lemma finalSizeAux_one_neg_of_Ioo {r₀ R : ℝ} (hr₀ : 1 < r₀)
    (hR : R ∈ Set.Ioo 0 (limitFinalRemoved r₀)) : finalSizeAux r₀ 1 R < 0 := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hR_lt_one : R < 1 := hR.2.trans (limitFinalRemoved_lt_one hr₀)
  have hne : finalSizeAux r₀ 1 R ≠ 0 := by
    intro heq
    have hEq : R = limitFinalRemoved r₀ := by
      refine eq_limitFinalRemoved_of_pos hr₀ hR.1 ?_
      dsimp [finalSizeAux] at heq
      linarith
    exact hR.2.ne hEq
  by_contra hle
  push Not at hle
  have hf0 : finalSizeAux r₀ 1 0 = 0 := by simp [finalSizeAux]
  have hd0 : HasDerivAt (finalSizeAux r₀ 1) (1 - r₀) 0 := by
    simpa using hasDerivAt_finalSizeAux r₀ 1 0
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd0
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), slope (finalSizeAux r₀ 1) 0 δ < 0 :=
    hslope (Iio_mem_nhds (sub_neg.mpr hr₀))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let δ : ℝ := min (ε / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hR.1)
  have hδ_lt_R : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR.1)
  have hδ_dist : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    linarith [min_le_left (ε / 2) (R / 2)]
  have hfδ : finalSizeAux r₀ 1 δ < 0 := by
    have hsp := hε hδ_dist hδ_pos.ne'
    rw [slope_def_field, hf0, sub_zero, sub_zero, div_neg_iff] at hsp
    rcases hsp with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · linarith
    · exact hneg
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc hδ_lt_R.le
    (continuous_finalSizeAux r₀ 1).continuousOn ⟨hfδ.le, hle⟩
  have hR'_pos : 0 < R' := hδ_pos.trans_le hR'_mem.1
  have hR'_eq_lim : R' = limitFinalRemoved r₀ := by
    refine eq_limitFinalRemoved_of_pos hr₀ hR'_pos ?_
    dsimp [finalSizeAux] at hR'_eq
    linarith
  linarith [hR'_mem.2, hR.2]

private lemma finalSizeAux_one_pos_of_Ioo {r₀ R : ℝ} (hr₀ : 1 < r₀)
    (hR : R ∈ Set.Ioo (limitFinalRemoved r₀) 1) : 0 < finalSizeAux r₀ 1 R := by
  have hne : finalSizeAux r₀ 1 R ≠ 0 := by
    intro heq
    have hEq : R = limitFinalRemoved r₀ := by
      refine eq_limitFinalRemoved_of_pos hr₀ ((limitFinalRemoved_pos hr₀).trans hR.1) ?_
      dsimp [finalSizeAux] at heq
      linarith
    exact hR.1.ne' hEq
  by_contra hle
  push Not at hle
  have hf1 : 0 < finalSizeAux r₀ 1 1 := by
    simp only [finalSizeAux, one_mul, mul_one, add_sub_cancel_right]
    exact Real.exp_pos (-r₀)
  obtain ⟨R', hR'_mem, hR'_eq⟩ := intermediate_value_Icc hR.2.le
    (continuous_finalSizeAux r₀ 1).continuousOn ⟨hle, hf1.le⟩
  have hR'_pos : 0 < R' := (limitFinalRemoved_pos hr₀).trans (hR.1.trans_le hR'_mem.1)
  have hR'_eq_lim : R' = limitFinalRemoved r₀ := by
    refine eq_limitFinalRemoved_of_pos hr₀ hR'_pos ?_
    dsimp [finalSizeAux] at hR'_eq
    linarith
  linarith [hR'_mem.1, hR.1]

/-- For `r₀ > 1`, as `S₀ → 1⁻`, the limiting removed proportion `finalRemoved r₀ S₀` converges
to `limitFinalRemoved r₀`. -/
theorem tendsto_finalRemoved_nhdsWithin_one {r₀ : ℝ} (hr₀ : 1 < r₀) :
    Tendsto (fun S₀ ↦ finalRemoved r₀ S₀) (𝓝[<] 1) (𝓝 (limitFinalRemoved r₀)) := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  set R₁ : ℝ := limitFinalRemoved r₀
  have hR₁_mem : R₁ ∈ Set.Ioo 0 1 := limitFinalRemoved_mem_Ioo hr₀
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε_pos
  let δ : ℝ := min (ε / 2) (min (R₁ / 2) ((1 - R₁) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hε_pos) (lt_min (half_pos hR₁_mem.1) (half_pos (sub_pos.mpr hR₁_mem.2)))
  let a : ℝ := R₁ - δ
  let b : ℝ := R₁ + δ
  have ha_pos : 0 < a := by
    have h1 : δ ≤ R₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hR₁_mem.1]
  have ha_lt_R₁ : a < R₁ := sub_lt_self R₁ hδ_pos
  have hR₁_lt_b : R₁ < b := lt_add_of_pos_right R₁ hδ_pos
  have hb_lt_one : b < 1 := by
    have h1 : δ ≤ (1 - R₁) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith [hR₁_mem.2]
  have hfa : finalSizeAux r₀ 1 a < 0 := finalSizeAux_one_neg_of_Ioo hr₀ ⟨ha_pos, ha_lt_R₁⟩
  have hfb : 0 < finalSizeAux r₀ 1 b := finalSizeAux_one_pos_of_Ioo hr₀ ⟨hR₁_lt_b, hb_lt_one⟩
  have hexp_a : Real.exp (-r₀ * a) < 1 - a := by
    dsimp [finalSizeAux] at hfa
    linarith
  have hexp_b : 1 - b < Real.exp (-r₀ * b) := by
    dsimp [finalSizeAux] at hfb
    linarith
  let S_star : ℝ := (1 - b) / Real.exp (-r₀ * b)
  have hS_star_pos : 0 < S_star := div_pos (sub_pos.mpr hb_lt_one) (Real.exp_pos _)
  have hS_star_lt_one : S_star < 1 := (div_lt_one (Real.exp_pos _)).mpr hexp_b
  refine ⟨1 - S_star, sub_pos.mpr hS_star_lt_one, fun {S₀} hS₀_lt hS₀_dist ↦ ?_⟩
  have hS₀_lt' : S₀ < 1 := hS₀_lt
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hS₀_lt')] at hS₀_dist
  have hS_star_lt_S₀ : S_star < S₀ := by linarith
  have hS₀_Ioo : S₀ ∈ Set.Ioo 0 1 := ⟨hS_star_pos.trans hS_star_lt_S₀, hS₀_lt'⟩
  have hga : finalSizeAux r₀ S₀ a < 0 := by
    have hmul : S₀ * Real.exp (-r₀ * a) < 1 * Real.exp (-r₀ * a) :=
      mul_lt_mul_of_pos_right hS₀_lt' (Real.exp_pos _)
    dsimp [finalSizeAux]
    linarith
  have hgb : 0 < finalSizeAux r₀ S₀ b := by
    have hmul : S_star * Real.exp (-r₀ * b) < S₀ * Real.exp (-r₀ * b) :=
      mul_lt_mul_of_pos_right hS_star_lt_S₀ (Real.exp_pos _)
    have hSb : S_star * Real.exp (-r₀ * b) = 1 - b :=
      div_mul_cancel₀ _ (Real.exp_pos _).ne'
    dsimp [finalSizeAux]
    linarith
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc (ha_lt_R₁.trans hR₁_lt_b).le
    (continuous_finalSizeAux r₀ S₀).continuousOn ⟨hga.le, hgb.le⟩
  have hR_Ioo : R ∈ Set.Ioo 0 1 :=
    ⟨ha_pos.trans_le hR_mem.1, hR_mem.2.trans_lt hb_lt_one⟩
  have hR_fin : R = finalRemoved r₀ S₀ := by
    refine eq_finalRemoved_of_mem_Ioo hr₀_pos hS₀_Ioo hR_Ioo ?_
    dsimp [finalSizeAux] at hR_eq
    linarith
  rw [← hR_fin, Real.dist_eq, abs_lt]
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨?_, ?_⟩
  · linarith [hR_mem.1]
  · linarith [hR_mem.2]

/-- Fixed-point iteration `R_{n+1} = 1 - S₀ * exp (-r₀ * R_n)` initialized at `R₀ = 1 - 1 / r₀`. -/
@[expose] noncomputable def sirFixedPtIter (r₀ S₀ : ℝ) (n : ℕ) : ℝ :=
  (fun R ↦ 1 - S₀ * Real.exp (-r₀ * R))^[n] (1 - 1 / r₀)

/-- Initial value `sirFixedPtIter r₀ S₀ 0 = 1 - 1 / r₀`. -/
@[simp]
theorem sirFixedPtIter_zero (r₀ S₀ : ℝ) :
    sirFixedPtIter r₀ S₀ 0 = 1 - 1 / r₀ :=
  rfl

/-- Recurrence step `sirFixedPtIter r₀ S₀ (n + 1) = 1 - S₀ * exp (-r₀ * sirFixedPtIter r₀ S₀ n)`.
-/
@[simp]
theorem sirFixedPtIter_succ (r₀ S₀ : ℝ) (n : ℕ) :
    sirFixedPtIter r₀ S₀ (n + 1) =
      1 - S₀ * Real.exp (-r₀ * sirFixedPtIter r₀ S₀ n) :=
  Function.iterate_succ_apply' _ n _

private lemma strictMono_and_tendsto_sirFixedPtIter {r₀ S₀ R : ℝ} (hr₀ : 0 < r₀) (hS₀ : 0 < S₀)
    (hS₀_le : S₀ ≤ 1) (hprod : 1 < r₀ * S₀) (hR : R ∈ Set.Ioo 0 1)
    (hfR : finalSizeAux r₀ S₀ R = 0) (hR_gt : 1 - 1 / r₀ < R) :
    StrictMono (sirFixedPtIter r₀ S₀) ∧ Tendsto (sirFixedPtIter r₀ S₀) atTop (𝓝 R) := by
  let g : ℝ → ℝ := fun x ↦ 1 - S₀ * Real.exp (-r₀ * x)
  have hg_mono : StrictMono g := by
    intro u v huv
    have harg : -r₀ * v < -r₀ * u := mul_lt_mul_of_neg_left huv (neg_lt_zero.mpr hr₀)
    have hmul : S₀ * Real.exp (-r₀ * v) < S₀ * Real.exp (-r₀ * u) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hS₀
    dsimp [g]
    linarith
  have hg_fix : g R = R := by
    dsimp [finalSizeAux] at hfR
    dsimp [g]
    linarith
  have hr₀_gt_one : 1 < r₀ := by
    by_contra hle
    push Not at hle
    have hmul : r₀ * S₀ ≤ 1 * 1 := mul_le_mul hle hS₀_le hS₀.le zero_le_one
    linarith
  have hx0_lt_x1 : sirFixedPtIter r₀ S₀ 0 < sirFixedPtIter r₀ S₀ 1 := by
    rw [sirFixedPtIter_zero, sirFixedPtIter_succ, sirFixedPtIter_zero]
    have hexp_gt : r₀ < Real.exp (r₀ - 1) := by
      have h := Real.add_one_lt_exp (sub_ne_zero.mpr hr₀_gt_one.ne')
      linarith
    have hprod_lt : r₀ * S₀ < Real.exp (r₀ - 1) := by
      have hmul : r₀ * S₀ ≤ r₀ * 1 := mul_le_mul_of_nonneg_left hS₀_le hr₀.le
      linarith
    have harg : -r₀ * (1 - 1 / r₀) = -(r₀ - 1) := by
      field_simp [hr₀.ne']
    have hterm_lt : S₀ * Real.exp (-r₀ * (1 - 1 / r₀)) < 1 / r₀ := by
      rw [harg, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos (r₀ - 1)), div_mul_eq_mul_div,
        lt_div_iff₀ hr₀]
      linarith
    linarith
  have hx_succ_lt : ∀ n, sirFixedPtIter r₀ S₀ n < sirFixedPtIter r₀ S₀ (n + 1) := by
    intro n
    induction n with
    | zero => exact hx0_lt_x1
    | succ k ih =>
      rw [sirFixedPtIter_succ, sirFixedPtIter_succ]
      exact hg_mono ih
  have hx_strictMono : StrictMono (sirFixedPtIter r₀ S₀) :=
    strictMono_nat_of_lt_succ hx_succ_lt
  have hx_lt_R : ∀ n, sirFixedPtIter r₀ S₀ n < R := by
    intro n
    induction n with
    | zero =>
      rw [sirFixedPtIter_zero]
      exact hR_gt
    | succ k ih =>
      rw [sirFixedPtIter_succ]
      change g (sirFixedPtIter r₀ S₀ k) < R
      rw [← hg_fix]
      exact hg_mono ih
  have hx_bdd : BddAbove (Set.range (sirFixedPtIter r₀ S₀)) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hx_lt_R n).le
  set L : ℝ := iSup (sirFixedPtIter r₀ S₀)
  have hL_tendsto : Tendsto (sirFixedPtIter r₀ S₀) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hx_strictMono.monotone hx_bdd
  have hx0_pos : 0 < 1 - 1 / r₀ := by
    rw [sub_pos, div_lt_one hr₀]
    exact hr₀_gt_one
  have hL_pos : 0 < L := by
    have h0_le_L : 1 - 1 / r₀ ≤ L :=
      ge_of_tendsto hL_tendsto (eventually_atTop.mpr ⟨0, fun n _ ↦ by
        rw [← sirFixedPtIter_zero r₀ S₀]
        exact hx_strictMono.monotone (Nat.zero_le n)⟩)
    exact hx0_pos.trans_le h0_le_L
  have hgL : g L = L := by
    have hg_cont : Continuous g := by fun_prop
    have h1 : Tendsto (fun n ↦ g (sirFixedPtIter r₀ S₀ n)) atTop (𝓝 (g L)) :=
      hg_cont.continuousAt.tendsto.comp hL_tendsto
    have h2 : Tendsto (fun n ↦ g (sirFixedPtIter r₀ S₀ n)) atTop (𝓝 L) := by
      have heq : (fun n ↦ g (sirFixedPtIter r₀ S₀ n)) =
          (fun n ↦ sirFixedPtIter r₀ S₀ (n + 1)) := by
        ext n
        rw [sirFixedPtIter_succ]
      rw [heq]
      exact (tendsto_add_atTop_iff_nat 1).mpr hL_tendsto
    exact tendsto_nhds_unique h1 h2
  have hfL : finalSizeAux r₀ S₀ L = 0 := by
    dsimp [g] at hgL
    dsimp [finalSizeAux]
    linarith
  have hL_eq : L = R :=
    unique_pos_root_finalSizeAux hr₀ hS₀ hS₀_le hL_pos hR.1 hfL hfR
  exact ⟨hx_strictMono, hL_eq ▸ hL_tendsto⟩

/-- For `r₀ > 1` in the `S₀ = 1` approximation, the fixed-point iterates
`sirFixedPtIter r₀ 1 n` are strictly increasing. -/
theorem strictMono_sirFixedPtIter_one {r₀ : ℝ} (hr₀ : 1 < r₀) :
    StrictMono (sirFixedPtIter r₀ 1) := by
  have hf : finalSizeAux r₀ 1 (limitFinalRemoved r₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [limitFinalRemoved_eq hr₀]
  have hprod : (1 : ℝ) < r₀ * 1 := by simpa using hr₀
  exact (strictMono_and_tendsto_sirFixedPtIter (zero_lt_one.trans hr₀) zero_lt_one le_rfl hprod
    (limitFinalRemoved_mem_Ioo hr₀) hf (one_sub_inv_lt_limitFinalRemoved hr₀)).1

/-- For `r₀ > 1` in the `S₀ = 1` approximation, the fixed-point iterates
`sirFixedPtIter r₀ 1 n` converge to `limitFinalRemoved r₀` as `n → ∞`. -/
theorem tendsto_sirFixedPtIter_one {r₀ : ℝ} (hr₀ : 1 < r₀) :
    Tendsto (sirFixedPtIter r₀ 1) atTop (𝓝 (limitFinalRemoved r₀)) := by
  have hf : finalSizeAux r₀ 1 (limitFinalRemoved r₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [limitFinalRemoved_eq hr₀]
  have hprod : (1 : ℝ) < r₀ * 1 := by simpa using hr₀
  exact (strictMono_and_tendsto_sirFixedPtIter (zero_lt_one.trans hr₀) zero_lt_one le_rfl hprod
    (limitFinalRemoved_mem_Ioo hr₀) hf (one_sub_inv_lt_limitFinalRemoved hr₀)).2

/-- For `r₀ > 0`, `S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`, the fixed-point iterates
`sirFixedPtIter r₀ S₀ n` are strictly increasing. -/
theorem strictMono_sirFixedPtIter {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) : StrictMono (sirFixedPtIter r₀ S₀) := by
  have hf : finalSizeAux r₀ S₀ (finalRemoved r₀ S₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [finalRemoved_eq hr₀ hS₀]
  exact (strictMono_and_tendsto_sirFixedPtIter hr₀ hS₀.1 hS₀.2.le hprod
    (finalRemoved_mem_Ioo hr₀ hS₀) hf (one_sub_inv_lt_finalRemoved hr₀ hS₀ hprod)).1

/-- For `r₀ > 0`, `S₀ ∈ (0, 1)`, and `r₀ * S₀ > 1`, the fixed-point iterates
`sirFixedPtIter r₀ S₀ n` converge to `finalRemoved r₀ S₀` as `n → ∞`. -/
theorem tendsto_sirFixedPtIter {r₀ S₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : S₀ ∈ Set.Ioo 0 1)
    (hprod : 1 < r₀ * S₀) : Tendsto (sirFixedPtIter r₀ S₀) atTop (𝓝 (finalRemoved r₀ S₀)) := by
  have hf : finalSizeAux r₀ S₀ (finalRemoved r₀ S₀) = 0 := by
    dsimp [finalSizeAux]
    linarith [finalRemoved_eq hr₀ hS₀]
  exact (strictMono_and_tendsto_sirFixedPtIter hr₀ hS₀.1 hS₀.2.le hprod
    (finalRemoved_mem_Ioo hr₀ hS₀) hf (one_sub_inv_lt_finalRemoved hr₀ hS₀ hprod)).2

end Papers.arxiv_2104_12029
