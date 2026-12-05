module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Behdad Chalaki,
   Andreas A. Malikopoulos, "A Constrained Optimal Control Framework for Vehicle Platoons with
   Delayed Communication", arXiv:2111.08080 (v1), https://arxiv.org/abs/2111.08080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconstrained Energy-Optimal Cubic Trajectory and Closed-Form Exit-Time Bounds

This module formalizes the single-vehicle energy-optimal cubic spline trajectory family, unique
boundary-value solver, global variational energy optimality, and exact closed-form state and
control exit-time bounds for platoon leaders in `arXiv:2111.08080v1`, Section 3.1, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2111_08080.cubicParamVec`, `Papers.arxiv_2111_08080.cubicControl`,
  `Papers.arxiv_2111_08080.cubicSpeed`, `Papers.arxiv_2111_08080.cubicPosition`:
  polynomial parameterization of acceleration, speed, and position by `φ : Fin 4 → ℝ`, with
  `HasDerivAt`, continuity, interval-integrability, and trajectory-uniqueness lemmas.
- `Papers.arxiv_2111_08080.optimalLeaderCoeffs`,
  `Papers.arxiv_2111_08080.eq_optimalLeaderCoeffs_of_boundary`:
  closed-form solution and uniqueness for `p(t₀) = p₀`, `v(t₀) = v₀`, `p(t_f) = p_f`, `u(t_f) = 0`,
  shifted-time identities, monotonicity, cruising limit, and joint continuity in `(t_f, t)`.
- `Papers.arxiv_2111_08080.doubleIntegratorEnergy`,
  `Papers.arxiv_2111_08080.optimalLeaderCoeffs_energy_eq_add_sq_diff`,
  `Papers.arxiv_2111_08080.optimalLeaderCoeffs_energy_minimizer`,
  `Papers.arxiv_2111_08080.optimalLeaderCoeffs_energy_unique_of_continuousOn`,
  `Papers.arxiv_2111_08080.optimalLeaderCoeffs_bolzaCost_minimizer`:
  global minimum-energy optimality over all piecewise-differentiable double-integrator
  trajectories with fixed `(p₀, v₀, p_f)` and free `v(t_f)`, proved both directly and via
  Mangasarian–Pontryagin conic transversality.
- `Papers.arxiv_2111_08080.durationVMax`, `Papers.arxiv_2111_08080.durationUMax`,
  `Papers.arxiv_2111_08080.minFeasibleDuration`,
  `Papers.arxiv_2111_08080.minFeasibleExitTime`,
  `Papers.arxiv_2111_08080.durationVMin`, `Papers.arxiv_2111_08080.durationUMinLower`,
  `Papers.arxiv_2111_08080.durationUMinUpper`,
  `Papers.arxiv_2111_08080.maxFeasibleDurationPrimary`,
  `Papers.arxiv_2111_08080.maxFeasibleExitTimePrimary`,
  `Papers.arxiv_2111_08080.feasibleControlAndSpeed_iff_exact`,
  `Papers.arxiv_2111_08080.feasibleControlAndSpeed_of_mem_Icc_primary`,
  `Papers.arxiv_2111_08080.cruisingExitTime_mem_Icc_primary`:
  exact analytical characterization of the control- and speed-feasible exit-time set and
  unconditional non-emptiness of the primary feasible exit-time interval.
- `Papers.arxiv_2111_08080.paperRawMinBound`, `Papers.arxiv_2111_08080.paperRawMaxBound`,
  `Papers.arxiv_2111_08080.paperRawMinBound_violates_v_max_on_vissim`,
  `Papers.arxiv_2111_08080.paperRawMaxBound_violates_u_min`:
  benchmark witnesses on the Section 4 highway parameters demonstrating the bound discrepancies
  in the raw source formulas.

## Source correspondence

Formalizes `main_v1.tex`, Section 3.1
(``):
- ``: `cubicControl`, `cubicSpeed`, `cubicPosition`, `cubicParamVec`,
  `hasDerivAt_cubicPosition`, `hasDerivAt_cubicSpeed`, `hasDerivAt_cubicControl`.
- ``–``: `optimalLeaderCoeffs`, boundary evaluation lemmas,
  `eq_optimalLeaderCoeffs_of_boundary`, and variational optimality
  `optimalLeaderCoeffs_energy_minimizer` / `optimalLeaderCoeffs_bolzaCost_minimizer`.
- ``–``,
  ``, ``, ``:
  `minFeasibleExitTime`, `maxFeasibleExitTimePrimary`,
  `feasibleControlAndSpeed_iff_exact`, `feasibleControlAndSpeed_of_mem_Icc_primary`, and
  `paperRawMinBound` / `paperRawMaxBound`.

## Formalization Notes

In `arXiv:2111.08080v1`, Section 3.1, `` and `` exhibit
three algebraic discrepancies relative to the exact state and control constraints
`u_min ≤ u_i(t) ≤ u_max` and `v_min ≤ v_i(t) ≤ v_max`:
1. The lower bound in `` takes `\min {t^f_{i,u_max}, t^f_{i,v_max}}` instead
   of `\max {t^f_{i,u_max}, t^f_{i,v_max}}`. On the Section 4 highway parameters (`L = 560` m,
   `v₀ = 15` m/s, `v_max = 16.67` m/s, `u_max = 3` m/s²), the minimum evaluates below `17.5` s,
   yielding an exit speed exceeding `16.67` m/s (`paperRawMinBound_violates_v_max_on_vissim`).
2. When `9 v₀² + 12 L u_min ≥ 0`, the upper bound in `` takes
   `\max {t^f_{i,u_min}, t^f_{i,v_min}}` instead of `\min {t^f_{i,u_min}, t^f_{i,v_min}}` (and
   omits the secondary disconnected branch `[T₂, durationVMin]` occurring when
   `0 ≤ 9 v₀² + 12 L u_min < (v₀ - 4 v_min)²`). On `L = 50` m, `v₀ = 15` m/s, `v_min = 2` m/s,
   `u_min = -3` m/s², `\max {t^f_{i,u_min}, t^f_{i,v_min}} = 150 / 19` s yields
   `u_i(0) = -247 / 75 < -3 = u_min` (`paperRawMaxBound_violates_u_min`).
3. Both `` and `` compute elapsed travel durations without
   adding `t_i^0`, which falls strictly below `t_i^0` when `t_i^0` exceeds the travel duration
   (`paperRawMinBound_lt_entry_time_of_nonzero_t₀`).
-/

@[expose] public section

namespace Papers.arxiv_2111_08080

open MeasureTheory Set

/-! ### 1. Cubic Optimal Trajectory Family -/

/-- Parameter vector `[a, b, c, d]ᵀ` in `Fin 4 → ℝ` encoding the cubic trajectory polynomial. -/
def cubicParamVec (a b c d : ℝ) : Fin 4 → ℝ := ![a, b, c, d]
lemma cubicParamVec_def : cubicParamVec = fun a b c d : ℝ ↦ ![a, b, c, d] := rfl
lemma cubicParamVec_apply (a b c d : ℝ) (k : Fin 4) :
    cubicParamVec a b c d k = ![a, b, c, d] k := rfl
@[simp, grind =] lemma cubicParamVec_zero (a b c d : ℝ) : cubicParamVec a b c d 0 = a := rfl
@[simp, grind =] lemma cubicParamVec_one (a b c d : ℝ) : cubicParamVec a b c d 1 = b := rfl
@[simp, grind =] lemma cubicParamVec_two (a b c d : ℝ) : cubicParamVec a b c d 2 = c := rfl
@[simp, grind =] lemma cubicParamVec_three (a b c d : ℝ) : cubicParamVec a b c d 3 = d := rfl

/-- Affine control input `u(t) = 6 a t + 2 b` associated with parameter vector `φ`. -/
def cubicControl (φ : Fin 4 → ℝ) (t : ℝ) : ℝ := 6 * φ 0 * t + 2 * φ 1
lemma cubicControl_def :
    cubicControl = fun (φ : Fin 4 → ℝ) (t : ℝ) ↦ 6 * φ 0 * t + 2 * φ 1 := rfl
@[simp, grind =] lemma cubicControl_apply (φ : Fin 4 → ℝ) (t : ℝ) :
    cubicControl φ t = 6 * φ 0 * t + 2 * φ 1 := rfl
lemma cubicControl_cubicParamVec (a b c d t : ℝ) :
    cubicControl (cubicParamVec a b c d) t = 6 * a * t + 2 * b := by simp

/-- Quadratic speed `v(t) = 3 a t² + 2 b t + c` associated with parameter vector `φ`. -/
def cubicSpeed (φ : Fin 4 → ℝ) (t : ℝ) : ℝ := 3 * φ 0 * t ^ 2 + 2 * φ 1 * t + φ 2
lemma cubicSpeed_def :
    cubicSpeed = fun (φ : Fin 4 → ℝ) (t : ℝ) ↦ 3 * φ 0 * t ^ 2 + 2 * φ 1 * t + φ 2 := rfl
@[simp, grind =] lemma cubicSpeed_apply (φ : Fin 4 → ℝ) (t : ℝ) :
    cubicSpeed φ t = 3 * φ 0 * t ^ 2 + 2 * φ 1 * t + φ 2 := rfl
lemma cubicSpeed_cubicParamVec (a b c d t : ℝ) :
    cubicSpeed (cubicParamVec a b c d) t = 3 * a * t ^ 2 + 2 * b * t + c := by simp

/-- Cubic position `p(t) = a t³ + b t² + c t + d` associated with parameter vector `φ`. -/
def cubicPosition (φ : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  φ 0 * t ^ 3 + φ 1 * t ^ 2 + φ 2 * t + φ 3
lemma cubicPosition_def :
    cubicPosition = fun (φ : Fin 4 → ℝ) (t : ℝ) ↦ φ 0 * t ^ 3 + φ 1 * t ^ 2 + φ 2 * t + φ 3 := rfl
@[simp, grind =] lemma cubicPosition_apply (φ : Fin 4 → ℝ) (t : ℝ) :
    cubicPosition φ t = φ 0 * t ^ 3 + φ 1 * t ^ 2 + φ 2 * t + φ 3 := rfl
lemma cubicPosition_cubicParamVec (a b c d t : ℝ) :
    cubicPosition (cubicParamVec a b c d) t = a * t ^ 3 + b * t ^ 2 + c * t + d := by simp

lemma cubicControl_add_const (φ : Fin 4 → ℝ) (δ t : ℝ) :
    cubicControl (φ + cubicParamVec 0 0 0 δ) t = cubicControl φ t := by simp
lemma cubicSpeed_add_const (φ : Fin 4 → ℝ) (δ t : ℝ) :
    cubicSpeed (φ + cubicParamVec 0 0 0 δ) t = cubicSpeed φ t := by simp
lemma cubicPosition_add_const (φ : Fin 4 → ℝ) (δ t : ℝ) :
    cubicPosition (φ + cubicParamVec 0 0 0 δ) t = cubicPosition φ t + δ := by
  simp [cubicPosition_apply]; ring

/-- The position trajectory `cubicPosition φ` has derivative `cubicSpeed φ t` at every `t`. -/
theorem hasDerivAt_cubicPosition (φ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (cubicPosition φ) (cubicSpeed φ t) t := by
  change HasDerivAt (fun s ↦ φ 0 * s ^ 3 + φ 1 * s ^ 2 + φ 2 * s + φ 3)
    (3 * φ 0 * t ^ 2 + 2 * φ 1 * t + φ 2) t
  convert (((hasDerivAt_pow 3 t).const_mul (φ 0)).add ((hasDerivAt_pow 2 t).const_mul (φ 1)) |>.add
    ((hasDerivAt_id t).const_mul (φ 2))).add (hasDerivAt_const t (φ 3)) using 1
  · ext s; simp [id]
  · simp; ring

/-- The speed trajectory `cubicSpeed φ` has derivative `cubicControl φ t` at every `t`. -/
theorem hasDerivAt_cubicSpeed (φ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (cubicSpeed φ) (cubicControl φ t) t := by
  change HasDerivAt (fun s ↦ 3 * φ 0 * s ^ 2 + 2 * φ 1 * s + φ 2) (6 * φ 0 * t + 2 * φ 1) t
  convert (((hasDerivAt_pow 2 t).const_mul (3 * φ 0)).add
    ((hasDerivAt_id t).const_mul (2 * φ 1))).add (hasDerivAt_const t (φ 2)) using 1
  · ext s; simp [id]
  · simp; ring

/-- The control trajectory `cubicControl φ` has constant derivative `6 * φ 0` at every `t`. -/
theorem hasDerivAt_cubicControl (φ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (cubicControl φ) (6 * φ 0) t := by
  change HasDerivAt (fun s ↦ 6 * φ 0 * s + 2 * φ 1) (6 * φ 0) t
  convert ((hasDerivAt_id t).const_mul (6 * φ 0)).add (hasDerivAt_const t (2 * φ 1)) using 1
  · ext s; simp [id]
  · simp

lemma continuous_cubicPosition (φ : Fin 4 → ℝ) : Continuous (cubicPosition φ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cubicPosition φ t).continuousAt
lemma continuous_cubicSpeed (φ : Fin 4 → ℝ) : Continuous (cubicSpeed φ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cubicSpeed φ t).continuousAt
lemma continuous_cubicControl (φ : Fin 4 → ℝ) : Continuous (cubicControl φ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cubicControl φ t).continuousAt
lemma continuousOn_cubicPosition (φ : Fin 4 → ℝ) (s : Set ℝ) :
    ContinuousOn (cubicPosition φ) s := (continuous_cubicPosition φ).continuousOn
lemma continuousOn_cubicSpeed (φ : Fin 4 → ℝ) (s : Set ℝ) :
    ContinuousOn (cubicSpeed φ) s := (continuous_cubicSpeed φ).continuousOn
lemma continuousOn_cubicControl (φ : Fin 4 → ℝ) (s : Set ℝ) :
    ContinuousOn (cubicControl φ) s := (continuous_cubicControl φ).continuousOn
lemma intervalIntegrable_cubicControl (φ : Fin 4 → ℝ) (a b : ℝ) :
    IntervalIntegrable (cubicControl φ) volume a b :=
  (continuous_cubicControl φ).intervalIntegrable a b
lemma intervalIntegrable_cubicControl_sq (φ : Fin 4 → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (cubicControl φ t) ^ 2) volume a b :=
  ((continuous_cubicControl φ).pow 2).intervalIntegrable a b

private lemma eq_zero_of_hasDerivAt_zero_off_finset {t₀ t_f : ℝ} {g : ℝ → ℝ} {F : Finset ℝ}
    (hg₀ : g t₀ = 0) (hg_cont : ContinuousOn g (Icc t₀ t_f))
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt g 0 t) :
    ∀ t ∈ Icc t₀ t_f, g t = 0 := by
  intro t ht_mem
  have hsub_cont : ContinuousOn g (uIcc t₀ t) := by
    rw [uIcc_of_le ht_mem.1]; exact hg_cont.mono (Icc_subset_Icc_right ht_mem.2)
  have hsub_deriv : ∀ s ∈ Ioo (min t₀ t) (max t₀ t) \ (F : Set ℝ), HasDerivAt g 0 s := by
    intro s hs; rw [min_eq_left ht_mem.1, max_eq_right ht_mem.1] at hs
    exact hderiv s ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht_mem.2⟩, hs.2⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (F := F) hsub_cont hsub_deriv (continuous_const.intervalIntegrable t₀ t)
  simp only [intervalIntegral.integral_zero] at hint; linarith

/-- **Double-integrator uniqueness under cubic control.** Any trajectory `(p, v)` on `[t₀, t_f]`
driven by `cubicControl φ` off a finite breakpoint set `F` with `p t₀ = cubicPosition φ t₀ + δ`
and `v t₀ = cubicSpeed φ t₀` agrees pointwise with `cubicSpeed φ` and `cubicPosition φ + δ`. -/
theorem eq_cubic_of_hasDerivAt_cubicControl
    {φ : Fin 4 → ℝ} {t₀ t_f δ : ℝ} {p v : ℝ → ℝ}
    (hp₀ : p t₀ = cubicPosition φ t₀ + δ) (hv₀ : v t₀ = cubicSpeed φ t₀)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ),
      HasDerivAt p (v t) t ∧ HasDerivAt v (cubicControl φ t) t) :
    ∀ t ∈ Icc t₀ t_f, v t = cubicSpeed φ t ∧ p t = cubicPosition φ t + δ := by
  have hv_sub : ∀ t ∈ Icc t₀ t_f, (fun s ↦ v s - cubicSpeed φ s) t = 0 :=
    eq_zero_of_hasDerivAt_zero_off_finset (sub_eq_zero.mpr hv₀)
      (hv_cont.sub (continuousOn_cubicSpeed φ _)) fun s hs ↦ by
      have hd := (hderiv s hs).2.sub (hasDerivAt_cubicSpeed φ s)
      convert hd using 1; simp [sub_self]
  have hv_eq : ∀ t ∈ Icc t₀ t_f, v t = cubicSpeed φ t := fun t ht ↦ sub_eq_zero.mp (hv_sub t ht)
  have hp_sub : ∀ t ∈ Icc t₀ t_f, (fun s ↦ p s - (cubicPosition φ s + δ)) t = 0 :=
    eq_zero_of_hasDerivAt_zero_off_finset (sub_eq_zero.mpr hp₀)
      (hp_cont.sub ((continuousOn_cubicPosition φ _).add continuousOn_const)) fun s hs ↦ by
      have hp_d := (hderiv s hs).1
      rw [hv_eq s (Ioo_subset_Icc_self hs.1)] at hp_d
      have hd := hp_d.sub ((hasDerivAt_cubicPosition φ s).add_const δ)
      convert hd using 1; simp [sub_self]
  exact fun t ht ↦ ⟨hv_eq t ht, sub_eq_zero.mp (hp_sub t ht)⟩

/-! ### 2. Unique Closed-Form Solution of the Boundary Value Problem -/

/-- Closed-form parameter vector `φ = [a, b, c, d]ᵀ` solving `p(t₀) = p₀`, `v(t₀) = v₀`,
`p(t_f) = p_f`, `u(t_f) = 0`. -/
noncomputable def optimalLeaderCoeffs (t₀ t_f p₀ p_f v₀ : ℝ) : Fin 4 → ℝ :=
  let T := t_f - t₀; let L := p_f - p₀; let a := (v₀ * T - L) / (2 * T ^ 3)
  let b := -3 * a * t_f; let c := v₀ + 3 * a * t₀ * (2 * t_f - t₀)
  cubicParamVec a b c (p₀ - a * t₀ ^ 3 - b * t₀ ^ 2 - c * t₀)

lemma optimalLeaderCoeffs_def (t₀ t_f p₀ p_f v₀ : ℝ) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ =
      let T := t_f - t₀; let L := p_f - p₀; let a := (v₀ * T - L) / (2 * T ^ 3)
      let b := -3 * a * t_f; let c := v₀ + 3 * a * t₀ * (2 * t_f - t₀)
      cubicParamVec a b c (p₀ - a * t₀ ^ 3 - b * t₀ ^ 2 - c * t₀) := rfl
lemma optimalLeaderCoeffs_zero (t₀ t_f p₀ p_f v₀ : ℝ) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0 =
      (v₀ * (t_f - t₀) - (p_f - p₀)) / (2 * (t_f - t₀) ^ 3) := rfl
lemma optimalLeaderCoeffs_one (t₀ t_f p₀ p_f v₀ : ℝ) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 1 =
      -3 * optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0 * t_f := rfl
lemma optimalLeaderCoeffs_two (t₀ t_f p₀ p_f v₀ : ℝ) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 2 =
      v₀ + 3 * optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0 * t₀ * (2 * t_f - t₀) := rfl
lemma optimalLeaderCoeffs_three (t₀ t_f p₀ p_f v₀ : ℝ) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 3 =
      p₀ - optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0 * t₀ ^ 3 -
        optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 1 * t₀ ^ 2 -
        optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 2 * t₀ := rfl

lemma cubicPosition_optimalLeaderCoeffs_entry (t₀ t_f p₀ p_f v₀ : ℝ) :
    cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ = p₀ := by
  rw [cubicPosition_apply, optimalLeaderCoeffs_three]; ring

lemma cubicSpeed_optimalLeaderCoeffs_entry (t₀ t_f p₀ p_f v₀ : ℝ) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ = v₀ := by
  rw [cubicSpeed_apply, optimalLeaderCoeffs_two, optimalLeaderCoeffs_one]; ring

lemma cubicControl_optimalLeaderCoeffs_exit (t₀ t_f p₀ p_f v₀ : ℝ) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f = 0 := by
  rw [cubicControl_apply, optimalLeaderCoeffs_one]; ring

lemma cubicPosition_optimalLeaderCoeffs_exit_of_ne {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ : ℝ) : cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f = p_f := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicPosition_apply, optimalLeaderCoeffs_three, optimalLeaderCoeffs_two,
    optimalLeaderCoeffs_one]
  set a := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0
  have hid : a * t_f ^ 3 + -3 * a * t_f * t_f ^ 2 + (v₀ + 3 * a * t₀ * (2 * t_f - t₀)) * t_f +
      (p₀ - a * t₀ ^ 3 - -3 * a * t_f * t₀ ^ 2 - (v₀ + 3 * a * t₀ * (2 * t_f - t₀)) * t₀) =
      p₀ + v₀ * (t_f - t₀) - 2 * a * (t_f - t₀) ^ 3 := by ring
  rw [hid]; change p₀ + v₀ * (t_f - t₀) - 2 * ((v₀ * (t_f - t₀) - (p_f - p₀)) /
    (2 * (t_f - t₀) ^ 3)) * (t_f - t₀) ^ 3 = p_f
  field_simp [hT]; ring

lemma cubicPosition_optimalLeaderCoeffs_exit {t₀ t_f : ℝ} (ht : t₀ < t_f) (p₀ p_f v₀ : ℝ) :
    cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f = p_f :=
  cubicPosition_optimalLeaderCoeffs_exit_of_ne ht.ne p₀ p_f v₀

/-- **Uniqueness of the boundary-value solution** for `t₀ ≠ t_f`. -/
theorem eq_optimalLeaderCoeffs_of_boundary_ne {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ ≠ t_f)
    {φ : Fin 4 → ℝ} (hp₀ : cubicPosition φ t₀ = p₀) (hv₀ : cubicSpeed φ t₀ = v₀)
    (hp_f : cubicPosition φ t_f = p_f) (hu_f : cubicControl φ t_f = 0) :
    φ = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  simp only [cubicPosition_apply, cubicSpeed_apply, cubicControl_apply] at hp₀ hv₀ hp_f hu_f
  have h1 : φ 1 = -3 * φ 0 * t_f := by linarith
  have h2 : φ 2 = v₀ + 3 * φ 0 * t₀ * (2 * t_f - t₀) := by rw [h1] at hv₀; linarith
  have h3 : φ 3 = p₀ - φ 0 * t₀ ^ 3 - φ 1 * t₀ ^ 2 - φ 2 * t₀ := by linarith
  have h0_eq : 2 * φ 0 * (t_f - t₀) ^ 3 = v₀ * (t_f - t₀) - (p_f - p₀) := by
    rw [← hp_f, h3, h2, h1]; ring
  have ha : optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0 = φ 0 := by
    rw [optimalLeaderCoeffs_zero]; field_simp [hT]; linarith
  funext k; fin_cases k
  · exact ha.symm
  · change φ 1 = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 1; rw [optimalLeaderCoeffs_one, ha]; exact h1
  · change φ 2 = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 2; rw [optimalLeaderCoeffs_two, ha]; exact h2
  · change φ 3 = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 3
    rw [optimalLeaderCoeffs_three, optimalLeaderCoeffs_two, optimalLeaderCoeffs_one, ha,
      ← h1, ← h2]; exact h3

/-- **Uniqueness of the boundary-value solution** for `t₀ < t_f`. -/
theorem eq_optimalLeaderCoeffs_of_boundary {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f) {φ : Fin 4 → ℝ}
    (hp₀ : cubicPosition φ t₀ = p₀) (hv₀ : cubicSpeed φ t₀ = v₀)
    (hp_f : cubicPosition φ t_f = p_f) (hu_f : cubicControl φ t_f = 0) :
    φ = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ :=
  eq_optimalLeaderCoeffs_of_boundary_ne ht.ne hp₀ hv₀ hp_f hu_f

lemma cubicControl_optimalLeaderCoeffs_eq {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ t : ℝ) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t =
      3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (t_f - t₀) ^ 3 * (t_f - t) := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicControl_apply, optimalLeaderCoeffs_one]
  set a := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0
  have hid : 6 * a * t + 2 * (-3 * a * t_f) = -6 * a * (t_f - t) := by ring
  rw [hid]; change -6 * ((v₀ * (t_f - t₀) - (p_f - p₀)) / (2 * (t_f - t₀) ^ 3)) * (t_f - t) = _
  field_simp [hT]; ring

lemma cubicControl_optimalLeaderCoeffs_at_entry {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ : ℝ) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ =
      3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (t_f - t₀) ^ 2 := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicControl_optimalLeaderCoeffs_eq ht]; field_simp [hT]

lemma cubicSpeed_optimalLeaderCoeffs_at_exit {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ : ℝ) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f =
      (3 * (p_f - p₀) - v₀ * (t_f - t₀)) / (2 * (t_f - t₀)) := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicSpeed_apply, optimalLeaderCoeffs_two, optimalLeaderCoeffs_one]
  set a := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0
  have hid : 3 * a * t_f ^ 2 + 2 * (-3 * a * t_f) * t_f + (v₀ + 3 * a * t₀ * (2 * t_f - t₀)) =
      v₀ - 3 * a * (t_f - t₀) ^ 2 := by ring
  rw [hid]; change v₀ - 3 * ((v₀ * (t_f - t₀) - (p_f - p₀)) / (2 * (t_f - t₀) ^ 3)) *
    (t_f - t₀) ^ 2 = _
  field_simp [hT]; ring

lemma cubicSpeed_optimalLeaderCoeffs_eq {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ t : ℝ) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t =
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f -
        3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (2 * (t_f - t₀) ^ 3) * (t_f - t) ^ 2 := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit ht, cubicSpeed_apply, optimalLeaderCoeffs_two,
    optimalLeaderCoeffs_one]
  set a := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0
  have hid : 3 * a * t ^ 2 + 2 * (-3 * a * t_f) * t + (v₀ + 3 * a * t₀ * (2 * t_f - t₀)) =
      v₀ - 3 * a * ((t_f - t₀) ^ 2 - (t_f - t) ^ 2) := by ring
  rw [hid]; change v₀ - 3 * ((v₀ * (t_f - t₀) - (p_f - p₀)) / (2 * (t_f - t₀) ^ 3)) *
    ((t_f - t₀) ^ 2 - (t_f - t) ^ 2) = _
  field_simp [hT]; ring

lemma cubicControl_optimalLeaderCoeffs_convexComb {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ t : ℝ) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t =
      ((t_f - t) / (t_f - t₀)) * cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicControl_optimalLeaderCoeffs_eq ht, cubicControl_optimalLeaderCoeffs_at_entry ht]
  field_simp [hT]

lemma cubicSpeed_optimalLeaderCoeffs_convexComb {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ t : ℝ) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t =
      (1 - (t_f - t) ^ 2 / (t_f - t₀) ^ 2) *
          cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f +
        ((t_f - t) ^ 2 / (t_f - t₀) ^ 2) * v₀ := by
  have hT : t_f - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [cubicSpeed_optimalLeaderCoeffs_eq ht, cubicSpeed_optimalLeaderCoeffs_at_exit ht]
  field_simp [hT]; ring

theorem cubicControl_optimalLeaderCoeffs_mem_uIcc {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (p₀ p_f v₀ : ℝ) {t : ℝ} (ht_mem : t ∈ Icc t₀ t_f) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∈
      uIcc 0 (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀) := by
  set u₀ := cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀
  have hT : 0 < t_f - t₀ := sub_pos.mpr ht; set θ := (t_f - t) / (t_f - t₀)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_mem.2) hT.le
  have hθ1 : θ ≤ 1 := (div_le_one hT).mpr (sub_le_sub_left ht_mem.1 t_f)
  rw [cubicControl_optimalLeaderCoeffs_convexComb ht.ne]; change θ * u₀ ∈ Icc (min 0 u₀) (max 0 u₀)
  rcases le_total 0 u₀ with hu | hu
  · rw [min_eq_left hu, max_eq_right hu]
    exact ⟨mul_nonneg hθ0 hu, by simpa using mul_le_mul_of_nonneg_right hθ1 hu⟩
  · rw [min_eq_right hu, max_eq_left hu]
    exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hθ0 hu⟩

theorem cubicSpeed_optimalLeaderCoeffs_mem_uIcc {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (p₀ p_f v₀ : ℝ) {t : ℝ} (ht_mem : t ∈ Icc t₀ t_f) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∈
      uIcc v₀ (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) := by
  set vf := cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f
  have hT : 0 < t_f - t₀ := sub_pos.mpr ht; set θ := (t_f - t) ^ 2 / (t_f - t₀) ^ 2
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one (sq_pos_of_pos hT)).mpr
    (pow_le_pow_left₀ (sub_nonneg.mpr ht_mem.2) (sub_le_sub_left ht_mem.1 t_f) 2)
  rw [cubicSpeed_optimalLeaderCoeffs_convexComb ht.ne]
  change (1 - θ) * vf + θ * v₀ ∈ Icc (min v₀ vf) (max v₀ vf)
  exact ⟨by nlinarith [min_le_left v₀ vf, min_le_right v₀ vf],
    by nlinarith [le_max_left v₀ vf, le_max_right v₀ vf]⟩

theorem monotoneOn_cubicSpeed_optimalLeaderCoeffs {t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) (hL : v₀ * (t_f - t₀) ≤ p_f - p₀) :
    MonotoneOn (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f) := by
  intro t₁ _ t₂ ht₂ h₁₂; have hT : 0 < t_f - t₀ := sub_pos.mpr ht
  have hcoeff : 0 ≤ 3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (2 * (t_f - t₀) ^ 3) := by
    have hnum : 0 ≤ (p_f - p₀) - v₀ * (t_f - t₀) := sub_nonneg.mpr hL; positivity
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ht₂.2) (sub_le_sub_left h₁₂ t_f) 2
  rw [cubicSpeed_optimalLeaderCoeffs_eq ht.ne p₀ p_f v₀ t₁,
    cubicSpeed_optimalLeaderCoeffs_eq ht.ne p₀ p_f v₀ t₂]
  linarith [mul_le_mul_of_nonneg_left hsq hcoeff]

theorem antitoneOn_cubicSpeed_optimalLeaderCoeffs {t₀ t_f p₀ p_f v₀ : ℝ}
    (ht : t₀ < t_f) (hL : p_f - p₀ ≤ v₀ * (t_f - t₀)) :
    AntitoneOn (cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f) := by
  intro t₁ _ t₂ ht₂ h₁₂; have hT : 0 < t_f - t₀ := sub_pos.mpr ht
  have hcoeff : 3 * ((p_f - p₀) - v₀ * (t_f - t₀)) / (2 * (t_f - t₀) ^ 3) ≤ 0 := by
    have hnum : (p_f - p₀) - v₀ * (t_f - t₀) ≤ 0 := sub_nonpos.mpr hL
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr ht₂.2) (sub_le_sub_left h₁₂ t_f) 2
  rw [cubicSpeed_optimalLeaderCoeffs_eq ht.ne p₀ p_f v₀ t₁,
    cubicSpeed_optimalLeaderCoeffs_eq ht.ne p₀ p_f v₀ t₂]
  nlinarith

theorem strictMonoOn_cubicPosition_optimalLeaderCoeffs {t₀ t_f p₀ p_f v₀ v_min : ℝ}
    (ht : t₀ < t_f) (hv_min : 0 < v_min) (hv₀ : v_min ≤ v₀)
    (hvf : v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) :
    StrictMonoOn (cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) (Icc t₀ t_f) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂; set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cubicPosition φ t) ((continuous_cubicSpeed φ).intervalIntegrable t₁ t₂)
  have hmono : ∫ _ in t₁..t₂, v_min ≤ ∫ t in t₁..t₂, cubicSpeed φ t := by
    refine intervalIntegral.integral_mono_on h₁₂.le (continuous_const.intervalIntegrable t₁ t₂)
      ((continuous_cubicSpeed φ).intervalIntegrable t₁ t₂) fun t ht_sub ↦ ?_
    exact (le_min hv₀ hvf).trans (cubicSpeed_optimalLeaderCoeffs_mem_uIcc ht p₀ p_f v₀
      ⟨ht₁.1.trans ht_sub.1, ht_sub.2.trans ht₂.2⟩).1
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
  linarith [mul_pos (sub_pos.mpr h₁₂) hv_min]

lemma optimalLeaderCoeffs_cruise {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ ≠ t_f)
    (hL : p_f - p₀ = v₀ * (t_f - t₀)) :
    optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ = cubicParamVec 0 0 v₀ (p₀ - v₀ * t₀) := by
  refine (eq_optimalLeaderCoeffs_of_boundary_ne ht ?_ ?_ ?_ ?_).symm <;>
    simp [cubicPosition_apply, cubicSpeed_apply, cubicControl_apply]; linarith
lemma cubicControl_optimalLeaderCoeffs_cruise {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ ≠ t_f)
    (hL : p_f - p₀ = v₀ * (t_f - t₀)) (t : ℝ) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t = 0 := by
  rw [optimalLeaderCoeffs_cruise ht hL]; simp
lemma cubicSpeed_optimalLeaderCoeffs_cruise {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ ≠ t_f)
    (hL : p_f - p₀ = v₀ * (t_f - t₀)) (t : ℝ) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t = v₀ := by
  rw [optimalLeaderCoeffs_cruise ht hL]; simp
lemma cubicPosition_optimalLeaderCoeffs_cruise {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ ≠ t_f)
    (hL : p_f - p₀ = v₀ * (t_f - t₀)) (t : ℝ) :
    cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t = p₀ + v₀ * (t - t₀) := by
  rw [optimalLeaderCoeffs_cruise ht hL]; simp [cubicPosition_apply]; ring
lemma optimalLeaderCoeffs_add_pos {t₀ t_f : ℝ} (ht : t₀ ≠ t_f) (p₀ p_f v₀ δ : ℝ) :
    optimalLeaderCoeffs t₀ t_f (p₀ + δ) (p_f + δ) v₀ =
      optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ + cubicParamVec 0 0 0 δ := by
  refine (eq_optimalLeaderCoeffs_of_boundary_ne ht ?_ ?_ ?_ ?_).symm
  · rw [cubicPosition_add_const, cubicPosition_optimalLeaderCoeffs_entry]
  · rw [cubicSpeed_add_const, cubicSpeed_optimalLeaderCoeffs_entry]
  · rw [cubicPosition_add_const, cubicPosition_optimalLeaderCoeffs_exit_of_ne ht]
  · rw [cubicControl_add_const, cubicControl_optimalLeaderCoeffs_exit]

lemma cubicPosition_optimalLeaderCoeffs_time_shift {t₀ t_f : ℝ} (ht : t₀ ≠ t_f)
    (p₀ p_f v₀ δ t : ℝ) :
    cubicPosition (optimalLeaderCoeffs (t₀ + δ) (t_f + δ) p₀ p_f v₀) (t + δ) =
      cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t := by
  set φ := optimalLeaderCoeffs (t₀ + δ) (t_f + δ) p₀ p_f v₀
  set ψ := cubicParamVec (φ 0) (φ 1 + 3 * φ 0 * δ) (φ 2 + 2 * φ 1 * δ + 3 * φ 0 * δ ^ 2)
    (φ 3 + φ 2 * δ + φ 1 * δ ^ 2 + φ 0 * δ ^ 3)
  have hshift : ∀ s : ℝ, cubicPosition ψ s = cubicPosition φ (s + δ) := fun s ↦ by
    simp only [ψ, cubicPosition_apply, cubicParamVec_zero, cubicParamVec_one,
      cubicParamVec_two, cubicParamVec_three]; ring
  have hshift_v : ∀ s : ℝ, cubicSpeed ψ s = cubicSpeed φ (s + δ) := fun s ↦ by
    simp only [ψ, cubicSpeed_apply, cubicParamVec_zero, cubicParamVec_one,
      cubicParamVec_two]; ring
  have hshift_u : ∀ s : ℝ, cubicControl ψ s = cubicControl φ (s + δ) := fun s ↦ by
    simp only [ψ, cubicControl_apply, cubicParamVec_zero, cubicParamVec_one]; ring
  have hψ : ψ = optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ := by
    refine eq_optimalLeaderCoeffs_of_boundary_ne ht ?_ ?_ ?_ ?_
    · rw [hshift]; exact cubicPosition_optimalLeaderCoeffs_entry (t₀ + δ) (t_f + δ) p₀ p_f v₀
    · rw [hshift_v]; exact cubicSpeed_optimalLeaderCoeffs_entry (t₀ + δ) (t_f + δ) p₀ p_f v₀
    · rw [hshift]; exact cubicPosition_optimalLeaderCoeffs_exit_of_ne (by simpa using ht) p₀ p_f v₀
    · rw [hshift_u]; exact cubicControl_optimalLeaderCoeffs_exit (t₀ + δ) (t_f + δ) p₀ p_f v₀
  rw [← hshift t, hψ]

private lemma continuousOn_optimalLeaderCoeffs_zero (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 0) (Ioi t₀) := by
  simp only [optimalLeaderCoeffs_zero]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t_f ht_f ↦
    mul_ne_zero two_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt ht_f)))
private lemma continuousOn_optimalLeaderCoeffs_one (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 1) (Ioi t₀) :=
  (continuousOn_const.mul (continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀)).mul continuousOn_id
private lemma continuousOn_optimalLeaderCoeffs_two (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 2) (Ioi t₀) :=
  continuousOn_const.add (((continuousOn_const.mul
    (continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀)).mul continuousOn_const).mul (by fun_prop))
private lemma continuousOn_optimalLeaderCoeffs_three (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀ 3) (Ioi t₀) :=
  ((continuousOn_const.sub ((continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀).mul
    continuousOn_const)).sub ((continuousOn_optimalLeaderCoeffs_one t₀ p₀ p_f v₀).mul
    continuousOn_const)).sub ((continuousOn_optimalLeaderCoeffs_two t₀ p₀ p_f v₀).mul
    continuousOn_const)

/-- Continuity of `t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀` on `Ioi t₀`. -/
theorem continuousOn_optimalLeaderCoeffs (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) (Ioi t₀) := by
  rw [continuousOn_pi]; intro k; fin_cases k
  · exact continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀
  · exact continuousOn_optimalLeaderCoeffs_one t₀ p₀ p_f v₀
  · exact continuousOn_optimalLeaderCoeffs_two t₀ p₀ p_f v₀
  · exact continuousOn_optimalLeaderCoeffs_three t₀ p₀ p_f v₀

private lemma comp_fst_Ioi {t₀ : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi t₀)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ g q.1) (Ioi t₀ ×ˢ univ) :=
  hg.comp continuous_fst.continuousOn fun q (hq : q ∈ Ioi t₀ ×ˢ (univ : Set ℝ)) ↦ hq.1

/-- Joint continuity of `(t_f, t) ↦ cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t` on
`(Ioi t₀) ×ˢ univ`. -/
theorem continuousOn_cubicPosition_optimalLeaderCoeffs (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ cubicPosition (optimalLeaderCoeffs t₀ q.1 p₀ p_f v₀) q.2)
      (Ioi t₀ ×ˢ univ) := by
  simp only [cubicPosition_apply]
  exact (((((comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀)).mul
    (continuous_snd.continuousOn.pow 3)).add
    ((comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_one t₀ p₀ p_f v₀)).mul
      (continuous_snd.continuousOn.pow 2))).add
    ((comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_two t₀ p₀ p_f v₀)).mul
      continuous_snd.continuousOn)).add
    (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_three t₀ p₀ p_f v₀)))

/-- Joint continuity of `(t_f, t) ↦ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t` on
`(Ioi t₀) ×ˢ univ`. -/
theorem continuousOn_cubicSpeed_optimalLeaderCoeffs (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ cubicSpeed (optimalLeaderCoeffs t₀ q.1 p₀ p_f v₀) q.2)
      (Ioi t₀ ×ˢ univ) := by
  simp only [cubicSpeed_apply]
  exact ((((continuousOn_const (c := 3)).mul
    (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀))).mul
      (continuous_snd.continuousOn.pow 2)).add
    (((continuousOn_const (c := 2)).mul
      (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_one t₀ p₀ p_f v₀))).mul
        continuous_snd.continuousOn)).add
    (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_two t₀ p₀ p_f v₀))

/-- Joint continuity of `(t_f, t) ↦ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t` on
`(Ioi t₀) ×ˢ univ`. -/
theorem continuousOn_cubicControl_optimalLeaderCoeffs (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ cubicControl (optimalLeaderCoeffs t₀ q.1 p₀ p_f v₀) q.2)
      (Ioi t₀ ×ˢ univ) := by
  simp only [cubicControl_apply]
  exact ((continuousOn_const.mul
    (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_zero t₀ p₀ p_f v₀))).mul
      continuous_snd.continuousOn).add
    (continuousOn_const.mul (comp_fst_Ioi (continuousOn_optimalLeaderCoeffs_one t₀ p₀ p_f v₀)))

/-- Continuity of the exit speed `t_f ↦ v(t_f)` along `optimalLeaderCoeffs` on `Ioi t₀`. -/
theorem continuousOn_exitSpeed_optimalLeaderCoeffs (t₀ p₀ p_f v₀ : ℝ) :
    ContinuousOn (fun t_f ↦ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f) (Ioi t₀) := by
  refine ContinuousOn.congr ?_ fun t_f ht_f ↦
    cubicSpeed_optimalLeaderCoeffs_at_exit (ne_of_lt ht_f) p₀ p_f v₀
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t_f ht_f ↦ ?_
  exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr (ne_of_gt ht_f))

/-! ### 3. Energy Optimality of the Unconstrained Cubic Trajectory -/

/-- Quadratic control-effort (energy) functional `(1 / 2) * ∫ t in t₀..t_f, u(t)²`. -/
noncomputable def doubleIntegratorEnergy (t₀ t_f : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t_f, (1 / 2 : ℝ) * (u t) ^ 2

lemma doubleIntegratorEnergy_def (t₀ t_f : ℝ) :
    doubleIntegratorEnergy t₀ t_f = fun u ↦ ∫ t in t₀..t_f, (1 / 2 : ℝ) * (u t) ^ 2 := rfl

@[simp, grind =] lemma doubleIntegratorEnergy_apply (t₀ t_f : ℝ) (u : ℝ → ℝ) :
    doubleIntegratorEnergy t₀ t_f u = ∫ t in t₀..t_f, (1 / 2 : ℝ) * (u t) ^ 2 := rfl

/-- Orthogonality of `u_star` against admissible control variations `u - u_star` via piecewise
integration by parts, using `u_star(t_f) = 0`. -/
theorem optimalLeaderCoeffs_energy_cross_integral_eq_zero {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_int : IntervalIntegrable u volume t₀ t_f) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) :
    ∫ t in t₀..t_f, cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t *
      (u t - cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) = 0 := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
  let ψ : ℝ → ℝ := fun t ↦
    cubicControl φ t * (v t - cubicSpeed φ t) - 6 * φ 0 * (p t - cubicPosition φ t)
  have hψ_cont : ContinuousOn ψ (uIcc t₀ t_f) := by
    rw [uIcc_of_le ht.le]
    exact ((continuousOn_cubicControl φ _).mul (hv_cont.sub (continuousOn_cubicSpeed φ _))).sub
      (continuousOn_const.mul (hp_cont.sub (continuousOn_cubicPosition φ _)))
  have hint : IntervalIntegrable (fun t ↦ cubicControl φ t * (u t - cubicControl φ t))
      volume t₀ t_f :=
    (hu_int.sub (intervalIntegrable_cubicControl φ t₀ t_f)).continuousOn_mul
      ((uIcc_of_le ht.le).symm ▸ continuousOn_cubicControl φ _)
  have hψ_deriv : ∀ t ∈ Ioo (min t₀ t_f) (max t₀ t_f) \ (F : Set ℝ),
      HasDerivAt ψ (cubicControl φ t * (u t - cubicControl φ t)) t := by
    intro t ht_mem; rw [min_eq_left ht.le, max_eq_right ht.le] at ht_mem
    have hd := hderiv t ht_mem
    convert ((hasDerivAt_cubicControl φ t).mul (hd.2.sub (hasDerivAt_cubicSpeed φ t))).sub
      ((hd.1.sub (hasDerivAt_cubicPosition φ t)).const_mul (6 * φ 0)) using 1
    simp only [Pi.sub_apply]; ring
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (F := F) hψ_cont hψ_deriv hint
  have hψ₀ : ψ t₀ = 0 := by
    simp only [ψ, φ]; rw [hp₀, hv₀, cubicPosition_optimalLeaderCoeffs_entry,
      cubicSpeed_optimalLeaderCoeffs_entry]; ring
  have hψ_f : ψ t_f = 0 := by
    simp only [ψ, φ]; rw [hp_f, cubicPosition_optimalLeaderCoeffs_exit ht,
      cubicControl_optimalLeaderCoeffs_exit]; ring
  linarith

/-- **Exact quadratic energy-gap identity:** energy excess equals `(1 / 2) * ∫ (u - u_star)²`. -/
theorem optimalLeaderCoeffs_energy_eq_add_sq_diff {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_int : IntervalIntegrable u volume t₀ t_f)
    (hu_sq_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume t₀ t_f) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) :
    doubleIntegratorEnergy t₀ t_f u =
      doubleIntegratorEnergy t₀ t_f (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) +
        doubleIntegratorEnergy t₀ t_f
          (fun t ↦ u t - cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀; set ustar := cubicControl φ
  have hcross_zero := optimalLeaderCoeffs_energy_cross_integral_eq_zero ht hp₀ hv₀ hp_f
    hp_cont hv_cont hu_int hderiv
  have hcross_int : IntervalIntegrable (fun t ↦ ustar t * (u t - ustar t)) volume t₀ t_f :=
    (hu_int.sub (intervalIntegrable_cubicControl φ t₀ t_f)).continuousOn_mul
      ((uIcc_of_le ht.le).symm ▸ continuousOn_cubicControl φ _)
  have hdiff_sq_int : IntervalIntegrable (fun t ↦ (u t - ustar t) ^ 2) volume t₀ t_f := by
    have h_eq : (fun t ↦ (u t - ustar t) ^ 2) =
        fun t ↦ (u t) ^ 2 - (ustar t) ^ 2 - 2 * (ustar t * (u t - ustar t)) := by ext t; ring
    rw [h_eq]
    exact (hu_sq_int.sub (intervalIntegrable_cubicControl_sq φ t₀ t_f)).sub (hcross_int.const_mul 2)
  have hpt : (fun t ↦ (1 / 2 : ℝ) * (u t) ^ 2) =
      fun t ↦ (1 / 2 : ℝ) * (ustar t) ^ 2 + (1 / 2 : ℝ) * (u t - ustar t) ^ 2 +
        ustar t * (u t - ustar t) := by ext t; ring
  simp only [doubleIntegratorEnergy_apply]
  rw [hpt, intervalIntegral.integral_add
    (((intervalIntegrable_cubicControl_sq φ t₀ t_f).const_mul _).add (hdiff_sq_int.const_mul _))
    hcross_int, intervalIntegral.integral_add
    ((intervalIntegrable_cubicControl_sq φ t₀ t_f).const_mul _) (hdiff_sq_int.const_mul _),
    hcross_zero, add_zero]

/-- **Global energy optimality of the unconstrained cubic trajectory.** -/
theorem optimalLeaderCoeffs_energy_minimizer {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_int : IntervalIntegrable u volume t₀ t_f)
    (hu_sq_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume t₀ t_f) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) :
    doubleIntegratorEnergy t₀ t_f (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) ≤
      doubleIntegratorEnergy t₀ t_f u := by
  rw [optimalLeaderCoeffs_energy_eq_add_sq_diff ht hp₀ hv₀ hp_f hp_cont hv_cont hu_int hu_sq_int
    hderiv]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (μ := volume) ht.le fun _ _ ↦ by positivity)

/-- Unscaled `L²` energy minimization for the unconstrained cubic trajectory. -/
theorem optimalLeaderCoeffs_l2_minimizer {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_int : IntervalIntegrable u volume t₀ t_f)
    (hu_sq_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume t₀ t_f) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) :
    ∫ t in t₀..t_f, (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ^ 2 ≤
      ∫ t in t₀..t_f, (u t) ^ 2 := by
  have hmin := optimalLeaderCoeffs_energy_minimizer ht hp₀ hv₀ hp_f hp_cont hv_cont hu_int
    hu_sq_int hderiv
  simp only [doubleIntegratorEnergy_apply, intervalIntegral.integral_const_mul] at hmin; linarith

private lemma eq_zero_of_continuousOn_of_integral_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hnn : ∀ t ∈ Icc a b, 0 ≤ g t) (hcont : ContinuousOn g (Icc a b))
    (hint : IntervalIntegrable g volume a b) (hzero : ∫ t in a..b, g t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  intro t ht_mem; by_contra hne
  obtain ⟨δ, _, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht_mem) (g t)
    (lt_of_le_of_ne (hnn t ht_mem) (Ne.symm hne))
  have ha'b' : max a (t - δ) < min b (t + δ) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [ht_mem.2]⟩, ⟨by linarith [ht_mem.1], by linarith⟩⟩
  have hsub : Ioo (max a (t - δ)) (min b (t + δ)) ⊆ Function.support g ∩ Ioc a b := by
    intro s hs
    have hs_ab : s ∈ Icc a b :=
      ⟨(le_max_left a (t - δ)).trans hs.1.le, hs.2.le.trans (min_le_left b (t + δ))⟩
    have hd := hδ hs_ab (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [le_max_right a (t - δ), hs.1], by linarith [min_le_right b (t + δ), hs.2]⟩)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨Function.mem_support.mpr (by linarith), (le_max_left a (t - δ)).trans_lt hs.1,
      hs.2.le.trans (min_le_left b (t + δ))⟩
  have h_ae_nn : 0 ≤ᵐ[volume.restrict (uIoc a b)] g := by
    rw [uIoc_of_le hab.le, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun s hs ↦ hnn s (Ioc_subset_Icc_self hs)
  have hpos_int : 0 < ∫ t in a..b, g t :=
    (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h_ae_nn hint).2
      ⟨hab, lt_of_lt_of_le ((Measure.measure_Ioo_pos _).mpr ha'b') (measure_mono hsub)⟩
  linarith

/-- **Uniqueness of continuous energy minimizers.** Any trajectory `(p, v, u)` with `u` continuous
on `[t₀, t_f]` achieving the optimal energy agrees identically with the cubic trajectory. -/
theorem optimalLeaderCoeffs_energy_unique_of_continuousOn {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {p v u : ℝ → ℝ} (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀) (hp_f : p t_f = p_f)
    (hp_cont : ContinuousOn p (Icc t₀ t_f)) (hv_cont : ContinuousOn v (Icc t₀ t_f))
    (hu_cont : ContinuousOn u (Icc t₀ t_f)) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t)
    (heq : doubleIntegratorEnergy t₀ t_f u =
      doubleIntegratorEnergy t₀ t_f (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀))) :
    ∀ t ∈ Icc t₀ t_f, u t = cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
      v t = cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
      p t = cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
  have hgap := optimalLeaderCoeffs_energy_eq_add_sq_diff ht hp₀ hv₀ hp_f hp_cont hv_cont
    (hu_cont.intervalIntegrable_of_Icc ht.le) ((hu_cont.pow 2).intervalIntegrable_of_Icc ht.le)
    hderiv
  have hint_zero : ∫ t in t₀..t_f, (1 / 2 : ℝ) * (u t - cubicControl φ t) ^ 2 = 0 := by
    simp only [doubleIntegratorEnergy_apply] at heq hgap; linarith
  have hdiff_cont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * (u t - cubicControl φ t) ^ 2)
      (Icc t₀ t_f) := continuousOn_const.mul ((hu_cont.sub (continuousOn_cubicControl φ _)).pow 2)
  have h_ae := eq_zero_of_continuousOn_of_integral_eq_zero ht (fun _ _ ↦ by positivity) hdiff_cont
    (hdiff_cont.intervalIntegrable_of_Icc ht.le) hint_zero
  have hu_eq : ∀ t ∈ Icc t₀ t_f, u t = cubicControl φ t := fun t ht_mem ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [h_ae t ht_mem]))
  have hderiv' : ∀ t ∈ Ioo t₀ t_f \ (F : Set ℝ),
      HasDerivAt p (v t) t ∧ HasDerivAt v (cubicControl φ t) t := fun t ht_mem ↦
    ⟨(hderiv t ht_mem).1,
      by rw [← hu_eq t (Ioo_subset_Icc_self ht_mem.1)]; exact (hderiv t ht_mem).2⟩
  have hpv_eq := eq_cubic_of_hasDerivAt_cubicControl (φ := φ) (δ := 0)
    (by rw [hp₀, cubicPosition_optimalLeaderCoeffs_entry, add_zero])
    (by rw [hv₀, cubicSpeed_optimalLeaderCoeffs_entry]) hp_cont hv_cont hderiv'
  exact fun t ht_mem ↦ ⟨hu_eq t ht_mem, (hpv_eq t ht_mem).1, by simpa using (hpv_eq t ht_mem).2⟩

/-- Double-integrator state vector field `f(t, x, u) = (x₁, u)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleIntegratorDyn (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 1, u]
lemma doubleIntegratorDyn_def : doubleIntegratorDyn = fun (_ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) ↦ WithLp.toLp 2 ![x.ofLp 1, u] := rfl
@[simp, grind =] lemma doubleIntegratorDyn_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    doubleIntegratorDyn t x u = WithLp.toLp 2 ![x.ofLp 1, u] := rfl

/-- Running quadratic control cost `L(t, x, u) = (1 / 2) * u²`. -/
noncomputable def quadraticControlCost (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u ^ 2
lemma quadraticControlCost_def : quadraticControlCost = fun (_ : ℝ)
    (_ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) ↦ (1 / 2 : ℝ) * u ^ 2 := rfl
@[simp, grind =] lemma quadraticControlCost_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    quadraticControlCost t x u = (1 / 2 : ℝ) * u ^ 2 := rfl

private def freeExitSpeedCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x.ofLp 0 = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at ha hb ⊢; linarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, Pi.smul_apply] at ha ⊢; simp [ha]
  isClosed' := isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 0)

private lemma mem_freeExitSpeedCone_iff (y x_ref : EuclideanSpace ℝ (Fin 2)) :
    y - x_ref ∈ freeExitSpeedCone ↔ y.ofLp 0 = x_ref.ofLp 0 := by
  change (y - x_ref).ofLp 0 = 0 ↔ y.ofLp 0 = x_ref.ofLp 0; simp [sub_eq_zero]
private lemma inner_euclid2 (a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- **Pontryagin conic-transversality proof of energy optimality** via
`Dynamics.bolzaCost_le_of_pontryagin_conic_transversality` and costate
`λ(t) = (6 a, -u_star(t))`. -/
theorem optimalLeaderCoeffs_bolzaCost_minimizer
    {t₀ t_f p₀ p_f v₀ : ℝ} (ht : t₀ < t_f)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess doubleIntegratorDyn quadraticControlCost
      univ t₀ t_f (WithLp.toLp 2 ![p₀, v₀]) x u)
    (hterm : (x t_f).ofLp 0 = p_f) :
    Dynamics.bolzaCost quadraticControlCost (fun _ ↦ 0) t₀ t_f
        (fun t ↦ WithLp.toLp 2
          ![cubicPosition (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t,
            cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t])
        (cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀)) ≤
      Dynamics.bolzaCost quadraticControlCost (fun _ ↦ 0) t₀ t_f x u := by
  set φ := optimalLeaderCoeffs t₀ t_f p₀ p_f v₀
  set xstar : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![cubicPosition φ t, cubicSpeed φ t]
  set ustar := cubicControl φ
  set x_ref : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p_f, 0]
  have hxstar_cont : ContinuousOn xstar (Icc t₀ t_f) := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_)
    rw [continuous_pi_iff]; intro k; fin_cases k
    · exact continuous_cubicPosition φ
    · exact continuous_cubicSpeed φ
  have hxstar_deriv : ∀ t : ℝ,
      HasDerivAt xstar (doubleIntegratorDyn t (xstar t) (ustar t)) t := by
    intro t
    have hpi : HasDerivAt (fun s : ℝ ↦ ![cubicPosition φ s, cubicSpeed φ s])
        ![cubicSpeed φ t, cubicControl φ t] t := by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · exact hasDerivAt_cubicPosition φ t
      · exact hasDerivAt_cubicSpeed φ t
    have hd : (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
        ![cubicSpeed φ t, cubicControl φ t] = doubleIntegratorDyn t (xstar t) (ustar t) :=
      PiLp.ext fun k ↦ by fin_cases k <;> rfl
    have hc := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt t hpi
    rw [hd] at hc; exact hc
  have hadm_star : Dynamics.IsPiecewiseAdmissibleProcess doubleIntegratorDyn
      quadraticControlCost univ t₀ t_f (WithLp.toLp 2 ![p₀, v₀]) xstar ustar := by
    refine ⟨?_, hxstar_cont, fun _ _ ↦ mem_univ _, ?_, ?_, ∅, fun t _ ↦ hxstar_deriv t⟩
    · refine PiLp.ext fun k ↦ ?_; fin_cases k
      · exact cubicPosition_optimalLeaderCoeffs_entry t₀ t_f p₀ p_f v₀
      · exact cubicSpeed_optimalLeaderCoeffs_entry t₀ t_f p₀ p_f v₀
    · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_).intervalIntegrable t₀ t_f
      rw [continuous_pi_iff]; intro k; fin_cases k
      · exact continuous_cubicSpeed φ
      · exact continuous_cubicControl φ
    · exact ((continuous_cubicControl φ).pow 2).const_mul (1 / 2 : ℝ) |>.intervalIntegrable t₀ t_f
  have hterm_star : xstar t_f - x_ref ∈ freeExitSpeedCone := by
    rw [mem_freeExitSpeedCone_iff]; exact cubicPosition_optimalLeaderCoeffs_exit ht p₀ p_f v₀
  have hterm_x : x t_f - x_ref ∈ freeExitSpeedCone := by
    rw [mem_freeExitSpeedCone_iff]; exact hterm
  let costate : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![6 * φ 0, -ustar t]
  let costate' : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, -(6 * φ 0)]
  have hcost_cont : ContinuousOn costate (Icc t₀ t_f) := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_)
    rw [continuous_pi_iff]; intro k; fin_cases k
    · exact continuous_const
    · exact (continuous_cubicControl φ).neg
  have hcost_deriv : ∀ t ∈ Ioo t₀ t_f \ (∅ : Finset ℝ), HasDerivAt costate (costate' t) t := by
    intro t _
    have hpi : HasDerivAt (fun s : ℝ ↦ ![6 * φ 0, -ustar s]) ![0, -(6 * φ 0)] t := by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · exact hasDerivAt_const t (6 * φ 0)
      · exact (hasDerivAt_cubicControl φ t).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hpi
  have hmin : ∀ t ∈ Ioo t₀ t_f, ∀ w ∈ (univ : Set ℝ),
      Dynamics.pontryaginHamiltonian doubleIntegratorDyn quadraticControlCost
          t (xstar t) (costate t) (ustar t) ≤
        Dynamics.pontryaginHamiltonian doubleIntegratorDyn quadraticControlCost
          t (xstar t) (costate t) w := fun t _ w _ ↦ by
    simp only [Dynamics.pontryaginHamiltonian_apply, quadraticControlCost_apply,
      doubleIntegratorDyn_apply, inner_euclid2, costate, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (w - ustar t)]
  have hadj : ∀ t ∈ Ioo t₀ t_f, ∀ (y : EuclideanSpace ℝ (Fin 2)), ∀ w ∈ (univ : Set ℝ),
      -inner ℝ (costate' t) (y - xstar t) ≤
        Dynamics.pontryaginHamiltonian doubleIntegratorDyn quadraticControlCost
            t y (costate t) w -
          Dynamics.pontryaginHamiltonian doubleIntegratorDyn quadraticControlCost
            t (xstar t) (costate t) w := fun t _ y w _ ↦ by
    simp only [Dynamics.pontryaginHamiltonian_apply, quadraticControlCost_apply,
      doubleIntegratorDyn_apply, inner_euclid2, costate, costate', WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hc1 : (costate t_f).ofLp 1 = 0 := by
    change -cubicControl φ t_f = 0; rw [cubicControl_optimalLeaderCoeffs_exit, neg_zero]
  have hpolar : costate t_f - 0 ∈ freeExitSpeedCone.polar := by
    rw [sub_zero, ProperCone.mem_polar_iff]; intro z hz
    have hz0 : z.ofLp 0 = 0 := by simpa using (mem_freeExitSpeedCone_iff z 0).mp (by simpa using hz)
    rw [inner_euclid2, hz0, hc1, zero_mul, mul_zero, add_zero]
  have hcomp : inner ℝ (costate t_f - 0) (xstar t_f - x_ref) = 0 := by
    rw [sub_zero, inner_euclid2]
    have hx0 : (xstar t_f - x_ref).ofLp 0 = 0 := by
      change cubicPosition φ t_f - p_f = 0; rw [cubicPosition_optimalLeaderCoeffs_exit ht, sub_self]
    rw [hx0, hc1, mul_zero, zero_mul, add_zero]
  exact Dynamics.bolzaCost_le_of_pontryagin_conic_transversality ht.le hadm_star hterm_star
    hcost_cont (continuous_const.intervalIntegrable t₀ t_f) hcost_deriv hmin hadj
    (fun _ _ ↦ by simp) hpolar hcomp hadm hterm_x

/-! ### 4. Exact State/Control Feasibility and Closed-Form Exit-Time Bounds -/

theorem cubicControl_optimalLeaderCoeffs_le_iff {t₀ t_f p₀ p_f v₀ u_max : ℝ}
    (ht : t₀ < t_f) (hu : 0 ≤ u_max) :
    (∀ t ∈ Icc t₀ t_f, cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max) ↔
      cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ ≤ u_max :=
  ⟨fun h ↦ h t₀ (left_mem_Icc.mpr ht.le), fun h₀ _ ht_mem ↦
    (cubicControl_optimalLeaderCoeffs_mem_uIcc ht p₀ p_f v₀ ht_mem).2.trans (max_le hu h₀)⟩
theorem le_cubicControl_optimalLeaderCoeffs_iff {t₀ t_f p₀ p_f v₀ u_min : ℝ}
    (ht : t₀ < t_f) (hu : u_min ≤ 0) :
    (∀ t ∈ Icc t₀ t_f, u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ↔
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ :=
  ⟨fun h ↦ h t₀ (left_mem_Icc.mpr ht.le), fun h₀ _ ht_mem ↦
    (le_min hu h₀).trans (cubicControl_optimalLeaderCoeffs_mem_uIcc ht p₀ p_f v₀ ht_mem).1⟩
theorem cubicSpeed_optimalLeaderCoeffs_le_iff {t₀ t_f p₀ p_f v₀ v_max : ℝ}
    (ht : t₀ < t_f) (hv : v₀ ≤ v_max) :
    (∀ t ∈ Icc t₀ t_f, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≤ v_max :=
  ⟨fun h ↦ h t_f (right_mem_Icc.mpr ht.le), fun hf _ ht_mem ↦
    (cubicSpeed_optimalLeaderCoeffs_mem_uIcc ht p₀ p_f v₀ ht_mem).2.trans (max_le hv hf)⟩
theorem le_cubicSpeed_optimalLeaderCoeffs_iff {t₀ t_f p₀ p_f v₀ v_min : ℝ}
    (ht : t₀ < t_f) (hv : v_min ≤ v₀) :
    (∀ t ∈ Icc t₀ t_f, v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ↔
      v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f :=
  ⟨fun h ↦ h t_f (right_mem_Icc.mpr ht.le), fun hf _ ht_mem ↦
    (le_min hv hf).trans (cubicSpeed_optimalLeaderCoeffs_mem_uIcc ht p₀ p_f v₀ ht_mem).1⟩

/-- Travel duration at which `v(t_f) = v_max`: `3 L / (v₀ + 2 v_max)`. -/
noncomputable def durationVMax (L v₀ v_max : ℝ) : ℝ := 3 * L / (v₀ + 2 * v_max)
lemma durationVMax_def : durationVMax = fun L v₀ v_max ↦ 3 * L / (v₀ + 2 * v_max) := rfl
@[simp, grind =] lemma durationVMax_apply (L v₀ v_max : ℝ) :
    durationVMax L v₀ v_max = 3 * L / (v₀ + 2 * v_max) := rfl

/-- Travel duration at which `u(t₀) = u_max`: `(√(9 v₀² + 12 L u_max) - 3 v₀) / (2 u_max)`. -/
noncomputable def durationUMax (L v₀ u_max : ℝ) : ℝ :=
  (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max)
lemma durationUMax_def : durationUMax = fun L v₀ u_max ↦
    (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max) := rfl
@[simp, grind =] lemma durationUMax_apply (L v₀ u_max : ℝ) :
    durationUMax L v₀ u_max =
      (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max) := rfl

/-- Exact minimum feasible travel duration
`max (durationUMax L v₀ u_max) (durationVMax L v₀ v_max)`. -/
noncomputable def minFeasibleDuration (L v₀ v_max u_max : ℝ) : ℝ :=
  max (durationUMax L v₀ u_max) (durationVMax L v₀ v_max)
lemma minFeasibleDuration_def : minFeasibleDuration = fun L v₀ v_max u_max ↦
    max (durationUMax L v₀ u_max) (durationVMax L v₀ v_max) := rfl
@[simp, grind =] lemma minFeasibleDuration_apply (L v₀ v_max u_max : ℝ) :
    minFeasibleDuration L v₀ v_max u_max =
      max (durationUMax L v₀ u_max) (durationVMax L v₀ v_max) := rfl

/-- Exact minimum feasible exit time `t₀ + minFeasibleDuration L v₀ v_max u_max`. -/
noncomputable def minFeasibleExitTime (t₀ L v₀ v_max u_max : ℝ) : ℝ :=
  t₀ + minFeasibleDuration L v₀ v_max u_max
lemma minFeasibleExitTime_def : minFeasibleExitTime = fun t₀ L v₀ v_max u_max ↦
    t₀ + minFeasibleDuration L v₀ v_max u_max := rfl
@[simp, grind =] lemma minFeasibleExitTime_apply (t₀ L v₀ v_max u_max : ℝ) :
    minFeasibleExitTime t₀ L v₀ v_max u_max =
      t₀ + minFeasibleDuration L v₀ v_max u_max := rfl

/-- Travel duration at which `v(t_f) = v_min`: `3 L / (v₀ + 2 v_min)`. -/
noncomputable def durationVMin (L v₀ v_min : ℝ) : ℝ := 3 * L / (v₀ + 2 * v_min)
lemma durationVMin_def : durationVMin = fun L v₀ v_min ↦ 3 * L / (v₀ + 2 * v_min) := rfl
@[simp, grind =] lemma durationVMin_apply (L v₀ v_min : ℝ) :
    durationVMin L v₀ v_min = 3 * L / (v₀ + 2 * v_min) := rfl

/-- Smaller positive root of `u(t₀) = u_min` when `u_min < 0` and `9 v₀² + 12 L u_min ≥ 0`. -/
noncomputable def durationUMinLower (L v₀ u_min : ℝ) : ℝ :=
  (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min)
lemma durationUMinLower_def : durationUMinLower = fun L v₀ u_min ↦
    (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) := rfl
@[simp, grind =] lemma durationUMinLower_apply (L v₀ u_min : ℝ) :
    durationUMinLower L v₀ u_min =
      (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) := rfl

/-- Larger positive root of `u(t₀) = u_min` when `u_min < 0` and `9 v₀² + 12 L u_min ≥ 0`. -/
noncomputable def durationUMinUpper (L v₀ u_min : ℝ) : ℝ :=
  (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min)
lemma durationUMinUpper_def : durationUMinUpper = fun L v₀ u_min ↦
    (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) := rfl
@[simp, grind =] lemma durationUMinUpper_apply (L v₀ u_min : ℝ) :
    durationUMinUpper L v₀ u_min =
      (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) := rfl

/-- Primary maximum feasible travel duration ensuring `u_min ≤ u(t₀)` and `v_min ≤ v(t_f)`. -/
noncomputable def maxFeasibleDurationPrimary (L v₀ v_min u_min : ℝ) : ℝ :=
  if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
  else min (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min)
lemma maxFeasibleDurationPrimary_def : maxFeasibleDurationPrimary = fun L v₀ v_min u_min ↦
    if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
    else min (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min) := rfl
@[simp, grind =] lemma maxFeasibleDurationPrimary_apply (L v₀ v_min u_min : ℝ) :
    maxFeasibleDurationPrimary L v₀ v_min u_min =
      if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
      else min (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min) := rfl

/-- Primary maximum feasible exit time `t₀ + maxFeasibleDurationPrimary L v₀ v_min u_min`. -/
noncomputable def maxFeasibleExitTimePrimary (t₀ L v₀ v_min u_min : ℝ) : ℝ :=
  t₀ + maxFeasibleDurationPrimary L v₀ v_min u_min
lemma maxFeasibleExitTimePrimary_def : maxFeasibleExitTimePrimary = fun t₀ L v₀ v_min u_min ↦
    t₀ + maxFeasibleDurationPrimary L v₀ v_min u_min := rfl
@[simp, grind =] lemma maxFeasibleExitTimePrimary_apply (t₀ L v₀ v_min u_min : ℝ) :
    maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min =
      t₀ + maxFeasibleDurationPrimary L v₀ v_min u_min := rfl

lemma durationVMax_pos {L v₀ v_max : ℝ} (hL : 0 < L) (hv₀ : 0 ≤ v₀) (hv : 0 < v_max) :
    0 < durationVMax L v₀ v_max := by rw [durationVMax_apply]; positivity
lemma durationUMax_pos {L v₀ u_max : ℝ} (hL : 0 < L) (hv₀ : 0 ≤ v₀) (hu : 0 < u_max) :
    0 < durationUMax L v₀ u_max := by
  rw [durationUMax_apply]
  exact div_pos (sub_pos.mpr (Real.lt_sqrt (by positivity) |>.mpr (by nlinarith))) (by positivity)
lemma minFeasibleDuration_pos {L v₀ v_max u_max : ℝ}
    (hL : 0 < L) (hv₀ : 0 ≤ v₀) (hv : 0 < v_max) : 0 < minFeasibleDuration L v₀ v_max u_max :=
  lt_max_of_lt_right (durationVMax_pos hL hv₀ hv)
lemma durationVMin_pos {L v₀ v_min : ℝ} (hL : 0 < L) (hv₀ : 0 ≤ v₀) (hv : 0 < v_min) :
    0 < durationVMin L v₀ v_min := by rw [durationVMin_apply]; positivity
lemma durationUMinLower_pos {L v₀ u_min : ℝ} (hL : 0 < L) (hv₀ : 0 < v₀) (hu : u_min < 0) :
    0 < durationUMinLower L v₀ u_min := by
  rw [durationUMinLower_apply]
  exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.sqrt_lt' (by positivity) |>.mpr (by nlinarith)))
    (by linarith)
lemma durationUMinLower_le_durationUMinUpper {L v₀ u_min : ℝ} (hu : u_min < 0) :
    durationUMinLower L v₀ u_min ≤ durationUMinUpper L v₀ u_min := by
  rw [durationUMinLower_apply, durationUMinUpper_apply, ← sub_nonneg]
  have hm : 0 < -u_min := neg_pos.mpr hu
  have hdiff : (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) -
      (Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) - 3 * v₀) / (2 * u_min) =
      Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min) / (-u_min) := by field_simp [hu.ne, hm.ne']; ring
  rw [hdiff]; positivity
lemma maxFeasibleDurationPrimary_pos {L v₀ v_min u_min : ℝ}
    (hL : 0 < L) (hv₀ : 0 < v₀) (hv : 0 < v_min) (hu : u_min < 0) :
    0 < maxFeasibleDurationPrimary L v₀ v_min u_min := by
  rw [maxFeasibleDurationPrimary_apply]; split_ifs
  · exact durationVMin_pos hL hv₀.le hv
  · exact lt_min (durationUMinLower_pos hL hv₀ hu) (durationVMin_pos hL hv₀.le hv)

/-- Equivalence between `v(t_f) ≤ v_max` and `durationVMax ≤ t_f - t₀`. -/
theorem cubicSpeed_exit_le_iff_durationVMax_le {t₀ t_f p₀ p_f v₀ v_max : ℝ}
    (ht : t₀ < t_f) (hv₀ : 0 ≤ v₀) (hv : 0 < v_max) :
    cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ≤ v_max ↔
      durationVMax (p_f - p₀) v₀ v_max ≤ t_f - t₀ := by
  have hT : 0 < t_f - t₀ := sub_pos.mpr ht
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit ht.ne, durationVMax_apply,
    div_le_iff₀ (by positivity), div_le_iff₀ (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `v_min ≤ v(t_f)` and `t_f - t₀ ≤ durationVMin`. -/
theorem le_cubicSpeed_exit_iff_le_durationVMin {t₀ t_f p₀ p_f v₀ v_min : ℝ}
    (ht : t₀ < t_f) (hv₀ : 0 ≤ v₀) (hv : 0 < v_min) :
    v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f ↔
      t_f - t₀ ≤ durationVMin (p_f - p₀) v₀ v_min := by
  have hT : 0 < t_f - t₀ := sub_pos.mpr ht
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit ht.ne, durationVMin_apply,
    le_div_iff₀ (by positivity), le_div_iff₀ (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma quad_uMax_factor {L v₀ u_max T : ℝ} (hL : 0 < L) (hv₀ : 0 ≤ v₀) (hu : 0 < u_max) :
    u_max * T ^ 2 + 3 * v₀ * T - 3 * L = u_max * (T - durationUMax L v₀ u_max) *
      (T - (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max)) := by
  have _ := hv₀
  set r := Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max)
  have hsq : r ^ 2 = 9 * v₀ ^ 2 + 12 * L * u_max := Real.sq_sqrt (by positivity)
  rw [durationUMax_apply]
  have hq : u_max * (T - (r - 3 * v₀) / (2 * u_max)) * (T - (-r - 3 * v₀) / (2 * u_max)) =
      u_max * T ^ 2 + 3 * v₀ * T - (r ^ 2 - 9 * v₀ ^ 2) / (4 * u_max) := by
    field_simp [hu.ne']; ring
  change _ = u_max * (T - (r - 3 * v₀) / (2 * u_max)) * (T - (-r - 3 * v₀) / (2 * u_max))
  rw [hq, hsq]; field_simp [hu.ne']; ring

/-- Equivalence between `u(t₀) ≤ u_max` and `durationUMax ≤ t_f - t₀`. -/
theorem cubicControl_entry_le_iff_durationUMax_le {t₀ t_f p₀ p_f v₀ u_max : ℝ}
    (ht : t₀ < t_f) (hL : 0 < p_f - p₀) (hv₀ : 0 ≤ v₀) (hu : 0 < u_max) :
    cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ ≤ u_max ↔
      durationUMax (p_f - p₀) v₀ u_max ≤ t_f - t₀ := by
  set T := t_f - t₀; set L := p_f - p₀; have hT : 0 < T := sub_pos.mpr ht
  rw [cubicControl_optimalLeaderCoeffs_at_entry ht.ne, div_le_iff₀ (sq_pos_of_pos hT)]
  have hneg : (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max) < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.sqrt_pos.mpr (by positivity :
      0 < 9 * v₀ ^ 2 + 12 * L * u_max)]) (by positivity)
  have hfac := quad_uMax_factor (T := T) hL hv₀ hu
  have hpos_right : 0 < u_max * (T - (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) /
      (2 * u_max)) := mul_pos hu (by linarith)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : 0 ≤ u_max * T ^ 2 + 3 * v₀ * T - 3 * L := by linarith
    rw [hfac, mul_right_comm] at h0; linarith [nonneg_of_mul_nonneg_right h0 hpos_right]
  · have h0 : 0 ≤ u_max * T ^ 2 + 3 * v₀ * T - 3 * L := by
      rw [hfac, mul_right_comm]; exact mul_nonneg hpos_right.le (sub_nonneg.mpr h)
    linarith

/-- When `9 * v₀² + 12 * (p_f - p₀) * u_min < 0` with `u_min < 0`, `u_min < u(t₀)` holds for every
`t_f > t₀`. -/
theorem lt_cubicControl_entry_of_disc_neg {t₀ t_f p₀ p_f v₀ u_min : ℝ}
    (ht : t₀ < t_f) (hu : u_min < 0) (hdisc : 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min < 0) :
    u_min < cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ := by
  set T := t_f - t₀; set L := p_f - p₀
  rw [cubicControl_optimalLeaderCoeffs_at_entry ht.ne, lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))]
  have hm : 0 < -u_min := neg_pos.mpr hu
  have hsq_id : 4 * (-u_min) * ((-u_min) * T ^ 2 - 3 * v₀ * T + 3 * L) =
      (2 * (-u_min) * T - 3 * v₀) ^ 2 - (9 * v₀ ^ 2 + 12 * L * u_min) := by ring
  have hrhs : 0 < (2 * (-u_min) * T - 3 * v₀) ^ 2 - (9 * v₀ ^ 2 + 12 * L * u_min) := by
    linarith [sq_nonneg (2 * (-u_min) * T - 3 * v₀)]
  nlinarith

private lemma quad_uMin_factor {L v₀ u_min T : ℝ} (hu : u_min < 0)
    (hdisc : 0 ≤ 9 * v₀ ^ 2 + 12 * L * u_min) :
    (-u_min) * T ^ 2 - 3 * v₀ * T + 3 * L =
      (-u_min) * (T - durationUMinLower L v₀ u_min) * (T - durationUMinUpper L v₀ u_min) := by
  set r := Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min)
  have hsq : r ^ 2 = 9 * v₀ ^ 2 + 12 * L * u_min := Real.sq_sqrt hdisc
  rw [durationUMinLower_apply, durationUMinUpper_apply]
  have hq : (-u_min) * (T - (r - 3 * v₀) / (2 * u_min)) * (T - (-r - 3 * v₀) / (2 * u_min)) =
      (-u_min) * T ^ 2 - 3 * v₀ * T + (9 * v₀ ^ 2 - r ^ 2) / (4 * (-u_min)) := by
    field_simp [hu.ne]; ring
  change _ = (-u_min) * (T - (r - 3 * v₀) / (2 * u_min)) * (T - (-r - 3 * v₀) / (2 * u_min))
  rw [hq, hsq]; field_simp [hu.ne]; ring

/-- When `0 ≤ 9 * v₀² + 12 * (p_f - p₀) * u_min` with `u_min < 0`, `u_min ≤ u(t₀)` holds iff
`t_f - t₀ ≤ durationUMinLower` or `durationUMinUpper ≤ t_f - t₀`. -/
theorem le_cubicControl_entry_iff_of_disc_nonneg {t₀ t_f p₀ p_f v₀ u_min : ℝ}
    (ht : t₀ < t_f) (hu : u_min < 0) (hdisc : 0 ≤ 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min) :
    u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t₀ ↔
      t_f - t₀ ≤ durationUMinLower (p_f - p₀) v₀ u_min ∨
        durationUMinUpper (p_f - p₀) v₀ u_min ≤ t_f - t₀ := by
  set T := t_f - t₀; set L := p_f - p₀; have hm : 0 < -u_min := neg_pos.mpr hu
  have hle_roots := durationUMinLower_le_durationUMinUpper (L := L) (v₀ := v₀) hu
  rw [cubicControl_optimalLeaderCoeffs_at_entry ht.ne, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))]
  have hfac := quad_uMin_factor (T := T) hu hdisc
  have hiff : 0 ≤ (-u_min) * T ^ 2 - 3 * v₀ * T + 3 * L ↔
      T ≤ durationUMinLower L v₀ u_min ∨ durationUMinUpper L v₀ u_min ≤ T := by
    rw [hfac, mul_assoc, mul_nonneg_iff_of_pos_left hm]
    refine ⟨fun hprod ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot
      have h1 : 0 < T - durationUMinLower L v₀ u_min := sub_pos.mpr hnot.1
      have h2 : T - durationUMinUpper L v₀ u_min < 0 := sub_neg.mpr hnot.2
      nlinarith
    · rintro (h | h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hle_roots))
      · exact mul_nonneg (sub_nonneg.mpr (hle_roots.trans h)) (sub_nonneg.mpr h)
  exact Iff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ hiff

/-- **Exact characterization of state and control feasibility on `[t₀, t_f]`** in terms of the
travel duration `T = t_f - t₀`. -/
theorem feasibleControlAndSpeed_iff_exact {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    (∀ t ∈ Icc t₀ t_f,
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      minFeasibleDuration (p_f - p₀) v₀ v_max u_max ≤ t_f - t₀ ∧
        t_f - t₀ ≤ durationVMin (p_f - p₀) v₀ v_min ∧
        (0 ≤ 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min →
          t_f - t₀ ≤ durationUMinLower (p_f - p₀) v₀ u_min ∨
            durationUMinUpper (p_f - p₀) v₀ u_min ≤ t_f - t₀) := by
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le hv_min hv₀_min
  have hv_max : 0 < v_max := lt_of_lt_of_le hv₀_pos hv₀_max
  have hall :
      (∀ t ∈ Icc t₀ t_f, u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      (∀ t ∈ Icc t₀ t_f, u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ∧
        (∀ t ∈ Icc t₀ t_f, cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max) ∧
        (∀ t ∈ Icc t₀ t_f, v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t) ∧
        (∀ t ∈ Icc t₀ t_f, cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) :=
    ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2.1,
      fun t ht ↦ (h t ht).2.2.1, fun t ht ↦ (h t ht).2.2.2⟩,
      fun ⟨h1, h2, h3, h4⟩ t ht ↦ ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩⟩
  rw [hall, le_cubicControl_optimalLeaderCoeffs_iff ht hu_min.le,
    cubicControl_optimalLeaderCoeffs_le_iff ht hu_max.le,
    le_cubicSpeed_optimalLeaderCoeffs_iff ht hv₀_min,
    cubicSpeed_optimalLeaderCoeffs_le_iff ht hv₀_max,
    cubicControl_entry_le_iff_durationUMax_le ht hL hv₀_pos.le hu_max,
    le_cubicSpeed_exit_iff_le_durationVMin ht hv₀_pos.le hv_min,
    cubicSpeed_exit_le_iff_durationVMax_le ht hv₀_pos.le hv_max, minFeasibleDuration_apply,
    max_le_iff]
  refine ⟨fun ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ ↦ ⟨⟨hu_hi, hv_hi⟩, hv_lo, fun hdisc ↦
    (le_cubicControl_entry_iff_of_disc_nonneg ht hu_min hdisc).mp hu_lo⟩,
    fun ⟨⟨hu_hi, hv_hi⟩, hv_lo, hdisc⟩ ↦ ⟨?_, hu_hi, hv_lo, hv_hi⟩⟩
  by_cases hsign : 0 ≤ 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min
  · exact (le_cubicControl_entry_iff_of_disc_nonneg ht hu_min hsign).mpr (hdisc hsign)
  · push Not at hsign; exact (lt_cubicControl_entry_of_disc_neg ht hu_min hsign).le

lemma lt_of_mem_Icc_primary {t₀ t_f L v₀ v_min v_max u_min _u_max : ℝ}
    (hL : 0 < L) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (ht_mem : t_f ∈ Icc (minFeasibleExitTime t₀ L v₀ v_max _u_max)
      (maxFeasibleExitTimePrimary t₀ L v₀ v_min u_min)) : t₀ < t_f := by
  have hv₀_pos : 0 ≤ v₀ := (lt_of_lt_of_le hv_min hv₀_min).le
  have hv_max : 0 < v_max := lt_of_lt_of_le (lt_of_lt_of_le hv_min hv₀_min) hv₀_max
  have hmin_pos := minFeasibleDuration_pos (u_max := _u_max) hL hv₀_pos hv_max
  have hlo := ht_mem.1; rw [minFeasibleExitTime_apply] at hlo; linarith

/-- Every `t_f` in `[minFeasibleExitTime, maxFeasibleExitTimePrimary]` satisfies `t₀ < t_f` and
all control and speed box constraints on `[t₀, t_f]`. -/
theorem feasibleControlAndSpeed_of_mem_Icc_primary
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min)) :
    ∀ t ∈ Icc t₀ t_f,
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max := by
  have ht := lt_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max ht_mem
  rw [feasibleControlAndSpeed_iff_exact ht hL hv_min hv₀_min hv₀_max hu_min hu_max]
  have hlo := ht_mem.1; have hhi := ht_mem.2
  rw [minFeasibleExitTime_apply] at hlo
  rw [maxFeasibleExitTimePrimary_apply, maxFeasibleDurationPrimary_apply] at hhi
  refine ⟨by linarith, ?_, fun _ ↦ Or.inl ?_⟩
  · split_ifs at hhi
    · linarith
    · linarith [min_le_right (durationUMinLower (p_f - p₀) v₀ u_min)
        (durationVMin (p_f - p₀) v₀ v_min)]
  · split_ifs at hhi
    · linarith
    · linarith [min_le_left (durationUMinLower (p_f - p₀) v₀ u_min)
        (durationVMin (p_f - p₀) v₀ v_min)]

lemma exitSpeed_pos_of_mem_Icc_primary {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (ht_mem : t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min)) :
    0 < cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t_f := by
  have ht := lt_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max ht_mem
  exact lt_of_lt_of_le hv_min (feasibleControlAndSpeed_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max
    hu_min hu_max ht_mem t_f (right_mem_Icc.mpr ht.le)).2.2.1

lemma durationUMax_lt_cruise {L v₀ u_max : ℝ} (hL : 0 < L) (hv₀ : 0 < v₀) (hu : 0 < u_max) :
    durationUMax L v₀ u_max < L / v₀ := by
  set T := L / v₀; have hT : 0 < T := div_pos hL hv₀
  have hneg : (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) / (2 * u_max) < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.sqrt_pos.mpr (by positivity :
      0 < 9 * v₀ ^ 2 + 12 * L * u_max)]) (by positivity)
  have hfac := quad_uMax_factor (T := T) hL hv₀.le hu
  have hpos_val : 0 < u_max * T ^ 2 + 3 * v₀ * T - 3 * L := by
    have h1 : v₀ * T = L := mul_div_cancel₀ L hv₀.ne'; linarith [mul_pos hu (sq_pos_of_pos hT)]
  have hpos_right : 0 < u_max * (T - (-Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_max) - 3 * v₀) /
      (2 * u_max)) := mul_pos hu (by linarith)
  rw [hfac, mul_right_comm] at hpos_val; linarith [pos_of_mul_pos_right hpos_val hpos_right.le]

lemma durationVMax_le_cruise {L v₀ v_max : ℝ} (_hL : 0 < L) (hv₀ : 0 < v₀) (hv : v₀ ≤ v_max) :
    durationVMax L v₀ v_max ≤ L / v₀ := by
  rw [durationVMax_apply, div_le_div_iff₀ (by linarith) hv₀]; nlinarith

lemma cruise_le_durationVMin {L v₀ v_min : ℝ} (_hL : 0 < L) (hv_min : 0 < v_min)
    (hv : v_min ≤ v₀) : L / v₀ ≤ durationVMin L v₀ v_min := by
  rw [durationVMin_apply, div_le_div_iff₀ (lt_of_lt_of_le hv_min hv) (by linarith)]; nlinarith

lemma cruise_lt_durationUMinLower {L v₀ u_min : ℝ} (hL : 0 < L) (hv₀ : 0 < v₀) (hu : u_min < 0)
    (hdisc : 0 ≤ 9 * v₀ ^ 2 + 12 * L * u_min) : L / v₀ < durationUMinLower L v₀ u_min := by
  set T := L / v₀; have hT : 0 < T := div_pos hL hv₀; have hm : 0 < -u_min := neg_pos.mpr hu
  have hfac := quad_uMin_factor (T := T) hu hdisc
  have hpos_val : 0 < (-u_min) * T ^ 2 - 3 * v₀ * T + 3 * L := by
    have h1 : v₀ * T = L := mul_div_cancel₀ L hv₀.ne'; linarith [mul_pos hm (sq_pos_of_pos hT)]
  have hT_lt_upper : T < durationUMinUpper L v₀ u_min := by
    have hT_le : T ≤ (3 * v₀) / (4 * (-u_min)) := by
      rw [div_le_div_iff₀ hv₀ (by positivity)]; nlinarith
    have hsum : durationUMinUpper L v₀ u_min =
        (3 * v₀ + Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min)) / (2 * (-u_min)) := by
      rw [durationUMinUpper_apply]; field_simp [hu.ne, hm.ne']; ring
    have hhalf : (3 * v₀) / (4 * (-u_min)) <
        (3 * v₀ + Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min)) / (2 * (-u_min)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_nonneg (9 * v₀ ^ 2 + 12 * L * u_min), mul_pos hv₀ hm]
    linarith
  rw [hfac, mul_assoc] at hpos_val
  have hprod := pos_of_mul_pos_right hpos_val hm.le
  have hneg2 : T - durationUMinUpper L v₀ u_min < 0 := sub_neg.mpr hT_lt_upper
  by_contra hnot; push Not at hnot
  have h1 : 0 ≤ T - durationUMinLower L v₀ u_min := sub_nonneg.mpr hnot; nlinarith

/-- **Unconditional non-vacuity of the primary feasible exit-time interval.** -/
theorem cruisingExitTime_mem_Icc_primary {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    t₀ + (p_f - p₀) / v₀ ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) := by
  have hv₀ : 0 < v₀ := lt_of_lt_of_le hv_min hv₀_min
  refine ⟨?_, ?_⟩
  · rw [minFeasibleExitTime_apply, minFeasibleDuration_apply]
    linarith [max_le (durationUMax_lt_cruise hL hv₀ hu_max).le
      (durationVMax_le_cruise hL hv₀ hv₀_max)]
  · rw [maxFeasibleExitTimePrimary_apply, maxFeasibleDurationPrimary_apply]
    split_ifs with hdisc
    · linarith [cruise_le_durationVMin hL hv_min hv₀_min]
    · push Not at hdisc
      linarith [le_min (cruise_lt_durationUMinLower hL hv₀ hu_min hdisc).le
        (cruise_le_durationVMin hL hv_min hv₀_min)]

theorem feasibleExitInterval_nonempty {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    (Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
      (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min)).Nonempty :=
  ⟨_, cruisingExitTime_mem_Icc_primary hL hv_min hv₀_min hv₀_max hu_min hu_max⟩

theorem minFeasibleExitTime_le_maxFeasibleExitTimePrimary
    {t₀ p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (hL : 0 < p_f - p₀) (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) :
    minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max ≤
      maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min :=
  have hmem := cruisingExitTime_mem_Icc_primary (t₀ := t₀) hL hv_min hv₀_min hv₀_max hu_min hu_max
  hmem.1.trans hmem.2

/-- When `9 v₀² + 12 L u_min < 0`, the exact feasible exit-time set equals the primary interval. -/
theorem feasibleControlAndSpeed_iff_mem_Icc_primary_of_disc_neg
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ} (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hdisc : 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min < 0) :
    (∀ t ∈ Icc t₀ t_f,
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) := by
  rw [feasibleControlAndSpeed_iff_exact ht hL hv_min hv₀_min hv₀_max hu_min hu_max,
    minFeasibleExitTime_apply, maxFeasibleExitTimePrimary_apply, maxFeasibleDurationPrimary_apply,
    mem_Icc]
  split_ifs
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, fun h ↦ absurd h hdisc.not_ge⟩⟩

private lemma durationVMin_lt_durationUMinUpper_of_sqrt_gt {L v₀ v_min u_min : ℝ}
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hu : u_min < 0)
    (hdisc : 0 ≤ 9 * v₀ ^ 2 + 12 * L * u_min)
    (hsqrt : v₀ - 4 * v_min < Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min)) :
    durationVMin L v₀ v_min < durationUMinUpper L v₀ u_min := by
  set r := Real.sqrt (9 * v₀ ^ 2 + 12 * L * u_min)
  have hsq : r ^ 2 = 9 * v₀ ^ 2 + 12 * L * u_min := Real.sq_sqrt hdisc
  have hv₀ : 0 < v₀ := lt_of_lt_of_le hv_min hv₀_min
  have hm : 0 < -u_min := neg_pos.mpr hu
  have hT2 : durationUMinUpper L v₀ u_min = (3 * v₀ + r) / (2 * (-u_min)) := by
    rw [durationUMinUpper_apply]; change (-r - 3 * v₀) / (2 * u_min) = (3 * v₀ + r) / (2 * (-u_min))
    field_simp [hu.ne, hm.ne']; ring
  rw [durationVMin_apply, hT2, div_lt_div_iff₀ (by linarith) (by positivity)]
  have hprod : 12 * L * (-u_min) = (3 * v₀ - r) * (3 * v₀ + r) := by linarith [hsq]
  nlinarith

/-- When `v₀ - 4 v_min < √(9 v₀² + 12 L u_min)`, the secondary branch is empty and the exact
feasible set equals `[minFeasibleExitTime, maxFeasibleExitTimePrimary]`. -/
theorem feasibleControlAndSpeed_iff_mem_Icc_primary_of_sqrt_gt
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max)
    (hdisc : 0 ≤ 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min)
    (hsqrt : v₀ - 4 * v_min < Real.sqrt (9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min)) :
    (∀ t ∈ Icc t₀ t_f,
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) := by
  refine ⟨fun h ↦ ?_,
    feasibleControlAndSpeed_of_mem_Icc_primary hL hv_min hv₀_min hv₀_max hu_min hu_max⟩
  rw [feasibleControlAndSpeed_iff_exact ht hL hv_min hv₀_min hv₀_max hu_min hu_max] at h
  rcases h with ⟨hmin_le, hle_vmin, hbranch⟩
  have hlt := durationVMin_lt_durationUMinUpper_of_sqrt_gt hv_min hv₀_min hu_min hdisc hsqrt
  have hle_umin : t_f - t₀ ≤ durationUMinLower (p_f - p₀) v₀ u_min := by
    rcases hbranch hdisc with h1 | h2 <;> linarith
  rw [mem_Icc, minFeasibleExitTime_apply, maxFeasibleExitTimePrimary_apply,
    maxFeasibleDurationPrimary_apply]
  split_ifs with h_if
  · exact absurd h_if hdisc.not_gt
  · exact ⟨by linarith, by linarith [le_min hle_umin hle_vmin]⟩

/-- Whenever `v₀ ≤ 4 * v_min`, the exact feasible exit-time set equals
`[minFeasibleExitTime, maxFeasibleExitTimePrimary]`. -/
theorem feasibleControlAndSpeed_iff_mem_Icc_primary_of_le_four_mul
    {t₀ t_f p₀ p_f v₀ v_min v_max u_min u_max : ℝ}
    (ht : t₀ < t_f) (hL : 0 < p_f - p₀)
    (hv_min : 0 < v_min) (hv₀_min : v_min ≤ v₀) (hv₀_max : v₀ ≤ v_max)
    (hu_min : u_min < 0) (hu_max : 0 < u_max) (hfour : v₀ ≤ 4 * v_min) :
    (∀ t ∈ Icc t₀ t_f,
      u_min ≤ cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicControl (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ u_max ∧
        v_min ≤ cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ∧
        cubicSpeed (optimalLeaderCoeffs t₀ t_f p₀ p_f v₀) t ≤ v_max) ↔
      t_f ∈ Icc (minFeasibleExitTime t₀ (p_f - p₀) v₀ v_max u_max)
        (maxFeasibleExitTimePrimary t₀ (p_f - p₀) v₀ v_min u_min) := by
  by_cases hdisc : 9 * v₀ ^ 2 + 12 * (p_f - p₀) * u_min < 0
  · exact feasibleControlAndSpeed_iff_mem_Icc_primary_of_disc_neg ht hL hv_min hv₀_min hv₀_max
      hu_min hu_max hdisc
  · push Not at hdisc
    rcases eq_or_lt_of_le hfour with heq | hlt
    · rcases lt_or_eq_of_le hdisc with hpos | hzero
      · exact feasibleControlAndSpeed_iff_mem_Icc_primary_of_sqrt_gt ht hL hv_min hv₀_min hv₀_max
          hu_min hu_max hdisc (by linarith [Real.sqrt_pos.mpr hpos])
      · rw [feasibleControlAndSpeed_iff_exact ht hL hv_min hv₀_min hv₀_max hu_min hu_max,
          mem_Icc, minFeasibleExitTime_apply, maxFeasibleExitTimePrimary_apply,
          maxFeasibleDurationPrimary_apply]
        split_ifs with h_if
        · exact absurd h_if hdisc.not_gt
        · have heq_dv : durationUMinLower (p_f - p₀) v₀ u_min =
              durationVMin (p_f - p₀) v₀ v_min := by
            rw [durationUMinLower_apply, ← hzero, Real.sqrt_zero, durationVMin_apply, heq]
            rw [heq] at hzero
            have hL_eq : (p_f - p₀) * u_min = -(12 * v_min ^ 2) := by linarith
            have hden2 : 4 * v_min + 2 * v_min ≠ 0 := by linarith
            field_simp [hu_min.ne, hden2]; linarith
          rw [heq_dv, min_self]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, fun _ ↦ Or.inl (by linarith)⟩⟩
    · exact feasibleControlAndSpeed_iff_mem_Icc_primary_of_sqrt_gt ht hL hv_min hv₀_min hv₀_max
        hu_min hu_max hdisc (lt_of_lt_of_le (by linarith) (Real.sqrt_nonneg _))

/-! ### 4b. Verbatim Source Bounds and Section 4 Benchmark Counterexamples -/

/-- Raw lower bound from the paper taking `\min {t^f_{i,u_max}, t^f_{i,v_max}}`. -/
noncomputable def paperRawMinBound (L v₀ v_max u_max : ℝ) : ℝ :=
  min (durationUMax L v₀ u_max) (durationVMax L v₀ v_max)
lemma paperRawMinBound_def : paperRawMinBound = fun L v₀ v_max u_max ↦
    min (durationUMax L v₀ u_max) (durationVMax L v₀ v_max) := rfl
@[simp, grind =] lemma paperRawMinBound_apply (L v₀ v_max u_max : ℝ) :
    paperRawMinBound L v₀ v_max u_max =
      min (durationUMax L v₀ u_max) (durationVMax L v₀ v_max) := rfl

/-- Raw upper bound from the paper taking `\max {t^f_{i,u_min}, t^f_{i,v_min}}`. -/
noncomputable def paperRawMaxBound (L v₀ v_min u_min : ℝ) : ℝ :=
  if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
  else max (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min)
lemma paperRawMaxBound_def : paperRawMaxBound = fun L v₀ v_min u_min ↦
    if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
    else max (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min) := rfl
@[simp, grind =] lemma paperRawMaxBound_apply (L v₀ v_min u_min : ℝ) :
    paperRawMaxBound L v₀ v_min u_min =
      if 9 * v₀ ^ 2 + 12 * L * u_min < 0 then durationVMin L v₀ v_min
      else max (durationUMinLower L v₀ u_min) (durationVMin L v₀ v_min) := rfl

/-- **VISSIM benchmark counterexample to `\min` in the raw lower bound.** -/
theorem paperRawMinBound_violates_v_max_on_vissim :
    let t_f := paperRawMinBound 560 15 (1667 / 100) 3
    0 < t_f ∧ (1667 / 100 : ℝ) < cubicSpeed (optimalLeaderCoeffs 0 t_f 0 560 15) t_f := by
  intro t_f
  have hsqrt_gt : (45 : ℝ) < Real.sqrt (9 * 15 ^ 2 + 12 * 560 * 3) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt (9 * 15 ^ 2 + 12 * 560 * 3) < 150 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htu_pos : 0 < durationUMax 560 15 3 := by
    rw [durationUMax_apply, lt_div_iff₀ (by norm_num)]; linarith
  have htu_lt : durationUMax 560 15 3 < 35 / 2 := by
    have h1 : (Real.sqrt (9 * 15 ^ 2 + 12 * 560 * 3) - 3 * 15) / (2 * 3) <
        (150 - 3 * 15) / (2 * 3) := by gcongr
    rw [durationUMax_apply]; linarith [show ((150 - 3 * 15 : ℝ) / (2 * 3)) = 35 / 2 by norm_num]
  have htv_gt : (35 / 2 : ℝ) < durationVMax 560 15 (1667 / 100) := by
    rw [durationVMax_apply]; norm_num
  have htf_eq : t_f = durationUMax 560 15 3 :=
    (paperRawMinBound_apply 560 15 (1667 / 100) 3).trans (min_eq_left (htu_lt.le.trans htv_gt.le))
  have htf_pos : 0 < t_f := htf_eq ▸ htu_pos
  have htf_lt : t_f < 35 / 2 := htf_eq ▸ htu_lt
  refine ⟨htf_pos, ?_⟩
  rw [cubicSpeed_optimalLeaderCoeffs_at_exit htf_pos.ne, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **Counterexample to `\max` in the raw upper bound:** `u(0) = -247 / 75 < -3`. -/
theorem paperRawMaxBound_violates_u_min :
    0 ≤ 9 * (15 : ℝ) ^ 2 + 12 * 50 * (-3) ∧
      let t_f := paperRawMaxBound 50 15 2 (-3)
      0 < t_f ∧ cubicControl (optimalLeaderCoeffs 0 t_f 0 50 15) 0 < -3 := by
  have hdisc : 0 ≤ 9 * (15 : ℝ) ^ 2 + 12 * 50 * (-3) := by norm_num
  refine ⟨hdisc, ?_⟩
  intro t_f
  have hsqrt : Real.sqrt (9 * (15 : ℝ) ^ 2 + 12 * 50 * (-3)) = 15 := by
    have h225 : (9 * (15 : ℝ) ^ 2 + 12 * 50 * (-3)) = 15 ^ 2 := by norm_num
    rw [h225, Real.sqrt_sq (by norm_num)]
  have htu : durationUMinLower 50 15 (-3) = 5 := by rw [durationUMinLower_apply, hsqrt]; norm_num
  have htv : durationVMin 50 15 2 = 150 / 19 := by rw [durationVMin_apply]; norm_num
  have htf_eq : t_f = 150 / 19 := by
    change paperRawMaxBound 50 15 2 (-3) = 150 / 19
    rw [paperRawMaxBound_apply]; split_ifs with h_if
    · exact absurd h_if hdisc.not_gt
    · rw [htu, htv, max_eq_right (by norm_num)]
  refine ⟨by rw [htf_eq]; norm_num, ?_⟩
  rw [htf_eq, cubicControl_optimalLeaderCoeffs_at_entry (by norm_num)]; norm_num

/-- **Counterexample showing missing `t₀` offset in raw exit-time formulas.** -/
theorem paperRawMinBound_lt_entry_time_of_nonzero_t₀ :
    paperRawMinBound 560 15 (1667 / 100) 3 < 100 := by
  have hsqrt_lt : Real.sqrt (9 * 15 ^ 2 + 12 * 560 * 3) < 150 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have htu_lt : durationUMax 560 15 3 < 35 / 2 := by
    have h1 : (Real.sqrt (9 * 15 ^ 2 + 12 * 560 * 3) - 3 * 15) / (2 * 3) <
        (150 - 3 * 15) / (2 * 3) := by gcongr
    rw [durationUMax_apply]; linarith [show ((150 - 3 * 15 : ℝ) / (2 * 3)) = 35 / 2 by norm_num]
  rw [paperRawMinBound_apply]
  exact (min_le_left _ _).trans_lt (htu_lt.trans (by norm_num))

end Papers.arxiv_2111_08080
