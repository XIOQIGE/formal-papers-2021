module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPMeanAsymptotics
public import Papers.arxiv_2109_06958.TSPLowerBoundCluster

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06958.NearestNeighborDensities

/-!
# Quantitative Lower Bound on the Euclidean TSP Constant

This module proves `betaLower < tspBeta` (`0.62866 < β`) by bounding the expected 1st + 2nd
nearest-neighbor contribution (`5 / 8`) and the isolated 3-cluster bonus (`53 / (4608 * π)`).

## Main results

- `liminf_nn12Sum_ge`: asymptotic `5 / 8` nearest-neighbor lower bound.
- `integral_pow_four_mul_exp_Ioi`: Gaussian fourth-moment identity `3 / (8 * π² * α⁵)`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section BaseExpectationBound

/-- `∫ t in Ioi 0, exp (-π t²) = 1 / 2`. -/
theorem integral_exp_neg_pi_sq_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) = 1 / 2 := by
  have h := integral_gaussian_Ioi Real.pi
  rw [div_self Real.pi_pos.ne', Real.sqrt_one] at h
  exact h

/-- `∫ t in Ioi 0, t ^ 2 * exp (-π t²) = 1 / (4 * π)`. -/
private theorem integral_sq_mul_exp_neg_pi_sq_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-Real.pi * t ^ 2) = 1 / (4 * Real.pi) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(s / (2 * Real.pi)) * Real.exp (-Real.pi * s ^ 2))
      ((t ^ 2 - 1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s / (2 * Real.pi))) (-(1 / (2 * Real.pi))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
        simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
      exact ha.neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.pi * s ^ 2))
        (Real.exp (-Real.pi * t ^ 2) * (-2 * Real.pi * t)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ -Real.pi * s ^ 2) (-2 * Real.pi * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (-Real.pi) using 1; ring
      exact hs.exp
    convert h1.mul h2 using 1
    field_simp [Real.pi_pos.ne']
    ring
  have hlim : Tendsto (fun s : ℝ ↦ -(s / (2 * Real.pi)) * Real.exp (-Real.pi * s ^ 2))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ ↦ s * Real.exp (-Real.pi * s ^ 2)) atTop (𝓝 0) := by
      have hdom : ∀ᶠ s : ℝ in atTop,
          ‖s * Real.exp (-Real.pi * s ^ 2)‖ ≤ 1 / (Real.pi * s) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hs) (le_of_lt (Real.exp_pos _)))]
        have hexp_ge : Real.pi * s ^ 2 ≤ Real.exp (Real.pi * s ^ 2) := by
          linarith [Real.add_one_le_exp (Real.pi * s ^ 2)]
        have hpos_e : 0 < Real.exp (Real.pi * s ^ 2) := Real.exp_pos _
        rw [show -Real.pi * s ^ 2 = -(Real.pi * s ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ hpos_e (mul_pos Real.pi_pos hs)]
        nlinarith
      refine squeeze_zero_norm' hdom ?_
      have : Tendsto (fun s : ℝ ↦ (Real.pi * s)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
      simpa [one_div] using this
    have hmul := hexp.const_mul (-(1 / (2 * Real.pi)))
    simp only [mul_zero] at hmul
    refine hmul.congr fun s ↦ by ring
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
  have hint_sq : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2))
      (Set.Ioi 0) volume :=
    ((integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (by norm_num : (-1 : ℝ) < (2 : ℕ))).integrableOn
      (s := Set.Ioi 0)).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2 - 1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2))
      (Set.Ioi 0) volume := by
    have hEq : (fun t : ℝ ↦ (t ^ 2 - 1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2)) =
        fun t ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2) -
          (1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2) := by ext t; ring
    rw [hEq]
    exact hint_sq.sub (hint_g.const_mul _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint_diff hlim
  simp only [zero_div, neg_zero, zero_mul, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 - 1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2) =
      (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-Real.pi * t ^ 2)) -
        (1 / (2 * Real.pi)) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2) := by
    have hEq : (fun t : ℝ ↦ (t ^ 2 - 1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2)) =
        fun t ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2) -
          (1 / (2 * Real.pi)) * Real.exp (-Real.pi * t ^ 2) := by ext t; ring
    rw [hEq, integral_sub hint_sq (hint_g.const_mul _), integral_const_mul]
  rw [hsplit, integral_exp_neg_pi_sq_Ioi] at hftc
  have : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-Real.pi * t ^ 2) =
      (1 / (2 * Real.pi)) * (1 / 2) := by linarith
  rw [this]; ring

/-- `∫ t in Ioi 0, t ^ 4 * exp (-π * α ^ 2 * t ^ 2) = 3 / (8 * π ^ 2 * α ^ 5)` for `α > 0`. -/
theorem integral_pow_four_mul_exp_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-Real.pi * α ^ 2 * t ^ 2) =
      3 / (8 * Real.pi ^ 2 * α ^ 5) := by
  set c : ℝ := Real.pi * α ^ 2
  have hc : 0 < c := by positivity
  have hg : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) = 1 / (2 * α) := by
    have h := integral_gaussian_Ioi c
    have hdiv : Real.pi / c = (α⁻¹) ^ 2 := by
      dsimp only [c]; field_simp [Real.pi_pos.ne', hα.ne']
    rw [hdiv, Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hα))] at h
    rw [h]; field_simp [hα.ne']
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ -(s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)) * Real.exp (-c * s ^ 2))
      ((t ^ 4 - 3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)))
        (-(3 * t ^ 2 / (2 * c) + 3 / (4 * c ^ 2))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s ^ 3 / (2 * c)) (3 * t ^ 2 / (2 * c)) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (2 * c)
      have hb : HasDerivAt (fun s : ℝ ↦ 3 * s / (4 * c ^ 2)) (3 / (4 * c ^ 2)) t := by
        have hb0 : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) * s) (3 * 1) t := (hasDerivAt_id t).const_mul 3
        simpa using hb0.div_const (4 * c ^ 2)
      exact (ha.add hb).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s ^ 2))
        (Real.exp (-c * t ^ 2) * (-2 * c * t)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-2 * c * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (-c) using 1; ring
      exact hs.exp
    convert h1.mul h2 using 1
    field_simp [hc.ne']
    ring
  have hlim : Tendsto
      (fun s : ℝ ↦ -(s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)) * Real.exp (-c * s ^ 2))
      atTop (𝓝 0) := by
    have hdom : ∀ᶠ s : ℝ in atTop,
        ‖-(s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)) * Real.exp (-c * s ^ 2)‖ ≤
          (1 / c ^ 3 + 3 / (2 * c ^ 4)) / s := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
        show -c * s ^ 2 = -(c * s ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      have hexp2 : (c * s ^ 2) ^ 2 / 2 ≤ Real.exp (c * s ^ 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * s ^ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith [show 0 ≤ c * s ^ 2 by positivity]
      have hpos_e : 0 < Real.exp (c * s ^ 2) := Real.exp_pos _
      rw [div_le_div_iff₀ hpos_e hs0]
      have hs2 : s ^ 2 ≤ s ^ 4 := by
        have h1s : 1 ≤ s ^ 2 := by nlinarith
        nlinarith [sq_nonneg s]
      have hkey : (s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)) * s ≤
          (1 / c ^ 3 + 3 / (2 * c ^ 4)) * ((c * s ^ 2) ^ 2 / 2) := by
        have h1 : (1 / c ^ 3 + 3 / (2 * c ^ 4)) * ((c * s ^ 2) ^ 2 / 2) =
            s ^ 4 / (2 * c) + 3 * s ^ 4 / (4 * c ^ 2) := by field_simp [hc.ne']; ring
        have h2 : (s ^ 3 / (2 * c) + 3 * s / (4 * c ^ 2)) * s =
            s ^ 4 / (2 * c) + 3 * s ^ 2 / (4 * c ^ 2) := by ring
        rw [h1, h2]
        have h3 : 3 * s ^ 2 / (4 * c ^ 2) ≤ 3 * s ^ 4 / (4 * c ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      exact hkey.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))
    refine squeeze_zero_norm' hdom ?_
    have h0 := tendsto_inv_atTop_zero.const_mul (1 / c ^ 3 + 3 / (2 * c ^ 4))
    rw [mul_zero] at h0
    exact h0.congr fun s ↦ by ring
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hint_4 : IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-c * t ^ 2)) (Set.Ioi 0) volume :=
    ((integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < (4 : ℕ))).integrableOn
      (s := Set.Ioi 0)).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (t ^ 4 - 3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2))
      (Set.Ioi 0) volume := by
    have hEq : (fun t : ℝ ↦ (t ^ 4 - 3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2)) =
        fun t ↦ t ^ 4 * Real.exp (-c * t ^ 2) - (3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2) := by
      ext t; ring
    rw [hEq]
    exact hint_4.sub (hint_g.const_mul _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint_diff hlim
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, mul_zero, add_zero, neg_zero,
    zero_mul, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (t ^ 4 - 3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2) =
      (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-c * t ^ 2)) -
        (3 / (4 * c ^ 2)) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) := by
    have hEq : (fun t : ℝ ↦ (t ^ 4 - 3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2)) =
        fun t ↦ t ^ 4 * Real.exp (-c * t ^ 2) - (3 / (4 * c ^ 2)) * Real.exp (-c * t ^ 2) := by
      ext t; ring
    rw [hEq, integral_sub hint_4 (hint_g.const_mul _), integral_const_mul]
  rw [hsplit, hg] at hftc
  have hval : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-c * t ^ 2) =
      (3 / (4 * c ^ 2)) * (1 / (2 * α)) := by linarith
  have hceq : ∀ t : ℝ, -Real.pi * α ^ 2 * t ^ 2 = -c * t ^ 2 := fun t ↦ by dsimp only [c]; ring
  simp_rw [hceq]
  rw [hval]
  dsimp only [c]
  field_simp [Real.pi_pos.ne', hα.ne']
  ring

/-- Layer-cake lower bound for any nonnegative real `a` and cutoff `M ≥ 0`:
`∫ r in Ioc 0 M, (if r ≤ a then 1 else 0) = min a M ≤ a`. -/
private theorem setIntegral_indicator_le_self {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) :
    ∫ r in Set.Ioc (0 : ℝ) M, (if r ≤ a then (1 : ℝ) else 0) ≤ a := by
  have hEq : Set.Ioc (0 : ℝ) M ∩ Set.Iic a = Set.Ioc (0 : ℝ) (min a M) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]; tauto
  have hind : (fun r : ℝ ↦ if r ≤ a then (1 : ℝ) else 0) =
      (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; simp [Set.indicator]
  rw [hind, setIntegral_indicator measurableSet_Iic, hEq, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le (le_min ha hM), sub_zero]
  exact min_le_left a M

/-- Expected 1st + 2nd nearest-neighbor sum per point, normalized by `√n`, is asymptotically at
least `5 / 4` (giving `(1/2) * 5/4 = 5/8` in the tour lower bound). -/
theorem liminf_nn12Sum_ge :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (5 / 8 : ℝ) - ε ≤
        (1 / 2 : ℝ) * (∫ x : Fin n → Plane, (∑ i : Fin n, nn12Sum x i)
          ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) / Real.sqrt (n : ℝ) := by
  intro ε hε
  let ν := uniformMeasure unitSquare
  have hprobν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  -- Pick `R > 0` large enough that `(1/2) * ∫_0^R (2 + π t²) exp(-π t²) dt > 5/8 - ε/2`.
  have hint_full : IntegrableOn (fun t : ℝ ↦ (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2))
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)) (Set.Ioi 0) volume :=
      (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2))
        (Set.Ioi 0) volume :=
      ((integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos
        (by norm_num : (-1 : ℝ) < (2 : ℕ))).integrableOn (s := Set.Ioi 0)).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi
    have hEq : (fun t : ℝ ↦ (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2)) =
        fun t ↦ 2 * Real.exp (-Real.pi * t ^ 2) +
          Real.pi * (t ^ 2 * Real.exp (-Real.pi * t ^ 2)) := by ext t; ring
    rw [hEq]
    exact (h1.const_mul 2).add (h2.const_mul Real.pi)
  have hfull_val : ∫ t in Set.Ioi (0 : ℝ), (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2) =
      5 / 4 := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)) (Set.Ioi 0) volume :=
      (integrable_exp_neg_mul_sq Real.pi_pos).integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2))
        (Set.Ioi 0) volume :=
      ((integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos
        (by norm_num : (-1 : ℝ) < (2 : ℕ))).integrableOn (s := Set.Ioi 0)).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi
    have hEq : (fun t : ℝ ↦ (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2)) =
        fun t ↦ 2 * Real.exp (-Real.pi * t ^ 2) +
          Real.pi * (t ^ 2 * Real.exp (-Real.pi * t ^ 2)) := by ext t; ring
    rw [hEq, integral_add (h1.const_mul 2) (h2.const_mul Real.pi), integral_const_mul,
      integral_const_mul, integral_exp_neg_pi_sq_Ioi, integral_sq_mul_exp_neg_pi_sq_Ioi]
    field_simp [Real.pi_pos.ne']; ring
  have htend_R := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_full tendsto_id
  rw [hfull_val] at htend_R
  obtain ⟨R, hR_pos, hR_close⟩ : ∃ R : ℝ, 0 < R ∧
      (5 / 4 : ℝ) - ε <
        ∫ t in Set.Ioc (0 : ℝ) R, (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2) := by
    have hmem := (Metric.tendsto_atTop.mp htend_R) ε hε
    obtain ⟨R₀, hR₀⟩ := hmem
    have hmax_pos : (0 : ℝ) < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    refine ⟨max R₀ 1, hmax_pos, ?_⟩
    have h1 := hR₀ (max R₀ 1) (le_max_left _ _)
    dsimp only [id] at h1
    rw [Real.dist_eq, intervalIntegral.integral_of_le (le_of_lt hmax_pos)] at h1
    linarith [(abs_lt.mp h1).1]
  -- Define the finite-`n` lower-bound integrand on `(0, R]` and show it converges by DCT.
  let g : ℕ → ℝ → ℝ := fun n t ↦
    (1 - 2 * R / Real.sqrt (n : ℝ)) ^ 2 *
      (2 * (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 1) +
        ((n - 1 : ℕ) : ℝ) * (Real.pi * t ^ 2 / (n : ℝ)) *
          (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 2))
  have hg_lim : Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) R, g n t) atTop
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) R, (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2))) := by
    have hN0 : ∃ N0 : ℕ, 4 ≤ N0 ∧ Real.pi * R ^ 2 < (N0 : ℝ) ∧ 2 * R < Real.sqrt (N0 : ℝ) := by
      obtain ⟨N0, hN0⟩ := exists_nat_gt (max 4 (max (Real.pi * R ^ 2) (4 * R ^ 2)))
      refine ⟨N0, ?_, ?_, ?_⟩
      · have : (4 : ℝ) < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
        exact_mod_cast le_of_lt this
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
      · have hsq : 4 * R ^ 2 < (N0 : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    obtain ⟨N0, hN0_4, hN0_pi, hN0_sq⟩ := hN0
    -- Shift index by `N0` so every `n` satisfies `Real.pi * t ^ 2 < n`.
    rw [← tendsto_add_atTop_iff_nat N0]
    refine tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ (2 + Real.pi * R ^ 2 : ℝ)) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ?_ ?_
    · intro k
      exact (by fun_prop : Continuous (g (k + N0))).aestronglyMeasurable
    · intro k
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have hn_ge : (N0 : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N0 k
      have hn_pos : (0 : ℝ) < ((k + N0 : ℕ) : ℝ) := by linarith [show (0 : ℝ) < N0 by positivity]
      have hsq_ge : Real.sqrt (N0 : ℝ) ≤ Real.sqrt ((k + N0 : ℕ) : ℝ) := Real.sqrt_le_sqrt hn_ge
      have hsub1_le : 0 ≤ 1 - 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (Real.sqrt_pos.mpr hn_pos)]; linarith
      have hsub1_le1 : 1 - 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ) ≤ 1 := by
        have : 0 ≤ 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ) := by positivity
        linarith
      have ht_sq : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
      have hu_nn : 0 ≤ Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) := by positivity
      have hu_lt1 : Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
      have h1u_nn : 0 ≤ 1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) := by linarith
      have h1u_le1 : 1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ) ≤ 1 := by linarith
      have hp1 : (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - 1) ≤ 1 :=
        pow_le_one₀ h1u_nn h1u_le1
      have hp2 : (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - 2) ≤ 1 :=
        pow_le_one₀ h1u_nn h1u_le1
      have hcoeff : (((k + N0 - 1 : ℕ) : ℝ)) * (Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ≤
          Real.pi * R ^ 2 := by
        have hle1 : ((k + N0 - 1 : ℕ) : ℝ) ≤ ((k + N0 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        calc (((k + N0 - 1 : ℕ) : ℝ)) * (Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ))
            = (((k + N0 - 1 : ℕ) : ℝ) / ((k + N0 : ℕ) : ℝ)) * (Real.pi * t ^ 2) := by ring
          _ ≤ 1 * (Real.pi * R ^ 2) := mul_le_mul ((div_le_one hn_pos).mpr hle1)
              (by nlinarith [Real.pi_pos]) (by positivity) zero_le_one
          _ = Real.pi * R ^ 2 := one_mul _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg
        (mul_nonneg zero_le_two (pow_nonneg h1u_nn _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu_nn) (pow_nonneg h1u_nn _))))]
      have hsq_le1 : (1 - 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ)) ^ 2 ≤ 1 := by nlinarith
      calc g (k + N0) t
          ≤ 1 * (2 * 1 + Real.pi * R ^ 2 * 1) := by
            dsimp only [g]
            exact mul_le_mul hsq_le1 (add_le_add (by linarith)
              (mul_le_mul hcoeff hp2 (pow_nonneg h1u_nn _) (by positivity)))
              (add_nonneg (mul_nonneg zero_le_two (pow_nonneg h1u_nn _))
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu_nn) (pow_nonneg h1u_nn _)))
              zero_le_one
        _ = 2 + Real.pi * R ^ 2 := by ring
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have hsq_lim : Tendsto (fun k : ℕ ↦ (1 - 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ 2 * R / Real.sqrt ((k + N0 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hs : Tendsto (fun k : ℕ ↦ Real.sqrt ((k + N0 : ℕ) : ℝ)) atTop atTop :=
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
              (tendsto_add_atTop_nat N0)
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (2 * R)
        have h1 : Tendsto (fun k : ℕ ↦ 1 - 2 * R / Real.sqrt ((k +
          N0 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hinv
        simpa using h1.pow 2
      have hexp_lim : ∀ c : ℕ, Tendsto
          (fun k : ℕ ↦ (1 - Real.pi * t ^ 2 / ((k + N0 : ℕ) : ℝ)) ^ (k + N0 - c))
          atTop (𝓝 (Real.exp (-Real.pi * t ^ 2))) := fun c ↦ by
        have h := (tendsto_add_atTop_iff_nat N0).mpr
          (tendsto_one_sub_div_pow_sub (Real.pi * t ^ 2) c)
        simpa [neg_mul] using h
      have hrat : Tendsto (fun k : ℕ ↦ ((k + N0 - 1 : ℕ) : ℝ) / ((k + N0 : ℕ) : ℝ))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun m : ℕ ↦ 1 - 1 / (m : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h1 : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
          refine h0.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          rw [Nat.cast_sub hm, Nat.cast_one, sub_div, div_self hm0]
        exact (tendsto_add_atTop_iff_nat N0).mpr h1
      have hcomb := hsq_lim.mul
        (((hexp_lim 1).const_mul 2).add
          (((hrat.mul_const (Real.pi * t ^ 2)).mul (hexp_lim 2))))
      have heq_lim : 1 * (2 * Real.exp (-Real.pi * t ^ 2) +
          1 * (Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2)) =
          (2 + Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2) := by ring
      rw [heq_lim] at hcomb
      exact hcomb.congr fun k ↦ by dsimp only [g]; ring
  -- Wait: simplify the last line directly with `simpa`.
  -- Now compare `(1/2) * E[∑ nn12Sum] / √n` to `(1/2) * ∫_0^R g n t dt` for large `n`.
  have hg_ev : ∀ᶠ n : ℕ in atTop,
      (5 / 4 : ℝ) - 2 * ε ≤ ∫ t in Set.Ioc (0 : ℝ) R, g n t := by
    have hgap : 0 < (∫ t in Set.Ioc (0 : ℝ) R, (2 +
      Real.pi * t ^ 2) * Real.exp (-Real.pi * t ^ 2)) -
        ((5 / 4 : ℝ) - 2 * ε) := by linarith
    have hmem := (Metric.tendsto_atTop.mp hg_lim) _ hgap
    obtain ⟨N, hN⟩ := hmem
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have h1 := hN n hn
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]⟩
  have hn_large : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 2 * R < Real.sqrt (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (4 * R ^ 2))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_r : max 4 (4 * R ^ 2) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    refine ⟨by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_r), ?_⟩
    have hsq : 4 * R ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_r
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  filter_upwards [hg_ev, hn_large] with n hgn ⟨hn4, hRsq⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let h0 : Fin n := ⟨0, by omega⟩
  -- Symmetry across `i : Fin n`: `∫ ∑ i, nn12Sum x i = n * ∫ nn12Sum x 0`.
  have hnn_int : ∀ i : Fin n, Integrable (fun x : Fin n → Plane ↦ nn12Sum x i)
      (Measure.pi (fun _ : Fin n ↦ ν)) := fun i ↦ by
    have hae : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ ν), ∀ k, x k ∈ unitSquare := by
      refine ae_all_iff.mpr fun k ↦ ?_
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) k
      have h1 : ∀ᵐ p : Plane ∂ν, p ∈ unitSquare := by
        rw [ae_iff]; change ν unitSquareᶜ = 0
        dsimp only [ν]
        rw [uniformMeasure_unitSquare, Measure.restrict_apply measurableSet_unitSquare.compl]; simp
      exact hmp.quasiMeasurePreserving.ae h1
    refine Integrable.of_bound (continuous_nn12Sum i).aestronglyMeasurable 4 ?_
    filter_upwards [hae] with x hx
    have hnn_nn : 0 ≤ nn12Sum x i := by
      have h1 := nn1Dist_nonneg x i
      have h2 := nn2Dist_nonneg (by omega) x i
      rw [nn2Dist_eq] at h2; linarith
    have hc : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    have hle := nn12Sum_le x (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab
    have hda : dist (x i) (x a) ≤ 2 := by
      have h1 := dist_plane_le_l1 (x i) (x a)
      have hi := mem_unitSquare_iff.mp (hx i)
      have ha' := mem_unitSquare_iff.mp (hx a)
      have h0' : |(x i).ofLp 0 - (x a).ofLp 0| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hi.1.1, ha'.1.2], by linarith [hi.1.2, ha'.1.1]⟩
      have h1' : |(x i).ofLp 1 - (x a).ofLp 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hi.2.1, ha'.2.2], by linarith [hi.2.2, ha'.2.1]⟩
      linarith
    have hdb : dist (x i) (x b) ≤ 2 := by
      have h1 := dist_plane_le_l1 (x i) (x b)
      have hi := mem_unitSquare_iff.mp (hx i)
      have hb' := mem_unitSquare_iff.mp (hx b)
      have h0' : |(x i).ofLp 0 - (x b).ofLp 0| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hi.1.1, hb'.1.2], by linarith [hi.1.2, hb'.1.1]⟩
      have h1' : |(x i).ofLp 1 - (x b).ofLp 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hi.2.1, hb'.2.2], by linarith [hi.2.2, hb'.2.1]⟩
      linarith
    rw [Real.norm_of_nonneg hnn_nn]; linarith
  have hsymm : ∀ i : Fin n,
      ∫ x : Fin n → Plane, nn12Sum x i ∂Measure.pi (fun _ : Fin n ↦ ν) =
        ∫ x : Fin n → Plane, nn12Sum x h0 ∂Measure.pi (fun _ : Fin n ↦ ν) := fun i ↦ by
    let e : Equiv.Perm (Fin n) := Equiv.swap i h0
    let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Plane) e.symm
    have hmp : MeasurePreserving φ (Measure.pi (fun _ : Fin n ↦ ν))
        (Measure.pi (fun _ : Fin n ↦ ν)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) e.symm
    rw [← hmp.integral_comp' (g := fun x ↦ nn12Sum x h0)]
    congr 1; ext x
    have hφ_eq : φ x = x ∘ e := by
      ext k; simp [φ, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rw [hφ_eq]
    have heq : nn12Sum (x ∘ e) h0 = nn12Sum x i := by
      have h0_eq : e h0 = i := by simp [e]
      have hne1 : ((Finset.univ.erase i).offDiag).Nonempty := by
        have hc : 1 < (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
        exact ⟨(a, b), by simp [ha, hb, hab]⟩
      have hne2 : ((Finset.univ.erase h0).offDiag).Nonempty := by
        have hc : 1 < (Finset.univ.erase h0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ h0), Finset.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
        exact ⟨(a, b), by simp [ha, hb, hab]⟩
      rw [nn12Sum_eq, nn12Sum_eq]
      simp only [hne2, hne1, ↓reduceDIte]
      congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.comp_apply, h0_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
        exact ⟨(e a, e b), ⟨fun h ↦ ha (e.injective (h.trans h0_eq.symm)),
          fun h ↦ hb (e.injective (h.trans h0_eq.symm)), fun h ↦ hab (e.injective h)⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
        refine ⟨(e.symm a, e.symm b), ⟨fun h ↦ ha (by rw [← h0_eq, ← h]; simp),
          fun h ↦ hb (by rw [← h0_eq, ← h]; simp), fun h ↦ hab (e.symm.injective h)⟩, by simp⟩
    exact heq.symm
  have hsum_int : (∫ x : Fin n → Plane, (∑ i : Fin n, nn12Sum x i)
        ∂Measure.pi (fun _ : Fin n ↦ ν)) =
      (n : ℝ) * ∫ x : Fin n → Plane, nn12Sum x h0 ∂Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hnn_int i]
    simp_rw [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Lower bound `√n * E[nn12Sum x h0] ≥ ∫ t in Ioc 0 R, g n t` via Fubini on `(0, R]`.
  have h0_lower : ∫ t in Set.Ioc (0 : ℝ) R, g n t ≤
      Real.sqrt (n : ℝ) * ∫ x : Fin n → Plane, nn12Sum x h0 ∂Measure.pi (fun _ : Fin n ↦ ν) := by
    let μ := Measure.pi (fun _ : Fin n ↦ ν)
    have hpt : ∀ x : Fin n → Plane,
        ∫ t in Set.Ioc (0 : ℝ) R,
          ((if t / Real.sqrt (n : ℝ) ≤ nn1Dist x h0 then (1 : ℝ) else 0) +
           (if t / Real.sqrt (n : ℝ) ≤ nn2Dist x h0 then (1 : ℝ) else 0)) ≤
          Real.sqrt (n : ℝ) * nn12Sum x h0 := by
      intro x
      have hsub1 : ∫ t in Set.Ioc (0 : ℝ) R,
          (if t / Real.sqrt (n : ℝ) ≤ nn1Dist x h0 then (1 : ℝ) else 0) ≤
          Real.sqrt (n : ℝ) * nn1Dist x h0 := by
        have hiff : ∀ t : ℝ, (t / Real.sqrt (n : ℝ) ≤ nn1Dist x h0) ↔
            t ≤ Real.sqrt (n : ℝ) * nn1Dist x h0 := fun t ↦ by
          rw [div_le_iff₀ hsq_pos, mul_comm]
        simp_rw [hiff]
        exact setIntegral_indicator_le_self (mul_nonneg (le_of_lt hsq_pos) (nn1Dist_nonneg x h0))
          (le_of_lt hR_pos)
      have hsub2 : ∫ t in Set.Ioc (0 : ℝ) R,
          (if t / Real.sqrt (n : ℝ) ≤ nn2Dist x h0 then (1 : ℝ) else 0) ≤
          Real.sqrt (n : ℝ) * nn2Dist x h0 := by
        have hiff : ∀ t : ℝ, (t / Real.sqrt (n : ℝ) ≤ nn2Dist x h0) ↔
            t ≤ Real.sqrt (n : ℝ) * nn2Dist x h0 := fun t ↦ by
          rw [div_le_iff₀ hsq_pos, mul_comm]
        simp_rw [hiff]
        exact setIntegral_indicator_le_self
          (mul_nonneg (le_of_lt hsq_pos) (nn2Dist_nonneg (by omega) x h0)) (le_of_lt hR_pos)
      have hint1 : IntegrableOn
          (fun t : ℝ ↦ if t / Real.sqrt (n : ℝ) ≤ nn1Dist x h0 then (1 : ℝ) else 0)
          (Set.Ioc 0 R) volume := by
        refine Integrable.of_bound ?_ 1
          (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> norm_num)
        exact (Measurable.ite (measurableSet_le (measurable_id.div_const _) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
      have hint2 : IntegrableOn
          (fun t : ℝ ↦ if t / Real.sqrt (n : ℝ) ≤ nn2Dist x h0 then (1 : ℝ) else 0)
          (Set.Ioc 0 R) volume := by
        refine Integrable.of_bound ?_ 1
          (Filter.Eventually.of_forall fun t ↦ by split_ifs <;> norm_num)
        exact (Measurable.ite (measurableSet_le (measurable_id.div_const _) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable
      rw [integral_add hint1 hint2]
      have hsum : nn1Dist x h0 + nn2Dist x h0 = nn12Sum x h0 := nn1Dist_add_nn2Dist x h0
      linarith [show Real.sqrt (n : ℝ) * nn1Dist x h0 + Real.sqrt (n : ℝ) * nn2Dist x h0 =
        Real.sqrt (n : ℝ) * nn12Sum x h0 by rw [← mul_add, hsum]]
    -- Apply Fubini (`integral_integral_swap`) on `μ` × `volume.restrict (Ioc 0 R)`.
    let F : (Fin n → Plane) → ℝ → ℝ := fun x t ↦
      (if t / Real.sqrt (n : ℝ) ≤ nn1Dist x h0 then (1 : ℝ) else 0) +
      (if t / Real.sqrt (n : ℝ) ≤ nn2Dist x h0 then (1 : ℝ) else 0)
    have hF_meas : Measurable (Function.uncurry F) := by
      have hm1 : Measurable (fun p : (Fin n → Plane) × ℝ ↦ p.2 / Real.sqrt (n : ℝ)) :=
        measurable_snd.div_const _
      have h1 : Measurable (fun p : (Fin n → Plane) × ℝ ↦
          if p.2 / Real.sqrt (n : ℝ) ≤ nn1Dist p.1 h0 then (1 : ℝ) else 0) :=
        Measurable.ite
          (measurableSet_le hm1 ((continuous_nn1Dist h0).measurable.comp measurable_fst))
          measurable_const measurable_const
      have h2 : Measurable (fun p : (Fin n → Plane) × ℝ ↦
          if p.2 / Real.sqrt (n : ℝ) ≤ nn2Dist p.1 h0 then (1 : ℝ) else 0) :=
        Measurable.ite
          (measurableSet_le hm1 ((continuous_nn2Dist h0).measurable.comp measurable_fst))
          measurable_const measurable_const
      exact h1.add h2
    have hF_int : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) R)))
      := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, F]; split_ifs <;> norm_num
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hstep1 : ∫ t in Set.Ioc (0 : ℝ) R, (∫ x, F x t ∂μ) ≤
        Real.sqrt (n : ℝ) * ∫ x, nn12Sum x h0 ∂μ := by
      rw [← hswap, ← integral_const_mul]
      exact integral_mono hF_int.integral_prod_left ((hnn_int h0).const_mul _) hpt
    -- For each `t ∈ (0, R]`, bound `∫ x, F x t ∂μ ≥ g n t`.
    have hper_t : ∀ t ∈ Set.Ioc (0 : ℝ) R, g n t ≤ ∫ x, F x t ∂μ := by
      intro t ht
      set r := t / Real.sqrt (n : ℝ)
      have hr_pos : 0 < r := div_pos ht.1 hsq_pos
      have hd_le : r ≤ R / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right ht.2 (le_of_lt hsq_pos)
      have h2d : 2 * (R / Real.sqrt (n : ℝ)) ≤ 1 := by
        rw [show 2 * (R / Real.sqrt (n : ℝ)) = 2 * R / Real.sqrt (n : ℝ) by ring,
          div_le_one hsq_pos]; exact le_of_lt hRsq
      -- Split `x : Fin n → Plane` into `x h0` and `y : {j : Fin n // j ≠ h0} → Plane`.
      let S1 : Set (Fin n → Plane) := { x | r ≤ nn1Dist x h0 }
      let S2 : Set (Fin n → Plane) := { x | r ≤ nn2Dist x h0 }
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_le measurable_const (continuous_nn1Dist h0).measurable
      have hS2_meas : MeasurableSet S2 :=
        measurableSet_le measurable_const (continuous_nn2Dist h0).measurable
      have hF_eq_prob : ∫ x, F x t ∂μ = μ.real S1 + μ.real S2 := by
        have h1 : (fun x ↦ if r ≤ nn1Dist x h0 then (1 : ℝ) else 0) =
            S1.indicator (1 : (Fin n → Plane) → ℝ) := by ext x; simp [S1, Set.indicator]
        have h2 : (fun x ↦ if r ≤ nn2Dist x h0 then (1 : ℝ) else 0) =
            S2.indicator (1 : (Fin n → Plane) → ℝ) := by ext x; simp [S2, Set.indicator]
        dsimp only [F]
        rw [integral_add
          (by rw [h1]; exact (integrable_const (1 : ℝ)).indicator hS1_meas)
          (by rw [h2]; exact (integrable_const (1 : ℝ)).indicator hS2_meas),
          h1, h2, integral_indicator_one hS1_meas, integral_indicator_one hS2_meas]
      rw [hF_eq_prob]
      -- Define concrete events `E0` (no `j ≠ h0` in `closedBall (x h0) r`) and
      -- `E1 j` (`x j ∈ closedBall (x h0) r` and all `k ∉ {h0, j}` outside).
      let D := innerSquare (R / Real.sqrt (n : ℝ))
      let E0 : Set (Fin n → Plane) :=
        { x | x h0 ∈ D ∧ ∀ j, j ≠ h0 → x j ∉ Metric.closedBall (x h0) r }
      let E1 : Fin n → Set (Fin n → Plane) := fun j ↦
        { x | x h0 ∈ D ∧ x j ∈ Metric.closedBall (x h0) r ∧
          ∀ k, k ≠ h0 → k ≠ j → x k ∉ Metric.closedBall (x h0) r }
      have hE0_sub1 : E0 ⊆ S1 := fun x hx ↦ by
        have hne : (Finset.univ \ ({h0} : Finset (Fin n))).Nonempty :=
          ⟨⟨1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h0, Fin.ext_iff]⟩⟩
        change r ≤ nn1Dist x h0
        rw [nn1Dist_eq]
        exact (le_minDistExcl_iff x h0 hne r).mpr fun m hm ↦ by
          have hm0 : m ≠ h0 := by simpa using hm
          have := hx.2 m hm0
          rw [Metric.mem_closedBall, dist_comm, not_le] at this
          exact le_of_lt this
      have hE0_sub2 : E0 ⊆ S2 := fun x hx ↦
        le_trans (hE0_sub1 hx) (nn1Dist_le_nn2Dist (by omega) x h0)
      have hE1_sub2 : ∀ j ∈ Finset.univ.erase h0, E1 j ⊆ S2 := fun j hj x hx ↦ by
        refine le_nn2Dist_of_card_le_one (by omega) x h0 ?_
        have hsub : (Finset.univ.erase h0).filter (fun k ↦ dist (x h0) (x k) < r) ⊆ {j} := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
          by_contra hkj
          have := hx.2.2 k hk.1 (Finset.mem_singleton.not.mp hkj)
          rw [Metric.mem_closedBall, dist_comm, not_le] at this
          linarith
        exact (Finset.card_le_card hsub).trans (by simp)
      -- Split `μ` as `ν.prod (Measure.pi (fun _ : {k : Fin n // k ≠ h0} ↦ ν))`.
      let ιS := {k : Fin n // k ≠ h0}
      let eSplit : (Fin n → Plane) ≃ᵐ Plane × (ιS → Plane) :=
        { toFun := fun x ↦ (x h0, fun m ↦ x m.val)
          invFun := fun q m ↦ if hm : m = h0 then q.1 else q.2 ⟨m, hm⟩
          left_inv := fun x ↦ by
            ext m; dsimp only; split_ifs with hm
            · rw [hm]
            · rfl
          right_inv := fun ⟨p, y⟩ ↦
            Prod.ext (by simp) (funext fun m ↦ by simp [m.2])
          measurable_toFun :=
            (measurable_pi_apply h0).prodMk
              (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.val)
          measurable_invFun := by
            refine measurable_pi_iff.mpr fun m ↦ ?_
            simp only [Equiv.coe_fn_symm_mk]
            split_ifs
            · exact measurable_fst
            · exact (measurable_pi_apply _).comp measurable_snd }
      have hmp_split_symm : MeasurePreserving eSplit.symm
          (ν.prod (Measure.pi (fun _ : ιS ↦ ν))) μ := by
        refine ⟨eSplit.symm.measurable, ?_⟩
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        rw [Measure.map_apply eSplit.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre : eSplit.symm ⁻¹' (Set.univ.pi s) =
            s h0 ×ˢ (Set.univ.pi fun m : ιS ↦ s m.val) := by
          ext ⟨p, y⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
            eSplit, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
          constructor
          · intro h
            exact ⟨by simpa using h h0, fun m ↦ by simpa [m.2] using h m.val⟩
          · rintro ⟨hp, hy⟩ m
            split_ifs with hm
            · rwa [hm]
            · exact hy ⟨m, hm⟩
        rw [hpre, Measure.prod_prod, Measure.pi_pi]
        have hprod_S : ∏ m : ιS, ν (s m.val) = ∏ m ∈ Finset.univ.erase h0, ν (s m) :=
          (Finset.prod_subtype (Finset.univ.erase h0) (fun m ↦ by simp) (fun m ↦ ν (s m))).symm
        rw [hprod_S, Finset.mul_prod_erase _ (fun m ↦ ν (s m)) (Finset.mem_univ h0)]
      have hmp_split : MeasurePreserving eSplit μ
          (ν.prod (Measure.pi (fun _ : {k : Fin n // k ≠ h0} ↦ ν))) :=
        hmp_split_symm.symm
      have hD_meas : MeasurableSet D := measurableSet_innerSquare _
      have hD_vol : ν D = ENNReal.ofReal ((1 - 2 * R / Real.sqrt (n : ℝ)) ^ 2) := by
        have hsub : D ⊆ unitSquare := fun p hp ↦
          closedBall_subset_unitSquare_of_mem_innerSquare hp (by positivity)
            (Metric.mem_closedBall_self (by positivity))
        dsimp only [ν]
        rw [uniformMeasure_unitSquare, Measure.restrict_apply hD_meas, Set.inter_eq_left.mpr hsub,
          volume_innerSquare h2d]
        congr 2; ring
      have hball_vol : ∀ p ∈ D,
          ν (Metric.closedBall p r) = ENNReal.ofReal (Real.pi * t ^ 2 / (n : ℝ)) := fun p hp ↦ by
        rw [uniformMeasure_closedBall_of_mem_innerSquare (le_of_lt hr_pos) hp hd_le]
        congr 1
        dsimp only [r]
        rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      have hball_c : ∀ p ∈ D,
          ν (Metric.closedBall p r)ᶜ = ENNReal.ofReal (1 - Real.pi * t ^ 2 / (n : ℝ)) :=
            fun p hp ↦ by
        rw [prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet, hball_vol p hp,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      have hcard_sub : Fintype.card {k : Fin n // k ≠ h0} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      -- Compute `μ E0`.
      have hE0_meas : MeasurableSet E0 := by
        have hEq : E0 = { x | x h0 ∈ D } ∩
            ⋂ j ∈ Finset.univ.erase h0, { x | r < dist (x j) (x h0) } := by
          ext x
          simp only [E0, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase,
            Finset.mem_univ, and_true, Metric.mem_closedBall, not_le]
        rw [hEq]
        refine (measurable_pi_apply h0 hD_meas).inter (MeasurableSet.biInter (Set.to_countable _)
          fun j _ ↦ measurableSet_lt measurable_const
            ((continuous_apply j).dist (continuous_apply h0)).measurable)
      have hE0_val : μ E0 =
          ENNReal.ofReal ((1 - 2 * R / Real.sqrt (n : ℝ)) ^ 2 *
            (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 1)) := by
        let B0 : Set (Plane × ({k : Fin n // k ≠ h0} → Plane)) :=
          { q | q.1 ∈ D ∧ ∀ k : {k : Fin n // k ≠ h0}, q.2 k ∉ Metric.closedBall q.1 r }
        have hpre : E0 = eSplit ⁻¹' B0 := by
          ext x
          simp only [E0, B0, Set.mem_preimage, Set.mem_ofPred_eq, eSplit, MeasurableEquiv.coe_mk,
            Equiv.coe_fn_mk, Subtype.forall]
          rfl
        have hB0_meas : MeasurableSet B0 := by
          rw [← eSplit.measurableSet_preimage]; exact hpre ▸ hE0_meas
        rw [hpre, hmp_split.measure_preimage hB0_meas.nullMeasurableSet,
          Measure.prod_apply hB0_meas]
        have hsec : ∀ p : Plane,
            (Measure.pi (fun _ : {k : Fin n // k ≠ h0} ↦ ν)) (Prod.mk p ⁻¹' B0) =
              D.indicator (fun _ ↦ ENNReal.ofReal ((1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n -
                1))) p := by
          intro p
          by_cases hp : p ∈ D
          · rw [Set.indicator_of_mem hp]
            have hs : Prod.mk p ⁻¹' B0 = Set.univ.pi (fun _ : {k : Fin n // k ≠ h0} ↦
                (Metric.closedBall p r)ᶜ) := by
              ext y; simp [B0, hp]
            have h1u : 0 ≤ 1 - Real.pi * t ^ 2 / (n : ℝ) := by
              have hball_le1 : ν (Metric.closedBall p r) ≤ 1 := prob_le_one
              rw [hball_vol p hp, ← ENNReal.ofReal_one,
                ENNReal.ofReal_le_ofReal_iff zero_le_one] at hball_le1
              linarith
            rw [hs, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_sub,
              hball_c p hp, ENNReal.ofReal_pow h1u]
          · rw [Set.indicator_of_notMem hp]
            have hs : Prod.mk p ⁻¹' B0 = ∅ := by ext y; simp [B0, hp]
            rw [hs, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator hD_meas, lintegral_const, Measure.restrict_apply_univ, hD_vol,
          mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      -- Compute `μ (E1 j)` for each `j ≠ h0`.
      have hE1_meas : ∀ j ∈ Finset.univ.erase h0, MeasurableSet (E1 j) := fun j _ ↦ by
        have hEq : E1 j = { x | x h0 ∈ D } ∩ { x | dist (x j) (x h0) ≤ r } ∩
            ⋂ k ∈ (Finset.univ.erase h0).erase j, { x | r < dist (x k) (x h0) } := by
          ext x
          simp only [E1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase,
            Finset.mem_univ, and_true, Metric.mem_closedBall, not_le]
          tauto
        rw [hEq]
        refine ((measurable_pi_apply h0 hD_meas).inter
          (measurableSet_le ((continuous_apply j).dist (continuous_apply h0)).measurable
            measurable_const)).inter
          (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
            measurableSet_lt measurable_const
              ((continuous_apply k).dist (continuous_apply h0)).measurable)
      have hE1_val : ∀ j ∈ Finset.univ.erase h0, μ (E1 j) =
          ENNReal.ofReal ((1 - 2 * R / Real.sqrt (n : ℝ)) ^ 2 *
            ((Real.pi * t ^ 2 / (n : ℝ)) * (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 2))) := by
        intro j hj
        have hj0 : j ≠ h0 := Finset.ne_of_mem_erase hj
        let jf : {k : Fin n // k ≠ h0} := ⟨j, hj0⟩
        let B1 : Set (Plane × ({k : Fin n // k ≠ h0} → Plane)) :=
          { q | q.1 ∈ D ∧ q.2 jf ∈ Metric.closedBall q.1 r ∧
            ∀ k : {k : Fin n // k ≠ h0}, k ≠ jf → q.2 k ∉ Metric.closedBall q.1 r }
        have hpre : E1 j = eSplit ⁻¹' B1 := by
          ext x
          simp only [E1, B1, jf, Set.mem_preimage, Set.mem_ofPred_eq, eSplit,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Subtype.forall, ne_eq, Subtype.mk.injEq]
          rfl
        have hB1_meas : MeasurableSet B1 := by
          rw [← eSplit.measurableSet_preimage]; exact hpre ▸ hE1_meas j hj
        rw [hpre, hmp_split.measure_preimage hB1_meas.nullMeasurableSet,
          Measure.prod_apply hB1_meas]
        have hsec : ∀ p : Plane,
            (Measure.pi (fun _ : {k : Fin n // k ≠ h0} ↦ ν)) (Prod.mk p ⁻¹' B1) =
              D.indicator (fun _ ↦ ENNReal.ofReal ((Real.pi * t ^ 2 / (n : ℝ)) *
                (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 2))) p := by
          intro p
          by_cases hp : p ∈ D
          · rw [Set.indicator_of_mem hp]
            have hs : Prod.mk p ⁻¹' B1 = Set.univ.pi (fun k : {k : Fin n // k ≠ h0} ↦
                if k = jf then Metric.closedBall p r else (Metric.closedBall p r)ᶜ) := by
              ext y
              simp only [B1, Set.mem_preimage, Set.mem_ofPred_eq, hp, true_and, Set.mem_pi,
                Set.mem_univ, forall_const]
              constructor
              · rintro ⟨hj1, hrest⟩ k
                split_ifs with hkj
                · rwa [hkj]
                · exact hrest k hkj
              · intro h
                exact ⟨by simpa using h jf, fun k hkj ↦ by simpa [hkj] using h k⟩
            have h1u : 0 ≤ 1 - Real.pi * t ^ 2 / (n : ℝ) := by
              have hball_le1 : ν (Metric.closedBall p r) ≤ 1 := prob_le_one
              rw [hball_vol p hp, ← ENNReal.ofReal_one,
                ENNReal.ofReal_le_ofReal_iff zero_le_one] at hball_le1
              linarith
            rw [hs, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ jf)]
            simp only [↓reduceIte]
            have hprod : ∏ k ∈ Finset.univ.erase jf,
                ν (if k = jf then Metric.closedBall p r else (Metric.closedBall p r)ᶜ) =
                ∏ _k ∈ Finset.univ.erase jf, ν (Metric.closedBall p r)ᶜ :=
              Finset.prod_congr rfl fun k hk ↦ by simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
            rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ jf),
              Finset.card_univ, hcard_sub, Nat.sub_sub, hball_vol p hp, hball_c p hp,
              ← ENNReal.ofReal_pow h1u, ← ENNReal.ofReal_mul (by positivity)]
          · rw [Set.indicator_of_notMem hp]
            have hs : Prod.mk p ⁻¹' B1 = ∅ := by ext y; simp [B1, hp]
            rw [hs, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator hD_meas, lintegral_const, Measure.restrict_apply_univ, hD_vol,
          mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      -- Combine disjoint events `E0` and `⋃_{j ≠ h0} E1 j` inside `S2`.
      have hdisj_E1 : Set.PairwiseDisjoint (Finset.univ.erase h0 : Set (Fin n)) E1 := by
        intro j₁ _ j₂ hj₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx1.2.2 j₂ (Finset.ne_of_mem_erase hj₂) hne.symm hx2.2.1
      have hdisj_01 : Disjoint E0 (⋃ j ∈ Finset.univ.erase h0, E1 j) := by
        rw [Set.disjoint_left]
        intro x hx0 hx1
        simp only [Set.mem_iUnion] at hx1
        obtain ⟨j, hj, hxj⟩ := hx1
        exact hx0.2 j (Finset.ne_of_mem_erase hj) hxj.2.1
      have hS1_ge : μ E0 ≤ μ S1 := measure_mono hE0_sub1
      have hS2_ge : μ E0 + ∑ j ∈ Finset.univ.erase h0, μ (E1 j) ≤ μ S2 := by
        have hunion_sub : E0 ∪ (⋃ j ∈ Finset.univ.erase h0, E1 j) ⊆ S2 :=
          Set.union_subset hE0_sub2 (Set.iUnion₂_subset hE1_sub2)
        calc μ E0 + ∑ j ∈ Finset.univ.erase h0, μ (E1 j)
            = μ E0 + μ (⋃ j ∈ Finset.univ.erase h0, E1 j) := by
              rw [measure_biUnion_finset hdisj_E1 hE1_meas]
          _ = μ (E0 ∪ (⋃ j ∈ Finset.univ.erase h0, E1 j)) :=
              (measure_union hdisj_01 (MeasurableSet.biUnion (Set.to_countable _) hE1_meas)).symm
          _ ≤ μ S2 := measure_mono hunion_sub
      have hμ_ge : ENNReal.ofReal (g n t) ≤ μ S1 + μ S2 := by
        have hE1_sum : ∑ j ∈ Finset.univ.erase h0, μ (E1 j) =
            ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * ((1 - 2 * R / Real.sqrt (n : ℝ)) ^ 2 *
              ((Real.pi * t ^ 2 / (n : ℝ)) * (1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 2)))) := by
          rw [Finset.sum_congr rfl hE1_val, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ h0), Finset.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        have h1u : 0 ≤ 1 - Real.pi * t ^ 2 / (n : ℝ) := by
          let mid : Plane := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
          have hp0 : mid ∈ D := by
            rw [mem_innerSquare_iff]
            exact ⟨⟨by simp [mid]; linarith, by simp [mid]; linarith⟩,
              ⟨by simp [mid]; linarith, by simp [mid]; linarith⟩⟩
          have hball_le1 : ν (Metric.closedBall mid r) ≤ 1 := prob_le_one
          rw [hball_vol mid hp0, ← ENNReal.ofReal_one,
            ENNReal.ofReal_le_ofReal_iff zero_le_one] at hball_le1
          linarith
        have hsum_eq : μ E0 + (μ E0 + ∑ j ∈ Finset.univ.erase h0, μ (E1 j)) =
            ENNReal.ofReal (g n t) := by
          rw [hE0_val, hE1_sum, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [g]; ring
        rw [← hsum_eq]
        exact add_le_add hS1_ge hS2_ge
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top μ S1)
        (measure_ne_top μ S2)]
      exact (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S1, measure_ne_top μ S2⟩)).mp hμ_ge
    have hgn_int : IntegrableOn (g n) (Set.Ioc (0 : ℝ) R) volume :=
      (by fun_prop : Continuous (g n)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hstep0 : ∫ t in Set.Ioc (0 : ℝ) R, g n t ≤ ∫ t in Set.Ioc (0 : ℝ) R, (∫ x, F x t ∂μ) :=
      setIntegral_mono_on hgn_int hF_int.integral_prod_right measurableSet_Ioc hper_t
    exact hstep0.trans hstep1
  rw [hsum_int]
  have hdiv_eq : (1 / 2 : ℝ) * ((n : ℝ) * ∫ x : Fin n → Plane, nn12Sum x h0
        ∂Measure.pi (fun _ : Fin n ↦ ν)) / Real.sqrt (n : ℝ) =
      (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) * ∫ x : Fin n → Plane, nn12Sum x h0
        ∂Measure.pi (fun _ : Fin n ↦ ν)) := by
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    field_simp [hsq_pos.ne']
    nlinarith [hsq2]
  rw [hdiv_eq]
  linarith

end BaseExpectationBound

end Papers.arxiv_2109_06958
