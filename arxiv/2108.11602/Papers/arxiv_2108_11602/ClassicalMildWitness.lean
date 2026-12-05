module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ClassicalMildBridge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Non-Vacuity Witness for Classical Poiseuille Regularity

Explicit nontrivial smooth global solution witness for `IsPoiseuillePerturbationSolution` and
`IsPoiseuilleL2Regularity` with nonzero initial data and arbitrarily small initial norm under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- `exists_nontrivial_isPoiseuilleL2Regularity`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Non-Vacuity Witness for `IsPoiseuilleL2Regularity` -/

private lemma hasDerivAt_if_le_zero_negPow (c : ℝ) (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then c * (-s) ^ k else 0)
      (if t ≤ 0 then (-c * (k : ℝ)) * (-t) ^ (k - 1) else 0) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hd : HasDerivAt (fun s : ℝ ↦ c * (-s) ^ k) ((-c * (k : ℝ)) * (-t) ^ (k - 1)) t := by
      convert (((hasDerivAt_id' t).neg.pow k).const_mul c) using 1
      dsimp only [Pi.neg_apply, id_eq]; ring
    rw [ite_eq_left hlt.le]
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left (le_of_lt hs))
  · have hzero : (-c * (k : ℝ)) * (-0 : ℝ) ^ (k - 1) = 0 := by
      rw [neg_zero, zero_pow (by omega), mul_zero]
    rw [ite_eq_left le_rfl, hzero, hasDerivAt_iff_tendsto_slope]
    have h0 : Tendsto (fun s : ℝ ↦ |c| * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ |c| * |s|) (0 : ℝ) := by fun_prop
      simpa only [abs_zero, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) h0
      (Eventually.of_forall fun s ↦
        norm_nonneg (slope (fun s ↦ if s ≤ 0 then c * (-s) ^ k else 0) 0 s)) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with s hs_ball hs_ne
    have hs1 : |s| < 1 := by simpa [Real.dist_eq] using hs_ball
    rw [slope_def_field, sub_zero, ite_eq_left le_rfl, neg_zero, zero_pow (by omega), mul_zero,
      sub_zero, norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hs0 : s ≤ 0
    · rw [ite_eq_left hs0, abs_mul, abs_pow, abs_neg]
      have hpow : |s| ^ k = |s| * |s| ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [hpow, mul_left_comm |c| |s|, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hs_ne)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
      exact mul_le_of_le_one_right (abs_nonneg s) (pow_le_one₀ (abs_nonneg s) hs1.le)
    · rw [ite_eq_right hs0, abs_zero, zero_div]
      exact mul_nonneg (abs_nonneg c) (abs_nonneg s)
  · rw [ite_eq_right (not_le.mpr hgt)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right (not_le.mpr hs))

private lemma contDiff_if_le_zero_negPow :
    ∀ (n : ℕ) (c : ℝ),
      ContDiff ℝ (n : WithTop ℕ∞) (fun t : ℝ ↦ if t ≤ 0 then c * (-t) ^ (n + 1) else 0)
  | 0, c => by
    rw [Nat.cast_zero, contDiff_zero]
    exact Continuous.if_le (continuous_const.mul (continuous_neg.pow 1)) continuous_const
      continuous_id continuous_const fun t ht ↦ by simp [ht]
  | n + 1, c => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then c * (-s) ^ (n + 2) else 0)
        (if t ≤ 0 then (-c * ((n + 2 : ℕ) : ℝ)) * (-t) ^ (n + 1) else 0) t :=
      hasDerivAt_if_le_zero_negPow c (n + 2) (by omega)
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun s : ℝ ↦ if s ≤ 0 then c * (-s) ^ (n + 2) else 0) =
        fun t : ℝ ↦ if t ≤ 0 then (-c * ((n + 2 : ℕ) : ℝ)) * (-t) ^ (n + 1) else 0 from
      funext fun t ↦ (hd t).deriv]
    exact contDiff_if_le_zero_negPow n (-c * ((n + 2 : ℕ) : ℝ))

private def regHeatScale (ν t : ℝ) : ℝ :=
  1 + 4 * ν * t + 2 * (4 * ν) ^ 5 * (if t ≤ 0 then (-t) ^ 5 else 0)

private lemma regHeatScale_eq_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    regHeatScale ν t = 1 + 4 * ν * t := by
  by_cases h : t ≤ 0
  · obtain rfl : t = 0 := le_antisymm h ht; simp [regHeatScale]
  · simp [regHeatScale, h]

private lemma regHeatScale_lower {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 1 / 16 ≤ regHeatScale ν t := by
  by_cases ht : 0 ≤ t
  · rw [regHeatScale_eq_of_nonneg ν ht]; nlinarith
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    let u : ℝ := -4 * ν * t
    have hu : 0 ≤ u := by dsimp only [u]; nlinarith
    have heq : regHeatScale ν t = 1 - u + 2 * u ^ 5 := by
      dsimp only [regHeatScale, u]; rw [ite_eq_left ht0]; ring
    rw [heq]
    by_cases hu1 : u ≤ 1 / 2
    · have h5 : 0 ≤ u ^ 5 := pow_nonneg hu 5; linarith
    · by_cases hu2 : u ≤ 1
      · have h12 : (1 / 2 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
        linarith
      · have hge : u ≤ u ^ 5 := by
          have hfact : u ^ 5 - u = u * (u - 1) * (u ^ 3 + u ^ 2 + u + 1) := by ring
          have hpos : 0 ≤ u * (u - 1) * (u ^ 3 + u ^ 2 + u + 1) :=
            mul_nonneg (mul_nonneg hu (by linarith)) (by positivity)
          linarith
        have hu5 : 1 ≤ u ^ 5 := by linarith
        linarith

private lemma hasDerivAt_regHeatScale_of_nonneg (ν : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (regHeatScale ν) (4 * ν) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 4 * ν * s) (4 * ν) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul (4 * ν)) using 1
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * (4 * ν) ^ 5 * if s ≤ 0 then (-s) ^ 5 else 0) 0 t := by
    have hd0 := hasDerivAt_if_le_zero_negPow (2 * (4 * ν) ^ 5) 5 (by norm_num) t
    have hderiv :
        (if t ≤ 0 then (-(2 * (4 * ν) ^ 5) * (5 : ℝ)) * (-t) ^ (5 - 1) else 0) = 0 := by
      by_cases h : t ≤ 0
      · obtain rfl : t = 0 := le_antisymm h ht; simp
      · simp [h]
    simp only [Nat.cast_ofNat] at hd0
    rw [hderiv] at hd0
    exact hd0.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; split_ifs <;> ring)
  simpa only [add_zero] using
    (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [regHeatScale])

private lemma contDiff_regHeatScale (ν : ℝ) : ContDiff ℝ 4 (regHeatScale ν) := by
  have heq : regHeatScale ν = fun t : ℝ ↦
      1 + 4 * ν * t + if t ≤ 0 then 2 * (4 * ν) ^ 5 * (-t) ^ (4 + 1) else 0 :=
    funext fun t ↦ by simp only [regHeatScale]; split_ifs <;> ring
  rw [heq]
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_if_le_zero_negPow 4 (2 * (4 * ν) ^ 5))

private def regPsi (ν δ t : ℝ) (z : PeriodicStrip) : ℝ :=
  δ * (regHeatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / regHeatScale ν t)

private def regOmega (ν δ t : ℝ) (z : PeriodicStrip) : ℝ :=
  δ * (regHeatScale ν t) ^ (-(5 : ℝ) / 2) * (4 * z.2 ^ 2 - 2 * regHeatScale ν t) *
    Real.exp (-(z.2 ^ 2) / regHeatScale ν t)

private def regVel (ν δ t : ℝ) (z : PeriodicStrip) : ℝ × ℝ :=
  perpGrad2D (regPsi ν δ t) z

private lemma rpow_div_self {s p : ℝ} (hs : 0 < s) : s ^ p / s = s ^ (p - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs, sub_eq_add_neg]

private lemma integrable_abs_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-c * y ^ 2)) volume := by
  by_cases hk0 : k = 0
  · subst hk0; simpa only [pow_zero, one_mul] using integrable_exp_neg_mul_sq hc
  let a : ℝ := c / 2
  have ha : 0 < a := by positivity
  refine ((integrable_exp_neg_mul_sq ha).const_mul (1 + ((k : ℝ) / a) ^ k)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |y| ^ k ≤ 1 + y ^ (2 * k) := by
    by_cases hy : |y| ≤ 1
    · have hy2k_nn : 0 ≤ y ^ (2 * k) := by rw [mul_comm, pow_mul]; positivity
      linarith [pow_le_one₀ (abs_nonneg y) hy (n := k), hy2k_nn]
    · have hle : |y| ^ k ≤ |y| ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
      have hsq : |y| ^ (2 * k) = y ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith [show (0 : ℝ) ≤ 1 by norm_num]
  have h2 : y ^ (2 * k) ≤ ((k : ℝ) / a) ^ k * Real.exp (a * y ^ 2) := by
    let x : ℝ := a * y ^ 2
    have hx : 0 ≤ x := by positivity
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hexp : (x / k) ^ k ≤ Real.exp x := by
      have h_add := Real.add_one_le_exp (x / k)
      calc (x / k) ^ k ≤ (x / k + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (Real.exp (x / k)) ^ k := pow_le_pow_left₀ (by positivity) h_add k
        _ = Real.exp (k * (x / k)) := (Real.exp_nat_mul (x / k) k).symm
        _ = Real.exp x := by rw [mul_div_cancel₀ _ hk_pos.ne']
    have hy2k : y ^ (2 * k) = ((k : ℝ) / a) ^ k * (x / k) ^ k := by
      rw [← mul_pow]; dsimp only [x]; rw [pow_mul]
      congr 1; field_simp [ha.ne', hk_pos.ne']
    rw [hy2k]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have he1 : Real.exp (-c * y ^ 2) ≤ Real.exp (-a * y ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [sq_nonneg y])
  have he2 : Real.exp (a * y ^ 2) * Real.exp (-c * y ^ 2) = Real.exp (-a * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  calc |y| ^ k * Real.exp (-c * y ^ 2)
      ≤ (1 + ((k : ℝ) / a) ^ k * Real.exp (a * y ^ 2)) * Real.exp (-c * y ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-c * y ^ 2) + ((k : ℝ) / a) ^ k * Real.exp (-a * y ^ 2) := by
        rw [add_mul, one_mul, mul_assoc, he2]
    _ ≤ (1 + ((k : ℝ) / a) ^ k) * Real.exp (-a * y ^ 2) := by
        rw [add_mul, one_mul]; exact add_le_add he1 le_rfl

private lemma memLp_strip_poly_exp {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) :
    MemLp (fun z : PeriodicStrip ↦ C * (1 + |z.2| ^ k) * Real.exp (-c * z.2 ^ 2)) 2
      (volume : Measure PeriodicStrip) := by
  have h1 : MemLp (fun y : ℝ ↦ C * (1 + |y| ^ k) * Real.exp (-c * y ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
    have hint : Integrable (fun y : ℝ ↦
        (2 * C ^ 2) * (|y| ^ 0 * Real.exp (-(2 * c) * y ^ 2) +
          |y| ^ (2 * k) * Real.exp (-(2 * c) * y ^ 2))) volume :=
      ((integrable_abs_pow_mul_exp (by positivity) 0).add
        (integrable_abs_pow_mul_exp (by positivity) (2 * k))).const_mul _
    refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, ← Real.exp_nat_mul]
    have hsq : (1 + |y| ^ k) ^ 2 ≤ 2 * (1 + |y| ^ (2 * k)) := by
      have hpow : (|y| ^ k) ^ 2 = |y| ^ (2 * k) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (|y| ^ k - 1)]
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(2 * c) * y ^ 2)).le) (sq_nonneg C)
    rw [show (2 : ℕ) * (-c * y ^ 2) = -(2 * c) * y ^ 2 by push_cast; ring, pow_zero, one_mul]
    linarith
  rw [Measure.volume_eq_prod]
  exact h1.comp_snd (volume : Measure Torus2Pi)

private lemma regHeatScale_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < regHeatScale ν t := by
  linarith [regHeatScale_lower hν t]

private lemma regHeatScale_ne {ν : ℝ} (hν : 0 < ν) (t : ℝ) : regHeatScale ν t ≠ 0 :=
  (regHeatScale_pos hν t).ne'

private lemma partialX_regPsi (ν δ t : ℝ) (z : PeriodicStrip) :
    partialX (regPsi ν δ t) z = 0 :=
  partialX_of_indep_x (fun y ↦
    δ * (regHeatScale ν t) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / regHeatScale ν t)) z

private lemma partialX_regOmega (ν δ t : ℝ) (z : PeriodicStrip) :
    partialX (regOmega ν δ t) z = 0 :=
  partialX_of_indep_x (fun y ↦
    δ * (regHeatScale ν t) ^ (-(5 : ℝ) / 2) * (4 * y ^ 2 - 2 * regHeatScale ν t) *
      Real.exp (-(y ^ 2) / regHeatScale ν t)) z

private lemma partialY_regPsi {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    partialY (regPsi ν δ t) z = -2 * δ * z.2 * (regHeatScale ν t) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(z.2 ^ 2) / regHeatScale ν t) := by
  let s := regHeatScale ν t
  have hs0 : 0 < s := regHeatScale_pos hν t
  have hd : HasDerivAt (fun y : ℝ ↦ regPsi ν δ t (z.1, y))
      (δ * s ^ (-(1 : ℝ) / 2) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s))) z.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
    exact h1.exp.const_mul (δ * s ^ (-(1 : ℝ) / 2))
  rw [partialY_def, hd.deriv]
  have hpow : s ^ (-(1 : ℝ) / 2) / s = s ^ (-(3 : ℝ) / 2) := by
    rw [rpow_div_self hs0]; norm_num
  calc δ * s ^ (-(1 : ℝ) / 2) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s))
      = -2 * δ * z.2 * (s ^ (-(1 : ℝ) / 2) / s) * Real.exp (-(z.2 ^ 2) / s) := by ring
    _ = -2 * δ * z.2 * s ^ (-(3 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / s) := by rw [hpow]

private lemma partialY_partialY_regPsi {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    partialY (partialY (regPsi ν δ t)) z = regOmega ν δ t z := by
  let s := regHeatScale ν t
  have hs0 : 0 < s := regHeatScale_pos hν t
  have hsne : s ≠ 0 := regHeatScale_ne hν t
  have hd : HasDerivAt (fun y : ℝ ↦ partialY (regPsi ν δ t) (z.1, y))
      (-2 * δ * s ^ (-(3 : ℝ) / 2) * ((1 : ℝ) * Real.exp (-(z.2 ^ 2) / s) +
        z.2 * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))) z.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
    have hm := ((hasDerivAt_id' z.2).mul h1.exp).const_mul (-2 * δ * s ^ (-(3 : ℝ) / 2))
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply]; rw [partialY_regPsi hν]; dsimp only [s]
      simp only [div_eq_mul_inv]; ring)
  rw [partialY_def, hd.deriv, regOmega]
  have hpow1 : s ^ (-(3 : ℝ) / 2) / s = s ^ (-(5 : ℝ) / 2) := by
    rw [rpow_div_self hs0]; norm_num
  have hpow2 : s ^ (-(3 : ℝ) / 2) = s * s ^ (-(5 : ℝ) / 2) := by
    rw [← hpow1, mul_div_cancel₀ _ hsne]
  calc -2 * δ * s ^ (-(3 : ℝ) / 2) * ((1 : ℝ) * Real.exp (-(z.2 ^ 2) / s) +
          z.2 * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))
      = 4 * δ * z.2 ^ 2 * (s ^ (-(3 : ℝ) / 2) / s) * Real.exp (-(z.2 ^ 2) / s) -
          2 * δ * s ^ (-(3 : ℝ) / 2) * Real.exp (-(z.2 ^ 2) / s) := by ring
    _ = δ * s ^ (-(5 : ℝ) / 2) * (4 * z.2 ^ 2 - 2 * s) * Real.exp (-(z.2 ^ 2) / s) := by
        rw [hpow1, hpow2]; ring

private lemma partialY_regOmega {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    partialY (regOmega ν δ t) z = δ * (regHeatScale ν t) ^ (-(7 : ℝ) / 2) *
      (12 * regHeatScale ν t * z.2 - 8 * z.2 ^ 3) * Real.exp (-(z.2 ^ 2) / regHeatScale ν t) := by
  let s := regHeatScale ν t
  have hs0 : 0 < s := regHeatScale_pos hν t
  have hsne : s ≠ 0 := regHeatScale_ne hν t
  have hd : HasDerivAt (fun y : ℝ ↦ regOmega ν δ t (z.1, y))
      (δ * s ^ (-(5 : ℝ) / 2) * ((8 * z.2) * Real.exp (-(z.2 ^ 2) / s) +
        (4 * z.2 ^ 2 - 2 * s) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))) z.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2 - 2 * s) (8 * z.2) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).const_mul 4).sub (hasDerivAt_const z.2 (2 * s))) using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
    exact ((h1.mul h2.exp).const_mul (δ * s ^ (-(5 : ℝ) / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [regOmega, s, Pi.mul_apply]; simp only [div_eq_mul_inv]; ring)
  rw [partialY_def, hd.deriv]
  have hpow1 : s ^ (-(5 : ℝ) / 2) / s = s ^ (-(7 : ℝ) / 2) := by
    rw [rpow_div_self hs0]; norm_num
  have hpow2 : s ^ (-(5 : ℝ) / 2) = s * s ^ (-(7 : ℝ) / 2) := by
    rw [← hpow1, mul_div_cancel₀ _ hsne]
  calc δ * s ^ (-(5 : ℝ) / 2) * (8 * z.2 * Real.exp (-(z.2 ^ 2) / s) +
          (4 * z.2 ^ 2 - 2 * s) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))
      = δ * (12 * z.2 * s ^ (-(5 : ℝ) / 2) - 8 * z.2 ^ 3 * (s ^ (-(5 : ℝ) / 2) / s)) *
          Real.exp (-(z.2 ^ 2) / s) := by
        have : s * s⁻¹ = 1 := mul_inv_cancel₀ hsne
        rw [show (4 * z.2 ^ 2 - 2 * s) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)) =
            (4 * z.2 * (s * s⁻¹) - 8 * z.2 ^ 3 * s⁻¹) * Real.exp (-(z.2 ^ 2) / s) by
            simp only [div_eq_mul_inv]; ring]
        rw [this]; simp only [div_eq_mul_inv]; ring
    _ = δ * s ^ (-(7 : ℝ) / 2) * (12 * s * z.2 - 8 * z.2 ^ 3) * Real.exp (-(z.2 ^ 2) / s) := by
        rw [hpow1, hpow2]; ring

private lemma partialY_partialY_regOmega {ν : ℝ} (hν : 0 < ν) (δ t : ℝ) (z : PeriodicStrip) :
    partialY (partialY (regOmega ν δ t)) z = δ * (regHeatScale ν t) ^ (-(9 : ℝ) / 2) *
      (12 * regHeatScale ν t ^ 2 - 48 * regHeatScale ν t * z.2 ^ 2 + 16 * z.2 ^ 4) *
      Real.exp (-(z.2 ^ 2) / regHeatScale ν t) := by
  let s := regHeatScale ν t
  have hs0 : 0 < s := regHeatScale_pos hν t
  have hsne : s ≠ 0 := regHeatScale_ne hν t
  have hd : HasDerivAt (fun y : ℝ ↦ partialY (regOmega ν δ t) (z.1, y))
      (δ * s ^ (-(7 : ℝ) / 2) * ((12 * s - 24 * z.2 ^ 2) * Real.exp (-(z.2 ^ 2) / s) +
        (12 * s * z.2 - 8 * z.2 ^ 3) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))) z.2 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 12 * s * y - 8 * y ^ 3) (12 * s - 24 * z.2 ^ 2) z.2 := by
      convert (((hasDerivAt_id' z.2).const_mul (12 * s)).sub
        ((hasDerivAt_pow 3 z.2).const_mul 8)) using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / s) (-2 * z.2 / s) z.2 := by
      convert (((hasDerivAt_pow 2 z.2).neg).div_const s) using 1; ring
    exact ((h1.mul h2.exp).const_mul (δ * s ^ (-(7 : ℝ) / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply]; rw [partialY_regOmega hν]; dsimp only [s]
        simp only [div_eq_mul_inv]; ring)
  rw [partialY_def, hd.deriv]
  have hpow1 : s ^ (-(7 : ℝ) / 2) / s = s ^ (-(9 : ℝ) / 2) := by
    rw [rpow_div_self hs0]; norm_num
  have hpow2 : s ^ (-(7 : ℝ) / 2) = s * s ^ (-(9 : ℝ) / 2) := by
    rw [← hpow1, mul_div_cancel₀ _ hsne]
  calc δ * s ^ (-(7 : ℝ) / 2) * ((12 * s - 24 * z.2 ^ 2) * Real.exp (-(z.2 ^ 2) / s) +
          (12 * s * z.2 - 8 * z.2 ^ 3) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)))
      = δ * ((12 * s - 48 * z.2 ^ 2) * s ^ (-(7 : ℝ) / 2) +
          16 * z.2 ^ 4 * (s ^ (-(7 : ℝ) / 2) / s)) * Real.exp (-(z.2 ^ 2) / s) := by
        have : s * s⁻¹ = 1 := mul_inv_cancel₀ hsne
        rw [show (12 * s * z.2 - 8 * z.2 ^ 3) * (Real.exp (-(z.2 ^ 2) / s) * (-2 * z.2 / s)) =
            (-24 * z.2 ^ 2 * (s * s⁻¹) + 16 * z.2 ^ 4 * s⁻¹) * Real.exp (-(z.2 ^ 2) / s) by
            simp only [div_eq_mul_inv]; ring]
        rw [this]; simp only [div_eq_mul_inv]; ring
    _ = δ * s ^ (-(9 : ℝ) / 2) * (12 * s ^ 2 - 48 * s * z.2 ^ 2 + 16 * z.2 ^ 4) *
          Real.exp (-(z.2 ^ 2) / s) := by
        rw [hpow1, hpow2]; ring

private lemma isPoiseuillePerturbationSolution_reg {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    IsPoiseuillePerturbationSolution ν (regOmega ν δ) (regPsi ν δ) (regVel ν δ) := by
  have hs_cd : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ regHeatScale ν q.1) :=
    ((contDiff_regHeatScale ν).comp contDiff_fst).of_le (by norm_num)
  have hq_ne : ∀ q : ℝ × (ℝ × ℝ), regHeatScale ν q.1 ≠ 0 := fun q ↦ regHeatScale_ne hν q.1
  have hexp_cd : ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦
      Real.exp (-(q.2.2 ^ 2) / regHeatScale ν q.1)) :=
    Real.contDiff_exp.comp (((contDiff_snd.comp contDiff_snd).pow 2).neg.div hs_cd hq_ne)
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · exact ((contDiff_const.mul (hs_cd.rpow_const_of_ne hq_ne)).mul
      ((contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).sub
        (contDiff_const.mul hs_cd))).mul hexp_cd
  · exact (contDiff_const.mul (hs_cd.rpow_const_of_ne hq_ne)).mul hexp_cd
  · intro t ht z
    let s := regHeatScale ν t
    have hs0 : 0 < s := regHeatScale_pos hν t
    have hsne : s ≠ 0 := regHeatScale_ne hν t
    have hpx_o : partialX (regOmega ν δ t) z = 0 := partialX_regOmega ν δ t z
    have hpx_p : partialX (regPsi ν δ t) z = 0 := partialX_regPsi ν δ t z
    have hadv : advect2D (regVel ν δ t) (regOmega ν δ t) z = 0 := by
      simp only [advect2D_def, regVel, perpGrad2D_snd, hpx_o, hpx_p, zero_mul, mul_zero,
        add_zero]
    have hlap_o : laplacian2D (regOmega ν δ t) z = partialY (partialY (regOmega ν δ t)) z := by
      rw [laplacian2D_def, show partialX (regOmega ν δ t) = 0 from
        funext fun p ↦ partialX_regOmega ν δ t p, partialX_zero, zero_add]
    have hdt_o : partialT (regOmega ν δ) t z = ν * laplacian2D (regOmega ν δ t) z := by
      have hg := hasDerivAt_regHeatScale_of_nonneg ν ht
      have hp5 := (Real.hasDerivAt_rpow_const (Or.inl hsne) (p := -(5 : ℝ) / 2)).comp t hg
      have hp3 := (Real.hasDerivAt_rpow_const (Or.inl hsne) (p := -(3 : ℝ) / 2)).comp t hg
      have hinv := (hg.inv hsne)
      have hexp := (hinv.const_mul (-(z.2 ^ 2))).exp
      have hpre := ((hp5.const_mul (4 * z.2 ^ 2)).sub (hp3.const_mul 2)).mul hexp
      have hd_t : HasDerivAt (fun r : ℝ ↦ regOmega ν δ r z) _ t :=
        (hpre.const_mul δ).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          have hr := regHeatScale_pos hν r
          have h35 : regHeatScale ν r ^ (-(5 : ℝ) / 2) * regHeatScale ν r =
              regHeatScale ν r ^ (-(3 : ℝ) / 2) := by
            conv_lhs => rhs; rw [← Real.rpow_one (regHeatScale ν r)]
            rw [← Real.rpow_add hr]; congr 1; norm_num
          dsimp only [Function.comp_def, Pi.sub_apply, Pi.mul_apply, regOmega]
          rw [show (4 * z.2 ^ 2 * regHeatScale ν r ^ (-(5 : ℝ) / 2) -
                2 * regHeatScale ν r ^ (-(3 : ℝ) / 2)) =
              regHeatScale ν r ^ (-(5 : ℝ) / 2) * (4 * z.2 ^ 2 - 2 * regHeatScale ν r) by
              rw [← h35]; ring]
          simp only [Pi.inv_apply, div_eq_mul_inv]; ring)
      rw [partialT_def, hd_t.deriv, hlap_o, partialY_partialY_regOmega hν]
      dsimp only [Function.comp_def, Pi.sub_apply, Pi.mul_apply]
      have h51 : s ^ (-(5 : ℝ) / 2 - 1) = s ^ (-(7 : ℝ) / 2) := by norm_num
      have h31 : s ^ (-(3 : ℝ) / 2 - 1) = s ^ (-(5 : ℝ) / 2) := by norm_num
      have hpow1 : s ^ (-(7 : ℝ) / 2) = s * s ^ (-(9 : ℝ) / 2) := by
        have : s ^ (-(7 : ℝ) / 2) / s = s ^ (-(9 : ℝ) / 2) := by
          rw [rpow_div_self hs0]; norm_num
        rw [← this, mul_div_cancel₀ _ hsne]
      have hpow2 : s ^ (-(5 : ℝ) / 2) = s ^ 2 * s ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_add hs0]; congr 1; norm_num
      have hpow3 : s ^ (-(3 : ℝ) / 2) = s ^ 3 * s ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs0]; congr 1; norm_num
      change _ = _
      dsimp only [s] at h51 h31 hpow1 hpow2 hpow3
      rw [h51, h31, hpow1, hpow2, hpow3]
      have hinv2 : regHeatScale ν t ^ 3 * ((regHeatScale ν t) ^ 2)⁻¹ = regHeatScale ν t := by
        rw [show (regHeatScale ν t) ^ 3 = regHeatScale ν t * (regHeatScale ν t) ^ 2 by ring,
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hsne), mul_one]
      have hinv1 : regHeatScale ν t ^ 2 * ((regHeatScale ν t) ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 2 hsne)
      simp only [div_eq_mul_inv]
      calc δ * ((4 * z.2 ^ 2 * (-5 / 2 * (regHeatScale ν t * regHeatScale ν t ^ (-(9 : ℝ) / 2)) *
            (4 * ν)) - 2 * (-3 / 2 * (regHeatScale ν t ^ 2 * regHeatScale ν t ^ (-(9 : ℝ) / 2)) *
            (4 * ν))) * Real.exp (-(z.2 ^ 2) * (regHeatScale ν t)⁻¹) +
            (4 * z.2 ^ 2 * (regHeatScale ν t ^ 2 * regHeatScale ν t ^ (-(9 : ℝ) / 2)) -
              2 * (regHeatScale ν t ^ 3 * regHeatScale ν t ^ (-(9 : ℝ) / 2))) *
            (Real.exp (-(z.2 ^ 2) * (regHeatScale ν t)⁻¹) *
              (-(z.2 ^ 2) * (-(4 * ν) * ((regHeatScale ν t) ^ 2)⁻¹))))
          = ν * (δ * regHeatScale ν t ^ (-(9 : ℝ) / 2) *
              (12 * regHeatScale ν t ^ 2 -
                40 * regHeatScale ν t * z.2 ^ 2 -
                8 * z.2 ^ 2 * (regHeatScale ν t ^ 3 * ((regHeatScale ν t) ^ 2)⁻¹) +
                16 * z.2 ^ 4 * (regHeatScale ν t ^ 2 * ((regHeatScale ν t) ^ 2)⁻¹)) *
              Real.exp (-(z.2 ^ 2) * (regHeatScale ν t)⁻¹)) := by ring
        _ = ν * (δ * regHeatScale ν t ^ (-(9 : ℝ) / 2) *
              (12 * regHeatScale ν t ^ 2 - 48 * regHeatScale ν t * z.2 ^ 2 + 16 * z.2 ^ 4) *
              Real.exp (-(z.2 ^ 2) * (regHeatScale ν t)⁻¹)) := by
            rw [hinv2, hinv1]; ring
        _ = ν * (δ * regHeatScale ν t ^ (-(9 : ℝ) / 2) *
              (12 * regHeatScale ν t ^ 2 - 48 * regHeatScale ν t * z.2 ^ 2 + 16 * z.2 ^ 4) *
              Real.exp (-(z.2 ^ 2) * (regHeatScale ν t)⁻¹)) := rfl
    rw [hdt_o, hpx_o, hpx_p, hadv]; ring
  · intro t _ z
    rw [laplacian2D_def, show partialX (regPsi ν δ t) = 0 from
      funext fun p ↦ partialX_regPsi ν δ t p, partialX_zero, zero_add, partialY_partialY_regPsi hν]

private lemma memLp_reg_indep (f : PeriodicStrip → ℝ) (g : ℝ → ℝ)
    (hfg : ∀ z : PeriodicStrip, f z = g z.2) (hg : Continuous g)
    {c : ℝ} (hc : 0 < c) (C : ℝ) (hbd : ∀ y : ℝ, |g y| ≤
      C * (1 + |y| ^ 4) * Real.exp (-c * y ^ 2)) :
    MemLp f 2 (volume : Measure PeriodicStrip) := by
  rw [show f = fun z ↦ g z.2 from funext hfg]
  exact (memLp_strip_poly_exp hc C 4).mono (hg.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact (hbd z.2).trans (le_abs_self _))

private lemma abs_pow_le_one_add_pow_four (y : ℝ) {k : ℕ} (hk : k ≤ 4) :
    |y| ^ k ≤ 1 + |y| ^ 4 := by
  by_cases hy : |y| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg y) hy (n := k), pow_nonneg (abs_nonneg y) 4]
  · linarith [pow_le_pow_right₀ (by linarith : 1 ≤ |y|) hk, show (0 : ℝ) ≤ 1 by norm_num]

private lemma isPoiseuilleL2Regularity_reg_slice {ν : ℝ} (hν : 0 < ν) (δ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (regOmega ν δ t) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (regOmega ν δ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (regOmega ν δ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (partialX (regOmega ν δ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (partialY (regOmega ν δ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (regPsi ν δ t) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (regPsi ν δ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (regPsi ν δ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (partialX (regPsi ν δ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (partialY (regPsi ν δ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * regOmega ν δ t z) 2
      (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * partialX (regOmega ν δ t) z) 2
      (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ (regVel ν δ t z).1) 2 (volume : Measure PeriodicStrip) := by
  have hs1 : 1 ≤ regHeatScale ν t := by rw [regHeatScale_eq_of_nonneg ν ht]; nlinarith
  let s := regHeatScale ν t
  have hs0 : 0 < s := regHeatScale_pos hν t
  let c : ℝ := s⁻¹
  have hc : 0 < c := inv_pos.mpr hs0
  have hinv_le : ∀ p : ℝ, 0 ≤ p → s ^ (-p) ≤ 1 := fun p hp ↦
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  let g_o : ℝ → ℝ := fun y ↦ δ * s ^ (-(5 : ℝ) / 2) * (4 * y ^ 2 - 2 * s) *
    Real.exp (-(y ^ 2) / s)
  have hmem_o : MemLp (regOmega ν δ t) 2 volume :=
    memLp_reg_indep (regOmega ν δ t) g_o (fun _ ↦ rfl) (by dsimp only [g_o]; fun_prop) hc
      (|δ| * (4 + 2 * s)) fun y ↦ by
      dsimp only [g_o]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have hr5 : s ^ (-(5 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (5 / 2) (by norm_num)
      have h1 : |4 * y ^ 2 - 2 * s| ≤ (4 + 2 * s) * (1 + |y| ^ 4) := by
        have h2 := abs_pow_le_one_add_pow_four y (by norm_num : 2 ≤ 4)
        have hab : |4 * y ^ 2 - 2 * s| ≤ 4 * |y| ^ 2 + 2 * s :=
          (abs_sub _ _).trans (by simp [abs_of_pos hs0])
        nlinarith [pow_nonneg (abs_nonneg y) 4]
      have h2 : |δ| * s ^ (-(5 : ℝ) / 2) * |4 * y ^ 2 - 2 * s| ≤
          |δ| * (4 + 2 * s) * (1 + |y| ^ 4) :=
        calc |δ| * s ^ (-(5 : ℝ) / 2) * |4 * y ^ 2 - 2 * s|
            ≤ |δ| * 1 * ((4 + 2 * s) * (1 + |y| ^ 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr5 (abs_nonneg _)) h1 (abs_nonneg _)
                (by positivity)
          _ = _ := by ring
      rw [show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hpx_o : partialX (regOmega ν δ t) = 0 := funext fun z ↦ partialX_regOmega ν δ t z
  have hpx_p : partialX (regPsi ν δ t) = 0 := funext fun z ↦ partialX_regPsi ν δ t z
  refine ⟨hmem_o, hpx_o ▸ MemLp.zero, ?_, ?_, ?_, ?_, hpx_p ▸ MemLp.zero, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · let g_oy : ℝ → ℝ := fun y ↦ δ * s ^ (-(7 : ℝ) / 2) * (12 * s * y - 8 * y ^ 3) *
      Real.exp (-(y ^ 2) / s)
    refine memLp_reg_indep (partialY (regOmega ν δ t)) g_oy (partialY_regOmega hν δ t)
      (by dsimp only [g_oy]; fun_prop) hc (|δ| * (12 * s + 8)) fun y ↦ ?_
    dsimp only [g_oy]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr7 : s ^ (-(7 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (7 / 2) (by norm_num)
    have h1 : |12 * s * y - 8 * y ^ 3| ≤ (12 * s + 8) * (1 + |y| ^ 4) := by
      have ha1 := abs_pow_le_one_add_pow_four y (by norm_num : 1 ≤ 4)
      have ha3 := abs_pow_le_one_add_pow_four y (by norm_num : 3 ≤ 4)
      have hab : |12 * s * y - 8 * y ^ 3| ≤ 12 * s * |y| + 8 * |y| ^ 3 :=
        (abs_sub _ _).trans (by simp [abs_of_pos hs0])
      nlinarith [pow_nonneg (abs_nonneg y) 4]
    have hcalc : |δ| * s ^ (-(7 : ℝ) / 2) * |12 * s * y - 8 * y ^ 3| ≤
        |δ| * (12 * s + 8) * (1 + |y| ^ 4) :=
      calc |δ| * s ^ (-(7 : ℝ) / 2) * |12 * s * y - 8 * y ^ 3|
          ≤ |δ| * 1 * ((12 * s + 8) * (1 + |y| ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr7 (abs_nonneg _)) h1 (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcalc (Real.exp_pos _).le
  · rw [hpx_o, show partialX (0 : PeriodicStrip → ℝ) = 0 from funext fun _ ↦ partialX_zero _]
    exact MemLp.zero
  · let g_oyy : ℝ → ℝ := fun y ↦ δ * s ^ (-(9 : ℝ) / 2) *
      (12 * s ^ 2 - 48 * s * y ^ 2 + 16 * y ^ 4) * Real.exp (-(y ^ 2) / s)
    refine memLp_reg_indep (partialY (partialY (regOmega ν δ t))) g_oyy
      (partialY_partialY_regOmega hν δ t) (by dsimp only [g_oyy]; fun_prop) hc
      (|δ| * (12 * s ^ 2 + 48 * s + 16)) fun y ↦ ?_
    dsimp only [g_oyy]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr9 : s ^ (-(9 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (9 / 2) (by norm_num)
    have h1 : |12 * s ^ 2 - 48 * s * y ^ 2 + 16 * y ^ 4| ≤
        (12 * s ^ 2 + 48 * s + 16) * (1 + |y| ^ 4) := by
      have ha2 := abs_pow_le_one_add_pow_four y (by norm_num : 2 ≤ 4)
      have hab : |12 * s ^ 2 - 48 * s * y ^ 2 + 16 * y ^ 4| ≤
          12 * s ^ 2 + 48 * s * |y| ^ 2 + 16 * |y| ^ 4 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
          simp [abs_of_pos hs0])) (by simp))
      nlinarith [pow_nonneg (abs_nonneg y) 4]
    have hcalc : |δ| * s ^ (-(9 : ℝ) / 2) * |12 * s ^ 2 - 48 * s * y ^ 2 + 16 * y ^ 4| ≤
        |δ| * (12 * s ^ 2 + 48 * s + 16) * (1 + |y| ^ 4) :=
      calc |δ| * s ^ (-(9 : ℝ) / 2) * |12 * s ^ 2 - 48 * s * y ^ 2 + 16 * y ^ 4|
          ≤ |δ| * 1 * ((12 * s ^ 2 + 48 * s + 16) * (1 + |y| ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr9 (abs_nonneg _)) h1 (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcalc (Real.exp_pos _).le
  · let g_p : ℝ → ℝ := fun y ↦ δ * s ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)
    refine memLp_reg_indep (regPsi ν δ t) g_p (fun _ ↦ rfl) (by dsimp only [g_p]; fun_prop) hc
      |δ| fun y ↦ ?_
    dsimp only [g_p]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr1 : s ^ (-(1 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (1 / 2) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [abs_nonneg δ, pow_nonneg (abs_nonneg y) 4]) (Real.exp_pos _).le
  · let g_py : ℝ → ℝ := fun y ↦ -2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s)
    refine memLp_reg_indep (partialY (regPsi ν δ t)) g_py (partialY_regPsi hν δ t)
      (by dsimp only [g_py]; fun_prop) hc (2 * |δ|) fun y ↦ ?_
    dsimp only [g_py]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr3 : s ^ (-(3 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (3 / 2) (by norm_num)
    have ha1 : |y| ≤ 1 + |y| ^ 4 := by
      simpa only [pow_one] using abs_pow_le_one_add_pow_four y (by norm_num : 1 ≤ 4)
    have hcalc : 2 * |δ| * |y| * s ^ (-(3 : ℝ) / 2) ≤ 2 * |δ| * (1 + |y| ^ 4) :=
      calc 2 * |δ| * |y| * s ^ (-(3 : ℝ) / 2)
          ≤ 2 * |δ| * (1 + |y| ^ 4) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hr3 (by positivity)
              (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcalc (Real.exp_pos _).le
  · rw [hpx_p, show partialX (0 : PeriodicStrip → ℝ) = 0 from funext fun _ ↦ partialX_zero _]
    exact MemLp.zero
  · simpa only [funext (partialY_partialY_regPsi hν δ t)] using hmem_o
  · let g_y2o : ℝ → ℝ := fun y ↦ y ^ 2 * (δ * s ^ (-(5 : ℝ) / 2) * (4 * y ^ 2 - 2 * s) *
      Real.exp (-(y ^ 2) / s))
    refine memLp_reg_indep (fun z : PeriodicStrip ↦ z.2 ^ 2 * regOmega ν δ t z) g_y2o
      (fun _ ↦ rfl) (by dsimp only [g_y2o]; fun_prop) hc (|δ| * (4 + 2 * s)) fun y ↦ ?_
    dsimp only [g_y2o]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr5 : s ^ (-(5 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (5 / 2) (by norm_num)
    have h1 : |y| ^ 2 * |4 * y ^ 2 - 2 * s| ≤ (4 + 2 * s) * (1 + |y| ^ 4) := by
      have h4 : |y| ^ 2 * |y| ^ 2 = |y| ^ 4 := by ring
      have hab : |4 * y ^ 2 - 2 * s| ≤ 4 * |y| ^ 2 + 2 * s :=
        (abs_sub _ _).trans (by simp [abs_of_pos hs0])
      have hle := mul_le_mul_of_nonneg_left hab (pow_nonneg (abs_nonneg y) 2)
      have ha2 := abs_pow_le_one_add_pow_four y (by norm_num : 2 ≤ 4)
      nlinarith [pow_nonneg (abs_nonneg y) 4]
    have hcalc : |y| ^ 2 * (|δ| * s ^ (-(5 : ℝ) / 2) * |4 * y ^ 2 - 2 * s|) ≤
        |δ| * (4 + 2 * s) * (1 + |y| ^ 4) :=
      calc |y| ^ 2 * (|δ| * s ^ (-(5 : ℝ) / 2) * |4 * y ^ 2 - 2 * s|)
          = |δ| * s ^ (-(5 : ℝ) / 2) * (|y| ^ 2 * |4 * y ^ 2 - 2 * s|) := by ring
        _ ≤ |δ| * 1 * ((4 + 2 * s) * (1 + |y| ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr5 (abs_nonneg _)) h1 (by positivity)
              (by positivity)
        _ = _ := by ring
    have hcalc2 := mul_le_mul_of_nonneg_right hcalc (Real.exp_pos (-c * y ^ 2)).le
    simpa only [mul_assoc] using hcalc2
  · simp only [hpx_o, Pi.zero_apply, mul_zero]; exact MemLp.zero
  · let g_v1 : ℝ → ℝ := fun y ↦ -(-2 * δ * y * s ^ (-(3 : ℝ) / 2) * Real.exp (-(y ^ 2) / s))
    refine memLp_reg_indep (fun z : PeriodicStrip ↦ (regVel ν δ t z).1) g_v1
      (fun z ↦ by dsimp only [regVel, g_v1]; rw [perpGrad2D_fst, partialY_regPsi hν δ t z])
      (by dsimp only [g_v1]; fun_prop) hc (2 * |δ|) fun y ↦ ?_
    dsimp only [g_v1]
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      show -(y ^ 2) / s = -c * y ^ 2 by dsimp only [c]; ring]
    have hr3 : s ^ (-(3 : ℝ) / 2) ≤ 1 := by rw [neg_div]; exact hinv_le (3 / 2) (by norm_num)
    have ha1 : |y| ≤ 1 + |y| ^ 4 := by
      simpa only [pow_one] using abs_pow_le_one_add_pow_four y (by norm_num : 1 ≤ 4)
    have hcalc : 2 * |δ| * |y| * s ^ (-(3 : ℝ) / 2) ≤ 2 * |δ| * (1 + |y| ^ 4) :=
      calc 2 * |δ| * |y| * s ^ (-(3 : ℝ) / 2)
          ≤ 2 * |δ| * (1 + |y| ^ 4) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hr3 (by positivity)
              (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hcalc (Real.exp_pos _).le

private lemma isPoiseuilleL2Regularity_reg {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    IsPoiseuilleL2Regularity (regOmega ν δ) (regPsi ν δ) (regVel ν δ) := by
  rw [isPoiseuilleL2Regularity_iff]
  refine ⟨fun t ht ↦ isPoiseuilleL2Regularity_reg_slice hν δ ht, fun T _ ↦ ?_⟩
  let S_T : ℝ := 1 + 4 * ν * T
  have hS_T : 0 < S_T := by positivity
  let cT : ℝ := S_T⁻¹
  have hcT : 0 < cT := inv_pos.mpr hS_T
  let C : ℝ := max (ν * |δ| * (12 * S_T ^ 2 + 48 * S_T + 16))
    (max (|δ| * (12 * S_T + 8)) (2 * |δ|))
  refine ⟨fun z ↦ C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2),
    memLp_strip_poly_exp hcT C 4, fun s hs z ↦ ?_⟩
  have hs1 : 1 ≤ regHeatScale ν s := by
    rw [regHeatScale_eq_of_nonneg ν hs.1]; nlinarith [hs.1, hν]
  have hsT : regHeatScale ν s ≤ S_T := by
    rw [regHeatScale_eq_of_nonneg ν hs.1]; dsimp only [S_T]; nlinarith [hs.2, hν]
  have hexp : Real.exp (-(z.2 ^ 2) / regHeatScale ν s) ≤ Real.exp (-cT * z.2 ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_mul, neg_le_neg_iff, div_eq_mul_inv, mul_comm cT]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (regHeatScale_pos hν s) hsT) (sq_nonneg z.2)
  have hinv_le : ∀ p : ℝ, 0 ≤ p → (regHeatScale ν s) ^ (-p) ≤ 1 := fun p hp ↦
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hC1 : ν * |δ| * (12 * S_T ^ 2 + 48 * S_T + 16) ≤ C := le_max_left _ _
  have hC2 : |δ| * (12 * S_T + 8) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 2 * |δ| ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdt_s : |partialT (regOmega ν δ) s z| ≤
      C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
    have hpde := (isPoiseuillePerturbationSolution_reg hν δ).2.2.1 s hs.1 z
    have hpx_o : partialX (regOmega ν δ s) z = 0 := partialX_regOmega ν δ s z
    have hpx_p : partialX (regPsi ν δ s) z = 0 := partialX_regPsi ν δ s z
    have hadv : advect2D (regVel ν δ s) (regOmega ν δ s) z = 0 := by
      simp only [advect2D_def, regVel, perpGrad2D_snd, hpx_o, hpx_p, zero_mul, mul_zero,
        add_zero]
    have hlap_o : laplacian2D (regOmega ν δ s) z =
        partialY (partialY (regOmega ν δ s)) z := by
      rw [laplacian2D_def, show partialX (regOmega ν δ s) = 0 from
        funext fun p ↦ partialX_regOmega ν δ s p, partialX_zero, zero_add]
    have heq : partialT (regOmega ν δ) s z = ν * partialY (partialY (regOmega ν δ s)) z := by
      rw [← hlap_o]; rw [hpx_o, hpx_p, hadv] at hpde; linarith
    rw [heq, partialY_partialY_regOmega hν, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hν,
      abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos (regHeatScale_pos hν s) _)]
    have h1 : |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 + 16 * z.2 ^ 4| ≤
        (12 * S_T ^ 2 + 48 * S_T + 16) * (1 + |z.2| ^ 4) := by
      have ha2 := abs_pow_le_one_add_pow_four z.2 (by norm_num : 2 ≤ 4)
      have h2 : regHeatScale ν s ^ 2 ≤ S_T ^ 2 :=
        pow_le_pow_left₀ (regHeatScale_pos hν s).le hsT 2
      have hab : |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 +
            16 * z.2 ^ 4| ≤
          12 * regHeatScale ν s ^ 2 + 48 * regHeatScale ν s * |z.2| ^ 2 + 16 * |z.2| ^ 4 :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
          simp [abs_of_pos (regHeatScale_pos hν s)])) (by simp))
      nlinarith [pow_nonneg (abs_nonneg z.2) 4, pow_nonneg (abs_nonneg z.2) 2]
    have hr9 : (regHeatScale ν s) ^ (-(9 : ℝ) / 2) ≤ 1 := by
      rw [neg_div]; exact hinv_le (9 / 2) (by norm_num)
    have hpre_le : ν * (|δ| * (regHeatScale ν s) ^ (-(9 : ℝ) / 2) *
          |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 + 16 * z.2 ^ 4|) ≤
        ν * |δ| * 1 * ((12 * S_T ^ 2 + 48 * S_T + 16) * (1 + |z.2| ^ 4)) :=
      calc ν * (|δ| * (regHeatScale ν s) ^ (-(9 : ℝ) / 2) *
            |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 + 16 * z.2 ^ 4|)
          ≤ ν * (|δ| * 1 * ((12 * S_T ^ 2 + 48 * S_T + 16) * (1 + |z.2| ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hr9 (abs_nonneg δ)) h1 (abs_nonneg _)
                (by positivity)) hν.le
        _ = _ := by ring
    calc ν * (|δ| * (regHeatScale ν s) ^ (-(9 : ℝ) / 2) *
          |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 + 16 * z.2 ^ 4| *
          Real.exp (-(z.2 ^ 2) / regHeatScale ν s))
        = ν * (|δ| * (regHeatScale ν s) ^ (-(9 : ℝ) / 2) *
            |12 * regHeatScale ν s ^ 2 - 48 * regHeatScale ν s * z.2 ^ 2 + 16 * z.2 ^ 4|) *
            Real.exp (-(z.2 ^ 2) / regHeatScale ν s) := by ring
      _ ≤ (ν * |δ| * 1 * ((12 * S_T ^ 2 + 48 * S_T + 16) * (1 + |z.2| ^ 4))) *
            Real.exp (-cT * z.2 ^ 2) :=
          mul_le_mul hpre_le hexp (Real.exp_pos _).le (by positivity)
      _ ≤ C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
          rw [show ν * |δ| * 1 * ((12 * S_T ^ 2 + 48 * S_T + 16) * (1 + |z.2| ^ 4)) =
              (ν * |δ| * (12 * S_T ^ 2 + 48 * S_T + 16)) * (1 + |z.2| ^ 4) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC1 (by positivity)) (Real.exp_pos _).le
  have hdx_s : |partialX (regOmega ν δ s) z| ≤
      C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
    rw [partialX_regOmega ν δ s z, abs_zero]
    exact mul_nonneg (mul_nonneg hC_nn (by positivity)) (Real.exp_pos _).le
  have hdy_s : |partialY (regOmega ν δ s) z| ≤
      C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
    rw [partialY_regOmega hν, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos (regHeatScale_pos hν s) _)]
    have ha1 := abs_pow_le_one_add_pow_four z.2 (by norm_num : 1 ≤ 4)
    have ha3 := abs_pow_le_one_add_pow_four z.2 (by norm_num : 3 ≤ 4)
    have h1 : |12 * regHeatScale ν s * z.2 - 8 * z.2 ^ 3| ≤
        (12 * S_T + 8) * (1 + |z.2| ^ 4) := by
      have hab : |12 * regHeatScale ν s * z.2 - 8 * z.2 ^ 3| ≤
          12 * regHeatScale ν s * |z.2| + 8 * |z.2| ^ 3 :=
        (abs_sub _ _).trans (by simp [abs_of_pos (regHeatScale_pos hν s)])
      nlinarith [pow_nonneg (abs_nonneg z.2) 4, abs_nonneg z.2]
    have hr7 : (regHeatScale ν s) ^ (-(7 : ℝ) / 2) ≤ 1 := by
      rw [neg_div]; exact hinv_le (7 / 2) (by norm_num)
    calc |δ| * (regHeatScale ν s) ^ (-(7 : ℝ) / 2) *
          |12 * regHeatScale ν s * z.2 - 8 * z.2 ^ 3| *
          Real.exp (-(z.2 ^ 2) / regHeatScale ν s)
        ≤ (|δ| * 1 * ((12 * S_T + 8) * (1 + |z.2| ^ 4))) * Real.exp (-cT * z.2 ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr7 (abs_nonneg _)) h1
            (abs_nonneg _) (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ ≤ C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
          rw [show |δ| * 1 * ((12 * S_T + 8) * (1 + |z.2| ^ 4)) =
              (|δ| * (12 * S_T + 8)) * (1 + |z.2| ^ 4) by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2 (by positivity)) (Real.exp_pos _).le
  have hu1_s : |(regVel ν δ s z).1| ≤
      C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
    dsimp only [regVel]
    rw [perpGrad2D_fst, partialY_regPsi hν, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos (regHeatScale_pos hν s) _)]
    have ha1 : |z.2| ≤ 1 + |z.2| ^ 4 := by
      simpa only [pow_one] using abs_pow_le_one_add_pow_four z.2 (by norm_num : 1 ≤ 4)
    have hr3 : (regHeatScale ν s) ^ (-(3 : ℝ) / 2) ≤ 1 := by
      rw [neg_div]; exact hinv_le (3 / 2) (by norm_num)
    calc 2 * |δ| * |z.2| * (regHeatScale ν s) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(z.2 ^ 2) / regHeatScale ν s)
        ≤ (2 * |δ| * (1 + |z.2| ^ 4) * 1) * Real.exp (-cT * z.2 ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by positivity)) hr3
            (by positivity) (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ ≤ C * (1 + |z.2| ^ 4) * Real.exp (-cT * z.2 ^ 2) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC3 (by positivity)) (Real.exp_pos _).le
  exact ⟨hdt_s, hdx_s, hdy_s, hu1_s⟩

/-- Non-vacuity witness for `IsPoiseuilleL2Regularity` and `theorem_4_1_classical`: for every
viscosity $\nu \in (0, 1)$ and $\varepsilon_0 > 0$, there exists an explicit nontrivial smooth
solution $(\omega, \psi, u)$ of `IsPoiseuillePerturbationSolution ν ω ψ u` satisfying
`IsPoiseuilleL2Regularity ω ψ u`, nonzero initial data in `StripL2`, and small initial norm
$\|u_s(0)\|_{L^2} + \|\omega(0)\|_{L^2} \le \mathrm{transitionThreshold}\;\varepsilon_0\;\nu$. -/
theorem exists_nontrivial_isPoiseuilleL2Regularity {ν : ℝ} (hν0 : 0 < ν) (_hν1 : ν < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ω ψ : ℝ → PeriodicStrip → ℝ) (u : ℝ → PeriodicStrip → ℝ × ℝ) (ωL2 u_sL2 : ℝ → StripL2),
      IsPoiseuillePerturbationSolution ν ω ψ u ∧
      IsPoiseuilleL2Regularity ω ψ u ∧
      (∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t) ∧
      (∀ t : ℝ, 0 ≤ t →
        (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1) ∧
      ωL2 0 ≠ 0 ∧ u_sL2 0 ≠ 0 ∧
      ‖u_sL2 0‖ + ‖ωL2 0‖ ≤ transitionThreshold ε₀ ν := by
  have h1 := (isPoiseuilleL2Regularity_iff _ _ _).mp (isPoiseuilleL2Regularity_reg hν0 1)
  let ω₁L2 : ℝ → StripL2 := fun t ↦ if ht : 0 ≤ t then (h1.1 t ht).1.toLp (regOmega ν 1 t) else 0
  let u₁L2 : ℝ → StripL2 := fun t ↦
    if ht : 0 ≤ t then projZeroL2 ((h1.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.toLp
      (fun z ↦ (regVel ν 1 t z).1)) else 0
  have hω₁_nz : ω₁L2 0 ≠ 0 := by
    intro h0
    have hae : regOmega ν 1 0 =ᵐ[volume] (0 : PeriodicStrip → ℝ) :=
      ((h1.1 0 le_rfl).1.coeFn_toLp.symm.trans (by
        have heq : (ω₁L2 0 : PeriodicStrip → ℝ) =ᵐ[volume] (0 : PeriodicStrip → ℝ) := by
          rw [h0]; exact Lp.coeFn_zero ℝ 2 volume
        simpa only [ω₁L2, dite_eq_left le_rfl] using heq))
    have hcont : Continuous (regOmega ν 1 0) := by
      have heq : regOmega ν 1 0 = fun z : PeriodicStrip ↦
          1 * (regHeatScale ν 0) ^ (-(5 : ℝ) / 2) * (4 * z.2 ^ 2 - 2 * regHeatScale ν 0) *
            Real.exp (-(z.2 ^ 2) / regHeatScale ν 0) := rfl
      rw [heq]; fun_prop
    have heq0 : regOmega ν 1 0 (0, 0) = 0 :=
      congrFun (Continuous.ae_eq_iff_eq volume hcont continuous_const |>.mp hae) (0, 0)
    simp [regOmega, regHeatScale_eq_of_nonneg ν le_rfl] at heq0
  have hu₁_nz : u₁L2 0 ≠ 0 := by
    intro h0
    have hproj_eq : (u₁L2 0 : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (regVel ν 1 0 z).1 := by
      have hind : ∀ z : PeriodicStrip, (regVel ν 1 0 z).1 =
          2 * z.2 * (regHeatScale ν 0) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(z.2 ^ 2) / regHeatScale ν 0) := fun z ↦ by
        dsimp only [regVel]; rw [perpGrad2D_fst, partialY_regPsi hν0]; ring
      have hpz : projZero (fun z ↦ (regVel ν 1 0 z).1) = fun z ↦ (regVel ν 1 0 z).1 :=
        funext fun z ↦ by
          rw [projZero_def]
          simp_rw [hind]
          rw [integral_torus2Pi_const, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
      simpa only [u₁L2, dite_eq_left le_rfl, hpz] using
        coeFn_projZeroL2_toLp (h1.1 0 le_rfl).2.2.2.2.2.2.2.2.2.2.2.2
    have hae : (fun z ↦ (regVel ν 1 0 z).1) =ᵐ[volume] (0 : PeriodicStrip → ℝ) :=
      hproj_eq.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 volume)
    have hcont : Continuous (fun z : PeriodicStrip ↦ (regVel ν 1 0 z).1) := by
      have hind : (fun z : PeriodicStrip ↦ (regVel ν 1 0 z).1) = fun z ↦
          2 * z.2 * (regHeatScale ν 0) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(z.2 ^ 2) / regHeatScale ν 0) := funext fun z ↦ by
          dsimp only [regVel]; rw [perpGrad2D_fst, partialY_regPsi hν0]; ring
      rw [hind]; fun_prop
    have heq0 : (regVel ν 1 0 (0, 1)).1 = 0 :=
      congrFun (Continuous.ae_eq_iff_eq volume hcont continuous_const |>.mp hae) (0, 1)
    have hval : (regVel ν 1 0 (0, 1)).1 = 2 * Real.exp (-1) := by
      dsimp only [regVel]
      rw [perpGrad2D_fst, partialY_regPsi hν0, regHeatScale_eq_of_nonneg ν le_rfl]
      norm_num
    rw [hval] at heq0
    exact (mul_pos (by norm_num) (Real.exp_pos _)).ne' heq0
  let E₀ : ℝ := transitionThreshold ε₀ ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos hε₀ hν0
  let δ : ℝ := E₀ / (‖u₁L2 0‖ + ‖ω₁L2 0‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  let ωL2 : ℝ → StripL2 := fun t ↦ δ • ω₁L2 t
  let u_sL2 : ℝ → StripL2 := fun t ↦ δ • u₁L2 t
  have hω_scale : ∀ t z, regOmega ν δ t z = δ * regOmega ν 1 t z := fun t z ↦ by
    simp only [regOmega]; ring
  have hu_scale : ∀ t z, (regVel ν δ t z).1 = δ * (regVel ν 1 t z).1 := fun t z ↦ by
    dsimp only [regVel]
    rw [perpGrad2D_fst, perpGrad2D_fst, partialY_regPsi hν0, partialY_regPsi hν0]; ring
  refine ⟨regOmega ν δ, regPsi ν δ, regVel ν δ, ωL2, u_sL2,
    isPoiseuillePerturbationSolution_reg hν0 δ, isPoiseuilleL2Regularity_reg hν0 δ,
    fun t ht ↦ ?_, fun t ht ↦ ?_, smul_ne_zero hδ_pos.ne' hω₁_nz, smul_ne_zero hδ_pos.ne' hu₁_nz,
    ?_⟩
  · filter_upwards [Lp.coeFn_smul δ (ω₁L2 t), (h1.1 t ht).1.coeFn_toLp] with z hsm hto
    dsimp only [ωL2, ω₁L2] at hsm ⊢
    rw [dite_eq_left ht] at hsm ⊢
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto, hω_scale]
  · have hproj_eq : ∀ s : PeriodicStrip, (vecProjZero (regVel ν δ t) s).1 =
        δ * (vecProjZero (regVel ν 1 t) s).1 := fun s ↦ by
      simp only [vecProjZero_fst, projZero_def]
      simp_rw [hu_scale]; rw [integral_const_mul]; ring
    filter_upwards [Lp.coeFn_smul δ (u₁L2 t),
      coeFn_projZeroL2_toLp (h1.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2] with z hsm hto
    dsimp only [u_sL2, u₁L2] at hsm ⊢
    rw [dite_eq_left ht] at hsm ⊢
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto, hproj_eq, vecProjZero_fst]
  · rw [show ‖u_sL2 0‖ + ‖ωL2 0‖ = δ * (‖u₁L2 0‖ + ‖ω₁L2 0‖) by
        dsimp only [u_sL2, ωL2]
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le]; ring]
    dsimp only [δ]
    rw [div_mul_comm]
    refine mul_le_of_le_one_left hE₀_pos.le ((div_le_one (by positivity)).mpr (by linarith))

end Papers.arxiv_2108_11602
