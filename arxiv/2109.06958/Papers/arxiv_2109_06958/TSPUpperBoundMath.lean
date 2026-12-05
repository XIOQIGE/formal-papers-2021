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

public import Papers.arxiv_2109_06958.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Analytical Upper Bound `< 0.92117` for the 1-Strip-With-Swap Heuristic

This module establishes the certified analytical upper bound underlying `tspBeta < betaUpper`
(`β < 0.92117`):
- For a strip of width `w = 7 / 4`, the limiting 1-strip expected edge length
  `stripMeanExp = E[√(X² + Y²)]` (`X ~ Exp(w)`, `Y = |U₁ - U₂|` with `U_i ~ Unif[0, w]`) is
  upper-bounded by a 12-wedge rational secant approximation (`≤ 0.922650`).
- A local 2-bin 4-point swap on disjoint 3-edge blocks saves at least `swapSavingExp ≥ 0.002065`
  per edge.
- Combining both via alternating Taylor series bounds for `exp(-z)` certifies
  `stripMeanExp - swapSavingExp < betaUpper` (`0.920585 < 0.92117`).

## Main definitions

- `stripW`: strip width `7 / 4`.
- `stripMeanExp`: limiting 1-strip expected edge length `E[√(X² + Y²)]`.
- `swapSavingExp`: limiting per-edge expected saving from the 2-bin 4-point block swap.

## Main results

- `stripMeanExp_sub_swapSavingExp_lt_betaUpper`: `stripMeanExp - swapSavingExp < betaUpper`.
-/

open Filter MeasureTheory Topology

public section

namespace Papers.arxiv_2109_06958

section AnalyticUpperBound

/-- Strip width parameter `w = 7 / 4 = 1.75`. -/
noncomputable def stripW : ℝ := 7 / 4

theorem stripW_eq : stripW = 7 / 4 := by rw [stripW]

theorem stripW_pos : 0 < stripW := by rw [stripW_eq]; norm_num

/-- Truncated alternating Taylor sum `∑_{j < m} (-t)^j / j!` for `exp(-t)`. -/
private noncomputable def expNegSum (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-t) ^ j / (j.factorial : ℝ)

private theorem hasDerivAt_expNegSum (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ expNegSum (m + 1) x) (-expNegSum m t) t := by
  induction m with
  | zero =>
    have hEq : (fun x : ℝ ↦ expNegSum 1 x) = fun _ ↦ 1 := by
      ext x; simp [expNegSum]
    rw [hEq]
    simpa [expNegSum] using hasDerivAt_const t (1 : ℝ)
  | succ m ih =>
    have hEq : (fun x : ℝ ↦ expNegSum (m + 2) x) =
        fun x ↦ expNegSum (m + 1) x + (-x) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      ext x; simp [expNegSum, Finset.sum_range_succ]
    rw [hEq]
    have hterm : HasDerivAt (fun x : ℝ ↦ (-x) ^ (m + 1) / ((m + 1).factorial : ℝ))
        (-((-t) ^ m / (m.factorial : ℝ))) t := by
      have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
      have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (-t) ^ m * (-1)) t := by
        have hp := hneg.fun_pow (m + 1)
        rw [Nat.add_sub_cancel] at hp
        exact hp
      convert hpow.div_const ((m + 1).factorial : ℝ) using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    convert ih.add hterm using 1
    simp only [expNegSum, Finset.sum_range_succ]
    ring

private theorem expNegSum_bounds (m : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t →
      (Even m → Real.exp (-t) ≤ expNegSum (m + 1) t) ∧
      (Odd m → expNegSum (m + 1) t ≤ Real.exp (-t)) := by
  induction m with
  | zero =>
    intro t ht
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    have h1 : expNegSum 1 t = 1 := by simp [expNegSum]
    rw [h1, Real.exp_le_one_iff]
    linarith
  | succ m ih =>
    intro t ht
    constructor
    · intro heven
      have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hdiff_le : ∀ x ∈ Set.Icc (0 : ℝ) t,
          0 ≤ (Real.exp (-x) - expNegSum (m + 1) x) := fun x hx ↦ by
        linarith [(ih hx.1).2 hodd]
      let g : ℝ → ℝ := fun x ↦ expNegSum (m + 2) x - Real.exp (-x)
      have hg0 : g 0 = 0 := by
        dsimp only [g, expNegSum]
        rw [Finset.sum_range_succ', neg_zero, Real.exp_zero]
        simp [zero_pow (Nat.succ_ne_zero _)]
      have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt g (Real.exp (-x) - expNegSum (m + 1) x) x := fun x _ ↦ by
        have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
          simpa [mul_comm] using (hasDerivAt_id x).neg.exp
        convert (hasDerivAt_expNegSum (m + 1) x).sub he using 1; ring
      have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_deriv x (interior_subset hx)).deriv]
            exact hdiff_le x (interior_subset hx))
      have hge := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [hg0] at hge
      dsimp only [g] at hge; linarith
    · intro hodd
      have heven : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hdiff_le : ∀ x ∈ Set.Icc (0 : ℝ) t,
          0 ≤ (expNegSum (m + 1) x - Real.exp (-x)) := fun x hx ↦ by
        linarith [(ih hx.1).1 heven]
      let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - expNegSum (m + 2) x
      have hg0 : g 0 = 0 := by
        dsimp only [g, expNegSum]
        rw [Finset.sum_range_succ', neg_zero, Real.exp_zero]
        simp [zero_pow (Nat.succ_ne_zero _)]
      have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt g (expNegSum (m + 1) x - Real.exp (-x)) x := fun x _ ↦ by
        have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
          simpa [mul_comm] using (hasDerivAt_id x).neg.exp
        convert he.sub (hasDerivAt_expNegSum (m + 1) x) using 1; ring
      have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_deriv x (interior_subset hx)).deriv]
            exact hdiff_le x (interior_subset hx))
      have hge := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [hg0] at hge
      dsimp only [g] at hge; linarith

private theorem exp_neg_le_of_sum_ge {z ub : ℝ} (hz : 0 ≤ z) (hub : 0 < ub) (m : ℕ)
    (h : 1 ≤ ub * ∑ j ∈ Finset.range m, z ^ j / (j.factorial : ℝ)) :
    Real.exp (-z) ≤ ub := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos z)]
  have hs := Real.sum_le_exp_of_nonneg hz m
  nlinarith

/-- Elementary secant-wedge inequality: if `0 ≤ b ≤ 1` and `(a + b m)^2 ≥ 1 + m^2` at `m0 ≤ m1`,
then `√(x^2 + y^2) ≤ a x + b y` on the wedge `m0 x ≤ y ≤ m1 x` (`x, y ≥ 0`). -/
private theorem sqrt_sq_add_sq_le_wedge {m0 m1 a b x y : ℝ} (hm : m0 < m1) (ha : 0 ≤ a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : 1 + m0 ^ 2 ≤ (a + b * m0) ^ 2) (h1 : 1 + m1 ^ 2 ≤ (a + b * m1) ^ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : m0 * x ≤ y) (hhi : y ≤ m1 * x) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ a * x + b * y := by
  rw [Real.sqrt_le_left (by positivity)]
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := by linarith
    subst hy0; norm_num
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    set m : ℝ := y / x
    have hm_lo : m0 ≤ m := (le_div_iff₀ hxp).mpr hlo
    have hm_hi : m ≤ m1 := (div_le_iff₀ hxp).mpr hhi
    have hid : (m1 - m0) * ((a + b * m) ^ 2 - (1 + m ^ 2)) =
        (m1 - m) * ((a + b * m0) ^ 2 - (1 + m0 ^ 2)) +
        (m - m0) * ((a + b * m1) ^ 2 - (1 + m1 ^ 2)) +
        (1 - b ^ 2) * (m1 - m0) * (m1 - m) * (m - m0) := by ring
    have hq_nn : 0 ≤ (a + b * m) ^ 2 - (1 + m ^ 2) := by
      have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
      have hrhs : 0 ≤ (m1 - m) * ((a + b * m0) ^ 2 - (1 + m0 ^ 2)) +
          (m - m0) * ((a + b * m1) ^ 2 - (1 + m1 ^ 2)) +
          (1 - b ^ 2) * (m1 - m0) * (m1 - m) * (m - m0) := by
        have ht1 : 0 ≤ (m1 - m) * ((a + b * m0) ^ 2 - (1 + m0 ^ 2)) :=
          mul_nonneg (by linarith) (by linarith)
        have ht2 : 0 ≤ (m - m0) * ((a + b * m1) ^ 2 - (1 + m1 ^ 2)) :=
          mul_nonneg (by linarith) (by linarith)
        have ht3 : 0 ≤ (1 - b ^ 2) * (m1 - m0) * (m1 - m) * (m - m0) := by
          have : 0 ≤ m1 - m0 := by linarith
          have : 0 ≤ m1 - m := by linarith
          have : 0 ≤ m - m0 := by linarith
          positivity
        linarith
      nlinarith
    have hmul := mul_nonneg (sq_nonneg x) hq_nn
    have hEq : x ^ 2 * ((a + b * m) ^ 2 - (1 + m ^ 2)) = (a * x + b * y) ^ 2 - (x ^ 2 + y ^ 2) := by
      dsimp only [m]; field_simp [hxp.ne']
    rw [hEq] at hmul; linarith

/-- Top-wedge bound: if `a ≥ 0` and `(a + mK)^2 ≥ 1 + mK^2`, then `√(x^2 + y^2) ≤ a x + y` for
`y ≥ mK x` (`x, y ≥ 0`). -/
private theorem sqrt_sq_add_sq_le_top_wedge {mK a x y : ℝ} (ha : 0 ≤ a)
    (hK : 1 + mK ^ 2 ≤ (a + mK) ^ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : mK * x ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ a * x + y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (a * x + y) ^ 2 - (x ^ 2 + y ^ 2) = (a ^ 2 - 1) * x ^ 2 + 2 * a * x * y := by ring
  have h2 : ((a + mK) ^ 2 - (1 + mK ^ 2)) * x ^ 2 = (a ^ 2 - 1) * x ^ 2 + 2 * a * mK * x ^ 2 := by
    ring
  have h3 : 2 * a * mK * x ^ 2 ≤ 2 * a * x * y := by
    have : mK * x ^ 2 ≤ x * y := by nlinarith
    nlinarith
  have h4 : 0 ≤ ((a + mK) ^ 2 - (1 + mK ^ 2)) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  linarith

/-- Elementary exponential moment integrals `I_k(α) = ∫_0^w y^k exp(-α y) dy` for `k = 0, 1, 2`. -/
private theorem integral_exp_Icc_moments {α w : ℝ} (hα : 0 < α) :
    (∫ y in (0 : ℝ)..w, Real.exp (-α * y) = (1 - Real.exp (-α * w)) / α) ∧
    (∫ y in (0 : ℝ)..w, y * Real.exp (-α * y) =
      (1 - (1 + α * w) * Real.exp (-α * w)) / α ^ 2) ∧
    (∫ y in (0 : ℝ)..w, y ^ 2 * Real.exp (-α * y) =
      (2 - (2 + 2 * α * w + (α * w) ^ 2) * Real.exp (-α * w)) / α ^ 3) := by
  have he : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * y)) y :=
    fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) y := by
        simpa using (hasDerivAt_id y).const_mul (-α)
      convert h1.exp using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-α * t) / α) (Real.exp (-α * y)) y := fun y _ ↦ by
      convert (he y).neg.div_const α using 1; field_simp [hα.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun t : ℝ ↦ -(1 + α * t) * Real.exp (-α * t) / α ^ 2)
          (y * Real.exp (-α * y)) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(1 + α * t)) (-α) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + α * t) α y := by
          simpa using ((hasDerivAt_id y).const_mul α).const_add 1
        exact h1.neg
      convert (hlin.mul (he y)).div_const (α ^ 2) using 1
      field_simp [hα.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [mul_zero, add_zero, Real.exp_zero, mul_one]; ring
  · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun t : ℝ ↦ -(2 + 2 * α * t + (α * t) ^ 2) * Real.exp (-α * t) / α ^ 3)
          (y ^ 2 * Real.exp (-α * y)) y := fun y _ ↦ by
      have hq : HasDerivAt (fun t : ℝ ↦ -(2 + 2 * α * t + (α * t) ^ 2))
          (-(2 * α + 2 * α ^ 2 * y)) y := by
        have ha : HasDerivAt (fun t : ℝ ↦ 2 + 2 * α * t) (2 * α) y := by
          simpa using ((hasDerivAt_id y).const_mul (2 * α)).const_add 2
        have hb : HasDerivAt (fun t : ℝ ↦ (α * t) ^ 2) (2 * α ^ 2 * y) y := by
          have h0 : HasDerivAt (fun t : ℝ ↦ α * t) α y := by
            simpa using (hasDerivAt_id y).const_mul α
          convert h0.pow 2 using 1; ring
        convert (ha.add hb).neg using 1
      convert (hq.mul (he y)).div_const (α ^ 3) using 1
      field_simp [hα.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.exp_zero, mul_one]; ring

/-- Exponential `X ~ Exp(w)` truncated moments on `[0, b]` (`b ≥ 0`). -/
private theorem integral_exp_x_Ioo {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) :
    (∫ x in Set.Ioo (0 : ℝ) b, w * Real.exp (-w * x) = 1 - Real.exp (-w * b)) ∧
    (∫ x in Set.Ioo (0 : ℝ) b, x * (w * Real.exp (-w * x)) =
      (1 - (1 + w * b) * Real.exp (-w * b)) / w) := by
  have hm := integral_exp_Icc_moments (w := b) hw
  constructor
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_const_mul, hm.1]
    field_simp [hw.ne']
  · have hEq : (fun x : ℝ ↦ x * (w * Real.exp (-w * x))) = fun x ↦ w * (x * Real.exp (-w * x)) := by
      ext x; ring
    rw [hEq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_const_mul, hm.2.1]
    field_simp [hw.ne']

private theorem integrableOn_x_mul_exp_Ioi {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun x : ℝ ↦ x * (w * Real.exp (-w * x))) (Set.Ioi 0) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(w / 2) * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine (h1.const_mul 2).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : w * x / 2 ≤ Real.exp (w * x / 2) := by
    linarith [Real.add_one_le_exp (w * x / 2)]
  have hsplit : Real.exp (-w * x) = Real.exp (-(w / 2) * x) * Real.exp (-(w * x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, Real.exp_neg]
  have hpos : 0 < Real.exp (w * x / 2) := Real.exp_pos _
  have hle1 : (w * x) * (Real.exp (w * x / 2))⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * (w * (Real.exp (-(w / 2) * x) * (Real.exp (w * x / 2))⁻¹))
      = Real.exp (-(w / 2) * x) * ((w * x) * (Real.exp (w * x / 2))⁻¹) := by ring
    _ ≤ Real.exp (-(w / 2) * x) * 2 :=
        mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.exp_pos _))
    _ = 2 * Real.exp (-(w / 2) * x) := mul_comm _ _

/-- Full exponential `X ~ Exp(w)` moments on `(0, ∞)`. -/
private theorem integral_exp_x_Ioi {w : ℝ} (hw : 0 < w) :
    (∫ x in Set.Ioi (0 : ℝ), w * Real.exp (-w * x) = 1) ∧
    (∫ x in Set.Ioi (0 : ℝ), x * (w * Real.exp (-w * x)) = 1 / w) := by
  have he : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-w * t)) (w * Real.exp (-w * x)) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -w * t) (-w) x := by
        simpa using (hasDerivAt_id x).const_mul (-w)
      convert h1.exp.neg using 1; ring
  have hlim0 : Tendsto (fun t : ℝ ↦ -Real.exp (-w * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-w * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hw))
    simpa using h1.neg
  have hint0 : IntegrableOn (fun x : ℝ ↦ w * Real.exp (-w * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul w
  have hval0 : ∫ x in Set.Ioi (0 : ℝ), w * Real.exp (-w * x) = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ he x) hint0 hlim0
    simpa using h
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 + w * t) * Real.exp (-w * t) / w)
      (x * (w * Real.exp (-w * x))) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 + w * t)) (-w) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + w * t) w x := by
        simpa using ((hasDerivAt_id x).const_mul w).const_add 1
      exact h1.neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-w * t)) (-w * Real.exp (-w * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -w * t) (-w) x := by
        simpa using (hasDerivAt_id x).const_mul (-w)
      convert h1.exp using 1; ring
    convert (hlin.mul hexp).div_const w using 1
    field_simp [hw.ne']; ring
  have hlim1 : Tendsto (fun t : ℝ ↦ -(1 + w * t) * Real.exp (-w * t) / w) atTop (𝓝 0) := by
    have hdom : ∀ᶠ t : ℝ in atTop,
        ‖-(1 + w * t) * Real.exp (-w * t) / w‖ ≤ (2 / w ^ 3 + 2 / w ^ 2) / t := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.norm_of_nonneg (le_of_lt hw),
        show -w * t = -(w * t) by ring, Real.exp_neg]
      have hexp2 : (w * t) ^ 2 / 2 ≤ Real.exp (w * t) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ w * t) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith [show 0 ≤ w * t by positivity]
      have hpos_e : 0 < Real.exp (w * t) := Real.exp_pos _
      rw [show (1 + w * t) * (Real.exp (w * t))⁻¹ / w = (1 + w * t) / (Real.exp (w * t) * w) by
        field_simp [hpos_e.ne', hw.ne'], div_le_div_iff₀ (mul_pos hpos_e hw) ht0]
      have hkey : (1 + w * t) * t ≤ (2 / w ^ 3 + 2 / w ^ 2) * (((w * t) ^ 2 / 2) * w) := by
        have hrhs : (2 / w ^ 3 + 2 / w ^ 2) * (((w * t) ^ 2 / 2) * w) = t ^ 2 + w * t ^ 2 := by
          field_simp [hw.ne']
        rw [hrhs]
        have h1 : t ≤ t ^ 2 := by nlinarith
        nlinarith
      exact hkey.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp2 (le_of_lt hw)) (by positivity))
    refine squeeze_zero_norm' hdom ?_
    have h0 := tendsto_inv_atTop_zero.const_mul (2 / w ^ 3 + 2 / w ^ 2)
    rw [mul_zero] at h0
    exact h0.congr fun t ↦ (div_eq_mul_inv (2 / w ^ 3 + 2 / w ^ 2) t).symm
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * (w * Real.exp (-w * x))) (Set.Ioi 0) volume :=
    integrableOn_x_mul_exp_Ioi hw
  have hval1 : ∫ x in Set.Ioi (0 : ℝ), x * (w * Real.exp (-w * x)) = 1 / w := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hd1 x) hint1 hlim1
    simp only [mul_zero, add_zero, Real.exp_zero, mul_one, neg_div, sub_neg_eq_add, zero_add] at h
    exact h
  exact ⟨hval0, hval1⟩

/-- Limiting 1-strip expected edge length at strip width `w = 7 / 4`. -/
noncomputable def stripMeanExp : ℝ :=
  ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
    ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x))

/-- Limiting per-edge expected saving of the 2-bin 4-point block swap at strip width `w = 7 / 4`. -/
noncomputable def swapSavingExp : ℝ :=
  (4 / 243 : ℝ) *
    (((7 / 6 : ℝ) ^ 2 *
        ((1 - Real.exp (-stripW * (1 / 2))) / (259 / 100) +
          (Real.exp (-stripW * (1 / 2)) - Real.exp (-stripW * (3 / 2))) / (392 / 100))) *
      (1 - Real.exp (-stripW * (2 / 5))) -
      ((1 / stripW) * (1 - Real.exp (-stripW * (2 / 5))) -
        (2 / 5) * Real.exp (-stripW * (2 / 5))))

theorem stripMeanExp_eq : stripMeanExp =
    ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
      ∫ x in Set.Ioi (0 : ℝ),
        Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)) := by
  rw [stripMeanExp]

theorem swapSavingExp_eq : swapSavingExp =
    (4 / 243 : ℝ) *
      (((7 / 6 : ℝ) ^ 2 *
          ((1 - Real.exp (-stripW * (1 / 2))) / (259 / 100) +
            (Real.exp (-stripW * (1 / 2)) - Real.exp (-stripW * (3 / 2))) / (392 / 100))) *
        (1 - Real.exp (-stripW * (2 / 5))) -
        ((1 / stripW) * (1 - Real.exp (-stripW * (2 / 5))) -
          (2 / 5) * Real.exp (-stripW * (2 / 5)))) := by
  rw [swapSavingExp]

/-- Cumulative `X`- and `Y`-expectation on `0 < X < Y / c` (`c > 0`, or `0 < X` if `c = 0`). -/
private noncomputable def stripA (c : ℝ) : ℝ :=
  if c = 0 then 1 / stripW
  else ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
    ∫ x in Set.Ioo (0 : ℝ) (y / c), x * (stripW * Real.exp (-stripW * x))

private noncomputable def stripB (c : ℝ) : ℝ :=
  if c = 0 then stripW / 3
  else ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
    (y * ∫ x in Set.Ioo (0 : ℝ) (y / c), stripW * Real.exp (-stripW * x))

/-- Exact closed form of `stripA c` and `stripB c` for `c > 0`, linear in `exp(-w^2 / c)`. -/
private theorem stripAB_closed_form {c : ℝ} (hc : 0 < c) :
    let w := stripW
    let α := w / c
    let z := α * w
    let e := Real.exp (-z)
    let I0 := (1 - e) / α
    let I1 := (1 - (1 + z) * e) / α ^ 2
    let I2 := (2 - (2 + 2 * z + z ^ 2) * e) / α ^ 3
    stripA c = 1 / w - (2 / w ^ 3) * (w * I0 + (w * α - 1) * I1 - α * I2) ∧
    stripB c = w / 3 - (2 / w ^ 2) * (w * I1 - I2) := by
  intro w α z e I0 I1 I2
  have hw : 0 < w := stripW_pos
  have hα : 0 < α := div_pos hw hc
  have hm := integral_exp_Icc_moments (w := w) hα
  have hpoly : (∫ y in (0 : ℝ)..w, (w - y) = w ^ 2 / 2) ∧
      (∫ y in (0 : ℝ)..w, (w * y - y ^ 2) = w ^ 3 / 6) := by
    constructor
    · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) w,
          HasDerivAt (fun t : ℝ ↦ w * t - t ^ 2 / 2) (w - y) y := fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ w * t) w y := by
          simpa using (hasDerivAt_id y).const_mul w
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      ring
    · have hd : ∀ y ∈ Set.uIcc (0 : ℝ) w,
          HasDerivAt (fun t : ℝ ↦ w * t ^ 2 / 2 - t ^ 3 / 3) (w * y - y ^ 2) y := fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ w * t ^ 2 / 2) (w * y) y := by
          convert ((hasDerivAt_pow 2 y).const_mul w).div_const 2 using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (y ^ 2) y := by
          convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      ring
  constructor
  · unfold stripA
    simp only [hc.ne', ↓reduceIte]
    have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) w,
        (2 * (w - y) / w ^ 2) *
          (∫ x in Set.Ioo (0 : ℝ) (y / c), x * (w * Real.exp (-w * x))) =
        (2 / w ^ 3) * ((w - y) - (w * Real.exp (-α * y) +
          (w * α - 1) * (y * Real.exp (-α * y)) - α * (y ^ 2 * Real.exp (-α * y)))) := by
      intro y hy
      rw [(integral_exp_x_Ioo hw (div_nonneg (le_of_lt hy.1) (le_of_lt hc))).2]
      have hwy : w * (y / c) = α * y := by dsimp only [α]; ring
      have hnwy : -w * (y / c) = -α * y := by dsimp only [α]; ring
      rw [hwy, hnwy]
      field_simp [hw.ne']; ring
    have hexp_int : ∫ y in (0 : ℝ)..w, (w * Real.exp (-α * y) +
          (w * α - 1) * (y * Real.exp (-α * y)) - α * (y ^ 2 * Real.exp (-α * y))) =
        w * I0 + (w * α - 1) * I1 - α * I2 := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦ w * Real.exp (-α * y) +
          (w * α - 1) * (y * Real.exp (-α * y))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦
          α * (y ^ 2 * Real.exp (-α * y))).intervalIntegrable _ _),
        intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y : ℝ ↦ w * Real.exp (-α * y)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦
          (w * α - 1) * (y * Real.exp (-α * y))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hm.1, hm.2.1, hm.2.2]
      dsimp only [I0, I1, I2, e, z]
      simp only [neg_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hw), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦ w - y).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦ w * Real.exp (-α * y) +
          (w * α - 1) * (y * Real.exp (-α * y)) -
          α * (y ^ 2 * Real.exp (-α * y))).intervalIntegrable _ _),
      hpoly.1, hexp_int]
    dsimp only [I0, I1, I2, e, z]
    field_simp [hw.ne']
  · unfold stripB
    simp only [hc.ne', ↓reduceIte]
    have hinner : ∀ y ∈ Set.Ioo (0 : ℝ) w,
        (2 * (w - y) / w ^ 2) *
          (y * ∫ x in Set.Ioo (0 : ℝ) (y / c), w * Real.exp (-w * x)) =
        (2 / w ^ 2) * ((w * y - y ^ 2) - (w * (y * Real.exp (-α * y)) -
          y ^ 2 * Real.exp (-α * y))) := by
      intro y hy
      rw [(integral_exp_x_Ioo hw (div_nonneg (le_of_lt hy.1) (le_of_lt hc))).1]
      have hnwy : -w * (y / c) = -α * y := by dsimp only [α]; ring
      rw [hnwy]
      field_simp [hw.ne']
    have hexp_int : ∫ y in (0 : ℝ)..w,
          (w * (y * Real.exp (-α * y)) - y ^ 2 * Real.exp (-α * y)) = w * I1 - I2 := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦
          w * (y * Real.exp (-α * y))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦
          y ^ 2 * Real.exp (-α * y)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hm.2.1, hm.2.2]
      dsimp only [I1, I2, e, z]
      simp only [neg_mul, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hw), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ ↦ w * y - y ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ ↦
          w * (y * Real.exp (-α * y)) - y ^ 2 * Real.exp (-α * y)).intervalIntegrable _ _),
      hpoly.2, hexp_int]
    dsimp only [I1, I2, e, z]
    field_simp [hw.ne']; ring

/-- Pointwise 12-wedge piecewise-linear upper bound on `√(x² + y²)` for `y ∈ (0, stripW)`, `x > 0`.
-/
private theorem sqrt_twelve_wedges_ptwise {y x : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) stripW)
    (hx : x ∈ Set.Ioi (0 : ℝ)) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤
      (if y / 6 < x then 0 else (4139 / 50000 : ℝ) * x + y) +
      (if y / 6 < x ∧ x ≤ y / (7 / 2) then (11011 / 50000 : ℝ) * x + (9771 / 10000) * y else 0) +
      (if y / (7 / 2) < x ∧
        x ≤ y / (12 / 5) then (16541 / 50000 : ℝ) * x + (1891 / 2000) * y else 0) +
      (if y / (12 / 5) < x ∧
        x ≤ y / (9 / 5) then (10911 / 25000 : ℝ) * x + (1803 / 2000) * y else 0) +
      (if y / (9 / 5) < x ∧
        x ≤ y / (7 / 5) then (5351 / 10000 : ℝ) * x + (8467 / 10000) * y else 0) +
      (if y / (7 / 5) < x ∧
        x ≤ y / (11 / 10) then (31459 / 50000 : ℝ) * x + (1559 / 2000) * y else 0) +
      (if y / (11 / 10) < x ∧
        x ≤ y / (17 / 20) then (36013 / 50000 : ℝ) * x + (6967 / 10000) * y else 0) +
      (if y / (17 / 20) < x ∧
        x ≤ y / (13 / 20) then (20087 / 25000 : ℝ) * x + (1497 / 2500) * y else 0) +
      (if y / (13 / 20) < x ∧
        x ≤ y / (9 / 20) then (44019 / 50000 : ℝ) * x + (961 / 2000) * y else 0) +
      (if y / (9 / 20) < x ∧
        x ≤ y / (3 / 10) then (93893 / 100000 : ℝ) * x + (219 / 625) * y else 0) +
      (if y / (3 / 10) < x ∧
        x ≤ y / (3 / 20) then (19567 / 20000 : ℝ) * x + (219 / 1000) * y else 0) +
      (if y / (3 / 20) < x then (100001 / 100000 : ℝ) * x + (373 / 5000) * y else 0) := by
  have hy0 : 0 ≤ y := le_of_lt hy.1
  have hx0 : 0 ≤ x := le_of_lt hx
  -- Exactly one of the 12 intervals contains `x`; split on thresholds `y / c_k`.
  by_cases h11 : x ≤ y / 6
  · have hge : 6 * x ≤ y := by linarith
    have hb := sqrt_sq_add_sq_le_top_wedge (mK := 6) (a := 4139 / 50000)
      (by norm_num) (by norm_num) hx0 hy0 hge
    have hn : ¬ y / 6 < x := not_lt.mpr h11
    have hn2 : ¬ y / (7 / 2) < x := by linarith [hy.1]
    have hn3 : ¬ y / (12 / 5) < x := by linarith [hy.1]
    have hn4 : ¬ y / (9 / 5) < x := by linarith [hy.1]
    have hn5 : ¬ y / (7 / 5) < x := by linarith [hy.1]
    have hn6 : ¬ y / (11 / 10) < x := by linarith [hy.1]
    have hn7 : ¬ y / (17 / 20) < x := by linarith [hy.1]
    have hn8 : ¬ y / (13 / 20) < x := by linarith [hy.1]
    have hn9 : ¬ y / (9 / 20) < x := by linarith [hy.1]
    have hn10 : ¬ y / (3 / 10) < x := by linarith [hy.1]
    have hn11 : ¬ y / (3 / 20) < x := by linarith [hy.1]
    simp only [hn, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, false_and, ↓reduceIte,
      add_zero]
    exact hb
  · push Not at h11
    by_cases h10 : x ≤ y / (7 / 2)
    · have hb := sqrt_sq_add_sq_le_wedge (m0 := 7 / 2) (m1 := 6) (a := 11011 / 50000)
        (b := 9771 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hx0 hy0 (by linarith) (by linarith)
      have hnot : ¬ y / (7 / 2) < x := not_lt.mpr h10
      have hn : ∀ c : ℝ, 0 < c → c < 7 / 2 → ¬ y / c < x := fun c hc1 hc2 ↦ by
        have : y / (7 / 2) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
        linarith
      simp only [h11, h10, hnot, and_self, hn (12/5) (by norm_num) (by norm_num),
        hn (9/5) (by norm_num) (by norm_num), hn (7/5) (by norm_num) (by norm_num),
        hn (11/10) (by norm_num) (by norm_num), hn (17/20) (by norm_num) (by norm_num),
        hn (13/20) (by norm_num) (by norm_num), hn (9/20) (by norm_num) (by norm_num),
        hn (3/10) (by norm_num) (by norm_num), hn (3/20) (by norm_num) (by norm_num),
        false_and, ↓reduceIte, zero_add, add_zero]
      exact hb
    · push Not at h10
      by_cases h9 : x ≤ y / (12 / 5)
      · have hb := sqrt_sq_add_sq_le_wedge (m0 := 12 / 5) (m1 := 7 / 2) (a := 16541 / 50000)
          (b := 1891 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hx0 hy0 (by linarith) (by linarith)
        have hlo : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
        have hnot : ¬ y / (12 / 5) < x := not_lt.mpr h9
        have hn : ∀ c : ℝ, 0 < c → c < 12 / 5 → ¬ y / c < x := fun c hc1 hc2 ↦ by
          have : y / (12 / 5) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
          linarith
        simp only [h11, h10, h9, hlo, hnot, and_self, and_false,
          hn (9/5) (by norm_num) (by norm_num), hn (7/5) (by norm_num) (by norm_num),
          hn (11/10) (by norm_num) (by norm_num), hn (17/20) (by norm_num) (by norm_num),
          hn (13/20) (by norm_num) (by norm_num), hn (9/20) (by norm_num) (by norm_num),
          hn (3/10) (by norm_num) (by norm_num), hn (3/20) (by norm_num) (by norm_num),
          false_and, ↓reduceIte, zero_add, add_zero]
        exact hb
      · push Not at h9
        by_cases h8 : x ≤ y / (9 / 5)
        · have hb := sqrt_sq_add_sq_le_wedge (m0 := 9 / 5) (m1 := 12 / 5) (a := 10911 / 25000)
            (b := 1803 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) hx0 hy0 (by linarith) (by linarith)
          have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
          have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
          have hnot : ¬ y / (9 / 5) < x := not_lt.mpr h8
          have hn : ∀ c : ℝ, 0 < c → c < 9 / 5 → ¬ y / c < x := fun c hc1 hc2 ↦ by
            have : y / (9 / 5) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
            linarith
          simp only [h11, h10, h9, h8, hle1, hle2, hnot, and_self, and_false,
            hn (7/5) (by norm_num) (by norm_num), hn (11/10) (by norm_num) (by norm_num),
            hn (17/20) (by norm_num) (by norm_num), hn (13/20) (by norm_num) (by norm_num),
            hn (9/20) (by norm_num) (by norm_num), hn (3/10) (by norm_num) (by norm_num),
            hn (3/20) (by norm_num) (by norm_num), false_and, ↓reduceIte, zero_add, add_zero]
          exact hb
        · push Not at h8
          by_cases h7 : x ≤ y / (7 / 5)
          · have hb := sqrt_sq_add_sq_le_wedge (m0 := 7 / 5) (m1 := 9 / 5) (a := 5351 / 10000)
              (b := 8467 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hx0 hy0 (by linarith) (by linarith)
            have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
            have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
            have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
            have hnot : ¬ y / (7 / 5) < x := not_lt.mpr h7
            have hn : ∀ c : ℝ, 0 < c → c < 7 / 5 → ¬ y / c < x := fun c hc1 hc2 ↦ by
              have : y / (7 / 5) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
              linarith
            simp only [h11, h10, h9, h8, h7, hle1, hle2, hle3, hnot, and_self, and_false,
              hn (11/10) (by norm_num) (by norm_num), hn (17/20) (by norm_num) (by norm_num),
              hn (13/20) (by norm_num) (by norm_num), hn (9/20) (by norm_num) (by norm_num),
              hn (3/10) (by norm_num) (by norm_num), hn (3/20) (by norm_num) (by norm_num),
              false_and, ↓reduceIte, zero_add, add_zero]
            exact hb
          · push Not at h7
            by_cases h6 : x ≤ y / (11 / 10)
            · have hb := sqrt_sq_add_sq_le_wedge (m0 := 11 / 10) (m1 := 7 / 5)
                (a := 31459 / 50000) (b := 1559 / 2000) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num) hx0 hy0 (by linarith) (by linarith)
              have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
              have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
              have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
              have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
              have hnot : ¬ y / (11 / 10) < x := not_lt.mpr h6
              have hn : ∀ c : ℝ, 0 < c → c < 11 / 10 → ¬ y / c < x := fun c hc1 hc2 ↦ by
                have : y / (11 / 10) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
                linarith
              simp only [h11, h10, h9, h8, h7, h6, hle1, hle2, hle3, hle4, hnot, and_self,
                and_false, hn (17/20) (by norm_num) (by norm_num),
                hn (13/20) (by norm_num) (by norm_num), hn (9/20) (by norm_num) (by norm_num),
                hn (3/10) (by norm_num) (by norm_num), hn (3/20) (by norm_num) (by norm_num),
                false_and, ↓reduceIte, zero_add, add_zero]
              exact hb
            · push Not at h6
              by_cases h5 : x ≤ y / (17 / 20)
              · have hb := sqrt_sq_add_sq_le_wedge (m0 := 17 / 20) (m1 := 11 / 10)
                  (a := 36013 / 50000) (b := 6967 / 10000) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                  (by linarith) (by linarith)
                have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                have hnot : ¬ y / (17 / 20) < x := not_lt.mpr h5
                have hn : ∀ c : ℝ, 0 < c → c < 17 / 20 → ¬ y / c < x := fun c hc1 hc2 ↦ by
                  have : y / (17 / 20) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
                  linarith
                simp only [h11, h10, h9, h8, h7, h6, h5, hle1, hle2, hle3, hle4, hle5, hnot,
                  and_self, and_false, hn (13/20) (by norm_num) (by norm_num),
                  hn (9/20) (by norm_num) (by norm_num), hn (3/10) (by norm_num) (by norm_num),
                  hn (3/20) (by norm_num) (by norm_num), false_and, ↓reduceIte, zero_add,
                  add_zero]
                exact hb
              · push Not at h5
                by_cases h4 : x ≤ y / (13 / 20)
                · have hb := sqrt_sq_add_sq_le_wedge (m0 := 13 / 20) (m1 := 17 / 20)
                    (a := 20087 / 25000) (b := 1497 / 2500) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                    (by linarith) (by linarith)
                  have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                  have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                  have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                  have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                  have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                  have hle6 : ¬ x ≤ y / (17 / 20) := not_le.mpr h5
                  have hnot : ¬ y / (13 / 20) < x := not_lt.mpr h4
                  have hn : ∀ c : ℝ, 0 < c → c < 13 / 20 → ¬ y / c < x := fun c hc1 hc2 ↦ by
                    have : y / (13 / 20) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
                    linarith
                  simp only [h11, h10, h9, h8, h7, h6, h5, h4, hle1, hle2, hle3, hle4, hle5,
                    hle6, hnot, and_self, and_false, hn (9/20) (by norm_num) (by norm_num),
                    hn (3/10) (by norm_num) (by norm_num), hn (3/20) (by norm_num) (by norm_num),
                    false_and, ↓reduceIte, zero_add, add_zero]
                  exact hb
                · push Not at h4
                  by_cases h3 : x ≤ y / (9 / 20)
                  · have hb := sqrt_sq_add_sq_le_wedge (m0 := 9 / 20) (m1 := 13 / 20)
                      (a := 44019 / 50000) (b := 961 / 2000) (by norm_num) (by norm_num)
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                      (by linarith) (by linarith)
                    have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                    have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                    have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                    have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                    have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                    have hle6 : ¬ x ≤ y / (17 / 20) := not_le.mpr h5
                    have hle7 : ¬ x ≤ y / (13 / 20) := not_le.mpr h4
                    have hnot : ¬ y / (9 / 20) < x := not_lt.mpr h3
                    have hn : ∀ c : ℝ, 0 < c → c < 9 / 20 → ¬ y / c < x := fun c hc1 hc2 ↦ by
                      have : y / (9 / 20) < y / c := div_lt_div_of_pos_left hy.1 hc1 hc2
                      linarith
                    simp only [h11, h10, h9, h8, h7, h6, h5, h4, h3, hle1, hle2, hle3, hle4,
                      hle5, hle6, hle7, hnot, and_self, and_false,
                      hn (3/10) (by norm_num) (by norm_num),
                      hn (3/20) (by norm_num) (by norm_num),
                      false_and, ↓reduceIte, zero_add, add_zero]
                    exact hb
                  · push Not at h3
                    by_cases h2 : x ≤ y / (3 / 10)
                    · have hb := sqrt_sq_add_sq_le_wedge (m0 := 3 / 10) (m1 := 9 / 20)
                        (a := 93893 / 100000) (b := 219 / 625) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                        (by linarith) (by linarith)
                      have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                      have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                      have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                      have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                      have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                      have hle6 : ¬ x ≤ y / (17 / 20) := not_le.mpr h5
                      have hle7 : ¬ x ≤ y / (13 / 20) := not_le.mpr h4
                      have hle8 : ¬ x ≤ y / (9 / 20) := not_le.mpr h3
                      have hnot : ¬ y / (3 / 10) < x := not_lt.mpr h2
                      have hn : ¬ y / (3 / 20) < x := by
                        have : y / (3 / 10) < y / (3 / 20) :=
                          div_lt_div_of_pos_left hy.1 (by norm_num) (by norm_num)
                        linarith
                      simp only [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, hle1, hle2, hle3,
                        hle4, hle5, hle6, hle7, hle8, hnot, hn, and_self, and_false, false_and,
                        ↓reduceIte, zero_add, add_zero]
                      exact hb
                    · push Not at h2
                      by_cases h1 : x ≤ y / (3 / 20)
                      · have hb := sqrt_sq_add_sq_le_wedge (m0 := 3 / 20) (m1 := 3 / 10)
                          (a := 19567 / 20000) (b := 219 / 1000) (by norm_num) (by norm_num)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                          (by linarith) (by linarith)
                        have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                        have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                        have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                        have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                        have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                        have hle6 : ¬ x ≤ y / (17 / 20) := not_le.mpr h5
                        have hle7 : ¬ x ≤ y / (13 / 20) := not_le.mpr h4
                        have hle8 : ¬ x ≤ y / (9 / 20) := not_le.mpr h3
                        have hle9 : ¬ x ≤ y / (3 / 10) := not_le.mpr h2
                        have hn : ¬ y / (3 / 20) < x := not_lt.mpr h1
                        simp only [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hle1, hle2,
                          hle3, hle4, hle5, hle6, hle7, hle8, hle9, hn, and_self, and_false,
                          ↓reduceIte, zero_add, add_zero]
                        exact hb
                      · push Not at h1
                        have hb := sqrt_sq_add_sq_le_wedge (m0 := 0) (m1 := 3 / 20)
                          (a := 100001 / 100000) (b := 373 / 5000) (by norm_num) (by norm_num)
                          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx0 hy0
                          (by linarith) (by linarith)
                        have hle1 : ¬ x ≤ y / (7 / 2) := not_le.mpr h10
                        have hle2 : ¬ x ≤ y / (12 / 5) := not_le.mpr h9
                        have hle3 : ¬ x ≤ y / (9 / 5) := not_le.mpr h8
                        have hle4 : ¬ x ≤ y / (7 / 5) := not_le.mpr h7
                        have hle5 : ¬ x ≤ y / (11 / 10) := not_le.mpr h6
                        have hle6 : ¬ x ≤ y / (17 / 20) := not_le.mpr h5
                        have hle7 : ¬ x ≤ y / (13 / 20) := not_le.mpr h4
                        have hle8 : ¬ x ≤ y / (9 / 20) := not_le.mpr h3
                        have hle9 : ¬ x ≤ y / (3 / 10) := not_le.mpr h2
                        have hle10 : ¬ x ≤ y / (3 / 20) := not_le.mpr h1
                        simp only [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hle1, hle2,
                          hle3, hle4, hle5, hle6, hle7, hle8, hle9, hle10, and_false,
                          ↓reduceIte, zero_add, add_zero]
                        exact hb

private noncomputable def stripIx (c y : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) (y / c), x * (stripW * Real.exp (-stripW * x))

private noncomputable def stripI0 (c y : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) (y / c), stripW * Real.exp (-stripW * x)

/-- Inner `x`-integral upper bound from the 12-wedge pointwise inequality. -/
private theorem stripMeanExp_inner_x_le {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) stripW) :
    ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)) ≤
      (100001 / 100000 : ℝ) * (1 / stripW - stripIx (3 / 20) y) +
        (373 / 5000 : ℝ) * (y * (1 - stripI0 (3 / 20) y)) +
      (19567 / 20000 : ℝ) * (stripIx (3 / 20) y - stripIx (3 / 10) y) +
        (219 / 1000 : ℝ) * (y * (stripI0 (3 / 20) y - stripI0 (3 / 10) y)) +
      (93893 / 100000 : ℝ) * (stripIx (3 / 10) y - stripIx (9 / 20) y) +
        (219 / 625 : ℝ) * (y * (stripI0 (3 / 10) y - stripI0 (9 / 20) y)) +
      (44019 / 50000 : ℝ) * (stripIx (9 / 20) y - stripIx (13 / 20) y) +
        (961 / 2000 : ℝ) * (y * (stripI0 (9 / 20) y - stripI0 (13 / 20) y)) +
      (20087 / 25000 : ℝ) * (stripIx (13 / 20) y - stripIx (17 / 20) y) +
        (1497 / 2500 : ℝ) * (y * (stripI0 (13 / 20) y - stripI0 (17 / 20) y)) +
      (36013 / 50000 : ℝ) * (stripIx (17 / 20) y - stripIx (11 / 10) y) +
        (6967 / 10000 : ℝ) * (y * (stripI0 (17 / 20) y - stripI0 (11 / 10) y)) +
      (31459 / 50000 : ℝ) * (stripIx (11 / 10) y - stripIx (7 / 5) y) +
        (1559 / 2000 : ℝ) * (y * (stripI0 (11 / 10) y - stripI0 (7 / 5) y)) +
      (5351 / 10000 : ℝ) * (stripIx (7 / 5) y - stripIx (9 / 5) y) +
        (8467 / 10000 : ℝ) * (y * (stripI0 (7 / 5) y - stripI0 (9 / 5) y)) +
      (10911 / 25000 : ℝ) * (stripIx (9 / 5) y - stripIx (12 / 5) y) +
        (1803 / 2000 : ℝ) * (y * (stripI0 (9 / 5) y - stripI0 (12 / 5) y)) +
      (16541 / 50000 : ℝ) * (stripIx (12 / 5) y - stripIx (7 / 2) y) +
        (1891 / 2000 : ℝ) * (y * (stripI0 (12 / 5) y - stripI0 (7 / 2) y)) +
      (11011 / 50000 : ℝ) * (stripIx (7 / 2) y - stripIx 6 y) +
        (9771 / 10000 : ℝ) * (y * (stripI0 (7 / 2) y - stripI0 6 y)) +
      (4139 / 50000 : ℝ) * stripIx 6 y + y * stripI0 6 y := by
  have hw := stripW_pos
  have hy0 : 0 < y := hy.1
  -- Split `(0, ∞)` integral of an interval indicator into `stripIx` / `stripI0` differences.
  have hwedge_x_mid : ∀ {y c0 c1 a b : ℝ}, 0 < y → 0 < c0 → c0 < c1 →
      ∫ x in Set.Ioi (0 : ℝ),
        (if y / c1 < x ∧ x ≤ y / c0 then a * x + b * y else 0) *
          (stripW * Real.exp (-stripW * x)) =
      a * ((∫ x in Set.Ioo (0 : ℝ) (y / c0), x * (stripW * Real.exp (-stripW * x))) -
           (∫ x in Set.Ioo (0 : ℝ) (y / c1), x * (stripW * Real.exp (-stripW * x)))) +
      b * (y * ((∫ x in Set.Ioo (0 : ℝ) (y / c0), stripW * Real.exp (-stripW * x)) -
                (∫ x in Set.Ioo (0 : ℝ) (y / c1), stripW * Real.exp (-stripW * x)))) := by
    intro y c0 c1 a b hy hc0 hc01
    have hc1 : 0 < c1 := lt_trans hc0 hc01
    have hlt : y / c1 < y / c0 := div_lt_div_of_pos_left hy hc0 hc01
    have hEq : (Set.Ioi (0 : ℝ)).indicator (fun x ↦
          (if y / c1 < x ∧ x ≤ y / c0 then a * x + b * y else 0) *
            (stripW * Real.exp (-stripW * x))) =
        (Set.Ioc (y / c1) (y / c0)).indicator (fun x ↦
          (a * x + b * y) * (stripW * Real.exp (-stripW * x))) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (y / c1) (y / c0)
      · have hx0 : 0 < x := lt_trans (div_pos hy hc1) hx.1
        simp [Set.indicator_of_mem, hx, hx0, hx.1, hx.2]
      · by_cases hx0 : 0 < x
        · have hnot : ¬(y / c1 < x ∧ x ≤ y / c0) := fun h ↦ hx h
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx0, hnot]
        · simp [Set.indicator_of_notMem, hx, hx0]
    rw [← integral_indicator measurableSet_Ioi, hEq, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hlt)]
    have hsplit_fn : (fun x : ℝ ↦ (a * x + b * y) * (stripW * Real.exp (-stripW * x))) =
        fun x ↦ a * (x * (stripW * Real.exp (-stripW * x))) +
          (b * y) * (stripW * Real.exp (-stripW * x)) := by ext x; ring
    rw [hsplit_fn, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdiff_int : ∀ f : ℝ → ℝ, Continuous f →
        ∫ x in (y / c1)..(y / c0), f x =
          (∫ x in Set.Ioo (0 : ℝ) (y / c0), f x) - (∫ x in Set.Ioo (0 : ℝ) (y / c1), f x) := by
      intro f hf
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ y / c0),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ y / c1)]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 (y / c1))
        (hf.intervalIntegrable (μ := volume) (y / c1) (y / c0))]
    rw [hdiff_int _ (by fun_prop), hdiff_int _ (by fun_prop)]
    ring
  -- Similarly for the bottom `(0, y / 6]` and top `(y / (3/20), ∞)` intervals.
  have hwedge_x_bot : ∀ {y c : ℝ} (a : ℝ), 0 < y → 0 < c →
      ∫ x in Set.Ioi (0 : ℝ),
        (if y / c < x then 0 else a * x + y) * (stripW * Real.exp (-stripW * x)) =
      a * (∫ x in Set.Ioo (0 : ℝ) (y / c), x * (stripW * Real.exp (-stripW * x))) +
        y * (∫ x in Set.Ioo (0 : ℝ) (y / c), stripW * Real.exp (-stripW * x)) := by
    intro y c a hy hc
    have hEq : (Set.Ioi (0 : ℝ)).indicator (fun x ↦
          (if y / c < x then 0 else a * x + y) * (stripW * Real.exp (-stripW * x))) =
        (Set.Ioc (0 : ℝ) (y / c)).indicator (fun x ↦
          (a * x + y) * (stripW * Real.exp (-stripW * x))) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) (y / c)
      · have hnot : ¬ y / c < x := not_lt.mpr hx.2
        simp [Set.indicator_of_mem, hx, hx.1, hnot]
      · by_cases hx0 : 0 < x
        · have hgt : y / c < x := by
            by_contra hle; exact hx ⟨hx0, not_lt.mp hle⟩
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hx0, hgt]
        · simp [Set.indicator_of_notMem, hx, hx0]
    rw [← integral_indicator measurableSet_Ioi, hEq, integral_indicator measurableSet_Ioc,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsplit : (fun x : ℝ ↦ (a * x + y) * (stripW * Real.exp (-stripW * x))) =
        fun x ↦ a * (x * (stripW * Real.exp (-stripW * x))) +
          y * (stripW * Real.exp (-stripW * x)) := by
      ext x; ring
    rw [hsplit, integral_add
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self),
      integral_const_mul, integral_const_mul]
  have hwedge_x_top : ∀ {y c a b : ℝ}, 0 < y → 0 < c →
      ∫ x in Set.Ioi (0 : ℝ),
        (if y / c < x then a * x + b * y else 0) * (stripW * Real.exp (-stripW * x)) =
      a * (1 / stripW - ∫ x in Set.Ioo (0 : ℝ) (y / c), x * (stripW * Real.exp (-stripW * x))) +
      b * (y * (1 - ∫ x in Set.Ioo (0 : ℝ) (y / c), stripW * Real.exp (-stripW * x))) := by
    intro y c a b hy hc
    have h1 := integral_exp_x_Ioi hw
    have hint_x : IntegrableOn (fun x : ℝ ↦ x * (stripW * Real.exp (-stripW * x)))
        (Set.Ioi 0) volume := integrableOn_x_mul_exp_Ioi hw
    have hint_0 : IntegrableOn (fun x : ℝ ↦ stripW * Real.exp (-stripW * x)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul stripW
    have hsplit_tail : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Ioi 0) volume →
        ∫ x in Set.Ioi (0 : ℝ), (if y / c < x then f x else 0) =
          (∫ x in Set.Ioi (0 : ℝ), f x) - (∫ x in Set.Ioo (0 : ℝ) (y / c), f x) := by
      intro f hf
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (y / c)) (Set.Ioi (y / c)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
      have hunion : Set.Ioc (0 : ℝ) (y / c) ∪ Set.Ioi (y / c) = Set.Ioi (0 : ℝ) := by
        ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h0, _⟩ | hgt)
          · exact h0
          · exact lt_trans (div_pos hy hc) hgt
        · intro h0
          by_cases hle : x ≤ y / c
          · exact Or.inl ⟨h0, hle⟩
          · exact Or.inr (not_le.mp hle)
      have hadd := setIntegral_union hdisj measurableSet_Ioi
        (hf.mono_set (Set.Ioc_subset_Ioi_self))
        (hf.mono_set (Set.Ioi_subset_Ioi (by positivity)))
      rw [hunion, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
      have hind : ∫ x in Set.Ioi (0 : ℝ), (if y / c < x then f x else 0) =
          ∫ x in Set.Ioi (y / c), f x := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        congr 1; ext x
        by_cases hgt : y / c < x
        · have hx0 : 0 < x := lt_trans (div_pos hy hc) hgt
          simp [Set.indicator_of_mem, hgt, hx0]
        · by_cases hx0 : 0 < x
          · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hgt, hx0]
          · simp [Set.indicator_of_notMem, hgt, hx0]
      rw [hind]; linarith
    have hEq : (fun x : ℝ ↦ (if y / c < x then a * x + b * y else 0) *
          (stripW * Real.exp (-stripW * x))) =
        fun x ↦ a * (if y / c < x then x * (stripW * Real.exp (-stripW * x)) else 0) +
          (b * y) * (if y / c < x then stripW * Real.exp (-stripW * x) else 0) := by
      ext x; split_ifs <;> ring
    have ht_x : IntegrableOn
        (fun x : ℝ ↦ if y / c < x then x * (stripW * Real.exp (-stripW * x)) else 0)
        (Set.Ioi 0) volume :=
      (hint_x.indicator (measurableSet_Ioi (a := y / c))).congr_fun
        (fun x _ ↦ by simp [Set.indicator]) measurableSet_Ioi
    have ht_0 : IntegrableOn
        (fun x : ℝ ↦ if y / c < x then stripW * Real.exp (-stripW * x) else 0)
        (Set.Ioi 0) volume :=
      (hint_0.indicator (measurableSet_Ioi (a := y / c))).congr_fun
        (fun x _ ↦ by simp [Set.indicator]) measurableSet_Ioi
    rw [hEq, integral_add (ht_x.const_mul a) (ht_0.const_mul (b * y)),
      integral_const_mul, integral_const_mul, hsplit_tail _ hint_x, hsplit_tail _ hint_0,
      h1.1, h1.2]
    ring
  -- Integrate `hpt` over `x ∈ Ioi 0` for each `y ∈ (0, stripW)`.
  have hint_x : IntegrableOn (fun x : ℝ ↦ x * (stripW * Real.exp (-stripW * x)))
      (Set.Ioi 0) volume := integrableOn_x_mul_exp_Ioi hw
  have hint_0 : IntegrableOn (fun x : ℝ ↦ stripW * Real.exp (-stripW * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul stripW
  have hterm_int : ∀ (S : Set ℝ) [DecidablePred (· ∈ S)] (a b : ℝ),
      MeasurableSet S → 0 ≤ a → 0 ≤ b →
      IntegrableOn (fun x : ℝ ↦
        (if x ∈ S then a * x + b * y else 0) * (stripW * Real.exp (-stripW * x)))
        (Set.Ioi 0) volume := fun S _ a b hS ha hb ↦ by
    have hdom : IntegrableOn (fun x : ℝ ↦
        a * (x * (stripW * Real.exp (-stripW * x))) +
        (b * y) * (stripW * Real.exp (-stripW * x))) (Set.Ioi 0) volume :=
      (hint_x.const_mul a).add (hint_0.const_mul (b * y))
    have hmeas : Measurable (fun x : ℝ ↦
        (if x ∈ S then a * x + b * y else 0) * (stripW * Real.exp (-stripW * x))) :=
      (Measurable.ite hS (by fun_prop) measurable_const).mul (by fun_prop)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hx
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]; linarith
    · rw [zero_mul, norm_zero]; positivity
  have hsqrt_int : IntegrableOn
      (fun x : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦
        x * (stripW * Real.exp (-stripW * x)) + y * (stripW * Real.exp (-stripW * x)))
        (Set.Ioi 0) volume := hint_x.add (hint_0.const_mul y)
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have he : 0 ≤ stripW * Real.exp (-stripW * x) := by positivity
    nlinarith
  have h12 : ∀ (c0 c1 a b : ℝ), 0 ≤ a → 0 ≤ b →
      IntegrableOn (fun x : ℝ ↦
        (if y / c1 < x ∧ x ≤ y / c0 then a * x + b * y else 0) *
          (stripW * Real.exp (-stripW * x))) (Set.Ioi 0) volume := fun c0 c1 a b ha hb ↦ by
    simpa only [Set.mem_Ioc] using hterm_int (Set.Ioc (y / c1) (y / c0)) a b
      measurableSet_Ioc ha hb
  have hbot_int : IntegrableOn (fun x : ℝ ↦
      (if y / 6 < x then 0 else (4139 / 50000 : ℝ) * x + y) *
        (stripW * Real.exp (-stripW * x))) (Set.Ioi 0) volume := by
    have hEq : (fun x : ℝ ↦ (if y / 6 < x then 0 else (4139 / 50000 : ℝ) * x + y) *
          (stripW * Real.exp (-stripW * x))) =
        fun x ↦ (if x ∈ Set.Iic (y / 6) then (4139 / 50000 : ℝ) * x + 1 * y else 0) *
          (stripW * Real.exp (-stripW * x)) := by
      ext x; by_cases h : x ≤ y / 6
      · simp [Set.mem_Iic, h, not_lt.mpr h]
      · simp [Set.mem_Iic, h, not_le.mp h]
    rw [hEq]
    exact hterm_int (Set.Iic (y / 6)) (4139 / 50000) 1 measurableSet_Iic
      (by norm_num) (by norm_num)
  have htop_int : IntegrableOn (fun x : ℝ ↦
      (if y / (3 / 20) < x then (100001 / 100000 : ℝ) * x + (373 / 5000) * y else 0) *
        (stripW * Real.exp (-stripW * x))) (Set.Ioi 0) volume := by
    simpa only [Set.mem_Ioi] using hterm_int (Set.Ioi (y / (3 / 20)))
      (100001 / 100000) (373 / 5000) measurableSet_Ioi (by norm_num) (by norm_num)
  have hi1 := h12 (7 / 2) 6 (11011 / 50000) (9771 / 10000) (by norm_num) (by norm_num)
  have hi2 := h12 (12 / 5) (7 / 2) (16541 / 50000) (1891 / 2000) (by norm_num) (by norm_num)
  have hi3 := h12 (9 / 5) (12 / 5) (10911 / 25000) (1803 / 2000) (by norm_num) (by norm_num)
  have hi4 := h12 (7 / 5) (9 / 5) (5351 / 10000) (8467 / 10000) (by norm_num) (by norm_num)
  have hi5 := h12 (11 / 10) (7 / 5) (31459 / 50000) (1559 / 2000) (by norm_num) (by norm_num)
  have hi6 := h12 (17 / 20) (11 / 10) (36013 / 50000) (6967 / 10000) (by norm_num) (by norm_num)
  have hi7 := h12 (13 / 20) (17 / 20) (20087 / 25000) (1497 / 2500) (by norm_num) (by norm_num)
  have hi8 := h12 (9 / 20) (13 / 20) (44019 / 50000) (961 / 2000) (by norm_num) (by norm_num)
  have hi9 := h12 (3 / 10) (9 / 20) (93893 / 100000) (219 / 625) (by norm_num) (by norm_num)
  have hi10 := h12 (3 / 20) (3 / 10) (19567 / 20000) (219 / 1000) (by norm_num) (by norm_num)
  have hadd : ∀ {f g : ℝ → ℝ}, IntegrableOn f (Set.Ioi 0) volume →
      IntegrableOn g (Set.Ioi 0) volume →
      IntegrableOn (fun x ↦ f x + g x) (Set.Ioi 0) volume := fun hf hg ↦ hf.add hg
  have hs1 := hadd hbot_int hi1
  have hs2 := hadd hs1 hi2
  have hs3 := hadd hs2 hi3
  have hs4 := hadd hs3 hi4
  have hs5 := hadd hs4 hi5
  have hs6 := hadd hs5 hi6
  have hs7 := hadd hs6 hi7
  have hs8 := hadd hs7 hi8
  have hs9 := hadd hs8 hi9
  have hs10 := hadd hs9 hi10
  have hs11 := hadd hs10 htop_int
  have hmono := setIntegral_mono_on hsqrt_int hs11 measurableSet_Ioi (fun x hx ↦ by
    have h := sqrt_twelve_wedges_ptwise hy hx
    have he : 0 ≤ stripW * Real.exp (-stripW * x) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h he
    linarith)
  rw [integral_add hs10 htop_int, integral_add hs9 hi10, integral_add hs8 hi9,
    integral_add hs7 hi8, integral_add hs6 hi7, integral_add hs5 hi6,
    integral_add hs4 hi5, integral_add hs3 hi4, integral_add hs2 hi3,
    integral_add hs1 hi2, integral_add hbot_int hi1,
    hwedge_x_bot (4139 / 50000) hy0 (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_mid hy0 (by norm_num) (by norm_num),
    hwedge_x_top hy0 (by norm_num)] at hmono
  dsimp only [stripIx, stripI0]
  linarith

/-- Wedge bound on the 1-strip integral over 12 sorted slopes `0 = m₀ < m₁ < ... < m₁₂`. -/
private theorem stripMeanExp_le_twelve_wedges :
    stripMeanExp ≤
      (100001 / 100000 : ℝ) * (stripA 0 - stripA (3 / 20)) +
        (373 / 5000 : ℝ) * (stripB 0 - stripB (3 / 20)) +
      (19567 / 20000 : ℝ) * (stripA (3 / 20) - stripA (3 / 10)) +
        (219 / 1000 : ℝ) * (stripB (3 / 20) - stripB (3 / 10)) +
      (93893 / 100000 : ℝ) * (stripA (3 / 10) - stripA (9 / 20)) +
        (219 / 625 : ℝ) * (stripB (3 / 10) - stripB (9 / 20)) +
      (44019 / 50000 : ℝ) * (stripA (9 / 20) - stripA (13 / 20)) +
        (961 / 2000 : ℝ) * (stripB (9 / 20) - stripB (13 / 20)) +
      (20087 / 25000 : ℝ) * (stripA (13 / 20) - stripA (17 / 20)) +
        (1497 / 2500 : ℝ) * (stripB (13 / 20) - stripB (17 / 20)) +
      (36013 / 50000 : ℝ) * (stripA (17 / 20) - stripA (11 / 10)) +
        (6967 / 10000 : ℝ) * (stripB (17 / 20) - stripB (11 / 10)) +
      (31459 / 50000 : ℝ) * (stripA (11 / 10) - stripA (7 / 5)) +
        (1559 / 2000 : ℝ) * (stripB (11 / 10) - stripB (7 / 5)) +
      (5351 / 10000 : ℝ) * (stripA (7 / 5) - stripA (9 / 5)) +
        (8467 / 10000 : ℝ) * (stripB (7 / 5) - stripB (9 / 5)) +
      (10911 / 25000 : ℝ) * (stripA (9 / 5) - stripA (12 / 5)) +
        (1803 / 2000 : ℝ) * (stripB (9 / 5) - stripB (12 / 5)) +
      (16541 / 50000 : ℝ) * (stripA (12 / 5) - stripA (7 / 2)) +
        (1891 / 2000 : ℝ) * (stripB (12 / 5) - stripB (7 / 2)) +
      (11011 / 50000 : ℝ) * (stripA (7 / 2) - stripA 6) +
        (9771 / 10000 : ℝ) * (stripB (7 / 2) - stripB 6) +
      (4139 / 50000 : ℝ) * stripA 6 + stripB 6 := by
  have hw := stripW_pos
  have hint_x : IntegrableOn (fun x : ℝ ↦ x * (stripW * Real.exp (-stripW * x)))
      (Set.Ioi 0) volume := integrableOn_x_mul_exp_Ioi hw
  have hint_0 : IntegrableOn (fun x : ℝ ↦ stripW * Real.exp (-stripW * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).const_mul stripW
  have hpdf_int : (∫ y in Set.Ioo (0 : ℝ) stripW, 2 * (stripW - y) / stripW ^ 2 = 1) ∧
      (∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) * y = stripW / 3) := by
    constructor
    · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hw)]
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) stripW,
          HasDerivAt (fun t : ℝ ↦ (2 * stripW * t - t ^ 2) / stripW ^ 2)
            (2 * (stripW - y) / stripW ^ 2) y := fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * stripW * t) (2 * stripW) y := by
          simpa using (hasDerivAt_id y).const_mul (2 * stripW)
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
          simpa [pow_one] using hasDerivAt_pow 2 y
        convert (h1.sub h2).div_const (stripW ^ 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      field_simp [hw.ne']; ring
    · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hw)]
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) stripW,
          HasDerivAt (fun t : ℝ ↦ (stripW * t ^ 2 - 2 * t ^ 3 / 3) / stripW ^ 2)
            ((2 * (stripW - y) / stripW ^ 2) * y) y := fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ stripW * t ^ 2) (2 * stripW * y) y := by
          convert (hasDerivAt_pow 2 y).const_mul stripW using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 / 3) (2 * y ^ 2) y := by
          convert ((hasDerivAt_pow 3 y).const_mul 2).div_const 3 using 1; ring
        convert (h1.sub h2).div_const (stripW ^ 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      field_simp [hw.ne']; ring
  -- Integrate `stripMeanExp_inner_x_le` over `y ∈ Set.Ioo 0 stripW`.
  have hpdf_nn : ∀ y ∈ Set.Ioo (0 : ℝ) stripW, 0 ≤ 2 * (stripW - y) / stripW ^ 2 := fun y hy ↦
    div_nonneg (by linarith [hy.2]) (sq_nonneg _)
  have hIx_int : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) * stripIx c y)
        (Set.Ioo 0 stripW) volume := fun c hc ↦ by
    have hcont : Continuous (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        ((1 - (1 + stripW * (y / c)) * Real.exp (-stripW * (y / c))) / stripW)) := by fun_prop
    refine (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only [stripIx]; rw [(integral_exp_x_Ioo hw (div_nonneg (le_of_lt hy.1) (le_of_lt hc))).2]
  have hI0_int : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c y))
        (Set.Ioo 0 stripW) volume := fun c hc ↦ by
    have hcont : Continuous (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        (y * (1 - Real.exp (-stripW * (y / c))))) := by fun_prop
    refine (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only [stripI0]; rw [(integral_exp_x_Ioo hw (div_nonneg (le_of_lt hy.1) (le_of_lt hc))).1]
  have hLHS_int : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)))
      (Set.Ioo 0 stripW) volume := by
    have hsm : StronglyMeasurable (fun y : ℝ ↦
        ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x))) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.sqrt (p.2 ^ 2 + p.1 ^ 2) * (stripW * Real.exp (-stripW * p.2))).stronglyMeasurable
        ).integral_prod_right'
    have hsm' : AEStronglyMeasurable (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
          ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)))
        (volume.restrict (Set.Ioo 0 stripW)) :=
      ((by fun_prop : Continuous fun y : ℝ ↦ 2 * (stripW - y) / stripW ^ 2).stronglyMeasurable.mul
        hsm).aestronglyMeasurable
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) stripW)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    refine Integrable.of_bound hsm' ((2 / stripW) * (1 / stripW + stripW)) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
    have hint_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
        Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (hpdf_nn y hy) hint_nn)]
    have h1 := integral_exp_x_Ioi hw
    have hle_x : ∫ x in Set.Ioi (0 : ℝ),
          Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)) ≤ 1 / stripW + stripW := by
      have hsqrt_int : IntegrableOn
          (fun x : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x)))
          (Set.Ioi 0) volume := by
        have hdom : IntegrableOn (fun x : ℝ ↦
            x * (stripW * Real.exp (-stripW * x)) + y * (stripW * Real.exp (-stripW * x)))
            (Set.Ioi 0) volume := hint_x.add (hint_0.const_mul y)
        refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
        have hx0 : 0 < x := hx
        have hy0 : 0 < y := hy.1
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        nlinarith [show 0 ≤ stripW * Real.exp (-stripW * x) by positivity]
      have hdomW : IntegrableOn (fun x : ℝ ↦
          x * (stripW * Real.exp (-stripW * x)) + stripW * (stripW * Real.exp (-stripW * x)))
          (Set.Ioi 0) volume := hint_x.add (hint_0.const_mul stripW)
      have hmono' := setIntegral_mono_on hsqrt_int hdomW
        measurableSet_Ioi (fun x hx ↦ by
          have hx0 : 0 < x := hx
          have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + stripW := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith [hy.1, hy.2]
          nlinarith [show 0 ≤ stripW * Real.exp (-stripW * x) by positivity])
      rw [integral_add hint_x (hint_0.const_mul stripW), integral_const_mul, h1.1, h1.2,
        mul_one] at hmono'
      exact hmono'
    have hpdf_le : 2 * (stripW - y) / stripW ^ 2 ≤ 2 / stripW := by
      have : 2 * (stripW - y) ≤ 2 * stripW := by linarith [hy.1]
      calc 2 * (stripW - y) / stripW ^ 2 ≤ (2 * stripW) / stripW ^ 2 :=
            div_le_div_of_nonneg_right this (sq_nonneg _)
        _ = 2 / stripW := by field_simp [hw.ne']
    exact mul_le_mul hpdf_le hle_x hint_nn (by positivity)
  have hA_eq : ∀ c : ℝ, 0 < c →
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) * stripIx c y = stripA c := by
    intro c hc; unfold stripA; simp [hc.ne', stripIx]
  have hB_eq : ∀ c : ℝ, 0 < c →
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c y) =
        stripB c := by
    intro c hc; unfold stripB; simp [hc.ne', stripI0]
  have hA0 : stripA 0 = 1 / stripW := by simp [stripA]
  have hB0 : stripB 0 = stripW / 3 := by simp [stripB]
  have hconst1 : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) * (1 / stripW))
      (Set.Ioo 0 stripW) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hconstY : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) * y)
      (Set.Ioo 0 stripW) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmid_y : ∀ {c0 c1 a b : ℝ}, 0 < c0 → 0 < c1 →
      IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        (a * (stripIx c0 y - stripIx c1 y) + b * (y * (stripI0 c0 y - stripI0 c1 y))))
        (Set.Ioo 0 stripW) volume ∧
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
          (a * (stripIx c0 y - stripIx c1 y) + b * (y * (stripI0 c0 y - stripI0 c1 y))) =
        a * (stripA c0 - stripA c1) + b * (stripB c0 - stripB c1) := by
    intro c0 c1 a b hc0 hc1
    have hEq : (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
          (a * (stripIx c0 y - stripIx c1 y) + b * (y * (stripI0 c0 y - stripI0 c1 y)))) =
        fun y ↦ (a * ((2 * (stripW - y) / stripW ^ 2) * stripIx c0 y) -
                 a * ((2 * (stripW - y) / stripW ^ 2) * stripIx c1 y)) +
                (b * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c0 y)) -
                 b * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c1 y))) := by ext y; ring
    have hi1 : IntegrableOn (fun y : ℝ ↦
        a * ((2 * (stripW - y) / stripW ^ 2) * stripIx c0 y) -
        a * ((2 * (stripW - y) / stripW ^ 2) * stripIx c1 y)) (Set.Ioo 0 stripW) volume :=
      ((hIx_int c0 hc0).const_mul a).sub ((hIx_int c1 hc1).const_mul a)
    have hi2 : IntegrableOn (fun y : ℝ ↦
        b * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c0 y)) -
        b * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 c1 y))) (Set.Ioo 0 stripW) volume :=
      ((hI0_int c0 hc0).const_mul b).sub ((hI0_int c1 hc1).const_mul b)
    rw [hEq]
    refine ⟨hi1.add hi2, ?_⟩
    rw [integral_add hi1 hi2, integral_sub ((hIx_int c0 hc0).const_mul a)
      ((hIx_int c1 hc1).const_mul a), integral_sub ((hI0_int c0 hc0).const_mul b)
      ((hI0_int c1 hc1).const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hA_eq c0 hc0, hA_eq c1 hc1,
      hB_eq c0 hc0, hB_eq c1 hc1]
    ring
  have htop_y : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        ((100001 / 100000 : ℝ) * (1 / stripW - stripIx (3 / 20) y) +
          (373 / 5000 : ℝ) * (y * (1 - stripI0 (3 / 20) y)))) (Set.Ioo 0 stripW) volume ∧
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
          ((100001 / 100000 : ℝ) * (1 / stripW - stripIx (3 / 20) y) +
            (373 / 5000 : ℝ) * (y * (1 - stripI0 (3 / 20) y))) =
        (100001 / 100000 : ℝ) * (stripA 0 - stripA (3 / 20)) +
          (373 / 5000 : ℝ) * (stripB 0 - stripB (3 / 20)) := by
    have hEq : (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
          ((100001 / 100000 : ℝ) * (1 / stripW - stripIx (3 / 20) y) +
            (373 / 5000 : ℝ) * (y * (1 - stripI0 (3 / 20) y)))) =
        fun y ↦ ((100001 / 100000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * (1 / stripW)) -
                 (100001 / 100000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * stripIx (3 / 20) y)) +
                ((373 / 5000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * y) -
                 (373 / 5000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 (3 / 20) y)))
        := by ext y; ring
    have hi1 : IntegrableOn (fun y : ℝ ↦
        (100001 / 100000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * (1 / stripW)) -
        (100001 / 100000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * stripIx (3 / 20) y))
        (Set.Ioo 0 stripW) volume :=
      (hconst1.const_mul (100001 / 100000 : ℝ)).sub
        ((hIx_int (3 / 20) (by norm_num)).const_mul (100001 / 100000 : ℝ))
    have hi2 : IntegrableOn (fun y : ℝ ↦
        (373 / 5000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * y) -
        (373 / 5000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * (y * stripI0 (3 / 20) y)))
        (Set.Ioo 0 stripW) volume :=
      (hconstY.const_mul (373 / 5000 : ℝ)).sub
        ((hI0_int (3 / 20) (by norm_num)).const_mul (373 / 5000 : ℝ))
    rw [hEq]
    refine ⟨hi1.add hi2, ?_⟩
    rw [integral_add hi1 hi2, integral_sub (hconst1.const_mul _)
      ((hIx_int (3 / 20) (by norm_num)).const_mul _),
      integral_sub (hconstY.const_mul _) ((hI0_int (3 / 20) (by norm_num)).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_mul_const, hpdf_int.1, hpdf_int.2, hA_eq (3 / 20) (by norm_num),
      hB_eq (3 / 20) (by norm_num), hA0, hB0, one_mul]
    ring
  have hbot_y : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        ((4139 / 50000 : ℝ) * stripIx 6 y + y * stripI0 6 y)) (Set.Ioo 0 stripW) volume ∧
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
          ((4139 / 50000 : ℝ) * stripIx 6 y + y * stripI0 6 y) =
        (4139 / 50000 : ℝ) * stripA 6 + stripB 6 := by
    have hEq : (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
          ((4139 / 50000 : ℝ) * stripIx 6 y + y * stripI0 6 y)) =
        fun y ↦ (4139 / 50000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * stripIx 6 y) +
          (2 * (stripW - y) / stripW ^ 2) * (y * stripI0 6 y) := by ext y; ring
    have hi1 : IntegrableOn (fun y : ℝ ↦
        (4139 / 50000 : ℝ) * ((2 * (stripW - y) / stripW ^ 2) * stripIx 6 y))
        (Set.Ioo 0 stripW) volume :=
      (hIx_int 6 (by norm_num)).const_mul (4139 / 50000 : ℝ)
    have hi2 := hI0_int 6 (by norm_num)
    rw [hEq]
    refine ⟨hi1.add hi2, ?_⟩
    rw [integral_add hi1 hi2, integral_const_mul, hA_eq 6 (by norm_num), hB_eq 6 (by norm_num)]
  have hm1 := hmid_y (c0 := 3 / 20) (c1 := 3 / 10) (a := 19567 / 20000) (b := 219 / 1000)
    (by norm_num) (by norm_num)
  have hm2 := hmid_y (c0 := 3 / 10) (c1 := 9 / 20) (a := 93893 / 100000) (b := 219 / 625)
    (by norm_num) (by norm_num)
  have hm3 := hmid_y (c0 := 9 / 20) (c1 := 13 / 20) (a := 44019 / 50000) (b := 961 / 2000)
    (by norm_num) (by norm_num)
  have hm4 := hmid_y (c0 := 13 / 20) (c1 := 17 / 20) (a := 20087 / 25000) (b := 1497 / 2500)
    (by norm_num) (by norm_num)
  have hm5 := hmid_y (c0 := 17 / 20) (c1 := 11 / 10) (a := 36013 / 50000) (b := 6967 / 10000)
    (by norm_num) (by norm_num)
  have hm6 := hmid_y (c0 := 11 / 10) (c1 := 7 / 5) (a := 31459 / 50000) (b := 1559 / 2000)
    (by norm_num) (by norm_num)
  have hm7 := hmid_y (c0 := 7 / 5) (c1 := 9 / 5) (a := 5351 / 10000) (b := 8467 / 10000)
    (by norm_num) (by norm_num)
  have hm8 := hmid_y (c0 := 9 / 5) (c1 := 12 / 5) (a := 10911 / 25000) (b := 1803 / 2000)
    (by norm_num) (by norm_num)
  have hm9 := hmid_y (c0 := 12 / 5) (c1 := 7 / 2) (a := 16541 / 50000) (b := 1891 / 2000)
    (by norm_num) (by norm_num)
  have hm10 := hmid_y (c0 := 7 / 2) (c1 := 6) (a := 11011 / 50000) (b := 9771 / 10000)
    (by norm_num) (by norm_num)
  have hadd_y : ∀ {f g : ℝ → ℝ}, IntegrableOn f (Set.Ioo 0 stripW) volume →
      IntegrableOn g (Set.Ioo 0 stripW) volume →
      IntegrableOn (fun y ↦ f y + g y) (Set.Ioo 0 stripW) volume := fun hf hg ↦ hf.add hg
  have hy1 := hadd_y htop_y.1 hm1.1
  have hy2 := hadd_y hy1 hm2.1
  have hy3 := hadd_y hy2 hm3.1
  have hy4 := hadd_y hy3 hm4.1
  have hy5 := hadd_y hy4 hm5.1
  have hy6 := hadd_y hy5 hm6.1
  have hy7 := hadd_y hy6 hm7.1
  have hy8 := hadd_y hy7 hm8.1
  have hy9 := hadd_y hy8 hm9.1
  have hy10 := hadd_y hy9 hm10.1
  have hy11 := hadd_y hy10 hbot_y.1
  rw [stripMeanExp_eq]
  have hfinal := setIntegral_mono_on hLHS_int hy11 measurableSet_Ioo (fun y hy ↦ by
    have h1 := mul_le_mul_of_nonneg_left (stripMeanExp_inner_x_le hy) (hpdf_nn y hy)
    linarith)
  rw [integral_add hy10 hbot_y.1, integral_add hy9 hm10.1, integral_add hy8 hm9.1,
    integral_add hy7 hm8.1, integral_add hy6 hm7.1, integral_add hy5 hm6.1,
    integral_add hy4 hm5.1, integral_add hy3 hm4.1, integral_add hy2 hm3.1,
    integral_add hy1 hm2.1, integral_add htop_y.1 hm1.1,
    htop_y.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2, hm10.2,
    hbot_y.2] at hfinal
  linarith

private theorem stripMeanExp_le_rat : stripMeanExp ≤ 9227 / 10000 := by
  have h12 := stripMeanExp_le_twelve_wedges
  have hA0 : stripA 0 = 1 / stripW := by simp [stripA]
  have hB0 : stripB 0 = stripW / 3 := by simp [stripB]
  have h1 := stripAB_closed_form (c := 3 / 20) (by norm_num)
  have h2 := stripAB_closed_form (c := 3 / 10) (by norm_num)
  have h3 := stripAB_closed_form (c := 9 / 20) (by norm_num)
  have h4 := stripAB_closed_form (c := 13 / 20) (by norm_num)
  have h5 := stripAB_closed_form (c := 17 / 20) (by norm_num)
  have h6 := stripAB_closed_form (c := 11 / 10) (by norm_num)
  have h7 := stripAB_closed_form (c := 7 / 5) (by norm_num)
  have h8 := stripAB_closed_form (c := 9 / 5) (by norm_num)
  have h9 := stripAB_closed_form (c := 12 / 5) (by norm_num)
  have h10 := stripAB_closed_form (c := 7 / 2) (by norm_num)
  have h11 := stripAB_closed_form (c := 6) (by norm_num)
  rw [hA0, hB0, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2,
    h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, stripW_eq] at h12
  clear hA0 hB0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  norm_num at h12
  have he1 : Real.exp (-(245 / 12 : ℝ)) ≤ 109 / 25000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 3 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he2 : Real.exp (-(245 / 24 : ℝ)) ≤ 79 / 5000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 3 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he3 : Real.exp (-(245 / 36 : ℝ)) ≤ 579 / 100000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 5 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he4 : Real.exp (-(245 / 52 : ℝ)) ≤ 201 / 20000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he5 : Real.exp (-(245 / 68 : ℝ)) ≤ 703 / 25000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he6 : Real.exp (-(245 / 88 : ℝ)) ≤ 1557 / 25000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he7 : Real.exp (-(35 / 16 : ℝ)) ≤ 5621 / 50000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he8 : Real.exp (-(245 / 144 : ℝ)) ≤ 18251 / 100000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he9 : Real.exp (-(245 / 192 : ℝ)) ≤ 6979 / 25000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he10 : Real.exp (-(7 / 8 : ℝ)) ≤ 41687 / 100000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have he11 : Real.exp (-(49 / 96 : ℝ)) ≤ 2401 / 4000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  linarith

private theorem swapSavingExp_ge_rat : (206 / 100000 : ℝ) ≤ swapSavingExp := by
  rw [swapSavingExp_eq, stripW_eq]
  have hs1 : Real.exp (-(7 / 8 : ℝ)) ≤ 5211 / 12500 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 7 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hs2 : Real.exp (-(21 / 8 : ℝ)) ≤ 3643 / 50000 :=
    exp_neg_le_of_sum_ge (by norm_num) (by norm_num) 8 (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
  have hs3 : (24829 / 50000 : ℝ) ≤ Real.exp (-(7 / 10 : ℝ)) := by
    have hlo := (expNegSum_bounds 7 (by norm_num : (0 : ℝ) ≤ 7 / 10)).2 (by decide)
    have hnum : (24829 / 50000 : ℝ) ≤ expNegSum 8 (7 / 10) := by
      norm_num [expNegSum, Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hlo
  have hs3_le1 : Real.exp (-(7 / 10 : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have he1_eq : -(7 / 4 : ℝ) * (1 / 2) = -(7 / 8) := by norm_num
  have he2_eq : -(7 / 4 : ℝ) * (3 / 2) = -(21 / 8) := by norm_num
  have he3_eq : -(7 / 4 : ℝ) * (2 / 5) = -(7 / 10) := by norm_num
  rw [he1_eq, he2_eq, he3_eq]
  set e1 := Real.exp (-(7 / 8 : ℝ))
  set e2 := Real.exp (-(21 / 8 : ℝ))
  set e3 := Real.exp (-(7 / 10 : ℝ))
  set S := (7 / 6 : ℝ) ^ 2 * ((1 - e1) / (259 / 100) + (e1 - e2) / (392 / 100))
  have hS_lo : (4258 / 10000 : ℝ) ≤ S := by dsimp only [S]; linarith
  have hid : S * (1 - e3) - ((1 / (7 / 4 : ℝ)) * (1 - e3) - (2 / 5) * e3) =
      (S - 4 / 7) + (34 / 35 - S) * e3 := by ring
  rw [hid]
  have hge : (4258 / 10000 - 4 / 7 : ℝ) + (34 / 35 - 4258 / 10000) * (24829 / 50000) ≤
      (S - 4 / 7) + (34 / 35 - S) * e3 := by nlinarith
  linarith

/-- Certified analytical upper bound `stripMeanExp - swapSavingExp < betaUpper` (`< 0.92117`). -/
theorem stripMeanExp_sub_swapSavingExp_lt_betaUpper :
    stripMeanExp - swapSavingExp < betaUpper := by
  have hmean := stripMeanExp_le_rat
  have hswap := swapSavingExp_ge_rat
  rw [betaUpper_eq]
  linarith

end AnalyticUpperBound

end Papers.arxiv_2109_06958
