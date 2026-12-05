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

public import Papers.arxiv_2109_06958.TSPUpperBoundMath
public import Papers.arxiv_2109_06958.TSPUpperBoundOrderStats
public import Papers.arxiv_2109_06958.TSPUpperBoundSerpentine

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Transverse `y`-Integrals and Strip Parametrization for the 1-Strip-With-Swap Heuristic

This module establishes the uniform transverse coordinate measure `yMeasure`, the exact
triangular-density formula `yDiff_integral`, the pointwise 2-bin 4-point swap lower bound
`scaledBlockSaving_ge`, the exact 4-point `y`-moment identities `swapEventY_integrals`, and the
measure-preserving parametrization `measurePreserving_stripPhi` underlying `stripExp`.

## Main definitions

- `yMeasure`: uniform probability measure on `(0, w)`.
- `swapEventY`: 2-bin transverse event on `Fin 4 → ℝ` at strip width `stripW`.
- `wStep`: piecewise-constant step weight for the 4-point swap lower bound.
- `stripMap`: measure-preserving parametrization of `(stripRect m j).halfOpen`.
- `stripExp`: expected `stripTourCost` of `k` i.i.d. uniform points in a strip of height `1 / m`.

## Main results

- `yDiff_integral`: exact triangular-density formula for `E[f |U₁ - U₂|]`.
- `scaledBlockSaving_ge` and `swapEventY_integrals`: pointwise and expected 4-point swap bounds.
- `integral_stripTourCost_eq_stripExp` and `stripExp_bounds`: translation invariance and uniform
  bounds `0 ≤ stripExp m k ≤ 1 + (k + 1) / m`.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section SingleStripExpectation

/-- Uniform probability measure on `(0, w)` (`w > 0`). -/
noncomputable def yMeasure (w : ℝ) : Measure ℝ :=
  (ENNReal.ofReal w)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) w)

theorem yMeasure_eq (w : ℝ) :
    yMeasure w = (ENNReal.ofReal w)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) w) := by
  rw [yMeasure]

theorem isProbabilityMeasure_yMeasure {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (yMeasure w) := by
  constructor
  rw [yMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- Expected value of `f |U₁ - U₂|` for `U₁, U₂ ~ Unif(0, w)` equals the triangular-density
integral `∫ y in (0, w), (2 * (w - y) / w^2) * f y`. -/
theorem yDiff_integral {w : ℝ} (hw : 0 < w) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ p : ℝ × ℝ, f |p.1 - p.2| ∂((yMeasure w).prod (yMeasure w)) =
      ∫ y in Set.Ioo (0 : ℝ) w, (2 * (w - y) / w ^ 2) * f y := by
  have : IsProbabilityMeasure (yMeasure w) := isProbabilityMeasure_yMeasure hw
  have hprod_eq : (yMeasure w).prod (yMeasure w) =
      ENNReal.ofReal (1 / w ^ 2) • (volume.prod volume).restrict (Set.Ioo 0 w ×ˢ Set.Ioo 0 w) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [smul_apply, Measure.restrict_apply (hs.prod ht), Set.prod_inter_prod,
      Measure.prod_prod, yMeasure, smul_apply, smul_apply,
      Measure.restrict_apply hs, Measure.restrict_apply ht, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hc : ENNReal.ofReal (1 / w ^ 2) = (ENNReal.ofReal w)⁻¹ * (ENNReal.ofReal w)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hw, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hw.ne']
    rw [hc]; ring
  rw [hprod_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hbox_int : IntegrableOn (fun p : ℝ × ℝ ↦ f |p.1 - p.2|)
      (Set.Ioo 0 w ×ˢ Set.Ioo 0 w) (volume.prod volume) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) w ×ˢ Set.Icc (0 : ℝ) w) :=
      isCompact_Icc.prod isCompact_Icc
    exact ((hf.comp (continuous_abs.comp
        (continuous_fst.sub continuous_snd))).continuousOn.integrableOn_compact
      hcomp).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    integral_prod _
      ((integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr hbox_int)]
  have hsec_u : ∀ u : ℝ, ∫ v : ℝ,
        (Set.Ioo 0 w ×ˢ Set.Ioo 0 w).indicator (fun p : ℝ × ℝ ↦ f |p.1 - p.2|) (u, v) ∂volume =
      if u ∈ Set.Ioo 0 w then
        (∫ y in (0 : ℝ)..u, f y) + (∫ y in (0 : ℝ)..(w - u), f y) else 0 := by
    intro u
    by_cases hu : u ∈ Set.Ioo 0 w
    · simp only [hu, ↓reduceIte]
      have hEq : (fun v : ℝ ↦ (Set.Ioo 0 w ×ˢ Set.Ioo 0 w).indicator
            (fun p : ℝ × ℝ ↦ f |p.1 - p.2|) (u, v)) =
          (Set.Ioo 0 w).indicator (fun v ↦ f |u - v|) := by
        ext v; by_cases hv : v ∈ Set.Ioo 0 w <;> simp [hu, hv]
      rw [hEq, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hw)]
      have hint1 : IntervalIntegrable (fun v ↦ f |u - v|) volume 0 u :=
        (hf.comp (continuous_abs.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun v ↦ f |u - v|) volume u w :=
        (hf.comp (continuous_abs.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      congr 1
      · have hcongr1 : ∫ v in (0 : ℝ)..u, f |u - v| = ∫ v in (0 : ℝ)..u, f (u - v) := by
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [Set.uIcc_of_le (le_of_lt hu.1)] at hv
          rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]
        rw [hcongr1, intervalIntegral.integral_comp_sub_left]; simp
      · have hcongr2 : ∫ v in u..w, f |u - v| = ∫ v in u..w, f (v - u) := by
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [Set.uIcc_of_le (le_of_lt hu.2)] at hv
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.1)]
        rw [hcongr2, intervalIntegral.integral_comp_sub_right]; simp
    · simp only [hu, ↓reduceIte]
      have hEq : (fun v : ℝ ↦ (Set.Ioo 0 w ×ˢ Set.Ioo 0 w).indicator
            (fun p : ℝ × ℝ ↦ f |p.1 - p.2|) (u, v)) = fun _ ↦ 0 := by ext v; simp [hu]
      rw [hEq, integral_zero]
  simp_rw [hsec_u]
  have hEq_u : (fun u : ℝ ↦ if u ∈ Set.Ioo 0 w then
        (∫ y in (0 : ℝ)..u, f y) + (∫ y in (0 : ℝ)..(w - u), f y) else 0) =
      (Set.Ioo 0 w).indicator (fun u ↦
        (∫ y in (0 : ℝ)..u, f y) + (∫ y in (0 : ℝ)..(w - u), f y)) := by
    ext u; simp [Set.indicator]
  rw [hEq_u, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt hw)]
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, f y
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 t)
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt
  have hF_sub : Continuous (fun u : ℝ ↦ F (w - u)) :=
    hF_cont.comp (continuous_const.sub continuous_id)
  have hsym : ∫ u in (0 : ℝ)..w, F (w - u) = ∫ u in (0 : ℝ)..w, F u := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  change (1 / w ^ 2) * ∫ u in (0 : ℝ)..w, (F u + F (w - u)) = _
  rw [intervalIntegral.integral_add (hF_cont.intervalIntegrable (μ := volume) _ _)
    (hF_sub.intervalIntegrable (μ := volume) _ _), hsym]
  have hibp : ∫ u in (0 : ℝ)..w, F u = ∫ y in (0 : ℝ)..w, (w - y) * f y := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun t : ℝ ↦ -(w - t) * F t) (F u - (w - u) * f u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(w - t)) 1 u := by
        simpa using ((hasDerivAt_const u w).fun_sub (hasDerivAt_id u)).fun_neg
      convert h1.fun_mul (hF_deriv u) using 1
      ring
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hF_cont.sub ((continuous_const.sub continuous_id).mul hf)).intervalIntegrable
        (μ := volume) _ _)
    have hF0 : F 0 = 0 := by simp [F]
    simp only [sub_self, neg_zero, zero_mul, hF0, mul_zero, sub_zero] at h0
    have hwf : Continuous (fun y : ℝ ↦ (w - y) * f y) :=
      (continuous_const.sub continuous_id).mul hf
    rw [intervalIntegral.integral_sub (hF_cont.intervalIntegrable (μ := volume) _ _)
      (hwf.intervalIntegrable (μ := volume) _ _)] at h0
    linarith
  rw [hibp, ← two_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (le_of_lt hw), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  ring

/-- The 2-bin event on `y : Fin 4 → ℝ` for the 4-point swap at strip width `w = stripW`. -/
def swapEventY (y : Fin 4 → ℝ) : Prop :=
  (y 0 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 2 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
    y 1 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 3 ∈ Set.Ioo (2 * stripW / 3) stripW) ∨
  (y 0 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 2 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
    y 1 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 3 ∈ Set.Ioo (0 : ℝ) (stripW / 3))

theorem swapEventY_iff (y : Fin 4 → ℝ) :
    swapEventY y ↔
      (y 0 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 2 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
        y 1 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 3 ∈ Set.Ioo (2 * stripW / 3) stripW) ∨
      (y 0 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 2 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
        y 1 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 3 ∈ Set.Ioo (0 : ℝ) (stripW / 3)) :=
  Iff.rfl


/-- Step-weight function `wStep X` in the pointwise 4-point swap lower bound. -/
noncomputable def wStep (X : ℝ) : ℝ :=
  if X ≤ 1 / 2 then 100 / 259 else if X ≤ 3 / 2 then 100 / 392 else 0

theorem wStep_eq (X : ℝ) :
    wStep X = if X ≤ 1 / 2 then 100 / 259 else if X ≤ 3 / 2 then 100 / 392 else 0 := by
  rw [wStep]

private theorem sqrt_add_le_sqrt_add {X₁ X₂ dy : ℝ} (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂) :
    Real.sqrt ((X₁ + X₂) ^ 2 + dy ^ 2) ≤ Real.sqrt (X₁ ^ 2 + dy ^ 2) + X₂ := by
  have hsq : X₁ ≤ Real.sqrt (X₁ ^ 2 + dy ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hnn : 0 ≤ Real.sqrt (X₁ ^ 2 + dy ^ 2) + X₂ := by positivity
  rw [Real.sqrt_le_left hnn]
  nlinarith [Real.sq_sqrt (show 0 ≤ X₁ ^ 2 + dy ^ 2 by positivity)]

private theorem sqrt_diff_ge_wStep {X a b : ℝ} (hX : 0 ≤ X) (ha : |a| ≤ 7 / 4)
    (hb : |b| ≤ 7 / 12) (hba : |b| ≤ |a|) :
    (a ^ 2 - b ^ 2) * wStep X ≤ Real.sqrt (X ^ 2 + a ^ 2) - Real.sqrt (X ^ 2 + b ^ 2) := by
  have hdiff_nn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith [sq_abs a, sq_abs b, abs_nonneg b]
  by_cases hsum0 : Real.sqrt (X ^ 2 + a ^ 2) + Real.sqrt (X ^ 2 + b ^ 2) = 0
  · have h1 : Real.sqrt (X ^ 2 + a ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (X ^ 2 + a ^ 2), Real.sqrt_nonneg (X ^ 2 + b ^ 2)]
    have h2 : X ^ 2 + a ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h1
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith [sq_abs a, sq_abs b]
    simp [ha0, hb0]
  · have hsum_pos : 0 < Real.sqrt (X ^ 2 + a ^ 2) + Real.sqrt (X ^ 2 + b ^ 2) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum0)
    have hrat : Real.sqrt (X ^ 2 + a ^ 2) - Real.sqrt (X ^ 2 + b ^ 2) =
        (a ^ 2 - b ^ 2) / (Real.sqrt (X ^ 2 + a ^ 2) + Real.sqrt (X ^ 2 + b ^ 2)) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt (show 0 ≤ X ^ 2 + a ^ 2 by positivity),
        Real.sq_sqrt (show 0 ≤ X ^ 2 + b ^ 2 by positivity)]
    rw [hrat]
    dsimp only [wStep]
    by_cases h1 : X ≤ 1 / 2
    · simp only [h1, ↓reduceIte]
      have hA : Real.sqrt (X ^ 2 + a ^ 2) ≤ 1821 / 1000 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_abs a, abs_nonneg a]
      have hB : Real.sqrt (X ^ 2 + b ^ 2) ≤ 769 / 1000 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_abs b, abs_nonneg b]
      have hS : Real.sqrt (X ^ 2 + a ^ 2) + Real.sqrt (X ^ 2 + b ^ 2) ≤ 259 / 100 := by linarith
      rw [show (a ^ 2 - b ^ 2) * (100 / 259 : ℝ) = (a ^ 2 - b ^ 2) / (259 / 100) by ring]
      exact div_le_div_of_nonneg_left hdiff_nn hsum_pos hS
    · by_cases h2 : X ≤ 3 / 2
      · simp only [h1, h2, ↓reduceIte]
        have hA : Real.sqrt (X ^ 2 + a ^ 2) ≤ 2305 / 1000 := by
          rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_abs a, abs_nonneg a]
        have hB : Real.sqrt (X ^ 2 + b ^ 2) ≤ 1610 / 1000 := by
          rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_abs b, abs_nonneg b]
        have hS : Real.sqrt (X ^ 2 + a ^ 2) + Real.sqrt (X ^ 2 + b ^ 2) ≤ 392 / 100 := by linarith
        rw [show (a ^ 2 - b ^ 2) * (100 / 392 : ℝ) = (a ^ 2 - b ^ 2) / (392 / 100) by ring]
        exact div_le_div_of_nonneg_left hdiff_nn hsum_pos hS
      · simp only [h1, h2, ↓reduceIte, mul_zero]
        exact div_nonneg hdiff_nn (le_of_lt hsum_pos)

/-- Pointwise lower bound on the rescaled 4-point block swap saving. -/
theorem scaledBlockSaving_ge {X₁ X₂ X₃ : ℝ} (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂) (h3 : 0 ≤ X₃)
    (y : Fin 4 → ℝ) :
    (if X₂ ≤ 2 / 5 then
        ({ y : Fin 4 → ℝ | swapEventY y }.indicator (fun y ↦
          ((y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) * wStep X₁ +
          ((y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) * wStep X₃ - 2 * X₂) y) else 0) ≤
      max 0 ((Real.sqrt (X₁ ^ 2 + (y 1 - y 0) ^ 2) + Real.sqrt (X₃ ^ 2 + (y 3 - y 2) ^ 2)) -
        (Real.sqrt ((X₁ + X₂) ^ 2 + (y 2 - y 0) ^ 2) +
          Real.sqrt ((X₂ + X₃) ^ 2 + (y 3 - y 1) ^ 2))) := by
  by_cases hX2 : X₂ ≤ 2 / 5
  · simp only [hX2, ↓reduceIte]
    by_cases hsw : swapEventY y
    · rw [Set.indicator_of_mem hsw]
      refine le_trans ?_ (le_max_right 0 _)
      have htri1 := sqrt_add_le_sqrt_add (dy := y 2 - y 0) h1 h2
      have htri2 : Real.sqrt ((X₂ + X₃) ^ 2 + (y 3 - y 1) ^ 2) ≤
          Real.sqrt (X₃ ^ 2 + (y 3 - y 1) ^ 2) + X₂ := by
        rw [add_comm X₂ X₃]; exact sqrt_add_le_sqrt_add (dy := y 3 - y 1) h3 h2
      have hbins : |y 1 - y 0| ≤ 7 / 4 ∧ |y 2 - y 0| ≤ 7 / 12 ∧ |y 2 - y 0| ≤ |y 1 - y 0| ∧
          |y 3 - y 2| ≤ 7 / 4 ∧ |y 3 - y 1| ≤ 7 / 12 ∧ |y 3 - y 1| ≤ |y 3 - y 2| := by
        rcases hsw with ⟨h0, h2y, h1y, h3y⟩ | ⟨h0, h2y, h1y, h3y⟩
        · rw [stripW_eq] at h0 h2y h1y h3y
          have h20 : |y 2 - y 0| ≤ 7 / 12 :=
            abs_le.mpr ⟨by linarith [h0.2, h2y.1], by linarith [h0.1, h2y.2]⟩
          have h31 : |y 3 - y 1| ≤ 7 / 12 :=
            abs_le.mpr ⟨by linarith [h1y.2, h3y.1], by linarith [h1y.1, h3y.2]⟩
          refine ⟨abs_le.mpr ⟨by linarith [h0.2, h1y.1], by linarith [h0.1, h1y.2]⟩, h20,
            le_trans h20 (le_trans (by linarith [h0.2, h1y.1]) (le_abs_self (y 1 - y 0))),
            abs_le.mpr ⟨by linarith [h2y.2, h3y.1], by linarith [h2y.1, h3y.2]⟩, h31,
            le_trans h31 (le_trans (by linarith [h2y.2, h3y.1]) (le_abs_self (y 3 - y 2)))⟩
        · rw [stripW_eq] at h0 h2y h1y h3y
          have h20 : |y 2 - y 0| ≤ 7 / 12 :=
            abs_le.mpr ⟨by linarith [h0.2, h2y.1], by linarith [h0.1, h2y.2]⟩
          have h31 : |y 3 - y 1| ≤ 7 / 12 :=
            abs_le.mpr ⟨by linarith [h1y.2, h3y.1], by linarith [h1y.1, h3y.2]⟩
          have h10 : 7 / 12 ≤ |y 1 - y 0| := by
            rw [abs_sub_comm]; exact le_trans (by linarith [h0.1, h1y.2]) (le_abs_self _)
          have h32 : 7 / 12 ≤ |y 3 - y 2| := by
            rw [abs_sub_comm]; exact le_trans (by linarith [h2y.1, h3y.2]) (le_abs_self _)
          refine ⟨abs_le.mpr ⟨by linarith [h0.2, h1y.1], by linarith [h0.1, h1y.2]⟩, h20,
            le_trans h20 h10,
            abs_le.mpr ⟨by linarith [h2y.2, h3y.1], by linarith [h2y.1, h3y.2]⟩, h31,
            le_trans h31 h32⟩
      have hg1 := sqrt_diff_ge_wStep h1 hbins.1 hbins.2.1 hbins.2.2.1
      have hg2 := sqrt_diff_ge_wStep h3 hbins.2.2.2.1 hbins.2.2.2.2.1 hbins.2.2.2.2.2
      linarith
    · rw [Set.indicator_of_notMem hsw]
      exact le_max_left 0 _
  · simp only [hX2, ↓reduceIte]
    exact le_max_left 0 _

/-- Exact 1D moments of `yMeasure stripW` on the bottom third `(0, w/3)` and top third `(2w/3, w)`.
-/
private theorem yMeasure_third_moments :
    let ν := yMeasure stripW
    let lo := Set.Ioo (0 : ℝ) (stripW / 3)
    let hi := Set.Ioo (2 * stripW / 3) stripW
    (∫ t, lo.indicator (fun _ ↦ (1 : ℝ)) t ∂ν = 1 / 3) ∧
    (∫ t, lo.indicator (fun t ↦ t) t ∂ν = stripW / 18) ∧
    (∫ t, lo.indicator (fun t ↦ t ^ 2) t ∂ν = stripW ^ 2 / 81) ∧
    (∫ t, hi.indicator (fun _ ↦ (1 : ℝ)) t ∂ν = 1 / 3) ∧
    (∫ t, hi.indicator (fun t ↦ t) t ∂ν = 5 * stripW / 18) ∧
    (∫ t, hi.indicator (fun t ↦ t ^ 2) t ∂ν = 19 * stripW ^ 2 / 81) := by
  intro ν lo hi
  have hw := stripW_pos
  have hsub_lo : lo ⊆ Set.Ioo (0 : ℝ) stripW := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hsub_hi : hi ⊆ Set.Ioo (0 : ℝ) stripW := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hred : ∀ {a b : ℝ} (hab : a ≤ b) (hsub : Set.Ioo a b ⊆ Set.Ioo 0 stripW) (f : ℝ → ℝ),
      ∫ t, (Set.Ioo a b).indicator f t ∂ν = (1 / stripW) * ∫ t in a..b, f t := fun hab hsub f ↦ by
    dsimp only [ν, yMeasure]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (le_of_lt hw), smul_eq_mul,
      one_div, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab]
  have h1 : ∀ a b : ℝ, ∫ _t in a..b, (1 : ℝ) = b - a := fun a b ↦ by simp
  have h2 : ∀ a b : ℝ, ∫ t in a..b, t = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]; ring
  have h3 : ∀ a b : ℝ, ∫ t in a..b, t ^ 2 = (b ^ 3 - a ^ 3) / 3 := fun a b ↦ by
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := fun t _ ↦ by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hred (by positivity) hsub_lo, h1]; field_simp [hw.ne']; ring
  · rw [hred (by positivity) hsub_lo, h2]; field_simp [hw.ne']; ring
  · rw [hred (by positivity) hsub_lo, h3]; field_simp [hw.ne']; ring
  · rw [hred (by linarith) hsub_hi, h1]; field_simp [hw.ne']; ring
  · rw [hred (by linarith) hsub_hi, h2]; field_simp [hw.ne']; ring
  · rw [hred (by linarith) hsub_hi, h3]; field_simp [hw.ne']; ring

/-- Exact expectations over `y : Fin 4 → ℝ` under `(yMeasure stripW)^4` on `swapEventY`. -/
theorem swapEventY_integrals :
    let μ4 := Measure.pi (fun _ : Fin 4 ↦ yMeasure stripW)
    let E := { y : Fin 4 → ℝ | swapEventY y }
    (∫ y : Fin 4 → ℝ, E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ4 = 2 / 81) ∧
    (∫ y : Fin 4 → ℝ, E.indicator (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) y ∂μ4 =
      (2 / 81) * (7 / 6) ^ 2) ∧
    (∫ y : Fin 4 → ℝ, E.indicator (fun y ↦ (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) y ∂μ4 =
      (2 / 81) * (7 / 6) ^ 2) := by
  intro μ4 E
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure stripW_pos
  let lo := Set.Ioo (0 : ℝ) (stripW / 3)
  let hi := Set.Ioo (2 * stripW / 3) stripW
  let B1 : Set (Fin 4 → ℝ) := { y | y 0 ∈ lo ∧ y 2 ∈ lo ∧ y 1 ∈ hi ∧ y 3 ∈ hi }
  let B2 : Set (Fin 4 → ℝ) := { y | y 0 ∈ hi ∧ y 2 ∈ hi ∧ y 1 ∈ lo ∧ y 3 ∈ lo }
  have hdisj : Disjoint B1 B2 := by
    rw [Set.disjoint_left]; intro y h1 h2; have := stripW_pos; linarith [h1.1.2, h2.1.1]
  have hB1_meas : MeasurableSet B1 :=
    (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
      ((measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
        ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
          (measurableSet_Ioo.preimage (measurable_pi_apply 3))))
  have hB2_meas : MeasurableSet B2 :=
    (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
      ((measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
        ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
          (measurableSet_Ioo.preimage (measurable_pi_apply 3))))
  have hm := yMeasure_third_moments
  have hprod4 : ∀ (g0 g1 g2 g3 : ℝ → ℝ),
      ∫ y : Fin 4 → ℝ, g0 (y 0) * g1 (y 1) * g2 (y 2) * g3 (y 3) ∂μ4 =
        (∫ t, g0 t ∂yMeasure stripW) * (∫ t, g1 t ∂yMeasure stripW) *
        (∫ t, g2 t ∂yMeasure stripW) * (∫ t, g3 t ∂yMeasure stripW) := fun g0 g1 g2 g3 ↦ by
    let g : Fin 4 → ℝ → ℝ := ![g0, g1, g2, g3]
    have hEq : (fun y : Fin 4 → ℝ ↦ g0 (y 0) * g1 (y 1) * g2 (y 2) * g3 (y 3)) =
        fun y ↦ ∏ i : Fin 4, g i (y i) := funext fun y ↦ by
      simp [Fin.prod_univ_four, g]
    rw [hEq, integral_fintype_prod_eq_prod]
    simp [Fin.prod_univ_four, g]
  have hB1_ind : ∀ (f0 f1 f2 f3 : ℝ → ℝ) (y : Fin 4 → ℝ),
      B1.indicator (fun y ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) y =
        lo.indicator f0 (y 0) * hi.indicator f1 (y 1) *
        lo.indicator f2 (y 2) * hi.indicator f3 (y 3) := fun f0 f1 f2 f3 y ↦ by
    by_cases h0 : y 0 ∈ lo <;> by_cases h1 : y 1 ∈ hi <;>
      by_cases h2 : y 2 ∈ lo <;> by_cases h3 : y 3 ∈ hi <;>
      simp [B1, h0, h1, h2, h3]
  have hB2_ind : ∀ (f0 f1 f2 f3 : ℝ → ℝ) (y : Fin 4 → ℝ),
      B2.indicator (fun y ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) y =
        hi.indicator f0 (y 0) * lo.indicator f1 (y 1) *
        hi.indicator f2 (y 2) * lo.indicator f3 (y 3) := fun f0 f1 f2 f3 y ↦ by
    by_cases h0 : y 0 ∈ hi <;> by_cases h1 : y 1 ∈ lo <;>
      by_cases h2 : y 2 ∈ hi <;> by_cases h3 : y 3 ∈ lo <;>
      simp [B2, h0, h1, h2, h3]
  have hE_eq : E = B1 ∪ B2 := by ext y; rfl
  have hsplit_swap : ∀ (F : (Fin 4 → ℝ) → ℝ),
      E.indicator F = fun y ↦ B1.indicator F y + B2.indicator F y := fun F ↦ by
    ext y
    rw [hE_eq, Set.indicator_union_of_disjoint hdisj]
  have hae : ∀ᵐ y : Fin 4 → ℝ ∂μ4, ∀ i : Fin 4, y i ∈ Set.Ioo (0 : ℝ) stripW := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ yMeasure stripW) i
    have h1 : ∀ᵐ t : ℝ ∂yMeasure stripW, t ∈ Set.Ioo (0 : ℝ) stripW := by
      rw [ae_iff]
      change yMeasure stripW (Set.Ioo (0 : ℝ) stripW)ᶜ = 0
      rw [yMeasure, smul_apply, Measure.restrict_apply measurableSet_Ioo.compl]
      simp
    exact hmp.quasiMeasurePreserving.ae h1
  have hint_poly_B12 : ∀ (F : (Fin 4 → ℝ) → ℝ), Continuous F →
      Integrable (B1.indicator F) μ4 ∧ Integrable (B2.indicator F) μ4 := fun F hF ↦ by
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) stripW) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
    constructor
    · refine Integrable.of_bound
        (hF.measurable.indicator hB1_meas).aestronglyMeasurable (max C 0) ?_
      filter_upwards [hae] with y hy
      by_cases h1 : y ∈ B1
      · rw [Set.indicator_of_mem h1]
        exact le_trans (hC y fun i _ ↦ ⟨le_of_lt (hy i).1, le_of_lt (hy i).2⟩) (le_max_left _ _)
      · rw [Set.indicator_of_notMem h1]; simp
    · refine Integrable.of_bound
        (hF.measurable.indicator hB2_meas).aestronglyMeasurable (max C 0) ?_
      filter_upwards [hae] with y hy
      by_cases h2 : y ∈ B2
      · rw [Set.indicator_of_mem h2]
        exact le_trans (hC y fun i _ ↦ ⟨le_of_lt (hy i).1, le_of_lt (hy i).2⟩) (le_max_left _ _)
      · rw [Set.indicator_of_notMem h2]; simp
  have hgoal2 : ∫ y : Fin 4 → ℝ,
        E.indicator (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) y ∂μ4 =
      (2 / 81) * (7 / 6) ^ 2 := by
    have hcont : Continuous (fun y : Fin 4 → ℝ ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) := by fun_prop
    rw [hsplit_swap, integral_add (hint_poly_B12 _ hcont).1 (hint_poly_B12 _ hcont).2]
    have heval : ∀ (S : Set (Fin 4 → ℝ)),
        (∀ F : (Fin 4 → ℝ) → ℝ, Continuous F → Integrable (S.indicator F) μ4) →
        (∫ y : Fin 4 → ℝ, S.indicator (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) y ∂μ4) =
          (∫ y, S.indicator (fun y ↦ (1 : ℝ) * (y 1) ^ 2 * 1 * 1) y ∂μ4) -
          (∫ y, S.indicator (fun y ↦ (1 : ℝ) * 1 * (y 2) ^ 2 * 1) y ∂μ4) -
          2 * (∫ y, S.indicator (fun y ↦ y 0 * y 1 * 1 * 1) y ∂μ4) +
          2 * (∫ y, S.indicator (fun y ↦ y 0 * 1 * y 2 * 1) y ∂μ4) := by
      intro S hInt
      have ht1 := hInt (fun y ↦ (1 : ℝ) * (y 1) ^ 2 * 1 * 1) (by fun_prop)
      have ht2 := hInt (fun y ↦ (1 : ℝ) * 1 * (y 2) ^ 2 * 1) (by fun_prop)
      have ht3 := hInt (fun y ↦ y 0 * y 1 * 1 * 1) (by fun_prop)
      have ht4 := hInt (fun y ↦ y 0 * 1 * y 2 * 1) (by fun_prop)
      have hdecomp : S.indicator (fun y : Fin 4 → ℝ ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) =
          fun y ↦ (S.indicator (fun y ↦ (1 : ℝ) * (y 1) ^ 2 * 1 * 1) y -
              S.indicator (fun y ↦ (1 : ℝ) * 1 * (y 2) ^ 2 * 1) y) -
            2 * S.indicator (fun y ↦ y 0 * y 1 * 1 * 1) y +
            2 * S.indicator (fun y ↦ y 0 * 1 * y 2 * 1) y := by
        ext y
        by_cases h : y ∈ S
        · simp only [Set.indicator_of_mem h]; ring
        · simp only [Set.indicator_of_notMem h]; ring
      have hs12 : Integrable (fun y ↦ S.indicator (fun y ↦ (1 : ℝ) * (y 1) ^ 2 * 1 * 1) y -
          S.indicator (fun y ↦ (1 : ℝ) * 1 * (y 2) ^ 2 * 1) y) μ4 := ht1.sub ht2
      have hs123 : Integrable (fun y ↦ (S.indicator (fun y ↦ (1 : ℝ) * (y 1) ^ 2 * 1 * 1) y -
          S.indicator (fun y ↦ (1 : ℝ) * 1 * (y 2) ^ 2 * 1) y) -
          2 * S.indicator (fun y ↦ y 0 * y 1 * 1 * 1) y) μ4 := hs12.sub (ht3.const_mul 2)
      rw [hdecomp, integral_add hs123 (ht4.const_mul 2), integral_sub hs12 (ht3.const_mul 2),
        integral_sub ht1 ht2, integral_const_mul, integral_const_mul]
    have hB1_int : ∀ (f0 f1 f2 f3 : ℝ → ℝ),
        ∫ y : Fin 4 → ℝ, B1.indicator (fun y ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) y ∂μ4 =
          (∫ t, lo.indicator f0 t ∂yMeasure stripW) * (∫ t, hi.indicator f1 t ∂yMeasure stripW) *
          (∫ t, lo.indicator f2 t ∂yMeasure stripW) * (∫ t, hi.indicator f3 t ∂yMeasure stripW) :=
      fun f0 f1 f2 f3 ↦ by
        have hEq : B1.indicator (fun y : Fin 4 → ℝ ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) =
            fun y ↦ lo.indicator f0 (y 0) * hi.indicator f1 (y 1) *
              lo.indicator f2 (y 2) * hi.indicator f3 (y 3) := funext (hB1_ind f0 f1 f2 f3)
        rw [hEq, hprod4]
    have hB2_int : ∀ (f0 f1 f2 f3 : ℝ → ℝ),
        ∫ y : Fin 4 → ℝ, B2.indicator (fun y ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) y ∂μ4 =
          (∫ t, hi.indicator f0 t ∂yMeasure stripW) * (∫ t, lo.indicator f1 t ∂yMeasure stripW) *
          (∫ t, hi.indicator f2 t ∂yMeasure stripW) * (∫ t, lo.indicator f3 t ∂yMeasure stripW) :=
      fun f0 f1 f2 f3 ↦ by
        have hEq : B2.indicator (fun y : Fin 4 → ℝ ↦ f0 (y 0) * f1 (y 1) * f2 (y 2) * f3 (y 3)) =
            fun y ↦ hi.indicator f0 (y 0) * lo.indicator f1 (y 1) *
              hi.indicator f2 (y 2) * lo.indicator f3 (y 3) := funext (hB2_ind f0 f1 f2 f3)
        rw [hEq, hprod4]
    have h1 := heval B1 fun F hF ↦ (hint_poly_B12 F hF).1
    have h2 := heval B2 fun F hF ↦ (hint_poly_B12 F hF).2
    rw [hB1_int (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1) (fun _ ↦ 1),
      hB1_int (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1),
      hB1_int (fun t ↦ t) (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 1),
      hB1_int (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ t) (fun _ ↦ 1)] at h1
    rw [hB2_int (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1) (fun _ ↦ 1),
      hB2_int (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1),
      hB2_int (fun t ↦ t) (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 1),
      hB2_int (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ t) (fun _ ↦ 1)] at h2
    rw [h1, h2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, stripW_eq]
    ring
  refine ⟨?_, hgoal2, ?_⟩
  · rw [hsplit_swap, integral_add (hint_poly_B12 _ continuous_const).1
      (hint_poly_B12 _ continuous_const).2]
    have h1 : ∫ y : Fin 4 → ℝ, B1.indicator (fun _ ↦ (1 : ℝ)) y ∂μ4 = 1 / 81 := by
      have hEq : B1.indicator (fun _ ↦ (1 : ℝ)) =
          fun y ↦ lo.indicator (fun _ ↦ (1 : ℝ)) (y 0) * hi.indicator (fun _ ↦ 1) (y 1) *
            lo.indicator (fun _ ↦ 1) (y 2) * hi.indicator (fun _ ↦ 1) (y 3) :=
        funext fun y ↦ by simpa using hB1_ind (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) y
      rw [hEq, hprod4, hm.1, hm.2.2.2.1]; norm_num
    have h2 : ∫ y : Fin 4 → ℝ, B2.indicator (fun _ ↦ (1 : ℝ)) y ∂μ4 = 1 / 81 := by
      have hEq : B2.indicator (fun _ ↦ (1 : ℝ)) =
          fun y ↦ hi.indicator (fun _ ↦ (1 : ℝ)) (y 0) * lo.indicator (fun _ ↦ 1) (y 1) *
            hi.indicator (fun _ ↦ 1) (y 2) * lo.indicator (fun _ ↦ 1) (y 3) :=
        funext fun y ↦ by simpa using hB2_ind (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) y
      rw [hEq, hprod4, hm.1, hm.2.2.2.1]; norm_num
    rw [h1, h2]; norm_num
  · let τ : Equiv.Perm (Fin 4) := Fin.revPerm
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) τ.symm
    have hmp : MeasurePreserving e μ4 μ4 :=
      measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ yMeasure stripW) τ.symm
    have he_app : ∀ (y : Fin 4 → ℝ) (i : Fin 4), e y i = y (Fin.rev i) := fun y i ↦ by
      change (Equiv.piCongrLeft (fun _ : Fin 4 ↦ ℝ) τ.symm) y i = y (Fin.rev i)
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ ℝ) τ.symm y (τ i)
      simpa [τ] using h
    have hsw : ∀ y : Fin 4 → ℝ, swapEventY (e y) ↔ swapEventY y := fun y ↦ by
      simp only [swapEventY, he_app]
      change (y 3 ∈ lo ∧ y 1 ∈ lo ∧ y 2 ∈ hi ∧ y 0 ∈ hi) ∨
        (y 3 ∈ hi ∧ y 1 ∈ hi ∧ y 2 ∈ lo ∧ y 0 ∈ lo) ↔ _
      tauto
    have hfun : E.indicator (fun y : Fin 4 → ℝ ↦ (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) =
        fun y ↦ E.indicator (fun z : Fin 4 → ℝ ↦ (z 1 - z 0) ^ 2 - (z 2 - z 0) ^ 2) (e y) := by
      ext y
      by_cases hy : swapEventY y
      · have hey : e y ∈ E := (hsw y).mpr hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hey]
        simp only [he_app]
        change (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2 = (y 2 - y 3) ^ 2 - (y 1 - y 3) ^ 2
        ring
      · have hey : e y ∉ E := fun h ↦ hy ((hsw y).mp h)
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hey]
    rw [hfun]
    exact (hmp.integral_comp e.measurableEmbedding
      (E.indicator (fun z : Fin 4 → ℝ ↦ (z 1 - z 0) ^ 2 - (z 2 - z 0) ^ 2))).trans hgoal2

/-- Measure-preserving parametrization of `(stripRect m j).halfOpen` by `(0, 1) × (0, stripW)`. -/
noncomputable def stripMap (m : ℕ) (j : Fin m) (p : ℝ × ℝ) : Plane :=
  !₂[p.1, (j.val : ℝ) / (m : ℝ) + p.2 / ((m : ℝ) * stripW)]

theorem stripMap_eq (m : ℕ) (j : Fin m) (p : ℝ × ℝ) :
    stripMap m j p = !₂[p.1, (j.val : ℝ) / (m : ℝ) + p.2 / ((m : ℝ) * stripW)] := by
  rw [stripMap]

private theorem measurePreserving_stripMap {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    MeasurePreserving (stripMap m j) (unitIooMeasure.prod (yMeasure stripW))
      (uniformMeasure (stripRect m j).halfOpen) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw := stripW_pos
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure hw
  have hs_pos : 0 < (m : ℝ) * stripW := mul_pos hm_pos hw
  have hmeas : Measurable (stripMap m j) := by
    have heq : stripMap m j = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘
        (fun p : ℝ × ℝ ↦ ![p.1, (j.val : ℝ) / (m : ℝ) + p.2 / ((m : ℝ) * stripW)]) := rfl
    rw [heq]
    refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun a ↦ ?_)
    fin_cases a
    · exact measurable_fst
    · exact measurable_const.add (measurable_snd.div_const _)
  refine ⟨hmeas, ?_⟩
  have hvol_strip : volume (stripRect m j).halfOpen = ENNReal.ofReal (1 / (m : ℝ)) := by
    rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h, one_mul]
  let e2 : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp_e2 : MeasurePreserving e2 volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow (α := ℝ)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpush_eq :
      Measure.map e2 (Measure.map (stripMap m j) (unitIooMeasure.prod (yMeasure stripW))) =
      Measure.map e2 (uniformMeasure (stripRect m j).halfOpen) := by
    rw [Measure.map_map e2.measurable hmeas]
    let g2 : ℝ → ℝ := fun y ↦ (j.val : ℝ) / (m : ℝ) + y / ((m : ℝ) * stripW)
    have hcomp : e2 ∘ stripMap m j = Prod.map id g2 := funext fun ⟨u, y⟩ ↦ by
      simp [e2, stripMap, g2]
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    have hg2 : Measure.map g2 (yMeasure stripW) =
        ENNReal.ofReal (m : ℝ) • volume.restrict
          (Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) := by
      have hg2_meas : Measurable g2 := by fun_prop
      have hscale : Measure.map (fun y : ℝ ↦ y / ((m : ℝ) * stripW)) volume =
          ENNReal.ofReal ((m : ℝ) * stripW) • volume := by
        have hEq : (fun y : ℝ ↦ y / ((m : ℝ) * stripW)) = fun y ↦ (((m : ℝ) * stripW)⁻¹) * y :=
          funext fun y ↦ by rw [div_eq_inv_mul]
        rw [hEq, Real.map_volume_mul_left (inv_ne_zero hs_pos.ne'), inv_inv, abs_of_pos hs_pos]
      have hshift : Measure.map (fun y : ℝ ↦ (j.val : ℝ) / (m : ℝ) + y) volume = volume :=
        (measurePreserving_add_left volume ((j.val : ℝ) / (m : ℝ))).map_eq
      have hmap_vol : Measure.map g2 volume = ENNReal.ofReal ((m : ℝ) * stripW) • volume := by
        have hEq : g2 = (fun y ↦ (j.val : ℝ) / (m : ℝ) + y) ∘
            (fun y ↦ y / ((m : ℝ) * stripW)) := rfl
        rw [hEq, ← Measure.map_map (by fun_prop) (by fun_prop), hscale, Measure.map_smul, hshift]
        fun_prop
      have hpre : g2 ⁻¹' Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) =
          Set.Ioo (0 : ℝ) stripW := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Ioo, g2]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · have : 0 < y / ((m : ℝ) * stripW) := by linarith
            exact (div_pos_iff_of_pos_right hs_pos).mp this
          · have : y / ((m : ℝ) * stripW) < 1 / (m : ℝ) := by linarith
            rw [div_lt_div_iff₀ hs_pos hm_pos] at this; nlinarith
        · rintro ⟨h1, h2⟩
          refine ⟨by linarith [div_pos h1 hs_pos], ?_⟩
          have : y / ((m : ℝ) * stripW) < 1 / (m : ℝ) := by
            rw [div_lt_div_iff₀ hs_pos hm_pos]; nlinarith
          linarith
      rw [yMeasure, Measure.map_smul]
      · have hres : Measure.map g2 (volume.restrict (Set.Ioo (0 : ℝ) stripW)) =
            (Measure.map g2 volume).restrict
              (Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) := by
          conv_lhs => rw [← hpre]
          exact (Measure.restrict_map hg2_meas measurableSet_Ioo).symm
        rw [hres, hmap_vol, Measure.restrict_smul, smul_smul,
          ← ENNReal.ofReal_inv_of_pos hw, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [hw.ne']
      · exact hg2_meas.aemeasurable
    rw [hg2]
    have hprod_lhs : unitIooMeasure.prod (ENNReal.ofReal (m : ℝ) •
          volume.restrict (Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)))) =
        ENNReal.ofReal (m : ℝ) • (volume.prod volume).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ
            Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) := by
      have : IsFiniteMeasure (ENNReal.ofReal (m : ℝ) • volume.restrict
          (Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)))) := by
        constructor
        rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [smul_apply, Measure.restrict_apply (hs.prod ht), Set.prod_inter_prod,
        Measure.prod_prod, unitIooMeasure_eq, smul_apply,
        Measure.restrict_apply hs, Measure.restrict_apply ht, smul_eq_mul, smul_eq_mul]
      ring
    rw [hprod_lhs, uniformMeasure_eq, hvol_strip, Measure.map_smul]
    · have he2_pre : e2 ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ
          Set.Ico ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) =
          (stripRect m j).halfOpen := by
        ext p
        simp [e2, Rect.mem_halfOpen_iff, stripRect_x0, stripRect_w, stripRect_y0, stripRect_h]
      rw [← he2_pre,
        ← Measure.restrict_map e2.measurable (measurableSet_Ico.prod measurableSet_Ico),
        hmp_e2.map_eq]
      have hinv : (ENNReal.ofReal (1 / (m : ℝ)))⁻¹ = ENNReal.ofReal (m : ℝ) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; simp
      rw [hinv]
      congr 1
      have hae : (Set.Ioo (0 : ℝ) 1 ×ˢ
            Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)))
          =ᵐ[volume.prod volume] (Set.Ico (0 : ℝ) 1 ×ˢ
            Set.Ico ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) := by
        have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
            (p.1 ∈ Set.Ioo (0 : ℝ) 1 ↔ p.1 ∈ Set.Ico (0 : ℝ) 1) :=
          Measure.quasiMeasurePreserving_fst.ae Ioo_ae_eq_Ico
        have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
            (p.2 ∈ Set.Ioo ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) ↔
              p.2 ∈ Set.Ico ((j.val : ℝ) / (m : ℝ)) ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ))) :=
          Measure.quasiMeasurePreserving_snd.ae Ioo_ae_eq_Ico
        filter_upwards [h1, h2] with ⟨x, y⟩ hx hy
        exact and_congr hx hy
      exact Measure.restrict_congr_set hae
    · exact e2.measurable.aemeasurable
  have hback := congrArg (Measure.map e2.symm) hpush_eq
  simpa [Measure.map_map e2.symm.measurable e2.measurable] using hback

theorem measurePreserving_stripPhi {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (k : ℕ) :
    MeasurePreserving (fun (p : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) ↦
        stripMap m j (p.1 i, p.2 i))
      ((Measure.pi fun _ : Fin k ↦ unitIooMeasure).prod
        (Measure.pi fun _ : Fin k ↦ yMeasure stripW))
      (Measure.pi fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen) := by
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure stripW_pos
  have : IsProbabilityMeasure (uniformMeasure (stripRect m j).halfOpen) :=
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  have hmp_zip := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    (fun _ ↦ unitIooMeasure) (fun _ ↦ yMeasure stripW)).symm
  have hmp_pi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin k ↦ unitIooMeasure.prod (yMeasure stripW))
    (fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen)
    fun _ ↦ measurePreserving_stripMap hm j
  exact hmp_pi.comp hmp_zip

/-- Expected 1-strip-with-swap cost for `k` i.i.d. uniform points in a strip of height `1 / m`
(independent of the strip index `j`, computed on strip `0`). -/
noncomputable def stripExp (m k : ℕ) : ℝ :=
  if hm : 1 ≤ m then
    ∫ pts : Fin k → Plane, stripTourCost m ⟨0, hm⟩ pts
      ∂Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen)
  else 0

theorem stripExp_eq_of_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    stripExp m k = ∫ pts : Fin k → Plane, stripTourCost m ⟨0, hm⟩ pts
      ∂Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen) := by
  simp only [stripExp, hm, ↓reduceDIte]

/-- For every strip index `j : Fin m`, the expected `stripTourCost` of `k` i.i.d. uniform points
in `stripRect m j` equals `stripExp m k` (and `stripTourCost` is integrable). -/
theorem integral_stripTourCost_eq_stripExp {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (k : ℕ) :
    Integrable (stripTourCost m j (k := k))
      (Measure.pi fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen) ∧
    ∫ pts : Fin k → Plane, stripTourCost m j pts
        ∂Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen) =
      stripExp m k := by
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure stripW_pos
  have : ∀ j' : Fin m, IsProbabilityMeasure (uniformMeasure (stripRect m j').halfOpen) := fun j' ↦
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  let μj := Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen)
  have hint_j : Integrable (stripTourCost m j (k := k)) μj := by
    refine Integrable.of_bound (measurable_stripTourCost m j k).aestronglyMeasurable
      (1 + ((k : ℝ) + 1) / (m : ℝ)) ?_
    have hae : ∀ᵐ pts : Fin k → Plane ∂μj, ∀ i : Fin k, pts i ∈ (stripRect m j).halfOpen := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ uniformMeasure (stripRect m j).halfOpen) i
      have h1 : ∀ᵐ p : Plane ∂uniformMeasure (stripRect m j).halfOpen,
          p ∈ (stripRect m j).halfOpen := by
        rw [ae_iff]
        change uniformMeasure (stripRect m j).halfOpen (stripRect m j).halfOpenᶜ = 0
        rw [uniformMeasure_eq, smul_apply,
          Measure.restrict_apply (stripRect m j).measurableSet_halfOpen.compl]
        simp
      exact hmp.quasiMeasurePreserving.ae h1
    filter_upwards [hae] with pts hpts
    rw [Real.norm_of_nonneg (stripTourCost_nonneg m j pts)]
    exact stripTourCost_le hm j hpts
  refine ⟨hint_j, ?_⟩
  have hpull : ∀ j' : Fin m,
      ∫ pts : Fin k → Plane, stripTourCost m j' pts
          ∂Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m j').halfOpen) =
        ∫ p : (Fin k → ℝ) × (Fin k → ℝ),
          stripTourCost m j' (fun i ↦ stripMap m j' (p.1 i, p.2 i))
          ∂((Measure.pi fun _ : Fin k ↦ unitIooMeasure).prod
            (Measure.pi fun _ : Fin k ↦ yMeasure stripW)) := fun j' ↦ by
    have hmp := measurePreserving_stripPhi hm j' k
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_stripTourCost m j' k).aestronglyMeasurable]
  rw [stripExp_eq_of_pos hm, hpull j, hpull ⟨0, hm⟩]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  by_cases hk : 0 < k
  · rw [stripTourCost_eq_of_pos m j hk, stripTourCost_eq_of_pos m ⟨0, hm⟩ hk]
    have hsort_eq : (fun t : Fin k ↦ stripMap m j (x t, y t) 0) = x := funext fun _ ↦ rfl
    have hsort_eq0 : (fun t : Fin k ↦ stripMap m ⟨0, hm⟩ (x t, y t) 0) = x := funext fun _ ↦ rfl
    have hdist_eq : ∀ u₁ y₁ u₂ y₂ : ℝ,
        dist (stripMap m j (u₁, y₁)) (stripMap m j (u₂, y₂)) =
          dist (stripMap m ⟨0, hm⟩ (u₁, y₁)) (stripMap m ⟨0, hm⟩ (u₂, y₂)) := fun u₁ y₁ u₂ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        ← Real.sqrt_sq (norm_nonneg (stripMap m j (u₁, y₁) - stripMap m j (u₂, y₂))),
        ← Real.sqrt_sq (norm_nonneg (stripMap m ⟨0, hm⟩ (u₁, y₁) - stripMap m ⟨0, hm⟩ (u₂, y₂))),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [stripMap, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_zero, zero_div, zero_add,
        Real.norm_eq_abs, sq_abs]
      congr 2; ring
    have hleft_eq : ∀ u₁ y₁ : ℝ,
        dist (stripLeftPt m j) (stripMap m j (u₁, y₁)) =
          dist (stripLeftPt m ⟨0, hm⟩) (stripMap m ⟨0, hm⟩ (u₁, y₁)) := fun u₁ y₁ ↦ by
      have h1 : stripLeftPt m j = stripMap m j (0, 0) := by
        rw [stripLeftPt_eq]; ext a; fin_cases a <;> simp [stripMap]
      have h2 : stripLeftPt m ⟨0, hm⟩ = stripMap m ⟨0, hm⟩ (0, 0) := by
        rw [stripLeftPt_eq]; ext a; fin_cases a <;> simp [stripMap]
      rw [h1, h2]; exact hdist_eq 0 0 u₁ y₁
    have hright_eq : ∀ u₁ y₁ : ℝ,
        dist (stripMap m j (u₁, y₁)) (stripRightPt m j) =
          dist (stripMap m ⟨0, hm⟩ (u₁, y₁)) (stripRightPt m ⟨0, hm⟩) := fun u₁ y₁ ↦ by
      have h1 : stripRightPt m j = stripMap m j (1, 0) := by
        rw [stripRightPt_eq]; ext a; fin_cases a <;> simp [stripMap]
      have h2 : stripRightPt m ⟨0, hm⟩ = stripMap m ⟨0, hm⟩ (1, 0) := by
        rw [stripRightPt_eq]; ext a; fin_cases a <;> simp [stripMap]
      rw [h1, h2]; exact hdist_eq u₁ y₁ 1 0
    simp only [hsort_eq, hsort_eq0, hleft_eq, hright_eq, hdist_eq, fourPtSaving_eq]
  · have hk0 : k = 0 := by omega
    subst hk0; simp [stripTourCost_zero]

/-- Uniform nonnegativity and deterministic upper bound `0 ≤ stripExp m k ≤ 1 + (k + 1) / m`. -/
theorem stripExp_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ stripExp m k ∧ stripExp m k ≤ 1 + ((k : ℝ) + 1) / (m : ℝ) := by
  have : IsProbabilityMeasure (uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen) :=
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  let μ0 := Measure.pi (fun _ : Fin k ↦ uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen)
  have hint := (integral_stripTourCost_eq_stripExp hm ⟨0, hm⟩ k).1
  rw [stripExp_eq_of_pos hm]
  constructor
  · exact integral_nonneg fun pts ↦ stripTourCost_nonneg m ⟨0, hm⟩ pts
  · have hae : ∀ᵐ pts : Fin k → Plane ∂μ0, ∀ i : Fin k, pts i ∈ (stripRect m ⟨0, hm⟩).halfOpen := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have hmp := measurePreserving_eval
        (fun _ : Fin k ↦ uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen) i
      have h1 : ∀ᵐ p : Plane ∂uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen,
          p ∈ (stripRect m ⟨0, hm⟩).halfOpen := by
        rw [ae_iff]
        change uniformMeasure (stripRect m ⟨0, hm⟩).halfOpen (stripRect m ⟨0, hm⟩).halfOpenᶜ = 0
        rw [uniformMeasure_eq, smul_apply,
          Measure.restrict_apply (stripRect m ⟨0, hm⟩).measurableSet_halfOpen.compl]
        simp
      exact hmp.quasiMeasurePreserving.ae h1
    have hle := integral_mono_ae hint (integrable_const (1 + ((k : ℝ) + 1) / (m : ℝ)))
      (hae.mono fun pts hpts ↦ stripTourCost_le hm ⟨0, hm⟩ hpts)
    simpa [integral_const, probReal_univ] using hle


end SingleStripExpectation

end Papers.arxiv_2109_06958
