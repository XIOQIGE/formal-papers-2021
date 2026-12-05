module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjun Deng, Yan Jiang, Hongyu Liu, Kai
   Zhang, "On new surface-localized transmission eigenmodes", arXiv:2103.08415v1,
   https://arxiv.org/abs/2103.08415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08415.Defs
public import PaperLib.Analysis.Approximation.ExtendedChebyshev.BesselDerivZero
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Radial Bessel Localization Estimates and Carlini Barrier

This module establishes the radial `L²` energy localization estimates for Bessel modes
`r ↦ r J_ν(κ r)²` used in Theorems 2.2, 2.3, and 2.4 of Youjun Deng, Yan Jiang, Hongyu Liu,
and Kai Zhang, *On new surface-localized transmission eigenmodes* (`arXiv:2103.08415v1`):

1. Convexity of `r ↦ r J_ν(κ r)²` on `(0, 1]` for `0 < κ ≤ ν` via Bessel's ODE (Equation (2.19)),
   the tangent-triangle lower bound on `∫_0^1 r J_ν(κ r)² dr` (Figure 1), and upper bounds on
   the radial energy ratio.
2. The Carlini auxiliary function `φ(x) = x exp(√(1 - x²)) / (1 + √(1 - x²))`, its derivative
   and strict monotonicity on `[0, 1]`, and the differential Carlini barrier bounding
   `J_ν(x₁) / J_ν(x₂)` by `(φ(x₁ / ν) / φ(x₂ / ν))^ν`.
3. The internal-mode denominator lower bound for `κ ≥ ν` and the two master radial localization
   limit theorems for `κ_m / ν_m → c ∈ (0, 1)` (external modes `v_m`) and
   `κ_m / ν_m → 1⁺` (internal modes `w_m`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.Real Real Set TopologicalSpace
open scoped Real Topology

namespace Papers.arxiv_2103_08415

/-! ### Section 1: Radial Bessel energy integrand, convexity, and tangent-triangle bound -/

/-- The weighted radial Bessel energy integrand `r ↦ r J_ν(κ r)²`. -/
def radialBesselIntegrand (ν κ r : ℝ) : ℝ :=
  r * besselJ ν (κ * r) ^ 2

/-- Evaluation lemma for `radialBesselIntegrand`. -/
@[simp]
theorem radialBesselIntegrand_apply (ν κ r : ℝ) :
    radialBesselIntegrand ν κ r = r * besselJ ν (κ * r) ^ 2 := by rfl

/-- The weighted radial Bessel energy integral `∫ r in 0..R, r J_ν(κ r)²`. -/
def radialBesselIntegral (ν κ R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, radialBesselIntegrand ν κ r

/-- Unfolding lemma for `radialBesselIntegral`. -/
lemma radialBesselIntegral_def (ν κ R : ℝ) :
    radialBesselIntegral ν κ R = ∫ r in (0 : ℝ)..R, radialBesselIntegrand ν κ r := by rfl

/-- The radial `L²` energy localization ratio
`(∫ r in 0..τ, r J_ν(κ r)²) / (∫ r in 0..1, r J_ν(κ r)²)`. -/
def radialBesselRatio (ν κ τ : ℝ) : ℝ :=
  radialBesselIntegral ν κ τ / radialBesselIntegral ν κ 1

/-- Unfolding lemma for `radialBesselRatio`. -/
lemma radialBesselRatio_def (ν κ τ : ℝ) :
    radialBesselRatio ν κ τ = radialBesselIntegral ν κ τ / radialBesselIntegral ν κ 1 := by rfl

/-- For positive order `ν > 0`, `besselJ ν` is continuous on `ℝ`. -/
private lemma continuous_besselJ_of_pos {ν : ℝ} (hν : 0 < ν) : Continuous (besselJ ν) := by
  have hfun : besselJ ν = fun r : ℝ ↦ (r / 2) ^ ν * besselJOrderReduced ν (r ^ 2) :=
    funext (besselJ_eq_rpow_mul_besselJOrderReduced ν)
  rw [hfun]
  exact ((continuous_id.div_const 2).rpow_const fun _ ↦ Or.inr hν.le).mul
    ((contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2))

/-- Positivity of `J_ν(x)`, `J_ν'(x)`, and nonnegativity of `J_{ν+1}(x)` for `0 < x ≤ ν`. -/
private lemma besselJ_pos_deriv_pos_of_le_order {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx : x ≤ ν) :
    0 < besselJ ν x ∧ 0 < deriv (besselJ ν) x ∧ 0 ≤ besselJ (ν + 1) x := by
  have hlt_d : x < besselJDerivOrderZero ν 1 := lt_of_le_of_lt hx (lt_besselJDerivOrderZero_one hν)
  have hlt_z : x < besselJOrderZero ν 1 :=
    lt_trans hlt_d (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν)
  exact ⟨besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0 hlt_z,
    deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hx0 hlt_d,
    besselJ_add_one_nonneg_of_nonneg_of_le_first_zero (by linarith) hx0.le hlt_z.le⟩

/-- For `ν > 0`, the radial energy integrand `radialBesselIntegrand ν κ` is continuous on `ℝ`. -/
theorem continuous_radialBesselIntegrand {ν : ℝ} (hν : 0 < ν) (κ : ℝ) :
    Continuous (radialBesselIntegrand ν κ) := by
  change Continuous fun r : ℝ ↦ r * besselJ ν (κ * r) ^ 2
  exact continuous_id.mul
    (((continuous_besselJ_of_pos hν).comp (continuous_const.mul continuous_id)).pow 2)

/-- Nonnegativity of `radialBesselIntegrand ν κ r` for `r ≥ 0`. -/
theorem radialBesselIntegrand_nonneg (ν κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialBesselIntegrand ν κ r :=
  mul_nonneg hr (sq_nonneg _)

/-- Nonnegativity of `radialBesselIntegral ν κ R` for `R ≥ 0`. -/
theorem radialBesselIntegral_nonneg (ν κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ radialBesselIntegral ν κ R :=
  intervalIntegral.integral_nonneg hR fun _ hr ↦ radialBesselIntegrand_nonneg ν κ hr.1

/-- Nonnegativity of `radialBesselRatio ν κ τ` for `τ ≥ 0`. -/
theorem radialBesselRatio_nonneg (ν κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ radialBesselRatio ν κ τ :=
  div_nonneg (radialBesselIntegral_nonneg ν κ hτ)
    (radialBesselIntegral_nonneg ν κ zero_le_one)

/-- For `0 < ν` and `0 < κ ≤ j'_{ν, 1}`, the radial energy integrand is monotone on `[0, 1]`. -/
theorem monotoneOn_radialBesselIntegrand {ν κ : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hκ : κ ≤ besselJDerivOrderZero ν 1) :
    MonotoneOn (radialBesselIntegrand ν κ) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hmono := (strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one hν).monotoneOn
  have h1 : κ * r₁ ∈ Icc 0 (besselJDerivOrderZero ν 1) :=
    ⟨mul_nonneg hκ0.le hr₁.1, by nlinarith [hr₁.2]⟩
  have h2 : κ * r₂ ∈ Icc 0 (besselJDerivOrderZero ν 1) :=
    ⟨mul_nonneg hκ0.le hr₂.1, by nlinarith [hr₂.2]⟩
  have hJ0 : 0 ≤ besselJ ν (κ * r₁) :=
    besselJ_nonneg_of_nonneg_of_le_first_zero (by linarith) h1.1
      (le_trans h1.2 (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν).le)
  have hJle : besselJ ν (κ * r₁) ≤ besselJ ν (κ * r₂) :=
    hmono h1 h2 (mul_le_mul_of_nonneg_left hr₁₂ hκ0.le)
  exact mul_le_mul hr₁₂ (by nlinarith) (sq_nonneg _) hr₂.1

/-- Upper bound on the radial energy integral over `[0, τ]` when `κ * τ ≤ j'_{ν, 1}`. -/
theorem radialBesselIntegral_le_sq_mul {ν κ τ : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hτ0 : 0 ≤ τ) (hκτ : κ * τ ≤ besselJDerivOrderZero ν 1) :
    radialBesselIntegral ν κ τ ≤ τ ^ 2 * besselJ ν (κ * τ) ^ 2 := by
  have hmono := (strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one hν).monotoneOn
  have hle : radialBesselIntegral ν κ τ ≤ ∫ _ in (0 : ℝ)..τ, (τ * besselJ ν (κ * τ) ^ 2) := by
    refine intervalIntegral.integral_mono_on hτ0
      ((continuous_radialBesselIntegrand hν κ).intervalIntegrable 0 τ)
      intervalIntegrable_const fun r hr ↦ ?_
    have hr_mem : κ * r ∈ Icc 0 (besselJDerivOrderZero ν 1) :=
      ⟨mul_nonneg hκ0.le hr.1, le_trans (mul_le_mul_of_nonneg_left hr.2 hκ0.le) hκτ⟩
    have hJ0 : 0 ≤ besselJ ν (κ * r) :=
      besselJ_nonneg_of_nonneg_of_le_first_zero (by linarith) hr_mem.1
        (le_trans hr_mem.2 (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν).le)
    have hJle : besselJ ν (κ * r) ≤ besselJ ν (κ * τ) :=
      hmono hr_mem ⟨mul_nonneg hκ0.le hτ0, hκτ⟩ (mul_le_mul_of_nonneg_left hr.2 hκ0.le)
    exact mul_le_mul hr.2 (by nlinarith) (sq_nonneg _) hτ0
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [hle]

/-- First derivative of `radialBesselIntegrand ν κ` on `(0, ∞)`. -/
private lemma hasDerivAt_radialBesselIntegrand {ν κ r : ℝ} (hκ0 : 0 < κ) (hr : 0 < r) :
    HasDerivAt (radialBesselIntegrand ν κ)
      (besselJ ν (κ * r) ^ 2 + 2 * κ * r * besselJ ν (κ * r) * deriv (besselJ ν) (κ * r)) r := by
  have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ r := by
    simpa using (hasDerivAt_id' r).const_mul κ
  have hJ : HasDerivAt (fun t : ℝ ↦ besselJ ν (κ * t)) (deriv (besselJ ν) (κ * r) * κ) r :=
    ((analyticAt_besselJ ν (mul_pos hκ0 hr)).differentiableAt.hasDerivAt).comp r hmul
  have hprod := (hasDerivAt_id' r).fun_mul (hJ.fun_pow 2)
  change HasDerivAt (fun t : ℝ ↦ t * besselJ ν (κ * t) ^ 2) _ r
  convert hprod using 1
  ring

/-- Explicit second derivative of `radialBesselIntegrand ν κ` on `(0, ∞)` using Bessel's ODE. -/
private lemma hasDerivAt_radialBesselIntegrand_deriv {ν κ r : ℝ} (hκ0 : 0 < κ) (hr : 0 < r) :
    HasDerivAt
      (fun t : ℝ ↦
        besselJ ν (κ * t) ^ 2 + 2 * κ * t * besselJ ν (κ * t) * deriv (besselJ ν) (κ * t))
      (2 * κ * besselJ ν (κ * r) * deriv (besselJ ν) (κ * r) +
        2 * κ ^ 2 * r * deriv (besselJ ν) (κ * r) ^ 2 +
        2 * (ν ^ 2 / r - κ ^ 2 * r) * besselJ ν (κ * r) ^ 2) r := by
  have hκr : 0 < κ * r := mul_pos hκ0 hr
  have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ r := by
    simpa using (hasDerivAt_id' r).const_mul κ
  have hJ : HasDerivAt (fun t : ℝ ↦ besselJ ν (κ * t)) (deriv (besselJ ν) (κ * r) * κ) r :=
    ((analyticAt_besselJ ν hκr).differentiableAt.hasDerivAt).comp r hmul
  have hJ' : HasDerivAt (fun t : ℝ ↦ deriv (besselJ ν) (κ * t))
      (deriv (deriv (besselJ ν)) (κ * r) * κ) r :=
    ((analyticAt_deriv_besselJ ν hκr).differentiableAt.hasDerivAt).comp r hmul
  have h2a : HasDerivAt (fun t : ℝ ↦ 2 * κ * t) (2 * κ) r := by
    simpa using (hasDerivAt_id' r).const_mul (2 * κ)
  have hsum := (hJ.fun_pow 2).fun_add ((h2a.fun_mul hJ).fun_mul hJ')
  have hode := sq_mul_deriv_deriv_besselJ_add ν hκr
  convert hsum using 1
  field_simp [hr.ne']
  linear_combination -2 * besselJ ν (κ * r) * hode

/-- On `(0, 1]` with `0 < κ ≤ ν`, the radial integrand lies above its tangent line at `r = 1`. -/
private lemma tangent_le_radialBesselIntegrand {ν κ r : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hκ : κ ≤ ν) (hr : r ∈ Ioc (0 : ℝ) 1) :
    besselJ ν κ ^ 2 +
      (besselJ ν κ ^ 2 + 2 * κ * besselJ ν κ * deriv (besselJ ν) κ) * (r - 1) ≤
        radialBesselIntegrand ν κ r := by
  let f' : ℝ → ℝ := fun t ↦
    besselJ ν (κ * t) ^ 2 + 2 * κ * t * besselJ ν (κ * t) * deriv (besselJ ν) (κ * t)
  have hf'_deriv : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt f'
      (2 * κ * besselJ ν (κ * t) * deriv (besselJ ν) (κ * t) +
        2 * κ ^ 2 * t * deriv (besselJ ν) (κ * t) ^ 2 +
        2 * (ν ^ 2 / t - κ ^ 2 * t) * besselJ ν (κ * t) ^ 2) t :=
    fun t ht ↦ hasDerivAt_radialBesselIntegrand_deriv hκ0 ht.1
  have hf'_mono : MonotoneOn f' (Ioc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hf'_deriv t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hf'_deriv t ⟨ht.1, ht.2.le⟩).deriv]
        have ht0 : 0 < t := ht.1
        obtain ⟨hJpos, hJ'pos, _⟩ :=
          besselJ_pos_deriv_pos_of_le_order hν (mul_pos hκ0 ht0) (by nlinarith [ht.2])
        have hdiff : 0 ≤ ν ^ 2 / t - κ ^ 2 * t := by
          rw [sub_nonneg, le_div_iff₀ ht0]
          have hκt : κ * t ≤ ν := by nlinarith [ht.2]
          have hsq : (κ * t) ^ 2 ≤ ν ^ 2 := by nlinarith [mul_pos hκ0 ht0]
          nlinarith
        have h1 : 0 ≤ 2 * κ * besselJ ν (κ * t) * deriv (besselJ ν) (κ * t) := by positivity
        have h2 : 0 ≤ 2 * κ ^ 2 * t * deriv (besselJ ν) (κ * t) ^ 2 := by positivity
        have h3 : 0 ≤ 2 * (ν ^ 2 / t - κ ^ 2 * t) * besselJ ν (κ * t) ^ 2 := by positivity
        linarith)
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp [radialBesselIntegrand]
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (radialBesselIntegrand ν κ) f' hr1
      (continuous_radialBesselIntegrand hν κ).continuousOn
      (fun t ht ↦ hasDerivAt_radialBesselIntegrand hκ0 (lt_trans hr.1 ht.1))
    have hc_le := hf'_mono ⟨lt_trans hr.1 hc.1, hc.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hc.2.le
    rw [hceq, div_le_iff₀ (sub_pos.mpr hr1)] at hc_le
    simp only [f', radialBesselIntegrand, mul_one, one_mul] at hc_le ⊢
    linarith

/-- Area of the tangent triangle beneath `r ↦ r J_ν(κ r)²` at `r = 1`. -/
def tangentTriangleArea (ν κ : ℝ) : ℝ :=
  (1 / 2) * besselJ ν κ ^ 3 / (besselJ ν κ + 2 * κ * deriv (besselJ ν) κ)

/-- Evaluation lemma for `tangentTriangleArea`. -/
@[simp]
theorem tangentTriangleArea_apply (ν κ : ℝ) :
    tangentTriangleArea ν κ =
      (1 / 2) * besselJ ν κ ^ 3 / (besselJ ν κ + 2 * κ * deriv (besselJ ν) κ) := by rfl

/-- Tangent-triangle lower bound on the full-ball radial Bessel integral for `0 < κ ≤ ν`. -/
theorem tangentTriangleArea_le_radialBesselIntegral {ν κ : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hκ : κ ≤ ν) :
    tangentTriangleArea ν κ ≤ radialBesselIntegral ν κ 1 := by
  obtain ⟨ha, hb, _⟩ := besselJ_pos_deriv_pos_of_le_order hν hκ0 hκ
  set a := besselJ ν κ
  set b := deriv (besselJ ν) κ
  set D := a + 2 * κ * b
  have hD : 0 < D := by positivity
  set l := a / D
  have hl0 : 0 < l := div_pos ha hD
  have hl1 : l < 1 := (div_lt_one hD).mpr (by nlinarith)
  have hcont := continuous_radialBesselIntegrand hν κ
  have hsplit : radialBesselIntegral ν κ 1 =
      (∫ r in (0 : ℝ)..(1 - l), radialBesselIntegrand ν κ r) +
        (∫ r in (1 - l)..1, radialBesselIntegrand ν κ r) := by
    rw [radialBesselIntegral_def, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : 0 ≤ ∫ r in (0 : ℝ)..(1 - l), radialBesselIntegrand ν κ r :=
    intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
      radialBesselIntegrand_nonneg ν κ hr.1
  let p : ℝ → ℝ := fun r ↦ a ^ 2 + a * D * (r - 1)
  have hp_int_able : IntervalIntegrable p volume (1 - l) 1 :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.intervalIntegrable _ _
  have hp_le : ∫ r in (1 - l)..1, p r ≤ ∫ r in (1 - l)..1, radialBesselIntegrand ν κ r := by
    refine intervalIntegral.integral_mono_on (by linarith) hp_int_able
      (hcont.intervalIntegrable _ _) fun r hr ↦ ?_
    have htan := tangent_le_radialBesselIntegrand hν hκ0 hκ ⟨by linarith [hr.1], hr.2⟩
    convert htan using 1
    simp only [p, D]
    ring
  have hp_int : ∫ r in (1 - l)..1, p r = tangentTriangleArea ν κ := by
    let P : ℝ → ℝ := fun r ↦ a ^ 2 * r + a * D / 2 * (r - 1) ^ 2
    have hP : ∀ r ∈ uIcc (1 - l) 1, HasDerivAt P (p r) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t) (a ^ 2) r := by
        simpa using (hasDerivAt_id' r).const_mul (a ^ 2)
      have h2 := (((hasDerivAt_id' r).sub_const 1).pow 2).const_mul (a * D / 2)
      convert h1.add h2 using 1
      dsimp only [p]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hp_int_able, tangentTriangleArea_apply]
    change (a ^ 2 * 1 + a * D / 2 * (1 - 1) ^ 2) -
      (a ^ 2 * (1 - a / D) + a * D / 2 * ((1 - a / D) - 1) ^ 2) = (1 / 2) * a ^ 3 / D
    field_simp [hD.ne']
    ring
  linarith

/-- Combined radial energy ratio upper bound for `0 < κ ≤ ν` and `τ ∈ (0, 1)`. -/
theorem radialBesselRatio_le_of_le_order {ν κ τ : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hκ : κ ≤ ν) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    radialBesselRatio ν κ τ ≤
      2 * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν κ) ^ 2 *
        (1 + 2 * κ * (deriv (besselJ ν) κ / besselJ ν κ)) := by
  obtain ⟨hJpos, hJ'pos, _⟩ := besselJ_pos_deriv_pos_of_le_order hν hκ0 hκ
  have hDpos : 0 < besselJ ν κ + 2 * κ * deriv (besselJ ν) κ := by positivity
  have htri_pos : 0 < tangentTriangleArea ν κ := by rw [tangentTriangleArea_apply]; positivity
  have hκ_lt_d : κ < besselJDerivOrderZero ν 1 :=
    lt_of_le_of_lt hκ (lt_besselJDerivOrderZero_one hν)
  have hnum := radialBesselIntegral_le_sq_mul hν hκ0 hτ.1.le (by nlinarith [hτ.2, hκ_lt_d])
  have hden := tangentTriangleArea_le_radialBesselIntegral hν hκ0 hκ
  have hdiv : radialBesselRatio ν κ τ ≤
      (τ ^ 2 * besselJ ν (κ * τ) ^ 2) / tangentTriangleArea ν κ := by
    rw [radialBesselRatio_def]
    exact div_le_div₀ (by positivity) hnum htri_pos hden
  refine le_trans hdiv (le_of_eq ?_)
  rw [tangentTriangleArea_apply]
  field_simp [hJpos.ne', hDpos.ne']

/-- Order-linear radial energy ratio upper bound for `0 < κ ≤ ν` and `τ ∈ (0, 1)`. -/
theorem radialBesselRatio_le_mul_order {ν κ τ : ℝ} (hν : 0 < ν) (hκ0 : 0 < κ)
    (hκ : κ ≤ ν) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    radialBesselRatio ν κ τ ≤
      2 * (1 + 2 * ν) * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν κ) ^ 2 := by
  obtain ⟨hJpos, _, hJ1_nonneg⟩ := besselJ_pos_deriv_pos_of_le_order hν hκ0 hκ
  have hfactor : 1 + 2 * κ * (deriv (besselJ ν) κ / besselJ ν κ) ≤ 1 + 2 * ν := by
    have h1 : deriv (besselJ ν) κ / besselJ ν κ ≤ ν / κ :=
      (div_le_iff₀ hJpos).mpr (by rw [deriv_besselJ ν hκ0]; linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
    have h3 : 2 * κ * (ν / κ) = 2 * ν := by field_simp [hκ0.ne']
    linarith
  calc radialBesselRatio ν κ τ
      ≤ 2 * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν κ) ^ 2 *
          (1 + 2 * κ * (deriv (besselJ ν) κ / besselJ ν κ)) :=
        radialBesselRatio_le_of_le_order hν hκ0 hκ hτ
    _ ≤ 2 * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν κ) ^ 2 * (1 + 2 * ν) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = 2 * (1 + 2 * ν) * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν κ) ^ 2 := by ring

/-! ### Section 2: Carlini auxiliary function `φ` and differential Carlini barrier -/

/-- The Carlini auxiliary function `φ(x) = x exp(√(1 - x²)) / (1 + √(1 - x²))`. -/
def carliniPhi (x : ℝ) : ℝ :=
  x * Real.exp (Real.sqrt (1 - x ^ 2)) / (1 + Real.sqrt (1 - x ^ 2))

/-- Evaluation lemma for `carliniPhi`. -/
@[simp]
theorem carliniPhi_apply (x : ℝ) :
    carliniPhi x = x * Real.exp (Real.sqrt (1 - x ^ 2)) / (1 + Real.sqrt (1 - x ^ 2)) := by rfl

/-- Value of `carliniPhi` at `0`. -/
theorem carliniPhi_zero : carliniPhi 0 = 0 := by simp [carliniPhi]

/-- Value of `carliniPhi` at `1`. -/
theorem carliniPhi_one : carliniPhi 1 = 1 := by simp [carliniPhi]

/-- Global continuity of `carliniPhi` on `ℝ`. -/
theorem continuous_carliniPhi : Continuous carliniPhi := by
  change Continuous fun x : ℝ ↦
    x * Real.exp (Real.sqrt (1 - x ^ 2)) / (1 + Real.sqrt (1 - x ^ 2))
  have hs : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_id.mul (Real.continuous_exp.comp hs)).div (continuous_const.add hs)
    fun x ↦ by linarith [Real.sqrt_nonneg (1 - x ^ 2)]

/-- Strict positivity of `carliniPhi` on `(0, 1)`. -/
theorem carliniPhi_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < carliniPhi x := by
  rw [carliniPhi_apply]
  exact div_pos (mul_pos hx.1 (Real.exp_pos _)) (by linarith [Real.sqrt_nonneg (1 - x ^ 2)])

/-- Strict positivity of `carliniPhi` on `(0, 1]`. -/
private lemma carliniPhi_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < carliniPhi x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp
  · exact carliniPhi_pos ⟨hx.1, hx1⟩

/-- Expanded derivative formula for `carliniPhi` on `(0, 1)`. -/
theorem hasDerivAt_carliniPhi_expanded {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt carliniPhi
      ((1 - x ^ 2 + Real.sqrt (1 - x ^ 2)) * Real.exp (Real.sqrt (1 - x ^ 2)) /
        (1 + Real.sqrt (1 - x ^ 2)) ^ 2) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * x ^ (2 - 1) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).fun_pow 2)
  have hsqrt := hinner.sqrt h1x.ne'
  have hden_ne : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith
  have hquot := ((hasDerivAt_id' x).fun_mul hsqrt.exp).fun_div
    ((hasDerivAt_const x (1 : ℝ)).fun_add hsqrt) hden_ne
  change HasDerivAt (fun t : ℝ ↦
    t * Real.exp (Real.sqrt (1 - t ^ 2)) / (1 + Real.sqrt (1 - t ^ 2))) _ x
  convert hquot using 1
  field_simp [hs_pos.ne', hden_ne]
  ring

/-- Multiplicative derivative formula `φ'(x) = (√(1 - x²) / x) φ(x)` on `(0, 1)`. -/
theorem hasDerivAt_carliniPhi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt carliniPhi (Real.sqrt (1 - x ^ 2) / x * carliniPhi x) x := by
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hden_ne : 1 + Real.sqrt (1 - x ^ 2) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  convert hasDerivAt_carliniPhi_expanded hx using 1
  rw [carliniPhi_apply]
  field_simp [hx.1.ne', hden_ne]
  linear_combination hsq

/-- `carliniPhi` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_carliniPhi : StrictMonoOn carliniPhi (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_carliniPhi.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_carliniPhi hx).deriv]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])) hx.1) (carliniPhi_pos hx)

/-- On `[0, 1)`, `carliniPhi x < 1`. -/
theorem carliniPhi_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : carliniPhi x < 1 := by
  have h := strictMonoOn_carliniPhi ⟨hx0, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1
  rwa [carliniPhi_one] at h

/-- Differential lower bound on the logarithmic derivative of `J_ν` on `(0, ν)`. -/
private lemma sqrt_div_mul_besselJ_lt_deriv {ν x : ℝ} (hν : 0 < ν) (hx : x ∈ Ioo (0 : ℝ) ν) :
    Real.sqrt (ν ^ 2 - x ^ 2) / x * besselJ ν x < deriv (besselJ ν) x := by
  have hratio := besselJ_pos_and_ratio_lt_of_le_add_one hν hx.1 (by linarith [hx.2])
  have hden1 : 0 < ν + Real.sqrt (ν ^ 2 - x ^ 2) := by
    linarith [Real.sqrt_nonneg (ν ^ 2 - x ^ 2)]
  have hfrac_lt : x / (ν + 1 + Real.sqrt ((ν + 1) ^ 2 - x ^ 2)) <
      x / (ν + Real.sqrt (ν ^ 2 - x ^ 2)) :=
    div_lt_div_of_pos_left hx.1 hden1
      (by linarith [Real.sqrt_le_sqrt (show ν ^ 2 - x ^ 2 ≤ (ν + 1) ^ 2 - x ^ 2 by nlinarith)])
  have hrat : x / (ν + Real.sqrt (ν ^ 2 - x ^ 2)) = (ν - Real.sqrt (ν ^ 2 - x ^ 2)) / x := by
    have hsq : Real.sqrt (ν ^ 2 - x ^ 2) ^ 2 = ν ^ 2 - x ^ 2 :=
      Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    rw [div_eq_div_iff hden1.ne' hx.1.ne']
    nlinarith [hsq]
  have hJ1_lt : besselJ (ν + 1) x < (ν - Real.sqrt (ν ^ 2 - x ^ 2)) / x * besselJ ν x := by
    rw [← hrat]
    exact lt_trans hratio.2 (mul_lt_mul_of_pos_right hfrac_lt hratio.1)
  rw [deriv_besselJ ν hx.1]
  have halg : ν / x * besselJ ν x - (ν - Real.sqrt (ν ^ 2 - x ^ 2)) / x * besselJ ν x =
      Real.sqrt (ν ^ 2 - x ^ 2) / x * besselJ ν x := by ring
  linarith

/-- Exact Carlini ratio upper bound for `J_ν(x₁) / J_ν(x₂)` on `(0, ν]`. -/
theorem besselJ_div_besselJ_le_carliniPhi_rpow {ν x₁ x₂ : ℝ} (hν : 0 < ν)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ ν) :
    besselJ ν x₁ / besselJ ν x₂ ≤ (carliniPhi (x₁ / ν) / carliniPhi (x₂ / ν)) ^ ν := by
  let g : ℝ → ℝ := fun t ↦ Real.log (besselJ ν t) - ν * Real.log (carliniPhi (t / ν))
  have hJpos_on : ∀ t ∈ Ioc (0 : ℝ) ν, 0 < besselJ ν t := fun t ht ↦
    (besselJ_pos_and_ratio_lt_of_le_add_one hν ht.1 (by linarith [ht.2])).1
  have hPpos_on : ∀ t ∈ Ioc (0 : ℝ) ν, 0 < carliniPhi (t / ν) := fun t ht ↦
    carliniPhi_pos_of_mem_Ioc ⟨div_pos ht.1 hν, (div_le_one hν).mpr ht.2⟩
  have hg_cont : ContinuousOn g (Ioc (0 : ℝ) ν) :=
    ((continuous_besselJ_of_pos hν).continuousOn.log fun t ht ↦ (hJpos_on t ht).ne').sub
      (continuousOn_const.mul ((continuous_carliniPhi.comp (continuous_id.div_const ν))
        |>.continuousOn.log fun t ht ↦ (hPpos_on t ht).ne'))
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) ν,
      HasDerivAt g (deriv (besselJ ν) t / besselJ ν t - Real.sqrt (ν ^ 2 - t ^ 2) / t) t := by
    intro t ht
    have hlogJ := ((analyticAt_besselJ ν ht.1).differentiableAt.hasDerivAt).log
      (hJpos_on t ⟨ht.1, ht.2.le⟩).ne'
    have htν : t / ν ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hν, (div_lt_one hν).mpr ht.2⟩
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / ν) (1 / ν) t := by
      simpa using (hasDerivAt_id' t).div_const ν
    have hPhi := (hasDerivAt_carliniPhi htν).comp t hdiv
    have hlogPhi := (hPhi.log (carliniPhi_pos htν).ne').const_mul ν
    dsimp only [Function.comp_apply] at hlogPhi
    have hsimp : ν * (Real.sqrt (1 - (t / ν) ^ 2) / (t / ν) * carliniPhi (t / ν) * (1 / ν) /
        carliniPhi (t / ν)) = Real.sqrt (ν ^ 2 - t ^ 2) / t := by
      have hrad : Real.sqrt (1 - (t / ν) ^ 2) = Real.sqrt (ν ^ 2 - t ^ 2) / ν := by
        rw [show 1 - (t / ν) ^ 2 = (ν ^ 2 - t ^ 2) / ν ^ 2 by field_simp [hν.ne'],
          Real.sqrt_div (by nlinarith [ht.1, ht.2]), Real.sqrt_sq hν.le]
      rw [hrad]
      have hPne : carliniPhi (t / ν) ≠ 0 := (carliniPhi_pos htν).ne'
      field_simp [hν.ne', ht.1.ne', hPne]
    rw [hsimp] at hlogPhi
    exact hlogJ.fun_sub hlogPhi
  have hg_mono : MonotoneOn g (Ioc (0 : ℝ) ν) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 ν) hg_cont
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hg_deriv t ht).deriv, sub_nonneg]
        exact le_of_lt ((lt_div_iff₀ (hJpos_on t ⟨ht.1, ht.2.le⟩)).mpr
          (sqrt_div_mul_besselJ_lt_deriv hν ht)))
  have hgle := hg_mono ⟨hx₁, le_trans hx₁₂ hx₂⟩ ⟨lt_of_lt_of_le hx₁ hx₁₂, hx₂⟩ hx₁₂
  have hJ1 := hJpos_on x₁ ⟨hx₁, le_trans hx₁₂ hx₂⟩
  have hJ2 := hJpos_on x₂ ⟨lt_of_lt_of_le hx₁ hx₁₂, hx₂⟩
  have hP1 := hPpos_on x₁ ⟨hx₁, le_trans hx₁₂ hx₂⟩
  have hP2 := hPpos_on x₂ ⟨lt_of_lt_of_le hx₁ hx₁₂, hx₂⟩
  have hlog : Real.log (besselJ ν x₁ / besselJ ν x₂) ≤
      Real.log ((carliniPhi (x₁ / ν) / carliniPhi (x₂ / ν)) ^ ν) := by
    rw [Real.log_div hJ1.ne' hJ2.ne', Real.log_rpow (div_pos hP1 hP2),
      Real.log_div hP1.ne' hP2.ne']
    simp only [g] at hgle
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (div_pos hJ1 hJ2), Real.exp_log (Real.rpow_pos_of_pos (div_pos hP1 hP2) ν)]
    at hexp

/-- Carlini ratio upper bound when `0 < x₁ ≤ ν ≤ x₂ ≤ j'_{ν, 1}`. -/
theorem besselJ_div_besselJ_le_carliniPhi_rpow_of_ge_order {ν x₁ x₂ : ℝ} (hν : 0 < ν)
    (hx₁ : 0 < x₁) (hx₁ν : x₁ ≤ ν) (hνx₂ : ν ≤ x₂) (hx₂ : x₂ ≤ besselJDerivOrderZero ν 1) :
    besselJ ν x₁ / besselJ ν x₂ ≤ carliniPhi (x₁ / ν) ^ ν := by
  have hJ1_pos := (besselJ_pos_and_ratio_lt_of_le_add_one hν hx₁ (by linarith)).1
  have hJν_pos := (besselJ_pos_and_ratio_lt_of_le_add_one hν hν (by linarith)).1
  have hJν_le : besselJ ν ν ≤ besselJ ν x₂ :=
    (strictMonoOn_besselJ_Icc_besselJDerivOrderZero_one hν).monotoneOn
      ⟨hν.le, (lt_besselJDerivOrderZero_one hν).le⟩ ⟨le_trans hν.le hνx₂, hx₂⟩ hνx₂
  have hstep2 := besselJ_div_besselJ_le_carliniPhi_rpow hν hx₁ hx₁ν le_rfl
  rw [div_self hν.ne', carliniPhi_one, div_one] at hstep2
  exact le_trans (div_le_div_of_nonneg_left hJ1_pos.le hJν_pos hJν_le) hstep2

/-! ### Section 3: Internal-mode denominator bound and radial localization limits -/

/-- Upper bound on the radial energy ratio when `κ ≥ ν` and `κ * τ ≤ ν`. -/
theorem radialBesselRatio_le_of_gt_order {ν κ τ : ℝ} (hν : 0 < ν) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hκτ : κ * τ ≤ ν) (hνκ : ν ≤ κ) :
    radialBesselRatio ν κ τ ≤
      2 * (1 + 2 * ν) * (κ / ν) ^ 2 * τ ^ 2 * carliniPhi (κ * τ / ν) ^ (2 * ν) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le hν hνκ
  have hcont := continuous_radialBesselIntegrand hν κ
  have hνκ0 : 0 < ν / κ := div_pos hν hκ0
  have hnum := radialBesselIntegral_le_sq_mul hν hκ0 hτ.1.le
    (le_trans hκτ (lt_besselJDerivOrderZero_one hν).le)
  have hsub_le : ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r ≤
      radialBesselIntegral ν κ 1 := by
    rw [radialBesselIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (ν / κ)) (hcont.intervalIntegrable (ν / κ) 1)]
    have htail : 0 ≤ ∫ r in (ν / κ)..1, radialBesselIntegrand ν κ r :=
      intervalIntegral.integral_nonneg ((div_le_one hκ0).mpr hνκ) fun r hr ↦
        radialBesselIntegrand_nonneg ν κ (le_trans hνκ0.le hr.1)
    linarith
  have hscale : ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r =
      (ν / κ) ^ 2 * radialBesselIntegral ν ν 1 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := radialBesselIntegrand ν κ) (a := (0 : ℝ)) (b := 1) (c := ν / κ) hνκ0.ne'
    simp only [mul_zero, mul_one] at hcomp
    have hfeq : (fun u : ℝ ↦ radialBesselIntegrand ν κ (ν / κ * u)) =
        fun u : ℝ ↦ (ν / κ) * radialBesselIntegrand ν ν u := by
      ext u
      simp only [radialBesselIntegrand_apply]
      rw [show κ * (ν / κ * u) = ν * u by field_simp [hκ0.ne']]
      ring
    rw [hfeq, intervalIntegral.integral_const_mul] at hcomp
    have hmul := congrArg ((ν / κ) * ·) hcomp
    have hlhs : (ν / κ) * ((ν / κ)⁻¹ • ∫ x in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ x) =
        ∫ x in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ x := by
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hνκ0.ne', one_mul]
    rw [hlhs] at hmul
    rw [← hmul, radialBesselIntegral_def]
    ring
  obtain ⟨hJν_pos, hJν'_pos, hJν1_nonneg⟩ := besselJ_pos_deriv_pos_of_le_order hν hν le_rfl
  have hD_le : besselJ ν ν + 2 * ν * deriv (besselJ ν) ν ≤ (1 + 2 * ν) * besselJ ν ν := by
    have hd : deriv (besselJ ν) ν ≤ besselJ ν ν := by
      rw [deriv_besselJ ν hν, div_self hν.ne', one_mul]; linarith
    nlinarith
  have htri_lb : besselJ ν ν ^ 2 / (2 * (1 + 2 * ν)) ≤ tangentTriangleArea ν ν := by
    rw [tangentTriangleArea_apply]
    refine le_trans (le_of_eq (by field_simp [hJν_pos.ne']))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_le)
  have hden_lb : (ν / κ) ^ 2 * (besselJ ν ν ^ 2 / (2 * (1 + 2 * ν))) ≤
      radialBesselIntegral ν κ 1 := by
    calc (ν / κ) ^ 2 * (besselJ ν ν ^ 2 / (2 * (1 + 2 * ν)))
        ≤ (ν / κ) ^ 2 * tangentTriangleArea ν ν :=
          mul_le_mul_of_nonneg_left htri_lb (sq_nonneg _)
      _ ≤ (ν / κ) ^ 2 * radialBesselIntegral ν ν 1 :=
          mul_le_mul_of_nonneg_left (tangentTriangleArea_le_radialBesselIntegral hν hν le_rfl)
            (sq_nonneg _)
      _ = ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r := hscale.symm
      _ ≤ radialBesselIntegral ν κ 1 := hsub_le
  have hratio_step : radialBesselRatio ν κ τ ≤
      2 * (1 + 2 * ν) * (κ / ν) ^ 2 * τ ^ 2 * (besselJ ν (κ * τ) / besselJ ν ν) ^ 2 := by
    have hdiv : radialBesselRatio ν κ τ ≤
        (τ ^ 2 * besselJ ν (κ * τ) ^ 2) /
          ((ν / κ) ^ 2 * (besselJ ν ν ^ 2 / (2 * (1 + 2 * ν)))) := by
      rw [radialBesselRatio_def]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden_lb
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [hν.ne', hκ0.ne', hJν_pos.ne']
  have hcarl := besselJ_div_besselJ_le_carliniPhi_rpow hν (mul_pos hκ0 hτ.1) hκτ le_rfl
  rw [div_self hν.ne', carliniPhi_one, div_one] at hcarl
  have hJκτ_pos := (besselJ_pos_and_ratio_lt_of_le_add_one hν (mul_pos hκ0 hτ.1) (by linarith)).1
  have hP_pos := carliniPhi_pos_of_mem_Ioc ⟨div_pos (mul_pos hκ0 hτ.1) hν, (div_le_one hν).mpr hκτ⟩
  have hsq : (besselJ ν (κ * τ) / besselJ ν ν) ^ 2 ≤ carliniPhi (κ * τ / ν) ^ (2 * ν) := by
    have h1 : (besselJ ν (κ * τ) / besselJ ν ν) ^ 2 ≤ (carliniPhi (κ * τ / ν) ^ ν) ^ 2 := by
      have h0 : 0 ≤ besselJ ν (κ * τ) / besselJ ν ν := div_nonneg hJκτ_pos.le hJν_pos.le
      nlinarith
    rwa [← Real.rpow_natCast (carliniPhi (κ * τ / ν) ^ ν) 2, ← Real.rpow_mul hP_pos.le,
      Nat.cast_ofNat, mul_comm ν 2] at h1
  exact le_trans hratio_step (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Exponential decay of `(1 + 2 x) * q ^ (2 x)` as `x → ∞` for `0 < q < 1`. -/
private lemma tendsto_linear_mul_rpow_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x : ℝ ↦ (1 + 2 * x) * q ^ (2 * x)) atTop (𝓝 0) := by
  set a : ℝ := -(2 * Real.log q)
  have ha : 0 < a := by linarith [Real.log_neg hq0 hq1]
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-(a * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun x : ℝ ↦ (a * x) ^ 1 * Real.exp (-(a * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
  have hcomb : Tendsto (fun x : ℝ ↦
      Real.exp (-(a * x)) + (2 / a) * ((a * x) ^ 1 * Real.exp (-(a * x)))) atTop (𝓝 0) := by
    simpa using h1.add (h2.const_mul (2 / a))
  refine hcomb.congr fun x ↦ ?_
  rw [Real.rpow_def_of_pos hq0, show Real.log q * (2 * x) = -(a * x) by simp only [a]; ring,
    pow_one]
  field_simp [ha.ne']

/-- External-mode radial localization limit: if `ν_m → ∞` and `κ_m / ν_m → c ∈ (0, 1)`, then
`radialBesselRatio (ν_m) (κ_m) τ → 0` for every `τ ∈ (0, 1)`. -/
theorem tendsto_radialBesselRatio_zero_of_div_tendsto_lt_one {ν κ : ℕ → ℝ} {c τ : ℝ}
    (hν : Tendsto ν atTop atTop) (hc0 : 0 < c) (hc1 : c < 1)
    (hκ : Tendsto (fun m ↦ κ m / ν m) atTop (𝓝 c)) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m ↦ radialBesselRatio (ν m) (κ m) τ) atTop (𝓝 0) := by
  have hPc_pos : 0 < carliniPhi c := carliniPhi_pos ⟨hc0, hc1⟩
  have hPcτ_pos : 0 < carliniPhi (c * τ) := carliniPhi_pos ⟨mul_pos hc0 hτ.1, by nlinarith [hτ.2]⟩
  have hP_lt : carliniPhi (c * τ) < carliniPhi c :=
    strictMonoOn_carliniPhi ⟨(mul_pos hc0 hτ.1).le, by nlinarith [hτ.2]⟩ ⟨hc0.le, hc1.le⟩
      (by nlinarith [hτ.2])
  set q : ℝ := carliniPhi (c * τ) / carliniPhi c
  have hq0 : 0 < q := div_pos hPcτ_pos hPc_pos
  have hq1 : q < 1 := (div_lt_one hPc_pos).mpr hP_lt
  set q₁ : ℝ := (q + 1) / 2 with hq₁_def
  have hq₁0 : 0 < q₁ := by linarith
  have hq₁1 : q₁ < 1 := by linarith
  have hq_lt : q < q₁ := by linarith
  have hratio_tendsto :
      Tendsto (fun m ↦ carliniPhi (κ m * τ / ν m) / carliniPhi (κ m / ν m)) atTop (𝓝 q) := by
    have harg : Tendsto (fun m ↦ κ m * τ / ν m) atTop (𝓝 (c * τ)) := by
      simpa [mul_div_right_comm] using hκ.mul_const τ
    exact ((continuous_carliniPhi.tendsto _).comp harg).div
      ((continuous_carliniPhi.tendsto _).comp hκ) hPc_pos.ne'
  have hev_upper : ∀ᶠ m in atTop,
      radialBesselRatio (ν m) (κ m) τ ≤ 2 * τ ^ 2 * ((1 + 2 * ν m) * q₁ ^ (2 * ν m)) := by
    filter_upwards [hν.eventually (eventually_gt_atTop (0 : ℝ)),
      hκ.eventually (Ioo_mem_nhds hc0 hc1),
      hratio_tendsto.eventually (Ioo_mem_nhds hq0 hq_lt)] with m hνm hκm hqm
    have hκ0 : 0 < κ m := by
      have h := mul_pos hκm.1 hνm
      rwa [div_mul_cancel₀ _ hνm.ne'] at h
    have hκ_le : κ m ≤ ν m := (div_le_one hνm).mp hκm.2.le
    have hcarl := besselJ_div_besselJ_le_carliniPhi_rpow hνm (mul_pos hκ0 hτ.1)
      (by nlinarith [hτ.2]) hκ_le
    have hJ1 := (besselJ_pos_and_ratio_lt_of_le_add_one hνm (mul_pos hκ0 hτ.1)
      (by nlinarith [hτ.2])).1
    have hJ2 := (besselJ_pos_and_ratio_lt_of_le_add_one hνm hκ0 (by linarith)).1
    have hpow_le : (besselJ (ν m) (κ m * τ) / besselJ (ν m) (κ m)) ^ 2 ≤ q₁ ^ (2 * ν m) := by
      have h1 : besselJ (ν m) (κ m * τ) / besselJ (ν m) (κ m) ≤ q₁ ^ (ν m) :=
        le_trans hcarl (Real.rpow_le_rpow hqm.1.le hqm.2.le hνm.le)
      have h2 : (besselJ (ν m) (κ m * τ) / besselJ (ν m) (κ m)) ^ 2 ≤ (q₁ ^ (ν m)) ^ 2 := by
        have h0 : 0 ≤ besselJ (ν m) (κ m * τ) / besselJ (ν m) (κ m) := div_nonneg hJ1.le hJ2.le
        nlinarith
      rwa [← Real.rpow_natCast (q₁ ^ (ν m)) 2, ← Real.rpow_mul hq₁0.le,
        Nat.cast_ofNat, mul_comm (ν m) 2] at h2
    calc radialBesselRatio (ν m) (κ m) τ
        ≤ 2 * (1 + 2 * ν m) * τ ^ 2 * (besselJ (ν m) (κ m * τ) / besselJ (ν m) (κ m)) ^ 2 :=
          radialBesselRatio_le_mul_order hνm hκ0 hκ_le hτ
      _ ≤ 2 * (1 + 2 * ν m) * τ ^ 2 * q₁ ^ (2 * ν m) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 2 * τ ^ 2 * ((1 + 2 * ν m) * q₁ ^ (2 * ν m)) := by ring
  exact squeeze_zero' (Eventually.of_forall fun m ↦ radialBesselRatio_nonneg _ _ hτ.1.le)
    hev_upper (by
      simpa using (((tendsto_linear_mul_rpow_zero hq₁0 hq₁1).comp hν).const_mul (2 * τ ^ 2)))

/-- Internal-mode radial localization limit: if `ν_m → ∞`, `κ_m / ν_m → 1`, and eventually
`ν_m ≤ κ_m`, then `radialBesselRatio (ν_m) (κ_m) τ → 0` for every `τ ∈ (0, 1)`. -/
theorem tendsto_radialBesselRatio_zero_of_div_tendsto_one {ν κ : ℕ → ℝ} {τ : ℝ}
    (hν : Tendsto ν atTop atTop) (hκ : Tendsto (fun m ↦ κ m / ν m) atTop (𝓝 1))
    (hν_le : ∀ᶠ m in atTop, ν m ≤ κ m) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m ↦ radialBesselRatio (ν m) (κ m) τ) atTop (𝓝 0) := by
  have hPτ_pos : 0 < carliniPhi τ := carliniPhi_pos hτ
  have hPτ_lt : carliniPhi τ < 1 := carliniPhi_lt_one hτ.1.le hτ.2
  set q₁ : ℝ := (carliniPhi τ + 1) / 2 with hq₁_def
  have hq₁0 : 0 < q₁ := by linarith
  have hq₁1 : q₁ < 1 := by linarith
  have hPτ_lt_q₁ : carliniPhi τ < q₁ := by linarith
  have harg_tendsto : Tendsto (fun m ↦ κ m * τ / ν m) atTop (𝓝 τ) := by
    simpa [mul_div_right_comm] using hκ.mul_const τ
  have hPhi_tendsto : Tendsto (fun m ↦ carliniPhi (κ m * τ / ν m)) atTop (𝓝 (carliniPhi τ)) :=
    (continuous_carliniPhi.tendsto _).comp harg_tendsto
  have hev_upper : ∀ᶠ m in atTop,
      radialBesselRatio (ν m) (κ m) τ ≤ 8 * τ ^ 2 * ((1 + 2 * ν m) * q₁ ^ (2 * ν m)) := by
    filter_upwards [hν.eventually (eventually_gt_atTop (0 : ℝ)), hν_le,
      hκ.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      harg_tendsto.eventually (gt_mem_nhds hτ.2),
      hPhi_tendsto.eventually (Ioo_mem_nhds hPτ_pos hPτ_lt_q₁)]
      with m hνm hle hκ_lt2 harg_lt1 hPhim
    have hκτ : κ m * τ ≤ ν m := (div_le_one hνm).mp harg_lt1.le
    have hpow_le : carliniPhi (κ m * τ / ν m) ^ (2 * ν m) ≤ q₁ ^ (2 * ν m) :=
      Real.rpow_le_rpow hPhim.1.le hPhim.2.le (by positivity)
    have hsq_le : (κ m / ν m) ^ 2 ≤ 4 := by
      have h0 : 0 ≤ κ m / ν m := div_nonneg (le_trans hνm.le hle) hνm.le
      nlinarith
    calc radialBesselRatio (ν m) (κ m) τ
        ≤ 2 * (1 + 2 * ν m) * (κ m / ν m) ^ 2 * τ ^ 2 *
            carliniPhi (κ m * τ / ν m) ^ (2 * ν m) :=
          radialBesselRatio_le_of_gt_order hνm hτ hκτ hle
      _ ≤ 2 * (1 + 2 * ν m) * (κ m / ν m) ^ 2 * τ ^ 2 * q₁ ^ (2 * ν m) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ 2 * (1 + 2 * ν m) * 4 * τ ^ 2 * q₁ ^ (2 * ν m) := by
          have h1 : 2 * (1 + 2 * ν m) * (κ m / ν m) ^ 2 ≤ 2 * (1 + 2 * ν m) * 4 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
          have h2 : 2 * (1 + 2 * ν m) * (κ m / ν m) ^ 2 * τ ^ 2 ≤
              2 * (1 + 2 * ν m) * 4 * τ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg τ)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 8 * τ ^ 2 * ((1 + 2 * ν m) * q₁ ^ (2 * ν m)) := by ring
  exact squeeze_zero' (Eventually.of_forall fun m ↦ radialBesselRatio_nonneg _ _ hτ.1.le)
    hev_upper (by
      simpa using (((tendsto_linear_mul_rpow_zero hq₁0 hq₁1).comp hν).const_mul (8 * τ ^ 2)))

end Papers.arxiv_2103_08415
