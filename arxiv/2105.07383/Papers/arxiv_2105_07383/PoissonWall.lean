module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saksham Bhushan, Sai Teja Suggala, Arzad A.
   Kherani, Sreejith T. V., "Dimensioning an Indoor SISO RIS-system: Approximations and Equivalence
   Models", arXiv:2105.07383 (v1), https://arxiv.org/abs/2105.07383. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07383.PoissonNetwork
public import PaperLib.Probability.PointProcess.CampbellBoxExpectation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 2D Poisson Wall RIS Deployment and Spatial Scaling Laws

This module formalizes the stochastic-geometry scaling analysis for 2D planar wall RIS
deployments, establishing planar Campbell first-moment formulas (via
`PaperLib.Probability.PointProcess.CampbellBoxExpectation`), exact $1 / r^2$ spatial scaling
laws for scale-invariant normalized height bands, fixed physical wall change-of-variables and
asymptotic corridor monotonicity, and formal counterexamples documenting unrestricted scaling and
improper-integral divergence at $q = 0$.

## Main declarations

* **Planar Poisson wall Campbell expectation**:
  `Papers.arxiv_2105_07383.wallExpectedRisPower`,
  `Papers.arxiv_2105_07383.campbell_wall_risPower`, and
  `Papers.arxiv_2105_07383.campbell_wall_pointConfig`.
* **Scale-invariant and fixed-wall power functionals and $1 / r^2$ scaling laws**:
  `Papers.arxiv_2105_07383.wallScaleInvariantPower`,
  `Papers.arxiv_2105_07383.wallFixedWallPower`,
  `Papers.arxiv_2105_07383.theorem2_scaleInvariant_wall_scaling`,
  `Papers.arxiv_2105_07383.theorem2_poisson_wall_scaling`,
  `Papers.arxiv_2105_07383.unitLinePower_eq_theorem1Formula`,
  `Papers.arxiv_2105_07383.theorem2_poisson_wall_scaling_witness`,
  `Papers.arxiv_2105_07383.strictAntiOn_wallScaleInvariantPower`,
  `Papers.arxiv_2105_07383.theorem2_fixedWall_scaling`,
  `Papers.arxiv_2105_07383.strictAntiOn_wallFixedWallPower`,
  `Papers.arxiv_2105_07383.theorem2_poisson_fixedWall_strictAntiOn`, and
  `Papers.arxiv_2105_07383.theorem2_fixedWall_nonvacuity_witness`.
* **Counterexamples to unrestricted fixed-wall scaling and improper $q = 0$ integrability**:
  `Papers.arxiv_2105_07383.theorem2_errata_counterexample` and
  `Papers.arxiv_2105_07383.theorem2_poisson_wall_counterexample`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`, Section IV):
* Lines 295–304, Theorem 2, Eq. `\eqref{eq:theorem_2}`: all declarations in this module.

## Formalization notes

* In Section IV, Theorem 2, Eq. `\eqref{eq:theorem_2}`:
  1. For a fixed physical wall height interval $[z_1, z_2]$ (`0 < z₁ < z₂`), changing variables
     $q = z / r$ yields
     `wallFixedWallPower β S z₁ z₂ r = (β / r ^ 2) * ∫ q in (z₁ / r)..(z₂ / r), unitLinePower S q`,
     whose $q$-integral depends on $r$; in fact, for $[z_1, z_2] = [1, 2]$ and $\beta = S = 1$,
     both `wallFixedWallPower 1 1 1 2 1 < wallFixedWallPower 1 1 1 2 2` (so strict decrease in
     $r$ holds only in the corridor regime $r \ge 2 z_2$, `strictAntiOn_wallFixedWallPower`) and
     `1 ^ 2 * wallFixedWallPower 1 1 1 2 1 < 2 ^ 2 * wallFixedWallPower 1 1 1 2 2`
     (`theorem2_errata_counterexample`, lifted to the canonical planar Poisson random measure in
     `theorem2_poisson_wall_counterexample`).
  2. When the normalized height domain extends down to $q = 0$ (`Set.Ioc 0 H` for any `0 < H`),
     `unitLinePower S q ≥ π * S / (10 * q)` on `Set.Ioc 0 (min H 1)` and `unitLinePower S` is not
     integrable on `Set.Ioc 0 H` (`theorem2_errata_counterexample`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2105_07383

private lemma hasDerivAt_comp_pow {f : ℝ → ℝ} {f' x : ℝ} (n : ℕ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x :=
  (hasDerivAt_pow n (f x)).comp x hf

/-! ### 1. 2D Poisson Wall Campbell Expectation and Scaling Laws -/

/-- Expected additional RIS-scattered power from a 2D wall deployment on `[0, r] × [z₁, z₂]`
under a planar point process `N` with probability measure `P`. -/
noncomputable def wallExpectedRisPower {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure (ℝ × ℝ))
    (S r z₁ z₂ : ℝ) : ℝ :=
  ∫ ω, (∫ x in Set.Icc 0 r ×ˢ Set.Icc z₁ z₂, risAdditionalPower S r x.2 x.1 ∂N ω) ∂P

/-- Definitional unfolding of `wallExpectedRisPower`. -/
theorem wallExpectedRisPower_def {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure (ℝ × ℝ))
    (S r z₁ z₂ : ℝ) :
    wallExpectedRisPower P N S r z₁ z₂ =
      ∫ ω, (∫ x in Set.Icc 0 r ×ˢ Set.Icc z₁ z₂, risAdditionalPower S r x.2 x.1 ∂N ω) ∂P :=
  by rw [wallExpectedRisPower]

@[simp, grind =]
theorem wallExpectedRisPower_zero_left {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure (ℝ × ℝ))
    (r z₁ z₂ : ℝ) :
    wallExpectedRisPower P N 0 r z₁ z₂ = 0 := by
  simp [wallExpectedRisPower_def]

private lemma continuousOn_wall_risAdditionalPower (S r : ℝ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    ContinuousOn (fun x : ℝ × ℝ ↦ risAdditionalPower S r x.2 x.1)
      (Set.Icc 0 r ×ˢ Set.Icc z₁ z₂) := by
  have hFun : (fun x : ℝ × ℝ ↦ risAdditionalPower S r x.2 x.1) =
      fun x : ℝ × ℝ ↦ S / ((x.1 ^ 2 + x.2 ^ 2) * ((r - x.1) ^ 2 + x.2 ^ 2)) :=
    funext fun x ↦ risAdditionalPower_def S r x.2 x.1
  rw [hFun]
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
  have hx2 : 0 < x.2 := lt_of_lt_of_le hz₁ hx.2.1
  have h1 : 0 < x.1 ^ 2 + x.2 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x.1) (sq_pos_of_pos hx2)
  have h2 : 0 < (r - x.1) ^ 2 + x.2 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg (r - x.1)) (sq_pos_of_pos hx2)
  exact (mul_pos h1 h2).ne'

/-- Campbell's theorem for a 2D homogeneous Poisson wall deployment with density `β ≥ 0` on
`[0, r] × [z₁, z₂]`: the expected RIS power equals `β` times the iterated integral over
`z ∈ z₁..z₂` and `y ∈ 0..r`. -/
theorem campbell_wall_risPower {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure (ℝ × ℝ)} {β : ℝ}
    (hβ : 0 ≤ β)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal β) • MeasureTheory.volume))
    (S : ℝ) {r z₁ z₂ : ℝ} (hr : 0 < r) (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂) :
    wallExpectedRisPower P N S r z₁ z₂ =
      β * (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) := by
  rw [wallExpectedRisPower_def]
  exact (ProbabilityTheory.campbell_Icc_prod_isPoissonRandomMeasure hβ hp hr.le hz₁₂
    (continuousOn_wall_risAdditionalPower S r hz₁)).2

/-- Canonical specialization of Campbell's planar wall expectation formula to
`PointConfig (ℝ × ℝ)` under the canonical simple 2D Poisson point-configuration measure
`(((β : ℝ≥0∞) • volume).poissonLaw).map PointConfig.ofMeasure`. -/
theorem campbell_wall_pointConfig (β : NNReal) (S : ℝ)
    {r z₁ z₂ : ℝ} (hr : 0 < r) (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂) :
    ∫ ω : ProbabilityTheory.PointConfig (ℝ × ℝ),
        (∫ x in Set.Icc 0 r ×ˢ Set.Icc z₁ z₂, risAdditionalPower S r x.2 x.1 ∂ω.toMeasure)
        ∂((((β : ℝ≥0∞) • (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))).poissonLaw).map
          ProbabilityTheory.PointConfig.ofMeasure) =
      (β : ℝ) * (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) := by
  have hCont := continuousOn_wall_risAdditionalPower S r (z₂ := z₂) hz₁
  have hEq :
      (fun ω : ProbabilityTheory.PointConfig (ℝ × ℝ) ↦
          ∫ x in Set.Icc 0 r ×ˢ Set.Icc z₁ z₂, risAdditionalPower S r x.2 x.1 ∂ω.toMeasure) =
        fun ω : ProbabilityTheory.PointConfig (ℝ × ℝ) ↦
          ∑' x : (ω.window (Set.Icc 0 r ×ˢ Set.Icc z₁ z₂)).pts,
            risAdditionalPower S r x.1.2 x.1.1 :=
    funext fun ω ↦ MeasureTheory.integral_Icc_prod_pointConfig_toMeasure ω hCont
  rw [hEq]
  exact ProbabilityTheory.campbell_Icc_prod_pointConfig id
    (ProbabilityTheory.isPoissonRandomMeasure_ofMeasure_poissonLaw_prod_real β) hr.le hz₁₂ hCont

/-- Scale-invariant wall power `(β / r ^ 2) * ∫ q in q₁..q₂, unitLinePower S q` over a fixed
normalized height band `[q₁, q₂]`. -/
noncomputable def wallScaleInvariantPower (β S q₁ q₂ r : ℝ) : ℝ :=
  (β / r ^ 2) * (∫ q in q₁..q₂, unitLinePower S q)

/-- Definitional unfolding of `wallScaleInvariantPower`. -/
theorem wallScaleInvariantPower_def (β S q₁ q₂ r : ℝ) :
    wallScaleInvariantPower β S q₁ q₂ r =
      (β / r ^ 2) * (∫ q in q₁..q₂, unitLinePower S q) :=
  by rw [wallScaleInvariantPower]

/-- Fixed physical wall power `β * ∫ z in z₁..z₂, ∫ y in 0..r, risAdditionalPower S r z y` over
fixed height bounds `[z₁, z₂]`. -/
noncomputable def wallFixedWallPower (β S z₁ z₂ r : ℝ) : ℝ :=
  β * (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y)

/-- Definitional unfolding of `wallFixedWallPower`. -/
theorem wallFixedWallPower_def (β S z₁ z₂ r : ℝ) :
    wallFixedWallPower β S z₁ z₂ r =
      β * (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) :=
  by rw [wallFixedWallPower]

/-- Exact `1 / r ^ 2` scaling law for a scale-invariant normalized height band `[q₁, q₂]`
(`0 < q₁ ≤ q₂`, `0 < r`), where `∫ q in q₁..q₂, unitLinePower S q` is independent of `r`. -/
theorem theorem2_scaleInvariant_wall_scaling (β S : ℝ) {q₁ q₂ r : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hr : 0 < r) :
    β * (∫ z in (q₁ * r)..(q₂ * r), ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
      (β / r ^ 2) * (∫ q in q₁..q₂, unitLinePower S q) := by
  have hEq :
      (∫ z in (q₁ * r)..(q₂ * r), ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
        ∫ z in (q₁ * r)..(q₂ * r), (1 / r ^ 3) * unitLinePower S (z / r) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right hq₁₂ hr.le), Set.mem_Icc] at hz
    have hzPos : 0 < z := lt_of_lt_of_le (mul_pos hq₁ hr) hz.1
    exact intervalIntegral_risAdditionalPower_eq_unitLinePower S hr hzPos.ne'
  rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hr.ne',
    smul_eq_mul, mul_div_cancel_right₀ _ hr.ne', mul_div_cancel_right₀ _ hr.ne']
  have hrNe : r ≠ 0 := hr.ne'
  field_simp

/-- Poisson expectation `1 / r ^ 2` scaling law for a 2D wall deployment over the scaled physical
height window `[q₁ * r, q₂ * r]`. -/
theorem theorem2_poisson_wall_scaling {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure (ℝ × ℝ)} {β : ℝ}
    (hβ : 0 ≤ β)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal β) • MeasureTheory.volume))
    (S : ℝ) {r q₁ q₂ : ℝ} (hr : 0 < r) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) :
    wallExpectedRisPower P N S r (q₁ * r) (q₂ * r) =
      (β / r ^ 2) * (∫ q in q₁..q₂, unitLinePower S q) := by
  rw [campbell_wall_risPower hβ hp S hr (mul_pos hq₁ hr) (mul_le_mul_of_nonneg_right hq₁₂ hr.le)]
  exact theorem2_scaleInvariant_wall_scaling β S hq₁ hq₁₂ hr

/-- Strict `1 / r ^ 2` decrease of `wallScaleInvariantPower β S q₁ q₂` on `(0, ∞)` when `0 < β`,
`0 < S`, and `0 < q₁ < q₂`. -/
theorem strictAntiOn_wallScaleInvariantPower {β S q₁ q₂ : ℝ}
    (hβ : 0 < β) (hS : 0 < S) (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) :
    StrictAntiOn (wallScaleInvariantPower β S q₁ q₂) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [wallScaleInvariantPower_def, wallScaleInvariantPower_def]
  have hCont : ContinuousOn (unitLinePower S) (Set.Icc q₁ q₂) :=
    (continuousOn_unitLinePower S).mono fun q hq ↦ lt_of_lt_of_le hq₁ hq.1
  have hIntPos : 0 < ∫ q in q₁..q₂, unitLinePower S q := by
    refine intervalIntegral.integral_pos hq₁₂ hCont
      (fun q hq ↦ (unitLinePower_pos hS (lt_trans hq₁ hq.1)).le)
      ⟨q₁, ⟨le_rfl, hq₁₂.le⟩, unitLinePower_pos hS hq₁⟩
  have hSq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hr₁]) hr
  have hDiv : β / r₂ ^ 2 < β / r₁ ^ 2 :=
    div_lt_div_of_pos_left hβ (sq_pos_of_pos hr₁) hSq
  exact mul_lt_mul_of_pos_right hDiv hIntPos

/-- Change-of-variables identity for a fixed physical wall `[z₁, z₂]` (`0 < z₁ ≤ z₂`, `0 < r`):
the normalized height limits `[z₁ / r, z₂ / r]` depend on `r`. -/
theorem theorem2_fixedWall_scaling (β S : ℝ) {z₁ z₂ r : ℝ}
    (hz₁ : 0 < z₁) (hz₁₂ : z₁ ≤ z₂) (hr : 0 < r) :
    β * (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
      (β / r ^ 2) * (∫ q in (z₁ / r)..(z₂ / r), unitLinePower S q) := by
  have hEq :
      (∫ z in z₁..z₂, ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
        ∫ z in z₁..z₂, (1 / r ^ 3) * unitLinePower S (z / r) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le hz₁₂, Set.mem_Icc] at hz
    have hzPos : 0 < z := lt_of_lt_of_le hz₁ hz.1
    exact intervalIntegral_risAdditionalPower_eq_unitLinePower S hr hzPos.ne'
  rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hr.ne',
    smul_eq_mul]
  have hrNe : r ≠ 0 := hr.ne'
  field_simp

/-- Link between the unit-corridor integrated kernel `unitLinePower S q` and the closed-form 1D
corridor power formula `theorem1Formula S 1 1 q` for `0 < q`. -/
theorem unitLinePower_eq_theorem1Formula (S : ℝ) {q : ℝ} (hq : 0 < q) :
    unitLinePower S q = theorem1Formula S 1 1 q := by
  rw [unitLinePower_eq S hq, theorem1Formula_def]
  have hBasePos : 0 < (1 ^ 2 * (q ^ 2 / 1 ^ 2 + 1)) / q ^ 2 := by positivity
  rw [Real.log_rpow hBasePos]
  have hArg : (1 ^ 2 * (q ^ 2 / 1 ^ 2 + 1)) / q ^ 2 = (1 + q ^ 2) / q ^ 2 := by
    have hqNe : q ≠ 0 := hq.ne'
    field_simp
    ring
  rw [hArg]
  have hqNe : q ≠ 0 := hq.ne'
  have hDen : 4 * q ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- Non-vacuous witness instantiating `theorem2_poisson_wall_scaling` on the canonical planar
Poisson random measure `(MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw` with `β = 1`,
`S = 1`, `r = 10`, and physical wall `[1, 2]` (`q₁ = 1 / 10`, `q₂ = 1 / 5`). -/
theorem theorem2_poisson_wall_scaling_witness :
    wallExpectedRisPower (MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw id 1 10 1 2 =
        (1 / 10 ^ 2) * (∫ q in (1 / 10 : ℝ)..(1 / 5), unitLinePower 1 q) ∧
      0 < wallExpectedRisPower (MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw id 1 10 1 2 := by
  have hp : TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : Measure (ℝ × ℝ))) := by
    simpa using @MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw (ℝ × ℝ) _
      MeasureTheory.volume inferInstance
  have hEq :
      wallExpectedRisPower (MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw id 1 10 1 2 =
        (1 / 10 ^ 2) * (∫ q in (1 / 10 : ℝ)..(1 / 5), unitLinePower 1 q) := by
    have hScale := theorem2_poisson_wall_scaling (β := 1) zero_le_one hp 1 (r := 10)
      (q₁ := 1 / 10) (q₂ := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    have h1 : (1 / 10 : ℝ) * 10 = 1 := by norm_num
    have h2 : (1 / 5 : ℝ) * 10 = 2 := by norm_num
    rw [h1, h2] at hScale
    exact hScale
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hCont : ContinuousOn (unitLinePower 1) (Set.Icc (1 / 10 : ℝ) (1 / 5)) :=
    (continuousOn_unitLinePower 1).mono fun q hq ↦ lt_of_lt_of_le (by norm_num) hq.1
  have hIntPos : 0 < ∫ q in (1 / 10 : ℝ)..(1 / 5), unitLinePower 1 q :=
    intervalIntegral.integral_pos (by norm_num) hCont
      (fun q hq ↦ (unitLinePower_pos zero_lt_one (lt_trans (by norm_num) hq.1)).le)
      ⟨1 / 10, ⟨le_rfl, by norm_num⟩, unitLinePower_pos zero_lt_one (by norm_num)⟩
  exact mul_pos (by positivity) hIntPos

/-! ### 2. Corridor-Regime Fixed-Wall Monotonicity and Counterexamples -/

private noncomputable def unitAspectKernel (u : ℝ) : ℝ :=
  2 * (Real.log (1 + u ^ 2) + u * Real.arctan u) / (u * (4 + u ^ 2))

private lemma strictAntiOn_unitAspectKernel :
    StrictAntiOn unitAspectKernel (Set.Ici (2 : ℝ)) := by
  have hCont : ContinuousOn unitAspectKernel (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.div ?_ (by fun_prop) fun u hu ↦ ?_
    · refine continuousOn_const.mul ((ContinuousOn.log (by fun_prop) fun u _ ↦ ?_).add
        (continuousOn_id.mul Real.continuous_arctan.continuousOn))
      positivity
    · have huPos : 0 < u := lt_of_lt_of_le (by norm_num) hu
      exact (mul_pos huPos (by positivity)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici 2) hCont fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  have huPos : 0 < u := lt_trans (by norm_num) hu
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hDenNe : u * (4 + u ^ 2) ≠ 0 := (mul_pos huPos (by positivity)).ne'
  have hLog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * u) / (1 + u ^ 2)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_add 1).log h1u
  have hMulAt : HasDerivAt (fun x : ℝ ↦ x * Real.arctan x)
      (Real.arctan u + u / (1 + u ^ 2)) u :=
    ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_arctan u)).congr_deriv
      (by simp only [id_eq]; ring)
  have hNum : HasDerivAt (fun x : ℝ ↦ 2 * (Real.log (1 + x ^ 2) + x * Real.arctan x))
      (2 * (3 * u / (1 + u ^ 2) + Real.arctan u)) u :=
    ((hLog.fun_add hMulAt).const_mul 2).congr_deriv (by ring)
  have hDen : HasDerivAt (fun x : ℝ ↦ x * (4 + x ^ 2)) (4 + 3 * u ^ 2) u :=
    ((hasDerivAt_id u).fun_mul ((hasDerivAt_pow 2 u).const_add 4)).congr_deriv
      (by norm_num; ring)
  have hDeriv : HasDerivAt unitAspectKernel
      (2 * (3 * u ^ 2 * (4 + u ^ 2) / (1 + u ^ 2) -
        (4 + 3 * u ^ 2) * Real.log (1 + u ^ 2) - 2 * u ^ 3 * Real.arctan u) /
        (u * (4 + u ^ 2)) ^ 2) u := by
    refine (hNum.fun_div hDen hDenNe).congr_deriv ?_
    field_simp
    ring
  rw [hDeriv.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hDenNe)
  have hRat : 3 * u ^ 2 * (4 + u ^ 2) / (1 + u ^ 2) ≤ 6 * u ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have huSq : 4 ≤ u ^ 2 := by nlinarith
    nlinarith [sq_nonneg u]
  have hLogGe : 1 ≤ Real.log (1 + u ^ 2) := by
    have hExpLt : Real.exp 1 < 1 + u ^ 2 := by
      have h3 := Real.exp_one_lt_three
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 + u ^ 2) := Real.log_le_log (Real.exp_pos 1) hExpLt.le
  have hLogTerm : -(4 + 3 * u ^ 2) * Real.log (1 + u ^ 2) ≤ -(4 + 3 * u ^ 2) := by
    nlinarith
  have hAtGe : 3 / 4 ≤ Real.arctan u := by
    have hAt1 : Real.pi / 4 ≤ Real.arctan u := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono (by linarith)
    linarith [Real.pi_gt_d4]
  have hAtTerm : -2 * u ^ 3 * Real.arctan u ≤ -3 * u ^ 2 := by
    have h1 : -2 * u ^ 3 * Real.arctan u ≤ -2 * u ^ 3 * (3 / 4) := by
      nlinarith [pow_pos huPos 3]
    have h2 : -2 * u ^ 3 * (3 / 4) ≤ -3 * u ^ 2 := by
      nlinarith [sq_nonneg u]
    linarith
  linarith

private lemma lineIntegral_eq_unitAspectKernel (S : ℝ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    (∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
      (S / z ^ 3) * unitAspectKernel (r / z) := by
  rw [intervalIntegral_risAdditionalPower_eq_unitLinePower S hr hz.ne',
    unitLinePower_eq S (div_pos hz hr)]
  have hArg : (1 + (z / r) ^ 2) / (z / r) ^ 2 = 1 + (r / z) ^ 2 := by
    have hrNe : r ≠ 0 := hr.ne'
    have hzNe : z ≠ 0 := hz.ne'
    field_simp
    ring
  rw [hArg, one_div_div, unitAspectKernel]
  set L : ℝ := Real.log (1 + (r / z) ^ 2)
  set A : ℝ := Real.arctan (r / z)
  have hrNe : r ≠ 0 := hr.ne'
  have hzNe : z ≠ 0 := hz.ne'
  have hDen1 : 4 * (z / r) ^ 2 + 1 ≠ 0 := by positivity
  have hDen2 : 4 + (r / z) ^ 2 ≠ 0 := by positivity
  field_simp

/-- In the corridor regime `r ≥ 2 * z₂`, the fixed-wall power `wallFixedWallPower β S z₁ z₂`
strictly decreases with `r` whenever `0 < β`, `0 < S`, and `0 < z₁ < z₂`. -/
theorem strictAntiOn_wallFixedWallPower {β S z₁ z₂ : ℝ}
    (hβ : 0 < β) (hS : 0 < S) (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    StrictAntiOn (wallFixedWallPower β S z₁ z₂) (Set.Ici (2 * z₂)) := by
  intro r₁ hr₁ r₂ hr₂ hr
  have hz₂ : 0 < z₂ := lt_trans hz₁ hz₁₂
  have hr₁Pos : 0 < r₁ := lt_of_lt_of_le (by positivity) hr₁
  have hr₂Pos : 0 < r₂ := lt_trans hr₁Pos hr
  rw [wallFixedWallPower_def, wallFixedWallPower_def]
  refine mul_lt_mul_of_pos_left ?_ hβ
  let F : ℝ → ℝ → ℝ := fun r z ↦ ∫ y in (0 : ℝ)..r, risAdditionalPower S r z y
  have hFCont : ∀ r > 0, ContinuousOn (F r) (Set.Icc z₁ z₂) := by
    intro r hrPos
    have hEq : Set.EqOn (F r) (fun z ↦ (1 / r ^ 3) * unitLinePower S (z / r)) (Set.Icc z₁ z₂) :=
      fun z hz ↦ intervalIntegral_risAdditionalPower_eq_unitLinePower S hrPos
        (lt_of_lt_of_le hz₁ hz.1).ne'
    refine ContinuousOn.congr ?_ hEq
    refine continuousOn_const.mul ((continuousOn_unitLinePower S).comp
      (continuousOn_id.div_const r) fun z hz ↦ ?_)
    exact div_pos (lt_of_lt_of_le hz₁ hz.1) hrPos
  have hFLt : ∀ z ∈ Set.Icc z₁ z₂, F r₂ z < F r₁ z := by
    intro z hz
    have hzPos : 0 < z := lt_of_lt_of_le hz₁ hz.1
    dsimp only [F]
    rw [lineIntegral_eq_unitAspectKernel S hr₁Pos hzPos,
      lineIntegral_eq_unitAspectKernel S hr₂Pos hzPos]
    have hu₁ : (2 : ℝ) ≤ r₁ / z := by
      rw [le_div_iff₀ hzPos]
      nlinarith [Set.mem_Ici.mp hr₁, hz.2]
    have hu₂ : (2 : ℝ) ≤ r₂ / z := by
      rw [le_div_iff₀ hzPos]
      nlinarith [Set.mem_Ici.mp hr₂, hz.2]
    have huLt : r₁ / z < r₂ / z := div_lt_div_of_pos_right hr hzPos
    exact mul_lt_mul_of_pos_left (strictAntiOn_unitAspectKernel hu₁ hu₂ huLt)
      (div_pos hS (pow_pos hzPos 3))
  have hSubPos : 0 < ∫ z in z₁..z₂, (F r₁ z - F r₂ z) :=
    intervalIntegral.integral_pos hz₁₂ ((hFCont r₁ hr₁Pos).sub (hFCont r₂ hr₂Pos))
      (fun z hz ↦ sub_nonneg.mpr (hFLt z (Set.Ioc_subset_Icc_self hz)).le)
      ⟨z₁, ⟨le_rfl, hz₁₂.le⟩, sub_pos.mpr (hFLt z₁ ⟨le_rfl, hz₁₂.le⟩)⟩
  rw [intervalIntegral.integral_sub ((hFCont r₁ hr₁Pos).intervalIntegrable_of_Icc hz₁₂.le)
    ((hFCont r₂ hr₂Pos).intervalIntegrable_of_Icc hz₁₂.le)] at hSubPos
  linarith

private lemma convexOn_unitLinePower_one :
    ConvexOn ℝ (Set.Ici (1 / 2 : ℝ)) (unitLinePower 1) := by
  have hPt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ (Set.Ici (1 / 2 : ℝ))
        (fun q ↦ 1 / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2))) := by
    intro p hp
    let s : ℝ := p * (1 - p)
    let c : ℝ := p ^ 2 + (1 - p) ^ 2
    let d : ℝ := p ^ 2 * (1 - p) ^ 2
    have hs0 : 0 ≤ s := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hs1 : s ≤ 1 / 4 := by
      dsimp only [s]
      nlinarith [sq_nonneg (p - 1 / 2)]
    have hcEq : c = 1 - 2 * s := by dsimp only [c, s]; ring
    have hdEq : d = s ^ 2 := by dsimp only [d, s]; ring
    have hFunEq : (fun q : ℝ ↦ 1 / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2))) =
        fun q : ℝ ↦ (q ^ 4 + c * q ^ 2 + d)⁻¹ :=
      funext fun q ↦ by dsimp only [c, d]; ring
    rw [hFunEq]
    let f1 : ℝ → ℝ := fun x ↦ -(4 * x ^ 3 + 2 * c * x) / (x ^ 4 + c * x ^ 2 + d) ^ 2
    let f2 : ℝ → ℝ := fun x ↦
      (20 * x ^ 6 + 18 * c * x ^ 4 + (6 * c ^ 2 - 12 * d) * x ^ 2 - 2 * c * d) /
        (x ^ 4 + c * x ^ 2 + d) ^ 3
    have hPolyDeriv : ∀ q > (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ 4 + c * x ^ 2 + d) (4 * q ^ 3 + 2 * c * q) q := by
      intro q _
      exact (((hasDerivAt_pow 4 q).fun_add ((hasDerivAt_pow 2 q).const_mul c)).add_const d)
        |>.congr_deriv (by norm_num; ring)
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f1) (f'' := f2)
      (convex_Ici (1 / 2)) ?_ ?_ ?_ ?_
    · refine ContinuousOn.inv₀ (by fun_prop) fun q hq ↦ ?_
      have hqPos : 0 < q := lt_of_lt_of_le (by norm_num) hq
      have hcPos : 0 < c := by linarith
      have hdNonneg : 0 ≤ d := by rw [hdEq]; exact sq_nonneg s
      positivity
    · intro q hq
      rw [interior_Ici, Set.mem_Ioi] at hq
      have hqPos : 0 < q := lt_trans (by norm_num) hq
      have hcPos : 0 < c := by linarith
      have hdNonneg : 0 ≤ d := by rw [hdEq]; exact sq_nonneg s
      have hDNe : q ^ 4 + c * q ^ 2 + d ≠ 0 := by positivity
      exact ((hPolyDeriv q hqPos).inv hDNe).congr_deriv (by dsimp [f1]) |>.hasDerivWithinAt
    · intro q hq
      rw [interior_Ici, Set.mem_Ioi] at hq
      have hqPos : 0 < q := lt_trans (by norm_num) hq
      have hcPos : 0 < c := by linarith
      have hdNonneg : 0 ≤ d := by rw [hdEq]; exact sq_nonneg s
      have hDNe : q ^ 4 + c * q ^ 2 + d ≠ 0 := by positivity
      have hD2Ne : (q ^ 4 + c * q ^ 2 + d) ^ 2 ≠ 0 := pow_ne_zero 2 hDNe
      have hNum : HasDerivAt (fun x : ℝ ↦ -(4 * x ^ 3 + 2 * c * x)) (-(12 * q ^ 2 + 2 * c)) q :=
        (((hasDerivAt_pow 3 q).const_mul 4).fun_add ((hasDerivAt_id q).const_mul (2 * c))).fun_neg
          |>.congr_deriv (by norm_num; ring)
      have hDen : HasDerivAt (fun x : ℝ ↦ (x ^ 4 + c * x ^ 2 + d) ^ 2)
          (2 * (q ^ 4 + c * q ^ 2 + d) * (4 * q ^ 3 + 2 * c * q)) q :=
        (hasDerivAt_comp_pow 2 (hPolyDeriv q hqPos)).congr_deriv (by norm_num)
      exact ((hNum.fun_div hDen hD2Ne).congr_deriv (by
        dsimp [f2]
        field_simp
        ring)).hasDerivWithinAt
    · intro q hq
      rw [interior_Ici, Set.mem_Ioi] at hq
      have hqPos : 0 < q := lt_trans (by norm_num) hq
      have hcPos : 0 < c := by linarith
      have hdNonneg : 0 ≤ d := by rw [hdEq]; exact sq_nonneg s
      dsimp only [f2]
      refine div_nonneg ?_ (by positivity)
      have hq2 : (1 / 4 : ℝ) ≤ q ^ 2 := by nlinarith
      have hq4 : (1 / 16 : ℝ) ≤ q ^ 4 := by nlinarith
      have hq6 : (1 / 64 : ℝ) ≤ q ^ 6 := by nlinarith
      have h6c : (3 / 4 : ℝ) ≤ 6 * c ^ 2 - 12 * d := by nlinarith [sq_nonneg (s - 1 / 4)]
      have hcd : 2 * c * d ≤ 1 / 8 := by nlinarith [sq_nonneg (s - 1 / 4)]
      have hTerm4 : 0 ≤ 18 * c * q ^ 4 := by positivity
      have hTerm2 : (3 / 16 : ℝ) ≤ (6 * c ^ 2 - 12 * d) * q ^ 2 := by nlinarith
      linarith
  refine ⟨convex_Ici (1 / 2), fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [unitLinePower_def, unitLinePower_def, unitLinePower_def]
  have hInt : ∀ q ∈ Set.Ici (1 / 2 : ℝ),
      IntervalIntegrable (fun p ↦ normalizedExactPower 1 q p) volume 0 1 := by
    intro q hq
    exact (continuous_iff_continuousAt.mpr fun p ↦
      (hasDerivAt_normalizedExactPower 1 (lt_of_lt_of_le (by norm_num) hq).ne' p).continuousAt
      ).intervalIntegrable 0 1
  have hqMid : a * q₁ + b * q₂ ∈ Set.Ici (1 / 2 : ℝ) :=
    (convex_Ici (1 / 2 : ℝ)) hq₁ hq₂ ha hb hab
  rw [← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add ((hInt q₁ hq₁).const_mul a) ((hInt q₂ hq₂).const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one (hInt _ hqMid)
    (((hInt q₁ hq₁).const_mul a).add ((hInt q₂ hq₂).const_mul b)) fun p hp ↦ ?_
  simp only [normalizedExactPower_eq]
  simpa [smul_eq_mul] using (hPt p hp).2 hq₁ hq₂ ha hb hab

private lemma hermite_hadamard_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfConv : ConvexOn ℝ (Set.Icc a b) f) (hfCont : ContinuousOn f (Set.Icc a b)) :
    (b - a) * f ((a + b) / 2) ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ (b - a) * (f a + f b) / 2 := by
  have haMem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hbMem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases eq_or_lt_of_le hab with rfl | habLt
  · simp
  have hbaPos : 0 < b - a := sub_pos.mpr habLt
  constructor
  · have hMidIneq : ∀ x ∈ Set.Icc a b,
        2 * f ((a + b) / 2) ≤ f x + f (a + b - x) := by
      intro x hx
      have hx' : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hMid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
        simp only [smul_eq_mul]
        ring
      have hC := hfConv.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      rw [hMid, smul_eq_mul, smul_eq_mul] at hC
      linarith
    have hContRefl : ContinuousOn (fun x ↦ f (a + b - x)) (Set.Icc a b) :=
      hfCont.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hIntConst : IntervalIntegrable (fun _ ↦ 2 * f ((a + b) / 2)) volume a b :=
      intervalIntegrable_const
    have hIntMono := intervalIntegral.integral_mono_on habLt.le hIntConst
      (hfCont.intervalIntegrable_of_Icc habLt.le |>.add
        (hContRefl.intervalIntegrable_of_Icc habLt.le))
      hMidIneq
    have hReflEq : (∫ x in a..b, f (a + b - x)) = ∫ x in a..b, f x := by
      rw [intervalIntegral.integral_comp_sub_left f (a + b)]
      ring_nf
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hfCont.intervalIntegrable_of_Icc habLt.le)
        (hContRefl.intervalIntegrable_of_Icc habLt.le), hReflEq] at hIntMono
    linarith
  · have hTrapIneq : ∀ x ∈ Set.Icc a b,
        f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b := by
      intro x hx
      have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hbaPos.le
      have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hbaPos.le
      have hSum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
      have hComb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
        simp only [smul_eq_mul]
        field_simp
        ring
      have hC := hfConv.2 haMem hbMem h1 h2 hSum
      rwa [hComb, smul_eq_mul, smul_eq_mul] at hC
    have hIntRhs :
        IntervalIntegrable (fun x ↦ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b)
          volume a b :=
      (((continuous_const.sub continuous_id).div_const (b - a)).mul_const (f a) |>.add
        (((continuous_id.sub continuous_const).div_const (b - a)).mul_const
          (f b))).intervalIntegrable a b
    have hMono := intervalIntegral.integral_mono_on habLt.le
      (hfCont.intervalIntegrable_of_Icc habLt.le) hIntRhs hTrapIneq
    have hEval :
        (∫ x in a..b, (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b)) =
          (b - a) * (f a + f b) / 2 := by
      have hDeriv : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ ↦ (-(b - t) ^ 2 * f a + (t - a) ^ 2 * f b) / (2 * (b - a)))
            (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b) x := by
        intro x _
        have hSub1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) x :=
          ((hasDerivAt_id x).const_sub b).congr_deriv (by norm_num)
        have hSub2 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x :=
          ((hasDerivAt_id x).sub_const a).congr_deriv (by norm_num)
        have hD1 := ((hasDerivAt_comp_pow 2 hSub1).fun_neg).mul_const (f a)
        have hD2 := (hasDerivAt_comp_pow 2 hSub2).mul_const (f b)
        refine ((hD1.fun_add hD2).div_const (2 * (b - a))).congr_deriv ?_
        norm_num
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIntRhs]
      field_simp
      ring
    linarith

private lemma nonneg_on_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg0 : g 0 = 0) (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Ioo 0 b, 0 ≤ g' t) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ g x := by
  intro x hx
  have hMono : MonotoneOn g (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact hg' t ht
  simpa [hg0] using hMono ⟨le_rfl, hb⟩ hx hx.1

private noncomputable def logPolyLo (x : ℝ) : ℝ :=
  let y := x / (2 + x)
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)

private noncomputable def logPolyUp (x : ℝ) : ℝ :=
  logPolyLo x + (x / (2 + x)) ^ 9 / 4

private lemma log_bounds_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    logPolyLo x ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ logPolyUp x := by
  have hy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u / (2 + u)) (2 / (2 + t) ^ 2) t := by
    intro t ht
    refine ((hasDerivAt_id t).fun_div ((hasDerivAt_id t).const_add 2)
      (by dsimp only [id_eq]; linarith [ht.1])).congr_deriv ?_
    simp only [id_eq]
    ring
  have hDerivLo : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt logPolyLo ((1 - (t / (2 + t)) ^ 8) / (1 + t)) t := by
    intro t ht
    have h2t : 2 + t ≠ 0 := by linarith [ht.1]
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hp1 := hy t ht
    have hp3 := (hasDerivAt_comp_pow 3 (hy t ht)).div_const (3 : ℝ)
    have hp5 := (hasDerivAt_comp_pow 5 (hy t ht)).div_const (5 : ℝ)
    have hp7 := (hasDerivAt_comp_pow 7 (hy t ht)).div_const (7 : ℝ)
    refine ((((hp1.fun_add hp3).fun_add hp5).fun_add hp7).const_mul 2).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hLog : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := fun t ht ↦
    ((hasDerivAt_id t).const_add 1).log (by dsimp only [id_eq]; linarith [ht.1])
  constructor
  · have h := nonneg_on_Icc_of_hasDerivAt zero_le_one (by simp [logPolyLo])
      (fun t ht ↦ (hLog t ht).fun_sub (hDerivLo t ht))
      (fun t ht ↦ by
        have hEq : 1 / (1 + t) - (1 - (t / (2 + t)) ^ 8) / (1 + t) =
            (t / (2 + t)) ^ 8 / (1 + t) := by ring
        rw [hEq]
        exact div_nonneg (pow_nonneg (div_nonneg ht.1.le (by linarith [ht.1])) 8)
          (by linarith [ht.1])) x hx
    linarith
  · have hDerivUp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt logPolyUp
          ((1 - (t / (2 + t)) ^ 8) / (1 + t) +
            (9 / 4) * (t / (2 + t)) ^ 8 * (2 / (2 + t) ^ 2)) t := by
      intro t ht
      have hp9 := (hasDerivAt_comp_pow 9 (hy t ht)).div_const (4 : ℝ)
      exact ((hDerivLo t ht).fun_add hp9).congr_deriv (by norm_num; ring)
    have h := nonneg_on_Icc_of_hasDerivAt zero_le_one (by simp [logPolyUp, logPolyLo])
      (fun t ht ↦ (hDerivUp t ht).fun_sub (hLog t ht))
      (fun t ht ↦ by
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        have h2t : 2 + t ≠ 0 := by linarith [ht.1]
        have hEq : (1 - (t / (2 + t)) ^ 8) / (1 + t) +
            (9 / 4) * (t / (2 + t)) ^ 8 * (2 / (2 + t) ^ 2) - 1 / (1 + t) =
            (t / (2 + t)) ^ 8 * (1 + t - 2 * t ^ 2) / (2 * (1 + t) * (2 + t) ^ 2) := by
          field_simp
          ring
        rw [hEq]
        have hPoly : 0 ≤ 1 + t - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
        have hNum : 0 ≤ (t / (2 + t)) ^ 8 * (1 + t - 2 * t ^ 2) :=
          mul_nonneg (pow_nonneg (div_nonneg ht.1.le (by linarith [ht.1])) 8) hPoly
        have hDen : 0 < 2 * (1 + t) * (2 + t) ^ 2 :=
          mul_pos (mul_pos two_pos (by linarith [ht.1])) (sq_pos_of_pos (by linarith [ht.1]))
        exact div_nonneg hNum hDen.le) x hx
    linarith

private noncomputable def atanPolyLo (x : ℝ) : ℝ :=
  x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7

private lemma atan_poly_lo_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    atanPolyLo x ≤ Real.arctan x := by
  have hDerivLo : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt atanPolyLo (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
    intro t _
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have h5 := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    have h7 := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
    exact (((h1.fun_sub h3).fun_add h5).fun_sub h7).congr_deriv (by norm_num)
  have h := nonneg_on_Icc_of_hasDerivAt zero_le_one (by simp [atanPolyLo])
    (fun t ht ↦ (Real.hasDerivAt_arctan t).fun_sub (hDerivLo t ht))
    (fun t _ ↦ by
      have hEq : 1 / (1 + t ^ 2) - (1 - t ^ 2 + t ^ 4 - t ^ 6) = t ^ 8 / (1 + t ^ 2) := by
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [hEq]
      positivity) x hx
  linarith

private lemma arctan_add_cayley_eq {x : ℝ} (hx : -1 < x) :
    Real.arctan x + Real.arctan ((1 - x) / (1 + x)) = Real.pi / 4 := by
  let h : ℝ → ℝ := fun t ↦ Real.arctan t + Real.arctan ((1 - t) / (1 + t))
  have hDeriv : ∀ t ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt h 0 t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1t : 1 + t ≠ 0 := by linarith
    have hArg : HasDerivAt (fun u : ℝ ↦ (1 - u) / (1 + u)) (-2 / (1 + t) ^ 2) t :=
      (((hasDerivAt_id t).const_sub 1).fun_div ((hasDerivAt_id t).const_add 1) h1t).congr_deriv
        (by simp only [id_eq]; ring)
    refine ((Real.hasDerivAt_arctan t).fun_add hArg.arctan).congr_deriv ?_
    have hDen : 1 + ((1 - t) / (1 + t)) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hConst : h x = h 0 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hDeriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hDeriv t ht).deriv) hx (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1))
  have h0 : h 0 = Real.pi / 4 := by
    dsimp only [h]
    simp [Real.arctan_one]
  exact hConst.trans h0

private lemma arctan_inv_add_self {q : ℝ} (hq : 0 < q) :
    Real.arctan (1 / q) + Real.arctan q = Real.pi / 2 := by
  let k : ℝ → ℝ := fun t ↦ Real.arctan (1 / t) + Real.arctan t
  have hDeriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt k 0 t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have htNe : t ≠ 0 := ht.ne'
    have hInv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-1 / t ^ 2) t :=
      ((hasDerivAt_id t).inv htNe).congr_deriv (by simp only [id_eq])
    have hAt : HasDerivAt (fun u : ℝ ↦ Real.arctan (1 / u))
        ((1 + t⁻¹ ^ 2)⁻¹ * (-1 / t ^ 2)) t := by
      simpa only [one_div] using hInv.arctan
    refine (hAt.fun_add (Real.hasDerivAt_arctan t)).congr_deriv ?_
    have hDen : 1 + (1 / t) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hConst : k q = k 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hDeriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hDeriv t ht).deriv) hq (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  have h1 : k 1 = Real.pi / 2 := by
    dsimp only [k]
    simp only [one_div, inv_one, Real.arctan_one]
    ring
  exact hConst.trans h1

private noncomputable def unitLineUpper (q : ℝ) : ℝ :=
  2 * (q * logPolyUp (1 / q ^ 2) +
    (3.1416 / 4 - atanPolyLo ((1 - 1 / q) / (1 + 1 / q)))) /
    (q * (4 * q ^ 2 + 1))

private noncomputable def unitLineLower (q : ℝ) : ℝ :=
  2 * (q * (logPolyLo (q ^ 2) + 2 * logPolyLo ((1 - q) / q)) +
    (3.1415 / 2 - (3.1416 / 4 - atanPolyLo ((1 - q) / (1 + q))))) /
    (q * (4 * q ^ 2 + 1))

private lemma unitLinePower_le_upper {q : ℝ} (hq : 1 ≤ q) :
    unitLinePower 1 q ≤ unitLineUpper q := by
  have hqPos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [unitLinePower_eq 1 hqPos, unitLineUpper]
  have hInvLe : 1 / q ≤ 1 := (div_le_one hqPos).mpr hq
  have hInvSq : 1 / q ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (sq_pos_of_pos hqPos)]
    nlinarith⟩
  have hLog : Real.log ((1 + q ^ 2) / q ^ 2) ≤ logPolyUp (1 / q ^ 2) := by
    have hEq : (1 + q ^ 2) / q ^ 2 = 1 + 1 / q ^ 2 := by
      have hqNe : q ≠ 0 := hqPos.ne'
      field_simp
      ring
    rw [hEq]
    exact (log_bounds_on_Icc hInvSq).2
  have hArgMem : (1 - 1 / q) / (1 + 1 / q) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hInvLe) (by positivity), by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ 1 / q by positivity]⟩
  have hAt : Real.arctan (1 / q) ≤ 3.1416 / 4 - atanPolyLo ((1 - 1 / q) / (1 + 1 / q)) := by
    have hInvPos : (0 : ℝ) < 1 / q := one_div_pos.mpr hqPos
    have hCay := arctan_add_cayley_eq (x := 1 / q) (by linarith)
    linarith [atan_poly_lo_le hArgMem, Real.pi_lt_d4]
  have hDenPos : 0 < q * (4 * q ^ 2 + 1) := mul_pos hqPos (by positivity)
  refine div_le_div_of_nonneg_right ?_ hDenPos.le
  nlinarith

private lemma unitLineLower_le_power {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    unitLineLower q ≤ unitLinePower 1 q := by
  have hqPos : 0 < q := lt_of_lt_of_le (by norm_num) hq0
  rw [unitLinePower_eq 1 hqPos, unitLineLower]
  have hqSq : q ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg q, by nlinarith⟩
  have hSubq : (1 - q) / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq1) hqPos.le, by
      rw [div_le_one hqPos]
      linarith⟩
  have hLog : logPolyLo (q ^ 2) + 2 * logPolyLo ((1 - q) / q) ≤
      Real.log ((1 + q ^ 2) / q ^ 2) := by
    have hEq : (1 + q ^ 2) / q ^ 2 = (1 + q ^ 2) * (1 + (1 - q) / q) ^ 2 := by
      have hqNe : q ≠ 0 := hqPos.ne'
      field_simp
      ring
    rw [hEq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith [(log_bounds_on_Icc hqSq).1, (log_bounds_on_Icc hSubq).1]
  have hArgMem : (1 - q) / (1 + q) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq1) (by positivity), by
      rw [div_le_one (by positivity)]
      linarith⟩
  have hAtInv :
      3.1415 / 2 - (3.1416 / 4 - atanPolyLo ((1 - q) / (1 + q))) ≤ Real.arctan (1 / q) := by
    have hCay := arctan_add_cayley_eq (x := q) (by linarith)
    have hInv := arctan_inv_add_self hqPos
    linarith [atan_poly_lo_le hArgMem, Real.pi_lt_d4, Real.pi_gt_d4]
  have hDenPos : 0 < q * (4 * q ^ 2 + 1) := mul_pos hqPos (by positivity)
  refine div_le_div_of_nonneg_right ?_ hDenPos.le
  nlinarith

private lemma sum_integral_partition {f : ℝ → ℝ} (a h : ℝ) (n : ℕ)
    (hf : ∀ k : ℕ, k < n → IntervalIntegrable f volume (a + k * h) (a + (k + 1) * h)) :
    (∫ x in a..(a + n * h), f x) =
      ∑ k ∈ Finset.range n, ∫ x in (a + k * h)..(a + (k + 1) * h), f x := by
  let pts : ℕ → ℝ := fun k ↦ a + k * h
  have hPts : ∀ k < n, IntervalIntegrable f volume (pts k) (pts (k + 1)) := by
    intro k hk
    simpa [pts, Nat.cast_add, Nat.cast_one] using hf k hk
  simpa [pts] using (intervalIntegral.sum_integral_adjacent_intervals hPts).symm

/-- Counterexamples to unrestricted 2D wall scaling and integrability:
1. For a fixed physical wall `[z₁, z₂] = [1, 2]` with `β = 1, S = 1`, `wallFixedWallPower` is not
   strictly decreasing on `(0, ∞)` (`wallFixedWallPower 1 1 1 2 1 < wallFixedWallPower 1 1 1 2 2`).
2. Consequently, `1 ^ 2 * wallFixedWallPower 1 1 1 2 1 < 2 ^ 2 * wallFixedWallPower 1 1 1 2 2`,
   showing the `q`-integral in `theorem2_fixedWall_scaling` is not independent of `r`.
3. For any `0 < H` and `0 < S`, `Real.pi * S / (10 * q) ≤ unitLinePower S q` on
   `Set.Ioc 0 (min H 1)`, so `unitLinePower S` fails to be integrable on `Set.Ioc 0 H`. -/
theorem theorem2_errata_counterexample :
    wallFixedWallPower 1 1 1 2 1 < wallFixedWallPower 1 1 1 2 2 ∧
      (1 : ℝ) ^ 2 * wallFixedWallPower 1 1 1 2 1 <
        (2 : ℝ) ^ 2 * wallFixedWallPower 1 1 1 2 2 ∧
      ∀ {H S : ℝ}, 0 < H → 0 < S →
        (∀ q ∈ Set.Ioc 0 (min H 1), Real.pi * S / (10 * q) ≤ unitLinePower S q) ∧
          ¬ MeasureTheory.IntegrableOn (unitLinePower S) (Set.Ioc 0 H) := by
  have hFixed : wallFixedWallPower 1 1 1 2 1 < wallFixedWallPower 1 1 1 2 2 := by
    rw [wallFixedWallPower_def, wallFixedWallPower_def,
      theorem2_fixedWall_scaling 1 1 (z₁ := 1) (z₂ := 2) (r := 1)
        zero_lt_one (by norm_num) zero_lt_one,
      theorem2_fixedWall_scaling 1 1 (z₁ := 1) (z₂ := 2) (r := 2)
        zero_lt_one (by norm_num) (by norm_num)]
    have hContIcc : ∀ {a b : ℝ}, 0 < a → ContinuousOn (unitLinePower 1) (Set.Icc a b) := by
      intro a b ha
      exact (continuousOn_unitLinePower 1).mono fun q hq ↦ lt_of_lt_of_le ha hq.1
    have hIntIcc : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        IntervalIntegrable (unitLinePower 1) volume a b :=
      fun ha hab ↦ (hContIcc ha).intervalIntegrable_of_Icc hab
    have hUpSum :
        (∫ q in (1 : ℝ)..2, unitLinePower 1 q) ≤
          ∑ k ∈ Finset.range 10, (1 / 10 : ℝ) *
            (unitLineUpper (1 + (k : ℝ) * (1 / 10)) +
              unitLineUpper (1 + ((k : ℝ) + 1) * (1 / 10))) / 2 := by
      have hEnd1 : (1 : ℝ) + ((10 : ℕ) : ℝ) * (1 / 10) = 2 := by norm_num
      have hPart : (∫ q in (1 : ℝ)..2, unitLinePower 1 q) =
          ∑ k ∈ Finset.range 10,
            ∫ q in (1 + (k : ℝ) * (1 / 10))..(1 + ((k : ℝ) + 1) * (1 / 10)),
              unitLinePower 1 q := by
        rw [← hEnd1]
        exact sum_integral_partition (f := unitLinePower 1) (a := 1) (h := 1 / 10) (n := 10)
          fun k _ ↦ hIntIcc (by positivity) (by linarith)
      rw [hPart]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set a : ℝ := 1 + (k : ℝ) * (1 / 10)
      set b : ℝ := 1 + ((k : ℝ) + 1) * (1 / 10)
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb1 : 1 ≤ b := by linarith
      have hSub : Set.Icc a b ⊆ Set.Ici (1 / 2 : ℝ) :=
        fun q hq ↦ le_trans (by norm_num) (ha1.trans hq.1)
      have hHH := hermite_hadamard_on_Icc hab
        (convexOn_unitLinePower_one.subset hSub (convex_Icc a b)) (hContIcc (by linarith))
      have hU1 := unitLinePower_le_upper ha1
      have hU2 := unitLinePower_le_upper hb1
      have hba : b - a = 1 / 10 := by dsimp [a, b]; ring
      rw [hba] at hHH
      linarith
    have hLoSum :
        ∑ k ∈ Finset.range 10, (1 / 20 : ℝ) *
          unitLineLower (((1 / 2 + (k : ℝ) * (1 / 20)) +
            (1 / 2 + ((k : ℝ) + 1) * (1 / 20))) / 2) ≤
          ∫ q in (1 / 2 : ℝ)..1, unitLinePower 1 q := by
      have hEnd2 : (1 / 2 : ℝ) + ((10 : ℕ) : ℝ) * (1 / 20) = 1 := by norm_num
      have hPart : (∫ q in (1 / 2 : ℝ)..1, unitLinePower 1 q) =
          ∑ k ∈ Finset.range 10,
            ∫ q in (1 / 2 + (k : ℝ) * (1 / 20))..(1 / 2 + ((k : ℝ) + 1) * (1 / 20)),
              unitLinePower 1 q := by
        have hP := sum_integral_partition (f := unitLinePower 1) (a := 1 / 2) (h := 1 / 20)
          (n := 10) fun k _ ↦ hIntIcc (by positivity) (by linarith)
        rwa [hEnd2] at hP
      rw [hPart]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkLt : k < 10 := Finset.mem_range.mp hk
      have hk9 : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hkLt
      set c : ℝ := 1 / 2 + (k : ℝ) * (1 / 20)
      set d : ℝ := 1 / 2 + ((k : ℝ) + 1) * (1 / 20)
      have hcd : c ≤ d := by dsimp [c, d]; linarith
      have hcHalf : 1 / 2 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmHalf : 1 / 2 ≤ (c + d) / 2 := by dsimp [c, d]; linarith
      have hmOne : (c + d) / 2 ≤ 1 := by dsimp [c, d]; linarith
      have hSub : Set.Icc c d ⊆ Set.Ici (1 / 2 : ℝ) := fun q hq ↦ hcHalf.trans hq.1
      have hHH := hermite_hadamard_on_Icc hcd
        (convexOn_unitLinePower_one.subset hSub (convex_Icc c d)) (hContIcc (by linarith))
      have hL := unitLineLower_le_power hmHalf hmOne
      have hdc : d - c = 1 / 20 := by dsimp [c, d]; ring
      rw [hdc] at hHH
      linarith
    have hRatLt :
        (1 / 1 ^ 2 : ℝ) *
          (∑ k ∈ Finset.range 10, (1 / 10 : ℝ) *
            (unitLineUpper (1 + (k : ℝ) * (1 / 10)) +
              unitLineUpper (1 + ((k : ℝ) + 1) * (1 / 10))) / 2) <
        (1 / 2 ^ 2 : ℝ) *
          (∑ k ∈ Finset.range 10, (1 / 20 : ℝ) *
            unitLineLower (((1 / 2 + (k : ℝ) * (1 / 20)) +
              (1 / 2 + ((k : ℝ) + 1) * (1 / 20))) / 2)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [unitLineUpper, unitLineLower, logPolyUp, logPolyLo, atanPolyLo]
    have hLhsEq : (1 : ℝ) / 1 = 1 := by norm_num
    have hRhsEq : (2 : ℝ) / 1 = 2 := by norm_num
    have hRhsEq2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hLhsEq, hRhsEq, hRhsEq2]
    nlinarith
  refine ⟨hFixed, ?_, ?_⟩
  · have hNonneg : 0 ≤ wallFixedWallPower 1 1 1 2 1 := by
      rw [wallFixedWallPower_def,
        theorem2_fixedWall_scaling 1 1 (z₁ := 1) (z₂ := 2) (r := 1)
          zero_lt_one (by norm_num) zero_lt_one]
      norm_num
      refine intervalIntegral.integral_nonneg (by norm_num) fun q hq ↦ ?_
      exact (unitLinePower_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hq.1)).le
    linarith
  · intro H S hH hS
    have hLow : ∀ q ∈ Set.Ioc 0 (min H 1), Real.pi * S / (10 * q) ≤ unitLinePower S q := by
      rintro q ⟨hq0, hqMin⟩
      have hq1 : q ≤ 1 := hqMin.trans (min_le_right H 1)
      rw [unitLinePower_eq S hq0]
      have hLogNonneg : 0 ≤ Real.log ((1 + q ^ 2) / q ^ 2) := by
        refine Real.log_nonneg ?_
        rw [one_le_div (sq_pos_of_pos hq0)]
        linarith
      have hAtGe : Real.pi / 4 ≤ Real.arctan (1 / q) := by
        rw [← Real.arctan_one]
        exact Real.arctan_mono (one_le_one_div hq0 hq1)
      have hNum : Real.pi * S / 2 ≤
          2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) := by
        nlinarith [mul_nonneg hq0.le hLogNonneg]
      have hDenPos : 0 < q * (4 * q ^ 2 + 1) := mul_pos hq0 (by positivity)
      have hDenLe : q * (4 * q ^ 2 + 1) ≤ 5 * q := by nlinarith
      calc Real.pi * S / (10 * q)
          = (Real.pi * S / 2) / (5 * q) := by ring
        _ ≤ (2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q))) / (5 * q) :=
            div_le_div_of_nonneg_right hNum (by linarith)
        _ ≤ 2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) /
              (q * (4 * q ^ 2 + 1)) :=
            div_le_div_of_nonneg_left (by positivity) hDenPos hDenLe
    refine ⟨hLow, fun hInt ↦ ?_⟩
    set a : ℝ := min H 1
    have haPos : 0 < a := lt_min hH zero_lt_one
    have hIntA : IntegrableOn (unitLinePower S) (Set.Ioc 0 a) :=
      hInt.mono_set (Set.Ioc_subset_Ioc_right (min_le_left H 1))
    have hInvInt : IntegrableOn (fun q : ℝ ↦ (Real.pi * S / 10) * q⁻¹) (Set.Ioc 0 a) := by
      refine hIntA.mono' ?_ ?_
      · exact (continuousOn_const.mul (continuousOn_id.inv₀ fun q hq ↦
          (Set.mem_Ioc.mp hq).1.ne')).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        have hNonneg : 0 ≤ (Real.pi * S / 10) * q⁻¹ :=
          mul_nonneg (by positivity) (inv_nonneg.mpr hq.1.le)
        rw [Real.norm_of_nonneg hNonneg]
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hLow q hq
    have hcPos : 0 < Real.pi * S / 10 := by positivity
    have hInvOnly : IntegrableOn (fun q : ℝ ↦ q⁻¹) (Set.Ioc 0 a) :=
      (hInvInt.const_mul (Real.pi * S / 10)⁻¹).congr
        (ae_of_all _ fun q ↦ inv_mul_cancel_left₀ hcPos.ne' q⁻¹)
    have hIntv : IntervalIntegrable (fun q : ℝ ↦ q⁻¹) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haPos.le).mpr hInvOnly
    rw [intervalIntegrable_inv_iff] at hIntv
    rcases hIntv with hZero | hNotMem
    · exact haPos.ne hZero
    · exact hNotMem Set.left_mem_uIcc

/-- Planar Poisson random-measure counterexample lifting `theorem2_errata_counterexample` to the
canonical planar Poisson random measure `(MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw` with
`β = 1`, `S = 1`, fixed physical wall `[z₁, z₂] = [1, 2]`, and corridor lengths `r = 1, 2`. -/
theorem theorem2_poisson_wall_counterexample :
    wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 <
      wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 2 1 2 ∧
    (1 : ℝ) ^ 2 * wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 <
      (2 : ℝ) ^ 2 * wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 2 1 2 := by
  have hp : TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))) := by
    simpa using @MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw (ℝ × ℝ) _
      MeasureTheory.volume inferInstance
  have h1 :
      wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 =
        wallFixedWallPower 1 1 1 2 1 :=
    campbell_wall_risPower zero_le_one hp 1 zero_lt_one zero_lt_one (by norm_num)
  have h2 :
      wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 2 1 2 =
        wallFixedWallPower 1 1 1 2 2 :=
    campbell_wall_risPower zero_le_one hp 1 (by norm_num) zero_lt_one (by norm_num)
  rw [h1, h2]
  exact ⟨theorem2_errata_counterexample.1, theorem2_errata_counterexample.2.1⟩

/-- Corridor-regime monotonicity (`r ≥ 2 * z₂`) for the 2D Poisson wall expected RIS power
`wallExpectedRisPower P N S r z₁ z₂` when `0 < β`, `0 < S`, and `0 < z₁ < z₂`. -/
theorem theorem2_poisson_fixedWall_strictAntiOn {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure (ℝ × ℝ)} {β S z₁ z₂ : ℝ}
    (hβ : 0 < β) (hS : 0 < S) (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal β) • MeasureTheory.volume)) :
    StrictAntiOn (fun r ↦ wallExpectedRisPower P N S r z₁ z₂) (Set.Ici (2 * z₂)) := by
  intro r₁ hr₁ r₂ hr₂ hr
  dsimp only
  have hr₁Pos : 0 < r₁ := lt_of_lt_of_le (by linarith) (Set.mem_Ici.mp hr₁)
  have hr₂Pos : 0 < r₂ := lt_trans hr₁Pos hr
  rw [campbell_wall_risPower hβ.le hp S hr₁Pos hz₁ hz₁₂.le,
    campbell_wall_risPower hβ.le hp S hr₂Pos hz₁ hz₁₂.le,
    ← wallFixedWallPower_def, ← wallFixedWallPower_def]
  exact strictAntiOn_wallFixedWallPower hβ hS hz₁ hz₁₂ hr₁ hr₂ hr

private lemma isPoissonRandomMeasure_prod_volume_one :
    TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))) := by
  simpa using @MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw (ℝ × ℝ) _
    MeasureTheory.volume inferInstance

/-- Non-vacuous fixed-wall witness on the canonical planar Poisson random measure
`(MeasureTheory.volume : Measure (ℝ × ℝ)).poissonLaw` (`β = 1`, `S = 1`, `[z₁, z₂] = [1, 2]`):
strict positivity at the baseline `r = 1` and strict decrease in the repaired corridor regime
`r ≥ 2 * z₂ = 4` (`r = 4` vs. `r = 5`). -/
theorem theorem2_fixedWall_nonvacuity_witness :
    0 < wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 ∧
      wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 5 1 2 <
        wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 4 1 2 := by
  have hp := isPoissonRandomMeasure_prod_volume_one
  have h1 :
      wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 =
        (1 / 1 ^ 2) * (∫ q in (1 / 1 : ℝ)..(2 / 1), unitLinePower 1 q) :=
    (campbell_wall_risPower zero_le_one hp 1 zero_lt_one zero_lt_one (by norm_num)).trans
      (theorem2_fixedWall_scaling 1 1 zero_lt_one (by norm_num) zero_lt_one)
  have hCont : ContinuousOn (unitLinePower 1) (Set.Icc (1 : ℝ) 2) :=
    (continuousOn_unitLinePower 1).mono fun q hq ↦ lt_of_lt_of_le zero_lt_one hq.1
  have hIntPos : 0 < ∫ q in (1 : ℝ)..2, unitLinePower 1 q :=
    intervalIntegral.integral_pos (by norm_num) hCont
      (fun q hq ↦ (unitLinePower_pos zero_lt_one (lt_trans zero_lt_one hq.1)).le)
      ⟨1, ⟨le_rfl, by norm_num⟩, unitLinePower_pos zero_lt_one zero_lt_one⟩
  have hPos :
      0 < wallExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 1 1 2 := by
    rw [h1]
    norm_num
    exact hIntPos
  have hDec :
      wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 5 1 2 <
        wallExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).poissonLaw id 1 4 1 2 :=
    theorem2_poisson_fixedWall_strictAntiOn zero_lt_one zero_lt_one zero_lt_one (by norm_num) hp
      (by norm_num : (4 : ℝ) ∈ Set.Ici (2 * 2)) (by norm_num : (5 : ℝ) ∈ Set.Ici (2 * 2))
      (by norm_num)
  exact ⟨hPos, hDec⟩

end Papers.arxiv_2105_07383
