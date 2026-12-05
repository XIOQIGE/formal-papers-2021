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

public import Papers.arxiv_2105_07383.PiecewiseApproximation
public import PaperLib.Probability.PointProcess.CampbellBoxExpectation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 1D Poisson Corridor RIS Expectations and Piecewise Linear Integral Approximations

This module formalizes the 1D Poisson corridor stochastic-geometry analysis for random RIS
deployments, establishing Campbell first-moment formulas (via
`PaperLib.Probability.PointProcess.CampbellBoxExpectation`), exact closed-form corridor
integrals, the unit-corridor integrated kernel, piecewise linear integral approximations with
quantitative $L^1$ error bounds, and a formal counterexample for the $2 G \rho$ vs. $2 S \rho$
prefactor symbol mismatch.

## Main declarations

* **1D Poisson corridor Campbell expectation**:
  `Papers.arxiv_2105_07383.corridorExpectedRisPower`,
  `Papers.arxiv_2105_07383.campbell_corridor_risPower`, and
  `Papers.arxiv_2105_07383.campbell_corridor_pointConfig`.
* **Exact 1D corridor integral and symbol-mismatch counterexample**:
  `Papers.arxiv_2105_07383.theorem1Formula`,
  `Papers.arxiv_2105_07383.theorem1_unit_integral`,
  `Papers.arxiv_2105_07383.theorem1_closedForm_integral`,
  `Papers.arxiv_2105_07383.theorem1_poisson_corridor_power`,
  `Papers.arxiv_2105_07383.theorem1_errata_G_vs_S_counterexample`, and
  `Papers.arxiv_2105_07383.theorem1_poisson_corridor_power_witness`.
* **Unit-corridor integrated power kernel**:
  `Papers.arxiv_2105_07383.unitLinePower`,
  `Papers.arxiv_2105_07383.unitLinePower_eq`,
  `Papers.arxiv_2105_07383.continuousOn_unitLinePower`,
  `Papers.arxiv_2105_07383.unitLinePower_pos`, and
  `Papers.arxiv_2105_07383.intervalIntegral_risAdditionalPower_eq_unitLinePower`.
* **Piecewise linear corridor integral approximation and $L^1$ error bound**:
  `Papers.arxiv_2105_07383.proposition1Formula`,
  `Papers.arxiv_2105_07383.proposition1_unit_integral`,
  `Papers.arxiv_2105_07383.proposition1_corridor_integral`,
  `Papers.arxiv_2105_07383.proposition1_poisson_corridor_approx`,
  `Papers.arxiv_2105_07383.abs_theorem1_sub_proposition1_le`,
  `Papers.arxiv_2105_07383.abs_corridorExpectedRisPower_sub_proposition1_le`, and
  `Papers.arxiv_2105_07383.proposition1_poisson_corridor_approx_witness`.

## Source correspondence

`arXiv:2105.07383v1` (`main.tex`, Section IV):
* Lines 279–287, Theorem 1, Eq. `\eqref{eq:Pav-theorem}`: `corridorExpectedRisPower`,
  `campbell_corridor_risPower`, `campbell_corridor_pointConfig`, `theorem1Formula`,
  `theorem1_unit_integral`, `theorem1_closedForm_integral`, `theorem1_poisson_corridor_power`,
  `theorem1_errata_G_vs_S_counterexample`, and `theorem1_poisson_corridor_power_witness`.
* Lines 306–313, Proposition 1, Eq. `\eqref{eq:int_piece}`: `proposition1Formula`,
  `proposition1_unit_integral`, `proposition1_corridor_integral`,
  `proposition1_poisson_corridor_approx`, `abs_theorem1_sub_proposition1_le`,
  `abs_corridorExpectedRisPower_sub_proposition1_le`, and
  `proposition1_poisson_corridor_approx_witness`.

## Formalization notes

* In Section IV, Theorem 1, Eq. `\eqref{eq:Pav-theorem}`, the prefactor is printed as $2 G \rho$
  using the Section II channel matrix symbol $G$ instead of the Section III single-RIS power
  constant $S$ (`theorem1_errata_G_vs_S_counterexample`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2105_07383

private lemma hasDerivAt_comp_pow {f : ℝ → ℝ} {f' x : ℝ} (n : ℕ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x :=
  (hasDerivAt_pow n (f x)).comp x hf

/-! ### 1. 1D Poisson Corridor Campbell Expectation -/

private lemma continuous_risAdditionalPower (S r : ℝ) {z : ℝ} (hz : z ≠ 0) :
    Continuous (fun y ↦ risAdditionalPower S r z y) := by
  have hFun :
      (fun y ↦ risAdditionalPower S r z y) =
        fun y ↦ S / ((y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2)) :=
    funext fun y ↦ risAdditionalPower_def S r z y
  rw [hFun]
  refine continuous_const.div (by fun_prop) fun y ↦ ?_
  have h1 : 0 < y ^ 2 + z ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_ne_zero hz)
  have h2 : 0 < (r - y) ^ 2 + z ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg (r - y)) (sq_pos_of_ne_zero hz)
  exact (mul_pos h1 h2).ne'

/-- Expected additional RIS-scattered power received along a corridor of length `r` and ceiling
height `z` when RIS elements form a point process `N` under probability measure `P`. -/
noncomputable def corridorExpectedRisPower {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure ℝ) (S r z : ℝ) : ℝ :=
  ∫ ω, (∫ y in Set.Icc 0 r, risAdditionalPower S r z y ∂N ω) ∂P

/-- Definitional unfolding of `corridorExpectedRisPower`. -/
theorem corridorExpectedRisPower_def {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure ℝ) (S r z : ℝ) :
    corridorExpectedRisPower P N S r z =
      ∫ ω, (∫ y in Set.Icc 0 r, risAdditionalPower S r z y ∂N ω) ∂P :=
  by rw [corridorExpectedRisPower]

@[simp, grind =]
theorem corridorExpectedRisPower_zero_left {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (N : Ω → MeasureTheory.Measure ℝ) (r z : ℝ) :
    corridorExpectedRisPower P N 0 r z = 0 := by
  simp [corridorExpectedRisPower_def]

/-- Campbell's first-moment theorem for the 1D Poisson corridor deployment: for any Poisson random
measure `N` on `ℝ` with homogeneous intensity `ρ ≥ 0`, the corridor RIS power integral is
`P`-integrable and its expectation equals `ρ * ∫ y in 0..r, risAdditionalPower S r z y`. -/
theorem campbell_corridor_risPower {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal ρ) • MeasureTheory.volume))
    (S : ℝ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    MeasureTheory.Integrable
        (fun ω ↦ ∫ y in Set.Icc 0 r, risAdditionalPower S r z y ∂N ω) P ∧
      corridorExpectedRisPower P N S r z =
        ρ * (∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) := by
  rw [corridorExpectedRisPower_def]
  exact ProbabilityTheory.campbell_Icc_isPoissonRandomMeasure hρ hp hr.le
    (continuous_risAdditionalPower S r hz.ne').continuousOn

/-- Canonical specialization of Campbell's corridor expectation formula to `PointConfig ℝ` under
the canonical Borel Poisson configuration measure
`(((ρ : ℝ≥0∞) • volume).poissonLaw).map PointConfig.ofMeasure`. -/
theorem campbell_corridor_pointConfig (ρ : NNReal) (S : ℝ)
    {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    ∫ ω : ProbabilityTheory.PointConfig ℝ,
        (∫ y in Set.Icc 0 r, risAdditionalPower S r z y ∂ω.toMeasure)
        ∂((((ρ : ℝ≥0∞) • (MeasureTheory.volume : MeasureTheory.Measure ℝ)).poissonLaw).map
          ProbabilityTheory.PointConfig.ofMeasure) =
      (ρ : ℝ) * (∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) := by
  have hCont : ContinuousOn (risAdditionalPower S r z) (Set.Icc 0 r) :=
    (continuous_risAdditionalPower S r hz.ne').continuousOn
  have hEq :
      (fun ω : ProbabilityTheory.PointConfig ℝ ↦
          ∫ y in Set.Icc 0 r, risAdditionalPower S r z y ∂ω.toMeasure) =
        fun ω : ProbabilityTheory.PointConfig ℝ ↦
          ∑' y : (ω.window (Set.Icc 0 r)).pts, risAdditionalPower S r z y.1 :=
    funext fun ω ↦ MeasureTheory.integral_Icc_pointConfig_toMeasure ω hCont
  rw [hEq]
  exact ProbabilityTheory.campbell_Icc_pointConfig id
    (ProbabilityTheory.isPoissonRandomMeasure_ofMeasure_poissonLaw_real ρ) hr.le hCont

/-! ### 2. Exact Closed-Form 1D Corridor Integral -/

/-- Closed-form expression for the expected additional received power along a 1D Poisson corridor
of length `r`, ceiling height `z`, RIS density `ρ`, and single-RIS scattering constant `S`. -/
noncomputable def theorem1Formula (S ρ r z : ℝ) : ℝ :=
  2 * S * ρ *
      (Real.log (((r ^ 2 * (z ^ 2 / r ^ 2 + 1)) / z ^ 2) ^ (z / r)) +
        Real.arctan (r / z)) /
    (r ^ 3 * (4 * z ^ 3 / r ^ 3 + z / r))

/-- Definitional unfolding of `theorem1Formula`. -/
theorem theorem1Formula_def (S ρ r z : ℝ) :
    theorem1Formula S ρ r z =
      2 * S * ρ *
          (Real.log (((r ^ 2 * (z ^ 2 / r ^ 2 + 1)) / z ^ 2) ^ (z / r)) +
            Real.arctan (r / z)) /
        (r ^ 3 * (4 * z ^ 3 / r ^ 3 + z / r)) :=
  by rw [theorem1Formula]

@[simp, grind =]
theorem theorem1Formula_zero_left (ρ r z : ℝ) :
    theorem1Formula 0 ρ r z = 0 := by
  simp [theorem1Formula_def]

private lemma continuous_normalizedExactPower_of_ne_zero (S : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Continuous (fun p ↦ normalizedExactPower S q p) := by
  have hFun :
      (fun p ↦ normalizedExactPower S q p) =
        fun p ↦ S / ((p ^ 2 + q ^ 2) * ((1 - p) ^ 2 + q ^ 2)) :=
    funext fun p ↦ normalizedExactPower_eq S q p
  rw [hFun]
  exact continuous_const.div (by fun_prop) fun p ↦
    (normalizedExactPower_denom_pos hq p).ne'

/-- Exact unit-corridor integral of the normalized single-RIS power `normalizedExactPower 1 q p`
over `p ∈ [0, 1]` for `0 < q`. -/
theorem theorem1_unit_integral {q : ℝ} (hq : 0 < q) :
    ∫ p in (0 : ℝ)..1, normalizedExactPower 1 q p =
      2 * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) /
        (q * (4 * q ^ 2 + 1)) := by
  let F : ℝ → ℝ := fun p ↦
    (Real.log (p ^ 2 + q ^ 2) - Real.log ((1 - p) ^ 2 + q ^ 2) +
      (1 / q) * Real.arctan (p / q) - (1 / q) * Real.arctan ((1 - p) / q)) / (4 * q ^ 2 + 1)
  have hDeriv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (normalizedExactPower 1 q p) p := by
    intro p _
    have hD1 : p ^ 2 + q ^ 2 ≠ 0 := by positivity
    have hD2 : (1 - p) ^ 2 + q ^ 2 ≠ 0 := by positivity
    have h4q : 4 * q ^ 2 + 1 ≠ 0 := by positivity
    have hLog1 : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 + q ^ 2))
        ((2 * p) / (p ^ 2 + q ^ 2)) p := by
      simpa using ((hasDerivAt_pow 2 p).add_const (q ^ 2)).log hD1
    have hSub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
      ((hasDerivAt_id p).const_sub 1).congr_deriv (by norm_num)
    have hLog2 : HasDerivAt (fun x : ℝ ↦ Real.log ((1 - x) ^ 2 + q ^ 2))
        ((-2 * (1 - p)) / ((1 - p) ^ 2 + q ^ 2)) p :=
      (((hasDerivAt_comp_pow 2 hSub).add_const (q ^ 2)).log hD2).congr_deriv (by norm_num)
    have hAt1 : HasDerivAt (fun x : ℝ ↦ (1 / q) * Real.arctan (x / q))
        ((1 / q) * ((1 / q) / (1 + (p / q) ^ 2))) p :=
      (((hasDerivAt_id p).div_const q).arctan.const_mul (1 / q)).congr_deriv
        (by simp only [id_eq]; ring)
    have hAt2 : HasDerivAt (fun x : ℝ ↦ (1 / q) * Real.arctan ((1 - x) / q))
        ((1 / q) * ((-1 / q) / (1 + ((1 - p) / q) ^ 2))) p := by
      have hArg : HasDerivAt (fun x : ℝ ↦ (1 - x) / q) (-1 / q) p :=
        (hSub.div_const q).congr_deriv (by ring)
      exact (hArg.arctan.const_mul (1 / q)).congr_deriv (by ring)
    refine (((hLog1.fun_sub hLog2).fun_add hAt1).fun_sub hAt2).div_const (4 * q ^ 2 + 1)
      |>.congr_deriv ?_
    rw [normalizedExactPower_eq]
    have hqNe : q ≠ 0 := hq.ne'
    have hA1 : 1 + (p / q) ^ 2 ≠ 0 := by positivity
    have hA2 : 1 + ((1 - p) / q) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hCont : Continuous (fun p ↦ normalizedExactPower 1 q p) :=
    continuous_normalizedExactPower_of_ne_zero 1 hq.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont.intervalIntegrable 0 1)]
  have hLogDiv : Real.log (1 + q ^ 2) - Real.log (q ^ 2) = Real.log ((1 + q ^ 2) / q ^ 2) :=
    (Real.log_div (by positivity) (by positivity)).symm
  have hqNe : q ≠ 0 := hq.ne'
  have h4q : 4 * q ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [F]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, sub_zero, one_pow, sub_self, zero_div,
    Real.arctan_zero, mul_zero, add_zero]
  rw [← hLogDiv]
  set L1 : ℝ := Real.log (1 + q ^ 2)
  set L0 : ℝ := Real.log (q ^ 2)
  set A : ℝ := Real.arctan (1 / q)
  field_simp
  ring

private lemma normalizedExactPower_eq_mul_one (S q p : ℝ) :
    normalizedExactPower S q p = S * normalizedExactPower 1 q p := by
  rw [normalizedExactPower_eq, normalizedExactPower_eq]
  ring

private lemma risAdditionalPower_scaling_aux (S : ℝ) {r z : ℝ}
    (hr : r ≠ 0) (hz : z ≠ 0) (y : ℝ) :
    risAdditionalPower S r z y = (1 / r ^ 4) * normalizedExactPower S (z / r) (y / r) := by
  rw [risAdditionalPower_def, normalizedExactPower_eq,
    show ((y / r) ^ 2 + (z / r) ^ 2) * ((1 - y / r) ^ 2 + (z / r) ^ 2) =
      ((y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2)) / r ^ 4 by field_simp]
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr
  have hDen : (y ^ 2 + z ^ 2) * ((r - y) ^ 2 + z ^ 2) ≠ 0 := by positivity
  field_simp

/-- Closed-form evaluation of the scaled 1D corridor integral
`ρ * ∫ y in 0..r, risAdditionalPower S r z y` for `0 < r` and `0 < z`. -/
theorem theorem1_closedForm_integral (S ρ : ℝ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    ρ * (∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) = theorem1Formula S ρ r z := by
  have hScale :
      (fun y ↦ risAdditionalPower S r z y) =
        fun y ↦ (S / r ^ 4) * normalizedExactPower 1 (z / r) (y / r) := by
    ext y
    rw [risAdditionalPower_scaling_aux S hr.ne' hz.ne' y, normalizedExactPower_eq_mul_one]
    ring
  rw [hScale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ hr.ne', smul_eq_mul, zero_div, div_self hr.ne',
    theorem1_unit_integral (div_pos hz hr), theorem1Formula_def]
  have hBasePos : 0 < (r ^ 2 * (z ^ 2 / r ^ 2 + 1)) / z ^ 2 := by positivity
  rw [Real.log_rpow hBasePos, one_div_div]
  have hArgEq : (r ^ 2 * (z ^ 2 / r ^ 2 + 1)) / z ^ 2 = (1 + (z / r) ^ 2) / (z / r) ^ 2 := by
    have hrNe : r ≠ 0 := hr.ne'
    have hzNe : z ≠ 0 := hz.ne'
    field_simp
    ring
  rw [hArgEq]
  set L : ℝ := Real.log ((1 + (z / r) ^ 2) / (z / r) ^ 2)
  set A : ℝ := Real.arctan (r / z)
  have hrNe : r ≠ 0 := hr.ne'
  have hzNe : z ≠ 0 := hz.ne'
  have hDenNe : 4 * (z / r) ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- Exact closed-form expected RIS-scattered power for a 1D Poisson corridor deployment of
intensity `ρ ≥ 0`, corridor length `r > 0`, and ceiling height `z > 0`. -/
theorem theorem1_poisson_corridor_power {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal ρ) • MeasureTheory.volume))
    (S : ℝ) {r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    corridorExpectedRisPower P N S r z = theorem1Formula S ρ r z :=
  (campbell_corridor_risPower hρ hp S hr hz).2.trans (theorem1_closedForm_integral S ρ hr hz)

/-- Counterexample witnessing the symbol mismatch (`2 G ρ` instead of `2 S ρ`) in the printed
closed-form corridor power formula when `S = 1`, `G = 2`, `r = 1`, `z = 1`, and `ρ = 1`. -/
theorem theorem1_errata_G_vs_S_counterexample :
    corridorExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw
        id 1 1 1 ≠
      theorem1Formula 2 1 1 1 := by
  have hp : TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
    simpa using MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  rw [theorem1_poisson_corridor_power zero_le_one hp 1 zero_lt_one zero_lt_one,
    theorem1Formula_def, theorem1Formula_def]
  have hLogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAtPos : 0 < Real.arctan 1 := Real.arctan_pos.mpr zero_lt_one
  rw [Real.arctan_one] at hAtPos
  have hBase : (((1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 + 1)) / (1 : ℝ) ^ 2) ^
      ((1 : ℝ) / 1) = 2 := by
    norm_num
  rw [hBase]
  norm_num
  linarith

/-- Non-vacuous witness instantiating `theorem1_poisson_corridor_power` on the canonical 1D
Poisson random measure `(MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw` with
`ρ = 1`, `S = 1`, `r = 1`, and `z = 1`. -/
theorem theorem1_poisson_corridor_power_witness :
    corridorExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id 1 1 1 =
      theorem1Formula 1 1 1 1 ∧
    0 < corridorExpectedRisPower
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id 1 1 1 := by
  have hp : TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
    simpa using MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  have hEq :
      corridorExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id 1 1 1 =
        theorem1Formula 1 1 1 1 :=
    theorem1_poisson_corridor_power zero_le_one hp 1 zero_lt_one zero_lt_one
  refine ⟨hEq, ?_⟩
  rw [hEq, theorem1Formula_def]
  have hLogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAtPos : 0 < Real.arctan 1 := Real.arctan_pos.mpr zero_lt_one
  rw [Real.arctan_one] at hAtPos
  have hBase : (((1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 + 1)) / (1 : ℝ) ^ 2) ^
      ((1 : ℝ) / 1) = 2 := by
    norm_num
  rw [hBase]
  norm_num
  linarith

/-! ### 3. Unit-Corridor Integrated Power Kernel -/

/-- Unit-corridor integrated normalized RIS power `unitLinePower S q = ∫ p in 0..1, P_RIS(1, q; p)`
as a function of the normalized ceiling height `q = z / r`. -/
noncomputable def unitLinePower (S q : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, normalizedExactPower S q p

/-- Definitional unfolding of `unitLinePower`. -/
theorem unitLinePower_def (S q : ℝ) :
    unitLinePower S q = ∫ p in (0 : ℝ)..1, normalizedExactPower S q p :=
  by rw [unitLinePower]

@[simp, grind =]
theorem unitLinePower_zero_left (q : ℝ) :
    unitLinePower 0 q = 0 := by
  simp [unitLinePower_def]

/-- Exact closed-form expression for `unitLinePower S q` when `0 < q`. -/
theorem unitLinePower_eq (S : ℝ) {q : ℝ} (hq : 0 < q) :
    unitLinePower S q =
      2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) /
        (q * (4 * q ^ 2 + 1)) := by
  rw [unitLinePower_def]
  have hScale :
      (fun p ↦ normalizedExactPower S q p) =
        fun p ↦ S * normalizedExactPower 1 q p :=
    funext fun p ↦ normalizedExactPower_eq_mul_one S q p
  rw [hScale, intervalIntegral.integral_const_mul, theorem1_unit_integral hq]
  ring

/-- Continuity of `q ↦ unitLinePower S q` on `(0, ∞)`. -/
theorem continuousOn_unitLinePower (S : ℝ) :
    ContinuousOn (unitLinePower S) (Set.Ioi 0) := by
  have hEq : Set.EqOn (unitLinePower S)
      (fun q ↦ 2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) /
        (q * (4 * q ^ 2 + 1))) (Set.Ioi 0) := fun q hq ↦
    unitLinePower_eq S hq
  refine ContinuousOn.congr ?_ hEq
  have hLog : ContinuousOn (fun q : ℝ ↦ Real.log ((1 + q ^ 2) / q ^ 2)) (Set.Ioi 0) := by
    refine ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ ?_)
      fun q hq ↦ ?_
    · exact (sq_pos_of_pos hq).ne'
    · exact (div_pos (by positivity) (sq_pos_of_pos hq)).ne'
  have hAt : ContinuousOn (fun q : ℝ ↦ Real.arctan (1 / q)) (Set.Ioi 0) :=
    Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun q hq ↦ hq.ne')
  refine ContinuousOn.div
    (continuousOn_const.mul ((continuousOn_id.mul hLog).add hAt))
    (by fun_prop) fun q hq ↦ ?_
  exact (mul_pos hq (by positivity)).ne'

/-- Strict positivity of `unitLinePower S q` when `0 < S` and `0 < q`. -/
theorem unitLinePower_pos {S q : ℝ} (hS : 0 < S) (hq : 0 < q) :
    0 < unitLinePower S q := by
  rw [unitLinePower_eq S hq]
  have hLogNonneg : 0 ≤ Real.log ((1 + q ^ 2) / q ^ 2) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (sq_pos_of_pos hq)]
    linarith
  have hAtPos : 0 < Real.arctan (1 / q) := Real.arctan_pos.mpr (one_div_pos.mpr hq)
  have hNumPos : 0 < 2 * S * (q * Real.log ((1 + q ^ 2) / q ^ 2) + Real.arctan (1 / q)) :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg hq.le hLogNonneg) hAtPos)
  exact div_pos hNumPos (mul_pos hq (by positivity))

/-- Change-of-variables identity relating the physical 1D corridor integral of
`risAdditionalPower S r z` over `[0, r]` to `unitLinePower S (z / r)` for `0 < r` and `z ≠ 0`. -/
theorem intervalIntegral_risAdditionalPower_eq_unitLinePower
    (S : ℝ) {r z : ℝ} (hr : 0 < r) (hz : z ≠ 0) :
    (∫ y in (0 : ℝ)..r, risAdditionalPower S r z y) =
      (1 / r ^ 3) * unitLinePower S (z / r) := by
  have hScale :
      (fun y ↦ risAdditionalPower S r z y) =
        fun y ↦ (1 / r ^ 4) * normalizedExactPower S (z / r) (y / r) :=
    funext fun y ↦ risAdditionalPower_scaling_aux S hr.ne' hz y
  rw [hScale, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ hr.ne', smul_eq_mul, zero_div, div_self hr.ne',
    ← unitLinePower_def]
  have hrNe : r ≠ 0 := hr.ne'
  field_simp

/-! ### 4. Piecewise Linear Corridor Integral Approximation -/

/-- Closed-form piecewise linear approximation for the expected additional received power in a
1D Poisson corridor deployment in the subcritical regime `0 < q < 1 / 2`. -/
noncomputable def proposition1Formula (S ρ r q : ℝ) : ℝ :=
  (S * ρ / r ^ 3) *
    (((2 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) / (2 * q ^ 2 * (1 + q ^ 2)) +
      ((16 * q ^ 4 + 24 * q ^ 2 + 1) * Real.sqrt (1 - 4 * q ^ 2)) /
        (2 * q ^ 2 * (1 + 4 * q ^ 2) ^ 2))

/-- Definitional unfolding of `proposition1Formula`. -/
theorem proposition1Formula_def (S ρ r q : ℝ) :
    proposition1Formula S ρ r q =
      (S * ρ / r ^ 3) *
        (((2 + q ^ 2) * (1 - Real.sqrt (1 - 4 * q ^ 2))) / (2 * q ^ 2 * (1 + q ^ 2)) +
          ((16 * q ^ 4 + 24 * q ^ 2 + 1) * Real.sqrt (1 - 4 * q ^ 2)) /
            (2 * q ^ 2 * (1 + 4 * q ^ 2) ^ 2)) :=
  by rw [proposition1Formula]

@[simp, grind =]
theorem proposition1Formula_zero_left (ρ r q : ℝ) :
    proposition1Formula 0 ρ r q = 0 := by
  simp [proposition1Formula_def]

private lemma integral_affine (A B a b : ℝ) :
    (∫ p in a..b, (A * p + B)) = (b - a) * (A * (a + b) / 2 + B) := by
  have hDeriv : ∀ p ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ A * x ^ 2 / 2 + B * x) (A * p + B) p := by
    intro p _
    exact (((hasDerivAt_pow 2 p).const_mul A).div_const 2 |>.fun_add
      ((hasDerivAt_id p).const_mul B)).congr_deriv (by norm_num; ring)
  have hInt : IntervalIntegrable (fun p : ℝ ↦ A * p + B) volume a b :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  ring

/-- Exact closed-form integral of the symmetric piecewise linear approximation
`piecewiseApproxPower S q` over `[0, 1]` in the subcritical regime `0 < q < 1 / 2`. -/
theorem proposition1_unit_integral (S : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∫ p in (0 : ℝ)..1, piecewiseApproxPower S q p = proposition1Formula S 1 1 q := by
  have hCont := continuous_piecewiseApproxPower S hq0 hq1
  have hSplit1 :
      (∫ p in (0 : ℝ)..1, piecewiseApproxPower S q p) =
        (∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower S q p) +
          (∫ p in (1 / 2 : ℝ)..1, piecewiseApproxPower S q p) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hCont.intervalIntegrable 0 (1 / 2)) (hCont.intervalIntegrable (1 / 2) 1)).symm
  have hSymmInt :
      (∫ p in (1 / 2 : ℝ)..1, piecewiseApproxPower S q p) =
        ∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower S q p := by
    have hEq :
        (∫ p in (1 / 2 : ℝ)..1, piecewiseApproxPower S q p) =
          ∫ p in (1 / 2 : ℝ)..1, piecewiseApproxPower S q (1 - p) :=
      intervalIntegral.integral_congr fun p _ ↦ (piecewiseApproxPower_symm S q p).symm
    rw [hEq, intervalIntegral.integral_comp_sub_left (fun p ↦ piecewiseApproxPower S q p) 1]
    norm_num
  have hSplit2 :
      (∫ p in (0 : ℝ)..(1 / 2), piecewiseApproxPower S q p) =
        (∫ p in (0 : ℝ)..(leftPeakPos q), piecewiseApproxPower S q p) +
          (∫ p in (leftPeakPos q)..(1 / 2), piecewiseApproxPower S q p) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hCont.intervalIntegrable 0 (leftPeakPos q))
      (hCont.intervalIntegrable (leftPeakPos q) (1 / 2))).symm
  have hL0 : 0 ≤ leftPeakPos q := leftPeakPos_nonneg q
  have hLH : leftPeakPos q ≤ 1 / 2 := (leftPeakPos_lt_half hq0 hq1).le
  set s : ℝ := Real.sqrt (1 - 4 * q ^ 2)
  have hsPos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsLt : s < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [sq_pos_of_pos hq0]
  have hsSq : s ^ 2 = 1 - 4 * q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hqNe : q ≠ 0 := hq0.ne'
  have hsNe : s ≠ 0 := hsPos.ne'
  have h1sNe : 1 - s ≠ 0 := by linarith
  have h1qNe : 1 + q ^ 2 ≠ 0 := by positivity
  have h4qNe : 1 + 4 * q ^ 2 ≠ 0 := by positivity
  let A₁ : ℝ := 2 * S / ((1 + q ^ 2) * (1 - s))
  let B₁ : ℝ := S / (q ^ 2 * (q ^ 2 + 1))
  have hInt1 :
      (∫ p in (0 : ℝ)..(leftPeakPos q), piecewiseApproxPower S q p) =
        (leftPeakPos q - 0) * (A₁ * (0 + leftPeakPos q) / 2 + B₁) := by
    rw [← integral_affine A₁ B₁ 0 (leftPeakPos q)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le hL0, Set.mem_Icc] at hp
    rw [piecewiseApproxPower_of_le_leftPeak S q hp.2]
    dsimp only [A₁, B₁, s]
    ring
  let A₂ : ℝ := -2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) /
    (q ^ 2 * s * (4 * q ^ 2 + 1) ^ 2)
  let B₂ : ℝ := S * (16 * q ^ 4 - 8 * q ^ 2 + 1) /
    (q ^ 2 * s * (4 * q ^ 2 + 1) ^ 2) + 16 * S / (4 * q ^ 2 + 1) ^ 2
  have hInt2 :
      (∫ p in (leftPeakPos q)..(1 / 2), piecewiseApproxPower S q p) =
        (1 / 2 - leftPeakPos q) * (A₂ * (leftPeakPos q + 1 / 2) / 2 + B₂) := by
    rw [← integral_affine A₂ B₂ (leftPeakPos q) (1 / 2)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le hLH, Set.mem_Icc] at hp
    rcases eq_or_lt_of_le hp.1 with rfl | hpLt
    · rw [piecewiseApproxPower_eq_leftPeak S hq0 hq1, leftPeakPos_def]
      dsimp only [A₂, B₂]
      have hsDef : Real.sqrt (1 - 4 * q ^ 2) = s := rfl
      rw [hsDef]
      change S / q ^ 2 = _
      field_simp
      nlinarith [hsSq]
    · rw [piecewiseApproxPower_of_leftPeak_lt_le_half S q hpLt hp.2]
      dsimp only [A₂, B₂, s]
      ring
  rw [hSplit1, hSymmInt, ← two_mul, hSplit2, hInt1, hInt2, leftPeakPos_def, proposition1Formula_def]
  dsimp only [A₁, B₁, A₂, B₂]
  change 2 * (((1 - s) / 2 - 0) * (2 * S / ((1 + q ^ 2) * (1 - s)) * (0 + (1 - s) / 2) / 2 +
        S / (q ^ 2 * (q ^ 2 + 1))) +
      (1 / 2 - (1 - s) / 2) *
        ((-2 * S * (16 * q ^ 4 - 8 * q ^ 2 + 1) / (q ^ 2 * s * (4 * q ^ 2 + 1) ^ 2)) *
          ((1 - s) / 2 + 1 / 2) / 2 +
          (S * (16 * q ^ 4 - 8 * q ^ 2 + 1) / (q ^ 2 * s * (4 * q ^ 2 + 1) ^ 2) +
            16 * S / (4 * q ^ 2 + 1) ^ 2))) =
    (S * 1 / 1 ^ 3) * (((2 + q ^ 2) * (1 - s)) / (2 * q ^ 2 * (1 + q ^ 2)) +
      ((16 * q ^ 4 + 24 * q ^ 2 + 1) * s) / (2 * q ^ 2 * (1 + 4 * q ^ 2) ^ 2))
  field_simp
  nlinarith [hsSq]

/-- Scaled corridor integral of the piecewise linear approximation over `y ∈ [0, r]`. -/
theorem proposition1_corridor_integral (S ρ : ℝ) {r q : ℝ}
    (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ρ * (∫ y in (0 : ℝ)..r, (1 / r ^ 4) * piecewiseApproxPower S q (y / r)) =
      proposition1Formula S ρ r q := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hr.ne',
    smul_eq_mul, zero_div, div_self hr.ne', proposition1_unit_integral S hq0 hq1,
    proposition1Formula_def, proposition1Formula_def]
  have hrNe : r ≠ 0 := hr.ne'
  field_simp

/-- Campbell expectation equality for the piecewise linear corridor kernel under a 1D Poisson
random measure `N` of intensity `ρ ≥ 0`. -/
theorem proposition1_poisson_corridor_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal ρ) • MeasureTheory.volume))
    (S : ℝ) {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∫ ω, (∫ y in Set.Icc 0 r, (1 / r ^ 4) * piecewiseApproxPower S q (y / r) ∂N ω) ∂P =
      proposition1Formula S ρ r q := by
  have hCont : Continuous (fun y : ℝ ↦ (1 / r ^ 4) * piecewiseApproxPower S q (y / r)) :=
    continuous_const.mul ((continuous_piecewiseApproxPower S hq0 hq1).comp
      (continuous_id.div_const r))
  exact (ProbabilityTheory.campbell_Icc_isPoissonRandomMeasure hρ hp hr.le
    hCont.continuousOn).2.trans (proposition1_corridor_integral S ρ hr hq0 hq1)

/-- Quantitative integral error bound between the exact corridor power
`theorem1Formula S ρ r (q * r)` and its piecewise linear approximation
`proposition1Formula S ρ r q` for `0 ≤ S`, `0 ≤ ρ`, `0 < r`, and `0 < q < 1 / 2`. -/
theorem abs_theorem1_sub_proposition1_le {S ρ r q : ℝ}
    (hS : 0 ≤ S) (hρ : 0 ≤ ρ) (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    |theorem1Formula S ρ r (q * r) - proposition1Formula S ρ r q| ≤
      (ρ / r ^ 3) * max (S / (q ^ 2 + 1)) (S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2) := by
  have hExact :
      theorem1Formula S ρ r (q * r) =
        (ρ / r ^ 3) * ∫ p in (0 : ℝ)..1, normalizedExactPower S q p := by
    rw [← theorem1_closedForm_integral S ρ hr (mul_pos hq0 hr),
      intervalIntegral_risAdditionalPower_eq_unitLinePower S hr (mul_pos hq0 hr).ne',
      mul_div_cancel_right₀ q hr.ne', unitLinePower_def]
    ring
  have hApprox :
      proposition1Formula S ρ r q =
        (ρ / r ^ 3) * ∫ p in (0 : ℝ)..1, piecewiseApproxPower S q p := by
    rw [proposition1_unit_integral S hq0 hq1, proposition1Formula_def, proposition1Formula_def]
    have hrNe : r ≠ 0 := hr.ne'
    field_simp
  rw [hExact, hApprox, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg hρ (pow_nonneg hr.le 3))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hρ (pow_nonneg hr.le 3))
  have hIntExact : IntervalIntegrable (fun p ↦ normalizedExactPower S q p) volume 0 1 :=
    (continuous_normalizedExactPower_of_ne_zero S hq0.ne').intervalIntegrable 0 1
  have hIntApprox : IntervalIntegrable (fun p ↦ piecewiseApproxPower S q p) volume 0 1 :=
    (continuous_piecewiseApproxPower S hq0 hq1).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hIntExact hIntApprox]
  let M : ℝ := max (S / (q ^ 2 + 1)) (S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2)
  have hMono :
      (∫ p in (0 : ℝ)..1, |normalizedExactPower S q p - piecewiseApproxPower S q p|) ≤ M := by
    have hM := intervalIntegral.integral_mono_on zero_le_one
      (hIntExact.sub hIntApprox).abs intervalIntegrable_const fun p hp ↦
      abs_normalizedExactPower_sub_piecewiseApproxPower_le_on_Icc_max hS hq0 hq1 hp
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hM
    exact hM
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hMono

/-- Quantitative $L^1$ error bound between the 1D Poisson corridor expected RIS power
`corridorExpectedRisPower P N S r (q * r)` and its piecewise linear approximation
`proposition1Formula S ρ r q` for `0 ≤ S`, `0 ≤ ρ`, `0 < r`, and `0 < q < 1 / 2`. -/
theorem abs_corridorExpectedRisPower_sub_proposition1_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : Ω → MeasureTheory.Measure ℝ} {S ρ r q : ℝ}
    (hS : 0 ≤ S) (hρ : 0 ≤ ρ)
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal ρ) • MeasureTheory.volume))
    (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    |corridorExpectedRisPower P N S r (q * r) - proposition1Formula S ρ r q| ≤
      (ρ / r ^ 3) * max (S / (q ^ 2 + 1)) (S / q ^ 2 - 16 * S / (4 * q ^ 2 + 1) ^ 2) := by
  rw [theorem1_poisson_corridor_power hρ hp S hr (mul_pos hq0 hr)]
  exact abs_theorem1_sub_proposition1_le hS hρ hr hq0 hq1

private lemma isPoissonRandomMeasure_volume_one :
    TauCeti.Probability.IsPoissonRandomMeasure
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id
      ((ENNReal.ofReal 1) • (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  simpa using MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- Non-vacuous witness instantiating `proposition1_poisson_corridor_approx`,
`abs_corridorExpectedRisPower_sub_proposition1_le`, and strict positivity of
`proposition1Formula` on the canonical 1D Poisson random measure
`(MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw` with
`ρ = 1`, `S = 1`, `r = 1`, and `q = 1 / 4`. -/
theorem proposition1_poisson_corridor_approx_witness :
    (∫ ω, (∫ y in Set.Icc 0 1, (1 / (1 : ℝ) ^ 4) * piecewiseApproxPower 1 (1 / 4) (y / 1) ∂ω)
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw) =
      proposition1Formula 1 1 1 (1 / 4) ∧
    |corridorExpectedRisPower
          (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id 1 1 (1 / 4) -
        proposition1Formula 1 1 1 (1 / 4)| ≤
      (1 / 1 ^ 3) *
        max (1 / ((1 / 4) ^ 2 + 1)) (1 / (1 / 4) ^ 2 - 16 * 1 / (4 * (1 / 4) ^ 2 + 1) ^ 2) ∧
    0 < proposition1Formula 1 1 1 (1 / 4) := by
  have hp := isPoissonRandomMeasure_volume_one
  have hApprox :
      (∫ ω, (∫ y in Set.Icc 0 1, (1 / (1 : ℝ) ^ 4) * piecewiseApproxPower 1 (1 / 4) (y / 1) ∂ω)
          ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw) =
        proposition1Formula 1 1 1 (1 / 4) :=
    proposition1_poisson_corridor_approx zero_le_one hp 1 zero_lt_one
      (by norm_num) (by norm_num)
  have hBound :
      |corridorExpectedRisPower
            (MeasureTheory.volume : MeasureTheory.Measure ℝ).poissonLaw id 1 1 (1 / 4) -
          proposition1Formula 1 1 1 (1 / 4)| ≤
        (1 / 1 ^ 3) *
          max (1 / ((1 / 4) ^ 2 + 1))
            (1 / (1 / 4) ^ 2 - 16 * 1 / (4 * (1 / 4) ^ 2 + 1) ^ 2) := by
    simpa only [mul_one] using
      abs_corridorExpectedRisPower_sub_proposition1_le zero_le_one zero_le_one hp zero_lt_one
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hsPos : 0 < Real.sqrt (1 - 4 * (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsLt : Real.sqrt (1 - 4 * (1 / 4 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h1sPos : 0 < 1 - Real.sqrt (1 - 4 * (1 / 4 : ℝ) ^ 2) := sub_pos.mpr hsLt
  have hPos : 0 < proposition1Formula 1 1 1 (1 / 4) := by
    rw [proposition1Formula_def]
    positivity
  exact ⟨hApprox, hBound, hPos⟩

end Papers.arxiv_2105_07383
