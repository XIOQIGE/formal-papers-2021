module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.HalfLineSOS
public import Papers.arxiv_2107_12593.ChanceConstrained
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Kinship Functions, Risk Integrals, and Optimal Polynomial Kinship Optimization

This module formalizes the kinship-function bounding theory and optimal polynomial kinship
optimization from Section 3 (`proposed_method.tex`) of He and Zhang (*PoBO*, `arXiv:2107.12593v2`):

1. **Kinship functions**: `IsKinshipFunction` (`def:kinship`), basic monotonicity and normalization
   API, and the indicator limit `indLimitKinship` achieving the pointwise minimum on `[-1, ∞)`.
2. **Risk integral and chance-constraint bounding**: `riskIntegral` (`eq:risk_integral`),
   `setIntegral_gt_zero_le_riskIntegral` (`eq:risk_integral_ineq`),
   `measureReal_gt_zero_le_riskIntegral` (`theorem:property`), sufficiency for chance constraints
   `isChanceConstrainedFeasible_of_riskIntegral_le` under `-1 ≤ y i x ξ - u i`, and a continuous
   uniform counterexample `exists_riskIntegral_le_not_chanceConstrained_of_unbounded` when the
   lower bound `-1` is omitted.
3. **Optimal polynomial kinship functions**: `IsPolyKinship` (`eq:poly_kinship`), soundness
   `IsPolyKinship.isKinshipFunction`, equivalence with `Optimization.SumOfSquares.halfLineSOSCone`,
   closed-form objective `polyKinshipObj_eq_sum`, attainment `exists_isOptimalPolyKinship`,
   asymptotic convergence `tendsto_polyKinshipObj_of_isOptimalPolyKinship` as `ρ → ∞`, and
   strict improvement of nonconvex polynomial kinship functions over **all** convex kinship
   polynomials of the same order (`quarter_le_polyKinshipObj_of_convexOn_degree_three` and
   `exists_isPolyKinship_three_strict_lt_all_convexOn`).

## Main declarations

- `Papers.arxiv_2107_12593.IsKinshipFunction`, `Papers.arxiv_2107_12593.indLimitKinship`,
  `Papers.arxiv_2107_12593.isKinshipFunction_indLimitKinship`,
  `Papers.arxiv_2107_12593.IsOptimalKinshipFunction`,
  `Papers.arxiv_2107_12593.isOptimalKinshipFunction_indLimitKinship`.
- `Papers.arxiv_2107_12593.riskIntegral`,
  `Papers.arxiv_2107_12593.setIntegral_gt_zero_le_riskIntegral`,
  `Papers.arxiv_2107_12593.measureReal_gt_zero_le_riskIntegral`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_riskIntegral_le`,
  `Papers.arxiv_2107_12593.exists_riskIntegral_le_not_chanceConstrained_of_unbounded`.
- `Papers.arxiv_2107_12593.IsPolyKinship`, `Papers.arxiv_2107_12593.polyKinshipObj`,
  `Papers.arxiv_2107_12593.polyKinshipObj_eq_sum`,
  `Papers.arxiv_2107_12593.tendsto_polyKinshipObj_X_add_one_pow`,
  `Papers.arxiv_2107_12593.tendsto_polyKinshipObj_of_isOptimalPolyKinship`,
  `Papers.arxiv_2107_12593.IsOptimalPolyKinship`,
  `Papers.arxiv_2107_12593.IsOptimalPolyKinship.polyKinshipObj_le_of_isKinshipFunction`,
  `Papers.arxiv_2107_12593.exists_isOptimalPolyKinship`,
  `Papers.arxiv_2107_12593.quarter_le_polyKinshipObj_of_convexOn_degree_three`,
  `Papers.arxiv_2107_12593.exists_isPolyKinship_three_strict_lt_all_convexOn`,
  `Papers.arxiv_2107_12593.exists_isPolyKinship_four_not_convexOn_strict_lt_pow`.

## Source correspondence

- `proposed_method.tex`: Definition 1 (`IsKinshipFunction`), Theorem 1 / Eqs. (5)–(6)
  (`riskIntegral`, `measureReal_gt_zero_le_riskIntegral`), Eq. (7) (`IsOptimalKinshipFunction`,
  `isOptimalKinshipFunction_indLimitKinship`), Eq. (8) (`IsPolyKinship`, `polyKinshipObj`,
  `IsOptimalPolyKinship`, `IsOptimalPolyKinship.polyKinshipObj_le_of_isKinshipFunction`,
  `exists_isOptimalPolyKinship`), Section 3.2 (`quarter_le_polyKinshipObj_of_convexOn_degree_three`,
  `exists_isPolyKinship_three_strict_lt_all_convexOn`), Eq. (9) (lines 83–86; see `README.md`
  `## Formalization Notes` regarding `-1 ≤ y_i(x, ξ) - u_i`), and asymptotic convergence
  (`tendsto_polyKinshipObj_X_add_one_pow`, `tendsto_polyKinshipObj_of_isOptimalPolyKinship`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2107_12593

/-! ### Kinship functions -/

section KinshipFunction

/-- A real function `κ : ℝ → ℝ` is a kinship function when `κ 0 = 1`, `0 ≤ κ z` for all
`z ≥ -1`, and `κ` is monotone nondecreasing on `Set.Ici (-1 : ℝ)`. -/
def IsKinshipFunction (κ : ℝ → ℝ) : Prop :=
  κ 0 = 1 ∧ (∀ z ≥ (-1 : ℝ), 0 ≤ κ z) ∧ MonotoneOn κ (Set.Ici (-1 : ℝ))

/-- Definitional formula for `IsKinshipFunction`. -/
theorem isKinshipFunction_def (κ : ℝ → ℝ) :
    IsKinshipFunction κ ↔
      κ 0 = 1 ∧ (∀ z ≥ (-1 : ℝ), 0 ≤ κ z) ∧ MonotoneOn κ (Set.Ici (-1 : ℝ)) := Iff.rfl

/-- Characterization of `IsKinshipFunction`. -/
@[simp, grind =] theorem isKinshipFunction_iff {κ : ℝ → ℝ} :
    IsKinshipFunction κ ↔
      κ 0 = 1 ∧ (∀ z ≥ (-1 : ℝ), 0 ≤ κ z) ∧ MonotoneOn κ (Set.Ici (-1 : ℝ)) := Iff.rfl

/-- Normalization at `0` of a kinship function. -/
theorem IsKinshipFunction.map_zero {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) : κ 0 = 1 := hκ.1

/-- Nonnegativity of a kinship function on `[-1, ∞)`. -/
theorem IsKinshipFunction.nonneg {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {z : ℝ}
    (hz : -1 ≤ z) : 0 ≤ κ z := hκ.2.1 z hz

/-- Monotonicity of a kinship function on `Set.Ici (-1)`. -/
theorem IsKinshipFunction.monotoneOn {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) :
    MonotoneOn κ (Set.Ici (-1 : ℝ)) := hκ.2.2

/-- Pointwise monotonicity of a kinship function on `[-1, ∞)`. -/
theorem IsKinshipFunction.mono {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {z₁ z₂ : ℝ}
    (hz₁ : -1 ≤ z₁) (h₁₂ : z₁ ≤ z₂) : κ z₁ ≤ κ z₂ :=
  hκ.monotoneOn hz₁ (hz₁.trans h₁₂) h₁₂

/-- Lower bound `1 ≤ κ z` for `0 ≤ z`. -/
theorem IsKinshipFunction.one_le_of_nonneg {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {z : ℝ}
    (hz : 0 ≤ z) : 1 ≤ κ z := by
  simpa only [hκ.map_zero] using hκ.mono (by norm_num : (-1 : ℝ) ≤ 0) hz

/-- Upper bound `κ z ≤ 1` for `-1 ≤ z ≤ 0`. -/
theorem IsKinshipFunction.le_one_of_le_zero {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {z : ℝ}
    (hz1 : -1 ≤ z) (hz2 : z ≤ 0) : κ z ≤ 1 := by
  simpa only [hκ.map_zero] using hκ.mono hz1 hz2

/-- The indicator limit kinship function `1_{[0, ∞)}`, returning `1` when `0 ≤ z` and `0`
otherwise. -/
noncomputable def indLimitKinship (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

/-- Definitional formula for `indLimitKinship`. -/
theorem indLimitKinship_def (z : ℝ) :
    indLimitKinship z = if 0 ≤ z then 1 else 0 := rfl

/-- Evaluation of `indLimitKinship` for `0 ≤ z`. -/
@[simp] theorem indLimitKinship_of_nonneg {z : ℝ} (hz : 0 ≤ z) : indLimitKinship z = 1 := by
  simp [indLimitKinship_def, hz]

/-- Evaluation of `indLimitKinship` for `z < 0`. -/
@[simp] theorem indLimitKinship_of_neg {z : ℝ} (hz : z < 0) : indLimitKinship z = 0 := by
  simp [indLimitKinship_def, not_le.mpr hz]

/-- `indLimitKinship` is a kinship function. -/
theorem isKinshipFunction_indLimitKinship : IsKinshipFunction indLimitKinship := by
  refine ⟨by simp, fun z _ ↦ ?_, fun z₁ _ z₂ _ h₁₂ ↦ ?_⟩
  · rcases le_or_gt 0 z with hz | hz <;> simp [hz]
  · rcases le_or_gt 0 z₁ with h1 | h1 <;> rcases le_or_gt 0 z₂ with h2 | h2
    · simp [h1, h2]
    · exact absurd (h1.trans h₁₂) (not_le.mpr h2)
    · simp [h1, h2]
    · simp [h1, h2]

/-- `indLimitKinship` is the pointwise minimum among all kinship functions on `[-1, ∞)`. -/
theorem indLimitKinship_le_of_isKinshipFunction {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {z : ℝ}
    (hz : -1 ≤ z) : indLimitKinship z ≤ κ z := by
  by_cases h0 : 0 ≤ z
  · rw [indLimitKinship_of_nonneg h0]; exact hκ.one_le_of_nonneg h0
  · rw [indLimitKinship_of_neg (not_le.mp h0)]; exact hκ.nonneg hz

/-- The interval integral of `indLimitKinship` over `[-1, 0]` vanishes. -/
theorem integral_indLimitKinship_eq_zero : ∫ z in (-1 : ℝ)..0, indLimitKinship z = 0 := by
  have heq : Set.EqOn indLimitKinship (fun _ ↦ (0 : ℝ)) (Set.uIoo (-1 : ℝ) 0) := by
    intro z hz
    have hlt : z < 0 := by rw [Set.uIoo_of_le (by norm_num)] at hz; exact hz.2
    exact indLimitKinship_of_neg hlt
  rw [intervalIntegral.integral_congr_uIoo heq]
  simp

/-- An optimal kinship function minimizes the interval integral `∫ z in (-1 : ℝ)..0, κ z` over
all kinship functions (`proposed_method.tex`, lines 66–68). -/
def IsOptimalKinshipFunction (κ : ℝ → ℝ) : Prop :=
  IsKinshipFunction κ ∧ ∀ κ' : ℝ → ℝ, IsKinshipFunction κ' →
    ∫ z in (-1 : ℝ)..0, κ z ≤ ∫ z in (-1 : ℝ)..0, κ' z

/-- Definitional formula for `IsOptimalKinshipFunction`. -/
theorem isOptimalKinshipFunction_def (κ : ℝ → ℝ) :
    IsOptimalKinshipFunction κ ↔
      IsKinshipFunction κ ∧ ∀ κ' : ℝ → ℝ, IsKinshipFunction κ' →
        ∫ z in (-1 : ℝ)..0, κ z ≤ ∫ z in (-1 : ℝ)..0, κ' z := Iff.rfl

/-- Characterization of `IsOptimalKinshipFunction`. -/
@[simp, grind =] theorem isOptimalKinshipFunction_iff {κ : ℝ → ℝ} :
    IsOptimalKinshipFunction κ ↔
      IsKinshipFunction κ ∧ ∀ κ' : ℝ → ℝ, IsKinshipFunction κ' →
        ∫ z in (-1 : ℝ)..0, κ z ≤ ∫ z in (-1 : ℝ)..0, κ' z := Iff.rfl

/-- The indicator limit kinship function `indLimitKinship` is globally optimal over the class of
all kinship functions, attaining the minimum integral `0` on `[-1, 0]`. -/
theorem isOptimalKinshipFunction_indLimitKinship :
    IsOptimalKinshipFunction indLimitKinship := by
  refine ⟨isKinshipFunction_indLimitKinship, fun κ' hκ' ↦ ?_⟩
  rw [integral_indLimitKinship_eq_zero]
  exact intervalIntegral.integral_nonneg (by norm_num) fun z hz ↦ hκ'.nonneg hz.1

end KinshipFunction

/-! ### Risk integral and chance-constraint bounding -/

section RiskIntegral

/-- The risk integral `V_κ(x) = ∫ ξ, κ (g x ξ) ∂μ` with respect to probability measure `μ`. -/
noncomputable def riskIntegral {X Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (κ : ℝ → ℝ) (g : X → Ξ → ℝ) (x : X) : ℝ :=
  ∫ ξ, κ (g x ξ) ∂μ

/-- Definitional formula for `riskIntegral`. -/
theorem riskIntegral_def {X Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (κ : ℝ → ℝ) (g : X → Ξ → ℝ) (x : X) :
    riskIntegral μ κ g x = ∫ ξ, κ (g x ξ) ∂μ := rfl

/-- Nonnegativity of `riskIntegral` when `κ` is a kinship function and `g x ξ ≥ -1` a.e. -/
theorem riskIntegral_nonneg {X Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {g : X → Ξ → ℝ} {x : X}
    (hg_lb : ∀ᵐ ξ ∂μ, -1 ≤ g x ξ) :
    0 ≤ riskIntegral μ κ g x := by
  rw [riskIntegral_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg_lb] with ξ hξ
  exact hκ.nonneg hξ

/-- Monotonicity of the integral onto the failure region `{ξ | 0 < g x ξ}`. -/
theorem setIntegral_gt_zero_le_riskIntegral {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ) {g : X → Ξ → ℝ} {x : X}
    (hg_lb : ∀ᵐ ξ ∂μ, -1 ≤ g x ξ)
    (hκg_int : Integrable (fun ξ ↦ κ (g x ξ)) μ) :
    ∫ ξ in {ξ | 0 < g x ξ}, κ (g x ξ) ∂μ ≤ riskIntegral μ κ g x := by
  rw [riskIntegral_def]
  refine integral_mono_measure Measure.restrict_le_self ?_ hκg_int
  filter_upwards [hg_lb] with ξ hξ
  exact hκ.nonneg hξ

/-- Lower bound on the risk integral restricted to `{ξ | 0 < g x ξ}` by `μ.real {ξ | 0 < g x ξ}`.
-/
theorem measureReal_gt_zero_le_setIntegral {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    {g : X → Ξ → ℝ} {x : X} (hs : MeasurableSet {ξ : Ξ | 0 < g x ξ})
    (hκg_int : Integrable (fun ξ ↦ κ (g x ξ)) μ) :
    μ.real {ξ | 0 < g x ξ} ≤ ∫ ξ in {ξ | 0 < g x ξ}, κ (g x ξ) ∂μ := by
  have h1 : IntegrableOn (fun _ : Ξ ↦ (1 : ℝ)) {ξ | 0 < g x ξ} μ :=
    integrableOn_const (hs := measure_ne_top μ _)
  have hle : ∀ᵐ ξ ∂(μ.restrict {ξ | 0 < g x ξ}), (1 : ℝ) ≤ κ (g x ξ) := by
    filter_upwards [ae_restrict_mem hs] with ξ hξ
    exact hκ.one_le_of_nonneg (le_of_lt hξ)
  calc μ.real {ξ | 0 < g x ξ}
      = ∫ _ in {ξ | 0 < g x ξ}, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ξ in {ξ | 0 < g x ξ}, κ (g x ξ) ∂μ :=
        integral_mono_ae h1 hκg_int.integrableOn hle

/-- Almost-everywhere version of the risk-integral failure-probability bound:
`μ.real {ξ | 0 < g x ξ} ≤ riskIntegral μ κ g x`. -/
theorem measureReal_gt_zero_le_riskIntegral_ae {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    {g : X → Ξ → ℝ} {x : X} (hs : MeasurableSet {ξ : Ξ | 0 < g x ξ})
    (hg_lb : ∀ᵐ ξ ∂μ, -1 ≤ g x ξ) (hκg_int : Integrable (fun ξ ↦ κ (g x ξ)) μ) :
    μ.real {ξ | 0 < g x ξ} ≤ riskIntegral μ κ g x :=
  (measureReal_gt_zero_le_setIntegral hκ hs hκg_int).trans
    (setIntegral_gt_zero_le_riskIntegral hκ hg_lb hκg_int)

/-- **Risk integral theorem**: for any kinship function `κ` and function `g x` bounded below by
`-1` with measurable failure event `{ξ | 0 < g x ξ}` and integrable `κ ∘ g x`, the failure
probability `μ.real {ξ | 0 < g x ξ}` is bounded above by `riskIntegral μ κ g x`. -/
theorem measureReal_gt_zero_le_riskIntegral {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    {g : X → Ξ → ℝ} {x : X} (hs : MeasurableSet {ξ : Ξ | 0 < g x ξ})
    (hg_lb : ∀ ξ, -1 ≤ g x ξ) (hκg_int : Integrable (fun ξ ↦ κ (g x ξ)) μ) :
    μ.real {ξ | 0 < g x ξ} ≤ riskIntegral μ κ g x :=
  measureReal_gt_zero_le_riskIntegral_ae hκ hs (Filter.Eventually.of_forall hg_lb) hκg_int

/-- Measurable-function specialization of `measureReal_gt_zero_le_riskIntegral`. -/
theorem measureReal_gt_zero_le_riskIntegral_of_measurable {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    {g : X → Ξ → ℝ} {x : X} (hg_meas : Measurable fun ξ ↦ g x ξ)
    (hg_lb : ∀ ξ, -1 ≤ g x ξ) (hκg_int : Integrable (fun ξ ↦ κ (g x ξ)) μ) :
    μ.real {ξ | 0 < g x ξ} ≤ riskIntegral μ κ g x :=
  measureReal_gt_zero_le_riskIntegral hκ (measurableSet_lt measurable_const hg_meas)
    hg_lb hκg_int

/-- **Kinship sufficiency for chance-constrained feasibility**: on any probability space, if
`x ∈ Xset` and for each `i` we have `-1 ≤ y i x ξ - u i`, measurable `{ξ | u i < y i x ξ}`,
integrable `κ (y i x ξ - u i)`, and `riskIntegral μ κ (fun x' ξ ↦ y i x' ξ - u i) x ≤ ε i`,
then `IsChanceConstrainedFeasible μ Xset y u ε x`. -/
theorem isChanceConstrainedFeasible_of_riskIntegral_le {X Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {n : ℕ} {Xset : Set X}
    {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} (hx : x ∈ Xset)
    {κ : ℝ → ℝ} (hκ : IsKinshipFunction κ)
    (hy_meas : ∀ i : Fin n, MeasurableSet {ξ : Ξ | u i < y i x ξ})
    (hy_lb : ∀ i : Fin n, ∀ ξ : Ξ, -1 ≤ y i x ξ - u i)
    (hy_int : ∀ i : Fin n, Integrable (fun ξ ↦ κ (y i x ξ - u i)) μ)
    (hrisk : ∀ i : Fin n, riskIntegral μ κ (fun x' ξ ↦ y i x' ξ - u i) x ≤ ε i) :
    IsChanceConstrainedFeasible μ Xset y u ε x := by
  refine ⟨hx, fun i ↦ ?_⟩
  have hev : {ξ : Ξ | 0 < y i x ξ - u i} = {ξ : Ξ | u i < y i x ξ} := by
    ext ξ; exact sub_pos
  have hbound : μ.real {ξ : Ξ | u i < y i x ξ} ≤ ε i := by
    rw [← hev]
    exact (measureReal_gt_zero_le_riskIntegral hκ (hev ▸ hy_meas i) (hy_lb i) (hy_int i)).trans
      (hrisk i)
  have hcompl : {ξ : Ξ | y i x ξ ≤ u i} = ({ξ : Ξ | u i < y i x ξ})ᶜ := by
    ext ξ; exact not_lt (a := u i) (b := y i x ξ) |>.symm
  rw [hcompl, measureReal_compl (hy_meas i), probReal_univ]
  linarith

end RiskIntegral

/-! ### Polynomial kinship functions and optimal kinship optimization -/

section PolyKinship

private lemma poly_eq_sum_range_of_natDegree_le {ρ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ) :
    p = ∑ i ∈ Finset.range (ρ + 1), C (p.coeff i) * X ^ i := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hp 1),
    ← p.as_sum_range_C_mul_X_pow]
  have hzero : ∑ i ∈ Finset.Ico (p.natDegree + 1) (ρ + 1), C (p.coeff i) * X ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (Finset.mem_Ico.mp hi).1, map_zero, zero_mul]
  rw [hzero, add_zero]

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ z in a..b, (∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in a..b, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hc1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc2 : Continuous fun z ↦ ∑ j ∈ s, f j z :=
      continuous_sum s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- A polynomial `p : ℝ[X]` is an order-`ρ` polynomial kinship function when `p.natDegree ≤ ρ`,
`p.eval 0 = 1`, `p.eval (-1) = 0`, and `0 ≤ p.derivative.eval z` for all `z ≥ -1`. -/
def IsPolyKinship (ρ : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ ρ ∧ p.eval 0 = 1 ∧ p.eval (-1) = 0 ∧
    ∀ z ≥ (-1 : ℝ), 0 ≤ p.derivative.eval z

/-- Definitional formula for `IsPolyKinship`. -/
theorem isPolyKinship_def (ρ : ℕ) (p : ℝ[X]) :
    IsPolyKinship ρ p ↔
      p.natDegree ≤ ρ ∧ p.eval 0 = 1 ∧ p.eval (-1) = 0 ∧
        ∀ z ≥ (-1 : ℝ), 0 ≤ p.derivative.eval z := Iff.rfl

/-- Characterization of `IsPolyKinship`. -/
@[simp, grind =] theorem isPolyKinship_iff {ρ : ℕ} {p : ℝ[X]} :
    IsPolyKinship ρ p ↔
      p.natDegree ≤ ρ ∧ p.eval 0 = 1 ∧ p.eval (-1) = 0 ∧
        ∀ z ≥ (-1 : ℝ), 0 ≤ p.derivative.eval z := Iff.rfl

/-- Degree bound for `IsPolyKinship`. -/
theorem IsPolyKinship.natDegree_le {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    p.natDegree ≤ ρ := hp.1

/-- Value at `0` for `IsPolyKinship`. -/
theorem IsPolyKinship.eval_zero {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    p.eval 0 = 1 := hp.2.1

/-- Value at `-1` for `IsPolyKinship`. -/
theorem IsPolyKinship.eval_neg_one {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    p.eval (-1) = 0 := hp.2.2.1

/-- Nonnegativity of `p.derivative` on `[-1, ∞)` for `IsPolyKinship`. -/
theorem IsPolyKinship.derivative_eval_nonneg {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p)
    {z : ℝ} (hz : -1 ≤ z) : 0 ≤ p.derivative.eval z := hp.2.2.2 z hz

/-- Degree monotonicity of `IsPolyKinship`. -/
theorem IsPolyKinship.mono {ρ₁ ρ₂ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ₁ p) (hρ : ρ₁ ≤ ρ₂) :
    IsPolyKinship ρ₂ p :=
  ⟨hp.1.trans hρ, hp.2.1, hp.2.2.1, hp.2.2.2⟩

/-- **Soundness of polynomial kinship functions**: every `IsPolyKinship ρ p` yields a valid
`IsKinshipFunction (fun z ↦ p.eval z)`. -/
theorem IsPolyKinship.isKinshipFunction {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    IsKinshipFunction (fun z ↦ p.eval z) := by
  have hmono : MonotoneOn (fun z ↦ p.eval z) (Set.Ici (-1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (-1 : ℝ)) p.continuous.continuousOn
      p.differentiable.differentiableOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(p.hasDerivAt x).deriv]
    exact hp.derivative_eval_nonneg (le_of_lt hx)
  refine ⟨hp.eval_zero, fun z hz ↦ ?_, hmono⟩
  simpa only [hp.eval_neg_one] using hmono (by norm_num : (-1 : ℝ) ∈ Set.Ici (-1)) hz hz

/-- Equivalence between `IsPolyKinship ρ p` and membership of `p.derivative` in the degree-`(ρ-1)`
half-line SOS cone on `[-1, ∞)`. -/
theorem isPolyKinship_iff_mem_halfLineSOSCone {ρ : ℕ} {p : ℝ[X]} :
    IsPolyKinship ρ p ↔
      p.natDegree ≤ ρ ∧ p.eval 0 = 1 ∧ p.eval (-1) = 0 ∧
        p.derivative ∈ Optimization.SumOfSquares.halfLineSOSCone (-1) (ρ - 1) := by
  rw [isPolyKinship_iff, Optimization.SumOfSquares.mem_halfLineSOSCone_iff]
  constructor
  · rintro ⟨hdeg, h0, h1, hderiv⟩
    exact ⟨hdeg, h0, h1,
      (natDegree_derivative_le (p := p)).trans (Nat.sub_le_sub_right hdeg 1), hderiv⟩
  · rintro ⟨hdeg, h0, h1, _, hderiv⟩
    exact ⟨hdeg, h0, h1, hderiv⟩

/-- No degree-`0` polynomial kinship function exists. -/
theorem isPolyKinship_not_exists_zero : ¬ ∃ p : ℝ[X], IsPolyKinship 0 p := by
  rintro ⟨p, hp⟩
  rw [Polynomial.eq_C_of_natDegree_le_zero hp.natDegree_le] at hp
  have h0 := hp.eval_zero
  have h1 := hp.eval_neg_one
  simp only [eval_C] at h0 h1
  linarith

/-- Objective value `∫ z in (-1 : ℝ)..0, p.eval z` for polynomial kinship optimization. -/
noncomputable def polyKinshipObj (p : ℝ[X]) : ℝ := ∫ z in (-1 : ℝ)..0, p.eval z

/-- Definitional formula for `polyKinshipObj`. -/
theorem polyKinshipObj_def (p : ℝ[X]) :
    polyKinshipObj p = ∫ z in (-1 : ℝ)..0, p.eval z := rfl

/-- Nonnegativity of `polyKinshipObj` for any polynomial kinship function. -/
theorem polyKinshipObj_nonneg {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    0 ≤ polyKinshipObj p := by
  rw [polyKinshipObj_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun z hz ↦
    hp.isKinshipFunction.nonneg hz.1

/-- Upper bound `polyKinshipObj p ≤ 1` for any polynomial kinship function. -/
theorem polyKinshipObj_le_one {ρ : ℕ} {p : ℝ[X]} (hp : IsPolyKinship ρ p) :
    polyKinshipObj p ≤ 1 := by
  rw [polyKinshipObj_def]
  have hint1 : IntervalIntegrable (fun z ↦ p.eval z) volume (-1) 0 :=
    p.continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 0 :=
    continuous_const.intervalIntegrable _ _
  calc ∫ z in (-1 : ℝ)..0, p.eval z
      ≤ ∫ _ in (-1 : ℝ)..0, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun z hz ↦
          hp.isKinshipFunction.le_one_of_le_zero hz.1 hz.2
    _ = 1 := by simp

private lemma integral_X_pow_neg_one_zero (i : ℕ) :
    ∫ z in (-1 : ℝ)..0, z ^ i = (-1 : ℝ) ^ i / ((i : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero i), zero_sub, pow_succ', neg_mul, neg_neg, one_mul]

/-- Exact closed-form series expansion of `polyKinshipObj p` when `p.natDegree ≤ ρ`. -/
theorem polyKinshipObj_eq_sum {ρ : ℕ} {p : ℝ[X]} (hdeg : p.natDegree ≤ ρ) :
    polyKinshipObj p =
      ∑ i ∈ Finset.range (ρ + 1), ((-1 : ℝ) ^ i / ((i : ℝ) + 1)) * p.coeff i := by
  have heval : (fun z : ℝ ↦ p.eval z) =
      fun z : ℝ ↦ ∑ i ∈ Finset.range (ρ + 1), p.coeff i * z ^ i := by
    ext z
    conv_lhs => rw [poly_eq_sum_range_of_natDegree_le hdeg]
    change evalRingHom z _ = _
    simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  rw [polyKinshipObj_def, heval, intervalIntegral_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_X_pow_neg_one_zero, mul_comm]
  · intro i _
    exact continuous_const.mul (continuous_pow i)

/-- Closed-form series expansion of `polyKinshipObj p` up to `p.natDegree`. -/
theorem polyKinshipObj_eq_sum_natDegree (p : ℝ[X]) :
    polyKinshipObj p =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((-1 : ℝ) ^ i / ((i : ℝ) + 1)) * p.coeff i :=
  polyKinshipObj_eq_sum le_rfl

/-- An optimal degree-`ρ` polynomial kinship function minimizes `polyKinshipObj` among all
`IsPolyKinship ρ q`. -/
def IsOptimalPolyKinship (ρ : ℕ) (p : ℝ[X]) : Prop :=
  IsPolyKinship ρ p ∧ ∀ q : ℝ[X], IsPolyKinship ρ q → polyKinshipObj p ≤ polyKinshipObj q

/-- Definitional formula for `IsOptimalPolyKinship`. -/
theorem isOptimalPolyKinship_def (ρ : ℕ) (p : ℝ[X]) :
    IsOptimalPolyKinship ρ p ↔
      IsPolyKinship ρ p ∧ ∀ q : ℝ[X], IsPolyKinship ρ q → polyKinshipObj p ≤ polyKinshipObj q :=
  Iff.rfl

/-- Characterization of `IsOptimalPolyKinship`. -/
@[simp, grind =] theorem isOptimalPolyKinship_iff {ρ : ℕ} {p : ℝ[X]} :
    IsOptimalPolyKinship ρ p ↔
      IsPolyKinship ρ p ∧ ∀ q : ℝ[X], IsPolyKinship ρ q → polyKinshipObj p ≤ polyKinshipObj q :=
  Iff.rfl

/-- For every `ρ ≥ 1`, `(X + 1) ^ ρ` is an order-`ρ` polynomial kinship function. -/
theorem isPolyKinship_X_add_one_pow {ρ : ℕ} (hρ : 1 ≤ ρ) :
    IsPolyKinship ρ ((X + 1 : ℝ[X]) ^ ρ) := by
  have hne : ρ ≠ 0 := by omega
  refine ⟨?_, by simp, by simp [zero_pow hne], fun z hz ↦ ?_⟩
  · refine (natDegree_pow_le.trans ?_)
    have h1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by simp
    nlinarith
  · have h1 : derivative (X + 1 : ℝ[X]) = 1 := by simp
    rw [derivative_pow, h1, mul_one, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

/-- Exact objective value `1 / (ρ + 1)` for `(X + 1) ^ ρ`. -/
theorem polyKinshipObj_X_add_one_pow (ρ : ℕ) :
    polyKinshipObj ((X + 1 : ℝ[X]) ^ ρ) = 1 / ((ρ : ℝ) + 1) := by
  rw [polyKinshipObj_def]
  have hev : (fun z : ℝ ↦ ((X + 1 : ℝ[X]) ^ ρ).eval z) = fun z : ℝ ↦ (z + 1) ^ ρ := by
    ext z; simp
  rw [hev, intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ ρ) 1]
  simp only [neg_add_cancel, zero_add, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero ρ),
    sub_zero]

/-- As the polynomial order `ρ → ∞`, `polyKinshipObj ((X + 1)^ρ) = 1 / (ρ + 1)` converges to `0`
(`proposed_method.tex`, line 91). -/
theorem tendsto_polyKinshipObj_X_add_one_pow :
    Filter.Tendsto (fun ρ : ℕ ↦ polyKinshipObj ((X + 1 : ℝ[X]) ^ ρ))
      Filter.atTop (nhds 0) := by
  simp_rw [polyKinshipObj_X_add_one_pow]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The linear polynomial `X + 1` is an `IsPolyKinship ρ` polynomial for every `ρ ≥ 1`. -/
theorem isPolyKinship_X_add_one {ρ : ℕ} (hρ : 1 ≤ ρ) : IsPolyKinship ρ (X + 1) := by
  simpa only [pow_one] using (isPolyKinship_X_add_one_pow (ρ := 1) le_rfl).mono hρ

/-- Exact objective value `1 / 2` for `X + 1`. -/
theorem polyKinshipObj_X_add_one : polyKinshipObj (X + 1) = 1 / 2 := by
  rw [← pow_one (X + 1 : ℝ[X]), polyKinshipObj_X_add_one_pow]; norm_num

private lemma derivative_eval_nonneg_of_isKinshipFunction {q : ℝ[X]}
    (hq : IsKinshipFunction (fun z ↦ q.eval z)) {z : ℝ} (hz : -1 ≤ z) :
    0 ≤ q.derivative.eval z := by
  have hpos : ∀ n : ℕ, 0 ≤ q.derivative.eval (z + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp q.derivative.continuous.continuousAt
      (-q.derivative.eval (z + 1 / ((n : ℝ) + 1)) / 2) (by linarith)
    let a := z + 1 / ((n : ℝ) + 1)
    let b := a + δ / 2
    have hab : a < b := by dsimp [b]; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ q.eval t)
      (fun t ↦ q.derivative.eval t) hab q.continuous.continuousOn
      fun t _ ↦ q.hasDerivAt t
    have hc_dist : dist c a < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
      dsimp [b] at hc
      linarith [hc.2]
    have hc_close := hball hc_dist
    rw [Real.dist_eq, abs_lt] at hc_close
    have hc_neg : q.derivative.eval c < 0 := by linarith [hc_close.2]
    have hle : q.eval a ≤ q.eval b := hq.mono (by dsimp [a]; linarith) hab.le
    have hdiv_nn : 0 ≤ (q.eval b - q.eval a) / (b - a) :=
      div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hab).le
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ z + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds (z + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at htend
  exact ge_of_tendsto (q.derivative.continuous.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall hpos)

/-- Every `IsOptimalPolyKinship ρ p` (`ρ ≥ 1`) also minimizes `polyKinshipObj` over all
polynomials `q` of degree `≤ ρ` satisfying `IsKinshipFunction (fun z ↦ q.eval z)` (even without
imposing `q.eval (-1) = 0` a priori), showing that the boundary normalization `κ_ρ(-1) = 0` in
`eq:poly_kinship` does not change the minimum over `𝒦 ∩ ℝ_≤ρ[z]`. -/
theorem IsOptimalPolyKinship.polyKinshipObj_le_of_isKinshipFunction {ρ : ℕ} (hρ : 1 ≤ ρ)
    {p q : ℝ[X]} (hp : IsOptimalPolyKinship ρ p) (hq_deg : q.natDegree ≤ ρ)
    (hq : IsKinshipFunction (fun z ↦ q.eval z)) :
    polyKinshipObj p ≤ polyKinshipObj q := by
  let c : ℝ := q.eval (-1)
  have hc0 : 0 ≤ c := hq.nonneg le_rfl
  have hc1 : c ≤ 1 := hq.le_one_of_le_zero le_rfl (by norm_num)
  have hq_le1 : polyKinshipObj q ≤ 1 := by
    rw [polyKinshipObj_def]
    calc ∫ z in (-1 : ℝ)..0, q.eval z
        ≤ ∫ _ in (-1 : ℝ)..0, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (q.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            fun z hz ↦ hq.le_one_of_le_zero hz.1 hz.2
      _ = 1 := by simp
  rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
  · have hp_half : polyKinshipObj p ≤ 1 / 2 :=
      (hp.2 (X + 1) (isPolyKinship_X_add_one hρ)).trans_eq polyKinshipObj_X_add_one
    have h1_le_q : 1 ≤ polyKinshipObj q := by
      rw [polyKinshipObj_def]
      calc (1 : ℝ) = ∫ _ in (-1 : ℝ)..0, (1 : ℝ) := by simp
        _ ≤ ∫ z in (-1 : ℝ)..0, q.eval z :=
            intervalIntegral.integral_mono_on (by norm_num)
              (continuous_const.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
              fun z hz ↦ hc_eq ▸ hq.mono le_rfl hz.1
    linarith
  · have hpos : 0 < 1 - c := sub_pos.mpr hc_lt
    let r : ℝ[X] := C (1 / (1 - c)) * (q - C c)
    have hr_kin : IsPolyKinship ρ r := by
      refine ⟨?_, ?_, ?_, fun z hz ↦ ?_⟩
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hq_deg ?_))
        simp
      · simp only [r, eval_mul, eval_C, eval_sub, hq.map_zero]
        exact one_div_mul_cancel hpos.ne'
      · simp [r, c]
      · have hd : r.derivative = C (1 / (1 - c)) * q.derivative := by
          simp [r]
        rw [hd, eval_mul, eval_C]
        exact mul_nonneg (by positivity) (derivative_eval_nonneg_of_isKinshipFunction hq hz)
    have hr_obj : polyKinshipObj r = (1 / (1 - c)) * (polyKinshipObj q - c) := by
      rw [polyKinshipObj_def, polyKinshipObj_def]
      have hev : (fun z : ℝ ↦ r.eval z) = fun z ↦ (1 / (1 - c)) * (q.eval z - c) := by
        ext z; simp [r]
      rw [hev, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (q.continuous.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
      simp
    have hle_r : polyKinshipObj r ≤ polyKinshipObj q := by
      rw [hr_obj, one_div_mul_eq_div, div_le_iff₀ hpos]
      nlinarith
    exact (hp.2 r hr_kin).trans hle_r

/-- Uniqueness of the degree-`1` polynomial kinship function. -/
theorem eq_X_add_one_of_isPolyKinship_one {p : ℝ[X]} (hp : IsPolyKinship 1 p) :
    p = X + 1 := by
  have hp_eq : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    conv_lhs => rw [poly_eq_sum_range_of_natDegree_le hp.natDegree_le]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have h0 : p.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hp.eval_zero]
  have h1 : p.coeff 0 - p.coeff 1 = 0 := by
    have hev := hp.eval_neg_one
    conv_lhs at hev => rw [hp_eq]
    simpa [sub_eq_add_neg] using hev
  rw [hp_eq, h0, show p.coeff 1 = 1 by linarith, map_one, one_mul, add_comm]

/-- `X + 1` is the unique optimal degree-`1` polynomial kinship function. -/
theorem isOptimalPolyKinship_one : IsOptimalPolyKinship 1 (X + 1) :=
  ⟨isPolyKinship_X_add_one le_rfl, fun q hq ↦ by rw [eq_X_add_one_of_isPolyKinship_one hq]⟩

private noncomputable def polyOfCoeffs (ρ : ℕ) (c : Fin (ρ + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (ρ + 1), C (c i) * X ^ i.1

private lemma polyOfCoeffs_natDegree_le (ρ : ℕ) (c : Fin (ρ + 1) → ℝ) :
    (polyOfCoeffs ρ c).natDegree ≤ ρ := by
  refine (natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)⟩

private lemma polyOfCoeffs_coeff (ρ : ℕ) (c : Fin (ρ + 1) → ℝ) (i : Fin (ρ + 1)) :
    (polyOfCoeffs ρ c).coeff i.1 = c i := by
  rw [polyOfCoeffs, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    split_ifs with h
    · exact absurd h.symm (Fin.val_ne_of_ne hj)
    · rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma polyOfCoeffs_of_natDegree_le {ρ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ) :
    polyOfCoeffs ρ (fun i ↦ p.coeff i.1) = p := by
  rw [polyOfCoeffs, Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i) (ρ + 1)]
  exact (poly_eq_sum_range_of_natDegree_le hp).symm

private lemma continuous_polyOfCoeffs_eval (ρ : ℕ) (z : ℝ) :
    Continuous (fun c : Fin (ρ + 1) → ℝ ↦ (polyOfCoeffs ρ c).eval z) := by
  have heq : (fun c : Fin (ρ + 1) → ℝ ↦ (polyOfCoeffs ρ c).eval z) =
      fun c ↦ ∑ i : Fin (ρ + 1), c i * z ^ i.1 := by
    ext c
    change evalRingHom z (polyOfCoeffs ρ c) = _
    simp only [polyOfCoeffs, map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
  rw [heq]
  exact continuous_sum _ _ fun i _ ↦ (continuous_apply i).mul continuous_const

private lemma continuous_polyOfCoeffs_deriv_eval (ρ : ℕ) (z : ℝ) :
    Continuous (fun c : Fin (ρ + 1) → ℝ ↦ (polyOfCoeffs ρ c).derivative.eval z) := by
  have heq : (fun c : Fin (ρ + 1) → ℝ ↦ (polyOfCoeffs ρ c).derivative.eval z) =
      fun c ↦ ∑ i : Fin (ρ + 1), c i * ((i.1 : ℝ) * z ^ (i.1 - 1)) := by
    ext c
    change evalRingHom z ((polyOfCoeffs ρ c).derivative) = _
    simp only [polyOfCoeffs, map_sum, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, map_mul, map_pow, map_natCast, coe_evalRingHom, eval_C, eval_X]
  rw [heq]
  exact continuous_sum _ _ fun i _ ↦ (continuous_apply i).mul continuous_const

/-- **Existence of an optimal polynomial kinship function**: for every order `ρ ≥ 1`, there
exists `p : ℝ[X]` attaining the minimum of `polyKinshipObj` over all `IsPolyKinship ρ`. -/
theorem exists_isOptimalPolyKinship {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ p : ℝ[X], IsOptimalPolyKinship ρ p := by
  let S : Set (Fin (ρ + 1) → ℝ) := {c | IsPolyKinship ρ (polyOfCoeffs ρ c)}
  have hS_ne : S.Nonempty := by
    refine ⟨fun i ↦ (X + 1 : ℝ[X]).coeff i.1, ?_⟩
    rw [Set.mem_ofPred_eq, polyOfCoeffs_of_natDegree_le (isPolyKinship_X_add_one hρ).natDegree_le]
    exact isPolyKinship_X_add_one hρ
  have hS_closed : IsClosed S := by
    have hSeq : S = {c | (polyOfCoeffs ρ c).eval 0 = 1} ∩
        {c | (polyOfCoeffs ρ c).eval (-1) = 0} ∩
        ⋂ z ∈ Set.Ici (-1 : ℝ), {c | 0 ≤ (polyOfCoeffs ρ c).derivative.eval z} := by
      ext c
      simp only [S, Set.mem_ofPred_eq, IsPolyKinship, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_Ici, polyOfCoeffs_natDegree_le, true_and, and_assoc]
    rw [hSeq]
    refine ((isClosed_eq (continuous_polyOfCoeffs_eval ρ 0) continuous_const).inter
      (isClosed_eq (continuous_polyOfCoeffs_eval ρ (-1)) continuous_const)).inter ?_
    exact isClosed_biInter fun z _ ↦
      isClosed_le continuous_const (continuous_polyOfCoeffs_deriv_eval ρ z)
  let pts : Fin (ρ + 1) → ℝ := fun j ↦ - (j.1 : ℝ) / ((ρ : ℝ) + 1)
  have hpts_inj : Function.Injective pts := by
    intro j₁ j₂ hj
    have hden : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
    dsimp [pts] at hj
    rw [neg_div, neg_div, neg_inj, div_left_inj₀ hden.ne'] at hj
    exact Fin.ext (Nat.cast_injective hj)
  let L : (Fin (ρ + 1) → ℝ) →ₗ[ℝ] (Fin (ρ + 1) → ℝ) :=
    { toFun := fun c j ↦ (polyOfCoeffs ρ c).eval (pts j)
      map_add' := fun c₁ c₂ ↦ by
        ext j
        have hadd : polyOfCoeffs ρ (c₁ + c₂) = polyOfCoeffs ρ c₁ + polyOfCoeffs ρ c₂ := by
          simp only [polyOfCoeffs, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, eval_add, Pi.add_apply]
      map_smul' := fun r c ↦ by
        ext j
        have hsmul : polyOfCoeffs ρ (r • c) = r • polyOfCoeffs ρ c := by
          simp only [polyOfCoeffs, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
            smul_eq_C_mul, mul_assoc]
        rw [hsmul, eval_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hp0 : polyOfCoeffs ρ c = 0 := by
      by_contra hne
      have hroots : Finset.image pts Finset.univ ⊆ (polyOfCoeffs ρ c).roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
        exact congrFun hc j
      have hcard : ρ + 1 ≤ (polyOfCoeffs ρ c).natDegree := by
        calc ρ + 1 = (Finset.image pts Finset.univ).card := by
              rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
          _ ≤ (polyOfCoeffs ρ c).roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ (polyOfCoeffs ρ c).roots.card := Multiset.toFinset_card_le _
          _ ≤ (polyOfCoeffs ρ c).natDegree := card_roots' _
      have := polyOfCoeffs_natDegree_le ρ c
      omega
    ext i
    rw [← polyOfCoeffs_coeff ρ c i, hp0, coeff_zero, Pi.zero_apply]
  let e : (Fin (ρ + 1) → ℝ) ≃L[ℝ] (Fin (ρ + 1) → ℝ) :=
    (LinearEquiv.ofInjectiveEndo L hL_inj).toContinuousLinearEquiv
  have hS_bound : S ⊆ Metric.closedBall 0 ‖e.symm.toContinuousLinearMap‖ := by
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right]
    have hL_norm : ‖e c‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hj1 : -1 ≤ pts j := by
        have hden : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
        have hj_le : (j.1 : ℝ) ≤ (ρ : ℝ) + 1 := by exact_mod_cast j.isLt.le
        dsimp [pts]
        rw [neg_div, neg_le_iff_add_nonneg]
        linarith [(div_le_one hden).mpr hj_le]
      have hj2 : pts j ≤ 0 := by
        have hden : (0 : ℝ) < (ρ : ℝ) + 1 := by positivity
        dsimp [pts]
        rw [neg_div, Left.neg_nonpos_iff]
        exact div_nonneg (Nat.cast_nonneg _) hden.le
      have h1 := hc.isKinshipFunction.nonneg hj1
      have h2 := hc.isKinshipFunction.le_one_of_le_zero hj1 hj2
      change |(polyOfCoeffs ρ c).eval (pts j)| ≤ 1
      rw [abs_le]
      exact ⟨by linarith, h2⟩
    have he_eq : c = e.symm.toContinuousLinearMap (e c) := (e.symm_apply_apply c).symm
    calc ‖c‖ = ‖e.symm.toContinuousLinearMap (e c)‖ := by rw [← he_eq]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * 1 :=
          mul_le_mul_of_nonneg_left hL_norm (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖e.symm.toContinuousLinearMap‖ := mul_one _
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin (ρ + 1) → ℝ) _).of_isClosed_subset hS_closed hS_bound
  let obj : (Fin (ρ + 1) → ℝ) → ℝ := fun c ↦ polyKinshipObj (polyOfCoeffs ρ c)
  have hobj_cont : Continuous obj := by
    have heq : obj = fun c ↦ ∑ i : Fin (ρ + 1), ((-1 : ℝ) ^ i.1 / ((i.1 : ℝ) + 1)) * c i := by
      ext c
      simp only [obj, polyKinshipObj_eq_sum (polyOfCoeffs_natDegree_le ρ c)]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((-1 : ℝ) ^ i / ((i : ℝ) + 1)) *
        (polyOfCoeffs ρ c).coeff i) (ρ + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polyOfCoeffs_coeff]
    rw [heq]
    exact continuous_sum _ _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hS_compact.exists_isMinOn hS_ne hobj_cont.continuousOn
  refine ⟨polyOfCoeffs ρ c₀, hc₀_mem, fun q hq ↦ ?_⟩
  let cq : Fin (ρ + 1) → ℝ := fun i ↦ q.coeff i.1
  have hcq_mem : cq ∈ S := by
    rw [Set.mem_ofPred_eq, polyOfCoeffs_of_natDegree_le hq.natDegree_le]
    exact hq
  have hmin := hc₀_min hcq_mem
  change polyKinshipObj (polyOfCoeffs ρ c₀) ≤ polyKinshipObj (polyOfCoeffs ρ cq) at hmin
  rwa [polyOfCoeffs_of_natDegree_le hq.natDegree_le] at hmin

/-- Sufficiency of polynomial kinship risk integrals for individual chance constraints when
`-1 ≤ y i x ξ - u i`. -/
theorem isChanceConstrainedFeasible_of_polyKinship_riskIntegral_le {X Ξ : Type*}
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ] {n ρ : ℕ}
    {Xset : Set X} {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} (hx : x ∈ Xset)
    {p : ℝ[X]} (hp : IsPolyKinship ρ p)
    (hy_meas : ∀ i : Fin n, MeasurableSet {ξ : Ξ | u i < y i x ξ})
    (hy_lb : ∀ i : Fin n, ∀ ξ : Ξ, -1 ≤ y i x ξ - u i)
    (hy_int : ∀ i : Fin n, Integrable (fun ξ ↦ p.eval (y i x ξ - u i)) μ)
    (hrisk : ∀ i : Fin n, riskIntegral μ (fun z ↦ p.eval z) (fun x' ξ ↦ y i x' ξ - u i) x ≤ ε i) :
    IsChanceConstrainedFeasible μ Xset y u ε x :=
  isChanceConstrainedFeasible_of_riskIntegral_le hx hp.isKinshipFunction hy_meas hy_lb hy_int hrisk

/-- `(X + 1)^2` is a degree-`2` polynomial kinship function with objective `1 / 3`. -/
theorem isPolyKinship_X_add_one_sq {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsPolyKinship ρ ((X + 1 : ℝ[X]) ^ 2) :=
  (isPolyKinship_X_add_one_pow (by norm_num : 1 ≤ 2)).mono hρ

/-- Objective value `1 / 3` for `(X + 1)^2`. -/
theorem polyKinshipObj_X_add_one_sq : polyKinshipObj ((X + 1 : ℝ[X]) ^ 2) = 1 / 3 := by
  rw [polyKinshipObj_X_add_one_pow]; norm_num

/-- `(X + 1)^3` is a degree-`3` polynomial kinship function with objective `1 / 4`. -/
theorem isPolyKinship_X_add_one_cube {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPolyKinship ρ ((X + 1 : ℝ[X]) ^ 3) :=
  (isPolyKinship_X_add_one_pow (by norm_num : 1 ≤ 3)).mono hρ

/-- Objective value `1 / 4` for `(X + 1)^3`. -/
theorem polyKinshipObj_X_add_one_cube : polyKinshipObj ((X + 1 : ℝ[X]) ^ 3) = 1 / 4 := by
  rw [polyKinshipObj_X_add_one_pow]; norm_num

/-- Strict decrease of the approximation objective across `(X + 1)^1`, `(X + 1)^2`, `(X + 1)^3`. -/
theorem polyKinshipObj_strict_decrease_one_two_three :
    polyKinshipObj ((X + 1 : ℝ[X]) ^ 3) < polyKinshipObj ((X + 1 : ℝ[X]) ^ 2) ∧
      polyKinshipObj ((X + 1 : ℝ[X]) ^ 2) < polyKinshipObj (X + 1) := by
  rw [polyKinshipObj_X_add_one_cube, polyKinshipObj_X_add_one_sq, polyKinshipObj_X_add_one]
  constructor <;> norm_num

/-- **Nonconvex polynomial kinship witness at degree 3**: `4 X^3 + 6 X^2 + 3 X + 1` satisfies
`IsPolyKinship 3` while failing convexity on `[-1, ∞)`. -/
theorem exists_isPolyKinship_not_convexOn :
    ∃ p : ℝ[X], IsPolyKinship 3 p ∧ ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) := by
  let p : ℝ[X] := C 4 * X ^ 3 + C 6 * X ^ 2 + C 3 * X + 1
  have hp_deg : p.natDegree ≤ 3 := by
    dsimp [p]
    have h4 : (C (4 : ℝ) * X ^ 3).natDegree ≤ 3 := natDegree_C_mul_X_pow_le 4 3
    have h6 : (C (6 : ℝ) * X ^ 2).natDegree ≤ 3 :=
      (natDegree_C_mul_X_pow_le 6 2).trans (by norm_num)
    have h3 : (C (3 : ℝ) * X).natDegree ≤ 3 := (natDegree_C_mul_le 3 X).trans (by simp)
    have h1 : (1 : ℝ[X]).natDegree ≤ 3 := by simp
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h4 h6)) h3)) h1)
  have hp_deriv : p.derivative = C 3 * (C 2 * X + 1) ^ 2 := by
    dsimp [p]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, derivative_X, derivative_one, mul_one]
    apply Polynomial.funext; intro z; simp; ring
  have hp : IsPolyKinship 3 p := by
    refine ⟨hp_deg, by simp [p], by simp [p]; norm_num, fun z _ ↦ ?_⟩
    rw [hp_deriv, eval_mul, eval_C, eval_pow]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hnc : ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) := by
    intro hconv
    have hmid := hconv.2 (by norm_num : (-1 : ℝ) ∈ Set.Ici (-1))
      (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ici (-1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hpt : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (-1 / 2 : ℝ) = -3 / 4 := by norm_num
    dsimp only at hmid
    rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
    have he1 : p.eval (-1) = 0 := hp.eval_neg_one
    have he2 : p.eval (-1 / 2) = 1 / 2 := by simp [p]; norm_num
    have he3 : p.eval (-3 / 4) = 7 / 16 := by simp [p]; norm_num
    rw [he1, he2, he3] at hmid
    norm_num at hmid
  exact ⟨p, hp, hnc⟩

/-- **Nonconvex polynomial kinship strictly beating `(X + 1)^4`**: the degree-`4` polynomial
`3(X + 1)^4 - (8/3)(X + 1)^3 + (2/3)(X + 1)^2` satisfies `IsPolyKinship 4`, fails convexity on
`[-1, ∞)`, and achieves `polyKinshipObj p = 7 / 45 < 1 / 5 = polyKinshipObj ((X + 1)^4)`. -/
theorem exists_isPolyKinship_four_not_convexOn_strict_lt_pow :
    ∃ p : ℝ[X], IsPolyKinship 4 p ∧ ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) ∧
      polyKinshipObj p < polyKinshipObj ((X + 1 : ℝ[X]) ^ 4) := by
  let p : ℝ[X] :=
    C 3 * (X + 1) ^ 4 - C (8 / 3) * (X + 1) ^ 3 + C (2 / 3) * (X + 1) ^ 2
  have hp_deg : p.natDegree ≤ 4 := by
    dsimp [p]
    have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by simp
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))))
  have hp_deriv : p.derivative = C 12 * (X + 1) * (X + C (2 / 3)) ^ 2 := by
    dsimp [p]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, derivative_one, add_zero, mul_one]
    apply Polynomial.funext; intro z; simp; ring
  have hp : IsPolyKinship 4 p := by
    refine ⟨hp_deg, by simp [p]; norm_num, by simp [p], fun z hz ↦ ?_⟩
    rw [hp_deriv, eval_mul, eval_mul, eval_C, eval_add, eval_X, eval_one, eval_pow]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hnc : ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) := by
    intro hconv
    have hmid := hconv.2 (by norm_num : (-1 : ℝ) ∈ Set.Ici (-1))
      (by norm_num : (-1 / 2 : ℝ) ∈ Set.Ici (-1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hpt : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (-1 / 2 : ℝ) = -3 / 4 := by norm_num
    dsimp only at hmid
    rw [hpt, smul_eq_mul, smul_eq_mul] at hmid
    have he1 : p.eval (-1) = 0 := hp.eval_neg_one
    have he2 : p.eval (-1 / 2) = 1 / 48 := by simp [p]; norm_num
    have he3 : p.eval (-3 / 4) = 3 / 256 := by simp [p]; norm_num
    rw [he1, he2, he3] at hmid
    norm_num at hmid
  have hobj : polyKinshipObj p = 7 / 45 := by
    rw [polyKinshipObj_def]
    have hev : (fun z : ℝ ↦ p.eval z) =
        fun z : ℝ ↦ 3 * (z + 1) ^ 4 - (8 / 3) * (z + 1) ^ 3 + (2 / 3) * (z + 1) ^ 2 := by
      ext z; simp [p]
    rw [hev, intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ 3 * t ^ 4 - (8 / 3) * t ^ 3 + (2 / 3) * t ^ 2) 1]
    simp only [neg_add_cancel, zero_add]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 4) volume 0 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (8 / 3) * t ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ (2 / 3) * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  refine ⟨p, hp, hnc, ?_⟩
  rw [hobj, polyKinshipObj_X_add_one_pow]
  norm_num

/-- Counterexample on a continuous uniform probability space showing that omitting the lower bound
`-1 ≤ y i x ξ - u i` allows a valid polynomial kinship risk integral to satisfy `≤ ε` while
violating `IsChanceConstrainedFeasible`. -/
theorem exists_riskIntegral_le_not_chanceConstrained_of_unbounded :
    ∃ (μ : Measure ℝ) (Xset : Set ℝ) (y : Fin 1 → ℝ → ℝ → ℝ) (u ε : Fin 1 → ℝ) (x : ℝ)
      (p : ℝ[X]),
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ (∀ i, ε i ∈ Set.Ioo (0 : ℝ) 1) ∧
        IsPolyKinship 1 p ∧ x ∈ Xset ∧
        (∀ i, Integrable (fun ξ ↦ p.eval (y i x ξ - u i)) μ) ∧
        (∀ i, riskIntegral μ (fun z ↦ p.eval z) (fun x' ξ ↦ y i x' ξ - u i) x ≤ ε i) ∧
        ¬ IsChanceConstrainedFeasible μ Xset y u ε x := by
  let μ := TauCeti.Probability.uniformMeasure (-10) 1
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hnull : NullSingletonClass μ := by
    refine ⟨fun c ↦ ?_⟩
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
  let y : Fin 1 → ℝ → ℝ → ℝ := fun _ _ ξ ↦ ξ
  let u : Fin 1 → ℝ := fun _ ↦ 0
  let ε : Fin 1 → ℝ := fun _ ↦ 1 / 20
  let p : ℝ[X] := X + 1
  have hint : ∀ i : Fin 1, Integrable (fun ξ ↦ p.eval (y i 0 ξ - u i)) μ := by
    intro _
    refine TauCeti.Probability.integrable_uniformMeasure ?_
    have heq : (fun ξ : ℝ ↦ p.eval (ξ - 0)) = fun ξ ↦ ξ + 1 := by ext ξ; simp [p]
    rw [heq]
    exact (continuous_id.add continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hrisk : ∀ i : Fin 1,
      riskIntegral μ (fun z ↦ p.eval z) (fun x' ξ ↦ y i x' ξ - u i) 0 ≤ ε i := by
    intro _
    rw [riskIntegral_def]
    have heq : (fun ξ : ℝ ↦ p.eval (y 0 0 ξ - u 0)) = fun ξ ↦ ξ + 1 := by ext ξ; simp [p, y, u]
    rw [heq, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-10 : ℝ) ≤ 1)]
    have hadd : ∫ ξ in (-10 : ℝ)..1, (ξ + 1) =
        (∫ ξ in (-10 : ℝ)..1, ξ) + ∫ _ in (-10 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_add (continuous_id.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
    rw [smul_eq_mul, hadd, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, ε]
    norm_num
  have hncc : ¬ IsChanceConstrainedFeasible μ Set.univ y u ε 0 := by
    intro hcc
    have h0 := hcc.2 0
    have hset : {ξ : ℝ | y 0 0 ξ ≤ u 0} = Set.Iic (0 : ℝ) := by ext ξ; simp [y, u]
    rw [hset, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-10 : ℝ) < 1) 0]
      at h0
    norm_num [ε] at h0
  exact ⟨μ, Set.univ, y, u, ε, 0, p, hprob, hnull, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    isPolyKinship_X_add_one le_rfl, Set.mem_univ _, hint, hrisk, hncc⟩

/-- For any sequence `p : ℕ → ℝ[X]` of optimal polynomial kinship functions (`∀ ρ ≥ 1,
IsOptimalPolyKinship ρ (p ρ)`), the `[-1, 0]` integral `polyKinshipObj (p ρ)` converges to `0` as
`ρ → ∞` (`proposed_method.tex`, line 91). -/
theorem tendsto_polyKinshipObj_of_isOptimalPolyKinship {p : ℕ → ℝ[X]}
    (hp : ∀ ρ : ℕ, 1 ≤ ρ → IsOptimalPolyKinship ρ (p ρ)) :
    Filter.Tendsto (fun ρ : ℕ ↦ polyKinshipObj (p ρ)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_polyKinshipObj_X_add_one_pow
    (Filter.eventually_atTop.mpr ⟨1, fun ρ hρ ↦ polyKinshipObj_nonneg (hp ρ hρ).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun ρ hρ ↦
      (hp ρ hρ).2 ((X + 1 : ℝ[X]) ^ ρ) (isPolyKinship_X_add_one_pow hρ)⟩)

/-- **Universal convex lower bound at order 3 (`proposed_method.tex`, line 82)**: every polynomial
`q : ℝ[X]` of degree at most `3` that is a kinship function (`IsKinshipFunction (fun z ↦ q.eval z)`)
and convex on `[-1, ∞)` satisfies `1 / 4 ≤ polyKinshipObj q` (attained by `(X + 1)^3`). -/
theorem quarter_le_polyKinshipObj_of_convexOn_degree_three {q : ℝ[X]} (hq_deg : q.natDegree ≤ 3)
    (hq : IsKinshipFunction (fun z ↦ q.eval z))
    (hconv : ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ q.eval z)) :
    (1 / 4 : ℝ) ≤ polyKinshipObj q := by
  let r : ℝ[X] := q.comp (X - 1)
  have hr_deg : r.natDegree ≤ 3 :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hq_deg (natDegree_X_sub_C 1).le).trans (by simp))
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 +
      C (r.coeff 3) * X ^ 3 := by
    conv_lhs => rw [poly_eq_sum_range_of_natDegree_le hr_deg]
    simp [Finset.sum_range_succ]
  have hr_eval : ∀ t : ℝ, r.eval t =
      r.coeff 0 + r.coeff 1 * t + r.coeff 2 * t ^ 2 + r.coeff 3 * t ^ 3 := fun t ↦ by
    conv_lhs => rw [hr_eq]
    simp
  have hq_eval : ∀ t : ℝ, q.eval (t - 1) = r.eval t := fun t ↦ by
    simp [r]
  have ha0 : 0 ≤ r.coeff 0 := by
    have h0 := hq.nonneg (le_rfl : (-1 : ℝ) ≤ -1)
    have hev : q.eval (-1) = r.coeff 0 := by
      simpa [hr_eval] using hq_eval 0
    linarith
  have ha1 : 0 ≤ r.coeff 1 := by
    have hstep : ∀ n : ℕ, 0 ≤ r.coeff 1 +
        (1 / ((n : ℝ) + 1)) * (r.coeff 2 + (1 / ((n : ℝ) + 1)) * r.coeff 3) := fun n ↦ by
      set δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hmono := hq.mono (le_rfl : (-1 : ℝ) ≤ -1) (by linarith : (-1 : ℝ) ≤ δ - 1)
      rw [show (-1 : ℝ) = 0 - 1 by norm_num, hq_eval 0, hq_eval δ, hr_eval 0, hr_eval δ] at hmono
      have hmul : 0 ≤ δ * (r.coeff 1 + δ * (r.coeff 2 + δ * r.coeff 3)) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hδ
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ r.coeff 1 +
          (1 / ((n : ℝ) + 1)) * (r.coeff 2 + (1 / ((n : ℝ) + 1)) * r.coeff 3))
        Filter.atTop (nhds (r.coeff 1 + 0 * (r.coeff 2 + 0 * r.coeff 3))) :=
      tendsto_const_nhds.add (ht0.mul (tendsto_const_nhds.add (ht0.mul tendsto_const_nhds)))
    simpa using ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
  have ha2 : 0 ≤ r.coeff 2 := by
    have hstep : ∀ n : ℕ, 0 ≤ r.coeff 2 + 3 * (1 / ((n : ℝ) + 1)) * r.coeff 3 := fun n ↦ by
      set δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hmid := hconv.2 (by norm_num : (-1 : ℝ) ∈ Set.Ici (-1))
        (by rw [Set.mem_Ici]; linarith : 2 * δ - 1 ∈ Set.Ici (-1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have hpt : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (2 * δ - 1) = δ - 1 := by
        simp [smul_eq_mul]; ring
      dsimp only at hmid
      rw [hpt, smul_eq_mul, smul_eq_mul, show (-1 : ℝ) = 0 - 1 by norm_num,
        hq_eval 0, hq_eval δ, hq_eval (2 * δ), hr_eval 0, hr_eval δ, hr_eval (2 * δ)] at hmid
      have hmul : 0 ≤ δ ^ 2 * (r.coeff 2 + 3 * δ * r.coeff 3) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hδ2
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ r.coeff 2 + 3 * (1 / ((n : ℝ) + 1)) * r.coeff 3)
        Filter.atTop (nhds (r.coeff 2 + 3 * 0 * r.coeff 3)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).mul tendsto_const_nhds)
    simpa using ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
  have hsum1 : r.coeff 0 + r.coeff 1 + r.coeff 2 + r.coeff 3 = 1 := by
    have h0 := hq.map_zero
    have hev : q.eval 0 = r.coeff 0 + r.coeff 1 + r.coeff 2 + r.coeff 3 := by
      simpa [hr_eval] using hq_eval 1
    linarith
  have hobj : polyKinshipObj q =
      r.coeff 0 + r.coeff 1 / 2 + r.coeff 2 / 3 + r.coeff 3 / 4 := by
    rw [polyKinshipObj_def]
    have hev : (fun z : ℝ ↦ q.eval z) =
        fun z ↦ r.coeff 0 + r.coeff 1 * (z + 1) + r.coeff 2 * (z + 1) ^ 2 +
          r.coeff 3 * (z + 1) ^ 3 := by
      ext z
      have hz := hq_eval (z + 1)
      rw [add_sub_cancel_right, hr_eval] at hz
      exact hz
    rw [hev, intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ r.coeff 0 + r.coeff 1 * t + r.coeff 2 * t ^ 2 + r.coeff 3 * t ^ 3) 1]
    simp only [neg_add_cancel, zero_add]
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ r.coeff 0) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ r.coeff 1 * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ r.coeff 2 * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ r.coeff 3 * t ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow, integral_pow]
    simp only [smul_eq_mul]
    ring
  rw [hobj]
  linarith

/-- **Nonconvex polynomial kinship strictly beating all convex kinship polynomials of order 3**
(`proposed_method.tex`, line 82): `p = (16/7)(X + 1)^3 - (12/7)(X + 1)^2 + (3/7)(X + 1)` satisfies
`IsPolyKinship 3 p` with `polyKinshipObj p = 3 / 14 < 1 / 4`, strictly smaller than
`polyKinshipObj q` for **every** convex kinship polynomial `q` of degree at most `3`. -/
theorem exists_isPolyKinship_three_strict_lt_all_convexOn :
    ∃ p : ℝ[X], IsPolyKinship 3 p ∧ ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) ∧
      polyKinshipObj p = 3 / 14 ∧
      ∀ q : ℝ[X], q.natDegree ≤ 3 → IsKinshipFunction (fun z ↦ q.eval z) →
        ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ q.eval z) →
        polyKinshipObj p < polyKinshipObj q := by
  let p : ℝ[X] := C (16 / 7) * (X + 1) ^ 3 - C (12 / 7) * (X + 1) ^ 2 + C (3 / 7) * (X + 1)
  have hp_deg : p.natDegree ≤ 3 := by
    dsimp [p]
    have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by simp
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))))
      ((natDegree_C_mul_le _ _).trans (by omega)))
  have hp_deriv : p.derivative = C (3 / 7) * (C 4 * X + C 3) ^ 2 := by
    dsimp [p]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, derivative_one, add_zero, mul_one]
    apply Polynomial.funext; intro z; simp; ring
  have hp : IsPolyKinship 3 p := by
    refine ⟨hp_deg, by simp [p]; norm_num, by simp [p], fun z _ ↦ ?_⟩
    rw [hp_deriv, eval_mul, eval_C, eval_pow]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hobj : polyKinshipObj p = 3 / 14 := by
    rw [polyKinshipObj_def]
    have hev : (fun z : ℝ ↦ p.eval z) =
        fun z ↦ (16 / 7 : ℝ) * (z + 1) ^ 3 - (12 / 7) * (z + 1) ^ 2 + (3 / 7) * (z + 1) := by
      ext z; simp [p]
    rw [hev, intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ (16 / 7 : ℝ) * t ^ 3 - (12 / 7) * t ^ 2 + (3 / 7) * t) 1]
    simp only [neg_add_cancel, zero_add]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (16 / 7 : ℝ) * t ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (12 / 7 : ℝ) * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ (3 / 7 : ℝ) * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id]
    norm_num
  have hlt : ∀ q : ℝ[X], q.natDegree ≤ 3 → IsKinshipFunction (fun z ↦ q.eval z) →
      ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ q.eval z) →
      polyKinshipObj p < polyKinshipObj q := fun q hqd hqk hqc ↦ by
    have hq_ge := quarter_le_polyKinshipObj_of_convexOn_degree_three hqd hqk hqc
    rw [hobj]
    linarith
  have hnc : ¬ ConvexOn ℝ (Set.Ici (-1 : ℝ)) (fun z ↦ p.eval z) :=
    fun hconv ↦ lt_irrefl _ (hlt p hp_deg hp.isKinshipFunction hconv)
  exact ⟨p, hp, hnc, hobj, hlt⟩

end PolyKinship

end Papers.arxiv_2107_12593
