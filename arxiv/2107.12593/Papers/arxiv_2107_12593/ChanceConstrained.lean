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

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Moments.Cantelli
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Chance-Constrained Yield-Aware Optimization and Moment Bounding

This module formalizes the chance-constrained yield-aware optimization background from Section 2
(`preliminary.tex`) and the empirical constraint indicators and relative gaps from Section 5
(`numerical_result.tex`, lines 154–166) of He and Zhang (*PoBO*, `arXiv:2107.12593v2`):

1. **Yield indicator and circuit yield**: `yieldIndicator` (`eq:indicator`), `yield` (`eq:yield`),
   expectation equivalence `yield_eq_integral_yieldIndicator`, `[0, 1]` bounds, and bridges to
   `ChanceConstrained.JointSatisfied` and `ChanceConstrained.jointSatisfiedEvent`.
2. **Individual chance-constrained problem**: `IsChanceConstrainedFeasible` (`eq:CC_constraint`),
   `chanceConstrainedObj` (`eq:CC`), `Fin 1` equivalence
   `isChanceConstrainedFeasible_iff_forall_isMeasureJCCFeasible`, and joint-yield sufficiency
   `isChanceConstrainedFeasible_of_yield_ge`.
3. **Chebyshev–Cantelli moment bounding**: `IsMomentBoundingFeasible` (`eq:CCineq`), soundness
   `isChanceConstrainedFeasible_of_isMomentBoundingFeasible` via Cantelli's one-sided inequality,
   positive witness `exists_momentBoundingFeasible_continuous`, and strict conservatism witness
   `exists_chanceConstrained_not_momentBounding` on the continuous uniform law on `[0, 1]`.
4. **Empirical indicators and gaps**: `indivIndicator`, `indivSuccessRate`, and `constraintGap`
   (`numerical_result.tex` lines 154–166), with `constraintGap_nonneg_of_feasible` and bridges to
   `ChanceConstrained.sampleJCCRate` and `ChanceConstrained.IsSampleJCCFeasible`.

## Main declarations

- `Papers.arxiv_2107_12593.yieldIndicator`, `Papers.arxiv_2107_12593.yield`,
  `Papers.arxiv_2107_12593.yield_eq_integral_yieldIndicator`,
  `Papers.arxiv_2107_12593.yield_eq_measureReal_jointSatisfiedEvent`,
  `Papers.arxiv_2107_12593.yield_nonneg`, `Papers.arxiv_2107_12593.yield_le_one`.
- `Papers.arxiv_2107_12593.IsChanceConstrainedFeasible`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_iff_forall_isMeasureJCCFeasible`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_yield_ge`,
  `Papers.arxiv_2107_12593.chanceConstrainedObj`.
- `Papers.arxiv_2107_12593.IsMomentBoundingFeasible`,
  `Papers.arxiv_2107_12593.isChanceConstrainedFeasible_of_isMomentBoundingFeasible`,
  `Papers.arxiv_2107_12593.exists_momentBoundingFeasible_continuous`,
  `Papers.arxiv_2107_12593.exists_chanceConstrained_not_momentBounding`.
- `Papers.arxiv_2107_12593.indivIndicator`, `Papers.arxiv_2107_12593.indivSuccessRate`,
  `Papers.arxiv_2107_12593.constraintGap`,
  `Papers.arxiv_2107_12593.constraintGap_nonneg_of_feasible`.

## Source correspondence

- `preliminary.tex`: `eq:indicator` (`yieldIndicator`),
  `eq:yield` (`yield`, `yield_eq_integral_yieldIndicator`), `eq:CC` / `eq:CC_constraint`
  (`chanceConstrainedObj`, `IsChanceConstrainedFeasible`), `eq:CCineq`
  (`IsMomentBoundingFeasible`, `isChanceConstrainedFeasible_of_isMomentBoundingFeasible`,
  `exists_chanceConstrained_not_momentBounding`).
- `numerical_result.tex` (lines 154–166): `indivIndicator`,
  `indivSuccessRate`, `constraintGap`, `constraintGap_nonneg_of_feasible`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_12593

/-! ### Yield indicator and circuit yield -/

section Yield
variable {X Ξ : Type*} {n : ℕ}

/-- Pointwise yield indicator returning `1` when `∀ i, y i x ξ ≤ u i` and `0` otherwise. -/
noncomputable def yieldIndicator (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) (ξ : Ξ) : ℝ := by
  classical exact if ∀ i : Fin n, y i x ξ ≤ u i then 1 else 0

/-- Definitional formula for `yieldIndicator`. -/
theorem yieldIndicator_def (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) (ξ : Ξ) :
    yieldIndicator y u x ξ =
      (by classical exact if ∀ i : Fin n, y i x ξ ≤ u i then 1 else 0) := rfl

/-- Evaluation of `yieldIndicator` when all constraints hold. -/
@[simp] theorem yieldIndicator_of_forall {y : Fin n → X → Ξ → ℝ} {u : Fin n → ℝ} {x : X}
    {ξ : Ξ} (h : ∀ i : Fin n, y i x ξ ≤ u i) : yieldIndicator y u x ξ = 1 := by
  classical simp [yieldIndicator_def, h]

/-- Evaluation of `yieldIndicator` when some constraint fails. -/
@[simp] theorem yieldIndicator_of_not_forall {y : Fin n → X → Ξ → ℝ} {u : Fin n → ℝ} {x : X}
    {ξ : Ξ} (h : ¬ ∀ i : Fin n, y i x ξ ≤ u i) : yieldIndicator y u x ξ = 0 := by
  classical simp [yieldIndicator_def, h]

/-- `yieldIndicator` equals the set indicator of `{ξ' | ∀ i, y i x ξ' ≤ u i}`. -/
theorem yieldIndicator_eq_indicator (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) (ξ : Ξ) :
    yieldIndicator y u x ξ =
      ({ξ' : Ξ | ∀ i : Fin n, y i x ξ' ≤ u i}).indicator (1 : Ξ → ℝ) ξ := by
  by_cases h : ∀ i : Fin n, y i x ξ ≤ u i <;> simp [h]

/-- Equivalence between `yieldIndicator` and `ChanceConstrained.jointSatisfiedEvent` indicator. -/
theorem yieldIndicator_eq_indicator_jointSatisfiedEvent (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (x : X) (ξ : Ξ) :
    yieldIndicator y u x ξ =
      (ChanceConstrained.jointSatisfiedEvent (fun i x' ξ' ↦ y i x' ξ' - u i) x).indicator
        (1 : Ξ → ℝ) ξ := by
  by_cases h : ∀ i : Fin n, y i x ξ ≤ u i
  · have hmem : ξ ∈ ChanceConstrained.jointSatisfiedEvent
        (fun i x' ξ' ↦ y i x' ξ' - u i) x := by
      rw [ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff]
      exact fun i ↦ sub_nonpos.mpr (h i)
    rw [yieldIndicator_of_forall h, Set.indicator_of_mem hmem, Pi.one_apply]
  · have hnmem : ξ ∉ ChanceConstrained.jointSatisfiedEvent
        (fun i x' ξ' ↦ y i x' ξ' - u i) x := by
      rw [ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff]
      exact fun hs ↦ h fun i ↦ sub_nonpos.mp (hs i)
    rw [yieldIndicator_of_not_forall h, Set.indicator_of_notMem hnmem]

/-- `yieldIndicator y u x ξ = 1` iff `ChanceConstrained.JointSatisfied` holds. -/
theorem yieldIndicator_eq_one_iff_jointSatisfied (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (x : X) (ξ : Ξ) :
    yieldIndicator y u x ξ = 1 ↔
      ChanceConstrained.JointSatisfied (fun i x' ξ' ↦ y i x' ξ' - u i) x ξ := by
  rw [ChanceConstrained.jointSatisfied_iff]
  by_cases h : ∀ i : Fin n, y i x ξ ≤ u i
  · simp only [yieldIndicator_of_forall h, true_iff]; exact fun i ↦ sub_nonpos.mpr (h i)
  · simp only [yieldIndicator_of_not_forall h, zero_ne_one, false_iff]
    exact fun hs ↦ h fun i ↦ sub_nonpos.mp (hs i)

/-- Nonnegativity of `yieldIndicator`. -/
theorem yieldIndicator_nonneg (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) (ξ : Ξ) :
    0 ≤ yieldIndicator y u x ξ := by
  by_cases h : ∀ i : Fin n, y i x ξ ≤ u i <;> simp [h]

/-- Upper bound `yieldIndicator ≤ 1`. -/
theorem yieldIndicator_le_one (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) (ξ : Ξ) :
    yieldIndicator y u x ξ ≤ 1 := by
  by_cases h : ∀ i : Fin n, y i x ξ ≤ u i <;> simp [h]

/-- Measurability of `{ξ | ∀ i, y i x ξ ≤ u i}` when each metric `y i x` is measurable. -/
theorem measurableSet_yieldEvent [MeasurableSpace Ξ] (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (x : X) (hy : ∀ i : Fin n, Measurable fun ξ ↦ y i x ξ) :
    MeasurableSet {ξ : Ξ | ∀ i : Fin n, y i x ξ ≤ u i} := by
  have heq : {ξ : Ξ | ∀ i : Fin n, y i x ξ ≤ u i} =
      ChanceConstrained.jointSatisfiedEvent (fun i x' ξ' ↦ y i x' ξ' - u i) x := by
    ext ξ; rw [ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff]
    exact ⟨fun h i ↦ sub_nonpos.mpr (h i), fun h i ↦ sub_nonpos.mp (h i)⟩
  rw [heq]; exact ChanceConstrained.measurableSet_jointSatisfiedEvent _ x fun i ↦ (hy i).sub_const _

/-- Measurability of `yieldIndicator y u x` when each `y i x` is measurable. -/
theorem measurable_yieldIndicator [MeasurableSpace Ξ] (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (x : X) (hy : ∀ i : Fin n, Measurable fun ξ ↦ y i x ξ) :
    Measurable (yieldIndicator y u x) := by
  have heq : yieldIndicator y u x =
      ({ξ' : Ξ | ∀ i : Fin n, y i x ξ' ≤ u i}).indicator (1 : Ξ → ℝ) :=
    funext fun ξ ↦ yieldIndicator_eq_indicator y u x ξ
  rw [heq]; exact measurable_const.indicator (measurableSet_yieldEvent y u x hy)

/-- Circuit yield at design `x` under measure `μ`: probability that `∀ i, y i x ξ ≤ u i`. -/
noncomputable def yield [MeasurableSpace Ξ] (μ : Measure Ξ) (y : Fin n → X → Ξ → ℝ)
    (u : Fin n → ℝ) (x : X) : ℝ :=
  μ.real {ξ | ∀ i : Fin n, y i x ξ ≤ u i}

/-- Definitional formula for `yield`. -/
theorem yield_def [MeasurableSpace Ξ] (μ : Measure Ξ) (y : Fin n → X → Ξ → ℝ)
    (u : Fin n → ℝ) (x : X) : yield μ y u x = μ.real {ξ | ∀ i : Fin n, y i x ξ ≤ u i} := rfl

/-- Bridge expressing `yield μ y u x` via `ChanceConstrained.jointSatisfiedEvent`. -/
theorem yield_eq_measureReal_jointSatisfiedEvent [MeasurableSpace Ξ] (μ : Measure Ξ)
    (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) :
    yield μ y u x =
      μ.real (ChanceConstrained.jointSatisfiedEvent (fun i x' ξ' ↦ y i x' ξ' - u i) x) := by
  have heq : {ξ : Ξ | ∀ i : Fin n, y i x ξ ≤ u i} =
      ChanceConstrained.jointSatisfiedEvent (fun i x' ξ' ↦ y i x' ξ' - u i) x := by
    ext ξ; rw [ChanceConstrained.mem_jointSatisfiedEvent_iff, ChanceConstrained.jointSatisfied_iff]
    exact ⟨fun h i ↦ sub_nonpos.mpr (h i), fun h i ↦ sub_nonpos.mp (h i)⟩
  rw [yield_def, heq]

/-- Nonnegativity of `yield`. -/
theorem yield_nonneg [MeasurableSpace Ξ] (μ : Measure Ξ) (y : Fin n → X → Ξ → ℝ)
    (u : Fin n → ℝ) (x : X) : 0 ≤ yield μ y u x := measureReal_nonneg

/-- Upper bound `yield ≤ 1` for probability measures. -/
theorem yield_le_one [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X) : yield μ y u x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For any measure `μ` and measurable joint yield event, `yield μ y u x` equals the
expectation of `yieldIndicator y u x`. -/
theorem yield_eq_integral_yieldIndicator [MeasurableSpace Ξ] {μ : Measure Ξ}
    (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (x : X)
    (hm : MeasurableSet {ξ : Ξ | ∀ i : Fin n, y i x ξ ≤ u i}) :
    yield μ y u x = ∫ ξ, yieldIndicator y u x ξ ∂μ := by
  have heq : yieldIndicator y u x =
      ({ξ' : Ξ | ∀ i : Fin n, y i x ξ' ≤ u i}).indicator (1 : Ξ → ℝ) :=
    funext fun ξ ↦ yieldIndicator_eq_indicator y u x ξ
  rw [yield_def, heq, integral_indicator_one hm]
end Yield

/-! ### Individual chance-constrained optimization problem -/

section IndividualChanceConstrained
variable {X Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}

/-- Feasibility predicate for the individual chance-constrained problem: `x ∈ Xset` and for each
`i : Fin n`, `1 - ε i ≤ μ.real {ξ | y i x ξ ≤ u i}`. -/
def IsChanceConstrainedFeasible (μ : Measure Ξ) (Xset : Set X) (y : Fin n → X → Ξ → ℝ)
    (u ε : Fin n → ℝ) (x : X) : Prop :=
  x ∈ Xset ∧ ∀ i : Fin n, 1 - ε i ≤ μ.real {ξ | y i x ξ ≤ u i}

/-- Definitional formula for `IsChanceConstrainedFeasible`. -/
theorem isChanceConstrainedFeasible_def (μ : Measure Ξ) (Xset : Set X) (y : Fin n → X → Ξ → ℝ)
    (u ε : Fin n → ℝ) (x : X) :
    IsChanceConstrainedFeasible μ Xset y u ε x ↔
      x ∈ Xset ∧ ∀ i : Fin n, 1 - ε i ≤ μ.real {ξ | y i x ξ ≤ u i} := Iff.rfl

/-- Characterization of `IsChanceConstrainedFeasible`. -/
@[simp, grind =] theorem isChanceConstrainedFeasible_iff {μ : Measure Ξ} {Xset : Set X}
    {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} :
    IsChanceConstrainedFeasible μ Xset y u ε x ↔
      x ∈ Xset ∧ ∀ i : Fin n, 1 - ε i ≤ μ.real {ξ | y i x ξ ≤ u i} := Iff.rfl

/-- Equivalence between `IsChanceConstrainedFeasible` and componentwise `Fin 1`
`ChanceConstrained.IsMeasureJCCFeasible` constraints for `fun _ x' ξ ↦ y i x' ξ - u i`. -/
theorem isChanceConstrainedFeasible_iff_forall_isMeasureJCCFeasible (μ : Measure Ξ) (Xset : Set X)
    (y : Fin n → X → Ξ → ℝ) (u ε : Fin n → ℝ) (x : X) :
    IsChanceConstrainedFeasible μ Xset y u ε x ↔
      x ∈ Xset ∧ ∀ i : Fin n,
        ChanceConstrained.IsMeasureJCCFeasible μ (fun (_ : Fin 1) x' ξ ↦ y i x' ξ - u i)
          (ε i) x := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have heq : {ξ : Ξ | y i x ξ - u i ≤ 0} = {ξ : Ξ | y i x ξ ≤ u i} := by ext ξ; exact sub_nonpos
  rw [heq]

/-- Monotonicity of `IsChanceConstrainedFeasible` under relaxing risk levels `ε₁ ≤ ε₂`. -/
theorem IsChanceConstrainedFeasible.mono_eps {μ : Measure Ξ} {Xset : Set X}
    {y : Fin n → X → Ξ → ℝ} {u ε₁ ε₂ : Fin n → ℝ} {x : X}
    (h : IsChanceConstrainedFeasible μ Xset y u ε₁ x) (hε : ∀ i : Fin n, ε₁ i ≤ ε₂ i) :
    IsChanceConstrainedFeasible μ Xset y u ε₂ x :=
  ⟨h.1, fun i ↦ (sub_le_sub_left (hε i) 1).trans (h.2 i)⟩

/-- A joint yield lower bound `1 - ε i ≤ yield μ y u x` implies every individual chance
constraint on a finite measure space. -/
theorem isChanceConstrainedFeasible_of_yield_ge {μ : Measure Ξ} [IsFiniteMeasure μ]
    {Xset : Set X} {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} (hx : x ∈ Xset)
    (hyield : ∀ i : Fin n, 1 - ε i ≤ yield μ y u x) :
    IsChanceConstrainedFeasible μ Xset y u ε x := by
  refine ⟨hx, fun i ↦ ?_⟩
  have hjcc : ChanceConstrained.IsMeasureJCCFeasible μ (fun j x' ξ ↦ y j x' ξ - u j) (ε i) x := by
    rw [ChanceConstrained.isMeasureJCCFeasible_iff, ← yield_eq_measureReal_jointSatisfiedEvent]
    exact hyield i
  have hicc := ChanceConstrained.isMeasureJCCFeasible_implies_icc hjcc i
  have heq : {ξ : Ξ | y i x ξ - u i ≤ 0} = {ξ : Ξ | y i x ξ ≤ u i} := by ext ξ; exact sub_nonpos
  rwa [heq] at hicc

/-- Expected performance objective `∫ ξ, f x ξ ∂μ` in the chance-constrained problem. -/
noncomputable def chanceConstrainedObj (μ : Measure Ξ) (f : X → Ξ → ℝ) (x : X) : ℝ :=
  ∫ ξ, f x ξ ∂μ

/-- Definitional formula for `chanceConstrainedObj`. -/
theorem chanceConstrainedObj_def (μ : Measure Ξ) (f : X → Ξ → ℝ) (x : X) :
    chanceConstrainedObj μ f x = ∫ ξ, f x ξ ∂μ := rfl
end IndividualChanceConstrained

/-! ### Chebyshev–Cantelli moment bounding -/

section MomentBounding
variable {X Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}

/-- Cantelli reliability index `√((1 - ε) / ε)` for risk level `ε`. -/
noncomputable def cantelliReliabilityIndex (ε : ℝ) : ℝ :=
  Real.sqrt ((1 - ε) / ε)

/-- Definitional formula for `cantelliReliabilityIndex`. -/
theorem cantelliReliabilityIndex_def (ε : ℝ) :
    cantelliReliabilityIndex ε = Real.sqrt ((1 - ε) / ε) := rfl

private lemma cantelliReliabilityIndex_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < cantelliReliabilityIndex ε := by
  rw [cantelliReliabilityIndex_def]
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hε.2) hε.1)

private lemma sq_cantelliReliabilityIndex {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    cantelliReliabilityIndex ε ^ 2 = (1 - ε) / ε := by
  rw [cantelliReliabilityIndex_def, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hε.2) hε.1.le)]

/-- Deterministic moment-bounding feasibility predicate using `cantelliReliabilityIndex (ε i)`
times the standard deviation `√(variance (y i x) μ)`. -/
def IsMomentBoundingFeasible (μ : Measure Ξ) (Xset : Set X) (y : Fin n → X → Ξ → ℝ)
    (u ε : Fin n → ℝ) (x : X) : Prop :=
  x ∈ Xset ∧ ∀ i : Fin n, (∫ ξ, y i x ξ ∂μ) +
    cantelliReliabilityIndex (ε i) *
      Real.sqrt (ProbabilityTheory.variance (y i x) μ) ≤ u i

/-- Definitional formula for `IsMomentBoundingFeasible`. -/
theorem isMomentBoundingFeasible_def (μ : Measure Ξ) (Xset : Set X) (y : Fin n → X → Ξ → ℝ)
    (u ε : Fin n → ℝ) (x : X) :
    IsMomentBoundingFeasible μ Xset y u ε x ↔ x ∈ Xset ∧ ∀ i : Fin n, (∫ ξ, y i x ξ ∂μ) +
      cantelliReliabilityIndex (ε i) *
        Real.sqrt (ProbabilityTheory.variance (y i x) μ) ≤ u i := Iff.rfl

/-- Characterization of `IsMomentBoundingFeasible`. -/
@[simp, grind =] theorem isMomentBoundingFeasible_iff {μ : Measure Ξ} {Xset : Set X}
    {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X} :
    IsMomentBoundingFeasible μ Xset y u ε x ↔ x ∈ Xset ∧ ∀ i : Fin n, (∫ ξ, y i x ξ ∂μ) +
      cantelliReliabilityIndex (ε i) *
        Real.sqrt (ProbabilityTheory.variance (y i x) μ) ≤ u i := Iff.rfl

/-- **Soundness of Chebyshev–Cantelli moment bounding**: on any probability space, for
`ε i ∈ (0, 1]` and `y i x ∈ L^2(μ)`, moment-bounding feasibility implies individual
chance-constrained feasibility. -/
theorem isChanceConstrainedFeasible_of_isMomentBoundingFeasible {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {Xset : Set X} {y : Fin n → X → Ξ → ℝ} {u ε : Fin n → ℝ} {x : X}
    (hε : ∀ i : Fin n, ε i ∈ Set.Ioc (0 : ℝ) 1) (hy : ∀ i : Fin n, MemLp (y i x) 2 μ)
    (hmb : IsMomentBoundingFeasible μ Xset y u ε x) :
    IsChanceConstrainedFeasible μ Xset y u ε x := by
  refine ⟨hmb.1, fun i ↦ ?_⟩
  rcases hε i with ⟨hε0, hε1⟩
  rcases eq_or_lt_of_le hε1 with hε_eq | hε_lt
  · rw [hε_eq, sub_self]; exact measureReal_nonneg
  · set Y : Ξ → ℝ := y i x
    have hY : MemLp Y 2 μ := hy i
    set v : ℝ := ProbabilityTheory.variance Y μ
    have hv_nn : 0 ≤ v := ProbabilityTheory.variance_nonneg Y μ
    have hmb_i := hmb.2 i
    change μ[Y] + cantelliReliabilityIndex (ε i) * √v ≤ u i at hmb_i
    have hκ_pos : 0 < cantelliReliabilityIndex (ε i) :=
      cantelliReliabilityIndex_pos ⟨hε0, hε_lt⟩
    have hmean_le : μ[Y] ≤ u i := by
      have hnonneg : 0 ≤ cantelliReliabilityIndex (ε i) * √v :=
        mul_nonneg hκ_pos.le (Real.sqrt_nonneg _)
      linarith
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · have hae := ae_eq_integral_of_variance_eq_zero hY hv0.symm
      have hset_ae : ({ξ : Ξ | Y ξ ≤ u i} : Set Ξ) =ᵐ[μ] Set.univ := by
        filter_upwards [hae] with ξ hξ
        exact ⟨fun _ ↦ trivial, fun _ ↦ hξ ▸ hmean_le⟩
      have hreal : μ.real {ξ : Ξ | Y ξ ≤ u i} = 1 := by
        rw [measureReal_def, measure_congr hset_ae, ← measureReal_def, probReal_univ]
      rw [hreal]; linarith
    · set σ : ℝ := √v
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
      set κ : ℝ := cantelliReliabilityIndex (ε i)
      set t : ℝ := u i - μ[Y]
      have hκσ_le : κ * σ ≤ t := by linarith
      have ht_pos : 0 < t := (mul_pos hκ_pos hσ_pos).trans_le hκσ_le
      have hcant := ProbabilityTheory.div_le_measureReal_sub_integral_gt_neg hY.neg ht_pos
      rw [variance_neg] at hcant
      have hsub : {ξ : Ξ | -t < (-Y) ξ - μ[-Y]} ⊆ {ξ : Ξ | Y ξ ≤ u i} := fun ξ hξ ↦ by
        simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg] at hξ ⊢
        dsimp [t] at hξ; linarith
      have hmono := measureReal_mono hsub (measure_ne_top μ _)
      have hbound : 1 - ε i ≤ t ^ 2 / (v + t ^ 2) := by
        rw [le_div_iff₀ (add_pos hv_pos (sq_pos_of_pos ht_pos))]
        have hsq : (κ * σ) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hκ_pos.le hσ_pos.le) hκσ_le 2
        have hε_mul : (1 - ε i) * v ≤ ε i * t ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq hε0.le
          rw [mul_pow, sq_cantelliReliabilityIndex ⟨hε0, hε1⟩,
            Real.sq_sqrt hv_nn, ← mul_assoc, mul_div_cancel₀ _ hε0.ne'] at hmul
          exact hmul
        linarith
      exact hbound.trans (hcant.trans hmono)

private lemma uniform01_nullSingleton :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
  refine ⟨fun c ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

private lemma uniform01_memLp_id :
    MemLp (fun ξ : ℝ ↦ ξ) 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_pos hξ.1]; exact hξ.2

private lemma uniform01_moment_rhs :
    (∫ ξ : ℝ, ξ ∂TauCeti.Probability.uniformMeasure 0 1) +
      cantelliReliabilityIndex (1 / 4) *
        Real.sqrt (ProbabilityTheory.variance (fun ξ : ℝ ↦ ξ)
          (TauCeti.Probability.uniformMeasure 0 1)) = 1 := by
  have hint : ∫ ξ : ℝ, ξ ∂TauCeti.Probability.uniformMeasure 0 1 = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num
  have hvar : ProbabilityTheory.variance (fun ξ : ℝ ↦ ξ)
      (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12 := by
    change ProbabilityTheory.variance id (TauCeti.Probability.uniformMeasure 0 1) = 1 / 12
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]; norm_num
  have hsqrt : cantelliReliabilityIndex (1 / 4) * √(1 / 12) = 1 / 2 := by
    rw [cantelliReliabilityIndex_def,
      show (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 by norm_num, ← Real.sqrt_mul (by norm_num),
      show (3 : ℝ) * (1 / 12) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hint, hvar, hsqrt]; norm_num

/-- Non-vacuity witness on a genuine continuous probability space: under the uniform law on
`[0, 1]`, there exists a design feasible for both `IsMomentBoundingFeasible` and
`IsChanceConstrainedFeasible`. -/
theorem exists_momentBoundingFeasible_continuous :
    ∃ (μ : Measure ℝ) (Xset : Set ℝ) (y : Fin 1 → ℝ → ℝ → ℝ) (u ε : Fin 1 → ℝ) (x : ℝ),
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ (∀ i, ε i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ i, MemLp (y i x) 2 μ) ∧ IsMomentBoundingFeasible μ Xset y u ε x ∧
        IsChanceConstrainedFeasible μ Xset y u ε x := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let y : Fin 1 → ℝ → ℝ → ℝ := fun _ _ ξ ↦ ξ
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let ε : Fin 1 → ℝ := fun _ ↦ 1 / 4
  have hε : ∀ i : Fin 1, ε i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hy : ∀ i : Fin 1, MemLp (y i 0) 2 μ := fun _ ↦ uniform01_memLp_id
  have hmb : IsMomentBoundingFeasible μ Set.univ y u ε 0 :=
    ⟨mem_univ _, fun _ ↦ uniform01_moment_rhs.le⟩
  exact ⟨μ, Set.univ, y, u, ε, 0, hprob, uniform01_nullSingleton, hε, hy, hmb,
    isChanceConstrainedFeasible_of_isMomentBoundingFeasible
      (fun i ↦ ⟨(hε i).1, (hε i).2.le⟩) hy hmb⟩

/-- **Strict conservatism of moment bounding**: on a continuous probability space, a design can be
feasible for `IsChanceConstrainedFeasible` while failing `IsMomentBoundingFeasible`. -/
theorem exists_chanceConstrained_not_momentBounding :
    ∃ (μ : Measure ℝ) (Xset : Set ℝ) (y : Fin 1 → ℝ → ℝ → ℝ) (u ε : Fin 1 → ℝ) (x : ℝ),
      IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ (∀ i, ε i ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ i, MemLp (y i x) 2 μ) ∧ IsChanceConstrainedFeasible μ Xset y u ε x ∧
        ¬ IsMomentBoundingFeasible μ Xset y u ε x := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let y : Fin 1 → ℝ → ℝ → ℝ := fun _ _ ξ ↦ ξ
  let u : Fin 1 → ℝ := fun _ ↦ 4 / 5
  let ε : Fin 1 → ℝ := fun _ ↦ 1 / 4
  have hcc : IsChanceConstrainedFeasible μ Set.univ y u ε 0 := by
    refine ⟨mem_univ _, fun _ ↦ ?_⟩
    have hcdf : μ.real {ξ : ℝ | ξ ≤ 4 / 5} = 4 / 5 := by
      have hset : {ξ : ℝ | ξ ≤ (4 / 5 : ℝ)} = Set.Iic (4 / 5 : ℝ) := rfl
      rw [hset, ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one (4 / 5)]
      norm_num
    dsimp [y, u, ε]; rw [hcdf]; norm_num
  have hnmb : ¬ IsMomentBoundingFeasible μ Set.univ y u ε 0 := by
    rintro ⟨_, h⟩
    have h0 := h 0; dsimp [y, u, ε] at h0; rw [uniform01_moment_rhs] at h0; norm_num at h0
  exact ⟨μ, Set.univ, y, u, ε, 0, hprob, uniform01_nullSingleton,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ uniform01_memLp_id, hcc, hnmb⟩
end MomentBounding

/-! ### Empirical constraint indicators and chance-constraint gaps -/

section EmpiricalGaps
variable {X Ξ : Type*} {n N : ℕ}

/-- Pointwise indicator for the `i`-th individual constraint `y i x ξ ≤ u i`. -/
noncomputable def indivIndicator (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : X) (ξ : Ξ) : ℝ := by
  classical exact if y i x ξ ≤ u i then 1 else 0

/-- Definitional formula for `indivIndicator`. -/
theorem indivIndicator_def (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : X) (ξ : Ξ) :
    indivIndicator y u i x ξ = (by classical exact if y i x ξ ≤ u i then 1 else 0) := rfl

/-- Evaluation of `indivIndicator` when `y i x ξ ≤ u i`. -/
@[simp] theorem indivIndicator_of_le {y : Fin n → X → Ξ → ℝ} {u : Fin n → ℝ} {i : Fin n}
    {x : X} {ξ : Ξ} (h : y i x ξ ≤ u i) : indivIndicator y u i x ξ = 1 := by
  classical simp [indivIndicator_def, h]

/-- Evaluation of `indivIndicator` when `u i < y i x ξ`. -/
@[simp] theorem indivIndicator_of_gt {y : Fin n → X → Ξ → ℝ} {u : Fin n → ℝ} {i : Fin n}
    {x : X} {ξ : Ξ} (h : u i < y i x ξ) : indivIndicator y u i x ξ = 0 := by
  classical simp [indivIndicator_def, not_le.mpr h]

/-- Nonnegativity of `indivIndicator`. -/
theorem indivIndicator_nonneg (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : X) (ξ : Ξ) : 0 ≤ indivIndicator y u i x ξ := by
  by_cases h : y i x ξ ≤ u i <;> [simp [h]; simp [not_le.mp h]]

/-- Upper bound `indivIndicator ≤ 1`. -/
theorem indivIndicator_le_one (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : X) (ξ : Ξ) : indivIndicator y u i x ξ ≤ 1 := by
  by_cases h : y i x ξ ≤ u i <;> [simp [h]; simp [not_le.mp h]]

/-- The joint yield indicator is dominated pointwise by each individual constraint indicator. -/
theorem yieldIndicator_le_indivIndicator (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : X) (ξ : Ξ) : yieldIndicator y u x ξ ≤ indivIndicator y u i x ξ := by
  by_cases h : ∀ j : Fin n, y j x ξ ≤ u j
  · rw [yieldIndicator_of_forall h, indivIndicator_of_le (h i)]
  · rw [yieldIndicator_of_not_forall h]; exact indivIndicator_nonneg y u i x ξ

/-- Empirical individual success rate across `N` realizations (`0` when `N = 0`). -/
noncomputable def indivSuccessRate (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (samples : Fin N → Ξ)
    (i : Fin n) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, indivIndicator y u i x (samples j)

/-- Definitional formula for `indivSuccessRate`. -/
theorem indivSuccessRate_def (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (samples : Fin N → Ξ)
    (i : Fin n) (x : X) :
    indivSuccessRate y u samples i x =
      (N : ℝ)⁻¹ * ∑ j : Fin N, indivIndicator y u i x (samples j) := rfl

/-- At `N = 0` samples, `indivSuccessRate` vanishes by totalization. -/
@[simp, grind =] theorem indivSuccessRate_zero (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (samples : Fin 0 → Ξ) (i : Fin n) (x : X) : indivSuccessRate y u samples i x = 0 := by
  simp [indivSuccessRate_def]

/-- Nonnegativity of `indivSuccessRate`. -/
theorem indivSuccessRate_nonneg (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (samples : Fin N → Ξ)
    (i : Fin n) (x : X) : 0 ≤ indivSuccessRate y u samples i x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ indivIndicator_nonneg y u i x (samples j))

/-- Upper bound `indivSuccessRate ≤ 1`. -/
theorem indivSuccessRate_le_one (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ) (samples : Fin N → Ξ)
    (i : Fin n) (x : X) : indivSuccessRate y u samples i x ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦
      indivIndicator_le_one y u i x (samples j)).trans_eq (by simp))
      (inv_nonneg.mpr hN'.le)).trans_eq (inv_mul_cancel₀ hN'.ne')

/-- Bridge relating `ChanceConstrained.sampleJCCRate` to `indivSuccessRate` for each metric `i`. -/
theorem sampleJCCRate_le_indivSuccessRate (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (samples : Fin N → Ξ) (i : Fin n) (x : X) :
    ChanceConstrained.sampleJCCRate (fun j x' ξ ↦ y j x' ξ - u j) x samples ≤
      indivSuccessRate y u samples i x := by
  rw [ChanceConstrained.sampleJCCRate_def, indivSuccessRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [← yieldIndicator_eq_indicator_jointSatisfiedEvent]
  exact yieldIndicator_le_indivIndicator y u i x (samples j)

/-- Equivalence between `indivSuccessRate` and `ChanceConstrained.sampleJCCRate` on `Fin 1`. -/
theorem indivSuccessRate_eq_sampleJCCRate_fin_one (y : Fin n → X → Ξ → ℝ) (u : Fin n → ℝ)
    (samples : Fin N → Ξ) (i : Fin n) (x : X) :
    indivSuccessRate y u samples i x =
      ChanceConstrained.sampleJCCRate (fun (_ : Fin 1) x' ξ ↦ y i x' ξ - u i) x samples := by
  rw [indivSuccessRate_def, ChanceConstrained.sampleJCCRate_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases h : y i x (samples j) ≤ u i
  · have hmem : samples j ∈ ChanceConstrained.jointSatisfiedEvent
        (fun (_ : Fin 1) x' ξ ↦ y i x' ξ - u i) x := by
      rw [ChanceConstrained.mem_jointSatisfiedEvent_iff,
        ChanceConstrained.jointSatisfied_fin_one_iff]
      exact sub_nonpos.mpr h
    rw [indivIndicator_of_le h, Set.indicator_of_mem hmem, Pi.one_apply]
  · have hnmem : samples j ∉ ChanceConstrained.jointSatisfiedEvent
        (fun (_ : Fin 1) x' ξ ↦ y i x' ξ - u i) x := by
      rw [ChanceConstrained.mem_jointSatisfiedEvent_iff,
        ChanceConstrained.jointSatisfied_fin_one_iff]
      exact fun hs ↦ h (sub_nonpos.mp hs)
    rw [indivIndicator_of_gt (not_le.mp h), Set.indicator_of_notMem hnmem]

/-- Relative gap `(Y_i - (1 - ε_i)) / (1 - ε_i)` of the `i`-th individual chance constraint. -/
noncomputable def constraintGap (Y_i ε_i : ℝ) : ℝ := (Y_i - (1 - ε_i)) / (1 - ε_i)

/-- Definitional formula for `constraintGap`. -/
theorem constraintGap_def (Y_i ε_i : ℝ) :
    constraintGap Y_i ε_i = (Y_i - (1 - ε_i)) / (1 - ε_i) := rfl

/-- Nonnegativity of `constraintGap` whenever `ε_i < 1` and `1 - ε_i ≤ Y_i`. -/
theorem constraintGap_nonneg_of_feasible {Y_i ε_i : ℝ} (hε : ε_i < 1) (hfeas : 1 - ε_i ≤ Y_i) :
    0 ≤ constraintGap Y_i ε_i := by
  rw [constraintGap_def]; exact div_nonneg (sub_nonneg.mpr hfeas) (sub_pos.mpr hε).le

/-- Equivalence characterizing `0 ≤ constraintGap Y_i ε_i` when `ε_i < 1`. -/
theorem constraintGap_nonneg_iff {Y_i ε_i : ℝ} (hε : ε_i < 1) :
    0 ≤ constraintGap Y_i ε_i ↔ 1 - ε_i ≤ Y_i := by
  rw [constraintGap_def, div_nonneg_iff]
  have hpos : 0 < 1 - ε_i := sub_pos.mpr hε
  exact ⟨fun h ↦ by rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> [exact sub_nonneg.mp hnum; linarith],
    fun hfeas ↦ Or.inl ⟨sub_nonneg.mpr hfeas, hpos.le⟩⟩

/-- Sample joint chance feasibility at risk level `ε₀ < 1` implies nonnegativity of every
individual constraint gap `constraintGap (indivSuccessRate y u samples i x) ε₀`. -/
theorem constraintGap_indivSuccessRate_nonneg_of_isSampleJCCFeasible (y : Fin n → X → Ξ → ℝ)
    (u : Fin n → ℝ) (samples : Fin N → Ξ) {ε₀ : ℝ} (hε : ε₀ < 1) (x : X)
    (hfeas : ChanceConstrained.IsSampleJCCFeasible (fun j x' ξ ↦ y j x' ξ - u j) samples ε₀ x)
    (i : Fin n) :
    0 ≤ constraintGap (indivSuccessRate y u samples i x) ε₀ := by
  rw [ChanceConstrained.isSampleJCCFeasible_iff] at hfeas
  exact constraintGap_nonneg_of_feasible hε
    (hfeas.trans (sampleJCCRate_le_indivSuccessRate y u samples i x))
end EmpiricalGaps

end Papers.arxiv_2107_12593
