module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteTotalVariation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Local Dependence Structures and Bound Factors for Negative Binomial Approximation

This module defines the local dependence structure, neighborhood partial sums, conditional
unit-shift total variation distance, and the first- and second-order bound factors from Sections 1
and 3 of Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*.

## Main definitions

* `Papers.arxiv_2105_07191.IsLocallyDependentFamily`: local dependence neighborhood structure
  `i ∈ A_i ⊆ B_i ⊆ J` with `ζ_i` independent of `{ζ_j}_{j ∈ J \ A_i}` and `{ζ_j}_{j ∈ A_i}`
  independent of `{ζ_j}_{j ∈ J \ B_i}`.
* `Papers.arxiv_2105_07191.subsetSum`, `Papers.arxiv_2105_07191.totalSum`,
  `Papers.arxiv_2105_07191.leaveASum`, `Papers.arxiv_2105_07191.leaveBSum`: partial sums
  over neighborhoods and their complements.
* `Papers.arxiv_2105_07191.condUnitShiftTvDistAt` and
  `Papers.arxiv_2105_07191.condUnitShiftTvDist`: the conditional unit-shift total variation
  distance `𝒟(V | X) = 2 d_{TV}(ℒ(V | X), ℒ(V | X) + 1)`.
* `Papers.arxiv_2105_07191.localDepMeanFactor`: first-order local dependence factor `U_J`
  under mean matching.
* `Papers.arxiv_2105_07191.localDepMeanVarFactor`: second-order local dependence factor `U_J`
  under mean and variance matching.

## Main results

* `Papers.arxiv_2105_07191.condUnitShiftTvDistAt_le_two`,
  `Papers.arxiv_2105_07191.condUnitShiftTvDist_le_two`,
  `Papers.arxiv_2105_07191.condUnitShiftTvDistAt_eq_of_fiber_add`: bounds and fiber-shift
  invariance of conditional unit-shift total variation distance.
* `Papers.arxiv_2105_07191.localDepMeanFactor_nonneg` and
  `Papers.arxiv_2105_07191.localDepMeanVarFactor_nonneg`: non-negativity of the bound factors.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 1 and
  Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Locally dependent family and neighborhood sums -/

/-- A collection `{ζ_i}_{i ∈ J}` of `ℕ`-valued random variables is locally dependent with
neighborhoods `i ∈ A i ⊆ B i ⊆ J` if `ζ i` is independent of `{ζ_j}_{j ∈ J \ A i}` and
`{ζ_j}_{j ∈ A i}` is independent of `{ζ_j}_{j ∈ J \ B i}`. -/
structure IsLocallyDependentFamily {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (A B : ι → Finset ι) (ζ : ι → Ω → ℕ) : Prop where
  measurable : ∀ i ∈ J, Measurable (ζ i)
  mem_A : ∀ i ∈ J, i ∈ A i
  A_subset_B : ∀ i ∈ J, A i ⊆ B i
  B_subset_J : ∀ i ∈ J, B i ⊆ J
  indep_A : ∀ i ∈ J,
    ProbabilityTheory.IndepFun (ζ i) (fun ω (j : {j // j ∈ J \ A i}) ↦ ζ j.1 ω) P
  indep_B : ∀ i ∈ J,
    ProbabilityTheory.IndepFun (fun ω (j : {j // j ∈ A i}) ↦ ζ j.1 ω)
      (fun ω (j : {j // j ∈ J \ B i}) ↦ ζ j.1 ω) P

/-- Partial sum `ζ_s(ω) = ∑_{i ∈ s} ζ_i(ω)` over a finite index set `s`. -/
def subsetSum {ι Ω : Type*} (s : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ s, ζ i ω

/-- Definitional unfolding of `subsetSum`. -/
theorem subsetSum_def {ι Ω : Type*} (s : Finset ι) (ζ : ι → Ω → ℕ) :
    subsetSum s ζ = fun ω ↦ ∑ i ∈ s, ζ i ω := by
  rfl

/-- Evaluation of `subsetSum` at a point `ω`. -/
@[simp]
theorem subsetSum_apply {ι Ω : Type*} (s : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) :
    subsetSum s ζ ω = ∑ i ∈ s, ζ i ω := by
  rfl

/-- Total sum `V(ω) = ∑_{i ∈ J} ζ_i(ω)` over the index set `J`. -/
def totalSum {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) : ℕ :=
  subsetSum J ζ ω

/-- Definitional unfolding of `totalSum`. -/
theorem totalSum_def {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) :
    totalSum J ζ = subsetSum J ζ := by
  rfl

/-- Evaluation of `totalSum` at a point `ω`. -/
@[simp]
theorem totalSum_apply {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) :
    totalSum J ζ ω = ∑ i ∈ J, ζ i ω := by
  rfl

/-- Leave-`A_i`-out sum `V_i(ω) = ∑_{j ∈ J \ A i} ζ_j(ω)`. -/
def leaveASum {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (A : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) (ω : Ω) : ℕ :=
  subsetSum (J \ A i) ζ ω

/-- Definitional unfolding of `leaveASum`. -/
theorem leaveASum_def {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (A : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) :
    leaveASum J A ζ i = subsetSum (J \ A i) ζ := by
  rfl

/-- Evaluation of `leaveASum` at a point `ω`. -/
@[simp]
theorem leaveASum_apply {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (A : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) (ω : Ω) :
    leaveASum J A ζ i ω = ∑ j ∈ J \ A i, ζ j ω := by
  rfl

/-- Leave-`B_i`-out sum `V_i^*(ω) = ∑_{j ∈ J \ B i} ζ_j(ω)`. -/
def leaveBSum {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (B : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) (ω : Ω) : ℕ :=
  subsetSum (J \ B i) ζ ω

/-- Definitional unfolding of `leaveBSum`. -/
theorem leaveBSum_def {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (B : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) :
    leaveBSum J B ζ i = subsetSum (J \ B i) ζ := by
  rfl

/-- Evaluation of `leaveBSum` at a point `ω`. -/
@[simp]
theorem leaveBSum_apply {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (B : ι → Finset ι)
    (ζ : ι → Ω → ℕ) (i : ι) (ω : Ω) :
    leaveBSum J B ζ i ω = ∑ j ∈ J \ B i, ζ j ω := by
  rfl

/-- Measurability of `subsetSum s ζ` when each `ζ j` (`j ∈ s`) is measurable. -/
theorem measurable_subsetSum {ι Ω : Type*} [MeasurableSpace Ω] {s : Finset ι}
    {ζ : ι → Ω → ℕ} (hζ : ∀ i ∈ s, Measurable (ζ i)) :
    Measurable (subsetSum s ζ) := by
  classical
  rw [subsetSum_def]
  exact Finset.measurable_sum s hζ

/-- Monotonicity of `subsetSum` under set inclusion. -/
theorem subsetSum_le_subsetSum {ι Ω : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (ζ : ι → Ω → ℕ) (ω : Ω) :
    subsetSum s ζ ω ≤ subsetSum t ζ ω :=
  Finset.sum_le_sum_of_subset hst

/-- Lower bound on `subsetSum s ζ ω` by any individual summand `ζ i ω` with `i ∈ s`. -/
theorem le_subsetSum_of_mem {ι Ω : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (ζ : ι → Ω → ℕ) (ω : Ω) :
    ζ i ω ≤ subsetSum s ζ ω := by
  rw [subsetSum_apply]
  exact Finset.single_le_sum (f := fun j ↦ ζ j ω) (fun _ _ ↦ Nat.zero_le _) hi

/-- Decomposition `totalSum J ζ ω = leaveASum J A ζ i ω + subsetSum (A i) ζ ω` when
`A i ⊆ J`. -/
theorem totalSum_eq_leaveASum_add {ι Ω : Type*} [DecidableEq ι] {J : Finset ι}
    {A : ι → Finset ι} (hAJ : ∀ i ∈ J, A i ⊆ J) (ζ : ι → Ω → ℕ) {i : ι} (hi : i ∈ J)
    (ω : Ω) :
    totalSum J ζ ω = leaveASum J A ζ i ω + subsetSum (A i) ζ ω := by
  simp only [totalSum_apply, leaveASum_apply, subsetSum_apply]
  exact (Finset.sum_sdiff (hAJ i hi)).symm

/-- Decomposition `totalSum J ζ ω = leaveBSum J B ζ i ω + subsetSum (B i) ζ ω` when
`B i ⊆ J`. -/
theorem totalSum_eq_leaveBSum_add {ι Ω : Type*} [DecidableEq ι] {J : Finset ι}
    {B : ι → Finset ι} (hBJ : ∀ i ∈ J, B i ⊆ J) (ζ : ι → Ω → ℕ) {i : ι} (hi : i ∈ J)
    (ω : Ω) :
    totalSum J ζ ω = leaveBSum J B ζ i ω + subsetSum (B i) ζ ω := by
  simp only [totalSum_apply, leaveBSum_apply, subsetSum_apply]
  exact (Finset.sum_sdiff (hBJ i hi)).symm

/-- Independence of `ζ i` and `leaveASum J A ζ i` for a locally dependent family. -/
theorem indep_ζ_leaveASum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {A B : ι → Finset ι} {ζ : ι → Ω → ℕ}
    (hld : IsLocallyDependentFamily P J A B ζ) {i : ι} (hi : i ∈ J) :
    ProbabilityTheory.IndepFun (ζ i) (leaveASum J A ζ i) P := by
  let ψ : ({j // j ∈ J \ A i} → ℕ) → ℕ := fun f ↦ ∑ j : {j // j ∈ J \ A i}, f j
  have hcomp : leaveASum J A ζ i = ψ ∘ (fun ω (j : {j // j ∈ J \ A i}) ↦ ζ j.1 ω) := by
    funext ω
    simp only [ψ, leaveASum_apply, Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (J \ A i) fun j ↦ ζ j ω).symm
  rw [hcomp]
  exact (hld.indep_A i hi).comp measurable_id Measurable.of_discrete

/-- Independence of `subsetSum (A i) ζ` and `leaveBSum J B ζ i` for a locally dependent
family. -/
theorem indep_subsetSumA_leaveBSum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {A B : ι → Finset ι} {ζ : ι → Ω → ℕ}
    (hld : IsLocallyDependentFamily P J A B ζ) {i : ι} (hi : i ∈ J) :
    ProbabilityTheory.IndepFun (subsetSum (A i) ζ) (leaveBSum J B ζ i) P := by
  let φ : ({j // j ∈ A i} → ℕ) → ℕ := fun f ↦ ∑ j : {j // j ∈ A i}, f j
  let ψ : ({j // j ∈ J \ B i} → ℕ) → ℕ := fun f ↦ ∑ j : {j // j ∈ J \ B i}, f j
  have h1 : subsetSum (A i) ζ = φ ∘ (fun ω (j : {j // j ∈ A i}) ↦ ζ j.1 ω) := by
    funext ω
    simp only [φ, subsetSum_apply, Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (A i) fun j ↦ ζ j ω).symm
  have h2 : leaveBSum J B ζ i = ψ ∘ (fun ω (j : {j // j ∈ J \ B i}) ↦ ζ j.1 ω) := by
    funext ω
    simp only [ψ, leaveBSum_apply, Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (J \ B i) fun j ↦ ζ j ω).symm
  rw [h1, h2]
  exact (hld.indep_B i hi).comp Measurable.of_discrete Measurable.of_discrete

/-- Joint independence of `(ζ i, subsetSum (A i) ζ)` and `leaveBSum J B ζ i` for a locally
dependent family. -/
theorem indep_prod_ζ_A_leaveBSum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {A B : ι → Finset ι} {ζ : ι → Ω → ℕ}
    (hld : IsLocallyDependentFamily P J A B ζ) {i : ι} (hi : i ∈ J) :
    ProbabilityTheory.IndepFun (fun ω ↦ (ζ i ω, subsetSum (A i) ζ ω))
      (leaveBSum J B ζ i) P := by
  let φ : ({j // j ∈ A i} → ℕ) → ℕ × ℕ :=
    fun f ↦ (f ⟨i, hld.mem_A i hi⟩, ∑ j : {j // j ∈ A i}, f j)
  let ψ : ({j // j ∈ J \ B i} → ℕ) → ℕ := fun f ↦ ∑ j : {j // j ∈ J \ B i}, f j
  have h1 : (fun ω ↦ (ζ i ω, subsetSum (A i) ζ ω)) =
      φ ∘ (fun ω (j : {j // j ∈ A i}) ↦ ζ j.1 ω) := by
    funext ω
    simp only [φ, subsetSum_apply, Function.comp_apply, Finset.univ_eq_attach, Prod.mk.injEq,
      true_and]
    exact (Finset.sum_attach (A i) fun j ↦ ζ j ω).symm
  have h2 : leaveBSum J B ζ i = ψ ∘ (fun ω (j : {j // j ∈ J \ B i}) ↦ ζ j.1 ω) := by
    funext ω
    simp only [ψ, leaveBSum_apply, Function.comp_apply, Finset.univ_eq_attach]
    exact (Finset.sum_attach (J \ B i) fun j ↦ ζ j ω).symm
  rw [h1, h2]
  exact (hld.indep_B i hi).comp Measurable.of_discrete Measurable.of_discrete

/-! ### Conditional unit-shift total variation distance -/

/-- The conditional unit-shift total variation distance `𝒟(V | X = x)` given the event
`{ω' | X ω' = x}`, defined as `unitShiftTvDist ((P[| {ω' | X ω' = x}]).map V)`. -/
def condUnitShiftTvDistAt {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (x : α) : ℝ :=
  ProbabilityTheory.unitShiftTvDist ((ProbabilityTheory.cond P {ω' | X ω' = x}).map V)

/-- Definitional unfolding of `condUnitShiftTvDistAt`. -/
theorem condUnitShiftTvDistAt_def {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (x : α) :
    condUnitShiftTvDistAt P V X x =
      ProbabilityTheory.unitShiftTvDist ((ProbabilityTheory.cond P {ω' | X ω' = x}).map V) := by
  rfl

/-- The random conditional unit-shift total variation distance `𝒟(V | X)(ω) = 𝒟(V | X = X ω)`. -/
def condUnitShiftTvDist {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (ω : Ω) : ℝ :=
  condUnitShiftTvDistAt P V X (X ω)

/-- Definitional unfolding of `condUnitShiftTvDist`. -/
theorem condUnitShiftTvDist_def {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) :
    condUnitShiftTvDist P V X = fun ω ↦ condUnitShiftTvDistAt P V X (X ω) := by
  rfl

/-- Evaluation of `condUnitShiftTvDist` at a point `ω`. -/
@[simp]
theorem condUnitShiftTvDist_apply {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (ω : Ω) :
    condUnitShiftTvDist P V X ω = condUnitShiftTvDistAt P V X (X ω) := by
  rfl

/-- `condUnitShiftTvDistAt` is always non-negative. -/
theorem condUnitShiftTvDistAt_nonneg {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (x : α) :
    0 ≤ condUnitShiftTvDistAt P V X x :=
  ProbabilityTheory.unitShiftTvDist_nonneg _

/-- `condUnitShiftTvDist` is always non-negative. -/
theorem condUnitShiftTvDist_nonneg {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → ℕ) (X : Ω → α) (ω : Ω) :
    0 ≤ condUnitShiftTvDist P V X ω :=
  condUnitShiftTvDistAt_nonneg P V X (X ω)

/-- For a probability measure `P`, `condUnitShiftTvDistAt P V X x ≤ 2`. -/
theorem condUnitShiftTvDistAt_le_two {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → ℕ) (X : Ω → α) (x : α) :
    condUnitShiftTvDistAt P V X x ≤ 2 := by
  rw [condUnitShiftTvDistAt_def]
  let s : Set Ω := {ω' | X ω' = x}
  by_cases hs : P s = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hs, Measure.map_zero,
      ProbabilityTheory.unitShiftTvDist_def]
    calc
      tvDist (0 : Measure ℕ) ((0 : Measure ℕ).map (· + 1)) ≤
          (0 : Measure ℕ).real Set.univ + ((0 : Measure ℕ).map (· + 1)).real Set.univ :=
        tvDist_le_add
      _ = 0 := by simp
      _ ≤ 2 := by norm_num
  · have hcond_prob : IsProbabilityMeasure (ProbabilityTheory.cond P s) :=
      ProbabilityTheory.cond_isProbabilityMeasure hs
    have hmap_prob : IsProbabilityMeasure ((ProbabilityTheory.cond P s).map V) := by
      refine ⟨?_⟩
      by_cases hV : AEMeasurable V (ProbabilityTheory.cond P s)
      · rw [Measure.map_apply_of_aemeasurable hV MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      · classical
        rw [Measure.map_def]
        simp [hV, IsProbabilityMeasure.ne_zero]
    exact ProbabilityTheory.unitShiftTvDist_le_two ((ProbabilityTheory.cond P s).map V)

/-- For a probability measure `P`, `condUnitShiftTvDist P V X ω ≤ 2`. -/
theorem condUnitShiftTvDist_le_two {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → ℕ) (X : Ω → α) (ω : Ω) :
    condUnitShiftTvDist P V X ω ≤ 2 :=
  condUnitShiftTvDistAt_le_two P V X (X ω)

/-- Fiber-shift invariance: if `V ω' = U ω' + c` whenever `X ω' = x`, then the conditional
unit-shift total variation distance of `U` given `X = x` equals `condUnitShiftTvDistAt P V X x`. -/
theorem condUnitShiftTvDistAt_eq_of_fiber_add {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure Ω) {V U : Ω → ℕ} {X : Ω → α} {x : α} {c : ℕ}
    (hUm : Measurable U) (hXm : Measurable X)
    (hadd : ∀ ω', X ω' = x → V ω' = U ω' + c) :
    ProbabilityTheory.unitShiftTvDist ((ProbabilityTheory.cond P {ω' | X ω' = x}).map U) =
      condUnitShiftTvDistAt P V X x := by
  have hmem : ∀ᵐ ω' ∂(ProbabilityTheory.cond P {ω' | X ω' = x}), X ω' = x :=
    ProbabilityTheory.ae_cond_mem (hXm (measurableSet_singleton x))
  have hae : V =ᵐ[ProbabilityTheory.cond P {ω' | X ω' = x}] fun ω' ↦ U ω' + c :=
    hmem.mono fun ω' hω' ↦ hadd ω' hω'
  rw [condUnitShiftTvDistAt_def, Measure.map_congr hae]
  have hcomp : (fun ω' ↦ U ω' + c) = (· + c) ∘ U := rfl
  rw [hcomp, ← Measure.map_map measurable_from_top hUm,
    ProbabilityTheory.unitShiftTvDist_map_add_const]

/-! ### Local dependence bound factors -/

/-- The first-order local dependence bound factor `U_J` under mean matching. -/
def localDepMeanFactor {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (A : ι → Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ J,
    (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
      (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) +
      ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P)

/-- Definitional unfolding of `localDepMeanFactor`. -/
theorem localDepMeanFactor_def {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (A : ι → Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) :
    localDepMeanFactor P J A ζ p =
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
          (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) +
          ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P) := by
  rfl

/-- The second-order local dependence bound factor `U_J` from Theorem 3.1 under mean and
variance matching, weighted by the conditional unit-shift total variation distances
`𝒟(V | ζ_{A_i}, ζ_{B_i})`, `𝒟(V | ζ_i, ζ_{A_i}, ζ_{B_i})`, and `𝒟(V | ζ_{B_i})`. -/
def localDepMeanVarFactor {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (A B : ι → Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) : ℝ :=
  let q := 1 - p
  p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
    (∫ ω, (subsetSum (A i) ζ ω : ℝ) *
      (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
      condUnitShiftTvDist P (totalSum J ζ)
        (fun ω' ↦ (subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) +
  q * ∑ i ∈ J,
    (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) *
      (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
      condUnitShiftTvDist P (totalSum J ζ)
        (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) +
  ∑ i ∈ J,
    |p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
      q * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
      ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P| *
    (∫ ω, (subsetSum (B i) ζ ω : ℝ) *
      condUnitShiftTvDist P (totalSum J ζ) (subsetSum (B i) ζ) ω ∂P) +
  ∑ i ∈ J,
    (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) *
      (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 2) *
      condUnitShiftTvDist P (totalSum J ζ)
        (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P)

/-- Definitional unfolding of `localDepMeanVarFactor`. -/
theorem localDepMeanVarFactor_def {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (A B : ι → Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) :
    localDepMeanVarFactor P J A B ζ p =
      let q := 1 - p
      p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
        (∫ ω, (subsetSum (A i) ζ ω : ℝ) *
          (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
          condUnitShiftTvDist P (totalSum J ζ)
            (fun ω' ↦ (subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) +
      q * ∑ i ∈ J,
        (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) *
          (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
          condUnitShiftTvDist P (totalSum J ζ)
            (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) +
      ∑ i ∈ J,
        |p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
          q * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
          ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P| *
        (∫ ω, (subsetSum (B i) ζ ω : ℝ) *
          condUnitShiftTvDist P (totalSum J ζ) (subsetSum (B i) ζ) ω ∂P) +
      ∑ i ∈ J,
        (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) *
          (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 2) *
          condUnitShiftTvDist P (totalSum J ζ)
            (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) := by
  rfl

private lemma natCast_mul_sub_one_eq {x a : ℕ} (hxa : x ≤ a) :
    (x : ℝ) * ((a - 1 : ℕ) : ℝ) = (x : ℝ) * ((a : ℝ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
  · have hx0 : x = 0 := Nat.le_zero.mp hxa
    subst hx0; simp
  · rw [Nat.cast_sub ha_pos]; push_cast; ring

private lemma quad_AB_nonneg {a b : ℕ} (hab : a ≤ b) :
    0 ≤ (a : ℝ) * (2 * (b : ℝ) - (a : ℝ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
  · simp
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith

private lemma quad_xAB_nonneg {x a b : ℕ} (hxa : x ≤ a) (hab : a ≤ b) :
    0 ≤ (x : ℝ) * ((a : ℝ) - 1) * (2 * (b : ℝ) - (a : ℝ) - 2) := by
  by_cases ha1 : a ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with rfl | rfl
    · have hx0 : x = 0 := Nat.le_zero.mp hxa
      subst hx0; simp
    · simp
  · have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    exact mul_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)

/-- Non-negativity of `localDepMeanFactor` for `0 ≤ p ≤ 1` under neighborhood containment
`i ∈ A i`. -/
theorem localDepMeanFactor_nonneg {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {A : ι → Finset ι} {ζ : ι → Ω → ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmem : ∀ i ∈ J, i ∈ A i) :
    0 ≤ localDepMeanFactor P J A ζ p := by
  rw [localDepMeanFactor_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have h1 : 0 ≤ p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) :=
    mul_nonneg (mul_nonneg hp0 (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have h2 : 0 ≤ (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) :=
    mul_nonneg (sub_nonneg.mpr hp1) (integral_nonneg fun _ ↦ by positivity)
  have h3 : 0 ≤ ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    rw [← natCast_mul_sub_one_eq (le_subsetSum_of_mem (hmem i hi) ζ ω)]
    positivity
  linarith

/-- Non-negativity of `localDepMeanVarFactor` for `0 ≤ p ≤ 1` under neighborhood containment
`i ∈ A i ⊆ B i`. -/
theorem localDepMeanVarFactor_nonneg {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {A B : ι → Finset ι} {ζ : ι → Ω → ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmem : ∀ i ∈ J, i ∈ A i) (hAB : ∀ i ∈ J, A i ⊆ B i) :
    0 ≤ localDepMeanVarFactor P J A B ζ p := by
  rw [localDepMeanVarFactor_def]
  dsimp only
  have ht1 : 0 ≤ p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
      (∫ ω, (subsetSum (A i) ζ ω : ℝ) *
        (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
        condUnitShiftTvDist P (totalSum J ζ)
          (fun ω' ↦ (subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) :=
    mul_nonneg hp0 (Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (integral_nonneg fun ω ↦ mul_nonneg
        (quad_AB_nonneg (subsetSum_le_subsetSum (hAB i hi) ζ ω))
        (condUnitShiftTvDist_nonneg _ _ _ _)))
  have ht2 : 0 ≤ (1 - p) * ∑ i ∈ J,
      (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) *
        (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) *
        condUnitShiftTvDist P (totalSum J ζ)
          (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) := by
    refine mul_nonneg (sub_nonneg.mpr hp1) (Finset.sum_nonneg fun i hi ↦ integral_nonneg fun ω ↦ ?_)
    have hq := quad_AB_nonneg (subsetSum_le_subsetSum (hAB i hi) ζ ω)
    have hassoc : (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) *
        (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1) =
        (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) *
          (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 1)) := by ring
    rw [hassoc]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) (condUnitShiftTvDist_nonneg _ _ _ _)
  have ht3 : 0 ≤ ∑ i ∈ J,
      |p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, (subsetSum (A i) ζ ω : ℝ) ∂P) +
        (1 - p) * (∫ ω, (ζ i ω : ℝ) * (subsetSum (A i) ζ ω : ℝ) ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) ∂P| *
      (∫ ω, (subsetSum (B i) ζ ω : ℝ) *
        condUnitShiftTvDist P (totalSum J ζ) (subsetSum (B i) ζ) ω ∂P) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
      (integral_nonneg fun _ ↦
        mul_nonneg (Nat.cast_nonneg _) (condUnitShiftTvDist_nonneg _ _ _ _))
  have ht4 : 0 ≤ ∑ i ∈ J,
      (∫ ω, (ζ i ω : ℝ) * ((subsetSum (A i) ζ ω : ℝ) - 1) *
        (2 * (subsetSum (B i) ζ ω : ℝ) - (subsetSum (A i) ζ ω : ℝ) - 2) *
        condUnitShiftTvDist P (totalSum J ζ)
          (fun ω' ↦ (ζ i ω', subsetSum (A i) ζ ω', subsetSum (B i) ζ ω')) ω ∂P) :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg fun ω ↦ mul_nonneg
      (quad_xAB_nonneg (le_subsetSum_of_mem (hmem i hi) ζ ω)
        (subsetSum_le_subsetSum (hAB i hi) ζ ω))
      (condUnitShiftTvDist_nonneg _ _ _ _)
  linarith

end Papers.arxiv_2105_07191
end
