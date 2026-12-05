module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Test Function Families and General $F$- and $S$-Topologies on Probability Measures

Foundational test function families on a topological or measurable space and general
function-induced ($F$-) and event-induced ($S$-) topologies on `MeasureTheory.ProbabilityMeasure`
for Liangang Ma's *Topological description of the Borel probability space* (`arXiv:2101.09702`).

## Main declarations

- **Test function families**: `continuousRealSet`, `boundedContinuousRealSet`,
  `zeroAtInftyRealSet`, `compactSupportRealSet`, `boundedSupportRealSet`,
  `boundedMeasurableRealSet`, `unitIntervalMeasurableRealSet`; characterizations
  `mem_boundedContinuousRealSet_iff_exists_boundedContinuousFunction`,
  `mem_zeroAtInftyRealSet_iff_exists_zeroAtInftyContinuousMap`,
  `mem_compactSupportRealSet_iff_exists_compactlySupportedContinuousMap`; inclusions
  `unitIntervalMeasurableRealSet_subset_boundedMeasurableRealSet`,
  `boundedContinuousRealSet_subset_boundedMeasurableRealSet`,
  `compactSupportRealSet_subset_zeroAtInftyRealSet`,
  `zeroAtInftyRealSet_subset_boundedContinuousRealSet`,
  `boundedContinuousRealSet_subset_continuousRealSet`,
  `boundedSupportRealSet_eq_compactSupportRealSet`,
  `boundedSupportRealSet_subset_zeroAtInftyRealSet`,
  `not_boundedSupportRealSet_subset_zeroAtInftyRealSet`, and
  `integrable_of_mem_boundedMeasurableRealSet`.
- **General $F$- and $S$-topologies**: `fNeighborhood`, `fTopology`, `fTopology_eq_induced`,
  `tendsto_fTopology_iff`, `continuous_fTopology_iff`, `regularSpace_fTopology`,
  `fTopology_antitone`, `sNeighborhood`, `sTopology`, `sTopology_eq_induced`,
  `tendsto_sTopology_iff`, `continuous_sTopology_iff`, `regularSpace_sTopology`,
  `sTopology_antitone`, and `fTopology_indicator_eq_sTopology`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (lines 164–192, `\label{eq1}`) and Section 7 (lines 1095–1120).

## Formalization notes

1. **Bounded-support inclusion (`\label{eq1}`, line 185)**: The paper asserts
   `C_{sb}(X) ⊆ C_0(X) ⊆ C_b(X)` without assuming the Heine–Borel property on `X`. Without
   `ProperSpace X`, continuous functions with bounded support need not vanish at infinity or be
   bounded (`not_boundedSupportRealSet_subset_zeroAtInftyRealSet`). Under `[ProperSpace X]`,
   `boundedSupportRealSet_eq_compactSupportRealSet` recovers the inclusion.
2. **Subbasis vs. basis terminology (lines 195, 205, 239, 285, 488, 1101)**: Single-function strips
   form a subbasis (`TopologicalSpace.generateFrom`) rather than a neighborhood basis in general.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal ZeroAtInfty CompactlySupported BoundedContinuousFunction

namespace Papers.arxiv_2101_09702

/-! ### Part A: Test function families -/

section TestFunctionFamilies

/-- The set `C(X)` of continuous real-valued functions on `X`. -/
def continuousRealSet (X : Type*) [TopologicalSpace X] : Set (X → ℝ) := {f | Continuous f}

theorem continuousRealSet_def (X : Type*) [TopologicalSpace X] :
    continuousRealSet X = {f | Continuous f} := rfl

@[simp, grind =]
theorem mem_continuousRealSet_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ continuousRealSet X ↔ Continuous f := Iff.rfl

/-- The set `C_b(X)` of bounded continuous real-valued functions on `X`. -/
def boundedContinuousRealSet (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ Bornology.IsBounded (Set.range f)}

theorem boundedContinuousRealSet_def (X : Type*) [TopologicalSpace X] :
    boundedContinuousRealSet X = {f | Continuous f ∧ Bornology.IsBounded (Set.range f)} := rfl

@[simp, grind =]
theorem mem_boundedContinuousRealSet_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ boundedContinuousRealSet X ↔ Continuous f ∧ Bornology.IsBounded (Set.range f) := Iff.rfl

/-- Equivalence between membership in `boundedContinuousRealSet X` and coercion from `X →ᵇ ℝ`. -/
theorem mem_boundedContinuousRealSet_iff_exists_boundedContinuousFunction
    {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ boundedContinuousRealSet X ↔ ∃ g : X →ᵇ ℝ, (g : X → ℝ) = f := by
  constructor
  · rintro ⟨hf, hbdd⟩
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hbdd
    exact ⟨⟨⟨f, hf⟩, C, hC⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.continuous, g.isBounded_range⟩

/-- The set `C_0(X)` of continuous real-valued functions vanishing at infinity on `X`, defined via
compactness of `f ⁻¹' (Iic (-ε) ∪ Ici ε)` for all `ε > 0`. -/
def zeroAtInftyRealSet (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ ∀ ε : ℝ, 0 < ε → IsCompact (f ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε))}

theorem zeroAtInftyRealSet_def (X : Type*) [TopologicalSpace X] :
    zeroAtInftyRealSet X =
      {f | Continuous f ∧ ∀ ε : ℝ, 0 < ε → IsCompact (f ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε))} := rfl

@[simp, grind =]
theorem mem_zeroAtInftyRealSet_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ zeroAtInftyRealSet X ↔
      Continuous f ∧ ∀ ε : ℝ, 0 < ε → IsCompact (f ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε)) := Iff.rfl

/-- Exact equivalence between `zeroAtInftyRealSet X` and Mathlib's `C₀(X, ℝ)`. -/
theorem mem_zeroAtInftyRealSet_iff_exists_zeroAtInftyContinuousMap
    {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ zeroAtInftyRealSet X ↔ ∃ g : C₀(X, ℝ), (g : X → ℝ) = f := by
  constructor
  · rintro ⟨hf, hcomp⟩
    have hzero : Tendsto f (cocompact X) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hcomp (ε / 2) (half_pos hε)).compl_mem_cocompact] with x hx
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
        not_or, not_le] at hx
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact ⟨⟨⟨f, hf⟩, hzero⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g.continuous, fun ε hε ↦ ?_⟩
    obtain ⟨K, hKc, hKsub⟩ := Filter.mem_cocompact.mp
      ((zero_at_infty g) (Metric.ball_mem_nhds 0 hε))
    have hsub : (g ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε)) ⊆ K := by
      intro x hx
      by_contra hxK
      have hball := hKsub hxK
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hball
      rcases hx with hx | hx <;> linarith [Set.mem_Iic.mp hx, Set.mem_Ici.mp hx]
    exact hKc.of_isClosed_subset ((isClosed_Iic.union isClosed_Ici).preimage g.continuous) hsub

/-- The set `C_{sc}(X)` of compactly supported continuous real-valued functions on `X`. -/
def compactSupportRealSet (X : Type*) [TopologicalSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ HasCompactSupport f}

theorem compactSupportRealSet_def (X : Type*) [TopologicalSpace X] :
    compactSupportRealSet X = {f | Continuous f ∧ HasCompactSupport f} := rfl

@[simp, grind =]
theorem mem_compactSupportRealSet_iff {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ compactSupportRealSet X ↔ Continuous f ∧ HasCompactSupport f := Iff.rfl

/-- Exact equivalence between `compactSupportRealSet X` and Mathlib's `C_c(X, ℝ)`. -/
theorem mem_compactSupportRealSet_iff_exists_compactlySupportedContinuousMap
    {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    f ∈ compactSupportRealSet X ↔ ∃ g : C_c(X, ℝ), (g : X → ℝ) = f :=
  ⟨fun ⟨hf, hc⟩ ↦ ⟨⟨⟨f, hf⟩, hc⟩, rfl⟩,
   fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.continuous, g.hasCompactSupport⟩⟩

/-- The set `C_{sb}(X)` of continuous real-valued functions with bounded topological support on a
pseudo-metric space `X`. -/
def boundedSupportRealSet (X : Type*) [PseudoMetricSpace X] : Set (X → ℝ) :=
  {f | Continuous f ∧ Bornology.IsBounded (tsupport f)}

theorem boundedSupportRealSet_def (X : Type*) [PseudoMetricSpace X] :
    boundedSupportRealSet X = {f | Continuous f ∧ Bornology.IsBounded (tsupport f)} := rfl

@[simp, grind =]
theorem mem_boundedSupportRealSet_iff {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) :
    f ∈ boundedSupportRealSet X ↔ Continuous f ∧ Bornology.IsBounded (tsupport f) := Iff.rfl

/-- The set `M_b(X)` of bounded measurable real-valued functions on `X`. -/
def boundedMeasurableRealSet (X : Type*) [MeasurableSpace X] : Set (X → ℝ) :=
  {f | Measurable f ∧ Bornology.IsBounded (Set.range f)}

theorem boundedMeasurableRealSet_def (X : Type*) [MeasurableSpace X] :
    boundedMeasurableRealSet X = {f | Measurable f ∧ Bornology.IsBounded (Set.range f)} := rfl

@[simp, grind =]
theorem mem_boundedMeasurableRealSet_iff {X : Type*} [MeasurableSpace X] (f : X → ℝ) :
    f ∈ boundedMeasurableRealSet X ↔ Measurable f ∧ Bornology.IsBounded (Set.range f) := Iff.rfl

/-- The set `M_1(X)` of measurable functions from `X` into `[-1, 1]`. -/
def unitIntervalMeasurableRealSet (X : Type*) [MeasurableSpace X] : Set (X → ℝ) :=
  {f | Measurable f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}

theorem unitIntervalMeasurableRealSet_def (X : Type*) [MeasurableSpace X] :
    unitIntervalMeasurableRealSet X = {f | Measurable f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitIntervalMeasurableRealSet_iff {X : Type*} [MeasurableSpace X] (f : X → ℝ) :
    f ∈ unitIntervalMeasurableRealSet X ↔ Measurable f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Every measurable function taking values in `[-1, 1]` is bounded measurable (`M₁ ⊆ M_b`). -/
theorem unitIntervalMeasurableRealSet_subset_boundedMeasurableRealSet
    (X : Type*) [MeasurableSpace X] :
    unitIntervalMeasurableRealSet X ⊆ boundedMeasurableRealSet X := by
  intro f ⟨hm, hIcc⟩
  refine ⟨hm, (Metric.isBounded_Icc (-1 : ℝ) 1).subset ?_⟩
  rintro _ ⟨x, rfl⟩; exact hIcc x

/-- Every bounded continuous function is bounded measurable (`C_b ⊆ M_b`) when open sets are
measurable. -/
theorem boundedContinuousRealSet_subset_boundedMeasurableRealSet
    (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    boundedContinuousRealSet X ⊆ boundedMeasurableRealSet X :=
  fun _ ⟨hc, hbdd⟩ ↦ ⟨hc.measurable, hbdd⟩

/-- Every compactly supported continuous function vanishes at infinity (`C_{sc} ⊆ C_0`). -/
theorem compactSupportRealSet_subset_zeroAtInftyRealSet (X : Type*) [TopologicalSpace X] :
    compactSupportRealSet X ⊆ zeroAtInftyRealSet X := by
  intro f ⟨hf, hc⟩
  rw [mem_zeroAtInftyRealSet_iff_exists_zeroAtInftyContinuousMap]
  exact ⟨(⟨⟨f, hf⟩, hc⟩ : C_c(X, ℝ)), rfl⟩

/-- Every continuous function vanishing at infinity is bounded continuous (`C_0 ⊆ C_b`). -/
theorem zeroAtInftyRealSet_subset_boundedContinuousRealSet (X : Type*) [TopologicalSpace X] :
    zeroAtInftyRealSet X ⊆ boundedContinuousRealSet X := by
  intro f hf
  obtain ⟨g, rfl⟩ := (mem_zeroAtInftyRealSet_iff_exists_zeroAtInftyContinuousMap f).mp hf
  exact ⟨g.continuous, g.isBounded_range⟩

/-- Every bounded continuous function is continuous (`C_b ⊆ C`). -/
theorem boundedContinuousRealSet_subset_continuousRealSet (X : Type*) [TopologicalSpace X] :
    boundedContinuousRealSet X ⊆ continuousRealSet X := fun _ hf ↦ hf.1

/-- Under the Heine–Borel property (`ProperSpace X`), continuous functions with bounded support
coincide with compactly supported continuous functions (`C_{sb}(X) = C_{sc}(X)`). -/
theorem boundedSupportRealSet_eq_compactSupportRealSet
    (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    boundedSupportRealSet X = compactSupportRealSet X := by
  ext f
  simp only [mem_boundedSupportRealSet_iff, mem_compactSupportRealSet_iff, HasCompactSupport]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) h, fun h ↦ h.isBounded⟩

/-- Under the Heine–Borel property (`ProperSpace X`), continuous functions with bounded support
vanish at infinity (`C_{sb}(X) ⊆ C_0(X)`). -/
theorem boundedSupportRealSet_subset_zeroAtInftyRealSet
    (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    boundedSupportRealSet X ⊆ zeroAtInftyRealSet X := by
  rw [boundedSupportRealSet_eq_compactSupportRealSet]
  exact compactSupportRealSet_subset_zeroAtInftyRealSet X

/-- Indicator functions of measurable sets lie in `unitIntervalMeasurableRealSet`. -/
theorem indicator_mem_unitIntervalMeasurableRealSet {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    A.indicator (fun _ ↦ (1 : ℝ)) ∈ unitIntervalMeasurableRealSet X :=
  ⟨measurable_const.indicator hA, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩

/-- Indicator functions of measurable sets lie in `boundedMeasurableRealSet`. -/
theorem indicator_mem_boundedMeasurableRealSet {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    A.indicator (fun _ ↦ (1 : ℝ)) ∈ boundedMeasurableRealSet X :=
  unitIntervalMeasurableRealSet_subset_boundedMeasurableRealSet X
    (indicator_mem_unitIntervalMeasurableRealSet hA)

/-- Any function in `boundedMeasurableRealSet X` is integrable with respect to any finite
measure (in particular, any probability measure). -/
theorem integrable_of_mem_boundedMeasurableRealSet {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : f ∈ boundedMeasurableRealSet X) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hm, hbdd⟩ := hf
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ)
  refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self x)

/-- Counterexample showing that without `ProperSpace`, `boundedSupportRealSet X ⊆
zeroAtInftyRealSet X` can fail: on `ℕ →ᵇ ℝ`, `x ↦ max 0 (1 - ‖x‖)` has bounded support
contained in the closed unit ball, yet does not vanish at infinity. -/
theorem not_boundedSupportRealSet_subset_zeroAtInftyRealSet :
    ¬ (boundedSupportRealSet (ℕ →ᵇ ℝ) ⊆ zeroAtInftyRealSet (ℕ →ᵇ ℝ)) := by
  let f : (ℕ →ᵇ ℝ) → ℝ := fun x ↦ max 0 (1 - ‖x‖)
  have hf_mem : f ∈ boundedSupportRealSet (ℕ →ᵇ ℝ) := by
    have hsub : tsupport f ⊆ Metric.closedBall (0 : ℕ →ᵇ ℝ) 1 := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
      rw [Function.mem_support] at hx
      have hpos : 0 < 1 - ‖x‖ := by
        by_contra hle; exact hx (max_eq_left (not_lt.mp hle))
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    exact ⟨by fun_prop, Metric.isBounded_closedBall.subset hsub⟩
  intro hsub
  have hK : IsCompact (f ⁻¹' (Set.Iic (-(1 / 2 : ℝ)) ∪ Set.Ici (1 / 2 : ℝ))) :=
    (hsub hf_mem).2 (1 / 2) (by norm_num)
  have hball : IsCompact (Metric.closedBall (0 : ℕ →ᵇ ℝ) (1 / 2)) := by
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact Set.mem_preimage.mpr (Or.inr (le_max_of_le_right (by linarith)))
  let u : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    ⟨⟨fun k ↦ if k = n then (1 / 2 : ℝ) else 0, continuous_of_discreteTopology⟩,
     ⟨1 / 2, fun i j ↦ by dsimp only; split_ifs <;> norm_num⟩⟩
  have hu_mem : ∀ n, u n ∈ Metric.closedBall (0 : ℕ →ᵇ ℝ) (1 / 2) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le (by norm_num)]
    intro k
    change ‖if k = n then (1 / 2 : ℝ) else 0‖ ≤ 1 / 2
    split_ifs <;> norm_num
  obtain ⟨_, -, φ, hφ, hlim⟩ := hball.isSeqCompact hu_mem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / 2) (by norm_num)
  have hdist : dist (u (φ N)) (u (φ (N + 1))) < 1 / 2 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : (1 / 2 : ℝ) ≤ dist (u (φ N)) (u (φ (N + 1))) := by
    have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
    simpa [u, hne, Real.dist_eq] using
      @BoundedContinuousFunction.dist_coe_le_dist _ _ _ _ (u (φ N)) (u (φ (N + 1))) (φ N)
  linarith

end TestFunctionFamilies

/-! ### Part B: General $F$-topology and $S$-topology on `ProbabilityMeasure` -/

section FTopology

/-- The subbasic open neighborhood `W_F(ν, f, ε)` of `ν` determined by a single test function `f`
and radius `ε`: `{ρ | |∫ x, f x ∂ρ - ∫ x, f x ∂ν| < ε}`. -/
def fNeighborhood {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (f : X → ℝ) (ε : ℝ) : Set (ProbabilityMeasure X) :=
  {ρ : ProbabilityMeasure X | |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)| < ε}

theorem fNeighborhood_def {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (f : X → ℝ) (ε : ℝ) :
    fNeighborhood ν f ε =
      {ρ : ProbabilityMeasure X | |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)| < ε} :=
  rfl

@[simp, grind =]
theorem mem_fNeighborhood_iff {X : Type*} [MeasurableSpace X]
    {ν ρ : ProbabilityMeasure X} {f : X → ℝ} {ε : ℝ} :
    ρ ∈ fNeighborhood ν f ε ↔ |∫ x, f x ∂(ρ : Measure X) - ∫ x, f x ∂(ν : Measure X)| < ε :=
  Iff.rfl

/-- Any `fNeighborhood ν f ε` with `0 < ε` contains its center `ν`. -/
theorem mem_fNeighborhood_self {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (f : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ν ∈ fNeighborhood ν f ε := by simpa [mem_fNeighborhood_iff] using hε

/-- The $F$-topology on `ProbabilityMeasure X`, generated by the subbasis of single-function
neighborhoods `fNeighborhood ν f ε` for `f ∈ F` and `0 < ε`. -/
@[instance_reducible]
def fTopology (X : Type*) [MeasurableSpace X] (F : Set (X → ℝ)) :
    TopologicalSpace (ProbabilityMeasure X) :=
  TopologicalSpace.generateFrom
    {U | ∃ (ν : ProbabilityMeasure X) (f : X → ℝ), f ∈ F ∧ ∃ ε : ℝ, 0 < ε ∧
      U = fNeighborhood ν f ε}

theorem fTopology_def (X : Type*) [MeasurableSpace X] (F : Set (X → ℝ)) :
    fTopology X F = TopologicalSpace.generateFrom
      {U | ∃ (ν : ProbabilityMeasure X) (f : X → ℝ), f ∈ F ∧ ∃ ε : ℝ, 0 < ε ∧
        U = fNeighborhood ν f ε} := rfl

/-- Every subbasic neighborhood `fNeighborhood ν f ε` with `f ∈ F` and `0 < ε` is open in
`fTopology X F`. -/
theorem isOpen_fNeighborhood {X : Type*} [MeasurableSpace X] {F : Set (X → ℝ)}
    (ν : ProbabilityMeasure X) {f : X → ℝ} (hf : f ∈ F) {ε : ℝ} (hε : 0 < ε) :
    IsOpen[fTopology X F] (fNeighborhood ν f ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ν, f, hf, ε, hε, rfl⟩

/-- Every subbasic neighborhood `fNeighborhood ν f ε` with `f ∈ F` and `0 < ε` belongs to the
neighborhood filter of `ν` in `fTopology X F`. -/
theorem fNeighborhood_mem_nhds {X : Type*} [MeasurableSpace X] {F : Set (X → ℝ)}
    (ν : ProbabilityMeasure X) {f : X → ℝ} (hf : f ∈ F) {ε : ℝ} (hε : 0 < ε) :
    fNeighborhood ν f ε ∈ @nhds _ (fTopology X F) ν :=
  @IsOpen.mem_nhds _ (fTopology X F) _ _ (isOpen_fNeighborhood ν hf hε)
    (mem_fNeighborhood_self ν f hε)

/-- The $F$-topology coincides with the initial topology induced by evaluation of integrals
`ν ↦ (fun f : F ↦ ∫ x, f.1 x ∂(ν : Measure X))`. -/
theorem fTopology_eq_induced (X : Type*) [MeasurableSpace X] (F : Set (X → ℝ)) :
    fTopology X F =
      TopologicalSpace.induced (fun (ν : ProbabilityMeasure X) (f : F) ↦
        ∫ x, f.1 x ∂(ν : Measure X)) inferInstance := by
  let Φ : ProbabilityMeasure X → (F → ℝ) := fun ν f ↦ ∫ x, f.1 x ∂(ν : Measure X)
  apply le_antisymm
  · rw [← continuous_iff_le_induced]
    refine @continuous_pi _ _ _ (fTopology X F) _ _ fun f ↦ ?_
    rw [@continuous_iff_continuousAt _ _ (fTopology X F) _]
    intro ν
    change Tendsto (fun ρ ↦ Φ ρ f) (@nhds _ (fTopology X F) ν) (𝓝 (Φ ν f))
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [fNeighborhood_mem_nhds ν f.2 hε] with ρ hρ
    rw [mem_fNeighborhood_iff] at hρ
    simpa [Φ, Real.dist_eq] using hρ
  · rw [fTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨ν, f, hf, ε, hε, rfl⟩
    have hpre : fNeighborhood ν f ε =
        Φ ⁻¹' ((fun g : F → ℝ ↦ g ⟨f, hf⟩) ⁻¹'
          Metric.ball (∫ x, f x ∂(ν : Measure X)) ε) := by
      ext ρ; simp [Φ, Metric.mem_ball, Real.dist_eq]
    rw [hpre]
    exact _root_.isOpen_induced (Metric.isOpen_ball.preimage (continuous_apply (⟨f, hf⟩ : F)))

/-- Filter convergence in `fTopology X F` is equivalent to pointwise convergence of integrals
for every `f ∈ F`. -/
theorem tendsto_fTopology_iff {X ι : Type*} [MeasurableSpace X] {F : Set (X → ℝ)}
    {l : Filter ι} {νs : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs l (@nhds _ (fTopology X F) ν) ↔
      ∀ f ∈ F, Tendsto (fun i ↦ ∫ x, f x ∂(νs i : Measure X)) l
        (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  rw [fTopology_eq_induced, @nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- Continuity into `fTopology X F` is equivalent to continuity of each integral functional
`a ↦ ∫ x, f x ∂(g a : Measure X)` for `f ∈ F`. -/
theorem continuous_fTopology_iff {X α : Type*} [MeasurableSpace X] [TopologicalSpace α]
    {F : Set (X → ℝ)} {g : α → ProbabilityMeasure X} :
    Continuous[inferInstance, fTopology X F] g ↔
      ∀ f ∈ F, Continuous fun a ↦ ∫ x, f x ∂(g a : Measure X) := by
  simp only [@continuous_iff_continuousAt _ _ _ (fTopology X F), continuous_iff_continuousAt]
  exact ⟨fun h f hf a ↦ (tendsto_fTopology_iff.mp (h a)) f hf,
    fun h a ↦ tendsto_fTopology_iff.mpr fun f hf ↦ h f hf a⟩

/-- Every $F$-topology on `ProbabilityMeasure X` is a regular topological space. -/
theorem regularSpace_fTopology (X : Type*) [MeasurableSpace X] (F : Set (X → ℝ)) :
    @RegularSpace (ProbabilityMeasure X) (fTopology X F) := by
  rw [fTopology_eq_induced]
  exact @CompletelyRegularSpace.instRegularSpace _
    (TopologicalSpace.induced (fun (ν : ProbabilityMeasure X) (f : F) ↦
      ∫ x, f.1 x ∂(ν : Measure X)) inferInstance)
    (completelyRegularSpace_induced (inferInstance : CompletelyRegularSpace (F → ℝ)) _)

/-- The $F$-topology is antitone in the test function family `F`. -/
theorem fTopology_antitone (X : Type*) [MeasurableSpace X] : Antitone (fTopology X) := by
  intro F₁ F₂ hF
  rw [fTopology_def, fTopology_def]
  apply TopologicalSpace.generateFrom_anti
  rintro U ⟨ν, f, hf, ε, hε, rfl⟩
  exact ⟨ν, f, hF hf, ε, hε, rfl⟩

end FTopology

section STopology

/-- The subbasic open neighborhood `W_S(ν, A, ε)` of `ν` determined by a single set `A`
and radius `ε`: `{ρ | |ρ.real A - ν.real A| < ε}`. -/
def sNeighborhood {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (A : Set X) (ε : ℝ) : Set (ProbabilityMeasure X) :=
  {ρ : ProbabilityMeasure X | |(ρ : Measure X).real A - (ν : Measure X).real A| < ε}

theorem sNeighborhood_def {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (A : Set X) (ε : ℝ) :
    sNeighborhood ν A ε =
      {ρ : ProbabilityMeasure X | |(ρ : Measure X).real A - (ν : Measure X).real A| < ε} := rfl

@[simp, grind =]
theorem mem_sNeighborhood_iff {X : Type*} [MeasurableSpace X]
    {ν ρ : ProbabilityMeasure X} {A : Set X} {ε : ℝ} :
    ρ ∈ sNeighborhood ν A ε ↔ |(ρ : Measure X).real A - (ν : Measure X).real A| < ε := Iff.rfl

/-- Any `sNeighborhood ν A ε` with `0 < ε` contains its center `ν`. -/
theorem mem_sNeighborhood_self {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    ν ∈ sNeighborhood ν A ε := by simpa [mem_sNeighborhood_iff] using hε

/-- The $S$-topology on `ProbabilityMeasure X`, generated by the subbasis of single-event
neighborhoods `sNeighborhood ν A ε` for `A ∈ S` and `0 < ε`. -/
@[instance_reducible]
def sTopology (X : Type*) [MeasurableSpace X] (S : Set (Set X)) :
    TopologicalSpace (ProbabilityMeasure X) :=
  TopologicalSpace.generateFrom
    {U | ∃ (ν : ProbabilityMeasure X) (A : Set X), A ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧
      U = sNeighborhood ν A ε}

theorem sTopology_def (X : Type*) [MeasurableSpace X] (S : Set (Set X)) :
    sTopology X S = TopologicalSpace.generateFrom
      {U | ∃ (ν : ProbabilityMeasure X) (A : Set X), A ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧
        U = sNeighborhood ν A ε} := rfl

/-- Every subbasic neighborhood `sNeighborhood ν A ε` with `A ∈ S` and `0 < ε` is open in
`sTopology X S`. -/
theorem isOpen_sNeighborhood {X : Type*} [MeasurableSpace X] {S : Set (Set X)}
    (ν : ProbabilityMeasure X) {A : Set X} (hA : A ∈ S) {ε : ℝ} (hε : 0 < ε) :
    IsOpen[sTopology X S] (sNeighborhood ν A ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ν, A, hA, ε, hε, rfl⟩

/-- Every subbasic neighborhood `sNeighborhood ν A ε` with `A ∈ S` and `0 < ε` belongs to the
neighborhood filter of `ν` in `sTopology X S`. -/
theorem sNeighborhood_mem_nhds {X : Type*} [MeasurableSpace X] {S : Set (Set X)}
    (ν : ProbabilityMeasure X) {A : Set X} (hA : A ∈ S) {ε : ℝ} (hε : 0 < ε) :
    sNeighborhood ν A ε ∈ @nhds _ (sTopology X S) ν :=
  @IsOpen.mem_nhds _ (sTopology X S) _ _ (isOpen_sNeighborhood ν hA hε)
    (mem_sNeighborhood_self ν A hε)

/-- The $S$-topology coincides with the initial topology induced by evaluation of event
probabilities `ν ↦ (fun A : S ↦ (ν : Measure X).real A.1)`. -/
theorem sTopology_eq_induced (X : Type*) [MeasurableSpace X] (S : Set (Set X)) :
    sTopology X S =
      TopologicalSpace.induced (fun (ν : ProbabilityMeasure X) (A : S) ↦
        (ν : Measure X).real A.1) inferInstance := by
  let Ψ : ProbabilityMeasure X → (S → ℝ) := fun ν A ↦ (ν : Measure X).real A.1
  apply le_antisymm
  · rw [← continuous_iff_le_induced]
    refine @continuous_pi _ _ _ (sTopology X S) _ _ fun A ↦ ?_
    rw [@continuous_iff_continuousAt _ _ (sTopology X S) _]
    intro ν
    change Tendsto (fun ρ ↦ Ψ ρ A) (@nhds _ (sTopology X S) ν) (𝓝 (Ψ ν A))
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [sNeighborhood_mem_nhds ν A.2 hε] with ρ hρ
    rw [mem_sNeighborhood_iff] at hρ
    simpa [Ψ, Real.dist_eq] using hρ
  · rw [sTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨ν, A, hA, ε, hε, rfl⟩
    have hpre : sNeighborhood ν A ε =
        Ψ ⁻¹' ((fun g : S → ℝ ↦ g ⟨A, hA⟩) ⁻¹'
          Metric.ball ((ν : Measure X).real A) ε) := by
      ext ρ; simp [Ψ, Metric.mem_ball, Real.dist_eq]
    rw [hpre]
    exact _root_.isOpen_induced (Metric.isOpen_ball.preimage (continuous_apply (⟨A, hA⟩ : S)))

/-- Filter convergence in `sTopology X S` is equivalent to pointwise convergence of event
probabilities for every `A ∈ S`. -/
theorem tendsto_sTopology_iff {X ι : Type*} [MeasurableSpace X] {S : Set (Set X)}
    {l : Filter ι} {νs : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    Tendsto νs l (@nhds _ (sTopology X S) ν) ↔
      ∀ A ∈ S, Tendsto (fun i ↦ (νs i : Measure X).real A) l (𝓝 ((ν : Measure X).real A)) := by
  rw [sTopology_eq_induced, @nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact ⟨fun h A hA ↦ h ⟨A, hA⟩, fun h ⟨A, hA⟩ ↦ h A hA⟩

/-- Continuity into `sTopology X S` is equivalent to continuity of each event probability
`a ↦ (g a : Measure X).real A` for `A ∈ S`. -/
theorem continuous_sTopology_iff {X α : Type*} [MeasurableSpace X] [TopologicalSpace α]
    {S : Set (Set X)} {g : α → ProbabilityMeasure X} :
    Continuous[inferInstance, sTopology X S] g ↔
      ∀ A ∈ S, Continuous fun a ↦ (g a : Measure X).real A := by
  simp only [@continuous_iff_continuousAt _ _ _ (sTopology X S), continuous_iff_continuousAt]
  exact ⟨fun h A hA a ↦ (tendsto_sTopology_iff.mp (h a)) A hA,
    fun h a ↦ tendsto_sTopology_iff.mpr fun A hA ↦ h A hA a⟩

/-- Every $S$-topology on `ProbabilityMeasure X` is a regular topological space. -/
theorem regularSpace_sTopology (X : Type*) [MeasurableSpace X] (S : Set (Set X)) :
    @RegularSpace (ProbabilityMeasure X) (sTopology X S) := by
  rw [sTopology_eq_induced]
  exact @CompletelyRegularSpace.instRegularSpace _
    (TopologicalSpace.induced (fun (ν : ProbabilityMeasure X) (A : S) ↦
      (ν : Measure X).real A.1) inferInstance)
    (completelyRegularSpace_induced (inferInstance : CompletelyRegularSpace (S → ℝ)) _)

/-- The $S$-topology is antitone in the set family `S`. -/
theorem sTopology_antitone (X : Type*) [MeasurableSpace X] : Antitone (sTopology X) := by
  intro S₁ S₂ hS
  rw [sTopology_def, sTopology_def]
  apply TopologicalSpace.generateFrom_anti
  rintro U ⟨ν, A, hA, ε, hε, rfl⟩
  exact ⟨ν, A, hS hA, ε, hε, rfl⟩

/-- When every set in `S` is measurable, the $F$-topology generated by indicators of sets in `S`
coincides with the $S$-topology generated by `S`. -/
theorem fTopology_indicator_eq_sTopology {X : Type*} [MeasurableSpace X] {S : Set (Set X)}
    (hS : ∀ A ∈ S, MeasurableSet A) :
    fTopology X ((fun A : Set X ↦ A.indicator (fun _ ↦ (1 : ℝ))) '' S) = sTopology X S := by
  rw [fTopology_def, sTopology_def]
  congr 1
  ext U
  constructor
  · rintro ⟨ν, f, ⟨A, hA, rfl⟩, ε, hε, rfl⟩
    refine ⟨ν, A, hA, ε, hε, ?_⟩
    ext ρ; simp [integral_indicator_const (1 : ℝ) (hS A hA)]
  · rintro ⟨ν, A, hA, ε, hε, rfl⟩
    refine ⟨ν, A.indicator (fun _ ↦ (1 : ℝ)), ⟨A, hA, rfl⟩, ε, hε, ?_⟩
    ext ρ; simp [integral_indicator_const (1 : ℝ) (hS A hA)]

end STopology

end Papers.arxiv_2101_09702
