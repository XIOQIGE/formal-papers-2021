module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2108_10025.Cluster
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality
import TauCeti.MeasureTheory.Constructions.CylinderApproximation
import TauCeti.MeasureTheory.Measure.ZeroOne

/-!
# Cluster Properties, Edge-Disjointness, Zero–One Seed Survival, and Cylinder Extinction

This module provides the shared probabilistic infrastructure for the main theorems and appendices:
- **Remark A.1** (`cond_real_union_lt`, `cond_real_union_gt`, `cond_real_union_eq`, and finite
  disjoint-partition variants).
- **Edge-set measurability & independence** (`DependsOnEdges`,
  `measurableSet_blockSigma_of_dependsOnEdges`, `indepSet_of_dependsOnEdges_disjoint`,
  `dependsOnEdges_mem_bccBackbendCluster`, and polynomial continuity
  `continuous_bondMeasure_real_of_dependsOnEdges_finset`).
- **Cluster symmetries & strict-top reachability** (`bccBackbendCluster_bccBondIsoMap`,
  `bccBackbendCluster_bccBondShift_of_isKCyclic`, `bccStrictTopCluster`).
- **Horizontal-shift 0–1 law & seed-box survival limit** (Liggett Ch. VI Thm 1.10(d)):
  `tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one`.
- **Unified 1D cylinder cut extinction**: for $p < 1$, any cluster confined to a region with
  uniformly bounded slices in one unbounded integer coordinate (vertical cylinder
  $B([-l, l]^{d-1} \times \mathbb{Z}_+)$ or horizontal slab cylinder
  $B([-l, l]^{d-2} \times \mathbb{Z} \times [0, t])$) is almost surely finite.

## Main declarations

- `cond_real_union_lt`, `cond_real_union_gt`, `cond_real_union_eq`: Remark A.1.
- `DependsOnEdges`, `indepSet_of_dependsOnEdges_disjoint`,
  `continuous_bondMeasure_real_of_dependsOnEdges_finset`: finite-edge independence and continuity.
- `bccStrictTopCluster`, `bccStrictTopCluster_subset_bccBackbendCluster`: strict-top open backbend
  reachability clusters.
- `tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one`: seed-box survival approaches
  $1$ whenever $\theta^\beta_V(p) > 0$ on a horizontally invariant region $V \subseteq \mathbb{H}$.
- `bondMeasure_real_infinite_bccBackbendCluster_eq_zero_of_boundedSlices`: unified 1D cylinder
  extinction for $p < 1$.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{remark probability inequality}`: `cond_real_union_lt`, `cond_real_union_gt`,
  `cond_real_union_eq`.
- `\label{equation from lemma almost 1 prob case 1}` and
  `\label{equation from lemma almost 1 prob case 2 partial}`:
  `tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one`.
- `\label{appendix Proof of lemma enough vertices case 1}` and
  `\label{appendix proof of prop bounds two dimensional half slab}`:
  `bondMeasure_real_infinite_bccBackbendCluster_eq_zero_of_boundedSlices`,
  `bondMeasure_real_infinite_verticalCyl_eq_zero`,
  `bondMeasure_real_infinite_horizontalCyl_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Remark A.1: Conditional Probability on Disjoint Unions -/

section ConditionalUnion

/-- Basic identity: for a finite measure $\mu$ and measurable $A_2$ with $\mu(A_2) > 0$,
$\mu[A_1 \mid A_2].\mathrm{real} \cdot \mu.\mathrm{real}(A_2) = \mu.\mathrm{real}(A_1 \cap A_2)$.
-/
theorem cond_real_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A₁ A₂ : Set Ω} (hA₂ : MeasurableSet A₂) (hpos : 0 < μ.real A₂) :
    (μ[|A₂]).real A₁ * μ.real A₂ = μ.real (A₁ ∩ A₂) := by
  rw [measureReal_def, cond_apply hA₂, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, Set.inter_comm A₂ A₁,
    mul_assoc, mul_comm (μ.real (A₁ ∩ A₂)) (μ.real A₂), ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Remark A.1(a)**: if $A_2, A_3$ are disjoint measurable events of positive probability and
$\mathbb{P}(A_1 \mid A_2) < \alpha$, $\mathbb{P}(A_1 \mid A_3) < \alpha$, then
$\mathbb{P}(A_1 \mid A_2 \cup A_3) < \alpha$. -/
theorem cond_real_union_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : ℝ} {A₁ A₂ A₃ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hA₃ : MeasurableSet A₃) (hdisj : Disjoint A₂ A₃) (hp₂ : 0 < μ.real A₂) (hp₃ : 0 < μ.real A₃)
    (hlt₂ : (μ[|A₂]).real A₁ < α) (hlt₃ : (μ[|A₃]).real A₁ < α) :
    (μ[|A₂ ∪ A₃]).real A₁ < α := by
  have hpu : μ.real (A₂ ∪ A₃) = μ.real A₂ + μ.real A₃ := measureReal_union hdisj hA₃
  have hpu_pos : 0 < μ.real (A₂ ∪ A₃) := by linarith
  have h1 : μ.real (A₁ ∩ A₂) < α * μ.real A₂ := by
    rw [← cond_real_mul_measureReal hA₂ hp₂]
    exact mul_lt_mul_of_pos_right hlt₂ hp₂
  have h2 : μ.real (A₁ ∩ A₃) < α * μ.real A₃ := by
    rw [← cond_real_mul_measureReal hA₃ hp₃]
    exact mul_lt_mul_of_pos_right hlt₃ hp₃
  have hinter : μ.real (A₁ ∩ (A₂ ∪ A₃)) = μ.real (A₁ ∩ A₂) + μ.real (A₁ ∩ A₃) := by
    rw [Set.inter_union_distrib_left]
    exact measureReal_union
      (hdisj.mono Set.inter_subset_right Set.inter_subset_right) (hA₁.inter hA₃)
  have hmul : (μ[|A₂ ∪ A₃]).real A₁ * μ.real (A₂ ∪ A₃) < α * μ.real (A₂ ∪ A₃) := by
    rw [cond_real_mul_measureReal (hA₂.union hA₃) hpu_pos, hinter, hpu]
    linarith
  exact lt_of_mul_lt_mul_right hmul hpu_pos.le

/-- **Remark A.1(b)**: strict lower bound on conditional probability over a disjoint union. -/
theorem cond_real_union_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : ℝ} {A₁ A₂ A₃ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hA₃ : MeasurableSet A₃) (hdisj : Disjoint A₂ A₃) (hp₂ : 0 < μ.real A₂) (hp₃ : 0 < μ.real A₃)
    (hgt₂ : α < (μ[|A₂]).real A₁) (hgt₃ : α < (μ[|A₃]).real A₁) :
    α < (μ[|A₂ ∪ A₃]).real A₁ := by
  have hpu : μ.real (A₂ ∪ A₃) = μ.real A₂ + μ.real A₃ := measureReal_union hdisj hA₃
  have hpu_pos : 0 < μ.real (A₂ ∪ A₃) := by linarith
  have h1 : α * μ.real A₂ < μ.real (A₁ ∩ A₂) := by
    rw [← cond_real_mul_measureReal hA₂ hp₂]
    exact mul_lt_mul_of_pos_right hgt₂ hp₂
  have h2 : α * μ.real A₃ < μ.real (A₁ ∩ A₃) := by
    rw [← cond_real_mul_measureReal hA₃ hp₃]
    exact mul_lt_mul_of_pos_right hgt₃ hp₃
  have hinter : μ.real (A₁ ∩ (A₂ ∪ A₃)) = μ.real (A₁ ∩ A₂) + μ.real (A₁ ∩ A₃) := by
    rw [Set.inter_union_distrib_left]
    exact measureReal_union
      (hdisj.mono Set.inter_subset_right Set.inter_subset_right) (hA₁.inter hA₃)
  have hmul : α * μ.real (A₂ ∪ A₃) < (μ[|A₂ ∪ A₃]).real A₁ * μ.real (A₂ ∪ A₃) := by
    rw [cond_real_mul_measureReal (hA₂.union hA₃) hpu_pos, hinter, hpu]
    linarith
  exact lt_of_mul_lt_mul_right hmul hpu_pos.le

/-- **Remark A.1(c)**: equality of conditional probability over a disjoint union. -/
theorem cond_real_union_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : ℝ} {A₁ A₂ A₃ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hA₃ : MeasurableSet A₃) (hdisj : Disjoint A₂ A₃) (hp₂ : 0 < μ.real A₂) (hp₃ : 0 < μ.real A₃)
    (heq₂ : (μ[|A₂]).real A₁ = α) (heq₃ : (μ[|A₃]).real A₁ = α) :
    (μ[|A₂ ∪ A₃]).real A₁ = α := by
  have hpu : μ.real (A₂ ∪ A₃) = μ.real A₂ + μ.real A₃ := measureReal_union hdisj hA₃
  have hpu_pos : 0 < μ.real (A₂ ∪ A₃) := by linarith
  have h1 : μ.real (A₁ ∩ A₂) = α * μ.real A₂ := by
    rw [← cond_real_mul_measureReal hA₂ hp₂, heq₂]
  have h2 : μ.real (A₁ ∩ A₃) = α * μ.real A₃ := by
    rw [← cond_real_mul_measureReal hA₃ hp₃, heq₃]
  have hinter : μ.real (A₁ ∩ (A₂ ∪ A₃)) = μ.real (A₁ ∩ A₂) + μ.real (A₁ ∩ A₃) := by
    rw [Set.inter_union_distrib_left]
    exact measureReal_union
      (hdisj.mono Set.inter_subset_right Set.inter_subset_right) (hA₁.inter hA₃)
  have hmul : (μ[|A₂ ∪ A₃]).real A₁ * μ.real (A₂ ∪ A₃) = α * μ.real (A₂ ∪ A₃) := by
    rw [cond_real_mul_measureReal (hA₂.union hA₃) hpu_pos, hinter, hpu, h1, h2]
    ring
  exact mul_right_cancel₀ hpu_pos.ne' hmul

/-- Finite-union form of Remark A.1(b) (non-strict): if $B = \bigcup_{i \in s} B_i$ is a pairwise
disjoint finite measurable partition and $\mu(A \cap B_i) \ge \alpha \mu(B_i)$ for all $i \in s$,
then $\mu(A \cap B) \ge \alpha \mu(B)$. -/
theorem measureReal_inter_biUnion_ge_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {A : Set Ω} {B : ι → Set Ω} {α : ℝ}
    (hA : MeasurableSet A) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hle : ∀ i ∈ s, α * μ.real (B i) ≤ μ.real (A ∩ B i)) :
    α * μ.real (⋃ i ∈ s, B i) ≤ μ.real (A ∩ ⋃ i ∈ s, B i) := by
  rw [measureReal_biUnion_finset hdisj hB, Set.inter_iUnion₂,
    measureReal_biUnion_finset (fun i hi j hj hij ↦ (hdisj hi hj hij).mono
      Set.inter_subset_right Set.inter_subset_right) (fun i hi ↦ hA.inter (hB i hi)),
    Finset.mul_sum]
  exact Finset.sum_le_sum hle

/-- Finite-union form of Remark A.1(b) (strict): if $B = \bigcup_{i \in s} B_i$ is a pairwise
disjoint finite measurable partition with $\mu(B) > 0$ and $\mu(A \cap B_i) > \alpha \mu(B_i)$
whenever $\mu(B_i) > 0$, then $\mu(A \cap B) > \alpha \mu(B)$. -/
theorem measureReal_inter_biUnion_gt_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {A : Set Ω} {B : ι → Set Ω} {α : ℝ}
    (hA : MeasurableSet A) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hdisj : (s : Set ι).PairwiseDisjoint B) (hpos : 0 < μ.real (⋃ i ∈ s, B i))
    (hlt : ∀ i ∈ s, 0 < μ.real (B i) → α * μ.real (B i) < μ.real (A ∩ B i)) :
    α * μ.real (⋃ i ∈ s, B i) < μ.real (A ∩ ⋃ i ∈ s, B i) := by
  rw [measureReal_biUnion_finset hdisj hB] at hpos ⊢
  rw [Set.inter_iUnion₂, measureReal_biUnion_finset (fun i hi j hj hij ↦ (hdisj hi hj hij).mono
    Set.inter_subset_right Set.inter_subset_right) (fun i hi ↦ hA.inter (hB i hi)),
    Finset.mul_sum]
  obtain ⟨i₀, hi₀s, hi₀pos⟩ : ∃ i ∈ s, 0 < μ.real (B i) := by
    by_contra! hle0
    have hsum0 : ∑ i ∈ s, μ.real (B i) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hle0 i hi
    linarith
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀s, hlt i₀ hi₀s hi₀pos⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B i)) with h0 | hp
  · rw [← h0, mul_zero]
    exact measureReal_nonneg
  · exact (hlt i hi hp).le

/-- Finite-union form of Remark A.1(a) (non-strict): if $\mu(A \cap B_i) \le \alpha \mu(B_i)$ for
all $i \in s$, then $\mu(A \cap \bigcup_{i \in s} B_i) \le \alpha \mu(\bigcup_{i \in s} B_i)$. -/
theorem measureReal_inter_biUnion_le_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {A : Set Ω} {B : ι → Set Ω} {α : ℝ}
    (hA : MeasurableSet A) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hle : ∀ i ∈ s, μ.real (A ∩ B i) ≤ α * μ.real (B i)) :
    μ.real (A ∩ ⋃ i ∈ s, B i) ≤ α * μ.real (⋃ i ∈ s, B i) := by
  rw [measureReal_biUnion_finset hdisj hB, Set.inter_iUnion₂,
    measureReal_biUnion_finset (fun i hi j hj hij ↦ (hdisj hi hj hij).mono
      Set.inter_subset_right Set.inter_subset_right) (fun i hi ↦ hA.inter (hB i hi)),
    Finset.mul_sum]
  exact Finset.sum_le_sum hle

/-- Countable-union form of Remark A.1(a): if $\mu(A \cap B_n) \le \alpha \mu(B_n)$ for all
$n \in \mathbb{N}$ on a pairwise disjoint measurable family $(B_n)$, then
$\mu(A \cap \bigcup_n B_n) \le \alpha \mu(\bigcup_n B_n)$. -/
theorem measureReal_inter_iUnion_le_of_forall {Ω ι : Type*} [Countable ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} {B : ι → Set Ω} {α : ℝ}
    (hA : MeasurableSet A) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hle : ∀ i, μ.real (A ∩ B i) ≤ α * μ.real (B i)) :
    μ.real (A ∩ ⋃ i, B i) ≤ α * μ.real (⋃ i, B i) := by
  have hsumB : Summable (fun i ↦ μ.real (B i)) :=
    (ENNReal.summable_toReal (by
      rw [← measure_iUnion hdisj hB]; exact measure_ne_top μ _))
  have hdisj' : Pairwise fun i j ↦ Disjoint (A ∩ B i) (A ∩ B j) := fun i j hij ↦
    (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hsumAB : Summable (fun i ↦ μ.real (A ∩ B i)) :=
    (ENNReal.summable_toReal (by
      rw [← measure_iUnion hdisj' (fun i ↦ hA.inter (hB i))]; exact measure_ne_top μ _))
  have h1 : μ.real (⋃ i, B i) = ∑' i, μ.real (B i) := by
    rw [measureReal_def, measure_iUnion hdisj hB,
      ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ _)]
    rfl
  have h2 : μ.real (A ∩ ⋃ i, B i) = ∑' i, μ.real (A ∩ B i) := by
    rw [Set.inter_iUnion, measureReal_def, measure_iUnion hdisj' (fun i ↦ hA.inter (hB i)),
      ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ _)]
    rfl
  rw [h1, h2, ← tsum_mul_left]
  exact hsumAB.tsum_le_tsum hle (hsumB.mul_left α)

end ConditionalUnion

/-! ### 2. Edge-Set Dependence, `blockSigma` Independence, and Polynomial Continuity -/

section EdgeDependence

/-- An event $A \subseteq \Omega$ depends only on the edge set $E \subseteq \mathbb{E}$ if
membership in $A$ is unchanged whenever two configurations agree on $E$. -/
def DependsOnEdges {d : ℕ} (E : Set (bccGraph d).edgeSet) (A : Set (BCCBondConfig d)) : Prop :=
  ∀ ω₁ ω₂ : BCCBondConfig d, (∀ e ∈ E, ω₁ e = ω₂ e) → (ω₁ ∈ A ↔ ω₂ ∈ A)

/-- Definitional expansion of `DependsOnEdges`. -/
theorem dependsOnEdges_def {d : ℕ} (E : Set (bccGraph d).edgeSet) (A : Set (BCCBondConfig d)) :
    DependsOnEdges E A =
      ∀ ω₁ ω₂ : BCCBondConfig d, (∀ e ∈ E, ω₁ e = ω₂ e) → (ω₁ ∈ A ↔ ω₂ ∈ A) := (rfl)

theorem DependsOnEdges.mono {d : ℕ} {E₁ E₂ : Set (bccGraph d).edgeSet} (hE : E₁ ⊆ E₂)
    {A : Set (BCCBondConfig d)} (hA : DependsOnEdges E₁ A) : DependsOnEdges E₂ A :=
  fun ω₁ ω₂ heq ↦ hA ω₁ ω₂ fun e he ↦ heq e (hE he)

theorem DependsOnEdges.compl {d : ℕ} {E : Set (bccGraph d).edgeSet} {A : Set (BCCBondConfig d)}
    (hA : DependsOnEdges E A) : DependsOnEdges E Aᶜ :=
  fun ω₁ ω₂ heq ↦ not_congr (hA ω₁ ω₂ heq)

theorem DependsOnEdges.inter {d : ℕ} {E : Set (bccGraph d).edgeSet}
    {A B : Set (BCCBondConfig d)} (hA : DependsOnEdges E A) (hB : DependsOnEdges E B) :
    DependsOnEdges E (A ∩ B) :=
  fun ω₁ ω₂ heq ↦ and_congr (hA ω₁ ω₂ heq) (hB ω₁ ω₂ heq)

theorem DependsOnEdges.union {d : ℕ} {E : Set (bccGraph d).edgeSet}
    {A B : Set (BCCBondConfig d)} (hA : DependsOnEdges E A) (hB : DependsOnEdges E B) :
    DependsOnEdges E (A ∪ B) :=
  fun ω₁ ω₂ heq ↦ or_congr (hA ω₁ ω₂ heq) (hB ω₁ ω₂ heq)

theorem DependsOnEdges.sdiff {d : ℕ} {E : Set (bccGraph d).edgeSet}
    {A B : Set (BCCBondConfig d)} (hA : DependsOnEdges E A) (hB : DependsOnEdges E B) :
    DependsOnEdges E (A \ B) :=
  hA.inter hB.compl

theorem DependsOnEdges.iUnion {d : ℕ} {ι : Sort*} {E : Set (bccGraph d).edgeSet}
    {A : ι → Set (BCCBondConfig d)} (hA : ∀ i, DependsOnEdges E (A i)) :
    DependsOnEdges E (⋃ i, A i) := fun ω₁ ω₂ heq ↦ by
  simp only [Set.mem_iUnion]
  exact exists_congr fun i ↦ hA i ω₁ ω₂ heq

theorem DependsOnEdges.iInter {d : ℕ} {ι : Sort*} {E : Set (bccGraph d).edgeSet}
    {A : ι → Set (BCCBondConfig d)} (hA : ∀ i, DependsOnEdges E (A i)) :
    DependsOnEdges E (⋂ i, A i) := fun ω₁ ω₂ heq ↦ by
  simp only [Set.mem_iInter]
  exact forall_congr' fun i ↦ hA i ω₁ ω₂ heq

/-- The canonical edge set induced by a vertex set $V \subseteq \mathbb{V}$: all edges of
`bccGraph d` having both endpoints in $V$. -/
def bccVertexEdges {d : ℕ} (V : Set (BCCVertex d)) : Set (bccGraph d).edgeSet :=
  {e | ∀ x ∈ (e.1 : Sym2 (BCCVertex d)), x ∈ V}

theorem mem_bccVertexEdges_iff {d : ℕ} {V : Set (BCCVertex d)} {x y : BCCVertex d}
    (hadj : (bccGraph d).Adj x y) :
    (⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈ bccVertexEdges V ↔
      x ∈ V ∧ y ∈ V := by
  simp only [bccVertexEdges, Set.mem_ofPred_eq, Sym2.mem_iff]
  exact ⟨fun h ↦ ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩,
    fun ⟨hx, hy⟩ z hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)⟩

theorem bccVertexEdges_mono {d : ℕ} {V₁ V₂ : Set (BCCVertex d)} (h : V₁ ⊆ V₂) :
    bccVertexEdges V₁ ⊆ bccVertexEdges V₂ :=
  fun _ he x hx ↦ h (he x hx)

theorem coe_bccInducedEdges_eq_bccVertexEdges {d : ℕ} (F : Finset (BCCVertex d)) :
    (bccInducedEdges F : Set (bccGraph d).edgeSet) = bccVertexEdges (F : Set (BCCVertex d)) := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (bccGraph d).Adj x y := (bccGraph d).mem_edgeSet.mp he
    rw [Finset.mem_coe, mem_bccInducedEdges_iff hadj, mem_bccVertexEdges_iff hadj]
    simp

/-- A path event `IsOpenBCCPath ω V π` depends only on `bccVertexEdges V`. -/
theorem dependsOnEdges_isOpenBCCPath {d : ℕ} (V : Set (BCCVertex d)) (π : List (BCCVertex d)) :
    DependsOnEdges (bccVertexEdges V) {ω | IsOpenBCCPath ω V π} := by
  intro ω₁ ω₂ heq
  simp only [Set.mem_ofPred_eq, isOpenBCCPath_iff, List.isChain_iff_getElem]
  refine and_congr_right fun hpath ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have hpath' := isBCCPath_iff.mp hpath
  have hadj : (bccGraph d).Adj π[i] π[i + 1] := List.IsChain.getElem hpath'.2.2.2 i hi
  have he : (⟨s(π[i], π[i + 1]), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈
      bccVertexEdges V :=
    (mem_bccVertexEdges_iff hadj).mpr
      ⟨hpath'.2.2.1 _ (List.getElem_mem _), hpath'.2.2.1 _ (List.getElem_mem _)⟩
  rw [bondOpenGraph_adj, bondOpenGraph_adj]
  exact exists_congr fun _ ↦ by rw [heq _ he]

/-- Point membership $y \in C^\beta_V(D)$ depends only on `bccVertexEdges V`. -/
theorem dependsOnEdges_mem_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) (y : BCCVertex d) :
    DependsOnEdges (bccVertexEdges V) {ω | y ∈ bccBackbendCluster ω β V D} := by
  intro ω₁ ω₂ heq
  simp only [Set.mem_ofPred_eq, mem_bccBackbendCluster_iff, isOpenBackbendPathFromTo_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ exists_congr fun π ↦
    and_congr_right fun _ ↦ dependsOnEdges_isOpenBCCPath V π ω₁ ω₂ heq

/-- Any measurable event depending only on edges in $E$ is measurable with respect to
`TauCeti.Probability.blockSigma (fun e ω ↦ ω e) E`. -/
theorem measurableSet_blockSigma_of_dependsOnEdges {d : ℕ} {E : Set (bccGraph d).edgeSet}
    {A : Set (BCCBondConfig d)} (hA : MeasurableSet A) (hdep : DependsOnEdges E A) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : BCCBondConfig d) ↦ ω e) E] A := by
  classical
  let proj : BCCBondConfig d → (E → Bool) := E.domRestrict
  let extCfg : (E → Bool) → BCCBondConfig d := fun f e ↦
    if h : e ∈ E then f ⟨e, h⟩ else false
  have hpre : A = proj ⁻¹' (extCfg ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage]
    exact hdep ω (extCfg (proj ω)) fun e he ↦ by simp [extCfg, proj, he]
  have hext_meas : Measurable extCfg := Measurable.of_eval fun e ↦ by
    by_cases he : e ∈ E
    · simpa [extCfg, he] using measurable_pi_apply (⟨e, he⟩ : E)
    · simp [extCfg, he]
  have hS_meas : MeasurableSet (extCfg ⁻¹' A) := hA.preimage hext_meas
  have hproj_meas :
      @Measurable (BCCBondConfig d) (E → Bool)
        (TauCeti.Probability.blockSigma (fun e (ω : BCCBondConfig d) ↦ ω e) E)
        MeasurableSpace.pi proj := by
    let Z : (bccGraph d).edgeSet → BCCBondConfig d → Bool := fun e ω ↦ ω e
    refine @Measurable.of_eval (BCCBondConfig d) E (fun _ ↦ Bool)
      (TauCeti.Probability.blockSigma Z E) _ proj fun e ↦ ?_
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) e.2
  rw [hpre]
  exact hproj_meas hS_meas

/-- Two measurable events depending on disjoint edge sets $E_1, E_2$ are independent under
`bondMeasure p`. -/
theorem indepSet_of_dependsOnEdges_disjoint {d : ℕ} {E₁ E₂ : Set (bccGraph d).edgeSet}
    (hdisj : Disjoint E₁ E₂) {A B : Set (BCCBondConfig d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdepA : DependsOnEdges E₁ A) (hdepB : DependsOnEdges E₂ B) (p : unitInterval) :
    IndepSet A B ((bccGraph d).bondMeasure p) := by
  have hind_all : iIndepFun (fun e (ω : BCCBondConfig d) ↦ ω e) ((bccGraph d).bondMeasure p) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hind : Indep (TauCeti.Probability.blockSigma (fun e (ω : BCCBondConfig d) ↦ ω e) E₁)
      (TauCeti.Probability.blockSigma (fun e (ω : BCCBondConfig d) ↦ ω e) E₂)
      ((bccGraph d).bondMeasure p) :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hind_all
      (fun e ↦ measurable_pi_apply e) hdisj
  exact hind.indepSet_of_measurableSet (measurableSet_blockSigma_of_dependsOnEdges hA hdepA)
    (measurableSet_blockSigma_of_dependsOnEdges hB hdepB)

/-- Factorization of real probability for measurable events depending on disjoint edge sets. -/
theorem bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint {d : ℕ}
    {E₁ E₂ : Set (bccGraph d).edgeSet} (hdisj : Disjoint E₁ E₂) {A B : Set (BCCBondConfig d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdepA : DependsOnEdges E₁ A) (hdepB : DependsOnEdges E₂ B) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real (A ∩ B) =
      ((bccGraph d).bondMeasure p).real A * ((bccGraph d).bondMeasure p).real B := by
  have h := (indepSet_of_dependsOnEdges_disjoint hdisj hA hB hdepA hdepB p).measure_inter_eq_mul
  rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Independence of a finite family of measurable events depending on pairwise disjoint edge sets.
-/
theorem bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint {d : ℕ} {ι : Type*}
    (s : Finset ι) {E : ι → Set (bccGraph d).edgeSet} {A : ι → Set (BCCBondConfig d)}
    (hdisj : (s : Set ι).PairwiseDisjoint E)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdep : ∀ i ∈ s, DependsOnEdges (E i) (A i))
    (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real (⋂ i ∈ s, A i) =
      ∏ i ∈ s, ((bccGraph d).bondMeasure p).real (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    have hdisj_iJ : Disjoint (E i) (⋃ j ∈ J, E j) := by
      simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i J) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm
    have hJ_meas : MeasurableSet (⋂ j ∈ J, A j) :=
      MeasurableSet.biInter J.countable_toSet fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hJ_dep : DependsOnEdges (⋃ j ∈ J, E j) (⋂ j ∈ J, A j) :=
      DependsOnEdges.iInter fun j ↦ DependsOnEdges.iInter fun hj ↦
        (hdep j (Finset.mem_insert_of_mem hj)).mono (Set.subset_biUnion_of_mem hj)
    rw [bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint hdisj_iJ
        (hA i (Finset.mem_insert_self i J)) hJ_meas (hdep i (Finset.mem_insert_self i J)) hJ_dep p,
      ih (hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
        (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hdep j (Finset.mem_insert_of_mem hj))]

/-- **Continuity in $p$ of finite-edge events**: if $A$ depends only on a finite edge set $E$, then
$A$ is measurable and $p \mapsto \mathbb{P}_p(A)$ is continuous on $[0, 1]$. -/
theorem continuous_bondMeasure_real_of_dependsOnEdges_finset {d : ℕ}
    (E : Finset (bccGraph d).edgeSet) {A : Set (BCCBondConfig d)}
    (hdep : DependsOnEdges (E : Set (bccGraph d).edgeSet) A) :
    MeasurableSet A ∧ Continuous (fun p : unitInterval ↦ ((bccGraph d).bondMeasure p).real A) := by
  classical
  let S : Set (bccGraph d).edgeSet := (E : Set (bccGraph d).edgeSet)
  let proj : BCCBondConfig d → (S → Bool) := S.domRestrict
  let extCfg : (S → Bool) → BCCBondConfig d := fun f e ↦
    if h : e ∈ S then f ⟨e, h⟩ else false
  let F : Finset (S → Bool) := Finset.univ.filter fun f ↦ extCfg f ∈ A
  have hpre : A = proj ⁻¹' (F : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F]
    exact hdep ω (extCfg (proj ω)) fun e he ↦ by
      have heS : e ∈ S := he
      simp [extCfg, proj, heS]
  have hproj_meas : Measurable proj := Measurable.of_eval fun e : S ↦ measurable_pi_apply e.1
  have hF_meas : MeasurableSet (F : Set (S → Bool)) :=
    (Set.to_countable _).measurableSet
  have hA_meas : MeasurableSet A := hpre ▸ hF_meas.preimage hproj_meas
  refine ⟨hA_meas, ?_⟩
  have hform : (fun p : unitInterval ↦ ((bccGraph d).bondMeasure p).real A) =
      fun p : unitInterval ↦
        ∑ f ∈ F, ∏ e : S,
          (p : ℝ) ^ (f e).toNat * (1 - (p : ℝ)) ^ (1 - (f e).toNat) := by
    funext p
    rw [hpre, ← map_measureReal_apply hproj_meas hF_meas, bondMeasure_def, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_apply_finset]
  rw [hform]
  have hsum_eq : (fun p : unitInterval ↦
      ∑ f ∈ F, ∏ e : S, (p : ℝ) ^ (f e).toNat * (1 - (p : ℝ)) ^ (1 - (f e).toNat)) =
      ∑ f ∈ F, fun p : unitInterval ↦
        ∏ e : S, (p : ℝ) ^ (f e).toNat * (1 - (p : ℝ)) ^ (1 - (f e).toNat) := by
    ext p; simp
  rw [hsum_eq]
  refine Finset.sum_induction _ (fun g : unitInterval → ℝ ↦ Continuous g)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun f _ ↦ ?_
  have hprod_eq : (fun p : unitInterval ↦
      ∏ e : S, (p : ℝ) ^ (f e).toNat * (1 - (p : ℝ)) ^ (1 - (f e).toNat)) =
      ∏ e : S, fun p : unitInterval ↦
        (p : ℝ) ^ (f e).toNat * (1 - (p : ℝ)) ^ (1 - (f e).toNat) := by
    ext p; simp
  rw [hprod_eq]
  refine Finset.prod_induction _ (fun g : unitInterval → ℝ ↦ Continuous g)
    (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun e _ ↦ ?_
  exact (continuous_subtype_val.pow _).mul ((continuous_const.sub continuous_subtype_val).pow _)

end EdgeDependence

/-! ### 3. Spatial Symmetries, $k$-Cyclic Translation, and Strict-Top Clusters -/

section ClusterSymmetriesAndStrictTop

/-- Action of a vertical-preserving graph automorphism $\varphi$ on `bccBackbendCluster`. -/
theorem bccBackbendCluster_bccBondIsoMap {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z)
    (ω : BCCBondConfig d) (β : BackbendSeq) (Vhat D : Set (BCCVertex d)) :
    bccBackbendCluster (bccBondIsoMap φ ω) β Vhat D =
      φ.symm '' bccBackbendCluster ω β (φ '' Vhat) (φ '' D) := by
  ext y
  simp only [mem_bccBackbendCluster_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, π, hπ⟩
    refine ⟨φ y, ⟨φ x, ⟨x, hx, rfl⟩, π.map φ,
      (isOpenBackbendPathFromTo_bccBondIsoMap_iff φ hφ).mp hπ⟩, φ.symm_apply_apply y⟩
  · rintro ⟨z, ⟨x', ⟨x, hx, rfl⟩, π', hπ'⟩, rfl⟩
    have hmap : (π'.map φ.symm).map φ = π' := by
      simp [List.map_map, Function.comp_def]
    refine ⟨x, hx, π'.map φ.symm, (isOpenBackbendPathFromTo_bccBondIsoMap_iff φ hφ).mpr ?_⟩
    rwa [hmap, φ.apply_symm_apply]

/-- Vertical $k$-cyclic translation of `bccBackbendCluster` when $D \subseteq \mathbb{H}$,
$v_d \ge 0$, and $k \mid v_d$. -/
theorem bccBackbendCluster_bccBondShift_of_isKCyclic {d k : ℕ} {β : BackbendSeq}
    (hcyc : IsKCyclic k β) (ω : BCCBondConfig d) (Vhat D : Set (BCCVertex d))
    (hD : ∀ x ∈ D, 0 ≤ bccLastCoord d x) {v : BCCVertex d} (hv0 : 0 ≤ bccLastCoord d v)
    (hvdvd : (k : ℤ) ∣ bccLastCoord d v) :
    bccBackbendCluster (bccBondShift v ω) β Vhat D =
      (· - v) '' bccBackbendCluster ω β (bccTranslateSet Vhat v) (bccTranslateSet D v) := by
  ext y
  simp only [mem_bccBackbendCluster_iff, Set.mem_image, mem_bccTranslateSet_iff]
  constructor
  · rintro ⟨x, hx, π, hπ⟩
    exact ⟨y + v, ⟨x + v, by simpa using hx, π.map (· + v),
      (isOpenBackbendPathFromTo_bccBondShift_of_isKCyclic hcyc (hD x hx) hv0 hvdvd).mp hπ⟩,
      add_sub_cancel_right y v⟩
  · rintro ⟨z, ⟨x', hx', π', hπ'⟩, rfl⟩
    let π := π'.map (· - v)
    have hmap : π.map (· + v) = π' := by simp [π, List.map_map, Function.comp_def]
    refine ⟨x' - v, hx', π,
      (isOpenBackbendPathFromTo_bccBondShift_of_isKCyclic hcyc (hD (x' - v) hx') hv0 hvdvd).mpr ?_⟩
    simpa [hmap] using hπ'

/-- Vertical $k$-cyclic translation invariance of infinite cluster probabilities. -/
theorem bondMeasure_real_infinite_bccBackbendCluster_translate_of_isKCyclic {d k : ℕ}
    {β : BackbendSeq} (hcyc : IsKCyclic k β) (Vhat D : Set (BCCVertex d))
    (hD : ∀ x ∈ D, 0 ≤ bccLastCoord d x) {v : BCCVertex d} (hv0 : 0 ≤ bccLastCoord d v)
    (hvdvd : (k : ℤ) ∣ bccLastCoord d v) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccTranslateSet Vhat v) (bccTranslateSet D v)).Infinite} =
      ((bccGraph d).bondMeasure p).real {ω | (bccBackbendCluster ω β Vhat D).Infinite} := by
  have heq : {ω : BCCBondConfig d |
      (bccBackbendCluster ω β (bccTranslateSet Vhat v) (bccTranslateSet D v)).Infinite} =
      bccBondShift v ⁻¹' {ω | (bccBackbendCluster ω β Vhat D).Infinite} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [bccBackbendCluster_bccBondShift_of_isKCyclic hcyc ω Vhat D hD hv0 hvdvd]
    exact ⟨fun h ↦ h.image sub_left_injective.injOn, fun h ↦ h.of_image (· - v)⟩
  have hm := measurableSet_infinite_bccBackbendCluster β Vhat D
  rw [heq, ← map_measureReal_apply (measurable_bccBondShift v) hm, map_bccBondShift_bondMeasure]

/-- Strict-top open $\beta$-backbend cluster: vertices $y$ reached from $D$ in $V$ by a strict-top
open $\beta$-backbend path (all non-final vertices strictly below height $y_d$). -/
def bccStrictTopCluster {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) : Set (BCCVertex d) :=
  {y | ∃ x ∈ D, ∃ π : List (BCCVertex d), IsStrictTopOpenBackbendPath ω β Vhat x y π}

theorem bccStrictTopCluster_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) :
    bccStrictTopCluster ω β Vhat D =
      {y | ∃ x ∈ D, ∃ π : List (BCCVertex d), IsStrictTopOpenBackbendPath ω β Vhat x y π} := (rfl)

@[simp, grind =]
theorem mem_bccStrictTopCluster_iff {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat D : Set (BCCVertex d)} {y : BCCVertex d} :
    y ∈ bccStrictTopCluster ω β Vhat D ↔
      ∃ x ∈ D, ∃ π : List (BCCVertex d), IsStrictTopOpenBackbendPath ω β Vhat x y π := (Iff.rfl)

theorem bccStrictTopCluster_subset_bccBackbendCluster {d : ℕ} (ω : BCCBondConfig d)
    (β : BackbendSeq) (Vhat D : Set (BCCVertex d)) :
    bccStrictTopCluster ω β Vhat D ⊆ bccBackbendCluster ω β Vhat D := by
  rintro y ⟨x, hx, π, hπ⟩
  exact mem_bccBackbendCluster_iff.mpr ⟨x, hx, π, (isStrictTopOpenBackbendPath_iff.mp hπ).1⟩

theorem bccStrictTopCluster_mono {d : ℕ} {ω₁ ω₂ : BCCBondConfig d} (hω : ω₁ ≤ ω₂)
    {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂) {V₁ V₂ : Set (BCCVertex d)} (hV : V₁ ⊆ V₂)
    {D₁ D₂ : Set (BCCVertex d)} (hD : D₁ ⊆ D₂) :
    bccStrictTopCluster ω₁ β₁ V₁ D₁ ⊆ bccStrictTopCluster ω₂ β₂ V₂ D₂ := by
  rintro y ⟨x, hx, π, hπ⟩
  obtain ⟨hopen, hst⟩ := isStrictTopOpenBackbendPath_iff.mp hπ
  exact mem_bccStrictTopCluster_iff.mpr
    ⟨x, hD hx, π, isStrictTopOpenBackbendPath_iff.mpr ⟨hopen.mono hω hβ hV, hst⟩⟩

theorem measurableSet_mem_bccStrictTopCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) (y : BCCVertex d) :
    MeasurableSet {ω : BCCBondConfig d | y ∈ bccStrictTopCluster ω β Vhat D} := by
  have hsub : {ω : BCCBondConfig d | y ∈ bccStrictTopCluster ω β Vhat D} =
      ⋃ (x : D) (π : {l : List (BCCVertex d) //
          IsBackbendPathFromTo β Vhat x.1 y l ∧
            ∀ (i : ℕ) (hi : i < l.length - 1), bccLastCoord d l[i] < bccLastCoord d y}),
        ⋂ j : Fin (π.1.length - 1),
          {ω : BCCBondConfig d | ((bccGraph d).bondOpenGraph ω).Adj π.1[j.1] π.1[j.1 + 1]} := by
    ext ω
    simp only [mem_bccStrictTopCluster_iff, Set.mem_iUnion, Set.mem_iInter,
      isStrictTopOpenBackbendPath_iff, isOpenBackbendPathFromTo_iff, isOpenBCCPath_iff]
    constructor
    · rintro ⟨x, hx, π, ⟨hback, ⟨_, hchain⟩⟩, hst⟩
      refine ⟨⟨x, hx⟩, ⟨π, hback, hst⟩, fun j ↦ ?_⟩
      have hj : j.1 + 1 < π.length := Nat.add_lt_of_lt_sub j.2
      exact List.IsChain.getElem hchain j.1 hj
    · rintro ⟨⟨x, hx⟩, ⟨π, hback, hst⟩, hadj⟩
      refine ⟨x, hx, π, ⟨hback, (isBackbendPathFromTo_iff.mp hback).2.1,
        List.isChain_iff_getElem.mpr fun i hi ↦ hadj ⟨i, Nat.lt_sub_of_add_lt hi⟩⟩, hst⟩
  rw [hsub]
  refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun π ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hadj : (bccGraph d).Adj π.1[j.1] π.1[j.1 + 1]
  · simp only [bondOpenGraph_adj, hadj, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · have hempty : {ω : BCCBondConfig d |
        ((bccGraph d).bondOpenGraph ω).Adj π.1[j.1] π.1[j.1 + 1]} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h ↦ hadj ((bondOpenGraph_adj _ _ _ _).mp h).1
    rw [hempty]; exact MeasurableSet.empty

theorem dependsOnEdges_mem_bccStrictTopCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) (y : BCCVertex d) :
    DependsOnEdges (bccVertexEdges Vhat)
      {ω | y ∈ bccStrictTopCluster ω β Vhat D} := fun ω₁ ω₂ heq ↦ by
  simp only [Set.mem_ofPred_eq, mem_bccStrictTopCluster_iff, isStrictTopOpenBackbendPath_iff,
    isOpenBackbendPathFromTo_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ exists_congr fun π ↦
    and_congr_left fun _ ↦ and_congr_right fun _ ↦ dependsOnEdges_isOpenBCCPath Vhat π ω₁ ω₂ heq

theorem bccStrictTopCluster_bccBondIsoMap {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z)
    (ω : BCCBondConfig d) (β : BackbendSeq) (Vhat D : Set (BCCVertex d)) :
    bccStrictTopCluster (bccBondIsoMap φ ω) β Vhat D =
      φ.symm '' bccStrictTopCluster ω β (φ '' Vhat) (φ '' D) := by
  ext y
  simp only [mem_bccStrictTopCluster_iff, Set.mem_image, isStrictTopOpenBackbendPath_iff]
  constructor
  · rintro ⟨x, hx, π, hπ, hst⟩
    refine ⟨φ y, ⟨φ x, ⟨x, hx, rfl⟩, π.map φ,
      (isOpenBackbendPathFromTo_bccBondIsoMap_iff φ hφ).mp hπ, fun i hi ↦ ?_⟩,
      φ.symm_apply_apply y⟩
    rw [List.length_map] at hi
    rw [List.getElem_map, hφ, hφ]
    exact hst i hi
  · rintro ⟨z, ⟨x', ⟨x, hx, rfl⟩, π', hπ', hst'⟩, rfl⟩
    have hmap : (π'.map φ.symm).map φ = π' := by simp [List.map_map, Function.comp_def]
    refine ⟨x, hx, π'.map φ.symm, (isOpenBackbendPathFromTo_bccBondIsoMap_iff φ hφ).mpr ?_,
      fun i hi ↦ ?_⟩
    · rwa [hmap, φ.apply_symm_apply]
    · rw [List.length_map] at hi
      rw [List.getElem_map, ← hφ (φ.symm π'[i]), φ.apply_symm_apply, ← hφ (φ.symm z),
        φ.apply_symm_apply]
      exact hst' i hi

theorem bccStrictTopCluster_bccBondShift_of_isKCyclic {d k : ℕ} {β : BackbendSeq}
    (hcyc : IsKCyclic k β) (ω : BCCBondConfig d) (Vhat D : Set (BCCVertex d))
    (hD : ∀ x ∈ D, 0 ≤ bccLastCoord d x) {v : BCCVertex d} (hv0 : 0 ≤ bccLastCoord d v)
    (hvdvd : (k : ℤ) ∣ bccLastCoord d v) :
    bccStrictTopCluster (bccBondShift v ω) β Vhat D =
      (· - v) '' bccStrictTopCluster ω β (bccTranslateSet Vhat v) (bccTranslateSet D v) := by
  ext y
  simp only [mem_bccStrictTopCluster_iff, Set.mem_image, mem_bccTranslateSet_iff,
    isStrictTopOpenBackbendPath_iff]
  constructor
  · rintro ⟨x, hx, π, hπ, hst⟩
    refine ⟨y + v, ⟨x + v, by simpa using hx, π.map (· + v),
      (isOpenBackbendPathFromTo_bccBondShift_of_isKCyclic hcyc (hD x hx) hv0 hvdvd).mp hπ,
      fun i hi ↦ ?_⟩, add_sub_cancel_right y v⟩
    rw [List.length_map] at hi
    rw [List.getElem_map, map_add, map_add]
    exact add_lt_add_left (hst i hi) _
  · rintro ⟨z, ⟨x', hx', π', hπ', hst'⟩, rfl⟩
    let π := π'.map (· - v)
    have hmap : π.map (· + v) = π' := by simp [π, List.map_map, Function.comp_def]
    refine ⟨x' - v, hx', π,
      (isOpenBackbendPathFromTo_bccBondShift_of_isKCyclic hcyc (hD (x' - v) hx') hv0 hvdvd).mpr ?_,
      fun i hi ↦ ?_⟩
    · simpa [hmap] using hπ'
    · rw [List.length_map] at hi
      simp only [π, List.getElem_map, map_sub]
      exact sub_lt_sub_right (hst' i hi) _

/-- Transitivity of strict-top inclusion: if $D_1 \subseteq \mathrm{bccStrictTopCluster}(V_1, D_0)$
with all vertices of $D_1$ at height $h_1$, $D_2 \subseteq \mathrm{bccStrictTopCluster}(V_2, D_1)$
with $V_2 \subseteq \{u \mid h_1 \le u_d\}$, and every $w \in D_2$ satisfies $h_1 < w_d$, then
$D_2 \subseteq \mathrm{bccStrictTopCluster}(V_1 \cup V_2, D_0)$. -/
theorem bccStrictTopCluster_trans {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₁ V₂ D₀ D₁ D₂ : Set (BCCVertex d)} {h₁ : ℤ}
    (hD₁ : D₁ ⊆ bccStrictTopCluster ω β V₁ D₀)
    (hD₁_ht : ∀ y ∈ D₁, bccLastCoord d y = h₁)
    (hD₂ : D₂ ⊆ bccStrictTopCluster ω β V₂ D₁)
    (hV₂_ge : ∀ u ∈ V₂, h₁ ≤ bccLastCoord d u)
    (hD₂_gt : ∀ w ∈ D₂, h₁ < bccLastCoord d w) :
    D₂ ⊆ bccStrictTopCluster ω β (V₁ ∪ V₂) D₀ := by
  intro w hw
  obtain ⟨y, hy, π₂, hπ₂⟩ := mem_bccStrictTopCluster_iff.mp (hD₂ hw)
  obtain ⟨x, hx, π₁, hπ₁⟩ := mem_bccStrictTopCluster_iff.mp (hD₁ hy)
  have hy_ht : bccLastCoord d y = h₁ := hD₁_ht y hy
  have hπ₂_mem : ∀ u ∈ π₂, u ∈ V₂ :=
    (isBCCPath_iff.mp (isBackbendPathFromTo_iff.mp
      (isOpenBackbendPathFromTo_iff.mp (isStrictTopOpenBackbendPath_iff.mp hπ₂).1).1).2.1).2.2.1
  exact mem_bccStrictTopCluster_iff.mpr ⟨x, hx, π₁ ++ π₂.tail,
    hπ₁.append_tail hπ₂ (fun u hu ↦ hy_ht ▸ hV₂_ge u (hπ₂_mem u hu))
      (hy_ht ▸ hD₂_gt w hw)⟩

end ClusterSymmetriesAndStrictTop

/-! ### 4. Horizontal-Shift Zero–One Law and Seed-Box Survival Limit (Liggett VI.1.10(d)) -/

section SeedBoxSurvivalLimit

/-- Horizontal basis vector $(2, 0, \dots, 0) \in \mathbb{V}$ used for the horizontal-shift 0–1
law. -/
def bccHorizBasis (d : ℕ) : BCCVertex d :=
  bccEvenVertex fun i ↦ if i.1 = 0 then 1 else 0

theorem bccHorizBasis_apply_zero {d : ℕ} (hd : 1 ≤ d) :
    (bccHorizBasis d).1 ⟨0, hd⟩ = 2 := by
  simp [bccHorizBasis]

theorem bccLastCoord_bccHorizBasis {d : ℕ} (hd : 2 ≤ d) :
    bccLastCoord d (bccHorizBasis d) = 0 := by
  rw [bccLastCoord_of_pos (by omega), bccHorizBasis, bccEvenVertex_val_apply]
  have hne : d - 1 ≠ 0 := by omega
  simp [hne]

/-- **Horizontal-shift zero–one law**: any measurable event $A \subseteq \Omega$ invariant under
shifting by $v = (2, 0, \dots, 0)$ (for $d \ge 2$) has probability $0$ or $1$ under
`bondMeasure p`. -/
theorem bondMeasure_real_eq_zero_or_one_of_horizShift_inv {d : ℕ} (hd : 2 ≤ d)
    (p : unitInterval) {A : Set (BCCBondConfig d)} (hA : MeasurableSet A)
    (hinv : bccBondShift (bccHorizBasis d) ⁻¹' A = A) :
    ((bccGraph d).bondMeasure p).real A = 0 ∨ ((bccGraph d).bondMeasure p).real A = 1 := by
  let μ := (bccGraph d).bondMeasure p
  have hiter_inv : ∀ n : ℕ, bccBondShift (n • bccHorizBasis d) ⁻¹' A = A := by
    intro n
    induction n with
    | zero => ext ω; simp
    | succ n ih =>
      have hcomp : bccBondShift (bccHorizBasis d + n • bccHorizBasis d) =
          bccBondShift (bccHorizBasis d) ∘ bccBondShift (n • bccHorizBasis d) := by
        funext ω; exact (bccBondShift_add _ _ ω).symm
      rw [succ_nsmul', hcomp, Set.preimage_comp, hinv, ih]
  have h01 : μ A = 0 ∨ μ A = 1 := by
    have h := TauCeti.MeasureTheory.measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul
      (μ := μ) (s := A) fun ε hε ↦ ?_
    · rcases h with h0 | h1
      · left; exact h0
      · right; simpa [μ] using h1
    have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    obtain ⟨F, S, hS, hdiff⟩ :=
      TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt (ρ := μ) hA.nullMeasurableSet hε_pos
    let t : Set (BCCBondConfig d) := MeasureTheory.cylinder F S
    have ht_meas : MeasurableSet t := MeasurableSet.cylinder F hS
    have ht_dep : DependsOnEdges (F : Set (bccGraph d).edgeSet) t := fun ω₁ ω₂ heq ↦ by
      simp only [t, MeasureTheory.mem_cylinder]
      have hrestrict : F.restrict ω₁ = F.restrict ω₂ := by
        funext e; exact heq e.1 e.2
      rw [hrestrict]
    let bound : ℕ := F.sup fun e ↦
      Sym2.lift ⟨fun x y ↦ max (x.1 ⟨0, by omega⟩).natAbs (y.1 ⟨0, by omega⟩).natAbs,
        fun x y ↦ max_comm _ _⟩ e.1
    let n : ℕ := bound + 1
    let v : BCCVertex d := n • bccHorizBasis d
    let t' : Set (BCCBondConfig d) := bccBondShift v ⁻¹' t
    have ht'_meas : MeasurableSet t' := ht_meas.preimage (measurable_bccBondShift v)
    let F' : Set (bccGraph d).edgeSet := ((bccTranslateIso v).toHom.mapEdgeSet) '' (F : Set _)
    have ht'_dep : DependsOnEdges F' t' := fun ω₁ ω₂ heq ↦ by
      refine ht_dep (bccBondShift v ω₁) (bccBondShift v ω₂) fun e he ↦ ?_
      rw [bccBondShift_apply, bccBondShift_apply]
      exact heq ((bccTranslateIso v).toHom.mapEdgeSet e) ⟨e, he, rfl⟩
    have hdisj : Disjoint (F : Set (bccGraph d).edgeSet) F' := by
      rw [Set.disjoint_left]
      rintro e₁ he₁ ⟨e₂, he₂, heq⟩
      have hle1 : Sym2.lift ⟨fun x y ↦ max (x.1 ⟨0, by omega⟩).natAbs (y.1 ⟨0, by omega⟩).natAbs,
          fun x y ↦ max_comm _ _⟩ e₁.1 ≤ bound :=
        Finset.le_sup (f := fun e : (bccGraph d).edgeSet ↦
          Sym2.lift ⟨fun x y ↦ max (x.1 ⟨0, by omega⟩).natAbs (y.1 ⟨0, by omega⟩).natAbs,
            fun x y ↦ max_comm _ _⟩ e.1) he₁
      have hle2 : Sym2.lift ⟨fun x y ↦ max (x.1 ⟨0, by omega⟩).natAbs (y.1 ⟨0, by omega⟩).natAbs,
          fun x y ↦ max_comm _ _⟩ e₂.1 ≤ bound :=
        Finset.le_sup (f := fun e : (bccGraph d).edgeSet ↦
          Sym2.lift ⟨fun x y ↦ max (x.1 ⟨0, by omega⟩).natAbs (y.1 ⟨0, by omega⟩).natAbs,
            fun x y ↦ max_comm _ _⟩ e.1) he₂
      rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
      induction s₁ using Sym2.ind with | _ x₁ y₁ =>
      induction s₂ using Sym2.ind with | _ x₂ y₂ =>
      have hval := congrArg Subtype.val heq
      change Sym2.map (bccTranslateIso v) s(x₂, y₂) = s(x₁, y₁) at hval
      rw [Sym2.map_mk, bccTranslateIso_apply, bccTranslateIso_apply] at hval
      have hv0 : v.1 ⟨0, by omega⟩ = 2 * (n : ℤ) := by
        simp only [v, BCCVertex.nsmul_val_apply, bccHorizBasis_apply_zero (by omega : 1 ≤ d),
          nsmul_eq_mul]
        ring
      dsimp only [Sym2.lift_mk] at hle1 hle2
      rcases Sym2.eq_iff.mp hval with ⟨hx, _⟩ | ⟨hx, _⟩
      · have h0 := congrArg (fun z : BCCVertex d ↦ z.1 ⟨0, by omega⟩) hx
        simp only [BCCVertex.add_val_apply, hv0] at h0
        omega
      · have h0 := congrArg (fun z : BCCVertex d ↦ z.1 ⟨0, by omega⟩) hx
        simp only [BCCVertex.add_val_apply, hv0] at h0
        omega
    have hreal_diff : μ.real (symmDiff t A) < ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hdiff
    have hreal_diff' : μ.real (symmDiff t' A) < ε := by
      have hsymm : symmDiff t' A = bccBondShift v ⁻¹' (symmDiff t A) := by
        ext ω
        have hAeq : ω ∈ A ↔ bccBondShift v ω ∈ A := by
          rw [← Set.mem_preimage, hiter_inv n]
        simp only [t', Set.mem_symmDiff, Set.mem_preimage, hAeq]
      rw [hsymm, ← map_measureReal_apply (measurable_bccBondShift v) (ht_meas.symmDiff hA),
        map_bccBondShift_bondMeasure]
      exact hreal_diff
    exact ⟨t, t', hreal_diff, hreal_diff',
      bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint hdisj ht_meas ht'_meas ht_dep
        ht'_dep p⟩
  rcases h01 with h0 | h1
  · left; simp [measureReal_def, μ, h0]
  · right; simp [measureReal_def, μ, h1]

/-- **Seed-box survival limit (Liggett VI.1.10(d))**: if $d \ge 2$, $V \subseteq \mathbb{H}$ is
invariant under horizontal shifts ($v_d = 0$), and $\theta^\beta_V(p) > 0$, then
$\mathbb{P}_p(|C^\beta_V(B([-r, r]^{d-1} \times 0))| = \infty) \to 1$ as $r \to \infty$. -/
theorem tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one {d : ℕ} (hd : 2 ≤ d)
    (β : BackbendSeq) (V : Set (BCCVertex d))
    (hV_shift : ∀ v : BCCVertex d, bccLastCoord d v = 0 → bccTranslateSet V v = V)
    (p : unitInterval) (hpos : 0 < bccTheta d β V p) :
    Tendsto (fun r : ℕ ↦ ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β V (bccSeedBox d r)).Infinite}) atTop (𝓝 1) := by
  let μ := (bccGraph d).bondMeasure p
  let E : ℕ → Set (BCCBondConfig d) := fun r ↦
    {ω | (bccBackbendCluster ω β V (bccSeedBox d r)).Infinite}
  let E_inf : Set (BCCBondConfig d) := ⋃ r : ℕ, E r
  have hE_meas : ∀ r, MeasurableSet (E r) := fun r ↦
    measurableSet_infinite_bccBackbendCluster β V (bccSeedBox d r)
  have hE_mono : Monotone E := fun r₁ r₂ hr ω hω ↦
    hω.mono (bccBackbendCluster_mono le_rfl le_rfl Set.Subset.rfl (bccSeedBox_mono hr))
  have hE_inf_meas : MeasurableSet E_inf := MeasurableSet.iUnion hE_meas
  have hE_inf_eq : E_inf = {ω | ∃ x : BCCVertex d, bccLastCoord d x = 0 ∧
      (bccBackbendCluster ω β V {x}).Infinite} := by
    ext ω
    simp only [E_inf, E, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hinf⟩
      obtain ⟨x, hx, ray, hray⟩ :=
        (infinite_bccBackbendCluster_iff_exists_ray (finite_bccSeedBox d r)).mp hinf
      exact ⟨x, (mem_bccSeedBox_iff.mp hx).2,
        (infinite_bccBackbendCluster_iff_exists_ray (Set.finite_singleton x)).mpr
          ⟨x, rfl, ray, hray⟩⟩
    · rintro ⟨x, hx0, hinf⟩
      let r : ℕ := Finset.univ.sup fun i : Fin d ↦ (x.1 i).natAbs
      refine ⟨r, hinf.mono (bccBackbendCluster_mono le_rfl le_rfl Set.Subset.rfl ?_)⟩
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, mem_bccSeedBox_iff]
      refine ⟨fun i _ ↦ ?_, hx0⟩
      have hi : (x.1 i).natAbs ≤ r :=
        Finset.le_sup (f := fun j : Fin d ↦ (x.1 j).natAbs) (Finset.mem_univ i)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi
  have hinv : bccBondShift (bccHorizBasis d) ⁻¹' E_inf = E_inf := by
    ext ω
    rw [Set.mem_preimage, hE_inf_eq]
    simp only [Set.mem_ofPred_eq]
    have hhb : bccLastCoord d (bccHorizBasis d) = 0 := bccLastCoord_bccHorizBasis hd
    constructor
    · rintro ⟨x, hx0, hinf⟩
      refine ⟨x + bccHorizBasis d, by simp [hx0, hhb], ?_⟩
      rw [bccBackbendCluster_bccBondShift ω β V {x} hhb, hV_shift _ hhb,
        bccTranslateSet_singleton] at hinf
      exact hinf.of_image (· - bccHorizBasis d)
    · rintro ⟨x, hx0, hinf⟩
      refine ⟨x - bccHorizBasis d, by simp [hx0, hhb], ?_⟩
      rw [bccBackbendCluster_bccBondShift ω β V {x - bccHorizBasis d} hhb, hV_shift _ hhb,
        bccTranslateSet_singleton, sub_add_cancel]
      exact hinf.image sub_left_injective.injOn
  have hpos_inf : 0 < μ.real E_inf := by
    refine hpos.trans_le ?_
    rw [bccTheta_def]
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
    rw [hE_inf_eq]
    exact ⟨0, by simp, bccOriginCluster_def ω β V ▸ hω⟩
  have hE_inf_one : μ.real E_inf = 1 := by
    rcases bondMeasure_real_eq_zero_or_one_of_horizShift_inv hd p hE_inf_meas hinv with h0 | h1
    · linarith
    · exact h1
  have htend_enn : Tendsto (fun r ↦ μ (E r)) atTop (𝓝 (μ E_inf)) :=
    tendsto_measure_iUnion_atTop hE_mono
  have htend_real : Tendsto (fun r ↦ μ.real (E r)) atTop (𝓝 (μ.real E_inf)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ E_inf)).tendsto.comp htend_enn
  rwa [hE_inf_one] at htend_real

/-- Corollaries of `tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one`: for any
$\eta < 1$, $k \ge 1$, and $M \in \mathbb{N}$, there exists $r^* \in 2 k \mathbb{N}$ with
$M \le 2 r^*$ such that $\mathbb{P}_p(|C^\beta_V(B([-r^*, r^*]^{d-1} \times 0))| = \infty) > \eta$.
-/
theorem exists_seedBox_survival_gt {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (β : BackbendSeq)
    (V : Set (BCCVertex d))
    (hV_shift : ∀ v : BCCVertex d, bccLastCoord d v = 0 → bccTranslateSet V v = V)
    (p : unitInterval) (hpos : 0 < bccTheta d β V p) (M : ℕ) {η : ℝ} (hη : η < 1) :
    ∃ rStar : ℕ, 0 < rStar ∧ (2 * k) ∣ rStar ∧ M ≤ 2 * rStar ∧
      η < ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β V (bccSeedBox d rStar)).Infinite} := by
  have htend :=
    tendsto_bondMeasure_real_infinite_bccBackbendCluster_seedBox_one hd β V hV_shift p hpos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hη))
  let m : ℕ := max 1 (max N M)
  let rStar : ℕ := 2 * k * m
  have hr_pos : 0 < rStar := Nat.mul_pos (Nat.mul_pos (by decide) hk) (by omega)
  have hN_le : N ≤ rStar := by
    have : m ≤ rStar := Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) hk)
    omega
  refine ⟨rStar, hr_pos, ⟨m, rfl⟩, ?_, hN rStar hN_le⟩
  have : m ≤ rStar := Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) hk)
  omega

end SeedBoxSurvivalLimit

/-! ### 5. Unified One-Dimensional Cylinder Extinction ($p < 1$) -/

section OneDimCylinderExtinction

/-- **Unified 1D cylinder cut extinction**: let $p < 1$, let $V \subseteq \mathbb{V}$, and let
$D \subseteq \mathbb{V}$ be finite. Suppose a coordinate $c : \mathrm{Fin}\,d$ has uniformly
bounded slices $S_n = \{x \in V \mid x_c = n\}$ for all $n \in \mathbb{Z}$ (of size $\le M$).
Then $\mathbb{P}_p(|C^\beta_V(D)| = \infty) = 0$. -/
theorem bondMeasure_real_infinite_bccBackbendCluster_eq_zero_of_boundedSlices {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d) (M : ℕ) (β : BackbendSeq) (V D : Set (BCCVertex d)) (hD : D.Finite)
    (hslice : ∀ n : ℤ, ∃ F : Finset (BCCVertex d),
      (F : Set (BCCVertex d)) = {x ∈ V | x.1 c = n} ∧ F.card ≤ M)
    {p : unitInterval} (hp : (p : ℝ) < 1) :
    ((bccGraph d).bondMeasure p).real {ω | (bccBackbendCluster ω β V D).Infinite} = 0 := by
  classical
  let μ := (bccGraph d).bondMeasure p
  choose F hFeq hFcard using hslice
  let cutEdges (n : ℤ) : Finset (bccGraph d).edgeSet :=
    (F n).biUnion fun x ↦ ((bccNeighbors x).filter (· ∈ F (n + 1))).attach.image fun y ↦
      ⟨s(x, y.1), (bccGraph d).mem_edgeSet.mpr
        (mem_bccNeighbors_iff.mp (Finset.mem_filter.mp y.2).1)⟩
  have hmem_cut : ∀ (n : ℤ) {x y : BCCVertex d} (hadj : (bccGraph d).Adj x y),
      x ∈ F n → y ∈ F (n + 1) →
      (⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈ cutEdges n := by
    intro n x y hadj hx hy
    rw [Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_image.mpr
      ⟨⟨y, Finset.mem_filter.mpr ⟨mem_bccNeighbors_iff.mpr hadj, hy⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hcut_card : ∀ n : ℤ, (cutEdges n).card ≤ M * 2 ^ d := fun n ↦ by
    refine Finset.card_biUnion_le.trans ?_
    have hsum : (∑ x ∈ F n, (((bccNeighbors x).filter (· ∈ F (n + 1))).attach.image
        fun y ↦ (⟨s(x, y.1), (bccGraph d).mem_edgeSet.mpr
          (mem_bccNeighbors_iff.mp (Finset.mem_filter.mp y.2).1)⟩ : (bccGraph d).edgeSet)).card) ≤
        ∑ _x ∈ F n, 2 ^ d := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      exact (Finset.card_filter_le _ _).trans (card_bccNeighbors_of_pos hd x).le
    refine hsum.trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hFcard n)
  have hcut_disj : Pairwise fun n₁ n₂ : ℤ ↦
      Disjoint (cutEdges n₁ : Set (bccGraph d).edgeSet)
        (cutEdges n₂ : Set (bccGraph d).edgeSet) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_coe, Finset.mem_biUnion] at he₁ he₂
    obtain ⟨x₁, hx₁, hm₁⟩ := he₁
    obtain ⟨⟨y₁, hy₁⟩, _, heq₁⟩ := Finset.mem_image.mp hm₁
    obtain ⟨x₂, hx₂, hm₂⟩ := he₂
    obtain ⟨⟨y₂, hy₂⟩, _, heq₂⟩ := Finset.mem_image.mp hm₂
    have hy₁F : y₁ ∈ F (n₁ + 1) := (Finset.mem_filter.mp hy₁).2
    have hy₂F : y₂ ∈ F (n₂ + 1) := (Finset.mem_filter.mp hy₂).2
    have hx₁c : x₁.1 c = n₁ := (by rw [← Finset.mem_coe, hFeq] at hx₁; exact hx₁.2)
    have hy₁c : y₁.1 c = n₁ + 1 := (by rw [← Finset.mem_coe, hFeq] at hy₁F; exact hy₁F.2)
    have hx₂c : x₂.1 c = n₂ := (by rw [← Finset.mem_coe, hFeq] at hx₂; exact hx₂.2)
    have hy₂c : y₂.1 c = n₂ + 1 := (by rw [← Finset.mem_coe, hFeq] at hy₂F; exact hy₂F.2)
    have hsym := congrArg Subtype.val (heq₁.trans heq₂.symm)
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨hxy, hyx⟩
    · exact hne (hx₁c.symm.trans hx₂c)
    · subst hxy hyx
      have : n₁ = n₁ + 1 + 1 := calc
        n₁ = x₁.1 c := hx₁c.symm
        _ = n₂ + 1 := hy₂c
        _ = y₁.1 c + 1 := by rw [hx₂c]
        _ = n₁ + 1 + 1 := by rw [hy₁c]
      omega
  let Cut (n : ℤ) : Set (BCCBondConfig d) := {ω | ∀ e ∈ cutEdges n, ω e = false}
  have hCut_prob : ∀ n : ℤ, (1 - (p : ℝ)) ^ (M * 2 ^ d) ≤ μ.real (Cut n) := fun n ↦ by
    rw [bondMeasure_real_forall_closed]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) (hcut_card n)
  have hCut_meas : ∀ n : ℤ, MeasurableSet (Cut n) := fun n ↦
    (continuous_bondMeasure_real_of_dependsOnEdges_finset (cutEdges n)
      (fun ω₁ ω₂ heq ↦ forall₂_congr fun e he ↦ by rw [heq e he])).1
  have hCut_dep : ∀ n : ℤ, DependsOnEdges (cutEdges n : Set (bccGraph d).edgeSet) (Cut n) :=
    fun n ω₁ ω₂ heq ↦ forall₂_congr fun e he ↦ by rw [heq e he]
  let q : ℝ := 1 - (1 - (p : ℝ)) ^ (M * 2 ^ d)
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have hpos : 0 < (1 - (p : ℝ)) ^ (M * 2 ^ d) := pow_pos (sub_pos.mpr hp) _
    linarith
  have hnoCut : ∀ (f : ℕ → ℤ), Function.Injective f →
      μ.real {ω | ∀ k : ℕ, ω ∉ Cut (f k)} = 0 := by
    intro f hfinj
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hq_lt1
    have hsub : {ω | ∀ k : ℕ, ω ∉ Cut (f k)} ⊆ ⋂ k ∈ Finset.range K, (Cut (f k))ᶜ :=
      fun ω hω ↦ Set.mem_iInter₂.mpr fun k _ ↦ hω k
    have hle := measureReal_mono hsub (measure_ne_top μ _)
    have hprod : μ.real (⋂ k ∈ Finset.range K, (Cut (f k))ᶜ) =
        ∏ k ∈ Finset.range K, μ.real (Cut (f k))ᶜ :=
      bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint (Finset.range K)
        (fun i _ j _ hij ↦ hcut_disj (hfinj.ne hij))
        (fun k _ ↦ (hCut_meas (f k)).compl)
        (fun k _ ↦ (hCut_dep (f k)).compl) p
    have hterm : ∀ k ∈ Finset.range K, μ.real (Cut (f k))ᶜ ≤ q := fun k _ ↦ by
      rw [probReal_compl_eq_one_sub (hCut_meas (f k))]
      linarith [hCut_prob (f k)]
    have hprod_le : ∏ k ∈ Finset.range K, μ.real (Cut (f k))ᶜ ≤ q ^ K := by
      calc ∏ k ∈ Finset.range K, μ.real (Cut (f k))ᶜ
          ≤ ∏ _k ∈ Finset.range K, q :=
            Finset.prod_le_prod₀ (fun k _ ↦ measureReal_nonneg) hterm
        _ = q ^ K := by simp
    linarith
  let R : ℕ := hD.toFinset.sup fun x ↦ (x.1 c).natAbs
  have hD_bnd : ∀ x ∈ D, -(R : ℤ) ≤ x.1 c ∧ x.1 c ≤ (R : ℤ) := fun x hx ↦ by
    have hle : (x.1 c).natAbs ≤ R :=
      Finset.le_sup (f := fun y : BCCVertex d ↦ (y.1 c).natAbs) ((Set.Finite.mem_toFinset _).mpr hx)
    omega
  have hsub_union : {ω | (bccBackbendCluster ω β V D).Infinite} ⊆
      {ω | ∀ k : ℕ, ω ∉ Cut ((R : ℤ) + (k : ℤ))} ∪
      {ω | ∀ k : ℕ, ω ∉ Cut (-(R : ℤ) - 1 - (k : ℤ))} := by
    intro ω hinf
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, Classical.not_not] at hnot
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hnot
    set n₁ : ℤ := (R : ℤ) + (k₁ : ℤ)
    set n₂ : ℤ := -(R : ℤ) - 1 - (k₂ : ℤ)
    have hclus_sub : bccBackbendCluster ω β V D ⊆
        ⋃ n ∈ Finset.Icc (n₂ + 1) n₁, (F n : Set (BCCVertex d)) := by
      intro y hy
      obtain ⟨x, hxD, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hy
      obtain ⟨hback, hopen_path⟩ := isOpenBackbendPathFromTo_iff.mp hπ
      have hback' := isBackbendPathFromTo_iff.mp hback
      have hpath' := isBCCPath_iff.mp hback'.2.1
      have hopen' := isOpenBCCPath_iff.mp hopen_path
      have hpath_bnd : ∀ (i : ℕ) (hi : i < π.length),
          n₂ + 1 ≤ π[i].1 c ∧ π[i].1 c ≤ n₁ := by
        intro i
        induction i with
        | zero =>
          intro hi
          have h0 : π[0] = x := by
            cases π with | nil => simp at hi | cons a xs => simpa using hback'.2.2.1
          rw [h0]
          have := hD_bnd x hxD
          omega
        | succ i ih =>
          intro hi
          have hprev := ih (Nat.lt_of_succ_lt hi)
          have hadj_open := List.IsChain.getElem hopen'.2 i hi
          obtain ⟨hadj, hopen⟩ := (bondOpenGraph_adj _ _ _ _).mp hadj_open
          have hstep := (bccGraph_adj.mp hadj).2 c
          have hmem_i : π[i] ∈ V := hpath'.2.2.1 _ (List.getElem_mem _)
          have hmem_succ : π[i + 1] ∈ V := hpath'.2.2.1 _ (List.getElem_mem _)
          have hdiff_cases := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hstep
          have hne_up : π[i + 1].1 c ≠ n₁ + 1 := by
            intro hup
            have hi_eq : π[i].1 c = n₁ := by omega
            have hxiF : π[i] ∈ F n₁ := by rw [← Finset.mem_coe, hFeq]; exact ⟨hmem_i, hi_eq⟩
            have hyiF : π[i + 1] ∈ F (n₁ + 1) := by
              rw [← Finset.mem_coe, hFeq]; exact ⟨hmem_succ, hup⟩
            have hclosed := hk₁ _ (hmem_cut n₁ hadj hxiF hyiF)
            rw [hopen] at hclosed
            exact Bool.noConfusion hclosed
          have hne_dn : π[i + 1].1 c ≠ n₂ := by
            intro hdn
            have hi_eq : π[i].1 c = n₂ + 1 := by omega
            have hxiF : π[i + 1] ∈ F n₂ := by
              rw [← Finset.mem_coe, hFeq]; exact ⟨hmem_succ, hdn⟩
            have hyiF : π[i] ∈ F (n₂ + 1) := by
              rw [← Finset.mem_coe, hFeq]; exact ⟨hmem_i, hi_eq⟩
            have hclosed := hk₂ _ (hmem_cut n₂ hadj.symm hxiF hyiF)
            have hsym : (⟨s(π[i + 1], π[i]), (bccGraph d).mem_edgeSet.mpr hadj.symm⟩ :
                (bccGraph d).edgeSet) =
                ⟨s(π[i], π[i + 1]), (bccGraph d).mem_edgeSet.mpr hadj⟩ := by
              ext1; exact Sym2.eq_swap
            rw [hsym, hopen] at hclosed
            exact Bool.noConfusion hclosed
          omega
      have hy_mem : y ∈ π := List.mem_of_getLast? hback'.2.2.2.1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy_mem
      have hjb := hpath_bnd j hj
      refine Set.mem_biUnion (Finset.mem_Icc.mpr hjb) ?_
      rw [hFeq]
      exact ⟨hpath'.2.2.1 _ (List.getElem_mem _), rfl⟩
    have hfin_uni : (⋃ n ∈ Finset.Icc (n₂ + 1) n₁, (F n : Set (BCCVertex d))).Finite :=
      (Finset.Icc (n₂ + 1) n₁).finite_toSet.biUnion fun _ _ ↦ Finset.finite_toSet _
    exact hinf (hfin_uni.subset hclus_sub)
  have h1 := hnoCut (fun k : ℕ ↦ (R : ℤ) + (k : ℤ)) fun a b h ↦ by
    dsimp only at h
    exact Int.ofNat.inj (add_left_cancel h)
  have h2 := hnoCut (fun k : ℕ ↦ -(R : ℤ) - 1 - (k : ℤ)) fun a b h ↦ by
    dsimp only at h
    have h' : (a : ℤ) = (b : ℤ) := by linarith
    exact Int.ofNat.inj h'
  refine le_antisymm ?_ measureReal_nonneg
  calc μ.real {ω | (bccBackbendCluster ω β V D).Infinite}
      ≤ μ.real ({ω | ∀ k : ℕ, ω ∉ Cut ((R : ℤ) + (k : ℤ))} ∪
          {ω | ∀ k : ℕ, ω ∉ Cut (-(R : ℤ) - 1 - (k : ℤ))}) :=
        measureReal_mono hsub_union (measure_ne_top μ _)
    _ ≤ μ.real {ω | ∀ k : ℕ, ω ∉ Cut ((R : ℤ) + (k : ℤ))} +
          μ.real {ω | ∀ k : ℕ, ω ∉ Cut (-(R : ℤ) - 1 - (k : ℤ))} :=
        measureReal_union_le _ _
    _ = 0 := by rw [h1, h2, add_zero]

/-- **Vertical 1D cylinder extinction**: for $p < 1$, $d \ge 1$, $l \in \mathbb{N}$, and finite
$D \subseteq \mathbb{V}$, the cluster in the vertical cylinder
$V = \{x \in \mathbb{H} \mid \forall i < d - 1,\, |x_i| \le l\}$ is almost surely finite. -/
theorem bondMeasure_real_infinite_verticalCyl_eq_zero {d : ℕ} (hd : 1 ≤ d) (l : ℕ)
    (β : BackbendSeq) (D : Set (BCCVertex d)) (hD : D.Finite)
    {p : unitInterval} (hp : (p : ℝ) < 1) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β
          {x : BCCVertex d | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧
            0 ≤ bccLastCoord d x} D).Infinite} = 0 := by
  let V : Set (BCCVertex d) :=
    {x | (∀ i : Fin d, i.1 < d - 1 → |x.1 i| ≤ (l : ℤ)) ∧ 0 ≤ bccLastCoord d x}
  let c : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  refine bondMeasure_real_infinite_bccBackbendCluster_eq_zero_of_boundedSlices hd c
    ((2 * l + 1) ^ d) β V D hD (fun n ↦ ?_) hp
  by_cases hn : 0 ≤ n
  · refine ⟨bccFinBox (fun i ↦ if i.1 < d - 1 then -(l : ℤ) else n)
      (fun i ↦ if i.1 < d - 1 then (l : ℤ) else n), ?_, ?_⟩
    · ext x
      rw [Finset.mem_coe, mem_bccFinBox_iff]
      simp only [V, Set.mem_ofPred_eq, bccLastCoord_of_pos hd]
      constructor
      · intro h
        have hc := h c
        simp only [c, Nat.lt_irrefl, ↓reduceIte] at hc
        have hxc : x.1 c = n := le_antisymm hc.2 hc.1
        refine ⟨⟨fun i hi ↦ abs_le.mpr (by simpa [hi] using h i), ?_⟩, hxc⟩
        simpa [c] using hxc ▸ hn
      · rintro ⟨⟨hsp, _⟩, hxc⟩ i
        by_cases hi : i.1 < d - 1
        · simpa [hi] using abs_le.mp (hsp i hi)
        · have hieq : i = c := Fin.ext (by dsimp [c]; omega)
          rw [hieq]
          simp [c, hxc]
    · refine (card_bccFinBox_le _ _).trans ?_
      have hprod : (∏ i : Fin d, (Finset.Icc (if i.1 < d - 1 then -(l : ℤ) else n)
          (if i.1 < d - 1 then (l : ℤ) else n)).card) ≤ ∏ _i : Fin d, (2 * l + 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ ?_
        split_ifs
        · rw [Int.card_Icc]; omega
        · rw [Int.card_Icc]; omega
      simpa using hprod
  · refine ⟨∅, ?_, Nat.zero_le _⟩
    ext x
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, V,
      bccLastCoord_of_pos hd, false_iff, not_and]
    intro h hx
    exact hn (hx ▸ h.2)

/-- **Horizontal 1D slab-cylinder extinction** (used in Appendix B): for $p < 1$, $d \ge 2$,
$l, t \in \mathbb{N}$, and finite $D \subseteq \mathbb{V}$, the cluster in
$B([-l, l]^{d-2} \times \mathbb{Z} \times [0, t])$ is almost surely finite. -/
theorem bondMeasure_real_infinite_horizontalCyl_eq_zero {d : ℕ} (hd : 2 ≤ d) (l t : ℕ)
    (β : BackbendSeq) (D : Set (BCCVertex d)) (hD : D.Finite)
    {p : unitInterval} (hp : (p : ℝ) < 1) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β
          {x : BCCVertex d | (∀ i : Fin d, i.1 < d - 2 → |x.1 i| ≤ (l : ℤ)) ∧
            0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)} D).Infinite} = 0 := by
  let V : Set (BCCVertex d) :=
    {x | (∀ i : Fin d, i.1 < d - 2 → |x.1 i| ≤ (l : ℤ)) ∧
      0 ≤ bccLastCoord d x ∧ bccLastCoord d x ≤ (t : ℤ)}
  let c : Fin d := ⟨d - 2, by omega⟩
  let M : ℕ := (max (2 * l + 1) (t + 1)) ^ d
  refine bondMeasure_real_infinite_bccBackbendCluster_eq_zero_of_boundedSlices (by omega) c
    M β V D hD (fun n ↦ ?_) hp
  let lo : Fin d → ℤ := fun i ↦
    if i.1 < d - 2 then -(l : ℤ) else if i.1 = d - 2 then n else 0
  let hi : Fin d → ℤ := fun i ↦
    if i.1 < d - 2 then (l : ℤ) else if i.1 = d - 2 then n else (t : ℤ)
  refine ⟨bccFinBox lo hi, ?_, ?_⟩
  · ext x
    rw [Finset.mem_coe, mem_bccFinBox_iff]
    simp only [V, Set.mem_ofPred_eq, bccLastCoord_of_pos (by omega : 0 < d)]
    constructor
    · intro h
      have hc := h c
      have hne : ¬(d - 2 < d - 2) := Nat.lt_irrefl _
      simp only [lo, hi, c, hne, ↓reduceIte] at hc
      have hxc : x.1 c = n := le_antisymm hc.2 hc.1
      have hlast := h ⟨d - 1, by omega⟩
      have hne1 : ¬(d - 1 < d - 2) := by omega
      have hne2 : ¬(d - 1 = d - 2) := by omega
      simp only [lo, hi, hne1, hne2, ↓reduceIte] at hlast
      exact ⟨⟨fun i hi' ↦ abs_le.mpr (by simpa [lo, hi, hi'] using h i), hlast⟩, hxc⟩
    · rintro ⟨⟨hsp, h0, ht⟩, hxc⟩ i
      by_cases hi1 : i.1 < d - 2
      · simpa [lo, hi, hi1] using abs_le.mp (hsp i hi1)
      · by_cases hi2 : i.1 = d - 2
        · have hieq : i = c := Fin.ext hi2
          rw [hieq]
          simp [lo, hi, c, hxc]
        · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]
          have hne1 : ¬(d - 1 < d - 2) := by omega
          have hne2 : ¬(d - 1 = d - 2) := by omega
          simp [lo, hi, hne1, hne2, h0, ht]
  · refine (card_bccFinBox_le lo hi).trans ?_
    have hprod : (∏ i : Fin d, (Finset.Icc (lo i) (hi i)).card) ≤
        ∏ _i : Fin d, max (2 * l + 1) (t + 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ ?_
      dsimp only [lo, hi]
      split_ifs
      · rw [Int.card_Icc]; omega
      · rw [Int.card_Icc]; omega
      · rw [Int.card_Icc]; omega
    simpa [M] using hprod

end OneDimCylinderExtinction

end Papers.arxiv_2108_10025
