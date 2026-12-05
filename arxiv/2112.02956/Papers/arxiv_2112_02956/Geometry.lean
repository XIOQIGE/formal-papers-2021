module

/- Source paper attribution (adapted work):
   Adapted from: Hsin-Lun Li, "Mixed Deffuant Dynamics", arXiv:2112.02956v1,
   https://arxiv.org/abs/2112.02956v1. Copyright (c) 2021 Hsin-Lun Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original author is implied.
-/

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Geometry.Convex.Jung
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Pairwise-Segment Cluster Cauchy Engine, Euclidean Circumcenters, and Ball Radial Laws

This module develops the deterministic convex-cluster convergence engine, Euclidean Chebyshev
center and circumradius bounds, and uniform open-ball and unit-interval radial distributions
supporting the formalization of `arXiv:2112.02956v1`:

- Deterministic pairwise-segment updates (`Papers.arxiv_2112_02956.IsPairwiseSegmentStep`) and the
  finite-dimensional-free convex-cluster merging engine showing that vanishing active step lengths
  imply coordinatewise Cauchy behavior and convergence in any complete normed real vector space
  (`Papers.arxiv_2112_02956.cauchySeq_of_isPairwiseSegmentStep_tendsto_zero`,
  `Papers.arxiv_2112_02956.exists_tendsto_of_isPairwiseSegmentStep`).
- Unique Chebyshev circumcenters and circumradius–diameter bounds
  $\mathrm{diam}(\Delta) / 2 \le r \le \sqrt{3}\,\mathrm{diam}(\Delta) / 2$ for nonempty bounded
  subsets $\Delta \subseteq \mathbb{R}^d$
  (`Papers.arxiv_2112_02956.existsUnique_isCircumcenter_euclidean`,
  `Papers.arxiv_2112_02956.diam_div_two_le_circumradius_circumcenter`,
  `Papers.arxiv_2112_02956.circumradius_circumcenter_le_sqrt_three_mul_diam_div_two`).
- Uniform laws `MeasureTheory.volume[|Δ]` on Euclidean open balls $B(0, r)$ and on the
  one-dimensional unit interval $\Delta = [0, 1] \subseteq \mathbb{R}^1$: circumcenters,
  circumradii, exact radial cumulative probabilities $(t / r)^d$, exact radial expectation
  $\mathbb{E}[\|X - 0\|] = \frac{d}{d + 1} r$ across all dimensions $d$, one-dimensional
  specialization to $\mathrm{Uniform}((0, r))$ and $\mathbb{E}[\|X - c\|] = 1 / 4$ on $[0, 1]$,
  and high-dimensional non-uniformity witnesses for $d \ge 2$.

## Main declarations

- `Papers.arxiv_2112_02956.IsPairwiseSegmentStep`,
  `Papers.arxiv_2112_02956.cauchySeq_of_isPairwiseSegmentStep_tendsto_zero`,
  `Papers.arxiv_2112_02956.exists_tendsto_of_isPairwiseSegmentStep`: deterministic pairwise-segment
  transition relation and convex-cluster Cauchy convergence engine.
- `Papers.arxiv_2112_02956.existsUnique_isCircumcenter_euclidean`,
  `Papers.arxiv_2112_02956.diam_div_two_le_circumradius_circumcenter`,
  `Papers.arxiv_2112_02956.circumradius_circumcenter_le_sqrt_three_mul_diam_div_two`: Euclidean
  Chebyshev center existence/uniqueness and diameter–circumradius bounds.
- `Papers.arxiv_2112_02956.isProbabilityMeasure_cond_volume_ball`,
  `Papers.arxiv_2112_02956.ae_mem_ball_cond_volume_ball`,
  `Papers.arxiv_2112_02956.circumcenter_ball_zero`,
  `Papers.arxiv_2112_02956.circumradius_ball_zero`,
  `Papers.arxiv_2112_02956.cond_volume_ball_ball`,
  `Papers.arxiv_2112_02956.cond_volume_ball_closedBall`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball`: geometry, radial CDF, and
  exact radial first moment of the uniform distribution on $B(0, r) \subseteq \mathbb{R}^d$.
- `Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_fin_one`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball_fin_one`,
  `Papers.arxiv_2112_02956.unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.diam_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.circumcenter_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.circumradius_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.integral_norm_sub_circumcenter_cond_volume_unitIntervalEuclidean1D`:
  one-dimensional ball radial law and unit-interval geometry and radial moment.
- `Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_ne_uniform_Ioo`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball_ne_half`: counterexample
  theorems for $d \ge 2$ showing that $\|X - 0\|$ is not uniformly distributed on $(0, r)$ and its
  expectation differs from $r / 2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02956v1`).

- Corollary 3 (`main.tex`, lines 158–169, convex-hull component diameter bound in the proof of
  asymptotic stability): `Papers.arxiv_2112_02956.IsPairwiseSegmentStep`,
  `Papers.arxiv_2112_02956.isPairwiseSegmentStep_def`,
  `Papers.arxiv_2112_02956.isPairwiseSegmentStep_iff`,
  `Papers.arxiv_2112_02956.isPairwiseSegmentStep_self_zero`,
  `Papers.arxiv_2112_02956.cauchySeq_of_isPairwiseSegmentStep_tendsto_zero`,
  `Papers.arxiv_2112_02956.exists_tendsto_of_isPairwiseSegmentStep`.
- Section 3 Chebyshev center and radius inequalities (`main.tex`, line 173):
  `Papers.arxiv_2112_02956.existsUnique_isCircumcenter_euclidean`,
  `Papers.arxiv_2112_02956.diam_div_two_le_circumradius_circumcenter`,
  `Papers.arxiv_2112_02956.circumradius_circumcenter_le_sqrt_three_mul_diam_div_two`.
- Section 3 open-ball uniform example and `[0, 1]` interval remark (`main.tex`, lines 219–222):
  `Papers.arxiv_2112_02956.isProbabilityMeasure_cond_volume_ball`,
  `Papers.arxiv_2112_02956.ae_mem_ball_cond_volume_ball`,
  `Papers.arxiv_2112_02956.circumcenter_ball_zero`,
  `Papers.arxiv_2112_02956.circumradius_ball_zero`,
  `Papers.arxiv_2112_02956.cond_volume_ball_ball`,
  `Papers.arxiv_2112_02956.cond_volume_ball_closedBall`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball`,
  `Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_fin_one`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball_fin_one`,
  `Papers.arxiv_2112_02956.unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.unitIntervalEuclidean1D_def`,
  `Papers.arxiv_2112_02956.mem_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.nonempty_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.isBounded_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.convex_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.diam_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.circumcenter_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.circumradius_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.isProbabilityMeasure_cond_volume_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.ae_mem_unitIntervalEuclidean1D_cond_volume`,
  `Papers.arxiv_2112_02956.integral_norm_sub_circumcenter_cond_volume_unitIntervalEuclidean1D`,
  `Papers.arxiv_2112_02956.map_norm_sub_zero_cond_volume_ball_ne_uniform_Ioo`,
  `Papers.arxiv_2112_02956.integral_norm_sub_zero_cond_volume_ball_ne_half`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_02956

/-! ### Deterministic Pairwise-Segment Cluster-Merging Convergence Engine -/

section PairwiseSegmentDef

variable {V E : Type*} [AddCommGroup E] [Module ℝ E] [Norm E]

/-- A configuration `x' : V → E` arises from `x : V → E` by a symmetric pairwise convex-segment
update with active pair length `stepLen` if either `x' = x` with `stepLen = 0`, or two distinct
indices `i ≠ j` move symmetrically toward each other by a parameter `θ ∈ [0, 1]` with
`stepLen = ‖x i - x j‖` while all other coordinates remain unchanged. -/
def IsPairwiseSegmentStep (x x' : V → E) (stepLen : ℝ) : Prop :=
  (x' = x ∧ stepLen = 0) ∨
    ∃ i j : V, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      i ≠ j ∧ stepLen = ‖x i - x j‖ ∧
      x' i = (1 - θ) • x i + θ • x j ∧
      x' j = (1 - θ) • x j + θ • x i ∧
      ∀ k, k ≠ i → k ≠ j → x' k = x k

/-- Definitional equality for `Papers.arxiv_2112_02956.IsPairwiseSegmentStep`. -/
theorem isPairwiseSegmentStep_def (x x' : V → E) (stepLen : ℝ) :
    IsPairwiseSegmentStep x x' stepLen =
      ((x' = x ∧ stepLen = 0) ∨
        ∃ i j : V, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          i ≠ j ∧ stepLen = ‖x i - x j‖ ∧
          x' i = (1 - θ) • x i + θ • x j ∧
          x' j = (1 - θ) • x j + θ • x i ∧
          ∀ k, k ≠ i → k ≠ j → x' k = x k) :=
  (rfl)

@[grind =]
theorem isPairwiseSegmentStep_iff {x x' : V → E} {stepLen : ℝ} :
    IsPairwiseSegmentStep x x' stepLen ↔
      (x' = x ∧ stepLen = 0) ∨
        ∃ i j : V, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          i ≠ j ∧ stepLen = ‖x i - x j‖ ∧
          x' i = (1 - θ) • x i + θ • x j ∧
          x' j = (1 - θ) • x j + θ • x i ∧
          ∀ k, k ≠ i → k ≠ j → x' k = x k :=
  Iff.rfl

@[simp]
theorem isPairwiseSegmentStep_self_zero (x : V → E) : IsPairwiseSegmentStep x x 0 :=
  Or.inl ⟨rfl, rfl⟩

end PairwiseSegmentDef

section PairwiseSegmentConvergence

private structure IsClusterPartition {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (z : V → E) (δ₀ : ℝ)
    (P : Finset (Finset V)) : Prop where
  nonempty_of_mem : ∀ C ∈ P, C.Nonempty
  pairwiseDisjoint : (P : Set (Finset V)).PairwiseDisjoint id
  exists_mem : ∀ v : V, ∃ C ∈ P, v ∈ C
  sum_diam_le :
    ∑ C ∈ P, Metric.diam (z '' (C : Set V)) ≤ ((Fintype.card V - P.card : ℕ) : ℝ) * δ₀

private lemma isClusterPartition_card_le {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {z : V → E} {δ₀ : ℝ} {P : Finset (Finset V)}
    (hP : IsClusterPartition z δ₀ P) :
    P.card ≤ Fintype.card V := by
  have hsub : P.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hP.exists_mem v
  calc
    P.card = ∑ _C ∈ P, 1 := by simp
    _ ≤ ∑ C ∈ P, C.card := Finset.sum_le_sum fun C hC ↦ (hP.nonempty_of_mem C hC).card_pos
    _ = (P.biUnion id).card := (Finset.card_biUnion hP.pairwiseDisjoint).symm
    _ = Fintype.card V := by rw [hsub, Finset.card_univ]

private lemma isClusterPartition_singletons {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (z : V → E) (δ₀ : ℝ) :
    IsClusterPartition z δ₀ (Finset.univ.image fun v : V ↦ ({v} : Finset V)) where
  nonempty_of_mem C hC := by
    rcases Finset.mem_image.1 hC with ⟨v, -, rfl⟩
    exact Finset.singleton_nonempty v
  pairwiseDisjoint A hA B hB hAB := by
    rcases Finset.mem_image.1 hA with ⟨u, -, rfl⟩
    rcases Finset.mem_image.1 hB with ⟨v, -, rfl⟩
    exact Finset.disjoint_singleton.2 fun h ↦ hAB (by rw [h])
  exists_mem v :=
    ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
  sum_diam_le := by
    have hcard : (Finset.univ.image fun v : V ↦ ({v} : Finset V)).card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h,
        Finset.card_univ]
    have hsum :
        ∑ C ∈ Finset.univ.image (fun v : V ↦ ({v} : Finset V)),
          Metric.diam (z '' (C : Set V)) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by rcases Finset.mem_image.1 hC with ⟨v, -, rfl⟩; simp
    rw [hsum, hcard, Nat.sub_self, Nat.cast_zero, zero_mul]

private lemma diam_image_union_le_of_convexHull_dist_le {V E : Type*} [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {z : V → E} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {A B : Finset V} {a b : E}
    (ha : a ∈ convexHull ℝ (z '' (A : Set V)))
    (hb : b ∈ convexHull ℝ (z '' (B : Set V)))
    (hab : dist a b ≤ δ₀) :
    Metric.diam (z '' ((A ∪ B : Finset V) : Set V)) ≤
      Metric.diam (z '' (A : Set V)) + Metric.diam (z '' (B : Set V)) + δ₀ := by
  let SA : Set E := z '' (A : Set V)
  let SB : Set E := z '' (B : Set V)
  have hA_bdd : Bornology.IsBounded (convexHull ℝ SA) :=
    isBounded_convexHull.2 ((A.finite_toSet.image z).isBounded)
  have hB_bdd : Bornology.IsBounded (convexHull ℝ SB) :=
    isBounded_convexHull.2 ((B.finite_toSet.image z).isBounded)
  have hdA : Metric.diam (convexHull ℝ SA) = Metric.diam SA := convexHull_diam SA
  have hdB : Metric.diam (convexHull ℝ SB) = Metric.diam SB := convexHull_diam SB
  have hnonneg : 0 ≤ Metric.diam SA + Metric.diam SB + δ₀ :=
    add_nonneg (add_nonneg Metric.diam_nonneg Metric.diam_nonneg) hδ₀
  rw [Finset.coe_union, Set.image_union]
  refine Metric.diam_le_of_forall_dist_le hnonneg fun u hu v hv ↦ ?_
  rcases hu with huA | huB <;> rcases hv with hvA | hvB
  · have h := Metric.dist_le_diam_of_mem hA_bdd (subset_convexHull ℝ SA huA)
      (subset_convexHull ℝ SA hvA)
    linarith [Metric.diam_nonneg (s := SB)]
  · have hua : dist u a ≤ Metric.diam SA :=
      hdA ▸ Metric.dist_le_diam_of_mem hA_bdd (subset_convexHull ℝ SA huA) ha
    have hbv : dist b v ≤ Metric.diam SB :=
      hdB ▸ Metric.dist_le_diam_of_mem hB_bdd hb (subset_convexHull ℝ SB hvB)
    linarith [dist_triangle4 u a b v]
  · have hva : dist v a ≤ Metric.diam SA :=
      hdA ▸ Metric.dist_le_diam_of_mem hA_bdd (subset_convexHull ℝ SA hvA) ha
    have hbu : dist b u ≤ Metric.diam SB :=
      hdB ▸ Metric.dist_le_diam_of_mem hB_bdd hb (subset_convexHull ℝ SB huB)
    have htri := dist_triangle4 v a b u
    rw [dist_comm v u] at htri
    linarith
  · have h := Metric.dist_le_diam_of_mem hB_bdd (subset_convexHull ℝ SB huB)
      (subset_convexHull ℝ SB hvB)
    linarith [Metric.diam_nonneg (s := SA)]

private lemma isClusterPartition_merge {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {z : V → E} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {P : Finset (Finset V)} (hP : IsClusterPartition z δ₀ P)
    {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B)
    {a b : E} (ha : a ∈ convexHull ℝ (z '' (A : Set V)))
    (hb : b ∈ convexHull ℝ (z '' (B : Set V))) (hab : dist a b ≤ δ₀) :
    let P' := insert (A ∪ B) ((P.erase A).erase B)
    IsClusterPartition z δ₀ P' ∧ P'.card = P.card - 1 ∧ P'.card < P.card := by
  let R := (P.erase A).erase B
  let P' := insert (A ∪ B) R
  have hB_er : B ∈ P.erase A := Finset.mem_erase.2 ⟨hAB.symm, hB⟩
  have hnot_mem : A ∪ B ∉ R := by
    intro hmem
    have hCR : A ∪ B ∈ P ∧ A ∪ B ≠ A := by
      have h1 := Finset.mem_erase.1 hmem
      have h2 := Finset.mem_erase.1 h1.2
      exact ⟨h2.2, h2.1⟩
    have hdisj : Disjoint (A ∪ B) A := hP.pairwiseDisjoint hCR.1 hA hCR.2
    obtain ⟨v, hvA⟩ := hP.nonempty_of_mem A hA
    exact Finset.disjoint_left.1 hdisj (Finset.mem_union_left B hvA) hvA
  have hcard_ge_two : 2 ≤ P.card := by
    have hsub : ({A, B} : Finset (Finset V)) ⊆ P := by
      intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hCB
      · exact hA
      · exact Finset.mem_singleton.1 hCB ▸ hB
    calc
      2 = ({A, B} : Finset (Finset V)).card := (Finset.card_pair hAB).symm
      _ ≤ P.card := Finset.card_le_card hsub
  have hcard_R : R.card = P.card - 2 := by
    rw [Finset.card_erase_of_mem hB_er, Finset.card_erase_of_mem hA]; omega
  have hcard_P' : P'.card = P.card - 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem, hcard_R]; omega
  have hcard_lt : P'.card < P.card := by omega
  refine ⟨{ nonempty_of_mem := ?_, pairwiseDisjoint := ?_, exists_mem := ?_, sum_diam_le := ?_ },
    hcard_P', hcard_lt⟩
  · intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hCR
    · exact (hP.nonempty_of_mem A hA).mono Finset.subset_union_left
    · exact hP.nonempty_of_mem C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCR))
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_insert.1 hC₁ with rfl | hC₁R <;>
      rcases Finset.mem_insert.1 hC₂ with rfl | hC₂R
    · exact (hne rfl).elim
    · have h1 := Finset.mem_erase.1 hC₂R
      have h2 := Finset.mem_erase.1 h1.2
      exact Finset.disjoint_union_left.2
        ⟨hP.pairwiseDisjoint hA h2.2 h2.1.symm, hP.pairwiseDisjoint hB h2.2 h1.1.symm⟩
    · have h1 := Finset.mem_erase.1 hC₁R
      have h2 := Finset.mem_erase.1 h1.2
      exact Finset.disjoint_union_right.2
        ⟨hP.pairwiseDisjoint h2.2 hA h2.1, hP.pairwiseDisjoint h2.2 hB h1.1⟩
    · exact hP.pairwiseDisjoint
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC₁R))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC₂R)) hne
  · intro v
    obtain ⟨C, hCP, hvC⟩ := hP.exists_mem v
    rcases eq_or_ne C A with rfl | hCA
    · exact ⟨C ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B hvC⟩
    · rcases eq_or_ne C B with rfl | hCB
      · exact ⟨A ∪ C, Finset.mem_insert_self _ _, Finset.mem_union_right A hvC⟩
      · refine ⟨C, Finset.mem_insert_of_mem ?_, hvC⟩
        exact Finset.mem_erase.2 ⟨hCB, Finset.mem_erase.2 ⟨hCA, hCP⟩⟩
  · have hsum_P :
        ∑ C ∈ P, Metric.diam (z '' (C : Set V)) =
          Metric.diam (z '' (A : Set V)) + Metric.diam (z '' (B : Set V)) +
            ∑ C ∈ R, Metric.diam (z '' (C : Set V)) := by
      have h1 := (Finset.add_sum_erase P (fun C ↦ Metric.diam (z '' (C : Set V))) hA).symm
      have h2 :=
        (Finset.add_sum_erase (P.erase A) (fun C ↦ Metric.diam (z '' (C : Set V))) hB_er).symm
      dsimp only [R]
      linarith
    have hsum_P' :
        ∑ C ∈ P', Metric.diam (z '' (C : Set V)) =
          Metric.diam (z '' ((A ∪ B : Finset V) : Set V)) +
            ∑ C ∈ R, Metric.diam (z '' (C : Set V)) :=
      Finset.sum_insert hnot_mem
    have hmerge_diam := diam_image_union_le_of_convexHull_dist_le hδ₀ ha hb hab
    have hcard_le_n : P.card ≤ Fintype.card V := isClusterPartition_card_le hP
    have hsub_succ : Fintype.card V - P'.card = (Fintype.card V - P.card) + 1 := by omega
    rw [hsum_P', hsub_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    linarith [hP.sum_diam_le]

private lemma exists_separated_clusterPartition {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (z : V → E) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    ∃ P : Finset (Finset V),
      IsClusterPartition z δ₀ P ∧
      ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
        ∀ a ∈ convexHull ℝ (z '' (A : Set V)),
        ∀ b ∈ convexHull ℝ (z '' (B : Set V)), δ₀ < dist a b := by
  suffices ∀ k : ℕ, ∀ P : Finset (Finset V), P.card = k → IsClusterPartition z δ₀ P →
      ∃ Q : Finset (Finset V),
        IsClusterPartition z δ₀ Q ∧
        ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B →
          ∀ a ∈ convexHull ℝ (z '' (A : Set V)),
          ∀ b ∈ convexHull ℝ (z '' (B : Set V)), δ₀ < dist a b by
    exact this _ _ rfl (isClusterPartition_singletons z δ₀)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P hk hP
    by_cases hmerge :
        ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧
          ∃ a ∈ convexHull ℝ (z '' (A : Set V)),
          ∃ b ∈ convexHull ℝ (z '' (B : Set V)), dist a b ≤ δ₀
    · obtain ⟨A, hA, B, hB, hAB, a, ha, b, hb, hab⟩ := hmerge
      obtain ⟨hP', -, hlt⟩ := isClusterPartition_merge hδ₀ hP hA hB hAB ha hb hab
      exact ih _ (hk ▸ hlt) _ rfl hP'
    · push Not at hmerge
      exact ⟨P, hP, fun A hA B hB hAB a ha b hb ↦ hmerge A hA B hB hAB a ha b hb⟩

variable {V E : Type*} [Finite V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a sequence `x : ℕ → V → E` on a finite index set `V` evolves by deterministic pairwise
segment steps whose active pair lengths `stepLen s` are eventually bounded above by every `δ > 0`,
then every coordinate trajectory `s ↦ x s i` is a Cauchy sequence. -/
theorem cauchySeq_of_isPairwiseSegmentStep_tendsto_zero {x : ℕ → V → E} {stepLen : ℕ → ℝ}
    (hstep : ∀ s, IsPairwiseSegmentStep (x s) (x (s + 1)) (stepLen s))
    (htend : ∀ δ > 0, ∃ t, ∀ s ≥ t, stepLen s ≤ δ) :
    ∀ i : V, CauchySeq (fun s ↦ x s i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro i₀
  have hneV : Nonempty V := ⟨i₀⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  let δ₀ : ℝ := ε / ((n : ℝ) + 1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ₀_pos : 0 < δ₀ := div_pos hε hn1_pos
  obtain ⟨t, ht⟩ := htend δ₀ hδ₀_pos
  obtain ⟨P, hP, hsep⟩ := exists_separated_clusterPartition (x t) hδ₀_pos.le
  have hstay : ∀ s ≥ t, ∀ C ∈ P, ∀ k ∈ C, x s k ∈ convexHull ℝ (x t '' (C : Set V)) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun C _ k hk ↦ subset_convexHull ℝ _ ⟨k, hk, rfl⟩
    | succ s hs ih =>
      intro C hC k hk
      rcases hstep s with ⟨heq, -⟩ | ⟨i, j, θ, hθ, hij, hlen, hxi, hxj, hrest⟩
      · rw [heq]; exact ih C hC k hk
      · obtain ⟨Ci, hCi, hiCi⟩ := hP.exists_mem i
        obtain ⟨Cj, hCj, hjCj⟩ := hP.exists_mem j
        have hxi_mem : x s i ∈ convexHull ℝ (x t '' (Ci : Set V)) := ih Ci hCi i hiCi
        have hxj_mem : x s j ∈ convexHull ℝ (x t '' (Cj : Set V)) := ih Cj hCj j hjCj
        have hdist_ij : dist (x s i) (x s j) ≤ δ₀ := by
          rw [dist_eq_norm, ← hlen]
          exact ht s hs
        have hCi_eq_Cj : Ci = Cj := by
          by_contra hne_C
          exact (not_lt_of_ge hdist_ij) (hsep Ci hCi Cj hCj hne_C _ hxi_mem _ hxj_mem)
        have hblock_unique {D : Finset V} (hD : D ∈ P) {u : V} (huD : u ∈ D) (huCi : u ∈ Ci) :
            D = Ci := by
          by_contra hne_D
          exact Finset.disjoint_left.1 (hP.pairwiseDisjoint hD hCi hne_D) huD huCi
        by_cases hki : k = i
        · subst hki
          have hCCi : C = Ci := hblock_unique hC hk hiCi
          subst hCCi
          rw [hxi]
          exact convex_convexHull ℝ _ hxi_mem (hCi_eq_Cj ▸ hxj_mem)
            (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
        · by_cases hkj : k = j
          · subst hkj
            have hCCi : C = Ci := hblock_unique hC hk (hCi_eq_Cj ▸ hjCj)
            subst hCCi
            rw [hxj]
            exact convex_convexHull ℝ _ (hCi_eq_Cj ▸ hxj_mem) hxi_mem
              (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
          · rw [hrest k hki hkj]
            exact ih C hC k hk
  obtain ⟨C₀, hC₀, hi₀C₀⟩ := hP.exists_mem i₀
  have hC₀_bdd : Bornology.IsBounded (convexHull ℝ (x t '' (C₀ : Set V))) :=
    isBounded_convexHull.2 ((C₀.finite_toSet.image (x t)).isBounded)
  have hdiam_lt : Metric.diam (convexHull ℝ (x t '' (C₀ : Set V))) < ε := by
    have hsingle :
        Metric.diam (x t '' (C₀ : Set V)) ≤ ∑ C ∈ P, Metric.diam (x t '' (C : Set V)) :=
      Finset.single_le_sum (f := fun C : Finset V ↦ Metric.diam (x t '' (C : Set V)))
        (fun _ _ ↦ Metric.diam_nonneg) hC₀
    have hsub_le : ((n - P.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n P.card
    have hn_mul_lt : (n : ℝ) * δ₀ < ε := by
      dsimp only [δ₀]
      rw [mul_div_assoc', div_lt_iff₀ hn1_pos]
      linarith
    calc
      Metric.diam (convexHull ℝ (x t '' (C₀ : Set V)))
        = Metric.diam (x t '' (C₀ : Set V)) := convexHull_diam _
      _ ≤ ∑ C ∈ P, Metric.diam (x t '' (C : Set V)) := hsingle
      _ ≤ ((n - P.card : ℕ) : ℝ) * δ₀ := hP.sum_diam_le
      _ ≤ (n : ℝ) * δ₀ := mul_le_mul_of_nonneg_right hsub_le hδ₀_pos.le
      _ < ε := hn_mul_lt
  refine ⟨t, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  exact (Metric.dist_le_diam_of_mem hC₀_bdd (hstay s₁ hs₁ C₀ hC₀ i₀ hi₀C₀)
    (hstay s₂ hs₂ C₀ hC₀ i₀ hi₀C₀)).trans_lt hdiam_lt

/-- In a complete normed real vector space `E`, if `x : ℕ → V → E` on a finite index set `V`
evolves by deterministic pairwise segment steps whose active pair lengths `stepLen s` are
eventually bounded above by every `δ > 0`, then `x s` converges coordinatewise to a limit
configuration `x_lim : V → E`. -/
theorem exists_tendsto_of_isPairwiseSegmentStep [CompleteSpace E] {x : ℕ → V → E}
    {stepLen : ℕ → ℝ}
    (hstep : ∀ s, IsPairwiseSegmentStep (x s) (x (s + 1)) (stepLen s))
    (htend : ∀ δ > 0, ∃ t, ∀ s ≥ t, stepLen s ≤ δ) :
    ∃ x_lim : V → E, ∀ i : V, Tendsto (fun s ↦ x s i) atTop (𝓝 (x_lim i)) := by
  have hcauchy := cauchySeq_of_isPairwiseSegmentStep_tendsto_zero hstep htend
  have hex (i : V) : ∃ y : E, Tendsto (fun s ↦ x s i) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hcauchy i)
  choose x_lim hx_lim using hex
  exact ⟨x_lim, hx_lim⟩

end PairwiseSegmentConvergence

/-! ### Euclidean Chebyshev Centers and Circumradius–Diameter Bounds -/

section EuclideanCircumcenter

/-- Every nonempty bounded subset `Δ` of `EuclideanSpace ℝ (Fin d)` admits a unique Chebyshev
circumcenter minimizing `Metric.circumradius Δ`. -/
theorem existsUnique_isCircumcenter_euclidean {d : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ) :
    ∃! c : EuclideanSpace ℝ (Fin d), Metric.IsCircumcenter Δ c :=
  Metric.existsUnique_isCircumcenter hΔ_ne hΔ_bdd

private lemma diam_div_two_le_circumradius {X : Type*} [PseudoMetricSpace X] {Δ : Set X}
    (hΔ_bdd : Bornology.IsBounded Δ) (c : X) :
    Metric.diam Δ / 2 ≤ Metric.circumradius Δ c := by
  have h2R_nonneg : 0 ≤ 2 * Metric.circumradius Δ c := by
    linarith [Metric.circumradius_nonneg Δ c]
  have hdiam_le : Metric.diam Δ ≤ 2 * Metric.circumradius Δ c := by
    refine Metric.diam_le_of_forall_dist_le h2R_nonneg fun x hx y hy ↦ ?_
    have hxc := Metric.dist_le_circumradius hΔ_bdd hx c
    have hyc := Metric.dist_le_circumradius hΔ_bdd hy c
    have htri := dist_triangle_left x y c
    linarith
  linarith

/-- For any nonempty bounded subset `Δ` of `EuclideanSpace ℝ (Fin d)`, half the diameter is at most
the circumradius of `Δ` about its unique circumcenter. -/
theorem diam_div_two_le_circumradius_circumcenter {d : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ) :
    Metric.diam Δ / 2 ≤ Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) :=
  diam_div_two_le_circumradius hΔ_bdd (Metric.circumcenter hΔ_ne hΔ_bdd)

/-- For any nonempty bounded subset `Δ` of `EuclideanSpace ℝ (Fin d)`, the circumradius of `Δ`
about its unique circumcenter is at most `√3 * Metric.diam Δ / 2`. -/
theorem circumradius_circumcenter_le_sqrt_three_mul_diam_div_two {d : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔ_ne : Δ.Nonempty)
    (hΔ_bdd : Bornology.IsBounded Δ) :
    Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd) ≤
      Real.sqrt 3 * Metric.diam Δ / 2 := by
  have hjung := Metric.jung_circumradius_le hΔ_ne hΔ_bdd
  rw [finrank_euclideanSpace_fin] at hjung
  have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  have hfrac_le : (d : ℝ) / (2 * ((d : ℝ) + 1)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 4)]
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hsqrt_le : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) ≤ Real.sqrt 3 / 2 := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) ≤ Real.sqrt (3 / 4) :=
        Real.sqrt_le_sqrt hfrac_le
      _ = Real.sqrt 3 / Real.sqrt 4 := Real.sqrt_div (by norm_num) 4
      _ = Real.sqrt 3 / 2 := by rw [hsqrt4]
  calc
    Metric.circumradius Δ (Metric.circumcenter hΔ_ne hΔ_bdd)
      ≤ Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1))) * Metric.diam Δ := hjung
    _ ≤ (Real.sqrt 3 / 2) * Metric.diam Δ :=
        mul_le_mul_of_nonneg_right hsqrt_le Metric.diam_nonneg
    _ = Real.sqrt 3 * Metric.diam Δ / 2 := by ring

end EuclideanCircumcenter

/-! ### Uniform Open-Ball and Unit-Interval Laws and Radial Moments -/

section UniformBallAndInterval

/-- For `0 < r`, Lebesgue measure conditioned on `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r` is
a probability measure. -/
theorem isProbabilityMeasure_cond_volume_ball {d : ℕ} {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure
      (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]) :=
  cond_isProbabilityMeasure_of_finite
    (Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume ⟨0, Metric.mem_ball_self hr⟩)
    measure_ball_lt_top.ne

/-- Almost every point under `MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]`
belongs to `Metric.ball 0 r`. -/
theorem ae_mem_ball_cond_volume_ball {d : ℕ} (r : ℝ) :
    ∀ᵐ z ∂(MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]),
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r :=
  ae_cond_mem measurableSet_ball

/-- The Chebyshev circumcenter of a nonempty open Euclidean ball centered at `0` is `0`. -/
@[simp, grind =]
theorem circumcenter_ball_zero {d : ℕ} {r : ℝ}
    (hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).Nonempty)
    (hbdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
      Metric.isBounded_ball) :
    Metric.circumcenter hne hbdd = 0 := by
  let Δ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  let c := Metric.circumcenter hne hbdd
  have hneg_mem {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ Δ) : -a ∈ Δ := by
    simpa [Δ, Metric.mem_ball] using ha
  have hrad_neg (x : EuclideanSpace ℝ (Fin d)) :
      Metric.circumradius Δ (-x) = Metric.circumradius Δ x := by
    have hle (y : EuclideanSpace ℝ (Fin d)) :
        Metric.circumradius Δ (-y) ≤ Metric.circumradius Δ y := by
      refine Metric.circumradius_le hne fun a ha ↦ ?_
      have hdist : dist (-y) a = dist y (-a) := by
        rw [dist_eq_norm, dist_eq_norm, show -y - a = -(y - -a) by abel, norm_neg]
      rw [hdist]
      exact Metric.dist_le_circumradius hbdd (hneg_mem ha) y
    exact le_antisymm (hle x) (by simpa only [neg_neg] using hle (-x))
  have hneg_cc : Metric.IsCircumcenter Δ (-c) := Metric.isCircumcenter_iff.2 fun x ↦ by
    rw [hrad_neg]; exact Metric.isCircumcenter_iff.1 (Metric.isCircumcenter_circumcenter hne hbdd) x
  have heq : -c = c := Metric.eq_circumcenter_of_isCircumcenter hne hbdd hneg_cc
  have htwo : (2 : ℝ) • c = 0 := by rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel c
  exact (smul_eq_zero.1 htwo).resolve_left two_ne_zero

/-- In dimension `1 ≤ d`, the circumradius of `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r`
(`0 < r`) about `0` equals `r`. -/
theorem circumradius_ball_zero {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    Metric.circumradius (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) 0 = r := by
  set Δ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  have hne : Δ.Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hle : Metric.circumradius Δ 0 ≤ r := by
    refine Metric.circumradius_le hne fun a ha ↦ ?_
    rw [dist_comm]
    exact (Metric.mem_ball.1 ha).le
  refine le_antisymm hle ?_
  by_contra! hlt
  set R := Metric.circumradius Δ 0
  have hR_nonneg : 0 ≤ R := Metric.circumradius_nonneg Δ 0
  set m : ℝ := (R + r) / 2
  have hm_def : m = (R + r) / 2 := rfl
  have hm_pos : 0 < m := by linarith
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one]
  have ha_norm : ‖m • e‖ = m := by
    rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he_norm, mul_one]
  have ha_mem : m • e ∈ Δ := by
    rw [Metric.mem_ball, dist_zero_right, ha_norm]
    linarith
  have hdist_le : dist (0 : EuclideanSpace ℝ (Fin d)) (m • e) ≤ R :=
    Metric.dist_le_circumradius Metric.isBounded_ball ha_mem 0
  rw [dist_zero_left, ha_norm] at hdist_le
  linarith

/-- For `1 ≤ d`, `0 < r`, and `t ∈ [0, r]`, the uniform probability measure on
`Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r` assigns mass `ENNReal.ofReal ((t / r) ^ d)` to the
concentric open ball `Metric.ball 0 t`. -/
theorem cond_volume_ball_ball {d : ℕ} (hd : 1 ≤ d) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Icc (0 : ℝ) r) :
    (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r])
      (Metric.ball 0 t) = ENNReal.ofReal ((t / r) ^ d) := by
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let U := MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hU0 : U ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hUtop : U ≠ ⊤ := measure_ball_lt_top.ne
  rw [cond_apply measurableSet_ball, Set.inter_eq_right.2 (Metric.ball_subset_ball ht.2),
    Measure.addHaar_ball MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin d)) hr.le,
    Measure.addHaar_ball MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin d)) ht.1,
    finrank_euclideanSpace_fin]
  have hrd_pos : 0 < r ^ d := pow_pos hr d
  have hrd_ne0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 hrd_pos).ne'
  have hrd_netop : ENNReal.ofReal (r ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    (ENNReal.ofReal (r ^ d) * U)⁻¹ * (ENNReal.ofReal (t ^ d) * U)
      = (ENNReal.ofReal (r ^ d))⁻¹ * ENNReal.ofReal (t ^ d) * (U⁻¹ * U) := by
          rw [ENNReal.mul_inv (Or.inl hrd_ne0) (Or.inl hrd_netop)]
          ring
    _ = ENNReal.ofReal (t ^ d) / ENNReal.ofReal (r ^ d) := by
          rw [ENNReal.inv_mul_cancel hU0 hUtop, mul_one, ← ENNReal.div_eq_inv_mul]
    _ = ENNReal.ofReal (t ^ d / r ^ d) := (ENNReal.ofReal_div_of_pos hrd_pos).symm
    _ = ENNReal.ofReal ((t / r) ^ d) := by rw [div_pow]

/-- For `1 ≤ d`, `0 < r`, and `t ∈ [0, r]`, the uniform probability measure on
`Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r` assigns mass `ENNReal.ofReal ((t / r) ^ d)` to the
concentric closed ball `Metric.closedBall 0 t`. -/
theorem cond_volume_ball_closedBall {d : ℕ} (hd : 1 ≤ d) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Icc (0 : ℝ) r) :
    (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r])
      (Metric.closedBall 0 t) = ENNReal.ofReal ((t / r) ^ d) := by
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B_r := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
  have hinter_eq :
      MeasureTheory.volume (B_r ∩ Metric.closedBall 0 t) =
        MeasureTheory.volume (B_r ∩ Metric.ball 0 t) := by
    rw [Set.inter_eq_right.2 (Metric.ball_subset_ball ht.2)]
    refine le_antisymm ?_
      (measure_mono (Set.subset_inter (Metric.ball_subset_ball ht.2) Metric.ball_subset_closedBall))
    exact (measure_mono Set.inter_subset_right).trans_eq
      (Measure.addHaar_closedBall_eq_addHaar_ball MeasureTheory.volume 0 t)
  rw [cond_apply measurableSet_ball, hinter_eq, ← cond_apply measurableSet_ball]
  exact cond_volume_ball_ball hd hr ht

/-- Exact radial expectation on a Euclidean open ball in any dimension `d`: for `0 < r`, the
expected Euclidean norm under `MeasureTheory.volume[|Metric.ball 0 r]` equals
`(d : ℝ) / (d + 1) * r`. -/
theorem integral_norm_sub_zero_cond_volume_ball {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ z, ‖z - (0 : EuclideanSpace ℝ (Fin d))‖
      ∂(MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]) =
      (d : ℝ) / ((d : ℝ) + 1) * r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : (fun z : EuclideanSpace ℝ (Fin 0) ↦ ‖z - 0‖) = fun _ ↦ (0 : ℝ) :=
      funext fun z ↦ by rw [Subsingleton.elim z 0, sub_self, norm_zero]
    rw [hzero]
    simp
  · let ν := MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]
    have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_cond_volume_ball hr
    have hae_le : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) ≤ᵐ[ν] fun _ ↦ r := by
      filter_upwards [ae_mem_ball_cond_volume_ball (d := d) r] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz.le
    have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) ν := by
      refine Integrable.mono' (integrable_const r) continuous_norm.aestronglyMeasurable ?_
      filter_upwards [hae_le] with z hz
      rwa [Real.norm_of_nonneg (norm_nonneg z)]
    have hsub0 :
        ∫ z, ‖z - (0 : EuclideanSpace ℝ (Fin d))‖ ∂ν = ∫ z, ‖z‖ ∂ν := by
      simp_rw [sub_zero]
    rw [hsub0, hint.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun z ↦ norm_nonneg z) hae_le]
    have htail :
        EqOn (fun t : ℝ ↦ ν.real {z : EuclideanSpace ℝ (Fin d) | t ≤ ‖z‖})
          (fun t : ℝ ↦ 1 - (r ^ d)⁻¹ * t ^ d) (Set.Ioc 0 r) := by
      intro t ht; dsimp only
      have hset :
          {z : EuclideanSpace ℝ (Fin d) | t ≤ ‖z‖} =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) t)ᶜ := by
        ext z; simp [Metric.mem_ball, dist_eq_norm]
      have htr_le : (t / r) ^ d ≤ 1 :=
        pow_le_one₀ (div_nonneg ht.1.le hr.le) ((div_le_one hr).2 ht.2)
      have htr_nn : 0 ≤ (t / r) ^ d := pow_nonneg (div_nonneg ht.1.le hr.le) d
      rw [measureReal_def, hset, prob_compl_eq_one_sub measurableSet_ball,
        cond_volume_ball_ball hd_pos hr ⟨ht.1.le, ht.2⟩,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ htr_nn,
        ENNReal.toReal_ofReal (sub_nonneg.2 htr_le), div_pow, div_eq_inv_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc htail, ← intervalIntegral.integral_of_le hr.le]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 r :=
      intervalIntegrable_const
    have hint2 :
        IntervalIntegrable (fun t : ℝ ↦ (r ^ d)⁻¹ * t ^ d) MeasureTheory.volume 0 r :=
      (continuous_const.mul (continuous_pow d)).intervalIntegrable 0 r
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    have hrd_ne : r ^ d ≠ 0 := (pow_pos hr d).ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (Nat.succ_ne_zero d), pow_succ]
    field_simp; ring

private lemma cond_volume_Ioo_Iic {r t : ℝ} (hr : 0 < r) :
    (MeasureTheory.volume[|Set.Ioo (0 : ℝ) r]) (Set.Iic t) =
      if t ≤ 0 then 0 else if t < r then ENNReal.ofReal (t / r) else 1 := by
  have hvol_r : MeasureTheory.volume (Set.Ioo (0 : ℝ) r) = ENNReal.ofReal r := by
    rw [Real.volume_Ioo, sub_zero]
  have hr_ne0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) r) ≠ 0 :=
    hvol_r ▸ (ENNReal.ofReal_pos.2 hr).ne'
  have hr_netop : MeasureTheory.volume (Set.Ioo (0 : ℝ) r) ≠ ⊤ := hvol_r ▸ ENNReal.ofReal_ne_top
  split_ifs with ht0 htr
  · have hinter : Set.Ioo (0 : ℝ) r ∩ Set.Iic t = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hx0, -⟩, hxt⟩; linarith
    rw [cond_apply measurableSet_Ioo, hinter, measure_empty, mul_zero]
  · push Not at ht0
    have hinter : Set.Ioo (0 : ℝ) r ∩ Set.Iic t = Set.Ioc (0 : ℝ) t := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt htr⟩, h.2⟩⟩
    rw [cond_apply measurableSet_Ioo, hinter, hvol_r, Real.volume_Ioc, sub_zero,
      ← ENNReal.div_eq_inv_mul, ENNReal.ofReal_div_of_pos hr]
  · push Not at ht0 htr
    have hinter : Set.Ioo (0 : ℝ) r ∩ Set.Iic t = Set.Ioo (0 : ℝ) r :=
      Set.inter_eq_left.2 fun x hx ↦ hx.2.le.trans htr
    rw [cond_apply measurableSet_Ioo, hinter, ENNReal.inv_mul_cancel hr_ne0 hr_netop]

/-- In dimension `d = 1`, for `0 < r`, the pushforward of the uniform ball measure
`MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r]` under `z ↦ ‖z - 0‖` equals
the uniform measure `MeasureTheory.volume[|Set.Ioo (0 : ℝ) r]` on `(0, r)`. -/
theorem map_norm_sub_zero_cond_volume_ball_fin_one {r : ℝ} (hr : 0 < r) :
    (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r]).map
      (fun z ↦ ‖z - 0‖) =
      MeasureTheory.volume[|Set.Ioo (0 : ℝ) r] := by
  let ν := MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r]
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_cond_volume_ball hr
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - 0‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hprob_map : IsProbabilityMeasure (ν.map (fun z ↦ ‖z - 0‖)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 hprob
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, cond_volume_Ioo_Iic hr]
  have hpre :
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - 0‖) ⁻¹' Set.Iic t =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) t := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [hpre]
  split_ifs with ht0 htr
  · rcases ht0.lt_or_eq with ht_neg | rfl
    · rw [Metric.closedBall_eq_empty.2 ht_neg, measure_empty]
    · simpa using cond_volume_ball_closedBall (d := 1) le_rfl hr ⟨le_rfl, hr.le⟩
  · push Not at ht0
    simpa using cond_volume_ball_closedBall (d := 1) le_rfl hr ⟨ht0.le, htr.le⟩
  · push Not at ht0 htr
    have hsub :
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) t :=
      fun z hz ↦ (Metric.mem_ball.1 hz).le.trans htr
    rw [cond_apply measurableSet_ball, Set.inter_eq_left.2 hsub]
    exact ENNReal.inv_mul_cancel
      (Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume ⟨0, Metric.mem_ball_self hr⟩)
      measure_ball_lt_top.ne

/-- In dimension `d = 1`, for `0 < r`, the expected distance to `0` under the uniform measure on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r` equals `r / 2`. -/
theorem integral_norm_sub_zero_cond_volume_ball_fin_one {r : ℝ} (hr : 0 < r) :
    ∫ z, ‖z - (0 : EuclideanSpace ℝ (Fin 1))‖
      ∂(MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r]) = r / 2 := by
  rw [integral_norm_sub_zero_cond_volume_ball hr]; norm_num; ring

/-- The unit opinion interval `[0, 1]` embedded in one-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuclidean1D : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `Papers.arxiv_2112_02956.unitIntervalEuclidean1D`. -/
theorem unitIntervalEuclidean1D_def :
    unitIntervalEuclidean1D = {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (0 : ℝ) 1} := (rfl)

@[simp, grind =]
theorem mem_unitIntervalEuclidean1D {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ unitIntervalEuclidean1D ↔ z 0 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

private lemma norm_fin_one_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma unitIntervalEuclidean1D_eq_closedBall :
    unitIntervalEuclidean1D =
      Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2) := by
  ext z
  rw [mem_unitIntervalEuclidean1D, Metric.mem_closedBall, dist_eq_norm, norm_fin_one_eq_abs]
  simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, abs_le, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- `unitIntervalEuclidean1D` is nonempty. -/
theorem nonempty_unitIntervalEuclidean1D : unitIntervalEuclidean1D.Nonempty := by
  rw [unitIntervalEuclidean1D_eq_closedBall]; exact Metric.nonempty_closedBall.2 (by norm_num)

/-- `unitIntervalEuclidean1D` is metrically bounded. -/
theorem isBounded_unitIntervalEuclidean1D : Bornology.IsBounded unitIntervalEuclidean1D := by
  rw [unitIntervalEuclidean1D_eq_closedBall]; exact Metric.isBounded_closedBall

/-- `unitIntervalEuclidean1D` is convex over `ℝ`. -/
theorem convex_unitIntervalEuclidean1D : Convex ℝ unitIntervalEuclidean1D := by
  rw [unitIntervalEuclidean1D_eq_closedBall]; exact convex_closedBall _ _

/-- The metric diameter of `unitIntervalEuclidean1D` equals `1`. -/
@[simp, grind =]
theorem diam_unitIntervalEuclidean1D : Metric.diam unitIntervalEuclidean1D = 1 := by
  refine le_antisymm ?_ ?_
  · rw [unitIntervalEuclidean1D_eq_closedBall]
    exact (Metric.diam_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by norm_num)
  · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIntervalEuclidean1D := by
      simp [mem_unitIntervalEuclidean1D]
    have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ unitIntervalEuclidean1D := by
      simp [mem_unitIntervalEuclidean1D]
    have hd01 : dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      rw [dist_zero_left, norm_fin_one_eq_abs]; simp
    exact hd01 ▸ Metric.dist_le_diam_of_mem isBounded_unitIntervalEuclidean1D h0 h1

/-- The Chebyshev circumcenter of `unitIntervalEuclidean1D` is the midpoint
`EuclideanSpace.single 0 (1 / 2)`. -/
@[simp, grind =]
theorem circumcenter_unitIntervalEuclidean1D
    (hne : unitIntervalEuclidean1D.Nonempty := nonempty_unitIntervalEuclidean1D)
    (hbdd : Bornology.IsBounded unitIntervalEuclidean1D := isBounded_unitIntervalEuclidean1D) :
    Metric.circumcenter hne hbdd = EuclideanSpace.single 0 (1 / 2) := by
  let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hrad_c₁ : Metric.circumradius unitIntervalEuclidean1D c₁ ≤ 1 / 2 :=
    Metric.circumradius_le hne fun z hz ↦ by
      rw [unitIntervalEuclidean1D_eq_closedBall] at hz
      rw [dist_comm]; exact Metric.mem_closedBall.1 hz
  have hcc : Metric.IsCircumcenter unitIntervalEuclidean1D c₁ :=
    Metric.isCircumcenter_iff.2 fun x ↦ by
      have hlow := diam_div_two_le_circumradius hbdd x
      rw [diam_unitIntervalEuclidean1D] at hlow; linarith
  exact (Metric.eq_circumcenter_of_isCircumcenter hne hbdd hcc).symm

/-- The circumradius of `unitIntervalEuclidean1D` about its circumcenter equals `1 / 2`. -/
@[grind =]
theorem circumradius_unitIntervalEuclidean1D
    (hne : unitIntervalEuclidean1D.Nonempty := nonempty_unitIntervalEuclidean1D)
    (hbdd : Bornology.IsBounded unitIntervalEuclidean1D := isBounded_unitIntervalEuclidean1D) :
    Metric.circumradius unitIntervalEuclidean1D (Metric.circumcenter hne hbdd) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [circumcenter_unitIntervalEuclidean1D hne hbdd]
    refine Metric.circumradius_le hne fun z hz ↦ ?_
    rw [unitIntervalEuclidean1D_eq_closedBall] at hz
    rw [dist_comm]; exact Metric.mem_closedBall.1 hz
  · have hlow := diam_div_two_le_circumradius_circumcenter hne hbdd
    rwa [diam_unitIntervalEuclidean1D] at hlow

private lemma cond_volume_unitIntervalEuclidean1D_eq_map :
    MeasureTheory.volume[|unitIntervalEuclidean1D] =
      (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)]).map
        (fun w ↦ w + EuclideanSpace.single 0 (1 / 2)) := by
  let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hcond_closed_eq_open :
      MeasureTheory.volume[|Metric.closedBall c₁ (1 / 2)] =
        MeasureTheory.volume[|Metric.ball c₁ (1 / 2)] := by
    ext s hs
    rw [cond_apply' hs, cond_apply' hs,
      Measure.addHaar_closedBall_eq_addHaar_ball MeasureTheory.volume c₁ (1 / 2)]
    congr 1
    refine le_antisymm ?_
      (measure_mono (Set.inter_subset_inter_left s Metric.ball_subset_closedBall))
    have hsub :
        Metric.closedBall c₁ (1 / 2) ∩ s ⊆
          (Metric.ball c₁ (1 / 2) ∩ s) ∪ Metric.sphere c₁ (1 / 2) := fun z ⟨hz_cl, hzs⟩ ↦
      (Metric.mem_closedBall.1 hz_cl).lt_or_eq.imp (fun hlt ↦ ⟨Metric.mem_ball.2 hlt, hzs⟩)
        Metric.mem_sphere.2
    calc
      MeasureTheory.volume (Metric.closedBall c₁ (1 / 2) ∩ s)
        ≤ MeasureTheory.volume ((Metric.ball c₁ (1 / 2) ∩ s) ∪ Metric.sphere c₁ (1 / 2)) :=
          measure_mono hsub
      _ ≤ MeasureTheory.volume (Metric.ball c₁ (1 / 2) ∩ s) +
            MeasureTheory.volume (Metric.sphere c₁ (1 / 2)) := measure_union_le _ _
      _ = MeasureTheory.volume (Metric.ball c₁ (1 / 2) ∩ s) := by
          rw [Measure.addHaar_sphere MeasureTheory.volume c₁ (1 / 2), add_zero]
  rw [unitIntervalEuclidean1D_eq_closedBall, hcond_closed_eq_open]
  let e := MeasurableEquiv.addRight c₁
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    measurePreserving_add_right MeasureTheory.volume c₁
  have hpre_ball : e ⁻¹' Metric.ball c₁ (1 / 2) = Metric.ball 0 (1 / 2) := by
    ext w; simp [e, Metric.mem_ball, dist_eq_norm]
  ext s hs
  have hfun : (fun w ↦ w + EuclideanSpace.single 0 (1 / 2)) = ⇑e := rfl
  rw [hfun, Measure.map_apply e.measurable hs, cond_apply' hs,
    cond_apply' (e.measurable hs), ← hpre_ball,
    ← Set.preimage_inter, hmp.measure_preimage measurableSet_ball.nullMeasurableSet,
    hmp.measure_preimage (measurableSet_ball.inter hs).nullMeasurableSet]

/-- Lebesgue measure conditioned on `unitIntervalEuclidean1D` is a probability measure. -/
theorem isProbabilityMeasure_cond_volume_unitIntervalEuclidean1D :
    IsProbabilityMeasure (MeasureTheory.volume[|unitIntervalEuclidean1D]) := by
  rw [cond_volume_unitIntervalEuclidean1D_eq_map]
  have hprob := isProbabilityMeasure_cond_volume_ball (d := 1) (by norm_num : (0 : ℝ) < 1 / 2)
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_id.add continuous_const).measurable.aemeasurable).2 hprob

/-- Almost every point under `MeasureTheory.volume[|unitIntervalEuclidean1D]` belongs to
`unitIntervalEuclidean1D`. -/
theorem ae_mem_unitIntervalEuclidean1D_cond_volume :
    ∀ᵐ z ∂(MeasureTheory.volume[|unitIntervalEuclidean1D]), z ∈ unitIntervalEuclidean1D := by
  refine ae_cond_mem ?_
  rw [unitIntervalEuclidean1D_eq_closedBall]; exact measurableSet_closedBall

/-- Under the uniform probability measure on `unitIntervalEuclidean1D`, the expected distance to
its circumcenter equals `1 / 4`. -/
theorem integral_norm_sub_circumcenter_cond_volume_unitIntervalEuclidean1D
    (hne : unitIntervalEuclidean1D.Nonempty := nonempty_unitIntervalEuclidean1D)
    (hbdd : Bornology.IsBounded unitIntervalEuclidean1D := isBounded_unitIntervalEuclidean1D) :
    ∫ z, ‖z - Metric.circumcenter hne hbdd‖
      ∂(MeasureTheory.volume[|unitIntervalEuclidean1D]) = 1 / 4 := by
  let c₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  rw [circumcenter_unitIntervalEuclidean1D hne hbdd, cond_volume_unitIntervalEuclidean1D_eq_map]
  have hmeas : AEMeasurable (fun w : EuclideanSpace ℝ (Fin 1) ↦ w + c₁)
      (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)]) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hf_meas :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - c₁‖)
        ((MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)]).map
          (fun w ↦ w + c₁)) :=
    (continuous_id.sub continuous_const).norm.aestronglyMeasurable
  rw [integral_map hmeas hf_meas]
  have hsimp :
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖(w + c₁) - c₁‖) =
        fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w - 0‖ :=
    funext fun w ↦ by simp [c₁]
  rw [hsimp, integral_norm_sub_zero_cond_volume_ball_fin_one (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-! ### High-Dimensional Radial-Law Counterexample (`2 ≤ d`) -/

/-- For every dimension `2 ≤ d` and radius `0 < r`, the pushforward of the uniform open-ball
measure `MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]` under `z ↦ ‖z - 0‖`
differs from the one-dimensional uniform law `MeasureTheory.volume[|Set.Ioo (0 : ℝ) r]`. -/
theorem map_norm_sub_zero_cond_volume_ball_ne_uniform_Ioo {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : 0 < r) :
    (MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]).map
      (fun z ↦ ‖z - 0‖) ≠
      MeasureTheory.volume[|Set.Ioo (0 : ℝ) r] := by
  intro heq
  have eval_half := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic (r / 2))) heq
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - 0‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hpre :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - 0‖) ⁻¹' Set.Iic (r / 2) =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2) := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [Measure.map_apply hmeas measurableSet_Iic, hpre,
    cond_volume_ball_closedBall (by omega : 1 ≤ d) hr ⟨by positivity, by linarith⟩,
    cond_volume_Ioo_Iic hr] at eval_half
  have h_not_le : ¬ (r / 2 ≤ 0) := by linarith
  have h_lt_r : r / 2 < r := by linarith
  simp only [h_not_le, h_lt_r, ite_false, ite_true] at eval_half
  have hdiv : (r / 2) / r = (1 / 2 : ℝ) := by have := hr.ne'; field_simp
  rw [hdiv] at eval_half
  have hreal := congrArg ENNReal.toReal eval_half
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)] at hreal
  have hpow_lt : (1 / 2 : ℝ) ^ d < 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd).trans_lt (by norm_num)
  linarith

/-- For every dimension `2 ≤ d` and radius `0 < r`, the expected Euclidean norm under the uniform
open-ball measure `MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]` is
strictly larger than `r / 2`, and in particular not equal to `r / 2`. -/
theorem integral_norm_sub_zero_cond_volume_ball_ne_half {d : ℕ} (hd : 2 ≤ d) {r : ℝ}
    (hr : 0 < r) :
    ∫ z, ‖z - (0 : EuclideanSpace ℝ (Fin d))‖
      ∂(MeasureTheory.volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r]) ≠ r / 2 := by
  rw [integral_norm_sub_zero_cond_volume_ball hr]; intro heq
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_eq_div_iff hd1_pos.ne' two_ne_zero] at heq; nlinarith

end UniformBallAndInterval

end Papers.arxiv_2112_02956
