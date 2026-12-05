module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10401.GreedyPacking
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-Candidate Greedy Packing and Boundary-Phobic Greedy Packing

This module formalizes greedy packing on a finite candidate subset $S_N \subseteq S$
(Lemma 3.7 and Theorem 3.8) and boundary-phobic greedy packing with objective
$D_\beta(x, X, S) = \min\{\mathrm{dist}(x, X), \beta\,\mathrm{dist}(x, \partial S)\}$ on the
Euclidean unit hypercube $[0, 1]^d$ (Theorem 3.9).

## Main declarations

* **Finite-candidate fill-distance comparison and performance bounds**:
  `Papers.arxiv_2112_10401.fillDistance_subset_le_fillDistance`,
  `Papers.arxiv_2112_10401.fillDistance_le_fillDistance_add_fillDistance`,
  `Papers.arxiv_2112_10401.fillDistance_discrete_sandwiches`,
  `Papers.arxiv_2112_10401.finiteCandidate_greedyPacking_bounds`,
  `Papers.arxiv_2112_10401.finiteCandidate_greedyPacking_bounds_observable`,
  `Papers.arxiv_2112_10401.finiteCandidate_greedyPacking_bounds_evalSet`.
* **Boundary-phobic greedy packing**:
  `Papers.arxiv_2112_10401.boundaryPhobicObj`,
  `Papers.arxiv_2112_10401.IsBoundaryPhobicUpTo`,
  `Papers.arxiv_2112_10401.IsBoundaryPhobicSeq`,
  `Papers.arxiv_2112_10401.exists_isBoundaryPhobicSeq`.
* **Unit hypercube boundary distance and relaxed-greedy equivalence**:
  `Papers.arxiv_2112_10401.unitCube`,
  `Papers.arxiv_2112_10401.unitCubeCenter`,
  `Papers.arxiv_2112_10401.isCompact_unitCube`,
  `Papers.arxiv_2112_10401.nonempty_unitCube`,
  `Papers.arxiv_2112_10401.infinite_unitCube`,
  `Papers.arxiv_2112_10401.infDist_frontier_unitCube_eq`,
  `Papers.arxiv_2112_10401.isRelaxedGreedyUpTo_of_isBoundaryPhobicUpTo_unitCube`,
  `Papers.arxiv_2112_10401.isRelaxedGreedySeq_of_isBoundaryPhobicSeq_unitCube`,
  `Papers.arxiv_2112_10401.boundaryPhobicSeq_unitCube_bounds`,
  `Papers.arxiv_2112_10401.exists_boundaryPhobicSeq_unitCube`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 3.3, Lemma 3.7 (`\label{L:discreteCR}`, `mcom_PZ_hal.tex:483–488`):
  `fillDistance_subset_le_fillDistance`, `fillDistance_le_fillDistance_add_fillDistance`,
  `fillDistance_discrete_sandwiches`.
* Section 3.3, Theorem 3.8 (`\label{Th:PerfGreedypackingGrid}`, `\eqref{PerfGreedypackingGrid}`,
  `mcom_PZ_hal.tex:501–522`): `finiteCandidate_greedyPacking_bounds`,
  `finiteCandidate_greedyPacking_bounds_observable`, `finiteCandidate_greedyPacking_bounds_evalSet`.
* Section 3.4, Eq. (`\label{Dbeta}`, `mcom_PZ_hal.tex:528–530`): `boundaryPhobicObj`,
  `IsBoundaryPhobicUpTo`, `IsBoundaryPhobicSeq`, `exists_isBoundaryPhobicSeq`.
* Section 3.4, Theorem 3.9 (`\label{Th:boundary-phobic=Algorithm2}`, `mcom_PZ_hal.tex:537–561`):
  `unitCube`, `infDist_frontier_unitCube_eq`,
  `isRelaxedGreedyUpTo_of_isBoundaryPhobicUpTo_unitCube`,
  `isRelaxedGreedySeq_of_isBoundaryPhobicSeq_unitCube`, `boundaryPhobicSeq_unitCube_bounds`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Metric

/-! ### 1. Greedy packing for a finite candidate set -/

section FiniteCandidatePseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Restricting the evaluation domain from $S$ to a nonempty subset $S_N \subseteq S$ cannot
increase the fill distance of $X$. -/
theorem fillDistance_subset_le_fillDistance {SN S X : Set E} (hSN : SN.Nonempty) (hsub : SN ⊆ S)
    (hS_bdd : Bornology.IsBounded S) : Metric.fillDistance X SN ≤ Metric.fillDistance X S := by
  rw [fillDistance_le_iff hSN (hS_bdd.subset hsub)]
  exact fun y hy ↦ le_fillDistance_of_mem hS_bdd (hsub hy)

/-- Triangle inequality for fill distance through a nonempty bounded intermediate set $S_N$:
$h(X, S) \le h(X, S_N) + h(S_N, S)$. -/
theorem fillDistance_le_fillDistance_add_fillDistance {SN S X : Set E} (hSN : SN.Nonempty)
    (hSN_bdd : Bornology.IsBounded SN) (hS_bdd : Bornology.IsBounded S) :
    Metric.fillDistance X S ≤ Metric.fillDistance X SN + Metric.fillDistance SN S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp [fillDistance_empty_right, fillDistance_nonneg]
  · rw [fillDistance_le_iff hS_ne hS_bdd]; intro y hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨w, hwSN, hyw⟩ := (Metric.infDist_lt_iff hSN).mp
      (lt_add_of_le_of_pos (le_fillDistance_of_mem hS_bdd hy) hε)
    linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := w) (s := X),
      le_fillDistance_of_mem (X := X) hSN_bdd hwSN]

/-- Sandwich inequality comparing fill distance on $S$ and on a nonempty subset $S_N \subseteq S$:
$h(X, S_N) \le h(X, S) \le h(X, S_N) + h(S_N, S)$. -/
theorem fillDistance_discrete_sandwiches {SN S X : Set E} (hSN : SN.Nonempty) (hsub : SN ⊆ S)
    (hS_bdd : Bornology.IsBounded S) :
    Metric.fillDistance X SN ≤ Metric.fillDistance X S ∧
      Metric.fillDistance X S ≤ Metric.fillDistance X SN + Metric.fillDistance SN S :=
  ⟨fillDistance_subset_le_fillDistance hSN hsub hS_bdd,
    fillDistance_le_fillDistance_add_fillDistance hSN (hS_bdd.subset hsub) hS_bdd⟩

end FiniteCandidatePseudoMetric

section FiniteCandidateMetric

variable {E : Type*} [MetricSpace E]

private lemma fillDistance_designPrefix_pos_of_lt {N : ℕ} {SN S : Set E} {x : ℕ → E}
    (hSN_sub : SN ⊆ S) (hSN_fin : SN.Finite) (hSN_card : SN.ncard = N)
    (hS_bdd : Bornology.IsBounded S) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    0 < Metric.fillDistance (designPrefix x n) SN ∧
      0 < Metric.fillDistance (designPrefix x n) S := by
  have hnot_sub : ¬ SN ⊆ designPrefix x n := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (finite_designPrefix x n)
    have hcard_le : (designPrefix x n).ncard ≤ n := by
      rw [designPrefix_def]
      exact (Set.ncard_image_le (Set.finite_Iio n)).trans_eq
        (by rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio])
    omega
  obtain ⟨y, hySN, hy_not⟩ := Set.not_subset.mp hnot_sub
  have hpos_inf : 0 < Metric.infDist y (designPrefix x n) := by
    refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 ↦ hy_not ?_)
    exact ((finite_designPrefix x n).isClosed.mem_iff_infDist_zero
      (designPrefix_nonempty x hn1)).mpr h0
  have hpos_SN : 0 < Metric.fillDistance (designPrefix x n) SN :=
    hpos_inf.trans_le (le_fillDistance_of_mem hSN_fin.isBounded hySN)
  have hSN_ne : SN.Nonempty := ⟨y, hySN⟩
  exact ⟨hpos_SN, hpos_SN.trans_le (fillDistance_subset_le_fillDistance hSN_ne hSN_sub hS_bdd)⟩

private lemma finiteCandidate_isRelaxedGreedyUpTo {N : ℕ} {SN S : Set E} {x : ℕ → E}
    (hSN_sub : SN ⊆ S) (hSN_fin : SN.Finite) (hSN_card : SN.ncard = N)
    (hS_bdd : Bornology.IsBounded S) (hx : IsGreedyPackingUpTo N SN x)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    IsRelaxedGreedyUpTo
      (1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S)
      (n + 1) S x := by
  have hx' := isGreedyPackingUpTo_iff.mp hx
  have hSN_ne : SN.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hfn_pos : 0 < Metric.fillDistance (designPrefix x n) S :=
    (fillDistance_designPrefix_pos_of_lt hSN_sub hSN_fin hSN_card hS_bdd hn1 hnN).2
  refine isRelaxedGreedyUpTo_iff.mpr ⟨hSN_sub hx'.1, fun m hm ↦ ?_⟩
  refine ⟨hSN_sub (hx'.2 m (by omega)).1, ?_⟩
  have hanti : Metric.fillDistance (designPrefix x n) S ≤
      Metric.fillDistance (designPrefix x (m + 1)) S :=
    fillDistance_anti_left (designPrefix_nonempty x (by omega))
      (designPrefix_mono (by omega)) hS_bdd
  have hfm_pos : 0 < Metric.fillDistance (designPrefix x (m + 1)) S := hfn_pos.trans_le hanti
  have hdiv_le : Metric.fillDistance SN S / Metric.fillDistance (designPrefix x (m + 1)) S ≤
      Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S :=
    div_le_div_of_nonneg_left (fillDistance_nonneg SN S) hfn_pos hanti
  have hmul_le :
      (1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S) *
        Metric.fillDistance (designPrefix x (m + 1)) S ≤
      Metric.fillDistance (designPrefix x (m + 1)) S - Metric.fillDistance SN S := by
    calc (1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S) *
          Metric.fillDistance (designPrefix x (m + 1)) S
        ≤ (1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x (m + 1)) S) *
            Metric.fillDistance (designPrefix x (m + 1)) S :=
          mul_le_mul_of_nonneg_right (by linarith) hfm_pos.le
      _ = Metric.fillDistance (designPrefix x (m + 1)) S - Metric.fillDistance SN S := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hfm_pos.ne']
  have htri := fillDistance_le_fillDistance_add_fillDistance
    (X := designPrefix x (m + 1)) hSN_ne hSN_fin.isBounded hS_bdd
  rw [hx.infDist_eq_fillDistance hSN_fin.isBounded (by omega : m + 1 < N)]
  linarith

private lemma fillDistance_singleton_le_two_mul_optimalFillDistance {S : Set E}
    (hS_bdd : Bornology.IsBounded S) {x₀ : E} (hx₀ : x₀ ∈ S) :
    Metric.fillDistance ({x₀} : Set E) S ≤ 2 * optimalFillDistance 1 S := by
  have hcard1 : ((1 : ℕ) : ENat) ≤ S.encard := by simpa using Set.encard_pos.mpr ⟨x₀, hx₀⟩
  suffices Metric.fillDistance ({x₀} : Set E) S / 2 ≤ optimalFillDistance 1 S by linarith
  refine le_optimalFillDistance hcard1 fun Y hY ↦ ?_
  obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp hY.ncard_eq
  suffices Metric.fillDistance ({x₀} : Set E) S ≤ 2 * Metric.fillDistance ({y} : Set E) S by
    linarith
  rw [fillDistance_le_iff ⟨x₀, hx₀⟩ hS_bdd]; intro z hzS
  have hzy : dist z y ≤ Metric.fillDistance ({y} : Set E) S := by
    rw [← Metric.infDist_singleton]; exact le_fillDistance_of_mem hS_bdd hzS
  have hyx : dist y x₀ ≤ Metric.fillDistance ({y} : Set E) S := by
    rw [dist_comm, ← Metric.infDist_singleton]; exact le_fillDistance_of_mem hS_bdd hx₀
  rw [Metric.infDist_singleton]; linarith [dist_triangle z y x₀]

/-- Performance bounds for greedy packing restricted to a finite candidate subset
$S_N \subseteq S$ of cardinality $N$: for $1 \le n < N$ with
$\alpha_n = 1 - h(S_N, S) / h(\mathbf{X}_n, S) > 0$, we have
$h(\mathbf{X}_n, S) \le (2 / \alpha_n)\,h_n^*$, and for $2 \le n < N$,
$q(\mathbf{X}_n) \ge (\alpha_n / 2)\,q_n^*$ and $\rho(\mathbf{X}_n, S) \le 2 / \alpha_n$. -/
theorem finiteCandidate_greedyPacking_bounds {N : ℕ} {SN S : Set E} {x : ℕ → E}
    (hSN_sub : SN ⊆ S) (hSN_fin : SN.Finite) (hSN_card : SN.ncard = N)
    (hS_bdd : Bornology.IsBounded S) (hx : IsGreedyPackingUpTo N SN x)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    (hα : 0 < 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S) :
    let α := 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S
    Metric.fillDistance (designPrefix x n) S ≤ (2 / α) * optimalFillDistance n S ∧
      (2 ≤ n →
        (α / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
          Metric.meshRatio (designPrefix x n) S ≤ 2 / α) := by
  intro α
  have hx' := isGreedyPackingUpTo_iff.mp hx
  have hrel := finiteCandidate_isRelaxedGreedyUpTo hSN_sub hSN_fin hSN_card hS_bdd hx hn1 hnN
  have hS_encard : ((n + 1 : ℕ) : ENat) ≤ S.encard := by
    have hSN_enc : (N : ENat) ≤ SN.encard := by rw [← hSN_card, hSN_fin.cast_ncard_eq]
    exact (Nat.cast_le.mpr (by omega)).trans (hSN_enc.trans (Set.encard_le_encard hSN_sub))
  refine ⟨?_, fun hn2 ↦ ?_⟩
  · rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
    · rw [designPrefix_one]
      have h1 := fillDistance_singleton_le_two_mul_optimalFillDistance hS_bdd (hSN_sub hx'.1)
      have hdiv_nn : 0 ≤ Metric.fillDistance SN S / Metric.fillDistance (designPrefix x 1) S :=
        div_nonneg (fillDistance_nonneg _ _) (fillDistance_nonneg _ _)
      have h2_le : (2 : ℝ) ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (optimalFillDistance_nonneg 1 S))
    · exact (relaxedGreedyUpTo_bounds hrel hα hS_bdd hS_encard hn_gt1 (Nat.le_succ n)).1
  · exact (relaxedGreedyUpTo_bounds hrel hα hS_bdd hS_encard hn2 (Nat.le_succ n)).2

/-- Observable-ratio variant of `finiteCandidate_greedyPacking_bounds` using the computable ratio
$a_n = 1 - h(S_N, S) / h(\mathbf{X}_n, S_N) \le \alpha_n$. -/
theorem finiteCandidate_greedyPacking_bounds_observable {N : ℕ} {SN S : Set E} {x : ℕ → E}
    (hSN_sub : SN ⊆ S) (hSN_fin : SN.Finite) (hSN_card : SN.ncard = N)
    (hS_bdd : Bornology.IsBounded S) (hx : IsGreedyPackingUpTo N SN x)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    (ha : 0 < 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) SN) :
    let a := 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) SN
    Metric.fillDistance (designPrefix x n) S ≤ (2 / a) * optimalFillDistance n S ∧
      (2 ≤ n →
        (a / 2) * optimalSeparationRadius n S ≤ Metric.separationRadius (designPrefix x n) ∧
          Metric.meshRatio (designPrefix x n) S ≤ 2 / a) := by
  intro a
  have hSN_ne : SN.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hfSN_pos : 0 < Metric.fillDistance (designPrefix x n) SN :=
    (fillDistance_designPrefix_pos_of_lt hSN_sub hSN_fin hSN_card hS_bdd hn1 hnN).1
  have hf_le : Metric.fillDistance (designPrefix x n) SN ≤
      Metric.fillDistance (designPrefix x n) S :=
    fillDistance_subset_le_fillDistance hSN_ne hSN_sub hS_bdd
  have ha_le : a ≤ 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S := by
    have hdiv := div_le_div_of_nonneg_left (fillDistance_nonneg SN S) hfSN_pos hf_le
    dsimp only [a]; linarith
  have hα_pos : 0 < 1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S :=
    ha.trans_le ha_le
  obtain ⟨hfd, hrest⟩ :=
    finiteCandidate_greedyPacking_bounds hSN_sub hSN_fin hSN_card hS_bdd hx hn1 hnN hα_pos
  have hdiv_le : 2 / (1 - Metric.fillDistance SN S / Metric.fillDistance (designPrefix x n) S) ≤
      2 / a :=
    div_le_div_of_nonneg_left zero_le_two ha ha_le
  refine ⟨hfd.trans (mul_le_mul_of_nonneg_right hdiv_le (optimalFillDistance_nonneg n S)),
    fun hn2 ↦ ?_⟩
  obtain ⟨hsr, hmr⟩ := hrest hn2
  refine ⟨?_, hmr.trans hdiv_le⟩
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_le zero_le_two)
    (optimalSeparationRadius_nonneg n S)).trans hsr

/-- Evaluation-grid specialization of `finiteCandidate_greedyPacking_bounds` for any finite grid
$S_{N'} \supseteq S_N$. -/
theorem finiteCandidate_greedyPacking_bounds_evalSet {N : ℕ} {SN SN' : Set E} {x : ℕ → E}
    (hSN_sub : SN ⊆ SN') (hSN_fin : SN.Finite) (hSN_card : SN.ncard = N)
    (hSN'_fin : SN'.Finite) (hx : IsGreedyPackingUpTo N SN x)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N)
    (hα : 0 < 1 - Metric.fillDistance SN SN' / Metric.fillDistance (designPrefix x n) SN') :
    let α := 1 - Metric.fillDistance SN SN' / Metric.fillDistance (designPrefix x n) SN'
    Metric.fillDistance (designPrefix x n) SN' ≤ (2 / α) * optimalFillDistance n SN' ∧
      (2 ≤ n →
        (α / 2) * optimalSeparationRadius n SN' ≤ Metric.separationRadius (designPrefix x n) ∧
          Metric.meshRatio (designPrefix x n) SN' ≤ 2 / α) :=
  finiteCandidate_greedyPacking_bounds hSN_sub hSN_fin hSN_card hSN'_fin.isBounded hx hn1 hnN hα

end FiniteCandidateMetric

/-! ### 2. Boundary-phobic greedy packing -/

section BoundaryPhobicDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- Boundary-phobic greedy objective
$D_\beta(x, X, S) = \min\{\mathrm{dist}(x, X),\, \beta\,\mathrm{dist}(x, \partial S)\}$. -/
noncomputable def boundaryPhobicObj (β : ℝ) (X S : Set E) (x : E) : ℝ :=
  min (Metric.infDist x X) (β * Metric.infDist x (frontier S))

theorem boundaryPhobicObj_def (β : ℝ) (X S : Set E) (x : E) :
    boundaryPhobicObj β X S x = min (Metric.infDist x X) (β * Metric.infDist x (frontier S)) := by
  unfold boundaryPhobicObj; rfl

private lemma boundaryPhobicObj_nonneg {β : ℝ} (hβ : 0 ≤ β) (X S : Set E) (x : E) :
    0 ≤ boundaryPhobicObj β X S x :=
  le_min Metric.infDist_nonneg (mul_nonneg hβ Metric.infDist_nonneg)

private lemma boundaryPhobicObj_le_infDist (β : ℝ) (X S : Set E) (x : E) :
    boundaryPhobicObj β X S x ≤ Metric.infDist x X := min_le_left _ _

private lemma boundaryPhobicObj_le_mul_infDist_frontier (β : ℝ) (X S : Set E) (x : E) :
    boundaryPhobicObj β X S x ≤ β * Metric.infDist x (frontier S) := min_le_right _ _

private lemma continuous_boundaryPhobicObj (β : ℝ) (X S : Set E) :
    Continuous (boundaryPhobicObj β X S) :=
  (Metric.continuous_infDist_pt X).min
    (continuous_const.mul (Metric.continuous_infDist_pt (frontier S)))

/-- A sequence $x : \mathbb{N} \to E$ satisfies $\beta$-boundary-phobic greedy packing in $S$ up
to length $N$ if $x_0 \in S$ and for every $n$ with $n + 1 < N$, $x_{n+1} \in S$ maximizes
`boundaryPhobicObj β (designPrefix x (n + 1)) S` over $S$. -/
def IsBoundaryPhobicUpTo (β : ℝ) (N : ℕ) (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n, n + 1 < N →
    x (n + 1) ∈ S ∧
      IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1))

theorem isBoundaryPhobicUpTo_def (β : ℝ) (N : ℕ) (S : Set E) (x : ℕ → E) :
    IsBoundaryPhobicUpTo β N S x =
      (x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1))) := by
  unfold IsBoundaryPhobicUpTo; rfl

@[simp, grind =]
theorem isBoundaryPhobicUpTo_iff {β : ℝ} {N : ℕ} {S : Set E} {x : ℕ → E} :
    IsBoundaryPhobicUpTo β N S x ↔
      x 0 ∈ S ∧ ∀ n, n + 1 < N →
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1)) := by
  unfold IsBoundaryPhobicUpTo; rfl

/-- An infinite sequence $x : \mathbb{N} \to E$ is a $\beta$-boundary-phobic greedy packing
sequence in $S$ if $x_0 \in S$ and at every step $n \ge 0$, $x_{n+1} \in S$ maximizes
`boundaryPhobicObj β (designPrefix x (n + 1)) S` over $S$. -/
def IsBoundaryPhobicSeq (β : ℝ) (S : Set E) (x : ℕ → E) : Prop :=
  x 0 ∈ S ∧ ∀ n,
    x (n + 1) ∈ S ∧
      IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1))

theorem isBoundaryPhobicSeq_def (β : ℝ) (S : Set E) (x : ℕ → E) :
    IsBoundaryPhobicSeq β S x =
      (x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1))) := by
  unfold IsBoundaryPhobicSeq; rfl

@[simp, grind =]
theorem isBoundaryPhobicSeq_iff {β : ℝ} {S : Set E} {x : ℕ → E} :
    IsBoundaryPhobicSeq β S x ↔
      x 0 ∈ S ∧ ∀ n,
        x (n + 1) ∈ S ∧
          IsMaxOn (fun y ↦ boundaryPhobicObj β (designPrefix x (n + 1)) S y) S (x (n + 1)) := by
  unfold IsBoundaryPhobicSeq; rfl

/-- Every $\beta$-boundary-phobic greedy packing sequence satisfies `IsBoundaryPhobicUpTo β N`
for every truncation $N$. -/
theorem IsBoundaryPhobicSeq.upTo {β : ℝ} {S : Set E} {x : ℕ → E}
    (h : IsBoundaryPhobicSeq β S x) (N : ℕ) : IsBoundaryPhobicUpTo β N S x :=
  isBoundaryPhobicUpTo_iff.mpr ⟨(isBoundaryPhobicSeq_iff.mp h).1,
    fun n _ ↦ (isBoundaryPhobicSeq_iff.mp h).2 n⟩

/-- A sequence is a $\beta$-boundary-phobic greedy packing sequence if and only if it satisfies
`IsBoundaryPhobicUpTo β N` for all $N \in \mathbb{N}$. -/
theorem isBoundaryPhobicSeq_iff_forall_upTo {β : ℝ} {S : Set E} {x : ℕ → E} :
    IsBoundaryPhobicSeq β S x ↔ ∀ N, IsBoundaryPhobicUpTo β N S x :=
  ⟨fun h N ↦ h.upTo N, fun h ↦ isBoundaryPhobicSeq_iff.mpr
    ⟨(isBoundaryPhobicUpTo_iff.mp (h 0)).1,
      fun n ↦ (isBoundaryPhobicUpTo_iff.mp (h (n + 2))).2 n (by omega)⟩⟩

/-- On any compact set $S$ containing $x_0$, a $\beta$-boundary-phobic greedy packing sequence
starting at $x_0$ exists. -/
theorem exists_isBoundaryPhobicSeq (β : ℝ) {S : Set E} (hS : IsCompact S) {x₀ : E}
    (hx₀ : x₀ ∈ S) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsBoundaryPhobicSeq β S x := by
  have hstep : ∀ A : Set E, ∃ z ∈ S, IsMaxOn (fun y ↦ boundaryPhobicObj β A S y) S z := fun A ↦
    hS.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_boundaryPhobicObj β A S).continuousOn
  let state : ℕ → E × Set E := fun n ↦ Nat.rec (x₀, {x₀})
    (fun _ st ↦ let z := (hstep st.2).choose; (z, insert z st.2)) n
  let x : ℕ → E := fun n ↦ (state n).1
  have hstate_snd : ∀ n : ℕ, (state n).2 = designPrefix x (n + 1) := by
    intro n; induction n with
    | zero => exact (designPrefix_one x).symm
    | succ k ih => rw [designPrefix_succ, ← ih]
  refine ⟨x, rfl, isBoundaryPhobicSeq_iff.mpr ⟨hx₀, fun n ↦ ?_⟩⟩
  rw [← hstate_snd n]; exact (hstep (state n).2).choose_spec

end BoundaryPhobicDefs

/-! ### 3. Unit hypercube $[0, 1]^d$ and its boundary distance -/

section UnitCubeBoundary

/-- The closed unit hypercube $[0, 1]^d \subset \mathbb{R}^d$ in Euclidean space. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
  unfold unitCube; rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitCube; rfl

/-- The center point $(1/2, \dots, 1/2)$ of the unit hypercube $[0, 1]^d$. -/
noncomputable def unitCubeCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))

@[simp, grind =]
theorem unitCubeCenter_apply (d : ℕ) (j : Fin d) : unitCubeCenter d j = 1 / 2 := by
  unfold unitCubeCenter; rfl

/-- The center point lies in `unitCube d`. -/
theorem unitCubeCenter_mem_unitCube (d : ℕ) : unitCubeCenter d ∈ unitCube d :=
  mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma unitCube_eq_preimage (d : ℕ) :
    unitCube d = (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ) ⁻¹'
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, mem_unitCube_iff]
  rfl

/-- The unit hypercube $[0, 1]^d$ is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  rw [unitCube_eq_preimage]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).continuous

/-- The unit hypercube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_eq_preimage]
  exact (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The unit hypercube $[0, 1]^d$ is nonempty for every dimension $d \in \mathbb{N}$. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨unitCubeCenter d, unitCubeCenter_mem_unitCube d⟩

/-- For $d \ge 1$, the unit hypercube $[0, 1]^d$ is infinite. -/
theorem infinite_unitCube {d : ℕ} (hd : 1 ≤ d) : (unitCube d).Infinite := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hinj : Function.Injective f := fun t₁ t₂ h ↦
    congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h
  have himg : f '' Set.Icc (0 : ℝ) 1 ⊆ unitCube d := by
    rintro _ ⟨t, ht, rfl⟩; exact mem_unitCube_iff.mpr fun _ ↦ ht
  exact ((Set.Icc_infinite zero_lt_one).image hinj.injOn).mono himg

private lemma interior_unitCube (d : ℕ) :
    interior (unitCube d) = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)
  rw [unitCube_eq_preimage, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext x
  simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    interior_Icc, Set.mem_ofPred_eq]
  rfl

private lemma frontier_unitCube (d : ℕ) :
    frontier (unitCube d) =
      {x : EuclideanSpace ℝ (Fin d) | x ∈ unitCube d ∧ ∃ j, x j = 0 ∨ x j = 1} := by
  rw [frontier, (isClosed_unitCube d).closure_eq, interior_unitCube]
  ext x
  simp only [Set.mem_sdiff, mem_unitCube_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo,
    not_forall]
  refine ⟨fun ⟨hx, j, hj⟩ ↦ ⟨hx, j, ?_⟩, fun ⟨hx, j, hj⟩ ↦ ⟨hx, j, ?_⟩⟩
  · have h0 := (hx j).1; have h1 := (hx j).2
    by_cases h0' : x j = 0
    · exact Or.inl h0'
    · right; by_contra h1'; exact hj ⟨lt_of_le_of_ne h0 (Ne.symm h0'), lt_of_le_of_ne h1 h1'⟩
  · rcases hj with h0 | h1 <;> intro h <;> linarith [h.1, h.2]

private lemma frontier_unitCube_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (frontier (unitCube d)).Nonempty := by
  refine ⟨0, (frontier_unitCube d).symm ▸
    ⟨mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨0, hd⟩, Or.inl rfl⟩⟩

/-- Exact distance to the boundary $\partial [0, 1]^d$ of the unit hypercube in Euclidean norm:
for $x \in [0, 1]^d$ and $d \ge 1$,
$\mathrm{dist}(x, \partial [0, 1]^d) = \min_{1 \le j \le d} \min(x_j, 1 - x_j)$. -/
theorem infDist_frontier_unitCube_eq {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    Metric.infDist x (frontier (unitCube d)) =
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ min (x j) (1 - x j)) := by
  have hx' := mem_unitCube_iff.mp hx
  have hfr_ne : (frontier (unitCube d)).Nonempty := frontier_unitCube_nonempty hd
  refine le_antisymm ?_ ?_
  · refine (Finset.le_inf' _ _ fun j₀ _ ↦ ?_)
    classical
    let c : ℝ := if x j₀ ≤ 1 - x j₀ then 0 else 1
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ if j = j₀ then c else x j)
    have hy_fr : y ∈ frontier (unitCube d) := by
      rw [frontier_unitCube]
      refine ⟨mem_unitCube_iff.mpr fun j ↦ ?_, j₀, ?_⟩
      · dsimp only [y, c]; split_ifs <;> simp [hx' j]
      · dsimp only [y, c]; simp only [↓reduceIte]; split_ifs <;> simp
    have hdist_eq : dist x y = min (x j₀) (1 - x j₀) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp_rw [PiLp.sub_apply]
      have hsum : ∑ j : Fin d, ‖x j - y j‖ ^ 2 = (min (x j₀) (1 - x j₀)) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · dsimp only [y, c]; simp only [↓reduceIte]
          split_ifs with hle
          · have h0 := (hx' j₀).1
            rw [sub_zero, Real.norm_of_nonneg h0, min_eq_left hle]
          · have h1 := (hx' j₀).2
            have habs : ‖x j₀ - 1‖ = 1 - x j₀ := by
              rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
            rw [habs, min_eq_right (le_of_not_ge hle)]
        · intro j _ hj; simp [y, hj]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      have hmin_nn : 0 ≤ min (x j₀) (1 - x j₀) :=
        le_min (hx' j₀).1 (sub_nonneg.mpr (hx' j₀).2)
      rw [hsum, Real.sqrt_sq hmin_nn]
    exact (Metric.infDist_le_dist_of_mem hy_fr).trans_eq hdist_eq
  · rw [Metric.le_infDist hfr_ne]; intro y hy
    rw [frontier_unitCube] at hy
    obtain ⟨_, j₀, hj₀⟩ := hy
    have hcoord : ‖x j₀ - y j₀‖ ≤ dist x y := by
      rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - y) j₀
    have hmin_le : min (x j₀) (1 - x j₀) ≤ ‖x j₀ - y j₀‖ := by
      rcases hj₀ with h0 | h1
      · rw [h0, sub_zero, Real.norm_of_nonneg (hx' j₀).1]; exact min_le_left _ _
      · rw [h1, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hx' j₀).2]), neg_sub]
        exact min_le_right _ _
    have hfin_le : Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun j ↦ min (x j) (1 - x j)) ≤ min (x j₀) (1 - x j₀) :=
      Finset.inf'_le (fun j ↦ min (x j) (1 - x j)) (Finset.mem_univ j₀)
    exact hfin_le.trans (hmin_le.trans hcoord)

/-- Every point of $[0, 1]^d$ ($d \ge 1$) lies at distance at most $1/2$ from
$\partial [0, 1]^d$. -/
theorem infDist_frontier_unitCube_le_half {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) : Metric.infDist x (frontier (unitCube d)) ≤ 1 / 2 := by
  rw [infDist_frontier_unitCube_eq hd hx]
  refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, hd⟩)).trans ?_
  linarith [min_le_left (x ⟨0, hd⟩) (1 - x ⟨0, hd⟩), min_le_right (x ⟨0, hd⟩) (1 - x ⟨0, hd⟩)]

/-- The center $(1/2, \dots, 1/2)$ lies at distance $1/2$ from $\partial [0, 1]^d$ ($d \ge 1$). -/
theorem infDist_frontier_unitCube_center {d : ℕ} (hd : 1 ≤ d) :
    Metric.infDist (unitCubeCenter d) (frontier (unitCube d)) = 1 / 2 := by
  rw [infDist_frontier_unitCube_eq hd (unitCubeCenter_mem_unitCube d)]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ by simp; norm_num)
  exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, hd⟩)).trans_eq (by simp; norm_num)

end UnitCubeBoundary

/-! ### 4. Boundary-phobic greedy packing on the unit hypercube -/

section BoundaryPhobicUnitCube

private lemma unitCube_clamp_dist_le {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCube d) :
    let y' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ max t (min (1 - t) (y j)))
    y' ∈ unitCube d ∧ dist y y' ≤ Real.sqrt (d : ℝ) * t := by
  intro y'
  have hy' := mem_unitCube_iff.mp hy
  refine ⟨mem_unitCube_iff.mpr fun j ↦
    ⟨le_sup_of_le_left ht0, max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp_rw [PiLp.sub_apply]
  have hsum : ∑ j : Fin d, ‖y j - y' j‖ ^ 2 ≤ (d : ℝ) * t ^ 2 := by
    calc ∑ j : Fin d, ‖y j - y' j‖ ^ 2
        ≤ ∑ _j : Fin d, t ^ 2 := Finset.sum_le_sum fun j _ ↦ ?_
      _ = (d : ℝ) * t ^ 2 := by simp
    have hy0 := (hy' j).1; have hy1 := (hy' j).2
    have hlo : -t ≤ y j - y' j := by
      dsimp only [y']
      have : max t (min (1 - t) (y j)) ≤ y j + t :=
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))
      linarith
    have hhi : y j - y' j ≤ t := by
      dsimp only [y']
      have : y j - t ≤ max t (min (1 - t) (y j)) :=
        le_max_of_le_right (le_min (by linarith) (by linarith))
      linarith
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hlo, hhi⟩) 2
  calc Real.sqrt (∑ j : Fin d, ‖y j - y' j‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * t ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * t := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq ht0]

private lemma infDist_le_of_boundaryPhobic_unitCube {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    {X : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_mem : xStar ∈ unitCube d)
    (hxStar : IsMaxOn (fun y ↦ boundaryPhobicObj β X (unitCube d) y) (unitCube d) xStar)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCube d) :
    Metric.infDist y X ≤ (1 + Real.sqrt (d : ℝ) / β) * Metric.infDist xStar X := by
  set r := boundaryPhobicObj β X (unitCube d) xStar
  have hr_nn : 0 ≤ r := boundaryPhobicObj_nonneg hβ.le X (unitCube d) xStar
  have hr_inf : r ≤ Metric.infDist xStar X := boundaryPhobicObj_le_infDist β X (unitCube d) xStar
  have hr_bdry : r ≤ β * (1 / 2) :=
    (boundaryPhobicObj_le_mul_infDist_frontier β X (unitCube d) xStar).trans
      (mul_le_mul_of_nonneg_left (infDist_frontier_unitCube_le_half hd hxStar_mem) hβ.le)
  have ht0 : 0 ≤ r / β := div_nonneg hr_nn hβ.le
  have ht1 : r / β ≤ 1 / 2 := (div_le_iff₀ hβ).mpr (by linarith)
  obtain ⟨hy'_mem, hdist_yy'⟩ := unitCube_clamp_dist_le ht0 ht1 hy
  set y' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ max (r / β) (min (1 - r / β) (y j)))
  have hy'_inf : Metric.infDist y' X ≤ Metric.infDist xStar X := by
    rcases lt_or_eq_of_le ht1 with ht_lt | ht_eq
    · suffices Metric.infDist y' X ≤ r from this.trans hr_inf
      let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
        (1 - (1 / (k + 2 : ℝ))) • y' + (1 / (k + 2 : ℝ)) • unitCubeCenter d
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds y') := by
        have ht_tendsto : Filter.Tendsto (fun k : ℕ ↦ (1 / (k + 2 : ℝ))) Filter.atTop (nhds 0) := by
          have hc :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine hc.congr fun k ↦ ?_
          dsimp only [Function.comp_apply]; push_cast; ring
        have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 - (1 / (k + 2 : ℝ))) • y') Filter.atTop
            (nhds ((1 - (0 : ℝ)) • y')) :=
          Filter.Tendsto.smul (tendsto_const_nhds.sub ht_tendsto) tendsto_const_nhds
        have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 / (k + 2 : ℝ)) • unitCubeCenter d) Filter.atTop
            (nhds ((0 : ℝ) • unitCubeCenter d)) :=
          Filter.Tendsto.smul ht_tendsto tendsto_const_nhds
        simpa [seq] using h1.add h2
      have hseq_le : ∀ k : ℕ, Metric.infDist (seq k) X ≤ r := fun k ↦ by
        have hk_pos : 0 < (1 / (k + 2 : ℝ)) := by positivity
        have hk_lt1 : (1 / (k + 2 : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hseq_mem : seq k ∈ unitCube d := mem_unitCube_iff.mpr fun j ↦ by
          have hy'j0 : r / β ≤ y' j := le_max_left _ _
          have hy'j1 : y' j ≤ 1 - r / β :=
            max_le (by linarith) ((min_le_left _ _).trans (by linarith))
          simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitCubeCenter_apply,
            Set.mem_Icc]
          constructor <;> nlinarith
        have hseq_fr : r / β < Metric.infDist (seq k) (frontier (unitCube d)) := by
          rw [infDist_frontier_unitCube_eq hd hseq_mem,
            Finset.lt_inf'_iff (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)]
          intro j _
          have hy'j0 : r / β ≤ y' j := le_max_left _ _
          have hy'j1 : y' j ≤ 1 - r / β :=
            max_le (by linarith) ((min_le_left _ _).trans (by linarith))
          simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitCubeCenter_apply,
            lt_min_iff]
          constructor <;> nlinarith
        have hobj_le : boundaryPhobicObj β X (unitCube d) (seq k) ≤ r :=
          isMaxOn_iff.mp hxStar _ hseq_mem
        have hmul_gt : r < β * Metric.infDist (seq k) (frontier (unitCube d)) :=
          ((div_lt_iff₀ hβ).mp hseq_fr).trans_eq (mul_comm _ _)
        rw [boundaryPhobicObj_def, min_le_iff] at hobj_le
        exact hobj_le.resolve_right (not_le.mpr hmul_gt)
      exact (isClosed_le (Metric.continuous_infDist_pt X) continuous_const).mem_of_tendsto
        hseq_tendsto (Filter.Eventually.of_forall hseq_le)
    · have hr_half : r = β * (1 / 2) :=
        ((div_eq_iff hβ.ne').mp ht_eq).trans (mul_comm _ _)
      have hxStar_center : xStar = unitCubeCenter d := by
        have hfr_ge : 1 / 2 ≤ Metric.infDist xStar (frontier (unitCube d)) := by
          have hmul : β * (1 / 2) ≤ β * Metric.infDist xStar (frontier (unitCube d)) :=
            hr_half ▸ boundaryPhobicObj_le_mul_infDist_frontier β X (unitCube d) xStar
          exact le_of_mul_le_mul_left hmul hβ
        rw [infDist_frontier_unitCube_eq hd hxStar_mem] at hfr_ge
        ext j
        have hj := (Finset.le_inf'_iff _ _).mp hfr_ge j (Finset.mem_univ j)
        rw [le_min_iff] at hj
        simp only [unitCubeCenter_apply]
        linarith
      have hy'_center : y' = unitCubeCenter d := by
        ext j; dsimp only [y']; rw [ht_eq]
        simp only [unitCubeCenter_apply, max_eq_left_iff]
        linarith [min_le_left (1 - (1 / 2 : ℝ)) (y.ofLp j)]
      rw [hy'_center, ← hxStar_center]
  have htri : Metric.infDist y X ≤ Metric.infDist y' X + dist y y' :=
    Metric.infDist_le_infDist_add_dist
  have hsqrt_le : Real.sqrt (d : ℝ) * (r / β) ≤
      (Real.sqrt (d : ℝ) / β) * Metric.infDist xStar X := by
    calc Real.sqrt (d : ℝ) * (r / β) = (Real.sqrt (d : ℝ) / β) * r := by ring
      _ ≤ (Real.sqrt (d : ℝ) / β) * Metric.infDist xStar X :=
          mul_le_mul_of_nonneg_left hr_inf (by positivity)
  linarith

/-- On the unit hypercube $[0, 1]^d$ ($d \ge 1$), $\beta$-boundary-phobic greedy packing up to
length $N$ ($\beta > 0$) is an instance of $a$-relaxed greedy packing up to $N$ with
$a = (1 + \sqrt{d} / \beta)^{-1}$. -/
theorem isRelaxedGreedyUpTo_of_isBoundaryPhobicUpTo_unitCube {d N : ℕ} (hd : 1 ≤ d) {β : ℝ}
    (hβ : 0 < β) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsBoundaryPhobicUpTo β N (unitCube d) x) :
    IsRelaxedGreedyUpTo (1 / (1 + Real.sqrt (d : ℝ) / β)) N (unitCube d) x := by
  have h' := isBoundaryPhobicUpTo_iff.mp h
  refine isRelaxedGreedyUpTo_iff.mpr ⟨h'.1, fun n hn ↦ ?_⟩
  obtain ⟨hx1_mem, hmax⟩ := h'.2 n hn
  refine ⟨hx1_mem, ?_⟩
  have hden_pos : 0 < 1 + Real.sqrt (d : ℝ) / β := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos, mul_comm]
  rw [fillDistance_le_iff (nonempty_unitCube d) (isCompact_unitCube d).isBounded]
  exact fun y hy ↦ infDist_le_of_boundaryPhobic_unitCube hd hβ hx1_mem hmax hy

/-- On the unit hypercube $[0, 1]^d$ ($d \ge 1$), any $\beta$-boundary-phobic greedy packing
sequence ($\beta > 0$) is an $a$-relaxed greedy packing sequence with
$a = (1 + \sqrt{d} / \beta)^{-1}$. -/
theorem isRelaxedGreedySeq_of_isBoundaryPhobicSeq_unitCube {d : ℕ} (hd : 1 ≤ d) {β : ℝ}
    (hβ : 0 < β) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsBoundaryPhobicSeq β (unitCube d) x) :
    IsRelaxedGreedySeq (1 / (1 + Real.sqrt (d : ℝ) / β)) (unitCube d) x :=
  isRelaxedGreedySeq_iff.mpr ⟨(isBoundaryPhobicSeq_iff.mp h).1, fun n ↦
    (isRelaxedGreedyUpTo_iff.mp
      (isRelaxedGreedyUpTo_of_isBoundaryPhobicUpTo_unitCube hd hβ (h.upTo (n + 2)))).2 n
      (by omega)⟩

/-- Near-optimality, mesh-ratio, uniformity-constant, and quasi-uniformity bounds for
$\beta$-boundary-phobic greedy packing on $[0, 1]^d$ ($d \ge 1$, $\beta > 0$) with constant
$c = 2\,(1 + \sqrt{d} / \beta)$. -/
theorem boundaryPhobicSeq_unitCube_bounds {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (h : IsBoundaryPhobicSeq β (unitCube d) x) :
    let c := 2 * (1 + Real.sqrt (d : ℝ) / β)
    (∀ n ≥ 2,
      Metric.fillDistance (designPrefix x n) (unitCube d) ≤ c * optimalFillDistance n (unitCube d) ∧
        (1 / c) * optimalSeparationRadius n (unitCube d) ≤
          Metric.separationRadius (designPrefix x n) ∧
        Metric.meshRatio (designPrefix x n) (unitCube d) ≤ c) ∧
      uniformityConstant (unitCube d) x ≤ ENNReal.ofReal c ∧
      IsQuasiUniform (unitCube d) x ∧
      IsDesignSeq (unitCube d) x := by
  intro c
  have hrel := isRelaxedGreedySeq_of_isBoundaryPhobicSeq_unitCube hd hβ h
  have hden_pos : 0 < 1 + Real.sqrt (d : ℝ) / β := by positivity
  have ha_pos : 0 < 1 / (1 + Real.sqrt (d : ℝ) / β) := one_div_pos.mpr hden_pos
  have hbdd : Bornology.IsBounded (unitCube d) := (isCompact_unitCube d).isBounded
  have hinf : (unitCube d).Infinite := infinite_unitCube hd
  have h2div : 2 / (1 / (1 + Real.sqrt (d : ℝ) / β)) = c := by
    dsimp only [c]; field_simp
  have hdiv2 : (1 / (1 + Real.sqrt (d : ℝ) / β)) / 2 = 1 / c := by
    dsimp only [c]; field_simp
  refine ⟨fun n hn ↦ ?_, ?_, ?_, hrel.isDesignSeq ha_pos hbdd hinf⟩
  · obtain ⟨hfd, hsr, hmr⟩ := relaxedGreedySeq_bounds hrel ha_pos hbdd hinf hn
    rw [h2div] at hfd hmr
    rw [hdiv2] at hsr
    exact ⟨hfd, hsr, hmr⟩
  · exact (uniformityConstant_relaxedGreedySeq_le hrel ha_pos hbdd hinf).trans_eq
      (congrArg ENNReal.ofReal h2div)
  · exact isQuasiUniform_of_isRelaxedGreedySeq hrel ha_pos hbdd hinf

/-- Existence witness: on $[0, 1]^d$ ($d \ge 1$, $\beta > 0$), $\beta$-boundary-phobic greedy
packing initialized at the center $(1/2, \dots, 1/2)$ produces a quasi-uniform design sequence with
uniformity constant at most $2\,(1 + \sqrt{d} / \beta)$. -/
theorem exists_boundaryPhobicSeq_unitCube {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin d),
      x 0 = unitCubeCenter d ∧
      IsBoundaryPhobicSeq β (unitCube d) x ∧
      IsDesignSeq (unitCube d) x ∧
      IsQuasiUniform (unitCube d) x ∧
      uniformityConstant (unitCube d) x ≤ ENNReal.ofReal (2 * (1 + Real.sqrt (d : ℝ) / β)) := by
  obtain ⟨x, hx0, hx⟩ := exists_isBoundaryPhobicSeq β (isCompact_unitCube d)
    (unitCubeCenter_mem_unitCube d)
  obtain ⟨_, huc, hqu, hds⟩ := boundaryPhobicSeq_unitCube_bounds hd hβ hx
  exact ⟨x, hx0, hx, hds, hqu, huc⟩

end BoundaryPhobicUnitCube

end Papers.arxiv_2112_10401
