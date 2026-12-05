module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantinidis, Aditya
   Ramamoorthy, "Aspis: Robust Detection for Distributed Learning", arXiv:2108.02416 (v1),
   https://arxiv.org/abs/2108.02416. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2108_02416.TaskAssignment

import Mathlib.Data.Multiset.Sort

/-!
# Aspis Agreement Graph, Clique Detection, and Two-Case Robust Aggregation

This module formalizes the Byzantine adversary model, pairwise agreement graph $\mathbf{G}$,
clique-based adversary detection (Algorithm 3), and two-case gradient aggregation (Algorithm 1)
of Aspis (`arXiv:2108.02416v1`, Sections 2 and 4):

1. **Byzantine worker model & pairwise agreements**: Honest workers return exact file gradients
   (`IsHonestConsistent`), while adversarial workers in $A$ return arbitrary vectors in
   `EuclideanSpace ℝ (Fin d)`. Pairwise agreements $\alpha_S^{(u,v)}$ and $\alpha^{(u,v)}$
   define the simple graph `detectionGraph K r report` on `Fin K`, whose edges correspond to
   agreement across all $\binom{K - 2}{r - 2}$ shared files when $2 \le r \le K$.
2. **Clique & degree properties of $\mathbf{G}$**: The honest worker set
   $H = \mathcal{U} \setminus A$ forms a clique of size $K - |A|$, every honest worker has degree
   $\ge K - |A| - 1$ (at most $|A|$ disagreements), the clique number is $\ge K - |A|$, and any
   worker with degree $< K - |A| - 1$ (equivalently $\ge |A| + 1$ disagreements) is adversarial
   and belongs to no maximum clique.
3. **Clique detection & two-case aggregation**: `detectHonestWorkers` selects the unique maximum
   clique when one exists (Case 1, exact recovery on every file intersecting $M \cap H$), and
   otherwise falls back to Case 2: per-file majority voting (`majorityVote`, exact whenever
   $< r' = (r + 1) / 2$ workers in the file distort it) followed by coordinate-wise median
   (`coordMedian`) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2108_02416.IsHonestConsistent`: honest-worker gradient consistency predicate.
- `Papers.arxiv_2108_02416.pairAgreementIndicator`,
  `Papers.arxiv_2108_02416.pairAgreementCount`, `Papers.arxiv_2108_02416.detectionGraph`,
  `Papers.arxiv_2108_02416.detectionGraph_adj_iff`: agreement counts and detection graph.
- `Papers.arxiv_2108_02416.disagreementSet`,
  `Papers.arxiv_2108_02416.degree_add_card_disagreementSet`,
  `Papers.arxiv_2108_02416.le_degree_iff_card_disagreementSet_le`: vertex degrees and
  disagreement sets.
- `Papers.arxiv_2108_02416.honest_isNClique`, `Papers.arxiv_2108_02416.le_degree_of_honest`,
  `Papers.arxiv_2108_02416.le_cliqueNum_of_honest`,
  `Papers.arxiv_2108_02416.mem_adversaries_of_degree_lt`,
  `Papers.arxiv_2108_02416.unique_maxClique_eq_honest_of_card_le`: structural clique and
  degree guarantees.
- `Papers.arxiv_2108_02416.HasUniqueMaxClique`,
  `Papers.arxiv_2108_02416.detectHonestWorkers`,
  `Papers.arxiv_2108_02416.case1FileGradient_eq_true_of_honest_inter`,
  `Papers.arxiv_2108_02416.case1_exact_of_subset_honest`: Case 1 detection and recovery.
- `Papers.arxiv_2108_02416.majorityThreshold`, `Papers.arxiv_2108_02416.IsMajorityGradient`,
  `Papers.arxiv_2108_02416.majorityVote`,
  `Papers.arxiv_2108_02416.majorityVote_eq_true_of_lt`,
  `Papers.arxiv_2108_02416.card_adv_distort_ge_of_majorityVote_ne`,
  `Papers.arxiv_2108_02416.coordMedian`, `Papers.arxiv_2108_02416.aspisSgdStep`: Case 2
  majority vote, coordinate-wise median, and full Aspis SGD step.

## Source correspondence

From `mlsys_2022.tex` (`arXiv:2108.02416v1`):

- Section 2 (`\label{sec:formulation}`, Eq. `\eqref{eq:basic_majority}`, Algorithm
  `\ref{alg:main_algorithm}`): `IsHonestConsistent`, `case1ActiveFiles`, `case1FileGradient`,
  `case1FileGradient_eq_true_of_honest_inter`, `case1_exact_of_subset_honest`,
  `majorityThreshold`, `IsMajorityGradient`, `majorityVote`, `majorityVote_eq_true_of_lt`,
  `coordMedian`, `aspisSgdStep`.
- Remark 1 (disagreeing with $\ge q + 1$ nodes): `degree_lt_iff_lt_card_disagreementSet`,
  `mem_adversaries_of_degree_lt`.
- Section 4 (`\label{sec:detection}`, Eqs. (4)–(5), Algorithm `\ref{alg:detection}`):
  `pairAgreementIndicator`, `pairAgreementCount`, `detectionGraph`, `detectionGraph_adj_iff`,
  `honest_isNClique`, `le_degree_of_honest`, `le_cliqueNum_of_honest`,
  `HasUniqueMaxClique`, `detectHonestWorkers`.
- Section 5: `detoxOptimalDistortion`,
  `detoxWeakDistortion`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2108_02416

/-! ### Byzantine worker reports and pairwise agreement graph (Sections 2 and 4) -/

/-- Honest-worker consistency: every non-adversarial worker `u ∉ A` assigned to file
`S ∈ fileSubsets K r` returns the exact true file gradient `trueGrad S`. -/
def IsHonestConsistent (K r : ℕ) {d : ℕ} (A : Finset (Fin K))
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ S ∈ fileSubsets K r, ∀ u ∈ S, u ∉ A → report S u = trueGrad S

/-- Definitional unfolding of `IsHonestConsistent`. -/
theorem isHonestConsistent_def (K r : ℕ) {d : ℕ} (A : Finset (Fin K))
    (trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    IsHonestConsistent K r A trueGrad report ↔
      ∀ S ∈ fileSubsets K r, ∀ u ∈ S, u ∉ A → report S u = trueGrad S :=
  Iff.rfl

/-- Pairwise agreement indicator `α_S^{(u, v)} ∈ {0, 1}` between workers `u` and `v` on file `S`.
-/
noncomputable def pairAgreementIndicator {K d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) (u v : Fin K) : ℕ := by
  classical
  exact if report S u = report S v then 1 else 0

@[simp]
theorem pairAgreementIndicator_eq_ite {K d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (S : Finset (Fin K)) (u v : Fin K) :
    pairAgreementIndicator report S u v = if report S u = report S v then 1 else 0 := by
  classical
  rw [pairAgreementIndicator]
  congr 1

/-- Symmetry of `pairAgreementIndicator` in the two workers. -/
theorem pairAgreementIndicator_comm {K d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) (u v : Fin K) :
    pairAgreementIndicator report S u v = pairAgreementIndicator report S v u := by
  classical
  simp only [pairAgreementIndicator_eq_ite, eq_comm]

/-- Total agreement count `α^{(u, v)}` across all files jointly processed by `u` and `v`. -/
noncomputable def pairAgreementCount (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (u v : Fin K) : ℕ :=
  ∑ S ∈ commonFiles K r u v, pairAgreementIndicator report S u v

/-- Definitional unfolding of `pairAgreementCount`. -/
theorem pairAgreementCount_def (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (u v : Fin K) :
    pairAgreementCount K r report u v =
      ∑ S ∈ commonFiles K r u v, pairAgreementIndicator report S u v :=
  rfl

/-- Symmetry of `pairAgreementCount` in the two workers. -/
theorem pairAgreementCount_comm (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (u v : Fin K) :
    pairAgreementCount K r report u v = pairAgreementCount K r report v u := by
  rw [pairAgreementCount_def, pairAgreementCount_def, commonFiles_comm]
  refine Finset.sum_congr rfl fun S _ ↦ pairAgreementIndicator_comm report S u v

/-- `pairAgreementCount K r report u v` equals the number of shared files on which `u` and `v`
return the exact same vector. -/
theorem pairAgreementCount_eq_card_filter (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (u v : Fin K) :
    pairAgreementCount K r report u v =
      ((commonFiles K r u v).filter fun S ↦ report S u = report S v).card := by
  rw [pairAgreementCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pairAgreementIndicator_eq_ite]

/-- Undirected agreement graph `G` on the `K` workers: distinct workers `u ≠ v` are adjacent
iff their agreement count `α^{(u, v)}` equals `(K - 2).choose (r - 2)`. -/
def detectionGraph (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    SimpleGraph (Fin K) where
  Adj u v := u ≠ v ∧ pairAgreementCount K r report u v = (K - 2).choose (r - 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pairAgreementCount_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidable adjacency for `detectionGraph`, enabling `degree` and `neighborFinset`
without extra instance arguments. -/
noncomputable instance instDecidableRelAdjDetectionGraph (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    DecidableRel (detectionGraph K r report).Adj :=
  Classical.decRel _

/-- When `2 ≤ r`, two distinct workers are adjacent in `detectionGraph K r report` iff they
return identical gradients on every file they jointly process. -/
@[simp]
theorem detectionGraph_adj_iff {K r d : ℕ} (hr : 2 ≤ r)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) {u v : Fin K} :
    (detectionGraph K r report).Adj u v ↔
      u ≠ v ∧ ∀ S ∈ commonFiles K r u v, report S u = report S v := by
  classical
  change (u ≠ v ∧ pairAgreementCount K r report u v = (K - 2).choose (r - 2)) ↔
    u ≠ v ∧ ∀ S ∈ commonFiles K r u v, report S u = report S v
  refine and_congr_right fun huv ↦ ?_
  rw [pairAgreementCount_eq_card_filter, ← card_commonFiles_of_ne hr huv,
    Finset.card_filter_eq_iff]

/-- Any two distinct honest workers are adjacent in `detectionGraph K r report` when `2 ≤ r`. -/
theorem detectionGraph_adj_of_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {u v : Fin K} (hu : u ∉ A) (hv : v ∉ A) (huv : u ≠ v) :
    (detectionGraph K r report).Adj u v := by
  rw [detectionGraph_adj_iff hr]
  refine ⟨huv, fun S hS ↦ ?_⟩
  rw [mem_commonFiles_iff] at hS
  have hSf : S ∈ fileSubsets K r := mem_fileSubsets_iff.mpr hS.1
  rw [hcons S hSf u hS.2.1 hu, hcons S hSf v hS.2.2 hv]

/-! ### Disagreement sets, vertex degrees, and clique guarantees (Section 4 & Remark 1) -/

/-- Set `D_u` of workers `v ≠ u` that disagree with worker `u` (i.e., are non-adjacent to `u` in
`detectionGraph K r report`). -/
noncomputable def disagreementSet (K r : ℕ) {d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (u : Fin K) : Finset (Fin K) :=
  Finset.univ.filter fun v ↦ v ≠ u ∧ ¬ (detectionGraph K r report).Adj u v

@[simp, grind =]
theorem mem_disagreementSet_iff {K r d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) {u v : Fin K} :
    v ∈ disagreementSet K r report u ↔ v ≠ u ∧ ¬ (detectionGraph K r report).Adj u v := by
  simp [disagreementSet]

/-- Partition of `Finset.univ.erase u` into neighbors and non-neighbors:
`degree u + (disagreementSet K r report u).card = K - 1`. -/
theorem degree_add_card_disagreementSet {K r d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) (u : Fin K) :
    (detectionGraph K r report).degree u + (disagreementSet K r report u).card = K - 1 := by
  let G := detectionGraph K r report
  have hdisj : Disjoint (G.neighborFinset u) (disagreementSet K r report u) := by
    rw [Finset.disjoint_left]
    intro v hvN hvD
    rw [SimpleGraph.mem_neighborFinset] at hvN
    rw [mem_disagreementSet_iff] at hvD
    exact hvD.2 hvN
  have hunion : G.neighborFinset u ∪ disagreementSet K r report u =
      (Finset.univ : Finset (Fin K)).erase u := by
    ext v
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, mem_disagreementSet_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    rcases eq_or_ne v u with rfl | hvu
    · simp [G]
    · simp [G, hvu, em]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard.symm

/-- For `q < K`, a worker has degree at least `K - q - 1` iff its disagreement set has size at
most `q`. -/
theorem le_degree_iff_card_disagreementSet_le {K r d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    {q : ℕ} (hq : q < K) (u : Fin K) :
    K - q - 1 ≤ (detectionGraph K r report).degree u ↔
      (disagreementSet K r report u).card ≤ q := by
  have hsum := degree_add_card_disagreementSet (r := r) report u
  omega

/-- For `q < K`, a worker has degree strictly less than `K - q - 1` iff it disagrees with at
least `q + 1` other workers. -/
theorem degree_lt_iff_lt_card_disagreementSet {K r d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    {q : ℕ} (hq : q < K) (u : Fin K) :
    (detectionGraph K r report).degree u < K - q - 1 ↔
      q + 1 ≤ (disagreementSet K r report u).card := by
  have hsum := degree_add_card_disagreementSet (r := r) report u
  omega

/-- The set of honest workers `H = Finset.univ \ A` forms a `(K - A.card)`-clique in
`detectionGraph K r report` when `2 ≤ r`. -/
theorem honest_isNClique {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) :
    (detectionGraph K r report).IsNClique (K - A.card) (Finset.univ \ A) := by
  refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
  · simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and] at hu hv
    exact detectionGraph_adj_of_honest hr hcons hu hv huv
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]

/-- Every honest worker `u ∉ A` has degree at least `K - A.card - 1` in `detectionGraph` when
`2 ≤ r`. -/
theorem le_degree_of_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) {u : Fin K} (hu : u ∉ A) :
    K - A.card - 1 ≤ (detectionGraph K r report).degree u := by
  have hclq := honest_isNClique hr hcons
  have huH : u ∈ (Finset.univ \ A : Finset (Fin K)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
  have hsub : ((Finset.univ \ A : Finset (Fin K)).erase u) ⊆
      (detectionGraph K r report).neighborFinset u := by
    intro v hv
    rw [Finset.mem_erase, Finset.mem_sdiff] at hv
    rw [SimpleGraph.mem_neighborFinset]
    exact hclq.isClique huH (Finset.mem_sdiff.mpr hv.2) hv.1.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem huH, hclq.card_eq, SimpleGraph.card_neighborFinset_eq_degree]
    at hcard
  exact hcard

/-- Every honest worker `u ∉ A` disagrees with at most `A.card` other workers when `2 ≤ r`. -/
theorem card_disagreementSet_le_of_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) {u : Fin K} (hu : u ∉ A) :
    (disagreementSet K r report u).card ≤ A.card := by
  have hAK : A.card < K := by
    have hlt : (Finset.univ \ A : Finset (Fin K)).card > 0 :=
      Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin] at hlt
    omega
  exact (le_degree_iff_card_disagreementSet_le report hAK u).mp
    (le_degree_of_honest hr hcons hu)

/-- The clique number of `detectionGraph K r report` is at least `K - A.card` when `2 ≤ r`. -/
theorem le_cliqueNum_of_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) :
    K - A.card ≤ (detectionGraph K r report).cliqueNum := by
  have hclq := honest_isNClique hr hcons
  simpa [hclq.card_eq] using hclq.isClique.card_le_cliqueNum

/-- Every maximum clique of `detectionGraph K r report` has cardinality at least `K - A.card` when
`2 ≤ r`. -/
theorem le_card_of_isMaximumClique {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hM : (detectionGraph K r report).IsMaximumClique M) :
    K - A.card ≤ M.card := by
  have hclq := honest_isNClique hr hcons
  simpa [hclq.card_eq] using hM.maximum (Finset.univ \ A) hclq.isClique

/-- Any worker `u` with degree strictly less than `K - A.card - 1` (equivalently, disagreeing
with at least `A.card + 1` other workers) must belong to `A` and cannot belong to any maximum
clique of `detectionGraph K r report` when `2 ≤ r`. -/
theorem mem_adversaries_of_degree_lt {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report) {u : Fin K}
    (hdeg : (detectionGraph K r report).degree u < K - A.card - 1) :
    u ∈ A ∧ ∀ M : Finset (Fin K), (detectionGraph K r report).IsMaximumClique M → u ∉ M := by
  refine ⟨?_, fun M hM huM ↦ ?_⟩
  · by_contra huA
    exact Nat.not_lt_of_ge (le_degree_of_honest hr hcons huA) hdeg
  · have hsub : M.erase u ⊆ (detectionGraph K r report).neighborFinset u := by
      intro v hv
      rw [Finset.mem_erase] at hv
      rw [SimpleGraph.mem_neighborFinset]
      exact hM.isClique huM hv.2 hv.1.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem huM, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hMcard := le_card_of_isMaximumClique hr hcons hM
    omega

/-- If a maximum clique `M` has cardinality at most `K - A.card` (for example, when `M` is the
unique maximum clique of size `K - A.card`), then `M` equals the exact honest worker set
`Finset.univ \ A` when `2 ≤ r`. -/
theorem unique_maxClique_eq_honest_of_card_le {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hM : (detectionGraph K r report).IsMaximumClique M)
    (huniq : ∀ M' : Finset (Fin K), (detectionGraph K r report).IsMaximumClique M' → M' = M)
    (hle : M.card ≤ K - A.card) :
    M = Finset.univ \ A := by
  have hclq := honest_isNClique hr hcons
  have hHmax : (detectionGraph K r report).IsMaximumClique (Finset.univ \ A) :=
    ⟨hclq.isClique, fun t ht ↦ (hM.maximum t ht).trans (hle.trans hclq.card_eq.symm.le)⟩
  exact (huniq (Finset.univ \ A) hHmax).symm

/-! ### Clique-based detection (Algorithm 3) and Case 1 aggregation (Algorithm 1) -/

/-- Predicate asserting that `M` is the unique maximum clique in `G`. -/
def HasUniqueMaxClique {V : Type*} [Finite V] (G : SimpleGraph V) (M : Finset V) : Prop :=
  G.IsMaximumClique M ∧ ∀ M' : Finset V, G.IsMaximumClique M' → M' = M

/-- Definitional unfolding of `HasUniqueMaxClique`. -/
theorem hasUniqueMaxClique_def {V : Type*} [Finite V] (G : SimpleGraph V) (M : Finset V) :
    HasUniqueMaxClique G M ↔
      G.IsMaximumClique M ∧ ∀ M' : Finset V, G.IsMaximumClique M' → M' = M :=
  Iff.rfl

/-- Clique-based honest-worker detector: returns `some M` when `M` is the unique maximum clique
of `G`, and `none` when `G` has multiple maximum cliques. -/
noncomputable def detectHonestWorkers {K : ℕ} (G : SimpleGraph (Fin K)) :
    Option (Finset (Fin K)) := by
  classical
  exact if h : ∃ M : Finset (Fin K), HasUniqueMaxClique G M then some h.choose else none

@[simp]
theorem detectHonestWorkers_eq_some_iff {K : ℕ} {G : SimpleGraph (Fin K)}
    {M : Finset (Fin K)} :
    detectHonestWorkers G = some M ↔ HasUniqueMaxClique G M := by
  classical
  unfold detectHonestWorkers
  split_ifs with h
  · constructor
    · intro hEq
      have hM : h.choose = M := Option.some.inj hEq
      exact hM ▸ h.choose_spec
    · intro hM
      congr 1
      exact (h.choose_spec.2 M hM.1).symm
  · constructor
    · intro hEq
      exact False.elim hEq
    · intro hM
      exact False.elim (h ⟨M, hM⟩)

@[simp]
theorem detectHonestWorkers_eq_none_iff {K : ℕ} {G : SimpleGraph (Fin K)} :
    detectHonestWorkers G = none ↔
      ∃ M₁ M₂ : Finset (Fin K), G.IsMaximumClique M₁ ∧ G.IsMaximumClique M₂ ∧ M₁ ≠ M₂ := by
  classical
  unfold detectHonestWorkers
  split_ifs with h
  · constructor
    · intro hEq
      exact False.elim hEq
    · rintro ⟨M₁, M₂, h1, h2, hne⟩
      obtain ⟨M, -, huniq⟩ := h
      exact absurd ((huniq M₁ h1).trans (huniq M₂ h2).symm) hne
  · constructor
    · intro _
      obtain ⟨M₁, hM₁⟩ := G.maximumClique_exists
      have hnot : ¬ HasUniqueMaxClique G M₁ := fun hU ↦ h ⟨M₁, hU⟩
      rw [hasUniqueMaxClique_def, not_and] at hnot
      have hex := hnot hM₁
      push Not at hex
      obtain ⟨M₂, hM₂, hne⟩ := hex
      exact ⟨M₁, M₂, hM₁, hM₂, hne.symm⟩
    · intro _
      rfl

/-- Files retained in Case 1 (successful detection with detected honest set `M`): all
`r`-subsets intersecting `M`. -/
def case1ActiveFiles (K r : ℕ) (M : Finset (Fin K)) : Finset (Finset (Fin K)) :=
  (fileSubsets K r).filter fun S ↦ (S ∩ M).Nonempty

@[simp, grind =]
theorem mem_case1ActiveFiles_iff {K r : ℕ} {M S : Finset (Fin K)} :
    S ∈ case1ActiveFiles K r M ↔ S.card = r ∧ (S ∩ M).Nonempty := by
  simp [case1ActiveFiles]

/-- Case 1 file gradient selection: chooses a worker in `S ∩ M` and returns its computed gradient.
-/
noncomputable def case1FileGradient {K d : ℕ}
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (S M : Finset (Fin K)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : (S ∩ M).Nonempty then report S h.choose else 0

/-- Whenever `M` is a clique in `detectionGraph K r report` and `S` contains at least one truly
honest worker in `M \ A`, EVERY worker `u ∈ S ∩ M` returns the exact true gradient `trueGrad S`.
-/
theorem case1_worker_eq_true_of_honest_inter {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hM : (detectionGraph K r report).IsClique (M : Set (Fin K)))
    {S : Finset (Fin K)} (hS : S ∈ fileSubsets K r)
    (hSH : (S ∩ (M \ A)).Nonempty) {u : Fin K} (hu : u ∈ S ∩ M) :
    report S u = trueGrad S := by
  obtain ⟨h, hh⟩ := hSH
  rw [Finset.mem_inter, Finset.mem_sdiff] at hh
  rw [Finset.mem_inter] at hu
  have hh_true : report S h = trueGrad S := hcons S hS h hh.1 hh.2.2
  rcases eq_or_ne u h with rfl | huh
  · exact hh_true
  · have hadj : (detectionGraph K r report).Adj u h := hM hu.2 hh.2.1 huh
    rw [detectionGraph_adj_iff hr] at hadj
    have hcomm : S ∈ commonFiles K r u h :=
      mem_commonFiles_iff.mpr ⟨(mem_fileSubsets_iff.mp hS), hu.1, hh.1⟩
    exact (hadj.2 S hcomm).trans hh_true

/-- Under the hypotheses of `case1_worker_eq_true_of_honest_inter`, `case1FileGradient` equals
`trueGrad S` regardless of which worker in `S ∩ M` is selected. -/
theorem case1FileGradient_eq_true_of_honest_inter {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hM : (detectionGraph K r report).IsClique (M : Set (Fin K)))
    {S : Finset (Fin K)} (hS : S ∈ fileSubsets K r)
    (hSH : (S ∩ (M \ A)).Nonempty) :
    case1FileGradient report S M = trueGrad S := by
  classical
  unfold case1FileGradient
  split_ifs with hne
  · exact case1_worker_eq_true_of_honest_inter hr hcons hM hS hSH hne.choose_spec
  · obtain ⟨h, hh⟩ := hSH
    rw [Finset.mem_inter, Finset.mem_sdiff] at hh
    exact False.elim (hne ⟨h, Finset.mem_inter.mpr ⟨hh.1, hh.2.1⟩⟩)

/-- When `M ⊆ Finset.univ \ A` (no false negatives), every file in `case1ActiveFiles K r M`
is recovered without error and the omitted files are precisely those contained in
`Finset.univ \ M`. -/
theorem case1_exact_of_subset_honest {K r d : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {M : Finset (Fin K)} (hM : (detectionGraph K r report).IsClique (M : Set (Fin K)))
    (hMA : M ⊆ Finset.univ \ A) :
    (∀ S ∈ case1ActiveFiles K r M, case1FileGradient report S M = trueGrad S) ∧
      (fileSubsets K r \ case1ActiveFiles K r M =
        (fileSubsets K r).filter (· ⊆ Finset.univ \ M)) := by
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · rw [mem_case1ActiveFiles_iff] at hS
    obtain ⟨u, hu⟩ := hS.2
    rw [Finset.mem_inter] at hu
    have huA : u ∉ A := (Finset.mem_sdiff.mp (hMA hu.2)).2
    have hSH : (S ∩ (M \ A)).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_sdiff.mpr ⟨hu.2, huA⟩⟩⟩
    exact case1FileGradient_eq_true_of_honest_inter hr hcons hM
      (mem_fileSubsets_iff.mpr hS.1) hSH
  · ext S
    simp only [Finset.mem_sdiff, mem_fileSubsets_iff, mem_case1ActiveFiles_iff,
      Finset.mem_filter, not_and, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨hSr, hinter⟩
      refine ⟨hSr, fun u hu ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huM ↦ ?_⟩⟩
      have huI : u ∈ S ∩ M := Finset.mem_inter.mpr ⟨hu, huM⟩
      rw [hinter hSr] at huI
      exact Finset.notMem_empty u huI
    · rintro ⟨hSr, hsub⟩
      refine ⟨hSr, fun _ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_⟩
      rw [Finset.mem_inter] at hu
      exact (Finset.mem_sdiff.mp (hsub hu.1)).2 hu.2

/-! ### Case 2 aggregation: majority voting and coordinate-wise median (Section 2, Algorithm 1) -/

/-- Majority threshold `r' = (r + 1) / 2` for odd redundancy `r`. -/
def majorityThreshold (r : ℕ) : ℕ := (r + 1) / 2

/-- Definitional unfolding of `majorityThreshold`. -/
theorem majorityThreshold_def (r : ℕ) : majorityThreshold r = (r + 1) / 2 :=
  rfl

@[simp]
theorem majorityThreshold_le_iff_div_two_lt {r c : ℕ} (hr : Odd r) :
    majorityThreshold r ≤ c ↔ r / 2 < c := by
  obtain ⟨m, rfl⟩ := hr
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [majorityThreshold_def, h1, h2]
  omega

/-- Predicate asserting that vector `g` receives at least `majorityThreshold r` votes among the
workers in `S`. -/
noncomputable def IsMajorityGradient {K d : ℕ} (r : ℕ)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) (g : EuclideanSpace ℝ (Fin d)) : Prop := by
  classical
  exact majorityThreshold r ≤ (S.filter fun u ↦ report S u = g).card

theorem isMajorityGradient_iff {K d : ℕ} (r : ℕ)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (S : Finset (Fin K)) (g : EuclideanSpace ℝ (Fin d)) :
    IsMajorityGradient r report S g ↔
      majorityThreshold r ≤ (S.filter fun u ↦ report S u = g).card := by
  classical
  rw [IsMajorityGradient]
  convert Iff.rfl

/-- For odd redundancy `r` and an `r`-worker file `S`, at most one vector can win majority vote.
-/
theorem majorityGradient_unique {K r d : ℕ} (hr : Odd r)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin K)} (hS : S.card = r) {g₁ g₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : IsMajorityGradient r report S g₁) (h2 : IsMajorityGradient r report S g₂) :
    g₁ = g₂ := by
  classical
  rw [isMajorityGradient_iff] at h1 h2
  by_contra hne
  let S₁ := S.filter fun u ↦ report S u = g₁
  let S₂ := S.filter fun u ↦ report S u = g₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2
    exact hne (hu1.2.symm.trans hu2.2)
  have hsub : S₁ ∪ S₂ ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : S₁.card + S₂.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hc1 : r / 2 < S₁.card := (majorityThreshold_le_iff_div_two_lt hr).mp h1
  have hc2 : r / 2 < S₂.card := (majorityThreshold_le_iff_div_two_lt hr).mp h2
  obtain ⟨m, rfl⟩ := hr
  omega

/-- Majority-vote gradient on file `S`: returns a vector receiving at least
`majorityThreshold r` votes among workers in `S`, or `0` if none exists. -/
noncomputable def majorityVote {K d : ℕ} (r : ℕ)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin K)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ g, IsMajorityGradient r report S g then h.choose else 0

/-- Whenever `g` achieves `IsMajorityGradient r report S g` (for `Odd r` and `S.card = r`),
`majorityVote r report S` equals `g`. -/
theorem majorityVote_eq_of_isMajority {K r d : ℕ} (hr : Odd r)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin K)} (hS : S.card = r) {g : EuclideanSpace ℝ (Fin d)}
    (hg : IsMajorityGradient r report S g) :
    majorityVote r report S = g := by
  classical
  unfold majorityVote
  split_ifs with h
  · exact majorityGradient_unique hr report hS h.choose_spec hg
  · exact False.elim (h ⟨g, hg⟩)

/-- If strictly fewer than `r' = (r + 1) / 2` workers in file `S` are adversarial, the true
gradient `trueGrad S` wins the majority vote. -/
theorem majorityVote_eq_true_of_lt {K r d : ℕ} (hr : Odd r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {S : Finset (Fin K)} (hS : S ∈ fileSubsets K r)
    (hlt : (S ∩ A).card < majorityThreshold r) :
    majorityVote r report S = trueGrad S := by
  classical
  apply majorityVote_eq_of_isMajority hr report (mem_fileSubsets_iff.mp hS)
  rw [isMajorityGradient_iff]
  have hsub : S \ A ⊆ S.filter fun u ↦ report S u = trueGrad S := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    exact Finset.mem_filter.mpr ⟨hu.1, hcons S hS u hu.1 hu.2⟩
  have hcard : (S \ A).card ≤ (S.filter fun u ↦ report S u = trueGrad S).card :=
    Finset.card_le_card hsub
  have hsdiff : (S \ A).card = S.card - (S ∩ A).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  have hSr : S.card = r := mem_fileSubsets_iff.mp hS
  obtain ⟨m, rfl⟩ := hr
  rw [majorityThreshold_def] at hlt ⊢
  omega

/-- Contrapositive key lemma for Case 2: if `majorityVote r report S ≠ trueGrad S`, then at least
`majorityThreshold r` adversarial workers in `S` returned distorted gradients `≠ trueGrad S`. -/
theorem card_adv_distort_ge_of_majorityVote_ne {K r d : ℕ} (hr : Odd r)
    {A : Finset (Fin K)} {trueGrad : Finset (Fin K) → EuclideanSpace ℝ (Fin d)}
    {report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)}
    (hcons : IsHonestConsistent K r A trueGrad report)
    {S : Finset (Fin K)} (hS : S ∈ fileSubsets K r)
    (hne : majorityVote r report S ≠ trueGrad S) :
    majorityThreshold r ≤
      (S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S).card := by
  by_contra! hlt
  classical
  apply hne
  apply majorityVote_eq_of_isMajority hr report (mem_fileSubsets_iff.mp hS)
  rw [isMajorityGradient_iff]
  let B := S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S
  have hBeq : B.card = (S.filter fun u ↦ u ∈ A ∧ report S u ≠ trueGrad S).card := by
    congr 1
  have hsub : S \ B ⊆ S.filter fun u ↦ report S u = trueGrad S := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_filter] at hu
    refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
    by_cases huA : u ∈ A
    · exact not_ne_iff.mp fun hne_rep ↦ hu.2 ⟨hu.1, huA, hne_rep⟩
    · exact hcons S hS u hu.1 huA
  have hcard : (S \ B).card ≤ (S.filter fun u ↦ report S u = trueGrad S).card :=
    Finset.card_le_card hsub
  have hBs : B ⊆ S := Finset.filter_subset _ _
  have hsdiff : (S \ B).card = S.card - B.card := Finset.card_sdiff_of_subset hBs
  have hSr : S.card = r := mem_fileSubsets_iff.mp hS
  obtain ⟨m, rfl⟩ := hr
  rw [majorityThreshold_def] at hlt ⊢
  omega

/-- Coordinate-wise median of a finite collection of vectors `{m S : S ∈ files}` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordMedian {K d : ℕ} (files : Finset (Finset (Fin K)))
    (m : Finset (Fin K) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    ((files.val.map fun S ↦ m S i).sort (· ≤ ·)).getD (files.card / 2) 0

/-- If every file `S ∈ files` (with `files.Nonempty`) has the same gradient `v`, then
`coordMedian files m = v`. -/
theorem coordMedian_eq_const {K d : ℕ} {files : Finset (Finset (Fin K))}
    (hfiles : files.Nonempty) (m : Finset (Fin K) → EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hm : ∀ S ∈ files, m S = v) :
    coordMedian files m = v := by
  ext i
  rw [coordMedian]
  change ((files.val.map fun S ↦ m S i).sort (· ≤ ·)).getD (files.card / 2) 0 = v i
  set l := (files.val.map fun S ↦ m S i).sort (· ≤ ·)
  have hlen : l.length = files.card := by
    simp [l]
  have hlt : files.card / 2 < l.length := by
    rw [hlen]
    exact Nat.div_lt_self hfiles.card_pos (by omega)
  simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hmem : l[files.card / 2] ∈ l := List.getElem_mem hlt
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨S, hS, hSi⟩ := hmem
  rw [← hSi, hm S hS]

/-- Aspis robust distributed SGD update step combining unique-maximum-clique file averaging
(`some M`) with per-file majority voting followed by coordinate-wise median (`none`). -/
noncomputable def aspisSgdStep {K r d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (report : Finset (Fin K) → Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  match detectHonestWorkers (detectionGraph K r report) with
  | some M =>
    let active := case1ActiveFiles K r M
    w - (η / (active.card : ℝ)) • ∑ S ∈ active, case1FileGradient report S M
  | none =>
    w - η • coordMedian (fileSubsets K r) (majorityVote r report)

/-! ### DETOX baseline distortion formulas (Section 5) -/

/-- Worst-case number of distorted files in DETOX under optimal adversary placement:
`c^{(q), DETOX} = ⌊q / r'⌋` where `r' = (r + 1) / 2`. -/
def detoxOptimalDistortion (q r : ℕ) : ℕ :=
  q / majorityThreshold r

/-- Benign (weak) attack number of distorted files in DETOX when `K` workers are partitioned
into `K / r` groups of size `r`: `max(0, q - (K / r) * (r' - 1))`. -/
def detoxWeakDistortion (K q r : ℕ) : ℕ :=
  q - (K / r) * (majorityThreshold r - 1)

@[simp]
theorem detoxOptimalDistortion_def (q r : ℕ) :
    detoxOptimalDistortion q r = q / ((r + 1) / 2) :=
  rfl

@[simp]
theorem detoxWeakDistortion_def (K q r : ℕ) :
    detoxWeakDistortion K q r = q - (K / r) * ((r + 1) / 2 - 1) :=
  rfl

end Papers.arxiv_2108_02416
