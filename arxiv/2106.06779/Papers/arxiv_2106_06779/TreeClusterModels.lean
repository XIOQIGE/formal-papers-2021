module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.RecursiveTree
public import PaperLib.Probability.Exchangeability.ChineseRestaurant
public import Papers.arxiv_2106_06779.GammaDirichlet
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Moments
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import all PaperLib.Probability.Exchangeability.ChineseRestaurant
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Rooted Tree Clusters and Gamma–Dirichlet Attachment Models

This module formalizes Sections 1 and 5 (`sec:intro` and `sec:probmodel`) together with the
illustrative 18-vertex, 6-frame tree (`fig:treegraph`, `fig:treecells`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`), proved under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Section 1 (Rooted clusters, leaves vs. deep vertices, and attachment rules)**:
  `Papers.arxiv_2106_06779.vertexInDegree`, `isDeepVertex`, `isLeafVertex`,
  `vertexCluster`, `isLeafCluster`, `isDeepCluster`, `isHybridCluster`, `clusterLeaves`,
  `leafBearingClusters`, `twoStageLeafProb`, `twoStageLeafPMF`, `freeAttachmentWeight`,
  `freeAttachmentProb`.
- **Figures (`fig:treegraph`, `fig:treecells`)**:
  `Papers.arxiv_2106_06779.figTreeSeq`, `figTreePrefix`, `isTree_figTreeGraph`,
  `figTree_frame1`, `figTree_frame2`, `figTree_frame3`, `figTree_frame4`, `figTree_frame6`.
- **Section 5 (Gamma–Dirichlet cluster weights, PA, fitness, affine PA, forest, CRP)**:
  `Papers.arxiv_2106_06779.hasLaw_clusterMass_gammaMeasure`,
  `hasLaw_normalizedClusterWeights_dirichlet`,
  `integral_eval_dirichletMeasure_cluster`, `preferentialAttachmentKernel_eq_clusterMean`,
  `hasLaw_normalizedClusterWeights_fitness_dirichlet`, `integral_eval_dirichletMeasure_fitness`,
  `hasLaw_normalizedAffineClusterWeights_dirichlet`, `integral_eval_dirichletMeasure_affine`,
  `forestAttachProb`, `forestCreateProb`, `randomForestPMF`,
  `crpTableWeights_zero_occupied`, `crpTableWeights_zero_next`,
  `crpTableWeights_zero_eq_dirichletMean`.

## Source correspondence

- `Cluster_Final.tex:222-315` (`sec:intro`, Rules 1–5): `vertexInDegree`, `isDeepVertex`,
  `isLeafVertex`, `vertexCluster`, `twoStageLeafProb`, `twoStageLeafPMF`,
  `sum_twoStageLeafProb_eq_one`.
- `Cluster_Final.tex:258-265`, `328-338`, `Figure_tree_6frames.tex`, `Figure_tree_cells.tex`
  (`fig:treegraph`, `fig:treecells`): `isLeafCluster`, `isDeepCluster`, `isHybridCluster`,
  `cluster_type_trichotomy`, `figTreeSeq`, `isTree_figTreeGraph`, `figTree_frame1`,
  `figTree_frame2`, `figTree_frame3`, `figTree_frame4`, `figTree_frame6`.
- `Cluster_Final.tex:357-409` (Leaf vs. Free attachment): `freeAttachmentWeight`,
  `freeAttachmentProb`, `freeAttachmentProb_pos`, `freeAttachmentProb_leaf`.
- `Cluster_Final.tex:1024-1050` (`sec:probmodel`): `hasLaw_clusterMass_gammaMeasure`,
  `hasLaw_normalizedWeights_dirichlet`, `hasLaw_normalizedClusterWeights_dirichlet`
  (building on `supportPosDensity_gammaPDFReal` and
  `normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure` in `GammaDirichlet`).
- `Cluster_Final.tex:1055-1068` (`sec:prefattach`, `eq:prefattach`):
  `integral_eval_dirichletMeasure_cluster`, `integral_eval_dirichletMeasure_cluster_eta_invariant`,
  `preferentialAttachmentKernel_eq_clusterMean`.
- `Cluster_Final.tex:1070-1082` (`eq:preffitness`, Bianconi–Barabási fitness):
  `hasLaw_clusterMass_fitness_gammaMeasure`, `hasLaw_normalizedClusterWeights_fitness_dirichlet`,
  `integral_eval_dirichletMeasure_fitness`.
- `Cluster_Final.tex:1083-1099` (`eq:prefattach2`, Affine preferential attachment):
  `gammaMeasure_cluster_conv_baseline`, `hasLaw_normalizedAffineClusterWeights_dirichlet`,
  `integral_eval_dirichletMeasure_affine`.
- `Cluster_Final.tex:1101-1128` (`eq:forest`, Random forest): `forestDenom`, `forestDenom_eq`,
  `forestAttachProb`, `forestCreateSlotProb`, `forestCreateProb`,
  `forestAttachProb_add_forestCreateSlotProb`, `sum_forestAttachProb_add_forestCreateProb_eq_one`,
  `randomForestPMF`.
- `Cluster_Final.tex:1131-1139` (Chinese Restaurant metaphor):
  `isPitmanYorParams_zero_of_pos`, `isExchangeablePartition_chineseRestaurantMeasure_zero`,
  `crpTableWeights_zero_occupied`, `crpTableWeights_zero_next`,
  `crpTableWeights_zero_eq_dirichletMean`.

## Formalization Notes

None for Sections 1 and 5.
-/

public section

namespace Papers.arxiv_2106_06779

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Rooted tree vertices, clusters, and attachment rules -/

section RootedTreeClusters

/-- Incoming attachment count (in-degree) of vertex `v` at step `n` for parent prefix `p`. -/
def vertexInDegree {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) : ℕ :=
  recursivePrefixOutDegree p n v.1

/-- Definitional unfolding of `vertexInDegree`. -/
theorem vertexInDegree_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v : Fin (n + 1)) :
    vertexInDegree p n v = recursivePrefixOutDegree p n v.1 := by rfl

/-- Bridge from `vertexInDegree` on a finite prefix of `π : RecursiveParentSeq` to
`recursiveOutDegree`. -/
theorem vertexInDegree_seqPrefix (π : RecursiveParentSeq) {N n : ℕ} (hn : n ≤ N)
    (v : Fin (n + 1)) :
    vertexInDegree (fun k : Fin N ↦ π k.1) n v = recursiveOutDegree π n v.1 := by
  rw [vertexInDegree_def, recursiveOutDegree_eq_recursivePrefixOutDegree π hn v.1]

/-- The in-degrees over all vertices `{0, ..., n}` sum to `n` when `n ≤ N`. -/
theorem sum_vertexInDegree {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) {n : ℕ} (hn : n ≤ N) :
    ∑ v : Fin (n + 1), vertexInDegree p n v = n := by
  simp_rw [vertexInDegree_def]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ recursivePrefixOutDegree p n j) (n + 1)]
  exact sum_recursivePrefixOutDegree_range_succ p hn

/-- A vertex `v` is deep at step `n` when it has at least one incoming attachment. -/
def isDeepVertex {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) : Prop :=
  0 < vertexInDegree p n v

/-- Definitional unfolding of `isDeepVertex`. -/
theorem isDeepVertex_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    isDeepVertex p n v = (0 < vertexInDegree p n v) := by rfl

/-- Characterization of `isDeepVertex`. -/
@[simp, grind =]
theorem isDeepVertex_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    isDeepVertex p n v ↔ 0 < vertexInDegree p n v := by rfl

/-- A vertex `v` is a leaf (shallow vertex) at step `n` when it has no incoming attachments. -/
def isLeafVertex {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) : Prop :=
  vertexInDegree p n v = 0

/-- Definitional unfolding of `isLeafVertex`. -/
theorem isLeafVertex_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    isLeafVertex p n v = (vertexInDegree p n v = 0) := by rfl

/-- Characterization of `isLeafVertex`. -/
@[simp, grind =]
theorem isLeafVertex_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    isLeafVertex p n v ↔ vertexInDegree p n v = 0 := by rfl

/-- Every vertex is either a leaf or a deep vertex (`isLeafVertex ↔ ¬ isDeepVertex`). -/
theorem isLeafVertex_iff_not_isDeepVertex {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v : Fin (n + 1)) : isLeafVertex p n v ↔ ¬ isDeepVertex p n v := by
  rw [isLeafVertex_iff, isDeepVertex_iff, Nat.pos_iff_ne_zero, not_not]

/-- At `n = 0`, the root `0` is a leaf. -/
theorem isLeafVertex_zero_zero {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) :
    isLeafVertex p 0 0 := by
  rw [isLeafVertex_iff, vertexInDegree_def, recursivePrefixOutDegree_zero]

/-- The most recently attached vertex `Fin.last n` is always a leaf at step `n`. -/
theorem isLeafVertex_last {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) :
    isLeafVertex p n (Fin.last n) := by
  rw [isLeafVertex_iff, vertexInDegree_def, recursivePrefixOutDegree_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro k _ h
  have hk := (p k).isLt
  simp only [Fin.val_last] at h
  omega

/-- Once at least one attachment has occurred (`1 ≤ n ≤ N`), the root `0` is deep. -/
theorem isDeepVertex_zero_of_pos {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) : isDeepVertex p n 0 := by
  rw [isDeepVertex_iff, vertexInDegree_def, recursivePrefixOutDegree_def, Finset.card_pos]
  let k0 : Fin N := ⟨0, by omega⟩
  refine ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · simpa [k0] using Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  · have h0 : (p k0).1 < 0 + 1 := (p k0).isLt
    simp only [Fin.val_zero]
    omega

/-- The cluster `C_v` of vertices directly attaching to `v` at step `n`. -/
def vertexCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun w ↦
    if h : 0 < w.1 ∧ w.1 - 1 < N then (p ⟨w.1 - 1, h.2⟩ : ℕ) = v.1 else False

/-- Definitional unfolding of `vertexCluster`. -/
theorem vertexCluster_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    vertexCluster p n v = Finset.univ.filter (fun w ↦
      if h : 0 < w.1 ∧ w.1 - 1 < N then (p ⟨w.1 - 1, h.2⟩ : ℕ) = v.1 else False) := by rfl

/-- Membership characterization for `vertexCluster`. -/
theorem mem_vertexCluster_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v w : Fin (n + 1)) :
    w ∈ vertexCluster p n v ↔
      ∃ h : 0 < w.1 ∧ w.1 - 1 < N, (p ⟨w.1 - 1, h.2⟩ : ℕ) = v.1 := by
  rw [vertexCluster_def, Finset.mem_filter, and_iff_right (Finset.mem_univ w)]
  by_cases h : 0 < w.1 ∧ w.1 - 1 < N
  · simp [h]
  · simp

/-- Simplified membership characterization for `vertexCluster` when `n ≤ N`. -/
theorem mem_vertexCluster_iff_of_le {N n : ℕ} (hn : n ≤ N) (p : ∀ k : Fin N, Fin (k.1 + 1))
    (v w : Fin (n + 1)) :
    w ∈ vertexCluster p n v ↔ ∃ hw : w ≠ 0, (p ⟨w.1 - 1, by omega⟩ : ℕ) = v.1 := by
  rw [mem_vertexCluster_iff]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨fun hw0 ↦ by simp [hw0] at h, hp⟩
  · rintro ⟨hw, hp⟩
    have hw0 : 0 < w.1 := Nat.pos_of_ne_zero (fun h0 ↦ hw (Fin.ext h0))
    exact ⟨⟨hw0, by omega⟩, hp⟩

/-- The root `0` belongs to no cluster `vertexCluster p n v`. -/
theorem zero_notMem_vertexCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v : Fin (n + 1)) : (0 : Fin (n + 1)) ∉ vertexCluster p n v := by
  rw [mem_vertexCluster_iff]
  rintro ⟨h, _⟩
  have h0 : 0 < (0 : Fin (n + 1)).1 := h.1
  simp at h0

/-- Distinct parent vertices `v₁ ≠ v₂` have disjoint clusters. -/
theorem disjoint_vertexCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    {v₁ v₂ : Fin (n + 1)} (hne : v₁ ≠ v₂) :
    Disjoint (vertexCluster p n v₁) (vertexCluster p n v₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_vertexCluster_iff] at hw₁ hw₂
  obtain ⟨_, hp₁⟩ := hw₁
  obtain ⟨_, hp₂⟩ := hw₂
  exact hne (Fin.ext (hp₁.symm.trans hp₂))

/-- When `n ≤ N`, the clusters `{vertexCluster p n v | v : Fin (n + 1)}` partition all non-root
vertices `Finset.univ.erase 0`. -/
theorem biUnion_vertexCluster_eq_erase_zero {N n : ℕ} (hn : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) :
    Finset.univ.biUnion (vertexCluster p n) = Finset.univ.erase 0 := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
    and_true]
  constructor
  · rintro ⟨v, hv⟩ h0
    subst h0
    exact zero_notMem_vertexCluster p n v hv
  · intro hw0
    have hwpos : 0 < w.1 := Nat.pos_of_ne_zero (fun h0 ↦ hw0 (Fin.ext h0))
    have hwlt : w.1 < n + 1 := w.isLt
    let k : Fin N := ⟨w.1 - 1, by omega⟩
    have hk : (p k).1 < (w.1 - 1) + 1 := (p k).isLt
    have hklt : (p k).1 < n + 1 := by omega
    let v : Fin (n + 1) := ⟨(p k).1, hklt⟩
    exact ⟨v, (mem_vertexCluster_iff_of_le hn p v w).mpr ⟨hw0, rfl⟩⟩

/-- When `n ≤ N`, every non-root vertex belongs to a unique parent cluster. -/
theorem existsUnique_mem_vertexCluster_of_ne_zero {N n : ℕ} (hn : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) {w : Fin (n + 1)} (hw : w ≠ 0) :
    ∃! v : Fin (n + 1), w ∈ vertexCluster p n v := by
  have hmem : w ∈ Finset.univ.biUnion (vertexCluster p n) := by
    rw [biUnion_vertexCluster_eq_erase_zero hn p]
    exact Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨v, hv, fun v' hv' ↦ ?_⟩
  by_contra hne
  exact (Finset.disjoint_left.mp (disjoint_vertexCluster p n (Ne.symm hne)) hv hv')

/-- When `n ≤ N`, the cardinality of `vertexCluster p n v` equals `vertexInDegree p n v`. -/
theorem card_vertexCluster_eq_vertexInDegree {N n : ℕ} (hn : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) (v : Fin (n + 1)) :
    (vertexCluster p n v).card = vertexInDegree p n v := by
  rw [vertexCluster_def, vertexInDegree_def, recursivePrefixOutDegree_def]
  refine Finset.card_bij
    (fun w hw ↦ ⟨w.1 - 1, by
      have hw0 : 0 < w.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        split_ifs at hw with h
        exact h.1
      omega⟩)
    ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    split_ifs at hw with h
    exact ⟨by omega, hw⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    split_ifs at hw₁ with h₁
    split_ifs at hw₂ with h₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact hk.2
    · exact absurd ⟨Nat.succ_pos _, by simp [k.isLt]⟩ h

/-- The cardinalities of all clusters `vertexCluster p n v` sum to `n` when `n ≤ N`. -/
theorem sum_card_vertexCluster {N n : ℕ} (hn : n ≤ N) (p : ∀ k : Fin N, Fin (k.1 + 1)) :
    ∑ v : Fin (n + 1), (vertexCluster p n v).card = n := by
  simp_rw [card_vertexCluster_eq_vertexInDegree hn p]
  exact sum_vertexInDegree p hn

/-- A vertex `v` is a leaf iff its cluster `vertexCluster p n v` is empty (`n ≤ N`). -/
theorem vertexCluster_eq_empty_iff_isLeafVertex {N n : ℕ} (hn : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) (v : Fin (n + 1)) :
    vertexCluster p n v = ∅ ↔ isLeafVertex p n v := by
  rw [← Finset.card_eq_zero, card_vertexCluster_eq_vertexInDegree hn p, isLeafVertex_iff]

/-- A nonempty cluster is a leaf cluster when every vertex in it is a leaf. -/
def isLeafCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) : Prop :=
  C.Nonempty ∧ ∀ w ∈ C, isLeafVertex p n w

/-- Definitional unfolding of `isLeafCluster`. -/
theorem isLeafCluster_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isLeafCluster p n C = (C.Nonempty ∧ ∀ w ∈ C, isLeafVertex p n w) := by rfl

/-- Characterization of `isLeafCluster`. -/
@[simp, grind =]
theorem isLeafCluster_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isLeafCluster p n C ↔ C.Nonempty ∧ ∀ w ∈ C, isLeafVertex p n w := by rfl

/-- A nonempty cluster is a deep cluster when every vertex in it is deep. -/
def isDeepCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) : Prop :=
  C.Nonempty ∧ ∀ w ∈ C, isDeepVertex p n w

/-- Definitional unfolding of `isDeepCluster`. -/
theorem isDeepCluster_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isDeepCluster p n C = (C.Nonempty ∧ ∀ w ∈ C, isDeepVertex p n w) := by rfl

/-- Characterization of `isDeepCluster`. -/
@[simp, grind =]
theorem isDeepCluster_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isDeepCluster p n C ↔ C.Nonempty ∧ ∀ w ∈ C, isDeepVertex p n w := by rfl

/-- A cluster is hybrid when it contains both a leaf and a deep vertex. -/
def isHybridCluster {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) : Prop :=
  (∃ l ∈ C, isLeafVertex p n l) ∧ (∃ d ∈ C, isDeepVertex p n d)

/-- Definitional unfolding of `isHybridCluster`. -/
theorem isHybridCluster_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isHybridCluster p n C =
      ((∃ l ∈ C, isLeafVertex p n l) ∧ (∃ d ∈ C, isDeepVertex p n d)) := by rfl

/-- Characterization of `isHybridCluster`. -/
@[simp, grind =]
theorem isHybridCluster_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (C : Finset (Fin (n + 1))) :
    isHybridCluster p n C ↔
      (∃ l ∈ C, isLeafVertex p n l) ∧ (∃ d ∈ C, isDeepVertex p n d) := by rfl

/-- Every nonempty cluster is a leaf cluster, a deep cluster, or a hybrid cluster. -/
theorem cluster_type_trichotomy {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    {C : Finset (Fin (n + 1))} (hC : C.Nonempty) :
    isLeafCluster p n C ∨ isDeepCluster p n C ∨ isHybridCluster p n C := by
  by_cases hl : ∃ l ∈ C, isLeafVertex p n l
  · by_cases hd : ∃ d ∈ C, isDeepVertex p n d
    · exact Or.inr (Or.inr ⟨hl, hd⟩)
    · refine Or.inl ⟨hC, fun w hw ↦ ?_⟩
      exact (isLeafVertex_iff_not_isDeepVertex p n w).mpr fun hdeep ↦ hd ⟨w, hw, hdeep⟩
  · refine Or.inr (Or.inl ⟨hC, fun w hw ↦ ?_⟩)
    by_contra hnot
    exact hl ⟨w, hw, (isLeafVertex_iff_not_isDeepVertex p n w).mpr hnot⟩

/-- Leaf clusters and deep clusters are mutually exclusive. -/
theorem not_isDeepCluster_of_isLeafCluster {N : ℕ} {p : ∀ k : Fin N, Fin (k.1 + 1)} {n : ℕ}
    {C : Finset (Fin (n + 1))} (hL : isLeafCluster p n C) : ¬ isDeepCluster p n C := by
  intro hD
  obtain ⟨w, hw⟩ := hL.1
  exact (isLeafVertex_iff_not_isDeepVertex p n w).mp (hL.2 w hw) (hD.2 w hw)

/-- Leaf clusters and hybrid clusters are mutually exclusive. -/
theorem not_isHybridCluster_of_isLeafCluster {N : ℕ} {p : ∀ k : Fin N, Fin (k.1 + 1)} {n : ℕ}
    {C : Finset (Fin (n + 1))} (hL : isLeafCluster p n C) : ¬ isHybridCluster p n C := by
  rintro ⟨_, ⟨d, hd, hdeep⟩⟩
  exact (isLeafVertex_iff_not_isDeepVertex p n d).mp (hL.2 d hd) hdeep

/-- Deep clusters and hybrid clusters are mutually exclusive. -/
theorem not_isHybridCluster_of_isDeepCluster {N : ℕ} {p : ∀ k : Fin N, Fin (k.1 + 1)} {n : ℕ}
    {C : Finset (Fin (n + 1))} (hD : isDeepCluster p n C) : ¬ isHybridCluster p n C := by
  rintro ⟨⟨l, hl, hleaf⟩, _⟩
  exact (isLeafVertex_iff_not_isDeepVertex p n l).mp hleaf (hD.2 l hl)

/-- The leaves belonging to cluster `vertexCluster p n v`. -/
def clusterLeaves {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  (vertexCluster p n v).filter fun w ↦ vertexInDegree p n w = 0

/-- Definitional unfolding of `clusterLeaves`. -/
theorem clusterLeaves_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) (v : Fin (n + 1)) :
    clusterLeaves p n v =
      (vertexCluster p n v).filter (fun w ↦ vertexInDegree p n w = 0) := by rfl

/-- Membership characterization for `clusterLeaves`. -/
@[simp, grind =]
theorem mem_clusterLeaves_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v w : Fin (n + 1)) :
    w ∈ clusterLeaves p n v ↔ w ∈ vertexCluster p n v ∧ isLeafVertex p n w := by
  simp [clusterLeaves_def, isLeafVertex_iff]

/-- Set of parent vertices `v` whose cluster contains at least one leaf (`leaf` or `hybrid`). -/
def leafBearingClusters {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v ↦ (clusterLeaves p n v).Nonempty

/-- Definitional unfolding of `leafBearingClusters`. -/
theorem leafBearingClusters_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) :
    leafBearingClusters p n = Finset.univ.filter (fun v ↦ (clusterLeaves p n v).Nonempty) := by
  rfl

/-- Membership characterization for `leafBearingClusters`. -/
@[simp, grind =]
theorem mem_leafBearingClusters_iff {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (v : Fin (n + 1)) :
    v ∈ leafBearingClusters p n ↔ ∃ w ∈ vertexCluster p n v, isLeafVertex p n w := by
  simp [leafBearingClusters_def, Finset.Nonempty]

/-- When `1 ≤ n ≤ N`, the leaf sets `clusterLeaves p n v` across `leafBearingClusters p n`
partition all leaves of the tree. -/
theorem biUnion_clusterLeaves_eq_leaves {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) :
    (leafBearingClusters p n).biUnion (clusterLeaves p n) =
      Finset.univ.filter (fun w ↦ vertexInDegree p n w = 0) := by
  ext w
  simp only [Finset.mem_biUnion, mem_leafBearingClusters_iff, mem_clusterLeaves_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, isLeafVertex_iff]
  constructor
  · rintro ⟨_, _, _, hw⟩
    exact hw
  · intro hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hdeep := isDeepVertex_zero_of_pos p hn1 hnN
      rw [isDeepVertex_iff, hw] at hdeep
      exact Nat.lt_irrefl 0 hdeep
    obtain ⟨v, hv, _⟩ := existsUnique_mem_vertexCluster_of_ne_zero hnN p hw0
    exact ⟨v, ⟨w, hv, hw⟩, hv, hw⟩

/-- Two-stage leaf attachment probability induced by a distribution `q` over leaf-bearing
clusters and uniform selection among leaves within each selected cluster (Rule 5). -/
noncomputable def twoStageLeafProb {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (q : Fin (n + 1) → ℝ) (w : Fin (n + 1)) : ℝ :=
  if vertexInDegree p n w = 0 then
    ∑ v ∈ leafBearingClusters p n,
      if w ∈ clusterLeaves p n v then q v / ((clusterLeaves p n v).card : ℝ) else 0
  else 0

/-- Definitional unfolding of `twoStageLeafProb`. -/
theorem twoStageLeafProb_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (q : Fin (n + 1) → ℝ) (w : Fin (n + 1)) :
    twoStageLeafProb p n q w =
      if vertexInDegree p n w = 0 then
        ∑ v ∈ leafBearingClusters p n,
          if w ∈ clusterLeaves p n v then q v / ((clusterLeaves p n v).card : ℝ) else 0
      else 0 := by rfl

/-- Deep vertices receive zero probability under Rule 3 and Rule 5. -/
theorem twoStageLeafProb_eq_zero_of_isDeep {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (q : Fin (n + 1) → ℝ) {w : Fin (n + 1)} (hw : isDeepVertex p n w) :
    twoStageLeafProb p n q w = 0 := by
  rw [twoStageLeafProb_def, ite_eq_right_iff.mpr]
  intro h0
  rw [isDeepVertex_iff, h0] at hw
  exact absurd hw (Nat.lt_irrefl 0)

/-- Leaves within the same cluster receive identical probability `q v / |clusterLeaves v|`
(within-cluster uniformity). -/
theorem twoStageLeafProb_eq_div_of_mem_clusterLeaves {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1))
    (n : ℕ) (q : Fin (n + 1) → ℝ) {v w : Fin (n + 1)}
    (hv : v ∈ leafBearingClusters p n) (hw : w ∈ clusterLeaves p n v) :
    twoStageLeafProb p n q w = q v / ((clusterLeaves p n v).card : ℝ) := by
  have hw' := (mem_clusterLeaves_iff p n v w).mp hw
  have hw0 : vertexInDegree p n w = 0 := (isLeafVertex_iff p n w).mp hw'.2
  rw [twoStageLeafProb_def, ite_eq_left_iff.mpr (fun hne ↦ absurd hw0 hne)]
  refine (Finset.sum_eq_single_of_mem v hv fun v' _ hne ↦ ?_).trans
    (ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot)
  rw [ite_eq_right_iff]
  intro hwv'
  have hcl := (mem_clusterLeaves_iff p n v' w).mp hwv'
  exact absurd (Finset.disjoint_left.mp (disjoint_vertexCluster p n hne) hcl.1 hw'.1) id

/-- Nonnegativity of `twoStageLeafProb` when cluster probabilities `q` are nonnegative. -/
theorem twoStageLeafProb_nonneg {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    {q : Fin (n + 1) → ℝ} (hq : ∀ v ∈ leafBearingClusters p n, 0 ≤ q v) (w : Fin (n + 1)) :
    0 ≤ twoStageLeafProb p n q w := by
  rw [twoStageLeafProb_def]
  split_ifs
  · refine Finset.sum_nonneg fun v hv ↦ ?_
    split_ifs
    · exact div_nonneg (hq v hv) (Nat.cast_nonneg _)
    · exact le_rfl
  · exact le_rfl

/-- Marginal probability assigned to cluster `v` under `twoStageLeafProb` equals `q v`. -/
theorem sum_twoStageLeafProb_clusterLeaves {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (q : Fin (n + 1) → ℝ) {v : Fin (n + 1)} (hv : v ∈ leafBearingClusters p n) :
    ∑ w ∈ clusterLeaves p n v, twoStageLeafProb p n q w = q v := by
  have hpos : (0 : ℝ) < (clusterLeaves p n v).card := by
    rw [Nat.cast_pos, Finset.card_pos]
    simpa [leafBearingClusters_def] using hv
  calc ∑ w ∈ clusterLeaves p n v, twoStageLeafProb p n q w
      = ∑ _w ∈ clusterLeaves p n v, (q v / ((clusterLeaves p n v).card : ℝ)) :=
        Finset.sum_congr rfl fun w hw ↦
          twoStageLeafProb_eq_div_of_mem_clusterLeaves p n q hv hw
    _ = ((clusterLeaves p n v).card : ℝ) * (q v / ((clusterLeaves p n v).card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = q v := mul_div_cancel₀ (q v) hpos.ne'

/-- **Rule 5 normalization**: when `1 ≤ n ≤ N` and `q` sums to `1` over `leafBearingClusters p n`,
the induced two-stage leaf attachment probabilities sum to `1` over all vertices. -/
theorem sum_twoStageLeafProb_eq_one {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) {q : Fin (n + 1) → ℝ}
    (hq : ∑ v ∈ leafBearingClusters p n, q v = 1) :
    ∑ w : Fin (n + 1), twoStageLeafProb p n q w = 1 := by
  have hzero : ∀ w : Fin (n + 1),
      w ∉ Finset.univ.filter (fun w ↦ vertexInDegree p n w = 0) →
        twoStageLeafProb p n q w = 0 := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact twoStageLeafProb_eq_zero_of_isDeep p n q
      (not_not.mp ((isLeafVertex_iff_not_isDeepVertex p n w).not.mp hw))
  rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw ↦ hzero w hw),
    ← biUnion_clusterLeaves_eq_leaves hn1 hnN p, Finset.sum_biUnion]
  · calc ∑ v ∈ leafBearingClusters p n, ∑ w ∈ clusterLeaves p n v, twoStageLeafProb p n q w
        = ∑ v ∈ leafBearingClusters p n, q v :=
          Finset.sum_congr rfl fun v hv ↦ sum_twoStageLeafProb_clusterLeaves p n q hv
      _ = 1 := hq
  · intro v₁ _ v₂ _ hne
    exact (disjoint_vertexCluster p n hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The `PMF` over vertices `Fin (n + 1)` implementing the two-stage leaf attachment rule. -/
noncomputable def twoStageLeafPMF {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) {q : Fin (n + 1) → ℝ}
    (hq_nn : ∀ v ∈ leafBearingClusters p n, 0 ≤ q v)
    (hq_sum : ∑ v ∈ leafBearingClusters p n, q v = 1) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (twoStageLeafProb p n q w)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ twoStageLeafProb_nonneg p n hq_nn w),
      sum_twoStageLeafProb_eq_one hn1 hnN p hq_sum, ENNReal.ofReal_one]

/-- Evaluation of `twoStageLeafPMF` at a vertex `w`. -/
@[simp]
theorem twoStageLeafPMF_apply {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) {q : Fin (n + 1) → ℝ}
    (hq_nn : ∀ v ∈ leafBearingClusters p n, 0 ≤ q v)
    (hq_sum : ∑ v ∈ leafBearingClusters p n, q v = 1) (w : Fin (n + 1)) :
    twoStageLeafPMF hn1 hnN p hq_nn hq_sum w = ENNReal.ofReal (twoStageLeafProb p n q w) := by
  rfl

/-- Free attachment offset weight `|C_v| + β` (`Cluster_Final.tex:397-399`). -/
noncomputable def freeAttachmentWeight {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (β : ℝ) (v : Fin (n + 1)) : ℝ :=
  ((vertexCluster p n v).card : ℝ) + β

/-- Definitional unfolding of `freeAttachmentWeight`. -/
theorem freeAttachmentWeight_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (β : ℝ) (v : Fin (n + 1)) :
    freeAttachmentWeight p n β v = ((vertexCluster p n v).card : ℝ) + β := by rfl

/-- For `n ≤ N`, `freeAttachmentWeight p n β v = (vertexInDegree p n v : ℝ) + β`. -/
theorem freeAttachmentWeight_eq_inDegree_add {N n : ℕ} (hn : n ≤ N)
    (p : ∀ k : Fin N, Fin (k.1 + 1)) (β : ℝ) (v : Fin (n + 1)) :
    freeAttachmentWeight p n β v = (vertexInDegree p n v : ℝ) + β := by
  rw [freeAttachmentWeight_def, card_vertexCluster_eq_vertexInDegree hn p v]

/-- For `0 < β`, every vertex (including every leaf) has strictly positive free-attachment
weight. -/
theorem freeAttachmentWeight_pos {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) {β : ℝ}
    (hβ : 0 < β) (v : Fin (n + 1)) : 0 < freeAttachmentWeight p n β v := by
  rw [freeAttachmentWeight_def]
  linarith [show (0 : ℝ) ≤ (vertexCluster p n v).card from Nat.cast_nonneg _]

/-- Total free-attachment weight across all `n + 1` vertices equals `n + (n + 1) * β`. -/
theorem sum_freeAttachmentWeight {N n : ℕ} (hn : n ≤ N) (p : ∀ k : Fin N, Fin (k.1 + 1))
    (β : ℝ) :
    ∑ v : Fin (n + 1), freeAttachmentWeight p n β v = (n : ℝ) + ((n : ℝ) + 1) * β := by
  simp_rw [freeAttachmentWeight_def, Finset.sum_add_distrib, ← Nat.cast_sum,
    sum_card_vertexCluster hn p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Normalized free-attachment probability over all `n + 1` vertices
(`Cluster_Final.tex:397-399`). -/
noncomputable def freeAttachmentProb {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (β : ℝ) (v : Fin (n + 1)) : ℝ :=
  freeAttachmentWeight p n β v / ∑ u : Fin (n + 1), freeAttachmentWeight p n β u

/-- Definitional unfolding of `freeAttachmentProb`. -/
theorem freeAttachmentProb_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ)
    (β : ℝ) (v : Fin (n + 1)) :
    freeAttachmentProb p n β v =
      freeAttachmentWeight p n β v / ∑ u : Fin (n + 1), freeAttachmentWeight p n β u := by rfl

/-- When `0 < β`, every vertex receives strictly positive free-attachment probability. -/
theorem freeAttachmentProb_pos {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) {β : ℝ}
    (hβ : 0 < β) (v : Fin (n + 1)) : 0 < freeAttachmentProb p n β v := by
  rw [freeAttachmentProb_def]
  exact div_pos (freeAttachmentWeight_pos p n hβ v)
    (Finset.sum_pos (fun u _ ↦ freeAttachmentWeight_pos p n hβ u) Finset.univ_nonempty)

/-- A leaf (`vertexInDegree p n v = 0`) receives positive free-attachment probability
`β / (n + (n + 1) * β)`. -/
theorem freeAttachmentProb_leaf {N n : ℕ} (hn : n ≤ N) (p : ∀ k : Fin N, Fin (k.1 + 1))
    (β : ℝ) {v : Fin (n + 1)} (hv : isLeafVertex p n v) :
    freeAttachmentProb p n β v = β / ((n : ℝ) + ((n : ℝ) + 1) * β) := by
  rw [freeAttachmentProb_def, freeAttachmentWeight_eq_inDegree_add hn p β v,
    sum_freeAttachmentWeight hn p β, (isLeafVertex_iff p n v).mp hv, Nat.cast_zero, zero_add]

/-- The free-attachment probabilities sum to `1` over all `n + 1` vertices when `0 < β`. -/
theorem sum_freeAttachmentProb_eq_one {N : ℕ} (p : ∀ k : Fin N, Fin (k.1 + 1)) (n : ℕ) {β : ℝ}
    (hβ : 0 < β) : ∑ v : Fin (n + 1), freeAttachmentProb p n β v = 1 := by
  simp_rw [freeAttachmentProb_def, ← Finset.sum_div]
  have hsum : 0 < ∑ u : Fin (n + 1), freeAttachmentWeight p n β u :=
    Finset.sum_pos (fun u _ ↦ freeAttachmentWeight_pos p n hβ u) Finset.univ_nonempty
  exact div_self hsum.ne'

end RootedTreeClusters

/-! ### Figures (`fig:treegraph` and `fig:treecells`): Concrete 18-vertex, 6-frame tree -/

section FigureTreeExample

/-- Parent trajectory `figTreeSeq : RecursiveParentSeq` encoding the 18-vertex tree in
`Figure_tree_6frames.tex` and `Figure_tree_cells.tex`:
`0 = g`, `1 = x1`, `2 = x2`, `3..7 = y1..y5`, `8..11 = z1..z4`, `12..17 = u1..u6`. -/
def figTreeSeq : RecursiveParentSeq
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 5
  | 9 => 6
  | 10 => 6
  | 11 => 4
  | 12 => 4
  | 13 => 9
  | 14 => 10
  | 15 => 11
  | 16 => 11
  | _ => 0

/-- Definitional evaluation of `figTreeSeq`. -/
theorem figTreeSeq_def (n : ℕ) :
    figTreeSeq n = match n with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 3
      | 8 => 5 | 9 => 6 | 10 => 6 | 11 => 4 | 12 => 4 | 13 => 9 | 14 => 10
      | 15 => 11 | 16 => 11 | _ => 0 := by
  cases n <;> rfl

/-- Finite 17-attachment prefix of `figTreeSeq` (18 vertices `0..17`). -/
def figTreePrefix : ∀ k : Fin 17, Fin (k.1 + 1) := fun k ↦ figTreeSeq k.1

/-- Definitional unfolding of `figTreePrefix`. -/
theorem figTreePrefix_def (k : Fin 17) : figTreePrefix k = figTreeSeq k.1 := by rfl

/-- Explicit parent index value for every attachment in `figTreePrefix`. -/
theorem figTreePrefix_val (k : Fin 17) :
    (figTreePrefix k : ℕ) = match k.1 with
      | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 3
      | 8 => 5 | 9 => 6 | 10 => 6 | 11 => 4 | 12 => 4 | 13 => 9 | 14 => 10
      | 15 => 11 | 16 => 11 | _ => 0 := by
  fin_cases k <;> rfl

/-- Every finite prefix of `figTreeSeq` defines a tree (`isTree_recursiveTreeGraphFin`). -/
theorem isTree_figTreeGraph (n : ℕ) : (recursiveTreeGraphFin figTreeSeq n).IsTree :=
  isTree_recursiveTreeGraphFin figTreeSeq n

/-- Frame 1 (`n = 0`): single leaf vertex `{0}` (`g`). -/
theorem figTree_frame1 :
    (Finset.univ.filter (fun w : Fin 1 ↦ vertexInDegree figTreePrefix 0 w = 0)) = {0} ∧
      isLeafVertex figTreePrefix 0 0 := by
  refine ⟨?_, isLeafVertex_zero_zero figTreePrefix⟩
  simp only [vertexInDegree_def, recursivePrefixOutDegree_def, figTreePrefix_val]
  decide

/-- Frame 2 (`n = 2`): leaves are `{1, 2}` (`x1, x2`) and deep vertex is `{0}` (`g`). -/
theorem figTree_frame2 :
    (Finset.univ.filter (fun w : Fin 3 ↦ vertexInDegree figTreePrefix 2 w = 0)) = {1, 2} ∧
      (Finset.univ.filter (fun w : Fin 3 ↦ 0 < vertexInDegree figTreePrefix 2 w)) = {0} := by
  simp only [vertexInDegree_def, recursivePrefixOutDegree_def, figTreePrefix_val]
  constructor <;> decide

/-- Frame 3 (`n = 7`): 5 leaves `{3, 4, 5, 6, 7}` (`y1..y5`) and 3 deep vertices `{0, 1, 2}`. -/
theorem figTree_frame3 :
    (Finset.univ.filter (fun w : Fin 8 ↦ vertexInDegree figTreePrefix 7 w = 0)) =
        {3, 4, 5, 6, 7} ∧
      (Finset.univ.filter (fun w : Fin 8 ↦ 0 < vertexInDegree figTreePrefix 7 w)) = {0, 1, 2} := by
  simp only [vertexInDegree_def, recursivePrefixOutDegree_def, figTreePrefix_val]
  constructor <;> decide

/-- Frame 4 (`n = 11`, `Figure_tree_cells.tex` Box 4b/5b): 6 leaves `{4, 7, 8, 9, 10, 11}`
(`y2, y5, z1..z4`), 6 deep vertices `{0, 1, 2, 3, 5, 6}`, and two hybrid clusters at `1` (`{3, 4}`)
and `2` (`{5, 6, 7}`). -/
theorem figTree_frame4 :
    (Finset.univ.filter (fun w : Fin 12 ↦ vertexInDegree figTreePrefix 11 w = 0)) =
        {4, 7, 8, 9, 10, 11} ∧
      (Finset.univ.filter (fun w : Fin 12 ↦ 0 < vertexInDegree figTreePrefix 11 w)) =
        {0, 1, 2, 3, 5, 6} ∧
      vertexCluster figTreePrefix 11 1 = {3, 4} ∧
      isHybridCluster figTreePrefix 11 (vertexCluster figTreePrefix 11 1) ∧
      vertexCluster figTreePrefix 11 2 = {5, 6, 7} ∧
      isHybridCluster figTreePrefix 11 (vertexCluster figTreePrefix 11 2) := by
  simp only [isHybridCluster_iff, isLeafVertex_iff, isDeepVertex_iff, vertexInDegree_def,
    recursivePrefixOutDegree_def, vertexCluster_def, figTreePrefix_val]
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · exact ⟨⟨4, by decide, by decide⟩, ⟨3, by decide, by decide⟩⟩
  · exact ⟨⟨7, by decide, by decide⟩, ⟨5, by decide, by decide⟩⟩

/-- Frame 6 (`n = 17`, `Figure_tree_6frames.tex` Box 6 & `Figure_tree_cells.tex` Box 6a/6b):
8 leaves `{7, 8, 12, 13, 14, 15, 16, 17}` (`y5, z1, u1..u6`), 10 deep vertices
`{0, 1, 2, 3, 4, 5, 6, 9, 10, 11}`, sole remaining hybrid cluster at `2` (`{5, 6, 7}`), and exact
cluster cardinalities across all 18 vertices. -/
theorem figTree_frame6 :
    (Finset.univ.filter (fun w : Fin 18 ↦ vertexInDegree figTreePrefix 17 w = 0)) =
        {7, 8, 12, 13, 14, 15, 16, 17} ∧
      (Finset.univ.filter (fun w : Fin 18 ↦ 0 < vertexInDegree figTreePrefix 17 w)) =
        {0, 1, 2, 3, 4, 5, 6, 9, 10, 11} ∧
      leafBearingClusters figTreePrefix 17 = {2, 3, 4, 9, 10, 11} ∧
      vertexCluster figTreePrefix 17 2 = {5, 6, 7} ∧
      isHybridCluster figTreePrefix 17 (vertexCluster figTreePrefix 17 2) ∧
      (∀ v : Fin 18, v ≠ 2 →
        ¬ isHybridCluster figTreePrefix 17 (vertexCluster figTreePrefix 17 v)) ∧
      ((vertexCluster figTreePrefix 17 0).card = 2 ∧
        (vertexCluster figTreePrefix 17 1).card = 2 ∧
        (vertexCluster figTreePrefix 17 2).card = 3 ∧
        (vertexCluster figTreePrefix 17 3).card = 1 ∧
        (vertexCluster figTreePrefix 17 4).card = 2 ∧
        (vertexCluster figTreePrefix 17 5).card = 1 ∧
        (vertexCluster figTreePrefix 17 6).card = 2 ∧
        (vertexCluster figTreePrefix 17 9).card = 1 ∧
        (vertexCluster figTreePrefix 17 10).card = 1 ∧
        (vertexCluster figTreePrefix 17 11).card = 2) := by
  simp only [leafBearingClusters_def, clusterLeaves_def, isHybridCluster_iff, isLeafVertex_iff,
    isDeepVertex_iff, vertexInDegree_def, recursivePrefixOutDegree_def, vertexCluster_def,
    figTreePrefix_val]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · exact ⟨⟨7, by decide, by decide⟩, ⟨5, by decide, by decide⟩⟩
  · decide

/-- Concrete non-vacuity check: uniform cluster weights on `leafBearingClusters figTreePrefix 17`
induce a valid two-stage leaf probability distribution summing to `1`. -/
theorem figTree_frame6_twoStage_nonvacuity :
    let q : Fin 18 → ℝ := fun v ↦ if v ∈ leafBearingClusters figTreePrefix 17 then 1 / 6 else 0
    (∀ v ∈ leafBearingClusters figTreePrefix 17, 0 ≤ q v) ∧
      ∑ w : Fin 18, twoStageLeafProb figTreePrefix 17 q w = 1 := by
  have hcard : (leafBearingClusters figTreePrefix 17).card = 6 := by
    simp only [leafBearingClusters_def, clusterLeaves_def, vertexCluster_def, vertexInDegree_def,
      recursivePrefixOutDegree_def, figTreePrefix_val]
    decide
  refine ⟨fun v _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  refine sum_twoStageLeafProb_eq_one (by decide) (by decide) figTreePrefix ?_
  calc ∑ v ∈ leafBearingClusters figTreePrefix 17,
        (if v ∈ leafBearingClusters figTreePrefix 17 then (1 : ℝ) / 6 else 0)
      = ∑ _v ∈ leafBearingClusters figTreePrefix 17, ((1 : ℝ) / 6) :=
        Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hv hnot
    _ = ((leafBearingClusters figTreePrefix 17).card : ℝ) * (1 / 6) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by rw [hcard]; norm_num

end FigureTreeExample

/-! ### Section 5: Cluster Gamma–Dirichlet tree growth models -/

section GammaDirichletModels

/-- **Cluster mass law (`Cluster_Final.tex:1034-1037`)**: the sum of independent vertex masses
distributed as `gammaMeasure η 1` (`0 < η`) over a nonempty cluster `s` has law
`gammaMeasure (η * s.card) 1`. -/
theorem hasLaw_clusterMass_gammaMeasure {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : V → Ω → ℝ} {η : ℝ} (hη : 0 < η) (hindep : iIndepFun X P) {s : Finset V}
    (hs : s.Nonempty) (hlaw : ∀ v ∈ s, HasLaw (X v) (gammaMeasure η 1) P) :
    HasLaw (fun ω ↦ ∑ v ∈ s, X v ω) (gammaMeasure (η * (s.card : ℝ)) 1) P := by
  have hsum := hindep.hasLaw_sum_gammaMeasure one_pos hs (fun _ _ ↦ hη) hlaw
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- Normalizing mutually independent Gamma cluster masses `M i ~ gammaMeasure (a i) 1` yields the
Dirichlet law `dirichletMeasure a`. -/
theorem hasLaw_normalizedWeights_dirichlet {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {M : ι → Ω → ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hindep : iIndepFun M P) (hlaw : ∀ i, HasLaw (M i) (gammaMeasure (a i) 1) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ M i ω)) (dirichletMeasure a) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ (i : ι) : IsProbabilityMeasure (gammaMeasure (a i) 1) :=
    isProbabilityMeasure_gammaMeasure (ha i) one_pos
  have hnorm : HasLaw dirichletNormalize (dirichletMeasure a)
      (Measure.pi fun i ↦ gammaMeasure (a i) 1) := by
    rw [dirichletMeasure_of_pos ha]
    exact ⟨measurable_dirichletNormalize.aemeasurable, rfl⟩
  exact hnorm.fun_comp (hindep.hasLaw_pi hlaw)

/-- **Normalized cluster mass law (`Cluster_Final.tex:1039-1042`)**: for pairwise-disjoint nonempty
clusters `C : ι → Finset V` whose vertices carry independent `gammaMeasure η 1` masses, the
normalized vector of cluster masses follows `dirichletMeasure (fun i ↦ η * (C i).card)`. -/
theorem hasLaw_normalizedClusterWeights_dirichlet {Ω V ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [Nonempty ι] {X : V → Ω → ℝ} {C : ι → Finset V} {η : ℝ}
    (hη : 0 < η) (hdisj : Pairwise (Function.onFun Disjoint C))
    (hne : ∀ i, (C i).Nonempty) (hindep : iIndepFun X P)
    (hlaw : ∀ v, HasLaw (X v) (gammaMeasure η 1) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ ∑ v ∈ C i, X v ω))
      (dirichletMeasure fun i ↦ η * ((C i).card : ℝ)) P := by
  have ha : ∀ i, 0 < η * ((C i).card : ℝ) := fun i ↦
    mul_pos hη (Nat.cast_pos.mpr (hne i).card_pos)
  have hM_indep : iIndepFun (fun i ω ↦ ∑ v ∈ C i, X v ω) P :=
    iIndepFun_finset_sum hindep (fun v ↦ (hlaw v).aemeasurable) hdisj
  have hM_law : ∀ i, HasLaw (fun ω ↦ ∑ v ∈ C i, X v ω)
      (gammaMeasure (η * ((C i).card : ℝ)) 1) P :=
    fun i ↦ hasLaw_clusterMass_gammaMeasure hη hindep (hne i) fun v _ ↦ hlaw v
  exact hasLaw_normalizedWeights_dirichlet ha hM_indep hM_law

end GammaDirichletModels

/-! ### Subsection 5.1: Preferential attachment (`sec:prefattach`, `eq:prefattach`) -/

section PreferentialAttachment

/-- **Preferential attachment mean (`eq:prefattach`, `Cluster_Final.tex:1057-1063`)**: the
coordinate mean of `dirichletMeasure (fun j ↦ η * k j)` is `k i / ∑ j, k j` for every `η > 0`. -/
theorem integral_eval_dirichletMeasure_cluster {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) {η : ℝ} (hη : 0 < η) (i : ι) :
    ∫ x, x i ∂dirichletMeasure (fun j ↦ η * (k j : ℝ)) = (k i : ℝ) / ∑ j, (k j : ℝ) := by
  have ha : ∀ j, 0 < η * (k j : ℝ) := fun j ↦ mul_pos hη (Nat.cast_pos.mpr (hk j))
  rw [integral_eval_dirichletMeasure ha i, ← Finset.mul_sum, mul_div_mul_left _ _ hη.ne']

/-- **Scale invariance (`Cluster_Final.tex:1066`)**: the Dirichlet mean over nonempty clusters is
independent of the common shape parameter `η > 0`. -/
theorem integral_eval_dirichletMeasure_cluster_eta_invariant {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 0 < k i) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (i : ι) :
    ∫ x, x i ∂dirichletMeasure (fun j ↦ η₁ * (k j : ℝ)) =
      ∫ x, x i ∂dirichletMeasure (fun j ↦ η₂ * (k j : ℝ)) := by
  rw [integral_eval_dirichletMeasure_cluster hk hη₁ i,
    integral_eval_dirichletMeasure_cluster hk hη₂ i]

/-- **Kernel–Dirichlet bridge (`sec:prefattach`, `eq:prefattach2`)**: the transition probability
of `preferentialAttachmentKernel (fun d ↦ η * d + β) n p` to vertex `m` equals `ENNReal.ofReal`
of the corresponding `dirichletMeasure` coordinate mean. -/
theorem preferentialAttachmentKernel_eq_clusterMean {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 < β)
    (n : ℕ) (p : Π i : Finset.Iic n, Fin (i + 1)) (m : Fin (n + 2)) :
    preferentialAttachmentKernel (fun d ↦ η * (d : ℝ) + β) n p {m} =
      ENNReal.ofReal (∫ x, x m ∂dirichletMeasure fun j : Fin (n + 2) ↦
        η * ((Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.1).card : ℝ) + β) := by
  have hf : ∀ d : ℕ, 0 < η * (d : ℝ) + β := fun d ↦ by
    linarith [mul_nonneg hη (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have ha : ∀ j : Fin (n + 2),
      0 < η * ((Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.1).card : ℝ) + β :=
    fun j ↦ hf _
  rw [preferentialAttachmentKernel_apply_singleton hf n p m, integral_eval_dirichletMeasure ha m]

end PreferentialAttachment

/-! ### Subsubsection 5.1.1: Bianconi–Barabási fitness scheme (`eq:preffitness`) -/

section BianconiBarabasiFitness

/-- **Fitness cluster mass law (`Cluster_Final.tex:1071-1073`)**: when cluster `i` has fitness
`η_i > 0` and `s.Nonempty` vertices with i.i.d. masses `gammaMeasure η_i 1`, its total mass has
law `gammaMeasure (η_i * s.card) 1`. -/
theorem hasLaw_clusterMass_fitness_gammaMeasure {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : V → Ω → ℝ} {ηi : ℝ} (hη : 0 < ηi) (hindep : iIndepFun X P)
    {s : Finset V} (hs : s.Nonempty) (hlaw : ∀ v ∈ s, HasLaw (X v) (gammaMeasure ηi 1) P) :
    HasLaw (fun ω ↦ ∑ v ∈ s, X v ω) (gammaMeasure (ηi * (s.card : ℝ)) 1) P :=
  hasLaw_clusterMass_gammaMeasure hη hindep hs hlaw

/-- **Bianconi–Barabási normalized weights (`Cluster_Final.tex:1073`)**: normalizing disjoint
nonempty clusters with per-cluster fitness `η i > 0` yields
`dirichletMeasure (fun i ↦ η i * (C i).card)`. -/
theorem hasLaw_normalizedClusterWeights_fitness_dirichlet {Ω V ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [Nonempty ι] {X : V → Ω → ℝ} {C : ι → Finset V}
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (hdisj : Pairwise (Function.onFun Disjoint C))
    (hne : ∀ i, (C i).Nonempty) (hindep : iIndepFun X P) (hX : ∀ v, AEMeasurable (X v) P)
    (hlaw : ∀ i, ∀ v ∈ C i, HasLaw (X v) (gammaMeasure (η i) 1) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ ∑ v ∈ C i, X v ω))
      (dirichletMeasure fun i ↦ η i * ((C i).card : ℝ)) P := by
  have ha : ∀ i, 0 < η i * ((C i).card : ℝ) := fun i ↦
    mul_pos (hη i) (Nat.cast_pos.mpr (hne i).card_pos)
  have hM_indep : iIndepFun (fun i ω ↦ ∑ v ∈ C i, X v ω) P :=
    iIndepFun_finset_sum hindep hX hdisj
  have hM_law : ∀ i, HasLaw (fun ω ↦ ∑ v ∈ C i, X v ω)
      (gammaMeasure (η i * ((C i).card : ℝ)) 1) P :=
    fun i ↦ hasLaw_clusterMass_gammaMeasure (hη i) hindep (hne i) (hlaw i)
  exact hasLaw_normalizedWeights_dirichlet ha hM_indep hM_law

/-- **Bianconi–Barabási fitness mean (`eq:preffitness`, `Cluster_Final.tex:1076`)**: the mean of
`dirichletMeasure (fun j ↦ η j * k j)` is `(η i * k i) / ∑ j, η j * k j`. -/
theorem integral_eval_dirichletMeasure_fitness {ι : Type*} [Fintype ι] {η : ι → ℝ}
    (hη : ∀ i, 0 < η i) {k : ι → ℕ} (hk : ∀ i, 0 < k i) (i : ι) :
    ∫ x, x i ∂dirichletMeasure (fun j ↦ η j * (k j : ℝ)) =
      (η i * (k i : ℝ)) / ∑ j, η j * (k j : ℝ) := by
  have ha : ∀ j, 0 < η j * (k j : ℝ) := fun j ↦
    mul_pos (hη j) (Nat.cast_pos.mpr (hk j))
  exact integral_eval_dirichletMeasure ha i

end BianconiBarabasiFitness

/-! ### Subsubsection 5.1.2: Affine preferential attachment (`eq:prefattach2`) -/

section AffinePreferentialAttachment

/-- **Gamma–baseline convolution (`Cluster_Final.tex:1087`)**: convolving `gammaMeasure (η * k) 1`
with baseline `gammaMeasure β 1` yields `gammaMeasure (η * k + β) 1`. -/
theorem gammaMeasure_cluster_conv_baseline {η β : ℝ} {k : ℕ} (hη : 0 < η) (hk : 1 ≤ k)
    (hβ : 0 < β) :
    gammaMeasure (η * (k : ℝ)) 1 ∗ gammaMeasure β 1 = gammaMeasure (η * (k : ℝ) + β) 1 :=
  gammaMeasure_conv_gammaMeasure (mul_pos hη (Nat.cast_pos.mpr hk)) hβ one_pos

/-- **Affine normalized cluster weights (`Cluster_Final.tex:1089`)**: adding independent cluster
baseline masses `B i ~ gammaMeasure β 1` to cluster masses `M i ~ gammaMeasure (η * k i) 1` and
normalizing produces `dirichletMeasure (fun i ↦ η * k i + β)`. -/
theorem hasLaw_normalizedAffineClusterWeights_dirichlet {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [Nonempty ι] {M B : ι → Ω → ℝ} {k : ι → ℕ} {η β : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hk : ∀ i, 1 ≤ k i)
    (hindep : iIndepFun (Sum.elim M B) P)
    (hM : ∀ i, HasLaw (M i) (gammaMeasure (η * (k i : ℝ)) 1) P)
    (hB : ∀ i, HasLaw (B i) (gammaMeasure β 1) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ M i ω + B i ω))
      (dirichletMeasure fun i ↦ η * (k i : ℝ) + β) P := by
  classical
  let A : ι → Finset (ι ⊕ ι) := fun i ↦ {Sum.inl i, Sum.inr i}
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    simp only [Function.onFun, A, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_singleton]
    rintro x (rfl | rfl) (h | h)
    · exact hij (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h.symm Sum.inl_ne_inr
    · exact hij (Sum.inr.inj h)
  have hmeas : ∀ s : ι ⊕ ι, AEMeasurable (Sum.elim M B s) P := by
    rintro (i | i)
    · exact (hM i).aemeasurable
    · exact (hB i).aemeasurable
  have hindep_sum : iIndepFun (fun i ω ↦ M i ω + B i ω) P := by
    have h := iIndepFun_finset_sum hindep hmeas hdisj
    refine h.congr fun i ↦ .of_forall fun ω ↦ ?_
    simp [A]
  have hlaw_sum : ∀ i, HasLaw (fun ω ↦ M i ω + B i ω)
      (gammaMeasure (η * (k i : ℝ) + β) 1) P := fun i ↦ by
    have hpair : IndepFun (M i) (B i) P := hindep.indepFun Sum.inl_ne_inr
    have hadd := hpair.hasLaw_add (hM i) (hB i)
    rwa [gammaMeasure_cluster_conv_baseline hη (hk i) hβ] at hadd
  have ha : ∀ i, 0 < η * (k i : ℝ) + β := fun i ↦
    add_pos (mul_pos hη (Nat.cast_pos.mpr (hk i))) hβ
  exact hasLaw_normalizedWeights_dirichlet ha hindep_sum hlaw_sum

/-- **Affine preferential attachment mean (`eq:prefattach2`, `Cluster_Final.tex:1091`)**: for any
`η, β` with `0 < η * k_i + β` (including `0 ≤ η`, `0 < β` on leaves `k_i = 0`), the coordinate
mean of `dirichletMeasure (fun j ↦ η * k_j + β)` equals `(η * k_i + β) / ∑ j, (η * k_j + β)`. -/
theorem integral_eval_dirichletMeasure_affine {ι : Type*} [Fintype ι] {k : ι → ℕ} {η β : ℝ}
    (hpos : ∀ i, 0 < η * (k i : ℝ) + β) (i : ι) :
    ∫ x, x i ∂dirichletMeasure (fun j ↦ η * (k j : ℝ) + β) =
      (η * (k i : ℝ) + β) / ∑ j, (η * (k j : ℝ) + β) :=
  integral_eval_dirichletMeasure hpos i

end AffinePreferentialAttachment

/-! ### Subsubsection 5.1.3: Random forest (`eq:forest`) -/

section RandomForest

/-- Total normalization denominator `∑ j, (η * k_j + β)` in (`eq:forest`). -/
noncomputable def forestDenom {ι : Type*} [Fintype ι] (η β : ℝ) (k : ι → ℕ) : ℝ :=
  ∑ j : ι, (η * (k j : ℝ) + β)

/-- Definitional unfolding of `forestDenom`. -/
theorem forestDenom_def {ι : Type*} [Fintype ι] (η β : ℝ) (k : ι → ℕ) :
    forestDenom η β k = ∑ j : ι, (η * (k j : ℝ) + β) := by rfl

/-- Explicit form `forestDenom η β k = η * ∑ j, k_j + |ι| * β` (`Cluster_Final.tex:1091`). -/
theorem forestDenom_eq {ι : Type*} [Fintype ι] (η β : ℝ) (k : ι → ℕ) :
    forestDenom η β k = η * (∑ j : ι, (k j : ℝ)) + (Fintype.card ι : ℝ) * β := by
  rw [forestDenom_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Vertex attachment probability `(η * k_i + δ) / D` in the random forest model (`eq:forest`). -/
noncomputable def forestAttachProb {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) (i : ι) :
    ℝ :=
  (η * (k i : ℝ) + δ) / forestDenom η β k

/-- Definitional unfolding of `forestAttachProb`. -/
theorem forestAttachProb_def {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) (i : ι) :
    forestAttachProb η δ β k i = (η * (k i : ℝ) + δ) / forestDenom η β k := by rfl

/-- Per-slot new-root creation weight `(β - δ) / D` in (`eq:forest`). -/
noncomputable def forestCreateSlotProb {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) : ℝ :=
  (β - δ) / forestDenom η β k

/-- Definitional unfolding of `forestCreateSlotProb`. -/
theorem forestCreateSlotProb_def {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) :
    forestCreateSlotProb η δ β k = (β - δ) / forestDenom η β k := by rfl

/-- Total probability `|ι| * (β - δ) / D` of planting a new tree root in the random forest. -/
noncomputable def forestCreateProb {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) : ℝ :=
  (Fintype.card ι : ℝ) * forestCreateSlotProb η δ β k

/-- Definitional unfolding of `forestCreateProb`. -/
theorem forestCreateProb_def {ι : Type*} [Fintype ι] (η δ β : ℝ) (k : ι → ℕ) :
    forestCreateProb η δ β k = (Fintype.card ι : ℝ) * forestCreateSlotProb η δ β k := by rfl

/-- Positivity of `forestDenom` when `[Nonempty ι]`, `0 ≤ η`, and `0 < β`. -/
theorem forestDenom_pos {ι : Type*} [Fintype ι] [Nonempty ι] {η β : ℝ} (hη : 0 ≤ η)
    (hβ : 0 < β) (k : ι → ℕ) : 0 < forestDenom η β k :=
  Finset.sum_pos (fun j _ ↦ by linarith [mul_nonneg hη (Nat.cast_nonneg (k j) : (0 : ℝ) ≤ _)])
    Finset.univ_nonempty

/-- **Random forest decomposition (`eq:forest`, `Cluster_Final.tex:1106-1107`)**: splitting
`β = δ + (β - δ)` decomposes the affine Dirichlet mean into vertex attachment plus root creation. -/
theorem forestAttachProb_add_forestCreateSlotProb {ι : Type*} [Fintype ι] {η δ β : ℝ}
    (hη : 0 ≤ η) (hβ : 0 < β) (k : ι → ℕ) (i : ι) :
    forestAttachProb η δ β k i + forestCreateSlotProb η δ β k =
      ∫ x, x i ∂dirichletMeasure (fun j ↦ η * (k j : ℝ) + β) := by
  have hpos : ∀ j, 0 < η * (k j : ℝ) + β := fun j ↦ by
    linarith [mul_nonneg hη (Nat.cast_nonneg (k j) : (0 : ℝ) ≤ _)]
  rw [forestAttachProb_def, forestCreateSlotProb_def, forestDenom_def,
    integral_eval_dirichletMeasure_affine hpos i, ← add_div]
  congr 1
  ring

/-- When `0 ≤ η` and `0 < δ < β`, every vertex attachment weight (including for leaves `k l = 0`)
is strictly positive. -/
theorem forestAttachProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] {η δ β : ℝ} (hη : 0 ≤ η)
    (hδ : 0 < δ) (hβ : 0 < β) (k : ι → ℕ) (i : ι) : 0 < forestAttachProb η δ β k i := by
  rw [forestAttachProb_def]
  exact div_pos (by linarith [mul_nonneg hη (Nat.cast_nonneg (k i) : (0 : ℝ) ≤ _)])
    (forestDenom_pos hη hβ k)

/-- A leaf (`k l = 0`) receives positive attachment probability `δ / forestDenom η β k`. -/
theorem forestAttachProb_of_zero {ι : Type*} [Fintype ι] (η δ β : ℝ) {k : ι → ℕ} {l : ι}
    (hl : k l = 0) : forestAttachProb η δ β k l = δ / forestDenom η β k := by
  rw [forestAttachProb_def, hl, Nat.cast_zero, mul_zero, zero_add]

/-- When `0 < δ < β`, new-root creation probability `forestCreateProb` is strictly positive. -/
theorem forestCreateProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] {η δ β : ℝ} (hη : 0 ≤ η)
    (hδ : 0 < δ) (hδβ : δ < β) (k : ι → ℕ) : 0 < forestCreateProb η δ β k := by
  rw [forestCreateProb_def, forestCreateSlotProb_def]
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (div_pos (sub_pos.mpr hδβ) (forestDenom_pos hη (hδ.trans hδβ) k))

/-- Total attachment probability across all existing vertices plus total root-creation probability
equals `1`. -/
theorem sum_forestAttachProb_add_forestCreateProb_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {η δ β : ℝ} (hη : 0 ≤ η) (hβ : 0 < β) (k : ι → ℕ) :
    (∑ i : ι, forestAttachProb η δ β k i) + forestCreateProb η δ β k = 1 := by
  have hD := (forestDenom_pos hη hβ k).ne'
  rw [forestCreateProb_def, show (Fintype.card ι : ℝ) * forestCreateSlotProb η δ β k =
      ∑ _i : ι, forestCreateSlotProb η δ β k by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
  rw [← Finset.sum_add_distrib]
  simp_rw [forestAttachProb_def, forestCreateSlotProb_def, ← add_div,
    show ∀ i : ι, η * (k i : ℝ) + δ + (β - δ) = η * (k i : ℝ) + β from fun _ ↦ by ring,
    ← Finset.sum_div, ← forestDenom_def, div_self hD]

/-- Predictive `PMF (Option ι)` for one random forest step (`0 < δ < β`): `some i` attaches to
existing vertex `i`, while `none` creates a new unattached tree root. -/
noncomputable def randomForestPMF {ι : Type*} [Fintype ι] [Nonempty ι] (η δ β : ℝ)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδβ : δ < β) (k : ι → ℕ) : PMF (Option ι) :=
  PMF.ofFintype (fun x : Option ι ↦ match x with
    | none => ENNReal.ofReal (forestCreateProb η δ β k)
    | some i => ENNReal.ofReal (forestAttachProb η δ β k i)) <| by
  have hβ : 0 < β := hδ.trans hδβ
  have hnn_att : ∀ i : ι, 0 ≤ forestAttachProb η δ β k i :=
    fun i ↦ (forestAttachProb_pos hη hδ hβ k i).le
  have hnn_cr : 0 ≤ forestCreateProb η δ β k := (forestCreateProb_pos hη hδ hδβ k).le
  rw [Fintype.sum_option]
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn_att i),
    ← ENNReal.ofReal_add hnn_cr (Finset.sum_nonneg fun i _ ↦ hnn_att i), add_comm,
    sum_forestAttachProb_add_forestCreateProb_eq_one hη hβ k, ENNReal.ofReal_one]

/-- Evaluation of `randomForestPMF` on an existing vertex `some i`. -/
@[simp]
theorem randomForestPMF_apply_some {ι : Type*} [Fintype ι] [Nonempty ι] (η δ β : ℝ)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδβ : δ < β) (k : ι → ℕ) (i : ι) :
    randomForestPMF η δ β hη hδ hδβ k (some i) =
      ENNReal.ofReal (forestAttachProb η δ β k i) := by rfl

/-- Evaluation of `randomForestPMF` on the new-root event `none`. -/
@[simp]
theorem randomForestPMF_apply_none {ι : Type*} [Fintype ι] [Nonempty ι] (η δ β : ℝ)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hδβ : δ < β) (k : ι → ℕ) :
    randomForestPMF η δ β hη hδ hδβ k none = ENNReal.ofReal (forestCreateProb η δ β k) := by rfl

end RandomForest

/-! ### Subsubsection 5.1.4: Chinese Restaurant Metaphor (`Cluster_Final.tex:1131-1139`) -/

section ChineseRestaurantMetaphor

/-- Any `β > 0` makes `(0, β)` valid Pitman–Yor parameters (`IsPitmanYorParams 0 β`). -/
theorem isPitmanYorParams_zero_of_pos {β : ℝ} (hβ : 0 < β) : IsPitmanYorParams 0 β :=
  Or.inl ⟨le_rfl, zero_lt_one, by linarith⟩

/-- For `β > 0`, the specialized Chinese restaurant partition measure `chineseRestaurantMeasure 0 β`
is exchangeable. -/
theorem isExchangeablePartition_chineseRestaurantMeasure_zero {β : ℝ} (hβ : 0 < β) :
    IsExchangeablePartition (chineseRestaurantMeasure 0 β) id :=
  isExchangeablePartition_chineseRestaurantMeasure (isPitmanYorParams_zero_of_pos hβ)

/-- Every occupied table `t ∈ crpOccupiedTables x` has strictly positive guest count (`≥ 1`), so
no `δ` offset is needed (`Cluster_Final.tex:1137-1138`). -/
theorem crpTableCount_pos_of_mem_occupied {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) {t : ℕ}
    (ht : t ∈ crpOccupiedTables x) : 0 < crpTableCount x t := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

private theorem crpTableWeights_zero_eq (β : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    crpTableWeights 0 β x t =
      if t ∈ crpOccupiedTables x then
        ENNReal.ofReal ((crpTableCount x t : ℝ) / ((n + 1 : ℝ) + β))
      else if t = crpNextTable x then
        ENNReal.ofReal (β / ((n + 1 : ℝ) + β))
      else 0 := by
  change (if t ∈ crpOccupiedTables x then
      ENNReal.ofReal (((crpTableCount x t : ℝ) - 0) / ((n + 1 : ℝ) + β))
    else if t = crpNextTable x then
      ENNReal.ofReal ((β + ((crpOccupiedTables x).card : ℝ) * 0) / ((n + 1 : ℝ) + β))
    else 0) = _
  simp only [sub_zero, mul_zero, add_zero]

/-- For `(α, θ) = (0, β)` (`β > 0`), an occupied table `t` receives predictive weight
`k_t / (n + 1 + β)`. -/
theorem crpTableWeights_zero_occupied {β : ℝ} {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) {t : ℕ}
    (ht : t ∈ crpOccupiedTables x) :
    crpTableWeights 0 β x t =
      ENNReal.ofReal ((crpTableCount x t : ℝ) / ((n + 1 : ℝ) + β)) := by
  rw [crpTableWeights_zero_eq, ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot]

/-- For `(α, θ) = (0, β)` (`β > 0`), opening a new table `crpNextTable x` receives predictive
weight `β / (n + 1 + β)`. -/
theorem crpTableWeights_zero_next {β : ℝ} {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpTableWeights 0 β x (crpNextTable x) =
      ENNReal.ofReal (β / ((n + 1 : ℝ) + β)) := by
  have hnot : crpNextTable x ∉ crpOccupiedTables x := by
    intro hmem
    have hne : (crpOccupiedTables x).Nonempty :=
      ⟨x ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩,
        Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
    have hle : (crpOccupiedTables x).max' hne + 1 ≤ (crpOccupiedTables x).max' hne :=
      Finset.le_max' (crpOccupiedTables x) (crpNextTable x) hmem
    omega
  rw [crpTableWeights_zero_eq, ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hnot),
    ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]

/-- The specialized CRP predictive weights `crpTableWeights 0 β x` sum to `1` over all occupied
tables together with `crpNextTable x` whenever `0 < β`. -/
theorem crpTableWeights_zero_sum_eq_one {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (x : Π _ : Finset.Iic n, ℕ) :
    ∑ t ∈ insert (crpNextTable x) (crpOccupiedTables x), crpTableWeights 0 β x t = 1 :=
  crpTableWeights_sum_eq_one x (by positivity) zero_le_one (by simpa using hβ.le)

/-- **CRP–Dirichlet mean equivalence (`Cluster_Final.tex:1132-1139`)**: the predictive weights
`crpTableWeights 0 β x` equal `ENNReal.ofReal` of the coordinate means of `dirichletMeasure` over
the occupied tables `some t` (shape `crpTableCount x t`) and the new-table atom `none` (shape
`β`). -/
theorem crpTableWeights_zero_eq_dirichletMean {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (x : Π _ : Finset.Iic n, ℕ) :
    let shapes : Option (crpOccupiedTables x) → ℝ := fun u ↦
      match u with
      | none => β
      | some t => (crpTableCount x t.1 : ℝ)
    (∀ t : crpOccupiedTables x, crpTableWeights 0 β x t.1 =
        ENNReal.ofReal (∫ p, p (some t) ∂dirichletMeasure shapes)) ∧
      crpTableWeights 0 β x (crpNextTable x) =
        ENNReal.ofReal (∫ p, p none ∂dirichletMeasure shapes) := by
  intro shapes
  have hpos : ∀ u : Option (crpOccupiedTables x), 0 < shapes u := by
    rintro (⟨⟩ | ⟨t, ht⟩)
    · exact hβ
    · exact Nat.cast_pos.mpr (crpTableCount_pos_of_mem_occupied x ht)
  have hcount_sum : ∑ t ∈ crpOccupiedTables x, crpTableCount x t = n + 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset.Iic n)))
      (t := crpOccupiedTables x) (g := x)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)) (fun _ ↦ (1 : ℕ))
    have hcard : ∀ t : ℕ, (∑ _i ∈ Finset.univ with x _i = t, (1 : ℕ)) = crpTableCount x t :=
      fun t ↦ by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
    simp_rw [hcard] at hfib
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe,
      Nat.card_Iic] using hfib
  have hshape_sum : ∑ u : Option (crpOccupiedTables x), shapes u = (n + 1 : ℝ) + β := by
    rw [Fintype.sum_option]
    have hsub : ∑ t : crpOccupiedTables x, (crpTableCount x t.1 : ℝ) = n + 1 := by
      rw [Finset.sum_coe_sort (crpOccupiedTables x) (fun t ↦ (crpTableCount x t : ℝ)),
        ← Nat.cast_sum, hcount_sum, Nat.cast_add, Nat.cast_one]
    dsimp only [shapes]
    rw [hsub, add_comm]
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [crpTableWeights_zero_occupied x t.2, integral_eval_dirichletMeasure hpos (some t),
      hshape_sum]
  · rw [crpTableWeights_zero_next x, integral_eval_dirichletMeasure hpos none, hshape_sum]

end ChineseRestaurantMetaphor

end Papers.arxiv_2106_06779

end
