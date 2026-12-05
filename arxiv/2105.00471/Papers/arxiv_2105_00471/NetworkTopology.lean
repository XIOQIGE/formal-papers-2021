module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Wang, Vincent K. N. Lau, "Multi-Level
   Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks",
   arXiv:2105.00471 (v1), https://arxiv.org/abs/2105.00471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nomographic MapReduce Decomposition and Rooted D2D Spanning Tree Topology

This module formalizes Section II of Feng Wang and Vincent K. N. Lau,
"Multi-Level Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks"
(`arXiv:2105.00471v1`):

1. **Nomographic MapReduce decomposition (`nomographicEval`, `partiallyAggregatedIVA`)**:
   representation of nomographic functions `\phi(\bm{f}) = \psi(\sum_n \varphi_n(\bm{f}_n))`
   via local map outputs and a global reduce function, partitioned summation across wireless
   devices (WDs), and the weighted arithmetic and geometric average examples.
2. **Connected D2D graph and minimum spanning tree (`invGainEdgeWeight`,
   `d2dMst_isSpanningTree`, `d2dMst_min_weight`)**: representation on a finite simple graph
   `G : SimpleGraph V` with inverse channel power gain edge weights `1 / ‖h_{u,v}‖^2`, spanning
   trees, and minimum spanning tree optimality via Kruskal's greedy algorithm.
3. **Unique paths, distance layers, direct parents, and subtree decompositions (`uniquePath_tree`,
   `distanceSet`, `maxTreeDepth`, `directParent`, `existsUnique_directParent`, `leafWDs`,
   `interWDs`, `strictDescendants`)**: unique geodesic paths in `T`, distance-`\ell` WD sets
   `\mathcal{K}_\ell`, unique direct parents `\pi(i)`, leaf vs intermediate device partitions,
   and child-sector decompositions of strict descendants `\mathcal{N}_j^+`.

## Main declarations

* `nomographicEval`, `partiallyAggregatedIVA`, `sum_partiallyAggregatedIVA_eq`,
  `nomographicEval_eq_reduce_sum_partiallyAggregatedIVA`, `weightedArithMean_eq_nomographic`,
  `weightedGeomMean_eq_nomographic`
* `invGainEdgeWeight`, `d2dMst`, `d2dMst_isSpanningTree`, `d2dMst_min_weight`
* `uniquePath_tree`, `distanceSet`, `maxTreeDepth`, `directParent`,
  `existsUnique_directParent`, `distanceSet_eq_biUnion_children`
* `leafWDs`, `interWDs`, `strictDescendants`, `leafWDs_union_interWDs`,
  `disjoint_leafWDs_interWDs`, `strictDescendants_eq_empty_of_mem_leafWDs`,
  `strictDescendants_eq_biUnion_children`, `pairwiseDisjoint_child_subtrees`

## Source correspondence

Compiled source `main-single-column.tex` (`arXiv:2105.00471v1`):
* `\eqref{eq.nomo}` (L123–125): `nomographicEval`,
  `nomographicEval_eq_reduce_sum_partiallyAggregatedIVA`.
* Example 1 (L128–134): `weightedArithMean_eq_nomographic`, `weightedGeomMean_eq_nomographic`.
* Definition 1 `\label{def:p-a-IVA}` & `\eqref{eq.def-agg}` (L139–145, L156):
  `partiallyAggregatedIVA`, `sum_partiallyAggregatedIVA_eq`.
* Definition 2 (L170–172) & MST construction (L174–179): `SimpleGraph.IsSpanningTree`,
  `invGainEdgeWeight`, `d2dMst`, `d2dMst_isSpanningTree`, `d2dMst_min_weight`.
* Lemma 1 `\label{lem.path}` (L193–195): `uniquePath_tree`.
* Definition 3 `\label{def:distance-set}` (L199–201): `distanceSet`, `maxTreeDepth`.
* Definition 4 `\label{def:direct-parent}` (L203–207): `directParent`, `existsUnique_directParent`.
* Sec. III-B partition (L258, L285, L302): `leafWDs`, `interWDs`, `strictDescendants`,
  `distanceSet_eq_biUnion_children`, `strictDescendants_eq_biUnion_children`.

## Formalization Notes

* Example 1 (L133) writes `\psi(x)=1` for the weighted arithmetic average; the true reduce
  function is the identity `\psi(x)=x` (`weightedArithMean_eq_nomographic`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_00471

/-! ### Section II-A: Nomographic Function Computation via MapReduce -/

section MapReduce

variable {ι κ α : Type*}

/-- Nomographic function evaluation `\phi(f) = \psi(\sum_{n \in s} \varphi_n(f_n))`
from local map functions `\varphi` and global reduce function `\psi` (`\eqref{eq.nomo}`). -/
def nomographicEval (s : Finset ι) (φ : ι → α → ℂ) (ψ : ℂ → ℂ) (f : ι → α) : ℂ :=
  ψ (∑ n ∈ s, φ n (f n))

theorem nomographicEval_def (s : Finset ι) (φ : ι → α → ℂ) (ψ : ℂ → ℂ) (f : ι → α) :
    nomographicEval s φ ψ f = ψ (∑ n ∈ s, φ n (f n)) := by
  unfold nomographicEval; rfl

/-- Deterministic partially aggregated intermediate value (IVA) `a_k^{\mathrm{agg}}` computed at
wireless device `k` from its local dataset shard `shard k` (`Definition 1`). -/
def partiallyAggregatedIVA (shard : κ → Finset ι) (φ : ι → α → ℂ) (f : ι → α) (k : κ) : ℂ :=
  ∑ n ∈ shard k, φ n (f n)

theorem partiallyAggregatedIVA_def (shard : κ → Finset ι) (φ : ι → α → ℂ) (f : ι → α) (k : κ) :
    partiallyAggregatedIVA shard φ f k = ∑ n ∈ shard k, φ n (f n) := by
  unfold partiallyAggregatedIVA; rfl

/-- When the local dataset shards `{shard k}_{k \in devices}` partition the global dataset `s`,
summing the partially aggregated IVAs across all devices recovers the total map sum. -/
theorem sum_partiallyAggregatedIVA_eq [DecidableEq ι] {devices : Finset κ} {s : Finset ι}
    {shard : κ → Finset ι} (hdisj : (devices : Set κ).PairwiseDisjoint shard)
    (hcover : devices.biUnion shard = s) (φ : ι → α → ℂ) (f : ι → α) :
    ∑ k ∈ devices, partiallyAggregatedIVA shard φ f k = ∑ n ∈ s, φ n (f n) := by
  simp only [partiallyAggregatedIVA_def]
  rw [← Finset.sum_biUnion hdisj, hcover]

/-- Exact MapReduce factorization `\phi(f) = \psi(\sum_{k \in devices} a_k^{\mathrm{agg}})`. -/
theorem nomographicEval_eq_reduce_sum_partiallyAggregatedIVA [DecidableEq ι] {devices : Finset κ}
    {s : Finset ι} {shard : κ → Finset ι} (hdisj : (devices : Set κ).PairwiseDisjoint shard)
    (hcover : devices.biUnion shard = s) (φ : ι → α → ℂ) (ψ : ℂ → ℂ) (f : ι → α) :
    nomographicEval s φ ψ f = ψ (∑ k ∈ devices, partiallyAggregatedIVA shard φ f k) := by
  rw [nomographicEval_def, sum_partiallyAggregatedIVA_eq hdisj hcover]

/-- Example 1 (Weighted Arithmetic Average): `\sum_n \omega_n (d^T f_n)` is a nomographic
function with map functions `\varphi_n(f_n) = \omega_n (d^T f_n)` and identity reduce
function `\psi(x) = x`. -/
theorem weightedArithMean_eq_nomographic {F : Type*} [Fintype F] (s : Finset ι)
    (ω : ι → ℝ) (d : F → ℝ) (f : ι → F → ℝ) :
    ((∑ n ∈ s, ω n * (∑ j : F, d j * f n j) : ℝ) : ℂ) =
      nomographicEval s (fun n fn ↦ ((ω n * (∑ j : F, d j * fn j) : ℝ) : ℂ)) id f := by
  simp [nomographicEval_def]

/-- Example 1 (Weighted Geometric Average): for positive linear measurements `d^T f_n > 0`,
`\prod_n (d^T f_n)^{\omega_n}` is nomographic with `\varphi_n(f_n) = \omega_n \log(d^T f_n)`
and `\psi(x) = \exp(x)`. -/
theorem weightedGeomMean_eq_nomographic {F : Type*} [Fintype F] (s : Finset ι)
    (ω : ι → ℝ) (d : F → ℝ) (f : ι → F → ℝ)
    (hpos : ∀ n ∈ s, 0 < ∑ j : F, d j * f n j) :
    ((∏ n ∈ s, (∑ j : F, d j * f n j) ^ (ω n) : ℝ) : ℂ) =
      nomographicEval s
        (fun n fn ↦ ((ω n * Real.log (∑ j : F, d j * fn j) : ℝ) : ℂ)) Complex.exp f := by
  rw [nomographicEval_def, ← Complex.ofReal_sum, ← Complex.ofReal_exp]
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  rw [mul_comm, Real.rpow_def_of_pos (hpos n hn)]

end MapReduce

/-! ### Section II-B/C: Connected D2D Graph and Minimum Spanning Tree Construction -/

section MinimumSpanningTree

variable {V : Type*}

/-- Inverse D2D channel power gain `1 / ‖h_{u,v}‖^2` on undirected edges `s(u, v)`
for symmetric channel gains (`‖h_{u,v}‖ = ‖h_{v,u}‖`). -/
noncomputable def invGainEdgeWeight (h : V → V → ℂ)
    (hsym : ∀ u v, ‖h u v‖ = ‖h v u‖) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (‖h u v‖ ^ 2)⁻¹, fun u v ↦ by dsimp only; rw [hsym u v]⟩

@[simp]
theorem invGainEdgeWeight_mk (h : V → V → ℂ) (hsym : ∀ u v, ‖h u v‖ = ‖h v u‖) (u v : V) :
    invGainEdgeWeight h hsym s(u, v) = (‖h u v‖ ^ 2)⁻¹ := by
  unfold invGainEdgeWeight; rfl

/-- Minimum spanning tree edge set constructed by Kruskal's algorithm along a nondecreasing
edge-weight ordering `\tau` on a finite D2D graph `G` (`Section II-C`). -/
noncomputable def d2dMst (G : SimpleGraph V) [Fintype G.edgeSet] {m : ℕ}
    (τ : Fin m ≃ ↥G.edgeFinset) : Finset (Sym2 V) :=
  G.kruskalFinset τ

/-- For a connected D2D graph `G`, `d2dMst G \tau` is a spanning tree of `G` (`Definition 2`). -/
theorem d2dMst_isSpanningTree {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    {m : ℕ} (τ : Fin m ≃ ↥G.edgeFinset) :
    G.IsSpanningTree (d2dMst G τ : Set (Sym2 V)) := by
  unfold d2dMst
  exact hG.isSpanningTree_kruskalFinset τ

/-- Kruskal's minimum spanning tree theorem on the D2D graph `G` weighted by inverse channel
power gains `1 / ‖h_{u,v}‖^2`: when `\tau` orders edges by nondecreasing weight, `d2dMst G \tau`
has minimum total weight among all spanning trees of `G` (`Section II-C`). -/
theorem d2dMst_min_weight [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (h : V → V → ℂ) (hsym : ∀ u v, ‖h u v‖ = ‖h v u‖)
    {m : ℕ} {τ : Fin m ≃ ↥G.edgeFinset}
    (hτ : Monotone (fun i ↦ invGainEdgeWeight h hsym (τ i))) :
    G.IsSpanningTree (d2dMst G τ : Set (Sym2 V)) ∧
      (d2dMst G τ).card + 1 = Fintype.card V ∧
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree (T' : Set (Sym2 V)) →
        ∑ e ∈ d2dMst G τ, invGainEdgeWeight h hsym e ≤
          ∑ e ∈ T', invGainEdgeWeight h hsym e := by
  obtain ⟨hst, hcard, _, hmin⟩ := hG.kruskal_minimum_spanning_tree hτ
  exact ⟨hst, hcard, hmin⟩

end MinimumSpanningTree

/-! ### Section II-D: Path Uniqueness, Distance Layers, Direct Parent & Subtrees -/

section TreeBasics

variable {V : Type*}

/-- Lemma 1 (`\label{lem.path}`, Path Uniqueness): in any tree `T`, any two vertices `u` and `v`
are connected by a unique simple path. -/
theorem uniquePath_tree {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    ∃! p : T.Walk u v, p.IsPath :=
  hT.existsUnique_path u v

/-- Definition 4 (`\label{def:direct-parent}`, Direct Parent WD): for any source WD `i ≠ o`, its
unique direct parent `\pi(i)` in the rooted tree `(T, o)`. -/
noncomputable def directParent {T : SimpleGraph V} (hT : T.IsTree) (o i : V) : V :=
  hT.treeParent o i

end TreeBasics

section DistanceLayers

variable {V : Type*} [Fintype V]

/-- Definition 3 (`\label{def:distance-set}`, Distance-`\ell` set of WDs): the set
`\mathcal{K}_\ell` of vertices at tree distance `\ell` from the destination root `o`. -/
noncomputable def distanceSet (T : SimpleGraph V) (o : V) (ℓ : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ T.dist o v = ℓ

@[simp]
theorem mem_distanceSet_iff {T : SimpleGraph V} {o v : V} {ℓ : ℕ} :
    v ∈ distanceSet T o ℓ ↔ T.dist o v = ℓ := by
  classical
  simp [distanceSet]

/-- At `\ell = 0`, the distance-`0` set in a tree `T` is `{o}`. -/
@[simp]
theorem distanceSet_zero {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    distanceSet T o 0 = {o} := by
  ext v
  simp [hT.connected.dist_eq_zero_iff, eq_comm]

/-- Maximum hop length `L = \max_{v \in V} \mathrm{dist}_T(o, v)` from destination `o`. -/
noncomputable def maxTreeDepth (T : SimpleGraph V) (o : V) : ℕ :=
  Finset.univ.sup fun v ↦ T.dist o v

theorem maxTreeDepth_def (T : SimpleGraph V) (o : V) :
    maxTreeDepth T o = Finset.univ.sup fun v ↦ T.dist o v := by
  unfold maxTreeDepth; rfl

theorem dist_le_maxTreeDepth (T : SimpleGraph V) (o v : V) :
    T.dist o v ≤ maxTreeDepth T o :=
  Finset.le_sup (Finset.mem_univ v)

/-- Uniqueness of direct parent (`Definition 4`): for `i \in \mathcal{K}_\ell` with `\ell \ge 1`,
`\pi(i)` is the unique neighbor of `i` in `T` belonging to `\mathcal{K}_{\ell - 1}`. -/
theorem existsUnique_directParent {T : SimpleGraph V} (hT : T.IsTree) (o : V) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {i : V} (hi : i ∈ distanceSet T o ℓ) :
    ∃! w, T.Adj w i ∧ w ∈ distanceSet T o (ℓ - 1) := by
  rw [mem_distanceSet_iff] at hi
  have hio : i ≠ o := by
    rintro rfl
    rw [T.dist_self] at hi
    omega
  refine ⟨directParent hT o i, ?_, fun w ⟨hadj, hw⟩ ↦ ?_⟩
  · have hchild := hT.isChild_treeParent (o := o) hio
    have hdist := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    refine ⟨hchild.adj, ?_⟩
    rw [mem_distanceSet_iff]
    change T.dist o (hT.treeParent o i) = ℓ - 1
    omega
  · rw [mem_distanceSet_iff] at hw
    have hchild : hT.IsChild o w i :=
      (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hadj, by omega⟩
    exact ((hT.treeParent_eq_iff hio).mpr hchild).symm

/-- Distance-`\ell` set equals the union of the child sets of distance-`(\ell - 1)` WDs
(`Section III-B.3`). -/
theorem distanceSet_eq_biUnion_children [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (o : V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    distanceSet T o ℓ =
      (distanceSet T o (ℓ - 1)).biUnion (fun j ↦ hT.childrenFinset o j) := by
  ext i
  simp only [mem_distanceSet_iff, Finset.mem_biUnion, SimpleGraph.IsTree.mem_childrenFinset_iff,
    hT.isChild_iff_adj_and_dist_eq]
  constructor
  · intro hi
    obtain ⟨w, ⟨hadj, hw⟩, -⟩ := existsUnique_directParent hT o hℓ (mem_distanceSet_iff.mpr hi)
    rw [mem_distanceSet_iff] at hw
    exact ⟨w, hw, hadj, by omega⟩
  · rintro ⟨j, hj, -, hi⟩
    omega

end DistanceLayers

section SubtreePartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Leaf WDs `\mathcal{K}_{\mathrm{leaf}}`: source WDs `i \neq o` with no children in `(T, o)`
(equivalently, degree `1` in `T`). -/
noncomputable def leafWDs {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (o : V) :
    Finset V :=
  (Finset.univ.erase o).filter fun i ↦ hT.childrenFinset o i = ∅

/-- Intermediate WDs `\mathcal{K}_{\mathrm{inter}}`: source WDs `i \neq o` with at least one
child in `(T, o)` (equivalently, degree `> 1` in `T`). -/
noncomputable def interWDs {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (o : V) :
    Finset V :=
  (Finset.univ.erase o).filter fun i ↦ (hT.childrenFinset o i).Nonempty

@[simp]
theorem mem_leafWDs_iff {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] {o i : V} :
    i ∈ leafWDs hT o ↔ i ≠ o ∧ hT.childrenFinset o i = ∅ := by
  simp [leafWDs]

@[simp]
theorem mem_interWDs_iff {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] {o i : V} :
    i ∈ interWDs hT o ↔ i ≠ o ∧ (hT.childrenFinset o i).Nonempty := by
  simp [interWDs]

theorem leafWDs_union_interWDs {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (o : V) :
    leafWDs hT o ∪ interWDs hT o = Finset.univ.erase o := by
  ext i
  simp only [Finset.mem_union, mem_leafWDs_iff, mem_interWDs_iff, Finset.nonempty_iff_ne_empty,
    Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

theorem disjoint_leafWDs_interWDs {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (o : V) :
    Disjoint (leafWDs hT o) (interWDs hT o) := by
  rw [Finset.disjoint_left]
  intro i hleaf hinter
  rw [mem_leafWDs_iff] at hleaf
  rw [mem_interWDs_iff] at hinter
  exact hinter.2.ne_empty hleaf.2

/-- Strict descendants `\mathcal{N}_j^+` of WD `j` in the rooted tree `(T, o)`: all vertices
in the sector of `j` except `j` itself. -/
noncomputable def strictDescendants {T : SimpleGraph V} (hT : T.IsTree) (o j : V) : Finset V := by
  classical
  exact (Finset.univ.filter fun v ↦ hT.IsAncestor o j v).erase j

@[simp]
theorem mem_strictDescendants_iff {T : SimpleGraph V} (hT : T.IsTree) {o j v : V} :
    v ∈ strictDescendants hT o j ↔ hT.IsAncestor o j v ∧ v ≠ j := by
  classical
  simp [strictDescendants, and_comm]

/-- A leaf WD has no strict descendants (`\mathcal{N}_i^+ = \emptyset`). -/
theorem strictDescendants_eq_empty_of_mem_leafWDs {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] {o i : V} (hi : i ∈ leafWDs hT o) : strictDescendants hT o i = ∅ := by
  rw [mem_leafWDs_iff] at hi
  ext v
  simp only [mem_strictDescendants_iff, Finset.notMem_empty, iff_false, not_and]
  intro hanc hne
  have hsec : v ∈ hT.sector o i ∧ v ≠ i := ⟨hanc, hne⟩
  obtain ⟨c, ⟨hic, -⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := i) (v := v)).mp hsec
  have hc_mem : c ∈ hT.childrenFinset o i :=
    (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mpr hic
  rw [hi.2] at hc_mem
  exact Finset.notMem_empty c hc_mem

/-- Decomposition of `\mathcal{N}_j^+` into the disjoint union of subtrees `sector(c)` over all
children `c` of `j`. -/
theorem strictDescendants_eq_biUnion_children {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (o j : V) :
    strictDescendants hT o j =
      (hT.childrenFinset o j).biUnion (fun c ↦ insert c (strictDescendants hT o c)) := by
  ext v
  simp only [mem_strictDescendants_iff, Finset.mem_biUnion, Finset.mem_insert,
    SimpleGraph.IsTree.mem_childrenFinset_iff]
  change v ∈ hT.sector o j ∧ v ≠ j ↔ _
  rw [hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := j) (v := v)]
  constructor
  · rintro ⟨c, ⟨hjc, hvc⟩, -⟩
    refine ⟨c, hjc, ?_⟩
    by_cases hcv : v = c
    · exact Or.inl hcv
    · exact Or.inr ⟨hvc, hcv⟩
  · rintro ⟨c, hjc, hvc_eq | ⟨hvc, -⟩⟩
    · subst hvc_eq
      refine ⟨v, ⟨hjc, hT.isAncestor_refl o v⟩, fun c' ⟨hjc', hvc'⟩ ↦ ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hjc' hjc hne)
        hvc' (hT.isAncestor_refl o v)
    · refine ⟨c, ⟨hjc, hvc⟩, fun c' ⟨hjc', hvc'⟩ ↦ ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hjc' hjc hne) hvc' hvc

/-- Distinct children of `j` have pairwise disjoint subtrees
`insert c (strictDescendants hT o c)`. -/
theorem pairwiseDisjoint_child_subtrees {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (o j : V) :
    ((hT.childrenFinset o j : Set V)).PairwiseDisjoint
      (fun c ↦ insert c (strictDescendants hT o c)) := by
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Finset.mem_coe, SimpleGraph.IsTree.mem_childrenFinset_iff] at hc₁ hc₂
  have hv₁' : v ∈ hT.sector o c₁ := by
    rcases Finset.mem_insert.mp hv₁ with hv₁_eq | h
    · rw [hv₁_eq]
      exact hT.isAncestor_refl o c₁
    · exact ((mem_strictDescendants_iff hT).mp h).1
  have hv₂' : v ∈ hT.sector o c₂ := by
    rcases Finset.mem_insert.mp hv₂ with hv₂_eq | h
    · rw [hv₂_eq]
      exact hT.isAncestor_refl o c₂
    · exact ((mem_strictDescendants_iff hT).mp h).1
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hv₁' hv₂'

end SubtreePartitions

end Papers.arxiv_2105_00471
