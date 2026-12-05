module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SymmDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dynamic Weighted Matching Approximation

Core graph-theoretic definitions and foundational lemmas for `arXiv:2104.13098`
(*Fully-dynamic Weighted Matching Approximation in Practice*, Section 2 Preliminaries,
`main.tex:410-445` and Appendix B.1, `main.tex:1001-1006`).

## Main definitions

* `Papers.«arxiv-2104.13098».edgeSetWeight`: total weight of a finite set of undirected edges.
* `Papers.«arxiv-2104.13098».matchingWeight`: total weight of a subgraph / matching.
* `Papers.«arxiv-2104.13098».IsMaximumWeightMatching`: maximum weight matching predicate.
* `Papers.«arxiv-2104.13098».IsApproxMWM`: `α`-approximate maximum weight matching.
* `Papers.«arxiv-2104.13098».IsApproxMCM`: `α`-approximate maximum cardinality matching.
* `Papers.«arxiv-2104.13098».subgraphOfEdges`: support-tight subgraph determined by a simple graph
  `H ≤ G`.
* `Papers.«arxiv-2104.13098».symmDiffSubgraph`: support-tight symmetric difference `M ⊕ N` of two
  subgraphs of `G`.
* `Papers.«arxiv-2104.13098».IsWeightAugmentingPath`: weight-augmenting alternating path w.r.t.
  a matching `M`.
* `Papers.«arxiv-2104.13098».IsWeightAugmentingKPath`: weight-augmenting `k`-path (`k` edges
  outside `M`).
* `Papers.«arxiv-2104.13098».IsWeightAugmentingKCycle`: weight-augmenting alternating `k`-cycle
  (`k` edges outside `M`).
* `Papers.«arxiv-2104.13098».maxDegree`: maximum vertex degree `Δ` of a finite simple graph.

## Main results

* `Papers.«arxiv-2104.13098».exists_isMaximumWeightMatching`: every finite weighted graph has a
  maximum weight matching.
* `Papers.«arxiv-2104.13098».matchingWeight_symmDiffSubgraph`: weight change identity for
  `M ⊕ N`.
* `Papers.«arxiv-2104.13098».IsWeightAugmentingKPath.length_mem`: a weight-augmenting `k`-path
  has length `2k - 1`, `2k`, or `2k + 1` (`main.tex:435-436`, `1005`).
-/

public section

open scoped symmDiff
open SimpleGraph

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Edge-set weights and weighted matchings -/

/-- Total weight of a set of undirected edges `s : Set (Sym2 V)` (summing over its finite support;
used on finite graphs where `s` is finite). -/
noncomputable def edgeSetWeight (w : Sym2 V → ℝ) (s : Set (Sym2 V)) : ℝ :=
  ∑ᶠ e ∈ s, w e

/-- Total weight of the edge set of a subgraph `M : G.Subgraph`. -/
noncomputable def matchingWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph) : ℝ :=
  edgeSetWeight w M.edgeSet

theorem matchingWeight_eq_edgeSetWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph) :
    matchingWeight w M = edgeSetWeight w M.edgeSet := by
  rfl

theorem matchingWeight_congr_edgeSet {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {M₁ M₂ : G.Subgraph} (h : M₁.edgeSet = M₂.edgeSet) :
    matchingWeight w M₁ = matchingWeight w M₂ := by
  rw [matchingWeight_eq_edgeSetWeight, matchingWeight_eq_edgeSetWeight, h]

theorem edgeSetWeight_eq_sum_toFinset (w : Sym2 V → ℝ) {s : Set (Sym2 V)} (hs : s.Finite) :
    edgeSetWeight w s = ∑ e ∈ hs.toFinset, w e := by
  unfold edgeSetWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]

theorem edgeSetWeight_eq_sum_finset (w : Sym2 V → ℝ) (s : Finset (Sym2 V)) :
    edgeSetWeight w (s : Set (Sym2 V)) = ∑ e ∈ s, w e := by
  rw [edgeSetWeight_eq_sum_toFinset w s.finite_toSet]
  simp

theorem matchingWeight_eq_sum [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph) :
    matchingWeight w M = ∑ e ∈ (Set.toFinite M.edgeSet).toFinset, w e :=
  edgeSetWeight_eq_sum_toFinset w (Set.toFinite M.edgeSet)

@[simp]
theorem edgeSetWeight_empty (w : Sym2 V → ℝ) : edgeSetWeight w ∅ = 0 := by
  simp [edgeSetWeight]

@[simp]
theorem matchingWeight_bot {G : SimpleGraph V} (w : Sym2 V → ℝ) :
    matchingWeight w (⊥ : G.Subgraph) = 0 := by
  simp [matchingWeight]

theorem edgeSetWeight_singleton (w : Sym2 V → ℝ) (e : Sym2 V) :
    edgeSetWeight w {e} = w e := by
  rw [edgeSetWeight_eq_sum_toFinset w (Set.finite_singleton e)]
  simp

theorem edgeSetWeight_union_disjoint (w : Sym2 V → ℝ) {s t : Set (Sym2 V)}
    (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t) :
    edgeSetWeight w (s ∪ t) = edgeSetWeight w s + edgeSetWeight w t := by
  classical
  rw [edgeSetWeight_eq_sum_toFinset w (hs.union ht),
    edgeSetWeight_eq_sum_toFinset w hs, edgeSetWeight_eq_sum_toFinset w ht]
  have hU : (hs.union ht).toFinset = hs.toFinset ∪ ht.toFinset := by
    ext x; simp
  have hD : Disjoint hs.toFinset ht.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    exact Set.disjoint_left.mp hd (hs.mem_toFinset.mp hxs) (ht.mem_toFinset.mp hxt)
  rw [hU, Finset.sum_union hD]

theorem edgeSetWeight_nonneg {w : Sym2 V → ℝ} {s : Set (Sym2 V)}
    (hs : s.Finite) (hw : ∀ e ∈ s, 0 ≤ w e) :
    0 ≤ edgeSetWeight w s := by
  rw [edgeSetWeight_eq_sum_toFinset w hs]
  exact Finset.sum_nonneg fun e he ↦ hw e (hs.mem_toFinset.mp he)

theorem edgeSetWeight_mono {w : Sym2 V → ℝ} {s t : Set (Sym2 V)}
    (ht : t.Finite) (hst : s ⊆ t) (hw : ∀ e ∈ t, 0 ≤ w e) :
    edgeSetWeight w s ≤ edgeSetWeight w t := by
  have hs : s.Finite := ht.subset hst
  rw [edgeSetWeight_eq_sum_toFinset w hs, edgeSetWeight_eq_sum_toFinset w ht]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e he _ ↦ ?_)
  · exact ht.mem_toFinset.mpr (hst (hs.mem_toFinset.mp he))
  · exact hw e (ht.mem_toFinset.mp he)

theorem matchingWeight_nonneg [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (M : G.Subgraph) :
    0 ≤ matchingWeight w M :=
  edgeSetWeight_nonneg (Set.toFinite M.edgeSet) fun e he ↦ hw e (M.edgeSet_subset he)

theorem edgeSetWeight_sdiff_add_inter (w : Sym2 V → ℝ) {s t : Set (Sym2 V)}
    (hs : s.Finite) :
    edgeSetWeight w (s \ t) + edgeSetWeight w (s ∩ t) = edgeSetWeight w s := by
  have hd : Disjoint (s \ t) (s ∩ t) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  rw [← edgeSetWeight_union_disjoint w hs.sdiff (hs.inter_of_left t) hd,
    Set.sdiff_union_inter]

theorem edgeSetWeight_symmDiff (w : Sym2 V → ℝ) {s t : Set (Sym2 V)}
    (hs : s.Finite) (ht : t.Finite) :
    edgeSetWeight w (s ∆ t) =
      edgeSetWeight w s - edgeSetWeight w (s ∩ t) + edgeSetWeight w (t \ s) := by
  have h1 : s ∆ t = (s \ t) ∪ (t \ s) := rfl
  rw [h1, edgeSetWeight_union_disjoint w hs.sdiff ht.sdiff disjoint_sdiff_sdiff]
  have h2 := edgeSetWeight_sdiff_add_inter w (t := t) hs
  linarith

theorem edgeSetWeight_symmDiff_sub (w : Sym2 V → ℝ) {s t : Set (Sym2 V)}
    (hs : s.Finite) (ht : t.Finite) :
    edgeSetWeight w (s ∆ t) - edgeSetWeight w s =
      edgeSetWeight w (t \ s) - edgeSetWeight w (s ∩ t) := by
  rw [edgeSetWeight_symmDiff w hs ht]
  ring

/-- `M` is a maximum weight matching of `G` with respect to edge weights `w` (`main.tex:424`). -/
structure IsMaximumWeightMatching {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph) :
    Prop where
  /-- `M` is a valid matching of `G`. -/
  isMatching : M.IsMatching
  /-- Every matching `M'` of `G` has weight at most that of `M`. -/
  maximum : ∀ M' : G.Subgraph, M'.IsMatching → matchingWeight w M' ≤ matchingWeight w M

/-- `M` is an `α`-approximate maximum weight matching of `G`: every matching `M'` satisfies
`w(M') ≤ α * w(M)` (equivalently `w(M) ≥ w(M*)/α` for `α > 0`, `main.tex:425`). -/
structure IsApproxMWM {G : SimpleGraph V} (w : Sym2 V → ℝ) (α : ℝ) (M : G.Subgraph) : Prop where
  /-- `M` is a valid matching of `G`. -/
  isMatching : M.IsMatching
  /-- Every matching `M'` has weight at most `α * w(M)`. -/
  approx : ∀ M' : G.Subgraph, M'.IsMatching → matchingWeight w M' ≤ α * matchingWeight w M

/-- `M` is an `α`-approximate maximum cardinality matching of `G`: every matching `M'` satisfies
`|M'| ≤ α * |M|` (`main.tex:425`, `583`). -/
structure IsApproxMCM {G : SimpleGraph V} (α : ℝ) (M : G.Subgraph) : Prop where
  /-- `M` is a valid matching of `G`. -/
  isMatching : M.IsMatching
  /-- Every matching `M'` has cardinality at most `α * |M|`. -/
  approx : ∀ M' : G.Subgraph, M'.IsMatching → (M'.edgeSet.ncard : ℝ) ≤ α * (M.edgeSet.ncard : ℝ)

theorem isApproxMWM_iff_maximum {G : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    {M Mopt : G.Subgraph} (hopt : IsMaximumWeightMatching w Mopt) :
    IsApproxMWM w α M ↔ M.IsMatching ∧ matchingWeight w Mopt ≤ α * matchingWeight w M := by
  constructor
  · intro h
    exact ⟨h.isMatching, h.approx Mopt hopt.isMatching⟩
  · rintro ⟨hM, hle⟩
    exact ⟨hM, fun M' hM' ↦ (hopt.maximum M' hM').trans hle⟩

theorem isApproxMWM_div_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ} (hα : 0 < α)
    {M Mopt : G.Subgraph} (hopt : IsMaximumWeightMatching w Mopt) :
    IsApproxMWM w α M ↔ M.IsMatching ∧ matchingWeight w Mopt / α ≤ matchingWeight w M := by
  rw [isApproxMWM_iff_maximum hopt, div_le_iff₀ hα, mul_comm]

/-- Every finite weighted simple graph admits a maximum weight matching. -/
theorem exists_isMaximumWeightMatching [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ M : G.Subgraph, IsMaximumWeightMatching w M := by
  classical
  have := Fintype.ofFinite G.Subgraph
  have hbot : (⊥ : G.Subgraph) ∈ Finset.univ.filter (fun M : G.Subgraph ↦ M.IsMatching) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    exact (Set.notMem_empty v hv).elim
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M : G.Subgraph ↦ M.IsMatching)
    (fun M ↦ matchingWeight w M) ⟨⊥, hbot⟩
  exact ⟨M, (Finset.mem_filter.mp hM).2,
    fun M' hM' ↦ hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

/-! ### Support-tight subgraphs and symmetric difference -/

/-- The support-tight subgraph of `G` whose edges are those of `H` (for `H ≤ G`) and whose vertex
set is `H.support` (the endpoints of edges of `H`, with no isolated vertices). -/
def subgraphOfEdges (G : SimpleGraph V) (H : SimpleGraph V) (hH : H ≤ G) : G.Subgraph where
  verts := H.support
  Adj := H.Adj
  adj_sub h := hH h
  edge_vert h := ⟨_, h⟩
  symm := H.symm

@[simp]
theorem subgraphOfEdges_adj {G H : SimpleGraph V} (hH : H ≤ G) {u v : V} :
    (subgraphOfEdges G H hH).Adj u v ↔ H.Adj u v := by
  rfl

@[simp]
theorem subgraphOfEdges_verts {G H : SimpleGraph V} (hH : H ≤ G) :
    (subgraphOfEdges G H hH).verts = H.support := by
  rfl

@[simp]
theorem subgraphOfEdges_edgeSet {G H : SimpleGraph V} (hH : H ≤ G) :
    (subgraphOfEdges G H hH).edgeSet = H.edgeSet := by
  rfl

@[simp]
theorem subgraphOfEdges_spanningCoe {G H : SimpleGraph V} (hH : H ≤ G) :
    (subgraphOfEdges G H hH).spanningCoe = H := by
  ext u v
  rfl

/-- `subgraphOfEdges G H hH` is a matching iff every vertex has at most one neighbor in `H`. -/
theorem isMatching_subgraphOfEdges_iff {G H : SimpleGraph V} (hH : H ≤ G) :
    (subgraphOfEdges G H hH).IsMatching ↔ ∀ u v w : V, H.Adj u v → H.Adj u w → v = w := by
  constructor
  · intro hM u v w huv huw
    exact hM.eq_of_adj_left huv huw
  · intro huniq v hv
    obtain ⟨w, hvw⟩ := hv
    exact ⟨w, hvw, fun y hvy ↦ huniq v y w hvy hvw⟩

/-- Support-tight symmetric difference `M ⊕ N` of two subgraphs `M, N` of `G`: its edge set is
`M.edgeSet ∆ N.edgeSet` and its vertices are exactly the endpoints of those edges. -/
def symmDiffSubgraph {G : SimpleGraph V} (M N : G.Subgraph) : G.Subgraph :=
  subgraphOfEdges G (M.spanningCoe ∆ N.spanningCoe)
    (symmDiff_le_sup.trans (sup_le M.spanningCoe_le N.spanningCoe_le))

@[simp]
theorem symmDiffSubgraph_adj {G : SimpleGraph V} (M N : G.Subgraph) {u v : V} :
    (symmDiffSubgraph M N).Adj u v ↔
      (M.Adj u v ∧ ¬N.Adj u v) ∨ (N.Adj u v ∧ ¬M.Adj u v) := by
  simp [symmDiffSubgraph, SimpleGraph.symmDiff_adj]

@[simp]
theorem symmDiffSubgraph_edgeSet {G : SimpleGraph V} (M N : G.Subgraph) :
    (symmDiffSubgraph M N).edgeSet = M.edgeSet ∆ N.edgeSet := by
  rw [symmDiffSubgraph, subgraphOfEdges_edgeSet, SimpleGraph.edgeSet_symmDiff]
  simp [Subgraph.edgeSet_spanningCoe]

theorem isMatching_symmDiffSubgraph_iff {G : SimpleGraph V} {M N : G.Subgraph} :
    (symmDiffSubgraph M N).IsMatching ↔
      ∀ u v w : V, (M.spanningCoe ∆ N.spanningCoe).Adj u v →
        (M.spanningCoe ∆ N.spanningCoe).Adj u w → v = w :=
  isMatching_subgraphOfEdges_iff _

theorem symmDiffSubgraph_comm {G : SimpleGraph V} (M N : G.Subgraph) :
    symmDiffSubgraph M N = symmDiffSubgraph N M := by
  apply Subgraph.ext
  · ext v
    simp only [symmDiffSubgraph, subgraphOfEdges_verts, SimpleGraph.mem_support,
      SimpleGraph.symmDiff_adj]
    constructor <;> rintro ⟨w, h | h⟩ <;> exact ⟨w, by tauto⟩
  · ext u v
    simp only [symmDiffSubgraph_adj]
    tauto

theorem matchingWeight_symmDiffSubgraph [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (M N : G.Subgraph) :
    matchingWeight w (symmDiffSubgraph M N) - matchingWeight w M =
      edgeSetWeight w (N.edgeSet \ M.edgeSet) - edgeSetWeight w (M.edgeSet ∩ N.edgeSet) := by
  unfold matchingWeight
  rw [symmDiffSubgraph_edgeSet]
  exact edgeSetWeight_symmDiff_sub w (Set.toFinite M.edgeSet) (Set.toFinite N.edgeSet)

theorem matchingWeight_symmDiffSubgraph_gt_iff [Finite V] {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (M N : G.Subgraph) :
    matchingWeight w M < matchingWeight w (symmDiffSubgraph M N) ↔
      edgeSetWeight w (M.edgeSet ∩ N.edgeSet) < edgeSetWeight w (N.edgeSet \ M.edgeSet) := by
  have h := matchingWeight_symmDiffSubgraph w M N
  constructor <;> intro hlt <;> linarith

/-- Equivalence between a matching subgraph and a set of pairwise disjoint edges in `G`. -/
theorem isMatching_of_symmDiff_path {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hu : (∀ w, p.toSubgraph.Adj u w → ¬M.Adj u w) → u ∉ M.verts)
    (hv : (∀ w, p.toSubgraph.Adj v w → ¬M.Adj v w) → v ∉ M.verts) :
    (symmDiffSubgraph M p.toSubgraph).IsMatching := by
  rw [symmDiffSubgraph, isMatching_subgraphOfEdges_iff]
  intro x y z hxy hxz
  rw [SimpleGraph.symmDiff_adj] at hxy hxz
  simp only [Subgraph.spanningCoe_adj] at hxy hxz
  by_contra hyz
  rcases hxy with ⟨hMxy, hnpxy⟩ | ⟨hpxy, hnMxy⟩ <;>
    rcases hxz with ⟨hMxz, hnpxz⟩ | ⟨hpxz, hnMxz⟩
  · exact hyz (hM.eq_of_adj_left hMxy hMxz)
  · have hxu : x ≠ u := by
      rintro rfl
      have hno : ∀ w, p.toSubgraph.Adj x w → ¬M.Adj x w := by
        intro w hxw
        by_cases hwy : w = z
        · subst hwy; exact hnMxz
        · intro hMw
          have := hM.eq_of_adj_left hMw hMxy
          subst this
          exact hnpxy hxw
      exact hu hno (M.edge_vert hMxy)
    have hxv : x ≠ v := by
      rintro rfl
      have hno : ∀ w, p.toSubgraph.Adj x w → ¬M.Adj x w := by
        intro w hxw
        by_cases hwy : w = z
        · subst hwy; exact hnMxz
        · intro hMw
          have := hM.eq_of_adj_left hMw hMxy
          subst this
          exact hnpxy hxw
      exact hv hno (M.edge_vert hMxy)
    obtain ⟨b, hbz, hpxb⟩ := hp.exists_ne_adj_toSubgraph hxu hxv hpxz
    have hMxb : M.Adj x b := (halt hbz hpxb hpxz).mpr hnMxz
    have hby : b = y := hM.eq_of_adj_left hMxb hMxy
    exact hnpxy (hby ▸ hpxb)
  · have hxu : x ≠ u := by
      rintro rfl
      have hno : ∀ w, p.toSubgraph.Adj x w → ¬M.Adj x w := by
        intro w hxw
        by_cases hwy : w = y
        · subst hwy; exact hnMxy
        · intro hMw
          have := hM.eq_of_adj_left hMw hMxz
          subst this
          exact hnpxz hxw
      exact hu hno (M.edge_vert hMxz)
    have hxv : x ≠ v := by
      rintro rfl
      have hno : ∀ w, p.toSubgraph.Adj x w → ¬M.Adj x w := by
        intro w hxw
        by_cases hwy : w = y
        · subst hwy; exact hnMxy
        · intro hMw
          have := hM.eq_of_adj_left hMw hMxz
          subst this
          exact hnpxz hxw
      exact hv hno (M.edge_vert hMxz)
    obtain ⟨b, hby, hpxb⟩ := hp.exists_ne_adj_toSubgraph hxu hxv hpxy
    have hMxb : M.Adj x b := (halt hby hpxb hpxy).mpr hnMxy
    have hbz : b = z := hM.eq_of_adj_left hMxb hMxz
    exact hnpxz (hbz ▸ hpxb)
  · exact hnMxy ((halt hyz hpxy hpxz).mpr hnMxz)

/-- Symmetric difference of a matching with an alternating cycle is always a matching. -/
theorem isMatching_of_symmDiff_cycle {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (halt : c.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    (symmDiffSubgraph M c.toSubgraph).IsMatching := by
  have hcyc : c.toSubgraph.spanningCoe.IsCycles := hc.isCycles_spanningCoe_toSubgraph
  rw [symmDiffSubgraph, isMatching_subgraphOfEdges_iff]
  intro x y z hxy hxz
  rw [SimpleGraph.symmDiff_adj] at hxy hxz
  simp only [Subgraph.spanningCoe_adj] at hxy hxz
  by_contra hyz
  rcases hxy with ⟨hMxy, hncxy⟩ | ⟨hcxy, hnMxy⟩ <;>
    rcases hxz with ⟨hMxz, hncxz⟩ | ⟨hcxz, hnMxz⟩
  · exact hyz (hM.eq_of_adj_left hMxy hMxz)
  · obtain ⟨b, hzb, hcxb⟩ := hcyc.other_adj_of_adj hcxz
    have hMxb : M.Adj x b := (halt hzb.symm hcxb hcxz).mpr hnMxz
    have hby : b = y := hM.eq_of_adj_left hMxb hMxy
    exact hncxy (hby ▸ hcxb)
  · obtain ⟨b, hyb, hcxb⟩ := hcyc.other_adj_of_adj hcxy
    have hMxb : M.Adj x b := (halt hyb.symm hcxb hcxy).mpr hnMxy
    have hbz : b = z := hM.eq_of_adj_left hMxb hMxz
    exact hncxz (hbz ▸ hcxb)
  · exact hnMxy ((halt hyz hcxy hcxz).mpr hnMxz)

/-! ### Weight-augmenting paths and cycles (`main.tex:431-436`, `1001-1006`) -/

/-- A *weight-augmenting path* `p` with respect to a matching `M` (`main.tex:431-433`, `1001-1003`):
a cycle-free alternating path whose symmetric difference `M ⊕ p` is a valid matching with strictly
greater total weight than `M`. -/
structure IsWeightAugmentingPath {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph)
    {u v : V} (p : G.Walk u v) : Prop where
  /-- `p` is a simple (cycle-free) path. -/
  isPath : p.IsPath
  /-- `p` is non-empty (has at least one edge). -/
  not_nil : ¬p.Nil
  /-- The edges of `p` alternate between edges in `M` and edges outside `M`. -/
  isAlternating : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe
  /-- Resolving `p` via symmetric difference `M ⊕ p` produces a valid matching. -/
  symmDiff_isMatching : (symmDiffSubgraph M p.toSubgraph).IsMatching
  /-- Resolving `p` strictly increases the total matching weight: `w(M ⊕ p) > w(M)`. -/
  weight_lt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M p.toSubgraph)

/-- A *weight-augmenting `k`-path* with respect to `M` (`main.tex:434`, `1004`): a weight-augmenting
path having exactly `k` edges outside `M`. -/
structure IsWeightAugmentingKPath {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph)
    (k : ℕ) {u v : V} (p : G.Walk u v) : Prop extends IsWeightAugmentingPath w M p where
  /-- `p` contains exactly `k` edges outside `M`. -/
  card_nonMatching : (p.toSubgraph.edgeSet \ M.edgeSet).ncard = k

/-- Existence of a weight-augmenting `k`-path with respect to `M`. -/
def HasWeightAugmentingKPath {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph)
    (k : ℕ) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), IsWeightAugmentingKPath w M k p

theorem hasWeightAugmentingKPath_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {M : G.Subgraph}
    {k : ℕ} :
    HasWeightAugmentingKPath w M k ↔
      ∃ (u v : V) (p : G.Walk u v), IsWeightAugmentingKPath w M k p := by
  rfl

/-- A *weight-augmenting `k`-cycle* with respect to `M`: an alternating even simple cycle `c` with
exactly `k` edges outside `M` whose symmetric difference `M ⊕ c` has strictly greater weight than
`M`. Ruling out both short weight-augmenting paths and short weight-augmenting cycles gives the
sharp Drake–Hougardy / Pothen et al. bound. -/
structure IsWeightAugmentingKCycle {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph)
    (k : ℕ) {u : V} (c : G.Walk u u) : Prop where
  /-- `c` is a simple cycle. -/
  isCycle : c.IsCycle
  /-- The edges of `c` alternate between edges in `M` and edges outside `M`. -/
  isAlternating : c.toSubgraph.spanningCoe.IsAlternating M.spanningCoe
  /-- Resolving `c` via symmetric difference `M ⊕ c` produces a valid matching. -/
  symmDiff_isMatching : (symmDiffSubgraph M c.toSubgraph).IsMatching
  /-- Resolving `c` strictly increases the total matching weight: `w(M ⊕ c) > w(M)`. -/
  weight_lt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M c.toSubgraph)
  /-- `c` contains exactly `k` edges outside `M`. -/
  card_nonMatching : (c.toSubgraph.edgeSet \ M.edgeSet).ncard = k

/-- Existence of a weight-augmenting `k`-cycle with respect to `M`. -/
def HasWeightAugmentingKCycle {G : SimpleGraph V} (w : Sym2 V → ℝ) (M : G.Subgraph)
    (k : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), IsWeightAugmentingKCycle w M k c

theorem hasWeightAugmentingKCycle_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {M : G.Subgraph}
    {k : ℕ} :
    HasWeightAugmentingKCycle w M k ↔
      ∃ (u : V) (c : G.Walk u u), IsWeightAugmentingKCycle w M k c := by
  rfl

/-! ### Length characterization of alternating paths (`main.tex:435-436`, `1005`) -/

private lemma alternating_list_counts_bool {α : Type*} (p : α → Bool) :
    ∀ (l : List α),
      (∀ i (hi : i + 1 < l.length), p l[i] = !p l[i + 1]) →
      ∀ (hx : l ≠ []),
        ((l.countP p : ℤ) - (l.countP (fun y ↦ !p y) : ℤ) = 0 ∨
         (p (l.head hx) = true ∧ (l.countP p : ℤ) - (l.countP (fun y ↦ !p y) : ℤ) = 1) ∨
         (p (l.head hx) = false ∧ (l.countP p : ℤ) - (l.countP (fun y ↦ !p y) : ℤ) = -1))
  | [], _, hx => (hx rfl).elim
  | [hd], _, _ => by
    cases h : p hd <;> simp [h]
  | hd :: hd2 :: tl2, hl, _ => by
    have h12 : p hd = !p hd2 := hl 0 (by simp)
    have htl : ∀ i (hi : i + 1 < (hd2 :: tl2).length),
        p (hd2 :: tl2)[i] = !p (hd2 :: tl2)[i + 1] :=
      fun i hi ↦ hl (i + 1) (by simpa using hi)
    have hsub := alternating_list_counts_bool p (hd2 :: tl2) htl (by simp)
    simp only [List.head_cons] at hsub ⊢
    have hc1 : (hd :: hd2 :: tl2).countP p =
        (hd2 :: tl2).countP p + if p hd then 1 else 0 := List.countP_cons
    have hc2 : (hd :: hd2 :: tl2).countP (fun y ↦ !p y) =
        (hd2 :: tl2).countP (fun y ↦ !p y) + if !p hd then 1 else 0 := List.countP_cons
    rw [hc1, hc2]
    cases hhd : p hd
    · have hhd2 : p hd2 = true := by cases hp2 : p hd2 <;> simp_all
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add,
        Nat.cast_one]
      rcases hsub with h0 | ⟨_, hp1⟩ | ⟨hf2, _⟩
      · right; right; exact ⟨trivial, by omega⟩
      · left; omega
      · simp [hhd2] at hf2
    · have hhd2 : p hd2 = false := by cases hp2 : p hd2 <;> simp_all
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add,
        Nat.cast_one]
      rcases hsub with h0 | ⟨ht2, _⟩ | ⟨_, hm1⟩
      · right; left; exact ⟨trivial, by omega⟩
      · simp [hhd2] at ht2
      · left; omega

private lemma countP_add_countP_not {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x ↦ !p x) = l.length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p hd <;> simp <;> omega

/-- For a simple path alternating with respect to `M`, the number of `M`-edges and non-`M`-edges
differ by at most `1`, so a weight-augmenting `k`-path has length `2k - 1`, `2k`, or `2k + 1`
(`main.tex:435-436`, `1005`). -/
theorem IsWeightAugmentingKPath.length_mem {G : SimpleGraph V} {w : Sym2 V → ℝ} {M : G.Subgraph}
    {k : ℕ} {u v : V} {p : G.Walk u v} (hp : IsWeightAugmentingKPath w M k p) :
    p.length = 2 * k - 1 ∨ p.length = 2 * k ∨ p.length = 2 * k + 1 := by
  classical
  let q : Sym2 V → Bool := fun e ↦ decide (e ∈ M.edgeSet)
  have hnodup : p.edges.Nodup := hp.isPath.edges_nodup
  have hlen : p.edges.length = p.length := p.length_edges
  have halt_edges : ∀ i (hi : i + 1 < p.edges.length), q p.edges[i] = !q p.edges[i + 1] := by
    intro i hi
    have hi' : i + 1 < p.length := hlen ▸ hi
    have h1 : p.edges[i] = s(p.getVert i, p.getVert (i + 1)) :=
      Walk.getElem_edges (p := p) (i := i) (by omega)
    have h2 : p.edges[i + 1] = s(p.getVert (i + 1), p.getVert (i + 2)) :=
      Walk.getElem_edges (p := p) (i := i + 1) (by omega)
    have hadj1 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert i) :=
      (p.adj_toSubgraph_iff_mem_edges.mpr (h1 ▸ List.getElem_mem _)).symm
    have hadj2 : p.toSubgraph.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
      p.adj_toSubgraph_iff_mem_edges.mpr (h2 ▸ List.getElem_mem _)
    have hne : p.getVert i ≠ p.getVert (i + 2) := by
      intro heq
      have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
      omega
    have ha := hp.isAlternating hne hadj1 hadj2
    simp only [Subgraph.spanningCoe_adj] at ha
    have hiff : p.edges[i] ∈ M.edgeSet ↔ p.edges[i + 1] ∉ M.edgeSet := by
      rw [h1, h2]
      simp only [Subgraph.mem_edgeSet]
      rw [Subgraph.adj_comm]
      exact ha
    simp only [q]
    by_cases hmem : p.edges[i] ∈ M.edgeSet
    · simp [hmem, hiff.mp hmem]
    · have hmem2 : p.edges[i + 1] ∈ M.edgeSet := by tauto
      simp [hmem, hmem2]
  have hne_edges : p.edges ≠ [] := by
    intro h
    have : p.length = 0 := by rw [← hlen, h]; rfl
    exact hp.not_nil (Walk.length_eq_zero_iff.mp this)
  have hdiff := alternating_list_counts_bool q p.edges halt_edges hne_edges
  have hsum := countP_add_countP_not q p.edges
  have hnonM : p.edges.countP (fun e ↦ !q e) = k := by
    have hset : p.toSubgraph.edgeSet \ M.edgeSet =
        ((p.edges.filter (fun e ↦ !q e)).toFinset : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [q, Set.mem_sdiff, Subgraph.mem_edgeSet, p.adj_toSubgraph_iff_mem_edges,
          Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not]
    rw [← hp.card_nonMatching, hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (hnodup.filter _), List.countP_eq_length_filter]
  rw [hnonM] at hdiff hsum
  rcases hdiff with h0 | ⟨_, h1⟩ | ⟨_, hm1⟩ <;> omega

/-- Every weight-augmenting `k`-path on a non-negatively weighted graph has `k ≥ 1`. -/
theorem IsWeightAugmentingKPath.one_le [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M : G.Subgraph} {k : ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsWeightAugmentingKPath w M k p) :
    1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  have hcard : (p.toSubgraph.edgeSet \ M.edgeSet).ncard = 0 := hk0 ▸ hp.card_nonMatching
  have hempty : p.toSubgraph.edgeSet \ M.edgeSet = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hcard
  have hlt := (matchingWeight_symmDiffSubgraph_gt_iff w M p.toSubgraph).mp hp.weight_lt
  rw [hempty, edgeSetWeight_empty] at hlt
  have hnn : 0 ≤ edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) :=
    edgeSetWeight_nonneg (Set.toFinite _) fun e he ↦ hw e (M.edgeSet_subset he.1)
  linarith

/-! ### Maximum degree `Δ` -/

/-- Maximum vertex degree `Δ(G)` of a finite simple graph (`main.tex:444`). -/
def maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v ↦ G.degree v

theorem degree_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ maxDegree G :=
  Finset.le_sup (f := fun x ↦ G.degree x) (Finset.mem_univ v)

theorem maxDegree_le_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} :
    maxDegree G ≤ Δ ↔ ∀ v : V, G.degree v ≤ Δ := by
  simp [maxDegree]

end Papers.arxiv_2104_13098
