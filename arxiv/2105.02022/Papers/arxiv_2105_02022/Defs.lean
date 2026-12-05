module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Tobias Heuer, Peter
   Sanders, Christian Schulz, Daniel Seemaier, "Deep Multilevel Graph Partitioning",
   arXiv:2105.02022, https://arxiv.org/abs/2105.02022. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Deep Multilevel Graph Partitioning

Core mathematical definitions from Section 2 (`sec:preliminaries`) and Section 3 (`sec:deep_mgp`)
of Gottesbüren, Heuer, Sanders, Schulz, and Seemaier, *Deep Multilevel Graph Partitioning*
(`arXiv:2105.02022`):

## Main definitions

- `WeightedGraph`: Undirected weighted graph `G = (V, E, c, ω)` built on `SimpleGraph V` with
  strictly positive integer node weights `c : V → ℕ` and edge weights `ω : Sym2 V → ℕ`.
- `WeightedGraph.ofSimpleGraph`, `WeightedGraph.induce`: Unit-weighted graphs and induced subgraphs.
- `Partition`: `k`-way vertex partition `Π = {V_1, ..., V_k}` with block weights, edge cut
  `cut(Π) = ∑_{i < j} ω(E_{ij})`, boundary nodes, traditional balance bound `L_k`, and relaxed
  balance bound `L_{max, k}`.
- `Clustering`, `WeightedGraph.contract`, `Partition.project`: Surjective vertex clusterings,
  graph contraction, and partition projection from coarse to fine graphs.
- `ceilPow2`, `floorPow2`, `IsPowTwo`: Power-of-two rounding operations used in Deep MGP.

## Main results

- `Partition.sum_blockWeight`: Block weights sum to total node weight `c(V)`.
- `Partition.cut_eq_sum_cutEdges`: Equivalence of `∑_{i < j} ω(E_{ij})` and the sum over cut edges.
- `WeightedGraph.contract_totalNodeWeight`, `Partition.project_blockWeight`,
  `Partition.project_cut`, `Partition.project_isTraditionallyBalanced_iff`: Projection preserves
  block weights, edge cuts, and traditional `L_k`-balance (`main.tex:445-446, 535-538`).
- `Partition.project_overload_le`: When projecting an `L_{max, k}`-balanced coarse partition to a
  finer graph, the overload per block is bounded by the difference of maximum node weights
  (`main.tex:800-804`).
-/

public section

namespace Papers.arxiv_2105_02022

/-! ### Power-of-two rounding helpers -/

/-- Predicate asserting that `n` is a power of two (`n = 2 ^ r` for some `r : ℕ`). -/
def IsPowTwo (n : ℕ) : Prop :=
  ∃ r : ℕ, n = 2 ^ r

/-- Characterization of `IsPowTwo n` as `∃ r, n = 2 ^ r`. -/
theorem isPowTwo_iff (n : ℕ) : IsPowTwo n ↔ ∃ r : ℕ, n = 2 ^ r := by
  unfold IsPowTwo; rfl

/-- Multiplying a power of two by `2` yields a power of two. -/
theorem isPowTwo_two_mul {n : ℕ} (hn : IsPowTwo n) : IsPowTwo (2 * n) := by
  rcases hn with ⟨r, rfl⟩
  exact ⟨r + 1, by rw [pow_succ']⟩

/-- Multiplying a power of two by `4` yields a power of two. -/
theorem isPowTwo_four_mul {n : ℕ} (hn : IsPowTwo n) : IsPowTwo (4 * n) := by
  rcases hn with ⟨r, rfl⟩
  exact ⟨r + 2, by ring⟩

/-- If `a` and `b` are powers of two with `a < b`, then `2 * a ≤ b`. -/
theorem isPowTwo_two_mul_le_of_lt {a b : ℕ} (ha : IsPowTwo a) (hb : IsPowTwo b) (hlt : a < b) :
    2 * a ≤ b := by
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨s, rfl⟩
  have hrs : r < s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  calc 2 * 2 ^ r = 2 ^ (r + 1) := (pow_succ' 2 r).symm
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hrs

/-- `ceilPow2 m C` is `ceil₂(m / C)`, the smallest power of two at least `m / C`
(for `C ≥ 1`, `main.tex:643`). -/
def ceilPow2 (m C : ℕ) : ℕ :=
  2 ^ Nat.clog 2 ((m + C - 1) / C)

/-- `floorPow2 k` is `floor₂(k)`, the largest power of two at most `k` (`main.tex:784`). -/
def floorPow2 (k : ℕ) : ℕ :=
  2 ^ Nat.log 2 k

/-- Every `2 ^ r` satisfies `IsPowTwo`. -/
theorem isPowTwo_pow (r : ℕ) : IsPowTwo (2 ^ r) :=
  ⟨r, rfl⟩

/-- Every power of two is strictly positive. -/
theorem isPowTwo_pos {n : ℕ} (hn : IsPowTwo n) : 0 < n := by
  rcases hn with ⟨r, rfl⟩
  positivity

/-- `ceilPow2 m C` is always a power of two. -/
theorem isPowTwo_ceilPow2 (m C : ℕ) : IsPowTwo (ceilPow2 m C) :=
  ⟨_, rfl⟩

/-- `floorPow2 k` is always a power of two. -/
theorem isPowTwo_floorPow2 (k : ℕ) : IsPowTwo (floorPow2 k) :=
  ⟨_, rfl⟩

/-- `ceilPow2 m C` is strictly positive. -/
theorem ceilPow2_pos (m C : ℕ) : 0 < ceilPow2 m C :=
  isPowTwo_pos (isPowTwo_ceilPow2 m C)

/-- `floorPow2 k` is strictly positive. -/
theorem floorPow2_pos (k : ℕ) : 0 < floorPow2 k :=
  isPowTwo_pos (isPowTwo_floorPow2 k)

private lemma nat_ceil_div_le_iff {m C y : ℕ} (hC : 0 < C) :
    (m + C - 1) / C ≤ y ↔ m ≤ y * C := by
  by_cases hm : m = 0
  · subst hm
    have h1 : (C - 1) / C = 0 := Nat.div_eq_of_lt (Nat.sub_lt hC Nat.one_pos)
    simp [h1]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hsub : m + C - 1 = m - 1 + C := by omega
    rw [hsub, Nat.add_div_right _ hC]
    constructor
    · intro h
      have hlt : (m - 1) / C < y := by omega
      have := (Nat.div_lt_iff_lt_mul hC).mp hlt
      omega
    · intro h
      have hlt : m - 1 < y * C := by omega
      have := (Nat.div_lt_iff_lt_mul hC).mpr hlt
      omega

/-- Universal characterization of `ceilPow2 m C` among powers of two:
`ceilPow2 m C ≤ 2 ^ r ↔ m ≤ 2 ^ r * C` when `0 < C`. -/
theorem ceilPow2_le_pow_iff {m C r : ℕ} (hC : 0 < C) :
    ceilPow2 m C ≤ 2 ^ r ↔ m ≤ 2 ^ r * C := by
  unfold ceilPow2
  rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    Nat.clog_le_iff_le_pow (by decide : 1 < 2), nat_ceil_div_le_iff hC]

/-- Lower bound `m ≤ ceilPow2 m C * C` (equivalently `m / C ≤ ceil₂(m / C)`). -/
theorem le_ceilPow2_mul {m C : ℕ} (hC : 0 < C) : m ≤ ceilPow2 m C * C :=
  (ceilPow2_le_pow_iff hC).mp le_rfl

/-- Minimality of `ceilPow2 m C` among powers of two `k` satisfying `m ≤ k * C`. -/
theorem ceilPow2_le_of_isPowTwo {m C k : ℕ} (hC : 0 < C) (hk : IsPowTwo k)
    (h : m ≤ k * C) : ceilPow2 m C ≤ k := by
  rcases hk with ⟨r, rfl⟩
  exact (ceilPow2_le_pow_iff hC).mpr h

/-- Monotonicity of `ceilPow2 · C` in the vertex count. -/
theorem ceilPow2_mono {m₁ m₂ C : ℕ} (hC : 0 < C) (h : m₁ ≤ m₂) :
    ceilPow2 m₁ C ≤ ceilPow2 m₂ C :=
  ceilPow2_le_of_isPowTwo hC (isPowTwo_ceilPow2 m₂ C) (h.trans (le_ceilPow2_mul hC))

/-- When `m ≤ C`, `ceilPow2 m C = 1`. -/
theorem ceilPow2_eq_one_of_le {m C : ℕ} (hC : 0 < C) (hm : m ≤ C) : ceilPow2 m C = 1 := by
  have hle : ceilPow2 m C ≤ 2 ^ 0 := (ceilPow2_le_pow_iff hC).mpr (by simpa using hm)
  have hpos := ceilPow2_pos m C
  omega

/-- When `C < m`, `ceilPow2 m C ≥ 2`. -/
theorem two_le_ceilPow2_of_lt {m C : ℕ} (hC : 0 < C) (hm : C < m) : 2 ≤ ceilPow2 m C := by
  have hne : ceilPow2 m C ≠ 1 := by
    intro h1
    have := le_ceilPow2_mul (m := m) hC
    rw [h1, one_mul] at this
    omega
  rcases isPowTwo_ceilPow2 m C with ⟨r, hr⟩
  cases r with
  | zero =>
    simp only [pow_zero] at hr
    exact absurd hr hne
  | succ r' =>
    have h2 : 2 ≤ 2 ^ (r' + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r' + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le _))
    omega

/-- Upper bound `ceilPow2 m C * C < 2 * m` whenever `0 < C` and `C < m`. -/
theorem ceilPow2_mul_lt_two_mul {m C : ℕ} (hC : 0 < C) (hm : C < m) :
    ceilPow2 m C * C < 2 * m := by
  unfold ceilPow2
  set q := (m + C - 1) / C
  have hq : 2 ≤ q := by
    have h1 : 1 * C < m := by simpa using hm
    by_contra hlt
    push Not at hlt
    have hle : q ≤ 1 := by omega
    have := (nat_ceil_div_le_iff hC).mp hle
    omega
  have hclog_pos : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) hq
  set r := Nat.clog 2 q - 1
  have hr : Nat.clog 2 q = r + 1 := (Nat.sub_add_cancel hclog_pos).symm
  have hlt : 2 ^ r < q := by
    by_contra hle
    push Not at hle
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
    omega
  have hlt_m : 2 ^ r * C < m := by
    by_contra hle
    push Not at hle
    have := (nat_ceil_div_le_iff hC).mpr hle
    omega
  rw [hr, pow_succ', mul_assoc]
  omega

/-- `floorPow2 k` equals `2 ^ Nat.log 2 k`. -/
theorem floorPow2_eq_two_pow_log (k : ℕ) : floorPow2 k = 2 ^ Nat.log 2 k := by
  unfold floorPow2; rfl

/-- `floorPow2 k ≤ k` for `1 ≤ k`. -/
theorem floorPow2_le {k : ℕ} (hk : 1 ≤ k) : floorPow2 k ≤ k :=
  Nat.pow_log_le_self 2 (by omega)

/-- `k < 2 * floorPow2 k` for all `k`. -/
theorem lt_two_mul_floorPow2 (k : ℕ) : k < 2 * floorPow2 k := by
  unfold floorPow2
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) k

/-- `floorPow2 k = k` whenever `k` is a power of two. -/
theorem floorPow2_eq_self_of_isPowTwo {k : ℕ} (hk : IsPowTwo k) : floorPow2 k = k := by
  rcases hk with ⟨r, rfl⟩
  simp [floorPow2]

/-- The minimum of two powers of two is a power of two. -/
theorem isPowTwo_min {a b : ℕ} (ha : IsPowTwo a) (hb : IsPowTwo b) : IsPowTwo (min a b) := by
  rcases le_total a b with h | h
  · simpa [min_eq_left h] using ha
  · simpa [min_eq_right h] using hb

/-- The maximum of two powers of two is a power of two. -/
theorem isPowTwo_max {a b : ℕ} (ha : IsPowTwo a) (hb : IsPowTwo b) : IsPowTwo (max a b) := by
  rcases le_total a b with h | h
  · simpa [max_eq_right h] using hb
  · simpa [max_eq_left h] using ha

/-- If `a` and `b` are powers of two with `a ≤ b`, then `a ∣ b`. -/
theorem isPowTwo_dvd_of_le {a b : ℕ} (ha : IsPowTwo a) (hb : IsPowTwo b) (h : a ≤ b) :
    a ∣ b := by
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨s, rfl⟩
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)

/-! ### Weighted undirected graphs -/

/-- An undirected weighted graph `G = (V, E, c, ω)` with strictly positive integer node weights
`c : V → ℕ` and edge weights `ω : Sym2 V → ℕ` supported exactly on the edges of `graph`
(`main.tex:507-509`). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- The underlying undirected simple graph `(V, E)`. -/
  graph : SimpleGraph V
  /-- Strictly positive vertex weight function `c : V → ℕ_{>0}`. -/
  nodeWeight : V → ℕ
  /-- Every vertex has strictly positive weight. -/
  nodeWeight_pos : ∀ v : V, 0 < nodeWeight v
  /-- Edge weight function `ω : Sym2 V → ℕ`, positive on edges and zero on non-edges. -/
  edgeWeight : Sym2 V → ℕ
  /-- Every edge in `graph` has strictly positive weight. -/
  edgeWeight_pos_of_mem : ∀ {e : Sym2 V}, e ∈ graph.edgeSet → 0 < edgeWeight e
  /-- Non-edges carry zero weight. -/
  edgeWeight_eq_zero_of_not_mem : ∀ {e : Sym2 V}, e ∉ graph.edgeSet → edgeWeight e = 0

namespace WeightedGraph

variable {V : Type*}

/-- An unordered vertex pair has strictly positive weight iff it is an edge of `G.graph`. -/
theorem edgeWeight_pos_iff (G : WeightedGraph V) {e : Sym2 V} :
    0 < G.edgeWeight e ↔ e ∈ G.graph.edgeSet := by
  constructor
  · intro hpos
    by_contra hmem
    have := G.edgeWeight_eq_zero_of_not_mem hmem
    omega
  · exact G.edgeWeight_pos_of_mem

/-- Unit-weighted graph constructed from an unweighted `SimpleGraph V`
(`c(v) = 1` for all `v`, `ω(e) = 1` for all `e ∈ E`, `main.tex:817`). -/
def ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] : WeightedGraph V where
  graph := H
  nodeWeight := fun _ ↦ 1
  nodeWeight_pos := fun _ ↦ Nat.one_pos
  edgeWeight := fun e ↦ if e ∈ H.edgeSet then 1 else 0
  edgeWeight_pos_of_mem := fun he ↦ by simp [he]
  edgeWeight_eq_zero_of_not_mem := fun he ↦ by simp [he]

/-- The underlying graph of `ofSimpleGraph H` is `H`. -/
@[simp]
theorem ofSimpleGraph_graph (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).graph = H := by
  unfold ofSimpleGraph; rfl

/-- Every vertex of `ofSimpleGraph H` has unit weight. -/
@[simp]
theorem ofSimpleGraph_nodeWeight (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (ofSimpleGraph H).nodeWeight v = 1 := by
  unfold ofSimpleGraph; rfl

/-- Every edge of `ofSimpleGraph H` has unit weight. -/
theorem ofSimpleGraph_edgeWeight_of_mem (H : SimpleGraph V) [DecidableRel H.Adj]
    {e : Sym2 V} (he : e ∈ H.edgeSet) : (ofSimpleGraph H).edgeWeight e = 1 := by
  simp [ofSimpleGraph, he]

/-- The induced weighted subgraph `G[S]` on a subset `S ⊆ V` (`main.tex:513`). -/
def induce (G : WeightedGraph V) (S : Set V) : WeightedGraph S where
  graph := G.graph.induce S
  nodeWeight := fun v ↦ G.nodeWeight v.1
  nodeWeight_pos := fun v ↦ G.nodeWeight_pos v.1
  edgeWeight := fun e ↦ G.edgeWeight (Sym2.map Subtype.val e)
  edgeWeight_pos_of_mem := by
    intro e he
    refine G.edgeWeight_pos_of_mem ?_
    induction e using Sym2.ind with
    | _ u v =>
      simpa [SimpleGraph.mem_edgeSet] using he
  edgeWeight_eq_zero_of_not_mem := by
    intro e he
    refine G.edgeWeight_eq_zero_of_not_mem ?_
    induction e using Sym2.ind with
    | _ u v =>
      simpa [SimpleGraph.mem_edgeSet] using he

/-- The underlying graph of `G.induce S` is `G.graph.induce S`. -/
@[simp]
theorem induce_graph (G : WeightedGraph V) (S : Set V) :
    (G.induce S).graph = G.graph.induce S := by
  unfold induce; rfl

/-- Vertex weights of `G.induce S` agree with `G.nodeWeight`. -/
@[simp]
theorem induce_nodeWeight (G : WeightedGraph V) (S : Set V) (v : S) :
    (G.induce S).nodeWeight v = G.nodeWeight v.1 := by
  unfold induce; rfl

/-- Extension of node weights to a finite vertex subset: `c(S) := ∑_{v ∈ S} c(v)`
(`main.tex:510`). -/
def setNodeWeight (G : WeightedGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.nodeWeight v

/-- Total node weight of the graph: `c(V) := ∑_{v ∈ V} c(v)` (`main.tex:510`). -/
def totalNodeWeight [Fintype V] (G : WeightedGraph V) : ℕ :=
  G.setNodeWeight Finset.univ

/-- Maximum vertex weight `max_{v ∈ V} c(v)` (`0` if `V` is empty, `main.tex:517`). -/
def maxNodeWeight [Fintype V] (G : WeightedGraph V) : ℕ :=
  Finset.univ.sup G.nodeWeight

/-- Extension of edge weights to a finite set of edges: `ω(F) := ∑_{e ∈ F} ω(e)`
(`main.tex:511`). -/
def setEdgeWeight (G : WeightedGraph V) (F : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ F, G.edgeWeight e

/-- Edge weight of a finite edge subset as an explicit sum. -/
theorem setEdgeWeight_eq_sum (G : WeightedGraph V) (F : Finset (Sym2 V)) :
    G.setEdgeWeight F = ∑ e ∈ F, G.edgeWeight e := by
  unfold setEdgeWeight; rfl

/-- Node weight of a finite vertex subset as an explicit sum. -/
theorem setNodeWeight_eq_sum (G : WeightedGraph V) (S : Finset V) :
    G.setNodeWeight S = ∑ v ∈ S, G.nodeWeight v := by
  unfold setNodeWeight; rfl

/-- Total node weight equals `G.setNodeWeight Finset.univ`. -/
theorem totalNodeWeight_eq_setNodeWeight [Fintype V] (G : WeightedGraph V) :
    G.totalNodeWeight = G.setNodeWeight Finset.univ := by
  unfold totalNodeWeight; rfl

/-- Every vertex subset has node weight at most `G.totalNodeWeight`. -/
theorem setNodeWeight_le_totalNodeWeight [Fintype V] (G : WeightedGraph V) (S : Finset V) :
    G.setNodeWeight S ≤ G.totalNodeWeight :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- The empty vertex subset has node weight `0`. -/
@[simp]
theorem setNodeWeight_empty (G : WeightedGraph V) : G.setNodeWeight ∅ = 0 := by
  simp [setNodeWeight]

/-- A singleton vertex subset `{v}` has node weight `c(v)`. -/
@[simp]
theorem setNodeWeight_singleton (G : WeightedGraph V) (v : V) :
    G.setNodeWeight {v} = G.nodeWeight v := by
  simp [setNodeWeight]

/-- Node weight is additive on disjoint vertex subsets. -/
theorem setNodeWeight_union [DecidableEq V] (G : WeightedGraph V) {S T : Finset V}
    (hST : Disjoint S T) :
    G.setNodeWeight (S ∪ T) = G.setNodeWeight S + G.setNodeWeight T :=
  Finset.sum_union hST

/-- Inserting a fresh vertex adds its node weight. -/
theorem setNodeWeight_insert [DecidableEq V] (G : WeightedGraph V) {v : V} {S : Finset V}
    (hv : v ∉ S) :
    G.setNodeWeight (insert v S) = G.nodeWeight v + G.setNodeWeight S :=
  Finset.sum_insert hv

/-- Node weight is monotone under subset inclusion. -/
theorem setNodeWeight_mono (G : WeightedGraph V) {S T : Finset V} (hST : S ⊆ T) :
    G.setNodeWeight S ≤ G.setNodeWeight T :=
  Finset.sum_le_sum_of_subset hST

/-- Every nonempty vertex subset has strictly positive node weight. -/
theorem setNodeWeight_pos_of_nonempty (G : WeightedGraph V) {S : Finset V} (hS : S.Nonempty) :
    0 < G.setNodeWeight S := by
  rcases hS with ⟨v, hv⟩
  exact lt_of_lt_of_le (G.nodeWeight_pos v)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv)

/-- Every nonempty finite weighted graph has strictly positive total node weight. -/
theorem totalNodeWeight_pos [Fintype V] [Nonempty V] (G : WeightedGraph V) :
    0 < G.totalNodeWeight :=
  G.setNodeWeight_pos_of_nonempty Finset.univ_nonempty

/-- Every vertex weight is bounded above by `G.maxNodeWeight`. -/
theorem nodeWeight_le_maxNodeWeight [Fintype V] (G : WeightedGraph V) (v : V) :
    G.nodeWeight v ≤ G.maxNodeWeight :=
  Finset.le_sup (f := G.nodeWeight) (Finset.mem_univ v)

/-- `G.maxNodeWeight ≤ B` iff every vertex has weight at most `B`. -/
theorem maxNodeWeight_le_iff [Fintype V] (G : WeightedGraph V) {B : ℕ} :
    G.maxNodeWeight ≤ B ↔ ∀ v : V, G.nodeWeight v ≤ B := by
  simp [maxNodeWeight]

/-- Every nonempty finite weighted graph has strictly positive maximum vertex weight. -/
theorem maxNodeWeight_pos [Fintype V] [Nonempty V] (G : WeightedGraph V) :
    0 < G.maxNodeWeight := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact lt_of_lt_of_le (G.nodeWeight_pos v) (G.nodeWeight_le_maxNodeWeight v)

/-- Total node weight of a unit-weighted graph equals `Fintype.card V`. -/
theorem ofSimpleGraph_totalNodeWeight [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).totalNodeWeight = Fintype.card V := by
  simp [totalNodeWeight, setNodeWeight]

/-- Maximum node weight of a nonempty unit-weighted graph equals `1`. -/
theorem ofSimpleGraph_maxNodeWeight [Fintype V] [Nonempty V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : (ofSimpleGraph H).maxNodeWeight = 1 := by
  apply le_antisymm
  · exact (maxNodeWeight_le_iff _).mpr (fun _ ↦ by simp)
  · exact (ofSimpleGraph H).maxNodeWeight_pos

/-- Traditional balance constraint `L_k := (1 + ε) * ⌈c(V) / k⌉` (`main.tex:519, 569`). -/
noncomputable def traditionalBalanceBound [Fintype V] (G : WeightedGraph V)
    (k : ℕ) (ε : ℝ) : ℝ :=
  (1 + ε) * (Nat.ceil ((G.totalNodeWeight : ℝ) / k) : ℝ)

/-- Relaxed balance constraint
`L_{max, k} := max { (1 + ε) * (c(V) / k), c(V) / k + max_v c(v) }` (`main.tex:517, 795`). -/
noncomputable def maxBalanceBound [Fintype V] (G : WeightedGraph V) (k : ℕ) (ε : ℝ) : ℝ :=
  max ((1 + ε) * ((G.totalNodeWeight : ℝ) / k))
    ((G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ))

/-- Explicit formula for `G.traditionalBalanceBound k ε`. -/
theorem traditionalBalanceBound_eq [Fintype V] (G : WeightedGraph V) (k : ℕ) (ε : ℝ) :
    G.traditionalBalanceBound k ε =
      (1 + ε) * (Nat.ceil ((G.totalNodeWeight : ℝ) / k) : ℝ) := by
  unfold traditionalBalanceBound; rfl

/-- Explicit formula for `G.maxBalanceBound k ε`. -/
theorem maxBalanceBound_eq_max [Fintype V] (G : WeightedGraph V) (k : ℕ) (ε : ℝ) :
    G.maxBalanceBound k ε =
      max ((1 + ε) * ((G.totalNodeWeight : ℝ) / k))
        ((G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ)) := by
  unfold maxBalanceBound; rfl

/-- The relaxed bound `L_{max, k}` is at least `c(V) / k + max_v c(v)`. -/
theorem avg_add_maxNodeWeight_le_maxBalanceBound [Fintype V] (G : WeightedGraph V)
    (k : ℕ) (ε : ℝ) :
    (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ) ≤ G.maxBalanceBound k ε :=
  le_max_right _ _

/-- The relaxed bound `L_{max, k}` is at least `(1 + ε) * (c(V) / k)`. -/
theorem mul_avg_le_maxBalanceBound [Fintype V] (G : WeightedGraph V) (k : ℕ) (ε : ℝ) :
    (1 + ε) * ((G.totalNodeWeight : ℝ) / k) ≤ G.maxBalanceBound k ε :=
  le_max_left _ _

/-- The traditional bound `L_k` is at least `(1 + ε) * (c(V) / k)` whenever `0 ≤ ε`. -/
theorem mul_avg_le_traditionalBalanceBound [Fintype V] (G : WeightedGraph V)
    (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + ε) * ((G.totalNodeWeight : ℝ) / k) ≤ G.traditionalBalanceBound k ε := by
  unfold traditionalBalanceBound
  have h1 : (0 : ℝ) ≤ 1 + ε := by linarith
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) h1

end WeightedGraph

/-! ### `k`-way partitions, cuts, and balance predicates -/

/-- A `k`-way partition `Π = {V_1, ..., V_k}` of a vertex set `V`, represented by the block
assignment `blockOf : V → Fin k` (`main.tex:514-515`). -/
@[ext]
structure Partition (V : Type*) (k : ℕ) where
  /-- Assignment of each vertex `v ∈ V` to its block index `i ∈ Fin k`. -/
  blockOf : V → Fin k

namespace Partition

variable {V : Type*} {k : ℕ}

/-- The `i`-th block `V_i := {v ∈ V | P(v) = i}` of a partition (`main.tex:514`). -/
def block [Fintype V] (P : Partition V k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun v ↦ P.blockOf v = i)

/-- Membership characterization for `P.block i`. -/
@[simp]
theorem mem_block [Fintype V] (P : Partition V k) {i : Fin k} {v : V} :
    v ∈ P.block i ↔ P.blockOf v = i := by
  simp [block]

/-- Distinct blocks of a partition are pairwise disjoint. -/
theorem pairwise_disjoint_block [Fintype V] (P : Partition V k) :
    Pairwise fun i j ↦ Disjoint (P.block i) (P.block j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_block] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- The union of all blocks of a partition covers `V`. -/
theorem biUnion_block [Fintype V] [DecidableEq V] (P : Partition V k) :
    Finset.univ.biUnion P.block = Finset.univ := by
  ext v
  simp [block]

/-- Weight `c(V_i)` of block `i` (`main.tex:510, 517`). -/
def blockWeight [Fintype V] (P : Partition V k) (G : WeightedGraph V) (i : Fin k) : ℕ :=
  G.setNodeWeight (P.block i)

/-- Explicit formula for `P.blockWeight G i` as `G.setNodeWeight (P.block i)`. -/
theorem blockWeight_eq_setNodeWeight [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    (i : Fin k) : P.blockWeight G i = G.setNodeWeight (P.block i) := by
  unfold blockWeight; rfl

/-- The sum of all block weights equals the total node weight `c(V)`. -/
theorem sum_blockWeight [Fintype V] (P : Partition V k) (G : WeightedGraph V) :
    ∑ i : Fin k, P.blockWeight G i = G.totalNodeWeight := by
  classical
  simp only [blockWeight, WeightedGraph.totalNodeWeight, WeightedGraph.setNodeWeight]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ P.pairwise_disjoint_block hij),
    P.biUnion_block]

/-- Every individual block weight is bounded by `c(V)`. -/
theorem blockWeight_le_totalNodeWeight [Fintype V] (P : Partition V k)
    (G : WeightedGraph V) (i : Fin k) :
    P.blockWeight G i ≤ G.totalNodeWeight := by
  rw [← P.sum_blockWeight G]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Predicate asserting that an unordered edge `e = {u, v}` crosses two distinct blocks
of `P`. -/
def isCutEdge (P : Partition V k) (e : Sym2 V) : Prop :=
  ¬ (Sym2.map P.blockOf e).IsDiag

/-- Decidability of the cut-edge predicate `P.isCutEdge`. -/
instance instDecidablePredIsCutEdge (P : Partition V k) : DecidablePred P.isCutEdge :=
  fun e ↦ decidable_of_iff (¬ (Sym2.map P.blockOf e).IsDiag) (by simp [isCutEdge])

/-- Cut-edge characterization on an explicit unordered pair `s(u, v)`. -/
@[simp]
theorem isCutEdge_mk (P : Partition V k) (u v : V) :
    P.isCutEdge s(u, v) ↔ P.blockOf u ≠ P.blockOf v := by
  simp [isCutEdge, Sym2.mk_isDiag_iff]

/-- Set of edges `E_{ij} := {{u, v} ∈ E | u ∈ V_i, v ∈ V_j}` between blocks `i` and `j`
(`main.tex:523`). -/
def interEdges [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (i j : Fin k) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter (fun e ↦ Sym2.map P.blockOf e = s(i, j))

/-- Membership characterization for `P.interEdges G i j`. -/
theorem mem_interEdges [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] {i j : Fin k} {u v : V} :
    s(u, v) ∈ P.interEdges G i j ↔
      G.graph.Adj u v ∧
        ((P.blockOf u = i ∧ P.blockOf v = j) ∨ (P.blockOf u = j ∧ P.blockOf v = i)) := by
  simp [interEdges, SimpleGraph.mem_edgeFinset]

/-- Edge cut `cut(P) := ∑_{i < j} ω(E_{ij})` of a `k`-way partition (`main.tex:522`). -/
def cut [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] : ℕ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), G.setEdgeWeight (P.interEdges G i j)

/-- The paper's pairwise cut sum `∑_{i < j} ω(E_{ij})` equals the total weight of all edges
crossing distinct blocks. -/
theorem cut_eq_sum_cutEdges [Fintype V] (P : Partition V k)
    (G : WeightedGraph V) [DecidableRel G.graph.Adj] :
    P.cut G = G.setEdgeWeight (G.graph.edgeFinset.filter (fun e ↦ P.isCutEdge e)) := by
  classical
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hcut : P.cut G = ∑ p ∈ pairs, G.setEdgeWeight (P.interEdges G p.1 p.2) := by
    unfold cut
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    congr 1; ext i
    rw [Finset.sum_filter]
  rw [hcut]
  simp only [WeightedGraph.setEdgeWeight]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_interEdges, isCutEdge_mk, SimpleGraph.mem_edgeFinset, pairs]
      constructor
      · rintro ⟨⟨i, j⟩, hij, hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨hadj, by rw [hu, hv]; exact ne_of_lt hij⟩
        · exact ⟨hadj, by rw [hu, hv]; exact ne_of_gt hij⟩
      · rintro ⟨hadj, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨⟨P.blockOf u, P.blockOf v⟩, hlt, hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨P.blockOf v, P.blockOf u⟩, hgt, hadj, Or.inr ⟨rfl, rfl⟩⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp hq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hep heq
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_interEdges] at hep heq
      rcases hep.2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases heq.2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact hpq (Prod.ext (hu1.symm.trans hu2) (hv1.symm.trans hv2))
      · have h1 : p.1 = q.2 := hu1.symm.trans hu2
        have h2 : p.2 = q.1 := hv1.symm.trans hv2
        omega
      · have h1 : p.2 = q.1 := hu1.symm.trans hu2
        have h2 : p.1 = q.2 := hv1.symm.trans hv2
        omega
      · exact hpq (Prod.ext (hv1.symm.trans hv2) (hu1.symm.trans hu2))

/-- A vertex `v` is a boundary node of `P` if it has a neighbor in a different block
(`main.tex:524`). -/
def IsBoundary (P : Partition V k) (G : WeightedGraph V) (v : V) : Prop :=
  ∃ w : V, G.graph.Adj v w ∧ P.blockOf v ≠ P.blockOf w

/-- Balance condition with respect to `L_{max, k}` (`main.tex:517, 795`). -/
def IsBalanced [Fintype V] (P : Partition V k) (G : WeightedGraph V) (ε : ℝ) : Prop :=
  ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ G.maxBalanceBound k ε

/-- Characterization of `L_{max, k}`-balance. -/
theorem isBalanced_iff [Fintype V] (P : Partition V k) (G : WeightedGraph V) (ε : ℝ) :
    P.IsBalanced G ε ↔ ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ G.maxBalanceBound k ε := by
  unfold IsBalanced; rfl

/-- Traditional balance condition with respect to `L_k := (1 + ε) * ⌈c(V) / k⌉`
(`main.tex:519, 569`). -/
def IsTraditionallyBalanced [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    (ε : ℝ) : Prop :=
  ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ G.traditionalBalanceBound k ε

/-- Characterization of traditional `L_k`-balance. -/
theorem isTraditionallyBalanced_iff [Fintype V] (P : Partition V k) (G : WeightedGraph V)
    (ε : ℝ) :
    P.IsTraditionallyBalanced G ε ↔
      ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ G.traditionalBalanceBound k ε := by
  unfold IsTraditionallyBalanced; rfl

/-- Exact multiplicative balance condition `c(V_i) ≤ (1 + ε) * (c(V) / k)` used in adaptive
recursive bipartitioning (`main.tex:589-591`). -/
def IsExactBalanced [Fintype V] (P : Partition V k) (G : WeightedGraph V) (ε : ℝ) : Prop :=
  ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ (1 + ε) * ((G.totalNodeWeight : ℝ) / k)

/-- Characterization of exact multiplicative balance. -/
theorem isExactBalanced_iff [Fintype V] (P : Partition V k) (G : WeightedGraph V) (ε : ℝ) :
    P.IsExactBalanced G ε ↔
      ∀ i : Fin k, (P.blockWeight G i : ℝ) ≤ (1 + ε) * ((G.totalNodeWeight : ℝ) / k) := by
  unfold IsExactBalanced; rfl

/-- Exact multiplicative balance implies `L_{max, k}`-balance. -/
theorem IsExactBalanced.isBalanced [Fintype V] {P : Partition V k} {G : WeightedGraph V}
    {ε : ℝ} (h : P.IsExactBalanced G ε) : P.IsBalanced G ε :=
  fun i ↦ (h i).trans (G.mul_avg_le_maxBalanceBound k ε)

/-- Exact multiplicative balance implies traditional `L_k`-balance when `0 ≤ ε`. -/
theorem IsExactBalanced.isTraditionallyBalanced [Fintype V] {P : Partition V k}
    {G : WeightedGraph V} {ε : ℝ} (hε : 0 ≤ ε) (h : P.IsExactBalanced G ε) :
    P.IsTraditionallyBalanced G ε :=
  fun i ↦ (h i).trans (G.mul_avg_le_traditionalBalanceBound k hε)

end Partition

/-! ### Clusterings, graph contraction, and partition projection -/

/-- A clustering `𝒞 = {C_1, ..., C_l}` of `V` into `l` nonempty clusters, represented by a
surjective cluster assignment `clusterOf : V → Fin l` (`main.tex:525-526, 535-538`). -/
@[ext]
structure Clustering (V : Type*) (l : ℕ) where
  /-- Assignment of each vertex to its cluster index. -/
  clusterOf : V → Fin l
  /-- Every cluster is nonempty so contracted nodes retain strictly positive weight. -/
  surjective : Function.Surjective clusterOf

namespace Clustering

variable {V : Type*} {l : ℕ}

/-- The `i`-th cluster `C_i := {v ∈ V | 𝒞(v) = i}`. -/
def cluster [Fintype V] (𝒞 : Clustering V l) (i : Fin l) : Finset V :=
  Finset.univ.filter (fun v ↦ 𝒞.clusterOf v = i)

/-- Membership characterization for `𝒞.cluster i`. -/
@[simp]
theorem mem_cluster [Fintype V] (𝒞 : Clustering V l) {i : Fin l} {v : V} :
    v ∈ 𝒞.cluster i ↔ 𝒞.clusterOf v = i := by
  simp [cluster]

/-- Every cluster of a clustering is nonempty. -/
theorem cluster_nonempty [Fintype V] (𝒞 : Clustering V l) (i : Fin l) :
    (𝒞.cluster i).Nonempty := by
  obtain ⟨v, hv⟩ := 𝒞.surjective i
  exact ⟨v, by simp [hv]⟩

/-- Distinct clusters of a clustering are pairwise disjoint. -/
theorem pairwise_disjoint_cluster [Fintype V] (𝒞 : Clustering V l) :
    Pairwise fun i j ↦ Disjoint (𝒞.cluster i) (𝒞.cluster j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_cluster] at hvi hvj
  exact hij (hvi.symm.trans hvj)

/-- Edges of `G` with endpoints in two distinct clusters `i` and `j`. -/
def interClusterEdges [Fintype V] (𝒞 : Clustering V l)
    (G : WeightedGraph V) [DecidableRel G.graph.Adj] (i j : Fin l) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter (fun e ↦ Sym2.map 𝒞.clusterOf e = s(i, j))

/-- Membership characterization for `𝒞.interClusterEdges G i j`. -/
theorem mem_interClusterEdges [Fintype V] (𝒞 : Clustering V l)
    (G : WeightedGraph V) [DecidableRel G.graph.Adj] {i j : Fin l} {u v : V} :
    s(u, v) ∈ 𝒞.interClusterEdges G i j ↔
      G.graph.Adj u v ∧ s(𝒞.clusterOf u, 𝒞.clusterOf v) = s(i, j) := by
  simp [interClusterEdges, SimpleGraph.mem_edgeFinset]

end Clustering

namespace WeightedGraph

variable {V : Type*} {l : ℕ}

/-- Contract a weighted graph `G` along a clustering `𝒞` into a coarse weighted graph on `Fin l`
(`main.tex:535-538`). Each cluster `C_i` becomes a node of weight `∑_{v ∈ C_i} c(v)`, and distinct
clusters `i ≠ j` share an edge of weight `∑_{e ∈ E_{ij}} ω(e)` whenever `|E_{ij}| > 0`. -/
def contract [Fintype V] (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    (𝒞 : Clustering V l) : WeightedGraph (Fin l) where
  graph :=
    { Adj := fun i j ↦ i ≠ j ∧ ∃ u v : V,
        G.graph.Adj u v ∧ 𝒞.clusterOf u = i ∧ 𝒞.clusterOf v = j
      symm := ⟨fun _ _ ⟨hij, u, v, hadj, hu, hv⟩ ↦ ⟨hij.symm, v, u, hadj.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hi, _⟩ ↦ hi rfl⟩ }
  nodeWeight := fun i ↦ G.setNodeWeight (𝒞.cluster i)
  nodeWeight_pos := fun i ↦ G.setNodeWeight_pos_of_nonempty (𝒞.cluster_nonempty i)
  edgeWeight := fun e ↦
    if e.IsDiag then 0
    else G.setEdgeWeight (G.graph.edgeFinset.filter (fun f ↦ Sym2.map 𝒞.clusterOf f = e))
  edgeWeight_pos_of_mem := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hij, u, v, hadj, hu, hv⟩
      have hnd : ¬ (s(i, j) : Sym2 (Fin l)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      simp only [hnd, ↓reduceIte, setEdgeWeight]
      have hmem : s(u, v) ∈ G.graph.edgeFinset.filter
          (fun f ↦ Sym2.map 𝒞.clusterOf f = s(i, j)) := by
        simp [SimpleGraph.mem_edgeFinset, hadj, hu, hv]
      exact lt_of_lt_of_le (G.edgeWeight_pos_of_mem (by simpa [SimpleGraph.mem_edgeSet] using hadj))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  edgeWeight_eq_zero_of_not_mem := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hdiag : (s(i, j) : Sym2 (Fin l)).IsDiag
      · simp [hdiag]
      · simp only [hdiag, ↓reduceIte, setEdgeWeight]
        apply Finset.sum_eq_zero
        intro f hf
        exfalso
        apply he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hf
        induction f using Sym2.ind with
        | _ u v =>
          have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hdiag
          have hpair : s(𝒞.clusterOf u, 𝒞.clusterOf v) = s(i, j) := hf.2
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨hij, u, v, hf.1, hu, hv⟩
          · exact ⟨hij, v, u, hf.1.symm, hv, hu⟩

/-- Node weight of contracted vertex `i` equals `c(C_i)`. -/
theorem contract_nodeWeight [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) (i : Fin l) :
    (G.contract 𝒞).nodeWeight i = G.setNodeWeight (𝒞.cluster i) := by
  unfold contract; rfl

/-- Adjacency characterization in the contracted graph `G.contract 𝒞`. -/
theorem contract_adj_iff [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) {i j : Fin l} :
    (G.contract 𝒞).graph.Adj i j ↔
      i ≠ j ∧ ∃ u v : V, G.graph.Adj u v ∧ 𝒞.clusterOf u = i ∧ 𝒞.clusterOf v = j := by
  unfold contract; rfl

/-- Weight of a non-diagonal edge `s(i, j)` in `G.contract 𝒞` equals `ω(E_{ij})`. -/
theorem contract_edgeWeight_of_ne [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) {i j : Fin l} (hij : i ≠ j) :
    (G.contract 𝒞).edgeWeight s(i, j) = G.setEdgeWeight (𝒞.interClusterEdges G i j) := by
  have hnd : ¬ (s(i, j) : Sym2 (Fin l)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
  simp [contract, hnd, Clustering.interClusterEdges]

/-- Graph contraction preserves the total node weight `c(V)`. -/
theorem contract_totalNodeWeight [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) :
    (G.contract 𝒞).totalNodeWeight = G.totalNodeWeight := by
  classical
  simp only [totalNodeWeight, setNodeWeight, contract_nodeWeight]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ 𝒞.pairwise_disjoint_cluster hij)]
  congr 1
  ext v
  simp [Clustering.cluster]

/-- Contraction can only increase the maximum node weight. -/
theorem maxNodeWeight_le_contract [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) :
    G.maxNodeWeight ≤ (G.contract 𝒞).maxNodeWeight := by
  rw [maxNodeWeight_le_iff]
  intro v
  calc G.nodeWeight v
      ≤ G.setNodeWeight (𝒞.cluster (𝒞.clusterOf v)) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
    _ = (G.contract 𝒞).nodeWeight (𝒞.clusterOf v) := (contract_nodeWeight G 𝒞 _).symm
    _ ≤ (G.contract 𝒞).maxNodeWeight := (G.contract 𝒞).nodeWeight_le_maxNodeWeight _

end WeightedGraph

namespace Partition

variable {V : Type*} {l k : ℕ}

/-- Project a coarse `k`-way partition `P_c` of the contracted graph along a clustering `𝒞`
back to the fine graph `G` (`main.tex:543, 671`). -/
def project (P_c : Partition (Fin l) k) (𝒞 : Clustering V l) : Partition V k where
  blockOf := fun v ↦ P_c.blockOf (𝒞.clusterOf v)

/-- The block assigned to `v` by `P_c.project 𝒞` is `P_c.blockOf (𝒞.clusterOf v)`. -/
@[simp]
theorem project_blockOf (P_c : Partition (Fin l) k) (𝒞 : Clustering V l) (v : V) :
    (P_c.project 𝒞).blockOf v = P_c.blockOf (𝒞.clusterOf v) := by
  unfold project; rfl

/-- Projection preserves every block weight exactly. -/
theorem project_blockWeight [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) (P_c : Partition (Fin l) k) (r : Fin k) :
    (P_c.project 𝒞).blockWeight G r = P_c.blockWeight (G.contract 𝒞) r := by
  classical
  simp only [blockWeight, WeightedGraph.setNodeWeight, WeightedGraph.contract_nodeWeight]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ 𝒞.pairwise_disjoint_cluster hij)]
  congr 1
  ext v
  simp [block, Clustering.cluster]

/-- Projecting a coarse partition to a finer graph preserves the edge cut exactly
(`main.tex:445-446, 535-538`). -/
theorem project_cut [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) (P_c : Partition (Fin l) k)
    [DecidableRel (G.contract 𝒞).graph.Adj] :
    (P_c.project 𝒞).cut G = P_c.cut (G.contract 𝒞) := by
  classical
  rw [cut_eq_sum_cutEdges, cut_eq_sum_cutEdges]
  simp only [WeightedGraph.setEdgeWeight]
  have hmap : ∀ e ∈ (G.contract 𝒞).graph.edgeFinset.filter (fun e ↦ P_c.isCutEdge e),
      (G.contract 𝒞).edgeWeight e =
        ∑ f ∈ G.graph.edgeFinset.filter (fun f ↦ Sym2.map 𝒞.clusterOf f = e),
          G.edgeWeight f := by
    intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := (G.contract 𝒞).graph.ne_of_adj he.1
      rw [WeightedGraph.contract_edgeWeight_of_ne G 𝒞 hij]
      rfl
  rw [Finset.sum_congr rfl hmap, ← Finset.sum_biUnion]
  · congr 1
    ext f
    induction f using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        isCutEdge_mk, project_blockOf]
      constructor
      · intro ⟨hadj, hne⟩
        refine ⟨s(𝒞.clusterOf u, 𝒞.clusterOf v), ⟨?_, hne⟩, hadj, rfl⟩
        have hcu : 𝒞.clusterOf u ≠ 𝒞.clusterOf v := fun h ↦ hne (congrArg P_c.blockOf h)
        exact ⟨hcu, u, v, hadj, rfl, rfl⟩
      · rintro ⟨e, ⟨_, hcut⟩, hadj, rfl⟩
        exact ⟨hadj, hcut⟩
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter] at hf₁ hf₂
    exact hne (hf₁.2.symm.trans hf₂.2)

/-- Projecting a coarse partition preserves traditional `L_k`-balance in both directions
(`main.tex:445-446`). -/
theorem project_isTraditionallyBalanced_iff [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) (P_c : Partition (Fin l) k) (ε : ℝ) :
    (P_c.project 𝒞).IsTraditionallyBalanced G ε ↔
      P_c.IsTraditionallyBalanced (G.contract 𝒞) ε := by
  simp only [IsTraditionallyBalanced, project_blockWeight,
    WeightedGraph.traditionalBalanceBound, WeightedGraph.contract_totalNodeWeight]

/-- When an `L_{max, k}`-balanced coarse partition is projected to a finer graph, the overload of
each block is bounded by the decrease in maximum node weight (and hence by the maximum coarse node
weight, `main.tex:800-804`). -/
theorem project_overload_le [Fintype V] (G : WeightedGraph V)
    [DecidableRel G.graph.Adj] (𝒞 : Clustering V l) (P_c : Partition (Fin l) k) (ε : ℝ)
    (hbal : P_c.IsBalanced (G.contract 𝒞) ε) (r : Fin k) :
    ((P_c.project 𝒞).blockWeight G r : ℝ) - G.maxBalanceBound k ε ≤
      ((G.contract 𝒞).maxNodeWeight : ℝ) - (G.maxNodeWeight : ℝ) := by
  have h1 : ((P_c.project 𝒞).blockWeight G r : ℝ) ≤ (G.contract 𝒞).maxBalanceBound k ε := by
    rw [project_blockWeight G 𝒞 P_c r]
    exact hbal r
  have htot : ((G.contract 𝒞).totalNodeWeight : ℝ) = (G.totalNodeWeight : ℝ) := by
    exact_mod_cast G.contract_totalNodeWeight 𝒞
  have hmax_le : (G.maxNodeWeight : ℝ) ≤ ((G.contract 𝒞).maxNodeWeight : ℝ) := by
    exact_mod_cast G.maxNodeWeight_le_contract 𝒞
  have hdiff : (G.contract 𝒞).maxBalanceBound k ε - G.maxBalanceBound k ε ≤
      ((G.contract 𝒞).maxNodeWeight : ℝ) - (G.maxNodeWeight : ℝ) := by
    unfold WeightedGraph.maxBalanceBound
    rw [htot]
    have hL : (1 + ε) * ((G.totalNodeWeight : ℝ) / k) ≤
        max ((1 + ε) * ((G.totalNodeWeight : ℝ) / k))
          ((G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ)) := le_max_left _ _
    have hR : (G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ) ≤
        max ((1 + ε) * ((G.totalNodeWeight : ℝ) / k))
          ((G.totalNodeWeight : ℝ) / k + (G.maxNodeWeight : ℝ)) := le_max_right _ _
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith
    · linarith
  linarith

end Partition

end Papers.arxiv_2105_02022
