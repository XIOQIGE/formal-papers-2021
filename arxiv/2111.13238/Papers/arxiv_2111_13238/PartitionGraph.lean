module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Papers.arxiv_2111_13238.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quasi-Isometries via Partition-Graphs

This module formalizes Section 4 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`), building directly on
`PaperLib.Combinatorics.GraphMinor.Contraction`'s `SimpleGraph.IsConnectedSetoid` and
`SimpleGraph.quotientGraph`.

## Main definitions

- `GraphPartition`: a partition of `V(G)` into connected super-vertices (Definition 4.1).
- `GraphPartition.partitionGraph`, `GraphPartition.proj`, `GraphPartition.superVertex`: the
  partition-graph `G(P)` and natural quotient mapping `φ : G → G(P)` (Definition 4.2).
- `GraphPartition.IsSharp`: `c`-sharp partitions (Definition 4.6).
- `GraphPartition.IsCoarse`: `b`-coarse partitions (Definition 4.8).

## Main results

- `GraphPartition.connected_partitionGraph`: `G(P)` is connected whenever `G` is connected.
- `GraphPartition.dist_partitionGraph_le`: `d_{G(P)}(φ x, φ y) ≤ d_G(x, y)` (Proposition 4.3).
- `GraphPartition.exists_cycle_ge_length` and
  `GraphPartition.cycle_length_le_of_forall_cycle_length_le`: every simple cycle in `G(P)` lifts
  to a simple cycle in `G` of at least the same length (sharpened Corollary 4.4), paired with
  `counterexample_cor_pgrf_cycle_leq_iff` refuting the
  literal converse.
- `GraphPartition.isTree_partitionGraph`: if `G` is a tree then `G(P)` is a tree (Corollary 4.5).
- `GraphPartition.isGraphQuasiIsometry_of_isSharp`: if `P` is `c`-sharp then `φ` is a
  `(c + 1, 1, 0)`-quasi-isometry (Theorem 4.7).
- `GraphPartition.card_partitionGraph_le_of_isCoarse`: if `P` is `b`-coarse then
  `|G(P)| ≤ |G| / (b + 1)` (Section 4, line 478).
- `exists_four_sharp_one_coarse_partition` and `exists_four_sharp_two_coarse_partition`:
  `4`-sharp, `1`-coarse (and `2`-coarse under non-adjacent neighbor pairs) greedy completely-free
  partitions (sharpened Example 4.9, lines 483–498), paired with
  `counterexample_example_4_9_two_coarse` (`K_3` admits no `2`-coarse partition).
-/

public section

namespace Papers.arxiv_2111_13238

section GraphPartitionDefs

variable {V : Type*}

/-- **Definition 4.1**: a partition of a graph `G` into vertex subsets
(super-vertices) that each induce a connected subgraph of `G`, represented canonically via
`SimpleGraph.IsConnectedSetoid`. -/
@[ext]
structure GraphPartition (G : SimpleGraph V) where
  /-- The underlying equivalence relation partitioning `V`. -/
  toSetoid : Setoid V
  /-- Every equivalence class induces a connected subgraph of `G`. -/
  connected_classes : G.IsConnectedSetoid toSetoid

/-- **Definition 4.2**: the partition-graph `G(P)` whose vertices
are the super-vertices `Quotient P.toSetoid` and whose edges join distinct super-vertices linked
by an edge of `G`. -/
def GraphPartition.partitionGraph {G : SimpleGraph V} (P : GraphPartition G) :
    SimpleGraph (Quotient P.toSetoid) :=
  G.quotientGraph P.toSetoid

/-- The natural surjective projection `φ : V → Quotient P.toSetoid` sending each vertex `v` to
its super-vertex `v̄` (Definition 4.2). -/
def GraphPartition.proj {G : SimpleGraph V} (P : GraphPartition G) (v : V) :
    Quotient P.toSetoid :=
  Quotient.mk P.toSetoid v

/-- Unfolding equation for `P.proj`. -/
theorem GraphPartition.proj_eq_mk {G : SimpleGraph V} (P : GraphPartition G) (v : V) :
    P.proj v = Quotient.mk P.toSetoid v := by
  rfl

/-- Two vertices have the same projection iff they are equivalent under `P.toSetoid`. -/
theorem GraphPartition.proj_eq_iff {G : SimpleGraph V} (P : GraphPartition G) {x y : V} :
    P.proj x = P.proj y ↔ P.toSetoid.r x y := by
  rw [P.proj_eq_mk, P.proj_eq_mk]
  exact Quotient.eq

/-- The vertex subset of `V` corresponding to a super-vertex `X` in `G(P)`. -/
def GraphPartition.superVertex {G : SimpleGraph V} (P : GraphPartition G)
    (X : Quotient P.toSetoid) : Set V :=
  {v : V | P.proj v = X}

/-- `P.proj` is surjective. -/
theorem GraphPartition.proj_surjective {G : SimpleGraph V} (P : GraphPartition G) :
    Function.Surjective P.proj :=
  Quotient.mk_surjective

/-- Membership in `P.superVertex X`. -/
theorem GraphPartition.mem_superVertex_iff {G : SimpleGraph V} (P : GraphPartition G)
    {X : Quotient P.toSetoid} {v : V} :
    v ∈ P.superVertex X ↔ P.proj v = X :=
  Iff.rfl

/-- Every vertex belongs to its own super-vertex. -/
theorem GraphPartition.mem_superVertex_proj {G : SimpleGraph V} (P : GraphPartition G) (v : V) :
    v ∈ P.superVertex (P.proj v) := by
  exact P.mem_superVertex_iff.mpr rfl

/-- Characterization of adjacency in `P.partitionGraph`. -/
theorem GraphPartition.partitionGraph_adj_iff {G : SimpleGraph V} (P : GraphPartition G)
    {X Y : Quotient P.toSetoid} :
    P.partitionGraph.Adj X Y ↔
      X ≠ Y ∧ ∃ x ∈ P.superVertex X, ∃ y ∈ P.superVertex Y, G.Adj x y := by
  rw [GraphPartition.partitionGraph, SimpleGraph.quotientGraph_adj_iff]
  constructor
  · rintro ⟨hne, x, y, hadj, hx, hy⟩
    exact ⟨hne, x, hx, y, hy, hadj⟩
  · rintro ⟨hne, x, hx, y, hy, hadj⟩
    exact ⟨hne, x, y, hadj, hx, hy⟩

/-- Every super-vertex induces a connected subgraph of `G`. -/
theorem GraphPartition.connected_induce_superVertex {G : SimpleGraph V} (P : GraphPartition G)
    (X : Quotient P.toSetoid) :
    (G.induce (P.superVertex X)).Connected := by
  obtain ⟨v, rfl⟩ := P.proj_surjective X
  have hset : P.superVertex (P.proj v) = {x : V | P.toSetoid.r x v} := by
    ext x
    simp [GraphPartition.superVertex, GraphPartition.proj, Quotient.eq]
  rw [hset]
  exact P.connected_classes v

/-- Every super-vertex is nonempty. -/
theorem GraphPartition.superVertex_nonempty {G : SimpleGraph V} (P : GraphPartition G)
    (X : Quotient P.toSetoid) :
    (P.superVertex X).Nonempty := by
  obtain ⟨v, rfl⟩ := P.proj_surjective X
  exact ⟨v, P.mem_superVertex_proj v⟩

/-- Every `G`-walk projects to a walk in `P.partitionGraph` of length at most `p.length`. -/
private theorem exists_partitionWalk_length_le {G : SimpleGraph V}
    (P : GraphPartition G) :
    ∀ {u v : V} (p : G.Walk u v),
      ∃ w : P.partitionGraph.Walk (P.proj u) (P.proj v), w.length ≤ p.length
  | _, _, .nil => ⟨.nil, le_rfl⟩
  | a, c, .cons (v := b) hadj q => by
    obtain ⟨w, hw⟩ := exists_partitionWalk_length_le P q
    by_cases heq : P.proj a = P.proj b
    · refine ⟨w.copy heq.symm rfl, ?_⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · have hadjP : P.partitionGraph.Adj (P.proj a) (P.proj b) :=
        P.partitionGraph_adj_iff.mpr ⟨heq, a, P.mem_superVertex_proj a, b,
          P.mem_superVertex_proj b, hadj⟩
      refine ⟨SimpleGraph.Walk.cons hadjP w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- The partition-graph `G(P)` of a connected graph `G` is connected. -/
theorem GraphPartition.connected_partitionGraph {G : SimpleGraph V} (P : GraphPartition G)
    (hG : G.Connected) :
    P.partitionGraph.Connected := by
  have : Nonempty (Quotient P.toSetoid) := ⟨P.proj hG.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun X Y ↦ ?_
  obtain ⟨x, rfl⟩ := P.proj_surjective X
  obtain ⟨y, rfl⟩ := P.proj_surjective Y
  obtain ⟨p⟩ := hG x y
  obtain ⟨w, -⟩ := exists_partitionWalk_length_le P p
  exact ⟨w⟩

/-- **Proposition 4.3**: for any partition `P` of a connected graph
`G` and all `x, y ∈ V`, `d_{G(P)}(φ x, φ y) ≤ d_G(x, y)`. -/
theorem GraphPartition.dist_partitionGraph_le {G : SimpleGraph V} (P : GraphPartition G)
    (hG : G.Connected) (x y : V) :
    P.partitionGraph.dist (P.proj x) (P.proj y) ≤ G.dist x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨w, hw⟩ := exists_partitionWalk_length_le P p
  exact (SimpleGraph.dist_le w).trans (hw.trans hp.le)

end GraphPartitionDefs

/-! ### Section 4.1: Cycle Lifting and Tree Retention -/

section CycleLiftingAndTrees

variable {V : Type*}

/-- Lifting a simple path `q` in `P.partitionGraph` from `A` to `B` into a simple path `p` in `G`
connecting prescribed endpoints `a ∈ superVertex A` and `b ∈ superVertex B`, of length at least
`q.length` and staying inside the super-vertices visited by `q`. -/
private theorem lift_path_in_partitionGraph {G : SimpleGraph V} (P : GraphPartition G) :
    ∀ {A B : Quotient P.toSetoid} (q : P.partitionGraph.Walk A B), q.IsPath →
      ∀ {a b : V}, a ∈ P.superVertex A → b ∈ P.superVertex B →
        ∃ p : G.Walk a b, p.IsPath ∧ q.length ≤ p.length ∧
          ∀ v ∈ p.support, P.proj v ∈ q.support
  | A, _, .nil, _, a, b, ha, hb => by
    classical
    have hconn := P.connected_induce_superVertex A
    obtain ⟨w⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
    let w' := w.toPath
    let f : G.induce (P.superVertex A) →g G := ⟨Subtype.val, fun h ↦ h⟩
    let p : G.Walk a b := w'.1.map f
    refine ⟨p, w'.2.map Subtype.val_injective, Nat.zero_le _, fun v hv ↦ ?_⟩
    have hmem : v ∈ w'.1.support.map f := by
      simpa only [p, SimpleGraph.Walk.support_map] using hv
    rw [List.mem_map] at hmem
    obtain ⟨⟨u, hu⟩, -, rfl⟩ := hmem
    exact List.mem_singleton.mpr hu
  | A, B, .cons (v := A') hadj q, hq, a, b, ha, hb => by
    classical
    have hq_path : q.IsPath := hq.of_cons
    have hA_notMem : A ∉ q.support := by
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨-, x, hx, y, hy, hxy⟩ := P.partitionGraph_adj_iff.mp hadj
    have hconnA := P.connected_induce_superVertex A
    obtain ⟨w₁⟩ := hconnA ⟨a, ha⟩ ⟨x, hx⟩
    let w₁' := w₁.toPath
    let f : G.induce (P.superVertex A) →g G := ⟨Subtype.val, fun h ↦ h⟩
    let p₁ : G.Walk a x := w₁'.1.map f
    have hp₁_path : p₁.IsPath := w₁'.2.map Subtype.val_injective
    have hp₁_proj : ∀ v ∈ p₁.support, P.proj v = A := by
      intro v hv
      have hmem : v ∈ w₁'.1.support.map f := by
        simpa only [p₁, SimpleGraph.Walk.support_map] using hv
      rw [List.mem_map] at hmem
      obtain ⟨⟨u, hu⟩, -, rfl⟩ := hmem
      exact hu
    obtain ⟨p₂, hp₂_path, hp₂_len, hp₂_proj⟩ :=
      lift_path_in_partitionGraph P q hq_path hy hb
    let p : G.Walk a b := p₁.append (SimpleGraph.Walk.cons hxy p₂)
    have hdisj : List.Disjoint p₁.support p₂.support := by
      intro v hv₁ hv₂
      have hvA : P.proj v = A := hp₁_proj v hv₁
      have hvq : P.proj v ∈ q.support := hp₂_proj v hv₂
      exact hA_notMem (hvA ▸ hvq)
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsupp : p.support = p₁.support ++ p₂.support := by
        simp [p, SimpleGraph.Walk.support_append]
      rw [hsupp, List.nodup_append]
      exact ⟨hp₁_path.support_nodup, hp₂_path.support_nodup, fun v hv₁ w hv₂ hvw ↦
        hdisj hv₁ (hvw ▸ hv₂)⟩
    refine ⟨p, hp_path, ?_, fun v hv ↦ ?_⟩
    · simp only [p, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      omega
    · have hsupp : p.support = p₁.support ++ p₂.support := by
        simp [p, SimpleGraph.Walk.support_append]
      rw [hsupp, List.mem_append] at hv
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      rcases hv with hv₁ | hv₂
      · exact Or.inl (hp₁_proj v hv₁)
      · exact Or.inr (hp₂_proj v hv₂)

/-- A simple path of length at least `2` from `y` to `x` never traverses the edge `s(x, y)`. -/
private theorem notMem_edges_of_isPath_two_le_length {G : SimpleGraph V} {x y : V}
    (p : G.Walk y x) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(x, y) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | cons hadj q =>
    rename_i z
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hy_not_q : y ∉ q.support := hnd.1
    have hq_path : q.IsPath := hp.of_cons
    have hq_len : 1 ≤ q.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    have hzx : z ≠ x := by
      intro h
      subst h
      cases q with
      | nil => simp at hq_len
      | cons _ r =>
        have hndq := hq_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndq
        exact hndq.1 r.end_mem_support
    constructor
    · rw [Sym2.eq_iff]
      rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · exact hadj.ne h2
      · exact hzx h1.symm
    · intro hmem
      have hy_mem : y ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
      exact hy_not_q hy_mem

/-- **Corollary 4.4** (`\label{cor:pgrf-cycle-leq}`, lifting form): every simple cycle in `G(P)`
lifts to a simple cycle in `G` of at least the same length. -/
theorem GraphPartition.exists_cycle_ge_length {G : SimpleGraph V} (P : GraphPartition G)
    {A : Quotient P.toSetoid} (c : P.partitionGraph.Walk A A) (hc : c.IsCycle) :
    ∃ (x : V) (c' : G.Walk x x), c'.IsCycle ∧ c.length ≤ c'.length := by
  cases c with
  | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
  | cons hadj q =>
    rename_i B
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
    have hc_len : 3 ≤ (SimpleGraph.Walk.cons hadj q).length := hc.three_le_length
    obtain ⟨-, x, hx, y, hy, hxy⟩ := P.partitionGraph_adj_iff.mp hadj
    obtain ⟨p, hp_path, hp_len, -⟩ := lift_path_in_partitionGraph P q hq_path hy hx
    let c' : G.Walk x x := SimpleGraph.Walk.cons hxy p
    have hlen2 : 2 ≤ p.length := by
      simp only [SimpleGraph.Walk.length_cons] at hc_len
      omega
    have hnot_mem : s(x, y) ∉ p.edges :=
      notMem_edges_of_isPath_two_le_length p hp_path hlen2
    have hc'_trail : c'.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnot_mem, hp_path.isTrail.edges_nodup⟩
    have hc'_cycle : c'.IsCycle :=
      SimpleGraph.Walk.IsCycle.mk
        (SimpleGraph.Walk.IsCircuit.mk hc'_trail (by simp [c']))
        (by simpa [c'] using hp_path.support_nodup)
    refine ⟨x, c', hc'_cycle, ?_⟩
    simp only [c', SimpleGraph.Walk.length_cons]
    omega

/-- **Corollary 4.4** (`\label{cor:pgrf-cycle-leq}`, forward direction): if every simple cycle in
`G` has length at most `k`, then every simple cycle in `G(P)` has length at most `k`. -/
theorem GraphPartition.cycle_length_le_of_forall_cycle_length_le {G : SimpleGraph V}
    (P : GraphPartition G) {k : ℕ}
    (hG : ∀ (x : V) (c : G.Walk x x), c.IsCycle → c.length ≤ k)
    {A : Quotient P.toSetoid} (c : P.partitionGraph.Walk A A) (hc : c.IsCycle) :
    c.length ≤ k := by
  obtain ⟨x, c', hc', hle⟩ := P.exists_cycle_ge_length c hc
  exact hle.trans (hG x c' hc')

/-- **Corollary 4.5**: if `G` is a tree, then `G(P)` is also
a tree for any partition `P`. -/
theorem GraphPartition.isTree_partitionGraph {G : SimpleGraph V} (P : GraphPartition G)
    (hG : G.IsTree) :
    P.partitionGraph.IsTree := by
  refine ⟨P.connected_partitionGraph hG.connected, fun A c hc ↦ ?_⟩
  obtain ⟨x, c', hc', -⟩ := P.exists_cycle_ge_length c hc
  exact hG.isAcyclic c' hc'

/-- Counterexample showing that the literal converse of Corollary 4.4
fails: contracting one edge of `cycleGraph 4` produces a partition-graph where every simple cycle
has length at most `3` (indeed `3`), while `cycleGraph 4` has a simple cycle of length `4`. -/
theorem counterexample_cor_pgrf_cycle_leq_iff :
    ∃ (G : SimpleGraph (Fin 4)) (P : GraphPartition G),
      G.Connected ∧
      (∀ (A : Quotient P.toSetoid) (c : P.partitionGraph.Walk A A), c.IsCycle → c.length ≤ 3) ∧
      (∃ (A : Quotient P.toSetoid) (c : P.partitionGraph.Walk A A), c.IsCycle ∧ c.length = 3) ∧
      (∃ (x : Fin 4) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) := by
  let G := SimpleGraph.cycleGraph 4
  let r : Fin 4 → Fin 3 := fun i ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  let s : Setoid (Fin 4) := Setoid.ker r
  have hadj01 : G.Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]
    right
    decide
  have hadj12 : G.Adj 1 2 := by
    rw [SimpleGraph.cycleGraph_adj]
    right
    decide
  have hadj23 : G.Adj 2 3 := by
    rw [SimpleGraph.cycleGraph_adj]
    right
    decide
  have hadj30 : G.Adj 3 0 := by
    rw [SimpleGraph.cycleGraph_adj]
    right
    decide
  have hG : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have h0 : ∀ z : Fin 4, G.Reachable 0 z := by
      intro z
      fin_cases z
      · exact SimpleGraph.Reachable.refl 0
      · exact hadj01.reachable
      · exact hadj01.reachable.trans hadj12.reachable
      · exact hadj30.symm.reachable
    exact (h0 x).symm.trans (h0 y)
  have hs : G.IsConnectedSetoid s := by
    intro v
    have : Nonempty {x : Fin 4 | s.r x v} := ⟨⟨v, rfl⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    rcases x with ⟨a, ha⟩
    rcases y with ⟨b, hb⟩
    change r a = r v at ha
    change r b = r v at hb
    fin_cases v <;> fin_cases a <;> fin_cases b <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact SimpleGraph.Adj.reachable (G := G.induce _) hadj01
      | exact SimpleGraph.Adj.reachable (G := G.induce _) hadj01.symm
      | (exfalso; simp [r] at ha hb)
  let P : GraphPartition G := ⟨s, hs⟩
  have hcard_le : ∀ (A : Quotient s) (c : P.partitionGraph.Walk A A), c.IsCycle → c.length ≤ 3 := by
    intro A c hc
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    let f : Quotient s → Fin 3 := Quotient.lift r (fun _ _ h ↦ h)
    have hf_inj : Function.Injective f := by
      intro X Y hXY
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective X
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective Y
      exact Quotient.sound hXY
    have hnd_map : (c.support.tail.map f).Nodup := hnd.map hf_inj
    have hle : (c.support.tail.map f).length ≤ Fintype.card (Fin 3) := hnd_map.length_le_card
    simpa [hlen] using hle
  have hQ02 : P.partitionGraph.Adj (P.proj 0) (P.proj 2) :=
    P.partitionGraph_adj_iff.mpr ⟨fun h ↦ by
      have : r 0 = r 2 := Quotient.exact h
      exact absurd this (by decide),
      1, P.mem_superVertex_iff.mpr (Quotient.sound (by decide : r 1 = r 0)),
      2, P.mem_superVertex_proj 2, hadj12⟩
  have hQ23 : P.partitionGraph.Adj (P.proj 2) (P.proj 3) :=
    P.partitionGraph_adj_iff.mpr ⟨fun h ↦ by
      have : r 2 = r 3 := Quotient.exact h
      exact absurd this (by decide),
      2, P.mem_superVertex_proj 2, 3, P.mem_superVertex_proj 3, hadj23⟩
  have hQ30 : P.partitionGraph.Adj (P.proj 3) (P.proj 0) :=
    P.partitionGraph_adj_iff.mpr ⟨fun h ↦ by
      have : r 3 = r 0 := Quotient.exact h
      exact absurd this (by decide),
      3, P.mem_superVertex_proj 3, 0, P.mem_superVertex_proj 0, hadj30⟩
  let c3 : P.partitionGraph.Walk (P.proj 0) (P.proj 0) :=
    SimpleGraph.Walk.cons hQ02 (SimpleGraph.Walk.cons hQ23 (SimpleGraph.Walk.cons hQ30 .nil))
  have hc3 : c3.IsCycle := by
    have hne02 : P.proj 0 ≠ P.proj 2 := hQ02.ne
    have hne23 : P.proj 2 ≠ P.proj 3 := hQ23.ne
    have hne30 : P.proj 3 ≠ P.proj 0 := hQ30.ne
    have htrail : c3.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def]
      simp [c3, hne02, hne23, hne30, hne02.symm, hne30.symm]
    exact SimpleGraph.Walk.IsCycle.mk
      (SimpleGraph.Walk.IsCircuit.mk htrail (by simp [c3]))
      (by simp [c3, hne23, hne30, hne02.symm])
  let c4 : G.Walk 0 0 :=
    SimpleGraph.Walk.cons hadj01
      (SimpleGraph.Walk.cons hadj12
        (SimpleGraph.Walk.cons hadj23 (SimpleGraph.Walk.cons hadj30 .nil)))
  have hc4 : c4.IsCycle := by
    have htrail : c4.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def]
      simp [c4]
    exact SimpleGraph.Walk.IsCycle.mk
      (SimpleGraph.Walk.IsCircuit.mk htrail (by simp [c4]))
      (by simp [c4])
  exact ⟨G, P, hG, hcard_le, ⟨P.proj 0, c3, hc3, rfl⟩, ⟨0, c4, hc4, rfl⟩⟩

end CycleLiftingAndTrees

/-! ### Section 4.2: Sharp Partitions, Coarse Partitions, and Compression -/

section SharpAndCoarse

variable {V : Type*}

/-- **Definition 4.6**: a partition `P` of `G` is `c`-sharp if
every super-vertex induces a subgraph of diameter at most `c`. -/
def GraphPartition.IsSharp {G : SimpleGraph V} (P : GraphPartition G) (c : ℕ) : Prop :=
  ∀ X : Quotient P.toSetoid, (G.induce (P.superVertex X)).diam ≤ c

/-- Characterization of `GraphPartition.IsSharp`. -/
theorem GraphPartition.isSharp_iff {G : SimpleGraph V} (P : GraphPartition G) (c : ℕ) :
    P.IsSharp c ↔ ∀ X : Quotient P.toSetoid, (G.induce (P.superVertex X)).diam ≤ c := by
  rfl

/-- Helper: within a single super-vertex `X` of a `c`-sharp partition of a finite graph, ambient
`G`-distance is at most `c`. -/
private theorem dist_le_of_mem_superVertex_of_isSharp [Finite V] {G : SimpleGraph V}
    {P : GraphPartition G} {c : ℕ} (hc : P.IsSharp c) {X : Quotient P.toSetoid}
    {a b : V} (ha : a ∈ P.superVertex X) (hb : b ∈ P.superVertex X) :
    G.dist a b ≤ c := by
  have hconn := P.connected_induce_superVertex X
  have : Nonempty (P.superVertex X) := ⟨⟨a, ha⟩⟩
  have hne_top : (G.induce (P.superVertex X)).ediam ≠ ⊤ :=
    (G.induce (P.superVertex X)).connected_iff_ediam_ne_top.mp hconn
  have hle_ind : (G.induce (P.superVertex X)).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤
      (G.induce (P.superVertex X)).diam :=
    SimpleGraph.dist_le_diam hne_top
  have hmap : G.dist a b ≤ (G.induce (P.superVertex X)).dist ⟨a, ha⟩ ⟨b, hb⟩ := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨a, ha⟩ ⟨b, hb⟩
    rw [← hp]
    let p' := p.map (SimpleGraph.Embedding.induce (P.superVertex X)).toHom
    have hlen : p'.length = p.length := SimpleGraph.Walk.length_map _ _
    rw [← hlen]
    exact SimpleGraph.dist_le p'
  exact (hmap.trans hle_ind).trans (hc X)

/-- Along any walk in `P.partitionGraph` for a `c`-sharp partition, ambient `G`-distance satisfies
`G.dist x y ≤ (c + 1) * q.length + c`. -/
private theorem dist_le_of_partitionWalk_of_isSharp [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {P : GraphPartition G} {c : ℕ} (hc : P.IsSharp c) :
    ∀ {A B : Quotient P.toSetoid} (q : P.partitionGraph.Walk A B)
      {x y : V}, x ∈ P.superVertex A → y ∈ P.superVertex B →
      G.dist x y ≤ (c + 1) * q.length + c
  | A, _, .nil, x, y, hx, hy => by
    simpa using dist_le_of_mem_superVertex_of_isSharp hc hx hy
  | A, B, .cons (v := A') hadj q, x, y, hx, hy => by
    obtain ⟨-, a, ha, b, hb, hab⟩ := P.partitionGraph_adj_iff.mp hadj
    have hxa : G.dist x a ≤ c := dist_le_of_mem_superVertex_of_isSharp hc hx ha
    have hab1 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
    have hby : G.dist b y ≤ (c + 1) * q.length + c :=
      dist_le_of_partitionWalk_of_isSharp hG hc q hb hy
    have ht1 : G.dist x b ≤ G.dist x a + G.dist a b := hG.dist_triangle
    have ht2 : G.dist x y ≤ G.dist x b + G.dist b y := hG.dist_triangle
    simp only [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Upper bound on `G`-distance from a `c`-sharp partition:
`G.dist x y ≤ (c + 1) * d_{G(P)}(φ x, φ y) + c`. -/
theorem GraphPartition.dist_le_of_isSharp [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {P : GraphPartition G} {c : ℕ} (hc : P.IsSharp c) (x y : V) :
    G.dist x y ≤ (c + 1) * P.partitionGraph.dist (P.proj x) (P.proj y) + c := by
  have hconnP := P.connected_partitionGraph hG
  obtain ⟨q, hq⟩ := hconnP.exists_walk_length_eq_dist (P.proj x) (P.proj y)
  rw [← hq]
  exact dist_le_of_partitionWalk_of_isSharp hG hc q
    (P.mem_superVertex_proj x) (P.mem_superVertex_proj y)

/-- **Theorem 4.7**: if `P` is a `c`-sharp partition on a
finite connected graph `G`, then the natural projection `φ : G → G(P)` is a
`(c + 1, 1, 0)`-quasi-isometry. -/
theorem GraphPartition.isGraphQuasiIsometry_of_isSharp [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {P : GraphPartition G} {c : ℕ} (hc : P.IsSharp c) :
    IsGraphQuasiIsometry G P.partitionGraph (c + 1) 1 0 P.proj := by
  rw [isGraphQuasiIsometry_iff]
  refine ⟨⟨by omega, fun x y ↦ ?_⟩, fun X ↦ ?_⟩
  · have hlo_nat := P.dist_le_of_isSharp hG hc x y
    have hhi_nat := P.dist_partitionGraph_le hG x y
    have hlo_real : (G.dist x y : ℝ) ≤
        ((c + 1 : ℕ) : ℝ) * (P.partitionGraph.dist (P.proj x) (P.proj y) : ℝ) + (c : ℝ) := by
      exact_mod_cast hlo_nat
    have hhi_real : (P.partitionGraph.dist (P.proj x) (P.proj y) : ℝ) ≤ (G.dist x y : ℝ) := by
      exact_mod_cast hhi_nat
    have hc_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
    have hnn : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    constructor
    · have h1 : (G.dist x y : ℝ) - ((c + 1 : ℕ) : ℝ) ≤
          ((c + 1 : ℕ) : ℝ) * (P.partitionGraph.dist (P.proj x) (P.proj y) : ℝ) := by
        push_cast at hlo_real ⊢
        linarith
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / ((c + 1 : ℕ) : ℝ))
      have hL : (1 / ((c + 1 : ℕ) : ℝ)) * ((G.dist x y : ℝ) - ((c + 1 : ℕ) : ℝ)) =
          (1 / ((c + 1 : ℕ) : ℝ)) * (G.dist x y : ℝ) - 1 := by
        field_simp
      have hR : (1 / ((c + 1 : ℕ) : ℝ)) *
          (((c + 1 : ℕ) : ℝ) * (P.partitionGraph.dist (P.proj x) (P.proj y) : ℝ)) =
          (P.partitionGraph.dist (P.proj x) (P.proj y) : ℝ) := by
        field_simp
      rw [hL, hR] at hm
      simpa using hm
    · push_cast
      nlinarith
  · obtain ⟨x, rfl⟩ := P.proj_surjective X
    exact ⟨x, by simp⟩

/-- **Definition 4.8**: a partition `P` of `G` is `b`-coarse if
every super-vertex induces a subgraph of diameter at least `b`. -/
def GraphPartition.IsCoarse {G : SimpleGraph V} (P : GraphPartition G) (b : ℕ) : Prop :=
  ∀ X : Quotient P.toSetoid, b ≤ (G.induce (P.superVertex X)).diam

/-- Characterization of `GraphPartition.IsCoarse`. -/
theorem GraphPartition.isCoarse_iff {G : SimpleGraph V} (P : GraphPartition G) (b : ℕ) :
    P.IsCoarse b ↔ ∀ X : Quotient P.toSetoid, b ≤ (G.induce (P.superVertex X)).diam := by
  rfl

/-- Every super-vertex of diameter at least `b` contains at least `b + 1` vertices. -/
theorem GraphPartition.add_one_le_card_superVertex [Fintype V] {G : SimpleGraph V}
    {P : GraphPartition G} [DecidableEq (Quotient P.toSetoid)] {b : ℕ} (hb : P.IsCoarse b)
    (X : Quotient P.toSetoid) :
    b + 1 ≤ (Finset.univ.filter (fun v : V ↦ P.proj v = X)).card := by
  classical
  have hconn := P.connected_induce_superVertex X
  have : Nonempty (P.superVertex X) := ⟨⟨(P.superVertex_nonempty X).choose,
    (P.superVertex_nonempty X).choose_spec⟩⟩
  have hne_top : (G.induce (P.superVertex X)).ediam ≠ ⊤ :=
    (G.induce (P.superVertex X)).connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u, v, huv⟩ := (G.induce (P.superVertex X)).exists_edist_eq_ediam_of_ne_top hne_top
  have hdist_diam : (G.induce (P.superVertex X)).dist u v = (G.induce (P.superVertex X)).diam := by
    rw [SimpleGraph.dist, SimpleGraph.diam, huv]
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hnd : (p.support.map Subtype.val).Nodup := hp_path.support_nodup.map Subtype.val_injective
  have hsub : (p.support.map Subtype.val).toFinset ⊆
      Finset.univ.filter (fun w : V ↦ P.proj w = X) := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
  have hcard_le := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, SimpleGraph.Walk.length_support,
    hp_len, hdist_diam] at hcard_le
  have hdiam_ge : b ≤ (G.induce (P.superVertex X)).diam := hb X
  omega

/-- Compression bound (Section 4, line 478): if `P` is a `b`-coarse partition of a finite graph
`G`, then `(b + 1) * |G(P)| ≤ |G|`. -/
theorem GraphPartition.card_partitionGraph_le_of_isCoarse [Fintype V]
    {G : SimpleGraph V} {P : GraphPartition G} {b : ℕ} (hb : P.IsCoarse b)
    [Fintype (Quotient P.toSetoid)] :
    (b + 1) * Fintype.card (Quotient P.toSetoid) ≤ Fintype.card V := by
  classical
  have hsum : ∑ X : Quotient P.toSetoid,
      (Finset.univ.filter (fun v : V ↦ P.proj v = X)).card = Fintype.card V := by
    rw [Fintype.card]
    exact (Finset.card_eq_sum_card_fiberwise (f := P.proj) (s := Finset.univ) (t := Finset.univ)
      (fun a _ ↦ Finset.mem_univ _)).symm
  have hle : ∑ _X : Quotient P.toSetoid, (b + 1) ≤
      ∑ X : Quotient P.toSetoid, (Finset.univ.filter (fun v : V ↦ P.proj v = X)).card :=
    Finset.sum_le_sum fun X _ ↦ P.add_one_le_card_superVertex hb X
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hsum] at hle
  exact hle

/-- Real-valued compression bound (Section 4, line 478):
`|G(P)| ≤ (1 / (b + 1)) * |G|`. -/
theorem GraphPartition.card_partitionGraph_le_div_of_isCoarse [Fintype V]
    {G : SimpleGraph V} {P : GraphPartition G} {b : ℕ} (hb : P.IsCoarse b)
    [Fintype (Quotient P.toSetoid)] :
    (Fintype.card (Quotient P.toSetoid) : ℝ) ≤ (1 / ((b + 1 : ℕ) : ℝ)) * (Fintype.card V : ℝ) := by
  have hnat : (b + 1) * Fintype.card (Quotient P.toSetoid) ≤ Fintype.card V :=
    P.card_partitionGraph_le_of_isCoarse hb
  have hreal : ((b + 1 : ℕ) : ℝ) * (Fintype.card (Quotient P.toSetoid) : ℝ) ≤
      (Fintype.card V : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ))
  have hL : (1 / ((b + 1 : ℕ) : ℝ)) *
      (((b + 1 : ℕ) : ℝ) * (Fintype.card (Quotient P.toSetoid) : ℝ)) =
      (Fintype.card (Quotient P.toSetoid) : ℝ) := by
    field_simp
  rwa [hL] at hm

/-- Helper: constructing the Step 1 + Step 2 greedy completely-free partition of Example 4.9
(lines 492–497) from a maximal `2`-packing `C` of a finite connected graph `G`. -/
private theorem exists_maximal_two_packing_partition [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ (P : GraphPartition G) (C : Finset V),
      P.IsSharp 4 ∧
      (∀ X : Quotient P.toSetoid, ∃ c ∈ C,
        c ∈ P.superVertex X ∧ ∀ u : V, G.Adj c u → u ∈ P.superVertex X) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Pack : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦
      ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 3 ≤ G.dist c₁ c₂
  have hPack_ne : Pack.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image Pack Finset.card hPack_ne
  have hC_sep : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 3 ≤ G.dist c₁ c₂ :=
    (Finset.mem_filter.mp hC_mem).2
  have hC_cov : ∀ v : V, ∃ c ∈ C, G.dist c v ≤ 2 := by
    intro v
    by_contra hnone
    push Not at hnone
    have hv_not : v ∉ C := by
      intro hvC
      have := hnone v hvC
      simp at this
    have hins_mem : insert v C ∈ Pack := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
      rw [Finset.mem_insert] at hc₁ hc₂
      rcases hc₁ with rfl | hc₁ <;> rcases hc₂ with rfl | hc₂
      · exact absurd rfl hne
      · rw [SimpleGraph.dist_comm]
        exact hnone c₂ hc₂
      · exact hnone c₁ hc₁
      · exact hC_sep c₁ hc₁ c₂ hc₂ hne
    have hle := hC_max (insert v C) hins_mem
    rw [Finset.card_insert_of_notMem hv_not] at hle
    omega
  -- Map each vertex `v` to its unique center `c ∈ C` with `G.dist c v ≤ 1`, if one exists,
  -- otherwise to an arbitrary center `c ∈ C` with `G.dist c v ≤ 2`.
  let rep : V → V := fun v ↦
    if h1 : ∃ c ∈ C, G.dist c v ≤ 1 then h1.choose else (hC_cov v).choose
  have hrep_mem : ∀ v : V, rep v ∈ C := by
    intro v
    dsimp only [rep]
    split_ifs with h1
    · exact h1.choose_spec.1
    · exact (hC_cov v).choose_spec.1
  have hrep_dist : ∀ v : V, G.dist (rep v) v ≤ 2 := by
    intro v
    dsimp only [rep]
    split_ifs with h1
    · exact h1.choose_spec.2.trans (by omega)
    · exact (hC_cov v).choose_spec.2
  have hrep_eq_of_le_one : ∀ {c v : V}, c ∈ C → G.dist c v ≤ 1 → rep v = c := by
    intro c v hc hle
    have h1 : ∃ c' ∈ C, G.dist c' v ≤ 1 := ⟨c, hc, hle⟩
    have hspec := h1.choose_spec
    have hrep_v : rep v = h1.choose := by simp only [rep, h1, ↓reduceDIte]
    rw [hrep_v]
    by_contra hne
    have hsep := hC_sep h1.choose hspec.1 c hc hne
    have htri : G.dist h1.choose c ≤ G.dist h1.choose v + G.dist v c := hG.dist_triangle
    have hcomm : G.dist v c = G.dist c v := SimpleGraph.dist_comm
    omega
  have hrep_idem : ∀ v : V, rep (rep v) = rep v := fun v ↦
    hrep_eq_of_le_one (hrep_mem v) (by simp)
  have hreach_center : ∀ (v : V),
      let S := {x : V | (Setoid.ker rep).r x v}
      ∀ x (hx : x ∈ S),
        (G.induce S).Reachable ⟨rep v, hrep_idem v⟩ ⟨x, hx⟩ ∧
        (G.induce S).dist ⟨rep v, hrep_idem v⟩ ⟨x, hx⟩ ≤ 2 := by
    intro v S x hx
    have hx_rep : rep x = rep v := hx
    have hdist : G.dist (rep v) x ≤ 2 := hx_rep ▸ hrep_dist x
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist (rep v) x
    have hlen : w.length ≤ 2 := hw ▸ hdist
    cases w with
    | nil =>
      have heq : (⟨rep v, hrep_idem v⟩ : {z : V // z ∈ S}) = ⟨rep v, hx⟩ := Subtype.ext rfl
      exact ⟨by rw [heq], by rw [heq, SimpleGraph.dist_self]; omega⟩
    | cons hadj1 q =>
      rename_i u
      cases q with
      | nil =>
        have hadj_ind : (G.induce S).Adj ⟨rep v, hrep_idem v⟩ ⟨x, hx⟩ := hadj1
        exact ⟨hadj_ind.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ind).le.trans
          (Nat.le_succ 1)⟩
      | cons hadj2 r =>
        cases r with
        | nil =>
          have hu_in : u ∈ S :=
            hrep_eq_of_le_one (hrep_mem v) (SimpleGraph.dist_eq_one_iff_adj.mpr hadj1).le
          have h1 : (G.induce S).Adj ⟨rep v, hrep_idem v⟩ ⟨u, hu_in⟩ := hadj1
          have h2 : (G.induce S).Adj ⟨u, hu_in⟩ ⟨x, hx⟩ := hadj2
          exact ⟨h1.reachable.trans h2.reachable,
            SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
  let P : GraphPartition G :=
    { toSetoid := Setoid.ker rep
      connected_classes := by
        intro v
        let S := {x : V | (Setoid.ker rep).r x v}
        have : Nonempty {x : V // x ∈ S} := ⟨⟨rep v, hrep_idem v⟩⟩
        refine SimpleGraph.Connected.mk fun a b ↦ ?_
        exact ((hreach_center v a.1 a.2).1).symm.trans (hreach_center v b.1 b.2).1 }
  have hsharp : P.IsSharp 4 := by
    rw [P.isSharp_iff]
    intro X
    obtain ⟨v, rfl⟩ := P.proj_surjective X
    have hconn := P.connected_induce_superVertex (P.proj v)
    have hedi : (G.induce (P.superVertex (P.proj v))).ediam ≤ (4 : ℕ∞) := by
      rw [SimpleGraph.ediam_le_iff]
      intro ⟨a, ha⟩ ⟨b, hb⟩
      rw [← (hconn ⟨a, ha⟩ ⟨b, hb⟩).coe_dist_eq_edist]
      have hset : P.superVertex (P.proj v) = {x : V | (Setoid.ker rep).r x v} := by
        ext x
        exact P.mem_superVertex_iff.trans P.proj_eq_iff
      have ha' : a ∈ {x : V | (Setoid.ker rep).r x v} := hset ▸ ha
      have hb' : b ∈ {x : V | (Setoid.ker rep).r x v} := hset ▸ hb
      have hrep_in : rep v ∈ P.superVertex (P.proj v) := hset.symm ▸ hrep_idem v
      let f : G.induce {x : V | (Setoid.ker rep).r x v} →g G.induce (P.superVertex (P.proj v)) :=
        ⟨fun ⟨z, hz⟩ ↦ ⟨z, hset.symm ▸ hz⟩, fun h ↦ h⟩
      have hda : (G.induce (P.superVertex (P.proj v))).dist ⟨rep v, hrep_in⟩ ⟨a, ha⟩ ≤ 2 := by
        have h1 := f.dist_le (hreach_center v a ha').1
        have h2 := (hreach_center v a ha').2
        exact h1.trans h2
      have hdb : (G.induce (P.superVertex (P.proj v))).dist ⟨rep v, hrep_in⟩ ⟨b, hb⟩ ≤ 2 := by
        have h1 := f.dist_le (hreach_center v b hb').1
        have h2 := (hreach_center v b hb').2
        exact h1.trans h2
      have htri := hconn.dist_triangle
        (u := ⟨a, ha⟩) (v := ⟨rep v, hrep_in⟩) (w := ⟨b, hb⟩)
      have hcomm : (G.induce (P.superVertex (P.proj v))).dist ⟨a, ha⟩ ⟨rep v, hrep_in⟩ =
          (G.induce (P.superVertex (P.proj v))).dist ⟨rep v, hrep_in⟩ ⟨a, ha⟩ :=
        SimpleGraph.dist_comm
      exact_mod_cast (show (G.induce (P.superVertex (P.proj v))).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤ 4 by omega)
    have hne : (G.induce (P.superVertex (P.proj v))).ediam ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hedi
    rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne]
    exact hedi
  refine ⟨P, C, hsharp, fun X ↦ ?_⟩
  obtain ⟨v, rfl⟩ := P.proj_surjective X
  refine ⟨rep v, hrep_mem v, ?_, fun u hadj ↦ ?_⟩
  · exact P.mem_superVertex_iff.mpr (P.proj_eq_iff.mpr (hrep_idem v))
  · exact P.mem_superVertex_iff.mpr (P.proj_eq_iff.mpr
      (hrep_eq_of_le_one (hrep_mem v) (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le))

/-- **Example 4.9** (lines 483–498, sharpened universal bound): every finite connected graph `G`
with at least two vertices (`Nontrivial V`) admits a `4`-sharp, `1`-coarse partition (hence a
`(5, 1, 0)`-quasi-isometry with `|G(P)| ≤ |G| / 2`). -/
theorem exists_four_sharp_one_coarse_partition [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ P : GraphPartition G, P.IsSharp 4 ∧ P.IsCoarse 1 := by
  obtain ⟨P, C, hsharp, hcov⟩ := exists_maximal_two_packing_partition hG
  refine ⟨P, hsharp, ?_⟩
  rw [P.isCoarse_iff]
  intro X
  obtain ⟨c, -, hc, hadj_mem⟩ := hcov X
  obtain ⟨w, hw_ne⟩ := exists_ne c
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c w
  cases p with
  | nil => exact absurd rfl hw_ne
  | cons hadj _ =>
    rename_i u _
    have hu : u ∈ P.superVertex X := hadj_mem u hadj
    have hconn := P.connected_induce_superVertex X
    have : Nonempty (P.superVertex X) := ⟨⟨c, hc⟩⟩
    have hne : (G.induce (P.superVertex X)).ediam ≠ ⊤ :=
      (G.induce (P.superVertex X)).connected_iff_ediam_ne_top.mp hconn
    have hadj_ind : (G.induce (P.superVertex X)).Adj ⟨c, hc⟩ ⟨u, hu⟩ := hadj
    have h1 : (G.induce (P.superVertex X)).dist ⟨c, hc⟩ ⟨u, hu⟩ = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj_ind
    have hle := SimpleGraph.dist_le_diam hne (u := ⟨c, hc⟩) (v := ⟨u, hu⟩)
    omega

/-- **Example 4.9** (lines 483–498, sharp `2`-coarse condition): if every vertex of a finite
connected graph `G` has two non-adjacent neighbors (e.g., `G` is triangle-free with minimum degree
at least `2`), then the completely-free greedy partition is `4`-sharp and `2`-coarse. -/
theorem exists_four_sharp_two_coarse_partition [Finite V] {G : SimpleGraph V}
    (hG : G.Connected)
    (hnonadj : ∀ v : V, ∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂) :
    ∃ P : GraphPartition G, P.IsSharp 4 ∧ P.IsCoarse 2 := by
  obtain ⟨P, C, hsharp, hcov⟩ := exists_maximal_two_packing_partition hG
  refine ⟨P, hsharp, ?_⟩
  rw [P.isCoarse_iff]
  intro X
  obtain ⟨c, -, hc, hadj_mem⟩ := hcov X
  obtain ⟨u₁, u₂, h1, h2, hne12, hnadj⟩ := hnonadj c
  have hu₁ : u₁ ∈ P.superVertex X := hadj_mem u₁ h1
  have hu₂ : u₂ ∈ P.superVertex X := hadj_mem u₂ h2
  have hconn := P.connected_induce_superVertex X
  have : Nonempty (P.superVertex X) := ⟨⟨c, hc⟩⟩
  have hne : (G.induce (P.superVertex X)).ediam ≠ ⊤ :=
    (G.induce (P.superVertex X)).connected_iff_ediam_ne_top.mp hconn
  have hpos : 0 < (G.induce (P.superVertex X)).dist ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ :=
    hconn.pos_dist_of_ne (fun h ↦ hne12 (congrArg Subtype.val h))
  have hne1 : (G.induce (P.superVertex X)).dist ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ≠ 1 := by
    intro hd1
    have hadj_ind : (G.induce (P.superVertex X)).Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ :=
      SimpleGraph.dist_eq_one_iff_adj.mp hd1
    exact hnadj hadj_ind
  have hle := SimpleGraph.dist_le_diam hne (u := ⟨u₁, hu₁⟩) (v := ⟨u₂, hu₂⟩)
  omega

/-- Counterexample showing that Example 4.9 (lines 492–497) does not always produce a `2`-coarse
partition on arbitrary connected graphs (even with minimum degree `2`): the complete graph `K_3`
(`⊤ : SimpleGraph (Fin 3)`) is finite and connected, yet no partition of `K_3` is `2`-coarse
because every induced subgraph of `K_3` has diameter at most `1`. -/
theorem counterexample_example_4_9_two_coarse :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ ∀ P : GraphPartition G, ¬ P.IsCoarse 2 := by
  intro G
  have hG : G.Connected := SimpleGraph.connected_top
  refine ⟨hG, fun P hcoarse ↦ ?_⟩
  have h2 : 2 ≤ (G.induce (P.superVertex (P.proj 0))).diam :=
    (P.isCoarse_iff 2).mp hcoarse (P.proj 0)
  have hconn := P.connected_induce_superVertex (P.proj 0)
  have hedi : (G.induce (P.superVertex (P.proj 0))).ediam ≤ (1 : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro a b
    rw [← (hconn a b).coe_dist_eq_edist]
    by_cases hab : a = b
    · subst hab; simp
    · have hadj : (G.induce (P.superVertex (P.proj 0))).Adj a b :=
        fun h ↦ hab (Subtype.ext h)
      have h1 : (G.induce (P.superVertex (P.proj 0))).dist a b = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [h1]
      exact le_rfl
  have hne : (G.induce (P.superVertex (P.proj 0))).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hedi
  have hdiam_le : (G.induce (P.superVertex (P.proj 0))).diam ≤ 1 := by
    rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.diam, ENat.natCast_toNat hne]
    exact hedi
  omega

end SharpAndCoarse

end Papers.arxiv_2111_13238
