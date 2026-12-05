module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import CslibFrontier.Computability.BranchingProgram.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Core Definitions for Cost-Constrained Minimal Steiner Tree Enumeration

This module formalizes the foundational definitions of Yuya Sasaki's paper
*Cost-constrained Minimal Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`):

- **Section 2.1 (`main.tex:374-389`)**: Steiner trees (`IsSteinerTree`, `steinerCost`), minimal
  Steiner trees (`IsMinimalSteinerTree`), and the minimum-cost Steiner tree problem
  (`minSteinerCost`, `IsOptimalSteinerTree`).
- **Section 3 (`main.tex:455-457`)**: Cost-constrained minimal Steiner trees
  (`IsCostConstrainedMinimalSteinerTree`).
- **Section 2.2 & Section 3.2 (`main.tex:394-408`, `518-642`)**: Ordered edge frontiers
  (`processedEdges`, `unprocessedEdges`, `frontier`), the five frontier node attributes
  (`SameComp`, `unprocessedCount`, `terminalCount`, `presentDeg`, `steinerCost`), the node-merge
  equivalence relation (`FrontierEquiv`), the literal sink predicates (`paperIsOneSink`,
  `isZeroSink`), the repaired 1-sink predicate (`repairedIsOneSink`), and the layered BDD carrier
  (`LayeredBDD`) with exact root-to-sink evaluation and compilation to
  `Cslib.BranchingPrograms.BranchingProgram`.
-/

public section

namespace Papers.arxiv_2104_06696

open SimpleGraph

/-! ### Section 2.1: Steiner Trees and Minimal Steiner Trees -/

section SteinerDefs

variable {V : Type*} {W : Type*}

/-- The finite set of vertices incident to a single unordered edge `e : Sym2 V`. -/
@[expose] def sym2Verts [DecidableEq V] (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun _ _ ↦ Finset.pair_comm _ _⟩ e

@[simp] theorem mem_sym2Verts [DecidableEq V] {e : Sym2 V} {v : V} :
    v ∈ sym2Verts e ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ a b => simp [sym2Verts]

/-- The finite set of vertices incident to at least one edge in `S`. -/
@[expose] def edgeVerts [DecidableEq V] (S : Finset (Sym2 V)) : Finset V :=
  S.biUnion sym2Verts

@[simp] theorem mem_edgeVerts [DecidableEq V] {S : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVerts S ↔ ∃ e ∈ S, v ∈ e := by
  simp [edgeVerts]

@[simp] theorem edgeVerts_empty [DecidableEq V] :
    edgeVerts (∅ : Finset (Sym2 V)) = ∅ := by
  simp [edgeVerts]

/-- The vertex set spanned by a terminal set `T` together with all endpoints of edges in `S`. -/
@[expose] def treeVerts (T : Finset V) (S : Finset (Sym2 V)) : Set V :=
  (T : Set V) ∪ {v | ∃ e ∈ S, v ∈ e}

theorem treeVerts_eq_union (T : Finset V) (S : Finset (Sym2 V)) :
    treeVerts T S = (T : Set V) ∪ {v | ∃ e ∈ S, v ∈ e} :=
  rfl

theorem mem_treeVerts_iff {T : Finset V} {S : Finset (Sym2 V)} {v : V} :
    v ∈ treeVerts T S ↔ v ∈ T ∨ ∃ e ∈ S, v ∈ e :=
  Iff.rfl

/-- Definition 1 (`main.tex:374-376`): a finite edge subset `S ⊆ E(G)` is a **Steiner tree**
for terminal set `T` if its edge-induced subgraph on `T ∪ V(S)` is a tree (connected and
acyclic). -/
structure IsSteinerTree (G : SimpleGraph V) (T : Finset V) (S : Finset (Sym2 V)) : Prop where
  /-- All edges of `S` belong to `G`. -/
  subset_edgeSet : (S : Set (Sym2 V)) ⊆ G.edgeSet
  /-- The edge-induced subgraph of `S` on `T ∪ V(S)` is a tree. -/
  isTree : ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).IsTree

/-- Characterization of `IsSteinerTree`. -/
theorem isSteinerTree_iff {G : SimpleGraph V} {T : Finset V} {S : Finset (Sym2 V)} :
    IsSteinerTree G T S ↔
      (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).IsTree :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Cost of an edge subset `S` under edge weight function `c` (`main.tex:375`). -/
@[expose] def steinerCost [AddCommMonoid W] (c : Sym2 V → W) (S : Finset (Sym2 V)) : W :=
  ∑ e ∈ S, c e

theorem steinerCost_eq_sum [AddCommMonoid W] (c : Sym2 V → W) (S : Finset (Sym2 V)) :
    steinerCost c S = ∑ e ∈ S, c e :=
  rfl

@[simp] theorem steinerCost_empty [AddCommMonoid W] (c : Sym2 V → W) :
    steinerCost c ∅ = 0 := by
  simp [steinerCost]

theorem steinerCost_insert [DecidableEq V] [AddCommMonoid W] (c : Sym2 V → W)
    {S : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ S) :
    steinerCost c (insert e S) = c e + steinerCost c S := by
  simp [steinerCost, Finset.sum_insert he]

theorem steinerCost_union [DecidableEq V] [AddCommMonoid W] (c : Sym2 V → W)
    {S₁ S₂ : Finset (Sym2 V)} (hdisj : Disjoint S₁ S₂) :
    steinerCost c (S₁ ∪ S₂) = steinerCost c S₁ + steinerCost c S₂ := by
  simp [steinerCost, Finset.sum_union hdisj]

/-- Definition 2 (`main.tex:382-384`): a Steiner tree `S` is **minimal** if removing any edge
`e ∈ S` ceases to be a Steiner tree. -/
structure IsMinimalSteinerTree [DecidableEq V] (G : SimpleGraph V) (T : Finset V)
    (S : Finset (Sym2 V)) : Prop where
  /-- `S` is a Steiner tree for `T`. -/
  isSteinerTree : IsSteinerTree G T S
  /-- No proper single-edge deletion remains a Steiner tree. -/
  not_erase : ∀ e ∈ S, ¬ IsSteinerTree G T (S.erase e)

/-- Characterization of `IsMinimalSteinerTree`. -/
theorem isMinimalSteinerTree_iff [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    {S : Finset (Sym2 V)} :
    IsMinimalSteinerTree G T S ↔
      IsSteinerTree G T S ∧ ∀ e ∈ S, ¬ IsSteinerTree G T (S.erase e) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Number of edges in `S` incident to vertex `v`. For loopless edge sets (`S ⊆ G.edgeSet`),
this equals the degree of `v` in `fromEdgeSet S`. -/
@[expose] def incidentCount [DecidableEq V] (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (v ∈ ·)).card

theorem incidentCount_eq_card_filter [DecidableEq V] (S : Finset (Sym2 V)) (v : V) :
    incidentCount S v = (S.filter (v ∈ ·)).card :=
  rfl

@[simp] theorem incidentCount_empty [DecidableEq V] (v : V) :
    incidentCount (∅ : Finset (Sym2 V)) v = 0 := by
  simp [incidentCount]

theorem incidentCount_insert [DecidableEq V] {S : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∉ S) (v : V) :
    incidentCount (insert e S) v = incidentCount S v + if v ∈ e then 1 else 0 := by
  unfold incidentCount
  rw [Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem]
    · simp [he]
  · simp

theorem incidentCount_union [DecidableEq V] {S₁ S₂ : Finset (Sym2 V)}
    (hdisj : Disjoint S₁ S₂) (v : V) :
    incidentCount (S₁ ∪ S₂) v = incidentCount S₁ v + incidentCount S₂ v := by
  unfold incidentCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

theorem incidentCount_pos_iff [DecidableEq V] {S : Finset (Sym2 V)} {v : V} :
    0 < incidentCount S v ↔ ∃ e ∈ S, v ∈ e := by
  simp [incidentCount, Finset.card_pos, Finset.Nonempty]

/-- Definition 3 (`main.tex:387-389`): minimum cost among all Steiner trees for `(G, T)`
(`0` when no Steiner tree exists). -/
noncomputable def minSteinerCost (G : SimpleGraph V) (T : Finset V) (c : Sym2 V → ℕ) : ℕ :=
  sInf {w | ∃ S, IsSteinerTree G T S ∧ steinerCost c S = w}

theorem minSteinerCost_eq_sInf (G : SimpleGraph V) (T : Finset V) (c : Sym2 V → ℕ) :
    minSteinerCost G T c = sInf {w | ∃ S, IsSteinerTree G T S ∧ steinerCost c S = w} := by
  rfl

/-- Definition 3 (`main.tex:387-389`): `S` is an **optimal Steiner tree** if it is a Steiner
tree of minimum cost. -/
structure IsOptimalSteinerTree (G : SimpleGraph V) (T : Finset V) (c : Sym2 V → ℕ)
    (S : Finset (Sym2 V)) : Prop where
  /-- `S` is a Steiner tree for `T`. -/
  isSteinerTree : IsSteinerTree G T S
  /-- No Steiner tree has strictly smaller cost. -/
  cost_le : ∀ S', IsSteinerTree G T S' → steinerCost c S ≤ steinerCost c S'

/-- Problem definition (`main.tex:455-457`): `S` is a **cost-constrained minimal Steiner tree**
with threshold `θ` if it is a minimal Steiner tree of cost at most `θ`. -/
structure IsCostConstrainedMinimalSteinerTree [DecidableEq V] [AddCommMonoid W] [LE W]
    (G : SimpleGraph V) (T : Finset V) (c : Sym2 V → W) (θ : W)
    (S : Finset (Sym2 V)) : Prop where
  /-- `S` is a minimal Steiner tree for `T`. -/
  isMinimalSteinerTree : IsMinimalSteinerTree G T S
  /-- The cost of `S` does not exceed the threshold `θ`. -/
  cost_le : steinerCost c S ≤ θ

end SteinerDefs

/-! ### Section 3.2: Ordered Edge Frontiers and Node Attributes -/

section FrontierDefs

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- Processed edges after `i` steps: `{edges j | j < i}` (`E^{\le i}`, `main.tex:522`). -/
@[expose] def processedEdges (edges : Fin m → Sym2 V) (i : ℕ) : Finset (Sym2 V) :=
  (Finset.univ.filter fun j : Fin m ↦ j.val < i).image edges

/-- Unprocessed edges after `i` steps: `{edges j | i ≤ j}` (`E^{> i}`, `main.tex:522`). -/
@[expose] def unprocessedEdges (edges : Fin m → Sym2 V) (i : ℕ) : Finset (Sym2 V) :=
  (Finset.univ.filter fun j : Fin m ↦ i ≤ j.val).image edges

@[simp] theorem processedEdges_zero (edges : Fin m → Sym2 V) :
    processedEdges edges 0 = ∅ := by
  ext e
  simp [processedEdges]

@[simp] theorem unprocessedEdges_zero (edges : Fin m → Sym2 V) :
    unprocessedEdges edges 0 = Finset.univ.image edges := by
  ext e
  simp [unprocessedEdges]

@[simp] theorem processedEdges_self (edges : Fin m → Sym2 V) :
    processedEdges edges m = Finset.univ.image edges := by
  ext e
  simp [processedEdges]

@[simp] theorem unprocessedEdges_self (edges : Fin m → Sym2 V) :
    unprocessedEdges edges m = ∅ := by
  ext e
  simp [unprocessedEdges, not_le.mpr (Fin.is_lt _)]

theorem processedEdges_succ (edges : Fin m → Sym2 V) {i : ℕ} (hi : i < m) :
    processedEdges edges (i + 1) = insert (edges ⟨i, hi⟩) (processedEdges edges i) := by
  ext e
  simp only [processedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · exact Or.inl (congrArg edges (Fin.ext heq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨i, hi⟩, Nat.lt_succ_self i, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

theorem unprocessedEdges_eq_insert_succ (edges : Fin m → Sym2 V) {i : ℕ} (hi : i < m) :
    unprocessedEdges edges i = insert (edges ⟨i, hi⟩) (unprocessedEdges edges (i + 1)) := by
  ext e
  simp only [unprocessedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases eq_or_lt_of_le hj with heq | hlt
    · exact Or.inl (congrArg edges (Fin.ext heq.symm))
    · exact Or.inr ⟨j, hlt, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨i, hi⟩, le_rfl, rfl⟩
    · exact ⟨j, Nat.le_of_succ_le hj, rfl⟩

theorem disjoint_processedEdges_unprocessedEdges {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (i : ℕ) :
    Disjoint (processedEdges edges i) (unprocessedEdges edges i) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [processedEdges, unprocessedEdges, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at h1 h2
  obtain ⟨j₁, hj₁, rfl⟩ := h1
  obtain ⟨j₂, hj₂, heq⟩ := h2
  have := hinj heq
  subst this
  omega

/-- Frontier vertex set at step `i` (`\mathcal{F}_i`, `main.tex:523`): vertices incident to both
processed edges `E^{\le i}` and unprocessed edges `E^{> i}`. -/
@[expose] def frontier (edges : Fin m → Sym2 V) (i : ℕ) : Finset V :=
  edgeVerts (processedEdges edges i) ∩ edgeVerts (unprocessedEdges edges i)

theorem mem_frontier_iff {edges : Fin m → Sym2 V} {i : ℕ} {v : V} :
    v ∈ frontier edges i ↔
      (∃ e ∈ processedEdges edges i, v ∈ e) ∧ (∃ e ∈ unprocessedEdges edges i, v ∈ e) := by
  simp [frontier]

@[simp] theorem frontier_zero (edges : Fin m → Sym2 V) :
    frontier edges 0 = ∅ := by
  simp [frontier, edgeVerts]

@[simp] theorem frontier_self (edges : Fin m → Sym2 V) :
    frontier edges m = ∅ := by
  simp [frontier, edgeVerts]

/-- Connected-component equivalence relation `id_n(u) = id_n(v)` induced by edge subset `S`
(`main.tex:546-547`). -/
def SameComp {V : Type*} (S : Finset (Sym2 V)) (u v : V) : Prop :=
  (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v

omit [DecidableEq V] in
theorem sameComp_iff {S : Finset (Sym2 V)} {u v : V} :
    SameComp S u v ↔ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable u v := by
  rfl

omit [DecidableEq V] in
theorem sameComp_refl (S : Finset (Sym2 V)) (v : V) : SameComp S v v :=
  SimpleGraph.Reachable.refl v

omit [DecidableEq V] in
theorem sameComp_symm {S : Finset (Sym2 V)} {u v : V} (h : SameComp S u v) : SameComp S v u :=
  h.symm

omit [DecidableEq V] in
theorem sameComp_trans {S : Finset (Sym2 V)} {u v w : V}
    (h1 : SameComp S u v) (h2 : SameComp S v w) : SameComp S u w :=
  h1.trans h2

/-- Attribute `u_n(v)` (`main.tex:548-550`): sum of numbers of unprocessed edges incident to
frontier vertices in the same connected component as `v`. -/
noncomputable def unprocessedCount (edges : Fin m → Sym2 V) (i : ℕ)
    (S : Finset (Sym2 V)) (v : V) : ℕ := by
  classical
  exact ∑ f ∈ (frontier edges i).filter (SameComp S v ·),
    incidentCount (unprocessedEdges edges i) f

theorem unprocessedCount_eq_sum (edges : Fin m → Sym2 V) (i : ℕ)
    (S : Finset (Sym2 V)) (v : V) [DecidablePred (SameComp S v ·)] :
    unprocessedCount edges i S v =
      ∑ f ∈ (frontier edges i).filter (SameComp S v ·),
        incidentCount (unprocessedEdges edges i) f := by
  classical
  unfold unprocessedCount
  congr 1
  ext f
  simp

/-- Attribute `t_n(v)` (`main.tex:551`): number of terminals connected to `v` in `S`. -/
noncomputable def terminalCount {V : Type*} (T : Finset V) (S : Finset (Sym2 V)) (v : V) : ℕ := by
  classical
  exact (T.filter (SameComp S v ·)).card

omit [DecidableEq V] in
theorem terminalCount_pos_iff {T : Finset V} {S : Finset (Sym2 V)} {v : V} :
    0 < terminalCount T S v ↔ ∃ t ∈ T, SameComp S v t := by
  classical
  simp [terminalCount, Finset.card_pos, Finset.Nonempty]

omit [DecidableEq V] in
theorem terminalCount_eq_card_iff {T : Finset V} {S : Finset (Sym2 V)} {v : V} :
    terminalCount T S v = T.card ↔ ∀ t ∈ T, SameComp S v t := by
  classical
  unfold terminalCount
  constructor
  · intro h t ht
    have hsub : T.filter (SameComp S v ·) ⊆ T := Finset.filter_subset _ _
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
    have : t ∈ T.filter (SameComp S v ·) := heq.symm ▸ ht
    exact (Finset.mem_filter.mp this).2
  · intro h
    rw [Finset.filter_true_of_mem h]

omit [DecidableEq V] in
/-- The terminal count at any vertex is at most the total number of terminals. -/
theorem terminalCount_le_card {T : Finset V} {S : Finset (Sym2 V)} {v : V} :
    terminalCount T S v ≤ T.card := by
  classical
  unfold terminalCount
  exact Finset.card_filter_le _ _

omit [DecidableEq V] in
/-- Explicit cardinality formula for `terminalCount`. -/
theorem terminalCount_eq_card_filter (T : Finset V) (S : Finset (Sym2 V)) (v : V)
    [DecidablePred (SameComp S v ·)] :
    terminalCount T S v = (T.filter (SameComp S v ·)).card := by
  classical
  unfold terminalCount
  congr 1
  ext t
  simp

/-- Attribute `d_n(v)` (`main.tex:552`): number of present edges in `S` incident to `v`. -/
@[expose] def presentDeg (S : Finset (Sym2 V)) (v : V) : ℕ :=
  incidentCount S v

theorem presentDeg_eq_incidentCount (S : Finset (Sym2 V)) (v : V) :
    presentDeg S v = incidentCount S v :=
  rfl

@[simp] theorem presentDeg_empty (v : V) :
    presentDeg (∅ : Finset (Sym2 V)) v = 0 :=
  incidentCount_empty v

/-- Lemma 1 merge condition (`main.tex:578-580`): two partial edge sets `S₁, S₂` at step `i`
share identical component partitions, terminal-presence indicators, and present degrees on
the frontier `frontier edges i`. -/
structure FrontierEquiv (edges : Fin m → Sym2 V) (T : Finset V) (i : ℕ)
    (S₁ S₂ : Finset (Sym2 V)) : Prop where
  /-- Same connected-component partition on the frontier. -/
  sameComp_iff :
    ∀ f₁ ∈ frontier edges i, ∀ f₂ ∈ frontier edges i, SameComp S₁ f₁ f₂ ↔ SameComp S₂ f₁ f₂
  /-- Same terminal-presence indicator on the frontier. -/
  terminalCount_pos_iff :
    ∀ f ∈ frontier edges i, 0 < terminalCount T S₁ f ↔ 0 < terminalCount T S₂ f
  /-- Same present-edge degree on the frontier. -/
  presentDeg_eq : ∀ f ∈ frontier edges i, presentDeg S₁ f = presentDeg S₂ f

/-- Partial-state invariant maintained at every non-sink node of the frontier search at step `i`:
`S ⊆ E^{\le i}` is acyclic, has no non-frontier non-terminal leaves, leaves no processed terminal
disconnected from the frontier, keeps every edge-bearing component attached to the frontier, and
has not yet connected all terminals. -/
structure LocallyValid (edges : Fin m → Sym2 V) (T : Finset V) (i : ℕ)
    (S : Finset (Sym2 V)) : Prop where
  /-- Every edge of `S` has been processed by step `i`. -/
  subset_processed : S ⊆ processedEdges edges i
  /-- `S` contains no cycles. -/
  acyclic : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsAcyclic
  /-- No non-frontier non-terminal vertex has degree 1 in `S`. -/
  no_past_nonterminal_leaf :
    ∀ v, v ∉ frontier edges i → v ∉ T → presentDeg S v ≠ 1
  /-- Every terminal that has already seen a processed edge is connected in `S` to a frontier
  vertex. -/
  past_terminals_reach_frontier :
    ∀ t ∈ T, (∃ e ∈ processedEdges edges i, t ∈ e) → ∃ f ∈ frontier edges i, SameComp S t f
  /-- Every edge in `S` belongs to a component intersecting the frontier. -/
  edges_reach_frontier :
    ∀ e ∈ S, ∃ f ∈ frontier edges i, ∀ u ∈ e, SameComp S u f
  /-- Not all terminals are already connected in a single component of `S`. -/
  not_complete : ∀ v, terminalCount T S v < T.card

/-- Literal `isOneSink(n, e_i, x)` predicate from the paper (`main.tex:613-619`). -/
def paperIsOneSink (edges : Fin m → Sym2 V) (T : Finset V) (i : ℕ)
    (S : Finset (Sym2 V)) (e : Sym2 V) (x : Bool) : Prop :=
  x = true ∧ ∃ f ∈ frontier edges (i + 1), terminalCount T (insert e S) f = T.card

theorem paperIsOneSink_iff {edges : Fin m → Sym2 V} {T : Finset V} {i : ℕ}
    {S : Finset (Sym2 V)} {e : Sym2 V} {x : Bool} :
    paperIsOneSink edges T i S e x ↔
      x = true ∧ ∃ f ∈ frontier edges (i + 1), terminalCount T (insert e S) f = T.card := by
  rfl

/-- Literal `isZeroSink(n, e_i, x)` predicate from the paper (`main.tex:624-637`) when processing
edge `e = s(u, v)` at step `i` from a node with representative edge set `S` and minimum cost
lower bound `minCost`. -/
def isZeroSink {W : Type*} [AddCommMonoid W] [LT W] (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → W) (θ : W) (i : ℕ) (S : Finset (Sym2 V)) (minCost : W)
    (u v : V) (x : Bool) : Prop :=
  if x then
    SameComp S u v ∨
      (u ∉ frontier edges (i + 1) ∧ presentDeg S u = 0 ∧ u ∉ T) ∨
      (v ∉ frontier edges (i + 1) ∧ presentDeg S v = 0 ∧ v ∉ T) ∨
      θ < minCost + c s(u, v)
  else
    (u ∉ frontier edges (i + 1) ∧ u ∉ frontier edges i ∧ u ∈ T) ∨
      (v ∉ frontier edges (i + 1) ∧ v ∉ frontier edges i ∧ v ∈ T) ∨
      (0 < terminalCount T S u ∧ unprocessedCount edges i S u = 1) ∨
      (0 < terminalCount T S v ∧ unprocessedCount edges i S v = 1) ∨
      (u ∉ frontier edges (i + 1) ∧ presentDeg S u = 1 ∧ u ∉ T) ∨
      (v ∉ frontier edges (i + 1) ∧ presentDeg S v = 1 ∧ v ∉ T)

theorem isZeroSink_true_iff {W : Type*} [AddCommMonoid W] [LT W] {edges : Fin m → Sym2 V}
    {T : Finset V} {c : Sym2 V → W} {θ : W} {i : ℕ} {S : Finset (Sym2 V)} {minCost : W}
    {u v : V} :
    isZeroSink edges T c θ i S minCost u v true ↔
      SameComp S u v ∨
        (u ∉ frontier edges (i + 1) ∧ presentDeg S u = 0 ∧ u ∉ T) ∨
        (v ∉ frontier edges (i + 1) ∧ presentDeg S v = 0 ∧ v ∉ T) ∨
        θ < minCost + c s(u, v) := by
  rfl

theorem isZeroSink_false_iff {W : Type*} [AddCommMonoid W] [LT W] {edges : Fin m → Sym2 V}
    {T : Finset V} {c : Sym2 V → W} {θ : W} {i : ℕ} {S : Finset (Sym2 V)} {minCost : W}
    {u v : V} :
    isZeroSink edges T c θ i S minCost u v false ↔
      (u ∉ frontier edges (i + 1) ∧ u ∉ frontier edges i ∧ u ∈ T) ∨
        (v ∉ frontier edges (i + 1) ∧ v ∉ frontier edges i ∧ v ∈ T) ∨
        (0 < terminalCount T S u ∧ unprocessedCount edges i S u = 1) ∨
        (0 < terminalCount T S v ∧ unprocessedCount edges i S v = 1) ∨
        (u ∉ frontier edges (i + 1) ∧ presentDeg S u = 1 ∧ u ∉ T) ∨
        (v ∉ frontier edges (i + 1) ∧ presentDeg S v = 1 ∧ v ∉ T) := by
  rfl

/-- Sharp repaired `isOneSink` predicate (see `README.md` Formalization Notes): when `x = true`
and `e = s(u, v)` is added to a locally valid partial state `S`, checks acyclicity, full terminal
connectivity at `u`, absence of disconnected active frontier components, absence of non-terminal
leaves among `frontier (i + 1) ∪ {u, v}`, and the cost bound `minCost + c s(u, v) ≤ θ`. -/
def repairedIsOneSink {W : Type*} [AddCommMonoid W] [LE W] (edges : Fin m → Sym2 V) (T : Finset V)
    (c : Sym2 V → W) (θ : W) (i : ℕ) (S : Finset (Sym2 V)) (minCost : W)
    (u v : V) (x : Bool) : Prop :=
  x = true ∧
    ¬ SameComp S u v ∧
    terminalCount T (insert s(u, v) S) u = T.card ∧
    (∀ f ∈ frontier edges (i + 1),
      ¬ SameComp (insert s(u, v) S) f u → presentDeg (insert s(u, v) S) f = 0) ∧
    (∀ w, (w ∈ frontier edges (i + 1) ∨ w = u ∨ w = v) → w ∉ T →
      presentDeg (insert s(u, v) S) w ≠ 1) ∧
    minCost + c s(u, v) ≤ θ

theorem repairedIsOneSink_iff {W : Type*} [AddCommMonoid W] [LE W] {edges : Fin m → Sym2 V}
    {T : Finset V} {c : Sym2 V → W} {θ : W} {i : ℕ} {S : Finset (Sym2 V)} {minCost : W}
    {u v : V} {x : Bool} :
    repairedIsOneSink edges T c θ i S minCost u v x ↔
      x = true ∧
        ¬ SameComp S u v ∧
        terminalCount T (insert s(u, v) S) u = T.card ∧
        (∀ f ∈ frontier edges (i + 1),
          ¬ SameComp (insert s(u, v) S) f u → presentDeg (insert s(u, v) S) f = 0) ∧
        (∀ w, (w ∈ frontier edges (i + 1) ∨ w = u ∨ w = v) → w ∉ T →
          presentDeg (insert s(u, v) S) w ≠ 1) ∧
        minCost + c s(u, v) ≤ θ := by
  rfl

end FrontierDefs

/-! ### Section 2.2 & Section 3.2: Layered Binary Decision Diagrams -/

section BDDDefs

/-- Target of an outgoing arc from a non-sink node at layer `i` into layer `i + 1`
(size `nextSize`), or directly into the `0`-sink or `1`-sink (`main.tex:396-403`). -/
inductive BDDTarget (nextSize : ℕ) where
  /-- Arc pointing to the `0`-sink (rejecting). -/
  | zeroSink
  /-- Arc pointing to the `1`-sink (accepting; remaining edges are absent). -/
  | oneSink
  /-- Arc pointing to a node at the next layer. -/
  | node (idx : Fin nextSize)
  deriving DecidableEq, Repr

/-- A layered binary decision diagram (`\mathcal{D} = (\mathcal{N}, \mathcal{A})`,
`main.tex:396-408`, `526-534`) over `m` ordered Boolean edge variables `Fin m → Bool`.
Layer `0` has a single root node (`layerSize 0 = 1`); each node at layer `i < m` has a
`0`-arc (`zeroArc`) and a `1`-arc (`oneArc`) pointing to layer `i + 1` or a sink; nodes
reaching layer `m` accept according to `lastAccept` (normally `false` in Algorithm 1). -/
@[ext] structure LayeredBDD (m : ℕ) where
  /-- Number of non-sink nodes `|\mathcal{N}_i|` at each layer `i ∈ {0, ..., m}`. -/
  layerSize : Fin (m + 1) → ℕ
  /-- Layer `0` contains the unique root node. -/
  root_unique : layerSize 0 = 1
  /-- Outgoing `0`-arc (edge excluded) from each node at layer `i < m`. -/
  zeroArc : (i : Fin m) → Fin (layerSize i.castSucc) → BDDTarget (layerSize i.succ)
  /-- Outgoing `1`-arc (edge included) from each node at layer `i < m`. -/
  oneArc : (i : Fin m) → Fin (layerSize i.castSucc) → BDDTarget (layerSize i.succ)
  /-- Acceptance status of nodes remaining at the final layer `m`. -/
  lastAccept : Fin (layerSize (Fin.last m)) → Bool

namespace LayeredBDD

variable {m : ℕ}

/-- The unique root node index at layer `0`. -/
@[expose] def rootNode (D : LayeredBDD m) : Fin (D.layerSize 0) :=
  ⟨0, by rw [D.root_unique]; exact Nat.zero_lt_one⟩

/-- Outgoing arc from node `u` at layer `i` for Boolean decision `b`. -/
@[expose] def arc (D : LayeredBDD m) (i : Fin m) (u : Fin (D.layerSize i.castSucc))
    (b : Bool) : BDDTarget (D.layerSize i.succ) :=
  if b then D.oneArc i u else D.zeroArc i u

@[simp] theorem arc_false (D : LayeredBDD m) (i : Fin m) (u : Fin (D.layerSize i.castSucc)) :
    D.arc i u false = D.zeroArc i u :=
  rfl

@[simp] theorem arc_true (D : LayeredBDD m) (i : Fin m) (u : Fin (D.layerSize i.castSucc)) :
    D.arc i u true = D.oneArc i u :=
  rfl

/-- Whether all coordinates strictly after `k` are `false` (zero-suppressed tail semantics on
an early jump to the `1`-sink, `main.tex:528`). -/
@[expose] def tailAllFalse (x : Fin m → Bool) (k : ℕ) : Bool :=
  (List.finRange m).all fun j ↦ decide (k ≤ j.val → x j = false)

theorem tailAllFalse_eq_true_iff {x : Fin m → Bool} {k : ℕ} :
    tailAllFalse x k = true ↔ ∀ j : Fin m, k ≤ j.val → x j = false := by
  simp only [tailAllFalse, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- Evaluate `D` starting from layer `i` (as `Fin (m + 1)`) and node `u` on input `x`. -/
def evalFrom (D : LayeredBDD m) (x : Fin m → Bool) :
    (i : ℕ) → (hi : i ≤ m) → Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩) → Bool
  | i, hi, u =>
    if hlt : i < m then
      match D.arc ⟨i, hlt⟩ u (x ⟨i, hlt⟩) with
      | .zeroSink => false
      | .oneSink => tailAllFalse x (i + 1)
      | .node v => D.evalFrom x (i + 1) hlt v
    else
      have heq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (le_antisymm hi (Nat.le_of_not_lt hlt))
      D.lastAccept (heq ▸ u)
termination_by i => m - i

/-- Boolean evaluation of `D` from its root node (`main.tex:406-408`). -/
def eval (D : LayeredBDD m) (x : Fin m → Bool) : Bool :=
  D.evalFrom x 0 (Nat.zero_le m) D.rootNode

/-- Unfolding `eval` to `evalFrom` at the root node. -/
theorem eval_eq (D : LayeredBDD m) (x : Fin m → Bool) :
    D.eval x = D.evalFrom x 0 (Nat.zero_le m) D.rootNode := by rfl

theorem evalFrom_step (D : LayeredBDD m) (x : Fin m → Bool) {i : ℕ} (hlt : i < m)
    (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hlt.le⟩)) :
    D.evalFrom x i hlt.le u =
      match D.arc ⟨i, hlt⟩ u (x ⟨i, hlt⟩) with
      | .zeroSink => false
      | .oneSink => tailAllFalse x (i + 1)
      | .node v => D.evalFrom x (i + 1) hlt v := by
  rw [evalFrom]
  simp only [hlt, dite_true]
  rfl

theorem evalFrom_last (D : LayeredBDD m) (x : Fin m → Bool)
    (u : Fin (D.layerSize (Fin.last m))) :
    D.evalFrom x m le_rfl u = D.lastAccept u := by
  rw [evalFrom]
  simp

/-- Total number of non-sink decision nodes across layers `0, ..., m - 1`. -/
@[expose] def activeNodeCount (D : LayeredBDD m) : ℕ :=
  ∑ i : Fin m, D.layerSize i.castSucc

/-- Total number of non-sink nodes across all layers `0, ..., m`. -/
@[expose] def totalNonSinkNodes (D : LayeredBDD m) : ℕ :=
  ∑ i : Fin (m + 1), D.layerSize i

theorem totalNonSinkNodes_eq_sum (D : LayeredBDD m) :
    D.totalNonSinkNodes = ∑ i : Fin (m + 1), D.layerSize i :=
  rfl

/-- Total BDD size including the `0`-sink and `1`-sink (`|\mathcal{N}|`, `main.tex:440`). -/
@[expose] def bddSize (D : LayeredBDD m) : ℕ :=
  D.totalNonSinkNodes + 2

theorem bddSize_eq (D : LayeredBDD m) :
    D.bddSize = D.totalNonSinkNodes + 2 :=
  rfl

/-- Maximum width `|\mathcal{N}_m| = \max_{0 \le i \le m} |\mathcal{N}_i|` across all layers
(`main.tex:812`). -/
@[expose] def maxLayerSize (D : LayeredBDD m) : ℕ :=
  (Finset.univ : Finset (Fin (m + 1))).sup D.layerSize

theorem layerSize_le_maxLayerSize (D : LayeredBDD m) (i : Fin (m + 1)) :
    D.layerSize i ≤ D.maxLayerSize :=
  Finset.le_sup (f := D.layerSize) (Finset.mem_univ i)

theorem one_le_maxLayerSize (D : LayeredBDD m) : 1 ≤ D.maxLayerSize := by
  have h := D.layerSize_le_maxLayerSize 0
  rwa [D.root_unique] at h

theorem activeNodeCount_le_bddSize (D : LayeredBDD m) : D.activeNodeCount ≤ D.bddSize := by
  unfold activeNodeCount bddSize totalNonSinkNodes
  rw [Fin.sum_univ_castSucc]
  omega

/-- Node type for compiling a `LayeredBDD m` into a ranked
`Cslib.BranchingPrograms.BranchingProgram.Graph` over `Fin m → Bool`. -/
inductive BPNode (D : LayeredBDD m) where
  /-- Rejecting `0`-sink. -/
  | zeroSink
  /-- Tail node checking that all coordinates `j ≥ k` are `false` (`k = m` is the `1`-sink). -/
  | tailFalse (k : Fin (m + 1))
  /-- Non-sink BDD node at layer `i` with index `u`. -/
  | bdd (i : Fin (m + 1)) (u : Fin (D.layerSize i))
  deriving DecidableEq

/-- Finite-type instance on `BPNode D`. -/
noncomputable instance instFintypeBPNode (D : LayeredBDD m) : Fintype (BPNode D) :=
  Fintype.ofEquiv (Unit ⊕ Fin (m + 1) ⊕ Σ i : Fin (m + 1), Fin (D.layerSize i))
    { toFun := fun
        | .inl () => .zeroSink
        | .inr (.inl k) => .tailFalse k
        | .inr (.inr ⟨i, u⟩) => .bdd i u
      invFun := fun
        | .zeroSink => .inl ()
        | .tailFalse k => .inr (.inl k)
        | .bdd i u => .inr (.inr ⟨i, u⟩)
      left_inv := fun
        | .inl () => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr ⟨_, _⟩) => rfl
      right_inv := fun
        | .zeroSink => rfl
        | .tailFalse _ => rfl
        | .bdd _ _ => rfl }

/-- Ranked branching-program graph corresponding to `D` (`Cslib.BranchingPrograms`). -/
def toBPGraph (D : LayeredBDD m) :
    Cslib.BranchingPrograms.BranchingProgram.Graph (Fin m) Bool (BPNode D) where
  rank
    | .zeroSink => 0
    | .tailFalse k => m - k.val
    | .bdd i _ => (m - i.val) + (m + 1)
  node
    | .zeroSink => .sink false
    | .tailFalse k =>
      if h : k.val < m then
        .branch ⟨k.val, h⟩ fun b ↦
          if b then .zeroSink else .tailFalse ⟨k.val + 1, Nat.succ_lt_succ h⟩
      else
        .sink true
    | .bdd i u =>
      if h : i.val < m then
        .branch ⟨i.val, h⟩ fun b ↦
          match D.arc ⟨i.val, h⟩ u b with
          | .zeroSink => .zeroSink
          | .oneSink => .tailFalse ⟨i.val + 1, Nat.succ_lt_succ h⟩
          | .node v => .bdd ⟨i.val + 1, Nat.succ_lt_succ h⟩ v
      else
        have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        .sink (D.lastAccept (heq ▸ u))
  rank_lt
    | .zeroSink, _, _, _, h => by cases h
    | .tailFalse k, _, _, b, h => by
      dsimp only at h
      split_ifs at h with hlt
      cases h
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    | .bdd i u, _, _, b, h => by
      dsimp only at h
      split_ifs at h with hlt
      cases h
      rcases h_arc : D.arc ⟨i.val, hlt⟩ u b with _ | _ | v <;> simp only [h_arc] <;> omega
  start := .bdd 0 D.rootNode

/-- Compilation of `LayeredBDD m` into a canonical `Cslib.BranchingPrograms.BranchingProgram`. -/
noncomputable def toBranchingProgram (D : LayeredBDD m) :
    Cslib.BranchingPrograms.BranchingProgram (Fin m) Bool :=
  D.toBPGraph.toBranchingProgram

private theorem evalNode_zeroSink (D : LayeredBDD m) (x : Fin m → Bool) :
    D.toBPGraph.evalNode x .zeroSink = false := by
  exact D.toBPGraph.evalNode_sink x (v := .zeroSink) (b := false) rfl

private theorem evalNode_tailFalse (D : LayeredBDD m) (x : Fin m → Bool) :
    ∀ (k : ℕ) (hk : k ≤ m),
      D.toBPGraph.evalNode x (.tailFalse ⟨k, Nat.lt_succ_of_le hk⟩) = tailAllFalse x k := by
  intro k hk
  induction hd : m - k generalizing k with
  | zero =>
    have hkm : ¬ (k < m) := by omega
    have hsink : D.toBPGraph.node (.tailFalse ⟨k, Nat.lt_succ_of_le hk⟩) = .sink true := by
      simp [toBPGraph, hkm]
    rw [D.toBPGraph.evalNode_sink x hsink]
    symm
    rw [tailAllFalse_eq_true_iff]
    intro j hj
    exact absurd (Nat.lt_of_lt_of_le j.is_lt (by omega : m ≤ k)) (not_lt.mpr hj)
  | succ d ih =>
    have hlt : k < m := by omega
    have hbr : D.toBPGraph.node (.tailFalse ⟨k, Nat.lt_succ_of_le hk⟩) =
        .branch ⟨k, hlt⟩ (fun b ↦
          if b then .zeroSink else .tailFalse ⟨k + 1, Nat.succ_lt_succ hlt⟩) := by
      simp [toBPGraph, hlt]
    rw [D.toBPGraph.evalNode_branch x hbr]
    cases hx : x ⟨k, hlt⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1) hlt (by omega)]
      apply Bool.eq_iff_iff.mpr
      rw [tailAllFalse_eq_true_iff, tailAllFalse_eq_true_iff]
      constructor
      · intro h j hj
        rcases eq_or_lt_of_le hj with rfl | hgt
        · exact hx
        · exact h j hgt
      · intro h j hj
        exact h j (Nat.le_of_succ_le hj)
    · simp only [↓reduceIte, evalNode_zeroSink]
      symm
      rw [Bool.eq_false_iff]
      intro ht
      have hbad := (tailAllFalse_eq_true_iff.mp ht) ⟨k, hlt⟩ le_rfl
      rw [hx] at hbad
      exact Bool.noConfusion hbad

private theorem evalNode_bdd (D : LayeredBDD m) (x : Fin m → Bool) :
    ∀ (i : ℕ) (hi : i ≤ m) (u : Fin (D.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)),
      D.toBPGraph.evalNode x (.bdd ⟨i, Nat.lt_succ_of_le hi⟩ u) = D.evalFrom x i hi u := by
  intro i hi u
  induction hd : m - i generalizing i with
  | zero =>
    have hlt : ¬ (i < m) := by omega
    have heq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp [Fin.last]; omega)
    have hsink : D.toBPGraph.node (.bdd ⟨i, Nat.lt_succ_of_le hi⟩ u) =
        .sink (D.lastAccept (heq ▸ u)) := by
      simp [toBPGraph, hlt]
    rw [D.toBPGraph.evalNode_sink x hsink, evalFrom]
    simp [hlt]
  | succ d ih =>
    have hlt : i < m := by omega
    rw [evalFrom_step D x hlt u]
    have hbr : D.toBPGraph.node (.bdd ⟨i, Nat.lt_succ_of_le hi⟩ u) =
        .branch ⟨i, hlt⟩ (fun b ↦
          match D.arc ⟨i, hlt⟩ u b with
          | .zeroSink => .zeroSink
          | .oneSink => .tailFalse ⟨i + 1, Nat.succ_lt_succ hlt⟩
          | .node v => .bdd ⟨i + 1, Nat.succ_lt_succ hlt⟩ v) := by
      simp only [toBPGraph, hlt, dite_true]
      congr 1
      funext b
      cases D.arc ⟨i, hlt⟩ u b <;> rfl
    rw [D.toBPGraph.evalNode_branch x hbr]
    cases harc : D.arc ⟨i, hlt⟩ u (x ⟨i, hlt⟩) with
    | zeroSink => exact evalNode_zeroSink D x
    | oneSink => exact evalNode_tailFalse D x (i + 1) hlt
    | node v => exact ih (i + 1) hlt v (by omega)

/-- The compiled `Cslib.BranchingPrograms.BranchingProgram` evaluates identically to `D.eval`. -/
theorem eval_toBranchingProgram (D : LayeredBDD m) (x : Fin m → Bool) :
    D.toBranchingProgram.eval x = D.eval x := by
  unfold toBranchingProgram eval
  rw [Cslib.BranchingPrograms.BranchingProgram.Graph.eval_toBranchingProgram]
  exact evalNode_bdd D x 0 (Nat.zero_le m) D.rootNode

end LayeredBDD

end BDDDefs

end Papers.arxiv_2104_06696
