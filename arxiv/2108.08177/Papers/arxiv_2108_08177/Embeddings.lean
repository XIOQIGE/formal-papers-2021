module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Graph Embeddings, Edge Congestion, and Circular Wirelength Primitives

This module formalizes graph embeddings via shortest paths (`GraphEmbedding`), symmetric shortest
path construction from a vertex bijection (`GraphEmbedding.ofEquiv`), path-edge-set injectivity,
edge congestion, wirelength, and minimum wirelength from Section 1 of Qinghui Liu and Zhiyi Tang,
*A note on circular wirelength for hypercubes* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.GraphEmbedding`, `Papers.arxiv_2108_08177.GraphEmbedding.ofEquiv`,
  `Papers.arxiv_2108_08177.GraphEmbedding.id`,
  `Papers.arxiv_2108_08177.nonempty_graphEmbedding_self`:
  graph embeddings via shortest paths, construction from a vertex equivalence into a connected
  host graph, and the identity self-embedding witness.
* `Papers.arxiv_2108_08177.GraphEmbedding.edgePathEdgeSet`,
  `Papers.arxiv_2108_08177.GraphEmbedding.edgePathSubgraph`,
  `Papers.arxiv_2108_08177.GraphEmbedding.edgePathEdgeFinset`,
  `Papers.arxiv_2108_08177.GraphEmbedding.edgePathEdgeSet_injective`,
  `Papers.arxiv_2108_08177.GraphEmbedding.edgePathSubgraph_injective`,
  `Papers.arxiv_2108_08177.GraphEmbedding.edgePathEdgeFinset_injective`: edge sets and subgraphs
  traversed by shortest paths, cardinality formula, and injectivity on edges of the guest graph.
* `Papers.arxiv_2108_08177.edgeCongestion`, `Papers.arxiv_2108_08177.wirelength`,
  `Papers.arxiv_2108_08177.minWirelength`: edge congestion $EC_\eta(S)$, wirelength
  $WL(G, H; \eta)$, and minimum wirelength $WL(G, H)$.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 1 (lines 79--91,
  126--145): `GraphEmbedding`, `edgeCongestion`, `wirelength`, `minWirelength`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

/-- A graph embedding of `G` into `H` via shortest paths, consisting of a vertex bijection
`toEquiv : V ≃ W` together with symmetric shortest paths in `H` for every edge of `G`. -/
@[ext]
structure GraphEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Vertex bijection of the embedding. -/
  toEquiv : V ≃ W
  /-- Shortest path in `H` realizing the image of each edge of `G`. -/
  path : ∀ {u v : V}, G.Adj u v → H.Path (toEquiv u) (toEquiv v)
  /-- Path symmetry under swapping the edge endpoints. -/
  path_symm : ∀ {u v : V} (h : G.Adj u v), (path h.symm).1 = (path h).1.reverse
  /-- Every edge path has length equal to the graph distance in `H`. -/
  path_shortest : ∀ {u v : V} (h : G.Adj u v), (path h).1.length = H.dist (toEquiv u) (toEquiv v)

private noncomputable def rawSym2Path {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (s : Sym2 W) : H.Path (Quot.out s).1 (Quot.out s).2 :=
  let h := hH.exists_path_of_dist (Quot.out s).1 (Quot.out s).2
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma length_rawSym2Path {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (s : Sym2 W) :
    (rawSym2Path hH s).1.length = H.dist (Quot.out s).1 (Quot.out s).2 :=
  (Classical.choose_spec (hH.exists_path_of_dist (Quot.out s).1 (Quot.out s).2)).2

private noncomputable def orientedSym2Path {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (s : Sym2 W) {w₁ w₂ : W} (hs : s = s(w₁, w₂)) : H.Path w₁ w₂ := by
  classical
  let p := rawSym2Path hH s
  have hqs : s((Quot.out s).1, (Quot.out s).2) = s(w₁, w₂) := (Quot.out_eq s).trans hs
  exact if h : (Quot.out s).1 = w₁ ∧ (Quot.out s).2 = w₂ then
    ⟨p.1.copy h.1 h.2, (Walk.isPath_copy _ _ _).mpr p.2⟩
  else
    have hswap : (Quot.out s).1 = w₂ ∧ (Quot.out s).2 = w₁ :=
      (Sym2.eq_iff.mp hqs).resolve_left h
    ⟨p.1.reverse.copy hswap.2 hswap.1, (Walk.isPath_copy _ _ _).mpr p.2.reverse⟩

private lemma orientedSym2Path_congr_sym2 {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {s₁ s₂ : Sym2 W} (hs : s₁ = s₂) {w₁ w₂ : W} (h1 : s₁ = s(w₁, w₂)) (h2 : s₂ = s(w₁, w₂)) :
    (orientedSym2Path hH s₁ h1).1 = (orientedSym2Path hH s₂ h2).1 := by
  subst hs; rfl

private noncomputable def symmShortestPath {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (w₁ w₂ : W) : H.Path w₁ w₂ :=
  orientedSym2Path hH s(w₁, w₂) rfl

private lemma symmShortestPath_symm {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (w₁ w₂ : W) (hne : w₁ ≠ w₂) :
    (symmShortestPath hH w₂ w₁).1 = (symmShortestPath hH w₁ w₂).1.reverse := by
  classical
  rw [symmShortestPath, symmShortestPath,
    orientedSym2Path_congr_sym2 hH Sym2.eq_swap rfl Sym2.eq_swap]
  dsimp only [orientedSym2Path]
  have hqs : s((Quot.out s(w₁, w₂)).1, (Quot.out s(w₁, w₂)).2) = s(w₁, w₂) :=
    Quot.out_eq s(w₁, w₂)
  rcases Sym2.eq_iff.mp hqs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hfalse : ¬ ((Quot.out s(w₁, w₂)).1 = w₂ ∧ (Quot.out s(w₁, w₂)).2 = w₁) :=
      fun h ↦ hne (ha.symm.trans h.1)
    have htrue : (Quot.out s(w₁, w₂)).1 = w₁ ∧ (Quot.out s(w₁, w₂)).2 = w₂ := ⟨ha, hb⟩
    rw [dite_eq_right hfalse, dite_eq_left htrue, Walk.reverse_copy]
  · have htrue : (Quot.out s(w₁, w₂)).1 = w₂ ∧ (Quot.out s(w₁, w₂)).2 = w₁ := ⟨ha, hb⟩
    have hfalse : ¬ ((Quot.out s(w₁, w₂)).1 = w₁ ∧ (Quot.out s(w₁, w₂)).2 = w₂) :=
      fun h ↦ hne (h.1.symm.trans ha)
    rw [dite_eq_left htrue, dite_eq_right hfalse]
    simp

private lemma length_symmShortestPath {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (w₁ w₂ : W) :
    (symmShortestPath hH w₁ w₂).1.length = H.dist w₁ w₂ := by
  classical
  dsimp only [symmShortestPath, orientedSym2Path]
  split_ifs with h
  · rw [Walk.length_copy, length_rawSym2Path, h.1, h.2]
  · have hqs : s((Quot.out s(w₁, w₂)).1, (Quot.out s(w₁, w₂)).2) = s(w₁, w₂) :=
      Quot.out_eq s(w₁, w₂)
    have hswap : (Quot.out s(w₁, w₂)).1 = w₂ ∧ (Quot.out s(w₁, w₂)).2 = w₁ :=
      (Sym2.eq_iff.mp hqs).resolve_left h
    rw [Walk.length_copy, Walk.length_reverse, length_rawSym2Path, hswap.1, hswap.2,
      SimpleGraph.dist_comm]

/-- Construct a `GraphEmbedding G H` from any vertex bijection `e : V ≃ W` when `H` is
connected, choosing shortest paths symmetrically for every edge pair. -/
noncomputable def GraphEmbedding.ofEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (e : V ≃ W) : GraphEmbedding G H where
  toEquiv := e
  path {u v} _ := symmShortestPath hH (e u) (e v)
  path_symm {u v} hadj := symmShortestPath_symm hH (e u) (e v) (e.injective.ne hadj.ne)
  path_shortest {u v} _ := length_symmShortestPath hH (e u) (e v)

@[simp, grind =]
theorem GraphEmbedding.ofEquiv_toEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (e : V ≃ W) :
    (GraphEmbedding.ofEquiv (G := G) hH e).toEquiv = e := by rfl

/-- Identity graph embedding of any graph `G` into itself, mapping each edge to the singleton
path of length `1`. -/
@[expose]
def GraphEmbedding.id {V : Type*} (G : SimpleGraph V) : GraphEmbedding G G where
  toEquiv := Equiv.refl V
  path {u v} h := Path.singleton h
  path_symm {u v} h := by rfl
  path_shortest {u v} h := (SimpleGraph.dist_eq_one_iff_adj.mpr h).symm

@[simp, grind =]
theorem GraphEmbedding.id_toEquiv {V : Type*} (G : SimpleGraph V) :
    (GraphEmbedding.id G).toEquiv = Equiv.refl V := by rfl

@[simp]
theorem GraphEmbedding.id_path {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (GraphEmbedding.id G).path h = Path.singleton h := by rfl

/-- Unconditional non-vacuity witness: every simple graph embeds into itself. -/
theorem nonempty_graphEmbedding_self {V : Type*} (G : SimpleGraph V) :
    Nonempty (GraphEmbedding G G) :=
  ⟨GraphEmbedding.id G⟩

/-- Set of edges of `H` traversed by the shortest path of `η` for an edge `e : Sym2 V`
(empty when `e ∉ G.edgeSet`). -/
noncomputable def GraphEmbedding.edgePathEdgeSet {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (η : GraphEmbedding G H) (e : Sym2 V) : Set (Sym2 W) := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then {x | x ∈ (η.path h).1.edges} else ∅,
    fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceDIte, η.path_symm h]
        ext x; simp
      · have h' : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [h, h']⟩ e

/-- Subgraph of `H` spanned by the shortest path of `η` for an edge `e : Sym2 V`
(`⊥` when `e ∉ G.edgeSet`). -/
noncomputable def GraphEmbedding.edgePathSubgraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (η : GraphEmbedding G H) (e : Sym2 V) : H.Subgraph := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then (η.path h).1.toSubgraph else ⊥,
    fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceDIte, η.path_symm h, Walk.toSubgraph_reverse]
      · have h' : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [h, h']⟩ e

/-- Finset of edges of `H` traversed by the shortest path of `η` for an edge `e : Sym2 V`
(empty when `e ∉ G.edgeSet`). -/
noncomputable def GraphEmbedding.edgePathEdgeFinset {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) (e : Sym2 V) :
    Finset (Sym2 W) := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then (η.path h).1.edges.toFinset else ∅,
    fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceDIte, η.path_symm h]
        ext x; simp
      · have h' : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [h, h']⟩ e

theorem GraphEmbedding.edgePathEdgeFinset_mk {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) {u v : V}
    (h : G.Adj u v) :
    η.edgePathEdgeFinset s(u, v) = (η.path h).1.edges.toFinset := by
  classical
  simp [edgePathEdgeFinset, h]

theorem GraphEmbedding.edgePathEdgeSet_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (η : GraphEmbedding G H) {u v : V} (h : G.Adj u v) :
    η.edgePathEdgeSet s(u, v) = {x | x ∈ (η.path h).1.edges} := by
  classical
  simp [edgePathEdgeSet, h]

theorem GraphEmbedding.edgePathSubgraph_mk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (η : GraphEmbedding G H) {u v : V} (h : G.Adj u v) :
    η.edgePathSubgraph s(u, v) = (η.path h).1.toSubgraph := by
  classical
  simp [edgePathSubgraph, h]

theorem GraphEmbedding.coe_edgePathEdgeFinset {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) (e : Sym2 V) :
    (η.edgePathEdgeFinset e : Set (Sym2 W)) = η.edgePathEdgeSet e := by
  induction e using Sym2.ind with | _ u v =>
  by_cases h : G.Adj u v
  · rw [η.edgePathEdgeFinset_mk h, η.edgePathEdgeSet_mk h]
    ext x; simp
  · classical
    simp [edgePathEdgeFinset, edgePathEdgeSet, h]

theorem GraphEmbedding.edgePathEdgeFinset_subset_edgeFinset {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (η : GraphEmbedding G H) (e : Sym2 V) :
    η.edgePathEdgeFinset e ⊆ H.edgeFinset := by
  induction e using Sym2.ind with | _ u v =>
  by_cases h : G.Adj u v
  · rw [η.edgePathEdgeFinset_mk h]
    intro x hx
    exact (H.mem_edgeFinset).mpr ((η.path h).1.edges_subset_edgeSet (by simpa using hx))
  · classical
    simp [edgePathEdgeFinset, h]

theorem GraphEmbedding.card_edgePathEdgeFinset_mk {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) {u v : V}
    (h : G.Adj u v) :
    (η.edgePathEdgeFinset s(u, v)).card = H.dist (η.toEquiv u) (η.toEquiv v) := by
  rw [η.edgePathEdgeFinset_mk h, List.toFinset_card_of_nodup (η.path h).isPath.isTrail.edges_nodup,
    Walk.length_edges, η.path_shortest h]

private lemma card_filter_mem_edges_mod_two {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {a b : W} (p : H.Walk a b) (hp : p.IsTrail) (x : W) :
    (p.edges.toFinset.filter (fun e ↦ x ∈ e)).card % 2 =
      if (x = a ↔ x ≠ b) then 1 else 0 := by
  induction p with
  | nil => simp
  | @cons a c b hadj q ih =>
    have hq : q.IsTrail := hp.of_cons
    have hnot : s(a, c) ∉ q.edges := (Walk.isTrail_cons hadj q).mp hp |>.2
    have hnot_fin : s(a, c) ∉ q.edges.toFinset := by simpa using hnot
    have hins : (Walk.cons hadj q).edges.toFinset = insert s(a, c) q.edges.toFinset := by
      ext e; simp
    rw [hins, filter_insert]
    by_cases hmem : x ∈ s(a, c)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
        card_insert_of_notMem fun h ↦ hnot_fin (mem_filter.mp h).1]
      rw [Nat.add_mod, ih hq]
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · have hac : x ≠ c := hadj.ne
        by_cases hxb : x = b
        · subst hxb; simp [hac]
        · simp [hac, hxb]
      · have hca : x ≠ a := hadj.ne.symm
        by_cases hxb : x = b
        · subst hxb; simp [hca]
        · simp [hca, hxb]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      have hxa : x ≠ a := fun h ↦ hmem (h ▸ Sym2.mem_mk_left a c)
      have hxc : x ≠ c := fun h ↦ hmem (h ▸ Sym2.mem_mk_right a c)
      simpa [hxa, hxc] using ih hq

/-- Two edges of `G` cannot share the same shortest-path edge finset under a `GraphEmbedding`,
because the endpoint pair is uniquely recovered as the vertices of odd degree in the path edge
set. -/
theorem GraphEmbedding.edgePathEdgeFinset_injective {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) :
    Function.Injective (fun e : {e : Sym2 V // e ∈ G.edgeSet} ↦ η.edgePathEdgeFinset e.1) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h₁ : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁
  have h₂ : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
  dsimp only at hEq
  rw [η.edgePathEdgeFinset_mk h₁, η.edgePathEdgeFinset_mk h₂] at hEq
  have hpar : ∀ x : W,
      (x = η.toEquiv u₁ ↔ x ≠ η.toEquiv v₁) ↔ (x = η.toEquiv u₂ ↔ x ≠ η.toEquiv v₂) := by
    intro x
    have h1 := card_filter_mem_edges_mod_two (η.path h₁).1 (η.path h₁).isPath.isTrail x
    have h2 := card_filter_mem_edges_mod_two (η.path h₂).1 (η.path h₂).isPath.isTrail x
    rw [hEq] at h1
    have h12 : (if (x = η.toEquiv u₁ ↔ x ≠ η.toEquiv v₁) then 1 else 0) =
        if (x = η.toEquiv u₂ ↔ x ≠ η.toEquiv v₂) then 1 else 0 := h1.symm.trans h2
    by_cases p1 : (x = η.toEquiv u₁ ↔ x ≠ η.toEquiv v₁) <;>
      by_cases p2 : (x = η.toEquiv u₂ ↔ x ≠ η.toEquiv v₂) <;> simp_all
  have hne₁ : η.toEquiv u₁ ≠ η.toEquiv v₁ := η.toEquiv.injective.ne h₁.ne
  have hne₂ : η.toEquiv u₂ ≠ η.toEquiv v₂ := η.toEquiv.injective.ne h₂.ne
  have hu : η.toEquiv u₁ = η.toEquiv u₂ ∨ η.toEquiv u₁ = η.toEquiv v₂ := by
    have h := (hpar (η.toEquiv u₁)).mp (by simp [hne₁])
    by_cases h2u : η.toEquiv u₁ = η.toEquiv u₂
    · exact Or.inl h2u
    · exact Or.inr (not_ne_iff.mp fun hnv ↦ h2u (h.mpr hnv))
  have hv : η.toEquiv v₁ = η.toEquiv u₂ ∨ η.toEquiv v₁ = η.toEquiv v₂ := by
    have h := (hpar (η.toEquiv v₁)).mp (by simp [hne₁.symm])
    by_cases h2u : η.toEquiv v₁ = η.toEquiv u₂
    · exact Or.inl h2u
    · exact Or.inr (not_ne_iff.mp fun hnv ↦ h2u (h.mpr hnv))
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hu.trans hv.symm) hne₁
  · exact Subtype.ext (by simp [η.toEquiv.injective hu, η.toEquiv.injective hv])
  · exact Subtype.ext (by simp [η.toEquiv.injective hu, η.toEquiv.injective hv, Sym2.eq_swap])
  · exact absurd (hu.trans hv.symm) hne₁

/-- Two edges of `G` cannot share the same shortest-path edge set under a `GraphEmbedding`,
directly witnessing condition (ii) of graph embeddings in Section 1 of `arXiv:2108.08177v1`
(`cwl-2021.tex:83--84`). -/
theorem GraphEmbedding.edgePathEdgeSet_injective {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) :
    Function.Injective (fun e : {e : Sym2 V // e ∈ G.edgeSet} ↦ η.edgePathEdgeSet e.1) := by
  classical
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
  refine η.edgePathEdgeFinset_injective ?_
  ext x
  dsimp only at hEq
  rw [← Finset.mem_coe, ← Finset.mem_coe, η.coe_edgePathEdgeFinset e₁,
    η.coe_edgePathEdgeFinset e₂, hEq]

/-- The edge set of the shortest-path subgraph `η.edgePathSubgraph e` equals
`η.edgePathEdgeSet e`. -/
theorem GraphEmbedding.edgePathSubgraph_edgeSet {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) (e : Sym2 V) :
    (η.edgePathSubgraph e).edgeSet = η.edgePathEdgeSet e := by
  induction e using Sym2.ind with | _ u v =>
  by_cases h : G.Adj u v
  · rw [η.edgePathSubgraph_mk h, η.edgePathEdgeSet_mk h, Walk.edgeSet_toSubgraph]
    ext x
    exact Walk.mem_edgeSet
  · classical
    ext x
    simp [edgePathSubgraph, edgePathEdgeSet, h]

/-- Two edges of `G` cannot share the same shortest-path subgraph under a `GraphEmbedding`,
directly witnessing condition (ii) of graph embeddings in Section 1 of `arXiv:2108.08177v1`
(`cwl-2021.tex:83--84`). -/
theorem GraphEmbedding.edgePathSubgraph_injective {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (η : GraphEmbedding G H) :
    Function.Injective (fun e : {e : Sym2 V // e ∈ G.edgeSet} ↦ η.edgePathSubgraph e.1) := by
  intro e₁ e₂ hEq
  apply η.edgePathEdgeSet_injective
  dsimp only at hEq ⊢
  rw [← η.edgePathSubgraph_edgeSet e₁.1, ← η.edgePathSubgraph_edgeSet e₂.1, hEq]

/-- Edge congestion `EC_η(S)` of an edge subset `S ⊆ E(H)` under a graph embedding `η`. -/
noncomputable def edgeCongestion {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq W]
    (η : GraphEmbedding G H) (S : Finset (Sym2 W)) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e ↦ ¬ Disjoint S (η.edgePathEdgeFinset e))

/-- Definitional expansion of `Papers.arxiv_2108_08177.edgeCongestion`. -/
theorem edgeCongestion_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] [DecidableEq W]
    (η : GraphEmbedding G H) (S : Finset (Sym2 W)) :
    edgeCongestion η S =
      #(G.edgeFinset.filter fun e ↦ (S ∩ η.edgePathEdgeFinset e).Nonempty) := by
  classical
  dsimp [edgeCongestion]
  congr 1; ext e
  simp [Finset.not_disjoint_iff_nonempty_inter]

/-- Wirelength `WL(G, H; η)` of a graph embedding `η` of `G` into `H`. -/
noncomputable def wirelength {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] (η : GraphEmbedding G H) : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ H.dist (η.toEquiv u) (η.toEquiv v), fun _ _ ↦ SimpleGraph.dist_comm⟩ e

/-- Definitional expansion of `Papers.arxiv_2108_08177.wirelength`. -/
theorem wirelength_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] (η : GraphEmbedding G H) :
    wirelength η =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ H.dist (η.toEquiv u) (η.toEquiv v), fun _ _ ↦ SimpleGraph.dist_comm⟩
          e := by
  rfl

/-- Wirelength equals the sum of the path-edge-set cardinalities over all edges of `G`. -/
theorem wirelength_eq_sum_card_edgePathEdgeFinset {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype V] [DecidableRel G.Adj] [DecidableEq W]
    (η : GraphEmbedding G H) :
    wirelength η = ∑ e ∈ G.edgeFinset, (η.edgePathEdgeFinset e).card := by
  rw [wirelength_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
  rw [Sym2.lift_mk, η.card_edgePathEdgeFinset_mk hadj]

/-- Wirelength equals the sum of path lengths `(η.path h).1.length` over all edges of `G`. -/
theorem wirelength_eq_sum_path_length {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] (η : GraphEmbedding G H) :
    wirelength η =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ by classical exact if h : G.Adj u v then (η.path h).1.length else 0,
          fun u v ↦ by
            classical
            by_cases h : G.Adj u v
            · simp [h, h.symm, η.path_symm h]
            · have h' : ¬ G.Adj v u := fun hs ↦ h hs.symm
              simp [h, h']⟩ e := by
  rw [wirelength_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
  classical
  simp [hadj, η.path_shortest hadj]

/-- Minimum wirelength `WL(G, H)` over all graph embeddings of `G` into `H`. -/
noncomputable def minWirelength {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [DecidableRel G.Adj] : ℕ :=
  sInf (Set.range (wirelength (G := G) (H := H)))

theorem minWirelength_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [DecidableRel G.Adj] :
    minWirelength G H = sInf (Set.range (wirelength (G := G) (H := H))) := by rfl

theorem minWirelength_le_wirelength {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableRel G.Adj] (η : GraphEmbedding G H) :
    minWirelength G H ≤ wirelength η :=
  Nat.sInf_le ⟨η, rfl⟩

theorem exists_wirelength_eq_minWirelength {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [DecidableRel G.Adj] (h : Nonempty (GraphEmbedding G H)) :
    ∃ η : GraphEmbedding G H, wirelength η = minWirelength G H :=
  Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr h)

end Papers.arxiv_2108_08177
