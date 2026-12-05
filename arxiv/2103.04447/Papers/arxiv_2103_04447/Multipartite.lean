module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Multipartite Graphs, Factorisation, Projection, and Clique Incidence Graphs

This module formalizes the foundational objects from Section 1 of Latapy, Phan, Crespelle, and
Nguyen, *Termination of Multipartite Graph Series Arising from Complex Network Modelling*
(`arXiv:2103.04447v1`):

1. **Layered `k`-partite graphs (`MultipartiteGraph`)**: a finite simple graph whose vertices are
   partitioned into `k` levels `0, ..., k - 1`, with edges occurring strictly between distinct
   levels, together with the level sets `level`, full neighborhood `neighbors`, level-restricted
   neighborhood `levelNeighbors`, and the canonical bridge to `SimpleGraph.Coloring`
   (`toColoring`, `ofColoring`, `colorable`).
2. **Clique incidence graph (`cliqueIncidenceGraph`)**: the `2`-partite graph
   `B(G) = (V, K(G), E')` of a finite simple graph `G`, linking each vertex `v ∈ V` to the
   inclusion-maximal cliques `C ∈ K(G)` containing `v`, together with the common-neighbor
   characterization of adjacency in `G` (`adj_iff_exists_common_neighbor_cliqueIncidenceGraph`).
3. **Generic factorisation (`MultipartiteGraph.factorise`)**: given a `k`-partite graph `M`
   (`k ≥ 2`) and a family `V' : Finset (Finset M.Vertex)` of vertex subsets, produces the
   `(k + 1)`-partite graph obtained by adjoining the inclusion-maximal elements `V_k` of `V'`,
   removing edges between `X ∩ V_{k - 1}` and `X \ V_{k - 1}` for each `X ∈ V_k`, and adding
   edges from each new upper vertex `X ∈ V_k` to every `y ∈ X`, together with effectiveness
   (`IsEffective`).
4. **Projection (`MultipartiteGraph.project`)** and **exact converse theorem**: given a `k`-partite
   graph (`k ≥ 3`), removes level `k - 1` and restores edges between vertices at distinct levels
   sharing a common neighbor at level `k - 1`. When every `X ∈ V'` induces a biclique between
   `X ∩ V_{k - 1}` and `X \ V_{k - 1}` (as in weak, regular, and clean factorisation), projection
   is an exact left inverse to factorisation (`project_factorise_adj_iff`), and we also note the
   sharpness of the lower-level index range `0 ≤ i ≤ k - 2` versus `1 ≤ i ≤ k - 2`.

## Main declarations

- `MultipartiteGraph`, `MultipartiteGraph.level`, `MultipartiteGraph.neighbors`,
  `MultipartiteGraph.levelNeighbors`
- `MultipartiteGraph.toColoring`, `MultipartiteGraph.ofColoring`, `MultipartiteGraph.colorable`
- `cliqueIncidenceGraph`, `adj_iff_exists_common_neighbor_cliqueIncidenceGraph`
- `MultipartiteGraph.maximalElements`, `MultipartiteGraph.IsEffective`,
  `MultipartiteGraph.factorise`, `MultipartiteGraph.project`,
  `MultipartiteGraph.project_part`, `MultipartiteGraph.project_adj_iff`
- `MultipartiteGraph.project_factorise_adj_iff`, `MultipartiteGraph.projectFactoriseIso`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 1,
*Notations and preliminary definitions*, `arXiv:2103.04447v1`):
- `MultipartiteGraph`, `level`, `neighbors`, `levelNeighbors`, `toColoring`, `ofColoring`,
  `colorable`: $k$-partite graph $G = (V_0, \ldots, V_{k-1}, E)$, $N^G(x)$, $N_i^G(x)$, and
  equivalent `Fin k`-coloring view.
- `cliqueIncidenceGraph`, `adj_iff_exists_common_neighbor_cliqueIncidenceGraph`: clique incidence
  bipartite graph $B(G) = (V, \mathcal{K}(G), E')$ and recovery of edges from common neighbors at
  level $1$.
- `factorise`, `IsEffective`: factorisation and effective factorisation.
- `project`, `projectFactoriseIso`: projection and its converse relationship with factorisation.

## Formalization notes

In Section 1 (`Multipartis.tex`, `\begin{definition}[projection]` and following remark), the text
writes $\bigcup_{1 \le i \le k - 2} V_i$ and $i, j \in \llbracket 1, k - 2 \rrbracket$ instead of
$0$-based indices $\bigcup_{0 \le i \le k - 2} V_i$ and $i, j \in \llbracket 0, k - 2 \rrbracket$,
and states that projection is the converse of factorisation independently of $V'_k$, which fails
when $V_k$ omits cross-level edges (arbitrary $V'_k$) or already starting at stage $3$ for factor
series when projecting once. See `Papers/arxiv-2103.04447/ProjectionErrata.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

/-! ### 1. Finite Layered `k`-Partite Graphs -/

/-- A finite layered `k`-partite simple graph `G = (V_0, ..., V_{k - 1}, E)` on vertex type `V`:
a finite simple graph equipped with a level assignment `part : V → Fin k` such that adjacent
vertices always lie in distinct levels. -/
@[ext]
structure MultipartiteGraph (k : ℕ) (V : Type*) where
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Assignment of each vertex to its level in `Fin k`. -/
  part : V → Fin k
  /-- Edges only connect vertices at distinct levels. -/
  part_ne_of_adj : ∀ {u v : V}, graph.Adj u v → part u ≠ part v

namespace MultipartiteGraph

section Basic

variable {k : ℕ} {V W : Type*}

/-- The finset of vertices at level `i` of a `k`-partite graph `M`. -/
noncomputable def level [Fintype V] (M : MultipartiteGraph k V) (i : Fin k) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ M.part v = i

/-- Definitional expansion of `MultipartiteGraph.level`. -/
lemma level_def [Fintype V] (M : MultipartiteGraph k V) (i : Fin k)
    [DecidablePred fun v ↦ M.part v = i] :
    M.level i = Finset.univ.filter fun v ↦ M.part v = i := by
  classical
  unfold level
  ext v
  simp

@[simp, grind =]
theorem mem_level_iff [Fintype V] (M : MultipartiteGraph k V) {i : Fin k} {v : V} :
    v ∈ M.level i ↔ M.part v = i := by
  classical simp [level_def]

/-- The finset of all neighbors `N^M(x)` of a vertex `x` in `M`. -/
noncomputable def neighbors [Fintype V] (M : MultipartiteGraph k V) (x : V) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ M.graph.Adj x y

/-- Definitional expansion of `MultipartiteGraph.neighbors`. -/
lemma neighbors_def [Fintype V] (M : MultipartiteGraph k V) (x : V)
    [DecidablePred fun y ↦ M.graph.Adj x y] :
    M.neighbors x = Finset.univ.filter fun y ↦ M.graph.Adj x y := by
  classical
  unfold neighbors
  ext y
  simp

@[simp, grind =]
theorem mem_neighbors_iff [Fintype V] (M : MultipartiteGraph k V) {x y : V} :
    y ∈ M.neighbors x ↔ M.graph.Adj x y := by
  classical simp [neighbors_def]

/-- The finset of neighbors `N_i^M(x) = N^M(x) ∩ V_i` of `x` at level `i`. -/
noncomputable def levelNeighbors [Fintype V] (M : MultipartiteGraph k V) (i : Fin k) (x : V) :
    Finset V := by
  classical exact M.neighbors x ∩ M.level i

/-- Definitional expansion of `MultipartiteGraph.levelNeighbors`. -/
lemma levelNeighbors_def [Fintype V] [DecidableEq V] (M : MultipartiteGraph k V) (i : Fin k)
    (x : V) :
    M.levelNeighbors i x = M.neighbors x ∩ M.level i := by
  classical
  unfold levelNeighbors
  ext y
  simp

@[simp, grind =]
theorem mem_levelNeighbors_iff [Fintype V] (M : MultipartiteGraph k V) {i : Fin k} {x y : V} :
    y ∈ M.levelNeighbors i x ↔ M.graph.Adj x y ∧ M.part y = i := by
  classical simp [levelNeighbors_def]

/-- A vertex has no neighbors in its own level. -/
@[simp]
theorem levelNeighbors_self [Fintype V] (M : MultipartiteGraph k V) (x : V) :
    M.levelNeighbors (M.part x) x = ∅ := by
  ext y
  simp only [mem_levelNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
  intro hadj hpart
  exact M.part_ne_of_adj hadj hpart.symm

/-- Every level-restricted neighbor of `x` is a neighbor of `x`. -/
theorem levelNeighbors_subset_neighbors [Fintype V] (M : MultipartiteGraph k V) (i : Fin k)
    (x : V) :
    M.levelNeighbors i x ⊆ M.neighbors x := by
  intro y hy
  exact (mem_neighbors_iff M).mpr ((mem_levelNeighbors_iff M).mp hy).1

/-- The `i`-th level neighbors of `x` are a subset of level `i`. -/
theorem levelNeighbors_subset_level [Fintype V] (M : MultipartiteGraph k V) (i : Fin k) (x : V) :
    M.levelNeighbors i x ⊆ M.level i := by
  intro y hy
  exact (mem_level_iff M).mpr ((mem_levelNeighbors_iff M).mp hy).2

/-- Distinct levels are disjoint. -/
theorem disjoint_level [Fintype V] (M : MultipartiteGraph k V) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (M.level i) (M.level j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((mem_level_iff M).mp hvi ▸ (mem_level_iff M).mp hvj)

/-- The levels partition the vertex set of `M`. -/
theorem biUnion_level [Fintype V] [DecidableEq V] (M : MultipartiteGraph k V) :
    Finset.univ.biUnion M.level = Finset.univ := by
  ext v
  simp

/-- The total number of vertices equals the sum of level cardinalities. -/
theorem card_vertex_eq_sum_card_level [Fintype V] (M : MultipartiteGraph k V) :
    Fintype.card V = ∑ i : Fin k, (M.level i).card := by
  classical
  rw [← Finset.card_univ, ← M.biUnion_level, Finset.card_biUnion]
  intro i _ j _ hij
  exact M.disjoint_level hij

/-- A level-preserving isomorphism between two `k`-partite graphs. -/
@[ext]
structure Iso (M : MultipartiteGraph k V) (N : MultipartiteGraph k W) where
  /-- The underlying graph isomorphism. -/
  toGraphIso : M.graph ≃g N.graph
  /-- Preservation of vertex levels. -/
  map_part : ∀ v : V, N.part (toGraphIso v) = M.part v

/-- View a `k`-partite graph as a proper `Fin k`-coloring of its underlying simple graph. -/
def toColoring (M : MultipartiteGraph k V) : M.graph.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk M.part M.part_ne_of_adj

@[simp]
theorem toColoring_apply (M : MultipartiteGraph k V) (v : V) :
    M.toColoring v = M.part v :=
  rfl

/-- Construct a `k`-partite graph from a simple graph and a proper `Fin k`-coloring. -/
def ofColoring (G : SimpleGraph V) (C : G.Coloring (Fin k)) : MultipartiteGraph k V where
  graph := G
  part := C
  part_ne_of_adj h := C.valid h

@[simp]
theorem ofColoring_graph (G : SimpleGraph V) (C : G.Coloring (Fin k)) :
    (ofColoring G C).graph = G :=
  rfl

@[simp]
theorem ofColoring_part (G : SimpleGraph V) (C : G.Coloring (Fin k)) (v : V) :
    (ofColoring G C).part v = C v :=
  rfl

@[simp]
theorem toColoring_ofColoring (G : SimpleGraph V) (C : G.Coloring (Fin k)) :
    (ofColoring G C).toColoring = C := by
  ext v
  rfl

@[simp]
theorem ofColoring_toColoring (M : MultipartiteGraph k V) :
    ofColoring M.graph M.toColoring = M :=
  rfl

/-- Every `k`-partite graph has a `k`-colorable underlying simple graph. -/
theorem colorable (M : MultipartiteGraph k V) : M.graph.Colorable k :=
  ⟨M.toColoring⟩

end Basic

/-! ### 2. Inclusion-Maximal Elements and Generic Factorisation -/

section Factorisation

variable {k : ℕ} {V : Type*}

/-- The finset of inclusion-maximal elements of a finite family `F` of finsets. -/
noncomputable def maximalElements {α : Type*} (F : Finset (Finset α)) : Finset (Finset α) := by
  classical exact F.filter fun X ↦ ∀ Y ∈ F, X ⊆ Y → Y = X

/-- Definitional expansion of `maximalElements`. -/
lemma maximalElements_def {α : Type*} (F : Finset (Finset α))
    [DecidablePred fun X ↦ ∀ Y ∈ F, X ⊆ Y → Y = X] :
    maximalElements F = F.filter fun X ↦ ∀ Y ∈ F, X ⊆ Y → Y = X := by
  classical
  unfold maximalElements
  ext X
  simp

@[simp, grind =]
theorem mem_maximalElements_iff {α : Type*} {F : Finset (Finset α)} {X : Finset α} :
    X ∈ maximalElements F ↔ X ∈ F ∧ ∀ Y ∈ F, X ⊆ Y → Y = X := by
  classical simp [maximalElements_def]

/-- `maximalElements F` is a subset of `F`. -/
theorem maximalElements_subset {α : Type*} (F : Finset (Finset α)) :
    maximalElements F ⊆ F := by
  intro X hX
  exact (mem_maximalElements_iff.mp hX).1

/-- Every element of a finite family `F` is contained in an inclusion-maximal element of `F`. -/
theorem exists_mem_maximalElements_superset {α : Type*} {F : Finset (Finset α)}
    {X : Finset α} (hX : X ∈ F) :
    ∃ Y ∈ maximalElements F, X ⊆ Y := by
  classical
  obtain ⟨Y, hYF, hYmax⟩ := (F.filter (X ⊆ ·)).exists_max_image Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨hX, Finset.Subset.rfl⟩⟩
  obtain ⟨hY_in, hXY⟩ := Finset.mem_filter.mp hYF
  refine ⟨Y, mem_maximalElements_iff.mpr ⟨hY_in, fun Z hZF hYZ ↦ ?_⟩, hXY⟩
  have hZ_in : Z ∈ F.filter (X ⊆ ·) := Finset.mem_filter.mpr ⟨hZF, hXY.trans hYZ⟩
  exact (Finset.eq_of_subset_of_card_le hYZ (hYmax Z hZ_in)).symm

/-- `maximalElements F` is nonempty if and only if `F` is nonempty. -/
@[simp]
theorem maximalElements_nonempty_iff {α : Type*} {F : Finset (Finset α)} :
    (maximalElements F).Nonempty ↔ F.Nonempty := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, (mem_maximalElements_iff.mp hX).1⟩
  · rintro ⟨X, hX⟩
    obtain ⟨Y, hY, _⟩ := exists_mem_maximalElements_superset hX
    exact ⟨Y, hY⟩

/-- A factorisation with candidate family `F` is *effective* if its set of maximal elements
`V_k = maximalElements F` is nonempty. -/
def IsEffective {α : Type*} (F : Finset (Finset α)) : Prop :=
  (maximalElements F).Nonempty

/-- Definitional expansion of `IsEffective`. -/
lemma isEffective_def {α : Type*} (F : Finset (Finset α)) :
    IsEffective F = (maximalElements F).Nonempty := rfl

@[simp, grind =]
theorem isEffective_iff {α : Type*} {F : Finset (Finset α)} :
    IsEffective F ↔ F.Nonempty :=
  maximalElements_nonempty_iff

/-- Vertex type of the factorisation of a `(k + 1)`-partite graph on `V` with respect to `F`. -/
abbrev FactoriseVertex (V : Type*) (F : Finset (Finset V)) : Type _ :=
  V ⊕ {X : Finset V // X ∈ maximalElements F}

/-- Adjacency relation for the factorisation of a `(k + 1)`-partite graph `M` with respect to a
candidate family `F`. The upper level of `M` is `Fin.last k`. -/
def factoriseAdj (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V)) :
    FactoriseVertex V F → FactoriseVertex V F → Prop
  | Sum.inl u, Sum.inl v =>
      M.graph.Adj u v ∧
        ¬∃ X ∈ maximalElements F,
          ((u ∈ X ∧ M.part u = Fin.last k ∧ v ∈ X ∧ M.part v ≠ Fin.last k) ∨
           (v ∈ X ∧ M.part v = Fin.last k ∧ u ∈ X ∧ M.part u ≠ Fin.last k))
  | Sum.inl u, Sum.inr X => u ∈ X.1
  | Sum.inr X, Sum.inl u => u ∈ X.1
  | Sum.inr _, Sum.inr _ => False

/-- The generic **factorisation** of a `(k + 1)`-partite graph `M` with respect to a candidate
family `F` of vertex subsets. It adjoins the inclusion-maximal elements of `F` as
new upper level `k + 1`, removes edges between `X ∩ V_k` and `X \ V_k` for each `X ∈ V_{k + 1}`,
and connects each new vertex `X ∈ V_{k + 1}` to every `y ∈ X`. -/
def factorise (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V)) :
    MultipartiteGraph (k + 2) (FactoriseVertex V F) where
  graph :=
    { Adj := factoriseAdj M F
      symm := ⟨by
        rintro (u | X) (v | Y) h
        · refine ⟨M.graph.symm.symm _ _ h.1, fun ⟨Z, hZ, hcase⟩ ↦ h.2 ⟨Z, hZ, hcase.symm⟩⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by
        rintro (u | X) h
        · exact M.graph.loopless.irrefl u h.1
        · exact h⟩ }
  part
    | Sum.inl v => (M.part v).castSucc
    | Sum.inr _ => Fin.last (k + 1)
  part_ne_of_adj := by
    rintro (u | X) (v | Y) h
    · exact fun heq ↦ M.part_ne_of_adj h.1 (Fin.castSucc_inj.mp heq)
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_ne_last _).symm
    · exact False.elim h

@[simp]
theorem factorise_adj_inl_inl (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (u v : V) :
    (M.factorise F).graph.Adj (Sum.inl u) (Sum.inl v) ↔
      M.graph.Adj u v ∧
        ¬∃ X ∈ maximalElements F,
          ((u ∈ X ∧ M.part u = Fin.last k ∧ v ∈ X ∧ M.part v ≠ Fin.last k) ∨
           (v ∈ X ∧ M.part v = Fin.last k ∧ u ∈ X ∧ M.part u ≠ Fin.last k)) :=
  Iff.rfl

@[simp]
theorem factorise_adj_inl_inr (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (u : V) (X : {X : Finset V // X ∈ maximalElements F}) :
    (M.factorise F).graph.Adj (Sum.inl u) (Sum.inr X) ↔ u ∈ X.1 :=
  Iff.rfl

@[simp]
theorem factorise_adj_inr_inl (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (X : {X : Finset V // X ∈ maximalElements F}) (u : V) :
    (M.factorise F).graph.Adj (Sum.inr X) (Sum.inl u) ↔ u ∈ X.1 :=
  Iff.rfl

@[simp]
theorem factorise_adj_inr_inr (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (X Y : {X : Finset V // X ∈ maximalElements F}) :
    ¬(M.factorise F).graph.Adj (Sum.inr X) (Sum.inr Y) :=
  id

@[simp]
theorem factorise_part_inl (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (v : V) :
    (M.factorise F).part (Sum.inl v) = (M.part v).castSucc :=
  rfl

@[simp]
theorem factorise_part_inr (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (X : {X : Finset V // X ∈ maximalElements F}) :
    (M.factorise F).part (Sum.inr X) = Fin.last (k + 1) :=
  rfl

/-- The upper level of `M.factorise F` is nonempty iff `IsEffective F`. -/
theorem level_last_factorise_nonempty_iff [Fintype V] (M : MultipartiteGraph (k + 1) V)
    (F : Finset (Finset V)) :
    ((M.factorise F).level (Fin.last (k + 1))).Nonempty ↔ IsEffective F := by
  constructor
  · rintro ⟨u | X, hu⟩
    · rw [mem_level_iff, factorise_part_inl] at hu
      exact absurd hu (Fin.castSucc_ne_last _)
    · exact ⟨X.1, X.2⟩
  · rintro ⟨X, hX⟩
    exact ⟨Sum.inr ⟨X, hX⟩, (mem_level_iff _).mpr rfl⟩

/-- The cardinality of the new upper level equals `(maximalElements F).card`. -/
theorem card_level_last_factorise [Fintype V] (M : MultipartiteGraph (k + 1) V)
    (F : Finset (Finset V)) :
    ((M.factorise F).level (Fin.last (k + 1))).card = (maximalElements F).card := by
  classical
  have h : (M.factorise F).level (Fin.last (k + 1)) =
      Finset.univ.image
        (Sum.inr : {X : Finset V // X ∈ maximalElements F} → FactoriseVertex V F) := by
    ext (u | X)
    · simp [Fin.castSucc_ne_last]
    · simp
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_coe]

/-- The lower levels of `M.factorise F` have the same cardinality as in `M`. -/
theorem card_level_castSucc_factorise [Fintype V] (M : MultipartiteGraph (k + 1) V)
    (F : Finset (Finset V)) (i : Fin (k + 1)) :
    ((M.factorise F).level i.castSucc).card = (M.level i).card := by
  classical
  have h : (M.factorise F).level i.castSucc =
      (M.level i).image (Sum.inl : V → FactoriseVertex V F) := by
    ext (u | X)
    · simp [Fin.castSucc_inj]
    · simp [(Fin.castSucc_ne_last i).symm]
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective]

/-- Every edge between two vertices strictly below level `k` is preserved by factorisation. -/
theorem factorise_adj_inl_inl_of_part_ne_last (M : MultipartiteGraph (k + 1) V)
    (F : Finset (Finset V)) {u v : V}
    (hu : M.part u ≠ Fin.last k) (hv : M.part v ≠ Fin.last k) :
    (M.factorise F).graph.Adj (Sum.inl u) (Sum.inl v) ↔ M.graph.Adj u v := by
  simp [hu, hv]

/-! ### 3. Projection and Converse Relationship -/

/-- The lower-level vertex subtype of a `(k + 2)`-partite graph (levels `0, ..., k`). -/
abbrev LowerVertex (M : MultipartiteGraph (k + 2) V) : Type _ :=
  {v : V // M.part v ≠ Fin.last (k + 1)}

/-- Adjacency relation for the projection of a `(k + 2)`-partite graph `M` onto levels
`0, ..., k`: two vertices at distinct levels `0 ≤ i, j ≤ k` are adjacent iff they were already
adjacent in `M` or share a common neighbor in the upper level `k + 1`. -/
def projectAdj (M : MultipartiteGraph (k + 2) V) (u v : M.LowerVertex) : Prop :=
  M.graph.Adj u.1 v.1 ∨
    (M.part u.1 ≠ M.part v.1 ∧
      ∃ t : V, M.part t = Fin.last (k + 1) ∧ M.graph.Adj u.1 t ∧ M.graph.Adj v.1 t)

/-- The **projection** of a `(k + 2)`-partite graph `M` (using 0-based level indexing
`0 ≤ i ≤ k`): removes the upper level `k + 1` and joins any pair of vertices at distinct
lower levels that have a common neighbor in level `k + 1`. -/
def project (M : MultipartiteGraph (k + 2) V) : MultipartiteGraph (k + 1) M.LowerVertex where
  graph :=
    { Adj := projectAdj M
      symm := ⟨by
        intro u v h
        rcases h with h | ⟨hne, t, ht, hut, hvt⟩
        · exact Or.inl (M.graph.symm.symm _ _ h)
        · exact Or.inr ⟨hne.symm, t, ht, hvt, hut⟩⟩
      loopless := ⟨by
        intro u h
        rcases h with h | ⟨hne, _⟩
        · exact M.graph.loopless.irrefl u.1 h
        · exact hne rfl⟩ }
  part v := ⟨(M.part v.1).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (M.part v.1).isLt)
    (fun h ↦ v.2 (Fin.ext h))⟩
  part_ne_of_adj := by
    intro u v h heq
    have hval : (M.part u.1).val = (M.part v.1).val := congrArg (fun x : Fin (k + 1) ↦ x.val) heq
    have hpart : M.part u.1 = M.part v.1 := Fin.ext hval
    rcases h with h | ⟨hne, _⟩
    · exact M.part_ne_of_adj h hpart
    · exact hne hpart

@[simp]
theorem project_part (M : MultipartiteGraph (k + 2) V) (v : M.LowerVertex) :
    (M.project.part v).val = (M.part v.1).val :=
  rfl

theorem project_adj_iff (M : MultipartiteGraph (k + 2) V) (u v : M.LowerVertex) :
    M.project.graph.Adj u v ↔ projectAdj M u v :=
  Iff.rfl

/-- Canonical bijection between `V` and `(M.factorise F).LowerVertex`. -/
def factoriseLowerEquiv (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V)) :
    V ≃ (M.factorise F).LowerVertex where
  toFun v := ⟨Sum.inl v, Fin.castSucc_ne_last _⟩
  invFun
    | ⟨Sum.inl v, _⟩ => v
    | ⟨Sum.inr _, h⟩ => absurd rfl h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => absurd rfl h

/-- Condition on a candidate family `F` under which `project` is the exact converse of `factorise`:
every maximal element `X ∈ maximalElements F` only links pairs of vertices at distinct levels that
are already adjacent in `M` (in particular, `X` is a biclique between `X ∩ V_k` and `X \ V_k` with
no newly created non-edges among `X \ V_k`). -/
def IsProjectableFamily (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V)) : Prop :=
  ∀ X ∈ maximalElements F, ∀ u ∈ X, ∀ v ∈ X, M.part u ≠ M.part v → M.graph.Adj u v

/-- Definitional expansion of `IsProjectableFamily`. -/
lemma isProjectableFamily_def (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V)) :
    IsProjectableFamily M F =
      (∀ X ∈ maximalElements F, ∀ u ∈ X, ∀ v ∈ X, M.part u ≠ M.part v → M.graph.Adj u v) := rfl

/-- Exact converse theorem for projection and factorisation: whenever `F` is projectable (every
maximal `X ∈ V_{k+1}` connects only pairs already adjacent across distinct levels), projecting
`M.factorise F` recovers `M` up to canonical level-preserving isomorphism. -/
theorem project_factorise_adj_iff (M : MultipartiteGraph (k + 1) V)
    (F : Finset (Finset V)) (hF : IsProjectableFamily M F) (u v : V) :
    (M.factorise F).project.graph.Adj (factoriseLowerEquiv M F u) (factoriseLowerEquiv M F v) ↔
      M.graph.Adj u v := by
  constructor
  · rintro (⟨hadj, _⟩ | ⟨hne, t, ht, hut, hvt⟩)
    · exact hadj
    · rcases t with w | X
      · exact absurd ht (Fin.castSucc_ne_last _)
      · exact hF X.1 X.2 u hut v hvt (fun h ↦ hne (by simp [factoriseLowerEquiv, h]))
  · intro hadj
    by_cases hrem : ∃ X ∈ maximalElements F,
        ((u ∈ X ∧ M.part u = Fin.last k ∧ v ∈ X ∧ M.part v ≠ Fin.last k) ∨
         (v ∈ X ∧ M.part v = Fin.last k ∧ u ∈ X ∧ M.part u ≠ Fin.last k))
    · obtain ⟨X, hX, hcase⟩ := hrem
      right
      refine ⟨fun h ↦ M.part_ne_of_adj hadj (Fin.castSucc_inj.mp h), Sum.inr ⟨X, hX⟩, rfl, ?_, ?_⟩
      · rcases hcase with ⟨huX, _, _, _⟩ | ⟨_, _, huX, _⟩ <;> exact huX
      · rcases hcase with ⟨_, _, hvX, _⟩ | ⟨hvX, _, _, _⟩ <;> exact hvX
    · left
      exact ⟨hadj, hrem⟩

/-- Canonical level-preserving isomorphism `M ≃ (M.factorise F).project` for any projectable
candidate family `F`. -/
def projectFactoriseIso (M : MultipartiteGraph (k + 1) V) (F : Finset (Finset V))
    (hF : IsProjectableFamily M F) :
    M.Iso (M.factorise F).project where
  toGraphIso :=
    { toEquiv := factoriseLowerEquiv M F
      map_rel_iff' := project_factorise_adj_iff M F hF _ _ }
  map_part v := by
    ext
    rfl

end Factorisation

end MultipartiteGraph

/-! ### 4. Clique Incidence Bipartite Graph `B(G)` -/

section CliqueIncidence

variable {V : Type*} [Fintype V]

/-- Vertex type of the clique incidence bipartite graph `B(G)`: level 0 is `V`, level 1 is
`{C : Finset V // C ∈ G.maximalCliquesFinset}`. -/
abbrev CliqueIncidenceVertex (G : SimpleGraph V) : Type _ :=
  V ⊕ {C : Finset V // C ∈ G.maximalCliquesFinset}

/-- Adjacency relation for the clique incidence bipartite graph `B(G)`. -/
def cliqueIncidenceAdj (G : SimpleGraph V) :
    CliqueIncidenceVertex G → CliqueIncidenceVertex G → Prop
  | Sum.inl v, Sum.inr C => v ∈ C.1
  | Sum.inr C, Sum.inl v => v ∈ C.1
  | _, _ => False

/-- The **clique incidence bipartite graph** `B(G) = (V, K(G), E')` of a finite simple graph `G`:
level `0` consists of the vertices of `G`, level `1` consists of the inclusion-maximal cliques
`K(G)` of `G`, and `v ~ C` iff `v ∈ C`. -/
noncomputable def cliqueIncidenceGraph (G : SimpleGraph V) :
    MultipartiteGraph 2 (CliqueIncidenceVertex G) where
  graph :=
    { Adj := cliqueIncidenceAdj G
      symm := ⟨by rintro (v | C) (w | D) h <;> exact h⟩
      loopless := ⟨by rintro (v | C) h <;> exact h⟩ }
  part
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  part_ne_of_adj := by
    rintro (v | C) (w | D) h
    · exact False.elim h
    · exact Fin.zero_ne_one
    · exact Fin.zero_ne_one.symm
    · exact False.elim h

@[simp]
theorem cliqueIncidenceGraph_adj_inl_inr (G : SimpleGraph V) (v : V)
    (C : {C : Finset V // C ∈ G.maximalCliquesFinset}) :
    (cliqueIncidenceGraph G).graph.Adj (Sum.inl v) (Sum.inr C) ↔ v ∈ C.1 :=
  Iff.rfl

@[simp]
theorem cliqueIncidenceGraph_adj_inr_inl (G : SimpleGraph V)
    (C : {C : Finset V // C ∈ G.maximalCliquesFinset}) (v : V) :
    (cliqueIncidenceGraph G).graph.Adj (Sum.inr C) (Sum.inl v) ↔ v ∈ C.1 :=
  Iff.rfl

@[simp]
theorem cliqueIncidenceGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    ¬(cliqueIncidenceGraph G).graph.Adj (Sum.inl u) (Sum.inl v) :=
  id

@[simp]
theorem cliqueIncidenceGraph_adj_inr_inr (G : SimpleGraph V)
    (C D : {C : Finset V // C ∈ G.maximalCliquesFinset}) :
    ¬(cliqueIncidenceGraph G).graph.Adj (Sum.inr C) (Sum.inr D) :=
  id

@[simp]
theorem cliqueIncidenceGraph_part_inl (G : SimpleGraph V) (v : V) :
    (cliqueIncidenceGraph G).part (Sum.inl v) = 0 :=
  rfl

@[simp]
theorem cliqueIncidenceGraph_part_inr (G : SimpleGraph V)
    (C : {C : Finset V // C ∈ G.maximalCliquesFinset}) :
    (cliqueIncidenceGraph G).part (Sum.inr C) = 1 :=
  rfl

/-- Level `0` of `B(G)` has cardinality `Fintype.card V`. -/
theorem card_level_zero_cliqueIncidenceGraph (G : SimpleGraph V) :
    ((cliqueIncidenceGraph G).level 0).card = Fintype.card V := by
  classical
  have h : (cliqueIncidenceGraph G).level 0 =
      Finset.univ.image (Sum.inl : V → CliqueIncidenceVertex G) := by
    ext (v | C) <;> simp
  rw [h, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]

/-- Level `1` of `B(G)` has cardinality `G.maximalCliquesFinset.card`. -/
theorem card_level_one_cliqueIncidenceGraph (G : SimpleGraph V) :
    ((cliqueIncidenceGraph G).level 1).card = G.maximalCliquesFinset.card := by
  classical
  have h : (cliqueIncidenceGraph G).level 1 =
      Finset.univ.image
        (Sum.inr : {C : Finset V // C ∈ G.maximalCliquesFinset} → CliqueIncidenceVertex G) := by
    ext (v | C) <;> simp
  rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_coe]

/-- The level-0 neighbors of a maximal clique vertex `C` in `B(G)` correspond to the elements of
`C`. -/
theorem neighbors_cliqueIncidenceGraph_inr [DecidableEq V] (G : SimpleGraph V)
    (C : {C : Finset V // C ∈ G.maximalCliquesFinset}) :
    (cliqueIncidenceGraph G).neighbors (Sum.inr C) = C.1.image Sum.inl := by
  classical
  ext (v | D) <;> simp

/-- Two vertices `u, v : V` are adjacent in `G` if and only if `u ≠ v` and `Sum.inl u`,
`Sum.inl v` share a common neighbor at level `1` of `cliqueIncidenceGraph G`
(`Multipartis.tex:227`). -/
theorem adj_iff_exists_common_neighbor_cliqueIncidenceGraph (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔
      u ≠ v ∧ ∃ t : CliqueIncidenceVertex G,
        (cliqueIncidenceGraph G).part t = 1 ∧
        (cliqueIncidenceGraph G).graph.Adj (Sum.inl u) t ∧
        (cliqueIncidenceGraph G).graph.Adj (Sum.inl v) t := by
  classical
  constructor
  · intro huv
    refine ⟨huv.ne, ?_⟩
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hxy rfl).elim
    obtain ⟨C, hC, huvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
    refine ⟨Sum.inr ⟨C, hC⟩, rfl, huvC (by simp), huvC (by simp)⟩
  · rintro ⟨hne, t, ht, hut, hvt⟩
    rcases t with w | C
    · exact absurd ht Fin.zero_ne_one
    · exact G.isClique_of_mem_maximalCliquesFinset C.2 hut hvt hne

end CliqueIncidence

end Papers.arxiv_2103_04447
