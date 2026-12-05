module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Tom Gur, Igor Shinkar,
   "Derandomization of Cell Sampling", arXiv:2108.05970, https://arxiv.org/abs/2108.05970.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for "Derandomization of Cell Sampling"

This module defines the combinatorial and data-structure objects used throughout the
formalization of Alexander Golovnev, Tom Gur, and Igor Shinkar, *Derandomization of Cell
Sampling* (`arXiv:2108.05970`), built directly on canonical `PaperLib` and `CslibFrontier`
carriers:

* `Combinatorics.Multigraph` (`PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`) for
  multigraphs with parallel edges, parallel self-loops, and loop-double vertex degrees;
* `MultiHypergraph` (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`) for edge-indexed
  `t`-hypergraphs and `t`-uniform hypergraphs allowing parallel hyperedges;
* `Cslib.Probability.IsKWiseIndependentHash` (`CslibFrontier.Probability.KWiseIndependent`) for
  `k`-wise independent functions `f : (Fin n → F) → Fin m → F`.

## Main definitions

* `Papers.arxiv_2108_05970.spannedEdges`, `Papers.arxiv_2108_05970.spannedEdgeCount`:
  edges of a multigraph spanned by a vertex set `S`.
* `Papers.arxiv_2108_05970.IsMultigraphPath`, `Papers.arxiv_2108_05970.IsMultigraphCycle`,
  `Papers.arxiv_2108_05970.IsMultigraphTadpole`: simple paths, multigraph cycles (allowing
  self-loops of length `1` and parallel-edge cycles of length `2`), and tadpoles for
  Claim 4 (``).
* `Papers.arxiv_2108_05970.IsTHypergraph`, `Papers.arxiv_2108_05970.spannedHyperedges`,
  `Papers.arxiv_2108_05970.spannedHyperedgeCount`: `t`-hypergraphs (every edge of size `≤ t`)
  and spanned hyperedges.
* `Papers.arxiv_2108_05970.NonAdaptiveStaticDS`: non-adaptive static cell-probe data
  structures over a finite field `F` with `n` inputs, `m` queries, `s` memory cells, and at
  most `t` probes per query, together with the trivial lookup-table (`s = m, t = 1`) and
  raw-input (`s = n, t = n`) constructions from Section 1.
-/

public section

namespace Papers.arxiv_2108_05970

open Finset
open scoped BigOperators

section MultigraphSpanned

variable {V E : Type*}

/-- The finset of edges of a finite-edge multigraph `G` whose endpoints all belong to `S`. -/
noncomputable def spannedEdges (G : Combinatorics.Multigraph V E) [Fintype E]
    (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦ ∀ v ∈ G.ends e, v ∈ S

/-- The number of edges of a finite-edge multigraph `G` spanned by a vertex subset `S`. -/
noncomputable def spannedEdgeCount (G : Combinatorics.Multigraph V E) [Fintype E]
    (S : Finset V) : ℕ :=
  (spannedEdges G S).card

/-- `spannedEdgeCount G S` is the cardinality of `spannedEdges G S`. -/
theorem spannedEdgeCount_eq_card (G : Combinatorics.Multigraph V E) [Fintype E] (S : Finset V) :
    spannedEdgeCount G S = (spannedEdges G S).card := by
  rfl

/-- An edge `e` is spanned by `S` iff every endpoint of `e` belongs to `S`. -/
theorem mem_spannedEdges_iff {G : Combinatorics.Multigraph V E} [Fintype E]
    {S : Finset V} {e : E} :
    e ∈ spannedEdges G S ↔ ∀ v ∈ G.ends e, v ∈ S := by
  classical
  simp only [spannedEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An edge linking `u` and `v` is spanned by `S` iff both `u ∈ S` and `v ∈ S`. -/
theorem mem_spannedEdges_of_isLink {G : Combinatorics.Multigraph V E} [Fintype E]
    {S : Finset V} {e : E} {u v : V} (h : G.IsLink e u v) :
    e ∈ spannedEdges G S ↔ u ∈ S ∧ v ∈ S := by
  rw [mem_spannedEdges_iff, h.ends_eq]
  constructor
  · intro hs
    exact ⟨hs u (Sym2.mem_mk_left u v), hs v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨hu, hv⟩ w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu
    · exact hv

/-- The empty vertex set spans no edges of a multigraph. -/
@[simp]
theorem spannedEdges_empty (G : Combinatorics.Multigraph V E) [Fintype E] :
    spannedEdges G ∅ = ∅ := by
  ext e
  simp only [mem_spannedEdges_iff, Finset.notMem_empty, iff_false]
  rcases G.exists_isLink e with ⟨u, v, huv⟩
  intro h
  exact h u huv.left_mem

/-- The empty vertex set spans `0` edges. -/
@[simp]
theorem spannedEdgeCount_empty (G : Combinatorics.Multigraph V E) [Fintype E] :
    spannedEdgeCount G ∅ = 0 := by
  simp [spannedEdgeCount]

/-- The full vertex set `Finset.univ` spans every edge of a finite multigraph. -/
@[simp]
theorem spannedEdges_univ [Fintype V] (G : Combinatorics.Multigraph V E) [Fintype E] :
    spannedEdges G Finset.univ = Finset.univ := by
  ext e
  simp [mem_spannedEdges_iff]

/-- The full vertex set spans all `Fintype.card E` edges. -/
@[simp]
theorem spannedEdgeCount_univ [Fintype V] (G : Combinatorics.Multigraph V E) [Fintype E] :
    spannedEdgeCount G Finset.univ = Fintype.card E := by
  simp [spannedEdgeCount]

/-- `spannedEdges` is monotone with respect to vertex-set inclusion. -/
@[gcongr]
theorem spannedEdges_mono {G : Combinatorics.Multigraph V E} [Fintype E]
    {S T : Finset V} (hST : S ⊆ T) :
    spannedEdges G S ⊆ spannedEdges G T := by
  intro e he
  rw [mem_spannedEdges_iff] at he ⊢
  exact fun v hv ↦ hST (he v hv)

/-- `spannedEdgeCount` is monotone with respect to vertex-set inclusion. -/
@[gcongr]
theorem spannedEdgeCount_mono {G : Combinatorics.Multigraph V E} [Fintype E]
    {S T : Finset V} (hST : S ⊆ T) :
    spannedEdgeCount G S ≤ spannedEdgeCount G T :=
  Finset.card_le_card (spannedEdges_mono hST)

/-- The number of edges spanned by `S` is at most the total number of edges `Fintype.card E`. -/
theorem spannedEdgeCount_le_card (G : Combinatorics.Multigraph V E) [Fintype E] (S : Finset V) :
    spannedEdgeCount G S ≤ Fintype.card E :=
  Finset.card_le_univ _

/-- Any finset of edges whose endpoints all lie in `S` has cardinality at most
`spannedEdgeCount G S`. -/
theorem card_le_spannedEdgeCount_of_subset {G : Combinatorics.Multigraph V E} [Fintype E]
    {S : Finset V} {F : Finset E} (hF : ∀ e ∈ F, ∀ v ∈ G.ends e, v ∈ S) :
    F.card ≤ spannedEdgeCount G S :=
  Finset.card_le_card fun e he ↦ mem_spannedEdges_iff.mpr (hF e he)

end MultigraphSpanned

section MultigraphPathsCycles

variable {V E : Type*}

/-- A simple path `(p₁, ..., pₖ)` of `k = verts.length ≥ 1` distinct vertices and `k - 1`
distinct edges in a multigraph `G`, where `edges[i]` links `verts[i]` to `verts[i + 1]`. -/
structure IsMultigraphPath (G : Combinatorics.Multigraph V E)
    (verts : List V) (edges : List E) : Prop where
  /-- The number of vertices exceeds the number of edges by `1`. -/
  length_eq : verts.length = edges.length + 1
  /-- The path visits no vertex twice. -/
  verts_nodup : verts.Nodup
  /-- The path uses no edge twice. -/
  edges_nodup : edges.Nodup
  /-- Consecutive vertices are linked by the corresponding edge. -/
  isLink : ∀ (i : ℕ) (hi : i < edges.length),
    G.IsLink edges[i] verts[i] verts[i + 1]

/-- A cycle `(c₁, ..., c_ℓ)` of length `ℓ = verts.length ≥ 1` in a multigraph `G`.
Length `1` corresponds to a self-loop, length `2` to a pair of distinct parallel edges between
two distinct vertices, and length `≥ 3` to a simple cycle. -/
structure IsMultigraphCycle (G : Combinatorics.Multigraph V E)
    (verts : List V) (edges : List E) : Prop where
  /-- A cycle has the same number of vertices and edges. -/
  length_eq : verts.length = edges.length
  /-- A cycle has length at least `1`. -/
  length_pos : 1 ≤ verts.length
  /-- The vertices along the cycle are pairwise distinct. -/
  verts_nodup : verts.Nodup
  /-- The edges along the cycle are pairwise distinct. -/
  edges_nodup : edges.Nodup
  /-- Each edge `edges[i]` links `verts[i]` to `verts[(i + 1) % verts.length]`. -/
  isLink : ∀ (i : ℕ) (hi : i < edges.length),
    G.IsLink edges[i] (verts[i]'(length_eq ▸ hi))
      (verts[(i + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

/-- A tadpole graph starting at `v` in a multigraph `G`, consisting of a simple path
`(p₁, ..., pₖ)` with `p₁ = v` and a cycle `(c₁, ..., c_ℓ)` with `pₖ = c₁` such that the
strictly preceding path vertices `(p₁, ..., pₖ₋₁)` are disjoint from `(c₁, ..., c_ℓ)`. -/
structure IsMultigraphTadpole (G : Combinatorics.Multigraph V E) (v : V)
    (pVerts : List V) (pEdges : List E) (cVerts : List V) (cEdges : List E) : Prop where
  /-- `(pVerts, pEdges)` is a simple path in `G`. -/
  path : IsMultigraphPath G pVerts pEdges
  /-- `(cVerts, cEdges)` is a cycle in `G`. -/
  cycle : IsMultigraphCycle G cVerts cEdges
  /-- The path starts at `v`. -/
  start_eq : pVerts.head? = some v
  /-- The path ends at the first vertex of the cycle. -/
  attach_eq : pVerts.getLast? = cVerts.head?
  /-- Path vertices before `pₖ = c₁` are disjoint from the cycle vertices. -/
  disjoint_dropLast : List.Disjoint pVerts.dropLast cVerts

/-- The trivial path `[v]` of `1` vertex and `0` edges. -/
theorem isMultigraphPath_singleton (G : Combinatorics.Multigraph V E) (v : V) :
    IsMultigraphPath G [v] [] where
  length_eq := rfl
  verts_nodup := List.nodup_singleton v
  edges_nodup := List.nodup_nil
  isLink i hi := absurd hi (Nat.not_lt_zero i)

/-- Every vertex of a multigraph cycle has `cVerts.length ≥ 1`, and its `Finset` has the same
cardinality as the list length. -/
theorem IsMultigraphCycle.card_toFinset_verts [DecidableEq V]
    {G : Combinatorics.Multigraph V E} {cVerts : List V} {cEdges : List E}
    (hc : IsMultigraphCycle G cVerts cEdges) :
    cVerts.toFinset.card = cVerts.length :=
  List.toFinset_card_of_nodup hc.verts_nodup

/-- The `Finset` of edges of a multigraph cycle has cardinality equal to `cVerts.length`. -/
theorem IsMultigraphCycle.card_toFinset_edges [DecidableEq E]
    {G : Combinatorics.Multigraph V E} {cVerts : List V} {cEdges : List E}
    (hc : IsMultigraphCycle G cVerts cEdges) :
    cEdges.toFinset.card = cVerts.length := by
  rw [List.toFinset_card_of_nodup hc.edges_nodup, hc.length_eq]

/-- Every edge of a multigraph cycle has both endpoints in the cycle's vertex set. -/
theorem IsMultigraphCycle.mem_spannedEdges [DecidableEq V] [Fintype E]
    {G : Combinatorics.Multigraph V E} {cVerts : List V} {cEdges : List E}
    (hc : IsMultigraphCycle G cVerts cEdges) {e : E} (he : e ∈ cEdges) :
    e ∈ spannedEdges G cVerts.toFinset := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  have hlink := hc.isLink i hi
  rw [mem_spannedEdges_of_isLink hlink]
  exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩

/-- Every vertex set of a multigraph cycle spans at least as many edges as its length. -/
theorem IsMultigraphCycle.length_le_spannedEdgeCount [DecidableEq V] [Fintype E]
    {G : Combinatorics.Multigraph V E} {cVerts : List V} {cEdges : List E}
    (hc : IsMultigraphCycle G cVerts cEdges) :
    cVerts.length ≤ spannedEdgeCount G cVerts.toFinset := by
  classical
  rw [← hc.card_toFinset_edges]
  exact Finset.card_le_card fun e he ↦ hc.mem_spannedEdges (List.mem_toFinset.mp he)

/-- Every edge of a simple path has both endpoints in the path's vertex set. -/
theorem IsMultigraphPath.mem_spannedEdges [DecidableEq V] [Fintype E]
    {G : Combinatorics.Multigraph V E} {pVerts : List V} {pEdges : List E}
    (hp : IsMultigraphPath G pVerts pEdges) {e : E} (he : e ∈ pEdges) :
    e ∈ spannedEdges G pVerts.toFinset := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  have hlink := hp.isLink i hi
  rw [mem_spannedEdges_of_isLink hlink]
  exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩

/-- In a tadpole graph, the path edges and cycle edges are disjoint. -/
theorem IsMultigraphTadpole.disjoint_edges {G : Combinatorics.Multigraph V E} {v : V}
    {pVerts : List V} {pEdges : List E} {cVerts : List V} {cEdges : List E}
    (ht : IsMultigraphTadpole G v pVerts pEdges cVerts cEdges) :
    List.Disjoint pEdges cEdges := by
  intro e hpe hce
  rcases List.mem_iff_getElem.mp hpe with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hce with ⟨j, hj, hEq⟩
  have hpLink := ht.path.isLink i hi
  have hcLink := ht.cycle.isLink j hj
  rw [hEq] at hcLink
  have hip : i < pVerts.length := by rw [ht.path.length_eq]; omega
  have hmem : pVerts[i]'hip ∈ G.ends pEdges[i] := hpLink.left_mem
  rw [hcLink.ends_eq, Sym2.mem_iff] at hmem
  have hdrop : pVerts[i]'hip ∈ pVerts.dropLast := by
    rw [List.mem_iff_getElem]
    refine ⟨i, ?_, ?_⟩
    · rw [List.length_dropLast, ht.path.length_eq]; omega
    · simp
  have hcMem : pVerts[i]'hip ∈ cVerts := by
    rcases hmem with h1 | h2
    · rw [h1]; exact List.getElem_mem _
    · rw [h2]; exact List.getElem_mem _
  exact ht.disjoint_dropLast hdrop hcMem

/-- The vertex set of a tadpole graph `(pVerts, cVerts)` has cardinality
`pVerts.length + cVerts.length - 1`. -/
theorem IsMultigraphTadpole.card_union_verts [DecidableEq V] {G : Combinatorics.Multigraph V E}
    {v : V} {pVerts : List V} {pEdges : List E} {cVerts : List V} {cEdges : List E}
    (ht : IsMultigraphTadpole G v pVerts pEdges cVerts cEdges) :
    (pVerts.toFinset ∪ cVerts.toFinset).card = pVerts.length + cVerts.length - 1 := by
  have hp_ne : pVerts ≠ [] := by
    intro h; rw [h] at ht; exact absurd ht.path.length_eq (by simp)
  have hc_ne : cVerts ≠ [] := by
    intro h; have := ht.cycle.length_pos; rw [h] at this; simp at this
  have hlast_eq : pVerts.getLast hp_ne = cVerts.head hc_ne := by
    have h1 := ht.attach_eq
    rw [List.getLast?_eq_some_getLast hp_ne, List.head?_eq_some_head hc_ne] at h1
    exact Option.some.inj h1
  have hunion : pVerts.toFinset ∪ cVerts.toFinset = pVerts.dropLast.toFinset ∪ cVerts.toFinset := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (hx | hx)
      · have hsplit : pVerts = pVerts.dropLast ++ [pVerts.getLast hp_ne] :=
          (List.dropLast_append_getLast hp_ne).symm
        rw [hsplit, List.mem_append, List.mem_singleton] at hx
        rcases hx with hdl | rfl
        · exact Or.inl hdl
        · exact Or.inr (hlast_eq ▸ List.head_mem hc_ne)
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl (List.dropLast_subset _ hx)
      · exact Or.inr hx
  have hdisj : Disjoint pVerts.dropLast.toFinset cVerts.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact ht.disjoint_dropLast (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    List.toFinset_card_of_nodup (ht.path.verts_nodup.sublist (List.dropLast_sublist _)),
    List.toFinset_card_of_nodup ht.cycle.verts_nodup, List.length_dropLast]
  have hp_pos : 1 ≤ pVerts.length := by rw [ht.path.length_eq]; omega
  omega

/-- The edge set of a tadpole graph has cardinality `pVerts.length + cVerts.length - 1`, and
all its edges are spanned by `pVerts.toFinset ∪ cVerts.toFinset`. -/
theorem IsMultigraphTadpole.card_union_edges [DecidableEq E] {G : Combinatorics.Multigraph V E}
    {v : V} {pVerts : List V} {pEdges : List E} {cVerts : List V} {cEdges : List E}
    (ht : IsMultigraphTadpole G v pVerts pEdges cVerts cEdges) :
    (pEdges.toFinset ∪ cEdges.toFinset).card = pVerts.length + cVerts.length - 1 := by
  have hdisj : Disjoint pEdges.toFinset cEdges.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact ht.disjoint_edges (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup ht.path.edges_nodup,
    List.toFinset_card_of_nodup ht.cycle.edges_nodup, ht.path.length_eq, ← ht.cycle.length_eq]
  omega

end MultigraphPathsCycles

section HypergraphDefs

variable {V E : Type*}

/-- A multi-hypergraph `H` is a `t`-hypergraph if every active hyperedge contains at most `t`
distinct vertices. -/
def IsTHypergraph (t : ℕ) (H : MultiHypergraph V E) : Prop :=
  ∀ e ∈ H.edges, (H.inc e).card ≤ t

/-- Every active hyperedge of a `t`-hypergraph has at most `t` vertices. -/
theorem IsTHypergraph.card_inc_le {t : ℕ} {H : MultiHypergraph V E}
    (h : IsTHypergraph t H) {e : E} (he : e ∈ H.edges) :
    (H.inc e).card ≤ t :=
  h e he

/-- Characterization of `IsTHypergraph`. -/
theorem isTHypergraph_iff {t : ℕ} {H : MultiHypergraph V E} :
    IsTHypergraph t H ↔ ∀ e ∈ H.edges, (H.inc e).card ≤ t :=
  Iff.rfl

/-- The finset of active hyperedges of `H` spanned by a vertex subset `S`
(i.e. all vertices of the hyperedge belong to `S`). -/
noncomputable def spannedHyperedges (H : MultiHypergraph V E) (S : Finset V) : Finset E := by
  classical
  exact H.edges.filter fun e ↦ H.inc e ⊆ S

/-- The number of active hyperedges of `H` spanned by a vertex subset `S`. -/
noncomputable def spannedHyperedgeCount (H : MultiHypergraph V E) (S : Finset V) : ℕ :=
  (spannedHyperedges H S).card

/-- `spannedHyperedgeCount H S` is the cardinality of `spannedHyperedges H S`. -/
theorem spannedHyperedgeCount_eq_card (H : MultiHypergraph V E) (S : Finset V) :
    spannedHyperedgeCount H S = (spannedHyperedges H S).card := by
  rfl

/-- A hyperedge `e` is spanned by `S` iff `e ∈ H.edges` and `H.inc e ⊆ S`. -/
theorem mem_spannedHyperedges_iff {H : MultiHypergraph V E} {S : Finset V} {e : E} :
    e ∈ spannedHyperedges H S ↔ e ∈ H.edges ∧ H.inc e ⊆ S := by
  classical
  simp only [spannedHyperedges, Finset.mem_filter]

/-- `spannedHyperedges` is monotone with respect to vertex-set inclusion. -/
@[gcongr]
theorem spannedHyperedges_mono {H : MultiHypergraph V E} {S T : Finset V} (hST : S ⊆ T) :
    spannedHyperedges H S ⊆ spannedHyperedges H T := by
  intro e he
  rw [mem_spannedHyperedges_iff] at he ⊢
  exact ⟨he.1, he.2.trans hST⟩

/-- `spannedHyperedgeCount` is monotone with respect to vertex-set inclusion. -/
@[gcongr]
theorem spannedHyperedgeCount_mono {H : MultiHypergraph V E} {S T : Finset V} (hST : S ⊆ T) :
    spannedHyperedgeCount H S ≤ spannedHyperedgeCount H T :=
  Finset.card_le_card (spannedHyperedges_mono hST)

/-- The number of hyperedges spanned by `S` is at most `#H.edges`. -/
theorem spannedHyperedgeCount_le_card_edges (H : MultiHypergraph V E) (S : Finset V) :
    spannedHyperedgeCount H S ≤ H.edges.card :=
  Finset.card_le_card (by classical exact Finset.filter_subset _ _)

/-- The full vertex set `H.verts` spans all active hyperedges of `H`. -/
@[simp]
theorem spannedHyperedges_verts (H : MultiHypergraph V E) :
    spannedHyperedges H H.verts = H.edges := by
  ext e
  simp only [mem_spannedHyperedges_iff, and_iff_left_iff_imp]
  exact fun he ↦ H.inc_subset_verts he

/-- A `t`-uniform multi-hypergraph is in particular a `t`-hypergraph. -/
theorem isTHypergraph_of_isUniform {t : ℕ} {H : MultiHypergraph V E} (h : H.IsUniform t) :
    IsTHypergraph t H :=
  fun e he ↦ (h e he).le

end HypergraphDefs

section StaticDataStructure

/-- A non-adaptive static cell-probe data structure over a field `F` with `n` inputs, `m` queries,
`s` memory cells, and at most `t` probes per query.
Both the preprocessing algorithm `preprocess` and the query answer functions `answer` are
computationally unbounded. -/
@[ext]
structure NonAdaptiveStaticDS (F : Type*) (n m s t : ℕ) where
  /-- Preprocessing algorithm mapping an input `x ∈ F^n` to `s` memory cells in `F^s`. -/
  preprocess : (Fin n → F) → (Fin s → F)
  /-- Non-adaptive set of memory cells probed when answering query `i ∈ [m]`. -/
  probes : Fin m → Finset (Fin s)
  /-- Each query probes at most `t` memory cells. -/
  card_probes_le : ∀ i : Fin m, (probes i).card ≤ t
  /-- Query algorithm computing the answer to query `i` solely from the probed memory cells. -/
  answer : (i : Fin m) → (probes i → F) → F

namespace NonAdaptiveStaticDS

variable {F : Type*} {n m s t : ℕ}

/-- Output of the data structure `D` on input `x` and query `i`. -/
def eval (D : NonAdaptiveStaticDS F n m s t) (x : Fin n → F) (i : Fin m) : F :=
  D.answer i (fun c ↦ D.preprocess x c.1)

/-- Evaluating `D` applies `D.answer i` to the restriction of `D.preprocess x` to `D.probes i`. -/
theorem eval_eq (D : NonAdaptiveStaticDS F n m s t) (x : Fin n → F) (i : Fin m) :
    D.eval x i = D.answer i (fun c ↦ D.preprocess x c.1) := by
  rfl

/-- Data structure `D` solves the static data structure problem `f : (Fin n → F) → Fin m → F`
if `D.eval x i = f x i` for all inputs `x` and all queries `i`. -/
def Solves (D : NonAdaptiveStaticDS F n m s t) (f : (Fin n → F) → Fin m → F) : Prop :=
  ∀ x i, D.eval x i = f x i

/-- If `D` solves `f`, then `D.eval x i = f x i` for every input `x` and query `i`. -/
theorem Solves.eval_eq {D : NonAdaptiveStaticDS F n m s t} {f : (Fin n → F) → Fin m → F}
    (h : D.Solves f) (x : Fin n → F) (i : Fin m) :
    D.eval x i = f x i :=
  h x i

/-- The finset of queries whose probed memory cells all lie in `S`. -/
def spannedQueries (D : NonAdaptiveStaticDS F n m s t) (S : Finset (Fin s)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ D.probes i ⊆ S

/-- The number of queries answerable from memory cells in `S`. -/
def spannedQueryCount (D : NonAdaptiveStaticDS F n m s t) (S : Finset (Fin s)) : ℕ :=
  (D.spannedQueries S).card

/-- `D.spannedQueryCount S` is the cardinality of `D.spannedQueries S`. -/
theorem spannedQueryCount_eq_card (D : NonAdaptiveStaticDS F n m s t) (S : Finset (Fin s)) :
    D.spannedQueryCount S = (D.spannedQueries S).card := by
  rfl

/-- A query `i` is in `D.spannedQueries S` iff `D.probes i ⊆ S`. -/
theorem mem_spannedQueries_iff (D : NonAdaptiveStaticDS F n m s t)
    {S : Finset (Fin s)} {i : Fin m} :
    i ∈ D.spannedQueries S ↔ D.probes i ⊆ S := by
  simp only [spannedQueries, Finset.mem_filter, Finset.mem_univ, true_and]

/-- All `m` queries are spanned by the full memory `Finset.univ`. -/
@[simp]
theorem spannedQueryCount_univ (D : NonAdaptiveStaticDS F n m s t) :
    D.spannedQueryCount Finset.univ = m := by
  have huniv : D.spannedQueries Finset.univ = Finset.univ := by
    ext i; simp [mem_spannedQueries_iff]
  rw [spannedQueryCount_eq_card, huniv, Finset.card_univ, Fintype.card_fin]

/-- The `t`-hypergraph associated with a non-adaptive data structure `D`: vertices are the `s`
memory cells `Fin s`, hyperedges are the `m` queries `Fin m`, and the incidence set of query `i`
is `D.probes i`. -/
def toMultiHypergraph (D : NonAdaptiveStaticDS F n m s t) : MultiHypergraph (Fin s) (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc := D.probes
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h

/-- The vertex set of `D.toMultiHypergraph` is `Finset.univ`. -/
@[simp]
theorem toMultiHypergraph_verts (D : NonAdaptiveStaticDS F n m s t) :
    D.toMultiHypergraph.verts = Finset.univ := by
  rfl

/-- The edge set of `D.toMultiHypergraph` is `Finset.univ`. -/
@[simp]
theorem toMultiHypergraph_edges (D : NonAdaptiveStaticDS F n m s t) :
    D.toMultiHypergraph.edges = Finset.univ := by
  rfl

/-- The incidence map of `D.toMultiHypergraph` is `D.probes`. -/
@[simp]
theorem toMultiHypergraph_inc (D : NonAdaptiveStaticDS F n m s t) :
    D.toMultiHypergraph.inc = D.probes := by
  rfl

/-- `D.toMultiHypergraph` is a `t`-hypergraph. -/
theorem isTHypergraph_toMultiHypergraph (D : NonAdaptiveStaticDS F n m s t) :
    IsTHypergraph t D.toMultiHypergraph :=
  fun i _ ↦ D.card_probes_le i

/-- The spanned hyperedges of `D.toMultiHypergraph` coincide with `D.spannedQueries`. -/
theorem spannedHyperedges_toMultiHypergraph (D : NonAdaptiveStaticDS F n m s t)
    (S : Finset (Fin s)) :
    spannedHyperedges D.toMultiHypergraph S = D.spannedQueries S := by
  ext i
  simp [mem_spannedHyperedges_iff, mem_spannedQueries_iff, toMultiHypergraph]

/-- The spanned hyperedge count of `D.toMultiHypergraph` equals `D.spannedQueryCount`. -/
theorem spannedHyperedgeCount_toMultiHypergraph (D : NonAdaptiveStaticDS F n m s t)
    (S : Finset (Fin s)) :
    spannedHyperedgeCount D.toMultiHypergraph S = D.spannedQueryCount S := by
  rw [spannedHyperedgeCount, spannedHyperedges_toMultiHypergraph, spannedQueryCount]

/-- Associated multigraph for a `2`-probe data structure when `0 < s`: a query probing `{u, v}`
becomes edge `s(u, v)`, a query probing `{u}` becomes self-loop `s(u, u)`, and an empty probe set
is padded to a self-loop at cell `0`. -/
noncomputable def toMultigraph (D : NonAdaptiveStaticDS F n m s 2) (hs : 0 < s) :
    Combinatorics.Multigraph (Fin s) (Fin m) where
  ends i :=
    if h2 : (D.probes i).card = 2 then
      let hpair := Finset.card_eq_two.mp h2
      s(hpair.choose, hpair.choose_spec.choose)
    else if h1 : (D.probes i).card = 1 then
      let hsing := Finset.card_eq_one.mp h1
      s(hsing.choose, hsing.choose)
    else
      s(⟨0, hs⟩, ⟨0, hs⟩)

/-- Every edge of `D.toMultigraph hs` spanned by `S` corresponds to a query in
`D.spannedQueries S`. -/
theorem spannedEdges_toMultigraph_subset (D : NonAdaptiveStaticDS F n m s 2) (hs : 0 < s)
    (S : Finset (Fin s)) :
    spannedEdges (D.toMultigraph hs) S ⊆ D.spannedQueries S := by
  intro i hi
  rw [mem_spannedEdges_iff] at hi
  rw [mem_spannedQueries_iff]
  have hle := D.card_probes_le i
  by_cases h2 : (D.probes i).card = 2
  · have hpair := Finset.card_eq_two.mp h2
    have hends : (D.toMultigraph hs).ends i = s(hpair.choose, hpair.choose_spec.choose) := by
      simp [toMultigraph, h2]
    have hset : D.probes i = {hpair.choose, hpair.choose_spec.choose} :=
      hpair.choose_spec.choose_spec.2
    rw [hset]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hi _ (hends ▸ Sym2.mem_mk_left _ _)
    · exact hi _ (hends ▸ Sym2.mem_mk_right _ _)
  · by_cases h1 : (D.probes i).card = 1
    · have hsing := Finset.card_eq_one.mp h1
      have hends : (D.toMultigraph hs).ends i = s(hsing.choose, hsing.choose) := by
        simp [toMultigraph, h1]
      have hset : D.probes i = {hsing.choose} := hsing.choose_spec
      rw [hset]
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      exact hi _ (hends ▸ Sym2.mem_mk_left _ _)
    · have h0 : (D.probes i).card = 0 := by omega
      rw [Finset.card_eq_zero.mp h0]
      exact Finset.empty_subset S

/-- Every vertex subset `S` spans at most `D.spannedQueryCount S` edges in `D.toMultigraph hs`. -/
theorem spannedEdgeCount_toMultigraph_le (D : NonAdaptiveStaticDS F n m s 2) (hs : 0 < s)
    (S : Finset (Fin s)) :
    spannedEdgeCount (D.toMultigraph hs) S ≤ D.spannedQueryCount S :=
  Finset.card_le_card (D.spannedEdges_toMultigraph_subset hs S)

/-- Trivial lookup-table solution (`s = m`, `t = 1`) from Section 1: precompute all `m` query
answers during preprocessing. -/
def lookupTable (f : (Fin n → F) → Fin m → F) : NonAdaptiveStaticDS F n m m 1 where
  preprocess x := f x
  probes i := {i}
  card_probes_le _ := by simp
  answer i cells := cells ⟨i, Finset.mem_singleton_self i⟩

/-- The lookup-table data structure solves `f`. -/
theorem lookupTable_solves (f : (Fin n → F) → Fin m → F) :
    (lookupTable f).Solves f :=
  fun _ _ ↦ rfl

/-- Trivial input-storage solution (`s = n`, `t = n`) from Section 1: store the raw input `x`
and read all `n` cells on every query. -/
def storeInput (f : (Fin n → F) → Fin m → F) : NonAdaptiveStaticDS F n m n n where
  preprocess x := x
  probes _ := Finset.univ
  card_probes_le _ := by simp
  answer i cells := f (fun j ↦ cells ⟨j, Finset.mem_univ j⟩) i

/-- The input-storage data structure solves `f`. -/
theorem storeInput_solves (f : (Fin n → F) → Fin m → F) :
    (storeInput f).Solves f :=
  fun _ _ ↦ rfl

end NonAdaptiveStaticDS

end StaticDataStructure

end Papers.arxiv_2108_05970
