module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2111_02471.SplineModule

import Papers.arxiv_2111_02471.ChineseRemainder
import TauCeti.Combinatorics.Graph.Simple

/-!
# Star-Clique and Edge-Collapse Graph Operations

Formalizes the vertex-star and clique predicates, the star-clique graph operation, and single-class
and full parallel-edge collapse operations with GCD/LCM edge-weight transformations (Section 2 of
Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*,
`arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.finite_edgeSet_of_simple_of_finite`: finiteness of actual edges for a
  finite-vertex simple multigraph.
* `Papers.arxiv_2111_02471.starSubgraph`, `Papers.arxiv_2111_02471.vertexSet_starSubgraph`,
  `Papers.arxiv_2111_02471.edgeSet_starSubgraph`,
  `Papers.arxiv_2111_02471.starSubgraph_isLink_iff`,
  `Papers.arxiv_2111_02471.starSubgraph_le`: the star subgraph at a vertex `v`.
* `Papers.arxiv_2111_02471.IsCliqueOn`, `Papers.arxiv_2111_02471.isCliqueOn_def`,
  `Papers.arxiv_2111_02471.isCliqueOn_iff`, `Papers.arxiv_2111_02471.IsDClique`,
  `Papers.arxiv_2111_02471.isDClique_def`, `Papers.arxiv_2111_02471.isDClique_iff`: clique
  vertex subsets and `d`-clique subgraphs.
* `Papers.arxiv_2111_02471.starClique`, `Papers.arxiv_2111_02471.vertexSet_starClique`,
  `Papers.arxiv_2111_02471.starClique_isLink_inl`,
  `Papers.arxiv_2111_02471.starClique_isLink_inr`, `Papers.arxiv_2111_02471.starClique_adj_iff`,
  `Papers.arxiv_2111_02471.starClique_loopless`,
  `Papers.arxiv_2111_02471.starClique_finite_vertexSet`,
  `Papers.arxiv_2111_02471.starClique_finite_edgeSet`,
  `Papers.arxiv_2111_02471.starClique_neighbors_isCliqueOn`,
  `Papers.arxiv_2111_02471.incidentWeight`,
  `Papers.arxiv_2111_02471.incidentWeight_eq_of_isLink`,
  `Papers.arxiv_2111_02471.incidentWeight_pos`, `Papers.arxiv_2111_02471.starCliqueWeight`,
  `Papers.arxiv_2111_02471.starCliqueWeight_inl`,
  `Papers.arxiv_2111_02471.starCliqueWeight_inr`,
  `Papers.arxiv_2111_02471.starCliqueWeight_inr_of_isLink`,
  `Papers.arxiv_2111_02471.starClique_isPosWeight`: the star-clique operation and its GCD-based
  edge weights.
* `Papers.arxiv_2111_02471.edgeCollapseAt`, `Papers.arxiv_2111_02471.edgeCollapseWeight`,
  `Papers.arxiv_2111_02471.vertexSet_edgeCollapseAt`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_isLink_some`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_isLink_none`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_adj_iff`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_loopless`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_isPosWeight`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_connected`,
  `Papers.arxiv_2111_02471.edgeCollapseAt_finite_edgeSet`: single parallel-class edge collapse
  and LCM weighting.
* `Papers.arxiv_2111_02471.linkEdgeSet`, `Papers.arxiv_2111_02471.collapseMultiEdges`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesWeight`,
  `Papers.arxiv_2111_02471.vertexSet_collapseMultiEdges`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_isLink`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_adj_iff`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_simple`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesWeight_mk`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesWeight_of_infinite`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesWeight_of_simple`,
  `Papers.arxiv_2111_02471.collapseMultiEdgesWeight_congr`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_isPosWeight`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_reachable_iff`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_connected_iff`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_preconnected_iff`,
  `Papers.arxiv_2111_02471.collapseMultiEdges_finite_edgeSet`: full parallel-edge simplification
  with LCM edge weights.

## Source correspondence

Anchored strictly to `journal.tex` (Section 2, lines 207–300):

* Definition 2.1 (`starSubgraph`, `IsCliqueOn`, `IsDClique`).
* Definition 2.2 (`starClique`, `incidentWeight`, `starCliqueWeight`,
  `starClique_neighbors_isCliqueOn`).
* Definition 2.6 (`edgeCollapseAt`, `edgeCollapseWeight`, `linkEdgeSet`, `collapseMultiEdges`,
  `collapseMultiEdgesWeight`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section Utilities

variable {α β : Type*}

/-- A simple multigraph with finitely many actual vertices has finitely many actual edges. -/
theorem finite_edgeSet_of_simple_of_finite (G : Graph α β) [G.Simple] [Finite V(G)] :
    Finite E(G) :=
  Finite.of_equiv G.toSimpleGraph.edgeSet G.edgeEndsEquiv.symm

end Utilities

section StarAndClique

variable {α β : Type*}

/-- The star subgraph of `G` at vertex `v`, consisting of `v`, its neighbors in `G`, and all edges
of `G` incident with `v`. -/
@[expose]
def starSubgraph (G : Graph α β) (v : α) : Graph α β where
  vertexSet := {x ∈ V(G) | x = v ∨ G.Adj v x}
  edgeSet := G.incidenceSet v
  IsLink e x y := G.IsLink e x y ∧ G.Inc e v
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := h.1.left_eq_or_eq h'.1
  edge_mem_iff_exists_isLink _ := by
    refine ⟨fun he ↦ ?_, fun ⟨_, _, h⟩ ↦ h.2⟩
    obtain ⟨w, hw⟩ := he
    exact ⟨v, w, hw, hw.inc_left⟩
  left_mem_of_isLink _ _ _ h := by
    refine ⟨h.1.left_mem, ?_⟩
    rcases h.2.eq_or_eq_of_isLink h.1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr h.1.symm.adj

@[simp]
theorem vertexSet_starSubgraph (G : Graph α β) (v : α) :
    V(starSubgraph G v) = {x ∈ V(G) | x = v ∨ G.Adj v x} := rfl

@[simp]
theorem edgeSet_starSubgraph (G : Graph α β) (v : α) :
    E(starSubgraph G v) = G.incidenceSet v := rfl

@[simp]
theorem starSubgraph_isLink_iff (G : Graph α β) (v : α) (e : β) (x y : α) :
    (starSubgraph G v).IsLink e x y ↔ G.IsLink e x y ∧ G.Inc e v := Iff.rfl

/-- The star of a vertex `v` in `G` is a subgraph of `G`. -/
theorem starSubgraph_le (G : Graph α β) (v : α) : starSubgraph G v ≤ G where
  vertexSet_mono _ hx := hx.1
  isLink_mono _ _ _ h := h.1

/-- Predicate stating that `S` is a subset of `V(G)` whose distinct vertices are pairwise
adjacent in `G`. -/
@[expose]
def IsCliqueOn (G : Graph α β) (S : Set α) : Prop :=
  S ⊆ V(G) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- Definitional expansion of `IsCliqueOn`. -/
theorem isCliqueOn_def (G : Graph α β) (S : Set α) :
    IsCliqueOn G S = (S ⊆ V(G) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) := rfl

@[simp, grind =]
theorem isCliqueOn_iff (G : Graph α β) (S : Set α) :
    IsCliqueOn G S ↔ S ⊆ V(G) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := Iff.rfl

/-- Predicate stating that `H` is a `d`-clique subgraph of `G`, i.e., a subgraph of `G` on `d`
actual vertices in which every pair of distinct actual vertices is adjacent. -/
@[expose]
def IsDClique (G H : Graph α β) (d : ℕ) : Prop :=
  H ≤ G ∧ V(H).Finite ∧ V(H).ncard = d ∧ IsCliqueOn H V(H)

/-- Definitional expansion of `IsDClique`. -/
theorem isDClique_def (G H : Graph α β) (d : ℕ) :
    IsDClique G H d = (H ≤ G ∧ V(H).Finite ∧ V(H).ncard = d ∧ IsCliqueOn H V(H)) := rfl

@[simp, grind =]
theorem isDClique_iff (G H : Graph α β) (d : ℕ) :
    IsDClique G H d ↔ H ≤ G ∧ V(H).Finite ∧ V(H).ncard = d ∧ IsCliqueOn H V(H) := Iff.rfl

end StarAndClique

section StarClique

variable {α β : Type*}

/-- The star-clique operation on `G` at vertex `v`: deletes `v` and its incident edges, and
joins every pair of distinct neighbors of `v` by a new `Sum.inr s(x, y)` edge. -/
@[expose]
def starClique (G : Graph α β) (v : α) : Graph α (β ⊕ Sym2 α) where
  vertexSet := V(G) \ {v}
  IsLink e x y := match e with
    | Sum.inl e₀ => G.IsLink e₀ x y ∧ x ≠ v ∧ y ≠ v
    | Sum.inr p => x ≠ y ∧ p = s(x, y) ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ v ∧ y ≠ v
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | inl _ => exact ⟨h.1.symm, h.2.2, h.2.1⟩
    | inr _ =>
      obtain ⟨hxy, rfl, hx, hy, hxv, hyv⟩ := h
      exact ⟨hxy.symm, Sym2.eq_swap, hy, hx, hyv, hxv⟩⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
    cases e with
    | inl _ => exact h.1.left_eq_or_eq h'.1
    | inr _ =>
      obtain ⟨_, rfl, _⟩ := h
      obtain ⟨_, hp, _⟩ := h'
      exact (Sym2.eq_iff.mp hp).elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1)
  left_mem_of_isLink e _ _ h := by
    cases e with
    | inl _ => exact ⟨h.1.left_mem, h.2.1⟩
    | inr _ => exact ⟨h.2.2.1.right_mem, h.2.2.2.2.1⟩

@[simp]
theorem vertexSet_starClique (G : Graph α β) (v : α) : V(starClique G v) = V(G) \ {v} := rfl

@[simp]
theorem starClique_isLink_inl (G : Graph α β) (v : α) (e₀ : β) (x y : α) :
    (starClique G v).IsLink (Sum.inl e₀) x y ↔ G.IsLink e₀ x y ∧ x ≠ v ∧ y ≠ v := Iff.rfl

@[simp]
theorem starClique_isLink_inr (G : Graph α β) (v : α) (p : Sym2 α) (x y : α) :
    (starClique G v).IsLink (Sum.inr p) x y ↔
      x ≠ y ∧ p = s(x, y) ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ v ∧ y ≠ v := Iff.rfl

/-- Characterization of adjacency in `starClique G v`. -/
theorem starClique_adj_iff (G : Graph α β) (v x y : α) :
    (starClique G v).Adj x y ↔
      (G.Adj x y ∧ x ≠ v ∧ y ≠ v) ∨ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ v ∧ y ≠ v) := by
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | inl _ => rw [starClique_isLink_inl] at he; exact Or.inl ⟨he.1.adj, he.2⟩
    | inr _ => rw [starClique_isLink_inr] at he; exact Or.inr ⟨he.1, he.2.2⟩
  · rintro (⟨⟨e₀, he₀⟩, hx, hy⟩ | ⟨hxy, hx, hy, hxv, hyv⟩)
    · exact ⟨Sum.inl e₀, (starClique_isLink_inl G v e₀ x y).mpr ⟨he₀, hx, hy⟩⟩
    · exact ⟨Sum.inr s(x, y),
        (starClique_isLink_inr G v s(x, y) x y).mpr ⟨hxy, rfl, hx, hy, hxv, hyv⟩⟩

/-- The star-clique operation preserves looplessness. -/
theorem starClique_loopless (G : Graph α β) [G.Loopless] (v : α) :
    (starClique G v).Loopless where
  not_isLoopAt e x h := by
    cases e with
    | inl e₀ => exact G.not_isLoopAt e₀ x h.1
    | inr _ => exact h.1 rfl

/-- The star-clique graph has finitely many actual vertices when `G` does. -/
theorem starClique_finite_vertexSet (G : Graph α β) [Finite V(G)] (v : α) :
    Finite V(starClique G v) := by
  rw [vertexSet_starClique]
  exact Set.Finite.to_subtype (Set.finite_coe_iff.mp ‹Finite V(G)›).sdiff

/-- The star-clique graph has finitely many actual edges when `G` has finitely many actual vertices
and edges. -/
theorem starClique_finite_edgeSet (G : Graph α β) [Finite V(G)] [Finite E(G)] (v : α) :
    Finite E(starClique G v) := by
  have hE : E(G).Finite := Set.finite_coe_iff.mp ‹Finite E(G)›
  let f : Sym2 V(G) → Sym2 α := Sym2.map Subtype.val
  have hsub : E(starClique G v) ⊆ (Sum.inl '' E(G)) ∪ (Sum.inr '' Set.range f) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := (starClique G v).exists_isLink_of_mem_edgeSet he
    cases e with
    | inl e₀ => exact Or.inl ⟨e₀, hxy.1.edge_mem, rfl⟩
    | inr _ =>
      obtain ⟨_, rfl, hx, hy, _, _⟩ := hxy
      exact Or.inr ⟨s(x, y), ⟨s(⟨x, hx.right_mem⟩, ⟨y, hy.right_mem⟩), by simp [f]⟩, rfl⟩
  exact Set.Finite.to_subtype
    (((hE.image Sum.inl).union ((Set.finite_range f).image Sum.inr)).subset hsub)

/-- The star-clique graph of a finite simple graph has finitely many actual edges. -/
theorem starClique_finite_edgeSet_of_simple (G : Graph α β) [G.Simple] [Finite V(G)] (v : α) :
    Finite E(starClique G v) := by
  have hE : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  exact starClique_finite_edgeSet G v

/-- On a loopless graph `G`, the neighbors of `v` form a clique in `starClique G v`. -/
theorem starClique_neighbors_isCliqueOn (G : Graph α β) [G.Loopless] (v : α) :
    IsCliqueOn (starClique G v) {x | G.Adj v x} := by
  refine ⟨fun x hx ↦ ⟨hx.right_mem, ?_⟩, fun x hx y hy hxy ↦ ?_⟩
  · intro hxv
    exact G.not_adj_self v (hxv ▸ hx)
  · have hxv : x ≠ v := fun h ↦ G.not_adj_self v (h ▸ hx)
    have hyv : y ≠ v := fun h ↦ G.not_adj_self v (h ▸ hy)
    exact (starClique_adj_iff G v x y).mpr (Or.inr ⟨hxy, hx, hy, hxv, hyv⟩)

/-- Weight of an edge incident between `v` and `x` in `G` under `A`, returning `0` if `v` and `x`
are not adjacent. When `G` is simple, there is at most one such edge so this is uniquely
determined. -/
noncomputable def incidentWeight (G : Graph α β) (A : β → ℕ) (v x : α) : ℕ := by
  classical
  exact if h : ∃ e, G.IsLink e v x then A h.choose else 0

/-- On a simple graph, `incidentWeight G A v x` equals `A e` whenever `G.IsLink e v x`. -/
theorem incidentWeight_eq_of_isLink {G : Graph α β} [G.Simple] (A : β → ℕ) {v x : α} {e : β}
    (h : G.IsLink e v x) :
    incidentWeight G A v x = A e := by
  classical
  change (if h' : ∃ e', G.IsLink e' v x then A h'.choose else 0) = A e
  split_ifs with hex
  · exact congrArg A (hex.choose_spec.eq h)
  · exact absurd ⟨e, h⟩ hex

/-- On a positively weighted graph, `incidentWeight G A v x` is strictly positive whenever `v` and
`x` are adjacent. -/
theorem incidentWeight_pos {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A) {v x : α}
    (h : G.Adj v x) :
    0 < incidentWeight G A v x := by
  classical
  change 0 < if h' : ∃ e, G.IsLink e v x then A h'.choose else 0
  split_ifs with hex
  · exact hA.pos hex.choose_spec.edge_mem
  · exact absurd h hex

/-- `incidentWeight G A v x` returns `0` when `v` and `x` are not adjacent in `G`. -/
theorem incidentWeight_eq_zero_of_not_adj {G : Graph α β} (A : β → ℕ) {v x : α}
    (h : ¬ G.Adj v x) :
    incidentWeight G A v x = 0 := by
  classical
  change (if h' : ∃ e, G.IsLink e v x then A h'.choose else 0) = 0
  split_ifs with hex
  · exact absurd hex h
  · rfl

/-- Edge weights on `starClique G v`: original edges keep their weight under `A`, while each new
clique edge `Sum.inr s(x, y)` is weighted by
`Nat.gcd (incidentWeight G A v x) (incidentWeight G A v y)`. -/
noncomputable def starCliqueWeight (G : Graph α β) (A : β → ℕ) (v : α) : (β ⊕ Sym2 α) → ℕ
  | Sum.inl e => A e
  | Sum.inr p =>
    Sym2.lift ⟨fun x y ↦ Nat.gcd (incidentWeight G A v x) (incidentWeight G A v y),
      fun _ _ ↦ Nat.gcd_comm _ _⟩ p

@[simp]
theorem starCliqueWeight_inl (G : Graph α β) (A : β → ℕ) (v : α) (e : β) :
    starCliqueWeight G A v (Sum.inl e) = A e := by
  rw [starCliqueWeight]

@[simp]
theorem starCliqueWeight_inr (G : Graph α β) (A : β → ℕ) (v x y : α) :
    starCliqueWeight G A v (Sum.inr s(x, y)) =
      Nat.gcd (incidentWeight G A v x) (incidentWeight G A v y) := by
  rw [starCliqueWeight, Sym2.lift_mk]

/-- On a simple graph, the weight assigned by `starCliqueWeight G A v` to `Sum.inr s(x, y)` is
`Nat.gcd (A e₁) (A e₂)` whenever `e₁` joins `v` to `x` and `e₂` joins `v` to `y`. -/
theorem starCliqueWeight_inr_of_isLink {G : Graph α β} [G.Simple] (A : β → ℕ) {v x y : α}
    {e₁ e₂ : β} (h₁ : G.IsLink e₁ v x) (h₂ : G.IsLink e₂ v y) :
    starCliqueWeight G A v (Sum.inr s(x, y)) = Nat.gcd (A e₁) (A e₂) := by
  rw [starCliqueWeight_inr, incidentWeight_eq_of_isLink A h₁, incidentWeight_eq_of_isLink A h₂]

/-- The star-clique weight function preserves strict positivity of edge weights. -/
theorem starClique_isPosWeight {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A) (v : α) :
    IsPosWeight (starClique G v) (starCliqueWeight G A v) := by
  intro e he
  obtain ⟨x, y, hxy⟩ := (starClique G v).exists_isLink_of_mem_edgeSet he
  cases e with
  | inl _ =>
    rw [starCliqueWeight_inl]
    exact hA.pos hxy.1.edge_mem
  | inr _ =>
    obtain ⟨_, rfl, hx, _, _, _⟩ := hxy
    rw [starCliqueWeight_inr]
    exact Nat.gcd_pos_of_pos_left _ (incidentWeight_pos hA hx)

end StarClique

section EdgeCollapse

variable {α β : Type*}

/-- Collapses a nonempty finite set `F` of parallel edges between `u` and `w` in `G` into a single
new edge `none`, retaining all other edges as `some e₀`. -/
@[expose]
def edgeCollapseAt (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) : Graph α (Option β) where
  vertexSet := V(G)
  IsLink e x y := match e with
    | some e₀ => G.IsLink e₀ x y ∧ e₀ ∉ F
    | none => (x = u ∧ y = w) ∨ (x = w ∧ y = u)
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    cases e with
    | some _ => exact ⟨h.1.symm, h.2⟩
    | none => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := by
    cases e with
    | some _ => exact h.1.left_eq_or_eq h'.1
    | none =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink e _ _ h := by
    cases e with
    | some _ => exact h.1.left_mem
    | none =>
      obtain ⟨e₀, he₀⟩ := hF
      have h0 := hlink e₀ he₀
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h0.left_mem
      · exact h0.right_mem

@[simp]
theorem vertexSet_edgeCollapseAt (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) : V(edgeCollapseAt G u w F hF hlink) = V(G) := rfl

@[simp]
theorem edgeCollapseAt_isLink_some (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) (e₀ : β) (x y : α) :
    (edgeCollapseAt G u w F hF hlink).IsLink (some e₀) x y ↔ G.IsLink e₀ x y ∧ e₀ ∉ F := Iff.rfl

@[simp]
theorem edgeCollapseAt_isLink_none (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) (x y : α) :
    (edgeCollapseAt G u w F hF hlink).IsLink none x y ↔
      (x = u ∧ y = w) ∨ (x = w ∧ y = u) := Iff.rfl

/-- Edge weights for `edgeCollapseAt`: retained edges keep their weights under `A`, while the
collapsed edge `none` receives `F.lcm A`. -/
@[expose]
def edgeCollapseWeight (A : β → ℕ) (F : Finset β) : Option β → ℕ
  | some e => A e
  | none => F.lcm A

@[simp]
theorem edgeCollapseWeight_some (A : β → ℕ) (F : Finset β) (e : β) :
    edgeCollapseWeight A F (some e) = A e := rfl

@[simp]
theorem edgeCollapseWeight_none (A : β → ℕ) (F : Finset β) :
    edgeCollapseWeight A F none = F.lcm A := rfl

/-- Collapsing a parallel edge class preserves vertex adjacency. -/
theorem edgeCollapseAt_adj_iff (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) (x y : α) :
    (edgeCollapseAt G u w F hF hlink).Adj x y ↔ G.Adj x y := by
  classical
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | some _ => exact he.1.adj
    | none =>
      obtain ⟨e₀, he₀⟩ := hF
      have h0 := hlink e₀ he₀
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0.adj
      · exact h0.symm.adj
  · rintro ⟨e₀, he₀⟩
    by_cases hmem : e₀ ∈ F
    · refine ⟨none, (edgeCollapseAt_isLink_none G u w F hF hlink x y).mpr ?_⟩
      exact ((hlink e₀ hmem).eq_and_eq_or_eq_and_eq he₀).imp
        (fun h ↦ ⟨h.1.symm, h.2.symm⟩) (fun h ↦ ⟨h.2.symm, h.1.symm⟩)
    · exact ⟨some e₀, (edgeCollapseAt_isLink_some G u w F hF hlink e₀ x y).mpr ⟨he₀, hmem⟩⟩

/-- Collapsing a parallel edge class preserves looplessness. -/
theorem edgeCollapseAt_loopless (G : Graph α β) [G.Loopless] (u w : α) (F : Finset β)
    (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    (edgeCollapseAt G u w F hF hlink).Loopless where
  not_isLoopAt e x h := by
    cases e with
    | some e₀ => exact G.not_isLoopAt e₀ x h.1
    | none =>
      obtain ⟨e₀, he₀⟩ := hF
      have hne : u ≠ w := (hlink e₀ he₀).ne
      rcases h with ⟨rfl, hxw⟩ | ⟨rfl, hxu⟩
      · exact hne hxw
      · exact hne hxu.symm

/-- Collapsing a parallel edge class preserves strict positivity of edge weights. -/
theorem edgeCollapseAt_isPosWeight {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A)
    (u w : α) (F : Finset β) (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    IsPosWeight (edgeCollapseAt G u w F hF hlink) (edgeCollapseWeight A F) := by
  intro e he
  obtain ⟨_, _, hxy⟩ := (edgeCollapseAt G u w F hF hlink).exists_isLink_of_mem_edgeSet he
  cases e with
  | some _ =>
    rw [edgeCollapseWeight_some]
    exact hA.pos hxy.1.edge_mem
  | none =>
    rw [edgeCollapseWeight_none]
    exact finsetLcm_pos fun e₀ he₀ ↦ hA.pos (hlink e₀ he₀).edge_mem

/-- Reachability is preserved by single parallel-class edge collapse. -/
theorem edgeCollapseAt_reachable_iff (G : Graph α β) (u w : α) (F : Finset β) (hF : F.Nonempty)
    (hlink : ∀ e ∈ F, G.IsLink e u w) (x y : α) :
    (edgeCollapseAt G u w F hF hlink).Reachable x y ↔ G.Reachable x y := by
  let G' := edgeCollapseAt G u w F hF hlink
  have hsimp : G'.toSimpleGraph = G.toSimpleGraph := by
    ext a b
    change (a ≠ b ∧ G'.Adj ↑a ↑b) ↔ (a ≠ b ∧ G.Adj ↑a ↑b)
    simp [G', edgeCollapseAt_adj_iff]
  constructor
  · intro h
    have h' : G'.toSimpleGraph.Reachable ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩ :=
      h.toSimpleGraph_reachable
    rw [hsimp] at h'
    exact toSimpleGraph_reachable_iff.mp h'
  · intro h
    have h' : G.toSimpleGraph.Reachable ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩ :=
      h.toSimpleGraph_reachable
    rw [← hsimp] at h'
    exact toSimpleGraph_reachable_iff.mp h'

/-- Connectedness is preserved by single parallel-class edge collapse. -/
theorem edgeCollapseAt_connected_iff (G : Graph α β) (u w : α) (F : Finset β)
    (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    (edgeCollapseAt G u w F hF hlink).Connected ↔ G.Connected := by
  simp only [connected_iff_forall_reachable, vertexSet_edgeCollapseAt,
    edgeCollapseAt_reachable_iff]

/-- Connectedness is preserved by single parallel-class edge collapse. -/
theorem edgeCollapseAt_connected {G : Graph α β} (hG : G.Connected) (u w : α) (F : Finset β)
    (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    (edgeCollapseAt G u w F hF hlink).Connected :=
  (edgeCollapseAt_connected_iff G u w F hF hlink).mpr hG

/-- Single parallel-class edge collapse preserves finiteness of the edge set. -/
theorem edgeCollapseAt_finite_edgeSet (G : Graph α β) [Finite E(G)] (u w : α) (F : Finset β)
    (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e u w) :
    Finite E(edgeCollapseAt G u w F hF hlink) := by
  have hE : E(G).Finite := Set.finite_coe_iff.mp ‹Finite E(G)›
  have hsub : E(edgeCollapseAt G u w F hF hlink) ⊆ insert none (some '' E(G)) := by
    intro e he
    obtain ⟨_, _, hxy⟩ := (edgeCollapseAt G u w F hF hlink).exists_isLink_of_mem_edgeSet he
    cases e with
    | some e₀ => exact Or.inr ⟨e₀, hxy.1.edge_mem, rfl⟩
    | none => exact Or.inl rfl
  exact Set.Finite.to_subtype (((hE.image some).insert none).subset hsub)

/-- The set of edges of `G` whose ends are `x` and `y`. -/
@[expose]
def linkEdgeSet (G : Graph α β) (x y : α) : Set β :=
  {e | G.IsLink e x y}

/-- Definitional expansion of `linkEdgeSet`. -/
theorem linkEdgeSet_def (G : Graph α β) (x y : α) :
    linkEdgeSet G x y = {e | G.IsLink e x y} :=
  rfl

@[simp, grind =]
theorem mem_linkEdgeSet_iff (G : Graph α β) (x y : α) (e : β) :
    e ∈ linkEdgeSet G x y ↔ G.IsLink e x y :=
  Iff.rfl

/-- Symmetry of `linkEdgeSet` in its endpoint vertices. -/
theorem linkEdgeSet_symm (G : Graph α β) (x y : α) :
    linkEdgeSet G x y = linkEdgeSet G y x := by
  ext e
  exact G.isLink_comm

/-- Every edge linking `x` and `y` belongs to `E(G)`. -/
theorem linkEdgeSet_subset_edgeSet (G : Graph α β) (x y : α) :
    linkEdgeSet G x y ⊆ E(G) :=
  fun _ h ↦ h.edge_mem

/-- Each link edge set `linkEdgeSet G x y` is finite when `G` has finitely many actual edges. -/
theorem finite_linkEdgeSet (G : Graph α β) [Finite E(G)] (x y : α) :
    (linkEdgeSet G x y).Finite :=
  (Set.finite_coe_iff.mp ‹Finite E(G)›).subset (linkEdgeSet_subset_edgeSet G x y)

private noncomputable def linkLcmWeight (G : Graph α β) (A : β → ℕ) (x y : α) : ℕ := by
  classical
  exact if h : (linkEdgeSet G x y).Finite then h.toFinset.lcm A else 1

private theorem linkLcmWeight_symm (G : Graph α β) (A : β → ℕ) (x y : α) :
    linkLcmWeight G A x y = linkLcmWeight G A y x := by
  classical
  simp only [linkLcmWeight]
  have hsymm : linkEdgeSet G x y = linkEdgeSet G y x := linkEdgeSet_symm G x y
  by_cases hx : (linkEdgeSet G x y).Finite
  · have hy : (linkEdgeSet G y x).Finite := hsymm ▸ hx
    simp only [hx, hy, ↓reduceDIte]
    congr 1
    ext e
    simp [hsymm]
  · have hy : ¬ (linkEdgeSet G y x).Finite := fun h ↦ hx (hsymm.symm ▸ h)
    simp only [hx, hy, ↓reduceDIte]

/-- Simplifies a multigraph `G` by discarding loops and collapsing each nonempty class of parallel
edges between distinct vertices `x ≠ y` into the single edge `s(x, y)`. -/
@[expose]
def collapseMultiEdges (G : Graph α β) : Graph α (Sym2 α) where
  vertexSet := V(G)
  IsLink e x y := x ≠ y ∧ e = s(x, y) ∧ G.Adj x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.trans Sym2.eq_swap, h.2.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' :=
    (Sym2.eq_iff.mp (h.2.1.symm.trans h'.2.1)).elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1)
  left_mem_of_isLink _ _ _ h := h.2.2.left_mem

/-- Edge weights for `collapseMultiEdges G`: each edge `s(x, y)` receives the LCM of the weights
of all parallel edges linking `x` and `y` in `G` (defaulting to `1` if infinitely many). -/
noncomputable def collapseMultiEdgesWeight (G : Graph α β) (A : β → ℕ) : Sym2 α → ℕ :=
  Sym2.lift ⟨linkLcmWeight G A, linkLcmWeight_symm G A⟩

@[simp]
theorem vertexSet_collapseMultiEdges (G : Graph α β) : V(collapseMultiEdges G) = V(G) := rfl

@[simp]
theorem collapseMultiEdges_isLink (G : Graph α β) (e : Sym2 α) (x y : α) :
    (collapseMultiEdges G).IsLink e x y ↔ x ≠ y ∧ e = s(x, y) ∧ G.Adj x y := Iff.rfl

/-- General adjacency characterization for `collapseMultiEdges G`. -/
theorem collapseMultiEdges_adj_iff_ne (G : Graph α β) (x y : α) :
    (collapseMultiEdges G).Adj x y ↔ x ≠ y ∧ G.Adj x y :=
  ⟨fun ⟨_, hne, _, hadj⟩ ↦ ⟨hne, hadj⟩, fun ⟨hne, hadj⟩ ↦ ⟨s(x, y), hne, rfl, hadj⟩⟩

@[simp]
theorem collapseMultiEdges_adj_iff (G : Graph α β) [G.Loopless] (x y : α) :
    (collapseMultiEdges G).Adj x y ↔ G.Adj x y :=
  (collapseMultiEdges_adj_iff_ne G x y).trans ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- `collapseMultiEdges G` is always a simple graph. -/
theorem collapseMultiEdges_simple (G : Graph α β) : (collapseMultiEdges G).Simple where
  not_isLoopAt _ _ h := h.1 rfl
  eq_of_isLink _ _ _ _ he hf := he.2.1.trans hf.2.1.symm

/-- Evaluation of `collapseMultiEdgesWeight G A` on `s(x, y)` when `linkEdgeSet G x y` is
finite. -/
theorem collapseMultiEdgesWeight_mk (G : Graph α β) (A : β → ℕ) {x y : α}
    (h : (linkEdgeSet G x y).Finite) :
    collapseMultiEdgesWeight G A s(x, y) = h.toFinset.lcm A := by
  classical
  change linkLcmWeight G A x y = h.toFinset.lcm A
  simp only [linkLcmWeight, h, ↓reduceDIte]

/-- Evaluation of `collapseMultiEdgesWeight G A` on `s(x, y)` when `linkEdgeSet G x y` is
infinite. -/
theorem collapseMultiEdgesWeight_of_infinite (G : Graph α β) (A : β → ℕ) {x y : α}
    (h : ¬ (linkEdgeSet G x y).Finite) :
    collapseMultiEdgesWeight G A s(x, y) = 1 := by
  classical
  change linkLcmWeight G A x y = 1
  simp only [linkLcmWeight, h, ↓reduceDIte]

/-- On a simple graph, `collapseMultiEdgesWeight G A s(x, y)` equals `A e` whenever
`G.IsLink e x y`. -/
theorem collapseMultiEdgesWeight_of_simple {G : Graph α β} [G.Simple] (A : β → ℕ) {x y : α}
    {e : β} (h : G.IsLink e x y) :
    collapseMultiEdgesWeight G A s(x, y) = A e := by
  have hset : linkEdgeSet G x y = {e} := Set.ext fun f ↦ ⟨fun hf ↦ hf.eq h, fun hf ↦ hf ▸ h⟩
  have hfin : (linkEdgeSet G x y).Finite := by rw [hset]; exact Set.finite_singleton e
  have hto : hfin.toFinset = {e} := by ext f; simp [hset]
  rw [collapseMultiEdgesWeight_mk G A hfin, hto, Finset.lcm_singleton, normalize_eq]

/-- `collapseMultiEdges G` with `collapseMultiEdgesWeight G A` is positively weighted whenever `A`
is positively weighted on `G`. -/
theorem collapseMultiEdges_isPosWeight {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A) :
    IsPosWeight (collapseMultiEdges G) (collapseMultiEdgesWeight G A) := by
  classical
  intro e he
  obtain ⟨x, y, _, rfl, _⟩ := (collapseMultiEdges G).exists_isLink_of_mem_edgeSet he
  by_cases hfin : (linkEdgeSet G x y).Finite
  · rw [collapseMultiEdgesWeight_mk G A hfin]
    exact finsetLcm_pos fun f hf ↦ hA.pos ((hfin.mem_toFinset.mp hf).edge_mem)
  · change 0 < linkLcmWeight G A x y
    simp [linkLcmWeight, hfin]

private noncomputable def walkOfCollapseMultiEdgesWalk {G : Graph α β} :
    ∀ {x y : α}, (collapseMultiEdges G).Walk x y → G.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons _ he q => by
    classical
    exact Walk.cons he.2.2.choose he.2.2.choose_spec (walkOfCollapseMultiEdgesWalk q)

private theorem collapseMultiEdgesReachable_of_walk {G : Graph α β} :
    ∀ {x y : α}, G.Walk x y → x ∈ V(G) → (collapseMultiEdges G).Reachable x y
  | _, _, .nil, hx => Reachable.refl hx
  | a, _, .cons (y := b) _ hab q, _ => by
    by_cases hEq : a = b
    · rw [hEq]
      exact collapseMultiEdgesReachable_of_walk q hab.right_mem
    · exact ((collapseMultiEdges_isLink G s(a, b) a b).mpr ⟨hEq, rfl, hab.adj⟩).reachable.trans
        (collapseMultiEdgesReachable_of_walk q hab.right_mem)

/-- Reachability in `collapseMultiEdges G` agrees with reachability in `G`. -/
theorem collapseMultiEdges_reachable_iff (G : Graph α β) (x y : α) :
    (collapseMultiEdges G).Reachable x y ↔ G.Reachable x y := by
  constructor
  · intro h
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
    exact (walkOfCollapseMultiEdgesWalk p).reachable hx
  · intro h
    obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
    exact collapseMultiEdgesReachable_of_walk p hx

/-- `collapseMultiEdges G` is connected if and only if `G` is connected. -/
theorem collapseMultiEdges_connected_iff (G : Graph α β) :
    (collapseMultiEdges G).Connected ↔ G.Connected := by
  simp only [connected_iff_forall_reachable, vertexSet_collapseMultiEdges,
    collapseMultiEdges_reachable_iff]

/-- Preconnectedness of `collapseMultiEdges G` is equivalent to preconnectedness of `G`. -/
theorem collapseMultiEdges_preconnected_iff (G : Graph α β) :
    (∀ ⦃x y⦄, x ∈ V(collapseMultiEdges G) → y ∈ V(collapseMultiEdges G) →
      (collapseMultiEdges G).Reachable x y) ↔
      (∀ ⦃x y⦄, x ∈ V(G) → y ∈ V(G) → G.Reachable x y) := by
  simp only [vertexSet_collapseMultiEdges, collapseMultiEdges_reachable_iff]

/-- `collapseMultiEdges G` has finitely many actual edges whenever `G` has finitely many actual
vertices. -/
theorem collapseMultiEdges_finite_edgeSet (G : Graph α β) [Finite V(G)] :
    Finite E(collapseMultiEdges G) := by
  have hs : (collapseMultiEdges G).Simple := collapseMultiEdges_simple G
  have hv : Finite V(collapseMultiEdges G) := by
    rw [vertexSet_collapseMultiEdges]
    infer_instance
  exact finite_edgeSet_of_simple_of_finite (collapseMultiEdges G)

/-- `collapseMultiEdgesWeight` depends only on the weights of actual edges in `E(G)`. -/
theorem collapseMultiEdgesWeight_congr {G : Graph α β} {A₁ A₂ : β → ℕ}
    (hA : ∀ e ∈ E(G), A₁ e = A₂ e) :
    collapseMultiEdgesWeight G A₁ = collapseMultiEdgesWeight G A₂ := by
  classical
  funext p
  induction p using Sym2.ind with
  | _ x y =>
    by_cases hfin : (linkEdgeSet G x y).Finite
    · rw [collapseMultiEdgesWeight_mk G A₁ hfin, collapseMultiEdgesWeight_mk G A₂ hfin]
      exact Finset.lcm_congr rfl fun e he ↦ hA e (hfin.mem_toFinset.mp he).edge_mem
    · change linkLcmWeight G A₁ x y = linkLcmWeight G A₂ x y
      simp [linkLcmWeight, hfin]

end EdgeCollapse

end Papers.arxiv_2111_02471

end
