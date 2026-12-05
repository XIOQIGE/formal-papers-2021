module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.Correspondence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Generalized Tilings with Height Functions: Applications (Section 4)

Section 4 of Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height Functions"*
(`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003):

- **Section 4.1 (`potential1.tex:803-847`)**: Chessboard-oriented square grid
  `dominoGridDigraph`, unit square circuits `dominoSquareCell`, Thurston 2-dual-coloring edge
  consistency, finite domino polyominoes `dominoPolyomino`, `4`-regularity, `UniqueTileEdge`,
  and the `2 × 2` witness `square2x2Polyomino` satisfying `IsKRegular 4`, `UniqueTileEdge`,
  `IsConnected`, `IsFull`, `IsContractible`, and `IsTilable` (with a flip between its two
  tilings).
- **Section 4.2 (`potential1.tex:848-931`)**: Codimension-one zonotopes `rhombusZonotope`,
  directed grid `rhombusGridDigraph`, `(d + 1)`-circuits `rhombusCircuit`, exact `d!` tile
  cardinality per arc, `rhombusTile_unique_common_edge`, and the `d = 2` hexagonal witness
  `hexagonRhombusPolycell` with its two rhombus tilings connected by a flip.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Section 4.1: Chessboard-oriented square grid and domino polyominoes -/

/-- The chessboard-oriented square grid digraph on `ℤ × ℤ` (`potential1.tex:836-844`):
black squares `(i + j) % 2 = 0` are oriented counterclockwise and white squares `(i + j) % 2 ≠ 0`
are oriented clockwise. -/
def dominoGridDigraph : Digraph (ℤ × ℤ) where
  Adj u v :=
    (v.1 = u.1 + 1 ∧ v.2 = u.2 ∧ (u.1 + u.2) % 2 = 0) ∨
    (u.1 = v.1 + 1 ∧ u.2 = v.2 ∧ (v.1 + v.2) % 2 ≠ 0) ∨
    (v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ (u.1 + u.2) % 2 ≠ 0) ∨
    (u.1 = v.1 ∧ u.2 = v.2 + 1 ∧ (v.1 + v.2) % 2 = 0)

/-- Definitional characterization of adjacency in `dominoGridDigraph`. -/
@[simp] lemma dominoGridDigraph_adj (u v : ℤ × ℤ) :
    dominoGridDigraph.Adj u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2 ∧ (u.1 + u.2) % 2 = 0) ∨
      (u.1 = v.1 + 1 ∧ u.2 = v.2 ∧ (v.1 + v.2) % 2 ≠ 0) ∨
      (v.1 = u.1 ∧ v.2 = u.2 + 1 ∧ (u.1 + u.2) % 2 ≠ 0) ∨
      (u.1 = v.1 ∧ u.2 = v.2 + 1 ∧ (v.1 + v.2) % 2 = 0) := by rfl

/-- The chessboard-oriented square grid digraph is oriented (asymmetric). -/
theorem dominoGridDigraph_isOriented : dominoGridDigraph.IsOriented := by
  intro u v huv hvu
  rw [dominoGridDigraph_adj] at huv hvu
  rcases huv with h | h | h | h <;> rcases hvu with k | k | k | k <;> omega

/-- The elementary directed circuit of length `4` bounding the unit square `[i, i+1] × [j, j+1]`,
oriented counterclockwise when `(i + j) % 2 = 0` and clockwise otherwise. -/
def dominoSquareCell (i j : ℤ) : DirectedCircuit dominoGridDigraph where
  verts := if (i + j) % 2 = 0 then [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
    else [(i, j), (i, j + 1), (i + 1, j + 1), (i + 1, j)]
  nonempty := by split_ifs <;> simp
  nodup := by
    by_cases hpar : (i + j) % 2 = 0 <;>
      (simp only [hpar, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
         not_or, Prod.mk.injEq, List.nodup_nil, and_true];
       repeat' constructor) <;> first | trivial | omega
  adj_next := by
    intro ⟨k, hk⟩; by_cases hpar : (i + j) % 2 = 0 <;>
      (simp only [hpar, ↓reduceIte, List.length_cons, List.length_nil] at hk ⊢;
       interval_cases k <;> simp [dominoGridDigraph_adj] <;> omega)

/-- Definitional unfolding of `dominoSquareCell`. -/
lemma dominoSquareCell_verts_def (i j : ℤ) :
    (dominoSquareCell i j).verts =
      if (i + j) % 2 = 0 then [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
      else [(i, j), (i, j + 1), (i + 1, j + 1), (i + 1, j)] := by rfl

/-- Every unit square cell has length `4`. -/
@[simp] theorem dominoSquareCell_length (i j : ℤ) : (dominoSquareCell i j).length = 4 := by
  rw [DirectedCircuit.length_def, dominoSquareCell_verts_def]; split_ifs <;> simp

/-- The cell map `(i, j) ↦ dominoSquareCell i j` is injective. -/
theorem dominoSquareCell_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ dominoSquareCell p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv := congrArg (fun c : DirectedCircuit dominoGridDigraph ↦ c.verts[0]'c.length_pos) h
  have h0 (a b : ℤ) :
      (dominoSquareCell a b).verts[0]'(dominoSquareCell a b).length_pos = (a, b) := by
    simp only [dominoSquareCell_verts_def]; split_ifs <;> rfl
  rwa [h0, h0] at hv

private lemma dominoSquareCell_edges_even {i j : ℤ} (hpar : (i + j) % 2 = 0) :
    (dominoSquareCell i j).edges =
      {((i, j), (i + 1, j)), ((i + 1, j), (i + 1, j + 1)),
       ((i + 1, j + 1), (i, j + 1)), ((i, j + 1), (i, j))} := by
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  ext e; rw [DirectedCircuit.mem_edges_iff]; simp only [mem_insert, mem_singleton]; constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
    interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
       refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
      simp [dominoSquareCell_verts_def, hpar]

private lemma dominoSquareCell_edges_odd {i j : ℤ} (hpar : (i + j) % 2 ≠ 0) :
    (dominoSquareCell i j).edges =
      {((i, j), (i, j + 1)), ((i, j + 1), (i + 1, j + 1)),
       ((i + 1, j + 1), (i + 1, j)), ((i + 1, j), (i, j))} := by
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  ext e; rw [DirectedCircuit.mem_edges_iff]; simp only [mem_insert, mem_singleton]; constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
    interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
  · rintro (rfl | rfl | rfl | rfl) <;>
      [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
       refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
      simp [dominoSquareCell_verts_def, hpar]

/-- Thurston's 2-dual-coloring consistency (horizontal adjacency): squares `(i, j)` and
`(i + 1, j)` share their common vertical edge with the exact same directed orientation. -/
theorem dominoSquareCell_share_right (i j : ℤ) :
    let e := if (i + j) % 2 = 0 then ((i + 1, j), (i + 1, j + 1))
      else ((i + 1, j + 1), (i + 1, j))
    e ∈ (dominoSquareCell i j).edges ∧ e ∈ (dominoSquareCell (i + 1) j).edges := by
  dsimp only; by_cases hpar : (i + j) % 2 = 0
  · simp [hpar, dominoSquareCell_edges_even hpar,
      dominoSquareCell_edges_odd (by omega : (i + 1 + j) % 2 ≠ 0)]
  · simp [hpar, dominoSquareCell_edges_odd hpar,
      dominoSquareCell_edges_even (by omega : (i + 1 + j) % 2 = 0)]

/-- Thurston's 2-dual-coloring consistency (vertical adjacency): squares `(i, j)` and
`(i, j + 1)` share their common horizontal edge with the exact same directed orientation. -/
theorem dominoSquareCell_share_top (i j : ℤ) :
    let e := if (i + j) % 2 = 0 then ((i + 1, j + 1), (i, j + 1))
      else ((i, j + 1), (i + 1, j + 1))
    e ∈ (dominoSquareCell i j).edges ∧ e ∈ (dominoSquareCell i (j + 1)).edges := by
  dsimp only; by_cases hpar : (i + j) % 2 = 0
  · simp [hpar, dominoSquareCell_edges_even hpar,
      dominoSquareCell_edges_odd (by omega : (i + (j + 1)) % 2 ≠ 0)]
  · simp [hpar, dominoSquareCell_edges_odd hpar,
      dominoSquareCell_edges_even (by omega : (i + (j + 1)) % 2 = 0)]

private lemma dominoSquareCell_edge_orient {i j : ℤ} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ (dominoSquareCell i j).edges) :
    (e.1.2 = e.2.2 ∧ (e.1.2 = j ∨ e.1.2 = j + 1) ∧
      ((e.1.1 = i ∧ e.2.1 = i + 1) ∨ (e.1.1 = i + 1 ∧ e.2.1 = i))) ∨
    (e.1.1 = e.2.1 ∧ (e.1.1 = i ∨ e.1.1 = i + 1) ∧
      ((e.1.2 = j ∧ e.2.2 = j + 1) ∨ (e.1.2 = j + 1 ∧ e.2.2 = j))) := by
  by_cases hpar : (i + j) % 2 = 0
  · rw [dominoSquareCell_edges_even hpar] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  · rw [dominoSquareCell_edges_odd hpar] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp

/-- Any two distinct unit squares share at most one directed edge. -/
theorem dominoSquareCell_inter_edges_subsingleton {p q : ℤ × ℤ} (hpq : p ≠ q)
    {e e' : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ (dominoSquareCell p.1 p.2).edges ∩ (dominoSquareCell q.1 q.2).edges)
    (he' : e' ∈ (dominoSquareCell p.1 p.2).edges ∩ (dominoSquareCell q.1 q.2).edges) :
    e' = e := by
  obtain ⟨hep, heq⟩ := mem_inter.mp he; obtain ⟨he'p, he'q⟩ := mem_inter.mp he'
  have hadj := (dominoSquareCell p.1 p.2).adj_of_mem_edges hep
  have hadj' := (dominoSquareCell p.1 p.2).adj_of_mem_edges he'p
  have hp := dominoSquareCell_edge_orient hep; have hq := dominoSquareCell_edge_orient heq
  have hp' := dominoSquareCell_edge_orient he'p; have hq' := dominoSquareCell_edge_orient he'q
  have hpair : e' = e ∨ (e'.1 = e.2 ∧ e'.2 = e.1) := by
    rcases hp with ⟨_, _, hx⟩ | ⟨_, _, hy⟩ <;> rcases hq with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hp' with ⟨_, _, hx''⟩ | ⟨_, _, hy''⟩ <;> rcases hq' with ⟨_, _, _⟩ | ⟨_, _, _⟩
    · have hpq1 : p.1 = q.1 := by omega
      have hpq2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hpq1 h)
      rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hx'' with ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | (left; ext <;> omega) | (right; constructor <;> ext <;> omega)
    all_goals try (exfalso; first | omega | exact hpq (Prod.ext (by omega) (by omega)))
    have hpq2 : p.2 = q.2 := by omega
    have hpq1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hpq2)
    rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy'' with ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | (left; ext <;> omega) | (right; constructor <;> ext <;> omega)
  rcases hpair with rfl | ⟨h1, h2⟩
  · rfl
  · exfalso; rw [h1, h2] at hadj'; exact dominoGridDigraph_isOriented hadj hadj'

/-- The domino polyomino induced by a finite set `S : Finset (ℤ × ℤ)` of unit squares, with
natural boundary consisting of edges belonging to exactly one square cell
(`potential1.tex:317-319, 831-847`). -/
def dominoPolyomino (S : Finset (ℤ × ℤ)) : Polycell dominoGridDigraph :=
  let C := S.image (fun p ↦ dominoSquareCell p.1 p.2)
  { cells := C
    boundary := (C.biUnion DirectedCircuit.edges).filter
      fun e ↦ (C.filter fun c ↦ e ∈ c.edges).card = 1
    boundary_sub := Finset.filter_subset _ (C.biUnion DirectedCircuit.edges) }

/-- Definitional unfolding of `dominoPolyomino.cells`. -/
@[simp] lemma dominoPolyomino_cells (S : Finset (ℤ × ℤ)) :
    (dominoPolyomino S).cells = S.image (fun p ↦ dominoSquareCell p.1 p.2) := by rfl

/-- Definitional unfolding of `dominoPolyomino.boundary`. -/
lemma dominoPolyomino_boundary_def (S : Finset (ℤ × ℤ)) :
    (dominoPolyomino S).boundary =
      (dominoPolyomino S).edges.filter fun e ↦ ((dominoPolyomino S).tile e).card = 1 := by
  simp only [Polycell.edges_def, Polycell.tile_def]; rfl

/-- Every domino polyomino is `4`-regular. -/
theorem dominoPolyomino_isKRegular (S : Finset (ℤ × ℤ)) : (dominoPolyomino S).IsKRegular 4 := by
  rw [Polycell.isKRegular_def]; intro c hc
  rw [dominoPolyomino_cells, mem_image] at hc; obtain ⟨p, _, rfl⟩ := hc
  exact dominoSquareCell_length p.1 p.2

/-- Every domino polyomino satisfies `UniqueTileEdge`: each interior edge belongs to at least two
distinct unit squares, which share at most that edge. -/
theorem dominoPolyomino_uniqueTileEdge (S : Finset (ℤ × ℤ)) :
    (dominoPolyomino S).UniqueTileEdge := by
  rw [Polycell.uniqueTileEdge_def]; intro e he e' he' hcommon
  obtain ⟨he_edges, he_nb⟩ := ((dominoPolyomino S).mem_interiorEdges_iff).mp he
  have hne1 : ((dominoPolyomino S).tile e).card ≠ 1 := fun hc ↦
    he_nb (by rw [dominoPolyomino_boundary_def]; exact mem_filter.mpr ⟨he_edges, hc⟩)
  have hpos := Finset.card_pos.mpr ((dominoPolyomino S).tile_nonempty_of_mem_edges he_edges)
  have hge2 : 1 < ((dominoPolyomino S).tile e).card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hge2
  have he'1 := hcommon c₁ hc₁; have he'2 := hcommon c₂ hc₂
  obtain ⟨hc₁_cells, he₁⟩ := ((dominoPolyomino S).mem_tile_iff).mp hc₁
  obtain ⟨hc₂_cells, he₂⟩ := ((dominoPolyomino S).mem_tile_iff).mp hc₂
  rw [dominoPolyomino_cells, mem_image] at hc₁_cells hc₂_cells
  obtain ⟨p, _, rfl⟩ := hc₁_cells; obtain ⟨q, _, rfl⟩ := hc₂_cells
  exact dominoSquareCell_inter_edges_subsingleton (fun h ↦ hcne (by rw [h]))
    (mem_inter.mpr ⟨he₁, he₂⟩) (mem_inter.mpr ⟨he'1, he'2⟩)

private lemma polycell_edge_reachable {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.edges) :
    P.undirectedGraph.Reachable ⟨a, P.fst_mem_vertices_of_mem_edges hab⟩
      ⟨b, P.snd_mem_vertices_of_mem_edges hab⟩ :=
  SimpleGraph.Adj.reachable ((P.undirectedGraph_adj _ _).mpr
    ⟨(P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)
private lemma polycell_boundary_reachable {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.boundary) :
    P.boundaryGraph.Reachable
      ⟨a, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inl rfl⟩⟩
      ⟨b, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inr rfl⟩⟩ :=
  SimpleGraph.Adj.reachable ((P.boundaryGraph_adj _ _).mpr
    ⟨(P.boundaryDigraph_isOriented hD).isLoopless.ne_of_adj ((P.boundaryDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)
private lemma card_inter_eq_one_of {α : Type*} [DecidableEq α] {A B : Finset α} (x : α)
    (hA : x ∈ A) (hB : x ∈ B) (huniq : ∀ y ∈ A, y ∈ B → y = x) : (A ∩ B).card = 1 := by
  have : A ∩ B = {x} := by
    ext y; simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨ha, hb⟩ ↦ huniq y ha hb, fun hy ↦ hy ▸ ⟨hA, hB⟩⟩
  rw [this, card_singleton]
private lemma tilingEdges_symm_val {V : Type*} [DecidableEq V] {D : Digraph V}
    (P : Polycell D) (hu : P.UniqueTileEdge) (S : P.ValidEdgeSet) :
    ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges = S.1 := by
  have h := congrArg Subtype.val ((P.tilingEquivValidEdgeSet hu).apply_symm_apply S)
  rwa [Polycell.tilingEquivValidEdgeSet_apply_val] at h

private lemma polycell_flip_star_eq {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {k : ℕ} (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) (x : P.vertices)
    (hxb : x.1 ∉ P.boundaryVertices)
    (hQ₁ : ∀ e ∈ P.edges, e ∈ Q₁.tilingEdges ↔ e.1 = x.1)
    (hQ₂ : ∀ e ∈ P.edges, e ∈ Q₂.tilingEdges ↔ e.2 = x.1) :
    ∃ hx : P.IsFlippableVertex hconn ν k Q₁ x,
      P.flipTiling hD hk hC hu hconn ν Q₁ x hx = Q₂ := by
  have hmax : P.IsLocalMaxVertex hconn ν k Q₁ x :=
    (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q₁ x).mpr
      ⟨fun y hy ↦ P.tilingFlow_of_mem_tilingEdges k Q₁ ((hQ₁ _ hy).mpr rfl),
       fun w hw ↦ P.tilingFlow_of_not_mem_tilingEdges k Q₁ hw fun hm ↦
         (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj w x).mpr hw)
           (Subtype.ext ((hQ₁ _ hw).mp hm))⟩
  have hflip : P.IsFlippableVertex hconn ν k Q₁ x :=
    (P.isFlippableVertex_def _ _ _ _ _).mpr ⟨hxb, hmax⟩
  refine ⟨hflip, P.tilingFlow_injective hD hk hC hu ?_⟩
  funext u v; by_cases huv : (u, v) ∈ P.edges
  · let u' : P.vertices := ⟨u, P.fst_mem_vertices_of_mem_edges huv⟩
    let v' : P.vertices := ⟨v, P.snd_mem_vertices_of_mem_edges huv⟩
    change P.tilingFlow k _ u'.1 v'.1 = P.tilingFlow k Q₂ u'.1 v'.1
    rw [P.tilingFlow_flipTiling hD hk hC hu hconn ν Q₁ x hflip huv]
    by_cases hux : u' = x
    · have hu1 : u = x.1 := congrArg Subtype.val hux
      simp only [hux, ↓reduceIte]; rw [← hu1]
      have hnh : (u, v) ∉ Q₂.tilingEdges := fun hm ↦
        (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj u' v').mpr huv)
          (Subtype.ext (hu1.trans ((hQ₂ _ huv).mp hm).symm))
      exact (P.tilingFlow_of_not_mem_tilingEdges k Q₂ (e := (u, v)) huv hnh).symm
    · by_cases hvx : v' = x
      · have hv1 : v = x.1 := congrArg Subtype.val hvx
        simp only [hux, hvx, ↓reduceIte]; rw [← hv1]
        exact (P.tilingFlow_of_mem_tilingEdges k Q₂ (e := (u, v)) ((hQ₂ _ huv).mpr hv1)).symm
      · simp only [hux, hvx, ↓reduceIte]
        exact (P.tilingFlow_of_not_mem_tilingEdges k Q₁ (e := (u, v)) huv
          (mt (hQ₁ _ huv).mp fun h ↦ hux (Subtype.ext h))).trans
          (P.tilingFlow_of_not_mem_tilingEdges k Q₂ (e := (u, v)) huv
          (mt (hQ₂ _ huv).mp fun h ↦ hvx (Subtype.ext h))).symm
  · exact (P.tilingFlow_of_not_mem_edges k _ huv).trans
      (P.tilingFlow_of_not_mem_edges k _ huv).symm

/-! ### Non-vacuity witness: the `2 × 2` domino square -/

/-- The `2 × 2` square polyomino on `{ (0,0), (1,0), (0,1), (1,1) }`. -/
def square2x2Polyomino : Polycell dominoGridDigraph :=
  dominoPolyomino {(0, 0), (1, 0), (0, 1), (1, 1)}

/-- Definitional unfolding of `square2x2Polyomino`. -/
lemma square2x2Polyomino_def :
    square2x2Polyomino = dominoPolyomino {(0, 0), (1, 0), (0, 1), (1, 1)} := by rfl

theorem square2x2_isKRegular : square2x2Polyomino.IsKRegular 4 := dominoPolyomino_isKRegular _
theorem square2x2_uniqueTileEdge : square2x2Polyomino.UniqueTileEdge :=
  dominoPolyomino_uniqueTileEdge _

private lemma mem_square2x2_cells {c : DirectedCircuit dominoGridDigraph} :
    c ∈ square2x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 := by
  rw [square2x2Polyomino_def, dominoPolyomino_cells]
  simp only [mem_image, mem_insert, mem_singleton]
  exact ⟨by rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨(_, _), by simp, rfl⟩⟩

private lemma square2x2_mem_edges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.edges ↔
      e = ((0, 0), (1, 0)) ∨ e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨
      e = ((0, 1), (0, 0)) ∨ e = ((1, 1), (2, 1)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 0), (1, 0)) ∨ e = ((0, 1), (0, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ square2x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 := fun _ ↦ mem_square2x2_cells
  simp only [he, exists_eq_or_imp, exists_eq_left,
    dominoSquareCell_edges_even (i := 0) (j := 0) (by norm_num),
    dominoSquareCell_edges_odd (i := 1) (j := 0) (by norm_num),
    dominoSquareCell_edges_odd (i := 0) (j := 1) (by norm_num),
    dominoSquareCell_edges_even (i := 1) (j := 1) (by norm_num),
    mem_insert, mem_singleton]; tauto

private lemma square2x2_mem_boundary {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.boundary ↔
      e = ((0, 0), (1, 0)) ∨ e = ((2, 0), (1, 0)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((0, 1), (0, 2)) ∨ e = ((0, 1), (0, 0)) := by
  rw [square2x2Polyomino_def, dominoPolyomino_boundary_def, mem_filter, ← square2x2Polyomino_def]
  have hc00 := dominoSquareCell_edges_even (i := 0) (j := 0) (by norm_num)
  have hc10 := dominoSquareCell_edges_odd (i := 1) (j := 0) (by norm_num)
  have hc01 := dominoSquareCell_edges_odd (i := 0) (j := 1) (by norm_num)
  have hc11 := dominoSquareCell_edges_even (i := 1) (j := 1) (by norm_num)
  have mc {i j : ℤ} (h : (i, j) = (0, 0) ∨ (i, j) = (1, 0) ∨ (i, j) = (0, 1) ∨
      (i, j) = (1, 1)) : dominoSquareCell i j ∈ square2x2Polyomino.cells :=
    mem_square2x2_cells.mpr (by rcases h with h | h | h | h <;> cases h <;> simp)
  constructor
  · rintro ⟨he, hcard⟩
    have h2 (i₁ j₁ i₂ j₂ : ℤ) (hne : (i₁, j₁) ≠ (i₂, j₂))
        (h1 : dominoSquareCell i₁ j₁ ∈ square2x2Polyomino.cells)
        (h2 : dominoSquareCell i₂ j₂ ∈ square2x2Polyomino.cells)
        (he1 : e ∈ (dominoSquareCell i₁ j₁).edges) (he2 : e ∈ (dominoSquareCell i₂ j₂).edges) :
        False := by
      have : 1 < (square2x2Polyomino.tile e).card := Finset.one_lt_card.mpr
        ⟨_, (Polycell.mem_tile_iff _).mpr ⟨h1, he1⟩, _, (Polycell.mem_tile_iff _).mpr ⟨h2, he2⟩,
         fun h ↦ hne (@dominoSquareCell_injective (i₁, j₁) (i₂, j₂) h)⟩
      omega
    rcases square2x2_mem_edges.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp; done)
    · exact False.elim (h2 0 0 1 0 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [hc00]; simp) (by rw [hc10]; simp))
    · exact False.elim (h2 0 0 0 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [hc00]; simp) (by rw [hc01]; simp))
    · exact False.elim (h2 1 0 1 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [hc10]; simp) (by rw [hc11]; simp))
    · exact False.elim (h2 0 1 1 1 (by decide) (mc (by simp)) (mc (by simp))
        (by rw [hc01]; simp) (by rw [hc11]; simp))
  · intro h
    have htile (i j : ℤ) (h0 : dominoSquareCell i j ∈ square2x2Polyomino.cells)
        (he0 : e ∈ (dominoSquareCell i j).edges)
        (hu : ∀ c ∈ square2x2Polyomino.cells, e ∈ c.edges → c = dominoSquareCell i j) :
        e ∈ square2x2Polyomino.edges ∧ (square2x2Polyomino.tile e).card = 1 := by
      have ht : square2x2Polyomino.tile e = {dominoSquareCell i j} := by
        ext c; simp only [Polycell.mem_tile_iff, mem_singleton]
        exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hc' ↦ hc' ▸ ⟨h0, he0⟩⟩
      exact ⟨(Polycell.mem_edges_iff _).mpr ⟨_, h0, he0⟩, by rw [ht, card_singleton]⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 8 => refine htile 0 0 (mc (by simp)) (by rw [hc00]; simp) ?_
    on_goal 7 => refine htile 0 1 (mc (by simp)) (by rw [hc01]; simp) ?_
    on_goal 6 => refine htile 0 1 (mc (by simp)) (by rw [hc01]; simp) ?_
    on_goal 5 => refine htile 1 1 (mc (by simp)) (by rw [hc11]; simp) ?_
    on_goal 4 => refine htile 1 1 (mc (by simp)) (by rw [hc11]; simp) ?_
    on_goal 3 => refine htile 1 0 (mc (by simp)) (by rw [hc10]; simp) ?_
    on_goal 2 => refine htile 1 0 (mc (by simp)) (by rw [hc10]; simp) ?_
    on_goal 1 => refine htile 0 0 (mc (by simp)) (by rw [hc00]; simp) ?_
    all_goals (intro c hc hce; rcases mem_square2x2_cells.mp hc with rfl | rfl | rfl | rfl <;>
      first | (simp [hc00, hc10, hc01, hc11] at hce; done) |
              (simp [hc00, hc10, hc01, hc11] at hce; rfl))

private lemma square2x2_mem_interiorEdges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ square2x2Polyomino.interiorEdges ↔
      e = ((1, 0), (1, 1)) ∨ e = ((1, 2), (1, 1)) ∨
      e = ((1, 1), (0, 1)) ∨ e = ((1, 1), (2, 1)) := by
  rw [Polycell.mem_interiorEdges_iff, square2x2_mem_edges, square2x2_mem_boundary]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl | rfl <;> constructor <;> simp

lemma square2x2_mem_vertices {v : ℤ × ℤ} :
    v ∈ square2x2Polyomino.vertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 1) ∨
      v = (0, 2) ∨ v = (1, 2) ∨ v = (2, 2) := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (Polycell.mem_vertices_iff _).mp hv
    rcases mem_square2x2_cells.mp hc with rfl | rfl | rfl | rfl <;>
      (rw [DirectedCircuit.mem_vertices_iff, dominoSquareCell_verts_def] at hvc;
       split_ifs at hvc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc <;>
         rcases hvc with rfl | rfl | rfl | rfl <;> simp)
  · have fv {a b} (h : (a, b) ∈ square2x2Polyomino.edges) :=
      square2x2Polyomino.fst_mem_vertices_of_mem_edges h
    have sv {a b} (h : (a, b) ∈ square2x2Polyomino.edges) :=
      square2x2Polyomino.snd_mem_vertices_of_mem_edges h
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fv (b := (1, 0)) (square2x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 0)) (square2x2_mem_edges.mpr (by simp))
    · exact fv (b := (1, 0)) (square2x2_mem_edges.mpr (by simp))
    · exact fv (b := (0, 0)) (square2x2_mem_edges.mpr (by simp))
    · exact fv (b := (0, 1)) (square2x2_mem_edges.mpr (by simp))
    · exact sv (a := (1, 1)) (square2x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 1)) (square2x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 2)) (square2x2_mem_edges.mpr (by simp))
    · exact sv (a := (2, 1)) (square2x2_mem_edges.mpr (by simp))

private lemma square2x2_mem_boundaryVertices {v : ℤ × ℤ} :
    v ∈ square2x2Polyomino.boundaryVertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (2, 1) ∨
      v = (2, 2) ∨ v = (1, 2) ∨ v = (0, 2) ∨ v = (0, 1) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;>
      rcases square2x2_mem_boundary.mp he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨((0, 0), (1, 0)), square2x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 0), (1, 0)), square2x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 1), (2, 0)), square2x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 1), (2, 0)), square2x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 2), (1, 2)), square2x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 2), (1, 2)), square2x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((0, 1), (0, 2)), square2x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 1), (0, 2)), square2x2_mem_boundary.mpr (by simp), Or.inr rfl⟩

theorem square2x2_isConnected : square2x2Polyomino.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : square2x2Polyomino.vertices := ⟨(0, 0), square2x2_mem_vertices.mpr (by simp)⟩
  let ed (a b : ℤ × ℤ) (hab : (a, b) ∈ square2x2Polyomino.edges) :=
    polycell_edge_reachable dominoGridDigraph_isOriented square2x2Polyomino hab
  have e10 := ed (0, 0) (1, 0) (square2x2_mem_edges.mpr (by simp))
  have e20 := e10.trans (ed (2, 0) (1, 0) (square2x2_mem_edges.mpr (by simp))).symm
  have e01 := (ed (0, 1) (0, 0) (square2x2_mem_edges.mpr (by simp))).symm
  have e11 := e10.trans (ed (1, 0) (1, 1) (square2x2_mem_edges.mpr (by simp)))
  have e21 := e11.trans (ed (1, 1) (2, 1) (square2x2_mem_edges.mpr (by simp)))
  have e02 := e01.trans (ed (0, 1) (0, 2) (square2x2_mem_edges.mpr (by simp)))
  have e12 := e02.trans (ed (0, 2) (1, 2) (square2x2_mem_edges.mpr (by simp)))
  have e22 := e21.trans (ed (2, 1) (2, 2) (square2x2_mem_edges.mpr (by simp)))
  have hr : ∀ v : square2x2Polyomino.vertices,
      square2x2Polyomino.undirectedGraph.Reachable r v := by
    rintro ⟨v, hvm⟩
    rcases square2x2_mem_vertices.mp hvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, e10, e20, e01, e11, e21, e02, e12, e22]
  let _ : Nonempty square2x2Polyomino.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

theorem square2x2_isFull : square2x2Polyomino.IsFull := by
  rw [Polycell.isFull_def]
  let r : square2x2Polyomino.boundaryVertices :=
    ⟨(0, 0), square2x2_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : ℤ × ℤ) (hab : (a, b) ∈ square2x2Polyomino.boundary) :=
    polycell_boundary_reachable dominoGridDigraph_isOriented square2x2Polyomino hab
  have b10 := bd (0, 0) (1, 0) (square2x2_mem_boundary.mpr (by simp))
  have b20 := b10.trans (bd (2, 0) (1, 0) (square2x2_mem_boundary.mpr (by simp))).symm
  have b21 := b20.trans (bd (2, 1) (2, 0) (square2x2_mem_boundary.mpr (by simp))).symm
  have b22 := b21.trans (bd (2, 1) (2, 2) (square2x2_mem_boundary.mpr (by simp)))
  have b01 := (bd (0, 1) (0, 0) (square2x2_mem_boundary.mpr (by simp))).symm
  have b02 := b01.trans (bd (0, 1) (0, 2) (square2x2_mem_boundary.mpr (by simp)))
  have b12 := b02.trans (bd (0, 2) (1, 2) (square2x2_mem_boundary.mpr (by simp)))
  have hr : ∀ v : square2x2Polyomino.boundaryVertices,
      square2x2Polyomino.boundaryGraph.Reachable r v := by
    rintro ⟨v, hvm⟩
    rcases square2x2_mem_boundaryVertices.mp hvm with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, b10, b20, b21, b22, b12, b02, b01]
  let _ : Nonempty square2x2Polyomino.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def square2x2Potential (a : ℤ) (v : ℤ × ℤ) : ℤ :=
  if v = (1, 1) then 1 + a else if v.1 = 1 then 1 else if v.2 = 1 then -1 else 0

theorem square2x2_isContractible : square2x2Polyomino.IsContractible := by
  rw [Polycell.isContractible_def]; refine ⟨?_, ?_⟩
  · rw [Polycell.hasBalancedBoundary_def]; intro u p
    rw [Polycell.boundaryFlux_def, walkFlux_of_potential
      (square2x2Polyomino.boundaryDigraph_isOriented dominoGridDigraph_isOriented)
      _ (fun v ↦ square2x2Potential 0 v.1) _ p, sub_self]
    intro a b hab; rw [Polycell.boundaryDigraph_adj] at hab
    rcases square2x2_mem_boundary.mp hab with h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp only at h1 h2; rw [h1, h2]; simp [square2x2Potential])
  · intro C hCb
    refine ⟨fun hT c hc ↦ square2x2Polyomino.cellFlux_eq_zero_of_isTension
      dominoGridDigraph_isOriented hT hc, fun hcells ↦ ?_⟩
    have hsum00 : C (0, 0) (1, 0) + C (1, 0) (1, 1) + C (1, 1) (0, 1) + C (0, 1) (0, 0) = 0 := by
      simpa [cellFlux_def, dominoSquareCell_edges_even (i := 0) (j := 0) (by norm_num),
        add_assoc] using hcells (dominoSquareCell 0 0) (mem_square2x2_cells.mpr (by simp))
    have hsum10 : C (1, 0) (1, 1) + C (1, 1) (2, 1) + C (2, 1) (2, 0) + C (2, 0) (1, 0) = 0 := by
      simpa [cellFlux_def, dominoSquareCell_edges_odd (i := 1) (j := 0) (by norm_num),
        add_assoc] using hcells (dominoSquareCell 1 0) (mem_square2x2_cells.mpr (by simp))
    have hsum01 : C (0, 1) (0, 2) + C (0, 2) (1, 2) + C (1, 2) (1, 1) + C (1, 1) (0, 1) = 0 := by
      simpa [cellFlux_def, dominoSquareCell_edges_odd (i := 0) (j := 1) (by norm_num),
        add_assoc] using hcells (dominoSquareCell 0 1) (mem_square2x2_cells.mpr (by simp))
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ :
        C (0, 0) (1, 0) = 1 ∧ C (2, 0) (1, 0) = 1 ∧ C (2, 1) (2, 0) = 1 ∧
        C (0, 2) (1, 2) = 1 ∧ C (0, 1) (0, 2) = 1 ∧ C (0, 1) (0, 0) = 1 ∧
        C (2, 1) (2, 2) = 1 ∧ C (2, 2) (1, 2) = 1 := by
      refine ⟨hCb (_, _) ?_, hCb (_, _) ?_, hCb (_, _) ?_, hCb (_, _) ?_,
        hCb (_, _) ?_, hCb (_, _) ?_, hCb (_, _) ?_, hCb (_, _) ?_⟩ <;>
        exact square2x2_mem_boundary.mpr (by simp)
    refine square2x2Polyomino.isTension_of_potential dominoGridDigraph_isOriented C
      (fun v ↦ square2x2Potential (C (1, 0) (1, 1)) v.1) ?_
    intro u v huv
    rcases square2x2_mem_edges.mp huv with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have hu1 := congrArg Prod.fst h; have hv1 := congrArg Prod.snd h;
       dsimp only at hu1 hv1; rw [hu1, hv1]; simp [square2x2Potential]) <;> omega

private lemma square2x2_vert_valid :
    ({((1, 1), (0, 1)), ((1, 1), (2, 1))} : Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆
      square2x2Polyomino.interiorEdges ∧
    ∀ c ∈ square2x2Polyomino.cells,
      (c.edges ∩ {((1, 1), (0, 1)), ((1, 1), (2, 1))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [mem_insert, mem_singleton] at he
    rw [square2x2_mem_interiorEdges]; rcases he with rfl | rfl <;> simp
  · rcases mem_square2x2_cells.mp hc with rfl | rfl | rfl | rfl <;>
      first | (rw [dominoSquareCell_edges_even (by norm_num)]; decide)
            | (rw [dominoSquareCell_edges_odd (by norm_num)]; decide)

private lemma square2x2_horiz_valid :
    ({((1, 0), (1, 1)), ((1, 2), (1, 1))} : Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆
      square2x2Polyomino.interiorEdges ∧
    ∀ c ∈ square2x2Polyomino.cells,
      (c.edges ∩ {((1, 0), (1, 1)), ((1, 2), (1, 1))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [mem_insert, mem_singleton] at he
    rw [square2x2_mem_interiorEdges]; rcases he with rfl | rfl <;> simp
  · rcases mem_square2x2_cells.mp hc with rfl | rfl | rfl | rfl <;>
      first | (rw [dominoSquareCell_edges_even (by norm_num)]; decide)
            | (rw [dominoSquareCell_edges_odd (by norm_num)]; decide)

/-- The vertical-domino tiling of `square2x2Polyomino`. -/
noncomputable def square2x2VertTiling : square2x2Polyomino.Tiling :=
  (square2x2Polyomino.tilingEquivValidEdgeSet square2x2_uniqueTileEdge).symm
    ⟨{((1, 1), (0, 1)), ((1, 1), (2, 1))}, square2x2_vert_valid⟩

/-- The horizontal-domino tiling of `square2x2Polyomino`. -/
noncomputable def square2x2HorizTiling : square2x2Polyomino.Tiling :=
  (square2x2Polyomino.tilingEquivValidEdgeSet square2x2_uniqueTileEdge).symm
    ⟨{((1, 0), (1, 1)), ((1, 2), (1, 1))}, square2x2_horiz_valid⟩

private lemma square2x2VertTiling_edges :
    square2x2VertTiling.tilingEdges = {((1, 1), (0, 1)), ((1, 1), (2, 1))} :=
  tilingEdges_symm_val square2x2Polyomino square2x2_uniqueTileEdge _
private lemma square2x2HorizTiling_edges :
    square2x2HorizTiling.tilingEdges = {((1, 0), (1, 1)), ((1, 2), (1, 1))} :=
  tilingEdges_symm_val square2x2Polyomino square2x2_uniqueTileEdge _

/-- `square2x2Polyomino` is tilable. -/
theorem square2x2_isTilable : square2x2Polyomino.IsTilable := by
  rw [Polycell.isTilable_def]; exact ⟨square2x2VertTiling⟩

/-- The vertical and horizontal tilings of `square2x2Polyomino` are distinct. -/
theorem square2x2VertTiling_ne_horiz : square2x2VertTiling ≠ square2x2HorizTiling := by
  intro h; have heq := congrArg Polycell.Tiling.tilingEdges h
  rw [square2x2VertTiling_edges, square2x2HorizTiling_edges] at heq
  have hmem : ((1, 1), (0, 1)) ∈ ({((1, 0), (1, 1)), ((1, 2), (1, 1))} :
      Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by rw [← heq]; simp
  simp at hmem

/-- The center vertex `(1, 1)` is flippable in `square2x2VertTiling`, and flipping around it
produces `square2x2HorizTiling`. -/
theorem square2x2_flip_vert_eq_horiz (ν : square2x2Polyomino.boundaryVertices) :
    ∃ (hx : square2x2Polyomino.IsFlippableVertex square2x2_isConnected ν 4 square2x2VertTiling
      ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩),
      square2x2Polyomino.flipTiling dominoGridDigraph_isOriented square2x2_isKRegular
        square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected ν
        square2x2VertTiling _ hx = square2x2HorizTiling := by
  refine polycell_flip_star_eq dominoGridDigraph_isOriented square2x2Polyomino
    square2x2_isKRegular square2x2_isContractible square2x2_uniqueTileEdge square2x2_isConnected ν
    square2x2VertTiling square2x2HorizTiling ⟨(1, 1), square2x2_mem_vertices.mpr (by simp)⟩
    (by rw [square2x2_mem_boundaryVertices]; simp) (fun e he ↦ ?_) (fun e he ↦ ?_)
  · rw [square2x2VertTiling_edges]
    rcases square2x2_mem_edges.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [square2x2HorizTiling_edges]
    rcases square2x2_mem_edges.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### Section 4.2: Codimension-one rhombus tilings in `ℤ^d` -/

/-- The `d + 1` canonical directions `e_1, ..., e_d, e_{d+1} = ∑ e_j` in `ℝ^d`
(`potential1.tex:850-854`). -/
noncomputable def rhombusBasisVec (d : ℕ) (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  if hi : i.1 < d then EuclideanSpace.single ⟨i.1, hi⟩ 1
  else ∑ j : Fin d, EuclideanSpace.single j 1

/-- Definitional unfolding of `rhombusBasisVec`. -/
lemma rhombusBasisVec_def (d : ℕ) (i : Fin (d + 1)) :
    rhombusBasisVec d i = if hi : i.1 < d then EuclideanSpace.single ⟨i.1, hi⟩ 1
      else ∑ j : Fin d, EuclideanSpace.single j 1 := by rfl

/-- On coordinate indices `j.castSucc`, `rhombusBasisVec` is the standard unit vector. -/
@[simp] lemma rhombusBasisVec_castSucc (d : ℕ) (j : Fin d) :
    rhombusBasisVec d j.castSucc = EuclideanSpace.single j 1 := by
  rw [rhombusBasisVec_def]; simp only [Fin.val_castSucc, j.2, ↓reduceDIte]

/-- On the last index `Fin.last d`, `rhombusBasisVec` is `∑ j, e_j`. -/
@[simp] lemma rhombusBasisVec_last (d : ℕ) :
    rhombusBasisVec d (Fin.last d) = ∑ j : Fin d, EuclideanSpace.single j 1 := by
  rw [rhombusBasisVec_def]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- The codimension-one zonotope `Z_{d,d}^α` generated by all `e_i` except `e_α`
(`potential1.tex:855-861`). -/
def rhombusZonotope (d : ℕ) (α : Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∃ lam : Fin (d + 1) → ℝ, (∀ i, -1 ≤ lam i ∧ lam i ≤ 1) ∧
    x = ∑ i ∈ Finset.univ.erase α, lam i • rhombusBasisVec d i }

/-- Definitional unfolding of `rhombusZonotope`. -/
lemma rhombusZonotope_def (d : ℕ) (α : Fin (d + 1)) :
    rhombusZonotope d α = { x | ∃ lam : Fin (d + 1) → ℝ, (∀ i, -1 ≤ lam i ∧ lam i ≤ 1) ∧
      x = ∑ i ∈ Finset.univ.erase α, lam i • rhombusBasisVec d i } := by rfl

/-- The origin belongs to every zonotope `Z_{d,d}^α`. -/
theorem zero_mem_rhombusZonotope (d : ℕ) (α : Fin (d + 1)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ rhombusZonotope d α := by
  rw [rhombusZonotope_def]; exact ⟨fun _ ↦ 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Every zonotope `Z_{d,d}^α` is centrally symmetric. -/
theorem neg_mem_rhombusZonotope {d : ℕ} {α : Fin (d + 1)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ rhombusZonotope d α) : -x ∈ rhombusZonotope d α := by
  rw [rhombusZonotope_def] at hx ⊢; obtain ⟨lam, hlam, rfl⟩ := hx
  refine ⟨fun i ↦ -lam i, fun i ↦ ⟨by linarith [(hlam i).2], by linarith [(hlam i).1]⟩, ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (neg_smul (lam i) (rhombusBasisVec d i)).symm

/-- The `j`-th integer coordinate step in `ℤ^d`. -/
def coordStep (d : ℕ) (j : Fin d) : Fin d → ℤ := Pi.single j 1

/-- Evaluation of `coordStep`. -/
@[simp] lemma coordStep_apply (d : ℕ) (j k : Fin d) :
    coordStep d j k = if k = j then 1 else 0 := by simp [coordStep, Pi.single_apply]

/-- The diagonal step `∑ e_j = (1, ..., 1)` in `ℤ^d`. -/
def diagStep (d : ℕ) : Fin d → ℤ := fun _ ↦ 1

/-- Evaluation of `diagStep`. -/
@[simp] lemma diagStep_apply (d : ℕ) (k : Fin d) : diagStep d k = 1 := by rfl

/-- The sum of all coordinate steps equals `diagStep d`. -/
lemma sum_coordStep_eq_diagStep (d : ℕ) : ∑ j : Fin d, coordStep d j = diagStep d := by
  ext k; simp

/-- The `d`-dimensional directed rhombus grid digraph on `ℤ^d` (`potential1.tex:877-887`):
coordinate arcs `x → x + e_j` (`j : Fin d`) and reverse diagonal arcs `x → x - e_{d+1}`. -/
def rhombusGridDigraph (d : ℕ) : Digraph (Fin d → ℤ) where
  Adj x y := (∃ j : Fin d, y = x + coordStep d j) ∨ y = x - diagStep d

/-- Characterization of adjacency in `rhombusGridDigraph d`. -/
@[simp] lemma rhombusGridDigraph_adj (d : ℕ) (x y : Fin d → ℤ) :
    (rhombusGridDigraph d).Adj x y ↔ (∃ j : Fin d, y = x + coordStep d j) ∨ y = x - diagStep d :=
  by rfl

private lemma exists_ne_fin {d : ℕ} (hd : 2 ≤ d) (j : Fin d) : ∃ k : Fin d, j ≠ k := by
  refine ⟨if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  intro h; have := congrArg Fin.val h; by_cases hj : j.1 = 0 <;> simp [hj] at this

private lemma coordStep_ne_diagStep {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    coordStep d j ≠ diagStep d := by
  intro h; obtain ⟨m, hm⟩ := exists_ne_fin hd j
  have h0 := congrFun h m; simp [coordStep_apply, diagStep_apply, hm.symm] at h0

/-- For `2 ≤ d`, `rhombusGridDigraph d` is an oriented (asymmetric) digraph. -/
theorem rhombusGridDigraph_isOriented {d : ℕ} (hd : 2 ≤ d) :
    (rhombusGridDigraph d).IsOriented := by
  intro x y hxy hyx
  rw [rhombusGridDigraph_adj] at hxy hyx
  rcases hxy with ⟨j, rfl⟩ | rfl <;> rcases hyx with ⟨k, hk⟩ | hk
  · have h0 := congrFun hk j
    simp only [Pi.add_apply, coordStep_apply, ↓reduceIte] at h0; split_ifs at h0 <;> omega
  · apply coordStep_ne_diagStep hd j
    ext m; have hm := congrFun hk m; simp only [Pi.add_apply, Pi.sub_apply] at hm; omega
  · apply coordStep_ne_diagStep hd k
    ext m; have hm := congrFun hk m; simp only [Pi.sub_apply, Pi.add_apply] at hm; omega
  · have h0 := congrFun hk ⟨0, by omega⟩
    simp only [Pi.sub_apply, diagStep_apply] at h0; omega

/-- Partial sum of the first `s` permuted coordinate steps `∑_{m < s} e_{σ(m)}`. -/
def rhombusPartialSum (d : ℕ) (σ : Equiv.Perm (Fin d)) (s : ℕ) : Fin d → ℤ :=
  ∑ m ∈ Finset.range s, if hm : m < d then coordStep d (σ ⟨m, hm⟩) else 0

lemma rhombusPartialSum_def (d : ℕ) (σ : Equiv.Perm (Fin d)) (s : ℕ) :
    rhombusPartialSum d σ s = ∑ m ∈ Finset.range s,
      if hm : m < d then coordStep d (σ ⟨m, hm⟩) else 0 := by rfl

@[simp] lemma rhombusPartialSum_zero (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    rhombusPartialSum d σ 0 = 0 := by simp [rhombusPartialSum_def]

lemma rhombusPartialSum_succ {d : ℕ} (σ : Equiv.Perm (Fin d)) {s : ℕ} (hs : s < d) :
    rhombusPartialSum d σ (s + 1) = rhombusPartialSum d σ s + coordStep d (σ ⟨s, hs⟩) := by
  simp [rhombusPartialSum_def, Finset.sum_range_succ, hs]

lemma rhombusPartialSum_self (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    rhombusPartialSum d σ d = diagStep d := by
  rw [rhombusPartialSum_def]
  have h1 : (∑ m ∈ Finset.range d, if hm : m < d then coordStep d (σ ⟨m, hm⟩) else 0) =
      ∑ m : Fin d, coordStep d (σ m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < d then coordStep d (σ ⟨m, hm⟩) else 0)]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [m.2]
  rw [h1, Equiv.sum_comp σ (coordStep d), sum_coordStep_eq_diagStep]

lemma rhombusPartialSum_apply (d : ℕ) (σ : Equiv.Perm (Fin d)) {s : ℕ} (hs : s ≤ d)
    (j : Fin d) : rhombusPartialSum d σ s (σ j) = if j.1 < s then 1 else 0 := by
  rw [rhombusPartialSum_def, Finset.sum_apply]
  by_cases hj : j.1 < s
  · rw [Finset.sum_eq_single j.1]
    · simp [hj, j.2]
    · intro m hm hne
      have hm' : m < d := lt_of_lt_of_le (Finset.mem_range.mp hm) hs
      have hne' : σ j ≠ σ ⟨m, hm'⟩ := fun h ↦ hne (congrArg Fin.val (σ.injective h)).symm
      simp [hm', coordStep_apply, hne']
    · exact fun habs ↦ absurd (Finset.mem_range.mpr hj) habs
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro m hm
      have hm' : m < d := lt_of_lt_of_le (Finset.mem_range.mp hm) hs
      have hne' : σ j ≠ σ ⟨m, hm'⟩ := fun h ↦ by
        have := congrArg Fin.val (σ.injective h); have := Finset.mem_range.mp hm
        dsimp at *; omega
      simp [hm', coordStep_apply, hne']

/-- The `k`-th vertex (`0 ≤ k ≤ d`) of the `(d + 1)`-circuit `rhombusCircuit hd x σ`. -/
def rhombusVertex (d : ℕ) (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (k : ℕ) : Fin d → ℤ :=
  if k = 0 then x else x - diagStep d + rhombusPartialSum d σ (k - 1)

lemma rhombusVertex_zero (d : ℕ) (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    rhombusVertex d x σ 0 = x := by simp [rhombusVertex]

lemma rhombusVertex_succ (d : ℕ) (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) (r : ℕ) :
    rhombusVertex d x σ (r + 1) = x - diagStep d + rhombusPartialSum d σ r := by
  simp [rhombusVertex]

private lemma rhombusVertex_eq_of_pos {d : ℕ} (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    {k : ℕ} (hk : 0 < k) :
    rhombusVertex d x σ k = x - diagStep d + rhombusPartialSum d σ (k - 1) := by
  simp [rhombusVertex, show k ≠ 0 by omega]

private lemma rhombusVertex_ne_of_lt {d : ℕ} (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    {a b : ℕ} (hlt : a < b) (hb : b ≤ d) :
    rhombusVertex d x σ a ≠ rhombusVertex d x σ b := by
  intro hab
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · rw [rhombusVertex_zero, rhombusVertex_eq_of_pos x σ hlt] at hab
    have hval := congrFun hab (σ ⟨b - 1, by omega⟩)
    simp only [Pi.add_apply, Pi.sub_apply, diagStep_apply] at hval
    rw [rhombusPartialSum_apply d σ (by omega) ⟨b - 1, by omega⟩] at hval; simp at hval; omega
  · rw [rhombusVertex_eq_of_pos x σ hapos, rhombusVertex_eq_of_pos x σ (by omega)] at hab
    have hval := congrFun hab (σ ⟨a - 1, by omega⟩)
    simp only [Pi.add_apply, Pi.sub_apply, diagStep_apply] at hval
    rw [rhombusPartialSum_apply d σ (by omega) ⟨a - 1, by omega⟩,
      rhombusPartialSum_apply d σ (by omega) ⟨a - 1, by omega⟩] at hval
    simp [show a - 1 < b - 1 by omega] at hval

private lemma rhombusVertex_next_eq {d : ℕ} (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (r : Fin d) : rhombusVertex d x σ ((r.1 + 2) % (d + 1)) =
      rhombusVertex d x σ (r.1 + 1) + coordStep d (σ r) := by
  by_cases hlast : r.1 + 1 = d
  · have hmod : (r.1 + 2) % (d + 1) = 0 := by
      rw [show r.1 + 2 = d + 1 by omega, Nat.mod_self]
    rw [hmod, rhombusVertex_zero, rhombusVertex_succ, add_assoc,
      ← rhombusPartialSum_succ σ r.2, hlast, rhombusPartialSum_self]
    ext m; simp only [Pi.sub_apply, Pi.add_apply]; omega
  · have hmod : (r.1 + 2) % (d + 1) = r.1 + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show r.1 + 2 = (r.1 + 1) + 1 by omega, rhombusVertex_succ, rhombusVertex_succ,
      rhombusPartialSum_succ σ r.2, add_assoc]

/-- The elementary directed circuit of length `d + 1` starting with the diagonal arc
`x → x - diagStep d` and returning to `x` via coordinate steps in permutation order `σ`
(`potential1.tex:915-922`). -/
def rhombusCircuit {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    DirectedCircuit (rhombusGridDigraph d) where
  verts := List.ofFn fun k : Fin (d + 1) ↦ rhombusVertex d x σ k.1
  nonempty := by intro h; simpa using congrArg List.length h
  nodup := by
    rw [List.nodup_ofFn]; rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; dsimp only at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (rhombusVertex_ne_of_lt x σ hlt (by omega))
    · rfl
    · exact absurd hab.symm (rhombusVertex_ne_of_lt x σ hgt (by omega))
  adj_next := by
    rintro ⟨k, hk⟩
    have hk' : k < d + 1 := by simpa using hk
    simp only [Fin.getElem_fin, List.getElem_ofFn, List.length_ofFn, rhombusGridDigraph_adj]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · right; rw [Nat.mod_eq_of_lt (by omega), rhombusVertex_zero,
        show (1 : ℕ) = 0 + 1 from rfl, rhombusVertex_succ, rhombusPartialSum_zero, add_zero]
    · left; let r : Fin d := ⟨k - 1, by omega⟩; refine ⟨σ r, ?_⟩
      rw [show k = r.1 + 1 by dsimp [r]; omega, show r.1 + 1 + 1 = r.1 + 2 by omega]
      exact rhombusVertex_next_eq x σ r

lemma rhombusCircuit_verts_def {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ)
    (σ : Equiv.Perm (Fin d)) :
    (rhombusCircuit hd x σ).verts =
      List.ofFn fun k : Fin (d + 1) ↦ rhombusVertex d x σ k.1 := by rfl

/-- Every `rhombusCircuit` in `ℤ^d` has length `d + 1`. -/
@[simp] theorem rhombusCircuit_length {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ)
    (σ : Equiv.Perm (Fin d)) : (rhombusCircuit hd x σ).length = d + 1 := by
  rw [DirectedCircuit.length_def, rhombusCircuit_verts_def, List.length_ofFn]

/-- The parametrization `(x, σ) ↦ rhombusCircuit hd x σ` is injective. -/
theorem rhombusCircuit_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (fun p : (Fin d → ℤ) × Equiv.Perm (Fin d) ↦
      rhombusCircuit hd p.1 p.2) := by
  intro ⟨x₁, σ₁⟩ ⟨x₂, σ₂⟩ h
  have hv := congrArg DirectedCircuit.verts h
  have hget (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ) {k : ℕ} (hk : k < d + 1) :
      (rhombusCircuit hd x σ).verts[k]? = some (rhombusVertex d x σ k) := by
    rw [rhombusCircuit_verts_def, List.getElem?_ofFn]; simp only [hk, ↓reduceDIte]
  have hx : x₁ = x₂ := by
    have h0 := congrArg (fun l : List (Fin d → ℤ) ↦ l[0]?) hv
    rw [hget σ₁ x₁ (Nat.succ_pos d), hget σ₂ x₂ (Nat.succ_pos d),
      rhombusVertex_zero, rhombusVertex_zero] at h0
    exact Option.some.inj h0
  subst hx; refine Prod.ext rfl (Equiv.ext fun r ↦ ?_)
  have hv_at {k : ℕ} (hk : k < d + 1) : rhombusVertex d x₁ σ₁ k = rhombusVertex d x₁ σ₂ k := by
    have hq := congrArg (·[k]?) hv
    rw [hget σ₁ x₁ hk, hget σ₂ x₁ hk] at hq; exact Option.some.inj hq
  have hr := r.2
  have h1 := hv_at (by omega : r.1 + 1 < d + 1)
  have h2 := hv_at (Nat.mod_lt (r.1 + 2) (Nat.succ_pos d))
  rw [rhombusVertex_next_eq, rhombusVertex_next_eq, h1] at h2
  have hval := congrFun h2 (σ₁ r)
  simp only [Pi.add_apply, coordStep_apply, ↓reduceIte] at hval
  split_ifs at hval with heq
  · exact heq
  · omega

private lemma mem_rhombusCircuit_edges_iff {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ)
    (σ : Equiv.Perm (Fin d)) {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ (rhombusCircuit hd x σ).edges ↔
      e = (x, x - diagStep d) ∨
      ∃ r : Fin d, e = (x - diagStep d + rhombusPartialSum d σ r.1,
        x - diagStep d + rhombusPartialSum d σ r.1 + coordStep d (σ r)) := by
  rw [DirectedCircuit.mem_edges_iff]
  have hlen : (rhombusCircuit hd x σ).verts.length = d + 1 := rhombusCircuit_length hd x σ
  constructor
  · rintro ⟨i, rfl⟩
    simp only [rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn, List.length_ofFn]
    by_cases hi : i.1 = 0
    · left; rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega), rhombusVertex_zero,
        show (1 : ℕ) = 0 + 1 from rfl, rhombusVertex_succ, rhombusPartialSum_zero, add_zero]
    · right; have hlt : i.1 < d + 1 := Nat.lt_of_lt_of_eq i.2 hlen
      let r : Fin d := ⟨i.1 - 1, by omega⟩; refine ⟨r, ?_⟩
      rw [show i.1 = r.1 + 1 by dsimp [r]; omega, rhombusVertex_succ,
        show r.1 + 1 + 1 = r.1 + 2 by omega, rhombusVertex_next_eq x σ r, rhombusVertex_succ]
  · rintro (rfl | ⟨r, rfl⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn, Nat.zero_add,
        List.length_ofFn, Nat.mod_eq_of_lt (by omega : 1 < d + 1), rhombusVertex_zero]
      rw [show (1 : ℕ) = 0 + 1 from rfl, rhombusVertex_succ, rhombusPartialSum_zero, add_zero]
    · refine ⟨⟨r.1 + 1, by omega⟩, ?_⟩
      simp only [rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn, List.length_ofFn]
      rw [rhombusVertex_succ, show r.1 + 1 + 1 = r.1 + 2 by omega,
        rhombusVertex_next_eq x σ r, rhombusVertex_succ]

/-- Characterization of diagonal edges belonging to `rhombusCircuit hd x σ`. -/
lemma mem_rhombusCircuit_edges_diag {d : ℕ} (hd : 2 ≤ d) (x x₀ : Fin d → ℤ)
    (σ : Equiv.Perm (Fin d)) :
    (x₀, x₀ - diagStep d) ∈ (rhombusCircuit hd x σ).edges ↔ x = x₀ := by
  rw [mem_rhombusCircuit_edges_iff]
  refine ⟨?_, fun h ↦ h ▸ Or.inl rfl⟩
  rintro (heq | ⟨r, heq⟩)
  · exact (congrArg Prod.fst heq).symm
  · have hf := congrFun (congrArg Prod.fst heq) (σ r)
    have hs := congrFun (congrArg Prod.snd heq) (σ r)
    simp only [Pi.sub_apply, Pi.add_apply, diagStep_apply, coordStep_apply, ↓reduceIte] at hf hs
    omega

/-- Characterization of coordinate edges belonging to `rhombusCircuit hd x σ`. -/
lemma mem_rhombusCircuit_edges_coord {d : ℕ} (hd : 2 ≤ d) (x y : Fin d → ℤ)
    (j : Fin d) (σ : Equiv.Perm (Fin d)) :
    (y, y + coordStep d j) ∈ (rhombusCircuit hd x σ).edges ↔
      x = y + diagStep d - rhombusPartialSum d σ (σ.symm j).1 := by
  rw [mem_rhombusCircuit_edges_iff]; constructor
  · rintro (heq | ⟨r, heq⟩)
    · have hf := congrFun (congrArg Prod.fst heq) j
      have hs := congrFun (congrArg Prod.snd heq) j
      simp only [Pi.add_apply, Pi.sub_apply, coordStep_apply, ↓reduceIte, diagStep_apply]
        at hf hs; omega
    · have hjr : σ r = j := by
        have hf := congrFun (congrArg Prod.fst heq) (σ r)
        have hs := congrFun (congrArg Prod.snd heq) (σ r)
        simp only [Pi.add_apply, coordStep_apply, ↓reduceIte] at hf hs
        split_ifs at hs with h <;> [exact h; omega]
      rw [← congrArg Fin.val (σ.eq_symm_apply.mpr hjr)]
      ext m; have hf := congrFun (congrArg Prod.fst heq) m
      simp only [Pi.sub_apply, Pi.add_apply] at hf ⊢; omega
  · rintro rfl; refine Or.inr ⟨σ.symm j, ?_⟩
    rw [σ.apply_symm_apply]; ext1 <;> ext m <;> simp only [Pi.add_apply, Pi.sub_apply] <;> omega

/-- Explicit bijection between `Equiv.Perm (Fin d)` and pairs `(y, σ)` whose circuit contains a
given diagonal arc `(x, x - diagStep d)`. -/
noncomputable def diagCircuitsEquivPerm {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      (x, x - diagStep d) ∈ (rhombusCircuit hd p.1 p.2).edges } ≃ Equiv.Perm (Fin d) where
  toFun p := p.1.2
  invFun σ := ⟨(x, σ), (mem_rhombusCircuit_edges_diag hd x x σ).mpr rfl⟩
  left_inv := fun ⟨⟨y, σ⟩, hp⟩ ↦ by
    have hy := (mem_rhombusCircuit_edges_diag hd y x σ).mp hp; subst hy; rfl
  right_inv _ := rfl

/-- Explicit bijection between `Equiv.Perm (Fin d)` and pairs `(x, σ)` whose circuit contains a
given coordinate arc `(y, y + coordStep d j)`. -/
noncomputable def coordCircuitsEquivPerm {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℤ) (j : Fin d) :
    { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      (y, y + coordStep d j) ∈ (rhombusCircuit hd p.1 p.2).edges } ≃ Equiv.Perm (Fin d) where
  toFun p := p.1.2
  invFun σ := ⟨(y + diagStep d - rhombusPartialSum d σ (σ.symm j).1, σ),
    (mem_rhombusCircuit_edges_coord hd _ y j σ).mpr rfl⟩
  left_inv := fun ⟨⟨x, σ⟩, hp⟩ ↦ by
    have hx := (mem_rhombusCircuit_edges_coord hd x y j σ).mp hp; subst hx; rfl
  right_inv _ := rfl

/-- Every diagonal arc belongs to exactly `d!` circuits in `Θ_d` (`potential1.tex:918`). -/
theorem card_rhombusCircuits_containing_diag {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℤ) :
    Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      (x, x - diagStep d) ∈ (rhombusCircuit hd p.1 p.2).edges } = d.factorial := by
  rw [Nat.card_congr (diagCircuitsEquivPerm hd x), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Every coordinate arc belongs to exactly `d!` circuits in `Θ_d` (`potential1.tex:918`). -/
theorem card_rhombusCircuits_containing_coord {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℤ) (j : Fin d) :
    Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      (y, y + coordStep d j) ∈ (rhombusCircuit hd p.1 p.2).edges } = d.factorial := by
  rw [Nat.card_congr (coordCircuitsEquivPerm hd y j), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- Every arc of `rhombusGridDigraph d` (`2 ≤ d`) belongs to exactly `d!` circuits in `Θ_d`
(`potential1.tex:918`). -/
theorem card_rhombusCircuits_containing_arc {d : ℕ} (hd : 2 ≤ d) {u v : Fin d → ℤ}
    (hadj : (rhombusGridDigraph d).Adj u v) :
    Nat.card { p : (Fin d → ℤ) × Equiv.Perm (Fin d) //
      (u, v) ∈ (rhombusCircuit hd p.1 p.2).edges } = d.factorial := by
  rw [rhombusGridDigraph_adj] at hadj; rcases hadj with ⟨j, rfl⟩ | rfl
  · exact card_rhombusCircuits_containing_coord hd u j
  · exact card_rhombusCircuits_containing_diag hd u

private lemma rhombusPartialSum_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (j k : Fin d) :
    rhombusPartialSum d σ (σ.symm j).1 k = if (σ.symm k).1 < (σ.symm j).1 then 1 else 0 := by
  simpa using rhombusPartialSum_apply d σ (Nat.le_of_lt (σ.symm j).2) (σ.symm k)

private lemma rhombusPartialSum_swap_ne {d : ℕ} {j k : Fin d} (hjk : j ≠ k) :
    rhombusPartialSum d 1 j.1 k ≠
      rhombusPartialSum d (Equiv.swap j k) ((Equiv.swap j k).symm j).1 k := by
  have h1 : rhombusPartialSum d 1 j.1 k = if k.1 < j.1 then 1 else 0 :=
    rhombusPartialSum_symm_apply 1 j k
  have h2 := rhombusPartialSum_symm_apply (Equiv.swap j k) j k
  simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
  rw [h1]; simp only [Equiv.symm_swap, Equiv.swap_apply_left]; rw [h2]
  have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h); split_ifs <;> omega

/-- **Unique common edge theorem** (`potential1.tex:917-919`): in `rhombusGridDigraph d`
(`2 ≤ d`), if an arc `e'` belongs to every circuit `(x, σ)` containing a given arc `e`, then
`e' = e`. -/
theorem rhombusTile_unique_common_edge {d : ℕ} (hd : 2 ≤ d)
    {e e' : (Fin d → ℤ) × (Fin d → ℤ)}
    (he : (rhombusGridDigraph d).Adj e.1 e.2)
    (hcommon : ∀ x σ, e ∈ (rhombusCircuit hd x σ).edges →
      e' ∈ (rhombusCircuit hd x σ).edges) : e' = e := by
  rcases e with ⟨u, v⟩; rcases e' with ⟨u', v'⟩
  have he' : (rhombusGridDigraph d).Adj u' v' := by
    rcases (rhombusGridDigraph_adj d u v).mp he with ⟨j, rfl⟩ | rfl
    · exact (rhombusCircuit hd _ 1).adj_of_mem_edges
        (hcommon _ 1 ((mem_rhombusCircuit_edges_coord hd _ u j 1).mpr rfl))
    · exact (rhombusCircuit hd u 1).adj_of_mem_edges
        (hcommon u 1 ((mem_rhombusCircuit_edges_diag hd u u 1).mpr rfl))
  have h1s (k : Fin d) : ((1 : Equiv.Perm (Fin d)).symm k).1 = k.1 := rfl
  rcases (rhombusGridDigraph_adj d u v).mp he with ⟨j, rfl⟩ | rfl
  · rcases (rhombusGridDigraph_adj d u' v').mp he' with ⟨j', rfl⟩ | rfl
    · by_cases hjj' : j = j'
      · subst hjj'
        have hx := (mem_rhombusCircuit_edges_coord hd _ u' j 1).mp
          (hcommon _ 1 ((mem_rhombusCircuit_edges_coord hd _ u j 1).mpr rfl))
        have hu : u' = u := by
          ext m; have hm := congrFun hx m; simp only [Pi.sub_apply, Pi.add_apply] at hm; omega
        rw [hu]
      · exfalso; let σ := Equiv.swap j j'
        have h01 : rhombusPartialSum d 1 ((1 : Equiv.Perm (Fin d)).symm j').1 j' = 0 := by
          rw [rhombusPartialSum_symm_apply]; simp
        have h02 : rhombusPartialSum d σ (σ.symm j').1 j' = 0 := by
          rw [rhombusPartialSum_symm_apply]; simp
        have hx1 := congrFun ((mem_rhombusCircuit_edges_coord hd _ u' j' 1).mp
          (hcommon _ 1 ((mem_rhombusCircuit_edges_coord hd _ u j 1).mpr rfl))) j'
        have hx2 := congrFun ((mem_rhombusCircuit_edges_coord hd _ u' j' σ).mp
          (hcommon _ σ ((mem_rhombusCircuit_edges_coord hd _ u j σ).mpr rfl))) j'
        simp only [Pi.sub_apply, Pi.add_apply, diagStep_apply] at hx1 hx2
        rw [h01] at hx1; rw [h02] at hx2; rw [h1s] at hx1; dsimp only [σ] at hx2
        exact rhombusPartialSum_swap_ne hjj' (by omega)
    · exfalso; obtain ⟨k, hjk⟩ := exists_ne_fin hd j; let σ := Equiv.swap j k
      have hx1 := (mem_rhombusCircuit_edges_diag hd _ u' 1).mp
        (hcommon _ 1 ((mem_rhombusCircuit_edges_coord hd _ u j 1).mpr rfl))
      have hx2 := (mem_rhombusCircuit_edges_diag hd _ u' σ).mp
        (hcommon _ σ ((mem_rhombusCircuit_edges_coord hd _ u j σ).mpr rfl))
      have hv := congrFun (hx1.trans hx2.symm) k
      simp only [Pi.sub_apply, Pi.add_apply, diagStep_apply, h1s] at hv
      dsimp only [σ] at hv; exact rhombusPartialSum_swap_ne hjk (by omega)
  · rcases (rhombusGridDigraph_adj d u' v').mp he' with ⟨j', rfl⟩ | rfl
    · exfalso; obtain ⟨k, hjk⟩ := exists_ne_fin hd j'; let σ := Equiv.swap j' k
      have hx1 := (mem_rhombusCircuit_edges_coord hd u u' j' 1).mp
        (hcommon u 1 ((mem_rhombusCircuit_edges_diag hd u u 1).mpr rfl))
      have hx2 := (mem_rhombusCircuit_edges_coord hd u u' j' σ).mp
        (hcommon u σ ((mem_rhombusCircuit_edges_diag hd u u σ).mpr rfl))
      have hv := congrFun (hx1.symm.trans hx2) k
      simp only [Pi.sub_apply, Pi.add_apply, diagStep_apply, h1s] at hv
      dsimp only [σ] at hv; exact rhombusPartialSum_swap_ne hjk (by omega)
    · rw [(mem_rhombusCircuit_edges_diag hd u u' 1).mp
        (hcommon u 1 ((mem_rhombusCircuit_edges_diag hd u u 1).mpr rfl))]

/-! ### Concrete `d = 2` hexagonal witness `hexagonRhombusPolycell` -/

private def v2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i.1 = 0 then a else b
private abbrev s01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private abbrev hC (a b : ℤ) (σ : Equiv.Perm (Fin 2)) : DirectedCircuit (rhombusGridDigraph 2) :=
  rhombusCircuit (d := 2) le_rfl (v2 a b) σ

private lemma v2_eq_iff {a₁ b₁ a₂ b₂ : ℤ} : v2 a₁ b₁ = v2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
  · simpa [v2] using congrFun h 0
  · simpa [v2] using congrFun h 1

private lemma v2_00 : v2 0 0 = (0 : Fin 2 → ℤ) := by ext i; fin_cases i <;> rfl
private lemma v2_10 : v2 1 0 = coordStep 2 0 := by ext i; fin_cases i <;> simp [v2]
private lemma v2_01 : v2 0 1 = coordStep 2 1 := by ext i; fin_cases i <;> simp [v2]
private lemma v2_11 : v2 1 1 = diagStep 2 := by ext i; fin_cases i <;> simp [v2]
private lemma v2_sub_diag (a b : ℤ) : v2 a b - diagStep 2 = v2 (a - 1) (b - 1) := by
  ext i; fin_cases i <;> simp [v2]
private lemma v2_add_c0 (a b : ℤ) : v2 a b + coordStep 2 0 = v2 (a + 1) b := by
  ext i; fin_cases i <;> simp [v2]
private lemma v2_add_c1 (a b : ℤ) : v2 a b + coordStep 2 1 = v2 a (b + 1) := by
  ext i; fin_cases i <;> simp [v2]

private lemma rhombusPartialSum2_one (σ : Equiv.Perm (Fin 2)) :
    rhombusPartialSum 2 σ 1 = coordStep 2 (σ 0) := by
  change rhombusPartialSum 2 σ (0 + 1) = _
  rw [rhombusPartialSum_succ σ (by omega), rhombusPartialSum_zero, zero_add]; rfl

private lemma hC_edges_id (a b : ℤ) :
    (hC a b 1).edges =
      {(v2 a b, v2 (a - 1) (b - 1)), (v2 (a - 1) (b - 1), v2 a (b - 1)),
       (v2 a (b - 1), v2 a b)} := by
  ext e; rw [mem_rhombusCircuit_edges_iff]
  simp only [Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Equiv.Perm.coe_one, id_eq,
    rhombusPartialSum_zero, add_zero, rhombusPartialSum2_one, mem_insert, mem_singleton,
    v2_sub_diag, v2_add_c0, v2_add_c1, sub_add_cancel]

private lemma hC_edges_swap (a b : ℤ) :
    (hC a b s01).edges =
      {(v2 a b, v2 (a - 1) (b - 1)), (v2 (a - 1) (b - 1), v2 (a - 1) b),
       (v2 (a - 1) b, v2 a b)} := by
  ext e; rw [mem_rhombusCircuit_edges_iff]
  simp only [Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right, rhombusPartialSum_zero, add_zero, rhombusPartialSum2_one,
    mem_insert, mem_singleton, v2_sub_diag, v2_add_c0, v2_add_c1, sub_add_cancel]

private lemma hc1_e : (hC 0 0 1).edges = {(v2 0 0, v2 (-1) (-1)),
    (v2 (-1) (-1), v2 0 (-1)), (v2 0 (-1), v2 0 0)} := by simpa using hC_edges_id 0 0
private lemma hc2_e : (hC 0 0 s01).edges = {(v2 0 0, v2 (-1) (-1)),
    (v2 (-1) (-1), v2 (-1) 0), (v2 (-1) 0, v2 0 0)} := by simpa using hC_edges_swap 0 0
private lemma hc3_e : (hC 1 0 s01).edges = {(v2 1 0, v2 0 (-1)),
    (v2 0 (-1), v2 0 0), (v2 0 0, v2 1 0)} := by simpa using hC_edges_swap 1 0
private lemma hc4_e : (hC 0 1 1).edges = {(v2 0 1, v2 (-1) 0),
    (v2 (-1) 0, v2 0 0), (v2 0 0, v2 0 1)} := by simpa using hC_edges_id 0 1
private lemma hc5_e : (hC 1 1 1).edges = {(v2 1 1, v2 0 0),
    (v2 0 0, v2 1 0), (v2 1 0, v2 1 1)} := by simpa using hC_edges_id 1 1
private lemma hc6_e : (hC 1 1 s01).edges = {(v2 1 1, v2 0 0),
    (v2 0 0, v2 0 1), (v2 0 1, v2 1 1)} := by simpa using hC_edges_swap 1 1

/-- The `d = 2` hexagonal rhombus polycell around the origin `(0, 0)` in `rhombusGridDigraph 2`,
composed of the `6` length-`3` rhombus circuits incident to `(0, 0)` with boundary consisting of
edges not belonging to `2! = 2` cells (`potential1.tex:915-922`). -/
def hexagonRhombusPolycell : Polycell (rhombusGridDigraph 2) :=
  let C : Finset (DirectedCircuit (rhombusGridDigraph 2)) :=
    {rhombusCircuit (d := 2) le_rfl 0 1, rhombusCircuit (d := 2) le_rfl 0 (Equiv.swap 0 1),
     rhombusCircuit (d := 2) le_rfl (coordStep 2 0) (Equiv.swap 0 1),
     rhombusCircuit (d := 2) le_rfl (coordStep 2 1) 1,
     rhombusCircuit (d := 2) le_rfl (diagStep 2) 1,
     rhombusCircuit (d := 2) le_rfl (diagStep 2) (Equiv.swap 0 1)}
  { cells := C
    boundary := (C.biUnion DirectedCircuit.edges).filter
      fun e ↦ (C.filter fun c ↦ e ∈ c.edges).card ≠ 2
    boundary_sub := Finset.filter_subset _ (C.biUnion DirectedCircuit.edges) }

lemma hexagonRhombusPolycell_cells :
    hexagonRhombusPolycell.cells =
      {rhombusCircuit (d := 2) le_rfl 0 1, rhombusCircuit (d := 2) le_rfl 0 (Equiv.swap 0 1),
       rhombusCircuit (d := 2) le_rfl (coordStep 2 0) (Equiv.swap 0 1),
       rhombusCircuit (d := 2) le_rfl (coordStep 2 1) 1,
       rhombusCircuit (d := 2) le_rfl (diagStep 2) 1,
       rhombusCircuit (d := 2) le_rfl (diagStep 2) (Equiv.swap 0 1)} := by rfl

lemma hexagonRhombusPolycell_boundary_def :
    hexagonRhombusPolycell.boundary =
      hexagonRhombusPolycell.edges.filter fun e ↦ (hexagonRhombusPolycell.tile e).card ≠ 2 := by
  simp only [Polycell.edges_def, Polycell.tile_def]; rfl

private lemma mem_hexagon_cells {c : DirectedCircuit (rhombusGridDigraph 2)} :
    c ∈ hexagonRhombusPolycell.cells ↔
      c = hC 0 0 1 ∨ c = hC 0 0 s01 ∨ c = hC 1 0 s01 ∨
      c = hC 0 1 1 ∨ c = hC 1 1 1 ∨ c = hC 1 1 s01 := by
  rw [hexagonRhombusPolycell_cells, ← v2_00, ← v2_10, ← v2_01, ← v2_11]
  simp only [mem_insert, mem_singleton]

theorem hexagon_isKRegular : hexagonRhombusPolycell.IsKRegular 3 := by
  rw [Polycell.isKRegular_def]; intro c hc
  rcases mem_hexagon_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact rhombusCircuit_length le_rfl _ _

private lemma hexagon_mem_edges {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ hexagonRhombusPolycell.edges ↔
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 0, v2 0 1) ∨
      e = (v2 0 (-1), v2 0 0) ∨ e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 1 1, v2 0 0) ∨
      e = (v2 (-1) (-1), v2 0 (-1)) ∨ e = (v2 1 0, v2 0 (-1)) ∨ e = (v2 1 0, v2 1 1) ∨
      e = (v2 0 1, v2 1 1) ∨ e = (v2 0 1, v2 (-1) 0) ∨ e = (v2 (-1) (-1), v2 (-1) 0) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ hexagonRhombusPolycell.cells ↔ c = hC 0 0 1 ∨ c = hC 0 0 s01 ∨
      c = hC 1 0 s01 ∨ c = hC 0 1 1 ∨ c = hC 1 1 1 ∨ c = hC 1 1 s01 := fun _ ↦ mem_hexagon_cells
  simp only [he, exists_eq_or_imp, exists_eq_left, hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e,
    mem_insert, mem_singleton]; tauto

private lemma hex_cell_ne {a₁ b₁ a₂ b₂ : ℤ} {σ₁ σ₂ : Equiv.Perm (Fin 2)}
    (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ (σ₁ 0).1 ≠ (σ₂ 0).1) : hC a₁ b₁ σ₁ ≠ hC a₂ b₂ σ₂ := by
  intro heq
  rcases Prod.ext_iff.mp (@rhombusCircuit_injective 2 le_rfl (v2 a₁ b₁, σ₁) (v2 a₂ b₂, σ₂) heq)
    with ⟨hx, hσ⟩
  have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; simp only [v2] at hx0 hx1
  rcases h with h | h | h
  exacts [h hx0, h hx1, h (congrArg Fin.val (Equiv.congr_fun hσ 0))]

private lemma hex_interior_witness {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (he : e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 0, v2 0 1) ∨
      e = (v2 0 (-1), v2 0 0) ∨ e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 1 1, v2 0 0)) :
    ∃ c₁ ∈ hexagonRhombusPolycell.cells, ∃ c₂ ∈ hexagonRhombusPolycell.cells,
      c₁ ≠ c₂ ∧ e ∈ c₁.edges ∧ e ∈ c₂.edges ∧
      (∀ c ∈ hexagonRhombusPolycell.cells, e ∈ c.edges → c = c₁ ∨ c = c₂) ∧
      (∀ e' ∈ c₁.edges, e' ∈ c₂.edges → e' = e) := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 6 => refine ⟨hC 1 1 1, ?_, hC 1 1 s01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 5 => refine ⟨hC 0 0 s01, ?_, hC 0 1 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 4 => refine ⟨hC 0 0 1, ?_, hC 1 0 s01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 3 => refine ⟨hC 0 1 1, ?_, hC 1 1 s01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 2 => refine ⟨hC 1 0 s01, ?_, hC 1 1 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 1 => refine ⟨hC 0 0 1, ?_, hC 0 0 s01, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact mem_hexagon_cells.mpr (by simp)
    | exact hex_cell_ne (by simp)
    | (intro c hc hce
       rcases mem_hexagon_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
         (simp only [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e, mem_insert, mem_singleton,
            Prod.mk.injEq] at hce
          first | (norm_num [v2_eq_iff] at hce; done) | (norm_num [v2_eq_iff] at hce; simp)))
    | (intro e' h1 h2
       simp only [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e, mem_insert, mem_singleton] at h1 h2
       rcases h1 with rfl | rfl | rfl <;>
         (simp only [Prod.mk.injEq] at h2
          first | (norm_num [v2_eq_iff] at h2; done) | (norm_num [v2_eq_iff] at h2; rfl)))
    | (simp only [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e, mem_insert, mem_singleton]; simp)

private lemma hexagon_mem_boundary {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ hexagonRhombusPolycell.boundary ↔
      e = (v2 (-1) (-1), v2 0 (-1)) ∨ e = (v2 1 0, v2 0 (-1)) ∨ e = (v2 1 0, v2 1 1) ∨
      e = (v2 0 1, v2 1 1) ∨ e = (v2 0 1, v2 (-1) 0) ∨ e = (v2 (-1) (-1), v2 (-1) 0) := by
  rw [hexagonRhombusPolycell_boundary_def, mem_filter]
  constructor
  · rintro ⟨he, hcard⟩
    rcases hexagon_mem_edges.mp he with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first | (subst h; simp; done) |
      (obtain ⟨c₁, h1, c₂, h2, hne, he1, he2, hu, _⟩ :=
         hex_interior_witness (e := e) (by simp [h])
       have ht : hexagonRhombusPolycell.tile e = {c₁, c₂} := by
         ext c; simp only [Polycell.mem_tile_iff, mem_insert, mem_singleton]
         exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hx ↦ hx.elim (· ▸ ⟨h1, he1⟩) (· ▸ ⟨h2, he2⟩)⟩
       exact absurd (by rw [ht, card_pair hne]) hcard)
  · intro h
    have htile (a b : ℤ) (σ : Equiv.Perm (Fin 2))
        (h0 : hC a b σ ∈ hexagonRhombusPolycell.cells) (he0 : e ∈ (hC a b σ).edges)
        (hu : ∀ c ∈ hexagonRhombusPolycell.cells, e ∈ c.edges → c = hC a b σ) :
        e ∈ hexagonRhombusPolycell.edges ∧ (hexagonRhombusPolycell.tile e).card ≠ 2 := by
      have ht : hexagonRhombusPolycell.tile e = {hC a b σ} := by
        ext c; simp only [Polycell.mem_tile_iff, mem_singleton]
        exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hc' ↦ hc' ▸ ⟨h0, he0⟩⟩
      exact ⟨(Polycell.mem_edges_iff _).mpr ⟨_, h0, he0⟩, by rw [ht, card_singleton]; decide⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 6 => refine htile 0 0 s01 (mem_hexagon_cells.mpr (by simp)) (by rw [hc2_e]; simp) ?_
    on_goal 5 => refine htile 0 1 1 (mem_hexagon_cells.mpr (by simp)) (by rw [hc4_e]; simp) ?_
    on_goal 4 => refine htile 1 1 s01 (mem_hexagon_cells.mpr (by simp)) (by rw [hc6_e]; simp) ?_
    on_goal 3 => refine htile 1 1 1 (mem_hexagon_cells.mpr (by simp)) (by rw [hc5_e]; simp) ?_
    on_goal 2 => refine htile 1 0 s01 (mem_hexagon_cells.mpr (by simp)) (by rw [hc3_e]; simp) ?_
    on_goal 1 => refine htile 0 0 1 (mem_hexagon_cells.mpr (by simp)) (by rw [hc1_e]; simp) ?_
    all_goals
      intro c hc hce
      rcases mem_hexagon_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hc1_e, hc2_e, hc3_e, hc4_e, hc5_e, hc6_e, mem_insert, mem_singleton,
           Prod.mk.injEq] at hce
         first | (norm_num [v2_eq_iff] at hce; done) | (norm_num [v2_eq_iff] at hce; rfl))

private lemma hexagon_mem_interiorEdges {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ hexagonRhombusPolycell.interiorEdges ↔
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 0, v2 0 1) ∨
      e = (v2 0 (-1), v2 0 0) ∨ e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 1 1, v2 0 0) := by
  rw [Polycell.mem_interiorEdges_iff, hexagon_mem_edges, hexagon_mem_boundary]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp [v2_eq_iff]⟩

theorem hexagon_uniqueTileEdge : hexagonRhombusPolycell.UniqueTileEdge := by
  rw [Polycell.uniqueTileEdge_def]; intro e he e' _ hcommon
  obtain ⟨c₁, hc₁, c₂, hc₂, _, he1, he2, _, huniq⟩ :=
    hex_interior_witness (hexagon_mem_interiorEdges.mp he)
  exact huniq e' (hcommon _ ((Polycell.mem_tile_iff _).mpr ⟨hc₁, he1⟩))
    (hcommon _ ((Polycell.mem_tile_iff _).mpr ⟨hc₂, he2⟩))

private lemma hexagon_mem_vertices {v : Fin 2 → ℤ} :
    v ∈ hexagonRhombusPolycell.vertices ↔
      v = v2 0 0 ∨ v = v2 (-1) (-1) ∨ v = v2 0 (-1) ∨ v = v2 1 0 ∨
      v = v2 1 1 ∨ v = v2 0 1 ∨ v = v2 (-1) 0 := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (Polycell.mem_vertices_iff _).mp hv
    obtain ⟨w, hw, _⟩ := c.existsUnique_out_edge hvc
    have he : (v, w) ∈ hexagonRhombusPolycell.edges := (Polycell.mem_edges_iff _).mpr ⟨c, hc, hw⟩
    rcases hexagon_mem_edges.mp he with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have h1 := congrArg Prod.fst h; dsimp at h1; simp [h1]
  · have fv (a b : Fin 2 → ℤ) (h : (a, b) ∈ hexagonRhombusPolycell.edges) :
        a ∈ hexagonRhombusPolycell.vertices :=
      hexagonRhombusPolycell.fst_mem_vertices_of_mem_edges h
    have sv (a b : Fin 2 → ℤ) (h : (a, b) ∈ hexagonRhombusPolycell.edges) :
        b ∈ hexagonRhombusPolycell.vertices :=
      hexagonRhombusPolycell.snd_mem_vertices_of_mem_edges h
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fv (v2 0 0) (v2 (-1) (-1)) (hexagon_mem_edges.mpr (by simp))
    · exact sv (v2 0 0) (v2 (-1) (-1)) (hexagon_mem_edges.mpr (by simp))
    · exact fv (v2 0 (-1)) (v2 0 0) (hexagon_mem_edges.mpr (by simp))
    · exact fv (v2 1 0) (v2 1 1) (hexagon_mem_edges.mpr (by simp))
    · exact sv (v2 1 0) (v2 1 1) (hexagon_mem_edges.mpr (by simp))
    · exact fv (v2 0 1) (v2 (-1) 0) (hexagon_mem_edges.mpr (by simp))
    · exact sv (v2 0 1) (v2 (-1) 0) (hexagon_mem_edges.mpr (by simp))

lemma hexagon_zero_mem_vertices : (0 : Fin 2 → ℤ) ∈ hexagonRhombusPolycell.vertices := by
  rw [← v2_00]; exact hexagon_mem_vertices.mpr (by simp)

private lemma hexagon_mem_boundaryVertices {v : Fin 2 → ℤ} :
    v ∈ hexagonRhombusPolycell.boundaryVertices ↔
      v = v2 (-1) (-1) ∨ v = v2 0 (-1) ∨ v = v2 1 0 ∨
      v = v2 1 1 ∨ v = v2 0 1 ∨ v = v2 (-1) 0 := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;>
      rcases hexagon_mem_boundary.mp he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨(v2 (-1) (-1), v2 0 (-1)), hexagon_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 (-1) (-1), v2 0 (-1)), hexagon_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨(v2 1 0, v2 1 1), hexagon_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 1 0, v2 1 1), hexagon_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨(v2 0 1, v2 (-1) 0), hexagon_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 0 1, v2 (-1) 0), hexagon_mem_boundary.mpr (by simp), Or.inr rfl⟩

theorem hexagon_isConnected : hexagonRhombusPolycell.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : hexagonRhombusPolycell.vertices := ⟨v2 0 0, hexagon_mem_vertices.mpr (by simp)⟩
  let ed (a b : Fin 2 → ℤ) (hab : (a, b) ∈ hexagonRhombusPolycell.edges) :=
    polycell_edge_reachable (rhombusGridDigraph_isOriented le_rfl) hexagonRhombusPolycell hab
  have hr : ∀ v : hexagonRhombusPolycell.vertices,
      hexagonRhombusPolycell.undirectedGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases hexagon_mem_vertices.mp hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact ed _ _ (hexagon_mem_edges.mpr (by simp))
    · exact (ed _ _ (hexagon_mem_edges.mpr (by simp))).symm
    · exact ed _ _ (hexagon_mem_edges.mpr (by simp))
    · exact (ed _ _ (hexagon_mem_edges.mpr (by simp))).symm
    · exact ed _ _ (hexagon_mem_edges.mpr (by simp))
    · exact (ed _ _ (hexagon_mem_edges.mpr (by simp))).symm
  let _ : Nonempty hexagonRhombusPolycell.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

theorem hexagon_isFull : hexagonRhombusPolycell.IsFull := by
  rw [Polycell.isFull_def]
  let r : hexagonRhombusPolycell.boundaryVertices :=
    ⟨v2 (-1) (-1), hexagon_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : Fin 2 → ℤ) (hab : (a, b) ∈ hexagonRhombusPolycell.boundary) :=
    polycell_boundary_reachable (rhombusGridDigraph_isOriented le_rfl) hexagonRhombusPolycell hab
  have b1 := bd (v2 (-1) (-1)) (v2 0 (-1)) (hexagon_mem_boundary.mpr (by simp))
  have b2 := b1.trans (bd (v2 1 0) (v2 0 (-1)) (hexagon_mem_boundary.mpr (by simp))).symm
  have b3 := b2.trans (bd (v2 1 0) (v2 1 1) (hexagon_mem_boundary.mpr (by simp)))
  have b4 := b3.trans (bd (v2 0 1) (v2 1 1) (hexagon_mem_boundary.mpr (by simp))).symm
  have b5 := b4.trans (bd (v2 0 1) (v2 (-1) 0) (hexagon_mem_boundary.mpr (by simp)))
  have hr : ∀ v : hexagonRhombusPolycell.boundaryVertices,
      hexagonRhombusPolycell.boundaryGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases hexagon_mem_boundaryVertices.mp hv with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, b1, b2, b3, b4, b5]
  let _ : Nonempty hexagonRhombusPolycell.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def hexPotential (a : ℤ) (v : Fin 2 → ℤ) : ℤ :=
  if v = v2 0 0 then -a
  else if v = v2 0 (-1) ∨ v = v2 1 1 ∨ v = v2 (-1) 0 then 1 else 0

private lemma cellFlux_of_card3 {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : V → V → ℤ) {c : DirectedCircuit D} (hlen : c.length = 3) {e₁ e₂ e₃ : V × V}
    (he : c.edges = {e₁, e₂, e₃}) :
    cellFlux C c = C e₁.1 e₁.2 + C e₂.1 e₂.2 + C e₃.1 e₃.2 := by
  have hcard : ({e₁, e₂, e₃} : Finset (V × V)).card = 3 := by rw [← he, c.card_edges, hlen]
  have h12 : e₁ ∉ ({e₂, e₃} : Finset (V × V)) := fun h ↦ by
    have := (card_insert_le e₂ {e₃}).trans (by simp : ({e₂} : Finset (V × V)).card + 1 ≤ 2)
    rw [insert_eq_of_mem h] at hcard; omega
  have h23 : e₂ ∉ ({e₃} : Finset (V × V)) := fun h ↦ by
    have := (card_insert_le e₁ {e₃}).trans (by simp : ({e₁} : Finset (V × V)).card + 1 ≤ 2)
    simp only [mem_singleton.mp h, mem_singleton, insert_eq_of_mem] at hcard; omega
  rw [cellFlux_def, he, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
    add_assoc]

theorem hexagon_isContractible : hexagonRhombusPolycell.IsContractible := by
  rw [Polycell.isContractible_def]; refine ⟨?_, ?_⟩
  · rw [Polycell.hasBalancedBoundary_def]; intro u p
    rw [Polycell.boundaryFlux_def, walkFlux_of_potential
      (hexagonRhombusPolycell.boundaryDigraph_isOriented (rhombusGridDigraph_isOriented le_rfl))
      _ (fun v ↦ hexPotential 0 v.1) _ p, sub_self]
    intro a b hab; rw [Polycell.boundaryDigraph_adj] at hab
    rcases hexagon_mem_boundary.mp hab with h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp at h1 h2; rw [h1, h2]; simp [hexPotential, v2_eq_iff])
  · intro C hCb
    refine ⟨fun hT c hc ↦ hexagonRhombusPolycell.cellFlux_eq_zero_of_isTension
      (rhombusGridDigraph_isOriented le_rfl) hT hc, fun hcells ↦ ?_⟩
    have cf {a b σ} {u₁ v₁ u₂ v₂ u₃ v₃ : Fin 2 → ℤ} (hm : hC a b σ ∈ hexagonRhombusPolycell.cells)
        (he : (hC a b σ).edges = {(u₁, v₁), (u₂, v₂), (u₃, v₃)}) :
        C u₁ v₁ + C u₂ v₂ + C u₃ v₃ = 0 :=
      (cellFlux_of_card3 C (rhombusCircuit_length le_rfl _ _) he).symm.trans (hcells _ hm)
    have hsum1 := cf (mem_hexagon_cells.mpr (by simp)) hc1_e
    have hsum2 := cf (mem_hexagon_cells.mpr (by simp)) hc2_e
    have hsum3 := cf (mem_hexagon_cells.mpr (by simp)) hc3_e
    have hsum4 := cf (mem_hexagon_cells.mpr (by simp)) hc4_e
    have hsum5 := cf (mem_hexagon_cells.mpr (by simp)) hc5_e
    have hb (u v : Fin 2 → ℤ) (h : (u, v) ∈ hexagonRhombusPolycell.boundary) : C u v = 1 :=
      hCb (u, v) h
    have hb1 := hb (v2 (-1) (-1)) (v2 0 (-1)) (hexagon_mem_boundary.mpr (by simp))
    have hb2 := hb (v2 1 0) (v2 0 (-1)) (hexagon_mem_boundary.mpr (by simp))
    have hb3 := hb (v2 1 0) (v2 1 1) (hexagon_mem_boundary.mpr (by simp))
    have hb4 := hb (v2 0 1) (v2 1 1) (hexagon_mem_boundary.mpr (by simp))
    have hb5 := hb (v2 0 1) (v2 (-1) 0) (hexagon_mem_boundary.mpr (by simp))
    have hb6 := hb (v2 (-1) (-1)) (v2 (-1) 0) (hexagon_mem_boundary.mpr (by simp))
    refine hexagonRhombusPolycell.isTension_of_potential (rhombusGridDigraph_isOriented le_rfl) C
      (fun v ↦ hexPotential (C (v2 0 0) (v2 (-1) (-1))) v.1) ?_
    intro u v huv
    rcases hexagon_mem_edges.mp huv with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have hu1 := congrArg Prod.fst h; have hv1 := congrArg Prod.snd h;
       dsimp at hu1 hv1; rw [hu1, hv1]; simp [hexPotential, v2_eq_iff]) <;> omega

private lemma hex_center_mem {c : DirectedCircuit (rhombusGridDigraph 2)}
    (hc : c ∈ hexagonRhombusPolycell.cells) : v2 0 0 ∈ c.vertices := by
  have he : ∃ e ∈ c.edges, e.1 = v2 0 0 := by
    rcases mem_hexagon_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(v2 0 0, v2 (-1) (-1)), by rw [hc1_e]; simp, rfl⟩
    · exact ⟨(v2 0 0, v2 (-1) (-1)), by rw [hc2_e]; simp, rfl⟩
    · exact ⟨(v2 0 0, v2 1 0), by rw [hc3_e]; simp, rfl⟩
    · exact ⟨(v2 0 0, v2 0 1), by rw [hc4_e]; simp, rfl⟩
    · exact ⟨(v2 0 0, v2 1 0), by rw [hc5_e]; simp, rfl⟩
    · exact ⟨(v2 0 0, v2 0 1), by rw [hc6_e]; simp, rfl⟩
  obtain ⟨e, hec, he1⟩ := he; exact he1 ▸ c.fst_mem_vertices_of_mem_edges hec

private lemma hex_out_valid :
    ({(v2 0 0, v2 (-1) (-1)), (v2 0 0, v2 1 0), (v2 0 0, v2 0 1)} :
        Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) ⊆ hexagonRhombusPolycell.interiorEdges ∧
      ∀ c ∈ hexagonRhombusPolycell.cells,
        (c.edges ∩ {(v2 0 0, v2 (-1) (-1)), (v2 0 0, v2 1 0), (v2 0 0, v2 0 1)}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hexagon_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · obtain ⟨w, hw, huniq⟩ := c.existsUnique_out_edge (hex_center_mem hc)
    refine card_inter_eq_one_of (v2 0 0, w) hw ?_ fun y hy1 hy2 ↦ ?_
    · rcases hexagon_mem_edges.mp ((Polycell.mem_edges_iff _).mpr ⟨c, hc, hw⟩) with
        h | h | h | h | h | h | h | h | h | h | h | h
      all_goals first | (have h1 := congrArg Prod.fst h; simp [v2_eq_iff] at h1; done)
                      | (rw [h]; simp)
    · have hy1' : y.1 = v2 0 0 := by
        simp only [mem_insert, mem_singleton] at hy2; rcases hy2 with rfl | rfl | rfl <;> rfl
      exact Prod.ext hy1' (huniq y.2 (by rwa [← hy1']))

private lemma hex_in_valid :
    ({(v2 0 (-1), v2 0 0), (v2 (-1) 0, v2 0 0), (v2 1 1, v2 0 0)} :
        Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) ⊆ hexagonRhombusPolycell.interiorEdges ∧
      ∀ c ∈ hexagonRhombusPolycell.cells,
        (c.edges ∩ {(v2 0 (-1), v2 0 0), (v2 (-1) 0, v2 0 0), (v2 1 1, v2 0 0)}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hexagon_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · obtain ⟨u, hu, huniq⟩ := c.existsUnique_in_edge (hex_center_mem hc)
    refine card_inter_eq_one_of (u, v2 0 0) hu ?_ fun y hy1 hy2 ↦ ?_
    · rcases hexagon_mem_edges.mp ((Polycell.mem_edges_iff _).mpr ⟨c, hc, hu⟩) with
        h | h | h | h | h | h | h | h | h | h | h | h
      all_goals first | (have h2 := congrArg Prod.snd h; simp [v2_eq_iff] at h2; done)
                      | (rw [h]; simp)
    · have hy2' : y.2 = v2 0 0 := by
        simp only [mem_insert, mem_singleton] at hy2; rcases hy2 with rfl | rfl | rfl <;> rfl
      exact Prod.ext (huniq y.1 (by rwa [← hy2'])) hy2'

/-- The outgoing-star rhombus tiling of `hexagonRhombusPolycell`. -/
noncomputable def hexTilingOut : hexagonRhombusPolycell.Tiling :=
  (hexagonRhombusPolycell.tilingEquivValidEdgeSet hexagon_uniqueTileEdge).symm
    ⟨{(v2 0 0, v2 (-1) (-1)), (v2 0 0, v2 1 0), (v2 0 0, v2 0 1)}, hex_out_valid⟩

/-- The incoming-star rhombus tiling of `hexagonRhombusPolycell`. -/
noncomputable def hexTilingIn : hexagonRhombusPolycell.Tiling :=
  (hexagonRhombusPolycell.tilingEquivValidEdgeSet hexagon_uniqueTileEdge).symm
    ⟨{(v2 0 (-1), v2 0 0), (v2 (-1) 0, v2 0 0), (v2 1 1, v2 0 0)}, hex_in_valid⟩

private lemma hexTilingOut_edges :
    hexTilingOut.tilingEdges = {(v2 0 0, v2 (-1) (-1)), (v2 0 0, v2 1 0), (v2 0 0, v2 0 1)} :=
  tilingEdges_symm_val hexagonRhombusPolycell hexagon_uniqueTileEdge _

private lemma hexTilingIn_edges :
    hexTilingIn.tilingEdges = {(v2 0 (-1), v2 0 0), (v2 (-1) 0, v2 0 0), (v2 1 1, v2 0 0)} :=
  tilingEdges_symm_val hexagonRhombusPolycell hexagon_uniqueTileEdge _

theorem hexagon_isTilable : hexagonRhombusPolycell.IsTilable := by
  rw [Polycell.isTilable_def]; exact ⟨hexTilingOut⟩

theorem hexTilingOut_ne_in : hexTilingOut ≠ hexTilingIn := by
  intro h; have heq := congrArg Polycell.Tiling.tilingEdges h
  rw [hexTilingOut_edges, hexTilingIn_edges] at heq
  have hmem : (v2 0 0, v2 (-1) (-1)) ∈
      ({(v2 0 (-1), v2 0 0), (v2 (-1) 0, v2 0 0), (v2 1 1, v2 0 0)} :
        Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) := by rw [← heq]; simp
  simp [v2_eq_iff] at hmem

/-- The center `(0, 0)` is flippable in `hexTilingOut`, and flipping around it produces
`hexTilingIn`. -/
theorem hexagon_flip_out_eq_in (ν : hexagonRhombusPolycell.boundaryVertices) :
    ∃ (hx : hexagonRhombusPolycell.IsFlippableVertex hexagon_isConnected ν 3 hexTilingOut
      ⟨0, hexagon_zero_mem_vertices⟩),
      hexagonRhombusPolycell.flipTiling (rhombusGridDigraph_isOriented le_rfl) hexagon_isKRegular
        hexagon_isContractible hexagon_uniqueTileEdge hexagon_isConnected ν hexTilingOut _ hx =
        hexTilingIn := by
  have hx0 : (0 : Fin 2 → ℤ) = v2 0 0 := v2_00.symm
  refine polycell_flip_star_eq (rhombusGridDigraph_isOriented le_rfl) hexagonRhombusPolycell
    hexagon_isKRegular hexagon_isContractible hexagon_uniqueTileEdge hexagon_isConnected ν
    hexTilingOut hexTilingIn ⟨0, hexagon_zero_mem_vertices⟩
    (by rw [hexagon_mem_boundaryVertices]; simp [hx0, v2_eq_iff]) (fun e he ↦ ?_) (fun e he ↦ ?_)
  · rw [hexTilingOut_edges]; change _ ↔ e.1 = (0 : Fin 2 → ℤ); rw [hx0]
    rcases hexagon_mem_edges.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [v2_eq_iff]
  · rw [hexTilingIn_edges]; change _ ↔ e.2 = (0 : Fin 2 → ℤ); rw [hx0]
    rcases hexagon_mem_edges.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [v2_eq_iff]

end

end Papers.arxiv_2101_08347
