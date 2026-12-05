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

public import Papers.arxiv_2101_08347.Applications
public import Papers.arxiv_2101_08347.FlipGraph
public import Papers.arxiv_2101_08347.Lattice

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Generalized Tilings with Height Functions: Domino Polyomino Counterexamples

Genuine-carrier counterexamples on domino polyominoes witnessing two statement discrepancies in
Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height Functions"*
(`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003), documented in
`Papers/arxiv-2101.08347/README.md` (`## Formalization Notes`):

- **Formalization Note #2 (`potential1.tex:486-491, 518-564`)**: `step6Polyomino` (`6`-square
  full `4`-regular contractible connected tilable polyomino) admits two tilings `step6HighTiling ≠
  step6LowTiling` both satisfying `IsLiteralMaximalTiling` (global max `3` attained only on `∂P`
  at `(0, 3)`), with `flipLe step6HighTiling step6LowTiling`, identical boundary heights, and
  `¬ IsMaximalTiling ... step6HighTiling` (`(1, 1)` is flippable), refuting the literal global-max
  equivalence and literal Lemmas 3.2/3.3 and Theorem 3.4.
- **Formalization Note #4 (`potential1.tex:673-681`)**: `rect3x2Polyomino` (`3 × 2` full
  `4`-regular contractible connected tilable polyomino) admits tilings `rect3x2T1`, `rect3x2T2`,
  `rect3x2T3` with `flipLe rect3x2T1 rect3x2T2` and `flipLe rect3x2T2 rect3x2T3` where the
  interior vertex `(1, 1)` maximizes `|φ_{T1} - φ_{T3}|` (`= 4`) yet is flippable in neither
  `rect3x2T1` nor `rect3x2T3`, refuting literal Lemma 3.6 without tie-breaking.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Shared domino grid helpers -/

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

private lemma cellFlux_of_card4 {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : V → V → ℤ) {c : DirectedCircuit D} (hlen : c.length = 4)
    {e₁ e₂ e₃ e₄ : V × V} (he : c.edges = {e₁, e₂, e₃, e₄})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    cellFlux C c = C e₁.1 e₁.2 + C e₂.1 e₂.2 + C e₃.1 e₃.2 + C e₄.1 e₄.2 := by
  have _ := hlen
  rw [cellFlux_def, he, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, add_assoc, add_assoc]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma edge_reachable_of_mem {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.edges) :
    P.undirectedGraph.Reachable ⟨a, P.fst_mem_vertices_of_mem_edges hab⟩
      ⟨b, P.snd_mem_vertices_of_mem_edges hab⟩ :=
  SimpleGraph.Adj.reachable ((P.undirectedGraph_adj _ _).mpr
    ⟨(P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)

private lemma bdry_reachable_of_mem {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.boundary) :
    P.boundaryGraph.Reachable
      ⟨a, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inl rfl⟩⟩
      ⟨b, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inr rfl⟩⟩ :=
  SimpleGraph.Adj.reachable ((P.boundaryGraph_adj _ _).mpr
    ⟨(P.boundaryDigraph_isOriented hD).isLoopless.ne_of_adj ((P.boundaryDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)

private lemma tilingEdges_symm {V : Type*} [DecidableEq V] {D : Digraph V}
    (P : Polycell D) (hu : P.UniqueTileEdge) (S : P.ValidEdgeSet) :
    ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges = S.1 := by
  have h := congrArg Subtype.val ((P.tilingEquivValidEdgeSet hu).apply_symm_apply S)
  rwa [Polycell.tilingEquivValidEdgeSet_apply_val] at h

private lemma tilingFlow_of_mem_boundary' {V : Type*} [DecidableEq V] {D : Digraph V}
    (P : Polycell D) (k : ℕ) (Q : P.Tiling) (u v : V) (h : (u, v) ∈ P.boundary) :
    P.tilingFlow k Q u v = 1 :=
  P.tilingFlow_of_mem_boundary k Q h

private lemma flip_local_eq {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (P : Polycell D) {k : ℕ} (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) (x : P.vertices)
    (hxb : x.1 ∉ P.boundaryVertices)
    (hout : ∀ e ∈ P.edges, e.1 = x.1 → e ∈ Q₁.tilingEdges)
    (hin : ∀ e ∈ P.edges, e.2 = x.1 → e ∉ Q₁.tilingEdges)
    (hQ₂ : ∀ e ∈ P.edges,
      (e.1 = x.1 → e ∉ Q₂.tilingEdges) ∧
      (e.2 = x.1 → e ∈ Q₂.tilingEdges) ∧
      (e.1 ≠ x.1 → e.2 ≠ x.1 → (e ∈ Q₂.tilingEdges ↔ e ∈ Q₁.tilingEdges))) :
    ∃ hx : P.IsFlippableVertex hconn ν k Q₁ x,
      P.flipTiling hD hk hC hu hconn ν Q₁ x hx = Q₂ := by
  have hmax : P.IsLocalMaxVertex hconn ν k Q₁ x :=
    (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q₁ x).mpr
      ⟨fun y hy ↦ P.tilingFlow_of_mem_tilingEdges k Q₁ (hout _ hy rfl),
       fun w hw ↦ P.tilingFlow_of_not_mem_tilingEdges k Q₁ hw (hin _ hw rfl)⟩
  have hflip : P.IsFlippableVertex hconn ν k Q₁ x :=
    (P.isFlippableVertex_def _ _ _ _ _).mpr ⟨hxb, hmax⟩
  refine ⟨hflip, P.tilingFlow_injective hD hk hC hu ?_⟩
  funext u v; by_cases huv : (u, v) ∈ P.edges
  · let u' : P.vertices := ⟨u, P.fst_mem_vertices_of_mem_edges huv⟩
    let v' : P.vertices := ⟨v, P.snd_mem_vertices_of_mem_edges huv⟩
    change P.tilingFlow k _ u'.1 v'.1 = P.tilingFlow k Q₂ u'.1 v'.1
    rw [P.tilingFlow_flipTiling hD hk hC hu hconn ν Q₁ x hflip huv]
    obtain ⟨h1, h2, h3⟩ := hQ₂ (u, v) huv
    by_cases hux : u' = x
    · have hu1 : u = x.1 := congrArg Subtype.val hux
      simp only [hux, ↓reduceIte]
      dsimp only [v']; rw [← hu1]
      exact (P.tilingFlow_of_not_mem_tilingEdges k Q₂ (e := (u, v)) huv (h1 hu1)).symm
    · have hu1 : u ≠ x.1 := fun h ↦ hux (Subtype.ext h)
      by_cases hvx : v' = x
      · have hv1 : v = x.1 := congrArg Subtype.val hvx
        simp only [hux, hvx, ↓reduceIte]
        dsimp only [u']; rw [← hv1]
        exact (P.tilingFlow_of_mem_tilingEdges k Q₂ (e := (u, v)) (h2 hv1)).symm
      · have hv1 : v ≠ x.1 := fun h ↦ hvx (Subtype.ext h)
        simp only [hux, hvx, ↓reduceIte]
        by_cases hm₁ : (u, v) ∈ Q₁.tilingEdges
        · have hm₂ : (u, v) ∈ Q₂.tilingEdges := (h3 hu1 hv1).mpr hm₁
          exact (P.tilingFlow_of_mem_tilingEdges k Q₁ (e := (u, v)) hm₁).trans
            (P.tilingFlow_of_mem_tilingEdges k Q₂ (e := (u, v)) hm₂).symm
        · have hm₂ : (u, v) ∉ Q₂.tilingEdges := mt (h3 hu1 hv1).mp hm₁
          exact (P.tilingFlow_of_not_mem_tilingEdges k Q₁ (e := (u, v)) huv hm₁).trans
            (P.tilingFlow_of_not_mem_tilingEdges k Q₂ (e := (u, v)) huv hm₂).symm
  · exact (P.tilingFlow_of_not_mem_edges k _ huv).trans
      (P.tilingFlow_of_not_mem_edges k _ huv).symm

/-! ### Note #2 (`step6Polyomino`): Literal global-max vs local-max maximal tilings -/

/-- The `6`-square domino polyomino `{(0,0),(1,0),(0,1),(1,1),(0,2),(-1,2)}` witnessing
Formalization Note #2 (`potential1.tex:486-491, 518-564`). -/
def step6Polyomino : Polycell dominoGridDigraph :=
  dominoPolyomino {(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (-1, 2)}

lemma step6Polyomino_def :
    step6Polyomino = dominoPolyomino {(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (-1, 2)} := by rfl

theorem step6_isKRegular : step6Polyomino.IsKRegular 4 := dominoPolyomino_isKRegular _
theorem step6_uniqueTileEdge : step6Polyomino.UniqueTileEdge := dominoPolyomino_uniqueTileEdge _

private lemma mem_step6_cells {c : DirectedCircuit dominoGridDigraph} :
    c ∈ step6Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 ∨
      c = dominoSquareCell 0 2 ∨ c = dominoSquareCell (-1) 2 := by
  rw [step6Polyomino_def, dominoPolyomino_cells]
  simp only [mem_image, mem_insert, mem_singleton]
  exact ⟨by rintro ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨(_, _), by simp, rfl⟩⟩

private lemma s6c00 : (dominoSquareCell 0 0).edges =
    {((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma s6c10 : (dominoSquareCell 1 0).edges =
    {((1, 0), (1, 1)), ((1, 1), (2, 1)), ((2, 1), (2, 0)), ((2, 0), (1, 0))} :=
  dominoSquareCell_edges_odd (by norm_num)
private lemma s6c01 : (dominoSquareCell 0 1).edges =
    {((0, 1), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (1, 1)), ((1, 1), (0, 1))} :=
  dominoSquareCell_edges_odd (by norm_num)
private lemma s6c11 : (dominoSquareCell 1 1).edges =
    {((1, 1), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (1, 2)), ((1, 2), (1, 1))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma s6c02 : (dominoSquareCell 0 2).edges =
    {((0, 2), (1, 2)), ((1, 2), (1, 3)), ((1, 3), (0, 3)), ((0, 3), (0, 2))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma s6cm12 : (dominoSquareCell (-1) 2).edges =
    {((-1, 2), (-1, 3)), ((-1, 3), (0, 3)), ((0, 3), (0, 2)), ((0, 2), (-1, 2))} :=
  dominoSquareCell_edges_odd (by norm_num)

private lemma step6_mem_edges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ step6Polyomino.edges ↔
      e = ((0, 0), (1, 0)) ∨ e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨
      e = ((0, 1), (0, 0)) ∨ e = ((1, 1), (2, 1)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 0), (1, 0)) ∨ e = ((0, 1), (0, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) ∨
      e = ((1, 2), (1, 3)) ∨ e = ((1, 3), (0, 3)) ∨ e = ((0, 3), (0, 2)) ∨
      e = ((-1, 2), (-1, 3)) ∨ e = ((-1, 3), (0, 3)) ∨ e = ((0, 2), (-1, 2)) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ step6Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 ∨
      c = dominoSquareCell 0 2 ∨ c = dominoSquareCell (-1) 2 := fun _ ↦ mem_step6_cells
  simp only [he, exists_eq_or_imp, exists_eq_left, s6c00, s6c10, s6c01, s6c11, s6c02, s6cm12,
    mem_insert, mem_singleton]; tauto

private lemma step6_mem_boundary {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ step6Polyomino.boundary ↔
      e = ((0, 0), (1, 0)) ∨ e = ((0, 1), (0, 0)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 0), (1, 0)) ∨ e = ((0, 1), (0, 2)) ∨ e = ((2, 1), (2, 2)) ∨
      e = ((2, 2), (1, 2)) ∨ e = ((1, 2), (1, 3)) ∨ e = ((1, 3), (0, 3)) ∨
      e = ((-1, 2), (-1, 3)) ∨ e = ((-1, 3), (0, 3)) ∨ e = ((0, 2), (-1, 2)) := by
  have htile : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      (step6Polyomino.tile e).card =
        (if e ∈ (dominoSquareCell 0 0).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 1 0).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 0 1).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 1 1).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 0 2).edges then 1 else 0) +
        (if e ∈ (dominoSquareCell (-1) 2).edges then 1 else 0))))) := by
    intro e
    rw [Polycell.tile_def, Finset.card_filter, step6Polyomino_def, dominoPolyomino_cells,
      Finset.sum_image (fun _ _ _ _ h ↦ dominoSquareCell_injective h),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [step6Polyomino_def, dominoPolyomino_boundary_def, mem_filter, ← step6Polyomino_def,
    step6_mem_edges, htile e, s6c00, s6c10, s6c01, s6c11, s6c02, s6cm12]
  constructor
  · rintro ⟨he, hcard⟩
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (simp; done) | (exfalso; revert hcard; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨by simp, by decide⟩

private lemma step6_mem_interiorEdges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ step6Polyomino.interiorEdges ↔
      e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨ e = ((1, 1), (2, 1)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((0, 2), (1, 2)) ∨ e = ((0, 3), (0, 2)) := by
  rw [Polycell.mem_interiorEdges_iff, step6_mem_edges, step6_mem_boundary]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

lemma step6_mem_vertices {v : ℤ × ℤ} :
    v ∈ step6Polyomino.vertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 1) ∨
      v = (0, 2) ∨ v = (1, 2) ∨ v = (2, 2) ∨ v = (-1, 2) ∨ v = (-1, 3) ∨ v = (0, 3) ∨
      v = (1, 3) := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (Polycell.mem_vertices_iff _).mp hv
    rcases mem_step6_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [DirectedCircuit.mem_vertices_iff, dominoSquareCell_verts_def] at hvc;
       split_ifs at hvc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc <;>
         rcases hvc with rfl | rfl | rfl | rfl <;> simp)
  · have fv {a b} (h : (a, b) ∈ step6Polyomino.edges) :=
      step6Polyomino.fst_mem_vertices_of_mem_edges h
    have sv {a b} (h : (a, b) ∈ step6Polyomino.edges) :=
      step6Polyomino.snd_mem_vertices_of_mem_edges h
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fv (b := (1, 0)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (0, 0)) (step6_mem_edges.mpr (by simp))
    · exact fv (b := (1, 0)) (step6_mem_edges.mpr (by simp))
    · exact fv (b := (0, 0)) (step6_mem_edges.mpr (by simp))
    · exact fv (b := (0, 1)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (1, 1)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (0, 1)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (0, 2)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (2, 1)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (0, 2)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (-1, 2)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (-1, 3)) (step6_mem_edges.mpr (by simp))
    · exact sv (a := (1, 2)) (step6_mem_edges.mpr (by simp))

lemma step6_mem_boundaryVertices {v : ℤ × ℤ} :
    v ∈ step6Polyomino.boundaryVertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (2, 1) ∨ v = (2, 2) ∨ v = (1, 2) ∨
      v = (1, 3) ∨ v = (0, 3) ∨ v = (-1, 3) ∨ v = (-1, 2) ∨ v = (0, 2) ∨ v = (0, 1) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;>
      rcases step6_mem_boundary.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨((0, 0), (1, 0)), step6_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 0), (1, 0)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 1), (2, 0)), step6_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 1), (2, 0)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 2), (1, 2)), step6_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 2), (1, 2)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((1, 2), (1, 3)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((1, 3), (0, 3)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((-1, 2), (-1, 3)), step6_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((-1, 2), (-1, 3)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((0, 1), (0, 2)), step6_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 1), (0, 2)), step6_mem_boundary.mpr (by simp), Or.inr rfl⟩

theorem step6_isConnected : step6Polyomino.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : step6Polyomino.vertices := ⟨(0, 0), step6_mem_vertices.mpr (by simp)⟩
  let ed (a b : ℤ × ℤ) (hab : (a, b) ∈ step6Polyomino.edges) :=
    edge_reachable_of_mem dominoGridDigraph_isOriented step6Polyomino hab
  have e10 := ed (0, 0) (1, 0) (step6_mem_edges.mpr (by simp))
  have e20 := e10.trans (ed (2, 0) (1, 0) (step6_mem_edges.mpr (by simp))).symm
  have e01 := (ed (0, 1) (0, 0) (step6_mem_edges.mpr (by simp))).symm
  have e11 := e10.trans (ed (1, 0) (1, 1) (step6_mem_edges.mpr (by simp)))
  have e21 := e11.trans (ed (1, 1) (2, 1) (step6_mem_edges.mpr (by simp)))
  have e02 := e01.trans (ed (0, 1) (0, 2) (step6_mem_edges.mpr (by simp)))
  have e12 := e02.trans (ed (0, 2) (1, 2) (step6_mem_edges.mpr (by simp)))
  have e22 := e21.trans (ed (2, 1) (2, 2) (step6_mem_edges.mpr (by simp)))
  have em12 := e02.trans (ed (0, 2) (-1, 2) (step6_mem_edges.mpr (by simp)))
  have em13 := em12.trans (ed (-1, 2) (-1, 3) (step6_mem_edges.mpr (by simp)))
  have e03 := em13.trans (ed (-1, 3) (0, 3) (step6_mem_edges.mpr (by simp)))
  have e13 := e12.trans (ed (1, 2) (1, 3) (step6_mem_edges.mpr (by simp)))
  have hr : ∀ v : step6Polyomino.vertices, step6Polyomino.undirectedGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases step6_mem_vertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, e10, e20, e01, e11, e21, e02, e12, e22,
      em12, em13, e03, e13]
  let _ : Nonempty step6Polyomino.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

theorem step6_isFull : step6Polyomino.IsFull := by
  rw [Polycell.isFull_def]
  let r : step6Polyomino.boundaryVertices :=
    ⟨(0, 0), step6_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : ℤ × ℤ) (hab : (a, b) ∈ step6Polyomino.boundary) :=
    bdry_reachable_of_mem dominoGridDigraph_isOriented step6Polyomino hab
  have b10 := bd (0, 0) (1, 0) (step6_mem_boundary.mpr (by simp))
  have b20 := b10.trans (bd (2, 0) (1, 0) (step6_mem_boundary.mpr (by simp))).symm
  have b21 := b20.trans (bd (2, 1) (2, 0) (step6_mem_boundary.mpr (by simp))).symm
  have b22 := b21.trans (bd (2, 1) (2, 2) (step6_mem_boundary.mpr (by simp)))
  have b12 := b22.trans (bd (2, 2) (1, 2) (step6_mem_boundary.mpr (by simp)))
  have b13 := b12.trans (bd (1, 2) (1, 3) (step6_mem_boundary.mpr (by simp)))
  have b03 := b13.trans (bd (1, 3) (0, 3) (step6_mem_boundary.mpr (by simp)))
  have bm13 := b03.trans (bd (-1, 3) (0, 3) (step6_mem_boundary.mpr (by simp))).symm
  have bm12 := bm13.trans (bd (-1, 2) (-1, 3) (step6_mem_boundary.mpr (by simp))).symm
  have b02 := bm12.trans (bd (0, 2) (-1, 2) (step6_mem_boundary.mpr (by simp))).symm
  have b01 := b02.trans (bd (0, 1) (0, 2) (step6_mem_boundary.mpr (by simp))).symm
  have hr : ∀ v : step6Polyomino.boundaryVertices,
      step6Polyomino.boundaryGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases step6_mem_boundaryVertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, b10, b20, b21, b22, b12, b13, b03, bm13, bm12,
      b02, b01]
  let _ : Nonempty step6Polyomino.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def step6Potential (a : ℤ) (v : ℤ × ℤ) : ℤ :=
  if v = (1, 1) then 1 + a
  else if v = (0, 3) then 3
  else if v = (1, 3) ∨ v = (-1, 3) then 2
  else if v = (1, 0) ∨ v = (1, 2) ∨ v = (-1, 2) then 1
  else if v = (0, 1) ∨ v = (2, 1) then -1
  else 0

theorem step6_isContractible : step6Polyomino.IsContractible := by
  rw [Polycell.isContractible_def]; refine ⟨?_, ?_⟩
  · rw [Polycell.hasBalancedBoundary_def]; intro u p
    rw [Polycell.boundaryFlux_def, walkFlux_of_potential
      (step6Polyomino.boundaryDigraph_isOriented dominoGridDigraph_isOriented)
      _ (fun v ↦ step6Potential 0 v.1) _ p, sub_self]
    intro a b hab; rw [Polycell.boundaryDigraph_adj] at hab
    rcases step6_mem_boundary.mp hab with
      h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp only at h1 h2; rw [h1, h2]; simp [step6Potential])
  · intro C hCb
    refine ⟨fun hT c hc ↦ step6Polyomino.cellFlux_eq_zero_of_isTension
      dominoGridDigraph_isOriented hT hc, fun hcells ↦ ?_⟩
    have cf {i j} {e₁ e₂ e₃ e₄} (hm : dominoSquareCell i j ∈ step6Polyomino.cells)
        (he : (dominoSquareCell i j).edges = {e₁, e₂, e₃, e₄})
        (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
        (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
        C e₁.1 e₁.2 + C e₂.1 e₂.2 + C e₃.1 e₃.2 + C e₄.1 e₄.2 = 0 :=
      (cellFlux_of_card4 C (dominoSquareCell_length i j) he h12 h13 h14 h23 h24 h34).symm.trans
        (hcells _ hm)
    have hsum00 := cf (mem_step6_cells.mpr (by simp)) s6c00
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum10 := cf (mem_step6_cells.mpr (by simp)) s6c10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum01 := cf (mem_step6_cells.mpr (by simp)) s6c01
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum11 := cf (mem_step6_cells.mpr (by simp)) s6c11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum02 := cf (mem_step6_cells.mpr (by simp)) s6c02
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsumm12 := cf (mem_step6_cells.mpr (by simp)) s6cm12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at hsum00 hsum10 hsum01 hsum11 hsum02 hsumm12
    have hb (u v : ℤ × ℤ) (h : (u, v) ∈ step6Polyomino.boundary) : C u v = 1 := hCb (u, v) h
    have hb1 := hb (0, 0) (1, 0) (step6_mem_boundary.mpr (by simp))
    have hb2 := hb (0, 1) (0, 0) (step6_mem_boundary.mpr (by simp))
    have hb3 := hb (2, 1) (2, 0) (step6_mem_boundary.mpr (by simp))
    have hb4 := hb (2, 0) (1, 0) (step6_mem_boundary.mpr (by simp))
    have hb5 := hb (0, 1) (0, 2) (step6_mem_boundary.mpr (by simp))
    have hb6 := hb (1, 2) (1, 3) (step6_mem_boundary.mpr (by simp))
    have hb7 := hb (1, 3) (0, 3) (step6_mem_boundary.mpr (by simp))
    have hb8 := hb (-1, 2) (-1, 3) (step6_mem_boundary.mpr (by simp))
    have hb9 := hb (-1, 3) (0, 3) (step6_mem_boundary.mpr (by simp))
    have hb10 := hb (0, 2) (-1, 2) (step6_mem_boundary.mpr (by simp))
    have hb11 := hb (2, 1) (2, 2) (step6_mem_boundary.mpr (by simp))
    have hb12 := hb (2, 2) (1, 2) (step6_mem_boundary.mpr (by simp))
    have hi01 : C (1, 1) (0, 1) = -1 - (1 + C (1, 0) (1, 1)) := by linarith
    have hi21 : C (1, 1) (2, 1) = -1 - (1 + C (1, 0) (1, 1)) := by linarith
    have hi1211 : C (1, 2) (1, 1) = C (1, 0) (1, 1) := by linarith
    have hi0212 : C (0, 2) (1, 2) = 1 := by linarith
    have hi0302 : C (0, 3) (0, 2) = -3 := by linarith
    refine step6Polyomino.isTension_of_potential dominoGridDigraph_isOriented C
      (fun v ↦ step6Potential (C (1, 0) (1, 1)) v.1) ?_
    intro u v huv
    rcases step6_mem_edges.mp huv with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp only at h1 h2; rw [h1, h2];
       simp [step6Potential, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12,
         hi01, hi21, hi1211, hi0212, hi0302])

private lemma step6_high_valid :
    ({((1, 1), (0, 1)), ((1, 1), (2, 1)), ((0, 3), (0, 2))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆ step6Polyomino.interiorEdges ∧
      ∀ c ∈ step6Polyomino.cells,
        (c.edges ∩ {((1, 1), (0, 1)), ((1, 1), (2, 1)), ((0, 3), (0, 2))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [step6_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases mem_step6_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s6c00]; decide
    · rw [s6c10]; decide
    · rw [s6c01]; decide
    · rw [s6c11]; decide
    · rw [s6c02]; decide
    · rw [s6cm12]; decide

private lemma step6_low_valid :
    ({((1, 0), (1, 1)), ((1, 2), (1, 1)), ((0, 3), (0, 2))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆ step6Polyomino.interiorEdges ∧
      ∀ c ∈ step6Polyomino.cells,
        (c.edges ∩ {((1, 0), (1, 1)), ((1, 2), (1, 1)), ((0, 3), (0, 2))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [step6_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases mem_step6_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s6c00]; decide
    · rw [s6c10]; decide
    · rw [s6c01]; decide
    · rw [s6c11]; decide
    · rw [s6c02]; decide
    · rw [s6cm12]; decide

/-- High tiling of `step6Polyomino` (height `2` at interior vertex `(1, 1)`, global max `3` at
boundary vertex `(0, 3)`). -/
noncomputable def step6HighTiling : step6Polyomino.Tiling :=
  (step6Polyomino.tilingEquivValidEdgeSet step6_uniqueTileEdge).symm ⟨_, step6_high_valid⟩

/-- Low tiling of `step6Polyomino` (height `-2` at interior vertex `(1, 1)`). -/
noncomputable def step6LowTiling : step6Polyomino.Tiling :=
  (step6Polyomino.tilingEquivValidEdgeSet step6_uniqueTileEdge).symm ⟨_, step6_low_valid⟩

private lemma step6HighTiling_edges :
    step6HighTiling.tilingEdges = {((1, 1), (0, 1)), ((1, 1), (2, 1)), ((0, 3), (0, 2))} :=
  tilingEdges_symm step6Polyomino step6_uniqueTileEdge _

private lemma step6LowTiling_edges :
    step6LowTiling.tilingEdges = {((1, 0), (1, 1)), ((1, 2), (1, 1)), ((0, 3), (0, 2))} :=
  tilingEdges_symm step6Polyomino step6_uniqueTileEdge _

theorem step6_isTilable : step6Polyomino.IsTilable :=
  (step6Polyomino.isTilable_def).mpr ⟨step6HighTiling⟩

theorem step6HighTiling_ne_low : step6HighTiling ≠ step6LowTiling := by
  intro h; have heq := congrArg Polycell.Tiling.tilingEdges h
  rw [step6HighTiling_edges, step6LowTiling_edges] at heq
  have hmem : ((1, 1), (0, 1)) ∈ ({((1, 0), (1, 1)), ((1, 2), (1, 1)), ((0, 3), (0, 2))} :
      Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by rw [← heq]; simp
  simp at hmem

private lemma step6_heightFn_eq (ν₀ : step6Polyomino.boundaryVertices)
    (hν₀ : ν₀.1 = (0, 0)) (a : ℤ) (Q : step6Polyomino.Tiling)
    (h11 : step6Polyomino.tilingFlow 4 Q (1, 0) (1, 1) = a)
    (h02 : step6Polyomino.tilingFlow 4 Q (0, 3) (0, 2) = -3) :
    ∀ v : step6Polyomino.vertices,
      step6Polyomino.heightFn step6_isConnected ν₀ 4 Q v = step6Potential a v.1 := by
  let ψ : step6Polyomino.vertices → ℤ := fun v ↦ step6Potential a v.1
  have hroot : ψ (step6Polyomino.boundaryToVertex ν₀) = 0 := by
    dsimp only [ψ]; rw [step6Polyomino.boundaryToVertex_val, hν₀]; simp [step6Potential]
  have hb (u v : ℤ × ℤ) (h : (u, v) ∈ step6Polyomino.boundary) :
      step6Polyomino.tilingFlow 4 Q u v = 1 :=
    tilingFlow_of_mem_boundary' step6Polyomino 4 Q u v h
  have hb1 := hb (0, 0) (1, 0) (step6_mem_boundary.mpr (by simp))
  have hb2 := hb (0, 1) (0, 0) (step6_mem_boundary.mpr (by simp))
  have hb3 := hb (2, 1) (2, 0) (step6_mem_boundary.mpr (by simp))
  have hb4 := hb (2, 0) (1, 0) (step6_mem_boundary.mpr (by simp))
  have hb5 := hb (0, 1) (0, 2) (step6_mem_boundary.mpr (by simp))
  have hb6 := hb (1, 2) (1, 3) (step6_mem_boundary.mpr (by simp))
  have hb7 := hb (1, 3) (0, 3) (step6_mem_boundary.mpr (by simp))
  have hb8 := hb (-1, 2) (-1, 3) (step6_mem_boundary.mpr (by simp))
  have hb9 := hb (-1, 3) (0, 3) (step6_mem_boundary.mpr (by simp))
  have hb10 := hb (0, 2) (-1, 2) (step6_mem_boundary.mpr (by simp))
  have hb11 := hb (2, 1) (2, 2) (step6_mem_boundary.mpr (by simp))
  have hb12 := hb (2, 2) (1, 2) (step6_mem_boundary.mpr (by simp))
  have h01 : step6Polyomino.tilingFlow 4 Q (1, 1) (0, 1) = -1 - (1 + a) := by
    have hc := step6Polyomino.cellFlux_tilingFlow_eq_zero step6_isKRegular step6_uniqueTileEdge Q
      (c := dominoSquareCell 0 0) (mem_step6_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (step6Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 0 0)
      s6c00 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb1 hb2; linarith
  have h12 : step6Polyomino.tilingFlow 4 Q (0, 2) (1, 2) = 1 := by
    have hc := step6Polyomino.cellFlux_tilingFlow_eq_zero step6_isKRegular step6_uniqueTileEdge Q
      (c := dominoSquareCell 0 2) (mem_step6_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (step6Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 0 2)
      s6c02 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb6 hb7; linarith
  have h1211 : step6Polyomino.tilingFlow 4 Q (1, 2) (1, 1) = a := by
    have hc := step6Polyomino.cellFlux_tilingFlow_eq_zero step6_isKRegular step6_uniqueTileEdge Q
      (c := dominoSquareCell 0 1) (mem_step6_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (step6Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 0 1)
      s6c01 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb5; linarith
  have h21 : step6Polyomino.tilingFlow 4 Q (1, 1) (2, 1) = -1 - (1 + a) := by
    have hc := step6Polyomino.cellFlux_tilingFlow_eq_zero step6_isKRegular step6_uniqueTileEdge Q
      (c := dominoSquareCell 1 0) (mem_step6_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (step6Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 1 0)
      s6c10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb3 hb4; linarith
  have hgrad : ∀ u v : step6Polyomino.vertices, (u.1, v.1) ∈ step6Polyomino.edges →
      step6Polyomino.tilingFlow 4 Q u.1 v.1 = ψ v - ψ u := by
    intro u v huv
    rcases step6_mem_edges.mp huv with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have hu1 := congrArg Prod.fst h; have hv1 := congrArg Prod.snd h;
       dsimp only at hu1 hv1; dsimp only [ψ]; rw [hu1, hv1];
       simp [step6Potential, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12,
         h11, h01, h21, h1211, h12, h02])
  rw [Polycell.heightFn_def]
  exact congrFun (step6Polyomino.potential_eq_of_gradient dominoGridDigraph_isOriented
    step6_isConnected ν₀ _ ψ hroot hgrad)

/-- **Formalization Note #2 disproof (`potential1.tex:486-491, 518-564`)**: `step6Polyomino` is a
full, connected, `4`-regular, contractible, tilable domino polyomino satisfying `UniqueTileEdge`,
yet `step6HighTiling ≠ step6LowTiling` both satisfy `IsLiteralMaximalTiling` (global max `3` only
at boundary `(0, 3)`), satisfy `flipLe step6HighTiling step6LowTiling`, agree on `∂P`, and
`step6HighTiling` is not maximal (`(1, 1)` is flippable), refuting `IsLiteralMaximalTiling →
IsMaximalTiling` as well as literal Lemmas 3.2, 3.3, and Theorem 3.4. -/
theorem step6_literalMaximalTiling_counterexample :
    let ν₀ : step6Polyomino.boundaryVertices := ⟨(0, 0), step6_mem_boundaryVertices.mpr (by simp)⟩
    step6Polyomino.IsKRegular 4 ∧ step6Polyomino.UniqueTileEdge ∧ step6Polyomino.IsConnected ∧
    step6Polyomino.IsFull ∧ step6Polyomino.IsContractible ∧ step6Polyomino.IsTilable ∧
    step6Polyomino.IsLiteralMaximalTiling step6_isConnected ν₀ 4 step6HighTiling ∧
    step6Polyomino.IsLiteralMaximalTiling step6_isConnected ν₀ 4 step6LowTiling ∧
    ¬ step6Polyomino.IsMaximalTiling step6_isConnected ν₀ 4 step6HighTiling ∧
    step6Polyomino.flipLe dominoGridDigraph_isOriented step6_isKRegular step6_isContractible
      step6_uniqueTileEdge step6_isConnected ν₀ step6HighTiling step6LowTiling ∧
    (∀ b : step6Polyomino.boundaryVertices,
      step6Polyomino.heightFn step6_isConnected ν₀ 4 step6HighTiling
        (step6Polyomino.boundaryToVertex b) =
      step6Polyomino.heightFn step6_isConnected ν₀ 4 step6LowTiling
        (step6Polyomino.boundaryToVertex b)) ∧
    step6HighTiling ≠ step6LowTiling := by
  intro ν₀
  have h11_H : step6Polyomino.tilingFlow 4 step6HighTiling (1, 0) (1, 1) = 1 :=
    step6Polyomino.tilingFlow_of_not_mem_tilingEdges 4 step6HighTiling (e := ((1, 0), (1, 1)))
      (step6_mem_edges.mpr (by simp)) (by rw [step6HighTiling_edges]; simp)
  have h02_H : step6Polyomino.tilingFlow 4 step6HighTiling (0, 3) (0, 2) = -3 :=
    step6Polyomino.tilingFlow_of_mem_tilingEdges 4 step6HighTiling (e := ((0, 3), (0, 2)))
      (by rw [step6HighTiling_edges]; simp)
  have h11_L : step6Polyomino.tilingFlow 4 step6LowTiling (1, 0) (1, 1) = -3 :=
    step6Polyomino.tilingFlow_of_mem_tilingEdges 4 step6LowTiling (e := ((1, 0), (1, 1)))
      (by rw [step6LowTiling_edges]; simp)
  have h02_L : step6Polyomino.tilingFlow 4 step6LowTiling (0, 3) (0, 2) = -3 :=
    step6Polyomino.tilingFlow_of_mem_tilingEdges 4 step6LowTiling (e := ((0, 3), (0, 2)))
      (by rw [step6LowTiling_edges]; simp)
  have hφH := step6_heightFn_eq ν₀ rfl 1 step6HighTiling h11_H h02_H
  have hφL := step6_heightFn_eq ν₀ rfl (-3) step6LowTiling h11_L h02_L
  have hlitH : step6Polyomino.IsLiteralMaximalTiling step6_isConnected ν₀ 4 step6HighTiling := by
    rw [Polycell.isLiteralMaximalTiling_def]
    intro x hx
    have h03 := hx ⟨(0, 3), step6_mem_vertices.mpr (by simp)⟩
    rw [hφH x, hφH ⟨(0, 3), _⟩] at h03
    have h11 : x.1 ≠ (1, 1) := fun h ↦ by simp [h, step6Potential] at h03
    rcases step6_mem_vertices.mp x.2 with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | exact absurd h h11 | (rw [h]; exact step6_mem_boundaryVertices.mpr (by simp))
  have hlitL : step6Polyomino.IsLiteralMaximalTiling step6_isConnected ν₀ 4 step6LowTiling := by
    rw [Polycell.isLiteralMaximalTiling_def]
    intro x hx
    have h03 := hx ⟨(0, 3), step6_mem_vertices.mpr (by simp)⟩
    rw [hφL x, hφL ⟨(0, 3), _⟩] at h03
    have h11 : x.1 ≠ (1, 1) := fun h ↦ by simp [h, step6Potential] at h03
    rcases step6_mem_vertices.mp x.2 with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | exact absurd h h11 | (rw [h]; exact step6_mem_boundaryVertices.mpr (by simp))
  have hflip_step : ∃ hx, step6Polyomino.flipTiling dominoGridDigraph_isOriented step6_isKRegular
      step6_isContractible step6_uniqueTileEdge step6_isConnected ν₀ step6HighTiling
      ⟨(1, 1), step6_mem_vertices.mpr (by simp)⟩ hx = step6LowTiling := by
    refine flip_local_eq dominoGridDigraph_isOriented step6Polyomino step6_isKRegular
      step6_isContractible step6_uniqueTileEdge step6_isConnected ν₀ step6HighTiling
      step6LowTiling ⟨(1, 1), step6_mem_vertices.mpr (by simp)⟩
      (by rw [step6_mem_boundaryVertices]; simp)
      (fun e he h1 ↦ ?_) (fun e he h2 ↦ ?_) (fun e he ↦ ?_)
    · rw [step6HighTiling_edges]; simp only [mem_insert, mem_singleton]
      rcases step6_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h1
    · rw [step6HighTiling_edges]; simp only [mem_insert, mem_singleton]
      rcases step6_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h2
    · rw [step6HighTiling_edges, step6LowTiling_edges]; simp only [mem_insert, mem_singleton]
      rcases step6_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  obtain ⟨hx11, hflip_eq⟩ := hflip_step
  have hle : step6Polyomino.flipLe dominoGridDigraph_isOriented step6_isKRegular
      step6_isContractible step6_uniqueTileEdge step6_isConnected ν₀ step6HighTiling
      step6LowTiling := by
    rw [Polycell.flipLe_def]
    exact Relation.ReflTransGen.single
      ((step6Polyomino.flipGraph_adj dominoGridDigraph_isOriented step6_isKRegular
        step6_isContractible step6_uniqueTileEdge step6_isConnected ν₀ _ _).mpr
        ⟨_, hx11, hflip_eq.symm⟩)
  exact ⟨step6_isKRegular, step6_uniqueTileEdge, step6_isConnected, step6_isFull,
    step6_isContractible, step6_isTilable, hlitH, hlitL,
    fun hm ↦ (Polycell.isMaximalTiling_def _ _ _ _ _).mp hm _ hx11, hle,
    step6Polyomino.heightFn_boundary_eq_of_isFull dominoGridDigraph_isOriented step6_isKRegular
      step6_isContractible step6_uniqueTileEdge step6_isConnected step6_isFull ν₀
      step6HighTiling step6LowTiling,
    step6HighTiling_ne_low⟩

/-! ### Note #4 (`rect3x2Polyomino`): Literal Lemma 3.6 without tie-breaking -/

/-- The `3 × 2` rectangle domino polyomino `{(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)}` witnessing
Formalization Note #4 (`potential1.tex:673-681`). -/
def rect3x2Polyomino : Polycell dominoGridDigraph :=
  dominoPolyomino {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}

lemma rect3x2Polyomino_def :
    rect3x2Polyomino = dominoPolyomino {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)} := by rfl

theorem rect3x2_isKRegular : rect3x2Polyomino.IsKRegular 4 := dominoPolyomino_isKRegular _
theorem rect3x2_uniqueTileEdge : rect3x2Polyomino.UniqueTileEdge := dominoPolyomino_uniqueTileEdge _

private lemma mem_rect3x2_cells {c : DirectedCircuit dominoGridDigraph} :
    c ∈ rect3x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨ c = dominoSquareCell 2 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 ∨ c = dominoSquareCell 2 1 := by
  rw [rect3x2Polyomino_def, dominoPolyomino_cells]
  simp only [mem_image, mem_insert, mem_singleton]
  exact ⟨by rintro ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp,
    by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨(_, _), by simp, rfl⟩⟩

private lemma r32c00 : (dominoSquareCell 0 0).edges =
    {((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 0))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma r32c10 : (dominoSquareCell 1 0).edges =
    {((1, 0), (1, 1)), ((1, 1), (2, 1)), ((2, 1), (2, 0)), ((2, 0), (1, 0))} :=
  dominoSquareCell_edges_odd (by norm_num)
private lemma r32c20 : (dominoSquareCell 2 0).edges =
    {((2, 0), (3, 0)), ((3, 0), (3, 1)), ((3, 1), (2, 1)), ((2, 1), (2, 0))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma r32c01 : (dominoSquareCell 0 1).edges =
    {((0, 1), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (1, 1)), ((1, 1), (0, 1))} :=
  dominoSquareCell_edges_odd (by norm_num)
private lemma r32c11 : (dominoSquareCell 1 1).edges =
    {((1, 1), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (1, 2)), ((1, 2), (1, 1))} :=
  dominoSquareCell_edges_even (by norm_num)
private lemma r32c21 : (dominoSquareCell 2 1).edges =
    {((2, 1), (2, 2)), ((2, 2), (3, 2)), ((3, 2), (3, 1)), ((3, 1), (2, 1))} :=
  dominoSquareCell_edges_odd (by norm_num)

private lemma rect3x2_mem_edges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ rect3x2Polyomino.edges ↔
      e = ((0, 0), (1, 0)) ∨ e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨
      e = ((0, 1), (0, 0)) ∨ e = ((1, 1), (2, 1)) ∨ e = ((2, 1), (2, 0)) ∨
      e = ((2, 0), (1, 0)) ∨ e = ((2, 0), (3, 0)) ∨ e = ((3, 0), (3, 1)) ∨
      e = ((3, 1), (2, 1)) ∨ e = ((0, 1), (0, 2)) ∨ e = ((0, 2), (1, 2)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((2, 1), (2, 2)) ∨ e = ((2, 2), (1, 2)) ∨
      e = ((2, 2), (3, 2)) ∨ e = ((3, 2), (3, 1)) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ rect3x2Polyomino.cells ↔
      c = dominoSquareCell 0 0 ∨ c = dominoSquareCell 1 0 ∨ c = dominoSquareCell 2 0 ∨
      c = dominoSquareCell 0 1 ∨ c = dominoSquareCell 1 1 ∨ c = dominoSquareCell 2 1 :=
    fun _ ↦ mem_rect3x2_cells
  simp only [he, exists_eq_or_imp, exists_eq_left, r32c00, r32c10, r32c20, r32c01, r32c11, r32c21,
    mem_insert, mem_singleton]; tauto

private lemma rect3x2_mem_boundary {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ rect3x2Polyomino.boundary ↔
      e = ((0, 0), (1, 0)) ∨ e = ((0, 1), (0, 0)) ∨ e = ((2, 0), (1, 0)) ∨
      e = ((2, 0), (3, 0)) ∨ e = ((3, 0), (3, 1)) ∨ e = ((0, 1), (0, 2)) ∨
      e = ((0, 2), (1, 2)) ∨ e = ((2, 2), (1, 2)) ∨ e = ((2, 2), (3, 2)) ∨
      e = ((3, 2), (3, 1)) := by
  have htile : ∀ e : (ℤ × ℤ) × (ℤ × ℤ),
      (rect3x2Polyomino.tile e).card =
        (if e ∈ (dominoSquareCell 0 0).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 1 0).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 2 0).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 0 1).edges then 1 else 0) +
        ((if e ∈ (dominoSquareCell 1 1).edges then 1 else 0) +
        (if e ∈ (dominoSquareCell 2 1).edges then 1 else 0))))) := by
    intro e
    rw [Polycell.tile_def, Finset.card_filter, rect3x2Polyomino_def, dominoPolyomino_cells,
      Finset.sum_image (fun _ _ _ _ h ↦ dominoSquareCell_injective h),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [rect3x2Polyomino_def, dominoPolyomino_boundary_def, mem_filter, ← rect3x2Polyomino_def,
    rect3x2_mem_edges, htile e, r32c00, r32c10, r32c20, r32c01, r32c11, r32c21]
  constructor
  · rintro ⟨he, hcard⟩
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (simp; done) | (exfalso; revert hcard; decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨by simp, by decide⟩

private lemma rect3x2_mem_interiorEdges {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ rect3x2Polyomino.interiorEdges ↔
      e = ((1, 0), (1, 1)) ∨ e = ((1, 1), (0, 1)) ∨ e = ((1, 1), (2, 1)) ∨
      e = ((1, 2), (1, 1)) ∨ e = ((2, 1), (2, 0)) ∨ e = ((2, 1), (2, 2)) ∨
      e = ((3, 1), (2, 1)) := by
  rw [Polycell.mem_interiorEdges_iff, rect3x2_mem_edges, rect3x2_mem_boundary]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

lemma rect3x2_mem_vertices {v : ℤ × ℤ} :
    v ∈ rect3x2Polyomino.vertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (3, 0) ∨ v = (3, 1) ∨ v = (3, 2) ∨
      v = (2, 2) ∨ v = (1, 2) ∨ v = (0, 2) ∨ v = (0, 1) ∨ v = (1, 1) ∨ v = (2, 1) := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (Polycell.mem_vertices_iff _).mp hv
    rcases mem_rect3x2_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [DirectedCircuit.mem_vertices_iff, dominoSquareCell_verts_def] at hvc;
       split_ifs at hvc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc <;>
         rcases hvc with rfl | rfl | rfl | rfl <;> simp)
  · have fv {a b} (h : (a, b) ∈ rect3x2Polyomino.edges) :=
      rect3x2Polyomino.fst_mem_vertices_of_mem_edges h
    have sv {a b} (h : (a, b) ∈ rect3x2Polyomino.edges) :=
      rect3x2Polyomino.snd_mem_vertices_of_mem_edges h
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fv (b := (1, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact fv (b := (1, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (2, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (3, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (2, 2)) (rect3x2_mem_edges.mpr (by simp))
    · exact fv (b := (1, 2)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 2)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (0, 1)) (rect3x2_mem_edges.mpr (by simp))
    · exact fv (b := (0, 0)) (rect3x2_mem_edges.mpr (by simp))
    · exact fv (b := (0, 1)) (rect3x2_mem_edges.mpr (by simp))
    · exact sv (a := (1, 1)) (rect3x2_mem_edges.mpr (by simp))

lemma rect3x2_mem_boundaryVertices {v : ℤ × ℤ} :
    v ∈ rect3x2Polyomino.boundaryVertices ↔
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) ∨ v = (3, 0) ∨ v = (3, 1) ∨
      v = (3, 2) ∨ v = (2, 2) ∨ v = (1, 2) ∨ v = (0, 2) ∨ v = (0, 1) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;>
      rcases rect3x2_mem_boundary.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨((0, 0), (1, 0)), rect3x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((0, 0), (1, 0)), rect3x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((2, 0), (3, 0)), rect3x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 0), (3, 0)), rect3x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((3, 2), (3, 1)), rect3x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((3, 2), (3, 1)), rect3x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 2), (1, 2)), rect3x2_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨((2, 2), (1, 2)), rect3x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((0, 1), (0, 2)), rect3x2_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨((0, 1), (0, 2)), rect3x2_mem_boundary.mpr (by simp), Or.inl rfl⟩

theorem rect3x2_isConnected : rect3x2Polyomino.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : rect3x2Polyomino.vertices := ⟨(0, 0), rect3x2_mem_vertices.mpr (by simp)⟩
  let ed (a b : ℤ × ℤ) (hab : (a, b) ∈ rect3x2Polyomino.edges) :=
    edge_reachable_of_mem dominoGridDigraph_isOriented rect3x2Polyomino hab
  have e10 := ed (0, 0) (1, 0) (rect3x2_mem_edges.mpr (by simp))
  have e20 := e10.trans (ed (2, 0) (1, 0) (rect3x2_mem_edges.mpr (by simp))).symm
  have e30 := e20.trans (ed (2, 0) (3, 0) (rect3x2_mem_edges.mpr (by simp)))
  have e31 := e30.trans (ed (3, 0) (3, 1) (rect3x2_mem_edges.mpr (by simp)))
  have e32 := e31.trans (ed (3, 2) (3, 1) (rect3x2_mem_edges.mpr (by simp))).symm
  have e22 := e32.trans (ed (2, 2) (3, 2) (rect3x2_mem_edges.mpr (by simp))).symm
  have e12 := e22.trans (ed (2, 2) (1, 2) (rect3x2_mem_edges.mpr (by simp)))
  have e02 := e12.trans (ed (0, 2) (1, 2) (rect3x2_mem_edges.mpr (by simp))).symm
  have e01 := (ed (0, 1) (0, 0) (rect3x2_mem_edges.mpr (by simp))).symm
  have e11 := e10.trans (ed (1, 0) (1, 1) (rect3x2_mem_edges.mpr (by simp)))
  have e21 := e11.trans (ed (1, 1) (2, 1) (rect3x2_mem_edges.mpr (by simp)))
  have hr : ∀ v : rect3x2Polyomino.vertices, rect3x2Polyomino.undirectedGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases rect3x2_mem_vertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, e10, e20, e30, e31, e32, e22, e12, e02, e01, e11, e21]
  let _ : Nonempty rect3x2Polyomino.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

theorem rect3x2_isFull : rect3x2Polyomino.IsFull := by
  rw [Polycell.isFull_def]
  let r : rect3x2Polyomino.boundaryVertices :=
    ⟨(0, 0), rect3x2_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : ℤ × ℤ) (hab : (a, b) ∈ rect3x2Polyomino.boundary) :=
    bdry_reachable_of_mem dominoGridDigraph_isOriented rect3x2Polyomino hab
  have b10 := bd (0, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))
  have b20 := b10.trans (bd (2, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))).symm
  have b30 := b20.trans (bd (2, 0) (3, 0) (rect3x2_mem_boundary.mpr (by simp)))
  have b31 := b30.trans (bd (3, 0) (3, 1) (rect3x2_mem_boundary.mpr (by simp)))
  have b32 := b31.trans (bd (3, 2) (3, 1) (rect3x2_mem_boundary.mpr (by simp))).symm
  have b22 := b32.trans (bd (2, 2) (3, 2) (rect3x2_mem_boundary.mpr (by simp))).symm
  have b12 := b22.trans (bd (2, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp)))
  have b02 := b12.trans (bd (0, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp))).symm
  have b01 := (bd (0, 1) (0, 0) (rect3x2_mem_boundary.mpr (by simp))).symm
  have hr : ∀ v : rect3x2Polyomino.boundaryVertices,
      rect3x2Polyomino.boundaryGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases rect3x2_mem_boundaryVertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, b10, b20, b30, b31, b32, b22, b12, b02, b01]
  let _ : Nonempty rect3x2Polyomino.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private def rect3x2Potential (a b : ℤ) (v : ℤ × ℤ) : ℤ :=
  if v = (1, 1) then a
  else if v = (2, 1) then b
  else if v = (3, 1) then 2
  else if v = (1, 0) ∨ v = (3, 0) ∨ v = (3, 2) ∨ v = (1, 2) then 1
  else if v = (0, 1) then -1
  else 0

theorem rect3x2_isContractible : rect3x2Polyomino.IsContractible := by
  rw [Polycell.isContractible_def]; refine ⟨?_, ?_⟩
  · rw [Polycell.hasBalancedBoundary_def]; intro u p
    rw [Polycell.boundaryFlux_def, walkFlux_of_potential
      (rect3x2Polyomino.boundaryDigraph_isOriented dominoGridDigraph_isOriented)
      _ (fun v ↦ rect3x2Potential 0 0 v.1) _ p, sub_self]
    intro a b hab; rw [Polycell.boundaryDigraph_adj] at hab
    rcases rect3x2_mem_boundary.mp hab with h | h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp only at h1 h2; rw [h1, h2]; simp [rect3x2Potential])
  · intro C hCb
    refine ⟨fun hT c hc ↦ rect3x2Polyomino.cellFlux_eq_zero_of_isTension
      dominoGridDigraph_isOriented hT hc, fun hcells ↦ ?_⟩
    have cf {i j} {e₁ e₂ e₃ e₄} (hm : dominoSquareCell i j ∈ rect3x2Polyomino.cells)
        (he : (dominoSquareCell i j).edges = {e₁, e₂, e₃, e₄})
        (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
        (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
        C e₁.1 e₁.2 + C e₂.1 e₂.2 + C e₃.1 e₃.2 + C e₄.1 e₄.2 = 0 :=
      (cellFlux_of_card4 C (dominoSquareCell_length i j) he h12 h13 h14 h23 h24 h34).symm.trans
        (hcells _ hm)
    have hsum00 := cf (mem_rect3x2_cells.mpr (by simp)) r32c00
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum10 := cf (mem_rect3x2_cells.mpr (by simp)) r32c10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum20 := cf (mem_rect3x2_cells.mpr (by simp)) r32c20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum01 := cf (mem_rect3x2_cells.mpr (by simp)) r32c01
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum11 := cf (mem_rect3x2_cells.mpr (by simp)) r32c11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsum21 := cf (mem_rect3x2_cells.mpr (by simp)) r32c21
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at hsum00 hsum10 hsum20 hsum01 hsum11 hsum21
    have hb (u v : ℤ × ℤ) (h : (u, v) ∈ rect3x2Polyomino.boundary) : C u v = 1 := hCb (u, v) h
    have hb1 := hb (0, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))
    have hb2 := hb (0, 1) (0, 0) (rect3x2_mem_boundary.mpr (by simp))
    have hb3 := hb (2, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))
    have hb4 := hb (2, 0) (3, 0) (rect3x2_mem_boundary.mpr (by simp))
    have hb5 := hb (3, 0) (3, 1) (rect3x2_mem_boundary.mpr (by simp))
    have hb6 := hb (0, 1) (0, 2) (rect3x2_mem_boundary.mpr (by simp))
    have hb7 := hb (0, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp))
    have hb8 := hb (2, 2) (3, 2) (rect3x2_mem_boundary.mpr (by simp))
    have hb9 := hb (3, 2) (3, 1) (rect3x2_mem_boundary.mpr (by simp))
    have hb10 := hb (2, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp))
    have hi01 : C (1, 1) (0, 1) = -1 - (1 + C (1, 0) (1, 1)) := by linarith
    have hi1211 : C (1, 2) (1, 1) = C (1, 0) (1, 1) := by linarith
    have hi1121 : C (1, 1) (2, 1) = -C (2, 1) (2, 0) - (1 + C (1, 0) (1, 1)) := by linarith
    have hi3121 : C (3, 1) (2, 1) = -C (2, 1) (2, 0) - 2 := by linarith
    have hi2122 : C (2, 1) (2, 2) = C (2, 1) (2, 0) := by linarith
    refine rect3x2Polyomino.isTension_of_potential dominoGridDigraph_isOriented C
      (fun v ↦ rect3x2Potential (1 + C (1, 0) (1, 1)) (- C (2, 1) (2, 0)) v.1) ?_
    intro u v huv
    rcases rect3x2_mem_edges.mp huv with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h;
       dsimp only at h1 h2; rw [h1, h2];
       simp [rect3x2Potential, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10,
         hi01, hi1211, hi1121, hi3121, hi2122])

private lemma rect3x2_t1_valid :
    ({((1, 1), (0, 1)), ((2, 1), (2, 0)), ((2, 1), (2, 2))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆ rect3x2Polyomino.interiorEdges ∧
      ∀ c ∈ rect3x2Polyomino.cells,
        (c.edges ∩ {((1, 1), (0, 1)), ((2, 1), (2, 0)), ((2, 1), (2, 2))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [rect3x2_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases mem_rect3x2_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r32c00]; decide
    · rw [r32c10]; decide
    · rw [r32c20]; decide
    · rw [r32c01]; decide
    · rw [r32c11]; decide
    · rw [r32c21]; decide

private lemma rect3x2_t2_valid :
    ({((1, 1), (0, 1)), ((1, 1), (2, 1)), ((3, 1), (2, 1))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆ rect3x2Polyomino.interiorEdges ∧
      ∀ c ∈ rect3x2Polyomino.cells,
        (c.edges ∩ {((1, 1), (0, 1)), ((1, 1), (2, 1)), ((3, 1), (2, 1))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [rect3x2_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases mem_rect3x2_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r32c00]; decide
    · rw [r32c10]; decide
    · rw [r32c20]; decide
    · rw [r32c01]; decide
    · rw [r32c11]; decide
    · rw [r32c21]; decide

private lemma rect3x2_t3_valid :
    ({((1, 0), (1, 1)), ((1, 2), (1, 1)), ((3, 1), (2, 1))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) ⊆ rect3x2Polyomino.interiorEdges ∧
      ∀ c ∈ rect3x2Polyomino.cells,
        (c.edges ∩ {((1, 0), (1, 1)), ((1, 2), (1, 1)), ((3, 1), (2, 1))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [rect3x2_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases mem_rect3x2_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r32c00]; decide
    · rw [r32c10]; decide
    · rw [r32c20]; decide
    · rw [r32c01]; decide
    · rw [r32c11]; decide
    · rw [r32c21]; decide

/-- First tiling `rect3x2T1` (`(φ(1,1), φ(2,1)) = (2, 3)`). -/
noncomputable def rect3x2T1 : rect3x2Polyomino.Tiling :=
  (rect3x2Polyomino.tilingEquivValidEdgeSet rect3x2_uniqueTileEdge).symm ⟨_, rect3x2_t1_valid⟩

/-- Second tiling `rect3x2T2` (`(φ(1,1), φ(2,1)) = (2, -1)`), obtained from `T1` by flipping
`(2, 1)`. -/
noncomputable def rect3x2T2 : rect3x2Polyomino.Tiling :=
  (rect3x2Polyomino.tilingEquivValidEdgeSet rect3x2_uniqueTileEdge).symm ⟨_, rect3x2_t2_valid⟩

/-- Third tiling `rect3x2T3` (`(φ(1,1), φ(2,1)) = (-2, -1)`), obtained from `T2` by flipping
`(1, 1)`. -/
noncomputable def rect3x2T3 : rect3x2Polyomino.Tiling :=
  (rect3x2Polyomino.tilingEquivValidEdgeSet rect3x2_uniqueTileEdge).symm ⟨_, rect3x2_t3_valid⟩

private lemma rect3x2T1_edges :
    rect3x2T1.tilingEdges = {((1, 1), (0, 1)), ((2, 1), (2, 0)), ((2, 1), (2, 2))} :=
  tilingEdges_symm rect3x2Polyomino rect3x2_uniqueTileEdge _
private lemma rect3x2T2_edges :
    rect3x2T2.tilingEdges = {((1, 1), (0, 1)), ((1, 1), (2, 1)), ((3, 1), (2, 1))} :=
  tilingEdges_symm rect3x2Polyomino rect3x2_uniqueTileEdge _
private lemma rect3x2T3_edges :
    rect3x2T3.tilingEdges = {((1, 0), (1, 1)), ((1, 2), (1, 1)), ((3, 1), (2, 1))} :=
  tilingEdges_symm rect3x2Polyomino rect3x2_uniqueTileEdge _

theorem rect3x2_isTilable : rect3x2Polyomino.IsTilable :=
  (rect3x2Polyomino.isTilable_def).mpr ⟨rect3x2T1⟩

private lemma rect3x2_heightFn_eq (ν₀ : rect3x2Polyomino.boundaryVertices)
    (hν₀ : ν₀.1 = (0, 0)) (a b : ℤ) (Q : rect3x2Polyomino.Tiling)
    (h11 : rect3x2Polyomino.tilingFlow 4 Q (1, 0) (1, 1) = a - 1)
    (h21 : rect3x2Polyomino.tilingFlow 4 Q (2, 1) (2, 0) = -b) :
    ∀ v : rect3x2Polyomino.vertices,
      rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 Q v = rect3x2Potential a b v.1 := by
  let ψ : rect3x2Polyomino.vertices → ℤ := fun v ↦ rect3x2Potential a b v.1
  have hroot : ψ (rect3x2Polyomino.boundaryToVertex ν₀) = 0 := by
    dsimp only [ψ]; rw [rect3x2Polyomino.boundaryToVertex_val, hν₀]; simp [rect3x2Potential]
  have hb (u v : ℤ × ℤ) (h : (u, v) ∈ rect3x2Polyomino.boundary) :
      rect3x2Polyomino.tilingFlow 4 Q u v = 1 :=
    tilingFlow_of_mem_boundary' rect3x2Polyomino 4 Q u v h
  have hb1 := hb (0, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))
  have hb2 := hb (0, 1) (0, 0) (rect3x2_mem_boundary.mpr (by simp))
  have hb3 := hb (2, 0) (1, 0) (rect3x2_mem_boundary.mpr (by simp))
  have hb4 := hb (2, 0) (3, 0) (rect3x2_mem_boundary.mpr (by simp))
  have hb5 := hb (3, 0) (3, 1) (rect3x2_mem_boundary.mpr (by simp))
  have hb6 := hb (0, 1) (0, 2) (rect3x2_mem_boundary.mpr (by simp))
  have hb7 := hb (0, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp))
  have hb8 := hb (2, 2) (3, 2) (rect3x2_mem_boundary.mpr (by simp))
  have hb9 := hb (3, 2) (3, 1) (rect3x2_mem_boundary.mpr (by simp))
  have hb10 := hb (2, 2) (1, 2) (rect3x2_mem_boundary.mpr (by simp))
  have h01 : rect3x2Polyomino.tilingFlow 4 Q (1, 1) (0, 1) = -1 - a := by
    have hc := rect3x2Polyomino.cellFlux_tilingFlow_eq_zero rect3x2_isKRegular
      rect3x2_uniqueTileEdge Q (c := dominoSquareCell 0 0) (mem_rect3x2_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (rect3x2Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 0 0)
      r32c00 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb1 hb2; linarith
  have h12 : rect3x2Polyomino.tilingFlow 4 Q (1, 2) (1, 1) = a - 1 := by
    have hc := rect3x2Polyomino.cellFlux_tilingFlow_eq_zero rect3x2_isKRegular
      rect3x2_uniqueTileEdge Q (c := dominoSquareCell 0 1) (mem_rect3x2_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (rect3x2Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 0 1)
      r32c01 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb6 hb7; linarith
  have h31 : rect3x2Polyomino.tilingFlow 4 Q (3, 1) (2, 1) = b - 2 := by
    have hc := rect3x2Polyomino.cellFlux_tilingFlow_eq_zero rect3x2_isKRegular
      rect3x2_uniqueTileEdge Q (c := dominoSquareCell 2 0) (mem_rect3x2_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (rect3x2Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 2 0)
      r32c20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb4 hb5; linarith
  have h22 : rect3x2Polyomino.tilingFlow 4 Q (2, 1) (2, 2) = -b := by
    have hc := rect3x2Polyomino.cellFlux_tilingFlow_eq_zero rect3x2_isKRegular
      rect3x2_uniqueTileEdge Q (c := dominoSquareCell 2 1) (mem_rect3x2_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (rect3x2Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 2 1)
      r32c21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb8 hb9; linarith
  have hmid : rect3x2Polyomino.tilingFlow 4 Q (1, 1) (2, 1) = b - a := by
    have hc := rect3x2Polyomino.cellFlux_tilingFlow_eq_zero rect3x2_isKRegular
      rect3x2_uniqueTileEdge Q (c := dominoSquareCell 1 0) (mem_rect3x2_cells.mpr (by simp))
    have h4 := cellFlux_of_card4 (rect3x2Polyomino.tilingFlow 4 Q) (dominoSquareCell_length 1 0)
      r32c10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h4 hb3; linarith
  have hgrad : ∀ u v : rect3x2Polyomino.vertices, (u.1, v.1) ∈ rect3x2Polyomino.edges →
      rect3x2Polyomino.tilingFlow 4 Q u.1 v.1 = ψ v - ψ u := by
    intro u v huv
    rcases rect3x2_mem_edges.mp huv with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (have hu1 := congrArg Prod.fst h; have hv1 := congrArg Prod.snd h;
       dsimp only at hu1 hv1; dsimp only [ψ]; rw [hu1, hv1];
       simp [rect3x2Potential, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10,
         h11, h01, h12, h21, h31, h22, hmid])
  rw [Polycell.heightFn_def]
  exact congrFun (rect3x2Polyomino.potential_eq_of_gradient dominoGridDigraph_isOriented
    rect3x2_isConnected ν₀ _ ψ hroot hgrad)

/-- **Formalization Note #4 disproof (`potential1.tex:673-681`)**: `rect3x2Polyomino` is a full,
connected, `4`-regular, contractible, tilable domino polyomino satisfying `UniqueTileEdge`,
`rect3x2T1` and `rect3x2T3` lie in the same flip component (`flipLe rect3x2T1 rect3x2T2` and
`flipLe rect3x2T2 rect3x2T3`), and vertex `(1, 1)` maximizes `|φ_{T1}(x) - φ_{T3}(x)|` (`= 4`),
yet `(1, 1)` is flippable in neither `rect3x2T1` nor `rect3x2T3`. -/
theorem rect3x2_literalMaxDiff_counterexample :
    let ν₀ : rect3x2Polyomino.boundaryVertices :=
      ⟨(0, 0), rect3x2_mem_boundaryVertices.mpr (by simp)⟩
    let x₁₁ : rect3x2Polyomino.vertices := ⟨(1, 1), rect3x2_mem_vertices.mpr (by simp)⟩
    rect3x2Polyomino.IsKRegular 4 ∧ rect3x2Polyomino.UniqueTileEdge ∧ rect3x2Polyomino.IsConnected ∧
    rect3x2Polyomino.IsFull ∧ rect3x2Polyomino.IsContractible ∧ rect3x2Polyomino.IsTilable ∧
    rect3x2Polyomino.flipLe dominoGridDigraph_isOriented rect3x2_isKRegular rect3x2_isContractible
      rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T1 rect3x2T2 ∧
    rect3x2Polyomino.flipLe dominoGridDigraph_isOriented rect3x2_isKRegular rect3x2_isContractible
      rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T2 rect3x2T3 ∧
    (∀ x : rect3x2Polyomino.vertices,
      |rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T1 x -
        rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T3 x| ≤
      |rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T1 x₁₁ -
        rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T3 x₁₁|) ∧
    ¬ rect3x2Polyomino.IsFlippableVertex rect3x2_isConnected ν₀ 4 rect3x2T1 x₁₁ ∧
    ¬ rect3x2Polyomino.IsFlippableVertex rect3x2_isConnected ν₀ 4 rect3x2T3 x₁₁ := by
  intro ν₀ x₁₁
  have hs1 : ∃ hx, rect3x2Polyomino.flipTiling dominoGridDigraph_isOriented rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T1
      ⟨(2, 1), rect3x2_mem_vertices.mpr (by simp)⟩ hx = rect3x2T2 := by
    refine flip_local_eq dominoGridDigraph_isOriented rect3x2Polyomino rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T1 rect3x2T2
      ⟨(2, 1), rect3x2_mem_vertices.mpr (by simp)⟩ (by rw [rect3x2_mem_boundaryVertices]; simp)
      (fun e he h1 ↦ ?_) (fun e he h2 ↦ ?_) (fun e he ↦ ?_)
    · rw [rect3x2T1_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h1
    · rw [rect3x2T1_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h2
    · rw [rect3x2T1_edges, rect3x2T2_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  have hs2 : ∃ hx, rect3x2Polyomino.flipTiling dominoGridDigraph_isOriented rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T2
      ⟨(1, 1), rect3x2_mem_vertices.mpr (by simp)⟩ hx = rect3x2T3 := by
    refine flip_local_eq dominoGridDigraph_isOriented rect3x2Polyomino rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T2 rect3x2T3
      ⟨(1, 1), rect3x2_mem_vertices.mpr (by simp)⟩ (by rw [rect3x2_mem_boundaryVertices]; simp)
      (fun e he h1 ↦ ?_) (fun e he h2 ↦ ?_) (fun e he ↦ ?_)
    · rw [rect3x2T2_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h1
    · rw [rect3x2T2_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp; done) | simp at h2
    · rw [rect3x2T2_edges, rect3x2T3_edges]; simp only [mem_insert, mem_singleton]
      rcases rect3x2_mem_edges.mp he with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp
  obtain ⟨hx21, heq12⟩ := hs1
  obtain ⟨hx11, heq23⟩ := hs2
  have hle12 : rect3x2Polyomino.flipLe dominoGridDigraph_isOriented rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T1 rect3x2T2 := by
    rw [Polycell.flipLe_def]
    exact Relation.ReflTransGen.single
      ((rect3x2Polyomino.flipGraph_adj dominoGridDigraph_isOriented rect3x2_isKRegular
        rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ _ _).mpr
        ⟨_, hx21, heq12.symm⟩)
  have hle23 : rect3x2Polyomino.flipLe dominoGridDigraph_isOriented rect3x2_isKRegular
      rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ rect3x2T2 rect3x2T3 := by
    rw [Polycell.flipLe_def]
    exact Relation.ReflTransGen.single
      ((rect3x2Polyomino.flipGraph_adj dominoGridDigraph_isOriented rect3x2_isKRegular
        rect3x2_isContractible rect3x2_uniqueTileEdge rect3x2_isConnected ν₀ _ _).mpr
        ⟨_, hx11, heq23.symm⟩)
  have hφ1 := rect3x2_heightFn_eq ν₀ rfl 2 3 rect3x2T1
    (by have h := rect3x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 rect3x2T1
          (e := ((1, 0), (1, 1))) (rect3x2_mem_edges.mpr (by simp))
          (by rw [rect3x2T1_edges]; simp); dsimp only at h; omega)
    (by have h := rect3x2Polyomino.tilingFlow_of_mem_tilingEdges 4 rect3x2T1
          (e := ((2, 1), (2, 0))) (by rw [rect3x2T1_edges]; simp); dsimp only at h; omega)
  have hφ3 := rect3x2_heightFn_eq ν₀ rfl (-2) (-1) rect3x2T3
    (by have h := rect3x2Polyomino.tilingFlow_of_mem_tilingEdges 4 rect3x2T3
          (e := ((1, 0), (1, 1))) (by rw [rect3x2T3_edges]; simp); dsimp only at h; omega)
    (by have h := rect3x2Polyomino.tilingFlow_of_not_mem_tilingEdges 4 rect3x2T3
          (e := ((2, 1), (2, 0))) (rect3x2_mem_edges.mpr (by simp))
          (by rw [rect3x2T3_edges]; simp); dsimp only at h; omega)
  have hmax_diff : ∀ x : rect3x2Polyomino.vertices,
      |rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T1 x -
        rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T3 x| ≤
      |rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T1 x₁₁ -
        rect3x2Polyomino.heightFn rect3x2_isConnected ν₀ 4 rect3x2T3 x₁₁| := by
    intro x; rw [hφ1 x, hφ3 x, hφ1 x₁₁, hφ3 x₁₁]
    rcases rect3x2_mem_vertices.mp x.2 with
      h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [x₁₁, h, rect3x2Potential]
  have hnf1 : ¬ rect3x2Polyomino.IsFlippableVertex rect3x2_isConnected ν₀ 4 rect3x2T1 x₁₁ := by
    intro h
    rw [Polycell.isFlippableVertex_def, Polycell.isLocalMaxVertex_def] at h
    have hadj : rect3x2Polyomino.undirectedGraph.Adj x₁₁
        ⟨(2, 1), rect3x2_mem_vertices.mpr (by simp)⟩ :=
      (rect3x2Polyomino.undirectedGraph_adj _ _).mpr
        ⟨by simp [x₁₁], Or.inl (rect3x2_mem_edges.mpr (by simp [x₁₁]))⟩
    have hlt := h.2 _ hadj
    rw [hφ1 x₁₁, hφ1 ⟨(2, 1), _⟩] at hlt
    simp [x₁₁, rect3x2Potential] at hlt
  have hnf3 : ¬ rect3x2Polyomino.IsFlippableVertex rect3x2_isConnected ν₀ 4 rect3x2T3 x₁₁ := by
    intro h
    rw [Polycell.isFlippableVertex_def, Polycell.isLocalMaxVertex_def] at h
    have hadj : rect3x2Polyomino.undirectedGraph.Adj x₁₁
        ⟨(1, 0), rect3x2_mem_vertices.mpr (by simp)⟩ :=
      (rect3x2Polyomino.undirectedGraph_adj _ _).mpr
        ⟨by simp [x₁₁], Or.inr (rect3x2_mem_edges.mpr (by simp [x₁₁]))⟩
    have hlt := h.2 _ hadj
    rw [hφ3 x₁₁, hφ3 ⟨(1, 0), _⟩] at hlt
    simp [x₁₁, rect3x2Potential] at hlt
  exact ⟨rect3x2_isKRegular, rect3x2_uniqueTileEdge, rect3x2_isConnected, rect3x2_isFull,
    rect3x2_isContractible, rect3x2_isTilable, hle12, hle23, hmax_diff, hnf1, hnf3⟩

end

end Papers.arxiv_2101_08347
