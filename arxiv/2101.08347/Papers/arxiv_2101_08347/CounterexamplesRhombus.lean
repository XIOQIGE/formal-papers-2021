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

public import Papers.arxiv_2101_08347.Zonotopes
public import Papers.arxiv_2101_08347.FlipGraph
public import Papers.arxiv_2101_08347.Lattice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Generalized Tilings with Height Functions: Prism & Rhombus Counterexamples

Genuine-carrier counterexamples witnessing Formalization Note #5 (`potential1.tex:738-741`) and
Formalization Note #7 (`potential1.tex:924-925`) in Olivier Bodini and Matthieu Latapy,
*"Generalized Tilings with Height Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1,
2003), documented in `Papers/arxiv-2101.08347/README.md` (`## Formalization Notes`):

- **Formalization Note #5 (`potential1.tex:738-741`)**: `prismPolycell` on `Fin 8` (a lateral
  square-prism band of four `4`-cycles) satisfies `IsKRegular 4`, `UniqueTileEdge`, `IsConnected`,
  `IsContractible`, and `IsTilable`, yet fails `IsFull` (its boundary splits into two
  disconnected `4`-cycles `{0,1,2,3}` and `{4,5,6,7}`) and admits two distinct un-flippable
  tilings `prismQ1 ≠ prismQ2`, so `flipLe` induces no `Lattice` on `prismPolycell.Tiling` for any
  distinguished boundary vertex `ν₀` (`prism_nonfull_not_lattice_counterexample`).
- **Formalization Note #7 (`potential1.tex:924-925`)**: Both `singleTriangleRhombusPolycell` (a
  single `3`-cycle of `rhombusGridDigraph 2`) and `pinchedTilableRhombusPolycell` (six `3`-cycles
  paired into three rhombi around a triangular hole) are full, connected, `3`-regular rhombus
  polycells satisfying `UniqueTileEdge` (with `pinchedTilableRhombusPolycell` also tilable), yet
  fail `HasBalancedBoundary` and `IsContractible`
  (`singleTriangle_full_not_contractible_counterexample`,
  `pinchedTilable_full_not_contractible_counterexample`).
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Shared private helpers -/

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

private lemma cellFlux_of_card4 {V : Type*} [DecidableEq V] {D : Digraph V}
    (C : V → V → ℤ) {e₁ e₂ e₃ e₄ : V × V} {c : DirectedCircuit D}
    (he : c.edges = {e₁, e₂, e₃, e₄})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    cellFlux C c = C e₁.1 e₁.2 + C e₂.1 e₂.2 + C e₃.1 e₃.2 + C e₄.1 e₄.2 := by
  rw [cellFlux_def, he, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, add_assoc, add_assoc]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma edge_reach {V : Type*} [DecidableEq V] {D : Digraph V} (hD : D.IsOriented)
    (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.edges) :
    P.undirectedGraph.Reachable ⟨a, P.fst_mem_vertices_of_mem_edges hab⟩
      ⟨b, P.snd_mem_vertices_of_mem_edges hab⟩ :=
  SimpleGraph.Adj.reachable ((P.undirectedGraph_adj _ _).mpr
    ⟨(P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)

private lemma bdry_reach {V : Type*} [DecidableEq V] {D : Digraph V} (hD : D.IsOriented)
    (P : Polycell D) {a b : V} (hab : (a, b) ∈ P.boundary) :
    P.boundaryGraph.Reachable
      ⟨a, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inl rfl⟩⟩
      ⟨b, (P.mem_boundaryVertices_iff).mpr ⟨(a, b), hab, Or.inr rfl⟩⟩ :=
  SimpleGraph.Adj.reachable ((P.boundaryGraph_adj _ _).mpr
    ⟨(P.boundaryDigraph_isOriented hD).isLoopless.ne_of_adj ((P.boundaryDigraph_adj _ _).mpr hab),
      Or.inl hab⟩)

private lemma tilingEdges_symm_val' {V : Type*} [DecidableEq V] {D : Digraph V}
    (P : Polycell D) (hu : P.UniqueTileEdge) (S : P.ValidEdgeSet) :
    ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges = S.1 := by
  have h := congrArg Subtype.val ((P.tilingEquivValidEdgeSet hu).apply_symm_apply S)
  rwa [Polycell.tilingEquivValidEdgeSet_apply_val] at h

private lemma card_inter_eq_one {α : Type*} [DecidableEq α] {A B : Finset α} (x : α)
    (hxA : x ∈ A) (hxB : x ∈ B) (huniq : ∀ y ∈ A, y ∈ B → y = x) : (A ∩ B).card = 1 := by
  have : A ∩ B = {x} := by
    ext y; simp only [mem_inter, mem_singleton]
    exact ⟨fun ⟨ha, hb⟩ ↦ huniq y ha hb, fun hy ↦ hy ▸ ⟨hxA, hxB⟩⟩
  rw [this, card_singleton]

/-! ### Note #5 (`prismPolycell`): Theorem 3.8 without `P.IsFull` -/

/-- Directed arc set of `prismDigraph` on `Fin 8`. -/
def prismArcs : Finset (Fin 8 × Fin 8) :=
  {(0, 1), (1, 5), (5, 4), (4, 0),
   (5, 6), (6, 2), (2, 1),
   (3, 7), (7, 6), (2, 3),
   (0, 3), (7, 4)}

/-- Oriented digraph on `Fin 8` forming the `1`-skeleton of an open square-prism lateral band
witnessing Formalization Note #5 (`potential1.tex:738-741`). -/
def prismDigraph : Digraph (Fin 8) where
  Adj u v := (u, v) ∈ prismArcs

/-- Characterization of adjacency in `prismDigraph`. -/
@[simp] lemma prismDigraph_adj (u v : Fin 8) :
    prismDigraph.Adj u v ↔ (u, v) ∈ prismArcs := by rfl

/-- `prismDigraph` is oriented (asymmetric). -/
theorem prismDigraph_isOriented : prismDigraph.IsOriented := by
  intro u v huv hvu
  rw [prismDigraph_adj] at huv hvu
  revert u v huv hvu
  decide

private def prismC0 : DirectedCircuit prismDigraph where
  verts := [0, 1, 5, 4]
  nonempty := by decide
  nodup := by decide
  adj_next := by intro i; fin_cases i <;> simp [prismDigraph_adj, prismArcs]

private def prismC1 : DirectedCircuit prismDigraph where
  verts := [1, 5, 6, 2]
  nonempty := by decide
  nodup := by decide
  adj_next := by intro i; fin_cases i <;> simp [prismDigraph_adj, prismArcs]

private def prismC2 : DirectedCircuit prismDigraph where
  verts := [3, 7, 6, 2]
  nonempty := by decide
  nodup := by decide
  adj_next := by intro i; fin_cases i <;> simp [prismDigraph_adj, prismArcs]

private def prismC3 : DirectedCircuit prismDigraph where
  verts := [4, 0, 3, 7]
  nonempty := by decide
  nodup := by decide
  adj_next := by intro i; fin_cases i <;> simp [prismDigraph_adj, prismArcs]

private lemma prism_circuit_edges4 (c : DirectedCircuit prismDigraph) {a₀ a₁ a₂ a₃ : Fin 8}
    (hv : c.verts = [a₀, a₁, a₂, a₃]) :
    c.edges = {(a₀, a₁), (a₁, a₂), (a₂, a₃), (a₃, a₀)} := by
  ext e; rw [DirectedCircuit.mem_edges_iff]; simp only [mem_insert, mem_singleton]
  have hlen : c.verts.length = 4 := by rw [hv]; rfl
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
    interval_cases k <;> simp [hv]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp [hv]⟩
    · exact ⟨⟨1, by omega⟩, by simp [hv]⟩
    · exact ⟨⟨2, by omega⟩, by simp [hv]⟩
    · exact ⟨⟨3, by omega⟩, by simp [hv]⟩

private lemma prismC0_edges : prismC0.edges = {(0, 1), (1, 5), (5, 4), (4, 0)} :=
  prism_circuit_edges4 prismC0 rfl
private lemma prismC1_edges : prismC1.edges = {(1, 5), (5, 6), (6, 2), (2, 1)} :=
  prism_circuit_edges4 prismC1 rfl
private lemma prismC2_edges : prismC2.edges = {(3, 7), (7, 6), (6, 2), (2, 3)} :=
  prism_circuit_edges4 prismC2 rfl
private lemma prismC3_edges : prismC3.edges = {(4, 0), (0, 3), (3, 7), (7, 4)} :=
  prism_circuit_edges4 prismC3 rfl

private lemma prism_verts_ne {c₁ c₂ : DirectedCircuit prismDigraph}
    (h : c₁.verts ≠ c₂.verts) : c₁ ≠ c₂ :=
  fun heq ↦ h (congrArg DirectedCircuit.verts heq)

/-- The open square-prism polycell on `Fin 8`, consisting of four lateral `4`-cycles with natural
boundary consisting of edges lying in a single cell (`potential1.tex:738-741`). -/
def prismPolycell : Polycell prismDigraph :=
  let C : Finset (DirectedCircuit prismDigraph) := {prismC0, prismC1, prismC2, prismC3}
  { cells := C
    boundary := (C.biUnion DirectedCircuit.edges).filter
      fun e ↦ (C.filter fun c ↦ e ∈ c.edges).card = 1
    boundary_sub := Finset.filter_subset _ (C.biUnion DirectedCircuit.edges) }

private lemma prism_cells_eq :
    prismPolycell.cells = {prismC0, prismC1, prismC2, prismC3} := by rfl

private lemma prism_mem_cells {c : DirectedCircuit prismDigraph} :
    c ∈ prismPolycell.cells ↔ c = prismC0 ∨ c = prismC1 ∨ c = prismC2 ∨ c = prismC3 := by
  rw [prism_cells_eq]; simp only [mem_insert, mem_singleton]

/-- `prismPolycell` is `4`-regular. -/
theorem prism_isKRegular : prismPolycell.IsKRegular 4 := by
  rw [Polycell.isKRegular_def]; intro c hc
  rcases prism_mem_cells.mp hc with rfl | rfl | rfl | rfl <;> rfl

private lemma prism_edges_eq : prismPolycell.edges = prismArcs := by
  rw [Polycell.edges_def, prism_cells_eq]
  ext ⟨u, v⟩; simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp,
    exists_eq_left, prismC0_edges, prismC1_edges, prismC2_edges, prismC3_edges]
  revert u v; decide

private lemma prism_mem_edges {e : Fin 8 × Fin 8} : e ∈ prismPolycell.edges ↔ e ∈ prismArcs := by
  rw [prism_edges_eq]

private lemma prism_boundary_eq :
    prismPolycell.boundary =
      {(0, 1), (2, 1), (2, 3), (0, 3), (5, 4), (5, 6), (7, 6), (7, 4)} := by
  have hbdef : prismPolycell.boundary =
      prismPolycell.edges.filter fun e ↦ (prismPolycell.tile e).card = 1 := by
    simp only [Polycell.edges_def, Polycell.tile_def]; rfl
  rw [hbdef, prism_edges_eq]
  ext ⟨u, v⟩
  rw [mem_filter]
  have htile : ∀ x y : Fin 8, (prismPolycell.tile (x, y)).card =
      ((if (x, y) ∈ prismC0.edges then 1 else 0) +
       (if (x, y) ∈ prismC1.edges then 1 else 0) +
       (if (x, y) ∈ prismC2.edges then 1 else 0) +
       (if (x, y) ∈ prismC3.edges then 1 else 0)) := by
    intro x y
    rw [Polycell.tile_def, prism_cells_eq]
    have h01 : prismC0 ≠ prismC1 := prism_verts_ne (by decide)
    have h02 : prismC0 ≠ prismC2 := prism_verts_ne (by decide)
    have h03 : prismC0 ≠ prismC3 := prism_verts_ne (by decide)
    have h12 : prismC1 ≠ prismC2 := prism_verts_ne (by decide)
    have h13 : prismC1 ≠ prismC3 := prism_verts_ne (by decide)
    have h23 : prismC2 ≠ prismC3 := prism_verts_ne (by decide)
    simp only [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [h01, h02, h03, h12, h13, h23]
  rw [htile u v, prismC0_edges, prismC1_edges, prismC2_edges, prismC3_edges]
  revert u v
  decide

private lemma prism_mem_boundary {e : Fin 8 × Fin 8} :
    e ∈ prismPolycell.boundary ↔
      e ∈ ({(0, 1), (2, 1), (2, 3), (0, 3), (5, 4), (5, 6), (7, 6), (7, 4)} :
        Finset (Fin 8 × Fin 8)) := by
  rw [prism_boundary_eq]

private lemma prism_interiorEdges_eq :
    prismPolycell.interiorEdges = {(1, 5), (6, 2), (3, 7), (4, 0)} := by
  rw [Polycell.interiorEdges_def, prism_edges_eq, prism_boundary_eq]
  ext ⟨u, v⟩; revert u v; decide

private lemma prism_mem_interiorEdges {e : Fin 8 × Fin 8} :
    e ∈ prismPolycell.interiorEdges ↔
      e = (1, 5) ∨ e = (6, 2) ∨ e = (3, 7) ∨ e = (4, 0) := by
  rw [prism_interiorEdges_eq]; simp only [mem_insert, mem_singleton]

private lemma prism_mem_vertices (v : Fin 8) : v ∈ prismPolycell.vertices := by
  rw [Polycell.mem_vertices_iff, prism_cells_eq]
  simp only [mem_insert, mem_singleton, DirectedCircuit.mem_vertices_iff,
    exists_eq_or_imp, exists_eq_left]
  fin_cases v <;> decide

private lemma prism_mem_boundaryVertices (v : Fin 8) : v ∈ prismPolycell.boundaryVertices := by
  rw [Polycell.mem_boundaryVertices_iff, prism_boundary_eq]
  fin_cases v <;> decide

/-- `prismPolycell` satisfies `UniqueTileEdge`. -/
theorem prism_uniqueTileEdge : prismPolycell.UniqueTileEdge := by
  rw [Polycell.uniqueTileEdge_def]
  intro e he e' he' hcommon
  rcases prism_mem_interiorEdges.mp he with rfl | rfl | rfl | rfl
  · have h1 := hcommon prismC0 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inl rfl), by rw [prismC0_edges]; simp⟩)
    have h2 := hcommon prismC1 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inl rfl)), by rw [prismC1_edges]; simp⟩)
    rw [prismC0_edges] at h1; rw [prismC1_edges] at h2
    clear he' hcommon
    rcases e' with ⟨a, b⟩; revert a b h1 h2; decide
  · have h1 := hcommon prismC1 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inl rfl)), by rw [prismC1_edges]; simp⟩)
    have h2 := hcommon prismC2 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inr (Or.inl rfl))), by rw [prismC2_edges]; simp⟩)
    rw [prismC1_edges] at h1; rw [prismC2_edges] at h2
    clear he' hcommon
    rcases e' with ⟨a, b⟩; revert a b h1 h2; decide
  · have h1 := hcommon prismC2 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inr (Or.inl rfl))), by rw [prismC2_edges]; simp⟩)
    have h2 := hcommon prismC3 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inr (Or.inr rfl))), by rw [prismC3_edges]; simp⟩)
    rw [prismC2_edges] at h1; rw [prismC3_edges] at h2
    clear he' hcommon
    rcases e' with ⟨a, b⟩; revert a b h1 h2; decide
  · have h1 := hcommon prismC3 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inr (Or.inr (Or.inr rfl))), by rw [prismC3_edges]; simp⟩)
    have h2 := hcommon prismC0 ((Polycell.mem_tile_iff _).mpr
      ⟨prism_mem_cells.mpr (Or.inl rfl), by rw [prismC0_edges]; simp⟩)
    rw [prismC3_edges] at h1; rw [prismC0_edges] at h2
    clear he' hcommon
    rcases e' with ⟨a, b⟩; revert a b h1 h2; decide

/-- `prismPolycell` is connected. -/
theorem prism_isConnected : prismPolycell.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : prismPolycell.vertices := ⟨0, prism_mem_vertices 0⟩
  let ed (a b : Fin 8) (hab : (a, b) ∈ prismPolycell.edges) :=
    edge_reach prismDigraph_isOriented prismPolycell hab
  have e1 := ed 0 1 (prism_mem_edges.mpr (by decide))
  have e2 := e1.trans (ed 2 1 (prism_mem_edges.mpr (by decide))).symm
  have e3 := ed 0 3 (prism_mem_edges.mpr (by decide))
  have e4 := (ed 4 0 (prism_mem_edges.mpr (by decide))).symm
  have e5 := e1.trans (ed 1 5 (prism_mem_edges.mpr (by decide)))
  have e6 := e5.trans (ed 5 6 (prism_mem_edges.mpr (by decide)))
  have e7 := e3.trans (ed 3 7 (prism_mem_edges.mpr (by decide)))
  have hr : ∀ v : prismPolycell.vertices, prismPolycell.undirectedGraph.Reachable r v := by
    rintro ⟨v, _⟩
    fin_cases v
    exacts [SimpleGraph.Reachable.refl _, e1, e2, e3, e4, e5, e6, e7]
  let _ : Nonempty prismPolycell.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- `prismPolycell` is NOT full (`∂P̄` splits into `{0,1,2,3}` and `{4,5,6,7}`). -/
theorem prism_not_isFull : ¬ prismPolycell.IsFull := by
  intro hfull
  rw [Polycell.isFull_def] at hfull
  have hreach := hfull.preconnected
    ⟨0, prism_mem_boundaryVertices 0⟩ ⟨4, prism_mem_boundaryVertices 4⟩
  obtain ⟨w⟩ := hreach
  have hinv : ∀ {u v : prismPolycell.boundaryVertices},
      prismPolycell.boundaryGraph.Walk u v → (u.1.1 < 4 ↔ v.1.1 < 4) := by
    intro u v w
    induction w with
    | nil => exact Iff.rfl
    | @cons a b c hadj _ ih =>
      have hab : a.1.1 < 4 ↔ b.1.1 < 4 := by
        obtain ⟨_, hmem⟩ := (prismPolycell.boundaryGraph_adj a b).mp hadj
        rcases hmem with h1 | h2
        · rw [prism_mem_boundary] at h1
          have : ∀ x y : Fin 8, (x, y) ∈ ({(0, 1), (2, 1), (2, 3), (0, 3), (5, 4), (5, 6),
              (7, 6), (7, 4)} : Finset (Fin 8 × Fin 8)) → (x.1 < 4 ↔ y.1 < 4) := by decide
          exact this a.1 b.1 h1
        · rw [prism_mem_boundary] at h2
          have : ∀ x y : Fin 8, (x, y) ∈ ({(0, 1), (2, 1), (2, 3), (0, 3), (5, 4), (5, 6),
              (7, 6), (7, 4)} : Finset (Fin 8 × Fin 8)) → (y.1 < 4 ↔ x.1 < 4) := by decide
          exact this b.1 a.1 h2
      exact hab.trans ih
  have h04 := hinv w
  revert h04; decide

private def prismPotential (a : ℤ) (v : Fin 8) : ℤ :=
  if v = 0 ∨ v = 2 then 0
  else if v = 1 ∨ v = 3 then 1
  else if v = 4 ∨ v = 6 then -a
  else -a - 1

/-- `prismPolycell` is contractible (`HasBalancedBoundary` and every zero-cell-flux flow
extending `1` on `∂P` is a tension). -/
theorem prism_isContractible : prismPolycell.IsContractible := by
  rw [Polycell.isContractible_def]; refine ⟨?_, ?_⟩
  · rw [Polycell.hasBalancedBoundary_def]; intro u p
    rw [Polycell.boundaryFlux_def, walkFlux_of_potential
      (prismPolycell.boundaryDigraph_isOriented prismDigraph_isOriented)
      _ (fun v ↦ prismPotential 0 v.1) _ p, sub_self]
    intro a b hab; rw [Polycell.boundaryDigraph_adj, prism_mem_boundary] at hab
    have : ∀ x y : Fin 8, (x, y) ∈ ({(0, 1), (2, 1), (2, 3), (0, 3), (5, 4), (5, 6),
        (7, 6), (7, 4)} : Finset (Fin 8 × Fin 8)) →
        (1 : ℤ) = prismPotential 0 y - prismPotential 0 x := by decide
    exact this a.1 b.1 hab
  · intro C hCb
    refine ⟨fun hT c hc ↦ prismPolycell.cellFlux_eq_zero_of_isTension
      prismDigraph_isOriented hT hc, fun hcells ↦ ?_⟩
    have hc0 := (cellFlux_of_card4 C prismC0_edges
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans
      (hcells prismC0 (prism_mem_cells.mpr (Or.inl rfl)))
    have hc1 := (cellFlux_of_card4 C prismC1_edges
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans
      (hcells prismC1 (prism_mem_cells.mpr (Or.inr (Or.inl rfl))))
    have hc2 := (cellFlux_of_card4 C prismC2_edges
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans
      (hcells prismC2 (prism_mem_cells.mpr (Or.inr (Or.inr (Or.inl rfl)))))
    have hc3 := (cellFlux_of_card4 C prismC3_edges
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm.trans
      (hcells prismC3 (prism_mem_cells.mpr (Or.inr (Or.inr (Or.inr rfl)))))
    dsimp only at hc0 hc1 hc2 hc3
    have hb01 := hCb (0, 1) (prism_mem_boundary.mpr (by decide))
    have hb21 := hCb (2, 1) (prism_mem_boundary.mpr (by decide))
    have hb23 := hCb (2, 3) (prism_mem_boundary.mpr (by decide))
    have hb03 := hCb (0, 3) (prism_mem_boundary.mpr (by decide))
    have hb54 := hCb (5, 4) (prism_mem_boundary.mpr (by decide))
    have hb56 := hCb (5, 6) (prism_mem_boundary.mpr (by decide))
    have hb76 := hCb (7, 6) (prism_mem_boundary.mpr (by decide))
    have hb74 := hCb (7, 4) (prism_mem_boundary.mpr (by decide))
    dsimp only at hb01 hb21 hb23 hb03 hb54 hb56 hb76 hb74
    have h15 : C 1 5 = -C 4 0 - 1 - 1 := by linarith
    have h62 : C 6 2 = C 4 0 := by linarith
    have h37 : C 3 7 = -C 4 0 - 1 - 1 := by linarith
    refine prismPolycell.isTension_of_potential prismDigraph_isOriented C
      (fun v ↦ prismPotential (C 4 0) v.1) ?_
    intro ⟨u, _⟩ ⟨v, _⟩ huv
    rw [prism_mem_edges] at huv
    simp only [prismArcs, mem_insert, mem_singleton] at huv
    rcases huv with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
       simp [prismPotential, hb01, hb21, hb23, hb03, hb54, hb56, hb76, hb74, h15, h62, h37])

private lemma prismQ1_valid :
    ({(1, 5), (3, 7)} : Finset (Fin 8 × Fin 8)) ⊆ prismPolycell.interiorEdges ∧
      ∀ c ∈ prismPolycell.cells, (c.edges ∩ {(1, 5), (3, 7)}).card = 1 := by
  refine ⟨fun ⟨u, v⟩ h ↦ ?_, fun c hc ↦ ?_⟩
  · rw [prism_mem_interiorEdges]; revert u v h; decide
  · rcases prism_mem_cells.mp hc with rfl | rfl | rfl | rfl
    · rw [prismC0_edges]; decide
    · rw [prismC1_edges]; decide
    · rw [prismC2_edges]; decide
    · rw [prismC3_edges]; decide

private lemma prismQ2_valid :
    ({(4, 0), (6, 2)} : Finset (Fin 8 × Fin 8)) ⊆ prismPolycell.interiorEdges ∧
      ∀ c ∈ prismPolycell.cells, (c.edges ∩ {(4, 0), (6, 2)}).card = 1 := by
  refine ⟨fun ⟨u, v⟩ h ↦ ?_, fun c hc ↦ ?_⟩
  · rw [prism_mem_interiorEdges]; revert u v h; decide
  · rcases prism_mem_cells.mp hc with rfl | rfl | rfl | rfl
    · rw [prismC0_edges]; decide
    · rw [prismC1_edges]; decide
    · rw [prismC2_edges]; decide
    · rw [prismC3_edges]; decide

/-- First tiling of `prismPolycell`, with interior tiling edges `{(1, 5), (3, 7)}`. -/
noncomputable def prismQ1 : prismPolycell.Tiling :=
  (prismPolycell.tilingEquivValidEdgeSet prism_uniqueTileEdge).symm ⟨_, prismQ1_valid⟩

/-- Second tiling of `prismPolycell`, with interior tiling edges `{(4, 0), (6, 2)}`. -/
noncomputable def prismQ2 : prismPolycell.Tiling :=
  (prismPolycell.tilingEquivValidEdgeSet prism_uniqueTileEdge).symm ⟨_, prismQ2_valid⟩

private lemma prismQ1_edges : prismQ1.tilingEdges = {(1, 5), (3, 7)} :=
  tilingEdges_symm_val' prismPolycell prism_uniqueTileEdge _

private lemma prismQ2_edges : prismQ2.tilingEdges = {(4, 0), (6, 2)} :=
  tilingEdges_symm_val' prismPolycell prism_uniqueTileEdge _

/-- `prismPolycell` is tilable. -/
theorem prism_isTilable : prismPolycell.IsTilable :=
  (prismPolycell.isTilable_def).mpr ⟨prismQ1⟩

/-- The two tilings `prismQ1` and `prismQ2` of `prismPolycell` are distinct. -/
theorem prismQ1_ne_prismQ2 : prismQ1 ≠ prismQ2 := by
  intro h
  have heq := congrArg Polycell.Tiling.tilingEdges h
  rw [prismQ1_edges, prismQ2_edges] at heq
  have hm : (1, 5) ∈ ({(4, 0), (6, 2)} : Finset (Fin 8 × Fin 8)) := by rw [← heq]; simp
  revert hm; decide

/-- **Formalization Note #5 disproof (`potential1.tex:738-741`)**: `prismPolycell` satisfies all
hypotheses of Theorem 3.8 (`IsKRegular 4`, `UniqueTileEdge`, `IsConnected`, `IsContractible`,
`IsTilable`) except `IsFull` (`¬ prismPolycell.IsFull`), yet admits two distinct un-flippable
tilings `prismQ1 ≠ prismQ2`, so for EVERY boundary vertex `ν₀`, no `Lattice` on
`prismPolycell.Tiling` can have order relation `flipLe`. -/
theorem prism_nonfull_not_lattice_counterexample :
    prismPolycell.IsKRegular 4 ∧ prismPolycell.UniqueTileEdge ∧ prismPolycell.IsConnected ∧
    prismPolycell.IsContractible ∧ prismPolycell.IsTilable ∧ ¬ prismPolycell.IsFull ∧
    prismQ1 ≠ prismQ2 ∧
    ∀ ν₀ : prismPolycell.boundaryVertices,
      ¬ ∃ L : Lattice prismPolycell.Tiling, ∀ x y : prismPolycell.Tiling,
        @LE.le _ L.toLE x y ↔
          prismPolycell.flipLe prismDigraph_isOriented prism_isKRegular prism_isContractible
            prism_uniqueTileEdge prism_isConnected ν₀ x y := by
  refine ⟨prism_isKRegular, prism_uniqueTileEdge, prism_isConnected, prism_isContractible,
    prism_isTilable, prism_not_isFull, prismQ1_ne_prismQ2, fun ν₀ ⟨L, hL⟩ ↦ ?_⟩
  have hflip_eq : ∀ {Q₁ Q₂ : prismPolycell.Tiling},
      prismPolycell.flipLe prismDigraph_isOriented prism_isKRegular prism_isContractible
        prism_uniqueTileEdge prism_isConnected ν₀ Q₁ Q₂ → Q₁ = Q₂ := by
    intro Q₁ Q₂ hle
    rw [Polycell.flipLe_def] at hle
    rcases Relation.ReflTransGen.cases_head hle with rfl | ⟨Qmid, hadj, _⟩
    · rfl
    · obtain ⟨x, hx, _⟩ := (prismPolycell.flipGraph_adj prismDigraph_isOriented prism_isKRegular
        prism_isContractible prism_uniqueTileEdge prism_isConnected ν₀ Q₁ Qmid).mp hadj
      exact False.elim (((prismPolycell.isFlippableVertex_def _ _ _ _ _).mp hx).1
        (prism_mem_boundaryVertices x.1))
  let m : prismPolycell.Tiling := @Max.max _ L.toMax prismQ1 prismQ2
  have h1 : prismQ1 = m := hflip_eq ((hL prismQ1 m).mp (L.le_sup_left prismQ1 prismQ2))
  have h2 : prismQ2 = m := hflip_eq ((hL prismQ2 m).mp (L.le_sup_right prismQ1 prismQ2))
  exact prismQ1_ne_prismQ2 (h1.trans h2.symm)

/-! ### Note #7 (`rhombusGridDigraph 2`): Full rhombus polycells need not be contractible -/

private def v2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i.1 = 0 then a else b
private abbrev s01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private abbrev rC (a b : ℤ) (σ : Equiv.Perm (Fin 2)) : DirectedCircuit (rhombusGridDigraph 2) :=
  rhombusCircuit (d := 2) le_rfl (v2 a b) σ

private lemma v2_eq_iff {a₁ b₁ a₂ b₂ : ℤ} : v2 a₁ b₁ = v2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
  · simpa [v2] using congrFun h 0
  · simpa [v2] using congrFun h 1

private lemma v2_sub_diag (a b : ℤ) : v2 a b - diagStep 2 = v2 (a - 1) (b - 1) := by
  ext i; fin_cases i <;> simp [v2]
private lemma v2_add_c0 (a b : ℤ) : v2 a b + coordStep 2 0 = v2 (a + 1) b := by
  ext i; fin_cases i <;> simp [v2]
private lemma v2_add_c1 (a b : ℤ) : v2 a b + coordStep 2 1 = v2 a (b + 1) := by
  ext i; fin_cases i <;> simp [v2]

private lemma rPS2_one (σ : Equiv.Perm (Fin 2)) :
    rhombusPartialSum 2 σ 1 = coordStep 2 (σ 0) := by
  change rhombusPartialSum 2 σ (0 + 1) = _
  rw [rhombusPartialSum_succ σ (by omega), rhombusPartialSum_zero, zero_add]; rfl

private lemma rC_edges_id (a b : ℤ) :
    (rC a b 1).edges =
      {(v2 a b, v2 (a - 1) (b - 1)), (v2 (a - 1) (b - 1), v2 a (b - 1)),
       (v2 a (b - 1), v2 a b)} := by
  ext e; rw [DirectedCircuit.mem_edges_iff]
  have hlen : (rC a b 1).verts.length = 3 := rhombusCircuit_length le_rfl (v2 a b) 1
  simp only [rC, rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn,
    List.length_ofFn, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hk' : k < 3 := by rw [hlen] at hk; exact hk
    interval_cases k <;>
      simp [rhombusVertex_zero, rhombusVertex_succ, rPS2_one, v2_sub_diag, v2_add_c0,
        sub_add_cancel]
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_zero, rhombusVertex_succ, v2_sub_diag]
    · refine ⟨⟨1, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_succ, rPS2_one, v2_sub_diag, v2_add_c0]
    · refine ⟨⟨2, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_zero, rhombusVertex_succ, rPS2_one, v2_sub_diag, v2_add_c0,
        sub_add_cancel]

private lemma rC_edges_swap (a b : ℤ) :
    (rC a b s01).edges =
      {(v2 a b, v2 (a - 1) (b - 1)), (v2 (a - 1) (b - 1), v2 (a - 1) b),
       (v2 (a - 1) b, v2 a b)} := by
  ext e; rw [DirectedCircuit.mem_edges_iff]
  have hlen : (rC a b s01).verts.length = 3 := rhombusCircuit_length le_rfl (v2 a b) s01
  simp only [rC, rhombusCircuit_verts_def, Fin.getElem_fin, List.getElem_ofFn,
    List.length_ofFn, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hk' : k < 3 := by rw [hlen] at hk; exact hk
    interval_cases k <;>
      simp [rhombusVertex_zero, rhombusVertex_succ, rPS2_one, v2_sub_diag,
        v2_add_c1, sub_add_cancel]
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_zero, rhombusVertex_succ, v2_sub_diag]
    · refine ⟨⟨1, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_succ, rPS2_one, v2_sub_diag, v2_add_c1]
    · refine ⟨⟨2, by rw [hlen]; omega⟩, ?_⟩
      simp [rhombusVertex_zero, rhombusVertex_succ, rPS2_one, v2_sub_diag,
        v2_add_c1, sub_add_cancel]

private lemma rC_ne {a₁ b₁ a₂ b₂ : ℤ} {σ₁ σ₂ : Equiv.Perm (Fin 2)}
    (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ (σ₁ 0).1 ≠ (σ₂ 0).1) : rC a₁ b₁ σ₁ ≠ rC a₂ b₂ σ₂ := by
  intro heq
  rcases Prod.ext_iff.mp (@rhombusCircuit_injective 2 le_rfl (v2 a₁ b₁, σ₁) (v2 a₂ b₂, σ₂) heq)
    with ⟨hx, hσ⟩
  have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; simp only [v2] at hx0 hx1
  rcases h with h | h | h
  exacts [h hx0, h hx1, h (congrArg Fin.val (Equiv.congr_fun hσ 0))]

/-- Single `3`-cycle rhombus polycell `rhombusPolycell (d := 2) le_rfl {(v2 0 0, 1)}` witnessing
Formalization Note #7 (`potential1.tex:924-925`). -/
def singleTriangleRhombusPolycell : Polycell (rhombusGridDigraph 2) :=
  rhombusPolycell (d := 2) le_rfl {(v2 0 0, 1)}

private lemma singleTriangle_def :
    singleTriangleRhombusPolycell = rhombusPolycell (d := 2) le_rfl {(v2 0 0, 1)} := by rfl

private lemma singleTriangle_cells_eq : singleTriangleRhombusPolycell.cells = {rC 0 0 1} := by
  rw [singleTriangle_def, rhombusPolycell_cells, Finset.image_singleton]

private lemma singleTriangle_edges_eq :
    singleTriangleRhombusPolycell.edges =
      {(v2 0 0, v2 (-1) (-1)), (v2 (-1) (-1), v2 0 (-1)), (v2 0 (-1), v2 0 0)} := by
  rw [Polycell.edges_def, singleTriangle_cells_eq, Finset.singleton_biUnion]
  simpa using rC_edges_id 0 0

private lemma singleTriangle_boundary_eq :
    singleTriangleRhombusPolycell.boundary = singleTriangleRhombusPolycell.edges := by
  rw [singleTriangle_def, rhombusPolycell_boundary_def, ← singleTriangle_def]
  ext e; simp only [mem_filter, and_iff_left_iff_imp]
  intro he
  have hsub : singleTriangleRhombusPolycell.tile e ⊆ {rC 0 0 1} := by
    intro c hc; rw [← singleTriangle_cells_eq]; exact ((Polycell.mem_tile_iff _).mp hc).1
  have hle : (singleTriangleRhombusPolycell.tile e).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  rw [Nat.factorial_two]; omega

/-- `singleTriangleRhombusPolycell` is `3`-regular. -/
theorem singleTriangle_isKRegular : singleTriangleRhombusPolycell.IsKRegular 3 :=
  rhombusPolycell_isKRegular le_rfl _

/-- `singleTriangleRhombusPolycell` satisfies `UniqueTileEdge`. -/
theorem singleTriangle_uniqueTileEdge : singleTriangleRhombusPolycell.UniqueTileEdge :=
  rhombusPolycell_uniqueTileEdge le_rfl _

private lemma singleTriangle_mem_edges {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ singleTriangleRhombusPolycell.edges ↔
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 (-1) (-1), v2 0 (-1)) ∨
      e = (v2 0 (-1), v2 0 0) := by
  rw [singleTriangle_edges_eq]; simp only [mem_insert, mem_singleton]

private lemma singleTriangle_mem_boundary {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ singleTriangleRhombusPolycell.boundary ↔
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 (-1) (-1), v2 0 (-1)) ∨
      e = (v2 0 (-1), v2 0 0) := by
  rw [singleTriangle_boundary_eq, singleTriangle_mem_edges]

private lemma singleTriangle_mem_vertices {v : Fin 2 → ℤ} :
    v ∈ singleTriangleRhombusPolycell.vertices ↔
      v = v2 0 0 ∨ v = v2 (-1) (-1) ∨ v = v2 0 (-1) := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (singleTriangleRhombusPolycell.mem_vertices_iff).mp hv
    rw [singleTriangle_cells_eq, mem_singleton] at hc; subst hc
    obtain ⟨w, hw, _⟩ := DirectedCircuit.existsUnique_out_edge (rC 0 0 1) hvc
    have he : (v, w) ∈ singleTriangleRhombusPolycell.edges :=
      (singleTriangleRhombusPolycell.mem_edges_iff).mpr
        ⟨rC 0 0 1, by rw [singleTriangle_cells_eq, mem_singleton], hw⟩
    rcases singleTriangle_mem_edges.mp he with h | h | h <;>
      · have h1 := congrArg Prod.fst h; dsimp at h1; simp [h1]
  · rintro (rfl | rfl | rfl)
    · exact singleTriangleRhombusPolycell.fst_mem_vertices_of_mem_edges
        (singleTriangle_mem_edges.mpr (Or.inl rfl))
    · exact singleTriangleRhombusPolycell.snd_mem_vertices_of_mem_edges
        (singleTriangle_mem_edges.mpr (Or.inl rfl))
    · exact singleTriangleRhombusPolycell.snd_mem_vertices_of_mem_edges
        (singleTriangle_mem_edges.mpr (Or.inr (Or.inl rfl)))

private lemma singleTriangle_mem_boundaryVertices {v : Fin 2 → ℤ} :
    v ∈ singleTriangleRhombusPolycell.boundaryVertices ↔
      v = v2 0 0 ∨ v = v2 (-1) (-1) ∨ v = v2 0 (-1) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;> rcases singleTriangle_mem_boundary.mp he with rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨(v2 0 0, v2 (-1) (-1)), singleTriangle_mem_boundary.mpr (by simp), Or.inl rfl⟩
    · exact ⟨(v2 0 0, v2 (-1) (-1)), singleTriangle_mem_boundary.mpr (by simp), Or.inr rfl⟩
    · exact ⟨(v2 (-1) (-1), v2 0 (-1)), singleTriangle_mem_boundary.mpr (by simp), Or.inr rfl⟩

/-- `singleTriangleRhombusPolycell` is connected. -/
theorem singleTriangle_isConnected : singleTriangleRhombusPolycell.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : singleTriangleRhombusPolycell.vertices :=
    ⟨v2 0 0, singleTriangle_mem_vertices.mpr (by simp)⟩
  let ed (a b : Fin 2 → ℤ) (hab : (a, b) ∈ singleTriangleRhombusPolycell.edges) :=
    edge_reach (rhombusGridDigraph_isOriented le_rfl) singleTriangleRhombusPolycell hab
  have e1 := ed (v2 0 0) (v2 (-1) (-1)) (singleTriangle_mem_edges.mpr (by simp))
  have e2 := e1.trans (ed (v2 (-1) (-1)) (v2 0 (-1)) (singleTriangle_mem_edges.mpr (by simp)))
  have hr : ∀ v : singleTriangleRhombusPolycell.vertices,
      singleTriangleRhombusPolycell.undirectedGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases singleTriangle_mem_vertices.mp hv with rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, e1, e2]
  let _ : Nonempty singleTriangleRhombusPolycell.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- `singleTriangleRhombusPolycell` is full. -/
theorem singleTriangle_isFull : singleTriangleRhombusPolycell.IsFull := by
  rw [Polycell.isFull_def]
  let r : singleTriangleRhombusPolycell.boundaryVertices :=
    ⟨v2 0 0, singleTriangle_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : Fin 2 → ℤ) (hab : (a, b) ∈ singleTriangleRhombusPolycell.boundary) :=
    bdry_reach (rhombusGridDigraph_isOriented le_rfl) singleTriangleRhombusPolycell hab
  have b1 := bd (v2 0 0) (v2 (-1) (-1)) (singleTriangle_mem_boundary.mpr (by simp))
  have b2 := b1.trans (bd (v2 (-1) (-1)) (v2 0 (-1))
    (singleTriangle_mem_boundary.mpr (by simp)))
  have hr : ∀ v : singleTriangleRhombusPolycell.boundaryVertices,
      singleTriangleRhombusPolycell.boundaryGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases singleTriangle_mem_boundaryVertices.mp hv with rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, b1, b2]
  let _ : Nonempty singleTriangleRhombusPolycell.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- `singleTriangleRhombusPolycell` does NOT have balanced boundary: the directed `3`-cycle
`(0,0) → (-1,-1) → (0,-1) → (0,0)` lies in `∂P` with flux `3 ≠ 0`. -/
theorem singleTriangle_not_hasBalancedBoundary :
    ¬ singleTriangleRhombusPolycell.HasBalancedBoundary := by
  intro hb
  rw [Polycell.hasBalancedBoundary_def] at hb
  let hOri := singleTriangleRhombusPolycell.boundaryDigraph_isOriented
    (rhombusGridDigraph_isOriented le_rfl)
  let u0 : singleTriangleRhombusPolycell.boundaryVertices :=
    ⟨v2 0 0, singleTriangle_mem_boundaryVertices.mpr (by simp)⟩
  let u1 : singleTriangleRhombusPolycell.boundaryVertices :=
    ⟨v2 (-1) (-1), singleTriangle_mem_boundaryVertices.mpr (by simp)⟩
  let u2 : singleTriangleRhombusPolycell.boundaryVertices :=
    ⟨v2 0 (-1), singleTriangle_mem_boundaryVertices.mpr (by simp)⟩
  have ha1 : singleTriangleRhombusPolycell.boundaryDigraph.Adj u0 u1 :=
    (singleTriangleRhombusPolycell.boundaryDigraph_adj u0 u1).mpr
      (singleTriangle_mem_boundary.mpr (by simp [u0, u1]))
  have ha2 : singleTriangleRhombusPolycell.boundaryDigraph.Adj u1 u2 :=
    (singleTriangleRhombusPolycell.boundaryDigraph_adj u1 u2).mpr
      (singleTriangle_mem_boundary.mpr (by simp [u1, u2]))
  have ha3 : singleTriangleRhombusPolycell.boundaryDigraph.Adj u2 u0 :=
    (singleTriangleRhombusPolycell.boundaryDigraph_adj u2 u0).mpr
      (singleTriangle_mem_boundary.mpr (by simp [u2, u0]))
  have hg1 : singleTriangleRhombusPolycell.boundaryGraph.Adj u0 u1 :=
    ⟨hOri.isLoopless.ne_of_adj ha1, Or.inl ha1⟩
  have hg2 : singleTriangleRhombusPolycell.boundaryGraph.Adj u1 u2 :=
    ⟨hOri.isLoopless.ne_of_adj ha2, Or.inl ha2⟩
  have hg3 : singleTriangleRhombusPolycell.boundaryGraph.Adj u2 u0 :=
    ⟨hOri.isLoopless.ne_of_adj ha3, Or.inl ha3⟩
  let p : singleTriangleRhombusPolycell.boundaryGraph.Walk u0 u0 :=
    .cons hg1 (.cons hg2 (.cons hg3 .nil))
  have hflux := hb u0 p
  rw [Polycell.boundaryFlux_def] at hflux
  dsimp only [p] at hflux
  rw [walkFlux_cons, walkFlux_cons, walkFlux_cons, walkFlux_nil, add_zero,
    arcFlux_of_adj _ ha1, arcFlux_of_adj _ ha2, arcFlux_of_adj _ ha3] at hflux
  omega

/-- **Formalization Note #7 disproof (minimal single-cell witness, `potential1.tex:924-925`)**:
`singleTriangleRhombusPolycell` is a full, connected, `3`-regular rhombus polycell satisfying
`UniqueTileEdge`, yet fails `HasBalancedBoundary` and `IsContractible`. -/
theorem singleTriangle_full_not_contractible_counterexample :
    singleTriangleRhombusPolycell.IsKRegular 3 ∧ singleTriangleRhombusPolycell.UniqueTileEdge ∧
    singleTriangleRhombusPolycell.IsConnected ∧ singleTriangleRhombusPolycell.IsFull ∧
    ¬ singleTriangleRhombusPolycell.HasBalancedBoundary ∧
    ¬ singleTriangleRhombusPolycell.IsContractible :=
  ⟨singleTriangle_isKRegular, singleTriangle_uniqueTileEdge, singleTriangle_isConnected,
   singleTriangle_isFull, singleTriangle_not_hasBalancedBoundary,
   fun hC ↦ singleTriangle_not_hasBalancedBoundary ((Polycell.isContractible_def _).mp hC).1⟩

/-- Pinched `3`-rhombus (six `3`-cycles) rhombus polycell around the empty central triangle
`((0,0), (-1,-1), (0,-1))`, which IS tilable, full, connected, `3`-regular, and satisfies
`UniqueTileEdge`, yet fails `HasBalancedBoundary` and `IsContractible`
(`potential1.tex:924-925`). -/
def pinchedTilableRhombusPolycell : Polycell (rhombusGridDigraph 2) :=
  rhombusPolycell (d := 2) le_rfl
    {(v2 0 0, s01), (v2 0 1, 1), (v2 1 0, s01), (v2 1 1, 1), (v2 0 (-1), s01), (v2 0 (-1), 1)}

private lemma pinchedTilable_def :
    pinchedTilableRhombusPolycell = rhombusPolycell (d := 2) le_rfl
      {(v2 0 0, s01), (v2 0 1, 1), (v2 1 0, s01), (v2 1 1, 1),
       (v2 0 (-1), s01), (v2 0 (-1), 1)} := by rfl

private lemma pinched_mem_cells {c : DirectedCircuit (rhombusGridDigraph 2)} :
    c ∈ pinchedTilableRhombusPolycell.cells ↔
      c = rC 0 0 s01 ∨ c = rC 0 1 1 ∨ c = rC 1 0 s01 ∨
      c = rC 1 1 1 ∨ c = rC 0 (-1) s01 ∨ c = rC 0 (-1) 1 := by
  rw [pinchedTilable_def, rhombusPolycell_cells]
  simp only [mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(v2 0 0, s01), by simp, rfl⟩
    · exact ⟨(v2 0 1, 1), by simp, rfl⟩
    · exact ⟨(v2 1 0, s01), by simp, rfl⟩
    · exact ⟨(v2 1 1, 1), by simp, rfl⟩
    · exact ⟨(v2 0 (-1), s01), by simp, rfl⟩
    · exact ⟨(v2 0 (-1), 1), by simp, rfl⟩

private lemma pc1_e : (rC 0 0 s01).edges = {(v2 0 0, v2 (-1) (-1)),
    (v2 (-1) (-1), v2 (-1) 0), (v2 (-1) 0, v2 0 0)} := by simpa using rC_edges_swap 0 0
private lemma pc2_e : (rC 0 1 1).edges = {(v2 0 1, v2 (-1) 0),
    (v2 (-1) 0, v2 0 0), (v2 0 0, v2 0 1)} := by simpa using rC_edges_id 0 1
private lemma pc3_e : (rC 1 0 s01).edges = {(v2 1 0, v2 0 (-1)),
    (v2 0 (-1), v2 0 0), (v2 0 0, v2 1 0)} := by simpa using rC_edges_swap 1 0
private lemma pc4_e : (rC 1 1 1).edges = {(v2 1 1, v2 0 0),
    (v2 0 0, v2 1 0), (v2 1 0, v2 1 1)} := by simpa using rC_edges_id 1 1
private lemma pc5_e : (rC 0 (-1) s01).edges = {(v2 0 (-1), v2 (-1) (-2)),
    (v2 (-1) (-2), v2 (-1) (-1)), (v2 (-1) (-1), v2 0 (-1))} := by simpa using rC_edges_swap 0 (-1)
private lemma pc6_e : (rC 0 (-1) 1).edges = {(v2 0 (-1), v2 (-1) (-2)),
    (v2 (-1) (-2), v2 0 (-2)), (v2 0 (-2), v2 0 (-1))} := by simpa using rC_edges_id 0 (-1)

private lemma pinched_mem_edges {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ pinchedTilableRhombusPolycell.edges ↔
      e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 (-1), v2 (-1) (-2)) ∨
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 (-1) (-1), v2 (-1) 0) ∨ e = (v2 0 1, v2 (-1) 0) ∨
      e = (v2 0 0, v2 0 1) ∨ e = (v2 1 0, v2 0 (-1)) ∨ e = (v2 0 (-1), v2 0 0) ∨
      e = (v2 1 1, v2 0 0) ∨ e = (v2 1 0, v2 1 1) ∨ e = (v2 (-1) (-2), v2 (-1) (-1)) ∨
      e = (v2 (-1) (-1), v2 0 (-1)) ∨ e = (v2 (-1) (-2), v2 0 (-2)) ∨
      e = (v2 0 (-2), v2 0 (-1)) := by
  rw [Polycell.mem_edges_iff]
  have he : ∀ c, c ∈ pinchedTilableRhombusPolycell.cells ↔ c = rC 0 0 s01 ∨ c = rC 0 1 1 ∨
      c = rC 1 0 s01 ∨ c = rC 1 1 1 ∨ c = rC 0 (-1) s01 ∨ c = rC 0 (-1) 1 :=
    fun _ ↦ pinched_mem_cells
  simp only [he, exists_eq_or_imp, exists_eq_left, pc1_e, pc2_e, pc3_e, pc4_e, pc5_e, pc6_e,
    mem_insert, mem_singleton]; tauto

private lemma pinched_interior_witness {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)}
    (he : e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 (-1), v2 (-1) (-2))) :
    ∃ c₁ ∈ pinchedTilableRhombusPolycell.cells, ∃ c₂ ∈ pinchedTilableRhombusPolycell.cells,
      c₁ ≠ c₂ ∧ e ∈ c₁.edges ∧ e ∈ c₂.edges ∧
      (∀ c ∈ pinchedTilableRhombusPolycell.cells, e ∈ c.edges → c = c₁ ∨ c = c₂) := by
  rcases he with rfl | rfl | rfl
  on_goal 3 => refine ⟨rC 0 (-1) s01, ?_, rC 0 (-1) 1, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 2 => refine ⟨rC 1 0 s01, ?_, rC 1 1 1, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 1 => refine ⟨rC 0 0 s01, ?_, rC 0 1 1, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact pinched_mem_cells.mpr (by simp)
    | exact rC_ne (by simp)
    | (intro c hc hce
       rcases pinched_mem_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
         (simp only [pc1_e, pc2_e, pc3_e, pc4_e, pc5_e, pc6_e, mem_insert, mem_singleton,
            Prod.mk.injEq] at hce
          first | (norm_num [v2_eq_iff] at hce; done) | (norm_num [v2_eq_iff] at hce; simp)))
    | (simp only [pc1_e, pc2_e, pc3_e, pc4_e, pc5_e, pc6_e, mem_insert, mem_singleton]; simp)

private lemma pinched_mem_boundary {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ pinchedTilableRhombusPolycell.boundary ↔
      e = (v2 0 0, v2 (-1) (-1)) ∨ e = (v2 (-1) (-1), v2 (-1) 0) ∨ e = (v2 0 1, v2 (-1) 0) ∨
      e = (v2 0 0, v2 0 1) ∨ e = (v2 1 0, v2 0 (-1)) ∨ e = (v2 0 (-1), v2 0 0) ∨
      e = (v2 1 1, v2 0 0) ∨ e = (v2 1 0, v2 1 1) ∨ e = (v2 (-1) (-2), v2 (-1) (-1)) ∨
      e = (v2 (-1) (-1), v2 0 (-1)) ∨ e = (v2 (-1) (-2), v2 0 (-2)) ∨
      e = (v2 0 (-2), v2 0 (-1)) := by
  rw [pinchedTilable_def, rhombusPolycell_boundary_def, ← pinchedTilable_def,
    mem_filter, Nat.factorial_two]
  constructor
  · rintro ⟨he, hcard⟩
    rcases pinched_mem_edges.mp he with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (subst h; simp; done)
      | (obtain ⟨c₁, h1, c₂, h2, hne, he1, he2, hu⟩ :=
           pinched_interior_witness (e := e) (by simp [h])
         have ht : pinchedTilableRhombusPolycell.tile e = {c₁, c₂} := by
           ext c; simp only [Polycell.mem_tile_iff, mem_insert, mem_singleton]
           exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hx ↦ hx.elim (· ▸ ⟨h1, he1⟩) (· ▸ ⟨h2, he2⟩)⟩
         exact absurd (by rw [ht, card_pair hne]) hcard)
  · intro h
    have htile (a b : ℤ) (σ : Equiv.Perm (Fin 2))
        (h0 : rC a b σ ∈ pinchedTilableRhombusPolycell.cells) (he0 : e ∈ (rC a b σ).edges)
        (hu : ∀ c ∈ pinchedTilableRhombusPolycell.cells, e ∈ c.edges → c = rC a b σ) :
        e ∈ pinchedTilableRhombusPolycell.edges ∧
          (pinchedTilableRhombusPolycell.tile e).card ≠ 2 := by
      have ht : pinchedTilableRhombusPolycell.tile e = {rC a b σ} := by
        ext c; simp only [Polycell.mem_tile_iff, mem_singleton]
        exact ⟨fun ⟨hc, hce⟩ ↦ hu c hc hce, fun hc' ↦ hc' ▸ ⟨h0, he0⟩⟩
      exact ⟨(Polycell.mem_edges_iff _).mpr ⟨_, h0, he0⟩, by rw [ht, card_singleton]; decide⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 12 => refine htile 0 (-1) 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc6_e]; simp) ?_
    on_goal 11 => refine htile 0 (-1) 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc6_e]; simp) ?_
    on_goal 10 =>
      refine htile 0 (-1) s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc5_e]; simp) ?_
    on_goal 9 =>
      refine htile 0 (-1) s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc5_e]; simp) ?_
    on_goal 8 => refine htile 1 1 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc4_e]; simp) ?_
    on_goal 7 => refine htile 1 1 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc4_e]; simp) ?_
    on_goal 6 => refine htile 1 0 s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc3_e]; simp) ?_
    on_goal 5 => refine htile 1 0 s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc3_e]; simp) ?_
    on_goal 4 => refine htile 0 1 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc2_e]; simp) ?_
    on_goal 3 => refine htile 0 1 1 (pinched_mem_cells.mpr (by simp)) (by rw [pc2_e]; simp) ?_
    on_goal 2 => refine htile 0 0 s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc1_e]; simp) ?_
    on_goal 1 => refine htile 0 0 s01 (pinched_mem_cells.mpr (by simp)) (by rw [pc1_e]; simp) ?_
    all_goals
      intro c hc hce
      rcases pinched_mem_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [pc1_e, pc2_e, pc3_e, pc4_e, pc5_e, pc6_e, mem_insert, mem_singleton,
           Prod.mk.injEq] at hce
         first | (norm_num [v2_eq_iff] at hce; done) | (norm_num [v2_eq_iff] at hce; rfl))

private lemma pinched_mem_interiorEdges {e : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    e ∈ pinchedTilableRhombusPolycell.interiorEdges ↔
      e = (v2 (-1) 0, v2 0 0) ∨ e = (v2 0 0, v2 1 0) ∨ e = (v2 0 (-1), v2 (-1) (-2)) := by
  rw [Polycell.mem_interiorEdges_iff, pinched_mem_edges, pinched_mem_boundary]
  refine ⟨fun ⟨he, hnb⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; apply hnb; simp; done) | simp
  · rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp [v2_eq_iff]⟩

private lemma pinched_mem_vertices {v : Fin 2 → ℤ} :
    v ∈ pinchedTilableRhombusPolycell.vertices ↔
      v = v2 0 0 ∨ v = v2 (-1) (-1) ∨ v = v2 (-1) 0 ∨ v = v2 0 1 ∨ v = v2 0 (-1) ∨
      v = v2 1 0 ∨ v = v2 1 1 ∨ v = v2 (-1) (-2) ∨ v = v2 0 (-2) := by
  constructor
  · intro hv; obtain ⟨c, hc, hvc⟩ := (pinchedTilableRhombusPolycell.mem_vertices_iff).mp hv
    obtain ⟨w, hw, _⟩ := DirectedCircuit.existsUnique_out_edge c hvc
    have he : (v, w) ∈ pinchedTilableRhombusPolycell.edges :=
      (pinchedTilableRhombusPolycell.mem_edges_iff).mpr ⟨c, hc, hw⟩
    rcases pinched_mem_edges.mp he with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have h1 := congrArg Prod.fst h; dsimp at h1; simp [h1]
  · have fv (a b : Fin 2 → ℤ) (h : (a, b) ∈ pinchedTilableRhombusPolycell.edges) :=
      pinchedTilableRhombusPolycell.fst_mem_vertices_of_mem_edges h
    have sv (a b : Fin 2 → ℤ) (h : (a, b) ∈ pinchedTilableRhombusPolycell.edges) :=
      pinchedTilableRhombusPolycell.snd_mem_vertices_of_mem_edges h
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fv (v2 0 0) (v2 1 0) (pinched_mem_edges.mpr (by simp))
    · exact sv (v2 0 0) (v2 (-1) (-1)) (pinched_mem_edges.mpr (by simp))
    · exact fv (v2 (-1) 0) (v2 0 0) (pinched_mem_edges.mpr (by simp))
    · exact sv (v2 0 0) (v2 0 1) (pinched_mem_edges.mpr (by simp))
    · exact fv (v2 0 (-1)) (v2 0 0) (pinched_mem_edges.mpr (by simp))
    · exact sv (v2 0 0) (v2 1 0) (pinched_mem_edges.mpr (by simp))
    · exact fv (v2 1 1) (v2 0 0) (pinched_mem_edges.mpr (by simp))
    · exact sv (v2 0 (-1)) (v2 (-1) (-2)) (pinched_mem_edges.mpr (by simp))
    · exact sv (v2 (-1) (-2)) (v2 0 (-2)) (pinched_mem_edges.mpr (by simp))

private lemma pinched_mem_boundaryVertices {v : Fin 2 → ℤ} :
    v ∈ pinchedTilableRhombusPolycell.boundaryVertices ↔
      v = v2 0 0 ∨ v = v2 (-1) (-1) ∨ v = v2 (-1) 0 ∨ v = v2 0 1 ∨ v = v2 0 (-1) ∨
      v = v2 1 0 ∨ v = v2 1 1 ∨ v = v2 (-1) (-2) ∨ v = v2 0 (-2) := by
  rw [Polycell.mem_boundaryVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, he, h | h⟩ <;> rcases pinched_mem_boundary.mp he with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h <;> subst h <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨(v2 0 0, v2 (-1) (-1)), pinched_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 0 0, v2 (-1) (-1)), pinched_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨(v2 (-1) (-1), v2 (-1) 0), pinched_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨(v2 0 0, v2 0 1), pinched_mem_boundary.mpr (by simp), Or.inr rfl⟩
      | exact ⟨(v2 0 (-1), v2 0 0), pinched_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 1 0, v2 0 (-1)), pinched_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 1 1, v2 0 0), pinched_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 (-1) (-2), v2 (-1) (-1)), pinched_mem_boundary.mpr (by simp), Or.inl rfl⟩
      | exact ⟨(v2 (-1) (-2), v2 0 (-2)), pinched_mem_boundary.mpr (by simp), Or.inr rfl⟩

/-- `pinchedTilableRhombusPolycell` is `3`-regular. -/
theorem pinchedTilable_isKRegular : pinchedTilableRhombusPolycell.IsKRegular 3 :=
  rhombusPolycell_isKRegular le_rfl _

/-- `pinchedTilableRhombusPolycell` satisfies `UniqueTileEdge`. -/
theorem pinchedTilable_uniqueTileEdge : pinchedTilableRhombusPolycell.UniqueTileEdge :=
  rhombusPolycell_uniqueTileEdge le_rfl _

/-- `pinchedTilableRhombusPolycell` is connected. -/
theorem pinchedTilable_isConnected : pinchedTilableRhombusPolycell.IsConnected := by
  rw [Polycell.isConnected_def]
  let r : pinchedTilableRhombusPolycell.vertices :=
    ⟨v2 0 0, pinched_mem_vertices.mpr (by simp)⟩
  let ed (a b : Fin 2 → ℤ) (hab : (a, b) ∈ pinchedTilableRhombusPolycell.edges) :=
    edge_reach (rhombusGridDigraph_isOriented le_rfl) pinchedTilableRhombusPolycell hab
  have em1m1 := ed (v2 0 0) (v2 (-1) (-1)) (pinched_mem_edges.mpr (by simp))
  have em10 := (ed (v2 (-1) 0) (v2 0 0) (pinched_mem_edges.mpr (by simp))).symm
  have e01 := ed (v2 0 0) (v2 0 1) (pinched_mem_edges.mpr (by simp))
  have e0m1 := (ed (v2 0 (-1)) (v2 0 0) (pinched_mem_edges.mpr (by simp))).symm
  have e10 := ed (v2 0 0) (v2 1 0) (pinched_mem_edges.mpr (by simp))
  have e11 := (ed (v2 1 1) (v2 0 0) (pinched_mem_edges.mpr (by simp))).symm
  have em1m2 := em1m1.trans (ed (v2 (-1) (-2)) (v2 (-1) (-1))
    (pinched_mem_edges.mpr (by simp))).symm
  have e0m2 := em1m2.trans (ed (v2 (-1) (-2)) (v2 0 (-2)) (pinched_mem_edges.mpr (by simp)))
  have hr : ∀ v : pinchedTilableRhombusPolycell.vertices,
      pinchedTilableRhombusPolycell.undirectedGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases pinched_mem_vertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, em1m1, em10, e01, e0m1, e10, e11, em1m2, e0m2]
  let _ : Nonempty pinchedTilableRhombusPolycell.vertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- `pinchedTilableRhombusPolycell` is full. -/
theorem pinchedTilable_isFull : pinchedTilableRhombusPolycell.IsFull := by
  rw [Polycell.isFull_def]
  let r : pinchedTilableRhombusPolycell.boundaryVertices :=
    ⟨v2 0 0, pinched_mem_boundaryVertices.mpr (by simp)⟩
  let bd (a b : Fin 2 → ℤ) (hab : (a, b) ∈ pinchedTilableRhombusPolycell.boundary) :=
    bdry_reach (rhombusGridDigraph_isOriented le_rfl) pinchedTilableRhombusPolycell hab
  have bm1m1 := bd (v2 0 0) (v2 (-1) (-1)) (pinched_mem_boundary.mpr (by simp))
  have bm10 := bm1m1.trans (bd (v2 (-1) (-1)) (v2 (-1) 0) (pinched_mem_boundary.mpr (by simp)))
  have b01 := bd (v2 0 0) (v2 0 1) (pinched_mem_boundary.mpr (by simp))
  have b0m1 := (bd (v2 0 (-1)) (v2 0 0) (pinched_mem_boundary.mpr (by simp))).symm
  have b11 := (bd (v2 1 1) (v2 0 0) (pinched_mem_boundary.mpr (by simp))).symm
  have b10 := b11.trans (bd (v2 1 0) (v2 1 1) (pinched_mem_boundary.mpr (by simp))).symm
  have bm1m2 := bm1m1.trans (bd (v2 (-1) (-2)) (v2 (-1) (-1))
    (pinched_mem_boundary.mpr (by simp))).symm
  have b0m2 := bm1m2.trans (bd (v2 (-1) (-2)) (v2 0 (-2)) (pinched_mem_boundary.mpr (by simp)))
  have hr : ∀ v : pinchedTilableRhombusPolycell.boundaryVertices,
      pinchedTilableRhombusPolycell.boundaryGraph.Reachable r v := by
    rintro ⟨v, hv⟩
    rcases pinched_mem_boundaryVertices.mp hv with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, bm1m1, bm10, b01, b0m1, b10, b11, bm1m2, b0m2]
  let _ : Nonempty pinchedTilableRhombusPolycell.boundaryVertices := ⟨r⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

private lemma pinched_tiling_valid :
    ({(v2 (-1) 0, v2 0 0), (v2 0 0, v2 1 0), (v2 0 (-1), v2 (-1) (-2))} :
        Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) ⊆ pinchedTilableRhombusPolycell.interiorEdges ∧
      ∀ c ∈ pinchedTilableRhombusPolycell.cells,
        (c.edges ∩ {(v2 (-1) 0, v2 0 0), (v2 0 0, v2 1 0),
          (v2 0 (-1), v2 (-1) (-2))}).card = 1 := by
  refine ⟨fun e he ↦ ?_, fun c hc ↦ ?_⟩
  · rw [pinched_mem_interiorEdges]; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · rcases pinched_mem_cells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 6 =>
      refine card_inter_eq_one (v2 0 (-1), v2 (-1) (-2))
        (by rw [pc6_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    on_goal 5 =>
      refine card_inter_eq_one (v2 0 (-1), v2 (-1) (-2))
        (by rw [pc5_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    on_goal 4 =>
      refine card_inter_eq_one (v2 0 0, v2 1 0)
        (by rw [pc4_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    on_goal 3 =>
      refine card_inter_eq_one (v2 0 0, v2 1 0)
        (by rw [pc3_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    on_goal 2 =>
      refine card_inter_eq_one (v2 (-1) 0, v2 0 0)
        (by rw [pc2_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    on_goal 1 =>
      refine card_inter_eq_one (v2 (-1) 0, v2 0 0)
        (by rw [pc1_e]; simp) (by simp) fun y hy1 hy2 ↦ ?_
    all_goals
      simp only [pc1_e, pc2_e, pc3_e, pc4_e, pc5_e, pc6_e, mem_insert, mem_singleton] at hy1 hy2
      rcases hy2 with rfl | rfl | rfl <;>
        (simp only [Prod.mk.injEq] at hy1
         first | (norm_num [v2_eq_iff] at hy1; done) | rfl)

/-- `pinchedTilableRhombusPolycell` is tilable (into three rhombi). -/
theorem pinchedTilable_isTilable : pinchedTilableRhombusPolycell.IsTilable :=
  (pinchedTilableRhombusPolycell.isTilable_def).mpr
    ⟨(pinchedTilableRhombusPolycell.tilingEquivValidEdgeSet
      pinchedTilable_uniqueTileEdge).symm ⟨_, pinched_tiling_valid⟩⟩

/-- `pinchedTilableRhombusPolycell` does NOT have balanced boundary: the triangular hole boundary
`(0,0) → (-1,-1) → (0,-1) → (0,0)` has flux `3 ≠ 0`. -/
theorem pinchedTilable_not_hasBalancedBoundary :
    ¬ pinchedTilableRhombusPolycell.HasBalancedBoundary := by
  intro hb
  rw [Polycell.hasBalancedBoundary_def] at hb
  let hOri := pinchedTilableRhombusPolycell.boundaryDigraph_isOriented
    (rhombusGridDigraph_isOriented le_rfl)
  let u0 : pinchedTilableRhombusPolycell.boundaryVertices :=
    ⟨v2 0 0, pinched_mem_boundaryVertices.mpr (by simp)⟩
  let u1 : pinchedTilableRhombusPolycell.boundaryVertices :=
    ⟨v2 (-1) (-1), pinched_mem_boundaryVertices.mpr (by simp)⟩
  let u2 : pinchedTilableRhombusPolycell.boundaryVertices :=
    ⟨v2 0 (-1), pinched_mem_boundaryVertices.mpr (by simp)⟩
  have ha1 : pinchedTilableRhombusPolycell.boundaryDigraph.Adj u0 u1 :=
    (pinchedTilableRhombusPolycell.boundaryDigraph_adj u0 u1).mpr
      (pinched_mem_boundary.mpr (by simp [u0, u1]))
  have ha2 : pinchedTilableRhombusPolycell.boundaryDigraph.Adj u1 u2 :=
    (pinchedTilableRhombusPolycell.boundaryDigraph_adj u1 u2).mpr
      (pinched_mem_boundary.mpr (by simp [u1, u2]))
  have ha3 : pinchedTilableRhombusPolycell.boundaryDigraph.Adj u2 u0 :=
    (pinchedTilableRhombusPolycell.boundaryDigraph_adj u2 u0).mpr
      (pinched_mem_boundary.mpr (by simp [u2, u0]))
  have hg1 : pinchedTilableRhombusPolycell.boundaryGraph.Adj u0 u1 :=
    ⟨hOri.isLoopless.ne_of_adj ha1, Or.inl ha1⟩
  have hg2 : pinchedTilableRhombusPolycell.boundaryGraph.Adj u1 u2 :=
    ⟨hOri.isLoopless.ne_of_adj ha2, Or.inl ha2⟩
  have hg3 : pinchedTilableRhombusPolycell.boundaryGraph.Adj u2 u0 :=
    ⟨hOri.isLoopless.ne_of_adj ha3, Or.inl ha3⟩
  let p : pinchedTilableRhombusPolycell.boundaryGraph.Walk u0 u0 :=
    .cons hg1 (.cons hg2 (.cons hg3 .nil))
  have hflux := hb u0 p
  rw [Polycell.boundaryFlux_def] at hflux
  dsimp only [p] at hflux
  rw [walkFlux_cons, walkFlux_cons, walkFlux_cons, walkFlux_nil, add_zero,
    arcFlux_of_adj _ ha1, arcFlux_of_adj _ ha2, arcFlux_of_adj _ ha3] at hflux
  omega

/-- **Formalization Note #7 disproof (tilable pinched witness, `potential1.tex:924-925`)**:
`pinchedTilableRhombusPolycell` is a full, connected, `3`-regular, tilable rhombus polycell
satisfying `UniqueTileEdge`, yet fails `HasBalancedBoundary` and `IsContractible`. -/
theorem pinchedTilable_full_not_contractible_counterexample :
    pinchedTilableRhombusPolycell.IsKRegular 3 ∧ pinchedTilableRhombusPolycell.UniqueTileEdge ∧
    pinchedTilableRhombusPolycell.IsConnected ∧ pinchedTilableRhombusPolycell.IsFull ∧
    pinchedTilableRhombusPolycell.IsTilable ∧
    ¬ pinchedTilableRhombusPolycell.HasBalancedBoundary ∧
    ¬ pinchedTilableRhombusPolycell.IsContractible :=
  ⟨pinchedTilable_isKRegular, pinchedTilable_uniqueTileEdge, pinchedTilable_isConnected,
   pinchedTilable_isFull, pinchedTilable_isTilable, pinchedTilable_not_hasBalancedBoundary,
   fun hC ↦ pinchedTilable_not_hasBalancedBoundary ((Polycell.isContractible_def _).mp hC).1⟩

end

end Papers.arxiv_2101_08347
