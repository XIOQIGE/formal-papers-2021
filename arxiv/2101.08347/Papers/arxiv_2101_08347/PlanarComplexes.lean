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
public import PaperLib.Combinatorics.Grid.Polyomino

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Full-Component EFG and Domino Contractibility

Completes Section 3 (full-component and full-polycell Edge Firing Game isomorphisms) and
Section 4.1 (domino polyomino connectivity and universal balanced-boundary contractibility) of
Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height Functions"*
(`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003):

- **Full-component EFG isomorphism (`potential1.tex:766-791`)**:
  `Polycell.exists_minimalTiling_of_component`, `Polycell.efgReachableEquivFullComponent`,
  `Polycell.efgReachableOrderIsoFullComponent`, and full-polycell specializations
  `Polycell.efgReachableEquivFull` / `Polycell.efgReachableOrderIsoFull`.
- **Section 4.1 (`potential1.tex:803-847`)**:
  `Combinatorics.Grid.IsPolyomino` connectivity bridge
  (`dominoPolyomino_isConnected_of_isPolyomino`), biface tile cardinality
  (`card_dominoPolyomino_tile_eq_two`), universal contractibility of balanced-boundary domino
  polyominoes (`dominoPolyomino_isContractible_of_hasBalancedBoundary`), and the combined corollary
  `dominoPolyomino_connected_and_distribLattice`.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Full-component and full-polycell EFG isomorphisms -/

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-- Every connected component `C` of `Ā_P` admits a `flipLe`-least tiling `Q₀` (having pointwise
maximal height function in `C`), from which every tiling in `C` is reachable by directed flips. -/
theorem exists_minimalTiling_of_component (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) :
    ∃ Q₀ : P.Tiling,
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₀ = C ∧
      ∀ Q : P.Tiling,
        (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C →
        P.flipLe hD hk hC hu hconn ν Q₀ Q := by
  classical
  let _ : Fintype P.Tiling := P.fintypeTiling
  let S := { Q : P.Tiling //
    (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C }
  let L : DistribLattice S := P.componentDistribLattice hD hk hC hu hconn ν C
  let _ : DistribLattice S := L
  obtain ⟨Qrep, hrep⟩ := C.exists_rep
  have hne : (Finset.univ : Finset S).Nonempty := ⟨⟨Qrep, hrep⟩, Finset.mem_univ _⟩
  let Q₀ : S := Finset.inf' (Finset.univ : Finset S) hne id
  refine ⟨Q₀.1, Q₀.2, fun Q hQ ↦ ?_⟩
  have hle : @LE.le S L.toLE Q₀ ⟨Q, hQ⟩ :=
    Finset.inf'_le (f := id) (s := (Finset.univ : Finset S)) (Finset.mem_univ (⟨Q, hQ⟩ : S))
  exact (P.componentDistribLattice_le_iff hD hk hC hu hconn ν C Q₀ ⟨Q, hQ⟩).mp hle

/-- Canonical `flipLe`-least representative of a connected component `C` of `Ā_P`. -/
noncomputable def minimalTilingOfComponent (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) : P.Tiling :=
  (P.exists_minimalTiling_of_component hD hk hC hu hconn ν C).choose

/-- Specification of `minimalTilingOfComponent`. -/
theorem minimalTilingOfComponent_spec (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk
        (P.minimalTilingOfComponent hD hk hC hu hconn ν C) = C ∧
      ∀ Q : P.Tiling,
        (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C →
        P.flipLe hD hk hC hu hconn ν (P.minimalTilingOfComponent hD hk hC hu hconn ν C) Q :=
  (P.exists_minimalTiling_of_component hD hk hC hu hconn ν C).choose_spec

/-- Orientations EFG-reachable from `π(Q₀)` (where `Q₀` is `minimalTilingOfComponent C` and `∂P`
is frozen) are precisely the orientations `π(Q)` for tilings `Q` in component `C`. -/
theorem efgReachable_from_minimal_iff_mem_component (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent)
    (O : Digraph P.vertices) :
    Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
        (P.tilingOrientation hconn ν k (P.minimalTilingOfComponent hD hk hC hu hconn ν C)) O ↔
      ∃ Q : P.Tiling,
        (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C ∧
        P.tilingOrientation hconn ν k Q = O := by
  have hspec := P.minimalTilingOfComponent_spec hD hk hC hu hconn ν C
  rw [P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν]
  constructor
  · rintro ⟨Q, hle, rfl⟩
    exact ⟨Q, (P.connectedComponentMk_eq_of_flipLe hD hk hC hu hconn ν hle).symm.trans hspec.1,
      rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q, hspec.2 Q hQ, rfl⟩

/-- `tilingOrientation` induces a digraph isomorphism between the entire connected component `C`
of `Ā_P` (under `flipGraph`) and the EFG-reachable orientations from `π(minimalTilingOfComponent C)`
with `∂P` frozen (`potential1.tex:789-791`). -/
noncomputable def efgReachableEquivFullComponent (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) :
    ((P.flipGraph hD hk hC hu hconn ν).induce
        {Q : P.Tiling | (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C}).Iso
      ((P.efgDigraph {v : P.vertices | v.1 ∈ P.boundaryVertices}).induce
        {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k
              (P.minimalTilingOfComponent hD hk hC hu hconn ν C)) O}) where
  toFun Q :=
    ⟨P.tilingOrientation hconn ν k Q.1,
      (P.efgReachable_from_minimal_iff_mem_component hD hk hC hu hconn ν C _).mpr ⟨Q.1, Q.2, rfl⟩⟩
  invFun O :=
    let h := (P.efgReachable_from_minimal_iff_mem_component hD hk hC hu hconn ν C O.1).mp O.2
    ⟨h.choose, h.choose_spec.1⟩
  left_inv Q := by
    apply Subtype.ext
    apply P.tilingOrientation_injective hD hk hC hu hconn ν
    exact ((P.efgReachable_from_minimal_iff_mem_component hD hk hC hu hconn ν C _).mp
      ((P.efgReachable_from_minimal_iff_mem_component hD hk hC hu hconn ν C _).mpr
        ⟨Q.1, Q.2, rfl⟩)).choose_spec.2
  right_inv O := by
    apply Subtype.ext
    exact ((P.efgReachable_from_minimal_iff_mem_component hD hk hC hu hconn ν C O.1).mp
      O.2).choose_spec.2
  map_rel_iff' {Q₁ Q₂} := by
    simp only [Digraph.induce_adj, efgDigraph_adj]
    exact (P.flipGraph_adj_iff_efgStep hD hk hC hu hconn ν Q₁.1 Q₂.1).symm

/-- `tilingOrientation` induces an order isomorphism between an entire connected component `C` of
`Ā_P` (ordered by `flipLe`) and the EFG-reachable orientations from
`π(minimalTilingOfComponent C)` (`potential1.tex:789-791`). -/
noncomputable def efgReachableOrderIsoFullComponent (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) :
    RelIso
      (fun a b : {Q : P.Tiling |
          (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C} ↦
        P.flipLe hD hk hC hu hconn ν a.1 b.1)
      (fun a b : {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k
              (P.minimalTilingOfComponent hD hk hC hu hconn ν C)) O} ↦
        Relation.ReflTransGen
          (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices}) a.1 b.1) where
  toEquiv := (P.efgReachableEquivFullComponent hD hk hC hu hconn ν C).toEquiv
  map_rel_iff' {Q₁ Q₂} :=
    P.efgReachable_reflTransGen_iff hD hk hC hu hconn ν Q₁.1 Q₂.1

/-- For a full tilable polycell, every tiling is flip-reachable from a single global `flipLe`-least
tiling `Q₀`. -/
theorem exists_minimalTiling_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    ∃ Q₀ : P.Tiling, ∀ Q : P.Tiling, P.flipLe hD hk hC hu hconn ν Q₀ Q := by
  have : Nonempty P.Tiling := (P.isTilable_def).mp htil
  let Qrep := Classical.arbitrary P.Tiling
  let C := (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Qrep
  obtain ⟨Q₀, _, hQ₀⟩ := P.exists_minimalTiling_of_component hD hk hC hu hconn ν C
  have hcon := P.connected_undirectedFlipGraph_of_isFull hD hk hC hu hconn hfull ν htil
  exact ⟨Q₀, fun Q ↦ hQ₀ Q (SimpleGraph.ConnectedComponent.sound (hcon Q Qrep))⟩

/-- Canonical global `flipLe`-least tiling of a full tilable polycell. -/
noncomputable def minimalTilingOfFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    P.Tiling :=
  (P.exists_minimalTiling_of_isFull hD hk hC hu hconn hfull ν htil).choose

/-- Every tiling of a full tilable polycell lies flip-above `minimalTilingOfFull`. -/
theorem minimalTilingOfFull_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable)
    (Q : P.Tiling) :
    P.flipLe hD hk hC hu hconn ν
      (P.minimalTilingOfFull hD hk hC hu hconn hfull ν htil) Q :=
  (P.exists_minimalTiling_of_isFull hD hk hC hu hconn hfull ν htil).choose_spec Q

/-- For a full tilable polycell, `tilingOrientation` gives a digraph isomorphism from all of
`P.flipGraph` onto the EFG-reachable orientations from `π(minimalTilingOfFull)` with `∂P` frozen. -/
noncomputable def efgReachableEquivFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    (P.flipGraph hD hk hC hu hconn ν).Iso
      ((P.efgDigraph {v : P.vertices | v.1 ∈ P.boundaryVertices}).induce
        {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k
              (P.minimalTilingOfFull hD hk hC hu hconn hfull ν htil)) O}) where
  toFun Q :=
    ⟨P.tilingOrientation hconn ν k Q,
      (P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν _ _).mpr
        ⟨Q, P.minimalTilingOfFull_flipLe hD hk hC hu hconn hfull ν htil Q, rfl⟩⟩
  invFun O :=
    ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν _ O.1).mp O.2).choose
  left_inv Q := by
    apply P.tilingOrientation_injective hD hk hC hu hconn ν
    exact ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν _ _).mp
      ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν _ _).mpr
        ⟨Q, P.minimalTilingOfFull_flipLe hD hk hC hu hconn hfull ν htil Q, rfl⟩)).choose_spec.2
  right_inv O := by
    apply Subtype.ext
    exact ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν _ O.1).mp O.2).choose_spec.2
  map_rel_iff' {Q₁ Q₂} := by
    simp only [Digraph.induce_adj, efgDigraph_adj]
    exact (P.flipGraph_adj_iff_efgStep hD hk hC hu hconn ν Q₁ Q₂).symm

/-- For a full tilable polycell, `tilingOrientation` induces an order isomorphism between
`(P.Tiling, flipLe)` and EFG-reachable orientations from `π(minimalTilingOfFull)`. -/
noncomputable def efgReachableOrderIsoFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    RelIso
      (P.flipLe hD hk hC hu hconn ν)
      (fun a b : {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k
              (P.minimalTilingOfFull hD hk hC hu hconn hfull ν htil)) O} ↦
        Relation.ReflTransGen
          (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices}) a.1 b.1) where
  toEquiv := (P.efgReachableEquivFull hD hk hC hu hconn hfull ν htil).toEquiv
  map_rel_iff' {Q₁ Q₂} := P.efgReachable_reflTransGen_iff hD hk hC hu hconn ν Q₁ Q₂

end Polycell

/-! ### Section 4.1: Domino polyominoes, `IsPolyomino`, and universal contractibility -/

private lemma dominoSquareCell_edges_equiv {i j : ℤ} {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ (dominoSquareCell i j).edges ↔
      (if (i + j) % 2 = 0 then
        e = ((i, j), (i + 1, j)) ∨ e = ((i + 1, j), (i + 1, j + 1)) ∨
        e = ((i + 1, j + 1), (i, j + 1)) ∨ e = ((i, j + 1), (i, j))
      else
        e = ((i, j), (i, j + 1)) ∨ e = ((i, j + 1), (i + 1, j + 1)) ∨
        e = ((i + 1, j + 1), (i + 1, j)) ∨ e = ((i + 1, j), (i, j))) := by
  rw [DirectedCircuit.mem_edges_iff]
  have hlen : (dominoSquareCell i j).verts.length = 4 := dominoSquareCell_length i j
  by_cases hpar : (i + j) % 2 = 0 <;> simp only [hpar, ↓reduceIte]
  · constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
      interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
    · rintro (rfl | rfl | rfl | rfl) <;>
        [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
         refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
        simp [dominoSquareCell_verts_def, hpar]
  · constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; rw [hlen] at hk
      interval_cases k <;> simp [dominoSquareCell_verts_def, hpar]
    · rintro (rfl | rfl | rfl | rfl) <;>
        [refine ⟨⟨0, by omega⟩, ?_⟩; refine ⟨⟨1, by omega⟩, ?_⟩;
         refine ⟨⟨2, by omega⟩, ?_⟩; refine ⟨⟨3, by omega⟩, ?_⟩] <;>
        simp [dominoSquareCell_verts_def, hpar]

/-- Adjacent unit squares in `Combinatorics.Grid.gridGraphZ2` share a directed edge in
`dominoGridDigraph`. -/
theorem dominoSquareCell_share_of_gridAdj {p q : ℤ × ℤ}
    (hadj : Combinatorics.Grid.gridGraphZ2.Adj p q) :
    ∃ e : (ℤ × ℤ) × (ℤ × ℤ),
      e ∈ (dominoSquareCell p.1 p.2).edges ∧ e ∈ (dominoSquareCell q.1 q.2).edges := by
  rcases Combinatorics.Grid.gridGraphZ2_adj_iff.mp hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have hpq : p = (q.1, q.2 + 1) := Prod.ext hx hy
    subst hpq; exact ⟨_, (dominoSquareCell_share_top q.1 q.2).2,
      (dominoSquareCell_share_top q.1 q.2).1⟩
  · have hqp : q = (p.1, p.2 + 1) := Prod.ext hx.symm (by omega)
    subst hqp; exact ⟨_, dominoSquareCell_share_top p.1 p.2⟩
  · have hpq : p = (q.1 + 1, q.2) := Prod.ext hx hy
    subst hpq; exact ⟨_, (dominoSquareCell_share_right q.1 q.2).2,
      (dominoSquareCell_share_right q.1 q.2).1⟩
  · have hqp : q = (p.1 + 1, p.2) := Prod.ext (by omega) hy.symm
    subst hqp; exact ⟨_, dominoSquareCell_share_right p.1 p.2⟩

private lemma polycell_circuit_vertices_reachable {W : Type*} [DecidableEq W] {G : Digraph W}
    (hG : G.IsOriented) (P : Polycell G) {c : DirectedCircuit G} (hc : c ∈ P.cells)
    {u v : W} (hu : u ∈ c.vertices) (hv : v ∈ c.vertices) :
    P.undirectedGraph.Reachable ⟨u, (P.mem_vertices_iff).mpr ⟨c, hc, hu⟩⟩
      ⟨v, (P.mem_vertices_iff).mpr ⟨c, hc, hv⟩⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((c.mem_vertices_iff).mp hu)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((c.mem_vertices_iff).mp hv)
  have hstep : ∀ k : ℕ, (hk : k < c.verts.length) →
      P.undirectedGraph.Reachable
        ⟨c.verts[0]'c.length_pos,
          (P.mem_vertices_iff).mpr ⟨c, hc, (c.mem_vertices_iff).mpr (List.getElem_mem _)⟩⟩
        ⟨c.verts[k]'hk,
          (P.mem_vertices_iff).mpr ⟨c, hc, (c.mem_vertices_iff).mpr (List.getElem_mem _)⟩⟩ := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hm : m < c.verts.length := Nat.lt_of_succ_lt hk
      have he : (c.verts[m]'hm, c.verts[(m + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) ∈
          c.edges := (c.mem_edges_iff).mpr ⟨⟨m, hm⟩, rfl⟩
      have he' : (c.verts[m]'hm, c.verts[m + 1]'hk) ∈ P.edges := by
        refine (P.mem_edges_iff).mpr ⟨c, hc, ?_⟩
        simpa [Nat.mod_eq_of_lt hk] using he
      let u' : P.vertices :=
        ⟨c.verts[m]'hm,
          (P.mem_vertices_iff).mpr ⟨c, hc, (c.mem_vertices_iff).mpr (List.getElem_mem _)⟩⟩
      let v' : P.vertices :=
        ⟨c.verts[m + 1]'hk,
          (P.mem_vertices_iff).mpr ⟨c, hc, (c.mem_vertices_iff).mpr (List.getElem_mem _)⟩⟩
      have hadj : P.undirectedGraph.Adj u' v' :=
        (P.undirectedGraph_adj u' v').mpr
          ⟨(P.subDigraph_isOriented hG).isLoopless.ne_of_adj ((P.subDigraph_adj u' v').mpr he'),
            Or.inl he'⟩
      exact (ih hm).trans hadj.reachable
  exact (hstep i hi).symm.trans (hstep j hj)

/-- If `S` is a planar lattice polyomino in the sense of `Combinatorics.Grid.IsPolyomino`, then
`dominoPolyomino S` is connected. -/
theorem dominoPolyomino_isConnected_of_isPolyomino {S : Finset (ℤ × ℤ)}
    (hS : Combinatorics.Grid.IsPolyomino S) : (dominoPolyomino S).IsConnected := by
  rw [Polycell.isConnected_def]
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  let c₀ := dominoSquareCell p₀.1 p₀.2
  have hc₀ : c₀ ∈ (dominoPolyomino S).cells := by
    rw [dominoPolyomino_cells]; exact mem_image_of_mem _ hp₀
  let r₀ : (dominoPolyomino S).vertices :=
    ⟨c₀.verts[0]'c₀.length_pos,
      ((dominoPolyomino S).mem_vertices_iff).mpr
        ⟨c₀, hc₀, (c₀.mem_vertices_iff).mpr (List.getElem_mem _)⟩⟩
  have hwalk_reach : ∀ (a b : S) (w : (Combinatorics.Grid.polyominoGraph S).Walk a b)
      (va : ℤ × ℤ) (hva : va ∈ (dominoSquareCell a.1.1 a.1.2).vertices)
      (hvaP : va ∈ (dominoPolyomino S).vertices),
      ∃ vb ∈ (dominoSquareCell b.1.1 b.1.2).vertices, ∃ hvb : vb ∈ (dominoPolyomino S).vertices,
        (dominoPolyomino S).undirectedGraph.Reachable ⟨va, hvaP⟩ ⟨vb, hvb⟩ := by
    intro a b w
    induction w with
    | nil => exact fun va hva hvaP ↦ ⟨va, hva, hvaP, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hadj _ ih =>
      intro va hva hvaP
      obtain ⟨e, hea, heb⟩ := dominoSquareCell_share_of_gridAdj hadj
      have hca : dominoSquareCell a.1.1 a.1.2 ∈ (dominoPolyomino S).cells := by
        rw [dominoPolyomino_cells]; exact mem_image_of_mem _ a.2
      have hcb : dominoSquareCell b.1.1 b.1.2 ∈ (dominoPolyomino S).cells := by
        rw [dominoPolyomino_cells]; exact mem_image_of_mem _ b.2
      have he1a : e.1 ∈ (dominoSquareCell a.1.1 a.1.2).vertices :=
        (dominoSquareCell a.1.1 a.1.2).fst_mem_vertices_of_mem_edges hea
      have he1b : e.1 ∈ (dominoSquareCell b.1.1 b.1.2).vertices :=
        (dominoSquareCell b.1.1 b.1.2).fst_mem_vertices_of_mem_edges heb
      have he1P : e.1 ∈ (dominoPolyomino S).vertices :=
        ((dominoPolyomino S).mem_vertices_iff).mpr ⟨_, hcb, he1b⟩
      have hreach_e1 := polycell_circuit_vertices_reachable dominoGridDigraph_isOriented
        (dominoPolyomino S) hca hva he1a
      obtain ⟨vc, hvc, hvcP, hbc⟩ := ih e.1 he1b he1P
      exact ⟨vc, hvc, hvcP, hreach_e1.trans hbc⟩
  have hcell_reach : ∀ p : S,
      ∃ v ∈ (dominoSquareCell p.1.1 p.1.2).vertices, ∃ hv : v ∈ (dominoPolyomino S).vertices,
        (dominoPolyomino S).undirectedGraph.Reachable r₀ ⟨v, hv⟩ := by
    intro p
    obtain ⟨w⟩ := hS.connected ⟨p₀, hp₀⟩ p
    exact hwalk_reach ⟨p₀, hp₀⟩ p w _ ((c₀.mem_vertices_iff).mpr (List.getElem_mem _)) r₀.2
  have hr : ∀ u : (dominoPolyomino S).vertices,
      (dominoPolyomino S).undirectedGraph.Reachable r₀ u := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc, huc⟩ := ((dominoPolyomino S).mem_vertices_iff).mp hu
    rw [dominoPolyomino_cells, mem_image] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    obtain ⟨v, hvc, _, hrv⟩ := hcell_reach ⟨p, hp⟩
    exact hrv.trans (polycell_circuit_vertices_reachable dominoGridDigraph_isOriented
      (dominoPolyomino S) (by rw [dominoPolyomino_cells]; exact mem_image_of_mem _ hp) hvc huc)
  let _ : Nonempty (dominoPolyomino S).vertices := ⟨r₀⟩
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩

/-- The `2 × 2` square `{(0,0), (1,0), (0,1), (1,1)}` is a `Combinatorics.Grid.IsPolyomino`. -/
theorem square2x2_isPolyomino :
    Combinatorics.Grid.IsPolyomino ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by
  refine ⟨⟨(0, 0), by simp⟩, ?_⟩
  let S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  let r : S := ⟨(0, 0), by simp [S]⟩
  have hadj01 : (Combinatorics.Grid.polyominoGraph S).Adj r ⟨(1, 0), by simp [S]⟩ := by
    rw [Combinatorics.Grid.polyominoGraph_adj, Combinatorics.Grid.gridGraphZ2_adj]; decide
  have hadj02 : (Combinatorics.Grid.polyominoGraph S).Adj r ⟨(0, 1), by simp [S]⟩ := by
    rw [Combinatorics.Grid.polyominoGraph_adj, Combinatorics.Grid.gridGraphZ2_adj]; decide
  have hadj13 : (Combinatorics.Grid.polyominoGraph S).Adj ⟨(1, 0), by simp [S]⟩
      ⟨(1, 1), by simp [S]⟩ := by
    rw [Combinatorics.Grid.polyominoGraph_adj, Combinatorics.Grid.gridGraphZ2_adj]; decide
  have hr : ∀ v : S, (Combinatorics.Grid.polyominoGraph S).Reachable r v := by
    rintro ⟨v, hv⟩
    simp only [S, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl r
    · exact hadj01.reachable
    · exact hadj02.reachable
    · exact hadj01.reachable.trans hadj13.reachable
  let _ : Nonempty S := ⟨r⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

private lemma dominoSquareCell_edge_two_squares (p : ℤ × ℤ) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (hep : e ∈ (dominoSquareCell p.1 p.2).edges) :
    ∃ q : ℤ × ℤ, Combinatorics.Grid.gridGraphZ2.Adj p q ∧
      ∀ r : ℤ × ℤ, e ∈ (dominoSquareCell r.1 r.2).edges ↔ r = p ∨ r = q := by
  rcases p with ⟨p1, p2⟩
  have hmem := dominoSquareCell_edges_equiv.mp hep
  dsimp only at hmem ⊢
  by_cases hpar : (p1 + p2) % 2 = 0
  · simp only [hpar, ↓reduceIte] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨(p1, p2 - 1), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1 + 1, p2), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1, p2 + 1), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1 - 1, p2), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
  · simp only [hpar, ↓reduceIte] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨(p1 - 1, p2), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1, p2 + 1), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1 + 1, p2), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega
    · refine ⟨(p1, p2 - 1), ?_, fun ⟨r1, r2⟩ ↦ ?_⟩
      · rw [Combinatorics.Grid.gridGraphZ2_adj]; omega
      · rw [dominoSquareCell_edges_equiv]; by_cases hr : (r1 + r2) % 2 = 0 <;>
          simp only [hr, ↓reduceIte, Prod.mk.injEq] <;> omega

/-- Every interior edge `e` of `dominoPolyomino S` induces a biface tile of cardinality `2`
consisting of two adjacent unit squares in `S` (`potential1.tex:831-835`). -/
theorem card_dominoPolyomino_tile_eq_two {S : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ (dominoPolyomino S).interiorEdges) :
    ((dominoPolyomino S).tile e).card = 2 ∧
      ∃ p ∈ S, ∃ q ∈ S, Combinatorics.Grid.gridGraphZ2.Adj p q ∧
        (dominoPolyomino S).tile e = {dominoSquareCell p.1 p.2, dominoSquareCell q.1 q.2} := by
  obtain ⟨he_edges, he_nb⟩ := ((dominoPolyomino S).mem_interiorEdges_iff).mp he
  obtain ⟨cp, hcp, hecp⟩ := ((dominoPolyomino S).mem_edges_iff).mp he_edges
  rw [dominoPolyomino_cells, mem_image] at hcp
  obtain ⟨p, hpS, rfl⟩ := hcp
  obtain ⟨q, hadj, hpair⟩ := dominoSquareCell_edge_two_squares p hecp
  have hqS : q ∈ S := by
    by_contra hq_nS
    have htile : (dominoPolyomino S).tile e = {dominoSquareCell p.1 p.2} := by
      ext c; simp only [Polycell.mem_tile_iff, dominoPolyomino_cells, mem_image, mem_singleton]
      constructor
      · rintro ⟨⟨r, hrS, rfl⟩, her⟩
        rcases (hpair r).mp her with rfl | rfl
        · rfl
        · exact False.elim (hq_nS hrS)
      · rintro rfl; exact ⟨⟨p, hpS, rfl⟩, hecp⟩
    exact he_nb (by
      rw [dominoPolyomino_boundary_def, mem_filter]
      exact ⟨he_edges, by rw [htile, card_singleton]⟩)
  have htile :
      (dominoPolyomino S).tile e = {dominoSquareCell p.1 p.2, dominoSquareCell q.1 q.2} := by
    ext c; simp only [Polycell.mem_tile_iff, dominoPolyomino_cells, mem_image, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨⟨r, hrS, rfl⟩, her⟩
      rcases (hpair r).mp her with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨p, hpS, rfl⟩, hecp⟩
      · exact ⟨⟨q, hqS, rfl⟩, (hpair q).mpr (Or.inr rfl)⟩
  have hne : dominoSquareCell p.1 p.2 ≠ dominoSquareCell q.1 q.2 := by
    intro heq
    have hpq : p = q := dominoSquareCell_injective heq
    exact Combinatorics.Grid.gridGraphZ2.loopless.irrefl p (hpq ▸ hadj)
  exact ⟨by rw [htile, card_pair hne], p, hpS, q, hqS, hadj, htile⟩

/-- Every oriented polycell with a balanced boundary admits an integer boundary potential whose
difference across every directed boundary edge equals `1`. -/
theorem boundary_potential_of_hasBalancedBoundary {W : Type*} [DecidableEq W] {G : Digraph W}
    (hG : G.IsOriented) (P : Polycell G) (hb : P.HasBalancedBoundary) :
    ∃ ψ : P.boundaryVertices → ℤ, ∀ (e : W × W) (he : e ∈ P.boundary),
      ψ ⟨e.2, (P.mem_boundaryVertices_iff).mpr ⟨e, he, Or.inr rfl⟩⟩ -
        ψ ⟨e.1, (P.mem_boundaryVertices_iff).mpr ⟨e, he, Or.inl rfl⟩⟩ = 1 := by
  rw [Polycell.hasBalancedBoundary_def] at hb
  let ψ : P.boundaryVertices → ℤ := fun b ↦
    let C := P.boundaryGraph.connectedComponentMk b
    let r := C.exists_rep.choose
    have hr : P.boundaryGraph.Reachable r b :=
      SimpleGraph.ConnectedComponent.exact C.exists_rep.choose_spec
    P.boundaryFlux (fun _ _ ↦ 1) hr.some
  refine ⟨ψ, fun e he ↦ ?_⟩
  let u : P.boundaryVertices := ⟨e.1, (P.mem_boundaryVertices_iff).mpr ⟨e, he, Or.inl rfl⟩⟩
  let v : P.boundaryVertices := ⟨e.2, (P.mem_boundaryVertices_iff).mpr ⟨e, he, Or.inr rfl⟩⟩
  have hne : u ≠ v :=
    (P.boundaryDigraph_isOriented hG).isLoopless.ne_of_adj ((P.boundaryDigraph_adj u v).mpr he)
  have hadj : P.boundaryGraph.Adj u v := (P.boundaryGraph_adj u v).mpr ⟨hne, Or.inl he⟩
  have hcomp : P.boundaryGraph.connectedComponentMk u = P.boundaryGraph.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound hadj.reachable
  set C := P.boundaryGraph.connectedComponentMk u
  let r := C.exists_rep.choose
  have hru : P.boundaryGraph.Reachable r u :=
    SimpleGraph.ConnectedComponent.exact C.exists_rep.choose_spec
  have hrv : P.boundaryGraph.Reachable r v :=
    SimpleGraph.ConnectedComponent.exact (by rw [← hcomp]; exact C.exists_rep.choose_spec)
  let pu := hru.some
  let pv := hrv.some
  have hclosed := hb r ((pu.append (.cons hadj .nil)).append pv.reverse)
  simp only [Polycell.boundaryFlux_def] at hclosed
  rw [walkFlux_append, walkFlux_append, walkFlux_reverse (P.boundaryDigraph_isOriented hG),
    walkFlux_cons, walkFlux_nil, add_zero,
    arcFlux_of_adj _ ((P.boundaryDigraph_adj u v).mpr he)] at hclosed
  have hψu : ψ u = walkFlux P.boundaryDigraph (fun _ _ ↦ 1) pu := by
    dsimp only [ψ]; rw [Polycell.boundaryFlux_def]
  have hwalk_eq :
      ∀ (C₁ C₂ : P.boundaryGraph.ConnectedComponent) (hC : C₁ = C₂)
        (p₁ : P.boundaryGraph.Reachable C₁.exists_rep.choose v)
        (p₂ : P.boundaryGraph.Reachable C₂.exists_rep.choose v),
        walkFlux P.boundaryDigraph (fun _ _ ↦ 1) p₁.some =
          walkFlux P.boundaryDigraph (fun _ _ ↦ 1) p₂.some := by
    intro C₁ C₂ hC p₁ p₂; subst hC; rfl
  have hψv : ψ v = walkFlux P.boundaryDigraph (fun _ _ ↦ 1) pv := by
    dsimp only [ψ]; rw [Polycell.boundaryFlux_def]
    exact hwalk_eq (P.boundaryGraph.connectedComponentMk v) C hcomp.symm _ _
  change ψ v - ψ u = 1
  rw [hψu, hψv]
  omega

private def intSum (f : ℤ → ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then ∑ k ∈ Finset.range n.toNat, f (k : ℤ)
  else - ∑ k ∈ Finset.range (-n).toNat, f (-(k : ℤ) - 1)

private lemma intSum_zero (f : ℤ → ℤ) : intSum f 0 = 0 := by simp [intSum]

private lemma intSum_succ (f : ℤ → ℤ) (n : ℤ) : intSum f (n + 1) - intSum f n = f n := by
  by_cases hn0 : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [intSum, hn0, hn1, ↓reduceIte]
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hto, Finset.sum_range_succ, show (n.toNat : ℤ) = n by omega]; ring
  · by_cases hm1 : n = -1
    · subst hm1; simp [intSum]
    · have hn1 : ¬ (0 ≤ n + 1) := by omega
      simp only [intSum, hn0, hn1, ↓reduceIte]
      have hto : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      rw [hto, Finset.sum_range_succ,
        show -(((-(n + 1)).toNat : ℤ)) - 1 = n by omega]; ring

private lemma intSum_telescope_nat (g : ℤ → ℤ) (m : ℕ) :
    intSum (fun k ↦ g (k + 1) - g k) (m : ℤ) = g m - g 0 := by
  induction m with
  | zero => simp [intSum_zero]
  | succ k ih =>
    have h1 := intSum_succ (fun k ↦ g (k + 1) - g k) (k : ℤ)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
    linarith

private lemma intSum_telescope_neg_nat (g : ℤ → ℤ) (m : ℕ) :
    intSum (fun k ↦ g (k + 1) - g k) (-(m : ℤ)) = g (-m) - g 0 := by
  induction m with
  | zero => simp [intSum_zero]
  | succ k ih =>
    have h1 := intSum_succ (fun k ↦ g (k + 1) - g k) (-(k : ℤ) - 1)
    have hk1 : -(((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 := by omega
    have hk2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [hk1]; rw [hk2] at h1; linarith

private lemma intSum_telescope (g : ℤ → ℤ) (n : ℤ) :
    intSum (fun k ↦ g (k + 1) - g k) n = g n - g 0 := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact intSum_telescope_nat g m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    rw [show n = -(m : ℤ) by omega]
    exact intSum_telescope_neg_nat g m

private lemma dominoGridDigraph_potential_of_cellFlux_eq_zero (G : (ℤ × ℤ) → (ℤ × ℤ) → ℤ)
    (hcells : ∀ i j : ℤ, cellFlux G (dominoSquareCell i j) = 0) :
    ∃ φ : ℤ × ℤ → ℤ, ∀ u v : ℤ × ℤ, dominoGridDigraph.Adj u v → G u v = φ v - φ u := by
  let hstep (x y : ℤ) : ℤ := arcFlux dominoGridDigraph G (x, y) (x + 1, y)
  let vstep (x y : ℤ) : ℤ := arcFlux dominoGridDigraph G (x, y) (x, y + 1)
  have hrect : ∀ x y : ℤ, hstep x (y + 1) - hstep x y = vstep (x + 1) y - vstep x y := by
    intro x y
    have h0 := hcells x y
    rw [cellFlux_def] at h0
    by_cases hpar : (x + y) % 2 = 0
    · have hc_edges : (dominoSquareCell x y).edges =
          {((x, y), (x + 1, y)), ((x + 1, y), (x + 1, y + 1)),
           ((x + 1, y + 1), (x, y + 1)), ((x, y + 1), (x, y))} := by
        ext e; rw [dominoSquareCell_edges_equiv]; simp [hpar, mem_insert, mem_singleton]
      rw [hc_edges] at h0
      have hd1 : dominoGridDigraph.Adj (x, y) (x + 1, y) := by simp [dominoGridDigraph_adj, hpar]
      have hd2 : dominoGridDigraph.Adj (x + 1, y) (x + 1, y + 1) := by
        simp [dominoGridDigraph_adj]; omega
      have hd3 : dominoGridDigraph.Adj (x + 1, y + 1) (x, y + 1) := by
        simp [dominoGridDigraph_adj]; omega
      have hd4 : dominoGridDigraph.Adj (x, y + 1) (x, y) := by simp [dominoGridDigraph_adj, hpar]
      have hn1 : ¬ dominoGridDigraph.Adj (x, y) (x, y + 1) := dominoGridDigraph_isOriented hd4
      have hn2 : ¬ dominoGridDigraph.Adj (x, y + 1) (x + 1, y + 1) :=
        dominoGridDigraph_isOriented hd3
      simp only [hstep, vstep, arcFlux_of_adj _ hd1, arcFlux_of_adj _ hd2,
        arcFlux_of_not_adj _ hn1, arcFlux_of_not_adj _ hn2]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h0
      · dsimp only at h0; omega
      all_goals simp [Prod.mk.injEq]
    · have hc_edges : (dominoSquareCell x y).edges =
          {((x, y), (x, y + 1)), ((x, y + 1), (x + 1, y + 1)),
           ((x + 1, y + 1), (x + 1, y)), ((x + 1, y), (x, y))} := by
        ext e; rw [dominoSquareCell_edges_equiv]; simp [hpar, mem_insert, mem_singleton]
      rw [hc_edges] at h0
      have hd1 : dominoGridDigraph.Adj (x, y) (x, y + 1) := by simp [dominoGridDigraph_adj, hpar]
      have hd2 : dominoGridDigraph.Adj (x, y + 1) (x + 1, y + 1) := by
        simp [dominoGridDigraph_adj]; omega
      have hd3 : dominoGridDigraph.Adj (x + 1, y + 1) (x + 1, y) := by
        simp [dominoGridDigraph_adj]; omega
      have hd4 : dominoGridDigraph.Adj (x + 1, y) (x, y) := by simp [dominoGridDigraph_adj, hpar]
      have hn1 : ¬ dominoGridDigraph.Adj (x, y) (x + 1, y) := dominoGridDigraph_isOriented hd4
      have hn2 : ¬ dominoGridDigraph.Adj (x + 1, y) (x + 1, y + 1) :=
        dominoGridDigraph_isOriented hd3
      simp only [hstep, vstep, arcFlux_of_adj _ hd1, arcFlux_of_adj _ hd2,
        arcFlux_of_not_adj _ hn1, arcFlux_of_not_adj _ hn2]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h0
      · dsimp only at h0; omega
      all_goals simp [Prod.mk.injEq]
  let φ (p : ℤ × ℤ) : ℤ := intSum (fun x ↦ hstep x 0) p.1 + intSum (fun y ↦ vstep p.1 y) p.2
  have hv : ∀ x y : ℤ, φ (x, y + 1) - φ (x, y) = vstep x y := fun x y ↦ by
    dsimp only [φ]; rw [← intSum_succ (fun j ↦ vstep x j) y]; ring
  have hh : ∀ x y : ℤ, φ (x + 1, y) - φ (x, y) = hstep x y := fun x y ↦ by
    dsimp only [φ]
    have hs1 := intSum_succ (fun k ↦ hstep k 0) x
    have hdiff : intSum (fun j ↦ vstep (x + 1) j) y - intSum (fun j ↦ vstep x j) y =
        intSum (fun j ↦ vstep (x + 1) j - vstep x j) y := by
      by_cases hy : 0 ≤ y <;> simp only [intSum, hy, ↓reduceIte, Finset.sum_sub_distrib]; ring
    have hsub : intSum (fun j ↦ vstep (x + 1) j - vstep x j) y = hstep x y - hstep x 0 := by
      have heq : (fun j ↦ vstep (x + 1) j - vstep x j) =
          (fun j ↦ hstep x (j + 1) - hstep x j) := funext fun j ↦ (hrect x j).symm
      rw [heq, intSum_telescope]
    linarith
  refine ⟨φ, fun ⟨u1, u2⟩ ⟨v1, v2⟩ huv ↦ ?_⟩
  rcases (dominoGridDigraph_adj _ _).mp huv with
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · have hv' : (v1, v2) = (u1 + 1, u2) := Prod.ext h1 h2
    rw [hv'] at huv ⊢
    have hhu := hh u1 u2
    simp only [hstep, arcFlux_of_adj _ huv] at hhu; exact hhu.symm
  · have hu' : (u1, u2) = (v1 + 1, v2) := Prod.ext h1 h2
    rw [hu'] at huv ⊢
    have hnot : ¬ dominoGridDigraph.Adj (v1, v2) (v1 + 1, v2) :=
      dominoGridDigraph_isOriented huv
    have hhv := hh v1 v2
    simp only [hstep, arcFlux_of_not_adj _ hnot] at hhv; omega
  · have hv' : (v1, v2) = (u1, u2 + 1) := Prod.ext h1 h2
    rw [hv'] at huv ⊢
    have hvu := hv u1 u2
    simp only [vstep, arcFlux_of_adj _ huv] at hvu; exact hvu.symm
  · have hu' : (u1, u2) = (v1, v2 + 1) := Prod.ext h1 h2
    rw [hu'] at huv ⊢
    have hnot : ¬ dominoGridDigraph.Adj (v1, v2) (v1, v2 + 1) :=
      dominoGridDigraph_isOriented huv
    have hvv := hv v1 v2
    simp only [vstep, arcFlux_of_not_adj _ hnot] at hvv; omega

/-- **Balanced boundary implies contractibility for domino polyominoes** (`potential1.tex:842-844`):
for every finite square set `S : Finset (ℤ × ℤ)`, if `dominoPolyomino S` has balanced boundary
(even in the presence of balanced holes), then `dominoPolyomino S` is contractible. -/
theorem dominoPolyomino_isContractible_of_hasBalancedBoundary (S : Finset (ℤ × ℤ))
    (hb : (dominoPolyomino S).HasBalancedBoundary) :
    (dominoPolyomino S).IsContractible := by
  rw [Polycell.isContractible_def]
  refine ⟨hb, fun C hCb ↦ ⟨fun hT c hc ↦
    (dominoPolyomino S).cellFlux_eq_zero_of_isTension dominoGridDigraph_isOriented hT hc,
    fun hcells ↦ ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := boundary_potential_of_hasBalancedBoundary dominoGridDigraph_isOriented
    (dominoPolyomino S) hb
  let psiExt (v : ℤ × ℤ) : ℤ :=
    if hv : v ∈ (dominoPolyomino S).boundaryVertices then ψ ⟨v, hv⟩ else 0
  have hpsiExt : ∀ e ∈ (dominoPolyomino S).boundary, psiExt e.2 - psiExt e.1 = 1 := by
    intro e he
    have h1 := (Polycell.mem_boundaryVertices_iff _).mpr ⟨e, he, Or.inl rfl⟩
    have h2 := (Polycell.mem_boundaryVertices_iff _).mpr ⟨e, he, Or.inr rfl⟩
    simp only [psiExt, h1, h2, ↓reduceDIte]
    exact hψ e he
  let G (u v : ℤ × ℤ) : ℤ :=
    if (u, v) ∈ (dominoPolyomino S).edges then C u v else psiExt v - psiExt u
  have hG_cells : ∀ i j : ℤ, cellFlux G (dominoSquareCell i j) = 0 := by
    intro i j
    by_cases hij : (i, j) ∈ S
    · have hcP : dominoSquareCell i j ∈ (dominoPolyomino S).cells := by
        rw [dominoPolyomino_cells]; exact mem_image_of_mem _ hij
      have heq : cellFlux G (dominoSquareCell i j) = cellFlux C (dominoSquareCell i j) := by
        rw [cellFlux_def, cellFlux_def]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heP : e ∈ (dominoPolyomino S).edges :=
          ((dominoPolyomino S).mem_edges_iff).mpr ⟨_, hcP, he⟩
        simp only [G, heP, ↓reduceIte]
      rw [heq, hcells _ hcP]
    · have hgrad : ∀ e ∈ (dominoSquareCell i j).edges, G e.1 e.2 = psiExt e.2 - psiExt e.1 := by
        intro e he
        by_cases heP : e ∈ (dominoPolyomino S).edges
        · obtain ⟨_, _, hpair⟩ := dominoSquareCell_edge_two_squares (i, j) he
          obtain ⟨cp, hcp, hecp⟩ := ((dominoPolyomino S).mem_edges_iff).mp heP
          rw [dominoPolyomino_cells, mem_image] at hcp
          obtain ⟨p, hpS, rfl⟩ := hcp
          have htile : (dominoPolyomino S).tile e = {dominoSquareCell p.1 p.2} := by
            ext c
            simp only [Polycell.mem_tile_iff, dominoPolyomino_cells, mem_image, mem_singleton]
            constructor
            · rintro ⟨⟨r, hrS, rfl⟩, her⟩
              rcases (hpair r).mp her with rfl | rfl
              · exact False.elim (hij hrS)
              · rcases (hpair p).mp hecp with rfl | rfl
                · exact False.elim (hij hpS)
                · rfl
            · rintro rfl; exact ⟨⟨p, hpS, rfl⟩, hecp⟩
          have heB : e ∈ (dominoPolyomino S).boundary := by
            rw [dominoPolyomino_boundary_def, mem_filter]
            exact ⟨heP, by rw [htile, card_singleton]⟩
          simp only [G, heP, ↓reduceIte, hCb e heB, (hpsiExt e heB).symm]
        · simp only [G, heP, ↓reduceIte]
      rw [cellFlux_def, Finset.sum_congr rfl hgrad]
      by_cases hpar : (i + j) % 2 = 0
      · have hc_edges : (dominoSquareCell i j).edges =
            {((i, j), (i + 1, j)), ((i + 1, j), (i + 1, j + 1)),
             ((i + 1, j + 1), (i, j + 1)), ((i, j + 1), (i, j))} := by
          ext e; rw [dominoSquareCell_edges_equiv]; simp [hpar, mem_insert, mem_singleton]
        rw [hc_edges, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_singleton]
        · dsimp only; ring
        all_goals simp [Prod.mk.injEq]
      · have hc_edges : (dominoSquareCell i j).edges =
            {((i, j), (i, j + 1)), ((i, j + 1), (i + 1, j + 1)),
             ((i + 1, j + 1), (i + 1, j)), ((i + 1, j), (i, j))} := by
          ext e; rw [dominoSquareCell_edges_equiv]; simp [hpar, mem_insert, mem_singleton]
        rw [hc_edges, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_singleton]
        · dsimp only; ring
        all_goals simp [Prod.mk.injEq]
  obtain ⟨φ, hφ⟩ := dominoGridDigraph_potential_of_cellFlux_eq_zero G hG_cells
  refine (dominoPolyomino S).isTension_of_potential dominoGridDigraph_isOriented C (fun v ↦ φ v.1)
    fun u v huv ↦ ?_
  have hadj : dominoGridDigraph.Adj u.1 v.1 := (dominoPolyomino S).adj_of_mem_edges huv
  have h1 := hφ u.1 v.1 hadj
  dsimp only [G] at h1
  simp only [huv, ↓reduceIte] at h1
  exact h1

/-- Connectedness of `Ā_P` and order-faithful distributive-lattice structure for any full
balanced-boundary tilable domino polyomino (`potential1.tex:568-571, 738-751, 831-847`). -/
theorem dominoPolyomino_connected_and_distribLattice {S : Finset (ℤ × ℤ)}
    (hS : Combinatorics.Grid.IsPolyomino S) (hb : (dominoPolyomino S).HasBalancedBoundary)
    (hfull : (dominoPolyomino S).IsFull) (ν : (dominoPolyomino S).boundaryVertices)
    (htil : (dominoPolyomino S).IsTilable) :
    ((dominoPolyomino S).undirectedFlipGraph dominoGridDigraph_isOriented
        (dominoPolyomino_isKRegular S) (dominoPolyomino_isContractible_of_hasBalancedBoundary S hb)
        (dominoPolyomino_uniqueTileEdge S)
        (dominoPolyomino_isConnected_of_isPolyomino hS) ν).Connected ∧
      ∃ L : DistribLattice (dominoPolyomino S).Tiling,
        ∀ Q₁ Q₂, @LE.le _ L.toLE Q₁ Q₂ ↔
          (dominoPolyomino S).flipLe dominoGridDigraph_isOriented (dominoPolyomino_isKRegular S)
            (dominoPolyomino_isContractible_of_hasBalancedBoundary S hb)
            (dominoPolyomino_uniqueTileEdge S)
            (dominoPolyomino_isConnected_of_isPolyomino hS) ν Q₁ Q₂ := by
  have hC := dominoPolyomino_isContractible_of_hasBalancedBoundary S hb
  have hconn := dominoPolyomino_isConnected_of_isPolyomino hS
  exact ⟨(dominoPolyomino S).connected_undirectedFlipGraph_of_isFull dominoGridDigraph_isOriented
      (dominoPolyomino_isKRegular S) hC (dominoPolyomino_uniqueTileEdge S) hconn hfull ν htil,
    (dominoPolyomino S).fullFlipDistribLattice dominoGridDigraph_isOriented
      (dominoPolyomino_isKRegular S) hC (dominoPolyomino_uniqueTileEdge S) hconn hfull ν,
    fun Q₁ Q₂ ↦ (dominoPolyomino S).fullFlipDistribLattice_le_iff dominoGridDigraph_isOriented
      (dominoPolyomino_isKRegular S) hC (dominoPolyomino_uniqueTileEdge S) hconn hfull ν Q₁ Q₂⟩

end

end Papers.arxiv_2101_08347
