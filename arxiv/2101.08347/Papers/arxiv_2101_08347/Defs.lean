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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Core Definitions

Core definitions for Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height
Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003), Sections 1–2:
elementary directed circuits (`DirectedCircuit`), undirected travels and fluxes (`walkFlux`),
polycells (`Polycell`), tiles and tilings (`Polycell.tile`, `Polycell.Tiling`), tensions,
balanced boundaries, and contractibility (`Polycell.IsContractible`).

## Main declarations

- `DirectedCircuit`: elementary directed circuit in a digraph `D : Digraph V`.
- `walkFlux`: flux of an integer flow along a walk in `D.toSimpleGraphInclusive`.
- `cellFlux`: flux of an integer flow around a directed circuit `c`.
- `Polycell`: finite set of elementary directed circuits together with a distinguished boundary.
- `Polycell.Tiling`: partition of the cells of a polycell into tiles.
- `Polycell.tilingEquivValidEdgeSet`: bijection between tilings and edge-hitting sets under
  `Polycell.UniqueTileEdge`.
- `Polycell.IsTension`, `Polycell.HasBalancedBoundary`, `Polycell.IsContractible`.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

/-! ### Elementary directed circuits -/

/-- An elementary directed circuit (cell) in a digraph `D`: a nonempty duplicate-free cyclic
list of vertices such that consecutive vertices in cyclic order are joined by arcs of `D`. -/
@[ext]
structure DirectedCircuit {V : Type*} (D : Digraph V) where
  /-- The cyclic list of distinct vertices around the circuit. -/
  verts : List V
  /-- An elementary circuit has at least one vertex. -/
  nonempty : verts ≠ []
  /-- An elementary circuit visits no vertex twice. -/
  nodup : verts.Nodup
  /-- Each consecutive pair in cyclic order is an arc of `D`. -/
  adj_next : ∀ i : Fin verts.length,
    D.Adj verts[i]
      (verts[(i.1 + 1) % verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr nonempty)))

namespace DirectedCircuit

variable {V : Type*} {D : Digraph V}

/-- The length (number of vertices / edges) of a directed circuit. -/
abbrev length (c : DirectedCircuit D) : ℕ := c.verts.length

/-- Definitional unfolding of `DirectedCircuit.length`. -/
lemma length_def (c : DirectedCircuit D) : c.length = c.verts.length := by rfl

/-- A directed circuit has positive length. -/
lemma length_pos (c : DirectedCircuit D) : 0 < c.verts.length :=
  List.length_pos_iff.mpr c.nonempty

/-- In an oriented digraph (loopless and asymmetric), every elementary directed circuit has
length at least `3`. -/
theorem three_le_length (hD : D.IsOriented) (c : DirectedCircuit D) : 3 ≤ c.length := by
  have hpos := c.length_pos
  by_contra hlt
  push Not at hlt
  have hcase : c.verts.length = 1 ∨ c.verts.length = 2 := by
    rw [length_def] at hlt; omega
  rcases hcase with h1 | h2
  · have hadj := c.adj_next ⟨0, by omega⟩
    have hidx : (0 + 1) % c.verts.length = 0 := by rw [h1]
    simp only [hidx] at hadj
    exact hD.isLoopless _ hadj
  · have h01 := c.adj_next ⟨0, by omega⟩
    have h10 := c.adj_next ⟨1, by omega⟩
    have hi0 : (0 + 1) % c.verts.length = 1 := by rw [h2]
    have hi1 : (1 + 1) % c.verts.length = 0 := by rw [h2]
    simp only [hi0] at h01
    simp only [hi1] at h10
    exact hD h01 h10

/-- The ordered list of directed edges around the circuit `c`. -/
def edgeList (c : DirectedCircuit D) : List (V × V) :=
  List.ofFn fun i : Fin c.verts.length ↦
    (c.verts[i], c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))

/-- Definitional unfolding of `DirectedCircuit.edgeList`. -/
lemma edgeList_def (c : DirectedCircuit D) :
    c.edgeList = List.ofFn fun i : Fin c.verts.length ↦
      (c.verts[i], c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by rfl

/-- The length of `c.edgeList` equals `c.length`. -/
@[simp] lemma length_edgeList (c : DirectedCircuit D) : c.edgeList.length = c.length := by
  simp [edgeList_def, length_def]

/-- The directed edges of an elementary circuit are pairwise distinct. -/
lemma edgeList_nodup (c : DirectedCircuit D) : c.edgeList.Nodup := by
  rw [edgeList_def, List.nodup_ofFn]
  intro i j hij
  have hfst : c.verts[i] = c.verts[j] := congrArg Prod.fst hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff c.nodup).mp hfst)

/-- Membership in `c.edgeList` in terms of cyclic vertex indices. -/
lemma mem_edgeList_iff (c : DirectedCircuit D) {e : V × V} :
    e ∈ c.edgeList ↔ ∃ i : Fin c.verts.length,
      e = (c.verts[i], c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  rw [edgeList_def, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- The finite set of directed edges of `c`. -/
def edges [DecidableEq V] (c : DirectedCircuit D) : Finset (V × V) := c.edgeList.toFinset

/-- Definitional unfolding of `DirectedCircuit.edges`. -/
lemma edges_def [DecidableEq V] (c : DirectedCircuit D) : c.edges = c.edgeList.toFinset := by rfl

/-- Membership in `c.edges` coincides with membership in `c.edgeList`. -/
@[simp] lemma mem_edges_iff [DecidableEq V] (c : DirectedCircuit D) {e : V × V} :
    e ∈ c.edges ↔ ∃ i : Fin c.verts.length,
      e = (c.verts[i], c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  rw [edges_def, List.mem_toFinset, mem_edgeList_iff]

/-- The number of edges of `c` equals its length. -/
@[simp] lemma card_edges [DecidableEq V] (c : DirectedCircuit D) : c.edges.card = c.length := by
  rw [edges_def, List.toFinset_card_of_nodup c.edgeList_nodup, length_edgeList]

/-- Every edge of `c` is an arc of `D`. -/
lemma adj_of_mem_edges [DecidableEq V] (c : DirectedCircuit D) {e : V × V} (he : e ∈ c.edges) :
    D.Adj e.1 e.2 := by
  obtain ⟨i, rfl⟩ := (c.mem_edges_iff).mp he
  exact c.adj_next i

/-- The finite set of vertices of `c`. -/
def vertices [DecidableEq V] (c : DirectedCircuit D) : Finset V := c.verts.toFinset

/-- Definitional unfolding of `DirectedCircuit.vertices`. -/
lemma vertices_def [DecidableEq V] (c : DirectedCircuit D) : c.vertices = c.verts.toFinset := by rfl

/-- Membership in `c.vertices` coincides with membership in `c.verts`. -/
@[simp] lemma mem_vertices_iff [DecidableEq V] (c : DirectedCircuit D) {v : V} :
    v ∈ c.vertices ↔ v ∈ c.verts := by
  rw [vertices_def, List.mem_toFinset]

/-- The number of vertices of `c` equals its length. -/
@[simp] lemma card_vertices [DecidableEq V] (c : DirectedCircuit D) :
    c.vertices.card = c.length := by
  rw [vertices_def, List.toFinset_card_of_nodup c.nodup, length_def]

/-- The source endpoint of every edge of `c` belongs to `c.vertices`. -/
lemma fst_mem_vertices_of_mem_edges [DecidableEq V] (c : DirectedCircuit D) {e : V × V}
    (he : e ∈ c.edges) : e.1 ∈ c.vertices := by
  obtain ⟨i, rfl⟩ := (c.mem_edges_iff).mp he
  exact (c.mem_vertices_iff).mpr (List.getElem_mem _)

/-- The target endpoint of every edge of `c` belongs to `c.vertices`. -/
lemma snd_mem_vertices_of_mem_edges [DecidableEq V] (c : DirectedCircuit D) {e : V × V}
    (he : e ∈ c.edges) : e.2 ∈ c.vertices := by
  obtain ⟨i, rfl⟩ := (c.mem_edges_iff).mp he
  exact (c.mem_vertices_iff).mpr (List.getElem_mem _)

/-- Every vertex of `c` has a unique outgoing edge in `c.edges`. -/
theorem existsUnique_out_edge [DecidableEq V] (c : DirectedCircuit D) {v : V}
    (hv : v ∈ c.vertices) : ∃! w : V, (v, w) ∈ c.edges := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((c.mem_vertices_iff).mp hv)
  refine ⟨c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos),
    (c.mem_edges_iff).mpr ⟨⟨i, hi⟩, rfl⟩, ?_⟩
  intro w hw
  obtain ⟨j, hj⟩ := (c.mem_edges_iff).mp hw
  have h1 : c.verts[i] = c.verts[j] := congrArg Prod.fst hj
  have hij : i = j.1 := (List.Nodup.getElem_inj_iff c.nodup).mp h1
  subst hij
  exact congrArg Prod.snd hj

/-- Every vertex of `c` has a unique incoming edge in `c.edges`. -/
theorem existsUnique_in_edge [DecidableEq V] (c : DirectedCircuit D) {v : V}
    (hv : v ∈ c.vertices) : ∃! u : V, (u, v) ∈ c.edges := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((c.mem_vertices_iff).mp hv)
  have hn : 0 < c.verts.length := c.length_pos
  let idx : Fin c.verts.length := ⟨(i + c.verts.length - 1) % c.verts.length, Nat.mod_lt _ hn⟩
  have hnext : (idx.1 + 1) % c.verts.length = i := by
    dsimp [idx]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (0 + c.verts.length - 1) % c.verts.length = c.verts.length - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : c.verts.length - 1 + 1 = c.verts.length := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (i + c.verts.length - 1) % c.verts.length = i - 1 := by
        have hEq : i + c.verts.length - 1 = (i - 1) + c.verts.length := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < c.verts.length by omega)]
      rw [h1]
      have h2 : i - 1 + 1 = i := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  refine ⟨c.verts[idx], (c.mem_edges_iff).mpr ⟨idx, by simp [hnext]⟩, ?_⟩
  intro u hu
  obtain ⟨j, hj⟩ := (c.mem_edges_iff).mp hu
  have h2 : c.verts[i] = c.verts[(j.1 + 1) % c.verts.length]'(Nat.mod_lt _ hn) :=
    congrArg Prod.snd hj
  have hmod : i = (j.1 + 1) % c.verts.length := (List.Nodup.getElem_inj_iff c.nodup).mp h2
  have hjeq : j.1 = idx.1 := by
    dsimp [idx]
    by_cases hjlast : j.1 + 1 = c.verts.length
    · have hi0 : i = 0 := by rw [hmod, hjlast, Nat.mod_self]
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show c.verts.length - 1 < c.verts.length by omega)]
      omega
    · have hjlt : j.1 + 1 < c.verts.length := by omega
      have hi' : i = j.1 + 1 := by rw [hmod, Nat.mod_eq_of_lt hjlt]
      have hEq : i + c.verts.length - 1 = j.1 + c.verts.length := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have h1 : u = c.verts[j] := congrArg Prod.fst hj
  rw [h1]; exact congrArg (fun x : Fin c.verts.length ↦ c.verts[x]) (Fin.ext hjeq)

end DirectedCircuit

/-- Decidable equality on `DirectedCircuit D` induced by equality of vertex lists. -/
scoped instance instDecidableEqDirectedCircuit {V : Type*} [DecidableEq V] {D : Digraph V} :
    DecidableEq (DirectedCircuit D) := fun c₁ c₂ ↦
  decidable_of_iff (c₁.verts = c₂.verts) ⟨DirectedCircuit.ext, congrArg DirectedCircuit.verts⟩

/-! ### Undirected travels and fluxes -/

/-- Contribution of a single undirected step `(a, b)` to the flux of flow `C` in digraph `D`:
`+C a b` if `(a, b)` is a forward arc of `D`, and `-C b a` otherwise. -/
noncomputable def arcFlux {V : Type*} (D : Digraph V) (C : V → V → ℤ) (a b : V) : ℤ :=
  @ite ℤ (D.Adj a b) (Classical.propDecidable _) (C a b) (-C b a)

/-- When `(a, b)` is a forward arc of `D`, `arcFlux D C a b = C a b`. -/
@[simp] theorem arcFlux_of_adj {V : Type*} {D : Digraph V} (C : V → V → ℤ) {a b : V}
    (h : D.Adj a b) : arcFlux D C a b = C a b := by
  classical
  change @ite ℤ (D.Adj a b) (Classical.propDecidable _) (C a b) (-C b a) = C a b
  simp [h]

/-- When `(a, b)` is not a forward arc of `D`, `arcFlux D C a b = -C b a`. -/
@[simp] theorem arcFlux_of_not_adj {V : Type*} {D : Digraph V} (C : V → V → ℤ) {a b : V}
    (h : ¬ D.Adj a b) : arcFlux D C a b = -C b a := by
  classical
  change @ite ℤ (D.Adj a b) (Classical.propDecidable _) (C a b) (-C b a) = -C b a
  simp [h]

/-- The flux of an integer flow `C : V → V → ℤ` along an undirected walk (travel) `p` in
`D.toSimpleGraphInclusive`: each step `(a, b)` contributes `+C a b` if `(a, b)` is a forward
arc of `D`, and `-C b a` otherwise. -/
noncomputable def walkFlux {V : Type*} (D : Digraph V) (C : V → V → ℤ) :
    ∀ {u v : V}, D.toSimpleGraphInclusive.Walk u v → ℤ
  | _, _, .nil => 0
  | _, _, .cons (u := a) (v := b) _ p => arcFlux D C a b + walkFlux D C p

/-- Flux along the empty travel is `0`. -/
@[simp] lemma walkFlux_nil {V : Type*} (D : Digraph V) (C : V → V → ℤ) (u : V) :
    walkFlux D C (.nil : D.toSimpleGraphInclusive.Walk u u) = 0 := by rfl

/-- Flux along a one-step cons travel. -/
@[simp] lemma walkFlux_cons {V : Type*} (D : Digraph V) (C : V → V → ℤ) {a b c : V}
    (h : D.toSimpleGraphInclusive.Adj a b) (p : D.toSimpleGraphInclusive.Walk b c) :
    walkFlux D C (.cons h p) = arcFlux D C a b + walkFlux D C p := by rfl

/-- Copying endpoints of a walk preserves its flux. -/
@[simp] theorem walkFlux_copy {V : Type*} (D : Digraph V) (C : V → V → ℤ) {u v u' v' : V}
    (p : D.toSimpleGraphInclusive.Walk u v) (hu : u = u') (hv : v = v') :
    walkFlux D C (p.copy hu hv) = walkFlux D C p := by
  subst hu; subst hv; rfl

/-- Flux is additive under concatenation of travels (`potential1.tex:197`). -/
@[simp] theorem walkFlux_append {V : Type*} (D : Digraph V) (C : V → V → ℤ) {u v w : V}
    (p : D.toSimpleGraphInclusive.Walk u v) (q : D.toSimpleGraphInclusive.Walk v w) :
    walkFlux D C (p.append q) = walkFlux D C p + walkFlux D C q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- In an oriented digraph, reversing a travel negates its flux. -/
@[simp] theorem walkFlux_reverse {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    (C : V → V → ℤ) {u v : V} (p : D.toSimpleGraphInclusive.Walk u v) :
    walkFlux D C p.reverse = -walkFlux D C p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkFlux_append, ih, walkFlux_cons, walkFlux_nil,
      add_zero]
    have hdisj : D.Adj _ _ ∨ D.Adj _ _ := h.2
    rcases hdisj with hab | hba
    · have hnba : ¬ D.Adj _ _ := hD hab
      simp [hab, hnba]
    · have hnab : ¬ D.Adj _ _ := hD hba
      simp [hba, hnab]

/-- If `C` is the discrete gradient of a potential `φ` on all arcs of an oriented digraph `D`,
then the flux of `C` along any travel from `u` to `v` equals `φ v - φ u`. -/
theorem walkFlux_of_potential {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    (C : V → V → ℤ) (φ : V → ℤ) (hφ : ∀ u v, D.Adj u v → C u v = φ v - φ u)
    {u v : V} (p : D.toSimpleGraphInclusive.Walk u v) :
    walkFlux D C p = φ v - φ u := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkFlux_cons, ih]
    have hdisj : D.Adj _ _ ∨ D.Adj _ _ := h.2
    rcases hdisj with hab | hba
    · rw [arcFlux_of_adj _ hab, hφ _ _ hab]; ring
    · have hnab : ¬ D.Adj _ _ := hD hba
      rw [arcFlux_of_not_adj _ hnab, hφ _ _ hba]; ring

/-- Flux is additive in the flow. -/
theorem walkFlux_add {V : Type*} (D : Digraph V) (C₁ C₂ : V → V → ℤ) {u v : V}
    (p : D.toSimpleGraphInclusive.Walk u v) :
    walkFlux D (fun a b ↦ C₁ a b + C₂ a b) p = walkFlux D C₁ p + walkFlux D C₂ p := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [walkFlux_cons, walkFlux_cons, walkFlux_cons, ih]
    by_cases hab : D.Adj a b
    · simp only [arcFlux_of_adj _ hab]; ring
    · simp only [arcFlux_of_not_adj _ hab]; ring

/-- The flux of an integer flow `C` around a directed circuit `c` (turning around `c` in its
forward direction). -/
def cellFlux {V : Type*} [DecidableEq V] {D : Digraph V} (C : V → V → ℤ)
    (c : DirectedCircuit D) : ℤ :=
  ∑ e ∈ c.edges, C e.1 e.2

/-- Definitional unfolding of `cellFlux`. -/
lemma cellFlux_def {V : Type*} [DecidableEq V] {D : Digraph V} (C : V → V → ℤ)
    (c : DirectedCircuit D) : cellFlux C c = ∑ e ∈ c.edges, C e.1 e.2 := by rfl

/-- The walk along `c` from vertex index `k` (with `k ≤ c.verts.length`) back to `c.verts[0]`. -/
private def circuitTailWalk {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    (c : DirectedCircuit D) :
    ∀ k : ℕ, (hk : k ≤ c.verts.length) →
      D.toSimpleGraphInclusive.Walk
        (c.verts[k % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[0]'c.length_pos)
  | k, hk =>
    if hlt : k < c.verts.length then
      have hmod : k % c.verts.length = k := Nat.mod_eq_of_lt hlt
      have hadjD : D.Adj (c.verts[k % c.verts.length]'(Nat.mod_lt _ c.length_pos))
          (c.verts[(k + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
        simp only [hmod]
        exact c.adj_next ⟨k, hlt⟩
      have hadj : D.toSimpleGraphInclusive.Adj
          (c.verts[k % c.verts.length]'(Nat.mod_lt _ c.length_pos))
          (c.verts[(k + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) :=
        ⟨hD.isLoopless.ne_of_adj hadjD, Or.inl hadjD⟩
      SimpleGraph.Walk.cons hadj (circuitTailWalk hD c (k + 1) (by omega))
    else
      have heq : k = c.verts.length := by omega
      have h0 : c.verts[k % c.verts.length]'(Nat.mod_lt _ c.length_pos) =
          c.verts[0]'c.length_pos := by
        congr 1; rw [heq, Nat.mod_self]
      SimpleGraph.Walk.nil.copy h0.symm rfl
termination_by k _ => c.verts.length - k

/-- The closed travel `T_c` turning once around `c` starting at `c.verts[0]`. -/
def DirectedCircuit.closedWalk {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    (c : DirectedCircuit D) :
    D.toSimpleGraphInclusive.Walk (c.verts[0]'c.length_pos) (c.verts[0]'c.length_pos) :=
  (circuitTailWalk hD c 0 (Nat.zero_le _)).copy (by congr 1) rfl

private lemma walkFlux_circuitTailWalk {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) (C : V → V → ℤ) (c : DirectedCircuit D) :
    ∀ k : ℕ, (hk : k ≤ c.verts.length) →
      walkFlux D C (circuitTailWalk hD c k hk) =
        ∑ i ∈ Finset.Ico k c.verts.length,
          if hi : i < c.verts.length then
            C (c.verts[i]'hi) (c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
          else 0 := by
  intro k hk
  induction hrem : c.verts.length - k generalizing k with
  | zero =>
    have heq : k = c.verts.length := by omega
    subst heq
    unfold circuitTailWalk
    simp only [lt_self_iff_false, ↓reduceDIte, Ico_self, sum_empty, walkFlux_copy, walkFlux_nil]
  | succ m ih =>
    have hlt : k < c.verts.length := by omega
    unfold circuitTailWalk
    simp only [hlt, ↓reduceDIte]
    erw [walkFlux_cons]
    rw [ih (k + 1) (by omega) (by omega)]
    have hmod : k % c.verts.length = k := Nat.mod_eq_of_lt hlt
    have hadj : D.Adj (c.verts[k % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[(k + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
      simp only [hmod]
      exact c.adj_next ⟨k, hlt⟩
    rw [arcFlux_of_adj _ hadj]
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    simp only [hmod, hlt, ↓reduceDIte]

/-- The flux along the closed travel `c.closedWalk` equals `cellFlux C c`. -/
theorem walkFlux_closedWalk_eq_cellFlux {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) (C : V → V → ℤ) (c : DirectedCircuit D) :
    walkFlux D C (c.closedWalk hD) = cellFlux C c := by
  unfold DirectedCircuit.closedWalk
  rw [walkFlux_copy, walkFlux_circuitTailWalk hD C c 0 (Nat.zero_le _)]
  rw [cellFlux_def, DirectedCircuit.edges_def, List.sum_toFinset _ c.edgeList_nodup,
    DirectedCircuit.edgeList_def, List.map_ofFn, List.sum_ofFn]
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, i.2, ↓reduceDIte]; rfl

/-! ### Polycells, tiles, tilings, tensions, and contractibility -/

/-- A finite polycell `P` in a digraph `D`: a finite set of elementary directed circuits (cells)
together with a distinguished subset `boundary ⊆ edges` (`potential1.tex:273-281`). -/
structure Polycell {V : Type*} [DecidableEq V] (D : Digraph V) where
  /-- The finite set of cells (elementary directed circuits) comprising the polycell. -/
  cells : Finset (DirectedCircuit D)
  /-- The distinguished boundary edge set `∂P`. -/
  boundary : Finset (V × V)
  /-- Every boundary edge is an edge of some cell in `P`. -/
  boundary_sub : boundary ⊆ cells.biUnion DirectedCircuit.edges

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-- The finite set of all directed edges of cells in `P`. -/
def edges (P : Polycell D) : Finset (V × V) := P.cells.biUnion DirectedCircuit.edges

/-- Definitional unfolding of `Polycell.edges`. -/
lemma edges_def (P : Polycell D) : P.edges = P.cells.biUnion DirectedCircuit.edges := by rfl

/-- Membership in `P.edges`. -/
@[simp] lemma mem_edges_iff (P : Polycell D) {e : V × V} :
    e ∈ P.edges ↔ ∃ c ∈ P.cells, e ∈ c.edges := by
  rw [edges_def, mem_biUnion]

/-- Every boundary edge is an edge of `P`. -/
lemma boundary_subset_edges (P : Polycell D) : P.boundary ⊆ P.edges := P.boundary_sub

/-- Every edge of `P` is an arc of `D`. -/
lemma adj_of_mem_edges (P : Polycell D) {e : V × V} (he : e ∈ P.edges) : D.Adj e.1 e.2 := by
  obtain ⟨c, _, hce⟩ := (P.mem_edges_iff).mp he
  exact c.adj_of_mem_edges hce

/-- The finite set of non-boundary (interior) edges of `P`. -/
def interiorEdges (P : Polycell D) : Finset (V × V) := P.edges \ P.boundary

/-- Definitional unfolding of `Polycell.interiorEdges`. -/
lemma interiorEdges_def (P : Polycell D) : P.interiorEdges = P.edges \ P.boundary := by rfl

/-- Membership in `P.interiorEdges`. -/
@[simp] lemma mem_interiorEdges_iff (P : Polycell D) {e : V × V} :
    e ∈ P.interiorEdges ↔ e ∈ P.edges ∧ e ∉ P.boundary := by
  rw [interiorEdges_def, mem_sdiff]

/-- The finite set of all vertices of cells in `P`. -/
def vertices (P : Polycell D) : Finset V := P.cells.biUnion DirectedCircuit.vertices

/-- Definitional unfolding of `Polycell.vertices`. -/
lemma vertices_def (P : Polycell D) :
    P.vertices = P.cells.biUnion DirectedCircuit.vertices := by rfl

/-- Membership in `P.vertices`. -/
@[simp] lemma mem_vertices_iff (P : Polycell D) {v : V} :
    v ∈ P.vertices ↔ ∃ c ∈ P.cells, v ∈ c.vertices := by
  rw [vertices_def, mem_biUnion]

/-- Both endpoints of any edge of `P` belong to `P.vertices`. -/
lemma fst_mem_vertices_of_mem_edges (P : Polycell D) {e : V × V} (he : e ∈ P.edges) :
    e.1 ∈ P.vertices := by
  obtain ⟨c, hc, hce⟩ := (P.mem_edges_iff).mp he
  exact (P.mem_vertices_iff).mpr ⟨c, hc, c.fst_mem_vertices_of_mem_edges hce⟩

/-- The target endpoint of any edge of `P` belongs to `P.vertices`. -/
lemma snd_mem_vertices_of_mem_edges (P : Polycell D) {e : V × V} (he : e ∈ P.edges) :
    e.2 ∈ P.vertices := by
  obtain ⟨c, hc, hce⟩ := (P.mem_edges_iff).mp he
  exact (P.mem_vertices_iff).mpr ⟨c, hc, c.snd_mem_vertices_of_mem_edges hce⟩

/-- The set of boundary vertices of `P` (extremities of edges in `∂P`, `potential1.tex:282-284`). -/
def boundaryVertices (P : Polycell D) : Finset V :=
  P.boundary.image Prod.fst ∪ P.boundary.image Prod.snd

/-- Definitional unfolding of `Polycell.boundaryVertices`. -/
lemma boundaryVertices_def (P : Polycell D) :
    P.boundaryVertices = P.boundary.image Prod.fst ∪ P.boundary.image Prod.snd := by rfl

/-- Membership in `P.boundaryVertices`. -/
@[simp] lemma mem_boundaryVertices_iff (P : Polycell D) {v : V} :
    v ∈ P.boundaryVertices ↔ ∃ e ∈ P.boundary, e.1 = v ∨ e.2 = v := by
  rw [boundaryVertices_def, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

/-- Every boundary vertex of `P` is a vertex of `P`. -/
lemma boundaryVertices_subset_vertices (P : Polycell D) : P.boundaryVertices ⊆ P.vertices := by
  intro v hv
  obtain ⟨e, he, rfl | rfl⟩ := (P.mem_boundaryVertices_iff).mp hv
  · exact P.fst_mem_vertices_of_mem_edges (P.boundary_sub he)
  · exact P.snd_mem_vertices_of_mem_edges (P.boundary_sub he)

/-- Inclusion of boundary vertices into `P.vertices`. -/
def boundaryToVertex (P : Polycell D) (v : P.boundaryVertices) : P.vertices :=
  ⟨v.1, P.boundaryVertices_subset_vertices v.2⟩

/-- Definitional unfolding of `Polycell.boundaryToVertex`. -/
@[simp] lemma boundaryToVertex_val (P : Polycell D) (v : P.boundaryVertices) :
    (P.boundaryToVertex v).1 = v.1 := by rfl

/-- The subdigraph of `D` formed by the vertices and edges of `P`. -/
def subDigraph (P : Polycell D) : Digraph P.vertices where
  Adj u v := (u.1, v.1) ∈ P.edges

/-- Adjacency in `P.subDigraph`. -/
@[simp] lemma subDigraph_adj (P : Polycell D) (u v : P.vertices) :
    P.subDigraph.Adj u v ↔ (u.1, v.1) ∈ P.edges := by rfl

/-- `P.subDigraph` is oriented whenever `D` is oriented. -/
lemma subDigraph_isOriented (P : Polycell D) (hD : D.IsOriented) :
    P.subDigraph.IsOriented := by
  intro u v huv hvu
  exact hD (P.adj_of_mem_edges ((P.subDigraph_adj u v).mp huv))
    (P.adj_of_mem_edges ((P.subDigraph_adj v u).mp hvu))

/-- The undirected graph `Ḡ_P` on the vertices of `P`. -/
abbrev undirectedGraph (P : Polycell D) : SimpleGraph P.vertices :=
  P.subDigraph.toSimpleGraphInclusive

/-- Adjacency in `P.undirectedGraph`. -/
@[simp] lemma undirectedGraph_adj (P : Polycell D) (u v : P.vertices) :
    P.undirectedGraph.Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ P.edges ∨ (v.1, u.1) ∈ P.edges) := by
  change u ≠ v ∧ (P.subDigraph.Adj u v ∨ P.subDigraph.Adj v u) ↔ _
  simp only [subDigraph_adj]

/-- The directed boundary subgraph on `P.boundaryVertices`. -/
def boundaryDigraph (P : Polycell D) : Digraph P.boundaryVertices where
  Adj u v := (u.1, v.1) ∈ P.boundary

/-- Adjacency in `P.boundaryDigraph`. -/
@[simp] lemma boundaryDigraph_adj (P : Polycell D) (u v : P.boundaryVertices) :
    P.boundaryDigraph.Adj u v ↔ (u.1, v.1) ∈ P.boundary := by rfl

/-- `P.boundaryDigraph` is oriented whenever `D` is oriented. -/
lemma boundaryDigraph_isOriented (P : Polycell D) (hD : D.IsOriented) :
    P.boundaryDigraph.IsOriented := by
  intro u v huv hvu
  exact hD (P.adj_of_mem_edges (P.boundary_sub ((P.boundaryDigraph_adj u v).mp huv)))
    (P.adj_of_mem_edges (P.boundary_sub ((P.boundaryDigraph_adj v u).mp hvu)))

/-- The undirected boundary graph `∂P̄` (`potential1.tex:285-287`). -/
abbrev boundaryGraph (P : Polycell D) : SimpleGraph P.boundaryVertices :=
  P.boundaryDigraph.toSimpleGraphInclusive

/-- Adjacency in `P.boundaryGraph`. -/
@[simp] lemma boundaryGraph_adj (P : Polycell D) (u v : P.boundaryVertices) :
    P.boundaryGraph.Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ P.boundary ∨ (v.1, u.1) ∈ P.boundary) := by
  change u ≠ v ∧ (P.boundaryDigraph.Adj u v ∨ P.boundaryDigraph.Adj v u) ↔ _
  simp only [boundaryDigraph_adj]

/-- Graph homomorphism embedding the undirected boundary graph into `P.undirectedGraph`. -/
def boundaryGraphHom (P : Polycell D) : P.boundaryGraph →g P.undirectedGraph where
  toFun := P.boundaryToVertex
  map_rel' := by
    intro u v huv
    rw [boundaryGraph_adj] at huv
    rw [undirectedGraph_adj]
    refine ⟨fun heq ↦ huv.1 (Subtype.ext (by simpa using congrArg Subtype.val heq)), ?_⟩
    rcases huv.2 with h | h
    · exact Or.inl (P.boundary_sub h)
    · exact Or.inr (P.boundary_sub h)

/-- Application of `Polycell.boundaryGraphHom`. -/
@[simp] lemma boundaryGraphHom_apply (P : Polycell D) (v : P.boundaryVertices) :
    P.boundaryGraphHom v = P.boundaryToVertex v := by rfl

/-- `P` is connected (its undirected graph `Ḡ_P` is connected). -/
def IsConnected (P : Polycell D) : Prop := P.undirectedGraph.Connected

/-- Definitional unfolding of `Polycell.IsConnected`. -/
lemma isConnected_def (P : Polycell D) : P.IsConnected = P.undirectedGraph.Connected := by rfl

/-- Extract graph connectivity from `P.IsConnected`. -/
lemma IsConnected.connected {P : Polycell D} (h : P.IsConnected) : P.undirectedGraph.Connected := h

/-- `P` is full if its undirected boundary graph `∂P̄` is connected (`potential1.tex:285-287`). -/
def IsFull (P : Polycell D) : Prop := P.boundaryGraph.Connected

/-- Definitional unfolding of `Polycell.IsFull`. -/
lemma isFull_def (P : Polycell D) : P.IsFull = P.boundaryGraph.Connected := by rfl

/-- Extract boundary-graph connectivity from `P.IsFull`. -/
lemma IsFull.connected {P : Polycell D} (h : P.IsFull) : P.boundaryGraph.Connected := h

/-- `P` is `k`-regular if every cell of `P` is a circuit of length `k`
(`potential1.tex:276-278`). -/
def IsKRegular (P : Polycell D) (k : ℕ) : Prop := ∀ c ∈ P.cells, c.length = k

/-- Definitional unfolding of `Polycell.IsKRegular`. -/
lemma isKRegular_def (P : Polycell D) (k : ℕ) :
    P.IsKRegular k = ∀ c ∈ P.cells, c.length = k := by rfl

/-- Every cell of a `k`-regular polycell has length `k`. -/
lemma IsKRegular.cell_length {P : Polycell D} {k : ℕ} (hk : P.IsKRegular k)
    {c : DirectedCircuit D} (hc : c ∈ P.cells) : c.length = k := hk c hc

/-- The tile induced by an edge `e`: the set of all cells in `P` containing `e`
(`potential1.tex:289-290`). -/
def tile (P : Polycell D) (e : V × V) : Finset (DirectedCircuit D) :=
  P.cells.filter fun c ↦ e ∈ c.edges

/-- Definitional unfolding of `Polycell.tile`. -/
lemma tile_def (P : Polycell D) (e : V × V) :
    P.tile e = P.cells.filter fun c ↦ e ∈ c.edges := by rfl

/-- Membership in `P.tile e`. -/
@[simp] lemma mem_tile_iff (P : Polycell D) {e : V × V} {c : DirectedCircuit D} :
    c ∈ P.tile e ↔ c ∈ P.cells ∧ e ∈ c.edges := by
  rw [tile_def, mem_filter]

/-- Every edge of `P` induces a nonempty tile. -/
lemma tile_nonempty_of_mem_edges (P : Polycell D) {e : V × V} (he : e ∈ P.edges) :
    (P.tile e).Nonempty := by
  obtain ⟨c, hc, hce⟩ := (P.mem_edges_iff).mp he
  exact ⟨c, (P.mem_tile_iff).mpr ⟨hc, hce⟩⟩

/-- Standing uniqueness assumption (`potential1.tex:291-292, 298-301`): every interior edge `e`
is the unique edge of `P` common to all cells in `P.tile e`. -/
def UniqueTileEdge (P : Polycell D) : Prop :=
  ∀ e ∈ P.interiorEdges, ∀ e' ∈ P.edges, (∀ c ∈ P.tile e, e' ∈ c.edges) → e' = e

/-- Definitional unfolding of `Polycell.UniqueTileEdge`. -/
lemma uniqueTileEdge_def (P : Polycell D) :
    P.UniqueTileEdge =
      ∀ e ∈ P.interiorEdges, ∀ e' ∈ P.edges, (∀ c ∈ P.tile e, e' ∈ c.edges) → e' = e := by rfl

/-- Under `P.UniqueTileEdge`, the map `e ↦ P.tile e` is injective on `P.interiorEdges`. -/
theorem tile_injOn_of_uniqueTileEdge (P : Polycell D) (hu : P.UniqueTileEdge) :
    Set.InjOn P.tile P.interiorEdges := by
  intro e₁ he₁ e₂ he₂ heq
  have he₂_edges : e₂ ∈ P.edges := ((P.mem_interiorEdges_iff).mp he₂).1
  rw [uniqueTileEdge_def] at hu
  refine (hu e₁ he₁ e₂ he₂_edges ?_).symm
  intro c hc
  rw [heq] at hc
  exact ((P.mem_tile_iff).mp hc).2

/-- A tiling `Q` of a polycell `P`: a partition of `P.cells` into tiles induced by non-boundary
edges (`potential1.tex:293-294`). -/
@[ext]
structure Tiling (P : Polycell D) where
  /-- The set of tiles forming the partition of `P.cells`. -/
  tiles : Finset (Finset (DirectedCircuit D))
  /-- Each tile is induced by a non-boundary edge of `P`. -/
  isTile : ∀ t ∈ tiles, ∃ e ∈ P.interiorEdges, t = P.tile e
  /-- Distinct tiles are disjoint. -/
  pairwiseDisjoint : (tiles : Set (Finset (DirectedCircuit D))).PairwiseDisjoint id
  /-- The tiles cover every cell of `P`. -/
  biUnion_eq : tiles.biUnion id = P.cells

end Polycell

/-- Decidable equality on `P.Tiling`. -/
scoped instance instDecidableEqPolycellTiling {V : Type*} [DecidableEq V] {D : Digraph V}
    (P : Polycell D) : DecidableEq P.Tiling := fun Q₁ Q₂ ↦
  decidable_of_iff (Q₁.tiles = Q₂.tiles)
    ⟨Polycell.Tiling.ext, congrArg Polycell.Tiling.tiles⟩

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-- `P.Tiling` is finite, embedding into the powerset of `{P.tile e | e ∈ P.interiorEdges}`. -/
@[instance_reducible]
noncomputable def fintypeTiling (P : Polycell D) : Fintype P.Tiling :=
  Fintype.ofInjective (fun Q : P.Tiling ↦
    (⟨Q.tiles, Finset.mem_powerset.mpr fun t ht ↦ by
      obtain ⟨e, he, rfl⟩ := Q.isTile t ht
      exact Finset.mem_image_of_mem P.tile he⟩ :
      (P.interiorEdges.image P.tile).powerset))
    (fun _ _ h ↦ Tiling.ext (congrArg Subtype.val h))

/-- A polycell `P` is tilable if it admits at least one tiling (`potential1.tex:295`). -/
def IsTilable (P : Polycell D) : Prop := Nonempty P.Tiling

/-- Definitional unfolding of `Polycell.IsTilable`. -/
lemma isTilable_def (P : Polycell D) : P.IsTilable = Nonempty P.Tiling := by rfl

/-- The set of tiling edges of a tiling `Q`: all interior edges `e` whose tile belongs to
`Q.tiles` (`potential1.tex:296-303`). -/
def Tiling.tilingEdges {P : Polycell D} (Q : P.Tiling) : Finset (V × V) :=
  P.interiorEdges.filter fun e ↦ P.tile e ∈ Q.tiles

/-- Definitional unfolding of `Tiling.tilingEdges`. -/
lemma Tiling.tilingEdges_def {P : Polycell D} (Q : P.Tiling) :
    Q.tilingEdges = P.interiorEdges.filter fun e ↦ P.tile e ∈ Q.tiles := by rfl

/-- Membership in `Q.tilingEdges`. -/
@[simp] lemma Tiling.mem_tilingEdges_iff {P : Polycell D} (Q : P.Tiling) {e : V × V} :
    e ∈ Q.tilingEdges ↔ e ∈ P.interiorEdges ∧ P.tile e ∈ Q.tiles := by
  rw [tilingEdges_def, mem_filter]

/-- Every tiling edge is an interior edge of `P`. -/
lemma Tiling.tilingEdges_subset_interiorEdges {P : Polycell D} (Q : P.Tiling) :
    Q.tilingEdges ⊆ P.interiorEdges := by
  rw [tilingEdges_def]
  exact filter_subset _ _

/-- Every cell of `P` contains a unique tiling edge of `Q` (under `P.UniqueTileEdge`). -/
theorem Tiling.existsUnique_tilingEdge_in_cell {P : Polycell D} (hu : P.UniqueTileEdge)
    (Q : P.Tiling) {c : DirectedCircuit D} (hc : c ∈ P.cells) :
    ∃! e : V × V, e ∈ c.edges ∧ e ∈ Q.tilingEdges := by
  have hmem : c ∈ Q.tiles.biUnion id := by rw [Q.biUnion_eq]; exact hc
  obtain ⟨t, htQ, hct⟩ := mem_biUnion.mp hmem
  obtain ⟨e, heInt, rfl⟩ := Q.isTile t htQ
  refine ⟨e, ⟨((P.mem_tile_iff).mp hct).2, (Q.mem_tilingEdges_iff).mpr ⟨heInt, htQ⟩⟩, ?_⟩
  intro e' ⟨he'c, he'Q⟩
  obtain ⟨he'Int, ht'Q⟩ := (Q.mem_tilingEdges_iff).mp he'Q
  have hct' : c ∈ P.tile e' := (P.mem_tile_iff).mpr ⟨hc, he'c⟩
  have hteq : P.tile e' = P.tile e := by
    by_contra hne
    have hdisj := Q.pairwiseDisjoint ht'Q htQ hne
    exact Finset.disjoint_left.mp hdisj hct' hct
  exact P.tile_injOn_of_uniqueTileEdge hu he'Int heInt hteq

/-- Each cell intersects `Q.tilingEdges` in exactly one edge. -/
theorem Tiling.card_inter_tilingEdges {P : Polycell D} (hu : P.UniqueTileEdge)
    (Q : P.Tiling) {c : DirectedCircuit D} (hc : c ∈ P.cells) :
    (c.edges ∩ Q.tilingEdges).card = 1 := by
  obtain ⟨e, ⟨he1, he2⟩, huniq⟩ := Q.existsUnique_tilingEdge_in_cell hu hc
  have hEq : c.edges ∩ Q.tilingEdges = {e} := by
    ext x
    simp only [mem_inter, mem_singleton]
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ ⟨he1, he2⟩⟩
  rw [hEq, card_singleton]

/-- Subsets of `P.interiorEdges` hitting every cell of `P` in exactly one edge. -/
abbrev ValidEdgeSet (P : Polycell D) : Type _ :=
  { S : Finset (V × V) // S ⊆ P.interiorEdges ∧ ∀ c ∈ P.cells, (c.edges ∩ S).card = 1 }

/-- Canonical bijection between tilings of `P` and subsets of interior edges hitting every cell
exactly once (`potential1.tex:306-310`). -/
def tilingEquivValidEdgeSet (P : Polycell D) (hu : P.UniqueTileEdge) :
    P.Tiling ≃ P.ValidEdgeSet where
  toFun Q := ⟨Q.tilingEdges, Q.tilingEdges_subset_interiorEdges,
    fun _ hc ↦ Q.card_inter_tilingEdges hu hc⟩
  invFun S :=
    { tiles := S.1.image P.tile
      isTile := by
        intro t ht
        obtain ⟨e, heS, rfl⟩ := mem_image.mp ht
        exact ⟨e, S.2.1 heS, rfl⟩
      pairwiseDisjoint := by
        intro t₁ ht₁ t₂ ht₂ hne
        obtain ⟨e₁, he₁S, rfl⟩ := mem_image.mp ht₁
        obtain ⟨e₂, he₂S, rfl⟩ := mem_image.mp ht₂
        have hene : e₁ ≠ e₂ := fun h ↦ hne (congrArg P.tile h)
        change Disjoint (P.tile e₁) (P.tile e₂)
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        have h1 : e₁ ∈ c.edges ∩ S.1 := mem_inter.mpr ⟨((P.mem_tile_iff).mp hc₁).2, he₁S⟩
        have h2 : e₂ ∈ c.edges ∩ S.1 := mem_inter.mpr ⟨((P.mem_tile_iff).mp hc₂).2, he₂S⟩
        have hcard := S.2.2 c ((P.mem_tile_iff).mp hc₁).1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        rw [hx, mem_singleton] at h1 h2
        exact hene (h1.trans h2.symm)
      biUnion_eq := by
        ext c
        simp only [mem_biUnion, id_eq, mem_image]
        constructor
        · rintro ⟨_, ⟨e, _, rfl⟩, hc⟩
          exact ((P.mem_tile_iff).mp hc).1
        · intro hc
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp (S.2.2 c hc)
          have hmem : e ∈ c.edges ∩ S.1 := by rw [he]; exact mem_singleton_self e
          obtain ⟨hec, heS⟩ := mem_inter.mp hmem
          exact ⟨P.tile e, ⟨e, heS, rfl⟩, (P.mem_tile_iff).mpr ⟨hc, hec⟩⟩ }
  left_inv Q := by
    ext t
    simp only [mem_image, Tiling.mem_tilingEdges_iff]
    constructor
    · rintro ⟨e, ⟨_, htQ⟩, rfl⟩; exact htQ
    · intro htQ
      obtain ⟨e, heInt, rfl⟩ := Q.isTile t htQ
      exact ⟨e, ⟨heInt, htQ⟩, rfl⟩
  right_inv S := by
    apply Subtype.ext
    ext e
    simp only [Tiling.mem_tilingEdges_iff, mem_image]
    constructor
    · rintro ⟨heInt, e', he'S, heq⟩
      have heq' : e' = e := P.tile_injOn_of_uniqueTileEdge hu (S.2.1 he'S) heInt heq
      exact heq' ▸ he'S
    · intro heS
      exact ⟨S.2.1 heS, e, heS, rfl⟩

/-- Evaluation of `tilingEquivValidEdgeSet`. -/
@[simp] lemma tilingEquivValidEdgeSet_apply_val (P : Polycell D) (hu : P.UniqueTileEdge)
    (Q : P.Tiling) : (P.tilingEquivValidEdgeSet hu Q).1 = Q.tilingEdges := by rfl

/-! ### Fluxes, tensions, balanced boundary, and contractibility -/

/-- Flux of a flow `C` along an undirected walk in `P.undirectedGraph`. -/
noncomputable def flux (P : Polycell D) (C : V → V → ℤ) {u v : P.vertices}
    (p : P.undirectedGraph.Walk u v) : ℤ :=
  walkFlux P.subDigraph (fun a b ↦ C a.1 b.1) p

/-- Definitional unfolding of `Polycell.flux`. -/
lemma flux_def (P : Polycell D) (C : V → V → ℤ) {u v : P.vertices}
    (p : P.undirectedGraph.Walk u v) :
    P.flux C p = walkFlux P.subDigraph (fun a b ↦ C a.1 b.1) p := by rfl

/-- Flux of `C` along the empty walk in `P` is `0`. -/
@[simp] lemma flux_nil (P : Polycell D) (C : V → V → ℤ) (u : P.vertices) :
    P.flux C (.nil : P.undirectedGraph.Walk u u) = 0 := by rfl

/-- Flux of `C` is additive under walk concatenation in `P`. -/
@[simp] theorem flux_append (P : Polycell D) (C : V → V → ℤ) {u v w : P.vertices}
    (p : P.undirectedGraph.Walk u v) (q : P.undirectedGraph.Walk v w) :
    P.flux C (p.append q) = P.flux C p + P.flux C q :=
  walkFlux_append P.subDigraph _ p q

/-- In an oriented digraph, reversing a walk in `P` negates its flux. -/
@[simp] theorem flux_reverse (P : Polycell D) (hD : D.IsOriented) (C : V → V → ℤ)
    {u v : P.vertices} (p : P.undirectedGraph.Walk u v) :
    P.flux C p.reverse = -P.flux C p :=
  walkFlux_reverse (P.subDigraph_isOriented hD) _ p

/-- Flux of a flow `C` along an undirected walk on the boundary `P.boundaryGraph`. -/
noncomputable def boundaryFlux (P : Polycell D) (C : V → V → ℤ) {u v : P.boundaryVertices}
    (p : P.boundaryGraph.Walk u v) : ℤ :=
  walkFlux P.boundaryDigraph (fun a b ↦ C a.1 b.1) p

/-- Definitional unfolding of `Polycell.boundaryFlux`. -/
lemma boundaryFlux_def (P : Polycell D) (C : V → V → ℤ) {u v : P.boundaryVertices}
    (p : P.boundaryGraph.Walk u v) :
    P.boundaryFlux C p = walkFlux P.boundaryDigraph (fun a b ↦ C a.1 b.1) p := by rfl

/-- Pushing a boundary walk into `P.undirectedGraph` preserves flux. -/
theorem flux_map_boundaryGraphHom (P : Polycell D) (hD : D.IsOriented) (C : V → V → ℤ)
    {u v : P.boundaryVertices} (p : P.boundaryGraph.Walk u v) :
    P.flux C (p.map P.boundaryGraphHom) = P.boundaryFlux C p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.map_cons, flux_def, walkFlux_cons, ← flux_def, ih,
      boundaryFlux_def, boundaryFlux_def, walkFlux_cons]
    have hdisj : (_, _) ∈ P.boundary ∨ (_, _) ∈ P.boundary :=
      ((P.boundaryGraph_adj _ _).mp h).2
    rcases hdisj with hab | hba
    · have hab' : P.subDigraph.Adj (P.boundaryGraphHom _) (P.boundaryGraphHom _) :=
        (P.subDigraph_adj _ _).mpr (P.boundary_sub hab)
      have habB : P.boundaryDigraph.Adj _ _ := (P.boundaryDigraph_adj _ _).mpr hab
      rw [arcFlux_of_adj _ hab', arcFlux_of_adj _ habB]
      rfl
    · have hba' : P.subDigraph.Adj (P.boundaryGraphHom _) (P.boundaryGraphHom _) :=
        (P.subDigraph_adj _ _).mpr (P.boundary_sub hba)
      have hnab' : ¬ P.subDigraph.Adj (P.boundaryGraphHom _) (P.boundaryGraphHom _) :=
        (P.subDigraph_isOriented hD) hba'
      have hbaB : P.boundaryDigraph.Adj _ _ := (P.boundaryDigraph_adj _ _).mpr hba
      have hnabB : ¬ P.boundaryDigraph.Adj _ _ :=
        (P.boundaryDigraph_isOriented hD) hbaB
      rw [arcFlux_of_not_adj _ hnab', arcFlux_of_not_adj _ hnabB]
      rfl

/-- A flow `C` on `P` is a tension if its flux vanishes on every closed travel in `P`
(`potential1.tex:349-350`). -/
def IsTension (P : Polycell D) (C : V → V → ℤ) : Prop :=
  ∀ (u : P.vertices) (p : P.undirectedGraph.Walk u u), P.flux C p = 0

/-- Definitional unfolding of `Polycell.IsTension`. -/
lemma isTension_def (P : Polycell D) (C : V → V → ℤ) :
    P.IsTension C = ∀ (u : P.vertices) (p : P.undirectedGraph.Walk u u), P.flux C p = 0 := by rfl

/-- Any gradient flow `C u v = φ v - φ u` on `P.edges` is a tension. -/
theorem isTension_of_potential (P : Polycell D) (hD : D.IsOriented) (C : V → V → ℤ)
    (φ : P.vertices → ℤ) (hφ : ∀ u v : P.vertices, (u.1, v.1) ∈ P.edges → C u.1 v.1 = φ v - φ u) :
    P.IsTension C := by
  intro u p
  rw [flux_def, walkFlux_of_potential (P.subDigraph_isOriented hD) _ φ
    (fun a b hab ↦ hφ a b ((P.subDigraph_adj a b).mp hab)) p, sub_self]

/-- Lifting a cell `c ∈ P.cells` to a directed circuit in `P.subDigraph`. -/
def cellToSubCircuit (P : Polycell D) {c : DirectedCircuit D} (hc : c ∈ P.cells) :
    DirectedCircuit P.subDigraph where
  verts := c.verts.attach.map fun v ↦
    ⟨v.1, (P.mem_vertices_iff).mpr ⟨c, hc, (c.mem_vertices_iff).mpr v.2⟩⟩
  nonempty := by
    simp only [ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff]
    exact c.nonempty
  nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr c.nodup)]
    intro a _ b _ h
    exact Subtype.ext (congrArg (Subtype.val : P.vertices → V) h)
  adj_next := by
    intro i
    have hi : i.1 < c.verts.length := by simpa using i.2
    rw [subDigraph_adj]
    refine (P.mem_edges_iff).mpr ⟨c, hc, (c.mem_edges_iff).mpr ⟨⟨i.1, hi⟩, ?_⟩⟩
    simp

/-- Every tension has zero flux around every cell of `P`. -/
theorem cellFlux_eq_zero_of_isTension (P : Polycell D) (hD : D.IsOriented) {C : V → V → ℤ}
    (hT : P.IsTension C) {c : DirectedCircuit D} (hc : c ∈ P.cells) :
    cellFlux C c = 0 := by
  let c' := P.cellToSubCircuit hc
  have hflux : P.flux C (c'.closedWalk (P.subDigraph_isOriented hD)) = 0 := hT _ _
  rw [flux_def, walkFlux_closedWalk_eq_cellFlux (P.subDigraph_isOriented hD)] at hflux
  have hsum : cellFlux (fun a b : P.vertices ↦ C a.1 b.1) c' = cellFlux C c := by
    rw [cellFlux_def, cellFlux_def, DirectedCircuit.edges_def, DirectedCircuit.edges_def,
      List.sum_toFinset _ c'.edgeList_nodup, List.sum_toFinset _ c.edgeList_nodup,
      DirectedCircuit.edgeList_def, DirectedCircuit.edgeList_def,
      List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
    have hlen : c'.verts.length = c.verts.length := by
      simp [c', cellToSubCircuit]
    refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) ?_
    intro i _
    have hi : i.1 < c.verts.length := by simpa [c', cellToSubCircuit] using i.2
    have h1 : (c'.verts[i]).1 = c.verts[i.1]'hi := by
      change (c'.verts[i.1]'i.2).1 = c.verts[i.1]'hi
      simp [c', cellToSubCircuit]
    have h2 : (c'.verts[(i.1 + 1) % c'.verts.length]'(Nat.mod_lt _ c'.length_pos)).1 =
        c.verts[(i.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) := by
      simp [c', cellToSubCircuit]
    simp only [Function.comp_apply, finCongr_apply, Fin.val_cast]
    rw [h1, h2]
    rfl
  rw [← hsum]
  exact hflux

/-- `P` has a balanced boundary if the constant-`1` flow has zero flux on every closed travel
contained in `∂P` (`potential1.tex:342-348`). -/
def HasBalancedBoundary (P : Polycell D) : Prop :=
  ∀ (u : P.boundaryVertices) (p : P.boundaryGraph.Walk u u),
    P.boundaryFlux (fun _ _ ↦ 1) p = 0

/-- Definitional unfolding of `Polycell.HasBalancedBoundary`. -/
lemma hasBalancedBoundary_def (P : Polycell D) :
    P.HasBalancedBoundary =
      ∀ (u : P.boundaryVertices) (p : P.boundaryGraph.Walk u u),
        P.boundaryFlux (fun _ _ ↦ 1) p = 0 := by rfl

/-- `P` is contractible if it has a balanced boundary and every flow equal to `1` on `∂P` is a
tension if and only if its flux vanishes on every cell of `P` (`potential1.tex:342-358`). -/
def IsContractible (P : Polycell D) : Prop :=
  P.HasBalancedBoundary ∧
    ∀ C : V → V → ℤ, (∀ e ∈ P.boundary, C e.1 e.2 = 1) →
      (P.IsTension C ↔ ∀ c ∈ P.cells, cellFlux C c = 0)

/-- Definitional unfolding of `Polycell.IsContractible`. -/
lemma isContractible_def (P : Polycell D) :
    P.IsContractible =
      (P.HasBalancedBoundary ∧
        ∀ C : V → V → ℤ, (∀ e ∈ P.boundary, C e.1 e.2 = 1) →
          (P.IsTension C ↔ ∀ c ∈ P.cells, cellFlux C c = 0)) := by rfl

/-- A flow equal to `1` on `∂P` with zero flux on every cell of a contractible polycell `P` is
a tension. -/
theorem IsContractible.isTension_of_cellFlux_eq_zero {P : Polycell D} (hC : P.IsContractible)
    {C : V → V → ℤ} (hb : ∀ e ∈ P.boundary, C e.1 e.2 = 1)
    (hcells : ∀ c ∈ P.cells, cellFlux C c = 0) : P.IsTension C :=
  (hC.2 C hb).mpr hcells

end Polycell

end

end Papers.arxiv_2101_08347
