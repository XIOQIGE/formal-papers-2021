module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.GraphKernels
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Graph Databases and `O(1)`-Update Persistent RAM Storage

Defines the dynamic graph database semantics (`DynGraphDB`, `DBUpdateOp.Valid`, `DBUpdateOp.apply`,
`ValidUpdateSeq`, `applyUpdateSeq`), dynamic enumeration and approximation interfaces
(`RAMDynamicEnumerator.EnumeratesDynamic`, `EnumeratesSortedDynamic`, `EnumeratesApproxDynamic`,
`HasDynamicBounds`), and the doubly-linked-list + swap-with-last persistent RAM data structure
(`dynEnumPrep`, `dynEnumUpdate`) achieving `O(|D₀|)` preprocessing and `O(1)` worst-case updates
for **Theorem 6.1**.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Dynamic Graph Database Semantics -/

/-- A dynamic graph database over `Sym` with vertices in `ℕ`: carries a duplicate-free vertex list
`vList` (defining the linear order `⪯_D`) and a finite set of `Sym`-labeled arcs whose endpoints
belong to `vList`. -/
structure DynGraphDB (Sym : Type*) where
  /-- Duplicate-free list of active vertex identifiers, defining `⪯_D`. -/
  vList : List ℕ
  /-- `vList` has no duplicates. -/
  vList_nodup : vList.Nodup
  /-- Finite set of active labeled edges `(u, a, v)`. -/
  edges : Finset (ℕ × Sym × ℕ)
  /-- All edge endpoints are active vertices. -/
  edges_wf : ∀ e ∈ edges, e.1 ∈ vList ∧ e.2.2 ∈ vList

namespace DynGraphDB

/-- Semantic `GraphDB Sym ℕ` associated with a `DynGraphDB Sym`. -/
@[expose] def toGraphDB {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) : GraphDB Sym ℕ where
  graph :=
    { verts := D.vList.toFinset
      edges := D.edges.image fun e ↦ (e.1, some e.2.1, e.2.2)
      edges_wf e he := by
        rcases Finset.mem_image.mp he with ⟨⟨u, a, v⟩, hmem, rfl⟩
        exact ⟨List.mem_toFinset.mpr (D.edges_wf _ hmem).1,
               List.mem_toFinset.mpr (D.edges_wf _ hmem).2⟩ }
  no_eps u v h := by
    rcases Finset.mem_image.mp h with ⟨⟨_, _, _⟩, _, heq⟩
    simp at heq

theorem toGraphDB_verts {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) :
    D.toGraphDB.verts = D.vList.toFinset := rfl
theorem toGraphDB_edges {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) :
    D.toGraphDB.edges = D.edges.image fun e ↦ (e.1, some e.2.1, e.2.2) := rfl
theorem toGraphDB_graph_verts {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) :
    D.toGraphDB.graph.verts = D.vList.toFinset := rfl
theorem toGraphDB_graph_edges {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) :
    D.toGraphDB.graph.edges = D.edges.image fun e ↦ (e.1, some e.2.1, e.2.2) := rfl

/-- Size `|D| = max{|V_D|, |E_D|}` of a dynamic graph database. -/
@[expose] def size {Sym : Type*} (D : DynGraphDB Sym) : ℕ :=
  max D.vList.length D.edges.card

theorem toGraphDB_size {Sym : Type*} [DecidableEq Sym] (D : DynGraphDB Sym) :
    D.toGraphDB.graph.size = D.size := by
  have hcardV : D.vList.toFinset.card = D.vList.length := List.toFinset_card_of_nodup D.vList_nodup
  have hinj : Function.Injective (fun e : ℕ × Sym × ℕ ↦ (e.1, some e.2.1, e.2.2)) := by
    intro ⟨u₁, a₁, v₁⟩ ⟨u₂, a₂, v₂⟩ h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hcardE : (D.edges.image fun e : ℕ × Sym × ℕ ↦ (e.1, some e.2.1, e.2.2)).card =
      D.edges.card := Finset.card_image_of_injective _ hinj
  simp [SigmaGraph.size_eq, toGraphDB, size, hcardV, hcardE]

/-- Strict lexicographical order on pairs induced by `D.vList` (`u ≺ v ↔ idxOf u < idxOf v`). -/
@[expose] def PairLt {Sym : Type*} (D : DynGraphDB Sym) (a b : ℕ × ℕ) : Prop :=
  D.vList.idxOf a.1 < D.vList.idxOf b.1 ∨
    (a.1 = b.1 ∧ D.vList.idxOf a.2 < D.vList.idxOf b.2)

/-- Empty dynamic graph database. -/
@[expose] def empty (Sym : Type*) : DynGraphDB Sym where
  vList := []
  vList_nodup := List.nodup_nil
  edges := ∅
  edges_wf _ h := absurd h (Finset.notMem_empty _)

end DynGraphDB

/-- Convert a well-formed static `AdjGraphDB Sym` (vertices `0, ..., N - 1`) to a `DynGraphDB Sym`
whose vertex order `vList = List.range N` matches `<` on `ℕ`. -/
@[expose] def AdjGraphDB.toDynGraphDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) : DynGraphDB Sym where
  vList := List.range D.numVerts
  vList_nodup := List.nodup_range
  edges :=
    (Finset.univ : Finset (Fin D.numVerts)).biUnion fun u ↦
      (Finset.univ : Finset Sym).biUnion fun a ↦
        (D.adj u (some a)).toFinset.image fun v ↦ (u.val, a, v.val)
  edges_wf e he := by
    rcases Finset.mem_biUnion.mp he with ⟨u, _, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨a, _, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
    exact ⟨List.mem_range.mpr u.isLt, List.mem_range.mpr v.isLt⟩

theorem AdjGraphDB.toDynGraphDB_vList {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) : D.toDynGraphDB.vList = List.range D.numVerts := rfl
theorem AdjGraphDB.toDynGraphDB_edges {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) :
    D.toDynGraphDB.edges =
      (Finset.univ : Finset (Fin D.numVerts)).biUnion fun u ↦
        (Finset.univ : Finset Sym).biUnion fun a ↦
          (D.adj u (some a)).toFinset.image fun v ↦ (u.val, a, v.val) := rfl

theorem AdjGraphDB.mem_toDynGraphDB_edges {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (u : ℕ) (a : Sym) (v : ℕ) :
    (u, a, v) ∈ D.toDynGraphDB.edges ↔
      ∃ (hu : u < D.numVerts) (hv : v < D.numVerts),
        (⟨u, hu⟩, some a, ⟨v, hv⟩) ∈ D.toGraphDB.edges := by
  simp only [toDynGraphDB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    List.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨u', a', v', hv', rfl, rfl, rfl⟩
    refine ⟨u'.isLt, v'.isLt, ?_⟩
    simp only [AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq, AdjSigmaGraph.toSigmaGraph_eq,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset,
      Prod.mk.injEq]
    exact ⟨u', some a', v', hv', rfl, rfl, rfl⟩
  · rintro ⟨hu, hv, hedge⟩
    simp only [AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq, AdjSigmaGraph.toSigmaGraph_eq,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset,
      Prod.mk.injEq] at hedge
    rcases hedge with ⟨u', x', v', hv', hu', hx', hv''⟩
    have hu_eq : u' = ⟨u, hu⟩ := hu'
    have hv_eq : v' = ⟨v, hv⟩ := hv''
    subst hu_eq; subst hv_eq; subst hx'
    exact ⟨⟨u, hu⟩, a, ⟨v, hv⟩, hv', rfl, rfl, rfl⟩

theorem AdjGraphDB.toDynGraphDB_edges_card {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) :
    D.toDynGraphDB.edges.card = D.toGraphDB.edges.card := by
  refine Finset.card_bij (fun e _ ↦ (⟨e.1, ?_⟩, some e.2.1, ⟨e.2.2, ?_⟩)) ?_ ?_ ?_
  · rcases (D.mem_toDynGraphDB_edges e.1 e.2.1 e.2.2).mp ‹_› with ⟨hu, _, _⟩; exact hu
  · rcases (D.mem_toDynGraphDB_edges e.1 e.2.1 e.2.2).mp ‹_› with ⟨_, hv, _⟩; exact hv
  · intro ⟨u, a, v⟩ h
    rcases (D.mem_toDynGraphDB_edges u a v).mp h with ⟨hu, hv, he⟩
    exact he
  · intro ⟨u₁, a₁, v₁⟩ h₁ ⟨u₂, a₂, v₂⟩ h₂ heq
    simp only [Prod.mk.injEq, Fin.mk.injEq, Option.some.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨u, x, v⟩ he
    cases x with
    | none => exact absurd he (D.toGraphDB.no_eps u v)
    | some a =>
      refine ⟨(u.val, a, v.val), (D.mem_toDynGraphDB_edges u.val a v.val).mpr
        ⟨u.isLt, v.isLt, he⟩, rfl⟩

theorem AdjGraphDB.toDynGraphDB_rpqEval {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) :
    rpqEvalFinset D.toDynGraphDB.toGraphDB q = D.rpqEvalNat q := by
  ext ⟨u, v⟩
  rw [mem_rpqEvalFinset_iff, AdjGraphDB.mem_rpqEvalNat_iff]
  have hmemV : ∀ x, x ∈ D.toDynGraphDB.toGraphDB.verts ↔ x < D.numVerts := fun x ↦ by
    simp [DynGraphDB.toGraphDB, GraphDB.verts_eq, toDynGraphDB]
  have hedge : ∀ (x y : ℕ) (l : Option Sym),
      (x, l, y) ∈ D.toDynGraphDB.toGraphDB.edges ↔
        ∃ (hx : x < D.numVerts) (hy : y < D.numVerts),
          (⟨x, hx⟩, l, ⟨y, hy⟩) ∈ D.toGraphDB.edges := by
    intro x y l
    cases l with
    | none =>
      constructor
      · intro h; exact absurd h (D.toDynGraphDB.toGraphDB.no_eps x y)
      · rintro ⟨hx, hy, h⟩; exact absurd h (D.toGraphDB.no_eps ⟨x, hx⟩ ⟨y, hy⟩)
    | some a =>
      simp only [DynGraphDB.toGraphDB, GraphDB.edges_eq, Finset.mem_image, Prod.mk.injEq,
        Option.some.injEq]
      constructor
      · rintro ⟨⟨x', a', y'⟩, hmem, rfl, rfl, rfl⟩
        exact (D.mem_toDynGraphDB_edges x' a' y').mp hmem
      · intro h
        exact ⟨(x, a, y), (D.mem_toDynGraphDB_edges x a y).mpr h, rfl, rfl, rfl⟩
  have hpath_fwd : ∀ {x y : ℕ} (p : D.toDynGraphDB.toGraphDB.graph.Path x y),
      ∃ (hx : x < D.numVerts) (hy : y < D.numVerts)
        (p' : D.toGraphDB.graph.Path ⟨x, hx⟩ ⟨y, hy⟩), p'.word = p.word := by
    intro x y p
    induction p with
    | nil hv =>
      have hx := (hmemV _).mp hv
      exact ⟨hx, hx, .nil (Finset.mem_univ _), rfl⟩
    | @cons _ _ _ a he rest ih =>
      obtain ⟨hx, hz, he'⟩ := (hedge _ _ a).mp he
      obtain ⟨_, hy, rest', hw⟩ := ih
      exact ⟨hx, hy, .cons he' rest', by change a.toList ++ rest'.word = _; rw [hw]; rfl⟩
  have hpath_bwd : ∀ {x y : Fin D.numVerts} (p : D.toGraphDB.graph.Path x y),
      ∃ p' : D.toDynGraphDB.toGraphDB.graph.Path x.val y.val, p'.word = p.word := by
    intro x y p
    induction p with
    | @nil u₀ _ =>
      exact ⟨.nil ((hmemV _).mpr u₀.isLt), rfl⟩
    | @cons u₀ v₀ _ a₀ he rest ih =>
      have he' := (hedge u₀.val v₀.val a₀).mpr ⟨u₀.isLt, v₀.isLt, he⟩
      obtain ⟨rest', hw⟩ := ih
      exact ⟨.cons he' rest', by change a₀.toList ++ rest'.word = _; rw [hw]; rfl⟩
  constructor
  · rintro ⟨hu, hv, p, hp⟩
    obtain ⟨hu', hv', p', hw⟩ := hpath_fwd p
    exact ⟨hu', hv', Finset.mem_univ _, Finset.mem_univ _, p', hw.symm ▸ hp⟩
  · rintro ⟨hu, hv, _, _, p, hp⟩
    obtain ⟨p', hw⟩ := hpath_bwd p
    exact ⟨(hmemV u).mpr hu, (hmemV v).mpr hv, p', hw.symm ▸ hp⟩

/-- Validity of a single `DBUpdateOp` on `D : DynGraphDB Sym` (Section 2.3):
- `addEdge u l v`: `u, v ∈ V_D`, `l < |Σ|`, and `(u, sym(l), v) ∉ E_D`.
- `delEdge u l v`: `l < |Σ|` and `(u, sym(l), v) ∈ E_D`.
- `addVert u`: `u ∉ V_D`.
- `delVert u`: `u ∈ V_D` and `u` is isolated (no incident edges). -/
@[expose] noncomputable def DBUpdateOp.Valid {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) : DBUpdateOp → Prop
  | .addEdge u l v =>
      u ∈ D.vList ∧ v ∈ D.vList ∧
      ∃ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∉ D.edges
  | .delEdge u l v =>
      ∃ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∈ D.edges
  | .addVert u => u ∉ D.vList
  | .delVert u => u ∈ D.vList ∧ ∀ e ∈ D.edges, e.1 ≠ u ∧ e.2.2 ≠ u

@[simp] theorem DBUpdateOp.Valid_addEdge {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) :
    (DBUpdateOp.addEdge u l v).Valid D ↔
      u ∈ D.vList ∧ v ∈ D.vList ∧
      ∃ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∉ D.edges := Iff.rfl
@[simp] theorem DBUpdateOp.Valid_delEdge {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) :
    (DBUpdateOp.delEdge u l v).Valid D ↔
      ∃ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∈ D.edges := Iff.rfl
@[simp] theorem DBUpdateOp.Valid_addVert {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (u : ℕ) : (DBUpdateOp.addVert u).Valid D ↔ u ∉ D.vList := Iff.rfl
@[simp] theorem DBUpdateOp.Valid_delVert {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (u : ℕ) :
    (DBUpdateOp.delVert u).Valid D ↔ u ∈ D.vList ∧ ∀ e ∈ D.edges, e.1 ≠ u ∧ e.2.2 ≠ u := Iff.rfl

/-- Apply a `DBUpdateOp` to `D : DynGraphDB Sym` (no-op if invalid). -/
@[expose] noncomputable def DBUpdateOp.apply {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) : DBUpdateOp → DynGraphDB Sym
  | .addEdge u l v =>
      if h : u ∈ D.vList ∧ v ∈ D.vList ∧ l < Fintype.card Sym then
        { vList := D.vList
          vList_nodup := D.vList_nodup
          edges := insert (u, (Fintype.equivFin Sym).symm ⟨l, h.2.2⟩, v) D.edges
          edges_wf e he := by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨h.1, h.2.1⟩
            · exact D.edges_wf e he' }
      else D
  | .delEdge u l v =>
      if h : l < Fintype.card Sym then
        { vList := D.vList
          vList_nodup := D.vList_nodup
          edges := D.edges.erase (u, (Fintype.equivFin Sym).symm ⟨l, h⟩, v)
          edges_wf e he := D.edges_wf e (Finset.mem_of_mem_erase he) }
      else D
  | .addVert u =>
      if h : u ∉ D.vList then
        { vList := D.vList ++ [u]
          vList_nodup := List.nodup_append.mpr
            ⟨D.vList_nodup, List.nodup_singleton u, fun x hx y hy hxy ↦ by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact h hx⟩
          edges := D.edges
          edges_wf e he := by
            obtain ⟨h1, h2⟩ := D.edges_wf e he
            exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩ }
      else D
  | .delVert u =>
      if h : ∀ e ∈ D.edges, e.1 ≠ u ∧ e.2.2 ≠ u then
        { vList := D.vList.erase u
          vList_nodup := D.vList_nodup.erase u
          edges := D.edges
          edges_wf e he := by
            obtain ⟨h1, h2⟩ := D.edges_wf e he
            obtain ⟨hne1, hne2⟩ := h e he
            exact ⟨(List.mem_erase_of_ne hne1).mpr h1, (List.mem_erase_of_ne hne2).mpr h2⟩ }
      else D

theorem DBUpdateOp.apply_addEdge {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) :
    (DBUpdateOp.addEdge u l v).apply D =
      if h : u ∈ D.vList ∧ v ∈ D.vList ∧ l < Fintype.card Sym then
        { vList := D.vList
          vList_nodup := D.vList_nodup
          edges := insert (u, (Fintype.equivFin Sym).symm ⟨l, h.2.2⟩, v) D.edges
          edges_wf e he := by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨h.1, h.2.1⟩
            · exact D.edges_wf e he' }
      else D := rfl

theorem DBUpdateOp.apply_delEdge {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) :
    (DBUpdateOp.delEdge u l v).apply D =
      if h : l < Fintype.card Sym then
        { vList := D.vList
          vList_nodup := D.vList_nodup
          edges := D.edges.erase (u, (Fintype.equivFin Sym).symm ⟨l, h⟩, v)
          edges_wf e he := D.edges_wf e (Finset.mem_of_mem_erase he) }
      else D := rfl

theorem DBUpdateOp.apply_addVert {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) :
    (DBUpdateOp.addVert u).apply D =
      if h : u ∉ D.vList then
        { vList := D.vList ++ [u]
          vList_nodup := List.nodup_append.mpr
            ⟨D.vList_nodup, List.nodup_singleton u, fun x hx y hy hxy ↦ by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact h hx⟩
          edges := D.edges
          edges_wf e he := by
            obtain ⟨h1, h2⟩ := D.edges_wf e he
            exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩ }
      else D := rfl

theorem DBUpdateOp.apply_delVert {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) :
    (DBUpdateOp.delVert u).apply D =
      if h : ∀ e ∈ D.edges, e.1 ≠ u ∧ e.2.2 ≠ u then
        { vList := D.vList.erase u
          vList_nodup := D.vList_nodup.erase u
          edges := D.edges
          edges_wf e he := by
            obtain ⟨h1, h2⟩ := D.edges_wf e he
            obtain ⟨hne1, hne2⟩ := h e he
            exact ⟨(List.mem_erase_of_ne hne1).mpr h1, (List.mem_erase_of_ne hne2).mpr h2⟩ }
      else D := rfl

/-- Validity of a sequence of `DBUpdateOp`s starting from `D`. -/
@[expose] def ValidUpdateSeq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    DynGraphDB Sym → List DBUpdateOp → Prop
  | _, [] => True
  | D, op :: ops => op.Valid D ∧ ValidUpdateSeq (op.apply D) ops

@[simp] theorem ValidUpdateSeq_nil {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) : ValidUpdateSeq D [] ↔ True := Iff.rfl
@[simp] theorem ValidUpdateSeq_cons {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (op : DBUpdateOp) (ops : List DBUpdateOp) :
    ValidUpdateSeq D (op :: ops) ↔ op.Valid D ∧ ValidUpdateSeq (op.apply D) ops := Iff.rfl

/-- Result of applying a sequence of `DBUpdateOp`s starting from `D`. -/
@[expose] noncomputable def applyUpdateSeq {Sym : Type*} [Fintype Sym] [DecidableEq Sym] :
    DynGraphDB Sym → List DBUpdateOp → DynGraphDB Sym
  | D, [] => D
  | D, op :: ops => applyUpdateSeq (op.apply D) ops

@[simp] theorem applyUpdateSeq_nil {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) : applyUpdateSeq D [] = D := rfl
@[simp] theorem applyUpdateSeq_cons {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (op : DBUpdateOp) (ops : List DBUpdateOp) :
    applyUpdateSeq D (op :: ops) = applyUpdateSeq (op.apply D) ops := rfl

/-- Maximum numeric argument appearing in a `DBUpdateOp`. -/
@[expose] def DBUpdateOp.maxArg : DBUpdateOp → ℕ
  | .addEdge u l v => max u (max l v)
  | .delEdge u l v => max u (max l v)
  | .addVert u => u
  | .delVert u => u

@[simp] theorem DBUpdateOp.maxArg_addEdge (u l v : ℕ) :
    (DBUpdateOp.addEdge u l v).maxArg = max u (max l v) := rfl
@[simp] theorem DBUpdateOp.maxArg_delEdge (u l v : ℕ) :
    (DBUpdateOp.delEdge u l v).maxArg = max u (max l v) := rfl
@[simp] theorem DBUpdateOp.maxArg_addVert (u : ℕ) : (DBUpdateOp.addVert u).maxArg = u := rfl
@[simp] theorem DBUpdateOp.maxArg_delVert (u : ℕ) : (DBUpdateOp.delVert u).maxArg = u := rfl

/-- Maximum numeric argument across a sequence of `DBUpdateOp`s. -/
@[expose] def opsMaxArg : List DBUpdateOp → ℕ
  | [] => 0
  | op :: ops => max op.maxArg (opsMaxArg ops)

@[simp] theorem opsMaxArg_nil : opsMaxArg [] = 0 := rfl
@[simp] theorem opsMaxArg_cons (op : DBUpdateOp) (ops : List DBUpdateOp) :
    opsMaxArg (op :: ops) = max op.maxArg (opsMaxArg ops) := rfl

/-! ### 2. Dynamic Enumeration & Approximation Specifications -/

/-- Representative subset (`q(D)`-approximation, Section 7.2): `A ⊆ q(D)` such that every
`(u, v) ∈ q(D)` shares its source with some `(u, v') ∈ A` and its target with some `(u', v) ∈ A`. -/
@[expose] def IsRPQApprox {Sym α : Type*}
    (D : GraphDB Sym α) (q : RE Sym) (A : Finset (α × α)) : Prop :=
  (∀ p ∈ A, p ∈ rpqEval D q) ∧
  ∀ u v, (u, v) ∈ rpqEval D q → (∃ v', (u, v') ∈ A) ∧ (∃ u', (u', v) ∈ A)

namespace RAMDynamicEnumerator

/-- Word-boundedness of a `runEnumFrom` trace starting from persistent state `st` at elapsed
time `t0` with stream base bound `B`. -/
@[expose] def EnumTraceWordBounded (E : RAMDynamicEnumerator) (inp : RAMInput) (B : ℕ) :
    ℕ → ℕ → RAMState → Prop
  | 0, _, _ => True
  | fuel + 1, t0, st =>
    let (st1, s1, m1) := E.enumNext.exec inp st
    let t1 := t0 + 1 + s1
    m1 ≤ (B + t1 + 2) ^ E.wExp ∧
    (st1.regs E.hasItemReg = 0 ∨ E.EnumTraceWordBounded inp B fuel t1 st1)

@[simp] theorem EnumTraceWordBounded_zero (E : RAMDynamicEnumerator) (inp : RAMInput)
    (B t0 : ℕ) (st : RAMState) : E.EnumTraceWordBounded inp B 0 t0 st ↔ True := Iff.rfl

theorem EnumTraceWordBounded_succ (E : RAMDynamicEnumerator) (inp : RAMInput)
    (B fuel t0 : ℕ) (st : RAMState) :
    E.EnumTraceWordBounded inp B (fuel + 1) t0 st ↔
      let (st1, s1, m1) := E.enumNext.exec inp st
      let t1 := t0 + 1 + s1
      m1 ≤ (B + t1 + 2) ^ E.wExp ∧
      (st1.regs E.hasItemReg = 0 ∨ E.EnumTraceWordBounded inp B fuel t1 st1) := Iff.rfl

/-- Word-boundedness of an update sequence starting from persistent state `st` at elapsed
time `t0` and stream base bound `B`. -/
@[expose] def UpdatesWordBounded (E : RAMDynamicEnumerator) (inp : RAMInput) :
    ℕ → ℕ → List DBUpdateOp → RAMState → Prop
  | _, _, [], _ => True
  | B, t0, op :: ops, st =>
    let (st1, tu1, m1) := E.applyUpdateStep inp st op
    let B1 := max B op.maxArg
    let t1 := t0 + tu1
    m1 ≤ (B1 + t1 + 2) ^ E.wExp ∧ E.UpdatesWordBounded inp B1 t1 ops st1

@[simp] theorem UpdatesWordBounded_nil (E : RAMDynamicEnumerator) (inp : RAMInput)
    (B t0 : ℕ) (st : RAMState) : E.UpdatesWordBounded inp B t0 [] st ↔ True := Iff.rfl

theorem UpdatesWordBounded_cons (E : RAMDynamicEnumerator) (inp : RAMInput)
    (B t0 : ℕ) (op : DBUpdateOp) (ops : List DBUpdateOp) (st : RAMState) :
    E.UpdatesWordBounded inp B t0 (op :: ops) st ↔
      let (st1, tu1, m1) := E.applyUpdateStep inp st op
      let B1 := max B op.maxArg
      let t1 := t0 + tu1
      m1 ≤ (B1 + t1 + 2) ^ E.wExp ∧ E.UpdatesWordBounded inp B1 t1 ops st1 := Iff.rfl

/-- Total elapsed time of `prep` followed by `ops`. -/
@[expose] def updatesTotalTime (E : RAMDynamicEnumerator) (inp : RAMInput) :
    List DBUpdateOp → RAMState → ℕ
  | [], _ => 0
  | op :: ops, st =>
    let (st1, tu1, _) := E.applyUpdateStep inp st op
    tu1 + E.updatesTotalTime inp ops st1

@[simp] theorem updatesTotalTime_nil (E : RAMDynamicEnumerator) (inp : RAMInput)
    (st : RAMState) : E.updatesTotalTime inp [] st = 0 := rfl

theorem updatesTotalTime_cons (E : RAMDynamicEnumerator) (inp : RAMInput)
    (op : DBUpdateOp) (ops : List DBUpdateOp) (st : RAMState) :
    E.updatesTotalTime inp (op :: ops) st =
      let (st1, tu1, _) := E.applyUpdateStep inp st op
      tu1 + E.updatesTotalTime inp ops st1 := rfl

/-- `E` dynamically enumerates `rpqEval D' q` over alphabet `Sym`: for every initial `(D₀, q)` and
valid update sequence `ops` yielding `D'`, `prep` + `ops` + `runEnumFrom` is word-bounded,
terminates within `|q(D')| + 1` calls, and emits every pair in `q(D')` without duplicates. -/
@[expose] def EnumeratesDynamic {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMDynamicEnumerator) : Prop :=
  ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp),
    ValidUpdateSeq D₀.toDynGraphDB ops →
    let inp := encodeDBQuery (D₀, q)
    let D' := applyUpdateSeq D₀.toDynGraphDB ops
    let target := rpqEvalFinset D'.toGraphDB q
    let (st0, sp, mp) := E.prep.exec inp .init
    let (stU, _, _) := E.applyUpdates inp ops st0
    let tU := (1 + sp) + E.updatesTotalTime inp ops st0
    let B := max inp.baseBound (opsMaxArg ops)
    let (stI, si, mi) := E.enumInit.exec inp stU
    let (items, _, _, done) := E.runEnumFrom inp (target.card + 1) stU
    done = true ∧
    items.Nodup ∧
    (∀ p, p ∈ items ↔ p ∈ rpqEval D'.toGraphDB q) ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.UpdatesWordBounded inp inp.baseBound (1 + sp) ops st0 ∧
    mi ≤ (B + (tU + si) + 2) ^ E.wExp ∧
    E.EnumTraceWordBounded inp B (target.card + 1) (tU + si) stI

/-- `E` dynamically enumerates `rpqEval D' q` in strict lexicographical order `D'.PairLt`. -/
@[expose] def EnumeratesSortedDynamic {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMDynamicEnumerator) : Prop :=
  E.EnumeratesDynamic (Sym := Sym) ∧
  ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp),
    ValidUpdateSeq D₀.toDynGraphDB ops →
    let D' := applyUpdateSeq D₀.toDynGraphDB ops
    let target := rpqEvalFinset D'.toGraphDB q
    let st0 := (E.prep.exec (encodeDBQuery (D₀, q)) .init).1
    let stU := (E.applyUpdates (encodeDBQuery (D₀, q)) ops st0).1
    ((E.runEnumFrom (encodeDBQuery (D₀, q)) (target.card + 1) stU).1).Pairwise D'.PairLt

/-- `E` dynamically enumerates a `q(D')`-approximation (`IsRPQApprox D'.toGraphDB q`). -/
@[expose] def EnumeratesApproxDynamic {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMDynamicEnumerator) : Prop :=
  ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp),
    ValidUpdateSeq D₀.toDynGraphDB ops →
    let inp := encodeDBQuery (D₀, q)
    let D' := applyUpdateSeq D₀.toDynGraphDB ops
    let target := rpqEvalFinset D'.toGraphDB q
    let (st0, sp, mp) := E.prep.exec inp .init
    let (stU, _, _) := E.applyUpdates inp ops st0
    let tU := (1 + sp) + E.updatesTotalTime inp ops st0
    let B := max inp.baseBound (opsMaxArg ops)
    let (stI, si, mi) := E.enumInit.exec inp stU
    let (items, _, _, done) := E.runEnumFrom inp (target.card + 1) stU
    done = true ∧
    items.Nodup ∧
    IsRPQApprox D'.toGraphDB q items.toFinset ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.UpdatesWordBounded inp inp.baseBound (1 + sp) ops st0 ∧
    mi ≤ (B + (tU + si) + 2) ^ E.wExp ∧
    E.EnumTraceWordBounded inp B (target.card + 1) (tU + si) stI

/-- `E` achieves preprocessing `O(max 1 (tP D₀ q))`, per-update time `O(max 1 (tU D_cur q))`,
and worst-case delay `O(max 1 (tD D' q))`. -/
@[expose] def HasDynamicBounds {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMDynamicEnumerator)
    (tP : AdjGraphDB Sym → RE Sym → ℝ)
    (tU : DynGraphDB Sym → RE Sym → ℝ)
    (tD : DynGraphDB Sym → RE Sym → ℝ) : Prop :=
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym),
    ((1 + (E.prep.exec (encodeDBQuery (D₀, q)) .init).2.1 : ℕ) : ℝ) ≤
      C₁ * max 1 (tP D₀ q)) ∧
  (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp)
      (op : DBUpdateOp),
    ValidUpdateSeq D₀.toDynGraphDB (ops ++ [op]) →
    let inp := encodeDBQuery (D₀, q)
    let st0 := (E.prep.exec inp .init).1
    let stU := (E.applyUpdates inp ops st0).1
    let Dcur := applyUpdateSeq D₀.toDynGraphDB ops
    ((E.applyUpdateStep inp stU op).2.1 : ℝ) ≤ C₂ * max 1 (tU Dcur q)) ∧
  (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (D₀ : AdjGraphDB Sym) (q : RE Sym) (ops : List DBUpdateOp),
    ValidUpdateSeq D₀.toDynGraphDB ops →
    let inp := encodeDBQuery (D₀, q)
    let st0 := (E.prep.exec inp .init).1
    let stU := (E.applyUpdates inp ops st0).1
    let D' := applyUpdateSeq D₀.toDynGraphDB ops
    ((E.runEnumFrom inp ((rpqEvalFinset D'.toGraphDB q).card + 1) stU).2.1 : ℝ) ≤
      C₃ * max 1 (tD D' q))

theorem EnumeratesDynamic.toApprox {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {E : RAMDynamicEnumerator} (h : E.EnumeratesDynamic (Sym := Sym)) :
    E.EnumeratesApproxDynamic (Sym := Sym) := by
  intro D₀ q ops hval
  obtain ⟨hd, hnd, hmem, hmp, huwb, hmi, htwb⟩ := h D₀ q ops hval
  refine ⟨hd, hnd, ⟨?_, ?_⟩, hmp, huwb, hmi, htwb⟩
  · intro p hp
    exact (hmem p).mp (List.mem_toFinset.mp hp)
  · intro u v huv
    have hmem' := List.mem_toFinset.mpr ((hmem (u, v)).mpr huv)
    exact ⟨⟨v, hmem'⟩, ⟨u, hmem'⟩⟩

end RAMDynamicEnumerator

/-! ### 3. `O(1)`-Update Persistent Graph Storage (`dynEnumPrep` & `dynEnumUpdate`) -/

/-- Persistent RAM invariant for a dynamic graph database `D : DynGraphDB Sym` stored in:
- `reg 0 = |Σ| + 1`, `reg 1 = vHead` (1-indexed), `reg 2 = vTail` (1-indexed),
  `reg 3 = |vList|`, `reg 4 = |edges|`;
- `bank 0 = vPrev` (1-indexed), `bank 1 = vNext` (1-indexed);
- `bank 2 = eSrc`, `bank 3 = eLbl` (`code + 1`), `bank 4 = eDst`;
- `bank 5 = ePos` (`Nat.pair u (Nat.pair l v) ↦ pos + 1`, or `0` if absent). -/
@[expose] noncomputable def DynStateInv {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (st : RAMState) : Prop :=
  st.regs 0 = Fintype.card Sym + 1 ∧
  st.regs 3 = D.vList.length ∧
  st.regs 4 = D.edges.card ∧
  (if h : D.vList = [] then st.regs 1 = 0 ∧ st.regs 2 = 0
   else st.regs 1 = D.vList.head h + 1 ∧ st.regs 2 = D.vList.getLast h + 1) ∧
  (∀ (i : ℕ) (hi : i < D.vList.length),
    st.mem 0 (D.vList[i]) = (if h0 : i = 0 then 0 else D.vList[i - 1]'(by omega) + 1) ∧
    st.mem 1 (D.vList[i]) =
      (if hlast : i + 1 < D.vList.length then D.vList[i + 1]'hlast + 1 else 0)) ∧
  (∀ k < D.edges.card,
    ∃ (l : ℕ) (hl : l < Fintype.card Sym),
      st.mem 3 k = l + 1 ∧
      (st.mem 2 k, (Fintype.equivFin Sym).symm ⟨l, hl⟩, st.mem 4 k) ∈ D.edges ∧
      st.mem 5 (Nat.pair (st.mem 2 k) (Nat.pair l (st.mem 4 k))) = k + 1) ∧
  (∀ u l v,
    (∃ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∈ D.edges) →
      ∃ k < D.edges.card,
        st.mem 5 (Nat.pair u (Nat.pair l v)) = k + 1 ∧
        st.mem 2 k = u ∧ st.mem 3 k = l + 1 ∧ st.mem 4 k = v) ∧
  (∀ u l v,
    (∀ hl : l < Fintype.card Sym, (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∉ D.edges) →
      st.mem 5 (Nat.pair u (Nat.pair l v)) = 0)

/-- Preprocessing program initializing the DLL and compact active edge array from
`encodeDBQuery (D₀, q)` in `O(|D₀|)` time. Uses registers `0..15` and banks `0..5`. -/
@[expose] def dynEnumPrep : RAMProg :=
  RAMProg.seqList
    [ .readIn 5 0 (.lit 0), .readIn 0 0 (.lit 1), .assign 3 (.reg 5), .assign 4 (.lit 0)
    , .ite (.reg 5) (RAMProg.seqList [ .assign 1 (.lit 1), .assign 2 (.reg 5) ])
        (RAMProg.seqList [ .assign 1 (.lit 0), .assign 2 (.lit 0) ])
    , .forRange 6 (.reg 5) (RAMProg.seqList
        [ .store (.lit 0) (.reg 6) (.reg 6)
        , .ite (.binOp .lt (.binOp .add (.reg 6) (.lit 1)) (.reg 5))
            (.store (.lit 1) (.reg 6) (.binOp .add (.reg 6) (.lit 2)))
            (.store (.lit 1) (.reg 6) (.lit 0)) ])
    , .forRange 6 (.reg 5) (.forRange 7 (.binOp .sub (.reg 0) (.lit 1)) (RAMProg.seqList
        [ .assign 8 (.binOp .add (.binOp .mul (.reg 6) (.reg 0))
            (.binOp .add (.reg 7) (.lit 1)))
        , .readIn 9 1 (.reg 8), .readIn 10 1 (.binOp .add (.reg 8) (.lit 1))
        , .forRange 11 (.binOp .sub (.reg 10) (.reg 9)) (RAMProg.seqList
            [ .readIn 12 2 (.binOp .add (.reg 9) (.reg 11)), .store (.lit 2) (.reg 4) (.reg 6)
            , .store (.lit 3) (.reg 4) (.binOp .add (.reg 7) (.lit 1))
            , .store (.lit 4) (.reg 4) (.reg 12)
            , .assign 13 (.binOp .pair (.reg 6) (.binOp .pair (.reg 7) (.reg 12)))
            , .store (.lit 5) (.reg 13) (.binOp .add (.reg 4) (.lit 1))
            , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ]) ])) ]

/-- `O(1)` worst-case update program reading `(tag, a1, a2, a3)` from registers `6, 7, 8, 9` and
mutating persistent registers `1..4` and banks `0..5`. Uses scratch registers `10..15`. -/
@[expose] def dynEnumUpdate : RAMProg :=
  .ite (.binOp .eq (.reg 6) (.lit 0)) (RAMProg.seqList
    [ .store (.lit 2) (.reg 4) (.reg 7), .store (.lit 3) (.reg 4) (.binOp .add (.reg 8) (.lit 1))
    , .store (.lit 4) (.reg 4) (.reg 9)
    , .assign 10 (.binOp .pair (.reg 7) (.binOp .pair (.reg 8) (.reg 9)))
    , .store (.lit 5) (.reg 10) (.binOp .add (.reg 4) (.lit 1))
    , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ])
  (.ite (.binOp .eq (.reg 6) (.lit 1)) (RAMProg.seqList
    [ .assign 10 (.binOp .pair (.reg 7) (.binOp .pair (.reg 8) (.reg 9)))
    , .load 11 (.lit 5) (.reg 10), .assign 11 (.binOp .sub (.reg 11) (.lit 1))
    , .assign 12 (.binOp .sub (.reg 4) (.lit 1))
    , .ite (.binOp .lt (.reg 11) (.reg 12)) (RAMProg.seqList
        [ .load 13 (.lit 2) (.reg 12), .load 14 (.lit 3) (.reg 12), .load 15 (.lit 4) (.reg 12)
        , .store (.lit 2) (.reg 11) (.reg 13), .store (.lit 3) (.reg 11) (.reg 14)
        , .store (.lit 4) (.reg 11) (.reg 15), .assign 14 (.binOp .sub (.reg 14) (.lit 1))
        , .store (.lit 5) (.binOp .pair (.reg 13) (.binOp .pair (.reg 14) (.reg 15)))
            (.binOp .add (.reg 11) (.lit 1)) ]) .skip
    , .store (.lit 5) (.reg 10) (.lit 0), .assign 4 (.reg 12) ])
  (.ite (.binOp .eq (.reg 6) (.lit 2)) (RAMProg.seqList
    [ .ite (.reg 2) (RAMProg.seqList
        [ .assign 10 (.binOp .sub (.reg 2) (.lit 1))
        , .store (.lit 1) (.reg 10) (.binOp .add (.reg 7) (.lit 1))
        , .store (.lit 0) (.reg 7) (.reg 2), .store (.lit 1) (.reg 7) (.lit 0)
        , .assign 2 (.binOp .add (.reg 7) (.lit 1)) ]) (RAMProg.seqList
        [ .assign 1 (.binOp .add (.reg 7) (.lit 1)), .assign 2 (.binOp .add (.reg 7) (.lit 1))
        , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0) ])
    , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
    (RAMProg.seqList
      [ .load 10 (.lit 0) (.reg 7), .load 11 (.lit 1) (.reg 7)
      , .ite (.reg 10) (.store (.lit 1) (.binOp .sub (.reg 10) (.lit 1)) (.reg 11))
          (.assign 1 (.reg 11))
      , .ite (.reg 11) (.store (.lit 0) (.binOp .sub (.reg 11) (.lit 1)) (.reg 10))
          (.assign 2 (.reg 10))
      , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0)
      , .assign 3 (.binOp .sub (.reg 3) (.lit 1)) ])))

theorem dynEnumPrep_eq :
    dynEnumPrep = RAMProg.seqList
      [ .readIn 5 0 (.lit 0), .readIn 0 0 (.lit 1), .assign 3 (.reg 5), .assign 4 (.lit 0)
      , .ite (.reg 5) (RAMProg.seqList [ .assign 1 (.lit 1), .assign 2 (.reg 5) ])
          (RAMProg.seqList [ .assign 1 (.lit 0), .assign 2 (.lit 0) ])
      , .forRange 6 (.reg 5) (RAMProg.seqList
          [ .store (.lit 0) (.reg 6) (.reg 6)
          , .ite (.binOp .lt (.binOp .add (.reg 6) (.lit 1)) (.reg 5))
              (.store (.lit 1) (.reg 6) (.binOp .add (.reg 6) (.lit 2)))
              (.store (.lit 1) (.reg 6) (.lit 0)) ])
      , .forRange 6 (.reg 5) (.forRange 7 (.binOp .sub (.reg 0) (.lit 1)) (RAMProg.seqList
          [ .assign 8 (.binOp .add (.binOp .mul (.reg 6) (.reg 0))
              (.binOp .add (.reg 7) (.lit 1)))
          , .readIn 9 1 (.reg 8), .readIn 10 1 (.binOp .add (.reg 8) (.lit 1))
          , .forRange 11 (.binOp .sub (.reg 10) (.reg 9)) (RAMProg.seqList
              [ .readIn 12 2 (.binOp .add (.reg 9) (.reg 11)), .store (.lit 2) (.reg 4) (.reg 6)
              , .store (.lit 3) (.reg 4) (.binOp .add (.reg 7) (.lit 1))
              , .store (.lit 4) (.reg 4) (.reg 12)
              , .assign 13 (.binOp .pair (.reg 6) (.binOp .pair (.reg 7) (.reg 12)))
              , .store (.lit 5) (.reg 13) (.binOp .add (.reg 4) (.lit 1))
              , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ]) ])) ] := rfl

theorem dynEnumUpdate_eq :
    dynEnumUpdate =
      .ite (.binOp .eq (.reg 6) (.lit 0))
        (RAMProg.seqList
          [ .store (.lit 2) (.reg 4) (.reg 7)
          , .store (.lit 3) (.reg 4) (.binOp .add (.reg 8) (.lit 1))
          , .store (.lit 4) (.reg 4) (.reg 9)
          , .assign 10 (.binOp .pair (.reg 7) (.binOp .pair (.reg 8) (.reg 9)))
          , .store (.lit 5) (.reg 10) (.binOp .add (.reg 4) (.lit 1))
          , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ])
      (.ite (.binOp .eq (.reg 6) (.lit 1))
        (RAMProg.seqList
          [ .assign 10 (.binOp .pair (.reg 7) (.binOp .pair (.reg 8) (.reg 9)))
          , .load 11 (.lit 5) (.reg 10), .assign 11 (.binOp .sub (.reg 11) (.lit 1))
          , .assign 12 (.binOp .sub (.reg 4) (.lit 1))
          , .ite (.binOp .lt (.reg 11) (.reg 12)) (RAMProg.seqList
              [ .load 13 (.lit 2) (.reg 12), .load 14 (.lit 3) (.reg 12)
              , .load 15 (.lit 4) (.reg 12), .store (.lit 2) (.reg 11) (.reg 13)
              , .store (.lit 3) (.reg 11) (.reg 14), .store (.lit 4) (.reg 11) (.reg 15)
              , .assign 14 (.binOp .sub (.reg 14) (.lit 1))
              , .store (.lit 5) (.binOp .pair (.reg 13) (.binOp .pair (.reg 14) (.reg 15)))
                  (.binOp .add (.reg 11) (.lit 1)) ]) .skip
          , .store (.lit 5) (.reg 10) (.lit 0), .assign 4 (.reg 12) ])
      (.ite (.binOp .eq (.reg 6) (.lit 2))
        (RAMProg.seqList
          [ .ite (.reg 2) (RAMProg.seqList
              [ .assign 10 (.binOp .sub (.reg 2) (.lit 1))
              , .store (.lit 1) (.reg 10) (.binOp .add (.reg 7) (.lit 1))
              , .store (.lit 0) (.reg 7) (.reg 2), .store (.lit 1) (.reg 7) (.lit 0)
              , .assign 2 (.binOp .add (.reg 7) (.lit 1)) ]) (RAMProg.seqList
              [ .assign 1 (.binOp .add (.reg 7) (.lit 1)), .assign 2 (.binOp .add (.reg 7) (.lit 1))
              , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0) ])
          , .assign 3 (.binOp .add (.reg 3) (.lit 1)) ])
        (RAMProg.seqList
          [ .load 10 (.lit 0) (.reg 7), .load 11 (.lit 1) (.reg 7)
          , .ite (.reg 10) (.store (.lit 1) (.binOp .sub (.reg 10) (.lit 1)) (.reg 11))
              (.assign 1 (.reg 11))
          , .ite (.reg 11) (.store (.lit 0) (.binOp .sub (.reg 11) (.lit 1)) (.reg 10))
              (.assign 2 (.reg 10))
          , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0)
          , .assign 3 (.binOp .sub (.reg 3) (.lit 1)) ]))) := rfl

/-! ### 4. Specification of `dynEnumPrep` and `dynEnumUpdate` -/

theorem nat_pair_triple_le (a b c B : ℕ) (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) :
    Nat.pair a (Nat.pair b c) ≤ (B + 2) ^ 4 := by
  have hbc : Nat.pair b c ≤ (B + 1) ^ 2 := by
    have h1 := Nat.pair_lt_max_add_one_sq b c
    have h2 : max b c + 1 ≤ B + 1 := by omega
    exact (Nat.le_of_lt h1).trans (Nat.pow_le_pow_left h2 2)
  have h1 := Nat.pair_lt_max_add_one_sq a (Nat.pair b c)
  have hmax : max a (Nat.pair b c) + 1 ≤ (B + 2) ^ 2 := by
    have hB : B ≤ (B + 1) ^ 2 := by nlinarith
    have hm : max a (Nat.pair b c) ≤ (B + 1) ^ 2 := max_le (ha.trans hB) hbc
    nlinarith
  have h2 : (max a (Nat.pair b c) + 1) ^ 2 ≤ ((B + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hmax 2
  calc Nat.pair a (Nat.pair b c) ≤ (max a (Nat.pair b c) + 1) ^ 2 := Nat.le_of_lt h1
    _ ≤ ((B + 2) ^ 2) ^ 2 := h2
    _ = (B + 2) ^ 4 := by ring

private noncomputable def DynEdgeInv {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (inp : RAMInput) (cnt : ℕ) (s : RAMState) : Prop :=
  let N := D₀.numVerts; let K := Fintype.card Sym + 1
  s.regs 0 = K ∧ s.regs 1 = (if N = 0 then 0 else 1) ∧ s.regs 2 = (if N = 0 then 0 else N) ∧
  s.regs 3 = N ∧ s.regs 4 = cnt ∧ s.regs 5 = N ∧
  (∀ u < N, s.mem 0 u = u ∧ s.mem 1 u = if u + 1 < N then u + 2 else 0) ∧
  (∀ k < cnt,
    ∃ (l : ℕ) (hl : l < Fintype.card Sym),
      s.mem 3 k = l + 1 ∧
      (s.mem 2 k, (Fintype.equivFin Sym).symm ⟨l, hl⟩, s.mem 4 k) ∈ D₀.toDynGraphDB.edges ∧
      s.mem 5 (Nat.pair (s.mem 2 k) (Nat.pair l (s.mem 4 k))) = k + 1) ∧
  (∀ u l v,
    (∃ (_hu : u < N) (_hl : l < Fintype.card Sym) (p : ℕ),
      p < cnt ∧ inp.read 1 (u * K + (l + 1)) ≤ p ∧
      p < inp.read 1 (u * K + (l + 1) + 1) ∧ inp.read 2 p = v) →
    ∃ k < cnt,
      s.mem 5 (Nat.pair u (Nat.pair l v)) = k + 1 ∧
      s.mem 2 k = u ∧ s.mem 3 k = l + 1 ∧ s.mem 4 k = v) ∧
  (∀ u l v,
    (∀ (_hu : u < N) (_hl : l < Fintype.card Sym) (p : ℕ),
      p < cnt → inp.read 1 (u * K + (l + 1)) ≤ p →
      p < inp.read 1 (u * K + (l + 1) + 1) → inp.read 2 p ≠ v) →
    s.mem 5 (Nat.pair u (Nat.pair l v)) = 0)

private theorem dynEnum_slot_edge_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym)
    (u : Fin D₀.numVerts) (l : ℕ) (hl : l < Fintype.card Sym) (v : Fin D₀.numVerts) :
    (u.val, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v.val) ∈ D₀.toDynGraphDB.edges ↔
      ∃ p, (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1)) ≤ p ∧
        p < (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1) + 1) ∧
        (encodeDBQuery (D₀, q)).read 2 p = v.val := by
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  have hread_lt3 : ∀ b < 3, ∀ i, (encodeDBQuery (D₀, q)).read b i =
      (encodeAdjGraph D₀.toAdjSigmaGraph).read b i := fun b hb i ↦
    by simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  rw [D₀.mem_toDynGraphDB_edges]
  simp only [u.isLt, v.isLt, exists_true_left]
  have hsucc : (⟨l + 1, by omega⟩ : Fin (Fintype.card Sym + 1)) = Fin.succ ⟨l, hl⟩ := Fin.ext rfl
  have hcode : optionCode.symm (⟨l + 1, by omega⟩ : Fin (Fintype.card Sym + 1)) =
      some ((Fintype.equivFin Sym).symm ⟨l, hl⟩) := by
    change (Fintype.equivFin Sym).optionCongr.symm
      (finSuccEquiv (Fintype.card Sym) (⟨l + 1, by omega⟩ : Fin (Fintype.card Sym + 1))) = _
    rw [hsucc, finSuccEquiv_succ]; rfl
  have hm := hAdj.2.2.2.2.2.2.2.2.2.2.2.1 u ⟨l + 1, by omega⟩ v
  rw [hcode] at hm
  change (u, some ((Fintype.equivFin Sym).symm ⟨l, hl⟩), v) ∈ D₀.toSigmaGraph.edges ↔ _
  rw [hm]; simp only [hread_lt3 1 (by omega), hread_lt3 2 (by omega)]

private theorem dynEnum_slot_nodup {Sym : Type*} [Fintype Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym)
    (u : Fin D₀.numVerts) (l : ℕ) (hl : l < Fintype.card Sym) (p₁ p₂ : ℕ)
    (hp1a : (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1)) ≤ p₁)
    (hp1b : p₁ < (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1) + 1))
    (hp2a : (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1)) ≤ p₂)
    (hp2b : p₂ < (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1) + 1))
    (heq : (encodeDBQuery (D₀, q)).read 2 p₁ = (encodeDBQuery (D₀, q)).read 2 p₂) : p₁ = p₂ := by
  classical
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  have hread_lt3 : ∀ b < 3, ∀ i, (encodeDBQuery (D₀, q)).read b i =
      (encodeAdjGraph D₀.toAdjSigmaGraph).read b i := fun b hb i ↦
    by simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  set inp := encodeDBQuery (D₀, q); set K := Fintype.card Sym + 1
  set s := inp.read 1 (u.val * K + (l + 1)); set e := inp.read 1 (u.val * K + (l + 1) + 1)
  have hCSR_leM : ∀ idx ≤ D₀.numVerts * K, inp.read 1 idx ≤ D₀.toGraphDB.edges.card := by
    intro idx hidx
    have hstep : ∀ d, idx + d ≤ D₀.numVerts * K → inp.read 1 idx ≤ inp.read 1 (idx + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd; refine (ih (by omega)).trans ?_
        rw [hread_lt3 1 (by omega), hread_lt3 1 (by omega)]
        exact hAdj.2.2.2.2.2.2.2.2.1 (idx + d) (by dsimp only [K] at hd; omega)
    have h1 := hstep (D₀.numVerts * K - idx) (by omega)
    rw [show idx + (D₀.numVerts * K - idx) = D₀.numVerts * K by omega] at h1
    have hEnd : inp.read 1 (D₀.numVerts * K) ≤ D₀.toGraphDB.edges.card := by
      rw [hread_lt3 1 (by omega)]; dsimp only [K]; exact hAdj.2.2.2.2.2.2.2.1.le
    exact h1.trans hEnd
  have hcode : optionCode.symm (⟨l + 1, by omega⟩ : Fin K) =
      some ((Fintype.equivFin Sym).symm ⟨l, hl⟩) := by
    have hsucc : (⟨l + 1, by omega⟩ : Fin (Fintype.card Sym + 1)) = Fin.succ ⟨l, hl⟩ := Fin.ext rfl
    change (Fintype.equivFin Sym).optionCongr.symm
      (finSuccEquiv (Fintype.card Sym) (⟨l + 1, by omega⟩ : Fin (Fintype.card Sym + 1))) = _
    rw [hsucc, finSuccEquiv_succ]; rfl
  have hlen : e - s = (D₀.adj u (some ((Fintype.equivFin Sym).symm ⟨l, hl⟩))).length := by
    have hd := hAdj.2.2.2.2.2.2.2.2.2.2.1 u ⟨l + 1, by omega⟩
    rw [hcode] at hd; simpa [s, e, hread_lt3 1 (by omega)] using hd
  set A := (D₀.adj u (some ((Fintype.equivFin Sym).symm ⟨l, hl⟩))).toFinset
  have hcardA : A.card = e - s := by rw [List.toFinset_card_of_nodup (D₀.adj_nodup u _), hlen]
  have hmemA : ∀ p, s ≤ p → p < e →
      ∃ hv : inp.read 2 p < D₀.numVerts, (⟨inp.read 2 p, hv⟩ : Fin D₀.numVerts) ∈ A := by
    intro p hpa hpb
    have hpM : p < D₀.toGraphDB.edges.card := lt_of_lt_of_le hpb (hCSR_leM _ (by
      calc u.val * K + (l + 1) + 1 ≤ u.val * K + K := by dsimp only [K]; omega
        _ = (u.val + 1) * K := by ring
        _ ≤ D₀.numVerts * K := Nat.mul_le_mul_right K u.isLt))
    have hv : inp.read 2 p < D₀.numVerts := by
      rw [hread_lt3 2 (by omega)]; exact hAdj.2.2.2.2.2.2.2.2.2.1 p hpM
    refine ⟨hv, ?_⟩
    have hedge := (dynEnum_slot_edge_iff D₀ q u l hl ⟨inp.read 2 p, hv⟩).mpr ⟨p, hpa, hpb, rfl⟩
    rcases (D₀.mem_toDynGraphDB_edges _ _ _).mp hedge with ⟨_, _, hge⟩
    simp only [AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq, AdjSigmaGraph.toSigmaGraph_eq,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset,
      Prod.mk.injEq] at hge
    rcases hge with ⟨u', x', v', hv', hu', hx', hv''⟩
    have : u' = u := hu'; subst this
    have : x' = some ((Fintype.equivFin Sym).symm ⟨l, hl⟩) := hx'; subst this
    have : v' = ⟨inp.read 2 p, hv⟩ := hv''; subst this
    exact List.mem_toFinset.mpr hv'
  let f : Fin (e - s) → A := fun k ↦
    ⟨⟨inp.read 2 (s + k.val), (hmemA _ (by omega) (by omega)).1⟩,
     (hmemA _ (by omega) (by omega)).2⟩
  have hs_eq : s = (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1)) :=
    rfl
  have he_eq : e =
      (encodeDBQuery (D₀, q)).read 1 (u.val * (Fintype.card Sym + 1) + (l + 1) + 1) := rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hvA⟩
    have hge : (u, some ((Fintype.equivFin Sym).symm ⟨l, hl⟩), v) ∈ D₀.toGraphDB.edges := by
      simp only [AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq, AdjSigmaGraph.toSigmaGraph_eq,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset,
        Prod.mk.injEq]
      exact ⟨u, some _, v, List.mem_toFinset.mp hvA, rfl, rfl, rfl⟩
    obtain ⟨p, hpa, hpb, hpv⟩ := (dynEnum_slot_edge_iff D₀ q u l hl v).mp
      ((D₀.mem_toDynGraphDB_edges _ _ _).mpr ⟨u.isLt, v.isLt, hge⟩)
    refine ⟨⟨p - s, by rw [hs_eq, he_eq]; omega⟩, Subtype.ext (Fin.ext ?_)⟩
    dsimp only [f]; rw [show s + (p - s) = p by rw [hs_eq]; omega, hpv]
  have hinj : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [hcardA]⟩ |>.1
  have hfeq : f ⟨p₁ - s, by rw [hs_eq, he_eq]; omega⟩ =
      f ⟨p₂ - s, by rw [hs_eq, he_eq]; omega⟩ := by
    apply Subtype.ext; apply Fin.ext; dsimp only [f]
    rw [show s + (p₁ - s) = p₁ by rw [hs_eq]; omega,
      show s + (p₂ - s) = p₂ by rw [hs_eq]; omega, heq]
  have hfin := congrArg Fin.val (hinj hfeq); dsimp only at hfin; rw [hs_eq] at hfin; omega

private noncomputable def dynEnumPrepInnerBody : RAMProg :=
  RAMProg.seqList
    [ .readIn 12 2 (.binOp .add (.reg 9) (.reg 11))
    , .store (.lit 2) (.reg 4) (.reg 6), .store (.lit 3) (.reg 4) (.binOp .add (.reg 7) (.lit 1))
    , .store (.lit 4) (.reg 4) (.reg 12)
    , .assign 13 (.binOp .pair (.reg 6) (.binOp .pair (.reg 7) (.reg 12)))
    , .store (.lit 5) (.reg 13) (.binOp .add (.reg 4) (.lit 1))
    , .assign 4 (.binOp .add (.reg 4) (.lit 1)) ]

private noncomputable def dynEnumPrepMidBody : RAMProg :=
  RAMProg.seqList
    [ .assign 8 (.binOp .add (.binOp .mul (.reg 6) (.reg 0)) (.binOp .add (.reg 7) (.lit 1)))
    , .readIn 9 1 (.reg 8), .readIn 10 1 (.binOp .add (.reg 8) (.lit 1))
    , .forRange 11 (.binOp .sub (.reg 10) (.reg 9)) dynEnumPrepInnerBody ]

private noncomputable def dynEnumPrepOuterBody : RAMProg :=
  .forRange 7 (.binOp .sub (.reg 0) (.lit 1)) dynEnumPrepMidBody

private theorem dynEnum_db_bounds {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D₀, q)
    (∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D₀.toAdjSigmaGraph).read b i) ∧
    inp.read 0 0 = D₀.numVerts ∧ inp.read 0 1 = Fintype.card Sym + 1 ∧
    D₀.numVerts ≤ inp.baseBound ∧ Fintype.card Sym + 1 ≤ inp.baseBound ∧
    D₀.toGraphDB.edges.card ≤ inp.baseBound := by
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  have hread : ∀ b < 3, ∀ i, (encodeDBQuery (D₀, q)).read b i =
      (encodeAdjGraph D₀.toAdjSigmaGraph).read b i := fun b hb i ↦ by
    simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hr00 : (encodeDBQuery (D₀, q)).read 0 0 = D₀.numVerts := by
    rw [hread 0 (by omega)]; exact hAdj.2.2.2.1
  have hr01 : (encodeDBQuery (D₀, q)).read 0 1 = Fintype.card Sym + 1 := by
    rw [hread 0 (by omega)]; exact hAdj.2.2.2.2.1
  have h02 : (encodeDBQuery (D₀, q)).read 0 2 = D₀.toGraphDB.edges.card := by
    rw [hread 0 (by omega)]; exact hAdj.2.2.2.2.2.1
  exact ⟨hread, hr00, hr01, hr00 ▸ (encodeDBQuery (D₀, q)).read_le_baseBound 0 0,
    hr01 ▸ (encodeDBQuery (D₀, q)).read_le_baseBound 0 1,
    h02 ▸ (encodeDBQuery (D₀, q)).read_le_baseBound 0 2⟩

private theorem dynEnumPrep_inner_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym)
    (hCSR_mono : ∀ a b, a ≤ b → b ≤ D₀.numVerts * (Fintype.card Sym + 1) →
      (encodeDBQuery (D₀, q)).read 1 a ≤ (encodeDBQuery (D₀, q)).read 1 b)
    (hCSR_leM : ∀ idx ≤ D₀.numVerts * (Fintype.card Sym + 1),
      (encodeDBQuery (D₀, q)).read 1 idx ≤ D₀.toGraphDB.edges.card)
    (u l : ℕ) (hu : u < D₀.numVerts) (hl : l < Fintype.card Sym) (sA : RAMState)
    (hsA : sA.regs 6 = u ∧ sA.regs 7 = l ∧
      sA.regs 9 = (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1)) ∧
      DynEdgeInv D₀ (encodeDBQuery (D₀, q))
        ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) sA) :
    (RAMProg.execFor 11 (dynEnumPrepInnerBody.exec (encodeDBQuery (D₀, q)))
      ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
        (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) 0 sA).1.regs 6 = u ∧
    DynEdgeInv D₀ (encodeDBQuery (D₀, q))
      ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1))
      (RAMProg.execFor 11 (dynEnumPrepInnerBody.exec (encodeDBQuery (D₀, q)))
        ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
          (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) 0 sA).1 ∧
    (RAMProg.execFor 11 (dynEnumPrepInnerBody.exec (encodeDBQuery (D₀, q)))
      ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
        (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) 0 sA).2.1 ≤
      ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
        (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) * 15 ∧
    (RAMProg.execFor 11 (dynEnumPrepInnerBody.exec (encodeDBQuery (D₀, q)))
      ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
        (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1))) 0 sA).2.2 ≤
      max 0 (max ((encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1) + 1) -
        (encodeDBQuery (D₀, q)).read 1 (u * (Fintype.card Sym + 1) + (l + 1)))
        (((encodeDBQuery (D₀, q)).baseBound + 3) ^ 4)) := by
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  set inp := encodeDBQuery (D₀, q)
  set N := D₀.numVerts; set K := Fintype.card Sym + 1; set M := D₀.toGraphDB.edges.card
  set Z := (inp.baseBound + 3) ^ 4
  set slot := u * K + (l + 1); set p0 := inp.read 1 slot; set p1 := inp.read 1 (slot + 1)
  have hdb := dynEnum_db_bounds D₀ q
  change (∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D₀.toAdjSigmaGraph).read b i) ∧
    inp.read 0 0 = N ∧ inp.read 0 1 = K ∧
    N ≤ inp.baseBound ∧ K ≤ inp.baseBound ∧ M ≤ inp.baseBound at hdb
  rcases hdb with ⟨hread_lt3, _, _, hN_bd, hK_bd, hM_bd⟩
  have h5_Z : 5 ≤ Z := by
    have h81 : 81 ≤ Z := calc 81 = 3 ^ 4 := by norm_num
      _ ≤ Z := Nat.pow_le_pow_left (by omega) 4
    omega
  have h1_Z : 1 ≤ Z := by omega
  have hB_Z : inp.baseBound + 2 ≤ Z :=
    (by omega : inp.baseBound + 2 ≤ inp.baseBound + 3).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hslot_lt : slot + 1 ≤ D₀.numVerts * (Fintype.card Sym + 1) := by
    calc slot + 1 = u * K + (l + 2) := by dsimp only [slot]; omega
      _ ≤ u * K + K := by dsimp only [K]; omega
      _ = (u + 1) * K := by ring
      _ ≤ D₀.numVerts * K := Nat.mul_le_mul_right K hu
  have hp0_le_p1 : p0 ≤ p1 := hCSR_mono slot (slot + 1) (by omega) hslot_lt
  have hp1_le_M : p1 ≤ M := hCSR_leM (slot + 1) hslot_lt
  have hIn := RAMProg.execFor_inv 11 (dynEnumPrepInnerBody.exec inp) (p1 - p0)
    (fun j t ↦ t.regs 6 = u ∧ t.regs 7 = l ∧ t.regs 9 = p0 ∧ DynEdgeInv D₀ inp (p0 + j) t)
    (fun _ ↦ 14) Z
    (fun j hj t ⟨ht6, ht7, ht9, htE⟩ ↦ by
      rcases htE with ⟨ht0, ht1, ht2, ht3, ht4, ht5, htdll, htk, htp, htnp⟩
      set v := inp.read 2 (p0 + j)
      have hpj_M : p0 + j < M := by omega
      have hv_lt : v < N := by
        dsimp only [v]; rw [hread_lt3 2 (by omega)]; exact hAdj.2.2.2.2.2.2.2.2.2.1 _ hpj_M
      have hv_edge : (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v) ∈ D₀.toDynGraphDB.edges :=
        (dynEnum_slot_edge_iff D₀ q ⟨u, hu⟩ l hl ⟨v, hv_lt⟩).mpr
          ⟨p0 + j, by change p0 ≤ p0 + j; omega, by change p0 + j < p1; omega, rfl⟩
      have hpair_le : Nat.pair u (Nat.pair l v) ≤ Z :=
        (nat_pair_triple_le u l v inp.baseBound (by omega) (by omega) (by omega)).trans
          (Nat.pow_le_pow_left (by omega) 4)
      have hfresh : ∀ (u' l' v'),
          (∃ (_ : u' < N) (_ : l' < Fintype.card Sym) (p' : ℕ),
            p' < p0 + j ∧ inp.read 1 (u' * K + (l' + 1)) ≤ p' ∧
            p' < inp.read 1 (u' * K + (l' + 1) + 1) ∧ inp.read 2 p' = v') →
          Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
        rintro u' l' v' ⟨hu', hl', p', hp'lt, hp'a, hp'b, hp'v⟩ hpeq
        rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hpeq
        rcases hpeq with ⟨rfl, rfl, rfl⟩
        have hp_eq := dynEnum_slot_nodup D₀ q ⟨u', hu'⟩ l' hl' p' (p0 + j)
          hp'a hp'b (by change p0 ≤ p0 + j; omega) (by change p0 + j < p1; omega) hp'v
        omega
      have hfresh_k : ∀ k < p0 + j,
          Nat.pair (t.mem 2 k) (Nat.pair (t.mem 3 k - 1) (t.mem 4 k)) ≠
            Nat.pair u (Nat.pair l v) := by
        intro k hk hpeq
        obtain ⟨lk, hlk, htk3, hke, htk5⟩ := htk k hk
        rw [htk3, Nat.add_sub_cancel] at hpeq
        rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hpeq
        rcases hpeq with ⟨he1, he2, he3⟩; subst he2
        have hzero := htnp u lk v (fun hu' hl' p' hp'lt hp'a hp'b hp'v ↦ by
          have hp_eq := dynEnum_slot_nodup D₀ q ⟨u, hu'⟩ lk hl' p' (p0 + j)
            hp'a hp'b (by change p0 ≤ p0 + j; omega) (by change p0 + j < p1; omega) hp'v
          omega)
        rw [he1, he3] at htk5; omega
      dsimp [dynEnumPrepInnerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 13),
        RAMState.setMem_regs, ht6, ht7, ht9, ht4]
      have hv_eq : inp.read 2 (p0 + j) = v := rfl
      rw [hv_eq]
      refine ⟨⟨by simp [ht6], by simp [ht7], by simp [ht9],
        ⟨by simp [ht0], by simp [ht1], by simp [ht2], by simp [ht3], by simp; omega,
         by simp [ht5], fun x hx ↦ by simp [RAMState.setMem_eq, htdll x hx], ?_, ?_, ?_⟩⟩,
        by omega, ?_⟩
      · intro k hk
        by_cases hkj : k = p0 + j
        · subst hkj
          refine ⟨l, hl, by simp [RAMState.setMem_eq], ?_, by simp [RAMState.setMem_eq]⟩
          simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (2 : ℕ) ≠ 5 by decide,
            show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 3 by decide,
            show (4 : ℕ) ≠ 5 by decide, false_and, ↓reduceIte, and_self]
          exact hv_edge
        · have hk' : k < p0 + j := by omega
          obtain ⟨lk, hlk, h3, he, h5⟩ := htk k hk'
          have hne : Nat.pair (t.mem 2 k) (Nat.pair lk (t.mem 4 k)) ≠
              Nat.pair u (Nat.pair l v) := by simpa [h3] using hfresh_k k hk'
          exact ⟨lk, hlk, by simp [RAMState.setMem_eq, hkj, h3],
            by simp [RAMState.setMem_eq, hkj, he], by simp [RAMState.setMem_eq, hkj, hne, h5]⟩
      · rintro u' l' v' ⟨hu', hl', p', hp'lt, hp'a, hp'b, hp'v⟩
        by_cases hp'eq : p' = p0 + j
        · subst hp'eq
          have hslot_eq : u' * K + (l' + 1) = slot := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hle := hCSR_mono (u' * K + (l' + 1) + 1) slot (by clear * - hlt; omega)
                (Nat.le_of_succ_le hslot_lt)
              change inp.read 1 (u' * K + (l' + 1) + 1) ≤ p0 at hle
              dsimp only [K] at hle; clear * - hp'b hle; omega
            · have hle := hCSR_mono (slot + 1) (u' * K + (l' + 1)) (by clear * - hgt; omega) (by
                change u' * K + (l' + 1) ≤ D₀.numVerts * K
                calc u' * K + (l' + 1) ≤ u' * K + K := by dsimp only [K]; omega
                  _ = (u' + 1) * K := by ring
                  _ ≤ D₀.numVerts * K := Nat.mul_le_mul_right K hu')
              change p1 ≤ inp.read 1 (u' * K + (l' + 1)) at hle
              dsimp only [K] at hle; clear * - hp'a hle hj; omega
          have hu_eq : u' = u := by
            have h1 : (u' * K + (l' + 1)) / K = u' := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
            have h2 : slot / K = u := by
              dsimp only [slot]
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
            rw [← h1, hslot_eq, h2]
          subst hu_eq
          have hl_eq : l' = l := by dsimp only [slot] at hslot_eq; omega
          subst hl_eq; have hv_eq' : v' = v := hp'v.symm; subst hv_eq'
          exact ⟨p0 + j, by omega, by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq],
            by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq]⟩
        · obtain ⟨k, hk, h5, h2, h3, h4⟩ := htp u' l' v'
            ⟨hu', hl', p', by omega, hp'a, hp'b, hp'v⟩
          have hne_pair := hfresh u' l' v' ⟨hu', hl', p', by omega, hp'a, hp'b, hp'v⟩
          have hne_k : k ≠ p0 + j := by omega
          exact ⟨k, by omega, by simp [RAMState.setMem_eq, hne_pair, h5],
            by simp [RAMState.setMem_eq, hne_k, h2], by simp [RAMState.setMem_eq, hne_k, h3],
            by simp [RAMState.setMem_eq, hne_k, h4]⟩
      · intro u' l' v' hnone
        have hne_pair : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
          intro hpeq; rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hpeq
          rcases hpeq with ⟨rfl, rfl, rfl⟩
          exact hnone hu hl (p0 + j) (by omega) (by change p0 ≤ p0 + j; omega)
            (by change p0 + j < p1; omega) rfl
        have h0 := htnp u' l' v' (fun hu' hl' p' hp'lt ↦ hnone hu' hl' p' (by omega))
        simp [RAMState.setMem_eq, hne_pair, h0]
      · have hpair_lv : Nat.pair l v ≤ Z :=
          ((Nat.le_of_lt (Nat.pair_lt_max_add_one_sq l v)).trans
            (Nat.pow_le_pow_left (by omega) 2)).trans
            ((Nat.pow_le_pow_left (by omega : inp.baseBound + 1 ≤ inp.baseBound + 3) 2).trans
              (Nat.pow_le_pow_right (by omega) (by decide)))
        have hpj_Z : p0 + j ≤ Z := by clear * - hpj_M hM_bd hB_Z; omega
        have hj_Z : j ≤ Z := by clear * - hpj_Z; omega
        have hu_Z : u ≤ Z := by clear * - hu hN_bd hB_Z; omega
        have hl1_Z : l + 1 ≤ Z := by clear * - hl hK_bd hB_Z; omega
        have hv_Z : v ≤ Z := by clear * - hv_lt hN_bd hB_Z; omega
        have hpj1_Z : p0 + j + 1 ≤ Z := by clear * - hpj_M hM_bd hB_Z; omega
        clear * - hpj_Z hj_Z hu_Z hl1_Z hv_Z hpj1_Z hpair_le hpair_lv h1_Z h5_Z
        repeat' first | apply max_le | exact hpair_le | exact hpair_lv | exact h1_Z | exact h5_Z |
          exact hpj_Z | exact hj_Z | exact hu_Z | exact hl1_Z | exact hv_Z | exact hpj1_Z | omega)
    sA ⟨hsA.1, hsA.2.1, hsA.2.2.1, by simpa using hsA.2.2.2⟩
  rcases hpIn : RAMProg.execFor 11 (dynEnumPrepInnerBody.exec inp) (p1 - p0) 0 sA with
    ⟨sB, sIn, mIn⟩
  rw [hpIn] at hIn; dsimp only at hIn
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hIn
  dsimp only [inp, K, slot, p0, p1, Z]
  refine ⟨hIn.1.1, by simpa [Nat.add_sub_of_le hp0_le_p1] using hIn.1.2.2.2,
    by have := hIn.2.1; exact this.trans_eq (by ring), hIn.2.2⟩

private theorem dynEnumPrep_outer_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) (st2 : RAMState)
    (h2r0 : st2.regs 0 = Fintype.card Sym + 1)
    (h2r1 : st2.regs 1 = if D₀.numVerts = 0 then 0 else 1)
    (h2r2 : st2.regs 2 = if D₀.numVerts = 0 then 0 else D₀.numVerts)
    (h2r3 : st2.regs 3 = D₀.numVerts) (h2r4 : st2.regs 4 = 0)
    (h2r5 : st2.regs 5 = D₀.numVerts)
    (h2dll : ∀ u < D₀.numVerts, st2.mem 0 u = u ∧
      st2.mem 1 u = if u + 1 < D₀.numVerts then u + 2 else 0)
    (h2oth : ∀ b, b ≠ 0 → b ≠ 1 → ∀ a, st2.mem b a = 0) :
    DynEdgeInv D₀ (encodeDBQuery (D₀, q)) D₀.toGraphDB.edges.card
      (RAMProg.execFor 6 (dynEnumPrepOuterBody.exec (encodeDBQuery (D₀, q)))
        D₀.numVerts 0 st2).1 ∧
    (RAMProg.execFor 6 (dynEnumPrepOuterBody.exec (encodeDBQuery (D₀, q)))
        D₀.numVerts 0 st2).2.1 ≤
      D₀.numVerts + D₀.numVerts * (2 + Fintype.card Sym + Fintype.card Sym * 10) +
        15 * D₀.toGraphDB.edges.card ∧
    (RAMProg.execFor 6 (dynEnumPrepOuterBody.exec (encodeDBQuery (D₀, q)))
        D₀.numVerts 0 st2).2.2 ≤
      max D₀.numVerts (((encodeDBQuery (D₀, q)).baseBound + 3) ^ 4) := by
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  set inp := encodeDBQuery (D₀, q)
  set N := D₀.numVerts; set K := Fintype.card Sym + 1; set M := D₀.toGraphDB.edges.card
  set Z := (inp.baseBound + 3) ^ 4
  have hdb := dynEnum_db_bounds D₀ q
  change (∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D₀.toAdjSigmaGraph).read b i) ∧
    inp.read 0 0 = N ∧ inp.read 0 1 = K ∧
    N ≤ inp.baseBound ∧ K ≤ inp.baseBound ∧ M ≤ inp.baseBound at hdb
  rcases hdb with ⟨hread_lt3, _, _, hN_bd, hK_bd, hM_bd⟩
  have hNK1_bd : N * K + 1 ≤ inp.baseBound := by
    have hbl1 : inp.bankLen 1 = N * K + 1 := by
      have : inp.bankLen 1 = (encodeAdjGraph D₀.toAdjSigmaGraph).bankLen 1 := by
        simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
      rw [this]; exact hAdj.2.1
    rw [← hbl1]; exact inp.bankLen_le_baseBound 1
  have h1_Z : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hB_Z : inp.baseBound + 2 ≤ Z :=
    (by omega : inp.baseBound + 2 ≤ inp.baseBound + 3).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hN1_Z : N + 2 ≤ Z := by omega
  have hK1_Z : K + 1 ≤ Z := by omega
  have hNK_Z : N * K + 1 ≤ Z := by omega
  have hCSR_mono : ∀ a b, a ≤ b → b ≤ N * K → inp.read 1 a ≤ inp.read 1 b := by
    intro a b hab hb
    have : ∀ d, a + d ≤ N * K → inp.read 1 a ≤ inp.read 1 (a + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd; refine (ih (by omega)).trans ?_
        rw [hread_lt3 1 (by omega), hread_lt3 1 (by omega)]
        exact hAdj.2.2.2.2.2.2.2.2.1 (a + d) (by dsimp only [N, K] at hd; omega)
    simpa [Nat.add_sub_of_le hab] using this (b - a) (by omega)
  have hCSR_end : inp.read 1 (N * K) = M := by
    rw [hread_lt3 1 (by omega)]; exact hAdj.2.2.2.2.2.2.2.1
  have hCSR_leM : ∀ idx ≤ N * K, inp.read 1 idx ≤ M := fun idx hidx ↦
    (hCSR_mono idx (N * K) hidx le_rfl).trans hCSR_end.le
  have hEps0 : ∀ (u : Fin N), inp.read 1 (u.val * K + 1) = inp.read 1 (u.val * K) := by
    intro u
    have hdiff := hAdj.2.2.2.2.2.2.2.2.2.2.1 u ⟨0, by omega⟩
    have hmono := hAdj.2.2.2.2.2.2.2.2.1 (u.val * K) (by
      calc u.val * K < (u.val + 1) * K := by dsimp only [K]; nlinarith
        _ ≤ D₀.numVerts * K := Nat.mul_le_mul_right K u.isLt)
    have hnil : D₀.adj u none = [] := D₀.adj_none_empty u
    have hcode : optionCode.symm (⟨0, by omega⟩ : Fin K) = (none : Option Sym) := by
      simp [optionCode_eq, K]
    rw [hcode, hnil] at hdiff; rw [hread_lt3 1 (by omega), hread_lt3 1 (by omega)]
    simp only [Nat.add_zero, List.length_nil] at hdiff
    dsimp only [N, K] at hdiff hmono ⊢; omega
  have hOuter := RAMProg.execFor_inv 6 (dynEnumPrepOuterBody.exec inp) N
    (fun uIdx s ↦ DynEdgeInv D₀ inp (inp.read 1 (uIdx * K)) s)
    (fun uIdx ↦ 2 + (K - 1) + (K - 1) * 10 +
      15 * (inp.read 1 ((uIdx + 1) * K) - inp.read 1 (uIdx * K))) Z
    (fun u hu s hEu ↦ by
      have hMid := RAMProg.execFor_inv 7 (dynEnumPrepMidBody.exec inp) (K - 1)
        (fun lIdx s' ↦ s'.regs 6 = u ∧ DynEdgeInv D₀ inp (inp.read 1 (u * K + (lIdx + 1))) s')
        (fun lIdx ↦
          10 + 15 * (inp.read 1 (u * K + (lIdx + 1) + 1) - inp.read 1 (u * K + (lIdx + 1)))) Z
        (fun l hl s' ⟨h6u, hEl⟩ ↦ by
          set slot := u * K + (l + 1)
          set p0 := inp.read 1 slot; set p1 := inp.read 1 (slot + 1)
          have hslot_lt : slot < N * K := by
            calc slot < u * K + K := by omega
              _ = (u + 1) * K := by ring
              _ ≤ N * K := Nat.mul_le_mul_right K hu
          have hp0_le_p1 : p0 ≤ p1 := hCSR_mono slot (slot + 1) (by omega) (by omega)
          have hp1_le_M : p1 ≤ M := hCSR_leM (slot + 1) (by omega)
          have hp0_Z : p0 ≤ Z := (hp0_le_p1.trans hp1_le_M).trans (by omega)
          have hp1_Z : p1 ≤ Z := hp1_le_M.trans (by omega)
          have hp10_Z : p1 - p0 ≤ Z := (Nat.sub_le _ _).trans hp1_Z
          set sA := (((s'.setReg 7 l).setReg 8 slot).setReg 9 p0).setReg 10 p1
          have hIn := dynEnumPrep_inner_spec D₀ q hCSR_mono hCSR_leM u l hu hl sA
            ⟨by simp [sA, h6u], by simp [sA], by simp [sA, p0, slot, inp, K], by
              rcases hEl with ⟨h0, h1, h2, h3, h4, h5, hdll, hk, hp, hnp⟩
              exact ⟨by simp [sA, h0], by simp [sA, h1], by simp [sA, h2], by simp [sA, h3],
                by simp [sA, h4, p0, slot, inp, K], by simp [sA, h5], hdll, hk, hp, hnp⟩⟩
          rcases hpIn : RAMProg.execFor 11 (dynEnumPrepInnerBody.exec inp) (p1 - p0) 0 sA with
            ⟨sB, sIn, mIn⟩
          have hIn_6 : sB.regs 6 = u := by rw [hpIn] at hIn; exact hIn.1
          have hIn_inv : DynEdgeInv D₀ inp p1 sB := by rw [hpIn] at hIn; exact hIn.2.1
          have hsIn : sIn ≤ (p1 - p0) * 15 := by rw [hpIn] at hIn; exact hIn.2.2.1
          have hmIn_raw : mIn ≤ max 0 (max (p1 - p0) Z) := by rw [hpIn] at hIn; exact hIn.2.2.2
          dsimp [dynEnumPrepMidBody, RAMProg.exec_ite,
            RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10), h6u, hEl.1]
          have hsA : ((((s'.setReg 7 l).setReg 8 (u * K + (l + 1))).setReg 9
              (inp.read 1 (u * K + (l + 1)))).setReg 10
              (inp.read 1 (u * K + (l + 1) + 1))) = sA := rfl
          rw [hsA, hpIn]; dsimp only
          have hstep : 4 + (1 + (2 + (2 + sIn))) ≤ 10 + 15 * (p1 - p0) := by
            clear * - hsIn; omega
          refine ⟨⟨hIn_6, hIn_inv⟩, hstep, ?_⟩
          have hmIn : mIn ≤ Z := hmIn_raw.trans (max_le (Nat.zero_le _) (max_le hp10_Z le_rfl))
          have hslot1_Z : u * (Fintype.card Sym + 1) + (l + 1) + 1 ≤ Z := by
            have hlt : slot + 1 ≤ Z := hslot_lt.trans_le (by clear * - hNK_Z; omega)
            exact hlt
          clear * - hmIn hp10_Z hp0_Z hp1_Z h1_Z hN1_Z hK1_Z hslot1_Z hu hl
          repeat' first | apply max_le | exact hmIn | exact hp10_Z | exact hp0_Z |
            exact hp1_Z | exact h1_Z | omega)
        (s.setReg 6 u)
        ⟨by simp, by
          rcases hEu with ⟨h0, h1, h2, h3, h4, h5, hdll, hk, hp, hnp⟩
          have heps := hEps0 ⟨u, hu⟩
          refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4, heps],
            by simp [h5], hdll, by simpa [heps] using hk, by simpa [heps] using hp,
            by simpa [heps] using hnp⟩⟩
      rcases hpMid : RAMProg.execFor 7 (dynEnumPrepMidBody.exec inp) (K - 1) 0 (s.setReg 6 u) with
        ⟨sM, sMid, mMid⟩
      rw [hpMid] at hMid; dsimp only at hMid
      have htel : ∑ l ∈ Finset.range (K - 1),
          (inp.read 1 (u * K + (l + 1) + 1) - inp.read 1 (u * K + (l + 1))) =
          inp.read 1 ((u + 1) * K) - inp.read 1 (u * K) := by
        have hstep_sum : ∀ m ≤ K - 1,
            ∑ l ∈ Finset.range m,
              (inp.read 1 (u * K + (l + 1) + 1) - inp.read 1 (u * K + (l + 1))) =
            inp.read 1 (u * K + (m + 1)) - inp.read 1 (u * K + 1) := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm; rw [Finset.sum_range_succ, ihm (by omega)]
            have ha := hCSR_mono (u * K + 1) (u * K + (m + 1)) (by omega) (by
              calc u * K + (m + 1) ≤ u * K + K := by omega
                _ = (u + 1) * K := by ring
                _ ≤ N * K := Nat.mul_le_mul_right K hu)
            have hb := hCSR_mono (u * K + (m + 1)) (u * K + (m + 1) + 1) (by omega) (by
              calc u * K + (m + 1) + 1 ≤ u * K + K := by omega
                _ = (u + 1) * K := by ring
                _ ≤ N * K := Nat.mul_le_mul_right K hu)
            have heq_idx : u * K + (m + 1 + 1) = u * K + (m + 1) + 1 := by omega
            rw [heq_idx]; omega
        have h1 := hstep_sum (K - 1) le_rfl
        have hK1 : u * K + (K - 1 + 1) = (u + 1) * K := by
          have : K - 1 + 1 = K := by omega
          rw [this]; ring
        rw [hK1, hEps0 ⟨u, hu⟩] at h1; exact h1
      have hsMid_le : sMid ≤ (K - 1) + (K - 1) * 10 +
          15 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) := by
        have hsum_eq : ∑ x ∈ Finset.range (K - 1),
            (10 + 15 * (inp.read 1 (u * K + (x + 1) + 1) - inp.read 1 (u * K + (x + 1)))) =
            (K - 1) * 10 + 15 * ∑ x ∈ Finset.range (K - 1),
              (inp.read 1 (u * K + (x + 1) + 1) - inp.read 1 (u * K + (x + 1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.mul_sum]
        rw [hsum_eq, htel] at hMid; omega
      dsimp [dynEnumPrepOuterBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6), hEu.1]
      rw [hpMid]; dsimp only
      have hK_eq : u * K + (K - 1 + 1) = (u + 1) * K := by
        have : K - 1 + 1 = K := by omega
        rw [this]; ring
      refine ⟨by simpa [hK_eq] using hMid.1.2, by omega, ?_⟩
      have hmMid : mMid ≤ Z := hMid.2.2.trans (max_le (by omega) le_rfl)
      clear * - hmMid h1_Z hK1_Z; repeat' first | apply max_le | exact hmMid | exact h1_Z | omega)
    st2
    ⟨h2r0, h2r1, h2r2, h2r3,
     by rw [h2r4, Nat.zero_mul, hread_lt3 1 (by omega)]; exact hAdj.2.2.2.2.2.2.1.symm,
     h2r5, h2dll,
     fun k hk ↦ by rw [Nat.zero_mul, hread_lt3 1 (by omega), hAdj.2.2.2.2.2.2.1] at hk; omega,
     fun u l v ⟨_, _, p, hp, _⟩ ↦ by
       rw [Nat.zero_mul, hread_lt3 1 (by omega), hAdj.2.2.2.2.2.2.1] at hp; omega,
     fun u l v _ ↦ h2oth 5 (by decide) (by decide) _⟩
  rcases hpOut : RAMProg.execFor 6 (dynEnumPrepOuterBody.exec inp) N 0 st2 with ⟨st3, s3, m3⟩
  rw [hpOut] at hOuter; dsimp only at hOuter
  have htel_out : ∑ u ∈ Finset.range N,
      (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) = M := by
    have hstep : ∀ m ≤ N,
        ∑ u ∈ Finset.range m, (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) =
        inp.read 1 (m * K) - inp.read 1 0 := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm; rw [Finset.sum_range_succ, ihm (by omega)]
        have ha := hCSR_mono 0 (m * K) (Nat.zero_le _) (Nat.mul_le_mul_right K (by omega))
        have hb := hCSR_mono (m * K) ((m + 1) * K) (by nlinarith) (Nat.mul_le_mul_right K hm)
        omega
    have h1 := hstep N le_rfl
    have h0 : inp.read 1 0 = 0 := by rw [hread_lt3 1 (by omega)]; exact hAdj.2.2.2.2.2.2.1
    rw [hCSR_end, h0, Nat.sub_zero] at h1; exact h1
  have hs3_le : s3 ≤ N + N * (2 + (K - 1) + (K - 1) * 10) + 15 * M := by
    have hsum : ∑ u ∈ Finset.range N,
        (2 + (K - 1) + (K - 1) * 10 + 15 * (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K))) =
        N * (2 + (K - 1) + (K - 1) * 10) +
          15 * ∑ u ∈ Finset.range N, (inp.read 1 ((u + 1) * K) - inp.read 1 (u * K)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum]
    rw [hsum, htel_out] at hOuter; omega
  exact ⟨hCSR_end ▸ hOuter.1, by simpa [K] using hs3_le, hOuter.2.2⟩

/-- Exact specification of `dynEnumPrep`: establishes `DynStateInv D₀.toDynGraphDB` in
`O(|D₀|)` steps with word bound `≤ (inp.baseBound + 3)^4`. -/
theorem dynEnumPrep_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (q : RE Sym) :
    let inp := encodeDBQuery (D₀, q)
    let (st', steps, maxW) := dynEnumPrep.exec inp .init
    DynStateInv D₀.toDynGraphDB st' ∧
    steps ≤ 20 * (D₀.numVerts * (Fintype.card Sym + 1)) + 16 * D₀.toGraphDB.edges.card + 30 ∧
    maxW ≤ (inp.baseBound + 3) ^ 4 := by
  set inp := encodeDBQuery (D₀, q)
  set N := D₀.numVerts; set K := Fintype.card Sym + 1; set M := D₀.toGraphDB.edges.card
  have hAdj := encodeAdjGraph_spec D₀.toAdjSigmaGraph
  have hdb := dynEnum_db_bounds D₀ q
  change (∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D₀.toAdjSigmaGraph).read b i) ∧
    inp.read 0 0 = N ∧ inp.read 0 1 = K ∧
    N ≤ inp.baseBound ∧ K ≤ inp.baseBound ∧ M ≤ inp.baseBound at hdb
  rcases hdb with ⟨hread_lt3, hr00, hr01, hN_bd, hK_bd, _⟩
  set Z := (inp.baseBound + 3) ^ 4
  have h1_Z : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hB_Z : inp.baseBound + 2 ≤ Z :=
    (by omega : inp.baseBound + 2 ≤ inp.baseBound + 3).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hN1_Z : N + 2 ≤ Z := by omega
  have hK1_Z : K + 1 ≤ Z := by omega
  set st1 : RAMState :=
    (((((RAMState.init.setReg 5 N).setReg 0 K).setReg 3 N).setReg 4 0).setReg 1
      (if N = 0 then 0 else 1)).setReg 2 (if N = 0 then 0 else N)
  let dllBody : RAMProg := RAMProg.seqList
    [ .store (.lit 0) (.reg 6) (.reg 6)
    , .ite (.binOp .lt (.binOp .add (.reg 6) (.lit 1)) (.reg 5))
        (.store (.lit 1) (.reg 6) (.binOp .add (.reg 6) (.lit 2)))
        (.store (.lit 1) (.reg 6) (.lit 0)) ]
  let DllInv : ℕ → RAMState → Prop := fun k s ↦
    s.regs 0 = K ∧ s.regs 1 = (if N = 0 then 0 else 1) ∧ s.regs 2 = (if N = 0 then 0 else N) ∧
    s.regs 3 = N ∧ s.regs 4 = 0 ∧ s.regs 5 = N ∧
    (∀ u < k, s.mem 0 u = u ∧ s.mem 1 u = if u + 1 < N then u + 2 else 0) ∧
    (∀ b, b ≠ 0 → b ≠ 1 → ∀ a, s.mem b a = 0)
  have hDll := RAMProg.execFor_inv 6 (dllBody.exec inp) N DllInv (fun _ ↦ 7) Z
    (fun i hi s ⟨hr0, hr1, hr2, hr3, hr4, hr5, hdll, hoth⟩ ↦ by
      dsimp [dllBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
        hr5]
      by_cases hlt : i + 1 < N <;>
        [simp only [hlt, ↓reduceIte, one_ne_zero, not_false_eq_true];
         simp only [hlt, ↓reduceIte, not_true_eq_false]] <;>
        refine ⟨⟨by simp [hr0], by simp [hr1], by simp [hr2], by simp [hr3], by simp [hr4],
          by simp [hr5], fun u hu ↦ ?_, fun b hb0 hb1 a ↦ ?_⟩, by omega,
          by clear * - hi hN1_Z h1_Z; repeat' first | apply max_le | exact h1_Z | omega⟩ <;>
        [by_cases hui : u = i; simp [RAMState.setMem_eq, hb0, hb1, hoth b hb0 hb1 a];
         by_cases hui : u = i; simp [RAMState.setMem_eq, hb0, hb1, hoth b hb0 hb1 a]] <;>
        first
        | (subst hui; simp [RAMState.setMem_eq, hlt])
        | (have hprev := hdll u (by omega); simp [RAMState.setMem_eq, hui, hprev.1, hprev.2]))
    st1 ⟨by simp [st1], by simp [st1], by simp [st1], by simp [st1], by simp [st1], by simp [st1],
      fun u hu ↦ by omega, fun b _ _ a ↦ by simp [st1, RAMState.init_eq]⟩
  rcases hpDll : RAMProg.execFor 6 (dllBody.exec inp) N 0 st1 with ⟨st2, s2, m2⟩
  rw [hpDll] at hDll; dsimp only at hDll
  rcases hDll with ⟨⟨h2r0, h2r1, h2r2, h2r3, h2r4, h2r5, h2dll, h2oth⟩, hs2, hm2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2
  have hOuter := dynEnumPrep_outer_spec D₀ q st2 h2r0 h2r1 h2r2 h2r3 h2r4 h2r5 h2dll h2oth
  rcases hpOut : RAMProg.execFor 6 (dynEnumPrepOuterBody.exec inp) N 0 st2 with ⟨st3, s3, m3⟩
  change _ ∧ _ ∧ _ at hOuter; rw [hpOut] at hOuter; dsimp only at hOuter
  rcases hOuter with ⟨⟨h3r0, h3r1, h3r2, h3r3, h3r4, _, h3dll, h3k, h3p, h3np⟩, hs3_le, hm3⟩
  have hrun : dynEnumPrep.exec inp .init =
      (st3, 7 + (1 + s2) + (1 + s3),
        max (max 0 N) (max (max 1 K) (max N (max 0 (max (max N (if N = 0 then 0 else max 1 N))
          (max (max N m2) (max N m3))))))) := by
    change (RAMProg.seq (.readIn 5 0 (.lit 0)) (RAMProg.seq (.readIn 0 0 (.lit 1))
      (RAMProg.seq (.assign 3 (.reg 5)) (RAMProg.seq (.assign 4 (.lit 0))
        (RAMProg.seq (.ite (.reg 5)
            (RAMProg.seq (.assign 1 (.lit 1)) (.assign 2 (.reg 5)))
            (RAMProg.seq (.assign 1 (.lit 0)) (.assign 2 (.lit 0))))
          (RAMProg.seq (.forRange 6 (.reg 5) dllBody)
            (.forRange 6 (.reg 5) dynEnumPrepOuterBody))))))).exec inp .init = _
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hr00, hr01]
    simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 0),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 1),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 3),
      RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 4)]
    by_cases hN0 : N = 0
    · simp only [hN0, ↓reduceIte, not_true_eq_false]
      have hst1_eq : ((((((RAMState.init.setReg 5 0).setReg 0 K).setReg 3 0).setReg 4 0).setReg 1
          0).setReg 2 0) = st1 := by simp [st1, hN0]
      rw [hst1_eq]; have hr5 : st1.regs 5 = 0 := by simp [st1, hN0]
      rw [hN0] at hpDll hpOut; rw [hr5, hpDll]; dsimp only; rw [h2r5, hN0, hpOut]; dsimp only
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_); simp [max_assoc]
    · simp only [hN0, not_false_eq_true, ↓reduceIte]
      have hst1_eq : ((((((RAMState.init.setReg 5 N).setReg 0 K).setReg 3 N).setReg 4 0).setReg 1
          1).setReg 2 N) = st1 := by simp [st1, hN0]
      rw [hst1_eq]; have hr5 : st1.regs 5 = N := by simp [st1]
      rw [hr5, hpDll]; dsimp only; rw [h2r5, hpOut]; dsimp only
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_); simp [max_assoc]
  dsimp only; rw [hrun]; dsimp only
  have hEcard : D₀.toDynGraphDB.edges.card = M := D₀.toDynGraphDB_edges_card
  have hCSR_end : inp.read 1 (N * K) = M := by
    rw [hread_lt3 1 (by omega)]; exact hAdj.2.2.2.2.2.2.2.1
  have hCSR_leM : ∀ idx ≤ N * K, inp.read 1 idx ≤ M := by
    intro idx hidx
    have hstep : ∀ d, idx + d ≤ N * K → inp.read 1 idx ≤ inp.read 1 (idx + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd; refine (ih (by omega)).trans ?_
        rw [hread_lt3 1 (by omega), hread_lt3 1 (by omega)]
        exact hAdj.2.2.2.2.2.2.2.2.1 (idx + d) (by dsimp only [N, K] at hd; omega)
    exact (hstep (N * K - idx) (by omega)).trans (by rw [Nat.add_sub_of_le hidx, hCSR_end])
  refine ⟨⟨h3r0, by simp [AdjGraphDB.toDynGraphDB, h3r3], by rw [h3r4, hEcard], ?_, ?_, ?_, ?_,
    ?_⟩, ?_, ?_⟩
  · by_cases hN0 : N = 0
    · simp [AdjGraphDB.toDynGraphDB, N, hN0, h3r1, h3r2]
    · have hne : D₀.toDynGraphDB.vList ≠ [] := by simp [AdjGraphDB.toDynGraphDB, N, hN0]
      simp only [hne, ↓reduceDIte, h3r1, h3r2]
      rw [show D₀.toDynGraphDB.vList.head hne = 0 by
            simp [AdjGraphDB.toDynGraphDB, List.head_range],
        show D₀.toDynGraphDB.vList.getLast hne = N - 1 by
          simp [AdjGraphDB.toDynGraphDB, List.getLast_range, N]]
      dsimp only [N] at hN0 ⊢; split_ifs; omega
  · intro i hi
    have hiN : i < N := by simpa [AdjGraphDB.toDynGraphDB, N] using hi
    have hget : D₀.toDynGraphDB.vList[i]'hi = i := by simp [AdjGraphDB.toDynGraphDB]
    rw [hget]; obtain ⟨h0, h1⟩ := h3dll i hiN
    refine ⟨?_, ?_⟩
    · rw [h0]; by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceDIte]
        rw [show D₀.toDynGraphDB.vList[i - 1]'(by omega) = i - 1 by
          simp [AdjGraphDB.toDynGraphDB]]; omega
    · rw [h1]; by_cases hlast : i + 1 < D₀.toDynGraphDB.vList.length
      · have hlastN : i + 1 < D₀.numVerts := by simpa [AdjGraphDB.toDynGraphDB] using hlast
        simp only [hlast, ↓reduceDIte, hlastN, ↓reduceIte]
        rw [show D₀.toDynGraphDB.vList[i + 1]'hlast = i + 1 by simp [AdjGraphDB.toDynGraphDB]]
      · have hlastN : ¬ i + 1 < D₀.numVerts := by simpa [AdjGraphDB.toDynGraphDB] using hlast
        simp only [hlast, ↓reduceDIte, hlastN, ↓reduceIte]
  · intro k hk; exact h3k k (by omega)
  · rintro u l v ⟨hl, hedge⟩
    have ⟨hu, hv⟩ := D₀.toDynGraphDB.edges_wf _ hedge
    have huN : u < N := by simpa [AdjGraphDB.toDynGraphDB, N] using hu
    have hvN : v < N := by simpa [AdjGraphDB.toDynGraphDB, N] using hv
    obtain ⟨p, hpa, hpb, hpv⟩ := (dynEnum_slot_edge_iff D₀ q ⟨u, huN⟩ l hl ⟨v, hvN⟩).mp hedge
    have hpM : p < M := lt_of_lt_of_le hpb (hCSR_leM _ (by
      calc u * K + (l + 1) + 1 ≤ u * K + K := by omega
        _ = (u + 1) * K := by ring
        _ ≤ N * K := Nat.mul_le_mul_right K huN))
    obtain ⟨k, _, hrest⟩ := h3p u l v ⟨huN, hl, p, hpM, hpa, hpb, hpv⟩
    exact ⟨k, by omega, hrest⟩
  · intro u l v hnone; apply h3np u l v; intro hu hl p _ hpa hpb hpv
    have hpM : p < M := lt_of_lt_of_le hpb (hCSR_leM _ (by
      calc u * K + (l + 1) + 1 ≤ u * K + K := by omega
        _ = (u + 1) * K := by ring
        _ ≤ N * K := Nat.mul_le_mul_right K hu))
    have hvN : v < N := by rw [← hpv, hread_lt3 2 (by omega)]; exact hAdj.2.2.2.2.2.2.2.2.2.1 p hpM
    exact hnone hl ((dynEnum_slot_edge_iff D₀ q ⟨u, hu⟩ l hl ⟨v, hvN⟩).mpr ⟨p, hpa, hpb, hpv⟩)
  · have hNK_ge : N ≤ N * K := Nat.le_mul_of_pos_right N (by omega)
    have hK_mul : N * (2 + Fintype.card Sym + Fintype.card Sym * 10) ≤ 11 * (N * K) := by
      have : 2 + Fintype.card Sym + Fintype.card Sym * 10 ≤ 11 * K := by omega
      calc N * (2 + Fintype.card Sym + Fintype.card Sym * 10) ≤ N * (11 * K) :=
          Nat.mul_le_mul_left N this
        _ = 11 * (N * K) := by ring
    dsimp only [N, K] at hNK_ge hK_mul hs2 hs3_le ⊢; clear * - hNK_ge hK_mul hs2 hs3_le; omega
  · have hm2_Z : m2 ≤ Z := hm2.trans (max_le (by omega) le_rfl)
    have hm3_Z : m3 ≤ Z := hm3.trans (max_le (by omega) le_rfl)
    have hite_Z : (if N = 0 then 0 else max 1 N) ≤ Z := by
      split_ifs <;> [exact Nat.zero_le _; exact max_le h1_Z (by omega)]
    clear * - hm2_Z hm3_Z hite_Z h1_Z hN1_Z hK1_Z
    repeat' first | apply max_le | exact hm2_Z | exact hm3_Z | exact hite_Z | exact h1_Z | omega
end
end Papers.arxiv_2101_01945
