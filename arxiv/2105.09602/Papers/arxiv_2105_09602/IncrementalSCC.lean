module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Incremental Strongly Connected Components with Sink-SCC Resets

This module formalizes the incremental strongly connected component (SCC) and topological-order
maintenance engine used in the $O(mn)$ running-time analysis of Algorithm 2 (Theorem 17 of
Hu and Garg, `arXiv:2105.09602`, following Marchetti-Spaccamela et al. 1996, Pearce–Kelly 2003,
and Kunysz 2016).

## Main definitions

* `IncSCCState`: directed graph `edges : Finset (V × V)`, SCC topological rank `ord : V → ℕ`,
  and cumulative work counter `work : ℕ`.
* `IncSCCState.Inv`: invariant asserting that `ord` is a strict topological ordering of the
  exact SCC condensation DAG with values in `{0, …, |V| - 1}`.
* `IncSCCState.addEdge`: incremental edge insertion inspecting only outgoing edges of vertices
  strictly below `ord u` reachable from `v`, merging any newly formed SCC and updating `ord`.
* `IncSCCState.resetSinkSCC`: sink-SCC reset removing all internal edges of a sink SCC `S` and
  selected incoming edges into `S`, while keeping every vertex outside `S` unchanged in SCC
  and ancestor structure.

## Main results

* `IncSCCState.inv_empty`, `IncSCCState.inv_addEdge`, `IncSCCState.inv_resetSinkSCC`: full
  invariant preservation for empty initialization, edge insertion, and sink-SCC resets.
* `IncSCCState.addEdge_potential_bound` and `IncSCCState.resetSinkSCC_potential_bound`:
  amortized work bounds via the ancestor potential
  `Φ(G) = ∑ e ∈ E(G), (|V| - |Anc_G(e.1)|)`, yielding $O(|V|)$ amortized work per inserted edge
  and $O(|V| + |\text{deleted}|)$ work per sink-SCC reset.
-/

public section

namespace Papers.arxiv_2105_09602

section GraphDefs

variable {V : Type*}

/-- Directed adjacency relation of an edge finset `E`. -/
@[expose] def DiEdge (E : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ E

/-- Directed reachability in `(V, E)`. -/
@[expose] def DiReach (E : Finset (V × V)) (u v : V) : Prop :=
  Relation.ReflTransGen (DiEdge E) u v

/-- Strong connectivity (mutual reachability) in `(V, E)`. -/
@[expose] def DiSCC (E : Finset (V × V)) (u v : V) : Prop :=
  DiReach E u v ∧ DiReach E v u

/-- A subset `S ⊆ V` is a sink set in `(V, E)` if no directed edge leaves `S`. -/
@[expose] def IsSinkSet (E : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v, (u, v) ∈ E → v ∈ S

/-- Reachability is reflexive. -/
theorem diReach_refl (E : Finset (V × V)) (u : V) : DiReach E u u :=
  Relation.ReflTransGen.refl

/-- Reachability is transitive. -/
theorem diReach_trans {E : Finset (V × V)} {u v w : V}
    (h₁ : DiReach E u v) (h₂ : DiReach E v w) : DiReach E u w :=
  h₁.trans h₂

/-- A single edge gives reachability. -/
theorem diReach_single {E : Finset (V × V)} {u v : V} (h : (u, v) ∈ E) : DiReach E u v :=
  Relation.ReflTransGen.single h

/-- Reachability is monotone in the edge set. -/
theorem diReach_mono {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) {u v : V}
    (h : DiReach E₁ u v) : DiReach E₂ u v := by
  induction h with
  | refl => exact diReach_refl E₂ _
  | tail _ he ih => exact ih.tail (hsub he)

/-- Strong connectivity is reflexive. -/
theorem diSCC_refl (E : Finset (V × V)) (u : V) : DiSCC E u u :=
  ⟨diReach_refl E u, diReach_refl E u⟩

/-- Strong connectivity is symmetric. -/
theorem diSCC_symm {E : Finset (V × V)} {u v : V} (h : DiSCC E u v) : DiSCC E v u :=
  ⟨h.2, h.1⟩

/-- Strong connectivity is transitive. -/
theorem diSCC_trans {E : Finset (V × V)} {u v w : V}
    (h₁ : DiSCC E u v) (h₂ : DiSCC E v w) : DiSCC E u w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Strong connectivity is monotone in the edge set. -/
theorem diSCC_mono {E₁ E₂ : Finset (V × V)} (hsub : E₁ ⊆ E₂) {u v : V}
    (h : DiSCC E₁ u v) : DiSCC E₂ u v :=
  ⟨diReach_mono hsub h.1, diReach_mono hsub h.2⟩

/-- Any directed path starting inside a sink set stays inside that sink set. -/
theorem mem_sinkSet_of_diReach {E : Finset (V × V)} {S : Finset V} (hS : IsSinkSet E S)
    {u v : V} (hu : u ∈ S) (hreach : DiReach E u v) : v ∈ S := by
  induction hreach with
  | refl => exact hu
  | tail _ he ih => exact hS _ ih _ he

/-- Any directed path ending outside a sink set avoids the sink set entirely, so it survives
when only edges incident to `S` (internal to `S` or entering `S`) are removed. -/
theorem diReach_of_keep_outside_sink {E E' : Finset (V × V)} {S : Finset V}
    (hS : IsSinkSet E S) (hkeep : ∀ a b, (a, b) ∈ E → a ∉ S → b ∉ S → (a, b) ∈ E')
    {u v : V} (hv : v ∉ S) (hreach : DiReach E u v) : DiReach E' u v := by
  induction hreach with
  | refl => exact diReach_refl E' _
  | @tail b c hab hbc ih =>
    have hb : b ∉ S := fun hbS => hv (hS b hbS c hbc)
    exact (ih hb).tail (hkeep b c hbc hb hv)

/-- Helper: in `insert (u, v) E`, any path either avoids `(u, v)` or decomposes as `a →* u`
followed by `v →* b` in `E`. -/
private theorem diReach_insert_iff {E : Finset (V × V)} {u v a b : V} :
    DiReach (by
        classical
        exact insert (u, v) E) a b ↔
      DiReach E a b ∨ (DiReach E a u ∧ DiReach E v b) := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (diReach_refl E _)
    | @tail x y hax hxy ih =>
      rcases Finset.mem_insert.1 hxy with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases ih with h1 | ⟨h1, _⟩
        · exact Or.inr ⟨h1, diReach_refl E _⟩
        · exact Or.inr ⟨h1, diReach_refl E _⟩
      · rcases ih with h1 | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hmem)
        · exact Or.inr ⟨h1, h2.tail hmem⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact diReach_mono (Finset.subset_insert _ _) h
    · exact ((diReach_mono (Finset.subset_insert _ _) h1).tail
        (Finset.mem_insert_self _ _)).trans (diReach_mono (Finset.subset_insert _ _) h2)

end GraphDefs

section Compression

variable {V : Type*} [Fintype V]

/-- Rank compression of a function `f : V → ℕ` into `{0, …, |V| - 1}`, preserving strict and
non-strict comparisons as well as equalities. -/
private noncomputable def compressOrd (f : V → ℕ) (v : V) : ℕ := by
  classical
  exact ((Finset.univ.image f).filter (· < f v)).card

private theorem compressOrd_lt_card (f : V → ℕ) (v : V) :
    compressOrd f v < Fintype.card V := by
  classical
  have hssub : (Finset.univ.image f).filter (· < f v) ⊂ Finset.univ.image f := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : f v ∈ (Finset.univ.image f).filter (· < f v) := by
      rw [heq]; exact Finset.mem_image_of_mem f (Finset.mem_univ v)
    exact Nat.lt_irrefl _ (Finset.mem_filter.1 hmem).2
  calc compressOrd f v < (Finset.univ.image f).card := Finset.card_lt_card hssub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card V := rfl

private theorem compressOrd_le_iff (f : V → ℕ) (a b : V) :
    compressOrd f a ≤ compressOrd f b ↔ f a ≤ f b := by
  classical
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hssub : (Finset.univ.image f).filter (· < f b) ⊂
        (Finset.univ.image f).filter (· < f a) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun heq => ?_⟩
      · obtain ⟨hm, hlt⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hm, lt_trans hlt hgt⟩
      · have hmem : f b ∈ (Finset.univ.image f).filter (· < f a) :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ b), hgt⟩
        rw [← heq] at hmem
        exact Nat.lt_irrefl _ (Finset.mem_filter.1 hmem).2
    have hlt := Finset.card_lt_card hssub
    change compressOrd f b < compressOrd f a at hlt
    omega
  · intro hle
    exact Finset.card_le_card fun x hx => by
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hm, lt_of_lt_of_le hlt hle⟩

private theorem compressOrd_eq_iff (f : V → ℕ) (a b : V) :
    compressOrd f a = compressOrd f b ↔ f a = f b := by
  constructor
  · intro h
    exact le_antisymm ((compressOrd_le_iff f a b).1 h.le) ((compressOrd_le_iff f b a).1 h.ge)
  · intro h
    exact le_antisymm ((compressOrd_le_iff f a b).2 h.le) ((compressOrd_le_iff f b a).2 h.ge)

end Compression

section IncSCC

variable {V : Type*} [Fintype V]

/-- State of the incremental SCC + topological-order data structure over vertex type `V`. -/
@[ext]
structure IncSCCState (V : Type*) where
  /-- Current directed edge set. -/
  edges : Finset (V × V)
  /-- Weak topological rank on vertices: equal iff strongly connected, monotone along edges. -/
  ord : V → ℕ
  /-- Cumulative elementary operation count. -/
  work : ℕ

namespace IncSCCState

/-- Structural invariant of `IncSCCState`:
1. `ord` is monotone along every edge in `edges`;
2. equal `ord` implies strong connectivity (hence `ord u = ord v ↔ DiSCC edges u v`);
3. every `ord v < Fintype.card V`. -/
@[expose] def Inv (s : IncSCCState V) : Prop :=
  (∀ u v, (u, v) ∈ s.edges → s.ord u ≤ s.ord v) ∧
  (∀ u v, s.ord u = s.ord v → DiSCC s.edges u v) ∧
  (∀ v, s.ord v < Fintype.card V)

/-- Ancestor set `{a ∈ V | a →* v}` of a vertex `v` in `(V, E)`. -/
noncomputable def ancestors (E : Finset (V × V)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun a => DiReach E a v

/-- Membership in `ancestors`. -/
@[simp] theorem mem_ancestors {E : Finset (V × V)} {a v : V} :
    a ∈ ancestors E v ↔ DiReach E a v := by
  classical simp [ancestors]

/-- Ancestor potential `Φ(E) = ∑ e ∈ E, (|V| - |Anc_E(e.1)|)` governing the $O(mn)$ bound. -/
noncomputable def potential (E : Finset (V × V)) : ℕ :=
  ∑ e ∈ E, (Fintype.card V - (ancestors E e.1).card)

/-- The SCC containing vertex `v`, represented directly by `{x | s.ord x = s.ord v}`. -/
def sccOf (s : IncSCCState V) (v : V) : Finset V :=
  Finset.univ.filter fun x => s.ord x = s.ord v

/-- Membership in `sccOf`. -/
@[simp] theorem mem_sccOf {s : IncSCCState V} {x v : V} :
    x ∈ s.sccOf v ↔ s.ord x = s.ord v := by
  simp [sccOf]

/-- Under `s.Inv`, reachability implies `s.ord u ≤ s.ord v`. -/
theorem ord_le_of_diReach {s : IncSCCState V} (hinv : s.Inv) {u v : V}
    (h : DiReach s.edges u v) : s.ord u ≤ s.ord v := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact le_trans ih (hinv.1 _ _ he)

/-- Under `s.Inv`, `s.ord u = s.ord v ↔ DiSCC s.edges u v`. -/
theorem ord_eq_iff_diSCC {s : IncSCCState V} (hinv : s.Inv) (u v : V) :
    s.ord u = s.ord v ↔ DiSCC s.edges u v :=
  ⟨hinv.2.1 u v, fun h => le_antisymm (ord_le_of_diReach hinv h.1) (ord_le_of_diReach hinv h.2)⟩

/-- Under `s.Inv`, `x ∈ s.sccOf v ↔ DiSCC s.edges x v`. -/
theorem mem_sccOf_iff_diSCC {s : IncSCCState V} (hinv : s.Inv) (x v : V) :
    x ∈ s.sccOf v ↔ DiSCC s.edges x v := by
  rw [mem_sccOf, ord_eq_iff_diSCC hinv]

/-- Empty initial state with zero edges, distinct singleton ranks, and zero work. -/
noncomputable def empty : IncSCCState V where
  edges := ∅
  ord := fun v => (Fintype.equivFin V v).val
  work := 0

/-- The empty state has no edges. -/
@[simp] theorem edges_empty : (empty (V := V)).edges = ∅ := by rfl

/-- The empty state has zero work. -/
@[simp] theorem work_empty : (empty (V := V)).work = 0 := by rfl

/-- The empty state satisfies `Inv`. -/
theorem inv_empty : (empty (V := V)).Inv := by
  refine ⟨fun _ _ h => by simp [empty] at h, fun u v heq => ?_, fun v => (Fintype.equivFin V v).2⟩
  have hval : Fintype.equivFin V u = Fintype.equivFin V v := Fin.ext heq
  rw [(Fintype.equivFin V).injective hval]
  exact diSCC_refl _ _

/-- Potential of the empty edge set is `0`. -/
@[simp] theorem potential_empty : potential (V := V) ∅ = 0 := by
  simp [potential]

/-- Every non-empty vertex set admits a sink SCC (namely the SCC of maximum `ord`). -/
theorem exists_sink_scc {s : IncSCCState V} (hinv : s.Inv) (hne : Nonempty V) :
    ∃ v : V, IsSinkSet s.edges (s.sccOf v) := by
  obtain ⟨v, -, hmax⟩ := Finset.exists_max_image Finset.univ s.ord (Finset.univ_nonempty_iff.2 hne)
  refine ⟨v, fun x hx y hxy => ?_⟩
  have hx_eq : s.ord x = s.ord v := mem_sccOf.1 hx
  have hxy_le : s.ord x ≤ s.ord y := hinv.1 x y hxy
  have hy_le : s.ord y ≤ s.ord v := hmax y (Finset.mem_univ y)
  exact mem_sccOf.2 (le_antisymm hy_le (hx_eq ▸ hxy_le))

/-- Every directed vertex `u` can reach some sink SCC `s.sccOf v` (in fact, any maximum-`ord`
vertex reachable from `u` has a sink SCC). -/
theorem exists_reachable_sink_scc {s : IncSCCState V} (hinv : s.Inv) (u : V) :
    ∃ v : V, DiReach s.edges u v ∧ IsSinkSet s.edges (s.sccOf v) := by
  classical
  let R : Finset V := Finset.univ.filter fun x => DiReach s.edges u x
  have hRne : R.Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, diReach_refl _ _⟩⟩
  obtain ⟨v, hvR, hmax⟩ := Finset.exists_max_image R s.ord hRne
  have huv : DiReach s.edges u v := (Finset.mem_filter.1 hvR).2
  refine ⟨v, huv, fun x hx y hxy => ?_⟩
  have hxv : DiSCC s.edges x v := (mem_sccOf_iff_diSCC hinv x v).1 hx
  have huy : DiReach s.edges u y := (huv.trans hxv.2).tail hxy
  have hyR : y ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ y, huy⟩
  have hy_le : s.ord y ≤ s.ord v := hmax y hyR
  have hxy_le : s.ord x ≤ s.ord y := hinv.1 x y hxy
  have hx_eq : s.ord x = s.ord v := mem_sccOf.1 hx
  exact mem_sccOf.2 (le_antisymm hy_le (hx_eq ▸ hxy_le))

/-- Forward reachable set strictly below `s.ord u`, explored during `addEdge s u v`. -/
noncomputable def forwardStrict (s : IncSCCState V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => DiReach s.edges v z ∧ s.ord z < s.ord u

/-- Outgoing edges inspected during the forward/backward search of `addEdge s u v`. -/
noncomputable def inspectedEdges (s : IncSCCState V) (u v : V) : Finset (V × V) := by
  classical
  exact s.edges.filter fun e => e.1 ∈ s.forwardStrict u v

/-- Raw (uncompressed) rank assignment for `addEdge s u v` in the hard case `s.ord v < s.ord u`. -/
private noncomputable def addEdgeRawOrd (s : IncSCCState V) (u v : V) (z : V) : ℕ := by
  classical
  exact if s.ord z < s.ord v then s.ord z
    else if s.ord u < s.ord z then 4 * (Fintype.card V + 1) + s.ord z
    else if DiReach s.edges v u ∧
        ((z ∈ s.forwardStrict u v ∧ DiReach s.edges z u) ∨ s.ord z = s.ord u) then
      2 * (Fintype.card V + 1)
    else if z ∈ s.forwardStrict u v then 3 * (Fintype.card V + 1) + s.ord z
    else (Fintype.card V + 1) + s.ord z

/-- Incremental edge insertion `addEdge s u v` (`main.tex:295`, Pearce–Kelly /
Marchetti-Spaccamela):
- If `(u, v) ∈ s.edges` or `s.ord u ≤ s.ord v`, the edge is inserted in `O(1)` work (`+1`) with no
  change to `ord` or SCCs.
- If `s.ord v < s.ord u`, explores only outgoing edges of `forwardStrict s u v`, merges the newly
  formed SCC (if `v` reaches `u`), and updates `ord`, charging
  `2 * |inspectedEdges| + 2 * |V| + 1`. -/
noncomputable def addEdge (s : IncSCCState V) (u v : V) : IncSCCState V := by
  classical
  exact if (u, v) ∈ s.edges then
      { s with work := s.work + 1 }
    else if s.ord u ≤ s.ord v then
      { edges := insert (u, v) s.edges
        ord := s.ord
        work := s.work + 1 }
    else
      { edges := insert (u, v) s.edges
        ord := compressOrd (addEdgeRawOrd s u v)
        work := s.work + 2 * (s.inspectedEdges u v).card + 2 * Fintype.card V + 1 }

/-- `addEdge` inserts `(u, v)` into `edges`. -/
theorem edges_addEdge (s : IncSCCState V) (u v : V) :
    (s.addEdge u v).edges = (by
        classical
        exact insert (u, v) s.edges) := by
  classical
  unfold addEdge
  split_ifs with hmem hle
  · exact (Finset.insert_eq_of_mem hmem).symm
  · rfl
  · rfl

/-- `addEdge` preserves the full SCC + topological-order invariant `Inv`. -/
theorem inv_addEdge {s : IncSCCState V} (hinv : s.Inv) (u v : V) :
    (s.addEdge u v).Inv := by
  classical
  unfold addEdge
  split_ifs with hmem hle
  · exact hinv
  · refine ⟨fun a b hab => ?_, fun a b heq => ?_, hinv.2.2⟩
    · rcases Finset.mem_insert.1 hab with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hle
      · exact hinv.1 a b h
    · exact diSCC_mono (Finset.subset_insert _ _) (hinv.2.1 a b heq)
  · have hlt : s.ord v < s.ord u := Nat.lt_of_not_ge hle
    set M : ℕ := Fintype.card V + 1
    have hord_lt : ∀ z, s.ord z < M := fun z => Nat.lt_succ_of_lt (hinv.2.2 z)
    have hmem_fs : ∀ z, z ∈ s.forwardStrict u v ↔ DiReach s.edges v z ∧ s.ord z < s.ord u := by
      intro z; simp [forwardStrict]
    have hraw_mono : ∀ a b, (a, b) ∈ insert (u, v) s.edges →
        addEdgeRawOrd s u v a ≤ addEdgeRawOrd s u v b := by
      intro a b hab
      rcases Finset.mem_insert.1 hab with heq | hedge
      · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj heq
        rw [ha_eq, hb_eq]
        unfold addEdgeRawOrd
        have hv_fs : v ∈ s.forwardStrict u v := (hmem_fs v).2 ⟨diReach_refl _ _, hlt⟩
        have hu_nfs : u ∉ s.forwardStrict u v := fun h => Nat.lt_irrefl _ ((hmem_fs u).1 h).2
        have huM : s.ord u < M := hord_lt u
        rw [ite_eq_right (Nat.not_lt.2 hlt.le), ite_eq_right (Nat.lt_irrefl _),
          ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.not_lt.2 hlt.le)]
        by_cases hvu : DiReach s.edges v u
        · rw [ite_eq_left ⟨hvu, Or.inr rfl⟩, ite_eq_left ⟨hvu, Or.inl ⟨hv_fs, hvu⟩⟩]
        · rw [ite_eq_right fun h => hvu h.1, ite_eq_right hu_nfs,
            ite_eq_right fun h => hvu h.1, ite_eq_left hv_fs]
          omega
      · have hab_ord : s.ord a ≤ s.ord b := hinv.1 a b hedge
        have haM : s.ord a < M := hord_lt a
        have hbM : s.ord b < M := hord_lt b
        unfold addEdgeRawOrd
        by_cases ha_lo : s.ord a < s.ord v
        · rw [ite_eq_left ha_lo]
          by_cases hb_lo : s.ord b < s.ord v
          · rw [ite_eq_left hb_lo]; exact hab_ord
          · rw [ite_eq_right hb_lo]; split_ifs <;> omega
        · rw [ite_eq_right ha_lo]
          by_cases hb_hi : s.ord u < s.ord b
          · rw [ite_eq_right (show ¬ s.ord b < s.ord v by omega), ite_eq_left hb_hi]
            by_cases ha_hi : s.ord u < s.ord a
            · rw [ite_eq_left ha_hi]; omega
            · rw [ite_eq_right ha_hi]; split_ifs <;> omega
          · have hb_lo : ¬ s.ord b < s.ord v := by omega
            have ha_hi : ¬ s.ord u < s.ord a := by omega
            rw [ite_eq_right ha_hi, ite_eq_right hb_lo, ite_eq_right hb_hi]
            have hstep_reach : a ∈ s.forwardStrict u v →
                (DiReach s.edges v u ∧
                  ((b ∈ s.forwardStrict u v ∧ DiReach s.edges b u) ∨ s.ord b = s.ord u)) ∨
                b ∈ s.forwardStrict u v := by
              intro ha_fs
              obtain ⟨hva, _⟩ := (hmem_fs a).1 ha_fs
              have hvb : DiReach s.edges v b := hva.tail hedge
              by_cases hbu : s.ord b = s.ord u
              · exact Or.inl ⟨hvb.trans (hinv.2.1 b u hbu).1, Or.inr hbu⟩
              · exact Or.inr ((hmem_fs b).2 ⟨hvb, Nat.lt_of_le_of_ne (Nat.not_lt.1 hb_hi) hbu⟩)
            by_cases haC : DiReach s.edges v u ∧
                ((a ∈ s.forwardStrict u v ∧ DiReach s.edges a u) ∨ s.ord a = s.ord u)
            · rw [ite_eq_left haC]
              have hb_not_w1 :
                  (DiReach s.edges v u ∧
                    ((b ∈ s.forwardStrict u v ∧ DiReach s.edges b u) ∨ s.ord b = s.ord u)) ∨
                  b ∈ s.forwardStrict u v := by
                rcases haC.2 with ⟨ha_fs, _⟩ | hau
                · exact hstep_reach ha_fs
                · exact Or.inl ⟨haC.1, Or.inr (le_antisymm (Nat.not_lt.1 hb_hi) (hau ▸ hab_ord))⟩
              by_cases hbC : DiReach s.edges v u ∧
                  ((b ∈ s.forwardStrict u v ∧ DiReach s.edges b u) ∨ s.ord b = s.ord u)
              · rw [ite_eq_left hbC]
              · rw [ite_eq_right hbC, ite_eq_left (hb_not_w1.resolve_left hbC)]; omega
            · rw [ite_eq_right haC]
              by_cases ha_fs : a ∈ s.forwardStrict u v
              · have hb_not_C : ¬ (DiReach s.edges v u ∧
                    ((b ∈ s.forwardStrict u v ∧ DiReach s.edges b u) ∨ s.ord b = s.ord u)) := by
                  rintro ⟨hvu, ⟨_, hbu⟩ | hbu⟩
                  · exact haC ⟨hvu, Or.inl ⟨ha_fs, (diReach_single hedge).trans hbu⟩⟩
                  · exact haC ⟨hvu, Or.inl ⟨ha_fs,
                      (diReach_single hedge).trans (hinv.2.1 b u hbu).1⟩⟩
                rw [ite_eq_left ha_fs, ite_eq_right hb_not_C,
                  ite_eq_left ((hstep_reach ha_fs).resolve_left hb_not_C)]
                omega
              · rw [ite_eq_right ha_fs]; split_ifs <;> omega
    refine ⟨fun a b hab => (compressOrd_le_iff _ a b).2 (hraw_mono a b hab),
      fun a b heq => ?_, fun z => compressOrd_lt_card _ z⟩
    have hraw_eq : addEdgeRawOrd s u v a = addEdgeRawOrd s u v b :=
      (compressOrd_eq_iff _ a b).1 heq
    have haM : s.ord a < M := hord_lt a
    have hbM : s.ord b < M := hord_lt b
    have hsame_ord : s.ord a = s.ord b → DiSCC (insert (u, v) s.edges) a b :=
      fun h => diSCC_mono (Finset.subset_insert _ _) (hinv.2.1 a b h)
    have hC_scc : ∀ x y,
        (DiReach s.edges v u ∧
          ((x ∈ s.forwardStrict u v ∧ DiReach s.edges x u) ∨ s.ord x = s.ord u)) →
        (DiReach s.edges v u ∧
          ((y ∈ s.forwardStrict u v ∧ DiReach s.edges y u) ∨ s.ord y = s.ord u)) →
        DiSCC (insert (u, v) s.edges) x y := by
      intro x y ⟨hvu, hx⟩ ⟨_, hy⟩
      have hreach_pair : ∀ z, ((z ∈ s.forwardStrict u v ∧ DiReach s.edges z u) ∨
          s.ord z = s.ord u) → DiReach s.edges v z ∧ DiReach s.edges z u := by
        intro z hz
        rcases hz with ⟨hz_fs, hzu⟩ | hzu
        · exact ⟨((hmem_fs z).1 hz_fs).1, hzu⟩
        · exact ⟨hvu.trans (hinv.2.1 z u hzu).2, (hinv.2.1 z u hzu).1⟩
      obtain ⟨hvx, hxu⟩ := hreach_pair x hx
      obtain ⟨hvy, hyu⟩ := hreach_pair y hy
      exact ⟨diReach_insert_iff.2 (Or.inr ⟨hxu, hvy⟩),
             diReach_insert_iff.2 (Or.inr ⟨hyu, hvx⟩)⟩
    unfold addEdgeRawOrd at hraw_eq
    split_ifs at hraw_eq <;> first | omega | exact hsame_ord (by omega) | exact hC_scc a b ‹_› ‹_›

/-- Amortized potential bound for `addEdge`:
every edge insertion pays at most `4 * |V| + 1` plus twice the potential drop
(and an already-present edge pays `1` with zero potential change). -/
theorem addEdge_potential_bound {s : IncSCCState V} (hinv : s.Inv) (u v : V) :
    (s.addEdge u v).work + 2 * potential (s.addEdge u v).edges ≤
      s.work + 2 * potential s.edges + 4 * Fintype.card V + 1 := by
  classical
  unfold addEdge
  split_ifs with hmem hle
  · dsimp only; omega
  · have hpot : potential (insert (u, v) s.edges) ≤ potential s.edges + Fintype.card V := by
      rw [potential, Finset.sum_insert hmem]
      have hsub : ∀ e ∈ s.edges,
          Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card ≤
          Fintype.card V - (ancestors s.edges e.1).card := fun e _ =>
        Nat.sub_le_sub_left (Finset.card_le_card fun a ha =>
          mem_ancestors.2 (diReach_mono (Finset.subset_insert _ _) (mem_ancestors.1 ha))) _
      have hsum := Finset.sum_le_sum hsub
      change (Fintype.card V - (ancestors (insert (u, v) s.edges) u).card) +
        ∑ e ∈ s.edges, (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card) ≤ _
      have hhead : Fintype.card V - (ancestors (insert (u, v) s.edges) u).card ≤
          Fintype.card V := Nat.sub_le _ _
      change _ ≤ (∑ e ∈ s.edges, (Fintype.card V - (ancestors s.edges e.1).card)) + Fintype.card V
      omega
    dsimp only; omega
  · have hstrict : ∀ e ∈ s.inspectedEdges u v,
        (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card) + 1 ≤
        Fintype.card V - (ancestors s.edges e.1).card := by
      intro e he
      have he_fs : e.1 ∈ s.forwardStrict u v := (Finset.mem_filter.1 he).2
      obtain ⟨hve, heu_lt⟩ := (Finset.mem_filter.1 he_fs).2
      have hu_not : u ∉ ancestors s.edges e.1 := fun hu => by
        have hle' := ord_le_of_diReach hinv (mem_ancestors.1 hu)
        omega
      have hu_in : u ∈ ancestors (insert (u, v) s.edges) e.1 :=
        mem_ancestors.2 (diReach_insert_iff.2 (Or.inr ⟨diReach_refl _ _, hve⟩))
      have hsub : insert u (ancestors s.edges e.1) ⊆ ancestors (insert (u, v) s.edges) e.1 := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ham
        · exact hu_in
        · exact mem_ancestors.2 (diReach_mono (Finset.subset_insert _ _) (mem_ancestors.1 ham))
      have hcard_lt : (ancestors s.edges e.1).card + 1 ≤
          (ancestors (insert (u, v) s.edges) e.1).card := by
        rw [← Finset.card_insert_of_notMem hu_not]
        exact Finset.card_le_card hsub
      have hcard_le : (ancestors (insert (u, v) s.edges) e.1).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      omega
    have hmon : ∀ e ∈ s.edges,
        Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card ≤
        Fintype.card V - (ancestors s.edges e.1).card := fun e _ =>
      Nat.sub_le_sub_left (Finset.card_le_card fun a ha =>
        mem_ancestors.2 (diReach_mono (Finset.subset_insert _ _) (mem_ancestors.1 ha))) _
    have hsub_insp : s.inspectedEdges u v ⊆ s.edges := Finset.filter_subset _ _
    have hsplit_new :
        ∑ e ∈ s.edges, (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card) =
        (∑ e ∈ s.inspectedEdges u v,
          (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card)) +
        (∑ e ∈ s.edges \ s.inspectedEdges u v,
          (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_insp]
    have hsplit_old :
        ∑ e ∈ s.edges, (Fintype.card V - (ancestors s.edges e.1).card) =
        (∑ e ∈ s.inspectedEdges u v, (Fintype.card V - (ancestors s.edges e.1).card)) +
        (∑ e ∈ s.edges \ s.inspectedEdges u v,
          (Fintype.card V - (ancestors s.edges e.1).card)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_insp]
    have hsum1 :
        (∑ e ∈ s.inspectedEdges u v,
          (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card)) +
        (s.inspectedEdges u v).card ≤
        ∑ e ∈ s.inspectedEdges u v, (Fintype.card V - (ancestors s.edges e.1).card) := by
      calc _ = ∑ e ∈ s.inspectedEdges u v,
              ((Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card) + 1) := by
            simp [Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum hstrict
    have hsum2 :
        ∑ e ∈ s.edges \ s.inspectedEdges u v,
          (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card) ≤
        ∑ e ∈ s.edges \ s.inspectedEdges u v, (Fintype.card V - (ancestors s.edges e.1).card) :=
      Finset.sum_le_sum fun e he => hmon e (Finset.mem_sdiff.1 he).1
    have hpot_drop :
        potential (insert (u, v) s.edges) + (s.inspectedEdges u v).card ≤
          potential s.edges + Fintype.card V := by
      rw [potential, Finset.sum_insert hmem]
      change (Fintype.card V - (ancestors (insert (u, v) s.edges) u).card) +
        (∑ e ∈ s.edges, (Fintype.card V - (ancestors (insert (u, v) s.edges) e.1).card)) +
        (s.inspectedEdges u v).card ≤
        (∑ e ∈ s.edges, (Fintype.card V - (ancestors s.edges e.1).card)) + Fintype.card V
      have hhead : Fintype.card V - (ancestors (insert (u, v) s.edges) u).card ≤
          Fintype.card V := Nat.sub_le _ _
      omega
    dsimp only; omega

/-- When `(u, v)` is already in `s.edges`, `addEdge s u v` costs `1` with unchanged edges and
potential. -/
theorem addEdge_potential_bound_mem {s : IncSCCState V} {u v : V} (hmem : (u, v) ∈ s.edges) :
    (s.addEdge u v).work = s.work + 1 ∧ (s.addEdge u v).edges = s.edges := by
  classical simp [addEdge, hmem]

/-- Raw rank assignment for `resetSinkSCC`: vertices outside `S` retain their relative `ord`,
and vertices inside `S` become distinct singleton SCCs strictly after `V \ S`. -/
private noncomputable def resetSinkRawOrd (s : IncSCCState V) (S : Finset V) (z : V) : ℕ := by
  classical
  exact if z ∈ S then (Fintype.card V + 1) + (Fintype.equivFin V z).val else s.ord z

/-- Sink-SCC reset: given a sink SCC `S` and a set `dropIncoming` of incoming edges to remove,
deletes all edges internal to `S` and all edges in `dropIncoming` entering `S`, splitting `S` into
singleton SCCs placed after `V \ S`. Work charged is `|V| + |deleted edges|`. -/
noncomputable def resetSinkSCC (s : IncSCCState V) (S : Finset V)
    (dropIncoming : Finset (V × V)) : IncSCCState V := by
  classical
  let del := s.edges.filter fun e => (e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S ∧ e ∈ dropIncoming)
  exact
    { edges := s.edges \ del
      ord := compressOrd (resetSinkRawOrd s S)
      work := s.work + Fintype.card V + del.card }

/-- Edges remaining after `resetSinkSCC`. -/
theorem mem_edges_resetSinkSCC {s : IncSCCState V} {S : Finset V}
    {dropIncoming : Finset (V × V)} {e : V × V} :
    e ∈ (s.resetSinkSCC S dropIncoming).edges ↔
      e ∈ s.edges ∧ ¬ (e.1 ∈ S ∧ e.2 ∈ S) ∧ ¬ (e.1 ∉ S ∧ e.2 ∈ S ∧ e ∈ dropIncoming) := by
  classical
  simp [resetSinkSCC]
  tauto

/-- `resetSinkSCC` preserves `Inv` whenever `S` is a sink set in `s.edges`. -/
theorem inv_resetSinkSCC {s : IncSCCState V} (hinv : s.Inv) {S : Finset V}
    (hS : IsSinkSet s.edges S) (dropIncoming : Finset (V × V)) :
    (s.resetSinkSCC S dropIncoming).Inv := by
  classical
  have hkeep : ∀ a b, (a, b) ∈ s.edges → a ∉ S → b ∉ S →
      (a, b) ∈ (s.resetSinkSCC S dropIncoming).edges := fun a b hab ha hb =>
    mem_edges_resetSinkSCC.2 ⟨hab, fun h => ha h.1, fun h => hb h.2.1⟩
  refine ⟨fun a b hab => ?_, fun a b heq => ?_, fun z => compressOrd_lt_card _ z⟩
  · obtain ⟨hab', hnoIn, _⟩ := mem_edges_resetSinkSCC.1 hab
    have ha_not : a ∉ S := fun haS => hnoIn ⟨haS, hS a haS b hab'⟩
    refine (compressOrd_le_iff _ a b).2 ?_
    unfold resetSinkRawOrd
    simp only [ha_not, ↓reduceIte]
    split_ifs
    · have := hinv.2.2 a; omega
    · exact hinv.1 a b hab'
  · have hraw := (compressOrd_eq_iff _ a b).1 heq
    unfold resetSinkRawOrd at hraw
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · rw [ite_eq_left haS, ite_eq_left hbS] at hraw
      have hval : Fintype.equivFin V a = Fintype.equivFin V b := Fin.ext (by omega)
      rw [(Fintype.equivFin V).injective hval]
      exact diSCC_refl _ _
    · rw [ite_eq_left haS, ite_eq_right hbS] at hraw
      have := hinv.2.2 b; omega
    · rw [ite_eq_right haS, ite_eq_left hbS] at hraw
      have := hinv.2.2 a; omega
    · rw [ite_eq_right haS, ite_eq_right hbS] at hraw
      obtain ⟨hab, hba⟩ := hinv.2.1 a b hraw
      exact ⟨diReach_of_keep_outside_sink hS hkeep hbS hab,
             diReach_of_keep_outside_sink hS hkeep haS hba⟩

/-- `resetSinkSCC` never increases the ancestor potential `Φ`, and its work is at most
`|V| + |s.edges| - |(s.resetSinkSCC S dropIncoming).edges|`. -/
theorem resetSinkSCC_potential_bound {s : IncSCCState V} {S : Finset V}
    (hS : IsSinkSet s.edges S) (dropIncoming : Finset (V × V)) :
    (s.resetSinkSCC S dropIncoming).work + 2 * potential (s.resetSinkSCC S dropIncoming).edges ≤
      s.work + 2 * potential s.edges + Fintype.card V +
        (s.edges.card - (s.resetSinkSCC S dropIncoming).edges.card) := by
  classical
  set del := s.edges.filter fun e => (e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S ∧ e ∈ dropIncoming)
  have hdel_sub : del ⊆ s.edges := Finset.filter_subset _ _
  have hedges_eq : (s.resetSinkSCC S dropIncoming).edges = s.edges \ del := rfl
  have hwork_eq : (s.resetSinkSCC S dropIncoming).work = s.work + Fintype.card V + del.card := rfl
  have hcard_diff : s.edges.card - (s.resetSinkSCC S dropIncoming).edges.card = del.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hdel_sub
    rw [hedges_eq]; omega
  have hkeep : ∀ a b, (a, b) ∈ s.edges → a ∉ S → b ∉ S →
      (a, b) ∈ (s.resetSinkSCC S dropIncoming).edges := fun a b hab ha hb =>
    mem_edges_resetSinkSCC.2 ⟨hab, fun h => ha h.1, fun h => hb h.2.1⟩
  have hpot_le : potential (s.resetSinkSCC S dropIncoming).edges ≤ potential s.edges := by
    have hanc_eq : ∀ e ∈ (s.resetSinkSCC S dropIncoming).edges,
        ancestors (s.resetSinkSCC S dropIncoming).edges e.1 = ancestors s.edges e.1 := by
      intro e he
      obtain ⟨he', hnoIn, _⟩ := mem_edges_resetSinkSCC.1 he
      have ha_not : e.1 ∉ S := fun haS => hnoIn ⟨haS, hS e.1 haS e.2 he'⟩
      ext x
      simp only [mem_ancestors]
      exact ⟨fun h => diReach_mono (hedges_eq ▸ Finset.sdiff_subset) h,
             fun h => diReach_of_keep_outside_sink hS hkeep ha_not h⟩
    calc potential (s.resetSinkSCC S dropIncoming).edges
        = ∑ e ∈ (s.resetSinkSCC S dropIncoming).edges,
            (Fintype.card V - (ancestors s.edges e.1).card) :=
          Finset.sum_congr rfl fun e he => by rw [hanc_eq e he]
      _ ≤ ∑ e ∈ s.edges, (Fintype.card V - (ancestors s.edges e.1).card) :=
          Finset.sum_le_sum_of_subset (hedges_eq ▸ Finset.sdiff_subset)
  omega

end IncSCCState

end IncSCC

end Papers.arxiv_2105_09602
