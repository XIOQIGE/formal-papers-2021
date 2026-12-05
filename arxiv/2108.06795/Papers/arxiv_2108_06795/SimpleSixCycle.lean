module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Counting

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Powerset

/-!
# Simple Graph Six-Cycles and the Edge-Deleted Heawood Graph

Formalizes under standard Lean axioms the walk-lifting and cut-crossing cycle lemmas, generic
`6`-cycle edge finsets (`SimpleSixCycle`) and per-edge `6`-cycle counts (`simpleEdgeSixCycleCount`),
and the `14`-vertex edge-deleted Heawood graph `edhGraph` used in Section 3 (``)
of Erskine, Griggs, and Širáň, *"Fragments in symmetric configurations with block size 3"*
(`arXiv:2108.06795v1` / `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.walkLift`,
  `Papers.arxiv_2108_06795.exists_complement_walk_of_isCycle`,
  `Papers.arxiv_2108_06795.exists_first_exit_of_walk`,
  `Papers.arxiv_2108_06795.seven_le_length_of_isCycle_two_exits`:
  walk lifting and two-port boundary cycle-length lower bounds (`7 ≤ w.length`).
- `Papers.arxiv_2108_06795.IsSimpleSixCycleEdges`,
  `Papers.arxiv_2108_06795.SimpleSixCycle`,
  `Papers.arxiv_2108_06795.simpleSixCycleIsoEquiv`,
  `Papers.arxiv_2108_06795.simpleEdgeSixCycleCount`,
  `Papers.arxiv_2108_06795.simpleEdgeSixCycleCount_leviGraph`,
  `Papers.arxiv_2108_06795.simpleEdgeSixCycleCount_iso`:
  unordered `6`-cycles and per-edge `6`-cycle counts in arbitrary finite simple graphs.
- `Papers.arxiv_2108_06795.edhGraph`,
  `Papers.arxiv_2108_06795.edhGraphColoring`,
  `Papers.arxiv_2108_06795.edhGraph_connected`,
  `Papers.arxiv_2108_06795.card_edgeFinset_edhGraph`,
  `Papers.arxiv_2108_06795.edhGraph_walk_length_ge_five`,
  `Papers.arxiv_2108_06795.six_le_egirth_edhGraph`,
  `Papers.arxiv_2108_06795.card_simpleSixCycle_edhGraph`,
  `Papers.arxiv_2108_06795.four_le_simpleEdgeSixCycleCount_edhGraph`,
  `Papers.arxiv_2108_06795.sum_simpleEdgeSixCycleCount_edhGraph`:
  the `14`-vertex, `20`-edge edge-deleted Heawood graph on `ZMod 7 ⊕ ZMod 7`, its connectivity,
  extended girth `≥ 6`, port distance `≥ 5`, exact `20` six-cycles, and edge sum `120`.

## Source correspondence

- `Fragments.tex`: Section ``.
- `EDH.tex`: Figure ``.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section WalkAndSixCycleHelpers

/-- Lifts a walk along a vertex map `f` given edgewise adjacency in the target graph `H₂`. -/
def walkLift {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} (H₂ : SimpleGraph V₂)
    (f : V₁ → V₂) : ∀ {u v : V₁} (w : H₁.Walk u v),
    (∀ x y : V₁, s(x, y) ∈ w.edges → H₂.Adj (f x) (f y)) → H₂.Walk (f u) (f v)
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := y) _ q, h =>
      .cons (h x y (List.mem_cons_self ..))
        (walkLift H₂ f q fun a b hab ↦ h a b (List.mem_cons_of_mem _ hab))

/-- Vertex support of `walkLift`. -/
lemma walkLift_support {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} (H₂ : SimpleGraph V₂)
    (f : V₁ → V₂) : ∀ {u v : V₁} (w : H₁.Walk u v)
    (h : ∀ x y : V₁, s(x, y) ∈ w.edges → H₂.Adj (f x) (f y)),
    (walkLift H₂ f w h).support = w.support.map f
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by simp [walkLift, walkLift_support H₂ f q]

/-- Edge list of `walkLift`. -/
lemma walkLift_edges {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} (H₂ : SimpleGraph V₂)
    (f : V₁ → V₂) : ∀ {u v : V₁} (w : H₁.Walk u v)
    (h : ∀ x y : V₁, s(x, y) ∈ w.edges → H₂.Adj (f x) (f y)),
    (walkLift H₂ f w h).edges = w.edges.map (Sym2.map f)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by simp [walkLift, walkLift_edges H₂ f q]

/-- Length of `walkLift`. -/
lemma walkLift_length {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} (H₂ : SimpleGraph V₂)
    (f : V₁ → V₂) : ∀ {u v : V₁} (w : H₁.Walk u v)
    (h : ∀ x y : V₁, s(x, y) ∈ w.edges → H₂.Adj (f x) (f y)),
    (walkLift H₂ f w h).length = w.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by simp [walkLift, walkLift_length H₂ f q]

/-- `walkLift` preserves cycle walks when `f` is injective. -/
lemma walkLift_isCycle {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} (H₂ : SimpleGraph V₂)
    {f : V₁ → V₂} (hf : Function.Injective f) {u : V₁} {w : H₁.Walk u u}
    (hw : w.IsCycle) (h : ∀ x y : V₁, s(x, y) ∈ w.edges → H₂.Adj (f x) (f y)) :
    (walkLift H₂ f w h).IsCycle := by
  have hnn : ¬ (walkLift H₂ f w h).Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff, walkLift_length]
    have h3 := hw.three_le_length
    omega
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, walkLift_length]
  refine ⟨?_, hw.three_le_length⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hnn,
    walkLift_support]
  cases hsup : w.support with
  | nil => exact absurd hsup w.support_ne_nil
  | cons _ _ =>
    simp only [List.map_cons, List.tail_cons]
    have hnd := hw.support_nodup
    rw [hsup, List.tail_cons] at hnd
    exact hnd.map hf

/-- Every walk from `u ∈ S` to `v ∉ S` contains an edge crossing from `S` to its complement. -/
lemma exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    ∀ {u v : V} (w : G.Walk u v), u ∈ S → v ∉ S →
      ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ s(a, b) ∈ w.edges
  | u, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := z) hadj q, hu, hv => by
      by_cases hz : z ∈ S
      · obtain ⟨a, b, ha, hb, hab, hmem⟩ := exists_crossing_edge_of_walk S q hz hv
        exact ⟨a, b, ha, hb, hab, List.mem_cons_of_mem _ hmem⟩
      · exact ⟨u, z, hu, hz, hadj, List.mem_cons_self ..⟩

/-- Extracts a subwalk between any two vertices on a closed walk. -/
lemma exists_walk_of_closed_walk {V : Type*} {G : SimpleGraph V} {z₀ u v : V}
    (w : G.Walk z₀ z₀) (hu : u ∈ w.support) (hv : v ∈ w.support) :
    ∃ p : G.Walk u v, ∀ e : Sym2 V, e ∈ p.edges → e ∈ w.edges := by
  classical
  refine ⟨(w.dropUntil u hu).append (w.takeUntil v hv), fun e he ↦ ?_⟩
  rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
  rcases he with he | he
  · exact w.edges_dropUntil_subset_edges hu he
  · exact w.edges_takeUntil_subset_edges hv he

/-- Both endpoints of an edge in `w.edges` belong to `w.support`. -/
lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {a b : V} (h : s(a, b) ∈ w.edges) :
    a ∈ w.support ∧ b ∈ w.support :=
  ⟨w.fst_mem_support_of_mem_edges h, w.snd_mem_support_of_mem_edges h⟩

private lemma exists_split_edge_of_nodup {V : Type*} {G : SimpleGraph V} (u v : V) :
    ∀ {a b : V} (q : G.Walk a b), q.edges.Nodup → s(u, v) ∈ q.edges →
      (∃ (q₁ : G.Walk a u) (q₂ : G.Walk v b),
        q.length = q₁.length + 1 + q₂.length ∧
        s(u, v) ∉ q₁.edges ∧ s(u, v) ∉ q₂.edges ∧
        (∀ e, e ∈ q₁.edges → e ∈ q.edges) ∧ (∀ e, e ∈ q₂.edges → e ∈ q.edges)) ∨
      (∃ (q₁ : G.Walk a v) (q₂ : G.Walk u b),
        q.length = q₁.length + 1 + q₂.length ∧
        s(u, v) ∉ q₁.edges ∧ s(u, v) ∉ q₂.edges ∧
        (∀ e, e ∈ q₁.edges → e ∈ q.edges) ∧ (∀ e, e ∈ q₂.edges → e ∈ q.edges))
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, .cons (v := c) hadj r, hnd, hmem => by
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem_r
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨.nil, r, by simp [Nat.add_comm], by simp, hnd.1, by simp,
            fun e he ↦ List.mem_cons_of_mem _ he⟩
        · exact Or.inr ⟨.nil, r, by simp [Nat.add_comm], by simp,
            fun h ↦ hnd.1 (Sym2.eq_swap ▸ h), by simp,
            fun e he ↦ List.mem_cons_of_mem _ he⟩
      · have hne : s(u, v) ≠ s(a, c) := fun h ↦ hnd.1 (h ▸ hmem_r)
        rcases exists_split_edge_of_nodup u v r hnd.2 hmem_r with
          ⟨q₁, q₂, hlen, hn1, hn2, hs1, hs2⟩ | ⟨q₁, q₂, hlen, hn1, hn2, hs1, hs2⟩
        · refine Or.inl ⟨.cons hadj q₁, q₂, ?_, ?_, hn2, ?_,
            fun e he ↦ List.mem_cons_of_mem _ (hs2 e he)⟩
          · simp only [SimpleGraph.Walk.length_cons]; omega
          · simp [hne, hn1]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hs1 e he')
        · refine Or.inr ⟨.cons hadj q₁, q₂, ?_, ?_, hn2, ?_,
            fun e he ↦ List.mem_cons_of_mem _ (hs2 e he)⟩
          · simp only [SimpleGraph.Walk.length_cons]; omega
          · simp [hne, hn1]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hs1 e he')

/-- Removing an edge `s(u, v)` from a cycle `w` yields a walk `p` from `v` to `u` of length
`w.length - 1` avoiding `s(u, v)` whose edges all belong to `w.edges`. -/
lemma exists_complement_walk_of_isCycle {V : Type*} {G : SimpleGraph V} {z₀ u v : V}
    {w : G.Walk z₀ z₀} (hw : w.IsCycle) (he : s(u, v) ∈ w.edges) :
    ∃ p : G.Walk v u, p.length + 1 = w.length ∧ s(u, v) ∉ p.edges ∧
      ∀ e : Sym2 V, e ∈ p.edges → e ∈ w.edges := by
  have hnd : w.edges.Nodup := hw.edges_nodup
  rcases exists_split_edge_of_nodup u v w hnd he with
    ⟨q₁, q₂, hlen, hn1, hn2, hs1, hs2⟩ | ⟨q₁, q₂, hlen, hn1, hn2, hs1, hs2⟩
  · refine ⟨q₂.append q₁, ?_, ?_, fun e hm ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_append]; omega
    · rw [SimpleGraph.Walk.edges_append, List.mem_append, not_or]; exact ⟨hn2, hn1⟩
    · rw [SimpleGraph.Walk.edges_append, List.mem_append] at hm
      exact hm.elim (hs2 e) (hs1 e)
  · refine ⟨(q₂.append q₁).reverse, ?_, ?_, fun e hm ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_append]; omega
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse,
        SimpleGraph.Walk.edges_append, List.mem_append, not_or]
      exact ⟨hn2, hn1⟩
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse,
        SimpleGraph.Walk.edges_append, List.mem_append] at hm
      exact hm.elim (hs2 e) (hs1 e)

/-- Decomposes any walk from `u` (`P u`) to `v` (`¬ P v`) at its first step leaving `P`,
yielding an internal prefix `p₁` inside `P`, the first crossing edge `s(a, b)`, and suffix `p₂`. -/
lemma exists_first_exit_of_walk {V : Type*} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {u v : V} (p : G.Walk u v), P u → ¬ P v →
      ∃ (a b : V) (_ : G.Adj a b) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
        P a ∧ ¬ P b ∧ (∀ z ∈ p₁.support, P z) ∧
        p.length = p₁.length + 1 + p₂.length ∧ s(a, b) ∈ p.edges
  | u, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := z) hadj q, hu, hv => by
      by_cases hz : P z
      · obtain ⟨a, b, hab, p₁, p₂, ha, hb, hsup, hlen, hmem⟩ :=
          exists_first_exit_of_walk P q hz hv
        refine ⟨a, b, hab, .cons hadj p₁, p₂, ha, hb, ?_, ?_, List.mem_cons_of_mem _ hmem⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hu
          · exact hsup x hx'
        · simp only [SimpleGraph.Walk.length_cons]; omega
      · exact ⟨u, z, hadj, .nil, q, hu, hz,
          fun x hx ↦ (List.mem_singleton.mp hx) ▸ hu,
          by simp [Nat.add_comm], List.mem_cons_self ..⟩

/-- Two-port cycle lower bound: if `P` is a vertex predicate whose boundary edges from `P` to `¬ P`
either equal `s(u, v)` or exit through `u'`, and every walk from `u` to `u'` inside `P` has length
at least `5`, then any cycle in `G` containing `s(u, v)` has length at least `7`. -/
lemma seven_le_length_of_isCycle_two_exits {V : Type*} {G : SimpleGraph V}
    (P : V → Prop) {u v u' z₀ : V} (hu : P u) (hv : ¬ P v)
    (hcut : ∀ a b : V, P a → ¬ P b → G.Adj a b → s(a, b) = s(u, v) ∨ a = u')
    (hdist : ∀ p₁ : G.Walk u u', (∀ z ∈ p₁.support, P z) → 5 ≤ p₁.length)
    {w : G.Walk z₀ z₀} (hw : w.IsCycle) (he : s(u, v) ∈ w.edges) :
    7 ≤ w.length := by
  obtain ⟨p, hp_len, hp_notMem, _⟩ := exists_complement_walk_of_isCycle hw he
  obtain ⟨a, b, hadj, p₁, p₂, ha, hb, hp₁_sup, hrev_len, hab_mem⟩ :=
    exists_first_exit_of_walk P p.reverse hu hv
  rw [SimpleGraph.Walk.length_reverse] at hrev_len
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hab_mem
  have hne : s(a, b) ≠ s(u, v) := fun h ↦ hp_notMem (h ▸ hab_mem)
  have hau' : a = u' := (hcut a b ha hb hadj).resolve_left hne
  subst hau'
  have h5 : 5 ≤ p₁.length := hdist p₁ hp₁_sup
  omega

/-- Edge-set predicate for `6`-cycles in an arbitrary simple graph `H`. -/
@[expose] def IsSimpleSixCycleEdges {V : Type*} (H : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (w : H.Walk u u), w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 V, e ∈ E ↔ e ∈ w.edges

/-- Definitional unfolding of `IsSimpleSixCycleEdges`. -/
lemma isSimpleSixCycleEdges_def {V : Type*} (H : SimpleGraph V) (E : Finset (Sym2 V)) :
    IsSimpleSixCycleEdges H E =
      ∃ (u : V) (w : H.Walk u u),
        w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 V, e ∈ E ↔ e ∈ w.edges := rfl

/-- Explicit characterization of `IsSimpleSixCycleEdges`. -/
@[simp, grind =] lemma isSimpleSixCycleEdges_iff {V : Type*} (H : SimpleGraph V)
    {E : Finset (Sym2 V)} :
    IsSimpleSixCycleEdges H E ↔
      ∃ (u : V) (w : H.Walk u u),
        w.IsCycle ∧ w.length = 6 ∧ ∀ e : Sym2 V, e ∈ E ↔ e ∈ w.edges :=
  Iff.rfl

/-- Subtype of `6`-cycle edge sets in a simple graph `H`. -/
abbrev SimpleSixCycle {V : Type*} (H : SimpleGraph V) : Type _ :=
  {E : Finset (Sym2 V) // IsSimpleSixCycleEdges H E}

/-- Extensionality for `SimpleSixCycle`. -/
@[ext] lemma SimpleSixCycle.ext {V : Type*} {H : SimpleGraph V} {C₁ C₂ : SimpleSixCycle H}
    (h : C₁.1 = C₂.1) : C₁ = C₂ := Subtype.ext h

/-- Finite instance on `SimpleSixCycle H` when `V` is finite. -/
noncomputable instance instFintypeSimpleSixCycle {V : Type*} (H : SimpleGraph V)
    [Fintype V] : Fintype (SimpleSixCycle H) := by
  classical exact Fintype.ofFinite _

/-- Bijection on `SimpleSixCycle` induced by a graph isomorphism `φ : H₁ ≃g H₂`. -/
@[expose] def simpleSixCycleIsoEquiv {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (φ : H₁ ≃g H₂) : SimpleSixCycle H₁ ≃ SimpleSixCycle H₂ where
  toFun C := ⟨C.1.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩, by
    obtain ⟨u, w, hw, hlen, hE⟩ := C.2
    refine ⟨φ u, w.map φ.toHom, hw.map φ.injective, (w.length_map φ.toHom).trans hlen,
      fun e' ↦ ?_⟩
    rw [SimpleGraph.Walk.edges_map, List.mem_map, Finset.mem_map]
    exact ⟨fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mp h1, h2⟩,
      fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, (hE e₀).mpr h1, h2⟩⟩⟩
  invFun C := ⟨C.1.map ⟨Sym2.map φ.symm, Sym2.map.injective φ.symm.injective⟩, by
    obtain ⟨u, w, hw, hlen, hE⟩ := C.2
    refine ⟨φ.symm u, w.map φ.symm.toHom, hw.map φ.symm.injective,
      (w.length_map φ.symm.toHom).trans hlen, fun e₀ ↦ ?_⟩
    rw [SimpleGraph.Walk.edges_map, List.mem_map, Finset.mem_map]
    exact ⟨fun ⟨e', h1, h2⟩ ↦ ⟨e', (hE e').mp h1, h2⟩,
      fun ⟨e', h1, h2⟩ ↦ ⟨e', (hE e').mpr h1, h2⟩⟩⟩
  left_inv C := by
    apply Subtype.ext; ext e₀
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨e₁, he₁, rfl⟩, h⟩ ↦ by
        have heq : e₁ = e₀ := by simpa [Sym2.map_map] using h
        exact heq ▸ he₁,
      fun he₀ ↦ ⟨Sym2.map φ e₀, ⟨e₀, he₀, rfl⟩, by simp [Sym2.map_map]⟩⟩
  right_inv C := by
    apply Subtype.ext; ext e'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨e₁, he₁, rfl⟩, h⟩ ↦ by
        have heq : e₁ = e' := by simpa [Sym2.map_map] using h
        exact heq ▸ he₁,
      fun he' ↦ ⟨Sym2.map φ.symm e', ⟨e', he', rfl⟩, by simp [Sym2.map_map]⟩⟩

/-- Edge-set action of `simpleSixCycleIsoEquiv`. -/
@[simp] lemma coe_simpleSixCycleIsoEquiv {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (C : SimpleSixCycle H₁) :
    (simpleSixCycleIsoEquiv φ C).1 =
      C.1.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩ := rfl

/-- Number of `6`-cycles in `H` containing `e`. -/
@[expose] noncomputable def simpleEdgeSixCycleCount {V : Type*} (H : SimpleGraph V)
    [Fintype V] (e : Sym2 V) : ℕ :=
  (@Finset.filter (SimpleSixCycle H) (fun C ↦ e ∈ C.1)
    (Classical.decPred _) (@Finset.univ (SimpleSixCycle H)
      (instFintypeSimpleSixCycle H))).card

/-- Definitional unfolding of `simpleEdgeSixCycleCount`. -/
lemma simpleEdgeSixCycleCount_def {V : Type*} (H : SimpleGraph V)
    [Fintype V] (e : Sym2 V) :
    simpleEdgeSixCycleCount H e =
      (@Finset.filter (SimpleSixCycle H) (fun C ↦ e ∈ C.1)
        (Classical.decPred _) (@Finset.univ (SimpleSixCycle H)
          (instFintypeSimpleSixCycle H))).card := rfl

/-- Filter-cardinality characterization of `simpleEdgeSixCycleCount`. -/
lemma simpleEdgeSixCycleCount_eq_card_filter {V : Type*} (H : SimpleGraph V)
    [Fintype V] [DecidableEq V] (e : Sym2 V) :
    simpleEdgeSixCycleCount H e =
      ((@Finset.univ (SimpleSixCycle H) (instFintypeSimpleSixCycle H)).filter
        fun C ↦ e ∈ C.1).card := by
  rw [simpleEdgeSixCycleCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- `simpleEdgeSixCycleCount` on `Configuration.leviGraph P L` agrees with `edgeSixCycleCount`. -/
lemma simpleEdgeSixCycleCount_leviGraph {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] (e : Sym2 (P ⊕ L)) :
    simpleEdgeSixCycleCount (Configuration.leviGraph P L) e = edgeSixCycleCount P L e := by
  classical
  rw [simpleEdgeSixCycleCount_eq_card_filter, edgeSixCycleCount_eq_card_filter]
  refine Finset.card_bij (fun C _ ↦ ⟨C.1, (isLeviSixCycleEdges_iff P L).mpr C.2⟩) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨mem_leviSixCycleFinset P L _, hC.2⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact ⟨⟨C.1, (isLeviSixCycleEdges_iff P L).mp C.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.2⟩, rfl⟩

/-- `simpleEdgeSixCycleCount` is invariant under graph isomorphisms. -/
lemma simpleEdgeSixCycleCount_iso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} [Fintype V₁] [Fintype V₂]
    (φ : H₁ ≃g H₂) (e : Sym2 V₁) :
    simpleEdgeSixCycleCount H₂ (Sym2.map φ e) = simpleEdgeSixCycleCount H₁ e := by
  classical
  rw [simpleEdgeSixCycleCount_eq_card_filter, simpleEdgeSixCycleCount_eq_card_filter]
  refine (Finset.card_bij (fun C _ ↦ simpleSixCycleIsoEquiv φ C) ?_ ?_ ?_).symm
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_map_of_mem _ hC.2⟩
  · intro C₁ _ C₂ _ h
    exact (simpleSixCycleIsoEquiv φ).injective h
  · intro C hC
    rw [Finset.mem_filter] at hC
    refine ⟨(simpleSixCycleIsoEquiv φ).symm C, ?_,
      (simpleSixCycleIsoEquiv φ).apply_symm_apply C⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmem := hC.2
    rw [← (simpleSixCycleIsoEquiv φ).apply_symm_apply C, coe_simpleSixCycleIsoEquiv,
      Finset.mem_map] at hmem
    obtain ⟨e₀, he₀, heq⟩ := hmem
    exact (Sym2.map.injective φ.injective heq) ▸ he₀

/-- Explicit `6`-edge finset of an alternating `6`-cycle on `P ⊕ L`. -/
def sixCycleSet {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L) : Finset (Sym2 (P ⊕ L)) :=
  {s(Sum.inl p₁, Sum.inr l₁), s(Sum.inr l₁, Sum.inl p₂), s(Sum.inl p₂, Sum.inr l₂),
   s(Sum.inr l₂, Sum.inl p₃), s(Sum.inl p₃, Sum.inr l₃), s(Sum.inr l₃, Sum.inl p₁)}

/-- Membership characterization for `sixCycleSet`. -/
@[simp, grind =] lemma mem_sixCycleSet {P L : Type*} [DecidableEq P] [DecidableEq L]
    {p₁ p₂ p₃ : P} {l₁ l₂ l₃ : L} {e : Sym2 (P ⊕ L)} :
    e ∈ sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ ↔
      e = s(Sum.inl p₁, Sum.inr l₁) ∨ e = s(Sum.inr l₁, Sum.inl p₂) ∨
      e = s(Sum.inl p₂, Sum.inr l₂) ∨ e = s(Sum.inr l₂, Sum.inl p₃) ∨
      e = s(Sum.inl p₃, Sum.inr l₃) ∨ e = s(Sum.inr l₃, Sum.inl p₁) := by
  simp [sixCycleSet]

private lemma sixCycleSet_rot {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L) :
    sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ = sixCycleSet p₂ p₃ p₁ l₂ l₃ l₁ := by
  ext e; simp only [sixCycleSet, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma sixCycleSet_rev {P L : Type*} [DecidableEq P] [DecidableEq L]
    (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L) :
    sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ = sixCycleSet p₂ p₁ p₃ l₁ l₃ l₂ := by
  ext e
  simp only [sixCycleSet, Finset.mem_insert, Finset.mem_singleton,
    Sym2.eq_swap (a := Sum.inl p₁) (b := Sum.inr l₁),
    Sym2.eq_swap (a := Sum.inr l₁) (b := Sum.inl p₂),
    Sym2.eq_swap (a := Sum.inl p₂) (b := Sum.inr l₂),
    Sym2.eq_swap (a := Sum.inr l₂) (b := Sum.inl p₃),
    Sym2.eq_swap (a := Sum.inl p₃) (b := Sum.inr l₃),
    Sym2.eq_swap (a := Sum.inr l₃) (b := Sum.inl p₁)]
  tauto

/-- `sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃` is the edge set of a `6`-cycle in `H`. -/
lemma sixCycleSet_isSimpleSixCycleEdges {P L : Type*}
    [DecidableEq P] [DecidableEq L] {H : SimpleGraph (P ⊕ L)}
    {p₁ p₂ p₃ : P} {l₁ l₂ l₃ : L}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₁₁ : H.Adj (Sum.inl p₁) (Sum.inr l₁)) (h₂₁ : H.Adj (Sum.inr l₁) (Sum.inl p₂))
    (h₂₂ : H.Adj (Sum.inl p₂) (Sum.inr l₂)) (h₃₂ : H.Adj (Sum.inr l₂) (Sum.inl p₃))
    (h₃₃ : H.Adj (Sum.inl p₃) (Sum.inr l₃)) (h₁₃ : H.Adj (Sum.inr l₃) (Sum.inl p₁)) :
    IsSimpleSixCycleEdges H (sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃) := by
  let w : H.Walk (Sum.inl p₁) (Sum.inl p₁) :=
    .cons h₁₁ (.cons h₂₁ (.cons h₂₂ (.cons h₃₂ (.cons h₃₃ (.cons h₁₃ .nil)))))
  have hsup : w.tail.support.Nodup := by
    change ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁] :
      List (P ⊕ L)).Nodup
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, or_false, false_or, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hl₁₂, hl₁₃⟩, ⟨hp₂₃, hp₁₂.symm⟩, hl₂₃, hp₁₃.symm⟩
  have hcyc : w.IsCycle :=
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨SimpleGraph.Walk.IsPath.mk' hsup, by simp [w]⟩
  exact ⟨Sum.inl p₁, w, hcyc, rfl,
    fun e ↦ by
      simp only [w, sixCycleSet, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]⟩

/-- Decomposes any `6`-cycle walk in a bipartite graph on `P ⊕ L` into `sixCycleSet`. -/
lemma exists_sixCycleSet_of_bipartite_walk {P L : Type*}
    [DecidableEq P] [DecidableEq L] {H : SimpleGraph (P ⊕ L)}
    (hLL : ∀ x y : P, ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hRR : ∀ x y : L, ¬ H.Adj (Sum.inr x) (Sum.inr y))
    {u : P ⊕ L} {w : H.Walk u u} (hw : w.IsCycle) (hlen : w.length = 6) :
    ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      H.Adj (Sum.inl p₁) (Sum.inr l₁) ∧ H.Adj (Sum.inr l₁) (Sum.inl p₂) ∧
      H.Adj (Sum.inl p₂) (Sum.inr l₂) ∧ H.Adj (Sum.inr l₂) (Sum.inl p₃) ∧
      H.Adj (Sum.inl p₃) (Sum.inr l₃) ∧ H.Adj (Sum.inr l₃) (Sum.inl p₁) ∧
      ∀ e : Sym2 (P ⊕ L), e ∈ w.edges ↔ e ∈ sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ := by
  have hsup := hw.support_nodup
  rcases u with p₁ | l₁
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    rename_i v₁ v₂ v₃ v₄ v₅
    rcases v₁ with _ | l₁; · exact absurd h₁ (hLL _ _)
    rcases v₂ with p₂ | _
    · rcases v₃ with _ | l₂; · exact absurd h₃ (hLL _ _)
      rcases v₄ with p₃ | _
      · rcases v₅ with _ | l₃; · exact absurd h₅ (hLL _ _)
        have hnd : ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁] :
            List (P ⊕ L)).Nodup := hsup
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq, or_false, false_or, not_or, not_false_eq_true, List.nodup_nil,
          and_true] at hnd
        refine ⟨p₁, p₂, p₃, l₁, l₂, l₃, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.2, hnd.2.1.1,
          hnd.1.1, hnd.1.2, hnd.2.2.1, h₁, h₂, h₃, h₄, h₅, h₆, fun e ↦ ?_⟩
        simp only [sixCycleSet, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
      · exact absurd h₄ (hRR _ _)
    · exact absurd h₂ (hRR _ _)
  · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    rename_i v₁ v₂ v₃ v₄ v₅
    rcases v₁ with p₂ | _
    · rcases v₂ with _ | l₂; · exact absurd h₂ (hLL _ _)
      rcases v₃ with p₃ | _
      · rcases v₄ with _ | l₃; · exact absurd h₄ (hLL _ _)
        rcases v₅ with p₁ | _
        · have hnd : ([Sum.inl p₂, Sum.inr l₂, Sum.inl p₃, Sum.inr l₃, Sum.inl p₁, Sum.inr l₁] :
              List (P ⊕ L)).Nodup := hsup
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq,
            Sum.inl.injEq, reduceCtorEq, or_false, false_or, not_or, not_false_eq_true,
            List.nodup_nil, and_true] at hnd
          refine ⟨p₁, p₂, p₃, l₁, l₂, l₃, Ne.symm hnd.1.2, Ne.symm hnd.2.2.1, hnd.1.1,
            Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.2, hnd.2.1.1, h₆, h₁, h₂, h₃, h₄, h₅, fun e ↦ ?_⟩
          simp only [sixCycleSet, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_cons, List.mem_nil_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
          tauto
        · exact absurd h₅ (hRR _ _)
      · exact absurd h₃ (hRR _ _)
    · exact absurd h₁ (hRR _ _)

/-- Normalizes any `LeviSixCycle` containing `s(Sum.inl a, Sum.inr b)` to start at `(a, b)`. -/
lemma exists_sixCycleSet_of_mem {P L : Type*} [Membership P L]
    [DecidableEq P] [DecidableEq L] {a : P} {b : L} {C : LeviSixCycle P L}
    (hmem : s(Sum.inl a, Sum.inr b) ∈ C.1) :
    ∃ (p q : P) (l m : L),
      a ≠ p ∧ a ≠ q ∧ p ≠ q ∧ b ≠ l ∧ b ≠ m ∧ l ≠ m ∧
      a ∈ b ∧ p ∈ b ∧ p ∈ m ∧ q ∈ m ∧ q ∈ l ∧ a ∈ l ∧
      C.1 = sixCycleSet a p q b m l := by
  obtain ⟨u, w, hw, hlen, hE⟩ := (isLeviSixCycleEdges_iff P L).mp C.2
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hwE⟩ :=
    exists_sixCycleSet_of_bipartite_walk
      (fun _ _ ↦ Configuration.not_leviGraph_adj_inl_inl)
      (fun _ _ ↦ Configuration.not_leviGraph_adj_inr_inr) hw hlen
  have hC : C.1 = sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ := by ext e; rw [hE, hwE]
  have hhead : ∀ {x₁ x₂ x₃ : P} {y₁ y₂ y₃ : L},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      x₁ ∈ y₁ → x₂ ∈ y₁ → x₂ ∈ y₂ → x₃ ∈ y₂ → x₃ ∈ y₃ → x₁ ∈ y₃ →
      C.1 = sixCycleSet x₁ x₂ x₃ y₁ y₂ y₃ →
      s(Sum.inl a, Sum.inr b) = s(Sum.inl x₁, Sum.inr y₁) →
      ∃ (p q : P) (l m : L),
        a ≠ p ∧ a ≠ q ∧ p ≠ q ∧ b ≠ l ∧ b ≠ m ∧ l ≠ m ∧
        a ∈ b ∧ p ∈ b ∧ p ∈ m ∧ q ∈ m ∧ q ∈ l ∧ a ∈ l ∧
        C.1 = sixCycleSet a p q b m l := by
    intro x₁ x₂ x₃ y₁ y₂ y₃ hx₁₂ hx₁₃ hx₂₃ hy₁₂ hy₁₃ hy₂₃ k₁₁ k₂₁ k₂₂ k₃₂ k₃₃ k₁₃ hCx heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, _⟩
    · obtain rfl := Sum.inl.inj ha; obtain rfl := Sum.inr.inj hb
      exact ⟨x₂, x₃, y₃, y₂, hx₁₂, hx₁₃, hx₂₃, hy₁₃, hy₁₂, hy₂₃.symm,
        k₁₁, k₂₁, k₂₂, k₃₂, k₃₃, k₁₃, hCx⟩
    · exact absurd ha Sum.inl_ne_inr
  have hm := hC ▸ hmem
  simp only [sixCycleSet, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h
  · exact hhead hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃ hC h
  · exact hhead hp₁₂.symm hp₂₃ hp₁₃ hl₁₃ hl₁₂ hl₂₃.symm h₂₁ h₁₁ h₁₃ h₃₃ h₃₂ h₂₂
      (hC.trans (sixCycleSet_rev _ _ _ _ _ _)) (h.trans Sym2.eq_swap)
  · exact hhead hp₂₃ hp₁₂.symm hp₁₃.symm hl₂₃ hl₁₂.symm hl₁₃.symm h₂₂ h₃₂ h₃₃ h₁₃ h₁₁ h₂₁
      (hC.trans (sixCycleSet_rot _ _ _ _ _ _)) h
  · exact hhead hp₂₃.symm hp₁₃.symm hp₁₂.symm hl₁₂.symm hl₂₃ hl₁₃ h₃₂ h₂₂ h₂₁ h₁₁ h₁₃ h₃₃
      (hC.trans ((sixCycleSet_rot _ _ _ _ _ _).trans (sixCycleSet_rev _ _ _ _ _ _)))
      (h.trans Sym2.eq_swap)
  · exact hhead hp₁₃.symm hp₂₃.symm hp₁₂ hl₁₃.symm hl₂₃.symm hl₁₂ h₃₃ h₁₃ h₁₁ h₂₁ h₂₂ h₃₂
      (hC.trans ((sixCycleSet_rot _ _ _ _ _ _).trans (sixCycleSet_rot _ _ _ _ _ _))) h
  · exact hhead hp₁₃ hp₁₂ hp₂₃.symm hl₂₃.symm hl₁₃.symm hl₁₂.symm h₁₃ h₃₃ h₃₂ h₂₂ h₂₁ h₁₁
      (hC.trans ((sixCycleSet_rot _ _ _ _ _ _).trans
        ((sixCycleSet_rot _ _ _ _ _ _).trans (sixCycleSet_rev _ _ _ _ _ _))))
      (h.trans Sym2.eq_swap)

end WalkAndSixCycleHelpers

section EdgeDeletedHeawood

/-- The `14`-vertex edge-deleted Heawood graph on `ZMod 7 ⊕ ZMod 7`, obtained from the Levi
incidence graph of `(ZMod 7, Configuration.FanoCyclicLine)` by deleting the edge between
`Sum.inl 0` and `Sum.inr 0`. -/
@[expose] def edhGraph : SimpleGraph (ZMod 7 ⊕ ZMod 7) where
  Adj
    | Sum.inl p, Sum.inr l => p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)
    | Sum.inr l, Sum.inl p => p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Definitional unfolding of adjacency in `edhGraph`. -/
lemma edhGraph_def :
    edhGraph.Adj = fun u v ↦ match u, v with
      | Sum.inl p, Sum.inr l => p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)
      | Sum.inr l, Sum.inl p => p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)
      | _, _ => False := rfl

/-- Adjacency of `Sum.inl p` and `Sum.inr l` in `edhGraph`. -/
@[simp, grind =] lemma edhGraph_adj_inl_inr {p l : ZMod 7} :
    edhGraph.Adj (Sum.inl p) (Sum.inr l) ↔
      p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0) := Iff.rfl

/-- Adjacency of `Sum.inr l` and `Sum.inl p` in `edhGraph`. -/
@[simp, grind =] lemma edhGraph_adj_inr_inl {l p : ZMod 7} :
    edhGraph.Adj (Sum.inr l) (Sum.inl p) ↔
      p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0) := Iff.rfl

/-- No two `Sum.inl` vertices are adjacent in `edhGraph`. -/
@[simp] lemma not_edhGraph_adj_inl_inl {p₁ p₂ : ZMod 7} :
    ¬ edhGraph.Adj (Sum.inl p₁) (Sum.inl p₂) := id

/-- No two `Sum.inr` vertices are adjacent in `edhGraph`. -/
@[simp] lemma not_edhGraph_adj_inr_inr {l₁ l₂ : ZMod 7} :
    ¬ edhGraph.Adj (Sum.inr l₁) (Sum.inr l₂) := id

/-- Decidable adjacency on `edhGraph`. -/
instance instDecidableRelEdhGraphAdj : DecidableRel edhGraph.Adj
  | Sum.inl p, Sum.inr l =>
      inferInstanceAs (Decidable (p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)))
  | Sum.inr l, Sum.inl p =>
      inferInstanceAs (Decidable (p - l ∈ ({0, 1, 3} : Finset (ZMod 7)) ∧ ¬ (p = 0 ∧ l = 0)))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Canonical `Bool`-bicoloring of `edhGraph`. -/
@[expose] def edhGraphColoring : edhGraph.Coloring Bool :=
  SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) fun {u v} hadj ↦ by
    cases u <;> cases v <;> simp_all

/-- Color of `Sum.inl p` under `edhGraphColoring`. -/
@[simp, grind =] lemma edhGraphColoring_apply_inl (p : ZMod 7) :
    edhGraphColoring (Sum.inl p) = false := rfl

/-- Color of `Sum.inr l` under `edhGraphColoring`. -/
@[simp, grind =] lemma edhGraphColoring_apply_inr (l : ZMod 7) :
    edhGraphColoring (Sum.inr l) = true := rfl

private lemma edhGraph_reach_all :
    ∀ u : ZMod 7 ⊕ ZMod 7, edhGraph.Reachable (Sum.inl 0) u := by
  have hadj06 : edhGraph.Adj (Sum.inl 0) (Sum.inr 6) := by decide
  have hadj66 : edhGraph.Adj (Sum.inr 6) (Sum.inl 6) := by decide
  have hadj65 : edhGraph.Adj (Sum.inl 6) (Sum.inr 5) := by decide
  have hadj55 : edhGraph.Adj (Sum.inr 5) (Sum.inl 5) := by decide
  have hadj54 : edhGraph.Adj (Sum.inl 5) (Sum.inr 4) := by decide
  have hadj44 : edhGraph.Adj (Sum.inr 4) (Sum.inl 4) := by decide
  have hadj43 : edhGraph.Adj (Sum.inl 4) (Sum.inr 3) := by decide
  have hadj33 : edhGraph.Adj (Sum.inr 3) (Sum.inl 3) := by decide
  have hadj32 : edhGraph.Adj (Sum.inl 3) (Sum.inr 2) := by decide
  have hadj22 : edhGraph.Adj (Sum.inr 2) (Sum.inl 2) := by decide
  have hadj21 : edhGraph.Adj (Sum.inl 2) (Sum.inr 1) := by decide
  have hadj11 : edhGraph.Adj (Sum.inr 1) (Sum.inl 1) := by decide
  have hadj10 : edhGraph.Adj (Sum.inl 1) (Sum.inr 0) := by decide
  have hr6L := hadj06.reachable
  have hr6P := hr6L.trans hadj66.reachable
  have hr5L := hr6P.trans hadj65.reachable
  have hr5P := hr5L.trans hadj55.reachable
  have hr4L := hr5P.trans hadj54.reachable
  have hr4P := hr4L.trans hadj44.reachable
  have hr3L := hr4P.trans hadj43.reachable
  have hr3P := hr3L.trans hadj33.reachable
  have hr2L := hr3P.trans hadj32.reachable
  have hr2P := hr2L.trans hadj22.reachable
  have hr1L := hr2P.trans hadj21.reachable
  have hr1P := hr1L.trans hadj11.reachable
  have hr0L := hr1P.trans hadj10.reachable
  rintro (p | l)
  · fin_cases p <;> first | exact SimpleGraph.Reachable.refl _ | assumption
  · fin_cases l <;> assumption

/-- `edhGraph` is connected. -/
theorem edhGraph_connected : edhGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨Sum.inl 0, edhGraph_reach_all⟩

/-- `edhGraph` has `20` edges. -/
theorem card_edgeFinset_edhGraph : edhGraph.edgeFinset.card = 20 := by decide

/-- `Sum.inl 0` has degree `2` in `edhGraph`. -/
lemma degree_edhGraph_inl_zero : edhGraph.degree (Sum.inl 0) = 2 := by decide

/-- `Sum.inr 0` has degree `2` in `edhGraph`. -/
lemma degree_edhGraph_inr_zero : edhGraph.degree (Sum.inr 0) = 2 := by decide

/-- Every vertex of `edhGraph` other than `Sum.inl 0` and `Sum.inr 0` has degree `3`. -/
lemma degree_edhGraph_of_ne {w : ZMod 7 ⊕ ZMod 7}
    (h1 : w ≠ Sum.inl 0) (h2 : w ≠ Sum.inr 0) : edhGraph.degree w = 3 := by
  have hall : ∀ u : ZMod 7 ⊕ ZMod 7,
      u = Sum.inl 0 ∨ u = Sum.inr 0 ∨ edhGraph.degree u = 3 := by decide
  rcases hall w with rfl | rfl | h
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact h

/-- Every walk in `edhGraph` between its two degree-`2` vertices `Sum.inl 0` and `Sum.inr 0` has
length at least `5`. -/
theorem edhGraph_walk_length_ge_five (w : edhGraph.Walk (Sum.inl 0) (Sum.inr 0)) :
    5 ≤ w.length := by
  rcases (edhGraphColoring.odd_length_iff_not_congr w).mpr (by decide) with ⟨k, hk⟩
  have hne1 : w.length ≠ 1 := fun h1 ↦ by
    have hadj := w.adj_of_length_eq_one h1; revert hadj; decide
  have hne3 : w.length ≠ 3 := fun h3 ↦ by
    rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩ <;> simp at h3
    rename_i z₁ z₂
    have hex : ∃ a b : ZMod 7 ⊕ ZMod 7,
        edhGraph.Adj (Sum.inl 0) a ∧ edhGraph.Adj a b ∧ edhGraph.Adj b (Sum.inr 0) :=
      ⟨z₁, z₂, h₁, h₂, h₃⟩
    revert hex; decide
  omega

private lemma edhGraph_partialLinear {p₁ p₂ l₁ l₂ : ZMod 7}
    (h11 : edhGraph.Adj (Sum.inl p₁) (Sum.inr l₁))
    (h21 : edhGraph.Adj (Sum.inl p₂) (Sum.inr l₁))
    (h12 : edhGraph.Adj (Sum.inl p₁) (Sum.inr l₂))
    (h22 : edhGraph.Adj (Sum.inl p₂) (Sum.inr l₂)) : p₁ = p₂ ∨ l₁ = l₂ := by
  revert p₁ p₂ l₁ l₂ h11 h21 h12 h22; decide

/-- Every cycle walk in `edhGraph` has length at least `6`. -/
theorem forall_isCycle_edhGraph_length_ge_six {u : ZMod 7 ⊕ ZMod 7}
    {w : edhGraph.Walk u u} (hw : w.IsCycle) : 6 ≤ w.length := by
  have hge3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨k, hk⟩ := (edhGraphColoring.even_length_iff_congr w).mpr Iff.rfl
  have hne4 : w.length ≠ 4 := fun h4 ↦ by
    have hsup := hw.support_nodup
    rcases u with p₁ | l₁
    · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄', _ | _⟩⟩⟩⟩ <;> simp at h4
      rename_i v₁ v₂ v₃
      rcases v₁ with _ | l₁; · exact not_edhGraph_adj_inl_inl h₁
      rcases v₂ with p₂ | _
      · rcases v₃ with _ | l₂; · exact not_edhGraph_adj_inl_inl h₃
        have hnd : ([Sum.inr l₁, Sum.inl p₂, Sum.inr l₂, Sum.inl p₁] :
            List (ZMod 7 ⊕ ZMod 7)).Nodup := hsup
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq,
          Sum.inl.injEq, reduceCtorEq, or_false, false_or, not_false_eq_true,
          List.nodup_nil, and_true] at hnd
        exact (edhGraph_partialLinear h₁ h₂ h₄' h₃).elim
          (fun hp ↦ hnd.2 hp.symm) hnd.1
      · exact not_edhGraph_adj_inr_inr h₂
    · rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄', _ | _⟩⟩⟩⟩ <;> simp at h4
      rename_i v₁ v₂ v₃
      rcases v₁ with p₁ | _
      · rcases v₂ with _ | l₂; · exact not_edhGraph_adj_inl_inl h₂
        rcases v₃ with p₂ | _
        · have hnd : ([Sum.inl p₁, Sum.inr l₂, Sum.inl p₂, Sum.inr l₁] :
              List (ZMod 7 ⊕ ZMod 7)).Nodup := hsup
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, Sum.inr.injEq,
            Sum.inl.injEq, reduceCtorEq, or_false, false_or, not_false_eq_true,
            List.nodup_nil, and_true] at hnd
          exact (edhGraph_partialLinear h₁ h₄' h₂ h₃).elim hnd.1
            (fun hl ↦ hnd.2 hl.symm)
        · exact not_edhGraph_adj_inr_inr h₃
      · exact not_edhGraph_adj_inr_inr h₁
  omega

/-- `edhGraph` has extended girth at least `6`. -/
theorem six_le_egirth_edhGraph : 6 ≤ edhGraph.egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hw ↦ by exact_mod_cast forall_isCycle_edhGraph_length_ge_six hw

private def edhTriPred (T : Finset (ZMod 7)) : Bool :=
  decide (T.card = 3 ∧ (¬ ∃ p : ZMod 7, ∀ l ∈ T, edhGraph.Adj (Sum.inl p) (Sum.inr l)) ∧
    ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁ ≠ l₂ →
      ∃ p : ZMod 7, edhGraph.Adj (Sum.inl p) (Sum.inr l₁) ∧
        edhGraph.Adj (Sum.inl p) (Sum.inr l₂))

private def edhTriangles : Finset (Finset (ZMod 7)) :=
  ((Finset.univ : Finset (ZMod 7)).powersetCard 3).filter fun T ↦ edhTriPred T

private def edhFlagInTri (T : Finset (ZMod 7)) (p l : ZMod 7) : Bool :=
  decide (l ∈ T ∧ edhGraph.Adj (Sum.inl p) (Sum.inr l) ∧
    ∃ l' ∈ T, l' ≠ l ∧ edhGraph.Adj (Sum.inl p) (Sum.inr l'))

private def edhSixCycleOfTri (T : Finset (ZMod 7)) : Finset (Sym2 (ZMod 7 ⊕ ZMod 7)) :=
  ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter fun pl ↦ edhFlagInTri T pl.1 pl.2).image
    fun pl ↦ s(Sum.inl pl.1, Sum.inr pl.2)

private def edhEdgeLines (e : Sym2 (ZMod 7 ⊕ ZMod 7)) : Finset (ZMod 7) :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl _, Sum.inr l => {l}
    | Sum.inr l, Sum.inl _ => {l}
    | _, _ => ∅, fun x y ↦ by cases x <;> cases y <;> rfl⟩ e

private lemma card_edhTriangles : edhTriangles.card = 20 := by decide

private lemma four_le_card_edhTriangles_filter : ∀ p l : ZMod 7,
    edhGraph.Adj (Sum.inl p) (Sum.inr l) →
    4 ≤ (edhTriangles.filter fun T ↦ edhFlagInTri T p l).card := by decide

private lemma sum_card_edhTriangles_filter :
    (∑ pl ∈ (Finset.univ : Finset (ZMod 7 × ZMod 7)).filter
      (fun pl ↦ edhGraph.Adj (Sum.inl pl.1) (Sum.inr pl.2)),
      (edhTriangles.filter fun T ↦ edhFlagInTri T pl.1 pl.2).card) = 120 := by decide

private lemma biUnion_edhEdgeLines_sixCycleSet (p₁ p₂ p₃ l₁ l₂ l₃ : ZMod 7) :
    (sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃).biUnion edhEdgeLines = {l₁, l₂, l₃} := by
  ext l
  simp only [sixCycleSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, hl⟩
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [edhEdgeLines]
  · rintro (rfl | rfl | rfl)
    · exact ⟨s(Sum.inl p₁, Sum.inr l), Or.inl rfl, by simp [edhEdgeLines]⟩
    · exact ⟨s(Sum.inl p₂, Sum.inr l), Or.inr (Or.inr (Or.inl rfl)), by simp [edhEdgeLines]⟩
    · exact ⟨s(Sum.inl p₃, Sum.inr l), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        by simp [edhEdgeLines]⟩

private lemma edhSixCycleOfTri_eq_sixCycleSet {p₁ p₂ p₃ l₁ l₂ l₃ : ZMod 7}
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃) (hl₂₃ : l₂ ≠ l₃)
    (h₁₁ : edhGraph.Adj (Sum.inl p₁) (Sum.inr l₁))
    (h₂₁ : edhGraph.Adj (Sum.inl p₂) (Sum.inr l₁))
    (h₂₂ : edhGraph.Adj (Sum.inl p₂) (Sum.inr l₂))
    (h₃₂ : edhGraph.Adj (Sum.inl p₃) (Sum.inr l₂))
    (h₃₃ : edhGraph.Adj (Sum.inl p₃) (Sum.inr l₃))
    (h₁₃ : edhGraph.Adj (Sum.inl p₁) (Sum.inr l₃)) :
    edhSixCycleOfTri {l₁, l₂, l₃} = sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ := by
  ext e
  simp only [edhSixCycleOfTri, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    edhFlagInTri, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton, sixCycleSet]
  constructor
  · rintro ⟨⟨p, l⟩, ⟨hlT, hpl, l', hl'T, hl'ne, hpl'⟩, heq⟩
    dsimp only at hlT hpl hl'ne hpl' heq
    subst heq
    rcases hlT with rfl | rfl | rfl <;> rcases hl'T with rfl | rfl | rfl
    · exact absurd rfl hl'ne
    · obtain rfl := (edhGraph_partialLinear hpl h₂₁ hpl' h₂₂).resolve_right hl₁₂
      exact Or.inr (Or.inl Sym2.eq_swap)
    · obtain rfl := (edhGraph_partialLinear hpl h₁₁ hpl' h₁₃).resolve_right hl₁₃
      exact Or.inl rfl
    · obtain rfl := (edhGraph_partialLinear hpl' h₂₁ hpl h₂₂).resolve_right hl₁₂
      exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd rfl hl'ne
    · obtain rfl := (edhGraph_partialLinear hpl h₃₂ hpl' h₃₃).resolve_right hl₂₃
      exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · obtain rfl := (edhGraph_partialLinear hpl' h₁₁ hpl h₁₃).resolve_right hl₁₃
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    · obtain rfl := (edhGraph_partialLinear hpl' h₃₂ hpl h₃₃).resolve_right hl₂₃
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd rfl hl'ne
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(p₁, l₁), ⟨Or.inl rfl, h₁₁, l₃, Or.inr (Or.inr rfl), hl₁₃.symm, h₁₃⟩, rfl⟩
    · exact ⟨(p₂, l₁), ⟨Or.inl rfl, h₂₁, l₂, Or.inr (Or.inl rfl), hl₁₂.symm, h₂₂⟩,
        Sym2.eq_swap⟩
    · exact ⟨(p₂, l₂), ⟨Or.inr (Or.inl rfl), h₂₂, l₁, Or.inl rfl, hl₁₂, h₂₁⟩, rfl⟩
    · exact ⟨(p₃, l₂), ⟨Or.inr (Or.inl rfl), h₃₂, l₃, Or.inr (Or.inr rfl), hl₂₃.symm, h₃₃⟩,
        Sym2.eq_swap⟩
    · exact ⟨(p₃, l₃), ⟨Or.inr (Or.inr rfl), h₃₃, l₂, Or.inr (Or.inl rfl), hl₂₃, h₃₂⟩, rfl⟩
    · exact ⟨(p₁, l₃), ⟨Or.inr (Or.inr rfl), h₁₃, l₁, Or.inl rfl, hl₁₃, h₁₁⟩, Sym2.eq_swap⟩

private lemma exists_witness_of_mem_edhTriangles {T : Finset (ZMod 7)} (hT : T ∈ edhTriangles) :
    ∃ p₁ p₂ p₃ l₁ l₂ l₃ : ZMod 7,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      edhGraph.Adj (Sum.inl p₁) (Sum.inr l₁) ∧ edhGraph.Adj (Sum.inl p₂) (Sum.inr l₁) ∧
      edhGraph.Adj (Sum.inl p₂) (Sum.inr l₂) ∧ edhGraph.Adj (Sum.inl p₃) (Sum.inr l₂) ∧
      edhGraph.Adj (Sum.inl p₃) (Sum.inr l₃) ∧ edhGraph.Adj (Sum.inl p₁) (Sum.inr l₃) ∧
      T = {l₁, l₂, l₃} := by
  have hpred := of_decide_eq_true (Finset.mem_filter.mp hT).2
  obtain ⟨l₁, l₂, l₃, hl₁₂, hl₁₃, hl₂₃, rfl⟩ := Finset.card_eq_three.mp hpred.1
  have hpair := hpred.2.2
  obtain ⟨p₂, h₂₁, h₂₂⟩ := hpair l₁ (Finset.mem_insert_self _ _)
    l₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hl₁₂
  obtain ⟨p₃, h₃₂, h₃₃⟩ := hpair l₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    l₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hl₂₃
  obtain ⟨p₁, h₁₁, h₁₃⟩ := hpair l₁ (Finset.mem_insert_self _ _)
    l₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hl₁₃
  have hnc : ∀ p : ZMod 7, ¬ (edhGraph.Adj (Sum.inl p) (Sum.inr l₁) ∧
      edhGraph.Adj (Sum.inl p) (Sum.inr l₂) ∧ edhGraph.Adj (Sum.inl p) (Sum.inr l₃)) := by
    intro p ⟨k1, k2, k3⟩
    refine hpred.2.1 ⟨p, fun l hl ↦ ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact k1
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact k2
      · rw [Finset.mem_singleton.mp hl]; exact k3
  exact ⟨p₁, p₂, p₃, l₁, l₂, l₃,
    fun h ↦ hnc p₁ ⟨h₁₁, h ▸ h₂₂, h₁₃⟩, fun h ↦ hnc p₁ ⟨h₁₁, h ▸ h₃₂, h₁₃⟩,
    fun h ↦ hnc p₂ ⟨h₂₁, h₂₂, h ▸ h₃₃⟩, hl₁₂, hl₁₃, hl₂₃,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, rfl⟩

private lemma biUnion_edhEdgeLines_mem_edhTriangles (C : SimpleSixCycle edhGraph) :
    C.1.biUnion edhEdgeLines ∈ edhTriangles := by
  obtain ⟨_, w, hw, hlen, hE⟩ := C.2
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, _, _, hl₁₂, hl₁₃, hl₂₃,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hwE⟩ :=
    exists_sixCycleSet_of_bipartite_walk
      (fun _ _ ↦ not_edhGraph_adj_inl_inl) (fun _ _ ↦ not_edhGraph_adj_inr_inr) hw hlen
  have hC : C.1 = sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ := by ext e; rw [hE, hwE]
  have hT3 : (C.1.biUnion edhEdgeLines).card = 3 := by
    rw [hC, biUnion_edhEdgeLines_sixCycleSet, Finset.card_insert_of_notMem,
      Finset.card_pair hl₂₃]
    simp [hl₁₂, hl₁₃]
  have hnc : ¬ ∃ p : ZMod 7, ∀ l ∈ C.1.biUnion edhEdgeLines,
      edhGraph.Adj (Sum.inl p) (Sum.inr l) := by
    rintro ⟨p, hp⟩
    rw [hC, biUnion_edhEdgeLines_sixCycleSet] at hp
    have h1 := hp l₁ (Finset.mem_insert_self _ _)
    have h2 := hp l₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h3 := hp l₃
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact hp₁₂ ((edhGraph_partialLinear h1 h₁₁ h3 h₁₃).resolve_right hl₁₃ |>.symm.trans
      ((edhGraph_partialLinear h1 h₂₁ h2 h₂₂).resolve_right hl₁₂))
  have hpair : ∀ x ∈ C.1.biUnion edhEdgeLines, ∀ y ∈ C.1.biUnion edhEdgeLines, x ≠ y →
      ∃ p : ZMod 7, edhGraph.Adj (Sum.inl p) (Sum.inr x) ∧
        edhGraph.Adj (Sum.inl p) (Sum.inr y) := by
    intro x hx y hy hxy
    rw [hC, biUnion_edhEdgeLines_sixCycleSet] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨p₂, h₂₁, h₂₂⟩
    · exact ⟨p₁, h₁₁, h₁₃⟩
    · exact ⟨p₂, h₂₂, h₂₁⟩
    · exact absurd rfl hxy
    · exact ⟨p₃, h₃₂, h₃₃⟩
    · exact ⟨p₁, h₁₃, h₁₁⟩
    · exact ⟨p₃, h₃₃, h₃₂⟩
    · exact absurd rfl hxy
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3⟩, decide_eq_true ⟨hT3, hnc, hpair⟩⟩

private lemma edhSixCycleOfTri_isSimpleSixCycleEdges {T : Finset (ZMod 7)}
    (hT : T ∈ edhTriangles) :
    IsSimpleSixCycleEdges edhGraph (edhSixCycleOfTri T) := by
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
    h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hTeq⟩ := exists_witness_of_mem_edhTriangles hT
  rw [hTeq, edhSixCycleOfTri_eq_sixCycleSet hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃
    h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃]
  exact sixCycleSet_isSimpleSixCycleEdges hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃
    h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃

private def edhSixCycleEquivTriangles :
    SimpleSixCycle edhGraph ≃ {T : Finset (ZMod 7) // T ∈ edhTriangles} where
  toFun C := ⟨C.1.biUnion edhEdgeLines, biUnion_edhEdgeLines_mem_edhTriangles C⟩
  invFun T := ⟨edhSixCycleOfTri T.1, edhSixCycleOfTri_isSimpleSixCycleEdges T.2⟩
  left_inv C := by
    apply Subtype.ext
    obtain ⟨_, w, hw, hlen, hE⟩ := C.2
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hwE⟩ :=
      exists_sixCycleSet_of_bipartite_walk
        (fun _ _ ↦ not_edhGraph_adj_inl_inl) (fun _ _ ↦ not_edhGraph_adj_inr_inr) hw hlen
    have hC : C.1 = sixCycleSet p₁ p₂ p₃ l₁ l₂ l₃ := by ext e; rw [hE, hwE]
    dsimp only
    rw [hC, biUnion_edhEdgeLines_sixCycleSet,
      edhSixCycleOfTri_eq_sixCycleSet hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃
        h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃]
  right_inv T := by
    apply Subtype.ext
    obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp₁₂, hp₁₃, hp₂₃, hl₁₂, hl₁₃, hl₂₃,
      h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₁₃, hTeq⟩ := exists_witness_of_mem_edhTriangles T.2
    dsimp only
    rw [hTeq, edhSixCycleOfTri_eq_sixCycleSet hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃
      h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃, biUnion_edhEdgeLines_sixCycleSet]

/-- `edhGraph` contains exactly `20` unordered `6`-cycles. -/
theorem card_simpleSixCycle_edhGraph : Fintype.card (SimpleSixCycle edhGraph) = 20 := by
  rw [Fintype.card_congr edhSixCycleEquivTriangles, Fintype.card_coe, card_edhTriangles]

private lemma simpleEdgeSixCycleCount_edhGraph_eq {p l : ZMod 7} :
    simpleEdgeSixCycleCount edhGraph s(Sum.inl p, Sum.inr l) =
      (edhTriangles.filter fun T ↦ edhFlagInTri T p l).card := by
  rw [simpleEdgeSixCycleCount_eq_card_filter]
  refine Finset.card_bij (fun C _ ↦ (edhSixCycleEquivTriangles C).1) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC
    have hCeq : C.1 = edhSixCycleOfTri (edhSixCycleEquivTriangles C).1 :=
      congrArg Subtype.val (edhSixCycleEquivTriangles.left_inv C).symm
    have hmem := hC.2
    rw [hCeq] at hmem
    simp only [edhSixCycleOfTri, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hmem
    obtain ⟨⟨p', l'⟩, hfl, rfl, rfl⟩ := hmem
    exact Finset.mem_filter.mpr ⟨(edhSixCycleEquivTriangles C).2, hfl⟩
  · intro C₁ _ C₂ _ h
    exact edhSixCycleEquivTriangles.injective (Subtype.ext h)
  · intro T hT
    rw [Finset.mem_filter] at hT
    refine ⟨edhSixCycleEquivTriangles.symm ⟨T, hT.1⟩, ?_,
      congrArg Subtype.val (edhSixCycleEquivTriangles.apply_symm_apply ⟨T, hT.1⟩)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [edhSixCycleEquivTriangles, edhSixCycleOfTri]
    exact Finset.mem_image.mpr ⟨(p, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩, rfl⟩

/-- Every edge of `edhGraph` lies in at least `4` six-cycles. -/
lemma four_le_simpleEdgeSixCycleCount_edhGraph {e : Sym2 (ZMod 7 ⊕ ZMod 7)}
    (he : e ∈ edhGraph.edgeFinset) : 4 ≤ simpleEdgeSixCycleCount edhGraph e := by
  rw [SimpleGraph.mem_edgeFinset] at he
  refine Sym2.ind (fun u v (huv : edhGraph.Adj u v) ↦ ?_) e he
  rcases u with p | l <;> rcases v with q | m
  · exact absurd huv not_edhGraph_adj_inl_inl
  · rw [simpleEdgeSixCycleCount_edhGraph_eq]; exact four_le_card_edhTriangles_filter p m huv
  · rw [Sym2.eq_swap, simpleEdgeSixCycleCount_edhGraph_eq]
    exact four_le_card_edhTriangles_filter q l huv
  · exact absurd huv not_edhGraph_adj_inr_inr

/-- The sum of `simpleEdgeSixCycleCount edhGraph e` over all `20` edges of `edhGraph` is `120`. -/
lemma sum_simpleEdgeSixCycleCount_edhGraph :
    ∑ e ∈ edhGraph.edgeFinset, simpleEdgeSixCycleCount edhGraph e = 120 := by
  rw [← sum_card_edhTriangles_filter]
  refine (Finset.sum_bij (fun (pl : ZMod 7 × ZMod 7) _ ↦ s(Sum.inl pl.1, Sum.inr pl.2))
    ?_ ?_ ?_ ?_).symm
  · intro pl hpl; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hpl).2
  · rintro ⟨p₁, l₁⟩ _ ⟨p₂, l₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 Sum.inl_ne_inr
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind (fun u v (huv : edhGraph.Adj u v) ↦ ?_) e he
    rcases u with p | l <;> rcases v with q | m
    · exact absurd huv not_edhGraph_adj_inl_inl
    · exact ⟨(p, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
    · exact ⟨(q, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, Sym2.eq_swap⟩
    · exact absurd huv not_edhGraph_adj_inr_inr
  · intro pl _; exact simpleEdgeSixCycleCount_edhGraph_eq.symm

end EdgeDeletedHeawood

end Papers.arxiv_2108_06795

end
