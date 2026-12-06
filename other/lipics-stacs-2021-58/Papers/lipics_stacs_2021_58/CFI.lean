module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2021_58.GraphIso

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Linear-Sized SRC-I Refutations for CFI Graphs (Section 3)

This module formalizes Section 3 (Theorem 18) of Pascal Schweitzer and Constantin Seebach,
*Resolution with Symmetry Rule Applied to Linear Equations*
(STACS 2021, `doi:10.4230/LIPIcs.STACS.2021.58`), proving that for any finite simple graph `G`
with at least one edge `e₀`, the graph-isomorphism formula `F(X(G), X̃(G))` admits a linear-sized
SRC-I refutation (explicitly, of length at most `8 * |F(X(G), X̃(G))|`).

## Main results

* `Papers.lipics_stacs_2021_58.theorem_18`: linear-sized SRC-I refutation
  `F(X(G), X̃(G)) ⊢_{8 * |F(X(G), X̃(G))|}^{SRC-I} ⊥` (Theorem 18).
* `Papers.lipics_stacs_2021_58.theorem_18_triangle_witness`: unconditional non-degenerate
  witness instantiating Theorem 18 on `K₃`.
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL

/-! ### Spanning forest, subtrees, and fundamental Eulerian cycles -/

section SpanningForest

variable {V : Type*}

/-- A single-edge simple graph is acyclic. -/
private theorem isAcyclic_edge {u v : V} (huv : u ≠ v) :
    (SimpleGraph.edge u v).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
  intro e he
  have heq : e = s(u, v) := by
    have h : e = s(u, v) ∧ ¬ e.IsDiag := by simpa [SimpleGraph.edgeSet_edge, huv] using he
    exact h.1
  subst heq
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have hbot : (SimpleGraph.edge u v).deleteEdges {s(u, v)} = ⊥ := by
    ext x y
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj, Set.mem_singleton_iff,
      SimpleGraph.bot_adj, iff_false, not_and, not_not]
    rintro ⟨hxy, _⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have heq_uv : u = v := by
    rw [hbot] at p
    cases p with
    | nil => rfl
    | cons h _ => exact False.elim h
  exact huv heq_uv

/-- Adding an edge between two vertices in distinct connected components preserves acyclicity. -/
private theorem isAcyclic_sup_edge {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (hnot : ¬ T.Reachable u v) :
    (T ⊔ SimpleGraph.edge u v).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge] at hT ⊢
  intro e he
  rw [SimpleGraph.edgeSet_sup, Set.mem_union] at he
  rcases he with heT | heE
  · exact (hT heT).sup_edge_of_not_reachable_of_isBridge hnot heT
  · have heq : e = s(u, v) := by
      have h : e = s(u, v) ∧ ¬ e.IsDiag := by simpa [SimpleGraph.edgeSet_edge] using heE
      exact h.1
    subst heq
    rw [SimpleGraph.isBridge_sup_edge, SimpleGraph.isBridge_iff]
    intro hreach
    exact hnot (hreach.mono (SimpleGraph.deleteEdges_le {s(u, v)}))

/-- Every finite simple graph `G` with an edge `e₀ ∈ G.edgeFinset` admits a maximal acyclic
subgraph `T ≤ G` containing `e₀`, so every non-tree edge connects two `T`-reachable vertices. -/
private theorem exists_spanningForest_containing [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsAcyclic ∧ e₀ ∈ T.edgeSet ∧
      ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∉ T.edgeSet → T.Reachable u v := by
  classical
  let valid : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun H =>
      e₀ ∈ H ∧ (SimpleGraph.fromEdgeSet (H : Set (Sym2 V))).IsAcyclic
  have h0_mem : ({e₀} : Finset (Sym2 V)) ∈ valid := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 he₀),
      Finset.mem_singleton_self e₀, ?_⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he₀
      have hgraph : SimpleGraph.fromEdgeSet (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) =
          SimpleGraph.edge u v := by
        ext x y
        simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_singleton, Set.mem_singleton_iff,
          SimpleGraph.edge_adj, Sym2.eq_iff]
      rw [hgraph]
      exact isAcyclic_edge hadj.ne
  obtain ⟨Hmax, hHmax_mem, hHmax⟩ :=
    Finset.exists_max_image valid Finset.card ⟨{e₀}, h0_mem⟩
  obtain ⟨hHpow, he₀H, hHacyc⟩ := Finset.mem_filter.1 hHmax_mem
  have hHsub : Hmax ⊆ G.edgeFinset := Finset.mem_powerset.1 hHpow
  let T : SimpleGraph V := SimpleGraph.fromEdgeSet (Hmax : Set (Sym2 V))
  have hTle : T ≤ G := by
    rw [SimpleGraph.fromEdgeSet_le]
    intro e he
    exact SimpleGraph.mem_edgeFinset.1 (hHsub he.1)
  have he₀T : e₀ ∈ T.edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨he₀H, ?_⟩
    intro hdiag
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he₀) hdiag
  refine ⟨T, hTle, hHacyc, he₀T, ?_⟩
  intro u v huv hnotT
  by_contra hnotReach
  have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
  have heNotH : s(u, v) ∉ Hmax := by
    intro hmem
    apply hnotT
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hmem, by simp [huv.ne]⟩
  have hsup_eq : SimpleGraph.fromEdgeSet ((insert s(u, v) Hmax : Finset (Sym2 V)) : Set (Sym2 V)) =
      T ⊔ SimpleGraph.edge u v := by
    ext x y
    simp only [T, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, SimpleGraph.sup_adj, SimpleGraph.edge_adj, Sym2.eq_iff]
    constructor
    · rintro ⟨hmem | hmem, hne⟩
      · exact Or.inr ⟨hmem, hne⟩
      · exact Or.inl ⟨hmem, hne⟩
    · rintro (⟨hmem, hne⟩ | ⟨hmem, hne⟩)
      · exact ⟨Or.inr hmem, hne⟩
      · exact ⟨Or.inl hmem, hne⟩
  have hins_mem : insert s(u, v) Hmax ∈ valid := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset heG hHsub),
      Finset.mem_insert_of_mem he₀H, ?_⟩
    rw [hsup_eq]
    exact isAcyclic_sup_edge hHacyc hnotReach
  have hcard_le := hHmax (insert s(u, v) Hmax) hins_mem
  rw [Finset.card_insert_of_notMem heNotH] at hcard_le
  omega

/-- Number of edges of a simple path `p : T.Walk x y` incident to `v`, modulo 2, equals
`[v = x] + [v = y]` in `ZMod 2`. -/
private theorem path_incident_card_mod2 [DecidableEq V] {T : SimpleGraph V} {x y : V}
    {p : T.Walk x y} (hp : p.IsPath) (v : V) :
    ((p.edges.toFinset.filter (fun e => v ∈ e)).card : ZMod 2) =
      (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.toFinset_nil, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero]
    split_ifs <;> decide
  | @cons u w z hadj p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have huNot : u ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have heNot : s(u, w) ∉ p'.edges.toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      exact huNot (p'.fst_mem_support_of_mem_edges hmem)
    have hfilt : ((SimpleGraph.Walk.cons hadj p').edges.toFinset.filter (fun e => v ∈ e)).card =
        (p'.edges.toFinset.filter (fun e => v ∈ e)).card + (if v ∈ s(u, w) then 1 else 0) := by
      rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
      by_cases hv : v ∈ s(u, w)
      · simp only [Finset.filter_insert, hv, ↓reduceIte]
        exact Finset.card_insert_of_notMem (fun hm => heNot (Finset.mem_filter.1 hm).1)
      · simp only [Finset.filter_insert, hv, ↓reduceIte, add_zero]
    rw [hfilt, Nat.cast_add, ih hp']
    have huw : u ≠ w := hadj.ne
    have hind : ((if v ∈ s(u, w) then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
        (if v = u then (1 : ZMod 2) else 0) + (if v = w then (1 : ZMod 2) else 0) := by
      by_cases hvu : v = u
      · subst hvu
        simp [huw]
      · by_cases hvw : v = w
        · subst hvw
          simp [hvu]
        · have hnot : v ∉ s(u, w) := by
            rw [Sym2.mem_iff]
            push Not
            exact ⟨hvu, hvw⟩
          simp [hvu, hvw, hnot]
    rw [hind]
    have hcancel :
        (if v = w then (1 : ZMod 2) else 0) + (if v = w then (1 : ZMod 2) else 0) = 0 := by
      split_ifs <;> decide
    calc ((if v = w then (1 : ZMod 2) else 0) + (if v = z then 1 else 0)) +
          ((if v = u then 1 else 0) + (if v = w then 1 else 0))
        = (if v = u then 1 else 0) + (if v = z then 1 else 0) +
          ((if v = w then 1 else 0) + (if v = w then 1 else 0)) := by ring
      _ = (if v = u then 1 else 0) + (if v = z then 1 else 0) := by rw [hcancel, add_zero]

/-- Fundamental cycle of a chord `e = s(x, y) ∈ G.edgeFinset \ T.edgeSet` is an Eulerian subset
`C ⊆ insert e T.edgeSet` containing `e`. -/
private theorem exists_fundamental_cycle [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    [DecidableRel G.Adj] (hTle : T ≤ G) {x y : V} (hxy : G.Adj x y) (hnotT : s(x, y) ∉ T.edgeSet)
    (hreach : T.Reachable x y) :
    ∃ C : Finset (Sym2 V), s(x, y) ∈ C ∧
      (∀ e ∈ C, e = s(x, y) ∨ e ∈ T.edgeSet) ∧
      ∀ v : V, Even ((Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C)).card := by
  classical
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hq : q.1.IsPath := q.2
  let C : Finset (Sym2 V) := insert s(x, y) q.1.edges.toFinset
  have hq_sub_T : ∀ e ∈ q.1.edges.toFinset, e ∈ T.edgeSet := by
    intro e he
    exact SimpleGraph.Walk.edges_subset_edgeSet q.1 (List.mem_toFinset.1 he)
  have hC_sub_G : ∀ e ∈ C, e ∈ G.edgeFinset := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | hqmem
    · exact SimpleGraph.mem_edgeFinset.2 hxy
    · exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.edgeSet_mono hTle (hq_sub_T e hqmem))
  have hnotq : s(x, y) ∉ q.1.edges.toFinset := fun hm => hnotT (hq_sub_T _ hm)
  refine ⟨C, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.1 he with rfl | hqmem
    · exact Or.inl rfl
    · exact Or.inr (hq_sub_T e hqmem)
  · intro v
    have hcard_eq : ((Finset.univ : Finset (IncEdge G v)).filter (fun e => e.1 ∈ C)).card =
        (C.filter (fun e => v ∈ e)).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).2, e.2.2⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro e he
        obtain ⟨heC, hve⟩ := Finset.mem_filter.1 he
        exact ⟨⟨e, hC_sub_G e heC, hve⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, heC⟩, rfl⟩
    rw [hcard_eq, ← ZMod.natCast_eq_zero_iff_even]
    have hfilt : (C.filter (fun e => v ∈ e)).card =
        (q.1.edges.toFinset.filter (fun e => v ∈ e)).card + (if v ∈ s(x, y) then 1 else 0) := by
      dsimp only [C]
      by_cases hv : v ∈ s(x, y)
      · simp only [Finset.filter_insert, hv, ↓reduceIte]
        exact Finset.card_insert_of_notMem (fun hm => hnotq (Finset.mem_filter.1 hm).1)
      · simp only [Finset.filter_insert, hv, ↓reduceIte, add_zero]
    rw [hfilt, Nat.cast_add, path_incident_card_mod2 hq v]
    have hxyne : x ≠ y := hxy.ne
    have hind : ((if v ∈ s(x, y) then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
        (if v = x then (1 : ZMod 2) else 0) + (if v = y then (1 : ZMod 2) else 0) := by
      by_cases hvx : v = x
      · subst hvx; simp [hxyne]
      · by_cases hvy : v = y
        · subst hvy; simp [hvx]
        · have hnot : v ∉ s(x, y) := by
            rw [Sym2.mem_iff]; push Not; exact ⟨hvx, hvy⟩
          simp [hvx, hvy, hnot]
    rw [hind]
    have hself : ∀ a : ZMod 2, a + a = 0 := by
      intro a
      fin_cases a <;> decide
    exact hself ((if v = x then (1 : ZMod 2) else 0) + (if v = y then 1 else 0))

/-- Subtree vertices reachable from `a` after deleting edge `s(a, b)` in an acyclic graph `T`. -/
private noncomputable def subTree [Fintype V] (T : SimpleGraph V) (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (T.deleteEdges {s(a, b)}).Reachable a v)

private theorem mem_subTree [Fintype V] {T : SimpleGraph V} {a b v : V} :
    v ∈ subTree T a b ↔ (T.deleteEdges {s(a, b)}).Reachable a v := by
  classical
  simp [subTree]

private theorem self_mem_subTree [Fintype V] (T : SimpleGraph V) (a b : V) : a ∈ subTree T a b :=
  mem_subTree.2 (SimpleGraph.Reachable.refl a)

private theorem other_notMem_subTree [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic) {a b : V}
    (hab : T.Adj a b) : b ∉ subTree T a b := by
  rw [mem_subTree]
  have hbr : T.IsBridge s(a, b) :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT) ((SimpleGraph.mem_edgeSet T).2 hab)
  exact SimpleGraph.isBridge_iff.1 hbr

private theorem walk_notMem_other {T : SimpleGraph V} (hT : T.IsAcyclic) {a b v : V}
    (hab : T.Adj a b) (p : (T.deleteEdges {s(a, b)}).Walk a v) : b ∉ p.support := by
  classical
  intro hb
  have hbr : T.IsBridge s(a, b) :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT) ((SimpleGraph.mem_edgeSet T).2 hab)
  exact (SimpleGraph.isBridge_iff.1 hbr) ⟨p.takeUntil b hb⟩

/-- Lifting a walk in `T.deleteEdges {e₁}` to `T.deleteEdges {e₂}` when `e₂ ∉ p.edges`. -/
private def liftWalkDeleteEdges {T : SimpleGraph V} {e₁ e₂ : Sym2 V} {u v : V}
    (p : (T.deleteEdges {e₁}).Walk u v) (hnot : e₂ ∉ p.edges) :
    (T.deleteEdges {e₂}).Walk u v :=
  match p with
  | .nil => .nil
  | .cons h p' =>
    .cons (SimpleGraph.deleteEdges_adj.2 ⟨(SimpleGraph.deleteEdges_adj.1 h).1,
        fun hmem => hnot (by simp [Set.mem_singleton_iff.1 hmem])⟩)
      (liftWalkDeleteEdges p' (fun hmem => hnot (by simp [hmem])))

private theorem subTree_child_subset [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {r par c : V}
    (hpar : T.Adj r par) (hc : T.Adj r c) (hne : c ≠ par) :
    subTree T c r ⊆ (subTree T r par).erase r := by
  intro v hv
  obtain ⟨p⟩ := mem_subTree.1 hv
  have hr_not : r ∉ p.support := walk_notMem_other hT hc.symm p
  have hv_ne : v ≠ r := fun hvr => hr_not (hvr ▸ p.end_mem_support)
  have hnot_epar : s(r, par) ∉ p.edges := fun hm => hr_not (p.fst_mem_support_of_mem_edges hm)
  have hp' : (T.deleteEdges {s(r, par)}).Walk c v := liftWalkDeleteEdges p hnot_epar
  have hrc_adj : (T.deleteEdges {s(r, par)}).Adj r c := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hc, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨_, hcp⟩ | ⟨hrp, _⟩)
    · exact hne hcp
    · exact hpar.ne hrp
  exact Finset.mem_erase.2 ⟨hv_ne, mem_subTree.2 ⟨SimpleGraph.Walk.cons hrc_adj hp'⟩⟩

private theorem subTree_children_disjoint [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic)
    {r c₁ c₂ : V} (hc₁ : T.Adj r c₁) (hc₂ : T.Adj r c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subTree T c₁ r) (subTree T c₂ r) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨p₁⟩ := mem_subTree.1 hv₁
  obtain ⟨p₂⟩ := mem_subTree.1 hv₂
  have hr_not : r ∉ p₂.support := walk_notMem_other hT hc₂.symm p₂
  have hnot_e1 : s(c₁, r) ∉ p₂.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    intro hm
    exact hr_not (p₂.snd_mem_support_of_mem_edges hm)
  have hp₂' : (T.deleteEdges {s(c₁, r)}).Walk v c₂ := liftWalkDeleteEdges p₂.reverse hnot_e1
  have hc₂r : (T.deleteEdges {s(c₁, r)}).Adj c₂ r := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hc₂.symm, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨hc21, _⟩ | ⟨hc2r, _⟩)
    · exact hne hc21.symm
    · exact hc₂.ne hc2r.symm
  have hwalk : (T.deleteEdges {s(c₁, r)}).Walk c₁ r :=
    p₁.append (hp₂'.append (SimpleGraph.Walk.cons hc₂r .nil))
  exact other_notMem_subTree hT hc₁.symm (mem_subTree.2 ⟨hwalk⟩)

private theorem subTree_symm_disjoint [Fintype V] {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (huv : T.Adj u v) : Disjoint (subTree T u v) (subTree T v u) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  obtain ⟨p₁⟩ := mem_subTree.1 hwu
  obtain ⟨p₂⟩ := mem_subTree.1 hwv
  have heq : T.deleteEdges {s(v, u)} = T.deleteEdges {s(u, v)} := by
    rw [Sym2.eq_swap]
  rw [heq] at p₂
  exact other_notMem_subTree hT huv (mem_subTree.2 ⟨p₁.append p₂.reverse⟩)

end SpanningForest

/-! ### CFI formula helpers and local resolution gadgets -/

section CFIClauses

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (e₀ : Sym2 V)

private abbrev cfiF : ClauseSet (CFIVertex G × CFIVertex G) :=
  isoFormula (cfiGraph G) (twistedCfiGraph G e₀)

private abbrev litAA (v : V) (e : IncEdge G v) : Literal (CFIVertex G × CFIVertex G) :=
  ((CFIVertex.a v e, CFIVertex.a v e), false)

private abbrev litAB (v : V) (e : IncEdge G v) : Literal (CFIVertex G × CFIVertex G) :=
  ((CFIVertex.a v e, CFIVertex.b v e), false)

private abbrev posAA (v : V) (e : IncEdge G v) : Literal (CFIVertex G × CFIVertex G) :=
  ((CFIVertex.a v e, CFIVertex.a v e), true)

private abbrev posAB (v : V) (e : IncEdge G v) : Literal (CFIVertex G × CFIVertex G) :=
  ((CFIVertex.a v e, CFIVertex.b v e), true)

private theorem cfi_twisted_color_eq (x : CFIVertex G) :
    (cfiGraph G).color x = (twistedCfiGraph G e₀).color x := by
  cases x <;> simp

private theorem cfi_pair_type1_mem (v : V) (e : IncEdge G v) :
    ({posAA G v e, posAB G v e} : SetClause (CFIVertex G × CFIVertex G)) ∈ cfiF G e₀ := by
  have heq : isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀) (.a v e) =
      {posAA G v e, posAB G v e} := by
    ext l
    rw [mem_isoType1Clause]
    simp only [Finset.mem_insert, Finset.mem_singleton, posAA, posAB]
    constructor
    · rintro ⟨x, hcol, rfl⟩
      cases x with
      | a v' e' =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
          CFIColor.pair.injEq] at hcol
        rcases hcol with ⟨rfl, heq⟩
        have : e' = e := (eq_of_heq heq).symm
        subst this
        exact Or.inl rfl
      | b v' e' =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
          cfiGraphWithTwist_color_b, CFIColor.pair.injEq] at hcol
        rcases hcol with ⟨rfl, heq⟩
        have : e' = e := (eq_of_heq heq).symm
        subst this
        exact Or.inr rfl
      | m v' S' =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_a,
          cfiGraphWithTwist_color_m] at hcol
        cases hcol
    · rintro (rfl | rfl)
      · exact ⟨.a v e, cfi_twisted_color_eq G e₀ _, rfl⟩
      · exact ⟨.b v e, by simp, rfl⟩
  rw [← heq]
  exact isoType1Clause_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (.a v e)

private theorem cfi_mid_type1_mem (v : V) :
    (Finset.univ.image (fun S : EvenSubset (IncEdge G v) =>
        (((CFIVertex.m v (.empty _), CFIVertex.m v S), true) :
          Literal (CFIVertex G × CFIVertex G)))) ∈ cfiF G e₀ := by
  have heq : isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀) (.m v (.empty _)) =
      Finset.univ.image (fun S : EvenSubset (IncEdge G v) =>
        (((CFIVertex.m v (.empty _), CFIVertex.m v S), true) :
          Literal (CFIVertex G × CFIVertex G))) := by
    ext l
    rw [mem_isoType1Clause]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hcol, rfl⟩
      cases x with
      | a v' e' =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_m,
          cfiGraphWithTwist_color_a] at hcol
        cases hcol
      | b v' e' =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_m,
          cfiGraphWithTwist_color_b] at hcol
        cases hcol
      | m v' S =>
        simp only [cfiGraph_color, twistedCfiGraph_color, cfiGraphWithTwist_color_m,
          CFIColor.mid.injEq] at hcol
        cases hcol
        exact ⟨S, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨.m v S, by simp, rfl⟩
  rw [← heq]
  exact isoType1Clause_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (.m v (.empty _))

/-- Local gadget clause at vertex `v` with distinguished incident edge `e_par`:
`{litAB v e_par} ∪ {litAA v e | e ≠ e_par}` is derivable by plain resolution from `F(X(G), X̃(G))`
in at most `|EvenSubset (IncEdge G v)|` steps. -/
private theorem derive_local_odd_clause (v : V) (e_par : IncEdge G v) :
    ∃ ls, IsResDerivation (cfiF G e₀) ls ∧
      ls.length ≤ Fintype.card (EvenSubset (IncEdge G v)) ∧
      ∃ C, (C ∈ cfiF G e₀ ∨ C ∈ ls) ∧
        C ⊆ insert (litAB G v e_par)
          ((Finset.univ.erase e_par).image (fun e => litAA G v e)) := by
  classical
  have hpick : ∀ S : EvenSubset (IncEdge G v),
      ∃ l : Literal (CFIVertex G × CFIVertex G),
        l ∈ insert (litAB G v e_par) ((Finset.univ.erase e_par).image (fun e => litAA G v e)) ∧
        ({(((CFIVertex.m v (.empty _), CFIVertex.m v S), false) :
            Literal (CFIVertex G × CFIVertex G)), l} : SetClause _) ∈ cfiF G e₀ := by
    intro S
    by_cases hmem : e_par ∈ S.1
    · have hne_sng : S.1 ≠ {e_par} := by
        intro heq
        have hcard := S.2
        rw [heq, Finset.card_singleton] at hcard
        exact Nat.not_even_one hcard
      have hex : ∃ e' ∈ S.1, e' ≠ e_par := by
        by_contra hall
        push Not at hall
        apply hne_sng
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => hall x hx, fun h => h ▸ hmem⟩
      obtain ⟨e', he'S, he'ne⟩ := hex
      refine ⟨litAA G v e', Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨e', Finset.mem_erase.2 ⟨he'ne, Finset.mem_univ _⟩, rfl⟩), ?_⟩
      refine type3_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (by simp) (by simp)
        (by simp) (by simp) ?_
      have h1 : ¬ (cfiGraph G).graph.Adj (.m v (.empty _)) (.a v e') := by
        simp
      have h2 : (twistedCfiGraph G e₀).graph.Adj (.m v S) (.a v e') := by
        simp [he'S]
      rw [decide_eq_false h1, decide_eq_true h2]
      decide
    · refine ⟨litAB G v e_par, Finset.mem_insert_self _ _, ?_⟩
      refine type3_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (by simp) (by simp)
        (by simp) (by simp) ?_
      have h1 : ¬ (cfiGraph G).graph.Adj (.m v (.empty _)) (.a v e_par) := by
        simp
      have h2 : (twistedCfiGraph G e₀).graph.Adj (.m v S) (.b v e_par) := by
        simp [hmem]
      rw [decide_eq_false h1, decide_eq_true h2]
      decide
  choose f hf_sub hf_mem using hpick
  let varMap : EvenSubset (IncEdge G v) → CFIVertex G × CFIVertex G :=
    fun S => (CFIVertex.m v (.empty _), CFIVertex.m v S)
  let R : EvenSubset (IncEdge G v) → SetClause (CFIVertex G × CFIVertex G) :=
    fun S => {f S}
  have hder := resDerivesIn_biUnion_elim (A := cfiF G e₀)
    (S := (Finset.univ : Finset (EvenSubset (IncEdge G v)))) varMap R
    (by
      intro s₁ _ s₂ _ h
      have hm := congrArg Prod.snd h
      simp only [varMap, CFIVertex.m.injEq, heq_eq_eq, true_and] at hm
      exact hm)
    (by
      intro s _ t _ b hb
      have hfl := hf_sub s
      rw [← Finset.mem_singleton.1 hb] at hfl
      simp only [Finset.mem_insert, Finset.mem_image, litAB, litAA] at hfl
      rcases hfl with heq | ⟨e', _, heq⟩
      · have h1 := congrArg (fun l => l.1.1) heq
        simp only [varMap] at h1
        cases h1
      · have h1 := congrArg (fun l => l.1.1) heq
        simp only [varMap] at h1
        cases h1)
    (cfi_mid_type1_mem G e₀ v)
    (fun s _ => hf_mem s)
  obtain ⟨ls, hls, hlen, hcov⟩ := (resDerivesIn_iff _ _ _).1 hder
  refine ⟨ls, hls, by simpa using hlen,
    (Finset.univ : Finset (EvenSubset (IncEdge G v))).biUnion R,
    hcov _ (Finset.mem_singleton_self _), ?_⟩
  intro l hl
  obtain ⟨S, -, hlf⟩ := Finset.mem_biUnion.1 hl
  rw [Finset.mem_singleton.1 hlf]
  exact hf_sub S

/-- Untwisted edge Type 3 clause: `{litAA u eu, litAB v ev} ∈ F(X(G), X̃(G))`. -/
private theorem cfi_untwisted_aa_ab_mem {u v : V} (huv : u ≠ v) (eu : IncEdge G u)
    (ev : IncEdge G v) (heq : eu.1 = ev.1) (hne₀ : eu.1 ≠ e₀) :
    ({litAA G u eu, litAB G v ev} : SetClause (CFIVertex G × CFIVertex G)) ∈ cfiF G e₀ := by
  refine type3_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (by simp [huv]) (by simp)
    (by simp) (by simp) ?_
  have h1 : (cfiGraph G).graph.Adj (.a u eu) (.a v ev) := by simp [huv, heq]
  have h2 : ¬ (twistedCfiGraph G e₀).graph.Adj (.a u eu) (.b v ev) := by
    simp [hne₀]
  rw [decide_eq_true h1, decide_eq_false h2]
  decide

/-- Untwisted edge Type 3 clause: `{litAB u eu, litAA v ev} ∈ F(X(G), X̃(G))`. -/
private theorem cfi_untwisted_ab_aa_mem {u v : V} (huv : u ≠ v) (eu : IncEdge G u)
    (ev : IncEdge G v) (heq : eu.1 = ev.1) (hne₀ : eu.1 ≠ e₀) :
    ({litAB G u eu, litAA G v ev} : SetClause (CFIVertex G × CFIVertex G)) ∈ cfiF G e₀ := by
  refine type3_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (by simp [huv]) (by simp)
    (by simp) (by simp) ?_
  have h1 : (cfiGraph G).graph.Adj (.a u eu) (.a v ev) := by simp [huv, heq]
  have h2 : ¬ (twistedCfiGraph G e₀).graph.Adj (.b u eu) (.a v ev) := by
    simp [hne₀]
  rw [decide_eq_true h1, decide_eq_false h2]
  decide

/-- Twisted edge `e₀` Type 3 clause: `{litAA u eu, litAA v ev} ∈ F(X(G), X̃(G))`. -/
private theorem cfi_twisted_aa_aa_mem {u v : V} (huv : u ≠ v) (eu : IncEdge G u)
    (ev : IncEdge G v) (heq : eu.1 = ev.1) (he₀eq : eu.1 = e₀) :
    ({litAA G u eu, litAA G v ev} : SetClause (CFIVertex G × CFIVertex G)) ∈ cfiF G e₀ := by
  refine type3_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) (by simp [huv]) (by simp [huv])
    (by simp) (by simp) ?_
  have h1 : (cfiGraph G).graph.Adj (.a u eu) (.a v ev) := by simp [huv, heq]
  have h2 : ¬ (twistedCfiGraph G e₀).graph.Adj (.a u eu) (.a v ev) := by
    simp [he₀eq]
  rw [decide_eq_true h1, decide_eq_false h2]
  decide

/-- Resolving a clause `D ⊆ insert (litAB u eu) Chords` with Type 1 at `u` yields a clause
`D' ⊆ insert (posAA u eu) Chords` in at most `1` step. -/
private theorem flip_litAB_to_posAA {ls : List (SetClause (CFIVertex G × CFIVertex G))}
    (hls : IsResDerivation (cfiF G e₀) ls) {u : V} (eu : IncEdge G u)
    {D Chords : SetClause (CFIVertex G × CFIVertex G)}
    (hD : D ∈ cfiF G e₀ ∨ D ∈ ls) (hDsub : D ⊆ insert (litAB G u eu) Chords) :
    ∃ ls₁, IsResDerivation (cfiF G e₀) (ls₁ ++ ls) ∧ ls₁.length ≤ 1 ∧
      ∃ D', (D' ∈ cfiF G e₀ ∨ D' ∈ ls₁ ++ ls) ∧ D' ⊆ insert (posAA G u eu) Chords := by
  by_cases hmem : litAB G u eu ∈ D
  · let t1 : SetClause (CFIVertex G × CFIVertex G) := {posAA G u eu, posAB G u eu}
    have ht1 : t1 ∈ cfiF G e₀ := cfi_pair_type1_mem G e₀ u eu
    have hl1 : posAB G u eu ∈ t1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hl2 : (posAB G u eu).negate ∈ D := hmem
    let D' := resolvent t1 D (posAB G u eu)
    refine ⟨[D'], hls.resolvent (posAB G u eu) (Or.inl ht1) hD hl1 hl2, le_rfl,
      D', Or.inr (List.mem_cons_self ..), ?_⟩
    intro x hx
    rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
    · simp only [t1, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact (hne rfl).elim
    · rcases Finset.mem_insert.1 (hDsub hx2) with rfl | hxC
      · exact (hne rfl).elim
      · exact Finset.mem_insert_of_mem hxC
  · refine ⟨[], hls, Nat.zero_le _, D, hD, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 (hDsub hx) with rfl | hxC
    · exact (hmem hx).elim
    · exact Finset.mem_insert_of_mem hxC

/-- Eliminating `litAA v ev` from `C` using a child clause `D ⊆ insert (litAB u eu) Chords` across
an untwisted edge `eu.1 = ev.1 ≠ e₀` takes at most `4` resolution steps. -/
private theorem elim_child_edge {ls : List (SetClause (CFIVertex G × CFIVertex G))}
    (hls : IsResDerivation (cfiF G e₀) ls)
    {u v : V} (huv : u ≠ v) (eu : IncEdge G u) (ev : IncEdge G v)
    (heq : eu.1 = ev.1) (hne₀ : eu.1 ≠ e₀)
    {C D Chords : SetClause (CFIVertex G × CFIVertex G)}
    (hC : C ∈ cfiF G e₀ ∨ C ∈ ls) (hD : D ∈ cfiF G e₀ ∨ D ∈ ls)
    (hDsub : D ⊆ insert (litAB G u eu) Chords) :
    ∃ ls₁, IsResDerivation (cfiF G e₀) (ls₁ ++ ls) ∧ ls₁.length ≤ 4 ∧
      ∃ C', (C' ∈ cfiF G e₀ ∨ C' ∈ ls₁ ++ ls) ∧
        C' ⊆ C.erase (litAA G v ev) ∪ Chords := by
  by_cases hCmem : litAA G v ev ∈ C
  · obtain ⟨ls₁, hls₁, hlen₁, D₁, hD₁, hD₁sub⟩ := flip_litAB_to_posAA G e₀ hls eu hD hDsub
    by_cases h1 : posAA G u eu ∈ D₁
    · let t3 : SetClause (CFIVertex G × CFIVertex G) := {litAA G u eu, litAB G v ev}
      have ht3 : t3 ∈ cfiF G e₀ := cfi_untwisted_aa_ab_mem G e₀ huv eu ev heq hne₀
      have hl3 : (posAA G u eu).negate ∈ t3 := Finset.mem_insert_self _ _
      let D₂ := resolvent D₁ t3 (posAA G u eu)
      have hls₂ : IsResDerivation (cfiF G e₀) (D₂ :: (ls₁ ++ ls)) :=
        hls₁.resolvent (posAA G u eu) hD₁ (Or.inl ht3) h1 hl3
      have hD₂sub : D₂ ⊆ insert (litAB G v ev) Chords := by
        intro x hx
        rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
        · rcases Finset.mem_insert.1 (hD₁sub hx1) with rfl | hxC
          · exact (hne rfl).elim
          · exact Finset.mem_insert_of_mem hxC
        · simp only [t3, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact (hne rfl).elim
          · exact Finset.mem_insert_self _ _
      obtain ⟨ls₃, hls₃, hlen₃, D₃, hD₃, hD₃sub⟩ :=
        flip_litAB_to_posAA G e₀ hls₂ ev (Or.inr (List.mem_cons_self ..)) hD₂sub
      by_cases h3 : posAA G v ev ∈ D₃
      · let C' := resolvent D₃ C (posAA G v ev)
        have hC' : C ∈ cfiF G e₀ ∨ C ∈ ls₃ ++ D₂ :: (ls₁ ++ ls) :=
          hC.imp id (fun hm => List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ hm)))
        refine ⟨C' :: (ls₃ ++ D₂ :: ls₁), ?_, ?_, C', Or.inr (List.mem_cons_self ..), ?_⟩
        · simpa [List.cons_append, List.append_assoc] using
            hls₃.resolvent (posAA G v ev) hD₃ hC' h3 hCmem
        · simp only [List.length_cons, List.length_append]
          omega
        · intro x hx
          rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
          · rcases Finset.mem_insert.1 (hD₃sub hx1) with rfl | hxCh
            · exact (hne rfl).elim
            · exact Finset.mem_union_right _ hxCh
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hx2⟩)
      · refine ⟨ls₃ ++ D₂ :: ls₁, by simpa [List.append_assoc] using hls₃, ?_, D₃,
          by simpa [List.append_assoc] using hD₃, ?_⟩
        · simp only [List.length_append, List.length_cons]
          omega
        · intro x hx
          rcases Finset.mem_insert.1 (hD₃sub hx) with rfl | hxCh
          · exact (h3 hx).elim
          · exact Finset.mem_union_right _ hxCh
    · refine ⟨ls₁, hls₁, by omega, D₁, hD₁, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 (hD₁sub hx) with rfl | hxCh
      · exact (h1 hx).elim
      · exact Finset.mem_union_right _ hxCh
  · refine ⟨[], hls, Nat.zero_le _, C, hC, ?_⟩
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hCmem (h ▸ hx), hx⟩)

/-- Transferring `litAA u eu` in `C` to `litAA v ev` across an untwisted edge `eu.1 = ev.1 ≠ e₀`
takes at most `2` resolution steps. -/
private theorem transfer_litAA_across_edge {ls : List (SetClause (CFIVertex G × CFIVertex G))}
    (hls : IsResDerivation (cfiF G e₀) ls)
    {u v : V} (huv : u ≠ v) (eu : IncEdge G u) (ev : IncEdge G v)
    (heq : eu.1 = ev.1) (hne₀ : eu.1 ≠ e₀)
    {C : SetClause (CFIVertex G × CFIVertex G)}
    (hC : C ∈ cfiF G e₀ ∨ C ∈ ls) :
    ∃ ls₁, IsResDerivation (cfiF G e₀) (ls₁ ++ ls) ∧ ls₁.length ≤ 2 ∧
      ∃ C', (C' ∈ cfiF G e₀ ∨ C' ∈ ls₁ ++ ls) ∧
        C' ⊆ insert (litAA G v ev) (C.erase (litAA G u eu)) := by
  by_cases hmem : litAA G u eu ∈ C
  · let t1 : SetClause (CFIVertex G × CFIVertex G) := {posAA G u eu, posAB G u eu}
    have ht1 : t1 ∈ cfiF G e₀ := cfi_pair_type1_mem G e₀ u eu
    have hl1 : posAA G u eu ∈ t1 := Finset.mem_insert_self _ _
    let C₁ := resolvent t1 C (posAA G u eu)
    have hls₁ : IsResDerivation (cfiF G e₀) (C₁ :: ls) :=
      hls.resolvent (posAA G u eu) (Or.inl ht1) hC hl1 hmem
    have hC₁sub : C₁ ⊆ insert (posAB G u eu) (C.erase (litAA G u eu)) := by
      intro x hx
      rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
      · simp only [t1, Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact (hne rfl).elim
        · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hx2⟩)
    by_cases h2 : posAB G u eu ∈ C₁
    · let t3 : SetClause (CFIVertex G × CFIVertex G) := {litAB G u eu, litAA G v ev}
      have ht3 : t3 ∈ cfiF G e₀ := cfi_untwisted_ab_aa_mem G e₀ huv eu ev heq hne₀
      have hl3 : (posAB G u eu).negate ∈ t3 := Finset.mem_insert_self _ _
      let C₂ := resolvent C₁ t3 (posAB G u eu)
      refine ⟨[C₂, C₁],
        hls₁.resolvent (posAB G u eu) (Or.inr (List.mem_cons_self ..)) (Or.inl ht3) h2 hl3,
        le_rfl, C₂, Or.inr (List.mem_cons_self ..), ?_⟩
      intro x hx
      rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
      · rcases Finset.mem_insert.1 (hC₁sub hx1) with rfl | hxC
        · exact (hne rfl).elim
        · exact Finset.mem_insert_of_mem hxC
      · simp only [t3, Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact (hne rfl).elim
        · exact Finset.mem_insert_self _ _
    · refine ⟨[C₁], hls₁, by simp, C₁, Or.inr (List.mem_cons_self ..), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 (hC₁sub hx) with rfl | hxC
      · exact (h2 hx).elim
      · exact Finset.mem_insert_of_mem hxC
  · refine ⟨[], hls, Nat.zero_le _, C, hC, ?_⟩
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hmem (h ▸ hx), hx⟩)

/-- Size lower bound `|CFIVertex G| ≤ |F(X(G), X̃(G))|` via injectivity of Type 1 clauses. -/
private theorem card_cfiVertex_le_card_cfiF :
    Fintype.card (CFIVertex G) ≤ (cfiF G e₀).card := by
  have hinj : Function.Injective (isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀)) := by
    intro x y h
    have hx : (((x, x), true) : Literal (CFIVertex G × CFIVertex G)) ∈
        isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀) x :=
      (mem_isoType1Clause _ _ _ _).2 ⟨x, cfi_twisted_color_eq G e₀ x, rfl⟩
    rw [h, mem_isoType1Clause] at hx
    obtain ⟨_, _, heq⟩ := hx
    exact (congrArg (fun l => l.1.1) heq).symm
  have hsub : (Finset.univ : Finset (CFIVertex G)).image
      (isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀)) ⊆ cfiF G e₀ := by
    intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
    exact isoType1Clause_mem_isoFormula (cfiGraph G) (twistedCfiGraph G e₀) x
  calc Fintype.card (CFIVertex G)
      = ((Finset.univ : Finset (CFIVertex G)).image
          (isoType1Clause (cfiGraph G) (twistedCfiGraph G e₀))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (cfiF G e₀).card := Finset.card_le_card hsub

/-- Exact formula for `|CFIVertex G| = ∑ v, (2 * |IncEdge G v| + |EvenSubset (IncEdge G v)|)`. -/
private theorem card_cfiVertex_eq :
    Fintype.card (CFIVertex G) =
      ∑ v : V, (2 * Fintype.card (IncEdge G v) + Fintype.card (EvenSubset (IncEdge G v))) := by
  classical
  let eEquiv : CFIVertex G ≃
      (Σ v : V, IncEdge G v) ⊕ ((Σ v : V, IncEdge G v) ⊕ (Σ v : V, EvenSubset (IncEdge G v))) :=
    { toFun
        | .a v e => .inl ⟨v, e⟩
        | .b v e => .inr (.inl ⟨v, e⟩)
        | .m v S => .inr (.inr ⟨v, S⟩)
      invFun
        | .inl ⟨v, e⟩ => .a v e
        | .inr (.inl ⟨v, e⟩) => .b v e
        | .inr (.inr ⟨v, S⟩) => .m v S
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

end CFIClauses

/-! ### Converting plain resolution to SRC-I -/

private theorem isSRCI_of_isResDerivation {V : Type*} [DecidableEq V] {A : ClauseSet V}
    {ls : List (SetClause V)} (h : IsResDerivation A ls) : IsSRCI A ls := by
  induction h with
  | nil => exact .nil
  | resolvent l _ h₁ h₂ hl₁ hl₂ ih => exact ih.resolvent l h₁ h₂ hl₁ hl₂

/-! ### Theorem 18 (Section 3) -/

/-- **Theorem 18**: for any finite simple graph `G` with at least one edge `e₀`, the CFI
graph-isomorphism CNF formula `F(X(G), X̃(G))` admits a linear-sized SRC-I refutation
(of length at most `8 * |F(X(G), X̃(G))|`). -/
theorem theorem_18 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    SRCIDerivesIn (isoFormula (cfiGraph G) (twistedCfiGraph G e₀))
      (8 * (isoFormula (cfiGraph G) (twistedCfiGraph G e₀)).card) {∅} := by
  classical
  obtain ⟨T, hTle, hTacyc, he₀T, hTmax⟩ := exists_spanningForest_containing G he₀
  -- Pick canonical representative endpoint for every edge of `G`
  have hex_end : ∀ e : Sym2 V, e ∈ G.edgeFinset → ∃ u : V, u ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
  let rep : (e : Sym2 V) → e ∈ G.edgeFinset → V := fun e he => Classical.choose (hex_end e he)
  have hrep_mem : ∀ e (he : e ∈ G.edgeFinset), rep e he ∈ e :=
    fun e he => Classical.choose_spec (hex_end e he)
  let repInc : (e : Sym2 V) → (he : e ∈ G.edgeFinset) → IncEdge G (rep e he) :=
    fun e he => ⟨e, he, hrep_mem e he⟩
  let chordEdges : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e ∉ T.edgeSet)
  -- Default literal for totalizing `chordLitOpt` outside `G.edgeFinset`
  let e₀Inc : IncEdge G (rep e₀ he₀) := repInc e₀ he₀
  let chordLitOpt : Sym2 V → Literal (CFIVertex G × CFIVertex G) := fun e =>
    if he : e ∈ G.edgeFinset then litAA G (rep e he) (repInc e he) else litAA G (rep e₀ he₀) e₀Inc
  let Chords : SetClause (CFIVertex G × CFIVertex G) := chordEdges.image chordLitOpt
  let vertWeight : V → ℕ :=
    fun v => Fintype.card (EvenSubset (IncEdge G v)) + 4 * Fintype.card (IncEdge G v)
  have hother : ∀ (v : V) (e : IncEdge G v),
      ∃ w : V, v ≠ w ∧ e.1 = s(v, w) ∧ G.Adj v w := by
    intro v ⟨e, heG, hve⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.1 heG
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact ⟨y, hadj.ne, rfl, hadj⟩
      · exact ⟨x, hadj.symm.ne, Sym2.eq_swap, hadj.symm⟩
  -- Step 1: bottom-up tree resolution for every oriented tree edge `(r, par)` with `T.Adj r par`
  -- such that `e₀` does not have both endpoints in `subTree T r par`.
  have htree_ind : ∀ (k : ℕ) (r par : V) (hrpar : T.Adj r par),
      (subTree T r par).card = k →
      (∀ a b, s(a, b) = e₀ → ¬ (a ∈ subTree T r par ∧ b ∈ subTree T r par)) →
      ∃ ls, IsResDerivation (cfiF G e₀) ls ∧
        ls.length ≤ ∑ v ∈ subTree T r par, vertWeight v ∧
        ∃ D, (D ∈ cfiF G e₀ ∨ D ∈ ls) ∧
          D ⊆ insert (litAB G r ⟨s(r, par), SimpleGraph.mem_edgeFinset.2 (hTle hrpar),
            Sym2.mem_mk_left r par⟩) Chords := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r par hrpar hk he₀_out
      let e_par : IncEdge G r :=
        ⟨s(r, par), SimpleGraph.mem_edgeFinset.2 (hTle hrpar), Sym2.mem_mk_left r par⟩
      obtain ⟨ls₀, hls₀, hlen₀, C₀, hC₀, hC₀sub⟩ := derive_local_odd_clause G e₀ r e_par
      have hprocess : ∀ (S : Finset (IncEdge G r)), S ⊆ Finset.univ.erase e_par →
          ∃ lsS, IsResDerivation (cfiF G e₀) (lsS ++ ls₀) ∧
            lsS.length ≤ 4 * S.card +
              ∑ e ∈ S, (if e.1 ∈ T.edgeSet then
                ∑ v ∈ subTree T (Classical.choose (hother r e)) r, vertWeight v else 0) ∧
            ∃ C, (C ∈ cfiF G e₀ ∨ C ∈ lsS ++ ls₀) ∧
              C ⊆ insert (litAB G r e_par)
                (((Finset.univ.erase e_par) \ S).image (fun e => litAA G r e) ∪ Chords) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty =>
          refine ⟨[], hls₀, by simp, C₀, hC₀, ?_⟩
          refine hC₀sub.trans ?_
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hx'))
        | @insert e S' heNot ihS =>
          have heEr : e ∈ Finset.univ.erase e_par := hS (Finset.mem_insert_self e S')
          have he_ne_par : e ≠ e_par := (Finset.mem_erase.1 heEr).1
          obtain ⟨lsS, hlsS, hlenS, C, hC, hCsub⟩ :=
            ihS ((Finset.subset_insert e S').trans hS)
          let w := Classical.choose (hother r e)
          have hw_spec : r ≠ w ∧ e.1 = s(r, w) ∧ G.Adj r w :=
            Classical.choose_spec (hother r e)
          have hrw_ne : r ≠ w := hw_spec.1
          have he_eq : e.1 = s(r, w) := hw_spec.2.1
          have hsdiff_sub : ∀ x, x ∈ C.erase (litAA G r e) →
              x ∈ insert (litAB G r e_par)
                (((Finset.univ.erase e_par) \ insert e S').image (fun f => litAA G r f) ∪
                  Chords) := by
            intro x hx
            obtain ⟨hxne, hxC⟩ := Finset.mem_erase.1 hx
            rcases Finset.mem_insert.1 (hCsub hxC) with rfl | hxU
            · exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem ?_
              rcases Finset.mem_union.1 hxU with hxImg | hxCh
              · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hxImg
                have hfe : f ≠ e := fun h => hxne (by rw [h])
                refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, ?_, rfl⟩)
                obtain ⟨hfEr, hfS'⟩ := Finset.mem_sdiff.1 hf
                exact Finset.mem_sdiff.2 ⟨hfEr, by simp [hfe, hfS']⟩
              · exact Finset.mem_union_right _ hxCh
          by_cases heT : e.1 ∈ T.edgeSet
          · -- Child edge in `T`
            have hTrw : T.Adj r w := by
              rw [← SimpleGraph.mem_edgeSet, ← he_eq]
              exact heT
            have hw_ne_par : w ≠ par := by
              intro hwp
              apply he_ne_par
              exact Subtype.ext (he_eq.trans (by rw [hwp]))
            have hsub_ch : subTree T w r ⊆ (subTree T r par).erase r :=
              subTree_child_subset hTacyc hrpar hTrw hw_ne_par
            have hcard_lt : (subTree T w r).card < k := by
              have hle := Finset.card_le_card hsub_ch
              rw [Finset.card_erase_of_mem (self_mem_subTree T r par), hk] at hle
              have hpos : 0 < k := by
                rw [← hk]
                exact Finset.card_pos.2 ⟨r, self_mem_subTree T r par⟩
              omega
            have he₀_ch : ∀ a b, s(a, b) = e₀ → ¬ (a ∈ subTree T w r ∧ b ∈ subTree T w r) :=
              fun a b hab ⟨ha, hb⟩ => he₀_out a b hab
                ⟨Finset.erase_subset _ _ (hsub_ch ha), Finset.erase_subset _ _ (hsub_ch hb)⟩
            have he_ne_e₀ : e.1 ≠ e₀ := by
              intro hee₀
              have hr_in : r ∈ subTree T r par := self_mem_subTree T r par
              have hw_in : w ∈ subTree T r par :=
                Finset.erase_subset _ _ (hsub_ch (self_mem_subTree T w r))
              exact he₀_out r w (he_eq.symm.trans hee₀) ⟨hr_in, hw_in⟩
            obtain ⟨ls_ch, hls_ch, hlen_ch, D_ch, hD_ch, hD_ch_sub⟩ :=
              ih (subTree T w r).card hcard_lt w r hTrw.symm rfl he₀_ch
            have hcomb_der : IsResDerivation (cfiF G e₀) (ls_ch ++ (lsS ++ ls₀)) :=
              hlsS.append hls_ch
            let ew : IncEdge G w :=
              ⟨s(w, r), SimpleGraph.mem_edgeFinset.2 (hTle hTrw.symm), Sym2.mem_mk_left w r⟩
            have hew_eq : ew.1 = e.1 := Sym2.eq_swap.trans he_eq.symm
            have hC' : C ∈ cfiF G e₀ ∨ C ∈ ls_ch ++ (lsS ++ ls₀) :=
              hC.imp id (List.mem_append_right ls_ch)
            have hD' : D_ch ∈ cfiF G e₀ ∨ D_ch ∈ ls_ch ++ (lsS ++ ls₀) :=
              hD_ch.imp id (List.mem_append_left (lsS ++ ls₀))
            obtain ⟨ls_el, hls_el, hlen_el, C', hC'mem, hC'sub⟩ :=
              elim_child_edge G e₀ hcomb_der hrw_ne.symm ew e hew_eq
                (hew_eq.symm ▸ he_ne_e₀) hC' hD' hD_ch_sub
            refine ⟨ls_el ++ ls_ch ++ lsS, by simpa [List.append_assoc] using hls_el, ?_, C',
              by simpa [List.append_assoc] using hC'mem, ?_⟩
            · rw [List.length_append, List.length_append, Finset.card_insert_of_notMem heNot,
                Finset.sum_insert heNot]
              simp only [heT, ↓reduceIte]
              dsimp only [w] at hlen_ch
              omega
            · intro x hx
              rcases Finset.mem_union.1 (hC'sub hx) with hxEr | hxCh
              · exact hsdiff_sub x hxEr
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxCh)
          · -- Non-tree chord edge `e.1 ∉ T.edgeSet`
            have he_ne_e₀ : e.1 ≠ e₀ := fun h => heT (h ▸ he₀T)
            have he_chord : e.1 ∈ chordEdges := Finset.mem_filter.2 ⟨e.2.1, heT⟩
            let q := rep e.1 e.2.1
            let eq : IncEdge G q := repInc e.1 e.2.1
            have hq_lit : litAA G q eq ∈ Chords := by
              refine Finset.mem_image.2 ⟨e.1, he_chord, ?_⟩
              simp only [chordLitOpt, dite_eq_left e.2.1, q, eq]
            by_cases hrq : r = q
            · have he_eq_q : litAA G r e = litAA G q eq := by
                have haux : ∀ (v₁ v₂ : V) (e₁ : IncEdge G v₁) (e₂ : IncEdge G v₂),
                    v₁ = v₂ → e₁.1 = e₂.1 → litAA G v₁ e₁ = litAA G v₂ e₂ := by
                  rintro v _ e₁ e₂ rfl h
                  have : e₁ = e₂ := Subtype.ext h
                  rw [this]
                exact haux r q e eq hrq rfl
              refine ⟨lsS, hlsS, ?_, C, hC, ?_⟩
              · rw [Finset.card_insert_of_notMem heNot, Finset.sum_insert heNot]
                simp only [heT, ↓reduceIte]
                omega
              · intro x hx
                by_cases hxeq : x = litAA G r e
                · rw [hxeq, he_eq_q]
                  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq_lit)
                · exact hsdiff_sub x (Finset.mem_erase.2 ⟨hxeq, hx⟩)
            · obtain ⟨ls₁, hls₁, hlen₁, C', hC', hC'sub⟩ :=
                transfer_litAA_across_edge G e₀ hlsS hrq e eq rfl he_ne_e₀ hC
              refine ⟨ls₁ ++ lsS, by simpa [List.append_assoc] using hls₁, ?_, C',
                by simpa [List.append_assoc] using hC', ?_⟩
              · rw [List.length_append, Finset.card_insert_of_notMem heNot,
                  Finset.sum_insert heNot]
                simp only [heT, ↓reduceIte]
                omega
              · intro x hx
                rcases Finset.mem_insert.1 (hC'sub hx) with rfl | hxEr
                · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq_lit)
                · exact hsdiff_sub x hxEr
      -- Instantiate `hprocess` at `S = Finset.univ.erase e_par`
      obtain ⟨lsS, hlsS, hlenS, C, hC, hCsub⟩ :=
        hprocess (Finset.univ.erase e_par) (Finset.Subset.refl _)
      -- Bound the sum of child subtree weights by `∑ v ∈ (subTree T r par).erase r, vertWeight v`
      let childEdges : Finset (IncEdge G r) :=
        (Finset.univ.erase e_par).filter (fun e => e.1 ∈ T.edgeSet)
      have hchild_sum : ∑ e ∈ Finset.univ.erase e_par,
          (if e.1 ∈ T.edgeSet then
            ∑ v ∈ subTree T (Classical.choose (hother r e)) r, vertWeight v else 0) ≤
          ∑ v ∈ (subTree T r par).erase r, vertWeight v := by
        rw [← Finset.sum_filter]
        have hdisj : Set.PairwiseDisjoint (childEdges : Set (IncEdge G r))
            (fun e => subTree T (Classical.choose (hother r e)) r) := by
          intro e₁ he₁ e₂ he₂ hne
          have h1 := Classical.choose_spec (hother r e₁)
          have h2 := Classical.choose_spec (hother r e₂)
          have hT1 : T.Adj r (Classical.choose (hother r e₁)) := by
            rw [← SimpleGraph.mem_edgeSet, ← h1.2.1]
            exact (Finset.mem_filter.1 he₁).2
          have hT2 : T.Adj r (Classical.choose (hother r e₂)) := by
            rw [← SimpleGraph.mem_edgeSet, ← h2.2.1]
            exact (Finset.mem_filter.1 he₂).2
          have hne_w : Classical.choose (hother r e₁) ≠ Classical.choose (hother r e₂) := by
            intro heq
            apply hne
            exact Subtype.ext (h1.2.1.trans (by rw [heq]; exact h2.2.1.symm))
          exact subTree_children_disjoint hTacyc hT1 hT2 hne_w
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum_of_subset (f := vertWeight) ?_
        intro v hv
        obtain ⟨e, he, hv_sub⟩ := Finset.mem_biUnion.1 hv
        have he_spec := Classical.choose_spec (hother r e)
        have hTe : T.Adj r (Classical.choose (hother r e)) := by
          rw [← SimpleGraph.mem_edgeSet, ← he_spec.2.1]
          exact (Finset.mem_filter.1 he).2
        have hw_ne_par : Classical.choose (hother r e) ≠ par := by
          intro hwp
          have he_ne := (Finset.mem_erase.1 (Finset.mem_filter.1 he).1).1
          exact he_ne (Subtype.ext (he_spec.2.1.trans (by rw [hwp])))
        exact subTree_child_subset hTacyc hrpar hTe hw_ne_par hv_sub
      refine ⟨lsS ++ ls₀, hlsS, ?_, C, hC, ?_⟩
      · have hsplit := Finset.add_sum_erase (subTree T r par) vertWeight
          (self_mem_subTree T r par)
        have her_le : (Finset.univ.erase e_par).card ≤ Fintype.card (IncEdge G r) :=
          (Finset.card_le_univ _).trans (by simp)
        have hvw_r : vertWeight r =
            Fintype.card (EvenSubset (IncEdge G r)) + 4 * Fintype.card (IncEdge G r) := rfl
        rw [List.length_append]
        omega
      · refine hCsub.trans ?_
        rw [Finset.sdiff_self, Finset.image_empty, Finset.empty_union]
  -- Instantiate Step 1 on the two sides `u₀, v₀` of the twisted edge `e₀ = s(u₀, v₀)`
  have he₀_ends : ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ e₀ = s(u₀, v₀) ∧ T.Adj u₀ v₀ := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hTuv : T.Adj u v := (SimpleGraph.mem_edgeSet T).1 he₀T
      exact ⟨u, v, hTuv.ne, rfl, hTuv⟩
  obtain ⟨u₀, v₀, huv₀, he₀_eq, hTu₀v₀⟩ := he₀_ends
  have he₀_out_u : ∀ a b, s(a, b) = e₀ → ¬ (a ∈ subTree T u₀ v₀ ∧ b ∈ subTree T u₀ v₀) := by
    intro a b hab ⟨ha, hb⟩
    rw [he₀_eq, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact other_notMem_subTree hTacyc hTu₀v₀ hb
    · exact other_notMem_subTree hTacyc hTu₀v₀ ha
  have he₀_out_v : ∀ a b, s(a, b) = e₀ → ¬ (a ∈ subTree T v₀ u₀ ∧ b ∈ subTree T v₀ u₀) := by
    intro a b hab ⟨ha, hb⟩
    rw [he₀_eq, Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact other_notMem_subTree hTacyc hTu₀v₀.symm ha
    · exact other_notMem_subTree hTacyc hTu₀v₀.symm hb
  obtain ⟨ls_u, hls_u, hlen_u, D_u, hD_u, hD_u_sub⟩ :=
    htree_ind (subTree T u₀ v₀).card u₀ v₀ hTu₀v₀ rfl he₀_out_u
  obtain ⟨ls_v, hls_v, hlen_v, D_v, hD_v, hD_v_sub⟩ :=
    htree_ind (subTree T v₀ u₀).card v₀ u₀ hTu₀v₀.symm rfl he₀_out_v
  -- Combine `D_u` and `D_v` across the twisted edge `e₀` in at most `4` steps for `D_r ⊆ Chords`
  have hcomb_uv : IsResDerivation (cfiF G e₀) (ls_v ++ ls_u) := hls_u.append hls_v
  let eu₀ : IncEdge G u₀ :=
    ⟨s(u₀, v₀), SimpleGraph.mem_edgeFinset.2 (hTle hTu₀v₀), Sym2.mem_mk_left u₀ v₀⟩
  let ev₀ : IncEdge G v₀ :=
    ⟨s(v₀, u₀), SimpleGraph.mem_edgeFinset.2 (hTle hTu₀v₀.symm), Sym2.mem_mk_left v₀ u₀⟩
  have hroot : ∃ ls_r, IsResDerivation (cfiF G e₀) (ls_r ++ (ls_v ++ ls_u)) ∧ ls_r.length ≤ 4 ∧
      ∃ D_r, (D_r ∈ cfiF G e₀ ∨ D_r ∈ ls_r ++ (ls_v ++ ls_u)) ∧ D_r ⊆ Chords := by
    obtain ⟨ls1, hls1, hlen1, D1, hD1, hD1sub⟩ := flip_litAB_to_posAA G e₀ hcomb_uv eu₀
      (hD_u.imp id (List.mem_append_right ls_v)) hD_u_sub
    by_cases h1 : posAA G u₀ eu₀ ∈ D1
    · obtain ⟨ls2, hls2, hlen2, D2, hD2, hD2sub⟩ := flip_litAB_to_posAA G e₀ hls1 ev₀
        (hD_v.imp id (fun hm => List.mem_append_right ls1 (List.mem_append_left ls_u hm))) hD_v_sub
      by_cases h2 : posAA G v₀ ev₀ ∈ D2
      · let t3 : SetClause (CFIVertex G × CFIVertex G) := {litAA G u₀ eu₀, litAA G v₀ ev₀}
        have ht3 : t3 ∈ cfiF G e₀ :=
          cfi_twisted_aa_aa_mem G e₀ huv₀ eu₀ ev₀ Sym2.eq_swap he₀_eq.symm
        have hD1' : D1 ∈ cfiF G e₀ ∨ D1 ∈ ls2 ++ (ls1 ++ (ls_v ++ ls_u)) :=
          hD1.imp id (List.mem_append_right ls2)
        let E1 := resolvent D1 t3 (posAA G u₀ eu₀)
        have hls3 : IsResDerivation (cfiF G e₀) (E1 :: (ls2 ++ (ls1 ++ (ls_v ++ ls_u)))) :=
          hls2.resolvent (posAA G u₀ eu₀) hD1' (Or.inl ht3) h1 (Finset.mem_insert_self _ _)
        have hE1sub : E1 ⊆ insert (litAA G v₀ ev₀) Chords := by
          intro x hx
          rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
          · rcases Finset.mem_insert.1 (hD1sub hx1) with rfl | hxCh
            · exact (hne rfl).elim
            · exact Finset.mem_insert_of_mem hxCh
          · simp only [t3, Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact (hne rfl).elim
            · exact Finset.mem_insert_self _ _
        by_cases h3 : litAA G v₀ ev₀ ∈ E1
        · let E2 := resolvent D2 E1 (posAA G v₀ ev₀)
          have hD2' : D2 ∈ cfiF G e₀ ∨ D2 ∈ E1 :: (ls2 ++ (ls1 ++ (ls_v ++ ls_u))) :=
            hD2.imp id (List.mem_cons_of_mem E1)
          refine ⟨E2 :: E1 :: (ls2 ++ ls1), ?_, ?_, E2, Or.inr (List.mem_cons_self ..), ?_⟩
          · simpa [List.cons_append, List.append_assoc] using
              hls3.resolvent (posAA G v₀ ev₀) hD2' (Or.inr (List.mem_cons_self ..)) h2 h3
          · simp only [List.length_cons, List.length_append]
            omega
          · intro x hx
            rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
            · rcases Finset.mem_insert.1 (hD2sub hx1) with rfl | hxCh
              · exact (hne rfl).elim
              · exact hxCh
            · rcases Finset.mem_insert.1 (hE1sub hx2) with rfl | hxCh
              · exact (hne rfl).elim
              · exact hxCh
        · refine ⟨E1 :: (ls2 ++ ls1), by simpa [List.cons_append, List.append_assoc] using hls3, ?_,
            E1, Or.inr (List.mem_cons_self ..), ?_⟩
          · simp only [List.length_cons, List.length_append]
            omega
          · intro x hx
            rcases Finset.mem_insert.1 (hE1sub hx) with rfl | hxCh
            · exact (h3 hx).elim
            · exact hxCh
      · refine ⟨ls2 ++ ls1, by simpa [List.append_assoc] using hls2, ?_, D2,
          by simpa [List.append_assoc] using hD2, ?_⟩
        · rw [List.length_append]
          omega
        · intro x hx
          rcases Finset.mem_insert.1 (hD2sub hx) with rfl | hxCh
          · exact (h2 hx).elim
          · exact hxCh
    · refine ⟨ls1, hls1, by omega, D1, hD1, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 (hD1sub hx) with rfl | hxCh
      · exact (h1 hx).elim
      · exact hxCh
  obtain ⟨ls_r, hls_r, hlen_r, D_r, hD_r, hD_r_sub⟩ := hroot
  -- Step 2: eliminate every chord literal in `D_r ⊆ Chords` via SRC-I fundamental-cycle symmetries
  have hsrci_elim : ∀ (S : Finset (Sym2 V)), S ⊆ chordEdges →
      ∀ {ls : List (SetClause (CFIVertex G × CFIVertex G))}
        {D : SetClause (CFIVertex G × CFIVertex G)},
      IsSRCI (cfiF G e₀) ls → (D ∈ cfiF G e₀ ∨ D ∈ ls) → D ⊆ S.image chordLitOpt →
      ∃ ls_ext, IsSRCI (cfiF G e₀) (ls_ext ++ ls) ∧ ls_ext.length ≤ 3 * S.card ∧
        ((∅ : SetClause (CFIVertex G × CFIVertex G)) ∈ cfiF G e₀ ∨ ∅ ∈ ls_ext ++ ls) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ ls D hls hD hDsub
      rw [Finset.image_empty, Finset.subset_empty] at hDsub
      subst hDsub
      exact ⟨[], hls, by simp, hD⟩
    | @insert e S' heNot ihS =>
      intro hSsub ls D hls hD hDsub
      have heChord : e ∈ chordEdges := hSsub (Finset.mem_insert_self e S')
      have hS'sub : S' ⊆ chordEdges := (Finset.subset_insert e S').trans hSsub
      by_cases hlmem : chordLitOpt e ∈ D
      · obtain ⟨heG, heNotT⟩ := Finset.mem_filter.1 heChord
        -- Build fundamental cycle `C_e` for chord `e`
        have hC_ex : ∃ C : Finset (Sym2 V), e ∈ C ∧
            (∀ f ∈ C, f = e ∨ f ∈ T.edgeSet) ∧
            ∀ v : V, Even
              ((Finset.univ : Finset (IncEdge G v)).filter (fun f => f.1 ∈ C)).card := by
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.1 heG
            exact exists_fundamental_cycle G T hTle hxy heNotT (hTmax hxy heNotT)
        obtain ⟨C_e, heCe, hCe_sub, hCe_even⟩ := hC_ex
        let β₀ := cfiEulerAut G (fun f => decide (f = e₀)) C_e hCe_even
        let β : ColoredAut (twistedCfiGraph G e₀) :=
          { toIso :=
              { toEquiv := β₀.toIso.toEquiv
                map_rel_iff' := by
                  intro x y
                  simp only [twistedCfiGraph_adj]
                  exact β₀.toIso.map_rel_iff }
            map_color := fun x => by
              simp only [twistedCfiGraph_color]
              exact β₀.map_color x }
        let σ : LiteralRenaming (CFIVertex G × CFIVertex G) := rightAutRenaming (CFIVertex G) β
        have hσ_sym : σ.IsSymmetry (cfiF G e₀) :=
          isSymmetry_rightAutRenaming (cfiGraph G) (twistedCfiGraph G e₀) β
        let u := rep e heG
        let eu : IncEdge G u := repInc e heG
        have hlit_e : chordLitOpt e = litAA G u eu := by
          simp only [chordLitOpt, dite_eq_left heG, u, eu]
        let D₁ := σ.mapClause D
        have hls₁ : IsSRCI (cfiF G e₀) (D₁ :: ls) := hls.symm σ hD hσ_sym
        have hβ_apply_a : ∀ (v : V) (ev : IncEdge G v),
            β.toIso (.a v ev) = if ev.1 ∈ C_e then .b v ev else .a v ev := fun v ev =>
          cfiEulerAut_apply_a G (fun f => decide (f = e₀)) C_e hCe_even v ev
        have hD₁_mem : litAB G u eu ∈ D₁ := by
          rw [LiteralRenaming.mem_mapClause]
          refine ⟨litAA G u eu, hlit_e ▸ hlmem, ?_⟩
          simp only [σ, rightAutRenaming_apply, litAA, litAB, hβ_apply_a, eu, repInc, heCe,
            ↓reduceIte]
        have hD₁_sub : D₁ ⊆ insert (litAB G u eu) (S'.image chordLitOpt) := by
          intro x hx
          obtain ⟨l, hlD, rfl⟩ := (LiteralRenaming.mem_mapClause σ D x).1 hx
          obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.1 (hDsub hlD)
          rcases Finset.mem_insert.1 hfS with rfl | hfS'
          · rw [hlit_e]
            have : σ.toEquiv (litAA G u eu) = litAB G u eu := by
              simp only [σ, rightAutRenaming_apply, litAA, litAB, hβ_apply_a, eu, repInc, heCe,
                ↓reduceIte]
            rw [this]
            exact Finset.mem_insert_self _ _
          · have hfChord : f ∈ chordEdges := hS'sub hfS'
            obtain ⟨hfG, hfNotT⟩ := Finset.mem_filter.1 hfChord
            have hfNotCe : f ∉ C_e := by
              intro hfCe
              rcases hCe_sub f hfCe with rfl | hfT
              · exact heNot hfS'
              · exact hfNotT hfT
            have hfix : σ.toEquiv (chordLitOpt f) = chordLitOpt f := by
              simp only [chordLitOpt, dite_eq_left hfG, σ, rightAutRenaming_apply, litAA,
                hβ_apply_a, repInc, hfNotCe, ↓reduceIte]
            rw [hfix]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hfS')
        let t1 : SetClause (CFIVertex G × CFIVertex G) := {posAA G u eu, posAB G u eu}
        have ht1 : t1 ∈ cfiF G e₀ := cfi_pair_type1_mem G e₀ u eu
        let D₂ := resolvent t1 D₁ (posAB G u eu)
        have hls₂ : IsSRCI (cfiF G e₀) (D₂ :: D₁ :: ls) :=
          hls₁.resolvent (posAB G u eu) (Or.inl ht1) (Or.inr (List.mem_cons_self ..))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hD₁_mem
        have hD₂_sub : D₂ ⊆ insert (posAA G u eu) (S'.image chordLitOpt) := by
          intro x hx
          rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
          · simp only [t1, Finset.mem_insert, Finset.mem_singleton] at hx1
            rcases hx1 with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact (hne rfl).elim
          · rcases Finset.mem_insert.1 (hD₁_sub hx2) with rfl | hxS'
            · exact (hne rfl).elim
            · exact Finset.mem_insert_of_mem hxS'
        by_cases hpos : posAA G u eu ∈ D₂
        · let D₃ := resolvent D₂ D (posAA G u eu)
          have hD_in : D ∈ cfiF G e₀ ∨ D ∈ D₂ :: D₁ :: ls :=
            hD.imp id (fun hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
          have hneg_in : (posAA G u eu).negate ∈ D := by
            change litAA G u eu ∈ D
            rw [← hlit_e]
            exact hlmem
          have hls₃ : IsSRCI (cfiF G e₀) (D₃ :: D₂ :: D₁ :: ls) :=
            hls₂.resolvent (posAA G u eu) (Or.inr (List.mem_cons_self ..)) hD_in hpos hneg_in
          have hD₃_sub : D₃ ⊆ S'.image chordLitOpt := by
            intro x hx
            rcases mem_resolvent.1 hx with ⟨hne, hx1⟩ | ⟨hne, hx2⟩
            · rcases Finset.mem_insert.1 (hD₂_sub hx1) with rfl | hxS'
              · exact (hne rfl).elim
              · exact hxS'
            · obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.1 (hDsub hx2)
              rcases Finset.mem_insert.1 hfS with rfl | hfS'
              · exact (hne hlit_e).elim
              · exact Finset.mem_image_of_mem _ hfS'
          obtain ⟨ls_ext, hder_ext, hlen_ext, hempty⟩ :=
            ihS hS'sub hls₃ (Or.inr (List.mem_cons_self ..)) hD₃_sub
          refine ⟨ls_ext ++ [D₃, D₂, D₁], by simpa [List.append_assoc] using hder_ext, ?_,
            by simpa [List.append_assoc] using hempty⟩
          rw [List.length_append, Finset.card_insert_of_notMem heNot]
          simp only [List.length_cons, List.length_nil]
          omega
        · have hD₂_S' : D₂ ⊆ S'.image chordLitOpt := by
            intro x hx
            rcases Finset.mem_insert.1 (hD₂_sub hx) with rfl | hxS'
            · exact (hpos hx).elim
            · exact hxS'
          obtain ⟨ls_ext, hder_ext, hlen_ext, hempty⟩ :=
            ihS hS'sub hls₂ (Or.inr (List.mem_cons_self ..)) hD₂_S'
          refine ⟨ls_ext ++ [D₂, D₁], by simpa [List.append_assoc] using hder_ext, ?_,
            by simpa [List.append_assoc] using hempty⟩
          rw [List.length_append, Finset.card_insert_of_notMem heNot]
          simp only [List.length_cons, List.length_nil]
          omega
      · have hD_S' : D ⊆ S'.image chordLitOpt := by
          intro x hx
          obtain ⟨f, hfS, rfl⟩ := Finset.mem_image.1 (hDsub hx)
          rcases Finset.mem_insert.1 hfS with rfl | hfS'
          · exact (hlmem hx).elim
          · exact Finset.mem_image_of_mem _ hfS'
        obtain ⟨ls_ext, hder_ext, hlen_ext, hempty⟩ := ihS hS'sub hls hD hD_S'
        refine ⟨ls_ext, hder_ext, ?_, hempty⟩
        rw [Finset.card_insert_of_notMem heNot]
        omega
  obtain ⟨ls_ext, hder_final, hlen_ext, hempty⟩ :=
    hsrci_elim chordEdges (Finset.Subset.refl _) (isSRCI_of_isResDerivation hls_r) hD_r hD_r_sub
  -- Assemble the final linear bound `≤ 8 * |F(X(G), X̃(G))|`
  rw [srciDerivesIn_iff]
  refine ⟨ls_ext ++ (ls_r ++ (ls_v ++ ls_u)), hder_final, ?_, ?_⟩
  · have hdisj_uv : Disjoint (subTree T u₀ v₀) (subTree T v₀ u₀) :=
      subTree_symm_disjoint hTacyc hTu₀v₀
    have htree_sum : (∑ v ∈ subTree T u₀ v₀, vertWeight v) +
        (∑ v ∈ subTree T v₀ u₀, vertWeight v) ≤ ∑ v : V, vertWeight v := by
      rw [← Finset.sum_union hdisj_uv]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hchord_le : chordEdges.card ≤ ∑ v : V, Fintype.card (IncEdge G v) := by
      have hcard_sig : ∑ v : V, Fintype.card (IncEdge G v) = Fintype.card (Σ v : V, IncEdge G v) :=
        (Fintype.card_sigma).symm
      rw [hcard_sig]
      let emb : { e : Sym2 V // e ∈ G.edgeFinset } ↪ (Σ v : V, IncEdge G v) :=
        { toFun := fun e => ⟨rep e.1 e.2, repInc e.1 e.2⟩
          inj' := fun e₁ e₂ h => by
            have hv : (⟨rep e₁.1 e₁.2, repInc e₁.1 e₁.2⟩ : Σ v : V, IncEdge G v).2.1 =
                (⟨rep e₂.1 e₂.2, repInc e₂.1 e₂.2⟩ : Σ v : V, IncEdge G v).2.1 :=
              congrArg (fun p => p.2.1) h
            exact Subtype.ext hv }
      calc chordEdges.card ≤ G.edgeFinset.card := Finset.card_filter_le _ _
        _ = Fintype.card { e : Sym2 V // e ∈ G.edgeFinset } := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (Σ v : V, IncEdge G v) := Fintype.card_le_of_injective emb emb.injective
    have hvert_card := card_cfiVertex_eq G
    have hcfi_le : Fintype.card (CFIVertex G) ≤
        (isoFormula (cfiGraph G) (twistedCfiGraph G e₀)).card :=
      card_cfiVertex_le_card_cfiF G e₀
    have hcfi_pos : 1 ≤ Fintype.card (CFIVertex G) :=
      Fintype.card_pos_iff.2 ⟨.a u₀ eu₀⟩
    have hsum_bound : (∑ v : V, vertWeight v) + 3 * ∑ v : V, Fintype.card (IncEdge G v) ≤
        4 * Fintype.card (CFIVertex G) := by
      have hadd : (∑ v : V, vertWeight v) + 3 * ∑ v : V, Fintype.card (IncEdge G v) =
          ∑ v : V, (Fintype.card (EvenSubset (IncEdge G v)) + 7 * Fintype.card (IncEdge G v)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          dsimp only [vertWeight]
          ring
      rw [hvert_card, hadd, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => by omega
    simp only [List.length_append]
    omega
  · intro c hc
    rw [Finset.mem_singleton.1 hc]
    exact hempty

/-- Unconditional non-degenerate joint non-vacuity witness for **Theorem 18** on the triangle
graph `K₃` (3 vertices, 3 edges, nontrivial cycle and degree-2 CFI gadgets). -/
theorem theorem_18_triangle_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let e₀ : Sym2 (Fin 3) := s((0 : Fin 3), (1 : Fin 3))
    e₀ ∈ G.edgeFinset ∧
      IsEmpty (ColoredIso (cfiGraph G) (twistedCfiGraph G e₀)) ∧
      SRCIDerivesIn (isoFormula (cfiGraph G) (twistedCfiGraph G e₀))
        (8 * (isoFormula (cfiGraph G) (twistedCfiGraph G e₀)).card) {∅} := by
  have he₀ : s((0 : Fin 3), (1 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    decide
  exact ⟨he₀, isEmpty_coloredIso_cfi_twisted (⊤ : SimpleGraph (Fin 3)) he₀,
    theorem_18 (⊤ : SimpleGraph (Fin 3)) he₀⟩

end Papers.lipics_stacs_2021_58
