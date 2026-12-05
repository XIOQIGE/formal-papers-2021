module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.DigraphThm
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation

/-!
# Treewidth-to-Factor-Tree Reduction (Claim 10, Forward Direction)

Provides reusable `SimpleGraph.IsTree` combinators (`attachLeavesGraph`, `subdivideGraph`) and
proves the forward direction `(1) → (2)` of Claim 10 (`main.tex:1085-1123`): if two finite
`σ`-structures `A` and `B` have equal homomorphism counts from all finite `σ`-structures of
treewidth `< k` (with `1 ≤ k` and `∀ R, σ.arity R ≤ k`), then `A*_k` and `B*_k` have equal
homomorphism counts from all finite `σ*_k`-ftrees.

## Main definitions

* `attachLeavesGraph`, `subdivideGraph`: tree-preserving graph operations used in Claim 10.

## Main results

* `isTree_attachLeaves`, `isTree_subdivide`: preservation of `SimpleGraph.IsTree`.
* `ftree_to_treewidth_homCount`: forward direction `(1) → (2)` of Claim 10.
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Reusable `SimpleGraph.IsTree` combinators -/

private lemma last_edge_mem_edges {γ : Type*} {H : SimpleGraph γ} {x y : γ}
    (p : H.Walk x y) (hp : ¬p.Nil) : ∃ z, H.Adj z y ∧ s(z, y) ∈ p.edges := by
  induction p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | @cons u v w hadj rest ih =>
    cases rest with
    | nil => exact ⟨u, hadj, by simp⟩
    | @cons _ v' _ hadj' rest' =>
      obtain ⟨z, hz, hmem⟩ := ih (by intro h; cases h)
      exact ⟨z, hz, List.mem_cons_of_mem _ hmem⟩

private lemma isCycle_not_unique_neighbor {γ : Type*} {H : SimpleGraph γ}
    {w u₀ : γ} (huniq : ∀ x, H.Adj w x → x = u₀)
    {v : γ} (c : H.Walk v v) (hc : c.IsCycle) : w ∉ c.support := by
  intro hw
  classical
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  cases hc'eq : c' with
  | nil => exact hc'.ne_nil hc'eq
  | @cons _ x _ hadj p =>
    have hx : x = u₀ := huniq x hadj
    subst x
    have hnodup : (SimpleGraph.Walk.cons hadj p).edges.Nodup := by
      rw [← hc'eq]; exact hc'.isTrail.edges_nodup
    have hnotmem : s(w, u₀) ∉ p.edges := (List.nodup_cons.1 hnodup).1
    have hp_not_nil : ¬p.Nil := by
      intro hnil
      have hlen : (SimpleGraph.Walk.cons hadj p).length ≥ 3 := by
        rw [← hc'eq]; exact hc'.three_le_length
      cases hnil; simp at hlen
    obtain ⟨z, hz, hmem⟩ := last_edge_mem_edges p hp_not_nil
    have hzu : z = u₀ := huniq z hz.symm
    subst z
    rw [Sym2.eq_swap] at hmem
    exact hnotmem hmem

/-- Graph obtained from `G` on `α` by attaching a leaf for each `b : β` to `parent b : α`. -/
def attachLeavesGraph {α β : Type*} (G : SimpleGraph α) (parent : β → α) :
    SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | .inl a₁, .inl a₂ => G.Adj a₁ a₂
    | .inl a, .inr b => parent b = a
    | .inr b, .inl a => parent b = a
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by cases x with | inl a => exact G.loopless.irrefl a h | inr _ => exact h⟩

/-- Adjacency of two left vertices in `attachLeavesGraph`. -/
theorem attachLeavesGraph_adj_inl_inl {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {a₁ a₂ : α} : (attachLeavesGraph G parent).Adj (.inl a₁) (.inl a₂) ↔ G.Adj a₁ a₂ :=
  Iff.rfl

/-- Adjacency between a left vertex and an attached leaf in `attachLeavesGraph`. -/
theorem attachLeavesGraph_adj_inl_inr {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {a : α} {b : β} : (attachLeavesGraph G parent).Adj (.inl a) (.inr b) ↔ parent b = a :=
  Iff.rfl

/-- Adjacency between an attached leaf and a left vertex in `attachLeavesGraph`. -/
theorem attachLeavesGraph_adj_inr_inl {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {b : β} {a : α} : (attachLeavesGraph G parent).Adj (.inr b) (.inl a) ↔ parent b = a :=
  Iff.rfl

/-- No two attached leaves are adjacent in `attachLeavesGraph`. -/
theorem not_attachLeavesGraph_adj_inr_inr {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {b₁ b₂ : β} : ¬(attachLeavesGraph G parent).Adj (.inr b₁) (.inr b₂) :=
  id

private def walk_lift_inl_attachLeaves {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {a₁ a₂ : α} (w : G.Walk a₁ a₂) : (attachLeavesGraph G parent).Walk (.inl a₁) (.inl a₂) :=
  w.map { toFun := Sum.inl, map_rel' := fun h ↦ h }

private lemma walk_support_eq_cons_tail {α : Type*} {G : SimpleGraph α} {a b : α}
    (w : G.Walk a b) : w.support = a :: w.support.tail := by
  cases w <;> rfl

private lemma walk_drop_inl_attachLeaves {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {a₁ a₂ : α} (w : (attachLeavesGraph G parent).Walk (.inl a₁) (.inl a₂))
    (hno : ∀ b : β, Sum.inr b ∉ w.support) :
    ∃ p : G.Walk a₁ a₂, p.support.map Sum.inl = w.support ∧ p.length = w.length := by
  generalize hx : (Sum.inl a₁ : α ⊕ β) = x at w hno
  generalize hy : (Sum.inl a₂ : α ⊕ β) = y at w
  induction w generalizing a₁ a₂ with
  | nil =>
    cases Sum.inl.inj (hx.trans hy.symm)
    exact ⟨SimpleGraph.Walk.nil, by simp [hx], rfl⟩
  | @cons u v z hadj rest ih =>
    subst hx
    cases v with
    | inl a' =>
      have hno' : ∀ b : β, Sum.inr b ∉ rest.support := fun b hm ↦ hno b (List.mem_cons_of_mem _ hm)
      obtain ⟨p, hsup, hlen⟩ := ih rfl hy hno'
      have hadjG : G.Adj a₁ a' := hadj
      refine ⟨SimpleGraph.Walk.cons hadjG p, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hsup]
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen]
    | inr b =>
      exact (hno b (List.mem_cons_of_mem _ rest.start_mem_support)).elim

private lemma walk_edges_eq_map_of_support_map {α β : Type*} {G : SimpleGraph α} {parent : β → α}
    {a₁ a₂ : α} (p : G.Walk a₁ a₂) (c : (attachLeavesGraph G parent).Walk (.inl a₁) (.inl a₂))
    (hsup : p.support.map Sum.inl = c.support) :
    c.edges = p.edges.map (Sym2.map Sum.inl) := by
  induction p with
  | nil =>
    cases c with
    | nil => rfl
    | cons _ _ => simp at hsup
  | @cons u v z hadj rest ih =>
    cases c with
    | nil => simp at hsup
    | @cons _ v' _ hadj' rest' =>
      simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hsup
      have hv : Sum.inl v = v' := by
        have h0 := hsup.2
        rw [walk_support_eq_cons_tail rest, walk_support_eq_cons_tail rest',
          List.map_cons, List.cons.injEq] at h0
        exact h0.1
      cases hv
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons]
      exact congrArg₂ List.cons rfl (ih rest' hsup.2)

/-- Attaching leaves to a tree preserves `SimpleGraph.IsTree`. -/
theorem isTree_attachLeaves {α β : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (parent : β → α) : (attachLeavesGraph G parent).IsTree := by
  let H := attachLeavesGraph G parent
  have hconn : H.Connected := by
    obtain ⟨a₀⟩ := hG.connected.nonempty
    refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl a₀⟩
    have hto : ∀ z : α ⊕ β, H.Reachable z (.inl a₀) := fun z ↦ by
      cases z with
      | inl a => exact ⟨walk_lift_inl_attachLeaves (hG.connected a a₀).some⟩
      | inr b =>
        have hstep : H.Adj (.inr b) (.inl (parent b)) := rfl
        exact (SimpleGraph.Adj.reachable hstep).trans
          ⟨walk_lift_inl_attachLeaves (hG.connected (parent b) a₀).some⟩
    exact (hto x).trans (hto y).symm
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  have hno : ∀ b : β, Sum.inr b ∉ c.support := fun b ↦
    isCycle_not_unique_neighbor (w := .inr b) (u₀ := .inl (parent b)) (fun x hx ↦ by
      cases x with
      | inl a =>
        have heq : parent b = a := hx
        exact congrArg Sum.inl heq.symm
      | inr _ => exact hx.elim) c hc
  cases v with
  | inr b => exact hno b c.start_mem_support
  | inl a =>
    obtain ⟨p, hsup, hlen⟩ := walk_drop_inl_attachLeaves c hno
    have he := walk_edges_eq_map_of_support_map p c hsup
    have htrail : p.IsTrail := SimpleGraph.Walk.IsTrail.mk (by
      have hcnd := hc.isTrail.edges_nodup
      rw [he] at hcnd
      exact List.Nodup.of_map _ hcnd)
    have hne : p ≠ SimpleGraph.Walk.nil := by
      intro hnil; apply hc.ne_nil
      subst hnil; cases c with | nil => rfl | cons _ _ => simp at hlen
    have hnd : p.support.tail.Nodup := by
      have h1 := hc.support_nodup
      rw [← hsup, ← List.map_tail] at h1
      exact List.Nodup.of_map Sum.inl h1
    exact hG.isAcyclic p ⟨⟨htrail, hne⟩, hnd⟩

/-- Subdivision graph of `G`: bipartite graph on `α ⊕ G.edgeSet` connecting `a` to `e` iff `a ∈ e`.
-/
def subdivideGraph {α : Type*} (G : SimpleGraph α) : SimpleGraph (α ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | .inl a, .inr e => a ∈ e.1
    | .inr e, .inl a => a ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Adjacency between a vertex and an edge node in `subdivideGraph`. -/
theorem subdivideGraph_adj_inl_inr {α : Type*} {G : SimpleGraph α} {a : α} {e : G.edgeSet} :
    (subdivideGraph G).Adj (.inl a) (.inr e) ↔ a ∈ e.1 :=
  Iff.rfl

/-- Adjacency between an edge node and a vertex in `subdivideGraph`. -/
theorem subdivideGraph_adj_inr_inl {α : Type*} {G : SimpleGraph α} {e : G.edgeSet} {a : α} :
    (subdivideGraph G).Adj (.inr e) (.inl a) ↔ a ∈ e.1 :=
  Iff.rfl

/-- No two original vertices are adjacent in `subdivideGraph`. -/
theorem not_subdivideGraph_adj_inl_inl {α : Type*} {G : SimpleGraph α} {a₁ a₂ : α} :
    ¬(subdivideGraph G).Adj (.inl a₁) (.inl a₂) :=
  id

/-- No two edge nodes are adjacent in `subdivideGraph`. -/
theorem not_subdivideGraph_adj_inr_inr {α : Type*} {G : SimpleGraph α} {e₁ e₂ : G.edgeSet} :
    ¬(subdivideGraph G).Adj (.inr e₁) (.inr e₂) :=
  id

private def walk_lift_subdivide {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α}, G.Walk a b → (subdivideGraph G).Walk (.inl a) (.inl b)
  | _, _, SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ hadj rest =>
    let e : G.edgeSet := ⟨s(u, v), hadj⟩
    have h1 : (subdivideGraph G).Adj (.inl u) (.inr e) := Sym2.mem_mk_left u v
    have h2 : (subdivideGraph G).Adj (.inr e) (.inl v) := Sym2.mem_mk_right u v
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (walk_lift_subdivide rest))

private lemma walk_contract_subdivide {α : Type*} {G : SimpleGraph α} {a b : α}
    (w : (subdivideGraph G).Walk (.inl a) (.inl b)) (htrail : w.IsTrail) :
    ∃ p : G.Walk a b,
      (∀ x ∈ p.support.tail, Sum.inl x ∈ w.support.tail) ∧
      (∀ e ∈ p.edges, ∃ h : e ∈ G.edgeSet, Sum.inr ⟨e, h⟩ ∈ w.support.tail) ∧
      2 * p.length = w.length ∧
      (w.support.tail.Nodup → p.support.tail.Nodup ∧ p.edges.Nodup) := by
  classical
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing a b w with
  | ind n ih =>
    cases w with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hn
      refine ⟨SimpleGraph.Walk.nil, by simp, by simp, by simp [← hn], fun _ ↦ ⟨by simp, by simp⟩⟩
    | @cons _ y _ h1 rest =>
      cases y with
      | inl _ => exact h1.elim
      | inr e =>
        cases rest with
        | @cons _ z _ h2 rest' =>
          cases z with
          | inr _ => exact h2.elim
          | inl a' =>
            have hne : a ≠ a' := by
              intro heq; subst heq
              have hnd := htrail.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inl Sym2.eq_swap)
            have he_eq : e.1 = s(a, a') := by
              rcases e with ⟨e₀, he₀⟩
              induction e₀ using Sym2.ind with
              | _ u v =>
                simp only [subdivideGraph, Sym2.mem_iff] at h1 h2
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact (hne rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne rfl).elim
            have hadj : G.Adj a a' := by
              have hm := e.2; rw [he_eq] at hm; exact hm
            have htrail' : rest'.IsTrail := by
              have hnd := htrail.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact SimpleGraph.Walk.IsTrail.mk hnd.2.2
            obtain ⟨p', hsup', hed', hlen', hnd'⟩ :=
              ih rest'.length (by simp only [SimpleGraph.Walk.length_cons] at hn; omega)
                rest' htrail' rfl
            refine ⟨SimpleGraph.Walk.cons hadj p', ?_, ?_, ?_, ?_⟩
            · intro x hx
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx ⊢
              rw [walk_support_eq_cons_tail] at hx
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact List.mem_cons_of_mem _ rest'.start_mem_support
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_tail (hsup' x hx'))
            · intro e' he'
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
              rcases he' with rfl | he''
              · refine ⟨hadj, ?_⟩
                have he_sub : (⟨s(a, a'), hadj⟩ : G.edgeSet) = e := Subtype.ext he_eq.symm
                rw [he_sub]
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons, true_or]
              · obtain ⟨hm, hmem⟩ := hed' e' he''
                refine ⟨hm, ?_⟩
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact List.mem_cons_of_mem _ (List.mem_of_mem_tail hmem)
            · simp only [SimpleGraph.Walk.length_cons] at hn ⊢; omega
            · intro hndw
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hndw
              have hndw1 := (List.nodup_cons.1 hndw).2
              have hndw2 : rest'.support.tail.Nodup := by
                rw [walk_support_eq_cons_tail] at hndw1
                exact (List.nodup_cons.1 hndw1).2
              obtain ⟨hsup_nd, hed_nd⟩ := hnd' hndw2
              constructor
              · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                rw [walk_support_eq_cons_tail, List.nodup_cons]
                refine ⟨fun ha' ↦ ?_, hsup_nd⟩
                have hmem := hsup' a' ha'
                rw [walk_support_eq_cons_tail, List.nodup_cons] at hndw1
                exact hndw1.1 hmem
              · simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
                refine ⟨fun hm ↦ ?_, hed_nd⟩
                obtain ⟨hmem_G, hmem_sup⟩ := hed' s(a, a') hm
                have he_sub : (⟨s(a, a'), hmem_G⟩ : G.edgeSet) = e := Subtype.ext he_eq.symm
                rw [he_sub] at hmem_sup
                exact (List.nodup_cons.1 hndw).1 (List.mem_of_mem_tail hmem_sup)

/-- Edge subdivision of a tree preserves `SimpleGraph.IsTree`. -/
theorem isTree_subdivide {α : Type*} {G : SimpleGraph α} (hG : G.IsTree) :
    (subdivideGraph G).IsTree := by
  let H := subdivideGraph G
  have hconn : H.Connected := by
    obtain ⟨a₀⟩ := hG.connected.nonempty
    refine @SimpleGraph.Connected.mk _ _ (fun x y ↦ ?_) ⟨.inl a₀⟩
    have hto : ∀ z : α ⊕ G.edgeSet, H.Reachable z (.inl a₀) := fun z ↦ by
      cases z with
      | inl a => exact ⟨walk_lift_subdivide (hG.connected a a₀).some⟩
      | inr e =>
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ u v =>
          have hstep : H.Adj (.inr ⟨s(u, v), he₀⟩) (.inl u) := Sym2.mem_mk_left u v
          exact (SimpleGraph.Adj.reachable hstep).trans
            ⟨walk_lift_subdivide (hG.connected u a₀).some⟩
    exact (hto x).trans (hto y).symm
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  have hex_inl : ∃ a : α, Sum.inl a ∈ c.support := by
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ y _ hadj _ =>
      cases v with
      | inl a => exact ⟨a, List.mem_cons_self ..⟩
      | inr _ =>
        cases y with
        | inl a => exact ⟨a, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
        | inr _ => exact hadj.elim
  obtain ⟨a₀, ha₀⟩ := hex_inl
  classical
  let c' := c.rotate (.inl a₀) ha₀
  have hc' : c'.IsCycle := hc.rotate ha₀
  obtain ⟨p, _, _, hlen, hnd⟩ := walk_contract_subdivide c' hc'.isTrail
  obtain ⟨hsup_nd, hed_nd⟩ := hnd hc'.support_nodup
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil; subst hnil; simp at hlen
    exact hc'.ne_nil (SimpleGraph.Walk.length_eq_zero_iff.1 hlen.symm).eq_nil
  exact hG.isAcyclic p ⟨⟨SimpleGraph.Walk.IsTrail.mk hed_nd, hp_ne_nil⟩, hsup_nd⟩

/-! ### Auxiliary lemmas for `RelStruct`, `homCount`, and `HasTreewidthLt` -/

/-- Transfer `HasTreewidthLt` along a relational isomorphism. -/
theorem hasTreewidthLt_of_relIso {σ : RelSig.{u}} {α β : Type*}
    {A : RelStruct σ α} {B : RelStruct σ β} {k : ℕ}
    (e : RelIso A B) (h : HasTreewidthLt A k) : HasTreewidthLt B k := by
  rw [hasTreewidthLt_iff] at h ⊢
  rcases h with ⟨m, G, bag, htd, hcard⟩
  refine ⟨m, G, fun v ↦ (bag v).map e.toEquiv.toEmbedding, ?_, fun v ↦ ?_⟩
  · refine ⟨htd.isTree, fun b ↦ ?_, fun c ↦ ?_, fun u v b hu hv p hp w hw ↦ ?_⟩
    · obtain ⟨v, hv⟩ := htd.cover_elem (e.symm b)
      exact ⟨v, by simpa [RelIso.symm_apply] using hv⟩
    · let cA : Constraint A := e.symm.toRelHom.mapConstraint c
      obtain ⟨v, hv⟩ := htd.cover_constraint cA
      refine ⟨v, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hmem : e.symm (c.tuple i) ∈ bag v := by
        have h1 := hv ⟨i, rfl⟩
        change e.symm.toRelHom (c.tuple i) ∈ bag v at h1
        rwa [RelIso.toRelHom_apply] at h1
      simpa [RelIso.symm_apply] using hmem
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv ⊢
      rcases hu with ⟨a₁, ha₁, hb₁⟩
      rcases hv with ⟨a₂, ha₂, hb₂⟩
      have haeq : a₁ = a₂ := e.toEquiv.injective (hb₁.trans hb₂.symm)
      subst haeq
      exact ⟨a₁, htd.running_intersection ha₁ ha₂ hp hw, hb₁⟩
  · simpa only [Finset.card_map] using hcard v

/-- An empty-universe structure has exactly one homomorphism into any target structure. -/
theorem homCount_empty_univ {σ : RelSig.{u}} {α γ : Type*} [IsEmpty α]
    (A : RelStruct σ α) (D : RelStruct σ γ) :
    homCount A D = 1 := by
  let h0 : RelHom A D :=
    { toFun := isEmptyElim
      map_rel' := fun R t _ ↦ isEmptyElim (t ⟨0, σ.arity_pos R⟩) }
  let instU : Unique (RelHom A D) :=
    { default := h0
      uniq := fun f ↦ by ext a; exact isEmptyElim a }
  let instF : Fintype (RelHom A D) := @Unique.fintype _ instU
  rw [@homCount_eq_fintype_card σ α γ A D instF, @Fintype.card_unique _ instU instF]

/-! ### Direction `(1) → (2)` of Claim 10: `HasTreewidthLt < k` implies `starStruct k` ftrees -/

private def emptyRelStruct (σ : RelSig.{u}) : RelStruct σ (Fin 1) where
  rel _ := ∅

private lemma homCount_emptyRelStruct {σ : RelSig.{u}} {δ : Type*} [Fintype δ]
    (D : RelStruct σ δ) : homCount (emptyRelStruct σ) D = Fintype.card δ := by
  classical
  rw [homCount_eq_fintype_card]
  exact Fintype.card_congr
    { toFun := fun f ↦ f 0
      invFun := fun d ↦
        { toFun := fun _ ↦ d
          map_rel' := fun _ _ ht ↦ (Finset.notMem_empty _ ht).elim }
      left_inv := fun f ↦ by ext i; rw [Fin.eq_zero i]; rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def singleRelStruct (σ : RelSig.{u}) (R : σ.Rel) :
    RelStruct σ (Fin (σ.arity R)) where
  rel R' := by
    classical
    exact if h : R' = R then {Fin.cast (congrArg σ.arity h)} else ∅

private lemma homCount_singleRelStruct {σ : RelSig.{u}} (R : σ.Rel) {δ : Type*} [Finite δ]
    (D : RelStruct σ δ) : homCount (singleRelStruct σ R) D = (D.rel R).card := by
  classical
  cases nonempty_fintype δ
  rw [homCount_eq_fintype_card]
  let e : RelHom (singleRelStruct σ R) D ≃ {t : Fin (σ.arity R) → δ // t ∈ D.rel R} :=
    { toFun := fun f ↦ ⟨f, f.map_rel (R := R) (t := id) (by
        change id ∈ (if h : R = R then {Fin.cast (congrArg σ.arity h)} else ∅)
        simp only [↓reduceDIte, Finset.mem_singleton]; rfl)⟩
      invFun := fun t ↦
        { toFun := t.1
          map_rel' := fun R' u hu ↦ by
            change u ∈ (if h : R' = R then {Fin.cast (congrArg σ.arity h)} else ∅) at hu
            split_ifs at hu with hR'
            · subst hR'
              simp only [Finset.mem_singleton] at hu
              subst hu; exact t.2
            · exact (Finset.notMem_empty _ hu).elim }
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun t ↦ Subtype.ext rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe (D.rel R))

private lemma card_eq_of_homCount_tw {σ : RelSig.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β} {k : ℕ} (hk : 1 ≤ k)
    (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (hQ : ∀ (n : ℕ) (Q : RelStruct σ (Fin n)), HasTreewidthLt Q k → homCount Q A = homCount Q B) :
    Fintype.card α = Fintype.card β ∧
      ∀ R : σ.Rel, (A.rel R).card = (B.rel R).card := by
  have hbot : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    refine ⟨@SimpleGraph.Connected.mk _ _ (fun u v ↦ by rw [Subsingleton.elim u v]) ⟨0⟩,
      fun _ c hc ↦ ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact h
  constructor
  · have htw₀ : HasTreewidthLt (emptyRelStruct σ) k := by
      rw [hasTreewidthLt_iff]
      refine ⟨1, ⊥, fun _ ↦ Finset.univ, ⟨hbot, fun a ↦ ⟨0, Finset.mem_univ a⟩,
        fun c ↦ (Finset.notMem_empty _ c.2.2).elim,
        fun _ _ _ _ _ _ _ _ _ ↦ Finset.mem_univ _⟩,
        fun _ ↦ by simpa using hk⟩
    have heq := hQ 1 (emptyRelStruct σ) htw₀
    rwa [homCount_emptyRelStruct A, homCount_emptyRelStruct B] at heq
  · intro R
    have htwR : HasTreewidthLt (singleRelStruct σ R) k := by
      rw [hasTreewidthLt_iff]
      refine ⟨1, ⊥, fun _ ↦ Finset.univ, ⟨hbot, fun a ↦ ⟨0, Finset.mem_univ a⟩,
        fun _ ↦ ⟨0, fun _ _ ↦ Finset.mem_univ _⟩,
        fun _ _ _ _ _ _ _ _ _ ↦ Finset.mem_univ _⟩,
        fun _ ↦ by simpa using hr R⟩
    have heq := hQ (σ.arity R) (singleRelStruct σ R) htwR
    rwa [homCount_singleRelStruct R A, homCount_singleRelStruct R B] at heq

private lemma homCount_zero_constr_ftree {σ : RelSig.{u}} [Fintype σ.Rel]
    {n k : ℕ} {T : RelStruct (starSig σ k) (Fin n)} (hC : IsEmpty (Constraint T))
    (hsub : Subsingleton (Fin n)) (t₀ : Fin n) {δ : Type*} [Fintype δ] (D : RelStruct σ δ) :
    homCount T (starStruct k D) =
      (∑ j : Fin k, Fintype.card δ ^ (j.val + 1)) + ∑ R : σ.Rel, (D.rel R).card := by
  classical
  rw [homCount_eq_fintype_card]
  have he : RelHom T (starStruct k D) ≃ StarElem D k :=
    { toFun := fun f ↦ f t₀
      invFun := fun x ↦
        { toFun := fun _ ↦ x
          map_rel' := fun R u hu ↦ isEmptyElim (Constraint.mk R u hu) }
      left_inv := fun f ↦ by ext t; rw [Subsingleton.elim t t₀]; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr he]
  change Fintype.card ((Σ j : Fin k, Fin (j.val + 1) → δ) ⊕ Constraint D) = _
  rw [Fintype.card_sum, Fintype.card_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_fin]
  · change Fintype.card (Σ R : σ.Rel, {t : Fin (σ.arity R) → δ // t ∈ D.rel R}) = _
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun R _ ↦ Fintype.card_coe (D.rel R)

/-- Sort of an element in `StarElem D k`: either a `(j + 1)`-tuple or an `R`-constraint. -/
private inductive StarSort (σ : RelSig.{u}) (k : ℕ) : Type u
  | tup (j : Fin k)
  | rel (R : σ.Rel)

private def StarSort.width {σ : RelSig.{u}} {k : ℕ} : StarSort σ k → ℕ
  | .tup j => j.val + 1
  | .rel R => σ.arity R

private lemma StarSort.width_le {σ : RelSig.{u}} {k : ℕ}
    (hr : ∀ R : σ.Rel, σ.arity R ≤ k) (s : StarSort σ k) : s.width ≤ k := by
  cases s with
  | tup j => exact j.isLt
  | rel R => exact hr R

private def starElemSort {σ : RelSig.{u}} {δ : Type v} {D : RelStruct σ δ} {k : ℕ} :
    StarElem D k → StarSort σ k
  | .inl ⟨j, _⟩ => .tup j
  | .inr c => .rel c.sym

private def starRelArgSort {σ : RelSig.{u}} {k : ℕ} :
    (R : (starSig σ k).Rel) → Fin ((starSig σ k).arity R) → StarSort σ k
  | .tupEq j _, _ => .tup j
  | .tupProj j j' _, i => if i.val = 0 then .tup j else .tup j'
  | .relEq R _, _ => .rel R
  | .relProj R j _, i => if i.val = 0 then .rel R else .tup j

private lemma starElemSort_of_relHom {σ : RelSig.{u}} [Fintype σ.Rel] {α : Type v} {δ : Type w}
    [Fintype δ] {k : ℕ} {T : RelStruct (starSig σ k) α} {D : RelStruct σ δ}
    (f : RelHom T (starStruct k D)) (c : Constraint T)
    (r : Fin ((starSig σ k).arity c.sym)) :
    starElemSort (f (c.tuple r)) = starRelArgSort c.sym r := by
  have hmem := f.map_rel c.2.2
  rcases c with ⟨Rs, ⟨t, ht⟩⟩
  dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at r hmem ⊢
  cases Rs with
  | tupEq j S =>
    dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
      starSig_arity_relEq, starSig_arity_relProj] at r t ht hmem ⊢
    obtain ⟨a, ha0, _⟩ := (mem_starStruct_tupEq_iff k D j S _).1 hmem
    have hr0 : r = (0 : Fin 1) := Fin.ext (by omega)
    subst hr0; exact congrArg starElemSort ha0
  | tupProj j j' idx =>
    dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
      starSig_arity_relEq, starSig_arity_relProj] at r t ht hmem ⊢
    obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k D j j' idx _).1 hmem
    fin_cases r
    · exact congrArg starElemSort ha0
    · exact congrArg starElemSort ha1
  | relEq R S =>
    dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
      starSig_arity_relEq, starSig_arity_relProj] at r t ht hmem ⊢
    obtain ⟨a, ha, ha0, _⟩ := (mem_starStruct_relEq_iff k D R S _).1 hmem
    have hr0 : r = (0 : Fin 1) := Fin.ext (by omega)
    subst hr0; exact congrArg starElemSort ha0
  | relProj R j idx =>
    dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
      starSig_arity_relEq, starSig_arity_relProj] at r t ht hmem ⊢
    obtain ⟨a, ha, ha0, ha1⟩ := (mem_starStruct_relProj_iff k D R j idx _).1 hmem
    fin_cases r
    · exact congrArg starElemSort ha0
    · exact congrArg starElemSort ha1

/-- Graph on vertices of `T` connecting distinct vertices that co-occur in some constraint of `T`.
-/
private def ftreeVertGraph {σ : RelSig.{u}} {k : ℕ} {α : Type v}
    (T : RelStruct (starSig σ k) α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ c : Constraint T, (∃ i, c.tuple i = u) ∧ (∃ j, c.tuple j = v)
  symm := ⟨fun _ _ ⟨hne, c, hu, hv⟩ ↦ ⟨hne.symm, c, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def ftreeLiftWalk {σ : RelSig.{u}} {k : ℕ} {α : Type v}
    {T : RelStruct (starSig σ k) α}
    (chooseC : (ftreeVertGraph T).edgeSet → Constraint T)
    (hadj : ∀ (e : (ftreeVertGraph T).edgeSet) (a : α), a ∈ e.1 →
      (factorGraph T).Adj (.inl a) (.inr (chooseC e))) :
    ∀ {x y : α}, (ftreeVertGraph T).Walk x y → (factorGraph T).Walk (.inl x) (.inl y)
  | _, _, SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | x, _, SimpleGraph.Walk.cons h rest =>
    let e : (ftreeVertGraph T).edgeSet := ⟨s(x, _), h⟩
    SimpleGraph.Walk.cons (hadj e x (Sym2.mem_mk_left _ _))
      (SimpleGraph.Walk.cons (hadj e _ (Sym2.mem_mk_right _ _)).symm
        (ftreeLiftWalk chooseC hadj rest))

private lemma ftreeVertGraph_isTree {σ : RelSig.{u}} {k : ℕ} {α : Type v}
    {T : RelStruct (starSig σ k) α} (hT : IsFTree T) :
    (ftreeVertGraph T).IsTree := by
  classical
  have hTree := hT.isTree
  have harity_le : ∀ R : (starSig σ k).Rel, (starSig σ k).arity R ≤ 2 := fun R ↦ by
    cases R <;>
      dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
        starSig_arity_relEq, starSig_arity_relProj] <;> omega
  have hnonempty : Nonempty α := by
    obtain ⟨x⟩ := hTree.connected.nonempty
    cases x with
    | inl a => exact ⟨a⟩
    | inr c => exact ⟨c.tuple ⟨0, (starSig σ k).arity_pos c.sym⟩⟩
  have hconn : (ftreeVertGraph T).Connected := by
    refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) hnonempty
    obtain ⟨w⟩ := hTree.connected (.inl u) (.inl v)
    let p := w.toPath
    have hp := p.2
    generalize hpath : p.1 = q at hp
    clear p w hpath
    generalize hn : q.length = n
    induction n using Nat.strong_induction_on generalizing u v q with
    | ind n ih =>
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ y _ h1 rest =>
        cases y with
        | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ h1).elim
        | inr c =>
          cases rest with
          | @cons _ z _ h2 rest' =>
            cases z with
            | inr _ => exact (not_factorGraph_adj_inr_inr T _ _ h2).elim
            | inl u' =>
              have hne : u ≠ u' := by
                intro heq; subst heq
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr rest'.start_mem_support)
              have hadj : (ftreeVertGraph T).Adj u u' :=
                ⟨hne, c, (factorGraph_adj_inl_inr_iff T u c).1 h1,
                  (factorGraph_adj_inr_inl_iff T c u').1 h2⟩
              have hp' : rest'.IsPath := by
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact SimpleGraph.Walk.IsPath.mk' hnd.2.2
              have hreach := ih rest'.length
                (by simp only [SimpleGraph.Walk.length_cons] at hn; omega)
                (u := u') (v := v) rest' hp' rfl
              exact (SimpleGraph.Adj.reachable hadj).trans hreach
  refine ⟨hconn, fun u q hq ↦ ?_⟩
  have hedge_exists : ∀ e : (ftreeVertGraph T).edgeSet,
      ∃ c : Constraint T, ∀ a ∈ e.1, (factorGraph T).Adj (.inl a) (.inr c) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      rcases he with ⟨_, c, hx, hy⟩
      refine ⟨c, fun a ha ↦ ?_⟩
      rw [factorGraph_adj_inl_inr_iff]
      rcases Sym2.mem_iff.1 ha with rfl | rfl
      exacts [hx, hy]
  let chooseC : (ftreeVertGraph T).edgeSet → Constraint T := fun e ↦ (hedge_exists e).choose
  have hchooseC_adj : ∀ (e : (ftreeVertGraph T).edgeSet) (a : α), a ∈ e.1 →
      (factorGraph T).Adj (.inl a) (.inr (chooseC e)) := fun e a ha ↦
    (hedge_exists e).choose_spec a ha
  have hchooseC_inj : Function.Injective chooseC := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hce ↦ by
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx₁ := (factorGraph_adj_inl_inr_iff T _ _).1
          (hchooseC_adj ⟨s(x₁, y₁), he₁⟩ x₁ (Sym2.mem_mk_left _ _))
        have hy₁ := (factorGraph_adj_inl_inr_iff T _ _).1
          (hchooseC_adj ⟨s(x₁, y₁), he₁⟩ y₁ (Sym2.mem_mk_right _ _))
        have hx₂ := (factorGraph_adj_inl_inr_iff T _ _).1
          (hchooseC_adj ⟨s(x₂, y₂), he₂⟩ x₂ (Sym2.mem_mk_left _ _))
        have hy₂ := (factorGraph_adj_inl_inr_iff T _ _).1
          (hchooseC_adj ⟨s(x₂, y₂), he₂⟩ y₂ (Sym2.mem_mk_right _ _))
        rw [← hce] at hx₂ hy₂
        set c := chooseC ⟨s(x₁, y₁), he₁⟩
        obtain ⟨i₁, hi₁⟩ := hx₁; obtain ⟨j₁, hj₁⟩ := hy₁
        obtain ⟨i₂, hi₂⟩ := hx₂; obtain ⟨j₂, hj₂⟩ := hy₂
        have hle := harity_le c.sym
        have hne1 : i₁ ≠ j₁ := fun h ↦ he₁.1 (hi₁.symm.trans (by rw [h]; exact hj₁))
        have hne2 : i₂ ≠ j₂ := fun h ↦ he₂.1 (hi₂.symm.trans (by rw [h]; exact hj₂))
        have hpair : ∀ r : Fin ((starSig σ k).arity c.sym), r = i₁ ∨ r = j₁ := fun r ↦ by
          by_contra h
          push Not at h
          have : i₁.val ≠ j₁.val := fun hv ↦ hne1 (Fin.ext hv)
          have : r.val ≠ i₁.val := fun hv ↦ h.1 (Fin.ext hv)
          have : r.val ≠ j₁.val := fun hv ↦ h.2 (Fin.ext hv)
          omega
        rcases hpair i₂ with rfl | rfl <;> rcases hpair j₂ with rfl | rfl
        · exact (hne2 rfl).elim
        · exact Subtype.ext (by dsimp only; rw [← hi₁, ← hj₁, ← hi₂, ← hj₂])
        · exact Subtype.ext (by dsimp only; rw [← hi₁, ← hj₁, ← hi₂, ← hj₂, Sym2.eq_swap])
        · exact (hne2 rfl).elim
  have hlift_props : ∀ {x y : α} (w : (ftreeVertGraph T).Walk x y),
      (∀ z ∈ (ftreeLiftWalk chooseC hchooseC_adj w).support.tail,
        (∃ a ∈ w.support.tail, z = .inl a) ∨
        (∃ (e : (ftreeVertGraph T).edgeSet), e.1 ∈ w.edges ∧ z = .inr (chooseC e))) ∧
      (∀ ed ∈ (ftreeLiftWalk chooseC hchooseC_adj w).edges,
        ∃ (e : (ftreeVertGraph T).edgeSet) (a : α),
          e.1 ∈ w.edges ∧ a ∈ e.1 ∧ ed = s(.inl a, .inr (chooseC e))) ∧
      (w.IsTrail → (ftreeLiftWalk chooseC hchooseC_adj w).IsTrail) ∧
      (w.IsTrail → w.support.tail.Nodup →
        (ftreeLiftWalk chooseC hchooseC_adj w).support.tail.Nodup) := by
    intro x y w
    induction w with
    | nil =>
      refine ⟨by simp [ftreeLiftWalk], by simp [ftreeLiftWalk],
        fun _ ↦ SimpleGraph.Walk.IsTrail.nil, fun _ _ ↦ by simp [ftreeLiftWalk]⟩
    | @cons x v z hadj rest ih =>
      rcases ih with ⟨hsup_ih, hed_ih, htr_ih, hnd_ih⟩
      let e : (ftreeVertGraph T).edgeSet := ⟨s(x, v), hadj⟩
      have hsup : ∀ u' ∈ (ftreeLiftWalk chooseC hchooseC_adj
          (SimpleGraph.Walk.cons hadj rest)).support.tail,
          (∃ a ∈ (SimpleGraph.Walk.cons hadj rest).support.tail, u' = .inl a) ∨
          (∃ e' : (ftreeVertGraph T).edgeSet,
            e'.1 ∈ (SimpleGraph.Walk.cons hadj rest).edges ∧ u' = .inr (chooseC e')) := by
        intro u' hu'
        simp only [ftreeLiftWalk, SimpleGraph.Walk.support_cons, List.tail_cons,
          List.mem_cons] at hu'
        rcases hu' with rfl | hu''
        · exact Or.inr ⟨e, List.mem_cons_self .., rfl⟩
        · have hmem : u' = .inl v ∨
              u' ∈ (ftreeLiftWalk chooseC hchooseC_adj rest).support.tail := by
            cases hlw : ftreeLiftWalk chooseC hchooseC_adj rest with
            | nil => rw [hlw] at hu''; simpa using hu''
            | cons _ _ => rw [hlw] at hu''; exact List.mem_cons.1 hu''
          rcases hmem with rfl | hm
          · exact Or.inl ⟨v, by simp [SimpleGraph.Walk.support_cons], rfl⟩
          · rcases hsup_ih u' hm with ⟨a, ha, rfl⟩ | ⟨e', he', rfl⟩
            · exact Or.inl ⟨a, by
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                cases rest with
                | nil => simp at ha
                | cons _ _ => exact List.mem_cons_of_mem _ ha, rfl⟩
            · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', rfl⟩
      have hed : ∀ ed ∈ (ftreeLiftWalk chooseC hchooseC_adj
          (SimpleGraph.Walk.cons hadj rest)).edges,
          ∃ (e' : (ftreeVertGraph T).edgeSet) (a : α),
            e'.1 ∈ (SimpleGraph.Walk.cons hadj rest).edges ∧ a ∈ e'.1 ∧
            ed = s(.inl a, .inr (chooseC e')) := by
        intro ed hed'
        simp only [ftreeLiftWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hed'
        rcases hed' with rfl | rfl | hed''
        · exact ⟨e, x, List.mem_cons_self .., Sym2.mem_mk_left _ _, rfl⟩
        · exact ⟨e, v, List.mem_cons_self .., Sym2.mem_mk_right _ _, Sym2.eq_swap⟩
        · obtain ⟨e', a, he', ha, rfl⟩ := hed_ih ed hed''
          exact ⟨e', a, List.mem_cons_of_mem _ he', ha, rfl⟩
      have htr : (SimpleGraph.Walk.cons hadj rest).IsTrail →
          (ftreeLiftWalk chooseC hchooseC_adj (SimpleGraph.Walk.cons hadj rest)).IsTrail := by
        intro ht
        have ht_nd := ht.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at ht_nd
        have hrest_tr := htr_ih (SimpleGraph.Walk.IsTrail.mk ht_nd.2)
        refine SimpleGraph.Walk.IsTrail.mk ?_
        simp only [ftreeLiftWalk, SimpleGraph.Walk.edges_cons, List.nodup_cons]
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, hrest_tr.edges_nodup⟩
        · rcases List.mem_cons.1 hm with heq | hm'
          · rw [Sym2.eq_swap] at heq
            rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hadj.1 (Sum.inl.inj h2)
            · exact Sum.inr_ne_inl h1
          · obtain ⟨e', a, he', _, heq⟩ := hed_ih _ hm'
            rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · have : e = e' := hchooseC_inj (Sum.inr.inj h2)
              subst this; exact ht_nd.1 he'
            · exact Sum.inl_ne_inr h1
        · obtain ⟨e', a, he', _, heq⟩ := hed_ih _ hm
          rw [Sym2.eq_swap] at heq
          rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have : e = e' := hchooseC_inj (Sum.inr.inj h2)
            subst this; exact ht_nd.1 he'
          · exact Sum.inl_ne_inr h1
      have hnd : (SimpleGraph.Walk.cons hadj rest).IsTrail →
          (SimpleGraph.Walk.cons hadj rest).support.tail.Nodup →
          (ftreeLiftWalk chooseC hchooseC_adj
            (SimpleGraph.Walk.cons hadj rest)).support.tail.Nodup := by
        intro ht hsn
        have ht_nd := ht.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at ht_nd
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hsn
        have hrest_sn : rest.support.tail.Nodup := by
          cases rest with
          | nil => simp
          | cons _ _ => exact (List.nodup_cons.1 hsn).2
        have hih_nd := hnd_ih (SimpleGraph.Walk.IsTrail.mk ht_nd.2) hrest_sn
        simp only [ftreeLiftWalk, SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons]
        refine ⟨fun hm ↦ ?_, ?_⟩
        · have hm' : Sum.inr (chooseC e) = Sum.inl v ∨
              Sum.inr (chooseC e) ∈ (ftreeLiftWalk chooseC hchooseC_adj rest).support.tail := by
            cases hlw : ftreeLiftWalk chooseC hchooseC_adj rest with
            | nil => rw [hlw] at hm; simp at hm
            | cons _ _ => rw [hlw] at hm; exact List.mem_cons.1 hm
          rcases hm' with h1 | hm''
          · exact Sum.inr_ne_inl h1
          · rcases hsup_ih _ hm'' with ⟨_, _, h1⟩ | ⟨e', he', h1⟩
            · exact Sum.inr_ne_inl h1
            · have : e = e' := hchooseC_inj (Sum.inr.inj h1)
              subst this; exact ht_nd.1 he'
        · cases hlw : ftreeLiftWalk chooseC hchooseC_adj rest with
          | nil => simp
          | cons _ _ =>
            rw [hlw] at hih_nd
            refine List.nodup_cons.2 ⟨fun hm ↦ ?_, hih_nd⟩
            have hm' : Sum.inl v ∈ (ftreeLiftWalk chooseC hchooseC_adj rest).support.tail := by
              rw [hlw]; exact hm
            rcases hsup_ih _ hm' with ⟨a, ha, h1⟩ | ⟨_, _, h1⟩
            · have : v = a := Sum.inl.inj h1; subst this
              cases rest with
              | nil => simp at ha
              | cons _ _ => exact (List.nodup_cons.1 hsn).1 ha
            · exact Sum.inl_ne_inr h1
      exact ⟨hsup, hed, htr, hnd⟩
  have hlift_ne_nil : ftreeLiftWalk chooseC hchooseC_adj q ≠ SimpleGraph.Walk.nil := by
    cases q with
    | nil => exact (hq.ne_nil rfl).elim
    | cons _ _ => intro h; cases h
  exact hTree.isAcyclic (ftreeLiftWalk chooseC hchooseC_adj q)
    ⟨⟨(hlift_props q).2.2.1 hq.isTrail, hlift_ne_nil⟩,
      (hlift_props q).2.2.2 hq.isTrail hq.support_nodup⟩

/-- Elementary equality step on `P := Σ t : Fin n, Fin (s t).width` induced by constraints of `T`.
-/
private inductive FTreeEqStep {σ : RelSig.{u}} {k n : ℕ}
    (T : RelStruct (starSig σ k) (Fin n)) (s : Fin n → StarSort σ k)
    (hs : ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
      s (c.tuple r) = starRelArgSort c.sym r) :
    (Σ t : Fin n, Fin (s t).width) → (Σ t : Fin n, Fin (s t).width) → Prop
  | tupEq (c : Constraint T) (j : Fin k) (S : Finset (Fin (j.val + 1)))
      (hc : c.sym = .tupEq j S) (t : Fin n)
      (ht_eq : c.tuple ⟨0, (starSig σ k).arity_pos c.sym⟩ = t) (ht : s t = .tup j)
      {i i' : Fin (j.val + 1)} (hi : i ∈ S) (hi' : i' ∈ S) :
      FTreeEqStep T s hs ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩
        ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i'⟩
  | relEq (c : Constraint T) (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
      (hc : c.sym = .relEq R S) (t : Fin n)
      (ht_eq : c.tuple ⟨0, (starSig σ k).arity_pos c.sym⟩ = t) (ht : s t = .rel R)
      {i i' : Fin (σ.arity R)} (hi : i ∈ S) (hi' : i' ∈ S) :
      FTreeEqStep T s hs ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩
        ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i'⟩
  | tupProj (c : Constraint T) (j j' : Fin k) (idx : Fin (j'.val + 1) → Fin (j.val + 1))
      (hc : c.sym = .tupProj j j' idx) (t₀ t₁ : Fin n)
      (ht₀_eq : c.tuple (Fin.cast (congrArg (starSig σ k).arity hc.symm) (0 : Fin 2)) = t₀)
      (ht₁_eq : c.tuple (Fin.cast (congrArg (starSig σ k).arity hc.symm) (1 : Fin 2)) = t₁)
      (ht₀ : s t₀ = .tup j) (ht₁ : s t₁ = .tup j') (r : Fin (j'.val + 1)) :
      FTreeEqStep T s hs ⟨t₁, Fin.cast (congrArg StarSort.width ht₁.symm) r⟩
        ⟨t₀, Fin.cast (congrArg StarSort.width ht₀.symm) (idx r)⟩
  | relProj (c : Constraint T) (R : σ.Rel) (j : Fin k) (idx : Fin (j.val + 1) → Fin (σ.arity R))
      (hc : c.sym = .relProj R j idx) (t₀ t₁ : Fin n)
      (ht₀_eq : c.tuple (Fin.cast (congrArg (starSig σ k).arity hc.symm) (0 : Fin 2)) = t₀)
      (ht₁_eq : c.tuple (Fin.cast (congrArg (starSig σ k).arity hc.symm) (1 : Fin 2)) = t₁)
      (ht₀ : s t₀ = .rel R) (ht₁ : s t₁ = .tup j) (r : Fin (j.val + 1)) :
      FTreeEqStep T s hs ⟨t₁, Fin.cast (congrArg StarSort.width ht₁.symm) r⟩
        ⟨t₀, Fin.cast (congrArg StarSort.width ht₀.symm) (idx r)⟩

private noncomputable def ftreeQuotStruct {σ : RelSig.{u}} {k n : ℕ}
    (T : RelStruct (starSig σ k) (Fin n)) (s : Fin n → StarSort σ k)
    (hs : ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
      s (c.tuple r) = starRelArgSort c.sym r) :
    RelStruct σ (Quotient (Relation.EqvGen.setoid (FTreeEqStep T s hs))) where
  rel R := by
    classical
    let setoid := Relation.EqvGen.setoid (FTreeEqStep T s hs)
    let π := Quotient.mk setoid
    exact @Finset.filter (Fin (σ.arity R) → Quotient setoid)
      (fun u ↦ ∃ (t : Fin n) (ht : s t = .rel R),
        u = fun i ↦ π ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩)
      (Classical.decPred _) Finset.univ

private lemma mem_ftreeQuotStruct_iff {σ : RelSig.{u}} {k n : ℕ}
    (T : RelStruct (starSig σ k) (Fin n)) (s : Fin n → StarSort σ k)
    (hs : ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
      s (c.tuple r) = starRelArgSort c.sym r) (R : σ.Rel)
    (u : Fin (σ.arity R) → Quotient (Relation.EqvGen.setoid (FTreeEqStep T s hs))) :
    u ∈ (ftreeQuotStruct T s hs).rel R ↔
      ∃ (t : Fin n) (ht : s t = .rel R),
        u = fun i ↦ Quotient.mk (Relation.EqvGen.setoid (FTreeEqStep T s hs))
          ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩ := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_iff_right (Finset.mem_univ u))

private lemma homCount_ftree_eq_quot {σ : RelSig.{u}} [Fintype σ.Rel] {k n : ℕ}
    (T : RelStruct (starSig σ k) (Fin n)) (s : Fin n → StarSort σ k)
    (hs : ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
      s (c.tuple r) = starRelArgSort c.sym r)
    (hall_inc : ∀ t : Fin n, ∃ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
      c.tuple r = t)
    {δ : Type*} [Fintype δ] (D : RelStruct σ δ) :
    homCount T (starStruct k D) = homCount (ftreeQuotStruct T s hs) D := by
  classical
  let P := Σ t : Fin n, Fin (s t).width
  let step := FTreeEqStep T s hs
  let setoid : Setoid P := Relation.EqvGen.setoid step
  let π : P → Quotient setoid := Quotient.mk setoid
  have hπ_step : ∀ {x y : P}, step x y → π x = π y := fun h ↦
    Quotient.sound (Relation.EqvGen.rel _ _ h)
  rw [homCount_eq_fintype_card, homCount_eq_fintype_card]
  refine Fintype.card_congr (Equiv.symm ?_)
  let toStar : RelHom (ftreeQuotStruct T s hs) D → RelHom T (starStruct k D) := fun g ↦
    { toFun := fun t ↦
        match hst : s t with
        | .tup j => .inl ⟨j, fun i ↦ g (π ⟨t, Fin.cast (congrArg StarSort.width hst.symm) i⟩)⟩
        | .rel R => .inr (Constraint.mk R
            (fun i ↦ g (π ⟨t, Fin.cast (congrArg StarSort.width hst.symm) i⟩))
            (g.map_rel ((mem_ftreeQuotStruct_iff T s hs R _).2 ⟨t, hst, rfl⟩)))
      map_rel' := fun Rs u hu ↦ by
        let c : Constraint T := Constraint.mk Rs u hu
        cases Rs with
        | tupEq j S =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu
          have ht : s (u (0 : Fin 1)) = .tup j := hs c (0 : Fin 1)
          refine (mem_starStruct_tupEq_iff k D j S _).2
            ⟨fun i ↦ g (π ⟨u (0 : Fin 1), Fin.cast (congrArg StarSort.width ht.symm) i⟩), ?_, ?_⟩
          · change (match hst : s (u (0 : Fin 1)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j' hj'; cases ht.symm.trans hj'; rfl
            · rename_i R' hR'; cases ht.symm.trans hR'
          · intro i hi i' hi'
            exact congrArg g (hπ_step (FTreeEqStep.tupEq c j S rfl (u (0 : Fin 1)) rfl ht hi hi'))
        | relEq R S =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu
          have ht : s (u (0 : Fin 1)) = .rel R := hs c (0 : Fin 1)
          refine (mem_starStruct_relEq_iff k D R S _).2
            ⟨fun i ↦ g (π ⟨u (0 : Fin 1), Fin.cast (congrArg StarSort.width ht.symm) i⟩),
             g.map_rel ((mem_ftreeQuotStruct_iff T s hs R _).2 ⟨u (0 : Fin 1), ht, rfl⟩), ?_, ?_⟩
          · change (match hst : s (u (0 : Fin 1)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j' hj'; cases ht.symm.trans hj'
            · rename_i R' hR'; cases ht.symm.trans hR'; rfl
          · intro i hi i' hi'
            exact congrArg g (hπ_step (FTreeEqStep.relEq c R S rfl (u (0 : Fin 1)) rfl ht hi hi'))
        | tupProj j j' idx =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu
          have ht₀ : s (u (0 : Fin 2)) = .tup j := hs c (0 : Fin 2)
          have ht₁ : s (u (1 : Fin 2)) = .tup j' := hs c (1 : Fin 2)
          refine (mem_starStruct_tupProj_iff k D j j' idx _).2
            ⟨fun i ↦ g (π ⟨u (0 : Fin 2), Fin.cast (congrArg StarSort.width ht₀.symm) i⟩), ?_, ?_⟩
          · change (match hst : s (u (0 : Fin 2)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j₀ hj₀; cases ht₀.symm.trans hj₀; rfl
            · rename_i R₀ hR₀; cases ht₀.symm.trans hR₀
          · change (match hst : s (u (1 : Fin 2)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j₁ hj₁; cases ht₁.symm.trans hj₁
              congr 2; funext r
              exact congrArg g
                (hπ_step (FTreeEqStep.tupProj c j j' idx rfl (u (0 : Fin 2)) (u (1 : Fin 2))
                  rfl rfl ht₀ ht₁ r))
            · rename_i R₁ hR₁; cases ht₁.symm.trans hR₁
        | relProj R j idx =>
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu
          have ht₀ : s (u (0 : Fin 2)) = .rel R := hs c (0 : Fin 2)
          have ht₁ : s (u (1 : Fin 2)) = .tup j := hs c (1 : Fin 2)
          refine (mem_starStruct_relProj_iff k D R j idx _).2
            ⟨fun i ↦ g (π ⟨u (0 : Fin 2), Fin.cast (congrArg StarSort.width ht₀.symm) i⟩),
             g.map_rel ((mem_ftreeQuotStruct_iff T s hs R _).2 ⟨u (0 : Fin 2), ht₀, rfl⟩), ?_, ?_⟩
          · change (match hst : s (u (0 : Fin 2)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j₀ hj₀; cases ht₀.symm.trans hj₀
            · rename_i R₀ hR₀; cases ht₀.symm.trans hR₀; rfl
          · change (match hst : s (u (1 : Fin 2)) with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j₁ hj₁; cases ht₁.symm.trans hj₁
              congr 2; funext r
              exact congrArg g
                (hπ_step (FTreeEqStep.relProj c R j idx rfl (u (0 : Fin 2)) (u (1 : Fin 2))
                  rfl rfl ht₀ ht₁ r))
            · rename_i R₁ hR₁; cases ht₁.symm.trans hR₁ }
  have hf_sort : ∀ (f : RelHom T (starStruct k D)) (t : Fin n),
      starElemSort (f t) = s t := fun f t ↦ by
    obtain ⟨c, r, hct⟩ := hall_inc t
    rw [← hct, starElemSort_of_relHom f c r, hs c r]
  let rawOf : RelHom T (starStruct k D) → P → δ := fun f ⟨t, i⟩ ↦
    match hft : f t with
    | .inl ⟨j, a⟩ =>
      have hst : s t = .tup j := (hf_sort f t).symm.trans (by rw [hft]; rfl)
      a (Fin.cast (congrArg StarSort.width hst) i)
    | .inr d =>
      have hst : s t = .rel d.sym := (hf_sort f t).symm.trans (by rw [hft]; rfl)
      d.tuple (Fin.cast (congrArg StarSort.width hst) i)
  have hraw_tup : ∀ (f : RelHom T (starStruct k D)) (t : Fin n) (j : Fin k)
      (a : Fin (j.val + 1) → _) (hft : f t = .inl ⟨j, a⟩) (ht : s t = .tup j)
      (i : Fin (j.val + 1)),
      rawOf f ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩ = a i := by
    intro f t j a hft ht i
    dsimp only [rawOf]; split
    · rename_i j' a' hft'
      have h := Sigma.mk.inj (Sum.inl.inj (hft.symm.trans hft'))
      cases h.1; cases eq_of_heq h.2
      exact congrArg a (Fin.ext rfl)
    · rename_i d hft'; exact (Sum.inl_ne_inr (hft.symm.trans hft')).elim
  have hraw_rel : ∀ (f : RelHom T (starStruct k D)) (t : Fin n) (R : σ.Rel)
      (a : Fin (σ.arity R) → _) (ha : a ∈ D.rel R)
      (hft : f t = .inr (Constraint.mk R a ha)) (ht : s t = .rel R)
      (i : Fin (σ.arity R)),
      rawOf f ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩ = a i := by
    intro f t R a ha hft ht i
    dsimp only [rawOf]; split
    · rename_i j' a' hft'; exact (Sum.inr_ne_inl (hft.symm.trans hft')).elim
    · rename_i d hft'
      have h := Sum.inr.inj (hft.symm.trans hft')
      subst h
      exact congrArg a (Fin.ext rfl)
  let fromStar : RelHom T (starStruct k D) → RelHom (ftreeQuotStruct T s hs) D := fun f ↦
    have hresp : ∀ p₁ p₂ : P, setoid.r p₁ p₂ → rawOf f p₁ = rawOf f p₂ := by
      intro p₁ p₂ hr'
      induction hr' with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | rel _ _ hst =>
        cases hst with
        | tupEq c j S hc t ht_eq ht hi hi' =>
          rcases c with ⟨Rs, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hc ht_eq
          subst hc
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu ht_eq
          subst ht_eq
          obtain ⟨a, ha0, haS⟩ := (mem_starStruct_tupEq_iff k D j S _).1 (f.map_rel hu)
          exact (hraw_tup f _ j a ha0 ht _).trans
            ((haS _ hi _ hi').trans (hraw_tup f _ j a ha0 ht _).symm)
        | relEq c R S hc t ht_eq ht hi hi' =>
          rcases c with ⟨Rs, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hc ht_eq
          subst hc
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu ht_eq
          subst ht_eq
          obtain ⟨a, ha, ha0, haS⟩ := (mem_starStruct_relEq_iff k D R S _).1 (f.map_rel hu)
          exact (hraw_rel f _ R a ha ha0 ht _).trans
            ((haS _ hi _ hi').trans (hraw_rel f _ R a ha ha0 ht _).symm)
        | tupProj c j j' idx hc t₀ t₁ ht₀_eq ht₁_eq ht₀ ht₁ r =>
          rcases c with ⟨Rs, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hc ht₀_eq ht₁_eq
          subst hc
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu ht₀_eq ht₁_eq
          subst ht₀_eq; subst ht₁_eq
          obtain ⟨a, ha0, ha1⟩ := (mem_starStruct_tupProj_iff k D j j' idx _).1 (f.map_rel hu)
          exact (hraw_tup f _ j' (a ∘ idx) ha1 ht₁ r).trans
            (hraw_tup f _ j a ha0 ht₀ (idx r)).symm
        | relProj c R j idx hc t₀ t₁ ht₀_eq ht₁_eq ht₀ ht₁ r =>
          rcases c with ⟨Rs, ⟨u, hu⟩⟩
          dsimp only [Constraint.sym_sigma, Constraint.tuple_sigma] at hc ht₀_eq ht₁_eq
          subst hc
          dsimp only [starSig_arity_tupEq, starSig_arity_tupProj,
            starSig_arity_relEq, starSig_arity_relProj] at u hu ht₀_eq ht₁_eq
          subst ht₀_eq; subst ht₁_eq
          obtain ⟨a, ha, ha0, ha1⟩ := (mem_starStruct_relProj_iff k D R j idx _).1 (f.map_rel hu)
          exact (hraw_tup f _ j (a ∘ idx) ha1 ht₁ r).trans
            (hraw_rel f _ R a ha ha0 ht₀ (idx r)).symm
    { toFun := Quotient.lift (rawOf f) hresp
      map_rel' := fun R u hu ↦ by
        obtain ⟨t, ht, rfl⟩ := (mem_ftreeQuotStruct_iff T s hs R u).1 hu
        cases hft : f t with
        | inl p => have hst := hf_sort f t; rw [hft, ht] at hst; cases hst
        | inr d =>
          rcases d with ⟨Rd, ⟨a, ha⟩⟩
          have hst := hf_sort f t; rw [hft, ht] at hst
          have hR : Rd = R := by cases hst; rfl
          subst hR
          have hfun : (fun i ↦ Quotient.lift (rawOf f) hresp
              (π ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩)) = a :=
            funext fun i ↦ hraw_rel f t Rd a ha hft ht i
          change (fun i ↦ Quotient.lift (rawOf f) hresp
              (π ⟨t, Fin.cast (congrArg StarSort.width ht.symm) i⟩)) ∈ D.rel Rd
          rw [hfun]; exact ha }
  refine
    { toFun := toStar
      invFun := fromStar
      left_inv := fun g ↦ by
        ext q
        refine Quotient.inductionOn q fun ⟨t, i⟩ ↦ ?_
        change rawOf (toStar g) ⟨t, i⟩ = g (π ⟨t, i⟩)
        cases hst : s t with
        | tup j =>
          have hft : toStar g t = .inl ⟨j, fun r ↦
              g (π ⟨t, Fin.cast (congrArg StarSort.width hst.symm) r⟩)⟩ := by
            change (match h : s t with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j' hj'; cases hst.symm.trans hj'; rfl
            · rename_i R' hR'; cases hst.symm.trans hR'
          have hi := hraw_tup (toStar g) t j _ hft hst (Fin.cast (congrArg StarSort.width hst) i)
          have hcast : (⟨t, Fin.cast (congrArg StarSort.width hst.symm)
              (Fin.cast (congrArg StarSort.width hst) i)⟩ : P) = ⟨t, i⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
          exact (congrArg (rawOf (toStar g)) hcast.symm).trans
            (hi.trans (congrArg (fun p ↦ g (π p)) hcast))
        | rel R =>
          have hft : toStar g t = .inr (Constraint.mk R
              (fun r ↦ g (π ⟨t, Fin.cast (congrArg StarSort.width hst.symm) r⟩))
              (g.map_rel ((mem_ftreeQuotStruct_iff T s hs R _).2 ⟨t, hst, rfl⟩))) := by
            change (match h : s t with | .tup _ => _ | .rel _ => _) = _
            split
            · rename_i j' hj'; cases hst.symm.trans hj'
            · rename_i R' hR'; cases hst.symm.trans hR'; rfl
          have hi := hraw_rel (toStar g) t R _ _ hft hst (Fin.cast (congrArg StarSort.width hst) i)
          have hcast : (⟨t, Fin.cast (congrArg StarSort.width hst.symm)
              (Fin.cast (congrArg StarSort.width hst) i)⟩ : P) = ⟨t, i⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
          exact (congrArg (rawOf (toStar g)) hcast.symm).trans
            (hi.trans (congrArg (fun p ↦ g (π p)) hcast))
      right_inv := fun f ↦ by
        ext t
        cases hft : f t with
        | inl p =>
          rcases p with ⟨j, a⟩
          have hst : s t = .tup j := (hf_sort f t).symm.trans (by rw [hft]; rfl)
          change toStar (fromStar f) t = f t
          rw [hft]
          change (match h : s t with | .tup _ => _ | .rel _ => _) = _
          split
          · rename_i j' hj'; cases hst.symm.trans hj'; congr 2; funext i
            exact hraw_tup f t j a hft hst i
          · rename_i R' hR'; cases hst.symm.trans hR'
        | inr d =>
          rcases d with ⟨R, ⟨a, ha⟩⟩
          have hst : s t = .rel R := (hf_sort f t).symm.trans (by rw [hft]; rfl)
          change toStar (fromStar f) t = f t
          rw [hft]
          change (match h : s t with | .tup _ => _ | .rel _ => _) = _
          split
          · rename_i j' hj'; cases hst.symm.trans hj'
          · rename_i R' hR'
            cases hst.symm.trans hR'
            congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
            exact hraw_rel f t R a ha hft hst i }

private lemma homCount_zero_of_inconsistent_sorts {σ : RelSig.{u}} [Fintype σ.Rel] {k n : ℕ}
    {T : RelStruct (starSig σ k) (Fin n)}
    (hsort : ¬∃ s : Fin n → StarSort σ k,
      ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
        s (c.tuple r) = starRelArgSort c.sym r)
    {δ : Type*} [Fintype δ] (D : RelStruct σ δ) :
    homCount T (starStruct k D) = 0 := by
  classical
  rw [homCount_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ hsort ⟨fun t ↦ starElemSort (f t), fun c r ↦ starElemSort_of_relHom f c r⟩⟩

/-- Forward direction `(1) → (2)` of Claim 10 (`main.tex:1085-1123`). -/
theorem ftree_to_treewidth_homCount {σ : RelSig.{u}} [Fintype σ.Rel]
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStruct σ α} {B : RelStruct σ β} {k : ℕ} (hk : 1 ≤ k)
    (hr : ∀ R : σ.Rel, σ.arity R ≤ k)
    (hQ : ∀ (n : ℕ) (Q : RelStruct σ (Fin n)), HasTreewidthLt Q k → homCount Q A = homCount Q B)
    {n : ℕ} (T : RelStruct (starSig σ k) (Fin n)) (hT : IsFTree T) :
    homCount T (starStruct k A) = homCount T (starStruct k B) := by
  classical
  by_cases hC : IsEmpty (Constraint T)
  · have hsub : Subsingleton (Fin n) := ⟨fun u v ↦ by
      obtain ⟨w⟩ := hT.isTree.connected (.inl u) (.inl v)
      cases w with
      | nil => rfl
      | @cons _ y _ hadj _ =>
        cases y with
        | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ hadj).elim
        | inr c => exact isEmptyElim c⟩
    have hne : Nonempty (Fin n) := by
      obtain ⟨x⟩ := hT.isTree.connected.nonempty
      cases x with
      | inl a => exact ⟨a⟩
      | inr c => exact isEmptyElim c
    obtain ⟨t₀⟩ := hne
    obtain ⟨hcard_v, hcard_r⟩ := card_eq_of_homCount_tw hk hr hQ
    rw [homCount_zero_constr_ftree hC hsub t₀ A, homCount_zero_constr_ftree hC hsub t₀ B, hcard_v]
    congr 1
    exact Finset.sum_congr rfl fun R _ ↦ hcard_r R
  · rw [not_isEmpty_iff] at hC
    obtain ⟨c₀⟩ := hC
    have hall_inc : ∀ t : Fin n, ∃ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
        c.tuple r = t := fun t ↦ by
      obtain ⟨w⟩ := hT.isTree.connected (.inl t) (.inr c₀)
      cases w with
      | @cons _ y _ hadj _ =>
        cases y with
        | inl _ => exact (not_factorGraph_adj_inl_inl T _ _ hadj).elim
        | inr c => exact ⟨c, (factorGraph_adj_inl_inr_iff T t c).1 hadj⟩
    by_cases hsort : ∃ s : Fin n → StarSort σ k,
        ∀ (c : Constraint T) (r : Fin ((starSig σ k).arity c.sym)),
          s (c.tuple r) = starRelArgSort c.sym r
    · obtain ⟨s, hs⟩ := hsort
      let P := Σ t : Fin n, Fin (s t).width
      let step := FTreeEqStep T s hs
      let setoid : Setoid P := Relation.EqvGen.setoid step
      let Q_univ := Quotient setoid
      let π : P → Q_univ := Quotient.mk setoid
      let Q_raw := ftreeQuotStruct T s hs
      have htw_raw : HasTreewidthLt Q_raw k := by
        rw [hasTreewidthLt_iff]
        let G := ftreeVertGraph T
        have hG : G.IsTree := ftreeVertGraph_isTree hT
        let bag : Fin n → Finset Q_univ := fun t ↦
          Finset.univ.image fun i : Fin (s t).width ↦ π ⟨t, i⟩
        refine ⟨n, G, bag, ⟨hG, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
        · intro q
          refine Quotient.inductionOn q fun ⟨t, i⟩ ↦
            ⟨t, Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)⟩
        · intro c
          obtain ⟨t, ht, hu⟩ := (mem_ftreeQuotStruct_iff T s hs c.sym c.tuple).1 c.2.2
          refine ⟨t, ?_⟩
          rintro _ ⟨i, rfl⟩
          rw [hu]
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
        · intro u v q hu hv p hp w hw
          simp only [bag, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
          rcases hu with ⟨iu, hqu⟩
          rcases hv with ⟨iv, hqv⟩
          have heqv : Relation.EqvGen step ⟨u, iu⟩ ⟨v, iv⟩ :=
            Quotient.exact (hqu.trans hqv.symm)
          have hstep_adj : ∀ {x y : P}, step x y → x.1 = y.1 ∨ G.Adj x.1 y.1 := by
            intro x y hst
            cases hst with
            | tupEq _ _ _ _ _ _ _ _ _ => exact Or.inl rfl
            | relEq _ _ _ _ _ _ _ _ _ => exact Or.inl rfl
            | tupProj c _ _ _ _ t₀ t₁ ht₀_eq ht₁_eq _ _ _ =>
              by_cases heq : t₁ = t₀
              · exact Or.inl heq
              · exact Or.inr ⟨heq, c, ⟨_, ht₁_eq⟩, ⟨_, ht₀_eq⟩⟩
            | relProj c _ _ _ _ t₀ t₁ ht₀_eq ht₁_eq _ _ _ =>
              by_cases heq : t₁ = t₀
              · exact Or.inl heq
              · exact Or.inr ⟨heq, c, ⟨_, ht₁_eq⟩, ⟨_, ht₀_eq⟩⟩
          have hex_walk : ∀ {x y : P}, Relation.EqvGen step x y → π x = q →
              ∃ W : G.Walk x.1 y.1, ∀ z ∈ W.support, q ∈ (bag z : Set Q_univ) := by
            intro x y h hxq
            induction h with
            | refl z =>
              exact ⟨SimpleGraph.Walk.nil, fun t ht ↦ by
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; subst ht
                exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨z.2, Finset.mem_univ _, hxq⟩)⟩
            | rel x y hxy =>
              have hyq : π y = q := (Quotient.sound (Relation.EqvGen.rel _ _ hxy)).symm.trans hxq
              rcases hstep_adj hxy with heq | hadj
              · exact ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl heq, fun t ht ↦ by
                  simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
                    List.mem_singleton] at ht; subst ht
                  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, hxq⟩)⟩
              · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun t ht ↦ by
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at ht
                  rcases ht with rfl | rfl
                  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, hxq⟩)
                  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨y.2, Finset.mem_univ _, hyq⟩)⟩
            | symm x y hxy ih =>
              have hx : π x = q := (Quotient.sound hxy).trans hxq
              obtain ⟨W, hW⟩ := ih hx
              exact ⟨W.reverse, fun t ht ↦ hW t (by simpa using ht)⟩
            | trans x y z hxy hyz ih₁ ih₂ =>
              have hyq : π y = q := (Quotient.sound hxy).symm.trans hxq
              obtain ⟨W₁, hW₁⟩ := ih₁ hxq
              obtain ⟨W₂, hW₂⟩ := ih₂ hyq
              refine ⟨W₁.append W₂, fun t ht ↦ ?_⟩
              rcases (SimpleGraph.Walk.mem_support_append_iff W₁ W₂).1 ht with h1 | h2
              · exact hW₁ t h1
              · exact hW₂ t h2
          obtain ⟨W, hW⟩ := hex_walk heqv hqu
          have huniq := hG.existsUnique_path u v
          have hpeq : p = W.toPath.1 := huniq.unique hp W.toPath.2
          rw [hpeq] at hw
          exact hW w (SimpleGraph.Walk.support_toPath_subset_support W hw)
        · exact Finset.card_image_le.trans (by simpa using StarSort.width_le hr (s t))
      let eFin : Q_univ ≃ Fin (Fintype.card Q_univ) := Fintype.equivFin Q_univ
      let Q_fin := Q_raw.comapEquiv eFin.symm
      let iso : RelIso Q_raw Q_fin := (RelStruct.comapEquivIso Q_raw eFin.symm).symm
      have htw_fin : HasTreewidthLt Q_fin k := hasTreewidthLt_of_relIso iso htw_raw
      let reflA : RelIso A A := { toEquiv := Equiv.refl _, map_rel_iff' := fun _ _ ↦ Iff.rfl }
      let reflB : RelIso B B := { toEquiv := Equiv.refl _, map_rel_iff' := fun _ _ ↦ Iff.rfl }
      rw [homCount_ftree_eq_quot T s hs hall_inc A, homCount_ftree_eq_quot T s hs hall_inc B,
        homCount_congr iso reflA, homCount_congr iso reflB]
      exact hQ _ Q_fin htw_fin
    · rw [homCount_zero_of_inconsistent_sorts hsort A, homCount_zero_of_inconsistent_sorts hsort B]

end Papers.arxiv_2107_02956
