module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Alberto Ravagnani, "The
   Curious Case of the Diamond Network", arXiv:2107.02144 (v1),
   https://arxiv.org/abs/2107.02144. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AdversarialNetwork
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Linear

import Mathlib.Data.Fintype.Pi

/-!
# Preliminaries: Adversarial Communication Networks, Transfer Channels, and Example II.5

This module formalizes Section II (Definitions II.1–II.7, Notation II.4, and Example II.5) of
Allison Beemer and Alberto Ravagnani, *"The Curious Case of the Diamond Network"*
(`arXiv:2107.02144v1`), built directly on the shared carriers `DirectedMultigraph`,
`InformationTheory.AdversarialNetwork`, `InformationTheory.RestrictedAdversary`,
`AdversarialNetwork.transferChannel`, and `AdversarialNetwork.oneShotCapacity`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02144.IsSingleSourceNetwork`: conditions (A)–(F) of Definition II.1 on an
  `InformationTheory.AdversarialNetwork`.
- `Papers.arxiv_2107_02144.edgePrecedes`, `Papers.arxiv_2107_02144.IsCompatibleOrder`,
  `Papers.arxiv_2107_02144.exists_compatibleLinearOrder`: the edge-precedence partial order
  `e₁ ≼ e₂` and its extension to a compatible total order on edges.
- `Papers.arxiv_2107_02144.IsEdgeSetPreceding`,
  `Papers.arxiv_2107_02144.orderedTransferSet`, `Papers.arxiv_2107_02144.IsOuterCode`,
  `Papers.arxiv_2107_02144.IsGoodOuterCode`, `Papers.arxiv_2107_02144.oneShotCapacity_eq_sSup`:
  edge-set precedence (Definition II.3), order-indexed transfer sets (Notation II.4), outer codes,
  unambiguous decodability (Definition II.6), and one-shot capacity (Definition II.7).
- `Papers.arxiv_2107_02144.Node4`, `Papers.arxiv_2107_02144.exampleNetwork`,
  `Papers.arxiv_2107_02144.transferSet_exampleNetwork`: Example II.5 and its Hamming-ball
  transfer set characterization.

## Source correspondence

- Section II (``, `BR.tex` lines 167–300): Definitions II.1–II.3
  (``), Notation II.4 (``), Example II.5 (``, Figure 1
  ``), and Definitions II.6–II.7.
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph

/-! ### Order-isomorphism, multigraph, and walk helpers -/

/-- For a 1-element set `s = {a}`, `s.orderIsoOfFin` maps `0` to `a`. -/
private theorem orderIsoOfFin_singleton {E : Type*} [LinearOrder E] {s : Finset E} {a : E}
    (hs : s = {a}) (h : s.card = 1) (i : Fin 1) : (s.orderIsoOfFin h i).1 = a :=
  Finset.mem_singleton.mp (hs ▸ (s.orderIsoOfFin h i).2)

/-- For a 3-element set `s = {a, b, c}` with `a < b < c`, `s.orderIsoOfFin` maps `0, 1, 2` to
`a, b, c`. -/
private theorem orderIsoOfFin_triple {E : Type*} [LinearOrder E] {s : Finset E} {a b c : E}
    (hab : a < b) (hbc : b < c) (hs : s = {a, b, c}) (h : s.card = 3) :
    (s.orderIsoOfFin h ⟨0, by decide⟩).1 = a ∧
      (s.orderIsoOfFin h ⟨1, by decide⟩).1 = b ∧
      (s.orderIsoOfFin h ⟨2, by decide⟩).1 = c := by
  have hac : a < c := lt_trans hab hbc
  let x₀ := (s.orderIsoOfFin h ⟨0, by decide⟩).1
  let x₁ := (s.orderIsoOfFin h ⟨1, by decide⟩).1
  let x₂ := (s.orderIsoOfFin h ⟨2, by decide⟩).1
  have hm₀ : x₀ ∈ ({a, b, c} : Finset E) := hs ▸ (s.orderIsoOfFin h ⟨0, by decide⟩).2
  have hm₁ : x₁ ∈ ({a, b, c} : Finset E) := hs ▸ (s.orderIsoOfFin h ⟨1, by decide⟩).2
  have hm₂ : x₂ ∈ ({a, b, c} : Finset E) := hs ▸ (s.orderIsoOfFin h ⟨2, by decide⟩).2
  have h₀ : x₀ = a ∨ x₀ = b ∨ x₀ = c := by simpa [x₀] using hm₀
  have h₁ : x₁ = a ∨ x₁ = b ∨ x₁ = c := by simpa [x₁] using hm₁
  have h₂ : x₂ = a ∨ x₂ = b ∨ x₂ = c := by simpa [x₂] using hm₂
  have hlt₀₁ : x₀ < x₁ :=
    (s.orderIsoOfFin h).strictMono (by decide : (⟨0, by decide⟩ : Fin 3) < ⟨1, by decide⟩)
  have hlt₁₂ : x₁ < x₂ :=
    (s.orderIsoOfFin h).strictMono (by decide : (⟨1, by decide⟩ : Fin 3) < ⟨2, by decide⟩)
  rcases h₀ with h₀ | h₀ | h₀ <;> rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  all_goals
    first
    | exact ⟨h₀, h₁, h₂⟩
    | (exfalso; rw [h₀, h₁] at hlt₀₁; rw [h₁, h₂] at hlt₁₂; first
        | exact lt_irrefl _ hlt₀₁ | exact lt_irrefl _ hlt₁₂
        | exact lt_asymm hab hlt₀₁ | exact lt_asymm hab hlt₁₂
        | exact lt_asymm hbc hlt₀₁ | exact lt_asymm hbc hlt₁₂
        | exact lt_asymm hac hlt₀₁ | exact lt_asymm hac hlt₁₂)

/-- Inversion helper for `Finset.orderIsoOfFin`: if `(s.orderIsoOfFin h i).1 = e`, then
`(s.orderIsoOfFin h).symm ⟨e, he⟩ = i`. -/
private theorem orderIsoOfFin_symm_eq {E : Type*} [LinearOrder E] {s : Finset E} {k : ℕ}
    (h : s.card = k) {i : Fin k} {e : E} (he : e ∈ s) (hi : (s.orderIsoOfFin h i).1 = e) :
    (s.orderIsoOfFin h).symm ⟨e, he⟩ = i := by
  apply (s.orderIsoOfFin h).injective
  rw [OrderIso.apply_symm_apply]
  exact Subtype.ext hi.symm

/-- Incoming edge sets of distinct vertices in a `DirectedMultigraph` are disjoint. -/
theorem disjoint_inEdges_graph {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {u v : V} (hne : u ≠ v) :
    Disjoint (G.inEdges u) (G.inEdges v) := by
  rw [Finset.disjoint_left]
  intro e hu hv
  exact hne (((G.mem_inEdges u e).mp hu).symm.trans ((G.mem_inEdges v e).mp hv))

/-- Outgoing edge sets of distinct vertices in a `DirectedMultigraph` are disjoint. -/
theorem disjoint_outEdges_graph {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {u v : V} (hne : u ≠ v) :
    Disjoint (G.outEdges u) (G.outEdges v) := by
  rw [Finset.disjoint_left]
  intro e hu hv
  exact hne (((G.mem_outEdges u e).mp hu).symm.trans ((G.mem_outEdges v e).mp hv))

/-- The cardinality of `S.biUnion G.inEdges` equals `∑ v ∈ S, G.indeg v`. -/
theorem card_biUnion_inEdges_graph {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (S : Finset V) :
    (S.biUnion G.inEdges).card = ∑ v ∈ S, G.indeg v :=
  Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_inEdges_graph G hne

/-- The cardinality of `S.biUnion G.outEdges` equals `∑ v ∈ S, G.outdeg v`. -/
theorem card_biUnion_outEdges_graph {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (S : Finset V) :
    (S.biUnion G.outEdges).card = ∑ v ∈ S, G.outdeg v :=
  Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_outEdges_graph G hne

/-- The list of edges traversed by a directed walk in a `DirectedMultigraph`. -/
@[expose] def walkEdges {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} {u v : V} :
    G.DirectedWalk T u v → List E
  | .nil _ => []
  | .cons e _ _ _ p => e :: walkEdges p

@[simp] theorem walkEdges_nil {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    walkEdges (.nil (G := G) (T := T) u) = [] := rfl

@[simp] theorem walkEdges_cons {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v)
    (p : G.DirectedWalk T v w) :
    walkEdges (.cons e he hs ht p) = e :: walkEdges p := rfl

@[simp] theorem length_walkEdges {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) : (walkEdges p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ p ih => simp [ih]

/-- Directed reachability `G.ReachesAvoiding (U : Set E) u v` holds if and only if there is a
directed walk from `u` to `v` using no edge of `U`. -/
theorem reachesAvoiding_iff_exists_walk {V E : Type*} [Fintype E]
    (G : DirectedMultigraph V E) (U : Finset E) (u v : V) :
    G.ReachesAvoiding (U : Set E) u v ↔
      ∃ p : G.DirectedWalk Finset.univ u v, ∀ e ∈ walkEdges p, e ∉ U := by
  rw [reachesAvoiding_def]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil v, by simp⟩
    | @head a b hstep _ ih =>
      rcases hstep with ⟨e, he, hs, ht⟩
      rcases ih with ⟨p, hp⟩
      refine ⟨.cons e (Finset.mem_univ e) hs ht p, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'p
      · exact he
      · exact hp e' he'p
  · rintro ⟨p, hp⟩
    induction p with
    | nil x => exact Relation.ReflTransGen.refl
    | cons e _ hs ht p ih =>
      have heU : e ∉ (U : Set E) := hp e List.mem_cons_self
      have hstep : Relation.ReflTransGen
          (fun x y ↦ ∃ e' : E, e' ∉ (U : Set E) ∧ G.src e' = x ∧ G.tgt e' = y) _ _ :=
        Relation.ReflTransGen.single ⟨e, heU, hs, ht⟩
      exact hstep.trans (ih fun e' he' ↦ hp e' (List.mem_cons_of_mem e he'))

/-- Any `DirectedMultigraph` admitting a strictly increasing vertex level function `lvl : V → ℕ`
is acyclic. -/
theorem isAcyclic_of_level {V E : Type*} {G : DirectedMultigraph V E} (lvl : V → ℕ)
    (hlvl : ∀ e : E, lvl (G.src e) < lvl (G.tgt e)) : G.IsAcyclic := by
  rw [isAcyclic_iff]
  intro v hcyc
  have hlt : ∀ {x y : V},
      Relation.TransGen (fun a b ↦ ∃ e : E, G.src e = a ∧ G.tgt e = b) x y →
      lvl x < lvl y := by
    intro x y h
    induction h with
    | single h1 => rcases h1 with ⟨e, rfl, rfl⟩; exact hlvl e
    | tail _ h2 ih => rcases h2 with ⟨e, rfl, rfl⟩; exact lt_trans ih (hlvl e)
  exact lt_irrefl (lvl v) (hlt hcyc)

/-- Along any directed walk, a strictly edge-increasing level function is nondecreasing. -/
theorem level_le_of_directedWalk {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E}
    (lvl : V → ℕ) (hlvl : ∀ e : E, lvl (G.src e) < lvl (G.tgt e)) :
    ∀ {u v : V}, G.DirectedWalk T u v → lvl u ≤ lvl v
  | _, _, .nil _ => le_rfl
  | _, _, .cons e _ hs ht p =>
    Nat.le_of_lt (lt_of_lt_of_le (hs ▸ ht ▸ hlvl e) (level_le_of_directedWalk lvl hlvl p))

private theorem transGen_reachesIn_forget {V E : Type*} [Fintype E]
    {G : DirectedMultigraph V E} {u v : V}
    (ht : Relation.TransGen (fun x y ↦ ∃ e ∈ Finset.univ, G.src e = x ∧ G.tgt e = y) u v) :
    Relation.TransGen (fun x y ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y) u v := by
  induction ht with
  | single h => rcases h with ⟨e, _, hs, ht⟩; exact Relation.TransGen.single ⟨e, hs, ht⟩
  | tail _ h ih => rcases h with ⟨e, _, hs, ht⟩; exact ih.tail ⟨e, hs, ht⟩

/-! ### Definition II.1: Single-source communication networks -/

/-- A single-source communication network `N` on finite vertex and edge types satisfies
conditions (A), (D), (E), and (F) of Definition II.1 (`BR.tex` lines 173–187):
`N.graph` is acyclic, `N.terminals` is nonempty and excludes `N.source`, every terminal is
reachable from `N.source`, and every intermediate vertex lies on a directed walk from `N.source`
to some terminal. -/
def IsSingleSourceNetwork {V E : Type*} [Fintype E] (N : AdversarialNetwork V E) : Prop :=
  N.graph.IsAcyclic ∧
    N.terminals.Nonempty ∧
    N.source ∉ N.terminals ∧
    (∀ t ∈ N.terminals, N.graph.ReachesIn Finset.univ N.source t) ∧
    (∀ v : V, v ≠ N.source → v ∉ N.terminals →
      N.graph.ReachesIn Finset.univ N.source v ∧
        ∃ t ∈ N.terminals, N.graph.ReachesIn Finset.univ v t)

theorem isSingleSourceNetwork_def {V E : Type*} [Fintype E] (N : AdversarialNetwork V E) :
    IsSingleSourceNetwork N ↔
      N.graph.IsAcyclic ∧
      N.terminals.Nonempty ∧
      N.source ∉ N.terminals ∧
      (∀ t ∈ N.terminals, N.graph.ReachesIn Finset.univ N.source t) ∧
      (∀ v : V, v ≠ N.source → v ∉ N.terminals →
        N.graph.ReachesIn Finset.univ N.source v ∧
          ∃ t ∈ N.terminals, N.graph.ReachesIn Finset.univ v t) := Iff.rfl

private theorem transGen_of_reachesIn_append_edge {V E : Type*} [Fintype E]
    {G : DirectedMultigraph V E} {u : V} {e : E}
    (hreach : G.ReachesIn Finset.univ u (G.src e)) :
    Relation.TransGen (fun x y ↦ ∃ e' : E, G.src e' = x ∧ G.tgt e' = y) u (G.tgt e) := by
  rw [reachesIn_def] at hreach
  have hsingle : Relation.TransGen (fun x y ↦ ∃ e' : E, G.src e' = x ∧ G.tgt e' = y)
      (G.src e) (G.tgt e) := Relation.TransGen.single ⟨e, rfl, rfl⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with rfl | ht
  · exact hsingle
  · exact (transGen_reachesIn_forget ht).trans hsingle

/-- In a single-source communication network, every vertex `v` is reachable from `N.source`. -/
theorem IsSingleSourceNetwork.reaches_from_source {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) (v : V) :
    N.graph.ReachesIn Finset.univ N.source v := by
  by_cases hvS : v = N.source
  · subst hvS; exact ReachesIn.refl N.graph Finset.univ N.source
  · by_cases hvT : v ∈ N.terminals
    · exact hN.2.2.2.1 v hvT
    · exact (hN.2.2.2.2 v hvS hvT).1

/-- In a single-source communication network, no edge has target equal to `N.source`. -/
theorem IsSingleSourceNetwork.tgt_ne_source {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) (e : E) :
    N.graph.tgt e ≠ N.source := by
  intro htgt
  have hcyc := transGen_of_reachesIn_append_edge (hN.reaches_from_source (N.graph.src e))
  rw [htgt] at hcyc
  exact (isAcyclic_iff N.graph).mp hN.1 N.source hcyc

/-- In a single-source communication network, `out(N.source)` is nonempty. -/
theorem IsSingleSourceNetwork.outEdges_source_nonempty {V E : Type*}
    [Fintype E] [DecidableEq V]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) :
    (N.graph.outEdges N.source).Nonempty := by
  rcases hN.2.1 with ⟨t, ht⟩
  rcases (N.graph.reachesIn_iff_nonempty_directedWalk Finset.univ N.source t).mp
    (hN.2.2.2.1 t ht) with ⟨p⟩
  cases p with
  | nil => exact (hN.2.2.1 ht).elim
  | cons e _ hs _ _ => exact ⟨e, (N.graph.mem_outEdges N.source e).mpr hs⟩

/-- In a single-source communication network, `deg⁺(N.source) > 0`. -/
theorem IsSingleSourceNetwork.outdeg_source_pos {V E : Type*} [Fintype E] [DecidableEq V]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) :
    0 < N.graph.outdeg N.source :=
  Finset.card_pos.mpr hN.outEdges_source_nonempty

/-! ### Edge precedence, compatible linear orders, and edge-set precedence -/

/-- Edge `e₁` precedes edge `e₂` (`e₁ ≼ e₂`) if `e₁ = e₂` or there exists a directed walk from
`N.graph.tgt e₁` to `N.graph.src e₂`. -/
def edgePrecedes {V E : Type*} [Fintype E] (N : AdversarialNetwork V E) (e₁ e₂ : E) : Prop :=
  e₁ = e₂ ∨ N.graph.ReachesIn Finset.univ (N.graph.tgt e₁) (N.graph.src e₂)

@[simp, grind =] theorem edgePrecedes_def {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (e₁ e₂ : E) :
    edgePrecedes N e₁ e₂ ↔
      e₁ = e₂ ∨ N.graph.ReachesIn Finset.univ (N.graph.tgt e₁) (N.graph.src e₂) := Iff.rfl

@[refl] theorem edgePrecedes_refl {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (e : E) : edgePrecedes N e e := Or.inl rfl

/-- If `N.graph.ReachesIn Finset.univ (N.graph.tgt e₁) (N.graph.src e₂)`, then `e₁ ≠ e₂`. -/
theorem ne_of_reachesIn_tgt_src {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hacyc : N.graph.IsAcyclic) {e₁ e₂ : E}
    (hr : N.graph.ReachesIn Finset.univ (N.graph.tgt e₁) (N.graph.src e₂)) : e₁ ≠ e₂ := by
  rintro rfl
  rw [reachesIn_def] at hr
  have h1 : Relation.TransGen (fun x y ↦ ∃ e : E, N.graph.src e = x ∧ N.graph.tgt e = y)
      (N.graph.src e₁) (N.graph.tgt e₁) := Relation.TransGen.single ⟨e₁, rfl, rfl⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | ht
  · rw [← heq] at h1
    exact (isAcyclic_iff N.graph).mp hacyc _ h1
  · exact (isAcyclic_iff N.graph).mp hacyc _ (h1.trans (transGen_reachesIn_forget ht))

/-- In any acyclic network, `edgePrecedes N` is a partial order on `E`. -/
theorem isPartialOrder_edgePrecedes {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hacyc : N.graph.IsAcyclic) :
    IsPartialOrder E (edgePrecedes N) where
  refl _ := edgePrecedes_refl N _
  trans e₁ e₂ e₃ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | h₁₂
    · exact h₂₃
    · rcases h₂₃ with rfl | h₂₃
      · exact Or.inr h₁₂
      · exact Or.inr (h₁₂.trans ((ReachesIn.single (Finset.mem_univ e₂)).trans h₂₃))
  antisymm e₁ e₂ h₁₂ h₂₁ := by
    rcases h₁₂ with rfl | h₁₂
    · rfl
    · rcases h₂₁ with rfl | h₂₁
      · rfl
      · exfalso
        rw [reachesIn_def] at h₁₂ h₂₁
        let lift : ∀ {e₁ e₂ : E},
            Relation.ReflTransGen
              (fun x y ↦ ∃ e ∈ Finset.univ, N.graph.src e = x ∧ N.graph.tgt e = y)
              (N.graph.tgt e₁) (N.graph.src e₂) →
            Relation.TransGen (fun x y ↦ ∃ e : E, N.graph.src e = x ∧ N.graph.tgt e = y)
              (N.graph.src e₁) (N.graph.src e₂) := by
          intro a b h
          have s : Relation.TransGen (fun x y ↦ ∃ e : E, N.graph.src e = x ∧ N.graph.tgt e = y)
              (N.graph.src a) (N.graph.tgt a) := Relation.TransGen.single ⟨a, rfl, rfl⟩
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | ht
          · rwa [heq]
          · exact s.trans (transGen_reachesIn_forget ht)
        exact (isAcyclic_iff N.graph).mp hacyc (N.graph.src e₁) ((lift h₁₂).trans (lift h₂₁))

/-- A total order on `E` is compatible with `N` if it extends `edgePrecedes N`. -/
def IsCompatibleOrder {V E : Type*} [Fintype E] (N : AdversarialNetwork V E)
    [LinearOrder E] : Prop :=
  ∀ e₁ e₂ : E, edgePrecedes N e₁ e₂ → e₁ ≤ e₂

/-- Every acyclic network admits a compatible total order extending edge precedence (`BR.tex`
line 199). -/
theorem exists_compatibleLinearOrder {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hacyc : N.graph.IsAcyclic) :
    ∃ (ord : LinearOrder E), @IsCompatibleOrder V E _ N ord := by
  have _ : IsPartialOrder E (edgePrecedes N) := isPartialOrder_edgePrecedes hacyc
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (edgePrecedes N)
  classical
  let lo : LinearOrder E :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel s }
  exact ⟨lo, fun e₁ e₂ h ↦ hle e₁ e₂ h⟩

/-- Nonempty edge-set precedence (Definition II.3, ``): `U, U'` are nonempty
edge sets and every path from `N.source` to an edge `e' ∈ U'` passes through an edge of `U`. -/
def IsEdgeSetPreceding {V E : Type*} (N : AdversarialNetwork V E) (U U' : Finset E) : Prop :=
  U.Nonempty ∧ U'.Nonempty ∧ N.graph.EdgeSetPrecedes N.source (U : Set E) (U' : Set E)

@[simp, grind =] theorem isEdgeSetPreceding_def {V E : Type*} (N : AdversarialNetwork V E)
    (U U' : Finset E) :
    IsEdgeSetPreceding N U U' ↔
      U.Nonempty ∧ U'.Nonempty ∧ N.graph.EdgeSetPrecedes N.source (U : Set E) (U' : Set E) :=
  Iff.rfl

/-- Walk characterization of `IsEdgeSetPreceding`: for non-empty `U, U'`, `U` precedes `U'` iff
every directed walk from `N.source` to `N.graph.src e'` (`e' ∈ U'`) meets `U` in `p ++ [e']`. -/
theorem isEdgeSetPreceding_iff_forall_walk {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (U U' : Finset E) :
    IsEdgeSetPreceding N U U' ↔
      U.Nonempty ∧ U'.Nonempty ∧
        ∀ e' ∈ U', ∀ p : N.graph.DirectedWalk Finset.univ N.source (N.graph.src e'),
          ∃ e ∈ U, e ∈ walkEdges p ++ [e'] := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h e' he' p
    rw [edgeSetPrecedes_iff] at h
    rcases h e' he' with he'U | hnot
    · exact ⟨e', he'U, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · by_contra hno
      push Not at hno
      apply hnot
      rw [reachesAvoiding_iff_exists_walk]
      exact ⟨p, fun e he heU ↦ hno e heU (List.mem_append_left _ he)⟩
  · intro h
    rw [edgeSetPrecedes_iff]
    intro e' he'
    by_cases he'U : e' ∈ U
    · exact Or.inl he'U
    · right
      rw [reachesAvoiding_iff_exists_walk]
      rintro ⟨p, hp⟩
      rcases h e' he' p with ⟨e, heU, hemem⟩
      rcases List.mem_append.mp hemem with hep | he_sing
      · exact hp e hep heU
      · exact he'U ((List.mem_singleton.mp he_sing) ▸ heU)

private theorem inEdges_nonempty_of_walk_ne {V E : Type*} [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {t : V} :
    ∀ {u : V}, u ≠ t → G.DirectedWalk Finset.univ u t → (G.inEdges t).Nonempty
  | _, hne, .nil _ => (hne rfl).elim
  | _, _, .cons (v := v) e _ _ htgt q => by
    by_cases hvt : v = t
    · exact ⟨e, (G.mem_inEdges t e).mpr (htgt.trans hvt)⟩
    · exact inEdges_nonempty_of_walk_ne hvt q

/-- In any single-source network, `out(N.source)` precedes `in(t)` for every `t ∈ N.terminals`. -/
theorem isEdgeSetPreceding_outEdges_source_inEdges {V E : Type*}
    [Fintype E] [DecidableEq V]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N)
    {t : V} (ht : t ∈ N.terminals) :
    IsEdgeSetPreceding N (N.graph.outEdges N.source) (N.graph.inEdges t) := by
  refine ⟨hN.outEdges_source_nonempty, ?_, ?_⟩
  · rcases (N.graph.reachesIn_iff_nonempty_directedWalk Finset.univ N.source t).mp
      (hN.2.2.2.1 t ht) with ⟨p⟩
    exact inEdges_nonempty_of_walk_ne (u := N.source) (fun h ↦ hN.2.2.1 (h ▸ ht)) p
  · rw [edgeSetPrecedes_iff]
    intro e' _
    by_cases hsrc : N.graph.src e' = N.source
    · exact Or.inl ((N.graph.mem_outEdges N.source e').mpr hsrc)
    · right
      intro hreach
      rw [reachesAvoiding_def] at hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨_, ⟨e₀, he₀, hs₀, _⟩, _⟩
      · exact hsrc heq.symm
      · exact he₀ (Finset.mem_coe.mpr ((N.graph.mem_outEdges N.source e₀).mpr hs₀))

/-! ### Order-indexed transfer sets, outer codes, and Example II.5 -/

/-- Converts an order-indexed vector `x : Fin U.card → A` to `U → A` using `[LinearOrder E]`. -/
def ofFinInput {E A : Type*} [LinearOrder E] (U : Finset E) (x : Fin U.card → A) : U → A :=
  fun e ↦ x ((U.orderIsoOfFin rfl).symm e)

@[simp] theorem ofFinInput_apply {E A : Type*} [LinearOrder E] (U : Finset E)
    (x : Fin U.card → A) (e : U) :
    ofFinInput U x e = x ((U.orderIsoOfFin rfl).symm e) := by rfl

/-- Converts a set-indexed vector `y : U' → A` to `Fin U'.card → A` using `[LinearOrder E]`. -/
def toFinOutput {E A : Type*} [LinearOrder E] (U' : Finset E) (y : U' → A) : Fin U'.card → A :=
  fun j ↦ y (U'.orderIsoOfFin rfl j)

@[simp] theorem toFinOutput_apply {E A : Type*} [LinearOrder E] (U' : Finset E)
    (y : U' → A) (j : Fin U'.card) :
    toFinOutput U' y j = y (U'.orderIsoOfFin rfl j) := by rfl

/-- Order-indexed transfer set `Ω[N, adv, F, U → U'](x) ⊆ A^{|U'|}` (Notation II.4,
``). -/
noncomputable def orderedTransferSet {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    [LinearOrder E] (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Nonempty A] (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U U' : Finset E) (x : Fin U.card → A) : Set (Fin U'.card → A) :=
  toFinOutput U' '' N.transferChannel adv A hacyc F U U' (ofFinInput U x)

@[simp] theorem mem_orderedTransferSet_iff {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] [LinearOrder E] (N : AdversarialNetwork V E) (adv : RestrictedAdversary E)
    (A : Type*) [Nonempty A] (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U U' : Finset E) (x : Fin U.card → A) (y : Fin U'.card → A) :
    y ∈ orderedTransferSet N adv A hacyc F U U' x ↔
      ofFinInput U' y ∈ N.transferChannel adv A hacyc F U U' (ofFinInput U x) := by
  rw [orderedTransferSet]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have heq : ofFinInput U' (toFinOutput U' z) = z := by
      ext e
      simp
    rwa [heq]
  · intro hy
    refine ⟨ofFinInput U' y, hy, ?_⟩
    ext j
    simp

/-- An outer code (Definition II.6) is a nonempty subset `C ⊆ A^{out(S)}`. -/
def IsOuterCode {V E : Type*} [Fintype E] [DecidableEq V] (N : AdversarialNetwork V E)
    (A : Type*) (C : Finset (N.graph.outEdges N.source → A)) : Prop :=
  C.Nonempty

/-- A nonempty outer code `C` is unambiguous (good) for `(N, adv, F)` if distinct codewords
have disjoint transfer sets at every terminal. -/
def IsGoodOuterCode {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (C : Finset (N.graph.outEdges N.source → A)) : Prop :=
  C.Nonempty ∧ N.IsUnambiguousCode adv A hacyc F (C : Set _)

/-- One-shot capacity equals the supremum of `log_{|A|}(|C|)` over all network codes `F` and
good outer codes `C` (Definition II.7). -/
theorem oneShotCapacity_eq_sSup {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (hA : 2 ≤ Fintype.card A) :
    N.oneShotCapacity adv A hacyc =
      sSup {α : ℝ | ∃ (F : N.NetworkCode A) (C : Finset (N.graph.outEdges N.source → A)),
        IsGoodOuterCode N adv A hacyc F C ∧ α = Real.logb (Fintype.card A) C.card} := by
  apply le_antisymm
  · obtain ⟨F, C, hne, hcard, hC⟩ :=
      N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hacyc
    rw [N.oneShotCapacity_def, ← hcard]
    refine le_csSup ⟨N.oneShotCapacity adv A hacyc, ?_⟩ ⟨F, C, ⟨hne, hC⟩, rfl⟩
    rintro α ⟨F', C', hgood, rfl⟩
    exact N.logb_card_le_oneShotCapacity adv A hacyc hA F' hgood.1 hgood.2
  · apply csSup_le
    · obtain ⟨F, C, hne, _, hC⟩ :=
        N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hacyc
      exact ⟨Real.logb (Fintype.card A) C.card, F, C, ⟨hne, hC⟩, rfl⟩
    · rintro α ⟨F, C, hgood, rfl⟩
      exact N.logb_card_le_oneShotCapacity adv A hacyc hA F hgood.1 hgood.2

/-! ### Example II.5: 4-vertex, 5-edge network and Hamming ball transfer set -/

/-- The 4-vertex type `{S, V₁, V₂, T}` used for Example II.5, the Diamond Network, the Mirrored
Diamond Network, and the Theorem II.8 counterexample. -/
inductive Node4 : Type
  | S : Node4 | V1 : Node4 | V2 : Node4 | T : Node4
  deriving DecidableEq, Repr

instance instFintypeNode4 : Fintype Node4 where
  elems := {.S, .V1, .V2, .T}
  complete := by intro x; cases x <;> decide

/-- Topological level function on `Node4` (`S ↦ 0`, `V₁ ↦ 1`, `V₂ ↦ 2`, `T ↦ 3`). -/
@[expose] def Node4.level : Node4 → ℕ
  | .S => 0 | .V1 => 1 | .V2 => 2 | .T => 3

/-- Source map for the 5-edge network of Example II.5 (``). -/
def exampleSrc : Fin 5 → Node4
  | 0 => .S | 1 => .S | 2 => .S | 3 => .V1 | 4 => .V2

/-- Destination map for the 5-edge network of Example II.5 (``). -/
def exampleDst : Fin 5 → Node4
  | 0 => .V1 | 1 => .T | 2 => .V2 | 3 => .T | 4 => .T

/-- The 4-vertex, 5-edge communication network `N` of Example II.5 (``). -/
def exampleNetwork : AdversarialNetwork Node4 (Fin 5) where
  graph := ⟨exampleSrc, exampleDst⟩
  source := .S
  terminals := {.T}

theorem exampleNetwork_isAcyclic : exampleNetwork.graph.IsAcyclic :=
  isAcyclic_of_level Node4.level (by decide)

theorem exampleNetwork_isSingleSource : IsSingleSourceNetwork exampleNetwork := by
  refine ⟨exampleNetwork_isAcyclic, ⟨.T, by decide⟩, by decide, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact ReachesIn.single (Finset.mem_univ (1 : Fin 5))
  · intro v hvS hvT
    cases v with
    | S => exact (hvS rfl).elim
    | V1 => exact ⟨ReachesIn.single (Finset.mem_univ (0 : Fin 5)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (3 : Fin 5))⟩⟩
    | V2 => exact ⟨ReachesIn.single (Finset.mem_univ (2 : Fin 5)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (4 : Fin 5))⟩⟩
    | T => exact (hvT (by decide)).elim

/-- Adversary for Example II.5 corrupting up to `1` of the dashed edges `{0, 1, 2}`. -/
def exampleAdversary : RestrictedAdversary (Fin 5) :=
  { vulnerable := {0, 1, 2}, budget := 1 }

/-- Identity network code for Example II.5 (`V₁` forwards `e₁ ↦ e₄`, `V₂` forwards `e₃ ↦ e₅`). -/
noncomputable def exampleIdCode {A : Type*} [Nonempty A] : exampleNetwork.NetworkCode A :=
  fun v _ _ inp _ ↦
    if h : (exampleNetwork.graph.inEdges v).Nonempty then
      inp ⟨(exampleNetwork.graph.inEdges v).orderIsoOfFin rfl ⟨0, Finset.card_pos.mpr h⟩,
        ((exampleNetwork.graph.inEdges v).orderIsoOfFin rfl ⟨0, Finset.card_pos.mpr h⟩).2⟩
    else Classical.arbitrary A

private theorem exampleU_triple :
    ((({0, 1, 2} : Finset (Fin 5)).orderIsoOfFin rfl ⟨0, by decide⟩).1 = 0) ∧
      ((({0, 1, 2} : Finset (Fin 5)).orderIsoOfFin rfl ⟨1, by decide⟩).1 = 1) ∧
      ((({0, 1, 2} : Finset (Fin 5)).orderIsoOfFin rfl ⟨2, by decide⟩).1 = 2) :=
  orderIsoOfFin_triple (by decide) (by decide) rfl rfl

private theorem exampleU'_triple :
    ((({1, 3, 4} : Finset (Fin 5)).orderIsoOfFin rfl ⟨0, by decide⟩).1 = 1) ∧
      ((({1, 3, 4} : Finset (Fin 5)).orderIsoOfFin rfl ⟨1, by decide⟩).1 = 3) ∧
      ((({1, 3, 4} : Finset (Fin 5)).orderIsoOfFin rfl ⟨2, by decide⟩).1 = 4) :=
  orderIsoOfFin_triple (by decide) (by decide) rfl rfl

theorem example_isEdgeSetPreceding :
    IsEdgeSetPreceding exampleNetwork {0, 1, 2} {1, 3, 4} := by
  rw [isEdgeSetPreceding_iff_forall_walk]
  refine ⟨by decide, by decide, fun e' he' ↦ ?_⟩
  have he'case : e' = 1 ∨ e' = 3 ∨ e' = 4 := by revert e' he'; decide
  intro p
  rcases he'case with rfl | rfl | rfl
  · exact ⟨1, by decide, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · cases p with
    | cons e _ hs ht q =>
      subst ht
      have hle := level_le_of_directedWalk Node4.level (by decide) q
      have he0 : e = 0 := by
        fin_cases e <;> simp_all [exampleNetwork, exampleSrc, exampleDst, Node4.level]
      subst he0
      exact ⟨0, by decide, List.mem_append_left _ List.mem_cons_self⟩
  · cases p with
    | cons e _ hs ht q =>
      subst ht
      have hle := level_le_of_directedWalk Node4.level (by decide) q
      have he2 : e = 2 := by
        fin_cases e
        · exfalso
          cases q with
          | cons e' _ hs' ht' q' =>
            subst ht'
            have hle' := level_le_of_directedWalk Node4.level (by decide) q'
            fin_cases e' <;> simp_all [exampleNetwork, exampleSrc, exampleDst, Node4.level]
        all_goals simp_all [exampleNetwork, exampleSrc, exampleDst, Node4.level]
      subst he2
      exact ⟨2, by decide, List.mem_append_left _ List.mem_cons_self⟩

private theorem evalEdgeOut_example_mem {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A) (err : Fin 5 → Option A)
    {e : Fin 5} (he : e ∈ ({0, 1, 2} : Finset (Fin 5))) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err e =
      match err e with
      | some a => a
      | none => x ((({0, 1, 2} : Finset (Fin 5)).orderIsoOfFin rfl).symm ⟨e, he⟩) := by
  cases herr : err e with
  | some a => simp [herr]
  | none =>
    rw [exampleNetwork.evalEdgeOut_none A exampleNetwork_isAcyclic exampleIdCode _ _ err herr,
      exampleNetwork.evalEdgeIn_mem A exampleNetwork_isAcyclic exampleIdCode _ _ err he,
      ofFinInput_apply]

private theorem evalEdgeOut_example_zero {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A) (err : Fin 5 → Option A) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err 0 =
      match err 0 with | some a => a | none => x ⟨0, by decide⟩ := by
  simpa [orderIsoOfFin_symm_eq rfl _ exampleU_triple.1] using
    evalEdgeOut_example_mem x err (e := 0) (by decide)

private theorem evalEdgeOut_example_one {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A) (err : Fin 5 → Option A) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err 1 =
      match err 1 with | some a => a | none => x ⟨1, by decide⟩ := by
  simpa [orderIsoOfFin_symm_eq rfl _ exampleU_triple.2.1] using
    evalEdgeOut_example_mem x err (e := 1) (by decide)

private theorem evalEdgeOut_example_two {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A) (err : Fin 5 → Option A) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err 2 =
      match err 2 with | some a => a | none => x ⟨2, by decide⟩ := by
  simpa [orderIsoOfFin_symm_eq rfl _ exampleU_triple.2.2] using
    evalEdgeOut_example_mem x err (e := 2) (by decide)

private theorem evalEdgeOut_example_three {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A)
    {err : Fin 5 → Option A} (h3 : err 3 = none) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err 3 =
      match err 0 with | some a => a | none => x ⟨0, by decide⟩ := by
  rw [exampleNetwork.evalEdgeOut_none A exampleNetwork_isAcyclic exampleIdCode _ _ err h3,
    exampleNetwork.evalEdgeIn_intermediate A exampleNetwork_isAcyclic exampleIdCode _ _ err
      (by decide) (by decide) (by decide)]
  dsimp only [exampleIdCode]
  have hne : (exampleNetwork.graph.inEdges (exampleNetwork.graph.src 3)).Nonempty :=
    ⟨0, by decide⟩
  simp only [hne, ↓reduceDIte]
  have hin : ((exampleNetwork.graph.inEdges (exampleNetwork.graph.src 3)).orderIsoOfFin rfl
      ⟨0, Finset.card_pos.mpr hne⟩).1 = (0 : Fin 5) :=
    orderIsoOfFin_singleton (by decide) rfl _
  rw [hin, evalEdgeOut_example_zero]

private theorem evalEdgeOut_example_four {A : Type*} [Nonempty A]
    (x : Fin ({0, 1, 2} : Finset (Fin 5)).card → A)
    {err : Fin 5 → Option A} (h4 : err 4 = none) :
    exampleNetwork.evalEdgeOut A exampleNetwork_isAcyclic exampleIdCode {0, 1, 2}
      (ofFinInput {0, 1, 2} x) err 4 =
      match err 2 with | some a => a | none => x ⟨2, by decide⟩ := by
  rw [exampleNetwork.evalEdgeOut_none A exampleNetwork_isAcyclic exampleIdCode _ _ err h4,
    exampleNetwork.evalEdgeIn_intermediate A exampleNetwork_isAcyclic exampleIdCode _ _ err
      (by decide) (by decide) (by decide)]
  dsimp only [exampleIdCode]
  have hne : (exampleNetwork.graph.inEdges (exampleNetwork.graph.src 4)).Nonempty :=
    ⟨2, by decide⟩
  simp only [hne, ↓reduceDIte]
  have hin : ((exampleNetwork.graph.inEdges (exampleNetwork.graph.src 4)).orderIsoOfFin rfl
      ⟨0, Finset.card_pos.mpr hne⟩).1 = (2 : Fin 5) :=
    orderIsoOfFin_singleton (by decide) rfl _
  rw [hin, evalEdgeOut_example_two]

/-- Characterization of the transfer set `Ω[N, A, F, {e₁, e₂, e₃} → {e₂, e₄, e₅}](x)` for
Example II.5 (``): `y ∈ Ω(x) ↔ d_H((y₂, y₁, y₃), (x₁, x₂, x₃)) ≤ 1`. -/
theorem transferSet_exampleNetwork {A : Type*} [DecidableEq A] [Nonempty A] (x y : Fin 3 → A) :
    y ∈ orderedTransferSet exampleNetwork exampleAdversary A exampleNetwork_isAcyclic
      exampleIdCode {0, 1, 2} {1, 3, 4} x ↔
      hammingDist ![y 1, y 0, y 2] ![x 0, x 1, x 2] ≤ 1 := by
  let xU : Fin ({0, 1, 2} : Finset (Fin 5)).card → A := x
  let yU' : Fin ({1, 3, 4} : Finset (Fin 5)).card → A := y
  change yU' ∈ orderedTransferSet exampleNetwork exampleAdversary A exampleNetwork_isAcyclic
    exampleIdCode {0, 1, 2} {1, 3, 4} xU ↔ _
  rw [mem_orderedTransferSet_iff, AdversarialNetwork.mem_transferChannel_iff]
  let emb : Fin 3 ↪ Fin 5 :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  constructor
  · rintro ⟨err, hadm, hEq⟩
    rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
    rcases hadm with ⟨hsub, hcard⟩
    have h3 : err 3 = none := by
      by_contra hne
      have hmem : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
      revert hmem; decide
    have h4 : err 4 = none := by
      by_contra hne
      have hmem : (4 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
      revert hmem; decide
    have hy0 : y 0 = match err 1 with | some a => a | none => x 1 := by
      have h0 := congr_fun hEq ⟨1, by decide⟩
      have h0' : ofFinInput {1, 3, 4} yU' ⟨1, by decide⟩ = y 0 := by
        rw [ofFinInput_apply]
        exact congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.1)
      rw [h0', evalEdgeOut_example_one] at h0; exact h0
    have hy1 : y 1 = match err 0 with | some a => a | none => x 0 := by
      have h1 := congr_fun hEq ⟨3, by decide⟩
      have h1' : ofFinInput {1, 3, 4} yU' ⟨3, by decide⟩ = y 1 := by
        rw [ofFinInput_apply]
        exact congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.2.1)
      rw [h1', evalEdgeOut_example_three xU h3] at h1; exact h1
    have hy2 : y 2 = match err 2 with | some a => a | none => x 2 := by
      have h2 := congr_fun hEq ⟨4, by decide⟩
      have h2' : ofFinInput {1, 3, 4} yU' ⟨4, by decide⟩ = y 2 := by
        rw [ofFinInput_apply]
        exact congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.2.2)
      rw [h2', evalEdgeOut_example_four xU h4] at h2; exact h2
    have hfilter_sub :
        (Finset.univ.filter (fun i : Fin 3 ↦
          (![y 1, y 0, y 2] : Fin 3 → A) i ≠ (![x 0, x 1, x 2] : Fin 3 → A) i)).map emb ⊆
          Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome) := by
      intro e he; rcases Finset.mem_map.mp he with ⟨i, hi, rfl⟩
      have hne := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases i
      · change y 1 ≠ x 0 at hne; rw [hy1] at hne
        change (err 0).isSome = true; cases h : err 0 <;> simp_all
      · change y 0 ≠ x 1 at hne; rw [hy0] at hne
        change (err 1).isSome = true; cases h : err 1 <;> simp_all
      · change y 2 ≠ x 2 at hne; rw [hy2] at hne
        change (err 2).isSome = true; cases h : err 2 <;> simp_all
    calc hammingDist ![y 1, y 0, y 2] ![x 0, x 1, x 2]
      _ = ((Finset.univ.filter (fun i : Fin 3 ↦
            (![y 1, y 0, y 2] : Fin 3 → A) i ≠
            (![x 0, x 1, x 2] : Fin 3 → A) i)).map emb).card := by rw [Finset.card_map]; rfl
      _ ≤ (Finset.univ.filter (fun e : Fin 5 ↦ (err e).isSome)).card :=
          Finset.card_le_card hfilter_sub
      _ ≤ 1 := hcard
  · intro hdist
    let diffSet : Finset (Fin 3) :=
      Finset.univ.filter (fun i : Fin 3 ↦
        (![y 1, y 0, y 2] : Fin 3 → A) i ≠ (![x 0, x 1, x 2] : Fin 3 → A) i)
    let err : Fin 5 → Option A := fun e ↦
      match e.1 with
      | 0 => if y 1 = x 0 then none else some (y 1)
      | 1 => if y 0 = x 1 then none else some (y 0)
      | 2 => if y 2 = x 2 then none else some (y 2)
      | _ => none
    refine ⟨err, ?_, ?_⟩
    · rw [RestrictedAdversary.isAdmissible_iff_filter]
      have hsub_supp : (Finset.univ.filter fun e : Fin 5 ↦ (err e).isSome) ⊆
          diffSet.map emb := by
        intro e he
        have hs : (err e).isSome := (Finset.mem_filter.mp he).2
        fin_cases e
        · by_cases h : y 1 = x 0 <;> [simp [err, h] at hs; exact Finset.mem_map.mpr
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, rfl⟩]
        · by_cases h : y 0 = x 1 <;> [simp [err, h] at hs; exact Finset.mem_map.mpr
            ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, rfl⟩]
        · by_cases h : y 2 = x 2 <;> [simp [err, h] at hs; exact Finset.mem_map.mpr
            ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩, rfl⟩]
        · simp [err] at hs
        · simp [err] at hs
      refine ⟨?_, ?_⟩
      · intro e he; fin_cases e <;> simp [err, exampleAdversary] at he ⊢
      · exact (Finset.card_le_card hsub_supp).trans (by rw [Finset.card_map]; exact hdist)
    · have h3 : err 3 = none := rfl
      have h4 : err 4 = none := rfl
      ext ⟨e, he⟩
      have hecase : e = 1 ∨ e = 3 ∨ e = 4 := by revert e he; decide
      rcases hecase with rfl | rfl | rfl
      · have he1 : ofFinInput {1, 3, 4} yU' ⟨1, he⟩ = y 0 :=
          (ofFinInput_apply _ _ _).trans
            (congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.1))
        rw [evalEdgeOut_example_one, he1]
        change _ = match err 1 with | some a => a | none => x 1
        by_cases h : y 0 = x 1 <;> simp [err, h]
      · have he3 : ofFinInput {1, 3, 4} yU' ⟨3, he⟩ = y 1 :=
          (ofFinInput_apply _ _ _).trans
            (congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.2.1))
        rw [evalEdgeOut_example_three xU h3, he3]
        change _ = match err 0 with | some a => a | none => x 0
        by_cases h : y 1 = x 0 <;> simp [err, h]
      · have he4 : ofFinInput {1, 3, 4} yU' ⟨4, he⟩ = y 2 :=
          (ofFinInput_apply _ _ _).trans
            (congr_arg yU' (orderIsoOfFin_symm_eq rfl _ exampleU'_triple.2.2))
        rw [evalEdgeOut_example_four xU h4, he4]
        change _ = match err 2 with | some a => a | none => x 2
        by_cases h : y 2 = x 2 <;> simp [err, h]

end Papers.arxiv_2107_02144
