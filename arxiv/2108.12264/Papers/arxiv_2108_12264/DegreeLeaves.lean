module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Leaf-Neighbor Condition for High-Degree Vertices

Formalization of the second half of Section 3.3 (`` and the following
leaf-attachment and non-necessity remark) of Rebekah Herrman and Stephen G. Z. Smith, *On the
length of L-Grundy sequences* (`arXiv:2108.12264v1`, `main.tex`).

## Main declarations

- **Counterexample to the literal disconnected statement of ``**:
  `Papers.arxiv_2108_12264.not_lGrundyDominationNumber_eq_card_c3_sum_star`,
  `Papers.arxiv_2108_12264.not_forall_lGrundyDominationNumber_eq_card`.
- **Repaired Theorem ``**:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two`,
  `Papers.arxiv_2108_12264.isAcyclic_induce_deg_le_two_of_reachable_ne_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf`.
- **Leaf-attachment construction and non-necessity example (`main.tex:364`)**:
  `Papers.arxiv_2108_12264.attachLeavesDegThree`,
  `Papers.arxiv_2108_12264.attachLeavesDegThree_connected`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesDegThree_of_isAcyclic_deg_le_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesDegThree_of_reachable_ne_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesDegThree_of_connected`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesDegThree_cycleGraph_three`,
  `Papers.arxiv_2108_12264.degree_pathGraph_le_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_pathGraph_four_no_deg_three`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`, Section 3.3):
- `` (`not_lGrundyDominationNumber_eq_card_c3_sum_star`,
  `lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two`,
  `lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two`,
  `lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf`);
- Leaf-attachment and path-forest remark (`attachLeavesDegThree`,
  `lGrundyDominationNumber_attachLeavesDegThree_*`, `degree_pathGraph_le_two`,
  `lGrundyDominationNumber_pathGraph_four_no_deg_three`).

## Formalization Notes

Theorem `` (`main.tex:352-354`) omits a hypothesis ruling out `2`-regular cycle
connected components (such as connectedness). Without that hypothesis, the disconnected graph
$C_3 \sqcup K_{1,3}$ has a degree-`3` vertex and every vertex of degree at least `3` has a
degree-`1` neighbor, yet $\gamma_{\mathrm{gr}}^L(C_3 \sqcup K_{1,3}) = 2 + 4 = 6 < 7$
(`not_lGrundyDominationNumber_eq_card_c3_sum_star`). The sharp structural hypothesis is that the
induced subgraph on vertices of degree at most `2` is acyclic
(`lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two`), which holds whenever every connected
component contains a vertex of degree distinct from `2` (in particular for connected graphs with a
vertex of degree at least `3`, `lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf`).
Likewise, the remark at `main.tex:364` that attaching leaves to vertices of degree at least `3`
produces a full-order graph holds precisely when the base graph has no `2`-regular cycle
connected components; on `cycleGraph 3` no leaves are attached and the L-Grundy number remains `2`
(`lGrundyDominationNumber_attachLeavesDegThree_cycleGraph_three`).
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Disconnected Counterexample to Literal Theorem `` -/

section Counterexample

private lemma degree_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) [Fintype ((G ⊕g H).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective, SimpleGraph.ncard_neighborSet]

private lemma degree_sum_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (w : W) [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective, SimpleGraph.ncard_neighborSet]

/-- Counterexample to the literal statement of Theorem `` when disconnected
graphs are allowed: the disjoint union $C_3 \sqcup K_{1,3}$ has a vertex of degree `3`, every
vertex of degree at least `3` has a degree-`1` neighbor, yet its L-Grundy domination number is
`6 ≠ 7`. -/
theorem not_lGrundyDominationNumber_eq_card_c3_sum_star :
    let G : SimpleGraph (Fin 3 ⊕ Fin 4) := (cycleGraph 3) ⊕g (starGraph (0 : Fin 4))
    (∃ v, 3 ≤ G.degree v) ∧
      (∀ v, 3 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1) ∧
      G.lGrundyDominationNumber = 6 ∧
      G.lGrundyDominationNumber ≠ Fintype.card (Fin 3 ⊕ Fin 4) := by
  dsimp only
  have hdeg0 : ((cycleGraph 3) ⊕g (starGraph (0 : Fin 4))).degree (.inr 0) = 3 := by
    rw [degree_sum_inr, degree_starGraph_center, Fintype.card_fin]
  have hdeg_inl : ∀ a : Fin 3,
      ((cycleGraph 3) ⊕g (starGraph (0 : Fin 4))).degree (.inl a) = 2 := fun a ↦ by
    rw [degree_sum_inl, cycleGraph_degree_three_le]
  have hdeg_inr_ne : ∀ b : Fin 4, b ≠ 0 →
      ((cycleGraph 3) ⊕g (starGraph (0 : Fin 4))).degree (.inr b) = 1 := fun b hb ↦ by
    rw [degree_sum_inr, degree_starGraph_of_ne_center hb]
  have hgamma : ((cycleGraph 3) ⊕g (starGraph (0 : Fin 4))).lGrundyDominationNumber = 6 := by
    rw [lGrundyDominationNumber_sum, cycleGraph_three_eq_top, lGrundyDominationNumber_top,
      lGrundyDominationNumber_starGraph, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨⟨.inr 0, by omega⟩, fun v hv ↦ ?_, hgamma, ?_⟩
  · rcases v with a | b
    · have := hdeg_inl a
      omega
    · have hb0 : b = 0 := by
        by_contra hne
        have := hdeg_inr_ne b hne
        omega
      subst hb0
      refine ⟨.inr 1, sum_adj_inr.mpr (starGraph_center_adj (by decide)),
        hdeg_inr_ne 1 (by decide)⟩
  · rw [hgamma, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega

/-- Negation of the literal disconnected universal statement of Theorem ``. -/
theorem not_forall_lGrundyDominationNumber_eq_card :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ v, 3 ≤ G.degree v) →
      (∀ v, 3 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1) →
      G.lGrundyDominationNumber = Fintype.card V := by
  intro hall
  let G : SimpleGraph (Fin 3 ⊕ Fin 4) := (cycleGraph 3) ⊕g (starGraph (0 : Fin 4))
  obtain ⟨⟨v₀, hv₀⟩, hleaf, _, hne⟩ := not_lGrundyDominationNumber_eq_card_c3_sum_star
  refine hne (@hall (Fin 3 ⊕ Fin 4) inferInstance G (Classical.decRel G.Adj) ?_ ?_)
  · exact ⟨v₀, by simpa only [← SimpleGraph.ncard_neighborSet] using hv₀⟩
  · intro v hv
    have hv' : 3 ≤ G.degree v := by simpa only [← SimpleGraph.ncard_neighborSet] using hv
    obtain ⟨u, hadj, hu1⟩ := hleaf v hv'
    exact ⟨u, hadj, by simpa only [← SimpleGraph.ncard_neighborSet] using hu1⟩

end Counterexample

/-! ### 2. Sharp Repaired Theorem `` -/

section RepairedTheorem

/-- **Sharp structural repair of Theorem ``**: if `G` is a finite simple graph
whose induced subgraph on vertices of degree at most `2` is acyclic, and every vertex of degree at
least `3` has a neighbor of degree `1`, then $\gamma_{\mathrm{gr}}^L(G) = |V(G)|$. -/
theorem lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : (G.induce {v : V | G.degree v ≤ 2}).IsAcyclic)
    (hleaf : ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1) :
    G.lGrundyDominationNumber = Fintype.card V := by
  classical
  let U : Set V := {v : V | G.degree v ≤ 2}
  have hU_gamma : (G.induce U).lGrundyDominationNumber = Nat.card U :=
    hacyc.lGrundyDominationNumber_eq_natCard
  obtain ⟨S₀, hS₀, hS₀len⟩ := (G.induce U).exists_isLGrundySeq_length_eq
  let S₁ : List V := S₀.map Subtype.val
  have hS₁ : G.IsLGrundySeq S₁ := hS₀.map_coe_of_induce
  have hS₁_mem : ∀ x ∈ S₁, G.degree x ≤ 2 := by
    intro x hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hx
    exact hy
  have hAppend : ∀ T : List V, T.Nodup → (∀ v ∈ T, 3 ≤ G.degree v) →
      G.IsLGrundySeq (S₁ ++ T) := by
    intro T
    induction T using List.reverseRecOn with
    | nil =>
      intro _ _
      simpa using hS₁
    | append_singleton T₀ v ih =>
      intro hNod hDeg
      have hNod_split := List.nodup_append.mp hNod
      have hv_not_T₀ : v ∉ T₀ := fun hv ↦
        hNod_split.2.2 v hv v (List.mem_singleton_self v) rfl
      have hv_deg : 3 ≤ G.degree v := hDeg v (by simp)
      have hT₀_deg : ∀ w ∈ T₀, 3 ≤ G.degree w := fun w hw ↦ hDeg w (by simp [hw])
      rw [← List.append_assoc, isLGrundySeq_concat_iff]
      refine ⟨ih hNod_split.1 hT₀_deg, fun hvmem ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hvmem with hv₁ | hv₂
        · exact absurd (hS₁_mem v hv₁) (by omega)
        · exact hv_not_T₀ hv₂
      · obtain ⟨u, huv, hu1⟩ := hleaf v hv_deg
        refine ⟨u, Or.inr huv, fun hm ↦ ?_⟩
        rw [mem_setNeighborSet] at hm
        obtain ⟨w, hwmem, hwu⟩ := hm
        have hcard1 : (G.neighborFinset u).card ≤ 1 := by
          rw [card_neighborFinset_eq_degree, hu1]
        have hwv : w = v := Finset.card_le_one.mp hcard1
          w ((G.mem_neighborFinset u w).mpr hwu.symm)
          v ((G.mem_neighborFinset u v).mpr huv.symm)
        subst hwv
        rcases List.mem_append.mp hwmem with hw₁ | hw₂
        · exact absurd (hS₁_mem w hw₁) (by omega)
        · exact hv_not_T₀ hw₂
  let F₃ : Finset V := Finset.univ.filter fun v : V ↦ 3 ≤ G.degree v
  let S₂ : List V := F₃.toList
  have hS : G.IsLGrundySeq (S₁ ++ S₂) :=
    hAppend S₂ (Finset.nodup_toList F₃)
      fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
  have hU_card : Nat.card U = (Finset.univ.filter fun v : V ↦ G.degree v ≤ 2).card := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun v : V ↦ G.degree v ≤ 2)
        fun x ↦ by simp [U]]
  have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ G.degree v ≤ 2) F₃ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : (Finset.univ.filter fun v : V ↦ G.degree v ≤ 2) ∪ F₃ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, F₃, iff_true]
    omega
  have hF_sum :
      (Finset.univ.filter fun v : V ↦ G.degree v ≤ 2).card + F₃.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hlen : (S₁ ++ S₂).length = Fintype.card V := by
    rw [List.length_append, List.length_map, hS₀len, hU_gamma, hU_card, Finset.length_toList,
      hF_sum]
  exact le_antisymm G.lGrundyDominationNumber_le_card
    (hlen ▸ hS.length_le_lGrundyDominationNumber)

/-- In a finite graph, if every vertex is reachable from some vertex of degree distinct from `2`
(equivalently, no connected component is `2`-regular), then the induced subgraph on vertices of
degree at most `2` is acyclic. -/
theorem isAcyclic_induce_deg_le_two_of_reachable_ne_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcomp : ∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≠ 2) :
    (G.induce {v : V | G.degree v ≤ 2}).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro x c hc
  let U : Set V := {v : V | G.degree v ≤ 2}
  let S : Set V := {v : V | ∃ z : U, z ∈ c.support ∧ z.1 = v}
  have hS_step : ∀ v ∈ S, G.degree v = 2 ∧ ∀ w : V, G.Adj v w → w ∈ S := by
    rintro v ⟨z, hz, rfl⟩
    let c' := c.rotate z hz
    have hc' : c'.IsCycle := hc.rotate hz
    let a : U := c'.snd
    let b : U := c'.penultimate
    have hab : a ≠ b := hc'.snd_ne_penultimate
    have hadj_a : G.Adj z.1 a.1 := c'.adj_snd hc'.not_nil
    have hadj_b : G.Adj z.1 b.1 := (c'.adj_penultimate hc'.not_nil).symm
    have ha_supp : a ∈ c.support :=
      (c.mem_support_rotate_iff z hz).mp (c'.getVert_mem_support 1)
    have hb_supp : b ∈ c.support :=
      (c.mem_support_rotate_iff z hz).mp (c'.getVert_mem_support (c'.length - 1))
    have hsub : ({a.1, b.1} : Finset V) ⊆ G.neighborFinset z.1 := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hadj_a
      · exact hadj_b
    have hne_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hcard_le : (G.neighborFinset z.1).card ≤ ({a.1, b.1} : Finset V).card := by
      rw [card_neighborFinset_eq_degree, Finset.card_pair hne_val]
      exact z.2
    have heq : ({a.1, b.1} : Finset V) = G.neighborFinset z.1 :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [← card_neighborFinset_eq_degree, ← heq, Finset.card_pair hne_val]
    · have hwmem : w ∈ ({a.1, b.1} : Finset V) := by
        rw [heq, mem_neighborFinset]
        exact hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · exact ⟨a, ha_supp, rfl⟩
      · exact ⟨b, hb_supp, rfl⟩
  have hwalk : ∀ {u v : V}, G.Walk u v → u ∈ S → v ∈ S := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih ((hS_step _ hu).2 _ hadj)
  obtain ⟨w, ⟨p⟩, hw_ne⟩ := hcomp x.1
  have hwS : w ∈ S := hwalk p ⟨x, c.start_mem_support, rfl⟩
  exact hw_ne (hS_step w hwS).1

/-- **Componentwise form of Theorem ``**: if every connected component of a
finite simple graph `G` contains a vertex of degree distinct from `2` and every vertex of degree at
least `3` has a degree-`1` neighbor, then $\gamma_{\mathrm{gr}}^L(G) = |V(G)|$. -/
theorem lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcomp : ∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≠ 2)
    (hleaf : ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1) :
    G.lGrundyDominationNumber = Fintype.card V :=
  lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two G
    (isAcyclic_induce_deg_le_two_of_reachable_ne_two G hcomp) hleaf

/-- **Connected repair of Theorem ``**: if `G` is a finite connected simple
graph with at least one vertex of degree at least `3`, and every vertex of degree at least `3` has
a neighbor of degree `1`, then $\gamma_{\mathrm{gr}}^L(G) = |V(G)|$. -/
theorem lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∃ v : V, 3 ≤ G.degree v)
    (hleaf : ∀ v : V, 3 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1) :
    G.lGrundyDominationNumber = Fintype.card V :=
  lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two G
    (fun v ↦ let ⟨v₀, hv₀⟩ := hdeg; ⟨v₀, hconn v v₀, by omega⟩) hleaf

end RepairedTheorem

/-! ### 3. Leaf Attachment on High-Degree Vertices and Non-Necessity Example -/

section LeafAttachmentAndNonNecessity

/-- Graph obtained from `G` by attaching a fresh degree-`1` leaf to every vertex of degree at
least `3`. -/
@[expose] def attachLeavesDegThree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph (V ⊕ {v : V // 3 ≤ G.degree v}) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr w => u = w.1
    | .inr w, .inl v => v = w.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.ne_of_adj h rfl
    · exact h⟩

lemma attachLeavesDegThree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V ⊕ {v : V // 3 ≤ G.degree v}) :
    (attachLeavesDegThree G).Adj x y = match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr w => u = w.1
      | .inr w, .inl v => v = w.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma attachLeavesDegThree_adj_inl_inl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (attachLeavesDegThree G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] lemma attachLeavesDegThree_adj_inl_inr {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (w : {v : V // 3 ≤ G.degree v}) :
    (attachLeavesDegThree G).Adj (.inl u) (.inr w) ↔ u = w.1 := Iff.rfl

@[simp, grind =] lemma attachLeavesDegThree_adj_inr_inl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : {v : V // 3 ≤ G.degree v}) (v : V) :
    (attachLeavesDegThree G).Adj (.inr w) (.inl v) ↔ v = w.1 := Iff.rfl

@[simp, grind =] lemma attachLeavesDegThree_adj_inr_inr {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w₁ w₂ : {v : V // 3 ≤ G.degree v}) :
    (attachLeavesDegThree G).Adj (.inr w₁) (.inr w₂) ↔ False := Iff.rfl

instance instDecidableRelAttachLeavesDegThreeAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (attachLeavesDegThree G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr w => inferInstanceAs (Decidable (u = w.1))
  | .inr w, .inl v => inferInstanceAs (Decidable (v = w.1))
  | .inr _, .inr _ => Decidable.isFalse id

private lemma degree_attachLeavesDegThree_inr {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : {v : V // 3 ≤ G.degree v})
    [Fintype ((attachLeavesDegThree G).neighborSet (.inr w))] :
    (attachLeavesDegThree G).degree (.inr w) = 1 := by
  classical
  have hset : (attachLeavesDegThree G).neighborSet (.inr w) = {.inl w.1} := by
    ext (v | w')
    · simp [attachLeavesDegThree_adj_inr_inl]
    · simp [attachLeavesDegThree_adj_inr_inr]
  rw [← SimpleGraph.ncard_neighborSet, hset, Set.ncard_singleton]

private lemma degree_attachLeavesDegThree_inl_of_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (hu : 3 ≤ G.degree u)
    [Fintype ((attachLeavesDegThree G).neighborSet (.inl u))] :
    (attachLeavesDegThree G).degree (.inl u) = G.degree u + 1 := by
  classical
  have hset : (attachLeavesDegThree G).neighborSet (.inl u) =
      insert (.inr ⟨u, hu⟩) (Sum.inl '' G.neighborSet u) := by
    ext (v | w)
    · simp [attachLeavesDegThree_adj_inl_inl]
    · simp [attachLeavesDegThree_adj_inl_inr, Subtype.ext_iff, eq_comm]
  rw [← SimpleGraph.ncard_neighborSet, hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, SimpleGraph.ncard_neighborSet]

private lemma degree_attachLeavesDegThree_inl_of_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (hu : G.degree u ≤ 2)
    [Fintype ((attachLeavesDegThree G).neighborSet (.inl u))] :
    (attachLeavesDegThree G).degree (.inl u) = G.degree u := by
  classical
  have hset : (attachLeavesDegThree G).neighborSet (.inl u) = Sum.inl '' G.neighborSet u := by
    ext (v | w)
    · simp [attachLeavesDegThree_adj_inl_inl]
    · simp only [mem_neighborSet, attachLeavesDegThree_adj_inl_inr, Set.mem_image,
        reduceCtorEq, and_false, exists_false, iff_false]
      rintro rfl
      have := w.2
      omega
  rw [← SimpleGraph.ncard_neighborSet, hset, Set.ncard_image_of_injective _ Sum.inl_injective,
    SimpleGraph.ncard_neighborSet]

/-- If `G` is connected, then `attachLeavesDegThree G` is also connected. -/
theorem attachLeavesDegThree_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (attachLeavesDegThree G).Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨.inl v₀, fun x ↦ ?_⟩
  rcases x with u | w
  · obtain ⟨p⟩ := hconn v₀ u
    exact ⟨p.map ⟨Sum.inl, fun h ↦ (attachLeavesDegThree_adj_inl_inl G _ _).mpr h⟩⟩
  · obtain ⟨p⟩ := hconn v₀ w.1
    have h1 : (attachLeavesDegThree G).Reachable (.inl v₀) (.inl w.1) :=
      ⟨p.map ⟨Sum.inl, fun h ↦ (attachLeavesDegThree_adj_inl_inl G _ _).mpr h⟩⟩
    exact h1.trans (Adj.reachable ((attachLeavesDegThree_adj_inl_inr G w.1 w).mpr rfl))

/-- Attaching a degree-`1` leaf to every vertex of degree at least `3` produces a full-order graph
whenever the induced subgraph on vertices of degree at most `2` in `G` is acyclic. -/
theorem lGrundyDominationNumber_attachLeavesDegThree_of_isAcyclic_deg_le_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : (G.induce {v : V | G.degree v ≤ 2}).IsAcyclic) :
    (attachLeavesDegThree G).lGrundyDominationNumber =
      Fintype.card (V ⊕ {v : V // 3 ≤ G.degree v}) := by
  classical
  have hleaf' : ∀ x, 3 ≤ (attachLeavesDegThree G).degree x →
      ∃ y, (attachLeavesDegThree G).Adj x y ∧ (attachLeavesDegThree G).degree y = 1 := by
    intro x hx
    rcases x with u | w
    · have hu : 3 ≤ G.degree u := by
        by_contra hlt
        have hle2 : G.degree u ≤ 2 := by omega
        have := degree_attachLeavesDegThree_inl_of_le_two G hle2
        omega
      refine ⟨.inr ⟨u, hu⟩, (attachLeavesDegThree_adj_inl_inr G u ⟨u, hu⟩).mpr rfl,
        degree_attachLeavesDegThree_inr G ⟨u, hu⟩⟩
    · have := degree_attachLeavesDegThree_inr G w
      omega
  have hacyc' : ((attachLeavesDegThree G).induce
      {x | (attachLeavesDegThree G).degree x ≤ 2}).IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]
    intro x c hc
    let U' : Set (V ⊕ {v : V // 3 ≤ G.degree v}) := {y | (attachLeavesDegThree G).degree y ≤ 2}
    let U : Set V := {v : V | G.degree v ≤ 2}
    have hmem_inl : ∀ {y : U'}, (∃ z : U', ((attachLeavesDegThree G).induce U').Adj y z) →
        ∃ u : V, ∃ hu : G.degree u ≤ 2, y.1 = .inl u := by
      rintro ⟨y, hy⟩ ⟨⟨z, hz⟩, hyz⟩
      have hy_deg : (attachLeavesDegThree G).degree y ≤ 2 := hy
      have hz_deg : (attachLeavesDegThree G).degree z ≤ 2 := hz
      rcases y with u | w
      · have hu : G.degree u ≤ 2 := by
          by_contra hlt
          have := degree_attachLeavesDegThree_inl_of_three_le G (u := u) (by omega)
          omega
        exact ⟨u, hu, rfl⟩
      · exfalso
        rcases z with v | w'
        · have hv : v = w.1 := (attachLeavesDegThree_adj_inr_inl G w v).mp hyz
          subst hv
          have := degree_attachLeavesDegThree_inl_of_three_le G w.2
          omega
        · exact (attachLeavesDegThree_adj_inr_inr G w w').mp hyz
    have hx_adj : ∃ z : U', ((attachLeavesDegThree G).induce U').Adj x z :=
      ⟨c.snd, c.adj_snd hc.not_nil⟩
    obtain ⟨u₀, hu₀, _⟩ := hmem_inl hx_adj
    let d₀ : U := ⟨u₀, hu₀⟩
    let φ : U' → U := fun y ↦ match y.1 with
      | .inl u => if hu : G.degree u ≤ 2 then ⟨u, hu⟩ else d₀
      | .inr _ => d₀
    let f : (attachLeavesDegThree G).induce U' →g G.induce U :=
      { toFun := φ
        map_rel' := by
          intro y z hyz
          obtain ⟨u, hu, hy_eq⟩ := hmem_inl ⟨z, hyz⟩
          obtain ⟨v, hv, hz_eq⟩ := hmem_inl ⟨y, hyz.symm⟩
          have hadj : G.Adj u v := by
            change (attachLeavesDegThree G).Adj y.1 z.1 at hyz
            rw [hy_eq, hz_eq] at hyz
            exact (attachLeavesDegThree_adj_inl_inl G u v).mp hyz
          have hφy : φ y = ⟨u, hu⟩ := by simp [φ, hy_eq, hu]
          have hφz : φ z = ⟨v, hv⟩ := by simp [φ, hz_eq, hv]
          rw [hφy, hφz]
          exact hadj }
    have hinj : Set.InjOn φ {y : U' | y ∈ c.support} := by
      intro y hy z hz hφ
      have hy_adj : ∃ y', ((attachLeavesDegThree G).induce U').Adj y y' := by
        let cy := c.rotate y hy
        exact ⟨cy.snd, cy.adj_snd (hc.rotate hy).not_nil⟩
      have hz_adj : ∃ z', ((attachLeavesDegThree G).induce U').Adj z z' := by
        let cz := c.rotate z hz
        exact ⟨cz.snd, cz.adj_snd (hc.rotate hz).not_nil⟩
      obtain ⟨u, hu, hy_eq⟩ := hmem_inl hy_adj
      obtain ⟨v, hv, hz_eq⟩ := hmem_inl hz_adj
      have hφy : φ y = ⟨u, hu⟩ := by simp [φ, hy_eq, hu]
      have hφz : φ z = ⟨v, hv⟩ := by simp [φ, hz_eq, hv]
      rw [hφy, hφz, Subtype.mk.injEq] at hφ
      exact Subtype.ext (hy_eq.trans (hφ ▸ hz_eq.symm))
    have hmap_cyc : (c.map f).IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      have hnot_nil : ¬ (c.map f).Nil := by
        rw [Walk.not_nil_iff_lt_length, Walk.length_map]
        have := hc.three_le_length
        omega
      refine ⟨?_, by simpa using hc.three_le_length⟩
      rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnot_nil, Walk.support_map,
        ← List.map_tail]
      exact hc.support_nodup.map_on fun a ha b hb hab ↦
        hinj (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) hab
    exact hacyc (c.map f) hmap_cyc
  exact lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two
    (attachLeavesDegThree G) hacyc' hleaf'

/-- If no connected component of `G` is `2`-regular, attaching a leaf to every vertex of degree
at least `3` yields a graph with full L-Grundy domination number. -/
theorem lGrundyDominationNumber_attachLeavesDegThree_of_reachable_ne_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcomp : ∀ v : V, ∃ w : V, G.Reachable v w ∧ G.degree w ≠ 2) :
    (attachLeavesDegThree G).lGrundyDominationNumber =
      Fintype.card (V ⊕ {v : V // 3 ≤ G.degree v}) :=
  lGrundyDominationNumber_attachLeavesDegThree_of_isAcyclic_deg_le_two G
    (isAcyclic_induce_deg_le_two_of_reachable_ne_two G hcomp)

/-- For any connected finite graph with at least one vertex of degree distinct from `2` (in
particular, any connected graph with a vertex of degree at least `3`), attaching a leaf to every
vertex of degree at least `3` produces a connected graph with full L-Grundy domination number. -/
theorem lGrundyDominationNumber_attachLeavesDegThree_of_connected
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnot2 : ∃ v : V, G.degree v ≠ 2) :
    (attachLeavesDegThree G).lGrundyDominationNumber =
      Fintype.card (V ⊕ {v : V // 3 ≤ G.degree v}) :=
  lGrundyDominationNumber_attachLeavesDegThree_of_reachable_ne_two G fun v ↦
    let ⟨v₀, hv₀⟩ := hnot2
    ⟨v₀, hconn v v₀, hv₀⟩

/-- On the `2`-regular `3`-cycle `cycleGraph 3`, attaching leaves to vertices of degree at least
`3` adds no vertices and preserves $\gamma_{\mathrm{gr}}^L = 2 < 3$. -/
theorem lGrundyDominationNumber_attachLeavesDegThree_cycleGraph_three :
    (attachLeavesDegThree (cycleGraph 3)).lGrundyDominationNumber = 2 ∧
      (attachLeavesDegThree (cycleGraph 3)).lGrundyDominationNumber ≠
        Fintype.card (Fin 3 ⊕ {v : Fin 3 // 3 ≤ (cycleGraph 3).degree v}) := by
  have hempty : IsEmpty {v : Fin 3 // 3 ≤ (cycleGraph 3).degree v} :=
    ⟨fun ⟨v, hv⟩ ↦ by
      have h2 : (cycleGraph 3).degree v = 2 := by
        simpa [← SimpleGraph.ncard_neighborSet] using
          (cycleGraph_degree_three_le (n := 0) (v := v))
      omega⟩
  let e : Fin 3 ⊕ {v : Fin 3 // 3 ≤ (cycleGraph 3).degree v} ≃ Fin 3 :=
    Equiv.sumEmpty (Fin 3) {v : Fin 3 // 3 ≤ (cycleGraph 3).degree v}
  let iso : attachLeavesDegThree (cycleGraph 3) ≃g cycleGraph 3 :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (a | x) (b | y)
        · simp [e]
        · exact False.elim (hempty.false y)
        · exact False.elim (hempty.false x)
        · exact False.elim (hempty.false x) }
  have hgamma : (attachLeavesDegThree (cycleGraph 3)).lGrundyDominationNumber = 2 := by
    rw [iso.lGrundyDominationNumber_eq, cycleGraph_three_eq_top, lGrundyDominationNumber_top]
  refine ⟨hgamma, ?_⟩
  rw [hgamma, Fintype.card_sum, Fintype.card_fin, Fintype.card_of_isEmpty]
  omega

/-- Every vertex of any path graph `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  let a : Fin n := ⟨v.1 - 1, by omega⟩
  let b : Fin n := ⟨min (v.1 + 1) (n - 1), by omega⟩
  let S : Finset (Fin n) := {a, b}
  have hsub : (pathGraph n).neighborFinset v ⊆ S := by
    intro w hw
    rw [mem_neighborFinset, pathGraph_adj] at hw
    rw [Finset.mem_insert, Finset.mem_singleton]
    have hv_lt : v.1 < n := v.2
    have hw_lt : w.1 < n := w.2
    rcases hw with h1 | h1
    · right
      ext
      dsimp [b]
      omega
    · left
      ext
      dsimp [a]
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Non-necessity witness for Theorem `` (`main.tex:364`): `pathGraph 4` has
full L-Grundy domination number `4 = |V(P_4)|` while having no vertex of degree at least `3`. -/
theorem lGrundyDominationNumber_pathGraph_four_no_deg_three :
    (pathGraph 4).lGrundyDominationNumber = Fintype.card (Fin 4) ∧
      (pathGraph 4).lGrundyDominationNumber = 4 ∧
      ¬ ∃ v : Fin 4, 3 ≤ (pathGraph 4).degree v := by
  refine ⟨by simp, lGrundyDominationNumber_pathGraph 4, ?_⟩
  rintro ⟨v, hv⟩
  have := degree_pathGraph_le_two v
  omega

end LeafAttachmentAndNonNecessity

end Papers.arxiv_2108_12264
