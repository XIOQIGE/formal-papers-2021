module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.QuotientTransport

/-!
# Cycle-Edge-Disjoint Maximum Matchings and Bridge-Joined Quotients (`le:3.8`)

This module develops bridge-joined (`joinByEdge`) cycle and cycle-quotient decomposition and
proves Lemma 3.8 from Section 3 of Lu and Wu (*Inertia indices of a complex
unit gain graph in terms of matching number*, `arXiv:2108.01443v1`), all inside
`Papers.arxiv_2108_01443`.

## Main declarations

1. **Bridge-joined (`joinByEdge`) cycle and quotient decomposition**:
   `simpleCycleJoinByEdgeEquiv`, `mem_cycleVertSet_joinByEdge_inl_iff`,
   `mem_cycleVertSet_joinByEdge_inr_iff`, `pairwiseDisjointCycles_joinByEdge_iff`,
   `forall_cycleType_joinByEdgeGain_iff`, `cycleQuotient_joinByEdge_cycleGraph_iso`,
   `disjoint_cycleIncidentEdgeSet_joinByEdge_of_matching`.
2. **Cycle-edge-disjoint maximum matching (`le:3.8`)**:
   `maxMatchingSize_eq_add_sum_cycles_of_disjoint_cycleIncidentEdgeSet`, `lemma_3_8`
   (generalized to arbitrary finite `p`-lower optimal graphs without requiring connectedness).

## Source correspondence

Corresponds to Lemma 3.8 (`\label{le:3.8}`, `main.tex:358-376`) and the bridge-joined quotient
isomorphism needed in Case 2 of Theorems 3.9–3.10 (`main.tex:446-459`, `517-527`) of
`main.tex`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Bridge-Joined (`joinByEdge`) Cycle and Quotient Decomposition -/

section JoinByEdgeCycleStructure

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma walk_side_eq_of_bridge_not_mem {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} {x y : V₁ ⊕ V₂}
    (w : (joinByEdge G₁ G₂ u v).Walk x y)
    (hnot : s(Sum.inl u, Sum.inr v) ∉ w.edges) :
    (∃ a, x = .inl a) ↔ (∃ b, y = .inl b) := by
  induction w with
  | nil => exact Iff.rfl
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hside : (∃ a', a = .inl a') ↔ (∃ b', b = .inl b') := by
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
      · exact iff_of_true ⟨a₁, rfl⟩ ⟨b₁, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (joinByEdge_adj_inl_inr G₁ G₂ u v a₁ b₂).mp hab
        exact absurd rfl hnot.1
      · obtain ⟨rfl, rfl⟩ := (joinByEdge_adj_inr_inl G₁ G₂ u v a₂ b₁).mp hab
        exact absurd Sym2.eq_swap hnot.1
      · exact iff_of_false (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    exact hside.trans (ih hnot.2)

private lemma isCycle_joinByEdge_support_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} {a : V₁}
    {c : (joinByEdge G₁ G₂ u v).Walk (.inl a) (.inl a)} (hc : c.IsCycle) :
    ∀ z ∈ c.support, ∃ z₁ : V₁, z = .inl z₁ := fun z hz ↦ by
  classical
  by_contra hnot
  rcases z with z₁ | z₂
  · exact hnot ⟨z₁, rfl⟩
  · have h1 := (walk_side_eq_of_bridge_not_mem (c.takeUntil (.inr z₂) hz))
    have hmem1 : s(Sum.inl u, Sum.inr v) ∈ (c.takeUntil (.inr z₂) hz).edges := by
      by_contra hno
      have hbad := (h1 hno).mp ⟨a, rfl⟩
      obtain ⟨_, heq⟩ := hbad; cases heq
    have h2 := (walk_side_eq_of_bridge_not_mem (c.dropUntil (.inr z₂) hz))
    have hmem2 : s(Sum.inl u, Sum.inr v) ∈ (c.dropUntil (.inr z₂) hz).edges := by
      by_contra hno
      have hbad := (h2 hno).mpr ⟨a, rfl⟩
      obtain ⟨_, heq⟩ := hbad; cases heq
    have hnodup := hc.edges_nodup
    rw [← congrArg Walk.edges (c.take_spec hz), Walk.edges_append, List.nodup_append] at hnodup
    exact hnodup.2.2 _ hmem1 _ hmem2 rfl

private lemma isCycle_joinByEdge_support_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} {a : V₂}
    {c : (joinByEdge G₁ G₂ u v).Walk (.inr a) (.inr a)} (hc : c.IsCycle) :
    ∀ z ∈ c.support, ∃ z₂ : V₂, z = .inr z₂ := fun z hz ↦ by
  classical
  by_contra hnot
  rcases z with z₁ | z₂
  · have h1 := (walk_side_eq_of_bridge_not_mem (c.takeUntil (.inl z₁) hz))
    have hmem1 : s(Sum.inl u, Sum.inr v) ∈ (c.takeUntil (.inl z₁) hz).edges := by
      by_contra hno
      have hbad := (h1 hno).mpr ⟨z₁, rfl⟩
      obtain ⟨_, heq⟩ := hbad; cases heq
    have h2 := (walk_side_eq_of_bridge_not_mem (c.dropUntil (.inl z₁) hz))
    have hmem2 : s(Sum.inl u, Sum.inr v) ∈ (c.dropUntil (.inl z₁) hz).edges := by
      by_contra hno
      have hbad := (h2 hno).mp ⟨z₁, rfl⟩
      obtain ⟨_, heq⟩ := hbad; cases heq
    have hnodup := hc.edges_nodup
    rw [← congrArg Walk.edges (c.take_spec hz), Walk.edges_append, List.nodup_append] at hnodup
    exact hnodup.2.2 _ hmem1 _ hmem2 rfl
  · exact hnot ⟨z₂, rfl⟩

private def embJoinInl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : G₁ ↪g joinByEdge G₁ G₂ u v :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {_ _} ↦ joinByEdge_adj_inl_inl G₁ G₂ u v _ _⟩

private def embJoinInr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : G₂ ↪g joinByEdge G₁ G₂ u v :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {_ _} ↦ joinByEdge_adj_inr_inr G₁ G₂ u v _ _⟩

private def mapCycleJoinInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} (C : SimpleCycle G₁) : SimpleCycle (joinByEdge G₁ G₂ u v) :=
  ⟨C.edges.map (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding), by
    classical
    obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨(embJoinInl G₁ G₂ u v).toHom w, c.map (embJoinInl G₁ G₂ u v).toHom,
      hc.map Sum.inl_injective, fun e ↦ ?_⟩
    rw [Finset.mem_map, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩

private def mapCycleJoinInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} (C : SimpleCycle G₂) : SimpleCycle (joinByEdge G₁ G₂ u v) :=
  ⟨C.edges.map (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding), by
    classical
    obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨(embJoinInr G₁ G₂ u v).toHom w, c.map (embJoinInr G₁ G₂ u v).toHom,
      hc.map Sum.inr_injective, fun e ↦ ?_⟩
    rw [Finset.mem_map, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩

private lemma mapCycleJoin_bijective {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) :
    Function.Bijective
      (Sum.elim (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v))
        (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v))) := by
  classical
  constructor
  · rintro (C₁ | C₁) (C₂ | C₂) h
    · congr 1
      exact SimpleCycle.ext (Finset.map_injective (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding)
        (congrArg SimpleCycle.edges h))
    · obtain ⟨w, c, hc, rfl⟩ := C₁.exists_ofWalk_eq
      have h' : mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) (SimpleCycle.ofWalk c hc) =
          mapCycleJoinInr C₂ := h
      have he : s(Sum.inl w, Sum.inl (c.getVert 1)) ∈ (mapCycleJoinInl (G₂ := G₂) (u := u)
          (v := v) (SimpleCycle.ofWalk c hc)).edges := by
        rw [show (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) (SimpleCycle.ofWalk c hc)).edges =
            (SimpleCycle.ofWalk c hc).edges.map (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding)
          from rfl, Finset.mem_map]
        refine ⟨s(w, c.getVert 1), (SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr ?_, rfl⟩
        have hlen := three_le_length_of_isCycle hc
        cases c with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [h', show (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) C₂).edges =
          C₂.edges.map (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding) from rfl,
        Finset.mem_map] at he
      obtain ⟨e', _, heq⟩ := he
      induction e' using Sym2.ind
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := Sym2.eq_iff.mp heq <;> cases h1
    · obtain ⟨w, c, hc, rfl⟩ := C₁.exists_ofWalk_eq
      have h' : mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) (SimpleCycle.ofWalk c hc) =
          mapCycleJoinInl C₂ := h
      have he : s(Sum.inr w, Sum.inr (c.getVert 1)) ∈ (mapCycleJoinInr (G₁ := G₁) (u := u)
          (v := v) (SimpleCycle.ofWalk c hc)).edges := by
        rw [show (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) (SimpleCycle.ofWalk c hc)).edges =
            (SimpleCycle.ofWalk c hc).edges.map (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding)
          from rfl, Finset.mem_map]
        refine ⟨s(w, c.getVert 1), (SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr ?_, rfl⟩
        have hlen := three_le_length_of_isCycle hc
        cases c with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [h', show (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) C₂).edges =
          C₂.edges.map (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding) from rfl,
        Finset.mem_map] at he
      obtain ⟨e', _, heq⟩ := he
      induction e' using Sym2.ind
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := Sym2.eq_iff.mp heq <;> cases h1
    · congr 1
      exact SimpleCycle.ext (Finset.map_injective (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding)
        (congrArg SimpleCycle.edges h))
  · intro C
    obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rcases w with w₁ | w₂
    · have hsupp := isCycle_joinByEdge_support_inl hc
      let c₁ := c.induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) fun z hz ↦
        let ⟨a, ha⟩ := hsupp z hz; ⟨a, ha.symm⟩
      let isoInl : (joinByEdge G₁ G₂ u v).induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) ≃g G₁ :=
        { toFun := fun ⟨_, hx⟩ ↦ Classical.choose hx
          invFun := fun a ↦ ⟨.inl a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Classical.choose_spec hx)
          right_inv := fun a ↦
            Sum.inl.inj (Classical.choose_spec (⟨a, rfl⟩ : Sum.inl a ∈ Set.range Sum.inl))
          map_rel_iff' := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
            have h1 := Classical.choose_spec hx₁
            have h2 := Classical.choose_spec hx₂
            change G₁.Adj (Classical.choose hx₁) (Classical.choose hx₂) ↔
              (joinByEdge G₁ G₂ u v).Adj x₁ x₂
            have hadj : (joinByEdge G₁ G₂ u v).Adj x₁ x₂ ↔
                G₁.Adj (Classical.choose hx₁) (Classical.choose hx₂) := by
              conv_lhs => rw [← h1, ← h2]
              exact joinByEdge_adj_inl_inl G₁ G₂ u v _ _
            exact hadj.symm }
      let c₁' := c₁.map isoInl.toHom
      have hc₁' : c₁'.IsCycle :=
        (Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)).map isoInl.injective
      refine ⟨.inl (SimpleCycle.ofWalk c₁' hc₁'), SimpleCycle.ext (Finset.ext fun e ↦ ?_)⟩
      have hed : c₁'.edges.map (Sym2.map Sum.inl) = c.edges := by
        calc c₁'.edges.map (Sym2.map Sum.inl)
            = c₁.edges.map (Sym2.map Sum.inl ∘ Sym2.map isoInl.toHom) := by
              rw [show c₁' = c₁.map isoInl.toHom from rfl, Walk.edges_map, List.map_map]
          _ = c₁.edges.map (Sym2.map (Embedding.induce (Set.range Sum.inl)).toHom) := by
              refine List.map_congr_left fun a _ ↦ ?_
              induction a using Sym2.ind with | _ x y =>
              change s(Sum.inl (Classical.choose x.2), Sum.inl (Classical.choose y.2)) =
                s(x.1, y.1)
              rw [Classical.choose_spec x.2, Classical.choose_spec y.2]
          _ = (c₁.map (Embedding.induce (Set.range Sum.inl)).toHom).edges :=
              (Walk.edges_map _ _).symm
          _ = c.edges := congrArg Walk.edges (c.map_induce _)
      simp only [Sum.elim_inl, mapCycleJoinInl, SimpleCycle.edges_mk, Finset.mem_map,
        SimpleCycle.mem_edges_ofWalk_iff, ← hed, List.mem_map]
      exact exists_congr fun a ↦ Iff.rfl
    · have hsupp := isCycle_joinByEdge_support_inr hc
      let c₂ := c.induce (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) fun z hz ↦
        let ⟨a, ha⟩ := hsupp z hz; ⟨a, ha.symm⟩
      let isoInr : (joinByEdge G₁ G₂ u v).induce (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) ≃g G₂ :=
        { toFun := fun ⟨_, hx⟩ ↦ Classical.choose hx
          invFun := fun a ↦ ⟨.inr a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Classical.choose_spec hx)
          right_inv := fun a ↦
            Sum.inr.inj (Classical.choose_spec (⟨a, rfl⟩ : Sum.inr a ∈ Set.range Sum.inr))
          map_rel_iff' := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
            have h1 := Classical.choose_spec hx₁
            have h2 := Classical.choose_spec hx₂
            change G₂.Adj (Classical.choose hx₁) (Classical.choose hx₂) ↔
              (joinByEdge G₁ G₂ u v).Adj x₁ x₂
            have hadj : (joinByEdge G₁ G₂ u v).Adj x₁ x₂ ↔
                G₂.Adj (Classical.choose hx₁) (Classical.choose hx₂) := by
              conv_lhs => rw [← h1, ← h2]
              exact joinByEdge_adj_inr_inr G₁ G₂ u v _ _
            exact hadj.symm }
      let c₂' := c₂.map isoInr.toHom
      have hc₂' : c₂'.IsCycle :=
        (Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)).map isoInr.injective
      refine ⟨.inr (SimpleCycle.ofWalk c₂' hc₂'), SimpleCycle.ext (Finset.ext fun e ↦ ?_)⟩
      have hed : c₂'.edges.map (Sym2.map Sum.inr) = c.edges := by
        calc c₂'.edges.map (Sym2.map Sum.inr)
            = c₂.edges.map (Sym2.map Sum.inr ∘ Sym2.map isoInr.toHom) := by
              rw [show c₂' = c₂.map isoInr.toHom from rfl, Walk.edges_map, List.map_map]
          _ = c₂.edges.map (Sym2.map (Embedding.induce (Set.range Sum.inr)).toHom) := by
              refine List.map_congr_left fun a _ ↦ ?_
              induction a using Sym2.ind with | _ x y =>
              change s(Sum.inr (Classical.choose x.2), Sum.inr (Classical.choose y.2)) =
                s(x.1, y.1)
              rw [Classical.choose_spec x.2, Classical.choose_spec y.2]
          _ = (c₂.map (Embedding.induce (Set.range Sum.inr)).toHom).edges :=
              (Walk.edges_map _ _).symm
          _ = c.edges := congrArg Walk.edges (c.map_induce _)
      simp only [Sum.elim_inr, mapCycleJoinInr, SimpleCycle.edges_mk, Finset.mem_map,
        SimpleCycle.mem_edges_ofWalk_iff, ← hed, List.mem_map]
      exact exists_congr fun a ↦ Iff.rfl

/-- Canonical equivalence between `SimpleCycle (joinByEdge G₁ G₂ u v)` and
`SimpleCycle G₁ ⊕ SimpleCycle G₂`. -/
noncomputable def simpleCycleJoinByEdgeEquiv {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleCycle (joinByEdge G₁ G₂ u v) ≃ SimpleCycle G₁ ⊕ SimpleCycle G₂ :=
  (Equiv.ofBijective _ (mapCycleJoin_bijective G₁ G₂ u v)).symm

private lemma simpleCycleJoinByEdgeEquiv_symm_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C : SimpleCycle G₁) :
    (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inl C) = mapCycleJoinInl C := rfl

private lemma simpleCycleJoinByEdgeEquiv_symm_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C : SimpleCycle G₂) :
    (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inr C) = mapCycleJoinInr C := rfl

private lemma mem_vertSet_mapCycleJoinInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} (C : SimpleCycle G₁) (x : V₁ ⊕ V₂) :
    x ∈ (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) C).vertSet ↔
      ∃ a ∈ C.vertSet, x = .inl a := by
  simp only [SimpleCycle.mem_vertSet_iff]
  rw [show (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) C).edges =
      C.edges.map (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding) from rfl]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hxe⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hxe
    exact ⟨a, ⟨e, he, ha⟩, rfl⟩
  · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
    exact ⟨mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding e, ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨a, ha, rfl⟩⟩

private lemma mem_vertSet_mapCycleJoinInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} (C : SimpleCycle G₂) (x : V₁ ⊕ V₂) :
    x ∈ (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) C).vertSet ↔
      ∃ b ∈ C.vertSet, x = .inr b := by
  simp only [SimpleCycle.mem_vertSet_iff]
  rw [show (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) C).edges =
      C.edges.map (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding) from rfl]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hxe⟩
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp hxe
    exact ⟨b, ⟨e, he, hb⟩, rfl⟩
  · rintro ⟨b, ⟨e, he, hb⟩, rfl⟩
    exact ⟨mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding e, ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- Vertex-set membership for the left inclusion into `simpleCycleJoinByEdgeEquiv`. -/
@[simp]
theorem mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C : SimpleCycle G₁) (x : V₁ ⊕ V₂) :
    x ∈ ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inl C)).vertSet ↔
      ∃ a ∈ C.vertSet, x = .inl a :=
  mem_vertSet_mapCycleJoinInl C x

/-- Vertex-set membership for the right inclusion into `simpleCycleJoinByEdgeEquiv`. -/
@[simp]
theorem mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C : SimpleCycle G₂) (x : V₁ ⊕ V₂) :
    x ∈ ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inr C)).vertSet ↔
      ∃ b ∈ C.vertSet, x = .inr b :=
  mem_vertSet_mapCycleJoinInr C x

/-- Left-vertex membership in `cycleVertSet (joinByEdge G₁ G₂ u v)`. -/
theorem mem_cycleVertSet_joinByEdge_inl_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} (a : V₁) :
    Sum.inl a ∈ cycleVertSet (joinByEdge G₁ G₂ u v) ↔ a ∈ cycleVertSet G₁ := by
  simp only [mem_cycleVertSet_iff]
  constructor
  · rintro ⟨C, haC⟩
    have hC := (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm_apply_apply C
    rcases h : simpleCycleJoinByEdgeEquiv G₁ G₂ u v C with C₁ | C₂ <;> rw [h] at hC
    · rw [← hC, simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at haC
      obtain ⟨w, hw, heq⟩ := haC
      exact ⟨C₁, Sum.inl.inj heq ▸ hw⟩
    · rw [← hC, simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at haC
      obtain ⟨_, _, heq⟩ := haC; cases heq
  · rintro ⟨C₁, haC₁⟩
    exact ⟨mapCycleJoinInl C₁, (mem_vertSet_mapCycleJoinInl C₁ _).mpr ⟨a, haC₁, rfl⟩⟩

/-- Right-vertex membership in `cycleVertSet (joinByEdge G₁ G₂ u v)`. -/
theorem mem_cycleVertSet_joinByEdge_inr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} (b : V₂) :
    Sum.inr b ∈ cycleVertSet (joinByEdge G₁ G₂ u v) ↔ b ∈ cycleVertSet G₂ := by
  simp only [mem_cycleVertSet_iff]
  constructor
  · rintro ⟨C, hbC⟩
    have hC := (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm_apply_apply C
    rcases h : simpleCycleJoinByEdgeEquiv G₁ G₂ u v C with C₁ | C₂ <;> rw [h] at hC
    · rw [← hC, simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hbC
      obtain ⟨_, _, heq⟩ := hbC; cases heq
    · rw [← hC, simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hbC
      obtain ⟨w, hw, heq⟩ := hbC
      exact ⟨C₂, Sum.inr.inj heq ▸ hw⟩
  · rintro ⟨C₂, hbC₂⟩
    exact ⟨mapCycleJoinInr C₂, (mem_vertSet_mapCycleJoinInr C₂ _).mpr ⟨b, hbC₂, rfl⟩⟩

/-- `PairwiseDisjointCycles (joinByEdge G₁ G₂ u v)` holds iff both sides have pairwise disjoint
cycles. -/
theorem pairwiseDisjointCycles_joinByEdge_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂} :
    PairwiseDisjointCycles (joinByEdge G₁ G₂ u v) ↔
      PairwiseDisjointCycles G₁ ∧ PairwiseDisjointCycles G₂ := by
  rw [pairwiseDisjointCycles_iff, pairwiseDisjointCycles_iff, pairwiseDisjointCycles_iff]
  constructor
  · intro h
    refine ⟨fun C₁ C₂ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ ?_,
      fun C₁ C₂ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
    · have hne' : mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) C₁ ≠
          mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) C₂ := fun heq ↦
        hne ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm.injective heq |> Sum.inl.inj)
      exact Set.disjoint_left.mp (h _ _ hne')
        ((mem_vertSet_mapCycleJoinInl C₁ _).mpr ⟨x, h1, rfl⟩)
        ((mem_vertSet_mapCycleJoinInl C₂ _).mpr ⟨x, h2, rfl⟩)
    · have hne' : mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) C₁ ≠
          mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) C₂ := fun heq ↦
        hne ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm.injective heq |> Sum.inr.inj)
      exact Set.disjoint_left.mp (h _ _ hne')
        ((mem_vertSet_mapCycleJoinInr C₁ _).mpr ⟨x, h1, rfl⟩)
        ((mem_vertSet_mapCycleJoinInr C₂ _).mpr ⟨x, h2, rfl⟩)
  · rintro ⟨h₁, h₂⟩ C₁ C₂ hne
    rw [← (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm_apply_apply C₁,
      ← (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm_apply_apply C₂]
    rcases hC₁ : simpleCycleJoinByEdgeEquiv G₁ G₂ u v C₁ with A₁ | B₁ <;>
      rcases hC₂ : simpleCycleJoinByEdgeEquiv G₁ G₂ u v C₂ with A₂ | B₂
    · have hne' : A₁ ≠ A₂ := fun heq ↦ hne ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).injective
        (hC₁.trans ((congrArg Sum.inl heq).trans hC₂.symm)))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hx1 hx2
      obtain ⟨a, ha1, rfl⟩ := hx1; obtain ⟨a', ha2, heq⟩ := hx2
      exact Set.disjoint_left.mp (h₁ _ _ hne') ha1 (Sum.inl.inj heq ▸ ha2)
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hx1
      rw [simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2; cases heq
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hx1
      rw [simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2; cases heq
    · have hne' : B₁ ≠ B₂ := fun heq ↦ hne ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).injective
        (hC₁.trans ((congrArg Sum.inr heq).trans hC₂.symm)))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hx1 hx2
      obtain ⟨b, hb1, rfl⟩ := hx1; obtain ⟨b', hb2, heq⟩ := hx2
      exact Set.disjoint_left.mp (h₂ _ _ hne') hb1 (Sum.inr.inj heq ▸ hb2)

private lemma cycleType_mapCycleJoinInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) (C : SimpleCycle G₁) :
    cycleType (joinByEdgeGain φ₁ φ₂ u v z) (mapCycleJoinInl (u := u) (v := v) C) =
      cycleType φ₁ C := by
  classical
  obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have heq : mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) (SimpleCycle.ofWalk c hc) =
      SimpleCycle.ofWalk (c.map (embJoinInl G₁ G₂ u v).toHom) (hc.map Sum.inl_injective) := by
    refine SimpleCycle.ext (Finset.ext fun e ↦ ?_)
    rw [show (mapCycleJoinInl (G₂ := G₂) (u := u) (v := v) (SimpleCycle.ofWalk c hc)).edges =
        (SimpleCycle.ofWalk c hc).edges.map (mapSym2Emb (embJoinInl G₁ G₂ u v).toEmbedding)
      from rfl, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl
  have hpb : (joinByEdgeGain φ₁ φ₂ u v z).pullback (embJoinInl G₁ G₂ u v).toHom = φ₁ :=
    UnitGain.ext_apply_iff.mpr fun _ _ h ↦ by
      rw [UnitGain.pullback_apply]
      exact joinByEdgeGain_apply_inl_inl φ₁ φ₂ u v z ((joinByEdge_adj_inl_inl G₁ G₂ u v _ _).mpr h)
  rw [heq, ← cycleType_pullback_embedding (embJoinInl G₁ G₂ u v)
    (joinByEdgeGain φ₁ φ₂ u v z) c hc, hpb]

private lemma cycleType_mapCycleJoinInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) (C : SimpleCycle G₂) :
    cycleType (joinByEdgeGain φ₁ φ₂ u v z) (mapCycleJoinInr (u := u) (v := v) C) =
      cycleType φ₂ C := by
  classical
  obtain ⟨w, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have heq : mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) (SimpleCycle.ofWalk c hc) =
      SimpleCycle.ofWalk (c.map (embJoinInr G₁ G₂ u v).toHom) (hc.map Sum.inr_injective) := by
    refine SimpleCycle.ext (Finset.ext fun e ↦ ?_)
    rw [show (mapCycleJoinInr (G₁ := G₁) (u := u) (v := v) (SimpleCycle.ofWalk c hc)).edges =
        (SimpleCycle.ofWalk c hc).edges.map (mapSym2Emb (embJoinInr G₁ G₂ u v).toEmbedding)
      from rfl, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl
  have hpb : (joinByEdgeGain φ₁ φ₂ u v z).pullback (embJoinInr G₁ G₂ u v).toHom = φ₂ :=
    UnitGain.ext_apply_iff.mpr fun _ _ h ↦ by
      rw [UnitGain.pullback_apply]
      exact joinByEdgeGain_apply_inr_inr φ₁ φ₂ u v z ((joinByEdge_adj_inr_inr G₁ G₂ u v _ _).mpr h)
  rw [heq, ← cycleType_pullback_embedding (embJoinInr G₁ G₂ u v)
    (joinByEdgeGain φ₁ φ₂ u v z) c hc, hpb]

/-- Universal cycle-type conditions split across `joinByEdgeGain`. -/
theorem forall_cycleType_joinByEdgeGain_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) (P : CycleType → Prop) :
    (∀ C : SimpleCycle (joinByEdge G₁ G₂ u v),
        P (cycleType (joinByEdgeGain φ₁ φ₂ u v z) C)) ↔
      (∀ C₁ : SimpleCycle G₁, P (cycleType φ₁ C₁)) ∧
        (∀ C₂ : SimpleCycle G₂, P (cycleType φ₂ C₂)) := by
  constructor
  · intro h
    refine ⟨fun C₁ ↦ ?_, fun C₂ ↦ ?_⟩
    · rw [← cycleType_mapCycleJoinInl φ₁ φ₂ u v z C₁]; exact h _
    · rw [← cycleType_mapCycleJoinInr φ₁ φ₂ u v z C₂]; exact h _
  · rintro ⟨h₁, h₂⟩ C
    rw [← (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm_apply_apply C]
    rcases simpleCycleJoinByEdgeEquiv G₁ G₂ u v C with C₁ | C₂
    · rw [simpleCycleJoinByEdgeEquiv_symm_inl, cycleType_mapCycleJoinInl]; exact h₁ C₁
    · rw [simpleCycleJoinByEdgeEquiv_symm_inr, cycleType_mapCycleJoinInr]; exact h₂ C₂

/-- Contracting a bridge-attached cycle `C` (`C ≃g cycleGraph n`) to a single leaf vertex produces
an isomorphic cycle quotient `T_G`. -/
noncomputable def cycleQuotient_joinByEdge_cycleGraph_iso {V₁ V₂ : Type*}
    {C : SimpleGraph V₁} {H : SimpleGraph V₂} {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (u : V₁) (v : V₂) :
    cycleQuotient (joinByEdge C H u v) ≃g
      cycleQuotient (joinByEdge (⊥ : SimpleGraph Unit) H () v) := by
  classical
  have _ := subsingleton_simpleCycle_cycleGraph hn
  have hsubC : Subsingleton (SimpleCycle C) :=
    (mapSimpleCycleIso eC).injective.subsingleton
  let C_cyc : SimpleCycle (cycleGraph n) := Classical.choice
    (let ⟨_, c₀, hc₀⟩ := exists_isCycle_cycleGraph hn; ⟨SimpleCycle.ofWalk c₀ hc₀⟩)
  let C₀ : SimpleCycle C := (mapSimpleCycleIso eC).symm C_cyc
  have hC₀_univ : ∀ x : V₁, x ∈ C₀.vertSet := fun x ↦ by
    have hmem : eC x ∈ C_cyc.vertSet :=
      (simpleCycle_cycleGraph_vertSet_eq_univ hn C_cyc).symm ▸ Set.mem_univ _
    have h := (mem_vertSet_mapSimpleCycleIso eC C₀ (eC x)).mp
    rw [show mapSimpleCycleIso eC C₀ = C_cyc from
      (mapSimpleCycleIso eC).apply_symm_apply _, eC.symm_apply_apply] at h
    exact h hmem
  have hx_cyc : ∀ x : V₁, Sum.inl x ∈ cycleVertSet (joinByEdge C H u v) := fun x ↦
    (mem_cycleVertSet_joinByEdge_inl_iff x).mpr (mem_cycleVertSet_iff.mpr ⟨C₀, hC₀_univ x⟩)
  have hbot_empty : IsEmpty (SimpleCycle (⊥ : SimpleGraph Unit)) := ⟨fun γ ↦ by
    obtain ⟨w, c, hc, _⟩ := γ.exists_ofWalk_eq
    have hlen := three_le_length_of_isCycle hc
    cases c with
    | nil => simp at hlen
    | @cons _ _ _ h _ => exact h⟩
  have hunit_not : Sum.inl () ∉ cycleVertSet (joinByEdge (⊥ : SimpleGraph Unit) H () v) := by
    rw [mem_cycleVertSet_joinByEdge_inl_iff, mem_cycleVertSet_iff]
    rintro ⟨γ, _⟩
    exact hbot_empty.false γ
  let J := joinByEdge C H u v
  let K := joinByEdge (⊥ : SimpleGraph Unit) H () v
  let toFun : CycleQuotientVert J → CycleQuotientVert K := fun
    | .nonCyclic ⟨.inl x, hx⟩ => False.elim (hx (hx_cyc x))
    | .nonCyclic ⟨.inr y, hy⟩ =>
        .nonCyclic ⟨.inr y, fun h ↦ hy ((mem_cycleVertSet_joinByEdge_inr_iff y).mpr
          ((mem_cycleVertSet_joinByEdge_inr_iff y).mp h))⟩
    | .cyclic γ => match simpleCycleJoinByEdgeEquiv C H u v γ with
        | .inl _ => .nonCyclic ⟨.inl (), hunit_not⟩
        | .inr γ₂ => .cyclic (mapCycleJoinInr γ₂)
  let invFun : CycleQuotientVert K → CycleQuotientVert J := fun
    | .nonCyclic ⟨.inl (), _⟩ => .cyclic (mapCycleJoinInl C₀)
    | .nonCyclic ⟨.inr y, hy⟩ =>
        .nonCyclic ⟨.inr y, fun h ↦ hy ((mem_cycleVertSet_joinByEdge_inr_iff y).mpr
          ((mem_cycleVertSet_joinByEdge_inr_iff y).mp h))⟩
    | .cyclic γ => match simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with
        | .inl γ₁ => False.elim (hbot_empty.false γ₁)
        | .inr γ₂ => .cyclic (mapCycleJoinInr γ₂)
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    rcases p with ⟨x | y, hxy⟩ | γ
    · exact False.elim (hxy (hx_cyc x))
    · rfl
    · dsimp only [toFun]
      rcases h : simpleCycleJoinByEdgeEquiv C H u v γ with γ₁ | γ₂
      · dsimp only [invFun]
        have heq := (simpleCycleJoinByEdgeEquiv C H u v).symm_apply_apply γ
        rw [h, simpleCycleJoinByEdgeEquiv_symm_inl, hsubC.elim γ₁ C₀] at heq
        exact congrArg CycleQuotientVert.cyclic heq
      · dsimp only [invFun]
        change (match simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v
            ((simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v).symm (.inr γ₂)) with
          | .inl γ₁ => False.elim (hbot_empty.false γ₁)
          | .inr γ₂' => CycleQuotientVert.cyclic (mapCycleJoinInr γ₂')) =
          CycleQuotientVert.cyclic γ
        rw [(simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v).apply_symm_apply]
        have heq := (simpleCycleJoinByEdgeEquiv C H u v).symm_apply_apply γ
        rw [h, simpleCycleJoinByEdgeEquiv_symm_inr] at heq
        exact congrArg CycleQuotientVert.cyclic heq
  have hright : Function.RightInverse invFun toFun := fun q ↦ by
    rcases q with ⟨⟨⟩ | y, hxy⟩ | γ
    · dsimp only [invFun, toFun]
      change (match simpleCycleJoinByEdgeEquiv C H u v
          ((simpleCycleJoinByEdgeEquiv C H u v).symm
            (Sum.inl C₀ : SimpleCycle C ⊕ SimpleCycle H)) with
        | .inl _ => CycleQuotientVert.nonCyclic ⟨Sum.inl (), hunit_not⟩
        | .inr γ₂ => CycleQuotientVert.cyclic (mapCycleJoinInr γ₂)) = _
      rw [(simpleCycleJoinByEdgeEquiv C H u v).apply_symm_apply]
    · rfl
    · dsimp only [invFun]
      rcases h : simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with γ₁ | γ₂
      · exact hbot_empty.elim γ₁
      · dsimp only [toFun]
        change (match simpleCycleJoinByEdgeEquiv C H u v
            ((simpleCycleJoinByEdgeEquiv C H u v).symm (.inr γ₂)) with
          | .inl _ => CycleQuotientVert.nonCyclic ⟨Sum.inl (), hunit_not⟩
          | .inr γ₂' => CycleQuotientVert.cyclic (mapCycleJoinInr γ₂')) =
          CycleQuotientVert.cyclic γ
        rw [(simpleCycleJoinByEdgeEquiv C H u v).apply_symm_apply]
        have heq := (simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v).symm_apply_apply γ
        rw [h, simpleCycleJoinByEdgeEquiv_symm_inr] at heq
        exact congrArg CycleQuotientVert.cyclic heq
  have hfib_J : ∀ q : CycleQuotientVert K, ∀ z : V₁ ⊕ V₂,
      z ∈ cycleQuotientFiber J (invFun q) ↔
        match q, z with
        | .nonCyclic ⟨.inl (), _⟩, .inl _ => True
        | .nonCyclic ⟨.inr y₀, _⟩, .inr y => y = y₀
        | .cyclic γ, .inr y => match simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with
            | .inl _ => False
            | .inr γ₂ => y ∈ γ₂.vertSet
        | _, _ => False := fun q z ↦ by
    rcases q with ⟨⟨⟩ | y₀, hxy⟩ | γ <;> rcases z with x | y
    · simp [invFun, mem_vertSet_mapCycleJoinInl, hC₀_univ x]
    · simp [invFun, mem_vertSet_mapCycleJoinInl]
    · simp [invFun]
    · simp [invFun]
    · dsimp only [invFun]
      rcases simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with γ₁ | γ₂
      · exact hbot_empty.elim γ₁
      · simp [mem_vertSet_mapCycleJoinInr]
    · dsimp only [invFun]
      rcases simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with γ₁ | γ₂
      · exact hbot_empty.elim γ₁
      · simp [mem_vertSet_mapCycleJoinInr]
  have hfib_K : ∀ q : CycleQuotientVert K, ∀ z : Unit ⊕ V₂,
      z ∈ cycleQuotientFiber K q ↔
        match q, z with
        | .nonCyclic ⟨.inl (), _⟩, .inl () => True
        | .nonCyclic ⟨.inr y₀, _⟩, .inr y => y = y₀
        | .cyclic γ, .inr y => match simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with
            | .inl _ => False
            | .inr γ₂ => y ∈ γ₂.vertSet
        | _, _ => False := fun q z ↦ by
    rcases q with ⟨⟨⟩ | y₀, hxy⟩ | γ <;> rcases z with ⟨⟩ | y
    · simp
    · simp
    · simp
    · simp
    · rw [cycleQuotientFiber_cyclic]
      rcases h : simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with γ₁ | γ₂
      · exact hbot_empty.elim γ₁
      · have heq := (simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v).symm_apply_apply γ
        rw [h, simpleCycleJoinByEdgeEquiv_symm_inr] at heq
        conv_lhs => rw [← heq]
        simp [mem_vertSet_mapCycleJoinInr]
    · rw [cycleQuotientFiber_cyclic]
      rcases h : simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v γ with γ₁ | γ₂
      · exact hbot_empty.elim γ₁
      · have heq := (simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H () v).symm_apply_apply γ
        rw [h, simpleCycleJoinByEdgeEquiv_symm_inr] at heq
        dsimp only
        rw [h]
        conv_lhs => rw [← heq]
        simp [mem_vertSet_mapCycleJoinInr]
  have hadj_K : ∀ q₁ q₂ : CycleQuotientVert K,
      (cycleQuotient J).Adj (invFun q₁) (invFun q₂) ↔ (cycleQuotient K).Adj q₁ q₂ := by
    intro q₁ q₂
    simp only [cycleQuotient_adj_iff]
    constructor
    · rintro ⟨hne, a, ha, b, hb, hadj⟩
      refine ⟨fun h ↦ hne (congrArg invFun h), ?_⟩
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
      · exfalso
        have hq₁ : ∃ h, q₁ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₁ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_J (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl a₁)).mp ha)
          · exact False.elim ((hfib_J (.cyclic γ) (.inl a₁)).mp ha)
        have hq₂ : ∃ h, q₂ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₂ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_J (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl b₁)).mp hb)
          · exact False.elim ((hfib_J (.cyclic γ) (.inl b₁)).mp hb)
        obtain ⟨_, rfl⟩ := hq₁
        obtain ⟨_, rfl⟩ := hq₂
        exact hne rfl
      · obtain ⟨_, hbv⟩ := (joinByEdge_adj_inl_inr C H u v a₁ b₂).mp hadj
        subst b₂
        have hq1 : ∃ h, q₁ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₁ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_J (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl a₁)).mp ha)
          · exact False.elim ((hfib_J (.cyclic γ) (.inl a₁)).mp ha)
        obtain ⟨hq1h, rfl⟩ := hq1
        refine ⟨.inl (), by simp, .inr v, ?_, (joinByEdge_adj_inl_inr _ H () v () v).mpr ⟨rfl, rfl⟩⟩
        rw [hfib_K]; rw [hfib_J] at hb
        rcases q₂ with ⟨⟨⟩ | _, _⟩ | _ <;> exact hb
      · obtain ⟨hav, _⟩ := (joinByEdge_adj_inr_inl C H u v a₂ b₁).mp hadj
        subst a₂
        have hq2 : ∃ h, q₂ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₂ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_J (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl b₁)).mp hb)
          · exact False.elim ((hfib_J (.cyclic γ) (.inl b₁)).mp hb)
        obtain ⟨hq2h, rfl⟩ := hq2
        refine ⟨.inr v, ?_, .inl (), by simp, (joinByEdge_adj_inr_inl _ H () v v ()).mpr ⟨rfl, rfl⟩⟩
        rw [hfib_K]; rw [hfib_J] at ha
        rcases q₁ with ⟨⟨⟩ | _, _⟩ | _ <;> exact ha
      · refine ⟨.inr a₂, ?_, .inr b₂, ?_, (joinByEdge_adj_inr_inr _ H () v a₂ b₂).mpr
          ((joinByEdge_adj_inr_inr C H u v a₂ b₂).mp hadj)⟩
        · rw [hfib_K]; rw [hfib_J] at ha
          rcases q₁ with ⟨⟨⟩ | _, _⟩ | _ <;> exact ha
        · rw [hfib_K]; rw [hfib_J] at hb
          rcases q₂ with ⟨⟨⟩ | _, _⟩ | _ <;> exact hb
    · rintro ⟨hne, a, ha, b, hb, hadj⟩
      refine ⟨fun h ↦ hne (hright.injective h), ?_⟩
      rcases a with ⟨⟩ | a₂ <;> rcases b with ⟨⟩ | b₂
      · exact absurd ((joinByEdge_adj_inl_inl _ H () v () ()).mp hadj) (by simp)
      · obtain ⟨_, hbv⟩ := (joinByEdge_adj_inl_inr _ H () v () b₂).mp hadj
        subst b₂
        have hq1 : ∃ h, q₁ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₁ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_K (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl ())).mp ha)
          · exact False.elim ((hfib_K (.cyclic γ) (.inl ())).mp ha)
        obtain ⟨hq1h, rfl⟩ := hq1
        refine ⟨.inl u, (hfib_J (.nonCyclic ⟨.inl (), hq1h⟩) (.inl u)).mpr trivial, .inr v, ?_,
          (joinByEdge_adj_inl_inr C H u v u v).mpr ⟨rfl, rfl⟩⟩
        rw [hfib_J]; rw [hfib_K] at hb
        rcases q₂ with ⟨⟨⟩ | _, _⟩ | _ <;> exact hb
      · obtain ⟨hav, _⟩ := (joinByEdge_adj_inr_inl _ H () v a₂ ()).mp hadj
        subst a₂
        have hq2 : ∃ h, q₂ = .nonCyclic ⟨.inl (), h⟩ := by
          rcases q₂ with ⟨⟨⟩ | y₀, h₀⟩ | γ
          · exact ⟨h₀, rfl⟩
          · exact False.elim ((hfib_K (.nonCyclic ⟨.inr y₀, h₀⟩) (.inl ())).mp hb)
          · exact False.elim ((hfib_K (.cyclic γ) (.inl ())).mp hb)
        obtain ⟨hq2h, rfl⟩ := hq2
        refine ⟨.inr v, ?_, .inl u, (hfib_J (.nonCyclic ⟨.inl (), hq2h⟩) (.inl u)).mpr trivial,
          (joinByEdge_adj_inr_inl C H u v v u).mpr ⟨rfl, rfl⟩⟩
        rw [hfib_J]; rw [hfib_K] at ha
        rcases q₁ with ⟨⟨⟩ | _, _⟩ | _ <;> exact ha
      · refine ⟨.inr a₂, ?_, .inr b₂, ?_, (joinByEdge_adj_inr_inr C H u v a₂ b₂).mpr
          ((joinByEdge_adj_inr_inr _ H () v a₂ b₂).mp hadj)⟩
        · rw [hfib_J]; rw [hfib_K] at ha
          rcases q₁ with ⟨⟨⟩ | _, _⟩ | _ <;> exact ha
        · rw [hfib_J]; rw [hfib_K] at hb
          rcases q₂ with ⟨⟨⟩ | _, _⟩ | _ <;> exact hb
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun {p₁ p₂} ↦ ?_⟩
  have heq := hadj_K (toFun p₁) (toFun p₂)
  rw [hleft p₁, hleft p₂] at heq
  exact heq.symm

/-- Combining a matching `M_C` on a cycle `C ≃g cycleGraph n` (`3 ≤ n`) with an `F(H)`-disjoint
matching `M_H` on `H` yields an `F(C + uv + H)`-disjoint matching of size `M_C.card + M_H.card`.
-/
theorem disjoint_cycleIncidentEdgeSet_joinByEdge_of_matching {V₁ V₂ : Type*}
    {C : SimpleGraph V₁} {H : SimpleGraph V₂} {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (u : V₁) (v : V₂) {M_C : Finset (Sym2 V₁)} {M_H : Finset (Sym2 V₂)}
    (hMC : C.IsMatchingSet (M_C : Set (Sym2 V₁)))
    (hMH : H.IsMatchingSet (M_H : Set (Sym2 V₂)))
    (hdisjH : Disjoint (M_H : Set (Sym2 V₂)) (cycleIncidentEdgeSet H)) :
    ∃ M : Finset (Sym2 (V₁ ⊕ V₂)),
      (joinByEdge C H u v).IsMatchingSet (M : Set (Sym2 (V₁ ⊕ V₂))) ∧
        M.card = M_C.card + M_H.card ∧
        Disjoint (M : Set (Sym2 (V₁ ⊕ V₂))) (cycleIncidentEdgeSet (joinByEdge C H u v)) := by
  classical
  let e₁ := embJoinInl C H u v
  let e₂ := embJoinInr C H u v
  let M₁ := M_C.map (mapSym2Emb e₁.toEmbedding)
  let M₂ := M_H.map (mapSym2Emb e₂.toEmbedding)
  have hM₁ : (joinByEdge C H u v).IsMatchingSet (M₁ : Set _) := isMatchingSet_map_emb e₁ hMC
  have hM₂ : (joinByEdge C H u v).IsMatchingSet (M₂ : Set _) := isMatchingSet_map_emb e₂ hMH
  have hdisj₁₂ : ∀ f₁ ∈ M₁, ∀ f₂ ∈ M₂, ∀ x ∈ f₁, x ∉ f₂ := fun f₁ hf₁ f₂ hf₂ x hx₁ hx₂ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf₁
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf₂
    obtain ⟨_, _, h1⟩ := Sym2.mem_map.mp hx₁
    obtain ⟨_, _, h2⟩ := Sym2.mem_map.mp hx₂
    cases h1.trans h2.symm
  refine ⟨M₁ ∪ M₂, isMatchingSet_union_of_disjoint hM₁ hM₂ hdisj₁₂, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (disjoint_finset_sym2_of_verts hdisj₁₂),
      Finset.card_map, Finset.card_map]
  · rw [Set.disjoint_left]
    rintro f hfM hfF
    obtain ⟨hadj, γ, ⟨p, hpγ, hpf⟩, ⟨q, hqγ, hqf⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp hfF
    have hγ := (simpleCycleJoinByEdgeEquiv C H u v).symm_apply_apply γ
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hfM) with hf₁ | hf₂
    · obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf₁
      induction f' using Sym2.ind with | _ a b =>
      have hp_inl : ∃ a', p = .inl a' := by
        rcases Sym2.mem_iff.mp hpf with rfl | rfl <;> exact ⟨_, rfl⟩
      have hq_inl : ∃ b', q = .inl b' := by
        rcases Sym2.mem_iff.mp hqf with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨a', rfl⟩ := hp_inl
      obtain ⟨b', rfl⟩ := hq_inl
      rcases h_eq : simpleCycleJoinByEdgeEquiv C H u v γ with γ₁ | γ₂ <;> rw [h_eq] at hγ
      · rw [← hγ, simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hqγ
        have hsub : Subsingleton (SimpleCycle (cycleGraph n)) :=
          subsingleton_simpleCycle_cycleGraph hn
        have hγ₁_univ : ∀ w : V₁, w ∈ γ₁.vertSet := fun w ↦ by
          obtain ⟨i₀, c₀, hc₀⟩ := exists_isCycle_cycleGraph hn
          have hiso : mapSimpleCycleIso eC γ₁ = SimpleCycle.ofWalk c₀ hc₀ := hsub.elim _ _
          have hm := (mem_vertSet_mapSimpleCycleIso eC γ₁ (eC w)).mp
            (hiso ▸ (simpleCycle_cycleGraph_vertSet_eq_univ hn _).symm ▸ Set.mem_univ _)
          simpa using hm
        exact hqγ ⟨b', hγ₁_univ b', rfl⟩
      · rw [← hγ, simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hpγ
        obtain ⟨_, _, heq⟩ := hpγ; cases heq
    · obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf₂
      induction f' using Sym2.ind with | _ a b =>
      have hp_inr : ∃ a', p = .inr a' := by
        rcases Sym2.mem_iff.mp hpf with rfl | rfl <;> exact ⟨_, rfl⟩
      have hq_inr : ∃ b', q = .inr b' := by
        rcases Sym2.mem_iff.mp hqf with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨a', rfl⟩ := hp_inr
      obtain ⟨b', rfl⟩ := hq_inr
      rcases h_eq : simpleCycleJoinByEdgeEquiv C H u v γ with γ₁ | γ₂ <;> rw [h_eq] at hγ
      · rw [← hγ, simpleCycleJoinByEdgeEquiv_symm_inl, mem_vertSet_mapCycleJoinInl] at hpγ
        obtain ⟨_, _, heq⟩ := hpγ; cases heq
      · rw [← hγ, simpleCycleJoinByEdgeEquiv_symm_inr, mem_vertSet_mapCycleJoinInr] at hpγ hqγ
        obtain ⟨a'', ha'', haeq⟩ := hpγ
        obtain rfl := Sum.inr.inj haeq
        have ha'_mem : a' ∈ s(a, b) := by
          rcases Sym2.mem_iff.mp hpf with h | h
          · exact (Sum.inr.inj h) ▸ Sym2.mem_mk_left _ _
          · exact (Sum.inr.inj h) ▸ Sym2.mem_mk_right _ _
        have hb'_mem : b' ∈ s(a, b) := by
          rcases Sym2.mem_iff.mp hqf with h | h
          · exact (Sum.inr.inj h) ▸ Sym2.mem_mk_left _ _
          · exact (Sum.inr.inj h) ▸ Sym2.mem_mk_right _ _
        exact Set.disjoint_left.mp hdisjH hf' (mem_cycleIncidentEdgeSet_iff.mpr
          ⟨hMH.1 hf', γ₂, ⟨a', ha'', ha'_mem⟩,
            ⟨b', fun hb'' ↦ hqγ ⟨b', hb'', rfl⟩, hb'_mem⟩⟩)

end JoinByEdgeCycleStructure

/-! ### 2. Cycle-Edge-Disjoint Maximum Matching (`le:3.8`) -/

section Lemma38

/-- Under `PairwiseDisjointCycles G`, if a maximum matching `M` of `G` is disjoint from `F(G)`,
then `m(G) = m(G - O(G)) + ∑ C, m(C)`. -/
theorem maxMatchingSize_eq_add_sum_cycles_of_disjoint_cycleIncidentEdgeSet
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G)
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hcard : M.card = G.maxMatchingSize)
    (hdisjF : Disjoint (M : Set (Sym2 V)) (cycleIncidentEdgeSet G))
    [Fintype ((cycleVertSet G)ᶜ : Set V)] [Fintype (SimpleCycle G)]
    [∀ C : SimpleCycle G, Fintype C.vertSet] :
    G.maxMatchingSize =
      (G.induce (cycleVertSet G)ᶜ).maxMatchingSize +
        ∑ C : SimpleCycle G, (G.induce C.vertSet).maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · let M_nc := M.filter fun e ↦ ∀ v ∈ e, v ∉ cycleVertSet G
    let M_cyc : SimpleCycle G → Finset (Sym2 V) :=
      fun C ↦ M.filter fun e ↦ ∀ v ∈ e, v ∈ C.vertSet
    have hsplit : M ⊆ M_nc ∪ Finset.univ.biUnion M_cyc := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      by_cases ha : a ∈ cycleVertSet G
      · obtain ⟨C, haC⟩ := mem_cycleVertSet_iff.mp ha
        have hbC : b ∈ C.vertSet := by
          by_contra hb_not
          exact Set.disjoint_left.mp hdisjF he (mem_cycleIncidentEdgeSet_iff.mpr
            ⟨hM.1 he, C, ⟨a, haC, Sym2.mem_mk_left _ _⟩, ⟨b, hb_not, Sym2.mem_mk_right _ _⟩⟩)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨he, fun v hv ↦
            (Sym2.mem_iff.mp hv).elim (· ▸ haC) (· ▸ hbC)⟩⟩)
      · by_cases hb : b ∈ cycleVertSet G
        · obtain ⟨C, hbC⟩ := mem_cycleVertSet_iff.mp hb
          have haC : a ∈ C.vertSet := by
            by_contra ha_not
            exact Set.disjoint_left.mp hdisjF he (mem_cycleIncidentEdgeSet_iff.mpr
              ⟨hM.1 he, C, ⟨b, hbC, Sym2.mem_mk_right _ _⟩, ⟨a, ha_not, Sym2.mem_mk_left _ _⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨he, fun v hv ↦
              (Sym2.mem_iff.mp hv).elim (· ▸ haC) (· ▸ hbC)⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv ↦
            (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩)
    have hle_nc : M_nc.card ≤ (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
      card_le_maxMatchingSize_induce (cycleVertSet G)ᶜ (isMatchingSet_filter hM _)
        fun _ h v hv ↦ (Finset.mem_filter.mp h).2 v hv
    have hle_cyc : ∀ C : SimpleCycle G, (M_cyc C).card ≤ (G.induce C.vertSet).maxMatchingSize :=
      fun C ↦ card_le_maxMatchingSize_induce C.vertSet (isMatchingSet_filter hM _)
        fun _ h v hv ↦ (Finset.mem_filter.mp h).2 v hv
    have hcard_le : M.card ≤ M_nc.card + ∑ C : SimpleCycle G, (M_cyc C).card :=
      (Finset.card_le_card hsplit).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_le : ∑ C : SimpleCycle G, (M_cyc C).card ≤
        ∑ C : SimpleCycle G, (G.induce C.vertSet).maxMatchingSize :=
      Finset.sum_le_sum fun C _ ↦ hle_cyc C
    omega
  · obtain ⟨M₀, hM₀, hM₀_card, hM₀_in⟩ := exists_matching_induce_subset G (cycleVertSet G)ᶜ
    choose MC hMC_match hMC_card hMC_in using
      fun C : SimpleCycle G ↦ exists_matching_induce_subset G C.vertSet
    obtain ⟨hMtot, hMtot_card⟩ := isMatchingSet_union_biUnion_cycles hdisj M₀ MC hM₀
      (fun C ↦ ⟨hMC_match C, hMC_in C⟩) fun C _ he₁ _ he₂ v hv₁ hv₂ ↦
        hM₀_in _ he₁ v hv₁ (mem_cycleVertSet_iff.mpr ⟨C, hMC_in C _ he₂ v hv₂⟩)
    have hle := hMtot.card_le_maxMatchingSize
    rw [hMtot_card, hM₀_card] at hle
    exact (le_of_eq (by
      congr 1
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact (hMC_card C).symm)).trans hle

private lemma lemma_3_8_exists_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain), Fintype.card V ≤ m → IsPLowerOptimal φ →
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize ∧
      Disjoint (M : Set (Sym2 V)) (cycleIncidentEdgeSet G) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ φ hcard hopt
    classical
    by_cases hacyc : G.IsAcyclic
    · obtain ⟨M, hM, hM_card⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
      have hF_empty : cycleIncidentEdgeSet G = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun e he ↦ by
          obtain ⟨_, C, _, _⟩ := mem_cycleIncidentEdgeSet_iff.mp he
          obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
          exact hacyc c hc
      exact ⟨M, hM, hM_card, hF_empty ▸ Set.disjoint_left.mpr fun _ _ h ↦ h⟩
    · by_cases hConn : G.Connected
      · have hdisj := pairwiseDisjointCycles_of_isPLowerOptimal hopt
        rcases exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected
            hConn hdisj hacyc with ⟨x, hx⟩ | ⟨C, hC⟩ | ⟨C, ⟨eC⟩⟩
        · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
          have hx_out : x ∉ cycleVertSet G := fun hxc ↦ by
            obtain ⟨_, c, hc, hxs⟩ := mem_cycleVertSet_iff_exists_walk.mp hxc
            have h2 := two_le_degree_of_mem_cycle_support hc hxs
            have h1 := isPendant_iff.mp hx
            omega
          have hy_out : y ∉ cycleVertSet G := fun hyc ↦
            (lemma_3_4_c φ hyc (Or.inl hopt)).2 (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
          have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
          have hcard_H : Fintype.card ({x, y}ᶜ : Set V) < m := by
            have hlt : Fintype.card ({x, y}ᶜ : Set V) < Fintype.card V :=
              Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := x) (by rintro ⟨⟨z, hz⟩, hzx⟩; exact hz (hzx ▸ .inl rfl))
            omega
          have hopt_H := (lemma_3_5 φ hx hxy).1 hopt
          obtain ⟨M_H, hM_H, hM_H_card, hdisj_H⟩ :=
            ih (Fintype.card ({x, y}ᶜ : Set V)) hcard_H (unitGainInduce φ ({x, y}ᶜ : Set V))
              le_rfl ((isPLowerOptimal_congr_decidable _ _ _).mp hopt_H)
          let emb : G.induce ({x, y}ᶜ : Set V) ↪g G := Embedding.induce ({x, y}ᶜ : Set V)
          let M₁ := M_H.map (mapSym2Emb emb.toEmbedding)
          have hM₁ : G.IsMatchingSet (M₁ : Set _) := isMatchingSet_map_emb emb hM_H
          have hno_xy : ∀ e ∈ M₁, x ∉ e ∧ y ∉ e := fun e he ↦ by
            obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
            exact ⟨fun hx_e ↦ let ⟨z, _, hz⟩ := Sym2.mem_map.mp hx_e; z.2 (.inl hz),
              fun hy_e ↦ let ⟨z, _, hz⟩ := Sym2.mem_map.mp hy_e; z.2 (.inr hz)⟩
          have he_not : s(x, y) ∉ M₁ := fun hm ↦ (hno_xy _ hm).1 (Sym2.mem_mk_left _ _)
          let M := insert s(x, y) M₁
          have hM : G.IsMatchingSet (M : Set _) := by
            refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hm
              · exact hxy
              · exact hM₁.1 hm
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | h₁ <;>
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | h₂
              · exact absurd rfl hne
              · exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ (Sym2.mem_iff.mp hz₁).elim
                  (fun h ↦ (hno_xy e₂ h₂).1 (h ▸ hz₂)) (fun h ↦ (hno_xy e₂ h₂).2 (h ▸ hz₂))
              · exact Set.disjoint_right.mpr fun z hz₂ hz₁ ↦ (Sym2.mem_iff.mp hz₂).elim
                  (fun h ↦ (hno_xy e₁ h₁).1 (h ▸ hz₁)) (fun h ↦ (hno_xy e₁ h₁).2 (h ▸ hz₁))
              · exact hM₁.2 h₁ h₂ hne
          have hM_card : M.card = G.maxMatchingSize := by
            have h23 : G.maxMatchingSize =
                (G.induce ({x, y}ᶜ : Set V)).maxMatchingSize + 1 := by
              classical
              convert (lemma_2_3 hx hxy).2
            rw [Finset.card_insert_of_notMem he_not, Finset.card_map, hM_H_card, h23]
          refine ⟨M, hM, hM_card, Set.disjoint_left.mpr fun e heM heF ↦ ?_⟩
          obtain ⟨_, C, ⟨a, haC, hae⟩, ⟨b, hbC, hbe⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp heF
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp heM) with rfl | hm
          · rcases Sym2.mem_iff.mp hae with rfl | rfl
            · exact hx_out (mem_cycleVertSet_iff.mpr ⟨C, haC⟩)
            · exact hy_out (mem_cycleVertSet_iff.mpr ⟨C, haC⟩)
          · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hm
            obtain ⟨a', ha'_mem, ha'eq⟩ := Sym2.mem_map.mp hae
            obtain ⟨b', hb'_mem, hb'eq⟩ := Sym2.mem_map.mp hbe
            obtain ⟨u₀, c₀, hc₀, rfl⟩ := C.exists_ofWalk_eq
            have hsupp : ∀ w ∈ c₀.support, w ∈ ({x, y}ᶜ : Set V) := fun w hw hmem ↦ by
              have hw_cyc : w ∈ cycleVertSet G :=
                mem_cycleVertSet_iff.mpr ⟨_, (SimpleCycle.mem_vertSet_ofWalk_iff c₀ hc₀).mpr hw⟩
              rcases hmem with rfl | rfl
              · exact hx_out hw_cyc
              · exact hy_out hw_cyc
            let c' := c₀.induce ({x, y}ᶜ : Set V) hsupp
            have hc' : c'.IsCycle := .of_map (by rw [Walk.map_induce]; exact hc₀)
            let C' := SimpleCycle.ofWalk c' hc'
            have hC'_vert : ∀ z : ({x, y}ᶜ : Set V),
                z ∈ C'.vertSet ↔ z.1 ∈ (SimpleCycle.ofWalk c₀ hc₀).vertSet := fun z ↦ by
              rw [SimpleCycle.mem_vertSet_ofWalk_iff, SimpleCycle.mem_vertSet_ofWalk_iff]
              constructor
              · intro hz
                have hmap : z.1 ∈ (c'.map (Embedding.induce ({x, y}ᶜ : Set V)).toHom).support := by
                  rw [Walk.support_map, List.mem_map]
                  exact ⟨z, hz, rfl⟩
                rwa [Walk.map_induce] at hmap
              · intro hz
                have hmap : z.1 ∈ (c'.map (Embedding.induce ({x, y}ᶜ : Set V)).toHom).support := by
                  rwa [Walk.map_induce]
                rw [Walk.support_map, List.mem_map] at hmap
                obtain ⟨z', hz', hzeq⟩ := hmap
                exact Subtype.ext hzeq ▸ hz'
            exact Set.disjoint_left.mp hdisj_H he' (mem_cycleIncidentEdgeSet_iff.mpr
              ⟨hM_H.1 he', C', ⟨a', (hC'_vert a').mpr ((show (a' : V) = a from ha'eq) ▸ haC),
                ha'_mem⟩, ⟨b', fun hb' ↦ hbC ((show (b' : V) = b from hb'eq) ▸
                  (hC'_vert b').mp hb'), hb'_mem⟩⟩)
        · obtain ⟨u, v, z, iso, hpb⟩ := iso_joinByEdge_of_isPendantCycle φ hC
          let C_G := G.induce C.vertSet
          let H_G := G.induce (C.vertSetᶜ : Set V)
          have hopt_J : IsPLowerOptimal (joinByEdgeGain (unitGainInduce φ C.vertSet)
              (unitGainInduce φ (C.vertSetᶜ : Set V)) u v z) :=
            hpb ▸ (isPLowerOptimal_pullback_iso_iff iso φ).mpr hopt
          obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce (isPendantCycle_iff.mp hC).1
          have hopt_H := lemma_3_7_e C.three_le_length eC.symm (unitGainInduce φ C.vertSet)
            (unitGainInduce φ (C.vertSetᶜ : Set V)) u v z hopt_J
          have hcard_H : Fintype.card (C.vertSetᶜ : Set V) < m := by
            have hlt : Fintype.card (C.vertSetᶜ : Set V) < Fintype.card V :=
              Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := u.1) (by rintro ⟨w, hwu⟩; exact w.2 (hwu ▸ u.2))
            omega
          obtain ⟨M_H, hM_H, hM_H_card, hdisj_H⟩ :=
            ih (Fintype.card (C.vertSetᶜ : Set V)) hcard_H
              (unitGainInduce φ (C.vertSetᶜ : Set V)) le_rfl
              ((isPLowerOptimal_congr_decidable _ _ _).mp hopt_H)
          obtain ⟨M_C, hM_C, hM_C_card⟩ := C_G.exists_isMatchingSet_card_eq_maxMatchingSize
          obtain ⟨M_J, hM_J, hM_J_card, hdisj_J⟩ :=
            disjoint_cycleIncidentEdgeSet_joinByEdge_of_matching C.three_le_length eC.symm u v
              hM_C hM_H hdisj_H
          have heven : Even C.length :=
            even_length_of_cycleType_eq_typeA (cycleType_eq_typeA_of_isPLowerOptimal hopt C)
          have h22 : (joinByEdge C_G H_G u v).maxMatchingSize =
              C_G.maxMatchingSize + H_G.maxMatchingSize :=
            lemma_2_2 C_G H_G u v C.three_le_length heven ⟨eC.symm⟩
          have hM_J_max : M_J.card = (joinByEdge C_G H_G u v).maxMatchingSize := by
            rw [hM_J_card, hM_C_card, hM_H_card, h22]
          exact (exists_maxMatching_disjoint_cycleIncidentEdgeSet_iso_iff iso).mp
            ⟨M_J, hM_J, hM_J_max, hdisj_J⟩
        · obtain ⟨M, hM, hM_card⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
          have hF_empty : cycleIncidentEdgeSet G = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            fun e he ↦ by
              obtain ⟨_, γ, _, ⟨q, hqγ, _⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp he
              have hγ_univ : ∀ w : V, w ∈ γ.vertSet := fun w ↦ by
                have hm := (mem_vertSet_mapSimpleCycleIso eC γ (eC w)).mp
                  ((simpleCycle_cycleGraph_vertSet_eq_univ C.three_le_length _).symm ▸
                    Set.mem_univ _)
                simpa using hm
              exact hqγ (hγ_univ q)
          exact ⟨M, hM, hM_card, hF_empty ▸ Set.disjoint_left.mpr fun _ _ h ↦ h⟩
      · by_cases hneV : Nonempty V
        · obtain ⟨S, _, _, iso, hS_lt, hSc_lt, hpb⟩ :=
            exists_compl_sum_iso_of_not_connected hConn φ
          have hopt_sum : IsPLowerOptimal (unitGainSum (unitGainInduce φ S)
              (unitGainInduce φ (Sᶜ : Set V))) :=
            hpb ▸ (isPLowerOptimal_pullback_iso_iff iso φ).mpr hopt
          obtain ⟨hopt1, hopt2⟩ := (isPLowerOptimal_unitGainSum_iff _ _).mp hopt_sum
          obtain ⟨M₁, hM₁, hM₁_card, hdisj₁⟩ :=
            ih (Fintype.card S) (by omega) (unitGainInduce φ S) le_rfl hopt1
          obtain ⟨M₂, hM₂, hM₂_card, hdisj₂⟩ :=
            ih (Fintype.card (Sᶜ : Set V)) (by omega) (unitGainInduce φ (Sᶜ : Set V)) le_rfl hopt2
          let G₁ := G.induce S
          let G₂ := G.induce (Sᶜ : Set V)
          let e₁ : G₁ ↪g (G₁ ⊕g G₂) := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
          let e₂ : G₂ ↪g (G₁ ⊕g G₂) := ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩
          let M₁' := M₁.map (mapSym2Emb e₁.toEmbedding)
          let M₂' := M₂.map (mapSym2Emb e₂.toEmbedding)
          have hM₁' : (G₁ ⊕g G₂).IsMatchingSet (M₁' : Set _) :=
            isMatchingSet_map_emb e₁ hM₁
          have hM₂' : (G₁ ⊕g G₂).IsMatchingSet (M₂' : Set _) :=
            isMatchingSet_map_emb e₂ hM₂
          have hdisj₁₂ : ∀ f₁ ∈ M₁', ∀ f₂ ∈ M₂', ∀ x ∈ f₁, x ∉ f₂ :=
            fun f₁ hf₁ f₂ hf₂ x hx₁ hx₂ ↦ by
              obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf₁
              obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf₂
              obtain ⟨_, _, h1⟩ := Sym2.mem_map.mp hx₁
              obtain ⟨_, _, h2⟩ := Sym2.mem_map.mp hx₂
              cases h1.trans h2.symm
          have hM_sum : (G₁ ⊕g G₂).IsMatchingSet ((M₁' ∪ M₂' : Finset _) : Set _) :=
            isMatchingSet_union_of_disjoint hM₁' hM₂' hdisj₁₂
          have hM_sum_card : (M₁' ∪ M₂').card = (G₁ ⊕g G₂).maxMatchingSize := by
            rw [Finset.card_union_of_disjoint (disjoint_finset_sym2_of_verts hdisj₁₂),
              Finset.card_map, Finset.card_map, hM₁_card, hM₂_card, maxMatchingSize_sum]
          have hM_sum_disj : Disjoint ((M₁' ∪ M₂' : Finset _) : Set _)
              (cycleIncidentEdgeSet (G₁ ⊕g G₂)) := by
            rw [Set.disjoint_left]
            rintro f hfM hfF
            obtain ⟨_, γ, ⟨p, hpγ, hpf⟩, ⟨q, hqγ, hqf⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp hfF
            have hγ := (simpleCycleSumEquiv G₁ G₂).symm_apply_apply γ
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hfM) with hf₁ | hf₂
            · obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf₁
              induction f' using Sym2.ind with | _ a b =>
              have hp_inl : ∃ a', p = .inl a' :=
                (Sym2.mem_iff.mp hpf).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)
              have hq_inl : ∃ b', q = .inl b' :=
                (Sym2.mem_iff.mp hqf).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)
              obtain ⟨a', rfl⟩ := hp_inl; obtain ⟨b', rfl⟩ := hq_inl
              rcases h_eq : simpleCycleSumEquiv G₁ G₂ γ with γ₁ | γ₂ <;> rw [h_eq] at hγ
              · rw [← hγ, mem_vertSet_simpleCycleSumEquiv_symm_inl] at hpγ hqγ
                obtain ⟨a'', ha'', haeq⟩ := hpγ
                obtain rfl := Sum.inl.inj haeq
                have ha' : a' ∈ s(a, b) := (Sym2.mem_iff.mp hpf).elim
                  (fun h ↦ Sum.inl.inj h ▸ Sym2.mem_mk_left _ _)
                  (fun h ↦ Sum.inl.inj h ▸ Sym2.mem_mk_right _ _)
                have hb' : b' ∈ s(a, b) := (Sym2.mem_iff.mp hqf).elim
                  (fun h ↦ Sum.inl.inj h ▸ Sym2.mem_mk_left _ _)
                  (fun h ↦ Sum.inl.inj h ▸ Sym2.mem_mk_right _ _)
                exact Set.disjoint_left.mp hdisj₁ hf' (mem_cycleIncidentEdgeSet_iff.mpr
                  ⟨hM₁.1 hf', γ₁, ⟨a', ha'', ha'⟩, ⟨b', fun hb'' ↦ hqγ ⟨b', hb'', rfl⟩, hb'⟩⟩)
              · rw [← hγ, mem_vertSet_simpleCycleSumEquiv_symm_inr] at hpγ
                obtain ⟨_, _, heq⟩ := hpγ; cases heq
            · obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf₂
              induction f' using Sym2.ind with | _ a b =>
              have hp_inr : ∃ a', p = .inr a' :=
                (Sym2.mem_iff.mp hpf).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)
              have hq_inr : ∃ b', q = .inr b' :=
                (Sym2.mem_iff.mp hqf).elim (· ▸ ⟨_, rfl⟩) (· ▸ ⟨_, rfl⟩)
              obtain ⟨a', rfl⟩ := hp_inr; obtain ⟨b', rfl⟩ := hq_inr
              rcases h_eq : simpleCycleSumEquiv G₁ G₂ γ with γ₁ | γ₂ <;> rw [h_eq] at hγ
              · rw [← hγ, mem_vertSet_simpleCycleSumEquiv_symm_inl] at hpγ
                obtain ⟨_, _, heq⟩ := hpγ; cases heq
              · rw [← hγ, mem_vertSet_simpleCycleSumEquiv_symm_inr] at hpγ hqγ
                obtain ⟨a'', ha'', haeq⟩ := hpγ
                obtain rfl := Sum.inr.inj haeq
                have ha' : a' ∈ s(a, b) := (Sym2.mem_iff.mp hpf).elim
                  (fun h ↦ Sum.inr.inj h ▸ Sym2.mem_mk_left _ _)
                  (fun h ↦ Sum.inr.inj h ▸ Sym2.mem_mk_right _ _)
                have hb' : b' ∈ s(a, b) := (Sym2.mem_iff.mp hqf).elim
                  (fun h ↦ Sum.inr.inj h ▸ Sym2.mem_mk_left _ _)
                  (fun h ↦ Sum.inr.inj h ▸ Sym2.mem_mk_right _ _)
                exact Set.disjoint_left.mp hdisj₂ hf' (mem_cycleIncidentEdgeSet_iff.mpr
                  ⟨hM₂.1 hf', γ₂, ⟨a', ha'', ha'⟩, ⟨b', fun hb'' ↦ hqγ ⟨b', hb'', rfl⟩, hb'⟩⟩)
          exact (exists_maxMatching_disjoint_cycleIncidentEdgeSet_iso_iff iso).mp
            ⟨M₁' ∪ M₂', hM_sum, hM_sum_card, hM_sum_disj⟩
        · have _ : IsEmpty V := not_nonempty_iff.mp hneV
          refine ⟨∅, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
              fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, ?_,
            Set.disjoint_left.mpr fun _ h _ ↦ Finset.notMem_empty _ (Finset.mem_coe.mp h)⟩
          symm
          obtain ⟨M₀, hM₀, hc₀⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
          rw [← hc₀]
          exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ by
            induction e using Sym2.ind with | _ a _ => exact isEmptyElim a)

/-- **Lemma 3.8**: if a finite complex unit gain graph `G^φ` is `p`-lower
optimal (generalizing Lu–Wu by not requiring `G.Connected`), then `G` has a maximum matching
disjoint from the cycle-incident edge set `F(G)`, and `m(G) = m(G - O(G)) + ∑ C, m(C)`. -/
theorem lemma_3_8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (hopt : IsPLowerOptimal φ)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] [Fintype (SimpleCycle G)]
    [∀ C : SimpleCycle G, Fintype C.vertSet] :
    (∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 V)) (cycleIncidentEdgeSet G)) ∧
      G.maxMatchingSize =
        (G.induce (cycleVertSet G)ᶜ).maxMatchingSize +
          ∑ C : SimpleCycle G, (G.induce C.vertSet).maxMatchingSize := by
  obtain ⟨M, hM, hcard, hdisjF⟩ := lemma_3_8_exists_aux (Fintype.card V) φ le_rfl hopt
  exact ⟨⟨M, hM, hcard, hdisjF⟩,
    maxMatchingSize_eq_add_sum_cycles_of_disjoint_cycleIncidentEdgeSet
      (pairwiseDisjointCycles_of_isPLowerOptimal hopt) hM hcard hdisjF⟩

end Lemma38

end Papers.arxiv_2108_01443
