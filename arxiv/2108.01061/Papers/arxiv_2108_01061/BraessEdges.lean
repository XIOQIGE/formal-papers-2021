module

/- Source paper attribution (adapted work):
Authors: Nolan Faught, Mark Kempton, Adam Knudson.
Title: A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges.
Source: arXiv:2108.01061v1 (dated 2021-08-02), https://arxiv.org/abs/2108.01061v1.
Copyright (c) 2021 Nolan Faught, Mark Kempton, Adam Knudson.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty
  (CC BY 4.0 Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated adapted work modified from the
  original preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.ElectricalNetwork.OneSum

import Papers.arxiv_2108_01061.OneSeparation

/-!
# Braess Edges, Braess Sets, and 1-Separation Edge-Addition Formulas

Formalization of the Section 4 preamble on Braess edges and Braess sets from Faught, Kempton, and
Knudson, *A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges*
(`arXiv:2108.01061v1`, dated 2021-08-02).

## Main declarations

- **Braess sets and Braess edges**:
  `Papers.arxiv_2108_01061.IsBraessSet`, `Papers.arxiv_2108_01061.IsBraessEdge`,
  `Papers.arxiv_2108_01061.isBraessSet_def`, `Papers.arxiv_2108_01061.isBraessEdge_def`,
  `Papers.arxiv_2108_01061.isBraessEdge_iff`, `Papers.arxiv_2108_01061.isBraessSet_singleton`,
  `Papers.arxiv_2108_01061.isBraessSet_empty`, `Papers.arxiv_2108_01061.IsBraessSet.nonEdges`,
  `Papers.arxiv_2108_01061.IsBraessSet.kemenyConstant_lt`,
  `Papers.arxiv_2108_01061.IsBraessSet.nonempty`,
  `Papers.arxiv_2108_01061.IsBraessEdge.notMem_edgeSet`,
  `Papers.arxiv_2108_01061.IsBraessEdge.not_isDiag`,
  `Papers.arxiv_2108_01061.IsBraessEdge.kemenyConstant_lt`,
  `Papers.arxiv_2108_01061.Iso.supFromEdgeSet`, `Papers.arxiv_2108_01061.Iso.isBraessSet_iff`,
  `Papers.arxiv_2108_01061.IsBraessSet.map_iso`, `Papers.arxiv_2108_01061.Iso.isBraessEdge_iff`,
  `Papers.arxiv_2108_01061.IsBraessEdge.map_iso`.
- **1-sum edge-addition bridges**:
  `Papers.arxiv_2108_01061.connected_sup_fromEdgeSet`,
  `Papers.arxiv_2108_01061.card_edgeFinset_sup_fromEdgeSet`,
  `Papers.arxiv_2108_01061.oneSum_sup_fromEdgeSet_inr`.
- **Kemeny difference and Braess-set sufficient condition**:
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum_sub`,
  `Papers.arxiv_2108_01061.kemenyConstant_oneSum_sup_sub`,
  `Papers.arxiv_2108_01061.isBraessSet_oneSum_of_pos`.
- **Non-closure counterexample on `P₇`**:
  `Papers.arxiv_2108_01061.pathGraph_seven_braessSet_witness`.
- **Universal Braess realizability via `Kₙ ⊕ Pₙ`**:
  `Papers.arxiv_2108_01061.completeOneSumPath`, `Papers.arxiv_2108_01061.completeOneSumPath_def`,
  `Papers.arxiv_2108_01061.instDecidableRelCompleteOneSumPathAdj`,
  `Papers.arxiv_2108_01061.completeOneSumPathAttach`,
  `Papers.arxiv_2108_01061.completeOneSumPathAttach_def`,
  `Papers.arxiv_2108_01061.connected_completeOneSumPath`,
  `Papers.arxiv_2108_01061.card_edgeFinset_completeOneSumPath`,
  `Papers.arxiv_2108_01061.moment_completeOneSumPath`,
  `Papers.arxiv_2108_01061.kemenyConstant_completeOneSumPath`,
  `Papers.arxiv_2108_01061.moment_sub_kemenyConstant_completeOneSumPath`,
  `Papers.arxiv_2108_01061.eventually_isBraessEdge_completeOneSumPath`,
  `Papers.arxiv_2108_01061.exists_oneSum_forall_isBraessEdge`.

## Source correspondence

* `main.tex` (lines 893–984):
  - §4 preamble (`893–984`):
    - Definition 4.1 (`900–908`) — `Papers.arxiv_2108_01061.IsBraessSet`,
      `Papers.arxiv_2108_01061.IsBraessEdge`.
    - `thm:kemdiff` (`917–940`) — `Papers.arxiv_2108_01061.kemenyConstant_oneSum_sub`,
      `Papers.arxiv_2108_01061.kemenyConstant_oneSum_sup_sub`.
    - `cor:braessset` (`941–947`) — `Papers.arxiv_2108_01061.isBraessSet_oneSum_of_pos`.
    - `P₇` non-closure example (`949–952`) —
      `Papers.arxiv_2108_01061.pathGraph_seven_braessSet_witness`.
    - `cor:allbraess` (`959–979`) — `Papers.arxiv_2108_01061.completeOneSumPath`,
      `Papers.arxiv_2108_01061.completeOneSumPathAttach`,
      `Papers.arxiv_2108_01061.card_edgeFinset_completeOneSumPath`,
      `Papers.arxiv_2108_01061.moment_completeOneSumPath`,
      `Papers.arxiv_2108_01061.kemenyConstant_completeOneSumPath`,
      `Papers.arxiv_2108_01061.moment_sub_kemenyConstant_completeOneSumPath`,
      `Papers.arxiv_2108_01061.eventually_isBraessEdge_completeOneSumPath`,
      `Papers.arxiv_2108_01061.exists_oneSum_forall_isBraessEdge`.
-/

@[expose] public section

namespace Papers.arxiv_2108_01061

open SimpleGraph

/-! ### 1. Braess Sets, Braess Edges, and Graph Bridges -/

section BraessDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A set `L` of non-edges of a finite simple graph `G` is a **Braess set** if every element of
`L` is a non-diagonal pair absent from `G.edgeSet` and adding `L` strictly increases `K(G)`. -/
def IsBraessSet (L : Set (Sym2 V)) : Prop :=
  (∀ e ∈ L, e ∉ G.edgeSet ∧ ¬ e.IsDiag) ∧
    G.kemenyConstant < (G ⊔ fromEdgeSet L).kemenyConstant

/-- A non-edge `e` of `G` is a **Braess edge** if `{e}` is a Braess set in `G`. -/
def IsBraessEdge (e : Sym2 V) : Prop :=
  IsBraessSet G {e}

/-- Definitional expansion of `Papers.arxiv_2108_01061.IsBraessSet`. -/
theorem isBraessSet_def (L : Set (Sym2 V)) :
    IsBraessSet G L ↔
      (∀ e ∈ L, e ∉ G.edgeSet ∧ ¬ e.IsDiag) ∧
        G.kemenyConstant < (G ⊔ fromEdgeSet L).kemenyConstant :=
  Iff.rfl

/-- Definitional expansion of `Papers.arxiv_2108_01061.IsBraessEdge`. -/
theorem isBraessEdge_def (e : Sym2 V) : IsBraessEdge G e ↔ IsBraessSet G {e} :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2108_01061.IsBraessEdge` in terms of non-edge membership and
strict increase of Kemeny's constant. -/
theorem isBraessEdge_iff (e : Sym2 V) :
    IsBraessEdge G e ↔
      (e ∉ G.edgeSet ∧ ¬ e.IsDiag) ∧
        G.kemenyConstant < (G ⊔ fromEdgeSet {e}).kemenyConstant := by
  rw [isBraessEdge_def, isBraessSet_def]
  simp

@[scoped simp]
theorem isBraessSet_singleton (e : Sym2 V) : IsBraessSet G {e} ↔ IsBraessEdge G e :=
  Iff.rfl

@[scoped simp]
theorem isBraessSet_empty : ¬ IsBraessSet G ∅ := by
  rw [isBraessSet_def, fromEdgeSet_empty, sup_bot_eq]
  exact fun h ↦ lt_irrefl _ h.2

variable {G}

/-- Every element of a Braess set is a non-diagonal non-edge of `G`. -/
theorem IsBraessSet.nonEdges {L : Set (Sym2 V)} (hL : IsBraessSet G L) :
    ∀ e ∈ L, e ∉ G.edgeSet ∧ ¬ e.IsDiag :=
  hL.1

/-- Adding a Braess set strictly increases Kemeny's constant. -/
theorem IsBraessSet.kemenyConstant_lt {L : Set (Sym2 V)} (hL : IsBraessSet G L) :
    G.kemenyConstant < (G ⊔ fromEdgeSet L).kemenyConstant :=
  hL.2

/-- Every Braess set is nonempty. -/
theorem IsBraessSet.nonempty {L : Set (Sym2 V)} (hL : IsBraessSet G L) : L.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact isBraessSet_empty G hL

/-- A Braess edge does not belong to `G.edgeSet`. -/
theorem IsBraessEdge.notMem_edgeSet {e : Sym2 V} (he : IsBraessEdge G e) : e ∉ G.edgeSet :=
  (he.nonEdges e rfl).1

/-- A Braess edge is non-diagonal. -/
theorem IsBraessEdge.not_isDiag {e : Sym2 V} (he : IsBraessEdge G e) : ¬ e.IsDiag :=
  (he.nonEdges e rfl).2

/-- Adding a Braess edge strictly increases Kemeny's constant. -/
theorem IsBraessEdge.kemenyConstant_lt {e : Sym2 V} (he : IsBraessEdge G e) :
    G.kemenyConstant < (G ⊔ fromEdgeSet {e}).kemenyConstant :=
  he.2

end BraessDefs

section GraphAddBridges

/-- Adding edges to a connected graph preserves connectedness. -/
theorem connected_sup_fromEdgeSet {V : Type*} {G : SimpleGraph V} (L : Set (Sym2 V))
    (hG : G.Connected) : (G ⊔ fromEdgeSet L).Connected :=
  hG.mono le_sup_left

/-- Adding a finite set `L` of non-diagonal non-edges to `G` increases the edge count by
`L.card`. -/
theorem card_edgeFinset_sup_fromEdgeSet {V : Type*} (G : SimpleGraph V) (L : Finset (Sym2 V))
    [Fintype G.edgeSet] [Fintype (G ⊔ fromEdgeSet (L : Set (Sym2 V))).edgeSet]
    (hL : ∀ e ∈ L, e ∉ G.edgeSet ∧ ¬ e.IsDiag) :
    (G ⊔ fromEdgeSet (L : Set (Sym2 V))).edgeFinset.card = G.edgeFinset.card + L.card := by
  classical
  have hdiag : Disjoint (L : Set (Sym2 V)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun e he hmem ↦ (hL e he).2 (Sym2.mem_diagSet.mp hmem)
  have hdisj : Disjoint G.edgeSet (L : Set (Sym2 V)) :=
    Set.disjoint_left.mpr fun e heG heL ↦ (hL e heL).1 heG
  have hedge : (G ⊔ fromEdgeSet (L : Set (Sym2 V))).edgeSet =
      G.edgeSet ∪ (L : Set (Sym2 V)) := by
    rw [edgeSet_sup, edgeSet_fromEdgeSet, hdiag.sdiff_eq_left]
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, hedge,
    Set.ncard_union_eq hdisj (Set.toFinite G.edgeSet) L.finite_toSet,
    ← Set.fintypeCard_eq_ncard, ← edgeFinset_card, Set.ncard_coe_finset]

private lemma Iso.connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨φ hG.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨w⟩ := hG.preconnected (φ.symm x) (φ.symm y)
  exact ⟨(w.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y)⟩

private lemma sym2_map_mem_image_iff {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (L : Set (Sym2 V)) (x y : V) :
    s(f x, f y) ∈ Sym2.map f '' L ↔ s(x, y) ∈ L := by
  refine ⟨?_, fun h ↦ ⟨s(x, y), h, rfl⟩⟩
  rintro ⟨e, he, hmk⟩
  have hmap : Sym2.map f e = Sym2.map f s(x, y) := hmk
  rwa [(Sym2.map.injective hf) hmap] at he

/-- A graph isomorphism `φ : G ≃g H` lifts to an isomorphism between `G ⊔ fromEdgeSet L` and
`H ⊔ fromEdgeSet (Sym2.map φ '' L)`. -/
def Iso.supFromEdgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (L : Set (Sym2 V)) : G ⊔ fromEdgeSet L ≃g H ⊔ fromEdgeSet (Sym2.map φ '' L) where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    simp only [sup_adj, fromEdgeSet_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff,
      sym2_map_mem_image_iff φ.injective, φ.injective.ne_iff]

@[scoped simp]
theorem Iso.supFromEdgeSet_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (L : Set (Sym2 V)) (x : V) :
    Iso.supFromEdgeSet φ L x = φ x := rfl

@[scoped simp]
theorem Iso.supFromEdgeSet_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (L : Set (Sym2 V)) (y : W) :
    (Iso.supFromEdgeSet φ L).symm y = φ.symm y := rfl

private lemma nonEdges_image_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (L : Set (Sym2 V)) :
    (∀ e' ∈ Sym2.map φ '' L, e' ∉ H.edgeSet ∧ ¬ e'.IsDiag) ↔
      ∀ e ∈ L, e ∉ G.edgeSet ∧ ¬ e.IsDiag := by
  refine ⟨fun h e he ↦ ?_, fun h e' he' ↦ ?_⟩
  · have h' := h (Sym2.map φ e) ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      simpa [mem_edgeSet, φ.map_rel_iff, Sym2.mk_isDiag_iff, φ.injective.eq_iff] using h'
  · obtain ⟨e, he, rfl⟩ := he'
    have h' := h e he
    induction e using Sym2.ind with
    | _ x y =>
      simpa [mem_edgeSet, φ.map_rel_iff, Sym2.mk_isDiag_iff, φ.injective.eq_iff] using h'

/-- Invariance of `IsBraessSet` under graph isomorphism on connected graphs. -/
theorem Iso.isBraessSet_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (hG : G.Connected) (L : Set (Sym2 V)) :
    IsBraessSet H (Sym2.map φ '' L) ↔ IsBraessSet G L := by
  rw [isBraessSet_def, isBraessSet_def, nonEdges_image_iso_iff]
  have hK : H.kemenyConstant = G.kemenyConstant := Iso.kemenyConstant_eq φ hG
  have hKsup : (H ⊔ fromEdgeSet (Sym2.map φ '' L)).kemenyConstant =
      (G ⊔ fromEdgeSet L).kemenyConstant :=
    Iso.kemenyConstant_eq (Iso.supFromEdgeSet φ L) (connected_sup_fromEdgeSet L hG)
  rw [hK, hKsup]

/-- Transport of a Braess set along a graph isomorphism on connected graphs. -/
theorem IsBraessSet.map_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {L : Set (Sym2 V)} (hL : IsBraessSet G L) (φ : G ≃g H)
    (hG : G.Connected) : IsBraessSet H (Sym2.map φ '' L) :=
  (Iso.isBraessSet_iff φ hG L).mpr hL

/-- Invariance of `IsBraessEdge` under graph isomorphism on connected graphs. -/
theorem Iso.isBraessEdge_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (hG : G.Connected) (e : Sym2 V) :
    IsBraessEdge H (Sym2.map φ e) ↔ IsBraessEdge G e := by
  rw [isBraessEdge_def, isBraessEdge_def, ← Set.image_singleton]
  exact Iso.isBraessSet_iff φ hG {e}

/-- Transport of a Braess edge along a graph isomorphism on connected graphs. -/
theorem IsBraessEdge.map_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {e : Sym2 V} (he : IsBraessEdge G e) (φ : G ≃g H)
    (hG : G.Connected) : IsBraessEdge H (Sym2.map φ e) :=
  (Iso.isBraessEdge_iff φ hG e).mpr he

end GraphAddBridges

/-! ### 2. 1-Sum Edge-Addition Bridges -/

section OneSumAddBridges

/-- Adding edges `L` on the right summand of `G₁.oneSum G₂ v₁ v₂` equals taking the 1-sum of
`G₁` with `G₂ ⊔ fromEdgeSet L`. -/
theorem oneSum_sup_fromEdgeSet_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (L : Set (Sym2 V₂)) :
    (G₁.oneSum G₂ v₁ v₂) ⊔ fromEdgeSet (Sym2.map (oneSumInr v₁ v₂) '' L) =
      G₁.oneSum (G₂ ⊔ fromEdgeSet L) v₁ v₂ := by
  ext x y
  simp only [sup_adj, fromEdgeSet_adj, oneSum_adj]
  constructor
  · rintro ((⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩) | ⟨⟨e, heL, hmk⟩, hne⟩)
    · exact Or.inl ⟨a₁, a₂, rfl, rfl, ha⟩
    · exact Or.inr ⟨b₁, b₂, rfl, rfl, Or.inl hb⟩
    · induction e using Sym2.ind with
      | _ b₁ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmk
        rcases hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨b₁, b₂, rfl, rfl, Or.inr ⟨heL, fun h ↦ hne (by subst h; rfl)⟩⟩
        · rw [Sym2.eq_swap] at heL
          exact Or.inr ⟨b₂, b₁, rfl, rfl, Or.inr ⟨heL, fun h ↦ hne (by subst h; rfl)⟩⟩
  · rintro (⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb | ⟨hbL, hne⟩⟩)
    · exact Or.inl (Or.inl ⟨a₁, a₂, rfl, rfl, ha⟩)
    · exact Or.inl (Or.inr ⟨b₁, b₂, rfl, rfl, hb⟩)
    · exact Or.inr ⟨⟨s(b₁, b₂), hbL, rfl⟩, fun h ↦ hne (oneSumInr_inj.mp h)⟩

private lemma nonEdges_oneSumInr_of_nonEdges {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) {L : Set (Sym2 V₂)}
    (hL : ∀ e ∈ L, e ∉ G₂.edgeSet ∧ ¬ e.IsDiag) :
    ∀ e' ∈ Sym2.map (oneSumInr v₁ v₂) '' L,
      e' ∉ (G₁.oneSum G₂ v₁ v₂).edgeSet ∧ ¬ e'.IsDiag := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨he_mem, he_diag⟩ := hL e he
  induction e using Sym2.ind with
  | _ b₁ b₂ =>
    refine ⟨?_, ?_⟩
    · simpa [mem_edgeSet, oneSumInr_adj_iff] using he_mem
    · simpa [Sym2.mk_isDiag_iff, oneSumInr_inj] using he_diag

end OneSumAddBridges

/-! ### 3. Kemeny Difference Formula and Braess-Set Criterion -/

section KemenyDifference

private lemma card_edgeFinset_eq_ncard_local {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- Exact Kemeny-constant difference `K(G₁ ⊕ (G₂ ⊔ L)) - K(G₁ ⊕ G₂)` when a set `L` of
non-diagonal non-edges is added inside the right summand `G₂`. -/
theorem kemenyConstant_oneSum_sub {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (L : Finset (Sym2 V₂)) [Fintype (OneSumVertex V₁ V₂ v₂)]
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hm : 0 < G₁.edgeFinset.card + G₂.edgeFinset.card)
    (hL : ∀ e ∈ L, e ∉ G₂.edgeSet ∧ ¬ e.IsDiag) :
    (G₁.oneSum (G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))) v₁ v₂).kemenyConstant -
        (G₁.oneSum G₂ v₁ v₂).kemenyConstant =
      ((L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant)) /
          (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
            ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) +
        (((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) *
              (G₁.edgeFinset.card : ℝ) ^ 2 +
            ((((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) +
                  ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant)) *
                (G₂.edgeFinset.card : ℝ) +
              ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.moment v₂) *
                (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
            ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant) *
              ((G₂.edgeFinset.card : ℝ) ^ 2 + (L.card : ℝ) * (G₂.edgeFinset.card : ℝ))) /
          (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
            ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) := by
  classical
  let G₂' := G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))
  let _ : Fintype G₂'.edgeSet := Fintype.ofFinite G₂'.edgeSet
  have hG₂' : G₂'.Connected := connected_sup_fromEdgeSet _ hG₂
  have hm₂' : G₂'.edgeFinset.card = G₂.edgeFinset.card + L.card :=
    card_edgeFinset_sup_fromEdgeSet G₂ L hL
  have hm' : 0 < G₁.edgeFinset.card + G₂'.edgeFinset.card := by omega
  have hK := kemenyConstant_oneSum G₁ G₂ v₁ v₂ hG₁ hG₂ hm
  have hK' := kemenyConstant_oneSum G₁ G₂' v₁ v₂ hG₁ hG₂' hm'
  have hm₂'_real : (G₂'.edgeFinset.card : ℝ) = (G₂.edgeFinset.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast hm₂'
  rw [hK', hK, hm₂'_real]
  have hm_pos : (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  have hml_pos :
      (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ) := by
    positivity
  have hsum_pos :
      (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + ((G₂.edgeFinset.card : ℝ) + (L.card : ℝ)) := by
    linarith
  field_simp [hm_pos.ne', hml_pos.ne', hsum_pos.ne']
  ring

/-- Direct edge-addition form of `kemenyConstant_oneSum_sub` on
`(G₁.oneSum G₂ v₁ v₂) ⊔ fromEdgeSet (Sym2.map (oneSumInr v₁ v₂) '' (L : Set (Sym2 V₂)))`. -/
theorem kemenyConstant_oneSum_sup_sub {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (L : Finset (Sym2 V₂)) [Fintype (OneSumVertex V₁ V₂ v₂)]
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hm : 0 < G₁.edgeFinset.card + G₂.edgeFinset.card)
    (hL : ∀ e ∈ L, e ∉ G₂.edgeSet ∧ ¬ e.IsDiag) :
    ((G₁.oneSum G₂ v₁ v₂) ⊔
          fromEdgeSet (Sym2.map (oneSumInr v₁ v₂) '' (L : Set (Sym2 V₂)))).kemenyConstant -
        (G₁.oneSum G₂ v₁ v₂).kemenyConstant =
      ((L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant)) /
          (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
            ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) +
        (((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) *
              (G₁.edgeFinset.card : ℝ) ^ 2 +
            ((((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) +
                  ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant)) *
                (G₂.edgeFinset.card : ℝ) +
              ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.moment v₂) *
                (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
            ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant) *
              ((G₂.edgeFinset.card : ℝ) ^ 2 + (L.card : ℝ) * (G₂.edgeFinset.card : ℝ))) /
          (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
            ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) := by
  rw [oneSum_sup_fromEdgeSet_inr]
  exact kemenyConstant_oneSum_sub G₁ G₂ v₁ v₂ L hG₁ hG₂ hm hL

private lemma nontrivial_of_card_edgeFinset_pos_local {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (hm : 0 < G.edgeFinset.card) : Nontrivial V := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with
  | _ x y => exact ⟨⟨x, y, G.ne_of_adj (G.mem_edgeFinset.mp he)⟩⟩

/-- Sufficient positivity criterion for a set `L` of non-edges in the right summand `G₂` to
form a Braess set in `G₁.oneSum G₂ v₁ v₂`. -/
theorem isBraessSet_oneSum_of_pos {V₁ V₂ : Type*} [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (L : Finset (Sym2 V₂)) [Fintype (OneSumVertex V₁ V₂ v₂)]
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (hm : 0 < G₁.edgeFinset.card + G₂.edgeFinset.card)
    (hL : ∀ e ∈ L, e ∉ G₂.edgeSet ∧ ¬ e.IsDiag)
    (hpos : 0 < ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) *
          (G₁.edgeFinset.card : ℝ) ^ 2 +
        ((((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) +
              ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant)) *
            (G₂.edgeFinset.card : ℝ) +
          ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.moment v₂) *
            (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
        ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant) *
          ((G₂.edgeFinset.card : ℝ) ^ 2 + (L.card : ℝ) * (G₂.edgeFinset.card : ℝ))) :
    IsBraessSet (G₁.oneSum G₂ v₁ v₂) (Sym2.map (oneSumInr v₁ v₂) '' (L : Set (Sym2 V₂))) := by
  classical
  have : Finite V₁ :=
    Finite.of_injective (oneSumInl (V₁ := V₁) (V₂ := V₂) (v₂ := v₂)) (oneSumInl_injective v₂)
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  refine ⟨nonEdges_oneSumInr_of_nonEdges G₁ G₂ v₁ v₂ fun e he ↦ hL e he, ?_⟩
  have hdiff := kemenyConstant_oneSum_sup_sub G₁ G₂ v₁ v₂ L hG₁ hG₂ hm hL
  have hm_pos : (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  have hml_pos :
      (0 : ℝ) < (G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ) := by
    positivity
  have hdenom_pos :
      (0 : ℝ) < ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
        ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ)) :=
    mul_pos hm_pos hml_pos
  have hfirst_nonneg :
      0 ≤ ((L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant)) /
        (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
          ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) := by
    by_cases hm1 : G₁.edgeFinset.card = 0
    · simp [hm1]
    · have hm1_pos : 0 < G₁.edgeFinset.card := Nat.pos_of_ne_zero hm1
      have : Nontrivial V₁ := nontrivial_of_card_edgeFinset_pos_local hm1_pos
      have hciardo : (1 / 2 : ℝ) ≤ G₁.moment v₁ - G₁.kemenyConstant :=
        one_half_le_moment_sub_kemenyConstant hG₁ v₁
      have hnonneg : 0 ≤ G₁.moment v₁ - G₁.kemenyConstant := by linarith
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hnonneg)
        hdenom_pos.le
  have hsec_pos :
      0 < (((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) *
            (G₁.edgeFinset.card : ℝ) ^ 2 +
          ((((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).moment v₂ - G₂.moment v₂) +
                ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant)) *
              (G₂.edgeFinset.card : ℝ) +
            ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.moment v₂) *
              (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
          ((G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))).kemenyConstant - G₂.kemenyConstant) *
            ((G₂.edgeFinset.card : ℝ) ^ 2 + (L.card : ℝ) * (G₂.edgeFinset.card : ℝ))) /
        (((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ)) *
          ((G₁.edgeFinset.card : ℝ) + (G₂.edgeFinset.card : ℝ) + (L.card : ℝ))) :=
    div_pos hpos hdenom_pos
  linarith

end KemenyDifference

/-! ### 4. Non-Closure Counterexample on `P₇` -/

section PathSevenWitness

private noncomputable def pathGraphSevenAdd02Iso :
    pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2)} ≃g
      (⊤ : SimpleGraph (Fin 3)).oneSum (pathGraph 5) 0 0 where
  toFun
    | 0 => .inl 1 | 1 => .inl 2 | 2 => .inl 0
    | 3 => .inr ⟨1, by decide⟩ | 4 => .inr ⟨2, by decide⟩
    | 5 => .inr ⟨3, by decide⟩ | 6 => .inr ⟨4, by decide⟩
  invFun
    | .inl 0 => 2 | .inl 1 => 0 | .inl 2 => 1
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | .inr ⟨⟨1, _⟩, _⟩ => 3 | .inr ⟨⟨2, _⟩, _⟩ => 4
    | .inr ⟨⟨3, _⟩, _⟩ => 5 | .inr ⟨⟨4, _⟩, _⟩ => 6
    | .inr ⟨⟨_ + 5, hk⟩, _⟩ => absurd hk (by omega)
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl i => by fin_cases i <;> rfl
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | .inr ⟨⟨1, _⟩, _⟩ => rfl | .inr ⟨⟨2, _⟩, _⟩ => rfl
    | .inr ⟨⟨3, _⟩, _⟩ => rfl | .inr ⟨⟨4, _⟩, _⟩ => rfl
    | .inr ⟨⟨_ + 5, hk⟩, _⟩ => absurd hk (by omega)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, pathGraph_adj,
        oneSum_adj_inl_inl, oneSum_adj_inl_inr, oneSum_adj_inr_inl, oneSum_adj_inr_inr]

private def pathGraphSevenRev : pathGraph 7 ≃g pathGraph 7 where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev
  map_rel_iff' {a b} := by
    change (pathGraph 7).Adj (Fin.rev a) (Fin.rev b) ↔ (pathGraph 7).Adj a b
    have ha : a.val < 7 := a.isLt
    have hb : b.val < 7 := b.isLt
    simp only [pathGraph_adj, Fin.val_rev]
    omega

private def p7ChainGraph : ℕ → SimpleGraph (Fin 3)
  | 0 => ⊤
  | 1 => pathGraph 3
  | _ + 2 => ⊤

private local instance instDecidableRelP7ChainGraphAdj :
    ∀ i, DecidableRel (p7ChainGraph i).Adj
  | 0 => inferInstanceAs <| DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj
  | 1 => inferInstanceAs <| DecidableRel (pathGraph 3).Adj
  | _ + 2 => inferInstanceAs <| DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj

private noncomputable def pathGraphSevenAddPairIso :
    let V : ℕ → Type := fun _ ↦ Fin 3
    let aL : ∀ i, V i := fun _ ↦ 0
    let aR : ∀ i, V i := fun | 1 => 2 | _ => 0
    pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2), s(4, 6)} ≃g
      oneSumChainGraph V p7ChainGraph aL aR 2 where
  toFun
    | 0 => .inl (.inl 1) | 1 => .inl (.inl 2) | 2 => .inl (.inl 0)
    | 3 => .inl (.inr ⟨1, by decide⟩) | 4 => .inl (.inr ⟨2, by decide⟩)
    | 5 => .inr ⟨1, by decide⟩ | 6 => .inr ⟨2, by decide⟩
  invFun
    | .inl (.inl 0) => 2 | .inl (.inl 1) => 0 | .inl (.inl 2) => 1
    | .inl (.inr ⟨⟨0, _⟩, h⟩) => absurd rfl h
    | .inl (.inr ⟨⟨1, _⟩, _⟩) => 3 | .inl (.inr ⟨⟨2, _⟩, _⟩) => 4
    | .inl (.inr ⟨⟨_ + 3, hk⟩, _⟩) => absurd hk (by omega)
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | .inr ⟨⟨1, _⟩, _⟩ => 5 | .inr ⟨⟨2, _⟩, _⟩ => 6
    | .inr ⟨⟨_ + 3, hk⟩, _⟩ => absurd hk (by omega)
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl (.inl a) => by fin_cases a <;> rfl
    | .inl (.inr ⟨⟨0, _⟩, h⟩) => absurd rfl h
    | .inl (.inr ⟨⟨1, _⟩, _⟩) => rfl | .inl (.inr ⟨⟨2, _⟩, _⟩) => rfl
    | .inl (.inr ⟨⟨_ + 3, hk⟩, _⟩) => absurd hk (by omega)
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
    | .inr ⟨⟨1, _⟩, _⟩ => rfl | .inr ⟨⟨2, _⟩, _⟩ => rfl
    | .inr ⟨⟨_ + 3, hk⟩, _⟩ => absurd hk (by omega)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp [sup_adj, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        pathGraph_adj, p7ChainGraph, oneSumChainGraph_succ, oneSumChainGraph_zero,
        chainRightVertex_succ, chainRightVertex_zero, oneSumInr_of_ne]

/-- Non-closure counterexample for Braess sets on `P₇`: `{s(0, 2), s(4, 6)}` is a Braess set in
`pathGraph 7` (`K = 293 / 24 > 73 / 6`), whereas neither singleton `s(0, 2)` nor `s(4, 6)` is a
Braess edge (`K = 254 / 21 < 73 / 6`). -/
theorem pathGraph_seven_braessSet_witness :
    IsBraessSet (pathGraph 7) {s(0, 2), s(4, 6)} ∧
      ¬ IsBraessEdge (pathGraph 7) s(0, 2) ∧
      ¬ IsBraessEdge (pathGraph 7) s(4, 6) := by
  have hP7_conn : (pathGraph 7).Connected := connected_pathGraph.mpr (by decide)
  have hK_P7 : (pathGraph 7).kemenyConstant = 73 / 6 := by
    rw [kemenyConstant_pathGraph (by decide : 2 ≤ 7)]; norm_num
  have hK_02 : (pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2)}).kemenyConstant = 254 / 21 := by
    have hK3_conn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
    have hP5_conn : (pathGraph 5).Connected := connected_pathGraph.mpr (by decide)
    have hconn_add : (pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2)}).Connected :=
      connected_sup_fromEdgeSet _ hP7_conn
    rw [← Iso.kemenyConstant_eq pathGraphSevenAdd02Iso hconn_add]
    have he3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have he5 : (pathGraph 5).edgeFinset.card = 4 := by decide
    have hK3 := kemenyConstant_top_fin_three_witness.1
    have hm3 := kemenyConstant_top_fin_three_witness.2.1
    have hK5 : (pathGraph 5).kemenyConstant = 11 / 2 := by
      rw [kemenyConstant_pathGraph (by decide : 2 ≤ 5)]; norm_num
    have hm5 : (pathGraph 5).moment 0 = 16 := by rw [moment_pathGraph (0 : Fin 5)]; norm_num
    have hsum := kemenyConstant_oneSum (⊤ : SimpleGraph (Fin 3)) (pathGraph 5) 0 0
      hK3_conn hP5_conn (by rw [he3, he5]; decide)
    rw [he3, he5, hK3, hm3, hK5, hm5] at hsum
    rw [hsum]; norm_num
  have hnot02 : ¬ IsBraessEdge (pathGraph 7) s(0, 2) := by
    intro h
    have hlt := h.kemenyConstant_lt
    rw [hK_P7, hK_02] at hlt
    norm_num at hlt
  have hnot46 : ¬ IsBraessEdge (pathGraph 7) s(4, 6) := by
    have hmap : Sym2.map pathGraphSevenRev s((0 : Fin 7), 2) = s(4, 6) := by
      rw [Sym2.map_mk]
      exact Sym2.eq_swap
    rw [← hmap, Iso.isBraessEdge_iff pathGraphSevenRev hP7_conn]
    exact hnot02
  have hK_pair : (pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2), s(4, 6)}).kemenyConstant =
      293 / 24 := by
    let V : ℕ → Type := fun _ ↦ Fin 3
    let aL : ∀ i, V i := fun _ ↦ 0
    let aR : ∀ i, V i := fun | 1 => 2 | _ => 0
    have hconn_add : (pathGraph 7 ⊔ fromEdgeSet {s((0 : Fin 7), 2), s(4, 6)}).Connected :=
      connected_sup_fromEdgeSet _ hP7_conn
    rw [← Iso.kemenyConstant_eq pathGraphSevenAddPairIso hconn_add]
    have hconn_i : ∀ i ≤ 2, (p7ChainGraph i).Connected := fun i hi ↦ by
      rcases i with _ | _ | _ | i
      · exact connected_top
      · exact connected_pathGraph.mpr (by decide)
      · exact connected_top
      · omega
    have he0 : (p7ChainGraph 0).edgeFinset.card = 3 := by decide
    have he1 : (p7ChainGraph 1).edgeFinset.card = 2 := by decide
    have he2 : (p7ChainGraph 2).edgeFinset.card = 3 := by decide
    have hK0 : (p7ChainGraph 0).kemenyConstant = 4 / 3 := kemenyConstant_top_fin_three_witness.1
    have hm0 : (p7ChainGraph 0).moment 0 = 8 / 3 := kemenyConstant_top_fin_three_witness.2.1
    have hK1 : (p7ChainGraph 1).kemenyConstant = 3 / 2 := by
      change (pathGraph 3).kemenyConstant = 3 / 2
      rw [kemenyConstant_pathGraph (by decide : 2 ≤ 3)]; norm_num
    have hm1L : (p7ChainGraph 1).moment 0 = 4 := by
      change (pathGraph 3).moment 0 = 4
      rw [moment_pathGraph (0 : Fin 3)]; norm_num
    have hm1R : (p7ChainGraph 1).moment 2 = 4 := by
      change (pathGraph 3).moment 2 = 4
      rw [moment_pathGraph (2 : Fin 3)]; norm_num
    have hR1 : (p7ChainGraph 1).effectiveResistance 1 0 2 = 2 := by
      change (pathGraph 3).effectiveResistance 1 0 2 = 2
      rw [effectiveResistance_pathGraph]; norm_num
    have hK2 : (p7ChainGraph 2).kemenyConstant = 4 / 3 := kemenyConstant_top_fin_three_witness.1
    have hm2 : (p7ChainGraph 2).moment 0 = 8 / 3 := kemenyConstant_top_fin_three_witness.2.1
    have hm_pos : 0 < ∑ i ∈ Finset.range 3, (p7ChainGraph i).edgeFinset.card := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, he0, he1, he2]
      decide
    have hchain :=
      kemenyConstant_oneSumChainGraph_eq_sum_resistance V p7ChainGraph aL aR hconn_i hm_pos
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (Finset.range 3).erase 0 = insert 2 {1} by decide,
      show (Finset.range 3).erase 1 = insert 2 {0} by decide,
      show (Finset.range 3).erase 2 = insert 1 {0} by decide,
      show Finset.Ico 2 3 = {2} by decide, show Finset.Ico 3 3 = ∅ by decide,
      show Finset.Ico 4 3 = ∅ by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, Finset.sum_empty,
      show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton] at hchain
    simp only [↓reduceIte, show (0 : ℕ) < 1 by decide, show (0 : ℕ) < 2 by decide,
      show ¬ (1 : ℕ) < 0 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ (2 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 1 by decide] at hchain
    change _ = _ at hchain
    rw [he0, he1, he2, hK0, hK1, hK2] at hchain
    simp only [aL, aR] at hchain
    rw [hm0, hm1L, hm1R, hm2, hR1] at hchain
    rw [hchain]; norm_num
  have hpair : IsBraessSet (pathGraph 7) {s(0, 2), s(4, 6)} := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases he with rfl | rfl
      · exact ⟨by simp [mem_edgeSet, pathGraph_adj], by simp [Sym2.mk_isDiag_iff]⟩
      · exact ⟨by simp [mem_edgeSet, pathGraph_adj], by simp [Sym2.mk_isDiag_iff]⟩
    · rw [hK_P7, hK_pair]; norm_num
  exact ⟨hpair, hnot02, hnot46⟩

end PathSevenWitness

/-! ### 5. Universal Braess Realizability via `Kₙ ⊕ Pₙ` -/

section CompleteOneSumPath

/-- The 1-sum `Kₙ ⊕ Pₙ` joining vertex `0` of `Kₙ` to endpoint `0` of `Pₙ`. -/
def completeOneSumPath (n : ℕ) [NeZero n] :
    SimpleGraph (OneSumVertex (Fin n) (Fin n) 0) :=
  (⊤ : SimpleGraph (Fin n)).oneSum (pathGraph n) 0 0

/-- Definitional expansion of `Papers.arxiv_2108_01061.completeOneSumPath`. -/
theorem completeOneSumPath_def (n : ℕ) [NeZero n] :
    completeOneSumPath n = (⊤ : SimpleGraph (Fin n)).oneSum (pathGraph n) 0 0 := rfl

/-- Decidability of adjacency in `completeOneSumPath n`. -/
scoped instance instDecidableRelCompleteOneSumPathAdj (n : ℕ) [NeZero n] :
    DecidableRel (completeOneSumPath n).Adj :=
  inferInstanceAs <| DecidableRel ((⊤ : SimpleGraph (Fin n)).oneSum (pathGraph n) 0 0).Adj

/-- The degree-1 attachment vertex at the far endpoint `n - 1` of `Pₙ` inside
`completeOneSumPath n`. -/
noncomputable def completeOneSumPathAttach (n : ℕ) [NeZero n] :
    OneSumVertex (Fin n) (Fin n) 0 :=
  oneSumInr 0 0 (Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) (Fin.last (n - 1)))

/-- Definitional expansion of `Papers.arxiv_2108_01061.completeOneSumPathAttach`. -/
theorem completeOneSumPathAttach_def (n : ℕ) [NeZero n] :
    completeOneSumPathAttach n =
      oneSumInr 0 0 (Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) (Fin.last (n - 1))) := rfl

/-- Connectivity of `completeOneSumPath n` for every `n ≥ 1`. -/
theorem connected_completeOneSumPath (n : ℕ) [NeZero n] : (completeOneSumPath n).Connected :=
  (connected_oneSum_iff (⊤ : SimpleGraph (Fin n)) (pathGraph n) 0 0).mpr
    ⟨connected_top, connected_pathGraph.mpr (NeZero.ne n)⟩

private lemma card_edgeFinset_pathGraph_local {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).edgeFinset.card = n - 1 := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have h := hT.card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

/-- Edge cardinality of `completeOneSumPath n`: `|E(Kₙ ⊕ Pₙ)| = n.choose 2 + (n - 1)`. -/
theorem card_edgeFinset_completeOneSumPath (n : ℕ) [NeZero n] :
    (completeOneSumPath n).edgeFinset.card = n.choose 2 + (n - 1) := by
  classical
  have h := card_edgeFinset_oneSum (⊤ : SimpleGraph (Fin n)) (pathGraph n) 0 0
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    card_edgeFinset_pathGraph_local (NeZero.pos n)] at h
  rw [card_edgeFinset_eq_ncard_local, completeOneSumPath_def,
    ← card_edgeFinset_eq_ncard_local (G := (⊤ : SimpleGraph (Fin n)).oneSum (pathGraph n) 0 0),
    h]

private lemma card_edgeFinset_completeOneSumPath_real (n : ℕ) [NeZero n] :
    ((completeOneSumPath n).edgeFinset.card : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) - 1) / 2 := by
  rw [card_edgeFinset_completeOneSumPath n, Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h1 : 1 ≤ n := NeZero.pos n
  rw [Nat.cast_add, Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub h1,
    Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Vertex moment at the degree-1 endpoint `completeOneSumPathAttach n` of `Kₙ ⊕ Pₙ` (`2 ≤ n`). -/
theorem moment_completeOneSumPath {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (completeOneSumPath n).moment (completeOneSumPathAttach n) =
      ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1 + 2 / (n : ℝ)) := by
  classical
  let v : Fin n := Fin.cast (Nat.sub_add_cancel (NeZero.pos n)) (Fin.last (n - 1))
  have hv_val : (v : ℝ) = (n : ℝ) - 1 := by
    simp [v, Nat.cast_sub (by omega : 1 ≤ n)]
  have hK_conn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
  have hP_conn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [completeOneSumPath_def, completeOneSumPathAttach_def,
    moment_oneSum_inr (⊤ : SimpleGraph (Fin n)) (pathGraph n) 0 0 hK_conn hP_conn v,
    moment_pathGraph v, moment_top (0 : Fin n), effectiveResistance_pathGraph,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have hdiv : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h1 : 1 ≤ n := by omega
  rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one,
    Nat.cast_ofNat, hv_val]
  have h0_val : ((0 : Fin n) : ℝ) = 0 := by simp
  rw [h0_val, sub_zero, abs_of_nonneg (by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring

/-- Kemeny's constant of `completeOneSumPath n` (`2 ≤ n`). -/
theorem kemenyConstant_completeOneSumPath {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (completeOneSumPath n).kemenyConstant =
      (3 * (n : ℝ) ^ 4 - (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 12) /
        (3 * (n : ℝ) * ((n : ℝ) + 2)) := by
  classical
  have hK_conn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
  have hP_conn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hm_pos : 0 < (⊤ : SimpleGraph (Fin n)).edgeFinset.card + (pathGraph n).edgeFinset.card := by
    rw [card_edgeFinset_pathGraph_local (by omega : 1 ≤ n)]
    omega
  rw [completeOneSumPath_def,
    kemenyConstant_oneSum (⊤ : SimpleGraph (Fin n)) (pathGraph n) 0 0 hK_conn hP_conn hm_pos,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
    card_edgeFinset_pathGraph_local (by omega : 1 ≤ n),
    kemenyConstant_top (by omega : 1 ≤ n), moment_pathGraph (0 : Fin n),
    kemenyConstant_pathGraph hn, moment_top (0 : Fin n)]
  have hdiv : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h1 : 1 ≤ n := by omega
  rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one,
    Nat.cast_ofNat]
  have h0_val : ((0 : Fin n) : ℝ) = 0 := by simp
  rw [h0_val]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by linarith
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 + ((n : ℝ) - 1) := by nlinarith
  field_simp [hn_ne, hn1_ne, hn2_ne, hden_pos.ne']
  ring

/-- Difference `μ(Kₙ ⊕ Pₙ, v) - K(Kₙ ⊕ Pₙ)` at the degree-1 endpoint `v` (`2 ≤ n`). -/
theorem moment_sub_kemenyConstant_completeOneSumPath {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (completeOneSumPath n).moment (completeOneSumPathAttach n) -
        (completeOneSumPath n).kemenyConstant =
      (3 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 6) / (3 * ((n : ℝ) + 2)) := by
  rw [moment_completeOneSumPath hn, kemenyConstant_completeOneSumPath hn]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by linarith
  field_simp [hn_ne, hn2_ne]
  ring

/-- For any connected graph `G₂`, vertex `v₂`, and non-edge `e` of `G₂`, the image of `e` is a
Braess edge in `(completeOneSumPath n).oneSum G₂ (completeOneSumPathAttach n) v₂` for all
sufficiently large `n`. -/
theorem eventually_isBraessEdge_completeOneSumPath {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G₂ : SimpleGraph V₂) (hG₂ : G₂.Connected) (v₂ : V₂)
    (e : Sym2 V₂) (he_mem : e ∉ G₂.edgeSet) (he_diag : ¬ e.IsDiag) :
    ∃ N ≥ 2, ∀ (n : ℕ) [NeZero n], N ≤ n →
      IsBraessEdge ((completeOneSumPath n).oneSum G₂ (completeOneSumPathAttach n) v₂)
        (Sym2.map (oneSumInr (completeOneSumPathAttach n) v₂) e) := by
  classical
  let _ : Fintype G₂.edgeSet := Fintype.ofFinite G₂.edgeSet
  let L : Finset (Sym2 V₂) := {e}
  let G₂' := G₂ ⊔ fromEdgeSet (L : Set (Sym2 V₂))
  let A : ℝ := G₂'.moment v₂ - G₂.moment v₂
  let B : ℝ := G₂'.kemenyConstant - G₂.moment v₂
  let C : ℝ := G₂'.kemenyConstant - G₂.kemenyConstant
  let m₂ : ℝ := (G₂.edgeFinset.card : ℝ)
  let M : ℝ := |A| + |(A + C) * m₂ + B| + |C * (m₂ ^ 2 + m₂)|
  refine ⟨max 3 (Nat.ceil (12 * M) + 1), le_trans (by decide) (le_max_left _ _), ?_⟩
  intro n _ hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hn_ceil : Nat.ceil (12 * M) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hL : ∀ x ∈ L, x ∉ G₂.edgeSet ∧ ¬ x.IsDiag := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨he_mem, he_diag⟩
  let G₁ := completeOneSumPath n
  let v₁ := completeOneSumPathAttach n
  have hG₁ : G₁.Connected := connected_completeOneSumPath n
  have hm₁_real : (G₁.edgeFinset.card : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) - 1) / 2 :=
    card_edgeFinset_completeOneSumPath_real n
  have hm₁_pos : 0 < G₁.edgeFinset.card := by
    rw [card_edgeFinset_completeOneSumPath n]
    have hch : 1 ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn3 (show 2 ≤ n - 1 by omega)
      omega
    omega
  have hm_pos : 0 < G₁.edgeFinset.card + G₂.edgeFinset.card := by omega
  have hdiff := kemenyConstant_oneSum_sup_sub G₁ G₂ v₁ v₂ L hG₁ hG₂ hm_pos hL
  have hL_card : (L.card : ℝ) = 1 := by simp [L]
  have hm_denom_pos :
      (0 : ℝ) < ((G₁.edgeFinset.card : ℝ) + m₂) *
        ((G₁.edgeFinset.card : ℝ) + m₂ + (L.card : ℝ)) := by
    have h1 : (0 : ℝ) < (G₁.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hm₁_pos
    have h2 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    positivity
  have hnum_pos :
      0 < (L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant) +
        (A * (G₁.edgeFinset.card : ℝ) ^ 2 +
          ((A + C) * m₂ + B * (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
          C * (m₂ ^ 2 + (L.card : ℝ) * m₂)) := by
    have hsub := moment_sub_kemenyConstant_completeOneSumPath hn2
    have hn_real3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by linarith
    have hfirst_eq : (L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant) =
        ((n : ℝ) - 1) * (3 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 6) / 6 := by
      change (L.card : ℝ) * (G₁.edgeFinset.card : ℝ) *
          ((completeOneSumPath n).moment (completeOneSumPathAttach n) -
            (completeOneSumPath n).kemenyConstant) = _
      rw [hL_card, hm₁_real, hsub]
      field_simp [hn2_ne]
      ring
    have hpoly_ge : (n : ℝ) ^ 4 ≤ 3 * (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 6 := by
      nlinarith [sq_nonneg ((n : ℝ) - 3)]
    have hfirst_lb : (n : ℝ) ^ 5 / 12 ≤
        (L.card : ℝ) * (G₁.edgeFinset.card : ℝ) * (G₁.moment v₁ - G₁.kemenyConstant) := by
      rw [hfirst_eq]
      nlinarith
    have hm₁_nonneg : 0 ≤ (G₁.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hm₁_le : (G₁.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [hm₁_real]
      nlinarith
    have hm₁_sq_le : (G₁.edgeFinset.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have hsq : (G₁.edgeFinset.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hm₁_nonneg hm₁_le 2
      linarith
    have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    have hm₁_le_n4 : (G₁.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    have hquad_abs :
        |A * (G₁.edgeFinset.card : ℝ) ^ 2 +
            ((A + C) * m₂ + B * (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
            C * (m₂ ^ 2 + (L.card : ℝ) * m₂)| ≤ M * (n : ℝ) ^ 4 := by
      rw [hL_card, mul_one, one_mul]
      have htri1 := abs_add_le
        (A * (G₁.edgeFinset.card : ℝ) ^ 2 + ((A + C) * m₂ + B) * (G₁.edgeFinset.card : ℝ))
        (C * (m₂ ^ 2 + m₂))
      have htri2 := abs_add_le (A * (G₁.edgeFinset.card : ℝ) ^ 2)
        (((A + C) * m₂ + B) * (G₁.edgeFinset.card : ℝ))
      rw [abs_mul, abs_of_nonneg (sq_nonneg (G₁.edgeFinset.card : ℝ)),
        abs_mul, abs_of_nonneg hm₁_nonneg] at htri2
      have h1 : |A| * (G₁.edgeFinset.card : ℝ) ^ 2 ≤ |A| * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hm₁_sq_le (abs_nonneg A)
      have h2 : |(A + C) * m₂ + B| * (G₁.edgeFinset.card : ℝ) ≤
          |(A + C) * m₂ + B| * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hm₁_le_n4 (abs_nonneg _)
      have h3 : |C * (m₂ ^ 2 + m₂)| ≤ |C * (m₂ ^ 2 + m₂)| * (n : ℝ) ^ 4 :=
        le_mul_of_one_le_right (abs_nonneg _) hn4_ge1
      dsimp only [M]
      linarith
    have hquad_lb : -M * (n : ℝ) ^ 4 ≤
        A * (G₁.edgeFinset.card : ℝ) ^ 2 +
          ((A + C) * m₂ + B * (L.card : ℝ)) * (G₁.edgeFinset.card : ℝ) +
          C * (m₂ ^ 2 + (L.card : ℝ) * m₂) := by
      linarith [(abs_le.mp hquad_abs).1]
    have hM_nonneg : 0 ≤ M := by
      dsimp only [M]
      positivity
    have hn_gt_ceil : (12 * M) < (n : ℝ) := by
      have hceil : 12 * M ≤ (Nat.ceil (12 * M) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (12 * M) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      linarith
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hgap : 0 < (n : ℝ) ^ 5 / 12 - M * (n : ℝ) ^ 4 := by
      have hfac : (n : ℝ) ^ 5 / 12 - M * (n : ℝ) ^ 4 = (n : ℝ) ^ 4 * ((n : ℝ) / 12 - M) := by ring
      rw [hfac]
      exact mul_pos hn4_pos (by linarith)
    linarith
  have hlt : (G₁.oneSum G₂ v₁ v₂).kemenyConstant <
      ((G₁.oneSum G₂ v₁ v₂) ⊔
        fromEdgeSet {Sym2.map (oneSumInr v₁ v₂) e}).kemenyConstant := by
    have himg : Sym2.map (oneSumInr v₁ v₂) '' (L : Set (Sym2 V₂)) =
        {Sym2.map (oneSumInr v₁ v₂) e} := by
      simp [L]
    rw [← himg]
    have hsum_pos : 0 <
        (G₁.oneSum G₂ v₁ v₂ ⊔
            fromEdgeSet (Sym2.map (oneSumInr v₁ v₂) '' (L : Set (Sym2 V₂)))).kemenyConstant -
          (G₁.oneSum G₂ v₁ v₂).kemenyConstant := by
      rw [hdiff, ← add_div]
      dsimp only [A, B, C, G₂', m₂] at hnum_pos hm_denom_pos
      exact div_pos hnum_pos hm_denom_pos
    linarith
  refine ⟨?_, hlt⟩
  intro e' he'
  rw [Set.mem_singleton_iff.mp he']
  have hnon := nonEdges_oneSumInr_of_nonEdges G₁ G₂ v₁ v₂
    (L := (L : Set (Sym2 V₂))) (fun x hx ↦ hL x hx)
  exact hnon (Sym2.map (oneSumInr v₁ v₂) e) ⟨e, by simp [L], rfl⟩

/-- For any connected finite graph `G₂` and vertex `v₂`, there exists `n ≥ 2` such that every
non-edge `e` of `G₂` becomes a Braess edge in
`(completeOneSumPath n).oneSum G₂ (completeOneSumPathAttach n) v₂`. -/
theorem exists_oneSum_forall_isBraessEdge {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G₂ : SimpleGraph V₂) (hG₂ : G₂.Connected) (v₂ : V₂) :
    ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
      ∀ e : Sym2 V₂, e ∉ G₂.edgeSet → ¬ e.IsDiag →
        IsBraessEdge ((completeOneSumPath n).oneSum G₂ (completeOneSumPathAttach n) v₂)
          (Sym2.map (oneSumInr (completeOneSumPathAttach n) v₂) e) := by
  classical
  let thresh : Sym2 V₂ → ℕ := fun e ↦
    if h : e ∉ G₂.edgeSet ∧ ¬ e.IsDiag then
      (eventually_isBraessEdge_completeOneSumPath G₂ hG₂ v₂ e h.1 h.2).choose
    else 2
  let n : ℕ := max 2 (Finset.univ.sup thresh)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_ne : NeZero n := ⟨by omega⟩
  refine ⟨n, hn_ne, hn2, fun e he_mem he_diag ↦ ?_⟩
  have hspec := (eventually_isBraessEdge_completeOneSumPath G₂ hG₂ v₂ e he_mem he_diag).choose_spec
  have hle :
      (eventually_isBraessEdge_completeOneSumPath G₂ hG₂ v₂ e he_mem he_diag).choose ≤ n := by
    have hsup : thresh e ≤ Finset.univ.sup thresh := Finset.le_sup (Finset.mem_univ e)
    have hth : thresh e =
        (eventually_isBraessEdge_completeOneSumPath G₂ hG₂ v₂ e he_mem he_diag).choose := by
      simp [thresh, he_mem, he_diag]
    rw [← hth]
    exact le_trans hsup (le_max_right _ _)
  exact hspec.2 n hle

end CompleteOneSumPath

end Papers.arxiv_2108_01061

end
