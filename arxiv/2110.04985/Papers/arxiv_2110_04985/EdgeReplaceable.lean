module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RemovalCospectral

import Mathlib.Data.Fintype.Sum

/-!
# Replaceable Edges and Edge Composition

Formalizes replaceable edges (``), edge-deletion removal-cospectral preservation
(``), edge composition `edgeComp` (``), its order/degree/connectedness
properties, and edge-composition cospectrality (``).

## Main declarations

* Replaceable edges (``): `AreReplaceableEdgesWith`, `AreReplaceableEdges`, with
  `_def`/`_iff` API, equivalence relation lemmas, `.areCospectral`, `.mem_edgeSet_left`,
  `.mem_edgeSet_right`, and `iso_areReplaceableEdgesWith`.
* Edge-deletion preservation (``): `AreReplaceableEdgesWith.deleteEdges`,
  `AreReplaceableEdges.deleteEdges`.
* Edge composition (``): `edgeComp`, `_def`/`@[simp, grind =]` adjacency API,
  `instDecidableRelEdgeCompAdj`, `edgeComp_eq_matchingJoin`, `card_edgeComp`,
  `degree_edgeComp_inl`, `degree_edgeComp_inr`, `isRegularOfDegree_edgeComp`,
  `edgeComp_connected_of_not_isBridge_right`, and `edgeComp_connected_of_not_isBridge_left`.
* Edge-composition cospectrality (``):
  `AreReplaceableEdgesWith.edgeComp_areCospectral`,
  `AreReplaceableEdgesWith.edgeComp_areCospectral_two`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 2:
* `` (L112–114): `AreReplaceableEdgesWith`, `AreReplaceableEdges`.
* `` (L119–121): `AreReplaceableEdgesWith.deleteEdges`,
  `AreReplaceableEdges.deleteEdges`.
* `` (L141–143): `edgeComp`, `card_edgeComp`, `degree_edgeComp_inl`,
  `degree_edgeComp_inr`, `isRegularOfDegree_edgeComp`.
* `` (L154–156): `AreReplaceableEdgesWith.edgeComp_areCospectral`,
  `AreReplaceableEdgesWith.edgeComp_areCospectral_two`.

## Formalization Notes

None for Definitions 4–5, Lemma 2, or Theorem 2 (connectedness is not needed in the cospectrality
or regularity proofs; `edgeComp_areCospectral` holds for arbitrary `h : Sym2 V₃` without requiring
`h ∈ H.edgeSet`).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

/-! ### 1. Replaceable Edges and Edge-Deletion Preservation -/

section ReplaceableEdges

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃]

/-- Edges `e₁ ∈ G₁.edgeSet` and `e₂ ∈ G₂.edgeSet` are **replaceable along `g`** (``)
if their sets of incident vertices `(e₁ : Set V₁)` and `(e₂ : Set V₂)` are removal cospectral
along `g`. -/
def AreReplaceableEdgesWith (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂)
    (g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) : Prop :=
  e₁ ∈ G₁.edgeSet ∧ e₂ ∈ G₂.edgeSet ∧
    G₁.AreRemovalCospectralWith G₂ (e₁ : Set V₁) (e₂ : Set V₂) g

/-- Definitional expansion of `AreReplaceableEdgesWith`. -/
theorem areReplaceableEdgesWith_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂)
    (g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g =
      (e₁ ∈ G₁.edgeSet ∧ e₂ ∈ G₂.edgeSet ∧
        G₁.AreRemovalCospectralWith G₂ (e₁ : Set V₁) (e₂ : Set V₂) g) := by
  delta AreReplaceableEdgesWith; rfl

/-- Characterization of `AreReplaceableEdgesWith`. -/
@[simp, grind =]
theorem areReplaceableEdgesWith_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂)
    (g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g ↔
      e₁ ∈ G₁.edgeSet ∧ e₂ ∈ G₂.edgeSet ∧
        G₁.AreRemovalCospectralWith G₂ (e₁ : Set V₁) (e₂ : Set V₂) g := by
  delta AreReplaceableEdgesWith; rfl

/-- Edges `e₁ ∈ G₁.edgeSet` and `e₂ ∈ G₂.edgeSet` are **replaceable** (``) if their
sets of incident vertices are removal cospectral. -/
def AreReplaceableEdges (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) : Prop :=
  e₁ ∈ G₁.edgeSet ∧ e₂ ∈ G₂.edgeSet ∧
    G₁.AreRemovalCospectral G₂ (e₁ : Set V₁) (e₂ : Set V₂)

/-- Definitional expansion of `AreReplaceableEdges`. -/
theorem areReplaceableEdges_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) :
    AreReplaceableEdges G₁ G₂ e₁ e₂ =
      (e₁ ∈ G₁.edgeSet ∧ e₂ ∈ G₂.edgeSet ∧
        G₁.AreRemovalCospectral G₂ (e₁ : Set V₁) (e₂ : Set V₂)) := by
  delta AreReplaceableEdges; rfl

/-- Characterization of `AreReplaceableEdges`. -/
@[simp, grind =]
theorem areReplaceableEdges_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) :
    AreReplaceableEdges G₁ G₂ e₁ e₂ ↔
      ∃ g : (e₁ : Set V₁) ≃ (e₂ : Set V₂), AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g := by
  delta AreReplaceableEdges AreReplaceableEdgesWith
  exact ⟨fun ⟨h1, h2, g, hg⟩ ↦ ⟨g, h1, h2, hg⟩, fun ⟨g, h1, h2, hg⟩ ↦ ⟨h1, h2, g, hg⟩⟩

/-- Left endpoint edge membership projection of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.mem_edgeSet_left {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g) :
    e₁ ∈ G₁.edgeSet := h.1

/-- Right endpoint edge membership projection of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.mem_edgeSet_right {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g) :
    e₂ ∈ G₂.edgeSet := h.2.1

/-- Removal-cospectrality projection of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.areRemovalCospectralWith {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {e₁ : Sym2 V₁} {e₂ : Sym2 V₂} {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)}
    (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g) :
    G₁.AreRemovalCospectralWith G₂ (e₁ : Set V₁) (e₂ : Set V₂) g := h.2.2

/-- Reflexivity of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.refl (G : SimpleGraph V₁) [DecidableRel G.Adj]
    {e : Sym2 V₁} (he : e ∈ G.edgeSet) :
    AreReplaceableEdgesWith G G e e (Equiv.refl _) :=
  ⟨he, he, AreRemovalCospectralWith.refl G (e : Set V₁)⟩

/-- Any edge `e ∈ G.edgeSet` is replaceable with itself in `G`. -/
theorem areReplaceableEdges_refl (G : SimpleGraph V₁) [DecidableRel G.Adj]
    {e : Sym2 V₁} (he : e ∈ G.edgeSet) : AreReplaceableEdges G G e e :=
  ⟨he, he, Equiv.refl _, AreRemovalCospectralWith.refl G (e : Set V₁)⟩

/-- Symmetry of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g) :
    AreReplaceableEdgesWith G₂ G₁ e₂ e₁ g.symm :=
  ⟨h.mem_edgeSet_right, h.mem_edgeSet_left, h.areRemovalCospectralWith.symm⟩

/-- Transitivity of `AreReplaceableEdgesWith`. -/
theorem AreReplaceableEdgesWith.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {e₁ : Sym2 V₁} {e₂ : Sym2 V₂} {e₃ : Sym2 V₃} {g₁ : (e₁ : Set V₁) ≃ (e₂ : Set V₂)}
    {g₂ : (e₂ : Set V₂) ≃ (e₃ : Set V₃)}
    (h₁₂ : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g₁)
    (h₂₃ : AreReplaceableEdgesWith G₂ G₃ e₂ e₃ g₂) :
    AreReplaceableEdgesWith G₁ G₃ e₁ e₃ (g₁.trans g₂) :=
  ⟨h₁₂.mem_edgeSet_left, h₂₃.mem_edgeSet_right,
    h₁₂.areRemovalCospectralWith.trans h₂₃.areRemovalCospectralWith⟩

/-- Graphs possessing replaceable edges are cospectral. -/
theorem AreReplaceableEdgesWith.areCospectral {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g) :
    G₁.AreCospectral G₂ :=
  h.areRemovalCospectralWith.areCospectral

/-- Graphs possessing replaceable edges are cospectral. -/
theorem AreReplaceableEdges.areCospectral {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    (h : AreReplaceableEdges G₁ G₂ e₁ e₂) : G₁.AreCospectral G₂ :=
  h.2.2.choose_spec.areCospectral

/-- Any graph isomorphism `φ : G₁ ≃g G₂` makes `e` and `Sym2.map φ e` replaceable along the
induced vertex bijection. -/
theorem iso_areReplaceableEdgesWith {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) {e : Sym2 V₁}
    (he : e ∈ G₁.edgeSet) :
    AreReplaceableEdgesWith G₁ G₂ e (Sym2.map φ e)
      { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, Sym2.mem_map.mpr ⟨x, hx, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
          obtain ⟨x, hx, hxy⟩ := Sym2.mem_map.mp hy
          simpa [← hxy] using hx⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) } := by
  refine ⟨he, φ.map_mem_edgeSet_iff.mpr he, ?_⟩
  have himg : φ '' (e : Set V₁) = (Sym2.map φ e : Set V₂) := by
    ext y; simp only [Set.mem_image, SetLike.mem_coe, Sym2.mem_map]
  have hr := φ.areRemovalCospectralWith (e : Set V₁)
  intro X Y hX hY hXY
  refine hr X Y hX (himg ▸ hY) fun a ↦ ?_
  simpa using hXY a

private lemma sym2_mk_eq_iff_ne_of_not_isDiag {V : Type*} {e : Sym2 V} (he : ¬ e.IsDiag)
    (a b : (e : Set V)) : s(a.1, b.1) = e ↔ a ≠ b := by
  induction e using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := (Sym2.mk_isDiag_iff).not.mp he
    have ha : a.1 = u ∨ a.1 = v := by simpa using a.2
    have hb : b.1 = u ∨ b.1 = v := by simpa using b.2
    constructor
    · intro h hab
      subst hab
      rw [← h] at he
      exact he (Sym2.mk_isDiag_iff.mpr rfl)
    · intro hab
      have hne : a.1 ≠ b.1 := fun hval ↦ hab (Subtype.ext hval)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hne (ha.trans hb.symm)).elim
      · rw [ha, hb]
      · rw [ha, hb, Sym2.eq_swap]
      · exact (hne (ha.trans hb.symm)).elim

/-- Edge-deletion preservation (``): if edges `e₁ ∈ G₁.edgeSet` and `e₂ ∈ G₂.edgeSet`
are replaceable along `g`, their endpoints remain removal cospectral along `g` in
`G₁.deleteEdges {e₁}` and `G₂.deleteEdges {e₂}`. -/
theorem AreReplaceableEdgesWith.deleteEdges {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (h : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g)
    [DecidableRel (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).Adj]
    [DecidableRel (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))).Adj] :
    (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).AreRemovalCospectralWith
      (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))) (e₁ : Set V₁) (e₂ : Set V₂) g := by
  have hd₁ : ¬ e₁.IsDiag := G₁.not_isDiag_of_mem_edgeSet h.mem_edgeSet_left
  have hd₂ : ¬ e₂.IsDiag := G₂.not_isDiag_of_mem_edgeSet h.mem_edgeSet_right
  refine areRemovalCospectralWith_deleteEdges h.areRemovalCospectralWith
    ({e₁} : Set (Sym2 V₁)) ({e₂} : Set (Sym2 V₂))
    (fun u v huv ↦ by
      rw [Set.mem_singleton_iff] at huv
      subst huv; exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩)
    (fun u v huv ↦ by
      rw [Set.mem_singleton_iff] at huv
      subst huv; exact ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩)
    fun a b ↦ by
      simp only [Set.mem_singleton_iff, sym2_mk_eq_iff_ne_of_not_isDiag hd₁,
        sym2_mk_eq_iff_ne_of_not_isDiag hd₂, g.injective.ne_iff]

/-- Existential form of ``: if `e₁` and `e₂` are replaceable edges in `G₁` and `G₂`,
their incident vertex sets remain removal cospectral in `G₁.deleteEdges {e₁}` and
`G₂.deleteEdges {e₂}`. -/
theorem AreReplaceableEdges.deleteEdges {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {e₁ : Sym2 V₁} {e₂ : Sym2 V₂}
    (h : AreReplaceableEdges G₁ G₂ e₁ e₂)
    [DecidableRel (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).Adj]
    [DecidableRel (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))).Adj] :
    (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).AreRemovalCospectral
      (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))) (e₁ : Set V₁) (e₂ : Set V₂) :=
  let ⟨g, hg⟩ := (areReplaceableEdges_iff _ _ _ _).mp h
  ⟨g, hg.deleteEdges⟩

end ReplaceableEdges

/-! ### 2. Edge Composition and Cospectrality -/

section EdgeComp

variable {V₁ V₂ V₃ V₄ : Type*}

/-- The **edge composition** `(G ◇ H)` (``) along edges `e₁ : Sym2 V₁`, `e₂ : Sym2 V₂`
and a bijection `f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)`: the disjoint union of `G - e₁` and `H - e₂`
on `V₁ ⊕ V₂` together with matching edges between `u ∈ e₁` and `f u ∈ e₂`. -/
@[expose] def edgeComp (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁) (e₂ : Sym2 V₂)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u₁, .inl u₂ => G.Adj u₁ u₂ ∧ s(u₁, u₂) ≠ e₁
    | .inr v₁, .inr v₂ => H.Adj v₁ v₂ ∧ s(v₁, v₂) ≠ e₂
    | .inl u, .inr v => ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v
    | .inr v, .inl u => ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v
  symm := ⟨fun a b hab ↦ by
    rcases a with u | v <;> rcases b with u' | v' <;> dsimp only at hab ⊢
    · exact ⟨hab.1.symm, by rw [Sym2.eq_swap]; exact hab.2⟩
    · exact hab
    · exact hab
    · exact ⟨hab.1.symm, by rw [Sym2.eq_swap]; exact hab.2⟩⟩
  loopless := ⟨fun a ha ↦ by rcases a with u | v <;> exact ha.1.ne rfl⟩

/-- Definitional expansion of `edgeComp` adjacency. -/
theorem edgeComp_def (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁) (e₂ : Sym2 V₂)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (a b : V₁ ⊕ V₂) :
    (edgeComp G H e₁ e₂ f).Adj a b =
      match a, b with
      | .inl u₁, .inl u₂ => G.Adj u₁ u₂ ∧ s(u₁, u₂) ≠ e₁
      | .inr v₁, .inr v₂ => H.Adj v₁ v₂ ∧ s(v₁, v₂) ≠ e₂
      | .inl u, .inr v => ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v
      | .inr v, .inl u => ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v := rfl

/-- Decidable adjacency instance for `edgeComp`. -/
instance instDecidableRelEdgeCompAdj (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V₁] [DecidableEq V₂] :
    DecidableRel (edgeComp G H e₁ e₂ f).Adj
  | .inl u₁, .inl u₂ => inferInstanceAs (Decidable (G.Adj u₁ u₂ ∧ s(u₁, u₂) ≠ e₁))
  | .inr v₁, .inr v₂ => inferInstanceAs (Decidable (H.Adj v₁ v₂ ∧ s(v₁, v₂) ≠ e₂))
  | .inl u, .inr v =>
      if hu : u ∈ e₁ then
        if hv : (f ⟨u, hu⟩).1 = v then isTrue ⟨hu, hv⟩ else isFalse fun ⟨_, h⟩ ↦ hv h
      else isFalse fun ⟨h, _⟩ ↦ hu h
  | .inr v, .inl u =>
      if hu : u ∈ e₁ then
        if hv : (f ⟨u, hu⟩).1 = v then isTrue ⟨hu, hv⟩ else isFalse fun ⟨_, h⟩ ↦ hv h
      else isFalse fun ⟨h, _⟩ ↦ hu h

@[simp, grind =]
theorem edgeComp_adj_inl_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (u₁ u₂ : V₁) :
    (edgeComp G H e₁ e₂ f).Adj (.inl u₁) (.inl u₂) ↔ G.Adj u₁ u₂ ∧ s(u₁, u₂) ≠ e₁ := Iff.rfl

@[simp, grind =]
theorem edgeComp_adj_inr_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (v₁ v₂ : V₂) :
    (edgeComp G H e₁ e₂ f).Adj (.inr v₁) (.inr v₂) ↔ H.Adj v₁ v₂ ∧ s(v₁, v₂) ≠ e₂ := Iff.rfl

@[simp, grind =]
theorem edgeComp_adj_inl_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (u : V₁) (v : V₂) :
    (edgeComp G H e₁ e₂ f).Adj (.inl u) (.inr v) ↔
      ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v := Iff.rfl

@[simp, grind =]
theorem edgeComp_adj_inr_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (v : V₂) (u : V₁) :
    (edgeComp G H e₁ e₂ f).Adj (.inr v) (.inl u) ↔
      ∃ hu : u ∈ (e₁ : Set V₁), (f ⟨u, hu⟩).1 = v := Iff.rfl

/-- Symmetric characterization of cross-adjacency in `edgeComp` in terms of `f.symm`. -/
theorem edgeComp_adj_inl_inr_iff_symm (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) (u : V₁) (v : V₂) :
    (edgeComp G H e₁ e₂ f).Adj (.inl u) (.inr v) ↔
      ∃ hv : v ∈ (e₂ : Set V₂), (f.symm ⟨v, hv⟩).1 = u := by
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨h ▸ (f ⟨u, hu⟩).2, ?_⟩, fun ⟨hv, h⟩ ↦ ⟨h ▸ (f.symm ⟨v, hv⟩).2, ?_⟩⟩
  · have heq : (⟨v, h ▸ (f ⟨u, hu⟩).2⟩ : (e₂ : Set V₂)) = f ⟨u, hu⟩ := Subtype.ext h.symm
    simp [heq]
  · have heq : (⟨u, h ▸ (f.symm ⟨v, hv⟩).2⟩ : (e₁ : Set V₁)) = f.symm ⟨v, hv⟩ :=
      Subtype.ext h.symm
    simp [heq]

/-- `edgeComp` coincides with the canonical matching join `SimpleGraph.matchingJoin` of
`G.deleteEdges {e₁}` and `H.deleteEdges {e₂}`. -/
theorem edgeComp_eq_matchingJoin (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    edgeComp G H e₁ e₂ f =
      (G.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({e₂} : Set (Sym2 V₂))) f := by
  ext a b
  rcases a with u | v <;> rcases b with u' | v' <;> simp

/-- Vertex count relation `|V(G ◇ H)| = |V(G)| + |V(H)|` for finite graphs. -/
theorem card_edgeComp [Fintype V₁] [Fintype V₂] :
    Fintype.card (V₁ ⊕ V₂) = Fintype.card V₁ + Fintype.card V₂ :=
  Fintype.card_sum

private lemma degree_deleteEdges_singleton_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) (u : V)
    [DecidableRel (G.deleteEdges ({e} : Set (Sym2 V))).Adj] [Decidable (u ∈ (e : Set V))] :
    (G.deleteEdges ({e} : Set (Sym2 V))).degree u + (if u ∈ (e : Set V) then 1 else 0) =
      G.degree u := by
  classical
  have hne_diag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  by_cases hu : u ∈ (e : Set V)
  · have ⟨w, hwu, hew⟩ : ∃ w : V, w ≠ u ∧ s(u, w) = e := by
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := (Sym2.mk_isDiag_iff).not.mp hne_diag
        have hau : u = a ∨ u = b := by simpa using hu
        rcases hau with rfl | rfl
        · exact ⟨b, hab.symm, rfl⟩
        · exact ⟨a, hab, Sym2.eq_swap⟩
    have hadj_uw : G.Adj u w := by
      have : s(u, w) ∈ G.edgeSet := hew ▸ he
      exact this
    have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj_uw
    have himg : (G.deleteEdges ({e} : Set (Sym2 V))).neighborFinset u =
        (G.neighborFinset u).erase w := Finset.ext fun z ↦ by
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase,
        ne_eq]
      refine ⟨fun ⟨huz, hne⟩ ↦ ⟨fun hzw ↦ hne (hzw ▸ hew), huz⟩, fun ⟨hzw, huz⟩ ↦ ⟨huz, fun h ↦ ?_⟩⟩
      have hpair : s(u, z) = s(u, w) := h.trans hew.symm
      rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨huw, _⟩
      · exact hzw rfl
      · exact hwu huw.symm
    have hcard : (G.deleteEdges ({e} : Set (Sym2 V))).degree u = G.degree u - 1 := by
      rw [← (G.deleteEdges ({e} : Set (Sym2 V))).card_neighborFinset_eq_degree, himg,
        Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hmem⟩
    simp only [hu, ↓reduceIte, hcard]; omega
  · have heq : (G.deleteEdges ({e} : Set (Sym2 V))).neighborFinset u = G.neighborFinset u :=
      Finset.ext fun z ↦ by
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hse ↦ hu (hse ▸ Sym2.mem_mk_left u z)⟩⟩
    have hcard : (G.deleteEdges ({e} : Set (Sym2 V))).degree u = G.degree u := by
      rw [← (G.deleteEdges ({e} : Set (Sym2 V))).card_neighborFinset_eq_degree, heq,
        G.card_neighborFinset_eq_degree]
    simp only [hu, ↓reduceIte, add_zero, hcard]

/-- Vertex degrees in `edgeComp G H e₁ e₂ f` on the left summand match those in `G`. -/
theorem degree_edgeComp_inl [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G.edgeSet)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) [DecidableRel G.Adj]
    [DecidableRel (edgeComp G H e₁ e₂ f).Adj] (u : V₁) :
    (edgeComp G H e₁ e₂ f).degree (.inl u) = G.degree u := by
  classical
  have heq : (edgeComp G H e₁ e₂ f).degree (.inl u) =
      ((G.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({e₂} : Set (Sym2 V₂))) f).degree (.inl u) := by
    rw [← (edgeComp G H e₁ e₂ f).card_neighborFinset_eq_degree,
      ← ((G.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({e₂} : Set (Sym2 V₂))) f).card_neighborFinset_eq_degree]
    congr 1; ext z; simp [edgeComp_eq_matchingJoin]
  rw [heq, degree_matchingJoin_inl]
  by_cases hu : u ∈ (e₁ : Set V₁) <;>
    simpa [hu] using degree_deleteEdges_singleton_add G he₁ u

/-- Vertex degrees in `edgeComp G H e₁ e₂ f` on the right summand match those in `H`. -/
theorem degree_edgeComp_inr [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (e₁ : Sym2 V₁) {e₂ : Sym2 V₂}
    (he₂ : e₂ ∈ H.edgeSet) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂))
    [DecidableRel H.Adj] [DecidableRel (edgeComp G H e₁ e₂ f).Adj] (v : V₂) :
    (edgeComp G H e₁ e₂ f).degree (.inr v) = H.degree v := by
  classical
  have heq : (edgeComp G H e₁ e₂ f).degree (.inr v) =
      ((G.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({e₂} : Set (Sym2 V₂))) f).degree (.inr v) := by
    rw [← (edgeComp G H e₁ e₂ f).card_neighborFinset_eq_degree,
      ← ((G.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({e₂} : Set (Sym2 V₂))) f).card_neighborFinset_eq_degree]
    congr 1; ext z; simp [edgeComp_eq_matchingJoin]
  rw [heq, degree_matchingJoin_inr]
  by_cases hv : v ∈ (e₂ : Set V₂) <;>
    simpa [hv] using degree_deleteEdges_singleton_add H he₂ v

/-- Edge composition of two `k`-regular graphs along edges preserves `k`-regularity. -/
theorem isRegularOfDegree_edgeComp [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) {e₁ : Sym2 V₁}
    (he₁ : e₁ ∈ G.edgeSet) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ H.edgeSet)
    (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) [DecidableRel (edgeComp G H e₁ e₂ f).Adj] :
    (edgeComp G H e₁ e₂ f).IsRegularOfDegree k := by
  rintro (u | v)
  · rw [degree_edgeComp_inl G H he₁ e₂ f u, hG.degree_eq u]
  · rw [degree_edgeComp_inr G H e₁ he₂ f v, hH.degree_eq v]

private lemma exists_reachable_mem_sym2_deleteEdges {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (e : Sym2 V) (x : V) :
    ∃ u ∈ (e : Set V), (G.deleteEdges {e}).Reachable x u := by
  classical
  obtain ⟨u₀, hu₀⟩ : (e : Set V).Nonempty := by
    induction e using Sym2.ind with | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  suffices ∀ {z w : V} (p : G.Walk z w), w ∈ (e : Set V) →
      ∃ u ∈ (e : Set V), (G.deleteEdges {e}).Reachable z u from
    let ⟨p⟩ := hG x u₀
    this p hu₀
  intro z w p
  induction p with
  | nil => exact fun hw ↦ ⟨_, hw, .refl _⟩
  | @cons a b _ hab _ ih =>
    intro hc
    by_cases ha : a ∈ (e : Set V)
    · exact ⟨a, ha, .refl _⟩
    · obtain ⟨u, hu, hq⟩ := ih hc
      have hne : s(a, b) ≠ e := fun h ↦ ha (h ▸ Sym2.mem_mk_left a b)
      exact ⟨u, hu, (Adj.reachable (by simp [deleteEdges_adj, hab, hne])).trans hq⟩

/-- Connectedness of `edgeComp G H e₁ e₂ f` when `G` and `H` are connected and `e₂` is not a
bridge of `H`. -/
theorem edgeComp_connected_of_not_isBridge_right {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) (e₁ : Sym2 V₁)
    {e₂ : Sym2 V₂} (hn : ¬ H.IsBridge e₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    (edgeComp G H e₁ e₂ f).Connected := by
  have hH_del : (H.deleteEdges {e₂}).Connected :=
    hH.preconnected.connected_deleteEdges_of_not_isBridge hn
  have hr_inr : ∀ v₁ v₂ : V₂, (edgeComp G H e₁ e₂ f).Reachable (.inr v₁) (.inr v₂) :=
    fun v₁ v₂ ↦ (hH_del v₁ v₂).map ⟨Sum.inr, fun h ↦ by simpa using h⟩
  have reach_of_inl : ∀ u : V₁, ∃ v : V₂, (edgeComp G H e₁ e₂ f).Reachable (.inl u) (.inr v) := by
    intro u
    obtain ⟨w, hw, hrw⟩ := exists_reachable_mem_sym2_deleteEdges hG e₁ u
    refine ⟨(f ⟨w, hw⟩).1, (hrw.map ⟨Sum.inl, fun h ↦ by simpa using h⟩).trans
      (Adj.reachable ((edgeComp_adj_inl_inr _ _ _ _ _ _ _).mpr ⟨hw, rfl⟩))⟩
  have hne : Nonempty (V₁ ⊕ V₂) := ⟨.inl hG.nonempty.some⟩
  refine { preconnected := fun z₁ z₂ ↦ ?_, nonempty := hne }
  rcases z₁ with u₁ | v₁ <;> rcases z₂ with u₂ | v₂
  · obtain ⟨v₁, h₁⟩ := reach_of_inl u₁
    obtain ⟨v₂, h₂⟩ := reach_of_inl u₂
    exact h₁.trans ((hr_inr v₁ v₂).trans h₂.symm)
  · obtain ⟨y₁, h₁⟩ := reach_of_inl u₁
    exact h₁.trans (hr_inr y₁ v₂)
  · obtain ⟨y₂, h₂⟩ := reach_of_inl u₂
    exact (hr_inr v₁ y₂).trans h₂.symm
  · exact hr_inr v₁ v₂

/-- Connectedness of `edgeComp G H e₁ e₂ f` when `G` and `H` are connected and `e₁` is not a
bridge of `G`. -/
theorem edgeComp_connected_of_not_isBridge_left {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected) {e₁ : Sym2 V₁} (hn : ¬ G.IsBridge e₁)
    (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    (edgeComp G H e₁ e₂ f).Connected := by
  have hG_del : (G.deleteEdges {e₁}).Connected :=
    hG.preconnected.connected_deleteEdges_of_not_isBridge hn
  have hr_inl : ∀ u₁ u₂ : V₁, (edgeComp G H e₁ e₂ f).Reachable (.inl u₁) (.inl u₂) :=
    fun u₁ u₂ ↦ (hG_del u₁ u₂).map ⟨Sum.inl, fun h ↦ by simpa using h⟩
  have reach_of_inr : ∀ v : V₂, ∃ u : V₁, (edgeComp G H e₁ e₂ f).Reachable (.inr v) (.inl u) := by
    intro v
    obtain ⟨w, hw, hrw⟩ := exists_reachable_mem_sym2_deleteEdges hH e₂ v
    refine ⟨(f.symm ⟨w, hw⟩).1, (hrw.map ⟨Sum.inr, fun h ↦ by simpa using h⟩).trans
      (Adj.reachable ((edgeComp_adj_inl_inr_iff_symm _ _ _ _ _ _ _).mpr ⟨hw, rfl⟩).symm)⟩
  have hne : Nonempty (V₁ ⊕ V₂) := ⟨.inl hG.nonempty.some⟩
  refine { preconnected := fun z₁ z₂ ↦ ?_, nonempty := hne }
  rcases z₁ with u₁ | v₁ <;> rcases z₂ with u₂ | v₂
  · exact hr_inl u₁ u₂
  · obtain ⟨u₂, h₂⟩ := reach_of_inr v₂
    exact (hr_inl u₁ u₂).trans h₂.symm
  · obtain ⟨u₁, h₁⟩ := reach_of_inr v₁
    exact h₁.trans (hr_inl u₁ u₂)
  · obtain ⟨u₁, h₁⟩ := reach_of_inr v₁
    obtain ⟨u₂, h₂⟩ := reach_of_inr v₂
    exact h₁.trans ((hr_inl u₁ u₂).trans h₂.symm)

section EdgeCompCospectral

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]

/-- **Edge composition cospectrality theorem** (``): if `e₁ ∈ G₁.edgeSet` and
`e₂ ∈ G₂.edgeSet` are replaceable along `g`, then for any graph `H`, vertex pair `h : Sym2 V₃`,
and bijection `f : (e₁ : Set V₁) ≃ (h : Set V₃)`, the edge compositions
`edgeComp G₁ H e₁ h f` and `edgeComp G₂ H e₂ h (g.symm.trans f)` are cospectral. -/
theorem AreReplaceableEdgesWith.edgeComp_areCospectral
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph V₃}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H.Adj]
    {e₁ : Sym2 V₁} {e₂ : Sym2 V₂} {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)}
    (hrep : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g)
    (h : Sym2 V₃) (f : (e₁ : Set V₁) ≃ (h : Set V₃)) :
    (edgeComp G₁ H e₁ h f).AreCospectral (edgeComp G₂ H e₂ h (g.symm.trans f)) := by
  classical
  have hcos := hrep.deleteEdges.matchingJoin_areCospectral_left
    (H.deleteEdges ({h} : Set (Sym2 V₃))) f
  have iso₁ : edgeComp G₁ H e₁ h f ≃g
      (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H.deleteEdges ({h} : Set (Sym2 V₃))) f :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [edgeComp_eq_matchingJoin]
  have iso₂ : (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))).matchingJoin
        (H.deleteEdges ({h} : Set (Sym2 V₃))) (g.symm.trans f) ≃g
      edgeComp G₂ H e₂ h (g.symm.trans f) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [← edgeComp_eq_matchingJoin]
  exact iso₁.areCospectral.trans (hcos.trans iso₂.areCospectral)

/-- Two-sided edge composition cospectrality: combining replaceable edges `(e₁, e₂, g)` of
`G₁, G₂` and `(h₁, h₂, k)` of `H₁, H₂` yields cospectral graphs
`edgeComp G₁ H₁ e₁ h₁ f` and `edgeComp G₂ H₂ e₂ h₂ ((g.symm.trans f).trans k)`. -/
theorem AreReplaceableEdgesWith.edgeComp_areCospectral_two
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph V₃} {H₂ : SimpleGraph V₄}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {e₁ : Sym2 V₁} {e₂ : Sym2 V₂} {g : (e₁ : Set V₁) ≃ (e₂ : Set V₂)}
    {h₁ : Sym2 V₃} {h₂ : Sym2 V₄} {k : (h₁ : Set V₃) ≃ (h₂ : Set V₄)}
    (hg : AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g)
    (hh : AreReplaceableEdgesWith H₁ H₂ h₁ h₂ k)
    (f : (e₁ : Set V₁) ≃ (h₁ : Set V₃)) :
    (edgeComp G₁ H₁ e₁ h₁ f).AreCospectral
      (edgeComp G₂ H₂ e₂ h₂ ((g.symm.trans f).trans k)) := by
  classical
  have hcos := hg.deleteEdges.matchingJoin_areCospectral hh.deleteEdges f
  have iso₁ : edgeComp G₁ H₁ e₁ h₁ f ≃g
      (G₁.deleteEdges ({e₁} : Set (Sym2 V₁))).matchingJoin
        (H₁.deleteEdges ({h₁} : Set (Sym2 V₃))) f :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [edgeComp_eq_matchingJoin]
  have iso₂ : (G₂.deleteEdges ({e₂} : Set (Sym2 V₂))).matchingJoin
        (H₂.deleteEdges ({h₂} : Set (Sym2 V₄))) ((g.symm.trans f).trans k) ≃g
      edgeComp G₂ H₂ e₂ h₂ ((g.symm.trans f).trans k) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [← edgeComp_eq_matchingJoin]
  exact iso₁.areCospectral.trans (hcos.trans iso₂.areCospectral)

end EdgeCompCospectral

end EdgeComp

end Papers.arxiv_2110_04985
