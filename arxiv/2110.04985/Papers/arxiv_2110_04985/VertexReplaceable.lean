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
# Replaceable Vertices and Vertex Composition

Formalizes replaceable vertices (``), closed-neighborhood removal-cospectral extension
(``), vertex composition `vertexComp` (``), its order/degree/connectedness
properties, and vertex-composition cospectrality (``).

## Main declarations

* Replaceable vertices (``): `AreReplaceableVerticesWith`, `AreReplaceableVertices`,
  with `_def`/`_iff` API, equivalence relation lemmas, `.areCospectral`, `.degree_eq`, and
  `iso_areReplaceableVerticesWith`.
* Closed-neighborhood extension (``): `closedNeighborEquiv`,
  `AreReplaceableVerticesWith.areRemovalCospectralWith_insert`,
  `AreReplaceableVertices.areRemovalCospectral_insert`.
* Vertex composition (``): `vertexComp`, `_def`/`@[simp, grind =]` adjacency API,
  `instDecidableRelVertexCompAdj`, `vertexCompJoinEquiv`, `vertexComp_eq_matchingJoin`,
  `card_vertexComp`, `degree_vertexComp_inl`, `degree_vertexComp_inr`,
  `isRegularOfDegree_vertexComp`, `vertexComp_connected_of_preconnected_right`, and
  `vertexComp_connected_of_preconnected_left`.
* Vertex-composition cospectrality (``):
  `AreReplaceableVerticesWith.vertexComp_areCospectral`,
  `AreReplaceableVerticesWith.vertexComp_areCospectral_two`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Sections 1–2:
* `` (L41–45): directly reuses `SimpleGraph.AreRemovalCospectralWith`,
  `SimpleGraph.AreRemovalCospectral`, `SimpleGraph.areRemovalCospectralWith_iff_card_le_two`, and
  `SimpleGraph.areRemovalCospectralWith_iff_areCospectral_and_walkGenMatrix_eq` from
  `PaperLib.Combinatorics.SpectralGraph.RemovalCospectral`.
* `` (L55–57): `AreReplaceableVerticesWith`, `AreReplaceableVertices`.
* `` (L60–62): `closedNeighborEquiv`,
  `AreReplaceableVerticesWith.areRemovalCospectralWith_insert`,
  `AreReplaceableVertices.areRemovalCospectral_insert`.
* `` (L78–82): `vertexComp`, `card_vertexComp`, `degree_vertexComp_inl`,
  `degree_vertexComp_inr`, `isRegularOfDegree_vertexComp`.
* `` (L94–96): `AreReplaceableVerticesWith.vertexComp_areCospectral`,
  `AreReplaceableVerticesWith.vertexComp_areCospectral_two`.

## Formalization Notes

None for Definitions 1–3, Lemma 1, or Theorem 1 (connectedness is not needed in the cospectrality
or regularity proofs; `vertexComp_areCospectral` holds without requiring connectedness of `G₁`,
`G₂`, or `H`).
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

/-! ### 1. Replaceable Vertices and Closed-Neighborhood Extension -/

section ReplaceableVertices

variable {V₁ V₂ V₃ : Type*}

/-- Canonical bijection extending `g : G₁.neighborSet u ≃ G₂.neighborSet v` by `u ↦ v` between
the closed neighborhoods `insert u (G₁.neighborSet u)` and `insert v (G₂.neighborSet v)`. -/
@[expose] noncomputable def closedNeighborEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u : V₁} {v : V₂} (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    ↥(insert u (G₁.neighborSet u)) ≃ ↥(insert v (G₂.neighborSet v)) where
  toFun := fun ⟨x, hx⟩ ↦
    let _ := Classical.propDecidable
    if hxu : x = u then ⟨v, Set.mem_insert _ _⟩
    else ⟨(g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).1,
      Set.mem_insert_of_mem _ (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).2⟩
  invFun := fun ⟨y, hy⟩ ↦
    let _ := Classical.propDecidable
    if hyv : y = v then ⟨u, Set.mem_insert _ _⟩
    else ⟨(g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).1,
      Set.mem_insert_of_mem _ (g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).2⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    classical
    by_cases hxu : x = u
    · simp [hxu]
    · have hgv : (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).1 ≠ v := fun heq ↦
        (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp
          (g ⟨x, (Set.mem_insert_iff.mp hx).resolve_left hxu⟩).2)).symm heq
      simp [hxu, hgv]
  right_inv := fun ⟨y, hy⟩ ↦ by
    classical
    by_cases hyv : y = v
    · simp [hyv]
    · have hgu : (g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).1 ≠ u := fun heq ↦
        (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp
          (g.symm ⟨y, (Set.mem_insert_iff.mp hy).resolve_left hyv⟩).2)).symm heq
      simp [hyv, hgu]

@[simp, grind =]
theorem closedNeighborEquiv_self (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {u : V₁} {v : V₂}
    (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    closedNeighborEquiv G₁ G₂ g ⟨u, Set.mem_insert u _⟩ = ⟨v, Set.mem_insert v _⟩ := by
  classical
  simp [closedNeighborEquiv]

@[simp, grind =]
theorem closedNeighborEquiv_coe_of_mem (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u : V₁} {v : V₂} (g : G₁.neighborSet u ≃ G₂.neighborSet v) {x : V₁}
    (hx : x ∈ G₁.neighborSet u) :
    (closedNeighborEquiv G₁ G₂ g ⟨x, Set.mem_insert_of_mem u hx⟩).1 = (g ⟨x, hx⟩).1 := by
  classical
  have hxu : x ≠ u := (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp hx)).symm
  simp [closedNeighborEquiv, hxu]

@[simp, grind =]
theorem closedNeighborEquiv_symm_self (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u : V₁} {v : V₂} (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    (closedNeighborEquiv G₁ G₂ g).symm ⟨v, Set.mem_insert v _⟩ = ⟨u, Set.mem_insert u _⟩ := by
  classical
  simp [closedNeighborEquiv]

@[simp, grind =]
theorem closedNeighborEquiv_symm_coe_of_mem (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {u : V₁} {v : V₂} (g : G₁.neighborSet u ≃ G₂.neighborSet v) {y : V₂}
    (hy : y ∈ G₂.neighborSet v) :
    ((closedNeighborEquiv G₁ G₂ g).symm ⟨y, Set.mem_insert_of_mem v hy⟩).1 =
      (g.symm ⟨y, hy⟩).1 := by
  classical
  have hyv : y ≠ v := (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp hy)).symm
  simp [closedNeighborEquiv, hyv]

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype V₃] [DecidableEq V₃]

/-- Vertices `u ∈ V₁` of `G₁` and `v ∈ V₂` of `G₂` are **replaceable along `g`** (``)
if their open neighborhoods `G₁.neighborSet u` and `G₂.neighborSet v` are removal cospectral
along `g`. -/
def AreReplaceableVerticesWith (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂)
    (g : G₁.neighborSet u ≃ G₂.neighborSet v) : Prop :=
  G₁.AreRemovalCospectralWith G₂ (G₁.neighborSet u) (G₂.neighborSet v) g

/-- Definitional expansion of `AreReplaceableVerticesWith`. -/
theorem areReplaceableVerticesWith_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂)
    (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    AreReplaceableVerticesWith G₁ G₂ u v g =
      G₁.AreRemovalCospectralWith G₂ (G₁.neighborSet u) (G₂.neighborSet v) g := by
  delta AreReplaceableVerticesWith; rfl

/-- Characterization of `AreReplaceableVerticesWith`. -/
@[simp, grind =]
theorem areReplaceableVerticesWith_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂)
    (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    AreReplaceableVerticesWith G₁ G₂ u v g ↔
      G₁.AreRemovalCospectralWith G₂ (G₁.neighborSet u) (G₂.neighborSet v) g := Iff.rfl

/-- Vertices `u ∈ V₁` of `G₁` and `v ∈ V₂` of `G₂` are **replaceable** (``) if their
open neighborhoods `G₁.neighborSet u` and `G₂.neighborSet v` are removal cospectral. -/
def AreReplaceableVertices (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂) : Prop :=
  G₁.AreRemovalCospectral G₂ (G₁.neighborSet u) (G₂.neighborSet v)

/-- Definitional expansion of `AreReplaceableVertices`. -/
theorem areReplaceableVertices_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂) :
    AreReplaceableVertices G₁ G₂ u v =
      G₁.AreRemovalCospectral G₂ (G₁.neighborSet u) (G₂.neighborSet v) := by
  delta AreReplaceableVertices; rfl

/-- Characterization of `AreReplaceableVertices`. -/
@[simp, grind =]
theorem areReplaceableVertices_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂) :
    AreReplaceableVertices G₁ G₂ u v ↔
      ∃ g : G₁.neighborSet u ≃ G₂.neighborSet v, AreReplaceableVerticesWith G₁ G₂ u v g := by
  delta AreReplaceableVertices AreReplaceableVerticesWith; rfl

/-- Reflexivity of `AreReplaceableVerticesWith`. -/
theorem AreReplaceableVerticesWith.refl (G : SimpleGraph V₁) [DecidableRel G.Adj] (u : V₁) :
    AreReplaceableVerticesWith G G u u (Equiv.refl _) :=
  AreRemovalCospectralWith.refl G (G.neighborSet u)

/-- Any vertex `u` is replaceable with itself in `G`. -/
theorem areReplaceableVertices_refl (G : SimpleGraph V₁) [DecidableRel G.Adj] (u : V₁) :
    AreReplaceableVertices G G u u :=
  ⟨Equiv.refl _, AreReplaceableVerticesWith.refl G u⟩

/-- Symmetry of `AreReplaceableVerticesWith`. -/
theorem AreReplaceableVerticesWith.symm {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    {g : G₁.neighborSet u ≃ G₂.neighborSet v} (h : AreReplaceableVerticesWith G₁ G₂ u v g) :
    AreReplaceableVerticesWith G₂ G₁ v u g.symm :=
  AreRemovalCospectralWith.symm h

/-- Transitivity of `AreReplaceableVerticesWith`. -/
theorem AreReplaceableVerticesWith.trans {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    {u : V₁} {v : V₂} {w : V₃} {g₁ : G₁.neighborSet u ≃ G₂.neighborSet v}
    {g₂ : G₂.neighborSet v ≃ G₃.neighborSet w}
    (h₁₂ : AreReplaceableVerticesWith G₁ G₂ u v g₁)
    (h₂₃ : AreReplaceableVerticesWith G₂ G₃ v w g₂) :
    AreReplaceableVerticesWith G₁ G₃ u w (g₁.trans g₂) :=
  AreRemovalCospectralWith.trans h₁₂ h₂₃

/-- Graphs possessing replaceable vertices are cospectral. -/
theorem AreReplaceableVerticesWith.areCospectral {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    {g : G₁.neighborSet u ≃ G₂.neighborSet v} (h : AreReplaceableVerticesWith G₁ G₂ u v g) :
    G₁.AreCospectral G₂ :=
  AreRemovalCospectralWith.areCospectral h

/-- Graphs possessing replaceable vertices are cospectral. -/
theorem AreReplaceableVertices.areCospectral {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    (h : AreReplaceableVertices G₁ G₂ u v) : G₁.AreCospectral G₂ :=
  let ⟨_, hg⟩ := h; hg.areCospectral

/-- Replaceable vertices have equal degrees. -/
theorem AreReplaceableVertices.degree_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    (h : AreReplaceableVertices G₁ G₂ u v) : G₁.degree u = G₂.degree v := by
  classical
  obtain ⟨g, _⟩ := h
  rw [← G₁.card_neighborSet_eq_degree, ← G₂.card_neighborSet_eq_degree]
  exact Fintype.card_congr g

/-- Any graph isomorphism `e : G₁ ≃g G₂` makes `u` and `e u` replaceable along the induced
neighborhood bijection. -/
theorem iso_areReplaceableVerticesWith {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u : V₁) :
    AreReplaceableVerticesWith G₁ G₂ u (e u)
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by simpa using e.map_adj_iff.mpr hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using e.symm.map_adj_iff.mpr hy⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) } := by
  rw [areReplaceableVerticesWith_iff]
  have himg : e '' G₁.neighborSet u = G₂.neighborSet (e u) := by
    ext y; simp only [Set.mem_image, mem_neighborSet]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_adj_iff.mpr hx,
      fun hy ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa using hy), by simp⟩⟩
  have hr := e.areRemovalCospectralWith (G₁.neighborSet u)
  intro X Y hX hY hXY
  refine hr X Y hX (himg ▸ hY) fun a ↦ ?_
  simpa using hXY a

/-- Closed-neighborhood extension (``): if `u` and `v` are replaceable along `g`,
then `insert u (G₁.neighborSet u)` and `insert v (G₂.neighborSet v)` are removal cospectral
along `closedNeighborEquiv G₁ G₂ g`. -/
theorem AreReplaceableVerticesWith.areRemovalCospectralWith_insert {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    {g : G₁.neighborSet u ≃ G₂.neighborSet v} (h : AreReplaceableVerticesWith G₁ G₂ u v g) :
    G₁.AreRemovalCospectralWith G₂ (insert u (G₁.neighborSet u)) (insert v (G₂.neighborSet v))
      (closedNeighborEquiv G₁ G₂ g) := by
  rw [areReplaceableVerticesWith_iff] at h
  have hr := areRemovalCospectralWith_insert_neighborSet g h
  refine fun X Y hX hY hXY ↦ hr X Y hX hY fun ⟨x, hx⟩ ↦ ?_
  have hcoe := hXY ⟨x, hx⟩
  classical
  rcases Set.mem_insert_iff.mp hx with rfl | hx_mem
  · convert hcoe using 2
    simp
  · have hxu : x ≠ u := (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp hx_mem)).symm
    convert hcoe using 2
    dsimp only [Equiv.coe_fn_mk]
    rw [dite_eq_right hxu, closedNeighborEquiv_coe_of_mem]

/-- Closed-neighborhood extension (existential form of ``): if `u` and `v` are
replaceable, then `insert u (G₁.neighborSet u)` and `insert v (G₂.neighborSet v)` are removal
cospectral. -/
theorem AreReplaceableVertices.areRemovalCospectral_insert {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {u : V₁} {v : V₂}
    (h : AreReplaceableVertices G₁ G₂ u v) :
    G₁.AreRemovalCospectral G₂ (insert u (G₁.neighborSet u)) (insert v (G₂.neighborSet v)) :=
  let ⟨g, hg⟩ := (areReplaceableVertices_iff G₁ G₂ u v).mp h
  ⟨closedNeighborEquiv G₁ G₂ g, hg.areRemovalCospectralWith_insert⟩

end ReplaceableVertices

/-! ### 2. Vertex Composition and Cospectrality -/

section VertexComp

variable {V₁ V₂ V₃ V₄ : Type*}

/-- The **vertex composition** `(G ∘ H)` (``) at `u ∈ V₁`, `v ∈ V₂` along a
bijection `f : G.neighborSet u ≃ H.neighborSet v`: the disjoint union `(G \ {u}) ∪ (H \ {v})` on
`↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ` with matching edges between `x ∈ N_G(u)` and
`f x ∈ N_H(v)`. -/
@[expose] def vertexComp (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) :
    SimpleGraph (↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ) where
  Adj
    | .inl x₁, .inl x₂ => G.Adj x₁.1 x₂.1
    | .inr y₁, .inr y₂ => H.Adj y₁.1 y₂.1
    | .inl x, .inr y => ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1
    | .inr y, .inl x => ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1
  symm := ⟨fun a b hab ↦ by
    rcases a with x | y <;> rcases b with x' | y' <;>
      first | exact hab.symm | exact hab⟩
  loopless := ⟨fun a ha ↦ by rcases a with x | y <;> exact ha.ne rfl⟩

/-- Definitional expansion of `vertexComp` adjacency. -/
theorem vertexComp_def (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) (a b : ↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ) :
    (vertexComp G H u v f).Adj a b =
      match a, b with
      | .inl x₁, .inl x₂ => G.Adj x₁.1 x₂.1
      | .inr y₁, .inr y₂ => H.Adj y₁.1 y₂.1
      | .inl x, .inr y => ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1
      | .inr y, .inl x => ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1 := rfl

/-- Decidable adjacency instance for `vertexComp`. -/
instance instDecidableRelVertexCompAdj (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V₂] :
    DecidableRel (vertexComp G H u v f).Adj
  | .inl x₁, .inl x₂ => inferInstanceAs (Decidable (G.Adj x₁.1 x₂.1))
  | .inr y₁, .inr y₂ => inferInstanceAs (Decidable (H.Adj y₁.1 y₂.1))
  | .inl x, .inr y =>
      if hx : G.Adj u x.1 then
        if hy : (f ⟨x.1, hx⟩).1 = y.1 then isTrue ⟨hx, hy⟩ else isFalse fun ⟨_, h⟩ ↦ hy h
      else isFalse fun ⟨h, _⟩ ↦ hx h
  | .inr y, .inl x =>
      if hx : G.Adj u x.1 then
        if hy : (f ⟨x.1, hx⟩).1 = y.1 then isTrue ⟨hx, hy⟩ else isFalse fun ⟨_, h⟩ ↦ hy h
      else isFalse fun ⟨h, _⟩ ↦ hx h

@[simp, grind =]
theorem vertexComp_adj_inl_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) (x₁ x₂ : ↥({u} : Set V₁)ᶜ) :
    (vertexComp G H u v f).Adj (.inl x₁) (.inl x₂) ↔ G.Adj x₁.1 x₂.1 := Iff.rfl

@[simp, grind =]
theorem vertexComp_adj_inr_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) (y₁ y₂ : ↥({v} : Set V₂)ᶜ) :
    (vertexComp G H u v f).Adj (.inr y₁) (.inr y₂) ↔ H.Adj y₁.1 y₂.1 := Iff.rfl

@[simp, grind =]
theorem vertexComp_adj_inl_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) (x : ↥({u} : Set V₁)ᶜ) (y : ↥({v} : Set V₂)ᶜ) :
    (vertexComp G H u v f).Adj (.inl x) (.inr y) ↔
      ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1 := Iff.rfl

@[simp, grind =]
theorem vertexComp_adj_inr_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) (y : ↥({v} : Set V₂)ᶜ) (x : ↥({u} : Set V₁)ᶜ) :
    (vertexComp G H u v f).Adj (.inr y) (.inl x) ↔
      ∃ hx : G.Adj u x.1, (f ⟨x.1, hx⟩).1 = y.1 := Iff.rfl

/-- Symmetric characterization of cross-adjacency in `vertexComp` in terms of `f.symm`. -/
theorem vertexComp_adj_inl_inr_iff_symm (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁)
    (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (x : ↥({u} : Set V₁)ᶜ) (y : ↥({v} : Set V₂)ᶜ) :
    (vertexComp G H u v f).Adj (.inl x) (.inr y) ↔
      ∃ hy : H.Adj v y.1, (f.symm ⟨y.1, hy⟩).1 = x.1 := by
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hy, h⟩ ↦ ⟨?_, ?_⟩⟩
  · have hmem := (f ⟨x.1, hx⟩).2
    rw [h] at hmem; exact (H.mem_neighborSet _ _).mp hmem
  · have heq : (⟨y.1, by
        have hmem := (f ⟨x.1, hx⟩).2
        rw [h] at hmem; exact (H.mem_neighborSet _ _).mp hmem⟩ : H.neighborSet v) =
        f ⟨x.1, hx⟩ := Subtype.ext h.symm
    simp [heq]
  · have hmem := (f.symm ⟨y.1, hy⟩).2
    rw [h] at hmem; exact (G.mem_neighborSet _ _).mp hmem
  · have heq : (⟨x.1, by
        have hmem := (f.symm ⟨y.1, hy⟩).2
        rw [h] at hmem; exact (G.mem_neighborSet _ _).mp hmem⟩ : G.neighborSet u) =
        f.symm ⟨y.1, hy⟩ := Subtype.ext h.symm
    simp [heq]

/-- Lifting `f : G.neighborSet u ≃ H.neighborSet v` to a bijection between the preimage subsets
`Subtype.val ⁻¹' G.neighborSet u` and `Subtype.val ⁻¹' H.neighborSet v` in the punctured vertex
types `({u} : Set V₁)ᶜ` and `({v} : Set V₂)ᶜ`. -/
@[expose] def vertexCompJoinEquiv (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) :
    ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V₁)ᶜ) ≃
      ↥(Subtype.val ⁻¹' H.neighborSet v : Set ↥({v} : Set V₂)ᶜ) where
  toFun a :=
    ⟨⟨(f ⟨a.1.1, a.2⟩).1, fun hv ↦
      (H.ne_of_adj ((H.mem_neighborSet _ _).mp (f ⟨a.1.1, a.2⟩).2)).symm hv⟩,
      (f ⟨a.1.1, a.2⟩).2⟩
  invFun b :=
    ⟨⟨(f.symm ⟨b.1.1, b.2⟩).1, fun hu ↦
      (G.ne_of_adj ((G.mem_neighborSet _ _).mp (f.symm ⟨b.1.1, b.2⟩).2)).symm hu⟩,
      (f.symm ⟨b.1.1, b.2⟩).2⟩
  left_inv a := Subtype.ext (Subtype.ext (by simp))
  right_inv b := Subtype.ext (Subtype.ext (by simp))

@[simp, grind =]
theorem vertexCompJoinEquiv_apply_val (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v)
    (a : ↥(Subtype.val ⁻¹' G.neighborSet u : Set ↥({u} : Set V₁)ᶜ)) :
    (vertexCompJoinEquiv G H u v f a).1.1 = (f ⟨a.1.1, a.2⟩).1 := rfl

@[simp, grind =]
theorem vertexCompJoinEquiv_symm_apply_val (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁)
    (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v)
    (b : ↥(Subtype.val ⁻¹' H.neighborSet v : Set ↥({v} : Set V₂)ᶜ)) :
    ((vertexCompJoinEquiv G H u v f).symm b).1.1 = (f.symm ⟨b.1.1, b.2⟩).1 := rfl

/-- `vertexComp` coincides with the canonical matching join `SimpleGraph.matchingJoin` of the
punctured induced graphs `G.induce ({u} : Set V₁)ᶜ` and `H.induce ({v} : Set V₂)ᶜ`. -/
theorem vertexComp_eq_matchingJoin (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) :
    vertexComp G H u v f =
      (G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ)
        (vertexCompJoinEquiv G H u v f) := by
  ext a b
  rcases a with x | y <;> rcases b with x' | y'
  · simp
  · simp only [vertexComp_adj_inl_inr, matchingJoin_adj_inl_inr, Set.mem_preimage, mem_neighborSet]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, Subtype.ext h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, congrArg Subtype.val h⟩⟩
  · simp only [vertexComp_adj_inr_inl, matchingJoin_adj_inr_inl, Set.mem_preimage, mem_neighborSet]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, Subtype.ext h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, congrArg Subtype.val h⟩⟩
  · simp

/-- Vertex count relation `|V(G ∘ H)| + 2 = |V(G)| + |V(H)|` for finite graphs. -/
theorem card_vertexComp [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (u : V₁)
    (v : V₂) :
    Fintype.card (↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ) + 2 =
      Fintype.card V₁ + Fintype.card V₂ := by
  have hu : Fintype.card ↥({u} : Set V₁) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨u, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  have hv : Fintype.card ↥({v} : Set V₂) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
  have h1 : Fintype.card ↥({u} : Set V₁)ᶜ = Fintype.card V₁ - 1 := by
    rw [Fintype.card_compl_set, hu]
  have h2 : Fintype.card ↥({v} : Set V₂)ᶜ = Fintype.card V₂ - 1 := by
    rw [Fintype.card_compl_set, hv]
  have hpos1 : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u⟩
  have hpos2 : 0 < Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Fintype.card_sum, h1, h2]; omega

private lemma degree_induce_compl_singleton_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (x : ↥({u} : Set V)ᶜ) :
    (G.induce ({u} : Set V)ᶜ).degree x + (if G.Adj u x.1 then 1 else 0) = G.degree x.1 := by
  have hinj : Function.Injective (Subtype.val : ↥({u} : Set V)ᶜ → V) := Subtype.val_injective
  by_cases hux : G.Adj u x.1
  · have hmem : u ∈ G.neighborFinset x.1 := (G.mem_neighborFinset x.1 u).mpr hux.symm
    have himg : ((G.induce ({u} : Set V)ᶜ).neighborFinset x).image Subtype.val =
        (G.neighborFinset x.1).erase u := Finset.ext fun w ↦ by
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, induce_adj, Subtype.exists,
        Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right, exists_eq_right,
        Finset.mem_erase, ne_eq]
      exact ⟨fun ⟨hwu, hw⟩ ↦ ⟨hwu, hw⟩, fun ⟨hwu, hw⟩ ↦ ⟨hwu, hw⟩⟩
    have hcard : (G.induce ({u} : Set V)ᶜ).degree x = G.degree x.1 - 1 := by
      rw [← (G.induce ({u} : Set V)ᶜ).card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ hinj, himg,
        Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    simp only [hux, ↓reduceIte, hcard]; omega
  · have himg : ((G.induce ({u} : Set V)ᶜ).neighborFinset x).image Subtype.val =
        G.neighborFinset x.1 := Finset.ext fun w ↦ by
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, induce_adj, Subtype.exists,
        Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun heq ↦ hux (heq ▸ hw.symm), hw⟩⟩
    have hcard : (G.induce ({u} : Set V)ᶜ).degree x = G.degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ hinj,
        (G.induce ({u} : Set V)ᶜ).card_neighborFinset_eq_degree]
    simp only [hux, ↓reduceIte, add_zero, hcard]

/-- Vertex degrees in `vertexComp G H u v f` on the left summand match those in `G`. -/
theorem degree_vertexComp_inl [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) [DecidableRel G.Adj]
    [DecidableRel (vertexComp G H u v f).Adj] (x : ↥({u} : Set V₁)ᶜ) :
    (vertexComp G H u v f).degree (.inl x) = G.degree x.1 := by
  classical
  have heq : (vertexComp G H u v f).degree (.inl x) =
      ((G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ)
        (vertexCompJoinEquiv G H u v f)).degree (.inl x) := by
    rw [← (vertexComp G H u v f).card_neighborFinset_eq_degree,
      ← ((G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ)
        (vertexCompJoinEquiv G H u v f)).card_neighborFinset_eq_degree]
    congr 1; ext z; simp [vertexComp_eq_matchingJoin]
  rw [heq, degree_matchingJoin_inl]
  by_cases hux : G.Adj u x.1 <;>
    simpa [hux] using degree_induce_compl_singleton_add G u x

/-- Vertex degrees in `vertexComp G H u v f` on the right summand match those in `H`. -/
theorem degree_vertexComp_inr [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) [DecidableRel H.Adj]
    [DecidableRel (vertexComp G H u v f).Adj] (y : ↥({v} : Set V₂)ᶜ) :
    (vertexComp G H u v f).degree (.inr y) = H.degree y.1 := by
  classical
  have heq : (vertexComp G H u v f).degree (.inr y) =
      ((G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ)
        (vertexCompJoinEquiv G H u v f)).degree (.inr y) := by
    rw [← (vertexComp G H u v f).card_neighborFinset_eq_degree,
      ← ((G.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({v} : Set V₂)ᶜ)
        (vertexCompJoinEquiv G H u v f)).card_neighborFinset_eq_degree]
    congr 1; ext z; simp [vertexComp_eq_matchingJoin]
  rw [heq, degree_matchingJoin_inr]
  by_cases hvy : H.Adj v y.1 <;>
    simpa [hvy] using degree_induce_compl_singleton_add H v y

/-- Vertex composition of two `k`-regular graphs is `k`-regular (L82). -/
theorem isRegularOfDegree_vertexComp [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) (u : V₁) (v : V₂)
    (f : G.neighborSet u ≃ H.neighborSet v) [DecidableRel (vertexComp G H u v f).Adj] :
    (vertexComp G H u v f).IsRegularOfDegree k := by
  rintro (x | y)
  · rw [degree_vertexComp_inl, hG.degree_eq x.1]
  · rw [degree_vertexComp_inr, hH.degree_eq y.1]

private lemma reachable_neighbor_induce_compl {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {u : V} (x : ↥({u} : Set V)ᶜ) :
    ∃ a : G.neighborSet u, ∃ ha : a.1 ∈ ({u} : Set V)ᶜ,
      (G.induce ({u} : Set V)ᶜ).Reachable x ⟨a.1, ha⟩ := by
  suffices ∀ {z c : V} (w : G.Walk z c) (hz : z ∈ ({c} : Set V)ᶜ),
      ∃ a : G.neighborSet c, ∃ ha : a.1 ∈ ({c} : Set V)ᶜ,
        (G.induce ({c} : Set V)ᶜ).Reachable ⟨z, hz⟩ ⟨a.1, ha⟩ from
    let ⟨w⟩ := hG x.1 u
    this w x.2
  intro z c w
  induction w with
  | nil => exact fun hz ↦ (hz rfl).elim
  | @cons a b c hab _ ih =>
    intro ha
    by_cases hbc : b = c
    · subst hbc
      exact ⟨⟨a, hab.symm⟩, ha, .refl _⟩
    · obtain ⟨v, hv, hrv⟩ := ih hbc
      exact ⟨v, hv, (Adj.reachable (show (G.induce ({c} : Set V)ᶜ).Adj ⟨a, ha⟩ ⟨b, hbc⟩ from
        hab)).trans hrv⟩

/-- Connectedness of `vertexComp G H u v f` when `G` is connected, `H \ {v}` is preconnected,
and `u` has at least one neighbor. -/
theorem vertexComp_connected_of_preconnected_right {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (u : V₁) (v : V₂) (hH_pre : (H.induce ({v} : Set V₂)ᶜ).Preconnected)
    (f : G.neighborSet u ≃ H.neighborSet v) (hne : (G.neighborSet u).Nonempty) :
    (vertexComp G H u v f).Connected := by
  have reach_of_inl : ∀ x : ↥({u} : Set V₁)ᶜ,
      ∃ y : ↥({v} : Set V₂)ᶜ, (vertexComp G H u v f).Reachable (.inl x) (.inr y) := by
    intro x
    obtain ⟨a, ha, hrx⟩ := reachable_neighbor_induce_compl hG x
    let y : ↥({v} : Set V₂)ᶜ := ⟨(f a).1, fun hv ↦
      (H.ne_of_adj ((H.mem_neighborSet _ _).mp (f a).2)).symm hv⟩
    have hmatch : (vertexComp G H u v f).Adj (.inl ⟨a.1, ha⟩) (.inr y) :=
      (vertexComp_adj_inl_inr _ _ _ _ _ _ _).mpr ⟨a.2, rfl⟩
    exact ⟨y, (hrx.map ⟨Sum.inl, fun hab ↦ hab⟩).trans hmatch.reachable⟩
  have hpre_inr : ∀ y₁ y₂ : ↥({v} : Set V₂)ᶜ,
      (vertexComp G H u v f).Reachable (.inr y₁) (.inr y₂) := fun y₁ y₂ ↦
    (hH_pre y₁ y₂).map ⟨Sum.inr, fun hab ↦ hab⟩
  have hnonempty : Nonempty (↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨.inl ⟨a, (G.ne_of_adj ((G.mem_neighborSet _ _).mp ha)).symm⟩⟩
  refine { preconnected := fun z₁ z₂ ↦ ?_, nonempty := hnonempty }
  rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
  · obtain ⟨y₁, h₁⟩ := reach_of_inl x₁
    obtain ⟨y₂, h₂⟩ := reach_of_inl x₂
    exact h₁.trans ((hpre_inr y₁ y₂).trans h₂.symm)
  · obtain ⟨y₁, h₁⟩ := reach_of_inl x₁
    exact h₁.trans (hpre_inr y₁ y₂)
  · obtain ⟨y₂, h₂⟩ := reach_of_inl x₂
    exact (hpre_inr y₁ y₂).trans h₂.symm
  · exact hpre_inr y₁ y₂

/-- Connectedness of `vertexComp G H u v f` when `G \ {u}` is preconnected, `H` is connected,
and `v` has at least one neighbor. -/
theorem vertexComp_connected_of_preconnected_left {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (u : V₁) (v : V₂) (hG_pre : (G.induce ({u} : Set V₁)ᶜ).Preconnected) (hH : H.Connected)
    (f : G.neighborSet u ≃ H.neighborSet v) (hne : (H.neighborSet v).Nonempty) :
    (vertexComp G H u v f).Connected := by
  have reach_of_inr : ∀ y : ↥({v} : Set V₂)ᶜ,
      ∃ x : ↥({u} : Set V₁)ᶜ, (vertexComp G H u v f).Reachable (.inr y) (.inl x) := by
    intro y
    obtain ⟨b, hb, hry⟩ := reachable_neighbor_induce_compl hH y
    let x : ↥({u} : Set V₁)ᶜ := ⟨(f.symm b).1, fun hu ↦
      (G.ne_of_adj ((G.mem_neighborSet _ _).mp (f.symm b).2)).symm hu⟩
    have hmatch : (vertexComp G H u v f).Adj (.inl x) (.inr ⟨b.1, hb⟩) :=
      (vertexComp_adj_inl_inr_iff_symm _ _ _ _ _ _ _).mpr ⟨b.2, rfl⟩
    exact ⟨x, (hry.map ⟨Sum.inr, fun hab ↦ hab⟩).trans hmatch.symm.reachable⟩
  have hpre_inl : ∀ x₁ x₂ : ↥({u} : Set V₁)ᶜ,
      (vertexComp G H u v f).Reachable (.inl x₁) (.inl x₂) := fun x₁ x₂ ↦
    (hG_pre x₁ x₂).map ⟨Sum.inl, fun hab ↦ hab⟩
  have hnonempty : Nonempty (↥({u} : Set V₁)ᶜ ⊕ ↥({v} : Set V₂)ᶜ) := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨.inr ⟨b, (H.ne_of_adj ((H.mem_neighborSet _ _).mp hb)).symm⟩⟩
  refine { preconnected := fun z₁ z₂ ↦ ?_, nonempty := hnonempty }
  rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
  · exact hpre_inl x₁ x₂
  · obtain ⟨x₂, h₂⟩ := reach_of_inr y₂
    exact (hpre_inl x₁ x₂).trans h₂.symm
  · obtain ⟨x₁, h₁⟩ := reach_of_inr y₁
    exact h₁.trans (hpre_inl x₁ x₂)
  · obtain ⟨x₁, h₁⟩ := reach_of_inr y₁
    obtain ⟨x₂, h₂⟩ := reach_of_inr y₂
    exact h₁.trans ((hpre_inl x₁ x₂).trans h₂.symm)

section VertexCompCospectral

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃] [Fintype V₄] [DecidableEq V₄]

private def induceComplEquiv {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} (g : G₁.neighborSet u ≃ G₂.neighborSet v) :
    ↥(Subtype.val ⁻¹' G₁.neighborSet u : Set ↥({u} : Set V₁)ᶜ) ≃
      ↥(Subtype.val ⁻¹' G₂.neighborSet v : Set ↥({v} : Set V₂)ᶜ) where
  toFun := fun ⟨x, hx⟩ ↦ ⟨⟨(g ⟨x.1, hx⟩).1, fun hv ↦
    (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp (g ⟨x.1, hx⟩).2)).symm hv⟩, (g ⟨x.1, hx⟩).2⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨⟨(g.symm ⟨y.1, hy⟩).1, fun hu ↦
    (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp (g.symm ⟨y.1, hy⟩).2)).symm hu⟩,
    (g.symm ⟨y.1, hy⟩).2⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (by simp))

private lemma areRemovalCospectralWith_induce_compl_of_replaceable
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {u : V₁} {v : V₂} {g : G₁.neighborSet u ≃ G₂.neighborSet v}
    (hrep : AreReplaceableVerticesWith G₁ G₂ u v g) :
    (G₁.induce ({u} : Set V₁)ᶜ).AreRemovalCospectralWith (G₂.induce ({v} : Set V₂)ᶜ)
      (Subtype.val ⁻¹' G₁.neighborSet u) (Subtype.val ⁻¹' G₂.neighborSet v)
      (induceComplEquiv g) := by
  classical
  have hins := hrep.areRemovalCospectralWith_insert
  have hind := hins.induce_compl ({u} : Finset V₁) ({v} : Finset V₂)
    (by simp) (by simp) fun ⟨x, hx⟩ ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx_mem
      · simp
      · have hne1 : x ≠ u := (G₁.ne_of_adj ((G₁.mem_neighborSet _ _).mp hx_mem)).symm
        have hne2 : (g ⟨x, hx_mem⟩).1 ≠ v :=
          (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp (g ⟨x, hx_mem⟩).2)).symm
        simp [closedNeighborEquiv_coe_of_mem _ _ g hx_mem, hne1, hne2]
  let e₁ : ↥({u} : Set V₁)ᶜ ≃ ↥(({u} : Finset V₁) : Set V₁)ᶜ :=
    Equiv.subtypeEquiv (Equiv.refl V₁) fun x ↦ by simp
  let e₂ : ↥({v} : Set V₂)ᶜ ≃ ↥(({v} : Finset V₂) : Set V₂)ᶜ :=
    Equiv.subtypeEquiv (Equiv.refl V₂) fun y ↦ by simp
  intro X Y hX hY hXY
  have hcos := hind (X.map e₁.toEmbedding) (Y.map e₂.toEmbedding)
    (fun z hz ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
      exact Set.mem_insert_of_mem u (hX ‹_›))
    (fun w hw ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
      exact Set.mem_insert_of_mem v (hY ‹_›))
    (fun ⟨⟨x, hxn⟩, hxins⟩ ↦ by
      have hne : x ≠ u := by simpa using hxn
      have hxN : x ∈ G₁.neighborSet u := (Set.mem_insert_iff.mp hxins).resolve_left hne
      let a₀ : ↥(Subtype.val ⁻¹' G₁.neighborSet u : Set ↥({u} : Set V₁)ᶜ) := ⟨⟨x, hne⟩, hxN⟩
      have ha₀ := hXY a₀
      have hLHS : (⟨x, hxn⟩ : ↥(({u} : Finset V₁) : Set V₁)ᶜ) ∈ X.map e₁.toEmbedding ↔
          a₀.1 ∈ X := by
        simp [e₁, a₀]
      have hcoe : (closedNeighborEquiv G₁ G₂ g ⟨x, hxins⟩).1 = (g ⟨x, hxN⟩).1 :=
        closedNeighborEquiv_coe_of_mem G₁ G₂ g hxN
      have hgv : (g ⟨x, hxN⟩).1 ≠ v :=
        (G₂.ne_of_adj ((G₂.mem_neighborSet _ _).mp (g ⟨x, hxN⟩).2)).symm
      have hRHS : (⟨(closedNeighborEquiv G₁ G₂ g ⟨x, hxins⟩).1,
            fun hmem ↦ hgv (by simpa [hcoe] using hmem)⟩ :
            ↥(({v} : Finset V₂) : Set V₂)ᶜ) ∈ Y.map e₂.toEmbedding ↔
          (induceComplEquiv g a₀).1 ∈ Y := by
        rw [Finset.mem_map]
        refine ⟨fun ⟨y, hy, hyeq⟩ ↦ ?_, fun hy ↦ ⟨_, hy, Subtype.ext hcoe.symm⟩⟩
        have hy' : y = (induceComplEquiv g a₀).1 :=
          Subtype.ext ((congrArg Subtype.val hyeq).trans hcoe)
        exact hy' ▸ hy
      exact hLHS.trans (ha₀.trans hRHS.symm))
  have iso₁ : (G₁.induce ({u} : Set V₁)ᶜ).induce (X : Set ↥({u} : Set V₁)ᶜ)ᶜ ≃g
      (G₁.induce (({u} : Finset V₁) : Set V₁)ᶜ).induce
        ((X.map e₁.toEmbedding : Finset _) : Set ↥(({u} : Finset V₁) : Set V₁)ᶜ)ᶜ :=
    RelIso.mk
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e₁ x, fun hm ↦ hx (by
          obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hm)
          exact (e₁.injective hae) ▸ ha)⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e₁.symm x, fun ha ↦
          hx (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, ha, by simp⟩))⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e₁.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e₁.apply_symm_apply _) }
      (fun {_ _} ↦ Iff.rfl)
  have iso₂ : (G₂.induce (({v} : Finset V₂) : Set V₂)ᶜ).induce
      ((Y.map e₂.toEmbedding : Finset _) : Set ↥(({v} : Finset V₂) : Set V₂)ᶜ)ᶜ ≃g
      (G₂.induce ({v} : Set V₂)ᶜ).induce (Y : Set ↥({v} : Set V₂)ᶜ)ᶜ :=
    RelIso.mk
      { toFun := fun ⟨y, hy⟩ ↦ ⟨e₂.symm y, fun hb ↦
          hy (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hb, by simp⟩))⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e₂ y, fun hm ↦ hy (by
          obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hm)
          exact (e₂.injective hbe) ▸ hb)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e₂.apply_symm_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e₂.symm_apply_apply _) }
      (fun {_ _} ↦ Iff.rfl)
  exact iso₁.areCospectral.trans (hcos.trans iso₂.areCospectral)

/-- **Vertex composition cospectrality theorem** (``): if `u` and `v` are replaceable
vertices of `G₁` and `G₂` along `g`, then for any graph `H`, vertex `h : V₃`, and neighborhood
bijection `f : G₁.neighborSet u ≃ H.neighborSet h`, the vertex compositions
`vertexComp G₁ H u h f` and `vertexComp G₂ H v h (g.symm.trans f)` are cospectral. -/
theorem AreReplaceableVerticesWith.vertexComp_areCospectral
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph V₃}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H.Adj]
    {u : V₁} {v : V₂} {g : G₁.neighborSet u ≃ G₂.neighborSet v}
    (hrep : AreReplaceableVerticesWith G₁ G₂ u v g)
    (h : V₃) (f : G₁.neighborSet u ≃ H.neighborSet h) :
    (vertexComp G₁ H u h f).AreCospectral (vertexComp G₂ H v h (g.symm.trans f)) := by
  classical
  have hr := areRemovalCospectralWith_induce_compl_of_replaceable hrep
  have hcos := hr.matchingJoin_areCospectral_left (H.induce ({h} : Set V₃)ᶜ)
    (vertexCompJoinEquiv G₁ H u h f)
  have heq : (induceComplEquiv g).symm.trans (vertexCompJoinEquiv G₁ H u h f) =
      vertexCompJoinEquiv G₂ H v h (g.symm.trans f) := by
    ext b; rfl
  have iso₁ : vertexComp G₁ H u h f ≃g
      (G₁.induce ({u} : Set V₁)ᶜ).matchingJoin (H.induce ({h} : Set V₃)ᶜ)
        (vertexCompJoinEquiv G₁ H u h f) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [vertexComp_eq_matchingJoin]
  have iso₂ : (G₂.induce ({v} : Set V₂)ᶜ).matchingJoin (H.induce ({h} : Set V₃)ᶜ)
        ((induceComplEquiv g).symm.trans (vertexCompJoinEquiv G₁ H u h f)) ≃g
      vertexComp G₂ H v h (g.symm.trans f) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by
      simp [heq, ← vertexComp_eq_matchingJoin]
  exact iso₁.areCospectral.trans (hcos.trans iso₂.areCospectral)

/-- Two-sided vertex composition cospectrality: combining replaceable vertices `(u₁, u₂, g)` of
`G₁, G₂` and `(v₁, v₂, h)` of `H₁, H₂` yields cospectral graphs
`vertexComp G₁ H₁ u₁ v₁ f` and `vertexComp G₂ H₂ u₂ v₂ ((g.symm.trans f).trans h)`. -/
theorem AreReplaceableVerticesWith.vertexComp_areCospectral_two
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph V₃} {H₂ : SimpleGraph V₄}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {u₁ : V₁} {u₂ : V₂} {g : G₁.neighborSet u₁ ≃ G₂.neighborSet u₂}
    {v₁ : V₃} {v₂ : V₄} {h : H₁.neighborSet v₁ ≃ H₂.neighborSet v₂}
    (hg : AreReplaceableVerticesWith G₁ G₂ u₁ u₂ g)
    (hh : AreReplaceableVerticesWith H₁ H₂ v₁ v₂ h)
    (f : G₁.neighborSet u₁ ≃ H₁.neighborSet v₁) :
    (vertexComp G₁ H₁ u₁ v₁ f).AreCospectral
      (vertexComp G₂ H₂ u₂ v₂ ((g.symm.trans f).trans h)) := by
  classical
  have hcos := (areRemovalCospectralWith_induce_compl_of_replaceable hg).matchingJoin_areCospectral
    (areRemovalCospectralWith_induce_compl_of_replaceable hh) (vertexCompJoinEquiv G₁ H₁ u₁ v₁ f)
  have heq : ((induceComplEquiv g).symm.trans (vertexCompJoinEquiv G₁ H₁ u₁ v₁ f)).trans
      (induceComplEquiv h) = vertexCompJoinEquiv G₂ H₂ u₂ v₂ ((g.symm.trans f).trans h) := by
    ext b; rfl
  have iso₁ : vertexComp G₁ H₁ u₁ v₁ f ≃g
      (G₁.induce ({u₁} : Set V₁)ᶜ).matchingJoin (H₁.induce ({v₁} : Set V₃)ᶜ)
        (vertexCompJoinEquiv G₁ H₁ u₁ v₁ f) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by simp [vertexComp_eq_matchingJoin]
  have iso₂ : (G₂.induce ({u₂} : Set V₂)ᶜ).matchingJoin (H₂.induce ({v₂} : Set V₄)ᶜ)
        (((induceComplEquiv g).symm.trans (vertexCompJoinEquiv G₁ H₁ u₁ v₁ f)).trans
          (induceComplEquiv h)) ≃g
      vertexComp G₂ H₂ u₂ v₂ ((g.symm.trans f).trans h) :=
    RelIso.mk (Equiv.refl _) fun {a b} ↦ by
      simp [heq, ← vertexComp_eq_matchingJoin]
  exact iso₁.areCospectral.trans (hcos.trans iso₂.areCospectral)

end VertexCompCospectral

end VertexComp

end Papers.arxiv_2110_04985
