module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Miller, Branden Stone, "Classifying
   Nearly Complete Intersection Ideals Generated in Degree Two", arXiv:2101.07901 (v1),
   https://arxiv.org/abs/2101.07901. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

/-!
# Vertex Inversion and Combinatorial NCI Graph Theory

This module develops the combinatorial graph theory of disjoint unions of edges and singletons,
vertex inversions, and combinatorial nearly complete intersection (NCI) graphs from Miller and
Stone (`arXiv:2101.07901v1`):

1. **Disjoint unions of edges and singletons**: `IsEdgeSingletonUnion G` characterizes simple
   graphs whose connected components are singletons `{v}` or isolated edges `{u, w}`, proved
   equivalent to every vertex having at most one neighbor (`isEdgeSingletonUnion_iff_forall_adj_eq`,
   `isEdgeSingletonUnion_iff_forall_subsingleton_neighborSet`,
   `isEdgeSingletonUnion_iff_forall_ncard_neighborSet_le_one`,
   `isEdgeSingletonUnion_iff_forall_degree_le_one`) and to pairwise vertex-disjointness of distinct
   edges (`isEdgeSingletonUnion_iff_pairwise_disjoint_edgeSet`).
2. **Vertex inversion**: `vertexInversion G v` ($\mathscr{I}(v, G)$) on `{w : V // w ≠ v}` retains
   only edges of `G` between vertices non-adjacent to `v`, isolating every neighbor of `v` in `G`
   (`neighborSet_vertexInversion_eq_empty_of_adj`) and identifying the remaining induced subgraph
   with `G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}` (`vertexInversionInduceIso`).
3. **Combinatorial NCI property**: `IsInversionNCI G` encodes the graph-theoretic NCI condition
   (`¬ IsEdgeSingletonUnion G` while `IsEdgeSingletonUnion (vertexInversion G v)` for all `v`),
   implying non-isolation (`IsInversionNCI.nonempty_neighborSet`), connectedness on arbitrary vertex
   types (`IsInversionNCI.connected`), NCI status for complete graphs (`isInversionNCI_top`) and
   connected graphs on `3` or `4` vertices (`isInversionNCI_of_card_eq_three_or_four`), and
   non-NCI status when `|V| ≤ 2` (`not_isInversionNCI_of_card_le_two`).

## Main declarations

- `Papers.arxiv_2101_07901.IsEdgeSingletonUnion`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_iff_forall_adj_eq`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_iff_forall_subsingleton_neighborSet`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_iff_pairwise_disjoint_edgeSet`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_iff_forall_ncard_neighborSet_le_one`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_iff_forall_degree_le_one`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_of_card_le_two`,
  `Papers.arxiv_2101_07901.not_isEdgeSingletonUnion_of_three_le_card`
- `Papers.arxiv_2101_07901.vertexInversion`,
  `Papers.arxiv_2101_07901.vertexInversion_adj`,
  `Papers.arxiv_2101_07901.neighborSet_vertexInversion_eq_empty_of_adj`,
  `Papers.arxiv_2101_07901.vertexInversionInduceIso`,
  `Papers.arxiv_2101_07901.vertexInversionIso`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_vertexInversion_iff`,
  `Papers.arxiv_2101_07901.isEdgeSingletonUnion_vertexInversion_iff_induce`
- `Papers.arxiv_2101_07901.IsInversionNCI`,
  `Papers.arxiv_2101_07901.IsInversionNCI.nonempty_neighborSet`,
  `Papers.arxiv_2101_07901.IsInversionNCI.connected`,
  `Papers.arxiv_2101_07901.isInversionNCI_top`,
  `Papers.arxiv_2101_07901.not_isInversionNCI_of_card_le_two`,
  `Papers.arxiv_2101_07901.isInversionNCI_of_card_eq_three_or_four`

## Source correspondence

Corresponds to `arXiv:2101.07901v1`:
- Section 2, Lemma 2.3 (``, combinatorial graph side): `IsEdgeSingletonUnion` and
  its neighborhood, degree, and disjoint-edge characterizations.
- Section 3, Definition 3.1 (``): `vertexInversion`,
  `neighborSet_vertexInversion_eq_empty_of_adj`, `vertexInversionInduceIso`,
  `isEdgeSingletonUnion_vertexInversion_iff`, `isEdgeSingletonUnion_vertexInversion_iff_induce`.
- Section 3, Lemma 3.2 (``, combinatorial side) and Corollary 3.3:
  `IsInversionNCI`, `IsInversionNCI.nonempty_neighborSet`, `IsInversionNCI.connected`.
- Section 3, Proposition 3.5 (combinatorial side) and Proposition 3.6 (``):
  `isInversionNCI_top`, `not_isInversionNCI_of_card_le_two`,
  `isInversionNCI_of_card_eq_three_or_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_07901

open SimpleGraph

/-! ### 1. Disjoint Unions of Edges and Singletons -/

section EdgeSingletonUnion

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is a **disjoint union of edges and singletons** if every connected
component of `G` has vertex support equal either to a singleton `{v}` or to an adjacent pair
`{u, w}` with `G.Adj u w`. -/
def IsEdgeSingletonUnion (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent,
    (∃ v : V, C.supp = {v}) ∨ (∃ u w : V, G.Adj u w ∧ C.supp = {u, w})

/-- Definitional unfolding of `IsEdgeSingletonUnion`. -/
theorem isEdgeSingletonUnion_def (G : SimpleGraph V) :
    IsEdgeSingletonUnion G =
      ∀ C : G.ConnectedComponent,
        (∃ v : V, C.supp = {v}) ∨ (∃ u w : V, G.Adj u w ∧ C.supp = {u, w}) := rfl

/-- Characterization of `IsEdgeSingletonUnion` via component supports. -/
@[simp, grind =] theorem isEdgeSingletonUnion_iff :
    IsEdgeSingletonUnion G ↔
      ∀ C : G.ConnectedComponent,
        (∃ v : V, C.supp = {v}) ∨ (∃ u w : V, G.Adj u w ∧ C.supp = {u, w}) := Iff.rfl

/-- A simple graph is a disjoint union of edges and singletons if and only if no vertex is
adjacent to two distinct vertices. -/
theorem isEdgeSingletonUnion_iff_forall_adj_eq :
    IsEdgeSingletonUnion G ↔ ∀ v u w : V, G.Adj v u → G.Adj v w → u = w := by
  refine ⟨fun h v u w hvu hvw ↦ ?_, fun h C ↦ ?_⟩
  · let C := G.connectedComponentMk v
    have hvC : v ∈ C.supp := rfl
    have huC : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hvC hvu
    have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp hvC hvw
    rcases h C with ⟨x, hx⟩ | ⟨a, b, _, hab⟩
    · rw [hx, Set.mem_singleton_iff] at hvC huC
      exact absurd (hvC.trans huC.symm) (G.ne_of_adj hvu)
    · rw [hab, Set.mem_insert_iff, Set.mem_singleton_iff] at hvC huC hwC
      have hne_vu : v ≠ u := G.ne_of_adj hvu
      have hne_vw : v ≠ w := G.ne_of_adj hvw
      rcases hvC with rfl | rfl
      · exact (huC.resolve_left hne_vu.symm).trans (hwC.resolve_left hne_vw.symm).symm
      · exact (huC.resolve_right hne_vu.symm).trans (hwC.resolve_right hne_vw.symm).symm
  · refine ConnectedComponent.ind (fun v ↦ ?_) C
    by_cases hex : ∃ w : V, G.Adj v w
    · obtain ⟨w, hvw⟩ := hex
      refine Or.inr ⟨v, w, hvw, Set.ext fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
      · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz
        obtain ⟨p⟩ := hz.symm
        suffices ∀ {x y : V}, G.Walk x y → x ∈ ({v, w} : Set V) → y ∈ ({v, w} : Set V) from
          this p (Or.inl rfl)
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          rintro (rfl | rfl)
          · exact ih (Or.inr (h a b w hab hvw))
          · exact ih (Or.inl (h a b v hab hvw.symm))
      · rintro (rfl | rfl)
        · rfl
        · exact (G.connectedComponentMk v).mem_supp_of_adj_mem_supp rfl hvw
    · push Not at hex
      refine Or.inl ⟨v, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ rfl⟩⟩
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz
      obtain ⟨p⟩ := hz.symm
      cases p with
      | nil => rfl
      | cons hab _ => exact absurd hab (hex _)

/-- A simple graph is a disjoint union of edges and singletons if and only if every vertex has a
subsingleton open neighborhood. -/
theorem isEdgeSingletonUnion_iff_forall_subsingleton_neighborSet :
    IsEdgeSingletonUnion G ↔ ∀ v : V, (G.neighborSet v).Subsingleton := by
  rw [isEdgeSingletonUnion_iff_forall_adj_eq]
  exact ⟨fun h v _ hu _ hw ↦ h v _ _ hu hw, fun h v _ _ hu hw ↦ h v hu hw⟩

/-- Any subgraph of a disjoint union of edges and singletons is also a disjoint union of edges and
singletons. -/
theorem IsEdgeSingletonUnion.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : IsEdgeSingletonUnion G₂) : IsEdgeSingletonUnion G₁ :=
  isEdgeSingletonUnion_iff_forall_adj_eq.mpr fun v u w hu hw ↦
    isEdgeSingletonUnion_iff_forall_adj_eq.mp h v u w (hle hu) (hle hw)

/-- A simple graph is a disjoint union of edges and singletons if and only if distinct edges in
`G.edgeSet` share no common endpoint. -/
theorem isEdgeSingletonUnion_iff_pairwise_disjoint_edgeSet :
    IsEdgeSingletonUnion G ↔
      G.edgeSet.Pairwise fun e₁ e₂ ↦ Disjoint {v : V | v ∈ e₁} {v : V | v ∈ e₂} := by
  rw [isEdgeSingletonUnion_iff_forall_adj_eq]
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_,
    fun h v u w hvu hvw ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    rw [mem_edgeSet] at he₁ he₂
    rw [h v u w he₁ he₂]
  · by_contra huw
    have hne : s(v, u) ≠ s(v, w) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw rfl
      · exact G.loopless.irrefl _ hvu
    exact Set.disjoint_left.mp (h (G.mem_edgeSet.mpr hvu) (G.mem_edgeSet.mpr hvw) hne)
      (Sym2.mem_mk_left v u) (Sym2.mem_mk_left v w)

/-- On a finite vertex type, `IsEdgeSingletonUnion G` holds if and only if every vertex has at
most one neighbor (`(G.neighborSet v).ncard ≤ 1`). -/
theorem isEdgeSingletonUnion_iff_forall_ncard_neighborSet_le_one [Finite V] :
    IsEdgeSingletonUnion G ↔ ∀ v : V, (G.neighborSet v).ncard ≤ 1 := by
  rw [isEdgeSingletonUnion_iff_forall_subsingleton_neighborSet]
  exact forall_congr' fun v ↦ Set.ncard_le_one_iff_subsingleton.symm

/-- On a finite vertex type with decidable adjacency, `IsEdgeSingletonUnion G` holds if and only
if every vertex has degree at most `1`. -/
theorem isEdgeSingletonUnion_iff_forall_degree_le_one [Fintype V] [DecidableRel G.Adj] :
    IsEdgeSingletonUnion G ↔ ∀ v : V, G.degree v ≤ 1 := by
  rw [isEdgeSingletonUnion_iff_forall_ncard_neighborSet_le_one]
  exact forall_congr' fun v ↦ by rw [ncard_neighborSet]

/-- The empty graph `⊥` on any vertex type is a disjoint union of edges and singletons. -/
theorem isEdgeSingletonUnion_bot : IsEdgeSingletonUnion (⊥ : SimpleGraph V) :=
  isEdgeSingletonUnion_iff_forall_adj_eq.mpr fun _ _ _ h ↦ False.elim h

/-- Graph isomorphisms preserve `IsEdgeSingletonUnion`. -/
theorem isEdgeSingletonUnion_iff_of_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    IsEdgeSingletonUnion G ↔ IsEdgeSingletonUnion H := by
  simp only [isEdgeSingletonUnion_iff_forall_adj_eq]
  refine ⟨fun h v u w hvu hvw ↦ ?_, fun h v u w hvu hvw ↦ e.injective ?_⟩
  · exact e.symm.injective <| h (e.symm v) (e.symm u) (e.symm w)
      (by simpa using e.symm.map_adj_iff.mpr hvu) (by simpa using e.symm.map_adj_iff.mpr hvw)
  · exact h (e v) (e u) (e w) (e.map_adj_iff.mpr hvu) (e.map_adj_iff.mpr hvw)

/-- Every graph on at most two vertices is a disjoint union of edges and singletons. -/
theorem isEdgeSingletonUnion_of_card_le_two [Fintype V] (hcard : Fintype.card V ≤ 2) :
    IsEdgeSingletonUnion G := by
  rw [isEdgeSingletonUnion_iff_forall_adj_eq]
  intro v u w hvu hvw
  by_contra huw
  have hle : ({v, u, w} : Set V).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card,
    Set.ncard_insert_of_notMem (by simp [G.ne_of_adj hvu, G.ne_of_adj hvw]),
    Set.ncard_pair huw] at hle
  omega

/-- No connected finite graph on at least three vertices is a disjoint union of edges and
singletons. -/
theorem not_isEdgeSingletonUnion_of_three_le_card [Fintype V] (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) : ¬ IsEdgeSingletonUnion G := by
  intro h
  obtain ⟨v₀⟩ := hG.nonempty
  let C := G.connectedComponentMk v₀
  have hsupp : C.supp = Set.univ := Set.ext fun z ↦ by
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact ConnectedComponent.sound (hG.preconnected z v₀)
  have hncard : C.supp.ncard = Fintype.card V := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  rcases h C with ⟨v, hv⟩ | ⟨u, w, _, huw⟩
  · rw [hv, Set.ncard_singleton] at hncard; omega
  · have hle : C.supp.ncard ≤ 2 := huw ▸ (Set.ncard_insert_le u {w}).trans (by simp)
    omega

end EdgeSingletonUnion

/-! ### 2. Vertex Inversion -/

section VertexInversion

variable {V : Type*} {G : SimpleGraph V}

/-- The **vertex inversion** `vertexInversion G v` ($\mathscr{I}(v, G)$) of a simple graph `G` at a
vertex `v : V` is the simple graph on `{w : V // w ≠ v}` in which two vertices are adjacent if and
only if they are adjacent in `G` and neither is adjacent to `v` in `G`. -/
def vertexInversion (G : SimpleGraph V) (v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj x y := G.Adj x.1 y.1 ∧ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Definitional unfolding of adjacency in `vertexInversion`. -/
theorem vertexInversion_def (G : SimpleGraph V) (v : V) :
    (vertexInversion G v).Adj = fun x y ↦ G.Adj x.1 y.1 ∧ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := rfl

/-- Characterization of adjacency in `vertexInversion G v`. -/
@[simp, grind =] theorem vertexInversion_adj {v : V} (x y : {w : V // w ≠ v}) :
    (vertexInversion G v).Adj x y ↔ G.Adj x.1 y.1 ∧ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := Iff.rfl

/-- Decidable adjacency instance for `vertexInversion`. -/
instance instDecidableRelVertexInversionAdj [DecidableRel G.Adj] (v : V) :
    DecidableRel (vertexInversion G v).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1))

/-- Inverting any vertex of the empty graph `⊥` yields `⊥`. -/
@[simp] theorem vertexInversion_bot (v : V) : vertexInversion (⊥ : SimpleGraph V) v = ⊥ := by
  ext x y; simp

/-- Inverting any vertex of the complete graph `⊤` yields `⊥`, since every other vertex is
adjacent to `v`. -/
@[simp] theorem vertexInversion_top (v : V) : vertexInversion (⊤ : SimpleGraph V) v = ⊥ := by
  ext x y; simp [x.2.symm]

/-- Every neighbor of `v` in `G` becomes an isolated vertex in `vertexInversion G v`. -/
theorem neighborSet_vertexInversion_eq_empty_of_adj {v : V} {x : {w : V // w ≠ v}}
    (hx : G.Adj v x.1) : (vertexInversion G v).neighborSet x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hy.2.1 hx

/-- On vertices non-adjacent to `v` in `G`, `vertexInversion G v` is canonically isomorphic to
the induced subgraph `G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}`. -/
def vertexInversionInduceIso (G : SimpleGraph V) (v : V) :
    (vertexInversion G v).induce {x : {w : V // w ≠ v} | ¬ G.Adj v x.1} ≃g
      G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype, vertexInversion_adj]
    exact ⟨fun h ↦ ⟨h, x.2, y.2⟩, fun h ↦ h.1⟩

/-- Forward evaluation of `vertexInversionInduceIso`. -/
@[simp] theorem vertexInversionInduceIso_apply (G : SimpleGraph V) (v : V)
    (x : {x : {w : V // w ≠ v} | ¬ G.Adj v x.1}) :
    (vertexInversionInduceIso G v x).1 = x.1.1 := rfl

/-- Inverse evaluation of `vertexInversionInduceIso`. -/
@[simp] theorem vertexInversionInduceIso_symm_apply (G : SimpleGraph V) (v : V)
    (y : {w : V | w ≠ v ∧ ¬ G.Adj v w}) :
    ((vertexInversionInduceIso G v).symm y).1.1 = y.1 := rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between `vertexInversion G v` and
`vertexInversion H (e v)`. -/
def vertexInversionIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    vertexInversion G v ≃g vertexInversion H (e v) where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (by simpa using congrArg e h)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by simp [e.map_adj_iff]

/-- Forward evaluation of `vertexInversionIso`. -/
@[simp] theorem vertexInversionIso_apply {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    (x : {w : V // w ≠ v}) : (vertexInversionIso e v x).1 = e x.1 := rfl

/-- Inverse evaluation of `vertexInversionIso`. -/
@[simp] theorem vertexInversionIso_symm_apply {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (y : {w : W // w ≠ e v}) :
    ((vertexInversionIso e v).symm y).1 = e.symm y.1 := rfl

/-- The vertex inversion `vertexInversion G v` is a disjoint union of edges and singletons if and
only if there do not exist three vertices `w, w', w''` (`w' ≠ w''`) in `V`, all distinct from `v`
and non-adjacent to `v`, with `G.Adj w w'` and `G.Adj w w''`. -/
theorem isEdgeSingletonUnion_vertexInversion_iff {v : V} :
    IsEdgeSingletonUnion (vertexInversion G v) ↔
      ¬ ∃ w w' w'' : V, w ≠ v ∧ w' ≠ v ∧ w'' ≠ v ∧ w' ≠ w'' ∧
        ¬ G.Adj v w ∧ ¬ G.Adj v w' ∧ ¬ G.Adj v w'' ∧ G.Adj w w' ∧ G.Adj w w'' := by
  rw [isEdgeSingletonUnion_iff_forall_adj_eq]
  refine ⟨fun h ⟨w, w', w'', hw, hw', hw'', hne, hnv, hnv', hnv'', hadj', hadj''⟩ ↦ hne ?_,
    fun h ⟨w, hw⟩ ⟨w', hw'⟩ ⟨w'', hw''⟩ ⟨hadj', hnv, hnv'⟩ ⟨hadj'', _, hnv''⟩ ↦ Subtype.ext ?_⟩
  · exact congrArg Subtype.val
      (h ⟨w, hw⟩ ⟨w', hw'⟩ ⟨w'', hw''⟩ ⟨hadj', hnv, hnv'⟩ ⟨hadj'', hnv, hnv''⟩)
  · by_contra hne
    exact h ⟨w, w', w'', hw, hw', hw'', hne, hnv, hnv', hnv'', hadj', hadj''⟩

/-- Universal form of `isEdgeSingletonUnion_vertexInversion_iff`. -/
theorem isEdgeSingletonUnion_vertexInversion_iff_forall {v : V} :
    IsEdgeSingletonUnion (vertexInversion G v) ↔
      ∀ w w' w'' : V, w ≠ v → w' ≠ v → w'' ≠ v →
        ¬ G.Adj v w → ¬ G.Adj v w' → ¬ G.Adj v w'' → G.Adj w w' → G.Adj w w'' → w' = w'' := by
  rw [isEdgeSingletonUnion_vertexInversion_iff]
  exact ⟨fun h w w' w'' hw hw' hw'' hnv hnv' hnv'' hadj' hadj'' ↦
      by_contra fun hne ↦ h ⟨w, w', w'', hw, hw', hw'', hne, hnv, hnv', hnv'', hadj', hadj''⟩,
    fun h ⟨w, w', w'', hw, hw', hw'', hne, hnv, hnv', hnv'', hadj', hadj''⟩ ↦
      hne (h w w' w'' hw hw' hw'' hnv hnv' hnv'' hadj' hadj'')⟩

/-- The vertex inversion `vertexInversion G v` is a disjoint union of edges and singletons if and
only if the induced subgraph `G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}` is a disjoint union of
edges and singletons. -/
theorem isEdgeSingletonUnion_vertexInversion_iff_induce {v : V} :
    IsEdgeSingletonUnion (vertexInversion G v) ↔
      IsEdgeSingletonUnion (G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}) := by
  rw [isEdgeSingletonUnion_vertexInversion_iff_forall, isEdgeSingletonUnion_iff_forall_adj_eq]
  exact ⟨fun h ⟨w, hw, hnv⟩ ⟨w', hw', hnv'⟩ ⟨w'', hw'', hnv''⟩ hadj' hadj'' ↦
      Subtype.ext (h w w' w'' hw hw' hw'' hnv hnv' hnv'' hadj' hadj''),
    fun h w w' w'' hw hw' hw'' hnv hnv' hnv'' hadj' hadj'' ↦
      congrArg Subtype.val (h ⟨w, hw, hnv⟩ ⟨w', hw', hnv'⟩ ⟨w'', hw'', hnv''⟩ hadj' hadj'')⟩

end VertexInversion

/-! ### 3. Combinatorial NCI Graph Property and Structural Consequences -/

section InversionNCI

variable {V : Type*} {G : SimpleGraph V}

/-- Combinatorial **nearly complete intersection (NCI)** property on a simple graph `G`:
`G` is not a disjoint union of edges and singletons, while for every vertex `v : V`, the vertex
inversion `vertexInversion G v` is a disjoint union of edges and singletons. -/
def IsInversionNCI (G : SimpleGraph V) : Prop :=
  ¬ IsEdgeSingletonUnion G ∧ ∀ v : V, IsEdgeSingletonUnion (vertexInversion G v)

/-- Definitional unfolding of `IsInversionNCI`. -/
theorem isInversionNCI_def (G : SimpleGraph V) :
    IsInversionNCI G =
      (¬ IsEdgeSingletonUnion G ∧ ∀ v : V, IsEdgeSingletonUnion (vertexInversion G v)) := rfl

/-- Characterization of `IsInversionNCI`. -/
@[simp, grind =] theorem isInversionNCI_iff :
    IsInversionNCI G ↔
      ¬ IsEdgeSingletonUnion G ∧ ∀ v : V, IsEdgeSingletonUnion (vertexInversion G v) := Iff.rfl

/-- A graph satisfying `IsInversionNCI` is not a disjoint union of edges and singletons. -/
theorem IsInversionNCI.not_isEdgeSingletonUnion (hG : IsInversionNCI G) :
    ¬ IsEdgeSingletonUnion G := hG.1

/-- In a graph satisfying `IsInversionNCI`, every vertex inversion is a disjoint union of edges
and singletons. -/
theorem IsInversionNCI.isEdgeSingletonUnion_vertexInversion (hG : IsInversionNCI G) (v : V) :
    IsEdgeSingletonUnion (vertexInversion G v) := hG.2 v

/-- Graph isomorphisms preserve `IsInversionNCI`. -/
theorem isInversionNCI_iff_of_iso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    IsInversionNCI G ↔ IsInversionNCI H := by
  refine and_congr (isEdgeSingletonUnion_iff_of_iso e).not ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have h' :=
      (isEdgeSingletonUnion_iff_of_iso (vertexInversionIso e (e.symm w))).mp (h (e.symm w))
    exact e.apply_symm_apply w ▸ h'
  · exact (isEdgeSingletonUnion_iff_of_iso (vertexInversionIso e v)).mpr (h (e v))

/-- No graph satisfying `IsInversionNCI` has an isolated vertex: every vertex has at least one
neighbor in `G`. -/
theorem IsInversionNCI.nonempty_neighborSet (hG : IsInversionNCI G) (v : V) :
    (G.neighborSet v).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hnadj : ∀ x : V, ¬ G.Adj v x := fun x hx ↦ Set.eq_empty_iff_forall_notMem.mp hemp x hx
  apply hG.1
  rw [isEdgeSingletonUnion_iff_forall_adj_eq]
  intro w w' w'' hww' hww''
  exact isEdgeSingletonUnion_vertexInversion_iff_forall.mp (hG.2 v) w w' w''
    (fun h ↦ hnadj w' (h ▸ hww')) (fun h ↦ hnadj w (h ▸ hww'.symm))
    (fun h ↦ hnadj w (h ▸ hww''.symm)) (hnadj w) (hnadj w') (hnadj w'') hww' hww''

/-- Any graph admitting an isolated vertex fails `IsInversionNCI`. -/
theorem not_isInversionNCI_of_neighborSet_eq_empty {v : V} (hv : G.neighborSet v = ∅) :
    ¬ IsInversionNCI G :=
  fun hG ↦ (hG.nonempty_neighborSet v).ne_empty hv

/-- Every graph satisfying `IsInversionNCI` is connected (on an arbitrary vertex type `V`). -/
theorem IsInversionNCI.connected (hG : IsInversionNCI G) : G.Connected := by
  have hnotall : ¬ ∀ v u w : V, G.Adj v u → G.Adj v w → u = w :=
    fun hall ↦ hG.1 (isEdgeSingletonUnion_iff_forall_adj_eq.mpr hall)
  push Not at hnotall
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hnotall
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨a⟩ }
  by_contra huv
  have hna : ¬ G.Reachable u a ∨ ¬ G.Reachable v a := by
    by_contra hboth; push Not at hboth; exact huv (hboth.1.trans hboth.2.symm)
  have contra : ∀ z : V, ¬ G.Reachable z a → False := fun z hza ↦
    hbc <| isEdgeSingletonUnion_vertexInversion_iff_forall.mp (hG.2 z) a b c
      (fun h ↦ hza (h ▸ .refl _)) (fun h ↦ hza (h ▸ hab.symm.reachable))
      (fun h ↦ hza (h ▸ hac.symm.reachable)) (fun h ↦ hza h.reachable)
      (fun h ↦ hza (h.reachable.trans hab.symm.reachable))
      (fun h ↦ hza (h.reachable.trans hac.symm.reachable)) hab hac
  exact hna.elim (contra u) (contra v)

/-- Every complete graph on more than two vertices satisfies `IsInversionNCI`. -/
theorem isInversionNCI_top [Fintype V] (hcard : 2 < Fintype.card V) :
    IsInversionNCI (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨not_isEdgeSingletonUnion_of_three_le_card connected_top (by omega), fun v ↦ ?_⟩
  rw [vertexInversion_top]
  exact isEdgeSingletonUnion_bot

/-- No graph on at most two vertices satisfies `IsInversionNCI`. -/
theorem not_isInversionNCI_of_card_le_two [Fintype V] (hcard : Fintype.card V ≤ 2) :
    ¬ IsInversionNCI G :=
  fun hG ↦ hG.1 (isEdgeSingletonUnion_of_card_le_two hcard)

/-- Every connected graph on `3` or `4` vertices satisfies `IsInversionNCI`. -/
theorem isInversionNCI_of_card_eq_three_or_four [Fintype V] (hG : G.Connected)
    (hcard : Fintype.card V = 3 ∨ Fintype.card V = 4) : IsInversionNCI G := by
  refine ⟨not_isEdgeSingletonUnion_of_three_le_card hG (by omega), fun v ↦ ?_⟩
  rw [isEdgeSingletonUnion_vertexInversion_iff]
  rintro ⟨w, w', w'', hw, hw', hw'', hne, hnv, hnv', hnv'', hadj', hadj''⟩
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact hw rfl
  | @cons _ u _ hvu _ =>
    have hle : ({v, u, w, w', w''} : Set V).ncard ≤ (Set.univ : Set V).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_insert_of_notMem
        (by simp [G.ne_of_adj hvu, hw.symm, hw'.symm, hw''.symm]),
      Set.ncard_insert_of_notMem
        (by simp [show u ≠ w from fun h ↦ hnv (h ▸ hvu),
          show u ≠ w' from fun h ↦ hnv' (h ▸ hvu),
          show u ≠ w'' from fun h ↦ hnv'' (h ▸ hvu)]),
      Set.ncard_insert_of_notMem (by simp [G.ne_of_adj hadj', G.ne_of_adj hadj'']),
      Set.ncard_pair hne] at hle
    omega

end InversionNCI

end Papers.arxiv_2101_07901

end
