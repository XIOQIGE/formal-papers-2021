module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krzyziński, Paweł Rzążewski, Szymon
   Tur, "Coloring squares of planar graphs with small maximum degree", arXiv:2105.11235,
   https://arxiv.org/abs/2105.11235. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2105_11235.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith

/-!
# Planar Graph Surgeries, Rotation Faces, and Fan Decompositions (`arXiv:2105.11235v1`)

Establishes minor-based planarity, size, maximum-degree, and distance-2 preservation properties for
vertex deletions, edge deletions, and star-neighbor edge additions (`G - v + x y₁ + ...`) used in
Section 3, together with face-length bounds, triangle characterizations, incident-face counting,
Euler's initial-charge identity, and `Fan` decompositions around vertices incident to a `4⁺`-face
on `2`-connected planar graphs.

## Main declarations

* `isWagnerPlanar_deleteVertex`, `isWagnerPlanar_deleteEdges`, `starAddEdgesGraph`,
  `isMinor_starAddEdgesGraph`, `isWagnerPlanar_starAddEdgesGraph`,
  `isWagnerPlanar_deleteVertex_addEdge`, `isWagnerPlanar_deleteVertex_addTwoEdges`.
* `card_add_edgeFinset_deleteVertex_lt`, `maxDegree_deleteVertex_le`,
  `card_add_edgeFinset_deleteEdge_lt`, `maxDegree_deleteEdges_le`,
  `card_add_edgeFinset_starAddEdgesGraph_lt`, `maxDegree_starAddEdgesGraph_le`,
  `maxDegree_deleteVertex_addEdge_le`, `maxDegree_deleteVertex_addTwoEdges_le`,
  `distLeTwo_starAddEdgesGraph_of_neighbors`.
* `three_le_faceLen`, `exists_planarRotation_of_isWagnerPlanar`, `facePerm_inv_fst_eq_snd`,
  `three_face_triangle`, `card_incidentFaces_eq_degree`, `sum_initCharge_eq_neg_eight`.
* `Fan`, `fans`, `sum_fan_len_add_one_le_degree`, `exists_fan_mem_outerVerts_of_isBadNeighbor`.
-/

public section

open Equiv Equiv.Perm Finset SimpleGraph TauCeti

namespace Papers.arxiv_2105_11235

/-! ### 1. Minor-Based Planarity and Bounds for Vertex/Edge Surgeries -/

section PlanarSurgery

variable {V : Type*}

/-- Deleting a vertex `v` preserves Wagner planarity. -/
theorem isWagnerPlanar_deleteVertex {G : SimpleGraph V} (hG : G.IsWagnerPlanar) (v : V) :
    (G.induce ({v}ᶜ : Set V)).IsWagnerPlanar :=
  hG.of_isMinor (G.isMinor_induce ({v}ᶜ : Set V))

/-- Deleting any set of edges preserves Wagner planarity. -/
theorem isWagnerPlanar_deleteEdges {G : SimpleGraph V} (hG : G.IsWagnerPlanar)
    (E' : Set (Sym2 V)) : (G.deleteEdges E').IsWagnerPlanar :=
  hG.of_isMinor (IsMinor.of_le (G.deleteEdges_le E'))

/-- The graph on `{v}ᶜ` obtained by deleting `v` from `G` and adding edges from `x` to each vertex
in `S` (ignoring any self-loop at `x`). -/
def starAddEdgesGraph (G : SimpleGraph V) (v x : V) (S : Finset V) :
    SimpleGraph ({v}ᶜ : Set V) where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 ∈ S) ∨ (b.1 = x ∧ a.1 ∈ S))
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, hadj | ⟨hax, hbS⟩ | ⟨hbx, haS⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hax, hbS⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hbx, haS⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem starAddEdgesGraph_adj (G : SimpleGraph V) (v x : V) (S : Finset V)
    (a b : ({v}ᶜ : Set V)) :
    (starAddEdgesGraph G v x S).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 ∈ S) ∨ (b.1 = x ∧ a.1 ∈ S)) := by
  unfold starAddEdgesGraph; rfl

/-- When `x ∉ S`, the `a ≠ b` guard in `starAddEdgesGraph` is redundant. -/
theorem starAddEdgesGraph_adj_of_notMem (G : SimpleGraph V) (v x : V) {S : Finset V}
    (hxS : x ∉ S) (a b : ({v}ᶜ : Set V)) :
    (starAddEdgesGraph G v x S).Adj a b ↔
      (G.induce ({v}ᶜ : Set V)).Adj a b ∨ (a.1 = x ∧ b.1 ∈ S) ∨ (b.1 = x ∧ a.1 ∈ S) := by
  rw [starAddEdgesGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with hadj | ⟨hax, haS⟩ | ⟨hax, haS⟩
  · exact G.loopless.irrefl a.1 hadj
  · exact hxS (hax ▸ haS)
  · exact hxS (hax ▸ haS)

instance instDecidableRelStarAddEdgesGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v x : V) (S : Finset V) :
    DecidableRel (starAddEdgesGraph G v x S).Adj := fun a b ↦
  decidable_of_iff' _ (starAddEdgesGraph_adj G v x S a b)

/-- Canonical bijection `{v}ᶜ ≃ Quotient (edgeSetoid s(v, x))` when `v ≠ x`. -/
noncomputable def complSingletonContractEquiv {v x : V} (hvx : v ≠ x) :
    ({v}ᶜ : Set V) ≃ Quotient (edgeSetoid s(v, x)) := by
  refine Equiv.ofBijective (fun a ↦ contractProj s(v, x) a.1) ⟨?_, fun q ↦ ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    rcases contractProj_eq_iff.mp hab with h | h
    · exact h
    · rcases Sym2.eq_iff.mp h with ⟨hav, _⟩ | ⟨_, hbv⟩
      · exact False.elim (ha hav)
      · exact False.elim (hb hbv)
  · obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    classical
    by_cases hyv : y = v
    · subst hyv; exact ⟨⟨x, hvx.symm⟩, contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)⟩
    · exact ⟨⟨y, hyv⟩, rfl⟩

@[simp]
theorem complSingletonContractEquiv_apply {v x : V} (hvx : v ≠ x) (a : ({v}ᶜ : Set V)) :
    complSingletonContractEquiv hvx a = contractProj s(v, x) a.1 := by
  unfold complSingletonContractEquiv; rfl

/-- `starAddEdgesGraph G v x S` embeds as a spanning subgraph of `G.contractEdge s(v, x)`. -/
theorem starAddEdgesGraph_map_le_contractEdge {G : SimpleGraph V} {v x : V} {S : Finset V}
    (hvx : G.Adj v x) (hS : ∀ y ∈ S, G.Adj v y) :
    (starAddEdgesGraph G v x S).map (complSingletonContractEquiv hvx.ne).toEmbedding ≤
      G.contractEdge s(v, x) := by
  intro c₁ c₂ hadj
  rw [SimpleGraph.map_adj] at hadj
  rcases hadj with ⟨a, b, hab, rfl, rfl⟩
  simp only [Equiv.coe_toEmbedding, complSingletonContractEquiv_apply]
  have hne' : contractProj s(v, x) a.1 ≠ contractProj s(v, x) b.1 := fun h ↦
    ((starAddEdgesGraph_adj G v x S a b).mp hab).1
      ((complSingletonContractEquiv hvx.ne).injective h)
  rcases ((starAddEdgesGraph_adj G v x S a b).mp hab).2 with hG | ⟨hax, hbS⟩ | ⟨hbx, haS⟩
  · exact contractEdge_adj_iff.mpr ⟨hne', a.1, b.1, hG, rfl, rfl⟩
  · exact contractEdge_adj_iff.mpr
      ⟨hne', v, b.1, hS b.1 hbS, hax ▸ contractProj_eq_iff.mpr (Or.inr rfl), rfl⟩
  · exact contractEdge_adj_iff.mpr
      ⟨hne', a.1, v, (hS a.1 haS).symm, rfl, hbx ▸ contractProj_eq_iff.mpr (Or.inr rfl)⟩

/-- `starAddEdgesGraph G v x S` is a minor of `G` when `G.Adj v x` and `S ⊆ N_G(v)`. -/
theorem isMinor_starAddEdgesGraph {G : SimpleGraph V} {v x : V} {S : Finset V}
    (hvx : G.Adj v x) (hS : ∀ y ∈ S, G.Adj v y) :
    IsMinor (starAddEdgesGraph G v x S) G := by
  have hsub := starAddEdgesGraph_map_le_contractEdge hvx hS
  refine (IsMinor.of_injective_of_adj (complSingletonContractEquiv hvx.ne).injective
    fun a b hab ↦ hsub ?_).trans hvx.isMinor_contractEdge
  rw [SimpleGraph.map_adj]; exact ⟨a, b, hab, rfl, rfl⟩

/-- `starAddEdgesGraph G v x S` preserves Wagner planarity when `G.Adj v x` and `S ⊆ N_G(v)`. -/
theorem isWagnerPlanar_starAddEdgesGraph {G : SimpleGraph V} (hG : G.IsWagnerPlanar) {v x : V}
    {S : Finset V} (hvx : G.Adj v x) (hS : ∀ y ∈ S, G.Adj v y) :
    (starAddEdgesGraph G v x S).IsWagnerPlanar :=
  hG.of_isMinor (isMinor_starAddEdgesGraph hvx hS)

/-- Specialization for `G - v + v₁v₂`. -/
theorem isWagnerPlanar_deleteVertex_addEdge {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) {v v₁ v₂ : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) :
    (starAddEdgesGraph G v v₁ {v₂}).IsWagnerPlanar :=
  isWagnerPlanar_starAddEdgesGraph hG hv₁ (by simp [hv₂])

/-- Specialization for `G - v + u y₁ + u y₂`. -/
theorem isWagnerPlanar_deleteVertex_addTwoEdges [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) {v u y₁ y₂ : V} (hu : G.Adj v u) (hy₁ : G.Adj v y₁)
    (hy₂ : G.Adj v y₂) :
    (starAddEdgesGraph G v u {y₁, y₂}).IsWagnerPlanar :=
  isWagnerPlanar_starAddEdgesGraph hG hu (by simp [hy₁, hy₂])

/-- Exact edge decomposition when deleting a vertex `v` from a finite graph `G`. -/
theorem card_edgeFinset_deleteVertex_add_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) [Fintype ({v}ᶜ : Set V)]
    [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj] :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  have himg : (G.induce ({v}ᶜ : Set V)).edgeFinset.image (Sym2.map Subtype.val) =
      (G.deleteIncidenceSet v).edgeFinset := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    induction e with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.deleteIncidenceSet_adj]
      constructor
      · rintro ⟨e₀, he₀, heq⟩
        induction e₀ with
        | h x y =>
          rw [SimpleGraph.mem_edgeSet] at he₀
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he₀, x.2, y.2⟩
          · exact ⟨he₀.symm, y.2, x.2⟩
      · rintro ⟨hab, hav, hbv⟩
        refine ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeSet]; exact hab
  have hcard : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
      (G.deleteIncidenceSet v).edgeFinset.card := by
    rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  have hdel := G.card_edgeFinset_deleteIncidenceSet v
  omega

/-- Deleting a vertex strictly decreases `|V| + |E|`. -/
theorem card_add_edgeFinset_deleteVertex_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) [Fintype ({v}ᶜ : Set V)] [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj] :
    Fintype.card ({v}ᶜ : Set V) + (G.induce ({v}ᶜ : Set V)).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hV : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    classical
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp)]
    exact Finset.card_erase_add_one (Finset.mem_univ v)
  have hE := card_edgeFinset_deleteVertex_add_degree G v
  omega

/-- Deleting a vertex does not increase maximum degree. -/
theorem maxDegree_deleteVertex_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [Fintype ({v}ᶜ : Set V)] [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj] :
    (G.induce ({v}ᶜ : Set V)).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun a ↦ ?_
  classical
  have hsub : ((G.induce ({v}ᶜ : Set V)).neighborFinset a).image Subtype.val ⊆
      G.neighborFinset a.1 := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hb ⊢
    exact hb
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  exact (Finset.card_le_card hsub).trans
    ((G.card_neighborFinset_eq_degree a.1).le.trans (G.degree_le_maxDegree a.1))

/-- Deleting an existing edge `G.Adj u v` strictly decreases `|V| + |E|`. -/
theorem card_add_edgeFinset_deleteEdge_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    Fintype.card V + (G.deleteEdges {s(u, v)}).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hlt : (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨SimpleGraph.edgeFinset_mono (G.deleteEdges_le _), fun heq ↦ ?_⟩)
    have hmem : s(u, v) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
    rw [← heq, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 (Set.mem_singleton _)
  omega

/-- Deleting any set of edges does not increase maximum degree. -/
theorem maxDegree_deleteEdges_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E' : Set (Sym2 V)) [DecidableRel (G.deleteEdges E').Adj] :
    (G.deleteEdges E').maxDegree ≤ G.maxDegree :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦
    (SimpleGraph.degree_le_of_le (G.deleteEdges_le E')).trans (G.degree_le_maxDegree u)

/-- `starAddEdgesGraph G v x S` adds at most `S.card` edges to `G.induce ({v}ᶜ : Set V)`. -/
theorem card_edgeFinset_starAddEdgesGraph_le (G : SimpleGraph V) (v x : V)
    (S : Finset V) [Fintype ({v}ᶜ : Set V)] [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj]
    [DecidableRel (starAddEdgesGraph G v x S).Adj] :
    (starAddEdgesGraph G v x S).edgeFinset.card ≤
      (G.induce ({v}ᶜ : Set V)).edgeFinset.card + S.card := by
  classical
  let G₀ := G.induce ({v}ᶜ : Set V)
  let H := starAddEdgesGraph G v x S
  by_cases hxv : x = v
  · subst hxv
    have hsub : H.edgeFinset ⊆ G₀.edgeFinset := fun e he ↦ by
      induction e with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        rcases (starAddEdgesGraph_adj G x x S a b).mp he with ⟨_, hG | ⟨hax, _⟩ | ⟨hbx, _⟩⟩
        · exact hG
        · exact False.elim (a.2 hax)
        · exact False.elim (b.2 hbx)
    exact (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
  · let x₀ : ({v}ᶜ : Set V) := ⟨x, hxv⟩
    let S₀ : Finset ({v}ᶜ : Set V) := Finset.univ.filter (fun y : ({v}ᶜ : Set V) ↦ y.1 ∈ S)
    have hS₀ : S₀.card ≤ S.card := by
      rw [← Finset.card_image_of_injective S₀ Subtype.val_injective]
      exact Finset.card_le_card fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
    have hsub : H.edgeFinset ⊆ G₀.edgeFinset ∪ S₀.image (fun y ↦ s(x₀, y)) := fun e he ↦ by
      induction e with
      | h a b =>
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases (starAddEdgesGraph_adj G v x S a b).mp he with ⟨_, hG | ⟨hax, hbS⟩ | ⟨hbx, haS⟩⟩
        · exact Or.inl hG
        · have ha : a = x₀ := Subtype.ext hax
          subst ha
          exact Or.inr (Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩, rfl⟩)
        · have hb : b = x₀ := Subtype.ext hbx
          subst hb
          exact Or.inr (Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩, Sym2.eq_swap⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans hS₀) _))

/-- Whenever `S.card ≤ G.degree v` (in particular when `S.card < G.degree v`), `starAddEdgesGraph`
strictly decreases `|V| + |E|`. -/
theorem card_add_edgeFinset_starAddEdgesGraph_lt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v x : V) (S : Finset V) (hcard : S.card ≤ G.degree v)
    [Fintype ({v}ᶜ : Set V)] [DecidableRel (starAddEdgesGraph G v x S).Adj] :
    Fintype.card ({v}ᶜ : Set V) + (starAddEdgesGraph G v x S).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  classical
  have hV : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp)]
    exact Finset.card_erase_add_one (Finset.mem_univ v)
  have hE₀ := card_edgeFinset_deleteVertex_add_degree G v
  have hEH := card_edgeFinset_starAddEdgesGraph_le G v x S
  omega

/-- Degree bound at the star center `x` in `starAddEdgesGraph G v x S` when `G.Adj v x`. -/
theorem degree_starAddEdgesGraph_center_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x : V} (hvx : G.Adj v x) (S : Finset V) [Fintype ({v}ᶜ : Set V)]
    [DecidableRel (starAddEdgesGraph G v x S).Adj] {a : ({v}ᶜ : Set V)} (ha : a.1 = x) :
    (starAddEdgesGraph G v x S).degree a ≤ G.degree x - 1 + S.card := by
  classical
  let H := starAddEdgesGraph G v x S
  have hsub : (H.neighborFinset a).image Subtype.val ⊆ (G.neighborFinset x \ {v}) ∪ S := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, starAddEdgesGraph_adj] at hb
    rcases hb with ⟨hne, hG | ⟨_, hbS⟩ | ⟨hbx, _⟩⟩
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_,
        Finset.notMem_singleton.mpr (Set.mem_compl_singleton_iff.mp b.2)⟩)
      rw [SimpleGraph.mem_neighborFinset, ← ha]; exact hG
    · exact Finset.mem_union_right _ hbS
    · exact False.elim (hne (Subtype.ext (ha.trans hbx.symm)))
  have hv_mem : v ∈ G.neighborFinset x := by rw [SimpleGraph.mem_neighborFinset]; exact hvx.symm
  rw [← H.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv_mem),
    Finset.card_singleton, G.card_neighborFinset_eq_degree]

/-- Degree bound away from `x` in `starAddEdgesGraph G v x S` when `S ⊆ N_G(v)`. -/
theorem degree_starAddEdgesGraph_of_ne_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v x : V} {S : Finset V} (hS : ∀ y ∈ S, G.Adj v y) [Fintype ({v}ᶜ : Set V)]
    [DecidableRel (starAddEdgesGraph G v x S).Adj] {a : ({v}ᶜ : Set V)} (ha : a.1 ≠ x) :
    (starAddEdgesGraph G v x S).degree a ≤ G.degree a.1 := by
  classical
  let H := starAddEdgesGraph G v x S
  rw [← H.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
  by_cases haS : a.1 ∈ S
  · have hva : v ∈ G.neighborFinset a.1 := by
      rw [SimpleGraph.mem_neighborFinset]; exact (hS a.1 haS).symm
    have hsub : (H.neighborFinset a).image Subtype.val ⊆ insert x (G.neighborFinset a.1 \ {v}) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, starAddEdgesGraph_adj] at hb
      rcases hb with ⟨_, hG | ⟨hax, _⟩ | ⟨hbx, _⟩⟩
      · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨?_,
          Finset.notMem_singleton.mpr (Set.mem_compl_singleton_iff.mp b.2)⟩)
        rw [SimpleGraph.mem_neighborFinset]; exact hG
      · exact False.elim (ha hax)
      · rw [hbx]; exact Finset.mem_insert_self x _
    have hpos : 1 ≤ G.degree a.1 := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hva⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hva),
      Finset.card_singleton, G.card_neighborFinset_eq_degree] at hle
    omega
  · have hsub : (H.neighborFinset a).image Subtype.val ⊆ G.neighborFinset a.1 := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, starAddEdgesGraph_adj] at hb
      rcases hb with ⟨_, hG | ⟨hax, _⟩ | ⟨_, haS'⟩⟩
      · rw [SimpleGraph.mem_neighborFinset]; exact hG
      · exact False.elim (ha hax)
      · exact False.elim (haS haS')
    exact (Finset.card_le_card hsub).trans (G.card_neighborFinset_eq_degree a.1).le

/-- Maximum-degree bound for `starAddEdgesGraph G v x S`. -/
theorem maxDegree_starAddEdgesGraph_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {v x : V} (hvx : G.Adj v x) {S : Finset V}
    (hS : ∀ y ∈ S, G.Adj v y) (hx : G.degree x - 1 + S.card ≤ Δ)
    [Fintype ({v}ᶜ : Set V)] [DecidableRel (starAddEdgesGraph G v x S).Adj] :
    (starAddEdgesGraph G v x S).maxDegree ≤ Δ := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun a ↦ ?_
  by_cases hax : a.1 = x
  · exact (degree_starAddEdgesGraph_center_le hvx S hax).trans hx
  · exact (degree_starAddEdgesGraph_of_ne_le hS hax).trans ((G.degree_le_maxDegree a.1).trans hΔ)

/-- Adding one edge `v₁v₂` between neighbors of `v` after deleting `v` keeps `maxDegree ≤ Δ`. -/
theorem maxDegree_deleteVertex_addEdge_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {v v₁ v₂ : V}
    (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) [Fintype ({v}ᶜ : Set V)]
    [DecidableRel (starAddEdgesGraph G v v₁ {v₂}).Adj] :
    (starAddEdgesGraph G v v₁ {v₂}).maxDegree ≤ Δ := by
  refine maxDegree_starAddEdgesGraph_le hΔ hv₁ (by simp [hv₂]) ?_
  have hpos : 1 ≤ G.degree v₁ := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, by rw [SimpleGraph.mem_neighborFinset]; exact hv₁.symm⟩
  have hle : G.degree v₁ ≤ Δ := (G.degree_le_maxDegree v₁).trans hΔ
  simp only [Finset.card_singleton]; omega

/-- Adding two edges `u y₁, u y₂` after deleting `v` keeps `maxDegree ≤ Δ` if `deg(u) + 1 ≤ Δ`. -/
theorem maxDegree_deleteVertex_addTwoEdges_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {v u y₁ y₂ : V}
    (hu : G.Adj v u) (hy₁ : G.Adj v y₁) (hy₂ : G.Adj v y₂) (hdeg : G.degree u + 1 ≤ Δ)
    [Fintype ({v}ᶜ : Set V)] [DecidableRel (starAddEdgesGraph G v u {y₁, y₂}).Adj] :
    (starAddEdgesGraph G v u {y₁, y₂}).maxDegree ≤ Δ := by
  refine maxDegree_starAddEdgesGraph_le hΔ hu (by simp [hy₁, hy₂]) ?_
  have hpos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, by rw [SimpleGraph.mem_neighborFinset]; exact hu.symm⟩
  have hcard : ({y₁, y₂} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- General criterion for `starAddEdgesGraph G v x S` to preserve `distLeTwo` on `{v}ᶜ`. -/
theorem distLeTwo_starAddEdgesGraph_of_neighbors {G : SimpleGraph V} {v x : V} {S : Finset V}
    (hN : ∀ (a b : ({v}ᶜ : Set V)), a ≠ b → G.Adj v a.1 → G.Adj v b.1 →
      distLeTwo (starAddEdgesGraph G v x S) a b)
    {a b : ({v}ᶜ : Set V)} (hd : distLeTwo G a.1 b.1) :
    distLeTwo (starAddEdgesGraph G v x S) a b := by
  by_cases hab : a = b
  · subst hab; exact distLeTwo_self _ a
  rcases hd with heq | hadj | ⟨w, haw, hwb⟩
  · exact False.elim (hab (Subtype.ext heq))
  · exact Or.inr (Or.inl ((starAddEdgesGraph_adj G v x S a b).mpr ⟨hab, Or.inl hadj⟩))
  · by_cases hw : w = v
    · subst hw; exact hN a b hab haw.symm hwb
    · exact Or.inr (Or.inr ⟨⟨w, hw⟩,
        (starAddEdgesGraph_adj G v x S a ⟨w, hw⟩).mpr
          ⟨fun h ↦ haw.ne (congrArg Subtype.val h), Or.inl haw⟩,
        (starAddEdgesGraph_adj G v x S ⟨w, hw⟩ b).mpr
          ⟨fun h ↦ hwb.ne (congrArg Subtype.val h), Or.inl hwb⟩⟩)

/-- If `G.Adj v x` and every neighbor `y ≠ x` of `v` satisfies `G.Adj x y ∨ y ∈ S`, then
`starAddEdgesGraph G v x S` preserves `distLeTwo` on `{v}ᶜ`. -/
theorem distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem {G : SimpleGraph V} {v x : V}
    {S : Finset V} (hvx : G.Adj v x)
    (hcov : ∀ y : V, G.Adj v y → y ≠ x → G.Adj x y ∨ y ∈ S)
    {a b : ({v}ᶜ : Set V)} (hd : distLeTwo G a.1 b.1) :
    distLeTwo (starAddEdgesGraph G v x S) a b := by
  refine distLeTwo_starAddEdgesGraph_of_neighbors (fun y z hyz hvy hvz ↦ ?_) hd
  let x₀ : ({v}ᶜ : Set V) := ⟨x, hvx.ne.symm⟩
  have hadj_x₀ : ∀ w : ({v}ᶜ : Set V), G.Adj v w.1 → w ≠ x₀ →
      (starAddEdgesGraph G v x S).Adj x₀ w := fun w hvw hwx ↦ by
    rw [starAddEdgesGraph_adj]
    refine ⟨hwx.symm, ?_⟩
    rcases hcov w.1 hvw (fun h ↦ hwx (Subtype.ext h)) with hxw | hwS
    · exact Or.inl hxw
    · exact Or.inr (Or.inl ⟨rfl, hwS⟩)
  by_cases hyx : y = x₀
  · subst hyx; exact Or.inr (Or.inl (hadj_x₀ z hvz hyz.symm))
  · by_cases hzx : z = x₀
    · subst hzx; exact Or.inr (Or.inl (hadj_x₀ y hvy hyx).symm)
    · exact Or.inr (Or.inr ⟨x₀, (hadj_x₀ y hvy hyx).symm, hadj_x₀ z hvz hzx⟩)

end PlanarSurgery

/-! ### 2. Face Lengths, Triangles, Incident Faces, and Euler Charge Sum -/

section RotationFaces

variable {V : Type*}

/-- Every vertex in a `2`-vertex-connected graph has at least two distinct neighbors. -/
theorem exists_two_adj_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  cases nonempty_fintype V
  classical
  have hcard : 3 ≤ Fintype.card V := by
    have h := h2.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at h
  have hex : ∀ s : Finset V, s.card ≤ 2 → ∃ z : V, z ∉ s := fun s hs ↦ by
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_univ]; omega : s.card < (Finset.univ : Finset V).card)
    exact ⟨z, hz⟩
  obtain ⟨u₁, hu₁⟩ := hex {v} (by simp)
  have hvu₁ : v ≠ u₁ := fun h ↦ hu₁ (by simp [h])
  obtain ⟨p₁⟩ := (isVertexConnected_iff.mp h2).2 (s := ∅) (by simp)
    ⟨v, Set.notMem_empty v⟩ ⟨u₁, Set.notMem_empty u₁⟩
  cases p₁ with
  | nil => exact False.elim (hvu₁ rfl)
  | @cons _ b₁ _ hw₁ _ =>
    have hvw₁ : G.Adj v b₁.1 := hw₁
    obtain ⟨u₂, hu₂⟩ := hex {v, b₁.1} Finset.card_le_two
    have hvu₂ : v ≠ u₂ := fun h ↦ hu₂ (by simp [h])
    have hu₂b : u₂ ≠ b₁.1 := fun h ↦ hu₂ (by simp [h])
    obtain ⟨p₂⟩ := (isVertexConnected_iff.mp h2).2 (s := {b₁.1}) (by simp)
      ⟨v, hvw₁.ne⟩ ⟨u₂, hu₂b⟩
    cases p₂ with
    | nil => exact False.elim (hvu₂ rfl)
    | @cons _ b₂ _ hw₂ _ => exact ⟨b₁.1, b₂.1, Ne.symm b₂.2, hvw₁, hw₂⟩

/-- Every vertex in a `2`-vertex-connected graph has at least one neighbor. -/
theorem exists_adj_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (v : V) : ∃ w : V, G.Adj v w :=
  let ⟨w₁, _, _, hw₁, _⟩ := exists_two_adj_of_isVertexConnected_two h2 v; ⟨w₁, hw₁⟩

/-- In a `2`-vertex-connected finite graph, every face of `P` has length at least `3`. -/
theorem three_le_faceLen [Finite V] {G : SimpleGraph V} (P : PlanarRotation G)
    (h2 : G.IsVertexConnected 2) (d : G.Dart) : 3 ≤ faceLen P d := by
  have : Finite G.Dart := Finite.of_injective (fun x : G.Dart ↦ x.toProd) Dart.ext
  rw [faceLen_def]
  set m := Function.minimalPeriod P.facePerm d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.facePerm.injective.mem_periodicPts d)
  have hfix : (P.facePerm ^ m) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  by_contra hlt
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with hm | hm
  · rw [hm, pow_one] at hfix
    have hsnd := congrArg (fun x : G.Dart ↦ x.snd) hfix
    rw [P.facePerm_snd] at hsnd; exact d.adj.ne hsnd
  · rw [hm, pow_two, Perm.mul_apply] at hfix
    have hsnd := congrArg (fun x : G.Dart ↦ x.snd) hfix
    rw [P.facePerm_snd, PlanarRotation.facePerm_apply] at hsnd
    have hrotd : P.rot d = d := by apply Dart.ext; exact Prod.ext (P.fst_rot d) hsnd
    have hinvd : P.rot⁻¹ d = d :=
      P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hrotd])
    have hpow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, hrotd, ih]
      | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinvd, ih]
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_two_adj_of_isVertexConnected_two h2 d.fst
    obtain ⟨k₁, hk₁⟩ := P.sameCycle_of_fst_eq d ⟨(d.fst, w₁), hw₁⟩ rfl
    obtain ⟨k₂, hk₂⟩ := P.sameCycle_of_fst_eq d ⟨(d.fst, w₂), hw₂⟩ rfl
    rw [hpow k₁] at hk₁; rw [hpow k₂] at hk₂
    exact hne (congrArg (fun x : G.Dart ↦ x.snd) (hk₁.symm.trans hk₂))

/-- Orbit-level form of `three_le_faceLen`. -/
theorem three_le_faceOrbitLen [Finite V] {G : SimpleGraph V} (P : PlanarRotation G)
    (h2 : G.IsVertexConnected 2) (f : FaceOrbit P) : 3 ≤ faceOrbitLen P f := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f; exact three_le_faceLen P h2 d

/-- Every `2`-connected finite Wagner-planar graph admits a `PlanarRotation` with `faceLen ≥ 3`. -/
theorem exists_planarRotation_of_isWagnerPlanar [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h2 : G.IsVertexConnected 2) :
    ∃ P : PlanarRotation G, ∀ d : G.Dart, 3 ≤ faceLen P d := by
  obtain ⟨P⟩ := hW.hasPlanarRotation_of_isVertexConnected_two h2
  exact ⟨P, three_le_faceLen P h2⟩

/-- On a `2`-vertex-connected graph, a face is a `4⁺`-face iff it is not a `3`-face. -/
theorem isFourPlusFace_iff_not_isThreeFace [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    IsFourPlusFace P d ↔ ¬ IsThreeFace P d := by
  have h3 := three_le_faceLen P h2 d
  change 4 ≤ faceLen P d ↔ ¬ faceLen P d = 3; omega

@[simp]
theorem facePerm_fst_eq_rot_snd {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    (P.facePerm d).fst = (P.rot d).snd := rfl

@[simp]
theorem facePerm_symm_fst_eq_snd {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    (P.facePerm.symm d).fst = d.snd := by
  have h : P.facePerm (P.rot⁻¹ d.symm) = d := by
    rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply, Dart.symm_symm]
  have hsymm : P.facePerm.symm d = P.rot⁻¹ d.symm :=
    P.facePerm.injective (by rw [P.facePerm.apply_symm_apply, h])
  rw [hsymm, P.fst_rot_inv]; rfl

theorem facePerm_inv_fst_eq_snd {G : SimpleGraph V} (P : PlanarRotation G) (d : G.Dart) :
    (P.facePerm⁻¹ d).fst = d.snd := by
  simp

theorem facePerm_three_eq {G : SimpleGraph V} {P : PlanarRotation G} {d : G.Dart}
    (hd : IsThreeFace P d) : P.facePerm (P.facePerm (P.facePerm d)) = d := by
  have h := Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  rw [← faceLen_def, hd] at h
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using h

theorem facePerm_sq_fst_eq_snd {G : SimpleGraph V} {P : PlanarRotation G} {d : G.Dart}
    (hd : IsThreeFace P d) : (P.facePerm (P.facePerm d)).fst = d.snd := by
  have h := congrArg (fun x : G.Dart ↦ x.snd) (facePerm_three_eq hd)
  rwa [P.facePerm_snd] at h

theorem adj_snd_rot_snd_of_isThreeFace {G : SimpleGraph V} {P : PlanarRotation G} {d : G.Dart}
    (hd : IsThreeFace P d) : G.Adj d.snd (P.rot d).snd := by
  have hadj := (P.facePerm (P.facePerm d)).adj
  rwa [facePerm_sq_fst_eq_snd hd, P.facePerm_snd, facePerm_fst_eq_rot_snd] at hadj

/-- **Triangle Characterization of `3`-Faces.** On any `3`-face `d`, the boundary vertices
`d.fst`, `(P.facePerm d).fst`, and `(P.facePerm (P.facePerm d)).fst` are pairwise distinct and
pairwise adjacent in `G`. -/
theorem three_face_triangle {G : SimpleGraph V} (P : PlanarRotation G) {d : G.Dart}
    (hd : IsThreeFace P d) :
    let u := d.fst
    let v := (P.facePerm d).fst
    let w := (P.facePerm (P.facePerm d)).fst
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  dsimp only
  have huv : G.Adj d.fst (P.facePerm d).fst := P.facePerm_snd d ▸ (P.facePerm d).adj.symm
  have hvw : G.Adj (P.facePerm d).fst (P.facePerm (P.facePerm d)).fst :=
    P.facePerm_snd (P.facePerm d) ▸ (P.facePerm (P.facePerm d)).adj.symm
  have huw : G.Adj d.fst (P.facePerm (P.facePerm d)).fst := facePerm_sq_fst_eq_snd hd ▸ d.adj
  exact ⟨huv.ne, huw.ne, hvw.ne, huv, hvw, huw⟩

/-- Equivalence between outgoing darts at `v` and neighbors of `v`. -/
def dartFstEquivNeighborSet (G : SimpleGraph V) (v : V) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun d := ⟨d.1.snd, by have hadj := d.1.adj; rwa [d.2] at hadj⟩
  invFun w := ⟨⟨(v, w.1), w.2⟩, rfl⟩
  left_inv d := by rcases d with ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  right_inv w := by rcases w with ⟨_, _⟩; rfl

theorem card_dart_fst_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [DecidablePred (fun d : G.Dart ↦ d.fst = v)] :
    (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).card = G.degree v := by
  rw [← Fintype.card_subtype, Fintype.card_congr (dartFstEquivNeighborSet G v),
    G.card_neighborSet_eq_degree]

/-- The minimal period of `P.rot` at any dart `d` equals `G.degree d.fst`. -/
theorem minimalPeriod_rot_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (d : G.Dart) :
    Function.minimalPeriod P.rot d = G.degree d.fst := by
  classical
  set m := Function.minimalPeriod P.rot d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.rot.injective.mem_periodicPts d)
  have hinj : Function.Injective (fun i : Fin m ↦ (P.rot ^ i.1) d) := fun i j hij ↦
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hij))
  have himg : Finset.univ.image (fun i : Fin m ↦ (P.rot ^ i.1) d) =
      Finset.univ.filter (fun x : G.Dart ↦ x.fst = d.fst) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ by simpa only [zpow_natCast] using P.fst_rot_zpow i.1 d,
      fun hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (P.sameCycle_of_fst_eq d x hx.symm)
    exact ⟨⟨n % m, Nat.mod_lt n hpos⟩, by
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d) (n := n)⟩
  have hcard := congrArg Finset.card himg
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    card_dart_fst_eq_degree] at hcard

/-- In a `2`-vertex-connected graph, the number of faces incident to `v` equals `G.degree v`. -/
theorem card_incidentFaces_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (v : V)
    [Fintype (FaceOrbit P)] [DecidablePred (IncidentVF P v)] :
    #{f : FaceOrbit P | IncidentVF P v f} = G.degree v := by
  classical
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  let q : G.Dart → FaceOrbit P := Quotient.mk (SameCycle.setoid P.facePerm)
  have himg : D_v.image q = Finset.univ.filter (IncidentVF P v) := by
    ext f; simp only [D_v, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hinj : Set.InjOn q D_v := fun d₁ hd₁ d₂ hd₂ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
    by_contra hne
    exact P.fst_ne_of_sameCycle_facePerm h2 hne (Quotient.exact hq) (hd₁.2.trans hd₂.2.symm)
  rw [← himg, Finset.card_image_of_injOn hinj]
  exact card_dart_fst_eq_degree G v

/-- Summing over faces incident to `v` equals summing over outgoing darts at `v`. -/
theorem sum_incidentVF_eq_sum_dart_fst [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (v : V)
    [Fintype (FaceOrbit P)] [DecidablePred (IncidentVF P v)]
    [DecidablePred (fun d : G.Dart ↦ d.fst = v)]
    {M : Type*} [AddCommMonoid M] (g : FaceOrbit P → M) :
    ∑ f ∈ Finset.univ.filter (IncidentVF P v), g f =
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        g (Quotient.mk (SameCycle.setoid P.facePerm) d) := by
  classical
  let D_v := Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)
  let q : G.Dart → FaceOrbit P := Quotient.mk (SameCycle.setoid P.facePerm)
  have himg : D_v.image q = Finset.univ.filter (IncidentVF P v) := by
    ext f; simp only [D_v, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hinj : Set.InjOn q D_v := fun d₁ hd₁ d₂ hd₂ hq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
    by_contra hne
    exact P.fst_ne_of_sameCycle_facePerm h2 hne (Quotient.exact hq) (hd₁.2.trans hd₂.2.symm)
  rw [← himg, Finset.sum_image hinj]

/-- **Face Handshaking.** `∑ f, faceOrbitLen P f = 2 * |E(G)|`. -/
theorem sum_faceOrbitLen_eq_twice_card_edges [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] :
    ∑ f : FaceOrbit P, faceOrbitLen P f = 2 * G.edgeFinset.card := by
  classical
  let q : G.Dart → FaceOrbit P := Quotient.mk (SameCycle.setoid P.facePerm)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hterm : ∀ f : FaceOrbit P,
      (Finset.univ.filter (fun d : G.Dart ↦ q d = f)).card = faceOrbitLen P f := fun f ↦ by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    set m := Function.minimalPeriod P.facePerm d
    have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (P.facePerm.injective.mem_periodicPts d)
    have hinj : Function.Injective (fun i : Fin m ↦ (P.facePerm ^ i.1) d) := fun i j hij ↦
      Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij))
    have heq : Finset.univ.filter (fun x : G.Dart ↦ q x = q d) =
        Finset.univ.image (fun i : Fin m ↦ (P.facePerm ^ i.1) d) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Quotient.sound
        (Perm.SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩)⟩
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact hx).symm
      exact ⟨⟨n % m, Nat.mod_lt n hpos⟩, by
        simpa only [Perm.coe_pow] using
          Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := n)⟩
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      faceOrbitLen_mk, faceLen_def]
  simp_rw [hterm] at hfib
  rw [← hfib, Finset.card_univ, G.dart_card_eq_twice_card_edges]

/-- **Total Initial Charge Identity.** `∑ v, (deg(v) - 4) + ∑ f, (deg(f) - 4) = -8`. -/
theorem sum_initCharge_eq_neg_eight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) [Fintype (FaceOrbit P)] (h2 : G.IsVertexConnected 2) :
    (∑ v : V, initChargeV G v) + (∑ f : FaceOrbit P, initChargeF P f) = -8 := by
  have heu := P.euler_formula (exists_adj_of_isVertexConnected_two h2)
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, orbitCount_def, Nat.card_eq_fintype_card] at heu
  have hdegV : (∑ v : V, (G.degree v : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdegF : (∑ f : FaceOrbit P, (faceOrbitLen P f : ℚ)) = 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast sum_faceOrbitLen_eq_twice_card_edges P
  have hsumV : (∑ v : V, initChargeV G v) =
      2 * (G.edgeFinset.card : ℚ) - 4 * (Fintype.card V : ℚ) := by
    change (∑ v : V, ((G.degree v : ℚ) - 4)) = _
    rw [Finset.sum_sub_distrib, hdegV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsumF : (∑ f : FaceOrbit P, initChargeF P f) =
      2 * (G.edgeFinset.card : ℚ) - 4 * (Fintype.card (FaceOrbit P) : ℚ) := by
    change (∑ f : FaceOrbit P, ((faceOrbitLen P f : ℚ) - 4)) = _
    rw [Finset.sum_sub_distrib, hdegF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have heu_rat : (Fintype.card V : ℚ) - (G.edgeFinset.card : ℚ) +
      (Fintype.card (FaceOrbit P) : ℚ) = 2 := by exact_mod_cast heu
  rw [hsumV, hsumF]; linarith

end RotationFaces

/-! ### 3. Fan Decomposition Around Vertices Incident to a `4⁺`-Face -/

section FanDecomposition

variable {V : Type*}

/-- A **fan** centered at vertex `v` in a planar rotation system `P`: a maximal contiguous cyclic
interval `start, P.rot start, ..., (P.rot ^ (len - 1)) start` of `3`-faces incident to `v`, bounded
on both sides (`P.rot⁻¹ start` and `(P.rot ^ len) start`) by non-`3`-faces. -/
structure Fan {G : SimpleGraph V} (P : PlanarRotation G) (v : V) where
  /-- First outgoing dart at `v` of the fan. -/
  start : G.Dart
  /-- Number of `3`-faces in the fan (`|\mathbf{f}| ≥ 1`). -/
  len : ℕ
  start_fst : start.fst = v
  len_pos : 1 ≤ len
  isThreeFace_rot_pow : ∀ k < len, IsThreeFace P ((P.rot ^ k) start)
  not_isThreeFace_rot_inv : ¬ IsThreeFace P (P.rot⁻¹ start)
  not_isThreeFace_rot_pow_len : ¬ IsThreeFace P ((P.rot ^ len) start)

@[ext]
theorem Fan.ext {G : SimpleGraph V} {P : PlanarRotation G} {v : V} {F₁ F₂ : Fan P v}
    (h : F₁.start = F₂.start) : F₁ = F₂ := by
  cases F₁ with | mk s₁ l₁ hs₁ hp₁ h3₁ hi₁ hl₁ =>
  cases F₂ with | mk s₂ l₂ hs₂ hp₂ h3₂ hi₂ hl₂ =>
  dsimp only at h; subst h
  suffices l₁ = l₂ by subst this; rfl
  by_contra hne
  rcases lt_trichotomy l₁ l₂ with hlt | heq | hgt
  · exact hl₁ (h3₂ l₁ hlt)
  · exact hne heq
  · exact hl₂ (h3₁ l₂ hgt)

/-- Disjointness and index-uniqueness along the extended dart sequence `(P.rot ^ k) F.start`
(`k ≤ F.len`) of fans centered at `v`. -/
theorem Fan.eq_and_idx_eq_of_rot_pow_eq {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    {F₁ F₂ : Fan P v} {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ F₁.len) (hk₂ : k₂ ≤ F₂.len)
    (heq : (P.rot ^ k₁) F₁.start = (P.rot ^ k₂) F₂.start) :
    F₁ = F₂ ∧ k₁ = k₂ := by
  have hlt_case : ∀ {A B : Fan P v} {i j : ℕ}, i < A.len → j < B.len → i ≤ j →
      (P.rot ^ i) A.start = (P.rot ^ j) B.start → A = B ∧ i = j := by
    intro A B i j hi hj hij hpow
    have hdiff : A.start = (P.rot ^ (j - i)) B.start := by
      apply (P.rot ^ i).injective
      rw [hpow, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij]
    rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
    · rw [h0, pow_zero, Perm.one_apply] at hdiff
      exact ⟨Fan.ext hdiff, by omega⟩
    · have hinv : P.rot⁻¹ A.start = (P.rot ^ (j - i - 1)) B.start := by
        apply P.rot.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hdiff, ← Perm.mul_apply, ← pow_succ',
          Nat.sub_add_cancel hpos]
      exact False.elim (A.not_isThreeFace_rot_inv
        (hinv ▸ B.isThreeFace_rot_pow (j - i - 1) (by omega)))
  have hinner : ∀ {A B : Fan P v} {i j : ℕ}, i < A.len → j < B.len →
      (P.rot ^ i) A.start = (P.rot ^ j) B.start → A = B ∧ i = j := by
    intro A B i j hi hj hpow
    rcases le_total i j with hij | hji
    · exact hlt_case hi hj hij hpow
    · obtain ⟨hBA, hji_eq⟩ := hlt_case hj hi hji hpow.symm
      exact ⟨hBA.symm, hji_eq.symm⟩
  rcases eq_or_lt_of_le hk₁ with rfl | hk₁_lt
  · rcases eq_or_lt_of_le hk₂ with rfl | hk₂_lt
    · have hpred : (P.rot ^ (F₁.len - 1)) F₁.start = (P.rot ^ (F₂.len - 1)) F₂.start := by
        apply P.rot.injective
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel F₁.len_pos, heq,
          ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel F₂.len_pos]
      obtain ⟨hF, _⟩ := hinner (Nat.sub_lt F₁.len_pos Nat.one_pos)
        (Nat.sub_lt F₂.len_pos Nat.one_pos) hpred
      exact ⟨hF, hF ▸ rfl⟩
    · exact False.elim (F₁.not_isThreeFace_rot_pow_len (heq ▸ F₂.isThreeFace_rot_pow k₂ hk₂_lt))
  · rcases eq_or_lt_of_le hk₂ with rfl | hk₂_lt
    · exact False.elim (F₂.not_isThreeFace_rot_pow_len
        (heq.symm ▸ F₁.isThreeFace_rot_pow k₁ hk₁_lt))
    · exact hinner hk₁_lt hk₂_lt heq

/-- The finite set of all fans centered at `v`. -/
noncomputable def fans [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (v : V) :
    Finset (Fan P v) :=
  have : Finite G.Dart := Finite.of_injective (fun x : G.Dart ↦ x.toProd) Dart.ext
  have : Finite (Fan P v) := Finite.of_injective Fan.start fun _ _ ↦ Fan.ext
  let _ : Fintype (Fan P v) := Fintype.ofFinite (Fan P v)
  Finset.univ

@[simp]
theorem mem_fans [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) (v : V) (F : Fan P v) :
    F ∈ fans P v := by
  unfold fans
  have : Finite G.Dart := Finite.of_injective (fun x : G.Dart ↦ x.toProd) Dart.ext
  have : Finite (Fan P v) := Finite.of_injective Fan.start fun _ _ ↦ Fan.ext
  let _ : Fintype (Fan P v) := Fintype.ofFinite (Fan P v)
  exact Finset.mem_univ F

/-- The `3`-face darts belonging to a fan `F`. -/
noncomputable def Fan.darts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : Finset G.Dart := by
  classical
  exact Finset.univ.image (fun i : Fin F.len ↦ (P.rot ^ i.1) F.start)

@[simp]
theorem Fan.mem_darts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v)
    (d : G.Dart) : d ∈ F.darts ↔ ∃ k < F.len, (P.rot ^ k) F.start = d := by
  classical
  unfold Fan.darts
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨k, hk, hd⟩ ↦ ⟨⟨k, hk⟩, hd⟩⟩

@[simp]
theorem Fan.card_darts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v) :
    F.darts.card = F.len := by
  classical
  unfold Fan.darts
  rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext
    ((F.eq_and_idx_eq_of_rot_pow_eq i.2.le j.2.le hij).2)), Finset.card_univ, Fintype.card_fin]

theorem Fan.disjoint_darts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    {F₁ F₂ : Fan P v} (hne : F₁ ≠ F₂) : Disjoint F₁.darts F₂.darts := by
  classical
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  obtain ⟨k₁, hk₁, rfl⟩ := (F₁.mem_darts d).mp hd₁
  obtain ⟨k₂, hk₂, heq⟩ := (F₂.mem_darts _).mp hd₂
  exact hne (Fan.eq_and_idx_eq_of_rot_pow_eq hk₁.le hk₂.le heq.symm).1

/-- The `k`-th boundary neighbor of `v` along a fan `F` (`0 ≤ k ≤ F.len`). -/
def Fan.vertAt {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v) (k : ℕ) : V :=
  ((P.rot ^ k) F.start).snd

theorem Fan.adj_center_vertAt {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v)
    (k : ℕ) : G.Adj v (F.vertAt k) := by
  have hadj := ((P.rot ^ k) F.start).adj
  have hfst : ((P.rot ^ k) F.start).fst = v := by
    simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow k F.start
  rwa [hfst] at hadj

theorem Fan.adj_vertAt_succ {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v)
    {k : ℕ} (hk : k < F.len) : G.Adj (F.vertAt k) (F.vertAt (k + 1)) := by
  have h := adj_snd_rot_snd_of_isThreeFace (F.isThreeFace_rot_pow k hk)
  simpa only [Fan.vertAt, pow_succ', Perm.mul_apply] using h

/-- The `F.len + 1` neighbors of `v` incident to the faces of `F`. -/
noncomputable def Fan.verts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : Finset V := by
  classical
  exact Finset.univ.image (fun i : Fin (F.len + 1) ↦ F.vertAt i.1)

@[simp]
theorem Fan.mem_verts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v)
    (u : V) : u ∈ F.verts ↔ ∃ k ≤ F.len, F.vertAt k = u := by
  classical
  unfold Fan.verts
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_succ_iff.mp i.2, hi⟩,
    fun ⟨k, hk, hu⟩ ↦ ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, hu⟩⟩

theorem Fan.eq_and_idx_eq_of_vertAt_eq {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    {F₁ F₂ : Fan P v} {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ F₁.len) (hk₂ : k₂ ≤ F₂.len)
    (hu : F₁.vertAt k₁ = F₂.vertAt k₂) : F₁ = F₂ ∧ k₁ = k₂ := by
  refine Fan.eq_and_idx_eq_of_rot_pow_eq hk₁ hk₂ ?_
  apply Dart.ext
  refine Prod.ext ?_ hu
  have h1 : ((P.rot ^ k₁) F₁.start).fst = v := by
    simpa only [zpow_natCast, F₁.start_fst] using P.fst_rot_zpow k₁ F₁.start
  have h2 : ((P.rot ^ k₂) F₂.start).fst = v := by
    simpa only [zpow_natCast, F₂.start_fst] using P.fst_rot_zpow k₂ F₂.start
  exact h1.trans h2.symm

@[simp]
theorem Fan.card_verts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v) :
    F.verts.card = F.len + 1 := by
  classical
  unfold Fan.verts
  rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext
    ((Fan.eq_and_idx_eq_of_vertAt_eq (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2) hij).2)),
    Finset.card_univ, Fintype.card_fin]

theorem Fan.verts_subset_neighborFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : PlanarRotation G} {v : V} (F : Fan P v) : F.verts ⊆ G.neighborFinset v := by
  intro u hu
  obtain ⟨k, _, rfl⟩ := (F.mem_verts u).mp hu
  rw [SimpleGraph.mem_neighborFinset]
  exact F.adj_center_vertAt k

theorem Fan.disjoint_verts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    {F₁ F₂ : Fan P v} (hne : F₁ ≠ F₂) : Disjoint F₁.verts F₂.verts := by
  classical
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨k₁, hk₁, rfl⟩ := (F₁.mem_verts u).mp hu₁
  obtain ⟨k₂, hk₂, heq⟩ := (F₂.mem_verts _).mp hu₂
  exact hne (Fan.eq_and_idx_eq_of_vertAt_eq hk₁ hk₂ heq.symm).1

/-- **Fan Vertex-Degree Bound.** `∑ F ∈ fans P v, (F.len + 1) ≤ G.degree v`. -/
theorem sum_fan_len_add_one_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) (v : V) :
    ∑ F ∈ fans P v, (F.len + 1) ≤ G.degree v := by
  classical
  have hdisj : (fans P v : Set (Fan P v)).PairwiseDisjoint Fan.verts :=
    fun F₁ _ F₂ _ hne ↦ Fan.disjoint_verts hne
  have hsub : (fans P v).biUnion Fan.verts ⊆ G.neighborFinset v :=
    Finset.biUnion_subset.mpr fun F _ ↦ F.verts_subset_neighborFinset
  calc ∑ F ∈ fans P v, (F.len + 1)
      = ∑ F ∈ fans P v, F.verts.card := by simp only [Fan.card_verts]
    _ = ((fans P v).biUnion Fan.verts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- Outer face darts `{F.start, (P.rot ^ (F.len - 1)) F.start}` of a fan `F`. -/
noncomputable def Fan.outerDarts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : Finset G.Dart := by
  classical
  exact {F.start, (P.rot ^ (F.len - 1)) F.start}

theorem Fan.outerDarts_subset_darts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : F.outerDarts ⊆ F.darts := by
  classical
  intro d hd
  unfold Fan.outerDarts at hd
  rcases Finset.mem_insert.mp hd with rfl | hd'
  · exact (F.mem_darts F.start).mpr ⟨0, F.len_pos, by simp⟩
  · rw [Finset.mem_singleton] at hd'
    exact (F.mem_darts d).mpr ⟨F.len - 1, Nat.sub_lt F.len_pos Nat.one_pos, hd'.symm⟩

/-- Outer vertices `{F.vertAt 0, F.vertAt F.len}` of a fan `F`. -/
noncomputable def Fan.outerVerts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : Finset V := by
  classical
  exact {F.vertAt 0, F.vertAt F.len}

@[simp]
theorem Fan.mem_outerVerts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v)
    (u : V) : u ∈ F.outerVerts ↔ u = F.vertAt 0 ∨ u = F.vertAt F.len := by
  classical
  unfold Fan.outerVerts; simp

@[simp]
theorem Fan.card_outerVerts {G : SimpleGraph V} {P : PlanarRotation G} {v : V} (F : Fan P v) :
    F.outerVerts.card = 2 := by
  classical
  unfold Fan.outerVerts
  refine Finset.card_pair fun h ↦ ?_
  have h0 := (Fan.eq_and_idx_eq_of_vertAt_eq (Nat.zero_le F.len) le_rfl h).2
  have hpos := F.len_pos; omega

theorem Fan.outerVerts_subset_verts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) : F.outerVerts ⊆ F.verts := by
  intro u hu
  rcases (F.mem_outerVerts u).mp hu with rfl | rfl
  · exact (F.mem_verts _).mpr ⟨0, Nat.zero_le _, rfl⟩
  · exact (F.mem_verts _).mpr ⟨F.len, le_rfl, rfl⟩

/-- Any non-outer vertex `u ∈ F.verts \ F.outerVerts` lies on two consecutive `3`-face darts of
`F`. -/
theorem Fan.exists_two_threeFaces_of_notMem_outerVerts {G : SimpleGraph V} {P : PlanarRotation G}
    {v : V} (F : Fan P v) {u : V} (hu : u ∈ F.verts) (hout : u ∉ F.outerVerts) :
    ∃ k : ℕ, k + 1 < F.len ∧ u = F.vertAt (k + 1) ∧
      IsThreeFace P ((P.rot ^ k) F.start) ∧ IsThreeFace P ((P.rot ^ (k + 1)) F.start) := by
  obtain ⟨r, hr, rfl⟩ := (F.mem_verts u).mp hu
  have hr0 : r ≠ 0 := fun h ↦ hout ((F.mem_outerVerts _).mpr (Or.inl (h ▸ rfl)))
  have hrl : r ≠ F.len := fun h ↦ hout ((F.mem_outerVerts _).mpr (Or.inr (h ▸ rfl)))
  refine ⟨r - 1, by omega, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)],
    F.isThreeFace_rot_pow (r - 1) (by omega), F.isThreeFace_rot_pow _ (by omega)⟩

/-- If a `3`-face dart `(P.rot ^ k) F.start` (`k < F.len`) has one of its non-`v` boundary
vertices in `F.outerVerts`, then `(P.rot ^ k) F.start ∈ F.outerDarts`. -/
theorem Fan.mem_outerDarts_of_mem_outerVerts {G : SimpleGraph V} {P : PlanarRotation G} {v : V}
    (F : Fan P v) {k : ℕ} (hk : k < F.len) {u : V}
    (hu_bd : u = F.vertAt k ∨ u = F.vertAt (k + 1)) (hu_out : u ∈ F.outerVerts) :
    (P.rot ^ k) F.start ∈ F.outerDarts := by
  classical
  unfold Fan.outerDarts
  rcases hu_bd with rfl | rfl <;> rcases (F.mem_outerVerts _).mp hu_out with heq | heq
  · have hk0 := (Fan.eq_and_idx_eq_of_vertAt_eq hk.le (Nat.zero_le _) heq).2
    subst hk0; simp
  · exact False.elim (hk.ne (Fan.eq_and_idx_eq_of_vertAt_eq hk.le le_rfl heq).2)
  · exact False.elim ((Nat.succ_ne_zero k)
      (Fan.eq_and_idx_eq_of_vertAt_eq hk (Nat.zero_le _) heq).2)
  · have hkl := (Fan.eq_and_idx_eq_of_vertAt_eq hk le_rfl heq).2
    have hkeq : k = F.len - 1 := by omega
    rw [hkeq]; simp

/-- If `v` is incident to at least one non-`3`-face, every `3`-face dart at `v` belongs to a fan
centered at `v`. -/
theorem exists_fan_of_isThreeFace [Finite V] {G : SimpleGraph V} (P : PlanarRotation G) {v : V}
    (hnot : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    {d : G.Dart} (hd_fst : d.fst = v) (hd : IsThreeFace P d) :
    ∃ (F : Fan P v) (k : ℕ), k < F.len ∧ (P.rot ^ k) F.start = d := by
  classical
  have : Finite G.Dart := Finite.of_injective (fun x : G.Dart ↦ x.toProd) Dart.ext
  obtain ⟨d₀, hd₀_fst, hd₀⟩ := hnot
  obtain ⟨m₀, hm₀⟩ := Perm.SameCycle.exists_nat_pow_eq
    (P.sameCycle_of_fst_eq d₀ d (hd₀_fst.trans hd_fst.symm))
  have hm₀_pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with rfl | hpos
    · simp only [pow_zero, Perm.one_apply] at hm₀; exact False.elim (hd₀ (hm₀ ▸ hd))
    · exact hpos
  have hex_back : ∃ k : ℕ, ¬ IsThreeFace P (((P.rot⁻¹) ^ (k + 1)) d) := by
    refine ⟨m₀ - 1, ?_⟩
    have heq : ((P.rot⁻¹) ^ m₀) d = d₀ := by
      rw [← hm₀, ← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply]
    rwa [Nat.sub_add_cancel hm₀_pos, heq]
  set a := Nat.find hex_back
  set s : G.Dart := ((P.rot⁻¹) ^ a) d
  have hs_fst : s.fst = v := by
    have h := P.fst_rot_zpow (-(a : ℤ)) d
    rwa [zpow_neg, zpow_natCast, ← inv_pow, hd_fst] at h
  have hs_rot_inv : ¬ IsThreeFace P (P.rot⁻¹ s) := by
    have heq : P.rot⁻¹ s = ((P.rot⁻¹) ^ (a + 1)) d := by rw [pow_succ', Perm.mul_apply]
    exact heq ▸ Nat.find_spec hex_back
  have hs_le : ∀ r ≤ a, IsThreeFace P ((P.rot ^ r) s) := fun r hr ↦ by
    have heq : (P.rot ^ r) s = ((P.rot⁻¹) ^ (a - r)) d := by
      change (P.rot ^ r) (((P.rot⁻¹) ^ a) d) = ((P.rot⁻¹) ^ (a - r)) d
      have ha_eq : a = r + (a - r) := (Nat.add_sub_of_le hr).symm
      nth_rw 1 [ha_eq]
      rw [pow_add, Perm.mul_apply, ← Perm.mul_apply (P.rot ^ r), inv_pow, mul_inv_cancel,
        Perm.one_apply]
    rw [heq]
    rcases Nat.eq_zero_or_pos (a - r) with h0 | hpos
    · rw [h0, pow_zero, Perm.one_apply]; exact hd
    · have hmin := Nat.find_min hex_back (by omega : a - r - 1 < a)
      push Not at hmin; rwa [Nat.sub_add_cancel hpos] at hmin
  have hsd : (P.rot ^ a) s = d := by
    change (P.rot ^ a) (((P.rot⁻¹) ^ a) d) = d
    rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply]
  obtain ⟨n₀, hn₀⟩ := Perm.SameCycle.exists_nat_pow_eq
    (P.sameCycle_of_fst_eq s d₀ (hs_fst.trans hd₀_fst.symm))
  have hex_fwd : ∃ L : ℕ, 1 ≤ L ∧ ¬ IsThreeFace P ((P.rot ^ L) s) := by
    refine ⟨n₀, ?_, hn₀.symm ▸ hd₀⟩
    rcases Nat.eq_zero_or_pos n₀ with rfl | hpos
    · simp only [pow_zero, Perm.one_apply] at hn₀
      exact False.elim (hd₀ (hn₀ ▸ hs_le 0 (Nat.zero_le a)))
    · exact hpos
  set L := Nat.find hex_fwd
  have hL_spec := Nat.find_spec hex_fwd
  have hL_three : ∀ k < L, IsThreeFace P ((P.rot ^ k) s) := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero, Perm.one_apply]; exact hs_le 0 (Nat.zero_le a)
    · have hmin := Nat.find_min hex_fwd hk; push Not at hmin; exact hmin hk_pos
  have ha_lt_L : a < L := by
    by_contra hge; exact hL_spec.2 (hs_le L (by omega))
  exact ⟨⟨s, L, hs_fst, hL_spec.1, hL_three, hs_rot_inv, hL_spec.2⟩, a, ha_lt_L, hsd⟩

/-- Partition of `3`-face darts at `v` across `fans P v` when `v` has at least one non-`3`-face. -/
theorem biUnion_fans_darts [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PlanarRotation G) {v : V} (hnot : ∃ d₀ : G.Dart, d₀.fst = v ∧ ¬ IsThreeFace P d₀)
    [DecidablePred (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d)] :
    (fans P v).biUnion Fan.darts =
      Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ IsThreeFace P d) := by
  ext d
  simp only [Finset.mem_biUnion, mem_fans, true_and, Fan.mem_darts, Finset.mem_filter,
    Finset.mem_univ]
  refine ⟨fun ⟨F, k, hk, hkd⟩ ↦ ⟨?_, hkd ▸ F.isThreeFace_rot_pow k hk⟩,
    fun ⟨hd_fst, hd3⟩ ↦ ?_⟩
  · rw [← hkd]; simpa only [zpow_natCast, F.start_fst] using P.fst_rot_zpow k F.start
  · obtain ⟨F, k, hk, hkd⟩ := exists_fan_of_isThreeFace P hnot hd_fst hd3
    exact ⟨F, k, hk, hkd⟩

/-- If all faces incident to `v` are `3`-faces, then `v` has no bad neighbors. -/
theorem not_isBadNeighbor_of_forall_isThreeFace [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PlanarRotation G) {v u : V}
    (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d) :
    ¬ IsBadNeighbor G P v u := by
  rintro ⟨_, _, d, _, hconsec, hd4, _⟩
  have h4 : 4 ≤ faceLen P d := hd4
  rcases hconsec with hfp | hfpinv
  · have h3 : faceLen P (P.facePerm d) = 3 := hall (P.facePerm d) hfp
    rw [faceLen_facePerm] at h3; omega
  · have h3 : faceLen P (P.facePerm⁻¹ d) = 3 := hall (P.facePerm⁻¹ d) hfpinv
    rw [faceLen_facePerm_inv] at h3; omega

/-- **Bad Neighbors Are Fan Outer Vertices.** In a `2`-vertex-connected finite graph, every bad
neighbor `u` of `v` is an outer vertex of some fan centered at `v`. -/
theorem exists_fan_mem_outerVerts_of_isBadNeighbor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {v u : V}
    (hbad : IsBadNeighbor G P v u) :
    ∃ F ∈ fans P v, u ∈ F.outerVerts := by
  obtain ⟨hvu, hdeg_u, d, hd_fst, hconsec, hd4, hd_other⟩ := hbad
  have hd_not3 : ¬ IsThreeFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mp hd4
  let d_vu : G.Dart := ⟨(v, u), hvu⟩
  let d_uv : G.Dart := d_vu.symm
  let d₁ : G.Dart := P.facePerm⁻¹ d_vu
  have hd₁_fst : d₁.fst = u := facePerm_inv_fst_eq_snd P d_vu
  have hfp_d₁ : P.facePerm d₁ = d_vu := P.facePerm.apply_symm_apply d_vu
  have hfp_rot_inv : P.facePerm (P.rot⁻¹ d_vu) = d_uv := by
    rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply]
  have hne_uv_d₁ : d_uv ≠ d₁ := fun heq ↦ by
    have h1 : P.facePerm d_uv = d_vu := heq ▸ hfp_d₁
    have hrot : P.rot d_uv = d_uv := by
      have hs := congrArg Dart.symm h1
      simpa only [PlanarRotation.facePerm_apply, Dart.symm_symm] using hs
    have hper1 : Function.minimalPeriod P.rot d_uv ≤ 1 :=
      Function.IsPeriodicPt.minimalPeriod_le Nat.one_pos hrot
    rw [minimalPeriod_rot_eq_degree] at hper1
    change G.degree u ≤ 1 at hper1; omega
  have hnot_cyc : ¬ P.facePerm.SameCycle d_uv d₁ := fun hsc ↦
    P.fst_ne_of_sameCycle_facePerm h2 hne_uv_d₁ hsc hd₁_fst.symm
  rcases hconsec with hfp | hfpinv
  · have hfpd : P.facePerm d = d_vu := by
      apply Dart.ext
      exact Prod.ext hfp ((P.facePerm_snd d).trans hd_fst)
    have hd_eq : d = d₁ := P.facePerm.injective (hfpd.trans hfp_d₁.symm)
    have hd_vu_not3 : ¬ IsThreeFace P d_vu := fun h3 ↦ hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm P d, hfpd]; exact h3)
    have h3_uv : IsThreeFace P d_uv := hd_other d_uv rfl (hd_eq ▸ hnot_cyc)
    have h3_prev : IsThreeFace P (P.rot⁻¹ d_vu) := by
      change faceLen P (P.rot⁻¹ d_vu) = 3
      rw [← faceLen_facePerm P (P.rot⁻¹ d_vu), hfp_rot_inv]; exact h3_uv
    obtain ⟨F, k, hk, hkd⟩ := exists_fan_of_isThreeFace P ⟨d_vu, rfl, hd_vu_not3⟩
      (P.fst_rot_inv d_vu) h3_prev
    have hk_succ : (P.rot ^ (k + 1)) F.start = d_vu := by
      rw [pow_succ', Perm.mul_apply, hkd, Perm.inv_def, P.rot.apply_symm_apply]
    have hkl : k + 1 = F.len := by
      by_contra hne
      exact hd_vu_not3 (hk_succ ▸ F.isThreeFace_rot_pow (k + 1) (by omega))
    refine ⟨F, mem_fans P v F, (F.mem_outerVerts u).mpr (Or.inr ?_)⟩
    change u = ((P.rot ^ F.len) F.start).snd
    rw [← hkl, hk_succ]
  · have hy : P.rot (P.facePerm⁻¹ d) = d_vu := by
      have hs := congrArg Dart.symm (P.facePerm.apply_symm_apply d)
      have hrot_eq : P.rot (P.facePerm⁻¹ d) = d.symm := by
        simpa only [Perm.inv_def, PlanarRotation.facePerm_apply, Dart.symm_symm] using hs
      apply Dart.ext
      exact Prod.ext ((P.fst_rot _).trans hfpinv) (by rw [hrot_eq]; exact hd_fst)
    have hpinv_eq : P.facePerm⁻¹ d = P.rot⁻¹ d_vu :=
      P.rot.injective (by rw [hy, Perm.inv_def, P.rot.apply_symm_apply])
    have hd_eq : d = d_uv := by
      rw [← hfp_rot_inv, ← hpinv_eq, Perm.inv_def, P.facePerm.apply_symm_apply]
    have hprev_not3 : ¬ IsThreeFace P (P.rot⁻¹ d_vu) := fun h3 ↦ hd_not3 (by
      change faceLen P d = 3; rw [← faceLen_facePerm_inv P d, hpinv_eq]; exact h3)
    have h3_d₁ : IsThreeFace P d₁ := hd_other d₁ hd₁_fst
      (fun hsc ↦ hnot_cyc (hd_eq ▸ hsc.symm))
    have h3_vu : IsThreeFace P d_vu := by
      change faceLen P d_vu = 3; rw [← hfp_d₁, faceLen_facePerm]; exact h3_d₁
    obtain ⟨F, k, hk, hkd⟩ := exists_fan_of_isThreeFace P
      ⟨P.rot⁻¹ d_vu, P.fst_rot_inv d_vu, hprev_not3⟩ rfl h3_vu
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rfl
      · have hprev : (P.rot ^ (k - 1)) F.start = P.rot⁻¹ d_vu := by
          apply P.rot.injective
          rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hkd,
            Perm.inv_def, P.rot.apply_symm_apply]
        exact False.elim (hprev_not3 (hprev ▸ F.isThreeFace_rot_pow (k - 1) (by omega)))
    subst hk0
    simp only [pow_zero, Perm.one_apply] at hkd
    exact ⟨F, mem_fans P v F, (F.mem_outerVerts u).mpr
      (Or.inl (by change u = ((P.rot ^ 0) F.start).snd; simp [hkd, d_vu]))⟩

/-- If `v` is incident to a `4⁺`-face in a `2`-connected graph, every very bad neighbor `u` of `v`
is an interior vertex (`u ∈ F.verts \ F.outerVerts`) of some fan centered at `v`. -/
theorem exists_fan_mem_verts_notMem_outerVerts_of_isVeryBadNeighbor [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : PlanarRotation G) (h2 : G.IsVertexConnected 2)
    {v u : V} (h4 : ∃ d₀ : G.Dart, d₀.fst = v ∧ IsFourPlusFace P d₀)
    (hvbad : IsVeryBadNeighbor G P v u) :
    ∃ F ∈ fans P v, u ∈ F.verts ∧ u ∉ F.outerVerts := by
  obtain ⟨d₀, hd₀_fst, hd₀_4⟩ := h4
  have hd₀_not3 : ¬ IsThreeFace P d₀ := (isFourPlusFace_iff_not_isThreeFace P h2 d₀).mp hd₀_4
  obtain ⟨hvu, _, hall_u⟩ := hvbad
  let d_vu : G.Dart := ⟨(v, u), hvu⟩
  have h3_vu : IsThreeFace P d_vu := by
    have h3 := hall_u (P.facePerm⁻¹ d_vu) (facePerm_inv_fst_eq_snd P d_vu)
    change faceLen P d_vu = 3
    rw [← faceLen_facePerm_inv P d_vu]; exact h3
  have h3_prev : IsThreeFace P (P.rot⁻¹ d_vu) := by
    have hfp : P.facePerm (P.rot⁻¹ d_vu) = d_vu.symm := by
      rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply]
    have h3 := hall_u d_vu.symm rfl
    change faceLen P (P.rot⁻¹ d_vu) = 3
    rw [← faceLen_facePerm P (P.rot⁻¹ d_vu), hfp]; exact h3
  obtain ⟨F, k, hk, hkd⟩ := exists_fan_of_isThreeFace P ⟨d₀, hd₀_fst, hd₀_not3⟩
    (P.fst_rot_inv d_vu) h3_prev
  have hk_succ : (P.rot ^ (k + 1)) F.start = d_vu := by
    rw [pow_succ', Perm.mul_apply, hkd, Perm.inv_def, P.rot.apply_symm_apply]
  have hk1_lt : k + 1 < F.len := by
    by_contra hge
    have hkeq : k + 1 = F.len := by omega
    exact F.not_isThreeFace_rot_pow_len (hkeq ▸ hk_succ ▸ h3_vu)
  have hu_at : F.vertAt (k + 1) = u := by change ((P.rot ^ (k + 1)) F.start).snd = u; rw [hk_succ]
  refine ⟨F, mem_fans P v F, (F.mem_verts u).mpr ⟨k + 1, hk1_lt.le, hu_at⟩, fun hout ↦ ?_⟩
  rcases (F.mem_outerVerts u).mp hout with h0 | hl
  · exact (Nat.succ_ne_zero k)
      (Fan.eq_and_idx_eq_of_vertAt_eq hk1_lt.le (Nat.zero_le _) (hu_at.trans h0)).2
  · exact hk1_lt.ne (Fan.eq_and_idx_eq_of_vertAt_eq hk1_lt.le le_rfl (hu_at.trans hl)).2

end FanDecomposition

end Papers.arxiv_2105_11235
