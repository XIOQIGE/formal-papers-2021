module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeVPT
public import Papers.arxiv_2105_12093.TreeHull
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmented Spine Subtrees and General Tree DP Recurrences

This module formalizes the general-tree dynamic programming recurrences over connected induced
subtrees of `spineTree G` used in Theorem `thm:boundedspinetree` (`main.tex:580-595`) of
`arXiv:2105.12093`.

## Main definitions

* `augSpine`: the vertex subset of `G` consisting of a spine subset `S` together with all leaves
  of `G` adjacent to a vertex of `S`.
* `spineLeafDeg`: the number of leaves of `G` adjacent to a spine vertex `x`.
* `edgeCompFinset`: the spine-vertex subset corresponding to a connected component of
  `((spineTree G).induce S).deleteEdges {e}`.
* `vertexCompFinset`: the spine-vertex subset corresponding to a connected component of
  `((spineTree G).induce S).induce {x}ᶜ`.

## Main results

* `augSpine_univ`, `augSpine_disjoint`, `augSpine_connected`, `augSpine_singleton_isStar`.
* `dcValue_augSpine_recurrence`: exact `DC-value` DP recurrence over connected spine subtrees.
* `vptSum_augSpine_recurrence`: exact `VPT-sum` DP recurrence over connected spine subtrees.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Auxiliary Helpers -/

private lemma card_coe_set_finset_sp {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]

private lemma inf'_add_right_sp {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) (c : ℕ) :
    s.inf' hs f + c = s.inf' hs (fun x => f x + c) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun x hx => Nat.add_le_add_right (Finset.inf'_le f hx) c
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.inf'_le (fun y => f y + c) hx

private theorem dcValue_eq_add_components_of_isStar_sp {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hstar : IsStar G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    dcValue G = Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _
       dcValue C.toSimpleGraph) := by
  classical
  rcases isStar_iff.mp hstar with ⟨c, rfl⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab := SimpleGraph.starGraph_adj.mp he
    have hex : ∃ v : V, v ≠ c ∧ s(a, b) = s(c, v) := by
      rcases hab.2 with rfl | rfl
      · exact ⟨b, hab.1.symm, rfl⟩
      · exact ⟨a, hab.1, Sym2.eq_swap⟩
    rcases hex with ⟨v, hvc, hse⟩
    rw [hse]
    set H := (SimpleGraph.starGraph c).deleteEdges {s(c, v)}
    let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent _
    let C_v := H.connectedComponentMk v
    let C_c := H.connectedComponentMk c
    have hCv_only : ∀ w : V, H.connectedComponentMk w = C_v ↔ w = v := by
      intro w
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      obtain ⟨p⟩ := ConnectedComponent.exact h
      have hno : ∀ x : V, ¬ H.Adj v x := fun x hx => by
        rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff] at hx
        rcases hx.1.2 with h1 | rfl
        · exact hvc h1
        · exact hx.2 Sym2.eq_swap
      cases p.reverse with
      | nil => rfl
      | @cons _ z _ hvz _ => exact absurd hvz (hno z)
    have hCc_supp : ∀ w : V, w ≠ v → H.connectedComponentMk w = C_c := by
      intro w hwv
      by_cases hwc : w = c
      · subst hwc; rfl
      · apply ConnectedComponent.sound
        refine (?_ : H.Adj w c).reachable
        rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff]
        refine ⟨⟨hwc, Or.inr rfl⟩, fun heq => ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwc h1
        · exact hwv h1
    have hne_comp : C_v ≠ C_c := fun h => hvc ((hCv_only c).mp h.symm).symm
    have huniv : (Finset.univ : Finset H.ConnectedComponent) = {C_v, C_c} := by
      ext C
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine C.ind fun w => ?_
      by_cases hwv : w = v
      · exact Or.inl (hwv ▸ rfl)
      · exact Or.inr (hCc_supp w hwv)
    change dcValue (SimpleGraph.starGraph c) =
      Fintype.card V + ∑ C : H.ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)
    rw [huniv, Finset.sum_pair hne_comp]
    let _ : Fintype C_v := Fintype.ofFinite _
    let _ : Fintype C_c := Fintype.ofFinite _
    have hCv_star : IsStar C_v.toSimpleGraph := by
      refine isStar_iff.mpr ⟨⟨v, rfl⟩, ?_⟩
      ext x y
      have hxy : x = y := Subtype.ext (((hCv_only x.1).mp x.2).trans ((hCv_only y.1).mp y.2).symm)
      subst hxy
      simp
    have hCc_star : IsStar C_c.toSimpleGraph := by
      refine isStar_iff.mpr ⟨⟨c, rfl⟩, ?_⟩
      ext x y
      change H.Adj x.1 y.1 ↔ _
      rw [deleteEdges_adj, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
        Set.mem_singleton_iff]
      have hx_ne : x.1 ≠ v := fun h => by
        have hx : H.connectedComponentMk x.1 = C_c := x.2
        rw [h] at hx; exact hne_comp hx
      have hy_ne : y.1 ≠ v := fun h => by
        have hy : H.connectedComponentMk y.1 = C_c := y.2
        rw [h] at hy; exact hne_comp hy
      constructor
      · rintro ⟨⟨hne, h1 | h1⟩, _⟩
        · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inl (Subtype.ext h1)⟩
        · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inr (Subtype.ext h1)⟩
      · rintro ⟨hne, h1 | h1⟩
        · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inl (congrArg Subtype.val h1)⟩, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne h
          · exact hx_ne h
        · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inr (congrArg Subtype.val h1)⟩, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne h
          · exact hx_ne h
    have hCv_card : Fintype.card C_v = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun x => Subtype.ext ((hCv_only x.1).mp x.2)⟩
    have hCc_card : Fintype.card C_c = Fintype.card V - 1 := by
      have hbij : Fintype.card C_c = (Finset.univ.erase v).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x _
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hx : H.connectedComponentMk x.1 = C_c := x.2
          rw [h] at hx; exact hne_comp hx
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw
          exact ⟨⟨w, hCc_supp w (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, c, hvc⟩
    change dcValue (SimpleGraph.starGraph c) =
      Fintype.card V + (dcValue C_v.toSimpleGraph + dcValue C_c.toSimpleGraph)
    rw [dcValue_of_isStar (isStar_iff.mpr ⟨c, rfl⟩), dcValue_of_isStar hCv_star,
      dcValue_of_isStar hCc_star, hCv_card, hCc_card]
    set m := Fintype.card V - 1
    have hV_eq : Fintype.card V = m + 1 := by omega
    rw [hV_eq]
    have hdiv1 : 2 ∣ m * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hdiv2 : 2 ∣ (m + 1) * (m + 2) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h1 := Nat.mul_div_cancel' hdiv1
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' hdiv2
    have hge1 : 1 ≤ m * (m + 1) / 2 := by
      have hm1 : 1 ≤ m := by omega
      have : 2 ≤ m * (m + 1) := by nlinarith
      omega
    have halg : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

/-! ### Augmented Spine Subtrees (`main.tex:580-595`) -/

/-- For a subset `S` of spine vertices of `G`, `augSpine G S` is the union of `S` with all leaves
of `G` adjacent to a vertex of `S`. -/
noncomputable def augSpine {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S : Finset {v : V // v ∈ spineVertices G}) : Finset V := by
  classical
  exact S.image Subtype.val ∪ (treeLeaves G).filter fun v => ∃ x ∈ S, G.Adj v x.1

/-- Membership characterization for `augSpine`. -/
theorem mem_augSpine_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S : Finset {v : V // v ∈ spineVertices G}} {v : V} :
    v ∈ augSpine G S ↔
      (∃ x ∈ S, x.1 = v) ∨ (v ∈ treeLeaves G ∧ ∃ x ∈ S, G.Adj v x.1) := by
  classical
  simp [augSpine]

/-- Number of leaves of `G` adjacent to a spine vertex `x`. -/
noncomputable def spineLeafDeg {V : Type u} [Fintype V] (G : SimpleGraph V)
    (x : {v : V // v ∈ spineVertices G}) : ℕ := by
  classical
  exact ((treeLeaves G).filter fun v => G.Adj v x.1).card

/-- Equation lemma for `spineLeafDeg`. -/
theorem spineLeafDeg_eq_card {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : {v : V // v ∈ spineVertices G}) :
    spineLeafDeg G x = ((treeLeaves G).filter fun v => G.Adj v x.1).card := by
  classical
  unfold spineLeafDeg
  convert rfl

/-- The cardinality of `augSpine G S` equals `∑ x ∈ S, (1 + spineLeafDeg G x)`. -/
theorem card_augSpine_eq_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (S : Finset {v : V // v ∈ spineVertices G}) :
    (augSpine G S).card = ∑ x ∈ S, (1 + spineLeafDeg G x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : augSpine G ∅ = ∅ := by ext v; simp [mem_augSpine_iff]
    simp [he]
  | @insert x T hx ih =>
    have hdisj : Disjoint (augSpine G {x}) (augSpine G T) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [mem_augSpine_iff] at hv1 hv2
      rcases hv1 with ⟨y, hy, rfl⟩ | ⟨hvL, y, hy, hyv⟩
      · have hyx : y = x := Finset.mem_singleton.mp hy
        subst hyx
        rcases hv2 with ⟨z, hz, hzy⟩ | ⟨hxL, _⟩
        · exact hx (Subtype.ext hzy ▸ hz)
        · exact (mem_spineVertices_iff.mp y.2) hxL
      · have hyx : y = x := Finset.mem_singleton.mp hy
        subst hyx
        rcases hv2 with ⟨z, _, rfl⟩ | ⟨_, z, hz, hzv⟩
        · exact (mem_spineVertices_iff.mp z.2) hvL
        · obtain ⟨w, _, hw_only, _, _⟩ :=
            exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hvL
          have : z = y := Subtype.ext ((hw_only _ hzv).trans (hw_only _ hyv).symm)
          exact hx (this ▸ hz)
    have hunion : augSpine G (insert x T) = augSpine G {x} ∪ augSpine G T := by
      ext v
      simp only [Finset.mem_union, mem_augSpine_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨y, rfl | hy, rfl⟩ | ⟨hL, y, rfl | hy, hvy⟩)
        · exact Or.inl (Or.inl ⟨y, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
        · exact Or.inl (Or.inr ⟨hL, y, rfl, hvy⟩)
        · exact Or.inr (Or.inr ⟨hL, y, hy, hvy⟩)
      · rintro ((⟨y, rfl, rfl⟩ | ⟨hL, y, rfl, hvy⟩) | (⟨y, hy, rfl⟩ | ⟨hL, y, hy, hvy⟩))
        · exact Or.inl ⟨y, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨hL, y, Or.inl rfl, hvy⟩
        · exact Or.inl ⟨y, Or.inr hy, rfl⟩
        · exact Or.inr ⟨hL, y, Or.inr hy, hvy⟩
    have hsing : (augSpine G {x}).card = 1 + spineLeafDeg G x := by
      have hsub_eq : augSpine G {x} = insert x.1 ((treeLeaves G).filter fun v => G.Adj v x.1) := by
        ext v
        simp only [mem_augSpine_iff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (⟨y, rfl, rfl⟩ | ⟨hL, y, rfl, hvy⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hL, hvy⟩
        · rintro (rfl | ⟨hL, hvx⟩)
          · exact Or.inl ⟨x, rfl, rfl⟩
          · exact Or.inr ⟨hL, x, rfl, hvx⟩
      have hnotmem : x.1 ∉ (treeLeaves G).filter fun v => G.Adj v x.1 := fun h =>
        (mem_spineVertices_iff.mp x.2) (Finset.mem_filter.mp h).1
      rw [hsub_eq, Finset.card_insert_of_notMem hnotmem, spineLeafDeg_eq_card]
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsing, ih, Finset.sum_insert hx]

/-- Spine-vertex finset of a connected component `D` after deleting an edge `e` from
`(spineTree G).induce (S : Set _)`. -/
noncomputable def edgeCompFinset {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S : Finset {v : V // v ∈ spineVertices G})
    (e : Sym2 (S : Set {v : V // v ∈ spineVertices G}))
    (D : (((spineTree G).induce (S : Set _)).deleteEdges {e}).ConnectedComponent) :
    Finset {v : V // v ∈ spineVertices G} := by
  classical
  exact S.filter fun z =>
    ∃ hz : z ∈ S, (((spineTree G).induce (S : Set _)).deleteEdges {e}).connectedComponentMk
      ⟨z, hz⟩ = D

/-- Membership characterization for `edgeCompFinset`. -/
theorem mem_edgeCompFinset_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S : Finset {v : V // v ∈ spineVertices G}}
    {e : Sym2 (S : Set {v : V // v ∈ spineVertices G})}
    {D : (((spineTree G).induce (S : Set _)).deleteEdges {e}).ConnectedComponent}
    {z : {v : V // v ∈ spineVertices G}} :
    z ∈ edgeCompFinset G S e D ↔
      ∃ hz : z ∈ S,
        (((spineTree G).induce (S : Set _)).deleteEdges {e}).connectedComponentMk ⟨z, hz⟩ = D := by
  classical
  simp only [edgeCompFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Spine-vertex finset of a connected component `D` after deleting a vertex `x` from
`(spineTree G).induce (S : Set _)`. -/
noncomputable def vertexCompFinset {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S : Finset {v : V // v ∈ spineVertices G})
    (x : (S : Set {v : V // v ∈ spineVertices G}))
    (D : (((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)).ConnectedComponent) :
    Finset {v : V // v ∈ spineVertices G} := by
  classical
  exact S.filter fun z =>
    ∃ (hz : z ∈ S) (hne : (⟨z, hz⟩ : (S : Set _)) ∈ ({x}ᶜ : Set _)),
      (((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)).connectedComponentMk
        ⟨⟨z, hz⟩, hne⟩ = D

/-- Membership characterization for `vertexCompFinset`. -/
theorem mem_vertexCompFinset_iff {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S : Finset {v : V // v ∈ spineVertices G}}
    {x : (S : Set {v : V // v ∈ spineVertices G})}
    {D : (((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)).ConnectedComponent}
    {z : {v : V // v ∈ spineVertices G}} :
    z ∈ vertexCompFinset G S x D ↔
      ∃ (hz : z ∈ S) (hne : (⟨z, hz⟩ : (S : Set _)) ∈ ({x}ᶜ : Set _)),
        (((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)).connectedComponentMk
          ⟨⟨z, hz⟩, hne⟩ = D := by
  classical
  simp only [vertexCompFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The augmented full spine equals `Finset.univ`. -/
theorem augSpine_univ {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    augSpine G Finset.univ = Finset.univ := by
  classical
  ext v
  simp only [mem_augSpine_iff, Finset.mem_univ, true_and, iff_true]
  by_cases hv : v ∈ treeLeaves G
  · obtain ⟨u, huv, _, _, hu_sp⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hv
    exact Or.inr ⟨hv, ⟨u, hu_sp⟩, huv.symm⟩
  · exact Or.inl ⟨⟨v, mem_spineVertices_iff.mpr hv⟩, rfl⟩

/-- `augSpine G S` is disjoint for disjoint spine subsets `S₁, S₂`. -/
theorem augSpine_disjoint {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {S₁ S₂ : Finset {v : V // v ∈ spineVertices G}} (hdisj : Disjoint S₁ S₂) :
    Disjoint (augSpine G S₁) (augSpine G S₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_augSpine_iff] at hv1 hv2
  rcases hv1 with ⟨x, hx, rfl⟩ | ⟨hvL, x, hx, hxv⟩
  · rcases hv2 with ⟨y, hy, hyx⟩ | ⟨hxL, _⟩
    · exact Finset.disjoint_left.mp hdisj hx (Subtype.ext hyx ▸ hy)
    · exact (mem_spineVertices_iff.mp x.2) hxL
  · rcases hv2 with ⟨y, _, rfl⟩ | ⟨_, y, hy, hyv⟩
    · exact (mem_spineVertices_iff.mp y.2) hvL
    · obtain ⟨w, _, hw_only, _, _⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hvL
      have hxy : x = y := Subtype.ext ((hw_only _ hxv).trans (hw_only _ hyv).symm)
      exact Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)

/-- `augSpine` is monotone in the spine subset `S`. -/
theorem augSpine_mono {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S₁ S₂ : Finset {v : V // v ∈ spineVertices G}} (hsub : S₁ ⊆ S₂) :
    augSpine G S₁ ⊆ augSpine G S₂ := fun v hv => by
  rcases mem_augSpine_iff.mp hv with ⟨x, hx, hxv⟩ | ⟨hL, x, hx, hxv⟩
  · exact mem_augSpine_iff.mpr (Or.inl ⟨x, hsub hx, hxv⟩)
  · exact mem_augSpine_iff.mpr (Or.inr ⟨hL, x, hsub hx, hxv⟩)

/-- For any connected spine subset `S`, `G[augSpine G S]` is connected. -/
theorem augSpine_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    {S : Finset {v : V // v ∈ spineVertices G}}
    (hS : S ∈ connectedSubtrees (spineTree G)) :
    (G.induce (augSpine G S : Set V)).Connected := by
  classical
  rcases mem_connectedSubtrees_iff.mp hS with ⟨⟨x₀, hx₀⟩, hS_conn⟩
  have hx₀_mem : x₀.1 ∈ augSpine G S := mem_augSpine_iff.mpr (Or.inl ⟨x₀, hx₀, rfl⟩)
  refine { preconnected := fun u v => ?_, nonempty := ⟨⟨x₀.1, hx₀_mem⟩⟩ }
  let emb : (spineTree G).induce (S : Set _) →g G.induce (augSpine G S : Set V) :=
    { toFun := fun x => ⟨x.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x.1, x.2, rfl⟩)⟩
      map_rel' := fun h => spineTree_adj.mp h }
  have hto : ∀ z : (augSpine G S : Set V),
      (G.induce (augSpine G S : Set V)).Reachable ⟨x₀.1, hx₀_mem⟩ z := by
    intro z
    rcases mem_augSpine_iff.mp z.2 with ⟨x, hx, hxz⟩ | ⟨_, x, hx, hzx⟩
    · obtain ⟨q⟩ := hS_conn ⟨x₀, hx₀⟩ ⟨x, hx⟩
      exact ⟨(q.map emb).copy (Subtype.ext rfl) (Subtype.ext hxz)⟩
    · obtain ⟨q⟩ := hS_conn ⟨x₀, hx₀⟩ ⟨x, hx⟩
      have h1 : (G.induce (augSpine G S : Set V)).Reachable ⟨x₀.1, hx₀_mem⟩
          ⟨x.1, mem_augSpine_iff.mpr (Or.inl ⟨x, hx, rfl⟩)⟩ :=
        ⟨(q.map emb).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
      have hstep : (G.induce (augSpine G S : Set V)).Adj
          ⟨x.1, mem_augSpine_iff.mpr (Or.inl ⟨x, hx, rfl⟩)⟩ z := hzx.symm
      exact h1.trans hstep.reachable
  exact (hto u).symm.trans (hto v)

/-- For a singleton spine subset `{x}`, `G[augSpine G {x}]` is a star centered at `x`. -/
theorem augSpine_singleton_isStar {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) (x : {v : V // v ∈ spineVertices G}) :
    IsStar (G.induce (augSpine G {x} : Set V)) := by
  classical
  let c : (augSpine G {x} : Set V) :=
    ⟨x.1, mem_augSpine_iff.mpr (Or.inl ⟨x, Finset.mem_singleton_self x, rfl⟩)⟩
  refine isStar_iff.mpr ⟨c, ?_⟩
  ext u v
  change G.Adj u.1 v.1 ↔ (SimpleGraph.starGraph c).Adj u v
  rw [SimpleGraph.starGraph_adj]
  have hu := mem_augSpine_iff.mp u.2
  have hv := mem_augSpine_iff.mp v.2
  simp only [Finset.mem_singleton, exists_eq_left] at hu hv
  constructor
  · intro huv
    refine ⟨fun h => huv.ne (congrArg Subtype.val h), ?_⟩
    rcases hu with hu0 | ⟨huL, _⟩
    · exact Or.inl (Subtype.ext hu0.symm)
    · rcases hv with hv0 | ⟨hvL, _⟩
      · exact Or.inr (Subtype.ext hv0.symm)
      · obtain ⟨w, _, hw_only, _, hw_sp⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard huL
        exact absurd ((hw_only v.1 huv) ▸ hvL) (mem_spineVertices_iff.mp hw_sp)
  · rintro ⟨hne, rfl | rfl⟩
    · rcases hv with hv0 | ⟨_, hv_adj⟩
      · exact absurd (Subtype.ext hv0) hne
      · exact hv_adj.symm
    · rcases hu with hu0 | ⟨_, hu_adj⟩
      · exact absurd (Subtype.ext hu0.symm) hne
      · exact hu_adj

/-- In a tree `T`, deleting an edge `s(x, y)` puts `x` and `y` in distinct connected components. -/
private lemma endpoints_ne_component_deleteEdge {W : Type u} {T : SimpleGraph W}
    (hAcyc : T.IsAcyclic) {x y : W} (hxy : T.Adj x y) :
    (T.deleteEdges {s(x, y)}).connectedComponentMk x ≠
      (T.deleteEdges {s(x, y)}).connectedComponentMk y := by
  classical
  intro h_same
  obtain ⟨qxy⟩ := ConnectedComponent.exact h_same
  let emb : T.deleteEdges {s(x, y)} →g T := ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
  have hp1 : (qxy.toPath.1.map emb).IsPath := qxy.toPath.2.map Function.injective_id
  have hp2 : hxy.toWalk.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne])
  have heqp : qxy.toPath.1.map emb = hxy.toWalk :=
    congrArg Subtype.val ((hAcyc.subsingleton_path x y).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  have hmem_e : s(x, y) ∈ (qxy.toPath.1.map emb).edges := by rw [heqp]; simp [emb]
  rw [Walk.edges_map, List.mem_map] at hmem_e
  rcases hmem_e with ⟨e', he', heq'⟩
  have hnot : s(x, y) ∉ qxy.toPath.1.edges := fun h => by
    have hmem_es : s(x, y) ∈ (T.deleteEdges {s(x, y)}).edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet qxy.toPath.1 h
    exact (deleteEdges_adj.mp hmem_es).2 rfl
  have : e' = s(x, y) := by
    induction e' using Sym2.ind with
    | _ u' w' => simpa [emb] using heq'
  exact hnot (this ▸ he')

/-- Helper: deleting a spine edge `s(x, y)` inside `(spineTree G)[S]` partitions
`G[augSpine G S] - s(xH, yH)` into components isomorphic to `G[augSpine G (edgeCompFinset ...)]`. -/
private theorem augSpine_delete_edge_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {S : Finset {v : V // v ∈ spineVertices G}}
    (hS : S ∈ connectedSubtrees (spineTree G))
    {x y : (S : Set {v : V // v ∈ spineVertices G})}
    (hxy : ((spineTree G).induce (S : Set _)).Adj x y) :
    let H := G.induce (augSpine G S : Set V)
    let xH : (augSpine G S : Set V) := ⟨x.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x.1, x.2, rfl⟩)⟩
    let yH : (augSpine G S : Set V) := ⟨y.1.1, mem_augSpine_iff.mpr (Or.inl ⟨y.1, y.2, rfl⟩)⟩
    let HS := ((spineTree G).induce (S : Set _)).deleteEdges {s(x, y)}
    have : Fintype (H.deleteEdges {s(xH, yH)}).ConnectedComponent := fintypeConnectedComponent _
    have : Fintype HS.ConnectedComponent := fintypeConnectedComponent _
    (∑ C : (H.deleteEdges {s(xH, yH)}).ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) =
      ∑ D : HS.ConnectedComponent,
        dcValue (G.induce (augSpine G (edgeCompFinset G S s(x, y) D) : Set V)) := by
  classical
  intro H xH yH HS
  set H' := H.deleteEdges {s(xH, yH)}
  let _ : Fintype H'.ConnectedComponent := fintypeConnectedComponent _
  let _ : Fintype HS.ConnectedComponent := fintypeConnectedComponent _
  let compSet := edgeCompFinset G S s(x, y)
  have hcomp_sub : ∀ D : HS.ConnectedComponent, compSet D ⊆ S := fun D z hz =>
    (mem_edgeCompFinset_iff.mp hz).1
  have hcomp_conn : ∀ D : HS.ConnectedComponent, compSet D ∈ connectedSubtrees (spineTree G) := by
    intro D
    obtain ⟨⟨z₀, hz₀⟩⟩ := D.connected_toSimpleGraph.nonempty
    have hz₀_mem : z₀.1 ∈ compSet D := mem_edgeCompFinset_iff.mpr ⟨z₀.2, hz₀⟩
    refine mem_connectedSubtrees_iff.mpr
      ⟨⟨z₀.1, hz₀_mem⟩, { preconnected := fun a b => ?_, nonempty := ⟨⟨z₀.1, hz₀_mem⟩⟩ }⟩
    obtain ⟨haS, haD⟩ := mem_edgeCompFinset_iff.mp a.2
    obtain ⟨hbS, hbD⟩ := mem_edgeCompFinset_iff.mp b.2
    obtain ⟨q⟩ := ConnectedComponent.exact (haD.trans hbD.symm)
    have hwalk : ∀ {u w : (S : Set _)} (q : HS.Walk u w) (hu : HS.connectedComponentMk u = D),
        ((spineTree G).induce (compSet D : Set _)).Reachable
          ⟨u.1, mem_edgeCompFinset_iff.mpr ⟨u.2, hu⟩⟩
          ⟨w.1, mem_edgeCompFinset_iff.mpr
            ⟨w.2, (ConnectedComponent.sound q.reachable).symm.trans hu⟩⟩ := by
      intro u w q hu
      induction q with
      | nil => exact Reachable.refl _
      | @cons u c w huc q' ih =>
        have hc : HS.connectedComponentMk c = D :=
          (ConnectedComponent.sound huc.reachable).symm.trans hu
        have hstep : ((spineTree G).induce (compSet D : Set _)).Adj
            ⟨u.1, mem_edgeCompFinset_iff.mpr ⟨u.2, hu⟩⟩
            ⟨c.1, mem_edgeCompFinset_iff.mpr ⟨c.2, hc⟩⟩ := (deleteEdges_adj.mp huc).1
        exact hstep.reachable.trans (ih hc)
    exact hwalk q haD
  have hmem_unique : ∀ v : V, v ∈ augSpine G S →
      ∃! D : HS.ConnectedComponent, v ∈ augSpine G (compSet D) := by
    intro v hv
    rcases mem_augSpine_iff.mp hv with ⟨z, hz, rfl⟩ | ⟨hvL, z, hz, hvz⟩
    · let D := HS.connectedComponentMk ⟨z, hz⟩
      have hzin : z ∈ compSet D := mem_edgeCompFinset_iff.mpr ⟨hz, rfl⟩
      refine ⟨D, mem_augSpine_iff.mpr (Or.inl ⟨z, hzin, rfl⟩), fun D' hD' => ?_⟩
      by_contra hne
      have hdisj : Disjoint (compSet D') (compSet D) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hne ((mem_edgeCompFinset_iff.mp h1).2.symm.trans (mem_edgeCompFinset_iff.mp h2).2)
      exact Finset.disjoint_left.mp (augSpine_disjoint hTree hcard hdisj) hD'
        (mem_augSpine_iff.mpr (Or.inl ⟨z, hzin, rfl⟩))
    · let D := HS.connectedComponentMk ⟨z, hz⟩
      have hzin : z ∈ compSet D := mem_edgeCompFinset_iff.mpr ⟨hz, rfl⟩
      refine ⟨D, mem_augSpine_iff.mpr (Or.inr ⟨hvL, z, hzin, hvz⟩), fun D' hD' => ?_⟩
      by_contra hne
      have hdisj : Disjoint (compSet D') (compSet D) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hne ((mem_edgeCompFinset_iff.mp h1).2.symm.trans (mem_edgeCompFinset_iff.mp h2).2)
      exact Finset.disjoint_left.mp (augSpine_disjoint hTree hcard hdisj) hD'
        (mem_augSpine_iff.mpr (Or.inr ⟨hvL, z, hzin, hvz⟩))
  have hno_cross : ∀ (u w : (augSpine G S : Set V)) (D₁ D₂ : HS.ConnectedComponent),
      D₁ ≠ D₂ → u.1 ∈ augSpine G (compSet D₁) → w.1 ∈ augSpine G (compSet D₂) →
      ¬ H'.Adj u w := by
    intro u w D₁ D₂ hne hu hw hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    rcases mem_augSpine_iff.mp hu with ⟨a, ha, hau⟩ | ⟨huL, a, ha, hua⟩
    · rcases mem_augSpine_iff.mp hw with ⟨b, hb, hbw⟩ | ⟨hwL, b, hb, hwb⟩
      · obtain ⟨haS, haD⟩ := mem_edgeCompFinset_iff.mp ha
        obtain ⟨hbS, hbD⟩ := mem_edgeCompFinset_iff.mp hb
        have hab_sp : ((spineTree G).induce (S : Set _)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ :=
          spineTree_adj.mpr (hau ▸ hbw ▸ hadj.1)
        have hnot_del : s((⟨a, haS⟩ : (S : Set _)), ⟨b, hbS⟩) ≠ s(x, y) := fun heq => by
          apply hadj.2
          let proj : {t : {v : V // v ∈ spineVertices G} // t ∈ (S : Set _)} → V := fun t => t.1.1
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu_x : u = xH := Subtype.ext (hau.symm.trans (congrArg proj h1))
            have hw_y : w = yH := Subtype.ext (hbw.symm.trans (congrArg proj h2))
            rw [hu_x, hw_y]
          · have hu_y : u = yH := Subtype.ext (hau.symm.trans (congrArg proj h1))
            have hw_x : w = xH := Subtype.ext (hbw.symm.trans (congrArg proj h2))
            rw [hu_y, hw_x, Sym2.eq_swap]
        have hab_HS : HS.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := deleteEdges_adj.mpr ⟨hab_sp, hnot_del⟩
        exact hne (haD.symm.trans ((ConnectedComponent.sound hab_HS.reachable).trans hbD))
      · obtain ⟨t, _, ht_only, _, _⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hwL
        have h_eq : a = b :=
          Subtype.ext (hau.trans ((ht_only _ hadj.1.symm).trans (ht_only _ hwb).symm))
        exact hne ((mem_edgeCompFinset_iff.mp ha).2.symm.trans
          (by subst h_eq; exact (mem_edgeCompFinset_iff.mp hb).2))
    · obtain ⟨t, _, ht_only, _, _⟩ :=
        exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard huL
      have hw_eq : w.1 = a.1 := (ht_only _ hadj.1).trans (ht_only _ hua).symm
      rcases mem_augSpine_iff.mp hw with ⟨b, hb, hbw⟩ | ⟨hwL, _⟩
      · have h_eq : a = b := Subtype.ext (hw_eq.symm.trans hbw.symm)
        exact hne ((mem_edgeCompFinset_iff.mp ha).2.symm.trans
          (by subst h_eq; exact (mem_edgeCompFinset_iff.mp hb).2))
      · exact (mem_spineVertices_iff.mp a.2) (hw_eq ▸ hwL)
  have hxy_ne : HS.connectedComponentMk x ≠ HS.connectedComponentMk y :=
    endpoints_ne_component_deleteEdge
      (isTree_induce_of_connected (spineTree_isTree hTree hcard)
        (mem_connectedSubtrees_iff.mp hS).2).isAcyclic hxy
  have hx_in : xH.1 ∈ augSpine G (compSet (HS.connectedComponentMk x)) :=
    mem_augSpine_iff.mpr (Or.inl ⟨x.1, mem_edgeCompFinset_iff.mpr ⟨x.2, rfl⟩, rfl⟩)
  have hy_in : yH.1 ∈ augSpine G (compSet (HS.connectedComponentMk y)) :=
    mem_augSpine_iff.mpr (Or.inl ⟨y.1, mem_edgeCompFinset_iff.mpr ⟨y.2, rfl⟩, rfl⟩)
  have hcomp_iso : ∀ D : HS.ConnectedComponent, ∃ C : H'.ConnectedComponent,
      (∀ u : (augSpine G S : Set V),
        H'.connectedComponentMk u = C ↔ u.1 ∈ augSpine G (compSet D)) ∧
      (∀ _ : Fintype C,
        dcValue C.toSimpleGraph = dcValue (G.induce (augSpine G (compSet D) : Set V))) := by
    intro D
    have hD_conn := augSpine_connected (hcomp_conn D)
    have hsub_S : augSpine G (compSet D) ⊆ augSpine G S := augSpine_mono (hcomp_sub D)
    obtain ⟨v₀⟩ := hD_conn.nonempty
    let C := H'.connectedComponentMk ⟨v₀.1, hsub_S v₀.2⟩
    have hiff : ∀ u : (augSpine G S : Set V),
        H'.connectedComponentMk u = C ↔ u.1 ∈ augSpine G (compSet D) := by
      intro u
      constructor
      · intro hu
        obtain ⟨q⟩ := ConnectedComponent.exact hu.symm
        suffices ∀ {a b} (q : H'.Walk a b),
            a.1 ∈ augSpine G (compSet D) → b.1 ∈ augSpine G (compSet D) from this q v₀.2
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons a c b hac q' ih =>
          obtain ⟨Dc, hDc, _⟩ := hmem_unique c.1 c.2
          by_cases hDD : D = Dc
          · exact ih (hDD ▸ hDc)
          · exact absurd hac (hno_cross a c D Dc hDD ha hDc)
      · intro hu
        obtain ⟨q⟩ := hD_conn ⟨u.1, hu⟩ v₀
        let emb : G.induce (augSpine G (compSet D) : Set V) →g H' :=
          { toFun := fun z => ⟨z.1, hsub_S z.2⟩
            map_rel' := fun {a b} hab => by
              refine deleteEdges_adj.mpr ⟨hab, fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ha_eq : a.1 = xH.1 := congrArg Subtype.val h1
                have hb_eq : b.1 = yH.1 := congrArg Subtype.val h2
                have hDx := (hmem_unique xH.1 xH.2).unique (ha_eq ▸ a.2) hx_in
                have hDy := (hmem_unique yH.1 yH.2).unique (hb_eq ▸ b.2) hy_in
                exact hxy_ne (hDx.symm.trans hDy)
              · have ha_eq : a.1 = yH.1 := congrArg Subtype.val h1
                have hb_eq : b.1 = xH.1 := congrArg Subtype.val h2
                have hDy := (hmem_unique yH.1 yH.2).unique (ha_eq ▸ a.2) hy_in
                have hDx := (hmem_unique xH.1 xH.2).unique (hb_eq ▸ b.2) hx_in
                exact hxy_ne (hDx.symm.trans hDy) }
        exact ConnectedComponent.sound ⟨(q.map emb).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    let φ : C.toSimpleGraph ≃g G.induce (augSpine G (compSet D) : Set V) :=
      { toFun := fun z => ⟨z.1.1, (hiff z.1).mp z.2⟩
        invFun := fun z => ⟨⟨z.1, hsub_S z.2⟩, (hiff _).mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {a b} => by
          change G.Adj a.1.1 b.1.1 ↔ H'.Adj a.1 b.1
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨fun h => ⟨h, fun heq => ?_⟩, fun h => h.1⟩
          have haD := (hiff a.1).mp a.2
          have hbD := (hiff b.1).mp b.2
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hDx := (hmem_unique xH.1 xH.2).unique (h1 ▸ haD) hx_in
            have hDy := (hmem_unique yH.1 yH.2).unique (h2 ▸ hbD) hy_in
            exact hxy_ne (hDx.symm.trans hDy)
          · have hDy := (hmem_unique yH.1 yH.2).unique (h1 ▸ haD) hy_in
            have hDx := (hmem_unique xH.1 xH.2).unique (h2 ▸ hbD) hx_in
            exact hxy_ne (hDx.symm.trans hDy) }
    exact ⟨C, hiff, fun _ => dcValue_iso φ⟩
  choose fC hfC_iff hfC_val using hcomp_iso
  dsimp only
  symm
  refine Finset.sum_bij (fun D _ => fC D) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro D₁ _ D₂ _ heq
    obtain ⟨v₀⟩ := (augSpine_connected (hcomp_conn D₁)).nonempty
    have hv₀_S : v₀.1 ∈ augSpine G S := augSpine_mono (hcomp_sub D₁) v₀.2
    have h1 := (hfC_iff D₁ ⟨v₀.1, hv₀_S⟩).mpr v₀.2
    have h2 := (hfC_iff D₂ ⟨v₀.1, hv₀_S⟩).mp (h1.trans heq)
    exact (hmem_unique v₀.1 hv₀_S).unique v₀.2 h2
  · intro C _
    obtain ⟨u⟩ := C.connected_toSimpleGraph.nonempty
    obtain ⟨D, hD, _⟩ := hmem_unique u.1.1 u.1.2
    exact ⟨D, Finset.mem_univ _, ((hfC_iff D u.1).mpr hD).symm.trans u.2⟩
  · intro D _
    exact (hfC_val D (Fintype.ofFinite _)).symm

/-- **General spine-subtree `DC-value` DP recurrence** (`thm:boundedspinetree`, `main.tex:580-586`):
for any finite tree `G` on `≥ 3` vertices and any nonempty connected spine subset `S` with at least
`2` spine vertices, `dcValue (G[augSpine G S])` equals `|augSpine G S|` plus the minimum over all
edges `e` of `(spineTree G)[S]` of the sum of `dcValue (G[augSpine G C])` over the connected
components `C` of `(spineTree G)[S] - e`. -/
theorem dcValue_augSpine_recurrence {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {S : Finset {v : V // v ∈ spineVertices G}}
    (hS : S ∈ connectedSubtrees (spineTree G)) (hS2 : 2 ≤ S.card) :
    let TS := (spineTree G).induce (S : Set _)
    have : Fintype TS.edgeSet := Fintype.ofFinite _
    have hne : TS.edgeFinset.Nonempty := by
      have hTS_tree := isTree_induce_of_connected (spineTree_isTree hTree hcard)
        (mem_connectedSubtrees_iff.mp hS).2
      have hc : TS.edgeFinset.card + 1 = S.card := by
        simpa [card_coe_set_finset_sp S] using hTS_tree.card_edgeFinset
      exact Finset.card_pos.mp (by omega)
    dcValue (G.induce (augSpine G S : Set V)) =
      (augSpine G S).card + TS.edgeFinset.inf' hne (fun e =>
        have : Fintype (TS.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
        ∑ D : (TS.deleteEdges {e}).ConnectedComponent,
          dcValue (G.induce (augSpine G (edgeCompFinset G S e D) : Set V))) := by
  classical
  intro TS
  let _ : Fintype TS.edgeSet := Fintype.ofFinite _
  have hne : TS.edgeFinset.Nonempty := by
    have hTS_tree := isTree_induce_of_connected (spineTree_isTree hTree hcard)
      (mem_connectedSubtrees_iff.mp hS).2
    have hc : TS.edgeFinset.card + 1 = S.card := by
      simpa [card_coe_set_finset_sp S] using hTS_tree.card_edgeFinset
    exact Finset.card_pos.mp (by omega)
  dsimp only
  set H := G.induce (augSpine G S : Set V)
  have hH_conn : H.Connected := augSpine_connected hS
  have hH_tree : H.IsTree := isTree_induce_of_connected hTree hH_conn
  have hH_card : Fintype.card (augSpine G S : Set V) = (augSpine G S).card :=
    card_coe_set_finset_sp _
  have hedge_corr : ∀ e ∈ TS.edgeFinset,
      ∃ eH : Sym2 (augSpine G S : Set V), eH ∈ H.edgeFinset ∧
        (have : Fintype (H.deleteEdges {eH}).ConnectedComponent := fintypeConnectedComponent _
         have : Fintype (TS.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
         (∑ C : (H.deleteEdges {eH}).ConnectedComponent,
           (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) =
         ∑ D : (TS.deleteEdges {e}).ConnectedComponent,
           dcValue (G.induce (augSpine G (edgeCompFinset G S e D) : Set V))) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : TS.Adj x y := TS.mem_edgeFinset.mp he
      let xH : (augSpine G S : Set V) := ⟨x.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x.1, x.2, rfl⟩)⟩
      let yH : (augSpine G S : Set V) := ⟨y.1.1, mem_augSpine_iff.mpr (Or.inl ⟨y.1, y.2, rfl⟩)⟩
      have hxyH : H.Adj xH yH := spineTree_adj.mp hxy
      exact ⟨s(xH, yH), H.mem_edgeFinset.mpr hxyH, augSpine_delete_edge_sum hTree hcard hS hxy⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨eH₀, heH₀, hsum₀⟩ := hedge_corr e₀ he₀
  have hne_H : H.edgeFinset.Nonempty := ⟨eH₀, heH₀⟩
  apply le_antisymm
  · rw [← hH_card, Nat.add_comm, inf'_add_right_sp]
    refine Finset.le_inf' _ _ fun e he => ?_
    obtain ⟨eH, heH, hsum⟩ := hedge_corr e he
    rw [← eptSum_eq_dcValue hH_conn, eptSum_eq_rec hH_conn hne_H]
    refine (Finset.inf'_le _ heH).trans_eq ?_
    dsimp only at hsum ⊢
    let _ : Fintype (H.deleteEdges {eH}).ConnectedComponent := fintypeConnectedComponent _
    have hconv : (∑ C : (H.deleteEdges {eH}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph)) =
        (∑ C : (H.deleteEdges {eH}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) :=
      Finset.sum_congr rfl fun C _ => by
        let _ : Fintype C := Fintype.ofFinite _
        exact eptSum_eq_dcValue C.connected_toSimpleGraph
    change Fintype.card _ + ∑ C : (H.deleteEdges {eH}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph) = _
    rw [hconv, hsum, Nat.add_comm]
  · by_cases hstar : IsStar H
    · have heq := dcValue_eq_add_components_of_isStar_sp hstar (H.mem_edgeFinset.mp heH₀)
      dsimp only at heq hsum₀
      rw [hsum₀, hH_card] at heq
      rw [heq]
      exact Nat.add_le_add_left (Finset.inf'_le _ he₀) _
    · rw [dcValue_eq_inf_internalEdges hH_tree hstar]
      refine Finset.le_inf' _ _ fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨_, hint⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases isInternalEdge_iff.mp hint with ⟨huv, u₀, v₀, heq_uv, hu₀_deg, hv₀_deg⟩
        have huv_deg : 2 ≤ H.degree u ∧ 2 ≤ H.degree v := by
          rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu₀_deg, hv₀_deg⟩
          · exact ⟨hv₀_deg, hu₀_deg⟩
        have hdeg_le : ∀ w : (augSpine G S : Set V), H.degree w ≤ G.degree w.1 := by
          intro w
          have hsub : (H.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.1 := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact (G.mem_neighborFinset w.1 y.1).mpr ((H.mem_neighborFinset w y).mp hy)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
          exact hle
        have hu_sp : u.1 ∈ spineVertices G := by
          rw [mem_spineVertices_iff, mem_treeLeaves_iff]; have := hdeg_le u; omega
        have hv_sp : v.1 ∈ spineVertices G := by
          rw [mem_spineVertices_iff, mem_treeLeaves_iff]; have := hdeg_le v; omega
        have huS : ⟨u.1, hu_sp⟩ ∈ S := by
          rcases mem_augSpine_iff.mp u.2 with ⟨x, hx, hxu⟩ | ⟨hL, _⟩
          · exact (Subtype.ext hxu : x = ⟨u.1, hu_sp⟩) ▸ hx
          · exact absurd hL (mem_spineVertices_iff.mp hu_sp)
        have hvS : ⟨v.1, hv_sp⟩ ∈ S := by
          rcases mem_augSpine_iff.mp v.2 with ⟨x, hx, hxv⟩ | ⟨hL, _⟩
          · exact (Subtype.ext hxv : x = ⟨v.1, hv_sp⟩) ▸ hx
          · exact absurd hL (mem_spineVertices_iff.mp hv_sp)
        have hxy : TS.Adj ⟨⟨u.1, hu_sp⟩, huS⟩ ⟨⟨v.1, hv_sp⟩, hvS⟩ := spineTree_adj.mpr huv
        have hsum := augSpine_delete_edge_sum hTree hcard hS hxy
        dsimp only at hsum ⊢
        have hu_eq : (⟨u.1, mem_augSpine_iff.mpr (Or.inl ⟨⟨u.1, hu_sp⟩, huS, rfl⟩)⟩ :
            (augSpine G S : Set V)) = u := Subtype.ext rfl
        have hv_eq : (⟨v.1, mem_augSpine_iff.mpr (Or.inl ⟨⟨v.1, hv_sp⟩, hvS, rfl⟩)⟩ :
            (augSpine G S : Set V)) = v := Subtype.ext rfl
        rw [hu_eq, hv_eq] at hsum
        rw [hH_card, hsum]
        exact Nat.add_le_add_left (Finset.inf'_le _ (TS.mem_edgeFinset.mpr hxy)) _

/-- Helper: deleting a spine vertex `x ∈ S` from `G[augSpine G S]` yields `spineLeafDeg G x.1`
isolated leaves (each contributing `1`) plus components isomorphic to
`G[augSpine G (vertexCompFinset G S x D)]`. -/
private theorem augSpine_delete_vertex_sum {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {S : Finset {v : V // v ∈ spineVertices G}}
    (x : (S : Set {v : V // v ∈ spineVertices G})) :
    let H := G.induce (augSpine G S : Set V)
    let xH : (augSpine G S : Set V) := ⟨x.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x.1, x.2, rfl⟩)⟩
    let TS' := ((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)
    have : Fintype (H.induce ({xH}ᶜ : Set _)).ConnectedComponent := fintypeConnectedComponent _
    have : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
    (∑ C : (H.induce ({xH}ᶜ : Set _)).ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)) =
      spineLeafDeg G x.1 +
        ∑ D : TS'.ConnectedComponent,
          vptSum (G.induce (augSpine G (vertexCompFinset G S x D) : Set V)) := by
  classical
  intro H xH TS'
  set H' := H.induce ({xH}ᶜ : Set _)
  let _ : Fintype H'.ConnectedComponent := fintypeConnectedComponent _
  let _ : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
  set Lx : Finset V := (treeLeaves G).filter fun v => G.Adj v x.1.1
  have hLx_card : Lx.card = spineLeafDeg G x.1 := by
    unfold spineLeafDeg
    congr 1
  let compSet := vertexCompFinset G S x
  have hcomp_sub : ∀ D : TS'.ConnectedComponent, compSet D ⊆ S := fun D z hz =>
    (mem_vertexCompFinset_iff.mp hz).1
  have hLx_sub : Lx ⊆ augSpine G S := fun v hv =>
    mem_augSpine_iff.mpr
      (Or.inr ⟨(Finset.mem_filter.mp hv).1, x.1, x.2, (Finset.mem_filter.mp hv).2⟩)
  have hLx_ne : ∀ v ∈ Lx, v ≠ xH.1 := fun v hv heq =>
    (mem_spineVertices_iff.mp x.1.2) (heq ▸ (Finset.mem_filter.mp hv).1)
  have hLx_iso : ∀ z : ({xH}ᶜ : Set (augSpine G S : Set V)), z.1.1 ∈ Lx → ∀ y, ¬ H'.Adj z y := by
    intro z hz y hy
    obtain ⟨w, _, hw_only, _, _⟩ :=
      exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard (Finset.mem_filter.mp hz).1
    have hy_eq : y.1.1 = x.1.1 :=
      (hw_only _ hy).trans (hw_only _ (Finset.mem_filter.mp hz).2).symm
    exact y.2 (Subtype.ext hy_eq)
  have hLx_walk : ∀ {u w} (q : H'.Walk u w), u.1.1 ∈ Lx → w = u := by
    intro u w q hu
    cases q with
    | nil => rfl
    | @cons _ z _ huz _ => exact absurd huz (hLx_iso u hu z)
  have hLx_subsing : ∀ C : H'.ConnectedComponent, (∃ z : C, z.1.1.1 ∈ Lx) → Subsingleton C :=
    fun C ⟨z₀, hz₀⟩ => ⟨fun a b => by
      obtain ⟨q₁⟩ := ConnectedComponent.exact (z₀.2.trans a.2.symm)
      obtain ⟨q₂⟩ := ConnectedComponent.exact (z₀.2.trans b.2.symm)
      exact Subtype.ext ((hLx_walk q₁ hz₀).trans (hLx_walk q₂ hz₀).symm)⟩
  set leafComps : Finset H'.ConnectedComponent :=
    Finset.univ.filter fun C => ∃ z : C, z.1.1.1 ∈ Lx
  set restComps : Finset H'.ConnectedComponent :=
    Finset.univ.filter fun C => ¬ ∃ z : C, z.1.1.1 ∈ Lx
  have hpart : (Finset.univ : Finset H'.ConnectedComponent) = leafComps ∪ restComps := by
    ext C; simp only [leafComps, restComps, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; exact em _
  have hdisj : Disjoint leafComps restComps := by
    rw [Finset.disjoint_left]; intro C h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  dsimp only
  rw [hpart, Finset.sum_union hdisj]
  have hleaf_sum : (∑ C ∈ leafComps,
      (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)) = Lx.card := by
    have h1 : ∀ C ∈ leafComps,
        (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph) = 1 := by
      intro C hC
      let _ : Fintype C := Fintype.ofFinite _
      have hsub := hLx_subsing C (Finset.mem_filter.mp hC).2
      obtain ⟨c₀⟩ := C.connected_toSimpleGraph.nonempty
      have hst : IsStar C.toSimpleGraph := isStar_iff.mpr ⟨c₀, by
        ext a b
        simp only [SimpleGraph.starGraph_adj, Subsingleton.elim a b, ne_eq, not_true_eq_false,
          false_and, iff_false]
        exact C.toSimpleGraph.loopless.irrefl b⟩
      have hc1 : Fintype.card C = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c₀, fun a => Subsingleton.elim a c₀⟩
      change vptSum C.toSimpleGraph = 1
      rw [vptSum_of_isStar hst, hc1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun C hC => ((Finset.mem_filter.mp hC).2).choose.1.1.1) ?_ ?_ ?_
    · intro C hC; exact ((Finset.mem_filter.mp hC).2).choose_spec
    · intro C₁ hC₁ C₂ hC₂ heq
      set z₁ := ((Finset.mem_filter.mp hC₁).2).choose
      set z₂ := ((Finset.mem_filter.mp hC₂).2).choose
      exact z₁.2.symm.trans ((Subtype.ext (Subtype.ext heq) : z₁.1 = z₂.1) ▸ z₂.2)
    · intro v hv
      have hv_ne : (⟨v, hLx_sub hv⟩ : (augSpine G S : Set V)) ≠ xH :=
        fun h => hLx_ne v hv (congrArg Subtype.val h)
      let C := H'.connectedComponentMk ⟨⟨v, hLx_sub hv⟩, hv_ne⟩
      have hC : C ∈ leafComps :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨⟨⟨v, hLx_sub hv⟩, hv_ne⟩, rfl⟩, hv⟩⟩
      refine ⟨C, hC, ?_⟩
      have hsub := hLx_subsing C (Finset.mem_filter.mp hC).2
      exact congrArg (fun z : C => z.1.1.1)
        (Subsingleton.elim ((Finset.mem_filter.mp hC).2).choose ⟨⟨⟨v, hLx_sub hv⟩, hv_ne⟩, rfl⟩)
  rw [hleaf_sum, hLx_card]
  refine congrArg (spineLeafDeg G x.1 + ·) ?_
  have hcomp_conn : ∀ D : TS'.ConnectedComponent, compSet D ∈ connectedSubtrees (spineTree G) := by
    intro D
    obtain ⟨⟨z₀, hz₀⟩⟩ := D.connected_toSimpleGraph.nonempty
    have hz₀_mem : z₀.1.1 ∈ compSet D := mem_vertexCompFinset_iff.mpr ⟨z₀.1.2, z₀.2, hz₀⟩
    refine mem_connectedSubtrees_iff.mpr
      ⟨⟨z₀.1.1, hz₀_mem⟩, { preconnected := fun a b => ?_, nonempty := ⟨⟨z₀.1.1, hz₀_mem⟩⟩ }⟩
    obtain ⟨haS, ha_ne, haD⟩ := mem_vertexCompFinset_iff.mp a.2
    obtain ⟨hbS, hb_ne, hbD⟩ := mem_vertexCompFinset_iff.mp b.2
    obtain ⟨q⟩ := ConnectedComponent.exact (haD.trans hbD.symm)
    have hwalk : ∀ {u w : ({x}ᶜ : Set (S : Set _))} (q : TS'.Walk u w)
        (hu : TS'.connectedComponentMk u = D),
        ((spineTree G).induce (compSet D : Set _)).Reachable
          ⟨u.1.1, mem_vertexCompFinset_iff.mpr ⟨u.1.2, u.2, hu⟩⟩
          ⟨w.1.1, mem_vertexCompFinset_iff.mpr
            ⟨w.1.2, w.2, (ConnectedComponent.sound q.reachable).symm.trans hu⟩⟩ := by
      intro u w q hu
      induction q with
      | nil => exact Reachable.refl _
      | @cons u c w huc q' ih =>
        have hc : TS'.connectedComponentMk c = D :=
          (ConnectedComponent.sound huc.reachable).symm.trans hu
        have hstep : ((spineTree G).induce (compSet D : Set _)).Adj
            ⟨u.1.1, mem_vertexCompFinset_iff.mpr ⟨u.1.2, u.2, hu⟩⟩
            ⟨c.1.1, mem_vertexCompFinset_iff.mpr ⟨c.1.2, c.2, hc⟩⟩ := huc
        exact hstep.reachable.trans (ih hc)
    exact hwalk q haD
  have hmem_rest : ∀ u : ({xH}ᶜ : Set (augSpine G S : Set V)), u.1.1 ∉ Lx →
      ∃! D : TS'.ConnectedComponent, u.1.1 ∈ augSpine G (compSet D) := by
    intro u huLx
    let proj : {t : {v : V // v ∈ spineVertices G} // t ∈ (S : Set _)} → V := fun t => t.1.1
    rcases mem_augSpine_iff.mp u.1.2 with ⟨z, hz, hzu⟩ | ⟨huL, z, hz, huz⟩
    · have hzx : (⟨z, hz⟩ : (S : Set _)) ∈ ({x}ᶜ : Set _) := fun h => by
        exact u.2 (Subtype.ext (hzu.symm.trans (congrArg proj (Set.mem_singleton_iff.mp h))))
      let D := TS'.connectedComponentMk ⟨⟨z, hz⟩, hzx⟩
      have huD : u.1.1 ∈ augSpine G (compSet D) :=
        mem_augSpine_iff.mpr (Or.inl ⟨z, mem_vertexCompFinset_iff.mpr ⟨hz, hzx, rfl⟩, hzu⟩)
      refine ⟨D, huD, fun D' hD' => ?_⟩
      by_contra hne
      have hdisj' : Disjoint (compSet D') (compSet D) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        obtain ⟨_, _, h1'⟩ := mem_vertexCompFinset_iff.mp h1
        obtain ⟨_, _, h2'⟩ := mem_vertexCompFinset_iff.mp h2
        exact hne (h1'.symm.trans h2')
      exact Finset.disjoint_left.mp (augSpine_disjoint hTree hcard hdisj') hD' huD
    · have hzx : (⟨z, hz⟩ : (S : Set _)) ∈ ({x}ᶜ : Set _) := fun h => by
        have : z.1 = x.1.1 := congrArg proj (Set.mem_singleton_iff.mp h)
        exact huLx (Finset.mem_filter.mpr ⟨huL, this ▸ huz⟩)
      let D := TS'.connectedComponentMk ⟨⟨z, hz⟩, hzx⟩
      have huD : u.1.1 ∈ augSpine G (compSet D) :=
        mem_augSpine_iff.mpr (Or.inr ⟨huL, z, mem_vertexCompFinset_iff.mpr ⟨hz, hzx, rfl⟩, huz⟩)
      refine ⟨D, huD, fun D' hD' => ?_⟩
      by_contra hne
      have hdisj' : Disjoint (compSet D') (compSet D) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        obtain ⟨_, _, h1'⟩ := mem_vertexCompFinset_iff.mp h1
        obtain ⟨_, _, h2'⟩ := mem_vertexCompFinset_iff.mp h2
        exact hne (h1'.symm.trans h2')
      exact Finset.disjoint_left.mp (augSpine_disjoint hTree hcard hdisj') hD' huD
  have hcomp_iso : ∀ D : TS'.ConnectedComponent, ∃ C : H'.ConnectedComponent, C ∈ restComps ∧
      (∀ u : ({xH}ᶜ : Set (augSpine G S : Set V)),
        H'.connectedComponentMk u = C ↔ u.1.1 ∈ augSpine G (compSet D)) ∧
      (∀ _ : Fintype C, vptSum C.toSimpleGraph =
        vptSum (G.induce (augSpine G (compSet D) : Set V))) := by
    intro D
    have hD_conn := augSpine_connected (hcomp_conn D)
    have hsub_S : augSpine G (compSet D) ⊆ augSpine G S := augSpine_mono (hcomp_sub D)
    have hnot_x : ∀ v ∈ augSpine G (compSet D), v ≠ xH.1 := fun v hv heq => by
      rcases mem_augSpine_iff.mp hv with ⟨z, hz, hzv⟩ | ⟨hL, _⟩
      · obtain ⟨_, hne, _⟩ := mem_vertexCompFinset_iff.mp hz
        exact hne (Subtype.ext (Subtype.ext (hzv.trans heq)))
      · exact (mem_spineVertices_iff.mp x.1.2) (heq ▸ hL)
    have hdisj_Lx : Disjoint (augSpine G (compSet D)) Lx := by
      rw [Finset.disjoint_left]; intro v hv hvL
      rcases mem_augSpine_iff.mp hv with ⟨z, _, rfl⟩ | ⟨_, z, hz, hzv⟩
      · exact (mem_spineVertices_iff.mp z.2) (Finset.mem_filter.mp hvL).1
      · obtain ⟨w, _, hw_only, _, _⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard (Finset.mem_filter.mp hvL).1
        obtain ⟨_, hne, _⟩ := mem_vertexCompFinset_iff.mp hz
        have : z.1 = x.1.1 := (hw_only _ hzv).trans (hw_only _ (Finset.mem_filter.mp hvL).2).symm
        exact hne (Subtype.ext (Subtype.ext this))
    have hclosed : ∀ u w : ({xH}ᶜ : Set (augSpine G S : Set V)),
        u.1.1 ∈ augSpine G (compSet D) → H'.Adj u w → w.1.1 ∈ augSpine G (compSet D) := by
      intro u w hu hadj
      have hw_notLx : w.1.1 ∉ Lx := fun h => hLx_iso w h u hadj.symm
      obtain ⟨Dw, hDw, _⟩ := hmem_rest w hw_notLx
      suffices h_eq : Dw = D from h_eq ▸ hDw
      rcases mem_augSpine_iff.mp hu with ⟨a, ha, hau⟩ | ⟨huL, a, ha, hua⟩
      · rcases mem_augSpine_iff.mp hDw with ⟨b, hb, hbw⟩ | ⟨hwL, b, hb, hwb⟩
        · obtain ⟨haS, ha_ne, haD⟩ := mem_vertexCompFinset_iff.mp ha
          obtain ⟨hbS, hb_ne, hbD⟩ := mem_vertexCompFinset_iff.mp hb
          have hab : TS'.Adj ⟨⟨a, haS⟩, ha_ne⟩ ⟨⟨b, hbS⟩, hb_ne⟩ :=
            spineTree_adj.mpr (hau ▸ hbw ▸ hadj)
          exact hbD.symm.trans ((ConnectedComponent.sound hab.symm.reachable).trans haD)
        · obtain ⟨t, _, ht_only, _, _⟩ :=
            exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hwL
          have h_ab : a = b :=
            Subtype.ext (hau.trans ((ht_only _ hadj.symm).trans (ht_only _ hwb).symm))
          obtain ⟨_, _, haD⟩ := mem_vertexCompFinset_iff.mp ha
          obtain ⟨_, _, hbD⟩ := mem_vertexCompFinset_iff.mp hb
          exact hbD.symm.trans (by subst h_ab; exact haD)
      · obtain ⟨t, _, ht_only, _, _⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard huL
        have hw_eq : w.1.1 = a.1 := (ht_only _ hadj).trans (ht_only _ hua).symm
        rcases mem_augSpine_iff.mp hDw with ⟨b, hb, hbw⟩ | ⟨hwL, _⟩
        · have h_ab : a = b := Subtype.ext (hw_eq.symm.trans hbw.symm)
          obtain ⟨_, _, haD⟩ := mem_vertexCompFinset_iff.mp ha
          obtain ⟨_, _, hbD⟩ := mem_vertexCompFinset_iff.mp hb
          exact hbD.symm.trans (by subst h_ab; exact haD)
        · exact absurd (hw_eq ▸ hwL) (mem_spineVertices_iff.mp a.2)
    obtain ⟨v₀⟩ := hD_conn.nonempty
    let u₀ : ({xH}ᶜ : Set (augSpine G S : Set V)) :=
      ⟨⟨v₀.1, hsub_S v₀.2⟩, fun h => hnot_x v₀.1 v₀.2 (congrArg Subtype.val h)⟩
    let C := H'.connectedComponentMk u₀
    have hiff : ∀ u : ({xH}ᶜ : Set (augSpine G S : Set V)),
        H'.connectedComponentMk u = C ↔ u.1.1 ∈ augSpine G (compSet D) := by
      intro u
      constructor
      · intro hu
        obtain ⟨q⟩ := ConnectedComponent.exact hu.symm
        suffices ∀ {a b} (q : H'.Walk a b),
            a.1.1 ∈ augSpine G (compSet D) → b.1.1 ∈ augSpine G (compSet D) from this q v₀.2
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons a c b hac q' ih => exact ih (hclosed a c ha hac)
      · intro hu
        obtain ⟨q⟩ := hD_conn ⟨u.1.1, hu⟩ v₀
        let emb : G.induce (augSpine G (compSet D) : Set V) →g H' :=
          { toFun := fun z => ⟨⟨z.1, hsub_S z.2⟩, fun h => hnot_x z.1 z.2 (congrArg Subtype.val h)⟩
            map_rel' := fun h => h }
        exact ConnectedComponent.sound
          ⟨(q.map emb).copy (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl))⟩
    have hC_rest : C ∈ restComps := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨z, hzL⟩
      exact Finset.disjoint_left.mp hdisj_Lx ((hiff z.1).mp z.2) hzL
    let φ : C.toSimpleGraph ≃g G.induce (augSpine G (compSet D) : Set V) :=
      { toFun := fun z => ⟨z.1.1.1, (hiff z.1).mp z.2⟩
        invFun := fun z =>
          ⟨⟨⟨z.1, hsub_S z.2⟩, fun h => hnot_x z.1 z.2 (congrArg Subtype.val h)⟩,
           (hiff _).mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨C, hC_rest, hiff, fun _ => vptSum_iso φ⟩
  choose fC hfC_rest hfC_iff hfC_val using hcomp_iso
  symm
  refine Finset.sum_bij (fun D _ => fC D) (fun D _ => hfC_rest D) ?_ ?_ ?_
  · intro D₁ _ D₂ _ heq
    obtain ⟨v₀⟩ := (augSpine_connected (hcomp_conn D₁)).nonempty
    have hsub_S : v₀.1 ∈ augSpine G S := augSpine_mono (hcomp_sub D₁) v₀.2
    have hne_x : (⟨v₀.1, hsub_S⟩ : (augSpine G S : Set V)) ≠ xH := fun h => by
      have heq_v : v₀.1 = xH.1 := congrArg Subtype.val h
      rcases mem_augSpine_iff.mp v₀.2 with ⟨z, hz, hzv⟩ | ⟨hL, _⟩
      · obtain ⟨_, hne, _⟩ := mem_vertexCompFinset_iff.mp hz
        exact hne (Subtype.ext (Subtype.ext (hzv.trans heq_v)))
      · exact (mem_spineVertices_iff.mp x.1.2) (heq_v ▸ hL)
    let u₀ : ({xH}ᶜ : Set (augSpine G S : Set V)) := ⟨⟨v₀.1, hsub_S⟩, hne_x⟩
    have hu₀_notLx : u₀.1.1 ∉ Lx := fun hvL => by
      rcases mem_augSpine_iff.mp v₀.2 with ⟨z, _, hzv⟩ | ⟨_, z, hz, hzv⟩
      · exact (mem_spineVertices_iff.mp z.2) (hzv ▸ (Finset.mem_filter.mp hvL).1)
      · obtain ⟨w, _, hw_only, _, _⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard (Finset.mem_filter.mp hvL).1
        obtain ⟨_, hne, _⟩ := mem_vertexCompFinset_iff.mp hz
        have hzx : z.1 = x.1.1 :=
          (hw_only _ hzv).trans (hw_only _ (Finset.mem_filter.mp hvL).2).symm
        exact hne (Subtype.ext (Subtype.ext hzx))
    have h1 := (hfC_iff D₁ u₀).mpr v₀.2
    have h2 := (hfC_iff D₂ u₀).mp (h1.trans heq)
    exact (hmem_rest u₀ hu₀_notLx).unique v₀.2 h2
  · intro C hC
    obtain ⟨u⟩ := C.connected_toSimpleGraph.nonempty
    have hu_notLx : u.1.1.1 ∉ Lx := fun h => (Finset.mem_filter.mp hC).2 ⟨u, h⟩
    obtain ⟨D, hD, _⟩ := hmem_rest u.1 hu_notLx
    exact ⟨D, Finset.mem_univ _, ((hfC_iff D u.1).mpr hD).symm.trans u.2⟩
  · intro D _
    exact (hfC_val D (Fintype.ofFinite _)).symm

/-- **General spine-subtree `VPT-sum` DP recurrence** (`thm:boundedspinetree`, `main.tex:588-595`):
for any finite tree `G` on `≥ 3` vertices and any nonempty connected spine subset `S`,
`vptSum (G[augSpine G S])` equals `|augSpine G S|` plus the minimum over all `x ∈ S` of
`spineLeafDeg G x.1` plus the sum of `vptSum (G[augSpine G C])` over all connected components `C`
of `(spineTree G)[S \ {x}]`. -/
theorem vptSum_augSpine_recurrence {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {S : Finset {v : V // v ∈ spineVertices G}}
    (hS : S ∈ connectedSubtrees (spineTree G)) :
    have hne : (Finset.univ : Finset (S : Set {v : V // v ∈ spineVertices G})).Nonempty := by
      obtain ⟨x, hx⟩ := (mem_connectedSubtrees_iff.mp hS).1
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    vptSum (G.induce (augSpine G S : Set V)) =
      (augSpine G S).card + (Finset.univ : Finset (S : Set _)).inf' hne (fun x =>
        let TS' := ((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)
        have : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
        spineLeafDeg G x.1 +
          ∑ D : TS'.ConnectedComponent,
            vptSum (G.induce (augSpine G (vertexCompFinset G S x D) : Set V))) := by
  classical
  have hne : (Finset.univ : Finset (S : Set {v : V // v ∈ spineVertices G})).Nonempty := by
    obtain ⟨x, hx⟩ := (mem_connectedSubtrees_iff.mp hS).1
    exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  dsimp only
  set H := G.induce (augSpine G S : Set V)
  have hH_conn : H.Connected := augSpine_connected hS
  have hH_tree : H.IsTree := isTree_induce_of_connected hTree hH_conn
  have hH_card : Fintype.card (augSpine G S : Set V) = (augSpine G S).card :=
    card_coe_set_finset_sp _
  apply le_antisymm
  · rw [← hH_card, Nat.add_comm, inf'_add_right_sp]
    refine Finset.le_inf' _ _ fun x _ => ?_
    let xH : (augSpine G S : Set V) := ⟨x.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x.1, x.2, rfl⟩)⟩
    rw [vptSum_eq_rec hH_conn]
    refine (Finset.inf'_le _ (Finset.mem_univ xH)).trans_eq ?_
    have hsum := augSpine_delete_vertex_sum hTree hcard x
    dsimp only at hsum ⊢
    rw [hsum, Nat.add_comm]
  · by_cases hH3 : 3 ≤ Fintype.card (augSpine G S : Set V)
    · rw [vptSum_eq_inf_spine hH_tree hH3]
      refine Finset.le_inf' _ _ fun w hw => ?_
      have hw_deg : 2 ≤ H.degree w := by
        have hpos := degree_pos_of_isTree hH_tree (by omega) w
        have hne1 : H.degree w ≠ 1 :=
          fun h => (mem_spineVertices_iff.mp hw) (mem_treeLeaves_iff.mpr h)
        omega
      have hdeg_le : H.degree w ≤ G.degree w.1 := by
        have hsub : (H.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.1 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (G.mem_neighborFinset w.1 y.1).mpr ((H.mem_neighborFinset w y).mp hy)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        exact hle
      have hw_sp : w.1 ∈ spineVertices G := by
        rw [mem_spineVertices_iff, mem_treeLeaves_iff]; omega
      have hwS : ⟨w.1, hw_sp⟩ ∈ S := by
        rcases mem_augSpine_iff.mp w.2 with ⟨x, hx, hxw⟩ | ⟨hL, _⟩
        · exact (Subtype.ext hxw : x = ⟨w.1, hw_sp⟩) ▸ hx
        · exact absurd hL (mem_spineVertices_iff.mp hw_sp)
      let xw : (S : Set {v : V // v ∈ spineVertices G}) := ⟨⟨w.1, hw_sp⟩, hwS⟩
      have hsum := augSpine_delete_vertex_sum hTree hcard xw
      dsimp only at hsum ⊢
      have hw_eq : (⟨w.1, mem_augSpine_iff.mpr (Or.inl ⟨⟨w.1, hw_sp⟩, hwS, rfl⟩)⟩ :
          (augSpine G S : Set V)) = w := Subtype.ext rfl
      rw [hw_eq] at hsum
      rw [hH_card, hsum]
      exact Nat.add_le_add_left (Finset.inf'_le _ (Finset.mem_univ xw)) _
    · have hH_le2 : Fintype.card (augSpine G S : Set V) ≤ 2 := by omega
      have hH_star : IsStar H := by
        by_contra hns
        obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hH_tree).mp hns
        rcases isInternalEdge_iff.mp he with ⟨_, u, _, rfl, hu, _⟩
        have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
          Finset.mem_erase.mpr ⟨((H.mem_neighborFinset u z).mp hz).ne.symm, Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
        have := Fintype.card_pos_iff.mpr ⟨u⟩
        rw [SimpleGraph.degree] at hu; omega
      obtain ⟨x₀, _⟩ := hne
      let xH₀ : (augSpine G S : Set V) :=
        ⟨x₀.1.1, mem_augSpine_iff.mpr (Or.inl ⟨x₀.1, x₀.2, rfl⟩)⟩
      have hsum₀ := augSpine_delete_vertex_sum hTree hcard x₀
      dsimp only at hsum₀
      have hdel_eq : (have : Fintype (H.induce ({xH₀}ᶜ : Set _)).ConnectedComponent :=
            fintypeConnectedComponent _
          ∑ C : (H.induce ({xH₀}ᶜ : Set _)).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)) =
          Fintype.card (augSpine G S : Set V) - 1 := by
        let _ : Fintype (H.induce ({xH₀}ᶜ : Set _)).ConnectedComponent :=
          fintypeConnectedComponent _
        have hsub_all : Subsingleton ({xH₀}ᶜ : Set (augSpine G S : Set V)) := ⟨fun a b => by
          by_contra hne_ab
          have hcard3 : 3 ≤ Fintype.card (augSpine G S : Set V) := by
            have hsub3 : ({xH₀, a.1, b.1} : Finset (augSpine G S : Set V)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have h3 := (Finset.card_le_card hsub3).trans_eq Finset.card_univ
            have h1 : xH₀ ≠ a.1 := fun h => a.2 h.symm
            have h2 : xH₀ ≠ b.1 := fun h => b.2 h.symm
            have h3' : a.1 ≠ b.1 := fun h => hne_ab (Subtype.ext h)
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
              Finset.card_insert_of_notMem (by simp [h3']), Finset.card_singleton] at h3
            exact h3
          omega⟩
        have hcard_c : Fintype.card ({xH₀}ᶜ : Set (augSpine G S : Set V)) =
            Fintype.card (augSpine G S : Set V) - 1 := by
          have hbij : Fintype.card ({xH₀}ᶜ : Set (augSpine G S : Set V)) =
              (Finset.univ.erase xH₀).card :=
            Finset.card_bij (fun z _ => z.1)
              (fun z _ => Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
          rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ xH₀), Finset.card_univ]
        by_cases h0 : Fintype.card ({xH₀}ᶜ : Set (augSpine G S : Set V)) = 0
        · have hemp : IsEmpty (H.induce ({xH₀}ᶜ : Set _)).ConnectedComponent :=
            ⟨fun C => (Fintype.card_eq_zero_iff.mp h0).elim
              C.connected_toSimpleGraph.nonempty.some.1⟩
          rw [Fintype.sum_empty]
          omega
        · obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
          have h1 : Fintype.card ({xH₀}ᶜ : Set (augSpine G S : Set V)) = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨u₀, fun a => Subsingleton.elim a u₀⟩
          let C₀ := (H.induce ({xH₀}ᶜ : Set _)).connectedComponentMk u₀
          have huniv :
              (Finset.univ : Finset (H.induce ({xH₀}ᶜ : Set _)).ConnectedComponent) = {C₀} := by
            ext C; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact C.ind fun a => congrArg _ (Subsingleton.elim a u₀)
          dsimp only
          rw [huniv, Finset.sum_singleton]
          let _ : Fintype C₀ := Fintype.ofFinite _
          have hC₀_sub : Subsingleton C₀ := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
          have hC₀_st : IsStar C₀.toSimpleGraph := isStar_iff.mpr ⟨⟨u₀, rfl⟩, by
            ext a b
            simp only [SimpleGraph.starGraph_adj, Subsingleton.elim a b, ne_eq, not_true_eq_false,
              false_and, iff_false]
            exact C₀.toSimpleGraph.loopless.irrefl b⟩
          have hC₀_card : Fintype.card C₀ = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨u₀, rfl⟩, fun a => Subsingleton.elim a ⟨u₀, rfl⟩⟩
          change vptSum C₀.toSimpleGraph = _
          rw [vptSum_of_isStar hC₀_st, hC₀_card]
          omega
      rw [vptSum_of_isStar hH_star, ← hH_card]
      have hinf_le := Finset.inf'_le (f := fun x : (S : Set _) =>
        let TS' := ((spineTree G).induce (S : Set _)).induce ({x}ᶜ : Set _)
        have : Fintype TS'.ConnectedComponent := fintypeConnectedComponent _
        spineLeafDeg G x.1 +
          ∑ D : TS'.ConnectedComponent,
            vptSum (G.induce (augSpine G (vertexCompFinset G S x D) : Set V)))
        (Finset.mem_univ x₀)
      dsimp only at hinf_le hdel_eq
      rw [← hsum₀, hdel_eq] at hinf_le
      have hpos : 1 ≤ Fintype.card (augSpine G S : Set V) :=
        Fintype.card_pos_iff.mpr hH_conn.nonempty
      omega

end Papers.arxiv_2105_12093
