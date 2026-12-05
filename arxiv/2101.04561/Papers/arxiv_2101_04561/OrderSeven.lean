module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner, "Covering
   hypergraphs are eulerian", arXiv:2101.04561 (v1), https://arxiv.org/abs/2101.04561. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04561.Defs
public import Papers.arxiv_2101_04561.IncidenceGraph
public import Papers.arxiv_2101_04561.QuasiEulerian
public import Papers.arxiv_2101_04561.BlockCutLemmas
public import Papers.arxiv_2101_04561.CycleHelpers
public import Papers.arxiv_2101_04561.DiminishingCycles
public import Papers.arxiv_2101_04561.OrderSevenSetup
public import Papers.arxiv_2101_04561.OrderSevenCase1
public import Papers.arxiv_2101_04561.OrderSevenCase2

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Order-Seven Theorem: Case 3 and Complete Assembly

This module formalizes Case 3 and the full proof of Theorem `thm:order7` from Section 4.3
(``, L343–353, L413–441, `fig:Case3a`, `fig:Case3b`) of Mateja Šajna and Andrew
Wagner, "Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), using only standard Lean
axioms.

## Main declarations

- `order7_case3_contradiction`: derives `False` from the `OrderSevenSetup` configuration when
  `7 ≤ #H.verts` and `v₀, v₁, v₂` are the only `v`-vertices in `v₀`'s connected component, via
  the `6`-cycle `y e₁ a e_x x e₃ y` on a non-cut vertex `y ∈ {v₀, v₁}` (`Case 3a` for `y = v₀`
  and `Case 3b` for `y = v₁`).
- `covering3_isEulerian_of_seven_le_card_verts`: Theorem `thm:order7`, showing that every
  covering `3`-hypergraph on at least `7` vertices is eulerian.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.3 (``, L413–439, `fig:Case3a`, `fig:Case3b`):
    `order7_case3_contradiction`.
  - Section 4.3 (``, ``, L343–353, L440–441):
    `covering3_isEulerian_of_seven_le_card_verts`.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2

section Case3Helpers

variable {V E : Type*}

private lemma mem_inc_of_adj {H : MultiHypergraph V E} {F : EulerFamily H}
    {v : H.verts} {e : H.edges} (h : (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e)) :
    v.1 ∈ H.inc e.1 :=
  (H.leviGraph_adj_inl_inr v e).mp (correspondingGraph_le_leviGraph H F h)

private lemma not_adj_third {H : MultiHypergraph V E} {F : EulerFamily H}
    {e : H.edges} {u v w : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : (correspondingGraph H F).Adj (Sum.inl u) (Sum.inr e))
    (hv : (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e)) :
    ¬(correspondingGraph H F).Adj (Sum.inl w) (Sum.inr e) :=
  (isEulerIncidenceSubgraph_correspondingGraph F).not_adj_third_of_adj_adj e huv huw hvw hu hv

private def vec2 {α : Type*} (x₀ x₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

private def vec3 {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

private lemma fin2_inj {α : Type*} {x₀ x₁ : α} (h01 : x₀ ≠ x₁) :
    Function.Injective (vec2 x₀ x₁) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    first | rfl | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm)

private lemma fin3_inj {α : Type*} {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) : Function.Injective (vec3 x₀ x₁ x₂) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm) |
      exact False.elim (h02 hij) | exact False.elim (h02 hij.symm) |
      exact False.elim (h12 hij) | exact False.elim (h12 hij.symm)

private lemma vec2_hinc1 {H : MultiHypergraph V E} {u₀ u₁ : H.verts} {f₀ f₁ : H.edges}
    (h0 : u₀.1 ∈ H.inc f₀.1) (h1 : u₁.1 ∈ H.inc f₁.1) :
    ∀ i : Fin 2, (vec2 u₀ u₁ i).1 ∈ H.inc (vec2 f₀ f₁ i).1
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, h⟩ => False.elim (by omega)

private lemma vec2_hinc2 {H : MultiHypergraph V E} {u₀ u₁ : H.verts} {f₀ f₁ : H.edges}
    (h0 : u₁.1 ∈ H.inc f₀.1) (h1 : u₀.1 ∈ H.inc f₁.1) :
    ∀ i : Fin 2,
      (vec2 u₀ u₁ ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (vec2 f₀ f₁ i).1 := by
  rintro ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [vec2] <;> assumption

private lemma vec3_hinc1 {H : MultiHypergraph V E} {u₀ u₁ u₂ : H.verts} {f₀ f₁ f₂ : H.edges}
    (h0 : u₀.1 ∈ H.inc f₀.1) (h1 : u₁.1 ∈ H.inc f₁.1) (h2 : u₂.1 ∈ H.inc f₂.1) :
    ∀ i : Fin 3, (vec3 u₀ u₁ u₂ i).1 ∈ H.inc (vec3 f₀ f₁ f₂ i).1
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private lemma vec3_hinc2 {H : MultiHypergraph V E} {u₀ u₁ u₂ : H.verts} {f₀ f₁ f₂ : H.edges}
    (h0 : u₁.1 ∈ H.inc f₀.1) (h1 : u₂.1 ∈ H.inc f₁.1) (h2 : u₀.1 ∈ H.inc f₂.1) :
    ∀ i : Fin 3,
      (vec3 u₀ u₁ u₂ ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈
        H.inc (vec3 f₀ f₁ f₂ i).1 := by
  rintro ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp [vec3] <;> assumption

private lemma mem_inc_eq_triple {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {e : H.edges} {u v w x : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) (hw : w.1 ∈ H.inc e.1)
    (hx : x.1 ∈ H.inc e.1) : x = u ∨ x = v ∨ x = w := by
  rcases mem_inc_eq_of_three_mem hH.isUniform e.2 (Subtype.coe_ne_coe.mpr huv)
      (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw) hu hv hw hx with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma exists_third_vert_mem_inc {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {e : H.edges} {u v : H.verts} (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) (huv : u ≠ v) :
    ∃ w : H.verts, w.1 ∈ H.inc e.1 ∧ w ≠ u ∧ w ≠ v ∧
      ∀ x : H.verts, x.1 ∈ H.inc e.1 ↔ x = u ∨ x = v ∨ x = w := by
  obtain ⟨wVal, hwVal, hwu, hwv, huniv⟩ := exists_third_mem_inc_of_ne hH.isUniform e.2
    hu hv (Subtype.coe_ne_coe.mpr huv)
  refine ⟨⟨wVal, H.inc_subset_verts e.2 hwVal⟩, hwVal, fun h ↦ hwu (congrArg Subtype.val h),
    fun h ↦ hwv (congrArg Subtype.val h), fun x ↦ ?_⟩
  rw [huniv x.1]
  exact ⟨fun h ↦ by
      rcases h with h | h | h
      exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
        Or.inr (Or.inr (Subtype.ext h))],
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma exists_edge_pair_verts {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {u v : H.verts} (huv : u ≠ v) :
    ∃ e : H.edges, u.1 ∈ H.inc e.1 ∧ v.1 ∈ H.inc e.1 := by
  obtain ⟨e, he, hu, hv⟩ := hH.exists_edge_pair u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  exact ⟨⟨e, he⟩, hu, hv⟩

private lemma reachable_or_of_not_reachable {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    {u v : H.verts ⊕ H.edges} (huv : ¬(correspondingGraph H F).Reachable u v)
    (x : H.verts ⊕ H.edges) :
    (correspondingGraph H F).Reachable x u ∨ (correspondingGraph H F).Reachable x v := by
  let G_F := correspondingGraph H F
  let K₁ := G_F.connectedComponentMk u
  let K₂ := G_F.connectedComponentMk v
  let Kx := G_F.connectedComponentMk x
  have hK12 : K₁ ≠ K₂ := fun h ↦ huv (ConnectedComponent.exact h)
  by_cases hx1 : Kx = K₁
  · exact Or.inl (ConnectedComponent.exact hx1)
  · by_cases hx2 : Kx = K₂
    · exact Or.inr (ConnectedComponent.exact hx2)
    · exfalso
      have hcard2 := eulerFamily_ncard_connectedComponent_eq_two hH hnot F
      have hle : 3 ≤ Nat.card (correspondingGraph H F).ConnectedComponent := by
        simpa [Nat.card_fin] using Nat.card_le_card_of_injective (vec3 K₁ K₂ Kx)
          (fin3_inj hK12 (Ne.symm hx1) (Ne.symm hx2))
      omega

private lemma cycle4_distinct_components_contra {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F)
    {C₁ C₂ : (correspondingGraph H F).ConnectedComponent} (hC12 : C₁ ≠ C₂)
    {u₁ u₂ : H.verts} {f₁ f₂ : H.edges}
    (hu1_C1 : Sum.inl u₁ ∈ C₁.supp) (hu2_C2 : Sum.inl u₂ ∈ C₂.supp)
    (hu12 : u₁ ≠ u₂) (hf12 : f₁ ≠ f₂)
    (hu1_f1 : u₁.1 ∈ H.inc f₁.1) (hu2_f1 : u₂.1 ∈ H.inc f₁.1)
    (hu2_f2 : u₂.1 ∈ H.inc f₂.1) (hu1_f2 : u₁.1 ∈ H.inc f₂.1)
    (h1 : (correspondingGraph H F).Adj (Sum.inl u₁) (Sum.inr f₁))
    (hn1 : ¬(correspondingGraph H F).Adj (Sum.inl u₂) (Sum.inr f₁))
    (h2 : (correspondingGraph H F).Adj (Sum.inl u₂) (Sum.inr f₂))
    (hn2 : ¬(correspondingGraph H F).Adj (Sum.inl u₁) (Sum.inr f₂)) :
    False := by
  let G_F := correspondingGraph H F
  let vs := vec2 u₁ u₂
  let es := vec2 f₁ f₂
  have hinc1 := vec2_hinc1 hu1_f1 hu2_f2
  have hinc2 := vec2_hinc2 hu2_f1 hu1_f2
  let C := bipartiteCycle (le_refl 2) vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C := by
    rw [isInterchangingCycle_bipartiteCycle_iff (le_refl 2) vs es (fin2_inj hu12) (fin2_inj hf12)
      hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2]
    exacts [Or.inl ⟨h1, hn1⟩, Or.inl ⟨h2, hn2⟩]
  have hdim : IsDiminishingCycle H G_F C := by
    refine isDiminishingCycle_of_distinct_components
      (isEulerIncidenceSubgraph_correspondingGraph F) hC_int
      fun s₁ s₂ hs1 hs2 hs1G hs2G ⟨x, hx1, y, hy2, hxy⟩ ↦ ?_
    have hclassify : ∀ s ∈ C.edgeSet, s ∈ G_F.edgeSet →
        s = s(Sum.inl u₁, Sum.inr f₁) ∨ s = s(Sum.inl u₂, Sum.inr f₂) := by
      intro s hs hsG
      rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hs
      rcases hs with ⟨⟨i, hi⟩, hEq | hEq⟩ <;>
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        dsimp only [vs, es, vec2] at hEq
      · exact Or.inl hEq
      · exact Or.inr hEq
      · dsimp only [G_F] at hsG; rw [hEq, Sym2.eq_swap, SimpleGraph.mem_edgeSet] at hsG
        exact (hn1 hsG).elim
      · dsimp only [G_F] at hsG; rw [hEq, Sym2.eq_swap, SimpleGraph.mem_edgeSet] at hsG
        exact (hn2 hsG).elim
    have hf1_C1 : Sum.inr f₁ ∈ C₁.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.eq.mpr h1.symm.reachable).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp hu1_C1))
    have hf2_C2 : Sum.inr f₂ ∈ C₂.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.eq.mpr h2.symm.reachable).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp hu2_C2))
    have hmem1 : ∀ z ∈ s(Sum.inl u₁, Sum.inr f₁), z ∈ C₁.supp := fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hmem2 : ∀ z ∈ s(Sum.inl u₂, Sum.inr f₂), z ∈ C₂.supp := fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hcontra : ∀ {x y : H.verts ⊕ H.edges},
        x ∈ C₁.supp → y ∈ C₂.supp → G_F.Reachable x y → False := fun {x y} hx hy hxy ↦ hC12 <| by
      rw [← (ConnectedComponent.mem_supp_iff C₁ x).mp hx,
        ← (ConnectedComponent.mem_supp_iff C₂ y).mp hy]
      exact ConnectedComponent.eq.mpr hxy
    rcases hclassify s₁ hs1 hs1G with rfl | rfl <;>
      rcases hclassify s₂ hs2 hs2G with rfl | rfl
    · rfl
    · exact False.elim (hcontra (hmem1 x hx1) (hmem2 y hy2) hxy)
    · exact False.elim (hcontra (hmem1 y hy2) (hmem2 x hx1) hxy.symm)
    · rfl
  exact not_isDiminishingCycle_of_isMinimumEulerFamily hH hnot F hF hdim

private lemma ncard_symmDiff_eq_of_one_adj_one_not {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges}
    (C : H.leviGraph.Walk u u) (hC : C.IsCycle) {v : H.verts}
    (hv_supp : Sum.inl v ∈ C.support) {e₁ e₂ : H.edges} (he12 : e₁ ≠ e₂)
    (hc1 : (walkGraph C).Adj (Sum.inl v) (Sum.inr e₁))
    (hc2 : (walkGraph C).Adj (Sum.inl v) (Sum.inr e₂))
    (hg1 : G'.Adj (Sum.inl v) (Sum.inr e₁)) (hg2 : ¬G'.Adj (Sum.inl v) (Sum.inr e₂)) :
    ((graphSymmDiff G' (walkGraph C)).neighborSet (Sum.inl v)).ncard =
      (G'.neighborSet (Sum.inl v)).ncard := by
  let A := G'.neighborSet (Sum.inl v)
  let B := (walkGraph C).neighborSet (Sum.inl v)
  have hB2 : B.ncard = 2 := ncard_neighborSet_walkGraph_eq_two_of_mem C hC hv_supp
  have hB_eq : B = {Sum.inr e₁, Sum.inr e₂} :=
    (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption)
      (by rw [hB2, Set.ncard_pair (fun h ↦ he12 (Sum.inr.inj h))]) (Set.toFinite _)).symm
  have hAB : A ∩ B = {Sum.inr e₁} := by
    ext z
    simp only [Set.mem_inter_iff, hB_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzA, h⟩ ↦ h.elim id fun h ↦ (hg2 (h ▸ hzA)).elim,
      fun h ↦ ⟨h ▸ hg1, Or.inl h⟩⟩
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := A) (t := B))
    (Set.toFinite A)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := B) (t := A))
    (Set.toFinite B)
  have hs1 : A \ (A ∩ B) = A \ B := by ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hs2 : B \ (B ∩ A) = B \ A := by ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hs1, hAB, Set.ncard_singleton] at h1
  rw [hs2, Set.inter_comm, hAB, Set.ncard_singleton, hB2] at h2
  rw [neighborSet_graphSymmDiff, Set.symmDiff_def]
  change (A \ B ∪ B \ A).ncard = A.ncard
  rw [Set.ncard_union_eq disjoint_sdiff_sdiff (Set.toFinite A).sdiff (Set.toFinite B).sdiff]
  omega

private lemma false_of_graphSymmDiff_all_reachable {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F F' : EulerFamily H)
    {u : H.verts ⊕ H.edges} {C : H.leviGraph.Walk u u}
    (hGF' : correspondingGraph H F' = graphSymmDiff (correspondingGraph H F) (walkGraph C))
    {v₀ a : H.verts} (hnot_reach : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a))
    (hGF'_a : (correspondingGraph H F').Reachable (Sum.inl v₀) (Sum.inl a))
    (hC_supp : ∀ z ∈ C.support, (correspondingGraph H F').Reachable (Sum.inl v₀) z) : False := by
  let G_F := correspondingGraph H F
  let G_F' := correspondingGraph H F'
  have hGF_to_GF' : ∀ {x y : H.verts ⊕ H.edges},
      G_F'.Reachable (Sum.inl v₀) y → G_F.Reachable x y →
      G_F'.Reachable (Sum.inl v₀) x := by
    intro x y hy ⟨w⟩
    induction w with
    | nil => exact hy
    | @cons p q z hadj rest ih =>
      by_cases hp : p ∈ C.support
      · exact hC_supp p hp
      · have hadj' : G_F'.Adj p q := by
          rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
          exact Or.inl ⟨hadj, fun hc ↦
            hp (Walk.fst_mem_support_of_mem_edges C ((walkGraph_adj C).mp hc))⟩
        exact (ih hy).trans hadj'.symm.reachable
  have hall : ∀ x : H.verts ⊕ H.edges, G_F'.Reachable (Sum.inl v₀) x := fun x ↦
    (reachable_or_of_not_reachable hH hnot F hnot_reach x).elim
      (hGF_to_GF' Reachable.rfl) (hGF_to_GF' hGF'_a)
  have hsub : Subsingleton G_F'.ConnectedComponent := ⟨fun A B ↦ by
    obtain ⟨x, rfl⟩ := A.exists_rep; obtain ⟨y, rfl⟩ := B.exists_rep
    exact ConnectedComponent.eq.mpr ((hall x).symm.trans (hall y))⟩
  have hcard := eulerFamily_ncard_connectedComponent_eq_two hH hnot F'
  have hle1 : Nat.card (correspondingGraph H F').ConnectedComponent ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

private lemma graphSymmDiff_adj_inl_inr_of_notMem_inr {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges} {C : H.leviGraph.Walk u u}
    {e : H.edges} (he : Sum.inr e ∉ C.support) (v : H.verts) :
    (graphSymmDiff G_F (walkGraph C)).Adj (Sum.inl v) (Sum.inr e) ↔
      G_F.Adj (Sum.inl v) (Sum.inr e) := by
  rw [graphSymmDiff_adj]
  have hnot_c : ¬(walkGraph C).Adj (Sum.inl v) (Sum.inr e) := fun h ↦
    he (Walk.snd_mem_support_of_mem_edges C ((walkGraph_adj C).mp h))
  exact ⟨fun h ↦ h.elim And.left fun ⟨hc, _⟩ ↦ (hnot_c hc).elim, fun h ↦ Or.inl ⟨h, hnot_c⟩⟩

private lemma graphSymmDiff_adj_inl_inr_of_notMem_inl {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges} {C : H.leviGraph.Walk u u}
    {v : H.verts} (hv : Sum.inl v ∉ C.support) (e : H.edges) :
    (graphSymmDiff G_F (walkGraph C)).Adj (Sum.inl v) (Sum.inr e) ↔
      G_F.Adj (Sum.inl v) (Sum.inr e) := by
  rw [graphSymmDiff_adj]
  have hnot_c : ¬(walkGraph C).Adj (Sum.inl v) (Sum.inr e) := fun h ↦
    hv (Walk.fst_mem_support_of_mem_edges C ((walkGraph_adj C).mp h))
  exact ⟨fun h ↦ h.elim And.left fun ⟨hc, _⟩ ↦ (hnot_c hc).elim, fun h ↦ Or.inl ⟨h, hnot_c⟩⟩

private lemma graphSymmDiff_adj_iff_not_of_walkGraph {W : Type*} {G₀ G_F : SimpleGraph W}
    {u : W} {C : G₀.Walk u u} {x y : W} (hC : (walkGraph C).Adj x y) :
    (graphSymmDiff G_F (walkGraph C)).Adj x y ↔ ¬G_F.Adj x y := by
  rw [graphSymmDiff_adj]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hn⟩ ↦ (hn hC).elim) And.right, fun hn ↦ Or.inr ⟨hC, hn⟩⟩

private lemma notMem_bipartiteCycle3_inl {H : MultiHypergraph V E} (hk : 2 ≤ 3)
    (vs : Fin 3 → H.verts) (es : Fin 3 → H.edges) (hinc1 hinc2) {w : H.verts}
    (h0 : w ≠ vs 0) (h1 : w ≠ vs 1) (h2 : w ≠ vs 2) :
    Sum.inl w ∉ (bipartiteCycle hk vs es hinc1 hinc2).support := by
  rw [mem_bipartiteCycle_support_inl_iff]
  rintro ⟨⟨i, hi⟩, hEq⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  exacts [h0 hEq.symm, h1 hEq.symm, h2 hEq.symm]

private lemma notMem_bipartiteCycle3_inr {H : MultiHypergraph V E} (hk : 2 ≤ 3)
    (vs : Fin 3 → H.verts) (es : Fin 3 → H.edges) (hinc1 hinc2) {e : H.edges}
    (h0 : e ≠ es 0) (h1 : e ≠ es 1) (h2 : e ≠ es 2) :
    Sum.inr e ∉ (bipartiteCycle hk vs es hinc1 hinc2).support := by
  rw [mem_bipartiteCycle_support_inr_iff]
  rintro ⟨⟨i, hi⟩, hEq⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  exacts [h0 hEq.symm, h1 hEq.symm, h2 hEq.symm]

private lemma walkGraph_bipartiteCycle_adj_fwd {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (vs : Fin k → H.verts) (es : Fin k → H.edges) (hinc1 hinc2) (i : Fin k) :
    (walkGraph (bipartiteCycle hk vs es hinc1 hinc2)).Adj
      (Sum.inl (vs i)) (Sum.inr (es i)) := by
  rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
  exact ⟨i, Or.inl rfl⟩

private lemma walkGraph_bipartiteCycle_adj_bwd {H : MultiHypergraph V E} {k : ℕ} (hk : 2 ≤ k)
    (vs : Fin k → H.verts) (es : Fin k → H.edges) (hinc1 hinc2) (i : Fin k) :
    (walkGraph (bipartiteCycle hk vs es hinc1 hinc2)).Adj
      (Sum.inl (vs ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) (Sum.inr (es i)) := by
  rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
  exact ⟨i, Or.inr Sym2.eq_swap⟩

end Case3Helpers

section Case3Subcases

variable {V E : Type*}

private lemma case3a_contradiction {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {v₀ : H.verts}
    (hmin : ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
      ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard)
    {e₁ e₂ : H.edges} {v₁ a v₂ b : H.verts} (he12 : e₁ ≠ e₂)
    (hv0e1 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₁))
    (hv1e1 : (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₁))
    (ha1 : a.1 ∈ H.inc e₁.1) (hv01 : v₀ ≠ v₁) (hv0a : v₀ ≠ a) (hv1a : v₁ ≠ a)
    (hv0e2 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₂))
    (hv2e2 : (correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₂))
    (hb2 : b.1 ∈ H.inc e₂.1) (hv02 : v₀ ≠ v₂) (hv0b : v₀ ≠ b) (hv2b : v₂ ≠ b)
    (h7 : 7 ≤ #H.verts)
    (hn_v0a : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a))
    (hna1 : ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁))
    (hnb2 : ¬(correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₂))
    {x z : H.verts} {e_x e₃ : H.edges} (hex1 : e_x ≠ e₁) (hex2 : e_x ≠ e₂)
    (ha_ex : a.1 ∈ H.inc e_x.1) (hx_ex : x.1 ∈ H.inc e_x.1)
    (ha_ex_adj : (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e_x))
    (hnx_ex : ¬(correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e_x))
    (hx0 : x ≠ v₀) (hx1 : x ≠ v₁) (hxa : x ≠ a)
    (hnot_v0x : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl x))
    (he31 : e₃ ≠ e₁) (he32 : e₃ ≠ e₂) (he3_ex : e₃ ≠ e_x)
    (hx3 : x.1 ∈ H.inc e₃.1) (hv03 : v₀.1 ∈ H.inc e₃.1) (hz3 : z.1 ∈ H.inc e₃.1)
    (hzx : z ≠ x) (hz0 : z ≠ v₀) : False := by
  classical
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  let C₂ := G_F.connectedComponentMk (Sum.inl a)
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have haC2 : Sum.inl a ∈ C₂.supp := rfl
  have hbC2 : Sum.inl b ∈ C₂.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.eq.mpr (order7setup_reachable_ab hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b)).symm
  have hC12 : C₁ ≠ C₂ := fun h ↦ hn_v0a (ConnectedComponent.exact h)
  have hv0_inc1 := mem_inc_of_adj hv0e1
  have hv0_inc2 := mem_inc_of_adj hv0e2
  have hk3 : (2 : ℕ) ≤ 3 := by decide
  let vs := vec3 v₀ a x
  let es := vec3 e₁ e_x e₃
  have hvs_inj : Function.Injective vs := fin3_inj hv0a hx0.symm hxa.symm
  have hes_inj : Function.Injective es := fin3_inj hex1.symm he31.symm he3_ex.symm
  have hinc1 := vec3_hinc1 hv0_inc1 ha_ex hx3
  have hinc2 := vec3_hinc2 ha1 hx_ex hv03
  let C := bipartiteCycle hk3 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs, es, vec3]
    · exact Or.inl ⟨hv0e1, hna1⟩
    · exact Or.inl ⟨ha_ex_adj, hnx_ex⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hx3 hv03 (fun h ↦ hnot_v0x h.symm)
  have hnv0_e3 : ¬G_F.Adj (Sum.inl v₀) (Sum.inr e₃) := fun hv0_e3 ↦
    not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int
      (ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
        (G' := G_F) hk3 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0_e3)
  have hz_e3_adj : G_F.Adj (Sum.inl z) (Sum.inr e₃) :=
    hG.adj_inr_of_not_adj hH.isUniform e₃ hv03 hz3 hz0.symm hnv0_e3
  have hza : z ≠ a := by
    rintro rfl
    exact cycle4_distinct_components_contra hH hnot F hF hC12 hv0C1 haC2 hv0a he31.symm
      hv0_inc1 ha1 hz3 hv03 hv0e1 hna1 hz_e3_adj hnv0_e3
  have hzb : z ≠ b := by
    rintro rfl
    exact cycle4_distinct_components_contra hH hnot F hF hC12 hv0C1 hbC2 hv0b he32.symm
      hv0_inc2 hb2 hz3 hv03 hv0e2 hnb2 hz_e3_adj hnv0_e3
  obtain ⟨F', hGF', hF'⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hC_int
  let G_F' := correspondingGraph H F'
  have hv0_supp : Sum.inl v₀ ∈ C.support :=
    (mem_bipartiteCycle_support_inl_iff hk3 vs es hinc1 hinc2 v₀).mpr ⟨0, rfl⟩
  have hc_e1 := walkGraph_bipartiteCycle_adj_fwd hk3 vs es hinc1 hinc2 0
  have hc_e3 := walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 2
  have hdeg_eq :
      (G_F'.neighborSet (Sum.inl v₀)).ncard = (G_F.neighborSet (Sum.inl v₀)).ncard := by
    change ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard = _
    rw [hGF']
    exact ncard_symmDiff_eq_of_one_adj_one_not C (isInterchangingCycle_iff.mp hC_int).1
      hv0_supp he31.symm hc_e1 hc_e3 hv0e1 hnv0_e3
  have hmin' : ∀ F'' : EulerFamily H, IsMinimumEulerFamily H F'' →
      (G_F'.neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F'').neighborSet (Sum.inl v₀)).ncard := fun F'' hF'' ↦
    hdeg_eq ▸ hmin F'' hF''
  have hGF'_eq : G_F' = graphSymmDiff G_F (walkGraph C) := hGF'
  have hv0_e3' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₃) := by
    rw [hGF'_eq]; exact (graphSymmDiff_adj_iff_not_of_walkGraph hc_e3).mpr hnv0_e3
  have hz_e3' : G_F'.Adj (Sum.inl z) (Sum.inr e₃) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl
      (notMem_bipartiteCycle3_inl hk3 vs es hinc1 hinc2 hz0 hza hzx)]
    exact hz_e3_adj
  have he2_not_C := notMem_bipartiteCycle3_inr hk3 vs es hinc1 hinc2 he12.symm hex2.symm he32.symm
  have hv0_e2' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₂) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he2_not_C]; exact hv0e2
  have hv2_e2' : G_F'.Adj (Sum.inl v₂) (Sum.inr e₂) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he2_not_C]; exact hv2e2
  have hv1_e1' : G_F'.Adj (Sum.inl v₁) (Sum.inr e₁) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl
      (notMem_bipartiteCycle3_inl hk3 vs es hinc1 hinc2 hv01.symm hv1a hx1.symm)]
    exact hv1e1
  have ha_e1' : G_F'.Adj (Sum.inl a) (Sum.inr e₁) := by
    rw [hGF'_eq]
    exact (graphSymmDiff_adj_iff_not_of_walkGraph
      (walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 0)).mpr hna1
  have ha_nC1 : Sum.inl a ∉ C₁.supp := fun h ↦
    hn_v0a (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h).symm)
  have hx_nC1 : Sum.inl x ∉ C₁.supp := fun h ↦
    hnot_v0x (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp h).symm)
  have hv0_v1' : G_F'.Reachable (Sum.inl v₀) (Sum.inl v₁) := by
    obtain ⟨w⟩ := (hG.reachable_deleteEdges_singleton _ _ _).mpr
      (hv0e1.reachable.trans hv1e1.symm.reachable)
    have hwalk : ∀ {p q : H.verts ⊕ H.edges}
        (pw : (G_F.deleteEdges {s(Sum.inl v₀, Sum.inr e₁)}).Walk p q),
        p ∈ C₁.supp → G_F'.Reachable p q := by
      intro p q pw
      induction pw with
      | nil => intro _; exact Reachable.rfl
      | @cons p r t hadj rest ih =>
        intro hp
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
        have hr : r ∈ C₁.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.eq.mpr hadj.1.symm.reachable).trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hp))
        have hnot_c : ¬(walkGraph C).Adj p r := by
          intro hc
          rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
          rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩ <;>
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            dsimp only [vs, es, vec3] at hEq
          · exact hadj.2 hEq
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            exacts [ha_nC1 hp, ha_nC1 hr]
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            exacts [hx_nC1 hp, hx_nC1 hr]
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hna1 hadj.1.symm, hna1 hadj.1]
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hnx_ex hadj.1.symm, hnx_ex hadj.1]
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hnv0_e3 hadj.1.symm, hnv0_e3 hadj.1]
        have hadj' : G_F'.Adj p r := by
          rw [hGF'_eq, graphSymmDiff_adj]; exact Or.inl ⟨hadj.1, hnot_c⟩
        exact hadj'.reachable.trans (ih hr)
    exact hwalk w hv0C1
  have hv0_a' : G_F'.Reachable (Sum.inl v₀) (Sum.inl a) :=
    hv0_v1'.trans (hv1_e1'.reachable.trans ha_e1'.symm.reachable)
  have hav2 : a ≠ v₂ := fun h ↦
    hn_v0a (hv0e2.reachable.trans (hv2e2.symm.reachable.trans (h ▸ Reachable.rfl)))
  by_cases hd_ex : ∃ d : H.verts, G_F'.Reachable (Sum.inl x) (Sum.inl d) ∧ d ≠ x ∧ d ≠ b
  · obtain ⟨d, hd_reach, hdx, hdb⟩ := hd_ex
    exact order7_case1_contradiction hH hnot F' hF' hmin' he32
      hv0_e3' hz_e3' hx3 hz0.symm hx0.symm hzx
      hv0_e2' hv2_e2' hb2 hv02 hv0b hv2b hv0_a' hv0a.symm hza.symm hav2 hd_reach hdx hdb
  · push Not at hd_ex
    exact order7_case2_contradiction hH hnot F' hF' hmin' he32
      hv0_e3' hz_e3' hx3 hz0.symm hx0.symm hzx
      hv0_e2' hv2_e2' hb2 hv02 hv0b hv2b h7 (fun w hw ↦ or_iff_not_imp_left.mpr (hd_ex w hw))

private lemma case3b_contradiction {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {v₀ : H.verts}
    (hmin : ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
      ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard)
    {e₁ e₂ : H.edges} {v₁ a v₂ b : H.verts} (he12 : e₁ ≠ e₂)
    (hv0e1 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₁))
    (hv1e1 : (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₁))
    (ha1 : a.1 ∈ H.inc e₁.1) (hv01 : v₀ ≠ v₁) (hv0a : v₀ ≠ a) (hv1a : v₁ ≠ a)
    (hv0e2 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₂))
    (hv2e2 : (correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₂))
    (hb2 : b.1 ∈ H.inc e₂.1) (hv02 : v₀ ≠ v₂) (hv0b : v₀ ≠ b) (hv2b : v₂ ≠ b)
    (hn_v0a : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a))
    (hna1 : ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁))
    {x : H.verts} {e_x e₃ : H.edges} (hex1 : e_x ≠ e₁) (hex2 : e_x ≠ e₂)
    (ha_ex : a.1 ∈ H.inc e_x.1) (hx_ex : x.1 ∈ H.inc e_x.1)
    (ha_ex_adj : (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e_x))
    (hb_ex_adj : (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e_x))
    (hnx_ex : ¬(correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e_x))
    (hx0 : x ≠ v₀) (hx1 : x ≠ v₁) (hxa : x ≠ a) (hxb : x ≠ b)
    (hnot_v0x : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl x))
    (hv1_not_ex : v₁.1 ∉ H.inc e_x.1) (he31 : e₃ ≠ e₁) (he32 : e₃ ≠ e₂) (he3_ex : e₃ ≠ e_x)
    (hx3 : x.1 ∈ H.inc e₃.1) (hv13 : v₁.1 ∈ H.inc e₃.1)
    (hv1_nc : ¬(correspondingGraph H F).IsCutVertex (Sum.inl v₁)) : False := by
  classical
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have hv1_inc1 := mem_inc_of_adj hv1e1
  have hv0v1_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₁) :=
    hv0e1.reachable.trans hv1e1.symm.reachable
  have hnot_xv1 : ¬G_F.Reachable (Sum.inl x) (Sum.inl v₁) := fun h ↦
    hnot_v0x (hv0v1_reach.trans h.symm)
  have hk3 : (2 : ℕ) ≤ 3 := by decide
  let vs := vec3 v₁ a x
  let es := vec3 e₁ e_x e₃
  have hvs_inj : Function.Injective vs := fin3_inj hv1a hx1.symm hxa.symm
  have hes_inj : Function.Injective es := fin3_inj hex1.symm he31.symm he3_ex.symm
  have hinc1 := vec3_hinc1 hv1_inc1 ha_ex hx3
  have hinc2 := vec3_hinc2 ha1 hx_ex hv13
  let C := bipartiteCycle hk3 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs, es, vec3]
    · exact Or.inl ⟨hv1e1, hna1⟩
    · exact Or.inl ⟨ha_ex_adj, hnx_ex⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hx3 hv13 hnot_xv1
  obtain ⟨F', hGF', hF'⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hC_int
  let G_F' := correspondingGraph H F'
  have hGF'_eq : G_F' = graphSymmDiff G_F (walkGraph C) := hGF'
  have hv0_not_C := notMem_bipartiteCycle3_inl hk3 vs es hinc1 hinc2 hv01 hv0a hx0.symm
  have hmin' : ∀ F'' : EulerFamily H, IsMinimumEulerFamily H F'' →
      (G_F'.neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F'').neighborSet (Sum.inl v₀)).ncard := fun F'' hF'' ↦ by
    have hdeg := ncard_neighborSet_graphSymmDiff_eq_of_notMem (G' := G_F) C
      (isInterchangingCycle_iff.mp hC_int).1 hv0_not_C
    change ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard ≤ _
    rw [hGF', hdeg]
    exact hmin F'' hF''
  have hv0_e1' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₁) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl hv0_not_C]; exact hv0e1
  have ha_e1' : G_F'.Adj (Sum.inl a) (Sum.inr e₁) := by
    rw [hGF'_eq]
    exact (graphSymmDiff_adj_iff_not_of_walkGraph
      (walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 0)).mpr hna1
  have he2_not_C := notMem_bipartiteCycle3_inr hk3 vs es hinc1 hinc2 he12.symm hex2.symm he32.symm
  by_cases hGF'_v1b : G_F'.Reachable (Sum.inl v₁) (Sum.inl b)
  · have hconn_sdiff : (G_F'.induce (C₁.supp \ {Sum.inl v₁})).Connected := by
      refine connected_induce_sdiff_of_adj_on_sdiff (eulerFamily_comp_nontrivial hH hnot F C₁)
        hv1_nc fun p q hp hq hpq ↦ ?_
      rw [hGF'_eq, graphSymmDiff_adj]
      refine Or.inl ⟨hpq, fun hc ↦ ?_⟩
      rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
      have hnot_a : ∀ z ∈ C₁.supp, z ≠ Sum.inl a := fun z hz hza ↦
        hn_v0a (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp
          (hza ▸ hz)).symm)
      have hnot_x : ∀ z ∈ C₁.supp, z ≠ Sum.inl x := fun z hz hzx ↦
        hnot_v0x (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp
          (hzx ▸ hz)).symm)
      rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩ <;>
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq <;>
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hp.2 h1 | exact hq.2 h2 | exact hnot_a p hp.1 h1 |
          exact hnot_a q hq.1 h2 | exact hnot_x p hp.1 h1 | exact hnot_x q hq.1 h2
    have hGF'_sdiff : ∀ w ∈ C₁.supp \ {Sum.inl v₁}, G_F'.Reachable (Sum.inl v₀) w := fun w hw ↦ by
      obtain ⟨q⟩ := hconn_sdiff.preconnected
        ⟨Sum.inl v₀, hv0C1, fun h ↦ hv01 (Sum.inl.inj h)⟩ ⟨w, hw⟩
      exact ⟨q.map { toFun := Subtype.val, map_rel' := fun h ↦ h }⟩
    have hv1_ex_nbr : ∃ e : H.edges,
        G_F.Adj (Sum.inl v₁) (Sum.inr e) ∧ G_F'.Adj (Sum.inl v₁) (Sum.inr e) := by
      by_cases hv1_e3 : G_F.Adj (Sum.inl v₁) (Sum.inr e₃)
      · obtain ⟨u | e, hw⟩ := eulerFamily_not_isolated hH hnot F' (Sum.inl v₁)
        · exact False.elim (not_correspondingGraph_adj_inl_inl H F' v₁ u hw)
        · have hw' : G_F'.Adj (Sum.inl v₁) (Sum.inr e) := hw
          have he1 : e ≠ e₁ := by
            intro rfl; rw [hGF'_eq] at hw'
            exact (graphSymmDiff_adj_iff_not_of_walkGraph
              (walkGraph_bipartiteCycle_adj_fwd hk3 vs es hinc1 hinc2 0)).mp hw' hv1e1
          have he3 : e ≠ e₃ := by
            intro rfl; rw [hGF'_eq] at hw'
            exact (graphSymmDiff_adj_iff_not_of_walkGraph
              (walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 2)).mp hw' hv1_e3
          have he_not_C := notMem_bipartiteCycle3_inr hk3 vs es hinc1 hinc2 he1
            (fun (h : e = e_x) ↦ hv1_not_ex (h ▸ mem_inc_of_adj hw)) he3
          exact ⟨e, by rwa [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he_not_C] at hw', hw⟩
      · have h2 := eulerFamily_two_le_ncard_neighborSet_inl hH hnot F v₁
        have hex_w : ∃ w ∈ G_F.neighborSet (Sum.inl v₁), w ≠ Sum.inr e₁ := by
          by_contra hnone; push Not at hnone
          have hsub : G_F.neighborSet (Sum.inl v₁) ⊆ {Sum.inr e₁} := fun y hy ↦ hnone y hy
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_singleton] at hle; dsimp only [G_F] at hle; omega
        obtain ⟨u | e, hw, hwne⟩ := hex_w
        · exact False.elim (not_correspondingGraph_adj_inl_inl H F v₁ u hw)
        · have he_not_C := notMem_bipartiteCycle3_inr hk3 vs es hinc1 hinc2
            (fun h ↦ hwne (congrArg Sum.inr h))
            (fun (h : e = e_x) ↦ hv1_not_ex (h ▸ mem_inc_of_adj hw))
            (fun (h : e = e₃) ↦ hv1_e3 (h ▸ hw))
          exact ⟨e, hw,
            by rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he_not_C]; exact hw⟩
    obtain ⟨e_n, hen_GF, hen_GF'⟩ := hv1_ex_nbr
    have hGF'_v0v1 : G_F'.Reachable (Sum.inl v₀) (Sum.inl v₁) := by
      have hen_sdiff : Sum.inr e_n ∈ C₁.supp \ {Sum.inl v₁} :=
        ⟨(ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.eq.mpr (hv0v1_reach.trans hen_GF.reachable)).symm, by simp⟩
      exact (hGF'_sdiff _ hen_sdiff).trans hen_GF'.symm.reachable
    have hGF'_v0b : G_F'.Reachable (Sum.inl v₀) (Sum.inl b) := hGF'_v0v1.trans hGF'_v1b
    have hGF'_v0a : G_F'.Reachable (Sum.inl v₀) (Sum.inl a) :=
      hv0_e1'.reachable.trans ha_e1'.symm.reachable
    have hb_ex' : G_F'.Adj (Sum.inl b) (Sum.inr e_x) := by
      have hb_not_C := notMem_bipartiteCycle3_inl hk3 vs es hinc1 hinc2
        (fun h ↦ hn_v0a (hv0v1_reach.trans (h ▸ order7setup_reachable_ab hH hnot F hF hmin he12
          hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b |>.symm)))
        (order7setup_ne hH hnot F hF hmin he12 hv0e1 hv1e1 ha1 hv01 hv0a hv1a
          hv0e2 hv2e2 hb2 hv02 hv0b hv2b).symm hxb.symm
      rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl hb_not_C]; exact hb_ex_adj
    have hx_ex' : G_F'.Adj (Sum.inl x) (Sum.inr e_x) := by
      rw [hGF'_eq]
      exact (graphSymmDiff_adj_iff_not_of_walkGraph
        (walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 1)).mpr hnx_ex
    have hGF'_v0x : G_F'.Reachable (Sum.inl v₀) (Sum.inl x) :=
      hGF'_v0b.trans (hb_ex'.reachable.trans hx_ex'.symm.reachable)
    have hGF'_e3 : G_F'.Reachable (Sum.inl v₀) (Sum.inr e₃) := by
      rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hx3 hv13 hnot_xv1 with
          ⟨_, hnv1_3⟩ | ⟨_, hnx_3⟩
      · have hv1_e3' : G_F'.Adj (Sum.inl v₁) (Sum.inr e₃) := by
          rw [hGF'_eq]
          exact (graphSymmDiff_adj_iff_not_of_walkGraph
            (walkGraph_bipartiteCycle_adj_bwd hk3 vs es hinc1 hinc2 2)).mpr hnv1_3
        exact hGF'_v0v1.trans hv1_e3'.reachable
      · have hx_e3' : G_F'.Adj (Sum.inl x) (Sum.inr e₃) := by
          rw [hGF'_eq]
          exact (graphSymmDiff_adj_iff_not_of_walkGraph
            (walkGraph_bipartiteCycle_adj_fwd hk3 vs es hinc1 hinc2 2)).mpr hnx_3
        exact hGF'_v0x.trans hx_e3'.reachable
    have hC_supp : ∀ q ∈ C.support, G_F'.Reachable (Sum.inl v₀) q := by
      intro q hq
      rw [bipartiteCycle_support hk3 vs es hinc1 hinc2] at hq
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨⟨i, hi⟩, rfl | rfl⟩ | rfl
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          dsimp only [vs, vec3]
        exacts [hGF'_v0v1, hGF'_v0a, hGF'_v0x]
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          dsimp only [es, vec3]
        exacts [hv0_e1'.reachable, hGF'_v0b.trans hb_ex'.reachable, hGF'_e3]
      · exact hGF'_v0v1
    exact false_of_graphSymmDiff_all_reachable hH hnot F F' hGF' hn_v0a hGF'_v0a hC_supp
  · have hv0_e2' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₂) := by
      rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he2_not_C]; exact hv0e2
    have hv2_e2' : G_F'.Adj (Sum.inl v₂) (Sum.inr e₂) := by
      rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he2_not_C]; exact hv2e2
    exact hGF'_v1b (order7setup_reachable_ab hH hnot F' hF' hmin' he12
      hv0_e1' ha_e1' hv1_inc1 hv0a hv01 hv1a.symm hv0_e2' hv2_e2' hb2 hv02 hv0b hv2b)

end Case3Subcases

section OrderSevenMain

variable {V E : Type*}

/-- **Theorem `thm:order7` (Case 3).** Under the `lem:order7setup` configuration for a
non-eulerian covering `3`-hypergraph of order `7 ≤ #H.verts`, if `v₀, v₁, v₂` are the only
`v`-vertices in the connected component of `v₀` in `correspondingGraph H F`, a contradiction
ensues. -/
theorem order7_case3_contradiction {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {v₀ : H.verts}
    (hmin : ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
      ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard)
    {e₁ e₂ : H.edges} {v₁ a v₂ b : H.verts} (he12 : e₁ ≠ e₂)
    (hv0e1 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₁))
    (hv1e1 : (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₁))
    (ha1 : a.1 ∈ H.inc e₁.1) (hv01 : v₀ ≠ v₁) (hv0a : v₀ ≠ a) (hv1a : v₁ ≠ a)
    (hv0e2 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₂))
    (hv2e2 : (correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₂))
    (hb2 : b.1 ∈ H.inc e₂.1) (hv02 : v₀ ≠ v₂) (hv0b : v₀ ≠ b) (hv2b : v₂ ≠ b)
    (h7 : 7 ≤ #H.verts)
    (hC₁ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl w) →
        w = v₀ ∨ w = v₁ ∨ w = v₂) :
    False := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  have hab : a ≠ b := order7setup_ne hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  obtain ⟨hn_v0a, hn_v0b⟩ := order7setup_not_reachable_v₀ hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hna1 : ¬G_F.Adj (Sum.inl a) (Sum.inr e₁) := not_adj_third hv01 hv0a hv1a hv0e1 hv1e1
  have hnb2 : ¬G_F.Adj (Sum.inl b) (Sum.inr e₂) := not_adj_third hv02 hv0b hv2b hv0e2 hv2e2
  have hv0_inc1 := mem_inc_of_adj hv0e1
  have hv1_inc1 := mem_inc_of_adj hv1e1
  have hv0_inc2 := mem_inc_of_adj hv0e2
  have hv2_inc2 := mem_inc_of_adj hv2e2
  have hv0v1_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₁) :=
    hv0e1.reachable.trans hv1e1.symm.reachable
  have hv0v2_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₂) :=
    hv0e2.reachable.trans hv2e2.symm.reachable
  have hv1b : v₁ ≠ b := fun h ↦ hn_v0b (h ▸ hv0v1_reach)
  have hv2a : v₂ ≠ a := fun h ↦ hn_v0a (h ▸ hv0v2_reach)
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  let C₂ := G_F.connectedComponentMk (Sum.inl a)
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have hv1C1 : Sum.inl v₁ ∈ C₁.supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hv0v1_reach).symm
  have hv2C1 : Sum.inl v₂ ∈ C₁.supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hv0v2_reach).symm
  have haC2 : Sum.inl a ∈ C₂.supp := rfl
  have hbC2 : Sum.inl b ∈ C₂.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
    (ConnectedComponent.eq.mpr (order7setup_reachable_ab hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b)).symm
  have hC12 : C₁ ≠ C₂ := fun h ↦ hn_v0a (ConnectedComponent.exact h)
  obtain ⟨e_x, ha_ex, hb_ex⟩ := exists_edge_pair_verts hH hab
  obtain ⟨x, hx_ex, hxa, hxb, huniv_ex⟩ := exists_third_vert_mem_inc hH ha_ex hb_ex hab
  have hex1 : e_x ≠ e₁ := fun h ↦ by
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 (h ▸ hb_ex) with h' | h' | h'
    exacts [hv0b h'.symm, hv1b h'.symm, hab h'.symm]
  have hex2 : e_x ≠ e₂ := fun h ↦ by
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 (h ▸ ha_ex) with h' | h' | h'
    exacts [hv0a h'.symm, hv2a h'.symm, hab h']
  obtain ⟨ha_ex_adj, hb_ex_adj⟩ := order7setup_adj_of_mem hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b hex1 hex2 ha_ex hb_ex
  have hnx_ex : ¬G_F.Adj (Sum.inl x) (Sum.inr e_x) :=
    not_adj_third hab hxa.symm hxb.symm ha_ex_adj hb_ex_adj
  have hx0 : x ≠ v₀ := fun h ↦ by
    subst h; exact cycle4_distinct_components_contra hH hnot F hF hC12 hv0C1 haC2 hv0a hex1.symm
      hv0_inc1 ha1 ha_ex hx_ex hv0e1 hna1 ha_ex_adj hnx_ex
  have hx1 : x ≠ v₁ := fun h ↦ by
    subst h; exact cycle4_distinct_components_contra hH hnot F hF hC12 hv1C1 haC2 hv1a hex1.symm
      hv1_inc1 ha1 ha_ex hx_ex hv1e1 hna1 ha_ex_adj hnx_ex
  have hx2 : x ≠ v₂ := fun h ↦ by
    subst h; exact cycle4_distinct_components_contra hH hnot F hF hC12 hv2C1 hbC2 hv2b hex2.symm
      hv2_inc2 hb2 hb_ex hx_ex hv2e2 hnb2 hb_ex_adj hnx_ex
  have hnot_v0x : ¬G_F.Reachable (Sum.inl v₀) (Sum.inl x) := fun h ↦ by
    rcases hC₁ x h with rfl | rfl | rfl
    exacts [hx0 rfl, hx1 rfl, hx2 rfl]
  have hex_y : ∃ y : H.verts, (y = v₀ ∨ y = v₁) ∧ ¬G_F.IsCutVertex (Sum.inl y) := by
    by_contra hboth; push Not at hboth
    have hsub : {v : H.verts | Sum.inl v ∈ C₁.supp ∧ ¬G_F.IsCutVertex (Sum.inl v)} ⊆ {v₂} := by
      intro w ⟨hwC1, hw_nc⟩
      have hreach : G_F.Reachable (Sum.inl v₀) (Sum.inl w) :=
        ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hwC1).symm
      rcases hC₁ w hreach with hw0 | hw1 | rfl
      · exact False.elim (hw_nc (hw0 ▸ hboth v₀ (Or.inl rfl)))
      · exact False.elim (hw_nc (hw1 ▸ hboth v₁ (Or.inr rfl)))
      · rfl
    have h2 := two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph hG
      (eulerFamily_comp_nontrivial hH hnot F C₁)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
    dsimp only [G_F] at hle; omega
  obtain ⟨y, hy_mem, hy_nc⟩ := hex_y
  have hyx : y ≠ x := fun h ↦
    hy_mem.elim (fun hy0 ↦ hx0 (h.symm.trans hy0)) fun hy1 ↦ hx1 (h.symm.trans hy1)
  obtain ⟨e₃, hx3, hy3⟩ := exists_edge_pair_verts hH hyx.symm
  obtain ⟨z, hz3, hzx, hzy, _⟩ := exists_third_vert_mem_inc hH hx3 hy3 hyx.symm
  have he31 : e₃ ≠ e₁ := fun h ↦ by
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 (h ▸ hx3) with h' | h' | h'
    exacts [hx0 h', hx1 h', hxa h']
  have he32 : e₃ ≠ e₂ := fun h ↦ by
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 (h ▸ hx3) with h' | h' | h'
    exacts [hx0 h', hx2 h', hxb h']
  have he3_ex : e₃ ≠ e_x := fun h ↦ by
    rcases (huniv_ex y).mp (h ▸ hy3) with hy_a | hy_b | hy_x
    · exact hy_mem.elim (fun hy0 ↦ hv0a (hy0.symm.trans hy_a))
        fun hy1 ↦ hv1a (hy1.symm.trans hy_a)
    · exact hy_mem.elim (fun hy0 ↦ hv0b (hy0.symm.trans hy_b))
        fun hy1 ↦ hv1b (hy1.symm.trans hy_b)
    · exact hyx hy_x
  rcases hy_mem with hy0 | hy1
  · exact case3a_contradiction hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b h7
      hn_v0a hna1 hnb2 hex1 hex2 ha_ex hx_ex ha_ex_adj hnx_ex hx0 hx1 hxa hnot_v0x
      he31 he32 he3_ex hx3 (hy0 ▸ hy3) hz3 hzx (fun h ↦ hzy (h.trans hy0.symm))
  · have hv1_not_ex : v₁.1 ∉ H.inc e_x.1 := fun hv1_ex ↦ by
      rcases (huniv_ex v₁).mp hv1_ex with h' | h' | h'
      exacts [hv1a h', hv1b h', hx1 h'.symm]
    exact case3b_contradiction hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hn_v0a hna1 hex1 hex2 ha_ex hx_ex ha_ex_adj hb_ex_adj hnx_ex hx0 hx1 hxa hxb hnot_v0x
      hv1_not_ex he31 he32 he3_ex hx3 (hy1 ▸ hy3) (hy1 ▸ hy_nc)

/-- **Theorem `thm:order7`.** Every covering `3`-hypergraph on at least `7` vertices is
eulerian. -/
theorem covering3_isEulerian_of_seven_le_card_verts {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (h7 : 7 ≤ #H.verts) : IsEulerian H := by
  classical
  by_contra hnot
  have hE : 2 ≤ #H.edges := hH.two_le_card_edges_of_four_le_verts (by omega)
  obtain ⟨v₀_val, hv₀⟩ := hH.verts_nonempty
  let v₀ : H.verts := ⟨v₀_val, hv₀⟩
  obtain ⟨F, hF, hmin⟩ := exists_min_degree_minimumEulerFamily
    (covering3_isQuasiEulerian hH hE) hH.edges_nonempty v₀
  obtain ⟨e₁, e₂, v₁, a, v₂, b, he12, hv0e1, hv1e1, ha1, hv01, hv0a, hv1a, _,
    hv0e2, hv2e2, hb2, hv02, hv0b, hv2b, _⟩ := exists_order7_setup_tuple hH hnot F v₀
  by_cases hC₂ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl w) → w = a ∨ w = b
  · exact order7_case2_contradiction hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b h7 hC₂
  · push Not at hC₂
    obtain ⟨d, hd_reach, hda, hdb⟩ := hC₂
    by_cases hC₁ : ∀ w : H.verts,
        (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl w) →
          w = v₀ ∨ w = v₁ ∨ w = v₂
    · exact order7_case3_contradiction hH hnot F hF hmin he12
        hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b h7 hC₁
    · push Not at hC₁
      obtain ⟨c, hc_reach, hc0, hc1, hc2⟩ := hC₁
      exact order7_case1_contradiction hH hnot F hF hmin he12
        hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
        hc_reach hc0 hc1 hc2 hd_reach hda hdb

end OrderSevenMain

end Papers.arxiv_2101_04561
