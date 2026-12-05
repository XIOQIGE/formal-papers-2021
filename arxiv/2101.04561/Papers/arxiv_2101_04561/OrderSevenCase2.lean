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
public import Papers.arxiv_2101_04561.CycleHelpers
public import Papers.arxiv_2101_04561.DiminishingCycles
public import Papers.arxiv_2101_04561.OrderSevenSetup

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Order-Seven Case 2: Two-Vertex Opposite Component

This module formalizes Case 2 in the proof of Theorem `thm:order7` (Section 4.3, L384–411) of
Mateja Šajna and Andrew Wagner, "Covering hypergraphs are eulerian" (`arXiv:2101.04561v1`), using
only standard Lean axioms. Under the `lem:order7setup` configuration for a non-eulerian covering
`3`-hypergraph of order `n ≥ 7`, assuming the opposite component `C₂` contains only the two
`v`-vertices `a` and `b` yields a contradiction in both subcases `v₁ ≠ v₂` and `v₁ = v₂`.

## Main declarations

- `order7_case2_contradiction`: derives `False` from the `OrderSevenSetup` configuration when
  `7 ≤ #H.verts` and every `v`-vertex reachable from `a` in `correspondingGraph H F` lies in
  `{a, b}`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.3 (``, Theorem `thm:order7` Case 2, L384–411):
    `order7_case2_contradiction`.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2

section Case2Helpers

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
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rfl
  · exact False.elim (h01 hij)
  · exact False.elim (h01 hij.symm)
  · rfl

private lemma fin3_inj {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Function.Injective (vec3 x₀ x₁ x₂) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rfl
  · exact False.elim (h01 hij)
  · exact False.elim (h02 hij)
  · exact False.elim (h01 hij.symm)
  · rfl
  · exact False.elim (h12 hij)
  · exact False.elim (h02 hij.symm)
  · exact False.elim (h12 hij.symm)
  · rfl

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
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp [vec2]
  · exact h0
  · exact h1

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
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp [vec3]
  · exact h0
  · exact h1
  · exact h2

private lemma isInterchangingCycle_bipartiteCycle_vec2 {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} {u₀ u₁ : H.verts} {f₀ f₁ : H.edges}
    (hu : u₀ ≠ u₁) (hf : f₀ ≠ f₁)
    (hinc1 : ∀ i : Fin 2, (vec2 u₀ u₁ i).1 ∈ H.inc (vec2 f₀ f₁ i).1)
    (hinc2 : ∀ i : Fin 2,
      (vec2 u₀ u₁ ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (vec2 f₀ f₁ i).1)
    (h0 : (G_F.Adj (Sum.inl u₀) (Sum.inr f₀) ∧ ¬G_F.Adj (Sum.inl u₁) (Sum.inr f₀)) ∨
      (G_F.Adj (Sum.inl u₁) (Sum.inr f₀) ∧ ¬G_F.Adj (Sum.inl u₀) (Sum.inr f₀)))
    (h1 : (G_F.Adj (Sum.inl u₁) (Sum.inr f₁) ∧ ¬G_F.Adj (Sum.inl u₀) (Sum.inr f₁)) ∨
      (G_F.Adj (Sum.inl u₀) (Sum.inr f₁) ∧ ¬G_F.Adj (Sum.inl u₁) (Sum.inr f₁))) :
    IsInterchangingCycle H G_F
      (bipartiteCycle (le_refl 2) (vec2 u₀ u₁) (vec2 f₀ f₁) hinc1 hinc2) := by
  rw [isInterchangingCycle_bipartiteCycle_iff (le_refl 2) (vec2 u₀ u₁) (vec2 f₀ f₁)
    (fin2_inj hu) (fin2_inj hf) hinc1 hinc2]
  rintro ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vec2]
  · exact h0
  · exact h1

private lemma isInterchangingCycle_bipartiteCycle_vec3 {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} {u₀ u₁ u₂ : H.verts} {f₀ f₁ f₂ : H.edges}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hf01 : f₀ ≠ f₁) (hf02 : f₀ ≠ f₂) (hf12 : f₁ ≠ f₂)
    (hinc1 : ∀ i : Fin 3, (vec3 u₀ u₁ u₂ i).1 ∈ H.inc (vec3 f₀ f₁ f₂ i).1)
    (hinc2 : ∀ i : Fin 3,
      (vec3 u₀ u₁ u₂ ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈
        H.inc (vec3 f₀ f₁ f₂ i).1)
    (h0 : (G_F.Adj (Sum.inl u₀) (Sum.inr f₀) ∧ ¬G_F.Adj (Sum.inl u₁) (Sum.inr f₀)) ∨
      (G_F.Adj (Sum.inl u₁) (Sum.inr f₀) ∧ ¬G_F.Adj (Sum.inl u₀) (Sum.inr f₀)))
    (h1 : (G_F.Adj (Sum.inl u₁) (Sum.inr f₁) ∧ ¬G_F.Adj (Sum.inl u₂) (Sum.inr f₁)) ∨
      (G_F.Adj (Sum.inl u₂) (Sum.inr f₁) ∧ ¬G_F.Adj (Sum.inl u₁) (Sum.inr f₁)))
    (h2 : (G_F.Adj (Sum.inl u₂) (Sum.inr f₂) ∧ ¬G_F.Adj (Sum.inl u₀) (Sum.inr f₂)) ∨
      (G_F.Adj (Sum.inl u₀) (Sum.inr f₂) ∧ ¬G_F.Adj (Sum.inl u₂) (Sum.inr f₂))) :
    IsInterchangingCycle H G_F
      (bipartiteCycle (by decide : (2 : ℕ) ≤ 3) (vec3 u₀ u₁ u₂) (vec3 f₀ f₁ f₂)
        hinc1 hinc2) := by
  rw [isInterchangingCycle_bipartiteCycle_iff (by decide : (2 : ℕ) ≤ 3)
    (vec3 u₀ u₁ u₂) (vec3 f₀ f₁ f₂) (fin3_inj h01 h02 h12) (fin3_inj hf01 hf02 hf12)
    hinc1 hinc2]
  rintro ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp only [vec3]
  · exact h0
  · exact h1
  · exact h2

private lemma mem_inc_eq_triple {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {e : H.edges} {u v w x : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) (hw : w.1 ∈ H.inc e.1) (hx : x.1 ∈ H.inc e.1) :
    x = u ∨ x = v ∨ x = w := by
  have hm := mem_inc_eq_of_three_mem hH.isUniform e.2
    (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw)
    hu hv hw hx
  rcases hm with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma exists_third_vert_mem_inc {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {e : H.edges} {u v : H.verts} (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1)
    (huv : u ≠ v) :
    ∃ w : H.verts, w.1 ∈ H.inc e.1 ∧ w ≠ u ∧ w ≠ v ∧
      ∀ x : H.verts, x.1 ∈ H.inc e.1 ↔ x = u ∨ x = v ∨ x = w := by
  obtain ⟨wVal, hwVal, hwu, hwv, huniv⟩ := exists_third_mem_inc_of_ne hH.isUniform e.2
    hu hv (Subtype.coe_ne_coe.mpr huv)
  let w : H.verts := ⟨wVal, H.inc_subset_verts e.2 hwVal⟩
  refine ⟨w, hwVal, fun h ↦ hwu (congrArg Subtype.val h), fun h ↦ hwv (congrArg Subtype.val h),
    fun x ↦ ?_⟩
  rw [huniv x.1]
  exact ⟨fun h ↦ by
      rcases h with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h)),
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp [w]⟩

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
      let f : Fin 3 → G_F.ConnectedComponent := vec3 K₁ K₂ Kx
      have hf : Function.Injective f := fin3_inj hK12 (Ne.symm hx1) (Ne.symm hx2)
      have hle : 3 ≤ Nat.card (correspondingGraph H F).ConnectedComponent := by
        simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hf
      omega

private lemma reachable_induce_of_le_supp {W : Type*} {G₀ G : SimpleGraph W} (hsub : G₀ ≤ G)
    {K : G.ConnectedComponent} {x y : W} (hx : x ∈ K.supp) (hy : y ∈ K.supp)
    (hr : G₀.Reachable x y) :
    (G₀.induce K.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  obtain ⟨w⟩ := hr
  have hw : ∀ z ∈ w.support, z ∈ K.supp := by
    intro z hz
    have hzx : G₀.Reachable x z := ⟨w.takeUntil z hz⟩
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    exact (ConnectedComponent.eq.mpr (hzx.mono hsub)).symm.trans hx
  exact ⟨w.induce K.supp hw⟩

private lemma nonTrivialCompCount_induce_le_one_of_preconnected {W : Type*} [Finite W]
    (G : SimpleGraph W) (hpre : G.Preconnected) :
    nonTrivialCompCount G ≤ 1 := by
  rw [nonTrivialCompCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨a₁, ha₁⟩ := hC₁.nonempty
  obtain ⟨a₂, ha₂⟩ := hC₂.nonempty
  rw [ConnectedComponent.mem_supp_iff] at ha₁ ha₂
  exact ha₁.symm.trans ((ConnectedComponent.eq.mpr (hpre a₁ a₂)).trans ha₂)

private lemma not_adj_of_sym2_eq {W : Type*} {G : SimpleGraph W} {x y p q : W}
    (hG : G.Adj x y) (hn : ¬G.Adj p q) (heq : s(x, y) = s(p, q)) : False := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn hG
  · exact hn hG.symm

private lemma not_adj_of_mem_edgeSet_sym2_eq {W : Type*} {G : SimpleGraph W} {s : Sym2 W}
    {p q : W} (hs : s ∈ G.edgeSet) (hn : ¬G.Adj p q) (heq : s = s(p, q)) : False := by
  subst heq
  exact hn (G.mem_edgeSet.mp hs)

private lemma false_of_mem_supp_sym2_eq {W : Type*} {G : SimpleGraph W}
    {K₁ K₂ : G.ConnectedComponent} (hne : K₁ ≠ K₂) {x y p q : W}
    (hx : x ∈ K₁.supp) (hy : y ∈ K₁.supp) (hp : p ∈ K₂.supp)
    (heq : s(x, y) = s(p, q)) : False := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
  · rw [← h1] at hp
    exact hne (((ConnectedComponent.mem_supp_iff K₁ x).mp hx).symm.trans
      ((ConnectedComponent.mem_supp_iff K₂ x).mp hp))
  · rw [← h2] at hp
    exact hne (((ConnectedComponent.mem_supp_iff K₁ y).mp hy).symm.trans
      ((ConnectedComponent.mem_supp_iff K₂ y).mp hp))

private lemma nonTrivialCompCount_deleteEdges_induce_le_one_of_pair
    {H : MultiHypergraph V E} {G_F : SimpleGraph (H.verts ⊕ H.edges)}
    (K : G_F.ConnectedComponent) {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u)
    (d₁ d₂ : Sym2 (H.verts ⊕ H.edges))
    (hpair : ∀ x y : H.verts ⊕ H.edges,
      (G_F.deleteEdges ({d₁, d₂} : Set _)).Reachable x y ↔ G_F.Reachable x y)
    (hedge : ∀ x y : H.verts ⊕ H.edges, x ∈ K.supp → y ∈ K.supp → G_F.Adj x y →
      s(x, y) ∈ c.edgeSet → s(x, y) = d₁ ∨ s(x, y) = d₂) :
    nonTrivialCompCount ((G_F.deleteEdges c.edgeSet).induce K.supp) ≤ 1 := by
  have hle : (G_F.deleteEdges ({d₁, d₂} : Set _)).induce K.supp ≤
      (G_F.deleteEdges c.edgeSet).induce K.supp := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hxy ⊢
    refine ⟨hxy.1, fun hc ↦ ?_⟩
    rcases hedge x y hx hy hxy.1 hc with h1 | h2
    · exact hxy.2.1 h1
    · exact hxy.2.2 h2
  have hpre₀ : ((G_F.deleteEdges ({d₁, d₂} : Set _)).induce K.supp).Preconnected := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hr := (hpair x y).mpr (K.reachable_of_mem_supp hx hy)
    exact reachable_induce_of_le_supp (SimpleGraph.deleteEdges_le _) hx hy hr
  exact nonTrivialCompCount_induce_le_one_of_preconnected _ fun a b ↦ (hpre₀ a b).mono hle

private lemma nonTrivialCompCount_deleteEdges_induce_le_one_of_singleton
    {H : MultiHypergraph V E} {G_F : SimpleGraph (H.verts ⊕ H.edges)}
    (hG : IsEulerIncidenceSubgraph H G_F) (K : G_F.ConnectedComponent)
    {u : H.verts ⊕ H.edges} (c : H.leviGraph.Walk u u) (d : Sym2 (H.verts ⊕ H.edges))
    (hedge : ∀ x y : H.verts ⊕ H.edges, x ∈ K.supp → y ∈ K.supp → G_F.Adj x y →
      s(x, y) ∈ c.edgeSet → s(x, y) = d) :
    nonTrivialCompCount ((G_F.deleteEdges c.edgeSet).induce K.supp) ≤ 1 := by
  have hle : (G_F.deleteEdges {d}).induce K.supp ≤
      (G_F.deleteEdges c.edgeSet).induce K.supp := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff] at hxy ⊢
    exact ⟨hxy.1, fun hc ↦ hxy.2 (hedge x y hx hy hxy.1 hc)⟩
  have hpre₀ : ((G_F.deleteEdges {d}).induce K.supp).Preconnected := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hr := (hG.reachable_deleteEdges_singleton d x y).mpr (K.reachable_of_mem_supp hx hy)
    exact reachable_induce_of_le_supp (SimpleGraph.deleteEdges_le _) hx hy hr
  exact nonTrivialCompCount_induce_le_one_of_preconnected _ fun a b ↦ (hpre₀ a b).mono hle

private lemma cycle4_deleteEdges_pair_reachable {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} (hG : IsEulerIncidenceSubgraph H G_F)
    {u₁ u₂ : H.verts} (hu12 : u₁ ≠ u₂) {f₁ f₂ : H.edges} (hf12 : f₁ ≠ f₂)
    (h1 : G_F.Adj (Sum.inl u₁) (Sum.inr f₁)) (h2 : G_F.Adj (Sum.inr f₁) (Sum.inl u₂))
    (h3 : G_F.Adj (Sum.inl u₂) (Sum.inr f₂)) (h4 : G_F.Adj (Sum.inr f₂) (Sum.inl u₁))
    (d₁ d₂ : Sym2 (H.verts ⊕ H.edges))
    (hd1_1 : d₁ ≠ s(Sum.inl u₁, Sum.inr f₁)) (hd1_2 : d₁ ≠ s(Sum.inr f₁, Sum.inl u₂))
    (hd1_3 : d₁ ≠ s(Sum.inl u₂, Sum.inr f₂)) (hd1_4 : d₁ ≠ s(Sum.inr f₂, Sum.inl u₁))
    (hd2 : d₂ = s(Sum.inl u₁, Sum.inr f₁) ∨ d₂ = s(Sum.inr f₁, Sum.inl u₂) ∨
      d₂ = s(Sum.inl u₂, Sum.inr f₂) ∨ d₂ = s(Sum.inr f₂, Sum.inl u₁))
    (x y : H.verts ⊕ H.edges) :
    (G_F.deleteEdges ({d₁, d₂} : Set _)).Reachable x y ↔ G_F.Reachable x y := by
  let G₁ := G_F.deleteEdges {d₁}
  have h1' : G₁.Adj (Sum.inl u₁) (Sum.inr f₁) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h1, fun h ↦ hd1_1 (Set.mem_singleton_iff.mp h).symm⟩
  have h2' : G₁.Adj (Sum.inr f₁) (Sum.inl u₂) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h2, fun h ↦ hd1_2 (Set.mem_singleton_iff.mp h).symm⟩
  have h3' : G₁.Adj (Sum.inl u₂) (Sum.inr f₂) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h3, fun h ↦ hd1_3 (Set.mem_singleton_iff.mp h).symm⟩
  have h4' : G₁.Adj (Sum.inr f₂) (Sum.inl u₁) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h4, fun h ↦ hd1_4 (Set.mem_singleton_iff.mp h).symm⟩
  let q : G₁.Walk (Sum.inl u₁) (Sum.inl u₁) :=
    Walk.cons h1' (Walk.cons h2' (Walk.cons h3' (Walk.cons h4' .nil)))
  have hq_cyc : q.IsCycle := by
    have hne : q ≠ .nil := by simp [q]
    have hnodup_e : q.edges.Nodup := by
      simp only [q, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or,
        true_and, not_false_eq_true]
      refine ⟨⟨hu12, fun h ↦ hu12 h.1, hf12⟩, ⟨hf12, fun h ↦ hf12 h.1⟩, hu12.symm⟩
    have hnodup_s : q.support.tail.Nodup := by
      simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and]
      exact ⟨hf12, hu12.symm⟩
    exact ⟨⟨⟨hnodup_e⟩, hne⟩, hnodup_s⟩
  have hd2_mem : d₂ ∈ q.edges := by
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact hd2
  exact hG.reachable_deleteEdges_pair_of_cycle d₁ d₂ hq_cyc hd2_mem x y

private lemma contradiction_of_cycle_two_comps {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F)
    {C₁ C₂ : (correspondingGraph H F).ConnectedComponent} (hC12 : C₁ ≠ C₂)
    {u : H.verts ⊕ H.edges} {c : H.leviGraph.Walk u u}
    (hc_int : IsInterchangingCycle H (correspondingGraph H F) c)
    (hc1 : ∃ y ∈ c.support, y ∈ C₁.supp) (hc2 : ∃ y ∈ c.support, y ∈ C₂.supp)
    (hdel1 : nonTrivialCompCount (((correspondingGraph H F).deleteEdges c.edgeSet).induce
      C₁.supp) ≤ 1)
    (hdel2 : nonTrivialCompCount (((correspondingGraph H F).deleteEdges c.edgeSet).induce
      C₂.supp) ≤ 1) :
    False := by
  classical
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨y₁, hy₁_c, hy₁_C1⟩ := hc1
  obtain ⟨y₂, hy₂_c, hy₂_C2⟩ := hc2
  have hnot_12 : ¬G_F.Reachable y₁ y₂ := by
    intro hr
    apply hC12
    rw [← (ConnectedComponent.mem_supp_iff C₁ y₁).mp hy₁_C1,
      ← (ConnectedComponent.mem_supp_iff C₂ y₂).mp hy₂_C2]
    exact ConnectedComponent.eq.mpr hr
  have hdel : ∀ K : G_F.ConnectedComponent, (∃ y ∈ c.support, y ∈ K.supp) →
      nonTrivialCompCount ((G_F.deleteEdges c.edgeSet).induce K.supp) ≤ 1 := by
    intro K _
    obtain ⟨w, hw⟩ := K.nonempty_supp
    rcases reachable_or_of_not_reachable hH hnot F hnot_12 w with hw1 | hw2
    · have hK : K = C₁ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₁ y₁).mp hy₁_C1]
        exact ConnectedComponent.eq.mpr hw1
      exact hK ▸ hdel1
    · have hK : K = C₂ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₂ y₂).mp hy₂_C2]
        exact ConnectedComponent.eq.mpr hw2
      exact hK ▸ hdel2
  have h2_card : 2 ≤ Nat.card { K : G_F.ConnectedComponent //
      K.supp.Nontrivial ∧ ∃ y ∈ c.support, y ∈ K.supp } := by
    let p₁ : { K : G_F.ConnectedComponent // K.supp.Nontrivial ∧ ∃ y ∈ c.support, y ∈ K.supp } :=
      ⟨C₁, eulerFamily_comp_nontrivial hH hnot F C₁, y₁, hy₁_c, hy₁_C1⟩
    let p₂ : { K : G_F.ConnectedComponent // K.supp.Nontrivial ∧ ∃ y ∈ c.support, y ∈ K.supp } :=
      ⟨C₂, eulerFamily_comp_nontrivial hH hnot F C₂, y₂, hy₂_c, hy₂_C2⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hC12 (congrArg Subtype.val h)
    have hinj : Function.Injective (fun t : Bool ↦ if t then p₁ else p₂) := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact False.elim (hp12 h.symm)
      · exact False.elim (hp12 h)
      · rfl
    have hcard := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
    exact hcard
  exact not_isDiminishingCycle_of_isMinimumEulerFamily hH hnot F hF
    (nonTrivialCompCount_graphSymmDiff_lt_of_deleteEdges hG hc_int hdel h2_card)

private lemma case2_setup_facts {H : MultiHypergraph V E}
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
    (hb2 : b.1 ∈ H.inc e₂.1) (hv02 : v₀ ≠ v₂) (hv0b : v₀ ≠ b) (hv2b : v₂ ≠ b) :
    a ≠ b ∧
      ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a) ∧
      ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl b) ∧
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl b) ∧
      ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁) ∧
      ¬(correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₂) ∧
      v₀.1 ∈ H.inc e₁.1 ∧ v₁.1 ∈ H.inc e₁.1 ∧
      v₀.1 ∈ H.inc e₂.1 ∧ v₂.1 ∈ H.inc e₂.1 ∧
      (correspondingGraph H F).connectedComponentMk (Sum.inl v₀) ≠
        (correspondingGraph H F).connectedComponentMk (Sum.inl a) ∧
      Sum.inl v₁ ∈ ((correspondingGraph H F).connectedComponentMk (Sum.inl v₀)).supp ∧
      Sum.inl v₂ ∈ ((correspondingGraph H F).connectedComponentMk (Sum.inl v₀)).supp ∧
      Sum.inl b ∈ ((correspondingGraph H F).connectedComponentMk (Sum.inl a)).supp := by
  have hnot_v0a := (order7setup_not_reachable_v₀ hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b).1
  have hreach_ab := order7setup_reachable_ab hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  refine ⟨order7setup_ne hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b,
    hnot_v0a,
    (order7setup_not_reachable_v₀ hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b).2,
    hreach_ab,
    not_adj_third hv01 hv0a hv1a hv0e1 hv1e1,
    not_adj_third hv02 hv0b hv2b hv0e2 hv2e2,
    mem_inc_of_adj hv0e1,
    mem_inc_of_adj hv1e1,
    mem_inc_of_adj hv0e2,
    mem_inc_of_adj hv2e2,
    fun h ↦ hnot_v0a (ConnectedComponent.exact h),
    ?_, ?_, ?_⟩
  · rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (hv0e1.reachable.trans hv1e1.symm.reachable)).symm
  · rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (hv0e2.reachable.trans hv2e2.symm.reachable)).symm
  · rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr hreach_ab).symm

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
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  let vs : Fin 2 → H.verts := vec2 u₁ u₂
  let es : Fin 2 → H.edges := vec2 f₁ f₂
  have hinc1 := vec2_hinc1 hu1_f1 hu2_f2
  have hinc2 := vec2_hinc2 hu2_f1 hu1_f2
  let C := bipartiteCycle (le_refl 2) vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C :=
    isInterchangingCycle_bipartiteCycle_vec2 hu12 hf12 hinc1 hinc2
      (Or.inl ⟨h1, hn1⟩) (Or.inl ⟨h2, hn2⟩)
  have hdim : IsDiminishingCycle H G_F C := by
    refine isDiminishingCycle_of_distinct_components hG hC_int
      fun s₁ s₂ hs1 hs2 hs1G hs2G hr ↦ ?_
    have hclassify : ∀ s ∈ C.edgeSet, s ∈ G_F.edgeSet →
        s = s(Sum.inl u₁, Sum.inr f₁) ∨ s = s(Sum.inl u₂, Sum.inr f₂) := by
      intro s hs hsG
      rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hs
      rcases hs with ⟨⟨i, hi⟩, hEq | hEq⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2] at hEq
        · exact Or.inl hEq
        · exact Or.inr hEq
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          dsimp only [vs, es, vec2] at hEq <;> exfalso
        · exact not_adj_of_mem_edgeSet_sym2_eq hsG hn1 (hEq.trans Sym2.eq_swap)
        · exact not_adj_of_mem_edgeSet_sym2_eq hsG hn2 (hEq.trans Sym2.eq_swap)
    have hf1_C1 : Sum.inr f₁ ∈ C₁.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu1_C1 ⊢
      exact (ConnectedComponent.eq.mpr h1.symm.reachable).trans hu1_C1
    have hf2_C2 : Sum.inr f₂ ∈ C₂.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu2_C2 ⊢
      exact (ConnectedComponent.eq.mpr h2.symm.reachable).trans hu2_C2
    have hmem1 : ∀ z ∈ s(Sum.inl u₁, Sum.inr f₁), z ∈ C₁.supp := fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hmem2 : ∀ z ∈ s(Sum.inl u₂, Sum.inr f₂), z ∈ C₂.supp := fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hcontra_cross : ∀ {x y : H.verts ⊕ H.edges},
        x ∈ C₁.supp → y ∈ C₂.supp → G_F.Reachable x y → False := fun {x y} hx hy hxy ↦ by
      apply hC12
      rw [← (ConnectedComponent.mem_supp_iff C₁ x).mp hx,
        ← (ConnectedComponent.mem_supp_iff C₂ y).mp hy]
      exact ConnectedComponent.eq.mpr hxy
    obtain ⟨x, hx1, y, hy2, hxy⟩ := hr
    rcases hclassify s₁ hs1 hs1G with rfl | rfl <;>
      rcases hclassify s₂ hs2 hs2G with rfl | rfl
    · rfl
    · exact False.elim (hcontra_cross (hmem1 x hx1) (hmem2 y hy2) hxy)
    · exact False.elim (hcontra_cross (hmem1 y hy2) (hmem2 x hx1) hxy.symm)
    · rfl
  exact not_isDiminishingCycle_of_isMinimumEulerFamily hH hnot F hF hdim

end Case2Helpers

section Case2Subcase1

variable {V E : Type*}

private lemma case2_exists_edge_v1_v2_of_ne {H : MultiHypergraph V E}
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
    (hC₂ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl w) → w = a ∨ w = b)
    (hv12 : v₁ ≠ v₂) :
    ∃ e : H.edges, e ≠ e₁ ∧ e ≠ e₂ ∧
      v₁.1 ∈ H.inc e.1 ∧ v₂.1 ∈ H.inc e.1 ∧ a.1 ∈ H.inc e.1 ∧
      (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e) ∧
      (correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e) ∧
      ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e) := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨hab, hnot_v0a, hnot_v0b, hreach_ab, hna1, hnb2,
      hv0_inc1, hv1_inc1, hv0_inc2, hv2_inc2, hC12, hv1C1, hv2C1, hbC2⟩ :=
    case2_setup_facts hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  let C₂ := G_F.connectedComponentMk (Sum.inl a)
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have haC2 : Sum.inl a ∈ C₂.supp := rfl
  have hnot_v2a : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl a) := fun h ↦
    hnot_v0a (hv0e2.reachable.trans (hv2e2.symm.reachable.trans h))
  have hnot_v2b : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl b) := fun h ↦
    hnot_v0b (hv0e2.reachable.trans (hv2e2.symm.reachable.trans h))
  have hv2a : v₂ ≠ a := fun h ↦ hnot_v2a (h ▸ Reachable.rfl)
  obtain ⟨e, hv2_e, ha_e⟩ := exists_edge_pair_verts hH hv2a
  have he_e1 : e ≠ e₁ := fun h ↦ by
    have hv2_1 : v₂.1 ∈ H.inc e₁.1 := h ▸ hv2_e
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hv2_1 with rfl | rfl | rfl
    · exact hv02 rfl
    · exact hv12 rfl
    · exact hv2a rfl
  have he_e2 : e ≠ e₂ := fun h ↦ by
    have ha_2 : a.1 ∈ H.inc e₂.1 := h ▸ ha_e
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 ha_2 with rfl | rfl | rfl
    · exact hv0a rfl
    · exact hv2a.symm rfl
    · exact hab rfl
  obtain ⟨w, hw_e, hwv2, hwa, huniv_e⟩ := exists_third_vert_mem_inc hH hv2_e ha_e hv2a
  have hw_ne_v0 : w ≠ v₀ := by
    intro hw0
    rcases hw0 with rfl
    let vs : Fin 2 → H.verts := vec2 w a
    let es : Fin 2 → H.edges := vec2 e₁ e
    have hinc1 := vec2_hinc1 hv0_inc1 ha_e
    have hinc2 := vec2_hinc2 ha1 hw_e
    let C := bipartiteCycle (le_refl 2) vs es hinc1 hinc2
    have hC_int : IsInterchangingCycle H G_F C :=
      isInterchangingCycle_bipartiteCycle_vec2 hv0a he_e1.symm hinc1 hinc2 (Or.inl ⟨hv0e1, hna1⟩)
        (hG.adj_xor_adj_of_not_reachable hH.isUniform e ha_e hw_e (fun h ↦ hnot_v0a h.symm))
    by_cases hv0_e : G_F.Adj (Sum.inl w) (Sum.inr e)
    · have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
        (G' := correspondingGraph H F) (le_refl 2) vs es (fin2_inj hv0a) (fin2_inj he_e1.symm)
        hinc1 hinc2 hv0e1 hv0_e
      dsimp only [vs, vec2] at hlt
      exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt
    · have ha_adj_e : G_F.Adj (Sum.inl a) (Sum.inr e) :=
        hG.adj_inr_of_not_adj hH.isUniform e hw_e ha_e hv0a hv0_e
      exact cycle4_distinct_components_contra hH hnot F hF hC12 hv0C1 haC2 hv0a he_e1.symm
        hv0_inc1 ha1 ha_e hw_e hv0e1 hna1 ha_adj_e hv0_e
  have hw_ne_b : w ≠ b := by
    intro hwb
    rcases hwb with rfl
    obtain ⟨ha_adj_e, hb_adj_e⟩ := order7setup_adj_of_mem hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b he_e1 he_e2 ha_e hw_e
    have hnv2_e : ¬G_F.Adj (Sum.inl v₂) (Sum.inr e) :=
      not_adj_third hab hv2a.symm hv2b.symm ha_adj_e hb_adj_e
    exact cycle4_distinct_components_contra hH hnot F hF hC12 hv2C1 hbC2 hv2b he_e2.symm
      hv2_inc2 hb2 hw_e hv2_e hv2e2 hnb2 hb_adj_e hnv2_e
  have hw_eq_v1 : w = v₁ := by
    by_contra hw1
    have hwa_reach : ¬G_F.Reachable (Sum.inl w) (Sum.inl a) := fun h ↦ by
      rcases hC₂ w h.symm with rfl | rfl
      · exact hwa rfl
      · exact hw_ne_b rfl
    have hwb_reach : ¬G_F.Reachable (Sum.inl w) (Sum.inl b) := fun h ↦
      hwa_reach (h.trans hreach_ab.symm)
    obtain ⟨_, _, _, _, _, _, _, _, _, hall⟩ := order7setup_edge_abx hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hw_ne_v0 hw1 hwv2 hwa_reach hwb_reach
    have hb_inc_e : b.1 ∈ H.inc e.1 := (hall e (Or.inl ⟨ha_e, hw_e⟩)).2.1
    rcases (huniv_e b).mp hb_inc_e with h | h | h
    · exact hnot_v2b (h ▸ Reachable.rfl)
    · exact hab h.symm
    · exact hw_ne_b h.symm
  rcases hw_eq_v1 with rfl
  have hna_e : ¬G_F.Adj (Sum.inl a) (Sum.inr e) := by
    intro ha_adj
    have hnv1_e : ¬G_F.Adj (Sum.inl w) (Sum.inr e) := fun hw_adj ↦
      hC12 (((ConnectedComponent.mem_supp_iff C₁ _).mp hv1C1).symm.trans
        ((ConnectedComponent.mem_supp_iff C₂ _).mp
          ((ConnectedComponent.mem_supp_iff C₂ _).mpr
            (ConnectedComponent.eq.mpr (hw_adj.reachable.trans ha_adj.symm.reachable)))))
    have hnv2_e : ¬G_F.Adj (Sum.inl v₂) (Sum.inr e) := fun hv2_adj ↦
      hnot_v2a (hv2_adj.reachable.trans ha_adj.symm.reachable)
    obtain ⟨u₁, u₂, hu12, hu1, hu2, _⟩ := hG.exists_two_adj_inr e
    have hmem1 : u₁ = a := by
      rcases (huniv_e u₁).mp (mem_inc_of_adj hu1) with rfl | rfl | rfl
      · exact False.elim (hnv2_e hu1)
      · rfl
      · exact False.elim (hnv1_e hu1)
    have hmem2 : u₂ = a := by
      rcases (huniv_e u₂).mp (mem_inc_of_adj hu2) with rfl | rfl | rfl
      · exact False.elim (hnv2_e hu2)
      · rfl
      · exact False.elim (hnv1_e hu2)
    exact hu12 (hmem1.trans hmem2.symm)
  have hw_adj_e : G_F.Adj (Sum.inl w) (Sum.inr e) :=
    hG.adj_inr_of_not_adj hH.isUniform e ha_e hw_e hwa.symm hna_e
  have hv2_adj_e : G_F.Adj (Sum.inl v₂) (Sum.inr e) :=
    hG.adj_inr_of_not_adj hH.isUniform e ha_e hv2_e hv2a.symm hna_e
  exact ⟨e, he_e1, he_e2, hw_e, hv2_e, ha_e, hw_adj_e, hv2_adj_e, hna_e⟩

private lemma order7_case2_v1_ne_v2 {H : MultiHypergraph V E}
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
    (hC₂ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl w) → w = a ∨ w = b)
    (hv12 : v₁ ≠ v₂) :
    False := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨hab, hnot_v0a, _, hreach_ab, hna1, _, _, hv1_inc1, _, _,
      hC12, hv1C1, hv2C1, hbC2⟩ :=
    case2_setup_facts hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  let C₂ := G_F.connectedComponentMk (Sum.inl a)
  have haC2 : Sum.inl a ∈ C₂.supp := rfl
  have hC₂_b : ∀ w : H.verts, G_F.Reachable (Sum.inl b) (Sum.inl w) → w = b ∨ w = a := by
    intro w hw
    rcases hC₂ w (hreach_ab.trans hw) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨e, he_e1, he_e2, hv1_e, hv2_e, ha_e, hv1_adj_e, hv2_adj_e, hna_e⟩ :=
    case2_exists_edge_v1_v2_of_ne hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b hC₂ hv12
  obtain ⟨e', he'_e2, he'_e1, hv2_e', hv1_e', hb_e', hv2_adj_e', hv1_adj_e', _⟩ :=
    case2_exists_edge_v1_v2_of_ne hH hnot F hF hmin he12.symm
      hv0e2 hv2e2 hb2 hv02 hv0b hv2b hv0e1 hv1e1 ha1 hv01 hv0a hv1a hC₂_b hv12.symm
  have hv2a : v₂ ≠ a := fun h ↦ hC12 (((ConnectedComponent.mem_supp_iff C₁ _).mp
    hv2C1).symm.trans ((ConnectedComponent.mem_supp_iff C₂ _).mp (h ▸ haC2)))
  have hee' : e ≠ e' := by
    intro hEq
    have hb_e : b.1 ∈ H.inc e.1 := hEq ▸ hb_e'
    rcases mem_inc_eq_triple hH hv12 hv1a hv2a hv1_e hv2_e ha_e hb_e with h | h | h
    · exact hC12 (((ConnectedComponent.mem_supp_iff C₁ _).mp hv1C1).symm.trans
        ((ConnectedComponent.mem_supp_iff C₂ _).mp (h ▸ hbC2)))
    · exact hC12 (((ConnectedComponent.mem_supp_iff C₁ _).mp hv2C1).symm.trans
        ((ConnectedComponent.mem_supp_iff C₂ _).mp (h ▸ hbC2)))
    · exact hab h.symm
  let d₁ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl v₁, Sum.inr e₁)
  let d₂ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl v₁, Sum.inr e)
  have hpair_reach : ∀ x y : H.verts ⊕ H.edges,
      (G_F.deleteEdges ({d₁, d₂} : Set _)).Reachable x y ↔ G_F.Reachable x y := by
    refine cycle4_deleteEdges_pair_reachable hG hv12 hee' hv1_adj_e hv2_adj_e.symm
      hv2_adj_e' hv1_adj_e'.symm d₁ d₂ ?_ ?_ ?_ ?_ (Or.inl rfl)
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact he_e1 (Sum.inr.inj h2.symm)
      · cases h1
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact he_e1 (Sum.inr.inj h2.symm)
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact he'_e1 (Sum.inr.inj h2.symm)
      · cases h1
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact he'_e1 (Sum.inr.inj h2.symm)
  let vs : Fin 2 → H.verts := vec2 v₁ a
  let es : Fin 2 → H.edges := vec2 e₁ e
  have hinc1 := vec2_hinc1 hv1_inc1 ha_e
  have hinc2 := vec2_hinc2 ha1 hv1_e
  let C := bipartiteCycle (le_refl 2) vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C :=
    isInterchangingCycle_bipartiteCycle_vec2 hv1a he_e1.symm hinc1 hinc2
      (Or.inl ⟨hv1e1, hna1⟩) (Or.inr ⟨hv1_adj_e, hna_e⟩)
  have hc1 : ∃ y ∈ C.support, y ∈ C₁.supp :=
    ⟨Sum.inl v₁, (mem_bipartiteCycle_support_inl_iff (le_refl 2) vs es hinc1 hinc2 v₁).mpr
      ⟨0, rfl⟩, hv1C1⟩
  have hc2 : ∃ y ∈ C.support, y ∈ C₂.supp :=
    ⟨Sum.inl a, (mem_bipartiteCycle_support_inl_iff (le_refl 2) vs es hinc1 hinc2 a).mpr
      ⟨1, rfl⟩, haC2⟩
  have hdel1 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₁.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_pair C₁ C d₁ d₂ hpair_reach ?_
    intro x y _ _ hxy hc
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2] at hEq
      · exact Or.inl hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hna_e hEq)
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2] at hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hna1 (hEq.trans Sym2.eq_swap))
      · exact Or.inr (hEq.trans Sym2.eq_swap)
  have hdel2 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₂.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_singleton hG C₂ C d₁ ?_
    intro x y hx hy hxy hc
    exfalso
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2] at hEq
      · exact false_of_mem_supp_sym2_eq hC12.symm hx hy hv1C1 hEq
      · exact not_adj_of_sym2_eq hxy hna_e hEq
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2] at hEq
      · exact not_adj_of_sym2_eq hxy hna1 (hEq.trans Sym2.eq_swap)
      · exact false_of_mem_supp_sym2_eq hC12.symm hx hy hv1C1 (hEq.trans Sym2.eq_swap)
  exact contradiction_of_cycle_two_comps hH hnot F hF hC12 hC_int hc1 hc2 hdel1 hdel2

end Case2Subcase1

section Case2Subcase2

variable {V E : Type*}

private lemma case2_eq_v1_cycle_b_contra {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F)
    {C₁ C₂ : (correspondingGraph H F).ConnectedComponent} (hC12 : C₁ ≠ C₂)
    {v₁ b z : H.verts} {e₂ e e_z : H.edges}
    (hv1_C1 : Sum.inl v₁ ∈ C₁.supp) (hb_C2 : Sum.inl b ∈ C₂.supp)
    (hv1b : v₁ ≠ b) (hv1z : v₁ ≠ z) (hzb : z ≠ b)
    (he2_ez : e₂ ≠ e_z) (he2_e : e₂ ≠ e) (hez_e : e_z ≠ e)
    (hv1_inc2 : v₁.1 ∈ H.inc e₂.1) (hb2 : b.1 ∈ H.inc e₂.1)
    (hb_ez : b.1 ∈ H.inc e_z.1) (hz_ez : z.1 ∈ H.inc e_z.1)
    (hz_e : z.1 ∈ H.inc e.1) (hv1_e : v₁.1 ∈ H.inc e.1)
    (hv1e2 : (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₂))
    (hnb2 : ¬(correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₂))
    (hb_adj_ez : (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e_z))
    (hnz_ez : ¬(correspondingGraph H F).Adj (Sum.inl z) (Sum.inr e_z))
    (hv1_adj_e : (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e))
    (hnz_e : ¬(correspondingGraph H F).Adj (Sum.inl z) (Sum.inr e))
    (hq0_reach : ∀ (d₁ d₂ : Sym2 (H.verts ⊕ H.edges)),
      d₁ = s(Sum.inl v₁, Sum.inr e) → d₂ = s(Sum.inl v₁, Sum.inr e₂) →
      ∀ x y : H.verts ⊕ H.edges,
        ((correspondingGraph H F).deleteEdges ({d₁, d₂} : Set _)).Reachable x y ↔
          (correspondingGraph H F).Reachable x y) :
    False := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  let vs : Fin 3 → H.verts := vec3 v₁ b z
  let es : Fin 3 → H.edges := vec3 e₂ e_z e
  have hinc1 := vec3_hinc1 hv1_inc2 hb_ez hz_e
  have hinc2 := vec3_hinc2 hb2 hz_ez hv1_e
  have hk3 : (2 : ℕ) ≤ 3 := by decide
  let C := bipartiteCycle hk3 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C :=
    isInterchangingCycle_bipartiteCycle_vec3 hv1b hv1z hzb.symm he2_ez he2_e hez_e hinc1 hinc2
      (Or.inl ⟨hv1e2, hnb2⟩) (Or.inl ⟨hb_adj_ez, hnz_ez⟩) (Or.inr ⟨hv1_adj_e, hnz_e⟩)
  have hc1 : ∃ y ∈ C.support, y ∈ C₁.supp :=
    ⟨Sum.inl v₁, (mem_bipartiteCycle_support_inl_iff hk3 vs es hinc1 hinc2 v₁).mpr ⟨0, rfl⟩,
      hv1_C1⟩
  have hc2 : ∃ y ∈ C.support, y ∈ C₂.supp :=
    ⟨Sum.inl b, (mem_bipartiteCycle_support_inl_iff hk3 vs es hinc1 hinc2 b).mpr ⟨1, rfl⟩, hb_C2⟩
  let d₁ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl v₁, Sum.inr e)
  let d₂ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl v₁, Sum.inr e₂)
  let d₃ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl b, Sum.inr e_z)
  have hdel1 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₁.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_pair C₁ C d₁ d₂
      (hq0_reach d₁ d₂ rfl rfl) ?_
    intro x y hx hy hxy hc
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact Or.inr hEq
      · exact False.elim (false_of_mem_supp_sym2_eq hC12 hx hy hb_C2 hEq)
      · exact False.elim (not_adj_of_sym2_eq hxy hnz_e hEq)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hnb2 (hEq.trans Sym2.eq_swap))
      · exact False.elim (not_adj_of_sym2_eq hxy hnz_ez (hEq.trans Sym2.eq_swap))
      · exact Or.inl (hEq.trans Sym2.eq_swap)
  have hdel2 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₂.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_singleton hG C₂ C d₃ ?_
    intro x y hx hy hxy hc
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (false_of_mem_supp_sym2_eq hC12.symm hx hy hv1_C1 hEq)
      · exact hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hnz_e hEq)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hnb2 (hEq.trans Sym2.eq_swap))
      · exact False.elim (not_adj_of_sym2_eq hxy hnz_ez (hEq.trans Sym2.eq_swap))
      · exact False.elim (false_of_mem_supp_sym2_eq hC12.symm hx hy hv1_C1
          (hEq.trans Sym2.eq_swap))
  exact contradiction_of_cycle_two_comps hH hnot F hF hC12 hC_int hc1 hc2 hdel1 hdel2

private lemma case2_eq_v1_cycle_a_contra {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F)
    {C₁ C₂ : (correspondingGraph H F).ConnectedComponent} (hC12 : C₁ ≠ C₂)
    {u x a : H.verts} {e e_x e₁ : H.edges}
    (hu_C1 : Sum.inl u ∈ C₁.supp) (hx_C1 : Sum.inl x ∈ C₁.supp) (ha_C2 : Sum.inl a ∈ C₂.supp)
    (hux : u ≠ x) (hua : u ≠ a) (hxa : x ≠ a)
    (he_ex : e ≠ e_x) (he_e1 : e ≠ e₁) (hex_e1 : e_x ≠ e₁)
    (hu_e : u.1 ∈ H.inc e.1) (hx_e : x.1 ∈ H.inc e.1)
    (hx_ex : x.1 ∈ H.inc e_x.1) (ha_ex : a.1 ∈ H.inc e_x.1)
    (ha_e1 : a.1 ∈ H.inc e₁.1) (hu_e1 : u.1 ∈ H.inc e₁.1)
    (hx_adj_e : (correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e))
    (hnu_e : ¬(correspondingGraph H F).Adj (Sum.inl u) (Sum.inr e))
    (ha_adj_ex : (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e_x))
    (hnx_ex : ¬(correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e_x))
    (hu_adj_e1 : (correspondingGraph H F).Adj (Sum.inl u) (Sum.inr e₁))
    (hna1 : ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁))
    (hq0_reach : ∀ (d₁ d₂ : Sym2 (H.verts ⊕ H.edges)),
      d₁ = s(Sum.inl x, Sum.inr e) → d₂ = s(Sum.inl u, Sum.inr e₁) →
      ∀ p q : H.verts ⊕ H.edges,
        ((correspondingGraph H F).deleteEdges ({d₁, d₂} : Set _)).Reachable p q ↔
          (correspondingGraph H F).Reachable p q) :
    False := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  let vs : Fin 3 → H.verts := vec3 u x a
  let es : Fin 3 → H.edges := vec3 e e_x e₁
  have hinc1 := vec3_hinc1 hu_e hx_ex ha_e1
  have hinc2 := vec3_hinc2 hx_e ha_ex hu_e1
  have hk3 : (2 : ℕ) ≤ 3 := by decide
  let C := bipartiteCycle hk3 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C :=
    isInterchangingCycle_bipartiteCycle_vec3 hux hua hxa he_ex he_e1 hex_e1 hinc1 hinc2
      (Or.inr ⟨hx_adj_e, hnu_e⟩) (Or.inr ⟨ha_adj_ex, hnx_ex⟩) (Or.inr ⟨hu_adj_e1, hna1⟩)
  have hc1 : ∃ y ∈ C.support, y ∈ C₁.supp :=
    ⟨Sum.inl u, (mem_bipartiteCycle_support_inl_iff hk3 vs es hinc1 hinc2 u).mpr ⟨0, rfl⟩, hu_C1⟩
  have hc2 : ∃ y ∈ C.support, y ∈ C₂.supp :=
    ⟨Sum.inl a, (mem_bipartiteCycle_support_inl_iff hk3 vs es hinc1 hinc2 a).mpr ⟨2, rfl⟩, ha_C2⟩
  let d₁ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl x, Sum.inr e)
  let d₂ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl u, Sum.inr e₁)
  let d₃ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl a, Sum.inr e_x)
  have hdel1 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₁.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_pair C₁ C d₁ d₂
      (hq0_reach d₁ d₂ rfl rfl) ?_
    intro p q hp hq hxy hc
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hnu_e hEq)
      · exact False.elim (not_adj_of_sym2_eq hxy hnx_ex hEq)
      · exact False.elim (not_adj_of_sym2_eq hxy hna1 hEq)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact Or.inl (hEq.trans Sym2.eq_swap)
      · exact False.elim (false_of_mem_supp_sym2_eq hC12 hp hq ha_C2 (hEq.trans Sym2.eq_swap))
      · exact Or.inr (hEq.trans Sym2.eq_swap)
  have hdel2 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₂.supp) ≤ 1 := by
    refine nonTrivialCompCount_deleteEdges_induce_le_one_of_singleton hG C₂ C d₃ ?_
    intro p q hp hq hxy hc
    rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
    rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (not_adj_of_sym2_eq hxy hnu_e hEq)
      · exact False.elim (not_adj_of_sym2_eq hxy hnx_ex hEq)
      · exact False.elim (not_adj_of_sym2_eq hxy hna1 hEq)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3] at hEq
      · exact False.elim (false_of_mem_supp_sym2_eq hC12.symm hp hq hx_C1
          (hEq.trans Sym2.eq_swap))
      · exact hEq.trans Sym2.eq_swap
      · exact False.elim (false_of_mem_supp_sym2_eq hC12.symm hp hq hu_C1
          (hEq.trans Sym2.eq_swap))
  exact contradiction_of_cycle_two_comps hH hnot F hF hC12 hC_int hc1 hc2 hdel1 hdel2

private lemma order7_case2_v1_eq_v2 {H : MultiHypergraph V E}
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
    (hC₂ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl w) → w = a ∨ w = b)
    (hv12 : v₁ = v₂) :
    False := by
  classical
  rcases hv12 with rfl
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨hab, hnot_v0a, _, hreach_ab, hna1, hnb2, hv0_inc1, hv1_inc1, _, hv1_inc2,
      hC12, hv1C1, _, hbC2⟩ :=
    case2_setup_facts hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  let C₁ := G_F.connectedComponentMk (Sum.inl v₀)
  let C₂ := G_F.connectedComponentMk (Sum.inl a)
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have haC2 : Sum.inl a ∈ C₂.supp := rfl
  let S_bad : Finset H.verts := {v₀, v₁, a, b}
  let X_fin : Finset H.verts := Finset.univ \ S_bad
  have hS_le : #S_bad ≤ 4 := by
    calc #S_bad ≤ #{v₁, a, b} + 1 := Finset.card_insert_le _ _
      _ ≤ #{a, b} + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ #({b} : Finset H.verts) + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hX_ne : X_fin.Nonempty := by
    rw [← Finset.card_pos]
    have hcard_univ : #(Finset.univ : Finset H.verts) = #H.verts := Fintype.card_coe H.verts
    have hsub_u : (Finset.univ : Finset H.verts) ⊆ X_fin ∪ S_bad := fun z hz ↦ by
      by_cases hzs : z ∈ S_bad
      · exact Finset.mem_union_right _ hzs
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzs⟩)
    have hle_u := (Finset.card_le_card hsub_u).trans (Finset.card_union_le X_fin S_bad)
    rw [hcard_univ] at hle_u
    omega
  obtain ⟨x, hx_mem⟩ := hX_ne
  have hx_not : x ∉ S_bad := (Finset.mem_sdiff.mp hx_mem).2
  simp only [S_bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
  rcases hx_not with ⟨hx0, hx1, hxa_ne, hxb_ne⟩
  change x ≠ v₀ at hx0
  change x ≠ v₁ at hx1
  change x ≠ a at hxa_ne
  change x ≠ b at hxb_ne
  have hxa_reach : ¬G_F.Reachable (Sum.inl x) (Sum.inl a) := fun h ↦ by
    rcases hC₂ x h.symm with rfl | rfl
    · exact hxa_ne rfl
    · exact hxb_ne rfl
  have hxb_reach : ¬G_F.Reachable (Sum.inl x) (Sum.inl b) := fun h ↦
    hxa_reach (h.trans hreach_ab.symm)
  have hxC1 : Sum.inl x ∈ C₁.supp := by
    rcases reachable_or_of_not_reachable hH hnot F hnot_v0a (Sum.inl x) with hx1r | hxa
    · exact (ConnectedComponent.mem_supp_iff C₁ _).mpr (ConnectedComponent.eq.mpr hx1r)
    · exact False.elim (hxa_reach hxa)
  obtain ⟨e_x, hex1, hex2, ha_ex, hb_ex, hx_ex, hnx_ex, hadj_a_ex, hadj_b_ex, hall_ex⟩ :=
    order7setup_edge_abx hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hx0 hx1 hx1 hxa_reach hxb_reach
  obtain ⟨e, hv1_e, hx_e⟩ := exists_edge_pair_verts hH hx1.symm
  have hna_e : a.1 ∉ H.inc e.1 := by
    intro ha_e
    obtain ⟨_, hb_e, _⟩ := hall_ex e (Or.inl ⟨ha_e, hx_e⟩)
    rcases mem_inc_eq_triple hH hab hxa_ne.symm hxb_ne.symm ha_e hb_e hx_e hv1_e with h | h | h
    · exact hv1a h
    · exact hv2b h
    · exact hx1 h.symm
  have hnb_e : b.1 ∉ H.inc e.1 := by
    intro hb_e
    obtain ⟨ha_e, _, _⟩ := hall_ex e (Or.inr ⟨hb_e, hx_e⟩)
    exact hna_e ha_e
  have he_e1 : e ≠ e₁ := fun h ↦ hna_e (h ▸ ha1)
  have he_e2 : e ≠ e₂ := fun h ↦ hnb_e (h ▸ hb2)
  have he_ex : e ≠ e_x := fun h ↦ hna_e (h ▸ ha_ex)
  obtain ⟨w, hw_e, hw1, hwx, _⟩ := exists_third_vert_mem_inc hH hv1_e hx_e hx1.symm
  have hwa : w ≠ a := fun h ↦ hna_e (h ▸ hw_e)
  have hwb : w ≠ b := fun h ↦ hnb_e (h ▸ hw_e)
  have hq0_reach : ∀ (z : H.verts) (d₂ : Sym2 (H.verts ⊕ H.edges)),
      (d₂ = s(Sum.inl v₀, Sum.inr e₁) ∨ d₂ = s(Sum.inr e₁, Sum.inl v₁) ∨
        d₂ = s(Sum.inl v₁, Sum.inr e₂) ∨ d₂ = s(Sum.inr e₂, Sum.inl v₀)) →
      ∀ p q : H.verts ⊕ H.edges,
        (G_F.deleteEdges ({s(Sum.inl z, Sum.inr e), d₂} : Set _)).Reachable p q ↔
          G_F.Reachable p q := by
    intro z d₂ hd2
    refine cycle4_deleteEdges_pair_reachable hG hv01 he12 hv0e1 hv1e1.symm hv2e2 hv0e2.symm
      s(Sum.inl z, Sum.inr e) d₂ ?_ ?_ ?_ ?_ hd2
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact he_e1 (Sum.inr.inj h2)
      · cases h1
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact he_e1 (Sum.inr.inj h2)
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact he_e2 (Sum.inr.inj h2)
      · cases h1
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · exact he_e2 (Sum.inr.inj h2)
  by_cases hw0 : w = v₀
  · have hv0_e : v₀.1 ∈ H.inc e.1 := hw0 ▸ hw_e
    by_cases hxe : G_F.Adj (Sum.inl x) (Sum.inr e)
    · by_cases hv0e : G_F.Adj (Sum.inl v₀) (Sum.inr e)
      · have hnv1e : ¬G_F.Adj (Sum.inl v₁) (Sum.inr e) :=
          not_adj_third hx0 hx1 hv01 hxe hv0e
        exact case2_eq_v1_cycle_a_contra hH hnot F hF hC12 hv1C1 hxC1 haC2
          hx1.symm hv1a hxa_ne he_ex he_e1 hex1 hv1_e hx_e hx_ex ha_ex ha1 hv1_inc1
          hxe hnv1e hadj_a_ex hnx_ex hv1e1 hna1
          (fun d₁ d₂ hd1 hd2 ↦ hd1 ▸ hd2 ▸ hq0_reach x (s(Sum.inl v₁, Sum.inr e₁))
            (Or.inr (Or.inl Sym2.eq_swap)))
      · exact case2_eq_v1_cycle_a_contra hH hnot F hF hC12 hv0C1 hxC1 haC2
          hx0.symm hv0a hxa_ne he_ex he_e1 hex1 hv0_e hx_e hx_ex ha_ex ha1 hv0_inc1
          hxe hv0e hadj_a_ex hnx_ex hv0e1 hna1
          (fun d₁ d₂ hd1 hd2 ↦ hd1 ▸ hd2 ▸ hq0_reach x (s(Sum.inl v₀, Sum.inr e₁))
            (Or.inl rfl))
    · have hv0e : G_F.Adj (Sum.inl v₀) (Sum.inr e) :=
        hG.adj_inr_of_not_adj hH.isUniform e hx_e hv0_e hx0 hxe
      let vs : Fin 3 → H.verts := vec3 v₀ a x
      let es : Fin 3 → H.edges := vec3 e₁ e_x e
      have hinc1 := vec3_hinc1 hv0_inc1 ha_ex hx_e
      have hinc2 := vec3_hinc2 ha1 hx_ex hv0_e
      have hk3 : (2 : ℕ) ≤ 3 := by decide
      let C := bipartiteCycle hk3 vs es hinc1 hinc2
      have hC_int : IsInterchangingCycle H G_F C :=
        isInterchangingCycle_bipartiteCycle_vec3 hv0a hx0.symm hxa_ne.symm
          hex1.symm he_e1.symm he_ex.symm hinc1 hinc2
          (Or.inl ⟨hv0e1, hna1⟩) (Or.inl ⟨hadj_a_ex, hnx_ex⟩) (Or.inr ⟨hv0e, hxe⟩)
      have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
        (G' := correspondingGraph H F) hk3 vs es (fin3_inj hv0a hx0.symm hxa_ne.symm)
        (fin3_inj hex1.symm he_e1.symm he_ex.symm) hinc1 hinc2 hv0e1 hv0e
      dsimp only [vs, vec3] at hlt
      exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt
  · by_cases hv1e : G_F.Adj (Sum.inl v₁) (Sum.inr e)
    · by_cases hxe : G_F.Adj (Sum.inl x) (Sum.inr e)
      · have hnwe : ¬G_F.Adj (Sum.inl w) (Sum.inr e) :=
          not_adj_third hx1.symm hw1.symm hwx.symm hv1e hxe
        have hwa_reach : ¬G_F.Reachable (Sum.inl w) (Sum.inl a) := fun h ↦ by
          rcases hC₂ w h.symm with rfl | rfl
          · exact hwa rfl
          · exact hwb rfl
        have hwb_reach : ¬G_F.Reachable (Sum.inl w) (Sum.inl b) := fun h ↦
          hwa_reach (h.trans hreach_ab.symm)
        obtain ⟨e_w, _, hew2, ha_ew, hb_ew, hw_ew, hnw_ew, _, hadj_b_ew, _⟩ :=
          order7setup_edge_abx hH hnot F hF hmin he12
            hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
            hw0 hw1 hw1 hwa_reach hwb_reach
        have hew_e : e_w ≠ e := fun h ↦ hna_e (h ▸ ha_ew)
        exact case2_eq_v1_cycle_b_contra hH hnot F hF hC12 hv1C1 hbC2
          hv2b hw1.symm hwb hew2.symm he_e2.symm hew_e hv1_inc2 hb2 hb_ew hw_ew hw_e hv1_e
          hv2e2 hnb2 hadj_b_ew hnw_ew hv1e hnwe
          (fun d₁ d₂ hd1 hd2 ↦ hd1 ▸ hd2 ▸ hq0_reach v₁ (s(Sum.inl v₁, Sum.inr e₂))
            (Or.inr (Or.inr (Or.inl rfl))))
      · exact case2_eq_v1_cycle_b_contra hH hnot F hF hC12 hv1C1 hbC2
          hv2b hx1.symm hxb_ne hex2.symm he_e2.symm he_ex.symm hv1_inc2 hb2 hb_ex hx_ex hx_e hv1_e
          hv2e2 hnb2 hadj_b_ex hnx_ex hv1e hxe
          (fun d₁ d₂ hd1 hd2 ↦ hd1 ▸ hd2 ▸ hq0_reach v₁ (s(Sum.inl v₁, Sum.inr e₂))
            (Or.inr (Or.inr (Or.inl rfl))))
    · have hxe : G_F.Adj (Sum.inl x) (Sum.inr e) :=
        hG.adj_inr_of_not_adj hH.isUniform e hv1_e hx_e hx1.symm hv1e
      exact case2_eq_v1_cycle_a_contra hH hnot F hF hC12 hv1C1 hxC1 haC2
        hx1.symm hv1a hxa_ne he_ex he_e1 hex1 hv1_e hx_e hx_ex ha_ex ha1 hv1_inc1
        hxe hv1e hadj_a_ex hnx_ex hv1e1 hna1
        (fun d₁ d₂ hd1 hd2 ↦ hd1 ▸ hd2 ▸ hq0_reach x (s(Sum.inl v₁, Sum.inr e₁))
          (Or.inr (Or.inl Sym2.eq_swap)))

end Case2Subcase2

section Case2Main

variable {V E : Type*}

/-- **Theorem `thm:order7` (Case 2).** Under the `lem:order7setup` configuration for a
non-eulerian covering `3`-hypergraph of order `7 ≤ #H.verts`, if `a` and `b` are the only
`v`-vertices in the connected component of `a` in `correspondingGraph H F`, a contradiction
ensues. -/
theorem order7_case2_contradiction {H : MultiHypergraph V E}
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
    (hC₂ : ∀ w : H.verts,
      (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl w) → w = a ∨ w = b) :
    False := by
  by_cases hv12 : v₁ = v₂
  · exact order7_case2_v1_eq_v2 hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b h7 hC₂ hv12
  · exact order7_case2_v1_ne_v2 hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b hC₂ hv12

end Case2Main

end Papers.arxiv_2101_04561
