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

import Mathlib.Data.Fintype.Card

/-!
# Order-Seven Theorem: Case 1

This module formalizes Case 1 of Theorem `thm:order7` from Section 4.3 (``,
L354–383, `fig:Case1`) of Mateja Šajna and Andrew Wagner, "Covering hypergraphs are eulerian"
(`arXiv:2101.04561v1`), using only standard Lean axioms.

## Main declarations

- `order7_case1_edges`: extracts `v₁ ≠ v₂` and edges `e_c = a b c`, `e₃ = a d v₂`, `e₄ = b d v₁`
  with their exact `G_F`-incidence pattern when `c ∈ C₁ \ {v₀, v₁, v₂}` and `d ∈ C₂ \ {a, b}`.
- `order7_case1_contradiction`: derives `False` in Case 1 by flipping the `8`-cycle
  `b e_c c e₅ d e₃ v₂ e₂ b`, reapplying `order7_case1_edges` in `G_{F'}` to obtain `e₆ = v₁ v₂ c`,
  and constructing a `10`-cycle `v₀ e₁ a e_c b e₄ v₁ e₆ v₂ e₂ v₀` lowering `deg_{G_{F'}}(v₀)`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.3 (``, L354–383, `fig:Case1`): `order7_case1_edges`,
    `order7_case1_contradiction`.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Sym2

section Case1Helpers

private lemma mem_inc_of_correspondingGraph_adj {V E : Type*} {H : MultiHypergraph V E}
    {F : EulerFamily H} {v : H.verts} {e : H.edges}
    (h : (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e)) : v.1 ∈ H.inc e.1 :=
  (H.leviGraph_adj_inl_inr v e).mp (correspondingGraph_le_leviGraph H F h)

private lemma not_adj_of_two_adj {V E : Type*} {H : MultiHypergraph V E} {F : EulerFamily H}
    {e : H.edges} {u v w : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : (correspondingGraph H F).Adj (Sum.inl u) (Sum.inr e))
    (hv : (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e)) :
    ¬(correspondingGraph H F).Adj (Sum.inl w) (Sum.inr e) :=
  (isEulerIncidenceSubgraph_correspondingGraph F).not_adj_third_of_adj_adj e huv huw hvw hu hv

private lemma mem_inc_eq_triple {V E : Type*} {H : MultiHypergraph V E} (hH : IsCovering H 3)
    {e : H.edges} {u v w x : H.verts} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) (hw : w.1 ∈ H.inc e.1)
    (hx : x.1 ∈ H.inc e.1) : x = u ∨ x = v ∨ x = w := by
  have hm := mem_inc_eq_of_three_mem hH.isUniform e.2
    (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr huw) (Subtype.coe_ne_coe.mpr hvw)
    hu hv hw hx
  rcases hm with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma exists_edge_pair_verts {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) {u v : H.verts} (huv : u ≠ v) :
    ∃ e : H.edges, u.1 ∈ H.inc e.1 ∧ v.1 ∈ H.inc e.1 := by
  obtain ⟨e, he, hu, hv⟩ := hH.exists_edge_pair u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  exact ⟨⟨e, he⟩, hu, hv⟩

private def vec2 {α : Type*} (x₀ x₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

private def vec3 {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

private def vec4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃

private def vec5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : Fin 5 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃
  | ⟨4, _⟩ => x₄

private lemma fin2_inj {α : Type*} {x₀ x₁ : α} (h01 : x₀ ≠ x₁) :
    Function.Injective (vec2 x₀ x₁) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    first | rfl | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm)

private lemma fin3_inj {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Function.Injective (vec3 x₀ x₁ x₂) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hinj : ∀ a b : Fin 3, a.1 < b.1 → vec3 x₀ x₁ x₂ a ≠ vec3 x₀ x₁ x₂ b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      dsimp only [vec3] <;>
      first | exact False.elim (by omega) | assumption
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hinj ⟨i, hi⟩ ⟨j, hj⟩ hlt hij)
  · rfl
  · exact False.elim (hinj ⟨j, hj⟩ ⟨i, hi⟩ hgt hij.symm)

private lemma fin4_inj {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.Injective (vec4 x₀ x₁ x₂ x₃) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hinj : ∀ a b : Fin 4, a.1 < b.1 → vec4 x₀ x₁ x₂ x₃ a ≠ vec4 x₀ x₁ x₂ x₃ b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vec4] <;>
      first | exact False.elim (by omega) | assumption
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hinj ⟨i, hi⟩ ⟨j, hj⟩ hlt hij)
  · rfl
  · exact False.elim (hinj ⟨j, hj⟩ ⟨i, hi⟩ hgt hij.symm)

private lemma fin5_inj {α : Type*} {x₀ x₁ x₂ x₃ x₄ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    Function.Injective (vec5 x₀ x₁ x₂ x₃ x₄) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hinj : ∀ a b : Fin 5, a.1 < b.1 →
      vec5 x₀ x₁ x₂ x₃ x₄ a ≠ vec5 x₀ x₁ x₂ x₃ x₄ b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [vec5] <;>
      first | exact False.elim (by omega) | assumption
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hinj ⟨i, hi⟩ ⟨j, hj⟩ hlt hij)
  · rfl
  · exact False.elim (hinj ⟨j, hj⟩ ⟨i, hi⟩ hgt hij.symm)

private lemma reachable_or_of_not_reachable {V E : Type*} {H : MultiHypergraph V E}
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

private lemma graphSymmDiff_adj_inl_inr_of_notMem_inr {V E : Type*} {H : MultiHypergraph V E}
    {G_F : SimpleGraph (H.verts ⊕ H.edges)} {u : H.verts ⊕ H.edges} {C : H.leviGraph.Walk u u}
    {e : H.edges} (he : Sum.inr e ∉ C.support) (v : H.verts) :
    (graphSymmDiff G_F (walkGraph C)).Adj (Sum.inl v) (Sum.inr e) ↔
      G_F.Adj (Sum.inl v) (Sum.inr e) := by
  rw [graphSymmDiff_adj]
  have hnot_c : ¬(walkGraph C).Adj (Sum.inl v) (Sum.inr e) := fun h ↦
    he (Walk.snd_mem_support_of_mem_edges C ((walkGraph_adj C).mp h))
  exact ⟨fun h ↦ h.elim And.left fun ⟨hc, _⟩ ↦ (hnot_c hc).elim, fun h ↦ Or.inl ⟨h, hnot_c⟩⟩

private lemma graphSymmDiff_adj_inl_inr_of_notMem_inl {V E : Type*} {H : MultiHypergraph V E}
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

private lemma false_of_graphSymmDiff_all_reachable {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F F' : EulerFamily H)
    {u : H.verts ⊕ H.edges} {C : H.leviGraph.Walk u u}
    (hGF' : correspondingGraph H F' = graphSymmDiff (correspondingGraph H F) (walkGraph C))
    {v₀ a : H.verts}
    (hnot_reach : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a))
    (hGF'_a : (correspondingGraph H F').Reachable (Sum.inl v₀) (Sum.inl a))
    (hC_supp : ∀ z ∈ C.support, (correspondingGraph H F').Reachable (Sum.inl v₀) z) :
    False := by
  let G_F := correspondingGraph H F
  let G_F' := correspondingGraph H F'
  have hGF_to_GF' : ∀ {x y : H.verts ⊕ H.edges},
      G_F'.Reachable (Sum.inl v₀) y → G_F.Reachable x y →
      G_F'.Reachable (Sum.inl v₀) x := by
    intro x y hy hr
    obtain ⟨w⟩ := hr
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
  have hall_reach : ∀ x : H.verts ⊕ H.edges, G_F'.Reachable (Sum.inl v₀) x := by
    intro x
    rcases reachable_or_of_not_reachable hH hnot F hnot_reach x with hxv0 | hxa
    · exact hGF_to_GF' Reachable.rfl hxv0
    · exact hGF_to_GF' hGF'_a hxa
  have hsub : Subsingleton G_F'.ConnectedComponent :=
    ⟨fun A B ↦ by
      obtain ⟨x, rfl⟩ := A.exists_rep
      obtain ⟨y, rfl⟩ := B.exists_rep
      exact ConnectedComponent.eq.mpr ((hall_reach x).symm.trans (hall_reach y))⟩
  have hcard := eulerFamily_ncard_connectedComponent_eq_two hH hnot F'
  have hle1 : Nat.card (correspondingGraph H F').ConnectedComponent ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

private lemma walkGraph_bipartiteCycle_adj_left {V E : Type*} {H : MultiHypergraph V E}
    {k : ℕ} (hk : 2 ≤ k) (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (i : Fin k) {x : H.verts} {f : H.edges} (hx : v i = x) (hf : e i = f) :
    (walkGraph (bipartiteCycle hk v e hinc₁ hinc₂)).Adj (Sum.inl x) (Sum.inr f) := by
  subst hx hf
  rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
  exact ⟨i, Or.inl rfl⟩

private lemma walkGraph_bipartiteCycle_adj_right {V E : Type*} {H : MultiHypergraph V E}
    {k : ℕ} (hk : 2 ≤ k) (v : Fin k → H.verts) (e : Fin k → H.edges)
    (hinc₁ : ∀ i : Fin k, (v i).1 ∈ H.inc (e i).1)
    (hinc₂ : ∀ i : Fin k, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (e i).1)
    (i : Fin k) {x : H.verts} {f : H.edges}
    (hx : v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = x) (hf : e i = f) :
    (walkGraph (bipartiteCycle hk v e hinc₁ hinc₂)).Adj (Sum.inl x) (Sum.inr f) := by
  subst hx hf
  rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
  exact ⟨i, Or.inr Sym2.eq_swap⟩

private lemma false_of_bipartiteCycle5_v0 {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H)
    (hF : IsMinimumEulerFamily H F) {v₀ : H.verts}
    (hmin : ∀ F' : EulerFamily H, IsMinimumEulerFamily H F' →
      ((correspondingGraph H F).neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F').neighborSet (Sum.inl v₀)).ncard)
    (x₁ x₂ x₃ x₄ : H.verts) (f₀ f₁ f₂ f₃ f₄ : H.edges)
    (hvs_inj : Function.Injective (vec5 v₀ x₁ x₂ x₃ x₄))
    (hes_inj : Function.Injective (vec5 f₀ f₁ f₂ f₃ f₄))
    (hv0_0 : v₀.1 ∈ H.inc f₀.1) (hx1_0 : x₁.1 ∈ H.inc f₀.1)
    (hx1_1 : x₁.1 ∈ H.inc f₁.1) (hx2_1 : x₂.1 ∈ H.inc f₁.1)
    (hx2_2 : x₂.1 ∈ H.inc f₂.1) (hx3_2 : x₃.1 ∈ H.inc f₂.1)
    (hx3_3 : x₃.1 ∈ H.inc f₃.1) (hx4_3 : x₄.1 ∈ H.inc f₃.1)
    (hx4_4 : x₄.1 ∈ H.inc f₄.1) (hv0_4 : v₀.1 ∈ H.inc f₄.1)
    (hx0 : Xor ((correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr f₀))
      ((correspondingGraph H F).Adj (Sum.inl x₁) (Sum.inr f₀)))
    (hx1 : Xor ((correspondingGraph H F).Adj (Sum.inl x₁) (Sum.inr f₁))
      ((correspondingGraph H F).Adj (Sum.inl x₂) (Sum.inr f₁)))
    (hx2 : Xor ((correspondingGraph H F).Adj (Sum.inl x₂) (Sum.inr f₂))
      ((correspondingGraph H F).Adj (Sum.inl x₃) (Sum.inr f₂)))
    (hx3 : Xor ((correspondingGraph H F).Adj (Sum.inl x₃) (Sum.inr f₃))
      ((correspondingGraph H F).Adj (Sum.inl x₄) (Sum.inr f₃)))
    (hx4 : Xor ((correspondingGraph H F).Adj (Sum.inl x₄) (Sum.inr f₄))
      ((correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr f₄)))
    (hadj0 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr f₀))
    (hadj4 : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr f₄)) :
    False := by
  let vs : Fin 5 → H.verts := vec5 v₀ x₁ x₂ x₃ x₄
  let es : Fin 5 → H.edges := vec5 f₀ f₁ f₂ f₃ f₄
  have hinc1 : ∀ i : Fin 5, (vs i).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl
    · exact hv0_0
    · exact hx1_1
    · exact hx2_2
    · exact hx3_3
    · exact hx4_4
  have hinc2 : ∀ i : Fin 5,
      (vs ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [vs, es, vec5]
    · exact hx1_0
    · exact hx2_1
    · exact hx3_2
    · exact hx4_3
    · exact hv0_4
  have hk5 : (2 : ℕ) ≤ 5 := by omega
  let C := bipartiteCycle hk5 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H (correspondingGraph H F) C := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk5 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [vs, es, vec5]
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
  have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
    (G' := correspondingGraph H F) hk5 vs es hvs_inj hes_inj hinc1 hinc2 hadj0 hadj4
  exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt

end Case1Helpers

section Case1Edges

variable {V E : Type*}

private lemma case1_edge_half {H : MultiHypergraph V E}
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
    {c d : H.verts}
    (hc_reach : (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl c))
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂)
    (hd_reach : (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl d))
    (hda : d ≠ a) (hdb : d ≠ b)
    {e_c : H.edges} (hec1 : e_c ≠ e₁) (hec2 : e_c ≠ e₂)
    (ha_ec : a.1 ∈ H.inc e_c.1) (hb_ec : b.1 ∈ H.inc e_c.1) (hc_ec : c.1 ∈ H.inc e_c.1)
    (hb_ec_adj : (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e_c))
    (hnc_ec : ¬(correspondingGraph H F).Adj (Sum.inl c) (Sum.inr e_c)) :
    v₁ ≠ v₂ ∧
      ∃ e₃ : H.edges, e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧ e₃ ≠ e_c ∧
        a.1 ∈ H.inc e₃.1 ∧ d.1 ∈ H.inc e₃.1 ∧ v₂.1 ∈ H.inc e₃.1 ∧
        (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₃) ∧
        (correspondingGraph H F).Adj (Sum.inl d) (Sum.inr e₃) ∧
        ¬(correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₃) := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  have hab : a ≠ b := order7setup_ne hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  obtain ⟨hn_v0a, hn_v0b⟩ := order7setup_not_reachable_v₀ hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hna1 : ¬G_F.Adj (Sum.inl a) (Sum.inr e₁) :=
    not_adj_of_two_adj hv01 hv0a hv1a hv0e1 hv1e1
  have hnb2 : ¬G_F.Adj (Sum.inl b) (Sum.inr e₂) :=
    not_adj_of_two_adj hv02 hv0b hv2b hv0e2 hv2e2
  have hv0_inc1 := mem_inc_of_correspondingGraph_adj hv0e1
  have hv1_inc1 := mem_inc_of_correspondingGraph_adj hv1e1
  have hv0_inc2 := mem_inc_of_correspondingGraph_adj hv0e2
  have hv2_inc2 := mem_inc_of_correspondingGraph_adj hv2e2
  have hv0v1_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₁) :=
    hv0e1.reachable.trans hv1e1.symm.reachable
  have hv0v2_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₂) :=
    hv0e2.reachable.trans hv2e2.symm.reachable
  have hc_not_a : ¬G_F.Reachable (Sum.inl c) (Sum.inl a) := fun h ↦
    hn_v0a (hc_reach.trans h)
  have hc_not_b : ¬G_F.Reachable (Sum.inl c) (Sum.inl b) := fun h ↦
    hn_v0b (hc_reach.trans h)
  have hc_not_d : ¬G_F.Reachable (Sum.inl c) (Sum.inl d) := fun h ↦
    hn_v0a ((hc_reach.trans h).trans hd_reach.symm)
  have hd_not_v0 : ¬G_F.Reachable (Sum.inl v₀) (Sum.inl d) := fun h ↦
    hn_v0a (h.trans hd_reach.symm)
  have hd_not_v1 : ¬G_F.Reachable (Sum.inl v₁) (Sum.inl d) := fun h ↦
    hd_not_v0 (hv0v1_reach.trans h)
  have hd_not_v2 : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl d) := fun h ↦
    hd_not_v0 (hv0v2_reach.trans h)
  have hca : c ≠ a := fun h ↦ hc_not_a (h ▸ Reachable.rfl)
  have hcb : c ≠ b := fun h ↦ hc_not_b (h ▸ Reachable.rfl)
  have hcd : c ≠ d := fun h ↦ hc_not_d (h ▸ Reachable.rfl)
  have hdv0 : d ≠ v₀ := fun h ↦ hd_not_v0 (h ▸ Reachable.rfl)
  have hdv1 : d ≠ v₁ := fun h ↦ hd_not_v1 (h ▸ Reachable.rfl)
  have hdv2 : d ≠ v₂ := fun h ↦ hd_not_v2 (h ▸ Reachable.rfl)
  have hnot_c_e1 : c.1 ∉ H.inc e₁.1 := by
    intro hc_in
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hc_in with h | h | h
    · exact hc0 h
    · exact hc1 h
    · exact hca h
  have hnot_c_e2 : c.1 ∉ H.inc e₂.1 := by
    intro hc_in
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 hc_in with h | h | h
    · exact hc0 h
    · exact hc2 h
    · exact hcb h
  have hnot_d_e1 : d.1 ∉ H.inc e₁.1 := by
    intro hd_in
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hd_in with h | h | h
    · exact hdv0 h
    · exact hdv1 h
    · exact hda h
  have hnot_d_e2 : d.1 ∉ H.inc e₂.1 := by
    intro hd_in
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 hd_in with h | h | h
    · exact hdv0 h
    · exact hdv2 h
    · exact hdb h
  have hnot_d_ec : d.1 ∉ H.inc e_c.1 := by
    intro hd_in
    rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec hd_in with h | h | h
    · exact hda h
    · exact hdb h
    · exact hcd h.symm
  obtain ⟨e₃, ha3, hd3⟩ := exists_edge_pair_verts hH hda.symm
  have he31 : e₃ ≠ e₁ := fun h ↦ hnot_d_e1 (h ▸ hd3)
  have he32 : e₃ ≠ e₂ := fun h ↦ hnot_d_e2 (h ▸ hd3)
  have he3_ec : e₃ ≠ e_c := fun h ↦ hnot_d_ec (h ▸ hd3)
  have hboth3 : G_F.Adj (Sum.inl a) (Sum.inr e₃) ∧ G_F.Adj (Sum.inl d) (Sum.inr e₃) := by
    by_contra hnot_both
    have hnot_c3 : c.1 ∉ H.inc e₃.1 := by
      intro hc3
      rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hc3 ha3 hc_not_a with
          ⟨hc3_adj, hna3_adj⟩ | ⟨ha3_adj, hnc3_adj⟩
      · have hd3_adj := hG.adj_inr_of_not_adj hH.isUniform e₃ ha3 hd3 hda.symm hna3_adj
        exact hc_not_d (hc3_adj.reachable.trans hd3_adj.symm.reachable)
      · have hd3_adj := hG.adj_inr_of_not_adj hH.isUniform e₃ hc3 hd3 hcd hnc3_adj
        exact hnot_both ⟨ha3_adj, hd3_adj⟩
    obtain ⟨f, hcf, hdf⟩ := exists_edge_pair_verts hH hcd
    have hf1 : f ≠ e₁ := fun h ↦ hnot_d_e1 (h ▸ hdf)
    have hf2 : f ≠ e₂ := fun h ↦ hnot_d_e2 (h ▸ hdf)
    have hf3 : f ≠ e₃ := fun h ↦ hnot_c3 (h ▸ hcf)
    have hfec : f ≠ e_c := fun h ↦ hnot_d_ec (h ▸ hdf)
    refine false_of_bipartiteCycle5_v0 hH hnot F hF hmin a d c b e₁ e₃ f e_c e₂
      (fin5_inj hv0a hdv0.symm hc0.symm hv0b hda.symm hca.symm hab hcd.symm hdb hcb)
      (fin5_inj he31.symm hf1.symm hec1.symm he12 hf3.symm he3_ec he32 hfec hf2 hec2)
      hv0_inc1 ha1 ha3 hd3 hdf hcf hc_ec hb_ec hb2 hv0_inc2
      (Or.inl ⟨hv0e1, hna1⟩) ?_ ?_ (Or.inr ⟨hb_ec_adj, hnc_ec⟩) (Or.inr ⟨hv0e2, hnb2⟩)
      hv0e1 hv0e2
    · by_cases ha_adj : G_F.Adj (Sum.inl a) (Sum.inr e₃)
      · exact Or.inl ⟨ha_adj, fun hd_adj ↦ hnot_both ⟨ha_adj, hd_adj⟩⟩
      · exact Or.inr ⟨hG.adj_inr_of_not_adj hH.isUniform e₃ ha3 hd3 hda.symm ha_adj, ha_adj⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform f hdf hcf (fun h ↦ hc_not_d h.symm)
  obtain ⟨ha3_adj, hd3_adj⟩ := hboth3
  obtain ⟨xVal, hxVal, hxaVal, hxdVal, hinc_e3⟩ :=
    exists_third_mem_inc_of_ne hH.isUniform e₃.2 ha3 hd3 (Subtype.coe_ne_coe.mpr hda.symm)
  let x : H.verts := ⟨xVal, H.inc_subset_verts e₃.2 hxVal⟩
  have hx3 : x.1 ∈ H.inc e₃.1 := hxVal
  have hax : a ≠ x := fun h ↦ hxaVal (congrArg Subtype.val h).symm
  have hdx : d ≠ x := fun h ↦ hxdVal (congrArg Subtype.val h).symm
  have hnx3_adj : ¬G_F.Adj (Sum.inl x) (Sum.inr e₃) :=
    not_adj_of_two_adj hda.symm hax hdx ha3_adj hd3_adj
  have hxb : x ≠ b := by
    intro rfl
    let vs : Fin 3 → H.verts := vec3 v₀ a x
    let es : Fin 3 → H.edges := vec3 e₁ e₃ e₂
    have hvs_inj : Function.Injective vs := fin3_inj hv0a hv0b hab
    have hes_inj : Function.Injective es := fin3_inj he31.symm he12 he32
    have hinc1 : ∀ i : Fin 3, (vs i).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hv0_inc1
      · exact ha3
      · exact hb2
    have hinc2 : ∀ i : Fin 3,
        (vs ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3]
      · exact ha1
      · exact hx3
      · exact hv0_inc2
    have hk3 : (2 : ℕ) ≤ 3 := by omega
    let C := bipartiteCycle hk3 vs es hinc1 hinc2
    have hC_int : IsInterchangingCycle H G_F C := by
      rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs es hvs_inj hes_inj hinc1 hinc2]
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        dsimp only [vs, es, vec3]
      · exact Or.inl ⟨hv0e1, hna1⟩
      · exact Or.inl ⟨ha3_adj, hnx3_adj⟩
      · exact Or.inr ⟨hv0e2, hnb2⟩
    have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
      (G' := G_F) hk3 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0e2
    exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt
  have hnot_ax : ¬G_F.Reachable (Sum.inl a) (Sum.inl x) := by
    intro hax_reach
    have hx_not_c : ¬G_F.Reachable (Sum.inl x) (Sum.inl c) := fun h ↦
      hc_not_a (h.symm.trans hax_reach.symm)
    have hx_not_v0 : ¬G_F.Reachable (Sum.inl v₀) (Sum.inl x) := fun h ↦
      hn_v0a (h.trans hax_reach.symm)
    have hxc : x ≠ c := fun h ↦ hx_not_c (h ▸ Reachable.rfl)
    have hxv0 : x ≠ v₀ := fun h ↦ hx_not_v0 (h ▸ Reachable.rfl)
    have hnot_c3 : c.1 ∉ H.inc e₃.1 := by
      intro hc3
      rcases (hinc_e3 c.1).mp hc3 with h | h | h
      · exact hca (Subtype.ext h)
      · exact hcd (Subtype.ext h)
      · exact hxc.symm (Subtype.ext h)
    have hnot_x_ec : x.1 ∉ H.inc e_c.1 := by
      intro hx_in
      rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec hx_in with h | h | h
      · exact hax h.symm
      · exact hxb h
      · exact hxc h
    obtain ⟨f, hxf, hcf⟩ := exists_edge_pair_verts hH hxc
    have hf1 : f ≠ e₁ := fun h ↦ hnot_c_e1 (h ▸ hcf)
    have hf2 : f ≠ e₂ := fun h ↦ hnot_c_e2 (h ▸ hcf)
    have hf3 : f ≠ e₃ := fun h ↦ hnot_c3 (h ▸ hcf)
    have hfec : f ≠ e_c := fun h ↦ hnot_x_ec (h ▸ hxf)
    exact false_of_bipartiteCycle5_v0 hH hnot F hF hmin a x c b e₁ e₃ f e_c e₂
      (fin5_inj hv0a hxv0.symm hc0.symm hv0b hax hca.symm hab hxc hxb hcb)
      (fin5_inj he31.symm hf1.symm hec1.symm he12 hf3.symm he3_ec he32 hfec hf2 hec2)
      hv0_inc1 ha1 ha3 hx3 hxf hcf hc_ec hb_ec hb2 hv0_inc2
      (Or.inl ⟨hv0e1, hna1⟩) (Or.inl ⟨ha3_adj, hnx3_adj⟩)
      (hG.adj_xor_adj_of_not_reachable hH.isUniform f hxf hcf hx_not_c)
      (Or.inr ⟨hb_ec_adj, hnc_ec⟩) (Or.inr ⟨hv0e2, hnb2⟩) hv0e1 hv0e2
  have hx_reach_v0 : G_F.Reachable (Sum.inl v₀) (Sum.inl x) := by
    rcases reachable_or_of_not_reachable hH hnot F hn_v0a (Sum.inl x) with hxv0 | hxa
    · exact hxv0.symm
    · exact False.elim (hnot_ax hxa.symm)
  have hnot_xb : ¬G_F.Reachable (Sum.inl x) (Sum.inl b) := fun h ↦
    hn_v0b (hx_reach_v0.trans h)
  have hnot_xd : ¬G_F.Reachable (Sum.inl x) (Sum.inl d) := fun h ↦
    hd_not_v0 (hx_reach_v0.trans h)
  have hxd_ne : x ≠ d := hdx.symm
  have hx01 : x ≠ v₀ ∧ x ≠ v₁ := by
    by_contra hnot_01
    have hx_mem : x = v₀ ∨ x = v₁ := by tauto
    have hx_e1 : G_F.Adj (Sum.inl x) (Sum.inr e₁) := by
      rcases hx_mem with rfl | rfl <;> assumption
    have hx_inc1 : x.1 ∈ H.inc e₁.1 := mem_inc_of_correspondingGraph_adj hx_e1
    let vs : Fin 2 → H.verts := vec2 x a
    let es : Fin 2 → H.edges := vec2 e₁ e₃
    have hvs_inj : Function.Injective vs := fin2_inj hax.symm
    have hes_inj : Function.Injective es := fin2_inj he31.symm
    have hinc1 : ∀ i : Fin 2, (vs i).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hx_inc1
      · exact ha3
    have hinc2 : ∀ i : Fin 2,
        (vs ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2]
      · exact ha1
      · exact hx3
    have hk2 : (2 : ℕ) ≤ 2 := le_rfl
    let C := bipartiteCycle hk2 vs es hinc1 hinc2
    have hC_int : IsInterchangingCycle H G_F C := by
      rw [isInterchangingCycle_bipartiteCycle_iff hk2 vs es hvs_inj hes_inj hinc1 hinc2]
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2]
      · exact Or.inl ⟨hx_e1, hna1⟩
      · exact Or.inl ⟨ha3_adj, hnx3_adj⟩
    have hdist : ∀ s₁ s₂ : Sym2 (H.verts ⊕ H.edges), s₁ ∈ C.edgeSet → s₂ ∈ C.edgeSet →
        s₁ ∈ G_F.edgeSet → s₂ ∈ G_F.edgeSet →
        (∃ p ∈ s₁, ∃ q ∈ s₂, G_F.Reachable p q) → s₁ = s₂ := by
      have hsub : ∀ s : Sym2 (H.verts ⊕ H.edges), s ∈ C.edgeSet → s ∈ G_F.edgeSet →
          s = s(Sum.inl x, Sum.inr e₁) ∨ s = s(Sum.inl a, Sum.inr e₃) := by
        intro s hsC hsG
        rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hsC
        rcases hsC with ⟨⟨i, hi⟩, hEq | hEq⟩ <;>
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          dsimp only [vs, es, vec2] at hEq
        · exact Or.inl hEq
        · exact Or.inr hEq
        · exfalso; rw [hEq, SimpleGraph.mem_edgeSet] at hsG; exact hna1 hsG.symm
        · exfalso; rw [hEq, SimpleGraph.mem_edgeSet] at hsG; exact hnx3_adj hsG.symm
      have hr_v0 : ∀ p ∈ s(Sum.inl x, Sum.inr e₁), G_F.Reachable (Sum.inl v₀) p := by
        intro p hp
        rcases Sym2.mem_iff.mp hp with rfl | rfl
        · exact hx_reach_v0
        · exact hv0e1.reachable
      have hr_a : ∀ p ∈ s(Sum.inl a, Sum.inr e₃), G_F.Reachable (Sum.inl a) p := by
        intro p hp
        rcases Sym2.mem_iff.mp hp with rfl | rfl
        · exact Reachable.rfl
        · exact ha3_adj.reachable
      intro s₁ s₂ hs1C hs2C hs1G hs2G ⟨p, hp, q, hq, hpq⟩
      rcases hsub s₁ hs1C hs1G with rfl | rfl <;>
        rcases hsub s₂ hs2C hs2G with rfl | rfl
      · rfl
      · exact False.elim (hn_v0a ((hr_v0 p hp).trans (hpq.trans (hr_a q hq).symm)))
      · exact False.elim (hn_v0a ((hr_v0 q hq).trans (hpq.symm.trans (hr_a p hp).symm)))
      · rfl
    have hdim := isDiminishingCycle_of_distinct_components hG hC_int hdist
    exact not_isDiminishingCycle_of_isMinimumEulerFamily hH hnot F hF hdim
  have hxv2 : x = v₂ := by
    by_contra hxv2_ne
    obtain ⟨e_x, hex1, hex2, ha_ex, hb_ex, hx_ex, hnx_ex, _, hb_ex_adj, _⟩ :=
      order7setup_edge_abx hH hnot F hF hmin he12
        hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
        hx01.1 hx01.2 hxv2_ne (fun h ↦ hnot_ax h.symm) hnot_xb
    have hnot_d_ex : d.1 ∉ H.inc e_x.1 := by
      intro hd_in
      rcases mem_inc_eq_triple hH hab hax hxb.symm ha_ex hb_ex hx_ex hd_in with h | h | h
      · exact hda h
      · exact hdb h
      · exact hnot_xd (h ▸ Reachable.rfl)
    have he3_ex : e₃ ≠ e_x := fun h ↦ hnot_d_ex (h ▸ hd3)
    let vs : Fin 4 → H.verts := vec4 v₀ a x b
    let es : Fin 4 → H.edges := vec4 e₁ e₃ e_x e₂
    have hvs_inj : Function.Injective vs :=
      fin4_inj hv0a hx01.1.symm hv0b hax hab hxb
    have hes_inj : Function.Injective es :=
      fin4_inj he31.symm hex1.symm he12 he3_ex he32 hex2
    have hinc1 : ∀ i : Fin 4, (vs i).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hv0_inc1
      · exact ha3
      · exact hx_ex
      · exact hb2
    have hinc2 : ∀ i : Fin 4,
        (vs ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [vs, es, vec4]
      · exact ha1
      · exact hx3
      · exact hb_ex
      · exact hv0_inc2
    have hk4 : (2 : ℕ) ≤ 4 := by omega
    let C := bipartiteCycle hk4 vs es hinc1 hinc2
    have hC_int : IsInterchangingCycle H G_F C := by
      rw [isInterchangingCycle_bipartiteCycle_iff hk4 vs es hvs_inj hes_inj hinc1 hinc2]
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [vs, es, vec4]
      · exact Or.inl ⟨hv0e1, hna1⟩
      · exact Or.inl ⟨ha3_adj, hnx3_adj⟩
      · exact Or.inr ⟨hb_ex_adj, hnx_ex⟩
      · exact Or.inr ⟨hv0e2, hnb2⟩
    have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
      (G' := G_F) hk4 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0e2
    exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt
  have hv12 : v₁ ≠ v₂ := fun h ↦ hx01.2 (hxv2.trans h.symm)
  exact ⟨hv12, e₃, he31, he32, he3_ec, ha3, hd3, hxv2 ▸ hx3,
    ha3_adj, hd3_adj, hxv2 ▸ hnx3_adj⟩

/-- **Case 1 edge extraction.** Under the order-seven setup assumptions at `v₀`, given additional
`v`-vertices `c` in `v₀`'s component outside `{v₀, v₁, v₂}` and `d` in `a`'s component outside
`{a, b}`, we have `v₁ ≠ v₂` and there exist pairwise distinct edges `e_c, e₃, e₄ ∉ {e₁, e₂}` with
`e_c = a b c` (`a e_c, b e_c ∈ G_F`, `c e_c ∉ G_F`), `e₃ = a d v₂` (`a e₃, d e₃ ∈ G_F`,
`v₂ e₃ ∉ G_F`), and `e₄ = b d v₁` (`b e₄, d e₄ ∈ G_F`, `v₁ e₄ ∉ G_F`). -/
theorem order7_case1_edges {H : MultiHypergraph V E}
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
    {c d : H.verts}
    (hc_reach : (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl c))
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂)
    (hd_reach : (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl d))
    (hda : d ≠ a) (hdb : d ≠ b) :
    v₁ ≠ v₂ ∧
      ∃ (e_c e₃ e₄ : H.edges),
        e_c ≠ e₁ ∧ e_c ≠ e₂ ∧
        e₃ ∉ ({e₁, e₂, e_c} : Set H.edges) ∧
        e₄ ∉ ({e₁, e₂, e_c, e₃} : Set H.edges) ∧
        a.1 ∈ H.inc e_c.1 ∧ b.1 ∈ H.inc e_c.1 ∧ c.1 ∈ H.inc e_c.1 ∧
        (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e_c) ∧
        (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e_c) ∧
        ¬(correspondingGraph H F).Adj (Sum.inl c) (Sum.inr e_c) ∧
        a.1 ∈ H.inc e₃.1 ∧ d.1 ∈ H.inc e₃.1 ∧ v₂.1 ∈ H.inc e₃.1 ∧
        (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₃) ∧
        (correspondingGraph H F).Adj (Sum.inl d) (Sum.inr e₃) ∧
        ¬(correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₃) ∧
        b.1 ∈ H.inc e₄.1 ∧ d.1 ∈ H.inc e₄.1 ∧ v₁.1 ∈ H.inc e₄.1 ∧
        (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₄) ∧
        (correspondingGraph H F).Adj (Sum.inl d) (Sum.inr e₄) ∧
        ¬(correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₄) := by
  have hab : a ≠ b := order7setup_ne hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hreach_ab := order7setup_reachable_ab hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  obtain ⟨hn_v0a, hn_v0b⟩ := order7setup_not_reachable_v₀ hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hca_reach : ¬(correspondingGraph H F).Reachable (Sum.inl c) (Sum.inl a) := fun h ↦
    hn_v0a (hc_reach.trans h)
  have hcb_reach : ¬(correspondingGraph H F).Reachable (Sum.inl c) (Sum.inl b) := fun h ↦
    hn_v0b (hc_reach.trans h)
  obtain ⟨e_c, hec1, hec2, ha_ec, hb_ec, hc_ec, hnc_ec, ha_ec_adj, hb_ec_adj, _⟩ :=
    order7setup_edge_abx hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hc0 hc1 hc2 hca_reach hcb_reach
  obtain ⟨hv12, e₃, he31, he32, he3_ec, ha3, hd3, hv23, ha3_adj, hd3_adj, hnv2_3⟩ :=
    case1_edge_half hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hc_reach hc0 hc1 hc2 hd_reach hda hdb
      hec1 hec2 ha_ec hb_ec hc_ec hb_ec_adj hnc_ec
  obtain ⟨_, e₄, he42, he41, he4_ec, hb4, hd4, hv14, hb4_adj, hd4_adj, hnv1_4⟩ :=
    case1_edge_half hH hnot F hF hmin he12.symm
      hv0e2 hv2e2 hb2 hv02 hv0b hv2b hv0e1 hv1e1 ha1 hv01 hv0a hv1a
      hc_reach hc0 hc2 hc1 (hreach_ab.symm.trans hd_reach) hdb hda
      hec2 hec1 hb_ec ha_ec hc_ec ha_ec_adj hnc_ec
  have he43 : e₄ ≠ e₃ := fun hEq ↦
    not_adj_of_two_adj hda.symm hab hdb ha3_adj hd3_adj (hEq ▸ hb4_adj)
  have he3_not : e₃ ∉ ({e₁, e₂, e_c} : Set H.edges) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨he31, he32, he3_ec⟩
  have he4_not : e₄ ∉ ({e₁, e₂, e_c, e₃} : Set H.edges) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨he41, he42, he4_ec, he43⟩
  exact ⟨hv12, e_c, e₃, e₄, hec1, hec2, he3_not, he4_not,
    ha_ec, hb_ec, hc_ec, ha_ec_adj, hb_ec_adj, hnc_ec,
    ha3, hd3, hv23, ha3_adj, hd3_adj, hnv2_3,
    hb4, hd4, hv14, hb4_adj, hd4_adj, hnv1_4⟩

end Case1Edges

section Case1Contradiction

variable {V E : Type*}

/-- **Case 1 contradiction (Theorem `thm:order7`, Case 1).** Under the order-seven setup
assumptions at `v₀`, if there exist `v`-vertices `c` in `v₀`'s component outside
`{v₀, v₁, v₂}` and `d` in `a`'s component outside `{a, b}`, then `False`. -/
theorem order7_case1_contradiction {H : MultiHypergraph V E}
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
    {c d : H.verts}
    (hc_reach : (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl c))
    (hc0 : c ≠ v₀) (hc1 : c ≠ v₁) (hc2 : c ≠ v₂)
    (hd_reach : (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl d))
    (hda : d ≠ a) (hdb : d ≠ b) :
    False := by
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  have hab : a ≠ b := order7setup_ne hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hreach_ab := order7setup_reachable_ab hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  obtain ⟨hn_v0a, hn_v0b⟩ := order7setup_not_reachable_v₀ hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hna1 : ¬G_F.Adj (Sum.inl a) (Sum.inr e₁) :=
    not_adj_of_two_adj hv01 hv0a hv1a hv0e1 hv1e1
  have hnb2 : ¬G_F.Adj (Sum.inl b) (Sum.inr e₂) :=
    not_adj_of_two_adj hv02 hv0b hv2b hv0e2 hv2e2
  have hv0_inc1 := mem_inc_of_correspondingGraph_adj hv0e1
  have hv1_inc1 := mem_inc_of_correspondingGraph_adj hv1e1
  have hv0_inc2 := mem_inc_of_correspondingGraph_adj hv0e2
  have hv2_inc2 := mem_inc_of_correspondingGraph_adj hv2e2
  obtain ⟨hv12, e_c, e₃, e₄, hec1, hec2, he3_not, he4_not,
      ha_ec, hb_ec, hc_ec, ha_ec_adj, hb_ec_adj, hnc_ec,
      ha3, hd3, hv23, ha3_adj, hd3_adj, hnv2_3,
      hb4, hd4, hv14, hb4_adj, hd4_adj, hnv1_4⟩ :=
    order7_case1_edges hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hc_reach hc0 hc1 hc2 hd_reach hda hdb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he3_not he4_not
  obtain ⟨he31, he32, he3_ec⟩ := he3_not
  obtain ⟨he41, he42, he4_ec, he43⟩ := he4_not
  have hv0v1_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₁) :=
    hv0e1.reachable.trans hv1e1.symm.reachable
  have hv0v2_reach : G_F.Reachable (Sum.inl v₀) (Sum.inl v₂) :=
    hv0e2.reachable.trans hv2e2.symm.reachable
  have hv1a_not : ¬G_F.Reachable (Sum.inl v₁) (Sum.inl a) := fun h ↦
    hn_v0a (hv0v1_reach.trans h)
  have hv2a_not : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl a) := fun h ↦
    hn_v0a (hv0v2_reach.trans h)
  have hv1b_not : ¬G_F.Reachable (Sum.inl v₁) (Sum.inl b) := fun h ↦
    hn_v0b (hv0v1_reach.trans h)
  have hv2b_not : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl b) := fun h ↦
    hn_v0b (hv0v2_reach.trans h)
  have hca_not : ¬G_F.Reachable (Sum.inl c) (Sum.inl a) := fun h ↦
    hn_v0a (hc_reach.trans h)
  have hcb_not : ¬G_F.Reachable (Sum.inl c) (Sum.inl b) := fun h ↦
    hn_v0b (hc_reach.trans h)
  have hcd_not : ¬G_F.Reachable (Sum.inl c) (Sum.inl d) := fun h ↦
    hn_v0a ((hc_reach.trans h).trans hd_reach.symm)
  have hd_not_v0 : ¬G_F.Reachable (Sum.inl v₀) (Sum.inl d) := fun h ↦
    hn_v0a (h.trans hd_reach.symm)
  have hd_not_v1 : ¬G_F.Reachable (Sum.inl v₁) (Sum.inl d) := fun h ↦
    hd_not_v0 (hv0v1_reach.trans h)
  have hd_not_v2 : ¬G_F.Reachable (Sum.inl v₂) (Sum.inl d) := fun h ↦
    hd_not_v0 (hv0v2_reach.trans h)
  have hv1b : v₁ ≠ b := fun h ↦ hv1b_not (h ▸ Reachable.rfl)
  have hca : c ≠ a := fun h ↦ hca_not (h ▸ Reachable.rfl)
  have hcb : c ≠ b := fun h ↦ hcb_not (h ▸ Reachable.rfl)
  have hcd : c ≠ d := fun h ↦ hcd_not (h ▸ Reachable.rfl)
  have hdv0 : d ≠ v₀ := fun h ↦ hd_not_v0 (h ▸ Reachable.rfl)
  have hdv1 : d ≠ v₁ := fun h ↦ hd_not_v1 (h ▸ Reachable.rfl)
  have hdv2 : d ≠ v₂ := fun h ↦ hd_not_v2 (h ▸ Reachable.rfl)
  obtain ⟨e₅, hc5, hd5⟩ := exists_edge_pair_verts hH hcd
  have he51 : e₅ ≠ e₁ := by
    intro hEq
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 (hEq ▸ hc5) with
      h | h | h
    · exact hc0 h
    · exact hc1 h
    · exact hca h
  have he52 : e₅ ≠ e₂ := by
    intro hEq
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 (hEq ▸ hc5) with
      h | h | h
    · exact hc0 h
    · exact hc2 h
    · exact hcb h
  have he5_ec : e₅ ≠ e_c := by
    intro hEq
    rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec (hEq ▸ hd5) with
      h | h | h
    · exact hda h
    · exact hdb h
    · exact hcd h.symm
  have he53 : e₅ ≠ e₃ := by
    intro hEq
    rcases mem_inc_eq_triple hH hda.symm (fun h ↦ hv2a_not (h.symm ▸ Reachable.rfl)) hdv2
        ha3 hd3 hv23 (hEq ▸ hc5) with h | h | h
    · exact hca h
    · exact hcd h
    · exact hc2 h
  have he54 : e₅ ≠ e₄ := by
    intro hEq
    rcases mem_inc_eq_triple hH hdb.symm hv1b.symm hdv1 hb4 hd4 hv14 (hEq ▸ hc5) with
      h | h | h
    · exact hcb h
    · exact hcd h
    · exact hc1 h
  let vs₁ : Fin 4 → H.verts := vec4 b c d v₂
  let es₁ : Fin 4 → H.edges := vec4 e_c e₅ e₃ e₂
  have hvs1_inj : Function.Injective vs₁ :=
    fin4_inj hcb.symm hdb.symm hv2b.symm hcd hc2 hdv2
  have hes1_inj : Function.Injective es₁ :=
    fin4_inj he5_ec.symm (Ne.symm he3_ec) hec2 he53 he52 he32
  have hinc1_1 : ∀ i : Fin 4, (vs₁ i).1 ∈ H.inc (es₁ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hb_ec
    · exact hc5
    · exact hd3
    · exact hv2_inc2
  have hinc2_1 : ∀ i : Fin 4,
      (vs₁ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es₁ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₁, es₁, vec4]
    · exact hc_ec
    · exact hd5
    · exact hv23
    · exact hb2
  have hk4 : (2 : ℕ) ≤ 4 := by omega
  let C₁ := bipartiteCycle hk4 vs₁ es₁ hinc1_1 hinc2_1
  have hC1_int : IsInterchangingCycle H G_F C₁ := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk4 vs₁ es₁ hvs1_inj hes1_inj hinc1_1 hinc2_1]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₁, es₁, vec4]
    · exact Or.inl ⟨hb_ec_adj, hnc_ec⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e₅ hc5 hd5 hcd_not
    · exact Or.inl ⟨hd3_adj, hnv2_3⟩
    · exact Or.inl ⟨hv2e2, hnb2⟩
  obtain ⟨F', hGF', hF'⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hC1_int
  let G_F' := correspondingGraph H F'
  have hv0_not_C1 : Sum.inl v₀ ∉ C₁.support := by
    rw [mem_bipartiteCycle_support_inl_iff]
    rintro ⟨⟨i, hi⟩, hEq⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₁, vec4] at hEq
    · exact hv0b hEq.symm
    · exact hc0 hEq
    · exact hdv0 hEq
    · exact hv02 hEq.symm
  have ha_not_C1 : Sum.inl a ∉ C₁.support := by
    rw [mem_bipartiteCycle_support_inl_iff]
    rintro ⟨⟨i, hi⟩, hEq⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₁, vec4] at hEq
    · exact hab hEq.symm
    · exact hca hEq
    · exact hda hEq
    · exact hv2a_not (hEq.symm ▸ Reachable.rfl)
  have he1_not_C1 : Sum.inr e₁ ∉ C₁.support := by
    rw [mem_bipartiteCycle_support_inr_iff]
    rintro ⟨⟨i, hi⟩, hEq⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [es₁, vec4] at hEq
    · exact hec1 hEq
    · exact he51 hEq
    · exact he31 hEq
    · exact he12 hEq.symm
  have he4_not_C1 : Sum.inr e₄ ∉ C₁.support := by
    rw [mem_bipartiteCycle_support_inr_iff]
    rintro ⟨⟨i, hi⟩, hEq⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [es₁, vec4] at hEq
    · exact he4_ec hEq.symm
    · exact he54 hEq
    · exact he43 hEq.symm
    · exact he42 hEq.symm
  have hmin' : ∀ F'' : EulerFamily H, IsMinimumEulerFamily H F'' →
      (G_F'.neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F'').neighborSet (Sum.inl v₀)).ncard := by
    intro F'' hF''
    have hdeg_eq := ncard_neighborSet_graphSymmDiff_eq_of_notMem (G' := G_F) C₁
      (isInterchangingCycle_iff.mp hC1_int).1 hv0_not_C1
    change (G_F'.neighborSet (Sum.inl v₀)).ncard ≤ _
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', hdeg_eq]
    exact hmin F'' hF''
  have hGF'_eq : G_F' = graphSymmDiff G_F (walkGraph C₁) := hGF'
  have hadj_v0_e1' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₁) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he1_not_C1]; exact hv0e1
  have hadj_v1_e1' : G_F'.Adj (Sum.inl v₁) (Sum.inr e₁) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he1_not_C1]; exact hv1e1
  have hnadj_a_e1' : ¬G_F'.Adj (Sum.inl a) (Sum.inr e₁) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he1_not_C1]; exact hna1
  have hadj_b_e4' : G_F'.Adj (Sum.inl b) (Sum.inr e₄) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he4_not_C1]; exact hb4_adj
  have hadj_d_e4' : G_F'.Adj (Sum.inl d) (Sum.inr e₄) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he4_not_C1]; exact hd4_adj
  have hnadj_v1_e4' : ¬G_F'.Adj (Sum.inl v₁) (Sum.inr e₄) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inr he4_not_C1]; exact hnv1_4
  have hadj_v0_e2' : G_F'.Adj (Sum.inl v₀) (Sum.inr e₂) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl hv0_not_C1]; exact hv0e2
  have hadj_a_ec' : G_F'.Adj (Sum.inl a) (Sum.inr e_c) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl ha_not_C1]; exact ha_ec_adj
  have hadj_a_e3' : G_F'.Adj (Sum.inl a) (Sum.inr e₃) := by
    rw [hGF'_eq, graphSymmDiff_adj_inl_inr_of_notMem_inl ha_not_C1]; exact ha3_adj
  have hc1_l : ∀ (i : Fin 4) {x : H.verts} {f : H.edges}, vs₁ i = x → es₁ i = f →
      (walkGraph C₁).Adj (Sum.inl x) (Sum.inr f) :=
    fun i _ _ hx hf ↦ walkGraph_bipartiteCycle_adj_left hk4 vs₁ es₁ hinc1_1 hinc2_1 i hx hf
  have hc1_r : ∀ (i : Fin 4) {x : H.verts} {f : H.edges},
      vs₁ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ = x → es₁ i = f →
      (walkGraph C₁).Adj (Sum.inl x) (Sum.inr f) :=
    fun i _ _ hx hf ↦ walkGraph_bipartiteCycle_adj_right hk4 vs₁ es₁ hinc1_1 hinc2_1 i hx hf
  have hnadj_b_ec' : ¬G_F'.Adj (Sum.inl b) (Sum.inr e_c) := by
    rw [hGF'_eq]
    exact mt (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_l 0 rfl rfl)).mp (not_not.mpr hb_ec_adj)
  have hadj_c_ec' : G_F'.Adj (Sum.inl c) (Sum.inr e_c) := by
    rw [hGF'_eq]
    exact (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_r 0 rfl rfl)).mpr hnc_ec
  have hadj_v2_e3' : G_F'.Adj (Sum.inl v₂) (Sum.inr e₃) := by
    rw [hGF'_eq]
    exact (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_r 2 rfl rfl)).mpr hnv2_3
  have hnadj_v2_e2' : ¬G_F'.Adj (Sum.inl v₂) (Sum.inr e₂) := by
    rw [hGF'_eq]
    exact mt (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_l 3 rfl rfl)).mp (not_not.mpr hv2e2)
  have hadj_b_e2' : G_F'.Adj (Sum.inl b) (Sum.inr e₂) := by
    rw [hGF'_eq]
    exact (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_r 3 rfl rfl)).mpr hnb2
  have hGF'_v0b : G_F'.Reachable (Sum.inl v₀) (Sum.inl b) :=
    hadj_v0_e2'.reachable.trans hadj_b_e2'.symm.reachable
  have hGF'_v0d : G_F'.Reachable (Sum.inl v₀) (Sum.inl d) :=
    hGF'_v0b.trans (hadj_b_e4'.reachable.trans hadj_d_e4'.symm.reachable)
  have hGF'_av2 : G_F'.Reachable (Sum.inl a) (Sum.inl v₂) :=
    hadj_a_e3'.reachable.trans hadj_v2_e3'.symm.reachable
  have hGF'_ac : G_F'.Reachable (Sum.inl a) (Sum.inl c) :=
    hadj_a_ec'.reachable.trans hadj_c_ec'.symm.reachable
  have hGF'_not_v0a : ¬G_F'.Reachable (Sum.inl v₀) (Sum.inl a) := by
    intro hGF'_v0a
    have hGF'_e5 : G_F'.Reachable (Sum.inl v₀) (Sum.inr e₅) := by
      rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₅ hc5 hd5 hcd_not with
          ⟨_, hnd5⟩ | ⟨_, hnc5⟩
      · have hadj : G_F'.Adj (Sum.inl d) (Sum.inr e₅) := by
          rw [hGF'_eq]
          exact (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_r 1 rfl rfl)).mpr hnd5
        exact hGF'_v0d.trans hadj.reachable
      · have hadj : G_F'.Adj (Sum.inl c) (Sum.inr e₅) := by
          rw [hGF'_eq]
          exact (graphSymmDiff_adj_iff_not_of_walkGraph (hc1_l 1 rfl rfl)).mpr hnc5
        exact (hGF'_v0a.trans hGF'_ac).trans hadj.reachable
    have hC1_supp : ∀ z ∈ C₁.support, G_F'.Reachable (Sum.inl v₀) z := by
      intro z hz
      have hsup : z ∈ ((List.finRange 4).flatMap fun j ↦ [Sum.inl (vs₁ j), Sum.inr (es₁ j)]) ++
          [Sum.inl (vs₁ ⟨0, by omega⟩)] := by
        rwa [← bipartiteCycle_support hk4 vs₁ es₁ hinc1_1 hinc2_1]
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hsup
      rcases hsup with ⟨⟨i, hi⟩, rfl | rfl⟩ | rfl
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          dsimp only [vs₁, vec4]
        · exact hGF'_v0b
        · exact hGF'_v0a.trans hGF'_ac
        · exact hGF'_v0d
        · exact hGF'_v0a.trans hGF'_av2
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          dsimp only [es₁, vec4]
        · exact hGF'_v0a.trans hadj_a_ec'.reachable
        · exact hGF'_e5
        · exact hGF'_v0a.trans hadj_a_e3'.reachable
        · exact hadj_v0_e2'.reachable
      · exact hGF'_v0b
    exact false_of_graphSymmDiff_all_reachable hH hnot F F' hGF' hn_v0a hGF'_v0a hC1_supp
  obtain ⟨_, _, _, e₆, _, _, _, he6_not,
      _, _, _, _, _, _,
      _, _, _, _, _, _,
      hv2_6, hc_6, hv1_6, hadj_v2_e6', hadj_c_e6', hnadj_v1_e6'⟩ :=
    order7_case1_edges hH hnot F' hF' hmin' he12
      hadj_v0_e1' hadj_v1_e1' ha1 hv01 hv0a hv1a
      hadj_v0_e2' hadj_b_e2' hv2_inc2 hv0b hv02 hv2b.symm
      hGF'_v0d hdv0 hdv1 hdb hGF'_ac hca hc2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he6_not
  obtain ⟨he61, he62, _⟩ := he6_not
  have he6_ec : e₆ ≠ e_c := by
    intro hEq
    rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec (hEq ▸ hv1_6) with
      h | h | h
    · exact hv1a h
    · exact hv1b h
    · exact hc1 h.symm
  have he64 : e₆ ≠ e₄ := by
    intro hEq
    rcases mem_inc_eq_triple hH hdb.symm hv1b.symm hdv1 hb4 hd4 hv14 (hEq ▸ hc_6) with
      h | h | h
    · exact hcb h
    · exact hcd h
    · exact hc1 h
  exact false_of_bipartiteCycle5_v0 hH hnot F' hF' hmin' a b v₁ v₂ e₁ e_c e₄ e₆ e₂
    (fin5_inj hv0a hv0b hv01 hv02 hab (fun h ↦ hv1a_not (h.symm ▸ Reachable.rfl))
      (fun h ↦ hv2a_not (h.symm ▸ Reachable.rfl)) hv1b.symm hv2b.symm hv12)
    (fin5_inj hec1.symm (Ne.symm he41) (Ne.symm he61) he12
      (Ne.symm he4_ec) (Ne.symm he6_ec) hec2 (Ne.symm he64) he42 he62)
    hv0_inc1 ha1 ha_ec hb_ec hb4 hv14 hv1_6 hv2_6 hv2_inc2 hv0_inc2
    (Or.inl ⟨hadj_v0_e1', hnadj_a_e1'⟩) (Or.inl ⟨hadj_a_ec', hnadj_b_ec'⟩)
    (Or.inl ⟨hadj_b_e4', hnadj_v1_e4'⟩) (Or.inr ⟨hadj_v2_e6', hnadj_v1_e6'⟩)
    (Or.inr ⟨hadj_v0_e2', hnadj_v2_e2'⟩) hadj_v0_e1' hadj_v0_e2'

end Case1Contradiction

end Papers.arxiv_2101_04561
