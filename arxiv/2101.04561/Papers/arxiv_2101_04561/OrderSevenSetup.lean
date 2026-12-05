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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Order-Seven Setup Lemma for Covering 3-Hypergraphs

This module formalizes the incidence-graph setup extraction and Lemma `lem:order7setup` (1)–(5)
from Section 4.3 (``, L279–338) of Mateja Šajna and Andrew Wagner, "Covering
hypergraphs are eulerian" (`arXiv:2101.04561v1`), using only standard Lean axioms.

## Main declarations

- `exists_order7_setup_tuple`: extracts distinct `e₁ ≠ e₂` incident with `v₀` in `G_F`, together
  with `v₁, a ∈ H.inc e₁` and `v₂, b ∈ H.inc e₂` satisfying `v₁ e₁, v₂ e₂ ∈ G_F` and
  `a e₁, b e₂ ∉ G_F`.
- `order7setup_ne`: Lemma `lem:order7setup` (1), `a ≠ b`.
- `order7setup_adj_of_mem`: Lemma `lem:order7setup` (2), any `e ∉ {e₁, e₂}` containing `a` and `b`
  is adjacent to both `a` and `b` in `G_F`.
- `order7setup_reachable_ab`: Lemma `lem:order7setup` (3), `a` and `b` are connected in `G_F`.
- `order7setup_edge_abx`: Lemma `lem:order7setup` (4), every `x ∉ {v₀, v₁, v₂}` disconnected from
  `a` and `b` in `G_F` lies in an edge `e_x = {a, b, x}` with `a e_x, b e_x ∈ G_F` and
  `x e_x ∉ G_F`, and any edge containing `x` and one of `{a, b}` contains all three.
- `order7setup_not_reachable_v₀`: Lemma `lem:order7setup` (5), `a` and `b` are disconnected from
  `v₀` in `G_F`.

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.3 (``, L279–338): `exists_order7_setup_tuple`, `order7setup_ne`,
    `order7setup_adj_of_mem`, `order7setup_reachable_ab`, `order7setup_edge_abx`,
    `order7setup_not_reachable_v₀`.
-/

public section

namespace Papers.arxiv_2101_04561

open SimpleGraph
open scoped Finset Sym2

section SetupHelpers

variable {V E : Type*}

private lemma mem_inc_of_correspondingGraph_adj {H : MultiHypergraph V E} {F : EulerFamily H}
    {v : H.verts} {e : H.edges} (h : (correspondingGraph H F).Adj (Sum.inl v) (Sum.inr e)) :
    v.1 ∈ H.inc e.1 :=
  (H.leviGraph_adj_inl_inr v e).mp (correspondingGraph_le_leviGraph H F h)

private lemma not_adj_of_two_adj {H : MultiHypergraph V E} {F : EulerFamily H}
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

private def vec4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃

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

private lemma fin4_inj {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.Injective (vec4 x₀ x₁ x₂ x₃) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim (h01 hij)
  · exact False.elim (h02 hij)
  · exact False.elim (h03 hij)
  · exact False.elim (h01 hij.symm)
  · rfl
  · exact False.elim (h12 hij)
  · exact False.elim (h13 hij)
  · exact False.elim (h02 hij.symm)
  · exact False.elim (h12 hij.symm)
  · rfl
  · exact False.elim (h23 hij)
  · exact False.elim (h03 hij.symm)
  · exact False.elim (h13 hij.symm)
  · exact False.elim (h23 hij.symm)
  · rfl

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
      have hf : Function.Injective f :=
        fin3_inj hK12 (Ne.symm hx1) (Ne.symm hx2)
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

end SetupHelpers

section SetupTuple

variable {V E : Type*}

private lemma exists_pair_at_edge_of_adj {H : MultiHypergraph V E} (hH : IsCovering H 3)
    (F : EulerFamily H) (v₀ : H.verts) (e : H.edges)
    (hv₀ : (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e)) :
    ∃ v₁ a : H.verts,
      (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e) ∧
      a.1 ∈ H.inc e.1 ∧ v₀ ≠ v₁ ∧ v₀ ≠ a ∧ v₁ ≠ a ∧
      ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e) := by
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨u₁, u₂, hu12, hu1, hu2, huniv⟩ := hG.exists_two_adj_inr e
  have hex : ∀ (w₁ w₂ : H.verts), w₁ ≠ w₂ →
      (correspondingGraph H F).Adj (Sum.inl w₁) (Sum.inr e) →
      (correspondingGraph H F).Adj (Sum.inl w₂) (Sum.inr e) →
      v₀ = w₁ →
      ∃ v₁ a : H.verts,
        (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e) ∧
        a.1 ∈ H.inc e.1 ∧ v₀ ≠ v₁ ∧ v₀ ≠ a ∧ v₁ ≠ a ∧
        ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e) := by
    intro w₁ w₂ hw12 hw1 hw2 hwv
    subst hwv
    have hw1_inc := mem_inc_of_correspondingGraph_adj hw1
    have hw2_inc := mem_inc_of_correspondingGraph_adj hw2
    obtain ⟨aVal, haVal, haw1, haw2, _⟩ := exists_third_mem_inc_of_ne hH.isUniform e.2
      hw1_inc hw2_inc (Subtype.coe_ne_coe.mpr hw12)
    let a : H.verts := ⟨aVal, H.inc_subset_verts e.2 haVal⟩
    have hw1a : v₀ ≠ a := fun h ↦ haw1 (congrArg Subtype.val h).symm
    have hw2a : w₂ ≠ a := fun h ↦ haw2 (congrArg Subtype.val h).symm
    exact ⟨w₂, a, hw2, haVal, hw12, hw1a, hw2a, not_adj_of_two_adj hw12 hw1a hw2a hw1 hw2⟩
  rcases huniv v₀ hv₀ with rfl | rfl
  · exact hex v₀ u₂ hu12 hu1 hu2 rfl
  · exact hex v₀ u₁ hu12.symm hu2 hu1 rfl

/-- Extract the setup tuple `(e₁, e₂, v₁, a, v₂, b)` at `v₀` for `lem:order7setup`: two distinct
`G_F`-edges `v₀ e₁`, `v₀ e₂` together with their second `G_F`-neighbors `v₁, v₂` and non-`G_F`
third vertices `a ∈ e₁`, `b ∈ e₂`. -/
theorem exists_order7_setup_tuple {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hnot : ¬IsEulerian H) (F : EulerFamily H) (v₀ : H.verts) :
    ∃ (e₁ e₂ : H.edges) (v₁ a v₂ b : H.verts),
      e₁ ≠ e₂ ∧
      (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₁) ∧
      (correspondingGraph H F).Adj (Sum.inl v₁) (Sum.inr e₁) ∧
      a.1 ∈ H.inc e₁.1 ∧ v₀ ≠ v₁ ∧ v₀ ≠ a ∧ v₁ ≠ a ∧
      ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁) ∧
      (correspondingGraph H F).Adj (Sum.inl v₀) (Sum.inr e₂) ∧
      (correspondingGraph H F).Adj (Sum.inl v₂) (Sum.inr e₂) ∧
      b.1 ∈ H.inc e₂.1 ∧ v₀ ≠ v₂ ∧ v₀ ≠ b ∧ v₂ ≠ b ∧
      ¬(correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₂) := by
  have h2 := eulerFamily_two_le_ncard_neighborSet_inl hH hnot F v₀
  obtain ⟨x₁, hx₁⟩ := eulerFamily_not_isolated hH hnot F (Sum.inl v₀)
  have hx₂_ex : ∃ x₂ ∈ (correspondingGraph H F).neighborSet (Sum.inl v₀), x₂ ≠ x₁ := by
    by_contra hnone
    push Not at hnone
    have hsub : (correspondingGraph H F).neighborSet (Sum.inl v₀) ⊆ {x₁} := fun y hy ↦ hnone y hy
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨x₂, hx₂, hx21⟩ := hx₂_ex
  rcases x₁ with w₁ | e₁
  · exact False.elim (not_correspondingGraph_adj_inl_inl H F v₀ w₁ hx₁)
  · rcases x₂ with w₂ | e₂
    · exact False.elim (not_correspondingGraph_adj_inl_inl H F v₀ w₂ hx₂)
    · have he12 : e₁ ≠ e₂ := fun h ↦ hx21 (congrArg Sum.inr h.symm)
      obtain ⟨v₁, a, hv11, ha1, hv01, hv0a, hv1a, hna1⟩ :=
        exists_pair_at_edge_of_adj hH F v₀ e₁ hx₁
      obtain ⟨v₂, b, hv22, hb2, hv02, hv0b, hv2b, hnb2⟩ :=
        exists_pair_at_edge_of_adj hH F v₀ e₂ hx₂
      exact ⟨e₁, e₂, v₁, a, v₂, b, he12, hx₁, hv11, ha1, hv01, hv0a, hv1a, hna1,
        hx₂, hv22, hb2, hv02, hv0b, hv2b, hnb2⟩

end SetupTuple

section OrderSevenSetupLemmas

variable {V E : Type*}

/-- **Lemma `lem:order7setup` (Part 1).** Under the setup assumptions at `v₀`, `a ≠ b`. -/
theorem order7setup_ne {H : MultiHypergraph V E}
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
    a ≠ b := by
  intro hab
  subst hab
  have hna1 : ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁) :=
    not_adj_of_two_adj hv01 hv0a hv1a hv0e1 hv1e1
  have hna2 : ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₂) :=
    not_adj_of_two_adj hv02 hv0b hv2b hv0e2 hv2e2
  have hv0_inc1 := mem_inc_of_correspondingGraph_adj hv0e1
  have hv0_inc2 := mem_inc_of_correspondingGraph_adj hv0e2
  let vs : Fin 2 → H.verts := vec2 v₀ a
  let es : Fin 2 → H.edges := vec2 e₁ e₂
  have hvs_inj : Function.Injective vs := fin2_inj hv0a
  have hes_inj : Function.Injective es := fin2_inj he12
  have hinc1 : ∀ i : Fin 2, (vs i).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hv0_inc1
    · exact hb2
  have hinc2 : ∀ i : Fin 2,
      (vs ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2]
    · exact ha1
    · exact hv0_inc2
  have hk2 : (2 : ℕ) ≤ 2 := le_rfl
  let c := bipartiteCycle hk2 vs es hinc1 hinc2
  have hc_int : IsInterchangingCycle H (correspondingGraph H F) c := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk2 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> dsimp only [vs, es, vec2]
    · exact Or.inl ⟨hv0e1, hna1⟩
    · exact Or.inr ⟨hv0e2, hna2⟩
  have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
    (G' := correspondingGraph H F) hk2 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0e2
  exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hc_int hlt

private lemma order7setup_base_facts {H : MultiHypergraph V E}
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
      ¬(correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e₁) ∧
      ¬(correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₂) ∧
      v₀.1 ∈ H.inc e₁.1 ∧ v₁.1 ∈ H.inc e₁.1 ∧
      v₀.1 ∈ H.inc e₂.1 ∧ v₂.1 ∈ H.inc e₂.1 :=
  ⟨order7setup_ne hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b,
    not_adj_of_two_adj hv01 hv0a hv1a hv0e1 hv1e1,
    not_adj_of_two_adj hv02 hv0b hv2b hv0e2 hv2e2,
    mem_inc_of_correspondingGraph_adj hv0e1,
    mem_inc_of_correspondingGraph_adj hv1e1,
    mem_inc_of_correspondingGraph_adj hv0e2,
    mem_inc_of_correspondingGraph_adj hv2e2⟩

/-- **Lemma `lem:order7setup` (Part 2).** Any edge `e ∉ {e₁, e₂}` containing `a` and `b` is
adjacent to both `a` and `b` in `G_F`. -/
theorem order7setup_adj_of_mem {H : MultiHypergraph V E}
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
    {e : H.edges} (he1 : e ≠ e₁) (he2 : e ≠ e₂) (hae : a.1 ∈ H.inc e.1) (hbe : b.1 ∈ H.inc e.1) :
    (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e) ∧
      (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e) := by
  obtain ⟨hab, hna1, hnb2, hv0_inc1, _, hv0_inc2, _⟩ := order7setup_base_facts hH
    hnot F hF hmin he12 hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  by_contra hnot_both
  have hxor_e : Xor ((correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e))
      ((correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e)) := by
    by_cases ha_adj : (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e)
    · exact Or.inl ⟨ha_adj, fun hb_adj ↦ hnot_both ⟨ha_adj, hb_adj⟩⟩
    · exact Or.inr ⟨hG.adj_inr_of_not_adj hH.isUniform e hae hbe hab ha_adj, ha_adj⟩
  let vs : Fin 3 → H.verts := vec3 v₀ a b
  let es : Fin 3 → H.edges := vec3 e₁ e e₂
  have hvs_inj : Function.Injective vs := fin3_inj hv0a hv0b hab
  have hes_inj : Function.Injective es := fin3_inj he1.symm he12 he2
  have hinc1 : ∀ i : Fin 3, (vs i).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hv0_inc1
    · exact hae
    · exact hb2
  have hinc2 : ∀ i : Fin 3,
      (vs ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp only [vs, es, vec3]
    · exact ha1
    · exact hbe
    · exact hv0_inc2
  have hk3 : (2 : ℕ) ≤ 3 := by omega
  let c := bipartiteCycle hk3 vs es hinc1 hinc2
  have hc_int : IsInterchangingCycle H (correspondingGraph H F) c := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp only [vs, es, vec3]
    · exact Or.inl ⟨hv0e1, hna1⟩
    · exact hxor_e
    · exact Or.inr ⟨hv0e2, hnb2⟩
  have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
    (G' := correspondingGraph H F) hk3 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0e2
  exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hc_int hlt

private lemma order7setup_reachable_ab_aux {H : MultiHypergraph V E}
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
    (hb1 : b.1 ∈ H.inc e₁.1)
    (hnot_ab : ¬(correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl b)) :
    False := by
  obtain ⟨hab, hna1, hnb2, hv0_inc1, hv1_inc1, hv0_inc2, hv2_inc2⟩ := order7setup_base_facts hH
    hnot F hF hmin he12 hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  have hv1_eq_b : v₁ = b := by
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hb1 with h | h | h
    · exact False.elim (hv0b h.symm)
    · exact h.symm
    · exact False.elim (hab h.symm)
  have hbe1 : (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e₁) := hv1_eq_b ▸ hv1e1
  have hreach_v0b : (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl b) :=
    hv0e1.reachable.trans hbe1.symm.reachable
  have hreach_v0v2 : (correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl v₂) :=
    hv0e2.reachable.trans hv2e2.symm.reachable
  have hnot_av2 : ¬(correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl v₂) := fun h ↦
    hnot_ab (h.trans (hreach_v0v2.symm.trans hreach_v0b))
  have hav2 : a ≠ v₂ := fun h ↦ hnot_av2 (h ▸ Reachable.rfl)
  obtain ⟨e₃, ha3, hv23⟩ := exists_edge_pair_verts hH hav2
  have he31 : e₃ ≠ e₁ := by
    intro hEq
    have hv2_1 : v₂.1 ∈ H.inc e₁.1 := hEq ▸ hv23
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hv2_1 with h | h | h
    · exact hv02 h.symm
    · exact hv2b (h.trans hv1_eq_b)
    · exact hav2 h.symm
  have he32 : e₃ ≠ e₂ := by
    intro hEq
    have ha_2 : a.1 ∈ H.inc e₂.1 := hEq ▸ ha3
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 ha_2 with h | h | h
    · exact hv0a h.symm
    · exact hav2 h
    · exact hab h
  let vs₁ : Fin 3 → H.verts := vec3 a b v₂
  let es₁ : Fin 3 → H.edges := vec3 e₁ e₂ e₃
  have hvs1_inj : Function.Injective vs₁ := fin3_inj hab hav2 hv2b.symm
  have hes1_inj : Function.Injective es₁ := fin3_inj he12 he31.symm he32.symm
  have hinc1_1 : ∀ i : Fin 3, (vs₁ i).1 ∈ H.inc (es₁ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ha1
    · exact hb2
    · exact hv23
  have hinc2_1 : ∀ i : Fin 3,
      (vs₁ ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es₁ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs₁, es₁, vec3]
    · exact hb1
    · exact hv2_inc2
    · exact ha3
  have hk3 : (2 : ℕ) ≤ 3 := by omega
  let C₁ := bipartiteCycle hk3 vs₁ es₁ hinc1_1 hinc2_1
  have hC1_int : IsInterchangingCycle H (correspondingGraph H F) C₁ := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs₁ es₁ hvs1_inj hes1_inj hinc1_1 hinc2_1]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs₁, es₁, vec3]
    · exact Or.inr ⟨hbe1, hna1⟩
    · exact Or.inr ⟨hv2e2, hnb2⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hv23 ha3 (fun h ↦ hnot_av2 h.symm)
  obtain ⟨F', hGF', hF'⟩ := exists_minimumEulerFamily_graphSymmDiff hH hnot F hF hC1_int
  let G_F := correspondingGraph H F
  let G_F' := correspondingGraph H F'
  have hv0_not_C1 : Sum.inl v₀ ∉ C₁.support := by
    rw [mem_bipartiteCycle_support_inl_iff]
    rintro ⟨⟨i, hi⟩, hEq⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs₁, vec3] at hEq
    · exact hv0a hEq.symm
    · exact hv0b hEq.symm
    · exact hv02 hEq.symm
  have hmin' : ∀ F'' : EulerFamily H, IsMinimumEulerFamily H F'' →
      (G_F'.neighborSet (Sum.inl v₀)).ncard ≤
        ((correspondingGraph H F'').neighborSet (Sum.inl v₀)).ncard := by
    intro F'' hF''
    have hdeg_eq := ncard_neighborSet_graphSymmDiff_eq_of_notMem (G' := G_F) C₁
      (isInterchangingCycle_iff.mp hC1_int).1 hv0_not_C1
    change (G_F'.neighborSet (Sum.inl v₀)).ncard ≤ _
    rw [show G_F' = graphSymmDiff G_F (walkGraph C₁) from hGF', hdeg_eq]
    exact hmin F'' hF''
  have hGF'v0e1 : G_F'.Adj (Sum.inl v₀) (Sum.inr e₁) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    refine Or.inl ⟨hv0e1, fun hc ↦ hv0_not_C1 ?_⟩
    exact Walk.fst_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp hc)
  have hGF'ae1 : G_F'.Adj (Sum.inl a) (Sum.inr e₁) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    refine Or.inr ⟨?_, hna1⟩
    rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    exact ⟨0, Or.inl rfl⟩
  have hGF'v0e2 : G_F'.Adj (Sum.inl v₀) (Sum.inr e₂) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    refine Or.inl ⟨hv0e2, fun hc ↦ hv0_not_C1 ?_⟩
    exact Walk.fst_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp hc)
  have hGF'be2 : G_F'.Adj (Sum.inl b) (Sum.inr e₂) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    refine Or.inr ⟨?_, hnb2⟩
    rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
    exact ⟨1, Or.inl rfl⟩
  have hGF'_v0a : G_F'.Reachable (Sum.inl v₀) (Sum.inl a) :=
    hGF'v0e1.reachable.trans hGF'ae1.symm.reachable
  have hGF'_v0b : G_F'.Reachable (Sum.inl v₀) (Sum.inl b) :=
    hGF'v0e2.reachable.trans hGF'be2.symm.reachable
  have hnot_v0v2 : ¬G_F'.Reachable (Sum.inl v₀) (Sum.inl v₂) := by
    intro hv0v2
    have hGF'_e3 : G_F'.Reachable (Sum.inl v₀) (Sum.inr e₃) := by
      rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hv23 ha3
          (fun h ↦ hnot_av2 h.symm) with ⟨hv2_3, hna_3⟩ | ⟨ha_3, hnv2_3⟩
      · have hadj : G_F'.Adj (Sum.inl a) (Sum.inr e₃) := by
          rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
          refine Or.inr ⟨?_, hna_3⟩
          rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
          exact ⟨2, Or.inr (Sym2.eq_swap)⟩
        exact hGF'_v0a.trans hadj.reachable
      · have hadj : G_F'.Adj (Sum.inl v₂) (Sum.inr e₃) := by
          rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
          refine Or.inr ⟨?_, hnv2_3⟩
          rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
          exact ⟨2, Or.inl rfl⟩
        exact hv0v2.trans hadj.reachable
    have hC1_reach : ∀ z ∈ C₁.support, G_F'.Reachable (Sum.inl v₀) z := by
      intro z hz
      have hsup : z ∈ ((List.finRange 3).flatMap fun j ↦ [Sum.inl (vs₁ j), Sum.inr (es₁ j)]) ++
          [Sum.inl (vs₁ ⟨0, by omega⟩)] := by
        rwa [← bipartiteCycle_support hk3 vs₁ es₁ hinc1_1 hinc2_1]
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hsup
      rcases hsup with ⟨⟨i, hi⟩, hEq | hEq⟩ | rfl
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rw [hEq]
        · exact hGF'_v0a
        · exact hGF'_v0b
        · exact hv0v2
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rw [hEq]
        · exact hGF'v0e1.reachable
        · exact hGF'v0e2.reachable
        · exact hGF'_e3
      · exact hGF'_v0a
    have hGF_to_GF' : ∀ {x y : H.verts ⊕ H.edges}, y ∈ C₁.support →
        G_F.Reachable x y → G_F'.Reachable (Sum.inl v₀) x := by
      intro x y hy hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact hC1_reach _ hy
      | @cons p q z hadj rest ih =>
        by_cases hp : p ∈ C₁.support
        · exact hC1_reach p hp
        · have hadj' : G_F'.Adj p q := by
            rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
            exact Or.inl ⟨hadj, fun hc ↦
              hp (Walk.fst_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp hc))⟩
          exact (ih hy).trans hadj'.symm.reachable
    have hall_reach : ∀ x : H.verts ⊕ H.edges, G_F'.Reachable (Sum.inl v₀) x := by
      intro x
      rcases reachable_or_of_not_reachable hH hnot F hnot_av2 x with hxa | hxv2
      · exact hGF_to_GF' (by rw [mem_bipartiteCycle_support_inl_iff]; exact ⟨0, rfl⟩) hxa
      · exact hGF_to_GF' (by rw [mem_bipartiteCycle_support_inl_iff]; exact ⟨2, rfl⟩) hxv2
    have hsub : Subsingleton G_F'.ConnectedComponent :=
      ⟨fun A B ↦ by
        obtain ⟨x, rfl⟩ := A.exists_rep
        obtain ⟨y, rfl⟩ := B.exists_rep
        exact ConnectedComponent.eq.mpr ((hall_reach x).symm.trans (hall_reach y))⟩
    have hcard := eulerFamily_ncard_connectedComponent_eq_two hH hnot F'
    have hle1 : Nat.card (correspondingGraph H F').ConnectedComponent ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hnot_bv2 : ¬G_F'.Reachable (Sum.inl b) (Sum.inl v₂) := fun h ↦
    hnot_v0v2 (hGF'_v0b.trans h)
  obtain ⟨u_a, hu_a⟩ := eulerFamily_not_isolated hH hnot F (Sum.inl a)
  have hex_c : ∃ c : H.verts, c ≠ a ∧ G_F.Reachable (Sum.inl a) (Sum.inl c) := by
    rcases u_a with wa | ea
    · exact False.elim (not_correspondingGraph_adj_inl_inl H F a wa hu_a)
    · obtain ⟨w₁, w₂, hw12, hw1, hw2, huniv⟩ := hG.exists_two_adj_inr ea
      rcases huniv a hu_a with rfl | rfl
      · exact ⟨w₂, hw12.symm, hu_a.reachable.trans hw2.symm.reachable⟩
      · exact ⟨w₁, hw12, hu_a.reachable.trans hw1.symm.reachable⟩
  obtain ⟨c, hca, hreach_ac⟩ := hex_c
  have hnot_c3 : c.1 ∉ H.inc e₃.1 := by
    intro hc3
    have hnot_cv2 : ¬G_F.Reachable (Sum.inl c) (Sum.inl v₂) := fun h ↦
      hnot_av2 (hreach_ac.trans h)
    have hcv2 : c ≠ v₂ := fun h ↦ hnot_cv2 (h ▸ Reachable.rfl)
    have hnv2_3 : ¬G_F.Adj (Sum.inl v₂) (Sum.inr e₃) := by
      intro hv2_3
      have hna_3 : ¬G_F.Adj (Sum.inl a) (Sum.inr e₃) := fun h ↦
        hnot_av2 (h.reachable.trans hv2_3.symm.reachable)
      have hnc_3 : ¬G_F.Adj (Sum.inl c) (Sum.inr e₃) := fun h ↦
        hnot_cv2 (h.reachable.trans hv2_3.symm.reachable)
      exact hnc_3 (hG.adj_inr_of_not_adj hH.isUniform e₃ ha3 hc3 hca.symm hna_3)
    have hc_3 : G_F.Adj (Sum.inl c) (Sum.inr e₃) :=
      hG.adj_inr_of_not_adj hH.isUniform e₃ hv23 hc3 hcv2.symm hnv2_3
    have hc_not_C1 : Sum.inl c ∉ C₁.support := by
      rw [mem_bipartiteCycle_support_inl_iff]
      rintro ⟨⟨i, hi⟩, hEq⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hca hEq.symm
      · exact hnot_ab (hreach_ac.trans (hEq ▸ Reachable.rfl))
      · exact hcv2 hEq.symm
    have hGF'_v2e3 : G_F'.Adj (Sum.inl v₂) (Sum.inr e₃) := by
      rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
      refine Or.inr ⟨?_, hnv2_3⟩
      rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
      exact ⟨2, Or.inl rfl⟩
    have hGF'_ce3 : G_F'.Adj (Sum.inl c) (Sum.inr e₃) := by
      rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
      refine Or.inl ⟨hc_3, fun hc ↦ hc_not_C1 ?_⟩
      exact Walk.fst_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp hc)
    have hdel_ac : (G_F.deleteEdges {s(Sum.inl a, Sum.inr e₃)}).Reachable
        (Sum.inl a) (Sum.inl c) :=
      (hG.reachable_deleteEdges_singleton _ _ _).mpr hreach_ac
    obtain ⟨w⟩ := hdel_ac
    have hGF'_ac : G_F'.Reachable (Sum.inl a) (Sum.inl c) := by
      have hwalk : ∀ {x y : H.verts ⊕ H.edges}
          (q : (G_F.deleteEdges {s(Sum.inl a, Sum.inr e₃)}).Walk x y),
          y = Sum.inl c → G_F.Reachable (Sum.inl a) x → G_F'.Reachable x (Sum.inl c) := by
        intro x y q
        induction q with
        | nil =>
          rintro rfl _
          rfl
        | @cons p r z hadj rest ih =>
          intro hy hax
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          have har : G_F.Reachable (Sum.inl a) r := hax.trans hadj.1.reachable
          have hnot_C1 : ¬(walkGraph C₁).Adj p r := by
            rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
            rintro ⟨⟨i, hi⟩, hEq | hEq⟩
            · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
                dsimp only [vs₁, es₁, vec3] at hEq <;>
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hna1 hadj.1
              · exact hna1 hadj.1.symm
              · exact hnot_ab hax
              · exact hnot_ab har
              · exact hnot_av2 hax
              · exact hnot_av2 har
            · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
                dsimp only [vs₁, es₁, vec3] at hEq <;>
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot_ab har
              · exact hnot_ab hax
              · exact hnot_av2 har
              · exact hnot_av2 hax
              · exact hadj.2 Sym2.eq_swap
              · exact hadj.2 rfl
          have hadj' : G_F'.Adj p r := by
            rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
            exact Or.inl ⟨hadj.1, hnot_C1⟩
          exact hadj'.reachable.trans (ih hy har)
      exact hwalk w rfl Reachable.rfl
    exact hnot_v0v2 (hGF'_v0a.trans (hGF'_ac.trans
      (hGF'_ce3.reachable.trans hGF'_v2e3.symm.reachable)))
  have hnot_cb : ¬G_F.Reachable (Sum.inl c) (Sum.inl b) := fun h ↦
    hnot_ab (hreach_ac.trans h)
  have hnot_cv0 : ¬G_F.Reachable (Sum.inl c) (Sum.inl v₀) := fun h ↦
    hnot_cb (h.trans hreach_v0b)
  have hnot_cv2 : ¬G_F.Reachable (Sum.inl c) (Sum.inl v₂) := fun h ↦
    hnot_av2 (hreach_ac.trans h)
  have hcb : c ≠ b := fun h ↦ hnot_cb (h ▸ Reachable.rfl)
  have hcv0 : c ≠ v₀ := fun h ↦ hnot_cv0 (h ▸ Reachable.rfl)
  have hcv2 : c ≠ v₂ := fun h ↦ hnot_cv2 (h ▸ Reachable.rfl)
  obtain ⟨e₄, hb4, hc4⟩ := exists_edge_pair_verts hH hcb.symm
  obtain ⟨e₅, hv25, hc5⟩ := exists_edge_pair_verts hH hcv2.symm
  have he41 : e₄ ≠ e₁ := fun h ↦ by
    have hc1 : c.1 ∈ H.inc e₁.1 := h ▸ hc4
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hc1 with h | h | h
    · exact hcv0 h
    · exact hcb (h.trans hv1_eq_b)
    · exact hca h
  have he42 : e₄ ≠ e₂ := fun h ↦ by
    have hc2 : c.1 ∈ H.inc e₂.1 := h ▸ hc4
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 hc2 with h | h | h
    · exact hcv0 h
    · exact hcv2 h
    · exact hcb h
  have he43 : e₄ ≠ e₃ := fun h ↦ hnot_c3 (h ▸ hc4)
  have he51 : e₅ ≠ e₁ := fun h ↦ by
    have hc1 : c.1 ∈ H.inc e₁.1 := h ▸ hc5
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hc1 with h | h | h
    · exact hcv0 h
    · exact hcb (h.trans hv1_eq_b)
    · exact hca h
  have he52 : e₅ ≠ e₂ := fun h ↦ by
    have hc2 : c.1 ∈ H.inc e₂.1 := h ▸ hc5
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 hc2 with h | h | h
    · exact hcv0 h
    · exact hcv2 h
    · exact hcb h
  have he53 : e₅ ≠ e₃ := fun h ↦ hnot_c3 (h ▸ hc5)
  have hGF'_adj_e4 : ∀ x : H.verts, G_F'.Adj (Sum.inl x) (Sum.inr e₄) ↔
      G_F.Adj (Sum.inl x) (Sum.inr e₄) := by
    intro x
    have hne4 : Sum.inr e₄ ∉ C₁.support := by
      rw [mem_bipartiteCycle_support_inr_iff]
      rintro ⟨⟨i, hi⟩, hEq⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact he41 hEq.symm
      · exact he42 hEq.symm
      · exact he43 hEq.symm
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    have hnot_c : ¬(walkGraph C₁).Adj (Sum.inl x) (Sum.inr e₄) := fun h ↦
      hne4 (Walk.snd_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp h))
    exact ⟨fun h ↦ h.elim And.left fun ⟨hc, _⟩ ↦ (hnot_c hc).elim, fun h ↦ Or.inl ⟨h, hnot_c⟩⟩
  have hGF'_adj_e5 : ∀ x : H.verts, G_F'.Adj (Sum.inl x) (Sum.inr e₅) ↔
      G_F.Adj (Sum.inl x) (Sum.inr e₅) := by
    intro x
    have hne5 : Sum.inr e₅ ∉ C₁.support := by
      rw [mem_bipartiteCycle_support_inr_iff]
      rintro ⟨⟨i, hi⟩, hEq⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact he51 hEq.symm
      · exact he52 hEq.symm
      · exact he53 hEq.symm
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    have hnot_c : ¬(walkGraph C₁).Adj (Sum.inl x) (Sum.inr e₅) := fun h ↦
      hne5 (Walk.snd_mem_support_of_mem_edges C₁ ((walkGraph_adj C₁).mp h))
    exact ⟨fun h ↦ h.elim And.left fun ⟨hc, _⟩ ↦ (hnot_c hc).elim, fun h ↦ Or.inl ⟨h, hnot_c⟩⟩
  have he45 : e₄ ≠ e₅ := by
    intro hEq
    subst hEq
    have hbe4 : G_F.Adj (Sum.inl b) (Sum.inr e₄) ∨ G_F.Adj (Sum.inl v₂) (Sum.inr e₄) := by
      by_cases hb_adj : G_F.Adj (Sum.inl b) (Sum.inr e₄)
      · exact Or.inl hb_adj
      · exact Or.inr (hG.adj_inr_of_not_adj hH.isUniform e₄ hb4 hv25 hv2b.symm hb_adj)
    have hboth : G_F.Adj (Sum.inl b) (Sum.inr e₄) ∧ G_F.Adj (Sum.inl v₂) (Sum.inr e₄) := by
      have hnc4 : ¬G_F.Adj (Sum.inl c) (Sum.inr e₄) := by
        rcases hbe4 with hb_adj | hv2_adj
        · exact fun hc_adj ↦ hnot_cb (hc_adj.reachable.trans hb_adj.symm.reachable)
        · exact fun hc_adj ↦ hnot_cv2 (hc_adj.reachable.trans hv2_adj.symm.reachable)
      exact ⟨hG.adj_inr_of_not_adj hH.isUniform e₄ hc4 hb4 hcb hnc4,
        hG.adj_inr_of_not_adj hH.isUniform e₄ hc4 hv25 hcv2 hnc4⟩
    have hb4' := (hGF'_adj_e4 b).mpr hboth.1
    have hv24' := (hGF'_adj_e4 v₂).mpr hboth.2
    exact hnot_bv2 (hb4'.reachable.trans hv24'.symm.reachable)
  let vs₂ : Fin 4 → H.verts := vec4 v₀ b c v₂
  let es₂ : Fin 4 → H.edges := vec4 e₁ e₄ e₅ e₂
  have hvs2_inj : Function.Injective vs₂ :=
    fin4_inj hv0b hcv0.symm hv02 hcb.symm hv2b.symm hcv2
  have hes2_inj : Function.Injective es₂ :=
    fin4_inj he41.symm he51.symm he12 he45 he42 he52
  have hinc1_2 : ∀ i : Fin 4, (vs₂ i).1 ∈ H.inc (es₂ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact hv0_inc1
    · exact hb4
    · exact hc5
    · exact hv2_inc2
  have hinc2_2 : ∀ i : Fin 4,
      (vs₂ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es₂ i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₂, es₂, vec4]
    · exact hb1
    · exact hc4
    · exact hv25
    · exact hv0_inc2
  have hk4 : (2 : ℕ) ≤ 4 := by omega
  let C₂ := bipartiteCycle hk4 vs₂ es₂ hinc1_2 hinc2_2
  have hGF'_be1 : ¬G_F'.Adj (Sum.inl b) (Sum.inr e₁) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    have hc1 : (walkGraph C₁).Adj (Sum.inl b) (Sum.inr e₁) := by
      rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
      dsimp only [vs₁, es₁, vec3]
      exact ⟨0, Or.inr Sym2.eq_swap⟩
    intro h
    rcases h with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hc1
    · exact hn hbe1
  have hGF'_v2e2 : ¬G_F'.Adj (Sum.inl v₂) (Sum.inr e₂) := by
    rw [show G_F' = correspondingGraph H F' from rfl, hGF', graphSymmDiff_adj]
    have hc1 : (walkGraph C₁).Adj (Sum.inl v₂) (Sum.inr e₂) := by
      rw [walkGraph_adj, Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
      dsimp only [vs₁, es₁, vec3]
      exact ⟨1, Or.inr Sym2.eq_swap⟩
    intro h
    rcases h with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hc1
    · exact hn hv2e2
  have hC2_int : IsInterchangingCycle H G_F' C₂ := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk4 vs₂ es₂ hvs2_inj hes2_inj hinc1_2 hinc2_2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [vs₂, es₂, vec4]
    · exact Or.inl ⟨hGF'v0e1, hGF'_be1⟩
    · rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₄ hb4 hc4
          (fun h ↦ hnot_cb h.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hGF'_adj_e4 b).mpr h1, fun h ↦ h2 ((hGF'_adj_e4 c).mp h)⟩
      · exact Or.inr ⟨(hGF'_adj_e4 c).mpr h1, fun h ↦ h2 ((hGF'_adj_e4 b).mp h)⟩
    · rcases hG.adj_xor_adj_of_not_reachable hH.isUniform e₅ hc5 hv25 hnot_cv2 with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hGF'_adj_e5 c).mpr h1, fun h ↦ h2 ((hGF'_adj_e5 v₂).mp h)⟩
      · exact Or.inr ⟨(hGF'_adj_e5 v₂).mpr h1, fun h ↦ h2 ((hGF'_adj_e5 c).mp h)⟩
    · exact Or.inr ⟨hGF'v0e2, hGF'_v2e2⟩
  have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
    (G' := G_F') hk4 vs₂ es₂ hvs2_inj hes2_inj hinc1_2 hinc2_2 hGF'v0e1 hGF'v0e2
  exact not_isInterchangingCycle_ncard_lt hH hnot F' hF' hmin' hC2_int hlt

/-- **Lemma `lem:order7setup` (Part 3).** Under the setup assumptions at `v₀`, `a` and `b` are
connected in `G_F`. -/
theorem order7setup_reachable_ab {H : MultiHypergraph V E}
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
    (correspondingGraph H F).Reachable (Sum.inl a) (Sum.inl b) := by
  by_contra hnot_ab
  have hab : a ≠ b := order7setup_ne hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  obtain ⟨e, hae, hbe⟩ := exists_edge_pair_verts hH hab
  have hnot_both : ¬((correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e) ∧
      (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e)) := fun ⟨ha_adj, hb_adj⟩ ↦
    hnot_ab (ha_adj.reachable.trans hb_adj.symm.reachable)
  by_cases he1 : e = e₁
  · exact order7setup_reachable_ab_aux hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b (he1 ▸ hbe) hnot_ab
  · by_cases he2 : e = e₂
    · exact order7setup_reachable_ab_aux hH hnot F hF hmin he12.symm
        hv0e2 hv2e2 hb2 hv02 hv0b hv2b hv0e1 hv1e1 ha1 hv01 hv0a hv1a
        (he2 ▸ hae) (fun h ↦ hnot_ab h.symm)
    · exact hnot_both (order7setup_adj_of_mem hH hnot F hF hmin he12
        hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b he1 he2 hae hbe)

/-- **Lemma `lem:order7setup` (Part 4).** Any vertex `x ∉ {v₀, v₁, v₂}` disconnected from `a`
and `b` in `G_F` lies in an edge `e_x = {a, b, x}` with `a e_x, b e_x ∈ G_F` and
`x e_x ∉ G_F`, and every edge containing `x` and either `a` or `b` contains all three. -/
theorem order7setup_edge_abx {H : MultiHypergraph V E}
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
    {x : H.verts} (hx0 : x ≠ v₀) (hx1 : x ≠ v₁) (hx2 : x ≠ v₂)
    (hxa : ¬(correspondingGraph H F).Reachable (Sum.inl x) (Sum.inl a))
    (hxb : ¬(correspondingGraph H F).Reachable (Sum.inl x) (Sum.inl b)) :
    ∃ e_x : H.edges, e_x ≠ e₁ ∧ e_x ≠ e₂ ∧
      a.1 ∈ H.inc e_x.1 ∧ b.1 ∈ H.inc e_x.1 ∧ x.1 ∈ H.inc e_x.1 ∧
      ¬(correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e_x) ∧
      (correspondingGraph H F).Adj (Sum.inl a) (Sum.inr e_x) ∧
      (correspondingGraph H F).Adj (Sum.inl b) (Sum.inr e_x) ∧
      ∀ e : H.edges, ((a.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1) ∨
        (b.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1)) →
        a.1 ∈ H.inc e.1 ∧ b.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1 := by
  obtain ⟨hab, hna1, hnb2, hv0_inc1, hv1_inc1, hv0_inc2, hv2_inc2⟩ := order7setup_base_facts hH
    hnot F hF hmin he12 hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  have hax : a ≠ x := fun h ↦ hxa (h ▸ Reachable.rfl)
  have hbx : b ≠ x := fun h ↦ hxb (h ▸ Reachable.rfl)
  have hnot_x_e1 : x.1 ∉ H.inc e₁.1 := by
    intro hx_inc
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hx_inc with h | h | h
    · exact hx0 h
    · exact hx1 h
    · exact hax h.symm
  have hnot_x_e2 : x.1 ∉ H.inc e₂.1 := by
    intro hx_inc
    rcases mem_inc_eq_triple hH hv02 hv0b hv2b hv0_inc2 hv2_inc2 hb2 hx_inc with h | h | h
    · exact hx0 h
    · exact hx2 h
    · exact hbx h.symm
  have hcontra : ∀ e e' : H.edges, e ≠ e' →
      a.1 ∈ H.inc e.1 → x.1 ∈ H.inc e.1 → b.1 ∈ H.inc e'.1 → x.1 ∈ H.inc e'.1 → False := by
    intro e e' hee' hae hxe hbe' hxe'
    have he1 : e ≠ e₁ := fun h ↦ hnot_x_e1 (h ▸ hxe)
    have he2 : e ≠ e₂ := fun h ↦ hnot_x_e2 (h ▸ hxe)
    have he'1 : e' ≠ e₁ := fun h ↦ hnot_x_e1 (h ▸ hxe')
    have he'2 : e' ≠ e₂ := fun h ↦ hnot_x_e2 (h ▸ hxe')
    let vs : Fin 4 → H.verts := vec4 v₀ a x b
    let es : Fin 4 → H.edges := vec4 e₁ e e' e₂
    have hvs_inj : Function.Injective vs :=
      fin4_inj hv0a hx0.symm hv0b hax hab hbx.symm
    have hes_inj : Function.Injective es :=
      fin4_inj he1.symm he'1.symm he12 hee' he2 he'2
    have hinc1 : ∀ i : Fin 4, (vs i).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact hv0_inc1
      · exact hae
      · exact hxe'
      · exact hb2
    have hinc2 : ∀ i : Fin 4,
        (vs ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [vs, es, vec4]
      · exact ha1
      · exact hxe
      · exact hbe'
      · exact hv0_inc2
    have hk4 : (2 : ℕ) ≤ 4 := by omega
    let c := bipartiteCycle hk4 vs es hinc1 hinc2
    have hc_int : IsInterchangingCycle H (correspondingGraph H F) c := by
      rw [isInterchangingCycle_bipartiteCycle_iff hk4 vs es hvs_inj hes_inj hinc1 hinc2]
      rintro ⟨i, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        dsimp only [vs, es, vec4]
      · exact Or.inl ⟨hv0e1, hna1⟩
      · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e hae hxe (fun h ↦ hxa h.symm)
      · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e' hxe' hbe' hxb
      · exact Or.inr ⟨hv0e2, hnb2⟩
    have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
      (G' := correspondingGraph H F) hk4 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0e2
    exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hc_int hlt
  have hall_e : ∀ e : H.edges, ((a.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1) ∨
      (b.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1)) →
      a.1 ∈ H.inc e.1 ∧ b.1 ∈ H.inc e.1 ∧ x.1 ∈ H.inc e.1 := by
    rintro e (⟨hae, hxe⟩ | ⟨hbe, hxe⟩)
    · refine ⟨hae, ?_, hxe⟩
      by_contra hnb
      obtain ⟨e', hbe', hxe'⟩ := exists_edge_pair_verts hH hbx
      exact hcontra e e' (fun h ↦ hnb (h ▸ hbe')) hae hxe hbe' hxe'
    · refine ⟨?_, hbe, hxe⟩
      by_contra hna
      obtain ⟨e', hae', hxe'⟩ := exists_edge_pair_verts hH hax
      exact hcontra e' e (fun h ↦ hna (h ▸ hae')) hae' hxe' hbe hxe
  obtain ⟨e_x, hax_ex, hxx_ex⟩ := exists_edge_pair_verts hH hax
  obtain ⟨ha_ex, hb_ex, hx_ex⟩ := hall_e e_x (Or.inl ⟨hax_ex, hxx_ex⟩)
  have hex1 : e_x ≠ e₁ := fun h ↦ hnot_x_e1 (h ▸ hx_ex)
  have hex2 : e_x ≠ e₂ := fun h ↦ hnot_x_e2 (h ▸ hx_ex)
  obtain ⟨hadj_a, hadj_b⟩ := order7setup_adj_of_mem hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b hex1 hex2 ha_ex hb_ex
  have hadj_nx : ¬(correspondingGraph H F).Adj (Sum.inl x) (Sum.inr e_x) :=
    not_adj_of_two_adj hab hax hbx hadj_a hadj_b
  exact ⟨e_x, hex1, hex2, ha_ex, hb_ex, hx_ex, hadj_nx, hadj_a, hadj_b, hall_e⟩

/-- **Lemma `lem:order7setup` (Part 5).** Under the setup assumptions at `v₀`, neither `a` nor
`b` is connected to `v₀` in `G_F`. -/
theorem order7setup_not_reachable_v₀ {H : MultiHypergraph V E}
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
    ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a) ∧
      ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl b) := by
  have hreach_ab := order7setup_reachable_ab hH hnot F hF hmin he12
    hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  suffices h : ¬(correspondingGraph H F).Reachable (Sum.inl v₀) (Sum.inl a) by
    exact ⟨h, fun hb ↦ h (hb.trans hreach_ab.symm)⟩
  intro hv0a_reach
  let G_F := correspondingGraph H F
  have hG := isEulerIncidenceSubgraph_correspondingGraph F
  obtain ⟨hab, hna1, _, hv0_inc1, hv1_inc1, hv0_inc2, hv2_inc2⟩ := order7setup_base_facts hH
    hnot F hF hmin he12 hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
  let C₁ : G_F.ConnectedComponent := G_F.connectedComponentMk (Sum.inl v₀)
  have hcard2 := eulerFamily_ncard_connectedComponent_eq_two hH hnot F
  have hnt_comp : Nontrivial G_F.ConnectedComponent :=
    Finite.one_lt_card_iff_nontrivial.mp (by dsimp [G_F]; rw [hcard2]; decide)
  obtain ⟨C₂, hC21⟩ := exists_ne C₁
  have hC2_nt := eulerFamily_comp_nontrivial hH hnot F C₂
  obtain ⟨p, hpC2, q, hqC2, hpq⟩ := hC2_nt
  have hex_inr : ∃ e₀ : H.edges, Sum.inr e₀ ∈ C₂.supp := by
    obtain ⟨w⟩ := C₂.reachable_of_mem_supp hpC2 hqC2
    cases w with
    | nil => exact False.elim (hpq rfl)
    | @cons _ r _ hadj _ =>
      rcases p with vp | ep
      · rcases r with vr | er
        · exact False.elim (not_correspondingGraph_adj_inl_inl H F vp vr hadj)
        · refine ⟨er, ?_⟩
          rw [ConnectedComponent.mem_supp_iff] at hpC2 ⊢
          exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans hpC2
      · exact ⟨ep, hpC2⟩
  obtain ⟨e₀, he₀C2⟩ := hex_inr
  obtain ⟨c, d, hcd, hce0, hde0, _⟩ := hG.exists_two_adj_inr e₀
  have hcC2 : Sum.inl c ∈ C₂.supp := by
    rw [ConnectedComponent.mem_supp_iff] at he₀C2 ⊢
    dsimp only [G_F] at he₀C2 ⊢
    exact (ConnectedComponent.eq.mpr hce0.reachable).trans he₀C2
  have hdC2 : Sum.inl d ∈ C₂.supp := by
    rw [ConnectedComponent.mem_supp_iff] at he₀C2 ⊢
    dsimp only [G_F] at he₀C2 ⊢
    exact (ConnectedComponent.eq.mpr hde0.reachable).trans he₀C2
  have hv0C1 : Sum.inl v₀ ∈ C₁.supp := rfl
  have hv1C1 : Sum.inl v₁ ∈ C₁.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (hv0e1.reachable.trans hv1e1.symm.reachable)).symm
  have hv2C1 : Sum.inl v₂ ∈ C₁.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (hv0e2.reachable.trans hv2e2.symm.reachable)).symm
  have haC1 : Sum.inl a ∈ C₁.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr hv0a_reach).symm
  have hbC1 : Sum.inl b ∈ C₁.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (hv0a_reach.trans hreach_ab)).symm
  have hdisj_C2_C1 : ∀ {z : H.verts ⊕ H.edges}, z ∈ C₂.supp → z ∈ C₁.supp → False := by
    intro z hz2 hz1
    apply hC21
    rw [← (ConnectedComponent.mem_supp_iff C₂ z).mp hz2,
      ← (ConnectedComponent.mem_supp_iff C₁ z).mp hz1]
  have hnot_C2_C1 : ∀ {x y : H.verts}, Sum.inl x ∈ C₂.supp → Sum.inl y ∈ C₁.supp →
      ¬G_F.Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y hx hy hr
    apply hC21
    rw [← (ConnectedComponent.mem_supp_iff C₂ (Sum.inl x)).mp hx,
      ← (ConnectedComponent.mem_supp_iff C₁ (Sum.inl y)).mp hy]
    exact ConnectedComponent.eq.mpr hr
  have hc_v0 : c ≠ v₀ := fun h ↦ hnot_C2_C1 hcC2 hv0C1 (h ▸ Reachable.rfl)
  have hc_v1 : c ≠ v₁ := fun h ↦ hnot_C2_C1 hcC2 hv1C1 (h ▸ Reachable.rfl)
  have hc_v2 : c ≠ v₂ := fun h ↦ hnot_C2_C1 hcC2 hv2C1 (h ▸ Reachable.rfl)
  have hca_reach : ¬G_F.Reachable (Sum.inl c) (Sum.inl a) := hnot_C2_C1 hcC2 haC1
  have hcb_reach : ¬G_F.Reachable (Sum.inl c) (Sum.inl b) := hnot_C2_C1 hcC2 hbC1
  have hd_v0 : d ≠ v₀ := fun h ↦ hnot_C2_C1 hdC2 hv0C1 (h ▸ Reachable.rfl)
  have hd_v1 : d ≠ v₁ := fun h ↦ hnot_C2_C1 hdC2 hv1C1 (h ▸ Reachable.rfl)
  have hd_v2 : d ≠ v₂ := fun h ↦ hnot_C2_C1 hdC2 hv2C1 (h ▸ Reachable.rfl)
  have hda_reach : ¬G_F.Reachable (Sum.inl d) (Sum.inl a) := hnot_C2_C1 hdC2 haC1
  have hdb_reach : ¬G_F.Reachable (Sum.inl d) (Sum.inl b) := hnot_C2_C1 hdC2 hbC1
  obtain ⟨e_c, hec1, _, ha_ec, hb_ec, hc_ec, hnc_ec, hadj_a_ec, hadj_b_ec, _⟩ :=
    order7setup_edge_abx hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hc_v0 hc_v1 hc_v2 hca_reach hcb_reach
  obtain ⟨e_d, hed1, _, ha_ed, hb_ed, hd_ed, _, hadj_a_ed, hadj_b_ed, _⟩ :=
    order7setup_edge_abx hH hnot F hF hmin he12
      hv0e1 hv1e1 ha1 hv01 hv0a hv1a hv0e2 hv2e2 hb2 hv02 hv0b hv2b
      hd_v0 hd_v1 hd_v2 hda_reach hdb_reach
  have hca : c ≠ a := fun h ↦ hca_reach (h ▸ Reachable.rfl)
  have hcb : c ≠ b := fun h ↦ hcb_reach (h ▸ Reachable.rfl)
  have hda : d ≠ a := fun h ↦ hda_reach (h ▸ Reachable.rfl)
  have hdb : d ≠ b := fun h ↦ hdb_reach (h ▸ Reachable.rfl)
  have hec_ed : e_c ≠ e_d := by
    intro hEq
    have hd_ec : d.1 ∈ H.inc e_c.1 := hEq ▸ hd_ed
    rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec hd_ec with h | h | h
    · exact hda h
    · exact hdb h
    · exact hcd h.symm
  obtain ⟨e₃, hv0_3, hc_3⟩ := exists_edge_pair_verts hH hc_v0.symm
  have he31 : e₃ ≠ e₁ := fun h ↦ by
    have hc1 : c.1 ∈ H.inc e₁.1 := h ▸ hc_3
    rcases mem_inc_eq_triple hH hv01 hv0a hv1a hv0_inc1 hv1_inc1 ha1 hc1 with h | h | h
    · exact hc_v0 h
    · exact hc_v1 h
    · exact hca h
  have he3_ec : e₃ ≠ e_c := fun h ↦ by
    have hv0_ec : v₀.1 ∈ H.inc e_c.1 := h ▸ hv0_3
    rcases mem_inc_eq_triple hH hab hca.symm hcb.symm ha_ec hb_ec hc_ec hv0_ec with h | h | h
    · exact hv0a h
    · exact hv0b h
    · exact hc_v0 h.symm
  let vs : Fin 3 → H.verts := vec3 v₀ a c
  let es : Fin 3 → H.edges := vec3 e₁ e_c e₃
  have hvs_inj : Function.Injective vs := fin3_inj hv0a hc_v0.symm hca.symm
  have hes_inj : Function.Injective es := fin3_inj hec1.symm he31.symm he3_ec.symm
  have hinc1 : ∀ i : Fin 3, (vs i).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hv0_inc1
    · exact ha_ec
    · exact hc_3
  have hinc2 : ∀ i : Fin 3,
      (vs ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩).1 ∈ H.inc (es i).1 := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs, es, vec3]
    · exact ha1
    · exact hc_ec
    · exact hv0_3
  have hk3 : (2 : ℕ) ≤ 3 := by omega
  let C := bipartiteCycle hk3 vs es hinc1 hinc2
  have hC_int : IsInterchangingCycle H G_F C := by
    rw [isInterchangingCycle_bipartiteCycle_iff hk3 vs es hvs_inj hes_inj hinc1 hinc2]
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      dsimp only [vs, es, vec3]
    · exact Or.inl ⟨hv0e1, hna1⟩
    · exact Or.inl ⟨hadj_a_ec, hnc_ec⟩
    · exact hG.adj_xor_adj_of_not_reachable hH.isUniform e₃ hc_3 hv0_3 (hnot_C2_C1 hcC2 hv0C1)
  have hnv0_e3 : ¬G_F.Adj (Sum.inl v₀) (Sum.inr e₃) := by
    intro hv0_e3
    have hlt := ncard_neighborSet_graphSymmDiff_bipartiteCycle_lt
      (G' := G_F) hk3 vs es hvs_inj hes_inj hinc1 hinc2 hv0e1 hv0_e3
    exact not_isInterchangingCycle_ncard_lt hH hnot F hF hmin hC_int hlt
  have hdel_C1 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₁.supp) ≤ 1 := by
    let e_del₁ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl v₀, Sum.inr e₁)
    let e_del₂ : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl a, Sum.inr e_c)
    have hind_eq : (G_F.deleteEdges C.edgeSet).induce C₁.supp =
        (G_F.deleteEdges ({e_del₁, e_del₂} : Set _)).induce C₁.supp := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hEq ↦ h2 ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hc ↦ h2 ?_⟩⟩
      · rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
        rcases hEq with hEq | hEq <;> rw [hEq]
        · exact ⟨0, Or.inl (by dsimp only [e_del₁, vs, es, vec3])⟩
        · exact ⟨1, Or.inl (by dsimp only [e_del₂, vs, es, vec3])⟩
      · rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
        rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            dsimp only [vs, es, vec3] at hEq
          · exact Or.inl hEq
          · exact Or.inr hEq
          · exfalso
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdisj_C2_C1 hcC2 hx
            · exact hdisj_C2_C1 hcC2 hy
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            dsimp only [vs, es, vec3] at hEq <;> exfalso
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna1 h1.symm
            · exact hna1 h1
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnc_ec h1.symm
            · exact hnc_ec h1
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnv0_e3 h1.symm
            · exact hnv0_e3 h1
    let G₁ := G_F.deleteEdges {e_del₁}
    have hG1_a_ec : G₁.Adj (Sum.inl a) (Sum.inr e_c) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj_a_ec, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hv0a (Sum.inl.inj h).symm
      · cases h
    have hG1_ec_b : G₁.Adj (Sum.inr e_c) (Sum.inl b) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj_b_ec.symm, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · exact hec1 (Sum.inr.inj h)
    have hG1_b_ed : G₁.Adj (Sum.inl b) (Sum.inr e_d) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj_b_ed, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hv0b (Sum.inl.inj h).symm
      · cases h
    have hG1_ed_a : G₁.Adj (Sum.inr e_d) (Sum.inl a) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj_a_ed.symm, fun hEq ↦ ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · exact hed1 (Sum.inr.inj h)
    let q : G₁.Walk (Sum.inl a) (Sum.inl a) :=
      Walk.cons hG1_a_ec (Walk.cons hG1_ec_b (Walk.cons hG1_b_ed (Walk.cons hG1_ed_a .nil)))
    have hq_cyc : q.IsCycle := by
      have hne : q ≠ .nil := by simp [q]
      have hnodup_e : q.edges.Nodup := by
        simp only [q, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or,
          true_and, not_false_eq_true]
        refine ⟨⟨hab, fun h ↦ hab h.1, hec_ed⟩, ⟨hec_ed, fun h ↦ hec_ed h.1⟩, hab.symm⟩
      have hnodup_s : q.support.tail.Nodup := by
        simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, true_and]
        exact ⟨hec_ed, hab.symm⟩
      exact ⟨⟨⟨hnodup_e⟩, hne⟩, hnodup_s⟩
    have hq_mem : e_del₂ ∈ q.edges := by simp [q, e_del₂]
    rw [hind_eq]
    refine nonTrivialCompCount_induce_le_one_of_preconnected _ fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    have hr := (hG.reachable_deleteEdges_pair_of_cycle e_del₁ e_del₂ hq_cyc hq_mem x y).mpr
      (C₁.reachable_of_mem_supp hx hy)
    exact reachable_induce_of_le_supp (SimpleGraph.deleteEdges_le _) hx hy hr
  have hdel_C2 : nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce C₂.supp) ≤ 1 := by
    let e_del : Sym2 (H.verts ⊕ H.edges) := s(Sum.inl c, Sum.inr e₃)
    have hind_eq : (G_F.deleteEdges C.edgeSet).induce C₂.supp =
        (G_F.deleteEdges {e_del}).induce C₂.supp := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hEq ↦ h2 ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hc ↦ h2 ?_⟩⟩
      · rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff]
        exact ⟨2, Or.inl (hEq ▸ rfl)⟩
      · rw [Walk.mem_edgeSet, mem_bipartiteCycle_edges_iff] at hc
        rcases hc with ⟨⟨i, hi⟩, hEq | hEq⟩
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            dsimp only [vs, es, vec3] at hEq
          · exfalso
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdisj_C2_C1 hx hv0C1
            · exact hdisj_C2_C1 hy hv0C1
          · exfalso
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdisj_C2_C1 hx haC1
            · exact hdisj_C2_C1 hy haC1
          · exact hEq
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            dsimp only [vs, es, vec3] at hEq <;> exfalso
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hna1 h1.symm
            · exact hna1 h1
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnc_ec h1.symm
            · exact hnc_ec h1
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hdisj_C2_C1 hy hv0C1
            · exact hdisj_C2_C1 hx hv0C1
    rw [hind_eq]
    refine nonTrivialCompCount_induce_le_one_of_preconnected _ fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
    have hr := (hG.reachable_deleteEdges_singleton e_del x y).mpr (C₂.reachable_of_mem_supp hx hy)
    exact reachable_induce_of_le_supp (SimpleGraph.deleteEdges_le _) hx hy hr
  have hdel : ∀ K : G_F.ConnectedComponent, (∃ y ∈ C.support, y ∈ K.supp) →
      nonTrivialCompCount ((G_F.deleteEdges C.edgeSet).induce K.supp) ≤ 1 := by
    intro K _
    obtain ⟨w, hw⟩ := K.nonempty_supp
    rcases reachable_or_of_not_reachable hH hnot F (hnot_C2_C1 hcC2 hv0C1) w with hwc | hwv0
    · have hKC2 : K = C₂ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₂ (Sum.inl c)).mp hcC2]
        exact ConnectedComponent.eq.mpr hwc
      exact hKC2 ▸ hdel_C2
    · have hKC1 : K = C₁ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₁ (Sum.inl v₀)).mp hv0C1]
        exact ConnectedComponent.eq.mpr hwv0
      exact hKC1 ▸ hdel_C1
  have hall : ∀ K : G_F.ConnectedComponent, K.supp.Nontrivial →
      ∃ y ∈ C.support, y ∈ K.supp := by
    intro K _
    obtain ⟨w, hw⟩ := K.nonempty_supp
    rcases reachable_or_of_not_reachable hH hnot F (hnot_C2_C1 hcC2 hv0C1) w with hwc | hwv0
    · have hKC2 : K = C₂ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₂ (Sum.inl c)).mp hcC2]
        exact ConnectedComponent.eq.mpr hwc
      refine ⟨Sum.inl c, ?_, hKC2 ▸ hcC2⟩
      rw [mem_bipartiteCycle_support_inl_iff]
      exact ⟨2, rfl⟩
    · have hKC1 : K = C₁ := by
        rw [← (ConnectedComponent.mem_supp_iff K w).mp hw,
          ← (ConnectedComponent.mem_supp_iff C₁ (Sum.inl v₀)).mp hv0C1]
        exact ConnectedComponent.eq.mpr hwv0
      refine ⟨Sum.inl v₀, ?_, hKC1 ▸ hv0C1⟩
      rw [mem_bipartiteCycle_support_inl_iff]
      exact ⟨0, rfl⟩
  have hle1 := nonTrivialCompCount_graphSymmDiff_le_one_of_forall_nontrivial hG hC_int hdel hall
  exact hnot ((isEulerian_iff_exists_isEulerIncidenceSubgraph H).mpr
    ⟨graphSymmDiff G_F (walkGraph C), hG.graphSymmDiff_walkGraph hC_int, hle1⟩)

end OrderSevenSetupLemmas

end Papers.arxiv_2101_04561

