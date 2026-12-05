module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2111_13342.ForestEulerian
import Papers.arxiv_2111_13342.GeneralColoringLowerBound
import Papers.arxiv_2111_13342.MultipartiteInequality
import Papers.arxiv_2111_13342.ThreeColorUpperBound
import Papers.arxiv_2111_13342.TrailRamsey

/-!
# Three-Color Circuit and Trail Ramsey Bounds

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the asymptotically tight
`choose n 2 / 6 - O(n)` (`n ^ 2 / 12 - O(n)`, i.e., `1 / 6 - o(1)` fraction) three-color circuit
and trail Ramsey lower and upper bounds from Sammy Luo's paper *On connected components with many
edges* (`main.tex`, `arXiv:2111.13342`, Abstract line 109 and
Section 3.3 line 440).

## Main declarations

- `exists_three_coloring_circuit_ge_sixth_sub_explicit`,
  `exists_three_coloring_circuit_ge_sixth_sub`: linear-error `O(|V|)` three-color circuit Ramsey
  lower bound `choose |V| 2 / 6 - C * |V|` for all `7 ≤ |V|`.
- `exists_three_coloring_closed_trail_ge_sixth_sub_explicit`,
  `exists_three_coloring_closed_trail_ge_sixth_sub`: linear-error `O(|V|)` three-color closed-trail
  Ramsey lower bound valid for every nonempty finite vertex set `V`.
- `exists_three_coloring_circuit_ge_sixth_sub_eps`: `(1 / 6 - ε) * choose |V| 2` fraction form.
- `exists_three_coloring_all_trails_le_ceil_sixth`,
  `exists_three_coloring_all_circuits_le_ceil_sixth`: upper bound `⌈choose n 2 / 6⌉` for all
  `n ≥ 46`.
- `three_coloring_circuit_asymptotically_tight`: combined lower and upper asymptotic tightness.
- `threeColorTrailRamsey_nonvacuous_witness`: concrete non-vacuity checks on `K_7` and `K_46`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`, Abstract line 109 and
Section 3.3 concluding paragraph line 440):
- Parity-deleting forest reduction + high-degree induced subgraph connectivity + lifted 6-component
  edge count yielding `choose n 2 / 6 - O(n)`:
  `exists_three_coloring_circuit_ge_sixth_sub_explicit`,
  `exists_three_coloring_circuit_ge_sixth_sub`,
  `exists_three_coloring_closed_trail_ge_sixth_sub_explicit`,
  `exists_three_coloring_closed_trail_ge_sixth_sub`,
  `exists_three_coloring_circuit_ge_sixth_sub_eps`.
- Upper bound from `` and asymptotic tightness:
  `exists_three_coloring_all_trails_le_ceil_sixth`,
  `exists_three_coloring_all_circuits_le_ceil_sixth`,
  `three_coloring_circuit_asymptotically_tight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph
open scoped Papers.arxiv_2111_13342

/-! ### Arithmetic and graph helpers -/

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩

private lemma two_mul_choose_two_real (n : ℕ) :
    2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · have h := two_mul_choose_two_nat (n + 1); simp only [Nat.add_sub_cancel] at h
    have hr : (2 * Nat.choose (n + 1) 2 : ℝ) = ((n + 1) * n : ℝ) := by exact_mod_cast h
    push_cast at hr ⊢; linarith

private lemma exists_monochromatic_circuit_of_deleteEdges
    {V K : Type*} [Fintype V] (C : TopEdgeLabeling V K) {F : K → SimpleGraph V}
    (heven : ∀ (a : K) [DecidableRel ((C.labelGraph a).deleteEdges (F a).edgeSet).Adj] (v : V),
      Even (((C.labelGraph a).deleteEdges (F a).edgeSet).degree v))
    (a : K) (c : ((C.labelGraph a).deleteEdges (F a).edgeSet).ConnectedComponent)
    (hpos : 0 < c.toSimpleGraph.edgeSet.ncard) :
    ∃ (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧ p.length = c.toSimpleGraph.edgeSet.ncard := by
  classical
  obtain ⟨u, q, hq, hlen⟩ :=
    exists_walk_isCircuit_ncard_of_forall_even_degree (fun v ↦ heven a v) c hpos
  let φ := Hom.ofLE ((C.labelGraph a).deleteEdges_le (F a).edgeSet)
  let p : (C.labelGraph a).Walk u u := q.map φ
  have hp_len : p.length = c.toSimpleGraph.edgeSet.ncard := (Walk.length_map φ q).trans hlen
  exact ⟨u, p, ⟨hq.isTrail.map Function.injective_id, fun h ↦ by simp [h] at hp_len; omega⟩, hp_len⟩

private lemma isTrail_length_le_component_edgeFinset
    {V : Type*} {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsTrail)
    [Fintype (H.connectedComponentMk u).toSimpleGraph.edgeSet] :
    p.length ≤ #(H.connectedComponentMk u).toSimpleGraph.edgeFinset := by
  let c := H.connectedComponentMk u
  have hsupp : ∀ x ∈ p.support, x ∈ c.supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
    exact Walk.reachable_of_mem_support p.start_mem_support hx
  let q : c.toSimpleGraph.Walk ⟨u, hsupp u p.start_mem_support⟩ ⟨v, hsupp v p.end_mem_support⟩ :=
    p.induce c.supp hsupp
  have hmap : q.map (Embedding.induce c.supp).toHom = p := Walk.map_induce p hsupp
  have hq : q.IsTrail := (Walk.isTrail_map_iff_of_injective Subtype.val_injective).mp (hmap ▸ hp)
  have hlen : q.length = p.length := (Walk.length_map _ q).symm.trans (congrArg Walk.length hmap)
  exact hlen ▸ hq.length_le_card_edgeFinset

private lemma exists_other_two_colors_fin {K : Type*} [Fintype K]
    (hK : Fintype.card K = 3) (k₀ : K) :
    ∃ k₁ k₂ : K, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ ∀ k : K, k = k₀ ∨ k = k₁ ∨ k = k₂ := by
  classical
  obtain ⟨k₁, k₂, hne, heq⟩ := Finset.card_eq_two.mp
    (show #(Finset.univ.erase k₀) = 2 by
      rw [Finset.card_erase_of_mem (mem_univ k₀), card_univ, hK])
  have h1 : k₁ ∈ Finset.univ.erase k₀ := heq ▸ Finset.mem_insert_self k₁ {k₂}
  have h2 : k₂ ∈ Finset.univ.erase k₀ := heq ▸ Finset.mem_insert_of_mem (mem_singleton_self k₂)
  refine ⟨k₁, k₂, (mem_erase.mp h1).1.symm, (mem_erase.mp h2).1.symm, hne, fun k ↦ ?_⟩
  by_cases hk : k = k₀
  · exact Or.inl hk
  · exact Or.inr (by simpa [heq] using mem_erase.mpr ⟨hk, mem_univ k⟩)

/-! ### Part 1: Three-color linear-error circuit and trail lower bound -/

section ThreeColorTrailLowerBound

private lemma card_cross_image {W : Type*} [DecidableEq W] {X Y : Finset W} (hXY : Disjoint X Y) :
    #((X ×ˢ Y).image fun p : W × W ↦ s(p.1, p.2)) = #X * #Y := by
  rw [← Finset.card_product]
  refine Finset.card_image_of_injOn fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq ↦ ?_
  rw [Finset.coe_product, Set.mem_prod] at hp₁ hp₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim ((Finset.disjoint_left.mp hXY) hp₁.1 hp₂.2)

private lemma ncard_edgeSet_le_component_add_compl_choose {W : Type*} [Fintype W]
    {H : SimpleGraph W} (c : H.ConnectedComponent) :
    H.edgeSet.ncard ≤
      c.toSimpleGraph.edgeSet.ncard + Nat.choose (Fintype.card W - c.supp.ncard) 2 := by
  classical
  let R : Set W := c.suppᶜ; let _ : Fintype R := Fintype.ofFinite R
  have hsub : H.edgeSet ⊆ (Sym2.map Subtype.val '' c.toSimpleGraph.edgeSet) ∪
      (Sym2.map Subtype.val '' (⊤ : SimpleGraph R).edgeSet) := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    by_cases hu : u ∈ c.supp
    · exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, (c.mem_supp_congr_adj he).mp hu⟩), he, rfl⟩
    · exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, fun hvc ↦ hu ((c.mem_supp_congr_adj he).mpr hvc)⟩),
        fun h ↦ he.ne (congrArg Subtype.val h), rfl⟩
  have hR_card : Fintype.card R = Fintype.card W - c.supp.ncard := by
    have h1 := Finset.card_add_card_compl c.supp.toFinset
    have h2 : c.supp.toFinset.card = c.supp.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have h3 : Fintype.card R = c.supp.toFinsetᶜ.card := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun x _ ↦ x.1)
        (fun x _ ↦ Finset.mem_compl.mpr fun hm ↦ x.2 (Set.mem_toFinset.mp hm))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, fun hm ↦ (Finset.mem_compl.mp hv) (Set.mem_toFinset.mpr hm)⟩,
          mem_univ _, rfl⟩)
    omega
  have htopR : (⊤ : SimpleGraph R).edgeSet.ncard =
      Nat.choose (Fintype.card W - c.supp.ncard) 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two, hR_card]
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans_eq
    (by rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), htopR])

private lemma reachable_of_bipartite_nondeg {W : Type*} [Fintype W] [DecidableEq W]
    {D' H : SimpleGraph W} [DecidableRel D'.Adj] {Δ : ℕ}
    (hD : ∀ u : W, D'.degree u ≤ Δ)
    {X Y : Finset W} (hX : 2 * Δ < #X) (hY : 2 * Δ < #Y)
    (hedge : ∀ x ∈ X, ∀ y ∈ Y, ¬ D'.Adj x y → H.Adj x y) :
    ∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, H.Reachable u v := by
  have hnondeg : ∀ (S : Finset W) (u : W), #S - Δ ≤ #(S.filter fun w ↦ ¬ D'.Adj u w) :=
    fun S u ↦ by
      have hbad : #(S.filter fun w ↦ D'.Adj u w) ≤ Δ :=
        (Finset.card_le_card fun w hw ↦
          (mem_neighborFinset D' u w).mpr (mem_filter.mp hw).2).trans
          (by rw [card_neighborFinset_eq_degree]; exact hD u)
      have := Finset.card_filter_add_card_filter_not (s := S) (fun w ↦ D'.Adj u w); omega
  have hreach_X : ∀ x₁ ∈ X, ∀ x₂ ∈ X, H.Reachable x₁ x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    let N₁ := Y.filter fun y ↦ ¬ D'.Adj x₁ y; let N₂ := Y.filter fun y ↦ ¬ D'.Adj x₂ y
    have h1 : #Y - Δ ≤ #N₁ := hnondeg Y x₁; have h2 : #Y - Δ ≤ #N₂ := hnondeg Y x₂
    have hunion : #(N₁ ∪ N₂) ≤ #Y := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by have := Finset.card_union_add_card_inter N₁ N₂; omega : 0 < #(N₁ ∩ N₂))
    rw [Finset.mem_inter, mem_filter, mem_filter] at hy
    exact (hedge x₁ hx₁ y hy.1.1 hy.1.2).reachable.trans
      (hedge x₂ hx₂ y hy.2.1 hy.2.2).symm.reachable
  have htoX : ∀ w ∈ X ∪ Y, ∃ x ∈ X, H.Reachable w x := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwX | hwY
    · exact ⟨w, hwX, Reachable.rfl⟩
    · have hpos : 0 < #(X.filter fun x ↦ ¬ D'.Adj w x) := by have := hnondeg X w; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      rw [mem_filter] at hx
      exact ⟨x, hx.1, (hedge x hx.1 w hwY fun h ↦ hx.2 h.symm).symm.reachable⟩
  intro u hu v hv
  obtain ⟨x₁, hx₁, hr₁⟩ := htoX u hu; obtain ⟨x₂, hx₂, hr₂⟩ := htoX v hv
  exact hr₁.trans ((hreach_X x₁ hx₁ x₂ hx₂).trans hr₂.symm)

private lemma two_components_of_bipartite_nondeg {W : Type*} [Fintype W] [Nonempty W]
    {D' H : SimpleGraph W} [DecidableRel D'.Adj] {Δ : ℕ}
    (hD : ∀ u : W, D'.degree u ≤ Δ) (hdisc : ¬ H.Connected)
    {X₁ Y₁ X₂ Y₂ : Finset W}
    (hX₁ : 2 * Δ < #X₁) (hY₁ : 2 * Δ < #Y₁) (hX₂ : 2 * Δ < #X₂) (hY₂ : 2 * Δ < #Y₂)
    (hcov : ∀ w : W, w ∈ X₁ ∨ w ∈ Y₁ ∨ w ∈ X₂ ∨ w ∈ Y₂)
    (h₁ : ∀ x ∈ X₁, ∀ y ∈ Y₁, ¬ D'.Adj x y → H.Adj x y)
    (h₂ : ∀ x ∈ X₂, ∀ y ∈ Y₂, ¬ D'.Adj x y → H.Adj x y) :
    ∃ c₁ c₂ : H.ConnectedComponent,
      c₁ ≠ c₂ ∧ (X₁ : Set W) ⊆ c₁.supp ∧ (Y₁ : Set W) ⊆ c₁.supp ∧
      (X₂ : Set W) ⊆ c₂.supp ∧ (Y₂ : Set W) ⊆ c₂.supp ∧
      c₁.toSimpleGraph.edgeSet.ncard + c₂.toSimpleGraph.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #X₁)
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < #X₂)
  let c₁ := H.connectedComponentMk x₁; let c₂ := H.connectedComponentMk x₂
  have hU₁ : ∀ w ∈ X₁ ∪ Y₁, w ∈ c₁.supp := fun w hw ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reachable_of_bipartite_nondeg hD hX₁ hY₁ h₁ w hw x₁ (Finset.mem_union_left _ hx₁)
  have hU₂ : ∀ w ∈ X₂ ∪ Y₂, w ∈ c₂.supp := fun w hw ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reachable_of_bipartite_nondeg hD hX₂ hY₂ h₂ w hw x₂ (Finset.mem_union_left _ hx₂)
  have hcov_c : ∀ w : W, w ∈ c₁.supp ∨ w ∈ c₂.supp := fun w ↦ by
    rcases hcov w with h | h | h | h
    · exact Or.inl (hU₁ w (Finset.mem_union_left _ h))
    · exact Or.inl (hU₁ w (Finset.mem_union_right _ h))
    · exact Or.inr (hU₂ w (Finset.mem_union_left _ h))
    · exact Or.inr (hU₂ w (Finset.mem_union_right _ h))
  have hne : c₁ ≠ c₂ := fun heq ↦ hdisc ⟨fun a b ↦
    c₁.reachable_of_mem_supp ((hcov_c a).elim id (heq ▸ ·)) ((hcov_c b).elim id (heq ▸ ·))⟩
  have huniv : (Finset.univ : Finset H.ConnectedComponent) = {c₁, c₂} := by
    ext c; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    obtain ⟨w, hw⟩ := c.exists_rep; change H.connectedComponentMk w = c at hw
    have hws : w ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff, hw]
    exact (hcov_c w).elim (Or.inl ∘ ConnectedComponent.eq_of_common_vertex hws)
      (Or.inr ∘ ConnectedComponent.eq_of_common_vertex hws)
  exact ⟨c₁, c₂, hne, fun w h ↦ hU₁ w (mem_union_left _ h), fun w h ↦ hU₁ w (mem_union_right _ h),
    fun w h ↦ hU₂ w (mem_union_left _ h), fun w h ↦ hU₂ w (mem_union_right _ h),
    by rw [← H.sum_connectedComponent_ncard_edgeSet, huniv, Finset.sum_pair hne]⟩

private lemma cross_edges_le_two_components_add_deleted {W : Type*} [Finite W]
    {D' H₁ H₂ : SimpleGraph W} {X Y : Finset W} (hXY : Disjoint X Y)
    {c₁ : H₁.ConnectedComponent} {c₂ : H₂.ConnectedComponent}
    (hX₁ : (X : Set W) ⊆ c₁.supp) (hX₂ : (X : Set W) ⊆ c₂.supp)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ¬ D'.Adj x y → H₁.Adj x y ∨ H₂.Adj x y) :
    #X * #Y ≤
      c₁.toSimpleGraph.edgeSet.ncard + c₂.toSimpleGraph.edgeSet.ncard + D'.edgeSet.ncard := by
  classical
  let E := (X ×ˢ Y).image fun p : W × W ↦ s(p.1, p.2)
  have hsub : (E : Set (Sym2 W)) ⊆ (Sym2.map Subtype.val '' c₁.toSimpleGraph.edgeSet) ∪
      ((Sym2.map Subtype.val '' c₂.toSimpleGraph.edgeSet) ∪ D'.edgeSet) := by
    intro e he; obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    rw [Finset.mem_product] at hxy
    by_cases hD : D'.Adj x y
    · exact Or.inr (Or.inr hD)
    · rcases hcov x hxy.1 y hxy.2 hD with h1 | h2
      · exact Or.inl ⟨s(⟨x, hX₁ hxy.1⟩, ⟨y, (c₁.mem_supp_congr_adj h1).mp (hX₁ hxy.1)⟩), h1, rfl⟩
      · exact Or.inr (Or.inl
          ⟨s(⟨x, hX₂ hxy.1⟩, ⟨y, (c₂.mem_supp_congr_adj h2).mp (hX₂ hxy.1)⟩), h2, rfl⟩)
  have hle := ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
    (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  rw [Set.ncard_coe_finset, card_cross_image hXY,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), ← add_assoc] at hle
  exact hle

private lemma not_adj_of_ne_comp {W : Type*} {H : SimpleGraph W}
    {c₁ c₂ : H.ConnectedComponent} (hne : c₁ ≠ c₂) {x y : W}
    (hx : x ∈ c₁.supp) (hy : y ∈ c₂.supp) : ¬ H.Adj x y :=
  fun h ↦ hne (ConnectedComponent.eq_of_common_vertex ((c₁.mem_supp_congr_adj h).mp hx) hy)

private lemma no_nearly_spanning_component {W K : Type*} [Fintype W] [Nonempty W] [Fintype K]
    (hK : Fintype.card K = 3) (H' : K → SimpleGraph W) (D' : SimpleGraph W)
    {n s M : ℕ} (hn_le_2s2 : n ≤ 2 * s ^ 2)
    (hN'_ge : 19000 * s ^ 2 ≤ Nat.choose (Fintype.card W) 2)
    (hsum_top : (∑ a : K, (H' a).edgeSet.ncard) + D'.edgeSet.ncard = Nat.choose (Fintype.card W) 2)
    (hD_card : D'.edgeSet.ncard ≤ 3 * n)
    (hM_le : ∀ (a : K) (c : (H' a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    (h6M_lt : 6 * M + 3 * n < Nat.choose (Fintype.card W) 2)
    (a : K) (c : (H' a).ConnectedComponent) :
    c.supp.ncard + 12 * s < Fintype.card W := by
  classical
  by_contra! hbig
  set N' := Nat.choose (Fintype.card W) 2
  have hle_comp := ncard_edgeSet_le_component_add_compl_choose c
  have hch_le : Nat.choose (Fintype.card W - c.supp.ncard) 2 ≤ 72 * s ^ 2 := by
    have h1 := Nat.choose_le_choose 2 (show Fintype.card W - c.supp.ncard ≤ 12 * s by omega)
    have h3 : 12 * s * (12 * s - 1) ≤ 12 * s * (12 * s) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith only [h1, two_mul_choose_two_nat (12 * s), h3]
  have hHa_le : (H' a).edgeSet.ncard ≤ M + 72 * s ^ 2 := by have := hM_le a c; omega
  obtain ⟨k₁, k₂, hk1, hk2, hk12, huniv⟩ := exists_other_two_colors_fin hK a
  have hsum_colors : (H' a).edgeSet.ncard + (H' k₁).edgeSet.ncard + (H' k₂).edgeSet.ncard +
      D'.edgeSet.ncard = N' := by
    have hset : (Finset.univ : Finset K) = {a, k₁, k₂} := by
      ext j; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact huniv j
    rw [hset, Finset.sum_insert (by simp [hk1, hk2]), Finset.sum_pair hk12, add_assoc] at hsum_top
    omega
  let kb := if (H' k₁).edgeSet.ncard ≤ (H' k₂).edgeSet.ncard then k₂ else k₁
  have h2e : N' ≤ (H' a).edgeSet.ncard + 2 * (H' kb).edgeSet.ncard + 3 * n := by
    dsimp only [kb]; split_ifs <;> omega
  obtain ⟨cb, hcb⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
    (IsCompleteMultipartite.top (α := W)) (le_top : H' kb ≤ ⊤)
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, card_edgeFinset_toSimpleGraph_eq_ncard,
    card_edgeFinset_top_eq_card_choose_two] at hcb
  have he_sq : (H' kb).edgeSet.ncard ^ 2 ≤ M * N' :=
    hcb.trans (Nat.mul_le_mul_right _ (hM_le kb cb))
  have h12e : 5 * N' - 472 * s ^ 2 ≤ 12 * (H' kb).edgeSet.ncard := by
    have : 18 * n ≤ 36 * s ^ 2 := by linarith only [hn_le_2s2]
    omega
  have hsq1 : (5 * N' - 472 * s ^ 2) ^ 2 ≤ 144 * (H' kb).edgeSet.ncard ^ 2 := by
    have hpow := Nat.pow_le_pow_left h12e 2
    linarith [show (12 * (H' kb).edgeSet.ncard) ^ 2 = 144 * (H' kb).edgeSet.ncard ^ 2 by ring]
  have hsq2 : 144 * (H' kb).edgeSet.ncard ^ 2 < 24 * N' ^ 2 := by
    have hm1 := Nat.mul_le_mul_left 144 he_sq
    have hm2 : 24 * (6 * M) * N' < 24 * N' * N' :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith only [hm1, hm2]
  zify [(by linarith only [hN'_ge] : 472 * s ^ 2 ≤ 5 * N')] at hsq1 hsq2
  have hN'_geZ : (19000 : ℤ) * (s : ℤ) ^ 2 ≤ (N' : ℤ) := by exact_mod_cast hN'_ge
  nlinarith only [hsq1, hsq2, hN'_geZ]

private lemma max_avg_deg_component_high_deg {W K : Type*} [Fintype W] [Nonempty W] [Fintype K]
    (hK : Fintype.card K = 3) (H' : K → SimpleGraph W) {n M : ℕ}
    (hn_le_2n' : n ≤ 2 * Fintype.card W)
    (hsum_ge : Nat.choose (Fintype.card W) 2 ≤ (∑ a : K, (H' a).edgeSet.ncard) + 3 * n)
    (hM_le : ∀ (a : K) (c : (H' a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    (h6M_lt : 6 * M + 3 * n < Nat.choose (Fintype.card W) 2) :
    ∃ (k₀ : K) (c₀ : (H' k₀).ConnectedComponent),
      Fintype.card W ≤ 3 * c₀.supp.ncard + 10 ∧ 2 * c₀.supp.ncard < Fintype.card W := by
  classical
  set n' := Fintype.card W
  have hn'_pos : 0 < n' := Fintype.card_pos
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.univ.exists_max_image (fun a : K ↦ (H' a).edgeSet.ncard)
    (by rw [← Finset.card_pos, card_univ, hK]; omega)
  have h3k₀ : Nat.choose n' 2 ≤ 3 * (H' k₀).edgeSet.ncard + 3 * n := by
    have := (Finset.sum_le_sum fun a _ ↦ hk₀_max a (mem_univ a)).trans
      (by rw [Finset.sum_const, card_univ, hK, smul_eq_mul]); omega
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.univ.exists_max_image
    (fun c : (H' k₀).ConnectedComponent ↦ (c.toSimpleGraph.edgeSet.ncard : ℚ) / c.supp.ncard)
    ⟨(H' k₀).connectedComponentMk (Classical.arbitrary W), mem_univ _⟩
  have hc_pos : ∀ c : (H' k₀).ConnectedComponent, 0 < c.supp.ncard :=
    fun c ↦ c.nonempty_supp.ncard_pos (Set.toFinite _)
  have hmed : (H' k₀).edgeSet.ncard * c₀.supp.ncard ≤ c₀.toSimpleGraph.edgeSet.ncard * n' := by
    rw [← (H' k₀).sum_connectedComponent_ncard_edgeSet, Finset.sum_mul]
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by
      rw [← Finset.mul_sum, (H' k₀).sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card])
    have hq := hc₀_max c (mem_univ c)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hc_pos c)) (Nat.cast_pos.mpr (hc_pos c₀))] at hq
    exact_mod_cast hq
  have hc₀_edges : 2 * c₀.toSimpleGraph.edgeSet.ncard ≤ c₀.supp.ncard * (c₀.supp.ncard - 1) := by
    let _ : Fintype c₀ := Fintype.ofFinite c₀
    rw [← card_edgeFinset_toSimpleGraph_eq_ncard c₀, ← two_mul_choose_two_nat c₀.supp.ncard,
      c₀.ncard_supp, Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left 2 c₀.toSimpleGraph.card_edgeFinset_le_card_choose_two
  have hc₀_lo : n' ≤ 3 * c₀.supp.ncard + 10 := by
    have hdeg : 2 * (H' k₀).edgeSet.ncard ≤ (c₀.supp.ncard - 1) * n' :=
      Nat.le_of_mul_le_mul_right (by nlinarith only [hmed, hc₀_edges]) (hc_pos c₀)
    have hmul : (n' - 1) * n' ≤ (3 * (c₀.supp.ncard - 1) + 12) * n' := by
      nlinarith only [two_mul_choose_two_nat n', h3k₀, hdeg, hn_le_2n']
    have := Nat.le_of_mul_le_mul_right hmul hn'_pos; have := hc_pos c₀; omega
  have hc₀_hi : 2 * c₀.supp.ncard < n' := by
    by_contra! hge
    have hstep : Nat.choose n' 2 - 3 * n ≤ 3 * (H' k₀).edgeSet.ncard := by omega
    have := Nat.le_of_mul_le_mul_right
      (by nlinarith only [hge, hstep, hmed, hM_le k₀ c₀] :
        (Nat.choose n' 2 - 3 * n) * n' ≤ 6 * M * n') hn'_pos
    omega
  exact ⟨k₀, c₀, hc₀_lo, hc₀_hi⟩

private lemma small_side_contradiction {W : Type*} [Fintype W] [DecidableEq W]
    {D' H₁ H₂ : SimpleGraph W} [DecidableRel D'.Adj] {s n M : ℕ}
    (hs : 200 ≤ s) (hn_ge : 200 * s ≤ n) (hn'_hi : Fintype.card W ≤ n)
    (hD_deg : ∀ u : W, D'.degree u ≤ 2 * s) (hD_card : D'.edgeSet.ncard ≤ 3 * n)
    (h6M_lt : 6 * M < Nat.choose n 2)
    {P₁ P₂ Q₁ Q₂ : Finset W}
    (hPQ_disj : Disjoint P₁ (Q₁ ∪ Q₂)) (hQ_le : #(Q₁ ∪ Q₂) ≤ Fintype.card W)
    (hPQ_ge : 2 * n ^ 2 ≤ 9 * ((#P₁ + #P₂) * #(Q₁ ∪ Q₂)) + 40 * s * n)
    (hP1_gt : 4 * s < #P₁) (hP2_le : #P₂ ≤ 4 * s) (hQ2_gt : 4 * s < #Q₂)
    {c₁ : H₁.ConnectedComponent} (hP1_c1 : (P₁ : Set W) ⊆ c₁.supp)
    (hM1 : c₁.toSimpleGraph.edgeSet.ncard ≤ M)
    (hM2 : ∀ d : H₂.ConnectedComponent, d.toSimpleGraph.edgeSet.ncard ≤ M)
    (hblue : ∀ p ∈ P₁, ∀ q ∈ Q₂, ¬ D'.Adj p q → H₂.Adj p q)
    (hcov : ∀ p ∈ P₁, ∀ q ∈ Q₁ ∪ Q₂, ¬ D'.Adj p q → H₁.Adj p q ∨ H₂.Adj p q) : False := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #P₁)
  let d_full := H₂.connectedComponentMk p₀
  have hP1_d : (P₁ : Set W) ⊆ d_full.supp := fun p hp ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact reachable_of_bipartite_nondeg hD_deg (by omega) (by omega) hblue
      p (mem_union_left _ hp) p₀ (mem_union_left _ hp₀)
  have hcr := cross_edges_le_two_components_add_deleted hPQ_disj hP1_c1 hP1_d hcov
  have hN_le : 2 * Nat.choose n 2 ≤ n ^ 2 := by
    nlinarith only [two_mul_choose_two_nat n, Nat.mul_le_mul_left n (Nat.sub_le n 1)]
  have hQ_le_n : #(Q₁ ∪ Q₂) ≤ n := hQ_le.trans hn'_hi
  have hPQ_le : (#P₁ + #P₂) * #(Q₁ ∪ Q₂) ≤ 2 * M + 3 * n + 4 * s * n := by
    nlinarith only [hcr, hM1, hM2 d_full, hD_card, Nat.mul_le_mul hP2_le hQ_le_n]
  nlinarith only [hs, hn_ge, h6M_lt, hPQ_ge, hN_le, hPQ_le]

private lemma edgeSet_sdiff_compl_le_two_lifted_components
    {V : Type*} [Finite V] {W : Finset V} {H : SimpleGraph V}
    {c₁ c₂ : (H.induce (W : Set V)).ConnectedComponent}
    (hc₁ : (W : Set V) ⊆ (c₁.map (Embedding.induce (W : Set V)).toHom).supp ∪
      (c₂.map (Embedding.induce (W : Set V)).toHom).supp) :
    (H.edgeSet \ (Sym2.map Subtype.val '' (⊤ : SimpleGraph ((W : Set V)ᶜ : Set V)).edgeSet)).ncard ≤
      (c₁.map (Embedding.induce (W : Set V)).toHom).toSimpleGraph.edgeSet.ncard +
      (c₂.map (Embedding.induce (W : Set V)).toHom).toSimpleGraph.edgeSet.ncard := by
  classical
  let φ : H.induce (W : Set V) →g H := (Embedding.induce (W : Set V)).toHom
  let d₁ := c₁.map φ; let d₂ := c₂.map φ
  have hsub :
      H.edgeSet \ (Sym2.map Subtype.val '' (⊤ : SimpleGraph ((W : Set V)ᶜ : Set V)).edgeSet) ⊆
      (Sym2.map Subtype.val '' d₁.toSimpleGraph.edgeSet) ∪
      (Sym2.map Subtype.val '' d₂.toSimpleGraph.edgeSet) := by
    intro e ⟨he, hnotWc⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    have hor : u ∈ (W : Set V) ∨ v ∈ (W : Set V) := by
      by_contra hnone; rw [not_or] at hnone
      exact hnotWc ⟨s(⟨u, hnone.1⟩, ⟨v, hnone.2⟩), fun h ↦ he.ne (congrArg Subtype.val h), rfl⟩
    have hmem : u ∈ d₁.supp ∨ u ∈ d₂.supp := by
      rcases hor with huW | hvW
      · exact hc₁ huW
      · rcases hc₁ hvW with hv1 | hv2
        · exact Or.inl ((d₁.mem_supp_congr_adj he).mpr hv1)
        · exact Or.inr ((d₂.mem_supp_congr_adj he).mpr hv2)
    rcases hmem with hu1 | hu2
    · exact Or.inl ⟨s(⟨u, hu1⟩, ⟨v, (d₁.mem_supp_congr_adj he).mp hu1⟩), he, rfl⟩
    · exact Or.inr ⟨s(⟨u, hu2⟩, ⟨v, (d₂.mem_supp_congr_adj he).mp hu2⟩), he, rfl⟩
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans_eq
    (by rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)])

private lemma high_deg_induced_bounds
    {V K : Type*} [Fintype V] [DecidableEq V] (H : K → SimpleGraph V) (D : SimpleGraph V)
    [DecidableRel D.Adj] {M s : ℕ}
    (hs : 200 ≤ s) (hs_hi : Fintype.card V < (s + 1) ^ 2) (hn_ge : 200 * s ≤ Fintype.card V)
    (hcov_top : ∀ u v : V, u ≠ v → D.Adj u v ∨ ∃ a : K, (H a).Adj u v)
    (hD_card : D.edgeSet.ncard ≤ 3 * Fintype.card V)
    (hM_le : ∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    (hno_big : ∀ (a : K) (c : (H a).ConnectedComponent), c.supp.ncard + 12 * s < Fintype.card V) :
    let W : Finset V := Finset.univ.filter fun v : V ↦ D.degree v ≤ 2 * s
    #Wᶜ ≤ 4 * s ∧ Fintype.card V ≤ Fintype.card W + 4 * s ∧ Fintype.card W ≤ Fintype.card V ∧
      (∀ u v : W, u ≠ v → (D.induce (W : Set V)).Adj u v ∨
        ∃ a : K, ((H a).induce (W : Set V)).Adj u v) ∧
      (∀ u : W, (D.induce (W : Set V)).degree u ≤ 2 * s) ∧
      (D.induce (W : Set V)).edgeSet.ncard ≤ 3 * Fintype.card V ∧
      (∀ (a : K) (c' : ((H a).induce (W : Set V)).ConnectedComponent),
        c'.toSimpleGraph.edgeSet.ncard ≤ M) ∧
      (∀ a : K, ¬ ((H a).induce (W : Set V)).Connected) := by
  intro W
  set n := Fintype.card V
  have hWc_le : #Wᶜ ≤ 4 * s := by
    have hsum_compl : #Wᶜ * (2 * s + 1) ≤ ∑ v ∈ Wᶜ, D.degree v := by
      rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun v hv ↦ by
        simp only [W, mem_compl, mem_filter, mem_univ, true_and, not_le] at hv; omega
    have hsum_all : ∑ v ∈ Wᶜ, D.degree v ≤ 2 * D.edgeSet.ncard :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
        (by rw [D.sum_degrees_eq_twice_card_edges, ← coe_edgeFinset, Set.ncard_coe_finset])
    nlinarith only [hs, hs_hi, hD_card, hsum_compl, hsum_all]
  have hW_card_add := Finset.card_add_card_compl W
  have hn'_eq : Fintype.card W = #W := Fintype.card_coe W
  have hn'_pos : 0 < Fintype.card W := by omega
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp hn'_pos
  let H' : K → SimpleGraph W := fun a ↦ (H a).induce (W : Set V)
  let D' : SimpleGraph W := D.induce (W : Set V)
  refine ⟨hWc_le, by omega, by omega, fun u v huv ↦ ?_, fun u ↦ ?_, ?_, fun a c' ↦ ?_,
    fun a hconn ↦ ?_⟩
  · rcases hcov_top u.1 v.1 (fun h ↦ huv (Subtype.ext h)) with hD | ⟨a, ha⟩
    · exact Or.inl hD
    · exact Or.inr ⟨a, ha⟩
  · have hle_D : D'.degree u ≤ D.degree u.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun v hv ↦ by rw [mem_coe, mem_neighborFinset] at hv ⊢; exact hv)
        (fun _ _ _ _ h ↦ Subtype.ext h)
    exact hle_D.trans (mem_filter.mp u.2).2
  · have hsub : Sym2.map Subtype.val '' D'.edgeSet ⊆ D.edgeSet := by
      rintro _ ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ _ _ => exact he'
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hD_card
    rwa [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hle
  · let φ : H' a →g H a := (Embedding.induce (W : Set V)).toHom
    let c := c'.map φ
    let f : c'.toSimpleGraph →g c.toSimpleGraph :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, by
          change (H a).connectedComponentMk (φ w) = c'.map φ
          rw [← ConnectedComponent.map_mk, (ConnectedComponent.mem_supp_iff c' w).mp hw]⟩
        map_rel' := fun hadj ↦ hadj }
    have hinj : Function.Injective f :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : c ↦ p.1) h))
    have hle : c'.toSimpleGraph.edgeSet.ncard ≤ c.toSimpleGraph.edgeSet.ncard := by
      rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]
      exact Set.ncard_le_ncard (by
        rintro _ ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ _ _ => exact f.map_adj he')
        (Set.toFinite _)
    exact hle.trans (hM_le a c)
  · obtain ⟨w₀⟩ := hW_ne
    let φ : H' a →g H a := (Embedding.induce (W : Set V)).toHom
    let c : (H a).ConnectedComponent := (H a).connectedComponentMk w₀.1
    have hsubW : (W : Set V) ⊆ c.supp := fun v hv ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ w₀
      exact ⟨p.map φ⟩
    have hW_le_c : #W ≤ c.supp.ncard := by
      rw [← Set.ncard_coe_finset W]; exact Set.ncard_le_ncard hsubW (Set.toFinite _)
    have := hno_big a c; omega

private lemma induced_bipartite_dominant_color
    {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] (hK : Fintype.card K = 3)
    (H : K → SimpleGraph V) (D : SimpleGraph V) (W : Finset V)
    (k₀ : K) (c₀ : (H k₀).ConnectedComponent) {s : ℕ}
    (hs : 200 ≤ s) (hn_ge : 200 * s ≤ Fintype.card V) (hWc_le : #Wᶜ ≤ 4 * s)
    (hn'_lo : Fintype.card V ≤ Fintype.card W + 4 * s)
    (hc₀_lo : Fintype.card V ≤ 3 * c₀.supp.ncard + 10)
    (hc₀_hi : 2 * c₀.supp.ncard < Fintype.card V)
    (hcov_top' : ∀ u v : W, u ≠ v → (D.induce (W : Set V)).Adj u v ∨
      ∃ a : K, ((H a).induce (W : Set V)).Adj u v)
    (hD'_card : (D.induce (W : Set V)).edgeSet.ncard ≤ 3 * Fintype.card V) :
    ∃ (V₁ : Finset W) (G_bip : SimpleGraph W) (k₁ k₂ : K),
      G_bip.IsCompleteMultipartite ∧ G_bip.edgeSet.ncard = #V₁ * #V₁ᶜ ∧
      (∀ u v : W, G_bip.Adj u v ↔ (u ∈ V₁ ∧ v ∈ V₁ᶜ) ∨ (u ∈ V₁ᶜ ∧ v ∈ V₁)) ∧
      (∀ u v : W, G_bip.Adj u v → ¬ ((H k₀).induce (W : Set V)).Adj u v) ∧
      2 * Fintype.card V ^ 2 ≤ 9 * (#V₁ * #V₁ᶜ) + 40 * s * Fintype.card V ∧
      k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ (∀ k : K, k = k₀ ∨ k = k₁ ∨ k = k₂) ∧
      #V₁ * #V₁ᶜ ≤
        2 * (((H k₁).induce (W : Set V)) ⊓ G_bip).edgeSet.ncard + 3 * Fintype.card V := by
  classical
  set n := Fintype.card V; set n' := Fintype.card W
  let H' : K → SimpleGraph W := fun a ↦ (H a).induce (W : Set V)
  let D' : SimpleGraph W := D.induce (W : Set V)
  let V₁ : Finset W := Finset.univ.filter fun w : W ↦ w.1 ∈ c₀.supp
  let V₂ : Finset W := V₁ᶜ
  have hV_sum : #V₁ + #V₂ = n' := Finset.card_add_card_compl V₁
  have hV₁_hi : #V₁ ≤ c₀.supp.ncard := by
    rw [show c₀.supp.ncard = #c₀.supp.toFinset by rw [← Set.ncard_coe_finset, Set.coe_toFinset]]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Set.mem_toFinset.mpr (mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have hV₁_lo : c₀.supp.ncard ≤ #V₁ + 4 * s := by
    have hsub : c₀.supp.toFinset ⊆ V₁.image Subtype.val ∪ Wᶜ := fun v hv ↦ by
      by_cases hvW : v ∈ W
      · exact mem_union_left _ (mem_image.mpr
          ⟨⟨v, hvW⟩, mem_filter.mpr ⟨mem_univ _, Set.mem_toFinset.mp hv⟩, rfl⟩)
      · exact mem_union_right _ (mem_compl.mpr hvW)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : #(V₁.image Subtype.val) ≤ #V₁ := Finset.card_image_le
    rw [← Set.ncard_coe_finset c₀.supp.toFinset, Set.coe_toFinset] at h1; omega
  have hV₁V₂_ge : 2 * n ^ 2 ≤ 9 * (#V₁ * #V₂) + 40 * s * n := by
    zify
    have ha_lo : (n : ℤ) ≤ 3 * (c₀.supp.ncard : ℤ) + 10 := by exact_mod_cast hc₀_lo
    have ha_hi : 2 * (c₀.supp.ncard : ℤ) < (n : ℤ) := by exact_mod_cast hc₀_hi
    have hv1_hi : (#V₁ : ℤ) ≤ c₀.supp.ncard := by exact_mod_cast hV₁_hi
    have hv1_lo : (c₀.supp.ncard : ℤ) ≤ #V₁ + 4 * s := by exact_mod_cast hV₁_lo
    have hv_sum : (#V₁ : ℤ) + #V₂ = n' := by exact_mod_cast hV_sum
    have hn'_loZ : (n : ℤ) ≤ n' + 4 * s := by exact_mod_cast hn'_lo
    have hsZ : (200 : ℤ) ≤ s := by exact_mod_cast hs
    have hnZ : 200 * (s : ℤ) ≤ n := by exact_mod_cast hn_ge
    have hfac1 : 0 ≤ (3 * (c₀.supp.ncard : ℤ) - n + 10) * (2 * n - 3 * c₀.supp.ncard) := by
      nlinarith only [ha_lo, ha_hi]
    have hprod_lo : ((c₀.supp.ncard : ℤ) - 4 * s) * ((n : ℤ) - c₀.supp.ncard - 4 * s) ≤
        (#V₁ : ℤ) * #V₂ :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    nlinarith only [hfac1, hprod_lo, ha_lo, ha_hi, hsZ, hnZ]
  let G_bip : SimpleGraph W :=
    { Adj := fun u v ↦ (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨a, b⟩ ↦ (mem_compl.mp b) a)
        (fun ⟨a, b⟩ ↦ (mem_compl.mp a) b)⟩ }
  have hG_bip_mp : G_bip.IsCompleteMultipartite := ⟨fun u v w huv hvw hadj ↦ by
    rcases hadj with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩ <;> by_cases hv1 : v ∈ V₁
    · exact hvw (Or.inl ⟨hv1, hw2⟩)
    · exact huv (Or.inl ⟨hu1, mem_compl.mpr hv1⟩)
    · exact huv (Or.inr ⟨hu2, hv1⟩)
    · exact hvw (Or.inr ⟨mem_compl.mpr hv1, hw1⟩)⟩
  have hG_bip_card : G_bip.edgeSet.ncard = #V₁ * #V₂ := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have h2 := G_bip.two_mul_card_edgeFinset
    have hset : (Finset.univ.filter fun p : W × W ↦ G_bip.Adj p.1 p.2) = (V₁ ×ˢ V₂) ∪ (V₂ ×ˢ V₁) :=
      by ext ⟨u, v⟩; simp [G_bip, mem_product, mem_union]
    have hdisjP : Disjoint (V₁ ×ˢ V₂) (V₂ ×ˢ V₁) := Finset.disjoint_left.mpr fun _ hu hv ↦
      (mem_compl.mp (mem_product.mp hv).1) (mem_product.mp hu).1
    rw [hset, Finset.card_union_of_disjoint hdisjP, card_product, card_product,
      Nat.mul_comm #V₂ #V₁, ← two_mul] at h2; omega
  have hno_red_bip : ∀ u v : W, G_bip.Adj u v → ¬ (H' k₀).Adj u v := fun u v huv hadj ↦ by
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (mem_compl.mp hv)
        (mem_filter.mpr ⟨mem_univ v, (c₀.mem_supp_congr_adj hadj).mp (mem_filter.mp hu).2⟩)
    · exact (mem_compl.mp hu)
        (mem_filter.mpr ⟨mem_univ u, (c₀.mem_supp_congr_adj hadj.symm).mp (mem_filter.mp hv).2⟩)
  obtain ⟨ka, kb, hka, hkb, hkab, hkab_univ⟩ := exists_other_two_colors_fin hK k₀
  have hcov_bip : G_bip.edgeSet ⊆
      (H' ka ⊓ G_bip).edgeSet ∪ ((H' kb ⊓ G_bip).edgeSet ∪ D'.edgeSet) := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    rcases hcov_top' u v he.ne with hD | ⟨a, ha⟩
    · exact Or.inr (Or.inr hD)
    · rcases hkab_univ a with rfl | rfl | rfl
      · exact False.elim (hno_red_bip u v he ha)
      · exact Or.inl ⟨ha, he⟩
      · exact Or.inr (Or.inl ⟨ha, he⟩)
  have hsum_bip : #V₁ * #V₂ ≤ (H' ka ⊓ G_bip).edgeSet.ncard +
      (H' kb ⊓ G_bip).edgeSet.ncard + D'.edgeSet.ncard := by
    have h1 := ((Set.ncard_le_ncard hcov_bip (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    rw [hG_bip_card] at h1; omega
  rcases le_total (H' kb ⊓ G_bip).edgeSet.ncard (H' ka ⊓ G_bip).edgeSet.ncard with hle | hle
  · dsimp only [H', D', V₂] at hsum_bip hle
    exact ⟨V₁, G_bip, ka, kb, hG_bip_mp, hG_bip_card, fun _ _ ↦ Iff.rfl, hno_red_bip,
      hV₁V₂_ge, hka, hkb, hkab, hkab_univ, by omega⟩
  · dsimp only [H', D', V₂] at hsum_bip hle
    exact ⟨V₁, G_bip, kb, ka, hG_bip_mp, hG_bip_card, fun _ _ ↦ Iff.rfl, hno_red_bip,
      hV₁V₂_ge, hkb, hka, hkab.symm,
      fun k ↦ (hkab_univ k).elim Or.inl (fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
      by omega⟩

private lemma induced_bipartite_quad_bounds
    {V K : Type*} [Fintype V] [DecidableEq V] (H : K → SimpleGraph V) (D : SimpleGraph V)
    (W : Finset V) (V₁ : Finset W) (G_bip : SimpleGraph W) (k₀ k₁ k₂ : K) {s : ℕ}
    (hs : 200 ≤ s) (hn_ge : 200 * s ≤ Fintype.card V)
    (hn'_lo : Fintype.card V ≤ Fintype.card W + 4 * s) (hn'_hi : Fintype.card W ≤ Fintype.card V)
    (hG_bip_mp : G_bip.IsCompleteMultipartite) (hG_bip_card : G_bip.edgeSet.ncard = #V₁ * #V₁ᶜ)
    (hG_bip_adj : ∀ u v : W, G_bip.Adj u v ↔ (u ∈ V₁ ∧ v ∈ V₁ᶜ) ∨ (u ∈ V₁ᶜ ∧ v ∈ V₁))
    (hno_red_bip : ∀ u v : W, G_bip.Adj u v → ¬ ((H k₀).induce (W : Set V)).Adj u v)
    (hV₁V₂_ge : 2 * Fintype.card V ^ 2 ≤ 9 * (#V₁ * #V₁ᶜ) + 40 * s * Fintype.card V)
    (hforce : ∀ {u v : W}, u ≠ v → ¬ (D.induce (W : Set V)).Adj u v →
      ((H k₀).induce (W : Set V)).Adj u v ∨ ((H k₁).induce (W : Set V)).Adj u v ∨
        ((H k₂).induce (W : Set V)).Adj u v)
    (hbip_ge : #V₁ * #V₁ᶜ ≤
      2 * (((H k₁).induce (W : Set V)) ⊓ G_bip).edgeSet.ncard + 3 * Fintype.card V)
    (hno_big : ∀ (a : K) (c : (H a).ConnectedComponent), c.supp.ncard + 12 * s < Fintype.card V) :
    ∃ (A₁ A₂ B₁ B₂ : Finset W) (c₁_full : ((H k₁).induce (W : Set V)).ConnectedComponent),
      A₁ ∪ A₂ = V₁ ∧ B₁ ∪ B₂ = V₁ᶜ ∧ Disjoint A₁ A₂ ∧ Disjoint B₁ B₂ ∧
      #A₁ + #A₂ = #V₁ ∧ #B₁ + #B₂ = #V₁ᶜ ∧
      4 * s < #A₁ ∧ 4 * s < #B₁ ∧ 8 * s < #A₂ + #B₂ ∧
      (∀ w : W, w ∈ A₁ ∨ w ∈ A₂ ∨ w ∈ B₁ ∨ w ∈ B₂) ∧
      (A₁ : Set W) ⊆ c₁_full.supp ∧ (B₁ : Set W) ⊆ c₁_full.supp ∧
      (∀ a ∈ A₁, ∀ b ∈ B₂, ¬ (D.induce (W : Set V)).Adj a b →
        ((H k₂).induce (W : Set V)).Adj a b) ∧
      (∀ a ∈ A₂, ∀ b ∈ B₁, ¬ (D.induce (W : Set V)).Adj a b →
        ((H k₂).induce (W : Set V)).Adj a b) := by
  classical
  set n := Fintype.card V; set V₂ : Finset W := V₁ᶜ
  have hn_pos : 0 < n := by omega
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let H' : K → SimpleGraph W := fun a ↦ (H a).induce (W : Set V)
  let D' : SimpleGraph W := D.induce (W : Set V)
  let H_bip1 := H' k₁ ⊓ G_bip
  obtain ⟨C₁, hC₁_mul_fin⟩ :=
    exists_connectedComponent_edgeFinset_card_mul_ge hG_bip_mp (inf_le_right : H_bip1 ≤ G_bip)
  have hC₁_mul : H_bip1.edgeSet.ncard ^ 2 ≤ C₁.toSimpleGraph.edgeSet.ncard * (#V₁ * #V₂) := by
    have hcard_bip (inst : Fintype H_bip1.edgeSet) :
        @Finset.card _ (@SimpleGraph.edgeFinset _ H_bip1 inst) = H_bip1.edgeSet.ncard := by
      rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    rw [hcard_bip _, card_edgeFinset_toSimpleGraph_eq_ncard, edgeFinset_card,
      Set.fintypeCard_eq_ncard, hG_bip_card] at hC₁_mul_fin
    exact hC₁_mul_fin
  let S₁ : Finset W := C₁.supp.toFinset
  let A₁ := V₁ ∩ S₁; let A₂ := V₁ \ S₁; let B₁ := V₂ ∩ S₁; let B₂ := V₂ \ S₁
  have hdisjAB : Disjoint A₁ B₁ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_compl.mp (inter_subset_left h2)) (inter_subset_left h1)
  have hC₁_le_A1B1 : C₁.toSimpleGraph.edgeSet.ncard ≤ #A₁ * #B₁ := by
    let E := (A₁ ×ˢ B₁).image fun p : W × W ↦ s(p.1, p.2)
    have hsub : Sym2.map Subtype.val '' C₁.toSimpleGraph.edgeSet ⊆ (E : Set (Sym2 W)) := by
      rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u v =>
      have hadj : H_bip1.Adj u.1 v.1 := he'
      have huS : u.1 ∈ S₁ := Set.mem_toFinset.mpr u.2
      have hvS : v.1 ∈ S₁ := Set.mem_toFinset.mpr v.2
      rw [mem_coe, mem_image]
      rcases (hG_bip_adj _ _).mp hadj.2 with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · exact ⟨(u.1, v.1), mem_product.mpr ⟨mem_inter.mpr ⟨hu1, huS⟩, mem_inter.mpr ⟨hv2, hvS⟩⟩,
          rfl⟩
      · exact ⟨(v.1, u.1), mem_product.mpr ⟨mem_inter.mpr ⟨hv1, hvS⟩, mem_inter.mpr ⟨hu2, huS⟩⟩,
          Sym2.eq_swap⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Set.ncard_coe_finset, card_cross_image hdisjAB] at hle
  have hA1B1_ge : #V₁ * #V₂ ≤ 4 * (#A₁ * #B₁) + 6 * n := by
    have h3n_le : 3 * n < #V₁ * #V₂ := by nlinarith only [hs, hn_ge, hV₁V₂_ge]
    have h1 : #V₁ * #V₂ - 3 * n ≤ 2 * H_bip1.edgeSet.ncard := by dsimp only [H_bip1, H']; omega
    have hsq1 : (#V₁ * #V₂ - 3 * n) ^ 2 ≤ 4 * (#A₁ * #B₁) * (#V₁ * #V₂) := by
      have := Nat.pow_le_pow_left h1 2
      have := Nat.mul_le_mul_left 4 (hC₁_mul.trans (Nat.mul_le_mul_right _ hC₁_le_A1B1))
      linarith [show (2 * H_bip1.edgeSet.ncard) ^ 2 = 4 * H_bip1.edgeSet.ncard ^ 2 by ring]
    zify [(by omega : 3 * n ≤ #V₁ * #V₂)] at hsq1
    have hmul : ((#V₁ * #V₂ : ℤ) - 6 * n) * (#V₁ * #V₂ : ℤ) ≤
        (4 * (#A₁ * #B₁ : ℤ)) * (#V₁ * #V₂ : ℤ) := by nlinarith only [hsq1]
    have := le_of_mul_le_mul_right hmul (by exact_mod_cast (by omega : 0 < #V₁ * #V₂)); omega
  have hA1_le_n : #A₁ ≤ n := ((card_le_card inter_subset_left).trans (card_le_univ _)).trans hn'_hi
  have hB1_le_n : #B₁ ≤ n := ((card_le_card inter_subset_left).trans (card_le_univ _)).trans hn'_hi
  have hA1_gt : 4 * s < #A₁ := by
    have h1 : (2 * n) * n ≤ (36 * #A₁ + 40 * s + 54) * n := by
      nlinarith only [hV₁V₂_ge, hA1B1_ge, hB1_le_n]
    have := Nat.le_of_mul_le_mul_right h1 hn_pos; omega
  have hB1_gt : 4 * s < #B₁ := by
    have h1 : (2 * n) * n ≤ (36 * #B₁ + 40 * s + 54) * n := by
      nlinarith only [hV₁V₂_ge, hA1B1_ge, hA1_le_n]
    have := Nat.le_of_mul_le_mul_right h1 hn_pos; omega
  let c₁_full : (H' k₁).ConnectedComponent := C₁.map (Hom.ofLE (inf_le_left : H_bip1 ≤ H' k₁))
  have hC₁_sub_full : C₁.supp ⊆ c₁_full.supp := by
    obtain ⟨w₀, hw₀⟩ := C₁.exists_rep; change H_bip1.connectedComponentMk w₀ = C₁ at hw₀
    intro w hw; rw [ConnectedComponent.mem_supp_iff, ← hw₀, ConnectedComponent.eq] at hw
    have hc1 : c₁_full = (H' k₁).connectedComponentMk w₀ := by dsimp only [c₁_full]; rw [← hw₀]; rfl
    rw [ConnectedComponent.mem_supp_iff, hc1, ConnectedComponent.eq]; exact hw.mono inf_le_left
  have hA1_add_A2 : #A₁ + #A₂ = #V₁ := Finset.card_inter_add_card_sdiff V₁ S₁
  have hB1_add_B2 : #B₁ + #B₂ = #V₂ := Finset.card_inter_add_card_sdiff V₂ S₁
  have hV_sum : #V₁ + #V₂ = Fintype.card W := Finset.card_add_card_compl V₁
  have hA2_add_B2 : 8 * s < #A₂ + #B₂ := by
    let φ1 : H' k₁ →g H k₁ := (Embedding.induce (W : Set V)).toHom
    have hS1_sub : (S₁.image Subtype.val : Set V) ⊆ (c₁_full.map φ1).supp := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hw' : w ∈ c₁_full.supp := hC₁_sub_full (Set.mem_toFinset.mp hw)
      change (H k₁).connectedComponentMk (φ1 w) = c₁_full.map φ1
      rw [← ConnectedComponent.map_mk, (ConnectedComponent.mem_supp_iff c₁_full w).mp hw']
    have hS1_le : #S₁ ≤ (c₁_full.map φ1).supp.ncard := by
      rw [← Finset.card_image_of_injective S₁ Subtype.val_injective, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hS1_sub (Set.toFinite _)
    have hAB_S1 : #A₁ + #B₁ = #S₁ := by
      rw [← Finset.card_union_of_disjoint hdisjAB]; congr 1; ext w
      simp only [A₁, B₁, V₂, mem_union, mem_inter, mem_compl]; by_cases h : w ∈ V₁ <;> simp [h]
    have := hno_big k₁ (c₁_full.map φ1); omega
  have hsplit : ∀ X : Finset W, (X ∩ S₁) ∪ (X \ S₁) = X := fun X ↦ by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; by_cases h : x ∈ S₁ <;> simp [h]
  refine ⟨A₁, A₂, B₁, B₂, c₁_full, hsplit V₁, hsplit V₂,
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).2,
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).2,
    hA1_add_A2, hB1_add_B2, hA1_gt, hB1_gt, hA2_add_B2, fun w ↦ ?_,
    fun _ ha ↦ hC₁_sub_full (Set.mem_toFinset.mp (mem_inter.mp ha).2),
    fun _ hb ↦ hC₁_sub_full (Set.mem_toFinset.mp (mem_inter.mp hb).2),
    fun a ha b hb hD ↦ ?_, fun a ha b hb hD ↦ ?_⟩
  · by_cases hw1 : w ∈ V₁ <;> by_cases hwS : w ∈ S₁
    · exact Or.inl (mem_inter.mpr ⟨hw1, hwS⟩)
    · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hw1, hwS⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_inter.mpr ⟨mem_compl.mpr hw1, hwS⟩)))
    · exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_compl.mpr hw1, hwS⟩)))
  · have hab : G_bip.Adj a b :=
      (hG_bip_adj a b).mpr (Or.inl ⟨inter_subset_left ha, sdiff_subset hb⟩)
    rcases (hforce hab.ne hD).resolve_left (hno_red_bip a b hab) with h1 | h2
    · exact False.elim ((mem_sdiff.mp hb).2 (Set.mem_toFinset.mpr
        ((C₁.mem_supp_congr_adj (show H_bip1.Adj a b from ⟨h1, hab⟩)).mp
          (Set.mem_toFinset.mp (mem_inter.mp ha).2))))
    · exact h2
  · have hab : G_bip.Adj a b :=
      (hG_bip_adj a b).mpr (Or.inl ⟨sdiff_subset ha, inter_subset_left hb⟩)
    rcases (hforce hab.ne hD).resolve_left (hno_red_bip a b hab) with h1 | h2
    · exact False.elim ((mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr
        ((C₁.mem_supp_congr_adj (show H_bip1.Adj a b from ⟨h1, hab⟩)).mpr
          (Set.mem_toFinset.mp (mem_inter.mp hb).2))))
    · exact h2

private lemma two_components_each_color_lift_contradiction
    {V K : Type*} [Fintype V] [DecidableEq V] (H : K → SimpleGraph V) (D : SimpleGraph V)
    [DecidableRel D.Adj] (W : Finset V) (G_bip : SimpleGraph W) (k₀ k₁ k₂ : K)
    {A₁ A₂ B₁ B₂ : Finset W} {M s : ℕ}
    (hs_lo : s ^ 2 ≤ Fintype.card V) (hWc_le : #Wᶜ ≤ 4 * s)
    (hD_card : D.edgeSet.ncard ≤ 3 * Fintype.card V)
    (h6M_lt11 : 6 * M + 11 * Fintype.card V < Nat.choose (Fintype.card V) 2)
    (hcov_top : ∀ u v : V, u ≠ v → D.Adj u v ∨ ∃ a : K, (H a).Adj u v)
    (hk_univ : ∀ k : K, k = k₀ ∨ k = k₁ ∨ k = k₂)
    (hM_le : ∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    (hD'_deg : ∀ u : W, (D.induce (W : Set V)).degree u ≤ 2 * s)
    (hdisc' : ∀ a : K, ¬ ((H a).induce (W : Set V)).Connected)
    (hforce : ∀ {u v : W}, u ≠ v → ¬ (D.induce (W : Set V)).Adj u v →
      ((H k₀).induce (W : Set V)).Adj u v ∨ ((H k₁).induce (W : Set V)).Adj u v ∨
        ((H k₂).induce (W : Set V)).Adj u v)
    (hG_bip_adj : ∀ u v : W, G_bip.Adj u v ↔ (u ∈ A₁ ∪ A₂ ∧ v ∈ B₁ ∪ B₂) ∨
      (u ∈ B₁ ∪ B₂ ∧ v ∈ A₁ ∪ A₂))
    (hno_red_bip : ∀ u v : W, G_bip.Adj u v → ¬ ((H k₀).induce (W : Set V)).Adj u v)
    (hdisjA : Disjoint A₁ A₂) (hdisjB : Disjoint B₁ B₂)
    (hA1_gt : 4 * s < #A₁) (hA2_gt : 4 * s < #A₂) (hB1_gt : 4 * s < #B₁) (hB2_gt : 4 * s < #B₂)
    (hpart : ∀ w : W, w ∈ A₁ ∨ w ∈ A₂ ∨ w ∈ B₁ ∨ w ∈ B₂)
    (hcross_blue1 : ∀ a ∈ A₁, ∀ b ∈ B₂, ¬ (D.induce (W : Set V)).Adj a b →
      ((H k₂).induce (W : Set V)).Adj a b)
    (hcross_blue2 : ∀ a ∈ A₂, ∀ b ∈ B₁, ¬ (D.induce (W : Set V)).Adj a b →
      ((H k₂).induce (W : Set V)).Adj a b) : False := by
  classical
  set n := Fintype.card V
  have hW_ne : Nonempty W := ⟨(Finset.card_pos.mp (by omega : 0 < #A₁)).choose⟩
  let H' : K → SimpleGraph W := fun a ↦ (H a).induce (W : Set V)
  let D' : SimpleGraph W := D.induce (W : Set V)
  obtain ⟨b₁, b₂, hb_ne, hbA1, hbB2, hbA2, hbB1, _⟩ :=
    two_components_of_bipartite_nondeg hD'_deg (hdisc' k₂) (by omega) (by omega) (by omega)
      (by omega) (fun w ↦ (hpart w).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
        fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)) hcross_blue1 hcross_blue2
  have hcross_green1 : ∀ a ∈ A₁, ∀ b ∈ B₁, ¬ D'.Adj a b → (H' k₁).Adj a b := fun a ha b hb hD ↦ by
    have hab : G_bip.Adj a b :=
      (hG_bip_adj a b).mpr (Or.inl ⟨mem_union_left _ ha, mem_union_left _ hb⟩)
    exact ((hforce hab.ne hD).resolve_left (hno_red_bip a b hab)).resolve_right
      (not_adj_of_ne_comp hb_ne (hbA1 ha) (hbB1 hb))
  have hcross_green2 : ∀ a ∈ A₂, ∀ b ∈ B₂, ¬ D'.Adj a b → (H' k₁).Adj a b := fun a ha b hb hD ↦ by
    have hab : G_bip.Adj a b :=
      (hG_bip_adj a b).mpr (Or.inl ⟨mem_union_right _ ha, mem_union_right _ hb⟩)
    exact ((hforce hab.ne hD).resolve_left (hno_red_bip a b hab)).resolve_right
      (not_adj_of_ne_comp hb_ne.symm (hbA2 ha) (hbB2 hb))
  obtain ⟨g₁, g₂, hg_ne, hgA1, hgB1, hgA2, hgB2, _⟩ :=
    two_components_of_bipartite_nondeg hD'_deg (hdisc' k₁) (by omega) (by omega) (by omega)
      (by omega) (fun w ↦ (hpart w).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr ∘ Or.inl)
        fun h ↦ h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)) hcross_green1 hcross_green2
  have hcross_redA : ∀ x ∈ A₁, ∀ y ∈ A₂, ¬ D'.Adj x y → (H' k₀).Adj x y := fun x hx y hy hD ↦ by
    have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisjA hx (h ▸ hy)
    exact (hforce hne hD).resolve_right fun h ↦ h.elim
      (not_adj_of_ne_comp hg_ne (hgA1 hx) (hgA2 hy))
      (not_adj_of_ne_comp hb_ne (hbA1 hx) (hbA2 hy))
  have hcross_redB : ∀ x ∈ B₁, ∀ y ∈ B₂, ¬ D'.Adj x y → (H' k₀).Adj x y := fun x hx y hy hD ↦ by
    have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisjB hx (h ▸ hy)
    exact (hforce hne hD).resolve_right fun h ↦ h.elim
      (not_adj_of_ne_comp hg_ne (hgB1 hx) (hgB2 hy))
      (not_adj_of_ne_comp hb_ne.symm (hbB1 hx) (hbB2 hy))
  obtain ⟨r₁, r₂, _, hrA1, hrA2, hrB1, hrB2, _⟩ :=
    two_components_of_bipartite_nondeg hD'_deg (hdisc' k₀) (by omega) (by omega) (by omega)
      (by omega) hpart hcross_redA hcross_redB
  let E_Wc : Set (Sym2 V) :=
    Sym2.map Subtype.val '' (⊤ : SimpleGraph ((W : Set V)ᶜ : Set V)).edgeSet
  have hWc_card : Fintype.card ((W : Set V)ᶜ : Set V) = #Wᶜ := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_compl.mpr x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.mem_compl.mp hv⟩, mem_univ _, rfl⟩)
  have hEWc_le : E_Wc.ncard ≤ 8 * n := by
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two, hWc_card]
    have hch := Nat.choose_le_choose 2 hWc_le
    have hmul : 4 * s * (4 * s - 1) ≤ 4 * s * (4 * s) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith only [hch, two_mul_choose_two_nat (4 * s), hmul, hs_lo]
  have hcov_lifted : ∀ (a : K) (c₁ c₂ : (H' a).ConnectedComponent),
      (∀ w : W, w ∈ c₁.supp ∨ w ∈ c₂.supp) →
      ((H a).edgeSet \ E_Wc).ncard ≤ 2 * M := fun a c₁ c₂ hcovW ↦ by
    let φ : H' a →g H a := (Embedding.induce (W : Set V)).toHom
    have hsubW : (W : Set V) ⊆ (c₁.map φ).supp ∪ (c₂.map φ).supp := fun v hv ↦ by
      rcases hcovW ⟨v, hv⟩ with h1 | h2
      · exact Or.inl (by
          change (H a).connectedComponentMk (φ ⟨v, hv⟩) = c₁.map φ
          rw [← ConnectedComponent.map_mk, (ConnectedComponent.mem_supp_iff c₁ _).mp h1])
      · exact Or.inr (by
          change (H a).connectedComponentMk (φ ⟨v, hv⟩) = c₂.map φ
          rw [← ConnectedComponent.map_mk, (ConnectedComponent.mem_supp_iff c₂ _).mp h2])
    exact (edgeSet_sdiff_compl_le_two_lifted_components hsubW).trans
      ((Nat.add_le_add (hM_le a (c₁.map φ)) (hM_le a (c₂.map φ))).trans_eq (Nat.two_mul M).symm)
  have hr_le : ((H k₀).edgeSet \ E_Wc).ncard ≤ 2 * M := hcov_lifted k₀ r₁ r₂ fun w ↦ by
    rcases hpart w with h | h | h | h
    · exact Or.inl (hrA1 h)
    · exact Or.inl (hrA2 h)
    · exact Or.inr (hrB1 h)
    · exact Or.inr (hrB2 h)
  have hg_le : ((H k₁).edgeSet \ E_Wc).ncard ≤ 2 * M := hcov_lifted k₁ g₁ g₂ fun w ↦ by
    rcases hpart w with h | h | h | h
    · exact Or.inl (hgA1 h)
    · exact Or.inr (hgA2 h)
    · exact Or.inl (hgB1 h)
    · exact Or.inr (hgB2 h)
  have hb_le : ((H k₂).edgeSet \ E_Wc).ncard ≤ 2 * M := hcov_lifted k₂ b₁ b₂ fun w ↦ by
    rcases hpart w with h | h | h | h
    · exact Or.inl (hbA1 h)
    · exact Or.inr (hbA2 h)
    · exact Or.inr (hbB1 h)
    · exact Or.inl (hbB2 h)
  have htop_sub : (⊤ : SimpleGraph V).edgeSet ⊆
      E_Wc ∪ (D.edgeSet ∪ (((H k₀).edgeSet \ E_Wc) ∪
        (((H k₁).edgeSet \ E_Wc) ∪ ((H k₂).edgeSet \ E_Wc)))) := by
    intro e he
    by_cases hE : e ∈ E_Wc
    · exact Or.inl hE
    · induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, top_adj] at he
      rcases hcov_top u v he with hD | ⟨a, ha⟩
      · exact Or.inr (Or.inl hD)
      · rcases hk_univ a with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨ha, hE⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hE⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hE⟩)))
  have htop_card : (⊤ : SimpleGraph V).edgeSet.ncard = Nat.choose n 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  have hle1 : (⊤ : SimpleGraph V).edgeSet.ncard ≤
      E_Wc.ncard + (D.edgeSet.ncard + (((H k₀).edgeSet \ E_Wc).ncard +
        (((H k₁).edgeSet \ E_Wc).ncard + ((H k₂).edgeSet \ E_Wc).ncard))) :=
    ((Set.ncard_le_ncard htop_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add_left ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)) _)) _)
  rw [htop_card] at hle1; omega

private lemma three_color_eulerian_component_bound
    {V K : Type*} [Fintype V] [Fintype K] (hK : Fintype.card K = 3)
    (H : K → SimpleGraph V) (D : SimpleGraph V)
    (hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b))
    (hdisjD : ∀ a : K, Disjoint (H a) D)
    (hcov_top : ∀ u v : V, u ≠ v → D.Adj u v ∨ ∃ a : K, (H a).Adj u v)
    (hn : 40000 ≤ Fintype.card V) (hD_card : D.edgeSet.ncard ≤ 3 * Fintype.card V) :
    ∃ (a : K) (c : (H a).ConnectedComponent),
      Nat.choose (Fintype.card V) 2 ≤
        6 * c.toSimpleGraph.edgeSet.ncard + 11 * Fintype.card V := by
  classical
  set n := Fintype.card V; set s := Nat.sqrt n
  have hs_lo : s ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hs_hi : n < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have hs : 200 ≤ s := by
    by_contra! hlt; have := Nat.pow_le_pow_left (show s + 1 ≤ 200 by omega) 2; omega
  have hn_ge : 200 * s ≤ n := by nlinarith only [hs, hs_lo]
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  have hn_le_2s2 : n ≤ 2 * s ^ 2 := by nlinarith only [hs, hs_hi]
  have hN_ge : 19000 * s ^ 2 ≤ Nat.choose n 2 := by
    nlinarith only [two_mul_choose_two_nat n,
      Nat.mul_le_mul hn_ge (show 199 * s ≤ n - 1 by omega)]
  have hsum_top : (∑ a : K, (H a).edgeSet.ncard) + D.edgeSet.ncard = Nat.choose n 2 := by
    have hcard_H : ∀ a : K, (H a).edgeSet.ncard = #(H a).edgeFinset :=
      fun a ↦ by rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hcard_D : D.edgeSet.ncard = #D.edgeFinset := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    simp_rw [hcard_H, hcard_D]
    have hbi : Set.PairwiseDisjoint (Finset.univ : Finset K) (fun a ↦ (H a).edgeFinset) :=
      fun a _ b _ hab ↦ disjoint_edgeFinset.mpr (hdisj hab)
    have hUD : Disjoint (Finset.univ.biUnion fun a : K ↦ (H a).edgeFinset) D.edgeFinset :=
      Finset.disjoint_left.mpr fun e heU heD ↦ by
        obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp heU
        exact (Finset.disjoint_left.mp (disjoint_edgeFinset.mpr (hdisjD a))) hea heD
    have hunion : (Finset.univ.biUnion fun a : K ↦ (H a).edgeFinset) ∪ D.edgeFinset =
        (⊤ : SimpleGraph V).edgeFinset := by
      ext e; induction e using Sym2.ind with | _ u v =>
      simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_edgeFinset, mem_edgeSet, top_adj]
      exact ⟨fun h ↦ h.elim (fun ⟨_, ha⟩ ↦ ha.ne) (fun hD ↦ hD.ne), fun h ↦ (hcov_top u v h).symm⟩
    rw [← Finset.card_biUnion hbi, ← Finset.card_union_of_disjoint hUD, hunion,
      card_edgeFinset_top_eq_card_choose_two]
  obtain ⟨M, hM_le, a_m, c_m, _⟩ := exists_max_component_edgeSet_ncard H
  by_contra! hcontra
  have h6M_lt11 : 6 * M + 11 * n < Nat.choose n 2 := by have := hcontra a_m c_m; omega
  have h6M_lt3 : 6 * M + 3 * n < Nat.choose n 2 := by omega
  have hno_big :=
    no_nearly_spanning_component hK H D hn_le_2s2 hN_ge hsum_top hD_card hM_le h6M_lt3
  obtain ⟨k₀, c₀, hc₀_lo, hc₀_hi⟩ := max_avg_deg_component_high_deg hK H (by omega : n ≤ 2 * n)
    (by change Nat.choose n 2 ≤ _; omega) hM_le h6M_lt3
  let W : Finset V := Finset.univ.filter fun v : V ↦ D.degree v ≤ 2 * s
  obtain ⟨hWc_le, hn'_lo, hn'_hi, hcov_top', hD'_deg, hD'_card, hM'_le, hdisc'⟩ :=
    high_deg_induced_bounds H D hs hs_hi hn_ge hcov_top hD_card hM_le hno_big
  obtain ⟨V₁, G_bip, k₁, k₂, hG_bip_mp, hG_bip_card, hG_bip_adj, hno_red_bip, hV₁V₂_ge,
      _, _, _, hk_univ, hbip_ge⟩ :=
    induced_bipartite_dominant_color hK H D W k₀ c₀ hs hn_ge hWc_le hn'_lo hc₀_lo hc₀_hi
      hcov_top' hD'_card
  have hforce : ∀ {u v : W}, u ≠ v → ¬ (D.induce (W : Set V)).Adj u v →
      ((H k₀).induce (W : Set V)).Adj u v ∨ ((H k₁).induce (W : Set V)).Adj u v ∨
        ((H k₂).induce (W : Set V)).Adj u v := fun huv hD ↦ by
    obtain ⟨k, hk⟩ := (hcov_top' _ _ huv).resolve_left hD
    rcases hk_univ k with rfl | rfl | rfl
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  obtain ⟨A₁, A₂, B₁, B₂, c₁_full, hA12_eq, hB12_eq, hdisjA, hdisjB, hA1_add_A2, hB1_add_B2,
      hA1_gt, hB1_gt, hA2_add_B2, hpart, hA1_c1, hB1_c1, hcross_blue1, hcross_blue2⟩ :=
    induced_bipartite_quad_bounds H D W V₁ G_bip k₀ k₁ k₂ hs hn_ge hn'_lo hn'_hi hG_bip_mp
      hG_bip_card hG_bip_adj hno_red_bip hV₁V₂_ge hforce hbip_ge hno_big
  by_cases hsmall : #A₂ ≤ 4 * s ∨ #B₂ ≤ 4 * s
  · rcases hsmall with hA2_le | hB2_le
    · exact small_side_contradiction hs hn_ge hn'_hi hD'_deg hD'_card (by omega)
        (P₁ := A₁) (P₂ := A₂) (Q₁ := B₁) (Q₂ := B₂)
        (hB12_eq ▸ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (mem_compl.mp h2) (hA12_eq ▸ mem_union_left _ h1))
        (by rw [hB12_eq]; exact card_le_univ _) (by rw [hA1_add_A2, hB12_eq]; exact hV₁V₂_ge)
        hA1_gt hA2_le (by omega) hA1_c1 (hM'_le k₁ c₁_full) (hM'_le k₂) hcross_blue1
        (fun a ha b hb hD ↦ by
          rw [hB12_eq] at hb
          have hab : G_bip.Adj a b :=
            (hG_bip_adj a b).mpr (Or.inl ⟨hA12_eq ▸ mem_union_left _ ha, hb⟩)
          exact (hforce hab.ne hD).resolve_left (hno_red_bip a b hab))
    · exact small_side_contradiction hs hn_ge hn'_hi hD'_deg hD'_card (by omega)
        (P₁ := B₁) (P₂ := B₂) (Q₁ := A₁) (Q₂ := A₂)
        (hA12_eq ▸ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (mem_compl.mp (hB12_eq ▸ mem_union_left _ h1)) h2)
        (by rw [hA12_eq]; exact card_le_univ _)
        (by rw [hB1_add_B2, hA12_eq, Nat.mul_comm #V₁ᶜ #V₁]; exact hV₁V₂_ge)
        hB1_gt hB2_le (by omega) hB1_c1 (hM'_le k₁ c₁_full) (hM'_le k₂)
        (fun b hb a ha hD ↦ (hcross_blue2 a ha b hb fun h ↦ hD h.symm).symm)
        (fun b hb a ha hD ↦ by
          rw [hA12_eq] at ha
          have hba : G_bip.Adj b a :=
            (hG_bip_adj b a).mpr (Or.inr ⟨hB12_eq ▸ mem_union_left _ hb, ha⟩)
          exact (hforce hba.ne hD).resolve_left (hno_red_bip b a hba))
  · push Not at hsmall; obtain ⟨hA2_gt, hB2_gt⟩ := hsmall
    exact two_components_each_color_lift_contradiction H D W G_bip k₀ k₁ k₂ hs_lo hWc_le hD_card
      h6M_lt11 hcov_top hk_univ hM_le hD'_deg hdisc' hforce
      (fun u v ↦ by rw [hA12_eq, hB12_eq]; exact hG_bip_adj u v)
      hno_red_bip hdisjA hdisjB hA1_gt hA2_gt hB1_gt hB2_gt hpart hcross_blue1 hcross_blue2

private lemma sixth_sub_linear_nonpos_of_le {n : ℕ} (hn : n ≤ 40000) :
    (Nat.choose n 2 : ℝ) / 6 - 3500 * (n : ℝ) ≤ 0 := by
  have hnR : (n : ℝ) ≤ 40000 := by exact_mod_cast hn
  nlinarith only [two_mul_choose_two_real n, hnR, Nat.cast_nonneg (α := ℝ) n]

private lemma exists_three_color_circuit_of_large
    {V K : Type*} [Fintype V] [Fintype K]
    (hn : 40000 ≤ Fintype.card V) (hK : Fintype.card K = 3)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) / 6 -
          2 * (Fintype.card V : ℝ) ≤ p.length := by
  classical
  set n := Fintype.card V
  obtain ⟨F, hF, heven⟩ := exists_edgeLabeling_deleteEdges_forest C
  let H : K → SimpleGraph V := fun a ↦ (C.labelGraph a).deleteEdges (F a).edgeSet
  let D : SimpleGraph V := ⨆ a : K, F a
  have hD_card : D.edgeSet.ncard ≤ 3 * n := by
    have hsub :
        D.edgeSet ⊆ (Finset.univ.biUnion fun a : K ↦ (F a).edgeFinset : Finset (Sym2 V)) := by
      intro e he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet, iSup_adj] at he; obtain ⟨a, ha⟩ := he
      exact mem_coe.mpr (mem_biUnion.mpr ⟨a, mem_univ a, mem_edgeFinset.mpr ha⟩)
    have h1 : D.edgeSet.ncard ≤ ∑ a : K, (F a).edgeSet.ncard :=
      ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)).trans
        (Finset.card_biUnion_le.trans_eq
          (Finset.sum_congr rfl fun a _ ↦ by rw [← coe_edgeFinset, Set.ncard_coe_finset]))
    have h2 : ∑ a : K, (F a).edgeSet.ncard ≤ 3 * (n - 1) :=
      (Finset.sum_le_sum fun a _ ↦ (hF a).2.2).trans_eq
        (by rw [Finset.sum_const, card_univ, hK, smul_eq_mul])
    omega
  have hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b) := fun a b hab ↦
    (C.pairwise_disjoint_labelGraph hab).mono ((C.labelGraph a).deleteEdges_le _)
      ((C.labelGraph b).deleteEdges_le _)
  have hdisjD : ∀ a : K, Disjoint (H a) D := fun a ↦
    SimpleGraph.disjoint_left.mpr fun _ _ ha hD ↦ by
      rw [iSup_adj] at hD; obtain ⟨b, hb⟩ := hD; rw [deleteEdges_adj] at ha
      by_cases hab : a = b
      · subst hab; exact ha.2 hb
      · exact (C.pairwise_disjoint_labelGraph hab).le_bot ⟨ha.1, (hF b).1 hb⟩
  have hcov_top : ∀ u v : V, u ≠ v → D.Adj u v ∨ ∃ a : K, (H a).Adj u v := fun u v huv ↦ by
    let a := C.get u v huv
    have ha : (C.labelGraph a).Adj u v := (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, rfl⟩
    by_cases hFa : (F a).Adj u v
    · exact Or.inl (by rw [iSup_adj]; exact ⟨a, hFa⟩)
    · exact Or.inr ⟨a, by rw [deleteEdges_adj]; exact ⟨ha, hFa⟩⟩
  obtain ⟨a, c, hc⟩ :=
    three_color_eulerian_component_bound hK H D hdisj hdisjD hcov_top hn hD_card
  have hc_pos : 0 < c.toSimpleGraph.edgeSet.ncard := by
    have h2n := two_mul_choose_two_nat n
    by_contra! h0
    change Nat.choose n 2 ≤ 6 * c.toSimpleGraph.edgeSet.ncard + 11 * n at hc
    have hmul : n * 23 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  obtain ⟨u, p, hp_circ, hp_len⟩ :=
    exists_monochromatic_circuit_of_deleteEdges C heven a c hc_pos
  refine ⟨a, u, p, hp_circ, ?_⟩
  rw [hp_len]
  have hreal : (Nat.choose n 2 : ℝ) ≤ 6 * (c.toSimpleGraph.edgeSet.ncard : ℝ) + 11 * (n : ℝ) := by
    exact_mod_cast hc
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Explicit `O(n)` three-color circuit Ramsey lower bound: for every finite vertex set `V` with
`7 ≤ |V|` and every 3-element color set `K`, every `K`-edge-coloring of the complete graph on `V`
contains a monochromatic circuit of length at least `choose |V| 2 / 6 - 3500 * |V|`. -/
theorem exists_three_coloring_circuit_ge_sixth_sub_explicit
    {V K : Type*} [Fintype V] [Fintype K]
    (hn : 7 ≤ Fintype.card V) (hK : Fintype.card K = 3)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) / 6 -
          3500 * (Fintype.card V : ℝ) ≤ p.length := by
  by_cases hbig : 40000 ≤ Fintype.card V
  · obtain ⟨a, u, p, hp, hlen⟩ := exists_three_color_circuit_of_large hbig hK C
    exact ⟨a, u, p, hp, by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]⟩
  · have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, u, p, hp, _⟩ :=
      exists_monochromatic_circuit_ge_inv_quad_sub_explicit (by omega) C
    exact ⟨a, u, p, hp, (sixth_sub_linear_nonpos_of_le (by omega)).trans (Nat.cast_nonneg _)⟩

/-- Existential `O(n)` three-color circuit Ramsey lower bound (`C(n, 2) / 6 - O(n) = n ^ 2 / 12 -
O(n)`) for `7 ≤ |V|`. -/
theorem exists_three_coloring_circuit_ge_sixth_sub :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V K : Type*} [Fintype V] [Fintype K],
        7 ≤ Fintype.card V → Fintype.card K = 3 →
        ∀ C' : TopEdgeLabeling V K,
          ∃ (a : K) (u : V) (p : (C'.labelGraph a).Walk u u),
            p.IsCircuit ∧
              (Nat.choose (Fintype.card V) 2 : ℝ) / 6 -
                C * (Fintype.card V : ℝ) ≤ p.length :=
  ⟨3500, by norm_num, fun hn hK C' ↦ exists_three_coloring_circuit_ge_sixth_sub_explicit hn hK C'⟩

/-- Explicit `O(n)` three-color closed-trail Ramsey lower bound valid for every nonempty finite
vertex set `V`. -/
theorem exists_three_coloring_closed_trail_ge_sixth_sub_explicit
    {V K : Type*} [Fintype V] [Nonempty V] [Fintype K]
    (hK : Fintype.card K = 3) (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsTrail ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) / 6 -
          3500 * (Fintype.card V : ℝ) ≤ p.length := by
  by_cases hn : 7 ≤ Fintype.card V
  · obtain ⟨a, u, p, hp, hlen⟩ := exists_three_coloring_circuit_ge_sixth_sub_explicit hn hK C
    exact ⟨a, u, p, hp.isTrail, hlen⟩
  · obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K)
    refine ⟨a, u, Walk.nil, Walk.IsTrail.nil, ?_⟩
    simpa only [Walk.length_nil, Nat.cast_zero] using sixth_sub_linear_nonpos_of_le (by omega)

/-- Existential `O(n)` three-color closed-trail Ramsey lower bound for all nonempty finite vertex
sets `V`. -/
theorem exists_three_coloring_closed_trail_ge_sixth_sub :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V K : Type*} [Fintype V] [Nonempty V] [Fintype K],
        Fintype.card K = 3 →
        ∀ C' : TopEdgeLabeling V K,
          ∃ (a : K) (u : V) (p : (C'.labelGraph a).Walk u u),
            p.IsTrail ∧
              (Nat.choose (Fintype.card V) 2 : ℝ) / 6 -
                C * (Fintype.card V : ℝ) ≤ p.length :=
  ⟨3500, by norm_num, fun hK C' ↦ exists_three_coloring_closed_trail_ge_sixth_sub_explicit hK C'⟩

/-- Asymptotic `1 / 6 - o(1)` three-color circuit Ramsey lower bound: for every `ε > 0`, there
exists `N₀ : ℕ` such that every `3`-edge-coloring of the complete graph on any finite vertex set
`V` with `N₀ ≤ |V|` contains a monochromatic circuit with at least `(1 / 6 - ε) * choose |V| 2`
edges. -/
theorem exists_three_coloring_circuit_ge_sixth_sub_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V K : Type*} [Fintype V] [Fintype K],
      N₀ ≤ Fintype.card V → Fintype.card K = 3 →
      ∀ C' : TopEdgeLabeling V K,
        ∃ (a : K) (u : V) (p : (C'.labelGraph a).Walk u u),
          p.IsCircuit ∧ (1 / 6 - ε) * (Nat.choose (Fintype.card V) 2 : ℝ) ≤ p.length := by
  let m : ℕ := Nat.ceil (14000 / ε)
  refine ⟨max 7 m, fun {V K} _ _ hn hK C' ↦ ?_⟩
  have hn7 : 7 ≤ Fintype.card V := (le_max_left _ _).trans hn
  obtain ⟨a, u, p, hp, hlen⟩ := exists_three_coloring_circuit_ge_sixth_sub_explicit hn7 hK C'
  refine ⟨a, u, p, hp, ?_⟩
  have hm_le : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right 7 m).trans hn
  have h14000 : 14000 ≤ ε * Fintype.card V := by
    rw [mul_comm]; exact (div_le_iff₀ hε).mp ((Nat.le_ceil (14000 / ε)).trans hm_le)
  have h2n := two_mul_choose_two_real (Fintype.card V)
  have hn_ge2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  have hch_ge : (Fintype.card V : ℝ) ^ 2 ≤ 4 * (Nat.choose (Fintype.card V) 2 : ℝ) := by
    nlinarith only [h2n, hn_ge2]
  have herr_le : 3500 * (Fintype.card V : ℝ) ≤ ε * (Nat.choose (Fintype.card V) 2 : ℝ) := by
    have h1 : 14000 * (Fintype.card V : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
      nlinarith only [h14000, hn_ge2]
    nlinarith only [h1, hch_ge, hε]
  linarith

end ThreeColorTrailLowerBound

/-! ### Part 2: Three-color trail and circuit upper bound and asymptotic tightness -/

section ThreeColorTrailUpperBound

/-- Three-color trail Ramsey upper bound: for every `n ≥ 46`, there exists a `3`-edge-coloring of
`K_n` in which every monochromatic trail (open or closed) has length at most
`⌈choose n 2 / 6⌉`. -/
theorem exists_three_coloring_all_trails_le_ceil_sixth {n : ℕ} (hn : 46 ≤ n) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
      ∀ (k : Fin 3) (u v : Fin n) (p : (C.labelGraph k).Walk u v),
        p.IsTrail → p.length ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  classical
  obtain ⟨C, hC⟩ := exists_three_coloring_component_le_ceil_sixth hn
  refine ⟨C, fun k u v p hp ↦ ?_⟩
  exact (isTrail_length_le_component_edgeFinset hp).trans
    (hC k ((C.labelGraph k).connectedComponentMk u))

/-- Three-color circuit Ramsey upper bound: for every `n ≥ 46`, there exists a `3`-edge-coloring of
`K_n` in which every monochromatic circuit has length at most `⌈choose n 2 / 6⌉`. -/
theorem exists_three_coloring_all_circuits_le_ceil_sixth {n : ℕ} (hn : 46 ≤ n) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
      ∀ (k : Fin 3) (u : Fin n) (p : (C.labelGraph k).Walk u u),
        p.IsCircuit → p.length ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  obtain ⟨C, hC⟩ := exists_three_coloring_all_trails_le_ceil_sixth hn
  exact ⟨C, fun k u p hp ↦ hC k u u p hp.isTrail⟩

/-- Asymptotic tightness of the three-color circuit and trail Ramsey number: for every `ε > 0`,
all sufficiently large `3`-edge-colored complete graphs contain a monochromatic circuit with at
least `(1 / 6 - ε) * choose n 2` edges, while for every `n ≥ 46` there exists a `3`-edge-coloring
of `K_n` whose every monochromatic trail has length at most `⌈choose n 2 / 6⌉`. -/
theorem three_coloring_circuit_asymptotically_tight :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ {V K : Type*} [Fintype V] [Fintype K],
        N₀ ≤ Fintype.card V → Fintype.card K = 3 →
        ∀ C' : TopEdgeLabeling V K,
          ∃ (a : K) (u : V) (p : (C'.labelGraph a).Walk u u),
            p.IsCircuit ∧ (1 / 6 - ε) * (Nat.choose (Fintype.card V) 2 : ℝ) ≤ p.length) ∧
      (∀ n : ℕ, 46 ≤ n → ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
        ∀ (k : Fin 3) (u v : Fin n) (p : (C.labelGraph k).Walk u v),
          p.IsTrail → p.length ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6)) :=
  ⟨exists_three_coloring_circuit_ge_sixth_sub_eps,
    fun _ hn ↦ exists_three_coloring_all_trails_le_ceil_sixth hn⟩

end ThreeColorTrailUpperBound

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness: confirms that every `3`-coloring of `K_7` contains a
monochromatic circuit and `K_46` admits a `3`-coloring whose every monochromatic trail has length at
most `⌈choose 46 2 / 6⌉ = 173`. -/
theorem threeColorTrailRamsey_nonvacuous_witness :
    (∀ C : TopEdgeLabeling (Fin 7) (Fin 3),
      ∃ (a : Fin 3) (u : Fin 7) (p : (C.labelGraph a).Walk u u), p.IsCircuit) ∧
    (∃ C : TopEdgeLabeling (Fin 46) (Fin 3),
      ∀ (k : Fin 3) (u v : Fin 46) (p : (C.labelGraph k).Walk u v),
        p.IsTrail → p.length ≤ 173) := by
  refine ⟨fun C ↦ ?_, ?_⟩
  · obtain ⟨a, u, p, hp, _⟩ :=
      exists_three_coloring_circuit_ge_sixth_sub_explicit (V := Fin 7) (K := Fin 3)
        (by decide) (by decide) C
    exact ⟨a, u, p, hp⟩
  · obtain ⟨C, hC⟩ := exists_three_coloring_all_trails_le_ceil_sixth (n := 46) (by decide)
    exact ⟨C, fun k u v p hp ↦ (hC k u v p hp).trans_eq nat_ceil_choose_46_div_six⟩

end NonVacuity

end Papers.arxiv_2111_13342
