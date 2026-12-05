module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernandez, Štefko Miklavič, Safet
   Penjić, "On certain regular nicely distance-balanced graphs", arXiv:2105.10655,
   https://arxiv.org/abs/2105.10655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10655.ValencyDiam
public import Papers.arxiv_2105_10655.CubicDiamFiveLow
public import Papers.arxiv_2105_10655.CubicDiamFourLow
public import PaperLib.Combinatorics.SimpleGraph.CubicTriangleFree

import Mathlib.Tactic.IntervalCases

/-!
# Cubic Diameter-Three Regular NDB Graphs: Layer Cardinalities and Triangle-Freeness

This module formalizes Proposition 5.6 (``) and Corollary 5.7 (``)
of Section 5.2 ("Case $d=3$") of Blas Fernández, Štefko Miklavič, and Safet Penjić, *On certain
regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1), under standard Lean axioms:

1. **Proposition 5.6 (``)** (`prop_5_6_ncard_distLayer_one_two`): in a finite
   `3`-regular graph with `G.diam = 3` and `G.IsNicelyDistanceBalancedWith 4`, every edge `x₀ ~ x₁`
   satisfies `(distLayer G x₁ x₀ 1 2).ncard = 2` and `(distLayer G x₁ x₀ 2 1).ncard = 2`.
2. **Corollary 5.7 (``)** (`distLayer_one_one_eq_empty_of_diam_eq_three` and
   `cor_5_7_cliqueFree_and_distLayer_three_three_empty`): under the same hypotheses, `G` is
   triangle-free (`G.CliqueFree 3`), `distLayer G x y 1 1 = ∅`, and `distLayer G x y 3 3 = ∅` for
   every edge `x ~ y`.

Theorem 5.8 (``) and the `10`-vertex exclusion live in
`Papers.arxiv_2105_10655.CubicDiamThree`.

## Main declarations

- `Papers.arxiv_2105_10655.prop_5_6_ncard_distLayer_one_two`
- `Papers.arxiv_2105_10655.distLayer_one_one_eq_empty_of_diam_eq_three`
- `Papers.arxiv_2105_10655.cor_5_7_cliqueFree_and_distLayer_three_three_empty`

## Source correspondence

- Proposition 5.6 (``): `prop_5_6_ncard_distLayer_one_two`.
- Corollary 5.7 (``): `distLayer_one_one_eq_empty_of_diam_eq_three` and
  `cor_5_7_cliqueFree_and_distLayer_three_three_empty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

section Helpers

variable {V : Type*}

private lemma ne_of_mem_distLayer {G : SimpleGraph V} {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : a ≠ b :=
  fun h ↦ Set.disjoint_left.mp (disjoint_distLayer hne) ha (h ▸ hb)

private lemma ncard_eq_two_of_mem [Finite V] {S : Set V} (h2 : S.ncard = 2) {a : V}
    (ha : a ∈ S) : ∃ b : V, b ≠ a ∧ S = {a, b} := by
  have hs1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), h2, Set.ncard_singleton]
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hs1
  have hbm : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  refine ⟨b, hbm.2, Set.Subset.antisymm (fun x hx ↦ ?_) ?_⟩
  · by_cases hxa : x = a
    · exact .inl hxa
    · exact .inr (Set.mem_singleton_iff.mp (hb ▸ ⟨hx, hxa⟩))
  · rintro x (rfl | rfl); exacts [ha, hbm.1]

private lemma exists_pair_of_ncard_eq_two [Finite V] {S : Set V} (h2 : S.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ S = {a, b} := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  obtain ⟨b, hba, hS⟩ := ncard_eq_two_of_mem h2 ha
  exact ⟨a, b, hba.symm, ha, hS ▸ Set.mem_insert_of_mem a rfl, hS⟩

private lemma not_adj_of_adj_cliqueFree_three {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) : ¬ G.Adj x y := by
  classical exact fun hxy ↦ htri {u, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)

private lemma dist_le_two_of_adj_adj {G : SimpleGraph V} (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : G.dist a c ≤ 2 := by
  have htri := hconn.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at htri; omega

private lemma dist_le_diam_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (a b : V) : G.dist a b ≤ G.diam := by
  have : Nonempty V := ⟨a⟩
  exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

private lemma dist_gt_one_of_not_adj {G : SimpleGraph V} (hconn : G.Connected) {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : 2 ≤ G.dist a b := by
  by_contra hlt2
  interval_cases hd : G.dist a b
  · exact hne (hconn.dist_eq_zero_iff.mp hd)
  · exact hnadj (dist_eq_one_iff_adj.mp hd)

private lemma ncard_four_eq {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]),
    Set.ncard_insert_of_notMem (by simp [*]), Set.ncard_pair hcd]

private lemma ncard_five_eq {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : ({a, b, c, d, e} : Set V).ncard = 5 := by
  rw [Set.ncard_insert_of_notMem (by simp [*]), ncard_four_eq hbc hbd hbe hcd hce hde]

private lemma closerSet_five_absurd [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 4) {a b : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ v₅ : V} (h1 : v₁ ∈ G.closerSet a b) (h2 : v₂ ∈ G.closerSet a b)
    (h3 : v₃ ∈ G.closerSet a b) (h4 : v₄ ∈ G.closerSet a b) (h5 : v₅ ∈ G.closerSet a b)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅) : False := by
  have hsub : ({v₁, v₂, v₃, v₄, v₅} : Set V) ⊆ G.closerSet a b := by
    rintro v (rfl | rfl | rfl | rfl | rfl); exacts [h1, h2, h3, h4, h5]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [ncard_five_eq h12 h13 h14 h15 h23 h24 h25 h34 h35 h45,
    hndb.ncard_closerSet_eq hab] at hle
  omega

private lemma closerSet_four_eq [Finite V] {G : SimpleGraph V}
    (hndb : G.IsNicelyDistanceBalancedWith 4) {a b : V} (hab : G.Adj a b)
    {v₁ v₂ v₃ v₄ : V} (h1 : v₁ ∈ G.closerSet a b) (h2 : v₂ ∈ G.closerSet a b)
    (h3 : v₃ ∈ G.closerSet a b) (h4 : v₄ ∈ G.closerSet a b)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    G.closerSet a b = {v₁, v₂, v₃, v₄} :=
  closerSet_eq_of_subset_ncard hndb hab
    (by rintro v (rfl | rfl | rfl | rfl); exacts [h1, h2, h3, h4])
    (by rw [ncard_four_eq h12 h13 h14 h23 h24 h34])

end Helpers

/-! ### 1. Layer Cardinalities and Triangle-Freeness at Diameter 3 (Propositions 5.6–5.7) -/

section PropFiveSixAndCorFiveSeven

variable {V : Type*}

/-- **Proposition 5.6 (``):** Let `G` be a finite `3`-regular graph with diameter `3`
that is nicely distance-balanced with index `4`. Then for every edge `x₀ ~ x₁` of `G`,
`(distLayer G x₁ x₀ 1 2).ncard = 2` and `(distLayer G x₁ x₀ 2 1).ncard = 2`. -/
theorem prop_5_6_ncard_distLayer_one_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x₀ x₁ : V} (hx01 : G.Adj x₀ x₁) :
    (distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2 := by
  have hconn := hndb.connected
  have h10 : G.Adj x₁ x₀ := hx01.symm
  have hdeg := degree_eq_one_add_ncard_distLayer hreg h10
  suffices h12 : (distLayer G x₁ x₀ 1 2).ncard = 2 by
    exact ⟨h12, by rw [← lemma_2_2 hreg h10, h12]⟩
  obtain ⟨h23_32, ⟨x₃, hx3_mem⟩⟩ := prop_4_4_distLayer_two_three_nonempty hreg hdiam hndb h10
  have hx3m := mem_distLayer.mp hx3_mem
  obtain ⟨x₂, hx32, hx12⟩ :=
    exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist x₃ x₁ = 2)
  have hx2_mem : x₂ ∈ distLayer G x₁ x₀ 1 2 := by
    have hb1 := dist_adj_bounds hconn hx32 x₀
    have hb2 := dist_adj_bounds hconn hx12.symm x₀
    rw [dist_eq_one_iff_adj.mpr h10] at hb2
    rw [mem_distLayer]
    exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hx12, by omega⟩
  have h12_pos : 0 < (distLayer G x₁ x₀ 1 2).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₂, hx2_mem⟩
  by_contra h12_ne2
  have h12_eq1 : (distLayer G x₁ x₀ 1 2).ncard = 1 := by omega
  have hD12 : distLayer G x₁ x₀ 1 2 = {x₂} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hx2_mem)
      (by rw [h12_eq1, Set.ncard_singleton]) (Set.toFinite _)).symm
  have hcl10 := ncard_closerSet_of_diam_eq_three hconn hdiam h10
  rw [hndb.ncard_closerSet_eq h10, h12_eq1] at hcl10
  have h23_eq2 : (distLayer G x₁ x₀ 2 3).ncard = 2 := by omega
  have h32_eq2 : (distLayer G x₁ x₀ 3 2).ncard = 2 := by omega
  have h11_eq1 : (distLayer G x₁ x₀ 1 1).ncard = 1 := by omega
  have h21_eq1 : (distLayer G x₁ x₀ 2 1).ncard = 1 := by omega
  obtain ⟨y₂, hy2_sing⟩ := Set.ncard_eq_one.mp h21_eq1
  obtain ⟨w, hw_sing⟩ := Set.ncard_eq_one.mp h11_eq1
  obtain ⟨u, hux3, hD23⟩ := ncard_eq_two_of_mem h23_eq2 hx3_mem
  obtain ⟨y₃, u₁, hy3u1, hy3_mem, hu1_mem, hD32⟩ := exists_pair_of_ncard_eq_two h32_eq2
  have hy2_mem : y₂ ∈ distLayer G x₁ x₀ 2 1 := hy2_sing ▸ Set.mem_singleton y₂
  have hw_mem : w ∈ distLayer G x₁ x₀ 1 1 := hw_sing ▸ Set.mem_singleton w
  have hu_mem : u ∈ distLayer G x₁ x₀ 2 3 := hD23 ▸ Set.mem_insert_of_mem x₃ rfl
  have hx0_L : x₀ ∈ distLayer G x₁ x₀ 1 0 :=
    distLayer_one_zero hconn h10 ▸ Set.mem_singleton x₀
  have hx1_L : x₁ ∈ distLayer G x₁ x₀ 0 1 :=
    distLayer_zero_one hconn h10 ▸ Set.mem_singleton x₁
  have hx23 : G.Adj x₂ x₃ := hx32.symm
  have hx2u : G.Adj x₂ u := by
    have hum := mem_distLayer.mp hu_mem
    obtain ⟨p, hup, hp1⟩ := exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist u x₁ = 2)
    have hb1 := dist_adj_bounds hconn hup x₀
    have hb2 := dist_adj_bounds hconn hp1.symm x₀
    rw [dist_eq_one_iff_adj.mpr h10] at hb2
    have hp_mem : p ∈ distLayer G x₁ x₀ 1 2 := by
      rw [mem_distLayer]; exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hp1, by omega⟩
    rw [hD12, Set.mem_singleton_iff] at hp_mem
    exact hp_mem ▸ hup.symm
  have hNx2 : G.neighborSet x₂ = {x₁, x₃, u} :=
    neighborSet_eq_triple hreg hx12 hx23 hx2u
      (ne_of_mem_distLayer hx1_L hx3_mem) (ne_of_mem_distLayer hx1_L hu_mem) hux3.symm
  have hadj_y2_of_32 : ∀ {q : V}, q ∈ distLayer G x₁ x₀ 3 2 → G.Adj y₂ q := fun {q} hq ↦ by
    have hqm := mem_distLayer.mp hq
    obtain ⟨p, hqp, hp0⟩ := exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist q x₀ = 2)
    have hb1 := dist_adj_bounds hconn hqp x₁
    have hb2 := dist_adj_bounds hconn hp0.symm x₁
    rw [dist_eq_one_iff_adj.mpr h10.symm] at hb2
    have hp_mem : p ∈ distLayer G x₁ x₀ 2 1 := by
      rw [mem_distLayer]; exact ⟨by omega, by exact_mod_cast dist_eq_one_iff_adj.mpr hp0⟩
    rw [hy2_sing, Set.mem_singleton_iff] at hp_mem
    exact hp_mem ▸ hqp.symm
  have hy2y3 : G.Adj y₂ y₃ := hadj_y2_of_32 hy3_mem
  have hy2u1 : G.Adj y₂ u₁ := hadj_y2_of_32 hu1_mem
  have hy2m := mem_distLayer.mp hy2_mem
  have hy20 : G.Adj y₂ x₀ := dist_eq_one_iff_adj.mp (by omega)
  have hNy2 : G.neighborSet y₂ = {x₀, y₃, u₁} :=
    neighborSet_eq_triple hreg hy20 hy2y3 hy2u1
      (ne_of_mem_distLayer hx0_L hy3_mem) (ne_of_mem_distLayer hx0_L hu1_mem) hy3u1
  have hwm := mem_distLayer.mp hw_mem
  have hw0 : G.Adj w x₀ := dist_eq_one_iff_adj.mp (by omega)
  have hw1 : G.Adj w x₁ := dist_eq_one_iff_adj.mp (by omega)
  obtain ⟨v, hwv, hv_ne0, hv_ne1⟩ := exists_third_neighbor hreg w x₀ x₁
  have hv_mem : v ∈ distLayer G x₁ x₀ 2 2 := by
    have hv_in := lemma_2_1_ii hconn h10 hw_mem hwv
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hv_in
    rcases hv_in with (((((h00 | h01) | h10') | h11) | h12) | h21) | h22
    · rw [distLayer_zero_zero hconn h10] at h00; exact h00.elim
    · rw [distLayer_zero_one hconn h10, Set.mem_singleton_iff] at h01; exact absurd h01 hv_ne1
    · rw [distLayer_one_zero hconn h10, Set.mem_singleton_iff] at h10'; exact absurd h10' hv_ne0
    · rw [hw_sing, Set.mem_singleton_iff] at h11; exact absurd h11 hwv.ne.symm
    · rw [hD12, Set.mem_singleton_iff] at h12
      have hwin : w ∈ G.neighborSet x₂ := h12 ▸ hwv.symm; rw [hNx2] at hwin
      rcases hwin with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer hw_mem hx1_L),
        absurd rfl (ne_of_mem_distLayer hw_mem hx3_mem),
        absurd rfl (ne_of_mem_distLayer hw_mem hu_mem)]
    · rw [hy2_sing, Set.mem_singleton_iff] at h21
      have hwin : w ∈ G.neighborSet y₂ := h21 ▸ hwv.symm; rw [hNy2] at hwin
      rcases hwin with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer hw_mem hx0_L),
        absurd rfl (ne_of_mem_distLayer hw_mem hy3_mem),
        absurd rfl (ne_of_mem_distLayer hw_mem hu1_mem)]
    · exact h22
  have hNw : G.neighborSet w = {x₀, x₁, v} :=
    neighborSet_eq_triple hreg hw0 hw1 hwv h10.ne' hv_ne0.symm hv_ne1.symm
  have hNx1 : G.neighborSet x₁ = {x₀, x₂, w} :=
    neighborSet_eq_triple hreg h10 hx12.symm hw1.symm
      (ne_of_mem_distLayer hx0_L hx2_mem) (ne_of_mem_distLayer hx0_L hw_mem)
      (ne_of_mem_distLayer hx2_mem hw_mem)
  have hNx0 : G.neighborSet x₀ = {x₁, w, y₂} :=
    neighborSet_eq_triple hreg h10.symm hw0.symm hy20.symm
      (ne_of_mem_distLayer hx1_L hw_mem) (ne_of_mem_distLayer hx1_L hy2_mem)
      (ne_of_mem_distLayer hw_mem hy2_mem)
  have hD22 : distLayer G x₁ x₀ 2 2 = {v} := by
    ext q; simp only [Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ hv_mem⟩
    have hqm := mem_distLayer.mp hq
    obtain ⟨p, hqp, hp1⟩ := exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist q x₁ = 2)
    have hp_in : p ∈ G.neighborSet x₁ := hp1.symm; rw [hNx1] at hp_in
    rcases hp_in with hpx0 | hpx2 | hpw
    · rw [hpx0] at hqp; rw [dist_eq_one_iff_adj.mpr hqp] at hqm; omega
    · have hqin : q ∈ G.neighborSet x₂ := (hpx2 ▸ hqp).symm; rw [hNx2] at hqin
      rcases hqin with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer hq hx1_L),
        absurd rfl (ne_of_mem_distLayer hq hx3_mem), absurd rfl (ne_of_mem_distLayer hq hu_mem)]
    · have hqin : q ∈ G.neighborSet w := (hpw ▸ hqp).symm; rw [hNw] at hqin
      rcases hqin with rfl | rfl | rfl
      exacts [absurd rfl (ne_of_mem_distLayer hq hx0_L),
        absurd rfl (ne_of_mem_distLayer hq hx1_L), rfl]
  by_cases hu3 : G.Adj u x₃
  · obtain ⟨z₁, huz1, hz1_ne2, hz1_ne3⟩ := exists_third_neighbor hreg u x₂ x₃
    obtain ⟨z₂, hx3z2, hz2_ne2, hz2_neu⟩ := exists_third_neighbor hreg x₃ x₂ u
    have hz12 : z₁ ≠ z₂ := by
      intro heq; subst heq
      have hNu : G.neighborSet u = {x₂, x₃, z₁} :=
        neighborSet_eq_triple hreg hx2u.symm hu3 huz1 (ne_of_mem_distLayer hx2_mem hx3_mem)
          hz1_ne2.symm hz1_ne3.symm
      have hdisj : G.neighborSet u ∩ G.closerSet u x₃ = ∅ := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq hcl; rw [hNu] at hq; rw [hconn.mem_closerSet_iff] at hcl
        rcases hq with rfl | rfl | rfl
        · rw [dist_eq_one_iff_adj.mpr hx2u, dist_eq_one_iff_adj.mpr hx23] at hcl; omega
        · rw [SimpleGraph.dist_self] at hcl; omega
        · rw [dist_eq_one_iff_adj.mpr huz1.symm, dist_eq_one_iff_adj.mpr hx3z2.symm] at hcl; omega
      have hsing := closerSet_eq_singleton_of_neighborSet_disjoint hconn hux3 hdisj
      have hcl := hndb.ncard_closerSet_eq hu3
      rw [hsing, Set.ncard_singleton] at hcl; omega
    have hz_layer : ∀ {a z : V}, a ∈ distLayer G x₁ x₀ 2 3 → G.Adj a z →
        z ≠ x₂ → z ≠ x₃ → z ≠ u → z = v ∨ z ∈ distLayer G x₁ x₀ 3 2 ∪ distLayer G x₁ x₀ 3 3 :=
      fun {a z} ha haz hz2 hz3 hzu ↦ by
        have hz_in := lemma_2_1_iii hconn h10 (i := 3) (by simpa using ha) haz
        simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hz_in
        rcases hz_in with ((((h12 | h22) | h23) | h32) | h33) | h34
        · rw [hD12, Set.mem_singleton_iff] at h12; exact absurd h12 hz2
        · rw [hD22, Set.mem_singleton_iff] at h22; exact .inl h22
        · rw [hD23, Set.mem_insert_iff, Set.mem_singleton_iff] at h23
          rcases h23 with rfl | rfl; exacts [absurd rfl hz3, absurd rfl hzu]
        · exact .inr (.inl h32)
        · exact .inr (.inr h33)
        · rw [distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)] at h34
          exact h34.elim
    have hz1_or := hz_layer hu_mem huz1 hz1_ne2 hz1_ne3 (fun h ↦ huz1.ne h.symm)
    have hz2_or := hz_layer hx3_mem hx3z2 hz2_ne2 (fun h ↦ hx3z2.ne h.symm) hz2_neu
    have hadj_v : ∀ {a b : V}, a ∈ distLayer G x₁ x₀ 2 3 → b ∈ distLayer G x₁ x₀ 2 3 →
        a ≠ b → G.Adj a b → G.Adj x₂ a → G.Adj x₂ b → G.Adj a v → False :=
      fun {a b} ha hb hab hba hx2a hx2b hav ↦ by
        have hNx2' : G.neighborSet x₂ = {x₁, a, b} :=
          neighborSet_eq_triple hreg hx12 hx2a hx2b
            (ne_of_mem_distLayer hx1_L ha) (ne_of_mem_distLayer hx1_L hb) hab
        have hw_not_cl : w ∉ G.closerSet x₂ a := by
          rw [hconn.mem_closerSet_iff]
          have hwa := dist_le_two_of_adj_adj hconn hwv hav.symm
          have hw2 : 2 ≤ G.dist w x₂ := dist_gt_one_of_not_adj hconn
            (ne_of_mem_distLayer hw_mem hx2_mem) fun h ↦ by
            have hwin : w ∈ G.neighborSet x₂ := h.symm; rw [hNx2] at hwin
            rcases hwin with rfl | rfl | rfl
            exacts [absurd rfl (ne_of_mem_distLayer hw_mem hx1_L),
              absurd rfl (ne_of_mem_distLayer hw_mem hx3_mem),
              absurd rfl (ne_of_mem_distLayer hw_mem hu_mem)]
          omega
        have hsub : G.closerSet x₂ a ⊆ {x₂, x₁, x₀} := by
          refine closerSet_subset_of_closed hconn (.inl rfl) fun s hs t ⟨hst, ht_cl⟩ ↦ ?_
          have ht_lt := hconn.mem_closerSet_iff.mp ht_cl
          rcases hs with hsx2 | hsx1 | hsx0
          · have htin : t ∈ G.neighborSet x₂ := hsx2 ▸ hst; rw [hNx2'] at htin
            rcases htin with rfl | rfl | rfl
            · exact .inr (.inl rfl)
            · simp at ht_lt
            · rw [dist_eq_one_iff_adj.mpr hx2b.symm, dist_eq_one_iff_adj.mpr hba.symm] at ht_lt
              omega
          · have htin : t ∈ G.neighborSet x₁ := hsx1 ▸ hst; rw [hNx1] at htin
            rcases htin with rfl | rfl | rfl
            · exact .inr (.inr rfl)
            · exact .inl rfl
            · exact absurd ht_cl hw_not_cl
          · have htin : t ∈ G.neighborSet x₀ := hsx0 ▸ hst; rw [hNx0] at htin
            rcases htin with rfl | rfl | hty2
            · exact .inr (.inl rfl)
            · exact absurd ht_cl hw_not_cl
            · exfalso
              have hya := hdiam ▸ dist_le_diam_of_finite hconn y₂ a
              have hy_lt := hconn.mem_closerSet_iff.mp (hty2 ▸ ht_cl)
              have hy_ge3 : 3 ≤ G.dist y₂ x₂ := by
                by_contra hlt3
                have hne : y₂ ≠ x₂ := ne_of_mem_distLayer hy2_mem hx2_mem
                have hnadj : ¬ G.Adj y₂ x₂ := fun h ↦ by
                  have hin : y₂ ∈ G.neighborSet x₂ := h.symm; rw [hNx2] at hin
                  rcases hin with rfl | rfl | rfl
                  exacts [absurd rfl (ne_of_mem_distLayer hy2_mem hx1_L),
                    absurd rfl (ne_of_mem_distLayer hy2_mem hx3_mem),
                    absurd rfl (ne_of_mem_distLayer hy2_mem hu_mem)]
                have hy2_2 : G.dist y₂ x₂ = 2 := by
                  have := dist_gt_one_of_not_adj hconn hne hnadj; omega
                obtain ⟨q, hyq, hx2q⟩ := exists_common_neighbor_of_dist_eq_two hconn hy2_2
                have hqin : q ∈ G.neighborSet x₂ := hx2q.symm; rw [hNx2'] at hqin
                have ham := mem_distLayer.mp ha; have hbm := mem_distLayer.mp hb
                rcases hqin with rfl | rfl | rfl
                · rw [dist_eq_one_iff_adj.mpr hyq] at hy2m; omega
                · have := dist_adj_bounds hconn hyq x₀; omega
                · have := dist_adj_bounds hconn hyq x₀; omega
              omega
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hc3 : ({x₂, x₁, x₀} : Set V).ncard ≤ 3 :=
          (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (by simp)) 1)
        rw [hndb.ncard_closerSet_eq hx2a] at hle; omega
    rcases hz1_or with rfl | hz1_L
    · exact hadj_v hu_mem hx3_mem hux3 hu3 hx2u hx23 huz1
    · rcases hz2_or with rfl | hz2_L
      · exact hadj_v hx3_mem hu_mem hux3.symm hu3.symm hx23 hx2u hx3z2
      · have hz1_cl : z₁ ∈ G.closerSet x₂ x₁ := mem_closerSet_of_dist_lt hconn (by
          have h12d := dist_le_two_of_adj_adj hconn huz1.symm hx2u.symm
          rcases hz1_L with h | h <;> { have hm := mem_distLayer.mp h; omega })
        have hz2_cl : z₂ ∈ G.closerSet x₂ x₁ := mem_closerSet_of_dist_lt hconn (by
          have h12d := dist_le_two_of_adj_adj hconn hx3z2.symm hx23.symm
          rcases hz2_L with h | h <;> { have hm := mem_distLayer.mp h; omega })
        have hz_ne_layer : ∀ {z : V}, z ∈ distLayer G x₁ x₀ 3 2 ∪ distLayer G x₁ x₀ 3 3 →
            z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ u := fun hz ↦ by
          rcases hz with h | h <;>
            exact ⟨ne_of_mem_distLayer h hx2_mem (by decide),
              ne_of_mem_distLayer h hx3_mem (by decide), ne_of_mem_distLayer h hu_mem (by decide)⟩
        have hz1_ne := hz_ne_layer hz1_L; have hz2_ne := hz_ne_layer hz2_L
        exact closerSet_five_absurd hndb hx12 (self_mem_closerSet_of_ne hx12.ne)
          (mem_closerSet_of_dist_lt hconn (by
            rw [dist_eq_one_iff_adj.mpr hx23.symm]; omega))
          (mem_closerSet_of_dist_lt hconn (by
            have := mem_distLayer.mp hu_mem
            rw [dist_eq_one_iff_adj.mpr hx2u.symm]; omega))
          hz1_cl hz2_cl
          (ne_of_mem_distLayer hx2_mem hx3_mem) (ne_of_mem_distLayer hx2_mem hu_mem)
          hz1_ne.1.symm hz2_ne.1.symm hux3.symm hz1_ne.2.1.symm hz2_ne.2.1.symm
          hz1_ne.2.2.symm hz2_ne.2.2.symm hz12
  · have h_adj_v : ∀ {a b : V}, a ∈ distLayer G x₁ x₀ 2 3 → b ∈ distLayer G x₁ x₀ 2 3 →
        a ≠ b → ¬ G.Adj a b → G.Adj x₂ a → G.Adj x₂ b → G.Adj a v :=
      fun {a b} ha hb hab hnab hx2a hx2b ↦ by
        have hcl_eq : G.closerSet x₂ a = {x₂, b, x₁, x₀} :=
          closerSet_four_eq hndb hx2a (self_mem_closerSet_of_ne hx2a.ne)
            (mem_closerSet_of_dist_lt hconn (by
              rw [dist_eq_one_iff_adj.mpr hx2b.symm]
              have := dist_gt_one_of_not_adj hconn hab.symm fun h ↦ hnab h.symm; omega))
            (mem_closerSet_of_dist_lt hconn (by
              have ham := mem_distLayer.mp ha
              rw [G.dist_comm (u := x₁) (v := a), dist_eq_one_iff_adj.mpr hx12.symm]; omega))
            (mem_closerSet_of_dist_lt hconn (by
              have hx2m := mem_distLayer.mp hx2_mem
              have ham := mem_distLayer.mp ha
              rw [G.dist_comm (u := x₀) (v := x₂), G.dist_comm (u := x₀) (v := a)]; omega))
            (ne_of_mem_distLayer hx2_mem hb) (ne_of_mem_distLayer hx2_mem hx1_L)
            (ne_of_mem_distLayer hx2_mem hx0_L) (ne_of_mem_distLayer hb hx1_L)
            (ne_of_mem_distLayer hb hx0_L) (ne_of_mem_distLayer hx1_L hx0_L)
        have hw_not_cl : w ∉ G.closerSet x₂ a := by
          rw [hcl_eq]; rintro (rfl | rfl | rfl | rfl)
          exacts [absurd rfl (ne_of_mem_distLayer hw_mem hx2_mem),
            absurd rfl (ne_of_mem_distLayer hw_mem hb),
            absurd rfl (ne_of_mem_distLayer hw_mem hx1_L),
            absurd rfl (ne_of_mem_distLayer hw_mem hx0_L)]
        rw [hconn.mem_closerSet_iff] at hw_not_cl
        have hw2 := dist_le_two_of_adj_adj hconn hw1 hx12.symm
        have hwa_ge2 : 2 ≤ G.dist w a := dist_gt_one_of_not_adj hconn
          (ne_of_mem_distLayer hw_mem ha) fun h ↦ by
          have hin : a ∈ G.neighborSet w := h; rw [hNw] at hin
          rcases hin with rfl | rfl | rfl
          exacts [absurd rfl (ne_of_mem_distLayer ha hx0_L),
            absurd rfl (ne_of_mem_distLayer ha hx1_L),
            absurd rfl (ne_of_mem_distLayer ha hv_mem)]
        obtain ⟨c, hwc, hac⟩ :=
          exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist w a = 2)
        have hcin : c ∈ G.neighborSet w := hwc; rw [hNw] at hcin
        have ham := mem_distLayer.mp ha
        rcases hcin with hcx0 | hcx1 | rfl
        · rw [hcx0] at hac; rw [dist_eq_one_iff_adj.mpr hac.symm] at ham; omega
        · rw [hcx1] at hac; rw [dist_eq_one_iff_adj.mpr hac.symm] at ham; omega
        · exact hac.symm
    have hx3v : G.Adj x₃ v := h_adj_v hx3_mem hu_mem hux3.symm (fun h ↦ hu3 h.symm) hx23 hx2u
    have huv : G.Adj u v := h_adj_v hu_mem hx3_mem hux3 hu3 hx2u hx23
    have hNv : G.neighborSet v = {w, x₃, u} :=
      neighborSet_eq_triple hreg hwv.symm hx3v.symm huv.symm
        (ne_of_mem_distLayer hw_mem hx3_mem) (ne_of_mem_distLayer hw_mem hu_mem) hux3.symm
    have h33_sub : distLayer G x₁ x₀ 3 3 ⊆ G.closerSet x₂ x₁ := fun z hz ↦ by
      have hzm := mem_distLayer.mp hz
      obtain ⟨p, hzp, hp1⟩ := exists_pred_dist_left hconn (by omega : G.dist z x₁ = 3)
      have hb0 := dist_adj_bounds hconn hzp x₀
      have hp0_le : G.dist p x₀ ≤ 3 := hdiam ▸ dist_le_diam_of_finite hconn p x₀
      have hp_or : p ∈ distLayer G x₁ x₀ 2 2 ∨ p ∈ distLayer G x₁ x₀ 2 3 := by
        rcases (by omega : G.dist p x₀ = 2 ∨ G.dist p x₀ = 3) with h2 | h3
        · exact .inl (mem_distLayer.mpr ⟨by omega, by exact_mod_cast h2⟩)
        · exact .inr (mem_distLayer.mpr ⟨by omega, by exact_mod_cast h3⟩)
      have hp23 : p ∈ distLayer G x₁ x₀ 2 3 := by
        rcases hp_or with hp22 | hp23
        · rw [hD22, Set.mem_singleton_iff] at hp22
          have hzin : z ∈ G.neighborSet v := (hp22 ▸ hzp).symm; rw [hNv] at hzin
          rcases hzin with rfl | rfl | rfl
          exacts [absurd rfl (ne_of_mem_distLayer hz hw_mem),
            absurd rfl (ne_of_mem_distLayer hz hx3_mem),
            absurd rfl (ne_of_mem_distLayer hz hu_mem)]
        · exact hp23
      rw [hD23, Set.mem_insert_iff, Set.mem_singleton_iff] at hp23
      have hz2 : G.dist z x₂ ≤ 2 := by
        rcases hp23 with rfl | rfl
        exacts [dist_le_two_of_adj_adj hconn hzp hx32, dist_le_two_of_adj_adj hconn hzp hx2u.symm]
      exact mem_closerSet_of_dist_lt hconn (by omega)
    have h33_le1 : (distLayer G x₁ x₀ 3 3).ncard ≤ 1 := by
      have hsub : {x₂, x₃, u} ∪ distLayer G x₁ x₀ 3 3 ⊆ G.closerSet x₂ x₁ :=
        Set.union_subset (by
          rintro q (rfl | rfl | rfl)
          · exact self_mem_closerSet_of_ne hx12.ne
          · exact mem_closerSet_of_dist_lt hconn (by
              rw [dist_eq_one_iff_adj.mpr hx23.symm]; omega)
          · have := mem_distLayer.mp hu_mem
            exact mem_closerSet_of_dist_lt hconn (by
              rw [dist_eq_one_iff_adj.mpr hx2u.symm]; omega)) h33_sub
      have hdisj : Disjoint ({x₂, x₃, u} : Set V) (distLayer G x₁ x₀ 3 3) := by
        rw [Set.disjoint_left]; rintro q (rfl | rfl | rfl) hq
        exacts [ne_of_mem_distLayer hx2_mem hq (by decide) rfl,
          ne_of_mem_distLayer hx3_mem hq (by decide) rfl,
          ne_of_mem_distLayer hu_mem hq (by decide) rfl]
      have hc3 : ({x₂, x₃, u} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by
            rintro (h | h) <;> [exact ne_of_mem_distLayer hx2_mem hx3_mem (by decide) h;
              exact ne_of_mem_distLayer hx2_mem hu_mem (by decide) h]),
          Set.ncard_pair hux3.symm]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj, hc3, hndb.ncard_closerSet_eq hx12] at hle; omega
    have h33_eq0 : (distLayer G x₁ x₀ 3 3).ncard = 0 := by
      have hpart := G.ncard_closerSet_add_ncard_closerSet_add_ncard_equidistantSet x₁ x₀
      have heq := ncard_equidistantSet_of_diam_eq_three hconn hdiam h10
      rw [hndb.ncard_closerSet_eq h10, hndb.ncard_closerSet_symm_eq h10, heq,
        Nat.card_eq_fintype_card, h11_eq1, show (distLayer G x₁ x₀ 2 2).ncard = 1 by
          rw [hD22, Set.ncard_singleton]] at hpart
      obtain ⟨m, hm⟩ := even_card_of_isRegularOfDegree_odd hreg (by decide : Odd 3)
      omega
    have hD33 : distLayer G x₁ x₀ 3 3 = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp h33_eq0
    have h_to_32 : ∀ {a b : V}, a ∈ distLayer G x₁ x₀ 2 3 → b ∈ distLayer G x₁ x₀ 2 3 →
        a ≠ b → ¬ G.Adj a b → G.Adj a x₂ → G.Adj a v →
        ∃ q ∈ distLayer G x₁ x₀ 3 2, G.Adj a q := fun {a b} ha hb hab hnab hax2 hav ↦ by
      obtain ⟨q, haq, hqx2, hqv⟩ := exists_third_neighbor hreg a x₂ v
      have hq_in := lemma_2_1_iii hconn h10 (i := 3) (by simpa using ha) haq
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hq_in
      rcases hq_in with ((((h12 | h22) | h23) | h32) | h33) | h34
      · rw [hD12, Set.mem_singleton_iff] at h12; exact absurd h12 hqx2
      · rw [hD22, Set.mem_singleton_iff] at h22; exact absurd h22 hqv
      · rw [hD23, Set.mem_insert_iff, Set.mem_singleton_iff] at h23
        have hba : q = x₃ ∨ q = u := h23
        have hba' : b ∈ ({x₃, u} : Set V) := hD23 ▸ hb
        have ha' : a ∈ ({x₃, u} : Set V) := hD23 ▸ ha
        rcases ha' with rfl | rfl <;> rcases hba' with rfl | rfl
        · exact absurd rfl hab
        · rcases hba with rfl | rfl
          exacts [absurd rfl haq.ne, absurd haq hnab]
        · rcases hba with rfl | rfl
          exacts [absurd haq hnab, absurd rfl haq.ne]
        · exact absurd rfl hab
      · exact ⟨q, h32, haq⟩
      · rw [hD33] at h33; exact h33.elim
      · rw [distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)] at h34
        exact h34.elim
    obtain ⟨qx3, hqx3_L, hx3q⟩ := h_to_32 hx3_mem hu_mem hux3.symm (fun h ↦ hu3 h.symm) hx32 hx3v
    obtain ⟨qu, hqu_L, huq⟩ := h_to_32 hu_mem hx3_mem hux3 hu3 hx2u.symm huv
    have hx3_cl : x₃ ∈ G.closerSet y₂ x₀ := mem_closerSet_of_dist_lt hconn (by
      have := dist_le_two_of_adj_adj hconn hx3q (hadj_y2_of_32 hqx3_L).symm
      omega)
    have hu_cl : u ∈ G.closerSet y₂ x₀ := mem_closerSet_of_dist_lt hconn (by
      have := dist_le_two_of_adj_adj hconn huq (hadj_y2_of_32 hqu_L).symm
      have := mem_distLayer.mp hu_mem
      omega)
    exact closerSet_five_absurd hndb hy20 (self_mem_closerSet_of_ne hy20.ne)
      (mem_closerSet_of_dist_lt hconn (by
        have := mem_distLayer.mp hy3_mem
        rw [dist_eq_one_iff_adj.mpr hy2y3.symm]; omega))
      (mem_closerSet_of_dist_lt hconn (by
        have := mem_distLayer.mp hu1_mem
        rw [dist_eq_one_iff_adj.mpr hy2u1.symm]; omega))
      hx3_cl hu_cl
      (ne_of_mem_distLayer hy2_mem hy3_mem) (ne_of_mem_distLayer hy2_mem hu1_mem)
      (ne_of_mem_distLayer hy2_mem hx3_mem) (ne_of_mem_distLayer hy2_mem hu_mem)
      hy3u1 (ne_of_mem_distLayer hy3_mem hx3_mem) (ne_of_mem_distLayer hy3_mem hu_mem)
      (ne_of_mem_distLayer hu1_mem hx3_mem) (ne_of_mem_distLayer hu1_mem hu_mem) hux3.symm

/-- Layer `distLayer G x y 1 1` is empty along every edge `x ~ y` in a finite `3`-regular
nicely distance-balanced graph of diameter `3` and index `4`. -/
theorem distLayer_one_one_eq_empty_of_diam_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x y : V} (hxy : G.Adj x y) :
    distLayer G x y 1 1 = ∅ := by
  have hdeg := degree_eq_one_add_ncard_distLayer hreg hxy
  have h12 := (prop_5_6_ncard_distLayer_one_two hreg hdiam hndb hxy.symm).1
  exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)

/-- **Corollary 5.7 (``):** Every finite `3`-regular graph with `G.diam = 3` and
`G.IsNicelyDistanceBalancedWith 4` is triangle-free (`G.CliqueFree 3`) and satisfies
`distLayer G x y 3 3 = ∅` for every edge `x ~ y`. -/
theorem cor_5_7_cliqueFree_and_distLayer_three_three_empty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) :
    G.CliqueFree 3 ∧ ∀ x y : V, G.Adj x y → distLayer G x y 3 3 = ∅ := by
  have htri : G.CliqueFree 3 := by
    classical
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hc11 : c ∈ distLayer G a b 1 1 := by
      rw [mem_distLayer]
      exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr (hs.isClique (by simp) (by simp) hac).symm,
        by exact_mod_cast dist_eq_one_iff_adj.mpr (hs.isClique (by simp) (by simp) hbc).symm⟩
    rw [distLayer_one_one_eq_empty_of_diam_eq_three hreg hdiam hndb
      (hs.isClique (by simp) (by simp) hab)] at hc11
    exact hc11
  refine ⟨htri, fun x y hxy ↦ ?_⟩
  have hconn := hndb.connected
  have h56 := prop_5_6_ncard_distLayer_one_two hreg hdiam hndb hxy.symm
  have hcl_xy := ncard_closerSet_of_diam_eq_three hconn hdiam hxy
  have hcl_yx := ncard_closerSet_symm_of_diam_eq_three hconn hdiam hxy
  rw [hndb.ncard_closerSet_eq hxy, h56.1] at hcl_xy
  rw [hndb.ncard_closerSet_symm_eq hxy, h56.2] at hcl_yx
  obtain ⟨a₂₃, ha23_sing⟩ := Set.ncard_eq_one.mp (by omega : (distLayer G x y 2 3).ncard = 1)
  obtain ⟨a₃₂, ha32_sing⟩ := Set.ncard_eq_one.mp (by omega : (distLayer G x y 3 2).ncard = 1)
  have hz_nbrs : ∀ {z : V}, z ∈ distLayer G x y 3 3 → G.Adj z a₂₃ ∧ G.Adj z a₃₂ ∧
      (∀ w, G.Adj z w → w ∈ distLayer G x y 2 3 ∪ distLayer G x y 3 2 ∪ distLayer G x y 3 3) := by
    intro z hz
    have hw_not_22 : ∀ {w : V}, G.Adj z w → w ∉ distLayer G x y 2 2 := by
      intro w hzw hw22
      have hwm := mem_distLayer.mp hw22
      have h11_emp := distLayer_one_one_eq_empty_of_diam_eq_three hreg hdiam hndb hxy
      obtain ⟨u, hwu, hux⟩ :=
        exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist w x = 2)
      obtain ⟨v, hwv, hvy⟩ :=
        exists_common_neighbor_of_dist_eq_two hconn (by omega : G.dist w y = 2)
      have hu12 : u ∈ distLayer G x y 1 2 := by
        have hb := dist_adj_bounds hconn hux.symm y
        rw [dist_eq_one_iff_adj.mpr hxy] at hb
        have hne0 : G.dist u y ≠ 0 := fun h0 ↦ by
          have h1 := dist_eq_one_iff_adj.mpr hwu
          rw [hconn.dist_eq_zero_iff.mp h0] at h1; omega
        have hne1 : G.dist u y ≠ 1 := fun h1 ↦ by
          have hmem : u ∈ distLayer G x y 1 1 := by
            rw [mem_distLayer]
            exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hux, by exact_mod_cast h1⟩
          rw [h11_emp] at hmem; exact hmem
        rw [mem_distLayer]
        exact ⟨by exact_mod_cast dist_eq_one_iff_adj.mpr hux, by omega⟩
      have hv21 : v ∈ distLayer G x y 2 1 := by
        have hb := dist_adj_bounds hconn hvy.symm x
        rw [dist_eq_one_iff_adj.mpr hxy.symm] at hb
        have hne0 : G.dist v x ≠ 0 := fun h0 ↦ by
          have h1 := dist_eq_one_iff_adj.mpr hwv
          rw [hconn.dist_eq_zero_iff.mp h0] at h1; omega
        have hne1 : G.dist v x ≠ 1 := fun h1 ↦ by
          have hmem : v ∈ distLayer G x y 1 1 := by
            rw [mem_distLayer]
            exact ⟨by exact_mod_cast h1, by exact_mod_cast dist_eq_one_iff_adj.mpr hvy⟩
          rw [h11_emp] at hmem; exact hmem
        rw [mem_distLayer]
        exact ⟨by omega, by exact_mod_cast dist_eq_one_iff_adj.mpr hvy⟩
      have hx01 : x ∈ distLayer G x y 0 1 := distLayer_zero_one hconn hxy ▸ Set.mem_singleton x
      have hy10 : y ∈ distLayer G x y 1 0 := distLayer_one_zero hconn hxy ▸ Set.mem_singleton y
      have hzm := mem_distLayer.mp hz
      exact closerSet_five_absurd hndb hzw.symm
        (mem_closerSet_of_dist_lt hconn (by
          have hbx := dist_adj_bounds hconn hux.symm z
          have hzx := hzm.1
          rw [G.dist_comm (u := z) (v := x)] at hzx
          rw [dist_eq_one_iff_adj.mpr hwu.symm]; omega))
        (mem_closerSet_of_dist_lt hconn (by
          have hby := dist_adj_bounds hconn hvy.symm z
          have hzy := hzm.2
          rw [G.dist_comm (u := z) (v := y)] at hzy
          rw [dist_eq_one_iff_adj.mpr hwv.symm]; omega))
        (self_mem_closerSet_of_ne hzw.symm.ne)
        (mem_closerSet_of_dist_lt hconn (by
          rw [G.dist_comm (u := x) (v := w), G.dist_comm (u := x) (v := z)]; omega))
        (mem_closerSet_of_dist_lt hconn (by
          rw [G.dist_comm (u := y) (v := w), G.dist_comm (u := y) (v := z)]; omega))
        (ne_of_mem_distLayer hu12 hv21) (ne_of_mem_distLayer hu12 hw22)
        (ne_of_mem_distLayer hu12 hx01) (ne_of_mem_distLayer hu12 hy10)
        (ne_of_mem_distLayer hv21 hw22) (ne_of_mem_distLayer hv21 hx01)
        (ne_of_mem_distLayer hv21 hy10) (ne_of_mem_distLayer hw22 hx01)
        (ne_of_mem_distLayer hw22 hy10) (ne_of_mem_distLayer hx01 hy10)
    have hsub_nbr : ∀ w, G.Adj z w →
        w ∈ distLayer G x y 2 3 ∪ distLayer G x y 3 2 ∪ distLayer G x y 3 3 := fun w hzw ↦ by
      have hw_in := lemma_2_1_ii hconn hxy hz hzw
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hw_in
      rcases hw_in with (((((h22 | h23) | h32) | h33) | h34) | h43) | h44
      · exact absurd h22 (hw_not_22 hzw)
      · exact .inl (.inl h23)
      · exact .inl (.inr h32)
      · exact .inr h33
      · rw [distLayer_eq_empty_of_gt_diam_right hconn (by rw [hdiam]; omega)] at h34; exact h34.elim
      · rw [distLayer_eq_empty_of_gt_diam_left hconn (by rw [hdiam]; omega)] at h43; exact h43.elim
      · rw [distLayer_eq_empty_of_gt_diam_left hconn (by rw [hdiam]; omega)] at h44; exact h44.elim
    have hzm := mem_distLayer.mp hz
    obtain ⟨p, hzp, hpx⟩ := exists_pred_dist_left hconn (by omega : G.dist z x = 3)
    have hza23 : G.Adj z a₂₃ := by
      rcases hsub_nbr p hzp with (h23 | h32) | h33
      · rw [ha23_sing, Set.mem_singleton_iff] at h23; exact h23 ▸ hzp
      · have hpm := mem_distLayer.mp h32; omega
      · have hpm := mem_distLayer.mp h33; omega
    obtain ⟨q, hzq, hqy⟩ := exists_pred_dist_left hconn (by omega : G.dist z y = 3)
    have hza32 : G.Adj z a₃₂ := by
      rcases hsub_nbr q hzq with (h23 | h32) | h33
      · have hqm := mem_distLayer.mp h23; omega
      · rw [ha32_sing, Set.mem_singleton_iff] at h32; exact h32 ▸ hzq
      · have hqm := mem_distLayer.mp h33; omega
    exact ⟨hza23, hza32, hsub_nbr⟩
  ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
  obtain ⟨hza23, hza32, hsub⟩ := hz_nbrs hz
  obtain ⟨w', hzw', hw'_ne23, hw'_ne32⟩ := exists_third_neighbor hreg z a₂₃ a₃₂
  have hw'_33 : w' ∈ distLayer G x y 3 3 := by
    rcases hsub w' hzw' with (h23 | h32) | h33
    · rw [ha23_sing, Set.mem_singleton_iff] at h23; exact absurd h23 hw'_ne23
    · rw [ha32_sing, Set.mem_singleton_iff] at h32; exact absurd h32 hw'_ne32
    · exact h33
  obtain ⟨hw'a23, -, -⟩ := hz_nbrs hw'_33
  exact not_adj_of_adj_cliqueFree_three htri hza23 hzw' hw'a23.symm

end PropFiveSixAndCorFiveSeven

end Papers.arxiv_2105_10655
