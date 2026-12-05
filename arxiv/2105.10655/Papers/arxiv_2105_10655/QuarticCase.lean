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

public import PaperLib.Combinatorics.DistanceRegular.LocallyLinearClassification
public import Papers.arxiv_2105_10655.QuarticCaseLow

import Mathlib.Tactic.IntervalCases

/-!
# Quartic Regular Nicely Distance-Balanced Graphs

This module formalizes Section 6 (``) of Blas Fernández, Štefko Miklavič, and
Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1), under
standard Lean axioms:

1. **Diameter four obstruction** (imported from `Papers.arxiv_2105_10655.QuarticCaseLow`):
   along any diametral geodesic of length `4` in a finite `4`-regular graph with `G.diam = 4` and
   `G.IsNicelyDistanceBalancedWith 5`, `geodesicExtraLevel G 4 x = 2` with `G.Adj u (x 2)` and
   `G.Adj u (x 3)` (`lemma_6_1_ell_eq_two_and_adj`), ruling out `d = 4` (`prop_6_2_diam_ne_four`).
2. **Diameter three edge-regularity and classification**: when `d = 3` and `γ = 4`, every edge
   satisfies `(distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2`
   (`prop_6_3_ncard_distLayer_one_two`), yielding `(v, 4, 1)`-edge-regularity, `3 ∣ v`, empty
   layer `D^3_3`, `11 ≤ v ≤ 14`, hence `v = 12`, and isomorphism with the cuboctahedral graph
   `(hypercubeGraph 3).lineGraph` (`thm_6_4_quartic_iso_lineGraph_cube`).

## Main declarations

- `Papers.arxiv_2105_10655.lemma_6_1_ell_eq_two_and_adj` (re-exported from `QuarticCaseLow`)
- `Papers.arxiv_2105_10655.prop_6_2_diam_ne_four` (re-exported from `QuarticCaseLow`)
- `Papers.arxiv_2105_10655.prop_6_3_ncard_distLayer_one_two`
- `Papers.arxiv_2105_10655.thm_6_4_quartic_iso_lineGraph_cube`

## Source correspondence

- Lemma 6.1 (``): `lemma_6_1_ell_eq_two_and_adj`.
- Proposition 6.2 (``) and Figure 3(b) (``):
  `prop_6_2_diam_ne_four`.
- Proposition 6.3 (``): `prop_6_3_ncard_distLayer_one_two`.
- Theorem 6.4 (``): `thm_6_4_quartic_iso_lineGraph_cube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

private lemma ncard_biUnion_finset {α β : Type*} [Finite β]
    (S : Finset α) (f : α → Set β) (hdisj : (S : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ S, f a).ncard = ∑ a ∈ S, (f a).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
    have hdj : Disjoint (f a) (⋃ b ∈ s, f b) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hdisj.2 b hb (fun heq ↦ has (heq ▸ hb))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdj, Finset.sum_insert has, ih hdisj.1]

section DiamThree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma fourth_nb (hreg : G.IsRegularOfDegree 4) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ z : V, ¬ (z = a ∨ z = b ∨ z = c) ∧ G.Adj v z ∧ G.neighborSet v = {a, b, c, z} := by
  have hsub : {a, b, c} ⊆ G.neighborSet v := by rintro q (rfl | rfl | rfl); exacts [ha, hb, hc]
  have hpos : 0 < (G.neighborSet v \ {a, b, c}).ncard := by
    rw [Set.ncard_sdiff hsub, quartic_ncard_nb_four hreg, quartic_ncard_triple hab hac hbc]; decide
  obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  refine ⟨z, hz.2, hz.1, quartic_nb_eq_quad hreg ha hb hc hz.1 hab hac
    (fun e ↦ hz.2 (.inl e.symm)) hbc (fun e ↦ hz.2 (.inr (.inl e.symm)))
    (fun e ↦ hz.2 (.inr (.inr e.symm)))⟩

/-- **Proposition 6.3 (``):** In a finite `4`-regular graph with `G.diam = 3`
that is nicely distance-balanced with index `4`, every edge `G.Adj x₀ x₁` satisfies
`(distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2`. -/
theorem prop_6_3_ncard_distLayer_one_two (hreg : G.IsRegularOfDegree 4) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x₀ x₁ : V} (h01 : G.Adj x₀ x₁) :
    (distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2 := by
  have h10 : G.Adj x₁ x₀ := h01.symm
  obtain ⟨h23_32, h23_ne⟩ := prop_4_4_distLayer_two_three_nonempty hreg hdiam hndb h10
  have hcl10 : (G.closerSet x₁ x₀).ncard = 1 + (distLayer G x₁ x₀ 1 2).ncard +
      (distLayer G x₁ x₀ 2 3).ncard :=
    ncard_closerSet_of_diam_eq_three hndb.connected hdiam h10
  rw [hndb.ncard_closerSet_eq h10] at hcl10
  have h23_pos : 0 < (distLayer G x₁ x₀ 2 3).ncard := (Set.ncard_pos (Set.toFinite _)).mpr h23_ne
  have h12_pos : 0 < (distLayer G x₁ x₀ 1 2).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr <| by
      simpa using lemma_2_1_iv_left hndb.connected h10 (i := 2) (j := 1) h23_ne
        (by decide) (by decide)
  have h12_eq_21 : (distLayer G x₁ x₀ 1 2).ncard = (distLayer G x₁ x₀ 2 1).ncard :=
    lemma_2_2 hreg h10
  have h12_le2 : (distLayer G x₁ x₀ 1 2).ncard ≤ 2 := by omega
  by_contra hnot
  have h12_eq1 : (distLayer G x₁ x₀ 1 2).ncard = 1 := by omega
  have h23_eq2 : (distLayer G x₁ x₀ 2 3).ncard = 2 := by omega
  have h11_eq2 : (distLayer G x₁ x₀ 1 1).ncard = 2 := by
    have := degree_eq_one_add_ncard_distLayer hreg h10; omega
  have h21_eq1 : (distLayer G x₁ x₀ 2 1).ncard = 1 := by omega
  obtain ⟨x₂, hx₂_eq⟩ := Set.ncard_eq_one.mp h12_eq1
  obtain ⟨x₃, u, hx₃u, h23_eq⟩ := Set.ncard_eq_two.mp h23_eq2
  have hx₂L : x₂ ∈ distLayer G x₁ x₀ 1 2 := hx₂_eq ▸ Set.mem_singleton x₂
  have hx₃L : x₃ ∈ distLayer G x₁ x₀ 2 3 := h23_eq ▸ Set.mem_insert x₃ {u}
  have huL : u ∈ distLayer G x₁ x₀ 2 3 := h23_eq ▸ Set.mem_insert_of_mem x₃ rfl
  have hx₂1 : G.Adj x₂ x₁ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hx₂L; omega)
  have hadj_x2_of_23 : ∀ {q : V}, q ∈ distLayer G x₁ x₀ 2 3 → G.Adj x₂ q := fun {q} hqL ↦ by
    have hq1 : G.dist q x₁ = 2 := by have := mem_distLayer.mp hqL; omega
    obtain ⟨p, hqp, hp1⟩ := quartic_exists_pred_dist hndb.connected hq1
    have hp0 : G.dist p x₀ = 2 := by
      have t1 := quartic_dist_adj_bounds hndb.connected hqp.symm x₀
      have t2 := quartic_dist_adj_bounds hndb.connected h10 p
      have := mem_distLayer.mp hqL
      rw [G.dist_comm (u := x₁) (v := p), hp1, G.dist_comm (u := x₀) (v := p)] at t2; omega
    have hpL : p ∈ distLayer G x₁ x₀ 1 2 := by rw [mem_distLayer]; omega
    rw [hx₂_eq, Set.mem_singleton_iff] at hpL; exact hpL ▸ hqp.symm
  have hx₂3 : G.Adj x₂ x₃ := hadj_x2_of_23 hx₃L
  have hx₂u : G.Adj x₂ u := hadj_x2_of_23 huL
  have hx₁L : x₁ ∈ distLayer G x₁ x₀ 0 1 := quartic_mem_distLayer_zero_one hndb.connected h10
  have hx₀L : x₀ ∈ distLayer G x₁ x₀ 1 0 := quartic_mem_distLayer_one_zero hndb.connected h10
  obtain ⟨z, hz_not, hx₂z, hx₂_nb⟩ := fourth_nb hreg hx₂1 hx₂3 hx₂u
    (quartic_ne_of_layer hx₁L hx₃L) (quartic_ne_of_layer hx₁L huL) hx₃u
  have hz_cases : z ∈ distLayer G x₁ x₀ 2 2 ∨ z ∈ distLayer G x₁ x₀ 2 1 ∨
      z ∈ distLayer G x₁ x₀ 1 1 := by
    have hnb := lemma_2_1_iii hndb.connected h10 (i := 2) hx₂L hx₂z
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
    rcases hnb with ((((h | h) | h) | h) | h) | h
    · rw [distLayer_zero_one hndb.connected h10, Set.mem_singleton_iff] at h
      exact absurd (Or.inl h) hz_not
    · exact .inr (.inr h)
    · rw [hx₂_eq, Set.mem_singleton_iff] at h; exact absurd (h ▸ hx₂z) (G.loopless.irrefl _)
    · exact .inr (.inl h)
    · exact .inl h
    · rw [h23_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      exacts [absurd (.inr (.inl rfl)) hz_not, absurd (.inr (.inr rfl)) hz_not]
  rcases hz_cases with hz22 | hz21 | hz11
  · have hsub12 : {x₃, u, z} ⊆ distLayer G x₂ x₁ 1 2 := by
      rintro q (rfl | rfl | rfl)
      · rw [mem_distLayer, dist_eq_one_iff_adj.mpr hx₂3.symm]; have := mem_distLayer.mp hx₃L; omega
      · rw [mem_distLayer, dist_eq_one_iff_adj.mpr hx₂u.symm]; have := mem_distLayer.mp huL; omega
      · rw [mem_distLayer, dist_eq_one_iff_adj.mpr hx₂z.symm]; have := mem_distLayer.mp hz22; omega
    have hc3 : 3 ≤ (distLayer G x₂ x₁ 1 2).ncard := by
      have hle := Set.ncard_le_ncard hsub12 (Set.toFinite _)
      rwa [quartic_ncard_triple hx₃u (quartic_ne_of_layer hx₃L hz22)
        (quartic_ne_of_layer huL hz22)] at hle
    have hcl21 := ncard_closerSet_of_diam_eq_three hndb.connected hdiam hx₂1
    rw [hndb.ncard_closerSet_eq hx₂1] at hcl21
    have hpos := (Set.ncard_pos (Set.toFinite _)).mpr
      (prop_4_4_distLayer_two_three_nonempty hreg hdiam hndb hx₂1).2
    omega
  · obtain ⟨t, ht32⟩ := (Set.ncard_pos (Set.toFinite (distLayer G x₁ x₀ 3 2))).mp
      (by omega : 0 < (distLayer G x₁ x₀ 3 2).ncard)
    have htz : G.Adj t z := by
      have ht0 : G.dist t x₀ = 2 := by have := mem_distLayer.mp ht32; omega
      obtain ⟨p, htp, hp0⟩ := quartic_exists_pred_dist hndb.connected ht0
      have hp1 : G.dist p x₁ = 2 := by
        have t1 := quartic_dist_adj_bounds hndb.connected htp.symm x₁
        have t2 := hndb.connected.dist_triangle (u := p) (v := x₀) (w := x₁)
        have := mem_distLayer.mp ht32; rw [dist_eq_one_iff_adj.mpr h01, hp0] at t2; omega
      have hp21 : p ∈ distLayer G x₁ x₀ 2 1 := by rw [mem_distLayer]; omega
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h21_eq1
      have hpz : p = z := (Set.mem_singleton_iff.mp (hc ▸ hp21)).trans
        (Set.mem_singleton_iff.mp (hc ▸ hz21)).symm
      exact hpz ▸ htp
    have hsub5 : {x₂, z, x₃, u, t} ⊆ G.closerSet x₂ x₁ := by
      rintro q (rfl | rfl | rfl | rfl | rfl)
      exacts [self_mem_closerSet_of_ne hx₂1.ne,
        quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hx₂z.symm]; have := mem_distLayer.mp hz21; omega),
        quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hx₂3.symm]; have := mem_distLayer.mp hx₃L; omega),
        quartic_mem_closer_lt hndb.connected
          (by rw [dist_eq_one_iff_adj.mpr hx₂u.symm]; have := mem_distLayer.mp huL; omega),
        quartic_mem_closer_lt hndb.connected (by
          have := quartic_dist_le_two_of_adj hndb.connected htz hx₂z.symm
          have := mem_distLayer.mp ht32; omega)]
    have hcard5 : ({x₂, z, x₃, u, t} : Set V).ncard = 5 :=
      quartic_ncard_five (quartic_ne_of_layer hx₂L hz21) (quartic_ne_of_layer hx₂L hx₃L)
        (quartic_ne_of_layer hx₂L huL) (quartic_ne_of_layer hx₂L ht32)
        (quartic_ne_of_layer hz21 hx₃L) (quartic_ne_of_layer hz21 huL)
        (quartic_ne_of_layer hz21 ht32) hx₃u
        (quartic_ne_of_layer hx₃L ht32) (quartic_ne_of_layer huL ht32)
    exact quartic_false_of_subset_closerSet hndb hx₂1 hsub5 (by omega)
  · have hzx₁ : G.Adj z x₁ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hz11; omega)
    have hzx₀ : G.Adj z x₀ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hz11; omega)
    have hdiff11 : (distLayer G x₁ x₀ 1 1 \ {z}).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hz11), h11_eq2, Set.ncard_singleton]
    obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff11
    have hw_mem : w ∈ distLayer G x₁ x₀ 1 1 \ {z} := hw_eq ▸ Set.mem_singleton w
    have hw11 : w ∈ distLayer G x₁ x₀ 1 1 := hw_mem.1
    have hwz : w ≠ z := hw_mem.2
    have hw0 : G.Adj w x₀ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hw11; omega)
    have hw1 : G.Adj w x₁ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hw11; omega)
    have h11_eq : distLayer G x₁ x₀ 1 1 = {z, w} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hq ↦ ?_, fun hq ↦ by rcases hq with rfl | rfl <;> assumption⟩
      by_cases hqz : q = z; · exact .inl hqz
      · have hm : q ∈ distLayer G x₁ x₀ 1 1 \ {z} := ⟨hq, hqz⟩
        rw [hw_eq, Set.mem_singleton_iff] at hm; exact .inr hm
    have hx1_nb : G.neighborSet x₁ = {x₀, z, w, x₂} := by
      rw [neighborSet_eq_union_distLayer_left h10, h11_eq, hx₂_eq]
      ext q; simp [or_comm, or_left_comm]
    have hzw_nadj : ¬ G.Adj z w := fun hzw ↦ by
      have hdisj : G.neighborSet x₁ ∩ G.closerSet x₁ z = ∅ := by
        ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq hcl; rw [hx1_nb] at hq; rw [hndb.connected.mem_closerSet_iff] at hcl
        rcases hq with rfl | rfl | rfl | rfl
        · rw [dist_eq_one_iff_adj.mpr h10.symm, dist_eq_one_iff_adj.mpr hzx₀.symm] at hcl; omega
        · simp at hcl
        · rw [dist_eq_one_iff_adj.mpr hw1, dist_eq_one_iff_adj.mpr hzw.symm] at hcl; omega
        · rw [dist_eq_one_iff_adj.mpr hx₂1, dist_eq_one_iff_adj.mpr hx₂z] at hcl; omega
      have hsing := closerSet_eq_singleton_of_neighborSet_disjoint hndb.connected hzx₁.symm.ne hdisj
      exact quartic_false_of_closerSet_subset hndb hzx₁.symm (by rw [hsing])
        (by rw [Set.ncard_singleton]; decide)
    have hz_sub : G.neighborSet z ⊆
        {x₁, x₀, x₂} ∪ distLayer G x₁ x₀ 2 1 ∪ distLayer G x₁ x₀ 2 2 := fun q hq ↦ by
      have hnb := lemma_2_1_ii hndb.connected h10 (i := 1) hz11 hq
      simp only [Int.reduceAdd, Set.mem_union, sub_self] at hnb
      rcases hnb with ((((((h | h) | h) | h) | h) | h) | h)
      · rw [distLayer_zero_zero hndb.connected h10] at h; exact absurd h id
      · rw [distLayer_zero_one hndb.connected h10, Set.mem_singleton_iff] at h; simp [h]
      · rw [distLayer_one_zero hndb.connected h10, Set.mem_singleton_iff] at h; simp [h]
      · rw [h11_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl; exacts [absurd hq (G.loopless.irrefl _), absurd hq hzw_nadj]
      · rw [hx₂_eq, Set.mem_singleton_iff] at h; simp [h]
      · exact .inl (.inr h)
      · exact .inr h
    have hz22_empty : G.neighborSet z ∩ distLayer G x₁ x₀ 2 2 = ∅ := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hq hq22
      have h5_sub : {z, q, x₂, u, x₃} ⊆ G.closerSet z x₀ := by
        rintro a (rfl | rfl | rfl | rfl | rfl)
        exacts [self_mem_closerSet_of_ne hzx₀.ne,
          quartic_mem_closer_lt hndb.connected
            (by rw [dist_eq_one_iff_adj.mpr hq.symm]; have := mem_distLayer.mp hq22; omega),
          quartic_mem_closer_lt hndb.connected
            (by rw [dist_eq_one_iff_adj.mpr hx₂z]; have := mem_distLayer.mp hx₂L; omega),
          quartic_mem_closer_lt hndb.connected (by
            have := quartic_dist_le_two_of_adj hndb.connected hx₂u.symm hx₂z
            have := mem_distLayer.mp huL; omega),
          quartic_mem_closer_lt hndb.connected (by
            have := quartic_dist_le_two_of_adj hndb.connected hx₂3.symm hx₂z
            have := mem_distLayer.mp hx₃L; omega)]
      have h5_card : ({z, q, x₂, u, x₃} : Set V).ncard = 5 :=
        quartic_ncard_five (quartic_ne_of_layer hz11 hq22) (quartic_ne_of_layer hz11 hx₂L)
          (quartic_ne_of_layer hz11 huL) (quartic_ne_of_layer hz11 hx₃L)
          (quartic_ne_of_layer hq22 hx₂L) (quartic_ne_of_layer hq22 huL)
          (quartic_ne_of_layer hq22 hx₃L) (quartic_ne_of_layer hx₂L huL)
          (quartic_ne_of_layer hx₂L hx₃L) hx₃u.symm
      exact quartic_false_of_subset_closerSet hndb hzx₀ h5_sub (by omega)
    have hz_sub21 : G.neighborSet z ⊆ {x₁, x₀, x₂} ∪ distLayer G x₁ x₀ 2 1 := fun q hq ↦ by
      rcases hz_sub hq with (h | h21) | h22
      exacts [.inl h, .inr h21, absurd ⟨hq, h22⟩ (hz22_empty ▸ Set.notMem_empty q)]
    obtain ⟨y₂, hy₂_eq⟩ := Set.ncard_eq_one.mp h21_eq1
    have hy₂L : y₂ ∈ distLayer G x₁ x₀ 2 1 := hy₂_eq ▸ Set.mem_singleton y₂
    have hy₂0 : G.Adj y₂ x₀ := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hy₂L; omega)
    have hzy₂ : G.Adj z y₂ := by
      by_contra hnzy₂
      have hz_sub' : G.neighborSet z ⊆ {x₁, x₀, x₂} := fun q hq ↦ by
        rcases hz_sub21 hq with h | h21; · exact h
        · rw [hy₂_eq, Set.mem_singleton_iff] at h21; exact absurd (h21 ▸ hq) hnzy₂
      have hle := Set.ncard_le_ncard hz_sub' (Set.toFinite _)
      rw [quartic_ncard_nb_four hreg, quartic_ncard_triple h10.ne (quartic_ne_of_layer hx₁L hx₂L)
        (quartic_ne_of_layer hx₀L hx₂L)] at hle; omega
    have hz_nb : G.neighborSet z = {x₁, x₀, x₂, y₂} :=
      quartic_nb_eq_quad hreg hzx₁ hzx₀ hx₂z.symm hzy₂
        h10.ne (quartic_ne_of_layer hx₁L hx₂L) (quartic_ne_of_layer hx₁L hy₂L)
        (quartic_ne_of_layer hx₀L hx₂L) (quartic_ne_of_layer hx₀L hy₂L)
        (quartic_ne_of_layer hx₂L hy₂L)
    have hdist2_y₂ : ∀ {a : V}, a ∈ distLayer G x₁ x₀ 2 3 → G.Adj x₂ a →
        G.dist a y₂ = 2 := fun {a} haL hx₂a ↦ by
      have haz : 2 ≤ G.dist a z := by
        have ht := hndb.connected.dist_triangle (u := a) (v := z) (w := x₀)
        have := mem_distLayer.mp hz11; have := mem_distLayer.mp haL; omega
      have ha_sub : G.closerSet x₂ a = {x₂, x₁, x₀, z} := by
        refine quartic_closerSet_eq_of_subset hndb hx₂a ?_ ?_
        · rintro q (rfl | hq1 | hq0 | hqz)
          · exact self_mem_closerSet_of_ne hx₂a.ne
          · exact quartic_mem_closer_lt hndb.connected (by
              rw [hq1, dist_eq_one_iff_adj.mpr hx₂1.symm, G.dist_comm (u := x₁) (v := a)]
              have := mem_distLayer.mp haL; omega)
          · exact quartic_mem_closer_lt hndb.connected (by
              have := mem_distLayer.mp hx₂L; have := mem_distLayer.mp haL
              rw [hq0, G.dist_comm (u := x₀) (v := x₂), G.dist_comm (u := x₀) (v := a)]; omega)
          · exact quartic_mem_closer_lt hndb.connected (by
              rw [hqz, dist_eq_one_iff_adj.mpr hx₂z.symm, G.dist_comm (u := z) (v := a)]; omega)
        · rw [quartic_ncard_quad (quartic_ne_of_layer hx₂L hx₁L) (quartic_ne_of_layer hx₂L hx₀L)
            (quartic_ne_of_layer hx₂L hz11) h10.ne (quartic_ne_of_layer hx₁L hz11)
            (quartic_ne_of_layer hx₀L hz11)]
      have hy₂_not : y₂ ∉ G.closerSet x₂ a := by
        rw [ha_sub]; rintro (rfl | rfl | rfl | rfl)
        exacts [quartic_false_of_layer hy₂L hx₂L, quartic_false_of_layer hy₂L hx₁L,
          quartic_false_of_layer hy₂L hx₀L, quartic_false_of_layer hy₂L hz11]
      rw [hndb.connected.mem_closerSet_iff] at hy₂_not
      have := quartic_dist_le_two_of_adj hndb.connected hzy₂.symm hx₂z.symm
      have := hndb.connected.dist_triangle (u := a) (v := y₂) (w := x₀)
      have := mem_distLayer.mp haL; have := mem_distLayer.mp hy₂L
      rw [G.dist_comm (u := y₂) (v := a)] at hy₂_not; omega
    have hx₃y₂ := hdist2_y₂ hx₃L hx₂3; have huy₂ := hdist2_y₂ huL hx₂u
    have hz_dist2 : ∀ {a : V}, a ∈ distLayer G x₁ x₀ 2 3 → 2 ≤ G.dist a z := fun {a} haL ↦
      quartic_dist_gt_one_of_not_adj hndb.connected (quartic_ne_of_layer haL hz11) fun h ↦ by
        have hm' : a ∈ G.neighborSet z := h.symm; rw [hz_nb] at hm'
        rcases hm' with rfl | rfl | rfl | rfl
        exacts [quartic_false_of_layer haL hx₁L, quartic_false_of_layer haL hx₀L,
          quartic_false_of_layer haL hx₂L, quartic_false_of_layer haL hy₂L]
    have hW_zy₂ : G.closerSet z y₂ ⊆ {z, x₁, x₂} := by
      refine quartic_closerSet_subset_of_closed hndb.connected (.inl rfl)
        fun s hs q ⟨hsq, hq_cl⟩ ↦ ?_
      rw [hndb.connected.mem_closerSet_iff] at hq_cl
      rcases hs with hsz | hs1 | hs2
      · have hm : q ∈ G.neighborSet z := hsz ▸ hsq; rw [hz_nb] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [.inr (.inl rfl),
          by rw [dist_eq_one_iff_adj.mpr hzx₀.symm, dist_eq_one_iff_adj.mpr hy₂0.symm] at hq_cl
             omega,
          .inr (.inr rfl), by simp at hq_cl]
      · have hm : q ∈ G.neighborSet x₁ := hs1 ▸ hsq; rw [hx1_nb] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [
          by rw [dist_eq_one_iff_adj.mpr hzx₀.symm, dist_eq_one_iff_adj.mpr hy₂0.symm] at hq_cl
             omega,
          .inl rfl,
          by have := quartic_dist_gt_one_of_not_adj hndb.connected hwz (fun h ↦ hzw_nadj h.symm)
             have := quartic_dist_le_two_of_adj hndb.connected hw0 hy₂0.symm; omega,
          .inr (.inr rfl)]
      · have hm : q ∈ G.neighborSet x₂ := hs2 ▸ hsq; rw [hx₂_nb] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [.inr (.inl rfl), by have := hz_dist2 hx₃L; omega,
          by have := hz_dist2 huL; omega, .inl rfl]
    have h3_lt4 : ({z, x₁, x₂} : Set V).ncard < 4 := (Set.ncard_insert_le _ _).trans_lt
      (Nat.succ_lt_succ ((Set.ncard_insert_le _ _).trans_lt (by rw [Set.ncard_singleton]; decide)))
    exact quartic_false_of_closerSet_subset hndb hzy₂ hW_zy₂ h3_lt4

private lemma commonNeighbor_unique_of_edgeRegular {v k : ℕ} (her : G.IsEdgeRegularWith v k 1)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) : c = d := by
  have hsub : Subsingleton (G.commonNeighbors a b) :=
    Fintype.card_le_one_iff_subsingleton.mp (her.card_commonNeighbors_eq hab).le
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨c, hac, hbc⟩ : G.commonNeighbors a b) ⟨d, had, hbd⟩)

private lemma exists_commonNeighbor_of_edgeRegular {v k : ℕ} (her : G.IsEdgeRegularWith v k 1)
    {a b : V} (hab : G.Adj a b) : ∃ c : V, G.Adj a c ∧ G.Adj b c := by
  obtain ⟨⟨c, hac, hbc⟩⟩ :=
    Fintype.card_pos_iff.mp (by rw [her.card_commonNeighbors_eq hab]; decide)
  exact ⟨c, hac, hbc⟩

/-- **Theorem 6.4 (``):** Every finite `4`-regular graph with diameter `d ≥ 3` that is
nicely distance-balanced with index `d + 1` is isomorphic to the cuboctahedral graph
`(hypercubeGraph 3).lineGraph`. -/
theorem thm_6_4_quartic_iso_lineGraph_cube {d : ℕ} (hreg : G.IsRegularOfDegree 4)
    (hdiam : G.diam = d) (hd3 : 3 ≤ d) (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    Nonempty (G ≃g (hypercubeGraph 3).lineGraph) := by
  have hd34 := thm_4_2_ii hreg hdiam hd3 hndb
  have hd_ne4 := prop_6_2_diam_ne_four hreg hdiam hd3 hndb
  have hd_eq3 : d = 3 := by omega
  subst hd_eq3
  have her : G.IsEdgeRegularWith (Fintype.card V) 4 1 := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hndb.connected.nonempty
    refine ⟨rfl, hpos, hreg, fun a b hab ↦ ?_⟩
    have h12 := (prop_6_3_ncard_distLayer_one_two hreg hdiam hndb hab).1
    have hdeg := degree_eq_one_add_ncard_distLayer hreg hab.symm
    have h11 : (distLayer G b a 1 1).ncard = 1 := by omega
    rwa [← ncard_distLayer_one_one G a b, ← distLayer_comm]
  have hdvd3 : 3 ∣ Fintype.card V := three_dvd_card_of_isEdgeRegularWith_four_one her
  obtain ⟨x, hx⟩ := exists_diam_isGeodesicOfLength hndb.connected
  rw [hdiam] at hx
  have h10 : G.Adj (x 1) (x 0) := (hx.adj (by decide : 0 < 3)).symm
  have h12 : G.Adj (x 1) (x 2) := hx.adj (by decide : 1 < 3)
  have h23 : G.Adj (x 2) (x 3) := hx.adj (by decide : 2 < 3)
  have hx1L : x 1 ∈ distLayer G (x 1) (x 0) 0 1 := quartic_mem_distLayer_zero_one hndb.connected h10
  have hx0L : x 0 ∈ distLayer G (x 1) (x 0) 1 0 := quartic_mem_distLayer_one_zero hndb.connected h10
  have hx2L : x 2 ∈ distLayer G (x 1) (x 0) 1 2 := by
    simpa using hx.mem_distLayer_one_zero (i := 2) (by decide) (by decide)
  have hx3L : x 3 ∈ distLayer G (x 1) (x 0) 2 3 := by
    simpa using hx.mem_distLayer_one_zero (i := 3) (by decide) (by decide)
  obtain ⟨hc12, hc21⟩ := prop_6_3_ncard_distLayer_one_two hreg hdiam hndb h10.symm
  have hc11 : (distLayer G (x 1) (x 0) 1 1).ncard = 1 := by
    have := degree_eq_one_add_ncard_distLayer hreg h10; omega
  have hc23 : (distLayer G (x 1) (x 0) 2 3).ncard = 1 := by
    have h := ncard_closerSet_of_diam_eq_three hndb.connected hdiam h10
    rw [hndb.ncard_closerSet_eq h10, hc12] at h; omega
  have hc32 : (distLayer G (x 1) (x 0) 3 2).ncard = 1 := by
    have h := ncard_closerSet_symm_of_diam_eq_three hndb.connected hdiam h10
    rw [hndb.ncard_closerSet_symm_eq h10, hc21] at h; omega
  have hD23 : distLayer G (x 1) (x 0) 2 3 = {x 3} := by
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hc23
    have hx3_eq : x 3 = c := Set.mem_singleton_iff.mp (hc ▸ hx3L)
    exact hx3_eq ▸ hc
  obtain ⟨w, hw11_eq⟩ := Set.ncard_eq_one.mp hc11
  have hwL : w ∈ distLayer G (x 1) (x 0) 1 1 := hw11_eq ▸ Set.mem_singleton w
  have hw1 : G.Adj w (x 1) := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hwL; omega)
  have hw0 : G.Adj w (x 0) := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hwL; omega)
  have hu_diff : (distLayer G (x 1) (x 0) 1 2 \ {x 2}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx2L), hc12, Set.ncard_singleton]
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hu_diff
  have hu_mem : u ∈ distLayer G (x 1) (x 0) 1 2 \ {x 2} := hu_eq ▸ Set.mem_singleton u
  have huL : u ∈ distLayer G (x 1) (x 0) 1 2 := hu_mem.1
  have hux2 : u ≠ x 2 := hu_mem.2
  have hu1 : G.Adj u (x 1) := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp huL; omega)
  have hD12 : distLayer G (x 1) (x 0) 1 2 = {x 2, u} := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ by rcases hq with rfl | rfl <;> assumption⟩
    by_cases hqx : q = x 2
    · exact .inl hqx
    · have hm : q ∈ distLayer G (x 1) (x 0) 1 2 \ {x 2} := ⟨hq, hqx⟩
      rw [hu_eq, Set.mem_singleton_iff] at hm; exact .inr hm
  obtain ⟨y₃, hy₃_eq⟩ := Set.ncard_eq_one.mp hc32
  have hy₃L : y₃ ∈ distLayer G (x 1) (x 0) 3 2 := hy₃_eq ▸ Set.mem_singleton y₃
  obtain ⟨a₂, b₂, ha₂b₂, h21_eq⟩ := Set.ncard_eq_two.mp hc21
  have hy₃_adj21 : ∃ p ∈ distLayer G (x 1) (x 0) 2 1, G.Adj y₃ p := by
    have hy₃0 : G.dist y₃ (x 0) = 2 := by have := mem_distLayer.mp hy₃L; omega
    obtain ⟨p, hyp, hp0⟩ := quartic_exists_pred_dist hndb.connected hy₃0
    have hp1 : G.dist p (x 1) = 2 := by
      have t1 := quartic_dist_adj_bounds hndb.connected hyp.symm (x 1)
      have t2 := hndb.connected.dist_triangle (u := p) (v := x 0) (w := x 1)
      have := mem_distLayer.mp hy₃L
      rw [dist_eq_one_iff_adj.mpr h10.symm, hp0] at t2; omega
    exact ⟨p, by rw [mem_distLayer]; omega, hyp⟩
  have hex_y2v : ∃ y₂ v : V, y₂ ≠ v ∧ distLayer G (x 1) (x 0) 2 1 = {y₂, v} ∧ G.Adj y₂ y₃ := by
    obtain ⟨p, hp21, hyp⟩ := hy₃_adj21
    rw [h21_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hp21
    rcases hp21 with hp_eq | hp_eq
    · exact ⟨a₂, b₂, ha₂b₂, h21_eq, hp_eq ▸ hyp.symm⟩
    · exact ⟨b₂, a₂, ha₂b₂.symm, by ext q; simp [h21_eq, or_comm], hp_eq ▸ hyp.symm⟩
  obtain ⟨y₂, v, hy₂v, hD21, hy₂y₃⟩ := hex_y2v
  have hy₂L : y₂ ∈ distLayer G (x 1) (x 0) 2 1 := hD21 ▸ Set.mem_insert y₂ {v}
  have hvL : v ∈ distLayer G (x 1) (x 0) 2 1 := hD21 ▸ Set.mem_insert_of_mem y₂ rfl
  have hy₂0 : G.Adj y₂ (x 0) := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hy₂L; omega)
  have hv0 : G.Adj v (x 0) := dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hvL; omega)
  have hx1_nb : G.neighborSet (x 1) = {x 0, w, x 2, u} := by
    rw [neighborSet_eq_union_distLayer_left h10, hw11_eq, hD12]
    ext q; simp [or_comm, or_left_comm, or_assoc]
  have hx0_nb : G.neighborSet (x 0) = {x 1, w, y₂, v} := by
    rw [neighborSet_eq_union_distLayer_left h10.symm,
      distLayer_comm G (x 1) (x 0) 1 1, hw11_eq,
      distLayer_comm G (x 1) (x 0) 2 1, hD21]
    ext q; simp [or_comm, or_left_comm, or_assoc]
  have hnadj_cn : ∀ {a b c d : V}, G.Adj a b → G.Adj a c → G.Adj b c → G.Adj a d → c ≠ d →
      ¬ G.Adj d b := fun hab hac hbc had hne hdb ↦
    hne (commonNeighbor_unique_of_edgeRegular her hab hac hbc had hdb.symm)
  have hx2u : G.Adj (x 2) u := by
    obtain ⟨c, hc1, hc2⟩ := exists_commonNeighbor_of_edgeRegular her h12
    have hcm : c ∈ G.neighborSet (x 1) := hc1; rw [hx1_nb] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hx2L; rw [dist_eq_one_iff_adj.mpr hc2] at this; omega
    · exact absurd hc2 (hnadj_cn hw1.symm h10 hw0 h12 (quartic_ne_of_layer hx0L hx2L))
    · exact absurd hc2 (G.loopless.irrefl _)
    · exact hc2
  have hx2_nadj_w := hnadj_cn hw1.symm h10 hw0 h12 (quartic_ne_of_layer hx0L hx2L)
  have hu_nadj_w := hnadj_cn hw1.symm h10 hw0 hu1.symm (quartic_ne_of_layer hx0L huL)
  have hy2v : G.Adj y₂ v := by
    obtain ⟨c, hc0, hc2⟩ := exists_commonNeighbor_of_edgeRegular her hy₂0.symm
    have hcm : c ∈ G.neighborSet (x 0) := hc0; rw [hx0_nb] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hy₂L; rw [dist_eq_one_iff_adj.mpr hc2] at this; omega
    · exact absurd hc2
        (hnadj_cn hw0.symm h10.symm hw1 hy₂0.symm (quartic_ne_of_layer hx1L hy₂L))
    · exact absurd hc2 (G.loopless.irrefl _)
    · exact hc2
  have hy2_nadj_w := hnadj_cn hw0.symm h10.symm hw1 hy₂0.symm (quartic_ne_of_layer hx1L hy₂L)
  have hv_nadj_w := hnadj_cn hw0.symm h10.symm hw1 hv0.symm (quartic_ne_of_layer hx1L hvL)
  have hw_sub22 : G.neighborSet w \ {x 0, x 1} ⊆ distLayer G (x 1) (x 0) 2 2 := by
    rintro q ⟨hqw, hq01⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq01
    have hnb := lemma_2_1_ii hndb.connected h10 (i := 1) hwL hqw
    simp only [Int.reduceAdd, Set.mem_union, sub_self] at hnb
    rcases hnb with ((((((h | h) | h) | h) | h) | h) | h)
    · rw [distLayer_zero_zero hndb.connected h10] at h; exact absurd h id
    · rw [distLayer_zero_one hndb.connected h10, Set.mem_singleton_iff] at h
      exact absurd h hq01.2
    · rw [distLayer_one_zero hndb.connected h10, Set.mem_singleton_iff] at h
      exact absurd h hq01.1
    · rw [hw11_eq, Set.mem_singleton_iff] at h; exact absurd (h ▸ hqw) (G.loopless.irrefl _)
    · rw [hD12, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact absurd hqw.symm hx2_nadj_w
      · exact absurd hqw.symm hu_nadj_w
    · rw [hD21, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact absurd hqw.symm hy2_nadj_w
      · exact absurd hqw.symm hv_nadj_w
    · exact h
  have hw_sdiff2 : (G.neighborSet w \ {x 0, x 1}).ncard = 2 := by
    have hsub : {x 0, x 1} ⊆ G.neighborSet w := by rintro q (rfl | rfl); exacts [hw0, hw1]
    rw [Set.ncard_sdiff hsub, quartic_ncard_nb_four hreg, Set.ncard_pair h10.ne.symm]
  obtain ⟨z₁', z₂', hz12', hw_sdiff_eq⟩ := Set.ncard_eq_two.mp hw_sdiff2
  have hz₁'22 : z₁' ∈ distLayer G (x 1) (x 0) 2 2 :=
    hw_sub22 (hw_sdiff_eq ▸ Set.mem_insert z₁' {z₂'})
  have hz₂'22 : z₂' ∈ distLayer G (x 1) (x 0) 2 2 :=
    hw_sub22 (hw_sdiff_eq ▸ Set.mem_insert_of_mem z₁' rfl)
  have hwz₁' : G.Adj w z₁' := (hw_sdiff_eq ▸ Set.mem_insert z₁' {z₂'}).1
  have hwz₂' : G.Adj w z₂' := (hw_sdiff_eq ▸ Set.mem_insert_of_mem z₁' rfl).1
  have hw_nb' : G.neighborSet w = {x 0, x 1, z₁', z₂'} :=
    quartic_nb_eq_quad hreg hw0 hw1 hwz₁' hwz₂' h10.ne.symm (quartic_ne_of_layer hx0L hz₁'22)
      (quartic_ne_of_layer hx0L hz₂'22) (quartic_ne_of_layer hx1L hz₁'22)
      (quartic_ne_of_layer hx1L hz₂'22) hz12'
  have hz12'_adj : G.Adj z₁' z₂' := by
    obtain ⟨c, hwc, hz₁c⟩ := exists_commonNeighbor_of_edgeRegular her hwz₁'
    have hcm : c ∈ G.neighborSet w := hwc; rw [hw_nb'] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hz₁'22; rw [dist_eq_one_iff_adj.mpr hz₁c] at this; omega
    · have := mem_distLayer.mp hz₁'22; rw [dist_eq_one_iff_adj.mpr hz₁c] at this; omega
    · exact absurd hz₁c (G.loopless.irrefl _)
    · exact hz₁c
  have hx3_nadj_u := hnadj_cn hx2u h12.symm hu1 h23 (quartic_ne_of_layer hx1L hx3L)
  have hW23 : G.closerSet (x 2) (x 3) = {x 2, x 1, x 0, u} := by
    refine quartic_closerSet_eq_of_subset hndb h23 ?_ ?_
    · rintro q (rfl | rfl | rfl | rfl)
      · exact self_mem_closerSet_of_ne h23.ne
      · exact quartic_mem_closer_lt hndb.connected (by
          rw [dist_eq_one_iff_adj.mpr h12, G.dist_comm (u := x 1) (v := x 3)]
          have := mem_distLayer.mp hx3L; omega)
      · exact quartic_mem_closer_lt hndb.connected (by
          have := mem_distLayer.mp hx2L; have := mem_distLayer.mp hx3L
          rw [G.dist_comm (u := x 0) (v := x 2), G.dist_comm (u := x 0) (v := x 3)]; omega)
      · exact quartic_mem_closer_lt hndb.connected (by
          have h2 := quartic_dist_gt_one_of_not_adj hndb.connected
            (quartic_ne_of_layer huL hx3L) (fun h ↦ hx3_nadj_u h.symm)
          rw [dist_eq_one_iff_adj.mpr hx2u.symm]; omega)
    · rw [quartic_ncard_quad (quartic_geodesic_ne hx 2 1) (quartic_geodesic_ne hx 2 0) hux2.symm
        h10.ne (quartic_ne_of_layer hx1L huL) (quartic_ne_of_layer hx0L huL)]
  have hw_dist_x3 : G.dist w (x 3) = 2 := by
    have hw_not : w ∉ G.closerSet (x 2) (x 3) := by
      rw [hW23]; rintro (rfl | rfl | rfl | rfl)
      exacts [quartic_false_of_layer hwL hx2L, quartic_false_of_layer hwL hx1L,
        quartic_false_of_layer hwL hx0L, quartic_false_of_layer hwL huL]
    rw [hndb.connected.mem_closerSet_iff] at hw_not
    have hw_x2 := quartic_dist_le_two_of_adj hndb.connected hw1 h12
    have h2le : 2 ≤ G.dist w (x 3) := quartic_dist_gt_one_of_not_adj hndb.connected
      (quartic_ne_of_layer hwL hx3L) fun hw3 ↦ by
        have hm : x 3 ∈ G.neighborSet w := hw3; rw [hw_nb'] at hm
        rcases hm with h | h | rfl | rfl
        exacts [quartic_false_of_layer (h ▸ hx3L) hx0L, quartic_false_of_layer (h ▸ hx3L) hx1L,
          quartic_false_of_layer hx3L hz₁'22, quartic_false_of_layer hx3L hz₂'22]
    omega
  have hx3_adj_one : (G.Adj (x 3) z₁' ∧ ¬ G.Adj (x 3) z₂') ∨
      (G.Adj (x 3) z₂' ∧ ¬ G.Adj (x 3) z₁') := by
    obtain ⟨c, hwc, hcx3⟩ := quartic_exists_common_neighbor_of_dist_two hndb.connected hw_dist_x3
    have hnb : ¬ (G.Adj (x 3) z₁' ∧ G.Adj (x 3) z₂') := fun ⟨h1, h2⟩ ↦ absurd
      (commonNeighbor_unique_of_edgeRegular her hz12'_adj hwz₁'.symm hwz₂'.symm h1.symm h2.symm)
      (quartic_ne_of_layer hwL hx3L)
    have hcm : c ∈ G.neighborSet w := hwc; rw [hw_nb'] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hx3L; rw [dist_eq_one_iff_adj.mpr hcx3.symm] at this; omega
    · have := mem_distLayer.mp hx3L; rw [dist_eq_one_iff_adj.mpr hcx3.symm] at this; omega
    · exact .inl ⟨hcx3.symm, fun h ↦ hnb ⟨hcx3.symm, h⟩⟩
    · exact .inr ⟨hcx3.symm, fun h ↦ hnb ⟨h, hcx3.symm⟩⟩
  have hex_z12 : ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ z₁ ∈ distLayer G (x 1) (x 0) 2 2 ∧
      z₂ ∈ distLayer G (x 1) (x 0) 2 2 ∧ G.neighborSet w = {x 0, x 1, z₁, z₂} ∧
      G.Adj w z₁ ∧ G.Adj w z₂ ∧ G.Adj z₁ z₂ ∧ G.Adj (x 3) z₁ := by
    rcases hx3_adj_one with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨z₁', z₂', hz12', hz₁'22, hz₂'22, hw_nb', hwz₁', hwz₂', hz12'_adj, h1⟩
    · refine ⟨z₂', z₁', hz12'.symm, hz₂'22, hz₁'22, ?_, hwz₂', hwz₁', hz12'_adj.symm, h2⟩
      rw [hw_nb']; ext q; simp [or_comm, or_left_comm, or_assoc]
  obtain ⟨z₁, z₂, hz12, hz₁22, hz₂22, hw_nb, hwz₁, hwz₂, hz₁z₂, hx3z₁⟩ := hex_z12
  have hx2_nadj_y2 : ¬ G.Adj (x 2) y₂ := by
    intro h2y2
    have h2_nadj_v := hnadj_cn hy2v hy₂0 hv0 h2y2.symm (quartic_ne_of_layer hx0L hx2L)
    have hy2_nb : G.neighborSet y₂ = {x 0, v, y₃, x 2} :=
      quartic_nb_eq_quad hreg hy₂0 hy2v hy₂y₃ h2y2.symm (quartic_ne_of_layer hx0L hvL)
        (quartic_ne_of_layer hx0L hy₃L) (quartic_ne_of_layer hx0L hx2L)
        (quartic_ne_of_layer hvL hy₃L) (quartic_ne_of_layer hvL hx2L)
        (quartic_ne_of_layer hy₃L hx2L)
    obtain ⟨c, h2c, hy2c⟩ := exists_commonNeighbor_of_edgeRegular her h2y2
    have hcm : c ∈ G.neighborSet y₂ := hy2c; rw [hy2_nb] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hx2L; rw [dist_eq_one_iff_adj.mpr h2c] at this; omega
    · exact h2_nadj_v h2c
    · have t1 := quartic_dist_adj_bounds hndb.connected h2c.symm (x 1)
      have := mem_distLayer.mp hx2L; have := mem_distLayer.mp hy₃L; omega
    · exact absurd h2c (G.loopless.irrefl _)
  have hx2_nadj_v : ¬ G.Adj (x 2) v := by
    intro h2v
    have hx2_nb : G.neighborSet (x 2) = {x 1, x 3, u, v} :=
      quartic_nb_eq_quad hreg h12.symm h23 hx2u h2v (quartic_geodesic_ne hx 1 3)
        (quartic_ne_of_layer hx1L huL) (quartic_ne_of_layer hx1L hvL)
        (quartic_ne_of_layer hx3L huL) (quartic_ne_of_layer hx3L hvL)
        (quartic_ne_of_layer huL hvL)
    obtain ⟨c, h2c, hvc⟩ := exists_commonNeighbor_of_edgeRegular her h2v
    have hcm : c ∈ G.neighborSet (x 2) := h2c; rw [hx2_nb] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · have := mem_distLayer.mp hvL; rw [dist_eq_one_iff_adj.mpr hvc] at this; omega
    · have t1 := quartic_dist_adj_bounds hndb.connected hvc.symm (x 0)
      have := mem_distLayer.mp hx3L; have := mem_distLayer.mp hvL; omega
    · exact absurd hvc (hnadj_cn hx2u h12.symm hu1 h2v (quartic_ne_of_layer hx1L hvL))
    · exact absurd hvc (G.loopless.irrefl _)
  have hx2_22_eq1 : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2).ncard = 1 := by
    have hx2_sub : G.neighborSet (x 2) ⊆
        {x 1, x 3, u} ∪ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) := by
      intro q hq
      have hnb := lemma_2_1_iii hndb.connected h10 (i := 2) hx2L hq
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
      rcases hnb with ((((h | h) | h) | h) | h) | h
      · rw [distLayer_zero_one hndb.connected h10, Set.mem_singleton_iff] at h; simp [h]
      · rw [hw11_eq, Set.mem_singleton_iff] at h; exact absurd (h ▸ hq) hx2_nadj_w
      · rw [hD12, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact absurd hq (G.loopless.irrefl _)
        · simp
      · rw [hD21, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl
        · exact absurd hq hx2_nadj_y2
        · exact absurd hq hx2_nadj_v
      · exact .inr ⟨hq, h⟩
      · rw [hD23, Set.mem_singleton_iff] at h; simp [h]
    have hdisj : Disjoint ({x 1, x 3, u} : Set V)
        (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) := by
      rw [Set.disjoint_left]; rintro q (rfl | rfl | rfl) ⟨_, hqL⟩
      exacts [quartic_false_of_layer hx1L hqL, quartic_false_of_layer hx3L hqL,
        quartic_false_of_layer huL hqL]
    have hsub_nb : {x 1, x 3, u} ∪ (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) ⊆
        G.neighborSet (x 2) := by
      rintro q ((rfl | rfl | rfl) | ⟨hq, _⟩); exacts [h12.symm, h23, hx2u, hq]
    have h22_le := Set.ncard_le_ncard hsub_nb (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj, quartic_ncard_triple (quartic_geodesic_ne hx 1 3)
      (quartic_ne_of_layer hx1L huL) (quartic_ne_of_layer hx3L huL),
      quartic_ncard_nb_four hreg] at h22_le
    have hle3 : ({x 1, x 3, u} : Set V).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
    have hle_nb := (Set.ncard_le_ncard hx2_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [quartic_ncard_nb_four hreg] at hle_nb; omega
  have hx3_33_32_le1 :
      (G.neighborSet (x 3) ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2)).ncard ≤
        1 := by
    have hsub : (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) ∪
        (G.neighborSet (x 3) ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2)) ⊆
        geodesicSetA G 3 x ∪ geodesicSetB G 3 x := by
      rintro q (⟨hq, hq22⟩ | ⟨hq, hq33 | hq32⟩)
      · exact .inl (mem_geodesicSetA.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hq, hq22⟩)
      · exact .inl (mem_geodesicSetA.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hq, hq33⟩)
      · exact .inr (mem_geodesicSetB.mpr (.inr ⟨hq, hq32⟩))
    have hdisj : Disjoint (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2)
        (G.neighborSet (x 3) ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2)) := by
      rw [Set.disjoint_left]; rintro q ⟨_, hq22⟩ ⟨_, hq33 | hq32⟩
      exacts [quartic_false_of_layer hq22 hq33, quartic_false_of_layer hq22 hq32]
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (prop_3_2_i hndb hdiam hx)
    rw [Set.ncard_union_eq hdisj, hx2_22_eq1] at hle; omega
  have hD33_empty : distLayer G (x 1) (x 0) 3 3 = ∅ := by
    ext t; simp only [Set.mem_empty_iff_false, iff_false]
    intro ht33
    have hnt_z12 : ¬ (G.Adj t z₁ ∨ G.Adj t z₂) := fun htz ↦ by
      have ht2 : G.dist t w ≤ 2 := by
        rcases htz with h | h
        · exact quartic_dist_le_two_of_adj hndb.connected h hwz₁.symm
        · exact quartic_dist_le_two_of_adj hndb.connected h hwz₂.symm
      have h5_sub : {w, z₁, z₂, x 3, t} ⊆ G.closerSet w (x 0) := by
        rintro q (rfl | rfl | rfl | rfl | rfl)
        · exact self_mem_closerSet_of_ne hw0.ne
        · exact quartic_mem_closer_lt hndb.connected
            (by rw [dist_eq_one_iff_adj.mpr hwz₁.symm]; have := mem_distLayer.mp hz₁22; omega)
        · exact quartic_mem_closer_lt hndb.connected
            (by rw [dist_eq_one_iff_adj.mpr hwz₂.symm]; have := mem_distLayer.mp hz₂22; omega)
        · exact quartic_mem_closer_lt hndb.connected (by
            have := quartic_dist_le_two_of_adj hndb.connected hx3z₁ hwz₁.symm
            have := mem_distLayer.mp hx3L; omega)
        · exact quartic_mem_closer_lt hndb.connected (by have := mem_distLayer.mp ht33; omega)
      have h5_card : ({w, z₁, z₂, x 3, t} : Set V).ncard = 5 :=
        quartic_ncard_five (quartic_ne_of_layer hwL hz₁22) (quartic_ne_of_layer hwL hz₂22)
          (quartic_ne_of_layer hwL hx3L) (quartic_ne_of_layer hwL ht33)
          hz12 (quartic_ne_of_layer hz₁22 hx3L) (quartic_ne_of_layer hz₁22 ht33)
          (quartic_ne_of_layer hz₂22 hx3L) (quartic_ne_of_layer hz₂22 ht33)
          (quartic_ne_of_layer hx3L ht33)
      exact quartic_false_of_subset_closerSet hndb hw0 h5_sub (by omega)
    have ht_not22 : ∀ z ∈ distLayer G (x 1) (x 0) 2 2, ¬ G.Adj t z := fun z hz22 htz ↦ by
      by_cases hz12' : z = z₁ ∨ z = z₂
      · rcases hz12' with rfl | rfl <;> exact hnt_z12 (by simp [htz])
      · have hz_not_w : ¬ G.Adj z w := fun hzw ↦ by
          have hm : z ∈ G.neighborSet w := hzw.symm; rw [hw_nb] at hm
          rcases hm with rfl | rfl | rfl | rfl
          exacts [quartic_false_of_layer hz22 hx0L, quartic_false_of_layer hz22 hx1L,
            hz12' (.inl rfl), hz12' (.inr rfl)]
        have hex_p : ∃ p ∈ distLayer G (x 1) (x 0) 1 2, G.Adj z p := by
          have hz1 : G.dist z (x 1) = 2 := by have := mem_distLayer.mp hz22; omega
          obtain ⟨p, hzp, hp1⟩ := quartic_exists_pred_dist hndb.connected hz1
          have hpm : p ∈ G.neighborSet (x 1) := (dist_eq_one_iff_adj.mp hp1).symm
          rw [hx1_nb] at hpm
          rcases hpm with rfl | rfl | rfl | hp_eq
          · have := mem_distLayer.mp hz22; rw [dist_eq_one_iff_adj.mpr hzp] at this; omega
          · exact absurd hzp hz_not_w
          · exact ⟨x 2, hx2L, hzp⟩
          · exact ⟨u, huL, hp_eq ▸ hzp⟩
        have hex_q : ∃ q ∈ distLayer G (x 1) (x 0) 2 1, G.Adj z q := by
          have hz0 : G.dist z (x 0) = 2 := by have := mem_distLayer.mp hz22; omega
          obtain ⟨q, hzq, hq0⟩ := quartic_exists_pred_dist hndb.connected hz0
          have hqm : q ∈ G.neighborSet (x 0) := (dist_eq_one_iff_adj.mp hq0).symm
          rw [hx0_nb] at hqm
          rcases hqm with rfl | rfl | hq_eq | hq_eq
          · have := mem_distLayer.mp hz22; rw [dist_eq_one_iff_adj.mpr hzq] at this; omega
          · exact absurd hzq hz_not_w
          · exact ⟨y₂, hy₂L, hq_eq ▸ hzq⟩
          · exact ⟨v, hvL, hq_eq ▸ hzq⟩
        obtain ⟨p, hp12, hzp⟩ := hex_p
        obtain ⟨q, hq21, hzq⟩ := hex_q
        have hp_x1 : G.Adj p (x 1) :=
          dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hp12; omega)
        have hq_x0 : G.Adj q (x 0) :=
          dist_eq_one_iff_adj.mp (by have := mem_distLayer.mp hq21; omega)
        have ht_x1 : G.dist (x 1) t = 3 := by
          rw [G.dist_comm]; have := mem_distLayer.mp ht33; omega
        have ht_x0 : G.dist (x 0) t = 3 := by
          rw [G.dist_comm]; have := mem_distLayer.mp ht33; omega
        have h5_sub : {z, p, q, x 1, x 0} ⊆ G.closerSet z t := by
          rintro a (rfl | rfl | rfl | rfl | rfl)
          · exact self_mem_closerSet_of_ne htz.symm.ne
          · refine quartic_mem_closer_lt hndb.connected ?_
            have := quartic_dist_adj_bounds hndb.connected hp_x1 t
            rw [dist_eq_one_iff_adj.mpr hzp.symm]; omega
          · refine quartic_mem_closer_lt hndb.connected ?_
            have := quartic_dist_adj_bounds hndb.connected hq_x0 t
            rw [dist_eq_one_iff_adj.mpr hzq.symm]; omega
          · refine quartic_mem_closer_lt hndb.connected (by
              have := mem_distLayer.mp hz22; rw [G.dist_comm (u := x 1) (v := z)]; omega)
          · refine quartic_mem_closer_lt hndb.connected (by
              have := mem_distLayer.mp hz22; rw [G.dist_comm (u := x 0) (v := z)]; omega)
        have h5_card : ({z, p, q, x 1, x 0} : Set V).ncard = 5 :=
          quartic_ncard_five_layers hz22 hp12 hq21 hx1L hx0L (by decide)
        exact quartic_false_of_subset_closerSet hndb htz.symm h5_sub (by omega)
    have htx3 : G.Adj t (x 3) := by
      have ht1 : G.dist t (x 1) = 3 := by have := mem_distLayer.mp ht33; omega
      obtain ⟨p, htp, hp1⟩ := quartic_exists_pred_dist hndb.connected ht1
      have hp0 : G.dist p (x 0) = 2 ∨ G.dist p (x 0) = 3 := by
        have t1 := quartic_dist_adj_bounds hndb.connected htp.symm (x 0)
        have t2 := hndb.connected.dist_triangle (u := p) (v := x 1) (w := x 0)
        have := mem_distLayer.mp ht33
        rw [dist_eq_one_iff_adj.mpr h10, hp1] at t2; omega
      rcases hp0 with h2 | h3
      · exact absurd htp (ht_not22 p (by rw [mem_distLayer]; omega))
      · have hp23 : p ∈ distLayer G (x 1) (x 0) 2 3 := by rw [mem_distLayer]; omega
        rw [hD23, Set.mem_singleton_iff] at hp23; exact hp23 ▸ htp
    obtain ⟨c, hx3c, htc⟩ := exists_commonNeighbor_of_edgeRegular her htx3.symm
    have hc_32_33 : c ∈ distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2 := by
      have hnb := lemma_2_1_ii hndb.connected h10 (i := 3) ht33 htc
      have hle_diam : ∀ a : V, G.dist a (x 1) ≤ 3 ∧ G.dist a (x 0) ≤ 3 := fun a ↦ by
        have : Nonempty V := ⟨a⟩
        have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hndb.connected
        exact ⟨hdiam ▸ dist_le_diam hed, hdiam ▸ dist_le_diam hed⟩
      simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
      rcases hnb with ((((((h | h) | h) | h) | h) | h) | h)
      · exact absurd htc (ht_not22 c h)
      · rw [hD23, Set.mem_singleton_iff] at h; exact absurd (h ▸ hx3c) (G.loopless.irrefl _)
      · exact .inr h
      · exact .inl h
      · exfalso; have := (hle_diam c).2; have := mem_distLayer.mp h; omega
      · exfalso; have := (hle_diam c).1; have := mem_distLayer.mp h; omega
      · exfalso; have := (hle_diam c).1; have := mem_distLayer.mp h; omega
    have hsub2 : {t, c} ⊆
        G.neighborSet (x 3) ∩ (distLayer G (x 1) (x 0) 3 3 ∪ distLayer G (x 1) (x 0) 3 2) := by
      rintro q (rfl | rfl)
      · exact ⟨htx3.symm, .inl ht33⟩
      · exact ⟨hx3c, hc_32_33⟩
    have hle := (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans hx3_33_32_le1
    rw [Set.ncard_pair htc.ne] at hle; omega
  have hc22_ge2 : 2 ≤ (distLayer G (x 1) (x 0) 2 2).ncard := by
    have hsub : {z₁, z₂} ⊆ distLayer G (x 1) (x 0) 2 2 := by rintro q (rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hz12] at hle
  have hc22_le5 : (distLayer G (x 1) (x 0) 2 2).ncard ≤ 5 := by
    have hsdiff_sub : distLayer G (x 1) (x 0) 2 2 \ {z₁, z₂} ⊆
        (G.neighborSet (x 2) ∩ distLayer G (x 1) (x 0) 2 2) ∪
          (G.neighborSet u ∩ distLayer G (x 1) (x 0) 2 2) := by
      rintro q ⟨hq22, hqz⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hqz
      have hq1 : G.dist q (x 1) = 2 := by have := mem_distLayer.mp hq22; omega
      obtain ⟨p, hqp, hp1⟩ := quartic_exists_pred_dist hndb.connected hq1
      have hpm : p ∈ G.neighborSet (x 1) := (dist_eq_one_iff_adj.mp hp1).symm
      rw [hx1_nb] at hpm
      rcases hpm with rfl | hpw | rfl | rfl
      · have := mem_distLayer.mp hq22; rw [dist_eq_one_iff_adj.mpr hqp] at this; omega
      · exfalso
        have hqm : q ∈ G.neighborSet w := (hpw ▸ hqp).symm; rw [hw_nb] at hqm
        rcases hqm with rfl | rfl | rfl | rfl
        exacts [quartic_false_of_layer hq22 hx0L, quartic_false_of_layer hq22 hx1L,
          hqz.1 rfl, hqz.2 rfl]
      · exact .inl ⟨hqp.symm, hq22⟩
      · exact .inr ⟨hqp.symm, hq22⟩
    have hu_22_le2 : (G.neighborSet u ∩ distLayer G (x 1) (x 0) 2 2).ncard ≤ 2 := by
      have hsub_u : G.neighborSet u ∩ distLayer G (x 1) (x 0) 2 2 ⊆ G.neighborSet u \ {x 1, x 2} :=
        fun q ⟨hq, hq22⟩ ↦ ⟨hq, by
          rintro (rfl | rfl)
          · exact quartic_false_of_layer hq22 hx1L
          · exact quartic_false_of_layer hq22 hx2L⟩
      have hsub12 : {x 1, x 2} ⊆ G.neighborSet u := by rintro q (rfl | rfl); exacts [hu1, hx2u.symm]
      have hle := Set.ncard_le_ncard hsub_u (Set.toFinite _)
      rw [Set.ncard_sdiff hsub12, quartic_ncard_nb_four hreg, Set.ncard_pair h12.ne] at hle
      exact hle
    have hsdiff_le3 : (distLayer G (x 1) (x 0) 2 2 \ {z₁, z₂}).ncard ≤ 3 := by
      have hle := (Set.ncard_le_ncard hsdiff_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      omega
    have hsub12 : {z₁, z₂} ⊆ distLayer G (x 1) (x 0) 2 2 := by rintro q (rfl | rfl) <;> assumption
    rw [Set.ncard_sdiff hsub12, Set.ncard_pair hz12] at hsdiff_le3; omega
  have hcard_eq : Fintype.card V = 9 + (distLayer G (x 1) (x 0) 2 2).ncard := by
    let S : Finset (ℤ × ℤ) := {(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)}
    have hcov : Set.univ = ⋃ p ∈ S, distLayer G (x 1) (x 0) p.1 p.2 := by
      ext a; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      have ha_mem : a ∈ distLayer G (x 1) (x 0) (G.dist a (x 1)) (G.dist a (x 0)) :=
        mem_distLayer.mpr ⟨rfl, rfl⟩
      obtain ⟨-, -, hi3, hj3, hstep⟩ := mem_distLayer_bounds hndb.connected h10 ha_mem
      rw [hdiam] at hi3 hj3
      have hpair : ((G.dist a (x 1) : ℤ), (G.dist a (x 0) : ℤ)) ∈ S ∨
          ((G.dist a (x 1) : ℤ) = 0 ∧ (G.dist a (x 0) : ℤ) = 0) ∨
          ((G.dist a (x 1) : ℤ) = 3 ∧ (G.dist a (x 0) : ℤ) = 3) := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      rcases hpair with hS | ⟨h01, h00⟩ | ⟨h31, h33⟩
      · exact ⟨_, hS, ha_mem⟩
      · exact absurd (by simp [h01, h00])
          (distLayer_zero_zero hndb.connected h10 ▸ Set.notMem_empty a)
      · exact absurd (by simp [h31, h33]) (hD33_empty ▸ Set.notMem_empty a)
    have hdisj : (S : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ distLayer G (x 1) (x 0) p.1 p.2) :=
      fun _ _ _ _ hne ↦ disjoint_distLayer hne
    have hsum := ncard_biUnion_finset S (fun p ↦ distLayer G (x 1) (x 0) p.1 p.2) hdisj
    rw [← hcov, Set.ncard_univ, Nat.card_eq_fintype_card] at hsum
    have hc01 : (distLayer G (x 1) (x 0) 0 1).ncard = 1 := by
      rw [distLayer_zero_one hndb.connected h10, Set.ncard_singleton]
    have hc10 : (distLayer G (x 1) (x 0) 1 0).ncard = 1 := by
      rw [distLayer_one_zero hndb.connected h10, Set.ncard_singleton]
    rw [hsum]; dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; dsimp only
    rw [hc01, hc10, hc11, hc12, hc21, hc23, hc32]; omega
  have hcard12 : Fintype.card V = 12 := by rcases hdvd3 with ⟨m, hm⟩; omega
  have her12 : G.IsEdgeRegularWith 12 4 1 := hcard12 ▸ her
  rcases nonempty_iso_lineGraph_twelve_four_one her12 with hcube | ⟨⟨φ⟩⟩
  · exact hcube
  · exact absurd (φ.isDistanceBalanced_iff.mpr hndb.isDistanceBalanced)
      not_isDistanceBalanced_lineGraph_mobiusLadderGraph_four

end DiamThree

end Papers.arxiv_2105_10655
