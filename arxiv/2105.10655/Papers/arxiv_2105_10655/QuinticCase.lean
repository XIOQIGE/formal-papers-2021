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

public import PaperLib.Combinatorics.DistanceRegular.LocallyPentagonal
public import Papers.arxiv_2105_10655.ValencyDiam

/-!
# Quintic Regular Nicely Distance-Balanced Graphs

This module formalizes Section 7 (``) of Blas Fernández, Štefko Miklavič, and
Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655` (v1), under
standard Lean axioms:

1. **Layer cardinalities at diameter `3`** (`prop_7_1_ncard_distLayer_one_two`,
   Proposition 7.1, ``): in a finite `5`-regular graph with `G.diam = 3` and
   `G.IsNicelyDistanceBalancedWith 4`, every edge `x₀ ~ x₁` satisfies
   `(distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2`.
2. **Classification of quintic regular NDB graphs** (`thm_7_2_quintic_iso_icosahedron`,
   Theorem 7.2, ``): any finite `5`-regular graph with `G.diam = d ≥ 3` and
   `G.IsNicelyDistanceBalancedWith (d + 1)` is isomorphic to `SimpleGraph.icosahedronGraph`.

## Main declarations

- `Papers.arxiv_2105_10655.prop_7_1_ncard_distLayer_one_two`
- `Papers.arxiv_2105_10655.thm_7_2_quintic_iso_icosahedron`

## Source correspondence

- Proposition 7.1 (`` and Figure 4, ``):
  `prop_7_1_ncard_distLayer_one_two`.
- Theorem 7.2 (``): `thm_7_2_quintic_iso_icosahedron`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10655

open SimpleGraph

/-! ### 1. Local Structure Helpers for Quintic Diameter-Three Graphs -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma ne_of_mem_distLayer {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : a ≠ b :=
  fun h ↦ Set.disjoint_left.mp (disjoint_distLayer hne) ha (h ▸ hb)

private lemma false_of_mem_distLayer {u v a b : V} {i₁ j₁ i₂ j₂ : ℤ}
    (ha : a ∈ distLayer G u v i₁ j₁) (hb : b ∈ distLayer G u v i₂ j₂) (hab : a = b)
    (hne : (i₁, j₁) ≠ (i₂, j₂) := by decide) : False :=
  ne_of_mem_distLayer ha hb hne hab

private lemma dist_gt_one_of_not_adj (hconn : G.Connected) {a b : V} (hne : a ≠ b)
    (hnadj : ¬ G.Adj a b) : 2 ≤ G.dist a b := by
  by_contra hlt
  have h01 : G.dist a b = 0 ∨ G.dist a b = 1 := by omega
  rcases h01 with h0 | h1
  · exact hne (hconn.dist_eq_zero_iff.mp h0)
  · exact hnadj (dist_eq_one_iff_adj.mp h1)

private lemma exists_adj_pred_of_dist_two (hconn : G.Connected) {a b : V}
    (hd : G.dist a b = 2) : ∃ c : V, G.Adj a c ∧ G.Adj c b := by
  obtain ⟨y, hy, hy0, hy2⟩ := exists_isGeodesicOfLength_of_dist_eq hconn hd
  exact ⟨y 1, hy0 ▸ hy.adj (by omega), hy2 ▸ hy.adj (by omega)⟩

private lemma mem_closerSet_of_dist_lt (hconn : G.Connected) {a b w : V}
    (hlt : G.dist w a < G.dist w b) : w ∈ G.closerSet a b :=
  hconn.mem_closerSet_iff.mpr hlt

private lemma distLayer_one_one_nonempty_of_adj [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x y : V} (hxy : G.Adj x y) :
    (distLayer G x y 1 1).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdeg := (degree_eq_one_add_ncard_distLayer hreg hxy).1
  rw [hemp, Set.ncard_empty] at hdeg
  have hcl := ncard_closerSet_of_diam_eq_three hndb.connected hdiam hxy
  rw [hndb.ncard_closerSet_eq hxy] at hcl
  omega

private structure OneTwoEdgeData {V : Type*} (G : SimpleGraph V) (a b : V) where
  p : V
  q₁ : V
  q₂ : V
  r : V
  z : V
  w : V
  hp_mem : p ∈ distLayer G a b 1 2
  hq₁_mem : q₁ ∈ distLayer G a b 2 3
  hq₂_mem : q₂ ∈ distLayer G a b 2 3
  hq_ne : q₁ ≠ q₂
  hr_mem : r ∈ distLayer G a b 2 1
  hz_mem : z ∈ distLayer G a b 1 1
  hw_mem : w ∈ distLayer G a b 2 2
  hp_adj_q₁ : G.Adj p q₁
  hp_adj_q₂ : G.Adj p q₂
  hp_adj_w : G.Adj p w
  hw_adj_q₁ : G.Adj w q₁
  hw_adj_q₂ : G.Adj w q₂
  hp_not_adj_r : ¬ G.Adj p r
  hD21 : distLayer G a b 2 1 = {r}
  hp_nb_D22 : G.neighborSet p ∩ distLayer G a b 2 2 = {w}
  hp_nb : G.neighborSet p = {a, z, q₁, q₂, w}
  hp_closer_a : G.closerSet p a = {p, q₁, q₂, w}
  ha_closer_p : G.closerSet a p = {a, b} ∪ (distLayer G a b 1 1 \ {z})

private lemma exists_oneTwoEdgeData [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {a b : V} (hab : G.Adj a b)
    (h12_eq1 : (distLayer G a b 1 2).ncard = 1) :
    Nonempty (OneTwoEdgeData G a b) := by
  have hcl_ab := ncard_closerSet_of_diam_eq_three hndb.connected hdiam hab
  rw [hndb.ncard_closerSet_eq hab, h12_eq1] at hcl_ab
  have h23_eq2 : (distLayer G a b 2 3).ncard = 2 := by omega
  obtain ⟨hdeg1, hdeg2⟩ := degree_eq_one_add_ncard_distLayer hreg hab
  have h11_eq3 : (distLayer G a b 1 1).ncard = 3 := by omega
  have h21_eq1 : (distLayer G a b 2 1).ncard = 1 := by omega
  obtain ⟨p, hp_eq⟩ := Set.ncard_eq_one.mp h12_eq1
  obtain ⟨q₁, q₂, hq_ne, hq_eq⟩ := Set.ncard_eq_two.mp h23_eq2
  obtain ⟨r, hr_eq⟩ := Set.ncard_eq_one.mp h21_eq1
  have haL : a ∈ distLayer G a b 0 1 := by
    rw [distLayer_zero_one hndb.connected hab]; exact Set.mem_singleton a
  have hbL : b ∈ distLayer G a b 1 0 := by
    rw [distLayer_one_zero hndb.connected hab]; exact Set.mem_singleton b
  have hpL : p ∈ distLayer G a b 1 2 := hp_eq ▸ Set.mem_singleton p
  have hq₁L : q₁ ∈ distLayer G a b 2 3 := hq_eq ▸ Set.mem_insert q₁ {q₂}
  have hq₂L : q₂ ∈ distLayer G a b 2 3 := hq_eq ▸ Set.mem_insert_of_mem q₁ rfl
  have hrL : r ∈ distLayer G a b 2 1 := hr_eq ▸ Set.mem_singleton r
  have hp_memL := mem_distLayer.mp hpL
  have hpa : G.Adj p a := dist_eq_one_iff_adj.mp (by omega)
  have hap : G.Adj a p := hpa.symm
  have hadj_p_of_23 : ∀ {q : V}, q ∈ distLayer G a b 2 3 → G.Adj p q := fun {q} hqL ↦ by
    have hq_memL := mem_distLayer.mp hqL
    obtain ⟨s, hqs, hsa⟩ :=
      exists_adj_pred_of_dist_two hndb.connected (by omega : G.dist q a = 2)
    have ht1 : G.dist q b ≤ G.dist q s + G.dist s b := hndb.connected.dist_triangle
    have ht2 : G.dist s b ≤ G.dist s a + G.dist a b := hndb.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hqs] at ht1
    rw [dist_eq_one_iff_adj.mpr hsa, dist_eq_one_iff_adj.mpr hab] at ht2
    have hsL : s ∈ distLayer G a b 1 2 := by
      rw [mem_distLayer, dist_eq_one_iff_adj.mpr hsa]; omega
    rw [hp_eq, Set.mem_singleton_iff] at hsL
    exact hsL ▸ hqs.symm
  have hpq₁ : G.Adj p q₁ := hadj_p_of_23 hq₁L
  have hpq₂ : G.Adj p q₂ := hadj_p_of_23 hq₂L
  have h11_sub : ∀ {q : V}, q ∈ distLayer G a b 2 3 → G.Adj p q →
      {p, a, b} ∪ (G.neighborSet p ∩ distLayer G a b 1 1) ⊆ G.closerSet p q := by
    intro q hqL hpq
    have hq_memL := mem_distLayer.mp hqL
    rintro v ((hv | hv | hv) | ⟨hpv, hv11⟩)
    · rw [hv]; exact self_mem_closerSet_of_ne hpq.ne
    · rw [hv]; exact mem_closerSet_of_dist_lt hndb.connected (by
        rw [G.dist_comm (u := a) (v := p), G.dist_comm (u := a) (v := q),
          dist_eq_one_iff_adj.mpr hpa]; omega)
    · rw [hv]; exact mem_closerSet_of_dist_lt hndb.connected (by
        rw [G.dist_comm (u := b) (v := p), G.dist_comm (u := b) (v := q)]; omega)
    · have hv_memL := mem_distLayer.mp hv11
      have htri : G.dist q b ≤ G.dist q v + G.dist v b := hndb.connected.dist_triangle
      have hvp : G.dist v p = 1 := dist_eq_one_iff_adj.mpr hpv.symm
      rw [G.dist_comm (u := q) (v := v)] at htri
      exact mem_closerSet_of_dist_lt hndb.connected (by omega)
  have hpab_card : ({p, a, b} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by
        rintro (h | h)
        · exact false_of_mem_distLayer hpL haL h
        · exact false_of_mem_distLayer hpL hbL h),
      Set.ncard_pair hab.ne]
  have hpab_disj : Disjoint ({p, a, b} : Set V) (G.neighborSet p ∩ distLayer G a b 1 1) := by
    rw [Set.disjoint_left]
    rintro v (hv | hv | hv) ⟨_, hv11⟩
    · exact false_of_mem_distLayer hpL hv11 hv.symm
    · exact false_of_mem_distLayer haL hv11 hv.symm
    · exact false_of_mem_distLayer hbL hv11 hv.symm
  have hnb11_le : (G.neighborSet p ∩ distLayer G a b 1 1).ncard ≤ 1 := by
    have hle := Set.ncard_le_ncard (h11_sub hq₁L hpq₁) (Set.toFinite _)
    rw [Set.ncard_union_eq hpab_disj, hpab_card, hndb.ncard_closerSet_eq hpq₁] at hle
    omega
  have hnb11_ne : (G.neighborSet p ∩ distLayer G a b 1 1).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := distLayer_one_one_nonempty_of_adj hreg hdiam hndb hap
    have hz₀_mem := mem_distLayer.mp hz₀
    have haz₀ : G.Adj a z₀ := (dist_eq_one_iff_adj.mp (by omega)).symm
    have hpz₀ : G.Adj p z₀ := (dist_eq_one_iff_adj.mp (by omega)).symm
    have hz₀_nb : z₀ ∈ G.neighborSet a := haz₀
    rw [neighborSet_eq_union_distLayer_left hab] at hz₀_nb
    rcases hz₀_nb with (hzb | hz11) | hz12
    · rw [Set.mem_singleton_iff] at hzb
      have hpb : G.Adj p b := hzb ▸ hpz₀
      have := dist_eq_one_iff_adj.mpr hpb; omega
    · exact ⟨z₀, hpz₀, hz11⟩
    · rw [hp_eq, Set.mem_singleton_iff] at hz12
      exact absurd (hz12 ▸ hpz₀) (G.loopless.irrefl p)
  have hnb11_eq1 : (G.neighborSet p ∩ distLayer G a b 1 1).ncard = 1 :=
    le_antisymm hnb11_le ((Set.ncard_pos (Set.toFinite _)).mpr hnb11_ne)
  obtain ⟨z, hz_nb_eq⟩ := Set.ncard_eq_one.mp hnb11_eq1
  have hz_mem_nb : z ∈ G.neighborSet p ∩ distLayer G a b 1 1 := hz_nb_eq ▸ Set.mem_singleton z
  have hpz : G.Adj p z := hz_mem_nb.1
  have hzL : z ∈ distLayer G a b 1 1 := hz_mem_nb.2
  have hp_not_adj_r : ¬ G.Adj p r := by
    intro hpr
    let x : ℕ → V := fun i ↦ match i with | 0 => b | 1 => a | 2 => p | _ => q₁
    have hx : IsGeodesicOfLength G 3 x := by
      refine isGeodesicOfLength_iff.mpr ⟨fun i hi ↦ ?_, ?_⟩
      · match i with
        | 0 => exact hab.symm
        | 1 => exact hap
        | 2 => exact hpq₁
        | _ + 3 => omega
      · have hq₁_memL := mem_distLayer.mp hq₁L
        change G.dist b q₁ = 3
        rw [G.dist_comm]; omega
    have hp_bd := prop_3_1_ii hndb hdiam (by decide) hx
    change (G.neighborSet p ∩ (distLayer G a b 1 1 ∪ distLayer G a b 2 1)).ncard ≤ 1 at hp_bd
    have hzr : z ≠ r := ne_of_mem_distLayer hzL hrL
    have hsub : {z, r} ⊆ G.neighborSet p ∩ (distLayer G a b 1 1 ∪ distLayer G a b 2 1) := by
      rintro v (hv | hv)
      · rw [hv]; exact ⟨hpz, .inl hzL⟩
      · rw [hv]; exact ⟨hpr, .inr hrL⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hzr] at hle
    omega
  have hS4_sub : ({a, z, q₁, q₂} : Set V) ⊆ G.neighborSet p := by
    rintro v (hv | hv | hv | hv)
    · rw [hv]; exact hpa
    · rw [hv]; exact hpz
    · rw [hv]; exact hpq₁
    · rw [hv]; exact hpq₂
  have hS4_card : ({a, z, q₁, q₂} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by
        rintro (h | h | h)
        · exact false_of_mem_distLayer haL hzL h
        · exact false_of_mem_distLayer haL hq₁L h
        · exact false_of_mem_distLayer haL hq₂L h),
      Set.ncard_insert_of_notMem (by
        rintro (h | h)
        · exact false_of_mem_distLayer hzL hq₁L h
        · exact false_of_mem_distLayer hzL hq₂L h),
      Set.ncard_pair hq_ne]
  have hsdiff_eq1 : (G.neighborSet p \ {a, z, q₁, q₂}).ncard = 1 := by
    rw [Set.ncard_sdiff hS4_sub, G.ncard_neighborSet, hreg p, hS4_card]
  obtain ⟨w, hw_sdiff⟩ := Set.ncard_eq_one.mp hsdiff_eq1
  have hw_mem_sdiff : w ∈ G.neighborSet p \ {a, z, q₁, q₂} := hw_sdiff ▸ Set.mem_singleton w
  have hpw : G.Adj p w := hw_mem_sdiff.1
  have hw_not_S4 : w ∉ ({a, z, q₁, q₂} : Set V) := hw_mem_sdiff.2
  have hp_nb_eq : G.neighborSet p = {a, z, q₁, q₂, w} := by
    have hunion := Set.union_sdiff_cancel hS4_sub
    rw [hw_sdiff] at hunion
    ext v; rw [← hunion]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have hwL : w ∈ distLayer G a b 2 2 := by
    have hnb := lemma_2_1_iii hndb.connected hab (i := 2) hpL hpw
    simp only [Int.reduceSub, Int.reduceAdd, Set.mem_union] at hnb
    rcases hnb with ((((h | h) | h) | h) | h) | h
    · rw [distLayer_zero_one hndb.connected hab, Set.mem_singleton_iff] at h
      exact absurd (.inl h) hw_not_S4
    · have hmem : w ∈ G.neighborSet p ∩ distLayer G a b 1 1 := ⟨hpw, h⟩
      rw [hz_nb_eq, Set.mem_singleton_iff] at hmem
      exact absurd (.inr (.inl hmem)) hw_not_S4
    · rw [hp_eq, Set.mem_singleton_iff] at h
      exact absurd (h ▸ hpw) (G.loopless.irrefl p)
    · rw [hr_eq, Set.mem_singleton_iff] at h
      exact absurd (h ▸ hpw) hp_not_adj_r
    · exact h
    · rw [hq_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact absurd (.inr (.inr (.inl h))) hw_not_S4
      · exact absurd (.inr (.inr (.inr h))) hw_not_S4
  have hp_nb_D22 : G.neighborSet p ∩ distLayer G a b 2 2 = {w} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hpv, hv22⟩ ↦ ?_, fun h ↦ h ▸ ⟨hpw, hwL⟩⟩
    rw [hp_nb_eq] at hpv
    rcases hpv with h | h | h | h | h
    · exact absurd (false_of_mem_distLayer haL hv22 h.symm) False.elim
    · exact absurd (false_of_mem_distLayer hzL hv22 h.symm) False.elim
    · exact absurd (false_of_mem_distLayer hq₁L hv22 h.symm) False.elim
    · exact absurd (false_of_mem_distLayer hq₂L hv22 h.symm) False.elim
    · exact h
  have hadj_w_of_23 : ∀ {q : V}, q ∈ distLayer G a b 2 3 → G.Adj p q → G.Adj w q := by
    intro q hqL hpq
    have hpaz_card : ({p, a, b, z} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by
          rintro (h | h | h)
          · exact false_of_mem_distLayer hpL haL h
          · exact false_of_mem_distLayer hpL hbL h
          · exact false_of_mem_distLayer hpL hzL h),
        Set.ncard_insert_of_notMem (by
          rintro (h | h)
          · exact false_of_mem_distLayer haL hbL h
          · exact false_of_mem_distLayer haL hzL h),
        Set.ncard_pair (ne_of_mem_distLayer hbL hzL)]
    have hpaz_sub : ({p, a, b, z} : Set V) ⊆ G.closerSet p q := by
      rintro v (hv | hv | hv | hv) <;> rw [hv]
      · exact h11_sub hqL hpq (.inl (.inl rfl))
      · exact h11_sub hqL hpq (.inl (.inr (.inl rfl)))
      · exact h11_sub hqL hpq (.inl (.inr (.inr rfl)))
      · exact h11_sub hqL hpq (.inr ⟨hpz, hzL⟩)
    have hcl_eq : G.closerSet p q = {p, a, b, z} :=
      (Set.eq_of_subset_of_ncard_le hpaz_sub
        (by rw [hpaz_card, hndb.ncard_closerSet_eq hpq])).symm
    have hw_not_cl : w ∉ G.closerSet p q := by
      rw [hcl_eq]; rintro (h | h | h | h)
      · exact false_of_mem_distLayer hwL hpL h
      · exact false_of_mem_distLayer hwL haL h
      · exact false_of_mem_distLayer hwL hbL h
      · exact false_of_mem_distLayer hwL hzL h
    rw [hndb.connected.mem_closerSet_iff, G.dist_comm (u := w) (v := p),
      dist_eq_one_iff_adj.mpr hpw] at hw_not_cl
    have hne_wq : w ≠ q := ne_of_mem_distLayer hwL hqL
    have h1 : G.dist w q ≤ 1 := by omega
    have h2 := Nat.le_antisymm h1 (by
      by_contra hlt
      have h0 : G.dist w q = 0 := by omega
      exact hne_wq (hndb.connected.dist_eq_zero_iff.mp h0))
    exact dist_eq_one_iff_adj.mp h2
  have hwq₁ : G.Adj w q₁ := hadj_w_of_23 hq₁L hpq₁
  have hwq₂ : G.Adj w q₂ := hadj_w_of_23 hq₂L hpq₂
  have hp_closer_a : G.closerSet p a = {p, q₁, q₂, w} := by
    have hsub : ({p, q₁, q₂, w} : Set V) ⊆ G.closerSet p a := by
      rintro v (hv | hv | hv | hv) <;> rw [hv]
      · exact self_mem_closerSet_of_ne hpa.ne
      · have h := mem_distLayer.mp hq₁L
        exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := q₁) (v := p), dist_eq_one_iff_adj.mpr hpq₁]; omega)
      · have h := mem_distLayer.mp hq₂L
        exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := q₂) (v := p), dist_eq_one_iff_adj.mpr hpq₂]; omega)
      · have h := mem_distLayer.mp hwL
        exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := w) (v := p), dist_eq_one_iff_adj.mpr hpw]; omega)
    have hcard : ({p, q₁, q₂, w} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by
          rintro (h | h | h)
          · exact false_of_mem_distLayer hpL hq₁L h
          · exact false_of_mem_distLayer hpL hq₂L h
          · exact false_of_mem_distLayer hpL hwL h),
        Set.ncard_insert_of_notMem (by
          rintro (h | h)
          · exact hq_ne h
          · exact false_of_mem_distLayer hq₁L hwL h),
        Set.ncard_pair (ne_of_mem_distLayer hq₂L hwL)]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hndb.ncard_closerSet_eq hpa])).symm
  have ha_closer_p : G.closerSet a p = {a, b} ∪ (distLayer G a b 1 1 \ {z}) := by
    have hsub : {a, b} ∪ (distLayer G a b 1 1 \ {z}) ⊆ G.closerSet a p := by
      rintro v ((hv | hv) | ⟨hv11, hvz⟩)
      · rw [hv]; exact self_mem_closerSet_of_ne hap.ne
      · rw [hv]; exact mem_closerSet_of_dist_lt hndb.connected (by
          rw [G.dist_comm (u := b) (v := a), dist_eq_one_iff_adj.mpr hab,
            G.dist_comm (u := b) (v := p)]; omega)
      · have hv_memL := mem_distLayer.mp hv11
        have hnpv : ¬ G.Adj p v := fun hadj ↦ by
          have hmem : v ∈ G.neighborSet p ∩ distLayer G a b 1 1 := ⟨hadj, hv11⟩
          rw [hz_nb_eq] at hmem; exact hvz hmem
        have h2le := dist_gt_one_of_not_adj hndb.connected (ne_of_mem_distLayer hpL hv11).symm
          (fun h ↦ hnpv h.symm)
        exact mem_closerSet_of_dist_lt hndb.connected (by omega)
    have hdisj : Disjoint ({a, b} : Set V) (distLayer G a b 1 1 \ {z}) := by
      rw [Set.disjoint_left]; rintro v (hv | hv) ⟨hv11, _⟩
      · exact false_of_mem_distLayer haL hv11 hv.symm
      · exact false_of_mem_distLayer hbL hv11 hv.symm
    have hsdiff_card : (distLayer G a b 1 1 \ {z}).ncard = 2 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hzL), h11_eq3, Set.ncard_singleton]
    have hcard : ({a, b} ∪ (distLayer G a b 1 1 \ {z})).ncard = 4 := by
      rw [Set.ncard_union_eq hdisj, Set.ncard_pair hab.ne, hsdiff_card]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hndb.ncard_closerSet_eq hap])).symm
  exact ⟨⟨p, q₁, q₂, r, z, w, hpL, hq₁L, hq₂L, hq_ne, hrL, hzL, hwL, hpq₁, hpq₂, hpw,
    hwq₁, hwq₂, hp_not_adj_r, hr_eq, hp_nb_D22, hp_nb_eq, hp_closer_a, ha_closer_p⟩⟩

end Helpers

/-! ### 2. Quintic Diameter-Three Layer Cardinalities and Icosahedron Classification -/

section QuinticClassification

variable {V : Type*}

/-- **Proposition 7.1 (``):** In a finite `5`-regular simple graph with
`G.diam = 3` and `G.IsNicelyDistanceBalancedWith 4`, every edge `G.Adj x₀ x₁` satisfies
`(distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2`. -/
theorem prop_7_1_ncard_distLayer_one_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) (hdiam : G.diam = 3)
    (hndb : G.IsNicelyDistanceBalancedWith 4) {x₀ x₁ : V} (hadj : G.Adj x₀ x₁) :
    (distLayer G x₁ x₀ 1 2).ncard = 2 ∧ (distLayer G x₁ x₀ 2 1).ncard = 2 := by
  have h10 : G.Adj x₁ x₀ := hadj.symm
  have h12_eq_21 : (distLayer G x₁ x₀ 1 2).ncard = (distLayer G x₁ x₀ 2 1).ncard :=
    lemma_2_2 hreg h10
  by_contra hnot
  obtain ⟨_, h23_ne⟩ := prop_4_4_distLayer_two_three_nonempty hreg hdiam hndb h10
  have h12_ne : (distLayer G x₁ x₀ 1 2).Nonempty := by
    simpa using lemma_2_1_iv_left hndb.connected h10 (i := (2 : ℤ)) (j := (1 : ℤ))
      h23_ne (by decide) (by decide)
  have h12_pos : 0 < (distLayer G x₁ x₀ 1 2).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr h12_ne
  have h23_pos : 0 < (distLayer G x₁ x₀ 2 3).ncard := (Set.ncard_pos (Set.toFinite _)).mpr h23_ne
  have hcl10 := ncard_closerSet_of_diam_eq_three hndb.connected hdiam h10
  rw [hndb.ncard_closerSet_eq h10] at hcl10
  have h12_eq1 : (distLayer G x₁ x₀ 1 2).ncard = 1 := by omega
  have h21_eq1 : (distLayer G x₀ x₁ 1 2).ncard = 1 := by
    rw [distLayer_comm]; omega
  obtain ⟨d₁⟩ := exists_oneTwoEdgeData hreg hdiam hndb h10 h12_eq1
  obtain ⟨d₂⟩ := exists_oneTwoEdgeData hreg hdiam hndb hadj h21_eq1
  have hx₀L : x₀ ∈ distLayer G x₁ x₀ 1 0 := by
    rw [distLayer_one_zero hndb.connected h10]; exact Set.mem_singleton x₀
  have hx₁L : x₁ ∈ distLayer G x₁ x₀ 0 1 := by
    rw [distLayer_zero_one hndb.connected h10]; exact Set.mem_singleton x₁
  have hd₂p_mem : d₂.p ∈ distLayer G x₁ x₀ 2 1 := by
    rw [← distLayer_comm]; exact d₂.hp_mem
  have hd₂p_eq : d₂.p = d₁.r := by
    have hm := hd₂p_mem
    rwa [d₁.hD21, Set.mem_singleton_iff] at hm
  have hd₂q₁_mem : d₂.q₁ ∈ distLayer G x₁ x₀ 3 2 := by
    rw [← distLayer_comm]; exact d₂.hq₁_mem
  have hd₂q₂_mem : d₂.q₂ ∈ distLayer G x₁ x₀ 3 2 := by
    rw [← distLayer_comm]; exact d₂.hq₂_mem
  have hw_ne : d₁.w ≠ d₂.w := by
    intro hw_eq
    have hsub6 : {d₁.p, d₁.q₁, d₁.q₂, d₂.p, d₂.q₁, d₂.q₂} ⊆ G.neighborSet d₁.w := by
      rintro v (hv | hv | hv | hv | hv | hv) <;> rw [hv]
      · exact d₁.hp_adj_w.symm
      · exact d₁.hw_adj_q₁
      · exact d₁.hw_adj_q₂
      · exact (hw_eq ▸ d₂.hp_adj_w).symm
      · exact hw_eq ▸ d₂.hw_adj_q₁
      · exact hw_eq ▸ d₂.hw_adj_q₂
    have hcard6 : ({d₁.p, d₁.q₁, d₁.q₂, d₂.p, d₂.q₁, d₂.q₂} : Set V).ncard = 6 := by
      rw [Set.ncard_insert_of_notMem (by
          rintro (h | h | h | h | h)
          · exact false_of_mem_distLayer d₁.hp_mem d₁.hq₁_mem h
          · exact false_of_mem_distLayer d₁.hp_mem d₁.hq₂_mem h
          · exact false_of_mem_distLayer d₁.hp_mem hd₂p_mem h
          · exact false_of_mem_distLayer d₁.hp_mem hd₂q₁_mem h
          · exact false_of_mem_distLayer d₁.hp_mem hd₂q₂_mem h),
        Set.ncard_insert_of_notMem (by
          rintro (h | h | h | h)
          · exact d₁.hq_ne h
          · exact false_of_mem_distLayer d₁.hq₁_mem hd₂p_mem h
          · exact false_of_mem_distLayer d₁.hq₁_mem hd₂q₁_mem h
          · exact false_of_mem_distLayer d₁.hq₁_mem hd₂q₂_mem h),
        Set.ncard_insert_of_notMem (by
          rintro (h | h | h)
          · exact false_of_mem_distLayer d₁.hq₂_mem hd₂p_mem h
          · exact false_of_mem_distLayer d₁.hq₂_mem hd₂q₁_mem h
          · exact false_of_mem_distLayer d₁.hq₂_mem hd₂q₂_mem h),
        Set.ncard_insert_of_notMem (by
          rintro (h | h)
          · exact false_of_mem_distLayer hd₂p_mem hd₂q₁_mem h
          · exact false_of_mem_distLayer hd₂p_mem hd₂q₂_mem h),
        Set.ncard_pair d₂.hq_ne]
    have hle := Set.ncard_le_ncard hsub6 (Set.toFinite _)
    rw [hcard6, G.ncard_neighborSet, hreg d₁.w] at hle
    omega
  have hdist_p_q1 : G.dist d₁.p d₂.q₁ = 3 := by
    have hnot_cl : d₂.q₁ ∉ G.closerSet d₁.p x₁ := by
      rw [d₁.hp_closer_a]
      rintro (h | h | h | h)
      · exact false_of_mem_distLayer hd₂q₁_mem d₁.hp_mem h
      · exact false_of_mem_distLayer hd₂q₁_mem d₁.hq₁_mem h
      · exact false_of_mem_distLayer hd₂q₁_mem d₁.hq₂_mem h
      · exact false_of_mem_distLayer hd₂q₁_mem d₁.hw_mem h
    rw [hndb.connected.mem_closerSet_iff] at hnot_cl
    have hq₁1 : G.dist d₂.q₁ x₁ = 3 := by
      have := mem_distLayer.mp hd₂q₁_mem; omega
    have hle3 : G.dist d₂.q₁ d₁.p ≤ 3 := by
      have : Nonempty V := ⟨d₁.p⟩
      exact hdiam ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hndb.connected)
    rw [G.dist_comm]; omega
  have hdist_p_p2 : G.dist d₁.p d₂.p = 2 := by
    have hnot_cl : d₂.p ∉ G.closerSet x₁ d₁.p := by
      rw [d₁.ha_closer_p]
      rintro ((h | h) | ⟨h11, _⟩)
      · exact false_of_mem_distLayer hd₂p_mem hx₁L h
      · exact false_of_mem_distLayer hd₂p_mem hx₀L h
      · exact false_of_mem_distLayer hd₂p_mem h11 rfl
    rw [hndb.connected.mem_closerSet_iff] at hnot_cl
    have hp21 : G.dist d₂.p x₁ = 2 := by
      have := mem_distLayer.mp hd₂p_mem; omega
    have h2le : 2 ≤ G.dist d₂.p d₁.p :=
      dist_gt_one_of_not_adj hndb.connected (ne_of_mem_distLayer hd₂p_mem d₁.hp_mem)
        (fun h ↦ d₁.hp_not_adj_r (hd₂p_eq ▸ h.symm))
    rw [G.dist_comm]; omega
  have hadj_z_p2 : G.Adj d₁.z d₂.p := by
    obtain ⟨c, hpc, hcp2⟩ := exists_adj_pred_of_dist_two hndb.connected hdist_p_p2
    have hc_nb : c ∈ G.neighborSet d₁.p := hpc
    rw [d₁.hp_nb] at hc_nb
    rcases hc_nb with h | h | h | h | h <;> rw [h] at hcp2
    · have := mem_distLayer.mp hd₂p_mem
      have := dist_eq_one_iff_adj.mpr hcp2.symm; omega
    · exact hcp2
    · exfalso
      have htri : G.dist d₁.q₁ x₀ ≤ G.dist d₁.q₁ d₂.p + G.dist d₂.p x₀ :=
        hndb.connected.dist_triangle
      have hq₁0 := mem_distLayer.mp d₁.hq₁_mem
      have hp₂0 := mem_distLayer.mp hd₂p_mem
      rw [dist_eq_one_iff_adj.mpr hcp2] at htri; omega
    · exfalso
      have htri : G.dist d₁.q₂ x₀ ≤ G.dist d₁.q₂ d₂.p + G.dist d₂.p x₀ :=
        hndb.connected.dist_triangle
      have hq₂0 := mem_distLayer.mp d₁.hq₂_mem
      have hp₂0 := mem_distLayer.mp hd₂p_mem
      rw [dist_eq_one_iff_adj.mpr hcp2] at htri; omega
    · exfalso
      have hw_mem22 : d₁.w ∈ distLayer G x₀ x₁ 2 2 := by
        rw [distLayer_comm]; exact d₁.hw_mem
      have hmem : d₁.w ∈ G.neighborSet d₂.p ∩ distLayer G x₀ x₁ 2 2 := ⟨hcp2.symm, hw_mem22⟩
      rw [d₂.hp_nb_D22, Set.mem_singleton_iff] at hmem
      exact hw_ne hmem
  have hsub5 : {d₂.p, x₀, x₁, d₁.z, d₁.p} ⊆ G.closerSet d₂.p d₂.q₁ := by
    have hq₁L := mem_distLayer.mp hd₂q₁_mem
    have hp₂L := mem_distLayer.mp hd₂p_mem
    rintro v (hv | hv | hv | hv | hv) <;> rw [hv]
    · exact self_mem_closerSet_of_ne d₂.hp_adj_q₁.ne
    · exact mem_closerSet_of_dist_lt hndb.connected (by
        rw [G.dist_comm (u := x₀) (v := d₂.p), G.dist_comm (u := x₀) (v := d₂.q₁)]; omega)
    · exact mem_closerSet_of_dist_lt hndb.connected (by
        rw [G.dist_comm (u := x₁) (v := d₂.p), G.dist_comm (u := x₁) (v := d₂.q₁)]; omega)
    · have hzL := mem_distLayer.mp d₁.hz_mem
      have hz_p2 : G.dist d₁.z d₂.p = 1 := dist_eq_one_iff_adj.mpr hadj_z_p2
      have htri : G.dist d₂.q₁ x₁ ≤ G.dist d₂.q₁ d₁.z + G.dist d₁.z x₁ :=
        hndb.connected.dist_triangle
      rw [G.dist_comm (u := d₂.q₁) (v := d₁.z)] at htri
      exact mem_closerSet_of_dist_lt hndb.connected (by omega)
    · exact mem_closerSet_of_dist_lt hndb.connected (by omega)
  have hcard5 : ({d₂.p, x₀, x₁, d₁.z, d₁.p} : Set V).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by
        rintro (h | h | h | h)
        · exact false_of_mem_distLayer hd₂p_mem hx₀L h
        · exact false_of_mem_distLayer hd₂p_mem hx₁L h
        · exact false_of_mem_distLayer hd₂p_mem d₁.hz_mem h
        · exact false_of_mem_distLayer hd₂p_mem d₁.hp_mem h),
      Set.ncard_insert_of_notMem (by
        rintro (h | h | h)
        · exact false_of_mem_distLayer hx₀L hx₁L h
        · exact false_of_mem_distLayer hx₀L d₁.hz_mem h
        · exact false_of_mem_distLayer hx₀L d₁.hp_mem h),
      Set.ncard_insert_of_notMem (by
        rintro (h | h)
        · exact false_of_mem_distLayer hx₁L d₁.hz_mem h
        · exact false_of_mem_distLayer hx₁L d₁.hp_mem h),
      Set.ncard_pair (ne_of_mem_distLayer d₁.hz_mem d₁.hp_mem)]
  have hle := Set.ncard_le_ncard hsub5 (Set.toFinite _)
  rw [hcard5, hndb.ncard_closerSet_eq d₂.hp_adj_q₁] at hle
  omega

/-- **Theorem 7.2 (``):** Every finite `5`-regular graph with diameter `d ≥ 3`
that is nicely distance-balanced with index `d + 1` is isomorphic to
`SimpleGraph.icosahedronGraph`. -/
theorem thm_7_2_quintic_iso_icosahedron [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree 5) (hdiam : G.diam = d) (hd3 : 3 ≤ d)
    (hndb : G.IsNicelyDistanceBalancedWith (d + 1)) :
    Nonempty (G ≃g icosahedronGraph) := by
  have hd_eq3 : d = 3 := thm_4_2_iii hreg hdiam hd3 hndb
  subst hd_eq3
  have hlam : ∀ u v : V, G.Adj u v → Fintype.card (G.commonNeighbors u v) = 2 := by
    intro u v huv
    have h12 := (prop_7_1_ncard_distLayer_one_two hreg hdiam hndb huv.symm).1
    have hdeg := (degree_eq_one_add_ncard_distLayer hreg huv).1
    rw [← ncard_distLayer_one_one]
    omega
  exact nonempty_iso_icosahedronGraph_of_connected_of_isRegularOfDegree_five
    hndb.connected hreg hlam

end QuinticClassification

end Papers.arxiv_2105_10655
