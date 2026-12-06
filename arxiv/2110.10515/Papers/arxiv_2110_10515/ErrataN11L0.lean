module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.ErrataN11Helpers

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shared Case Eliminations and `l = 0` Case for `n = 11` (`arXiv:2110.10515`)

Provides the shared `e(G[R]) = 7` / `S₄`–`S₅` minor contradictions (`e7_T3_all_pos_absurd`,
`two_T_e7_four_disjoint_absurd`) and rules out the `l = 0` degree-`5` case (`n11_l0_absurd`) for
an `11`-vertex, `23`-edge, `(doubleStar 3 3)`-free topologically planar simple graph.

## Main declarations

* `Papers.«arxiv-2110.10515».e7_T3_all_pos_absurd`: `K_{3,3}` minor contradiction when the
  `5`-vertex complement `R` has `7` edges and `3` low-degree vertices each sending an edge to `A`.
* `Papers.«arxiv-2110.10515».two_T_e7_four_disjoint_absurd`: eliminates `|S₄| ≤ 2` when two
  vertices in `T` send `4` edges to `A`.
* `Papers.«arxiv-2110.10515».n11_l0_absurd`: rules out a degree-`5` vertex `v` having zero
  neighbors of degree `≤ 3` in an `11`-vertex `23`-edge `(doubleStar 3 3)`-free planar graph.

## Source correspondence

Supports the `n = 11` witness disproof for `Theorem \ref{doublestarsmain}(v)`
(`main.tex`, line 164).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section SharedCaseHelpers

/-- If the `5`-vertex complement `R` has `7` edges and its degree-`≤ 2` set `T` has size `3`
with every vertex in `T` adjacent to at least one vertex of `A ⊆ N(v)` (where each `w ∈ A` has
at most `1` outer edge), then `G` contains a `K_{3,3}` minor, contradicting planarity. -/
theorem e7_T3_all_pos_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {v : V} {A : Finset V} (hAN : A ⊆ G.neighborFinset v)
    (hout1 : ∀ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w ≤ 1)
    {R : Finset V} (hReq : R = (insert v (G.neighborFinset v))ᶜ) (hR5 : R.card = 5)
    (he7 : (G.induce (R : Set V)).edgeFinset.card = 7)
    {T : Finset V} (hTeq : T = R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2)
    (hT3 : T.card = 3) (hpos : ∀ z ∈ T, 1 ≤ (G.neighborFinset z ∩ A).card) :
    False := by
  let H := insert v (G.neighborFinset v)
  have hT_sub : T ⊆ R := by rw [hTeq]; exact Finset.filter_subset _ _
  have hRT_card : (R \ T).card = 2 := by
    rw [Finset.card_sdiff_of_subset hT_sub, hR5, hT3]
  obtain ⟨y₁, y₂, hy12, hRT_eq⟩ := Finset.card_eq_two.mp hRT_card
  obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, hT_eq⟩ := Finset.card_eq_three.mp hT3
  have hy1RT : y₁ ∈ R \ T := hRT_eq ▸ Finset.mem_insert_self y₁ {y₂}
  have hy2RT : y₂ ∈ R \ T := hRT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
  have hz1T : z₁ ∈ T := hT_eq ▸ Finset.mem_insert_self z₁ {z₂, z₃}
  have hz2T : z₂ ∈ T := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z₂ {z₃})
  have hz3T : z₃ ∈ T := hT_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₃))
  have hadj_RT := (five_set_e7_structure G hR5 he7).2.2.2 (hTeq ▸ hT3)
  have hy1z : G.Adj y₁ z₁ ∧ G.Adj y₁ z₂ ∧ G.Adj y₁ z₃ :=
    ⟨hadj_RT y₁ (hTeq ▸ hy1RT) z₁ (hTeq ▸ hz1T),
     hadj_RT y₁ (hTeq ▸ hy1RT) z₂ (hTeq ▸ hz2T),
     hadj_RT y₁ (hTeq ▸ hy1RT) z₃ (hTeq ▸ hz3T)⟩
  have hy2z : G.Adj y₂ z₁ ∧ G.Adj y₂ z₂ ∧ G.Adj y₂ z₃ :=
    ⟨hadj_RT y₂ (hTeq ▸ hy2RT) z₁ (hTeq ▸ hz1T),
     hadj_RT y₂ (hTeq ▸ hy2RT) z₂ (hTeq ▸ hz2T),
     hadj_RT y₂ (hTeq ▸ hy2RT) z₃ (hTeq ▸ hz3T)⟩
  obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp (hpos z₁ hz1T)
  obtain ⟨w₂, hw2⟩ := Finset.card_pos.mp (hpos z₂ hz2T)
  obtain ⟨w₃, hw3⟩ := Finset.card_pos.mp (hpos z₃ hz3T)
  rcases Finset.mem_inter.mp hw1 with ⟨hz1w1, hw1A⟩
  rcases Finset.mem_inter.mp hw2 with ⟨hz2w2, hw2A⟩
  rcases Finset.mem_inter.mp hw3 with ⟨hz3w3, hw3A⟩
  have hz1R : z₁ ∈ R := hT_sub hz1T
  have hz2R : z₂ ∈ R := hT_sub hz2T
  have hz3R : z₃ ∈ R := hT_sub hz3T
  have hy1R : y₁ ∈ R := Finset.sdiff_subset hy1RT
  have hy2R : y₂ ∈ R := Finset.sdiff_subset hy2RT
  have hdisj_w12 : w₁ ≠ w₂ := fun h ↦ by
    have hdj := disjoint_complement_inter_of_outer_le_one hout1
      (hReq ▸ hz1R) (hReq ▸ hz2R) hz12
    exact Finset.disjoint_left.mp hdj hw1 (h ▸ hw2)
  have hdisj_w13 : w₁ ≠ w₃ := fun h ↦ by
    have hdj := disjoint_complement_inter_of_outer_le_one hout1
      (hReq ▸ hz1R) (hReq ▸ hz3R) hz13
    exact Finset.disjoint_left.mp hdj hw1 (h ▸ hw3)
  have hdisj_w23 : w₂ ≠ w₃ := fun h ↦ by
    have hdj := disjoint_complement_inter_of_outer_le_one hout1
      (hReq ▸ hz2R) (hReq ▸ hz3R) hz23
    exact Finset.disjoint_left.mp hdj hw2 (h ▸ hw3)
  have hA_in_H : ∀ w ∈ A, w ∈ H := fun w hwA ↦ Finset.mem_insert_of_mem (hAN hwA)
  have hR_not_H : ∀ r ∈ R, r ∉ H := fun r hrR ↦ Finset.mem_compl.mp (hReq ▸ hrR)
  have hv_in_H : v ∈ H := Finset.mem_insert_self v _
  have hdisj_zw : Disjoint ({z₁, z₂, z₃} : Finset V) ({w₁, w₂, w₃} : Finset V) := by
    rw [Finset.disjoint_left]
    intro x hxz hxw
    have hxR : x ∈ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxz
      rcases hxz with rfl | rfl | rfl <;> assumption
    have hxH : x ∈ H := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxw
      rcases hxw with rfl | rfl | rfl <;> exact hA_in_H _ (by assumption)
    exact hR_not_H x hxR hxH
  have hdisj_L_R :
      Disjoint ({y₁, y₂, v} : Finset V) ({z₁, z₂, z₃, w₁, w₂, w₃} : Finset V) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxL hxR'
    rcases hxL with rfl | rfl | rfl
    · rcases hxR' with h | h | h | h | h | h <;> subst h
      · exact (Finset.mem_sdiff.mp hy1RT).2 hz1T
      · exact (Finset.mem_sdiff.mp hy1RT).2 hz2T
      · exact (Finset.mem_sdiff.mp hy1RT).2 hz3T
      · exact hR_not_H _ hy1R (hA_in_H _ hw1A)
      · exact hR_not_H _ hy1R (hA_in_H _ hw2A)
      · exact hR_not_H _ hy1R (hA_in_H _ hw3A)
    · rcases hxR' with h | h | h | h | h | h <;> subst h
      · exact (Finset.mem_sdiff.mp hy2RT).2 hz1T
      · exact (Finset.mem_sdiff.mp hy2RT).2 hz2T
      · exact (Finset.mem_sdiff.mp hy2RT).2 hz3T
      · exact hR_not_H _ hy2R (hA_in_H _ hw1A)
      · exact hR_not_H _ hy2R (hA_in_H _ hw2A)
      · exact hR_not_H _ hy2R (hA_in_H _ hw3A)
    · rcases hxR' with h | h | h | h | h | h <;> subst h
      · exact hR_not_H _ hz1R hv_in_H
      · exact hR_not_H _ hz2R hv_in_H
      · exact hR_not_H _ hz3R hv_in_H
      · exact G.notMem_neighborFinset_self _ (hAN hw1A)
      · exact G.notMem_neighborFinset_self _ (hAN hw2A)
      · exact G.notMem_neighborFinset_self _ (hAN hw3A)
  have hy1v : y₁ ≠ v := fun h ↦ hR_not_H _ hy1R (h ▸ hv_in_H)
  have hy2v : y₂ ≠ v := fun h ↦ hR_not_H _ hy2R (h ▸ hv_in_H)
  exact k33_minor_three_pairs hpl hdisj_L_R hy12 hy1v hy2v hz12 hz13 hz23
    hdisj_w12 hdisj_w13 hdisj_w23 hdisj_zw hy1z hy2z
    ⟨(G.mem_neighborFinset z₁ w₁).mp hz1w1,
     (G.mem_neighborFinset z₂ w₂).mp hz2w2,
     (G.mem_neighborFinset z₃ w₃).mp hz3w3⟩
    ⟨(G.mem_neighborFinset v w₁).mp (hAN hw1A),
     (G.mem_neighborFinset v w₂).mp (hAN hw2A),
     (G.mem_neighborFinset v w₃).mp (hAN hw3A)⟩

/-- If at most `2` vertices of `A ⊆ N(v)` have degree `4` and two distinct vertices `z₁, z₂ ∈ Hᶜ`
of induced degree `2` in `Hᶜ` send `4` combined edges into `A`, then `G` cannot be
`(doubleStar 3 3)`-free with maximum degree `≤ 5`. -/
theorem two_T_e7_four_disjoint_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 3).Free G)
    (hmax5 : ∀ x : V, G.degree x ≤ 5) {v : V} (hdv : G.degree v = 5)
    {A : Finset V} (hAN : A ⊆ G.neighborFinset v) (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    (hout1 : ∀ w ∈ A, outerEdgeCount G (insert v (G.neighborFinset v)) w ≤ 1)
    (hS4_le : (A.filter fun w ↦ G.degree w = 4).card ≤ 2)
    {z₁ z₂ : V} (hz1R : z₁ ∈ (insert v (G.neighborFinset v))ᶜ)
    (hz2R : z₂ ∈ (insert v (G.neighborFinset v))ᶜ) (h12 : z₁ ≠ z₂)
    (hz1_in : (G.neighborFinset z₁ ∩ (insert v (G.neighborFinset v))ᶜ).card = 2)
    (hz2_in : (G.neighborFinset z₂ ∩ (insert v (G.neighborFinset v))ᶜ).card = 2)
    (hsum4 : (G.neighborFinset z₁ ∩ A).card + (G.neighborFinset z₂ ∩ A).card = 4) :
    False := by
  let S₄ := A.filter fun w ↦ G.degree w = 4
  have hd1_le3 : (G.neighborFinset z₁ ∩ A).card ≤ 3 := by
    have hdeg := complement_deg_split_ew G hAN (Finset.mem_compl.mp hz1R)
    have h5 := hmax5 z₁
    omega
  have hd2_le3 : (G.neighborFinset z₂ ∩ A).card ≤ 3 := by
    have hdeg := complement_deg_split_ew G hAN (Finset.mem_compl.mp hz2R)
    have h5 := hmax5 z₂
    omega
  rcases (by omega :
      (3 ≤ (G.neighborFinset z₁ ∩ A).card) ∨
      (3 ≤ (G.neighborFinset z₂ ∩ A).card) ∨
      ((G.neighborFinset z₁ ∩ A).card = 2 ∧ (G.neighborFinset z₂ ∩ A).card = 2)) with
      h31 | h32 | ⟨h21, h22⟩
  · have hsub : G.neighborFinset z₁ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2,
        complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz1R hz1_in (by omega) w hw⟩
    have hle := Finset.card_le_card hsub
    dsimp only [S₄] at hle
    omega
  · have hsub : G.neighborFinset z₂ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2,
        complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz2R hz2_in (by omega) w hw⟩
    have hle := Finset.card_le_card hsub
    dsimp only [S₄] at hle
    omega
  · have hsub1 : G.neighborFinset z₁ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2,
        complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz1R hz1_in (by omega) w hw⟩
    have hsub2 : G.neighborFinset z₂ ∩ A ⊆ S₄ := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2,
        complement_indeg_two_card_ge2_subset hfree hdv hAN hA4 hz2R hz2_in (by omega) w hw⟩
    have hdj := disjoint_complement_inter_of_outer_le_one hout1 hz1R hz2R h12
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdj, h21, h22] at hle
    dsimp only [S₄] at hle
    omega

private lemma k33_minor_two_branch_S4_S5 {V : Type*}
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {v z₁ z₂ y₁ y₂ y₃ : V} {S₅ : Finset V}
    (hvz1 : v ≠ z₁) (hvz2 : v ≠ z₂) (hz12 : z₁ ≠ z₂)
    (hvS5 : v ∉ S₅) (hz1S5 : z₁ ∉ S₅) (hz2S5 : z₂ ∉ S₅)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (hvy1 : v ≠ y₁) (hvy2 : v ≠ y₂) (hvy3 : v ≠ y₃)
    (hz1y1 : z₁ ≠ y₁) (hz1y2 : z₁ ≠ y₂) (hz1y3 : z₁ ≠ y₃)
    (hz2y1 : z₂ ≠ y₁) (hz2y2 : z₂ ≠ y₂) (hz2y3 : z₂ ≠ y₃)
    (hy1S5 : y₁ ∉ S₅) (hy2S5 : y₂ ∉ S₅) (hy3S5 : y₃ ∉ S₅)
    (hv4 : G.Adj v y₁ ∧ G.Adj v y₂ ∧ G.Adj v y₃)
    (hz14 : G.Adj z₁ y₁ ∧ G.Adj z₁ y₂ ∧ G.Adj z₁ y₃)
    (hz25 : ∀ a ∈ S₅, G.Adj z₂ a)
    (h54 : (∃ a ∈ S₅, G.Adj a y₁) ∧ (∃ a ∈ S₅, G.Adj a y₂) ∧ (∃ a ∈ S₅, G.Adj a y₃)) :
    False := by
  classical
  let B : Fin 3 ⊕ Fin 3 → Set V
    | .inl 0 => {v}
    | .inl 1 => {z₁}
    | .inl 2 => (insert z₂ S₅ : Finset V)
    | .inr 0 => {y₁}
    | .inr 1 => {y₂}
    | .inr 2 => {y₃}
  have hsing : ∀ x : V, (G.induce ({x} : Set V)).Connected := fun x ↦
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }
  have hB2_conn : (G.induce (B (.inl 2))).Connected := by
    let z₂' : ↥(B (.inl 2)) := ⟨z₂, Finset.mem_insert_self z₂ S₅⟩
    have hreach : ∀ x : ↥(B (.inl 2)), (G.induce (B (.inl 2))).Reachable z₂' x := fun ⟨x, hx⟩ ↦ by
      simp only [B, Finset.mem_coe, Finset.mem_insert] at hx
      rcases hx with rfl | hxS
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (hz25 x hxS)
    exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨z₂'⟩ }
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i
        · exact Set.singleton_nonempty v
        · exact Set.singleton_nonempty z₁
        · exact ⟨z₂, Finset.mem_insert_self z₂ S₅⟩
      · fin_cases j
        · exact Set.singleton_nonempty y₁
        · exact Set.singleton_nonempty y₂
        · exact Set.singleton_nonempty y₃
    · rintro (i | j)
      · fin_cases i
        · exact hsing v
        · exact hsing z₁
        · exact hB2_conn
      · fin_cases j
        · exact hsing y₁
        · exact hsing y₂
        · exact hsing y₃
    · intro p q hpq
      have hdisj_lr : ∀ i j : Fin 3, Disjoint (B (.inl i)) (B (.inr j)) := fun i j ↦ by
        rw [Set.disjoint_left]
        intro x hxp hxq
        fin_cases i <;> fin_cases j <;>
          simp only [B, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert] at hxp hxq
        · exact hvy1 (hxp.symm.trans hxq)
        · exact hvy2 (hxp.symm.trans hxq)
        · exact hvy3 (hxp.symm.trans hxq)
        · exact hz1y1 (hxp.symm.trans hxq)
        · exact hz1y2 (hxp.symm.trans hxq)
        · exact hz1y3 (hxp.symm.trans hxq)
        · subst hxq; rcases hxp with rfl | hxS
          · exact hz2y1 rfl
          · exact hy1S5 hxS
        · subst hxq; rcases hxp with rfl | hxS
          · exact hz2y2 rfl
          · exact hy2S5 hxS
        · subst hxq; rcases hxp with rfl | hxS
          · exact hz2y3 rfl
          · exact hy3S5 hxS
      rcases p with i | j <;> rcases q with i' | j'
      · rw [Set.disjoint_left]
        intro x hxp hxq
        fin_cases i <;> fin_cases i' <;>
          simp only [B, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert] at hxp hxq
        · exact hpq rfl
        · exact hvz1 (hxp.symm.trans hxq)
        · subst hxp; rcases hxq with rfl | hxS
          · exact hvz2 rfl
          · exact hvS5 hxS
        · exact hvz1.symm (hxp.symm.trans hxq)
        · exact hpq rfl
        · subst hxp; rcases hxq with rfl | hxS
          · exact hz12 rfl
          · exact hz1S5 hxS
        · subst hxq; rcases hxp with rfl | hxS
          · exact hvz2.symm rfl
          · exact hvS5 hxS
        · subst hxq; rcases hxp with rfl | hxS
          · exact hz12.symm rfl
          · exact hz1S5 hxS
        · exact hpq rfl
      · exact hdisj_lr i j'
      · exact (hdisj_lr i' j).symm
      · rw [Set.disjoint_left]
        intro x hxp hxq
        fin_cases j <;> fin_cases j' <;> simp only [B, Set.mem_singleton_iff] at hxp hxq
        · exact hpq rfl
        · exact hy12 (hxp.symm.trans hxq)
        · exact hy13 (hxp.symm.trans hxq)
        · exact hy12.symm (hxp.symm.trans hxq)
        · exact hpq rfl
        · exact hy23 (hxp.symm.trans hxq)
        · exact hy13.symm (hxp.symm.trans hxq)
        · exact hy23.symm (hxp.symm.trans hxq)
        · exact hpq rfl
    · have hpair : ∀ i j : Fin 3, ∃ a ∈ B (.inl i), ∃ b ∈ B (.inr j), G.Adj a b := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨v, rfl, y₁, rfl, hv4.1⟩
        · exact ⟨v, rfl, y₂, rfl, hv4.2.1⟩
        · exact ⟨v, rfl, y₃, rfl, hv4.2.2⟩
        · exact ⟨z₁, rfl, y₁, rfl, hz14.1⟩
        · exact ⟨z₁, rfl, y₂, rfl, hz14.2.1⟩
        · exact ⟨z₁, rfl, y₃, rfl, hz14.2.2⟩
        · obtain ⟨a, haS, hay⟩ := h54.1
          exact ⟨a, Finset.mem_insert_of_mem haS, y₁, rfl, hay⟩
        · obtain ⟨a, haS, hay⟩ := h54.2.1
          exact ⟨a, Finset.mem_insert_of_mem haS, y₂, rfl, hay⟩
        · obtain ⟨a, haS, hay⟩ := h54.2.2
          exact ⟨a, Finset.mem_insert_of_mem haS, y₃, rfl, hay⟩
      rintro (i | j) (i' | j') hpq
      · simp at hpq
      · exact hpair i j'
      · obtain ⟨a, ha, b, hb, hab⟩ := hpair i' j
        exact ⟨b, hb, a, ha, hab.symm⟩
      · simp at hpq
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

private lemma k33_s4_s5_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) {v : V} (hdv : G.degree v = 5)
    {S₅ S₄ : Finset V} (hS5N : S₅ ⊆ G.neighborFinset v) (hS4N : S₄ ⊆ G.neighborFinset v)
    (hdisj_54 : Disjoint S₅ S₄) (hunion_54 : S₅ ∪ S₄ = G.neighborFinset v)
    (hS5_card : S₅.card = 2) (hS4_card : S₄.card = 3)
    (hS5_deg : ∀ a ∈ S₅, G.degree a = 5) (hS4_deg : ∀ y ∈ S₄, G.degree y = 4)
    {z₁ z₂ : V} (hz1H : z₁ ∈ (insert v (G.neighborFinset v))ᶜ)
    (hz2H : z₂ ∈ (insert v (G.neighborFinset v))ᶜ) (hz12 : z₁ ≠ z₂)
    (hz1_eq : G.neighborFinset z₁ ∩ G.neighborFinset v = S₄)
    (hz2_eq : G.neighborFinset z₂ ∩ G.neighborFinset v = S₅) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  have hS5_indeg3 : ∀ a ∈ S₅, 3 ≤ (G.neighborFinset a ∩ N).card := fun a ha ↦ by
    have h := (neighbor_outer_le_one_ew hfree hdv (hS5N ha) (by rw [hS5_deg a ha]; omega)).1
    rw [hS5_deg a ha] at h
    exact h
  have hS4_indeg2 : ∀ y ∈ S₄, 2 ≤ (G.neighborFinset y ∩ N).card := fun y hy ↦ by
    have h := (neighbor_outer_le_one_ew hfree hdv (hS4N hy) (by rw [hS4_deg y hy])).1
    rw [hS4_deg y hy] at h
    exact h
  have hall_hit : ∀ y ∈ S₄, ∃ a ∈ S₅, G.Adj a y := fun y₁ hy1 ↦ by
    by_contra hnone; push Not at hnone
    have hS4_er2 : (S₄.erase y₁).card = 2 := by rw [Finset.card_erase_of_mem hy1, hS4_card]
    obtain ⟨y₂, y₃, hy23, hS4_er_eq⟩ := Finset.card_eq_two.mp hS4_er2
    have hy2_er : y₂ ∈ S₄.erase y₁ := hS4_er_eq ▸ Finset.mem_insert_self y₂ {y₃}
    have hy3_er : y₃ ∈ S₄.erase y₁ :=
      hS4_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
    have hy2S4 : y₂ ∈ S₄ := Finset.erase_subset _ _ hy2_er
    have hy3S4 : y₃ ∈ S₄ := Finset.erase_subset _ _ hy3_er
    have hy2N : y₂ ∈ N := hS4N hy2S4
    have hy3N : y₃ ∈ N := hS4N hy3S4
    have hy1_sub : G.neighborFinset y₁ ∩ N ⊆ {y₂, y₃} := fun w hw ↦ by
      rcases Finset.mem_inter.mp hw with ⟨hy1w, hwN⟩
      have hw1 : w ≠ y₁ := fun h ↦ G.notMem_neighborFinset_self y₁ (h ▸ hy1w)
      have hwS4 : w ∈ S₄ := by
        change w ∈ G.neighborFinset v at hwN
        rw [← hunion_54, Finset.mem_union] at hwN
        rcases hwN with hwS5 | hwS4
        · exact (hnone w hwS5 ((G.mem_neighborFinset y₁ w).mp hy1w).symm).elim
        · exact hwS4
      exact hS4_er_eq ▸ Finset.mem_erase.mpr ⟨hw1, hwS4⟩
    have hy1_eq : G.neighborFinset y₁ ∩ N = {y₂, y₃} :=
      Finset.eq_of_subset_of_card_le hy1_sub
        (by rw [Finset.card_pair hy23]; exact hS4_indeg2 y₁ hy1)
    have hy1_adj2 : G.Adj y₁ y₂ := (G.mem_neighborFinset y₁ y₂).mp
      (Finset.mem_inter.mp (hy1_eq.symm ▸ Finset.mem_insert_self y₂ {y₃})).1
    have hy1_adj3 : G.Adj y₁ y₃ := (G.mem_neighborFinset y₁ y₃).mp
      (Finset.mem_inter.mp
        (hy1_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))).1
    have ha_hit : ∀ a ∈ S₅, G.Adj a y₂ ∧ G.Adj a y₃ := fun a ha ↦ by
      have ha_sub' : G.neighborFinset a ∩ N ⊆ (S₅.erase a) ∪ {y₂, y₃} := fun w hw ↦ by
        rcases Finset.mem_inter.mp hw with ⟨haw, hwN⟩
        have hwa : w ≠ a := fun h ↦ G.notMem_neighborFinset_self a (h ▸ haw)
        change w ∈ G.neighborFinset v at hwN
        rw [← hunion_54, Finset.mem_union] at hwN
        rcases hwN with hwS5 | hwS4
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwa, hwS5⟩)
        · have hwy1 : w ≠ y₁ := fun h ↦ by
            rw [h] at haw
            exact hnone a ha ((G.mem_neighborFinset a y₁).mp haw)
          exact Finset.mem_union_right _ (hS4_er_eq ▸ Finset.mem_erase.mpr ⟨hwy1, hwS4⟩)
      have hdisj_a : Disjoint (S₅.erase a) {y₂, y₃} := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        have hwS5 := Finset.erase_subset _ _ hw1
        have hwS4 : w ∈ S₄ := Finset.erase_subset _ _ (hS4_er_eq ▸ hw2)
        exact Finset.disjoint_left.mp hdisj_54 hwS5 hwS4
      have hcard_rhs : ((S₅.erase a) ∪ {y₂, y₃}).card = 3 := by
        rw [Finset.card_union_of_disjoint hdisj_a, Finset.card_erase_of_mem ha, hS5_card,
          Finset.card_pair hy23]
      have ha_eq : G.neighborFinset a ∩ N = (S₅.erase a) ∪ {y₂, y₃} :=
        Finset.eq_of_subset_of_card_le ha_sub' (by rw [hcard_rhs]; exact hS5_indeg3 a ha)
      exact ⟨(G.mem_neighborFinset a y₂).mp (Finset.mem_inter.mp
          (ha_eq.symm ▸ Finset.mem_union_right _ (Finset.mem_insert_self y₂ {y₃}))).1,
        (G.mem_neighborFinset a y₃).mp (Finset.mem_inter.mp
          (ha_eq.symm ▸ Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)))).1⟩
    have hsub3 : insert y₁ S₅ ⊆ G.neighborFinset y₂ ∩ G.neighborFinset y₃ ∩ N := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with hwy1 | hwS5
      · rw [hwy1]
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset y₂ _).mpr hy1_adj2.symm,
           (G.mem_neighborFinset y₃ _).mpr hy1_adj3.symm⟩, hS4N hy1⟩
      · have hw23 := ha_hit w hwS5
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset y₂ _).mpr hw23.1.symm,
           (G.mem_neighborFinset y₃ _).mpr hw23.2.symm⟩, hS5N hwS5⟩
    have hy1_not_S5 : y₁ ∉ S₅ := fun h ↦ Finset.disjoint_left.mp hdisj_54 h hy1
    have hle := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hy1_not_S5, hS5_card] at hle
    dsimp only [N] at hle
    have hle2 := card_inter_neighborFinset_le_two_of_isTopologicallyPlanar hpl hy2N hy3N hy23
    omega
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, hS4_eq⟩ := Finset.card_eq_three.mp hS4_card
  have hy1S4 : y₁ ∈ S₄ := hS4_eq ▸ Finset.mem_insert_self y₁ {y₂, y₃}
  have hy2S4 : y₂ ∈ S₄ := hS4_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ {y₃})
  have hy3S4 : y₃ ∈ S₄ := hS4_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃))
  have hnot_in_H : ∀ x ∈ H, x ≠ z₁ ∧ x ≠ z₂ := fun x hx ↦
    ⟨fun h ↦ Finset.mem_compl.mp hz1H (h ▸ hx), fun h ↦ Finset.mem_compl.mp hz2H (h ▸ hx)⟩
  have hv_ne : ∀ y ∈ S₄, v ≠ y := fun y hy h ↦
    G.notMem_neighborFinset_self v (h ▸ hS4N hy)
  exact k33_minor_two_branch_S4_S5 hpl
    (hnot_in_H v (Finset.mem_insert_self v N)).1
    (hnot_in_H v (Finset.mem_insert_self v N)).2 hz12
    (fun h ↦ G.notMem_neighborFinset_self v (hS5N h))
    (fun h ↦ (hnot_in_H _ (Finset.mem_insert_of_mem (hS5N h))).1 rfl)
    (fun h ↦ (hnot_in_H _ (Finset.mem_insert_of_mem (hS5N h))).2 rfl)
    hy12 hy13 hy23 (hv_ne y₁ hy1S4) (hv_ne y₂ hy2S4) (hv_ne y₃ hy3S4)
    (hnot_in_H y₁ (Finset.mem_insert_of_mem (hS4N hy1S4))).1.symm
    (hnot_in_H y₂ (Finset.mem_insert_of_mem (hS4N hy2S4))).1.symm
    (hnot_in_H y₃ (Finset.mem_insert_of_mem (hS4N hy3S4))).1.symm
    (hnot_in_H y₁ (Finset.mem_insert_of_mem (hS4N hy1S4))).2.symm
    (hnot_in_H y₂ (Finset.mem_insert_of_mem (hS4N hy2S4))).2.symm
    (hnot_in_H y₃ (Finset.mem_insert_of_mem (hS4N hy3S4))).2.symm
    (fun h ↦ Finset.disjoint_left.mp hdisj_54 h hy1S4)
    (fun h ↦ Finset.disjoint_left.mp hdisj_54 h hy2S4)
    (fun h ↦ Finset.disjoint_left.mp hdisj_54 h hy3S4)
    ⟨(G.mem_neighborFinset v y₁).mp (hS4N hy1S4),
     (G.mem_neighborFinset v y₂).mp (hS4N hy2S4),
     (G.mem_neighborFinset v y₃).mp (hS4N hy3S4)⟩
    ⟨(G.mem_neighborFinset z₁ y₁).mp (Finset.mem_inter.mp (hz1_eq.symm ▸ hy1S4)).1,
     (G.mem_neighborFinset z₁ y₂).mp (Finset.mem_inter.mp (hz1_eq.symm ▸ hy2S4)).1,
     (G.mem_neighborFinset z₁ y₃).mp (Finset.mem_inter.mp (hz1_eq.symm ▸ hy3S4)).1⟩
    (fun a ha ↦ (G.mem_neighborFinset z₂ a).mp (Finset.mem_inter.mp (hz2_eq.symm ▸ ha)).1)
    ⟨hall_hit y₁ hy1S4, hall_hit y₂ hy2S4, hall_hit y₃ hy3S4⟩

end SharedCaseHelpers

section N11L0

private lemma n11_l0_he8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v : V} (hdv : G.degree v = 5)
    (hN5 : (G.neighborFinset v).card = 5) (hv_not_N : v ∉ G.neighborFinset v)
    (hN4 : ∀ w ∈ G.neighborFinset v, 4 ≤ G.degree w)
    {S₅ : Finset V} (hS5_eq : S₅ = (G.neighborFinset v).filter fun w ↦ G.degree w = 5)
    (hO_eq_R : ∑ w ∈ G.neighborFinset v, outerEdgeCount G (insert v (G.neighborFinset v)) w =
      ∑ z ∈ (insert v (G.neighborFinset v))ᶜ, (G.neighborFinset z ∩ G.neighborFinset v).card)
    (hdisj_ge3 : ∀ z ∈ (insert v (G.neighborFinset v))ᶜ,
      3 ≤ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card →
        (G.neighborFinset z ∩ G.neighborFinset v).card = 0)
    (hR5 : ((insert v (G.neighborFinset v))ᶜ : Finset V).card = 5)
    (he8 : (G.induce (((insert v (G.neighborFinset v))ᶜ : Finset V) : Set V)).edgeFinset.card = 8)
    {eN O s5 : ℕ}
    (hO_def : O = ∑ w ∈ G.neighborFinset v, outerEdgeCount G (insert v (G.neighborFinset v)) w)
    (hs5_def : s5 = S₅.card) (heN_le7 : eN ≤ 7) (h23_arith : 23 ≤ 8 + (5 + eN) + O)
    (hdeg_arith : 2 * eN + O = 15 + s5) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  let S₄ := N \ S₅
  have hS5_sub : S₅ ⊆ N := by rw [hS5_eq]; exact Finset.filter_subset _ _
  have hS5_deg : ∀ a ∈ S₅, G.degree a = 5 := fun a ha ↦ by
    rw [hS5_eq] at ha; exact (Finset.mem_filter.mp ha).2
  obtain ⟨hT1, hT_deg2⟩ := five_set_e8_T_le_one G hR5 he8
  let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  have hO_T : O = ∑ z ∈ T, (G.neighborFinset z ∩ N).card := by
    rw [hO_def, hO_eq_R, ← Finset.sum_sdiff hT_sub (f := fun z ↦ (G.neighborFinset z ∩ N).card)]
    have hzero : ∑ z ∈ R \ T, (G.neighborFinset z ∩ N).card = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z (Finset.sdiff_subset hz) (by
        have hnot := (Finset.mem_sdiff.mp hz).2
        simp only [T, Finset.mem_filter, Finset.sdiff_subset hz, true_and, not_le] at hnot
        exact hnot)
    omega
  have hT_pos : T.card = 1 := by
    by_contra hne
    have h0 : T.card = 0 := by change T.card ≤ 1 at hT1; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hO_T
    omega
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hT_pos
  have hz₀T : z₀ ∈ T := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₀R : z₀ ∈ R := hT_sub hz₀T
  have hz₀_in2 : (G.neighborFinset z₀ ∩ R).card = 2 := hT_deg2 z₀ hz₀T
  have hO_z0 : O = (G.neighborFinset z₀ ∩ N).card := by rw [hO_T, hz₀_eq, Finset.sum_singleton]
  have hdeg_z0 : G.degree z₀ = 2 + O := by
    have hs := complement_deg_split_ew G (A := N) Subset.rfl (Finset.mem_compl.mp hz₀R)
    change G.degree z₀ = (G.neighborFinset z₀ ∩ R).card + (G.neighborFinset z₀ ∩ N).card +
      (G.neighborFinset z₀ ∩ (N \ N)).card at hs
    simp only [Finset.sdiff_self, Finset.inter_empty, Finset.card_empty, add_zero] at hs
    omega
  have hz0_le5 := hmax5 z₀
  have hs5_2 : s5 = 2 ∧ O = 3 := by omega
  have hS4_3 : S₄.card = 3 := by rw [Finset.card_sdiff_of_subset hS5_sub, hN5, ← hs5_def, hs5_2.1]
  have hz0N_3 : (G.neighborFinset z₀ ∩ G.neighborFinset v).card = 3 := by
    dsimp only [N] at hO_z0; omega
  have hsub_S4 : G.neighborFinset z₀ ∩ N ⊆ S₄ := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun h5 ↦ by
      have h4 := complement_indeg_two_card_ge2_subset hfree hdv Subset.rfl hN4 hz₀R hz₀_in2
        (by omega) w hw
      have := hS5_deg w h5; omega⟩
  have heq_S4 : G.neighborFinset z₀ ∩ N = S₄ :=
    Finset.eq_of_subset_of_card_le hsub_S4 (by rw [hS4_3]; dsimp only [N]; omega)
  obtain ⟨a, haS5⟩ := Finset.card_pos.mp (by rw [← hs5_def, hs5_2.1]; omega : 0 < S₅.card)
  have haN : a ∈ N := hS5_sub haS5
  have hda : G.degree a = 5 := hS5_deg a haS5
  have ha_out0 : outerEdgeCount G H a = 0 := by
    by_contra hne0
    have hpos : 0 < (G.neighborFinset a ∩ R).card := by
      rw [outerEdgeCount_def, Finset.sdiff_eq_inter_compl] at hne0
      exact Nat.pos_of_ne_zero hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_inter.mp hz with ⟨haz, hzR⟩
    have hza_mem : a ∈ G.neighborFinset z ∩ N := Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset z a).mpr ((G.mem_neighborFinset a z).mp haz).symm, haN⟩
    by_cases hzz0 : z = z₀
    · rw [hzz0, heq_S4] at hza_mem
      exact (Finset.mem_sdiff.mp hza_mem).2 haS5
    · have hz_not_T : z ∉ T := fun h ↦ hzz0 (Finset.mem_singleton.mp (hz₀_eq ▸ h))
      have h3 : 3 ≤ (G.neighborFinset z ∩ R).card := by
        simp only [T, Finset.mem_filter, hzR, true_and, not_le] at hz_not_T
        exact hz_not_T
      have h0 := hdisj_ge3 z hzR h3
      have hpos' := Finset.card_pos.mpr ⟨a, hza_mem⟩
      dsimp only [N] at hpos'
      omega
  have ha_in4 : (G.neighborFinset a ∩ N).card = 4 := by
    have ha_out_empty : G.neighborFinset a \ H = ∅ := by
      rw [← Finset.card_eq_zero, ← outerEdgeCount_def]; exact ha_out0
    have hsub_a : G.neighborFinset a ⊆ insert v (G.neighborFinset a ∩ N) := fun x hx ↦ by
      by_cases hxH : x ∈ H
      · rcases Finset.mem_insert.mp hxH with hxv | hxN
        · rw [hxv]; exact Finset.mem_insert_self v _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxN⟩)
      · have hx_mt : x ∈ G.neighborFinset a \ H := Finset.mem_sdiff.mpr ⟨hx, hxH⟩
        rw [ha_out_empty] at hx_mt
        exact (Finset.notMem_empty x hx_mt).elim
    have hv_not_an : v ∉ G.neighborFinset a ∩ N := fun h ↦ hv_not_N (Finset.mem_inter.mp h).2
    have hle := Finset.card_le_card hsub_a
    rw [G.card_neighborFinset_eq_degree, hda, Finset.card_insert_of_notMem hv_not_an] at hle
    have hle' := Finset.card_le_card (fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hax, hxN⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self a (h ▸ hax), hxN⟩
      : G.neighborFinset a ∩ N ⊆ N.erase a)
    rw [Finset.card_erase_of_mem haN, hN5] at hle'
    omega
  have ha_eq_er : G.neighborFinset a ∩ N = N.erase a :=
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hax, hxN⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self a (h ▸ hax), hxN⟩)
      (by rw [Finset.card_erase_of_mem haN, hN5, ha_in4])
  have hvz0 : v ≠ z₀ := fun h ↦ (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_self v N)
  have hva_ne : v ≠ a := ((G.mem_neighborFinset v a).mp haN).ne
  have hz0a_ne : z₀ ≠ a := fun h ↦ (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_of_mem haN)
  exact k33_three_common_absurd hpl hvz0 hva_ne hz0a_ne (by omega : 3 ≤ S₄.card)
    fun y hy ↦ by
      have hyN : y ∈ N := Finset.sdiff_subset hy
      have hya : y ≠ a := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ haS5)
      exact ⟨(G.mem_neighborFinset v y).mp hyN,
        (G.mem_neighborFinset z₀ y).mp (Finset.mem_inter.mp (heq_S4.symm ▸ hy)).1,
        (G.mem_neighborFinset a y).mp
          (Finset.mem_inter.mp (ha_eq_er.symm ▸ Finset.mem_erase.mpr ⟨hya, hyN⟩)).1⟩

private lemma n11_l0_he7_T1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hmax5 : ∀ x : V, G.degree x ≤ 5) {v : V} (hN5 : (G.neighborFinset v).card = 5)
    (hv_not_N : v ∉ G.neighborFinset v) (hN4 : ∀ w ∈ G.neighborFinset v, 4 ≤ G.degree w)
    (hR5 : ((insert v (G.neighborFinset v))ᶜ : Finset V).card = 5)
    (he7 : (G.induce (((insert v (G.neighborFinset v))ᶜ : Finset V) : Set V)).edgeFinset.card = 7)
    {O : ℕ} (hO_def : O = ∑ w ∈ G.neighborFinset v,
      outerEdgeCount G (insert v (G.neighborFinset v)) w)
    (hO_ge4 : 4 ≤ O)
    {T : Finset V} (hTeq : T = ((insert v (G.neighborFinset v))ᶜ : Finset V).filter
      fun z ↦ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card ≤ 2)
    (hO_T : O = ∑ z ∈ T, (G.neighborFinset z ∩ G.neighborFinset v).card)
    (hT1 : T.card = 1) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  have hT_sub : T ⊆ R := by rw [hTeq]; exact Finset.filter_subset _ _
  have hT_deg1 := (five_set_e7_structure G hR5 he7).2.1
  obtain ⟨z₀, hz₀_eq⟩ := Finset.card_eq_one.mp hT1
  have hz₀T : z₀ ∈ T := hz₀_eq ▸ Finset.mem_singleton_self z₀
  have hz₀R : z₀ ∈ R := hT_sub hz₀T
  have hz₀_R1 : 1 ≤ (G.neighborFinset z₀ ∩ R).card := hT_deg1 (hTeq ▸ hT1) z₀ (hTeq ▸ hz₀T)
  have hO_z0 : O = (G.neighborFinset z₀ ∩ N).card := by rw [hO_T, hz₀_eq, Finset.sum_singleton]
  have hdeg_z0 := complement_deg_split_ew G (A := N) Subset.rfl (Finset.mem_compl.mp hz₀R)
  change G.degree z₀ = (G.neighborFinset z₀ ∩ R).card + (G.neighborFinset z₀ ∩ N).card +
    (G.neighborFinset z₀ ∩ (N \ N)).card at hdeg_z0
  simp only [Finset.sdiff_self, Finset.inter_empty, Finset.card_empty, add_zero] at hdeg_z0
  have hz0_le5 := hmax5 z₀
  have hO4 : O = 4 := by omega
  let N₀ := G.neighborFinset z₀ ∩ N
  have hN0_sub : N₀ ⊆ N := Finset.inter_subset_right
  have hN0_4 : N₀.card = 4 := by change O = N₀.card at hO_z0; omega
  have hdiff1 : (N \ N₀).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_sub, hN5, hN0_4]
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hw₀_mem : w₀ ∈ N \ N₀ := hw₀_eq ▸ Finset.mem_singleton_self w₀
  have hw₀N : w₀ ∈ N := (Finset.mem_sdiff.mp hw₀_mem).1
  have hw₀_out0 : outerEdgeCount G H w₀ = 0 := by
    have hout_ge1 : ∀ w ∈ N₀, 1 ≤ outerEdgeCount G H w := fun w hw ↦ by
      have hwz0 : G.Adj w z₀ :=
        ((G.mem_neighborFinset z₀ w).mp (Finset.mem_inter.mp hw).1).symm
      have hmem : z₀ ∈ G.neighborFinset w \ H :=
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w z₀).mpr hwz0, Finset.mem_compl.mp hz₀R⟩
      rw [outerEdgeCount_def]
      exact Finset.card_pos.mpr ⟨z₀, hmem⟩
    have hsum_N0 : 4 ≤ ∑ w ∈ N₀, outerEdgeCount G H w := by
      calc 4 = ∑ _w ∈ N₀, 1 := by simp [hN0_4]
        _ ≤ _ := Finset.sum_le_sum hout_ge1
    have hsplit_O : O = outerEdgeCount G H w₀ + ∑ w ∈ N₀, outerEdgeCount G H w := by
      have hN0_er : N.erase w₀ = N₀ := by
        ext x; simp only [Finset.mem_erase, N₀]
        constructor
        · rintro ⟨hxw, hxN⟩
          by_contra hnot
          have : x ∈ N \ N₀ := Finset.mem_sdiff.mpr ⟨hxN, hnot⟩
          rw [hw₀_eq, Finset.mem_singleton] at this
          exact hxw this
        · intro hxN0
          exact ⟨fun h ↦ (Finset.mem_sdiff.mp hw₀_mem).2 (h ▸ hxN0), hN0_sub hxN0⟩
      rw [← hN0_er, hO_def]
      exact (Finset.add_sum_erase N (outerEdgeCount G H) hw₀N).symm
    omega
  have hw₀_in3 : 3 ≤ (G.neighborFinset w₀ ∩ N).card := by
    have hsub : G.neighborFinset w₀ ⊆ insert v (G.neighborFinset w₀ ∩ N) := fun x hx ↦ by
      by_cases hxH : x ∈ H
      · rcases Finset.mem_insert.mp hxH with hxv | hxN
        · rw [hxv]; exact Finset.mem_insert_self v _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxN⟩)
      · have hmem : x ∈ G.neighborFinset w₀ \ H := Finset.mem_sdiff.mpr ⟨hx, hxH⟩
        have h0 : G.neighborFinset w₀ \ H = ∅ := by
          rw [← Finset.card_eq_zero, ← outerEdgeCount_def]; exact hw₀_out0
        rw [h0] at hmem
        exact (Finset.notMem_empty x hmem).elim
    have hv_not_w : v ∉ G.neighborFinset w₀ ∩ N := fun h ↦ hv_not_N (Finset.mem_inter.mp h).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not_w, G.card_neighborFinset_eq_degree] at hle
    have := hN4 w₀ hw₀N
    omega
  have hw₀_N0 : G.neighborFinset w₀ ∩ N ⊆ N₀ := fun x hx ↦ by
    rcases Finset.mem_inter.mp hx with ⟨hwx, hxN⟩
    have hxw : x ≠ w₀ := fun h ↦ G.notMem_neighborFinset_self w₀ (h ▸ hwx)
    by_contra hxN0
    have : x ∈ N \ N₀ := Finset.mem_sdiff.mpr ⟨hxN, hxN0⟩
    rw [hw₀_eq, Finset.mem_singleton] at this
    exact hxw this
  have hvz0 : v ≠ z₀ := fun h ↦ (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_self v N)
  have hvw0 : v ≠ w₀ := ((G.mem_neighborFinset v w₀).mp hw₀N).ne
  have hz0w0 : z₀ ≠ w₀ := fun h ↦ (Finset.mem_compl.mp hz₀R) (h ▸ Finset.mem_insert_of_mem hw₀N)
  exact k33_three_common_absurd hpl hvz0 hvw0 hz0w0 hw₀_in3 fun x hx ↦ by
    have hxN0 := hw₀_N0 hx
    exact ⟨(G.mem_neighborFinset v x).mp (hN0_sub hxN0),
      (G.mem_neighborFinset z₀ x).mp (Finset.mem_inter.mp hxN0).1,
      (G.mem_neighborFinset w₀ x).mp (Finset.mem_inter.mp hx).1⟩

private lemma n11_l0_he7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v : V} (hdv : G.degree v = 5)
    (hN5 : (G.neighborFinset v).card = 5) (hv_not_N : v ∉ G.neighborFinset v)
    (hN4 : ∀ w ∈ G.neighborFinset v, 4 ≤ G.degree w)
    (hout1 : ∀ w ∈ G.neighborFinset v, outerEdgeCount G (insert v (G.neighborFinset v)) w ≤ 1)
    {S₅ : Finset V} (hS5_eq : S₅ = (G.neighborFinset v).filter fun w ↦ G.degree w = 5)
    (hO_eq_R : ∑ w ∈ G.neighborFinset v, outerEdgeCount G (insert v (G.neighborFinset v)) w =
      ∑ z ∈ (insert v (G.neighborFinset v))ᶜ, (G.neighborFinset z ∩ G.neighborFinset v).card)
    (hdisj_ge3 : ∀ z ∈ (insert v (G.neighborFinset v))ᶜ,
      3 ≤ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card →
        (G.neighborFinset z ∩ G.neighborFinset v).card = 0)
    (hR5 : ((insert v (G.neighborFinset v))ᶜ : Finset V).card = 5)
    (he7 : (G.induce (((insert v (G.neighborFinset v))ᶜ : Finset V) : Set V)).edgeFinset.card = 7)
    {eN O s5 : ℕ}
    (hO_def : O = ∑ w ∈ G.neighborFinset v, outerEdgeCount G (insert v (G.neighborFinset v)) w)
    (hs5_def : s5 = S₅.card) (heN_le7 : eN ≤ 7) (hO_le5 : O ≤ 5) (hs5_le3 : s5 ≤ 3)
    (h23_arith : 23 ≤ 7 + (5 + eN) + O) (hdeg_arith : 2 * eN + O = 15 + s5) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  let S₄ := N \ S₅
  have hS5_sub : S₅ ⊆ N := by rw [hS5_eq]; exact Finset.filter_subset _ _
  have hS5_deg : ∀ a ∈ S₅, G.degree a = 5 := fun a ha ↦ by
    rw [hS5_eq] at ha; exact (Finset.mem_filter.mp ha).2
  have hO_ge4 : 4 ≤ O := by omega
  obtain ⟨hT3, _, hT2_deg2, _⟩ := five_set_e7_structure G hR5 he7
  let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  have hO_T : O = ∑ z ∈ T, (G.neighborFinset z ∩ N).card := by
    rw [hO_def, hO_eq_R, ← Finset.sum_sdiff hT_sub (f := fun z ↦ (G.neighborFinset z ∩ N).card)]
    have hzero : ∑ z ∈ R \ T, (G.neighborFinset z ∩ N).card = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z (Finset.sdiff_subset hz) (by
        have hnot := (Finset.mem_sdiff.mp hz).2
        simp only [T, Finset.mem_filter, Finset.sdiff_subset hz, true_and, not_le] at hnot
        exact hnot)
    omega
  have hT_ne0 : T.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hO_T; omega
  change T.card ≤ 3 at hT3
  by_cases hT1 : T.card = 1
  · exact n11_l0_he7_T1 hpl hmax5 hN5 hv_not_N hN4 hR5 he7 hO_def hO_ge4 rfl hO_T hT1
  · have hT_ge2 : 2 ≤ T.card := by omega
    by_cases hT3_pos : T.card = 3 ∧ ∀ z ∈ T, 1 ≤ (G.neighborFinset z ∩ N).card
    · exact e7_T3_all_pos_absurd hpl Subset.rfl hout1 rfl hR5 he7 rfl hT3_pos.1 hT3_pos.2
    · obtain ⟨z₁, hz1T, z₂, hz2T, hz12, hsum12⟩ :
          ∃ z₁ ∈ T, ∃ z₂ ∈ T, z₁ ≠ z₂ ∧
            (G.neighborFinset z₁ ∩ N).card + (G.neighborFinset z₂ ∩ N).card = O := by
        rcases (by omega : T.card = 2 ∨ T.card = 3) with h2 | h3
        · obtain ⟨z₁, z₂, h12, hTeq⟩ := Finset.card_eq_two.mp h2
          refine ⟨z₁, hTeq ▸ Finset.mem_insert_self z₁ {z₂},
            z₂, hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂), h12, ?_⟩
          rw [hO_T, hTeq, Finset.sum_pair h12]
        · simp only [h3, true_and, not_forall, not_le] at hT3_pos
          obtain ⟨z₃, hz3T, hlt1⟩ := hT3_pos
          have hz3_0 : (G.neighborFinset z₃ ∩ N).card = 0 := by omega
          have hTer2 : (T.erase z₃).card = 2 := by rw [Finset.card_erase_of_mem hz3T, h3]
          obtain ⟨z₁, z₂, h12, hTer_eq⟩ := Finset.card_eq_two.mp hTer2
          have hz1_er : z₁ ∈ T.erase z₃ := hTer_eq ▸ Finset.mem_insert_self z₁ {z₂}
          have hz2_er : z₂ ∈ T.erase z₃ :=
            hTer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
          refine ⟨z₁, Finset.erase_subset _ _ hz1_er, z₂, Finset.erase_subset _ _ hz2_er, h12, ?_⟩
          rw [hO_T, ← Finset.add_sum_erase T (fun z ↦ (G.neighborFinset z ∩ N).card) hz3T,
            hz3_0, zero_add, hTer_eq, Finset.sum_pair h12]
      have hz1R : z₁ ∈ R := hT_sub hz1T
      have hz2R : z₂ ∈ R := hT_sub hz2T
      have hz1_R2 : (G.neighborFinset z₁ ∩ R).card = 2 := hT2_deg2 hT_ge2 z₁ hz1T
      have hz2_R2 : (G.neighborFinset z₂ ∩ R).card = 2 := hT2_deg2 hT_ge2 z₂ hz2T
      have hS4_card : S₄.card = 5 - s5 := by rw [Finset.card_sdiff_of_subset hS5_sub, hN5, hs5_def]
      have hS4_filter : (N.filter fun w ↦ G.degree w = 4) = S₄ := by
        ext w
        simp only [S₄, hS5_eq, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hwN, hw4⟩; exact ⟨hwN, fun ⟨_, hw5⟩ ↦ by omega⟩
        · rintro ⟨hwN, hnot⟩
          have h4 := hN4 w hwN
          have h5 := hmax5 w
          exact ⟨hwN, by by_contra hne4; exact hnot ⟨hwN, by omega⟩⟩
      dsimp only [N] at hsum12 hS4_filter
      rcases (by omega : (s5 = 3 ∧ O = 4) ∨ (s5 = 2 ∧ O = 5)) with
          ⟨hs5_3, hO4⟩ | ⟨hs5_2, hO5⟩
      · exact two_T_e7_four_disjoint_absurd hfree hmax5 hdv Subset.rfl hN4 hout1
          (by rw [hS4_filter, hS4_card, hs5_3]) hz1R hz2R hz12 hz1_R2 hz2_R2 (by omega)
      · have hd1_le3 : (G.neighborFinset z₁ ∩ G.neighborFinset v).card ≤ 3 := by
          have hd := complement_deg_split_ew G (A := N) Subset.rfl (Finset.mem_compl.mp hz1R)
          change G.degree z₁ =
            (G.neighborFinset z₁ ∩ R).card + (G.neighborFinset z₁ ∩ G.neighborFinset v).card +
              (G.neighborFinset z₁ ∩ (N \ N)).card at hd
          simp only [Finset.sdiff_self, Finset.inter_empty, Finset.card_empty, add_zero] at hd
          have := hmax5 z₁
          omega
        have hd2_le3 : (G.neighborFinset z₂ ∩ G.neighborFinset v).card ≤ 3 := by
          have hd := complement_deg_split_ew G (A := N) Subset.rfl (Finset.mem_compl.mp hz2R)
          change G.degree z₂ =
            (G.neighborFinset z₂ ∩ R).card + (G.neighborFinset z₂ ∩ G.neighborFinset v).card +
              (G.neighborFinset z₂ ∩ (N \ N)).card at hd
          simp only [Finset.sdiff_self, Finset.inter_empty, Finset.card_empty, add_zero] at hd
          have := hmax5 z₂
          omega
        have hS4_3 : S₄.card = 3 := by omega
        have hs5_eq2 : S₅.card = 2 := by rw [← hs5_def, hs5_2]
        have hS4_deg : ∀ y ∈ S₄, G.degree y = 4 := fun y hy ↦ by
          rw [← hS4_filter] at hy
          exact (Finset.mem_filter.mp hy).2
        rcases (by omega :
            ((G.neighborFinset z₁ ∩ G.neighborFinset v).card = 3 ∧
              (G.neighborFinset z₂ ∩ G.neighborFinset v).card = 2) ∨
            ((G.neighborFinset z₂ ∩ G.neighborFinset v).card = 3 ∧
              (G.neighborFinset z₁ ∩ G.neighborFinset v).card = 2)) with
            ⟨h3, h2⟩ | ⟨h3, h2⟩
        · have hz1_sub : G.neighborFinset z₁ ∩ N ⊆ S₄ := fun w hw ↦
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun h5 ↦ by
              have h4 := complement_indeg_two_card_ge2_subset hfree hdv Subset.rfl hN4
                hz1R hz1_R2 (by omega) w hw
              have := hS5_deg w h5; omega⟩
          have hz1_eq : G.neighborFinset z₁ ∩ G.neighborFinset v = S₄ :=
            Finset.eq_of_subset_of_card_le hz1_sub (by omega)
          have hdj := disjoint_complement_inter_of_outer_le_one hout1 hz1R hz2R hz12
          have hz2_sub : G.neighborFinset z₂ ∩ N ⊆ S₅ := fun w hw ↦ by
            by_contra hnot
            have hwS4 : w ∈ S₄ := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, hnot⟩
            exact Finset.disjoint_left.mp hdj (hz1_eq.symm ▸ hwS4) hw
          have hz2_eq : G.neighborFinset z₂ ∩ G.neighborFinset v = S₅ :=
            Finset.eq_of_subset_of_card_le hz2_sub (by omega)
          exact k33_s4_s5_absurd hpl hfree hdv hS5_sub Finset.sdiff_subset
            disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hS5_sub) hs5_eq2 hS4_3
            hS5_deg hS4_deg hz1R hz2R hz12 hz1_eq hz2_eq
        · have hz2_sub : G.neighborFinset z₂ ∩ N ⊆ S₄ := fun w hw ↦
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun h5 ↦ by
              have h4 := complement_indeg_two_card_ge2_subset hfree hdv Subset.rfl hN4
                hz2R hz2_R2 (by omega) w hw
              have := hS5_deg w h5; omega⟩
          have hz2_eq : G.neighborFinset z₂ ∩ G.neighborFinset v = S₄ :=
            Finset.eq_of_subset_of_card_le hz2_sub (by omega)
          have hdj := disjoint_complement_inter_of_outer_le_one hout1 hz2R hz1R hz12.symm
          have hz1_sub : G.neighborFinset z₁ ∩ N ⊆ S₅ := fun w hw ↦ by
            by_contra hnot
            have hwS4 : w ∈ S₄ := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, hnot⟩
            exact Finset.disjoint_left.mp hdj (hz2_eq.symm ▸ hwS4) hw
          have hz1_eq : G.neighborFinset z₁ ∩ G.neighborFinset v = S₅ :=
            Finset.eq_of_subset_of_card_le hz1_sub (by omega)
          exact k33_s4_s5_absurd hpl hfree hdv hS5_sub Finset.sdiff_subset
            disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hS5_sub) hs5_eq2 hS4_3
            hS5_deg hS4_deg hz2R hz1R hz12.symm hz2_eq hz1_eq

/-- An `11`-vertex, `(doubleStar 3 3)`-free topologically planar graph with at least `23` edges
and maximum degree `≤ 5` cannot have a degree-`5` vertex `v` whose neighbors all have degree
`≥ 4`. -/
theorem n11_l0_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (h23 : 23 ≤ G.edgeFinset.card)
    (hmax5 : ∀ x : V, G.degree x ≤ 5)
    {v : V} (hdv : G.degree v = 5)
    (hl0 : (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card = 0) :
    False := by
  let N := G.neighborFinset v
  let H := insert v N
  let R := (Hᶜ : Finset V)
  have hN5 : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hv_not_N : v ∉ N := G.notMem_neighborFinset_self v
  have hH6 : H.card = 6 := by rw [Finset.card_insert_of_notMem hv_not_N, hN5]
  have hR5 : R.card = 5 := by rw [Finset.card_compl, hcard, hH6]
  have hN4 : ∀ w ∈ N, 4 ≤ G.degree w := fun w hw ↦ by
    by_contra h3
    have hwL : w ∈ N ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3) :=
      Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hpos := Finset.card_pos.mpr ⟨w, hwL⟩
    change (N ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card = 0 at hl0
    omega
  have hout1 : ∀ w ∈ N, outerEdgeCount G H w ≤ 1 := fun w hw ↦
    (neighbor_outer_le_one_ew hfree hdv hw (hN4 w hw)).2.2
  let S₅ := N.filter fun w ↦ G.degree w = 5
  let S₄ := N \ S₅
  have hS5_sub : S₅ ⊆ N := Finset.filter_subset _ _
  have hs5_le3 : S₅.card ≤ 3 := by
    by_contra h4
    have hge4 : 4 ≤ S₅.card := by omega
    have hle5 : S₅.card ≤ 5 := hN5 ▸ Finset.card_le_card hS5_sub
    rcases (by omega : S₅.card = 5 ∨ S₅.card = 4) with h5 | h4'
    · have hEq : S₅ = N := Finset.eq_of_subset_of_card_le hS5_sub (by omega)
      exact deg_five_neighbors_deg_five_absurd hpl hfree hdv fun w hw ↦ by
        have hw' : w ∈ N := hw
        rw [← hEq] at hw'
        exact (Finset.mem_filter.mp hw').2
    · have hdiff1 : (N \ S₅).card = 1 := by rw [Finset.card_sdiff_of_subset hS5_sub, hN5, h4']
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hy_mem : y ∈ N \ S₅ := hy_eq ▸ Finset.mem_singleton_self y
      have hS5_ind : ∀ w ∈ S₅, 3 ≤ (G.neighborFinset w ∩ N).card := fun w hw ↦ by
        have hvw := (G.mem_neighborFinset v w).mp (hS5_sub hw)
        have hdw := (Finset.mem_filter.mp hw).2
        have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvw (by omega) (by omega)
        rw [Finset.inter_comm] at hcomm
        change G.degree v + G.degree w ≤ 7 + (G.neighborFinset w ∩ N).card at hcomm
        omega
      have hy_ind : 2 ≤ (G.neighborFinset y ∩ N).card := by
        have hyN := (Finset.mem_sdiff.mp hy_mem).1
        have hvy := (G.mem_neighborFinset v y).mp hyN
        have hdy4 := hN4 y hyN
        have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvy (by omega) hdy4
        rw [Finset.inter_comm] at hcomm
        change G.degree v + G.degree y ≤ 7 + (G.neighborFinset y ∩ N).card at hcomm
        omega
      exact outerplanar_five_four_ge3_absurd hpl hdv hS5_sub h4' hS5_ind
        (Finset.mem_sdiff.mp hy_mem).1 (Finset.mem_sdiff.mp hy_mem).2 hy_ind
  let O := ∑ w ∈ N, outerEdgeCount G H w
  have hO_le5 : O ≤ 5 := by
    calc O ≤ ∑ _w ∈ N, 1 := Finset.sum_le_sum hout1
      _ = 5 := by simp [hN5]
  have heN_le7 : (G.induce (N : Set V)).edgeFinset.card ≤ 7 := by
    have houter := outerplanar_subset_edge_bound_s33 hpl v Subset.rfl
    change (G.induce (N : Set V)).edgeFinset.card ≤
      if N.card ≤ 1 then 0 else if N.card = 2 then 1 else 2 * N.card - 3 at houter
    rw [hN5] at houter
    simpa using houter
  have hdeg_sum_N : 2 * (G.induce (N : Set V)).edgeFinset.card + O = 15 + S₅.card := by
    have hsum_deg_N : ∑ w ∈ N, G.degree w = 5 * S₅.card + 4 * S₄.card := by
      rw [← Finset.sum_sdiff hS5_sub (f := fun w ↦ G.degree w)]
      have hs5 : ∑ w ∈ S₅, G.degree w = 5 * S₅.card := by
        calc _ = ∑ _w ∈ S₅, 5 := Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
          _ = 5 * S₅.card := by simp [mul_comm]
      have hs4 : ∑ w ∈ S₄, G.degree w = 4 * S₄.card := by
        calc _ = ∑ _w ∈ S₄, 4 := Finset.sum_congr rfl fun w hw ↦ by
                have hwN := (Finset.mem_sdiff.mp hw).1
                have hw_not := (Finset.mem_sdiff.mp hw).2
                have h4 := hN4 w hwN
                have h5 := hmax5 w
                have hne5 : G.degree w ≠ 5 := fun h ↦
                  hw_not (Finset.mem_filter.mpr ⟨hwN, h⟩)
                omega
          _ = 4 * S₄.card := by simp [mul_comm]
      change ∑ w ∈ S₄, G.degree w + ∑ w ∈ S₅, G.degree w = 5 * S₅.card + 4 * S₄.card
      omega
    have hS4_card : S₄.card = 5 - S₅.card := by rw [Finset.card_sdiff_of_subset hS5_sub, hN5]
    have hs_in := sum_indeg_eq_two_mul_edges_ew G N
    have hsplit_w : ∀ w ∈ N,
        G.degree w = 1 + (G.neighborFinset w ∩ N).card + outerEdgeCount G H w := fun w hw ↦ by
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hpart : G.neighborFinset w =
          insert v ((G.neighborFinset w ∩ N) ∪ (G.neighborFinset w \ H)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, H]
        constructor
        · intro hzw
          by_cases hzv : z = v
          · exact Or.inl hzv
          · by_cases hzN : z ∈ N
            · exact Or.inr (Or.inl ⟨hzw, hzN⟩)
            · exact Or.inr (Or.inr ⟨hzw, fun h ↦ by
                rcases h with rfl | h'
                · exact hzv rfl
                · exact hzN h'⟩)
        · rintro (hzv | ⟨h1, _⟩ | ⟨h1, _⟩)
          · rw [hzv]; exact (G.mem_neighborFinset w v).mpr hvw.symm
          · exact h1
          · exact h1
      have hdj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w \ H) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
      have hv_not : v ∉ (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w \ H) := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hv_not_N (Finset.mem_inter.mp h1).2
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
      have hcw := congrArg Finset.card hpart
      rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hv_not,
        Finset.card_union_of_disjoint hdj, ← outerEdgeCount_def] at hcw
      omega
    have hsum_split : ∑ w ∈ N, G.degree w =
        N.card + ∑ w ∈ N, (G.neighborFinset w ∩ N).card + O := by
      calc ∑ w ∈ N, G.degree w
          = ∑ w ∈ N, (1 + (G.neighborFinset w ∩ N).card + outerEdgeCount G H w) :=
              Finset.sum_congr rfl hsplit_w
        _ = N.card + ∑ w ∈ N, (G.neighborFinset w ∩ N).card + O := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, O]
    omega
  have heH : (G.induce (H : Set V)).edgeFinset.card =
      5 + (G.induce (N : Set V)).edgeFinset.card := by
    have hdisj : Disjoint ({v} : Finset V) N := Finset.disjoint_singleton_left.mpr hv_not_N
    have hpart := card_edgeFinset_induce_union G hdisj
    rw [Finset.singleton_union] at hpart
    have h0 : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
      have hle := edges_induce_le_choose_two_ew G {v}
      rw [Finset.card_singleton] at hle
      exact Nat.le_zero.mp (hle.trans (by decide))
    have hcut : cutEdgeCount G {v} N = 5 := by
      rw [cutEdgeCount_def, Finset.sum_singleton, Finset.inter_self, hN5]
    change (G.induce (H : Set V)).edgeFinset.card =
      (G.induce (({v} : Finset V) : Set V)).edgeFinset.card + cutEdgeCount G {v} N +
        (G.induce (N : Set V)).edgeFinset.card at hpart
    omega
  have hv_out0 : outerEdgeCount G H v = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.subset_insert v N
  have hsum_outer_H : ∑ w ∈ H, outerEdgeCount G H w = O := by
    rw [Finset.sum_insert hv_not_N, hv_out0, zero_add]
  have hO_eq_R : O = ∑ z ∈ R, (G.neighborFinset z ∩ N).card :=
    sum_outer_eq_sum_complement_inter G H N
  have hpart_G := card_edgeFinset_eq_induce_add_sum_outer G H
  have heR_le9 : (G.induce (R : Set V)).edgeFinset.card ≤ 9 := by
    have h := edges_induce_le_three_mul_sub_six_ew hpl (by omega : 3 ≤ R.card)
    omega
  have hdisj_ge3 : ∀ z ∈ R, 3 ≤ (G.neighborFinset z ∩ R).card →
      (G.neighborFinset z ∩ N).card = 0 := fun z hz h3 ↦
    complement_indeg_ge3_disjoint_A hfree hdv Subset.rfl hN4 hz h3
  change G.edgeFinset.card =
    (G.induce (R : Set V)).edgeFinset.card + (G.induce (H : Set V)).edgeFinset.card +
      ∑ w ∈ H, outerEdgeCount G H w at hpart_G
  have h23_sum : 23 ≤ (G.induce (R : Set V)).edgeFinset.card +
      (5 + (G.induce (N : Set V)).edgeFinset.card) + O := by omega
  have heR_range : (G.induce (R : Set V)).edgeFinset.card = 9 ∨
      (G.induce (R : Set V)).edgeFinset.card = 8 ∨
      (G.induce (R : Set V)).edgeFinset.card = 7 := by omega
  rcases heR_range with he9 | he8 | he7
  · have hall3 := five_set_e9_min_deg_three G hR5 he9
    have hO0 : O = 0 := by
      rw [hO_eq_R]
      exact Finset.sum_eq_zero fun z hz ↦ hdisj_ge3 z hz (hall3 z hz)
    omega
  · exact n11_l0_he8 hpl hfree hmax5 hdv hN5 hv_not_N hN4 rfl hO_eq_R hdisj_ge3 hR5 he8
      rfl rfl heN_le7 (by rw [he8] at h23_sum; exact h23_sum) hdeg_sum_N
  · exact n11_l0_he7 hpl hfree hmax5 hdv hN5 hv_not_N hN4 hout1 rfl hO_eq_R hdisj_ge3 hR5 he7
      rfl rfl heN_le7 hO_le5 hs5_le3 (by rw [he7] at h23_sum; exact h23_sum) hdeg_sum_N

end N11L0

end Papers.arxiv_2110_10515
