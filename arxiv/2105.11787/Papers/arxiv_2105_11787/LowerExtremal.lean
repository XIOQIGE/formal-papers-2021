module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Papers.arxiv_2105_11787.LowerBound
import Papers.arxiv_2105_11787.LowerSingle

/-!
# Lower Extremal Characterization (`n = 2 * k + 3`) (`arXiv:2105.11787v1`)

Formalizes the lower extremal characterization (`n = 2 * k + 3` implies `G ≃g sqsrG1`) of the Main
Theorem (``) from Subsection 3.2 (``) of Sriwongsa and Kaemawichanurat
(*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG1_of_eq_two_mul_add_three`: every
  `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` and `n = 2 * k + 3` is isomorphic to
  `sqsrG1`.

## Source correspondence

From `SQSR.tex` (Subsection 3.2, ``):
- Lower extremal characterization of Theorem 1 (``):
  `sqsrGradeThree_iso_sqsrG1_of_eq_two_mul_add_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section LowerExtremal

variable {V : Type*} [Fintype V]

private lemma lext_deg_split_nonNeighbor [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4)) (u v : V)
    (hv : v ∈ G.nonNeighborFinset u) :
    (G.neighborFinset v ∩ G.neighborFinset u).card +
      (G.neighborFinset v ∩ G.nonNeighborFinset u).card = 4 := by
  have hdisj : Disjoint (G.neighborFinset v ∩ G.neighborFinset u)
      (G.neighborFinset v ∩ G.nonNeighborFinset u) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦
      (mem_nonNeighborFinset.mp (Finset.mem_inter.mp ha2).2).2
        ((mem_neighborFinset G u a).mp (Finset.mem_inter.mp ha1).2)
  have hunion : (G.neighborFinset v ∩ G.neighborFinset u) ∪
      (G.neighborFinset v ∩ G.nonNeighborFinset u) = G.neighborFinset v := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, mem_nonNeighborFinset]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hva ↦ ?_⟩
    by_cases hua : G.Adj u a
    · exact Or.inl ⟨hva, hua⟩
    · exact Or.inr ⟨hva, fun heq ↦ (mem_nonNeighborFinset.mp hv).2 (heq ▸ hva.symm), hua⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hG.isQSRWith.card_neighborFinset_eq v]

private lemma lext_iso_of_ge_three [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u v : V} (hvG' : v ∈ G.nonNeighborFinset u)
    (hv_ge3 : 3 ≤ (G.neighborFinset v ∩ G.neighborFinset u).card) :
    Nonempty (G ≃g sqsrG1) := by
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  obtain ⟨hv_ne_u, hv_nu⟩ := mem_nonNeighborFinset.mp hvG'
  obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hv_ne_u.symm hv_nu
  have hv_le3 : (G.neighborFinset v ∩ U).card ≤ 3 := by
    rw [Finset.inter_comm, G.card_neighborFinset_inter_eq_card_commonNeighbors u v, hidx]
    exact sqsrGradeThreeTuple_le 4 idx
  have hv_eq3 : (G.neighborFinset v ∩ U).card = 3 := by omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
          hG.isQSRWith.card_neighborFinset_eq u, hv_eq3] :
      (U \ (G.neighborFinset v ∩ U)).card = 1)
  have hwU : w ∈ U := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
  have hv_split : (G.neighborFinset v ∩ U).card + (G.neighborFinset v ∩ G').card = 4 :=
    lext_deg_split_nonNeighbor hG u v hvG'
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp (by omega : (G.neighborFinset v ∩ G').card = 1)
  have hs_mem : s ∈ G.neighborFinset v ∩ G' := hs_eq ▸ Finset.mem_singleton_self s
  have hvs : G.Adj v s := (mem_neighborFinset G v s).mp (Finset.mem_inter.mp hs_mem).1
  obtain ⟨hs_ne_u, hs_nu⟩ := mem_nonNeighborFinset.mp (Finset.mem_inter.mp hs_mem).2
  obtain ⟨is, his⟩ := hG.isQSRWith.of_not_adj hs_ne_u.symm hs_nu
  have hsU_pos : 0 < (G.neighborFinset s ∩ U).card := by
    rw [Finset.inter_comm, G.card_neighborFinset_inter_eq_card_commonNeighbors u s, his]
    have hge := le_sqsrGradeThreeTuple 4 is; omega
  obtain ⟨w', hw'_in⟩ := Finset.card_pos.mp hsU_pos
  have hsw' : G.Adj s w' := (mem_neighborFinset G s w').mp (Finset.mem_inter.mp hw'_in).1
  have hw'U : w' ∈ U := (Finset.mem_inter.mp hw'_in).2
  have hw'_eq_w : w' = w := by
    have hw'_not_v : w' ∉ G.neighborFinset v ∩ U := fun hmem ↦
      sqsrGradeThree_nadj_of_commonNeighbor hG hsw'
        ((mem_neighborFinset G v w').mp (Finset.mem_inter.mp hmem).1) hvs.symm
    exact Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hw'U, hw'_not_v⟩)
  rw [hw'_eq_w] at hsw'
  have hv_ne_w : v ≠ w := by
    rintro rfl
    exact hv_nu ((mem_neighborFinset G u v).mp hwU)
  have hcn_vw : G.neighborFinset v ∩ G.neighborFinset w = {s} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_neighborFinset]
    refine ⟨fun ⟨hva, hwa⟩ ↦ ?_, fun has ↦ has ▸ ⟨hvs, hsw'.symm⟩⟩
    by_cases haU : a ∈ U
    · exact (sqsrGradeThree_indep_neighborFinset hG u hwU haU (G.ne_of_adj hwa) hwa).elim
    · have haG' : a ∈ G' := mem_nonNeighborFinset.mpr
        ⟨fun heq ↦ hv_nu (heq ▸ hva.symm), fun hua ↦ haU ((mem_neighborFinset G u a).mpr hua)⟩
      exact Finset.mem_singleton.mp
        (hs_eq ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G v a).mpr hva, haG'⟩)
  exact sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton hG hv_ne_w hvs.symm hsw' hcn_vw

private lemma lext_all_le_two_contra [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4)) (u : V)
    (hex3 : ∀ v ∈ G.nonNeighborFinset u, (G.neighborFinset v ∩ G.neighborFinset u).card < 3)
    (hex_b2 : ∀ p ∈ G.neighborFinset u, ∀ q ∈ G.neighborFinset u,
      p ≠ q → G.neighborFinset p ∩ G.neighborFinset q ≠ {u}) :
    False := by
  set U := G.neighborFinset u
  set G' := G.nonNeighborFinset u
  have hcardU : U.card = 4 := hG.isQSRWith.card_neighborFinset_eq u
  have hcardG' : G'.card = 6 := by
    rw [hG.isQSRWith.regular.card_nonNeighborFinset u, hG.isQSRWith.card_eq]
  have hsum12 : ∑ v ∈ G', (G.neighborFinset v ∩ U).card = 12 :=
    (sum_card_neighborFinset_inter_eq G U G').symm.trans
      (sqsrGradeThree_sum_edges_neighbor_nonNeighbor hG u)
  have hdegU_eq2 : ∀ v ∈ G', (G.neighborFinset v ∩ U).card = 2 := by
    intro v hv
    by_contra hne2
    have hlt2 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (hex3 v hv)) hne2
    have hlt_sum := Finset.sum_lt_sum (fun a ha ↦ Nat.lt_succ_iff.mp (hex3 a ha)) ⟨v, hv, hlt2⟩
    rw [Finset.sum_const, smul_eq_mul, hcardG', hsum12] at hlt_sum
    exact (lt_irrefl 12) hlt_sum
  let P : Finset (Finset V) := U.powersetCard 2
  have hP_card : P.card = 6 := by rw [Finset.card_powersetCard, hcardU]; decide
  let g : V → Finset V := fun v ↦ G.neighborFinset v ∩ U
  have hg_maps : ∀ v ∈ G', g v ∈ P := fun v hv ↦
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hdegU_eq2 v hv⟩
  have hg_surj : ∀ A ∈ P, ∃ v ∈ G', g v = A := by
    intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨hA_sub, hA_card⟩
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hA_card
    have hpU : p ∈ U := hA_sub (Finset.mem_insert_self _ _)
    have hqU : q ∈ U := hA_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu_in : u ∈ G.neighborFinset p ∩ G.neighborFinset q :=
      Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G p u).mpr ((mem_neighborFinset G u p).mp hpU).symm,
         (mem_neighborFinset G q u).mpr ((mem_neighborFinset G u q).mp hqU).symm⟩
    have hsdiff_pos : 0 < ((G.neighborFinset p ∩ G.neighborFinset q) \ {u}).card := by
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact hex_b2 p hpU q hqU hpq
        (Finset.Subset.antisymm h0 (Finset.singleton_subset_iff.mpr hu_in))
    obtain ⟨v, hv_diff⟩ := Finset.card_pos.mp hsdiff_pos
    rcases Finset.mem_sdiff.mp hv_diff with ⟨hvpq, hv_nu_s⟩
    have hvp : G.Adj p v := (mem_neighborFinset G p v).mp (Finset.mem_inter.mp hvpq).1
    have hvq : G.Adj q v := (mem_neighborFinset G q v).mp (Finset.mem_inter.mp hvpq).2
    have hvG' : v ∈ G' := mem_nonNeighborFinset.mpr
      ⟨Finset.notMem_singleton.mp hv_nu_s, fun huv ↦
        sqsrGradeThree_indep_neighborFinset hG u hpU
          ((mem_neighborFinset G u v).mpr huv) (G.ne_of_adj hvp) hvp⟩
    refine ⟨v, hvG', (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v a).mpr hvp.symm, hpU⟩
      · rw [Finset.mem_singleton] at ha'; subst ha'
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v a).mpr hvq.symm, hqU⟩
    · rw [hdegU_eq2 v hvG', Finset.card_pair hpq]
  have hg_img_eq : G'.image g = P := by
    ext A; simp only [Finset.mem_image]
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hg_maps v hv, hg_surj A⟩
  have hg_inj : Set.InjOn g G' :=
    Finset.injOn_of_card_image_eq (by rw [hg_img_eq, hP_card, hcardG'])
  obtain ⟨v₀, hv₀G'⟩ := Finset.card_pos.mp (by rw [hcardG']; decide : 0 < G'.card)
  obtain ⟨x, y, hxy, hv₀_eq⟩ := Finset.card_eq_two.mp (hdegU_eq2 v₀ hv₀G')
  have hxU : x ∈ U := (Finset.mem_inter.mp (hv₀_eq ▸ Finset.mem_insert_self _ _)).2
  have hyU : y ∈ U :=
    (Finset.mem_inter.mp (hv₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  obtain ⟨z, w, hzw, hzw_eq⟩ := Finset.card_eq_two.mp
    (by
      have hsub : ({x, y} : Finset V) ⊆ U := fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hxU
        · rw [Finset.mem_singleton] at ha'; subst ha'; exact hyU
      rw [Finset.card_sdiff_of_subset hsub, hcardU, Finset.card_pair hxy] :
      (U \ {x, y}).card = 2)
  have hzU : z ∈ U := (Finset.mem_sdiff.mp (hzw_eq ▸ Finset.mem_insert_self _ _)).1
  have hwU : w ∈ U :=
    (Finset.mem_sdiff.mp (hzw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hP_zw : {z, w} ∈ P := Finset.mem_powersetCard.mpr ⟨fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hzU
    · rw [Finset.mem_singleton] at ha'; subst ha'; exact hwU, Finset.card_pair hzw⟩
  obtain ⟨v_zw, hv_zwG', hv_zw_eq⟩ := hg_surj {z, w} hP_zw
  have hv₀_G'_sub : G.neighborFinset v₀ ∩ G' ⊆ {v_zw} := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨hv₀a, haG'⟩
    have hadj : G.Adj v₀ a := (mem_neighborFinset G v₀ a).mp hv₀a
    rw [Finset.mem_singleton]
    apply hg_inj haG' hv_zwG'
    rw [hv_zw_eq]
    have hsub_zw : g a ⊆ {z, w} := by
      rw [← hzw_eq]
      intro b hb
      rcases Finset.mem_inter.mp hb with ⟨hab, hbU⟩
      refine Finset.mem_sdiff.mpr ⟨hbU, fun hb_xy ↦ ?_⟩
      have hb_v₀ : b ∈ G.neighborFinset v₀ ∩ U := hv₀_eq.symm ▸ hb_xy
      exact sqsrGradeThree_nadj_of_commonNeighbor hG
        ((mem_neighborFinset G v₀ b).mp (Finset.mem_inter.mp hb_v₀).1)
        ((mem_neighborFinset G a b).mp hab) hadj
    exact Finset.eq_of_subset_of_card_le hsub_zw (by rw [hdegU_eq2 a haG', Finset.card_pair hzw])
  have hv₀_split : (G.neighborFinset v₀ ∩ U).card + (G.neighborFinset v₀ ∩ G').card = 4 :=
    lext_deg_split_nonNeighbor hG u v₀ hv₀G'
  have hv₀_G'_le1 : (G.neighborFinset v₀ ∩ G').card ≤ 1 :=
    (Finset.card_le_card hv₀_G'_sub).trans (by rw [Finset.card_singleton])
  have hv₀_U_eq2 := hdegU_eq2 v₀ hv₀G'
  omega

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` achieving `n = 2 * k + 3` is
isomorphic to `sqsrG1`. -/
theorem sqsrGradeThree_iso_sqsrG1_of_eq_two_mul_add_three
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k)
    (hn : n = 2 * k + 3) : Nonempty (G ≃g sqsrG1) := by
  classical
  have hk4 : k = 4 := sqsrGradeThree_eq_four_of_eq_two_mul_add_three hG hk hn
  subst hk4
  have hn11 : n = 11 := by omega
  subst hn11
  obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
  by_cases hex3 : ∃ v ∈ G.nonNeighborFinset u,
      3 ≤ (G.neighborFinset v ∩ G.neighborFinset u).card
  · obtain ⟨v, hvG', hv_ge3⟩ := hex3
    exact lext_iso_of_ge_three hG hvG' hv_ge3
  · push Not at hex3
    by_cases hex_b2 : ∃ p ∈ G.neighborFinset u, ∃ q ∈ G.neighborFinset u,
        p ≠ q ∧ G.neighborFinset p ∩ G.neighborFinset q = {u}
    · obtain ⟨p, hpU, q, hqU, hpq, hpq_cn⟩ := hex_b2
      exact sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton hG hpq
        ((mem_neighborFinset G u p).mp hpU) ((mem_neighborFinset G u q).mp hqU) hpq_cn
    · push Not at hex_b2
      exact (lext_all_le_two_contra hG u hex3 hex_b2).elim

end LowerExtremal

end Papers.arxiv_2105_11787
