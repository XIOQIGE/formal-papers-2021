module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

import Papers.arxiv_2105_11787.UpperBound

/-!
# Upper Bound (`n ≤ k ^ 2 - 4`) for Grade-3 SQSR Graphs (`arXiv:2105.11787v1`)

Formalizes Lemma 2 (``: `sqsrGradeThree_le_sub_four_of_eq_four`) and the upper bound
`n ≤ k ^ 2 - 4` (`sqsrGradeThree_le_sq_sub_four`) from Subsection 3.1 (``) of Sriwongsa
and Kaemawichanurat (*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_le_sub_four_of_eq_four`: `k = 4` implies `n ≤ 12`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_le_sq_sub_four`: upper bound `n ≤ k ^ 2 - 4` for all `k
  ≥ 4`.

## Source correspondence

From `SQSR.tex` (Subsection 3.1, ``):
- Lemma 2 (``): `sqsrGradeThree_le_sub_four_of_eq_four`.
- Upper bound of Theorem 1 (``): `sqsrGradeThree_le_sq_sub_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section UpperFour

variable {V : Type*} [Fintype V]
variable {n k : ℕ}

private lemma four_pair_H_adj [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 : V}
    (hx1z1 : x1 ≠ z1) (hx1z2 : x1 ≠ z2) (hx1z3 : x1 ≠ z3)
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1z3 : y1 ≠ z3)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hdegZ_eq_1 : ∀ h ∈ Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V),
      (G.neighborFinset h ∩ ({z1, z2, z3} : Finset V)).card = 1)
    {za zb a b : V}
    (hza : za ∈ ({z1, z2, z3} : Finset V))
    (hzb : zb ∈ ({z1, z2, z3} : Finset V))
    (hzab : za ≠ zb)
    (hzb_eq : G.neighborFinset zb ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V)) =
      {a, b})
    {v : V}
    (hv : v ∈ G.neighborFinset za ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V))) :
    G.Adj v a ∨ G.Adj v b := by
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  let Z : Finset V := {z1, z2, z3}
  have hvH : v ∈ H := (Finset.mem_inter.mp hv).2
  have hvza : G.Adj za v := (mem_neighborFinset G za v).mp (Finset.mem_inter.mp hv).1
  have hv_nadj_zb : ¬ G.Adj v zb := by
    intro hadj
    have hsub2 : ({za, zb} : Finset V) ⊆ G.neighborFinset v ∩ Z := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hvza.symm, hza⟩
      · rw [Finset.mem_singleton] at hw'; subst hw'
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hadj, hzb⟩
    have hcard2 := Finset.card_le_card hsub2
    rw [Finset.card_pair hzab, hdegZ_eq_1 v hvH] at hcard2
    omega
  have hv_ne_zb : v ≠ zb := by
    rintro rfl
    refine (Finset.mem_sdiff.mp hvH).2 ?_
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hzb ⊢
    rcases hzb with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  obtain ⟨w, hwv, hwzb⟩ := sqsrGradeThree_four_exists_commonNeighbor hG hv_ne_zb hv_nadj_zb
  have hw_in_zb : w ∈ G.neighborFinset zb := (mem_neighborFinset G zb w).mpr hwzb
  have hwH : w ∈ H := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwR ↦ ?_⟩
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hvH).2
    have hv_nx : ¬ G.Adj v x := fun hax ↦ by
      have hvx : v ∈ G.neighborFinset x := (mem_neighborFinset G x v).mpr hax.symm
      rw [hx_eq] at hvx
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hvx hvR
      rcases hvx with h1 | h1 | h1 | h1
      · exact hvR (Or.inr (Or.inr (Or.inl h1)))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
    have hv_ny : ¬ G.Adj v y := fun hay ↦ by
      have hvy : v ∈ G.neighborFinset y := (mem_neighborFinset G y v).mpr hay.symm
      rw [hy_eq] at hvy
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hvy hvR
      rcases hvy with h1 | h1 | h1 | h1
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
      · exact hvR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
    have hzb_in_x : zb ∈ G.neighborFinset x := by
      rw [hx_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hzb ⊢; exact Or.inr hzb
    have hzb_in_y : zb ∈ G.neighborFinset y := by
      rw [hy_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hzb ⊢; exact Or.inr hzb
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
    rcases hwR with h | h | h | h | h | h | h
    · exact hv_nx (h ▸ hwv)
    · exact hv_ny (h ▸ hwv)
    · rw [h] at hwzb
      exact sqsrGradeThree_indep_neighborFinset hG x hzb_in_x (by rw [hx_eq]; simp)
        (by rcases Finset.mem_insert.mp hzb with h1 | hzb'
            · rw [h1]; exact hx1z1.symm
            · rcases Finset.mem_insert.mp hzb' with h2 | hzb''
              · rw [h2]; exact hx1z2.symm
              · rw [Finset.mem_singleton] at hzb''; rw [hzb'']; exact hx1z3.symm) hwzb
    · rw [h] at hwzb
      exact sqsrGradeThree_indep_neighborFinset hG y hzb_in_y (by rw [hy_eq]; simp)
        (by rcases Finset.mem_insert.mp hzb with h1 | hzb'
            · rw [h1]; exact hy1z1.symm
            · rcases Finset.mem_insert.mp hzb' with h2 | hzb''
              · rw [h2]; exact hy1z2.symm
              · rw [Finset.mem_singleton] at hzb''; rw [hzb'']; exact hy1z3.symm) hwzb
    · rw [h] at hwzb
      exact sqsrGradeThree_indep_neighborFinset hG x hzb_in_x (by rw [hx_eq]; simp)
        (G.ne_of_adj hwzb) hwzb
    · rw [h] at hwzb
      exact sqsrGradeThree_indep_neighborFinset hG x hzb_in_x (by rw [hx_eq]; simp)
        (G.ne_of_adj hwzb) hwzb
    · rw [h] at hwzb
      exact sqsrGradeThree_indep_neighborFinset hG x hzb_in_x (by rw [hx_eq]; simp)
        (G.ne_of_adj hwzb) hwzb
  have hw_ab : w ∈ ({a, b} : Finset V) := hzb_eq ▸ Finset.mem_inter.mpr ⟨hw_in_zb, hwH⟩
  rcases Finset.mem_insert.mp hw_ab with hwa | hw_b
  · exact Or.inl (hwa ▸ hwv)
  · rw [Finset.mem_singleton] at hw_b; exact Or.inr (hw_b ▸ hwv)

private lemma four_c6_vertex_deg_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V] {H : Finset V}
    {z1' z1'' a2 b2 a3 b3 h : V}
    (H_eq_six : H = {z1', z1'', a2, b2, a3, b3}) (hhH : h ∈ H)
    (hz1'_z1'' : ¬ G.Adj z1' z1'') (hz1'_b2 : ¬ G.Adj z1' b2) (hz1'_b3 : ¬ G.Adj z1' b3)
    (ha2_z1'' : ¬ G.Adj a2 z1'') (ha3_z1'' : ¬ G.Adj a3 z1'')
    (ha2_b2 : ¬ G.Adj a2 b2) (ha2_a3 : ¬ G.Adj a2 a3)
    (hb2_b3 : ¬ G.Adj b2 b3) (ha3_b3 : ¬ G.Adj a3 b3) :
    (G.neighborFinset h ∩ H).card ≤ 2 := by
  classical
  have hh6 : h ∈ ({z1', z1'', a2, b2, a3, b3} : Finset V) := H_eq_six ▸ hhH
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh6
  rcases hh6 with rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {a2, a3}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({h, z1'', a2, b2, a3, b3} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with rfl | rfl | hw_e | rfl | hw_e | rfl
    exacts [(G.loopless.irrefl w hadj).elim, (hz1'_z1'' hadj).elim, Or.inl hw_e,
      (hz1'_b2 hadj).elim, Or.inr hw_e, (hz1'_b3 hadj).elim]
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {b2, b3}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({z1', h, a2, b2, a3, b3} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with rfl | rfl | rfl | hw_e | rfl | hw_e
    exacts [(hz1'_z1'' hadj.symm).elim, (G.loopless.irrefl w hadj).elim,
      (ha2_z1'' hadj.symm).elim, Or.inl hw_e, (ha3_z1'' hadj.symm).elim, Or.inr hw_e]
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {z1', b3}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({z1', z1'', h, b2, a3, b3} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with hw_e | rfl | rfl | rfl | rfl | hw_e
    exacts [Or.inl hw_e, (ha2_z1'' hadj).elim, (G.loopless.irrefl w hadj).elim,
      (ha2_b2 hadj).elim, (ha2_a3 hadj).elim, Or.inr hw_e]
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {z1'', a3}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({z1', z1'', a2, h, a3, b3} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with rfl | hw_e | rfl | rfl | hw_e | rfl
    exacts [(hz1'_b2 hadj.symm).elim, Or.inl hw_e, (ha2_b2 hadj.symm).elim,
      (G.loopless.irrefl w hadj).elim, Or.inr hw_e, (hb2_b3 hadj).elim]
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {z1', b2}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({z1', z1'', a2, b2, h, b3} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with hw_e | rfl | rfl | hw_e | rfl | rfl
    exacts [Or.inl hw_e, (ha3_z1'' hadj).elim, (ha2_a3 hadj.symm).elim, Or.inr hw_e,
      (G.loopless.irrefl w hadj).elim, (ha3_b3 hadj).elim]
  · refine (Finset.card_le_card (s := G.neighborFinset h ∩ H) (t := {z1'', a2}) fun w hw ↦ ?_).trans
      Finset.card_le_two
    have hw6 : w ∈ ({z1', z1'', a2, b2, a3, h} : Finset V) := H_eq_six ▸ (Finset.mem_inter.mp hw).2
    have hadj := (mem_neighborFinset G h w).mp (Finset.mem_inter.mp hw).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw6 ⊢
    rcases hw6 with rfl | hw_e | hw_e | rfl | rfl | rfl
    exacts [(hz1'_b3 hadj.symm).elim, Or.inl hw_e, Or.inr hw_e, (hb2_b3 hadj.symm).elim,
      (ha3_b3 hadj.symm).elim, (G.loopless.irrefl w hadj).elim]

private lemma four_thirteen_c6_contra [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 13 4 0 (sqsrGradeThreeTuple 4))
    {x y x1 y1 z1 z2 z3 z1' z1'' a2 b2 a3 b3 : V}
    (hxy1 : x ≠ y1) (hyx1 : y ≠ x1)
    (hx1y1 : x1 ≠ y1) (hx1z1 : x1 ≠ z1) (hx1z2 : x1 ≠ z2) (hx1z3 : x1 ≠ z3)
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1z3 : y1 ≠ z3)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hx1_adj_y1 : G.Adj x1 y1)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hH_card6 : (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V)).card = 6)
    (hZ_deg_H : ∀ z ∈ ({z1, z2, z3} : Finset V),
      (G.neighborFinset z ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V))).card = 2)
    (hdegZ_eq_1 : ∀ h ∈ Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V),
      (G.neighborFinset h ∩ ({z1, z2, z3} : Finset V)).card = 1)
    (hz1_ne : z1' ≠ z1'')
    (hz1_H : G.neighborFinset z1 ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V)) =
      {z1', z1''})
    (hz2_eq : G.neighborFinset z2 ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V)) =
      {a2, b2})
    (hz3_eq : G.neighborFinset z3 ∩ (Finset.univ \ ({x, y, x1, y1, z1, z2, z3} : Finset V)) =
      {a3, b3})
    (h_1a2 : G.Adj z1' a2) (h_1a3 : G.Adj z1' a3) : False := by
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  let Z : Finset V := {z1, z2, z3}
  have hpair_H := fun {za zb a b : V}
      (hza : za ∈ Z) (hzb : zb ∈ Z) (hzab : za ≠ zb)
      (hzb_e : G.neighborFinset zb ∩ H = {a, b}) {v : V} (hv : v ∈ G.neighborFinset za ∩ H) ↦
    four_pair_H_adj hG hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3 hx_eq hy_eq hdegZ_eq_1
      hza hzb hzab hzb_e hv
  have hz1'_in : z1' ∈ G.neighborFinset z1 ∩ H := hz1_H ▸ Finset.mem_insert_self _ _
  have hz1''_in : z1'' ∈ G.neighborFinset z1 ∩ H :=
    hz1_H ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha2_ne_b2 : a2 ≠ b2 := fun heq ↦ by
    have hcard := hZ_deg_H z2 (Finset.mem_insert_of_mem (Finset.mem_insert_self z2 {z3}))
    rw [hz2_eq, heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.card_singleton] at hcard; omega
  have ha3_ne_b3 : a3 ≠ b3 := fun heq ↦ by
    have hcard := hZ_deg_H z3
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z3)))
    rw [hz3_eq, heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.card_singleton] at hcard; omega
  have ha2_nadj_a3 : ¬ G.Adj a2 a3 := sqsrGradeThree_nadj_of_commonNeighbor hG h_1a2.symm h_1a3.symm
  have ha2_in : a2 ∈ G.neighborFinset z2 ∩ H := hz2_eq ▸ Finset.mem_insert_self _ _
  have hb2_in : b2 ∈ G.neighborFinset z2 ∩ H :=
    hz2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha3_in : a3 ∈ G.neighborFinset z3 ∩ H := hz3_eq ▸ Finset.mem_insert_self _ _
  have hb3_in : b3 ∈ G.neighborFinset z3 ∩ H :=
    hz3_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha2_b3 : G.Adj a2 b3 :=
    (hpair_H (by simp [Z]) (by simp [Z]) hz23 hz3_eq ha2_in).resolve_left ha2_nadj_a3
  have ha3_b2 : G.Adj a3 b2 :=
    (hpair_H (by simp [Z]) (by simp [Z]) hz23.symm hz2_eq ha3_in).resolve_left
      (fun h ↦ ha2_nadj_a3 h.symm)
  have hz1'_nadj_b2 : ¬ G.Adj z1' b2 := sqsrGradeThree_nadj_of_commonNeighbor hG h_1a3 ha3_b2.symm
  have hz1'_nadj_b3 : ¬ G.Adj z1' b3 := sqsrGradeThree_nadj_of_commonNeighbor hG h_1a2 ha2_b3.symm
  have hb2_z1'' : G.Adj b2 z1'' :=
    (hpair_H (by simp [Z]) (by simp [Z]) hz12.symm hz1_H hb2_in).resolve_left
      (fun h ↦ hz1'_nadj_b2 h.symm)
  have hb3_z1'' : G.Adj b3 z1'' :=
    (hpair_H (by simp [Z]) (by simp [Z]) hz13.symm hz1_H hb3_in).resolve_left
      (fun h ↦ hz1'_nadj_b3 h.symm)
  have hdisj_P : ∀ {za zb u w : V}, za ∈ Z → zb ∈ Z → za ≠ zb →
      u ∈ G.neighborFinset za ∩ H → w ∈ G.neighborFinset zb ∩ H → u ≠ w := by
    intro za zb u w hza hzb hzab hu hw heq
    subst heq
    have hsub2 : ({za, zb} : Finset V) ⊆ G.neighborFinset u ∩ Z := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u q).mpr
            ((mem_neighborFinset G q u).mp (Finset.mem_inter.mp hu).1).symm, hza⟩
      · rw [Finset.mem_singleton] at hq'; subst hq'
        exact Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u q).mpr
            ((mem_neighborFinset G q u).mp (Finset.mem_inter.mp hw).1).symm, hzb⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_pair hzab, hdegZ_eq_1 u (Finset.mem_inter.mp hu).2] at hle; omega
  have H_eq_six : H = {z1', z1'', a2, b2, a3, b3} := by
    have hsub : {z1', z1'', a2, b2, a3, b3} ⊆ H := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(Finset.mem_inter.mp hz1'_in).2, (Finset.mem_inter.mp hz1''_in).2,
        (Finset.mem_inter.mp ha2_in).2, (Finset.mem_inter.mp hb2_in).2,
        (Finset.mem_inter.mp ha3_in).2, (Finset.mem_inter.mp hb3_in).2]
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hH_card6,
      Finset.card_insert_of_notMem (by simp [hz1_ne,
        hdisj_P (by simp [Z]) (by simp [Z]) hz12 hz1'_in ha2_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz12 hz1'_in hb2_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz13 hz1'_in ha3_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz13 hz1'_in hb3_in]),
      Finset.card_insert_of_notMem (by simp [
        hdisj_P (by simp [Z]) (by simp [Z]) hz12 hz1''_in ha2_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz12 hz1''_in hb2_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz13 hz1''_in ha3_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz13 hz1''_in hb3_in]),
      Finset.card_insert_of_notMem (by simp [ha2_ne_b2,
        hdisj_P (by simp [Z]) (by simp [Z]) hz23 ha2_in ha3_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz23 ha2_in hb3_in]),
      Finset.card_insert_of_notMem (by simp [
        hdisj_P (by simp [Z]) (by simp [Z]) hz23 hb2_in ha3_in,
        hdisj_P (by simp [Z]) (by simp [Z]) hz23 hb2_in hb3_in]),
      Finset.card_insert_of_notMem (by simp [ha3_ne_b3]), Finset.card_singleton]
  have hx1_deg_H := sqsrGradeThree_four_x1_deg_H hG hxy1 hx1y1 hx1z1 hx1z2 hx1z3 hx1_adj_y1
    hx_eq hy_eq
  have hy1_deg_H := sqsrGradeThree_four_y1_deg_H hG hyx1 hx1y1 hy1z1 hy1z2 hy1z3 hx1_adj_y1
    hx_eq hy_eq
  have hdisj_x1y1 : Disjoint (G.neighborFinset x1 ∩ H) (G.neighborFinset y1 ∩ H) :=
    Finset.disjoint_left.mpr fun w hwx hwy ↦
      sqsrGradeThree_nadj_of_commonNeighbor hG
        ((mem_neighborFinset G x1 w).mp (Finset.mem_inter.mp hwx).1)
        ((mem_neighborFinset G y1 w).mp (Finset.mem_inter.mp hwy).1) hx1_adj_y1
  have hdiff_pos : 0 < (H \ (G.neighborFinset x1 ∩ H ∪ G.neighborFinset y1 ∩ H)).card := by
    rw [Finset.card_sdiff_of_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right),
      Finset.card_union_of_disjoint hdisj_x1y1, hH_card6, hx1_deg_H, hy1_deg_H]; decide
  obtain ⟨h, hh_diff⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_union] at hh_diff
  rcases hh_diff with ⟨hhH, hh_not_xy⟩
  push Not at hh_not_xy
  have hh_nadj_x1 : ¬ G.Adj h x1 := fun hadj ↦
    hh_not_xy.1 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 h).mpr hadj.symm, hhH⟩)
  have hh_nadj_y1 : ¬ G.Adj h y1 := fun hadj ↦
    hh_not_xy.2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset G y1 h).mpr hadj.symm, hhH⟩)
  have hhR := (Finset.mem_sdiff.mp hhH).2
  have hh_nadj_x : ¬ G.Adj h x := fun hadj ↦ by
    have hm := (mem_neighborFinset G x h).mpr hadj.symm
    rw [hx_eq] at hm; simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or] at hm hhR
    exact hm.elim hhR.2.2.1
      (fun hm' ↦ hm'.elim hhR.2.2.2.2.1 (fun hm'' ↦ hm''.elim hhR.2.2.2.2.2.1 hhR.2.2.2.2.2.2))
  have hh_nadj_y : ¬ G.Adj h y := fun hadj ↦ by
    have hm := (mem_neighborFinset G y h).mpr hadj.symm
    rw [hy_eq] at hm; simp only [R, Finset.mem_insert, Finset.mem_singleton, not_or] at hm hhR
    exact hm.elim hhR.2.2.2.1
      (fun hm' ↦ hm'.elim hhR.2.2.2.2.1 (fun hm'' ↦ hm''.elim hhR.2.2.2.2.2.1 hhR.2.2.2.2.2.2))
  have hh_deg_H_le2 : (G.neighborFinset h ∩ H).card ≤ 2 :=
    four_c6_vertex_deg_le_two H_eq_six hhH
      (sqsrGradeThree_indep_neighborFinset hG z1
        (Finset.mem_inter.mp hz1'_in).1 (Finset.mem_inter.mp hz1''_in).1 hz1_ne)
      hz1'_nadj_b2 hz1'_nadj_b3
      (sqsrGradeThree_nadj_of_commonNeighbor hG ha2_b3 hb3_z1''.symm)
      (sqsrGradeThree_nadj_of_commonNeighbor hG ha3_b2 hb2_z1''.symm)
      (sqsrGradeThree_indep_neighborFinset hG z2
        (Finset.mem_inter.mp ha2_in).1 (Finset.mem_inter.mp hb2_in).1 ha2_ne_b2)
      ha2_nadj_a3
      (sqsrGradeThree_nadj_of_commonNeighbor hG hb2_z1'' hb3_z1'')
      (sqsrGradeThree_indep_neighborFinset hG z3
        (Finset.mem_inter.mp ha3_in).1 (Finset.mem_inter.mp hb3_in).1 ha3_ne_b3)
  have hsub_all : G.neighborFinset h ⊆ (G.neighborFinset h ∩ Z) ∪ (G.neighborFinset h ∩ H) := by
    intro w hw
    have hadj := (mem_neighborFinset G h w).mp hw
    by_cases hwH : w ∈ H
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwH⟩)
    · have hwR : w ∈ R := by
        simpa only [H, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not] using hwH
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(hh_nadj_x hadj).elim, (hh_nadj_y hadj).elim, (hh_nadj_x1 hadj).elim,
        (hh_nadj_y1 hadj).elim,
        Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, by simp [Z]⟩),
        Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, by simp [Z]⟩),
        Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, by simp [Z]⟩)]
  have hle3 := (Finset.card_le_card hsub_all).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hdegZ_eq_1 h hhH).le hh_deg_H_le2))
  rw [hG.isQSRWith.card_neighborFinset_eq h] at hle3; omega

/-- If `G` is an `SQSR(n, 4, 0; 3, 2, 1)` graph, then `n ≤ 12`. -/
theorem sqsrGradeThree_le_sub_four_of_eq_four
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith n 4 0 (sqsrGradeThreeTuple 4)) : n ≤ 12 := by
  classical
  by_contra hgt12
  obtain ⟨x, y, x1, y1, z1, z2, z3, hxy, hxx1, hxy1, hxz1, hxz2, hxz3,
    hyx1, hyy1, hyz1, hyz2, hyz3, hx1y1, hx1z1, hx1z2, hx1z3,
    hy1z1, hy1z2, hy1z3, hz12, hz13, hz23, _hxy_na, hx1_adj_y1, hx_eq, hy_eq⟩ :=
    sqsrGradeThree_four_decomp hG
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  let Z : Finset V := {z1, z2, z3}
  have hR_card : R.card = 7 := by
    simp only [R]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxx1, hxy1, hxz1, hxz2, hxz3]),
      Finset.card_insert_of_notMem (by simp [hyx1, hyy1, hyz1, hyz2, hyz3]),
      Finset.card_insert_of_notMem (by simp [hx1y1, hx1z1, hx1z2, hx1z3]),
      Finset.card_insert_of_notMem (by simp [hy1z1, hy1z2, hy1z3]),
      Finset.card_insert_of_notMem (by simp [hz12, hz13]),
      Finset.card_insert_of_notMem (by simp [hz23]), Finset.card_singleton]
  have hH_card : H.card = n - 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
      hG.isQSRWith.card_eq, hR_card]
  have hZ_card : Z.card = 3 := by
    simp only [Z]
    rw [Finset.card_insert_of_notMem (by simp [hz12, hz13]),
      Finset.card_insert_of_notMem (by simp [hz23]), Finset.card_singleton]
  have hH_ge_1_Z : ∀ h ∈ H, 1 ≤ (G.neighborFinset h ∩ Z).card := by
    intro h hh
    have hdisj := sqsrGradeThree_four_degZ_ge_one hG hx_eq hy_eq hx1_adj_y1
      (Finset.mem_sdiff.mp hh).2
    refine Nat.succ_le_iff.mpr (Finset.card_pos.mpr ?_)
    rcases hdisj with hz | hz | hz
    · exact ⟨z1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G h z1).mpr hz, by simp [Z]⟩⟩
    · exact ⟨z2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G h z2).mpr hz, by simp [Z]⟩⟩
    · exact ⟨z3, Finset.mem_inter.mpr ⟨(mem_neighborFinset G h z3).mpr hz, by simp [Z]⟩⟩
  have hZ_deg_H : ∀ z ∈ Z, (G.neighborFinset z ∩ H).card = 2 := fun z hz ↦
    sqsrGradeThree_four_z_deg_H hG hxy hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3 hx_eq hy_eq hz
  have hHZ_sum : ∑ h ∈ H, (G.neighborFinset h ∩ Z).card = 6 := by
    rw [sum_card_neighborFinset_inter_eq G H Z]
    calc ∑ z ∈ Z, (G.neighborFinset z ∩ H).card
        = ∑ _z ∈ Z, 2 := Finset.sum_congr rfl hZ_deg_H
      _ = Z.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 := by rw [hZ_card]
  have hH_le_6 : H.card ≤ 6 := by
    calc H.card = ∑ _h ∈ H, 1 := by simp
      _ ≤ ∑ h ∈ H, (G.neighborFinset h ∩ Z).card := Finset.sum_le_sum hH_ge_1_Z
      _ = 6 := hHZ_sum
  have hn_eq_13 : n = 13 := by omega
  subst hn_eq_13
  have hH_card6 : H.card = 6 := by omega
  have hdegZ_eq_1 : ∀ h ∈ H, (G.neighborFinset h ∩ Z).card = 1 := by
    intro h hh
    by_contra hne1
    have hgt1 : 2 ≤ (G.neighborFinset h ∩ Z).card := by have := hH_ge_1_Z h hh; omega
    have hlt : ∑ _w ∈ H, 1 < ∑ w ∈ H, (G.neighborFinset w ∩ Z).card :=
      Finset.sum_lt_sum hH_ge_1_Z ⟨h, hh, hgt1⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
  obtain ⟨z1', z1'', hz1_ne, hz1_H⟩ := Finset.card_eq_two.mp (hZ_deg_H z1 (by simp [Z]))
  obtain ⟨z2', z2'', _hz2_ne, hz2_H⟩ := Finset.card_eq_two.mp (hZ_deg_H z2 (by simp [Z]))
  obtain ⟨z3', z3'', _hz3_ne, hz3_H⟩ := Finset.card_eq_two.mp (hZ_deg_H z3 (by simp [Z]))
  have hz1'_in : z1' ∈ G.neighborFinset z1 ∩ H := hz1_H ▸ Finset.mem_insert_self _ _
  have h12 : G.Adj z1' z2' ∨ G.Adj z1' z2'' :=
    four_pair_H_adj hG hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3 hx_eq hy_eq hdegZ_eq_1
      (Finset.mem_insert_self z1 {z2, z3})
      (Finset.mem_insert_of_mem (Finset.mem_insert_self z2 {z3}))
      hz12 hz2_H hz1'_in
  have h13 : G.Adj z1' z3' ∨ G.Adj z1' z3'' :=
    four_pair_H_adj hG hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3 hx_eq hy_eq hdegZ_eq_1
      (Finset.mem_insert_self z1 {z2, z3})
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z3)))
      hz13 hz3_H hz1'_in
  rcases h12 with h12a | h12b <;> rcases h13 with h13a | h13b
  · exact four_thirteen_c6_contra hG hxy1 hyx1 hx1y1 hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
      hz12 hz13 hz23 hx1_adj_y1 hx_eq hy_eq hH_card6 hZ_deg_H hdegZ_eq_1 hz1_ne hz1_H
      hz2_H hz3_H h12a h13a
  · exact four_thirteen_c6_contra hG hxy1 hyx1 hx1y1 hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
      hz12 hz13 hz23 hx1_adj_y1 hx_eq hy_eq hH_card6 hZ_deg_H hdegZ_eq_1 hz1_ne hz1_H
      hz2_H (by rw [hz3_H, Finset.pair_comm]) h12a h13b
  · exact four_thirteen_c6_contra hG hxy1 hyx1 hx1y1 hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
      hz12 hz13 hz23 hx1_adj_y1 hx_eq hy_eq hH_card6 hZ_deg_H hdegZ_eq_1 hz1_ne hz1_H
      (by rw [hz2_H, Finset.pair_comm]) hz3_H h12b h13a
  · exact four_thirteen_c6_contra hG hxy1 hyx1 hx1y1 hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
      hz12 hz13 hz23 hx1_adj_y1 hx_eq hy_eq hH_card6 hZ_deg_H hdegZ_eq_1 hz1_ne hz1_H
      (by rw [hz2_H, Finset.pair_comm]) (by rw [hz3_H, Finset.pair_comm]) h12b h13b

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `n ≤ k ^ 2 - 4`. -/
theorem sqsrGradeThree_le_sq_sub_four
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    n ≤ k ^ 2 - 4 := by
  by_contra hgt
  have hlo : k ^ 2 - 4 ≤ n := by omega
  have hhi : n ≤ k ^ 2 + 1 := by
    obtain ⟨u⟩ := sqsrGradeThree_nonempty hG
    let _ : Nonempty V := ⟨u⟩
    exact hG.isQSRWith.card_le_sq_add_one (fun i ↦ by fin_cases i <;> simp <;> omega)
  have hk4 : k = 4 := sqsrGradeThree_eq_four_of_upper_band hG hk hlo hhi
  subst hk4
  have hle12 := sqsrGradeThree_le_sub_four_of_eq_four hG
  omega

end UpperFour

end Papers.arxiv_2105_11787
