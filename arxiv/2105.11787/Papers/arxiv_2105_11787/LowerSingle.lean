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

/-!
# Common-Singleton `G₁` Identification (``) (`arXiv:2105.11787v1`)

Formalizes Lemma 10 (``: `sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton`) from
Subsection 3.2 (``) of Sriwongsa and Kaemawichanurat (*Quasi-strongly regular graphs of
grade three with diameter two*, `SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton`: existence of
  distinct
  `x, y ∈ N(u)` with `N(x) ∩ N(y) = {u}` in an `SQSR(11, 4, 0; 3, 2, 1)` graph implies
  `Nonempty (G ≃g sqsrG1)`.

## Source correspondence

From `SQSR.tex` (Subsection 3.2, ``):
- Lemma 10 (``): `sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section LowerSingle

private lemma lsingle_nodup11_get_ne {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (hij : i ≠ j) : l.get i ≠ l.get j :=
  fun heq ↦ hij ((List.nodup_iff_injective_get.mp hnd) heq)

private lemma lsingle_nodup11_ne {V : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10].Nodup)
    {i j : Fin 11} (hij : i ≠ j) :
    (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] i) ≠
      (![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] j) := by
  intro heq
  apply lsingle_nodup11_get_ne hnd (show (⟨i.1, i.2⟩ : Fin 11) ≠ ⟨j.1, j.2⟩ from hij)
  fin_cases i <;> fin_cases j <;> exact heq

variable {V : Type*} [Fintype V]

private lemma lsingle_nadj_of_nmem {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : V} {S : Finset V} (hEq : G.neighborFinset p = S) (hq : q ∉ S) : ¬ G.Adj q p := by
  intro hadj
  classical
  have hmem : q ∈ G.neighborFinset p := (mem_neighborFinset G p q).mpr hadj.symm
  rw [hEq] at hmem
  exact hq hmem

private lemma lsingle_nodup11_univ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : V}
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10].Nodup) :
    Finset.univ = ({v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10} : Finset V) := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [hG.isQSRWith.card_eq]
  have hlen : ([v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] : List V).length = 11 := rfl
  rw [← List.toFinset_card_of_nodup hnd] at hlen
  simpa [List.toFinset_cons] using hlen

private lemma lsingle_neighbor_eq_four [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4)) {p q0 q1 q2 q3 : V}
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ q3)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hq0 : G.Adj p q0) (hq1 : G.Adj p q1) (hq2 : G.Adj p q2) (hq3 : G.Adj p q3) :
    G.neighborFinset p = {q0, q1, q2, q3} := by
  have hsub : ({q0, q1, q2, q3} : Finset V) ⊆ G.neighborFinset p := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h <;> rw [h]
    exacts [(mem_neighborFinset G p q0).mpr hq0, (mem_neighborFinset G p q1).mpr hq1,
      (mem_neighborFinset G p q2).mpr hq2, (mem_neighborFinset G p q3).mpr hq3]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hG.isQSRWith.card_neighborFinset_eq p,
    Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma lsingle_adj_of_subset_four [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4)) {p q0 q1 q2 q3 : V}
    (hsub : G.neighborFinset p ⊆ {q0, q1, q2, q3}) : G.Adj p q3 := by
  by_contra hnq3
  have hsub3 : G.neighborFinset p ⊆ {q0, q1, q2} := by
    intro v hv
    have hv4 := hsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
    rcases hv4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hv; exact (hnq3 ((mem_neighborFinset G p q3).mp hv)).elim
  have hle3 := (Finset.card_le_card hsub3).trans Finset.card_le_three
  rw [hG.isQSRWith.card_neighborFinset_eq p] at hle3
  omega

private lemma lsingle_build_sqsrG1_iso {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y z w x1 x2 x3 y1 y2 y3 : V}
    (hnd : [u, x, z, w, y, x1, x2, y1, y2, x3, y3].Nodup)
    (hux : G.Adj u x) (huz : G.Adj u z) (huw : G.Adj u w) (huy : G.Adj u y)
    (hxx1 : G.Adj x x1) (hxx2 : G.Adj x x2) (hxx3 : G.Adj x x3)
    (hyy1 : G.Adj y y1) (hyy2 : G.Adj y y2) (hyy3 : G.Adj y y3)
    (hzx1 : G.Adj z x1) (hzx2 : G.Adj z x2) (hzy1 : G.Adj z y1)
    (hwx1 : G.Adj w x1) (hwy1 : G.Adj w y1) (hwy3 : G.Adj w y3)
    (hx1y2 : G.Adj x1 y2)
    (hx2y2 : G.Adj x2 y2) (hx2y3 : G.Adj x2 y3)
    (hx3y1 : G.Adj x3 y1) (hx3y2 : G.Adj x3 y2) (hx3y3 : G.Adj x3 y3) :
    Nonempty (G ≃g sqsrG1) := by
  classical
  have hV_univ := lsingle_nodup11_univ hG hnd
  have hne : ∀ {i j : Fin 11}, i ≠ j →
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] i) ≠
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] j) := fun hij ↦ lsingle_nodup11_ne hnd hij
  let f : Fin 11 → V := ![u, x, z, w, y, x1, x2, y1, y2, x3, y3]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne_ij; exact hne hne_ij hij
  have hf_surj : Function.Surjective f := fun v ↦ by
    have hv : v ∈ ({u, x, z, w, y, x1, x2, y1, y2, x3, y3} : Finset V) :=
      hV_univ ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩,
      ⟨6, h.symm⟩, ⟨7, h.symm⟩, ⟨8, h.symm⟩, ⟨9, h.symm⟩, ⟨10, h.symm⟩]
  let e : Fin 11 ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmap : ∀ i j : Fin 11, sqsrG1.Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      try exact absurd hij (sqsrG1_not_adj_of_decide rfl)
    all_goals dsimp [f]
    all_goals first
      | exact hux | exact hux.symm | exact huz | exact huz.symm
      | exact huw | exact huw.symm | exact huy | exact huy.symm
      | exact hxx1 | exact hxx1.symm | exact hxx2 | exact hxx2.symm
      | exact hxx3 | exact hxx3.symm | exact hyy1 | exact hyy1.symm
      | exact hyy2 | exact hyy2.symm | exact hyy3 | exact hyy3.symm
      | exact hzx1 | exact hzx1.symm | exact hzx2 | exact hzx2.symm
      | exact hzy1 | exact hzy1.symm | exact hwx1 | exact hwx1.symm
      | exact hwy1 | exact hwy1.symm | exact hwy3 | exact hwy3.symm
      | exact hx1y2 | exact hx1y2.symm | exact hx2y2 | exact hx2y2.symm
      | exact hx2y3 | exact hx2y3.symm | exact hx3y1 | exact hx3y1.symm
      | exact hx3y2 | exact hx3y2.symm | exact hx3y3 | exact hx3y3.symm
  have hmap_iff : ∀ i j : Fin 11, sqsrG1.Adj i j ↔ G.Adj (f i) (f j) := by
    intro i j
    refine ⟨hmap i j, fun hadj ↦ ?_⟩
    by_contra hna
    have hsub_nbr : Finset.image f (sqsrG1.neighborFinset i) ⊆ G.neighborFinset (f i) := by
      intro w' hw'
      rcases Finset.mem_image.mp hw' with ⟨r, hr, rfl⟩
      exact (mem_neighborFinset G (f i) (f r)).mpr
        (hmap i r ((mem_neighborFinset sqsrG1 i r).mp hr))
    have hcard_eq : (Finset.image f (sqsrG1.neighborFinset i)).card =
        (G.neighborFinset (f i)).card := by
      rw [Finset.card_image_of_injective _ hf_inj,
        isSQSRWith_sqsrG1.isQSRWith.card_neighborFinset_eq i,
        hG.isQSRWith.card_neighborFinset_eq (f i)]
    have heq_nbr := Finset.eq_of_subset_of_card_le hsub_nbr hcard_eq.ge
    have hfj_in : f j ∈ G.neighborFinset (f i) := (mem_neighborFinset G (f i) (f j)).mpr hadj
    rw [← heq_nbr, Finset.mem_image] at hfj_in
    rcases hfj_in with ⟨j', hj', hjj'⟩
    have heq_j := hf_inj hjj'
    subst heq_j
    exact hna ((mem_neighborFinset sqsrG1 i j').mp hj')
  exact ⟨({ toEquiv := e, map_rel_iff' := fun {i j} ↦ (hmap_iff i j).symm } : sqsrG1 ≃g G).symm⟩

private lemma lsingle_finish_y2 {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y z w x1 x2 x3 y1 b2 b3 : V}
    (hnd' : [u, x, z, w, y, x1, x2, y1, b2, x3, b3].Nodup)
    (hu_eq : G.neighborFinset u = {x, y, z, w})
    (hx_eq : G.neighborFinset x = {u, x1, x2, x3})
    (hz_eq : G.neighborFinset z = {u, x1, x2, y1})
    (hy_eq' : G.neighborFinset y = {u, y1, b2, b3})
    (hux : G.Adj u x) (huz : G.Adj u z) (huw : G.Adj u w) (huy : G.Adj u y)
    (hxx1 : G.Adj x x1) (hxx2 : G.Adj x x2) (hxx3 : G.Adj x x3)
    (hyy1 : G.Adj y y1) (hyb2 : G.Adj y b2) (hyb3 : G.Adj y b3)
    (hzx1 : G.Adj z x1) (hzx2 : G.Adj z x2) (hzy1 : G.Adj z y1)
    (hwx1 : G.Adj w x1)
    (hx1_nx3 : ¬ G.Adj x1 x3) (hx1_ny1 : ¬ G.Adj x1 y1)
    (hx2_nx3 : ¬ G.Adj x2 x3) (hx2_ny1 : ¬ G.Adj x2 y1)
    (hx2b2 : G.Adj x2 b2) (hx2b3 : G.Adj x2 b3) (hx1b2 : G.Adj x1 b2) :
    Nonempty (G ≃g sqsrG1) := by
  have hne' : ∀ {i j : Fin 11}, i ≠ j →
      (![u, x, z, w, y, x1, x2, y1, b2, x3, b3] i) ≠
      (![u, x, z, w, y, x1, x2, y1, b2, x3, b3] j) := fun hij ↦ lsingle_nodup11_ne hnd' hij
  have h05 : u ≠ x1 := hne' (by decide : (0 : Fin 11) ≠ 5)
  have h09 : u ≠ x3 := hne' (by decide : (0 : Fin 11) ≠ 9)
  have h13 : x ≠ w := hne' (by decide : (1 : Fin 11) ≠ 3)
  have h23 : z ≠ w := hne' (by decide : (2 : Fin 11) ≠ 3)
  have h59 : x1 ≠ x3 := hne' (by decide : (5 : Fin 11) ≠ 9)
  have h69 : x2 ≠ x3 := hne' (by decide : (6 : Fin 11) ≠ 9)
  have h78 : y1 ≠ b2 := hne' (by decide : (7 : Fin 11) ≠ 8)
  have h7a : y1 ≠ b3 := hne' (by decide : (7 : Fin 11) ≠ 10)
  have h8a : b2 ≠ b3 := hne' (by decide : (8 : Fin 11) ≠ 10)
  have ha1 : b3 ≠ x := hne' (by decide : (10 : Fin 11) ≠ 1)
  have ha2 : b3 ≠ z := hne' (by decide : (10 : Fin 11) ≠ 2)
  have ha3 : b3 ≠ w := hne' (by decide : (10 : Fin 11) ≠ 3)
  have ha0 : b3 ≠ u := hne' (by decide : (10 : Fin 11) ≠ 0)
  have ha5 : b3 ≠ x1 := hne' (by decide : (10 : Fin 11) ≠ 5)
  have ha6 : b3 ≠ x2 := hne' (by decide : (10 : Fin 11) ≠ 6)
  have ha9 : b3 ≠ x3 := hne' (by decide : (10 : Fin 11) ≠ 9)
  have h71 : y1 ≠ x := hne' (by decide : (7 : Fin 11) ≠ 1)
  have h74 : y1 ≠ y := hne' (by decide : (7 : Fin 11) ≠ 4)
  have h72 : y1 ≠ z := hne' (by decide : (7 : Fin 11) ≠ 2)
  have h73 : y1 ≠ w := hne' (by decide : (7 : Fin 11) ≠ 3)
  have h70 : y1 ≠ u := hne' (by decide : (7 : Fin 11) ≠ 0)
  have h75 : y1 ≠ x1 := hne' (by decide : (7 : Fin 11) ≠ 5)
  have h76 : y1 ≠ x2 := hne' (by decide : (7 : Fin 11) ≠ 6)
  have h79 : y1 ≠ x3 := hne' (by decide : (7 : Fin 11) ≠ 9)
  have hx1_eq' : G.neighborFinset x1 = {x, z, w, b2} :=
    lsingle_neighbor_eq_four hG
      (hne' (by decide : (1 : Fin 11) ≠ 2)) h13 (hne' (by decide : (1 : Fin 11) ≠ 8))
      h23 (hne' (by decide : (2 : Fin 11) ≠ 8)) (hne' (by decide : (3 : Fin 11) ≠ 8))
      hxx1.symm hzx1.symm hwx1.symm hx1b2
  have hx1_nb3 : ¬ G.Adj x1 b3 :=
    fun h ↦ lsingle_nadj_of_nmem hx1_eq' (by simp [ha1, ha2, ha3, h8a.symm]) h.symm
  have hwb3 : G.Adj w b3 := by
    obtain ⟨v, hvx1, hvb3⟩ := sqsrGradeThree_four_exists_commonNeighbor hG ha5.symm hx1_nb3
    have hv_in : v ∈ G.neighborFinset x1 := (mem_neighborFinset G x1 v).mpr hvx1
    rw [hx1_eq'] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with h | h | h | h <;> rw [h] at hvb3
    exacts [(lsingle_nadj_of_nmem hx_eq (by simp [ha0, ha5, ha6, ha9]) hvb3).elim,
      (lsingle_nadj_of_nmem hz_eq (by simp [ha0, ha5, ha6, h7a.symm]) hvb3).elim,
      hvb3.symm,
      (sqsrGradeThree_nadj_of_commonNeighbor hG hyb2.symm hyb3.symm hvb3.symm).elim]
  have hy1_sub : G.neighborFinset y1 ⊆ {y, z, x3, w} := by
    intro v hv
    have hadj := (mem_neighborFinset G y1 v).mp hv
    have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, b2, x3, b3} : Finset V) :=
      lsingle_nodup11_univ hG hnd' ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
    rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(lsingle_nadj_of_nmem hu_eq (by simp [h71, h74, h72, h73]) hadj).elim,
      (lsingle_nadj_of_nmem hx_eq (by simp [h70, h75, h76, h79]) hadj).elim,
      Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inl h,
      (hx1_ny1 hadj.symm).elim, (hx2_ny1 hadj.symm).elim,
      (G.loopless.irrefl y1 hadj).elim,
      (sqsrGradeThree_nadj_of_commonNeighbor hG hyy1.symm hyb2.symm hadj).elim,
      Or.inr (Or.inr (Or.inl h)),
      (sqsrGradeThree_nadj_of_commonNeighbor hG hyy1.symm hyb3.symm hadj).elim]
  have hy1_nw : G.Adj y1 w := lsingle_adj_of_subset_four hG hy1_sub
  have hy1_nx3 : G.Adj y1 x3 := lsingle_adj_of_subset_four hG fun v hv ↦ by
    have hv4 := hy1_sub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
    rcases hv4 with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
  have h07 : u ≠ y1 := hne' (by decide : (0 : Fin 11) ≠ 7)
  have h0a : u ≠ b3 := hne' (by decide : (0 : Fin 11) ≠ 10)
  have h17 : x ≠ y1 := hne' (by decide : (1 : Fin 11) ≠ 7)
  have h18 : x ≠ b2 := hne' (by decide : (1 : Fin 11) ≠ 8)
  have h1a : x ≠ b3 := hne' (by decide : (1 : Fin 11) ≠ 10)
  have h57 : x1 ≠ y1 := hne' (by decide : (5 : Fin 11) ≠ 7)
  have h5a : x1 ≠ b3 := hne' (by decide : (5 : Fin 11) ≠ 10)
  have h91 : x3 ≠ x := hne' (by decide : (9 : Fin 11) ≠ 1)
  have h92 : x3 ≠ z := hne' (by decide : (9 : Fin 11) ≠ 2)
  have h93 : x3 ≠ w := hne' (by decide : (9 : Fin 11) ≠ 3)
  have h94 : x3 ≠ y := hne' (by decide : (9 : Fin 11) ≠ 4)
  have h97 : x3 ≠ y1 := hne' (by decide : (9 : Fin 11) ≠ 7)
  have h98 : x3 ≠ b2 := hne' (by decide : (9 : Fin 11) ≠ 8)
  have h9a : x3 ≠ b3 := hne' (by decide : (9 : Fin 11) ≠ 10)
  have hw_eq' : G.neighborFinset w = {u, x1, y1, b3} :=
    lsingle_neighbor_eq_four hG h05 h07 h0a h57 h5a h7a huw.symm hwx1 hy1_nw.symm hwb3
  have hx3_sub : G.neighborFinset x3 ⊆ {x, y1, b2, b3} := by
    intro v hv
    have hadj := (mem_neighborFinset G x3 v).mp hv
    have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, b2, x3, b3} : Finset V) :=
      lsingle_nodup11_univ hG hnd' ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
    rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(lsingle_nadj_of_nmem hu_eq (by simp [h91, h94, h92, h93]) hadj).elim,
      Or.inl h,
      (lsingle_nadj_of_nmem hz_eq (by simp [h09.symm, h59.symm, h69.symm, h97]) hadj).elim,
      (lsingle_nadj_of_nmem hw_eq' (by simp [h09.symm, h59.symm, h97, h9a]) hadj).elim,
      (lsingle_nadj_of_nmem hy_eq' (by simp [h09.symm, h97, h98, h9a]) hadj).elim,
      (hx1_nx3 hadj.symm).elim, (hx2_nx3 hadj.symm).elim,
      Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      (G.loopless.irrefl x3 hadj).elim, Or.inr (Or.inr (Or.inr h))]
  have hx3_eq' : G.neighborFinset x3 = {x, y1, b2, b3} :=
    Finset.eq_of_subset_of_card_le hx3_sub (by
      rw [hG.isQSRWith.card_neighborFinset_eq x3,
        Finset.card_insert_of_notMem (by simp [h17, h18, h1a]),
        Finset.card_insert_of_notMem (by simp [h78, h7a]),
        Finset.card_insert_of_notMem (by simp [h8a]), Finset.card_singleton])
  have hx3b2 : G.Adj x3 b2 := (mem_neighborFinset G x3 b2).mp (by rw [hx3_eq']; simp)
  have hx3b3 : G.Adj x3 b3 := (mem_neighborFinset G x3 b3).mp (by rw [hx3_eq']; simp)
  exact lsingle_build_sqsrG1_iso hG hnd' hux huz huw huy hxx1 hxx2 hxx3 hyy1
    hyb2 hyb3 hzx1 hzx2 hzy1 hwx1 hy1_nw.symm hwb3 hx1b2 hx2b2 hx2b3 hy1_nx3.symm hx3b2 hx3b3

private lemma lsingle_x2w_contra {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y z w x1 x2 x3 y1 y2 y3 : V}
    (hnd : [u, x, z, w, y, x1, x2, y1, y2, x3, y3].Nodup)
    (hu_eq : G.neighborFinset u = {x, y, z, w})
    (hxx1 : G.Adj x x1) (hxx2 : G.Adj x x2)
    (hyy1 : G.Adj y y1) (hyy2 : G.Adj y y2) (hyy3 : G.Adj y y3)
    (hzx1 : G.Adj z x1) (hzx2 : G.Adj z x2)
    (hwx1 : G.Adj w x1) (hx2w : G.Adj x2 w)
    (hx1_nx2 : ¬ G.Adj x1 x2)
    (hx1_sub : G.neighborFinset x1 ⊆ {x, z, w, y2, y3}) :
    False := by
  have hne : ∀ {i j : Fin 11}, i ≠ j →
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] i) ≠
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] j) := fun hij ↦ lsingle_nodup11_ne hnd hij
  have hn12 : x ≠ z := hne (by decide : (1 : Fin 11) ≠ 2)
  have hn13 : x ≠ w := hne (by decide : (1 : Fin 11) ≠ 3)
  have hn23 : z ≠ w := hne (by decide : (2 : Fin 11) ≠ 3)
  have hsub3 : ({x, z, w} : Finset V) ⊆ G.neighborFinset x1 ∩ G.neighborFinset x2 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h <;> rw [h]
    exacts [Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 x).mpr hxx1.symm,
        (mem_neighborFinset G x2 x).mpr hxx2.symm⟩,
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 z).mpr hzx1.symm,
        (mem_neighborFinset G x2 z).mpr hzx2.symm⟩,
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 w).mpr hwx1.symm,
        (mem_neighborFinset G x2 w).mpr hx2w⟩]
  have hcard_x1x2_le3 : (G.neighborFinset x1 ∩ G.neighborFinset x2).card ≤ 3 := by
    rw [G.card_neighborFinset_inter_eq_card_commonNeighbors x1 x2]
    have hn56 : x1 ≠ x2 := hne (by decide : (5 : Fin 11) ≠ 6)
    obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hn56 hx1_nx2
    rw [hidx]; exact sqsrGradeThreeTuple_le 4 idx
  have hxzw_eq : G.neighborFinset x1 ∩ G.neighborFinset x2 = {x, z, w} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by
      rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]),
        Finset.card_insert_of_notMem (by simp [hn23]),
        Finset.card_singleton]
      exact hcard_x1x2_le3)).symm
  have hx1_rem : G.Adj x1 y2 ∨ G.Adj x1 y3 := by
    by_contra hnone; push Not at hnone
    have hsub3' : G.neighborFinset x1 ⊆ {x, z, w} := by
      intro v hv
      have hv5 := hx1_sub hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv5 ⊢
      rcases hv5 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hv; exact (hnone.1 ((mem_neighborFinset G x1 y2).mp hv)).elim
      · rw [h] at hv; exact (hnone.2 ((mem_neighborFinset G x1 y3).mp hv)).elim
    have hle3 := (Finset.card_le_card hsub3').trans Finset.card_le_three
    rw [hG.isQSRWith.card_neighborFinset_eq x1] at hle3; omega
  have hcontra_pair : ∀ {b2 b3 : V},
      [u, x, z, w, y, x1, x2, y1, b2, x3, b3].Nodup →
      G.Adj y b2 → G.Adj y b3 → G.Adj x1 b2 → False := by
    intro b2 b3 hnd' hyb2 hyb3 hx1b2
    have hV_univ' := lsingle_nodup11_univ hG hnd'
    have hne' : ∀ {i j : Fin 11}, i ≠ j →
        (![u, x, z, w, y, x1, x2, y1, b2, x3, b3] i) ≠
        (![u, x, z, w, y, x1, x2, y1, b2, x3, b3] j) := fun hij ↦ lsingle_nodup11_ne hnd' hij
    have h81 : b2 ≠ x := hne' (by decide : (8 : Fin 11) ≠ 1)
    have h84 : b2 ≠ y := hne' (by decide : (8 : Fin 11) ≠ 4)
    have h82 : b2 ≠ z := hne' (by decide : (8 : Fin 11) ≠ 2)
    have h83 : b2 ≠ w := hne' (by decide : (8 : Fin 11) ≠ 3)
    have hb2_nx2 : ¬ G.Adj b2 x2 := fun hadj ↦ by
      have hm : b2 ∈ G.neighborFinset x1 ∩ G.neighborFinset x2 :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 b2).mpr hx1b2,
          (mem_neighborFinset G x2 b2).mpr hadj.symm⟩
      rw [hxzw_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      exacts [h81 h, h82 h, h83 h]
    have hb2_sub : G.neighborFinset b2 ⊆ {y, x1, x3} := by
      intro v hv
      have hadj := (mem_neighborFinset G b2 v).mp hv
      have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, b2, x3, b3} : Finset V) :=
        hV_univ' ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
      rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
      exacts [(lsingle_nadj_of_nmem hu_eq (by simp [h81, h84, h82, h83]) hadj).elim,
        (sqsrGradeThree_nadj_of_commonNeighbor hG hx1b2.symm hxx1 hadj).elim,
        (sqsrGradeThree_nadj_of_commonNeighbor hG hx1b2.symm hzx1 hadj).elim,
        (sqsrGradeThree_nadj_of_commonNeighbor hG hx1b2.symm hwx1 hadj).elim,
        Or.inl h, Or.inr (Or.inl h), (hb2_nx2 hadj).elim,
        (sqsrGradeThree_nadj_of_commonNeighbor hG hyb2.symm hyy1.symm hadj).elim,
        (G.loopless.irrefl b2 hadj).elim, Or.inr (Or.inr h),
        (sqsrGradeThree_nadj_of_commonNeighbor hG hyb2.symm hyb3.symm hadj).elim]
    have hle3 := (Finset.card_le_card hb2_sub).trans Finset.card_le_three
    rw [hG.isQSRWith.card_neighborFinset_eq b2] at hle3; omega
  have hnd_swap : [u, x, z, w, y, x1, x2, y1, y3, x3, y2].Nodup := by
    refine (List.Perm.nodup_iff ?_).mp hnd
    refine List.Perm.cons u (List.Perm.cons x (List.Perm.cons z (List.Perm.cons w
      (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons x2 (List.Perm.cons y1 ?_)))))))
    exact (List.Perm.swap x3 y2 _).trans
      ((List.Perm.cons x3 (List.Perm.swap y3 y2 _)).trans (List.Perm.swap y3 x3 _))
  rcases hx1_rem with hx1y2 | hx1y3
  · exact hcontra_pair hnd hyy2 hyy3 hx1y2
  · exact hcontra_pair hnd_swap hyy3 hyy2 hx1y3

private lemma lsingle_b2_core {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y z w x1 x2 x3 y1 y2 y3 : V}
    (hnd : [u, x, z, w, y, x1, x2, y1, y2, x3, y3].Nodup)
    (hu_eq : G.neighborFinset u = {x, y, z, w})
    (hx_eq : G.neighborFinset x = {u, x1, x2, x3})
    (hy_eq : G.neighborFinset y = {u, y1, y2, y3})
    (hzx1 : G.Adj z x1) (hzx2 : G.Adj z x2) (hzy1 : G.Adj z y1)
    (hwx1 : G.Adj w x1) :
    Nonempty (G ≃g sqsrG1) := by
  have hV_univ := lsingle_nodup11_univ hG hnd
  have hne : ∀ {i j : Fin 11}, i ≠ j →
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] i) ≠
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] j) := fun hij ↦ lsingle_nodup11_ne hnd hij
  have hux : G.Adj u x := (mem_neighborFinset G u x).mp (by rw [hu_eq]; simp)
  have huy : G.Adj u y := (mem_neighborFinset G u y).mp (by rw [hu_eq]; simp)
  have huz : G.Adj u z := (mem_neighborFinset G u z).mp (by rw [hu_eq]; simp)
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp (by rw [hu_eq]; simp)
  have hxx1 : G.Adj x x1 := (mem_neighborFinset G x x1).mp (by rw [hx_eq]; simp)
  have hxx2 : G.Adj x x2 := (mem_neighborFinset G x x2).mp (by rw [hx_eq]; simp)
  have hxx3 : G.Adj x x3 := (mem_neighborFinset G x x3).mp (by rw [hx_eq]; simp)
  have hyy1 : G.Adj y y1 := (mem_neighborFinset G y y1).mp (by rw [hy_eq]; simp)
  have hyy2 : G.Adj y y2 := (mem_neighborFinset G y y2).mp (by rw [hy_eq]; simp)
  have hyy3 : G.Adj y y3 := (mem_neighborFinset G y y3).mp (by rw [hy_eq]; simp)
  have hz_eq : G.neighborFinset z = {u, x1, x2, y1} :=
    lsingle_neighbor_eq_four hG
      (hne (by decide : (0 : Fin 11) ≠ 5)) (hne (by decide : (0 : Fin 11) ≠ 6))
      (hne (by decide : (0 : Fin 11) ≠ 7)) (hne (by decide : (5 : Fin 11) ≠ 6))
      (hne (by decide : (5 : Fin 11) ≠ 7)) (hne (by decide : (6 : Fin 11) ≠ 7))
      huz.symm hzx1 hzx2 hzy1
  have hn51 : x1 ≠ x := hne (by decide : (5 : Fin 11) ≠ 1)
  have hn54 : x1 ≠ y := hne (by decide : (5 : Fin 11) ≠ 4)
  have hn52 : x1 ≠ z := hne (by decide : (5 : Fin 11) ≠ 2)
  have hn53 : x1 ≠ w := hne (by decide : (5 : Fin 11) ≠ 3)
  have hn50 : x1 ≠ u := hne (by decide : (5 : Fin 11) ≠ 0)
  have hn57 : x1 ≠ y1 := hne (by decide : (5 : Fin 11) ≠ 7)
  have hn58 : x1 ≠ y2 := hne (by decide : (5 : Fin 11) ≠ 8)
  have hn5a : x1 ≠ y3 := hne (by decide : (5 : Fin 11) ≠ 10)
  have hn61 : x2 ≠ x := hne (by decide : (6 : Fin 11) ≠ 1)
  have hn64 : x2 ≠ y := hne (by decide : (6 : Fin 11) ≠ 4)
  have hn62 : x2 ≠ z := hne (by decide : (6 : Fin 11) ≠ 2)
  have hn63 : x2 ≠ w := hne (by decide : (6 : Fin 11) ≠ 3)
  have hn60 : x2 ≠ u := hne (by decide : (6 : Fin 11) ≠ 0)
  have hn67 : x2 ≠ y1 := hne (by decide : (6 : Fin 11) ≠ 7)
  have hn68 : x2 ≠ y2 := hne (by decide : (6 : Fin 11) ≠ 8)
  have hn6a : x2 ≠ y3 := hne (by decide : (6 : Fin 11) ≠ 10)
  have hn12 : x ≠ z := hne (by decide : (1 : Fin 11) ≠ 2)
  have hn18 : x ≠ y2 := hne (by decide : (1 : Fin 11) ≠ 8)
  have hn1a : x ≠ y3 := hne (by decide : (1 : Fin 11) ≠ 10)
  have hn28 : z ≠ y2 := hne (by decide : (2 : Fin 11) ≠ 8)
  have hn2a : z ≠ y3 := hne (by decide : (2 : Fin 11) ≠ 10)
  have hn8a : y2 ≠ y3 := hne (by decide : (8 : Fin 11) ≠ 10)
  have hx1_nx2 : ¬ G.Adj x1 x2 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx1.symm hxx2.symm
  have hx1_nx3 : ¬ G.Adj x1 x3 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx1.symm hxx3.symm
  have hx1_ny1 : ¬ G.Adj x1 y1 := sqsrGradeThree_nadj_of_commonNeighbor hG hzx1.symm hzy1.symm
  have hx2_nx3 : ¬ G.Adj x2 x3 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx2.symm hxx3.symm
  have hx2_ny1 : ¬ G.Adj x2 y1 := sqsrGradeThree_nadj_of_commonNeighbor hG hzx2.symm hzy1.symm
  have hx1_sub : G.neighborFinset x1 ⊆ {x, z, w, y2, y3} := by
    intro v hv
    have hadj := (mem_neighborFinset G x1 v).mp hv
    have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, y2, x3, y3} : Finset V) :=
      hV_univ ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
    rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
    exacts [(lsingle_nadj_of_nmem hu_eq (by simp [hn51, hn54, hn52, hn53]) hadj).elim,
      Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      (lsingle_nadj_of_nmem hy_eq (by simp [hn50, hn57, hn58, hn5a]) hadj).elim,
      (G.loopless.irrefl x1 hadj).elim, (hx1_nx2 hadj).elim,
      (hx1_ny1 hadj).elim, Or.inr (Or.inr (Or.inr (Or.inl h))), (hx1_nx3 hadj).elim,
      Or.inr (Or.inr (Or.inr (Or.inr h)))]
  by_cases hx2w : G.Adj x2 w
  · exact (lsingle_x2w_contra hG hnd hu_eq hxx1 hxx2 hyy1 hyy2 hyy3 hzx1 hzx2 hwx1 hx2w
      hx1_nx2 hx1_sub).elim
  · have hx2_sub : G.neighborFinset x2 ⊆ {x, z, y2, y3} := by
      intro v hv
      have hadj := (mem_neighborFinset G x2 v).mp hv
      have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, y2, x3, y3} : Finset V) :=
        hV_univ ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
      rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
      exacts [(lsingle_nadj_of_nmem hu_eq (by simp [hn61, hn64, hn62, hn63]) hadj).elim,
        Or.inl h, Or.inr (Or.inl h), (hx2w hadj).elim,
        (lsingle_nadj_of_nmem hy_eq (by simp [hn60, hn67, hn68, hn6a]) hadj).elim,
        (hx1_nx2 hadj.symm).elim, (G.loopless.irrefl x2 hadj).elim,
        (hx2_ny1 hadj).elim, Or.inr (Or.inr (Or.inl h)), (hx2_nx3 hadj).elim,
        Or.inr (Or.inr (Or.inr h))]
    have hx2_eq : G.neighborFinset x2 = {x, z, y2, y3} :=
      Finset.eq_of_subset_of_card_le hx2_sub (by
        rw [hG.isQSRWith.card_neighborFinset_eq x2,
          Finset.card_insert_of_notMem (by simp [hn12, hn18, hn1a]),
          Finset.card_insert_of_notMem (by simp [hn28, hn2a]),
          Finset.card_insert_of_notMem (by simp [hn8a]), Finset.card_singleton])
    have hx2y2 : G.Adj x2 y2 := (mem_neighborFinset G x2 y2).mp (by rw [hx2_eq]; simp)
    have hx2y3 : G.Adj x2 y3 := (mem_neighborFinset G x2 y3).mp (by rw [hx2_eq]; simp)
    have hx1_y2_or_y3 : G.Adj x1 y2 ∨ G.Adj x1 y3 := by
      by_contra hneither; push Not at hneither
      have hsub3 : G.neighborFinset x1 ⊆ {x, z, w} := by
        intro v hv
        have hv5 := hx1_sub hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv5 ⊢
        rcases hv5 with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · rw [h] at hv; exact (hneither.1 ((mem_neighborFinset G x1 y2).mp hv)).elim
        · rw [h] at hv; exact (hneither.2 ((mem_neighborFinset G x1 y3).mp hv)).elim
      have hle3 := (Finset.card_le_card hsub3).trans Finset.card_le_three
      rw [hG.isQSRWith.card_neighborFinset_eq x1] at hle3; omega
    rcases hx1_y2_or_y3 with hx1y2 | hx1y3
    · exact lsingle_finish_y2 hG hnd hu_eq hx_eq hz_eq hy_eq hux huz huw huy hxx1 hxx2 hxx3
        hyy1 hyy2 hyy3 hzx1 hzx2 hzy1 hwx1 hx1_nx3 hx1_ny1 hx2_nx3 hx2_ny1 hx2y2 hx2y3 hx1y2
    · have hnd' : [u, x, z, w, y, x1, x2, y1, y3, x3, y2].Nodup := by
        refine (List.Perm.nodup_iff ?_).mp hnd
        refine List.Perm.cons u (List.Perm.cons x (List.Perm.cons z (List.Perm.cons w
          (List.Perm.cons y (List.Perm.cons x1 (List.Perm.cons x2 (List.Perm.cons y1 ?_)))))))
        exact (List.Perm.swap x3 y2 _).trans
          ((List.Perm.cons x3 (List.Perm.swap y3 y2 _)).trans (List.Perm.swap y3 x3 _))
      have hy_eq' : G.neighborFinset y = {u, y1, y3, y2} := by
        rw [hy_eq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
            Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))],
          by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inl h),
            Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩
      exact lsingle_finish_y2 hG hnd' hu_eq hx_eq hz_eq hy_eq' hux huz huw huy hxx1 hxx2 hxx3
        hyy1 hyy3 hyy2 hzx1 hzx2 hzy1 hwx1 hx1_nx3 hx1_ny1 hx2_nx3 hx2_ny1 hx2y3 hx2y2 hx1y3

private lemma lsingle_b2_ordered {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y z w x1 x2 x3 y1 y2 y3 : V}
    (hnd : [u, x, z, w, y, x1, x2, y1, y2, x3, y3].Nodup)
    (hu_eq : G.neighborFinset u = {x, y, z, w})
    (hx_eq : G.neighborFinset x = {u, x1, x2, x3})
    (hy_eq : G.neighborFinset y = {u, y1, y2, y3})
    (hzx1 : G.Adj z x1) (hzx2 : G.Adj z x2) (hzy1 : G.Adj z y1) :
    Nonempty (G ≃g sqsrG1) := by
  have hne : ∀ {i j : Fin 11}, i ≠ j →
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] i) ≠
      (![u, x, z, w, y, x1, x2, y1, y2, x3, y3] j) := fun hij ↦ lsingle_nodup11_ne hnd hij
  by_cases hwx1 : G.Adj w x1
  · exact lsingle_b2_core hG hnd hu_eq hx_eq hy_eq hzx1 hzx2 hzy1 hwx1
  · by_cases hwx2 : G.Adj w x2
    · have hnd' : [u, x, z, w, y, x2, x1, y1, y2, x3, y3].Nodup := by
        refine (List.Perm.nodup_iff ?_).mp hnd
        exact List.Perm.cons u (List.Perm.cons x (List.Perm.cons z (List.Perm.cons w
          (List.Perm.cons y (List.Perm.swap x2 x1 _)))))
      have hx_eq' : G.neighborFinset x = {u, x2, x1, x3} := by
        rw [hx_eq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
            Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))],
          by rintro (h | h | h | h); exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)),
            Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]⟩
      exact lsingle_b2_core hG hnd' hu_eq hx_eq' hy_eq hzx2 hzx1 hzy1 hwx2
    · exfalso
      have hV_univ := lsingle_nodup11_univ hG hnd
      have hxx1 : G.Adj x x1 := (mem_neighborFinset G x x1).mp (by rw [hx_eq]; simp)
      have hxx2 : G.Adj x x2 := (mem_neighborFinset G x x2).mp (by rw [hx_eq]; simp)
      have hxx3 : G.Adj x x3 := (mem_neighborFinset G x x3).mp (by rw [hx_eq]; simp)
      have hn51 : x1 ≠ x := hne (by decide : (5 : Fin 11) ≠ 1)
      have hn54 : x1 ≠ y := hne (by decide : (5 : Fin 11) ≠ 4)
      have hn52 : x1 ≠ z := hne (by decide : (5 : Fin 11) ≠ 2)
      have hn53 : x1 ≠ w := hne (by decide : (5 : Fin 11) ≠ 3)
      have hn50 : x1 ≠ u := hne (by decide : (5 : Fin 11) ≠ 0)
      have hn57 : x1 ≠ y1 := hne (by decide : (5 : Fin 11) ≠ 7)
      have hn58 : x1 ≠ y2 := hne (by decide : (5 : Fin 11) ≠ 8)
      have hn5a : x1 ≠ y3 := hne (by decide : (5 : Fin 11) ≠ 10)
      have hn61 : x2 ≠ x := hne (by decide : (6 : Fin 11) ≠ 1)
      have hn64 : x2 ≠ y := hne (by decide : (6 : Fin 11) ≠ 4)
      have hn62 : x2 ≠ z := hne (by decide : (6 : Fin 11) ≠ 2)
      have hn63 : x2 ≠ w := hne (by decide : (6 : Fin 11) ≠ 3)
      have hn60 : x2 ≠ u := hne (by decide : (6 : Fin 11) ≠ 0)
      have hn67 : x2 ≠ y1 := hne (by decide : (6 : Fin 11) ≠ 7)
      have hn68 : x2 ≠ y2 := hne (by decide : (6 : Fin 11) ≠ 8)
      have hn6a : x2 ≠ y3 := hne (by decide : (6 : Fin 11) ≠ 10)
      have hn12 : x ≠ z := hne (by decide : (1 : Fin 11) ≠ 2)
      have hn18 : x ≠ y2 := hne (by decide : (1 : Fin 11) ≠ 8)
      have hn1a : x ≠ y3 := hne (by decide : (1 : Fin 11) ≠ 10)
      have hn28 : z ≠ y2 := hne (by decide : (2 : Fin 11) ≠ 8)
      have hn2a : z ≠ y3 := hne (by decide : (2 : Fin 11) ≠ 10)
      have hn8a : y2 ≠ y3 := hne (by decide : (8 : Fin 11) ≠ 10)
      have hx1_nx2 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx1.symm hxx2.symm
      have hx1_nx3 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx1.symm hxx3.symm
      have hx1_ny1 := sqsrGradeThree_nadj_of_commonNeighbor hG hzx1.symm hzy1.symm
      have hx2_nx3 := sqsrGradeThree_nadj_of_commonNeighbor hG hxx2.symm hxx3.symm
      have hx2_ny1 := sqsrGradeThree_nadj_of_commonNeighbor hG hzx2.symm hzy1.symm
      have hx1_sub : G.neighborFinset x1 ⊆ {x, z, y2, y3} := by
        intro v hv
        have hadj := (mem_neighborFinset G x1 v).mp hv
        have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, y2, x3, y3} : Finset V) :=
          hV_univ ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
        rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
        exacts [(lsingle_nadj_of_nmem hu_eq (by simp [hn51, hn54, hn52, hn53]) hadj).elim,
          Or.inl h, Or.inr (Or.inl h), (hwx1 hadj.symm).elim,
          (lsingle_nadj_of_nmem hy_eq (by simp [hn50, hn57, hn58, hn5a]) hadj).elim,
          (G.loopless.irrefl x1 hadj).elim, (hx1_nx2 hadj).elim, (hx1_ny1 hadj).elim,
          Or.inr (Or.inr (Or.inl h)), (hx1_nx3 hadj).elim, Or.inr (Or.inr (Or.inr h))]
      have hx2_sub : G.neighborFinset x2 ⊆ {x, z, y2, y3} := by
        intro v hv
        have hadj := (mem_neighborFinset G x2 v).mp hv
        have hvV : v ∈ ({u, x, z, w, y, x1, x2, y1, y2, x3, y3} : Finset V) :=
          hV_univ ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvV ⊢
        rcases hvV with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hadj
        exacts [(lsingle_nadj_of_nmem hu_eq (by simp [hn61, hn64, hn62, hn63]) hadj).elim,
          Or.inl h, Or.inr (Or.inl h), (hwx2 hadj.symm).elim,
          (lsingle_nadj_of_nmem hy_eq (by simp [hn60, hn67, hn68, hn6a]) hadj).elim,
          (hx1_nx2 hadj.symm).elim, (G.loopless.irrefl x2 hadj).elim, (hx2_ny1 hadj).elim,
          Or.inr (Or.inr (Or.inl h)), (hx2_nx3 hadj).elim, Or.inr (Or.inr (Or.inr h))]
      have h4_sub : ({x, z, y2, y3} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hn12, hn18, hn1a]),
          Finset.card_insert_of_notMem (by simp [hn28, hn2a]),
          Finset.card_insert_of_notMem (by simp [hn8a]), Finset.card_singleton]
      have hx1_eq' : G.neighborFinset x1 = {x, z, y2, y3} :=
        Finset.eq_of_subset_of_card_le hx1_sub
          (by rw [hG.isQSRWith.card_neighborFinset_eq x1, h4_sub])
      have hx2_eq' : G.neighborFinset x2 = {x, z, y2, y3} :=
        Finset.eq_of_subset_of_card_le hx2_sub
          (by rw [hG.isQSRWith.card_neighborFinset_eq x2, h4_sub])
      have hcard_x1x2 : 4 ≤ Fintype.card (G.commonNeighbors x1 x2) := by
        rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors x1 x2, hx1_eq', hx2_eq',
          Finset.inter_self, h4_sub]
      have hn56 : x1 ≠ x2 := hne (by decide : (5 : Fin 11) ≠ 6)
      obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hn56 hx1_nx2
      rw [hidx] at hcard_x1x2
      have hle3 := sqsrGradeThreeTuple_le 4 idx
      omega

private lemma lsingle_b2_side {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u p q z w : V}
    (hpq : p ≠ q) (hup : G.Adj u p) (huq : G.Adj u q)
    (hu_eq : G.neighborFinset u = {p, q, z, w})
    (hzw : z ≠ w) (hzp : z ≠ p) (hzq : z ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (hpq_cn : G.neighborFinset p ∩ G.neighborFinset q = {u})
    (hz_p2 : (G.neighborFinset z ∩ (G.neighborFinset p \ {u})).card = 2)
    (hz_q1 : (G.neighborFinset z ∩ (G.neighborFinset q \ {u})).card = 1) :
    Nonempty (G ≃g sqsrG1) := by
  set Xp := G.neighborFinset p \ {u}
  set Xq := G.neighborFinset q \ {u}
  have hXp_card : Xp.card = 3 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G p u).mpr hup.symm)),
      hG.isQSRWith.card_neighborFinset_eq p, Finset.card_singleton]
  have hXq_card : Xq.card = 3 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G q u).mpr huq.symm)),
      hG.isQSRWith.card_neighborFinset_eq q, Finset.card_singleton]
  obtain ⟨x1, x2, hx12, hzp_eq⟩ := Finset.card_eq_two.mp hz_p2
  have hx1_in : x1 ∈ G.neighborFinset z ∩ Xp := hzp_eq ▸ Finset.mem_insert_self _ _
  have hx2_in : x2 ∈ G.neighborFinset z ∩ Xp :=
    hzp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨x3, hx3_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hXp_card, hz_p2] :
      (Xp \ (G.neighborFinset z ∩ Xp)).card = 1)
  have hx3_in : x3 ∈ Xp \ (G.neighborFinset z ∩ Xp) := hx3_eq ▸ Finset.mem_singleton_self x3
  obtain ⟨y1, hzq_eq⟩ := Finset.card_eq_one.mp hz_q1
  have hy1_in : y1 ∈ G.neighborFinset z ∩ Xq := hzq_eq ▸ Finset.mem_singleton_self y1
  obtain ⟨y2, y3, hy23, hy23_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hXq_card, hz_q1] :
      (Xq \ (G.neighborFinset z ∩ Xq)).card = 2)
  have hy2_in : y2 ∈ Xq \ (G.neighborFinset z ∩ Xq) := hy23_eq ▸ Finset.mem_insert_self _ _
  have hy3_in : y3 ∈ Xq \ (G.neighborFinset z ∩ Xq) :=
    hy23_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hx1Xp : x1 ∈ Xp := (Finset.mem_inter.mp hx1_in).2
  have hx2Xp : x2 ∈ Xp := (Finset.mem_inter.mp hx2_in).2
  have hx3Xp : x3 ∈ Xp := (Finset.mem_sdiff.mp hx3_in).1
  have hy1Xq : y1 ∈ Xq := (Finset.mem_inter.mp hy1_in).2
  have hy2Xq : y2 ∈ Xq := (Finset.mem_sdiff.mp hy2_in).1
  have hy3Xq : y3 ∈ Xq := (Finset.mem_sdiff.mp hy3_in).1
  have hx3_ne1 : x3 ≠ x1 := fun h ↦ (Finset.mem_sdiff.mp hx3_in).2 (h ▸ hx1_in)
  have hx3_ne2 : x3 ≠ x2 := fun h ↦ (Finset.mem_sdiff.mp hx3_in).2 (h ▸ hx2_in)
  have hy2_ne1 : y2 ≠ y1 := fun h ↦ (Finset.mem_sdiff.mp hy2_in).2 (h ▸ hy1_in)
  have hy3_ne1 : y3 ≠ y1 := fun h ↦ (Finset.mem_sdiff.mp hy3_in).2 (h ▸ hy1_in)
  have hXp_disj_Xq : Disjoint Xp Xq := Finset.disjoint_left.mpr fun v hvp hvq ↦
    (Finset.mem_sdiff.mp hvp).2
      (hpq_cn ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvp).1, (Finset.mem_sdiff.mp hvq).1⟩)
  have hXp_not_U : ∀ v ∈ Xp, v ≠ u ∧ v ≠ p ∧ v ≠ q ∧ v ≠ z ∧ v ≠ w := by
    intro v hv
    have hvp : G.Adj p v := (mem_neighborFinset G p v).mp (Finset.mem_sdiff.mp hv).1
    have hvnU : v ∉ G.neighborFinset u := fun hvU ↦
      sqsrGradeThree_indep_neighborFinset hG u
        ((mem_neighborFinset G u p).mpr hup) hvU (G.ne_of_adj hvp) hvp
    rw [hu_eq] at hvnU
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnU
    exact ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv).2,
      hvnU.1, hvnU.2.1, hvnU.2.2.1, hvnU.2.2.2⟩
  have hXq_not_U : ∀ v ∈ Xq, v ≠ u ∧ v ≠ p ∧ v ≠ q ∧ v ≠ z ∧ v ≠ w := by
    intro v hv
    have hvq : G.Adj q v := (mem_neighborFinset G q v).mp (Finset.mem_sdiff.mp hv).1
    have hvnU : v ∉ G.neighborFinset u := fun hvU ↦
      sqsrGradeThree_indep_neighborFinset hG u
        ((mem_neighborFinset G u q).mpr huq) hvU (G.ne_of_adj hvq) hvq
    rw [hu_eq] at hvnU
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnU
    exact ⟨Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv).2,
      hvnU.1, hvnU.2.1, hvnU.2.2.1, hvnU.2.2.2⟩
  have huz : G.Adj u z := (mem_neighborFinset G u z).mp (by rw [hu_eq]; simp)
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp (by rw [hu_eq]; simp)
  have hp_eq : G.neighborFinset p = {u, x1, x2, x3} :=
    lsingle_neighbor_eq_four hG
      (hXp_not_U x1 hx1Xp).1.symm (hXp_not_U x2 hx2Xp).1.symm (hXp_not_U x3 hx3Xp).1.symm
      hx12 hx3_ne1.symm hx3_ne2.symm
      hup.symm ((mem_neighborFinset G p x1).mp (Finset.mem_sdiff.mp hx1Xp).1)
      ((mem_neighborFinset G p x2).mp (Finset.mem_sdiff.mp hx2Xp).1)
      ((mem_neighborFinset G p x3).mp (Finset.mem_sdiff.mp hx3Xp).1)
  have hq_eq : G.neighborFinset q = {u, y1, y2, y3} :=
    lsingle_neighbor_eq_four hG
      (hXq_not_U y1 hy1Xq).1.symm (hXq_not_U y2 hy2Xq).1.symm (hXq_not_U y3 hy3Xq).1.symm
      hy2_ne1.symm hy3_ne1.symm hy23
      huq.symm ((mem_neighborFinset G q y1).mp (Finset.mem_sdiff.mp hy1Xq).1)
      ((mem_neighborFinset G q y2).mp (Finset.mem_sdiff.mp hy2Xq).1)
      ((mem_neighborFinset G q y3).mp (Finset.mem_sdiff.mp hy3Xq).1)
  have hx1_nr := hXp_not_U x1 hx1Xp
  have hx2_nr := hXp_not_U x2 hx2Xp
  have hx3_nr := hXp_not_U x3 hx3Xp
  have hy1_nr := hXq_not_U y1 hy1Xq
  have hy2_nr := hXq_not_U y2 hy2Xq
  have hy3_nr := hXq_not_U y3 hy3Xq
  have hdisj_pq : ∀ a ∈ Xp, ∀ b ∈ Xq, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hXp_disj_Xq ha (h ▸ hb)
  have hnd : [u, p, z, w, q, x1, x2, y1, y2, x3, y3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hup.ne, huz.ne, huw.ne, huq.ne, hx1_nr.1.symm, hx2_nr.1.symm, hy1_nr.1.symm,
        hy2_nr.1.symm, hx3_nr.1.symm, hy3_nr.1.symm⟩,
      ⟨hzp.symm, hwp.symm, hpq, hx1_nr.2.1.symm, hx2_nr.2.1.symm, hy1_nr.2.1.symm,
        hy2_nr.2.1.symm, hx3_nr.2.1.symm, hy3_nr.2.1.symm⟩,
      ⟨hzw, hzq, hx1_nr.2.2.2.1.symm, hx2_nr.2.2.2.1.symm, hy1_nr.2.2.2.1.symm,
        hy2_nr.2.2.2.1.symm, hx3_nr.2.2.2.1.symm, hy3_nr.2.2.2.1.symm⟩,
      ⟨hwq, hx1_nr.2.2.2.2.symm, hx2_nr.2.2.2.2.symm, hy1_nr.2.2.2.2.symm,
        hy2_nr.2.2.2.2.symm, hx3_nr.2.2.2.2.symm, hy3_nr.2.2.2.2.symm⟩,
      ⟨hx1_nr.2.2.1.symm, hx2_nr.2.2.1.symm, hy1_nr.2.2.1.symm, hy2_nr.2.2.1.symm,
        hx3_nr.2.2.1.symm, hy3_nr.2.2.1.symm⟩,
      ⟨hx12, hdisj_pq x1 hx1Xp y1 hy1Xq, hdisj_pq x1 hx1Xp y2 hy2Xq, hx3_ne1.symm,
        hdisj_pq x1 hx1Xp y3 hy3Xq⟩,
      ⟨hdisj_pq x2 hx2Xp y1 hy1Xq, hdisj_pq x2 hx2Xp y2 hy2Xq, hx3_ne2.symm,
        hdisj_pq x2 hx2Xp y3 hy3Xq⟩,
      ⟨hy2_ne1.symm, (hdisj_pq x3 hx3Xp y1 hy1Xq).symm, hy3_ne1.symm⟩,
      ⟨(hdisj_pq x3 hx3Xp y2 hy2Xq).symm, hy23⟩,
      hdisj_pq x3 hx3Xp y3 hy3Xq⟩
  exact lsingle_b2_ordered hG hnd hu_eq hp_eq hq_eq
    ((mem_neighborFinset G z x1).mp (Finset.mem_inter.mp hx1_in).1)
    ((mem_neighborFinset G z x2).mp (Finset.mem_inter.mp hx2_in).1)
    ((mem_neighborFinset G z y1).mp (Finset.mem_inter.mp hy1_in).1)

/-- In an `SQSR(11, 4, 0; 3, 2, 1)` graph, if there exists a vertex `u` whose neighborhood `N(u)`
contains distinct vertices `x, y` with `N(x) ∩ N(y) = {u}`, then `G` is isomorphic to `sqsrG1`. -/
theorem sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 11 4 0 (sqsrGradeThreeTuple 4))
    {u x y : V} (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y)
    (hcn : G.neighborFinset x ∩ G.neighborFinset y = {u}) :
    Nonempty (G ≃g sqsrG1) := by
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset u := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (mem_neighborFinset G u v).mpr hux
    · rw [Finset.mem_singleton] at hv'; subst hv'; exact (mem_neighborFinset G u v).mpr huy
  have hzw_card : (G.neighborFinset u \ {x, y}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub_xy, hG.isQSRWith.card_neighborFinset_eq u,
      Finset.card_pair hxy]
  obtain ⟨z, w, hzw, hzw_eq⟩ := Finset.card_eq_two.mp hzw_card
  have hz_mem : z ∈ G.neighborFinset u \ {x, y} := hzw_eq ▸ Finset.mem_insert_self _ _
  have hw_mem : w ∈ G.neighborFinset u \ {x, y} :=
    hzw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huz : G.Adj u z := (mem_neighborFinset G u z).mp (Finset.mem_sdiff.mp hz_mem).1
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw_mem).1
  have hzx : z ≠ x := fun h ↦
    (Finset.mem_sdiff.mp hz_mem).2 (h ▸ Finset.mem_insert_self _ _)
  have hzy : z ≠ y := fun h ↦
    (Finset.mem_sdiff.mp hz_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hwx : w ≠ x := fun h ↦
    (Finset.mem_sdiff.mp hw_mem).2 (h ▸ Finset.mem_insert_self _ _)
  have hwy : w ≠ y := fun h ↦
    (Finset.mem_sdiff.mp hw_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hu_eq : G.neighborFinset u = {x, y, z, w} :=
    lsingle_neighbor_eq_four hG hxy hzx.symm hwx.symm hzy.symm hwy.symm hzw hux huy huz huw
  set Xx := G.neighborFinset x \ {u}
  set Xy := G.neighborFinset y \ {u}
  have hXx_card : Xx.card = 3 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G x u).mpr hux.symm)),
      hG.isQSRWith.card_neighborFinset_eq x, Finset.card_singleton]
  have hXy_card : Xy.card = 3 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G y u).mpr huy.symm)),
      hG.isQSRWith.card_neighborFinset_eq y, Finset.card_singleton]
  have hXx_disj_Xy : Disjoint Xx Xy := Finset.disjoint_left.mpr fun v hvx hvy ↦
    (Finset.mem_sdiff.mp hvx).2
      (hcn ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvx).1, (Finset.mem_sdiff.mp hvy).1⟩)
  have hU_disj : ∀ {q : V}, G.Adj u q →
      Disjoint (insert u (G.neighborFinset u)) (G.neighborFinset q \ {u}) := by
    intro q huq
    rw [Finset.disjoint_left]
    intro v hvU hvq
    rcases Finset.mem_insert.mp hvU with hvu | hvN
    · exact (Finset.mem_sdiff.mp hvq).2 (Finset.mem_singleton.mpr hvu)
    · have hadj_q := (mem_neighborFinset G q v).mp (Finset.mem_sdiff.mp hvq).1
      exact sqsrGradeThree_indep_neighborFinset hG u
        ((mem_neighborFinset G u q).mpr huq) hvN (G.ne_of_adj hadj_q) hadj_q
  have hV_part : insert u (G.neighborFinset u) ∪ (Xx ∪ Xy) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hU_disj hux, hU_disj huy⟩),
      Finset.card_union_of_disjoint hXx_disj_Xy,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      hG.isQSRWith.card_neighborFinset_eq u, hXx_card, hXy_card, hG.isQSRWith.card_eq]
  have hz_sdiff : G.neighborFinset z \ {u} =
      (G.neighborFinset z ∩ Xx) ∪ (G.neighborFinset z ∩ Xy) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_inter]
    refine ⟨fun ⟨hvz, hvu⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Finset.mem_union.mp (hV_part.symm ▸ Finset.mem_univ v) with hvU | hvXY
      · rcases Finset.mem_insert.mp hvU with h | hvN
        · exact (hvu h).elim
        · have hadj_z := (mem_neighborFinset G z v).mp hvz
          exact (sqsrGradeThree_indep_neighborFinset hG u
            ((mem_neighborFinset G u z).mpr huz) hvN (G.ne_of_adj hadj_z) hadj_z).elim
      · exact (Finset.mem_union.mp hvXY).imp (fun hvx ↦ ⟨hvz, hvx⟩) (fun hvy ↦ ⟨hvz, hvy⟩)
    · rcases h with ⟨hvz, hvx⟩ | ⟨hvz, hvy⟩
      exacts [⟨hvz, Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hvx).2⟩,
        ⟨hvz, Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hvy).2⟩]
  have hz_sum3 : (G.neighborFinset z ∩ Xx).card + (G.neighborFinset z ∩ Xy).card = 3 := by
    have hdisj : Disjoint (G.neighborFinset z ∩ Xx) (G.neighborFinset z ∩ Xy) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        Finset.disjoint_left.mp hXx_disj_Xy (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
    rw [← Finset.card_union_of_disjoint hdisj, ← hz_sdiff,
      Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset G z u).mpr huz.symm)),
      hG.isQSRWith.card_neighborFinset_eq z, Finset.card_singleton]
  have hz_le2 : ∀ {q : V}, z ≠ q → G.Adj u q →
      (G.neighborFinset z ∩ (G.neighborFinset q \ {u})).card ≤ 2 := by
    intro q hzq huq
    obtain ⟨idx, hidx⟩ := hG.isQSRWith.of_not_adj hzq
      (sqsrGradeThree_nadj_of_commonNeighbor hG huz.symm huq.symm)
    have hle3 : (G.neighborFinset z ∩ G.neighborFinset q).card ≤ 3 := by
      rw [G.card_neighborFinset_inter_eq_card_commonNeighbors z q, hidx]
      exact sqsrGradeThreeTuple_le 4 idx
    have hsub : insert u (G.neighborFinset z ∩ (G.neighborFinset q \ {u})) ⊆
        G.neighborFinset z ∩ G.neighborFinset q := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G z v).mpr huz.symm, (mem_neighborFinset G q v).mpr huq.symm⟩
      · exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv').1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv').2).1⟩
    have hu_nmem : u ∉ G.neighborFinset z ∩ (G.neighborFinset q \ {u}) := fun hm ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).2 (Finset.mem_singleton_self u)
    have hle_ins := (Finset.card_le_card hsub).trans hle3
    rw [Finset.card_insert_of_notMem hu_nmem] at hle_ins; omega
  have hz_le2_x : (G.neighborFinset z ∩ Xx).card ≤ 2 := hz_le2 hzx hux
  have hz_le2_y : (G.neighborFinset z ∩ Xy).card ≤ 2 := hz_le2 hzy huy
  have hcases : ((G.neighborFinset z ∩ Xx).card = 2 ∧ (G.neighborFinset z ∩ Xy).card = 1) ∨
      ((G.neighborFinset z ∩ Xy).card = 2 ∧ (G.neighborFinset z ∩ Xx).card = 1) := by omega
  rcases hcases with ⟨hx2, hy1⟩ | ⟨hy2, hx1⟩
  · exact lsingle_b2_side hG hxy hux huy hu_eq hzw hzx hzy hwx hwy hcn hx2 hy1
  · have hu_swap : G.neighborFinset u = {y, x, z, w} := by
      rw [hu_eq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (h | h | h | h); exacts [Or.inr (Or.inl h), Or.inl h,
          Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))],
        by rintro (h | h | h | h); exacts [Or.inr (Or.inl h), Or.inl h,
          Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]⟩
    exact lsingle_b2_side hG hxy.symm huy hux hu_swap hzw hzy hzx hwy hwx
      (Finset.inter_comm _ _ |>.trans hcn) hy2 hx1

end LowerSingle

end Papers.arxiv_2105_11787
