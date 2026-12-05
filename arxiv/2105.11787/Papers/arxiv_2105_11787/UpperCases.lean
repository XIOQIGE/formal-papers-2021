module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

/-!
# Non-Split Case Exclusions for `SQSR(12, 4, 0; 3, 2, 1)` (`arXiv:2105.11787v1`)

Internal proof-only module formalizing Cases 1 and 2 (`sqsrGradeThree_twelve_case1_contra`,
`sqsrGradeThree_twelve_case2_contra`) in Subsection 3.1 (``) of Sriwongsa and
Kaemawichanurat (*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`), ruling out all configurations in an
`SQSR(12, 4, 0; 3, 2, 1)` graph that violate the split-neighbor condition of Lemma 3 (``).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_case1_contra`: refutation of Case 1 (`i ∈ {1, 2,
  4, 5}`).
- `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_case2_contra`: refutation of Case 2 (`i = 3`).

## Source correspondence

From `SQSR.tex` (Subsection 3.1, ``):
- Case 1 (`i ∈ {1, 2, 4, 5}`): `sqsrGradeThree_twelve_case1_contra`.
- Case 2 (`i = 3`): `sqsrGradeThree_twelve_case2_contra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section UpperCases

variable {V : Type*} [Fintype V]

private lemma cases_nodup_get_ne {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (hij : i ≠ j) : l.get i ≠ l.get j :=
  fun heq ↦ hij ((List.nodup_iff_injective_get.mp hnd) heq)

private lemma cases_a3_H_eq_three {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {H Z : Finset V} {x y x1 y1 b1 b2 a3 b4 b5 : V}
    (hH_nadj_x : ∀ a ∈ H, ¬ G.Adj a x) (hH_nadj_y : ∀ a ∈ H, ¬ G.Adj a y)
    (hdisj_ZH : Disjoint Z H) (ha3H : a3 ∈ H)
    (ha3_Z1 : (G.neighborFinset a3 ∩ Z).card = 1)
    (ha3_nadj_b1 : ¬ G.Adj a3 b1)
    (ha3_nadj_x1 : ¬ G.Adj a3 x1) (ha3_nadj_y1 : ¬ G.Adj a3 y1)
    (hH_sub_5 : ∀ w ∈ H, w = b1 ∨ w = b2 ∨ w = a3 ∨ w = b4 ∨ w = b5)
    (hnotH_split : ∀ w : V, w ∉ H → w = x ∨ w = y ∨ w = x1 ∨ w = y1 ∨ w ∈ Z) :
    G.neighborFinset a3 ∩ H = {b2, b4, b5} := by
  have ha3_H_sub : G.neighborFinset a3 ∩ H ⊆ {b2, b4, b5} := by
    intro w hw
    have hadj := (mem_neighborFinset G a3 w).mp (Finset.mem_inter.mp hw).1
    rcases hH_sub_5 w (Finset.mem_inter.mp hw).2 with h | h | h | h | h <;> rw [h] at hadj
    · exact (ha3_nadj_b1 hadj).elim
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact (G.loopless.irrefl a3 hadj).elim
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha3_eq_union :
      G.neighborFinset a3 = (G.neighborFinset a3 ∩ Z) ∪ (G.neighborFinset a3 ∩ H) := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    by_cases hwH : w ∈ H
    · exact Or.inr ⟨hadj, hwH⟩
    · rcases hnotH_split w hwH with hw_e | hw_e | hw_e | hw_e | hwZ
      exacts [(hH_nadj_x a3 ha3H (hw_e ▸ hadj)).elim, (hH_nadj_y a3 ha3H (hw_e ▸ hadj)).elim,
        (ha3_nadj_x1 (hw_e ▸ hadj)).elim, (ha3_nadj_y1 (hw_e ▸ hadj)).elim, Or.inl ⟨hadj, hwZ⟩]
  have ha3_H_card : (G.neighborFinset a3 ∩ H).card = 3 := by
    have hdisj : Disjoint (G.neighborFinset a3 ∩ Z) (G.neighborFinset a3 ∩ H) :=
      Finset.disjoint_left.mpr fun w hwZ hwH ↦
        Finset.disjoint_left.mp hdisj_ZH (Finset.mem_inter.mp hwZ).2 (Finset.mem_inter.mp hwH).2
    have hcard4 : (G.neighborFinset a3).card = 4 := hG.isQSRWith.card_neighborFinset_eq a3
    rw [ha3_eq_union, Finset.card_union_of_disjoint hdisj, ha3_Z1] at hcard4; omega
  exact Finset.eq_of_subset_of_card_le ha3_H_sub (ha3_H_card ▸ Finset.card_le_three)

/-- Refutation of non-split configurations in an `SQSR(12, 4, 0; 3, 2, 1)` graph when a vertex
`b₁ ∈ H \ {a₃}` has two neighbors in `Z` while the remaining four vertices of `H` each have one
neighbor in `Z`. -/
theorem sqsrGradeThree_twelve_case1_contra {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {H Z : Finset V} {x y x1 y1 b1 b2 a3 b4 b5 : V}
    (hZ_card : Z.card = 3)
    (hZ_deg_H : ∀ z ∈ Z, (G.neighborFinset z ∩ H).card = 2)
    (hH_nadj_x : ∀ a ∈ H, ¬ G.Adj a x) (hH_nadj_y : ∀ a ∈ H, ¬ G.Adj a y)
    (hdisj_ZH : Disjoint Z H)
    (hb2H : b2 ∈ H) (ha3H : a3 ∈ H) (hb4H : b4 ∈ H) (hb5H : b5 ∈ H)
    (hb2_ne_b4 : b2 ≠ b4) (hb2_ne_b5 : b2 ≠ b5)
    (ha3_ne_b4 : a3 ≠ b4) (ha3_ne_b5 : a3 ≠ b5) (hb4_ne_b5 : b4 ≠ b5)
    (hb1_Z2 : (G.neighborFinset b1 ∩ Z).card = 2)
    (hb2_Z1 : (G.neighborFinset b2 ∩ Z).card = 1)
    (ha3_Z1 : (G.neighborFinset a3 ∩ Z).card = 1)
    (hb4_Z1 : (G.neighborFinset b4 ∩ Z).card = 1)
    (hb5_Z1 : (G.neighborFinset b5 ∩ Z).card = 1)
    (hb1_nadj_b2 : ¬ G.Adj b1 b2)
    (ha3_nadj_x1 : ¬ G.Adj a3 x1) (ha3_nadj_y1 : ¬ G.Adj a3 y1)
    (hb2_adj_12 : G.Adj b2 x1 ∨ G.Adj b2 y1)
    (hb2_nadj_other : ∀ p q : V, p ∈ ({x1, y1} : Finset V) → q ∈ ({x1, y1} : Finset V) →
      p ≠ q → G.Adj b2 p → ¬ G.Adj b2 q)
    (hH_sub_5 : ∀ w ∈ H, w = b1 ∨ w = b2 ∨ w = a3 ∨ w = b4 ∨ w = b5)
    (hnotH_split : ∀ w : V, w ∉ H → w = x ∨ w = y ∨ w = x1 ∨ w = y1 ∨ w ∈ Z)
    (hcontra_w : ∀ z ∈ Z, G.Adj z b1 → (G.Adj z b4 ∨ G.Adj z b5) → False) :
    False := by
  obtain ⟨w1, w2, hw12, hw_eq⟩ := Finset.card_eq_two.mp hb1_Z2
  have hw1_in : w1 ∈ Z := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self _ _)).2
  have hw2_in : w2 ∈ Z :=
    (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hb1w1 : G.Adj b1 w1 := (mem_neighborFinset G b1 w1).mp
    (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self _ _)).1
  have hb1w2 : G.Adj b1 w2 := (mem_neighborFinset G b1 w2).mp
    (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hnw_45 : ∀ v ∈ ({b4, b5} : Finset V), ∀ w ∈ ({w1, w2} : Finset V), ¬ G.Adj v w := by
    intro v hv w hw hvw
    have hv' : G.Adj w b4 ∨ G.Adj w b5 := by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact Or.inl hvw.symm
      · rw [Finset.mem_singleton] at hv2; subst hv2; exact Or.inr hvw.symm
    rcases Finset.mem_insert.mp hw with rfl | hw2
    · exact hcontra_w w hw1_in hb1w1.symm hv'
    · rw [Finset.mem_singleton] at hw2; subst hw2; exact hcontra_w w hw2_in hb1w2.symm hv'
  have hZ_sdiff : (Z \ {w1, w2}).card = 1 := by
    have hsub : ({w1, w2} : Finset V) ⊆ Z := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw1_in
      · rw [Finset.mem_singleton] at hw'; subst hw'; exact hw2_in
    rw [Finset.card_sdiff_of_subset hsub, hZ_card, Finset.card_pair hw12]
  obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp hZ_sdiff
  have hw3_in : w3 ∈ Z := (Finset.mem_sdiff.mp (hw3_eq ▸ Finset.mem_singleton_self w3)).1
  have hw3_ne : w3 ≠ w1 ∧ w3 ≠ w2 := by
    have h := (Finset.mem_sdiff.mp (hw3_eq ▸ Finset.mem_singleton_self w3)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hZ_eq3 : Z = {w1, w2, w3} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hw1_in
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact hw2_in
        · rw [Finset.mem_singleton] at hw''; subst hw''; exact hw3_in
    · rw [hZ_card, Finset.card_insert_of_notMem (by simp [hw12, hw3_ne.1.symm]),
        Finset.card_insert_of_notMem (by simp [hw3_ne.2.symm]), Finset.card_singleton]
  have hadj_w3 : ∀ {b : V}, b ∈ ({b4, b5} : Finset V) → (G.neighborFinset b ∩ Z).card = 1 →
      G.Adj b w3 := by
    intro b hb hbZ1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hbZ1]; decide)
    have hwin := Finset.mem_inter.mp hw
    have hwZ : w ∈ ({w1, w2, w3} : Finset V) := hZ_eq3 ▸ hwin.2
    rcases Finset.mem_insert.mp hwZ with rfl | hw'
    · exact (hnw_45 b hb w (Finset.mem_insert_self _ _)
        ((mem_neighborFinset G b w).mp hwin.1)).elim
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact (hnw_45 b hb w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          ((mem_neighborFinset G b w).mp hwin.1)).elim
      · rw [Finset.mem_singleton] at hw''; subst hw''
        exact (mem_neighborFinset G b w).mp hwin.1
  have hb4w3 := hadj_w3 (Finset.mem_insert_self _ _) hb4_Z1
  have hb5w3 := hadj_w3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hb5_Z1
  have hw3_H : G.neighborFinset w3 ∩ H = {b4, b5} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (by rw [hZ_deg_H w3 hw3_in, Finset.card_pair hb4_ne_b5])).symm
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G w3 w).mpr hb4w3.symm, hb4H⟩
    · rw [Finset.mem_singleton] at hw'; subst hw'
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G w3 w).mpr hb5w3.symm, hb5H⟩
  have hnadj_w3 : ∀ {q : V}, q ∈ H → q ≠ b4 → q ≠ b5 → ¬ G.Adj q w3 := by
    intro q hqH hq4 hq5 hadj
    have hm : q ∈ G.neighborFinset w3 ∩ H :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w3 q).mpr hadj.symm, hqH⟩
    rw [hw3_H, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hq4 hq5
  have hb2_nw3 := hnadj_w3 hb2H hb2_ne_b4 hb2_ne_b5
  have ha3_nw3 := hnadj_w3 ha3H ha3_ne_b4 ha3_ne_b5
  have ha3_nadj_b1 : ¬ G.Adj a3 b1 := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [ha3_Z1]; decide)
    have hwin := Finset.mem_inter.mp hw
    have hwZ : w ∈ ({w1, w2, w3} : Finset V) := hZ_eq3 ▸ hwin.2
    rcases Finset.mem_insert.mp hwZ with rfl | hw'
    · exact sqsrGradeThree_nadj_of_commonNeighbor hG ((mem_neighborFinset G a3 w).mp hwin.1) hb1w1
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact sqsrGradeThree_nadj_of_commonNeighbor hG ((mem_neighborFinset G a3 w).mp hwin.1) hb1w2
      · rw [Finset.mem_singleton] at hw''; subst hw''
        exact (ha3_nw3 ((mem_neighborFinset G a3 w).mp hwin.1)).elim
  have ha3_H_eq := cases_a3_H_eq_three hG hH_nadj_x hH_nadj_y hdisj_ZH ha3H ha3_Z1
    ha3_nadj_b1 ha3_nadj_x1 ha3_nadj_y1 hH_sub_5 hnotH_split
  have ha3_b2 : G.Adj a3 b2 :=
    (mem_neighborFinset G a3 b2).mp (Finset.mem_inter.mp (ha3_H_eq ▸ Finset.mem_insert_self _ _)).1
  have ha3_b4 : G.Adj a3 b4 := (mem_neighborFinset G a3 b4).mp
    (Finset.mem_inter.mp (ha3_H_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
  have ha3_b5 : G.Adj a3 b5 := (mem_neighborFinset G a3 b5).mp
    (Finset.mem_inter.mp (ha3_H_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
  exact False.elim (by
    obtain ⟨p1, _, _, hp1_uniq⟩ : ∃ p ∈ ({x1, y1} : Finset V),
        G.Adj b2 p ∧ ∀ q ∈ ({x1, y1} : Finset V), q ≠ p → ¬ G.Adj b2 q := by
      rcases hb2_adj_12 with h1 | h2
      · exact ⟨x1, Finset.mem_insert_self _ _, h1, fun q hq hne ↦
          hb2_nadj_other x1 q (Finset.mem_insert_self _ _) hq hne.symm h1⟩
      · exact ⟨y1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2, fun q hq hne ↦
          hb2_nadj_other y1 q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hq hne.symm
            h2⟩
    have hb2_sub : G.neighborFinset b2 ⊆ (G.neighborFinset b2 ∩ {w1, w2}) ∪ {p1, a3} := by
      intro w hw
      have hadj := (mem_neighborFinset G b2 w).mp hw
      by_cases hwH : w ∈ H
      · rcases hH_sub_5 w hwH with h | h | h | h | h <;> rw [h] at hadj
        exacts [(hb1_nadj_b2 hadj.symm).elim, (G.loopless.irrefl b2 hadj).elim,
          h ▸ Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          (sqsrGradeThree_nadj_of_commonNeighbor hG ha3_b2.symm ha3_b4.symm hadj).elim,
          (sqsrGradeThree_nadj_of_commonNeighbor hG ha3_b2.symm ha3_b5.symm hadj).elim]
      · rcases hnotH_split w hwH with h | h | h | h | hwZ
        · exact (hH_nadj_x b2 hb2H (h ▸ hadj)).elim
        · exact (hH_nadj_y b2 hb2H (h ▸ hadj)).elim
        · have hw_eq : x1 = p1 := by
            by_contra hne; exact hp1_uniq x1 (Finset.mem_insert_self _ _) hne (h ▸ hadj)
          rw [h, hw_eq]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · have hw_eq : y1 = p1 := by
            by_contra hne
            exact hp1_uniq y1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
              (h ▸ hadj)
          rw [h, hw_eq]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp (hZ_eq3 ▸ hwZ) with hw_e | hw'
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hw, hw_e ▸ Finset.mem_insert_self _ _⟩)
          · rcases Finset.mem_insert.mp hw' with hw_e | hw''
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw,
                hw_e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
            · rw [Finset.mem_singleton] at hw''; exact (hb2_nw3 (hw'' ▸ hadj)).elim
    have hb2_Z12 : (G.neighborFinset b2 ∩ {w1, w2}).card ≤ 1 := by
      refine (Finset.card_le_card fun w hw ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
        ).trans hb2_Z1.le
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with rfl | hw2'
      · exact hw1_in
      · rw [Finset.mem_singleton] at hw2'; subst hw2'; exact hw2_in
    have hle3 := (Finset.card_le_card hb2_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hb2_Z12 Finset.card_le_two))
    rw [hG.isQSRWith.card_neighborFinset_eq b2] at hle3; omega)

private lemma cases_case2_side_contra {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {H Z : Finset V} {x y x1 y1 a3 u1 u2 u3 b1 b2 b4 b5 p1 p2 : V}
    (hZ_u : Z = {u1, u2, u3}) (hu2Z : u2 ∈ Z)
    (hZ_deg_H : ∀ z ∈ Z, (G.neighborFinset z ∩ H).card = 2)
    (hH_nadj_x : ∀ a ∈ H, ¬ G.Adj a x) (hH_nadj_y : ∀ a ∈ H, ¬ G.Adj a y)
    (hdisj_ZH : Disjoint Z H)
    (ha3H : a3 ∈ H) (ha3_Z2 : (G.neighborFinset a3 ∩ Z).card = 2)
    (ha3_nadj_x1 : ¬ G.Adj a3 x1) (ha3_nadj_y1 : ¬ G.Adj a3 y1)
    (ha3u1 : G.Adj a3 u1) (ha3u3 : G.Adj a3 u3)
    (hnotH_split : ∀ w : V, w ∉ H → w = x ∨ w = y ∨ w = x1 ∨ w = y1 ∨ w ∈ Z)
    (hnd_b : [b1, b2, a3, b4, b5].Nodup)
    (hb1H : b1 ∈ H) (hb2H : b2 ∈ H) (hb4H : b4 ∈ H) (hb5H : b5 ∈ H)
    (hb1_Z1 : (G.neighborFinset b1 ∩ Z).card = 1)
    (hb2_Z1 : (G.neighborFinset b2 ∩ Z).card = 1)
    (hu2b4 : G.Adj u2 b4) (hu2b5 : G.Adj u2 b5)
    (hb1b2 : ¬ G.Adj b1 b2)
    (hxy_eq : ({x1, y1} : Finset V) = {p1, p2}) (hp2_nZ : p2 ∉ Z) (hp2_nH : p2 ∉ H)
    (hp2b4 : G.Adj p2 b4) (hb1_np2 : ¬ G.Adj b1 p2) (hb2_np2 : ¬ G.Adj b2 p2)
    (hH_sub_b : ∀ w ∈ H, w = b1 ∨ w = b2 ∨ w = a3 ∨ w = b4 ∨ w = b5) :
    False := by
  have hb_ne : ∀ {i j : Fin 5}, i ≠ j →
      (![b1, b2, a3, b4, b5] i) ≠ (![b1, b2, a3, b4, b5] j) := by
    intro i j hij heq
    apply cases_nodup_get_ne hnd_b (show (⟨i.1, i.2⟩ : Fin 5) ≠ ⟨j.1, j.2⟩ from hij)
    fin_cases i <;> fin_cases j <;> exact heq
  have hb34 : b4 ≠ b5 := hb_ne (by decide : (3 : Fin 5) ≠ 4)
  have hb03 : b1 ≠ b4 := hb_ne (by decide : (0 : Fin 5) ≠ 3)
  have hb04 : b1 ≠ b5 := hb_ne (by decide : (0 : Fin 5) ≠ 4)
  have hb13 : b2 ≠ b4 := hb_ne (by decide : (1 : Fin 5) ≠ 3)
  have hb14 : b2 ≠ b5 := hb_ne (by decide : (1 : Fin 5) ≠ 4)
  have hu2_H : G.neighborFinset u2 ∩ H = {b4, b5} :=
    (Finset.eq_of_subset_of_card_le
      (by intro w hw; rcases Finset.mem_insert.mp hw with hw_e | hw'
          · rw [hw_e]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u2 b4).mpr hu2b4, hb4H⟩
          · rw [Finset.mem_singleton] at hw'; rw [hw']
            exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u2 b5).mpr hu2b5, hb5H⟩)
      (by rw [hZ_deg_H u2 hu2Z, Finset.card_pair hb34])).symm
  have hnb_u2 : ∀ {b : V}, b ∈ H → b ≠ b4 → b ≠ b5 → ¬ G.Adj b u2 := by
    intro b hbH hb4' hb5' hadj
    have hm : b ∈ G.neighborFinset u2 ∩ H :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G u2 b).mpr hadj.symm, hbH⟩
    rw [hu2_H, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hb4' hb5'
  have ha3_nb : ∀ {b : V}, b ∈ H → b ≠ b4 → b ≠ b5 → (G.neighborFinset b ∩ Z).card = 1 →
      ¬ G.Adj a3 b := by
    intro b hbH hb4' hb5' hbZ1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hbZ1]; decide)
    have hwin := Finset.mem_inter.mp hw
    have hwZ : w ∈ ({u1, u2, u3} : Finset V) := hZ_u ▸ hwin.2
    rcases Finset.mem_insert.mp hwZ with rfl | hw'
    · exact sqsrGradeThree_nadj_of_commonNeighbor hG ha3u1 ((mem_neighborFinset G b w).mp hwin.1)
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact (hnb_u2 hbH hb4' hb5' ((mem_neighborFinset G b w).mp hwin.1)).elim
      · rw [Finset.mem_singleton] at hw''; subst hw''
        exact sqsrGradeThree_nadj_of_commonNeighbor hG ha3u3 ((mem_neighborFinset G b w).mp hwin.1)
  have ha3_nb1 := ha3_nb hb1H hb03 hb04 hb1_Z1
  have ha3_nb2 := ha3_nb hb2H hb13 hb14 hb2_Z1
  have ha3_H_sub : G.neighborFinset a3 ∩ H ⊆ {b4, b5} := by
    intro w hw
    have hadj := (mem_neighborFinset G a3 w).mp (Finset.mem_inter.mp hw).1
    rcases hH_sub_b w (Finset.mem_inter.mp hw).2 with h | h | h | h | h <;> rw [h] at hadj
    exacts [(ha3_nb1 hadj).elim, (ha3_nb2 hadj).elim, (G.loopless.irrefl a3 hadj).elim,
      h ▸ Finset.mem_insert_self _ _,
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]
  have ha3_eq_union : G.neighborFinset a3 =
      (G.neighborFinset a3 ∩ Z) ∪ (G.neighborFinset a3 ∩ H) := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun hadj ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    by_cases hwH : w ∈ H
    · exact Or.inr ⟨hadj, hwH⟩
    · rcases hnotH_split w hwH with h | h | h | h | hwZ
      exacts [(hH_nadj_x a3 ha3H (h ▸ hadj)).elim, (hH_nadj_y a3 ha3H (h ▸ hadj)).elim,
        (ha3_nadj_x1 (h ▸ hadj)).elim, (ha3_nadj_y1 (h ▸ hadj)).elim, Or.inl ⟨hadj, hwZ⟩]
  have ha3_H_card : (G.neighborFinset a3 ∩ H).card = 2 := by
    have hdisj : Disjoint (G.neighborFinset a3 ∩ Z) (G.neighborFinset a3 ∩ H) :=
      Finset.disjoint_left.mpr fun w hwZ hwH ↦
        Finset.disjoint_left.mp hdisj_ZH (Finset.mem_inter.mp hwZ).2 (Finset.mem_inter.mp hwH).2
    have hcard4 : (G.neighborFinset a3).card = 4 := hG.isQSRWith.card_neighborFinset_eq a3
    rw [ha3_eq_union, Finset.card_union_of_disjoint hdisj, ha3_Z2] at hcard4; omega
  have ha3_H_eq : G.neighborFinset a3 ∩ H = {b4, b5} :=
    Finset.eq_of_subset_of_card_le ha3_H_sub (by rw [ha3_H_card, Finset.card_pair hb34])
  have ha3b4 : G.Adj a3 b4 := (mem_neighborFinset G a3 b4).mp
    (Finset.mem_inter.mp (ha3_H_eq ▸ Finset.mem_insert_self _ _)).1
  have h_adj_b4 : ∀ {b : V}, b ∈ H → (G.neighborFinset b ∩ Z).card = 1 →
      ¬ G.Adj b b1 → ¬ G.Adj b b2 → ¬ G.Adj b a3 → ¬ G.Adj b p2 → G.Adj b b4 := by
    intro b hbH hbZ1 hnb1 hnb2 hna3 hnp2
    by_contra hnb4
    have hsub : G.neighborFinset b ⊆ (G.neighborFinset b ∩ Z) ∪ {p1, b5} := by
      intro w hw
      have hadj := (mem_neighborFinset G b w).mp hw
      by_cases hwH : w ∈ H
      · rcases hH_sub_b w hwH with h | h | h | h | h <;> rw [h] at hadj
        exacts [(hnb1 hadj).elim, (hnb2 hadj).elim, (hna3 hadj).elim, (hnb4 hadj).elim,
          h ▸ Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      · rcases hnotH_split w hwH with h | h | h | h | hwZ
        · exact (hH_nadj_x b hbH (h ▸ hadj)).elim
        · exact (hH_nadj_y b hbH (h ▸ hadj)).elim
        · have hmem : x1 ∈ ({p1, p2} : Finset V) := hxy_eq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · rw [h, h1]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton] at h2; exact (hnp2 (h2 ▸ h ▸ hadj)).elim
        · have hmem : y1 ∈ ({p1, p2} : Finset V) :=
            hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · rw [h, h1]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton] at h2; exact (hnp2 (h2 ▸ h ▸ hadj)).elim
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwZ⟩)
    have hle3 : (G.neighborFinset b).card ≤ 3 := by
      calc (G.neighborFinset b).card
          ≤ ((G.neighborFinset b ∩ Z) ∪ {p1, b5}).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset b ∩ Z).card + ({p1, b5} : Finset V).card := Finset.card_union_le _ _
        _ ≤ 1 + 2 := Nat.add_le_add hbZ1.le Finset.card_le_two
        _ = 3 := rfl
    have hdeg4 := hG.isQSRWith.card_neighborFinset_eq b; omega
  have hb1b4 := h_adj_b4 hb1H hb1_Z1 (G.loopless.irrefl b1) hb1b2 (fun h ↦ ha3_nb1 h.symm) hb1_np2
  have hb2b4 := h_adj_b4 hb2H hb2_Z1 (fun h ↦ hb1b2 h.symm) (G.loopless.irrefl b2)
    (fun h ↦ ha3_nb2 h.symm) hb2_np2
  have hsub5 : ({p2, u2, a3, b1, b2} : Finset V) ⊆ G.neighborFinset b4 := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h | h <;> rw [h]
    exacts [(mem_neighborFinset G b4 p2).mpr hp2b4.symm,
      (mem_neighborFinset G b4 u2).mpr hu2b4.symm,
      (mem_neighborFinset G b4 a3).mpr ha3b4.symm,
      (mem_neighborFinset G b4 b1).mpr hb1b4.symm,
      (mem_neighborFinset G b4 b2).mpr hb2b4.symm]
  have hle := Finset.card_le_card hsub5
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hp2_nZ hu2Z
      · exact hp2_nH ha3H
      · exact hp2_nH hb1H
      · exact hp2_nH hb2H),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact Finset.disjoint_left.mp hdisj_ZH hu2Z ha3H
      · exact Finset.disjoint_left.mp hdisj_ZH hu2Z hb1H
      · exact Finset.disjoint_left.mp hdisj_ZH hu2Z hb2H),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h1 | h2)
      · exact hb_ne (by decide : (2 : Fin 5) ≠ 0) h1
      · exact hb_ne (by decide : (2 : Fin 5) ≠ 1) h2),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact hb_ne (by decide : (0 : Fin 5) ≠ 1)),
    Finset.card_singleton, hG.isQSRWith.card_neighborFinset_eq b4] at hle
  omega

/-- Refutation of non-split configurations in an `SQSR(12, 4, 0; 3, 2, 1)` graph when `a₃` has
two neighbors in `Z` while `a₁, a₂, a₄, a₅` each have one neighbor in `Z`. -/
theorem sqsrGradeThree_twelve_case2_contra {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {H Z : Finset V} {x y x1 y1 a1 a2 a3 a4 a5 z1 z2 z3 : V}
    (hZ_eq : Z = {z1, z2, z3})
    (hx1_nZ : x1 ∉ Z) (hy1_nZ : y1 ∉ Z)
    (hx1_nH : x1 ∉ H) (hy1_nH : y1 ∉ H)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hnd_H : [a1, a2, a3, a4, a5].Nodup)
    (hZ_deg_H : ∀ z ∈ Z, (G.neighborFinset z ∩ H).card = 2)
    (hH_nadj_x : ∀ a ∈ H, ¬ G.Adj a x) (hH_nadj_y : ∀ a ∈ H, ¬ G.Adj a y)
    (hdisj_ZH : Disjoint Z H)
    (ha1H : a1 ∈ H) (ha2H : a2 ∈ H) (ha3H : a3 ∈ H) (ha4H : a4 ∈ H) (ha5H : a5 ∈ H)
    (ha1_Z1 : (G.neighborFinset a1 ∩ Z).card = 1)
    (ha2_Z1 : (G.neighborFinset a2 ∩ Z).card = 1)
    (ha3_Z2 : (G.neighborFinset a3 ∩ Z).card = 2)
    (ha4_Z1 : (G.neighborFinset a4 ∩ Z).card = 1)
    (ha5_Z1 : (G.neighborFinset a5 ∩ Z).card = 1)
    (ha1_nadj_a2 : ¬ G.Adj a1 a2) (ha4_nadj_a5 : ¬ G.Adj a4 a5)
    (ha3_nadj_x1 : ¬ G.Adj a3 x1) (ha3_nadj_y1 : ¬ G.Adj a3 y1)
    (ha4_nadj_x1 : ¬ G.Adj a4 x1) (ha5_nadj_x1 : ¬ G.Adj a5 x1)
    (ha1_nadj_y1 : ¬ G.Adj a1 y1) (ha2_nadj_y1 : ¬ G.Adj a2 y1)
    (hx1a1 : G.Adj x1 a1) (hx1a2 : G.Adj x1 a2)
    (hy1a4 : G.Adj y1 a4) (hy1a5 : G.Adj y1 a5)
    (hH_sub_5 : ∀ w ∈ H, w = a1 ∨ w = a2 ∨ w = a3 ∨ w = a4 ∨ w = a5)
    (hnotH_split : ∀ w : V, w ∉ H → w = x ∨ w = y ∨ w = x1 ∨ w = y1 ∨ w ∈ Z)
    (hcontra_c2 : ∀ {z u v : V}, z ∈ Z → u ∈ ({a1, a2} : Finset V) →
      v ∈ ({a4, a5} : Finset V) → G.Adj z u → G.Adj z v → False) :
    False := by
  have hz_two : ∀ {u1 u2 u3 : V},
      Z = {u1, u2, u3} → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
      G.Adj a3 u1 → G.Adj a3 u3 → False := by
    intro u1 u2 u3 hZ_u hu12 hu13 hu23 ha3u1 ha3u3
    have hu1Z : u1 ∈ Z := hZ_u ▸ Finset.mem_insert_self _ _
    have hu2Z : u2 ∈ Z := hZ_u ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hu3Z : u3 ∈ Z :=
      hZ_u ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha3_Z_eq : G.neighborFinset a3 ∩ Z = {u1, u3} := by
      refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
        (by rw [ha3_Z2, Finset.card_pair hu13])).symm
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 w).mpr ha3u1, hu1Z⟩
      · rw [Finset.mem_singleton] at hw'; subst hw'
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 w).mpr ha3u3, hu3Z⟩
    have ha3_nu2 : ¬ G.Adj a3 u2 := by
      intro hadj
      have hm : u2 ∈ G.neighborFinset a3 ∩ Z :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 u2).mpr hadj, hu2Z⟩
      rw [ha3_Z_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim (fun h ↦ hu12 h.symm) hu23
    have ha4_nu2_or : G.Adj u2 a1 ∧ G.Adj u2 a2 ∨ G.Adj u2 a4 ∧ G.Adj u2 a5 := by
      obtain ⟨w1, w2, hw12, hw_eq⟩ := Finset.card_eq_two.mp (hZ_deg_H u2 hu2Z)
      have hw1_mem := hw_eq ▸ Finset.mem_insert_self w1 {w2}
      have hw2_mem := hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
      have hu2w1 : G.Adj u2 w1 := (mem_neighborFinset G u2 w1).mp (Finset.mem_inter.mp hw1_mem).1
      have hu2w2 : G.Adj u2 w2 := (mem_neighborFinset G u2 w2).mp (Finset.mem_inter.mp hw2_mem).1
      have hw1_na3 : w1 ≠ a3 := fun h ↦ ha3_nu2 (h ▸ hu2w1.symm)
      have hw2_na3 : w2 ≠ a3 := fun h ↦ ha3_nu2 (h ▸ hu2w2.symm)
      rcases hH_sub_5 w1 (Finset.mem_inter.mp hw1_mem).2 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hH_sub_5 w2 (Finset.mem_inter.mp hw2_mem).2 with rfl | rfl | rfl | rfl | rfl
      all_goals try exact (hw12 rfl).elim
      all_goals try exact (hw1_na3 rfl).elim
      all_goals try exact (hw2_na3 rfl).elim
      · exact Or.inl ⟨hu2w1, hu2w2⟩
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          hu2w1 hu2w2).elim
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu2w1 hu2w2).elim
      · exact Or.inl ⟨hu2w2, hu2w1⟩
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _) hu2w1 hu2w2).elim
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu2w1 hu2w2).elim
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          hu2w2 hu2w1).elim
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _) hu2w2 hu2w1).elim
      · exact Or.inr ⟨hu2w1, hu2w2⟩
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu2w2 hu2w1).elim
      · exact (hcontra_c2 hu2Z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu2w2 hu2w1).elim
      · exact Or.inr ⟨hu2w2, hu2w1⟩
    rcases ha4_nu2_or with ⟨hu2a1, hu2a2⟩ | ⟨hu2a4, hu2a5⟩
    · have hnd' : [a4, a5, a3, a1, a2].Nodup := by
        have hne5 : ∀ {i j : Fin 5}, i ≠ j →
            ![a1, a2, a3, a4, a5] i ≠ ![a1, a2, a3, a4, a5] j := by
          intro i j hij heq
          apply cases_nodup_get_ne hnd_H (show (⟨i.1, i.2⟩ : Fin 5) ≠ ⟨j.1, j.2⟩ from hij)
          fin_cases i <;> fin_cases j <;> exact heq
        have h01 : a1 ≠ a2 := hne5 (by decide : (0 : Fin 5) ≠ 1)
        have h02 : a1 ≠ a3 := hne5 (by decide : (0 : Fin 5) ≠ 2)
        have h03 : a1 ≠ a4 := hne5 (by decide : (0 : Fin 5) ≠ 3)
        have h04 : a1 ≠ a5 := hne5 (by decide : (0 : Fin 5) ≠ 4)
        have h12 : a2 ≠ a3 := hne5 (by decide : (1 : Fin 5) ≠ 2)
        have h13 : a2 ≠ a4 := hne5 (by decide : (1 : Fin 5) ≠ 3)
        have h14 : a2 ≠ a5 := hne5 (by decide : (1 : Fin 5) ≠ 4)
        have h23 : a3 ≠ a4 := hne5 (by decide : (2 : Fin 5) ≠ 3)
        have h24 : a3 ≠ a5 := hne5 (by decide : (2 : Fin 5) ≠ 4)
        have h34 : a4 ≠ a5 := hne5 (by decide : (3 : Fin 5) ≠ 4)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨h34, h23.symm, h03.symm, h13.symm⟩, ⟨h24.symm, h04.symm, h14.symm⟩,
          ⟨h02.symm, h12.symm⟩, h01⟩
      exact cases_case2_side_contra hG hZ_u hu2Z hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH ha3H
        ha3_Z2 ha3_nadj_x1 ha3_nadj_y1 ha3u1 ha3u3 hnotH_split hnd' ha4H ha5H ha1H ha2H
        ha4_Z1 ha5_Z1 hu2a1 hu2a2 ha4_nadj_a5 (Finset.pair_comm x1 y1) hx1_nZ hx1_nH hx1a1
        ha4_nadj_x1 ha5_nadj_x1
        (fun w hw ↦ by
          rcases hH_sub_5 w hw with h | h | h | h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
            Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h)])
    · exact cases_case2_side_contra hG hZ_u hu2Z hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH ha3H
        ha3_Z2 ha3_nadj_x1 ha3_nadj_y1 ha3u1 ha3u3 hnotH_split hnd_H ha1H ha2H ha4H ha5H
        ha1_Z1 ha2_Z1 hu2a4 hu2a5 ha1_nadj_a2 rfl hy1_nZ hy1_nH hy1a4 ha1_nadj_y1 ha2_nadj_y1
        hH_sub_5
  obtain ⟨w1, w2, hw12, hw_eq⟩ := Finset.card_eq_two.mp ha3_Z2
  have hw1_mem := hw_eq ▸ Finset.mem_insert_self w1 {w2}
  have hw2_mem := hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
  have ha3w1 : G.Adj a3 w1 := (mem_neighborFinset G a3 w1).mp (Finset.mem_inter.mp hw1_mem).1
  have ha3w2 : G.Adj a3 w2 := (mem_neighborFinset G a3 w2).mp (Finset.mem_inter.mp hw2_mem).1
  have hw1Z : w1 ∈ ({z1, z2, z3} : Finset V) := hZ_eq ▸ (Finset.mem_inter.mp hw1_mem).2
  have hw2Z : w2 ∈ ({z1, z2, z3} : Finset V) := hZ_eq ▸ (Finset.mem_inter.mp hw2_mem).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1Z hw2Z
  have hZ_132 : Z = {z1, z3, z2} := by
    rw [hZ_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (h | h | h); exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)],
      by rintro (h | h | h); exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩
  have hZ_213 : Z = {z2, z1, z3} := by
    rw [hZ_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)],
      by rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]⟩
  rcases hw1Z with h1 | h1 | h1 <;> rcases hw2Z with h2 | h2 | h2
  · exact hw12 (h1.trans h2.symm)
  · exact hz_two hZ_132 hz13 hz12 hz23.symm (h1 ▸ ha3w1) (h2 ▸ ha3w2)
  · exact hz_two hZ_eq hz12 hz13 hz23 (h1 ▸ ha3w1) (h2 ▸ ha3w2)
  · exact hz_two hZ_132 hz13 hz12 hz23.symm (h2 ▸ ha3w2) (h1 ▸ ha3w1)
  · exact hw12 (h1.trans h2.symm)
  · exact hz_two hZ_213 hz12.symm hz23 hz13 (h1 ▸ ha3w1) (h2 ▸ ha3w2)
  · exact hz_two hZ_eq hz12 hz13 hz23 (h2 ▸ ha3w2) (h1 ▸ ha3w1)
  · exact hz_two hZ_213 hz12.symm hz23 hz13 (h2 ▸ ha3w2) (h1 ▸ ha3w1)
  · exact hw12 (h1.trans h2.symm)

end UpperCases

end Papers.arxiv_2105_11787
