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
import Papers.arxiv_2105_11787.UpperCases
import Papers.arxiv_2105_11787.UpperSplit

/-!
# Upper Extremal Characterization (`n = k ^ 2 - 4`) for Grade-3 SQSR Graphs (`arXiv:2105.11787v1`)

Formalizes the upper extremal characterization (`n = k ^ 2 - 4` implies `G ≃g sqsrG2`) of the Main
Theorem (``) from Subsection 3.1 (``) of Sriwongsa and Kaemawichanurat
(*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG2_of_eq_sq_sub_four`: every
  `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` and `n = k ^ 2 - 4` is isomorphic to
  `sqsrG2`.

## Source correspondence

From `SQSR.tex` (Subsection 3.1, ``):
- Upper extremal characterization of Theorem 1 (``):
  `sqsrGradeThree_iso_sqsrG2_of_eq_sq_sub_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open Finset SimpleGraph

section UpperExtremal

variable {V : Type*} [Fintype V]
variable {n k : ℕ}

private lemma twelve_unique_deg2_in_H [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H Z : Finset V}
    (hH_card : H.card = 5) (hZ_card : Z.card = 3)
    (hZ_deg_H : ∀ z ∈ Z, (G.neighborFinset z ∩ H).card = 2)
    (hH_ge1 : ∀ a ∈ H, 1 ≤ (G.neighborFinset a ∩ Z).card) :
    ∃ astar ∈ H, (G.neighborFinset astar ∩ Z).card = 2 ∧
      ∀ b ∈ H, b ≠ astar → (G.neighborFinset b ∩ Z).card = 1 := by
  classical
  have hHZ_sum : ∑ a ∈ H, (G.neighborFinset a ∩ Z).card = 6 := by
    rw [sum_card_neighborFinset_inter_eq G H Z]
    calc ∑ z ∈ Z, (G.neighborFinset z ∩ H).card
        = ∑ _z ∈ Z, 2 := Finset.sum_congr rfl hZ_deg_H
      _ = Z.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 := by rw [hZ_card]
  have hex_ge2 : ∃ astar ∈ H, 2 ≤ (G.neighborFinset astar ∩ Z).card := by
    by_contra hle1; push Not at hle1
    have hsum_le5 : ∑ a ∈ H, (G.neighborFinset a ∩ Z).card ≤ 5 := by
      calc ∑ a ∈ H, (G.neighborFinset a ∩ Z).card
          ≤ ∑ _a ∈ H, 1 := Finset.sum_le_sum fun a ha ↦ Nat.lt_succ_iff.mp (hle1 a ha)
        _ = H.card := by simp
        _ = 5 := hH_card
    omega
  obtain ⟨astar, hastar, hge2⟩ := hex_ge2
  have hsplit : ∑ a ∈ H, (G.neighborFinset a ∩ Z).card =
      (G.neighborFinset astar ∩ Z).card +
        ∑ b ∈ H.erase astar, (G.neighborFinset b ∩ Z).card := by
    rw [← Finset.add_sum_erase H _ hastar]
  have hrem_ge4 : 4 ≤ ∑ b ∈ H.erase astar, (G.neighborFinset b ∩ Z).card := by
    calc 4 = (H.erase astar).card := by rw [Finset.card_erase_of_mem hastar, hH_card]
      _ = ∑ _b ∈ H.erase astar, 1 := by simp
      _ ≤ ∑ b ∈ H.erase astar, (G.neighborFinset b ∩ Z).card :=
        Finset.sum_le_sum fun b hb ↦ hH_ge1 b (Finset.mem_of_mem_erase hb)
  have hastar_eq2 : (G.neighborFinset astar ∩ Z).card = 2 := by omega
  refine ⟨astar, hastar, hastar_eq2, fun b hb hne ↦ ?_⟩
  by_contra hb_ne1
  have hb_ge2 : 2 ≤ (G.neighborFinset b ∩ Z).card := by have := hH_ge1 b hb; omega
  have hlt : 4 < ∑ c ∈ H.erase astar, (G.neighborFinset c ∩ Z).card := by
    calc 4 = ∑ _c ∈ H.erase astar, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hastar, hH_card]
      _ < ∑ c ∈ H.erase astar, (G.neighborFinset c ∩ Z).card :=
          Finset.sum_lt_sum (fun c hc ↦ hH_ge1 c (Finset.mem_of_mem_erase hc))
            ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, hb_ge2⟩
  omega

private lemma twelve_nonsplit_pair_contra [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset V} {z1 z2 z3 a1 a2 a4 a5 : V}
    (hZ_deg_H : ∀ z ∈ ({z1, z2, z3} : Finset V), (G.neighborFinset z ∩ H).card = 2)
    (ha1_H : a1 ∈ H) (ha2_H : a2 ∈ H) (ha4_H : a4 ∈ H) (ha5_H : a5 ∈ H)
    (ha1_n4 : a1 ≠ a4) (ha1_n5 : a1 ≠ a5) (ha2_n4 : a2 ≠ a4) (ha2_n5 : a2 ≠ a5)
    (hlem_c2 : ¬ ∃ i : Fin 3,
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a1, a2} : Finset V)).card = 1 ∧
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a4, a5} : Finset V)).card = 1)
    {z u v : V} (hz : z ∈ ({z1, z2, z3} : Finset V))
    (hu : u ∈ ({a1, a2} : Finset V)) (hv : v ∈ ({a4, a5} : Finset V))
    (hzu : G.Adj z u) (hzv : G.Adj z v) : False := by
  have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset z ∩ H := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hzu, ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ha1_H
      · rw [Finset.mem_singleton] at hu'; subst hu'; exact ha2_H
    · rw [Finset.mem_singleton] at hw'; subst hw'
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hzv, ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ha4_H
      · rw [Finset.mem_singleton] at hv'; subst hv'; exact ha5_H
  have hdisj_12_45 : Disjoint ({a1, a2} : Finset V) {a4, a5} := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    exacts [ha1_n4 (h1.symm.trans h2), ha1_n5 (h1.symm.trans h2),
      ha2_n4 (h1.symm.trans h2), ha2_n5 (h1.symm.trans h2)]
  have hu_ne_v : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj_12_45 hu (heq ▸ hv)
  have heq_zH : G.neighborFinset z ∩ H = {u, v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hZ_deg_H z hz, Finset.card_pair hu_ne_v])).symm
  have h1_eq : G.neighborFinset z ∩ ({a1, a2} : Finset V) = {u} := by
    ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨hwz, hw12⟩ ↦ ?_, fun h ↦ ⟨h ▸ (mem_neighborFinset G z u).mpr hzu, h ▸ hu⟩⟩
    have hwH : w ∈ H := by
      rcases Finset.mem_insert.mp hw12 with rfl | hw'
      · exact ha1_H
      · rw [Finset.mem_singleton] at hw'; subst hw'; exact ha2_H
    rcases Finset.mem_insert.mp (heq_zH ▸ Finset.mem_inter.mpr ⟨hwz, hwH⟩) with hwu | hw_v
    · exact hwu
    · rw [Finset.mem_singleton] at hw_v
      exact (Finset.disjoint_left.mp hdisj_12_45 hw12 (hw_v ▸ hv)).elim
  have h2_eq : G.neighborFinset z ∩ ({a4, a5} : Finset V) = {v} := by
    ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨hwz, hw45⟩ ↦ ?_, fun h ↦ ⟨h ▸ (mem_neighborFinset G z v).mpr hzv, h ▸ hv⟩⟩
    have hwH : w ∈ H := by
      rcases Finset.mem_insert.mp hw45 with rfl | hw'
      · exact ha4_H
      · rw [Finset.mem_singleton] at hw'; subst hw'; exact ha5_H
    rcases Finset.mem_insert.mp (heq_zH ▸ Finset.mem_inter.mpr ⟨hwz, hwH⟩) with hwu | hw_v
    · exact (Finset.disjoint_left.mp hdisj_12_45 (hwu ▸ hu) hw45).elim
    · rw [Finset.mem_singleton] at hw_v; exact hw_v
  apply hlem_c2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hcard1 : (G.neighborFinset z ∩ ({a1, a2} : Finset V)).card = 1 := by
    rw [h1_eq, Finset.card_singleton]
  have hcard2 : (G.neighborFinset z ∩ ({a4, a5} : Finset V)).card = 1 := by
    rw [h2_eq, Finset.card_singleton]
  rcases hz with hz1 | hz2 | hz3
  · rw [hz1] at hcard1 hcard2; exact ⟨0, hcard1, hcard2⟩
  · rw [hz2] at hcard1 hcard2; exact ⟨1, hcard1, hcard2⟩
  · rw [hz3] at hcard1 hcard2; exact ⟨2, hcard1, hcard2⟩

private lemma twelve_nonsplit_all_cases_contra [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith 12 4 0 (sqsrGradeThreeTuple 4))
    {H : Finset V} {x y x1 y1 z1 z2 z3 a1 a2 a3 a4 a5 : V}
    (hx1z1 : x1 ≠ z1) (hx1z2 : x1 ≠ z2) (hx1z3 : x1 ≠ z3)
    (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1z3 : y1 ≠ z3)
    (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (ha12 : a1 ≠ a2) (ha45 : a4 ≠ a5)
    (ha1_n4 : a1 ≠ a4) (ha1_n5 : a1 ≠ a5) (ha2_n4 : a2 ≠ a4) (ha2_n5 : a2 ≠ a5)
    (ha3_n1 : a3 ≠ a1) (ha3_n2 : a3 ≠ a2) (ha3_n4 : a3 ≠ a4) (ha3_n5 : a3 ≠ a5)
    (hH_def : H = Finset.univ \ {x, y, x1, y1, z1, z2, z3})
    (hH_card : H.card = 5)
    (ha1_H : a1 ∈ H) (ha2_H : a2 ∈ H) (ha3_H : a3 ∈ H) (ha4_H : a4 ∈ H) (ha5_H : a5 ∈ H)
    (hx_eq : G.neighborFinset x = {x1, z1, z2, z3})
    (hy_eq : G.neighborFinset y = {y1, z1, z2, z3})
    (hx1_adj_y1 : G.Adj x1 y1)
    (hx1a1 : G.Adj x1 a1) (hx1a2 : G.Adj x1 a2) (hy1a4 : G.Adj y1 a4) (hy1a5 : G.Adj y1 a5)
    (ha3_nadj_x1 : ¬ G.Adj a3 x1) (ha3_nadj_y1 : ¬ G.Adj a3 y1)
    (ha4_nadj_x1 : ¬ G.Adj a4 x1) (ha5_nadj_x1 : ¬ G.Adj a5 x1)
    (ha1_nadj_y1 : ¬ G.Adj a1 y1) (ha2_nadj_y1 : ¬ G.Adj a2 y1)
    (hZ_deg_H : ∀ z ∈ ({z1, z2, z3} : Finset V), (G.neighborFinset z ∩ H).card = 2)
    (hlem_c2 : ¬ ∃ i : Fin 3,
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a1, a2} : Finset V)).card = 1 ∧
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a4, a5} : Finset V)).card = 1) :
    False := by
  let Z : Finset V := {z1, z2, z3}
  have hZ_card : Z.card = 3 := by
    simp only [Z]
    rw [Finset.card_insert_of_notMem (by simp [hz12, hz13]),
      Finset.card_insert_of_notMem (by simp [hz23]), Finset.card_singleton]
  have hH_ge1 : ∀ a ∈ H, 1 ≤ (G.neighborFinset a ∩ Z).card := by
    intro a ha
    have hdisj := sqsrGradeThree_twelve_adj_Z_nonempty hG hx_eq hy_eq hx1_adj_y1
      (Finset.mem_sdiff.mp (hH_def ▸ ha)).2
    refine Nat.succ_le_iff.mpr (Finset.card_pos.mpr ?_)
    rcases hdisj with hz | hz | hz
    · exact ⟨z1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a z1).mpr hz, by simp [Z]⟩⟩
    · exact ⟨z2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a z2).mpr hz, by simp [Z]⟩⟩
    · exact ⟨z3, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a z3).mpr hz, by simp [Z]⟩⟩
  obtain ⟨astar, hastar_H, hastar_deg2, hother_deg1⟩ :=
    twelve_unique_deg2_in_H hH_card hZ_card hZ_deg_H hH_ge1
  have hcontra_c2 : ∀ {z u v : V}, z ∈ Z → u ∈ ({a1, a2} : Finset V) →
      v ∈ ({a4, a5} : Finset V) → G.Adj z u → G.Adj z v → False :=
    fun hz hu hv hzu hzv ↦ twelve_nonsplit_pair_contra hZ_deg_H ha1_H ha2_H ha4_H ha5_H
      ha1_n4 ha1_n5 ha2_n4 ha2_n5 hlem_c2 hz hu hv hzu hzv
  have ha1_nadj_a2 := sqsrGradeThree_nadj_of_commonNeighbor hG hx1a1.symm hx1a2.symm
  have ha4_nadj_a5 := sqsrGradeThree_nadj_of_commonNeighbor hG hy1a4.symm hy1a5.symm
  have hH_eq5 : H = {a1, a2, a3, a4, a5} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h <;> rw [h] <;> assumption
    · rw [hH_card, Finset.card_insert_of_notMem (by simp [ha12, ha3_n1.symm, ha1_n4, ha1_n5]),
        Finset.card_insert_of_notMem (by simp [ha3_n2.symm, ha2_n4, ha2_n5]),
        Finset.card_insert_of_notMem (by simp [ha3_n4, ha3_n5]),
        Finset.card_insert_of_notMem (by simp [ha45]), Finset.card_singleton]
  have hnot_R : ∀ a ∈ H, a ≠ x ∧ a ≠ y ∧ a ≠ x1 ∧ a ≠ y1 ∧ a ≠ z1 ∧ a ≠ z2 ∧ a ≠ z3 := by
    intro a ha
    have hm := (Finset.mem_sdiff.mp (hH_def ▸ ha)).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hm
  have hH_nadj_x : ∀ a ∈ H, ¬ G.Adj a x := fun a ha hadj ↦ by
    have hm := (mem_neighborFinset G x a).mpr hadj.symm
    rw [hx_eq] at hm; simp [hnot_R a ha] at hm
  have hH_nadj_y : ∀ a ∈ H, ¬ G.Adj a y := fun a ha hadj ↦ by
    have hm := (mem_neighborFinset G y a).mpr hadj.symm
    rw [hy_eq] at hm; simp [hnot_R a ha] at hm
  have hdisj_ZH : Disjoint Z H := by
    rw [Finset.disjoint_left]; intro z hzZ hzH
    have hz_nr := hnot_R z hzH
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hzZ
    rcases hzZ with h | h | h
    exacts [hz_nr.2.2.2.2.1 h, hz_nr.2.2.2.2.2.1 h, hz_nr.2.2.2.2.2.2 h]
  have hH_sub_5 : ∀ w ∈ H, w = a1 ∨ w = a2 ∨ w = a3 ∨ w = a4 ∨ w = a5 := fun w hw ↦ by
    rw [hH_eq5] at hw; simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
  have hnotH_split : ∀ w : V, w ∉ H → w = x ∨ w = y ∨ w = x1 ∨ w = y1 ∨ w ∈ Z := fun w hw ↦ by
    rw [hH_def] at hw
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not, Z,
      Finset.mem_insert, Finset.mem_singleton] using hw
  have hnd_H : [a1, a2, a3, a4, a5].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ha12, ha3_n1.symm, ha1_n4, ha1_n5⟩, ⟨ha3_n2.symm, ha2_n4, ha2_n5⟩,
      ⟨ha3_n4, ha3_n5⟩, ha45⟩
  have hx1_nZ : x1 ∉ Z := by simp [Z, hx1z1, hx1z2, hx1z3]
  have hy1_nZ : y1 ∉ Z := by simp [Z, hy1z1, hy1z2, hy1z3]
  have hx1_nH : x1 ∉ H := by simp [hH_def]
  have hy1_nH : y1 ∉ H := by simp [hH_def]
  have ha1_d1 := hother_deg1 a1 ha1_H
  have ha2_d1 := hother_deg1 a2 ha2_H
  have ha3_d1 := hother_deg1 a3 ha3_H
  have ha4_d1 := hother_deg1 a4 ha4_H
  have ha5_d1 := hother_deg1 a5 ha5_H
  have hastar_mem : astar ∈ ({a1, a2, a3, a4, a5} : Finset V) := hH_eq5 ▸ hastar_H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hastar_mem
  have h_pair_nadj : ∀ {b p0 : V}, (p0 = y1 ∨ p0 = x1) → ¬ G.Adj b p0 →
      ∀ p q : V, p ∈ ({x1, y1} : Finset V) → q ∈ ({x1, y1} : Finset V) →
        p ≠ q → G.Adj b p → ¬ G.Adj b q := by
    intro b p0 hp0 hnb p q hp hq hpq hbp hbq
    rcases Finset.mem_insert.mp hp with rfl | hp' <;>
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact hpq rfl
    · rw [Finset.mem_singleton] at hq'; subst hq'
      exact hp0.elim (fun h ↦ hnb (h ▸ hbq)) (fun h ↦ hnb (h ▸ hbp))
    · rw [Finset.mem_singleton] at hp'; subst hp'
      exact hp0.elim (fun h ↦ hnb (h ▸ hbp)) (fun h ↦ hnb (h ▸ hbq))
    · rw [Finset.mem_singleton] at hp' hq'; exact hpq (hp'.trans hq'.symm)
  rcases hastar_mem with hs | hs | hs | hs | hs
  · rw [hs] at hastar_deg2 ha2_d1 ha3_d1 ha4_d1 ha5_d1
    exact sqsrGradeThree_twelve_case1_contra hG hZ_card hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH
      ha2_H ha3_H ha4_H ha5_H ha2_n4 ha2_n5 ha3_n4 ha3_n5 ha45
      hastar_deg2 (ha2_d1 ha12.symm) (ha3_d1 ha3_n1) (ha4_d1 ha1_n4.symm) (ha5_d1 ha1_n5.symm)
      ha1_nadj_a2 ha3_nadj_x1 ha3_nadj_y1 (Or.inl hx1a2.symm) (h_pair_nadj (Or.inl rfl) ha2_nadj_y1)
      hH_sub_5 hnotH_split
      (fun z hz hzb1 hzb45 ↦ hzb45.elim
        (hcontra_c2 hz (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) hzb1)
        (hcontra_c2 hz (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hzb1))
  · rw [hs] at hastar_deg2 ha1_d1 ha3_d1 ha4_d1 ha5_d1
    exact sqsrGradeThree_twelve_case1_contra hG hZ_card hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH
      ha1_H ha3_H ha4_H ha5_H ha1_n4 ha1_n5 ha3_n4 ha3_n5 ha45
      hastar_deg2 (ha1_d1 ha12) (ha3_d1 ha3_n2) (ha4_d1 ha2_n4.symm) (ha5_d1 ha2_n5.symm)
      (fun h ↦ ha1_nadj_a2 h.symm) ha3_nadj_x1 ha3_nadj_y1 (Or.inl hx1a1.symm)
      (h_pair_nadj (Or.inl rfl) ha1_nadj_y1)
      (fun w hw ↦ by
        rcases hH_sub_5 w hw with h | h | h | h | h
        exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))])
      hnotH_split
      (fun z hz hzb1 hzb45 ↦ hzb45.elim
        (hcontra_c2 hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _) hzb1)
        (hcontra_c2 hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hzb1))
  · rw [hs] at hastar_deg2 ha1_d1 ha2_d1 ha4_d1 ha5_d1
    exact sqsrGradeThree_twelve_case2_contra hG rfl hx1_nZ hy1_nZ hx1_nH hy1_nH
      hz12 hz13 hz23 hnd_H hZ_deg_H hH_nadj_x hH_nadj_y
      hdisj_ZH ha1_H ha2_H ha3_H ha4_H ha5_H
      (ha1_d1 ha3_n1.symm) (ha2_d1 ha3_n2.symm) hastar_deg2
      (ha4_d1 ha3_n4.symm) (ha5_d1 ha3_n5.symm)
      ha1_nadj_a2 ha4_nadj_a5 ha3_nadj_x1 ha3_nadj_y1
      ha4_nadj_x1 ha5_nadj_x1 ha1_nadj_y1 ha2_nadj_y1
      hx1a1 hx1a2 hy1a4 hy1a5 hH_sub_5 hnotH_split hcontra_c2
  · rw [hs] at hastar_deg2 ha1_d1 ha2_d1 ha3_d1 ha5_d1
    exact sqsrGradeThree_twelve_case1_contra hG hZ_card hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH
      ha5_H ha3_H ha1_H ha2_H ha1_n5.symm ha2_n5.symm ha3_n1 ha3_n2 ha12
      hastar_deg2 (ha5_d1 ha45.symm) (ha3_d1 ha3_n4) (ha1_d1 ha1_n4) (ha2_d1 ha2_n4)
      ha4_nadj_a5 ha3_nadj_x1 ha3_nadj_y1 (Or.inr hy1a5.symm)
      (h_pair_nadj (Or.inr rfl) ha5_nadj_x1)
      (fun w hw ↦ by
        rcases hH_sub_5 w hw with h | h | h | h | h
        exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
          Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h)])
      hnotH_split
      (fun z hz hzb1 hzb45 ↦ hzb45.elim
        (fun hzb4 ↦ hcontra_c2 hz (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _) hzb4 hzb1)
        (fun hzb5 ↦ hcontra_c2 hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _) hzb5 hzb1))
  · rw [hs] at hastar_deg2 ha1_d1 ha2_d1 ha3_d1 ha4_d1
    exact sqsrGradeThree_twelve_case1_contra hG hZ_card hZ_deg_H hH_nadj_x hH_nadj_y hdisj_ZH
      ha4_H ha3_H ha1_H ha2_H ha1_n4.symm ha2_n4.symm ha3_n1 ha3_n2 ha12
      hastar_deg2 (ha4_d1 ha45) (ha3_d1 ha3_n5) (ha1_d1 ha1_n5) (ha2_d1 ha2_n5)
      (fun h ↦ ha4_nadj_a5 h.symm) ha3_nadj_x1 ha3_nadj_y1 (Or.inr hy1a4.symm)
      (h_pair_nadj (Or.inr rfl) ha4_nadj_x1)
      (fun w hw ↦ by
        rcases hH_sub_5 w hw with h | h | h | h | h
        exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
          Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inl h])
      hnotH_split
      (fun z hz hzb1 hzb45 ↦ hzb45.elim
        (fun hzb4 ↦ hcontra_c2 hz (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hzb4 hzb1)
        (fun hzb5 ↦ hcontra_c2 hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hzb5 hzb1))

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` achieving `n = k ^ 2 - 4` is
isomorphic to `sqsrG2`. -/
theorem sqsrGradeThree_iso_sqsrG2_of_eq_sq_sub_four
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k)
    (hn : n = k ^ 2 - 4) : Nonempty (G ≃g sqsrG2) := by
  classical
  have hk4 : k = 4 := sqsrGradeThree_eq_four_of_upper_band hG hk (by omega) (by omega)
  subst hk4
  have hn12 : n = 12 := by omega
  subst hn12
  obtain ⟨x, y, x1, y1, z1, z2, z3, hxy, hxx1, hxy1, hxz1, hxz2, hxz3,
    hyx1, hyy1, hyz1, hyz2, hyz3, hx1y1, hx1z1, hx1z2, hx1z3,
    hy1z1, hy1z2, hy1z3, hz12, hz13, hz23, _hxy_na, hx1_adj_y1, hx_eq, hy_eq⟩ :=
    sqsrGradeThree_four_decomp hG
  let R : Finset V := {x, y, x1, y1, z1, z2, z3}
  let H : Finset V := Finset.univ \ R
  have hR_card : R.card = 7 := by
    simp only [R]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxx1, hxy1, hxz1, hxz2, hxz3]),
      Finset.card_insert_of_notMem (by simp [hyx1, hyy1, hyz1, hyz2, hyz3]),
      Finset.card_insert_of_notMem (by simp [hx1y1, hx1z1, hx1z2, hx1z3]),
      Finset.card_insert_of_notMem (by simp [hy1z1, hy1z2, hy1z3]),
      Finset.card_insert_of_notMem (by simp [hz12, hz13]),
      Finset.card_insert_of_notMem (by simp [hz23]), Finset.card_singleton]
  have hH_card : H.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
      hG.isQSRWith.card_eq, hR_card]
  have hx1_deg_H : (G.neighborFinset x1 ∩ H).card = 2 :=
    sqsrGradeThree_four_x1_deg_H hG hxy1 hx1y1 hx1z1 hx1z2 hx1z3 hx1_adj_y1 hx_eq hy_eq
  have hy1_deg_H : (G.neighborFinset y1 ∩ H).card = 2 :=
    sqsrGradeThree_four_y1_deg_H hG hyx1 hx1y1 hy1z1 hy1z2 hy1z3 hx1_adj_y1 hx_eq hy_eq
  have hdisj_x1y1 : Disjoint (G.neighborFinset x1 ∩ H) (G.neighborFinset y1 ∩ H) :=
    Finset.disjoint_left.mpr fun w hwx hwy ↦
      sqsrGradeThree_nadj_of_commonNeighbor hG
        ((mem_neighborFinset G x1 w).mp (Finset.mem_inter.mp hwx).1)
        ((mem_neighborFinset G y1 w).mp (Finset.mem_inter.mp hwy).1) hx1_adj_y1
  obtain ⟨a1, a2, ha12, hNx1_eq⟩ := Finset.card_eq_two.mp hx1_deg_H
  obtain ⟨a4, a5, ha45, hNy1_eq⟩ := Finset.card_eq_two.mp hy1_deg_H
  have hrem_card : (H \ (G.neighborFinset x1 ∩ H ∪ G.neighborFinset y1 ∩ H)).card = 1 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right),
      Finset.card_union_of_disjoint hdisj_x1y1, hH_card, hx1_deg_H, hy1_deg_H]
  obtain ⟨a3, ha3_eq⟩ := Finset.card_eq_one.mp hrem_card
  have ha1_in : a1 ∈ G.neighborFinset x1 ∩ H := hNx1_eq ▸ Finset.mem_insert_self _ _
  have ha2_in : a2 ∈ G.neighborFinset x1 ∩ H :=
    hNx1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha4_in : a4 ∈ G.neighborFinset y1 ∩ H := hNy1_eq ▸ Finset.mem_insert_self _ _
  have ha5_in : a5 ∈ G.neighborFinset y1 ∩ H :=
    hNy1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha3_in : a3 ∈ H \ (G.neighborFinset x1 ∩ H ∪ G.neighborFinset y1 ∩ H) :=
    ha3_eq ▸ Finset.mem_singleton_self a3
  have ha1_H : a1 ∈ H := (Finset.mem_inter.mp ha1_in).2
  have ha2_H : a2 ∈ H := (Finset.mem_inter.mp ha2_in).2
  have ha3_H : a3 ∈ H := (Finset.mem_sdiff.mp ha3_in).1
  have ha4_H : a4 ∈ H := (Finset.mem_inter.mp ha4_in).2
  have ha5_H : a5 ∈ H := (Finset.mem_inter.mp ha5_in).2
  have ha1_n4 : a1 ≠ a4 := fun h ↦ Finset.disjoint_left.mp hdisj_x1y1 ha1_in (h ▸ ha4_in)
  have ha1_n5 : a1 ≠ a5 := fun h ↦ Finset.disjoint_left.mp hdisj_x1y1 ha1_in (h ▸ ha5_in)
  have ha2_n4 : a2 ≠ a4 := fun h ↦ Finset.disjoint_left.mp hdisj_x1y1 ha2_in (h ▸ ha4_in)
  have ha2_n5 : a2 ≠ a5 := fun h ↦ Finset.disjoint_left.mp hdisj_x1y1 ha2_in (h ▸ ha5_in)
  have ha3_n1 : a3 ≠ a1 := fun h ↦
    (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_left _ (h ▸ ha1_in))
  have ha3_n2 : a3 ≠ a2 := fun h ↦
    (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_left _ (h ▸ ha2_in))
  have ha3_n4 : a3 ≠ a4 := fun h ↦
    (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_right _ (h ▸ ha4_in))
  have ha3_n5 : a3 ≠ a5 := fun h ↦
    (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_right _ (h ▸ ha5_in))
  have hnot_R : ∀ a ∈ H, a ≠ x ∧ a ≠ y ∧ a ≠ x1 ∧ a ≠ y1 ∧ a ≠ z1 ∧ a ≠ z2 ∧ a ≠ z3 := fun a ha ↦ by
    simpa only [R, Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp ha).2
  have ha1_nr := hnot_R a1 ha1_H
  have ha2_nr := hnot_R a2 ha2_H
  have ha3_nr := hnot_R a3 ha3_H
  have ha4_nr := hnot_R a4 ha4_H
  have ha5_nr := hnot_R a5 ha5_H
  have hdist : [x, y, x1, y1, z1, z2, z3, a1, a2, a3, a4, a5].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hxy, hxx1, hxy1, hxz1, hxz2, hxz3, ha1_nr.1.symm, ha2_nr.1.symm, ha3_nr.1.symm,
        ha4_nr.1.symm, ha5_nr.1.symm⟩,
      ⟨hyx1, hyy1, hyz1, hyz2, hyz3, ha1_nr.2.1.symm, ha2_nr.2.1.symm, ha3_nr.2.1.symm,
        ha4_nr.2.1.symm, ha5_nr.2.1.symm⟩,
      ⟨hx1y1, hx1z1, hx1z2, hx1z3, ha1_nr.2.2.1.symm, ha2_nr.2.2.1.symm, ha3_nr.2.2.1.symm,
        ha4_nr.2.2.1.symm, ha5_nr.2.2.1.symm⟩,
      ⟨hy1z1, hy1z2, hy1z3, ha1_nr.2.2.2.1.symm, ha2_nr.2.2.2.1.symm, ha3_nr.2.2.2.1.symm,
        ha4_nr.2.2.2.1.symm, ha5_nr.2.2.2.1.symm⟩,
      ⟨hz12, hz13, ha1_nr.2.2.2.2.1.symm, ha2_nr.2.2.2.2.1.symm, ha3_nr.2.2.2.2.1.symm,
        ha4_nr.2.2.2.2.1.symm, ha5_nr.2.2.2.2.1.symm⟩,
      ⟨hz23, ha1_nr.2.2.2.2.2.1.symm, ha2_nr.2.2.2.2.2.1.symm, ha3_nr.2.2.2.2.2.1.symm,
        ha4_nr.2.2.2.2.2.1.symm, ha5_nr.2.2.2.2.2.1.symm⟩,
      ⟨ha1_nr.2.2.2.2.2.2.symm, ha2_nr.2.2.2.2.2.2.symm, ha3_nr.2.2.2.2.2.2.symm,
        ha4_nr.2.2.2.2.2.2.symm, ha5_nr.2.2.2.2.2.2.symm⟩,
      ⟨ha12, ha3_n1.symm, ha1_n4, ha1_n5⟩,
      ⟨ha3_n2.symm, ha2_n4, ha2_n5⟩,
      ⟨ha3_n4, ha3_n5⟩,
      ha45⟩
  have hx1a1 : G.Adj x1 a1 := (mem_neighborFinset G x1 a1).mp (Finset.mem_inter.mp ha1_in).1
  have hx1a2 : G.Adj x1 a2 := (mem_neighborFinset G x1 a2).mp (Finset.mem_inter.mp ha2_in).1
  have hy1a4 : G.Adj y1 a4 := (mem_neighborFinset G y1 a4).mp (Finset.mem_inter.mp ha4_in).1
  have hy1a5 : G.Adj y1 a5 := (mem_neighborFinset G y1 a5).mp (Finset.mem_inter.mp ha5_in).1
  by_cases hlem_c2 : ∃ i : Fin 3,
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a1, a2} : Finset V)).card = 1 ∧
      (G.neighborFinset (![z1, z2, z3] i) ∩ ({a4, a5} : Finset V)).card = 1
  · exact sqsrGradeThree_twelve_iso_sqsrG2_of_split hG hdist hx_eq hy_eq hx1_adj_y1
      hx1a1 hx1a2 hy1a4 hy1a5 hlem_c2
  · exact False.elim (twelve_nonsplit_all_cases_contra hG hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
      hz12 hz13 hz23 ha12 ha45 ha1_n4 ha1_n5 ha2_n4 ha2_n5 ha3_n1 ha3_n2 ha3_n4 ha3_n5
      rfl hH_card ha1_H ha2_H ha3_H ha4_H ha5_H hx_eq hy_eq hx1_adj_y1 hx1a1 hx1a2 hy1a4 hy1a5
      (fun hadj ↦ (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 a3).mpr hadj.symm, ha3_H⟩)))
      (fun hadj ↦ (Finset.mem_sdiff.mp ha3_in).2 (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G y1 a3).mpr hadj.symm, ha3_H⟩)))
      (fun hadj ↦ Finset.disjoint_left.mp hdisj_x1y1
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 a4).mpr hadj.symm, ha4_H⟩) ha4_in)
      (fun hadj ↦ Finset.disjoint_left.mp hdisj_x1y1
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x1 a5).mpr hadj.symm, ha5_H⟩) ha5_in)
      (fun hadj ↦ Finset.disjoint_left.mp hdisj_x1y1 ha1_in
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G y1 a1).mpr hadj.symm, ha1_H⟩))
      (fun hadj ↦ Finset.disjoint_left.mp hdisj_x1y1 ha2_in
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G y1 a2).mpr hadj.symm, ha2_H⟩))
      (fun z hz ↦ sqsrGradeThree_four_z_deg_H hG hxy hx1z1 hx1z2 hx1z3 hy1z1 hy1z2 hy1z3
        hx_eq hy_eq hz)
      hlem_c2)

end UpperExtremal

end Papers.arxiv_2105_11787
