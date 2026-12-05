module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Pandey, Vibha Sahlot, "Role
   Coloring Bipartite Graphs", arXiv:2102.01124, https://arxiv.org/abs/2102.01124. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2102_01124.BipartiteChainGraphs
public import Papers.arxiv_2102_01124.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Section 4 (Part 2): Polynomial-Time Decidability on Bipartite Chain Graphs

Formalization of the polynomial-time recognition and decision algorithm in **Theorem 4.1**
(`\label{thm:bichain}`, `main.tex:549`) of Sukanya Pandey and Vibha Sahlot,
*Role Coloring Bipartite Graphs* (`arXiv:2102.01124`).

## Main results

* `Papers.arxiv_2102_01124.hasKRoleColoring_three_iff_degree_of_isBipartiteChain`
* `Papers.arxiv_2102_01124.isBipartiteChain_iff_noC3_noC5_twoK2Free`
* `Papers.arxiv_2102_01124.BipartiteChainThreeRoleColoring_mem_P` (Theorem 4.1, in `P`)
-/

public section

namespace Papers.arxiv_2102_01124

universe u

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Degree characterization & forbidden-walk characterization for polynomial-time recognition -/

/-- For any finite bipartite chain graph `G`, `G` admits a $3$-role coloring iff `|V| ≥ 3` and `G`
is not a connected graph with exactly two vertices of degree `≥ 2`, at least one of which has
degree `2`. -/
theorem hasKRoleColoring_three_iff_degree_of_isBipartiteChain {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hchain : IsBipartiteChain G) :
    HasKRoleColoring G 3 ↔
      3 ≤ Fintype.card V ∧
        ¬(G.Connected ∧
          (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card = 2 ∧
          ∃ v : V, G.degree v = 2) := by
  classical
  by_cases hcard : 3 ≤ Fintype.card V
  · obtain ⟨X, Y, hG⟩ := hchain
    have hsum := ncard_add_ncard_eq_card hG.1
    have hfree := (isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG
    rw [hasKRoleColoring_three_iff_of_isBipartiteChainWith G hG hcard]
    simp only [hcard, true_and]
    set hi : Finset V := Finset.univ.filter fun v ↦ 2 ≤ G.degree v
    constructor
    · -- Each of the 5 positive conditions rules out `(Connected ∧ hi.card = 2 ∧ ∃ v, deg v = 2)`.
      rintro (hdisc | (hX1 | hY1) | (⟨hX2, hXu⟩ | ⟨hY2, hYu⟩) |
          (⟨hX2, hY2, hT2⟩ | ⟨hY2, hX2, hT2⟩) | ⟨hX3, hY3⟩) ⟨hconn, hhi2, v2, hv2⟩
      · exact hdisc hconn
      · -- `|X| = 1`: every `y ∈ Y` has `deg y ≤ |X| = 1`, so `hi ⊆ X`, hence `hi.card ≤ 1`.
        have hsub : hi ⊆ X.toFinset := fun z hz ↦ by
          have hz2 : 2 ≤ G.degree z := (Finset.mem_filter.mp hz).2
          by_contra hzX
          have hzY : z ∈ Y :=
            (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_left
              (fun h ↦ hzX (Set.mem_toFinset.mpr h))
          have hN : G.neighborFinset z ⊆ X.toFinset := fun w hw ↦
            Set.mem_toFinset.mpr (adj_mem_other_right hG.1 hzY
              (SimpleGraph.Adj.symm ((G.mem_neighborFinset _ _).mp hw)))
          have hle : G.degree z ≤ X.ncard := by
            rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hN
          omega
        have : hi.card ≤ X.ncard := by
          rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
        omega
      · -- `|Y| = 1`: symmetric.
        have hsub : hi ⊆ Y.toFinset := fun z hz ↦ by
          have hz2 : 2 ≤ G.degree z := (Finset.mem_filter.mp hz).2
          by_contra hzY
          have hzX : z ∈ X :=
            (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_right
              (fun h ↦ hzY (Set.mem_toFinset.mpr h))
          have hN : G.neighborFinset z ⊆ Y.toFinset := fun w hw ↦
            Set.mem_toFinset.mpr
              (adj_mem_other_left hG.1 hzX ((G.mem_neighborFinset _ _).mp hw))
          have hle : G.degree z ≤ Y.ncard := by
            rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hN
          omega
        have : hi.card ≤ Y.ncard := by
          rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
        omega
      · -- `|X| = 2`, both universal: every vertex in `Y` has degree `2`, and if `|Y| ≥ 2` then
        -- every vertex in `X` has degree `|Y| ≥ 2`, so `hi = univ`, `hi.card ≥ 3`.
        by_cases hY1 : Y.ncard = 1
        · have hsub : hi ⊆ Y.toFinset := fun z hz ↦ by
            have hz2 : 2 ≤ G.degree z := (Finset.mem_filter.mp hz).2
            by_contra hzY
            have hzX : z ∈ X := (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_right
              (fun h ↦ hzY (Set.mem_toFinset.mpr h))
            have hle := degree_eq_ncard_of_universal G hG.1 (hXu hzX)
            omega
          have : hi.card ≤ Y.ncard := by
            rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
          omega
        · have hY2 : 2 ≤ Y.ncard := by
            obtain ⟨w, hw⟩ := exists_universal_of_connected (isBipartiteChainWith_symm hG)
              hconn (by omega)
            have : 1 ≤ Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨w, hw.1⟩
            omega
          have hall : hi = Finset.univ := by
            ext z
            simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y) with hzX | hzY
            · rw [degree_eq_ncard_of_universal G hG.1 (hXu hzX)]; omega
            · have hsub : X.toFinset ⊆ G.neighborFinset z := fun x hx ↦
                (G.mem_neighborFinset _ _).mpr
                  (SimpleGraph.Adj.symm ((hXu (Set.mem_toFinset.mp hx)).2 z hzY))
              have hle : X.ncard ≤ G.degree z := by
                rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
              omega
          rw [hall, Finset.card_univ] at hhi2; omega
      · -- `|Y| = 2`, both universal: symmetric.
        by_cases hX1 : X.ncard = 1
        · have hsub : hi ⊆ X.toFinset := fun z hz ↦ by
            have hz2 : 2 ≤ G.degree z := (Finset.mem_filter.mp hz).2
            by_contra hzX
            have hzY : z ∈ Y := (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_left
              (fun h ↦ hzX (Set.mem_toFinset.mpr h))
            have hle := degree_eq_ncard_of_universal G (isBipartition_symm hG.1) (hYu hzY)
            omega
          have : hi.card ≤ X.ncard := by
            rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
          omega
        · have hX2 : 2 ≤ X.ncard := by
            obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
            have : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨u, hu.1⟩
            omega
          have hall : hi = Finset.univ := by
            ext z
            simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y) with hzX | hzY
            · have hsub : Y.toFinset ⊆ G.neighborFinset z := fun y hy ↦
                (G.mem_neighborFinset _ _).mpr
                  (SimpleGraph.Adj.symm ((hYu (Set.mem_toFinset.mp hy)).2 z hzX))
              have hle : Y.ncard ≤ G.degree z := by
                rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_card hsub
              omega
            · rw [degree_eq_ncard_of_universal G (isBipartition_symm hG.1) (hYu hzY)]; omega
          rw [hall, Finset.card_univ] at hhi2; omega
      · -- `|X| = 2, |Y| > 2, |Y \ P_Y| ≥ 2`: `u ∈ U_X` AND `≥ 2` vertices of `Y \ P_Y` are in `hi`.
        obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
        obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := exists_distinct_of_two_le_ncard hT2
        have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G hfree (by omega)).mp hconn
        have hsub : ({u, t₁, t₂} : Finset V) ⊆ hi := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | hz | hz
          · rw [degree_eq_ncard_of_universal G hG.1 hu]; omega
          · rw [hz]; have := hdeg t₁; have hne1 : G.degree t₁ ≠ 1 := fun h ↦ ht₁.2 ⟨ht₁.1, h⟩
            omega
          · rw [hz]; have := hdeg t₂; have hne1 : G.degree t₂ ≠ 1 := fun h ↦ ht₂.2 ⟨ht₂.1, h⟩
            omega
        have hut1 : u ≠ t₁ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ ht₁.1)
        have hut2 : u ≠ t₂ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ ht₂.1)
        have h3 : ({u, t₁, t₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hut1, hut2]), Finset.card_pair ht12]
        have := Finset.card_le_card hsub
        omega
      · -- `|Y| = 2, |X| > 2, |X \ P_X| ≥ 2`: symmetric.
        obtain ⟨w, hw⟩ := exists_universal_of_connected (isBipartiteChainWith_symm hG)
          hconn (by omega)
        obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := exists_distinct_of_two_le_ncard hT2
        have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G hfree (by omega)).mp hconn
        have hsub : ({w, t₁, t₂} : Finset V) ⊆ hi := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | hz | hz
          · rw [degree_eq_ncard_of_universal G (isBipartition_symm hG.1) hw]; omega
          · rw [hz]; have := hdeg t₁; have hne1 : G.degree t₁ ≠ 1 := fun h ↦ ht₁.2 ⟨ht₁.1, h⟩
            omega
          · rw [hz]; have := hdeg t₂; have hne1 : G.degree t₂ ≠ 1 := fun h ↦ ht₂.2 ⟨ht₂.1, h⟩
            omega
        have hwt1 : w ≠ t₁ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 (h ▸ ht₁.1) hw.1
        have hwt2 : w ≠ t₂ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 (h ▸ ht₂.1) hw.1
        have h3 : ({w, t₁, t₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwt1, hwt2]), Finset.card_pair ht12]
        have := Finset.card_le_card hsub
        omega
      · -- `|X| ≥ 3, |Y| ≥ 3`: `u ∈ U_X` (deg `≥ 3`) and `w ∈ U_Y` (deg `≥ 3`) are distinct in `hi`,
        -- so `hi = {u, w}`, contradicting `v2 ∈ hi` having `deg v2 = 2`!
        obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
        obtain ⟨w, hw⟩ := exists_universal_of_connected (isBipartiteChainWith_symm hG)
          hconn (by omega)
        have huw : u ≠ w := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hw.1)
        have hdu : 3 ≤ G.degree u := by
          rw [degree_eq_ncard_of_universal G hG.1 hu]; omega
        have hdw : 3 ≤ G.degree w := by
          rw [degree_eq_ncard_of_universal G (isBipartition_symm hG.1) hw]; omega
        have hsub : ({u, w} : Finset V) ⊆ hi := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl <;> omega
        have heq : hi = {u, w} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huw]; omega)).symm
        have hv2_in : v2 ∈ hi := by
          simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq] at hv2_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_in
        rcases hv2_in with rfl | rfl <;> omega
    · -- Contrapositive: if none of the 5 conditions hold,
      -- then `Connected ∧ hi.card = 2 ∧ ∃ v, deg v = 2`.
      intro hnot
      by_contra hnone
      push Not at hnone
      obtain ⟨hconn, ⟨hXne1, hYne1⟩, ⟨hXu, hYu⟩, ⟨hXT, hYT⟩, hboth3⟩ := hnone
      have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G hfree (by omega)).mp hconn
      have hXpos : 1 ≤ X.ncard := by
        obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
        exact (Set.ncard_pos (Set.toFinite X)).mpr ⟨u, hu.1⟩
      have hYpos : 1 ≤ Y.ncard := by
        obtain ⟨w, hw⟩ :=
          exists_universal_of_connected (isBipartiteChainWith_symm hG) hconn (by omega)
        exact (Set.ncard_pos (Set.toFinite Y)).mpr ⟨w, hw.1⟩
      have hbuild : ∀ {A B : Set V}, IsBipartiteChainWith G A B →
          A.ncard = 2 → ¬(A ⊆ universalVertices G A B) → 2 ≤ B.ncard →
          (B \ pendantVertices G B).ncard ≤ 1 →
          hi.card = 2 ∧ ∃ v : V, G.degree v = 2 := by
        intro A B hAB hA2 hnotU hB2 hT1
        obtain ⟨u, hu⟩ := exists_universal_of_connected hAB hconn (by omega)
        have hAsub : (A \ {u}).ncard = 1 := by
          rw [Set.ncard_sdiff_singleton_of_mem hu.1]; omega
        obtain ⟨v, hvA, hvu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A \ {u}).ncard ≠ 0)
        have hvu' : v ≠ u := fun h ↦ hvu (Set.mem_singleton_iff.mpr h)
        have hAeq : A = {u, v} := by
          symm; apply Set.eq_of_subset_of_ncard_le
          · intro z hz; rcases hz with rfl | rfl; exacts [hu.1, hvA]
          · rw [hA2, Set.ncard_pair hvu'.symm]
          · exact Set.toFinite A
        obtain ⟨t, htN⟩ := Finset.card_pos.mp (hdeg v)
        rw [SimpleGraph.mem_neighborFinset] at htN
        have htB : t ∈ B := adj_mem_other_left hAB.1 hvA htN
        have ht_deg : G.degree t = 2 := by
          have hEq : G.neighborFinset t = {u, v} := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro htz
              have hzA : z ∈ A := adj_mem_other_right hAB.1 htB (SimpleGraph.Adj.symm htz)
              rwa [hAeq] at hzA
            · rintro (rfl | rfl)
              · exact SimpleGraph.Adj.symm (hu.2 t htB)
              · exact SimpleGraph.Adj.symm htN
          rw [SimpleGraph.degree, hEq, Finset.card_pair hvu'.symm]
        have hTeq : B \ pendantVertices G B = {t} := by
          symm; apply Set.eq_of_subset_of_ncard_le
          · intro z hz; rw [Set.mem_singleton_iff.mp hz]
            exact ⟨htB, fun hp ↦ absurd hp.2 (by omega)⟩
          · rw [Set.ncard_singleton]; exact hT1
          · exact Set.toFinite _
        have hv_deg : G.degree v = 1 := by
          have hEq : G.neighborFinset v = {t} := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hvz
              have hzB : z ∈ B := adj_mem_other_left hAB.1 hvA hvz
              have hz_notP : z ∉ pendantVertices G B := fun hp ↦ by
                have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset z := fun w hw ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hu.2 z hzB))
                  · exact (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm hvz)
                have h2 : 2 ≤ G.degree z := by
                  calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvu'.symm).symm
                    _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
                exact absurd hp.2 (by omega)
              have : z ∈ B \ pendantVertices G B := ⟨hzB, hz_notP⟩
              rwa [hTeq, Set.mem_singleton_iff] at this
            · rintro rfl; exact htN
          rw [SimpleGraph.degree, hEq, Finset.card_singleton]
        have hut : u ≠ t := fun h ↦ Set.disjoint_left.mp hAB.1.1.1 hu.1 (h ▸ htB)
        have hhi_eq : hi = {u, t} := by
          ext z
          simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hz2
            rcases (hAB.1.2 ▸ Set.mem_univ z : z ∈ A ∪ B) with hzA | hzB
            · rw [hAeq] at hzA
              rcases hzA with rfl | rfl
              · exact Or.inl rfl
              · omega
            · have hz_notP : z ∉ pendantVertices G B := fun hp ↦ absurd hp.2 (by omega)
              have : z ∈ B \ pendantVertices G B := ⟨hzB, hz_notP⟩
              rw [hTeq, Set.mem_singleton_iff] at this
              exact Or.inr this
          · rintro (rfl | rfl)
            · rw [degree_eq_ncard_of_universal G hAB.1 hu]; omega
            · omega
        exact ⟨by rw [hhi_eq, Finset.card_pair hut], t, ht_deg⟩
      by_cases hX2 : X.ncard = 2
      · by_cases hY2 : Y.ncard = 2
        · have hY_T1 : (Y \ pendantVertices G Y).ncard ≤ 1 := by
            by_contra hgt
            have hT2 : (Y \ pendantVertices G Y).ncard = 2 := by
              have hle := Set.ncard_le_ncard
                (Set.sdiff_subset (t := pendantVertices G Y)) (Set.toFinite Y)
              omega
            have hPY0 : pendantVertices G Y = ∅ := by
              have hEq : Y \ pendantVertices G Y = Y :=
                Set.eq_of_subset_of_ncard_le Set.sdiff_subset (by omega) (Set.toFinite Y)
              ext y
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hp
              have : y ∈ Y \ pendantVertices G Y := by rw [hEq]; exact hp.1
              exact this.2 hp
            apply hXu hX2
            intro x hxX
            refine ⟨hxX, fun y hyY ↦ ?_⟩
            have hdeg2 : 2 ≤ G.degree y := by
              have h1 := hdeg y
              have hne1 : G.degree y ≠ 1 := fun h ↦ by
                have : y ∈ pendantVertices G Y := ⟨hyY, h⟩
                rw [hPY0] at this; exact this
              omega
            have hsub : G.neighborFinset y ⊆ X.toFinset := fun z hz ↦
              Set.mem_toFinset.mpr (adj_mem_other_right hG.1 hyY
                (SimpleGraph.Adj.symm ((G.mem_neighborFinset _ _).mp hz)))
            have heq : G.neighborFinset y = X.toFinset :=
              Finset.eq_of_subset_of_card_le hsub
                (by rw [← Set.ncard_eq_toFinset_card', hX2]; exact hdeg2)
            exact SimpleGraph.Adj.symm
              ((G.mem_neighborFinset _ _).mp (heq ▸ Set.mem_toFinset.mpr hxX))
          have ⟨h1, h2⟩ := hbuild hG hX2 (hXu hX2) (by omega) hY_T1
          exact hnot ⟨hconn, h1, h2⟩
        · have ⟨h1, h2⟩ := hbuild hG hX2 (hXu hX2) (by omega) (hXT hX2 (by omega))
          exact hnot ⟨hconn, h1, h2⟩
      · have hXgt2 : 2 < X.ncard := by omega
        have hY2 : Y.ncard = 2 := by have := hboth3 (by omega); omega
        have ⟨h1, h2⟩ := hbuild (isBipartiteChainWith_symm hG) hY2 (hYu hY2) (by omega)
          (hYT hY2 hXgt2)
        exact hnot ⟨hconn, h1, h2⟩
  · -- `|V| < 3`: no surjection `V → Fin 3` exists!
    constructor
    · rintro ⟨α, hsurj, _⟩
      have hle : Fintype.card (Fin 3) ≤ Fintype.card V := Fintype.card_le_of_surjective α hsurj
      rw [Fintype.card_fin] at hle; omega
    · rintro ⟨h3, _⟩; exact (hcard h3).elim

private theorem not_odd_closed_walk_of_noC3_noC5_twoK2Free {V : Type u} {G : SimpleGraph V}
    (hno3 : ∀ a b c : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (hno5 : ∀ a b c d e : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a))
    (hfree : IsInducedTwoK2Free G) :
    ∀ {v : V} (p : G.Walk v v), ¬Odd p.length := by
  classical
  have hmain : ∀ L : ℕ, Odd L → ∀ {v : V} (p : G.Walk v v), p.length = L → False := by
    intro L
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro hodd v p hlen
      have hL_ne0 : L ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
      have hL_ne1 : L ≠ 1 := by
        intro h1
        rw [h1] at hlen
        cases p with
        | nil => simp at hlen
        | @cons _ u _ huv q =>
          cases q with
          | nil => exact G.loopless.irrefl v huv
          | cons _ _ => simp at hlen
      have hL_ne3 : L ≠ 3 := by
        intro h3
        rw [h3] at hlen
        cases p with
        | nil => simp at hlen
        | @cons _ b _ hab p1 =>
          cases p1 with
          | nil => simp at hlen
          | @cons _ c _ hbc p2 =>
            cases p2 with
            | nil => simp at hlen
            | @cons _ d _ hcd p3 =>
              cases p3 with
              | nil => exact hno3 v b c ⟨hab, hbc, hcd⟩
              | cons _ _ => simp at hlen
      have hL_ne5 : L ≠ 5 := by
        intro h5
        rw [h5] at hlen
        cases p with
        | nil => simp at hlen
        | @cons _ b _ hab p1 =>
          cases p1 with
          | nil => simp at hlen
          | @cons _ c _ hbc p2 =>
            cases p2 with
            | nil => simp at hlen
            | @cons _ d _ hcd p3 =>
              cases p3 with
              | nil => simp at hlen
              | @cons _ e _ hde p4 =>
                cases p4 with
                | nil => simp at hlen
                | @cons _ f _ hef p5 =>
                  cases p5 with
                  | nil => exact hno5 v b c d e ⟨hab, hbc, hcd, hde, hef⟩
                  | cons _ _ => simp at hlen
      have hL7 : 7 ≤ L := by rcases hodd with ⟨k, rfl⟩; omega
      let w : ℕ → V := fun i ↦ p.getVert i
      have hw_adj : ∀ i < L, G.Adj (w i) (w (i + 1)) := fun i hi ↦
        p.adj_getVert_succ (by omega)
      -- Subwalk between any `i ≤ j ≤ L` of length `j - i`.
      have hex_sub : ∀ i j, i ≤ j → j ≤ L →
          ∃ q : G.Walk (w i) (w j), q.length = j - i := by
        intro i j hij hjL
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        have hstep_all : ∀ k, i + k ≤ L → ∃ q : G.Walk (w i) (w (i + k)), q.length = k := by
          intro k
          induction k with
          | zero => intro _; exact ⟨.nil, by simp⟩
          | succ k ihk =>
            intro hkL
            obtain ⟨q, hq⟩ := ihk (by omega)
            have hstep : G.Adj (w (i + k)) (w (i + k + 1)) := hw_adj (i + k) (by omega)
            exact ⟨q.append (.cons hstep .nil), by simp [hq]⟩
        obtain ⟨q, hq⟩ := hstep_all d hjL
        exact ⟨q, by omega⟩
      have hwL : w L = w 0 := by
        simp [w, ← hlen]
      -- Distinctness of `w i` for `0 ≤ i < L`.
      have hw_inj : ∀ i j, i < j → j < L → w i ≠ w j := by
        intro i j hij hjL hEq
        obtain ⟨q1, hq1⟩ := hex_sub i j (by omega) (by omega)
        obtain ⟨q2, hq2⟩ := hex_sub 0 i (Nat.zero_le i) (by omega)
        obtain ⟨q3, hq3⟩ := hex_sub j L (by omega) le_rfl
        have hloop1 : ∃ c : G.Walk (w i) (w i), c.length = j - i :=
          ⟨q1.copy rfl hEq.symm, by simp [hq1]⟩
        have hloop2 : ∃ c : G.Walk (w 0) (w 0), c.length = i + (L - j) := by
          refine ⟨(q2.copy rfl hEq).append (q3.copy rfl hwL), ?_⟩
          simp [hq2, hq3]
        rcases Nat.even_or_odd (j - i) with hev | hodd1
        · have hodd2 : Odd (i + (L - j)) := by
            rcases hodd with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩
            exact ⟨a - b, by omega⟩
          obtain ⟨c, hc⟩ := hloop2
          exact ih (i + (L - j)) (by omega) hodd2 c hc
        · obtain ⟨c, hc⟩ := hloop1
          exact ih (j - i) (by omega) hodd1 c hc
      -- No chord between `w i` and `w j` with `2 ≤ j - i` and `2 ≤ L - (j - i)`.
      have hno_chord : ∀ i j, i < j → j < L → 2 ≤ j - i → 2 ≤ L - (j - i) →
          ¬G.Adj (w i) (w j) := by
        intro i j hij hjL hd1 hd2 hadj
        obtain ⟨q1, hq1⟩ := hex_sub i j (by omega) (by omega)
        obtain ⟨q2, hq2⟩ := hex_sub 0 i (Nat.zero_le i) (by omega)
        obtain ⟨q3, hq3⟩ := hex_sub j L (by omega) le_rfl
        have hloop1 : ∃ c : G.Walk (w i) (w i), c.length = (j - i) + 1 :=
          ⟨q1.append (.cons (SimpleGraph.Adj.symm hadj) .nil), by simp [hq1]⟩
        have hloop2 : ∃ c : G.Walk (w 0) (w 0), c.length = i + 1 + (L - j) := by
          refine ⟨q2.append (.cons hadj (q3.copy rfl hwL)), ?_⟩
          simp [hq2, hq3]; omega
        rcases Nat.even_or_odd ((j - i) + 1) with hev | hodd1
        · have hodd2 : Odd (i + 1 + (L - j)) := by
            rcases hodd with ⟨a, ha⟩; rcases hev with ⟨b, hb⟩
            exact ⟨a + 1 - b, by omega⟩
          obtain ⟨c, hc⟩ := hloop2
          exact ih (i + 1 + (L - j)) (by omega) hodd2 c hc
        · obtain ⟨c, hc⟩ := hloop1
          exact ih ((j - i) + 1) (by omega) hodd1 c hc
      -- `w 0 - w 1` and `w 3 - w 4` induce a `2K_2`!
      have hcross := hfree (w 0) (w 1) (w 3) (w 4)
        (hw_inj 0 3 (by omega) (by omega))
        (hw_inj 0 4 (by omega) (by omega))
        (hw_inj 1 3 (by omega) (by omega))
        (hw_inj 1 4 (by omega) (by omega))
        (hw_adj 0 (by omega)) (hw_adj 3 (by omega))
      rcases hcross with h | h | h | h
      · exact hno_chord 0 3 (by omega) (by omega) (by omega) (by omega) h
      · exact hno_chord 0 4 (by omega) (by omega) (by omega) (by omega) h
      · exact hno_chord 1 3 (by omega) (by omega) (by omega) (by omega) h
      · exact hno_chord 1 4 (by omega) (by omega) (by omega) (by omega) h
  intro v p hodd
  exact hmain p.length hodd p rfl

/-- A graph is a bipartite chain graph iff it has no closed $3$-walk, no closed $5$-walk, and is
induced-$2K_2$-free. -/
theorem isBipartiteChain_iff_noC3_noC5_twoK2Free {V : Type u} {G : SimpleGraph V} :
    IsBipartiteChain G ↔
      (∀ a b c : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) ∧
      (∀ a b c d e : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)) ∧
      IsInducedTwoK2Free G := by
  classical
  rw [isBipartiteChain_iff_isBipartite_and_isInducedTwoK2Free]
  constructor
  · rintro ⟨⟨col⟩, hfree⟩
    refine ⟨?_, ?_, hfree⟩
    · intro a b c ⟨hab, hbc, hca⟩
      have h1 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
      have h2 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
      have h3 : (col c).val ≠ (col a).val := fun h ↦ col.valid hca (Fin.ext h)
      have := (col a).isLt; have := (col b).isLt; have := (col c).isLt; omega
    · intro a b c d e ⟨hab, hbc, hcd, hde, hea⟩
      have h1 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
      have h2 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
      have h3 : (col c).val ≠ (col d).val := fun h ↦ col.valid hcd (Fin.ext h)
      have h4 : (col d).val ≠ (col e).val := fun h ↦ col.valid hde (Fin.ext h)
      have h5 : (col e).val ≠ (col a).val := fun h ↦ col.valid hea (Fin.ext h)
      have := (col a).isLt; have := (col b).isLt; have := (col c).isLt
      have := (col d).isLt; have := (col e).isLt; omega
  · rintro ⟨hno3, hno5, hfree⟩
    refine ⟨?_, hfree⟩
    have hnoOdd : ∀ {v : V} (p : G.Walk v v), ¬Odd p.length :=
      not_odd_closed_walk_of_noC3_noC5_twoK2Free hno3 hno5 hfree
    let rep : V → V := fun v ↦ Quotient.out (Quotient.mk G.reachableSetoid v)
    have hrep_reach : ∀ v : V, G.Reachable (rep v) v := fun v ↦
      Quotient.exact (Quotient.out_eq (Quotient.mk G.reachableSetoid v))
    have hrep_eq : ∀ {u v : V}, G.Adj u v → rep u = rep v := fun {u v} huv ↦ by
      dsimp only [rep]
      congr 1
      exact Quotient.sound huv.reachable
    let walkTo : ∀ v : V, G.Walk (rep v) v := fun v ↦ Classical.choice (hrep_reach v)
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ ⟨(walkTo v).length % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro u v huv hcol
    have hmod : (walkTo u).length % 2 = (walkTo v).length % 2 := congrArg Fin.val hcol
    have hr : rep u = rep v := hrep_eq huv
    let qv : G.Walk v (rep u) := (walkTo v).reverse.copy rfl hr.symm
    let loop : G.Walk (rep u) (rep u) := (walkTo u).append (.cons huv qv)
    have hqv_len : qv.length = (walkTo v).length := by
      simp [qv]
    have hodd : Odd loop.length := by
      have hlen : loop.length = (walkTo u).length + 1 + (walkTo v).length := by
        simp [loop, hqv_len]; omega
      exact ⟨(walkTo u).length / 2 + (walkTo v).length / 2 + (walkTo u).length % 2, by omega⟩
    exact hnoOdd loop hodd

/-! ### Theorem 4.1: Polynomial-time decider (`\label{thm:bichain}`, `main.tex:549`) -/

private def dedupVerts (G : Graph) : List ℕ :=
  (G.vertices.zipIdx.filter fun p ↦ !(G.vertices.take p.2).any (fun x ↦ decide (x = p.1))).map
    Prod.fst

private def dist2Bool (G : Graph) (a b : ℕ) : Bool :=
  G.vertices.any fun x ↦ G.adjBool a x && G.adjBool x b

private def noC3Bool (G : Graph) : Bool :=
  G.vertices.all fun a ↦ G.vertices.all fun b ↦ !(G.adjBool a b && dist2Bool G a b)

private def noC5Bool (G : Graph) : Bool :=
  G.vertices.all fun a ↦ G.vertices.all fun b ↦
    !(dist2Bool G a b && G.vertices.any fun c ↦ G.adjBool a c && dist2Bool G c b)

private def no2K2Bool (G : Graph) : Bool :=
  G.vertices.all fun a ↦ G.vertices.all fun b ↦ G.vertices.all fun c ↦ G.vertices.all fun d ↦
    !(G.adjBool a b && G.adjBool c d && decide (a ≠ c) && decide (a ≠ d) &&
      decide (b ≠ c) && decide (b ≠ d) && !G.adjBool a c && !G.adjBool a d &&
      !G.adjBool b c && !G.adjBool b d)

private def degInList (G : Graph) (V : List ℕ) (v : ℕ) : ℕ :=
  (V.filter fun w ↦ G.adjBool v w).length

private def bipartiteChainThreeRoleDecider (G : Graph) : Bool :=
  let V := dedupVerts G
  noC3Bool G && noC5Bool G && no2K2Bool G &&
    decide (3 ≤ V.length) &&
    !(V.all (fun v ↦ decide (1 ≤ degInList G V v)) &&
      decide ((V.filter fun v ↦ decide (2 ≤ degInList G V v)).length = 2) &&
      V.any fun v ↦ decide (degInList G V v = 2))

private theorem mem_dedupVerts_iff {G : Graph} {v : ℕ} :
    v ∈ dedupVerts G ↔ v ∈ G.vertices := by
  simp only [dedupVerts, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, i⟩, ⟨hget, -⟩, rfl⟩
    obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp hget
    exact ha ▸ List.getElem_mem hi
  · intro hv
    have hex : ∃ i, i < G.vertices.length ∧ G.vertices[i]? = some v := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨i, hi, by simp [hi]⟩
    classical
    let i₀ := Nat.find hex
    have hi₀ := Nat.find_spec hex
    refine ⟨(v, i₀), ⟨hi₀.2, fun x hx hEq ↦ ?_⟩, rfl⟩
    subst hEq
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hj
    have hj_lt : j < i₀ := by omega
    have hj_len : j < G.vertices.length := by omega
    rw [List.getElem_take] at hget
    exact Nat.find_min hex hj_lt ⟨hj_len, by simp [hj_len, hget]⟩

private theorem nodup_dedupVerts (G : Graph) : (dedupVerts G).Nodup := by
  unfold dedupVerts
  rw [List.nodup_iff_injective_getElem]
  intro i j hEq
  let L := G.vertices.zipIdx.filter fun p ↦
    !(G.vertices.take p.2).any (fun x ↦ decide (x = p.1))
  have hi : i.1 < L.length := by simpa [L] using i.2
  have hj : j.1 < L.length := by simpa [L] using j.2
  have h1 : L[i.1].1 = L[j.1].1 := by simpa [L] using hEq
  have hmem_i := List.mem_filter.mp (List.getElem_mem hi)
  have hmem_j := List.mem_filter.mp (List.getElem_mem hj)
  have hget_i := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem_i.1)
  have hget_j := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem_j.1)
  have hnot_i : ∀ x ∈ G.vertices.take L[i.1].2, x ≠ L[i.1].1 := by
    simpa [Bool.not_eq_eq_eq_not, List.any_eq_false] using hmem_i.2
  have hnot_j : ∀ x ∈ G.vertices.take L[j.1].2, x ≠ L[j.1].1 := by
    simpa [Bool.not_eq_eq_eq_not, List.any_eq_false] using hmem_j.2
  have hidx_eq : L[i.1].2 = L[j.1].2 := by
    rcases lt_trichotomy L[i.1].2 L[j.1].2 with hlt | heq | hgt
    · exfalso
      have hmem : L[i.1].1 ∈ G.vertices.take L[j.1].2 := by
        rw [← hget_i.2]
        have : L[i.1].2 < (G.vertices.take L[j.1].2).length := by
          have := hget_i.1; rw [List.length_take]; omega
        rw [← List.getElem_take (h := this)]
        exact List.getElem_mem this
      exact hnot_j _ hmem h1
    · exact heq
    · exfalso
      have hmem : L[j.1].1 ∈ G.vertices.take L[i.1].2 := by
        rw [← hget_j.2]
        have : L[j.1].2 < (G.vertices.take L[i.1].2).length := by
          have := hget_j.1; rw [List.length_take]; omega
        rw [← List.getElem_take (h := this)]
        exact List.getElem_mem this
      exact hnot_i _ hmem h1.symm
  have hL_nodup : L.Nodup := by
    refine List.Nodup.filter _ ?_
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have h2 := congrArg Prod.snd hab
    simp only [List.getElem_zipIdx] at h2
    exact Fin.ext (by omega)
  have hpair_eq : L[i.1] = L[j.1] := Prod.ext h1 hidx_eq
  have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
  have := @hinj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hpair_eq
  exact Fin.ext (congrArg (fun x : Fin L.length ↦ x.val) this)

private theorem length_dedupVerts_eq_card (G : Graph) :
    (dedupVerts G).length = Fintype.card {v // v ∈ G.vertices} := by
  classical
  have h1 : (dedupVerts G).toFinset.card = (dedupVerts G).length :=
    List.toFinset_card_of_nodup (nodup_dedupVerts G)
  have h2 : (dedupVerts G).toFinset = G.vertices.toFinset := by
    ext v; simp [mem_dedupVerts_iff]
  rw [← h1, h2]
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact hcard.symm

private theorem degInList_eq_degree (G : Graph) (v : {x // x ∈ G.vertices}) :
    degInList G (dedupVerts G) v.1 = G.induced.degree v := by
  classical
  unfold degInList
  have hnd : ((dedupVerts G).filter fun w ↦ G.adjBool v.1 w).Nodup :=
    (nodup_dedupVerts G).filter _
  rw [← List.toFinset_card_of_nodup hnd, SimpleGraph.degree]
  refine Finset.card_bij (fun w hw ↦ ⟨w, mem_dedupVerts_iff.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
  · intro w hw
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    exact (Graph.adjBool_eq_true_iff G v.1 w).mp hmem.2
  · intro w₁ _ w₂ _ hEq; exact congrArg Subtype.val hEq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hw
    exact ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_dedupVerts_iff.mpr w.2, (Graph.adjBool_eq_true_iff G v.1 w.1).mpr hw⟩), Subtype.ext rfl⟩

private theorem filter_deg_ge_two_length_eq (G : Graph) :
    ((dedupVerts G).filter fun v ↦ decide (2 ≤ degInList G (dedupVerts G) v)).length =
      (Finset.univ.filter fun v : {x // x ∈ G.vertices} ↦ 2 ≤ G.induced.degree v).card := by
  classical
  have hnd : ((dedupVerts G).filter fun v ↦
      decide (2 ≤ degInList G (dedupVerts G) v)).Nodup := (nodup_dedupVerts G).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun w hw ↦ ⟨w, mem_dedupVerts_iff.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
  · intro w hw
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
    have h2 : 2 ≤ degInList G (dedupVerts G) w := of_decide_eq_true hmem.2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      by rw [← degInList_eq_degree G ⟨w, mem_dedupVerts_iff.mp hmem.1⟩]; exact h2⟩
  · intro w₁ _ w₂ _ hEq; exact congrArg Subtype.val hEq
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_dedupVerts_iff.mpr w.2, decide_eq_true ?_⟩), Subtype.ext rfl⟩
    rw [degInList_eq_degree G w]; exact hw.2

private theorem dist2Bool_eq_true_iff {G : Graph} {a b : ℕ} :
    dist2Bool G a b = true ↔
      ∃ x ∈ G.vertices, G.toSimpleGraph.Adj a x ∧ G.toSimpleGraph.Adj x b := by
  simp only [dist2Bool, List.any_eq_true, Bool.and_eq_true, Graph.adjBool_eq_true_iff]

private theorem noC3Bool_eq_true_iff {G : Graph} :
    noC3Bool G = true ↔
      ∀ a b c : {v // v ∈ G.vertices},
        ¬(G.induced.Adj a b ∧ G.induced.Adj b c ∧ G.induced.Adj c a) := by
  simp only [noC3Bool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, Graph.adjBool_eq_true_iff, dist2Bool_eq_true_iff]
  constructor
  · intro h a b c ⟨hab, hbc, hca⟩
    exact h a.1 a.2 b.1 b.2
      ⟨hab, c.1, c.2, SimpleGraph.Adj.symm hca, SimpleGraph.Adj.symm hbc⟩
  · intro h a ha b hb ⟨hab, x, hx, hax, hxb⟩
    exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩
      ⟨hab, SimpleGraph.Adj.symm hxb, SimpleGraph.Adj.symm hax⟩

private theorem noC5Bool_eq_true_iff {G : Graph} :
    noC5Bool G = true ↔
      ∀ a b c d e : {v // v ∈ G.vertices},
        ¬(G.induced.Adj a b ∧ G.induced.Adj b c ∧ G.induced.Adj c d ∧
          G.induced.Adj d e ∧ G.induced.Adj e a) := by
  simp only [noC5Bool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, dist2Bool_eq_true_iff, List.any_eq_true, Graph.adjBool_eq_true_iff]
  constructor
  · intro h a b c d e ⟨hab, hbc, hcd, hde, hea⟩
    exact h a.1 a.2 c.1 c.2
      ⟨⟨b.1, b.2, hab, hbc⟩, e.1, e.2, SimpleGraph.Adj.symm hea,
        d.1, d.2, SimpleGraph.Adj.symm hde, SimpleGraph.Adj.symm hcd⟩
  · intro h a ha b hb ⟨⟨x, hx, hax, hxb⟩, c, hc, hac, d, hd, hcd, hdb⟩
    exact h ⟨a, ha⟩ ⟨x, hx⟩ ⟨b, hb⟩ ⟨d, hd⟩ ⟨c, hc⟩
      ⟨hax, hxb, SimpleGraph.Adj.symm hdb, SimpleGraph.Adj.symm hcd, SimpleGraph.Adj.symm hac⟩

private theorem no2K2Bool_eq_true_iff {G : Graph} :
    no2K2Bool G = true ↔ IsInducedTwoK2Free G.induced := by
  simp only [no2K2Bool, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h a b c d hac had hbc hbd hab hcd
    have h0 := h a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
    by_contra hnone
    push Not at hnone
    have hEq : (G.adjBool a.1 b.1 && G.adjBool c.1 d.1 && decide (a.1 ≠ c.1) &&
        decide (a.1 ≠ d.1) && decide (b.1 ≠ c.1) && decide (b.1 ≠ d.1) &&
        !G.adjBool a.1 c.1 && !G.adjBool a.1 d.1 && !G.adjBool b.1 c.1 &&
        !G.adjBool b.1 d.1) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Graph.adjBool_eq_true_iff, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨Graph.induced_adj.mp hab, Graph.induced_adj.mp hcd⟩,
        fun e ↦ hac (Subtype.ext e)⟩, fun e ↦ had (Subtype.ext e)⟩,
        fun e ↦ hbc (Subtype.ext e)⟩, fun e ↦ hbd (Subtype.ext e)⟩,
        fun h ↦ hnone.1 (Graph.induced_adj.mpr h)⟩,
        fun h ↦ hnone.2.1 (Graph.induced_adj.mpr h)⟩,
        fun h ↦ hnone.2.2.1 (Graph.induced_adj.mpr h)⟩,
        fun h ↦ hnone.2.2.2 (Graph.induced_adj.mpr h)⟩
    rw [hEq] at h0; exact Bool.noConfusion h0
  · intro hfree a ha b hb c hc d hd
    rw [Bool.eq_false_iff]
    intro htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Graph.adjBool_eq_true_iff, decide_eq_true_eq] at htrue
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hcd⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hnac⟩, hnad⟩, hnbc⟩, hnbd⟩ := htrue
    have hcross := hfree ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
      (fun e ↦ hac (congrArg Subtype.val e)) (fun e ↦ had (congrArg Subtype.val e))
      (fun e ↦ hbc (congrArg Subtype.val e)) (fun e ↦ hbd (congrArg Subtype.val e))
      (Graph.induced_adj.mpr hab) (Graph.induced_adj.mpr hcd)
    rcases hcross with h | h | h | h
    · exact hnac (Graph.induced_adj.mp h)
    · exact hnad (Graph.induced_adj.mp h)
    · exact hnbc (Graph.induced_adj.mp h)
    · exact hnbd (Graph.induced_adj.mp h)

private theorem computableInPolyTime_graph_vertices :
    ComputableInPolyTime (fun G : Graph ↦ G.vertices) encGraph (encList encNat) := by fun_prop

private theorem computableInPolyTime_dedupVerts :
    ComputableInPolyTime dedupVerts encGraph (encList encNat) := by
  let encP := encPair encNat encUnary
  have hzip : ComputableInPolyTime (fun G : Graph ↦ G.vertices.zipIdx) encGraph (encList encP) :=
    (zipIdx (enc := encNat)).comp computableInPolyTime_graph_vertices
  have htake : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) ↦ q.1.vertices.take q.2.2)
      (encPair encGraph encP) (encList encNat) :=
    listTakeWithInput (computableInPolyTime_graph_vertices.comp (fst encGraph encP))
      ((snd encNat encUnary).comp (snd encGraph encP))
  have htest_eq : ComputableInPolyTime
      (fun r : (Graph × (ℕ × ℕ)) × ℕ ↦ decide (r.2 = r.1.2.1))
      (encPair (encPair encGraph encP) encNat) encBool :=
    (snd (encPair encGraph encP) encNat).decide_eq'
      ((fst encNat encUnary).comp ((snd encGraph encP).comp (fst (encPair encGraph encP) encNat)))
  have hfilt_test : ComputableInPolyTime
      (fun q : Graph × (ℕ × ℕ) ↦ !(q.1.vertices.take q.2.2).any fun x ↦ decide (x = q.2.1))
      (encPair encGraph encP) encBool :=
    bool_not.comp (anyWithInput htake htest_eq)
  have hfilt : ComputableInPolyTime
      (fun G : Graph ↦ G.vertices.zipIdx.filter fun p ↦
        !(G.vertices.take p.2).any fun x ↦ decide (x = p.1))
      encGraph (encList encP) :=
    filterWithInput hzip hfilt_test
  exact mapWithInput (encA := encP) (encB := encNat) hfilt
    ((fst encNat encUnary).comp (snd encGraph encP))

private theorem computableInPolyTime_dist2Bool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ dist2Bool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  let encIn := encPair (encPair encGraph encNat) encNat
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.1)
      (encPair encIn encNat) encGraph := by fun_prop
  have ha : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      (encPair encIn encNat) encNat := by fun_prop
  have hb : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.2)
      (encPair encIn encNat) encNat := by fun_prop
  have hx : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.2)
      (encPair encIn encNat) encNat := by fun_prop
  have hax := Graph.computableInPolyTime_adjBool_comp (enc := encPair encIn encNat) hG ha hx
  have hxb := Graph.computableInPolyTime_adjBool_comp (enc := encPair encIn encNat) hG hx hb
  exact anyWithInput
    (computableInPolyTime_graph_vertices.comp
      ((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)))
    (bool_and.comp (hax.prod hxb))

private theorem computableInPolyTime_noC3Bool :
    ComputableInPolyTime noC3Bool encGraph encBool := by
  let encGA := encPair encGraph encNat
  let encGAB := encPair encGA encNat
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.1.1) encGAB encGraph := by fun_prop
  have ha : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.1.2) encGAB encNat := by fun_prop
  have hb : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.2) encGAB encNat := by fun_prop
  have hab := Graph.computableInPolyTime_adjBool_comp (enc := encGAB) hG ha hb
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ p.1.vertices.all fun b ↦ !(p.1.adjBool p.2 b && dist2Bool p.1 p.2 b))
      encGA encBool :=
    allWithInput (computableInPolyTime_graph_vertices.comp (fst encGraph encNat))
      (bool_not.comp (bool_and.comp (hab.prod computableInPolyTime_dist2Bool)))
  exact allWithInput computableInPolyTime_graph_vertices hinner

private theorem computableInPolyTime_noC5Bool :
    ComputableInPolyTime noC5Bool encGraph encBool := by
  let encGA := encPair encGraph encNat
  let encGAB := encPair encGA encNat
  let encGABC := encPair encGAB encNat
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.1) encGABC encGraph := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encGABC encNat := by
    fun_prop
  have hb : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.1.2) encGABC encNat := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ p.2) encGABC encNat := by
    fun_prop
  have hac := Graph.computableInPolyTime_adjBool_comp (enc := encGABC) hG ha hc
  have hcb : ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ ↦ dist2Bool p.1.1.1 p.2 p.1.2) encGABC encBool :=
    computableInPolyTime_dist2Bool.comp ((hG.prod hc).prod hb)
  have h3 : ComputableInPolyTime
      (fun p : (Graph × ℕ) × ℕ ↦ p.1.1.vertices.any fun c ↦
        p.1.1.adjBool p.1.2 c && dist2Bool p.1.1 c p.2)
      encGAB encBool :=
    anyWithInput
      (computableInPolyTime_graph_vertices.comp ((fst encGraph encNat).comp (fst encGA encNat)))
      (bool_and.comp (hac.prod hcb))
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ p.1.vertices.all fun b ↦
        !(dist2Bool p.1 p.2 b && p.1.vertices.any fun c ↦
          p.1.adjBool p.2 c && dist2Bool p.1 c b))
      encGA encBool :=
    allWithInput (computableInPolyTime_graph_vertices.comp (fst encGraph encNat))
      (bool_not.comp (bool_and.comp (computableInPolyTime_dist2Bool.prod h3)))
  exact allWithInput computableInPolyTime_graph_vertices hinner

private theorem computableInPolyTime_no2K2Bool :
    ComputableInPolyTime no2K2Bool encGraph encBool := by
  let e1 := encPair encGraph encNat
  let e2 := encPair e1 encNat
  let e3 := encPair e2 encNat
  let e4 := encPair e3 encNat
  have hG : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1) e4 encGraph := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2) e4 encNat := by
    fun_prop
  have hb : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2) e4 encNat := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2) e4 encNat := by
    fun_prop
  have hd : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2) e4 encNat := by
    fun_prop
  have band {f g : (((Graph × ℕ) × ℕ) × ℕ) × ℕ → Bool}
      (hf : ComputableInPolyTime f e4 encBool) (hg : ComputableInPolyTime g e4 encBool) :
      ComputableInPolyTime (fun p ↦ f p && g p) e4 encBool := bool_and.comp (hf.prod hg)
  have neq {f g : (((Graph × ℕ) × ℕ) × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime f e4 encNat) (hg : ComputableInPolyTime g e4 encNat) :
      ComputableInPolyTime (fun p ↦ decide (f p ≠ g p)) e4 encBool := by
    have h := bool_not.comp (hf.decide_eq' hg)
    have hfun : (fun p ↦ decide (f p ≠ g p)) = (not ∘ fun p ↦ decide (f p = g p)) := by
      funext p
      change decide (f p ≠ g p) = !decide (f p = g p)
      by_cases he : f p = g p <;> simp [he]
    rwa [hfun]
  have adj {f g : (((Graph × ℕ) × ℕ) × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime f e4 encNat) (hg : ComputableInPolyTime g e4 encNat) :
      ComputableInPolyTime (fun p ↦ p.1.1.1.1.adjBool (f p) (g p)) e4 encBool :=
    Graph.computableInPolyTime_adjBool_comp (enc := e4) hG hf hg
  have hbody : ComputableInPolyTime
      (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        !(p.1.1.1.1.adjBool p.1.1.1.2 p.1.1.2 && p.1.1.1.1.adjBool p.1.2 p.2 &&
          decide (p.1.1.1.2 ≠ p.1.2) && decide (p.1.1.1.2 ≠ p.2) &&
          decide (p.1.1.2 ≠ p.1.2) && decide (p.1.1.2 ≠ p.2) &&
          !p.1.1.1.1.adjBool p.1.1.1.2 p.1.2 && !p.1.1.1.1.adjBool p.1.1.1.2 p.2 &&
          !p.1.1.1.1.adjBool p.1.1.2 p.1.2 && !p.1.1.1.1.adjBool p.1.1.2 p.2))
      e4 encBool :=
    bool_not.comp (band (band (band (band (band (band (band (band (band
      (adj ha hb) (adj hc hd)) (neq ha hc)) (neq ha hd)) (neq hb hc)) (neq hb hd))
      (bool_not.comp (adj ha hc))) (bool_not.comp (adj ha hd)))
      (bool_not.comp (adj hb hc))) (bool_not.comp (adj hb hd)))
  have h3 : ComputableInPolyTime
      (fun q : ((Graph × ℕ) × ℕ) × ℕ ↦ q.1.1.1.vertices.all fun d ↦
        !(q.1.1.1.adjBool q.1.1.2 q.1.2 && q.1.1.1.adjBool q.2 d &&
          decide (q.1.1.2 ≠ q.2) && decide (q.1.1.2 ≠ d) &&
          decide (q.1.2 ≠ q.2) && decide (q.1.2 ≠ d) &&
          !q.1.1.1.adjBool q.1.1.2 q.2 && !q.1.1.1.adjBool q.1.1.2 d &&
          !q.1.1.1.adjBool q.1.2 q.2 && !q.1.1.1.adjBool q.1.2 d))
      e3 encBool :=
    allWithInput (encIn := e3) (list := fun q ↦ q.1.1.1.vertices)
      (test := fun q d ↦
        !(q.1.1.1.adjBool q.1.1.2 q.1.2 && q.1.1.1.adjBool q.2 d &&
          decide (q.1.1.2 ≠ q.2) && decide (q.1.1.2 ≠ d) &&
          decide (q.1.2 ≠ q.2) && decide (q.1.2 ≠ d) &&
          !q.1.1.1.adjBool q.1.1.2 q.2 && !q.1.1.1.adjBool q.1.1.2 d &&
          !q.1.1.1.adjBool q.1.2 q.2 && !q.1.1.1.adjBool q.1.2 d))
      (computableInPolyTime_graph_vertices.comp
        ((fst encGraph encNat).comp ((fst e1 encNat).comp (fst e2 encNat)))) hbody
  have h2 : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.vertices.all fun c ↦ q.1.1.vertices.all fun d ↦
        !(q.1.1.adjBool q.1.2 q.2 && q.1.1.adjBool c d &&
          decide (q.1.2 ≠ c) && decide (q.1.2 ≠ d) &&
          decide (q.2 ≠ c) && decide (q.2 ≠ d) &&
          !q.1.1.adjBool q.1.2 c && !q.1.1.adjBool q.1.2 d &&
          !q.1.1.adjBool q.2 c && !q.1.1.adjBool q.2 d))
      e2 encBool :=
    allWithInput (encIn := e2) (list := fun q ↦ q.1.1.vertices)
      (test := fun q c ↦ q.1.1.vertices.all fun d ↦
        !(q.1.1.adjBool q.1.2 q.2 && q.1.1.adjBool c d &&
          decide (q.1.2 ≠ c) && decide (q.1.2 ≠ d) &&
          decide (q.2 ≠ c) && decide (q.2 ≠ d) &&
          !q.1.1.adjBool q.1.2 c && !q.1.1.adjBool q.1.2 d &&
          !q.1.1.adjBool q.2 c && !q.1.1.adjBool q.2 d))
      (computableInPolyTime_graph_vertices.comp ((fst encGraph encNat).comp (fst e1 encNat))) h3
  have h1 : ComputableInPolyTime
      (fun q : Graph × ℕ ↦ q.1.vertices.all fun b ↦ q.1.vertices.all fun c ↦
        q.1.vertices.all fun d ↦
          !(q.1.adjBool q.2 b && q.1.adjBool c d &&
            decide (q.2 ≠ c) && decide (q.2 ≠ d) &&
            decide (b ≠ c) && decide (b ≠ d) &&
            !q.1.adjBool q.2 c && !q.1.adjBool q.2 d &&
            !q.1.adjBool b c && !q.1.adjBool b d))
      e1 encBool :=
    allWithInput (encIn := e1) (list := fun q ↦ q.1.vertices)
      (test := fun q b ↦ q.1.vertices.all fun c ↦ q.1.vertices.all fun d ↦
        !(q.1.adjBool q.2 b && q.1.adjBool c d &&
          decide (q.2 ≠ c) && decide (q.2 ≠ d) &&
          decide (b ≠ c) && decide (b ≠ d) &&
          !q.1.adjBool q.2 c && !q.1.adjBool q.2 d &&
          !q.1.adjBool b c && !q.1.adjBool b d))
      (computableInPolyTime_graph_vertices.comp (fst encGraph encNat)) h2
  exact allWithInput computableInPolyTime_graph_vertices h1

private theorem computableInPolyTime_decider :
    ComputableInPolyTime bipartiteChainThreeRoleDecider encGraph encBool := by
  have hV := computableInPolyTime_dedupVerts
  let encGV := encPair encGraph encNat
  have hdeg : ComputableInPolyTime (fun p : Graph × ℕ ↦ degInList p.1 (dedupVerts p.1) p.2)
      encGV encUnary := by
    unfold degInList
    have hG' : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.1.1)
        (encPair encGV encNat) encGraph := by fun_prop
    have hv' : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.1.2)
        (encPair encGV encNat) encNat := by fun_prop
    have hw' : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ ↦ p.2)
        (encPair encGV encNat) encNat := by fun_prop
    have hfilt := filterWithInput (encIn := encGV) (test := fun p w ↦ p.1.adjBool p.2 w)
      (hV.comp (fst encGraph encNat))
      (Graph.computableInPolyTime_adjBool_comp (enc := encPair encGV encNat) hG' hv' hw')
    exact (length_list encNat).comp hfilt
  have hlenV : ComputableInPolyTime (fun G : Graph ↦ (dedupVerts G).length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hge3 : ComputableInPolyTime (fun G : Graph ↦ decide (3 ≤ (dedupVerts G).length))
      encGraph encBool :=
    unary_le.comp ((const 3).prod hlenV)
  have hdeg_ge1 : ComputableInPolyTime
      (fun G : Graph ↦ (dedupVerts G).all fun v ↦ decide (1 ≤ degInList G (dedupVerts G) v))
      encGraph encBool :=
    allWithInput hV (unary_le.comp ((const 1).prod hdeg))
  have hdeg_ge2_cnt : ComputableInPolyTime
      (fun G : Graph ↦
        decide (((dedupVerts G).filter fun v ↦
          decide (2 ≤ degInList G (dedupVerts G) v)).length = 2))
      encGraph encBool :=
    ((length_list encNat).comp
      (filterWithInput hV (unary_le.comp ((const 2).prod hdeg)))).decide_eq' (const 2)
  have hdeg_eq2 : ComputableInPolyTime
      (fun G : Graph ↦ (dedupVerts G).any fun v ↦ decide (degInList G (dedupVerts G) v = 2))
      encGraph encBool :=
    anyWithInput hV (hdeg.decide_eq' (const 2))
  have hbad : ComputableInPolyTime
      (fun G : Graph ↦
        !((dedupVerts G).all (fun v ↦ decide (1 ≤ degInList G (dedupVerts G) v)) &&
          decide (((dedupVerts G).filter fun v ↦
            decide (2 ≤ degInList G (dedupVerts G) v)).length = 2) &&
          (dedupVerts G).any fun v ↦ decide (degInList G (dedupVerts G) v = 2)))
      encGraph encBool :=
    bool_not.comp (bool_and.comp ((bool_and.comp (hdeg_ge1.prod hdeg_ge2_cnt)).prod hdeg_eq2))
  unfold bipartiteChainThreeRoleDecider
  exact bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
    (computableInPolyTime_noC3Bool.prod computableInPolyTime_noC5Bool)).prod
    computableInPolyTime_no2K2Bool)).prod hge3)).prod hbad)

/-- **Theorem 4.1 (polynomial-time decidability)** (`\label{thm:bichain}`, `main.tex:549`):
$3$-role coloring on bipartite chain graphs belongs to `P`. -/
theorem BipartiteChainThreeRoleColoring_mem_P :
    BipartiteChainThreeRoleColoring ∈ P encGraph := by
  classical
  refine ⟨bipartiteChainThreeRoleDecider, computableInPolyTime_decider, fun G ↦ ?_⟩
  rw [mem_bipartiteChainThreeRoleColoring_iff]
  simp only [bipartiteChainThreeRoleDecider,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, noC3Bool_eq_true_iff, noC5Bool_eq_true_iff, no2K2Bool_eq_true_iff,
    length_dedupVerts_eq_card, filter_deg_ge_two_length_eq,
    List.all_eq_true, List.any_eq_true, mem_dedupVerts_iff]
  have hall_deg : (∀ v ∈ G.vertices, 1 ≤ degInList G (dedupVerts G) v) ↔
      ∀ v : {x // x ∈ G.vertices}, 1 ≤ G.induced.degree v := by
    constructor
    · intro h v; rw [← degInList_eq_degree G v]; exact h v.1 v.2
    · intro h v hv; rw [degInList_eq_degree G ⟨v, hv⟩]; exact h ⟨v, hv⟩
  have hex_deg2 : (∃ v ∈ G.vertices, degInList G (dedupVerts G) v = 2) ↔
      ∃ v : {x // x ∈ G.vertices}, G.induced.degree v = 2 := by
    constructor
    · rintro ⟨v, hv, h2⟩; exact ⟨⟨v, hv⟩, by rw [← degInList_eq_degree G ⟨v, hv⟩]; exact h2⟩
    · rintro ⟨v, h2⟩; exact ⟨v.1, v.2, by rw [degInList_eq_degree G v]; exact h2⟩
  constructor
  · rintro ⟨hchain, h3⟩
    have ⟨hno3, hno5, hfree⟩ := isBipartiteChain_iff_noC3_noC5_twoK2Free.mp hchain
    have ⟨hcard, hnot⟩ :=
      (hasKRoleColoring_three_iff_degree_of_isBipartiteChain G.induced hchain).mp h3
    refine ⟨⟨⟨⟨hno3, hno5⟩, hfree⟩, hcard⟩, fun ⟨⟨hall, hhi2⟩, hex⟩ ↦ ?_⟩
    have hconn : G.induced.Connected :=
      (connected_iff_forall_degree_pos_of_twoK2Free G.induced hfree (by omega)).mpr
        (hall_deg.mp hall)
    exact hnot ⟨hconn, hhi2, hex_deg2.mp hex⟩
  · rintro ⟨⟨⟨⟨hno3, hno5⟩, hfree⟩, hcard⟩, hnot⟩
    have hchain : IsBipartiteChain G.induced :=
      isBipartiteChain_iff_noC3_noC5_twoK2Free.mpr ⟨hno3, hno5, hfree⟩
    refine ⟨hchain,
      (hasKRoleColoring_three_iff_degree_of_isBipartiteChain G.induced hchain).mpr ⟨hcard, ?_⟩⟩
    rintro ⟨hconn, hhi2, hex⟩
    exact hnot ⟨⟨hall_deg.mpr ((connected_iff_forall_degree_pos_of_twoK2Free G.induced hfree
      (by omega)).mp hconn), hhi2⟩, hex_deg2.mpr hex⟩

end Papers.arxiv_2102_01124
