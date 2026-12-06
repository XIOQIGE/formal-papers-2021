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

public import Papers.arxiv_2110_10515.S33EdgeClaims

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Structural Helpers for the `n = 11` Upper Bound (`arXiv:2110.10515`)

Provides the Kuratowski minor lemmas, `5`-vertex complement degree/connectivity lemmas,
neighborhood-complement bounds, and high-degree / all-`l ≥ 2` eliminations used in
`Papers/arxiv-2110.10515/ErrataN11L0.lean` and `Papers/arxiv-2110.10515/ErrataWitnesses.lean` to
prove `card_edgeFinset_le_22_of_card_11` (`planarExtremalNumber 11 (doubleStar 3 3) = 22`).

## Main declarations

* `Papers.«arxiv-2110.10515».k33_three_common_absurd`,
  `Papers.«arxiv-2110.10515».k33_minor_three_pairs`,
  `Papers.«arxiv-2110.10515».k5_minor_one_pair`: $K_{3,3}$ and $K_5$ minor contradictions.
* `Papers.«arxiv-2110.10515».five_set_e9_min_deg_three`,
  `Papers.«arxiv-2110.10515».five_set_e8_T_le_one`,
  `Papers.«arxiv-2110.10515».five_set_e7_structure`,
  `Papers.«arxiv-2110.10515».five_set_connected_of_seven_edges`: structural bounds on the
  `5`-vertex complement `R`.
* `Papers.«arxiv-2110.10515».neighbor_outer_le_one_ew`,
  `Papers.«arxiv-2110.10515».complement_deg_split_ew`,
  `Papers.«arxiv-2110.10515».complement_indeg_ge3_disjoint_A`,
  `Papers.«arxiv-2110.10515».complement_indeg_two_card_ge2_subset`,
  `Papers.«arxiv-2110.10515».disjoint_complement_inter_of_outer_le_one`: neighborhood and
  complement degree-split bounds.
* `Papers.«arxiv-2110.10515».n11_deg_ge7_absurd`,
  `Papers.«arxiv-2110.10515».n11_deg6_absurd`,
  `Papers.«arxiv-2110.10515».n11_all_l_ge2_absurd`: degree-≥6 and uniform-`l ≥ 2` eliminations
  for an `11`-vertex `23`-edge `(doubleStar 3 3)`-free planar graph.

## Source correspondence

Supports the `n = 11` witness disproof for `Theorem \ref{doublestarsmain}(v)`
(`main.tex`, line 164).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section BasicHelpers

private lemma card_coe_set_ew {V : Type*} (S : Finset V) :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma degree_induce_eq_card_inter_ew {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : ↥(A : Set V)) :
    (G.induce (A : Set V)).degree v = (G.neighborFinset v.1 ∩ A).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · rintro ⟨w, hw⟩ hmem
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hmem
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hmem, hw⟩
  · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
    exact Subtype.ext h
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hvw, hwA⟩
    exact ⟨⟨w, hwA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((G.mem_neighborFinset _ _).mp hvw), rfl⟩

/-- Handshaking identity on `G.induce R`: `∑ z ∈ R, |N(z) ∩ R| = 2 * e(G[R])`. -/
theorem sum_indeg_eq_two_mul_edges_ew {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ∑ z ∈ R, (G.neighborFinset z ∩ R).card =
      2 * (G.induce (R : Set V)).edgeFinset.card := by
  have hsum := (G.induce (R : Set V)).sum_degrees_eq_twice_card_edges
  have hdeg : (∑ z : ↥(R : Set V), (G.induce (R : Set V)).degree z) =
      ∑ z ∈ R, (G.neighborFinset z ∩ R).card := by
    rw [Finset.sum_congr rfl fun z _ ↦ degree_induce_eq_card_inter_ew G R z]
    exact Finset.sum_coe_sort R fun z ↦ (G.neighborFinset z ∩ R).card
  omega

/-- Each vertex `z ∈ R` has at most `R.card - 1` neighbors inside `R`. -/
theorem indeg_le_card_sub_one_ew {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} {z : V} (hz : z ∈ R) :
    (G.neighborFinset z ∩ R).card ≤ R.card - 1 := by
  have hsub : G.neighborFinset z ∩ R ⊆ R.erase z := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hzw, hwR⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self z (h ▸ hzw), hwR⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hz] at hle

/-- Complete-graph edge upper bound `e(G[R]) ≤ choose R.card 2`. -/
theorem edges_induce_le_choose_two_ew {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    (G.induce (R : Set V)).edgeFinset.card ≤ Nat.choose R.card 2 := by
  classical
  have hsub : (G.induce (R : Set V)).edgeFinset ≤ (⊤ : SimpleGraph ↥(R : Set V)).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, card_coe_set_ew] at hle
  exact hle

/-- Planar Euler edge upper bound `e(G[R]) ≤ 3 * R.card - 6` when `3 ≤ R.card`. -/
theorem edges_induce_le_three_mul_sub_six_ew {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {R : Finset V} (hR : 3 ≤ R.card) :
    (G.induce (R : Set V)).edgeFinset.card ≤ 3 * R.card - 6 := by
  classical
  have h := card_edgeFinset_le_three_mul_sub_six (hpl.induce (R : Set V))
    (by rw [card_coe_set_ew]; exact hR)
  rw [card_coe_set_ew] at h
  omega

end BasicHelpers

section MinorHelpers

/-- Three pairwise distinct vertices in a topologically planar graph cannot share three common
neighbors (`K_{3,3}` subgraph contradiction). -/
theorem k33_three_common_absurd {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {S : Finset V} (hS : 3 ≤ S.card)
    (hAdj : ∀ w ∈ S, G.Adj a w ∧ G.Adj b w ∧ G.Adj c w) :
    False := by
  classical
  let _ := Fintype.ofFinite V
  have hsub : S ⊆ G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c := fun w hw ↦ by
    obtain ⟨ha, hb, hc⟩ := hAdj w hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset a w).mpr ha, (G.mem_neighborFinset b w).mpr hb⟩,
      (G.mem_neighborFinset c w).mpr hc⟩
  have hle := Finset.card_le_card hsub
  have h2 := card_commonNeighbors_three_le_two_of_isTopologicallyPlanar hpl hab hac hbc
  omega

/-- Planarity contradiction from a `K_{3,3}` minor whose right side consists of three contracted
adjacent pairs `(z_i, w_i)`. -/
theorem k33_minor_three_pairs {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {y₁ y₂ v z₁ z₂ z₃ w₁ w₂ w₃ : V}
    (hdisj : Disjoint ({y₁, y₂, v} : Finset V) ({z₁, z₂, z₃, w₁, w₂, w₃} : Finset V))
    (hy12 : y₁ ≠ y₂) (hy1v : y₁ ≠ v) (hy2v : y₂ ≠ v)
    (hz12 : z₁ ≠ z₂) (hz13 : z₁ ≠ z₃) (hz23 : z₂ ≠ z₃)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hzw : Disjoint ({z₁, z₂, z₃} : Finset V) ({w₁, w₂, w₃} : Finset V))
    (hy1z : G.Adj y₁ z₁ ∧ G.Adj y₁ z₂ ∧ G.Adj y₁ z₃)
    (hy2z : G.Adj y₂ z₁ ∧ G.Adj y₂ z₂ ∧ G.Adj y₂ z₃)
    (hzw_adj : G.Adj z₁ w₁ ∧ G.Adj z₂ w₂ ∧ G.Adj z₃ w₃)
    (hvw_adj : G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃) :
    False := by
  let B : Fin 3 ⊕ Fin 3 → Set V
    | .inl 0 => {y₁}
    | .inl 1 => {y₂}
    | .inl 2 => {v}
    | .inr 0 => {z₁, w₁}
    | .inr 1 => {z₂, w₂}
    | .inr 2 => {z₃, w₃}
  have hsing : ∀ x : V, (G.induce ({x} : Set V)).Connected := fun x ↦
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }
  have hpair_conn : ∀ a b : V, G.Adj a b → (G.induce ({a, b} : Set V)).Connected :=
    fun a b hab ↦
    { preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ by
        have h1 : (G.induce ({a, b} : Set V)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ := hab
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact h1.reachable
        · exact h1.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨a, by simp⟩⟩ }
  have hdisj_lr : ∀ i j : Fin 3, Disjoint (B (.inl i)) (B (.inr j)) := by
    intro i j
    rw [Set.disjoint_left]
    intro x hxl hxr
    have hxL : x ∈ ({y₁, y₂, v} : Finset V) := by
      fin_cases i <;> simp only [B, Set.mem_singleton_iff] at hxl <;> simp [hxl]
    have hxR : x ∈ ({z₁, z₂, z₃, w₁, w₂, w₃} : Finset V) := by
      fin_cases j <;> simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hxr <;>
        rcases hxr with rfl | rfl <;> simp
    exact Finset.disjoint_left.mp hdisj hxL hxR
  have hzw_ne : ∀ a ∈ ({z₁, z₂, z₃} : Finset V), ∀ b ∈ ({w₁, w₂, w₃} : Finset V), a ≠ b :=
    fun a ha b hb heq ↦ Finset.disjoint_left.mp hzw ha (heq ▸ hb)
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i <;> simp [B]
      · fin_cases j <;> simp [B]
    · rintro (i | j)
      · fin_cases i
        · exact hsing y₁
        · exact hsing y₂
        · exact hsing v
      · fin_cases j
        · exact hpair_conn z₁ w₁ hzw_adj.1
        · exact hpair_conn z₂ w₂ hzw_adj.2.1
        · exact hpair_conn z₃ w₃ hzw_adj.2.2
    · intro p q hpq
      rcases p with i | j <;> rcases q with i' | j'
      · rw [Set.disjoint_left]
        intro x hxp hxq
        fin_cases i <;> fin_cases i' <;> simp only [B, Set.mem_singleton_iff] at hxp hxq
        · exact hpq rfl
        · exact hy12 (hxp.symm.trans hxq)
        · exact hy1v (hxp.symm.trans hxq)
        · exact hy12.symm (hxp.symm.trans hxq)
        · exact hpq rfl
        · exact hy2v (hxp.symm.trans hxq)
        · exact hy1v.symm (hxp.symm.trans hxq)
        · exact hy2v.symm (hxp.symm.trans hxq)
        · exact hpq rfl
      · exact hdisj_lr i j'
      · exact (hdisj_lr i' j).symm
      · rw [Set.disjoint_left]
        intro x hxp hxq
        fin_cases j <;> fin_cases j' <;>
          simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hxp hxq
        · exact hpq rfl
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz12 (hxp.symm.trans hxq)
          · exact hzw_ne z₁ (by simp) w₂ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₂ (by simp) w₁ (by simp) (hxq.symm.trans hxp)
          · exact hw12 (hxp.symm.trans hxq)
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz13 (hxp.symm.trans hxq)
          · exact hzw_ne z₁ (by simp) w₃ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₃ (by simp) w₁ (by simp) (hxq.symm.trans hxp)
          · exact hw13 (hxp.symm.trans hxq)
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz12.symm (hxp.symm.trans hxq)
          · exact hzw_ne z₂ (by simp) w₁ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₁ (by simp) w₂ (by simp) (hxq.symm.trans hxp)
          · exact hw12.symm (hxp.symm.trans hxq)
        · exact hpq rfl
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz23 (hxp.symm.trans hxq)
          · exact hzw_ne z₂ (by simp) w₃ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₃ (by simp) w₂ (by simp) (hxq.symm.trans hxp)
          · exact hw23 (hxp.symm.trans hxq)
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz13.symm (hxp.symm.trans hxq)
          · exact hzw_ne z₃ (by simp) w₁ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₁ (by simp) w₃ (by simp) (hxq.symm.trans hxp)
          · exact hw13.symm (hxp.symm.trans hxq)
        · rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
          · exact hz23.symm (hxp.symm.trans hxq)
          · exact hzw_ne z₃ (by simp) w₂ (by simp) (hxp.symm.trans hxq)
          · exact hzw_ne z₂ (by simp) w₃ (by simp) (hxq.symm.trans hxp)
          · exact hw23.symm (hxp.symm.trans hxq)
        · exact hpq rfl
    · have hpair : ∀ i j : Fin 3, ∃ a ∈ B (.inl i), ∃ b ∈ B (.inr j), G.Adj a b := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨y₁, rfl, z₁, by simp [B], hy1z.1⟩
        · exact ⟨y₁, rfl, z₂, by simp [B], hy1z.2.1⟩
        · exact ⟨y₁, rfl, z₃, by simp [B], hy1z.2.2⟩
        · exact ⟨y₂, rfl, z₁, by simp [B], hy2z.1⟩
        · exact ⟨y₂, rfl, z₂, by simp [B], hy2z.2.1⟩
        · exact ⟨y₂, rfl, z₃, by simp [B], hy2z.2.2⟩
        · exact ⟨v, rfl, w₁, by simp [B], hvw_adj.1⟩
        · exact ⟨v, rfl, w₂, by simp [B], hvw_adj.2.1⟩
        · exact ⟨v, rfl, w₃, by simp [B], hvw_adj.2.2⟩
      rintro (i | j) (i' | j') hpq
      · simp at hpq
      · exact hpair i j'
      · obtain ⟨a, ha, b, hb, hab⟩ := hpair i' j
        exact ⟨b, hb, a, ha, hab.symm⟩
      · simp at hpq
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

/-- Planarity contradiction from a `K_5` minor formed by `{v}, {w₁}, {w₂}, {w₄}, {u, w₃}`. -/
theorem k5_minor_one_pair {V : Type*}
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {v w₁ w₂ w₃ w₄ u : V}
    (hv_ne : v ≠ w₁ ∧ v ≠ w₂ ∧ v ≠ w₃ ∧ v ≠ w₄ ∧ v ≠ u)
    (hw1_ne : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₁ ≠ u)
    (hw2_ne : w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₂ ≠ u)
    (hw3_ne : w₃ ≠ w₄ ∧ w₃ ≠ u) (hw4_ne : w₄ ≠ u)
    (hv_adj : G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.Adj v w₃ ∧ G.Adj v w₄ ∧ G.Adj v u)
    (hw1_adj : G.Adj w₁ w₂ ∧ G.Adj w₁ w₃ ∧ G.Adj w₁ w₄)
    (hw2_adj : G.Adj w₂ w₃ ∧ G.Adj w₂ w₄)
    (hu_adj : G.Adj u w₃ ∧ G.Adj u w₄) :
    False := by
  classical
  let B : Fin 5 → Set V
    | 0 => {v}
    | 1 => {w₁}
    | 2 => {w₂}
    | 3 => {w₄}
    | 4 => {u, w₃}
  have hsing : ∀ x : V, (G.induce ({x} : Set V)).Connected := fun x ↦
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }
  have hB4_conn : (G.induce (B 4)).Connected :=
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have h1 : (G.induce ({u, w₃} : Set V)).Adj ⟨u, by simp⟩ ⟨w₃, by simp⟩ := hu_adj.1
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact h1.reachable
        · exact h1.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨u, by simp [B]⟩⟩ }
  have hdisjB : ∀ {i j : Fin 5}, i < j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simp [B, hv_ne.1]
    · simp [B, hv_ne.2.1]
    · simp [B, hv_ne.2.2.2.1]
    · simp [B, hv_ne.2.2.2.2, hv_ne.2.2.1]
    · simp [B, hw1_ne.1]
    · simp [B, hw1_ne.2.2.1]
    · simp [B, hw1_ne.2.2.2, hw1_ne.2.1]
    · simp [B, hw2_ne.2.1]
    · simp [B, hw2_ne.2.2, hw2_ne.1]
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [B, Set.mem_singleton_iff] at hx1
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx2
      rcases hx2 with rfl | rfl
      · exact hw4_ne hx1.symm
      · exact hw3_ne.1.symm hx1.symm
  have hadjB : ∀ {i j : Fin 5}, i < j → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact ⟨v, rfl, w₁, rfl, hv_adj.1⟩
    · exact ⟨v, rfl, w₂, rfl, hv_adj.2.1⟩
    · exact ⟨v, rfl, w₄, rfl, hv_adj.2.2.2.1⟩
    · exact ⟨v, rfl, w₃, by simp [B], hv_adj.2.2.1⟩
    · exact ⟨w₁, rfl, w₂, rfl, hw1_adj.1⟩
    · exact ⟨w₁, rfl, w₄, rfl, hw1_adj.2.2⟩
    · exact ⟨w₁, rfl, w₃, by simp [B], hw1_adj.2.1⟩
    · exact ⟨w₂, rfl, w₄, rfl, hw2_adj.2⟩
    · exact ⟨w₂, rfl, w₃, by simp [B], hw2_adj.1⟩
    · exact ⟨w₄, rfl, u, by simp [B], hu_adj.2.symm⟩
  have hminor : IsMinor (completeGraph (Fin 5)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp [B]
    · intro i; fin_cases i
      · exact hsing v
      · exact hsing w₁
      · exact hsing w₂
      · exact hsing w₄
      · exact hB4_conn
    · intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hdisjB hlt
      · exact (hij rfl).elim
      · exact (hdisjB hgt).symm
    · intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hadjB hlt
      · exact (hij rfl).elim
      · obtain ⟨a, ha, b, hb, hab⟩ := hadjB hgt
        exact ⟨b, hb, a, ha, hab.symm⟩
  exact hpl.not_isMinor_completeGraph_fin5 hminor

end MinorHelpers

section FiveVertexComplement

private lemma five_set_erase_one_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    {z : V} (hz : z ∈ R) :
    (G.induce (R : Set V)).edgeFinset.card ≤ 6 + (G.neighborFinset z ∩ R).card := by
  have hdisj : Disjoint ({z} : Finset V) (R.erase z) := Finset.disjoint_singleton_left.mpr
    (Finset.notMem_erase z R)
  have hunion : {z} ∪ R.erase z = R := by rw [← Finset.insert_eq, Finset.insert_erase hz]
  have hpart := card_edgeFinset_induce_union G hdisj
  rw [hunion] at hpart
  have h0 : (G.induce (({z} : Finset V) : Set V)).edgeFinset.card = 0 := by
    have hle := edges_induce_le_choose_two_ew G {z}
    rw [Finset.card_singleton] at hle
    exact Nat.le_zero.mp (hle.trans (by decide))
  have hrest : (G.induce ((R.erase z : Finset V) : Set V)).edgeFinset.card ≤ 6 := by
    have hle := edges_induce_le_choose_two_ew G (R.erase z)
    rw [Finset.card_erase_of_mem hz, hR5] at hle
    exact hle.trans (by decide)
  have hcut : cutEdgeCount G {z} (R.erase z) ≤ (G.neighborFinset z ∩ R).card := by
    rw [cutEdgeCount_def, Finset.sum_singleton]
    exact Finset.card_le_card
      (Finset.inter_subset_inter Subset.rfl (Finset.erase_subset z R))
  omega

private lemma five_set_erase_two_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ R) (hz₂ : z₂ ∈ R) (h12 : z₁ ≠ z₂) :
    (G.induce (R : Set V)).edgeFinset.card ≤
      3 + (G.neighborFinset z₁ ∩ R).card + (G.neighborFinset z₂ ∩ R).card := by
  let S : Finset V := {z₁, z₂}
  have hS_sub : S ⊆ R := Finset.insert_subset hz₁ (Finset.singleton_subset_iff.mpr hz₂)
  have hdisj : Disjoint S (R \ S) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 hx1
  have hunion : S ∪ (R \ S) = R := Finset.union_sdiff_of_subset hS_sub
  have hpart := card_edgeFinset_induce_union G hdisj
  rw [hunion] at hpart
  have hS_edges : (G.induce (S : Set V)).edgeFinset.card ≤ if G.Adj z₁ z₂ then 1 else 0 := by
    by_cases hadj : G.Adj z₁ z₂
    · simp only [hadj, ↓reduceIte]
      have hle := edges_induce_le_choose_two_ew G S
      rw [Finset.card_pair h12] at hle
      exact hle.trans (by decide)
    · simp only [hadj, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at he
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ he
      · exact hadj he
      · exact hadj he.symm
      · exact G.loopless.irrefl _ he
  have hrest : (G.induce ((R \ S : Finset V) : Set V)).edgeFinset.card ≤ 3 := by
    have hle := edges_induce_le_choose_two_ew G (R \ S)
    rw [Finset.card_sdiff_of_subset hS_sub, hR5, Finset.card_pair h12] at hle
    exact hle.trans (by decide)
  have hcut : cutEdgeCount G S (R \ S) =
      (G.neighborFinset z₁ ∩ (R \ S)).card + (G.neighborFinset z₂ ∩ (R \ S)).card := by
    rw [cutEdgeCount_def, Finset.sum_pair h12]
  have hz1_bound : (if G.Adj z₁ z₂ then 1 else 0) + (G.neighborFinset z₁ ∩ (R \ S)).card ≤
      (G.neighborFinset z₁ ∩ R).card := by
    by_cases hadj : G.Adj z₁ z₂
    · simp only [hadj, ↓reduceIte]
      have hsub : insert z₂ (G.neighborFinset z₁ ∩ (R \ S)) ⊆ G.neighborFinset z₁ ∩ R := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hw2 | hw'
        · rw [hw2]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z₁ z₂).mpr hadj, hz₂⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hw').1, Finset.sdiff_subset (Finset.mem_inter.mp hw').2⟩
      have hz2_not : z₂ ∉ G.neighborFinset z₁ ∩ (R \ S) := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_of_mem (by simp))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz2_not] at hle
      omega
    · simp only [hadj, ↓reduceIte, zero_add]
      exact Finset.card_le_card
        (Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
  have hz2_bound : (G.neighborFinset z₂ ∩ (R \ S)).card ≤ (G.neighborFinset z₂ ∩ R).card :=
    Finset.card_le_card (Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
  omega

/-- A `5`-vertex induced subgraph with `9` edges has minimum induced degree at least `3`. -/
theorem five_set_e9_min_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    (he9 : (G.induce (R : Set V)).edgeFinset.card = 9) :
    ∀ z ∈ R, 3 ≤ (G.neighborFinset z ∩ R).card := fun z hz ↦ by
  have hle := five_set_erase_one_bound G hR5 hz
  omega

/-- In a `5`-vertex induced subgraph with `8` edges, at most `1` vertex has induced degree
`≤ 2`, and any such vertex has induced degree exactly `2`. -/
theorem five_set_e8_T_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    (he8 : (G.induce (R : Set V)).edgeFinset.card = 8) :
    let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
    T.card ≤ 1 ∧ ∀ z ∈ T, (G.neighborFinset z ∩ R).card = 2 := by
  intro T
  constructor
  · by_contra h2
    have hge2 : 2 ≤ T.card := by omega
    obtain ⟨S, hST, hS2⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨z₁, z₂, h12, hSeq⟩ := Finset.card_eq_two.mp hS2
    have hz1 := Finset.mem_filter.mp
      (hST (hSeq ▸ Finset.mem_insert_self z₁ {z₂}))
    have hz2 := Finset.mem_filter.mp
      (hST (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)))
    have hle := five_set_erase_two_bound G hR5 hz1.1 hz2.1 h12
    omega
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hle := five_set_erase_one_bound G hR5 hz'.1
    omega

/-- Degree and adjacency structure of the low-degree set `T` in a `5`-vertex induced subgraph
with `7` edges. -/
theorem five_set_e7_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    (he7 : (G.induce (R : Set V)).edgeFinset.card = 7) :
    let T := R.filter fun z ↦ (G.neighborFinset z ∩ R).card ≤ 2
    T.card ≤ 3 ∧
      (T.card = 1 → ∀ z ∈ T, 1 ≤ (G.neighborFinset z ∩ R).card) ∧
      (2 ≤ T.card → ∀ z ∈ T, (G.neighborFinset z ∩ R).card = 2) ∧
      (T.card = 3 → ∀ y ∈ R \ T, ∀ z ∈ T, G.Adj y z) := by
  intro T
  have hT_sub : T ⊆ R := Finset.filter_subset _ _
  have hT_le5 : T.card ≤ 5 := hR5 ▸ Finset.card_le_card hT_sub
  have hsum_all : ∑ z ∈ T, (G.neighborFinset z ∩ R).card +
      ∑ z ∈ R \ T, (G.neighborFinset z ∩ R).card = 14 := by
    have hs := Finset.sum_sdiff hT_sub (f := fun z ↦ (G.neighborFinset z ∩ R).card)
    rw [sum_indeg_eq_two_mul_edges_ew, he7] at hs
    omega
  have hT_le : ∑ z ∈ T, (G.neighborFinset z ∩ R).card ≤ 2 * T.card := by
    calc _ ≤ ∑ _z ∈ T, 2 := Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2
      _ = 2 * T.card := by simp [mul_comm]
  have hRT_le : ∑ y ∈ R \ T, (G.neighborFinset y ∩ R).card ≤ 4 * (R \ T).card := by
    calc _ ≤ ∑ _y ∈ R \ T, 4 := Finset.sum_le_sum fun y hy ↦ by
          have := indeg_le_card_sub_one_ew G (Finset.sdiff_subset hy); omega
      _ = 4 * (R \ T).card := by simp [mul_comm]
  have hRT_ge : 3 * (R \ T).card ≤ ∑ y ∈ R \ T, (G.neighborFinset y ∩ R).card := by
    calc 3 * (R \ T).card = ∑ _y ∈ R \ T, 3 := by simp [mul_comm]
      _ ≤ ∑ y ∈ R \ T, (G.neighborFinset y ∩ R).card := Finset.sum_le_sum fun y hy ↦ by
          have hnot := (Finset.mem_sdiff.mp hy).2
          simp only [T, Finset.mem_filter, (Finset.mem_sdiff.mp hy).1, true_and, not_le] at hnot
          omega
  have hcard_split : (R \ T).card = 5 - T.card := by
    rw [Finset.card_sdiff_of_subset hT_sub, hR5]
  have hT3 : T.card ≤ 3 := by omega
  have hdeg1 : ∀ z ∈ T, 1 ≤ (G.neighborFinset z ∩ R).card := fun z hz ↦ by
    have hle := five_set_erase_one_bound G hR5 (hT_sub hz)
    omega
  have h2_deg2 : 2 ≤ T.card → ∀ z ∈ T, (G.neighborFinset z ∩ R).card = 2 := by
    intro hT2 z hz
    have hzR := hT_sub hz
    have hle2 := (Finset.mem_filter.mp hz).2
    by_contra hne
    have h1 : (G.neighborFinset z ∩ R).card = 1 := by
      have := hdeg1 z hz; omega
    have hrest : (G.induce ((R.erase z : Finset V) : Set V)).edgeFinset.card = 6 := by
      have hle6 : (G.induce ((R.erase z : Finset V) : Set V)).edgeFinset.card ≤ 6 := by
        have hle' := edges_induce_le_choose_two_ew G (R.erase z)
        rw [Finset.card_erase_of_mem hzR, hR5] at hle'
        exact hle'.trans (by decide)
      have hdisj : Disjoint ({z} : Finset V) (R.erase z) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase z R)
      have hpart := card_edgeFinset_induce_union G hdisj
      rw [← Finset.insert_eq, Finset.insert_erase hzR] at hpart
      have h0 : (G.induce (({z} : Finset V) : Set V)).edgeFinset.card = 0 := by
        have h0' := edges_induce_le_choose_two_ew G {z}
        rw [Finset.card_singleton] at h0'
        exact Nat.le_zero.mp (h0'.trans (by decide))
      have hcut : cutEdgeCount G {z} (R.erase z) ≤ 1 := by
        rw [cutEdgeCount_def, Finset.sum_singleton]
        exact (Finset.card_le_card
          (Finset.inter_subset_inter Subset.rfl (Finset.erase_subset z R))).trans_eq h1
      omega
    have hall4 : ∀ w ∈ R.erase z, (G.neighborFinset w ∩ R.erase z).card = 3 := by
      have hsum_er := sum_indeg_eq_two_mul_edges_ew G (R.erase z)
      rw [hrest] at hsum_er
      have hcard_er : (R.erase z).card = 4 := by rw [Finset.card_erase_of_mem hzR, hR5]
      intro w hw
      have hle3 : (G.neighborFinset w ∩ R.erase z).card ≤ 3 := by
        have := indeg_le_card_sub_one_ew G hw; omega
      by_contra hlt3
      rw [← Finset.add_sum_erase (R.erase z) _ hw] at hsum_er
      have hrest_le : ∑ u ∈ (R.erase z).erase w, (G.neighborFinset u ∩ R.erase z).card ≤
          3 * 3 := by
        calc _ ≤ ∑ _u ∈ (R.erase z).erase w, 3 := Finset.sum_le_sum fun u hu ↦ by
                have := indeg_le_card_sub_one_ew G (Finset.erase_subset _ _ hu); omega
          _ = 3 * ((R.erase z).erase w).card := by simp [mul_comm]
          _ = 3 * 3 := by rw [Finset.card_erase_of_mem hw, hcard_er]
      omega
    obtain ⟨z', hz'T, hz'ne⟩ : ∃ z' ∈ T, z' ≠ z := by
      have hpos : (T.erase z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hz]; omega
      obtain ⟨z', hz'⟩ := hpos
      exact ⟨z', Finset.erase_subset _ _ hz', (Finset.mem_erase.mp hz').1⟩
    have hz'_er : z' ∈ R.erase z := Finset.mem_erase.mpr ⟨hz'ne, hT_sub hz'T⟩
    have h3 := hall4 z' hz'_er
    have hle2' := (Finset.mem_filter.mp hz'T).2
    have hsub : G.neighborFinset z' ∩ R.erase z ⊆ G.neighborFinset z' ∩ R :=
      Finset.inter_subset_inter Subset.rfl (Finset.erase_subset z R)
    have hcard_le := Finset.card_le_card hsub
    omega
  refine ⟨hT3, fun _ z hz ↦ hdeg1 z hz, h2_deg2, fun hT3' y hy z hz ↦ ?_⟩
  have hy_deg4 : (G.neighborFinset y ∩ R).card = 4 := by
    have hyR : y ∈ R := Finset.sdiff_subset hy
    have hle4 : (G.neighborFinset y ∩ R).card ≤ 4 := by
      have := indeg_le_card_sub_one_ew G hyR; omega
    by_contra hlt4
    have hRT2 : (R \ T).card = 2 := by omega
    rw [← Finset.add_sum_erase (R \ T) _ hy] at hsum_all
    have hother : ∑ y' ∈ (R \ T).erase y, (G.neighborFinset y' ∩ R).card ≤ 4 := by
      have hcard1 : ((R \ T).erase y).card = 1 := by rw [Finset.card_erase_of_mem hy, hRT2]
      obtain ⟨y', hy'⟩ := Finset.card_eq_one.mp hcard1
      rw [hy', Finset.sum_singleton]
      have hy'R : y' ∈ R := Finset.sdiff_subset (Finset.erase_subset _ _
        (hy' ▸ Finset.mem_singleton_self y'))
      have := indeg_le_card_sub_one_ew G hy'R; omega
    omega
  have hsub : G.neighborFinset y ∩ R ⊆ R.erase y := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hyw, hwR⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self y (h ▸ hyw), hwR⟩
  have hyR : y ∈ R := Finset.sdiff_subset hy
  have heq : G.neighborFinset y ∩ R = R.erase y :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hyR, hR5, hy_deg4])
  have hyz : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hz)
  have hz_mem : z ∈ G.neighborFinset y ∩ R := heq.symm ▸ Finset.mem_erase.mpr ⟨hyz, hT_sub hz⟩
  exact (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz_mem).1

/-- Any `5`-vertex induced subgraph with at least `7` edges is connected. -/
theorem five_set_connected_of_seven_edges {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset V} (hR5 : R.card = 5)
    (he7 : 7 ≤ (G.induce (R : Set V)).edgeFinset.card) :
    (G.induce (R : Set V)).Connected := by
  classical
  have hne : Nonempty ↥(R : Set V) := by
    have hpos : 0 < R.card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨z, hz⟩⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, hne⟩
  by_contra hnr
  let comp := {w : ↥(R : Set V) | (G.induce (R : Set V)).Reachable u w}
  let A : Finset ↥(R : Set V) := Finset.univ.filter fun w ↦ w ∈ comp
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hvAc : v ∈ (Aᶜ : Finset ↥(R : Set V)) := Finset.mem_compl.mpr fun h ↦
    hnr (Finset.mem_filter.mp h).2
  have hcut0 : cutEdgeCount (G.induce (R : Set V)) A Aᶜ = 0 := by
    rw [cutEdgeCount_def]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hxy, hyc⟩
    have hxReach : (G.induce (R : Set V)).Reachable u x := (Finset.mem_filter.mp hx).2
    have hxyAdj : (G.induce (R : Set V)).Adj x y :=
      ((G.induce (R : Set V)).mem_neighborFinset x y).mp hxy
    exact (Finset.mem_compl.mp hyc) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxReach.trans hxyAdj.reachable⟩)
  have hpart := card_edgeFinset_eq_induce_add_compl (G.induce (R : Set V)) A
  rw [hcut0, add_zero] at hpart
  have hA_edges : ((G.induce (R : Set V)).induce (A : Set ↥(R : Set V))).edgeFinset.card ≤
      Nat.choose A.card 2 :=
    edges_induce_le_choose_two_ew (G.induce (R : Set V)) A
  have hAc_edges :
      ((G.induce (R : Set V)).induce
        ((Aᶜ : Finset ↥(R : Set V)) : Set ↥(R : Set V))).edgeFinset.card ≤
        Nat.choose (Aᶜ : Finset ↥(R : Set V)).card 2 :=
    edges_induce_le_choose_two_ew (G.induce (R : Set V)) Aᶜ
  have hcard_sum : A.card + (Aᶜ : Finset ↥(R : Set V)).card = 5 := by
    rw [Finset.card_add_card_compl, card_coe_set_ew, hR5]
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
  have hAc_pos : 1 ≤ (Aᶜ : Finset ↥(R : Set V)).card := Finset.card_pos.mpr ⟨v, hvAc⟩
  have ha_le : A.card ≤ 4 := by omega
  interval_cases ha : A.card
  · have hac : (Aᶜ : Finset ↥(R : Set V)).card = 4 := by omega
    rw [hac] at hAc_edges
    have hc1 : Nat.choose 1 2 = 0 := by decide
    have hc2 : Nat.choose 4 2 = 6 := by decide
    omega
  · have hac : (Aᶜ : Finset ↥(R : Set V)).card = 3 := by omega
    rw [hac] at hAc_edges
    have hc1 : Nat.choose 2 2 = 1 := by decide
    have hc2 : Nat.choose 3 2 = 3 := by decide
    omega
  · have hac : (Aᶜ : Finset ↥(R : Set V)).card = 2 := by omega
    rw [hac] at hAc_edges
    have hc1 : Nat.choose 3 2 = 3 := by decide
    have hc2 : Nat.choose 2 2 = 1 := by decide
    omega
  · have hac : (Aᶜ : Finset ↥(R : Set V)).card = 1 := by omega
    rw [hac] at hAc_edges
    have hc1 : Nat.choose 4 2 = 6 := by decide
    have hc2 : Nat.choose 1 2 = 0 := by decide
    omega

end FiveVertexComplement

section NeighborhoodAndComplement

/-- In a `(doubleStar 3 3)`-free graph with `G.degree v = 5`, any neighbor `w` of `v` with
`4 ≤ G.degree w` has at least `G.degree w - 2` common neighbors with `v` and at most `1`
outer edge outside `insert v (G.neighborFinset v)`. -/
theorem neighbor_outer_le_one_ew {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 3).Free G)
    {v : V} (hdv : G.degree v = 5)
    {w : V} (hwN : w ∈ G.neighborFinset v) (hw4 : 4 ≤ G.degree w) :
    let H := insert v (G.neighborFinset v)
    G.degree w - 2 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card ∧
      (G.neighborFinset w \ H).card ≤ 1 ∧
      outerEdgeCount G H w ≤ 1 := by
  intro H
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
  have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvw (by omega) hw4
  rw [Finset.inter_comm] at hcomm
  have hsub_disj : Disjoint (insert v (G.neighborFinset w ∩ G.neighborFinset v))
      (G.neighborFinset w \ H) := by
    rw [Finset.disjoint_left]
    intro z hzl hzr
    have hzH : z ∈ H := by
      rcases Finset.mem_insert.mp hzl with hzv | hzi
      · rw [hzv]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hzi).2
    exact (Finset.mem_sdiff.mp hzr).2 hzH
  have hsub : insert v (G.neighborFinset w ∩ G.neighborFinset v) ∪ (G.neighborFinset w \ H) ⊆
      G.neighborFinset w := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzl | hzr
    · rcases Finset.mem_insert.mp hzl with hzv | hzi
      · rw [hzv]; exact (G.mem_neighborFinset w v).mpr hvw.symm
      · exact (G.mem_neighborFinset w z).mpr
          ((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hzi).1)
    · exact (Finset.mem_sdiff.mp hzr).1
  have hv_not : v ∉ G.neighborFinset w ∩ G.neighborFinset v := fun h ↦
    G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hsub_disj, Finset.card_insert_of_notMem hv_not,
    G.card_neighborFinset_eq_degree] at hle
  rw [outerEdgeCount_def]
  omega

/-- Splits `G.degree z` for `z ∉ insert v (G.neighborFinset v)` across `Hᶜ`,
`A ⊆ G.neighborFinset v`, and `G.neighborFinset v \ A`. -/
theorem complement_deg_split_ew {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    {A : Finset V} (hAN : A ⊆ G.neighborFinset v)
    {z : V} (hzH : z ∉ insert v (G.neighborFinset v)) :
    let H := insert v (G.neighborFinset v)
    let U := G.neighborFinset v \ A
    G.degree z = (G.neighborFinset z ∩ Hᶜ).card +
      (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ U).card := by
  intro H U
  have hdisj1 : Disjoint (Hᶜ : Finset V) A := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_compl.mp hx1) (Finset.mem_insert_of_mem (hAN hx2))
  have hdisj2 : Disjoint ((Hᶜ : Finset V) ∪ A) U := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_union.mp hx1 with hxc | hxa
    · exact (Finset.mem_compl.mp hxc) (Finset.mem_insert_of_mem (Finset.sdiff_subset hx2))
    · exact (Finset.mem_sdiff.mp hx2).2 hxa
  have hunion : (Hᶜ : Finset V) ∪ A ∪ U = ({v}ᶜ : Finset V) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_singleton, U, Finset.mem_sdiff,
      H, Finset.mem_insert, not_or]
    constructor
    · rintro ((⟨hxv, _⟩ | hxA) | ⟨hxN, _⟩)
      · exact hxv
      · exact ((G.mem_neighborFinset v x).mp (hAN hxA)).ne.symm
      · exact ((G.mem_neighborFinset v x).mp hxN).ne.symm
    · intro hxv
      by_cases hxN : x ∈ G.neighborFinset v
      · by_cases hxA : x ∈ A
        · exact Or.inl (Or.inr hxA)
        · exact Or.inr ⟨hxN, hxA⟩
      · exact Or.inl (Or.inl ⟨hxv, hxN⟩)
  have hv_not_z : v ∉ G.neighborFinset z := fun h ↦
    hzH (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr
      ((G.mem_neighborFinset z v).mp h).symm))
  have hsub : G.neighborFinset z ⊆ ({v}ᶜ : Finset V) := fun x hx ↦
    Finset.mem_compl.mpr (fun h ↦ hv_not_z (Finset.mem_singleton.mp h ▸ hx))
  calc G.degree z
      = (G.neighborFinset z).card := (G.card_neighborFinset_eq_degree z).symm
    _ = (G.neighborFinset z ∩ (Hᶜ ∪ A ∪ U)).card := by
          rw [hunion, Finset.inter_eq_left.mpr hsub]
    _ = ((G.neighborFinset z ∩ Hᶜ ∪ G.neighborFinset z ∩ A) ∪ G.neighborFinset z ∩ U).card := by
          rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    _ = (G.neighborFinset z ∩ Hᶜ ∪ G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ U).card :=
          Finset.card_union_of_disjoint
            (Disjoint.mono
              (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
                (Finset.inter_subset_right.trans Finset.subset_union_right))
              Finset.inter_subset_right hdisj2)
    _ = (G.neighborFinset z ∩ Hᶜ).card +
          (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ U).card := by
          rw [Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj1)]

/-- In a `(doubleStar 3 3)`-free graph with `G.degree v = 5`, a vertex
`z ∉ insert v (G.neighborFinset v)` (`4 ≤ G.degree z`) adjacent to `w ∈ A ⊆ G.neighborFinset v`
(`∀ x ∈ A, 4 ≤ G.degree x`) has at least `G.degree w + G.degree z - 6` neighbors in
`G.neighborFinset v`. -/
theorem complement_vertex_common_in_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 3).Free G)
    {v : V} (hdv : G.degree v = 5)
    {A : Finset V} (hAN : A ⊆ G.neighborFinset v)
    (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    {z : V} (hzH : z ∉ insert v (G.neighborFinset v)) (hz4 : 4 ≤ G.degree z)
    {w : V} (hwA : w ∈ A) (hwz : G.Adj w z) :
    let U := G.neighborFinset v \ A
    G.degree w + G.degree z - 6 ≤
      (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ U).card := by
  intro U
  let H := insert v (G.neighborFinset v)
  have hw4 := hA4 w hwA
  have hwN := hAN hwA
  have hnout := (neighbor_outer_le_one_ew hfree hdv hwN hw4).2.1
  have hz_sdiff : z ∈ G.neighborFinset w \ H :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, hzH⟩
  have hsdiff_eq : G.neighborFinset w \ H = {z} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz_sdiff) ?_).symm
    simpa using hnout
  have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hwz hw4 hz4
  have hsub : G.neighborFinset w ∩ G.neighborFinset z ⊆
      ((G.neighborFinset z ∩ A).erase w) ∪ (G.neighborFinset z ∩ U) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxw, hxz⟩
    have hxH : x ∈ H := by
      by_contra hnot
      have hmem : x ∈ G.neighborFinset w \ H := Finset.mem_sdiff.mpr ⟨hxw, hnot⟩
      rw [hsdiff_eq, Finset.mem_singleton] at hmem
      exact G.notMem_neighborFinset_self z (hmem ▸ hxz)
    rcases Finset.mem_insert.mp hxH with hxv | hxN
    · rw [hxv] at hxz
      exact (hzH (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr
        ((G.mem_neighborFinset z v).mp hxz).symm))).elim
    · have hxw_ne : x ≠ w := fun h ↦ G.notMem_neighborFinset_self w (h ▸ hxw)
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hxw_ne, Finset.mem_inter.mpr ⟨hxz, hxA⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hxz, Finset.mem_sdiff.mpr ⟨hxN, hxA⟩⟩)
  have hw_mem : w ∈ G.neighborFinset z ∩ A :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hwA⟩
  have hle := Finset.card_le_card hsub
  have hle_sum := hle.trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hw_mem] at hle_sum
  have h1 : 1 ≤ (G.neighborFinset z ∩ A).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
  omega

/-- Under the standing hypotheses of `complement_vertex_common_in_A`, any vertex `z ∈ Hᶜ` with
`3 ≤ (G.neighborFinset z ∩ Hᶜ).card` has no neighbors in `A`. -/
theorem complement_indeg_ge3_disjoint_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 3).Free G)
    {v : V} (hdv : G.degree v = 5)
    {A : Finset V} (hAN : A ⊆ G.neighborFinset v)
    (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    {z : V} (hzR : z ∈ (insert v (G.neighborFinset v))ᶜ)
    (hzR3 : 3 ≤ (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card) :
    (G.neighborFinset z ∩ A).card = 0 := by
  by_contra hne
  have hpos : 0 < (G.neighborFinset z ∩ A).card := Nat.pos_of_ne_zero hne
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_inter.mp hw with ⟨hzw, hwA⟩
  have hwz : G.Adj w z := ((G.mem_neighborFinset z w).mp hzw).symm
  have hzH : z ∉ insert v (G.neighborFinset v) := Finset.mem_compl.mp hzR
  have hdeg := complement_deg_split_ew G hAN hzH
  have hcomm := complement_vertex_common_in_A hfree hdv hAN hA4 hzH (by omega) hwA hwz
  have hw4 := hA4 w hwA
  omega

/-- Under the standing hypotheses of `complement_vertex_common_in_A`, if `z ∈ Hᶜ` has induced
degree `2` inside `Hᶜ` and at least `2` neighbors in `A`, then every neighbor of `z` in `A`
has degree `4`. -/
theorem complement_indeg_two_card_ge2_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 3).Free G)
    {v : V} (hdv : G.degree v = 5)
    {A : Finset V} (hAN : A ⊆ G.neighborFinset v)
    (hA4 : ∀ w ∈ A, 4 ≤ G.degree w)
    {z : V} (hzR : z ∈ (insert v (G.neighborFinset v))ᶜ)
    (hzR2 : (G.neighborFinset z ∩ (insert v (G.neighborFinset v))ᶜ).card = 2)
    (hzA2 : 2 ≤ (G.neighborFinset z ∩ A).card) :
    ∀ w ∈ G.neighborFinset z ∩ A, G.degree w = 4 := by
  intro w hw
  rcases Finset.mem_inter.mp hw with ⟨hzw, hwA⟩
  have hwz : G.Adj w z := ((G.mem_neighborFinset z w).mp hzw).symm
  have hzH : z ∉ insert v (G.neighborFinset v) := Finset.mem_compl.mp hzR
  have hdeg := complement_deg_split_ew G hAN hzH
  have hcomm := complement_vertex_common_in_A hfree hdv hAN hA4 hzH (by omega) hwA hwz
  have hw4 := hA4 w hwA
  omega

/-- Double-counting identity equating outer edges from `A` to `Hᶜ` with complement-to-`A`
neighborhood sizes. -/
theorem sum_outer_eq_sum_complement_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H A : Finset V) :
    ∑ w ∈ A, outerEdgeCount G H w =
      ∑ z ∈ Hᶜ, (G.neighborFinset z ∩ A).card := by
  calc
    ∑ w ∈ A, outerEdgeCount G H w
        = ∑ w ∈ A, (G.neighborFinset w ∩ Hᶜ).card := Finset.sum_congr rfl fun w _ ↦ by
            rw [outerEdgeCount_def, Finset.sdiff_eq_inter_compl]
    _ = cutEdgeCount G A Hᶜ := rfl
    _ = cutEdgeCount G Hᶜ A := cutEdgeCount_comm G A Hᶜ
    _ = ∑ z ∈ Hᶜ, (G.neighborFinset z ∩ A).card := rfl

/-- If every vertex in `A` sends at most `1` outer edge outside `H`, then distinct vertices in
`Hᶜ` have disjoint neighborhoods inside `A`. -/
theorem disjoint_complement_inter_of_outer_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H A : Finset V}
    (hout : ∀ w ∈ A, outerEdgeCount G H w ≤ 1)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ Hᶜ) (hz₂ : z₂ ∈ Hᶜ) (h12 : z₁ ≠ z₂) :
    Disjoint (G.neighborFinset z₁ ∩ A) (G.neighborFinset z₂ ∩ A) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases Finset.mem_inter.mp hw1 with ⟨hz1w, hwA⟩
  have hz2w := (Finset.mem_inter.mp hw2).1
  have hsub : ({z₁, z₂} : Finset V) ⊆ G.neighborFinset w \ H := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz_eq | hz'
    · rw [hz_eq]
      exact Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset w z₁).mpr ((G.mem_neighborFinset z₁ w).mp hz1w).symm,
          Finset.mem_compl.mp hz₁⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset w z₂).mpr ((G.mem_neighborFinset z₂ w).mp hz2w).symm,
          Finset.mem_compl.mp hz₂⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair h12, ← outerEdgeCount_def] at hle
  have := hout w hwA
  omega

/-- A topologically planar graph cannot have a degree-`5` vertex `v` whose neighborhood induces
four vertices of induced degree `3` and one vertex of induced degree `2`. -/
theorem five_set_outerplanar_deg_33332_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {v y₀ : V} (hdv : G.degree v = 5) (hyN : y₀ ∈ G.neighborFinset v)
    (hy_deg2 : (G.neighborFinset y₀ ∩ G.neighborFinset v).card = 2)
    (hother3 : ∀ w ∈ (G.neighborFinset v).erase y₀,
      (G.neighborFinset w ∩ G.neighborFinset v).card = 3) :
    False := by
  classical
  let N := G.neighborFinset v
  let M := N.erase y₀
  let P := G.neighborFinset y₀ ∩ N
  have hN5 : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hM4 : M.card = 4 := by rw [Finset.card_erase_of_mem hyN, hN5]
  have hPsub : P ⊆ M := fun w hw ↦ by
    rcases Finset.mem_inter.mp hw with ⟨hyw, hwN⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self y₀ (h ▸ hyw), hwN⟩
  have hP2 : P.card = 2 := hy_deg2
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hP2
  have hpP : p ∈ P := hPeq ▸ Finset.mem_insert_self p {q}
  have hqP : q ∈ P := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hpM : p ∈ M := hPsub hpP
  have hqM : q ∈ M := hPsub hqP
  have hpN : p ∈ N := Finset.erase_subset _ _ hpM
  have hqN : q ∈ N := Finset.erase_subset _ _ hqM
  have hdiff_card : (M \ P).card = 2 := by
    rw [Finset.card_sdiff_of_subset hPsub, hM4, hP2]
  obtain ⟨r, s, hrs, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have hr_mem : r ∈ M \ P := hdiff_eq ▸ Finset.mem_insert_self r {s}
  have hs_mem : s ∈ M \ P := hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hrM : r ∈ M := (Finset.mem_sdiff.mp hr_mem).1
  have hsM : s ∈ M := (Finset.mem_sdiff.mp hs_mem).1
  have hrP : r ∉ P := (Finset.mem_sdiff.mp hr_mem).2
  have hsP : s ∉ P := (Finset.mem_sdiff.mp hs_mem).2
  have hrN : r ∈ N := Finset.erase_subset _ _ hrM
  have hsN : s ∈ N := Finset.erase_subset _ _ hsM
  have hry_ne : r ≠ y₀ := (Finset.mem_erase.mp hrM).1
  have hsy_ne : s ≠ y₀ := (Finset.mem_erase.mp hsM).1
  have hpr_ne : p ≠ r := fun h ↦ hrP (h ▸ hpP)
  have hqr_ne : q ≠ r := fun h ↦ hrP (h ▸ hqP)
  have hps_ne : p ≠ s := fun h ↦ hsP (h ▸ hpP)
  have hqs_ne : q ≠ s := fun h ↦ hsP (h ▸ hqP)
  have hr_not_y : ¬ G.Adj r y₀ := fun h ↦
    hrP (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y₀ r).mpr h.symm, hrN⟩)
  have hs_not_y : ¬ G.Adj s y₀ := fun h ↦
    hsP (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y₀ s).mpr h.symm, hsN⟩)
  have hr_eq : G.neighborFinset r ∩ N = M.erase r := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · rcases Finset.mem_inter.mp hw with ⟨hrw, hwN⟩
      have hwr_ne : w ≠ r := fun h ↦ G.notMem_neighborFinset_self r (h ▸ hrw)
      have hwy_ne : w ≠ y₀ := fun h ↦
        hr_not_y ((G.mem_neighborFinset r y₀).mp (h ▸ hrw))
      exact Finset.mem_erase.mpr ⟨hwr_ne, Finset.mem_erase.mpr ⟨hwy_ne, hwN⟩⟩
    · rw [Finset.card_erase_of_mem hrM, hM4, hother3 r hrM]
  have hs_eq : G.neighborFinset s ∩ N = M.erase s := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · rcases Finset.mem_inter.mp hw with ⟨hsw, hwN⟩
      have hws_ne : w ≠ s := fun h ↦ G.notMem_neighborFinset_self s (h ▸ hsw)
      have hwy_ne : w ≠ y₀ := fun h ↦
        hs_not_y ((G.mem_neighborFinset s y₀).mp (h ▸ hsw))
      exact Finset.mem_erase.mpr ⟨hws_ne, Finset.mem_erase.mpr ⟨hwy_ne, hwN⟩⟩
    · rw [Finset.card_erase_of_mem hsM, hM4, hother3 s hsM]
  have hrp : G.Adj p r := ((G.mem_neighborFinset r p).mp
    (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_erase.mpr ⟨hpr_ne, hpM⟩)).1).symm
  have hrq : G.Adj q r := ((G.mem_neighborFinset r q).mp
    (Finset.mem_inter.mp (hr_eq.symm ▸ Finset.mem_erase.mpr ⟨hqr_ne, hqM⟩)).1).symm
  have hsp : G.Adj p s := ((G.mem_neighborFinset s p).mp
    (Finset.mem_inter.mp (hs_eq.symm ▸ Finset.mem_erase.mpr ⟨hps_ne, hpM⟩)).1).symm
  have hsq : G.Adj q s := ((G.mem_neighborFinset s q).mp
    (Finset.mem_inter.mp (hs_eq.symm ▸ Finset.mem_erase.mpr ⟨hqs_ne, hqM⟩)).1).symm
  have hyp : G.Adj p y₀ := ((G.mem_neighborFinset y₀ p).mp (Finset.mem_inter.mp hpP).1).symm
  have hyq : G.Adj q y₀ := ((G.mem_neighborFinset y₀ q).mp (Finset.mem_inter.mp hqP).1).symm
  have hsub3 : ({y₀, r, s} : Finset V) ⊆
      G.neighborFinset p ∩ G.neighborFinset q ∩ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw <;> rw [hw]
    · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset p y₀).mpr hyp, (G.mem_neighborFinset q y₀).mpr hyq⟩, hyN⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset p r).mpr hrp, (G.mem_neighborFinset q r).mpr hrq⟩, hrN⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset p s).mpr hsp, (G.mem_neighborFinset q s).mpr hsq⟩, hsN⟩
  have hcard3 : ({y₀, r, s} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hry_ne.symm, hsy_ne.symm]),
      Finset.card_pair hrs]
  have hle2 := card_inter_neighborFinset_le_two_of_isTopologicallyPlanar hpl hpN hqN hpq
  have hle3 := Finset.card_le_card hsub3
  omega

end NeighborhoodAndComplement

section InitialEliminations

/-- An `11`-vertex, `(doubleStar 3 3)`-free topologically planar graph with at least `23` edges
has no vertex of degree `≥ 7`. -/
theorem n11_deg_ge7_absurd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (h23 : 23 ≤ G.edgeFinset.card)
    {v : V} (hdv : 7 ≤ G.degree v) :
    False := by
  classical
  have hN_le3 : ∀ w ∈ G.neighborFinset v, G.degree w ≤ 3 := fun w hw ↦ by
    by_contra hgt
    exact claim_clm1 hfree ((G.mem_neighborFinset v w).mp hw) hdv (by omega)
  let A := G.neighborFinset v
  have hA_card : A.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hv_notA : v ∉ A := G.notMem_neighborFinset_self v
  have hA_sub : A ⊆ ({v}ᶜ : Finset V) := fun w hw ↦
    Finset.mem_compl.mpr (fun h ↦ hv_notA (Finset.mem_singleton.mp h ▸ hw))
  have hA_le10 : A.card ≤ 10 := by
    have hle := Finset.card_le_card hA_sub
    rw [Finset.card_compl, Finset.card_singleton, hcard] at hle
    exact hle
  by_cases h10 : A.card = 10
  · have hA_eq : A = ({v}ᶜ : Finset V) :=
      Finset.eq_of_subset_of_card_le hA_sub (by
        rw [Finset.card_compl, Finset.card_singleton, hcard, h10])
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hsum
    have hcompl : Finset.univ.erase v = A := by
      rw [hA_eq]; ext w; simp [Finset.mem_erase, Finset.mem_compl]
    have hsumA : ∑ w ∈ A, G.degree w ≤ 3 * A.card := by
      calc _ ≤ ∑ _w ∈ A, 3 := Finset.sum_le_sum hN_le3
        _ = 3 * A.card := by simp [mul_comm]
    rw [hcompl] at hsum
    omega
  · let B := (Aᶜ : Finset V)
    have hB_card : B.card = 11 - A.card := by
      rw [Finset.card_compl, hcard]
    have hbip := card_bipartite_cutEdgeCount_le hpl (disjoint_compl_right : Disjoint A B)
      (by omega)
    have hpart := card_edgeFinset_eq_induce_add_compl G A
    have hsumA_deg : 2 * (G.induce (A : Set V)).edgeFinset.card + cutEdgeCount G A B =
        ∑ w ∈ A, G.degree w := by
      have hs := sum_indeg_eq_two_mul_edges_ew G A
      rw [cutEdgeCount_def, ← hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← G.card_neighborFinset_eq_degree,
        ← Finset.card_inter_add_card_sdiff (G.neighborFinset w) A,
        Finset.sdiff_eq_inter_compl]
    have hsumA_le : ∑ w ∈ A, G.degree w ≤ 3 * A.card := by
      calc _ ≤ ∑ _w ∈ A, 3 := Finset.sum_le_sum hN_le3
        _ = 3 * A.card := by simp [mul_comm]
    let R := B.erase v
    have hvB : v ∈ B := Finset.mem_compl.mpr hv_notA
    have hR_card : R.card = 10 - A.card := by
      rw [Finset.card_erase_of_mem hvB, hB_card]; omega
    have hdisj_vR : Disjoint ({v} : Finset V) R :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v B)
    have hunion_vR : {v} ∪ R = B := by
      rw [← Finset.insert_eq, Finset.insert_erase hvB]
    have hB_edges := card_edgeFinset_induce_union G hdisj_vR
    rw [hunion_vR] at hB_edges
    dsimp only [B] at hB_card hbip hsumA_deg hB_edges
    have hv_edges : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
      have hle := edges_induce_le_choose_two_ew G {v}
      rw [Finset.card_singleton] at hle
      exact Nat.le_zero.mp (hle.trans (by decide))
    have hcut_vR : cutEdgeCount G {v} R = 0 := by
      rw [cutEdgeCount_def, Finset.sum_singleton, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwA, hwR⟩
      exact (Finset.mem_compl.mp (Finset.erase_subset v B hwR)) hwA
    have hR_edges : (G.induce (R : Set V)).edgeFinset.card ≤ Nat.choose R.card 2 :=
      edges_induce_le_choose_two_ew G R
    have hA_range : A.card = 7 ∨ A.card = 8 ∨ A.card = 9 := by omega
    rcases hA_range with h7 | h8 | h9
    · rw [h7] at hB_card hR_card hsumA_le
      have hR3 : (G.induce (R : Set V)).edgeFinset.card ≤ 3 := by
        rw [hR_card] at hR_edges; exact hR_edges.trans (by decide)
      omega
    · rw [h8] at hB_card hR_card hsumA_le
      have hR2 : (G.induce (R : Set V)).edgeFinset.card ≤ 1 := by
        rw [hR_card] at hR_edges; exact hR_edges.trans (by decide)
      omega
    · rw [h9] at hB_card hR_card hsumA_le
      have hR1 : (G.induce (R : Set V)).edgeFinset.card ≤ 0 := by
        rw [hR_card] at hR_edges; exact hR_edges.trans (by decide)
      omega

/-- An `11`-vertex, `(doubleStar 3 3)`-free topologically planar graph with at least `23` edges
and maximum degree `≤ 6` has no vertex of degree `6`. -/
theorem n11_deg6_absurd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 3).Free G) (h23 : 23 ≤ G.edgeFinset.card)
    (hmax6 : ∀ v : V, G.degree v ≤ 6) {v₀ : V} (hdv0 : G.degree v₀ = 6) :
    False := by
  classical
  by_cases hedge : ∃ x y : V, G.Adj x y ∧ 4 ≤ G.degree x ∧ G.degree y = 6
  · obtain ⟨x, y, hxy, hdx, hdy⟩ := hedge
    let H := insert y (G.neighborFinset y)
    obtain ⟨hH7, hHbd⟩ := six_ge4_cut_bound_s33 G hpl hfree hxy hdx hdy
    change H.card = 7 at hH7
    change (G.induce (H : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 16 at hHbd
    have hHc4 : (Hᶜ : Finset V).card = 4 := by rw [Finset.card_compl, hcard, hH7]
    have hHc_le : (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card ≤ 6 := by
      have hle := edges_induce_le_choose_two_ew G Hᶜ
      rw [hHc4] at hle
      exact hle.trans (by decide)
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    omega
  · push Not at hedge
    let A := Finset.univ.filter fun v : V ↦ G.degree v ≤ 3
    let B := Finset.univ.filter fun v : V ↦ G.degree v = 4 ∨ G.degree v = 5
    let C := Finset.univ.filter fun v : V ↦ G.degree v = 6
    have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_AC : Disjoint A C := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_BC : Disjoint B C := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have hABC : A ∪ B ∪ C = Finset.univ := by
      ext v
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hmax6 v; omega
    have hpart_card : A.card + B.card + C.card = 11 := by
      rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_AB_C,
        hABC, Finset.card_univ, hcard]
    have hc_adj_A : ∀ c ∈ C, G.neighborFinset c ⊆ A := fun c hc w hw ↦ by
      have hdc : G.degree c = 6 := (Finset.mem_filter.mp hc).2
      have hcw : G.Adj w c := ((G.mem_neighborFinset c w).mp hw).symm
      have hdw3 : G.degree w ≤ 3 := by
        by_contra h4
        exact hedge w c hcw (by omega) hdc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw3⟩
    have hv0C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv0⟩
    have hA_ge6 : 6 ≤ A.card := by
      have hle := Finset.card_le_card (hc_adj_A v₀ hv0C)
      rwa [G.card_neighborFinset_eq_degree, hdv0] at hle
    have hC_ge1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv0C⟩
    have hbip := card_bipartite_cutEdgeCount_le hpl hdisj_AC (by omega)
    have hcut_C : cutEdgeCount G A C = 6 * C.card := by
      rw [cutEdgeCount_comm, cutEdgeCount_def]
      calc ∑ c ∈ C, (G.neighborFinset c ∩ A).card
          = ∑ c ∈ C, G.degree c := Finset.sum_congr rfl fun c hc ↦ by
              rw [Finset.inter_eq_left.mpr (hc_adj_A c hc), G.card_neighborFinset_eq_degree]
        _ = ∑ _c ∈ C, 6 := Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        _ = 6 * C.card := by simp [mul_comm]
    have hsum_deg := G.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : V, G.degree v =
        (∑ v ∈ A, G.degree v) + (∑ v ∈ B, G.degree v) + ∑ v ∈ C, G.degree v := by
      rw [← Finset.sum_union hdisj_AB, ← Finset.sum_union hdisj_AB_C, hABC]
    have hsA : ∑ v ∈ A, G.degree v ≤ 3 * A.card := by
      calc _ ≤ ∑ _v ∈ A, 3 := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 3 * A.card := by simp [mul_comm]
    have hsB : ∑ v ∈ B, G.degree v ≤ 5 * B.card := by
      calc _ ≤ ∑ _v ∈ B, 5 := Finset.sum_le_sum fun v hv ↦ by
            have := (Finset.mem_filter.mp hv).2; omega
        _ = 5 * B.card := by simp [mul_comm]
    have hsC : ∑ v ∈ C, G.degree v = 6 * C.card := by
      calc _ = ∑ _v ∈ C, 6 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 6 * C.card := by simp [mul_comm]
    omega

/-- An `11`-vertex, `(doubleStar 3 3)`-free graph with at least `23` edges and maximum degree
`≤ 5` cannot have every degree-`5` vertex adjacent to at least `2` vertices of degree `≤ 3`. -/
theorem n11_all_l_ge2_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hfree : (doubleStar 3 3).Free G)
    (h23 : 23 ≤ G.edgeFinset.card) (hmax5 : ∀ v : V, G.degree v ≤ 5)
    (hall : ∀ v : V, G.degree v = 5 →
      2 ≤ (G.neighborFinset v ∩ Finset.univ.filter (fun u ↦ G.degree u ≤ 3)).card) :
    False := by
  let L := Finset.univ.filter fun v : V ↦ G.degree v ≤ 3
  let B₄ := Finset.univ.filter fun v : V ↦ G.degree v = 4
  let B₅ := Finset.univ.filter fun v : V ↦ G.degree v = 5
  have hdisj_L4 : Disjoint L B₄ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_L5 : Disjoint L B₅ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_45 : Disjoint B₄ B₅ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_L4_5 : Disjoint (L ∪ B₄) B₅ := Finset.disjoint_union_left.mpr ⟨hdisj_L5, hdisj_45⟩
  have hL45 : L ∪ B₄ ∪ B₅ = Finset.univ := by
    ext v
    simp only [L, B₄, B₅, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hmax5 v; omega
  have hpart_card : L.card + B₄.card + B₅.card = 11 := by
    rw [← Finset.card_union_of_disjoint hdisj_L4, ← Finset.card_union_of_disjoint hdisj_L4_5,
      hL45, Finset.card_univ, hcard]
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v =
      (∑ v ∈ L, G.degree v) + (∑ v ∈ B₄, G.degree v) + ∑ v ∈ B₅, G.degree v := by
    rw [← Finset.sum_union hdisj_L4, ← Finset.sum_union hdisj_L4_5, hL45]
  have hsL : ∑ v ∈ L, G.degree v ≤ 3 * L.card := by
    calc _ ≤ ∑ _v ∈ L, 3 := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 3 * L.card := by simp [mul_comm]
  have hs4 : ∑ v ∈ B₄, G.degree v = 4 * B₄.card := by
    calc _ = ∑ _v ∈ B₄, 4 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 4 * B₄.card := by simp [mul_comm]
  have hs5 : ∑ v ∈ B₅, G.degree v = 5 * B₅.card := by
    calc _ = ∑ _v ∈ B₅, 5 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 5 * B₅.card := by simp [mul_comm]
  have hcut_ge : 2 * B₅.card ≤ cutEdgeCount G B₅ L := by
    rw [cutEdgeCount_def]
    calc 2 * B₅.card = ∑ _v ∈ B₅, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ B₅, (G.neighborFinset v ∩ L).card := Finset.sum_le_sum fun v hv ↦
          hall v (Finset.mem_filter.mp hv).2
  have hcut_sum_L : cutEdgeCount G L B₅ + cutEdgeCount G L B₄ + cutEdgeCount G L L =
      ∑ u ∈ L, G.degree u := by
    simp only [cutEdgeCount_def]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdisj_all1 : Disjoint (G.neighborFinset u ∩ B₅) (G.neighborFinset u ∩ B₄) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_45.symm
    have hdisj_all2 : Disjoint ((G.neighborFinset u ∩ B₅) ∪ (G.neighborFinset u ∩ B₄))
        (G.neighborFinset u ∩ L) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_L5.symm,
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_L4.symm⟩
    have hunion_u : (G.neighborFinset u ∩ B₅) ∪ (G.neighborFinset u ∩ B₄) ∪
        (G.neighborFinset u ∩ L) = G.neighborFinset u := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]
      have hcomm_set : B₅ ∪ B₄ ∪ L = Finset.univ := by
        rw [← hL45]; ext x; simp only [Finset.mem_union]; tauto
      rw [hcomm_set, Finset.inter_univ]
    rw [← Finset.card_union_of_disjoint hdisj_all1, ← Finset.card_union_of_disjoint hdisj_all2,
      hunion_u, G.card_neighborFinset_eq_degree]
  have hcomm_L5 : cutEdgeCount G B₅ L = cutEdgeCount G L B₅ := cutEdgeCount_comm G B₅ L
  have hL4_eq : L.card = 4 ∧ B₄.card = 1 ∧ B₅.card = 6 ∧
      cutEdgeCount G B₅ L = 12 ∧ cutEdgeCount G L B₄ = 0 := by omega
  have hall_eq2 : ∀ v ∈ B₅, (G.neighborFinset v ∩ L).card = 2 := fun v hv ↦ by
    by_contra hne
    have hge3 : 3 ≤ (G.neighborFinset v ∩ L).card := by
      have hv_hall : 2 ≤ (G.neighborFinset v ∩ L).card := hall v (Finset.mem_filter.mp hv).2
      omega
    have hsum_cut : cutEdgeCount G B₅ L =
        (G.neighborFinset v ∩ L).card + ∑ u ∈ B₅.erase v, (G.neighborFinset u ∩ L).card := by
      rw [cutEdgeCount_def, ← Finset.add_sum_erase B₅ (fun u ↦ (G.neighborFinset u ∩ L).card) hv]
    have hrest : ∑ u ∈ B₅.erase v, (G.neighborFinset u ∩ L).card ≥ 2 * (B₅.card - 1) := by
      calc 2 * (B₅.card - 1) = ∑ _u ∈ B₅.erase v, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hv, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun u hu ↦ by
            exact hall u (Finset.mem_filter.mp (Finset.erase_subset _ _ hu)).2
    omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hL4_eq.2.1
  have hb4 : b ∈ B₄ := hb_eq ▸ Finset.mem_singleton_self b
  have hdb : G.degree b = 4 := (Finset.mem_filter.mp hb4).2
  have hb_no_L : (G.neighborFinset b ∩ L).card = 0 := by
    have hcb : cutEdgeCount G B₄ L = 0 := by rw [cutEdgeCount_comm, hL4_eq.2.2.2.2]
    rw [cutEdgeCount_def, hb_eq, Finset.sum_singleton] at hcb
    exact hcb
  have hNb_sub_B5 : G.neighborFinset b ⊆ B₅ := fun v hv ↦ by
    have hv_notL : v ∉ L := fun hvL ↦ by
      have h1 : 0 < (G.neighborFinset b ∩ L).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvL⟩⟩
      omega
    have hv_not4 : v ∉ B₄ := fun hvB4 ↦ by
      have hvb : v = b := Finset.mem_singleton.mp (hb_eq ▸ hvB4)
      exact G.notMem_neighborFinset_self b (hvb ▸ hv)
    have hv_univ : v ∈ L ∪ B₄ ∪ B₅ := hL45.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv_univ with h1 | h2
    · rcases Finset.mem_union.mp h1 with hL | h4
      · exact (hv_notL hL).elim
      · exact (hv_not4 h4).elim
    · exact h2
  have hNb_card : (G.neighborFinset b).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdb]
  have hdiff_pos : (B₅ \ G.neighborFinset b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hNb_sub_B5]
    omega
  obtain ⟨w, hw_diff⟩ := hdiff_pos
  have hw5 : w ∈ B₅ := (Finset.mem_sdiff.mp hw_diff).1
  have hw_not_Nb : w ∉ G.neighborFinset b := (Finset.mem_sdiff.mp hw_diff).2
  have hdw : G.degree w = 5 := (Finset.mem_filter.mp hw5).2
  have hw_not_Nb_mem : ∀ v ∈ G.neighborFinset b, ¬ G.Adj v w := fun v hv hvw ↦ by
    have hv5 := hNb_sub_B5 hv
    have hdv5 : G.degree v = 5 := (Finset.mem_filter.mp hv5).2
    have hbv : G.Adj b v := (G.mem_neighborFinset b v).mp hv
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hbv (by omega) (by omega)
    have hvL2 := hall_eq2 v hv5
    let S₁ : Finset V := {b, w}
    let S₂ := G.neighborFinset b ∩ G.neighborFinset v
    let S₃ := G.neighborFinset v ∩ L
    have hS1_sub : S₁ ⊆ G.neighborFinset v := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hzb | hzw
      · rw [hzb]; exact (G.mem_neighborFinset v b).mpr hbv.symm
      · rw [Finset.mem_singleton.mp hzw]; exact (G.mem_neighborFinset v w).mpr hvw
    have hS2_sub : S₂ ⊆ G.neighborFinset v := Finset.inter_subset_right
    have hS3_sub : S₃ ⊆ G.neighborFinset v := Finset.inter_subset_left
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzNb := (Finset.mem_inter.mp hz2).1
      rcases Finset.mem_insert.mp hz1 with hzb | hzw
      · exact G.notMem_neighborFinset_self b (hzb ▸ hzNb)
      · exact hw_not_Nb (Finset.mem_singleton.mp hzw ▸ hzNb)
    have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun z hz1 hz3 ↦ by
      have hzL := (Finset.mem_inter.mp hz3).2
      have hz_deg := (Finset.mem_filter.mp hzL).2
      rcases Finset.mem_insert.mp hz1 with hzb | hzw
      · rw [hzb] at hz_deg; omega
      · rw [Finset.mem_singleton.mp hzw] at hz_deg; omega
    have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun z hz2 hz3 ↦ by
      have hzNb := (Finset.mem_inter.mp hz2).1
      have hzL := (Finset.mem_inter.mp hz3).2
      have hpos : 0 < (G.neighborFinset b ∩ L).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzNb, hzL⟩⟩
      omega
    have hS1_2 : S₁.card = 2 := Finset.card_pair fun h ↦ by
      rw [h] at hdb; omega
    have hle := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12, hS1_2, G.card_neighborFinset_eq_degree, hdv5] at hle
    have hS2_ge2 : 2 ≤ S₂.card := by
      change 2 ≤ (G.neighborFinset b ∩ G.neighborFinset v).card; omega
    have hS3_eq2 : S₃.card = 2 := hvL2
    omega
  have hw_sdiff_sub : G.neighborFinset w \ L ⊆ (B₅ \ G.neighborFinset b).erase w := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hwz, hzL⟩
    have hwz_adj : G.Adj w z := (G.mem_neighborFinset w z).mp hwz
    have hzw_ne : z ≠ w := fun h ↦ G.notMem_neighborFinset_self w (h ▸ hwz)
    have hzb_ne : z ≠ b := fun h ↦ hw_not_Nb ((G.mem_neighborFinset b w).mpr (h ▸ hwz_adj.symm))
    have hz_not_B4 : z ∉ B₄ := fun h ↦ hzb_ne (Finset.mem_singleton.mp (hb_eq ▸ h))
    have hzB5 : z ∈ B₅ := by
      have hz_u : z ∈ L ∪ B₄ ∪ B₅ := hL45.symm ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz_u with h1 | h2
      · rcases Finset.mem_union.mp h1 with hL | h4
        · exact (hzL hL).elim
        · exact (hz_not_B4 h4).elim
      · exact h2
    have hz_not_Nb : z ∉ G.neighborFinset b := fun hzb ↦ hw_not_Nb_mem z hzb hwz_adj.symm
    exact Finset.mem_erase.mpr ⟨hzw_ne, Finset.mem_sdiff.mpr ⟨hzB5, hz_not_Nb⟩⟩
  have hle_diff := Finset.card_le_card hw_sdiff_sub
  rw [Finset.card_erase_of_mem hw_diff, Finset.card_sdiff_of_subset hNb_sub_B5] at hle_diff
  have hwL2 := hall_eq2 w hw5
  have hcard_w := Finset.card_inter_add_card_sdiff (G.neighborFinset w) L
  rw [G.card_neighborFinset_eq_degree, hdw, hwL2] at hcard_w
  omega

end InitialEliminations

end Papers.arxiv_2110_10515
