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

public import Papers.arxiv_2110_10515.Defs

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Turán Number of $S_{2,2}$ (`arXiv:2110.10515`, Section 2)

Formalizes Section 2 of Ghosh–Győri–Paulos–Xiao, *"Planar Tur\'an Number of Double Stars"*
(`arXiv:2110.10515`), establishing $\mathrm{ex}_{\mathcal{P}}(n, S_{2,2}) = 2n - 4$ for all
$n \ge 16$ together with all Section 2 lemmas and claims under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.10515».lemma_mm3`, `lemma_mm12`, `claim_mms2`, `claim_three_4_4_matchings`:
  Section 2 edge bounds and structural $4$-$4$-matching claims on `SimpleGraph`.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_i_upper`, `theorem_doublestarsmain_i_lower`,
  `theorem_doublestarsmain_i`: upper (`16 ≤ n`), lower (`2 ≤ n`), and exact
  `planarExtremalNumber n (doubleStar 2 2) = 2 * n - 4` for `16 ≤ n`.

## Source correspondence

Corresponds to `main.tex`
(`\section{Planar Tur\'an number of S_{2,2}}`, lines 169–255; Theorem `doublestarsmain`(i),
line 160).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section Helpers

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma card_coe_set_finset (A : Finset V) : Fintype.card ↥(A : Set V) = A.card := by simp

omit [Fintype V] in
private lemma sum_le_mul_card {A : Finset V} {f : V → ℕ} {c : ℕ}
    (hc : ∀ v ∈ A, f v ≤ c) : ∑ v ∈ A, f v ≤ c * A.card := by
  simpa [mul_comm] using Finset.sum_le_sum hc

omit [Fintype V] in
private lemma sdiff_nonempty_of_inter_lt [DecidableEq V] {A B : Finset V}
    (h : (A ∩ B).card < A.card) : (A \ B).Nonempty := by
  rw [← Finset.card_pos]; have := Finset.card_sdiff_add_card_inter A B; omega

private lemma card_filter_le_three_add_four_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    (A.filter fun w ↦ G.degree w ≤ 3).card + (A.filter fun w ↦ 4 ≤ G.degree w).card = A.card := by
  classical
  have h := Finset.card_sdiff_add_card_inter A (A.filter fun w ↦ G.degree w ≤ 3)
  rw [show A \ A.filter (fun w ↦ G.degree w ≤ 3) = A.filter fun w ↦ 4 ≤ G.degree w from by
    ext w; by_cases hw : w ∈ A <;> simp [hw]; omega,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), add_comm] at h; exact h

private lemma card_filter_deg_eq_four_inter_le (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (A K : Finset V) :
    ((A.filter fun v ↦ G.degree v = 4) ∩ K).card ≤ (K.filter fun v ↦ 4 ≤ G.degree v).card :=
  Finset.card_le_card fun _ hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw).2,
    by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2; omega⟩

private lemma degree_induce_eq_card_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (A : Finset V) (a : ↥(A : Set V)) :
    (G.induce (A : Set V)).degree a = (G.neighborFinset a.1 ∩ A).card := by
  classical
  let H := G.induce (A : Set V)
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b _ ↦ b.1)
    (fun b hb ↦ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((H.mem_neighborFinset _ _).mp hb), b.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun b hb ↦ ⟨⟨b, (Finset.mem_inter.mp hb).2⟩,
      (H.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb).1), rfl⟩

private lemma sum_neighbor_inter_eq_two_mul_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (A : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ A).card = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  have hcoe : (∑ a ∈ A, (G.neighborFinset a ∩ A).card) =
      ∑ a : ↥(A : Set V), (G.neighborFinset a.1 ∩ A).card :=
    (Finset.sum_coe_sort A fun a ↦ (G.neighborFinset a ∩ A).card).symm
  rw [hcoe, Finset.sum_congr rfl fun a _ ↦ (degree_induce_eq_card_inter G A a).symm,
    (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges]

private lemma degree_le_two_of_adj_five_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (doubleStar 2 2).Free G) {x y : V} (hx : 5 ≤ G.degree x) (hxy : G.Adj x y) :
    G.degree y ≤ 2 := by
  classical
  by_contra hlt
  have hunion := card_union_neighborFinset_le_of_doubleStar_free hfree hxy (by omega) (by omega)
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right (G.neighborFinset x) ((G.mem_neighborFinset _ _).mpr hxy.symm),
      Finset.subset_union_left⟩)
  rw [Finset.card_insert_of_notMem fun h ↦ G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp h),
    G.card_neighborFinset_eq_degree] at hle; omega

/-- Closed `5`-vertex component `{u, v} ∪ (N(u) ∩ N(v))` generated by a `4`-`4` edge `u ~ v`. -/
private def fourFourComp (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (u v : V) :
    Finset V :=
  {u, v} ∪ (G.neighborFinset u ∩ G.neighborFinset v)

private lemma fourFourComp_card_and_closed {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hfree : (doubleStar 2 2).Free G) {u v : V} (huv : G.Adj u v) (hdu : G.degree u = 4)
    (hdv : G.degree v = 4) :
    u ∈ fourFourComp G u v ∧ v ∈ fourFourComp G u v ∧
      (G.neighborFinset u ∩ G.neighborFinset v).card = 3 ∧
      (fourFourComp G u v).card = 5 ∧
      (∀ a ∈ fourFourComp G u v, ∀ b : V, G.Adj a b → b ∈ fourFourComp G u v) := by
  let T : Finset V := G.neighborFinset u ∩ G.neighborFinset v
  let K : Finset V := fourFourComp G u v
  have hT_ge := card_commonNeighbors_ge_of_doubleStar_free hfree huv (by omega) (by omega)
  change G.degree u + G.degree v ≤ 2 + 2 + 1 + T.card at hT_ge
  have hT_le := Finset.card_le_card (fun _ hw ↦ Finset.mem_erase.mpr
    ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).2)).symm,
      (Finset.mem_inter.mp hw).1⟩ : T ⊆ (G.neighborFinset u).erase v)
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv),
    G.card_neighborFinset_eq_degree, hdu] at hT_le
  have hT_card : T.card = 3 := by omega
  have hdisj : Disjoint ({u, v} : Finset V) T := Finset.disjoint_left.mpr fun w hw hT ↦ by
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hT).1)
    · rw [Finset.mem_singleton.mp h] at hT
      exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hT).2)
  have hK_card : K.card = 5 := by
    dsimp [K, fourFourComp]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv.ne, hT_card]
  have hN_sub : ∀ {a b : V}, G.Adj a b → G.degree a = 4 → T ⊆ G.neighborFinset a →
      b ∈ ({u, v} : Finset V) → G.neighborFinset a ⊆ K := fun {a b} hab hda hTa hb ↦ by
    have hbT : b ∉ T := fun h ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbv
      · exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1)
      · rw [Finset.mem_singleton.mp hbv] at h
        exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).2)
    have heq := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hab, hTa⟩) (by rw [Finset.card_insert_of_notMem hbT,
        G.card_neighborFinset_eq_degree, hda, hT_card])
    rw [← heq]; exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ hb, Finset.subset_union_right⟩
  have hclosed : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K := fun a ha b hab ↦ by
    rcases Finset.mem_union.mp ha with ha2 | haT
    · exact (Finset.mem_insert.mp ha2).elim
        (fun h ↦ hN_sub huv hdu Finset.inter_subset_left (by simp)
          ((G.mem_neighborFinset _ _).mpr (h ▸ hab)))
        fun h ↦ hN_sub huv.symm hdv Finset.inter_subset_right (by simp)
          ((G.mem_neighborFinset _ _).mpr (Finset.mem_singleton.mp h ▸ hab))
    · have hau := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp haT).1
      have hav := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp haT).2
      have hK_sub : K ⊆ G.neighborFinset u ∪ G.neighborFinset a := fun z hz ↦
        (Finset.mem_union.mp hz).elim (fun hz2 ↦ (Finset.mem_insert.mp hz2).elim
          (fun h ↦ Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr (h ▸ hau.symm)))
          fun h ↦ Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr
            (Finset.mem_singleton.mp h ▸ huv)))
          fun hzT ↦ Finset.mem_union_left _ (Finset.mem_inter.mp hzT).1
      have hinner : 2 ≤ innerEdgeCount G K a := by
        rw [innerEdgeCount_def, ← Finset.card_pair huv.ne]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hau.symm,
            Finset.mem_union_left _ (by simp)⟩, Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hav.symm,
              Finset.mem_union_left _ (by simp)⟩)⟩)
      have hout0 := outerEdgeCount_eq_zero_of_inner_ge hfree hau (by omega)
        Finset.Subset.rfl hK_sub hinner (by omega)
      rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hout0
      exact hout0 ((G.mem_neighborFinset _ _).mpr hab)
  exact ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp),
    hT_card, hK_card, hclosed⟩

private lemma card_edgeFinset_eq_of_closed {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (A : Finset V) (hclosed : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ∈ A) :
    G.edgeFinset.card = (G.induce (A : Set V)).edgeFinset.card +
        (G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card := by
  have hpart := card_edgeFinset_eq_induce_add_compl G A
  have hcut : cutEdgeCount G A Aᶜ = 0 := by
    rw [cutEdgeCount_def]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb; exact (Finset.mem_compl.mp (Finset.mem_inter.mp hb).2)
      (hclosed a ha b ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb).1))
  omega

private lemma fourFourComp_bounds {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 2).Free G) {u v : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4) :
    (G.induce ((fourFourComp G u v : Finset V) : Set V)).edgeFinset.card ≤ 9 ∧
      ∑ w ∈ fourFourComp G u v, G.degree w ≤ 18 ∧
      2 ≤ ((fourFourComp G u v).filter fun w ↦ G.degree w ≤ 3).card ∧
      ((fourFourComp G u v).filter fun w ↦ 4 ≤ G.degree w).card ≤ 3 := by
  let T : Finset V := G.neighborFinset u ∩ G.neighborFinset v
  let K : Finset V := fourFourComp G u v
  obtain ⟨_, _, hT_card, hK5, hclosed⟩ := fourFourComp_card_and_closed hfree huv hdu hdv
  change T.card = 3 at hT_card; change K.card = 5 at hK5
  have hK_edges : (G.induce (K : Set V)).edgeFinset.card ≤ 9 := by
    have hle := card_edgeFinset_le_three_mul_sub_six (G := G.induce (K : Set V))
      (hpl.induce _) (by rw [card_coe_set_finset, hK5]; omega)
    rw [card_coe_set_finset, hK5] at hle; omega
  have hsum_deg : ∑ w ∈ K, G.degree w ≤ 18 := by
    have h1 : ∑ w ∈ K, G.degree w = ∑ w ∈ K, (G.neighborFinset w ∩ K).card :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [← G.card_neighborFinset_eq_degree,
          Finset.inter_eq_left.mpr fun z hz ↦ hclosed w hw z ((G.mem_neighborFinset _ _).mp hz)]
    rw [h1, sum_neighbor_inter_eq_two_mul_edges]; omega
  have hacyc : (G.induce (T : Set V)).IsAcyclic :=
    isAcyclic_induce_commonNeighbors hpl huv (T : Set V) fun _ hw ↦
      ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).2⟩
  have hT_deg4_le_one : (T.filter fun w ↦ 4 ≤ G.degree w).card ≤ 1 := by
    by_contra hlt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (T.filter fun w ↦ 4 ≤ G.degree w).card)
    rcases Finset.mem_filter.mp hw₁ with ⟨hw₁T, hdw₁⟩
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂T, hdw₂⟩
    obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hw₂T⟩),
        Finset.card_erase_of_mem hw₁T, hT_card]; omega : 0 < ((T.erase w₁).erase w₂).card)
    rcases Finset.mem_erase.mp hw₃ with ⟨hw₃₂, hw₃'⟩
    rcases Finset.mem_erase.mp hw₃' with ⟨hw₃₁, hw₃T⟩
    have hfull : ∀ w ∈ T, 4 ≤ G.degree w → ∀ z ∈ T.erase w, G.Adj w z := fun w hw hdw z hz ↦ by
      have hsub : G.neighborFinset w ⊆ {u, v} ∪ T.erase w := fun q hq ↦
        (Finset.mem_union.mp (hclosed w (Finset.mem_union_right _ hw) q
          ((G.mem_neighborFinset _ _).mp hq))).elim (fun h ↦ Finset.mem_union_left _ h) fun hqT ↦
            Finset.mem_union_right _ (Finset.mem_erase.mpr
              ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hq)).symm, hqT⟩)
      have hcard_rhs : ({u, v} ∪ T.erase w).card ≤ 4 := (Finset.card_union_le _ _).trans
        (by rw [Finset.card_pair huv.ne, Finset.card_erase_of_mem hw, hT_card])
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree]; omega)
      exact (G.mem_neighborFinset _ _).mp (heq ▸ Finset.mem_union_right _ hz)
    let p : (G.induce (T : Set V)).Walk ⟨w₁, hw₁T⟩ ⟨w₁, hw₁T⟩ :=
      Walk.cons (v := ⟨w₂, hw₂T⟩) (induce_adj.mpr (hfull w₁ hw₁T hdw₁ w₂
        (Finset.mem_erase.mpr ⟨hne.symm, hw₂T⟩))) (Walk.cons (v := ⟨w₃, hw₃T⟩) (induce_adj.mpr
          (hfull w₂ hw₂T hdw₂ w₃ (Finset.mem_erase.mpr ⟨hw₃₂, hw₃T⟩))) (Walk.cons (v := ⟨w₁, hw₁T⟩)
            (induce_adj.mpr (hfull w₁ hw₁T hdw₁ w₃ (Finset.mem_erase.mpr ⟨hw₃₁, hw₃T⟩)).symm) .nil))
    exact hacyc p (by rw [Walk.cons_isCycle_iff]; constructor <;>
      simp [Walk.isPath_def, Subtype.ext_iff, hne, hne.symm, hw₃₁, hw₃₁.symm, hw₃₂.symm])
  have hT_split := card_filter_le_three_add_four_le G T
  have hK_split := card_filter_le_three_add_four_le G K
  have hK_deg3_ge_two : 2 ≤ (K.filter fun w ↦ G.degree w ≤ 3).card :=
    (by omega : 2 ≤ (T.filter fun w ↦ G.degree w ≤ 3).card).trans (Finset.card_le_card fun _ hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hw).1,
        (Finset.mem_filter.mp hw).2⟩)
  exact ⟨hK_edges, hsum_deg, hK_deg3_ge_two, show (K.filter _).card ≤ 3 by omega⟩

private lemma fourFourComp_compl_split {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 2).Free G) {u v : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4) :
    G.edgeFinset.card ≤ 9 + (G.induce (((fourFourComp G u v)ᶜ : Finset V) : Set V)).edgeFinset.card
      ∧ Fintype.card ↥(((fourFourComp G u v)ᶜ : Finset V) : Set V) = Fintype.card V - 5 := by
  have hspec := fourFourComp_card_and_closed hfree huv hdu hdv
  have hK_edges := (fourFourComp_bounds hpl hfree huv hdu hdv).1
  have hedge := card_edgeFinset_eq_of_closed (fourFourComp G u v) hspec.2.2.2.2
  rw [card_coe_set_finset, Finset.card_compl, hspec.2.2.2.1]; exact ⟨by omega, rfl⟩

private lemma disjoint_fourFourComp_of_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hfree : (doubleStar 2 2).Free G) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (hu₁ : G.degree u₁ = 4) (hv₁ : G.degree v₁ = 4)
    (h₂ : G.Adj u₂ v₂) (hu₂_not : u₂ ∉ fourFourComp G u₁ v₁) :
    Disjoint (fourFourComp G u₁ v₁) (fourFourComp G u₂ v₂) := by
  have hclosed := (fourFourComp_card_and_closed hfree h₁ hu₁ hv₁).2.2.2.2
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rcases Finset.mem_union.mp hw₂ with hw2 | hwT2
  · rcases Finset.mem_insert.mp hw2 with rfl | hmem
    · exact hu₂_not hw₁
    · rw [Finset.mem_singleton.mp hmem] at hw₁; exact hu₂_not (hclosed v₂ hw₁ u₂ h₂.symm)
  · exact hu₂_not (hclosed w hw₁ u₂
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hwT2).1).symm)

private lemma disjoint_fourFourComp_of_nodup {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 2).Free G)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (hu₁ : G.degree u₁ = 4) (hv₁ : G.degree v₁ = 4)
    (h₂ : G.Adj u₂ v₂) (hu₂ : G.degree u₂ = 4) (hv₂ : G.degree v₂ = 4)
    (hnodup : [u₁, v₁, u₂, v₂].Nodup) :
    Disjoint (fourFourComp G u₁ v₁) (fourFourComp G u₂ v₂) := by
  by_cases hu₂_not : u₂ ∉ fourFourComp G u₁ v₁
  · exact disjoint_fourFourComp_of_notMem hfree h₁ hu₁ hv₁ h₂ hu₂_not
  · push Not at hu₂_not
    have hspec₁ := fourFourComp_card_and_closed hfree h₁ hu₁ hv₁
    have hv₂K₁ : v₂ ∈ fourFourComp G u₁ v₁ := hspec₁.2.2.2.2 u₂ hu₂_not v₂ h₂
    have hle3 := (fourFourComp_bounds hpl hfree h₁ hu₁ hv₁).2.2.2
    have hsub : ({u₁, v₁, u₂, v₂} : Finset V) ⊆
        (fourFourComp G u₁ v₁).filter fun w ↦ 4 ≤ G.degree w := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
      exact ⟨⟨hspec₁.1, by omega⟩, ⟨hspec₁.2.1, by omega⟩,
        ⟨hu₂_not, by omega⟩, ⟨hv₂K₁, by omega⟩⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have h4 : ({u₁, v₁, u₂, v₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hnodup.1]),
        Finset.card_insert_of_notMem (by simp [hnodup.2.1]), Finset.card_pair hnodup.2.2.1]
    have hle := Finset.card_le_card hsub; omega

private lemma three_fourFourComp_sum_le {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 2).Free G) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (hnodup : [u₁, v₁, u₂, v₂, u₃, v₃].Nodup)
    (h₁ : G.Adj u₁ v₁ ∧ G.degree u₁ = 4 ∧ G.degree v₁ = 4)
    (h₂ : G.Adj u₂ v₂ ∧ G.degree u₂ = 4 ∧ G.degree v₂ = 4)
    (h₃ : G.Adj u₃ v₃ ∧ G.degree u₃ = 4 ∧ G.degree v₃ = 4) :
    let U := fourFourComp G u₁ v₁ ∪ fourFourComp G u₂ v₂ ∪ fourFourComp G u₃ v₃
    U.card = 15 ∧ ∑ w ∈ U, G.degree w ≤ 54 ∧ (∀ a ∈ U, ∀ b : V, G.Adj a b → b ∈ U) ∧
      (∀ u v : V, u ∉ U → G.Adj u v → G.degree u = 4 → G.degree v = 4 →
        Disjoint U (fourFourComp G u v)) := by
  have hS₁ := fourFourComp_card_and_closed hfree h₁.1 h₁.2.1 h₁.2.2
  have hS₂ := fourFourComp_card_and_closed hfree h₂.1 h₂.2.1 h₂.2.2
  have hS₃ := fourFourComp_card_and_closed hfree h₃.1 h₃.2.1 h₃.2.2
  have hB₁ := (fourFourComp_bounds hpl hfree h₁.1 h₁.2.1 h₁.2.2).2.1
  have hB₂ := (fourFourComp_bounds hpl hfree h₂.1 h₂.2.1 h₂.2.2).2.1
  have hB₃ := (fourFourComp_bounds hpl hfree h₃.1 h₃.2.1 h₃.2.2).2.1
  have ⟨hnd12, hnd13, hnd23⟩ : [u₁, v₁, u₂, v₂].Nodup ∧ [u₁, v₁, u₃, v₃].Nodup ∧
      [u₂, v₂, u₃, v₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup ⊢
    tauto
  have hd12 := disjoint_fourFourComp_of_nodup hpl hfree h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2 hnd12
  have hd13 := disjoint_fourFourComp_of_nodup hpl hfree h₁.1 h₁.2.1 h₁.2.2 h₃.1 h₃.2.1 h₃.2.2 hnd13
  have hd23 := disjoint_fourFourComp_of_nodup hpl hfree h₂.1 h₂.2.1 h₂.2.2 h₃.1 h₃.2.1 h₃.2.2 hnd23
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hS₁.2.2.2.1, hS₂.2.2.2.1, hS₃.2.2.2.1]
  · rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12]; exact add_le_add (add_le_add hB₁ hB₂) hB₃
  · intro a ha b hab; rcases Finset.mem_union.mp ha with ha12 | ha3
    · rcases Finset.mem_union.mp ha12 with ha1 | ha2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hS₁.2.2.2.2 a ha1 b hab))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hS₂.2.2.2.2 a ha2 b hab))
    · exact Finset.mem_union_right _ (hS₃.2.2.2.2 a ha3 b hab)
  · intro u v hu huv _ _
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_fourFourComp_of_notMem hfree h₁.1 h₁.2.1 h₁.2.2 huv
        (fun h ↦ hu (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
       disjoint_fourFourComp_of_notMem hfree h₂.1 h₂.2.1 h₂.2.2 huv
        (fun h ↦ hu (Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩,
      disjoint_fourFourComp_of_notMem hfree h₃.1 h₃.2.1 h₃.2.2 huv
        (fun h ↦ hu (Finset.mem_union_right _ h))⟩

private lemma sum_degree_le_of_filter_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4) {k : ℕ}
    (hk : k ≤ (Finset.univ.filter fun v : V ↦ G.degree v ≤ 3).card) :
    2 * G.edgeFinset.card + k ≤ 4 * Fintype.card V := by
  classical
  let L : Finset V := Finset.univ.filter fun v ↦ G.degree v ≤ 3
  have hL := sum_le_mul_card (A := L) (f := fun v ↦ G.degree v) (c := 3)
    fun _ hv ↦ (Finset.mem_filter.mp hv).2
  have hLc := sum_le_mul_card (A := Lᶜ) (f := fun v ↦ G.degree v) (c := 4) fun v _ ↦ hΔ v
  have hsum := Finset.sum_add_sum_compl L (fun v ↦ G.degree v)
  have hsplit := Finset.card_add_card_compl L
  rw [G.sum_degrees_eq_twice_card_edges] at hsum; change k ≤ L.card at hk; omega

private lemma exists_fourFourEdge_of_deg_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4)
    (h1 : (Finset.univ.filter fun v : V ↦ G.degree v ≤ 3).card < Fintype.card V)
    (h2 : (Finset.univ.filter fun v : V ↦ G.degree v ≤ 3).card < 4) :
    ∃ u v : V, G.Adj u v ∧ G.degree u = 4 ∧ G.degree v = 4 := by
  classical
  let L : Finset V := Finset.univ.filter fun v ↦ G.degree v ≤ 3
  have hL1 : L.card < Fintype.card V := h1; have hL2 : L.card < 4 := h2
  obtain ⟨u, huLc⟩ := Finset.card_pos.mp (by rw [Finset.card_compl]; omega : 0 < (Lᶜ).card)
  have hdu : G.degree u = 4 := Nat.le_antisymm (hΔ u) (Nat.lt_of_not_ge fun h ↦
    (Finset.mem_compl.mp huLc) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
  have hinter : (G.neighborFinset u ∩ L).card < (G.neighborFinset u).card := by
    have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset u ∩ L ⊆ L)
    rw [G.card_neighborFinset_eq_degree, hdu]; omega
  obtain ⟨v, hv⟩ := sdiff_nonempty_of_inter_lt hinter
  have hdv : G.degree v = 4 := Nat.le_antisymm (hΔ v) (Nat.lt_of_not_ge fun h ↦
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
  exact ⟨u, v, (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hv).1, hdu, hdv⟩

end Helpers

section Section2Results

private lemma mm3_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar → (doubleStar 2 2).Free G →
      1 ≤ n → n ≠ 5 → G.edgeFinset.card + 2 ≤ 2 * n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hpl hfree hn1 hn5; classical
    by_cases hn2 : n ≤ 2
    · have := card_edgeFinset_le_of_card_le_two G (by omega); omega
    · by_cases hn4 : n ≤ 4
      · have := card_edgeFinset_le_three_mul_sub_six hpl (by omega); omega
      · by_cases h6 : n = 6
        · subst h6
          by_cases hdeg5 : ∃ x : V, 5 ≤ G.degree x
          · obtain ⟨x, hx5⟩ := hdeg5
            have hx_le : G.degree x ≤ 5 := by have := G.degree_lt_card_verts x; omega
            have hNx : G.neighborFinset x = Finset.univ.erase x := Finset.eq_of_subset_of_card_le
              (fun _ hy ↦ Finset.mem_erase.mpr
                ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hy)).symm, Finset.mem_univ _⟩)
              (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard,
                G.card_neighborFinset_eq_degree]; omega)
            have hN_sum := sum_le_mul_card (A := Finset.univ.erase x) (f := fun v ↦ G.degree v)
              (c := 2) fun _ hy ↦ degree_le_two_of_adj_five_le hfree hx5
                ((G.mem_neighborFinset _ _).mp (hNx.symm ▸ hy))
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard] at hN_sum
            have hsum := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ x)
            rw [G.sum_degrees_eq_twice_card_edges] at hsum; omega
          · push Not at hdeg5
            have hΔ : ∀ v : V, G.degree v ≤ 4 := fun v ↦ by have := hdeg5 v; omega
            by_cases hL3 : 3 ≤ (Finset.univ.filter fun v : V ↦ G.degree v ≤ 3).card
            · have := sum_degree_le_of_filter_le_three hΔ hL3; omega
            · obtain ⟨u, v, huv, hdu, hdv⟩ :=
                exists_fourFourEdge_of_deg_le_four hΔ (by omega) (by omega)
              obtain ⟨hsplit, hKc⟩ := fourFourComp_compl_split hpl hfree huv hdu hdv
              have := card_edgeFinset_le_of_card_le_two
                (G.induce (((fourFourComp G u v)ᶜ : Finset V) : Set V)) (by omega); omega
        · have hn7 : 7 ≤ n := by omega
          by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
          · obtain ⟨v, hdv⟩ := hdeg2
            have hsub_card : Fintype.card ↥(({v}ᶜ : Finset V) : Set V) = n - 1 := by
              rw [card_coe_set_finset, Finset.card_compl, Finset.card_singleton, hcard]
            have := ih (n - 1) (by omega) (G.induce (({v}ᶜ : Finset V) : Set V))
              hsub_card (hpl.induce _) (free_induce hfree _) (by omega) (by omega)
            have := card_edgeFinset_erase_vertex G v; omega
          · push Not at hdeg2
            have hΔ : ∀ v : V, G.degree v ≤ 4 := fun v ↦ by
              by_contra hlt
              obtain ⟨y, hy⟩ := Finset.card_pos.mp
                (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v).card)
              have := degree_le_two_of_adj_five_le hfree (by omega : 5 ≤ G.degree v)
                ((G.mem_neighborFinset _ _).mp hy)
              have := hdeg2 y; omega
            by_cases hL4 : 4 ≤ (Finset.univ.filter fun v : V ↦ G.degree v ≤ 3).card
            · have := sum_degree_le_of_filter_le_three hΔ hL4; omega
            · obtain ⟨u, v, huv, hdu, hdv⟩ :=
                exists_fourFourEdge_of_deg_le_four hΔ (by omega) (by omega)
              obtain ⟨hsplit, hKc⟩ := fourFourComp_compl_split hpl hfree huv hdu hdv
              by_cases hn7' : n = 7
              · have := card_edgeFinset_le_of_card_le_two
                  (G.induce (((fourFourComp G u v)ᶜ : Finset V) : Set V)) (by omega); omega
              · by_cases hn10 : n ≤ 10
                · have := card_edgeFinset_le_three_mul_sub_six
                    (G := G.induce (((fourFourComp G u v)ᶜ : Finset V) : Set V))
                    (hpl.induce _) (by omega); omega
                · have := ih (n - 5) (by omega)
                    (G.induce (((fourFourComp G u v)ᶜ : Finset V) : Set V))
                    (by omega) (hpl.induce _) (free_induce hfree _) (by omega) (by omega); omega

/-- **Lemma `mm3`** (`main.tex:171–208`): every `S_{2,2}`-free topologically planar graph on
`n ≥ 1` (`n ≠ 5`) vertices has at most `2n - 2` edges (`e(G) + 2 ≤ 2n`). -/
theorem lemma_mm3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 2).Free G)
    (hn1 : 1 ≤ Fintype.card V) (hn5 : Fintype.card V ≠ 5) :
    G.edgeFinset.card + 2 ≤ 2 * Fintype.card V :=
  mm3_aux (Fintype.card V) G rfl hpl hfree hn1 hn5

/-- **Lemma `mm12`** (`main.tex:210–221`): every `S_{2,2}`-free topologically planar graph on
`n ≥ 8` vertices having a vertex of degree at least `5` has at most `2n - 4` edges. -/
theorem lemma_mm12 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn8 : 8 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 2).Free G) (hdeg : ∃ x : V, 5 ≤ G.degree x) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨x, hxk⟩ := hdeg
  let k := G.degree x; let N : Finset V := G.neighborFinset x
  let H : Finset V := insert x N; let S : Finset V := Hᶜ
  have hxN : x ∉ N := fun h ↦ G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp h)
  have hN_card : N.card = k := G.card_neighborFinset_eq_degree x
  have hH_card : H.card = k + 1 := by dsimp [H]; rw [Finset.card_insert_of_notMem hxN, hN_card]
  have hS_card : S.card = Fintype.card V - (k + 1) := by dsimp [S]; rw [Finset.card_compl, hH_card]
  have hk_lt : k < Fintype.card V := G.degree_lt_card_verts x
  have hy_deg : ∀ y ∈ N, G.degree y ≤ 2 := fun y hy ↦
    degree_le_two_of_adj_five_le hfree hxk ((G.mem_neighborFinset _ _).mp hy)
  have hx_out : outerEdgeCount G H x = 0 := by rw [outerEdgeCount_def,
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _), Finset.card_empty]
  have hy_bound : ∀ y ∈ N, (G.neighborFinset y ∩ N).card + outerEdgeCount G H y ≤ 1 := fun y hy ↦ by
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm,
        Finset.mem_insert_self _ _⟩, fun _ hw ↦ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hw).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩ :
      insert x (G.neighborFinset y ∩ N) ⊆ G.neighborFinset y ∩ H)
    rw [Finset.card_insert_of_notMem fun h ↦ hxN (Finset.mem_inter.mp h).2,
      ← innerEdgeCount_def G H y] at hle
    have := outerEdgeCount_add_innerEdgeCount G H y; have := hy_deg y hy; omega
  have hN_out_sum : 2 * (G.induce (N : Set V)).edgeFinset.card +
      ∑ y ∈ N, outerEdgeCount G H y ≤ k := by
    rw [← sum_neighbor_inter_eq_two_mul_edges G N, ← Finset.sum_add_distrib]
    simpa [hN_card] using sum_le_mul_card (A := N)
      (f := fun y ↦ (G.neighborFinset y ∩ N).card + outerEdgeCount G H y) (c := 1) hy_bound
  have hH_edges : (G.induce (H : Set V)).edgeFinset.card =
      k + (G.induce (N : Set V)).edgeFinset.card := by
    have hu := card_edgeFinset_induce_union G (Finset.disjoint_singleton_left.mpr hxN)
    have h0 := card_edgeFinset_le_of_card_le_two (G.induce (({x} : Finset V) : Set V)) (by simp)
    rw [card_coe_set_finset, Finset.card_singleton] at h0
    have hcut : cutEdgeCount G {x} N = k := by
      rw [cutEdgeCount_def, Finset.sum_singleton, Finset.inter_self]
      exact G.card_neighborFinset_eq_degree x
    rw [show ({x} ∪ N : Finset V) = H from by ext z; simp [H]] at hu; omega
  have hedge_G : G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card + k +
      (G.induce (N : Set V)).edgeFinset.card + ∑ y ∈ N, outerEdgeCount G H y := by
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    have hH_out : ∑ v ∈ H, outerEdgeCount G H v = ∑ y ∈ N, outerEdgeCount G H y := by
      dsimp [H]; rw [Finset.sum_insert hxN, hx_out, zero_add]
    change _ = (G.induce (S : Set V)).edgeFinset.card + _ + _ at hpart; omega
  by_cases hS0 : S.card = 0
  · have hS_edges := card_edgeFinset_le_of_card_le_two (G.induce (S : Set V)) (by simp [hS0])
    have hout0 : ∑ y ∈ N, outerEdgeCount G H y = 0 := Finset.sum_eq_zero fun y _ ↦
      Nat.eq_zero_of_le_zero ((outerEdgeCount_le_card_compl G H y).trans hS0.le)
    rw [card_coe_set_finset, hS0] at hS_edges; rw [hout0] at hN_out_sum; omega
  · by_cases hS5 : S.card = 5
    · by_cases hSe8 : (G.induce (S : Set V)).edgeFinset.card ≤ 8
      · omega
      · have hSe_le9 := card_edgeFinset_le_three_mul_sub_six (G := G.induce (S : Set V))
          (hpl.induce _) (by rw [card_coe_set_finset]; omega)
        rw [card_coe_set_finset, hS5] at hSe_le9
        have hSe9 : (G.induce (S : Set V)).edgeFinset.card = 9 := by omega
        have hout0 : ∑ y ∈ N, outerEdgeCount G H y = 0 := Finset.sum_eq_zero fun y hy ↦ by
          by_contra hpos
          obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          rcases Finset.mem_sdiff.mp hs_mem with ⟨hys, hsH⟩
          have hsS : s ∈ S := Finset.mem_compl.mpr hsH
          have hdeg_sS : 3 ≤ (G.neighborFinset s ∩ S).card := by
            let s' : ↥(S : Set V) := ⟨s, hsS⟩
            have herase := card_edgeFinset_erase_vertex (G.induce (S : Set V)) s'
            have hrem_c : Fintype.card ↥(({s'}ᶜ : Finset ↥(S : Set V)) : Set ↥(S : Set V)) = 4 := by
              rw [card_coe_set_finset, Finset.card_compl, Finset.card_singleton,
                card_coe_set_finset, hS5]
            have hrem := card_edgeFinset_le_three_mul_sub_six
              (G := (G.induce (S : Set V)).induce (({s'}ᶜ : Finset ↥(S : Set V)) : Set _))
              ((hpl.induce _).induce _) (by omega)
            rw [hrem_c] at hrem
            have hdeg := degree_induce_eq_card_inter G S s'
            change (G.induce (S : Set V)).degree s' = (G.neighborFinset s ∩ S).card at hdeg; omega
          have hS_sum := sum_neighbor_inter_eq_two_mul_edges G S
          have hS_max : ∀ t ∈ S, (G.neighborFinset t ∩ S).card ≤ 4 := fun t ht ↦ by
            have hle := Finset.card_le_card (fun _ hw ↦ Finset.mem_erase.mpr
              ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)).symm,
                (Finset.mem_inter.mp hw).2⟩ : G.neighborFinset t ∩ S ⊆ S.erase t)
            rwa [Finset.card_erase_of_mem ht, hS5] at hle
          let L3 : Finset V := S.filter fun t ↦ (G.neighborFinset t ∩ S).card ≤ 3
          have hL3_sub : L3 ⊆ S := Finset.filter_subset _ _
          have hL3_le2 : L3.card ≤ 2 := by
            by_contra hlt
            have hsplit := Finset.sum_sdiff hL3_sub (f := fun t ↦ (G.neighborFinset t ∩ S).card)
            have h1 := sum_le_mul_card (A := L3) (f := fun t ↦ (G.neighborFinset t ∩ S).card)
              (c := 3) fun _ ht ↦ (Finset.mem_filter.mp ht).2
            have h2 := sum_le_mul_card (A := S \ L3) (f := fun t ↦ (G.neighborFinset t ∩ S).card)
              (c := 4) fun t ht ↦ hS_max t (Finset.sdiff_subset ht)
            have hcard_eq := Finset.card_sdiff_add_card_eq_card hL3_sub; omega
          obtain ⟨s', hs'⟩ := sdiff_nonempty_of_inter_lt ((Finset.card_le_card
            (Finset.inter_subset_right : (G.neighborFinset s ∩ S) ∩ L3 ⊆ L3)).trans_lt (by omega))
          rcases Finset.mem_sdiff.mp hs' with ⟨hs'NS, hs'L3⟩
          rcases Finset.mem_inter.mp hs'NS with ⟨hss', hs'S⟩
          have hs'_deg4 : (G.neighborFinset s' ∩ S).card = 4 := by
            have : ¬ (G.neighborFinset s' ∩ S).card ≤ 3 :=
              fun h ↦ hs'L3 (Finset.mem_filter.mpr ⟨hs'S, h⟩)
            have := hS_max s' hs'S; omega
          have hs'_full : G.neighborFinset s' ∩ S = S.erase s' :=
            Finset.eq_of_subset_of_card_le (fun _ hw ↦ Finset.mem_erase.mpr
              ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)).symm,
                (Finset.mem_inter.mp hw).2⟩) (by rw [Finset.card_erase_of_mem hs'S, hS5, hs'_deg4])
          have hy_not_S : y ∉ S := fun hyS ↦
            (Finset.mem_compl.mp hyS) (Finset.mem_insert_of_mem hy)
          have hds : 4 ≤ G.degree s := by
            have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hys).symm,
                (Finset.inter_subset_left : G.neighborFinset s ∩ S ⊆ G.neighborFinset s)⟩)
            rw [Finset.card_insert_of_notMem fun h ↦ hy_not_S (Finset.mem_inter.mp h).2,
              G.card_neighborFinset_eq_degree] at hle; omega
          have hds' : 4 ≤ G.degree s' := by
            have := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset s' ∩ S ⊆ _)
            rw [G.card_neighborFinset_eq_degree] at this; omega
          have hS_sub : insert y S ⊆ G.neighborFinset s ∪ G.neighborFinset s' := fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact Finset.mem_union_left _
                ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hys).symm)
            · by_cases hws' : w = s'
              · subst hws'; exact Finset.mem_union_left _ hss'
              · exact Finset.mem_union_right _
                  (Finset.mem_inter.mp (hs'_full ▸ Finset.mem_erase.mpr ⟨hws', hwS⟩)).1
          have hle := Finset.card_le_card hS_sub
          rw [Finset.card_insert_of_notMem hy_not_S, hS5] at hle
          have := card_union_neighborFinset_le_of_doubleStar_free hfree
            ((G.mem_neighborFinset _ _).mp hss') (by omega) (by omega); omega
        rw [hout0] at hN_out_sum; omega
    · have hS_mm3 := lemma_mm3 (G.induce (S : Set V)) (hpl.induce _) (free_induce hfree _)
        (by rw [card_coe_set_finset]; omega) (by rw [card_coe_set_finset]; exact hS5)
      rw [card_coe_set_finset] at hS_mm3; omega

/-- **Claim `mms2`** (`main.tex:226–231`): in an `S_{2,2}`-free topologically planar graph on
`n ≥ 16` vertices with `Δ(G) ≤ 4`, if some degree-`4` vertex has all neighbors of degree at most
`3`, then `e(G) + 4 ≤ 2n`. -/
theorem claim_mms2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn16 : 16 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 2).Free G) (hΔ : ∀ v, G.degree v ≤ 4)
    (hx : ∃ x, G.degree x = 4 ∧ ∀ y ∈ G.neighborFinset x, G.degree y ≤ 3) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨x, hdx, hy3⟩ := hx
  let N : Finset V := G.neighborFinset x; let H : Finset V := insert x N; let S : Finset V := Hᶜ
  have hxN : x ∉ N := fun h ↦ G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp h)
  have hN_card : N.card = 4 := by rw [← hdx]; exact G.card_neighborFinset_eq_degree x
  have hH_card : H.card = 5 := by dsimp [H]; rw [Finset.card_insert_of_notMem hxN, hN_card]
  have hS_card : 11 ≤ S.card := by dsimp [S]; rw [Finset.card_compl, hH_card]; omega
  let N₂ : Finset V := N.filter fun y ↦ G.degree y ≤ 2
  let S₃ : Finset V := S.filter fun s ↦ G.degree s ≤ 3
  let S₄ : Finset V := S.filter fun s ↦ G.degree s = 4
  have hS_split : S₃.card + S₄.card = S.card := by
    have h := card_filter_le_three_add_four_le G S
    rwa [show (S.filter fun s ↦ 4 ≤ G.degree s) = S₄ from Finset.filter_congr fun s _ ↦
      ⟨fun h4 ↦ by have := hΔ s; omega, fun h4 ↦ by omega⟩] at h
  by_cases hdef : 4 ≤ N₂.card + S₃.card
  · have hN2_sub : N₂ ⊆ N := Finset.filter_subset _ _
    have hS3_sub : S₃ ⊆ S := Finset.filter_subset _ _
    have hN2_sum := sum_le_mul_card (A := N₂) (f := fun v ↦ G.degree v) (c := 2) fun _ hv ↦
      (Finset.mem_filter.mp hv).2
    have hN3_sum := sum_le_mul_card (A := N \ N₂) (f := fun v ↦ G.degree v) (c := 3) fun v hv ↦
      hy3 v (Finset.sdiff_subset hv)
    have hN_split := Finset.sum_sdiff hN2_sub (f := fun v ↦ G.degree v)
    have hN_card_eq := Finset.card_sdiff_add_card_eq_card hN2_sub
    have hH_eq : ∑ v ∈ H, G.degree v = G.degree x + ∑ v ∈ N, G.degree v := Finset.sum_insert hxN
    have hS3_sum := sum_le_mul_card (A := S₃) (f := fun v ↦ G.degree v) (c := 3) fun _ hv ↦
      (Finset.mem_filter.mp hv).2
    have hS4_sum := sum_le_mul_card (A := S \ S₃) (f := fun v ↦ G.degree v) (c := 4) fun v _ ↦ hΔ v
    have hS_split2 := Finset.sum_sdiff hS3_sub (f := fun v ↦ G.degree v)
    have hS_card_eq := Finset.card_sdiff_add_card_eq_card hS3_sub
    have hsum := Finset.sum_add_sum_compl H (fun v ↦ G.degree v)
    have hcard_split := Finset.card_add_card_compl H
    change ∑ v ∈ H, G.degree v + ∑ v ∈ S, G.degree v = ∑ v : V, G.degree v at hsum
    change H.card + S.card = Fintype.card V at hcard_split
    rw [G.sum_degrees_eq_twice_card_edges] at hsum; omega
  · push Not at hdef
    have hS4_ge : 8 ≤ S₄.card := by omega
    have hno_adj : ∀ s ∈ S₄, ∀ y ∈ N, G.degree y = 3 → ¬ G.Adj s y := fun s hs y hyN hdy hsy ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsS, hds⟩
      have hcommon := card_commonNeighbors_ge_of_doubleStar_free hfree hsy (by omega) (by omega)
      have hxs : x ∉ G.neighborFinset s := fun h ↦ (Finset.mem_compl.mp hsS)
        (Finset.mem_insert_of_mem
          ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm))
      have hxs_ne : x ≠ s := fun h ↦ (Finset.mem_compl.mp hsS) (by simp [H, h])
      have hsub : insert x (insert s (G.neighborFinset s ∩ G.neighborFinset y)) ⊆
          G.neighborFinset y := Finset.insert_subset_iff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hyN).symm,
          Finset.insert_subset_iff.mpr
            ⟨(G.mem_neighborFinset _ _).mpr hsy.symm, Finset.inter_subset_right⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxs_ne, hxs]), Finset.card_insert_of_notMem
        fun h ↦ G.loopless.irrefl s ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1),
        G.card_neighborFinset_eq_degree, hdy] at hle; omega
    have hex_nbr : ∀ s ∈ S₄, ∃ t ∈ S₄, G.Adj s t := fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsS, hds⟩
      have hsub : G.neighborFinset s \ (N₂ ∪ S₃) ⊆ S₄ := fun w hw ↦ by
        rcases Finset.mem_sdiff.mp hw with ⟨hsw, hwBad⟩
        have hadj : G.Adj s w := (G.mem_neighborFinset _ _).mp hsw
        have hwx : w ≠ x := fun h ↦ (Finset.mem_compl.mp hsS)
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (h ▸ hadj.symm)))
        by_cases hwH : w ∈ H
        · have hwN : w ∈ N := (Finset.mem_insert.mp hwH).resolve_left hwx
          by_cases hw2 : G.degree w ≤ 2
          · exact (hwBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwN, hw2⟩))).elim
          · exact (hno_adj s hs w hwN (by have := hy3 w hwN; omega) hadj).elim
        · have hwS : w ∈ S := Finset.mem_compl.mpr hwH
          have hw_not3 : ¬ G.degree w ≤ 3 := fun h ↦
            hwBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, h⟩))
          exact Finset.mem_filter.mpr ⟨hwS, by have := hΔ w; omega⟩
      have hinter : (G.neighborFinset s ∩ (N₂ ∪ S₃)).card < (G.neighborFinset s).card := by
        have := Finset.card_le_card
          (Finset.inter_subset_right : G.neighborFinset s ∩ (N₂ ∪ S₃) ⊆ N₂ ∪ S₃)
        have := Finset.card_union_le N₂ S₃; rw [G.card_neighborFinset_eq_degree, hds]; omega
      obtain ⟨t, ht⟩ := sdiff_nonempty_of_inter_lt hinter
      exact ⟨t, hsub ht, (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp ht).1⟩
    have hK_in_S : ∀ {s t : V}, s ∈ S₄ → t ∈ S₄ → G.Adj s t → fourFourComp G s t ⊆ S := by
      intro s t hs ht hst w hw
      have hsS := (Finset.mem_filter.mp hs).1; have htS := (Finset.mem_filter.mp ht).1
      rcases Finset.mem_union.mp hw with hw2 | hwT
      · exact (Finset.mem_insert.mp hw2).elim (fun h ↦ h ▸ hsS)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ htS)
      · rcases Finset.mem_inter.mp hwT with ⟨hws, hwt⟩
        have hsw := (G.mem_neighborFinset _ _).mp hws
        have htw := (G.mem_neighborFinset _ _).mp hwt
        refine Finset.mem_compl.mpr fun hwH ↦ ?_
        rcases Finset.mem_insert.mp hwH with rfl | hwN
        · exact (Finset.mem_compl.mp hsS)
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hsw.symm))
        · have hsx : x ≠ s := fun h ↦ (Finset.mem_compl.mp hsS) (by simp [H, h])
          have htx : x ≠ t := fun h ↦ (Finset.mem_compl.mp htS) (by simp [H, h])
          have h3 : ({x, s, t} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hsx, htx]), Finset.card_pair hst.ne]
          have hdw3 : 3 ≤ G.degree w := by
            rw [← G.card_neighborFinset_eq_degree, ← h3]; refine Finset.card_le_card ?_
            simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, G.mem_neighborFinset]
            exact ⟨((G.mem_neighborFinset _ _).mp hwN).symm, hsw.symm, htw.symm⟩
          exact hno_adj s hs w hwN (by have := hy3 w hwN; omega) hsw
    obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < S₄.card)
    obtain ⟨t₁, ht₁, hst₁⟩ := hex_nbr s₁ hs₁; let K₁ := fourFourComp G s₁ t₁
    have hds₁ : G.degree s₁ = 4 := (Finset.mem_filter.mp hs₁).2
    have hdt₁ : G.degree t₁ = 4 := (Finset.mem_filter.mp ht₁).2
    have hB₁ := fourFourComp_bounds hpl hfree hst₁ hds₁ hdt₁
    change _ ∧ _ ∧ 2 ≤ (K₁.filter fun w ↦ G.degree w ≤ 3).card ∧
      (K₁.filter fun w ↦ 4 ≤ G.degree w).card ≤ 3 at hB₁
    obtain ⟨s₂, hs₂'⟩ := sdiff_nonempty_of_inter_lt
      ((card_filter_deg_eq_four_inter_le G S K₁).trans_lt (by omega :
        (K₁.filter fun w ↦ 4 ≤ G.degree w).card < S₄.card))
    rcases Finset.mem_sdiff.mp hs₂' with ⟨hs₂, hs₂K₁⟩
    obtain ⟨t₂, ht₂, hst₂⟩ := hex_nbr s₂ hs₂; let K₂ := fourFourComp G s₂ t₂
    have hB₂ := (fourFourComp_bounds hpl hfree hst₂
      (Finset.mem_filter.mp hs₂).2 (Finset.mem_filter.mp ht₂).2).2.2.1
    change 2 ≤ (K₂.filter fun w ↦ G.degree w ≤ 3).card at hB₂
    have hdisj := disjoint_fourFourComp_of_notMem hfree hst₁ hds₁ hdt₁ hst₂ hs₂K₁
    have hsub1 : K₁.filter (fun w ↦ G.degree w ≤ 3) ⊆ S₃ := fun _ hw ↦ Finset.mem_filter.mpr
      ⟨hK_in_S hs₁ ht₁ hst₁ (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    have hsub2 : K₂.filter (fun w ↦ G.degree w ≤ 3) ⊆ S₃ := fun _ hw ↦ Finset.mem_filter.mpr
      ⟨hK_in_S hs₂ ht₂ hst₂ (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ K₁)
      (Finset.filter_subset _ K₂) hdisj)] at hle; omega

private lemma exists_fourFour_partner {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn16 : 16 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 2).Free G) (hΔ : ∀ v, G.degree v ≤ 4)
    (hlt : 2 * Fintype.card V < G.edgeFinset.card + 4) {u : V} (hdu : G.degree u = 4) :
    ∃ v : V, G.Adj u v ∧ G.degree v = 4 := by
  classical
  by_contra hno; push Not at hno
  have := claim_mms2 G hn16 hpl hfree hΔ ⟨u, hdu, fun y hy ↦ by
    have := hno y ((G.mem_neighborFinset _ _).mp hy); have := hΔ y; omega⟩; omega

/-- **Claim 2** (`main.tex:233–238`): under `n ≥ 16`, `Δ(G) ≤ 4`, at least `9` degree-`4`
vertices, and `e(G) > 2n - 4`, `G` contains `3` pairwise vertex-disjoint `4`-`4` edges. -/
theorem claim_three_4_4_matchings {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn16 : 16 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 2).Free G) (hΔ : ∀ v, G.degree v ≤ 4)
    (hdeg4 : 9 ≤ (Finset.univ.filter fun v ↦ G.degree v = 4).card)
    (hlt : 2 * Fintype.card V < G.edgeFinset.card + 4) :
    ∃ u₁ v₁ u₂ v₂ u₃ v₃ : V,
      [u₁, v₁, u₂, v₂, u₃, v₃].Nodup ∧
      G.Adj u₁ v₁ ∧ G.degree u₁ = 4 ∧ G.degree v₁ = 4 ∧
      G.Adj u₂ v₂ ∧ G.degree u₂ = 4 ∧ G.degree v₂ = 4 ∧
      G.Adj u₃ v₃ ∧ G.degree u₃ = 4 ∧ G.degree v₃ = 4 := by
  classical
  let D4 : Finset V := Finset.univ.filter fun v ↦ G.degree v = 4
  have hD4_9 : 9 ≤ D4.card := hdeg4
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < D4.card)
  have hdu₁ : G.degree u₁ = 4 := (Finset.mem_filter.mp hu₁).2
  obtain ⟨v₁, huv₁, hdv₁⟩ := exists_fourFour_partner G hn16 hpl hfree hΔ hlt hdu₁
  let K₁ := fourFourComp G u₁ v₁
  have hB₁ := (fourFourComp_bounds hpl hfree huv₁ hdu₁ hdv₁).2.2.2
  change (K₁.filter fun w ↦ 4 ≤ G.degree w).card ≤ 3 at hB₁
  obtain ⟨u₂, hu₂'⟩ := sdiff_nonempty_of_inter_lt ((card_filter_deg_eq_four_inter_le G Finset.univ
    K₁).trans_lt (by omega : (K₁.filter fun w ↦ 4 ≤ G.degree w).card < D4.card))
  rcases Finset.mem_sdiff.mp hu₂' with ⟨hu₂, hu₂_not⟩
  have hdu₂ : G.degree u₂ = 4 := (Finset.mem_filter.mp hu₂).2
  obtain ⟨v₂, huv₂, hdv₂⟩ := exists_fourFour_partner G hn16 hpl hfree hΔ hlt hdu₂
  let K₂ := fourFourComp G u₂ v₂
  have hB₂ := (fourFourComp_bounds hpl hfree huv₂ hdu₂ hdv₂).2.2.2
  change (K₂.filter fun w ↦ 4 ≤ G.degree w).card ≤ 3 at hB₂
  have hdisj₁₂ := disjoint_fourFourComp_of_notMem hfree huv₁ hdu₁ hdv₁ huv₂ hu₂_not
  obtain ⟨u₃, hu₃'⟩ := sdiff_nonempty_of_inter_lt (by
    have h1 := card_filter_deg_eq_four_inter_le G Finset.univ K₁
    have h2 := card_filter_deg_eq_four_inter_le G Finset.univ K₂
    change (D4 ∩ K₁).card ≤ _ at h1; change (D4 ∩ K₂).card ≤ _ at h2
    have := (Finset.card_le_card (Finset.inter_union_distrib_left D4 K₁ K₂).le).trans
      (Finset.card_union_le _ _); omega : (D4 ∩ (K₁ ∪ K₂)).card < D4.card)
  rcases Finset.mem_sdiff.mp hu₃' with ⟨hu₃, hu₃_not⟩
  have hdu₃ : G.degree u₃ = 4 := (Finset.mem_filter.mp hu₃).2
  obtain ⟨v₃, huv₃, hdv₃⟩ := exists_fourFour_partner G hn16 hpl hfree hΔ hlt hdu₃
  have hdisj₁₃ := disjoint_fourFourComp_of_notMem hfree huv₁ hdu₁ hdv₁ huv₃
    (fun h ↦ hu₃_not (Finset.mem_union_left _ h))
  have hdisj₂₃ := disjoint_fourFourComp_of_notMem hfree huv₂ hdu₂ hdv₂ huv₃
    (fun h ↦ hu₃_not (Finset.mem_union_right _ h))
  refine ⟨u₁, v₁, u₂, v₂, u₃, v₃, ?_, huv₁, hdu₁, hdv₁, huv₂, hdu₂, hdv₂, huv₃, hdu₃, hdv₃⟩
  have hne : ∀ {a₁ b₁ a₂ b₂ : V}, Disjoint (fourFourComp G a₁ b₁) (fourFourComp G a₂ b₂) →
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := fun {a₁ b₁ a₂ b₂} hd ↦ by
    have hdis : ∀ {x y : V}, x ∈ fourFourComp G a₁ b₁ → y ∈ fourFourComp G a₂ b₂ → x ≠ y :=
      fun hx hy h ↦ Finset.disjoint_left.mp hd hx (h ▸ hy)
    exact ⟨hdis (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)),
           hdis (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)),
           hdis (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp)),
           hdis (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))⟩
  simp [huv₁.ne, huv₂.ne, huv₃.ne, hne hdisj₁₂, hne hdisj₁₃, hne hdisj₂₃]

private lemma card_edgeFinset_le_two_mul_sub_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn16 : 16 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 2).Free G) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  classical
  by_cases hdeg5 : ∃ x : V, 5 ≤ G.degree x
  · exact lemma_mm12 G (by omega) hpl hfree hdeg5
  · push Not at hdeg5
    have hΔ : ∀ v, G.degree v ≤ 4 := fun v ↦ by have := hdeg5 v; omega
    let D4 : Finset V := Finset.univ.filter fun v ↦ G.degree v = 4
    by_cases hD4_le : D4.card ≤ 8
    · have hsplit := card_filter_le_three_add_four_le G Finset.univ
      rw [show (Finset.univ.filter fun v ↦ 4 ≤ G.degree v) = D4 from
        Finset.filter_congr fun v _ ↦ ⟨fun h4 ↦ by have := hΔ v; omega, fun h4 ↦ by omega⟩,
        Finset.card_univ] at hsplit
      have := sum_degree_le_of_filter_le_three hΔ (k := 8) (by omega); omega
    · by_contra hlt; push Not at hlt
      have hD4_9 : 9 ≤ D4.card := by omega
      obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, hnd, huv₁, hdu₁, hdv₁, huv₂, hdu₂, hdv₂,
        huv₃, hdu₃, hdv₃⟩ := claim_three_4_4_matchings G hn16 hpl hfree hΔ hD4_9 hlt
      obtain ⟨hU_card, hU_sum, hU_closed, hU_disj⟩ := three_fourFourComp_sum_le hpl hfree hnd
        ⟨huv₁, hdu₁, hdv₁⟩ ⟨huv₂, hdu₂, hdv₂⟩ ⟨huv₃, hdu₃, hdv₃⟩
      let U := fourFourComp G u₁ v₁ ∪ fourFourComp G u₂ v₂ ∪ fourFourComp G u₃ v₃
      let R : Finset V := Uᶜ
      change U.card = 15 at hU_card; change ∑ w ∈ U, G.degree w ≤ 54 at hU_sum
      have hR_card : R.card = Fintype.card V - 15 := by dsimp [R]; rw [Finset.card_compl, hU_card]
      by_cases hR4 : ∃ u₄ ∈ R, G.degree u₄ = 4
      · obtain ⟨u₄, hu₄R, hdu₄⟩ := hR4
        obtain ⟨v₄, huv₄, hdv₄⟩ := exists_fourFour_partner G hn16 hpl hfree hΔ hlt hdu₄
        let K₄ := fourFourComp G u₄ v₄
        have hS₄ := fourFourComp_card_and_closed hfree huv₄ hdu₄ hdv₄
        have hB₄ := (fourFourComp_bounds hpl hfree huv₄ hdu₄ hdv₄).2.1
        change ∑ w ∈ K₄, G.degree w ≤ 18 at hB₄
        have hdisjU4 : Disjoint U K₄ := hU_disj u₄ v₄ (Finset.mem_compl.mp hu₄R) huv₄ hdu₄ hdv₄
        have hU4_card : (U ∪ K₄).card = 20 := by
          rw [Finset.card_union_of_disjoint hdisjU4, hU_card, hS₄.2.2.2.1]
        have hU4_sum : ∑ v ∈ U ∪ K₄, G.degree v ≤ 72 := by
          rw [Finset.sum_union hdisjU4]; exact add_le_add hU_sum hB₄
        have hU4c_sum := sum_le_mul_card (A := (U ∪ K₄)ᶜ) (f := fun v ↦ G.degree v) (c := 4)
          fun v _ ↦ hΔ v
        have hsum := Finset.sum_add_sum_compl (U ∪ K₄) (fun v ↦ G.degree v)
        have hsplit := Finset.card_add_card_compl (U ∪ K₄)
        rw [hU4_card] at hsplit; rw [G.sum_degrees_eq_twice_card_edges] at hsum; omega
      · push Not at hR4
        have hR3 : ∀ z ∈ R, G.degree z ≤ 3 := fun z hz ↦ by
          have := hΔ z; have := hR4 z hz; omega
        have hsum := Finset.sum_add_sum_compl U (fun v ↦ G.degree v)
        change ∑ v ∈ U, G.degree v + ∑ z ∈ R, G.degree z = ∑ v : V, G.degree v at hsum
        rw [G.sum_degrees_eq_twice_card_edges] at hsum
        by_cases hn16' : Fintype.card V = 16
        · obtain ⟨z, hzR⟩ := Finset.card_eq_one.mp (by omega : R.card = 1)
          have hdegz : G.degree z = 0 := by
            rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro w hw; have hzw : G.Adj z w := (G.mem_neighborFinset _ _).mp hw
            have hzU : z ∉ U := Finset.mem_compl.mp (by rw [hzR]; simp : z ∈ R)
            have hwR : w ∈ R := Finset.mem_compl.mpr fun hwU ↦ hzU (hU_closed w hwU z hzw.symm)
            rw [hzR, Finset.mem_singleton] at hwR; exact hzw.ne hwR.symm
          rw [hzR, Finset.sum_singleton, hdegz] at hsum; omega
        · have hR_sum := sum_le_mul_card (A := R) (f := fun v ↦ G.degree v) (c := 3) hR3; omega

/-- **Theorem `doublestarsmain`(i), upper bound** (`main.tex:160`, `222–254`): for all `n ≥ 16`,
`planarExtremalNumber n (doubleStar 2 2) ≤ 2 * n - 4`. -/
theorem theorem_doublestarsmain_i_upper {n : ℕ} (hn : 16 ≤ n) :
    (planarExtremalNumber n (doubleStar 2 2) : ℝ) ≤ 2 * (n : ℝ) - 4 := by
  refine planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ ?_
  have hle := card_edgeFinset_le_two_mul_sub_four G (by simpa using hn) hpl hfree
  rw [Fintype.card_fin] at hle
  linarith [show (G.edgeFinset.card : ℝ) + 4 ≤ 2 * (n : ℝ) by exact_mod_cast hle]

/-- **Theorem `doublestarsmain`(i), lower bound** (`main.tex:160`, `223`): for all `n ≥ 2`,
`2 * n - 4 ≤ planarExtremalNumber n (doubleStar 2 2)`, witnessed by `K_{2, n - 2}`. -/
theorem theorem_doublestarsmain_i_lower {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) - 4 ≤ (planarExtremalNumber n (doubleStar 2 2) : ℝ) := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin (n - 2))
  have hcard : Fintype.card (Fin 2 ⊕ Fin (n - 2)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hdeg_inl : ∀ i : Fin 2, G.degree (Sum.inl i) = n - 2 := fun i ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inl i) =
      Finset.univ.image Sum.inr from by ext (a | j) <;> simp [G],
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have hdeg_inr : ∀ j : Fin (n - 2), G.degree (Sum.inr j) = 2 := fun j ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (Sum.inr j) =
      Finset.univ.image Sum.inl from by ext (i | b) <;> simp [G],
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hfree : (doubleStar 2 2).Free G := fun hcopy ↦ by
    obtain ⟨u, v, huv, _, _, _⟩ := doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
    rcases u with i | j <;> rcases v with i' | j' <;> simp [G] at huv
    · have := hdeg_inr j'; omega
    · have := hdeg_inr j; omega
  have hedge : G.edgeFinset.card = 2 * (n - 2) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ ↦ hdeg_inl i,
      Finset.sum_congr rfl fun j _ ↦ hdeg_inr j] at hsum; simp at hsum; omega
  have hx : 2 * (n : ℝ) - 4 ≤ (G.edgeFinset.card : ℝ) := by
    rw [hedge, ← show 2 * n - 4 = 2 * (n - 2) by omega, Nat.cast_sub (by omega : 4 ≤ 2 * n)]
    push_cast; linarith
  exact real_le_planarExtremalNumber_of_exists hcard
    (isTopologicallyPlanar_completeBipartiteGraph_fin2 (n - 2)) hfree hx

/-- **Theorem `doublestarsmain`(i)** (`main.tex:160`, `222–254`): for all `n ≥ 16`,
`planarExtremalNumber n (doubleStar 2 2) = 2 * n - 4`. -/
theorem theorem_doublestarsmain_i {n : ℕ} (hn : 16 ≤ n) :
    (planarExtremalNumber n (doubleStar 2 2) : ℝ) = 2 * (n : ℝ) - 4 :=
  le_antisymm (theorem_doublestarsmain_i_upper hn) (theorem_doublestarsmain_i_lower (by omega))

end Section2Results

end Papers.arxiv_2110_10515
