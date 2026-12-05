module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverDispatch

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Case 2 Post-Simplification Drop and Unified Branching Potential Contract

This module proves the Case 2 post-simplification measure drop (`case2_postSimplify_drop`) and
unifies Cases 1–3 under `postBranchChildren_spec`, showing that whenever
`pickBranchVertex G S L = some v`, the surviving children satisfy all normal-form invariants and
the strict potential drop
`1 + ∑ ch ∈ postBranchChildren G S L v, 250 * branchingRoot ^ subScaledMeasure ch.1 ch.2 ≤
250 * branchingRoot ^ subScaledMeasure S L`.

## Main declarations

- `case2_postSimplify_drop`
- `postBranchChildren_spec`

## Source correspondence

Corresponds to the post-simplification Case 1–3 recurrence analysis in
`main.tex` (`arXiv:2104.06547v1`), Section 2 (`main.tex:208--501`).

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` (`main.tex:312--315`) for the Case 2 `R2` / extra-neighbor
repair implemented by `case2_postSimplify_drop`.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section PostBranchDrop

private lemma sum_postBranchChildren_le_of_weights {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)} {v : Fin n} (w : Fin 3 → ℝ)
    (hw0 : ∀ d, 0 ≤ w d) (hwsum : w 0 + w 1 + w 2 ≤ (249 : ℝ) / 250)
    (hdrop : ∀ d ch, postSimplifyFin G (S.erase v) (colorUpdate G v d L) = some ch →
      branchingRoot ^ subScaledMeasure ch.1 ch.2 ≤ branchingRoot ^ subScaledMeasure S L * w d) :
    (1 : ℝ) + ((postBranchChildren G S L v).map
        fun ch ↦ 250 * branchingRoot ^ subScaledMeasure ch.1 ch.2).sum ≤
      250 * branchingRoot ^ subScaledMeasure S L := by
  have hmap : ∀ xs : List (Fin 3),
      ((xs.filterMap fun d ↦ postSimplifyFin G (S.erase v) (colorUpdate G v d L)).map
          fun ch ↦ branchingRoot ^ subScaledMeasure ch.1 ch.2).sum ≤
        branchingRoot ^ subScaledMeasure S L * (xs.map w).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons d tl ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons, mul_add]
      cases hp : postSimplifyFin G (S.erase v) (colorUpdate G v d L) with
      | none =>
        have hnn : 0 ≤ branchingRoot ^ subScaledMeasure S L * w d :=
          mul_nonneg (pow_nonneg branchingRoot_nonneg _) (hw0 d)
        linarith
      | some ch =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hdrop d ch hp]
  have hscale : ((postBranchChildren G S L v).map
        fun ch ↦ 250 * branchingRoot ^ subScaledMeasure ch.1 ch.2).sum =
      250 * ((postBranchChildren G S L v).map
        fun ch ↦ branchingRoot ^ subScaledMeasure ch.1 ch.2).sum := by
    rw [postBranchChildren_def]
    generalize ([0, 1, 2] : List (Fin 3)).filterMap
      (fun d ↦ postSimplifyFin G (S.erase v) (colorUpdate G v d L)) = ys
    induction ys with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hbr := hmap [0, 1, 2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    at hbr
  have hpow1 : (1 : ℝ) ≤ branchingRoot ^ subScaledMeasure S L := one_le_branchingRoot_pow _
  have hle : ((postBranchChildren G S L v).map
        fun ch ↦ branchingRoot ^ subScaledMeasure ch.1 ch.2).sum ≤
      branchingRoot ^ subScaledMeasure S L * ((249 : ℝ) / 250) := by
    rw [postBranchChildren_def]
    exact hbr.trans (mul_le_mul_of_nonneg_left hwsum (pow_nonneg branchingRoot_nonneg _))
  rw [hscale]
  linarith

private lemma case2_drop_base_fin {n : ℕ} {G : SimpleGraph (Fin n)} {S S' : Finset (Fin n)}
    {L L' : Fin n → Finset (Fin 3)} {v : Fin n} {d : Fin 3}
    (hv : v ∈ S) (hLv : (L v).card = 3) (h5 : (subListSizeNeighbors G S L 3 v).card = 5)
    (hS' : S' ⊆ S) (hvNot : v ∉ S') (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x)
    {K₂ : Finset (Fin n)} (hK₂ : K₂ ⊆ subListSizeFinset S L 2) (hK₂Not : ∀ u ∈ K₂, u ∉ S') :
    subScaledMeasure S' L' + 7 + K₂.card ≤ subScaledMeasure S L := by
  have hvNotN : v ∉ subListSizeNeighbors G S L 3 v := fun h ↦
    notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
  have hK₃_sub : insert v (subListSizeNeighbors G S L 3 v) ⊆ subListSizeFinset S L 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
    · exact subListSizeNeighbors_subset_subListSizeFinset G S L 3 v hxN
  have hdrop := subScaledMeasure_add_le_of_killed (S' := S') (S := S) (L' := L') (L := L)
    (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v}) (K₂ := K₂)
    hS' (fun x hx ↦ (hL' x hx).trans (colorUpdate_subset G v d L x))
    hK₃_sub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _)) hK₂
    (fun z hz hzS' ↦ by
      rcases Finset.mem_insert.mp hz with hzv | hzN
      · rw [hzv] at hzS'; exact absurd hzS' hvNot
      · exact (Finset.card_le_card (hL' z hzS')).trans
          (card_colorUpdate_of_adj_of_card_eq_three
            (mem_subListSizeNeighbors.mp hzN).1.2 d (mem_subListSizeNeighbors.mp hzN).2).le)
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hvNot) hK₂Not
  simp only [Finset.card_insert_of_notMem hvNotN, h5, Finset.card_singleton] at hdrop
  omega

private lemma case2_drop_unit_eight {n : ℕ} {G : SimpleGraph (Fin n)} {S S' : Finset (Fin n)}
    {L L' : Fin n → Finset (Fin 3)} {v u₆ : Fin n} {a b : Fin 3}
    (hv : v ∈ S) (hLv : (L v).card = 3) (h5 : (subListSizeNeighbors G S L 3 v).card = 5)
    (hu₆S : u₆ ∈ S) (hvu₆ : G.Adj v u₆) (hab : a ≠ b) (hLu₆ : L u₆ = {a, b})
    (hp : postSimplifyFin G (S.erase v) (colorUpdate G v a L) = some (S', L')) :
    subScaledMeasure S' L' + 8 ≤ subScaledMeasure S L := by
  have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v a L)
  rw [hp] at hsp
  rcases hsp with ⟨_, _, _, _, _, _, _, S₂, L₂, huc, _, _, hmeas₂⟩
  have hucSpec := unitCloseFin_spec G (S.erase v) (colorUpdate G v a L)
  rw [huc] at hucSpec
  rcases hucSpec with ⟨hred₂, _, _, _, hnorm₂, _, _⟩
  let S₁ := (S.erase v).erase u₆
  let L₁ := colorUpdate G u₆ b (colorUpdate G v a L)
  have hu₆Sv : u₆ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₆.ne', hu₆S⟩
  have hL₀u₆ : colorUpdate G v a L u₆ = {b} := colorUpdate_pair_left hvu₆ hab hLu₆
  have hred₁ : UnitReducesTo G (S.erase v) (colorUpdate G v a L) S₁ L₁ := by
    refine UnitReducesTo.unit_head hu₆Sv hL₀u₆ ?_
    rw [erase_propDec_eq_fin]
    exact UnitReducesTo.refl G S₁ L₁
  obtain ⟨_, hmeas₁⟩ := unitReducesTo_join_normal hred₂ hnorm₂ hred₁
  have hsub₁ : S₁ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hvNot : v ∉ S₁ := fun h ↦ Finset.notMem_erase v S (Finset.erase_subset _ _ h)
  have hu₆_card2 : (L u₆).card = 2 := by rw [hLu₆, Finset.card_pair hab]
  have hdrop := case2_drop_base_fin (d := a) (S' := S₁) (L' := L₁) (K₂ := {u₆}) hv hLv h5
    hsub₁ hvNot (fun x _ ↦ colorUpdate_subset G u₆ b _ x)
    (Finset.singleton_subset_iff.mpr (mem_subListSizeFinset.mpr ⟨hu₆S, hu₆_card2⟩))
    (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact Finset.notMem_erase u₆ _)
  simp only [Finset.card_singleton] at hdrop
  omega

private lemma case2_drop_unit_nine_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    {S S' : Finset (Fin n)} {L L' : Fin n → Finset (Fin 3)} {v u₆ w : Fin n} {a b : Fin 3}
    (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hLv : (L v).card = 3)
    (h5 : (subListSizeNeighbors G S L 3 v).card = 5) (hu₆S : u₆ ∈ S) (hvu₆ : G.Adj v u₆)
    (hab : a ≠ b) (hLu₆ : L u₆ = {a, b}) (hw : w ∈ subNeighbors G S u₆) (hwv : w ≠ v)
    (hbw : b ∈ L w) (hp : postSimplifyFin G (S.erase v) (colorUpdate G v a L) = some (S', L')) :
    subScaledMeasure S' L' + 9 ≤ subScaledMeasure S L := by
  have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v a L)
  rw [hp] at hsp
  rcases hsp with ⟨_, _, _, _, _, _, _, S₂, L₂, huc, _, _, hmeas₂⟩
  have hucSpec := unitCloseFin_spec G (S.erase v) (colorUpdate G v a L)
  rw [huc] at hucSpec
  rcases hucSpec with ⟨hred₂, _, _, _, hnorm₂, _, _⟩
  let S₁ := (S.erase v).erase u₆
  let L₁ := colorUpdate G u₆ b (colorUpdate G v a L)
  have hu₆Sv : u₆ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₆.ne', hu₆S⟩
  have hL₀u₆ : colorUpdate G v a L u₆ = {b} := colorUpdate_pair_left hvu₆ hab hLu₆
  have hred₁ : UnitReducesTo G (S.erase v) (colorUpdate G v a L) S₁ L₁ := by
    refine UnitReducesTo.unit_head hu₆Sv hL₀u₆ ?_
    rw [erase_propDec_eq_fin]
    exact UnitReducesTo.refl G S₁ L₁
  obtain ⟨_, hmeas₁⟩ := unitReducesTo_join_normal hred₂ hnorm₂ hred₁
  have hsub₁ : S₁ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hvNot : v ∉ S₁ := fun h ↦ Finset.notMem_erase v S (Finset.erase_subset _ _ h)
  have hu₆Not : u₆ ∉ S₁ := Finset.notMem_erase u₆ _
  have hL₁_sub : ∀ x ∈ S₁, L₁ x ⊆ L x := fun x _ ↦
    (colorUpdate_subset G u₆ b _ x).trans (colorUpdate_subset G v a L x)
  have hvNotN : v ∉ subListSizeNeighbors G S L 3 v := fun h ↦
    notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
  have hK₃_sub : insert v (subListSizeNeighbors G S L 3 v) ⊆ subListSizeFinset S L 3 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact mem_subListSizeFinset.mpr ⟨hv, hLv⟩
    · exact subListSizeNeighbors_subset_subListSizeFinset G S L 3 v hxN
  have hK₃_card : (insert v (subListSizeNeighbors G S L 3 v)).card = 6 := by
    rw [Finset.card_insert_of_notMem hvNotN, h5]
  have hu₆K₂ : ({u₆} : Finset (Fin n)) ⊆ subListSizeFinset S L 2 :=
    Finset.singleton_subset_iff.mpr
      (mem_subListSizeFinset.mpr ⟨hu₆S, by rw [hLu₆, Finset.card_pair hab]⟩)
  have hdrop_N : ∀ z ∈ insert v (subListSizeNeighbors G S L 3 v),
      z ∈ S₁ → (L₁ z).card ≤ 2 := fun z hz hzS₁ ↦ by
    rcases Finset.mem_insert.mp hz with hzv | hzN
    · rw [hzv] at hzS₁; exact absurd hzS₁ hvNot
    · exact (card_colorUpdate_le G u₆ b _ _).trans
        (card_colorUpdate_of_adj_of_card_eq_three
          (mem_subListSizeNeighbors.mp hzN).1.2 a (mem_subListSizeNeighbors.mp hzN).2).le
  rcases mem_subNeighbors.mp hw with ⟨hwS, hu₆w⟩
  have hw_ne_u₆ : w ≠ u₆ := hu₆w.ne'
  have hw_le3 : (L w).card ≤ 3 := by simpa using (L w).card_le_univ
  have hw_ge2 : 2 ≤ (L w).card := hL2 w hwS
  have hm9 : subScaledMeasure S₁ L₁ + 9 ≤ subScaledMeasure S L := by
    by_cases hw3 : (L w).card = 3
    · by_cases hwN : w ∈ subListSizeNeighbors G S L 3 v
      · have hdrop := subScaledMeasure_add_le_of_le_one (S' := S₁) (S := S) (L' := L₁) (L := L)
          (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v, w}) (K₂ := {u₆})
          hsub₁ hL₁_sub hK₃_sub
          (fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with hzv | hz'
            · rw [hzv]; exact Finset.mem_insert_self v _
            · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem hwN)
          hu₆K₂ hdrop_N
          (fun z hz hzS₁ ↦ by
            rcases Finset.mem_insert.mp hz with hzv | hz'
            · rw [hzv] at hzS₁; exact absurd hzS₁ hvNot
            · rw [Finset.mem_singleton.mp hz']
              have hvw : G.Adj v w := (mem_subListSizeNeighbors.mp hwN).1.2
              have haLw : a ∈ L w :=
                Finset.eq_univ_of_card (L w) (by simpa using hw3) ▸ Finset.mem_univ a
              have hbLwa : b ∈ (L w).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbw⟩
              dsimp only [L₁]
              rw [colorUpdate_of_adj hu₆w b _, colorUpdate_of_adj hvw a L,
                Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
                Finset.card_erase_of_mem hbLwa, Finset.card_erase_of_mem haLw, hw3])
          (fun z hz hzS₁ ↦ by
            rw [Finset.mem_singleton.mp hz] at hzS₁; exact absurd hzS₁ hu₆Not)
        simp only [hK₃_card, Finset.card_pair hwv.symm, Finset.card_singleton] at hdrop; omega
      · have hwNotK₃ : w ∉ insert v (subListSizeNeighbors G S L 3 v) := by
          simp only [Finset.mem_insert, hwv, hwN, or_self, not_false_eq_true]
        have hdrop := subScaledMeasure_add_le_of_killed (S' := S₁) (S := S) (L' := L₁) (L := L)
          (K₃ := insert w (insert v (subListSizeNeighbors G S L 3 v)))
          (K₃₁ := {v}) (K₂ := {u₆}) hsub₁ hL₁_sub
          (Finset.insert_subset_iff.mpr ⟨mem_subListSizeFinset.mpr ⟨hwS, hw3⟩, hK₃_sub⟩)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))) hu₆K₂
          (fun z hz hzS₁ ↦ by
            rcases Finset.mem_insert.mp hz with hzw | hz'
            · rw [hzw]
              have hb' : b ∈ colorUpdate G v a L w :=
                mem_colorUpdate.mpr ⟨hbw, fun _ ↦ hab.symm⟩
              have hcard := card_colorUpdate_of_adj_of_mem hu₆w hb'
              have hle := card_colorUpdate_le G v a L w
              dsimp only [L₁] at hcard ⊢
              omega
            · exact hdrop_N z hz' hzS₁)
          (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hvNot)
          (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hu₆Not)
        simp only [Finset.card_insert_of_notMem hwNotK₃, hK₃_card, Finset.card_singleton] at hdrop
        omega
    · have hw2 : (L w).card = 2 := by omega
      have hdrop := subScaledMeasure_add_le_of_le_one (S' := S₁) (S := S) (L' := L₁) (L := L)
        (K₃ := insert v (subListSizeNeighbors G S L 3 v)) (K₃₁ := {v}) (K₂ := {u₆, w})
        hsub₁ hL₁_sub hK₃_sub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact mem_subListSizeFinset.mpr ⟨hu₆S, by rw [hLu₆, Finset.card_pair hab]⟩
          · rw [Finset.mem_singleton.mp hz']; exact mem_subListSizeFinset.mpr ⟨hwS, hw2⟩)
        hdrop_N (fun z hz hzS₁ ↦ by
          rw [Finset.mem_singleton.mp hz] at hzS₁; exact absurd hzS₁ hvNot)
        (fun z hz hzS₁ ↦ by
          rcases Finset.mem_insert.mp hz with hzu₆ | hz'
          · rw [hzu₆] at hzS₁; exact absurd hzS₁ hu₆Not
          · rw [Finset.mem_singleton.mp hz']
            have hsubw : L₁ w ⊆ L w \ {b} := fun d hd ↦ by
              have hd' := mem_colorUpdate.mp hd
              exact Finset.mem_sdiff.mpr
                ⟨(mem_colorUpdate.mp hd'.1).1, Finset.notMem_singleton.mpr (hd'.2 hu₆w)⟩
            have hcard := Finset.card_le_card hsubw
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hbw, hw2] at hcard
            exact hcard)
      simp only [hK₃_card, Finset.card_singleton, Finset.card_pair hw_ne_u₆.symm] at hdrop
      omega
  omega

/-- Case 2 post-simplification drop bound: for every Case 2 vertex `v ∈ S`, there exist weights
`w : Fin 3 → ℝ` summing to at most `249 / 250` bounding every surviving `postSimplifyFin`
child of `(S.erase v, colorUpdate G v d L)`. -/
theorem case2_postSimplify_drop {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {v : Fin n} (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hLv : (L v).card = 3) (h5 : (subListSizeNeighbors G S L 3 v).card = 5)
    (hInv : HasSubgraphRelaxedCondition G S L) :
    ∃ w : Fin 3 → ℝ, (∀ d, 0 ≤ w d) ∧ w 0 + w 1 + w 2 ≤ (249 : ℝ) / 250 ∧
      ∀ d ch, postSimplifyFin G (S.erase v) (colorUpdate G v d L) = some ch →
        branchingRoot ^ subScaledMeasure ch.1 ch.2 ≤
          branchingRoot ^ subScaledMeasure S L * w d := by
  obtain ⟨u₆, hu₆⟩ := Finset.card_pos.mp
    (hInv.one_le_subListLeTwoNeighbors_of_eq_five hv hLv h5)
  rcases mem_subListLeTwoNeighbors.mp hu₆ with ⟨⟨hu₆S, hvu₆⟩, hu₆_le2⟩
  have hu₆_card2 : (L u₆).card = 2 := le_antisymm hu₆_le2 (hL2 u₆ hu₆S)
  obtain ⟨a, b, c, hab, hac, hbc, hLu₆, huniv⟩ := exists_distinct_fin3_of_card_eq_two hu₆_card2
  by_cases hother : ∃ w ∈ subNeighbors G S u₆, w ≠ v
  · rcases hother with ⟨z, hz, hzv⟩
    have hmem2 : ∀ {s : Finset (Fin 3)} {c₁ c₂ : Fin 3},
        2 ≤ s.card → c₁ ≠ c₂ → c₁ ∈ s ∨ c₂ ∈ s := fun {s c₁ c₂} hs hc ↦ by
      by_contra hnot
      push Not at hnot
      have hsub : s ⊆ (Finset.univ.erase c₁).erase c₂ := fun e he ↦
        Finset.mem_erase.mpr ⟨fun h2 ↦ hnot.2 (h2 ▸ he),
          Finset.mem_erase.mpr ⟨fun h1 ↦ hnot.1 (h1 ▸ he), Finset.mem_univ e⟩⟩
      have hcard : ((Finset.univ.erase c₁).erase c₂ : Finset (Fin 3)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_univ c₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_fin]
      have := Finset.card_le_card hsub; omega
    have hrun : ∀ {a' b' : Fin 3}, a' ≠ b' → a' ≠ c → b' ≠ c → L u₆ = {a', b'} →
        b' ∈ L z → ∃ w : Fin 3 → ℝ, (∀ d, 0 ≤ w d) ∧ w 0 + w 1 + w 2 ≤ (249 : ℝ) / 250 ∧
          ∀ d ch, postSimplifyFin G (S.erase v) (colorUpdate G v d L) = some ch →
            branchingRoot ^ subScaledMeasure ch.1 ch.2 ≤
              branchingRoot ^ subScaledMeasure S L * w d := by
      intro a' b' ha'b' ha'c hb'c hLu' hbz
      let w : Fin 3 → ℝ := fun d ↦
        if d = a' then branchingRoot⁻¹ ^ 9
        else if d = b' then branchingRoot⁻¹ ^ 8
        else branchingRoot⁻¹ ^ 7
      have hw0 : ∀ d, 0 ≤ w d := fun d ↦ by
        dsimp only [w]
        split_ifs <;> exact pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) _
      have hwsum : w 0 + w 1 + w 2 ≤ (249 : ℝ) / 250 := by
        have h987 : w 0 + w 1 + w 2 =
            branchingRoot⁻¹ ^ 9 + branchingRoot⁻¹ ^ 8 + branchingRoot⁻¹ ^ 7 := by
          dsimp only [w]
          fin_cases a' <;> fin_cases b' <;> fin_cases c <;>
            first | contradiction | (solve | simp) | (simp; ring)
        exact h987 ▸ branching_sum_9_8_7
      refine ⟨w, hw0, hwsum, fun d ch hp ↦ ?_⟩
      have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
      rw [hp] at hsp
      by_cases hda : d = a'
      · have hwa : w d = branchingRoot⁻¹ ^ 9 := by dsimp only [w]; simp only [hda, ↓reduceIte]
        rw [hwa]
        exact branchingRoot_pow_le_mul_inv_pow
          (case2_drop_unit_nine_witness hv hL2 hLv h5 hu₆S hvu₆ ha'b' hLu' hz hzv hbz
            (hda ▸ hp))
      · by_cases hdb : d = b'
        · have hwb : w d = branchingRoot⁻¹ ^ 8 := by
            dsimp only [w]; simp only [hdb, ha'b'.symm, ↓reduceIte]
          rw [hwb]
          exact branchingRoot_pow_le_mul_inv_pow
            (case2_drop_unit_eight hv hLv h5 hu₆S hvu₆ ha'b'.symm
              (by rw [hLu', Finset.pair_comm]) (hdb ▸ hp))
        · have hdc : d = c := by
            fin_cases d <;> fin_cases a' <;> fin_cases b' <;> fin_cases c <;>
              first | contradiction | rfl
          have hwc : w d = branchingRoot⁻¹ ^ 7 := by
            dsimp only [w]; simp only [hda, hdb, ↓reduceIte]
          rw [hwc]
          have hsub : ch.1 ⊆ S := hsp.1.trans (Finset.erase_subset v S)
          have hvNot : v ∉ ch.1 := fun h ↦ Finset.notMem_erase v S (hsp.1 h)
          have hdrop := case2_drop_base_fin (d := d) (K₂ := ∅) hv hLv h5 hsub hvNot
            (fun x _ ↦ hsp.2.1 x) (Finset.empty_subset _) (by simp)
          simp only [Finset.card_empty, add_zero] at hdrop
          exact branchingRoot_pow_le_mul_inv_pow hdrop
    rcases hmem2 (hL2 z (mem_subNeighbors.mp hz).1) hab with haz | hbz
    · exact hrun hab.symm hbc hac (by rw [hLu₆, Finset.pair_comm]) haz
    · exact hrun hab hac hbc hLu₆ hbz
  · push Not at hother
    refine ⟨fun _ ↦ branchingRoot⁻¹ ^ 8, fun _ ↦ pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) 8,
      by simpa [add_assoc] using branching_sum_8_8_8, fun d ch hp ↦ ?_⟩
    rcases huniv d with hda | hdb | hdc
    · rw [hda] at hp
      exact branchingRoot_pow_le_mul_inv_pow
        (case2_drop_unit_eight hv hLv h5 hu₆S hvu₆ hab hLu₆ hp)
    · rw [hdb] at hp
      exact branchingRoot_pow_le_mul_inv_pow
        (case2_drop_unit_eight hv hLv h5 hu₆S hvu₆ hab.symm (by rw [hLu₆, Finset.pair_comm]) hp)
    · have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
      rw [hp] at hsp
      rcases hsp with ⟨hsub, hLsub, _, hnorm, hnopost, _, _, _⟩
      have hd_not : d ∉ L u₆ := by
        rw [hdc, hLu₆, Finset.mem_insert, Finset.mem_singleton]
        exact fun h ↦ h.elim (fun hca ↦ hac hca.symm) (fun hcb ↦ hbc hcb.symm)
      have hL₀u₆ : colorUpdate G v d L u₆ = L u₆ := colorUpdate_of_notMem hd_not
      have hNu₆_empty : subNeighbors G (S.erase v) u₆ = ∅ := by
        ext w
        simp only [mem_subNeighbors, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro ⟨hwne, hwS⟩ hu₆w; exact hwne (hother w (mem_subNeighbors.mpr ⟨hwS, hu₆w⟩))
      have hmono : IsMonotoneErase G (S.erase v) (colorUpdate G v d L) u₆ := by
        rw [isMonotoneErase_def]
        refine ⟨Finset.mem_erase.mpr ⟨hvu₆.ne', hu₆S⟩, Or.inr (Or.inl ?_)⟩
        rw [isLowDegLeTwoRule_def]
        exact ⟨by rw [hL₀u₆, hLu₆, Finset.card_pair hab], by simp [hNu₆_empty],
          fun w hw ↦ by rw [hNu₆_empty] at hw; cases hw⟩
      have hu₆Not : u₆ ∉ ch.1 :=
        isMonotoneErase_notMem_normal hmono hsub hLsub hnorm hnopost
      have hvNot : v ∉ ch.1 := fun h ↦ Finset.notMem_erase v S (hsub h)
      have hdrop := case2_drop_base_fin (d := d) (S' := ch.1) (L' := ch.2) (K₂ := {u₆})
        hv hLv h5 (hsub.trans (Finset.erase_subset v S)) hvNot (fun x _ ↦ hLsub x)
        (Finset.singleton_subset_iff.mpr
          (mem_subListSizeFinset.mpr ⟨hu₆S, by rw [hLu₆, Finset.card_pair hab]⟩))
        (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hu₆Not)
      simp only [Finset.card_singleton] at hdrop
      exact branchingRoot_pow_le_mul_inv_pow hdrop

/-- Unified contract for `postBranchChildren G S L v` whenever `pickBranchVertex G S L = some v`:
length at most `3`, normal-form child invariants, coloring equivalence, and strict potential drop
`1 + ∑ 250 * branchingRoot ^ m' ≤ 250 * branchingRoot ^ m`. -/
theorem postBranchChildren_spec {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {v : Fin n} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hInv : HasSubgraphRelaxedCondition G S L) (hpick : pickBranchVertex G S L = some v) :
    (postBranchChildren G S L v).length ≤ 3 ∧
    (∀ ch ∈ postBranchChildren G S L v,
      ch.1 ⊆ S.erase v ∧ ch.1.card < S.card ∧ (∀ x ∈ ch.1, 2 ≤ (ch.2 x).card) ∧
      (∀ x ∈ ch.1, ¬ SafePostRule G ch.1 ch.2 x) ∧ HasSubgraphRelaxedCondition G ch.1 ch.2) ∧
    (HasSubgraphListColoring G S L ↔
      ∃ ch ∈ postBranchChildren G S L v, HasSubgraphListColoring G ch.1 ch.2) ∧
    (1 : ℝ) + ((postBranchChildren G S L v).map
        fun ch ↦ 250 * branchingRoot ^ subScaledMeasure ch.1 ch.2).sum ≤
      250 * branchingRoot ^ subScaledMeasure S L := by
  have hcase : (v ∈ S ∧ (L v).card = 3) ∧
      (6 ≤ (subListSizeNeighbors G S L 3 v).card ∨
        (subListSizeNeighbors G S L 3 v).card = 5 ∨
        ((subListSizeNeighbors G S L 3 v).card = 4 ∧ ¬ IsTwinBridgeVertex G S L v)) := by
    rw [pickBranchVertex_def] at hpick
    cases h1 : findCase1Vertex G S L with
    | some u =>
      rw [h1] at hpick
      obtain rfl := Option.some.inj hpick
      have h := List.find?_some ((findCase1Vertex_def G S L).symm.trans h1)
      simp only [Bool.and_eq_true, decide_eq_true_eq, subNbrsSize3FinCount_eq] at h
      exact ⟨h.1, Or.inl h.2⟩
    | none =>
      rw [h1] at hpick
      cases h2 : findCase2Vertex G S L with
      | some u =>
        rw [h2] at hpick
        obtain rfl := Option.some.inj hpick
        have h := List.find?_some ((findCase2Vertex_def G S L).symm.trans h2)
        simp only [Bool.and_eq_true, decide_eq_true_eq, subNbrsSize3FinCount_eq] at h
        exact ⟨h.1, Or.inr (Or.inl h.2)⟩
      | none =>
        rw [h2] at hpick
        have h := List.find?_some ((findCase3Vertex_def G S L).symm.trans hpick)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, subNbrsSize3FinCount_eq]
          at h
        have hntb : ¬ IsTwinBridgeVertex G S L v := fun htb ↦ by
          have := (isTwinBridgeBool_eq_true_iff G S L v).mpr htb; rw [h.2] at this; cases this
        exact ⟨h.1.1, Or.inr (Or.inr ⟨h.1.2, hntb⟩)⟩
  rcases hcase with ⟨⟨hv, hLv⟩, h6 | h5 | ⟨h4, hntb⟩⟩
  · refine ⟨postBranchChildren_length_le G S L v,
      (postBranchChildren_basic hv hLv hInv).1, (postBranchChildren_basic hv hLv hInv).2,
      sum_postBranchChildren_le_of_weights (fun _ ↦ branchingRoot⁻¹ ^ 8)
        (fun _ ↦ pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) 8)
        (by simpa [add_assoc] using branching_sum_8_8_8) fun d ch hp ↦ ?_⟩
    have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
    rw [hp] at hsp
    have hbr := (case1_branch hv hLv h6).2.2 d
    rw [erase_propDec_eq_fin] at hbr
    exact branchingRoot_pow_le_mul_inv_pow (by omega)
  · obtain ⟨w, hw0, hwsum, hdrop⟩ := case2_postSimplify_drop hv hL2 hLv h5 hInv
    exact ⟨postBranchChildren_length_le G S L v,
      (postBranchChildren_basic hv hLv hInv).1, (postBranchChildren_basic hv hLv hInv).2,
      sum_postBranchChildren_le_of_weights w hw0 hwsum hdrop⟩
  · have hres := case3_branch hv hL2 hLv h4 hInv hntb
    rw [case3BranchRes_def, postBranchRes_def] at hres
    obtain ⟨_, w₀, w₁, w₂, hwsum, hs₀, hs₁, hs₂⟩ := hres
    let w : Fin 3 → ℝ := fun d ↦ match d with | 0 => w₀ | 1 => w₁ | 2 => w₂
    have hspec : ∀ d, BranchColorSpec G S L v d (w d) := fun d ↦ by
      fin_cases d <;> assumption
    have hdrop : ∀ d ch, postSimplifyFin G (S.erase v) (colorUpdate G v d L) = some ch →
        0 ≤ w d ∧ branchingRoot ^ subScaledMeasure ch.1 ch.2 ≤
          branchingRoot ^ subScaledMeasure S L * w d := fun d ch hp ↦ by
      have hp' : postSimplifyFin G (by classical exact S.erase v) (colorUpdate G v d L) =
          some (ch.1, ch.2) := by convert hp
      exact postSimplifyFin_branchColorSpec_drop hv hLv h4 hL2 (hspec d) hp'
    have hw0 : ∀ d, 0 ≤ w d := fun d ↦ by
      rcases (branchColorSpec_def G S L v d (w d)).mp (hspec d) with
        ⟨heq, _⟩ | ⟨k, heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]
      · rw [heq]; exact pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) _
      · rw [heq]; exact pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) _
      · rw [heq]; exact pow_nonneg (inv_nonneg.mpr branchingRoot_nonneg) _
    exact ⟨postBranchChildren_length_le G S L v,
      (postBranchChildren_basic hv hLv hInv).1, (postBranchChildren_basic hv hLv hInv).2,
      sum_postBranchChildren_le_of_weights w hw0 hwsum fun d ch hp ↦ (hdrop d ch hp).2⟩

end PostBranchDrop

end Papers.arxiv_2104_06547
