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

public import Papers.arxiv_2104_06547.Case3Subcase1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Case 3 Subcases 2–12 and Combined Dispatch for `Fin 3` List Coloring

This module completes the branching analysis of **Case 3** (`v ∈ S` with `(L v).card = 3`,
`4` list-size-`3` neighbors, `HasSubgraphRelaxedCondition G S L`, and
`¬ IsTwinBridgeVertex G S L v`), proving Subcase 2 (`case3_subcase2`), Subcases 3–12
(`case3_subcases3_to_12`), and the unified dispatch (`case3_branch`), all returning the combined
`Case3BranchRes` contract under standard Lean axioms.

## Main declarations

- `case3_subcase2`: Case 3 Subcase 2 (`u₁, u₂` of degree `≤ 2`, no external size-`3` neighbors),
  yielding `0`–`3` child subproblems with drops `≥ 8` and Clause 1/4 `BranchColorSpec`.
- `case3_subcases3_to_12`: Case 3 Subcases 3–12 (some size-`≤ 2` neighbor `u₁` of `v` has induced
  degree `≥ 3`), covering Groups A–D and false-twin / pure-color `SafePostRule` branches.
- `case3_branch`: Complete Case 3 dispatch combining `case3_subcase1`, `case3_subcases3_to_12`, and
  `case3_subcase2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`), Section 2,
Case 3 (`main.tex:324--498`):
- Subcase 2 (`main.tex:324--331`): `case3_subcase2`.
- Subcases 3–12 (`main.tex:335--498`): `case3_subcases3_to_12`.
- Combined Case 3 dispatch: `case3_branch`.

## Formalization Notes

None introduced here; see `Papers/arxiv_2104_06547/Case3Subcase1.lean` and
`Papers/arxiv_2104_06547/Errata.lean` for the Case 3 Subcase 1 errata and repairs.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section Case3

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}

section WithCase3

variable {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
  (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hInv : HasSubgraphRelaxedCondition G S L)
include hv hLv h4 hInv

private lemma case3_subcase2_one_color {u₁ u₂ : V} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v) (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v)
    (hu₁₂ : u₁ ≠ u₂) (hNoThree : ∀ u ∈ subListLeTwoNeighbors G S L v,
      ∀ u' ∈ subListSizeNeighbors G S L 3 u, u' = v) (hdeg₁ : (subNeighbors G S u₁).card ≤ 2)
    (hdeg₂ : (subNeighbors G S u₂).card ≤ 2) (d : Fin 3) :
    ∃ ch : List (ℕ × Finset V × (V → Finset (Fin 3))), ∃ w : ℝ,
      ch.length ≤ 1 ∧ (∀ c ∈ ch, c.1 = 8) ∧ w ≤ branchingRoot⁻¹ ^ 8 ∧
      (∀ c ∈ ch, c.2.1 ⊆ (by classical exact S.erase v) ∧ c.2.1.card < S.card ∧
        HasSubgraphRelaxedCondition G c.2.1 c.2.2 ∧
        subScaledMeasure c.2.1 c.2.2 + c.1 ≤ subScaledMeasure S L) ∧
      (HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v d L) ↔
        ∃ c ∈ ch, HasSubgraphListColoring G c.2.1 c.2.2) ∧
      BranchColorSpec G S L v d w := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, hu₁_le2⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, hu₂_le2⟩
  let S₀ := S.erase v; let L₀ := colorUpdate G v d L
  have hdeg_s : ∀ {S' : Finset V} {u : V}, S' ⊆ S₀ → u ∈ subListLeTwoNeighbors G S L v →
      (subNeighbors G S u).card ≤ 2 → (subNeighbors G S' u).card ≤ 1 := fun {S' u} hS' hu _ ↦ by
    have hle := Finset.card_le_card (show subNeighbors G S' u ⊆ (subNeighbors G S u).erase v by
      rw [← subNeighbors_erase]; exact subNeighbors_mono hS' _)
    rw [Finset.card_erase_of_mem
      (mem_subNeighbors.mpr ⟨hv, (mem_subListLeTwoNeighbors.mp hu).1.2.symm⟩)] at hle; omega
  have hN2_s : ∀ {S' : Finset V} {L' : V → Finset (Fin 3)} {u : V}, S' ⊆ S₀ →
      (∀ x, L' x ⊆ L₀ x) → u ∈ subListLeTwoNeighbors G S L v →
      ∀ w ∈ subNeighbors G S' u, (L' w).card ≤ 2 := fun {S' L' u} hS' hL' hu w hw ↦
    ((Finset.card_le_card (hL' w)).trans (card_colorUpdate_le G v d L w)).trans_eq
      (mem_subNeighbors_erase_card_eq_two hL2 hNoThree hu (subNeighbors_mono hS' u hw))
  have hu₁S₀ : u₁ ∈ S₀ := Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩
  have hu₂S₀ : u₂ ∈ S₀ := Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩
  have hmono : ∀ {u : V}, u ∈ S₀ → u ∈ subListLeTwoNeighbors G S L v →
      (subNeighbors G S u).card ≤ 2 → IsMonotoneErase G S₀ L₀ u := fun {u} huS₀ hu hdeg ↦ by
    rw [isMonotoneErase_def]
    refine ⟨huS₀, ?_⟩
    by_cases h1 : (L₀ u).card ≤ 1
    · exact Or.inl h1
    · refine Or.inr (Or.inl ?_)
      rw [isLowDegLeTwoRule_def]
      exact ⟨by omega, hdeg_s Finset.Subset.rfl hu hdeg,
        hN2_s Finset.Subset.rfl (fun _ ↦ Finset.Subset.rfl) hu⟩
  have hu₁_notN3 : u₁ ∉ subListSizeNeighbors G S L 3 v := fun h ↦ by
    have := (mem_subListSizeNeighbors.mp h).2; omega
  have hu₂_notN3 : u₂ ∉ subListSizeNeighbors G S L 3 v := fun h ↦ by
    have := (mem_subListSizeNeighbors.mp h).2; omega
  rcases case3_subcase2_elim_u hu₁S₀ (hInv.colorUpdate_erase v d)
      (hdeg_s Finset.Subset.rfl hu₁ hdeg₁)
      (hN2_s Finset.Subset.rfl (fun _ ↦ Finset.Subset.rfl) hu₁) with
      hno₁ | ⟨L₁, hcol₁, hinv₁, hL₁⟩
  · have hspec : BranchColorSpec G S L v d (branchingRoot⁻¹ ^ 8) :=
      (branchColorSpec_def _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, u₁, u₂, hu₁₂,
        hu₁_notN3, hu₂_notN3, hL2 u₁ hu₁S, hL2 u₂ hu₂S,
        hmono hu₁S₀ hu₁ hdeg₁, hmono hu₂S₀ hu₂ hdeg₂⟩)))
    refine ⟨[], branchingRoot⁻¹ ^ 8, by simp, by simp, le_rfl, by simp, ?_, hspec⟩
    dsimp only [S₀] at hno₁
    simp [hno₁]
  · let S₁ := S₀.erase u₁
    rcases case3_subcase2_elim_u (Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂S₀⟩) hinv₁
        (hdeg_s (Finset.erase_subset _ _) hu₂ hdeg₂)
        (hN2_s (Finset.erase_subset _ _) hL₁ hu₂) with hno₂ | ⟨L₂, hcol₂, hinv₂, hL₂'⟩
    · have hspec : BranchColorSpec G S L v d (branchingRoot⁻¹ ^ 8) :=
        (branchColorSpec_def _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, u₁, u₂, hu₁₂,
          hu₁_notN3, hu₂_notN3, hL2 u₁ hu₁S, hL2 u₂ hu₂S,
          hmono hu₁S₀ hu₁ hdeg₁, hmono hu₂S₀ hu₂ hdeg₂⟩)))
      refine ⟨[], branchingRoot⁻¹ ^ 8, by simp, by simp, le_rfl, by simp, ?_, hspec⟩
      dsimp only [S₀] at hcol₁ hno₂
      simp [hcol₁, hno₂]
    · let S₂ := S₁.erase u₂
      have hsub : S₂ ⊆ S₀ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hm := case3_drop_erased_pair hv hLv h4 hsub (fun x _ ↦ (hL₂' x).trans (hL₁ x))
        hu₁S hu₂S hvu₁.ne' hvu₂.ne' hu₁₂ (fun h ↦ Finset.notMem_erase u₁ S₀
          (Finset.erase_subset u₂ _ h)) (Finset.notMem_erase u₂ S₁) (hL2 u₁ hu₁S) (hL2 u₂ hu₂S)
      have hspec : BranchColorSpec G S L v d (branchingRoot⁻¹ ^ 8) :=
        (branchColorSpec_def _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, u₁, u₂, hu₁₂,
          hu₁_notN3, hu₂_notN3, hL2 u₁ hu₁S, hL2 u₂ hu₂S,
          hmono hu₁S₀ hu₁ hdeg₁, hmono hu₂S₀ hu₂ hdeg₂⟩)))
      refine ⟨[(8, S₂, L₂)], branchingRoot⁻¹ ^ 8, by simp, by simp, le_rfl,
        fun c hc ↦ by
          rw [List.mem_singleton.mp hc]
          exact ⟨hsub, lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hv),
            hinv₂, hm⟩,
        ?_, hspec⟩
      dsimp only [S₀, S₁, S₂] at hcol₁ hcol₂ ⊢
      simp [hcol₁, hcol₂]

section WithPair

variable {u₁ u₂ : V} {a b c : Fin 3} (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v)
  (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v) (hu₁₂ : u₁ ≠ u₂) (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c) (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) (hLu₁ : L u₁ = {a, b})
include hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁

private lemma case3_groupAB {w₁ w₂ : V} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hNoAdjSame : ∀ x ∈ subListLeTwoNeighbors G S L v,
      ∀ y ∈ subListLeTwoNeighbors G S L v, G.Adj x y → L x ≠ L y)
    (hw₁ : w₁ ∈ subNeighbors G (by classical exact S.erase v) u₁)
    (hw₂ : w₂ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hw₁₂ : w₁ ≠ w₂)
    (hLw₁ : L w₁ = {a, b}) (hw₂2 : (L w₂).card = 2) (hbw₂ : b ∈ L w₂) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, hu₂le⟩
  have hw₁2 : (L w₁).card = 2 := by rw [hLw₁, Finset.card_pair hab]
  have haw₁ : a ∈ L w₁ := by rw [hLw₁]; simp
  have hbw₁ : b ∈ L w₁ := by rw [hLw₁]; simp
  rcases card_eq_two_fin3_cases hab hac hbc huniv (le_antisymm hu₂le (hL2 u₂ hu₂S)) with hLu₂ | hs
  · have hn₁₂ : ¬ G.Adj u₁ u₂ := fun h ↦ hNoAdjSame u₁ hu₁ u₂ hu₂ h (hLu₁.trans hLu₂.symm)
    let c_a := case3_u1u2_k2 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab hab hLu₁
      hLu₂ hw₁₂ (nbr_u1_ok hn₁₂ hw₁ hw₁2 hbw₁) (nbr_u1_ok hn₁₂ hw₂ hw₂2 hbw₂)
    by_cases haw₂ : a ∈ L w₂
    · exact case3_mk_three_unit hv hLv huniv branching_sum_10_10_6 c_a
        (case3_u1u2_k2 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab.symm hab.symm
          (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm]) hw₁₂
          (nbr_u1_ok hn₁₂ hw₁ hw₁2 haw₁) (nbr_u1_ok hn₁₂ hw₂ hw₂2 haw₂))
        (case3_trivial_branch hv hLv h4 hInv c)
    · exact case3_mk_three_unit hv hLv huniv (by linarith [branching_sum_9_10_6]) c_a
        (case3_u1u2_k1 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab.symm hab.symm
          (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm])
          (nbr_u1_ok hn₁₂ hw₁ hw₁2 haw₁))
        (case3_trivial_branch hv hLv h4 hInv c)
  · rcases pair_ac_or_bc_elim hac hbc hs with ⟨e, _, hce, hLu₂'⟩
    let c_a := case3_u1_k2 hv hLv h4 hInv hu₁S hvu₁ hab hLu₁ hw₁₂ hw₁ hw₁2 hbw₁ hw₂ hw₂2 hbw₂
    let c_c := case3_u1_k0 hv hLv h4 hInv hu₂S hvu₂ hce hLu₂'
    by_cases haw₂ : a ∈ L w₂
    · exact case3_mk_three_unit hv hLv huniv branching_sum_9_9_7 c_a
        (case3_u1_k2 hv hLv h4 hInv hu₁S hvu₁ hab.symm (by rw [hLu₁, Finset.pair_comm])
          hw₁₂ hw₁ hw₁2 haw₁ hw₂ hw₂2 haw₂) c_c
    · exact case3_mk_three_unit hv hLv huniv branching_sum_9_8_7 c_a
        (case3_u1_k1 hv hLv h4 hInv hu₁S hvu₁ hab.symm (by rw [hLu₁, Finset.pair_comm])
          hw₁ hw₁2 haw₁) c_c

private lemma case3_groupC_ac {w₁ w₂ : V} (hLu₂ : L u₂ = {a, c})
    (hw₁ : w₁ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hLw₁ : L w₁ = {a, c})
    (hw₂ : w₂ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hLw₂ : L w₂ = {b, c}) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
  have hnw₂ : w₂ ≠ u₂ := fun h ↦ by
    have hb : b ∈ ({a, c} : Finset (Fin 3)) := hLu₂ ▸ h ▸ hLw₂ ▸ by simp
    exact (Finset.mem_insert.mp hb).elim hab.symm fun hbc' ↦ hbc (Finset.mem_singleton.mp hbc')
  exact case3_mk_three_unit hv hLv huniv branching_sum_9_8_7
    (case3_u1u2_k1 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inr hbc) hab hac hLu₁ hLu₂
      ((twinNbrOk_def _ _ _ _ _ _ _ _ _).mpr ⟨(mem_subNeighbors.mp hw₂).1,
        (mem_subNeighbors.mp hw₂).2.ne', hnw₂, by rw [hLw₂, Finset.card_pair hbc],
        Or.inl ⟨(mem_subNeighbors.mp hw₂).2, by rw [hLw₂]; simp⟩⟩))
    (case3_u1_k1 hv hLv h4 hInv hu₁S hvu₁ hab.symm (by rw [hLu₁, Finset.pair_comm])
      hw₁ (by rw [hLw₁, Finset.card_pair hac]) (by rw [hLw₁]; simp))
    (case3_u1_k0 hv hLv h4 hInv hu₂S hvu₂ hac.symm (by rw [hLu₂, Finset.pair_comm]))

private lemma case3_groupC {w₁ w₂ : V} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hNoAdjSame : ∀ x ∈ subListLeTwoNeighbors G S L v,
      ∀ y ∈ subListLeTwoNeighbors G S L v, G.Adj x y → L x ≠ L y)
    (hNoThree : ∀ u ∈ subListLeTwoNeighbors G S L v,
      ∀ u' ∈ subListSizeNeighbors G S L 3 u, u' = v)
    (hw₁ : w₁ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hLw₁ : L w₁ = {a, c})
    (hw₂ : w₂ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hLw₂ : L w₂ = {b, c}) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, hu₂le⟩
  have hu₂2 : (L u₂).card = 2 := le_antisymm hu₂le (hL2 u₂ hu₂S)
  rcases card_eq_two_fin3_cases hab hac hbc huniv hu₂2 with hLu₂ | hLu₂ | hLu₂
  · have hn₁₂ : ¬ G.Adj u₁ u₂ := fun h ↦ hNoAdjSame u₁ hu₁ u₂ hu₂ h (hLu₁.trans hLu₂.symm)
    have hw₁2 : (L w₁).card = 2 := by rw [hLw₁, Finset.card_pair hac]
    have hw₂2 : (L w₂).card = 2 := by rw [hLw₂, Finset.card_pair hbc]
    have haw₁ : a ∈ L w₁ := by rw [hLw₁]; simp
    have hbw₂ : b ∈ L w₂ := by rw [hLw₂]; simp
    let c_a1 := case3_u1u2_k1 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab hab hLu₁
      hLu₂ (nbr_u1_ok hn₁₂ hw₂ hw₂2 hbw₂)
    let c_b1 := case3_u1u2_k1 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab.symm
      hab.symm (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm])
      (nbr_u1_ok hn₁₂ hw₁ hw₁2 haw₁)
    by_cases htwin : subNeighbors G (S.erase v) u₂ ⊆ subNeighbors G (S.erase v) u₁
    · let L₃ := colorUpdate G v c L
      have hL₃eq : L₃ u₁ = L₃ u₂ := by
        rw [show L₃ u₁ = {a, b} from (colorUpdate_of_notMem (hLu₁ ▸ by
            simp [hac.symm, hbc.symm])).trans hLu₁,
          show L₃ u₂ = {a, b} from (colorUpdate_of_notMem (hLu₂ ▸ by
            simp [hac.symm, hbc.symm])).trans hLu₂]
      have hN2c : ∀ z ∈ subNeighbors G (S.erase v) u₂, (L₃ z).card ≤ 2 := fun z hz ↦
        (card_colorUpdate_le G v c L z).trans_eq
          (mem_subNeighbors_erase_card_eq_two hL2 hNoThree hu₂ hz)
      have hR4 := erase_of_false_twin (Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩) hu₁₂ hL₃eq.subset
        htwin hN2c
      have hm₃ := case3_drop_erased_one (S' := (S.erase v).erase u₂) (L' := L₃) hv hLv h4
        (Finset.erase_subset _ _) (fun _ _ ↦ Finset.Subset.rfl) hu₂S hvu₂.ne'
        (Finset.notMem_erase u₂ _) hu₂2.ge
      have hSafe : SafePostRule G (S.erase v) L₃ u₂ :=
        (safePostRule_def _ _ _ _).mpr (Or.inr (Or.inr (Or.inr
          ((isFalseTwinRule_def _ _ _ _).mpr ⟨u₁, Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩, hu₁₂,
            hL₃eq.subset, htwin, hN2c⟩))))
      have hc_dual : DualChildOk G S L v c 7 ((S.erase v).erase u₂) L₃ (branchingRoot⁻¹ ^ 7) :=
        (dualChildOk_def _ _ _ _ _ _ _ _ _).mpr
          ⟨(childOk_def _ _ _ _ _ _ _ _).mpr
              ⟨Finset.erase_subset _ _, hR4.1, hR4.2 (hInv.colorUpdate_erase v c), hm₃⟩,
            (branchColorSpec_def _ _ _ _ _ _).mpr
              (Or.inr (Or.inr (Or.inl ⟨rfl, u₂, Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩,
                Or.inr hSafe⟩)))⟩
      exact case3_mk_three_dual hv hLv huniv branching_sum_9_9_7 branching_sum_9_9_7
        c_a1.toDual c_b1.toDual hc_dual
    · obtain ⟨z, hz, hzNot⟩ := Finset.not_subset.mp htwin
      rcases mem_subNeighbors.mp hz with ⟨hzSv, hu₂z⟩
      have hzu₁ : z ≠ u₁ := fun h ↦ hn₁₂ (h ▸ hu₂z).symm
      have hz2 : (L z).card = 2 := mem_subNeighbors_erase_card_eq_two hL2 hNoThree hu₂ hz
      have hzw₁ : w₁ ≠ z := fun h ↦ hzNot (h ▸ hw₁)
      have hzw₂ : w₂ ≠ z := fun h ↦ hzNot (h ▸ hw₂)
      rcases mem_or_mem_of_two_le_card_fin3 hz2.ge hab with haz | hbz
      · exact case3_mk_three_unit hv hLv huniv branching_sum_9_10_6 c_a1
          (case3_u1u2_k2 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab.symm hab.symm
            (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm]) hzw₁
            (nbr_u1_ok hn₁₂ hw₁ hw₁2 haw₁)
            ((twinNbrOk_def _ _ _ _ _ _ _ _ _).mpr
              ⟨hzSv, hzu₁, hu₂z.ne', hz2, Or.inr ⟨hu₂z, haz⟩⟩))
          (case3_trivial_branch hv hLv h4 hInv c)
      · exact case3_mk_three_unit hv hLv huniv (by linarith [branching_sum_9_10_6])
          (case3_u1u2_k2 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab hab hLu₁ hLu₂
            hzw₂ (nbr_u1_ok hn₁₂ hw₂ hw₂2 hbw₂)
            ((twinNbrOk_def _ _ _ _ _ _ _ _ _).mpr
              ⟨hzSv, hzu₁, hu₂z.ne', hz2, Or.inr ⟨hu₂z, hbz⟩⟩))
          c_b1 (case3_trivial_branch hv hLv h4 hInv c)
  · exact case3_groupC_ac hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁ hLu₂ hw₁ hLw₁ hw₂
      hLw₂
  · exact case3_groupC_ac hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab.symm hbc hac
      (fun d ↦ by rcases huniv d with rfl | rfl | rfl <;> tauto)
      (by rw [hLu₁, Finset.pair_comm]) hLu₂ hw₂ hLw₂ hw₁ hLw₁

private lemma case3_groupD {w₁ w₂ : V} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hNoAdjSame : ∀ x ∈ subListLeTwoNeighbors G S L v,
      ∀ y ∈ subListLeTwoNeighbors G S L v, G.Adj x y → L x ≠ L y)
    (hw₁ : w₁ ∈ subNeighbors G (by classical exact S.erase v) u₁)
    (hw₂ : w₂ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hw₁₂ : w₁ ≠ w₂)
    (hAll : ∀ w ∈ subNeighbors G (by classical exact S.erase v) u₁, L w = {a, c}) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, hu₂le⟩
  have hu₂2 : (L u₂).card = 2 := le_antisymm hu₂le (hL2 u₂ hu₂S)
  have hw₁2 : (L w₁).card = 2 := by rw [hAll w₁ hw₁, Finset.card_pair hac]
  have hw₂2 : (L w₂).card = 2 := by rw [hAll w₂ hw₂, Finset.card_pair hac]
  have haw₁ : a ∈ L w₁ := by rw [hAll w₁ hw₁]; simp
  have haw₂ : a ∈ L w₂ := by rw [hAll w₂ hw₂]; simp
  let S₀ := S.erase v; let L₀ := colorUpdate G v c L
  let S₃₀ := S₀.erase u₁; let L₃₀ := colorUpdate G u₁ b L₀
  have hL₀u₁ : L₀ u₁ = {a, b} :=
    (colorUpdate_of_notMem (hLu₁ ▸ by simp [hac.symm, hbc.symm])).trans hLu₁
  have hpure : ∀ w ∈ subNeighbors G S₀ u₁, b ∉ L₀ w := fun w hw hbL ↦ by
    have hbLw : b ∈ ({a, c} : Finset (Fin 3)) := hAll w hw ▸ colorUpdate_subset G v c L w hbL
    exact (Finset.mem_insert.mp hbLw).elim (fun h ↦ hab h.symm)
      fun h ↦ hbc (Finset.mem_singleton.mp h)
  have hPureRule : IsPureColorVertex G S₀ L₀ u₁ :=
    (isPureColorVertex_def _ _ _ _).mpr ⟨b, by rw [hL₀u₁]; simp, hpure⟩
  have hR1c := hasSubgraphListColoring_iff_colorUpdate_of_unit_or_pure
    (Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩) (by rw [hL₀u₁]; simp) (Or.inr hpure)
  have hinv₃₀ := (hInv.colorUpdate_erase v c).colorUpdate_erase u₁ b
  rcases card_eq_two_fin3_cases hab hac hbc huniv hu₂2 with hLu₂ | hs
  · have hn₁₂ : ¬ G.Adj u₁ u₂ := fun h ↦ hNoAdjSame u₁ hu₁ u₂ hu₂ h (hLu₁.trans hLu₂.symm)
    have hc₁ : UnitChildOk G S L v a 8 ((S₀.erase u₁).erase u₂)
        (colorUpdate G u₂ b (colorUpdate G u₁ b (colorUpdate G v a L))) := by
      simpa using case3_erase_u1_u2_branch hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂
        (Or.inl hn₁₂) hab hab hLu₁ hLu₂ [] List.nodup_nil (by simp)
    have hm₃ := case3_drop_erased_one (S' := S₃₀) (L' := L₃₀) (d := c) hv hLv h4
      (Finset.erase_subset _ _) (fun x _ ↦ colorUpdate_subset _ _ _ _ _) hu₁S hvu₁.ne'
      (Finset.notMem_erase u₁ _) (by rw [hLu₁, Finset.card_pair hab])
    have hc₃ : DualChildOk G S L v c 7 S₃₀ L₃₀ (branchingRoot⁻¹ ^ 7) :=
      (dualChildOk_def _ _ _ _ _ _ _ _ _).mpr
        ⟨(childOk_def _ _ _ _ _ _ _ _).mpr ⟨Finset.erase_subset _ _, hR1c, hinv₃₀, hm₃⟩,
          (branchColorSpec_def _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, u₁,
            Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩,
            Or.inr ((safePostRule_def _ _ _ _).mpr (Or.inl hPureRule))⟩)))⟩
    exact case3_mk_three_dual hv hLv huniv branching_sum_8_10_7 branching_sum_8_10_7
      hc₁.toDual
      (case3_u1u2_k2 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hab.symm hab.symm
        (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm]) hw₁₂
        (nbr_u1_ok hn₁₂ hw₁ hw₁2 haw₁) (nbr_u1_ok hn₁₂ hw₂ hw₂2 haw₂)).toDual
      hc₃
  · rcases pair_ac_or_bc_elim hac hbc hs with ⟨e, he_ab, hce, hLu₂'⟩
    have hL₀u₂ : L₀ u₂ = {e} := colorUpdate_pair_left hvu₂ hce hLu₂'
    have hL₃₀u₂ : L₃₀ u₂ = {e} := by
      rcases he_ab with hea | heb
      · rw [hea] at hL₀u₂ ⊢; by_cases hadj : G.Adj u₁ u₂
        · dsimp only [L₃₀]; rw [colorUpdate_of_adj hadj, hL₀u₂, Finset.sdiff_singleton_eq_erase,
            Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hab.symm)]
        · dsimp only [L₃₀]; rw [colorUpdate_of_not_adj hadj, hL₀u₂]
      · have hn₁₂ : ¬ G.Adj u₁ u₂ := fun hadj ↦ by
          have h1 := hAll u₂ (mem_subNeighbors.mpr ⟨Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩, hadj⟩)
          have hb : b ∈ L u₂ := by rw [hLu₂', heb]; simp
          rw [h1] at hb; simp [hab.symm, hbc] at hb
        dsimp only [L₃₀]; rw [colorUpdate_of_not_adj hn₁₂, hL₀u₂]
    have hR1u₂ := colorUpdate_erase_unit (G := G)
      (Finset.mem_erase.mpr ⟨hu₁₂.symm, Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩⟩) hL₃₀u₂
    let S₃ := S₃₀.erase u₂; let L₃ := colorUpdate G u₂ e L₃₀
    have hsub₃ : S₃ ⊆ S₀ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hm₃ := case3_drop_erased_pair (S' := S₃) (L' := L₃) (d := c) hv hLv h4 hsub₃
      (fun x _ ↦ (colorUpdate_subset _ _ _ _ _).trans (colorUpdate_subset _ _ _ _ _))
      hu₁S hu₂S hvu₁.ne' hvu₂.ne' hu₁₂
      (fun h ↦ Finset.notMem_erase u₁ _ (Finset.erase_subset _ _ h))
      (Finset.notMem_erase u₂ _) (by rw [hLu₁, Finset.card_pair hab]) hu₂2.ge
    have hm_u₁ : IsMonotoneErase G S₀ L₀ u₁ :=
      (isMonotoneErase_def _ _ _ _).mpr ⟨Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩,
        Or.inr (Or.inr ⟨by rw [hL₀u₁, Finset.card_pair hab], hPureRule⟩)⟩
    have hm_u₂ : IsMonotoneErase G S₀ L₀ u₂ :=
      (isMonotoneErase_def _ _ _ _).mpr ⟨Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩,
        Or.inl (by rw [hL₀u₂, Finset.card_singleton])⟩
    have hu₁_notN3 : u₁ ∉ subListSizeNeighbors G S L 3 v := fun h ↦ by
      have := (mem_subListSizeNeighbors.mp h).2; rw [hLu₁, Finset.card_pair hab] at this; omega
    have hu₂_notN3 : u₂ ∉ subListSizeNeighbors G S L 3 v := fun h ↦ by
      have := (mem_subListSizeNeighbors.mp h).2; omega
    have hc₃ : DualChildOk G S L v c 8 S₃ L₃ (branchingRoot⁻¹ ^ 8) :=
      (dualChildOk_def _ _ _ _ _ _ _ _ _).mpr
        ⟨(childOk_def _ _ _ _ _ _ _ _).mpr ⟨hsub₃, hR1c.trans hR1u₂.1, hR1u₂.2.1 hinv₃₀, hm₃⟩,
          (branchColorSpec_def _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, u₁, u₂, hu₁₂,
            hu₁_notN3, hu₂_notN3, by rw [hLu₁, Finset.card_pair hab], hu₂2.ge, hm_u₁, hm_u₂⟩)))⟩
    exact case3_mk_three_dual hv hLv huniv (by linarith [branching_sum_9_8_7])
      (by linarith [branching_sum_9_8_7])
      (case3_u1_k0 hv hLv h4 hInv hu₁S hvu₁ hab hLu₁).toDual
      (case3_u1_k2 hv hLv h4 hInv hu₁S hvu₁ hab.symm (by rw [hLu₁, Finset.pair_comm])
        hw₁₂ hw₁ hw₁2 haw₁ hw₂ hw₂2 haw₂).toDual
      hc₃

end WithPair

end WithCase3

/-- **Case 3 Subcase 2**: if no size-`≤ 2` neighbor of `v` has a size-`3` neighbor other than `v`,
and both `u₁, u₂` have induced degree at most `2` in `S`, then `Case3BranchRes G S L v` holds
with drops `≥ 8` in every surviving branch. -/
theorem case3_subcase2 {v u₁ u₂ : V} (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hLv : (L v).card = 3) (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hInv : HasSubgraphRelaxedCondition G S L) (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v)
    (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v) (hu₁₂ : u₁ ≠ u₂)
    (hNoThree : ∀ u ∈ subListLeTwoNeighbors G S L v,
      ∀ u' ∈ subListSizeNeighbors G S L 3 u, u' = v)
    (hdeg₁ : (subNeighbors G S u₁).card ≤ 2) (hdeg₂ : (subNeighbors G S u₂).card ≤ 2) :
    Case3BranchRes G S L v := by
  classical
  let one := case3_subcase2_one_color hv hLv h4 hInv hL2 hu₁ hu₂ hu₁₂ hNoThree hdeg₁ hdeg₂
  obtain ⟨c₀, w₀, hl₀, h8₀, hw₀, hok₀, hiff₀, hs₀⟩ := one 0
  obtain ⟨c₁, w₁, hl₁, h8₁, hw₁, hok₁, hiff₁, hs₁⟩ := one 1
  obtain ⟨c₂, w₂, hl₂, h8₂, hw₂, hok₂, hiff₂, hs₂⟩ := one 2
  have hsum_le : ∀ {ys : List (ℕ × Finset V × (V → Finset (Fin 3)))},
      ys.length ≤ 1 → (∀ c ∈ ys, c.1 = 8) →
      (ys.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ branchingRoot⁻¹ ^ 8 := fun {ys} hl h8 ↦ by
    cases ys with
    | nil => simp only [List.map_nil, List.sum_nil]; positivity
    | cons hd tl =>
      have htl : tl = [] :=
        List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst htl; simp [h8 hd List.mem_cons_self]
  rw [case3BranchRes_def]
  refine ⟨⟨c₀ ++ c₁ ++ c₂, by simp only [List.length_append]; omega, by
      simp only [List.map_append, List.sum_append]
      linarith [hsum_le hl₀ h8₀, hsum_le hl₁ h8₁, hsum_le hl₂ h8₂, branching_sum_8_8_8],
    fun t ht ↦ by
      simp only [List.mem_append] at ht
      rcases ht with (h | h) | h <;> [exact hok₀ t h; exact hok₁ t h; exact hok₂ t h],
    ?_⟩, ?_⟩
  · rw [case3_split_three_colors hv hLv (a := 0) (b := 1) (c := 2)
        (fun d ↦ by fin_cases d <;> decide), hiff₀, hiff₁, hiff₂]
    simp only [List.mem_append, or_assoc]
    exact ⟨by rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩) <;>
        [exact ⟨t, Or.inl ht, h⟩; exact ⟨t, Or.inr (Or.inl ht), h⟩;
         exact ⟨t, Or.inr (Or.inr ht), h⟩],
      by rintro ⟨t, (ht | ht | ht), h⟩ <;>
        [exact Or.inl ⟨t, ht, h⟩; exact Or.inr (Or.inl ⟨t, ht, h⟩);
         exact Or.inr (Or.inr ⟨t, ht, h⟩)]⟩
  · exact (postBranchRes_def _ _ _ _).mpr ⟨w₀, w₁, w₂,
      by linarith [hw₀, hw₁, hw₂, branching_sum_8_8_8], hs₀, hs₁, hs₂⟩

/-- **Case 3 Subcases 3–12**: if no size-`≤ 2` neighbor of `v` has a size-`3` neighbor other than
`v`, and `u₁` has induced degree at least `3` in `S`, then `Case3BranchRes G S L v` holds. -/
theorem case3_subcases3_to_12 {v u₁ u₂ : V} (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hLv : (L v).card = 3) (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hInv : HasSubgraphRelaxedCondition G S L) (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v)
    (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v) (hu₁₂ : u₁ ≠ u₂)
    (hNoThree : ∀ u ∈ subListLeTwoNeighbors G S L v,
      ∀ u' ∈ subListSizeNeighbors G S L 3 u, u' = v)
    (hdeg3 : 3 ≤ (subNeighbors G S u₁).card) : Case3BranchRes G S L v := by
  classical
  by_cases hAdjSame : ∃ x ∈ subListLeTwoNeighbors G S L v,
      ∃ y ∈ subListLeTwoNeighbors G S L v, G.Adj x y ∧ L x = L y
  · rcases hAdjSame with ⟨x, hx, y, hy, hxy, hLxy⟩
    exact case3_adj_same_list_one_child_dual hv hLv h4 hInv hL2 hx hy hxy hLxy
  · push Not at hAdjSame
    rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, hu₁le⟩
    obtain ⟨a, b, c, hab, hac, hbc, hLu₁, huniv⟩ :=
      exists_distinct_fin3_of_card_eq_two (le_antisymm hu₁le (hL2 u₁ hu₁S))
    let N'₁ := subNeighbors G (S.erase v) u₁
    have hN'₁_card : 2 ≤ N'₁.card := by
      dsimp only [N'₁]
      rw [subNeighbors_erase, Finset.card_erase_of_mem (mem_subNeighbors.mpr ⟨hv, hvu₁.symm⟩)]
      omega
    have hLw2 : ∀ w ∈ N'₁, (L w).card = 2 :=
      fun w hw ↦ mem_subNeighbors_erase_card_eq_two hL2 hNoThree hu₁ hw
    obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < N'₁.card)
    by_cases hPab : ∃ x ∈ N'₁, L x = {a, b}
    · rcases hPab with ⟨x₁, hx₁, hLx₁⟩
      by_cases hPbc : ∃ x₂ ∈ N'₁, L x₂ = {b, c}
      · rcases hPbc with ⟨x₂, hx₂, hLx₂⟩
        have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
          have ha : a ∈ ({b, c} : Finset (Fin 3)) := hLx₂ ▸ h ▸ hLx₁ ▸ by simp
          exact (Finset.mem_insert.mp ha).elim hab fun hac' ↦ hac (Finset.mem_singleton.mp hac')
        exact case3_groupAB hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁ hL2 hAdjSame
          hx₁ hx₂ hx₁₂ hLx₁ (by rw [hLx₂, Finset.card_pair hbc]) (by rw [hLx₂]; simp)
      · by_cases hPac : ∃ x₂ ∈ N'₁, L x₂ = {a, c}
        · rcases hPac with ⟨x₂, hx₂, hLx₂⟩
          have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
            have hb : b ∈ ({a, c} : Finset (Fin 3)) := hLx₂ ▸ h ▸ hLx₁ ▸ by simp
            exact (Finset.mem_insert.mp hb).elim hab.symm
              fun hbc' ↦ hbc (Finset.mem_singleton.mp hbc')
          exact case3_groupAB hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab.symm hbc hac
            (fun d ↦ by rcases huniv d with rfl | rfl | rfl <;> tauto)
            (by rw [hLu₁, Finset.pair_comm]) hL2 hAdjSame hx₁ hx₂ hx₁₂
            (by rw [hLx₁, Finset.pair_comm]) (by rw [hLx₂, Finset.card_pair hac])
            (by rw [hLx₂]; simp)
        · push Not at hPbc hPac
          have hAll : ∀ w ∈ N'₁, L w = {a, b} := fun w hw ↦ (card_eq_two_fin3_cases hab hac hbc
            huniv (hLw2 w hw)).resolve_right (not_or.mpr ⟨hPac w hw, hPbc w hw⟩)
          exact case3_groupAB hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁ hL2 hAdjSame
            hw₁ hw₂ hw₁₂ (hAll w₁ hw₁) (hLw2 w₂ hw₂) (by rw [hAll w₂ hw₂]; simp)
    · push Not at hPab
      by_cases hPac : ∃ x₁ ∈ N'₁, L x₁ = {a, c}
      · rcases hPac with ⟨x₁, hx₁, hLx₁⟩
        by_cases hPbc : ∃ x₂ ∈ N'₁, L x₂ = {b, c}
        · rcases hPbc with ⟨x₂, hx₂, hLx₂⟩
          exact case3_groupC hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁ hL2 hAdjSame
            hNoThree hx₁ hLx₁ hx₂ hLx₂
        · push Not at hPbc
          have hAll : ∀ w ∈ N'₁, L w = {a, c} := fun w hw ↦ ((card_eq_two_fin3_cases hab hac hbc
            huniv (hLw2 w hw)).resolve_left (hPab w hw)).resolve_right (hPbc w hw)
          exact case3_groupD hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab hac hbc huniv hLu₁ hL2 hAdjSame
            hw₁ hw₂ hw₁₂ hAll
      · push Not at hPac
        have hAll : ∀ w ∈ N'₁, L w = {b, c} := fun w hw ↦ ((card_eq_two_fin3_cases hab hac hbc
          huniv (hLw2 w hw)).resolve_left (hPab w hw)).resolve_left (hPac w hw)
        exact case3_groupD hv hLv h4 hInv hu₁ hu₂ hu₁₂ hab.symm hbc hac
          (fun d ↦ by rcases huniv d with rfl | rfl | rfl <;> tauto)
          (by rw [hLu₁, Finset.pair_comm]) hL2 hAdjSame hw₁ hw₂ hw₁₂ hAll

/-- **Combined Case 3**: if `v ∈ S` has `(L v).card = 3`, every vertex in `S` has list size at
least `2`, `v` has `4` list-size-`3` neighbors in `S`, `HasSubgraphRelaxedCondition G S L`, and
`¬ IsTwinBridgeVertex G S L v`, then `Case3BranchRes G S L v` holds. -/
theorem case3_branch {v : V} (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hInv : HasSubgraphRelaxedCondition G S L) (hNotTwin : ¬ IsTwinBridgeVertex G S L v) :
    Case3BranchRes G S L v := by
  by_cases hHasThree : ∃ u₁ ∈ subListLeTwoNeighbors G S L v,
      ∃ u'₁ ∈ subListSizeNeighbors G S L 3 u₁, u'₁ ≠ v
  · exact case3_subcase1 hv hL2 hLv h4 hInv hNotTwin hHasThree
  · push Not at hHasThree
    have hcard := hInv.two_le_subListLeTwoNeighbors_of_eq_four hv hLv h4
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega :
      1 < (subListLeTwoNeighbors G S L v).card)
    by_cases hdeg1 : 3 ≤ (subNeighbors G S u₁).card
    · exact case3_subcases3_to_12 hv hL2 hLv h4 hInv hu₁ hu₂ hu₁₂ hHasThree hdeg1
    · by_cases hdeg2 : 3 ≤ (subNeighbors G S u₂).card
      · exact case3_subcases3_to_12 hv hL2 hLv h4 hInv hu₂ hu₁ hu₁₂.symm hHasThree hdeg2
      · exact case3_subcase2 hv hL2 hLv h4 hInv hu₁ hu₂ hu₁₂ hHasThree (by omega) (by omega)

end Case3

end Papers.arxiv_2104_06547
