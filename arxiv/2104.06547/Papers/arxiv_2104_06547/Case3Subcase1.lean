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

public import Papers.arxiv_2104_06547.Case3Core

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Case 3 Subcase 1 Branching Analysis for `Fin 3` List Coloring

This module formalizes Subcase 1 of **Case 3** (`v ∈ S` with `(L v).card = 3`, `4` size-`3`
neighbors, `HasSubgraphRelaxedCondition G S L`, `¬ IsTwinBridgeVertex G S L v`, and some size-`≤ 2`
neighbor `u₁` of `v` having a size-`3` neighbor `u'₁ ≠ v`), producing the full `Case3BranchRes`
contract (both the `0`–`3`-child list branching bound and the `PostBranchRes` simplifier
post-reduction budget) under standard Lean axioms.

## Main declarations

- `case3_subcase1_diff_lists`: Case 3 Subcase 1 when two size-`≤ 2` neighbors of `v` carry
  distinct lists (`L u₁ ≠ L u₂`), yielding drops `(9, 8, 7)`.
- `case3_subcase1`: Complete Case 3 Subcase 1 dispatch, incorporating the Rule R2/R3 and
  extra-neighbor repairs for the `u'₁ ∈ N(v)` and non-twin-bridge configurations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`), Section 2,
Case 3 Subcase 1 (`main.tex:280--318`).

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` for the formal counterexamples and repairs of
`main.tex:304-305` and `main.tex:312-315` realized in `case3_subcase1`.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section Case3Subcase1

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}

section WithCase3

variable {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
  (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hInv : HasSubgraphRelaxedCondition G S L)
include hv hLv h4 hInv

private lemma case3_subcase1_diff_lists_aux {u₁ u₂ u'₁ : V} {a b c : Fin 3}
    (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v) (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    (hLu₁ : L u₁ = {a, b}) (hLu₂ : L u₂ = {a, c})
    (hu'₁ : u'₁ ∈ subListSizeNeighbors G S L 3 u₁) (hu'₁_ne_v : u'₁ ≠ v) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
  rcases mem_subListSizeNeighbors.mp hu'₁ with ⟨⟨hu'₁S, hu₁u'₁⟩, hLu'₁⟩
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by
    have hb : b ∈ ({a, c} : Finset (Fin 3)) := hLu₂ ▸ h ▸ hLu₁ ▸ by simp
    exact (Finset.mem_insert.mp hb).elim (fun h ↦ hab h.symm)
      fun h ↦ hbc (Finset.mem_singleton.mp h)
  have hu₁_sv : u₁ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩
  have hLu₁' := colorUpdate_pair_right hvu₁ hab hLu₁
  have hR₂ := colorUpdate_erase_unit (G := G) hu₁_sv hLu₁'
  have hsub₂ : (S.erase v).erase u₁ ⊆ S.erase v := Finset.erase_subset _ _
  have hm₂ := case3_drop_u'₁_and_erased (S' := (S.erase v).erase u₁)
    (L' := colorUpdate G u₁ a (colorUpdate G v b L)) (d := b) (e := a) (W := {u₁}) hv hLv h4
    (hsub₂.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub₂ h))
    (fun x _ ↦ colorUpdate_subset _ _ _ _ _) hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v hab.symm
    (fun _ _ ↦ Finset.Subset.rfl) (Finset.singleton_subset_iff.mpr hu₁S)
    (Finset.notMem_singleton.mpr hvu₁.ne) (Finset.notMem_singleton.mpr hu₁u'₁.ne')
    (fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx, extraDropCond_def]
      exact Or.inl ⟨Finset.notMem_erase u₁ _, by rw [hLu₁, Finset.card_pair hab]⟩)
  rw [Finset.card_singleton] at hm₂
  have hb_unit : UnitChildOk G S L v b 8 ((S.erase v).erase u₁)
      (colorUpdate G u₁ a (colorUpdate G v b L)) :=
    (unitChildOk_def _ _ _ _ _ _ _ _).mpr
      ⟨(childOk_def _ _ _ _ _ _ _ _).mpr
          ⟨hsub₂, hR₂.1, hR₂.2.1 (hInv.colorUpdate_erase v b), by simpa using hm₂⟩,
        UnitReducesTo.unit_head hu₁_sv hLu₁' (UnitReducesTo.refl _ _ _)⟩
  exact case3_mk_three_unit hv hLv huniv branching_sum_9_8_7
    (case3_subcase1_u'₁_pair0 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inr hbc) hab hac
      hLu₁ hLu₂ hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v)
    hb_unit
    (case3_u1_k0 hv hLv h4 hInv hu₂S hvu₂ hac.symm (by rw [hLu₂, Finset.pair_comm]))

private lemma case3_subcase1_with_w_or {u₁ u₂ u'₁ w : V} {a b c : Fin 3}
    (hL2 : ∀ z ∈ S, 2 ≤ (L z).card) (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v)
    (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v) (hu₁₂ : u₁ ≠ u₂) (hnadj : ¬ G.Adj u₁ u₂)
    (hab : a ≠ b) (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) (hLu₁ : L u₁ = {a, b})
    (hLu₂ : L u₂ = {a, b}) (hu'₁ : u'₁ ∈ subListSizeNeighbors G S L 3 u₁) (hu'₁_ne_v : u'₁ ≠ v)
    (hwS : w ∈ S) (hw_ne_v : w ≠ v) (hw_ne_u'₁ : w ≠ u'₁) (hw_adj : G.Adj u₁ w ∨ G.Adj u₂ w) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
  rcases mem_subListSizeNeighbors.mp hu'₁ with ⟨⟨hu'₁S, hu₁u'₁⟩, hLu'₁⟩
  have hw_not : w ≠ u₁ ∧ w ≠ u₂ := hw_adj.elim
    (fun h ↦ ⟨h.ne', fun heq ↦ hnadj (heq ▸ h)⟩)
    (fun h ↦ ⟨fun heq ↦ hnadj (heq ▸ h).symm, h.ne'⟩)
  have w_c : ∀ {a' b' : Fin 3}, a' ≠ b' → (∀ d : Fin 3, d = a' ∨ d = b' ∨ d = c) →
      L u₁ = {a', b'} → L u₂ = {a', b'} → b' ∈ L w →
      UnitChildOk G S L v a' 10 (((S.erase v).erase u₁).erase u₂)
        (colorUpdate G u₂ b' (colorUpdate G u₁ b' (colorUpdate G v a' L))) := by
    intro a' b' hab' huniv' hLu₁' hLu₂' hbw
    let S₁ := ((S.erase v).erase u₁).erase u₂
    let L₁ := colorUpdate G u₂ b' (colorUpdate G u₁ b' (colorUpdate G v a' L))
    have hwS₁ : w ∈ S₁ := Finset.mem_erase.mpr ⟨hw_not.2, Finset.mem_erase.mpr
      ⟨hw_not.1, Finset.mem_erase.mpr ⟨hw_ne_v, hwS⟩⟩⟩
    have hw_erase_le : (L₁ w).card + 1 ≤ (L w).card := by
      have hsub : L₁ w ⊆ (L w).erase b' := fun d hd ↦ Finset.mem_erase.mpr
        ⟨hw_adj.elim (fun h ↦ (mem_colorUpdate.mp (colorUpdate_subset _ _ _ _ _ hd)).2 h)
          (fun h ↦ (mem_colorUpdate.mp hd).2 h), colorUpdate_subset _ _ _ _ _
          (colorUpdate_subset _ _ _ _ _ (colorUpdate_subset _ _ _ _ _ hd))⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hbw] at hle
      have := hL2 w hwS; omega
    have hw_extra : ExtraDropCond G S S₁ L L₁ v w := by
      have hLw3 : (L w).card ≤ 3 := by simpa using (L w).card_le_univ
      rw [extraDropCond_def]
      refine Or.inr ⟨hwS₁, ?_⟩; by_cases hw3 : (L w).card = 3
      · refine Or.inr ⟨hw3, ?_⟩; by_cases hwN : G.Adj v w
        · refine Or.inl ⟨mem_subListSizeNeighbors.mpr ⟨⟨hwS, hwN⟩, hw3⟩, ?_⟩
          have hsub : L₁ w ⊆ ({c} : Finset (Fin 3)) := fun d hd ↦ by
            have hd1 := colorUpdate_subset _ _ _ _ _ hd
            rcases huniv' d with rfl | rfl | rfl
            · exact absurd rfl ((mem_colorUpdate.mp (colorUpdate_subset _ _ _ _ _ hd1)).2 hwN)
            · exact absurd rfl (hw_adj.elim (fun h ↦ (mem_colorUpdate.mp hd1).2 h)
                (fun h ↦ (mem_colorUpdate.mp hd).2 h))
            · exact Finset.mem_singleton.mpr rfl
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        · exact Or.inr ⟨fun h ↦ hwN (mem_subListSizeNeighbors.mp h).1.2, by omega⟩
      · exact Or.inl ⟨by have := hL2 w hwS; omega, by omega⟩
    simpa using case3_subcase1_u'₁_pair_branch hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂
      (Or.inl hnadj) hab' hab' hLu₁' hLu₂' hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v {w}
      (Finset.singleton_subset_iff.mpr hwS) (Finset.notMem_singleton.mpr hw_ne_v.symm)
      (Finset.notMem_singleton.mpr hw_ne_u'₁.symm) (Finset.notMem_singleton.mpr hw_not.1.symm)
      (Finset.notMem_singleton.mpr hw_not.2.symm)
      fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hw_extra
  rcases mem_or_mem_of_two_le_card_fin3 (hL2 w hwS) hab with haw | hbw
  · exact case3_mk_three_unit hv hLv huniv branching_sum_9_10_6
      (case3_subcase1_u'₁_pair0 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hnadj) hab hab
        hLu₁ hLu₂ hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v)
      (w_c hab.symm (fun d ↦ by rcases huniv d with rfl | rfl | rfl <;> tauto)
        (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm]) haw)
      (case3_trivial_branch hv hLv h4 hInv c)
  · exact case3_mk_three_unit hv hLv huniv (by linarith [branching_sum_9_10_6])
      (w_c hab huniv hLu₁ hLu₂ hbw)
      (case3_subcase1_u'₁_pair0 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hnadj) hab.symm
        hab.symm (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm]) hu₁u'₁ hu'₁S
        hLu'₁ hu'₁_ne_v)
      (case3_trivial_branch hv hLv h4 hInv c)

private lemma case3_subcase1_c_r2_r3_aux {u₁ u₂ u'₁ : V} {a b c : Fin 3}
    (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v) (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v)
    (hu₁₂ : u₁ ≠ u₂) (hnadj : ¬ G.Adj u₁ u₂) (hab : a ≠ b)
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) (hLu₁ : L u₁ = {a, b}) (hLu₂ : L u₂ = {a, b})
    (hu'₁ : u'₁ ∈ subListSizeNeighbors G S L 3 u₁) (hu'₁_ne_v : u'₁ ≠ v)
    (hSafe : IsLowDegLeTwoRule G (by classical exact S.erase v) (colorUpdate G v c L) u₂ ∨
      IsDegOneHighSlackRule G (by classical exact S.erase v) (colorUpdate G v c L) u₂) :
    Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, _⟩
  rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
  rcases mem_subListSizeNeighbors.mp hu'₁ with ⟨⟨hu'₁S, _⟩, hLu'₁⟩
  have hm₃ := case3_drop_erased_one (S' := (S.erase v).erase u₂) (L' := colorUpdate G v c L)
    hv hLv h4 (Finset.erase_subset _ _) (fun _ _ ↦ Finset.Subset.rfl) hu₂S hvu₂.ne'
    (Finset.notMem_erase u₂ _) (by rw [hLu₂, Finset.card_pair hab])
  have hR3c : (HasSubgraphListColoring G (S.erase v) (colorUpdate G v c L) ↔
        HasSubgraphListColoring G ((S.erase v).erase u₂) (colorUpdate G v c L)) ∧
      (HasSubgraphRelaxedCondition G (S.erase v) (colorUpdate G v c L) →
        HasSubgraphRelaxedCondition G ((S.erase v).erase u₂) (colorUpdate G v c L)) := by
    rw [isLowDegLeTwoRule_def, isDegOneHighSlackRule_def] at hSafe
    exact hSafe.elim (fun ⟨hL, hdeg, hN2⟩ ↦ erase_of_subNeighbors_le_one_and_le_two hL hdeg hN2)
      fun ⟨hL, _, hNu, hslack⟩ ↦ erase_of_subNeighbors_eq_singleton_high_slack hL hNu hslack
  have hSafePost : SafePostRule G (S.erase v) (colorUpdate G v c L) u₂ :=
    (safePostRule_def _ _ _ _).mpr
      (hSafe.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inr (Or.inr (Or.inl h)))
  have hc_dual : DualChildOk G S L v c 7 ((S.erase v).erase u₂) (colorUpdate G v c L)
      (branchingRoot⁻¹ ^ 7) :=
    (dualChildOk_def _ _ _ _ _ _ _ _ _).mpr
      ⟨(childOk_def _ _ _ _ _ _ _ _).mpr
          ⟨Finset.erase_subset _ _, hR3c.1, hR3c.2 (hInv.colorUpdate_erase v c), hm₃⟩,
        (branchColorSpec_def _ _ _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, u₂, Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩,
            Or.inr hSafePost⟩)))⟩
  exact case3_mk_three_dual hv hLv huniv branching_sum_9_9_7 branching_sum_9_9_7
    (case3_subcase1_u'₁_pair0 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hnadj) hab hab
      hLu₁ hLu₂ (mem_subListSizeNeighbors.mp hu'₁).1.2 hu'₁S hLu'₁ hu'₁_ne_v).toDual
    (case3_subcase1_u'₁_pair0 hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hnadj) hab.symm
      hab.symm (by rw [hLu₁, Finset.pair_comm]) (by rw [hLu₂, Finset.pair_comm])
      (mem_subListSizeNeighbors.mp hu'₁).1.2 hu'₁S hLu'₁ hu'₁_ne_v).toDual
    hc_dual

private lemma case3_subcase1_triple_branch {u₁ u₂ u₃ u'₁ : V} {d e : Fin 3} (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hu₃S : u₃ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hvu₃ : G.Adj v u₃)
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) (hn₁₂ : ¬ G.Adj u₁ u₂)
    (hn₁₃ : ¬ G.Adj u₁ u₃) (hn₂₃ : ¬ G.Adj u₂ u₃) (hne : d ≠ e) (hLu₁ : L u₁ = {d, e})
    (hLu₂ : L u₂ = {d, e}) (hLu₃ : L u₃ = {d, e}) (hu₁u'₁ : G.Adj u₁ u'₁) (hu'₁S : u'₁ ∈ S)
    (hLu'₁ : (L u'₁).card = 3) (hu'₁_ne_v : u'₁ ≠ v) :
    UnitChildOk G S L v d 10 (by classical exact (((S.erase v).erase u₁).erase u₂).erase u₃)
      (colorUpdate G u₃ e (colorUpdate G u₂ e (colorUpdate G u₁ e (colorUpdate G v d L)))) := by
  classical
  let S' := (((S.erase v).erase u₁).erase u₂).erase u₃
  let L' := colorUpdate G u₃ e (colorUpdate G u₂ e (colorUpdate G u₁ e (colorUpdate G v d L)))
  obtain ⟨hsub₁₂, hcol₁₂, hinv₁₂, hL₁₂_u₁, hL₁₂_v, hnot₁₂, hunit₁₂⟩ :=
    case3_erase_two_after_v hu₁S hu₂S hvu₁ hvu₂ hu₁₂ (Or.inl hn₁₂) hne hne hLu₁ hLu₂
  have hL₁₂u₃ : colorUpdate G u₂ e (colorUpdate G u₁ e (colorUpdate G v d L)) u₃ = {e} := by
    rw [colorUpdate_of_not_adj hn₂₃, colorUpdate_of_not_adj hn₁₃,
      colorUpdate_pair_left hvu₃ hne hLu₃]
  have hu₃_sv12 : u₃ ∈ ((S.erase v).erase u₁).erase u₂ :=
    Finset.mem_erase.mpr ⟨hu₂₃.symm, Finset.mem_erase.mpr ⟨hu₁₃.symm,
      Finset.mem_erase.mpr ⟨hvu₃.ne', hu₃S⟩⟩⟩
  have hR₃ := colorUpdate_erase_unit (G := G) hu₃_sv12 hL₁₂u₃
  have hsub : S' ⊆ S.erase v := (Finset.erase_subset _ _).trans hsub₁₂
  have hu'₁_ne_u₂ : u'₁ ≠ u₂ := fun h ↦ by rw [h, hLu₂, Finset.card_pair hne] at hLu'₁; omega
  have hu'₁_ne_u₃ : u'₁ ≠ u₃ := fun h ↦ by rw [h, hLu₃, Finset.card_pair hne] at hLu'₁; omega
  have hWS : ({u₁, u₂, u₃} : Finset V) ⊆ S := by
    simp [Finset.insert_subset_iff, hu₁S, hu₂S, hu₃S]
  have hm := case3_drop_u'₁_and_erased (S' := S') (L' := L') (d := d) hv hLv h4
    (hsub.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub h))
    (fun x hx ↦ (colorUpdate_subset _ _ _ _ _).trans (hL₁₂_v x (Finset.erase_subset _ _ hx)))
    hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v hne
    (fun y hy ↦ (colorUpdate_subset _ _ _ _ _).trans (hL₁₂_u₁ y (Finset.erase_subset _ _ hy)))
    ({u₁, u₂, u₃} : Finset V) hWS (by simp [hvu₁.ne, hvu₂.ne, hvu₃.ne])
    (by simp [hu₁u'₁.ne', hu'₁_ne_u₂, hu'₁_ne_u₃])
    fun x hx ↦ by
      rw [extraDropCond_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]
        exact Or.inl
          ⟨fun h' ↦ hnot₁₂.1 (Finset.erase_subset _ _ h'), by rw [hLu₁, Finset.card_pair hne]⟩
      · rw [h]
        exact Or.inl
          ⟨fun h' ↦ hnot₁₂.2 (Finset.erase_subset _ _ h'), by rw [hLu₂, Finset.card_pair hne]⟩
      · rw [h]
        exact Or.inl ⟨Finset.notMem_erase u₃ _, by rw [hLu₃, Finset.card_pair hne]⟩
  rw [Finset.card_insert_of_notMem (by simp [hu₁₂, hu₁₃]), Finset.card_pair hu₂₃] at hm
  rw [unitChildOk_def, childOk_def]
  exact ⟨⟨hsub, hcol₁₂.trans hR₃.1, hR₃.2.1 (hinv₁₂ hInv), by simpa using hm⟩,
    hunit₁₂.trans (UnitReducesTo.unit_head hu₃_sv12 hL₁₂u₃ (UnitReducesTo.refl _ _ _))⟩

end WithCase3

/-- **Case 3 Subcase 1 (distinct size-2 lists)**: if `u₁, u₂` are size-`2` neighbors of `v` with
`L u₁ ≠ L u₂` and `u₁` has a size-`3` neighbor `u'₁ ≠ v`, then Case 3 produces `Case3BranchRes`
with drops `(9, 8, 7)`. -/
theorem case3_subcase1_diff_lists {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v u₁ u₂ u'₁ : V} (hv : v ∈ S)
    (hL2 : ∀ z ∈ S, 2 ≤ (L z).card) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hInv : HasSubgraphRelaxedCondition G S L) (hu₁ : u₁ ∈ subListLeTwoNeighbors G S L v)
    (hu₂ : u₂ ∈ subListLeTwoNeighbors G S L v) (hdiff : L u₁ ≠ L u₂)
    (hu'₁ : u'₁ ∈ subListSizeNeighbors G S L 3 u₁) (hu'₁_ne_v : u'₁ ≠ v) :
    Case3BranchRes G S L v := by
  have hu₁2 : (L u₁).card = 2 := le_antisymm (mem_subListLeTwoNeighbors.mp hu₁).2
    (hL2 u₁ (mem_subListLeTwoNeighbors.mp hu₁).1.1)
  have hu₂2 : (L u₂).card = 2 := le_antisymm (mem_subListLeTwoNeighbors.mp hu₂).2
    (hL2 u₂ (mem_subListLeTwoNeighbors.mp hu₂).1.1)
  obtain ⟨a, b, c, hab, hac, hbc, hLu₁, huniv⟩ := exists_distinct_fin3_of_card_eq_two hu₁2
  rcases card_eq_two_fin3_cases hab hac hbc huniv hu₂2 with h | h | h
  · exact absurd (hLu₁.trans h.symm) hdiff
  · exact case3_subcase1_diff_lists_aux hv hLv h4 hInv hu₁ hu₂ hab hac hbc huniv hLu₁ h hu'₁
      hu'₁_ne_v
  · exact case3_subcase1_diff_lists_aux hv hLv h4 hInv hu₁ hu₂ hab.symm hbc hac
      (fun d ↦ by rcases huniv d with rfl | rfl | rfl <;> tauto)
      (by rw [hLu₁, Finset.pair_comm]) h hu'₁ hu'₁_ne_v

/-- **Case 3 Subcase 1**: if `v ∈ S` has `(L v).card = 3`, `4` size-`3` neighbors,
`HasSubgraphRelaxedCondition G S L`, `¬ IsTwinBridgeVertex G S L v`, and some size-`≤ 2` neighbor
`u₁` of `v` has a size-`3` neighbor `u'₁ ≠ v`, then `Case3BranchRes G S L v` holds. -/
theorem case3_subcase1 {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) (hL2 : ∀ z ∈ S, 2 ≤ (L z).card)
    (hLv : (L v).card = 3) (h4 : (subListSizeNeighbors G S L 3 v).card = 4)
    (hInv : HasSubgraphRelaxedCondition G S L) (hNotTwin : ¬ IsTwinBridgeVertex G S L v)
    (hHasThree : ∃ u₁ ∈ subListLeTwoNeighbors G S L v,
      ∃ u'₁ ∈ subListSizeNeighbors G S L 3 u₁, u'₁ ≠ v) :
    Case3BranchRes G S L v := by
  classical
  rcases hHasThree with ⟨u₁, hu₁, u'₁, hu'₁, hu'₁_ne_v⟩
  by_cases hdiff : ∃ u₂ ∈ subListLeTwoNeighbors G S L v, L u₁ ≠ L u₂
  · rcases hdiff with ⟨u₂, hu₂, hne⟩
    exact case3_subcase1_diff_lists hv hL2 hLv h4 hInv hu₁ hu₂ hne hu'₁ hu'₁_ne_v
  · push Not at hdiff
    by_cases hadjP : ∃ x ∈ subListLeTwoNeighbors G S L v,
        ∃ y ∈ subListLeTwoNeighbors G S L v, G.Adj x y
    · rcases hadjP with ⟨x, hx, y, hy, hxy⟩
      exact case3_adj_same_list_one_child_dual hv hLv h4 hInv hL2 hx hy hxy
        ((hdiff x hx).symm.trans (hdiff y hy))
    · push Not at hadjP
      rcases mem_subListLeTwoNeighbors.mp hu₁ with ⟨⟨hu₁S, hvu₁⟩, hu₁le⟩
      rcases mem_subListSizeNeighbors.mp hu'₁ with ⟨⟨hu'₁S, hu₁u'₁⟩, hLu'₁⟩
      obtain ⟨a, b, c, hab, hac, hbc, hLu₁, huniv⟩ :=
        exists_distinct_fin3_of_card_eq_two (le_antisymm hu₁le (hL2 u₁ hu₁S))
      have hcardN2 := hInv.two_le_subListLeTwoNeighbors_of_eq_four hv hLv h4
      by_cases h3 : 3 ≤ (subListLeTwoNeighbors G S L v).card
      · obtain ⟨u₂, hu₂', u₃, hu₃', hu₂₃⟩ := Finset.one_lt_card.mp (by
          rw [Finset.card_erase_of_mem hu₁]; omega :
            1 < ((subListLeTwoNeighbors G S L v).erase u₁).card)
        have hu₂ := Finset.mem_of_mem_erase hu₂'; have hu₃ := Finset.mem_of_mem_erase hu₃'
        rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
        rcases mem_subListLeTwoNeighbors.mp hu₃ with ⟨⟨hu₃S, hvu₃⟩, _⟩
        have h₁₂ := (Finset.mem_erase.mp hu₂').1.symm
        have h₁₃ := (Finset.mem_erase.mp hu₃').1.symm
        exact case3_mk_three_unit hv hLv huniv branching_sum_10_10_6
          (case3_subcase1_triple_branch hv hLv h4 hInv hu₁S hu₂S hu₃S hvu₁ hvu₂ hvu₃ h₁₂ h₁₃
            hu₂₃ (hadjP u₁ hu₁ u₂ hu₂) (hadjP u₁ hu₁ u₃ hu₃) (hadjP u₂ hu₂ u₃ hu₃) hab hLu₁
            ((hdiff u₂ hu₂).symm.trans hLu₁) ((hdiff u₃ hu₃).symm.trans hLu₁) hu₁u'₁ hu'₁S
            hLu'₁ hu'₁_ne_v)
          (case3_subcase1_triple_branch hv hLv h4 hInv hu₁S hu₂S hu₃S hvu₁ hvu₂ hvu₃ h₁₂ h₁₃
            hu₂₃ (hadjP u₁ hu₁ u₂ hu₂) (hadjP u₁ hu₁ u₃ hu₃) (hadjP u₂ hu₂ u₃ hu₃) hab.symm
            (by rw [hLu₁, Finset.pair_comm]) (by rw [(hdiff u₂ hu₂).symm.trans hLu₁,
              Finset.pair_comm]) (by rw [(hdiff u₃ hu₃).symm.trans hLu₁, Finset.pair_comm])
            hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v)
          (case3_trivial_branch hv hLv h4 hInv c)
      · have hcard2 : (subListLeTwoNeighbors G S L v).card = 2 := by omega
        obtain ⟨u₂, hu₂'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₁]; omega :
          0 < ((subListLeTwoNeighbors G S L v).erase u₁).card)
        have hu₂ := Finset.mem_of_mem_erase hu₂'; have hu₁₂ := (Finset.mem_erase.mp hu₂').1.symm
        rcases mem_subListLeTwoNeighbors.mp hu₂ with ⟨⟨hu₂S, hvu₂⟩, _⟩
        have hLu₂ := (hdiff u₂ hu₂).symm.trans hLu₁
        have hn₁₂ : ¬ G.Adj u₁ u₂ := hadjP u₁ hu₁ u₂ hu₂
        let L₃ := colorUpdate G v c L
        have hL₃u₂ : (L₃ u₂).card = 2 := by
          rw [show L₃ u₂ = L u₂ from colorUpdate_of_notMem (hLu₂ ▸ by simp [hac.symm, hbc.symm]),
            hLu₂, Finset.card_pair hab]
        have c_deg1 : (subNeighbors G (S.erase v) u₂).card ≤ 1 →
            (∀ z ∈ subNeighbors G (S.erase v) u₂, (L₃ z).card ≤ 2) → Case3BranchRes G S L v :=
          fun hdeg hN2 ↦ case3_subcase1_c_r2_r3_aux hv hLv h4 hInv hu₁ hu₂ hu₁₂ hn₁₂ hab huniv
            hLu₁ hLu₂ hu'₁ hu'₁_ne_v
            (Or.inl ((isLowDegLeTwoRule_def _ _ _ _).mpr ⟨hL₃u₂.ge, hdeg, hN2⟩))
        by_cases hvu'₁ : G.Adj v u'₁
        · by_cases hwex : ∃ w ∈ subNeighbors G S u₂, w ≠ v ∧ w ≠ u'₁
          · rcases hwex with ⟨w, hw, hwv, hwu'₁⟩
            exact case3_subcase1_with_w_or hv hLv h4 hInv hL2 hu₁ hu₂ hu₁₂ hn₁₂ hab huniv hLu₁
              hLu₂ hu'₁ hu'₁_ne_v (mem_subNeighbors.mp hw).1 hwv hwu'₁
              (Or.inr (mem_subNeighbors.mp hw).2)
          · push Not at hwex
            exact c_deg1 ((Finset.card_le_card fun z hz ↦ by
                rw [subNeighbors_erase] at hz; exact Finset.mem_singleton.mpr
                  (hwex z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1)).trans
                (by rw [Finset.card_singleton]))
              fun z hz ↦ by
                rw [subNeighbors_erase] at hz
                rw [hwex z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1]
                exact (card_colorUpdate_of_adj_of_card_eq_three hvu'₁ c hLu'₁).le
        · by_cases hwex : ∃ w ∈ subNeighbors G S u₁ ∪ subNeighbors G S u₂, w ≠ v ∧ w ≠ u'₁
          · rcases hwex with ⟨w, hw, hwv, hwu'₁⟩
            exact case3_subcase1_with_w_or hv hLv h4 hInv hL2 hu₁ hu₂ hu₁₂ hn₁₂ hab huniv hLu₁
              hLu₂ hu'₁ hu'₁_ne_v ((Finset.mem_union.mp hw).elim
                (fun h ↦ (mem_subNeighbors.mp h).1) fun h ↦ (mem_subNeighbors.mp h).1)
              hwv hwu'₁ ((Finset.mem_union.mp hw).elim (fun h ↦ Or.inl (mem_subNeighbors.mp h).2)
                fun h ↦ Or.inr (mem_subNeighbors.mp h).2)
          · push Not at hwex
            have hNu₁_iff : ∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = u'₁ := fun w ↦
              ⟨fun hw ↦ if h : w = v then Or.inl h else
                  Or.inr (hwex w (Finset.mem_union_left _ hw) h),
                fun hw ↦ hw.elim (fun h ↦ h ▸ mem_subNeighbors.mpr ⟨hv, hvu₁.symm⟩)
                  fun h ↦ h ▸ mem_subNeighbors.mpr ⟨hu'₁S, hu₁u'₁⟩⟩
            by_cases hu₂u'₁ : G.Adj u₂ u'₁
            · have hNu₂_iff : ∀ w, w ∈ subNeighbors G S u₂ ↔ w = v ∨ w = u'₁ := fun w ↦
                ⟨fun hw ↦ if h : w = v then Or.inl h else
                    Or.inr (hwex w (Finset.mem_union_right _ hw) h),
                  fun hw ↦ hw.elim (fun h ↦ h ▸ mem_subNeighbors.mpr ⟨hv, hvu₂.symm⟩)
                    fun h ↦ h ▸ mem_subNeighbors.mpr ⟨hu'₁S, hu₂u'₁⟩⟩
              by_cases hslack : 7 ≤ (subNeighbors G S u'₁).card ∨
                  4 ≤ (subListLeTwoNeighbors G S L u'₁).card
              · have hNu₂' : subNeighbors G (S.erase v) u₂ = {u'₁} := by
                  ext z; simp only [subNeighbors_erase, Finset.mem_erase, Finset.mem_singleton,
                    hNu₂_iff]
                  exact ⟨fun ⟨hzv, h⟩ ↦ h.resolve_left hzv,
                    fun h ↦ by rw [h]; exact ⟨hu'₁_ne_v, Or.inr rfl⟩⟩
                have hslack' : 7 ≤ (subNeighbors G (S.erase v) u'₁).card ∨
                    4 ≤ (subListLeTwoNeighbors G (S.erase v) L₃ u'₁).card := hslack.elim
                  (fun h7 ↦ Or.inl (by rwa [subNeighbors_erase, Finset.erase_eq_of_notMem
                    fun h ↦ hvu'₁ (mem_subNeighbors.mp h).2.symm]))
                  (fun h4' ↦ Or.inr (h4'.trans (Finset.card_le_card fun z hz ↦ by
                    rcases mem_subListLeTwoNeighbors.mp hz with ⟨⟨hzS, hadj⟩, hzle⟩
                    exact mem_subListLeTwoNeighbors.mpr ⟨⟨Finset.mem_erase.mpr
                      ⟨fun h ↦ hvu'₁ (h ▸ hadj.symm), hzS⟩, hadj⟩,
                      (card_colorUpdate_le G v c L z).trans hzle⟩)))
                exact case3_subcase1_c_r2_r3_aux hv hLv h4 hInv hu₁ hu₂ hu₁₂ hn₁₂ hab huniv
                  hLu₁ hLu₂ hu'₁ hu'₁_ne_v
                  (Or.inr ((isDegOneHighSlackRule_def _ _ _ _).mpr
                    ⟨hL₃u₂.ge, u'₁, hNu₂', hslack'⟩))
              · push Not at hslack
                have hN2v_eq : subListLeTwoNeighbors G S L v = {u₁, u₂} :=
                  (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
                    ⟨hu₁, Finset.singleton_subset_iff.mpr hu₂⟩)
                    (by rw [hcard2, Finset.card_pair hu₁₂])).symm
                exact absurd (isTwinBridgeVertex_of_mem hv hLv h4 hcard2 hu₁₂ (fun w ↦ by
                    rw [hN2v_eq]; simp only [Finset.mem_insert, Finset.mem_singleton])
                  (hLu₁.trans hLu₂.symm) (by rw [hLu₁, Finset.card_pair hab]) hu'₁S hu'₁_ne_v
                  hLu'₁ hvu'₁ hNu₁_iff hNu₂_iff (by omega) (by omega)) hNotTwin
            · have hNu₂_empty : subNeighbors G (S.erase v) u₂ = ∅ := by
                ext z; simp only [subNeighbors_erase, Finset.mem_erase, Finset.notMem_empty,
                  iff_false, not_and]; intro hzv hz
                rcases (if h : z = v then Or.inl h else
                  Or.inr (hwex z (Finset.mem_union_right _ hz) h)) with h | h
                · exact hzv h
                · exact hu₂u'₁ (h ▸ (mem_subNeighbors.mp hz).2)
              exact c_deg1 (by simp [hNu₂_empty]) (by simp [hNu₂_empty])

end Case3Subcase1

end Papers.arxiv_2104_06547
