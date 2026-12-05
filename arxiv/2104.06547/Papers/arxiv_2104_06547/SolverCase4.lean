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
public import PaperLib.Computability.Complexity.TwoListColoring

import Mathlib.Tactic.FinCases

/-!
# Deterministic Case 4 Partitioning and 2-List Leaf Bridge

This module turns the existential Case 4 twin-bridge seed and partition bounds of `Case4.lean`
into deterministic index-ordered procedures on `Fin n` and bridges Case 4 leaves to the
polynomial-time 2-list-coloring decider `decideAtMostTwoListBits`.

## Main declarations

- **Deterministic Case 4 partition**: `twinSeedFin`, `twinSeedFin_spec`, `greedyExtendFin`,
  `case4PartitionFin`, `case4PartitionFin_spec`.
- **2-list leaf bridge**: `maskGraph`, `padTwoList`, `hasSubgraphListColoring_iff_maskGraph`,
  `decideAtMostTwoListBits_maskGraph_iff`.

## Source correspondence

Corresponds to Section 2, Case 4 of `main.tex`
(`arXiv:2104.06547v1`, `main.tex:502--534`).

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` for the Case 4 `3 * y₂ ≤ x₂` and `2 ^ (x₁ + y₂)` repairs
and twin-bridge pre-seeding implemented deterministically here.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section Case4Deterministic

private noncomputable def isTwinSeedCand {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) : Bool :=
  decide (v ∈ S) && isTwinBridgeBool G S L v

/-- Deterministic twin-bridge seed `X₀ ⊆ subListSizeFinset S L 2` built by folding over
`List.finRange n`. -/
noncomputable def twinSeedFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Finset (Fin n) :=
  (List.finRange n).foldl (fun X v ↦
    if isTwinSeedCand G S L v && !((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v)
    then
      match (subNbrsLe2FinList G S L v).head? with
      | some u₁ => insert u₁ X
      | none => X
    else X) ∅

theorem twinSeedFin_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    twinSeedFin G S L = (List.finRange n).foldl (fun X v ↦
      if (decide (v ∈ S) && isTwinBridgeBool G S L v) &&
          !((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v)
      then
        match (subNbrsLe2FinList G S L v).head? with
        | some u₁ => insert u₁ X
        | none => X
      else X) ∅ := by rfl

/-- Correctness of `twinSeedFin`: `X₀ ⊆ A`, every twin-bridge vertex in `S` has a neighbor in
`X₀`, and `2 * X₀.card = (B.filter fun w ↦ ∃ a ∈ X₀, G.Adj a w).card`. -/
theorem twinSeedFin_spec {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    let X₀ := twinSeedFin G S L
    X₀ ⊆ subListSizeFinset S L 2 ∧
    (∀ v ∈ S, IsTwinBridgeVertex G S L v → ∃ a ∈ X₀, G.Adj a v) ∧
    2 * X₀.card = (by
      classical exact ((subListSizeFinset S L 3).filter fun w ↦ ∃ a ∈ X₀, G.Adj a w).card) := by
  classical
  let A := subListSizeFinset S L 2
  let B := subListSizeFinset S L 3
  let step : Finset (Fin n) → Fin n → Finset (Fin n) := fun X v ↦
    if isTwinSeedCand G S L v && !((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v)
    then
      match (subNbrsLe2FinList G S L v).head? with
      | some u₁ => insert u₁ X
      | none => X
    else X
  have hinv_step : ∀ (X : Finset (Fin n)) (v : Fin n) (T : Finset (Fin n)),
      X ⊆ A → (∀ w ∈ T, ∃ a ∈ X, G.Adj a w) →
      (∀ a ∈ X, ∃ v', IsTwinBridgeVertex G S L v' ∧ G.Adj a v') →
      2 * X.card = (B.filter fun w ↦ ∃ a ∈ X, G.Adj a w).card →
      step X v ⊆ A ∧
      (∀ w ∈ (if isTwinSeedCand G S L v then insert v T else T),
        ∃ a ∈ step X v, G.Adj a w) ∧
      (∀ a ∈ step X v, ∃ v', IsTwinBridgeVertex G S L v' ∧ G.Adj a v') ∧
      2 * (step X v).card = (B.filter fun w ↦ ∃ a ∈ step X v, G.Adj a w).card := by
    intro X v T hXA hcov hanch h2
    have hcand : isTwinSeedCand G S L v = true ↔ v ∈ S ∧ IsTwinBridgeVertex G S L v := by
      simp [isTwinSeedCand, isTwinBridgeBool_eq_true_iff]
    have hany : ((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v) = true ↔
        ∃ a ∈ X, G.Adj a v := by
      simp [List.any_eq_true, List.mem_finRange, decideAdj_eq_true]
    dsimp only [step]
    by_cases hvCand : isTwinSeedCand G S L v = true
    · simp only [hvCand, Bool.true_and, ↓reduceIte]
      obtain ⟨hvS, hvTB⟩ := hcand.mp hvCand
      by_cases hcov_v : ∃ a ∈ X, G.Adj a v
      · have hany_t : ((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v) = true :=
          hany.mpr hcov_v
        simp only [hany_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hXA, fun w hw ↦ ?_, hanch, h2⟩
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact hcov_v
        · exact hcov w hwT
      · have hany_f : ((List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v) = false :=
          Bool.eq_false_iff.mpr (fun h ↦ hcov_v (hany.mp h))
        simp only [hany_f, Bool.not_false, ↓reduceIte]
        obtain ⟨u₁', u₂', p, _, hN2v, hLu12', hLu₁', hpS, hpv, hLp, _, hNu₁', hNu₂', _, _⟩ :=
          hvTB.exists_witness_mem
        have hlen2 : (subNbrsLe2FinList G S L v).length = 2 := by
          rw [length_subNbrsLe2FinList]; exact hvTB.card_subListLeTwoNeighbors
        rcases List.length_eq_two.mp hlen2 with ⟨u₁, u₂, hlist⟩
        rw [hlist, List.head?_cons]
        have hu₁_N2 : u₁ ∈ subListLeTwoNeighbors G S L v :=
          mem_subNbrsLe2FinList.mp (by rw [hlist]; exact List.mem_cons_self)
        have hu₁_nb := mem_subListLeTwoNeighbors.mp hu₁_N2
        have hu₁_eq : u₁ = u₁' ∨ u₁ = u₂' := (hN2v u₁).mp hu₁_N2
        have hLu₁ : (L u₁).card = 2 := by
          rcases hu₁_eq with rfl | rfl
          · exact hLu₁'
          · exact hLu12' ▸ hLu₁'
        have hu₁A : u₁ ∈ A := mem_subListSizeFinset.mpr ⟨hu₁_nb.1.1, hLu₁⟩
        have hu₁_adj_v : G.Adj u₁ v := hu₁_nb.1.2.symm
        have hu₁_not_X : u₁ ∉ X := fun h ↦ hcov_v ⟨u₁, h, hu₁_adj_v⟩
        have hu₁_nbrs : ∀ w, w ∈ subNeighbors G S u₁ ↔ w = v ∨ w = p := by
          rcases hu₁_eq with rfl | rfl
          · exact hNu₁'
          · exact hNu₂'
        have hp_not_Y : p ∉ B.filter fun w ↦ ∃ a ∈ X, G.Adj a w := by
          intro hpY
          rcases (Finset.mem_filter.mp hpY).2 with ⟨a, haX, hap⟩
          obtain ⟨v', hv'TB, hav'⟩ := hanch a haX
          obtain ⟨u₁'', u₂'', p', _, hN2v', _, _, _, hp'v', _, _, hNu₁'', hNu₂'', _, _⟩ :=
            hv'TB.exists_witness_mem
          have ha_mem := mem_subListSizeFinset.mp (hXA haX)
          have ha_N2 : a ∈ subListLeTwoNeighbors G S L v' :=
            mem_subListLeTwoNeighbors.mpr ⟨⟨ha_mem.1, hav'.symm⟩, by omega⟩
          have ha_N_eq : ∀ w, w ∈ subNeighbors G S a ↔ w = v' ∨ w = p' := by
            rcases (hN2v' a).mp ha_N2 with rfl | rfl <;> [exact hNu₁''; exact hNu₂'']
          have hp_in_pair' : p ∈ ({v', p'} : Finset (Fin n)) := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using
              (ha_N_eq p).mp (mem_subNeighbors.mpr ⟨hpS, hap⟩)
          have hpair_eq := twinBridge_pair_eq_or_disjoint hvTB hpv
            ⟨u₁, hu₁_N2, (hu₁_nbrs p).mpr (Or.inr rfl)⟩
            hv'TB hp'v' ⟨u₁'', (hN2v' u₁'').mpr (Or.inl rfl), (hNu₁'' p').mpr (Or.inr rfl)⟩
          have heq_pairs : ({v, p} : Finset (Fin n)) = {v', p'} := by
            rcases hpair_eq with h | h
            · convert h
            · exfalso
              refine Finset.not_disjoint_iff.mpr ⟨p, ?_, ?_⟩ h
              · convert Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
              · convert hp_in_pair'
          have hv_in_pair' : v ∈ ({v', p'} : Finset (Fin n)) := by
            rw [← heq_pairs]; exact Finset.mem_insert_self v {p}
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_pair'
          exact hcov_v ⟨a, haX, (mem_subNeighbors.mp ((ha_N_eq v).mpr hv_in_pair')).2⟩
        let Y₀ := B.filter fun w ↦ ∃ a ∈ X, G.Adj a w
        have hv_not_Y₀ : v ∉ Y₀ := fun h ↦ hcov_v (Finset.mem_filter.mp h).2
        have hY₀_eq : (B.filter fun w ↦ ∃ a ∈ insert u₁ X, G.Adj a w) = Y₀ ∪ {v, p} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Y₀]
          constructor
          · rintro ⟨hwB, a, hau₁ | ha, haw⟩
            · rw [hau₁] at haw
              exact Or.inr ((hu₁_nbrs w).mp
                (mem_subNeighbors.mpr ⟨(mem_subListSizeFinset.mp hwB).1, haw⟩))
            · exact Or.inl ⟨hwB, a, ha, haw⟩
          · rintro (⟨hwB, a, ha, haw⟩ | hwvp)
            · exact ⟨hwB, a, Or.inr ha, haw⟩
            · rcases hwvp with rfl | rfl
              · exact ⟨mem_subListSizeFinset.mpr ⟨hvS, hvTB.card_list_eq_three⟩,
                  u₁, Or.inl rfl, hu₁_adj_v⟩
              · exact ⟨mem_subListSizeFinset.mpr ⟨hpS, hLp⟩,
                  u₁, Or.inl rfl, (mem_subNeighbors.mp ((hu₁_nbrs w).mpr (Or.inr rfl))).2⟩
        have hdisj : Disjoint Y₀ ({v, p} : Finset (Fin n)) := by
          rw [Finset.disjoint_left]
          intro w hwY hwvp
          rcases Finset.mem_insert.mp hwvp with rfl | hwp
          · exact hv_not_Y₀ hwY
          · rw [Finset.mem_singleton.mp hwp] at hwY; exact hp_not_Y hwY
        refine ⟨Finset.insert_subset_iff.mpr ⟨hu₁A, hXA⟩, fun w hw ↦ ?_, fun a ha ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hwT
          · exact ⟨u₁, Finset.mem_insert_self u₁ X, hu₁_adj_v⟩
          · rcases hcov w hwT with ⟨a, haX, haw⟩
            exact ⟨a, Finset.mem_insert_of_mem haX, haw⟩
        · rcases Finset.mem_insert.mp ha with rfl | haX
          · exact ⟨v, hvTB, hu₁_adj_v⟩
          · exact hanch a haX
        · change 2 * X.card = Y₀.card at h2
          rw [Finset.card_insert_of_notMem hu₁_not_X, hY₀_eq,
            Finset.card_union_of_disjoint hdisj, Finset.card_pair hpv.symm]
          omega
    · have hvFalse : isTwinSeedCand G S L v = false := Bool.eq_false_iff.mpr hvCand
      simp only [hvFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hXA, hcov, hanch, h2⟩
  have hfold : ∀ (vs : List (Fin n)) (X T : Finset (Fin n)),
      X ⊆ A → (∀ w ∈ T, ∃ a ∈ X, G.Adj a w) →
      (∀ a ∈ X, ∃ v', IsTwinBridgeVertex G S L v' ∧ G.Adj a v') →
      2 * X.card = (B.filter fun w ↦ ∃ a ∈ X, G.Adj a w).card →
      let X' := vs.foldl step X
      X' ⊆ A ∧ (∀ w ∈ T, ∃ a ∈ X', G.Adj a w) ∧
      (∀ w ∈ vs, w ∈ S → IsTwinBridgeVertex G S L w → ∃ a ∈ X', G.Adj a w) ∧
      2 * X'.card = (B.filter fun w ↦ ∃ a ∈ X', G.Adj a w).card := by
    intro vs
    induction vs with
    | nil => intro X T hXA hcov _ h2; exact ⟨hXA, hcov, by simp, h2⟩
    | cons v vs ih =>
      intro X T hXA hcov hanch h2
      have hs := hinv_step X v T hXA hcov hanch h2
      let T' := if isTwinSeedCand G S L v then insert v T else T
      have hsub := ih (step X v) T' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      refine ⟨hsub.1, fun w hw ↦ hsub.2.1 w ?_, fun w hw hwS hwTB ↦ ?_, hsub.2.2.2⟩
      · dsimp only [T']; split_ifs <;> [exact Finset.mem_insert_of_mem hw; exact hw]
      · rcases List.mem_cons.mp hw with rfl | hwvs
        · have htc : isTwinSeedCand G S L w = true := by
            simp [isTwinSeedCand, hwS, (isTwinBridgeBool_eq_true_iff G S L w).mpr hwTB]
          exact hsub.2.1 w (by
            dsimp only [T']; simp only [htc, ↓reduceIte]; exact Finset.mem_insert_self w T)
        · exact hsub.2.2.1 w hwvs hwS hwTB
  have res := hfold (List.finRange n) ∅ ∅ (Finset.empty_subset _) (by simp) (by simp) (by simp)
  exact ⟨res.1, fun v hvS hvTB ↦ res.2.2.1 v (List.mem_finRange v) hvS hvTB, res.2.2.2⟩

private noncomputable def isSize3NbrOfSet {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (X : Finset (Fin n)) (v : Fin n) : Bool :=
  decide (v ∈ S) && decide ((L v).card = 3) &&
    (List.finRange n).any fun a ↦ decide (a ∈ X) && decideAdj G a v

private noncomputable def greedyAddOk {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (X : Finset (Fin n)) (a : Fin n) : Bool :=
  decide (a ∈ S) && decide ((L a).card = 2) && !(decide (a ∈ X)) &&
    decide (2 ≤ ((List.finRange n).filter fun v ↦
      decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v &&
        !(isSize3NbrOfSet G S L X v)).length)

/-- Deterministic greedy extension `X₁` starting from `twinSeedFin G S L`, computed in a single
pass over `List.finRange n`. -/
noncomputable def greedyExtendFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Finset (Fin n) :=
  (List.finRange n).foldl (fun X a ↦ if greedyAddOk G S L X a then insert a X else X)
    (twinSeedFin G S L)

theorem greedyExtendFin_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    greedyExtendFin G S L = (List.finRange n).foldl (fun X a ↦
      if decide (a ∈ S) && decide ((L a).card = 2) && !(decide (a ∈ X)) &&
          decide (2 ≤ ((List.finRange n).filter fun v ↦
            decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v &&
              !(decide (v ∈ S) && decide ((L v).card = 3) &&
                (List.finRange n).any fun b ↦ decide (b ∈ X) && decideAdj G b v)).length)
      then insert a X else X) (twinSeedFin G S L) := by rfl

/-- Deterministic Case 4 partition `(X₁, X₂, Y₁, Y₂)` computed from `greedyExtendFin`. -/
noncomputable def case4PartitionFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
  let X₁ := greedyExtendFin G S L
  let X₂ := subListSizeFinset S L 2 \ X₁
  let Y₁ := (subListSizeFinset S L 3).filter fun v ↦
    (List.finRange n).any fun a ↦ decide (a ∈ X₁) && decideAdj G a v
  let Y₂ := subListSizeFinset S L 3 \ Y₁
  (X₁, X₂, Y₁, Y₂)

theorem case4PartitionFin_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    case4PartitionFin G S L =
      (let X₁ := greedyExtendFin G S L
       let X₂ := subListSizeFinset S L 2 \ X₁
       let Y₁ := (subListSizeFinset S L 3).filter fun v ↦
         (List.finRange n).any fun a ↦ decide (a ∈ X₁) && decideAdj G a v
       let Y₂ := subListSizeFinset S L 3 \ Y₁
       (X₁, X₂, Y₁, Y₂)) := by rfl

/-- Correctness of `case4PartitionFin`: under `HasCase4Condition G S L`, produces the exact
partition satisfying `2 ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ subScaledMeasure S L` and all list
splitting bounds. -/
theorem case4PartitionFin_spec {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} (h4 : HasCase4Condition G S L) :
    let p := case4PartitionFin G S L
    let X₁ := p.1; let X₂ := p.2.1; let Y₁ := p.2.2.1; let Y₂ := p.2.2.2
    X₁ ⊆ subListSizeFinset S L 2 ∧
    X₂ = subListSizeFinset S L 2 \ X₁ ∧
    Y₁ = (by classical exact (subListSizeFinset S L 3).filter fun v ↦ ∃ a ∈ X₁, G.Adj a v) ∧
    Y₂ = subListSizeFinset S L 3 \ Y₁ ∧
    2 * X₁.card ≤ Y₁.card ∧
    (∀ a ∈ X₂, (subNeighbors G Y₂ a).card ≤ 1) ∧
    3 * Y₂.card ≤ X₂.card ∧
    (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L) := by
  classical
  let A := subListSizeFinset S L 2
  let B := subListSizeFinset S L 3
  let step : Finset (Fin n) → Fin n → Finset (Fin n) := fun X a ↦
    if greedyAddOk G S L X a then insert a X else X
  let Yof : Finset (Fin n) → Finset (Fin n) := fun X ↦ B.filter fun v ↦ ∃ a ∈ X, G.Adj a v
  have his3 : ∀ X v, isSize3NbrOfSet G S L X v = true ↔ v ∈ Yof X := fun X v ↦ by
    simp only [isSize3NbrOfSet, Yof, Finset.mem_filter, mem_subListSizeFinset, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_finRange, decideAdj_eq_true, true_and, B]
  have hdeg_eq : ∀ X a,
      ((List.finRange n).filter fun v ↦
        decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v &&
          !(isSize3NbrOfSet G S L X v)).length =
      (subNeighbors G (B \ Yof X) a).card := by
    intro X a
    have hnd : ((List.finRange n).filter fun v ↦
        decide (v ∈ S) && decide ((L v).card = 3) && decideAdj G a v &&
          !(isSize3NbrOfSet G S L X v)).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext v
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decideAdj_eq_true, true_and, mem_subNeighbors,
      Finset.mem_sdiff]
    have hny : isSize3NbrOfSet G S L X v = false ↔ v ∉ Yof X := by
      rw [← his3 X v]; cases isSize3NbrOfSet G S L X v <;> simp
    rw [hny, show v ∈ B ↔ v ∈ S ∧ (L v).card = 3 from mem_subListSizeFinset]
    tauto
  have hYof_mono : ∀ {X X' : Finset (Fin n)}, X ⊆ X' → Yof X ⊆ Yof X' := fun {X X'} hX v hv ↦ by
    rcases Finset.mem_filter.mp hv with ⟨hvB, a, haX, hav⟩
    exact Finset.mem_filter.mpr ⟨hvB, a, hX haX, hav⟩
  have hstep_ok : ∀ (X : Finset (Fin n)) (a : Fin n),
      X ⊆ A → 2 * X.card ≤ (Yof X).card →
      X ⊆ step X a ∧ step X a ⊆ A ∧ 2 * (step X a).card ≤ (Yof (step X a)).card ∧
      (a ∈ A \ step X a → (subNeighbors G (B \ Yof (step X a)) a).card ≤ 1) := by
    intro X a hXA h2X
    dsimp only [step]
    by_cases hok : greedyAddOk G S L X a = true
    · simp only [hok, ↓reduceIte]
      simp only [greedyAddOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        hdeg_eq] at hok
      rcases hok with ⟨⟨⟨haS, ha2⟩, haX⟩, haDeg⟩
      have haX' : a ∉ X := by simpa using haX
      have haA : a ∈ A := mem_subListSizeFinset.mpr ⟨haS, ha2⟩
      have hY'_eq : Yof (insert a X) = Yof X ∪ subNeighbors G (B \ Yof X) a := by
        ext v
        simp only [Yof, Finset.mem_filter, Finset.mem_union, mem_subNeighbors, Finset.mem_sdiff,
          Finset.mem_insert]
        constructor
        · rintro ⟨hvB, b, rfl | hbX, hbv⟩
          · by_cases hvY : ∃ c ∈ X, G.Adj c v
            · exact Or.inl ⟨hvB, hvY⟩
            · exact Or.inr ⟨⟨hvB, fun h ↦ hvY h.2⟩, hbv⟩
          · exact Or.inl ⟨hvB, b, hbX, hbv⟩
        · rintro (⟨hvB, b, hbX, hbv⟩ | ⟨⟨hvB, _⟩, hav⟩)
          · exact ⟨hvB, b, Or.inr hbX, hbv⟩
          · exact ⟨hvB, a, Or.inl rfl, hav⟩
      have hdisj : Disjoint (Yof X) (subNeighbors G (B \ Yof X) a) := by
        rw [Finset.disjoint_left]; intro v hvY hvN
        exact (Finset.mem_sdiff.mp (mem_subNeighbors.mp hvN).1).2 hvY
      have h2X' : 2 * (insert a X).card ≤ (Yof (insert a X)).card := by
        rw [Finset.card_insert_of_notMem haX', hY'_eq, Finset.card_union_of_disjoint hdisj]
        omega
      refine ⟨Finset.subset_insert a X, Finset.insert_subset_iff.mpr ⟨haA, hXA⟩, h2X', fun ha ↦ ?_⟩
      exact absurd (Finset.mem_insert_self a X) (Finset.mem_sdiff.mp ha).2
    · have hfalse : greedyAddOk G S L X a = false := Bool.eq_false_iff.mpr hok
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Finset.Subset.rfl, hXA, h2X, fun ha ↦ ?_⟩
      rcases Finset.mem_sdiff.mp ha with ⟨haA, haX⟩
      rcases mem_subListSizeFinset.mp haA with ⟨haS, ha2⟩
      by_contra hgt
      have hge2 : 2 ≤ (subNeighbors G (B \ Yof X) a).card := by omega
      have htrue : greedyAddOk G S L X a = true := by
        simp [greedyAddOk, haS, ha2, haX, hdeg_eq, hge2]
      rw [htrue] at hfalse; cases hfalse
  have hfold : ∀ (vs : List (Fin n)) (X : Finset (Fin n)),
      X ⊆ A → 2 * X.card ≤ (Yof X).card →
      let X' := vs.foldl step X
      X ⊆ X' ∧ X' ⊆ A ∧ 2 * X'.card ≤ (Yof X').card ∧
      (∀ a ∈ vs, a ∈ A \ X' → (subNeighbors G (B \ Yof X') a).card ≤ 1) := by
    intro vs
    induction vs with
    | nil => intro X hXA h2X; exact ⟨Finset.Subset.rfl, hXA, h2X, by simp⟩
    | cons a vs ih =>
      intro X hXA h2X
      obtain ⟨hsub1, hXA1, h2X1, hdeg1⟩ := hstep_ok X a hXA h2X
      obtain ⟨hsub2, hXA2, h2X2, hdeg2⟩ := ih (step X a) hXA1 h2X1
      refine ⟨hsub1.trans hsub2, hXA2, h2X2, fun x hx hxDiff ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxvs
      · have hnot : x ∉ step X x := fun h ↦ (Finset.mem_sdiff.mp hxDiff).2 (hsub2 h)
        have h1 := hdeg1 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxDiff).1, hnot⟩)
        have hmono : subNeighbors G (B \ Yof (vs.foldl step (step X x))) x ⊆
            subNeighbors G (B \ Yof (step X x)) x := fun w hw ↦ by
          rcases mem_subNeighbors.mp hw with ⟨hwS, hxw⟩
          rcases Finset.mem_sdiff.mp hwS with ⟨hwB, hwNot⟩
          exact mem_subNeighbors.mpr ⟨Finset.mem_sdiff.mpr ⟨hwB, fun h ↦ hwNot (hYof_mono hsub2 h)⟩,
            hxw⟩
        exact (Finset.card_le_card hmono).trans h1
      · exact hdeg2 x hxvs hxDiff
  obtain ⟨hX₀A, hX₀cov, hX₀card⟩ := twinSeedFin_spec G S L
  obtain ⟨hX₀X₁, hX₁A, h2X₁, hdeg⟩ :=
    hfold (List.finRange n) (twinSeedFin G S L) hX₀A hX₀card.le
  let X₁ := greedyExtendFin G S L
  let X₂ := A \ X₁
  let Y₁ := (case4PartitionFin G S L).2.2.1
  let Y₂ := (case4PartitionFin G S L).2.2.2
  have hX₁eq : X₁ = List.foldl step (twinSeedFin G S L) (List.finRange n) := rfl
  have hY₁eq : Y₁ = Yof X₁ := by
    ext v
    change v ∈ (B.filter fun w ↦ (List.finRange n).any fun a ↦
        decide (a ∈ X₁) && decideAdj G a w) ↔ v ∈ Yof X₁
    simp only [Finset.mem_filter, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
      decide_eq_true_eq, decideAdj_eq_true, true_and, Yof]
  have hY₂eq : Y₂ = B \ Y₁ := rfl
  have hX₂_deg : ∀ a ∈ X₂, (subNeighbors G Y₂ a).card ≤ 1 := fun a ha ↦ by
    rw [hY₂eq, hY₁eq]
    exact hdeg a (List.mem_finRange a) (hX₁eq ▸ ha)
  have hY₂_notTB : ∀ v ∈ Y₂, ¬ IsTwinBridgeVertex G S L v := fun v hvY₂ hvTB ↦ by
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvY₂).1
    have hvS : v ∈ S := (mem_subListSizeFinset.mp hvB).1
    obtain ⟨a, haX₀, hav⟩ := hX₀cov v hvS hvTB
    have hvY : v ∈ Yof X₁ := Finset.mem_filter.mpr ⟨hvB, a, hX₁eq ▸ hX₀X₁ haX₀, hav⟩
    have hvNotY₁ : v ∉ Y₁ := (Finset.mem_sdiff.mp hvY₂).2
    rw [hY₁eq] at hvNotY₁
    exact hvNotY₁ hvY
  have hY₂_deg : ∀ v ∈ Y₂, 3 ≤ (subNeighbors G X₂ v).card := fun v hvY₂ ↦ by
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvY₂).1
    have hv_not_Y₁ : v ∉ Y₁ := (Finset.mem_sdiff.mp hvY₂).2
    rcases mem_subListSizeFinset.mp hvB with ⟨hvS, hLv⟩
    have h3A := h4.three_le_subNeighbors_two_of_not_twinBridge hvS hLv (hY₂_notTB v hvY₂)
    have hsub : subNeighbors G A v ⊆ subNeighbors G X₂ v := fun a ha ↦ by
      rcases mem_subNeighbors.mp ha with ⟨haA, hva⟩
      have haX₁ : a ∉ X₁ := fun ha' ↦
        hv_not_Y₁ (hY₁eq ▸ Finset.mem_filter.mpr ⟨hvB, a, ha', hva.symm⟩)
      exact mem_subNeighbors.mpr ⟨Finset.mem_sdiff.mpr ⟨haA, haX₁⟩, hva⟩
    exact h3A.trans (Finset.card_le_card hsub)
  have h3Y₂ : 3 * Y₂.card ≤ X₂.card := case4_bipartite_card_bound G X₂ Y₂ hX₂_deg hY₂_deg
  have hA_card : X₁.card + X₂.card = subListSizeCount S L 2 := by
    dsimp only [X₂]
    rw [← card_subListSizeFinset, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (hX₁eq ▸ hX₁A)]
  have hY₁B : Y₁ ⊆ B := by rw [hY₁eq]; exact Finset.filter_subset _ B
  have hB_card : Y₁.card + Y₂.card = subListSizeCount S L 3 := by
    rw [hY₂eq, ← card_subListSizeFinset, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hY₁B]
  have h2X₁' : 2 * X₁.card ≤ Y₁.card := by
    rw [hY₁eq, hX₁eq]; exact h2X₁
  have hroot : (2 : ℝ) ^ (X₁.card + Y₂.card) ≤ branchingRoot ^ (subScaledMeasure S L) := by
    have hmeas : 2 * (Y₁.card + Y₂.card) + (X₁.card + X₂.card) = subScaledMeasure S L := by
      rw [hA_card, hB_card, subScaledMeasure_def]
    exact hmeas ▸ two_pow_add_le_branchingRoot_pow h2X₁' h3Y₂
  refine ⟨?_, rfl, hY₁eq, rfl, h2X₁', hX₂_deg, h3Y₂, hroot⟩
  change X₁ ⊆ A
  rw [hX₁eq]
  exact hX₁A

/-- Induced graph on `S` extended to all of `Fin n` by keeping vertices outside `S` isolated. -/
def maskGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

@[simp] theorem maskGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (u v : Fin n) : (maskGraph G S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := Iff.rfl

/-- List assignment agreeing with `L` on `S` and assigning `{0}` outside `S`. -/
def padTwoList {n : ℕ} (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) :
    Fin n → Finset (Fin 3) :=
  fun v ↦ if v ∈ S then L v else {0}

@[simp] theorem padTwoList_of_mem {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {v : Fin n} (hv : v ∈ S) : padTwoList S L v = L v := by
  simp only [padTwoList, hv, ↓reduceIte]

@[simp] theorem padTwoList_of_notMem {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {v : Fin n} (hv : v ∉ S) : padTwoList S L v = {0} := by
  simp only [padTwoList, hv, ↓reduceIte]

/-- List-colorability of `(maskGraph G S, padTwoList S L)` on all of `Fin n` is equivalent to
`HasSubgraphListColoring G S L`. -/
theorem hasSubgraphListColoring_iff_maskGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) :
    (maskGraph G S).HasListColoring (padTwoList S L) ↔ HasSubgraphListColoring G S L := by
  rw [hasListColoring_iff, hasSubgraphListColoring_iff_exists_fn]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun v hv ↦ by simpa [hv] using hC v, fun u hu v hv huv ↦ C.valid ⟨hu, hv, huv⟩⟩
  · rintro ⟨f, hfL, hfAdj⟩
    refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ S then f v else 0) fun {u v} huv ↦ ?_, fun v ↦ ?_⟩
    · rcases huv with ⟨hu, hv, huv⟩
      simp only [hu, hv, ↓reduceDIte]
      exact hfAdj u hu v hv huv
    · change (if hv : v ∈ S then f v else 0) ∈ padTwoList S L v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceDIte, padTwoList_of_mem hv]; exact hfL v hv
      · simp only [hv, ↓reduceDIte, padTwoList_of_notMem hv, Finset.mem_singleton]

/-- Whenever `∀ v ∈ S, (L v).card ≤ 2`, `decideAtMostTwoListBits 3` on `maskGraph G S` and
`padTwoList S L` decides `HasSubgraphListColoring G S L`. -/
theorem decideAtMostTwoListBits_maskGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (hle : ∀ v ∈ S, (L v).card ≤ 2) :
    decideAtMostTwoListBits 3
        (encodeFinGraph ⟨n, maskGraph G S⟩, encodeFinListBits (padTwoList S L)) = true ↔
      HasSubgraphListColoring G S L := by
  have hpad : ∀ v : Fin n, (padTwoList S L v).card ≤ 2 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [padTwoList_of_mem hv]; exact hle v hv
    · rw [padTwoList_of_notMem hv, Finset.card_singleton]; decide
  exact (decideAtMostTwoListBits_encode_iff_hasListColoring_of_card_le_two hpad).trans
    (hasSubgraphListColoring_iff_maskGraph G S L)

end Case4Deterministic

end Papers.arxiv_2104_06547
