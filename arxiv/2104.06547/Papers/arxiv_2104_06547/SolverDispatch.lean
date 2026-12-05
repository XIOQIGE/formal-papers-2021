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

public import Papers.arxiv_2104_06547.Simplifier
public import Papers.arxiv_2104_06547.Case4

import Mathlib.Tactic.FinCases

/-!
# Deterministic Branching Dispatch and `postBranchChildren` Construction

This module turns the existential structural predicates of Cases 1–3 into deterministic,
index-ordered procedures on `Fin n` and constructs the post-simplified branch children list
`postBranchChildren`.

## Main declarations

- **Neighborhood counters**: `decideAdj`, `subNbrsFinList`, `subNbrsSize3FinCount`,
  `subNbrsLe2FinList`.
- **Branch dispatch**: `isTwinBridgeBool`, `isTwinBridgeBool_eq_true_iff`, `findCase1Vertex`,
  `findCase2Vertex`, `findCase3Vertex`, `pickBranchVertex`,
  `hasCase4Condition_of_pickBranchVertex_none`.
- **Post-simplified branch children**: `postBranchChildren`, `mem_postBranchChildren`,
  `postBranchChildren_length_le`, `postBranchChildren_basic`, `erase_propDec_eq_fin`.

## Source correspondence

Corresponds to the deterministic Case 1–3 branching selection of
`main.tex` (`arXiv:2104.06547v1`), Section 2 (`main.tex:200--501`).

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` for the Case 2/3 twin-bridge obstruction
(`main.tex:304--305`) separated out cleanly by `isTwinBridgeBool`.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Deterministic `Fin n` Adjacency / Structural Predicates and Case 1–3 Dispatch -/

section Dispatch

/-- Noncomputable classical boolean test for `G.Adj u v` on `Fin n`. -/
noncomputable def decideAdj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Bool :=
  @decide (G.Adj u v) (Classical.propDecidable _)

@[simp] theorem decideAdj_eq_true {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    decideAdj G u v = true ↔ G.Adj u v := by
  classical simp [decideAdj]

/-- Index-ordered list of neighbors of `v` inside `S`. -/
noncomputable def subNbrsFinList {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun w ↦ decide (w ∈ S) && decideAdj G v w

theorem mem_subNbrsFinList {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {v w : Fin n} : w ∈ subNbrsFinList G S v ↔ w ∈ subNeighbors G S v := by
  simp only [subNbrsFinList, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, decideAdj_eq_true, true_and, mem_subNeighbors]

theorem length_subNbrsFinList {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) : (subNbrsFinList G S v).length = (subNeighbors G S v).card := by
  have hnd : (subNbrsFinList G S v).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp only [List.mem_toFinset, mem_subNbrsFinList]

/-- Index-ordered count of size-`3` neighbors of `v` inside `S`. -/
noncomputable def subNbrsSize3FinCount {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (v : Fin n) : ℕ :=
  ((List.finRange n).filter fun w ↦
    decide (w ∈ S) && decideAdj G v w && decide ((L w).card = 3)).length

theorem subNbrsSize3FinCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    subNbrsSize3FinCount G S L v = (subListSizeNeighbors G S L 3 v).card := by
  have hnd : ((List.finRange n).filter fun w ↦
      decide (w ∈ S) && decideAdj G v w && decide ((L w).card = 3)).Nodup :=
    (List.nodup_finRange n).filter _
  dsimp only [subNbrsSize3FinCount]
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, decideAdj_eq_true, true_and, mem_subListSizeNeighbors, and_assoc]

/-- Index-ordered list of size-`≤ 2` neighbors of `v` inside `S`. -/
noncomputable def subNbrsLe2FinList {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (L : Fin n → Finset (Fin 3)) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun w ↦
    decide (w ∈ S) && decideAdj G v w && decide ((L w).card ≤ 2)

theorem subNbrsLe2FinList_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    subNbrsLe2FinList G S L v = (List.finRange n).filter fun w ↦
      decide (w ∈ S) && decideAdj G v w && decide ((L w).card ≤ 2) := by rfl

theorem mem_subNbrsLe2FinList {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {v w : Fin n} :
    w ∈ subNbrsLe2FinList G S L v ↔ w ∈ subListLeTwoNeighbors G S L v := by
  simp only [subNbrsLe2FinList, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, decideAdj_eq_true, true_and, mem_subListLeTwoNeighbors, and_assoc]

theorem length_subNbrsLe2FinList {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    (subNbrsLe2FinList G S L v).length = (subListLeTwoNeighbors G S L v).card := by
  have hnd : (subNbrsLe2FinList G S L v).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp only [List.mem_toFinset, mem_subNbrsLe2FinList]

/-- Deterministic boolean check for `IsTwinBridgeVertex G S L v` on `Fin n`. -/
noncomputable def isTwinBridgeBool {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) : Bool :=
  if !(decide (v ∈ S) && decide ((L v).card = 3) &&
      decide (subNbrsSize3FinCount G S L v = 4)) then false
  else
    match subNbrsLe2FinList G S L v with
    | [u₁, u₂] =>
      let pCandidates := (subNbrsFinList G S u₁).filter (fun w ↦ w != v)
      match pCandidates with
      | [p] =>
        decide (u₁ ≠ u₂) && decide (L u₁ = L u₂) && decide ((L u₁).card = 2) &&
          decide (p ∈ S) && decide (p ≠ v) && decide ((L p).card = 3) && !(decideAdj G v p) &&
          (List.finRange n).all (fun w ↦
            (decide (w ∈ S) && decideAdj G u₁ w) == (decide (w = v) || decide (w = p))) &&
          (List.finRange n).all (fun w ↦
            (decide (w ∈ S) && decideAdj G u₂ w) == (decide (w = v) || decide (w = p))) &&
          decide ((subNbrsFinList G S p).length ≤ 6) &&
          decide ((subNbrsLe2FinList G S L p).length ≤ 3)
      | _ => false
    | _ => false

/-- Equivalence between `isTwinBridgeBool` and `IsTwinBridgeVertex`. -/
theorem isTwinBridgeBool_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    isTwinBridgeBool G S L v = true ↔ IsTwinBridgeVertex G S L v := by
  rw [isTwinBridgeVertex_iff_mem]
  dsimp only [isTwinBridgeBool]
  constructor
  · intro h
    by_cases hhead : (decide (v ∈ S) && decide ((L v).card = 3) &&
        decide (subNbrsSize3FinCount G S L v = 4)) = true
    · simp only [hhead, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, subNbrsSize3FinCount_eq] at hhead
      rcases hhead with ⟨⟨hvS, hLv⟩, h4⟩
      cases hle2 : subNbrsLe2FinList G S L v with
      | nil => rw [hle2] at h; cases h
      | cons u₁ r₁ =>
        cases r₁ with
        | nil => rw [hle2] at h; cases h
        | cons u₂ r₂ =>
          cases r₂ with
          | cons _ _ => rw [hle2] at h; cases h
          | nil =>
            rw [hle2] at h
            dsimp only at h
            cases hpc : (subNbrsFinList G S u₁).filter (fun w ↦ w != v) with
            | nil => rw [hpc] at h; cases h
            | cons p r₃ =>
              cases r₃ with
              | cons _ _ => rw [hpc] at h; cases h
              | nil =>
                rw [hpc] at h
                have hbool : ∀ (a b : Bool), (a == b) = true ↔ (a = true ↔ b = true) := by
                  decide
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  List.all_eq_true, List.mem_finRange, hbool, forall_true_left] at h
                rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hL12⟩, hLu1⟩, hpS⟩, hpv⟩, hLp⟩, hnadj⟩,
                  hNu1⟩, hNu2⟩, hdegp⟩, hN2p⟩
                have hnadj' : ¬ G.Adj v p := fun hadj ↦ by
                  have := decideAdj_eq_true.mpr hadj
                  rw [hnadj] at this; cases this
                have hcard2 : (subListLeTwoNeighbors G S L v).card = 2 := by
                  rw [← length_subNbrsLe2FinList, hle2]; rfl
                refine ⟨hvS, hLv, h4, hcard2, u₁, u₂, p, hne, fun w ↦ ?_, hL12, hLu1, hpS,
                  hpv, hLp, hnadj', fun w ↦ ?_, fun w ↦ ?_, ?_, ?_⟩
                · rw [← mem_subNbrsLe2FinList, hle2]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                · rw [mem_subNeighbors]
                  have hw1 := hNu1 w
                  simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true] at hw1
                  exact hw1
                · rw [mem_subNeighbors]
                  have hw2 := hNu2 w
                  simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true] at hw2
                  exact hw2
                · rwa [← length_subNbrsFinList]
                · rwa [← length_subNbrsLe2FinList]
    · have hhead' : (!(decide (v ∈ S) && decide ((L v).card = 3) &&
          decide (subNbrsSize3FinCount G S L v = 4))) = true := by simp [hhead]
      simp only [hhead', ↓reduceIte] at h
      cases h
  · rintro ⟨hvS, hLv, h4, h2, u₁, u₂, p, hne, hN2v, hL12, hLu1, hpS, hpv, hLp, hnadj,
      hNu1, hNu2, hdegp, hN2p⟩
    have hhead : (decide (v ∈ S) && decide ((L v).card = 3) &&
        decide (subNbrsSize3FinCount G S L v = 4)) = true := by
      simp [hvS, hLv, h4, subNbrsSize3FinCount_eq]
    simp only [hhead, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hnd2 : (subNbrsLe2FinList G S L v).Nodup := (List.nodup_finRange n).filter _
    have hmem_iff : ∀ w, w ∈ subNbrsLe2FinList G S L v ↔ w = u₁ ∨ w = u₂ := fun w ↦
      mem_subNbrsLe2FinList.trans (hN2v w)
    have hlen2 : (subNbrsLe2FinList G S L v).length = 2 := by
      rw [length_subNbrsLe2FinList, h2]
    rcases List.length_eq_two.mp hlen2 with ⟨x₁, x₂, hlist⟩
    have hx12 : x₁ ≠ x₂ := by
      rw [hlist, List.nodup_cons, List.mem_singleton] at hnd2
      exact hnd2.1
    have hx_sub : ∀ {a b : Fin n},
        (a = u₁ ∨ a = u₂) → (b = u₁ ∨ b = u₂) → a ≠ b →
        (a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁) := fun ha hb hab ↦ by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | tauto
    have hx1m := (hmem_iff x₁).mp (by rw [hlist]; exact List.mem_cons_self)
    have hx2m := (hmem_iff x₂).mp (by rw [hlist]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hperm : ∀ (a₁ : Fin n),
        (∀ w, w ∈ subNeighbors G S a₁ ↔ w = v ∨ w = p) →
        ((subNbrsFinList G S a₁).filter fun w ↦ w != v) = [p] := by
      intro a₁ hNa₁
      let f := (subNbrsFinList G S a₁).filter fun w ↦ w != v
      have hndf : f.Nodup := ((List.nodup_finRange n).filter _).filter _
      have hmemf : ∀ w, w ∈ f ↔ w = p := by
        intro w
        simp only [f, List.mem_filter, mem_subNbrsFinList, bne_iff_ne, ne_eq, hNa₁ w]
        exact ⟨fun ⟨hvp, hnv⟩ ↦ hvp.resolve_left hnv, fun hw ↦ ⟨Or.inr hw, hw ▸ hpv⟩⟩
      have htf : f.toFinset = {p} := by
        ext w; simp only [List.mem_toFinset, Finset.mem_singleton, hmemf w]
      have hlen1 : f.length = 1 := by
        rw [← List.toFinset_card_of_nodup hndf, htf, Finset.card_singleton]
      rcases List.length_eq_one_iff.mp hlen1 with ⟨q, hq⟩
      have hqp : q = p := (hmemf q).mp (by rw [hq]; exact List.mem_cons_self)
      change f = [p]
      rw [hq, hqp]
    have hnadj_f : decideAdj G v p = false :=
      Bool.eq_false_iff.mpr (fun h ↦ hnadj (decideAdj_eq_true.mp h))
    have hbool : ∀ (a b : Bool), (a == b) = true ↔ (a = true ↔ b = true) := by decide
    rw [hlist]
    dsimp only
    rcases hx_sub hx1m hx2m hx12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hperm x₁ hNu1]
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.all_eq_true, List.mem_finRange, hbool, forall_true_left,
        length_subNbrsFinList, length_subNbrsLe2FinList]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx12, hL12⟩, hLu1⟩, hpS⟩, hpv⟩, hLp⟩, hnadj_f⟩, fun w ↦ ?_⟩, fun w ↦ ?_⟩,
        hdegp⟩, hN2p⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true,
          ← mem_subNeighbors, hNu1 w]
      · simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true,
          ← mem_subNeighbors, hNu2 w]
    · rw [hperm x₁ hNu2]
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.all_eq_true, List.mem_finRange, hbool, forall_true_left,
        length_subNbrsFinList, length_subNbrsLe2FinList]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx12, hL12.symm⟩, hL12 ▸ hLu1⟩, hpS⟩, hpv⟩, hLp⟩, hnadj_f⟩, fun w ↦ ?_⟩,
        fun w ↦ ?_⟩, hdegp⟩, hN2p⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true,
          ← mem_subNeighbors, hNu2 w]
      · simp only [Bool.or_eq_true, decide_eq_true_eq, decideAdj_eq_true,
          ← mem_subNeighbors, hNu1 w]

/-- Finds the least-index Case 1 vertex in `S` (list size `3`, `≥ 6` list-size-`3` neighbors). -/
noncomputable def findCase1Vertex {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Fin n) :=
  (List.finRange n).find? fun v ↦
    decide (v ∈ S) && decide ((L v).card = 3) && decide (6 ≤ subNbrsSize3FinCount G S L v)

theorem findCase1Vertex_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    findCase1Vertex G S L = (List.finRange n).find? fun v ↦
      decide (v ∈ S) && decide ((L v).card = 3) && decide (6 ≤ subNbrsSize3FinCount G S L v) := by
  rfl

/-- Finds the least-index Case 2 vertex in `S` (list size `3`, `5` list-size-`3` neighbors). -/
noncomputable def findCase2Vertex {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Fin n) :=
  (List.finRange n).find? fun v ↦
    decide (v ∈ S) && decide ((L v).card = 3) && decide (subNbrsSize3FinCount G S L v = 5)

theorem findCase2Vertex_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    findCase2Vertex G S L = (List.finRange n).find? fun v ↦
      decide (v ∈ S) && decide ((L v).card = 3) && decide (subNbrsSize3FinCount G S L v = 5) := by
  rfl

/-- Finds the least-index Case 3 vertex in `S` (list size `3`, `4` list-size-`3` neighbors, not a
twin-bridge vertex). -/
noncomputable def findCase3Vertex {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Fin n) :=
  (List.finRange n).find? fun v ↦
    decide (v ∈ S) && decide ((L v).card = 3) && decide (subNbrsSize3FinCount G S L v = 4) &&
      !(isTwinBridgeBool G S L v)

theorem findCase3Vertex_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    findCase3Vertex G S L = (List.finRange n).find? fun v ↦
      decide (v ∈ S) && decide ((L v).card = 3) && decide (subNbrsSize3FinCount G S L v = 4) &&
        !(isTwinBridgeBool G S L v) := by
  rfl

/-- Deterministic branch-vertex selector trying Case 1, then Case 2, then Case 3. -/
noncomputable def pickBranchVertex {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) : Option (Fin n) :=
  match findCase1Vertex G S L with
  | some v => some v
  | none =>
    match findCase2Vertex G S L with
    | some v => some v
    | none => findCase3Vertex G S L

theorem pickBranchVertex_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) :
    pickBranchVertex G S L = match findCase1Vertex G S L with
      | some v => some v
      | none => match findCase2Vertex G S L with
        | some v => some v
        | none => findCase3Vertex G S L := by
  rfl

/-- When `∀ x ∈ S, 2 ≤ (L x).card`, `HasSubgraphRelaxedCondition G S L`, and
`pickBranchVertex G S L = none`, the subproblem satisfies `HasCase4Condition G S L`. -/
theorem hasCase4Condition_of_pickBranchVertex_none {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    (hL2 : ∀ x ∈ S, 2 ≤ (L x).card) (hInv : HasSubgraphRelaxedCondition G S L)
    (hnone : pickBranchVertex G S L = none) : HasCase4Condition G S L := by
  dsimp only [pickBranchVertex] at hnone
  cases h1 : findCase1Vertex G S L with
  | some _ => rw [h1] at hnone; cases hnone
  | none =>
    rw [h1] at hnone
    cases h2 : findCase2Vertex G S L with
    | some _ => rw [h2] at hnone; cases hnone
    | none =>
      rw [h2] at hnone
      have hc1 : ∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card < 6 := by
        intro v hv hLv
        have hf := List.find?_eq_none.mp h1 v (List.mem_finRange v)
        simp only [Bool.and_eq_true, decide_eq_true_eq, subNbrsSize3FinCount_eq, hv, hLv,
          true_and, not_le] at hf
        exact hf
      have hc2 : ∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card ≠ 5 := by
        intro v hv hLv
        have hf := List.find?_eq_none.mp h2 v (List.mem_finRange v)
        simp only [Bool.and_eq_true, decide_eq_true_eq, subNbrsSize3FinCount_eq, hv, hLv,
          true_and] at hf
        exact hf
      have hc3 : ∀ v ∈ S, (L v).card = 3 → (subListSizeNeighbors G S L 3 v).card = 4 →
          IsTwinBridgeVertex G S L v := by
        intro v hv hLv h4
        have hf := List.find?_eq_none.mp hnone v (List.mem_finRange v)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, subNbrsSize3FinCount_eq,
          hv, hLv, h4, true_and, Bool.not_eq_false] at hf
        exact (isTwinBridgeBool_eq_true_iff G S L v).mp hf
      refine hasCase4Condition_iff.mpr ⟨hL2, hInv, fun v hv hLv ↦ ?_, hc3⟩
      have := hc1 v hv hLv; have := hc2 v hv hLv; omega

end Dispatch

/-! ### 2. Post-Simplification Children List and Basic Invariants -/

section PostChildrenBase

/-- Computable `Fin n` children produced by running `postSimplifyFin` after fixing `v` to each
color `d ∈ [0, 1, 2]`. -/
noncomputable def postBranchChildren {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    List (Finset (Fin n) × (Fin n → Finset (Fin 3))) :=
  ([0, 1, 2] : List (Fin 3)).filterMap fun d ↦
    postSimplifyFin G (S.erase v) (colorUpdate G v d L)

theorem postBranchChildren_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) :
    postBranchChildren G S L v = ([0, 1, 2] : List (Fin 3)).filterMap fun d ↦
      postSimplifyFin G (S.erase v) (colorUpdate G v d L) := by
  rfl

theorem mem_postBranchChildren {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {v : Fin n}
    {ch : Finset (Fin n) × (Fin n → Finset (Fin 3))} :
    ch ∈ postBranchChildren G S L v ↔
      ∃ d : Fin 3, postSimplifyFin G (S.erase v) (colorUpdate G v d L) = some ch := by
  simp only [postBranchChildren, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨d, _, hd⟩; exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩; refine ⟨d, ?_, hd⟩; fin_cases d <;> simp

theorem postBranchChildren_length_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin 3)) (v : Fin n) : (postBranchChildren G S L v).length ≤ 3 :=
  (List.length_filterMap_le _ _).trans (by decide)

theorem postBranchChildren_basic {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {L : Fin n → Finset (Fin 3)} {v : Fin n} (hv : v ∈ S) (hLv : (L v).card = 3)
    (hInv : HasSubgraphRelaxedCondition G S L) :
    (∀ ch ∈ postBranchChildren G S L v,
      ch.1 ⊆ S.erase v ∧ ch.1.card < S.card ∧ (∀ x ∈ ch.1, 2 ≤ (ch.2 x).card) ∧
      (∀ x ∈ ch.1, ¬ SafePostRule G ch.1 ch.2 x) ∧ HasSubgraphRelaxedCondition G ch.1 ch.2) ∧
    (HasSubgraphListColoring G S L ↔
      ∃ ch ∈ postBranchChildren G S L v, HasSubgraphListColoring G ch.1 ch.2) := by
  have huniv : L v = Finset.univ := Finset.eq_univ_of_card (L v) (by simpa using hLv)
  have hcol : HasSubgraphListColoring G S L ↔
      ∃ d : Fin 3, HasSubgraphListColoring G (S.erase v) (colorUpdate G v d L) := by
    have h := hasSubgraphListColoring_iff_exists_colorUpdate (G := G) (L := L) hv
    rw [huniv] at h
    refine h.trans ⟨fun ⟨d, _, hc⟩ ↦ ⟨d, ?_⟩, fun ⟨d, hc⟩ ↦ ⟨d, Finset.mem_univ d, ?_⟩⟩
    · convert hc using 2
    · convert hc using 2
  refine ⟨fun ch hch ↦ ?_, ?_⟩
  · rcases mem_postBranchChildren.mp hch with ⟨d, hd⟩
    have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
    rw [hd] at hsp
    rcases hsp with ⟨hsub, _, _, hnorm, hnopost, _, hrel, _⟩
    have hinv0 : HasSubgraphRelaxedCondition G (S.erase v) (colorUpdate G v d L) := by
      convert hInv.colorUpdate_erase v d using 2
    exact ⟨hsub, lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hv),
      hnorm, hnopost, hrel hinv0⟩
  · rw [hcol]
    constructor
    · rintro ⟨d, hdcol⟩
      have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
      cases hp : postSimplifyFin G (S.erase v) (colorUpdate G v d L) with
      | none => rw [hp] at hsp; exact absurd hdcol hsp
      | some ch =>
        rw [hp] at hsp
        exact ⟨ch, mem_postBranchChildren.mpr ⟨d, hp⟩, hsp.2.2.2.2.2.1.mp hdcol⟩
    · rintro ⟨ch, hch, hcol'⟩
      rcases mem_postBranchChildren.mp hch with ⟨d, hd⟩
      have hsp := postSimplifyFin_spec G (S.erase v) (colorUpdate G v d L)
      rw [hd] at hsp
      exact ⟨d, hsp.2.2.2.2.2.1.mpr hcol'⟩

theorem erase_propDec_eq_fin {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    @Finset.erase (Fin n) (fun a b ↦ Classical.propDecidable (a = b)) S v = S.erase v := by
  congr 1; exact Subsingleton.elim _ _

end PostChildrenBase

end Papers.arxiv_2104_06547
