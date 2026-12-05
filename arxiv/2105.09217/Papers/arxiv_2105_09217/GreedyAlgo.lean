module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2105_09217.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: `(2√3 + ε)`-Factor Greedy Approximation Algorithm for `2`-Dispersion

This module formalizes Section 3 (`\label{section3}`, lines 114–190 of `main.tex`,
`arXiv:2105.09217`):

- Algorithm 1 (`GreedyDispersionAlgorithm`) implemented in
  `Cslib.Algorithms.Lean.TimeM ℕ` with an explicit unit-cost real-RAM distance-operation bound.
- Lemma 3.1: every closed disk of radius `cost₂(OPT) / (2√3 + ε)` contains at
  most two points of `OPT`.
- Lemma 3.2: for `|Sᵢ| < k`, some `pⱼ ∈ OPT` has `|Dⱼ ∩ Sᵢ| < 2` (together
  with the strengthened version selecting `pⱼ ∈ OPT \ Sᵢ` needed for the inductive insertion step).
- Theorem 3.1: for every `ε > 0`, Algorithm 1 produces a `(2√3 + ε)`-factor approximation for the
  Euclidean `2`-dispersion problem in `ℝ²` in polynomial time `O(n⁴)`.
-/

public section

namespace Papers.arxiv_2105_09217

open Cslib.Algorithms.Lean

section GreedyAlgorithmDef

variable {X : Type*} [PseudoMetricSpace X]

private def addTicks {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

/-- Timed evaluation of `dispersionCost 2 S`, charging `|S|² + 1` primitive distance/comparison
operations. -/
noncomputable def evalDispersionCost2M (S : Finset X) : TimeM ℕ ℝ :=
  ⟨dispersionCost 2 S, S.card * S.card + 1⟩

private noncomputable def greedyBestTripleScanM (best : Finset X) (bestVal : ℝ) :
    List (Finset X) → TimeM ℕ (Finset X × ℝ)
  | [] => pure (best, bestVal)
  | T :: ts =>
    let e := evalDispersionCost2M T
    if bestVal < e.ret then
      addTicks (e.time + 1) (greedyBestTripleScanM T e.ret ts)
    else
      addTicks (e.time + 1) (greedyBestTripleScanM best bestVal ts)

/-- Line 1–2 of Algorithm 1: select a `3`-element subset `S₃ ⊆ P` maximizing `dispersionCost 2`. -/
noncomputable def greedyBestTripleM (P : List X) : TimeM ℕ (Finset X) :=
  match chooseFinsets 3 P with
  | [] => pure ∅
  | T₀ :: ts =>
    let e₀ := evalDispersionCost2M T₀
    let res := greedyBestTripleScanM T₀ e₀.ret ts
    ⟨res.ret.1, e₀.time + res.time⟩

private noncomputable def greedyAddScanM (S : Finset X) :
    Option (X × ℝ) → List X → TimeM ℕ (Option (X × ℝ))
  | best, [] => pure best
  | best, q :: qs => by
    classical
    exact if q ∈ S then
      addTicks 1 (greedyAddScanM S best qs)
    else
      let e := evalDispersionCost2M (insert q S)
      match best with
      | none => addTicks (e.time + 1) (greedyAddScanM S (some (q, e.ret)) qs)
      | some (_, bestVal) =>
        if bestVal < e.ret then
          addTicks (e.time + 1) (greedyAddScanM S (some (q, e.ret)) qs)
        else
          addTicks (e.time + 1) (greedyAddScanM S best qs)

/-- One greedy iteration (lines 4–5 of Algorithm 1): add `p ∈ P \ S` maximizing
`dispersionCost 2 (insert p S)`. -/
noncomputable def greedyAddStepM (P : List X) (S : Finset X) : TimeM ℕ (Finset X) := by
  classical
  let scan := greedyAddScanM S none P
  exact match scan.ret with
    | none => ⟨S, scan.time⟩
    | some (p, _) => ⟨insert p S, scan.time⟩

/-- Repeat `greedyAddStepM` for `m` iterations (lines 3–6 of Algorithm 1). -/
noncomputable def greedyAddLoopM (P : List X) : ℕ → Finset X → TimeM ℕ (Finset X)
  | 0, S => pure S
  | m + 1, S => do
    let S' ← greedyAddStepM P S
    greedyAddLoopM P m S'

/-- Algorithm 1 (`GreedyDispersionAlgorithm(P, k)`): choose an optimal `3`-element subset `S₃`
and greedily add `k - 3` points from `P`, each maximizing the resulting `2`-dispersion cost. -/
noncomputable def greedyDispersionAlgorithm (P : List X) (k : ℕ) : TimeM ℕ (Finset X) := do
  let S₃ ← greedyBestTripleM P
  greedyAddLoopM P (k - 3) S₃

private theorem greedyBestTripleScanM_spec (best : Finset X) (bestVal : ℝ)
    (hval : bestVal = dispersionCost 2 best) (ts : List (Finset X)) :
    let res := (greedyBestTripleScanM best bestVal ts).ret
    (res.1 = best ∨ res.1 ∈ ts) ∧
      res.2 = dispersionCost 2 res.1 ∧
      bestVal ≤ res.2 ∧
      ∀ T ∈ ts, dispersionCost 2 T ≤ res.2 := by
  induction ts generalizing best bestVal with
  | nil =>
    refine ⟨Or.inl rfl, hval, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons T ts ih =>
    by_cases hlt : bestVal < dispersionCost 2 T
    · have hstep : (greedyBestTripleScanM best bestVal (T :: ts)).ret =
          (greedyBestTripleScanM T (dispersionCost 2 T) ts).ret := by
        simp [greedyBestTripleScanM, evalDispersionCost2M, addTicks, hlt]
      rw [hstep]
      have ⟨hmem, hresval, hle, hall⟩ := ih T (dispersionCost 2 T) rfl
      refine ⟨?_, hresval, hlt.le.trans hle, ?_⟩
      · rcases hmem with heq | hmem
        · rw [heq]; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem T hmem)
      · intro U hU
        rw [List.mem_cons] at hU
        rcases hU with rfl | hU
        · exact hle
        · exact hall U hU
    · have hstep : (greedyBestTripleScanM best bestVal (T :: ts)).ret =
          (greedyBestTripleScanM best bestVal ts).ret := by
        simp [greedyBestTripleScanM, evalDispersionCost2M, addTicks, hlt]
      rw [hstep]
      have ⟨hmem, hresval, hle, hall⟩ := ih best bestVal hval
      refine ⟨?_, hresval, hle, ?_⟩
      · rcases hmem with heq | hmem
        · rw [heq]; exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem T hmem)
      · intro U hU
        rw [List.mem_cons] at hU
        rcases hU with rfl | hU
        · exact (not_lt.mp hlt).trans hle
        · exact hall U hU

private theorem greedyBestTripleScanM_time (best : Finset X) (bestVal : ℝ)
    (ts : List (Finset X)) (hcard3 : ∀ T ∈ ts, T.card = 3) :
    (greedyBestTripleScanM best bestVal ts).time ≤ 11 * ts.length := by
  induction ts generalizing best bestVal with
  | nil =>
    simp [greedyBestTripleScanM]
  | cons T ts ih =>
    have hT3 : T.card = 3 := hcard3 T (List.mem_cons_self ..)
    have hts3 : ∀ U ∈ ts, U.card = 3 := fun U hU ↦ hcard3 U (List.mem_cons_of_mem T hU)
    by_cases hlt : bestVal < dispersionCost 2 T
    · have htime : (greedyBestTripleScanM best bestVal (T :: ts)).time =
          T.card * T.card + 1 + 1 + (greedyBestTripleScanM T (dispersionCost 2 T) ts).time := by
        simp [greedyBestTripleScanM, evalDispersionCost2M, addTicks, hlt]
      have hih := ih T (dispersionCost 2 T) hts3
      rw [htime, hT3, List.length_cons]
      omega
    · have htime : (greedyBestTripleScanM best bestVal (T :: ts)).time =
          T.card * T.card + 1 + 1 + (greedyBestTripleScanM best bestVal ts).time := by
        simp [greedyBestTripleScanM, evalDispersionCost2M, addTicks, hlt]
      have hih := ih best bestVal hts3
      rw [htime, hT3, List.length_cons]
      omega

/-- Specification of `greedyBestTripleM`: returns a `3`-element subset of `P` maximizing
`dispersionCost 2` among all `3`-element subsets, in at most `11 * P.length ^ 3` ticks. -/
theorem greedyBestTripleM_spec {P : List X} (hnd : P.Nodup) (hP : 3 ≤ P.length) :
    let S₃ := (greedyBestTripleM P).ret
    S₃ ⊆ listToFinset P ∧ S₃.card = 3 ∧
      (∀ T ⊆ listToFinset P, T.card = 3 → dispersionCost 2 T ≤ dispersionCost 2 S₃) ∧
      (greedyBestTripleM P).time ≤ 11 * P.length ^ 3 := by
  have hlen : (chooseFinsets 3 P).length = P.length.choose 3 := length_chooseFinsets 3 P
  have hpos : 0 < (chooseFinsets 3 P).length := by
    rw [hlen]
    exact Nat.choose_pos hP
  cases hch : chooseFinsets 3 P with
  | nil =>
    rw [hch] at hpos
    simp at hpos
  | cons T₀ ts =>
    have hT₀mem : T₀ ∈ chooseFinsets 3 P := by rw [hch]; exact List.mem_cons_self ..
    have hT₀ := mem_chooseFinsets_subset_card hnd hT₀mem
    have hts : ∀ T ∈ ts, (∀ y ∈ T, y ∈ P) ∧ T.card = 3 := fun T hT ↦
      mem_chooseFinsets_subset_card hnd (by rw [hch]; exact List.mem_cons_of_mem T₀ hT)
    have hscan := greedyBestTripleScanM_spec T₀ (dispersionCost 2 T₀) rfl ts
    have htime := greedyBestTripleScanM_time T₀ (dispersionCost 2 T₀) ts (fun T hT ↦ (hts T hT).2)
    simp only [greedyBestTripleM, hch, evalDispersionCost2M]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hscan.1 with heq | hmem
      · rw [heq]; exact fun y hy ↦ mem_listToFinset.mpr (hT₀.1 y hy)
      · exact fun y hy ↦ mem_listToFinset.mpr ((hts _ hmem).1 y hy)
    · rcases hscan.1 with heq | hmem
      · rw [heq]; exact hT₀.2
      · exact (hts _ hmem).2
    · intro T hTP hTcard
      have hTmem : T ∈ T₀ :: ts := by
        rw [← hch]
        exact mem_chooseFinsets_of_subset_card hnd (fun y hy ↦ mem_listToFinset.mp (hTP hy)) hTcard
      rw [List.mem_cons] at hTmem
      rw [← hscan.2.1]
      rcases hTmem with rfl | hTmem
      · exact hscan.2.2.1
      · exact hscan.2.2.2 T hTmem
    · have hchoose_le : P.length.choose 3 ≤ P.length ^ 3 := choose_three_le_pow_three P.length
      have hlen' : ts.length + 1 = P.length.choose 3 := by
        rw [← hlen, hch, List.length_cons]
      rw [hT₀.2]
      omega

private theorem greedyAddScanM_spec [DecidableEq X] (S : Finset X) (qs : List X)
    (best : Option (X × ℝ))
    (hbest : ∀ p v, best = some (p, v) → p ∉ S ∧ v = dispersionCost 2 (insert p S)) :
    let res := (greedyAddScanM S best qs).ret
    (∀ p v, res = some (p, v) →
      ((best = some (p, v) ∨ p ∈ qs) ∧ p ∉ S ∧ v = dispersionCost 2 (insert p S)) ∧
      (∀ p₀ v₀, best = some (p₀, v₀) → v₀ ≤ v) ∧
      (∀ q ∈ qs, q ∉ S → dispersionCost 2 (insert q S) ≤ v)) ∧
    (res = none → best = none ∧ ∀ q ∈ qs, q ∈ S) := by
  induction qs generalizing best with
  | nil =>
    refine ⟨fun p v hres ↦ ?_, fun hnone ↦ ?_⟩
    · simp only [greedyAddScanM, TimeM.ret_pure] at hres
      have ⟨hpnot, hv⟩ := hbest p v hres
      refine ⟨⟨Or.inl hres, hpnot, hv⟩, fun p₀ v₀ hb ↦ ?_, fun _ hq ↦ absurd hq List.not_mem_nil⟩
      rw [hres] at hb
      cases hb
      exact le_rfl
    · simp only [greedyAddScanM, TimeM.ret_pure] at hnone
      exact ⟨hnone, fun _ hq ↦ absurd hq List.not_mem_nil⟩
  | cons q qs ih =>
    classical
    by_cases hqS : q ∈ S
    · have hstep : (greedyAddScanM S best (q :: qs)).ret = (greedyAddScanM S best qs).ret := by
        simp [greedyAddScanM, hqS, addTicks]
      rw [hstep]
      have ⟨hsome, hnone⟩ := ih best hbest
      refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
      · have ⟨⟨hor, hpnot, hv⟩, hb, hqs⟩ := hsome p v hres
        refine ⟨⟨hor.imp id (List.mem_cons_of_mem q), hpnot, hv⟩, hb, fun x hx hxnot ↦ ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hqS hxnot
        · exact hqs x hx hxnot
      · have ⟨hb, hqs⟩ := hnone hn
        refine ⟨hb, fun x hx ↦ ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hqS
        · exact hqs x hx
    · have hcost_eq :
          dispersionCost 2 (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) q S) =
          dispersionCost 2 (insert q S) := by
        congr 1; ext x; simp
      cases best with
      | none =>
        have hstep : (greedyAddScanM S none (q :: qs)).ret =
            (greedyAddScanM S (some (q, dispersionCost 2 (insert q S))) qs).ret := by
          simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks, hcost_eq]
        rw [hstep]
        have ⟨hsome, hnone⟩ := ih (some (q, dispersionCost 2 (insert q S))) (by
          intro p₀ v₀ heq; cases heq; exact ⟨hqS, rfl⟩)
        refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
        · have ⟨⟨hor, hpnot, hv⟩, hb, hqs⟩ := hsome p v hres
          refine ⟨⟨?_, hpnot, hv⟩, (fun _ _ hc ↦ by cases hc), fun x hx hxnot ↦ ?_⟩
          · rcases hor with heq | hmem
            · cases heq; exact Or.inr (List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem q hmem)
          · rw [List.mem_cons] at hx
            rcases hx with hxq | hx
            · subst hxq
              exact hb x (dispersionCost 2 (insert x S)) rfl
            · exact hqs x hx hxnot
        · exfalso; cases (hnone hn).1
      | some pv =>
        rcases pv with ⟨p₀, v₀⟩
        by_cases hlt : v₀ < dispersionCost 2 (insert q S)
        · have hstep : (greedyAddScanM S (some (p₀, v₀)) (q :: qs)).ret =
              (greedyAddScanM S (some (q, dispersionCost 2 (insert q S))) qs).ret := by
            simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks, hcost_eq, hlt]
          rw [hstep]
          have ⟨hsome, hnone⟩ := ih (some (q, dispersionCost 2 (insert q S))) (by
            intro p' v' heq; cases heq; exact ⟨hqS, rfl⟩)
          refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
          · have ⟨⟨hor, hpnot, hv⟩, hb, hqs⟩ := hsome p v hres
            refine ⟨⟨?_, hpnot, hv⟩, fun p₁ v₁ h1 ↦ ?_, fun x hx hxnot ↦ ?_⟩
            · rcases hor with heq | hmem
              · cases heq; exact Or.inr (List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_of_mem q hmem)
            · cases h1
              exact hlt.le.trans (hb q (dispersionCost 2 (insert q S)) rfl)
            · rw [List.mem_cons] at hx
              rcases hx with hxq | hx
              · subst hxq
                exact hb x (dispersionCost 2 (insert x S)) rfl
              · exact hqs x hx hxnot
          · exfalso; cases (hnone hn).1
        · have hstep : (greedyAddScanM S (some (p₀, v₀)) (q :: qs)).ret =
              (greedyAddScanM S (some (p₀, v₀)) qs).ret := by
            simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks, hcost_eq, hlt]
          rw [hstep]
          have ⟨hsome, hnone⟩ := ih (some (p₀, v₀)) hbest
          refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
          · have ⟨⟨hor, hpnot, hv⟩, hb, hqs⟩ := hsome p v hres
            refine ⟨⟨hor.imp id (List.mem_cons_of_mem q), hpnot, hv⟩, hb, fun x hx hxnot ↦ ?_⟩
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact (not_lt.mp hlt).trans (hb p₀ v₀ rfl)
            · exact hqs x hx hxnot
          · exfalso; cases (hnone hn).1

private theorem greedyAddScanM_time (S : Finset X) (best : Option (X × ℝ)) (qs : List X) :
    (greedyAddScanM S best qs).time ≤ qs.length * ((S.card + 1) ^ 2 + 2) := by
  induction qs generalizing best with
  | nil =>
    simp [greedyAddScanM]
  | cons q qs ih =>
    classical
    by_cases hqS : q ∈ S
    · have htime : (greedyAddScanM S best (q :: qs)).time =
          1 + (greedyAddScanM S best qs).time := by
        simp [greedyAddScanM, hqS, addTicks]
      rw [htime, List.length_cons]
      have hih := ih best
      nlinarith
    · have hcard : (insert q S).card = S.card + 1 := Finset.card_insert_of_notMem hqS
      cases best with
      | none =>
        have htime : (greedyAddScanM S none (q :: qs)).time =
            ((insert q S).card * (insert q S).card + 1) + 1 +
              (greedyAddScanM S (some (q, dispersionCost 2 (insert q S))) qs).time := by
          simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks]
        rw [htime, hcard, List.length_cons]
        have hih := ih (some (q, dispersionCost 2 (insert q S)))
        nlinarith
      | some pv =>
        rcases pv with ⟨p₀, v₀⟩
        by_cases hlt : v₀ < dispersionCost 2 (insert q S)
        · have htime : (greedyAddScanM S (some (p₀, v₀)) (q :: qs)).time =
              ((insert q S).card * (insert q S).card + 1) + 1 +
                (greedyAddScanM S (some (q, dispersionCost 2 (insert q S))) qs).time := by
            simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks, hlt]
          rw [htime, hcard, List.length_cons]
          have hih := ih (some (q, dispersionCost 2 (insert q S)))
          nlinarith
        · have htime : (greedyAddScanM S (some (p₀, v₀)) (q :: qs)).time =
              ((insert q S).card * (insert q S).card + 1) + 1 +
                (greedyAddScanM S (some (p₀, v₀)) qs).time := by
            simp [greedyAddScanM, hqS, evalDispersionCost2M, addTicks, hlt]
          rw [htime, hcard, List.length_cons]
          have hih := ih (some (p₀, v₀))
          nlinarith

/-- Specification of one greedy addition step `greedyAddStepM`. -/
theorem greedyAddStepM_spec [DecidableEq X] {P : List X} (hnd : P.Nodup) {S : Finset X}
    (hsub : S ⊆ listToFinset P) (hcard : S.card < P.length) :
    let S' := (greedyAddStepM P S).ret
    S ⊆ S' ∧ S' ⊆ listToFinset P ∧ S'.card = S.card + 1 ∧
      (∀ q ∈ listToFinset P, q ∉ S → dispersionCost 2 (insert q S) ≤ dispersionCost 2 S') ∧
      (greedyAddStepM P S).time ≤ P.length * ((S.card + 1) ^ 2 + 2) := by
  have hscan := greedyAddScanM_spec S P none (fun _ _ h ↦ by cases h)
  have htime := greedyAddScanM_time S none P
  cases hres : (greedyAddScanM S none P).ret with
  | none =>
    exfalso
    have hall := (hscan.2 hres).2
    have hPsub : listToFinset P ⊆ S := fun x hx ↦ hall x (mem_listToFinset.mp hx)
    have hle := Finset.card_le_card hPsub
    rw [card_listToFinset_of_nodup hnd] at hle
    omega
  | some pv =>
    rcases pv with ⟨p, v⟩
    have ⟨⟨hor, hpnot, hv⟩, _, hmax⟩ := hscan.1 p v hres
    have hpP : p ∈ P := hor.resolve_left (fun h ↦ by cases h)
    have hret : (greedyAddStepM P S).ret = insert p S := by
      simp only [greedyAddStepM, hres]
      ext x
      simp
    have hstepTime : (greedyAddStepM P S).time = (greedyAddScanM S none P).time := by
      simp [greedyAddStepM, hres]
    rw [hret, hstepTime]
    refine ⟨Finset.subset_insert p S, Finset.insert_subset (mem_listToFinset.mpr hpP) hsub,
      Finset.card_insert_of_notMem hpnot, fun q hq hqnot ↦ ?_, htime⟩
    rw [← hv]
    exact hmax q (mem_listToFinset.mp hq) hqnot

/-- Time bound for `greedyAddLoopM`: `m` steps starting from `S` with `S.card + m ≤ P.length`
take at most `m * P.length * (P.length ^ 2 + 2)` ticks. -/
theorem greedyAddLoopM_spec {P : List X} (hnd : P.Nodup) (m : ℕ) {S : Finset X}
    (hsub : S ⊆ listToFinset P) (hcard : S.card + m ≤ P.length) :
    let S' := (greedyAddLoopM P m S).ret
    S' ⊆ listToFinset P ∧ S'.card = S.card + m ∧
      (greedyAddLoopM P m S).time ≤ m * (P.length * (P.length ^ 2 + 2)) := by
  classical
  induction m generalizing S with
  | zero =>
    simp [greedyAddLoopM, hsub]
  | succ m ih =>
    have hstep := greedyAddStepM_spec hnd hsub (by omega)
    have hih := ih hstep.2.1 (by omega)
    simp only [greedyAddLoopM, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨hih.1, ?_, ?_⟩
    · rw [hih.2.1, hstep.2.2.1]; omega
    · have hsq : (S.card + 1) ^ 2 + 2 ≤ P.length ^ 2 + 2 := by
        have h1 : S.card + 1 ≤ P.length := by omega
        nlinarith
      have h1 : P.length * ((S.card + 1) ^ 2 + 2) ≤ P.length * (P.length ^ 2 + 2) :=
        Nat.mul_le_mul_left P.length hsq
      have h2 := hstep.2.2.2.2.trans h1
      have h3 := hih.2.2
      rw [Nat.succ_mul]
      omega

end GreedyAlgorithmDef

section Section3Results

/-- **Lemma 3.1** (`\label{lemma01}`, `main.tex:144`): for any `ε > 0`, optimal `2`-dispersion
solution `S*` of size `k ≥ 3`, and any point `p ∈ ℝ²`, the closed disk of radius
`cost₂(S*) / (2√3 + ε)` centered at `p` contains at most `2` points of `S*`. -/
theorem lemma_closedDisk_inter_opt_card_le_two
    {P Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 3 ≤ k)
    (hopt : IsOptimalDispersion 2 P k Sstar) {ε : ℝ} (hε : 0 < ε)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (closedDiskPoints p (dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)) Sstar).card ≤ 2 := by
  have hpos : 0 < dispersionCost 2 Sstar :=
    dispersionCost_pos (by omega) (by rw [hopt.card_eq]; exact hk)
  have hden : 0 < 2 * Real.sqrt 3 + ε := by positivity
  have hr : 0 ≤ dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) := (div_pos hpos hden).le
  have hlt : 2 * Real.sqrt 3 * (dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)) <
      dispersionCost 2 Sstar := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  exact closedDiskPoints_card_le_two_of_twoDisp_lt hr hlt

/-- **Lemma 3.2** (`\label{lemma02}`, `main.tex:170`): for any `S ⊆ P` with `|S| < k` and `ε > 0`,
there exists `pⱼ ∈ S*` whose closed disk of radius `cost₂(S*) / (2√3 + ε)` contains fewer than
`2` points of `S`. -/
theorem lemma_exists_opt_disk_inter_card_lt_two
    {P Sstar S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 3 ≤ k)
    (hopt : IsOptimalDispersion 2 P k Sstar) (hcard : S.card < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Sstar,
      (closedDiskPoints q (dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)) S).card < 2 := by
  classical
  set r := dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)
  have hcard' : S.card < Sstar.card := by rw [hopt.card_eq]; exact hcard
  have hres := exists_mem_card_filter_lt_of_bipartite (S := S) (Sstar := Sstar)
    (R := fun u v ↦ dist u v ≤ r) (d := 2) (by omega) hcard'
    (fun u v ↦ by rw [dist_comm])
    (fun u _ ↦ by
      have heq : Sstar.filter (fun v ↦ dist u v ≤ r) = closedDiskPoints u r Sstar := by
        ext v; simp [mem_closedDiskPoints]
      rw [heq]
      exact lemma_closedDisk_inter_opt_card_le_two hk hopt hε u)
  rcases hres with ⟨q, hq, hlt⟩
  refine ⟨q, hq, ?_⟩
  have heq : closedDiskPoints q r S = S.filter (fun u ↦ dist q u ≤ r) := by
    ext u; simp [mem_closedDiskPoints]
  rw [heq]
  exact hlt

/-- Strengthened companion to Lemma 3.2 used in the inductive step of Theorem 3.1: there exists an
optimal point `pⱼ ∈ S* \ S` (not yet in `S`) whose closed disk of radius `cost₂(S*) / (2√3 + ε)`
contains fewer than `2` points of `S`. -/
theorem exists_opt_sdiff_disk_inter_card_lt_two
    {P Sstar S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 3 ≤ k)
    (hopt : IsOptimalDispersion 2 P k Sstar) (hcard : S.card < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Sstar, q ∉ S ∧
      (closedDiskPoints q (dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)) S).card < 2 := by
  set r := dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε)
  have hpos : 0 < dispersionCost 2 Sstar :=
    dispersionCost_pos (by omega) (by rw [hopt.card_eq]; exact hk)
  have hden : 0 < 2 * Real.sqrt 3 + ε := by positivity
  have hr : 0 ≤ r := (div_pos hpos hden).le
  have h3lt : (3 : ℝ) < 2 * Real.sqrt 3 := by
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h3r : 3 * r < dispersionCost 2 Sstar := by
    dsimp [r]
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  exact exists_mem_sdiff_card_closedDiskPoints_lt_two hr (by rw [hopt.card_eq]; exact hcard) h3r
    (fun u ↦ lemma_closedDisk_inter_opt_card_le_two hk hopt hε u)

private theorem greedyAddLoopM_preserves_approx
    {P : List (EuclideanSpace ℝ (Fin 2))} (hnd : P.Nodup)
    {Sstar : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (hk : 3 ≤ k)
    (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar) {ε : ℝ} (hε : 0 < ε)
    (m : ℕ) {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : S ⊆ listToFinset P) (hcard3 : 3 ≤ S.card) (hcardk : S.card + m ≤ k)
    (hcost : dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤ dispersionCost 2 S) :
    dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤
      dispersionCost 2 (greedyAddLoopM P m S).ret := by
  induction m generalizing S with
  | zero =>
    simpa [greedyAddLoopM] using hcost
  | succ m ih =>
    classical
    have hkn : k ≤ P.length := by
      have h1 := Finset.card_le_card hopt.subset
      rw [hopt.card_eq, card_listToFinset_of_nodup hnd] at h1
      exact h1
    have hstep := greedyAddStepM_spec hnd hsub (by omega)
    obtain ⟨q, hqSstar, hqnotS, hdisk⟩ :=
      exists_opt_sdiff_disk_inter_card_lt_two (S := S) hk hopt (by omega) hε
    have hqP : q ∈ listToFinset P := hopt.subset hqSstar
    have hins : dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤ dispersionCost 2 (insert q S) :=
      dispersionCost_two_insert_ge_of_closedDiskPoints_le_one hcard3 hcost hqnotS (by omega)
    have hnext : dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤
        dispersionCost 2 (greedyAddStepM P S).ret :=
      hins.trans (hstep.2.2.2.1 q hqP hqnotS)
    simp only [greedyAddLoopM, TimeM.ret_bind]
    exact ih hstep.2.1 (by rw [hstep.2.2.1]; omega) (by rw [hstep.2.2.1]; omega) hnext

/-- **Theorem 3.1** (`main.tex:134`): for any `ε > 0`, Algorithm 1 (`greedyDispersionAlgorithm`)
returns a `k`-element subset `Sₖ ⊆ P` achieving a `(2√3 + ε)`-factor approximation for the
Euclidean `2`-dispersion problem in `ℝ²` within polynomial time `O(n⁴)` (specifically at most
`14 * n⁴` operations). -/
theorem theorem_greedyDispersionAlgorithm_approx
    {P : List (EuclideanSpace ℝ (Fin 2))} (hnd : P.Nodup) {k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ P.length)
    {Sstar : Finset (EuclideanSpace ℝ (Fin 2))}
    (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar)
    {ε : ℝ} (hε : 0 < ε) :
    let res := greedyDispersionAlgorithm P k
    res.ret ⊆ listToFinset P ∧ res.ret.card = k ∧
      0 < dispersionCost 2 res.ret ∧
      dispersionCost 2 Sstar ≤ (2 * Real.sqrt 3 + ε) * dispersionCost 2 res.ret ∧
      res.time ≤ 14 * P.length ^ 4 := by
  classical
  have hP3 : 3 ≤ P.length := hk3.trans hkn
  have hbest := greedyBestTripleM_spec hnd hP3
  have hloop := greedyAddLoopM_spec hnd (k - 3) hbest.1 (by rw [hbest.2.1]; omega)
  have hden : 0 < 2 * Real.sqrt 3 + ε := by positivity
  -- Base case `i = 3`: `S₃` maximizes `cost₂` over all `3`-subsets, so `cost₂(S₃) ≥ cost₂(S*)`.
  obtain ⟨s₀, sᵣ, sₜ, hsol⟩ :=
    exists_isTwoSolutionPoint (S := Sstar) (by rw [hopt.card_eq]; exact hk3)
  have hS₃opt_sub : ({s₀, sᵣ, sₜ} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ listToFinset P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hopt.subset hsol.mem_s₀
    · exact hopt.subset hsol.mem_sᵣ
    · exact hopt.subset hsol.mem_sₜ
  have hS₃opt_card : ({s₀, sᵣ, sₜ} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hsol.sᵣ_ne_s₀.symm, hsol.sₜ_ne_s₀.symm]),
      Finset.card_pair hsol.sᵣ_ne_sₜ]
  have hbase_opt : dispersionCost 2 Sstar ≤ dispersionCost 2 (greedyBestTripleM P).ret := by
    rw [← hsol.dispersionCost_triple]
    exact hbest.2.2.1 _ hS₃opt_sub hS₃opt_card
  have h1le : (1 : ℝ) ≤ 2 * Real.sqrt 3 + ε := by
    have hsq : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hbase : dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤
      dispersionCost 2 (greedyBestTripleM P).ret := by
    have hnn := dispersionCost_nonneg 2 Sstar
    have hdiv : dispersionCost 2 Sstar / (2 * Real.sqrt 3 + ε) ≤ dispersionCost 2 Sstar :=
      div_le_self hnn h1le
    exact hdiv.trans hbase_opt
  -- Inductive step: `k - 3` greedy additions preserve `cost₂(Sᵢ) ≥ cost₂(S*) / (2√3 + ε)`.
  have happrox := greedyAddLoopM_preserves_approx hnd hk3 hopt hε (k - 3) hbest.1
    (by rw [hbest.2.1]) (by rw [hbest.2.1]; omega) hbase
  simp only [greedyDispersionAlgorithm, TimeM.ret_bind, TimeM.time_bind]
  refine ⟨hloop.1, by rw [hloop.2.1, hbest.2.1]; omega, ?_, ?_, ?_⟩
  · exact dispersionCost_pos (by omega) (by rw [hloop.2.1, hbest.2.1]; omega)
  · rw [div_le_iff₀ hden] at happrox
    linarith
  · have ht1 : (greedyBestTripleM P).time ≤ 11 * P.length ^ 3 := hbest.2.2.2
    have ht2 : (greedyAddLoopM P (k - 3) (greedyBestTripleM P).ret).time ≤
        (k - 3) * (P.length * (P.length ^ 2 + 2)) := hloop.2.2
    have hn1 : 1 ≤ P.length := by omega
    have hkm : k - 3 ≤ P.length := by omega
    have ht2' : (k - 3) * (P.length * (P.length ^ 2 + 2)) ≤
        P.length * (P.length * (P.length ^ 2 + 2)) :=
      Nat.mul_le_mul_right _ hkm
    have h1 : P.length ^ 3 ≤ P.length ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
    have h2 : P.length ^ 2 ≤ P.length ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
    have h3 : P.length * (P.length * (P.length ^ 2 + 2)) =
        P.length ^ 4 + 2 * P.length ^ 2 := by ring
    omega

end Section3Results

end Papers.arxiv_2105_09217
