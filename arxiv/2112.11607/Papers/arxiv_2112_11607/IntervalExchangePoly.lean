module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.IntervalExchangeTerm
import Papers.arxiv_2112_11607.IntervalExchangePolyStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# Section 6.4 (continued): Polynomial-Time Complexity of Iterated Integer Interval Exchange

This module proves **Theorem 28 (`thm:integer-exchange`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `Papers.arxiv_2112_11607.IntIntervalExchange.isValidBool`: executable polynomial-time validator
  deciding `IntIntervalExchange.Valid`.
* `Papers.arxiv_2112_11607.solveIIETChecked`: guarded polynomial-time solver equal to `solveIIET`
  on all valid instances `(I, x, n)` with `x < I.domainSize`.
* `Papers.arxiv_2112_11607.thm_integer_exchange`: the iterated integer interval exchange
  transformation problem is solvable in polynomial time.
-/

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 1: Validity checker and guarded solver -/

/-- Executable validator deciding `IntIntervalExchange.Valid`. -/
public def IntIntervalExchange.isValidBool (I : IntIntervalExchange) : Bool :=
  I.lens.all (fun l => decide (0 < l)) &&
  decide (I.bot.length = I.lens.length) &&
  (List.range I.lens.length).all (fun i => I.bot.contains i)

private theorem isValidBool_iff_valid (I : IntIntervalExchange) :
    I.isValidBool = true ↔ I.Valid := by
  unfold IntIntervalExchange.isValidBool; simp only [IntIntervalExchange.Valid_def]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_eq_mem,
    List.mem_range]
  constructor
  · rintro ⟨⟨hpos, hlen⟩, hcov⟩
    have hsub : (List.range I.lens.length).toFinset ⊆ I.bot.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hcov x (List.mem_range.mp hx)
    have hcard_r : (List.range I.lens.length).toFinset.card = I.lens.length := by
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    have hcard_b : I.bot.toFinset.card ≤ I.lens.length := by
      rw [← hlen]; exact List.toFinset_card_le I.bot
    have hcard_eq : I.bot.toFinset.card = I.bot.length := by
      have := Finset.card_le_card hsub
      omega
    have hdedup : I.bot.dedup = I.bot :=
      (List.dedup_sublist I.bot).eq_of_length (by rw [← List.card_toFinset]; exact hcard_eq)
    have hnd_bot : I.bot.Nodup := hdedup ▸ List.nodup_dedup I.bot
    have hfin_eq : I.bot.toFinset = (List.range I.lens.length).toFinset :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hperm : I.bot.Perm (List.range I.lens.length) :=
      (List.perm_ext_iff_of_nodup hnd_bot List.nodup_range).mpr fun a => by
        simpa only [← List.mem_toFinset] using iff_of_eq (congrArg (a ∈ ·) hfin_eq)
    exact ⟨hperm, hpos⟩
  · rintro ⟨hperm, hpos⟩
    refine ⟨⟨hpos, ?_⟩, fun i hi => ?_⟩
    · rw [hperm.length_eq, List.length_range]
    · exact hperm.mem_iff.mpr (List.mem_range.mpr hi)

/-- Initial `RVState` that immediately marks invalid inputs as `done = true`. -/
@[expose] public def initChecked (I : IntIntervalExchange) (x n : ℕ) : RVState :=
  { iet := I.toWeighted
    x := x
    rem := n
    done := !(I.isValidBool && decide (x < I.domainSize))
    stack := [] }

/-- Guarded polynomial-time solver for iterated integer interval exchange transformations. -/
@[expose] public def solveIIETChecked (I : IntIntervalExchange) (x n : ℕ) : ℕ :=
  let budget := rvStepBudget I.lens.length I.domainSize
  let final := rvStep^[budget] (initChecked I x n)
  (unwindStack final.stack (final.x, final.rem)).1

private theorem solveIIETChecked_eq_iterate (I : IntIntervalExchange) (x n : ℕ)
    (hV : I.Valid) (hx : x < I.domainSize) :
    solveIIETChecked I x n = I.eval^[n] x := by
  have hv : I.isValidBool = true := (isValidBool_iff_valid I).mpr hV
  have hinit : initChecked I x n =
      { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] } := by
    simp [initChecked, hv, hx]
  simpa [solveIIETChecked, solveIIET_def, hinit] using solveIIET_eq_iterate I hV x n hx

public theorem computableInPolyTime_rvStep :
    ComputableInPolyTime rvStep encRVState encRVState := by
  have hdone : ComputableInPolyTime (fun st : RVState => st.done) encRVState encBool := by
    fun_prop
  have hT : ComputableInPolyTime (fun st : RVState => st.iet) encRVState encWeightedIIET := by
    fun_prop
  have htop : ComputableInPolyTime (fun st : RVState => st.iet.top) encRVState (encList encNat) :=
    by fun_prop
  have hbot : ComputableInPolyTime (fun st : RVState => st.iet.bot) encRVState (encList encNat) :=
    by fun_prop
  have hlens : ComputableInPolyTime (fun st : RVState => st.iet.lens)
      encRVState (encList encNat) := by fun_prop
  have hx : ComputableInPolyTime (fun st : RVState => st.x) encRVState encNat := by fun_prop
  have hrem : ComputableInPolyTime (fun st : RVState => st.rem) encRVState encNat := by fun_prop
  have hstk : ComputableInPolyTime (fun st : RVState => st.stack)
      encRVState (encList encUndoRec) := by fun_prop
  have hempAny := ComputableInPolyTime.bool_or.comp
    (((ComputableInPolyTime.listIsEmpty' encNat).comp htop).prod
      ((ComputableInPolyTime.listIsEmpty' encNat).comp hbot))
  have hstDone := computableInPolyTime_mkRVState hT hx hrem
    (ComputableInPolyTime.const (encOut := encBool) true) hstk
  have haId : ComputableInPolyTime (fun st : RVState => st.iet.top.reverse.headD 0)
      encRVState encNat :=
    (ComputableInPolyTime.headD (encA := encNat) 0).comp
      ((ComputableInPolyTime.listReverse encNat).comp htop)
  have hbId : ComputableInPolyTime (fun st : RVState => st.iet.bot.reverse.headD 0)
      encRVState encNat :=
    (ComputableInPolyTime.headD (encA := encNat) 0).comp
      ((ComputableInPolyTime.listReverse encNat).comp hbot)
  have ha := (computableInPolyTime_natGetD 0).comp (hlens.prod haId)
  have hb := (computableInPolyTime_natGetD 0).comp (hlens.prod hbId)
  have hS := computableInPolyTime_sumLens.comp
    (hlens.prod (computableInPolyTime_suffixAfter.comp (hbot.prod haId)))
  have hTT := computableInPolyTime_sumLens.comp
    (hlens.prod (computableInPolyTime_suffixAfter.comp (htop.prod hbId)))
  have htopAccCond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_lt.comp (hS.prod ha)).prod
      (ComputableInPolyTime.binary_pos.comp hS))
  have hbotAccCond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_lt.comp (hTT.prod hb)).prod
      (ComputableInPolyTime.binary_pos.comp hTT))
  have hall := ComputableInPolyTime.ite hdone .id'
    (ComputableInPolyTime.ite hempAny hstDone
      (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' haId hbId)
        (computableInPolyTime_rvSameFn.comp
          ((.id' : ComputableInPolyTime id encRVState encRVState).prod haId))
        (ComputableInPolyTime.ite htopAccCond
          (computableInPolyTime_rvTopAccFn.comp
            ((.id' : ComputableInPolyTime id encRVState encRVState).prod haId))
          (ComputableInPolyTime.ite hbotAccCond
            (computableInPolyTime_rvBotAccFn.comp
              ((.id' : ComputableInPolyTime id encRVState encRVState).prod hbId))
            (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' ha hb)
              (computableInPolyTime_rvEqFn.comp
                (((.id' : ComputableInPolyTime id encRVState encRVState).prod haId).prod hbId))
              (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt.comp (hb.prod ha))
                (computableInPolyTime_rvBltFn.comp
                  (((.id' : ComputableInPolyTime id encRVState encRVState).prod haId).prod hbId))
                (computableInPolyTime_rvAltFn.comp
                  (((.id' : ComputableInPolyTime id encRVState encRVState).prod
                    haId).prod hbId))))))))
  refine hall.of_enc_eq fun st => congrArg encRVState ?_
  dsimp only [Function.comp_def, id_eq]
  simp only [rvStep_def]
  by_cases hd : st.done = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases htopL : st.iet.top.getLast? with
    | none =>
      have ht0 : st.iet.top = [] := List.getLast?_eq_none_iff.mp htopL
      simp [ht0]
    | some aId =>
      cases hbotL : st.iet.bot.getLast? with
      | none =>
        have hb0 : st.iet.bot = [] := List.getLast?_eq_none_iff.mp hbotL
        simp [hb0]
      | some bId =>
        have htne : st.iet.top ≠ [] := fun h => by simp [h] at htopL
        have hbne : st.iet.bot ≠ [] := fun h => by simp [h] at hbotL
        have hempT : st.iet.top.isEmpty = false := by
          cases h : st.iet.top with
          | nil => exact absurd h htne
          | cons _ _ => rfl
        have hempB : st.iet.bot.isEmpty = false := by
          cases h : st.iet.bot with
          | nil => exact absurd h hbne
          | cons _ _ => rfl
        have ha_eq : st.iet.top.reverse.headD 0 = aId := by
          have := List.head?_reverse (l := st.iet.top)
          rw [htopL] at this
          cases hr : st.iet.top.reverse with
          | nil => simp only [hr, List.head?_nil, reduceCtorEq] at this
          | cons hd _ => simp only [hr, List.head?_cons, Option.some.injEq] at this; exact this
        have hb_eq : st.iet.bot.reverse.headD 0 = bId := by
          have := List.head?_reverse (l := st.iet.bot)
          rw [hbotL] at this
          cases hr : st.iet.bot.reverse with
          | nil => simp only [hr, List.head?_nil, reduceCtorEq] at this
          | cons hd _ => simp only [hr, List.head?_cons, Option.some.injEq] at this; exact this
        simp only [hempT, hempB, ha_eq, hb_eq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : aId = bId
        · simp only [hs, decide_true, ↓reduceIte, rvSameFn_def]
        · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum <
              st.iet.lens.getD aId 0 ∧
              0 < ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum
          · simp only [gt_iff_lt, h1, decide_true, Bool.and_self, ↓reduceIte]; rfl
          · have h1f : (decide (((suffixAfter st.iet.bot aId).map fun i =>
                st.iet.lens.getD i 0).sum < st.iet.lens.getD aId 0) &&
                decide (0 < ((suffixAfter st.iet.bot aId).map fun i =>
                  st.iet.lens.getD i 0).sum)) = false := by
              rw [Bool.and_eq_false_iff]; by_cases ha1 : ((suffixAfter st.iet.bot aId).map
                  fun i => st.iet.lens.getD i 0).sum < st.iet.lens.getD aId 0
              · right; rw [decide_eq_false_iff_not]; omega
              · left; rw [decide_eq_false_iff_not]; exact ha1
            simp only [gt_iff_lt, h1, h1f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum <
                st.iet.lens.getD bId 0 ∧
                0 < ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum
            · simp only [h2, decide_true, Bool.and_self, ↓reduceIte]; rfl
            · have h2f : (decide (((suffixAfter st.iet.top bId).map fun i =>
                  st.iet.lens.getD i 0).sum < st.iet.lens.getD bId 0) &&
                  decide (0 < ((suffixAfter st.iet.top bId).map fun i =>
                    st.iet.lens.getD i 0).sum)) = false := by
                rw [Bool.and_eq_false_iff]; by_cases hb1 : ((suffixAfter st.iet.top bId).map
                    fun i => st.iet.lens.getD i 0).sum < st.iet.lens.getD bId 0
                · right; rw [decide_eq_false_iff_not]; omega
                · left; rw [decide_eq_false_iff_not]; exact hb1
              simp only [h2, h2f, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : st.iet.lens.getD aId 0 = st.iet.lens.getD bId 0
              · simp only [h3, decide_true, ↓reduceIte, rvEqFn_def]
              · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : st.iet.lens.getD bId 0 < st.iet.lens.getD aId 0
                · simp only [h4, decide_true, ↓reduceIte]; rfl
                · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem computableInPolyTime_applyUndo :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => applyUndo p.1 p.2)
      (encPair (encPair encNat encNat) encUndoRec) (encPair encNat encNat) := by
  let encIn := encPair (encPair encNat encNat) encUndoRec
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => p.1)
      encIn (encPair encNat encNat) := by fun_prop
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => p.1.1) encIn encNat := by fun_prop
  have hrem : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => p.1.2) encIn encNat := by
    fun_prop
  have htup : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => undoRecTuple p.2)
      encIn encUndoTuple :=
    computableInPolyTime_undoRecTuple.comp (ComputableInPolyTime.snd _ _)
  let encE4 := encPair encNat (encPair encNat (encPair encNat encNat))
  let encE2 := encPair encNat encNat
  have htag : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).1)
      encIn (encFinEnum (Fin 3)) :=
    (ComputableInPolyTime.fst _ _).comp htup
  have hr1 := (ComputableInPolyTime.snd _ _).comp htup
  have hes4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.1)
      encIn (encList encE4) := (ComputableInPolyTime.fst _ _).comp hr1
  have hr2 := (ComputableInPolyTime.snd _ _).comp hr1
  have hes2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.1)
      encIn (encList encE2) := (ComputableInPolyTime.fst _ _).comp hr2
  have hr3 := (ComputableInPolyTime.snd _ _).comp hr2
  have hf1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.2.1)
      encIn encNat := (ComputableInPolyTime.fst _ _).comp hr3
  have hr4 := (ComputableInPolyTime.snd _ _).comp hr3
  have hf2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.2.2.1)
      encIn encNat := (ComputableInPolyTime.fst _ _).comp hr4
  have hr5 := (ComputableInPolyTime.snd _ _).comp hr4
  have hf3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.2.2.2.1)
      encIn encNat := (ComputableInPolyTime.fst _ _).comp hr5
  have hr6 := (ComputableInPolyTime.snd _ _).comp hr5
  have hf4 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.2.2.2.2.1)
      encIn encNat := (ComputableInPolyTime.fst _ _).comp hr6
  have hf5 : ComputableInPolyTime (fun p : (ℕ × ℕ) × UndoRec => (undoRecTuple p.2).2.2.2.2.2.2.2)
      encIn encNat := (ComputableInPolyTime.snd _ _).comp hr6
  -- Tag 0 (`topAcc`): filter `es4`, take headD
  have htest4 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ × ℕ × ℕ) =>
        decide (q.2.1 ≤ q.1.1.1 ∧ q.1.1.1 < q.2.1 + q.2.2.1))
      (encPair encIn encE4) encBool := by
    let encQ := encPair encIn encE4
    have hqX : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ × ℕ × ℕ) => q.1.1.1)
        encQ encNat := by fun_prop
    have hqS : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ × ℕ × ℕ) => q.2.1)
        encQ encNat := by fun_prop
    have hqL : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ × ℕ × ℕ) => q.2.2.1)
        encQ encNat := by fun_prop
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.binary_le' hqS hqX).prod
        (ComputableInPolyTime.binary_lt.comp
          (hqX.prod (ComputableInPolyTime.binary_add' hqS hqL))))).of_enc_eq fun q =>
      congrArg encBool (by simp [Bool.decide_and])
  have hfilt4 := ComputableInPolyTime.filterWith htest4 .id' hes4
  have hemp4 := (ComputableInPolyTime.listIsEmpty' encE4).comp hfilt4
  have hhd4 := (ComputableInPolyTime.headD (encA := encE4) (0, 0, 0, 0)).comp hfilt4
  have hs4 := (ComputableInPolyTime.fst _ _).comp hhd4
  have hbp4 := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hhd4))
  have hwJ4 := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hhd4))
  have hx1_4 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx hs4) hbp4
  have hrem1_4 := ComputableInPolyTime.binary_sub' hrem hwJ4
  have ht4 := ComputableInPolyTime.binary_div' hrem1_4 hf2
  have hbr0 := ComputableInPolyTime.ite hemp4 hp
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_le' hwJ4 hrem)
      ((ComputableInPolyTime.binary_sub' hx1_4 (ComputableInPolyTime.binary_mul' ht4 hf1)).prod
        (ComputableInPolyTime.binary_mod' hrem1_4 hf2))
      hp)
  -- Tag 1 (`botAcc`): filter `es2`
  have htest2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ) =>
        decide (q.2.1 ≤ q.1.1.1 ∧ q.1.1.1 < q.2.1 + q.2.2))
      (encPair encIn encE2) encBool := by
    let encQ := encPair encIn encE2
    have hqX : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ) => q.1.1.1)
        encQ encNat := by fun_prop
    have hqS : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ) => q.2.1)
        encQ encNat := by fun_prop
    have hqL : ComputableInPolyTime (fun q : ((ℕ × ℕ) × UndoRec) × (ℕ × ℕ) => q.2.2)
        encQ encNat := by fun_prop
    exact (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.binary_le' hqS hqX).prod
        (ComputableInPolyTime.binary_lt.comp
          (hqX.prod (ComputableInPolyTime.binary_add' hqS hqL))))).of_enc_eq fun q =>
      congrArg encBool (by simp [Bool.decide_and])
  have hfilt2 := ComputableInPolyTime.filterWith htest2 .id' hes2
  have hemp2 := (ComputableInPolyTime.listIsEmpty' encE2).comp hfilt2
  have ht2 := ComputableInPolyTime.binary_min' hf3 (ComputableInPolyTime.binary_div' hrem hf2)
  have hbr1 := ComputableInPolyTime.ite hemp2 hp
    ((ComputableInPolyTime.binary_add' hx (ComputableInPolyTime.binary_mul' ht2 hf1)).prod
      (ComputableInPolyTime.binary_sub' hrem (ComputableInPolyTime.binary_mul' ht2 hf2)))
  -- Tag 2 (`single`)
  have hin2 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_le' hf1 hx).prod
      (ComputableInPolyTime.binary_lt.comp
        (hx.prod (ComputableInPolyTime.binary_add' hf1 hf2))))
  have hbr2 := ComputableInPolyTime.ite hin2
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_le' hf5 hrem)
      ((ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx hf3) hf4).prod
        (ComputableInPolyTime.binary_sub' hrem hf5))
      hp)
    hp
  have hcomb := ComputableInPolyTime.ite
    (ComputableInPolyTime.decide_eq' htag
      (ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (0 : Fin 3)))
    hbr0
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.decide_eq' htag
        (ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (1 : Fin 3)))
      hbr1 hbr2)
  refine hcomb.of_enc_eq fun p => congrArg (encPair encNat encNat) ?_
  rcases p with ⟨⟨x, rem⟩, r⟩
  dsimp only [Function.comp_def]
  have hfind_eq : ∀ {α : Type} (l : List α) (pred : α → Bool) (d : α),
      (match l.find? pred with | none => true | some _ => false) = (l.filter pred).isEmpty ∧
      (∀ a, l.find? pred = some a → (l.filter pred).headD d = a) := by
    intro α l pred d
    induction l with
    | nil => simp
    | cons hd tl ih =>
      by_cases h : pred hd = true
      · simp [h]
      · have hf : pred hd = false := Bool.eq_false_iff.mpr h
        simpa [hf] using ih
  cases r with
  | topAcc es S wA =>
    simp only [applyUndo_def, undoRecTuple_def, decide_true, ↓reduceIte]
    have hf := hfind_eq es (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)) (0, 0, 0, 0)
    cases hfd : es.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)) with
    | none =>
      have hemp : (es.filter fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)).isEmpty = true := by
        have h1 := hf.1; rw [hfd] at h1; exact h1.symm
      simp only [hemp, ↓reduceIte]
    | some e =>
      rcases e with ⟨s, l, bp, wJ⟩
      have hemp : (es.filter fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)).isEmpty = false := by
        have h1 := hf.1; rw [hfd] at h1; exact h1.symm
      have hhd := hf.2 (s, l, bp, wJ) hfd
      by_cases hge : wJ ≤ rem
      · simp only [hemp, hhd, ge_iff_le, hge, decide_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [hemp, hhd, ge_iff_le, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
  | botAcc es TT wB q =>
    simp only [applyUndo_def, undoRecTuple_def]
    have h0 : ¬ ((1 : Fin 3) = 0) := by decide
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
    have hf := hfind_eq es (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)) (0, 0)
    cases hfd : es.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)) with
    | none =>
      have hemp : (es.filter fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)).isEmpty = true := by
        have h1 := hf.1; rw [hfd] at h1; exact h1.symm
      simp only [hemp, ↓reduceIte]
    | some e =>
      have hemp : (es.filter fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)).isEmpty = false := by
        have h1 := hf.1; rw [hfd] at h1; exact h1.symm
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  | single s l tp bp wOld =>
    simp only [applyUndo_def, undoRecTuple_def]
    have h0 : ¬ ((2 : Fin 3) = 0) := by decide
    have h1 : ¬ ((2 : Fin 3) = 1) := by decide
    simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hin : s ≤ x ∧ x < s + l
    · by_cases hge : wOld ≤ rem
      · simp [hin, hge]
      · simp [hin, hge]
    · simp only [hin, ↓reduceIte]
      by_cases h1' : s ≤ x
      · have h2' : ¬ (x < s + l) := fun h2 => hin ⟨h1', h2⟩
        simp [h1', h2']
      · simp [h1']

private theorem length_encPair_applyUndo_le (p : ℕ × ℕ) (r : UndoRec) :
    (encPair encNat encNat (applyUndo p r)).length ≤
      (encPair encNat encNat p).length + 2 * (encUndoRec r).length + 2 := by
  have hpair_eq : ∀ a b : ℕ,
      (encPair encNat encNat (a, b)).length = 2 * (encNat a).length + 1 + (encNat b).length :=
    fun a b => length_encPair (a, b)
  rcases p with ⟨x, rem⟩
  cases r with
  | topAcc es S wA =>
    have hrec_len : (encUndoRec (UndoRec.topAcc es S wA)).length =
        2 * (encFinEnum (Fin 3) 0).length + 1 +
          (2 * (encList (encPair encNat (encPair encNat (encPair encNat encNat))) es).length + 1 +
            (2 * (encList (encPair encNat encNat) []).length + 1 +
              (2 * (encNat S).length + 1 + (2 * (encNat wA).length + 1 +
                (2 * (encNat 0).length + 1 + (2 * (encNat 0).length + 1 +
                  (encNat 0).length)))))) := by
      simp only [encUndoRec_def, undoRecTuple_def, length_encPair]
    dsimp only [applyUndo_def]
    cases hfd : es.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2.1)) with
    | none => dsimp only; omega
    | some e =>
      rcases e with ⟨s, l, bp, wJ⟩
      have hmem : (s, l, bp, wJ) ∈ es := List.mem_of_find?_eq_some hfd
      have hmem_len : (encPair encNat (encPair encNat (encPair encNat encNat))
          (s, l, bp, wJ)).length ≤
          (encList (encPair encNat (encPair encNat (encPair encNat encNat))) es).length := by
        have h1 : (encPair encNat (encPair encNat (encPair encNat encNat)) (s, l, bp, wJ)).length ≤
            (es.map fun a =>
              (encPair encNat (encPair encNat (encPair encNat encNat)) a).length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨(s, l, bp, wJ), hmem, rfl⟩)
        exact le_trans h1 (sum_length_le_length_encList _ es)
      have hbp_le : (encNat bp).length ≤ (encUndoRec (UndoRec.topAcc es S wA)).length := by
        simp only [length_encPair] at hmem_len
        omega
      by_cases hge : rem ≥ wJ
      · simp only [hge, ↓reduceIte, hpair_eq]
        have hx1 : (encNat (x - s + bp - (rem - wJ) / wA * S)).length ≤
            (encNat x).length + (encNat bp).length + 1 := by
          have hle : x - s + bp - (rem - wJ) / wA * S ≤ x + bp := by omega
          exact (length_encNat_mono hle).trans (length_encNat_add_le_add x bp)
        have hr1 : (encNat ((rem - wJ) % wA)).length ≤ (encNat rem).length := by
          by_cases hw : wA = 0
          · subst hw; simp only [Nat.mod_zero]; exact length_encNat_mono (Nat.sub_le rem wJ)
          · exact length_encNat_mono (le_trans (Nat.mod_le _ _) (Nat.sub_le _ _))
        omega
      · simp only [hge, ↓reduceIte]; omega
  | botAcc es TT wB q =>
    have hrec_len : (encUndoRec (UndoRec.botAcc es TT wB q)).length =
        2 * (encFinEnum (Fin 3) 1).length + 1 +
          (2 * (encList (encPair encNat (encPair encNat (encPair encNat encNat))) []).length + 1 +
            (2 * (encList (encPair encNat encNat) es).length + 1 +
              (2 * (encNat TT).length + 1 + (2 * (encNat wB).length + 1 +
                (2 * (encNat q).length + 1 + (2 * (encNat 0).length + 1 +
                  (encNat 0).length)))))) := by
      simp only [encUndoRec_def, undoRecTuple_def, length_encPair]
    dsimp only [applyUndo_def]
    cases hfd : es.find? (fun e => decide (e.1 ≤ x ∧ x < e.1 + e.2)) with
    | none => dsimp only; omega
    | some _ =>
      simp only [hpair_eq]
      have hx1 : (encNat (x + min q (rem / wB) * TT)).length ≤
          (encNat x).length + (encNat q).length + (encNat TT).length + 1 := by
        have hle : x + min q (rem / wB) * TT ≤ x + q * TT :=
          Nat.add_le_add_left (Nat.mul_le_mul_right TT (Nat.min_le_left _ _)) x
        exact (length_encNat_mono hle).trans
          ((length_encNat_add_le_add x (q * TT)).trans
            (by have := length_encNat_mul_le q TT; omega))
      have hr1 : (encNat (rem - min q (rem / wB) * wB)).length ≤ (encNat rem).length :=
        length_encNat_mono (Nat.sub_le _ _)
      omega
  | single s l tp bp wOld =>
    have hrec_len : (encUndoRec (UndoRec.single s l tp bp wOld)).length =
        2 * (encFinEnum (Fin 3) 2).length + 1 +
          (2 * (encList (encPair encNat (encPair encNat (encPair encNat encNat))) []).length + 1 +
            (2 * (encList (encPair encNat encNat) []).length + 1 +
              (2 * (encNat s).length + 1 + (2 * (encNat l).length + 1 +
                (2 * (encNat tp).length + 1 + (2 * (encNat bp).length + 1 +
                  (encNat wOld).length)))))) := by
      simp only [encUndoRec_def, undoRecTuple_def, length_encPair]
    dsimp only [applyUndo_def]
    by_cases hin : s ≤ x ∧ x < s + l
    · simp only [hin, and_self, ↓reduceIte]
      by_cases hge : rem ≥ wOld
      · simp only [hge, ↓reduceIte, hpair_eq]
        have hx1 : (encNat (x - tp + bp)).length ≤ (encNat x).length + (encNat bp).length + 1 :=
          (length_encNat_mono (by omega : x - tp + bp ≤ x + bp)).trans
            (length_encNat_add_le_add x bp)
        have hr1 : (encNat (rem - wOld)).length ≤ (encNat rem).length :=
          length_encNat_mono (Nat.sub_le _ _)
        omega
      · simp only [hge, ↓reduceIte]; omega
    · simp only [hin, ↓reduceIte]; omega

private theorem computableInPolyTime_unwindStack :
    ComputableInPolyTime (fun p : List UndoRec × (ℕ × ℕ) => unwindStack p.1 p.2)
      (encPair (encList encUndoRec) (encPair encNat encNat)) (encPair encNat encNat) := by
  have hstep_raw : ComputableInPolyTime
      (fun q : (Bool × (ℕ × ℕ)) × UndoRec => applyUndo q.1.2 q.2)
      (encPair (encPair encBool (encPair encNat encNat)) encUndoRec) (encPair encNat encNat) :=
    (computableInPolyTime_applyUndo.comp
      ((ComputableInPolyTime.fst (encPair encBool (encPair encNat encNat)) encUndoRec).snd'.prod
        (ComputableInPolyTime.snd (encPair encBool (encPair encNat encNat)) encUndoRec))).of_enc_eq
      fun _ => rfl
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (encA := encUndoRec) (encL := encList encUndoRec)
    (encB := encPair encNat encNat)
    (step := fun (_ : Bool) => applyUndo)
    (ComputableInPolyTime.const false)
    (ComputableInPolyTime.fst (encList encUndoRec) (encPair encNat encNat))
    (ComputableInPolyTime.snd (encList encUndoRec) (encPair encNat encNat))
    hstep_raw
    (growth := fun p => 2 * (encPair (encList encUndoRec) (encPair encNat encNat) p).length + 2)
    (.add (.mul (.const 2) .self) (.const 2))
    (fun p acc r hr => by
      have h1 := length_encPair_applyUndo_le acc r
      have hr_le : (encUndoRec r).length ≤ (encList encUndoRec p.1).length := by
        have hmem : (encUndoRec r).length ≤ (p.1.map fun a => (encUndoRec a).length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
        exact le_trans hmem (sum_length_le_length_encList encUndoRec p.1)
      have hl_le : (encList encUndoRec p.1).length ≤
          (encPair (encList encUndoRec) (encPair encNat encNat) p).length := by
        rw [length_encPair]; omega
      omega)

/-! ### Part 5: Size invariant for `rvStep` and polynomial-time `solveIIETChecked` -/

private def UndoBound (k N : ℕ) : UndoRec → Prop
  | .topAcc es S wA =>
      es.length ≤ k ∧ S ≤ N ∧ wA ≤ N ∧
      ∀ e ∈ es, e.1 ≤ N ∧ e.2.1 ≤ N ∧ e.2.2.1 ≤ N ∧ e.2.2.2 ≤ N
  | .botAcc es TT wB q =>
      es.length ≤ k ∧ TT ≤ N ∧ wB ≤ N ∧ q ≤ N ∧
      ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N
  | .single s l tp bp wOld =>
      s ≤ N ∧ l ≤ N ∧ tp ≤ N ∧ bp ≤ N ∧ wOld ≤ N

private def RVSizeInv (I : IntIntervalExchange) (x n : ℕ) (step : ℕ) (st : RVState) : Prop :=
  (I.Valid ∧ x < I.domainSize →
    RVInv I x n st ∧
    st.iet.top.length ≤ I.lens.length ∧
    st.iet.lens.length = I.lens.length ∧
    st.iet.wts.length = I.lens.length ∧
    (∀ i < I.lens.length,
      st.iet.lens.getD i 0 ≤ I.domainSize ∧ st.iet.wts.getD i 0 ≤ I.domainSize) ∧
    st.stack.length ≤ step ∧
    (∀ r ∈ st.stack, UndoBound I.lens.length I.domainSize r) ∧
    st.rem ≤ n) ∧
  (¬ (I.Valid ∧ x < I.domainSize) → st = initChecked I x n)

private theorem rvSizeInv_init (I : IntIntervalExchange) (x n : ℕ) :
    RVSizeInv I x n 0 (initChecked I x n) := by
  unfold RVSizeInv
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have hv : I.isValidBool = true := (isValidBool_iff_valid I).mpr h.1
  have hinit : initChecked I x n =
      { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] } := by
    simp [initChecked, hv, h.2]
  rw [hinit]
  refine ⟨rvInv_init I h.1 x n h.2, by simp [IntIntervalExchange.toWeighted_def],
    by simp [IntIntervalExchange.toWeighted_def], by simp [IntIntervalExchange.toWeighted_def],
    fun i hi => ?_, by simp, (fun _ hm => by cases hm), le_rfl⟩
  have hmem : I.lens[i] ∈ I.lens := List.getElem_mem hi
  have hle : I.lens[i] ≤ I.domainSize := List.le_sum_of_mem hmem
  have hpos : 0 < I.lens[i] := h.1.2 _ hmem
  simp [IntIntervalExchange.toWeighted_def, List.getD_eq_getElem?_getD, hi]
  omega

private theorem wts_le_of_inv {I : IntIntervalExchange} {x n : ℕ} {st : RVState}
    (hinv : RVInv I x n st) {i : ℕ} (hi : i ∈ st.iet.top) :
    st.iet.wts.getD i 0 ≤ I.domainSize := by
  have hprop := hinv.1.1.2.2 i hi
  have hsingle : st.iet.lens.getD i 0 * st.iet.wts.getD i 0 ≤ weightedSum st.iet :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have hwsum := hinv.2.1
  have h1 : st.iet.wts.getD i 0 ≤ st.iet.lens.getD i 0 * st.iet.wts.getD i 0 :=
    Nat.le_mul_of_pos_left _ hprop.2.2.1
  omega

private theorem len_le_of_inv {I : IntIntervalExchange} {x n : ℕ} {st : RVState}
    (hinv : RVInv I x n st) {i : ℕ} (hi : i ∈ st.iet.top) :
    st.iet.lens.getD i 0 ≤ I.domainSize := by
  have hsingle : st.iet.lens.getD i 0 ≤ st.iet.totalLen :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have htot := hinv.1.2.1
  omega

private theorem rvSizeInv_step {I : IntIntervalExchange} {x n step : ℕ} {st : RVState}
    (h : RVSizeInv I x n step st) :
    RVSizeInv I x n (step + 1) (rvStep st) := by
  unfold RVSizeInv at h ⊢
  refine ⟨fun hval => ?_, fun hval => ?_⟩
  · obtain ⟨hinv, htop_le, hlen_l, hlen_w, hall_b, hstk_le, hstk_b, hrem_le⟩ := h.1 hval
    have hinv' := rvStep_preserves_inv hinv
    set k := I.lens.length
    set N := I.domainSize
    have hstk_sub : ∀ r ∈ st.stack, UndoBound k N r := hstk_b
    by_cases hd : st.done = true
    · simp only [rvStep_def, hd, ↓reduceIte]
      exact ⟨hinv, htop_le, hlen_l, hlen_w, hall_b, by omega, hstk_b, hrem_le⟩
    · have hdf : st.done = false := Bool.eq_false_iff.mpr hd
      set T := st.iet
      have hne_top : T.top ≠ [] := by
        intro hem; have hx := hinv.2.2.2.2.2.2.1; simp [T, WeightedIIET.totalLen_def, hem] at hx
      have hne_bot : T.bot ≠ [] := fun hem =>
        hne_top (List.eq_nil_of_length_eq_zero (by rw [← hinv.1.1.2.1.length_eq, hem]; rfl))
      obtain ⟨aId, htop⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_top)
      obtain ⟨bId, hbot⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_bot)
      have ha_mem : aId ∈ T.top := List.mem_of_getLast? htop
      have hb_mem : bId ∈ T.top := hinv.1.1.2.1.mem_iff.mp (List.mem_of_getLast? hbot)
      have ha_prop := hinv.1.1.2.2 aId ha_mem
      have hb_prop := hinv.1.1.2.2 bId hb_mem
      have hM_le : T.totalLen ≤ N := hinv.1.2.1
      have ha_le : T.lens.getD aId 0 ≤ N := len_le_of_inv hinv ha_mem
      have hb_le : T.lens.getD bId 0 ≤ N := len_le_of_inv hinv hb_mem
      have hwA_le : T.wts.getD aId 1 ≤ N := by
        rw [getD_one_eq_getD_zero ha_prop.2.1]; exact wts_le_of_inv hinv ha_mem
      have hwB_le : T.wts.getD bId 1 ≤ N := by
        rw [getD_one_eq_getD_zero hb_prop.2.1]; exact wts_le_of_inv hinv hb_mem
      have htp_le : ∀ j ∈ T.top, T.topPos j ≤ N := fun j hj => by
        have := posInOrder_add_len_le (lens := T.lens) hj
        change T.topPos j + T.lens.getD j 0 ≤ T.totalLen at this
        omega
      have hbp_le : ∀ j ∈ T.top, T.botPos j ≤ N := fun j hj => by
        have hjb : j ∈ T.bot := hinv.1.1.2.1.mem_iff.mpr hj
        have := posInOrder_add_len_le (lens := T.lens) hjb
        rw [sum_map_perm hinv.1.1.2.1] at this
        change T.botPos j + T.lens.getD j 0 ≤ T.totalLen at this
        omega
      have hlen_set : ∀ (i : ℕ) (_ : i < k) (idx v : ℕ), v ≤ T.lens.getD idx 0 →
          (T.lens.set idx v).getD i 0 ≤ N := fun i hi idx v hv => by
        by_cases he : i = idx
        · subst he
          by_cases hlt : i < T.lens.length
          · rw [iet_getD_set_eq hlt]; exact le_trans hv (hall_b i hi).1
          · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt)]; exact (hall_b i hi).1
        · rw [iet_getD_set_ne (Ne.symm he)]; exact (hall_b i hi).1
      have hstop : ∀ (x' rem' : ℕ), rem' ≤ n →
          RVInv I x n { st with x := x', rem := rem', done := true } →
          RVInv I x n { st with x := x', rem := rem', done := true } ∧
          T.top.length ≤ k ∧ T.lens.length = k ∧ T.wts.length = k ∧
          (∀ i < k, T.lens.getD i 0 ≤ N ∧ T.wts.getD i 0 ≤ N) ∧
          st.stack.length ≤ step + 1 ∧ (∀ r ∈ st.stack, UndoBound k N r) ∧ rem' ≤ n :=
        fun _ _ hr hi => ⟨hi, htop_le, hlen_l, hlen_w, hall_b, by omega, hstk_b, hr⟩
      simp only [rvStep_def] at hinv' ⊢
      rw [hdf] at hinv' ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
      rw [htop, hbot] at hinv' ⊢
      dsimp only at hinv' ⊢
      have hTeq : st.iet = T := rfl
      simp only [hTeq] at hinv' ⊢
      by_cases hsame : aId = bId
      · subst hsame
        simp only [↓reduceIte] at hinv' ⊢
        by_cases hx : st.x ≥ T.totalLen - T.lens.getD aId 0
        · simp only [hx, ↓reduceIte] at hinv' ⊢
          exact hstop _ _ (le_trans (Nat.mod_le _ _) hrem_le) hinv'
        · simp only [hx, ↓reduceIte] at hinv' ⊢
          refine ⟨hinv', ?_, hlen_l, hlen_w, hall_b, by omega, hstk_b, hrem_le⟩
          simp [dropLast_def]; omega
      · simp only [hsame, ↓reduceIte] at hinv' ⊢
        by_cases h1 : T.lens.getD aId 0 >
            ((suffixAfter T.bot aId).map fun i => T.lens.getD i 0).sum ∧
            ((suffixAfter T.bot aId).map fun i => T.lens.getD i 0).sum > 0
        · simp only [h1, and_self, ↓reduceIte] at hinv' ⊢
          set B := suffixAfter T.bot aId
          set S := (B.map fun i => T.lens.getD i 0).sum
          set q := (T.lens.getD aId 0 - 1) / S
          set Mnew := T.totalLen - q * S
          set tup :=
            if st.x ≥ Mnew then
              let need := (st.x - Mnew) / S + 1
              if st.rem ≥ need * T.wts.getD aId 1 then
                (st.x - need * S, st.rem - need * T.wts.getD aId 1, false)
              else (st.x - st.rem / T.wts.getD aId 1 * S, st.rem % T.wts.getD aId 1, true)
            else (st.x, st.rem, false)
          have htup_rem : tup.2.1 ≤ n := by
            dsimp only [tup]
            by_cases hxm : st.x ≥ Mnew
            · simp only [hxm, ↓reduceIte]
              by_cases hrm : st.rem ≥ ((st.x - Mnew) / S + 1) * T.wts.getD aId 1
              · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.sub_le _ _) hrem_le
              · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.mod_le _ _) hrem_le
            · simp only [hxm, ↓reduceIte]; exact hrem_le
          by_cases hst : tup.2.2 = true
          · simp only [hst, ↓reduceIte] at hinv' ⊢
            exact hstop _ _ htup_rem hinv'
          · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
            refine ⟨hinv', htop_le, by simp [hlen_l], by simp [length_addWeights, hlen_w],
              fun i hi => ?_, by simp only [List.length_cons]; omega, fun r hr => ?_, htup_rem⟩
            · refine ⟨hlen_set i hi _ _ (Nat.sub_le _ _), ?_⟩
              by_cases him : i ∈ B
              · have hnd_bot : T.bot.Nodup := hinv.1.1.2.1.nodup_iff.mpr hinv.1.1.1
                obtain ⟨preB, hbeq, _⟩ := suffixAfter_spec
                  (hinv.1.1.2.1.mem_iff.mpr ha_mem) hnd_bot
                have hmem_top : i ∈ T.top := hinv.1.1.2.1.mem_iff.mp
                  (hbeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ him))
                exact wts_le_of_inv hinv' hmem_top
              · rw [getD_addWeights_of_not_mem him]; exact (hall_b i hi).2
            · rcases List.mem_cons.mp hr with rfl | htl
              · have hnd_bot : T.bot.Nodup := hinv.1.1.2.1.nodup_iff.mpr hinv.1.1.1
                obtain ⟨preB, hbeq, _⟩ := suffixAfter_spec
                  (hinv.1.1.2.1.mem_iff.mpr ha_mem) hnd_bot
                have hB_len : B.length ≤ k := by
                  have hbl : T.bot.length ≤ k := by rw [hinv.1.1.2.1.length_eq]; exact htop_le
                  rw [hbeq] at hbl
                  simp only [List.length_append, List.length_cons] at hbl
                  change preB.length + (B.length + 1) ≤ k at hbl
                  omega
                refine ⟨by simpa using hB_len, by omega, hwA_le, fun e he => ?_⟩
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
                have hj_top : j ∈ T.top := hinv.1.1.2.1.mem_iff.mp
                  (hbeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hj))
                have hj_prop := hinv.1.1.2.2 j hj_top
                refine ⟨htp_le j hj_top, len_le_of_inv hinv hj_top, hbp_le j hj_top, ?_⟩
                rw [getD_one_eq_getD_zero hj_prop.2.1]
                exact wts_le_of_inv hinv hj_top
              · exact hstk_sub r htl
        · simp only [h1, ↓reduceIte] at hinv' ⊢
          by_cases h2 : T.lens.getD bId 0 >
              ((suffixAfter T.top bId).map fun i => T.lens.getD i 0).sum ∧
              ((suffixAfter T.top bId).map fun i => T.lens.getD i 0).sum > 0
          · simp only [h2, and_self, ↓reduceIte] at hinv' ⊢
            set A := suffixAfter T.top bId
            set TT := (A.map fun i => T.lens.getD i 0).sum
            set q := (T.lens.getD bId 0 - 1) / TT
            set Mnew := T.totalLen - q * TT
            set tup1 :=
              if st.x ≥ Mnew ∧ st.x < T.totalLen - TT then
                let need := (T.totalLen - TT - 1 - st.x) / TT + 1
                if st.rem ≥ need * T.wts.getD bId 1 then
                  (st.x + need * TT, st.rem - need * T.wts.getD bId 1, false)
                else (st.x + st.rem / T.wts.getD bId 1 * TT, st.rem % T.wts.getD bId 1, true)
              else (st.x, st.rem, false)
            have htup1_rem : tup1.2.1 ≤ n := by
              dsimp only [tup1]
              by_cases hxm : st.x ≥ Mnew ∧ st.x < T.totalLen - TT
              · simp only [hxm, and_self, ↓reduceIte]
                by_cases hrm : st.rem ≥ ((T.totalLen - TT - 1 - st.x) / TT + 1) * T.wts.getD bId 1
                · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.sub_le _ _) hrem_le
                · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.mod_le _ _) hrem_le
              · simp only [hxm, ↓reduceIte]; exact hrem_le
            by_cases hst1 : tup1.2.2 = true
            · simp only [hst1, ↓reduceIte] at hinv' ⊢
              exact hstop _ _ htup1_rem hinv'
            · simp only [hst1, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
              set tup2 :=
                if tup1.1 ≥ T.totalLen - TT then
                  let w1 := T.weightAt tup1.1
                  if tup1.2.1 ≥ w1 then (T.eval tup1.1, tup1.2.1 - w1, false)
                  else (tup1.1, tup1.2.1, true)
                else (tup1.1, tup1.2.1, false)
              have htup2_rem : tup2.2.1 ≤ n := by
                dsimp only [tup2]
                by_cases hxm : tup1.1 ≥ T.totalLen - TT
                · simp only [hxm, ↓reduceIte]
                  by_cases hrm : tup1.2.1 ≥ T.weightAt tup1.1
                  · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.sub_le _ _) htup1_rem
                  · simp only [hrm, ↓reduceIte]; exact htup1_rem
                · simp only [hxm, ↓reduceIte]; exact htup1_rem
              by_cases hst2 : tup2.2.2 = true
              · simp only [hst2, ↓reduceIte] at hinv' ⊢
                exact hstop _ _ htup2_rem hinv'
              · simp only [hst2, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
                refine ⟨hinv', htop_le, by simp [hlen_l], by simp [length_addWeights, hlen_w],
                  fun i hi => ?_, by simp only [List.length_cons]; omega, fun r hr => ?_,
                  htup2_rem⟩
                · refine ⟨hlen_set i hi _ _ (Nat.sub_le _ _), ?_⟩
                  by_cases him : i ∈ A
                  · obtain ⟨preA, hteq, _⟩ := suffixAfter_spec hb_mem hinv.1.1.1
                    have hmem_top : i ∈ T.top :=
                      hteq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ him)
                    exact wts_le_of_inv hinv' hmem_top
                  · rw [getD_addWeights_of_not_mem him]; exact (hall_b i hi).2
                · rcases List.mem_cons.mp hr with rfl | htl
                  · obtain ⟨preA, hteq, _⟩ := suffixAfter_spec hb_mem hinv.1.1.1
                    have hA_len : A.length ≤ k := by
                      have htl' := htop_le
                      rw [hteq] at htl'
                      simp only [List.length_append, List.length_cons] at htl'
                      change preA.length + (A.length + 1) ≤ k at htl'
                      omega
                    refine ⟨by simpa using hA_len, by omega, hwB_le,
                      le_trans (Nat.div_le_self _ _) (by omega), fun e he => ?_⟩
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
                    have hj_top : j ∈ T.top :=
                      hteq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hj)
                    exact ⟨le_trans (Nat.sub_le _ _) (htp_le j hj_top), len_le_of_inv hinv hj_top⟩
                  · exact hstk_sub r htl
          · simp only [h2, ↓reduceIte] at hinv' ⊢
            by_cases h3 : T.lens.getD aId 0 = T.lens.getD bId 0
            · simp only [h3, ↓reduceIte] at hinv' ⊢
              have hb_dl : bId ∈ dropLast T.top := by
                have := eq_dropLast_append_getLast htop ▸ hb_mem
                rcases List.mem_append.mp this with hm | hm
                · exact hm
                · simp only [List.mem_singleton] at hm; exact absurd hm.symm hsame
              set T' : WeightedIIET :=
                { top := dropLast T.top, bot := replaceElem (dropLast T.bot) aId bId,
                  lens := T.lens, wts := T.wts.set bId (T.wts.getD bId 1 + T.wts.getD aId 1) }
              set rec_ : UndoRec := UndoRec.single (T.topPos bId) (T.lens.getD bId 0)
                (T.topPos bId) (T.botPos bId) (T.wts.getD bId 1)
              have heq_cont : ∀ (x' rem' : ℕ), rem' ≤ n →
                  RVInv I x n ⟨T', x', rem', false, rec_ :: st.stack⟩ →
                  RVInv I x n ⟨T', x', rem', false, rec_ :: st.stack⟩ ∧
                  T'.top.length ≤ k ∧ T'.lens.length = k ∧ T'.wts.length = k ∧
                  (∀ i < k, T'.lens.getD i 0 ≤ N ∧ T'.wts.getD i 0 ≤ N) ∧
                  (rec_ :: st.stack).length ≤ step + 1 ∧
                  (∀ r ∈ rec_ :: st.stack, UndoBound k N r) ∧ rem' ≤ n := by
                intro x' rem' hrm hi'
                refine ⟨hi', by simp [T', dropLast_def]; omega, hlen_l, by simp [T', hlen_w],
                  fun i hi => ?_, by simp only [List.length_cons]; omega, fun r hr => ?_, hrm⟩
                · refine ⟨(hall_b i hi).1, ?_⟩
                  by_cases hib : i = bId
                  · subst hib; exact wts_le_of_inv hi' hb_dl
                  · change (T.wts.set bId _).getD i 0 ≤ N
                    rw [iet_getD_set_ne (Ne.symm hib)]; exact (hall_b i hi).2
                · rcases List.mem_cons.mp hr with rfl | htl
                  · exact ⟨htp_le bId hb_mem, hb_le, htp_le bId hb_mem, hbp_le bId hb_mem, hwB_le⟩
                  · exact hstk_sub r htl
              by_cases hxm : st.x ≥ T.totalLen - T.lens.getD bId 0
              · simp only [hxm, ↓reduceIte] at hinv' ⊢
                by_cases hrm : st.rem ≥ T.wts.getD aId 1
                · simp only [hrm, ↓reduceIte] at hinv' ⊢
                  exact heq_cont _ _ (le_trans (Nat.sub_le _ _) hrem_le) hinv'
                · simp only [hrm, ↓reduceIte] at hinv' ⊢
                  exact hstop _ _ hrem_le hinv'
              · simp only [hxm, ↓reduceIte] at hinv' ⊢
                exact heq_cont _ _ hrem_le hinv'
            · simp only [h3, ↓reduceIte] at hinv' ⊢
              by_cases h4 : T.lens.getD bId 0 < T.lens.getD aId 0
              · simp only [h4, ↓reduceIte] at hinv' ⊢
                set tup :=
                  if st.x ≥ T.totalLen - T.lens.getD bId 0 then
                    if st.rem ≥ T.wts.getD aId 1 then
                      (st.x - T.topPos aId + T.botPos aId, st.rem - T.wts.getD aId 1, false)
                    else (st.x, st.rem, true)
                  else (st.x, st.rem, false)
                have htup_rem : tup.2.1 ≤ n := by
                  dsimp only [tup]
                  by_cases hxm : st.x ≥ T.totalLen - T.lens.getD bId 0
                  · simp only [hxm, ↓reduceIte]
                    by_cases hrm : st.rem ≥ T.wts.getD aId 1
                    · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.sub_le _ _) hrem_le
                    · simp only [hrm, ↓reduceIte]; exact hrem_le
                  · simp only [hxm, ↓reduceIte]; exact hrem_le
                by_cases hst : tup.2.2 = true
                · simp only [hst, ↓reduceIte] at hinv' ⊢
                  exact hstop _ _ htup_rem hinv'
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
                  refine ⟨hinv', htop_le, by simp [hlen_l], by simp [hlen_w], fun i hi => ?_,
                    by simp only [List.length_cons]; omega, fun r hr => ?_, htup_rem⟩
                  · refine ⟨hlen_set i hi _ _ (Nat.sub_le _ _), ?_⟩
                    by_cases hib : i = bId
                    · subst hib; exact wts_le_of_inv hinv' hb_mem
                    · rw [iet_getD_set_ne (Ne.symm hib)]; exact (hall_b i hi).2
                  · rcases List.mem_cons.mp hr with rfl | htl
                    · exact ⟨htp_le bId hb_mem, hb_le, htp_le bId hb_mem, hbp_le bId hb_mem,
                        hwB_le⟩
                    · exact hstk_sub r htl
              · simp only [h4, ↓reduceIte] at hinv' ⊢
                set tup :=
                  if st.x ≥ T.totalLen - T.lens.getD aId 0 then
                    if st.rem ≥ T.wts.getD aId 1 then
                      (st.x - T.topPos aId + T.botPos aId, st.rem - T.wts.getD aId 1, false)
                    else (st.x, st.rem, true)
                  else (st.x, st.rem, false)
                have htup_rem : tup.2.1 ≤ n := by
                  dsimp only [tup]
                  by_cases hxm : st.x ≥ T.totalLen - T.lens.getD aId 0
                  · simp only [hxm, ↓reduceIte]
                    by_cases hrm : st.rem ≥ T.wts.getD aId 1
                    · simp only [hrm, ↓reduceIte]; exact le_trans (Nat.sub_le _ _) hrem_le
                    · simp only [hrm, ↓reduceIte]; exact hrem_le
                  · simp only [hxm, ↓reduceIte]; exact hrem_le
                by_cases hst : tup.2.2 = true
                · simp only [hst, ↓reduceIte] at hinv' ⊢
                  exact hstop _ _ htup_rem hinv'
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
                  have hdl : (dropLast T.top).Nodup :=
                    (List.nodup_append.mp (eq_dropLast_append_getLast htop ▸ hinv.1.1.1)).1
                  have hb_dl : bId ∈ dropLast T.top := by
                    have := eq_dropLast_append_getLast htop ▸ hb_mem
                    rcases List.mem_append.mp this with hm | hm
                    · exact hm
                    · simp only [List.mem_singleton] at hm; exact absurd hm.symm hsame
                  obtain ⟨pre, suf, hdl_eq, hins_eq, _⟩ := insertAfter_spec hb_dl hdl
                  have hlen_ins : (insertAfter (dropLast T.top) bId aId).length =
                      T.top.length := by
                    rw [hins_eq]
                    have hlen_t := congrArg List.length (eq_dropLast_append_getLast htop)
                    have hlen_d := congrArg List.length hdl_eq
                    simp only [List.length_append, List.length_cons,
                      List.length_nil] at hlen_t hlen_d ⊢
                    omega
                  refine ⟨hinv', by omega,
                    by simp [hlen_l], by simp [hlen_w], fun i hi => ?_,
                    by simp only [List.length_cons]; omega, fun r hr => ?_, htup_rem⟩
                  · refine ⟨hlen_set i hi _ _ (Nat.sub_le _ _), ?_⟩
                    by_cases hia : i = aId
                    · rw [hia]
                      have ha_ins : aId ∈ insertAfter (dropLast T.top) bId aId := by
                        rw [hins_eq]; simp
                      exact wts_le_of_inv hinv' ha_ins
                    · rw [iet_getD_set_ne (Ne.symm hia)]; exact (hall_b i hi).2
                  · rcases List.mem_cons.mp hr with rfl | htl
                    · have hbp_sum : T.topPos bId + T.lens.getD bId 0 ≤ N := by
                        have := posInOrder_add_len_le (lens := T.lens) hb_mem
                        change T.topPos bId + T.lens.getD bId 0 ≤ T.totalLen at this
                        omega
                      exact ⟨by omega, ha_le, htp_le bId hb_mem, hbp_le bId hb_mem, hwB_le⟩
                    · exact hstk_sub r htl
  · have hEq := h.2 hval; rw [hEq]
    have hf : (I.isValidBool && decide (x < I.domainSize)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hv : I.Valid
      · right; rw [decide_eq_false_iff_not]; exact fun hx => hval ⟨hv, hx⟩
      · left; exact Bool.eq_false_iff.mpr fun ht => hv ((isValidBool_iff_valid I).mp ht)
    simp [rvStep_def, initChecked, hf]

private theorem length_encUndoRec_le_of_bound {k N : ℕ} {r : UndoRec} (h : UndoBound k N r) :
    (encUndoRec r).length ≤
      100 + 20 * (encNat N).length + 40 * k * ((encNat N).length + 1) := by
  set b := (encNat N).length
  have hfin : ∀ c : Fin 3, (encFinEnum (Fin 3) c).length ≤ 10 := fun c => by
    rw [encFinEnum_fin_apply]; change (List.replicate c.val true).length ≤ 10
    simp only [List.length_replicate]; omega
  have h0 : (encNat 0).length ≤ b := length_encNat_mono (Nat.zero_le N)
  have hleN : ∀ m, m ≤ N → (encNat m).length ≤ b := fun m hm => length_encNat_mono hm
  have hnil4 : (encList (encPair encNat (encPair encNat (encPair encNat encNat))) []).length = 0 :=
    rfl
  have hnil2 : (encList (encPair encNat encNat) []).length = 0 := rfl
  cases r with
  | topAcc es S wA =>
    obtain ⟨hlen, hS, hwA, hall⟩ := h
    have hlist : (encList (encPair encNat (encPair encNat (encPair encNat encNat))) es).length ≤
        k * (16 * b + 15) := by
      have hb_elem : ∀ e ∈ es,
          (encPair encNat (encPair encNat (encPair encNat encNat)) e).length ≤ 8 * b + 7 := by
        intro e he
        obtain ⟨h1, h2, h3, h4⟩ := hall e he
        simp only [length_encPair]
        have := hleN _ h1; have := hleN _ h2; have := hleN _ h3; have := hleN _ h4
        omega
      have hl1 := length_encList_le _ es hb_elem
      have heq : 2 * (8 * b + 7) + 1 = 16 * b + 15 := by omega
      rw [heq] at hl1
      exact hl1.trans (Nat.mul_le_mul_right _ hlen)
    have hmul : 2 * (k * (16 * b + 15)) ≤ 40 * k * (b + 1) := by
      have h1 : k * (16 * b + 15) ≤ k * (20 * (b + 1)) := Nat.mul_le_mul_left k (by omega)
      have h2 : 2 * (k * (20 * (b + 1))) = 40 * k * (b + 1) := by ring
      omega
    have h1 := hfin 0; have h2 := hleN S hS; have h3 := hleN wA hwA
    simp only [encUndoRec_def, undoRecTuple_def, length_encPair, hnil2]
    omega
  | botAcc es TT wB q =>
    obtain ⟨hlen, hTT, hwB, hq, hall⟩ := h
    have hlist : (encList (encPair encNat encNat) es).length ≤ k * (6 * b + 3) := by
      have hb_elem : ∀ e ∈ es, (encPair encNat encNat e).length ≤ 3 * b + 1 := by
        intro e he
        obtain ⟨h1, h2⟩ := hall e he
        simp only [length_encPair]
        have := hleN _ h1; have := hleN _ h2
        omega
      have hl1 := length_encList_le _ es hb_elem
      have heq : 2 * (3 * b + 1) + 1 = 6 * b + 3 := by omega
      rw [heq] at hl1
      exact hl1.trans (Nat.mul_le_mul_right _ hlen)
    have hmul : 2 * (k * (6 * b + 3)) ≤ 40 * k * (b + 1) := by
      have h1 : k * (6 * b + 3) ≤ k * (20 * (b + 1)) := Nat.mul_le_mul_left k (by omega)
      have h2 : 2 * (k * (20 * (b + 1))) = 40 * k * (b + 1) := by ring
      omega
    have h1 := hfin 1; have h2 := hleN TT hTT; have h3 := hleN wB hwB; have h4 := hleN q hq
    simp only [encUndoRec_def, undoRecTuple_def, length_encPair, hnil4]
    omega
  | single s l tp bp wOld =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hf := hfin 2
    have := hleN _ h1; have := hleN _ h2; have := hleN _ h3; have := hleN _ h4; have := hleN _ h5
    simp only [encUndoRec_def, undoRecTuple_def, length_encPair, hnil4,
      hnil2]
    omega

private theorem size_eq_log_add_one (N : ℕ) : (N + 1).size = Nat.log 2 (N + 1) + 1 := by
  have hle : Nat.log 2 (N + 1) + 1 ≤ (N + 1).size := by
    by_contra hlt
    have h1 : (N + 1).size ≤ Nat.log 2 (N + 1) := by omega
    have h2 : N + 1 < 2 ^ (N + 1).size := Nat.lt_size_self (N + 1)
    have h3 : 2 ^ (N + 1).size ≤ 2 ^ Nat.log 2 (N + 1) := Nat.pow_le_pow_right (by omega) h1
    have h4 : 2 ^ Nat.log 2 (N + 1) ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hge : (N + 1).size ≤ Nat.log 2 (N + 1) + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by omega) (N + 1))
  omega

private theorem computableInPolyTime_isValidBool :
    ComputableInPolyTime IntIntervalExchange.isValidBool encIntIntervalExchange encBool := by
  have hlens : ComputableInPolyTime IntIntervalExchange.lens
      encIntIntervalExchange (encList encNat) := by fun_prop
  have hbot : ComputableInPolyTime IntIntervalExchange.bot
      encIntIntervalExchange (encList encNat) := by fun_prop
  have hpos := ComputableInPolyTime.allWith
    (ComputableInPolyTime.binary_pos.comp (ComputableInPolyTime.snd encUnit encNat))
    (ComputableInPolyTime.const ()) hlens
  have hlenEq := ComputableInPolyTime.decide_eq'
    (by fun_prop : ComputableInPolyTime (fun I : IntIntervalExchange => I.bot.length)
      encIntIntervalExchange encUnary)
    (by fun_prop : ComputableInPolyTime (fun I : IntIntervalExchange => I.lens.length)
      encIntIntervalExchange encUnary)
  have hrange : ComputableInPolyTime (fun I : IntIntervalExchange => List.range I.lens.length)
      encIntIntervalExchange (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (by fun_prop : ComputableInPolyTime (fun I : IntIntervalExchange => I.lens.length)
        encIntIntervalExchange encUnary)
  have hmemTest : ComputableInPolyTime
      (fun p : IntIntervalExchange × ℕ => p.1.bot.contains p.2)
      (encPair encIntIntervalExchange encUnary) encBool := by
    let encQ := encPair encIntIntervalExchange encUnary
    have hqBot : ComputableInPolyTime (fun p : IntIntervalExchange × ℕ => p.1.bot)
        encQ (encList encNat) := by fun_prop
    have hqIBin : ComputableInPolyTime (fun p : IntIntervalExchange × ℕ => p.2) encQ encNat :=
      computableInPolyTime_unaryToBinary.comp (ComputableInPolyTime.snd _ _)
    have hany := ComputableInPolyTime.anyWith
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      hqIBin hqBot
    refine hany.of_enc_eq fun p => congrArg encBool ?_
    dsimp only [Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp [List.contains_eq_mem, List.any_eq_true]
  have hcov := ComputableInPolyTime.allWith hmemTest .id' hrange
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hpos.prod hlenEq)).prod hcov)

private theorem computableInPolyTime_toWeighted :
    ComputableInPolyTime IntIntervalExchange.toWeighted encIntIntervalExchange encWeightedIIET := by
  have hlens : ComputableInPolyTime IntIntervalExchange.lens
      encIntIntervalExchange (encList encNat) := by fun_prop
  have hbot : ComputableInPolyTime IntIntervalExchange.bot
      encIntIntervalExchange (encList encNat) := by fun_prop
  have hk : ComputableInPolyTime (fun I : IntIntervalExchange => I.lens.length)
      encIntIntervalExchange encUnary := by fun_prop
  have htop : ComputableInPolyTime (fun I : IntIntervalExchange => List.range I.lens.length)
      encIntIntervalExchange (encList encNat) :=
    (ComputableInPolyTime.mapWith
      (computableInPolyTime_unaryToBinary.comp (ComputableInPolyTime.snd encUnit encUnary))
      (ComputableInPolyTime.const ())
      (ComputableInPolyTime.range.comp hk)).of_enc_eq fun I => by simp
  have hwts : ComputableInPolyTime (fun I : IntIntervalExchange => List.replicate I.lens.length 1)
      encIntIntervalExchange (encList encNat) :=
    ComputableInPolyTime.replicate hk (ComputableInPolyTime.const (encOut := encNat) 1)
  exact computableInPolyTime_mkWeightedIIET htop hbot hlens hwts

private theorem computableInPolyTime_solveIIETChecked :
    ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => solveIIETChecked p.1.1 p.1.2 p.2)
      (encPair (encPair encIntIntervalExchange encNat) encNat) encNat := by
  let encIn := encPair (encPair encIntIntervalExchange encNat) encNat
  have hI : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.1.1)
      encIn encIntIntervalExchange := by fun_prop
  have hx : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.1.2)
      encIn encNat := by fun_prop
  have hn : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.2)
      encIn encNat := by fun_prop
  have hk : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.1.1.lens.length)
      encIn encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.1.1.domainSize)
      encIn encNat :=
    ComputableInPolyTime.binary_sum.comp
      (by fun_prop : ComputableInPolyTime (fun p : (IntIntervalExchange × ℕ) × ℕ => p.1.1.lens)
        encIn (encList encNat))
  have hlog : ComputableInPolyTime
      (fun p : (IntIntervalExchange × ℕ) × ℕ => Nat.log 2 (p.1.1.domainSize + 1) + 1)
      encIn encUnary := by
    have hs := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.binary_add' hN (ComputableInPolyTime.const (encOut := encNat) 1))
    exact hs.of_enc_eq fun p => congrArg encUnary (size_eq_log_add_one p.1.1.domainSize).symm
  have hcount : ComputableInPolyTime
      (fun p : (IntIntervalExchange × ℕ) × ℕ => rvStepBudget p.1.1.lens.length p.1.1.domainSize)
      encIn encUnary := by
    simp only [rvStepBudget_def]
    have h2k := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hk)
    have h2kk := ComputableInPolyTime.unary_mul.comp (h2k.prod hk)
    have hinner := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hk.prod hlog)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 2))
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        (hk.prod (ComputableInPolyTime.unary_mul.comp (h2kk.prod hinner)))).prod
        (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hinit : ComputableInPolyTime
      (fun p : (IntIntervalExchange × ℕ) × ℕ => initChecked p.1.1 p.1.2 p.2)
      encIn encRVState :=
    computableInPolyTime_mkRVState
      (computableInPolyTime_toWeighted.comp hI) hx hn
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp
          ((computableInPolyTime_isValidBool.comp hI).prod
            (ComputableInPolyTime.binary_lt.comp (hx.prod hN)))))
      (ComputableInPolyTime.const [])
  -- Size bound `PolyBounded` for `iterate_spec`
  let sizeFn : (IntIntervalExchange × ℕ) × ℕ → ℕ := fun p =>
    (encRVState (initChecked p.1.1 p.1.2 p.2)).length +
    200 + 20 * (encNat p.1.1.domainSize).length + 20 * (encNat p.2).length +
    400 * p.1.1.lens.length * ((encNat p.1.1.domainSize).length + 1) +
    2 * rvStepBudget p.1.1.lens.length p.1.1.domainSize *
      (201 + 40 * (encNat p.1.1.domainSize).length +
        80 * p.1.1.lens.length * ((encNat p.1.1.domainSize).length + 1))
  have hsizePoly : PolyBounded (fun p => (encIn p).length) sizeFn := by
    have h1 := hinit.polyBounded_length
    have h2 := hN.polyBounded_length
    have h3 := hn.polyBounded_length
    have h4 := hk.polyBounded
    have h5 := hcount.polyBounded
    dsimp only [sizeFn]
    exact ((((h1.add (PolyBounded.const 200)).add ((PolyBounded.const 20).mul h2)).add
      ((PolyBounded.const 20).mul h3)).add
      (((PolyBounded.const 400).mul h4).mul (h2.add (PolyBounded.const 1)))).add
      (((PolyBounded.const 2).mul h5).mul
        (((PolyBounded.const 201).add ((PolyBounded.const 40).mul h2)).add
          (((PolyBounded.const 80).mul h4).mul (h2.add (PolyBounded.const 1)))))
  have hloop : ComputableInPolyTime
      (fun p : (IntIntervalExchange × ℕ) × ℕ =>
        rvStep^[rvStepBudget p.1.1.lens.length p.1.1.domainSize] (initChecked p.1.1 p.1.2 p.2))
      encIn encRVState := by
    refine (ComputableInPolyTime.iterate_spec hcount hinit computableInPolyTime_rvStep
      (fun p i st => RVSizeInv p.1.1 p.1.2 p.2 i st)
      (fun p => rvSizeInv_init p.1.1 p.1.2 p.2)
      (fun p i st _ h => rvSizeInv_step h)
      hsizePoly ?_).1
    intro p i st hi hinvS
    rcases p with ⟨⟨I, x⟩, n⟩
    unfold RVSizeInv at hinvS
    by_cases hval : I.Valid ∧ x < I.domainSize
    · obtain ⟨hinv, htop_le, hlen_l, hlen_w, hall_b, hstk_le, hstk_b, hrem_le⟩ := hinvS.1 hval
      set k := I.lens.length
      set N := I.domainSize
      set b := (encNat N).length
      have hk_le_N : k ≤ N := by
        have hlen_le_sum : ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) → ls.length ≤ ls.sum := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hall; simp only [List.length_cons, List.sum_cons]
            have hhd : 0 < hd := hall hd List.mem_cons_self
            have htl := ih (fun l hl => hall l (List.mem_cons_of_mem _ hl))
            omega
        exact hlen_le_sum I.lens hval.1.2
      have htop_enc : (encList encNat st.iet.top).length ≤ k * (2 * b + 1) := by
        have hb' : ∀ j ∈ st.iet.top, (encNat j).length ≤ b := fun j hj =>
          length_encNat_mono (le_trans (le_of_lt (hlen_l ▸ (hinv.1.1.2.2 j hj).1)) hk_le_N)
        exact (length_encList_le encNat st.iet.top hb').trans (Nat.mul_le_mul_right _ htop_le)
      have hbot_enc : (encList encNat st.iet.bot).length ≤ k * (2 * b + 1) := by
        have hb' : ∀ j ∈ st.iet.bot, (encNat j).length ≤ b := fun j hj => by
          have hj' := hinv.1.1.2.1.mem_iff.mp hj
          exact length_encNat_mono (le_trans (le_of_lt (hlen_l ▸ (hinv.1.1.2.2 j hj').1)) hk_le_N)
        have hbl : st.iet.bot.length ≤ k := by rw [hinv.1.1.2.1.length_eq]; exact htop_le
        exact (length_encList_le encNat st.iet.bot hb').trans (Nat.mul_le_mul_right _ hbl)
      have hlens_enc : (encList encNat st.iet.lens).length ≤ k * (2 * b + 1) := by
        have hb' : ∀ v ∈ st.iet.lens, (encNat v).length ≤ b := fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          have h1 := (hall_b j (hlen_l ▸ hj)).1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            Option.getD_some] at h1
          exact length_encNat_mono h1
        exact (length_encList_le encNat st.iet.lens hb').trans
          (Nat.mul_le_mul_right _ (le_of_eq hlen_l))
      have hwts_enc : (encList encNat st.iet.wts).length ≤ k * (2 * b + 1) := by
        have hb' : ∀ v ∈ st.iet.wts, (encNat v).length ≤ b := fun v hv => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          have h1 := (hall_b j (hlen_w ▸ hj)).2
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
            Option.getD_some] at h1
          exact length_encNat_mono h1
        exact (length_encList_le encNat st.iet.wts hb').trans
          (Nat.mul_le_mul_right _ (le_of_eq hlen_w))
      have hx_enc : (encNat st.x).length ≤ b :=
        length_encNat_mono (le_trans (le_of_lt hinv.2.2.2.2.2.2.1) hinv.1.2.1)
      have hrem_enc : (encNat st.rem).length ≤ (encNat n).length :=
        length_encNat_mono hrem_le
      have hstk_enc : (encList encUndoRec st.stack).length ≤
          rvStepBudget k N * (201 + 40 * b + 80 * k * (b + 1)) := by
        have hb' : ∀ r ∈ st.stack, (encUndoRec r).length ≤ 100 + 20 * b + 40 * k * (b + 1) :=
          fun r hr => length_encUndoRec_le_of_bound (hstk_b r hr)
        have h1 := length_encList_le encUndoRec st.stack hb'
        have h2 : st.stack.length ≤ rvStepBudget k N := le_trans hstk_le hi
        have heq : 2 * (100 + 20 * b + 40 * k * (b + 1)) + 1 =
            201 + 40 * b + 80 * k * (b + 1) := by ring
        rw [← heq]
        exact h1.trans (Nat.mul_le_mul_right _ h2)
      have hrv_len : (encRVState st).length =
          2 * (2 * (encList encNat st.iet.top).length + 1 +
            (2 * (encList encNat st.iet.bot).length + 1 +
              (2 * (encList encNat st.iet.lens).length + 1 +
                (encList encNat st.iet.wts).length))) + 1 +
            (2 * (encNat st.x).length + 1 +
              (2 * (encNat st.rem).length + 1 +
                (3 + (encList encUndoRec st.stack).length))) := by
        simp only [encRVState_apply, encRVStateFields, encWeightedIIET_apply,
          encWeightedIIETFields, length_encPair]
        have hbl : (encBool st.done).length = 1 := by cases st.done <;> rfl
        rw [hbl]
      dsimp only [sizeFn]
      rw [hrv_len]
      nlinarith
    · have hEq := hinvS.2 hval; subst hEq
      dsimp only [sizeFn]
      omega
  have hunw := computableInPolyTime_unwindStack.comp
    (((by fun_prop : ComputableInPolyTime RVState.stack encRVState (encList encUndoRec)).comp
      hloop).prod
      (((by fun_prop : ComputableInPolyTime RVState.x encRVState encNat).comp hloop).prod
        ((by fun_prop : ComputableInPolyTime RVState.rem encRVState encNat).comp hloop)))
  exact (ComputableInPolyTime.fst encNat encNat).comp hunw

/-! ### Part 6: Main Theorem 28 (`thm:integer-exchange`) -/

/-- **Theorem 28 (`thm:integer-exchange`)**:
The iterated integer interval exchange transformation problem — given a valid
`IntIntervalExchange` `I` on `k` intervals over `[0, N)`, a starting point `x < N`, and an
iteration count `n` in binary, compute `I.eval^[n] x` — is solvable in polynomial time. -/
public theorem thm_integer_exchange :
    ∃ solve : (IntIntervalExchange × ℕ) × ℕ → ℕ,
      ComputableInPolyTime solve (encPair (encPair encIntIntervalExchange encNat) encNat) encNat ∧
      ∀ (I : IntIntervalExchange) (x n : ℕ),
        I.Valid → x < I.domainSize → solve ((I, x), n) = I.eval^[n] x :=
  ⟨fun p => solveIIETChecked p.1.1 p.1.2 p.2,
   computableInPolyTime_solveIIETChecked,
   fun I x n hV hx => solveIIETChecked_eq_iterate I x n hV hx⟩

end Papers.arxiv_2112_11607
