module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2110_02555.IrvingPhase2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Polynomial-Time Certificate for Irving's Algorithm

Multi-tape Turing machine polynomial-time computability certificates for Irving's two-phase
SRI algorithm (`irvingPhase1`, `irvingPhase2`, and `irving`).

## Main results

* `computableInPolyTime_irvingPhase1`: Phase 1 runs in polynomial time.
* `computableInPolyTime_irvingPhase2`: Phase 2 runs in polynomial time.
* `computableInPolyTime_irving`: `irving` runs in polynomial time.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr' {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem option_match_eq_elim {α β : Type*} (o : Option α) (d : β) (f : α → β) :
    (match o with | none => d | some a => f a) = o.elim d f := by
  cases o <;> rfl

private theorem length_encList_pointwise_le {α : Type*} (enc : α ↪ List Bool) :
    ∀ (l₁ l₂ : List (List α)), l₁.length = l₂.length →
      (∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i].Sublist l₂[i]) →
      (encList (encList enc) l₁).length ≤ (encList (encList enc) l₂).length
  | [], [], _, _ => le_rfl
  | a :: as, b :: bs, hlen, hsub => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have hab : a.Sublist b := hsub 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hsub' : ∀ i (h1 : i < as.length) (h2 : i < bs.length), as[i].Sublist bs[i] :=
      fun i h1 h2 => hsub (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
    have h1 : (encList enc a).length ≤ (encList enc b).length :=
      length_encList_sublist enc hab
    have hframe : (frame (encList enc a)).length ≤ (frame (encList enc b)).length := by
      simp only [length_frame]; omega
    have htail := length_encList_pointwise_le enc as bs hlen' hsub'
    simp only [encList_cons, List.length_append]
    omega

private theorem length_encSRIInstance_le_of_sublist {T₁ T₂ : SRIInstance}
    (hlen : T₁.numAgents = T₂.numAgents)
    (hsub : ∀ i < T₁.numAgents, (T₁.prefList i).Sublist (T₂.prefList i)) :
    (encSRIInstance T₁).length ≤ (encSRIInstance T₂).length := by
  refine length_encList_pointwise_le encNat T₁.prefs T₂.prefs hlen fun i h1 h2 => ?_
  have := hsub i h1
  rwa [prefList_eq_getElem h1, prefList_eq_getElem h2] at this

private theorem computableInPolyTime_getLastD :
    ComputableInPolyTime (fun l : List ℕ => l.getLastD 0) (encList encNat) encNat :=
  poly_congr' ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      (ComputableInPolyTime.listReverse encNat)) fun l => by
    dsimp only [Function.comp_def]
    rw [getLastD_eq_getLast?_getD, ← List.head?_reverse]
    cases l.reverse <;> rfl

private theorem computableInPolyTime_getLast?_nat :
    ComputableInPolyTime (fun l : List ℕ => l.getLast?) (encList encNat) (encOption encNat) := by
  have hrev := ComputableInPolyTime.listReverse encNat
  have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hrev
  have hhd := (ComputableInPolyTime.optionSome encNat).comp
    ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hrev)
  exact poly_congr' (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const none) hhd)
    fun l => by
      change l.getLast? = if l.reverse.isEmpty = true then none else some (l.reverse.headD 0)
      rw [← List.head?_reverse]
      cases l.reverse <;> simp

private theorem computableInPolyTime_head?_nat :
    ComputableInPolyTime (fun l : List ℕ => l.head?) (encList encNat) (encOption encNat) := by
  have hemp := ComputableInPolyTime.listIsEmpty' encNat
  have hhd := (ComputableInPolyTime.optionSome encNat).comp
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0)
  exact poly_congr' (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const none) hhd)
    fun l => by
      cases l <;> simp

private theorem computableInPolyTime_deletePair :
    ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => deletePair p.1.1 p.1.2 p.2)
      (encPair (encPair encSRIInstance encNat) encNat) encSRIInstance := by
  let E := encPair (encPair encSRIInstance encNat) encNat
  have hr : ComputableInPolyTime
      (fun p : (SRIInstance × ℕ) × ℕ => List.range p.1.1.numAgents) E (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hrow : ComputableInPolyTime
      (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
        if q.2 = q.1.1.2 then (q.1.1.1.prefList q.2).filter (fun x => decide (x ≠ q.1.2))
        else if q.2 = q.1.2 then (q.1.1.1.prefList q.2).filter (fun x => decide (x ≠ q.1.1.2))
        else q.1.1.1.prefList q.2)
      (encPair E encUnary) (encList encNat) := by
    let E2 := encPair E encUnary
    have hI : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.1)
        E2 encSRIInstance :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hu : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.2) E2 encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hv : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.2) E2 encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hlist : ComputableInPolyTime
        (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ => q.1.1.1.prefList q.2) E2 (encList encNat) :=
      computableInPolyTime_prefList_unary.comp (hI.prod (ComputableInPolyTime.snd _ _))
    have hf1 : ComputableInPolyTime
        (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.prefList q.2).filter (fun x => decide (x ≠ q.1.2))) E2 (encList encNat) :=
      ComputableInPolyTime.filterWithInput hlist
        (ComputableInPolyTime.decide_ne (ComputableInPolyTime.snd _ _)
          (hv.comp (ComputableInPolyTime.fst _ _)))
    have hf2 : ComputableInPolyTime
        (fun q : ((SRIInstance × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.prefList q.2).filter (fun x => decide (x ≠ q.1.1.2))) E2 (encList encNat) :=
      ComputableInPolyTime.filterWithInput hlist
        (ComputableInPolyTime.decide_ne (ComputableInPolyTime.snd _ _)
          (hu.comp (ComputableInPolyTime.fst _ _)))
    have hite2 := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hi hv) hf2 hlist
    have hite1 := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hi hu) hf1 hite2
    exact poly_congr' hite1 fun q => by
      by_cases h1 : q.2 = q.1.1.2 <;> by_cases h2 : q.2 = q.1.2 <;> simp [h1, h2]
  exact computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hr)

private theorem computableInPolyTime_phase1Step :
    ComputableInPolyTime phase1Step encSRIInstance encSRIInstance := by
  have hr : ComputableInPolyTime (fun T : SRIInstance => List.range T.numAgents)
      encSRIInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp computableInPolyTime_numAgents
  have htest : ComputableInPolyTime
      (fun q : SRIInstance × ℕ =>
        match (q.1.prefList q.2).head? with
        | none => false
        | some j => decide ((q.1.prefList j).getLast? ≠ some q.2))
      (encPair encSRIInstance encUnary) encBool := by
    let E := encPair encSRIInstance encUnary
    have hhd : ComputableInPolyTime (fun q : SRIInstance × ℕ => (q.1.prefList q.2).head?)
        E (encOption encNat) :=
      computableInPolyTime_head?_nat.comp computableInPolyTime_prefList_unary
    have hsome : ComputableInPolyTime
        (fun r : (SRIInstance × ℕ) × ℕ => decide ((r.1.1.prefList r.2).getLast? ≠ some r.1.2))
        (encPair E encNat) encBool :=
      ComputableInPolyTime.decide_ne
        (computableInPolyTime_getLast?_nat.comp
          (computableInPolyTime_prefList_binary.comp
            (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
              (ComputableInPolyTime.snd _ _))))
        ((ComputableInPolyTime.optionSome encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
    exact poly_congr' (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : SRIInstance × ℕ) (j : ℕ) =>
          decide ((q.1.prefList j).getLast? ≠ some q.2))
        hhd (ComputableInPolyTime.const false) hsome) fun q => by
      cases (q.1.prefList q.2).head? <;> rfl
  have hfind : ComputableInPolyTime
      (fun T : SRIInstance => (List.range T.numAgents).find? fun i =>
        match (T.prefList i).head? with
        | none => false
        | some j => decide ((T.prefList j).getLast? ≠ some i))
      encSRIInstance (encOption encUnary) :=
    ComputableInPolyTime.findWithInput hr htest
  have hbody : ComputableInPolyTime
      (fun q : SRIInstance × ℕ =>
        match (q.1.prefList q.2).head? with
        | none => q.1
        | some j => deletePair q.1 j ((q.1.prefList j).getLastD 0))
      (encPair encSRIInstance encUnary) encSRIInstance := by
    let E := encPair encSRIInstance encUnary
    have hhd : ComputableInPolyTime (fun q : SRIInstance × ℕ => (q.1.prefList q.2).head?)
        E (encOption encNat) :=
      computableInPolyTime_head?_nat.comp computableInPolyTime_prefList_unary
    have hdel : ComputableInPolyTime
        (fun r : (SRIInstance × ℕ) × ℕ => deletePair r.1.1 r.2 ((r.1.1.prefList r.2).getLastD 0))
        (encPair E encNat) encSRIInstance := by
      have hT : ComputableInPolyTime (fun r : (SRIInstance × ℕ) × ℕ => r.1.1)
          (encPair E encNat) encSRIInstance :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun r : (SRIInstance × ℕ) × ℕ => r.2)
          (encPair E encNat) encNat :=
        ComputableInPolyTime.snd _ _
      have hk : ComputableInPolyTime
          (fun r : (SRIInstance × ℕ) × ℕ => (r.1.1.prefList r.2).getLastD 0)
          (encPair E encNat) encNat :=
        computableInPolyTime_getLastD.comp (computableInPolyTime_prefList_binary.comp (hT.prod hj))
      exact computableInPolyTime_deletePair.comp ((hT.prod hj).prod hk)
    exact poly_congr' (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : SRIInstance × ℕ) (j : ℕ) =>
          deletePair q.1 j ((q.1.prefList j).getLastD 0))
        hhd (ComputableInPolyTime.fst _ _) hdel) fun q => by
      cases (q.1.prefList q.2).head? <;> rfl
  exact poly_congr' (ComputableInPolyTime.optionElimWithInput
      (body := fun (T : SRIInstance) (i : ℕ) =>
        match (T.prefList i).head? with
        | none => T
        | some j => deletePair T j ((T.prefList j).getLastD 0))
      hfind ComputableInPolyTime.id' hbody) fun T => by
    set o := (List.range T.numAgents).find? fun i =>
      match (T.prefList i).head? with
      | none => false
      | some j => decide ((T.prefList j).getLast? ≠ some i)
    change (match o with
      | none => T
      | some i =>
        match (T.prefList i).head? with
        | none => T
        | some j => deletePair T j ((T.prefList j).getLastD 0)) =
      o.elim T (fun i =>
        match (T.prefList i).head? with
        | none => T
        | some j => deletePair T j ((T.prefList j).getLastD 0))
    cases o <;> rfl

/-- Phase 1 of Irving's algorithm runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_irvingPhase1 :
    ComputableInPolyTime irvingPhase1 encSRIInstance encSRIInstance := by
  have hcnt : ComputableInPolyTime (fun I : SRIInstance => I.numAgents * I.numAgents)
      encSRIInstance encUnary :=
    ComputableInPolyTime.unary_mul' computableInPolyTime_numAgents computableInPolyTime_numAgents
  refine ComputableInPolyTime.iterate_of_bounded_growth hcnt ComputableInPolyTime.id'
    computableInPolyTime_phase1Step (growth := 0) fun T => ?_
  have hs := phase1Step_sublist T
  have hle := length_encSRIInstance_le_of_sublist hs.1 (fun i hi => hs.2 i (hs.1 ▸ hi))
  omega

private theorem computableInPolyTime_rotNext :
    ComputableInPolyTime (fun p : SRIInstance × ℕ => rotNext p.1 p.2)
      (encPair encSRIInstance encNat) encNat := by
  have hT : ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1)
      (encPair encSRIInstance encNat) encSRIInstance := ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime (fun p : SRIInstance × ℕ => (p.1.prefList p.2).getD 1 0)
      (encPair encSRIInstance encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput computableInPolyTime_prefList_binary
      (ComputableInPolyTime.const 1) 0
  exact computableInPolyTime_getLastD.comp (computableInPolyTime_prefList_binary.comp (hT.prod hy))

private theorem length_encNat_rotNext_le (T : SRIInstance) (x : ℕ) :
    (encNat (rotNext T x)).length ≤ (encSRIInstance T).length := by
  change (encNat ((T.prefList ((T.prefList x).getD 1 0)).getLastD 0)).length ≤ _
  set y := (T.prefList x).getD 1 0
  cases hl : (T.prefList y).getLast? with
  | none =>
    have h0 : (T.prefList y).getLastD 0 = 0 := by rw [getLastD_eq_getLast?_getD, hl]; rfl
    rw [h0]
    exact Nat.zero_le _
  | some z =>
    have hz : (T.prefList y).getLastD 0 = z := by rw [getLastD_eq_getLast?_getD, hl]; rfl
    rw [hz]
    have hz_mem : z ∈ T.prefList y := List.mem_of_getLast? hl
    by_cases hy_lt : y < T.numAgents
    · rw [prefList_eq_getElem hy_lt] at hz_mem
      have h1 : (encNat z).length ≤ (encList encNat T.prefs[y]).length :=
        SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ z hz_mem
      have h2 : (encList encNat T.prefs[y]).length ≤ (encSRIInstance T).length :=
        SizedListEncoding.length_elem_le (encA := encList encNat)
          (encL := encList (encList encNat)) T.prefs _ (List.getElem_mem hy_lt)
      exact le_trans h1 h2
    · rw [prefList_of_ge (Nat.le_of_not_lt hy_lt)] at hz_mem; simp at hz_mem

private theorem computableInPolyTime_findRotation :
    ComputableInPolyTime (fun p : SRIInstance × ℕ => findRotation p.1 p.2)
      (encPair encSRIInstance encUnary) (encList encNat) := by
  let E := encPair encSRIInstance encUnary
  have hT : ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1.numAgents) E encUnary :=
    computableInPolyTime_numAgents.comp hT
  have hn1 : ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1.numAgents + 1) E encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hrange_n1 : ComputableInPolyTime
      (fun p : SRIInstance × ℕ => List.range (p.1.numAgents + 1)) E (encList encUnary) :=
    ComputableInPolyTime.range.comp hn1
  have hiter_r : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × ℕ => (rotNext q.1.1)^[q.2] q.1.2)
      (encPair E encUnary) encNat := by
    let E2 := encPair E encUnary
    have hpar : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.1.1) E2 encSRIInstance :=
      hT.comp (ComputableInPolyTime.fst _ _)
    have hcnt : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.2) E2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hinit : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.1.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.iterateWith_of_bounded_growth hpar hcnt hinit
      computableInPolyTime_rotNext (growth := fun q => (E2 q).length) .self fun q s => ?_
    have h1 := length_encNat_rotNext_le q.1.1 s
    have h2 : (encSRIInstance q.1.1).length ≤ (E q.1).length :=
      length_le_encPair_left encSRIInstance encUnary q.1
    have h3 : (E q.1).length ≤ (E2 q).length :=
      length_le_encPair_left E encUnary q
    omega
  have hseq : ComputableInPolyTime
      (fun p : SRIInstance × ℕ =>
        (List.range (p.1.numAgents + 1)).map fun r => (rotNext p.1)^[r] p.2)
      E (encList encNat) :=
    ComputableInPolyTime.mapWith hiter_r ComputableInPolyTime.id' hrange_n1
  have hrep_test : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × ℕ =>
        let seq := (List.range (q.1.1.numAgents + 1)).map fun r => (rotNext q.1.1)^[r] q.1.2
        (List.range q.2).any fun j => decide (seq.getD j 0 = seq.getD q.2 0))
      (encPair E encUnary) encBool := by
    let E2 := encPair E encUnary
    have hseq2 : ComputableInPolyTime
        (fun q : (SRIInstance × ℕ) × ℕ =>
          (List.range (q.1.1.numAgents + 1)).map fun r => (rotNext q.1.1)^[r] q.1.2)
        E2 (encList encNat) :=
      hseq.comp (ComputableInPolyTime.fst E encUnary)
    have hrj : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => List.range q.2)
        E2 (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.snd E encUnary)
    have hinner : ComputableInPolyTime
        (fun w : ((SRIInstance × ℕ) × ℕ) × ℕ =>
          let seq := (List.range (w.1.1.1.numAgents + 1)).map fun r => (rotNext w.1.1.1)^[r] w.1.1.2
          decide (seq.getD w.2 0 = seq.getD w.1.2 0))
        (encPair E2 encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.listGetDWithInput (hseq2.comp (ComputableInPolyTime.fst E2 encUnary))
          (ComputableInPolyTime.snd E2 encUnary) 0)
        (ComputableInPolyTime.listGetDWithInput (hseq2.comp (ComputableInPolyTime.fst E2 encUnary))
          ((ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst E2 encUnary)) 0)
    exact ComputableInPolyTime.anyWithInput hrj hinner
  have hr_val : ComputableInPolyTime
      (fun p : SRIInstance × ℕ =>
        let seq := (List.range (p.1.numAgents + 1)).map fun r => (rotNext p.1)^[r] p.2
        ((List.range (p.1.numAgents + 1)).find? fun idx =>
          (List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)).getD p.1.numAgents)
      E encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWithInput hrange_n1 hrep_test) hn
  have hs_test : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × ℕ =>
        let seq := (List.range (q.1.1.numAgents + 1)).map fun r => (rotNext q.1.1)^[r] q.1.2
        let r := ((List.range (q.1.1.numAgents + 1)).find? fun idx =>
          (List.range idx).any fun j =>
            decide (seq.getD j 0 = seq.getD idx 0)).getD q.1.1.numAgents
        decide (seq.getD q.2 0 = seq.getD r 0))
      (encPair E encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.listGetDWithInput (hseq.comp (ComputableInPolyTime.fst E encUnary))
        (ComputableInPolyTime.snd E encUnary) 0)
      (ComputableInPolyTime.listGetDWithInput (hseq.comp (ComputableInPolyTime.fst E encUnary))
        (hr_val.comp (ComputableInPolyTime.fst E encUnary)) 0)
  have hs_val : ComputableInPolyTime
      (fun p : SRIInstance × ℕ =>
        let seq := (List.range (p.1.numAgents + 1)).map fun r => (rotNext p.1)^[r] p.2
        let r := ((List.range (p.1.numAgents + 1)).find? fun idx =>
          (List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)).getD p.1.numAgents
        ((List.range r).find? fun j => decide (seq.getD j 0 = seq.getD r 0)).getD 0)
      E encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hr_val) hs_test)
      (ComputableInPolyTime.const 0)
  have hrange_rs : ComputableInPolyTime
      (fun p : SRIInstance × ℕ =>
        let seq := (List.range (p.1.numAgents + 1)).map fun r => (rotNext p.1)^[r] p.2
        let r := ((List.range (p.1.numAgents + 1)).find? fun idx =>
          (List.range idx).any fun j => decide (seq.getD j 0 = seq.getD idx 0)).getD p.1.numAgents
        let s := ((List.range r).find? fun j => decide (seq.getD j 0 = seq.getD r 0)).getD 0
        List.range (r - s))
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_sub' hr_val hs_val)
  have hget_st : ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × ℕ =>
        let seq := (List.range (q.1.1.numAgents + 1)).map fun r => (rotNext q.1.1)^[r] q.1.2
        let r := ((List.range (q.1.1.numAgents + 1)).find? fun idx =>
          (List.range idx).any fun j =>
            decide (seq.getD j 0 = seq.getD idx 0)).getD q.1.1.numAgents
        let s := ((List.range r).find? fun j => decide (seq.getD j 0 = seq.getD r 0)).getD 0
        seq.getD (s + q.2) 0)
      (encPair E encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (hseq.comp (ComputableInPolyTime.fst E encUnary))
      (ComputableInPolyTime.unary_add' (hs_val.comp (ComputableInPolyTime.fst E encUnary))
        (ComputableInPolyTime.snd E encUnary)) 0
  exact ComputableInPolyTime.mapWith hget_st ComputableInPolyTime.id' hrange_rs

private theorem computableInPolyTime_elimRotation :
    ComputableInPolyTime (fun p : SRIInstance × List ℕ => elimRotation p.1 p.2)
      (encPair encSRIInstance (encList encNat)) encSRIInstance := by
  let E := encPair encSRIInstance (encList encNat)
  have hT : ComputableInPolyTime (fun p : SRIInstance × List ℕ => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hbPairs : ComputableInPolyTime
      (fun p : SRIInstance × List ℕ => p.2.map fun a => (a, (p.1.prefList a).getD 1 0))
      E (encList (encPair encNat encNat)) := by
    have hmap : ComputableInPolyTime
        (fun q : (SRIInstance × List ℕ) × ℕ => (q.2, (q.1.1.prefList q.2).getD 1 0))
        (encPair E encNat) (encPair encNat encNat) :=
      (ComputableInPolyTime.snd _ _).prod
        (ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_prefList_binary.comp
            ((hT.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
          (ComputableInPolyTime.const 1) 0)
    exact ComputableInPolyTime.mapWith hmap ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime (fun p : SRIInstance × List ℕ => List.range p.1.numAgents)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hT)
  have hrow : ComputableInPolyTime
      (fun q : (SRIInstance × List ℕ) × ℕ =>
        let bPairs := q.1.2.map fun a => (a, (q.1.1.prefList a).getD 1 0)
        (q.1.1.prefList q.2).filter fun v =>
          !(bPairs.any fun ab =>
            (decide (q.2 = ab.2) && q.1.1.prefersBool ab.2 ab.1 v) ||
            (decide (v = ab.2) && q.1.1.prefersBool ab.2 ab.1 q.2)))
      (encPair E encUnary) (encList encNat) := by
    let E2 := encPair E encUnary
    have hlist : ComputableInPolyTime
        (fun q : (SRIInstance × List ℕ) × ℕ => q.1.1.prefList q.2) E2 (encList encNat) :=
      computableInPolyTime_prefList_unary.comp
        ((hT.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have hfilt : ComputableInPolyTime
        (fun w : ((SRIInstance × List ℕ) × ℕ) × ℕ =>
          let bPairs := w.1.1.2.map fun a => (a, (w.1.1.1.prefList a).getD 1 0)
          !(bPairs.any fun ab =>
            (decide (w.1.2 = ab.2) && w.1.1.1.prefersBool ab.2 ab.1 w.2) ||
            (decide (w.2 = ab.2) && w.1.1.1.prefersBool ab.2 ab.1 w.1.2)))
        (encPair E2 encNat) encBool := by
      let E3 := encPair E2 encNat
      have hbp3 : ComputableInPolyTime
          (fun w : ((SRIInstance × List ℕ) × ℕ) × ℕ =>
            w.1.1.2.map fun a => (a, (w.1.1.1.prefList a).getD 1 0))
          E3 (encList (encPair encNat encNat)) :=
        hbPairs.comp
          ((ComputableInPolyTime.fst E encUnary).comp (ComputableInPolyTime.fst E2 encNat))
      have hcond : ComputableInPolyTime
          (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            (decide (z.1.1.2 = z.2.2) && z.1.1.1.1.prefersBool z.2.2 z.2.1 z.1.2) ||
            (decide (z.1.2 = z.2.2) && z.1.1.1.1.prefersBool z.2.2 z.2.1 z.1.1.2))
          (encPair E3 (encPair encNat encNat)) encBool := by
        let E4 := encPair E3 (encPair encNat encNat)
        have hT4 : ComputableInPolyTime
            (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => z.1.1.1.1)
            E4 encSRIInstance :=
          hT.comp ((ComputableInPolyTime.fst E encUnary).comp
            ((ComputableInPolyTime.fst E2 encNat).comp
              (ComputableInPolyTime.fst E3 (encPair encNat encNat))))
        have hu4 : ComputableInPolyTime
            (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => z.1.1.2) E4 encNat :=
          ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd E encUnary).comp
              ((ComputableInPolyTime.fst E2 encNat).comp
                (ComputableInPolyTime.fst E3 (encPair encNat encNat))))
        have hv4 : ComputableInPolyTime
            (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => z.1.2) E4 encNat :=
          (ComputableInPolyTime.snd E2 encNat).comp
            (ComputableInPolyTime.fst E3 (encPair encNat encNat))
        have ha4 : ComputableInPolyTime
            (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => z.2.1) E4 encNat :=
          (ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd E3 (encPair encNat encNat))
        have hb4 : ComputableInPolyTime
            (fun z : (((SRIInstance × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => z.2.2) E4 encNat :=
          (ComputableInPolyTime.snd encNat encNat).comp
            (ComputableInPolyTime.snd E3 (encPair encNat encNat))
        have hc1 := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_eq' hu4 hb4)
          (computableInPolyTime_prefersBool.comp (((hT4.prod hb4).prod ha4).prod hv4))
        have hc2 := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_eq' hv4 hb4)
          (computableInPolyTime_prefersBool.comp (((hT4.prod hb4).prod ha4).prod hu4))
        exact ComputableInPolyTime.bool_or' hc1 hc2
      exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hbp3 hcond)
    exact ComputableInPolyTime.filterWithInput hlist hfilt
  exact computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hr)

private def phase2CheckEmpty (q : SRIInstance × SRIInstance) : Bool :=
  (List.range q.1.numAgents).any fun x =>
    !(q.1.prefList x).isEmpty && (q.2.prefList x).isEmpty

private theorem computableInPolyTime_phase2CheckEmpty :
    ComputableInPolyTime phase2CheckEmpty
      (encPair encSRIInstance encSRIInstance) encBool := by
  unfold phase2CheckEmpty
  let E := encPair encSRIInstance encSRIInstance
  have hT : ComputableInPolyTime (fun q : SRIInstance × SRIInstance => q.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hT' : ComputableInPolyTime (fun q : SRIInstance × SRIInstance => q.2) E encSRIInstance :=
    ComputableInPolyTime.snd _ _
  have hr : ComputableInPolyTime (fun q : SRIInstance × SRIInstance => List.range q.1.numAgents)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hT)
  have htest : ComputableInPolyTime
      (fun w : (SRIInstance × SRIInstance) × ℕ =>
        !(w.1.1.prefList w.2).isEmpty && (w.1.2.prefList w.2).isEmpty)
      (encPair E encUnary) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encNat).comp
          (computableInPolyTime_prefList_unary.comp
            ((hT.comp (ComputableInPolyTime.fst E encUnary)).prod
              (ComputableInPolyTime.snd E encUnary)))))
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        (computableInPolyTime_prefList_unary.comp
          ((hT'.comp (ComputableInPolyTime.fst E encUnary)).prod
            (ComputableInPolyTime.snd E encUnary))))
  exact ComputableInPolyTime.anyWithInput hr htest

private def phase2Found (p : SRIInstance × ℕ) : Option SRIInstance :=
  let T' := elimRotation p.1 (findRotation p.1 p.2)
  if phase2CheckEmpty (p.1, T') then none else some T'

private theorem computableInPolyTime_elimFind :
    ComputableInPolyTime
      (fun p : SRIInstance × ℕ => elimRotation p.1 (findRotation p.1 p.2))
      (encPair encSRIInstance encUnary) encSRIInstance :=
  poly_congr'
    (computableInPolyTime_elimRotation.comp
      ((ComputableInPolyTime.fst encSRIInstance encUnary).prod computableInPolyTime_findRotation))
    fun _ => by dsimp only [Function.comp_def]

private theorem computableInPolyTime_phase2Found :
    ComputableInPolyTime phase2Found
      (encPair encSRIInstance encUnary) (encOption encSRIInstance) := by
  let E := encPair encSRIInstance encUnary
  have hpair : ComputableInPolyTime
      (fun p : SRIInstance × ℕ => (p.1, elimRotation p.1 (findRotation p.1 p.2)))
      E (encPair encSRIInstance encSRIInstance) :=
    (ComputableInPolyTime.fst encSRIInstance encUnary).prod computableInPolyTime_elimFind
  have hfinal : ComputableInPolyTime
      (fun q : SRIInstance × SRIInstance => if phase2CheckEmpty q then none else some q.2)
      (encPair encSRIInstance encSRIInstance) (encOption encSRIInstance) :=
    ComputableInPolyTime.ite' computableInPolyTime_phase2CheckEmpty
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome encSRIInstance).comp (ComputableInPolyTime.snd _ _))
  exact poly_congr' (hfinal.comp hpair) fun _ => by
    dsimp only [Function.comp_def, phase2Found]

private theorem computableInPolyTime_phase2Step :
    ComputableInPolyTime phase2Step (encOption encSRIInstance) (encOption encSRIInstance) := by
  have hsome_body : ComputableInPolyTime
      (fun q : Option SRIInstance × SRIInstance =>
        match (List.range q.2.numAgents).find? fun i => decide (2 ≤ (q.2.prefList i).length) with
        | none => some q.2
        | some i₀ => phase2Found (q.2, i₀))
      (encPair (encOption encSRIInstance) encSRIInstance) (encOption encSRIInstance) := by
    let E := encPair (encOption encSRIInstance) encSRIInstance
    have hT : ComputableInPolyTime (fun q : Option SRIInstance × SRIInstance => q.2)
        E encSRIInstance := ComputableInPolyTime.snd _ _
    have hr : ComputableInPolyTime
        (fun q : Option SRIInstance × SRIInstance => List.range q.2.numAgents)
        E (encList encUnary) :=
      ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hT)
    have htest : ComputableInPolyTime
        (fun r : (Option SRIInstance × SRIInstance) × ℕ =>
          decide (2 ≤ (r.1.2.prefList r.2).length))
        (encPair E encUnary) encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.const 2).prod
          ((ComputableInPolyTime.length_list encNat).comp
            (computableInPolyTime_prefList_unary.comp
              ((hT.comp (ComputableInPolyTime.fst E encUnary)).prod
                (ComputableInPolyTime.snd E encUnary)))))
    have hfind := ComputableInPolyTime.findWithInput
      (test := fun (q : Option SRIInstance × SRIInstance) (i : ℕ) =>
        decide (2 ≤ (q.2.prefList i).length)) hr htest
    have hfound := computableInPolyTime_phase2Found.comp
      ((hT.comp (ComputableInPolyTime.fst E encUnary)).prod (ComputableInPolyTime.snd E encUnary))
    exact poly_congr' (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : Option SRIInstance × SRIInstance) (i₀ : ℕ) => phase2Found (q.2, i₀))
        hfind ((ComputableInPolyTime.optionSome encSRIInstance).comp hT) hfound) fun q => by
      dsimp only [Function.comp_def]
      generalize (List.range q.2.numAgents).find? (fun i =>
        decide (2 ≤ (q.2.prefList i).length)) = opt
      cases opt <;> rfl
  exact poly_congr' (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option SRIInstance) (T : SRIInstance) =>
        match (List.range T.numAgents).find? fun i => decide (2 ≤ (T.prefList i).length) with
        | none => some T
        | some i₀ => phase2Found (T, i₀))
      ComputableInPolyTime.id' (ComputableInPolyTime.const none) hsome_body) fun st => by
    cases st <;> rfl

private theorem length_phase2Step_le (st : Option SRIInstance) :
    (encOption encSRIInstance (phase2Step st)).length ≤
      (encOption encSRIInstance st).length := by
  cases st with
  | none => exact le_rfl
  | some T =>
    change (encOption encSRIInstance
      (match (List.range T.numAgents).find? fun i => decide (2 ≤ (T.prefList i).length) with
       | none => some T
       | some i₀ =>
         let aRot := findRotation T i₀
         let T' := elimRotation T aRot
         if (List.range T.numAgents).any fun x =>
             !(T.prefList x).isEmpty && (T'.prefList x).isEmpty then none
         else some T')).length ≤ _
    cases (List.range T.numAgents).find? (fun i => decide (2 ≤ (T.prefList i).length)) with
    | none => exact le_rfl
    | some i₀ =>
      dsimp only
      split_ifs
      · simp [encOption_none]
      · simp only [encOption_some, List.length_cons]
        have hle := length_encSRIInstance_le_of_sublist
          (elimRotation_numAgents T (findRotation T i₀))
          (fun i hi => elimRotation_sublist (elimRotation_numAgents T _ ▸ hi))
        omega

/-- Phase 2 of Irving's algorithm runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_irvingPhase2 :
    ComputableInPolyTime irvingPhase2 encSRIInstance (encOption encSRIInstance) := by
  have hcnt : ComputableInPolyTime (fun T : SRIInstance => T.numAgents * T.numAgents)
      encSRIInstance encUnary :=
    ComputableInPolyTime.unary_mul' computableInPolyTime_numAgents computableInPolyTime_numAgents
  refine ComputableInPolyTime.iterate_of_bounded_growth hcnt
    (ComputableInPolyTime.optionSome encSRIInstance)
    computableInPolyTime_phase2Step (growth := 0) fun st => ?_
  have := length_phase2Step_le st
  omega

/-- **Polynomial-time certificate for Irving's algorithm**. -/
@[fun_prop]
theorem computableInPolyTime_irving :
    ComputableInPolyTime irving encSRIInstance (encOption encSRIMatching) := by
  have hres := computableInPolyTime_irvingPhase2.comp computableInPolyTime_irvingPhase1
  have hbody : ComputableInPolyTime
      (fun q : SRIInstance × SRIInstance => some ⟨q.2.prefs.map List.head?⟩)
      (encPair encSRIInstance encSRIInstance) (encOption encSRIMatching) :=
    (ComputableInPolyTime.optionSome encSRIMatching).comp
      (computableInPolyTime_mkSRIMatching.comp
        ((ComputableInPolyTime.map computableInPolyTime_head?_nat).comp
          (computableInPolyTime_prefs.comp (ComputableInPolyTime.snd _ _))))
  have hbranch : ComputableInPolyTime
      (fun I : SRIInstance =>
        match irvingPhase2 (irvingPhase1 I) with
        | none => none
        | some T => some ⟨T.prefs.map List.head?⟩)
      encSRIInstance (encOption encSRIMatching) :=
    poly_congr' (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : SRIInstance) (T : SRIInstance) =>
        some (⟨T.prefs.map List.head?⟩ : SRIMatching))
      hres (ComputableInPolyTime.const none) hbody) fun I => by
      dsimp only [Function.comp_def]
      generalize irvingPhase2 (irvingPhase1 I) = opt
      cases opt <;> rfl
  exact poly_congr' (ComputableInPolyTime.ite' computableInPolyTime_isWellFormedBool hbranch
      (ComputableInPolyTime.const none)) fun _ => rfl

end Papers.arxiv_2110_02555
