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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2110_02555.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for Core SRI Operations

Polynomial-time computability certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
core SRI predicates, statistics, profile comparisons, and matching certificate decoders defined
in `Papers.arxiv_2110_02555.Defs`.

## Main results

* `computableInPolyTime_isWellFormedBool`, `computableInPolyTime_hasMaxPrefLenBool`,
  `computableInPolyTime_isMatchingBool`, `computableInPolyTime_isStableBool`:
  polynomial-time decidability of SRI well-formedness, list-length bounds, matchings, and stability.
* `computableInPolyTime_countRank`, `computableInPolyTime_firstChoiceCount`,
  `computableInPolyTime_profile`, `computableInPolyTime_reverseProfile`,
  `computableInPolyTime_matchingCost`, `computableInPolyTime_regret`,
  `computableInPolyTime_listLexLeBool`, `computableInPolyTime_decodeMatching`:
  polynomial-time certificates for matching statistics and NP verifiers.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

@[fun_prop]
theorem computableInPolyTime_numAgents :
    ComputableInPolyTime SRIInstance.numAgents encSRIInstance encUnary :=
  (ComputableInPolyTime.length_list (encList encNat)).comp computableInPolyTime_prefs

@[fun_prop]
theorem computableInPolyTime_prefList_binary :
    ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1.prefList p.2)
      (encPair encSRIInstance encNat) (encList encNat) :=
  ComputableInPolyTime.listGetD_binary []
    (computableInPolyTime_prefs.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem computableInPolyTime_prefList_unary :
    ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1.prefList p.2)
      (encPair encSRIInstance encUnary) (encList encNat) :=
  ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_prefs.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) []

@[fun_prop]
theorem computableInPolyTime_ofPartner_binary :
    ComputableInPolyTime (fun p : SRIMatching × ℕ => p.1.ofPartner p.2)
      (encPair encSRIMatching encNat) (encOption encNat) :=
  ComputableInPolyTime.listGetD_binary none
    (computableInPolyTime_partner.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem computableInPolyTime_ofPartner_unary :
    ComputableInPolyTime (fun p : SRIMatching × ℕ => p.1.ofPartner p.2)
      (encPair encSRIMatching encUnary) (encOption encNat) :=
  ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_partner.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) none

@[fun_prop]
theorem computableInPolyTime_rank_unary :
    ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => p.1.1.rank p.1.2 p.2)
      (encPair (encPair encSRIInstance encNat) encNat) encUnary := by
  have hlist : ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => p.1.1.prefList p.1.2)
      (encPair (encPair encSRIInstance encNat) encNat) (encList encNat) :=
    computableInPolyTime_prefList_binary.comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => p.2)
      (encPair (encPair encSRIInstance encNat) encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hmem := ComputableInPolyTime.decide_mem hlist hb
  have hidx := ComputableInPolyTime.idxOfWithInput hlist hb
  have hadd := ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)
  have hzero : ComputableInPolyTime (fun _ : (SRIInstance × ℕ) × ℕ => (0 : ℕ))
      (encPair (encPair encSRIInstance encNat) encNat) encUnary :=
    ComputableInPolyTime.const 0
  exact poly_congr (ComputableInPolyTime.ite' hmem hadd hzero) fun p => by
    change (if p.2 ∈ p.1.1.prefList p.1.2 then (p.1.1.prefList p.1.2).idxOf p.2 + 1 else 0) = _
    by_cases h : p.2 ∈ p.1.1.prefList p.1.2 <;> simp [h]

@[fun_prop]
theorem computableInPolyTime_rank_binary :
    ComputableInPolyTime (fun p : (SRIInstance × ℕ) × ℕ => p.1.1.rank p.1.2 p.2)
      (encPair (encPair encSRIInstance encNat) encNat) encNat :=
  ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_rank_unary

@[fun_prop]
theorem computableInPolyTime_prefersBool :
    ComputableInPolyTime
      (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.1.1.prefersBool p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encNat) encBool := by
  have hlist : ComputableInPolyTime
      (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.1.1.prefList p.1.1.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encNat) (encList encNat) :=
    computableInPolyTime_prefList_binary.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hb : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encNat) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have h1 := ComputableInPolyTime.decide_mem hlist hb
  have h2 := ComputableInPolyTime.decide_mem hlist hc
  have hib := ComputableInPolyTime.idxOfWithInput hlist hb
  have hic := ComputableInPolyTime.idxOfWithInput hlist hc
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hib)
    (ComputableInPolyTime.unary_to_binary.comp hic)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) hlt

@[fun_prop]
theorem computableInPolyTime_prefersOptBool :
    ComputableInPolyTime
      (fun p : ((SRIInstance × ℕ) × ℕ) × Option ℕ => p.1.1.1.prefersOptBool p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) (encOption encNat)) encBool := by
  have hnone : ComputableInPolyTime
      (fun p : ((SRIInstance × ℕ) × ℕ) × Option ℕ => decide (p.1.2 ∈ p.1.1.1.prefList p.1.1.2))
      (encPair (encPair (encPair encSRIInstance encNat) encNat) (encOption encNat)) encBool :=
    ComputableInPolyTime.decide_mem
      (computableInPolyTime_prefList_binary.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hsome : ComputableInPolyTime
      (fun q : (((SRIInstance × ℕ) × ℕ) × Option ℕ) × ℕ =>
        q.1.1.1.1.prefersBool q.1.1.1.2 q.1.1.2 q.2)
      (encPair (encPair (encPair (encPair encSRIInstance encNat) encNat) (encOption encNat)) encNat)
      encBool :=
    computableInPolyTime_prefersBool.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact poly_congr (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : ((SRIInstance × ℕ) × ℕ) × Option ℕ) (c : ℕ) =>
        p.1.1.1.prefersBool p.1.1.2 p.1.2 c)
      (ComputableInPolyTime.snd _ _) hnone hsome) fun p => by
    cases p.2 <;> rfl

@[fun_prop]
theorem computableInPolyTime_isBlockingPairBool :
    ComputableInPolyTime
      (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
        p.1.1.1.isBlockingPairBool p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSRIInstance encSRIMatching) encNat) encNat) encBool := by
  let E := encPair (encPair (encPair encSRIInstance encSRIMatching) encNat) encNat
  have hI : ComputableInPolyTime (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ => p.1.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hM : ComputableInPolyTime (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ => p.1.1.2)
      E encSRIMatching :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ha : ComputableInPolyTime (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ => p.1.2)
      E encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ => p.2)
      E encNat :=
    ComputableInPolyTime.snd _ _
  have hn :
      ComputableInPolyTime (fun p : ((SRIInstance × SRIMatching) × ℕ) × ℕ => p.1.1.1.numAgents)
        E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_numAgents.comp hI)
  have hne := ComputableInPolyTime.decide_ne ha hb
  have halt := ComputableInPolyTime.binary_lt' ha hn
  have hblt := ComputableInPolyTime.binary_lt' hb hn
  have hba := ComputableInPolyTime.decide_mem
    (computableInPolyTime_prefList_binary.comp (hI.prod ha)) hb
  have hab := ComputableInPolyTime.decide_mem
    (computableInPolyTime_prefList_binary.comp (hI.prod hb)) ha
  have hMa := computableInPolyTime_ofPartner_binary.comp (hM.prod ha)
  have hMb := computableInPolyTime_ofPartner_binary.comp (hM.prod hb)
  have hpa := computableInPolyTime_prefersOptBool.comp (((hI.prod ha).prod hb).prod hMa)
  have hpb := computableInPolyTime_prefersOptBool.comp (((hI.prod hb).prod ha).prod hMb)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hne halt) hblt) hba) hab) hpa) hpb

@[fun_prop]
theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encSRIInstance encBool := by
  unfold isWellFormedBool
  have hr : ComputableInPolyTime (fun I : SRIInstance => List.range I.prefs.length)
      encSRIInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp computableInPolyTime_numAgents
  have hstep : ComputableInPolyTime
      (fun p : SRIInstance × ℕ =>
        let li := p.1.prefs.getD p.2 []
        decide li.Nodup &&
          li.all (fun j =>
            decide (j < p.1.prefs.length) && decide (j ≠ p.2) &&
              decide (p.2 ∈ p.1.prefs.getD j [])))
      (encPair encSRIInstance encUnary) encBool := by
    have hli : ComputableInPolyTime (fun p : SRIInstance × ℕ => p.1.prefs.getD p.2 [])
        (encPair encSRIInstance encUnary) (encList encNat) :=
      computableInPolyTime_prefList_unary
    have hnodup := ComputableInPolyTime.decide_nodup hli
    have hinner : ComputableInPolyTime
        (fun q : (SRIInstance × ℕ) × ℕ =>
          decide (q.2 < q.1.1.prefs.length) && decide (q.2 ≠ q.1.2) &&
            decide (q.1.2 ∈ q.1.1.prefs.getD q.2 []))
        (encPair (encPair encSRIInstance encUnary) encNat) encBool := by
      let E := encPair (encPair encSRIInstance encUnary) encNat
      have hI : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.1.1) E encSRIInstance :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hi : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.1.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hj : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.2) E encNat :=
        ComputableInPolyTime.snd _ _
      have hn : ComputableInPolyTime (fun q : (SRIInstance × ℕ) × ℕ => q.1.1.prefs.length)
          E encNat :=
        ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_numAgents.comp hI)
      have h1 := ComputableInPolyTime.binary_lt' hj hn
      have h2 := ComputableInPolyTime.decide_ne hj hi
      have h3 := ComputableInPolyTime.decide_mem
        (computableInPolyTime_prefList_binary.comp (hI.prod hj)) hi
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
    exact ComputableInPolyTime.bool_and' hnodup
      (ComputableInPolyTime.allWithInput hli hinner)
  exact ComputableInPolyTime.allWithInput hr hstep

@[fun_prop]
theorem computableInPolyTime_hasMaxPrefLenBool (L : ℕ) :
    ComputableInPolyTime (hasMaxPrefLenBool L) encSRIInstance encBool := by
  unfold hasMaxPrefLenBool
  have hstep : ComputableInPolyTime (fun q : SRIInstance × List ℕ => decide (q.2.length ≤ L))
      (encPair encSRIInstance (encList encNat)) encBool :=
    ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const L))
  exact ComputableInPolyTime.allWithInput computableInPolyTime_prefs hstep

@[fun_prop]
theorem computableInPolyTime_isMatchingBool :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => isMatchingBool p.1 p.2)
      (encPair encSRIInstance encSRIMatching) encBool := by
  unfold isMatchingBool
  have hlen : ComputableInPolyTime
      (fun p : SRIInstance × SRIMatching => decide (p.2.partner.length = p.1.numAgents))
      (encPair encSRIInstance encSRIMatching) encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list (encOption encNat)).comp
        (computableInPolyTime_partner.comp (ComputableInPolyTime.snd _ _)))
      (computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst _ _))
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.numAgents)
      (encPair encSRIInstance encSRIMatching) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst _ _))
  have hstep : ComputableInPolyTime
      (fun q : (SRIInstance × SRIMatching) × ℕ =>
        match q.1.2.ofPartner q.2 with
        | none => true
        | some b =>
          decide (q.2 ≠ b) && decide (b < q.1.1.numAgents) &&
            decide (b ∈ q.1.1.prefList q.2) && decide (q.2 ∈ q.1.1.prefList b) &&
            decide (q.1.2.ofPartner b = some q.2))
      (encPair (encPair encSRIInstance encSRIMatching) encUnary) encBool := by
    let E := encPair (encPair encSRIInstance encSRIMatching) encUnary
    have hopt : ComputableInPolyTime
        (fun q : (SRIInstance × SRIMatching) × ℕ => q.1.2.ofPartner q.2) E (encOption encNat) :=
      computableInPolyTime_ofPartner_unary.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    have hnone : ComputableInPolyTime
        (fun _ : (SRIInstance × SRIMatching) × ℕ => true) E encBool :=
      ComputableInPolyTime.const true
    have hsome : ComputableInPolyTime
        (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
          decide (r.1.2 ≠ r.2) && decide (r.2 < r.1.1.1.numAgents) &&
            decide (r.2 ∈ r.1.1.1.prefList r.1.2) && decide (r.1.2 ∈ r.1.1.1.prefList r.2) &&
            decide (r.1.1.2.ofPartner r.2 = some r.1.2))
        (encPair E encNat) encBool := by
      let E2 := encPair E encNat
      have hI : ComputableInPolyTime (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.1.1.1)
          E2 encSRIInstance :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hM : ComputableInPolyTime (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.1.1.2)
          E2 encSRIMatching :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have ha : ComputableInPolyTime (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.1.2)
          E2 encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hb : ComputableInPolyTime (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.2)
          E2 encNat :=
        ComputableInPolyTime.snd _ _
      have hn : ComputableInPolyTime
          (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.1.1.1.numAgents) E2 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_numAgents.comp hI)
      have h1 := ComputableInPolyTime.decide_ne ha hb
      have h2 := ComputableInPolyTime.binary_lt' hb hn
      have h3 := ComputableInPolyTime.decide_mem
        (computableInPolyTime_prefList_binary.comp (hI.prod ha)) hb
      have h4 := ComputableInPolyTime.decide_mem
        (computableInPolyTime_prefList_binary.comp (hI.prod hb)) ha
      have h5 := ComputableInPolyTime.decide_eq'
        (computableInPolyTime_ofPartner_binary.comp (hM.prod hb))
        ((ComputableInPolyTime.optionSome encNat).comp ha)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5
    exact poly_congr (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : (SRIInstance × SRIMatching) × ℕ) (b : ℕ) =>
          decide (q.2 ≠ b) && decide (b < q.1.1.numAgents) &&
            decide (b ∈ q.1.1.prefList q.2) && decide (q.2 ∈ q.1.1.prefList b) &&
            decide (q.1.2.ofPartner b = some q.2))
        hopt hnone hsome) fun q => by
      cases q.1.2.ofPartner q.2 <;> rfl
  exact ComputableInPolyTime.bool_and' hlen (ComputableInPolyTime.allWithInput hr hstep)

@[fun_prop]
theorem computableInPolyTime_isStableBool :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => isStableBool p.1 p.2)
      (encPair encSRIInstance encSRIMatching) encBool := by
  unfold isStableBool
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.numAgents)
      (encPair encSRIInstance encSRIMatching) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst _ _))
  have houter : ComputableInPolyTime
      (fun q : (SRIInstance × SRIMatching) × ℕ =>
        (List.range q.1.1.numAgents).all fun b => !(q.1.1.isBlockingPairBool q.1.2 q.2 b))
      (encPair (encPair encSRIInstance encSRIMatching) encUnary) encBool := by
    have hr2 : ComputableInPolyTime
        (fun q : (SRIInstance × SRIMatching) × ℕ => List.range q.1.1.numAgents)
        (encPair (encPair encSRIInstance encSRIMatching) encUnary) (encList encUnary) :=
      hr.comp (ComputableInPolyTime.fst _ _)
    have hinner : ComputableInPolyTime
        (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
          !(r.1.1.1.isBlockingPairBool r.1.1.2 r.1.2 r.2))
        (encPair (encPair (encPair encSRIInstance encSRIMatching) encUnary) encUnary) encBool := by
      have hbp := computableInPolyTime_isBlockingPairBool.comp
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
      exact ComputableInPolyTime.bool_not.comp hbp
    exact ComputableInPolyTime.allWithInput hr2 hinner
  exact ComputableInPolyTime.bool_and' computableInPolyTime_isMatchingBool
    (ComputableInPolyTime.allWithInput hr houter)

@[fun_prop]
theorem computableInPolyTime_countRank :
    ComputableInPolyTime (fun p : (SRIInstance × SRIMatching) × ℕ => p.1.1.countRank p.1.2 p.2)
      (encPair (encPair encSRIInstance encSRIMatching) encNat) encUnary := by
  let E := encPair (encPair encSRIInstance encSRIMatching) encNat
  have hr :
      ComputableInPolyTime (fun p : (SRIInstance × SRIMatching) × ℕ => List.range p.1.1.numAgents)
        E (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have htest : ComputableInPolyTime
      (fun q : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
        match q.1.1.2.ofPartner q.2 with
        | some b => decide (q.1.1.1.rank q.2 b = q.1.2)
        | none => false)
      (encPair E encUnary) encBool := by
    have hopt : ComputableInPolyTime
        (fun q : ((SRIInstance × SRIMatching) × ℕ) × ℕ => q.1.1.2.ofPartner q.2)
        (encPair E encUnary) (encOption encNat) :=
      computableInPolyTime_ofPartner_unary.comp
        (((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _))
    have hnone : ComputableInPolyTime
        (fun _ : ((SRIInstance × SRIMatching) × ℕ) × ℕ => false) (encPair E encUnary) encBool :=
      ComputableInPolyTime.const false
    have hsome : ComputableInPolyTime
        (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ =>
          decide (r.1.1.1.1.rank r.1.2 r.2 = r.1.1.2))
        (encPair (encPair E encUnary) encNat) encBool := by
      let E2 := encPair (encPair E encUnary) encNat
      have hI : ComputableInPolyTime
          (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => r.1.1.1.1) E2 encSRIInstance :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have ha : ComputableInPolyTime
          (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => r.1.2) E2 encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hb : ComputableInPolyTime
          (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => r.2) E2 encNat :=
        ComputableInPolyTime.snd _ _
      have hrk : ComputableInPolyTime
          (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => r.1.1.2) E2 encNat :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.decide_eq'
        (computableInPolyTime_rank_binary.comp ((hI.prod ha).prod hb)) hrk
    exact poly_congr (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : ((SRIInstance × SRIMatching) × ℕ) × ℕ) (b : ℕ) =>
          decide (q.1.1.1.rank q.2 b = q.1.2))
        hopt hnone hsome) fun q => by
      cases q.1.1.2.ofPartner q.2 <;> rfl
  exact ComputableInPolyTime.countPWith htest ComputableInPolyTime.id' hr

@[fun_prop]
theorem computableInPolyTime_firstChoiceCount :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1.firstChoiceCount p.2)
      (encPair encSRIInstance encSRIMatching) encUnary :=
  computableInPolyTime_countRank.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))

@[fun_prop]
theorem computableInPolyTime_maxPrefLen :
    ComputableInPolyTime SRIInstance.maxPrefLen encSRIInstance encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : (SRIInstance × ℕ) × List ℕ => max p.1.2 p.2.length)
      (encPair (encPair encSRIInstance encUnary) (encList encNat)) encUnary :=
    ComputableInPolyTime.unary_max.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)))
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encList encNat) (encL := encList (encList encNat)) (encB := encUnary)
    (step := fun (_ : SRIInstance) (s : ℕ) (l : List ℕ) => max s l.length)
    (ComputableInPolyTime.const 0)
    ⟨computableInPolyTime_prefs, hstep, inferInstance, inferInstance⟩
    (growth := fun I => (encSRIInstance I).length) ⟨.self, fun I s l hl => ?_⟩
  have hlen : l.length ≤ (encSRIInstance I).length := by
    have h1 : l.length ≤ (encList encNat l).length :=
      SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) l
    have h2 : (encList encNat l).length ≤ (encSRIInstance I).length :=
      SizedListEncoding.length_elem_le (encA := encList encNat)
        (encL := encList (encList encNat)) I.prefs l hl
    exact le_trans h1 h2
  have h1 : (encUnary (max s l.length)).length = max s l.length := List.length_replicate
  have h2 : (encUnary s).length = s := List.length_replicate
  omega

@[fun_prop]
theorem computableInPolyTime_profile :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1.profile p.2)
      (encPair encSRIInstance encSRIMatching) (encList encNat) := by
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.maxPrefLen)
      (encPair encSRIInstance encSRIMatching) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_maxPrefLen.comp (ComputableInPolyTime.fst _ _))
  have hf : ComputableInPolyTime
      (fun q : (SRIInstance × SRIMatching) × ℕ => q.1.1.countRank q.1.2 (q.2 + 1))
      (encPair (encPair encSRIInstance encSRIMatching) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_countRank.comp
        ((ComputableInPolyTime.fst _ _).prod
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _)
              (ComputableInPolyTime.const 1)))))
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hr

@[fun_prop]
theorem computableInPolyTime_reverseProfile :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1.reverseProfile p.2)
      (encPair encSRIInstance encSRIMatching) (encList encNat) :=
  (ComputableInPolyTime.listReverse encNat).comp computableInPolyTime_profile

private theorem matchingCost_eq_sum (I : SRIInstance) (M : SRIMatching) :
    I.matchingCost M = ((List.range I.numAgents).map fun a =>
      match M.ofPartner a with | some b => I.rank a b | none => 0).sum := by
  unfold matchingCost
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc a => match M.ofPartner a with | some b => acc + I.rank a b | none => acc)
        init =
      init + (l.map fun a => match M.ofPartner a with | some b => I.rank a b | none => 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases M.ofPartner x with
      | none =>
        dsimp only
        rw [ih init]
        omega
      | some b =>
        dsimp only
        rw [ih (init + I.rank x b)]
        omega
  have h0 := hgen (List.range I.numAgents) 0
  rw [Nat.zero_add] at h0
  exact h0

@[fun_prop]
theorem computableInPolyTime_matchingCost :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1.matchingCost p.2)
      (encPair encSRIInstance encSRIMatching) encNat := by
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.numAgents)
      (encPair encSRIInstance encSRIMatching) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst _ _))
  have hf : ComputableInPolyTime
      (fun q : (SRIInstance × SRIMatching) × ℕ =>
        match q.1.2.ofPartner q.2 with | some b => q.1.1.rank q.2 b | none => 0)
      (encPair (encPair encSRIInstance encSRIMatching) encUnary) encNat := by
    let E := encPair (encPair encSRIInstance encSRIMatching) encUnary
    have hopt : ComputableInPolyTime
        (fun q : (SRIInstance × SRIMatching) × ℕ => q.1.2.ofPartner q.2) E (encOption encNat) :=
      computableInPolyTime_ofPartner_unary.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    have hsome : ComputableInPolyTime
        (fun r : ((SRIInstance × SRIMatching) × ℕ) × ℕ => r.1.1.1.rank r.1.2 r.2)
        (encPair E encNat) encNat :=
      computableInPolyTime_rank_binary.comp
        ((((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.snd _ _))
    exact poly_congr (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : (SRIInstance × SRIMatching) × ℕ) (b : ℕ) => q.1.1.rank q.2 b)
        hopt (ComputableInPolyTime.const 0) hsome) fun q => by
      cases q.1.2.ofPartner q.2 <;> rfl
  exact poly_congr (ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hr)) fun p =>
    matchingCost_eq_sum p.1 p.2

@[fun_prop]
theorem computableInPolyTime_regret :
    ComputableInPolyTime (fun p : SRIInstance × SRIMatching => p.1.regret p.2)
      (encPair encSRIInstance encSRIMatching) encUnary := by
  let E := encPair encSRIInstance encSRIMatching
  have hr : ComputableInPolyTime (fun p : SRIInstance × SRIMatching => List.range p.1.numAgents)
      E (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (computableInPolyTime_numAgents.comp (ComputableInPolyTime.fst _ _))
  have hval : ComputableInPolyTime
      (fun q : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
        match q.1.1.2.ofPartner q.2 with | some b => q.1.1.1.rank q.2 b | none => 0)
      (encPair (encPair E encUnary) encUnary) encUnary := by
    let E2 := encPair (encPair E encUnary) encUnary
    have hopt : ComputableInPolyTime
        (fun q : ((SRIInstance × SRIMatching) × ℕ) × ℕ => q.1.1.2.ofPartner q.2)
        E2 (encOption encNat) :=
      computableInPolyTime_ofPartner_unary.comp
        (((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _))
    have hsome : ComputableInPolyTime
        (fun r : (((SRIInstance × SRIMatching) × ℕ) × ℕ) × ℕ => r.1.1.1.1.rank r.1.2 r.2)
        (encPair E2 encNat) encUnary :=
      computableInPolyTime_rank_unary.comp
        ((((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.snd _ _))
    exact poly_congr (ComputableInPolyTime.optionElimWithInput
        (body := fun (q : ((SRIInstance × SRIMatching) × ℕ) × ℕ) (b : ℕ) => q.1.1.1.rank q.2 b)
        hopt (ComputableInPolyTime.const 0) hsome) fun q => by
      cases q.1.1.2.ofPartner q.2 <;> rfl
  have hstep : ComputableInPolyTime
      (fun q : ((SRIInstance × SRIMatching) × ℕ) × ℕ =>
        max q.1.2 (match q.1.1.2.ofPartner q.2 with | some b => q.1.1.1.rank q.2 b | none => 0))
      (encPair (encPair E encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_max.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod hval)
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (step := fun (p : SRIInstance × SRIMatching) (s a : ℕ) =>
      max s (match p.2.ofPartner a with | some b => p.1.rank a b | none => 0))
    (ComputableInPolyTime.const 0)
    ⟨hr, hstep, inferInstance, inferInstance⟩
    (growth := fun p => (E p).length) ⟨.self, fun p s a _ => ?_⟩
  have hlen : (match p.2.ofPartner a with | some b => p.1.rank a b | none => 0) ≤ (E p).length := by
    cases p.2.ofPartner a with
    | none => exact Nat.zero_le _
    | some b =>
      have h1 : p.1.rank a b ≤ (p.1.prefList a).length := p.1.rank_le_length
      have h2 : (p.1.prefList a).length ≤ (encSRIInstance p.1).length := by
        by_cases ha : a < p.1.numAgents
        · rw [p.1.prefList_eq_getElem ha]
          have ha' : p.1.prefs[a] ∈ p.1.prefs := List.getElem_mem _
          exact le_trans
            (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _)
            (SizedListEncoding.length_elem_le (encA := encList encNat)
              (encL := encList (encList encNat)) p.1.prefs _ ha')
        · rw [p.1.prefList_of_ge (Nat.le_of_not_lt ha)]; exact Nat.zero_le _
      have h3 : (encSRIInstance p.1).length ≤ (E p).length :=
        length_le_encPair_left encSRIInstance encSRIMatching p
      exact le_trans h1 (le_trans h2 h3)
  set v := match p.2.ofPartner a with | some b => p.1.rank a b | none => 0
  have h1 : (encUnary (max s v)).length = max s v := List.length_replicate
  have h2 : (encUnary s).length = s := List.length_replicate
  omega

/-- Non-recursive equivalent of `listLexLeBool` for polynomial-time certification. -/
private def listLexLeFast (xs ys : List ℕ) : Bool :=
  match (List.range (min xs.length ys.length)).find? fun i =>
      decide (xs.getD i 0 ≠ ys.getD i 0) with
  | none => decide (xs.length ≤ ys.length)
  | some i => decide (xs.getD i 0 < ys.getD i 0)

private theorem listLexLeFast_eq_listLexLeBool (xs ys : List ℕ) :
    listLexLeFast xs ys = listLexLeBool xs ys := by
  induction xs generalizing ys with
  | nil => simp [listLexLeFast, listLexLeBool]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listLexLeFast, listLexLeBool]
    | cons y ys =>
      unfold listLexLeFast listLexLeBool
      have hmin : min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 := by
        simp [Nat.succ_min_succ]
      rw [hmin, List.range_succ_eq_map, List.find?_cons]
      simp only [List.getD_cons_zero]
      by_cases hxy : x = y
      · subst hxy
        simp only [ne_eq, not_true_eq_false, decide_false, lt_self_iff_false, ↓reduceIte]
        rw [List.find?_map]
        have hcomp :
            ((fun i => decide ((x :: xs).getD i 0 ≠ (x :: ys).getD i 0)) ∘ Nat.succ) =
              fun i => decide (xs.getD i 0 ≠ ys.getD i 0) := by
          funext i; simp
        rw [hcomp]
        have hrec := ih ys
        unfold listLexLeFast at hrec
        cases hfind : (List.range (min xs.length ys.length)).find?
            (fun i => decide (xs.getD i 0 ≠ ys.getD i 0)) with
        | none =>
          simp only [hfind, Option.map_none] at hrec ⊢
          simpa using hrec
        | some i =>
          simp only [hfind, Option.map_some, List.getD_cons_succ] at hrec ⊢
          exact hrec
      · simp only [ne_eq, hxy, not_false_eq_true, decide_true]
        by_cases hlt : x < y <;> simp [hlt]

@[fun_prop]
theorem computableInPolyTime_listLexLeBool :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listLexLeBool p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  let E := encPair (encList encNat) (encList encNat)
  have hxs : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1) E (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hys : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2) E (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hlx : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.length) E encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hxs
  have hly : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.length) E encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hys
  have hrange : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => List.range (min p.1.length p.2.length)) E (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_min.comp (hlx.prod hly))
  have htest : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => decide (q.1.1.getD q.2 0 ≠ q.1.2.getD q.2 0))
      (encPair E encUnary) encBool :=
    ComputableInPolyTime.decide_ne
      (ComputableInPolyTime.listGetDWithInput (hxs.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
      (ComputableInPolyTime.listGetDWithInput (hys.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
  have hfind : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        (List.range (min p.1.length p.2.length)).find? fun i =>
          decide (p.1.getD i 0 ≠ p.2.getD i 0))
      E (encOption encUnary) :=
    ComputableInPolyTime.findWithInput hrange htest
  have hnone : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => decide (p.1.length ≤ p.2.length)) E encBool :=
    ComputableInPolyTime.unary_le.comp (hlx.prod hly)
  have hsome : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => decide (q.1.1.getD q.2 0 < q.1.2.getD q.2 0))
      (encPair E encUnary) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.listGetDWithInput (hxs.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
      (ComputableInPolyTime.listGetDWithInput (hys.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
  exact poly_congr (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : List ℕ × List ℕ) (i : ℕ) => decide (p.1.getD i 0 < p.2.getD i 0))
      hfind hnone hsome) fun p => by
    rw [← listLexLeFast_eq_listLexLeBool]
    unfold listLexLeFast
    cases (List.range (min p.1.length p.2.length)).find?
      (fun i => decide (p.1.getD i 0 ≠ p.2.getD i 0)) <;> rfl

@[fun_prop]
theorem computableInPolyTime_decodeMatching :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeMatching p.1 p.2)
      (encPair encUnary encBits) encSRIMatching := by
  unfold decodeMatching
  let E := encPair encUnary encBits
  have hr : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1) E (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        (List.range q.1.1).find? fun b => q.1.2.getD (q.2 * q.1.1 + b) false)
      (encPair E encUnary) (encOption encUnary) := by
    let E2 := encPair E encUnary
    have hr2 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => List.range q.1.1)
        E2 (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have htest : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.1.2.getD (r.1.2 * r.1.1.1 + r.2) false)
        (encPair E2 encUnary) encBool := by
      let E3 := encPair E2 encUnary
      have hw : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.1.2) E3 encBits :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hn : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.1.1) E3 encUnary :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have ha : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.1.2) E3 encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hb : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.2) E3 encUnary :=
        ComputableInPolyTime.snd _ _
      have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hn) hb
      exact (ComputableInPolyTime.listGetD (encA := encBool) (encL := encBits) false).comp
        (hw.prod hidx)
    exact ComputableInPolyTime.findWithInput hr2 htest
  have hrow_bin : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        (List.range q.1.1).find? fun b => q.1.2.getD (q.2 * q.1.1 + b) false)
      (encPair E encUnary) (encOption encNat) := by
    have hnone : ComputableInPolyTime (fun _ : (ℕ × List Bool) × ℕ => (none : Option ℕ))
        (encPair E encUnary) (encOption encNat) := ComputableInPolyTime.const none
    have hsome : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => some r.2)
        (encPair (encPair E encUnary) encUnary) (encOption encNat) :=
      (ComputableInPolyTime.optionSome encNat).comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact poly_congr (ComputableInPolyTime.optionElimWithInput
        (body := fun (_ : (ℕ × List Bool) × ℕ) (b : ℕ) => some b)
        hrow hnone hsome) fun q => by
      cases (List.range q.1.1).find? (fun b => q.1.2.getD (q.2 * q.1.1 + b) false) <;> rfl
  exact computableInPolyTime_mkSRIMatching.comp
    (ComputableInPolyTime.mapWith hrow_bin ComputableInPolyTime.id' hr)

end Papers.arxiv_2110_02555
