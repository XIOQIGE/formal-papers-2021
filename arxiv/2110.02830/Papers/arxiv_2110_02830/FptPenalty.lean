module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.PenaltyTrial
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Time.SampleVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Randomized `FPT` Algorithm Parameterized by Penalty `q` (`thm:q:fpt`)

This module proves Theorem `thm:q:fpt` (`main.tex:234-240`, Table 1): there is a finite-control
fair-coin probabilistic multi-tape Turing machine deciding `MSAPenaltyDecision` with one-sided
bounded error (zero false positives on NO-instances, acceptance probability `≥ 2 / 3` on
YES-instances) in time `O((c ^ q + 2 ^ q) · (|enc x| + 1) ^ E)` where `q = x.budget` is the
penalty parameter.

## Main definitions

* `trialTapeLen`: random tape length `qCap x * x.dim` of one randomized trial.
* `amplifiedTapeLen`: amplified random tape length `(2 * 2 ^ qCap x) * (qCap x * x.dim)`.
* `penaltyAmplifiedPad`, `penaltyAmplified`: amplified one-sided randomized verifier repeating
  `2 * 2 ^ qCap x` independent trials of `runTrialPad`.

## Main results

* `computableInPolyTime_runTrialPad`: polynomial-time computability of the padded single trial.
* `computableInPolyTime_penaltyAmplifiedPad`: polynomial-time computability of the padded
  amplified verifier.
* `penaltyAmplified_prob_accept_ge`: on every YES-instance, `penaltyAmplified` accepts with
  probability `≥ 2 / 3` over `BitString.uniformList (amplifiedTapeLen x)`.
* `thm_q_fpt`: existence of a finite-control fair-coin `MultiTapePTM` deciding
  `MSAPenaltyDecision` with `DecidesWithBoundedErrorInTime`, zero false positives, and FPT
  worst-case running time in `q = x.budget`.
-/

public section

namespace Papers.arxiv_2110_02830

open Turing Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### Encodings and Polynomial-Time Computability of Single-Trial Subroutines -/

/-- Binary encoding of a concrete subproblem `(m, ts)`. -/
private abbrev encSubProb : SubProb ↪ List Bool :=
  encPair encUnary (encList encBits)

/-- Binary encoding of a worklist trial state `(ok, qRem, idx, worklist)`. -/
private abbrev encTrialState : TrialState ↪ List Bool :=
  encPair encBool (encPair encUnary (encPair encUnary (encList encSubProb)))

open ComputableInPolyTime in
private theorem computableInPolyTime_mkTrialState {α : Type} {encIn : α ↪ List Bool}
    {ok : α → Bool} {qRem idx : α → ℕ} {W : α → List SubProb}
    (hok : ComputableInPolyTime ok encIn encBool)
    (hq : ComputableInPolyTime qRem encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hW : ComputableInPolyTime W encIn (encList encSubProb)) :
    ComputableInPolyTime (fun a ↦ (ok a, qRem a, idx a, W a)) encIn encTrialState := by
  have h1 : ComputableInPolyTime (fun a ↦ (idx a, W a)) encIn
      (encPair encUnary (encList encSubProb)) := hidx.prod hW
  have h2 : ComputableInPolyTime (fun a ↦ (qRem a, idx a, W a)) encIn
      (encPair encUnary (encPair encUnary (encList encSubProb))) := hq.prod h1
  exact hok.prod h2

open ComputableInPolyTime in
private theorem computableInPolyTime_trialOk :
    ComputableInPolyTime (fun st : TrialState ↦ st.1) encTrialState encBool :=
  fst encBool (encPair encUnary (encPair encUnary (encList encSubProb)))

open ComputableInPolyTime in
private theorem computableInPolyTime_trialQRem :
    ComputableInPolyTime (fun st : TrialState ↦ st.2.1) encTrialState encUnary :=
  (fst encUnary (encPair encUnary (encList encSubProb))).comp
    (snd encBool (encPair encUnary (encPair encUnary (encList encSubProb))))

open ComputableInPolyTime in
private theorem computableInPolyTime_trialIdx :
    ComputableInPolyTime (fun st : TrialState ↦ st.2.2.1) encTrialState encUnary :=
  (fst encUnary (encList encSubProb)).comp
    ((snd encUnary (encPair encUnary (encList encSubProb))).comp
      (snd encBool (encPair encUnary (encPair encUnary (encList encSubProb)))))

open ComputableInPolyTime in
private theorem computableInPolyTime_trialWork :
    ComputableInPolyTime (fun st : TrialState ↦ st.2.2.2) encTrialState (encList encSubProb) :=
  (snd encUnary (encList encSubProb)).comp
    ((snd encUnary (encPair encUnary (encList encSubProb))).comp
      (snd encBool (encPair encUnary (encPair encUnary (encList encSubProb)))))

/-- Guarded `bitsMod` that outputs `0` when `m = 0`, guaranteeing `O(m)` state bound on all inputs
for `foldlWithInput_of_bounded_growth`. Agrees with `bitsMod` whenever `m ≠ 0`. -/
private def bitsModSafe (chunk : List Bool) (m : ℕ) : ℕ :=
  chunk.foldl (fun acc b ↦ if m == 0 then 0 else (2 * acc + if b then 1 else 0) % m) 0

private theorem bitsModSafe_eq_bitsMod {chunk : List Bool} {m : ℕ} (hm : m ≠ 0) :
    bitsModSafe chunk m = bitsMod chunk m := by
  have hgen : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a b ↦ if m == 0 then 0 else (2 * a + if b then 1 else 0) % m) acc =
        l.foldl (fun a b ↦ (2 * a + if b then 1 else 0) % m) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, beq_iff_eq, hm, ↓reduceIte]
  exact hgen chunk 0

open ComputableInPolyTime in
/-- `qCap` is polynomial-time computable in unary. -/
@[fun_prop]
theorem computableInPolyTime_qCap :
    ComputableInPolyTime qCap encMSAInstance encUnary :=
  computableInPolyTime_msaWitnessCap

open ComputableInPolyTime in
private theorem computableInPolyTime_bitsModSafe :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ bitsModSafe p.1 p.2)
      (encPair encBits encUnary) encUnary := by
  unfold bitsModSafe
  let encP := encPair encBits encUnary
  let encS := encPair (encPair encP encUnary) encBool
  have hlist : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1) encP (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (fst encBits encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦
        if q.1.1.2 == 0 then 0 else (2 * q.1.2 + if q.2 then 1 else 0) % q.1.1.2)
      encS encUnary := by
    have hm : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ q.1.1.2)
        encS encUnary :=
      (snd encBits encUnary).comp ((fst encP encUnary).comp (fst (encPair encP encUnary) encBool))
    have hacc : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ q.1.2)
        encS encUnary :=
      (snd encP encUnary).comp (fst (encPair encP encUnary) encBool)
    have hb : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ q.2) encS encBool :=
      snd (encPair encP encUnary) encBool
    have hbit : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ if q.2 then 1 else 0) encS encUnary :=
      ite' hb (const 1) (const 0)
    have hnum : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ 2 * q.1.2 + if q.2 then 1 else 0)
        encS encUnary :=
      unary_add' (unary_mul' (const 2) hacc) hbit
    have hcond : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ q.1.1.2 == 0) encS encBool := by
      have heq : (fun q : ((List Bool × ℕ) × ℕ) × Bool ↦ q.1.1.2 == 0) =
          fun q ↦ decide (q.1.1.2 = 0) := by
        funext q; apply Bool.eq_iff_iff.mpr; simp
      rw [heq]
      exact hm.decide_eq' (const 0)
    exact ite' hcond (const 0) (unary_mod' hnum hm)
  refine foldlWithInput_of_bounded_growth (encA := encBool) (encL := encList encBool)
    (const 0) ⟨hlist, hstep, inferInstance, inferInstance⟩
    (growth := fun p ↦ p.2) ⟨?_, fun p acc b _ ↦ ?_⟩
  · refine PolyBounded.of_forall_le 1 1 fun p ↦ ?_
    simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]
    omega
  · simp only [encUnary_apply, List.length_replicate]
    by_cases hm0 : p.2 = 0
    · simp [hm0]
    · simp only [beq_iff_eq, hm0, ↓reduceIte]
      have hlt := Nat.mod_lt (2 * acc + if b then 1 else 0) (Nat.pos_of_ne_zero hm0)
      omega

open ComputableInPolyTime in
private theorem computableInPolyTime_subHasConflict :
    ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ subHasConflict p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encUnary encUnary)) encBool := by
  let encP := encPair (encList encBits) (encPair encUnary encUnary)
  let encQ := encPair encP encBits
  have hts : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.1)
      encP (encList encBits) := fst _ _
  have hc : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.2.1) encP encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hw : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.2.2) encP encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hne : ComputableInPolyTime
      (fun p : List (List Bool) × (ℕ × ℕ) ↦ decide (p.2.1 ≠ p.2.2)) encP encBool := by
    have heq : (fun p : List (List Bool) × (ℕ × ℕ) ↦ decide (p.2.1 ≠ p.2.2)) =
        fun p ↦ !decide (p.2.1 = p.2.2) := by funext p; simp
    rw [heq]
    exact bool_not.comp (hc.decide_eq' hw)
  have hbc : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × ℕ)) × List Bool ↦ q.2.getD q.1.2.1 false) encQ encBool :=
    bitsGetDWithInput (snd encP encBits) (hc.comp (fst encP encBits)) false
  have hbw : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × ℕ)) × List Bool ↦ q.2.getD q.1.2.2 false) encQ encBool :=
    bitsGetDWithInput (snd encP encBits) (hw.comp (fst encP encBits)) false
  have ht1 : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × ℕ)) × List Bool ↦
        !q.2.getD q.1.2.1 false && q.2.getD q.1.2.2 false) (encPair encP encBits) encBool :=
    bool_and.comp ((bool_not.comp hbc).prod hbw)
  have ht2 : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × ℕ)) × List Bool ↦
        q.2.getD q.1.2.1 false && !q.2.getD q.1.2.2 false) (encPair encP encBits) encBool :=
    bool_and.comp (hbc.prod (bool_not.comp hbw))
  have ht3 : ComputableInPolyTime
      (fun q : (List (List Bool) × (ℕ × ℕ)) × List Bool ↦
        q.2.getD q.1.2.1 false && q.2.getD q.1.2.2 false) (encPair encP encBits) encBool :=
    bool_and.comp (hbc.prod hbw)
  have ha1 := anyWithInput (test := fun p t ↦ !t.getD p.2.1 false && t.getD p.2.2 false) hts ht1
  have ha2 := anyWithInput (test := fun p t ↦ t.getD p.2.1 false && !t.getD p.2.2 false) hts ht2
  have ha3 := anyWithInput (test := fun p t ↦ t.getD p.2.1 false && t.getD p.2.2 false) hts ht3
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (hne.prod ha1)).prod ha2)).prod ha3)

open ComputableInPolyTime in
private theorem computableInPolyTime_subConflictDeg :
    ComputableInPolyTime (fun p : SubProb × ℕ ↦ subConflictDeg p.1.1 p.1.2 p.2)
      (encPair encSubProb encUnary) encUnary := by
  let encP := encPair encSubProb encUnary
  let encQ := encPair encP encUnary
  have hm : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.1.1) encP encUnary :=
    (fst encUnary (encList encBits)).comp (fst encSubProb encUnary)
  have hts : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.1.2) encP (encList encBits) :=
    (snd encUnary (encList encBits)).comp (fst encSubProb encUnary)
  have hc : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.2) encP encUnary :=
    snd encSubProb encUnary
  have hfilt : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦ (List.range p.1.1).filter fun w ↦ subHasConflict p.1.2 p.2 w)
      encP (encList encUnary) :=
    filterWithInput (range.comp hm)
      (computableInPolyTime_subHasConflict.comp
        ((hts.comp (fst encP encUnary)).prod
          ((hc.comp (fst encP encUnary)).prod (snd encP encUnary))))
  exact (length_list encUnary).comp hfilt

open ComputableInPolyTime in
private theorem computableInPolyTime_subActiveCoords :
    ComputableInPolyTime (fun sp : SubProb ↦ subActiveCoords sp.1 sp.2)
      encSubProb (encList encUnary) := by
  let encQ := encPair encSubProb encUnary
  let encR := encPair encQ encBits
  have hm : ComputableInPolyTime (fun sp : SubProb ↦ sp.1) encSubProb encUnary := fst _ _
  have hts : ComputableInPolyTime (fun sp : SubProb ↦ sp.2) encSubProb (encList encBits) := snd _ _
  have hbit : ComputableInPolyTime
      (fun r : (SubProb × ℕ) × List Bool ↦ r.2.getD r.1.2 false) encR encBool :=
    bitsGetDWithInput (snd encQ encBits) ((snd encSubProb encUnary).comp (fst encQ encBits)) false
  have hnb : ComputableInPolyTime
      (fun r : (SubProb × ℕ) × List Bool ↦ !r.2.getD r.1.2 false)
      (encPair (encPair encSubProb encUnary) encBits) encBool :=
    bool_not.comp hbit
  have hbit' : ComputableInPolyTime
      (fun r : (SubProb × ℕ) × List Bool ↦ r.2.getD r.1.2 false)
      (encPair (encPair encSubProb encUnary) encBits) encBool := hbit
  have ha0 := anyWithInput (test := fun q t ↦ !t.getD q.2 false)
    (hts.comp (fst encSubProb encUnary)) hnb
  have ha1 := anyWithInput (test := fun q t ↦ t.getD q.2 false)
    (hts.comp (fst encSubProb encUnary)) hbit'
  exact filterWithInput (range.comp hm) (bool_and.comp (ha0.prod ha1))

open ComputableInPolyTime in
private theorem computableInPolyTime_subRestrictBitList :
    ComputableInPolyTime (fun p : List ℕ × List Bool ↦ subRestrictBitList p.1 p.2)
      (encPair (encList encUnary) encBits) encBits := by
  let encP := encPair (encList encUnary) encBits
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × List Bool ↦ p.1.map fun j ↦ p.2.getD j false)
      encP (encList encBool) :=
    mapWith (bitsGetDWithInput (fst encBits encUnary) (snd encBits encUnary) false)
      (snd (encList encUnary) encBits) (fst (encList encUnary) encBits)
  exact (bits_encList_polyTime encBool).2.comp hmap

open ComputableInPolyTime in
private theorem computableInPolyTime_subSplit :
    ComputableInPolyTime (fun p : SubProb × ℕ ↦ subSplit p.1.1 p.1.2 p.2)
      (encPair encSubProb encUnary) (encPair encSubProb encSubProb) := by
  let encP := encPair encSubProb encUnary
  have hm : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.1.1) encP encUnary :=
    (fst encUnary (encList encBits)).comp (fst encSubProb encUnary)
  have hts : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.1.2) encP (encList encBits) :=
    (snd encUnary (encList encBits)).comp (fst encSubProb encUnary)
  have hc : ComputableInPolyTime (fun p : SubProb × ℕ ↦ p.2) encP encUnary :=
    snd encSubProb encUnary
  have hbitc : ComputableInPolyTime
      (fun q : (SubProb × ℕ) × List Bool ↦ q.2.getD q.1.2 false) (encPair encP encBits) encBool :=
    bitsGetDWithInput (snd encP encBits) (hc.comp (fst encP encBits)) false
  have hts0 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦ p.1.2.filter fun t ↦ !t.getD p.2 false) encP (encList encBits) :=
    filterWithInput hts (bool_not.comp hbitc)
  have hts1 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦ p.1.2.filter fun t ↦ t.getD p.2 false) encP (encList encBits) :=
    filterWithInput hts hbitc
  have hyStar : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false)
      encP encBits := by
    let encQ := encPair (encList encBits) encUnary
    have hall : ComputableInPolyTime
        (fun q : List (List Bool) × ℕ ↦ q.1.all fun t ↦ t.getD q.2 false) encQ encBool :=
      allWithInput (fst (encList encBits) encUnary)
        (bitsGetDWithInput (snd encQ encBits)
          ((snd (encList encBits) encUnary).comp (fst encQ encBits)) false)
    exact (bits_encList_polyTime encBool).2.comp (mapWith hall hts1 (range.comp hm))
  have hxStar : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        let yStar := (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false
        (List.range p.1.1).map fun j ↦
          if decide (j = p.2) then false else yStar.getD j false)
      encP encBits := by
    let encPar := encPair encUnary encBits
    let encQ := encPair encPar encUnary
    have hf : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ ↦
          if decide (q.2 = q.1.1) then false else q.1.2.getD q.2 false) encQ encBool :=
      ite' ((snd encPar encUnary).decide_eq' ((fst encUnary encBits).comp (fst encPar encUnary)))
        (const false)
        (bitsGetDWithInput ((snd encUnary encBits).comp (fst encPar encUnary))
          (snd encPar encUnary) false)
    exact (bits_encList_polyTime encBool).2.comp (mapWith hf (hc.prod hyStar) (range.comp hm))
  have hraw0 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        let yStar := (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false
        let xStar := (List.range p.1.1).map fun j ↦
          if decide (j = p.2) then false else yStar.getD j false
        xStar :: p.1.2.filter fun t ↦ !t.getD p.2 false)
      encP (encList encBits) :=
    (cons encBits).comp (hxStar.prod hts0)
  have hraw1 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        let yStar := (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false
        (p.1.2.filter fun t ↦ t.getD p.2 false).map fun t ↦
          (List.range p.1.1).map fun j ↦ t.getD j false && !yStar.getD j false)
      encP (encList encBits) := by
    let encPar := encPair encUnary encBits
    let encOuter := encPair encPar encBits
    let encInner := encPair (encPair encBits encBits) encUnary
    have hinner : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × ℕ ↦
          r.1.1.getD r.2 false && !r.1.2.getD r.2 false) encInner encBool :=
      bool_and.comp
        ((bitsGetDWithInput ((fst encBits encBits).comp (fst _ _)) (snd _ _) false).prod
          (bool_not.comp
            (bitsGetDWithInput ((snd encBits encBits).comp (fst _ _)) (snd _ _) false)))
    have hrow : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool ↦
          (List.range q.1.1).map fun j ↦ q.2.getD j false && !q.1.2.getD j false)
        encOuter encBits :=
      (bits_encList_polyTime encBool).2.comp
        (mapWith hinner
          ((snd encPar encBits).prod ((snd encUnary encBits).comp (fst encPar encBits)))
          (range.comp ((fst encUnary encBits).comp (fst encPar encBits))))
    exact mapWith hrow (hm.prod hyStar) hts1
  have hA0 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        let yStar := (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false
        let xStar := (List.range p.1.1).map fun j ↦
          if decide (j = p.2) then false else yStar.getD j false
        subActiveCoords p.1.1 (xStar :: p.1.2.filter fun t ↦ !t.getD p.2 false))
      encP (encList encUnary) :=
    computableInPolyTime_subActiveCoords.comp (hm.prod hraw0)
  have hA1 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦
        let yStar := (List.range p.1.1).map fun j ↦
          (p.1.2.filter fun t ↦ t.getD p.2 false).all fun t ↦ t.getD j false
        subActiveCoords p.1.1
          ((p.1.2.filter fun t ↦ t.getD p.2 false).map fun t ↦
            (List.range p.1.1).map fun j ↦ t.getD j false && !yStar.getD j false))
      encP (encList encUnary) :=
    computableInPolyTime_subActiveCoords.comp (hm.prod hraw1)
  have hsp0 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦ (subSplit p.1.1 p.1.2 p.2).1) encP encSubProb :=
    ((length_list encUnary).comp hA0).prod
      (mapWith computableInPolyTime_subRestrictBitList hA0 hraw0)
  have hsp1 : ComputableInPolyTime
      (fun p : SubProb × ℕ ↦ (subSplit p.1.1 p.1.2 p.2).2) encP encSubProb :=
    ((length_list encUnary).comp hA1).prod
      (mapWith computableInPolyTime_subRestrictBitList hA1 hraw1)
  exact hsp0.prod hsp1

open ComputableInPolyTime in
private theorem computableInPolyTime_solveLeafPad :
    ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ solveLeafPad p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encSubProb (encPair encUnary encUnary)) (encPair encBool encUnary) := by
  let encP := encPair encSubProb (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ p.1.1) encP encUnary :=
    (fst encUnary (encList encBits)).comp (fst _ _)
  have hts : ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ p.1.2) encP (encList encBits) :=
    (snd encUnary (encList encBits)).comp (fst _ _)
  have hqRem : ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ p.2.1) encP encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hP : ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ p.2.2) encP encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hm0 : ComputableInPolyTime (fun p : SubProb × (ℕ × ℕ) ↦ p.1.1 == 0) encP encBool := by
    have heq : (fun p : SubProb × (ℕ × ℕ) ↦ p.1.1 == 0) = fun p ↦ decide (p.1.1 = 0) := by
      funext p; apply Bool.eq_iff_iff.mpr; simp
    rw [heq]; exact hm.decide_eq' (const 0)
  have hdedup : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦ p.1.2.eraseDupsBy fun a b ↦ decide (a = b))
      encP (encList encBits) :=
    eraseDupsByWithInput hts
      (((snd encP encBits).comp (fst _ _)).decide_eq' (snd (encPair encP encBits) encBits))
  have hdedupLen : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length)
      encP encUnary :=
    (length_list encBits).comp hdedup
  have hlenOk : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        decide ((p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length ≤ p.1.1 + p.2.1 + 1))
      encP encBool :=
    unary_le' hdedupLen (unary_add' (unary_add' hm hqRem) (const 1))
  have hmt : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).isEmpty)
      encP encBool :=
    (listIsEmpty' encBits).comp hdedup
  have hnSub : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))
      encP encUnary :=
    binary_min_unary' hP (binary_two_pow.comp hdedupLen)
  have hinst : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        MSAInstance.mk p.1.1 (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)) 0)
      encP encMSAInstance :=
    computableInPolyTime_msaMk hm hdedup (const 0)
  have hfull : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)
      encP encUnary :=
    unary_sub' hnSub (const 1)
  have hlca : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        bitListLevel (maskLCA ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)))
      encP encUnary :=
    computableInPolyTime_bitListLevel.comp (computableInPolyTime_maskLCA.comp (hinst.prod hfull))
  have htab : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        (dwTable ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))).getD
            (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1) 0)
      encP encUnary :=
    listGetDWithInput (computableInPolyTime_dwTable.comp (hinst.prod hnSub)) hfull 0
  have hcost : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        bitListLevel (maskLCA ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)) +
        (dwTable ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))).getD
            (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1) 0)
      encP encUnary :=
    unary_add' hlca htab
  have hpen : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        (bitListLevel (maskLCA ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)) +
        (dwTable ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))).getD
            (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1) 0) - p.1.1)
      encP encUnary :=
    unary_sub' hcost hm
  have hokCond : ComputableInPolyTime
      (fun p : SubProb × (ℕ × ℕ) ↦
        decide (p.1.1 ≤ bitListLevel (maskLCA ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)) +
        (dwTable ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))).getD
            (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1) 0) &&
        decide ((bitListLevel (maskLCA ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1)) +
        (dwTable ⟨p.1.1, p.1.2.eraseDupsBy fun a b ↦ decide (a = b), 0⟩
          (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length))).getD
            (min p.2.2 (2 ^ (p.1.2.eraseDupsBy fun a b ↦ decide (a = b)).length) - 1) 0) - p.1.1 ≤
          p.2.1))
      encP encBool :=
    bool_and.comp ((unary_le' hm hcost).prod (unary_le' hpen hqRem))
  exact ite' hm0 (const (true, 0))
    (ite' hlenOk
      (ite' hmt (const (false, 0))
        (ite' hokCond ((const true).prod hpen) (const (false, 0))))
      (const (false, 0)))

private def trialStepLeaf (P : ℕ) (st : TrialState) : TrialState :=
  let sp := st.2.2.2.headD (0, [])
  let res := solveLeafPad sp.1 sp.2 st.2.1 P
  if res.1 then (true, st.2.1 - res.2, st.2.2.1, st.2.2.2.tail) else (false, 0, 0, [])

private def trialStepIsos (st : TrialState) : List ℕ :=
  let sp := st.2.2.2.headD (0, [])
  (List.range sp.1).filter fun c ↦ subConflictDeg sp.1 sp.2 c == 0

private def trialStepIso (st : TrialState) : TrialState :=
  let sp := st.2.2.2.headD (0, [])
  let c := (trialStepIsos st).headD 0
  let pair := subSplit sp.1 sp.2 c
  (true, st.2.1, st.2.2.1, pair.1 :: pair.2 :: st.2.2.2.tail)

private def trialStepRand (x : MSAInstance) (w : List Bool) (st : TrialState) : TrialState :=
  let sp := st.2.2.2.headD (0, [])
  let chunk := (w.drop (st.2.2.1 * x.dim)).take x.dim
  let c := bitsModSafe chunk sp.1
  let d := subConflictDeg sp.1 sp.2 c
  if decide (1 ≤ d) && decide (d ≤ st.2.1) then
    let pair := subSplit sp.1 sp.2 c
    (true, st.2.1 - d, st.2.2.1 + 1, pair.1 :: pair.2 :: st.2.2.2.tail)
  else
    (false, 0, 0, [])

/-- Equivalent list-primitive form of `trialStep` using `isEmpty`/`headD`/`tail` and `bitsModSafe`.
-/
private def trialStepExec (x : MSAInstance) (w : List Bool) (P : ℕ) (st : TrialState) :
    TrialState :=
  if !st.1 then
    (false, 0, 0, [])
  else if st.2.2.2.isEmpty then
    st
  else
    let sp := st.2.2.2.headD (0, [])
    if !(decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
        decide (st.2.1 ≤ qCap x) && decide (st.2.2.1 ≤ qCap x)) then
      (false, 0, 0, [])
    else if decide (sp.1 ≤ 4 * qCap x) then
      trialStepLeaf P st
    else if !(trialStepIsos st).isEmpty then
      trialStepIso st
    else
      trialStepRand x w st

private theorem trialStepExec_eq_trialStep (x : MSAInstance) (w : List Bool) (P : ℕ)
    (st : TrialState) : trialStepExec x w P st = trialStep x w P st := by
  obtain ⟨ok, qRem, idx, W⟩ := st
  cases ok
  · rfl
  · cases W with
    | nil => rfl
    | cons sp rest =>
      change (if !((decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
            decide (qRem ≤ qCap x) && decide (idx ≤ qCap x))) then (false, 0, 0, [])
          else if decide (sp.1 ≤ 4 * qCap x) then trialStepLeaf P (true, qRem, idx, sp :: rest)
          else if !(trialStepIsos (true, qRem, idx, sp :: rest)).isEmpty then
            trialStepIso (true, qRem, idx, sp :: rest)
          else trialStepRand x w (true, qRem, idx, sp :: rest)) =
          (if !((decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
            decide (qRem ≤ qCap x) && decide (idx ≤ qCap x))) then (false, 0, 0, [])
          else if decide (sp.1 ≤ 4 * qCap x) then
            let res := solveLeafPad sp.1 sp.2 qRem P
            if res.1 then (true, qRem - res.2, idx, rest) else (false, 0, 0, [])
          else
            let isos := (List.range sp.1).filter fun c ↦ subConflictDeg sp.1 sp.2 c == 0
            if !isos.isEmpty then
              let c := isos.headD 0
              let sp2 := subSplit sp.1 sp.2 c
              (true, qRem, idx, sp2.1 :: sp2.2 :: rest)
            else
              let c := bitsMod ((w.drop (idx * x.dim)).take x.dim) sp.1
              let d := subConflictDeg sp.1 sp.2 c
              if decide (1 ≤ d) && decide (d ≤ qRem) then
                let sp2 := subSplit sp.1 sp.2 c
                (true, qRem - d, idx + 1, sp2.1 :: sp2.2 :: rest)
              else (false, 0, 0, []))
      by_cases hguard : (decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
          decide (qRem ≤ qCap x) && decide (idx ≤ qCap x)) = true
      · by_cases hsmall : sp.1 ≤ 4 * qCap x
        · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hsmall]
          rfl
        · have hne0 : sp.1 ≠ 0 := by omega
          simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false hsmall,
            trialStepIsos, trialStepIso, trialStepRand, List.headD_cons, List.tail_cons,
            bitsModSafe_eq_bitsMod hne0]
      · have hf : (decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
            decide (qRem ≤ qCap x) && decide (idx ≤ qCap x)) = false := by
          cases h : decide (sp.1 ≤ x.dim) && sp.2.all (fun t ↦ decide (t.length = sp.1)) &&
            decide (qRem ≤ qCap x) && decide (idx ≤ qCap x) <;> simp_all
        simp [hf]

open ComputableInPolyTime in
private theorem computableInPolyTime_trialStepIsos :
    ComputableInPolyTime trialStepIsos encTrialState (encList encUnary) := by
  unfold trialStepIsos
  have hW := computableInPolyTime_trialWork
  have hsp : ComputableInPolyTime (fun st : TrialState ↦ st.2.2.2.headD (0, []))
      encTrialState encSubProb := (headD (encA := encSubProb) (0, [])).comp hW
  have hmi : ComputableInPolyTime (fun st : TrialState ↦ (st.2.2.2.headD (0, [])).1)
      encTrialState encUnary := (fst encUnary (encList encBits)).comp hsp
  have htest : ComputableInPolyTime
      (fun q : TrialState × ℕ ↦
        subConflictDeg (q.1.2.2.2.headD (0, [])).1 (q.1.2.2.2.headD (0, [])).2 q.2 == 0)
      (encPair encTrialState encUnary) encBool := by
    have heq' : (fun q : TrialState × ℕ ↦
          subConflictDeg (q.1.2.2.2.headD (0, [])).1 (q.1.2.2.2.headD (0, [])).2 q.2 == 0) =
        fun q ↦ decide (subConflictDeg (q.1.2.2.2.headD (0, [])).1
          (q.1.2.2.2.headD (0, [])).2 q.2 = 0) := by
      funext q; apply Bool.eq_iff_iff.mpr; simp
    rw [heq']
    exact (computableInPolyTime_subConflictDeg.comp
      ((hsp.comp (fst encTrialState encUnary)).prod (snd encTrialState encUnary))).decide_eq'
      (const 0)
  exact filterWithInput (range.comp hmi) htest

open ComputableInPolyTime in
private theorem computableInPolyTime_trialStepLeaf :
    ComputableInPolyTime (fun p : ℕ × TrialState ↦ trialStepLeaf p.1 p.2)
      (encPair encUnary encTrialState) encTrialState := by
  unfold trialStepLeaf
  let encP := encPair encUnary encTrialState
  have hP : ComputableInPolyTime (fun p : ℕ × TrialState ↦ p.1) encP encUnary := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × TrialState ↦ p.2) encP encTrialState := snd _ _
  have hqRem := computableInPolyTime_trialQRem.comp hst
  have hidx := computableInPolyTime_trialIdx.comp hst
  have hW := computableInPolyTime_trialWork.comp hst
  have hsp : ComputableInPolyTime (fun p : ℕ × TrialState ↦ p.2.2.2.2.headD (0, []))
      encP encSubProb := (headD (encA := encSubProb) (0, [])).comp hW
  have hrest : ComputableInPolyTime (fun p : ℕ × TrialState ↦ p.2.2.2.2.tail)
      encP (encList encSubProb) := (listTail encSubProb).comp hW
  have hleaf : ComputableInPolyTime
      (fun p : ℕ × TrialState ↦
        solveLeafPad (p.2.2.2.2.headD (0, [])).1 (p.2.2.2.2.headD (0, [])).2 p.2.2.1 p.1)
      encP (encPair encBool encUnary) :=
    computableInPolyTime_solveLeafPad.comp (hsp.prod (hqRem.prod hP))
  have hgood := computableInPolyTime_mkTrialState (const true)
    (unary_sub' hqRem ((snd encBool encUnary).comp hleaf)) hidx hrest
  exact ite' ((fst encBool encUnary).comp hleaf) hgood (const (false, 0, 0, []))

private theorem computableInPolyTime_congr {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (h : ComputableInPolyTime f encA encB)
    (heq : ∀ x, f x = g x) : ComputableInPolyTime g encA encB := by
  have : f = g := funext heq
  exact this ▸ h

open ComputableInPolyTime in
private theorem computableInPolyTime_trialStepIso :
    ComputableInPolyTime trialStepIso encTrialState encTrialState := by
  have hqRem := computableInPolyTime_trialQRem
  have hidx := computableInPolyTime_trialIdx
  have hW := computableInPolyTime_trialWork
  have hsp : ComputableInPolyTime (fun st : TrialState ↦ st.2.2.2.headD (0, []))
      encTrialState encSubProb := (headD (encA := encSubProb) (0, [])).comp hW
  have hrest : ComputableInPolyTime (fun st : TrialState ↦ st.2.2.2.tail)
      encTrialState (encList encSubProb) := (listTail encSubProb).comp hW
  have hcIso : ComputableInPolyTime (fun st : TrialState ↦ (trialStepIsos st).headD 0)
      encTrialState encUnary := (headD (encA := encUnary) 0).comp computableInPolyTime_trialStepIsos
  have hpair := computableInPolyTime_subSplit.comp (hsp.prod hcIso)
  have hW' := cons' ((fst encSubProb encSubProb).comp hpair)
    (cons' ((snd encSubProb encSubProb).comp hpair) hrest)
  refine computableInPolyTime_congr
    (computableInPolyTime_mkTrialState (const true) hqRem hidx hW') fun st ↦ ?_
  simp only [trialStepIso, Function.comp_apply]

open ComputableInPolyTime in
private theorem computableInPolyTime_trialStepRand :
    ComputableInPolyTime (fun p : (MSAInstance × List Bool) × TrialState ↦
        trialStepRand p.1.1 p.1.2 p.2)
      (encPair (encPair encMSAInstance encBits) encTrialState) encTrialState := by
  let encXW := encPair encMSAInstance encBits
  let encP := encPair encXW encTrialState
  have hx : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × TrialState ↦ p.1.1)
      encP encMSAInstance := (fst encMSAInstance encBits).comp (fst encXW encTrialState)
  have hw : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × TrialState ↦ p.1.2)
      encP encBits := (snd encMSAInstance encBits).comp (fst encXW encTrialState)
  have hst : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × TrialState ↦ p.2)
      encP encTrialState := snd encXW encTrialState
  have hqRem := computableInPolyTime_trialQRem.comp hst
  have hidx := computableInPolyTime_trialIdx.comp hst
  have hW := computableInPolyTime_trialWork.comp hst
  have hsp : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × TrialState ↦ p.2.2.2.2.headD (0, []))
      encP encSubProb := (headD (encA := encSubProb) (0, [])).comp hW
  have hrest : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × TrialState ↦ p.2.2.2.2.tail)
      encP (encList encSubProb) := (listTail encSubProb).comp hW
  have hmi : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × TrialState ↦ (p.2.2.2.2.headD (0, [])).1)
      encP encUnary := (fst encUnary (encList encBits)).comp hsp
  have hdim : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × TrialState ↦ p.1.1.dim)
      encP encUnary := computableInPolyTime_msaDim.comp hx
  have hchunk := bitsTakeWithInput (bitsDropWithInput hw (unary_mul' hidx hdim)) hdim
  have hcRand := computableInPolyTime_bitsModSafe.comp (hchunk.prod hmi)
  have hdRand := computableInPolyTime_subConflictDeg.comp (hsp.prod hcRand)
  have hpair := computableInPolyTime_subSplit.comp (hsp.prod hcRand)
  have hcond := bool_and.comp ((unary_le' (const 1) hdRand).prod (unary_le' hdRand hqRem))
  have hW' := cons' ((fst encSubProb encSubProb).comp hpair)
    (cons' ((snd encSubProb encSubProb).comp hpair) hrest)
  have hgood := computableInPolyTime_mkTrialState (const true) (unary_sub' hqRem hdRand)
    (unary_add' hidx (const 1)) hW'
  refine computableInPolyTime_congr (ite' hcond hgood (const (false, 0, 0, []))) fun p ↦ ?_
  simp only [trialStepRand, Function.comp_apply]

open ComputableInPolyTime in
private theorem computableInPolyTime_trialStep :
    ComputableInPolyTime (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦
        trialStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMSAInstance encBits) encUnary) encTrialState)
      encTrialState := by
  let encXW := encPair encMSAInstance encBits
  let encIn := encPair encXW encUnary
  let encP := encPair encIn encTrialState
  have hxw : ComputableInPolyTime (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ p.1.1)
      encP encXW := (fst encXW encUnary).comp (fst encIn encTrialState)
  have hx : ComputableInPolyTime (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ p.1.1.1)
      encP encMSAInstance := (fst encMSAInstance encBits).comp hxw
  have hP : ComputableInPolyTime (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ p.1.2)
      encP encUnary := (snd encXW encUnary).comp (fst encIn encTrialState)
  have hst : ComputableInPolyTime (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ p.2)
      encP encTrialState := snd encIn encTrialState
  have hok := bool_not.comp (computableInPolyTime_trialOk.comp hst)
  have hqRem := computableInPolyTime_trialQRem.comp hst
  have hidx := computableInPolyTime_trialIdx.comp hst
  have hW := computableInPolyTime_trialWork.comp hst
  have hWmt := (listIsEmpty' encSubProb).comp hW
  have hsp : ComputableInPolyTime
      (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ p.2.2.2.2.headD (0, []))
      encP encSubProb := (headD (encA := encSubProb) (0, [])).comp hW
  have hmi : ComputableInPolyTime
      (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ (p.2.2.2.2.headD (0, [])).1)
      encP encUnary := (fst encUnary (encList encBits)).comp hsp
  have htsi : ComputableInPolyTime
      (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦ (p.2.2.2.2.headD (0, [])).2)
      encP (encList encBits) := (snd encUnary (encList encBits)).comp hsp
  have hdim := computableInPolyTime_msaDim.comp hx
  have hqc := computableInPolyTime_qCap.comp hx
  have hallLen : ComputableInPolyTime
      (fun p : ((MSAInstance × List Bool) × ℕ) × TrialState ↦
        (p.2.2.2.2.headD (0, [])).2.all fun t ↦ decide (t.length = (p.2.2.2.2.headD (0, [])).1))
      encP encBool := by
    have htest : ComputableInPolyTime
        (fun q : (((MSAInstance × List Bool) × ℕ) × TrialState) × List Bool ↦
          decide (q.2.length = (q.1.2.2.2.2.headD (0, [])).1)) (encPair encP encBits) encBool :=
      (computableInPolyTime_bitsLength.comp (snd encP encBits)).decide_eq'
        (hmi.comp (fst encP encBits))
    exact allWithInput htsi htest
  have hguard := bool_not.comp (bool_and.comp
    ((bool_and.comp ((bool_and.comp ((unary_le' hmi hdim).prod hallLen)).prod
      (unary_le' hqRem hqc))).prod (unary_le' hidx hqc)))
  have hsmall := unary_le' hmi (unary_mul' (const 4) hqc)
  have hisoCond := bool_not.comp
    ((listIsEmpty' encUnary).comp (computableInPolyTime_trialStepIsos.comp hst))
  have hleafB := computableInPolyTime_trialStepLeaf.comp (hP.prod hst)
  have hisoB := computableInPolyTime_trialStepIso.comp hst
  have hrandB := computableInPolyTime_trialStepRand.comp (hxw.prod hst)
  have hbr1 := ite' hisoCond hisoB hrandB
  have hbr2 := ite' hsmall hleafB hbr1
  have hbr3 := ite' hguard (const (false, 0, 0, [])) hbr2
  have hbr4 := ite' hWmt hst hbr3
  refine computableInPolyTime_congr (ite' hok (const (false, 0, 0, [])) hbr4) fun p ↦ ?_
  rw [← trialStepExec_eq_trialStep]
  simp only [trialStepExec, Function.comp_apply]

/-! ### Unconditional Linear Per-Step State Growth and `ComputableInPolyTime` of `runTrialPad` -/

/-- Splitting `(mi, tsi)` increases the encoded `encSubProb` sum by at most `16 * mi + 20`. -/
private theorem length_encSubProb_split_le {mi c : ℕ} {tsi : List (List Bool)}
    (hwf : ∀ t ∈ tsi, t.length = mi) :
    2 * (encSubProb (subSplit mi tsi c).1).length + 1 +
        (2 * (encSubProb (subSplit mi tsi c).2).length + 1) ≤
      (2 * (encSubProb (mi, tsi)).length + 1) + (16 * mi + 20) := by
  obtain ⟨hd0, hd1, hlen_add, hwf0, hwf1⟩ := subSplit_size_bounds mi c tsi
  have hsum_const : ∀ (l : List (List Bool)) (k : ℕ),
      (∀ t ∈ l, t.length = k) →
      (encList encBits l).length = l.length * (2 * k + 1) := by
    intro l k hl
    rw [length_encList]
    have hmap : l.map (fun a ↦ 2 * (encBits a).length + 1) =
        List.replicate l.length (2 * k + 1) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < l.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate, encBits_apply]
      rw [hl (l[i]'hi') (List.getElem_mem hi')]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hts_len := hsum_const tsi mi hwf
  have hsp0_len := hsum_const (subSplit mi tsi c).1.2 (subSplit mi tsi c).1.1 hwf0
  have hsp1_len := hsum_const (subSplit mi tsi c).2.2 (subSplit mi tsi c).2.1 hwf1
  have hmass :
      (subSplit mi tsi c).1.2.length * (2 * (subSplit mi tsi c).1.1 + 1) +
        (subSplit mi tsi c).2.2.length * (2 * (subSplit mi tsi c).2.1 + 1) ≤
      (tsi.length + 1) * (2 * mi + 1) := by
    calc (subSplit mi tsi c).1.2.length * (2 * (subSplit mi tsi c).1.1 + 1) +
          (subSplit mi tsi c).2.2.length * (2 * (subSplit mi tsi c).2.1 + 1)
        ≤ (subSplit mi tsi c).1.2.length * (2 * mi + 1) +
            (subSplit mi tsi c).2.2.length * (2 * mi + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = ((subSplit mi tsi c).1.2.length + (subSplit mi tsi c).2.2.length) * (2 * mi + 1) := by
          ring
      _ = (tsi.length + 1) * (2 * mi + 1) := by rw [hlen_add]
  have hadd : (tsi.length + 1) * (2 * mi + 1) = tsi.length * (2 * mi + 1) + (2 * mi + 1) := by ring
  simp only [encSubProb, length_encPair, encUnary_apply, List.length_replicate, hts_len, hsp0_len,
    hsp1_len]
  omega

/-- Unconditional per-step state growth bound for `trialStep` under `encTrialState`. -/
private theorem length_encTrialState_trialStep_le (x : MSAInstance) (w : List Bool) (P : ℕ)
    (st : TrialState) :
    (encTrialState (trialStep x w P st)).length ≤
      (encTrialState st).length + (16 * x.dim + 32) := by
  have hfalse : (encTrialState (false, 0, 0, [])).length = 5 := by
    simp [encTrialState, encBool_apply, encUnary_apply]
  rcases trialStep_cases x w P st with h1 | h2 | ⟨qRem', sp, rest, hW, hq, heq⟩ |
      ⟨qRem', idx', c, mi, tsi, rest, hW, hmi, hwf, hq, hidx, heq⟩
  · rw [h1, hfalse]; omega
  · rw [h2]; omega
  · obtain ⟨ok, qRem, idx, W⟩ := st
    dsimp only at hW hq heq
    subst hW
    rw [heq]
    simp only [encTrialState, length_encPair, encBool_apply, List.length_cons, List.length_nil,
      encUnary_apply, List.length_replicate, length_encList, List.map_cons, List.sum_cons]
    omega
  · obtain ⟨ok, qRem, idx, W⟩ := st
    dsimp only at hW hq hidx heq
    subst hW
    rw [heq]
    have hsp := length_encSubProb_split_le (c := c) hwf
    simp only [encSubProb, length_encPair, encUnary_apply, List.length_replicate,
      length_encList] at hsp
    simp only [encTrialState, length_encPair, encBool_apply, List.length_cons, List.length_nil,
      encUnary_apply, List.length_replicate, length_encList, List.map_cons, List.sum_cons]
    omega

/-- Helper: final worklist state after `2 * x.dim + 2 * qCap x + 1` steps of `trialStep`. -/
private def runTrialFinal (x : MSAInstance) (w : List Bool) (P : ℕ) : TrialState :=
  (List.range (2 * x.dim + 2 * qCap x + 1)).foldl
    (fun st _ ↦ trialStep x w P st) (true, qCap x, 0, [(x.dim, x.terminals)])

open ComputableInPolyTime in
private theorem computableInPolyTime_runTrialFinal :
    ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ runTrialFinal p.1.1 p.1.2 p.2)
      (encPair (encPair encMSAInstance encBits) encUnary) encTrialState := by
  unfold runTrialFinal
  let encXW := encPair encMSAInstance encBits
  let encP := encPair encXW encUnary
  have hx : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1)
      encP encMSAInstance := (fst encMSAInstance encBits).comp (fst encXW encUnary)
  have hdim : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.dim)
      encP encUnary := computableInPolyTime_msaDim.comp hx
  have hts : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.terminals)
      encP (encList encBits) := computableInPolyTime_msaTerminals.comp hx
  have hqc : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ qCap p.1.1)
      encP encUnary := computableInPolyTime_qCap.comp hx
  have hsteps : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦ 2 * p.1.1.dim + 2 * qCap p.1.1 + 1)
      encP encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hdim) (unary_mul' (const 2) hqc)) (const 1)
  have hinit : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦
        ((true, qCap p.1.1, 0, [(p.1.1.dim, p.1.1.terminals)]) : TrialState))
      encP encTrialState :=
    computableInPolyTime_mkTrialState (const true) hqc (const 0)
      (cons' (hdim.prod hts) (const []))
  have hstep : ComputableInPolyTime
      (fun q : (((MSAInstance × List Bool) × ℕ) × TrialState) × ℕ ↦
        trialStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
      (encPair (encPair encP encTrialState) encUnary) encTrialState :=
    computableInPolyTime_trialStep.comp (fst (encPair encP encTrialState) encUnary)
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    hinit ⟨range.comp hsteps, hstep, inferInstance, inferInstance⟩
    (growth := fun p ↦ 16 * p.1.1.dim + 32) ⟨?_, fun p st _ _ ↦
      length_encTrialState_trialStep_le p.1.1 p.1.2 p.2 st⟩
  refine PolyBounded.of_forall_le 32 1 fun p ↦ ?_
  have h1 := dim_le_length_encMSAInstance p.1.1
  simp only [length_encPair, pow_one]
  omega

open ComputableInPolyTime in
/-- The padded single randomized trial `runTrialPad` is polynomial-time computable in
`(x, w, P)` with `P` in unary. -/
theorem computableInPolyTime_runTrialPad :
    ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ runTrialPad p.1.1 p.1.2 p.2)
      (encPair (encPair encMSAInstance encBits) encUnary) encBool := by
  have heq : (fun p : (MSAInstance × List Bool) × ℕ ↦ runTrialPad p.1.1 p.1.2 p.2) =
      fun p ↦
        if !(msaWellFormedBool p.1.1 && hasAssumption1Bool p.1.1) then false
        else if decide (p.1.1.terminals.length * p.1.1.dim ≤ p.1.1.dim + p.1.1.budget) then true
        else
          (runTrialFinal p.1.1 p.1.2 p.2).1 && (runTrialFinal p.1.1 p.1.2 p.2).2.2.2.isEmpty := by
    funext p; rfl
  rw [heq]
  let encP := encPair (encPair encMSAInstance encBits) encUnary
  have hx : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1)
      encP encMSAInstance := (fst encMSAInstance encBits).comp (fst _ _)
  have hdim : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.dim)
      encP encUnary := computableInPolyTime_msaDim.comp hx
  have hts : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.terminals)
      encP (encList encBits) := computableInPolyTime_msaTerminals.comp hx
  have hbud : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.budget)
      encP encNat := computableInPolyTime_msaBudget.comp hx
  have hpre : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦
        !(msaWellFormedBool p.1.1 && hasAssumption1Bool p.1.1))
      encP encBool :=
    bool_not.comp (bool_and.comp
      ((computableInPolyTime_msaWellFormedBool.comp hx).prod
        (computableInPolyTime_hasAssumption1Bool.comp hx)))
  have htriv : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦
        decide (p.1.1.terminals.length * p.1.1.dim ≤ p.1.1.dim + p.1.1.budget))
      encP encBool :=
    binary_le'
      (unary_to_binary.comp (unary_mul' ((length_list encBits).comp hts) hdim))
      (binary_add' (unary_to_binary.comp hdim) hbud)
  have hacc : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦
        (runTrialFinal p.1.1 p.1.2 p.2).1 && (runTrialFinal p.1.1 p.1.2 p.2).2.2.2.isEmpty)
      encP encBool :=
    bool_and.comp
      (((fst encBool _).comp computableInPolyTime_runTrialFinal).prod
        ((listIsEmpty' encSubProb).comp
          ((snd encUnary _).comp ((snd encUnary _).comp
            ((snd encBool _).comp computableInPolyTime_runTrialFinal)))))
  exact ite' hpre (const false) (ite' htriv (const true) hacc)

/-! ### Amplification to One-Sided Error `≤ 1 / 3` and `thm:q:fpt` (`main.tex:234-240`) -/

/-- Random tape length of a single randomized penalty trial. -/
@[expose] def trialTapeLen (x : MSAInstance) : ℕ :=
  qCap x * x.dim

/-- Number of independent repetitions `2 * 2 ^ qCap x` for one-sided error `≤ 1 / 3`. -/
@[expose] def amplifiedTrials (x : MSAInstance) : ℕ :=
  2 * 2 ^ qCap x

/-- Total random tape length `(2 * 2 ^ qCap x) * (qCap x * x.dim)` of the amplified verifier. -/
@[expose] def amplifiedTapeLen (x : MSAInstance) : ℕ :=
  amplifiedTrials x * trialTapeLen x

/-- Padded version of `amplifiedTapeLen`: equals `amplifiedTapeLen x` at `P = 2 ^ (qCap x + 1)`. -/
@[expose] def amplifiedTapeLenPad (p : MSAInstance × ℕ) : ℕ :=
  min p.2 (2 * 2 ^ qCap p.1) * (qCap p.1 * p.1.dim)

/-- Padded amplified verifier running `min P (2 * 2 ^ qCap x)` independent single trials on
disjoint slices of `w` of length `qCap x * x.dim`. -/
@[expose] def penaltyAmplifiedPad (p : (MSAInstance × List Bool) × ℕ) : Bool :=
  let x := p.1.1
  let w := p.1.2
  let P := p.2
  let numTrials := min P (2 * 2 ^ qCap x)
  let tLen := qCap x * x.dim
  (List.range numTrials).any fun j ↦ runTrialPad x ((w.drop (j * tLen)).take tLen) P

/-- Unpadded amplified verifier evaluated at padding `P = 2 ^ (5 * qCap x + 1)`. -/
@[expose] def penaltyAmplified (p : MSAInstance × List Bool) : Bool :=
  penaltyAmplifiedPad (p, 2 ^ (5 * qCap p.1 + 1))

open ComputableInPolyTime in
theorem computableInPolyTime_amplifiedTapeLenPad :
    ComputableInPolyTime amplifiedTapeLenPad (encPair encMSAInstance encUnary) encUnary := by
  unfold amplifiedTapeLenPad
  let encP := encPair encMSAInstance encUnary
  have hx : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.1) encP encMSAInstance := fst _ _
  have hP : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.2) encP encUnary := snd _ _
  have hqc : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ qCap p.1) encP encUnary :=
    computableInPolyTime_qCap.comp hx
  have hdim : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.1.dim) encP encUnary :=
    computableInPolyTime_msaDim.comp hx
  have htrials : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ min p.2 (2 * 2 ^ qCap p.1))
      encP encUnary :=
    binary_min_unary' hP (binary_mul' (const 2) (binary_two_pow.comp hqc))
  exact unary_mul' htrials (unary_mul' hqc hdim)

open ComputableInPolyTime in
theorem computableInPolyTime_penaltyAmplifiedPad :
    ComputableInPolyTime penaltyAmplifiedPad
      (encPair (encPair encMSAInstance encBits) encUnary) encBool := by
  unfold penaltyAmplifiedPad
  let encP := encPair (encPair encMSAInstance encBits) encUnary
  let encQ := encPair encP encUnary
  have hx : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1)
      encP encMSAInstance := (fst encMSAInstance encBits).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.2)
      encP encBits := (snd encMSAInstance encBits).comp (fst _ _)
  have hP : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.2)
      encP encUnary := snd _ _
  have hqc : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ qCap p.1.1)
      encP encUnary := computableInPolyTime_qCap.comp hx
  have hdim : ComputableInPolyTime (fun p : (MSAInstance × List Bool) × ℕ ↦ p.1.1.dim)
      encP encUnary := computableInPolyTime_msaDim.comp hx
  have hnum : ComputableInPolyTime
      (fun p : (MSAInstance × List Bool) × ℕ ↦ min p.2 (2 * 2 ^ qCap p.1.1))
      encP encUnary :=
    binary_min_unary' hP (binary_mul' (const 2) (binary_two_pow.comp hqc))
  have htLen : ComputableInPolyTime
      (fun q : ((MSAInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.1.dim) encQ encUnary :=
    hdim.comp (fst encP encUnary)
  have htLenQ : ComputableInPolyTime
      (fun q : ((MSAInstance × List Bool) × ℕ) × ℕ ↦ qCap q.1.1.1 * q.1.1.1.dim) encQ encUnary :=
    unary_mul' (hqc.comp (fst encP encUnary)) htLen
  have hslice : ComputableInPolyTime
      (fun q : ((MSAInstance × List Bool) × ℕ) × ℕ ↦
        (q.1.1.2.drop (q.2 * (qCap q.1.1.1 * q.1.1.1.dim))).take (qCap q.1.1.1 * q.1.1.1.dim))
      encQ encBits :=
    bitsTakeWithInput
      (bitsDropWithInput (hw.comp (fst encP encUnary))
        (unary_mul' (snd encP encUnary) htLenQ))
      htLenQ
  have hbody : ComputableInPolyTime
      (fun q : ((MSAInstance × List Bool) × ℕ) × ℕ ↦
        runTrialPad q.1.1.1
          ((q.1.1.2.drop (q.2 * (qCap q.1.1.1 * q.1.1.1.dim))).take (qCap q.1.1.1 * q.1.1.1.dim))
          q.1.2)
      encQ encBool :=
    computableInPolyTime_runTrialPad.comp
      (((hx.comp (fst encP encUnary)).prod hslice).prod (hP.comp (fst encP encUnary)))
  exact anyWithInput (range.comp hnum) hbody

/-- One-sided soundness (zero false positives) for `penaltyAmplified`. -/
theorem penaltyAmplified_sound {x : MSAInstance} {w : List Bool}
    (hacc : penaltyAmplified (x, w) = true) : x ∈ MSAPenaltyDecision := by
  simp only [penaltyAmplified, penaltyAmplifiedPad, List.any_eq_true] at hacc
  obtain ⟨j, _, hj⟩ := hacc
  exact runTrialPad_sound (le_refl _) hj

/-- Exact failure probability of `n` independent repetitions of `f` on disjoint `tLen`-bit slices
of a uniform random bitstring of length `n * tLen`. -/
private theorem uniformList_any_false_eq_pow (f : List Bool → Bool) (tLen : ℕ) :
    ∀ n : ℕ,
      ((BitString.uniformList (n * tLen)).map fun w ↦
          (List.range n).any fun j ↦ f ((w.drop (j * tLen)).take tLen)) false =
        (((BitString.uniformList tLen).map f) false) ^ n
  | 0 => by
    simp [BitString.uniformList_zero]
  | n + 1 => by
    have hmul : (n + 1) * tLen = tLen + n * tLen := by ring
    rw [hmul, BitString.uniformList_add, PMF.map_bind]
    -- Split `any` over `List.range (n + 1)` into index `0` (`left`) and indices `j + 1` (`right`).
    have hsplit : ∀ (left : List Bool), left.length = tLen →
        ∀ (right : List Bool),
          ((List.range (n + 1)).any fun j ↦
              f (((left ++ right).drop (j * tLen)).take tLen)) =
            (f left || (List.range n).any fun j ↦ f ((right.drop (j * tLen)).take tLen)) := by
      intro left hleft right
      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
      congr 1
      · simp [hleft]
      · apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply]
        refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
        have hdrop : (left ++ right).drop ((j + 1) * tLen) = right.drop (j * tLen) := by
          have hadd : (j + 1) * tLen = left.length + j * tLen := by rw [hleft]; ring
          rw [hadd, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
        rw [hdrop]
    have hbind_eq :
        ((BitString.uniformList tLen).bind fun left ↦
          ((BitString.uniformList (n * tLen)).map (left ++ ·)).map fun w ↦
            (List.range (n + 1)).any fun j ↦ f ((w.drop (j * tLen)).take tLen)) =
        (BitString.uniformList tLen).bind fun left ↦
          (BitString.uniformList (n * tLen)).map fun right ↦
            f left || (List.range n).any fun j ↦ f ((right.drop (j * tLen)).take tLen) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun left hleft ↦ ?_
      have hlen : left.length = tLen := BitString.length_of_mem_support_uniformList hleft
      rw [PMF.map_comp]
      congr 1
      funext right
      exact hsplit left hlen right
    rw [hbind_eq]
    -- Product formula for independent `or = false`.
    have hor_prod : ∀ (μ ν : PMF (List Bool)) (g h : List Bool → Bool),
        (μ.bind fun a ↦ ν.map fun b ↦ g a || h b) false = (μ.map g false) * (ν.map h false) := by
      intro μ ν g h
      simp only [PMF.bind_apply, PMF.map_apply]
      rw [← ENNReal.tsum_mul_right]
      congr 1; funext a
      cases hg : g a <;> simp
    rw [hor_prod, uniformList_any_false_eq_pow f tLen n, pow_succ']

/-- **Amplified One-Sided Acceptance Probability (`≥ 2 / 3`)**: on every YES-instance
`x ∈ MSAPenaltyDecision`, `penaltyAmplified` accepts with probability at least `2 / 3` over a
uniform random tape of length `amplifiedTapeLen x`. -/
theorem penaltyAmplified_prob_accept_ge {x : MSAInstance} (hx : x ∈ MSAPenaltyDecision) :
    (2 / 3 : ENNReal) ≤
      ((BitString.uniformList (amplifiedTapeLen x)).map fun w ↦ [penaltyAmplified (x, w)])
        [true] := by
  let P := 2 ^ (5 * qCap x + 1)
  let tLen := trialTapeLen x
  let R := amplifiedTrials x
  have hmin : min P (2 * 2 ^ qCap x) = R := by
    refine Nat.min_eq_right ?_
    have : 2 * 2 ^ qCap x = 2 ^ (qCap x + 1) := by rw [pow_succ, mul_comm]
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  let g : List Bool → Bool := fun w ↦
    (List.range R).any fun j ↦ runTrialPad x ((w.drop (j * tLen)).take tLen) P
  have hg_eq : ∀ w, penaltyAmplified (x, w) = g w := by
    intro w
    simp [penaltyAmplified, penaltyAmplifiedPad, P, tLen, R, trialTapeLen, amplifiedTrials, hmin, g]
  have hmap_sing :
      ((BitString.uniformList (amplifiedTapeLen x)).map fun w ↦ [penaltyAmplified (x, w)]) [true] =
        ((BitString.uniformList (amplifiedTapeLen x)).map g) true := by
    simp only [PMF.map_apply, hg_eq]
    congr 1; funext w
    by_cases h : g w = true <;> simp [h]
  rw [hmap_sing]
  -- Sum of `true` and `false` probabilities equals `1`.
  have hsum1 : ((BitString.uniformList (amplifiedTapeLen x)).map g) true +
      ((BitString.uniformList (amplifiedTapeLen x)).map g) false = 1 := by
    have hts := ((BitString.uniformList (amplifiedTapeLen x)).map g).tsum_coe
    rw [tsum_bool, add_comm] at hts
    exact hts
  -- Bound the failure probability `((uniformList ...).map g) false ≤ 1 / 3`.
  have hfail_le :
      ((BitString.uniformList (amplifiedTapeLen x)).map g) false ≤ (1 / 3 : ENNReal) := by
    change ((BitString.uniformList (R * tLen)).map g) false ≤ (1 / 3 : ENNReal)
    rw [uniformList_any_false_eq_pow (fun w ↦ runTrialPad x w P) tLen R]
    rw [BitString.uniformList_map_apply (fun w ↦ runTrialPad x w P) tLen false]
    -- Convert to `ℝ` and apply `Real.pow_le_one_third`.
    set nFail := (Finset.univ.filter fun r : Fin tLen → Bool ↦
      runTrialPad x (List.ofFn r) P = false).card
    set nAcc := (Finset.univ.filter fun r : Fin tLen → Bool ↦
      runTrialPad x (List.ofFn r) P = true).card
    have hdisj : Disjoint
        (Finset.univ.filter fun r : Fin tLen → Bool ↦ runTrialPad x (List.ofFn r) P = true)
        (Finset.univ.filter fun r : Fin tLen → Bool ↦ runTrialPad x (List.ofFn r) P = false) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      exact Bool.noConfusion ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have htot : nAcc + nFail = 2 ^ tLen := by
      have hun : (Finset.univ.filter fun r : Fin tLen → Bool ↦
            runTrialPad x (List.ofFn r) P = true) ∪
          (Finset.univ.filter fun r : Fin tLen → Bool ↦
            runTrialPad x (List.ofFn r) P = false) = Finset.univ := by
        ext r; cases h : runTrialPad x (List.ofFn r) P <;> simp [h]
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hun, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      exact hcard.symm
    have hcnt := runTrialPad_count_ge (x := x) (P := P) (le_refl _) hx
    have hfailR : ((nFail : ℝ) / (2 : ℝ) ^ tLen) ≤ 1 - ((2 : ℝ) ^ qCap x)⁻¹ := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ tLen := by positivity
      have hposQ : (0 : ℝ) < (2 : ℝ) ^ qCap x := by positivity
      have hcntR : (2 : ℝ) ^ tLen ≤ (2 : ℝ) ^ qCap x * (nAcc : ℝ) := by
        exact_mod_cast hcnt
      have htotR : (nAcc : ℝ) + (nFail : ℝ) = (2 : ℝ) ^ tLen := by exact_mod_cast htot
      have h1 : ((2 : ℝ) ^ qCap x)⁻¹ ≤ (nAcc : ℝ) / (2 : ℝ) ^ tLen := by
        rw [inv_eq_one_div, div_le_div_iff₀ hposQ hpos]
        linarith
      have h2 : (nAcc : ℝ) / (2 : ℝ) ^ tLen + (nFail : ℝ) / (2 : ℝ) ^ tLen = 1 := by
        rw [← add_div, htotR, div_self hpos.ne']
      linarith
    have hpowR : ((nFail : ℝ) / (2 : ℝ) ^ tLen) ^ R ≤ 1 / 3 := by
      refine Real.pow_le_one_third (by positivity) hfailR ?_
      have hR : (R : ℝ) = 2 * (2 : ℝ) ^ qCap x := by simp [R, amplifiedTrials]
      rw [hR]
      have hne : ((2 : ℝ) ^ qCap x) ≠ 0 := by positivity
      field_simp
      linarith
    have hcast : ((nFail : ENNReal) / (2 : ENNReal) ^ tLen) ^ R =
        ENNReal.ofReal (((nFail : ℝ) / (2 : ℝ) ^ tLen) ^ R) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
      simp
    rw [hcast]
    calc ENNReal.ofReal (((nFail : ℝ) / (2 : ℝ) ^ tLen) ^ R)
        ≤ ENNReal.ofReal (1 / 3 : ℝ) := ENNReal.ofReal_le_ofReal hpowR
      _ = (1 / 3 : ENNReal) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
  have h13 : (2 / 3 : ENNReal) + (1 / 3 : ENNReal) = 1 := by
    rw [← ENNReal.add_div, show (2 : ENNReal) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hlt_top : ((BitString.uniformList (amplifiedTapeLen x)).map g) false ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hfail_le
  have hle' : (2 / 3 : ENNReal) + ((BitString.uniformList (amplifiedTapeLen x)).map g) false ≤
      ((BitString.uniformList (amplifiedTapeLen x)).map g) true +
        ((BitString.uniformList (amplifiedTapeLen x)).map g) false := by
    rw [hsum1, ← h13]
    exact add_le_add_right hfail_le _
  exact (ENNReal.add_le_add_iff_right hlt_top).mp hle'

/-- **Theorem (`thm:q:fpt`, `main.tex:234-240`, Table 1)**:
There exists a finite-control fair-coin probabilistic multi-tape Turing machine deciding
`MSAPenaltyDecision` with bounded one-sided error (zero false positives on NO-instances,
acceptance probability `≥ 2 / 3` on YES-instances) in worst-case time
`O((c ^ q + 2 ^ q) · (|enc x| + 1) ^ E)` where `q = x.budget` is the penalty parameter. -/
theorem thm_q_fpt :
    ∃ (C c E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State)
      (T : MSAInstance → ℕ),
      machine.DecidesWithBoundedErrorInTime encMSAInstance MSAPenaltyDecision T ∧
      (∀ x, x ∉ MSAPenaltyDecision →
        ProbComp.eval (machine.runClosed (T x) (encMSAInstance x)) = PMF.pure [false]) ∧
      ∀ x, T x ≤ C * ((c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E) := by
  -- Step 1: `ComputableInO` bound for `amplifiedTapeLen` via `exists_computableInO_pad`.
  have hν₁ : ComputableInPolyTime (fun x : MSAInstance ↦ qCap x + 1) encMSAInstance encUnary :=
    ComputableInPolyTime.unary_add' computableInPolyTime_qCap (ComputableInPolyTime.const 1)
  obtain ⟨C₁, D₁, hℓ_raw⟩ :=
    ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_amplifiedTapeLenPad hν₁
  have hℓ_eq : (fun x : MSAInstance ↦ amplifiedTapeLenPad (x, 2 ^ (qCap x + 1))) =
      amplifiedTapeLen := by
    funext x
    have hpow : 2 ^ (qCap x + 1) = 2 * 2 ^ qCap x := by rw [pow_succ, mul_comm]
    simp [amplifiedTapeLenPad, amplifiedTapeLen, amplifiedTrials, trialTapeLen, hpow]
  have hℓ : ComputableInO amplifiedTapeLen encMSAInstance encUnary
      (fun x ↦ C₁ * 2 ^ (D₁ * (qCap x + 1)) * ((encMSAInstance x).length + 1) ^ D₁)
      (fun x ↦ C₁ * 2 ^ (D₁ * (qCap x + 1)) * ((encMSAInstance x).length + 1) ^ D₁) := by
    rwa [hℓ_eq] at hℓ_raw
  -- Step 2: `ComputableInO` bound for `penaltyAmplified` via `exists_computableInO_pad`.
  have hν₂ : ComputableInPolyTime (fun p : MSAInstance × List Bool ↦ 5 * qCap p.1 + 1)
      (encPair encMSAInstance encBits) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5)
        (computableInPolyTime_qCap.comp (ComputableInPolyTime.fst encMSAInstance encBits)))
      (ComputableInPolyTime.const 1)
  obtain ⟨C₂, D₂, hV⟩ :=
    ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_penaltyAmplifiedPad hν₂
  -- Step 3: Uniform per-instance bound `B x = C_B * (c ^ x.budget * (|enc x| + 1) ^ E)`.
  let D : ℕ := max D₁ D₂ + 1
  let c : ℕ := 2 ^ (6 * D)
  let E : ℕ := 3 * D
  let C_B : ℕ := 1 + C₁ * 2 ^ D + C₂ * 2 ^ D * 4 ^ D
  let B : MSAInstance → ℕ := fun x ↦
    C_B * (c ^ x.budget * ((encMSAInstance x).length + 1) ^ E)
  have hc_pos : 1 ≤ c := Nat.one_le_two_pow
  have hB : ∀ x w, w.length = amplifiedTapeLen x →
      (encMSAInstance x).length +
        C₁ * 2 ^ (D₁ * (qCap x + 1)) * ((encMSAInstance x).length + 1) ^ D₁ +
        C₂ * 2 ^ (D₂ * (5 * qCap x + 1)) *
          ((encPair encMSAInstance encBits (x, w)).length + 1) ^ D₂ ≤ B x := by
    intro x w hw
    set L := (encMSAInstance x).length
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hq_le_bud : qCap x ≤ x.budget := Nat.min_le_left _ _
    have hdim_le : x.dim ≤ L := dim_le_length_encMSAInstance x
    have hts_le : x.terminals.length ≤ L := terminals_length_le_length_encMSAInstance x
    have hq_le_L2 : qCap x ≤ (L + 1) ^ 2 := by
      have h1 : qCap x ≤ x.terminals.length * x.dim := Nat.min_le_right _ _
      calc qCap x ≤ x.terminals.length * x.dim := h1
        _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (L + 1) ^ 2 := by ring
    have hw_le : w.length ≤ 2 * 2 ^ qCap x * (L + 1) ^ 3 := by
      rw [hw, amplifiedTapeLen, amplifiedTrials, trialTapeLen]
      calc 2 * 2 ^ qCap x * (qCap x * x.dim)
          ≤ 2 * 2 ^ qCap x * ((L + 1) ^ 2 * (L + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_le_L2 (by omega))
        _ = 2 * 2 ^ qCap x * (L + 1) ^ 3 := by ring
    have hpair_le : (encPair encMSAInstance encBits (x, w)).length + 1 ≤
        4 * 2 ^ qCap x * (L + 1) ^ 3 := by
      simp only [length_encPair, encBits_apply]
      have h2L : 2 * L + 2 ≤ 2 * 2 ^ qCap x * (L + 1) ^ 3 := by
        have h1 : 1 ≤ 2 ^ qCap x := Nat.one_le_two_pow
        have h2 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by omega) _
        calc 2 * L + 2 = 2 * 1 * (L + 1) := by ring
          _ ≤ 2 * 2 ^ qCap x * (L + 1) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      have h4 : 2 * 2 ^ qCap x * (L + 1) ^ 3 + 2 * 2 ^ qCap x * (L + 1) ^ 3 =
          4 * 2 ^ qCap x * (L + 1) ^ 3 := by ring
      linarith
    have hD₁ : D₁ ≤ D := (le_max_left D₁ D₂).trans (Nat.le_succ _)
    have hD₂ : D₂ ≤ D := (le_max_right D₁ D₂).trans (Nat.le_succ _)
    have hterm0 : L ≤ c ^ x.budget * (L + 1) ^ E := by
      have h1 : 1 ≤ c ^ x.budget := Nat.one_le_pow _ _ hc_pos
      have h2 : L ≤ (L + 1) ^ E := (Nat.le_succ L).trans (Nat.le_self_pow (by omega) _)
      simpa using Nat.mul_le_mul h1 h2
    have hterm1 : C₁ * 2 ^ (D₁ * (qCap x + 1)) * (L + 1) ^ D₁ ≤
        (C₁ * 2 ^ D) * (c ^ x.budget * (L + 1) ^ E) := by
      have hp1 : 2 ^ (D₁ * (qCap x + 1)) ≤ 2 ^ D * c ^ x.budget := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        have ha : 2 ^ D₁ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD₁
        have hb : 2 ^ (D₁ * qCap x) ≤ c ^ x.budget := by
          dsimp only [c]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        calc 2 ^ (D₁ * qCap x) * 2 ^ D₁ = 2 ^ D₁ * 2 ^ (D₁ * qCap x) := mul_comm _ _
          _ ≤ 2 ^ D * c ^ x.budget := Nat.mul_le_mul ha hb
      have hLpow : (L + 1) ^ D₁ ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
      calc C₁ * 2 ^ (D₁ * (qCap x + 1)) * (L + 1) ^ D₁
          ≤ C₁ * (2 ^ D * c ^ x.budget) * (L + 1) ^ E :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C₁ hp1) hLpow
        _ = (C₁ * 2 ^ D) * (c ^ x.budget * (L + 1) ^ E) := by ring
    have hterm2 : C₂ * 2 ^ (D₂ * (5 * qCap x + 1)) *
          ((encPair encMSAInstance encBits (x, w)).length + 1) ^ D₂ ≤
        (C₂ * 2 ^ D * 4 ^ D) * (c ^ x.budget * (L + 1) ^ E) := by
      have hpow_pair : ((encPair encMSAInstance encBits (x, w)).length + 1) ^ D₂ ≤
          4 ^ D * 2 ^ (D₂ * qCap x) * (L + 1) ^ E := by
        calc ((encPair encMSAInstance encBits (x, w)).length + 1) ^ D₂
            ≤ (4 * 2 ^ qCap x * (L + 1) ^ 3) ^ D₂ := Nat.pow_le_pow_left hpair_le D₂
          _ = 4 ^ D₂ * (2 ^ qCap x) ^ D₂ * ((L + 1) ^ 3) ^ D₂ := by
              rw [mul_pow, mul_pow]
          _ = 4 ^ D₂ * 2 ^ (D₂ * qCap x) * (L + 1) ^ (3 * D₂) := by
              rw [← pow_mul, ← pow_mul, mul_comm (qCap x) D₂]
          _ ≤ 4 ^ D * 2 ^ (D₂ * qCap x) * (L + 1) ^ E :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hD₂))
                (Nat.pow_le_pow_right hL1 (by omega))
      have hpow_exp : 2 ^ (D₂ * (5 * qCap x + 1)) * 2 ^ (D₂ * qCap x) ≤ 2 ^ D * c ^ x.budget := by
        rw [← pow_add]
        have hexp : D₂ * (5 * qCap x + 1) + D₂ * qCap x = D₂ + 6 * D₂ * qCap x := by ring
        rw [hexp, pow_add]
        have ha : 2 ^ D₂ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD₂
        have hb : 2 ^ (6 * D₂ * qCap x) ≤ c ^ x.budget := by
          dsimp only [c]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        exact Nat.mul_le_mul ha hb
      calc C₂ * 2 ^ (D₂ * (5 * qCap x + 1)) *
            ((encPair encMSAInstance encBits (x, w)).length + 1) ^ D₂
          ≤ C₂ * 2 ^ (D₂ * (5 * qCap x + 1)) * (4 ^ D * 2 ^ (D₂ * qCap x) * (L + 1) ^ E) :=
            Nat.mul_le_mul_left _ hpow_pair
        _ = C₂ * 4 ^ D * (2 ^ (D₂ * (5 * qCap x + 1)) * 2 ^ (D₂ * qCap x)) * (L + 1) ^ E := by ring
        _ ≤ C₂ * 4 ^ D * (2 ^ D * c ^ x.budget) * (L + 1) ^ E :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_exp)
        _ = (C₂ * 2 ^ D * 4 ^ D) * (c ^ x.budget * (L + 1) ^ E) := by ring
    dsimp only [B, C_B]
    have hdist : (1 + C₁ * 2 ^ D + C₂ * 2 ^ D * 4 ^ D) * (c ^ x.budget * (L + 1) ^ E) =
        c ^ x.budget * (L + 1) ^ E +
          (C₁ * 2 ^ D) * (c ^ x.budget * (L + 1) ^ E) +
          (C₂ * 2 ^ D * 4 ^ D) * (c ^ x.budget * (L + 1) ^ E) := by ring
    rw [hdist]
    exact Nat.add_le_add (Nat.add_le_add hterm0 hterm1) hterm2
  -- Step 4: Synthesize the finite-control fair-coin `MultiTapePTM` via
  -- `exists_machine_sampleVerify_of_bound`.
  obtain ⟨c_sv, k, State, hFin, machine, hmach⟩ :=
    Cslib.Complexity.exists_machine_sampleVerify_of_bound hℓ hV hB
  let T : MSAInstance → ℕ := fun x ↦ c_sv * B x + c_sv
  refine ⟨c_sv * C_B + c_sv, c, E, k, State, hFin, machine, T, ?_, ?_, ?_⟩
  · -- `DecidesWithBoundedErrorInTime`
    intro x
    obtain ⟨hhalt, heval⟩ := hmach x
    refine ⟨hhalt, ?_⟩
    rw [heval]
    change (2 / 3 : ENNReal) ≤
      ((BitString.uniformList (amplifiedTapeLen x)).map fun w ↦ [penaltyAmplified (x, w)])
        [MultiTapeTM.indicator MSAPenaltyDecision x]
    by_cases hx : x ∈ MSAPenaltyDecision
    · simp only [MultiTapeTM.indicator, hx, ↓reduceIte]
      exact penaltyAmplified_prob_accept_ge hx
    · simp only [MultiTapeTM.indicator, hx, ↓reduceIte]
      have hall_f : ∀ w, penaltyAmplified (x, w) = false := by
        intro w
        cases h : penaltyAmplified (x, w)
        · rfl
        · exact absurd (penaltyAmplified_sound h) hx
      have hconst : ((BitString.uniformList (amplifiedTapeLen x)).map fun w ↦
            [penaltyAmplified (x, w)]) = PMF.pure [false] := by
        simp only [hall_f]
        exact PMF.map_const _ [false]
      rw [hconst, PMF.pure_apply_self]
      exact ENNReal.div_le_of_le_mul (by norm_num)
  · -- Zero false positives on NO-instances
    intro x hx
    rw [(hmach x).2]
    change ((BitString.uniformList (amplifiedTapeLen x)).map fun w ↦
        [penaltyAmplified (x, w)]) = PMF.pure [false]
    have hall_f : ∀ w, penaltyAmplified (x, w) = false := by
      intro w
      cases h : penaltyAmplified (x, w)
      · rfl
      · exact absurd (penaltyAmplified_sound h) hx
    simp only [hall_f]
    exact PMF.map_const _ [false]
  · -- FPT time bound `O((c ^ q + 2 ^ q) * (|enc x| + 1) ^ E)`
    intro x
    have h1 : 1 ≤ (c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E :=
      Nat.mul_pos (Nat.add_pos_right _ (Nat.two_pow_pos _)) (Nat.pow_pos (Nat.succ_pos _))
    have h2 : B x ≤
        C_B * ((c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E) := by
      dsimp only [B]
      exact Nat.mul_le_mul_left C_B (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    calc T x = c_sv * B x + c_sv := rfl
      _ ≤ c_sv * (C_B * ((c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E)) +
            c_sv * ((c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E) :=
          Nat.add_le_add (Nat.mul_le_mul_left c_sv h2) (Nat.le_mul_of_pos_right c_sv h1)
      _ = (c_sv * C_B + c_sv) *
            ((c ^ x.budget + 2 ^ x.budget) * ((encMSAInstance x).length + 1) ^ E) := by ring

end Papers.arxiv_2110_02830
