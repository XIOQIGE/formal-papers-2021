module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import Papers.arxiv_2104_14171.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Section 5 (Part Ia): 2SAT Reduction Construction and Polynomial-Time Bound

Defines the polynomial-time reduction `borderBlocksToTwoSAT` from border-block
`StringEquations` instances to `Cslib.Complexity.TwoSAT` (`arXiv:2104.14171`, Proposition 8).
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped List

/-! ### Proposition 8 (`prop:P-border-blocks` & `prop:P-size2`): 2SAT reduction -/

/-- Variable ID for `X_p ⪯ ℓ` in the 2SAT encoding (`0 ≤ ℓ ≤ t`). -/
@[expose] def borderVarId (t p ℓ : ℕ) : ℕ := p * (t + 1) + ℓ

theorem borderVarId_eq (t p ℓ : ℕ) : borderVarId t p ℓ = p * (t + 1) + ℓ := rfl

/-- List of border substrings (length-`ℓ` prefixes for equations starting with `b` and length-`ℓ`
suffixes for equations ending with `b`). -/
@[expose] def borderSubstrings (sys : StringEquationsSystem) (b ℓ : ℕ) : List (List ℕ) :=
  let starts := (sys.equations.filter fun eq ↦ eq.blocks.getD 0 0 == b).map fun eq ↦
    eq.target.take ℓ
  let ends := (sys.equations.filter fun eq ↦
      eq.blocks.getD (eq.blocks.length - 1) 0 == b).map fun eq ↦
    eq.target.drop (eq.target.length - ℓ)
  starts ++ ends

theorem borderSubstrings_eq (sys : StringEquationsSystem) (b ℓ : ℕ) :
    borderSubstrings sys b ℓ =
      ((sys.equations.filter fun eq ↦ eq.blocks.getD 0 0 == b).map fun eq ↦ eq.target.take ℓ) ++
      ((sys.equations.filter fun eq ↦
          eq.blocks.getD (eq.blocks.length - 1) 0 == b).map fun eq ↦
        eq.target.drop (eq.target.length - ℓ)) :=
  rfl

/-- Executable validity test for assigning length `ℓ` to border block `b`: every equation starting
or ending with `b` has target length `≥ ℓ`, and all resulting border substrings coincide. -/
@[expose] def isValidLengthBool (sys : StringEquationsSystem) (b ℓ : ℕ) : Bool :=
  let fitStart := sys.equations.all fun eq ↦
    if eq.blocks.getD 0 0 == b then decide (ℓ ≤ eq.target.length) else true
  let fitEnd := sys.equations.all fun eq ↦
    if eq.blocks.getD (eq.blocks.length - 1) 0 == b then decide (ℓ ≤ eq.target.length) else true
  let strs := borderSubstrings sys b ℓ
  let allEq := match strs with
    | [] => true
    | s :: rest => rest.all fun u ↦ decide (u = s)
  fitStart && fitEnd && allEq

theorem isValidLengthBool_eq (sys : StringEquationsSystem) (b ℓ : ℕ) :
    isValidLengthBool sys b ℓ =
      ((sys.equations.all fun eq ↦
          if eq.blocks.getD 0 0 == b then decide (ℓ ≤ eq.target.length) else true) &&
        (sys.equations.all fun eq ↦
          if eq.blocks.getD (eq.blocks.length - 1) 0 == b then decide (ℓ ≤ eq.target.length)
          else true) &&
        match borderSubstrings sys b ℓ with
        | [] => true
        | s :: rest => rest.all fun u ↦ decide (u = s)) :=
  rfl

/-- Position of block `b` in `bs` (computable in polynomial time). -/
@[expose] def idxOfNat (bs : List ℕ) (b : ℕ) : ℕ :=
  ((List.range bs.length).filter fun p ↦ bs.getD p 0 == b).getD 0 0

theorem idxOfNat_eq {bs : List ℕ} (hnodup : bs.Nodup) {b : ℕ} (hb : b ∈ bs) :
    idxOfNat bs b < bs.length ∧ bs.getD (idxOfNat bs b) 0 = b := by
  obtain ⟨p, hp, hbp⟩ := List.getElem_of_mem hb
  have hfilt_eq : ((List.range bs.length).filter fun i ↦ bs.getD i 0 == b) = [p] := by
    have hmem_p : p ∈ (List.range bs.length).filter fun i ↦ bs.getD i 0 == b := by
      rw [List.mem_filter, List.mem_range, beq_iff_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hp, Option.getD_some]
      exact ⟨hp, hbp⟩
    have huniq : ∀ i ∈ (List.range bs.length).filter fun i ↦ bs.getD i 0 == b, i = p := by
      intro i hi
      rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some] at hi
      exact (List.Nodup.getElem_inj_iff hnodup).1 (hi.2.trans hbp.symm)
    have hnd : ((List.range bs.length).filter fun i ↦ bs.getD i 0 == b).Nodup :=
      List.nodup_range.filter _
    rcases h : ((List.range bs.length).filter fun i ↦ bs.getD i 0 == b) with _ | ⟨x, xs⟩
    · rw [h] at hmem_p; simp at hmem_p
    · rw [h] at huniq hnd
      have hx : x = p := huniq x List.mem_cons_self
      subst hx
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy : y = x := huniq y (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [List.nodup_cons] at hnd
        exact absurd (hy ▸ List.mem_cons_self) hnd.1
  simp only [idxOfNat, hfilt_eq, List.getD_cons_zero]
  refine ⟨hp, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hbp]

/-- Polynomial-time reduction from border-block `StringEquations` to `Cslib.Complexity.TwoSAT`,
following `arXiv:2104.14171`, Proposition 8 (`prop:P-border-blocks`). -/
@[expose] def borderBlocksToTwoSAT (sys : StringEquationsSystem) : CNF ℕ :=
  if !(wellFormedBool sys && hasOnlyBorderBlocksBool sys &&
      sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length)) then
    [[]]
  else
    let bs := sys.blockVars
    let k := bs.length
    let t := sys.maxTargetLen
    let blockClauses : CNF ℕ := (List.range k).flatMap fun p ↦
      let b := bs.getD p 0
      let cNotEmpty : Clause ℕ := [(borderVarId t p 0, false)]
      let cUpper : Clause ℕ := [(borderVarId t p t, true)]
      let cMono : CNF ℕ := (List.range t).map fun ℓ ↦
        [(borderVarId t p ℓ, false), (borderVarId t p (ℓ + 1), true)]
      let cValid : CNF ℕ := ((List.range t).filter fun ℓ ↦
          !(isValidLengthBool sys b (ℓ + 1))).map fun ℓ ↦
        [(borderVarId t p (ℓ + 1), false), (borderVarId t p ℓ, true)]
      [cNotEmpty, cUpper] ++ cMono ++ cValid
    let eqClauses : CNF ℕ := sys.equations.flatMap fun eq ↦
      let m := eq.blocks.length
      let L := eq.target.length
      let p := idxOfNat bs (eq.blocks.getD 0 0)
      let q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
      if m == 1 then
        [[(borderVarId t p (L - 1), false)], [(borderVarId t p L, true)]]
      else
        let cTwo : CNF ℕ := if m == 2 then
          (List.range L).map fun ℓ ↦
            [(borderVarId t p ℓ, false), (borderVarId t q (L - 1 - ℓ), false)]
          else []
        let cSmall : CNF ℕ := (List.range (L + 1)).map fun ℓ ↦
          if ℓ + m ≤ L + 1 then
            [(borderVarId t p ℓ, true), (borderVarId t q (L + 1 - m - ℓ), true)]
          else
            [(borderVarId t p ℓ, true)]
        cTwo ++ cSmall
    blockClauses ++ eqClauses

theorem borderBlocksToTwoSAT_eq (sys : StringEquationsSystem) :
    borderBlocksToTwoSAT sys =
      if !(wellFormedBool sys && hasOnlyBorderBlocksBool sys &&
          sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length)) then
        [[]]
      else
        let bs := sys.blockVars
        let k := bs.length
        let t := sys.maxTargetLen
        let blockClauses : CNF ℕ := (List.range k).flatMap fun p ↦
          let b := bs.getD p 0
          let cNotEmpty : Clause ℕ := [(borderVarId t p 0, false)]
          let cUpper : Clause ℕ := [(borderVarId t p t, true)]
          let cMono : CNF ℕ := (List.range t).map fun ℓ ↦
            [(borderVarId t p ℓ, false), (borderVarId t p (ℓ + 1), true)]
          let cValid : CNF ℕ := ((List.range t).filter fun ℓ ↦
              !(isValidLengthBool sys b (ℓ + 1))).map fun ℓ ↦
            [(borderVarId t p (ℓ + 1), false), (borderVarId t p ℓ, true)]
          [cNotEmpty, cUpper] ++ cMono ++ cValid
        let eqClauses : CNF ℕ := sys.equations.flatMap fun eq ↦
          let m := eq.blocks.length
          let L := eq.target.length
          let p := idxOfNat bs (eq.blocks.getD 0 0)
          let q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
          if m == 1 then
            [[(borderVarId t p (L - 1), false)], [(borderVarId t p L, true)]]
          else
            let cTwo : CNF ℕ := if m == 2 then
              (List.range L).map fun ℓ ↦
                [(borderVarId t p ℓ, false), (borderVarId t q (L - 1 - ℓ), false)]
              else []
            let cSmall : CNF ℕ := (List.range (L + 1)).map fun ℓ ↦
              if ℓ + m ≤ L + 1 then
                [(borderVarId t p ℓ, true), (borderVarId t q (L + 1 - m - ℓ), true)]
              else
                [(borderVarId t p ℓ, true)]
            cTwo ++ cSmall
        blockClauses ++ eqClauses :=
  rfl

theorem computableInPolyTime_borderBlocksToTwoSAT :
    ComputableInPolyTime borderBlocksToTwoSAT encStringEquations encCNF := by
  have hwf := computableInPolyTime_wellFormedBool ComputableInPolyTime.id'
  have hbord := computableInPolyTime_hasOnlyBorderBlocksBool ComputableInPolyTime.id'
  have heqs := computableInPolyTime_sys_equations ComputableInPolyTime.id'
  have hlenOk : ComputableInPolyTime
      (fun sys : StringEquationsSystem ↦
        sys.equations.all fun eq ↦ decide (eq.blocks.length ≤ eq.target.length))
      encStringEquations encBool := by
    refine ComputableInPolyTime.allWithInput heqs ?_
    exact ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_blocks (.snd encStringEquations encStringEquation)))
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_target (.snd encStringEquations encStringEquation)))
  have hbad := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hbord) hlenOk)
  have hvar : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × ℕ ↦ borderVarId z.1.1 z.1.2 z.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
    unfold borderVarId
    let encT := encPair encUnary encUnary
    have ht : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ z.1.1) (encPair encT encUnary) encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (.fst encT encUnary)
    have hp : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ z.1.2) (encPair encT encUnary) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (.fst encT encUnary)
    have hℓ : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ z.2) (encPair encT encUnary) encUnary :=
      .snd encT encUnary
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp
          (hp.prod (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1))))
        hℓ)
  have hborderStrs : ComputableInPolyTime
      (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ borderSubstrings z.1.1 z.1.2 z.2)
      (encPair (encPair encStringEquations encNat) encUnary) (encList (encList encNat)) := by
    unfold borderSubstrings
    let encSB := encPair encStringEquations encNat
    let encSBL := encPair encSB encUnary
    have hsys : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.1.1)
        encSBL encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations encNat).comp (.fst encSB encUnary)
    have hb : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.1.2)
        encSBL encNat :=
      (ComputableInPolyTime.snd encStringEquations encNat).comp (.fst encSB encUnary)
    have hℓ : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.2)
        encSBL encUnary := .snd encSB encUnary
    have hfiltS : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          z.1.1.equations.filter fun eq ↦ eq.blocks.getD 0 0 == z.1.2)
        encSBL (encList encStringEquation) := by
      refine ComputableInPolyTime.filterWithInput (computableInPolyTime_sys_equations hsys) ?_
      have hhd := ComputableInPolyTime.listGetDWithInput (encA := encNat)
        (computableInPolyTime_eq_blocks (.snd encSBL encStringEquation))
        (ComputableInPolyTime.const 0) 0
      exact (ComputableInPolyTime.decide_eq' hhd
        (hb.comp (.fst encSBL encStringEquation))).of_enc_eq fun _ ↦ by simp [Bool.beq_eq_decide_eq]
    have hstarts : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          (z.1.1.equations.filter fun eq ↦ eq.blocks.getD 0 0 == z.1.2).map
            fun eq ↦ eq.target.take z.2)
        encSBL (encList (encList encNat)) :=
      ComputableInPolyTime.mapWithInput hfiltS
        (ComputableInPolyTime.listTakeWithInput
          (computableInPolyTime_eq_target (.snd encSBL encStringEquation))
          (hℓ.comp (.fst encSBL encStringEquation)))
    have hfiltE : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          z.1.1.equations.filter fun eq ↦ eq.blocks.getD (eq.blocks.length - 1) 0 == z.1.2)
        encSBL (encList encStringEquation) := by
      refine ComputableInPolyTime.filterWithInput (computableInPolyTime_sys_equations hsys) ?_
      have hblks := computableInPolyTime_eq_blocks (.snd encSBL encStringEquation)
      have hlast := ComputableInPolyTime.listGetDWithInput (encA := encNat) hblks
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encNat).comp hblks) (ComputableInPolyTime.const 1)) 0
      exact (ComputableInPolyTime.decide_eq' hlast
        (hb.comp (.fst encSBL encStringEquation))).of_enc_eq fun _ ↦ by simp [Bool.beq_eq_decide_eq]
    have hends : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          (z.1.1.equations.filter fun eq ↦ eq.blocks.getD (eq.blocks.length - 1) 0 == z.1.2).map
            fun eq ↦ eq.target.drop (eq.target.length - z.2))
        encSBL (encList (encList encNat)) := by
      refine ComputableInPolyTime.mapWithInput hfiltE ?_
      have htgt := computableInPolyTime_eq_target (.snd encSBL encStringEquation)
      exact ComputableInPolyTime.listDropWithInput htgt
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encNat).comp htgt)
          (hℓ.comp (.fst encSBL encStringEquation)))
    exact ComputableInPolyTime.listAppend' hstarts hends
  have hvalid : ComputableInPolyTime
      (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ isValidLengthBool z.1.1 z.1.2 z.2)
      (encPair (encPair encStringEquations encNat) encUnary) encBool := by
    unfold isValidLengthBool
    let encSB := encPair encStringEquations encNat
    let encSBL := encPair encSB encUnary
    have hsys : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.1.1)
        encSBL encStringEquations :=
      (ComputableInPolyTime.fst encStringEquations encNat).comp (.fst encSB encUnary)
    have hb : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.1.2)
        encSBL encNat :=
      (ComputableInPolyTime.snd encStringEquations encNat).comp (.fst encSB encUnary)
    have hℓ : ComputableInPolyTime (fun z : (StringEquationsSystem × ℕ) × ℕ ↦ z.2)
        encSBL encUnary := .snd encSB encUnary
    have hfitS : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          z.1.1.equations.all fun eq ↦
            if eq.blocks.getD 0 0 == z.1.2 then decide (z.2 ≤ eq.target.length) else true)
        encSBL encBool := by
      refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hsys) ?_
      have hhd := ComputableInPolyTime.listGetDWithInput (encA := encNat)
        (computableInPolyTime_eq_blocks (.snd encSBL encStringEquation))
        (ComputableInPolyTime.const 0) 0
      have hcond : ComputableInPolyTime
          (fun w : ((StringEquationsSystem × ℕ) × ℕ) × StringEquation ↦
            w.2.blocks.getD 0 0 == w.1.1.2) (encPair encSBL encStringEquation) encBool :=
        (ComputableInPolyTime.decide_eq' hhd (hb.comp (.fst encSBL encStringEquation))).of_enc_eq
          fun _ ↦ by simp [Bool.beq_eq_decide_eq]
      have hle := ComputableInPolyTime.unary_le' (hℓ.comp (.fst encSBL encStringEquation))
        ((ComputableInPolyTime.length_list encNat).comp
          (computableInPolyTime_eq_target (.snd encSBL encStringEquation)))
      exact ComputableInPolyTime.ite' hcond hle (ComputableInPolyTime.const true)
    have hfitE : ComputableInPolyTime
        (fun z : (StringEquationsSystem × ℕ) × ℕ ↦
          z.1.1.equations.all fun eq ↦
            if eq.blocks.getD (eq.blocks.length - 1) 0 == z.1.2 then
              decide (z.2 ≤ eq.target.length)
            else true)
        encSBL encBool := by
      refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hsys) ?_
      have hblks := computableInPolyTime_eq_blocks (.snd encSBL encStringEquation)
      have hlast := ComputableInPolyTime.listGetDWithInput (encA := encNat) hblks
        (ComputableInPolyTime.unary_sub'
          ((ComputableInPolyTime.length_list encNat).comp hblks) (ComputableInPolyTime.const 1)) 0
      have hcond : ComputableInPolyTime
          (fun w : ((StringEquationsSystem × ℕ) × ℕ) × StringEquation ↦
            w.2.blocks.getD (w.2.blocks.length - 1) 0 == w.1.1.2)
          (encPair encSBL encStringEquation) encBool :=
        (ComputableInPolyTime.decide_eq' hlast (hb.comp (.fst encSBL encStringEquation))).of_enc_eq
          fun _ ↦ by simp [Bool.beq_eq_decide_eq]
      have hle := ComputableInPolyTime.unary_le' (hℓ.comp (.fst encSBL encStringEquation))
        ((ComputableInPolyTime.length_list encNat).comp
          (computableInPolyTime_eq_target (.snd encSBL encStringEquation)))
      exact ComputableInPolyTime.ite' hcond hle (ComputableInPolyTime.const true)
    have hallEq : ComputableInPolyTime
        (fun strs : List (List ℕ) ↦
          match strs with
          | [] => true
          | s :: rest => rest.all fun u ↦ decide (u = s))
        (encList (encList encNat)) encBool := by
      have hfn : ComputableInPolyTime
          (fun strs : List (List ℕ) ↦
            strs.all fun u ↦ decide (u = strs.getD 0 []))
          (encList (encList encNat)) encBool := by
        refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
        have hs0 := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
          (.fst (encList (encList encNat)) (encList encNat)) (ComputableInPolyTime.const 0) []
        exact ComputableInPolyTime.decide_eq'
          (.snd (encList (encList encNat)) (encList encNat)) hs0
      exact hfn.of_enc_eq fun strs ↦ by
        congr 1
        cases strs with
        | nil => rfl
        | cons s rest => simp
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hfitS hfitE) (hallEq.comp hborderStrs)
  have hidxOf : ComputableInPolyTime
      (fun z : List ℕ × ℕ ↦ idxOfNat z.1 z.2)
      (encPair (encList encNat) encNat) encUnary := by
    unfold idxOfNat
    let encLN := encPair (encList encNat) encNat
    have hfilt : ComputableInPolyTime
        (fun z : List ℕ × ℕ ↦ (List.range z.1.length).filter fun p ↦ z.1.getD p 0 == z.2)
        encLN (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp (.fst (encList encNat) encNat))) ?_
      have hget := ComputableInPolyTime.listGetDWithInput (encA := encNat)
        ((ComputableInPolyTime.fst (encList encNat) encNat).comp (.fst encLN encUnary))
        (.snd encLN encUnary) 0
      exact (ComputableInPolyTime.decide_eq' hget
        ((ComputableInPolyTime.snd (encList encNat) encNat).comp (.fst encLN encUnary))).of_enc_eq
        fun _ ↦ by simp [Bool.beq_eq_decide_eq]
    exact ComputableInPolyTime.listGetDWithInput (encA := encUnary) hfilt
      (ComputableInPolyTime.const 0) 0
  have hbs := computableInPolyTime_blockVars ComputableInPolyTime.id'
  have hk := (ComputableInPolyTime.length_list encNat).comp hbs
  have ht := computableInPolyTime_maxTargetLen ComputableInPolyTime.id'
  have hblkClauses : ComputableInPolyTime
      (fun sys : StringEquationsSystem ↦
        let bs := sys.blockVars
        let k := bs.length
        let t := sys.maxTargetLen
        (List.range k).flatMap fun p ↦
          let b := bs.getD p 0
          let cNotEmpty : Clause ℕ := [(borderVarId t p 0, false)]
          let cUpper : Clause ℕ := [(borderVarId t p t, true)]
          let cMono : CNF ℕ := (List.range t).map fun ℓ ↦
            [(borderVarId t p ℓ, false), (borderVarId t p (ℓ + 1), true)]
          let cValid : CNF ℕ := ((List.range t).filter fun ℓ ↦
              !(isValidLengthBool sys b (ℓ + 1))).map fun ℓ ↦
            [(borderVarId t p (ℓ + 1), false), (borderVarId t p ℓ, true)]
          [cNotEmpty, cUpper] ++ cMono ++ cValid)
      encStringEquations encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encSP := encPair encStringEquations encUnary
    have hsysP : ComputableInPolyTime (fun z : StringEquationsSystem × ℕ ↦ z.1)
        encSP encStringEquations := .fst encStringEquations encUnary
    have hpP : ComputableInPolyTime (fun z : StringEquationsSystem × ℕ ↦ z.2)
        encSP encUnary := .snd encStringEquations encUnary
    have htP := ht.comp hsysP
    have hbP := ComputableInPolyTime.listGetDWithInput (encA := encNat) (hbs.comp hsysP) hpP 0
    have hcNE : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦ ([(borderVarId z.1.maxTargetLen z.2 0,
          false)] : Clause ℕ))
        encSP (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.cons'
        ((hvar.comp ((htP.prod hpP).prod (ComputableInPolyTime.const 0))).prod
          (ComputableInPolyTime.const false))
        (ComputableInPolyTime.const [])
    have hcUp : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦
          ([(borderVarId z.1.maxTargetLen z.2 z.1.maxTargetLen, true)] : Clause ℕ))
        encSP (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.cons'
        ((hvar.comp ((htP.prod hpP).prod htP)).prod (ComputableInPolyTime.const true))
        (ComputableInPolyTime.const [])
    have hc2 : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦
          ([[(borderVarId z.1.maxTargetLen z.2 0, false)],
            [(borderVarId z.1.maxTargetLen z.2 z.1.maxTargetLen, true)]] : CNF ℕ))
        encSP encCNF :=
      ComputableInPolyTime.cons' hcNE
        (ComputableInPolyTime.cons' hcUp (ComputableInPolyTime.const []))
    have hcMono : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦
          (List.range z.1.maxTargetLen).map fun ℓ ↦
            [(borderVarId z.1.maxTargetLen z.2 ℓ, false),
              (borderVarId z.1.maxTargetLen z.2 (ℓ + 1), true)])
        encSP encCNF := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp htP) ?_
      let encSPL := encPair encSP encUnary
      have htL := htP.comp (.fst encSP encUnary)
      have hpL := hpP.comp (.fst encSP encUnary)
      have hℓL : ComputableInPolyTime (fun w : (StringEquationsSystem × ℕ) × ℕ ↦ w.2)
          encSPL encUnary := .snd encSP encUnary
      have hv1 := hvar.comp ((htL.prod hpL).prod hℓL)
      have hv2 := hvar.comp ((htL.prod hpL).prod
        (ComputableInPolyTime.unary_add' hℓL (ComputableInPolyTime.const 1)))
      exact ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const false))
        (ComputableInPolyTime.cons' (hv2.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.const []))
    have hfiltInv : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦
          (List.range z.1.maxTargetLen).filter fun ℓ ↦
            !(isValidLengthBool z.1 (z.1.blockVars.getD z.2 0) (ℓ + 1)))
        encSP (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp htP) ?_
      have hsysL := hsysP.comp (.fst encSP encUnary)
      have hbL := hbP.comp (.fst encSP encUnary)
      have hℓ1 := ComputableInPolyTime.unary_add' (.snd encSP encUnary)
        (ComputableInPolyTime.const 1)
      exact ComputableInPolyTime.bool_not.comp (hvalid.comp ((hsysL.prod hbL).prod hℓ1))
    have hcValid : ComputableInPolyTime
        (fun z : StringEquationsSystem × ℕ ↦
          ((List.range z.1.maxTargetLen).filter fun ℓ ↦
              !(isValidLengthBool z.1 (z.1.blockVars.getD z.2 0) (ℓ + 1))).map fun ℓ ↦
            [(borderVarId z.1.maxTargetLen z.2 (ℓ + 1), false),
              (borderVarId z.1.maxTargetLen z.2 ℓ, true)])
        encSP encCNF := by
      refine ComputableInPolyTime.mapWithInput hfiltInv ?_
      let encSPL := encPair encSP encUnary
      have htL := htP.comp (.fst encSP encUnary)
      have hpL := hpP.comp (.fst encSP encUnary)
      have hℓL : ComputableInPolyTime (fun w : (StringEquationsSystem × ℕ) × ℕ ↦ w.2)
          encSPL encUnary := .snd encSP encUnary
      have hv1 := hvar.comp ((htL.prod hpL).prod
        (ComputableInPolyTime.unary_add' hℓL (ComputableInPolyTime.const 1)))
      have hv2 := hvar.comp ((htL.prod hpL).prod hℓL)
      exact ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const false))
        (ComputableInPolyTime.cons' (hv2.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hc2 hcMono) hcValid
  have heqClauses : ComputableInPolyTime
      (fun sys : StringEquationsSystem ↦
        let bs := sys.blockVars
        let t := sys.maxTargetLen
        sys.equations.flatMap fun eq ↦
          let m := eq.blocks.length
          let L := eq.target.length
          let p := idxOfNat bs (eq.blocks.getD 0 0)
          let q := idxOfNat bs (eq.blocks.getD (m - 1) 0)
          if m == 1 then
            [[(borderVarId t p (L - 1), false)], [(borderVarId t p L, true)]]
          else
            let cTwo : CNF ℕ := if m == 2 then
              (List.range L).map fun ℓ ↦
                [(borderVarId t p ℓ, false), (borderVarId t q (L - 1 - ℓ), false)]
              else []
            let cSmall : CNF ℕ := (List.range (L + 1)).map fun ℓ ↦
              if ℓ + m ≤ L + 1 then
                [(borderVarId t p ℓ, true), (borderVarId t q (L + 1 - m - ℓ), true)]
              else
                [(borderVarId t p ℓ, true)]
            cTwo ++ cSmall)
      encStringEquations encCNF := by
    refine ComputableInPolyTime.flatMapWithInput heqs ?_
    let encSE := encPair encStringEquations encStringEquation
    have hsysE : ComputableInPolyTime (fun z : StringEquationsSystem × StringEquation ↦ z.1)
        encSE encStringEquations := .fst encStringEquations encStringEquation
    have heqE : ComputableInPolyTime (fun z : StringEquationsSystem × StringEquation ↦ z.2)
        encSE encStringEquation := .snd encStringEquations encStringEquation
    have hbsE := hbs.comp hsysE
    have htE := ht.comp hsysE
    have hblksE := computableInPolyTime_eq_blocks heqE
    have htgtE := computableInPolyTime_eq_target heqE
    have hmE := (ComputableInPolyTime.length_list encNat).comp hblksE
    have hLE := (ComputableInPolyTime.length_list encNat).comp htgtE
    have hpE := hidxOf.comp (hbsE.prod
      (ComputableInPolyTime.listGetDWithInput (encA := encNat) hblksE
        (ComputableInPolyTime.const 0) 0))
    have hqE := hidxOf.comp (hbsE.prod
      (ComputableInPolyTime.listGetDWithInput (encA := encNat) hblksE
        (ComputableInPolyTime.unary_sub' hmE (ComputableInPolyTime.const 1)) 0))
    have hm1 : ComputableInPolyTime
        (fun z : StringEquationsSystem × StringEquation ↦ z.2.blocks.length == 1) encSE encBool :=
      (ComputableInPolyTime.decide_eq' hmE (ComputableInPolyTime.const 1)).of_enc_eq
        fun _ ↦ by simp [Bool.beq_eq_decide_eq]
    have hm2 : ComputableInPolyTime
        (fun z : StringEquationsSystem × StringEquation ↦ z.2.blocks.length == 2) encSE encBool :=
      (ComputableInPolyTime.decide_eq' hmE (ComputableInPolyTime.const 2)).of_enc_eq
        fun _ ↦ by simp [Bool.beq_eq_decide_eq]
    have hc1 : ComputableInPolyTime
        (fun z : StringEquationsSystem × StringEquation ↦
          let t := z.1.maxTargetLen
          let L := z.2.target.length
          let p := idxOfNat z.1.blockVars (z.2.blocks.getD 0 0)
          [[(borderVarId t p (L - 1), false)], [(borderVarId t p L, true)]])
        encSE encCNF := by
      have hv1 := hvar.comp ((htE.prod hpE).prod
        (ComputableInPolyTime.unary_sub' hLE (ComputableInPolyTime.const 1)))
      have hv2 := hvar.comp ((htE.prod hpE).prod hLE)
      exact ComputableInPolyTime.cons'
        (ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const false))
          (ComputableInPolyTime.const []))
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (hv2.prod (ComputableInPolyTime.const true))
            (ComputableInPolyTime.const []))
          (ComputableInPolyTime.const []))
    have hcTwoMap : ComputableInPolyTime
        (fun z : StringEquationsSystem × StringEquation ↦
          let t := z.1.maxTargetLen
          let m := z.2.blocks.length
          let L := z.2.target.length
          let p := idxOfNat z.1.blockVars (z.2.blocks.getD 0 0)
          let q := idxOfNat z.1.blockVars (z.2.blocks.getD (m - 1) 0)
          (List.range L).map fun ℓ ↦
            [(borderVarId t p ℓ, false), (borderVarId t q (L - 1 - ℓ), false)])
        encSE encCNF := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hLE) ?_
      let encSEL := encPair encSE encUnary
      have htL := htE.comp (.fst encSE encUnary)
      have hpL := hpE.comp (.fst encSE encUnary)
      have hqL := hqE.comp (.fst encSE encUnary)
      have hLL := hLE.comp (.fst encSE encUnary)
      have hℓL : ComputableInPolyTime
          (fun w : (StringEquationsSystem × StringEquation) × ℕ ↦ w.2) encSEL encUnary :=
        .snd encSE encUnary
      have hv1 := hvar.comp ((htL.prod hpL).prod hℓL)
      have hv2 := hvar.comp ((htL.prod hqL).prod
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' hLL (ComputableInPolyTime.const 1)) hℓL))
      exact ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const false))
        (ComputableInPolyTime.cons' (hv2.prod (ComputableInPolyTime.const false))
          (ComputableInPolyTime.const []))
    have hcSmall : ComputableInPolyTime
        (fun z : StringEquationsSystem × StringEquation ↦
          let t := z.1.maxTargetLen
          let m := z.2.blocks.length
          let L := z.2.target.length
          let p := idxOfNat z.1.blockVars (z.2.blocks.getD 0 0)
          let q := idxOfNat z.1.blockVars (z.2.blocks.getD (m - 1) 0)
          (List.range (L + 1)).map fun ℓ ↦
            if ℓ + m ≤ L + 1 then
              [(borderVarId t p ℓ, true), (borderVarId t q (L + 1 - m - ℓ), true)]
            else
              [(borderVarId t p ℓ, true)])
        encSE encCNF := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_add' hLE (ComputableInPolyTime.const 1))) ?_
      let encSEL := encPair encSE encUnary
      have htL := htE.comp (.fst encSE encUnary)
      have hpL := hpE.comp (.fst encSE encUnary)
      have hqL := hqE.comp (.fst encSE encUnary)
      have hmL := hmE.comp (.fst encSE encUnary)
      have hLL := hLE.comp (.fst encSE encUnary)
      have hℓL : ComputableInPolyTime
          (fun w : (StringEquationsSystem × StringEquation) × ℕ ↦ w.2) encSEL encUnary :=
        .snd encSE encUnary
      have hcond := ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.unary_add' hℓL hmL)
        (ComputableInPolyTime.unary_add' hLL (ComputableInPolyTime.const 1))
      have hv1 := hvar.comp ((htL.prod hpL).prod hℓL)
      have hv2 := hvar.comp ((htL.prod hqL).prod
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_add' hLL (ComputableInPolyTime.const 1)) hmL) hℓL))
      have hpair : ComputableInPolyTime
          (fun w : (StringEquationsSystem × StringEquation) × ℕ ↦
            let t := w.1.1.maxTargetLen
            let m := w.1.2.blocks.length
            let L := w.1.2.target.length
            let p := idxOfNat w.1.1.blockVars (w.1.2.blocks.getD 0 0)
            let q := idxOfNat w.1.1.blockVars (w.1.2.blocks.getD (m - 1) 0)
            ([(borderVarId t p w.2, true), (borderVarId t q (L + 1 - m - w.2), true)] : Clause ℕ))
          encSEL (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.cons' (hv2.prod (ComputableInPolyTime.const true))
            (ComputableInPolyTime.const []))
      have hunit : ComputableInPolyTime
          (fun w : (StringEquationsSystem × StringEquation) × ℕ ↦
            let t := w.1.1.maxTargetLen
            let p := idxOfNat w.1.1.blockVars (w.1.2.blocks.getD 0 0)
            ([(borderVarId t p w.2, true)] : Clause ℕ))
          encSEL (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.cons' (hv1.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.const [])
      exact (ComputableInPolyTime.ite' hcond hpair hunit).of_enc_eq fun w ↦ by
        dsimp only; split_ifs <;> simp_all; omega
    exact ComputableInPolyTime.ite' hm1 hc1
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.ite' hm2 hcTwoMap (ComputableInPolyTime.const [])) hcSmall)
  unfold borderBlocksToTwoSAT
  exact ComputableInPolyTime.ite' hbad (ComputableInPolyTime.const [[]])
    (ComputableInPolyTime.listAppend' hblkClauses heqClauses)


end Papers.arxiv_2104_14171
