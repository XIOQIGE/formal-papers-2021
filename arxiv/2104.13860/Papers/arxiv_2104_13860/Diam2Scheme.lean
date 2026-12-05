module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2104_13860.Defs
public import Papers.arxiv_2104_13860.Diam2Branching
public import Papers.arxiv_2104_13860.Diam2Recurrence
public import Papers.arxiv_2104_13860.Diam2Rules
public import Papers.arxiv_2104_13860.Diam3Primitives
public import Papers.arxiv_2104_13860.Edwards
public import Papers.arxiv_2104_13860.PolyTimeSolvers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Explicit-stack recursion scheme for the Section 4 diameter-2 algorithm

This module defines `diam2Next` and `diam2Scheme` dispatching the five Section 4 branching rules
(B0–B4) and certifies polynomial-time computability of every transition (`diam2Scheme_polyTime`).
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Algorithms.StackRecursion Cslib.Complexity Turing.MultiTapeTM FinListGraph

section Diam2Scheme

/-! ### Part 1: Stack recursion scheme and polynomial-time transition certificates -/

private theorem computableInPolyTime_childFixOne {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => childFixOne H p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encRaw := by
  simp_rw [childFixOne_eq]
  let e3 := encPair (encPair encRaw encUnary) encUnary
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hv := (ComputableInPolyTime.snd encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hidx := ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary
  exact ComputableInPolyTime.ite' (computableInPolyTime_rawHasColor' q hr hv hidx)
    ((computableInPolyTime_rawReduceR1 H).comp
      ((computableInPolyTime_rawFixColor q).comp ((hr.prod hv).prod hidx)))
    (ComputableInPolyTime.const (rawFailInst q))

private theorem computableInPolyTime_childB3 {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime
      (fun p : ((RawInstance × ℕ) × ℕ) × ℕ => childB3 H p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRaw encUnary) encUnary) encUnary) encRaw := by
  simp_rw [childB3_eq]
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hp3 := ComputableInPolyTime.fst e3 encUnary
  have hr := ((ComputableInPolyTime.fst encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp hp3
  have hu := ((ComputableInPolyTime.snd encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp hp3
  have hv := (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp hp3
  have hidx := ComputableInPolyTime.snd e3 encUnary
  have ha : ComputableInPolyTime
      (fun p : ((RawInstance × ℕ) × ℕ) × ℕ => p.2 / q) e4 encUnary := by
    convert ComputableInPolyTime.binary_min_unary' hidx
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.unary_to_binary.comp hidx)
        (ComputableInPolyTime.const q)) using 1
    funext p; exact (Nat.min_eq_right (Nat.div_le_self p.2 q)).symm
  have hb : ComputableInPolyTime
      (fun p : ((RawInstance × ℕ) × ℕ) × ℕ => p.2 % q) e4 encUnary := by
    convert ComputableInPolyTime.binary_min_unary' hidx
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.unary_to_binary.comp hidx)
        (ComputableInPolyTime.const q)) using 1
    funext p; exact (Nat.min_eq_right (Nat.mod_le p.2 q)).symm
  have hlt := ComputableInPolyTime.unary_lt' hidx (ComputableInPolyTime.const (q * q))
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq ha hb)).prod
        (computableInPolyTime_rawHasColor' q hr hu ha))).prod
      (computableInPolyTime_rawHasColor' q hr hv hb))
  have hfix := (computableInPolyTime_rawReduceR1 H).comp
    ((computableInPolyTime_rawFixColor q).comp
      ((((computableInPolyTime_rawFixColor q).comp ((hr.prod hu).prod ha)).prod hv).prod hb))
  have hcon := (computableInPolyTime_rawReduceR1 H).comp
    ((computableInPolyTime_rawContractPair q).comp ((hr.prod hu).prod hv))
  exact ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.ite' hcond hfix (ComputableInPolyTime.const (rawFailInst q)))
    (ComputableInPolyTime.ite' (computableInPolyTime_rawAdj' hr hu hv)
      (ComputableInPolyTime.const (rawFailInst q)) hcon)

private theorem computableInPolyTime_childB4 {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => childB4 H p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encNat) encRaw := by
  simp_rw [childB4_eq]
  let e3 := encPair (encPair encRaw encUnary) encNat
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encNat)
  have hmu := (ComputableInPolyTime.snd encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encNat)
  have hidx := ComputableInPolyTime.snd (encPair encRaw encUnary) encNat
  have hB : ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => q * p.1.2 + 2) e3 encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q)
        (ComputableInPolyTime.unary_to_binary.comp hmu))
      (ComputableInPolyTime.const 2)
  have hk := (computableInPolyTime_b4Cap q).comp hmu
  have hvge3 := (computableInPolyTime_rawVge3List q).comp hr
  have ha := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const q)
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mod' hidx hB)
      (ComputableInPolyTime.const q))
  have hsL := (computableInPolyTime_rawB4DecodeS q).comp ((hmu.prod hk).prod hidx)
  have hstL := (computableInPolyTime_rawB4DecodeStilde q).comp ((hmu.prod hk).prod hidx)
  have hrc := (computableInPolyTime_rawReduceR1 H).comp
    ((computableInPolyTime_rawFixB4Lists q).comp ((((ha.prod hr).prod hvge3).prod hsL).prod hstL))
  have hcond := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * q))
      ((computableInPolyTime_rawVge3Count q).comp hrc))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * q - 1)) hmu)
  exact ComputableInPolyTime.ite' hcond hrc (ComputableInPolyTime.const (rawFailInst q))

/-- Next-child transition for Section 4 (`B0 → B1 → B2 → B3 → B4`). -/
@[expose] def diam2Next {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (a : Bool × ℕ) : Option RawInstance :=
  let mu := rawVge3Count q r
  if mu == 1 then
    let v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
    if decide (a.2 < q) then some (childFixOne H r v0 (min q a.2)) else none
  else
    (rawB1Vertex q r mu).elim
      ((rawB2Vertex q r mu).elim
        ((rawB3First q r mu).elim
          (let B := q * mu + 2
           let k := b4Cap q mu
           if decide (a.2 < B ^ (2 * k + 1)) then some (childB4 H r mu a.2) else none)
          (fun u =>
            (rawB3Second q r mu u).elim none
              (fun v =>
                if decide (a.2 < q * q + 1) then
                  some (childB3 H r u v (min (q * q + 1) a.2))
                else none)))
        (fun v => if decide (a.2 < q) then some (childFixOne H r v (min q a.2)) else none))
      (fun v => if decide (a.2 < q) then some (childFixOne H r v (min q a.2)) else none)

/-- Explicit-stack recursion scheme for the Section 4 diameter-2 algorithm. -/
@[expose] def diam2Scheme {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] :
    Scheme RawInstance (Bool × ℕ) Bool where
  isLeaf r := rawHasEmptyList q r || !(rawHasVge3 q r)
  leaf r := !(rawHasEmptyList q r) && rawEdwardsSolveH H r
  start _ := (false, 0)
  next := diam2Next H
  absorb _ a y := (a.1 || y, a.2 + 1)
  finish _ a := a.1

/-- `isLeaf` field projection of `diam2Scheme`. -/
theorem diam2Scheme_isLeaf {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) :
    (diam2Scheme H).isLeaf r = (rawHasEmptyList q r || !(rawHasVge3 q r)) := rfl

/-- `leaf` field projection of `diam2Scheme`. -/
theorem diam2Scheme_leaf {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) :
    (diam2Scheme H).leaf r = (!(rawHasEmptyList q r) && rawEdwardsSolveH H r) := rfl

/-- `start` field projection of `diam2Scheme`. -/
theorem diam2Scheme_start {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) :
    (diam2Scheme H).start r = (false, 0) := rfl

/-- `next` field projection of `diam2Scheme`. -/
theorem diam2Scheme_next {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (a : Bool × ℕ) :
    (diam2Scheme H).next r a = diam2Next H r a := rfl

/-- `absorb` field projection of `diam2Scheme`. -/
theorem diam2Scheme_absorb {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (a : Bool × ℕ) (y : Bool) :
    (diam2Scheme H).absorb r a y = (a.1 || y, a.2 + 1) := rfl

/-- `finish` field projection of `diam2Scheme`. -/
theorem diam2Scheme_finish {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (a : Bool × ℕ) :
    (diam2Scheme H).finish r a = a.1 := rfl

/-- Polynomial-time computability of the leaf evaluator `(diam2Scheme H).leaf`. -/
theorem diam2Scheme_leaf_polyTime {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] :
    ComputableInPolyTime (diam2Scheme H).leaf encRaw encBool := by
  unfold diam2Scheme
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp (computableInPolyTime_rawHasEmptyList q)).prod
      (computableInPolyTime_rawEdwardsSolveH H))

/-- Transition formula for `diam2Next` in Case B0 (`|V_{≥3}| = 1`). -/
theorem diam2Next_B0 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    {r : RawInstance} (hmu1 : rawVge3Count q r = 1) (a : Bool × ℕ) :
    diam2Next H r a =
      let v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
      if decide (a.2 < q) then some (childFixOne H r v0 (min q a.2)) else none := by
  simp [diam2Next, hmu1]

/-- Transition formula for `diam2Next` in Case B1. -/
theorem diam2Next_B1 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    {r : RawInstance} (hmu_ne1 : (rawVge3Count q r == 1) = false)
    {v : ℕ} (hB1 : rawB1Vertex q r (rawVge3Count q r) = some v) (a : Bool × ℕ) :
    diam2Next H r a =
      if decide (a.2 < q) then some (childFixOne H r v (min q a.2)) else none := by
  simp [diam2Next, hmu_ne1, hB1]

/-- Transition formula for `diam2Next` in Case B2. -/
theorem diam2Next_B2 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    {r : RawInstance} (hmu_ne1 : (rawVge3Count q r == 1) = false)
    (hB1 : rawB1Vertex q r (rawVge3Count q r) = none)
    {v : ℕ} (hB2 : rawB2Vertex q r (rawVge3Count q r) = some v) (a : Bool × ℕ) :
    diam2Next H r a =
      if decide (a.2 < q) then some (childFixOne H r v (min q a.2)) else none := by
  simp [diam2Next, hmu_ne1, hB1, hB2]

/-- Transition formula for `diam2Next` in Case B3. -/
theorem diam2Next_B3 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    {r : RawInstance} (hmu_ne1 : (rawVge3Count q r == 1) = false)
    (hB1 : rawB1Vertex q r (rawVge3Count q r) = none)
    (hB2 : rawB2Vertex q r (rawVge3Count q r) = none)
    {u v : ℕ} (hB3 : rawB3First q r (rawVge3Count q r) = some u)
    (hv : rawB3Second q r (rawVge3Count q r) u = some v) (a : Bool × ℕ) :
    diam2Next H r a =
      if decide (a.2 < q * q + 1) then some (childB3 H r u v (min (q * q + 1) a.2)) else none := by
  simp [diam2Next, hmu_ne1, hB1, hB2, hB3, hv]

/-- Transition formula for `diam2Next` in Case B4. -/
theorem diam2Next_B4 {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    {r : RawInstance} (hmu_ne1 : (rawVge3Count q r == 1) = false)
    (hB1 : rawB1Vertex q r (rawVge3Count q r) = none)
    (hB2 : rawB2Vertex q r (rawVge3Count q r) = none)
    (hB3 : rawB3First q r (rawVge3Count q r) = none) (a : Bool × ℕ) :
    diam2Next H r a =
      if decide (a.2 < (q * rawVge3Count q r + 2) ^ (2 * b4Cap q (rawVge3Count q r) + 1)) then
        some (childB4 H r (rawVge3Count q r) a.2)
      else none := by
  simp [diam2Next, hmu_ne1, hB1, hB2, hB3]

private def diam2B0Fn {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (p : RawInstance × (Bool × ℕ)) : Option RawInstance :=
  let v0 := ((List.range p.1.1).find? fun u => decide (3 ≤ rawListSize q p.1 u)).getD 0
  if decide (p.2.2 < q) then some (childFixOne H p.1 v0 (min q p.2.2)) else none

private def diam2FixFn {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (p : RawInstance × (Bool × ℕ)) (v : ℕ) : Option RawInstance :=
  if decide (p.2.2 < q) then some (childFixOne H p.1 v (min q p.2.2)) else none

private def diam2B4Fn {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (p : RawInstance × (Bool × ℕ)) : Option RawInstance :=
  let B := q * rawVge3Count q p.1 + 2
  let k := b4Cap q (rawVge3Count q p.1)
  if decide (p.2.2 < B ^ (2 * k + 1)) then
    some (childB4 H p.1 (rawVge3Count q p.1) p.2.2)
  else none

private def diam2B3BodyFn {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (p : RawInstance × (Bool × ℕ)) (u : ℕ) : Option RawInstance :=
  (rawB3Second q p.1 (rawVge3Count q p.1) u).elim none
    (fun v =>
      if decide (p.2.2 < q * q + 1) then
        some (childB3 H p.1 u v (min (q * q + 1) p.2.2))
      else none)

private theorem computableInPolyTime_diam2B0 {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (diam2B0Fn H)
      (encPair encRaw (encPair encBool encNat)) (encOption encRaw) := by
  unfold diam2B0Fn
  let encA := encPair encBool encNat
  let eXA := encPair encRaw encA
  have hr : ComputableInPolyTime (fun p : RawInstance × (Bool × ℕ) => p.1) eXA encRaw :=
    ComputableInPolyTime.fst encRaw encA
  have hidx : ComputableInPolyTime (fun p : RawInstance × (Bool × ℕ) => p.2.2) eXA encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp (ComputableInPolyTime.snd encRaw encA)
  have hv0_r : ComputableInPolyTime
      (fun r : RawInstance =>
        ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0)
      encRaw encUnary := by
    refine ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.fst encUnary (encPair encBits encBits))) ?_)
      (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
      (computableInPolyTime_rawListSize' q (ComputableInPolyTime.fst encRaw encUnary)
        (ComputableInPolyTime.snd encRaw encUnary))
  have hv0 := hv0_r.comp hr
  have hidxU := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const q) hidx
  have hcond := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.const q)
  have hchild := (ComputableInPolyTime.optionSome encRaw).comp
    ((computableInPolyTime_childFixOne H).comp ((hr.prod hv0).prod hidxU))
  convert ComputableInPolyTime.ite' hcond hchild (ComputableInPolyTime.const none) using 1
  funext p; rfl

private theorem computableInPolyTime_diam2FixBranch {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (RawInstance × (Bool × ℕ)) × ℕ => diam2FixFn H p.1 p.2)
      (encPair (encPair encRaw (encPair encBool encNat)) encUnary) (encOption encRaw) := by
  unfold diam2FixFn
  let encA := encPair encBool encNat
  let eXA := encPair encRaw encA
  have hp1 := ComputableInPolyTime.fst eXA encUnary
  have hr' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => p.1.1) (encPair eXA encUnary) encRaw :=
    (ComputableInPolyTime.fst encRaw encA).comp hp1
  have hidx' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => p.1.2.2) (encPair eXA encUnary) encNat :=
    ((ComputableInPolyTime.snd encBool encNat).comp (ComputableInPolyTime.snd encRaw encA)).comp hp1
  have hv' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => p.2) (encPair eXA encUnary) encUnary :=
    ComputableInPolyTime.snd eXA encUnary
  have hidxU := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const q) hidx'
  have hcond := ComputableInPolyTime.binary_lt' hidx' (ComputableInPolyTime.const q)
  have hchild := (ComputableInPolyTime.optionSome encRaw).comp
    ((computableInPolyTime_childFixOne H).comp ((hr'.prod hv').prod hidxU))
  convert ComputableInPolyTime.ite' hcond hchild (ComputableInPolyTime.const none) using 1
  funext p; rfl

private theorem computableInPolyTime_diam2B4 {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (diam2B4Fn H)
      (encPair encRaw (encPair encBool encNat)) (encOption encRaw) := by
  unfold diam2B4Fn
  let encA := encPair encBool encNat
  let eXA := encPair encRaw encA
  have hr : ComputableInPolyTime (fun p : RawInstance × (Bool × ℕ) => p.1) eXA encRaw :=
    ComputableInPolyTime.fst encRaw encA
  have hidx : ComputableInPolyTime (fun p : RawInstance × (Bool × ℕ) => p.2.2) eXA encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp (ComputableInPolyTime.snd encRaw encA)
  have hmu : ComputableInPolyTime
      (fun p : RawInstance × (Bool × ℕ) => rawVge3Count q p.1) eXA encUnary :=
    (computableInPolyTime_rawVge3Count q).comp hr
  have hB : ComputableInPolyTime
      (fun p : RawInstance × (Bool × ℕ) => q * rawVge3Count q p.1 + 2) eXA encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q)
        (ComputableInPolyTime.unary_to_binary.comp hmu))
      (ComputableInPolyTime.const 2)
  have hk : ComputableInPolyTime
      (fun p : RawInstance × (Bool × ℕ) => b4Cap q (rawVge3Count q p.1)) eXA encUnary :=
    (computableInPolyTime_b4Cap q).comp hmu
  have hexp : ComputableInPolyTime
      (fun p : RawInstance × (Bool × ℕ) => 2 * b4Cap q (rawVge3Count q p.1) + 1)
      eXA encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
      (ComputableInPolyTime.const 1)
  have hcond := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.binary_pow' hB hexp)
  have hchild := (ComputableInPolyTime.optionSome encRaw).comp
    ((computableInPolyTime_childB4 H).comp ((hr.prod hmu).prod hidx))
  convert ComputableInPolyTime.ite' hcond hchild (ComputableInPolyTime.const none) using 1
  funext p; rfl

private theorem computableInPolyTime_diam2B3Body {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (RawInstance × (Bool × ℕ)) × ℕ => diam2B3BodyFn H p.1 p.2)
      (encPair (encPair encRaw (encPair encBool encNat)) encUnary) (encOption encRaw) := by
  unfold diam2B3BodyFn
  let encA := encPair encBool encNat
  let eXA := encPair encRaw encA
  let eXAU := encPair eXA encUnary
  have hp1 := ComputableInPolyTime.fst eXA encUnary
  have hr' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => p.1.1) eXAU encRaw :=
    (ComputableInPolyTime.fst encRaw encA).comp hp1
  have hmu' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => rawVge3Count q p.1.1) eXAU encUnary :=
    (computableInPolyTime_rawVge3Count q).comp hr'
  have hu' : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ => p.2) eXAU encUnary :=
    ComputableInPolyTime.snd eXA encUnary
  have hsec : ComputableInPolyTime
      (fun p : (RawInstance × (Bool × ℕ)) × ℕ =>
        rawB3Second q p.1.1 (rawVge3Count q p.1.1) p.2) eXAU (encOption encUnary) :=
    (computableInPolyTime_rawB3Second q).comp ((hr'.prod hmu').prod hu')
  have hinner : ComputableInPolyTime
      (fun p : ((RawInstance × (Bool × ℕ)) × ℕ) × ℕ =>
        if decide (p.1.1.2.2 < q * q + 1) then
          some (childB3 H p.1.1.1 p.1.2 p.2 (min (q * q + 1) p.1.1.2.2))
        else none) (encPair eXAU encUnary) (encOption encRaw) := by
    have hq1 := ComputableInPolyTime.fst eXAU encUnary
    have hr'' : ComputableInPolyTime
        (fun p : ((RawInstance × (Bool × ℕ)) × ℕ) × ℕ => p.1.1.1)
        (encPair eXAU encUnary) encRaw := hr'.comp hq1
    have hidx'' : ComputableInPolyTime
        (fun p : ((RawInstance × (Bool × ℕ)) × ℕ) × ℕ => p.1.1.2.2)
        (encPair eXAU encUnary) encNat :=
      (((ComputableInPolyTime.snd encBool encNat).comp
        (ComputableInPolyTime.snd encRaw encA)).comp hp1).comp hq1
    have hu'' : ComputableInPolyTime
        (fun p : ((RawInstance × (Bool × ℕ)) × ℕ) × ℕ => p.1.2)
        (encPair eXAU encUnary) encUnary := hu'.comp hq1
    have hv'' : ComputableInPolyTime
        (fun p : ((RawInstance × (Bool × ℕ)) × ℕ) × ℕ => p.2)
        (encPair eXAU encUnary) encUnary := ComputableInPolyTime.snd eXAU encUnary
    have hidxU := ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.const (q * q + 1)) hidx''
    have hcond := ComputableInPolyTime.binary_lt' hidx''
      (ComputableInPolyTime.const (q * q + 1))
    have hchild := (ComputableInPolyTime.optionSome encRaw).comp
      ((computableInPolyTime_childB3 H).comp (((hr''.prod hu'').prod hv'').prod hidxU))
    convert ComputableInPolyTime.ite' hcond hchild (ComputableInPolyTime.const none) using 1
    funext p; rfl
  exact ComputableInPolyTime.optionElimWithInput hsec (ComputableInPolyTime.const none) hinner

theorem diam2Scheme_polyTime {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] :
    (diam2Scheme H).PolyTime encRaw (encPair encBool encNat) encBool := by
  let encA := encPair encBool encNat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- isLeaf
    exact ComputableInPolyTime.bool_or.comp
      ((computableInPolyTime_rawHasEmptyList q).prod
        (ComputableInPolyTime.bool_not.comp (computableInPolyTime_rawHasVge3 q)))
  · -- start
    exact ComputableInPolyTime.const (false, 0)
  · -- next
    let eXA := encPair encRaw encA
    have hr : ComputableInPolyTime (fun p : RawInstance × (Bool × ℕ) => p.1) eXA encRaw :=
      ComputableInPolyTime.fst encRaw encA
    have hmu : ComputableInPolyTime
        (fun p : RawInstance × (Bool × ℕ) => rawVge3Count q p.1) eXA encUnary :=
      (computableInPolyTime_rawVge3Count q).comp hr
    have hB3 := ComputableInPolyTime.optionElimWithInput (body := diam2B3BodyFn H)
      ((computableInPolyTime_rawB3First q).comp (hr.prod hmu))
      (computableInPolyTime_diam2B4 H) (computableInPolyTime_diam2B3Body H)
    have hB2 := ComputableInPolyTime.optionElimWithInput (body := diam2FixFn H)
      ((computableInPolyTime_rawB2Vertex q).comp (hr.prod hmu))
      hB3 (computableInPolyTime_diam2FixBranch H)
    have hB1 := ComputableInPolyTime.optionElimWithInput (body := diam2FixFn H)
      ((computableInPolyTime_rawB1Vertex q).comp (hr.prod hmu))
      hB2 (computableInPolyTime_diam2FixBranch H)
    have hnext := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hmu (ComputableInPolyTime.const 1))
      (computableInPolyTime_diam2B0 H) hB1
    convert hnext using 1
    funext p
    dsimp only [diam2Scheme, diam2Next, diam2B0Fn, diam2FixFn, diam2B4Fn, diam2B3BodyFn]
    rfl
  · -- absorb
    have ha := (ComputableInPolyTime.snd encRaw encA).comp
      (ComputableInPolyTime.fst (encPair encRaw encA) encBool)
    have hacc := (ComputableInPolyTime.fst encBool encNat).comp ha
    have hidx := (ComputableInPolyTime.snd encBool encNat).comp ha
    have hy := ComputableInPolyTime.snd (encPair encRaw encA) encBool
    exact (ComputableInPolyTime.bool_or.comp (hacc.prod hy)).prod
      (ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 1))
  · -- finish
    exact (ComputableInPolyTime.fst encBool encNat).comp (ComputableInPolyTime.snd encRaw encA)

end Diam2Scheme

end Papers.arxiv_2104_13860
