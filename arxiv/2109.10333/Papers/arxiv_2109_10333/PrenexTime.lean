module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Prenex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Turing Machine Runtime Bound for Brute-Force Prenex FO/MSO Model Checking

This module proves that `PrenexMSO.evalPrenex` runs in time
`O((N ^ foCount * 2 ^ (N * msoCount) + 1) * (|(G, φ)| + 1) ^ D)` on multi-tape Turing machines,
providing the shared brute-force engine for Theorems `thmFOalg` and `thmMSOalg` of Lampis and
Mitsou (`arXiv:2109.10333`, LMCS 2024).

## Main results

* `PrenexMSO.computableInPolyTime_evalTokens`: RPN quantifier-free matrix evaluation runs in
  polynomial time.
* `PrenexMSO.computableInO_evalPrenex`: `evalPrenex` runs in time
  `O((totalRounds N qs + 1) * ((encPair encGraph encPrenexMSO (G, φ)).length + 1) ^ D)` for a
  universal constant `D`.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace PrenexMSO

/-! ### Polynomial-Time Primitives for `PrenexQuant`, `QFreeToken`, and `PrenexMSO` -/

private theorem computableInPolyTime_prenexQuant_unpack :
    ComputableInPolyTime (fun q : PrenexQuant => ((q.isSet, q.isUniversal), q.idx))
      encPrenexQuant (encPair (encPair encBool encBool) encNat) :=
  (ComputableInPolyTime.id' (encIn := encPrenexQuant)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_qfreeToken_unpack :
    ComputableInPolyTime (fun t : QFreeToken => (t.tag, (t.arg1, t.arg2)))
      encQFreeToken (encPair encNat (encPair encNat encNat)) :=
  (ComputableInPolyTime.id' (encIn := encQFreeToken)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_prenexMSO_unpack :
    ComputableInPolyTime (fun φ : PrenexMSO => (φ.quantifiers, φ.matrix))
      encPrenexMSO (encPair (encList encPrenexQuant) (encList encQFreeToken)) :=
  (ComputableInPolyTime.id' (encIn := encPrenexMSO)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_prenexQuant_isSet :
    ComputableInPolyTime PrenexQuant.isSet encPrenexQuant encBool :=
  ((fst encBool encBool).comp (fst (encPair encBool encBool) encNat)).comp
    computableInPolyTime_prenexQuant_unpack

@[fun_prop]
theorem computableInPolyTime_prenexQuant_isUniversal :
    ComputableInPolyTime PrenexQuant.isUniversal encPrenexQuant encBool :=
  ((snd encBool encBool).comp (fst (encPair encBool encBool) encNat)).comp
    computableInPolyTime_prenexQuant_unpack

@[fun_prop]
theorem computableInPolyTime_prenexQuant_idx :
    ComputableInPolyTime PrenexQuant.idx encPrenexQuant encNat :=
  (snd (encPair encBool encBool) encNat).comp computableInPolyTime_prenexQuant_unpack

@[fun_prop]
theorem computableInPolyTime_qfreeToken_tag :
    ComputableInPolyTime QFreeToken.tag encQFreeToken encNat :=
  (fst encNat (encPair encNat encNat)).comp computableInPolyTime_qfreeToken_unpack

@[fun_prop]
theorem computableInPolyTime_qfreeToken_arg1 :
    ComputableInPolyTime QFreeToken.arg1 encQFreeToken encNat :=
  ((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).comp
    computableInPolyTime_qfreeToken_unpack

@[fun_prop]
theorem computableInPolyTime_qfreeToken_arg2 :
    ComputableInPolyTime QFreeToken.arg2 encQFreeToken encNat :=
  ((snd encNat encNat).comp (snd encNat (encPair encNat encNat))).comp
    computableInPolyTime_qfreeToken_unpack

@[fun_prop]
theorem computableInPolyTime_prenexMSO_quantifiers :
    ComputableInPolyTime PrenexMSO.quantifiers encPrenexMSO (encList encPrenexQuant) :=
  (fst (encList encPrenexQuant) (encList encQFreeToken)).comp computableInPolyTime_prenexMSO_unpack

@[fun_prop]
theorem computableInPolyTime_prenexMSO_matrix :
    ComputableInPolyTime PrenexMSO.matrix encPrenexMSO (encList encQFreeToken) :=
  (snd (encList encPrenexQuant) (encList encQFreeToken)).comp computableInPolyTime_prenexMSO_unpack

@[fun_prop]
theorem computableInPolyTime_prenexMSO_mk :
    ComputableInPolyTime (fun p : List PrenexQuant × List QFreeToken => PrenexMSO.mk p.1 p.2)
      (encPair (encList encPrenexQuant) (encList encQFreeToken)) encPrenexMSO :=
  (ComputableInPolyTime.id'
    (encIn := encPair (encList encPrenexQuant) (encList encQFreeToken))).of_enc_eq fun _ => rfl

/-- `foCount` is computable in polynomial time into `encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_foCount :
    ComputableInPolyTime foCount encPrenexMSO encUnary := by
  rw [show foCount = fun φ => φ.quantifiers.countP fun q => !q.isSet from funext foCount_eq_countP]
  have h := countPWith (encP := encPrenexQuant) (encA := encPrenexQuant)
    (test := fun p : PrenexQuant × PrenexQuant => !p.2.isSet)
    (par := fun _ : PrenexMSO => (default : PrenexQuant))
    (list := PrenexMSO.quantifiers)
    (by fun_prop) (const default) computableInPolyTime_prenexMSO_quantifiers
  simpa using h

/-- `msoCount` is computable in polynomial time into `encUnary`. -/
@[fun_prop]
theorem computableInPolyTime_msoCount :
    ComputableInPolyTime msoCount encPrenexMSO encUnary := by
  rw [show msoCount = fun φ => φ.quantifiers.countP fun q => q.isSet from funext msoCount_eq_countP]
  have h := countPWith (encP := encPrenexQuant) (encA := encPrenexQuant)
    (test := fun p : PrenexQuant × PrenexQuant => p.2.isSet)
    (par := fun _ : PrenexMSO => (default : PrenexQuant))
    (list := PrenexMSO.quantifiers)
    (by fun_prop) (const default) computableInPolyTime_prenexMSO_quantifiers
  simpa using h

/-- `totalRounds` is computable in polynomial time into `encNat` (binary). -/
theorem computableInPolyTime_totalRounds :
    ComputableInPolyTime
      (fun p : Graph × PrenexMSO =>
        totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse)
      (encPair encGraph encPrenexMSO) encNat := by
  have heq : (fun p : Graph × PrenexMSO =>
      totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse) =
      fun p => p.1.distinctVertices.length ^ p.2.foCount *
        2 ^ (p.1.distinctVertices.length * p.2.msoCount) := by
    funext p
    rw [totalRounds_eq]
    simp [foCount_eq_countP, msoCount_eq_countP]
  rw [heq]
  have hN_u : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.1.distinctVertices.length)
      (encPair encGraph encPrenexMSO) encUnary := by
    have hdv : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.1.distinctVertices)
        (encPair encGraph encPrenexMSO) (encList encNat) :=
      Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encPrenexMSO)
    exact (length_list encNat).comp hdv
  have hN_b : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.1.distinctVertices.length)
      (encPair encGraph encPrenexMSO) encNat :=
    unary_to_binary.comp hN_u
  have hfo : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.2.foCount)
      (encPair encGraph encPrenexMSO) encUnary :=
    computableInPolyTime_foCount.comp (snd encGraph encPrenexMSO)
  have hmso : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.2.msoCount)
      (encPair encGraph encPrenexMSO) encUnary :=
    computableInPolyTime_msoCount.comp (snd encGraph encPrenexMSO)
  have hpow1 : ComputableInPolyTime
      (fun p : Graph × PrenexMSO => p.1.distinctVertices.length ^ p.2.foCount)
      (encPair encGraph encPrenexMSO) encNat :=
    binary_pow.comp (hN_b.prod hfo)
  have hpow2 : ComputableInPolyTime
      (fun p : Graph × PrenexMSO => 2 ^ (p.1.distinctVertices.length * p.2.msoCount))
      (encPair encGraph encPrenexMSO) encNat :=
    binary_two_pow.comp (unary_mul.comp (hN_u.prod hmso))
  exact binary_mul.comp (hpow1.prod hpow2)

/-! ### Polynomial-Time Matrix Evaluation and Carry-Fold Implementation -/

/-- `assocLookup` is polynomial-time. -/
theorem computableInPolyTime_assocLookup :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => assocLookup p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) (encOption encNat) := by
  simp only [assocLookup_eq]
  have hfind := findWith (encP := encNat) (encA := encPair encNat encNat)
    (test := fun q : ℕ × (ℕ × ℕ) => q.2.1 == q.1)
    (par := Prod.snd) (list := Prod.fst)
    (by fun_prop) (snd _ _) (fst _ _)
  exact optionMapWithInput hfind ((snd encNat encNat).comp (snd _ _))

/-- Non-recursive `List.foldl` implementation of `carryStep`, used for the polynomial-time
certificate of `flatEvalStep`. -/
@[expose] def carryFold (N : ℕ) (qs : List PrenexQuant) (val : Bool) (ds : List ℕ)
    (accs : List Bool) : List ℕ × List Bool × Bool :=
  let init : Bool × Bool × List ℕ × List Bool := (true, val, [], [])
  let res := (qs.zip (ds.zip accs)).foldl
    (fun st item =>
      let carrying := st.1
      let carryVal := st.2.1
      let revDs := st.2.2.1
      let revAccs := st.2.2.2
      let q := item.1
      let d := item.2.1
      let a := item.2.2
      if carrying then
        let newAcc :=
          if d == 0 then carryVal
          else if q.isUniversal then a && carryVal else a || carryVal
        if d + 1 < domSize N q then
          (false, false, (d + 1) :: revDs, newAcc :: revAccs)
        else
          (true, newAcc, 0 :: revDs, false :: revAccs)
      else
        (false, false, d :: revDs, a :: revAccs))
    init
  (res.2.2.1.reverse, res.2.2.2.reverse, res.2.1)

/-- `carryFold` computes the exact same result as `carryStep` whenever `ds.length = qs.length`
and `accs.length = qs.length`. -/
theorem carryFold_eq_carryStep (N : ℕ) (qs : List PrenexQuant) (val : Bool)
    (ds : List ℕ) (accs : List Bool) (hd : ds.length = qs.length) (ha : accs.length = qs.length) :
    carryFold N qs val ds accs = carryStep N qs val ds accs := by
  unfold carryFold
  -- Generalize the prefix accumulators `(revDs, revAccs)` and carrying flag.
  suffices ∀ (qs : List PrenexQuant) (ds : List ℕ) (accs : List Bool),
      ds.length = qs.length → accs.length = qs.length →
      ∀ (carrying carryVal : Bool) (_hcv : carrying = false → carryVal = false)
          (revDs : List ℕ) (revAccs : List Bool),
        let step := fun (st : Bool × Bool × List ℕ × List Bool)
            (item : PrenexQuant × ℕ × Bool) =>
          if st.1 then
            let newAcc := if item.2.1 == 0 then st.2.1
              else if item.1.isUniversal then item.2.2 && st.2.1 else item.2.2 || st.2.1
            if item.2.1 + 1 < domSize N item.1 then
              (false, false, (item.2.1 + 1) :: st.2.2.1, newAcc :: st.2.2.2)
            else
              (true, newAcc, 0 :: st.2.2.1, false :: st.2.2.2)
          else
            (false, false, item.2.1 :: st.2.2.1, item.2.2 :: st.2.2.2)
        let res := (qs.zip (ds.zip accs)).foldl step (carrying, carryVal, revDs, revAccs)
        (res.2.2.1.reverse, res.2.2.2.reverse, res.2.1) =
          if carrying then
            let r := carryStep N qs carryVal ds accs
            (revDs.reverse ++ r.1, revAccs.reverse ++ r.2.1, r.2.2)
          else
            (revDs.reverse ++ ds, revAccs.reverse ++ accs, carryVal) by
    simpa using this qs ds accs hd ha true val (fun h => by cases h) [] []
  intro qs
  induction qs with
  | nil =>
    intro ds accs hd ha carrying carryVal hcv revDs revAccs
    cases ds with
    | cons _ _ => simp at hd
    | nil =>
      cases accs with
      | cons _ _ => simp at ha
      | nil =>
        cases carrying <;> simp
  | cons q qs' ih =>
    intro ds accs hd ha carrying carryVal hcv revDs revAccs
    cases ds with
    | nil => simp at hd
    | cons d ds' =>
      cases accs with
      | nil => simp at ha
      | cons a accs' =>
        simp only [List.zip_cons_cons, List.foldl_cons]
        cases carrying
        · simp only [Bool.false_eq_true, ite_false, hcv rfl]
          have h := ih ds' accs' (by simpa using hd) (by simpa using ha) false false
            (fun _ => rfl) (d :: revDs) (a :: revAccs)
          simpa [List.reverse_cons, List.append_assoc] using h
        · simp only [ite_true]
          by_cases hlt : d + 1 < domSize N q
          · simp only [hlt, ite_true]
            have h := ih ds' accs' (by simpa using hd) (by simpa using ha) false false
              (fun _ => rfl) ((d + 1) :: revDs)
              ((if d == 0 then carryVal
                else if q.isUniversal then a && carryVal else a || carryVal) :: revAccs)
            simpa [carryStep_cons, hlt, List.reverse_cons, List.append_assoc] using h
          · simp only [hlt, ite_false]
            have h := ih ds' accs' (by simpa using hd) (by simpa using ha) true
              (if d == 0 then carryVal else if q.isUniversal then a && carryVal else a || carryVal)
              (fun h => by cases h) (0 :: revDs) (false :: revAccs)
            simp only [carryStep_cons, hlt, ite_false]
            simpa [List.reverse_cons, List.append_assoc] using h

/-- `evalTokenStep` is polynomial-time. -/
private theorem computableInPolyTime_evalTokenStep :
    ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) × List Bool) × QFreeToken =>
        evalTokenStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat))
        (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))))
        encBits) encQFreeToken)
      encBits := by
  let encP := encPair (encPair encGraph (encList encNat))
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
  let encIn := encPair (encPair encP encBits) encQFreeToken
  have hG : ComputableInPolyTime (fun p => p.1.1.1.1) encIn encGraph := by fun_prop
  have hV : ComputableInPolyTime (fun p => p.1.1.1.2) encIn (encList encNat) := by fun_prop
  have hvE : ComputableInPolyTime (fun p => p.1.1.2.1) encIn (encList (encPair encNat encNat)) := by
    fun_prop
  have hsE : ComputableInPolyTime (fun p => p.1.1.2.2) encIn (encList (encPair encNat encNat)) := by
    fun_prop
  have hstk : ComputableInPolyTime (fun p => p.1.2) encIn encBits := by fun_prop
  have htok : ComputableInPolyTime (fun p => p.2) encIn encQFreeToken := by fun_prop
  have htag : ComputableInPolyTime (fun p => p.2.tag) encIn encNat :=
    computableInPolyTime_qfreeToken_tag.comp htok
  have ha1 : ComputableInPolyTime (fun p => p.2.arg1) encIn encNat :=
    computableInPolyTime_qfreeToken_arg1.comp htok
  have ha2 : ComputableInPolyTime (fun p => p.2.arg2) encIn encNat :=
    computableInPolyTime_qfreeToken_arg2.comp htok
  have hlu1 : ComputableInPolyTime (fun p => assocLookup p.1.1.2.1 p.2.arg1)
      encIn (encOption encNat) := computableInPolyTime_assocLookup.comp (hvE.prod ha1)
  have hlu2v : ComputableInPolyTime (fun p => assocLookup p.1.1.2.1 p.2.arg2)
      encIn (encOption encNat) := computableInPolyTime_assocLookup.comp (hvE.prod ha2)
  have hlu2s : ComputableInPolyTime (fun p => assocLookup p.1.1.2.2 p.2.arg2)
      encIn (encOption encNat) := computableInPolyTime_assocLookup.comp (hsE.prod ha2)
  have hVlen : ComputableInPolyTime (fun p => p.1.1.1.2.length) encIn encUnary :=
    (length_list encNat).comp hV
  -- Branch 0: `mem`
  have hb0_bit : ComputableInPolyTime
      (fun p => match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.2 p.2.arg2 with
        | some vIdx, some mask => mask.testBit (min vIdx p.1.1.1.2.length)
        | _, _ => false) encIn encBool := by
    have hvIdx := optionGetDWithInput hlu1 (const 0)
    have hmask := optionGetDWithInput hlu2s (const 0)
    have hmin := binary_min_unary.comp (hVlen.prod hvIdx)
    have htb := binary_testBit hmask hmin
    have hboth := bool_and.comp ((optionIsSome hlu1).prod (optionIsSome hlu2s))
    have hres := bool_and.comp (hboth.prod htb)
    convert hres using 1
    funext p
    dsimp only [Function.comp_apply]
    cases assocLookup p.1.1.2.1 p.2.arg1 <;> cases assocLookup p.1.1.2.2 p.2.arg2 <;>
      simp [Nat.min_comm]
  have hb0 : ComputableInPolyTime
      (fun p => (match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.2 p.2.arg2 with
        | some vIdx, some mask => mask.testBit (min vIdx p.1.1.1.2.length)
        | _, _ => false) :: p.1.2) encIn encBits :=
    bitsCons hb0_bit hstk
  -- Branch 1: `eq`
  have hb1_bit : ComputableInPolyTime
      (fun p => match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.1 p.2.arg2 with
        | some v₁, some v₂ => v₁ == v₂
        | _, _ => false) encIn encBool := by
    have hv1 := optionGetDWithInput hlu1 (const 0)
    have hv2 := optionGetDWithInput hlu2v (const 0)
    have heq := beq hv1 hv2
    have hboth := bool_and.comp ((optionIsSome hlu1).prod (optionIsSome hlu2v))
    have hres := bool_and.comp (hboth.prod heq)
    convert hres using 1
    funext p
    dsimp only [Function.comp_apply]
    cases assocLookup p.1.1.2.1 p.2.arg1 <;> cases assocLookup p.1.1.2.1 p.2.arg2 <;> simp
  have hb1 : ComputableInPolyTime
      (fun p => (match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.1 p.2.arg2 with
        | some v₁, some v₂ => v₁ == v₂
        | _, _ => false) :: p.1.2) encIn encBits :=
    bitsCons hb1_bit hstk
  -- Branch 2: `adj`
  have hb2_bit : ComputableInPolyTime
      (fun p => match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.1 p.2.arg2 with
        | some v₁, some v₂ => p.1.1.1.1.adjBool (p.1.1.1.2.getD v₁ 0) (p.1.1.1.2.getD v₂ 0)
        | _, _ => false) encIn encBool := by
    have hv1 := optionGetDWithInput hlu1 (const 0)
    have hv2 := optionGetDWithInput hlu2v (const 0)
    have hg1 := listGetD_binary (encA := encNat) 0 hV hv1
    have hg2 := listGetD_binary (encA := encNat) 0 hV hv2
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hg1 hg2
    have hboth := bool_and.comp ((optionIsSome hlu1).prod (optionIsSome hlu2v))
    have hres := bool_and.comp (hboth.prod hadj)
    convert hres using 1
    funext p
    dsimp only [Function.comp_apply]
    cases assocLookup p.1.1.2.1 p.2.arg1 <;> cases assocLookup p.1.1.2.1 p.2.arg2 <;> simp
  have hb2 : ComputableInPolyTime
      (fun p => (match assocLookup p.1.1.2.1 p.2.arg1, assocLookup p.1.1.2.1 p.2.arg2 with
        | some v₁, some v₂ => p.1.1.1.1.adjBool (p.1.1.1.2.getD v₁ 0) (p.1.1.1.2.getD v₂ 0)
        | _, _ => false) :: p.1.2) encIn encBits :=
    bitsCons hb2_bit hstk
  -- Branch 3: `or`
  have hb3 : ComputableInPolyTime
      (fun p => match p.1.2 with
        | b₂ :: b₁ :: rest => (b₁ || b₂) :: rest
        | _ => p.1.2) encIn encBits := by
    have hne1 := bool_not.comp (bitsIsEmpty.comp hstk)
    have ht1 := bitsTail.comp hstk
    have hne2 := bool_not.comp (bitsIsEmpty.comp ht1)
    have hcond := bool_and.comp (hne1.prod hne2)
    have hd1 := bitsHeadDWithInput hstk (const false)
    have hd2 := bitsHeadDWithInput ht1 (const false)
    have ht2 := bitsTail.comp ht1
    have hpush := bitsCons (bool_or.comp (hd2.prod hd1)) ht2
    have hres := hcond.ite' hpush hstk
    convert hres using 1
    funext p
    rcases p with ⟨⟨_, stk⟩, _⟩
    dsimp only [Function.comp_apply]
    cases stk with
    | nil => simp
    | cons b₂ rest =>
      cases rest with
      | nil => simp
      | cons b₁ rest' => simp
  -- Branch 4: `neg`
  have hb4 : ComputableInPolyTime
      (fun p => match p.1.2 with
        | b :: rest => (!b) :: rest
        | _ => p.1.2) encIn encBits := by
    have hne1 := bool_not.comp (bitsIsEmpty.comp hstk)
    have hd1 := bitsHeadDWithInput hstk (const false)
    have ht1 := bitsTail.comp hstk
    have hpush := bitsCons (bool_not.comp hd1) ht1
    have hres := hne1.ite' hpush hstk
    convert hres using 1
    funext p
    rcases p with ⟨⟨_, stk⟩, _⟩
    dsimp only [Function.comp_apply]
    cases stk <;> simp
  -- Branch ≥ 5: `false :: stk`
  have hb5 : ComputableInPolyTime (fun p => false :: p.1.2) encIn encBits :=
    bitsCons (const false) hstk
  have hEq0 := beq htag (const 0)
  have hEq1 := beq htag (const 1)
  have hEq2 := beq htag (const 2)
  have hEq3 := beq htag (const 3)
  have hEq4 := beq htag (const 4)
  have hres := hEq0.ite' hb0 (hEq1.ite' hb1 (hEq2.ite' hb2 (hEq3.ite' hb3 (hEq4.ite' hb4 hb5))))
  convert hres using 1
  funext p
  obtain ⟨⟨⟨⟨G, V⟩, ⟨vE, sE⟩⟩, stk⟩, ⟨tag, a1, a2⟩⟩ := p
  simp only [evalTokenStep_eq]
  cases tag with
  | zero =>
    simp only [BEq.rfl, ↓reduceIte]
    cases assocLookup vE a1 <;> cases assocLookup sE a2 <;> rfl
  | succ n =>
    cases n with
    | zero =>
      simp only [↓reduceIte, BEq.rfl]
      cases assocLookup vE a1 <;> cases assocLookup vE a2 <;> rfl
    | succ n =>
      cases n with
      | zero =>
        simp only [↓reduceIte, BEq.rfl]
        cases assocLookup vE a1 <;> cases assocLookup vE a2 <;> rfl
      | succ n =>
        cases n with
        | zero =>
          simp only [zero_add, Nat.reduceAdd, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
            BEq.rfl]
          cases stk with | nil => rfl | cons _ s => cases s <;> rfl
        | succ n =>
          cases n with
          | zero =>
            simp only [zero_add, Nat.reduceAdd, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
              BEq.rfl]
            cases stk <;> rfl
          | succ _ => simp

/-- `evalTokens` is polynomial-time. -/
theorem computableInPolyTime_evalTokens :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ))) × List QFreeToken =>
        evalTokens p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat))
        (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))))
        (encList encQFreeToken))
      encBool := by
  let encP := encPair (encPair encGraph (encList encNat))
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
  have hlen_step : ∀ (G : Graph) (V : List ℕ) (vE sE : List (ℕ × ℕ)) (stk : List Bool)
      (t : QFreeToken), (evalTokenStep G V vE sE stk t).length ≤ stk.length + 1 := by
    intro G V vE sE stk t
    simp only [evalTokenStep_eq]
    cases t.tag with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n =>
          cases n with
          | zero =>
            cases stk with
            | nil => simp
            | cons _ r => cases r <;> simp
          | succ n =>
            cases n with
            | zero => cases stk <;> simp
            | succ _ => simp
  have hfold := foldlWith (encP := encP) (encA := encQFreeToken) (encL := encList encQFreeToken)
    (encB := encBits) (par := Prod.fst) (list := Prod.snd) (init := fun _ => ([] : List Bool))
    (step := fun p stk t => evalTokenStep p.1.1 p.1.2 p.2.1 p.2.2 stk t)
    (fst _ _) (snd _ _) (const []) computableInPolyTime_evalTokenStep
    (B := fun x => x.2.length)
    (by
      have hlen := (length_list encQFreeToken).comp (snd encP (encList encQFreeToken))
      exact hlen.polyBounded)
    (by
      intro x i hi
      simp only [encBits_apply]
      have htake : ∀ (l : List QFreeToken) (s : List Bool),
          (l.foldl (evalTokenStep x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2) s).length ≤
            s.length + l.length := by
        intro l
        induction l with
        | nil => intro s; simp
        | cons t ts ih =>
          intro s
          simp only [List.foldl_cons, List.length_cons]
          exact (ih _).trans (by have := hlen_step x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 s t; omega)
      exact (htake (x.2.take i) []).trans (by simp [List.length_take]))
  exact ((headD false).comp hfold)

/-- `buildEnvs` is polynomial-time. -/
private theorem computableInPolyTime_buildEnvs :
    ComputableInPolyTime
      (fun p : List PrenexQuant × List ℕ => buildEnvs p.1 p.2)
      (encPair (encList encPrenexQuant) (encList encNat))
      (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))) := by
  simp only [buildEnvs_eq]
  let encA := encPair encPrenexQuant encNat
  let encE := encList (encPair encNat encNat)
  let encB := encPair encE encE
  have hrev : ComputableInPolyTime
      (fun p : List PrenexQuant × List ℕ => (p.1.zip p.2).reverse)
      (encPair (encList encPrenexQuant) (encList encNat)) (encList encA) :=
    (listReverse encA).comp ((zip encPrenexQuant encNat).comp (ComputableInPolyTime.id'))
  have hstep : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (PrenexQuant × ℕ) =>
        if q.2.1.isSet then (q.1.1, (q.2.1.idx, q.2.2) :: q.1.2)
        else ((q.2.1.idx, q.2.2) :: q.1.1, q.1.2))
      (encPair encB encA) encB := by
    have hset : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (PrenexQuant × ℕ) =>
        q.2.1.isSet) (encPair encB encA) encBool :=
      computableInPolyTime_prenexQuant_isSet.comp ((fst encPrenexQuant encNat).comp (snd encB encA))
    have hpair : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (PrenexQuant × ℕ) =>
        (q.2.1.idx, q.2.2)) (encPair encB encA) (encPair encNat encNat) :=
      (computableInPolyTime_prenexQuant_idx.comp
        ((fst encPrenexQuant encNat).comp (snd encB encA))).prod
        ((snd encPrenexQuant encNat).comp (snd encB encA))
    have h1 := ((fst encE encE).comp (fst encB encA)).prod
      ((cons (encPair encNat encNat)).comp (hpair.prod ((snd encE encE).comp (fst encB encA))))
    have h2 := ((cons (encPair encNat encNat)).comp
      (hpair.prod ((fst encE encE).comp (fst encB encA)))).prod
      ((snd encE encE).comp (fst encB encA))
    exact hset.ite' h1 h2
  refine foldl' hrev (const ([], [])) hstep
    (B := fun p => 2 * (encList encA (p.1.zip p.2).reverse).length + 10)
    (((PolyBounded.const 2).mul hrev.polyBounded_length).add (.const 10)) ?_
  intro p i hi
  have hsum : ∀ (l : List (PrenexQuant × ℕ)) (e : List (ℕ × ℕ) × List (ℕ × ℕ)),
      let r := l.foldl (fun envs (x : PrenexQuant × ℕ) =>
        if x.1.isSet then (envs.1, (x.1.idx, x.2) :: envs.2)
        else ((x.1.idx, x.2) :: envs.1, envs.2)) e
      (encList (encPair encNat encNat) r.1).length +
        (encList (encPair encNat encNat) r.2).length ≤
        (encList (encPair encNat encNat) e.1).length +
          (encList (encPair encNat encNat) e.2).length +
          (encList encA l).length := by
    intro l
    induction l with
    | nil => intro e; simp only [List.foldl_nil]; omega
    | cons x xs ih =>
      intro e
      simp only [List.foldl_cons]
      have h1 := ih (if x.1.isSet then (e.1, (x.1.idx, x.2) :: e.2)
        else ((x.1.idx, x.2) :: e.1, e.2))
      have hpair_le : (encPair encNat encNat (x.1.idx, x.2)).length ≤ (encA x).length := by
        have hidx : (encNat x.1.idx).length ≤ (encPrenexQuant x.1).length := by
          change (encNat x.1.idx).length ≤
            (encPair (encPair encBool encBool) encNat
              ((x.1.isSet, x.1.isUniversal), x.1.idx)).length
          simp only [length_encPair]; omega
        simp only [encA, length_encPair]; omega
      have hcons_le : ∀ (y : ℕ × ℕ) (ys : List (ℕ × ℕ)),
          (encList (encPair encNat encNat) (y :: ys)).length ≤
            (encList (encPair encNat encNat) ys).length +
              2 * (encPair encNat encNat y).length + 1 := by
        intro y ys
        simp only [length_encList, List.map_cons, List.sum_cons]; omega
      have hlist_cons : (encList encA (x :: xs)).length =
          2 * (encA x).length + 1 + (encList encA xs).length := by
        simp only [length_encList, List.map_cons, List.sum_cons]
      split_ifs at h1 ⊢
      · have hc := hcons_le (x.1.idx, x.2) e.2; linarith [h1, hc, hpair_le, hlist_cons]
      · have hc := hcons_le (x.1.idx, x.2) e.1; linarith [h1, hc, hpair_le, hlist_cons]
  have htake_le : (encList encA ((p.1.zip p.2).reverse.take i)).length ≤
      (encList encA (p.1.zip p.2).reverse).length := by
    have hmono : ∀ {l₁ l₂ : List (PrenexQuant × ℕ)}, l₁.Sublist l₂ →
        (encList encA l₁).length ≤ (encList encA l₂).length := by
      intro l₁ l₂ hsub
      induction hsub with
      | slnil => exact le_rfl
      | cons _ _ ih => simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢; omega
      | cons_cons _ _ ih =>
        simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢; omega
    exact hmono (List.take_sublist i _)
  have hr := hsum ((p.1.zip p.2).reverse.take i) ([], [])
  have hnil : (encList (encPair encNat encNat) []).length = 0 := by simp
  dsimp only at hr
  simp only [hnil] at hr
  simp only [length_encPair]
  omega

/-- Step transition of `carryFold`. -/
private def carryFoldStep (par : ℕ × ℕ) (st : Bool × Bool × List ℕ × List Bool)
    (item : PrenexQuant × ℕ × Bool) : Bool × Bool × List ℕ × List Bool :=
  if st.1 then
    let newAcc := if item.2.1 == 0 then st.2.1
      else if item.1.isUniversal then item.2.2 && st.2.1 else item.2.2 || st.2.1
    let dom := if item.1.isSet then par.2 else par.1
    if item.2.1 + 1 < dom then
      (false, false, (item.2.1 + 1) :: st.2.2.1, newAcc :: st.2.2.2)
    else
      (true, newAcc, 0 :: st.2.2.1, false :: st.2.2.2)
  else
    (false, false, item.2.1 :: st.2.2.1, item.2.2 :: st.2.2.2)

/-- Step transition of `carryFold` is polynomial-time. -/
private theorem computableInPolyTime_carryFold_step :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (Bool × Bool × List ℕ × List Bool)) × (PrenexQuant × ℕ × Bool) =>
        carryFoldStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encNat encNat)
        (encPair encBool (encPair encBool (encPair (encList encNat) encBits))))
        (encPair encPrenexQuant (encPair encNat encBool)))
      (encPair encBool (encPair encBool (encPair (encList encNat) encBits))) := by
  let encItem := encPair encPrenexQuant (encPair encNat encBool)
  let encSt := encPair encBool (encPair encBool (encPair (encList encNat) encBits))
  have hpar := fst (encPair (encPair encNat encNat) encSt) encItem
  have hst := hpar.snd'
  have hitem := snd (encPair (encPair encNat encNat) encSt) encItem
  have hcarrying := hst.fst'
  have hcarryVal := hst.snd'.fst'
  have hrevDs := hst.snd'.snd'.fst'
  have hrevAccs := hst.snd'.snd'.snd'
  have hq := hitem.fst'
  have hd := hitem.snd'.fst'
  have ha := hitem.snd'.snd'
  have hqSet := computableInPolyTime_prenexQuant_isSet.comp hq
  have hqUniv := computableInPolyTime_prenexQuant_isUniversal.comp hq
  have hd0 := beq hd (const 0)
  have hcomb := hqUniv.ite' (bool_and.comp (ha.prod hcarryVal)) (bool_or.comp (ha.prod hcarryVal))
  have hnewAcc := hd0.ite' hcarryVal hcomb
  have hdom := hqSet.ite' hpar.fst'.snd' hpar.fst'.fst'
  have hd1 := binary_add.comp (hd.prod (const 1))
  have hlt := binary_lt.comp (hd1.prod hdom)
  have hfalse : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × (Bool × Bool × List ℕ × List Bool)) × (PrenexQuant × ℕ × Bool) =>
        false)
      (encPair (encPair (encPair encNat encNat) encSt) encItem) encBool := const false
  have htrue : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × (Bool × Bool × List ℕ × List Bool)) × (PrenexQuant × ℕ × Bool) =>
        true)
      (encPair (encPair (encPair encNat encNat) encSt) encItem) encBool := const true
  have hbr1 := hfalse.prod (hfalse.prod
    (((cons encNat).comp (hd1.prod hrevDs)).prod (bitsCons hnewAcc hrevAccs)))
  have h0 : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × (Bool × Bool × List ℕ × List Bool)) × (PrenexQuant × ℕ × Bool) =>
        (0 : ℕ))
      (encPair (encPair (encPair encNat encNat) encSt) encItem) encNat := const 0
  have hbr2 := htrue.prod (hnewAcc.prod
    (((cons encNat).comp (h0.prod hrevDs)).prod (bitsCons hfalse hrevAccs)))
  have hbrElse := hfalse.prod (hfalse.prod
    (((cons encNat).comp (hd.prod hrevDs)).prod (bitsCons ha hrevAccs)))
  have hres := hcarrying.ite' (hlt.ite' hbr1 hbr2) hbrElse
  convert hres using 1
  funext q
  rcases q with ⟨⟨⟨N1, N2⟩, ⟨c, cv, rds, rac⟩⟩, ⟨qu, d, a⟩⟩
  dsimp only [carryFoldStep, Function.comp_apply]
  cases c
  · simp
  · simp only [ite_true]
    by_cases hlt : d + 1 < (if qu.isSet = true then N2 else N1) <;> simp [hlt]

/-- One-step encoding-length growth bound for `carryFoldStep`. -/
private theorem carryFoldStep_growth (N : ℕ) (l : List (PrenexQuant × ℕ × Bool))
    (state : Bool × Bool × List ℕ × List Bool) (value : PrenexQuant × ℕ × Bool)
    (hmem : value ∈ l) :
    let encItem := encPair encPrenexQuant (encPair encNat encBool)
    let encSt := encPair encBool (encPair encBool (encPair (encList encNat) encBits))
    (encSt (carryFoldStep (N, 2 ^ N) state value)).length ≤
      (encSt state).length + (4 * (encList encItem l).length + 20) := by
  intro encItem encSt
  have hmem_le : ∀ {xs : List (PrenexQuant × ℕ × Bool)}, value ∈ xs →
      (encItem value).length ≤ (encList encItem xs).length := by
    intro xs hl
    induction xs with
    | nil => cases hl
    | cons x xs ih =>
      simp only [length_encList, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp hl with rfl | hxs
      · omega
      · have := ih hxs; omega
  have hv_le := hmem_le hmem
  have hsucc_len : (encNat (value.2.1 + 1)).length ≤ (encNat value.2.1).length + 1 := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
    have hlt : value.2.1 < 2 ^ value.2.1.size := Nat.size_le.mp le_rfl
    have h1le : 1 ≤ 2 ^ value.2.1.size := Nat.one_le_two_pow
    exact Nat.size_le.mpr (by rw [pow_succ]; omega)
  have h0_len : (encNat 0).length = 0 := by simp
  have hval_nat : (encNat value.2.1).length + 2 ≤ (encItem value).length := by
    simp only [encItem, length_encPair]; omega
  dsimp only [carryFoldStep, encSt]
  cases hs1 : state.1
  · simp only [Bool.false_eq_true, ↓reduceIte, length_encPair, encBool_apply,
      encBits_apply, length_encList, List.map_cons, List.sum_cons, List.length_cons] at hv_le ⊢
    omega
  · simp only [↓reduceIte]
    by_cases hlt : value.2.1 + 1 < (if value.1.isSet then 2 ^ N else N)
    · simp only [hlt, ↓reduceIte, length_encPair, encBool_apply,
        encBits_apply, length_encList, List.map_cons, List.sum_cons, List.length_cons] at hv_le ⊢
      omega
    · simp only [hlt, ↓reduceIte, length_encPair, encBool_apply,
        encBits_apply, length_encList, List.map_cons, List.sum_cons, List.length_cons,
        h0_len] at hv_le ⊢
      omega

/-- Zipping the `carryFold` input lists is polynomial-time. -/
private theorem computableInPolyTime_carryFold_list :
    ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) =>
        p.1.2.zip (p.2.2.1.zip p.2.2.2))
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encList (encPair encPrenexQuant (encPair encNat encBool))) := by
  have hz1 : ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) => p.2.2.1.zip p.2.2.2)
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encList (encPair encNat encBool)) :=
    (zip encNat encBool).comp
      (((fst (encList encNat) encBits).comp ((snd encBool _).comp (snd _ _))).prod
        (((bits_encList_polyTime encBool).1.comp
          ((snd (encList encNat) encBits).comp ((snd encBool _).comp (snd _ _))))))
  exact (zip encPrenexQuant (encPair encNat encBool)).comp
    (((snd encUnary (encList encPrenexQuant)).comp (fst _ _)).prod hz1)

/-- Post-processing state of `carryFold` is polynomial-time. -/
private theorem computableInPolyTime_carryFold_post :
    ComputableInPolyTime
      (fun st : Bool × Bool × List ℕ × List Bool => (st.2.2.1.reverse, st.2.2.2.reverse, st.2.1))
      (encPair encBool (encPair encBool (encPair (encList encNat) encBits)))
      (encPair (encList encNat) (encPair encBits encBool)) :=
  ((listReverse encNat).comp
      ((fst (encList encNat) encBits).comp ((snd encBool _).comp (snd encBool _)))).prod
    ((bitsReverse.comp
        ((snd (encList encNat) encBits).comp ((snd encBool _).comp (snd encBool _)))).prod
      ((fst encBool _).comp (snd encBool _)))

private theorem computableInPolyTime_carryFold_par :
    ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) => (p.1.1, 2 ^ p.1.1))
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encPair encNat encNat) := by
  have hN : ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) => p.1.1)
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits))) encUnary :=
    (fst encUnary (encList encPrenexQuant)).comp (fst _ _)
  exact (unary_to_binary.comp hN).prod (binary_two_pow.comp hN)

private theorem computableInPolyTime_carryFold_init :
    ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) =>
        (true, p.2.1, ([] : List ℕ), ([] : List Bool)))
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encPair encBool (encPair encBool (encPair (encList encNat) encBits))) :=
  (const true).prod (((fst encBool _).comp (snd _ _)).prod ((const []).prod (const [])))

/-- Fold step of `carryFold` is polynomial-time. -/
private theorem computableInPolyTime_carryFold_fold :
    ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) =>
        (p.1.2.zip (p.2.2.1.zip p.2.2.2)).foldl (carryFoldStep (p.1.1, 2 ^ p.1.1))
          (true, p.2.1, [], []))
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encPair encBool (encPair encBool (encPair (encList encNat) encBits))) := by
  let encIn := encPair (encPair encUnary (encList encPrenexQuant))
    (encPair encBool (encPair (encList encNat) encBits))
  let encItem := encPair encPrenexQuant (encPair encNat encBool)
  let encSt := encPair encBool (encPair encBool (encPair (encList encNat) encBits))
  refine foldlWith_of_bounded_growth (encIn := encIn) (encP := encPair encNat encNat)
    (encA := encItem) (encL := encList encItem) (encB := encSt)
    (par := fun p => (p.1.1, 2 ^ p.1.1)) (list := fun p => p.1.2.zip (p.2.2.1.zip p.2.2.2))
    (init := fun p => (true, p.2.1, [], [])) (step := carryFoldStep)
    (growth := fun p => 4 * (encList encItem (p.1.2.zip (p.2.2.1.zip p.2.2.2))).length + 20)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact computableInPolyTime_carryFold_par
  · exact computableInPolyTime_carryFold_list
  · exact computableInPolyTime_carryFold_init
  · exact computableInPolyTime_carryFold_step
  · exact ((PolyBounded.const 4).mul computableInPolyTime_carryFold_list.polyBounded_length).add
      (.const 20)
  · exact fun p state value hmem => carryFoldStep_growth p.1.1 _ state value hmem

/-- `carryFold` is polynomial-time when `N` is given in `encUnary`. -/
private theorem computableInPolyTime_carryFold :
    ComputableInPolyTime
      (fun p : (ℕ × List PrenexQuant) × (Bool × List ℕ × List Bool) =>
        carryFold p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary (encList encPrenexQuant))
        (encPair encBool (encPair (encList encNat) encBits)))
      (encPair (encList encNat) (encPair encBits encBool)) := by
  have hstep_eq : ∀ N, carryFoldStep (N, 2 ^ N) =
      fun (st : Bool × Bool × List ℕ × List Bool) (item : PrenexQuant × ℕ × Bool) =>
        let carrying := st.1
        let carryVal := st.2.1
        let revDs := st.2.2.1
        let revAccs := st.2.2.2
        let q := item.1
        let d := item.2.1
        let a := item.2.2
        if carrying then
          let newAcc := if d == 0 then carryVal
            else if q.isUniversal then a && carryVal else a || carryVal
          if d + 1 < domSize N q then
            (false, false, (d + 1) :: revDs, newAcc :: revAccs)
          else (true, newAcc, 0 :: revDs, false :: revAccs)
        else (false, false, d :: revDs, a :: revAccs) := by
    intro N; funext st item; rfl
  refine (computableInPolyTime_carryFold_post.comp
    computableInPolyTime_carryFold_fold).of_enc_eq fun p => congrArg _ ?_
  exact congrArg (fun step =>
    let res := (p.1.2.zip (p.2.2.1.zip p.2.2.2)).foldl step (true, p.2.1, [], [])
    (res.2.2.1.reverse, res.2.2.2.reverse, res.2.1)) (hstep_eq p.1.1).symm

/-- `evalEmpty` is polynomial-time. -/
private theorem computableInPolyTime_evalEmpty :
    ComputableInPolyTime (fun p : Graph × PrenexMSO => evalEmpty p.1 p.2)
      (encPair encGraph encPrenexMSO) encBool := by
  simp only [evalEmpty_eq]
  let encIn := encPair encGraph encPrenexMSO
  have hG : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.1) encIn encGraph := fst _ _
  have hqs : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.2.quantifiers)
      encIn (encList encPrenexQuant) :=
    computableInPolyTime_prenexMSO_quantifiers.comp (snd _ _)
  have hmat : ComputableInPolyTime (fun p : Graph × PrenexMSO => p.2.matrix)
      encIn (encList encQFreeToken) :=
    computableInPolyTime_prenexMSO_matrix.comp (snd _ _)
  have hfind := findWith (encP := encPrenexQuant) (encA := encPrenexQuant)
    (test := fun q : PrenexQuant × PrenexQuant => !q.2.isSet)
    (par := fun _ : Graph × PrenexMSO => (default : PrenexQuant))
    (list := fun p => p.2.quantifiers)
    (by fun_prop) (const default) hqs
  have hsome := optionIsSome hfind
  have hget := computableInPolyTime_prenexQuant_isUniversal.comp
    (optionGetDWithInput hfind (const default))
  have hsEnv : ComputableInPolyTime
      (fun p : Graph × PrenexMSO => p.2.quantifiers.reverse.map fun q => (q.idx, 0))
      encIn (encList (encPair encNat encNat)) := by
    have hmap := mapWith (encP := encPrenexQuant) (encA := encPrenexQuant)
      (encB := encPair encNat encNat)
      (f := fun q : PrenexQuant × PrenexQuant => (q.2.idx, 0))
      (par := fun _ : Graph × PrenexMSO => (default : PrenexQuant))
      (list := fun p => p.2.quantifiers.reverse)
      (by fun_prop) (const default) ((listReverse encPrenexQuant).comp hqs)
    simpa using hmap
  have hev := computableInPolyTime_evalTokens.comp
    (((hG.prod (const [])).prod ((const []).prod hsEnv)).prod hmat)
  have hres := hsome.ite' hget hev
  convert hres using 1
  funext p
  dsimp only [Function.comp_apply]
  cases p.2.quantifiers.find? fun q => !q.isSet <;> simp

/-- **Universal brute-force runtime bound (`PrenexMSO.evalPrenex`)**: there exists a universal
constant `D` such that `evalPrenex` runs in time
`O((totalRounds N qs + 1) * (|(G, φ)| + 1) ^ D)` on multi-tape Turing machines. -/
theorem computableInO_evalPrenex :
    ∃ D : ℕ,
      ComputableInO (fun p : Graph × PrenexMSO => evalPrenex p.1 p.2)
        (encPair encGraph encPrenexMSO) encBool
        (fun p => (totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ D)
        (fun p => (totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ D) := by
  -- State of the flat carry-accumulator iteration: `((G, V, φ), (ds, accs, res))`.
  let encSt := encPair (encPair (encPair encGraph (encList encNat)) encPrenexMSO)
    (encPair (encList encNat) (encPair (encList encBool) encBool))
  let init : Graph × PrenexMSO →
      ((Graph × List ℕ) × PrenexMSO) × (List ℕ × List Bool × Bool) :=
    fun p =>
      let V := p.1.distinctVertices
      let n := p.2.quantifiers.length
      (((p.1, V), p.2), (List.replicate n 0, List.replicate n false, false))
  let step : ((Graph × List ℕ) × PrenexMSO) × (List ℕ × List Bool × Bool) →
      ((Graph × List ℕ) × PrenexMSO) × (List ℕ × List Bool × Bool) :=
    fun s =>
      let G := s.1.1.1
      let V := s.1.1.2
      let φ := s.1.2
      let qs := φ.quantifiers.reverse
      let envs := buildEnvs qs s.2.1
      let val := evalTokens G V envs.1 envs.2 φ.matrix
      (s.1, carryFold V.length qs val s.2.1 s.2.2.1)
  have hinit_poly : ComputableInPolyTime init (encPair encGraph encPrenexMSO) encSt := by
    have hV := Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encPrenexMSO)
    have hqs := computableInPolyTime_prenexMSO_quantifiers.comp (snd encGraph encPrenexMSO)
    have hlen := (length_list encPrenexQuant).comp hqs
    have h0 : ComputableInPolyTime (fun _ : Graph × PrenexMSO => (0 : ℕ))
        (encPair encGraph encPrenexMSO) encNat := const 0
    have hf0 : ComputableInPolyTime (fun _ : Graph × PrenexMSO => false)
        (encPair encGraph encPrenexMSO) encBool := const false
    have hz := replicate hlen h0
    have hf := replicate hlen hf0
    exact (((fst _ _).prod hV).prod (snd _ _)).prod (hz.prod (hf.prod (const false)))
  have hstep_poly : ComputableInPolyTime step encSt encSt := by
    have hctx := fst (encPair (encPair encGraph (encList encNat)) encPrenexMSO)
      (encPair (encList encNat) (encPair (encList encBool) encBool))
    have hst := snd (encPair (encPair encGraph (encList encNat)) encPrenexMSO)
      (encPair (encList encNat) (encPair (encList encBool) encBool))
    have hG := hctx.fst'.fst'
    have hV := hctx.fst'.snd'
    have hφ := hctx.snd'
    have hqs := (listReverse encPrenexQuant).comp
      (computableInPolyTime_prenexMSO_quantifiers.comp hφ)
    have hmat := computableInPolyTime_prenexMSO_matrix.comp hφ
    have hds := hst.fst'
    have haccs := hst.snd'.fst'
    have henvs := computableInPolyTime_buildEnvs.comp (hqs.prod hds)
    have hval := computableInPolyTime_evalTokens.comp (((hG.prod hV).prod henvs).prod hmat)
    have hVlen := (length_list encNat).comp hV
    have haccs_bits : ComputableInPolyTime
        (fun s : ((Graph × List ℕ) × PrenexMSO) × (List ℕ × List Bool × Bool) => s.2.2.1)
        encSt encBits := (bits_encList_polyTime encBool).2.comp haccs
    have hcf := computableInPolyTime_carryFold.comp
      ((hVlen.prod hqs).prod (hval.prod (hds.prod haccs_bits)))
    have hcf_list : ComputableInPolyTime
        (fun s => (carryFold s.1.1.2.length s.1.2.quantifiers.reverse
          (evalTokens s.1.1.1 s.1.1.2 (buildEnvs s.1.2.quantifiers.reverse s.2.1).1
            (buildEnvs s.1.2.quantifiers.reverse s.2.1).2 s.1.2.matrix)
          s.2.1 s.2.2.1).2.1) encSt (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp hcf.snd'.fst'
    exact hctx.prod (hcf.fst'.prod (hcf_list.prod hcf.snd'.snd'))
  -- Trajectory invariant: for `1 ≤ V.length`, `step` agrees with `flatEvalStep` and keeps
  -- every digit `< 2 ^ V.length`, so the encoded state length is polynomially bounded!
  have hstep_eq : ∀ (p : Graph × PrenexMSO) (k : ℕ), 1 ≤ p.1.distinctVertices.length →
      step^[k] (init p) =
        (((p.1, p.1.distinctVertices), p.2),
          (flatEvalStep p.1 p.1.distinctVertices p.2.quantifiers.reverse p.2.matrix)^[k]
            (List.replicate p.2.quantifiers.length 0,
              List.replicate p.2.quantifiers.length false, false)) := by
    intro p k hVpos
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hb := flatEvalStep_bounds hVpos p.2.quantifiers.reverse
        (fun ds =>
          let envs := buildEnvs p.2.quantifiers.reverse ds
          evalTokens p.1 p.1.distinctVertices envs.1 envs.2 p.2.matrix)
        (flatEvalStep p.1 p.1.distinctVertices p.2.quantifiers.reverse p.2.matrix)
        (fun _ => rfl) k
        (List.replicate p.2.quantifiers.length 0)
        (List.replicate p.2.quantifiers.length false) false
        (by simp) (by simp)
        (fun i hi => by
          simp only [List.getElem_replicate]
          simp only [domSize_eq_ite]; split_ifs
          · exact Nat.two_pow_pos _
          · omega)
      simp only [step, flatEvalStep_eq]
      rw [carryFold_eq_carryStep _ _ _ _ _ (by simpa using hb.1) (by simpa using hb.2.1)]
  -- Also handle `V = []`: `totalRounds 0 qs ≤ 1` when `qs` has a vertex quantifier, or `1` when
  -- all quantifiers are set quantifiers, and we guard the loop by
  -- `if V.isEmpty then 0 else totalRounds`!
  let nRounds : Graph × PrenexMSO → ℕ := fun p =>
    if p.1.distinctVertices.isEmpty then 0
    else totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse
  have hnRounds_poly : ComputableInPolyTime nRounds (encPair encGraph encPrenexMSO) encNat := by
    have hE := (listIsEmpty' encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encPrenexMSO))
    exact hE.ite' (const 0) computableInPolyTime_totalRounds
  have hstate_poly : ∃ B : Graph × PrenexMSO → ℕ,
      PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length) B ∧
      ∀ p k, k ≤ nRounds p → (encSt (step^[k] (init p))).length ≤ B p := by
    have hVlen := (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encPrenexMSO))
    have hqlen := (length_list encPrenexQuant).comp
      (computableInPolyTime_prenexMSO_quantifiers.comp (snd encGraph encPrenexMSO))
    have hinit_len := hinit_poly.polyBounded_length
    refine ⟨fun p => (encSt (init p)).length +
        2 * p.2.quantifiers.length * (2 * p.1.distinctVertices.length + 6) + 20,
      ?_, fun p k hk => ?_⟩
    · have h1 : PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length)
          (fun p => (encSt (init p)).length) := hinit_len
      have h2 : PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length)
          (fun p => p.2.quantifiers.length) := hqlen.polyBounded
      have h3 : PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length)
          (fun p => p.1.distinctVertices.length) := hVlen.polyBounded
      growth_poly
    · by_cases hE : p.1.distinctVertices.isEmpty
      · have hk0 : k = 0 := by simp only [nRounds, hE, ite_true] at hk; omega
        subst hk0; simp only [Function.iterate_zero, id_eq]; omega
      · have hVpos : 1 ≤ p.1.distinctVertices.length := by
          cases h : p.1.distinctVertices with
          | nil => simp [h] at hE
          | cons _ _ => simp
        rw [hstep_eq p k hVpos]
        have hb := flatEvalStep_bounds hVpos p.2.quantifiers.reverse
          (fun ds =>
            let envs := buildEnvs p.2.quantifiers.reverse ds
            evalTokens p.1 p.1.distinctVertices envs.1 envs.2 p.2.matrix)
          (flatEvalStep p.1 p.1.distinctVertices p.2.quantifiers.reverse p.2.matrix)
          (fun _ => rfl) k
          (List.replicate p.2.quantifiers.length 0)
          (List.replicate p.2.quantifiers.length false) false
          (by simp) (by simp)
          (fun i hi => by
            simp only [List.getElem_replicate]
            simp only [domSize_eq_ite]; split_ifs
            · exact Nat.two_pow_pos _
            · omega)
        set stK := (flatEvalStep p.1 p.1.distinctVertices p.2.quantifiers.reverse p.2.matrix)^[k] _
        have hds_len : (encList encNat stK.1).length ≤
            stK.1.length * (2 * p.1.distinctVertices.length + 2) := by
          have hall : ∀ d ∈ stK.1, (encNat d).length ≤ p.1.distinctVertices.length := by
            intro d hd
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
            have hi' : i < p.2.quantifiers.reverse.length := by
              have := hb.1; omega
            have hlt := hb.2.2 i hi'
            have hlt2 : stK.1[i]'hi < 2 ^ p.1.distinctVertices.length := by
              refine hlt.trans_le ?_
              simp only [domSize_eq_ite]; split_ifs
              · exact le_rfl
              · exact le_of_lt Nat.lt_two_pow_self
            simp only [encNat_apply, Nat.size_eq_bits_len]
            exact Nat.size_le.mpr hlt2
          exact (length_encList_le encNat stK.1 hall).trans (Nat.mul_le_mul_left _ (by omega))
        have haccs_len : (encList encBool stK.2.1).length ≤ 4 * stK.2.1.length := by
          have hall : ∀ b ∈ stK.2.1, (encBool b).length ≤ 1 := fun _ _ => by simp
          have := length_encList_le encBool stK.2.1 hall
          omega
        have hlen_st1 : stK.1.length = p.2.quantifiers.length := by simpa using hb.1
        have hlen_st2 : stK.2.1.length = p.2.quantifiers.length := by simpa using hb.2.1
        simp only [encSt, init, length_encPair, encBool_apply, List.length_singleton] at *
        have hmul_ds : stK.1.length * (2 * p.1.distinctVertices.length + 2) =
            p.2.quantifiers.length * (2 * p.1.distinctVertices.length + 2) := by rw [hlen_st1]
        have hmul_ac : 4 * stK.2.1.length = 4 * p.2.quantifiers.length := by rw [hlen_st2]
        nlinarith
  obtain ⟨B, hBpoly, hB⟩ := hstate_poly
  obtain ⟨dn, _, hn⟩ := hnRounds_poly.exists_degree
  obtain ⟨di, _, hi⟩ := hinit_poly.exists_degree
  obtain ⟨ds, _, hs⟩ := hstep_poly.exists_degree
  obtain ⟨dE, _, hE_poly⟩ := computableInPolyTime_evalEmpty.exists_degree
  have hcond_poly : ComputableInPolyTime
      (fun p : Graph × PrenexMSO => p.1.distinctVertices.isEmpty)
      (encPair encGraph encPrenexMSO) encBool :=
    (listIsEmpty' encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encPrenexMSO))
  obtain ⟨dc, _, hc⟩ := hcond_poly.exists_degree
  have hread : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × PrenexMSO) × (List ℕ × List Bool × Bool) => s.2.2.2)
      encSt encBool := (snd _ _).snd'.snd'
  obtain ⟨dr, _, hr⟩ := hread.exists_degree
  have hiter := hr.inO.comp (ComputableInO.iterate hn.inO hi.inO hs.inO
    (R := fun p => (B p + 1) ^ ds) (Q := fun p => (B p + 1) ^ ds) (B := B)
    (fun p k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hB p k hk) 1) ds)
    (fun p k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hB p k hk) 1) ds)
    hB)
  have hmain := hc.inO.ite hE_poly.inO hiter
  -- Bound the resulting `ComputableInO` time by `(totalRounds + 1) * (L + 1) ^ D`!
  have hrounds_len : PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length)
      (fun p => (encNat (nRounds p)).length) := hnRounds_poly.polyBounded_length
  have hpoly_all : PolyBounded (fun p => (encPair encGraph encPrenexMSO p).length)
      (fun p => ((encPair encGraph encPrenexMSO p).length + 1) ^ dc +
        ((encPair encGraph encPrenexMSO p).length + 1) ^ dE +
        ((encPair encGraph encPrenexMSO p).length + 1) ^ dn +
        ((encPair encGraph encPrenexMSO p).length + 1) ^ di +
        (B p + 1) ^ dr + (B p + 1) ^ ds + B p +
        ((encNat (nRounds p)).length + 1) ^ 2 + 10) := by
    growth_poly
  obtain ⟨Cp, D, hCp⟩ := hpoly_all.exists_le
  refine ⟨D + 1, (hmain.mono (2 * Cp + 2) (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_⟩
  · have hCp_p := hCp p
    have hB_end : ((encSt (step^[nRounds p] (init p))).length + 1) ^ dr ≤ (B p + 1) ^ dr :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (hB p (nRounds p) le_rfl) 1) dr
    have hnr_le : nRounds p ≤ totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse := by
      unfold nRounds; split_ifs
      · exact Nat.zero_le _
      · exact le_rfl
    have hP1 : 1 ≤ ((encPair encGraph encPrenexMSO p).length + 1) ^ D :=
      Nat.one_le_pow _ _ (by omega)
    have hL1 : 1 ≤ (encPair encGraph encPrenexMSO p).length + 1 := by omega
    have hP_le : ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
        ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right hL1 (by omega)
    have hP_succ : Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
        (2 * Cp + 2) * ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) :=
      (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_le_mul_left _ hP_le)
    have hT1 : 1 ≤ totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1 := by omega
    have hsucc : (2 * Cp + 2) *
        ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) ≤
        (2 * Cp + 2) * ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    split_ifs
    · have h1 : Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
          (2 * Cp + 2) * ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
            ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) :=
        hP_succ.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hT1))
      omega
    · have hsum_le : ((encPair encGraph encPrenexMSO p).length + 1) ^ dc +
          ((encPair encGraph encPrenexMSO p).length + 1) ^ dn +
          ((encPair encGraph encPrenexMSO p).length + 1) ^ di +
          ((encSt (step^[nRounds p] (init p))).length + 1) ^ dr ≤
          Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D := by omega
      have hbody_le : (B p + 1) ^ ds + B p + ((encNat (nRounds p)).length + 1) ^ 2 ≤
          Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D := by omega
      have hpart : (((encPair encGraph encPrenexMSO p).length + 1) ^ dc +
          ((encPair encGraph encPrenexMSO p).length + 1) ^ dn +
          ((encPair encGraph encPrenexMSO p).length + 1) ^ di +
          (nRounds p + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (nRounds p)).length + 1) ^ 2) +
          ((encSt (step^[nRounds p] (init p))).length + 1) ^ dr) ≤
          (nRounds p + 1) * (2 * Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D) := by
        have h1 : ((encPair encGraph encPrenexMSO p).length + 1) ^ dc +
            ((encPair encGraph encPrenexMSO p).length + 1) ^ dn +
            ((encPair encGraph encPrenexMSO p).length + 1) ^ di +
            ((encSt (step^[nRounds p] (init p))).length + 1) ^ dr ≤
            (nRounds p + 1) * (Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D) :=
          hsum_le.trans (Nat.le_mul_of_pos_left _ (by omega))
        have h2 : (nRounds p + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (nRounds p)).length + 1) ^ 2) ≤
            (nRounds p + 1) * (Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D) :=
          Nat.mul_le_mul_left _ hbody_le
        linarith
      have hpart2 : (nRounds p + 1) *
          (2 * Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D) ≤
          (2 * Cp + 2) * ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
            ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) := by
        have h1 : 2 * Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
            (2 * Cp + 2) * ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) :=
          (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_le_mul_left _ hP_le)
        calc (nRounds p + 1) * (2 * Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D)
            ≤ (totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
                ((2 * Cp + 2) * ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) :=
              Nat.mul_le_mul (Nat.add_le_add_right hnr_le 1) h1
          _ = _ := by ring
      omega
  · have hCp_p := hCp p
    have hB_end : ((encSt (step^[nRounds p] (init p))).length + 1) ^ dr ≤ (B p + 1) ^ dr :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (hB p (nRounds p) le_rfl) 1) dr
    have hlen_sq : (encNat (nRounds p)).length ≤ ((encNat (nRounds p)).length + 1) ^ 2 := by
      nlinarith
    have hP_le : ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
        ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hT_le : Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D ≤
        (2 * Cp + 2) * ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) := by
      calc Cp * ((encPair encGraph encPrenexMSO p).length + 1) ^ D
          ≤ (2 * Cp + 2) * ((encPair encGraph encPrenexMSO p).length + 1) ^ D :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * Cp + 2) * ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) :=
            Nat.mul_le_mul_left _ hP_le
        _ ≤ (2 * Cp + 2) *
              ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
                ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have hsucc : (2 * Cp + 2) *
        ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1)) ≤
        (2 * Cp + 2) * ((totalRounds p.1.distinctVertices.length p.2.quantifiers.reverse + 1) *
          ((encPair encGraph encPrenexMSO p).length + 1) ^ (D + 1) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    split_ifs <;> omega
  · simp only [evalPrenex_eq, Function.comp_apply]
    split_ifs with hE
    · rfl
    · have hVpos : 1 ≤ p.1.distinctVertices.length := by
        cases h : p.1.distinctVertices with
        | nil => simp [h] at hE
        | cons _ _ => simp
      simp only [nRounds, hE, Bool.false_eq_true, ite_false]
      rw [hstep_eq p _ hVpos]
      simp only [List.length_reverse]

end PrenexMSO

end Papers.arxiv_2109_10333
