module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.EllipsoidLP
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificate for Rational Linear Programming (`LPFeasibility ∈ P`)

Unconditional multi-tape polynomial-time certificate (`Turing.MultiTapeTM.ComputableInPolyTime`)
for the finite-precision dyadic Khachiyan ellipsoid decider `lpDecide` from `EllipsoidLP.lean`,
establishing `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.
-/

public section

namespace Papers.arxiv_2109_03025

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem linIneq_coeffs_poly :
    ComputableInPolyTime LinearInequality.coeffs encLinearInequality (encList encIntBin) := by
  fun_prop

private theorem linIneq_bound_poly :
    ComputableInPolyTime LinearInequality.bound encLinearInequality encIntBin := by
  fun_prop

private theorem listLen_int_poly :
    ComputableInPolyTime (fun l : List ℤ => l.length) (encList encIntBin) encUnary := by
  fun_prop

private theorem listLen_sys_poly :
    ComputableInPolyTime (fun C : List LinearInequality => C.length)
      LPFeasibility.encSystem encUnary := by
  fun_prop

private theorem length_encBool_eq_one (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

attribute [local irreducible] encIntBin encNat encUnary encBool encList encPair encOption
  encLinearInequality

/-! ### 1. Basic arithmetic and LP parameter certificates -/

private theorem unaryToBinary_poly :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  (intBin_natAbs.comp intBin_natCast_unary).of_enc_eq fun n => by
    simp only [Function.comp_apply, Int.natAbs_natCast]

@[fun_prop]
private theorem intDivPos_poly :
    ComputableInPolyTime (fun p : ℤ × ℕ => intDivPos p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have hneg : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
      (encPair encIntBin encNat) encBool :=
    intBin_isNeg.comp (fst encIntBin encNat)
  have hq : ComputableInPolyTime (fun p : ℤ × ℕ => ((p.1.natAbs / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin :=
    intBin_natCast.comp
      (binary_div.comp ((intBin_natAbs.comp (fst encIntBin encNat)).prod (snd encIntBin encNat)))
  have h := hneg.ite_decide (intBin_neg.comp hq) hq
  exact h.of_enc_eq fun p => by simp [intDivPos_eq]

private theorem lpMaxCols_poly :
    ComputableInPolyTime lpMaxCols LPFeasibility.encSystem encUnary := by
  have hmap : ComputableInPolyTime
      (fun C : List LinearInequality => C.map fun c => c.coeffs.length)
      LPFeasibility.encSystem (encList encUnary) :=
    mapWithInput id' (listLen_int_poly.comp
      (linIneq_coeffs_poly.comp (snd LPFeasibility.encSystem encLinearInequality)))
  refine ((unary_foldl_max 0).comp hmap).of_enc_eq fun C => congrArg encUnary ?_
  simp only [Function.comp_apply, lpMaxCols_eq, List.foldl_map]

private theorem lpMaxBits_poly :
    ComputableInPolyTime lpMaxBits LPFeasibility.encSystem encUnary := by
  have hcoeffBits : ComputableInPolyTime
      (fun c : LinearInequality => c.coeffs.foldl (fun a z => max a z.natAbs.size) 0)
      encLinearInequality encUnary := by
    have hmap : ComputableInPolyTime
        (fun c : LinearInequality => c.coeffs.map fun z => z.natAbs.size)
        encLinearInequality (encList encUnary) :=
      mapWithInput linIneq_coeffs_poly
        (binary_size.comp (intBin_natAbs.comp (snd encLinearInequality encIntBin)))
    refine ((unary_foldl_max 0).comp hmap).of_enc_eq fun c => congrArg encUnary ?_
    simp only [Function.comp_apply, List.foldl_map]
  have hrowBits : ComputableInPolyTime
      (fun c : LinearInequality =>
        max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))
      encLinearInequality encUnary :=
    unary_max' (binary_size.comp (intBin_natAbs.comp linIneq_bound_poly)) hcoeffBits
  have hmap : ComputableInPolyTime
      (fun C : List LinearInequality => C.map fun c =>
        max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))
      LPFeasibility.encSystem (encList encUnary) :=
    mapWithInput id' (hrowBits.comp (snd LPFeasibility.encSystem encLinearInequality))
  refine ((unary_foldl_max 0).comp hmap).of_enc_eq fun C => congrArg encUnary ?_
  simp only [Function.comp_apply, lpMaxBits_eq, List.foldl_map]

private theorem lpSizeParam_poly :
    ComputableInPolyTime lpSizeParam LPFeasibility.encSystem encUnary :=
  unary_add' (unary_add' (unary_add' listLen_sys_poly lpMaxCols_poly) lpMaxBits_poly) (const 1)

private theorem lpExpE_poly :
    ComputableInPolyTime lpExpE encUnary encUnary :=
  unary_mul' (unary_add' (unary_mul' (const 3) id') (const 3)) (unary_mul' (const 6) id')

private theorem lpBoundM_poly :
    ComputableInPolyTime lpBoundM encUnary encNat :=
  binary_two_pow.comp lpExpE_poly

private theorem lpNumSteps_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpNumSteps p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  unary_mul'
    (unary_mul' (unary_mul' (const 20) (fst encUnary encUnary))
      (unary_add' (fst encUnary encUnary) (const 1)))
    (unary_add'
      (unary_add' (lpExpE_poly.comp (snd encUnary encUnary))
        (unary_mul' (const 3) (snd encUnary encUnary)))
      (const 10))

private theorem lpPrecP_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpPrecP p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  unary_add'
    (unary_add'
      (unary_add' (unary_mul' (const 6) lpNumSteps_poly)
        (unary_mul' (const 8) (lpExpE_poly.comp (snd encUnary encUnary))))
      (unary_mul' (const 20) (snd encUnary encUnary)))
    (const 40)

private theorem lpScaleQ_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpScaleQ p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  binary_two_pow.comp lpPrecP_poly

private theorem lpKeps_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpKeps p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  binary_mul.comp
    ((unaryToBinary_poly.comp
        (unary_mul' (const 2) (unary_add' (fst encUnary encUnary) (const 1)))).prod
      (lpBoundM_poly.comp (snd encUnary encUnary)))

private theorem lpRadiusR_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => lpRadiusR p.1 p.2)
      (encPair encUnary encUnary) encNat :=
  binary_mul.comp
    ((unaryToBinary_poly.comp (unary_add' (fst encUnary encUnary) (const 1))).prod
      (lpBoundM_poly.comp (snd encUnary encUnary)))

private theorem lpZeroRowCheck_poly :
    ComputableInPolyTime lpZeroRowCheck LPFeasibility.encSystem encBool := by
  have hfun : lpZeroRowCheck = fun C =>
      C.all fun c => !(c.coeffs.all fun a => decide (a = 0)) || decide (0 ≤ c.bound) :=
    funext lpZeroRowCheck_eq
  rw [hfun]
  refine allWithInput id' ?_
  have hc : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality => p.2)
      (encPair LPFeasibility.encSystem encLinearInequality) encLinearInequality :=
    snd LPFeasibility.encSystem encLinearInequality
  have hall0 : ComputableInPolyTime
      (fun p : List LinearInequality × LinearInequality => p.2.coeffs.all fun a => decide (a = 0))
      (encPair LPFeasibility.encSystem encLinearInequality) encBool := by
    refine allWithInput (linIneq_coeffs_poly.comp hc) ?_
    exact (snd _ encIntBin).decide_eq' (const (0 : ℤ))
  have hb0 : ComputableInPolyTime
      (fun p : List LinearInequality × LinearInequality => decide (0 ≤ p.2.bound))
      (encPair LPFeasibility.encSystem encLinearInequality) encBool :=
    intBin_le' (const (0 : ℤ)) (linIneq_bound_poly.comp hc)
  exact bool_or' (bool_not.comp hall0) hb0

private theorem lpSolveDim1_poly :
    ComputableInPolyTime lpSolveDim1 LPFeasibility.encSystem encBool := by
  have hfun : lpSolveDim1 = fun C =>
      (lpZeroRowCheck C &&
        C.all fun c₁ => C.all fun c₂ =>
          !(decide (c₁.coeffs.getD 0 0 < 0) && decide (0 < c₂.coeffs.getD 0 0)) ||
          decide (c₂.bound * c₁.coeffs.getD 0 0 ≤ c₁.bound * c₂.coeffs.getD 0 0)) :=
    funext lpSolveDim1_eq
  rw [hfun]
  refine bool_and' lpZeroRowCheck_poly ?_
  refine allWithInput id' ?_
  refine allWithInput (fst LPFeasibility.encSystem encLinearInequality) ?_
  let encQ := encPair (encPair LPFeasibility.encSystem encLinearInequality) encLinearInequality
  have hc1 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality => q.1.2)
      encQ encLinearInequality :=
    (snd LPFeasibility.encSystem encLinearInequality).comp (fst _ encLinearInequality)
  have hc2 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality => q.2)
      encQ encLinearInequality :=
    snd _ encLinearInequality
  have ha1 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality =>
        q.1.2.coeffs.getD 0 0) encQ encIntBin :=
    (listGetD (encA := encIntBin) 0).comp ((linIneq_coeffs_poly.comp hc1).prod (const 0))
  have ha2 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality =>
        q.2.coeffs.getD 0 0) encQ encIntBin :=
    (listGetD (encA := encIntBin) 0).comp ((linIneq_coeffs_poly.comp hc2).prod (const 0))
  have hb1 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality => q.1.2.bound)
      encQ encIntBin :=
    linIneq_bound_poly.comp hc1
  have hb2 : ComputableInPolyTime
      (fun q : (List LinearInequality × LinearInequality) × LinearInequality => q.2.bound)
      encQ encIntBin :=
    linIneq_bound_poly.comp hc2
  exact bool_or'
    (bool_not.comp (bool_and' (intBin_lt' ha1 (const 0)) (intBin_lt' (const 0) ha2)))
    (intBin_le' (intBin_mul' hb2 ha1) (intBin_mul' hb1 ha2))

/-! ### 2. Ellipsoid oracle, update step, and initial state certificates -/

private abbrev EllParams : Type :=
  List LinearInequality × (ℕ × (ℕ × (ℕ × ℕ)))

private abbrev encEllParams : EllParams ↪ List Bool :=
  encPair LPFeasibility.encSystem (encPair encUnary (encPair encNat (encPair encNat encNat)))

private abbrev EllState : Type :=
  Bool × (List (List ℤ) × List ℤ)

private abbrev encEllState : EllState ↪ List Bool :=
  encPair encBool (encPair Cslib.encIntTable (encList encIntBin))

attribute [local irreducible] lpMaxCols lpMaxBits lpSizeParam lpExpE lpBoundM lpNumSteps lpPrecP
  lpScaleQ lpKeps lpRadiusR

private theorem intDot_poly :
    ComputableInPolyTime (fun p : (ℕ × List ℤ) × List ℤ => intDot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin)) encIntBin := by
  simp_rw [intDot_eq]
  refine intBin_sum.comp (mapWithInput (unary_range'
    ((fst encUnary (encList encIntBin)).comp (fst _ (encList encIntBin)))) ?_)
  let encQ := encPair (encPair (encPair encUnary (encList encIntBin)) (encList encIntBin)) encUnary
  have ha : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℤ) × ℕ => q.1.1.2.getD q.2 0) encQ encIntBin :=
    (listGetD (encA := encIntBin) 0).comp
      (((snd encUnary (encList encIntBin)).comp
        ((fst (encPair encUnary (encList encIntBin)) (encList encIntBin)).comp
          (fst _ encUnary))).prod (snd _ encUnary))
  have hb : ComputableInPolyTime
      (fun q : ((ℕ × List ℤ) × List ℤ) × ℕ => q.1.2.getD q.2 0) encQ encIntBin :=
    (listGetD (encA := encIntBin) 0).comp
      (((snd (encPair encUnary (encList encIntBin)) (encList encIntBin)).comp
        (fst _ encUnary)).prod (snd _ encUnary))
  exact intBin_mul' ha hb

private theorem signedUnitVec_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => signedUnitVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encIntBin) (encList encIntBin) := by
  simp_rw [signedUnitVec_eq]
  refine mapWithInput (unary_range' ((fst encUnary encUnary).comp (fst _ encIntBin))) ?_
  let encQ := encPair (encPair (encPair encUnary encUnary) encIntBin) encUnary
  have hk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℤ) × ℕ => q.2) encQ encUnary :=
    snd _ encUnary
  have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℤ) × ℕ => q.1.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encIntBin).comp (fst _ encUnary))
  have hs : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℤ) × ℕ => q.1.2) encQ encIntBin :=
    (snd (encPair encUnary encUnary) encIntBin).comp (fst _ encUnary)
  exact (hk.decide_eq' hj).ite_decide hs (const (0 : ℤ))

private theorem lpSeparate_poly :
    ComputableInPolyTime
      (fun p : EllParams × List ℤ => lpSeparate p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encEllParams (encList encIntBin)) (encOption (encList encIntBin)) := by
  let encI := encPair encEllParams (encList encIntBin)
  have hC : ComputableInPolyTime (fun p : EllParams × List ℤ => p.1.1)
      encI LPFeasibility.encSystem :=
    (fst LPFeasibility.encSystem _).comp (fst encEllParams (encList encIntBin))
  have hn : ComputableInPolyTime (fun p : EllParams × List ℤ => p.1.2.1) encI encUnary :=
    (fst encUnary _).comp ((snd LPFeasibility.encSystem _).comp
      (fst encEllParams (encList encIntBin)))
  have hKeps : ComputableInPolyTime (fun p : EllParams × List ℤ => p.1.2.2.1) encI encNat :=
    (fst encNat _).comp ((snd encUnary _).comp ((snd LPFeasibility.encSystem _).comp
      (fst encEllParams (encList encIntBin))))
  have hR : ComputableInPolyTime (fun p : EllParams × List ℤ => p.1.2.2.2.1) encI encNat :=
    (fst encNat encNat).comp ((snd encNat _).comp ((snd encUnary _).comp
      ((snd LPFeasibility.encSystem _).comp (fst encEllParams (encList encIntBin)))))
  have hQ : ComputableInPolyTime (fun p : EllParams × List ℤ => p.1.2.2.2.2) encI encNat :=
    (snd encNat encNat).comp ((snd encNat _).comp ((snd encUnary _).comp
      ((snd LPFeasibility.encSystem _).comp (fst encEllParams (encList encIntBin)))))
  have hz : ComputableInPolyTime (fun p : EllParams × List ℤ => p.2) encI (encList encIntBin) :=
    snd encEllParams (encList encIntBin)
  have hQR : ComputableInPolyTime
      (fun p : EllParams × List ℤ => (p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ)) encI encIntBin :=
    intBin_mul' (intBin_natCast.comp hQ) (intBin_natCast.comp hR)
  have hfindBox : ComputableInPolyTime
      (fun p : EllParams × List ℤ =>
        (List.range p.1.2.1).find? fun j =>
          decide (p.2.getD j 0 > (p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ)) ||
          decide (p.2.getD j 0 < -((p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ))))
      encI (encOption encUnary) := by
    refine findWithInput (unary_range' hn) ?_
    have hz_j : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × ℕ => q.1.2.getD q.2 0)
        (encPair encI encUnary) encIntBin :=
      (listGetD (encA := encIntBin) 0).comp ((hz.comp (fst encI encUnary)).prod (snd encI encUnary))
    have hQR' := hQR.comp (fst encI encUnary)
    exact bool_or' (intBin_lt' hQR' hz_j) (intBin_lt' hz_j (intBin_neg.comp hQR'))
  have hfindRow : ComputableInPolyTime
      (fun p : EllParams × List ℤ =>
        p.1.1.find? fun c =>
          decide ((p.1.2.2.1 : ℤ) * intDot p.1.2.1 c.coeffs p.2 >
            (p.1.2.2.2.2 : ℤ) * ((p.1.2.2.1 : ℤ) * c.bound + 1)))
      encI (encOption encLinearInequality) := by
    refine findWithInput hC ?_
    let encQ := encPair encI encLinearInequality
    have hfst := fst encI encLinearInequality
    have hc := snd encI encLinearInequality
    have hdot : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × LinearInequality =>
          intDot q.1.1.2.1 q.2.coeffs q.1.2) encQ encIntBin :=
      intDot_poly.comp
        (((hn.comp hfst).prod (linIneq_coeffs_poly.comp hc)).prod (hz.comp hfst))
    have hKepsZ : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × LinearInequality => (q.1.1.2.2.1 : ℤ)) encQ encIntBin :=
      intBin_natCast.comp (hKeps.comp hfst)
    have hQZ : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × LinearInequality => (q.1.1.2.2.2.2 : ℤ)) encQ encIntBin :=
      intBin_natCast.comp (hQ.comp hfst)
    have hrhs := intBin_mul' hQZ
      (intBin_add' (intBin_mul' hKepsZ (linIneq_bound_poly.comp hc)) (const (1 : ℤ)))
    exact intBin_lt' hrhs (intBin_mul' hKepsZ hdot)
  let boxBody : (EllParams × List ℤ) → ℕ → Option (List ℤ) := fun p j =>
    some (signedUnitVec p.1.2.1 j
      (if p.2.getD j 0 > (p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ) then 1 else -1))
  have hboxSome : ComputableInPolyTime (fun q : (EllParams × List ℤ) × ℕ => boxBody q.1 q.2)
      (encPair encI encUnary) (encOption (encList encIntBin)) := by
    have hfst := fst encI encUnary
    have hj := snd encI encUnary
    have hz_j : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × ℕ => q.1.2.getD q.2 0)
        (encPair encI encUnary) encIntBin :=
      (listGetD (encA := encIntBin) 0).comp ((hz.comp hfst).prod hj)
    have hsgn : ComputableInPolyTime
        (fun q : (EllParams × List ℤ) × ℕ =>
          if q.1.2.getD q.2 0 > (q.1.1.2.2.2.2 : ℤ) * (q.1.1.2.2.2.1 : ℤ) then (1 : ℤ) else -1)
        (encPair encI encUnary) encIntBin :=
      (intBin_lt' (hQR.comp hfst) hz_j).ite_decide (const (1 : ℤ)) (const (-1 : ℤ))
    exact (optionSome (encList encIntBin)).comp
      (signedUnitVec_poly.comp (((hn.comp hfst).prod hj).prod hsgn))
  let rowBody : (EllParams × List ℤ) → LinearInequality → Option (List ℤ) := fun p c =>
    some ((List.range p.1.2.1).map fun j => c.coeffs.getD j 0)
  have hrowSome : ComputableInPolyTime
      (fun q : (EllParams × List ℤ) × LinearInequality => rowBody q.1 q.2)
      (encPair encI encLinearInequality) (encOption (encList encIntBin)) := by
    have hfst := fst encI encLinearInequality
    have hc := snd encI encLinearInequality
    refine (optionSome (encList encIntBin)).comp (mapWithInput (unary_range' (hn.comp hfst)) ?_)
    exact (listGetD (encA := encIntBin) 0).comp
      ((linIneq_coeffs_poly.comp (hc.comp (fst _ encUnary))).prod (snd _ encUnary))
  have hrowElim := hfindRow.optionElimWithInput (body := rowBody) (const none) hrowSome
  have hcomb := hfindBox.optionElimWithInput (body := boxBody) hrowElim hboxSome
  refine hcomb.of_enc_eq fun p => congrArg (encOption (encList encIntBin)) ?_
  simp_rw [lpSeparate_eq]
  dsimp only [boxBody, rowBody]
  cases (List.range p.1.2.1).find? fun j =>
      decide (p.2.getD j 0 > (p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ)) ||
      decide (p.2.getD j 0 < -((p.1.2.2.2.2 : ℤ) * (p.1.2.2.2.1 : ℤ))) with
  | some j => rfl
  | none =>
    cases p.1.1.find? fun c =>
        decide ((p.1.2.2.1 : ℤ) * intDot p.1.2.1 c.coeffs p.2 >
          (p.1.2.2.2.2 : ℤ) * ((p.1.2.2.1 : ℤ) * c.bound + 1)) with
    | some c => rfl
    | none => rfl

attribute [local irreducible] lpSeparate intDot signedUnitVec intDivPos

private def ellMulVec (n : ℕ) (M : List (List ℤ)) (a : List ℤ) : List ℤ :=
  (List.range n).map fun i =>
    ((List.range n).map fun j => Cslib.rowEntry M i j * a.getD j 0).sum

private theorem ellMulVec_poly :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => ellMulVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary Cslib.encIntTable) (encList encIntBin)) (encList encIntBin) := by
  unfold ellMulVec
  let encP := encPair (encPair encUnary Cslib.encIntTable) (encList encIntBin)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.1.1) encP encUnary :=
    (fst encUnary Cslib.encIntTable).comp (fst _ (encList encIntBin))
  have hM : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.1.2)
      encP Cslib.encIntTable :=
    (snd encUnary Cslib.encIntTable).comp (fst _ (encList encIntBin))
  have ha : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ => p.2)
      encP (encList encIntBin) :=
    snd _ (encList encIntBin)
  refine mapWithInput (unary_range' hn) ?_
  have hqf := fst encP encUnary
  have hi := snd encP encUnary
  refine intBin_sum.comp (mapWithInput (unary_range' (hn.comp hqf)) ?_)
  have hqff := fst (encPair encP encUnary) encUnary
  have hj := snd (encPair encP encUnary) encUnary
  have hent := Cslib.computableInPolyTime_rowEntry (hM.comp (hqf.comp hqff)) (hi.comp hqff) hj
  have haj := (listGetD (encA := encIntBin) 0).comp ((ha.comp (hqf.comp hqff)).prod hj)
  exact intBin_mul' hent haj

private def ellNextMat (n qInt : ℕ) (M : List (List ℤ)) (v : List ℤ) : List (List ℤ) :=
  let numAlpha : ℕ := (4 * n * (n + 1) + 1) * n ^ 2
  let denAlpha : ℕ := 4 * n * (n + 1) * (n ^ 2 - 1)
  let denMat : ℕ := denAlpha * (n + 1) * qInt
  Cslib.tabulateTable n n fun i j =>
    let numer : ℤ := (numAlpha : ℤ) *
      ((((n + 1 : ℕ) * qInt : ℕ) : ℤ) * Cslib.rowEntry M i j - 2 * v.getD i 0 * v.getD j 0)
    intDivPos numer denMat

private theorem ellNextMat_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => ellNextMat p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encNat) (encPair Cslib.encIntTable (encList encIntBin)))
      Cslib.encIntTable := by
  unfold ellNextMat
  let encP := encPair (encPair encUnary encNat) (encPair Cslib.encIntTable (encList encIntBin))
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => p.1.1)
      encP encUnary := (fst encUnary encNat).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => p.1.2)
      encP encNat := (snd encUnary encNat).comp (fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => p.2.1)
      encP Cslib.encIntTable := (fst Cslib.encIntTable (encList encIntBin)).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List ℤ) × List ℤ) => p.2.2)
      encP (encList encIntBin) := (snd Cslib.encIntTable (encList encIntBin)).comp (snd _ _)
  have hn1 := unary_add' hn (const 1)
  have hn2 := (unary_pow 2).comp hn
  have hnumA := unary_mul' (unary_add' (unary_mul' (unary_mul' (const 4) hn) hn1) (const 1)) hn2
  have hdenA := unary_mul' (unary_mul' (unary_mul' (const 4) hn) hn1) (unary_sub' hn2 (const 1))
  have hdenM := binary_mul.comp ((unaryToBinary_poly.comp (unary_mul' hdenA hn1)).prod hq)
  refine Cslib.computableInPolyTime_tabulateTable hn hn ?_
  let encT := encPair (encPair encP encUnary) encUnary
  have hctx : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.ctx) encT encP :=
    (fst encP encUnary).comp (fst _ encUnary)
  have hrow : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.row) encT encUnary :=
    (snd encP encUnary).comp (fst _ encUnary)
  have hcol : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.col) encT encUnary :=
    snd _ encUnary
  have hnaZ := intBin_natCast_unary.comp (hnumA.comp hctx)
  have hn1qZ := intBin_natCast.comp
    (binary_mul.comp ((unaryToBinary_poly.comp (hn1.comp hctx)).prod (hq.comp hctx)))
  have hMij := Cslib.computableInPolyTime_rowEntry (hM.comp hctx) hrow hcol
  have hvi := (listGetD (encA := encIntBin) 0).comp ((hv.comp hctx).prod hrow)
  have hvj := (listGetD (encA := encIntBin) 0).comp ((hv.comp hctx).prod hcol)
  have hnumer := intBin_mul' hnaZ
    (intBin_sub' (intBin_mul' hn1qZ hMij) (intBin_mul' (intBin_mul' (const (2 : ℤ)) hvi) hvj))
  exact intDivPos_poly.comp (hnumer.prod (hdenM.comp hctx))

private def ellNextVec (n Q sInt : ℕ) (z v : List ℤ) : List ℤ :=
  let denCenter : ℕ := (n + 1) * sInt
  (List.range n).map fun i => z.getD i 0 - intDivPos ((Q : ℤ) * v.getD i 0) denCenter

private theorem ellNextVec_poly :
    ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => ellNextVec p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encNat encNat))
        (encPair (encList encIntBin) (encList encIntBin)))
      (encList encIntBin) := by
  unfold ellNextVec
  let encP := encPair (encPair encUnary (encPair encNat encNat))
    (encPair (encList encIntBin) (encList encIntBin))
  have hn : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => p.1.1)
      encP encUnary := (fst encUnary _).comp (fst _ _)
  have hQ : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => p.1.2.1)
      encP encNat := (fst encNat encNat).comp ((snd encUnary _).comp (fst _ _))
  have hs : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => p.1.2.2)
      encP encNat := (snd encNat encNat).comp ((snd encUnary _).comp (fst _ _))
  have hz : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => p.2.1)
      encP (encList encIntBin) := (fst (encList encIntBin) (encList encIntBin)).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × (List ℤ × List ℤ) => p.2.2)
      encP (encList encIntBin) := (snd (encList encIntBin) (encList encIntBin)).comp (snd _ _)
  have hden := binary_mul.comp ((unaryToBinary_poly.comp (unary_add' hn (const 1))).prod hs)
  refine mapWithInput (unary_range' hn) ?_
  have hpf := fst encP encUnary
  have hi := snd encP encUnary
  have hzi := (listGetD (encA := encIntBin) 0).comp ((hz.comp hpf).prod hi)
  have hvi := (listGetD (encA := encIntBin) 0).comp ((hv.comp hpf).prod hi)
  have hQvi := intBin_mul' (intBin_natCast.comp (hQ.comp hpf)) hvi
  exact intBin_sub' hzi (intDivPos_poly.comp (hQvi.prod (hden.comp hpf)))

attribute [local irreducible] ellMulVec ellNextMat ellNextVec

private theorem lpEllipsoidStep_poly :
    ComputableInPolyTime
      (fun p : EllParams × EllState =>
        lpEllipsoidStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encEllParams encEllState) encEllState := by
  let encI := encPair encEllParams encEllState
  have hp : ComputableInPolyTime (fun x : EllParams × EllState => x.1) encI encEllParams :=
    fst encEllParams encEllState
  have hst : ComputableInPolyTime (fun x : EllParams × EllState => x.2) encI encEllState :=
    snd encEllParams encEllState
  have hflag : ComputableInPolyTime (fun x : EllParams × EllState => x.2.1) encI encBool :=
    (fst encBool _).comp hst
  have hM : ComputableInPolyTime (fun x : EllParams × EllState => x.2.2.1) encI Cslib.encIntTable :=
    (fst Cslib.encIntTable (encList encIntBin)).comp ((snd encBool _).comp hst)
  have hz : ComputableInPolyTime (fun x : EllParams × EllState => x.2.2.2)
      encI (encList encIntBin) :=
    (snd Cslib.encIntTable (encList encIntBin)).comp ((snd encBool _).comp hst)
  have hsep : ComputableInPolyTime
      (fun x : EllParams × EllState =>
        lpSeparate x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.2.2)
      encI (encOption (encList encIntBin)) :=
    lpSeparate_poly.comp (hp.prod hz)
  have hnone : ComputableInPolyTime
      (fun x : EllParams × EllState => (true, x.2.2.1, x.2.2.2)) encI encEllState :=
    (const true).prod (hM.prod hz)
  let stepBody : (EllParams × EllState) → List ℤ → EllState := fun x a =>
    let n := x.1.2.1
    let Q := x.1.2.2.2.2
    let M := x.2.2.1
    let z := x.2.2.2
    let v := ellMulVec n M a
    let qInt := (intDot n a v).toNat
    if qInt = 0 then x.2
    else
      let sInt := Nat.sqrt (Q * qInt)
      if sInt = 0 then x.2
      else (false, ellNextMat n qInt M v, ellNextVec n Q sInt z v)
  have hsome : ComputableInPolyTime
      (fun q : (EllParams × EllState) × List ℤ => stepBody q.1 q.2)
      (encPair encI (encList encIntBin)) encEllState := by
    let encQ := encPair encI (encList encIntBin)
    have hx := fst encI (encList encIntBin)
    have ha := snd encI (encList encIntBin)
    have hn : ComputableInPolyTime (fun q : (EllParams × EllState) × List ℤ => q.1.1.2.1)
        encQ encUnary :=
      ((fst encUnary _).comp ((snd LPFeasibility.encSystem _).comp hp)).comp hx
    have hQ : ComputableInPolyTime (fun q : (EllParams × EllState) × List ℤ => q.1.1.2.2.2.2)
        encQ encNat :=
      ((snd encNat encNat).comp ((snd encNat _).comp ((snd encUnary _).comp
        ((snd LPFeasibility.encSystem _).comp hp)))).comp hx
    have hMq := hM.comp hx
    have hzq := hz.comp hx
    have hstq := hst.comp hx
    have hv := ellMulVec_poly.comp ((hn.prod hMq).prod ha)
    have hqInt := intBin_toNat.comp (intDot_poly.comp ((hn.prod ha).prod hv))
    have hsInt := binary_sqrt.comp (binary_mul.comp (hQ.prod hqInt))
    have hM' := ellNextMat_poly.comp ((hn.prod hqInt).prod (hMq.prod hv))
    have hz' := ellNextVec_poly.comp ((hn.prod (hQ.prod hsInt)).prod (hzq.prod hv))
    have hnext := (const (encOut := encBool) false).prod (hM'.prod hz')
    exact (hqInt.decide_eq' (const 0)).ite_decide hstq
      ((hsInt.decide_eq' (const 0)).ite_decide hstq hnext)
  have helse := hsep.optionElimWithInput (body := stepBody) hnone hsome
  have hfull := hflag.ite' hst helse
  refine hfull.of_enc_eq fun x => congrArg encEllState ?_
  simp_rw [lpEllipsoidStep_eq]
  cases x.2.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases lpSeparate x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.2.2 with
  | none => rfl
  | some a =>
    dsimp only [stepBody]
    unfold ellMulVec ellNextMat ellNextVec
    rfl

private theorem lpInitState_poly :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => lpInitState p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encNat)) encEllState := by
  let encI := encPair encUnary (encPair encNat encNat)
  have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encI encUnary :=
    fst encUnary (encPair encNat encNat)
  have hR : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encI encNat :=
    (fst encNat encNat).comp (snd encUnary (encPair encNat encNat))
  have hQ : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encI encNat :=
    (snd encNat encNat).comp (snd encUnary (encPair encNat encNat))
  have hdiag : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => (p.2.2 : ℤ) * ((p.1 : ℤ) * (p.2.1 : ℤ) ^ 2)) encI encIntBin :=
    intBin_mul' (intBin_natCast.comp hQ)
      (intBin_mul' (intBin_natCast_unary.comp hn)
        (intBin_pow' (intBin_natCast.comp hR) (const 2)))
  have hM0 : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) =>
        Cslib.tabulateTable p.1 p.1 fun i j =>
          if i = j then (p.2.2 : ℤ) * ((p.1 : ℤ) * (p.2.1 : ℤ) ^ 2) else 0)
      encI Cslib.encIntTable := by
    refine Cslib.computableInPolyTime_tabulateTable hn hn ?_
    let encT := encPair (encPair encI encUnary) encUnary
    have hctx : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.ctx) encT encI :=
      (fst encI encUnary).comp (fst _ encUnary)
    have hrow : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.row) encT encUnary :=
      (snd encI encUnary).comp (fst _ encUnary)
    have hcol : ComputableInPolyTime (fun t : Cslib.TableIndex _ => t.col) encT encUnary :=
      snd _ encUnary
    exact (hrow.decide_eq' hcol).ite_decide (hdiag.comp hctx) (const (0 : ℤ))
  have hz0 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => List.replicate p.1 (0 : ℤ))
      encI (encList encIntBin) := by
    have hmap : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => (List.range p.1).map fun _ => (0 : ℤ))
        encI (encList encIntBin) :=
      mapWithInput (unary_range' hn) (const (0 : ℤ))
    refine hmap.of_enc_eq fun p => congrArg (encList encIntBin) ?_
    simp [List.map_const']
  exact ((const false).prod (hM0.prod hz0)).of_enc_eq fun p => by rfl

/-! ### 3. Reachable-prefix size bound and `LPFeasibility ∈ P` -/

private theorem length_encIntBin_of_natAbs_le_two_pow {z : ℤ} {e : ℕ}
    (hz : z.natAbs ≤ 2 ^ e) : (encIntBin z).length ≤ e + 2 := by
  rw [length_encIntBin]
  have hlt : z.natAbs < 2 ^ (e + 1) :=
    hz.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e))
  have hsz : z.natAbs.size ≤ e + 1 := Nat.size_le.mpr hlt
  omega

private theorem length_encEllState_le {n b : ℕ} {st : EllState}
    (hsh : Cslib.IsTableShape n n st.2.1) (hz : st.2.2.length = n)
    (hM : ∀ i < n, ∀ j < n, (encIntBin (Cslib.rowEntry st.2.1 i j)).length ≤ b)
    (hze : ∀ i < n, (encIntBin (st.2.2.getD i 0)).length ≤ b) :
    (encEllState st).length ≤
      2 * 1 + (2 * (n * (2 * (n * (2 * b + 1)) + 1)) + n * (2 * b + 1) + 2) + 2 := by
  have htab : (Cslib.encIntTable st.2.1).length ≤ n * (2 * (n * (2 * b + 1)) + 1) := by
    refine (length_encList_le (encList encIntBin) st.2.1 (b := n * (2 * b + 1)) ?_).trans ?_
    · intro row hrow
      have hrl : row.length = n := hsh.2 row hrow
      refine (length_encList_le encIntBin row (b := b) fun x hx => ?_).trans (by rw [hrl])
      obtain ⟨i, j, hi, hj, heq⟩ := Cslib.exists_rowEntry_eq_of_mem hrow hx
      rw [hsh.1] at hi; rw [hrl] at hj; rw [← heq]
      exact hM i hi j hj
    · rw [hsh.1]
  have hvec : (encList encIntBin st.2.2).length ≤ n * (2 * b + 1) := by
    refine (length_encList_le encIntBin st.2.2 (b := b) fun x hx => ?_).trans (by rw [hz])
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h1 := hze i (hz ▸ hi)
    rwa [List.getD_eq_getElem _ _ hi] at h1
  have hpair1 : (encPair Cslib.encIntTable (encList encIntBin) st.2).length ≤
      2 * (n * (2 * (n * (2 * b + 1)) + 1)) + n * (2 * b + 1) + 2 := by
    rw [length_encPair]
    omega
  rw [length_encPair]
  have hbool := length_encBool_eq_one st.1
  omega

private theorem take_range_eq_lp {i n : ℕ} (hi : i ≤ n) :
    (List.range n).take i = List.range i := by
  refine List.ext_getElem (by simp [hi]) fun k hk1 hk2 => by simp

private theorem lpDecideFold_poly :
    ComputableInPolyTime
      (fun C : List LinearInequality =>
        let n := lpMaxCols C
        let S := lpSizeParam C
        let Keps := lpKeps C.length S
        let R := lpRadiusR n S
        let N := lpNumSteps n S
        let Q := lpScaleQ n S
        let steps := if lpZeroRowCheck C && decide (2 ≤ n) then List.range N else []
        (steps.foldl (fun st _ => lpEllipsoidStep C n Keps R Q st) (lpInitState n R Q)).1)
      LPFeasibility.encSystem encBool := by
  have hn := lpMaxCols_poly
  have hS := lpSizeParam_poly
  have hKeps := lpKeps_poly.comp (listLen_sys_poly.prod hS)
  have hR := lpRadiusR_poly.comp (hn.prod hS)
  have hN := lpNumSteps_poly.comp (hn.prod hS)
  have hQ := lpScaleQ_poly.comp (hn.prod hS)
  have hpar : ComputableInPolyTime
      (fun C : List LinearInequality =>
        (C, lpMaxCols C, lpKeps C.length (lpSizeParam C),
          lpRadiusR (lpMaxCols C) (lpSizeParam C), lpScaleQ (lpMaxCols C) (lpSizeParam C)))
      LPFeasibility.encSystem encEllParams :=
    id'.prod (hn.prod (hKeps.prod (hR.prod hQ)))
  have hguard : ComputableInPolyTime
      (fun C : List LinearInequality => lpZeroRowCheck C && decide (2 ≤ lpMaxCols C))
      LPFeasibility.encSystem encBool :=
    bool_and' lpZeroRowCheck_poly (unary_le.comp ((const 2).prod hn))
  have hsteps : ComputableInPolyTime
      (fun C : List LinearInequality =>
        if lpZeroRowCheck C && decide (2 ≤ lpMaxCols C)
        then List.range (lpNumSteps (lpMaxCols C) (lpSizeParam C)) else [])
      LPFeasibility.encSystem (encList encUnary) :=
    hguard.ite' (unary_range' hN) (const [])
  have hinit : ComputableInPolyTime
      (fun C : List LinearInequality =>
        lpInitState (lpMaxCols C) (lpRadiusR (lpMaxCols C) (lpSizeParam C))
          (lpScaleQ (lpMaxCols C) (lpSizeParam C)))
      LPFeasibility.encSystem encEllState :=
    lpInitState_poly.comp (hn.prod (hR.prod hQ))
  have hstep : ComputableInPolyTime
      (fun q : (EllParams × EllState) × ℕ =>
        lpEllipsoidStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2)
      (encPair (encPair encEllParams encEllState) encUnary) encEllState :=
    lpEllipsoidStep_poly.comp (fst (encPair encEllParams encEllState) encUnary)
  have hInit_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => (encEllState (lpInitState (lpMaxCols C) (lpRadiusR (lpMaxCols C) (lpSizeParam C))
        (lpScaleQ (lpMaxCols C) (lpSizeParam C)))).length) :=
    hinit.polyBounded_length
  have hS_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length) lpSizeParam := by
    convert hS.polyBounded_length using 1
    funext C
    simp [encUnary_apply]
  let Bstep : List LinearInequality → ℕ := fun C =>
    let S := lpSizeParam C
    let E := lpExpE S
    let N := lpNumSteps S S
    let p := lpPrecP S S
    let b := p + 2 * N + 3 * S + 2 * E + 12
    2 * 1 + (2 * (S * (2 * (S * (2 * b + 1)) + 1)) + S * (2 * b + 1) + 2) + 2
  have hBstep_poly : PolyBounded (fun C => (LPFeasibility.encSystem C).length) Bstep := by
    have hE_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
        (fun C => lpExpE (lpSizeParam C)) := by
      have heq : (fun C => lpExpE (lpSizeParam C)) =
          fun C => (3 * lpSizeParam C + 3) * (6 * lpSizeParam C) := by
        funext C; exact lpExpE_eq _
      rw [heq]
      exact (((PolyBounded.const 3).mul hS_pb).add (.const 3)).mul ((PolyBounded.const 6).mul hS_pb)
    have hN_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
        (fun C => lpNumSteps (lpSizeParam C) (lpSizeParam C)) := by
      have heq : (fun C => lpNumSteps (lpSizeParam C) (lpSizeParam C)) =
          fun C => 20 * lpSizeParam C * (lpSizeParam C + 1) *
            (lpExpE (lpSizeParam C) + 3 * lpSizeParam C + 10) := by
        funext C; exact lpNumSteps_eq _ _
      rw [heq]
      exact (((PolyBounded.const 20).mul hS_pb).mul (hS_pb.add (.const 1))).mul
        ((hE_pb.add ((PolyBounded.const 3).mul hS_pb)).add (.const 10))
    have hp_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
        (fun C => lpPrecP (lpSizeParam C) (lpSizeParam C)) := by
      have heq : (fun C => lpPrecP (lpSizeParam C) (lpSizeParam C)) =
          fun C => 6 * lpNumSteps (lpSizeParam C) (lpSizeParam C) +
            8 * lpExpE (lpSizeParam C) + 20 * lpSizeParam C + 40 := by
        funext C; exact lpPrecP_eq _ _
      rw [heq]
      exact ((((PolyBounded.const 6).mul hN_pb).add ((PolyBounded.const 8).mul hE_pb)).add
        ((PolyBounded.const 20).mul hS_pb)).add (.const 40)
    have hb_pb : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
        (fun C => lpPrecP (lpSizeParam C) (lpSizeParam C) +
          2 * lpNumSteps (lpSizeParam C) (lpSizeParam C) +
          3 * lpSizeParam C + 2 * lpExpE (lpSizeParam C) + 12) :=
      (((hp_pb.add ((PolyBounded.const 2).mul hN_pb)).add
        ((PolyBounded.const 3).mul hS_pb)).add ((PolyBounded.const 2).mul hE_pb)).add (.const 12)
    have h2b1 := ((PolyBounded.const 2).mul hb_pb).add (.const 1)
    have hS2b1 := hS_pb.mul h2b1
    have hinner := hS_pb.mul (((PolyBounded.const 2).mul hS2b1).add (.const 1))
    exact ((PolyBounded.const (2 * 1)).add
      ((((PolyBounded.const 2).mul hinner).add hS2b1).add (.const 2))).add (.const 2)
  have hB_poly := hInit_pb.add hBstep_poly
  have hfold := foldlWith (encP := encEllParams) (encA := encUnary) (encB := encEllState)
    (step := fun p st _ => lpEllipsoidStep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 st)
    hpar hsteps hinit hstep hB_poly ?_
  · exact (fst encBool _).comp hfold
  · intro C i hi
    by_cases hg : (lpZeroRowCheck C && decide (2 ≤ lpMaxCols C)) = true
    · simp only [hg, ↓reduceIte] at hi ⊢
      rw [List.length_range] at hi
      rw [take_range_eq_lp hi]
      have hzero : lpZeroRowCheck C = true := (Bool.and_eq_true _ _).mp hg |>.1
      have hn2 : 2 ≤ lpMaxCols C := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hg).2
      have hinv := lpEllipsoid_inv_fold hzero hn2 i hi
      obtain ⟨hsh, hzlen, _, _, _, hM_ent, hz_ent, _, _⟩ := hinv
      set n := lpMaxCols C
      set S := lpSizeParam C
      set E := lpExpE S
      set N := lpNumSteps n S
      set p := lpPrecP n S
      set Q := lpScaleQ n S
      set R := lpRadiusR n S
      have hnS : n ≤ S := by dsimp only [S]; rw [lpSizeParam_eq]; omega
      have hN_le : N ≤ lpNumSteps S S := by
        dsimp only [N]; rw [lpNumSteps_eq, lpNumSteps_eq]; gcongr
      have hp_le : p ≤ lpPrecP S S := by dsimp only [p]; rw [lpPrecP_eq, lpPrecP_eq]; gcongr
      let b : ℕ := lpPrecP S S + 2 * lpNumSteps S S + 3 * S + 2 * E + 12
      have hR_le : R ≤ 2 ^ (S + 1 + E) := by
        dsimp only [R]; rw [lpRadiusR_eq, lpBoundM_eq]
        rw [pow_add]
        have hn1 : n + 1 ≤ 2 ^ (S + 1) := (by omega : n + 1 ≤ S + 1).trans Nat.lt_two_pow_self.le
        exact Nat.mul_le_mul_right _ hn1
      have hM_len : ∀ r < n, ∀ c < n,
          (encIntBin (Cslib.rowEntry
            ((List.range i).foldl (fun st _ => lpEllipsoidStep C n (lpKeps C.length S) R Q st)
              (lpInitState n R Q)).2.1 r c)).length ≤ b := by
        intro r hr c hc
        have h1 := hM_ent r hr c hc
        have h2 : Q * 2 ^ i * n * R ^ 2 ≤ 2 ^ (p + N + 3 * S + 2 * E + 2) := by
          have hQeq : Q = 2 ^ p := by exact lpScaleQ_eq _ _
          have hn2p : n ≤ 2 ^ S := hnS.trans Nat.lt_two_pow_self.le
          have hi2p : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hi
          have hR2 : R ^ 2 ≤ (2 ^ (S + 1 + E)) ^ 2 := Nat.pow_le_pow_left hR_le 2
          calc Q * 2 ^ i * n * R ^ 2
              ≤ 2 ^ p * 2 ^ N * 2 ^ S * (2 ^ (S + 1 + E)) ^ 2 := by rw [hQeq]; gcongr
            _ = 2 ^ (p + N + 3 * S + 2 * E + 2) := by
                rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h3 : 2 ^ (p + N + 3 * S + 2 * E + 2) ≤ 2 ^ (b - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 := length_encIntBin_of_natAbs_le_two_pow (h1.trans (h2.trans h3))
        omega
      have hz_len : ∀ r < n,
          (encIntBin (((List.range i).foldl
            (fun st _ => lpEllipsoidStep C n (lpKeps C.length S) R Q st)
            (lpInitState n R Q)).2.2.getD r 0)).length ≤ b := by
        intro r hr
        have h1 := hz_ent r hr
        have h2 : Q * i * (2 ^ i * n * R + 1) ≤ 2 ^ (p + 2 * N + 3 * S + E + 4) := by
          have hQeq : Q = 2 ^ p := by exact lpScaleQ_eq _ _
          have hi_pow : i ≤ 2 ^ N := hi.trans Nat.lt_two_pow_self.le
          have hi2p : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hi
          have hn2p : n ≤ 2 ^ S := hnS.trans Nat.lt_two_pow_self.le
          have hterm : 2 ^ i * n * R + 1 ≤ 2 ^ (N + 2 * S + E + 2) := by
            have hprod : 2 ^ i * n * R ≤ 2 ^ (N + 2 * S + E + 1) := by
              calc 2 ^ i * n * R ≤ 2 ^ N * 2 ^ S * 2 ^ (S + 1 + E) := by gcongr
                _ = 2 ^ (N + 2 * S + E + 1) := by rw [← pow_add, ← pow_add]; congr 1; omega
            have hpos : 1 ≤ 2 ^ (N + 2 * S + E + 1) := Nat.one_le_two_pow
            calc 2 ^ i * n * R + 1 ≤ 2 ^ (N + 2 * S + E + 1) + 2 ^ (N + 2 * S + E + 1) := by omega
              _ = 2 ^ (N + 2 * S + E + 2) := by
                  rw [show N + 2 * S + E + 2 = (N + 2 * S + E + 1) + 1 by omega, pow_succ]; omega
          calc Q * i * (2 ^ i * n * R + 1)
              ≤ 2 ^ p * 2 ^ N * 2 ^ (N + 2 * S + E + 2) := by rw [hQeq]; gcongr
            _ = 2 ^ (p + 2 * N + 2 * S + E + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (p + 2 * N + 3 * S + E + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (p + 2 * N + 3 * S + E + 4) ≤ 2 ^ (b - 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 := length_encIntBin_of_natAbs_le_two_pow (h1.trans (h2.trans h3))
        omega
      have hst_len := length_encEllState_le hsh hzlen hM_len hz_len
      have hmono : 2 * 1 + (2 * (n * (2 * (n * (2 * b + 1)) + 1)) + n * (2 * b + 1) + 2) + 2 ≤
          Bstep C := by
        dsimp only [Bstep]; gcongr
      exact (hst_len.trans hmono).trans (Nat.le_add_left _ _)
    · simp only [Bool.not_eq_true] at hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte, List.take_nil, List.foldl_nil]
      exact Nat.le_add_right _ _

/-- `lpDecide` is computable in polynomial time on a multi-tape Turing machine. -/
theorem lpDecide_computableInPolyTime :
    ComputableInPolyTime lpDecide LPFeasibility.encSystem encBool := by
  have hzero := lpZeroRowCheck_poly
  have hn := lpMaxCols_poly
  have hdim1 := lpSolveDim1_poly
  have hfold := lpDecideFold_poly
  have hcomb : ComputableInPolyTime
      (fun C : List LinearInequality =>
        if !lpZeroRowCheck C then false
        else if decide (lpMaxCols C = 0) then true
        else if decide (lpMaxCols C = 1) then lpSolveDim1 C
        else
          let n := lpMaxCols C
          let S := lpSizeParam C
          let Keps := lpKeps C.length S
          let R := lpRadiusR n S
          let N := lpNumSteps n S
          let Q := lpScaleQ n S
          let steps := if lpZeroRowCheck C && decide (2 ≤ n) then List.range N else []
          (steps.foldl (fun st _ => lpEllipsoidStep C n Keps R Q st) (lpInitState n R Q)).1)
      LPFeasibility.encSystem encBool :=
    (bool_not.comp hzero).ite' (const false)
      ((hn.decide_eq' (const 0)).ite' (const true)
        ((hn.decide_eq' (const 1)).ite' hdim1 hfold))
  refine hcomb.of_enc_eq fun C => congrArg encBool ?_
  simp_rw [lpDecide_eq]
  by_cases hz : lpZeroRowCheck C = true
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : lpMaxCols C = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true]
      by_cases h1 : lpMaxCols C = 1
      · simp [h1]
      · have h2 : 2 ≤ lpMaxCols C := by omega
        simp [h1, h2]
  · simp only [Bool.not_eq_true] at hz
    simp [hz]

/-- **Khachiyan's Theorem (1979): Rational linear programming feasibility is in `P`.** -/
theorem lpFeasibility_mem_P :
    Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem :=
  ⟨lpDecide, lpDecide_computableInPolyTime, fun C => (lpDecide_eq_true_iff C).symm⟩

end Papers.arxiv_2109_03025

end
