module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2112_03605.EllipsoidAlg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Khachiyan's Ellipsoid Algorithm in `P` and Pointed-LP Witness Extraction

Certifies multi-tape polynomial-time computability of `lpFeasible` from
`Papers.arxiv_2112_03605.EllipsoidAlg`, proving `LPFeasibility ∈ P LPFeasibility.encSystem`,
and builds a polynomial-time exact rational witness finder `pointedLPWitness` for nonnegative
linear inequality systems `A x ≤ b, x ≥ 0` via greedy active-constraint identification and
`Cslib.LinearAlgebra.ratSolve`.

## Main definitions

* `Papers.arxiv_2112_03605.EllipsoidLP.pointedLPWitness`: polynomial-time exact rational witness
  finder for nonnegative systems `A x ≤ b, x ≥ 0`.

## Main results

* `Papers.arxiv_2112_03605.EllipsoidLP.computableInPolyTime_lpFeasible`: `lpFeasible` runs in
  polynomial time.
* `Papers.arxiv_2112_03605.EllipsoidLP.LPFeasibility_mem_P`:
  `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem`.
* `Papers.arxiv_2112_03605.EllipsoidLP.pointedLPWitness_spec` and
  `Papers.arxiv_2112_03605.EllipsoidLP.computableInPolyTime_pointedLPWitness`: correctness and
  polynomial-time computability of exact rational witness extraction.
-/

public section

namespace Papers.arxiv_2112_03605

namespace EllipsoidLP

open Cslib Cslib.Complexity Cslib.LinearAlgebra Matrix Finset
open Turing.MultiTapeTM ComputableInPolyTime Mathlib.Tactic.Matrix
open EllipsoidGeom

/-! ### Polynomial-time computability of `lpFeasible` -/

private lemma poly_listMaxNat :
    ComputableInPolyTime listMaxNat (encList encUnary) encUnary := by
  have hspec := foldl_spec (encIn := encList encUnary) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (list := id) (init := fun _ => 0) (step := fun a b => max a b)
    id' (const 0) unary_max
    (invariant := fun l _ acc => acc ≤ (encList encUnary l).length)
    (fun _ => Nat.zero_le _)
    (fun l consumed acc v hpre hacc => max_le hacc (by
      have hv := length_le_encList_of_mem encUnary
        (hpre.subset (show v ∈ consumed ++ [v] by simp))
      simpa only [encUnary_apply, List.length_replicate, id_eq] using hv))
    (size := fun l => (encList encUnary l).length) .self
    (fun l _ acc _ hacc => by simpa only [encUnary_apply, List.length_replicate] using hacc)
  exact hspec.1.of_enc_eq fun _ => rfl

private lemma poly_isZeroRow :
    ComputableInPolyTime isZeroRow encLinearInequality encBool := by
  have h1 : ComputableInPolyTime (fun c : LinearInequality => c.coeffs)
      encLinearInequality (encList encIntBin) := by fun_prop
  exact (allWithInput h1 (intBin_isZero.comp (snd encLinearInequality encIntBin))).of_enc_eq
    fun _ => rfl

private lemma poly_hasBadZeroRow :
    ComputableInPolyTime hasBadZeroRow LPFeasibility.encSystem encBool := by
  have h1 : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality =>
      isZeroRow p.2) (encPair LPFeasibility.encSystem encLinearInequality) encBool :=
    poly_isZeroRow.comp (snd _ _)
  have h2 : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality =>
      decide (p.2.bound < 0)) (encPair LPFeasibility.encSystem encLinearInequality) encBool := by
    have hb : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality => p.2.bound)
        (encPair LPFeasibility.encSystem encLinearInequality) encIntBin := by fun_prop
    exact intBin_lt' hb (const 0)
  exact (anyWithInput id' (bool_and.comp (h1.prod h2))).of_enc_eq fun _ => rfl

private lemma poly_nonZeroRows :
    ComputableInPolyTime nonZeroRows LPFeasibility.encSystem LPFeasibility.encSystem :=
  (filterWithInput id' (bool_not.comp (poly_isZeroRow.comp (snd _ _)))).of_enc_eq fun _ => rfl

private lemma poly_maxWidth :
    ComputableInPolyTime maxWidth LPFeasibility.encSystem encUnary := by
  have hc : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality => p.2.coeffs)
      (encPair LPFeasibility.encSystem encLinearInequality) (encList encIntBin) := by fun_prop
  exact (poly_listMaxNat.comp
    (mapWithInput id' ((length (enc := encIntBin)).comp hc))).of_enc_eq fun _ => rfl

private lemma poly_maxBits :
    ComputableInPolyTime maxBits LPFeasibility.encSystem encUnary := by
  have hb : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality =>
      p.2.bound.natAbs.size) (encPair LPFeasibility.encSystem encLinearInequality) encUnary :=
    binary_size.comp (intBin_natAbs.comp (by fun_prop))
  have hc : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality =>
      listMaxNat (p.2.coeffs.map fun z => z.natAbs.size))
      (encPair LPFeasibility.encSystem encLinearInequality) encUnary :=
    poly_listMaxNat.comp (mapWithInput (by fun_prop)
      (binary_size.comp (intBin_natAbs.comp (snd _ _))))
  exact (poly_listMaxNat.comp (mapWithInput id' (unary_max.comp (hb.prod hc)))).of_enc_eq
    fun _ => rfl

private lemma poly_sizeParam :
    ComputableInPolyTime sizeParam LPFeasibility.encSystem encUnary := by
  have hl : ComputableInPolyTime List.length LPFeasibility.encSystem encUnary :=
    length (enc := encLinearInequality)
  have h1 := unary_add.comp (hl.prod poly_maxWidth)
  have h2 := unary_add.comp (h1.prod poly_maxBits)
  exact (unary_add.comp (h2.prod (const 1))).of_enc_eq fun _ => rfl

private lemma poly_expE : ComputableInPolyTime expE encUnary encUnary :=
  ((by fun_prop : ComputableInPolyTime (fun S => (3 * S +
    3) * (6 * S)) encUnary encUnary)).of_enc_eq
    fun _ => rfl

private lemma poly_expQ : ComputableInPolyTime expQ encUnary encUnary :=
  (unary_add.comp ((unary_add.comp (poly_expE.prod id')).prod (const 2))).of_enc_eq fun _ => rfl

private lemma poly_expR : ComputableInPolyTime expR encUnary encUnary :=
  (unary_add.comp ((unary_add.comp (poly_expE.prod id')).prod (const 1))).of_enc_eq fun _ => rfl

private lemma poly_numSteps :
    ComputableInPolyTime (fun p : ℕ × ℕ => numSteps p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have he : ComputableInPolyTime (fun p : ℕ × ℕ => expE p.2)
      (encPair encUnary encUnary) encUnary :=
    poly_expE.comp (snd _ _)
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => 4 * p.1 * (p.1 + 1) * (2 * expE p.2 + 4 * p.2 + 3) + 1)
      (encPair encUnary encUnary) encUnary := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

private lemma poly_expH :
    ComputableInPolyTime (fun p : ℕ × ℕ => expH p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h1 := poly_numSteps
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => numSteps p.1 p.2 + 2 * p.2 + 4)
      (encPair encUnary encUnary) encUnary := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

private lemma poly_expT :
    ComputableInPolyTime (fun p : ℕ × ℕ => expT p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hE : ComputableInPolyTime (fun p : ℕ × ℕ => expE p.2)
      (encPair encUnary encUnary) encUnary :=
    poly_expE.comp (snd _ _)
  have hN := poly_numSteps
  have hH := poly_expH
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => expE p.2 + p.2 + numSteps p.1 p.2 + 2 * expH p.1 p.2 + 4)
      (encPair encUnary encUnary) encUnary := by
    fun_prop
  exact h.of_enc_eq fun _ => rfl

private lemma poly_intDivNat :
    ComputableInPolyTime (fun p : ℤ × ℕ => intDivNat p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have h := intBin_signMagnitude'
    (intBin_isNeg.comp (fst encIntBin encNat))
    (binary_div' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat))
  refine h.of_enc_eq fun p => congrArg encIntBin ?_
  simp only [intDivNat, Function.comp_apply, decide_eq_true_eq]

private lemma poly_makeParamOf :
    ComputableInPolyTime makeParamOf LPFeasibility.encSystem encEllipsoidParam := by
  have hn := poly_maxWidth
  have hS := poly_sizeParam
  have hE := poly_expE.comp hS
  have hq := poly_expQ.comp hS
  have hh := poly_expH.comp (hn.prod hS)
  have ht := poly_expT.comp (hn.prod hS)
  have h2h : ComputableInPolyTime (fun C' => 2 * expH (maxWidth C') (sizeParam C'))
      LPFeasibility.encSystem encUnary :=
    unary_mul.comp ((const 2).prod hh)
  have hp2 : ComputableInPolyTime
      (fun C' => ((2 ^ (2 * expH (maxWidth C') (sizeParam C')) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp h2h)
  have hpq : ComputableInPolyTime (fun C' =>
      ((2 ^ (2 * expH (maxWidth C') (sizeParam C') - expQ (sizeParam C')) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp (unary_sub.comp (h2h.prod hq)))
  have h2E1 : ComputableInPolyTime (fun C' => ((2 ^ expE (sizeParam C') + 1 : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_add' (binary_two_pow.comp hE) (const 1))
  have hbox := intBin_mul' h2E1 hp2
  have hht : ComputableInPolyTime (fun C' =>
      ((2 ^ (expH (maxWidth C') (sizeParam C') + expT (maxWidth C') (sizeParam C')) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp (unary_add.comp (hh.prod ht)))
  have h2t : ComputableInPolyTime (fun C' => 2 ^ (2 * expT (maxWidth C') (sizeParam C')))
      LPFeasibility.encSystem encNat :=
    binary_two_pow.comp (unary_mul.comp ((const 2).prod ht))
  exact (encEllipsoidParam_mk_polyTime id' hn hp2 hpq hbox hht h2t).of_enc_eq fun _ => rfl

private lemma poly_initDiagOf :
    ComputableInPolyTime initDiagOf LPFeasibility.encSystem encIntBin := by
  have hn := poly_maxWidth
  have hS := poly_sizeParam
  have hR := poly_expR.comp hS
  have hh := poly_expH.comp (hn.prod hS)
  have hexp := unary_add.comp
    ((unary_mul.comp ((const 2).prod hR)).prod (unary_mul.comp ((const 2).prod hh)))
  exact (intBin_natCast.comp (binary_two_pow.comp hexp)).of_enc_eq fun _ => rfl

private lemma poly_initStateOf :
    ComputableInPolyTime initStateOf LPFeasibility.encSystem encEllipsoidState := by
  have hn := poly_maxWidth
  have hcen : ComputableInPolyTime (fun C' => List.replicate (maxWidth C') (0 : ℤ))
      LPFeasibility.encSystem (encList encIntBin) :=
    replicate hn (const 0)
  have hshp : ComputableInPolyTime (fun C' =>
      tabulateTable (maxWidth C') (maxWidth C') fun i j =>
        if i == j then initDiagOf C' else 0) LPFeasibility.encSystem encIntTable := by
    refine computableInPolyTime_tabulateTable hn hn ?_
    have hcond : ComputableInPolyTime (fun p : TableIndex (List LinearInequality) => p.row == p.col)
        (encPair (encPair LPFeasibility.encSystem encUnary) encUnary) encBool :=
      unary_beq ((snd _ _).comp (fst _ _)) (snd _ _)
    exact hcond.ite' (poly_initDiagOf.comp ((fst _ _).comp (fst _ _))) (const 0)
  exact (encEllipsoidState_mk_polyTime (const false) hcen hshp).of_enc_eq fun _ => rfl

private lemma poly_findSeparator :
    ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => findSeparator p.1 p.2)
      (encPair encEllipsoidParam (encList encIntBin)) (encOption (encList encIntBin)) := by
  set E := encPair encEllipsoidParam (encList encIntBin)
  have hrows : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.1.rows)
      E LPFeasibility.encSystem := encEllipsoidParam_rows_polyTime (fst _ _)
  have hn : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.1.n)
      E encUnary := encEllipsoidParam_n_polyTime (fst _ _)
  have hp2 : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.1.p2)
      E encIntBin := encEllipsoidParam_p2_polyTime (fst _ _)
  have hpq : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.1.pq)
      E encIntBin := encEllipsoidParam_pq_polyTime (fst _ _)
  have hbox : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.1.boxLim)
      E encIntBin := encEllipsoidParam_boxLim_polyTime (fst _ _)
  have hcen : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ => p.2)
      E (encList encIntBin) := snd _ _
  have hbadRow : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ =>
      p.1.rows.find? fun c =>
        decide (p.1.p2 * c.bound + p.1.pq < ListMatrix.dotProduct p.1.n c.coeffs p.2))
      E (encOption encLinearInequality) := by
    refine findWithInput hrows ?_
    have hcoeffs : ComputableInPolyTime (fun q : (EllipsoidParam × List ℤ) × LinearInequality =>
        q.2.coeffs) (encPair E encLinearInequality) (encList encIntBin) := by fun_prop
    have hdp := listDotProduct.comp ((hn.comp (fst _ _)).prod (hcoeffs.prod (hcen.comp (fst _ _))))
    have hb : ComputableInPolyTime (fun q : (EllipsoidParam × List ℤ) × LinearInequality =>
        q.2.bound) (encPair E encLinearInequality) encIntBin := by fun_prop
    have hlhs := intBin_add' (intBin_mul' (hp2.comp (fst _ _)) hb) (hpq.comp (fst _ _))
    exact intBin_lt' hlhs hdp
  have hbadHi : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ =>
      (List.range p.1.n).find? fun j => decide (p.1.boxLim < p.2.getD j 0))
      E (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    have hget := (listGetD (encA := encIntBin) 0).comp ((hcen.comp (fst _ _)).prod (snd _ _))
    exact intBin_lt' (hbox.comp (fst _ _)) hget
  have hbadLo : ComputableInPolyTime (fun p : EllipsoidParam × List ℤ =>
      (List.range p.1.n).find? fun j => decide (p.2.getD j 0 < -p.1.boxLim))
      E (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    have hget := (listGetD (encA := encIntBin) 0).comp ((hcen.comp (fst _ _)).prod (snd _ _))
    exact intBin_lt' hget (intBin_neg.comp (hbox.comp (fst _ _)))
  have hbodyLo : ComputableInPolyTime (fun q : (EllipsoidParam × List ℤ) × ℕ =>
      some ((List.range q.1.1.n).map fun k => if k == q.2 then (-1 : ℤ) else 0))
      (encPair E encUnary) (encOption (encList encIntBin)) := by
    refine (optionSome (encList encIntBin)).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    exact (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).ite' (const (-1)) (const 0)
  have hbodyHi : ComputableInPolyTime (fun q : (EllipsoidParam × List ℤ) × ℕ =>
      some ((List.range q.1.1.n).map fun k => if k == q.2 then (1 : ℤ) else 0))
      (encPair E encUnary) (encOption (encList encIntBin)) := by
    refine (optionSome (encList encIntBin)).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    exact (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).ite' (const 1) (const 0)
  have hbodyRow : ComputableInPolyTime (fun q : (EllipsoidParam × List ℤ) × LinearInequality =>
      some ((List.range q.1.1.n).map fun j => q.2.coeffs.getD j 0))
      (encPair E encLinearInequality) (encOption (encList encIntBin)) := by
    refine (optionSome (encList encIntBin)).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    have hc : ComputableInPolyTime
        (fun r : ((EllipsoidParam × List ℤ) × LinearInequality) × ℕ => r.1.2.coeffs)
        (encPair (encPair E encLinearInequality) encUnary) (encList encIntBin) := by
      fun_prop
    exact (listGetD (encA := encIntBin) 0).comp (hc.prod (snd _ _))
  exact (optionElimWithInput hbadRow
    (optionElimWithInput hbadHi
      (optionElimWithInput hbadLo (const none) hbodyLo)
      hbodyHi)
    hbodyRow).of_enc_eq fun _ => rfl

private def ellipsoidCutUpdate (p : (EllipsoidParam × EllipsoidState) × List ℤ) :
    EllipsoidState :=
  let par := p.1.1
  let st := p.1.2
  let a := p.2
  let u : List ℤ := (List.range par.n).map fun i =>
    ListMatrix.dotProduct par.n (st.shape.getD i []) a
  let s : ℤ := ListMatrix.dotProduct par.n a u
  if decide (s ≤ 0) then st
  else
    let r_s : ℕ := Nat.sqrt (s.toNat * par.shift2T)
    let newCenter : List ℤ := (List.range par.n).map fun i =>
      st.center.getD i 0 - intDivNat (u.getD i 0 * par.shiftHT) ((par.n + 1) * r_s)
    let newShape : List (List ℤ) :=
      if decide (par.n ≤ 1) then
        tabulateTable par.n par.n fun i j => intDivNat (19 * rowEntry st.shape i j) 64
      else
        let nZ : ℤ := (par.n : ℤ)
        let factor : ℤ := (8 * nZ * (nZ + 1) + 3) * (nZ * nZ)
        let den : ℕ := 8 * par.n * (par.n + 1) * (par.n * par.n - 1) * (par.n + 1) * s.toNat
        tabulateTable par.n par.n fun i j =>
          intDivNat
            (factor * ((nZ + 1) * s * rowEntry st.shape i j - 2 * u.getD i 0 * u.getD j 0))
            den
    ⟨false, newCenter, newShape⟩

private lemma poly_ellipsoidCutUpdate :
    ComputableInPolyTime ellipsoidCutUpdate
      (encPair (encPair encEllipsoidParam encEllipsoidState) (encList encIntBin))
      encEllipsoidState := by
  unfold ellipsoidCutUpdate
  set E := encPair encEllipsoidParam encEllipsoidState
  set E2 := encPair E (encList encIntBin)
  have hpar2 : ComputableInPolyTime
      (fun q : (EllipsoidParam × EllipsoidState) × List ℤ => q.1.1)
      E2 encEllipsoidParam := (fst _ _).comp (fst _ _)
  have hst2 : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ => q.1.2)
      E2 encEllipsoidState := (snd _ _).comp (fst _ _)
  have hn2 := encEllipsoidParam_n_polyTime hpar2
  have hHT2 := encEllipsoidParam_shiftHT_polyTime hpar2
  have h2T2 := encEllipsoidParam_shift2T_polyTime hpar2
  have hcen2 := encEllipsoidState_center_polyTime hst2
  have hshp2 := encEllipsoidState_shape_polyTime hst2
  have ha2 : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ => q.2)
      E2 (encList encIntBin) := snd _ _
  have hu : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      (List.range q.1.1.n).map fun i => ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2)
      E2 (encList encIntBin) := by
    refine mapWithInput (range.comp hn2) ?_
    have hrowi := (listGetD (encA := encList encIntBin) []).comp
      ((hshp2.comp (fst _ _)).prod (snd _ _))
    exact listDotProduct.comp ((hn2.comp (fst _ _)).prod (hrowi.prod (ha2.comp (fst _ _))))
  have hs : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      ListMatrix.dotProduct q.1.1.n q.2
        ((List.range q.1.1.n).map fun i =>
          ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2))
      E2 encIntBin :=
    listDotProduct.comp (hn2.prod (ha2.prod hu))
  have hs_le0 := intBin_le' hs (const 0)
  refine hs_le0.ite' hst2 ?_
  have hsNat : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      (ListMatrix.dotProduct q.1.1.n q.2
        ((List.range q.1.1.n).map fun i =>
          ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2)).toNat)
      E2 encNat :=
    intBin_toNat.comp hs
  have hrs : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      Nat.sqrt ((ListMatrix.dotProduct q.1.1.n q.2
        ((List.range q.1.1.n).map fun i =>
          ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2)).toNat * q.1.1.shift2T))
      E2 encNat :=
    binary_sqrt' (binary_mul' hsNat h2T2)
  have hnBin : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      q.1.1.n) E2 encNat :=
    unary_to_binary.comp hn2
  have hnewCen : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      let u := (List.range q.1.1.n).map fun i =>
        ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2
      let s := ListMatrix.dotProduct q.1.1.n q.2 u
      let r_s := Nat.sqrt (s.toNat * q.1.1.shift2T)
      (List.range q.1.1.n).map fun i =>
        q.1.2.center.getD i 0 - intDivNat (u.getD i 0 * q.1.1.shiftHT) ((q.1.1.n + 1) * r_s))
      E2 (encList encIntBin) := by
    refine mapWithInput (range.comp hn2) ?_
    have hci : ComputableInPolyTime
        (fun p : ((EllipsoidParam × EllipsoidState) × List ℤ) × ℕ =>
          p.1.1.2.center.getD p.2 0)
        (encPair E2 encUnary) encIntBin :=
      (listGetD (encA := encIntBin) 0).comp
        ((hcen2.comp (fst E2 encUnary)).prod (snd E2 encUnary))
    have hui : ComputableInPolyTime
        (fun p : ((EllipsoidParam × EllipsoidState) × List ℤ) × ℕ =>
          ((List.range p.1.1.1.n).map fun i =>
            ListMatrix.dotProduct p.1.1.1.n (p.1.1.2.shape.getD i []) p.1.2).getD p.2 0)
        (encPair E2 encUnary) encIntBin :=
      (listGetD (encA := encIntBin) 0).comp
        ((hu.comp (fst E2 encUnary)).prod (snd E2 encUnary))
    have hHTp : ComputableInPolyTime
        (fun p : ((EllipsoidParam × EllipsoidState) × List ℤ) × ℕ => p.1.1.1.shiftHT)
        (encPair E2 encUnary) encIntBin :=
      hHT2.comp (fst E2 encUnary)
    have hden : ComputableInPolyTime
        (fun p : ((EllipsoidParam × EllipsoidState) × List ℤ) × ℕ =>
          (p.1.1.1.n + 1) * Nat.sqrt ((ListMatrix.dotProduct p.1.1.1.n p.1.2
            ((List.range p.1.1.1.n).map fun i =>
              ListMatrix.dotProduct p.1.1.1.n (p.1.1.2.shape.getD i []) p.1.2)).toNat *
            p.1.1.1.shift2T))
        (encPair E2 encUnary) encNat :=
      binary_mul' (binary_add' (hnBin.comp (fst E2 encUnary)) (const 1))
        (hrs.comp (fst E2 encUnary))
    have hquot : ComputableInPolyTime
        (fun p : ((EllipsoidParam × EllipsoidState) × List ℤ) × ℕ =>
          intDivNat ((((List.range p.1.1.1.n).map fun i =>
            ListMatrix.dotProduct p.1.1.1.n (p.1.1.2.shape.getD i []) p.1.2).getD p.2 0) *
            p.1.1.1.shiftHT)
            ((p.1.1.1.n + 1) * Nat.sqrt ((ListMatrix.dotProduct p.1.1.1.n p.1.2
              ((List.range p.1.1.1.n).map fun i =>
                ListMatrix.dotProduct p.1.1.1.n (p.1.1.2.shape.getD i []) p.1.2)).toNat *
              p.1.1.1.shift2T)))
        (encPair E2 encUnary) encIntBin :=
      (poly_intDivNat.comp ((intBin_mul' hui hHTp).prod hden)).of_enc_eq fun _ => rfl
    exact (intBin_sub' hci hquot).of_enc_eq fun _ => rfl
  have hcond := unary_le.comp (hn2.prod (const 1))
  have hshp1 : ComputableInPolyTime (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
      tabulateTable q.1.1.n q.1.1.n fun i j => intDivNat (19 * rowEntry q.1.2.shape i j) 64)
      E2 encIntTable := by
    refine computableInPolyTime_tabulateTable hn2 hn2 ?_
    set E3 := encPair (encPair E2 encUnary) encUnary
    have hctx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.ctx) E3 E2 :=
      (fst _ _).comp (fst _ _)
    have hrowIdx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.row)
        E3 encUnary :=
      (snd _ _).comp (fst _ _)
    have hcolIdx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.col)
        E3 encUnary :=
      snd _ _
    have hre := computableInPolyTime_rowEntry (hshp2.comp hctx) hrowIdx hcolIdx
    exact (poly_intDivNat.comp ((intBin_mul' (const 19) hre).prod (const 64))).of_enc_eq
      fun _ => rfl
  have hshp2_branch : ComputableInPolyTime
      (fun q : (EllipsoidParam × EllipsoidState) × List ℤ =>
        let u := (List.range q.1.1.n).map fun i =>
          ListMatrix.dotProduct q.1.1.n (q.1.2.shape.getD i []) q.2
        let s := ListMatrix.dotProduct q.1.1.n q.2 u
        let nZ : ℤ := (q.1.1.n : ℤ)
        let factor : ℤ := (8 * nZ * (nZ + 1) + 3) * (nZ * nZ)
        let den : ℕ :=
          8 * q.1.1.n * (q.1.1.n + 1) * (q.1.1.n * q.1.1.n - 1) * (q.1.1.n + 1) * s.toNat
        tabulateTable q.1.1.n q.1.1.n fun i j =>
          intDivNat
            (factor * ((nZ + 1) * s * rowEntry q.1.2.shape i j - 2 * u.getD i 0 * u.getD j 0))
            den) E2 encIntTable := by
    refine computableInPolyTime_tabulateTable hn2 hn2 ?_
    set E3 := encPair (encPair E2 encUnary) encUnary
    have hctx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.ctx) E3 E2 :=
      (fst _ _).comp (fst _ _)
    have hrowIdx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.row)
        E3 encUnary :=
      (snd _ _).comp (fst _ _)
    have hcolIdx : ComputableInPolyTime
        (fun p : TableIndex ((EllipsoidParam × EllipsoidState) × List ℤ) => p.col)
        E3 encUnary :=
      snd _ _
    have hnZ := intBin_natCast_unary.comp (hn2.comp hctx)
    have hnB := hnBin.comp hctx
    have hsC := hs.comp hctx
    have hsNatC := hsNat.comp hctx
    have hre := computableInPolyTime_rowEntry (hshp2.comp hctx) hrowIdx hcolIdx
    have hui := (listGetD (encA := encIntBin) 0).comp ((hu.comp hctx).prod hrowIdx)
    have huj := (listGetD (encA := encIntBin) 0).comp ((hu.comp hctx).prod hcolIdx)
    have hfac := intBin_mul'
      (intBin_add' (intBin_mul' (intBin_mul' (const 8) hnZ) (intBin_add' hnZ (const 1))) (const 3))
      (intBin_mul' hnZ hnZ)
    have hnum := intBin_mul' hfac (intBin_sub'
      (intBin_mul' (intBin_mul' (intBin_add' hnZ (const 1)) hsC) hre)
      (intBin_mul' (intBin_mul' (const 2) hui) huj))
    have hden := binary_mul'
      (binary_mul'
        (binary_mul'
          (binary_mul' (binary_mul' (const 8) hnB) (binary_add' hnB (const 1)))
          (binary_sub' (binary_mul' hnB hnB) (const 1)))
        (binary_add' hnB (const 1)))
      hsNatC
    exact (poly_intDivNat.comp (hnum.prod hden)).of_enc_eq fun _ => rfl
  exact encEllipsoidState_mk_polyTime (const false) hnewCen (hcond.ite' hshp1 hshp2_branch)

private lemma poly_ellipsoidStep :
    ComputableInPolyTime (fun p : EllipsoidParam × EllipsoidState => ellipsoidStep p.1 p.2)
      (encPair encEllipsoidParam encEllipsoidState) encEllipsoidState := by
  set E := encPair encEllipsoidParam encEllipsoidState
  have hfound := encEllipsoidState_found_polyTime (snd encEllipsoidParam encEllipsoidState)
  have hcen := encEllipsoidState_center_polyTime (snd encEllipsoidParam encEllipsoidState)
  have hshp := encEllipsoidState_shape_polyTime (snd encEllipsoidParam encEllipsoidState)
  have hsep := poly_findSeparator.comp ((fst _ _).prod hcen)
  have hnone := encEllipsoidState_mk_polyTime (const true) hcen hshp
  exact hfound.ite' (snd _ _) (optionElimWithInput hsep hnone poly_ellipsoidCutUpdate)

private lemma length_encIntBin_le_of_abs_two_pow {z : ℤ} {B : ℕ}
    (hz : |z| ≤ ((2 ^ B : ℕ) : ℤ)) : (encIntBin z).length ≤ B + 2 := by
  rw [length_encIntBin]
  have hna : z.natAbs ≤ 2 ^ B := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hz)
  have hsz : z.natAbs.size ≤ B + 1 :=
    Nat.size_le.mpr (hna.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private lemma sizeParam_le_encLength (C : List LinearInequality) :
    sizeParam (nonZeroRows C) ≤ 3 * (LPFeasibility.encSystem C).length + 1 := by
  set L := (LPFeasibility.encSystem C).length
  have hfilt : ∀ c ∈ nonZeroRows C, c ∈ C := fun c hc => List.mem_of_mem_filter hc
  have hm : (nonZeroRows C).length ≤ L :=
    (List.length_filter_le _ _).trans (length_le_length_encList _ _)
  have hn : maxWidth (nonZeroRows C) ≤ L := by
    refine listMaxNat_le fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (length_le_length_encList _ _).trans
      ((encLinearInequality_coeffs_length_le c).trans
        (length_le_encList_of_mem _ (hfilt c hc)))
  have hb : maxBits (nonZeroRows C) ≤ L := by
    refine listMaxNat_le fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have hcL : (encLinearInequality c).length ≤ L := length_le_encList_of_mem _ (hfilt c hc)
    refine max_le ?_ (listMaxNat_le fun y hy => ?_)
    · have h1 := (encLinearInequality_bound_length_le c).trans hcL
      rw [length_encIntBin] at h1; omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have h1 := ((length_le_encList_of_mem _ hz).trans
        (encLinearInequality_coeffs_length_le c)).trans hcL
      rw [length_encIntBin] at h1; omega
  rw [sizeParam_eq]
  omega

private lemma poly_runEllipsoid :
    ComputableInPolyTime runEllipsoid LPFeasibility.encSystem encEllipsoidState := by
  have hpar := poly_makeParamOf.comp poly_nonZeroRows
  have hcount : ComputableInPolyTime (fun C => stepCountOf (nonZeroRows C))
      LPFeasibility.encSystem encUnary :=
    poly_numSteps.comp ((poly_maxWidth.comp poly_nonZeroRows).prod
      (poly_sizeParam.comp poly_nonZeroRows))
  have hinit := poly_initStateOf.comp poly_nonZeroRows
  let sizeFn : ℕ → ℕ := fun L =>
    let S := 3 * L + 1
    let N := numSteps S S
    let B := 2 * expH S S + 2 * expR S + 2 * N + 2
    3 + 2 * (S * (2 * (B + 2) + 1)) + 1 + S * (2 * (S * (2 * (B + 2) + 1)) + 1) + 20
  have hpoly_size : PolynomiallyBounded sizeFn := by
    have hfn : sizeFn = fun L =>
        let S := 3 * L + 1
        let E := (3 * S + 3) * (6 * S)
        let N := 4 * S * (S + 1) * (2 * E + 4 * S + 3) + 1
        let B := 2 * (N + 2 * S + 4) + 2 * (E + S + 1) + 2 * N + 2
        3 + 2 * (S * (2 * (B + 2) + 1)) + 1 + S * (2 * (S * (2 * (B + 2) + 1)) + 1) + 20 := by
      funext L
      simp only [sizeFn, expH_eq, expR_eq, numSteps_eq, expE_eq]
    rw [hfn]
    dsimp only
    fun_prop
  have hbound_poly : PolyBounded (fun C : List LinearInequality =>
      (LPFeasibility.encSystem C).length) (fun C => sizeFn (LPFeasibility.encSystem C).length) := by
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hpoly_size
    exact PolyBounded.of_forall_le c d fun C => hcd _
  refine (iterateWith hpar hcount hinit poly_ellipsoidStep hbound_poly ?_).of_enc_eq fun _ => rfl
  intro C i hi
  by_cases h0 : maxWidth (nonZeroRows C) = 0
  · obtain ⟨hc, hs⟩ := run_iter_zero_width C h0 i
    set st := (ellipsoidStep (makeParamOf (nonZeroRows C)))^[i] (initStateOf (nonZeroRows C))
    rw [encEllipsoidState_apply, length_encPair, length_encPair]
    dsimp only [Function.comp_apply]
    change 2 * (encBool st.found).length + 1 +
      (2 * (encList encIntBin st.center).length + 1 + (encIntTable st.shape).length) ≤ _
    rw [hc, hs]
    have hbf : (encBool st.found).length = 1 := by cases st.found <;> rfl
    rw [hbf]
    simp only [encList_nil, List.length_nil]
    dsimp only [sizeFn]
    omega
  · have hn : 1 ≤ maxWidth (nonZeroRows C) := Nat.pos_of_ne_zero h0
    obtain ⟨hclen, hshape, hcen_bd, hshp_bd⟩ := run_iter_entry_bounds C hn i hi
    set C' := nonZeroRows C
    set L := (LPFeasibility.encSystem C).length
    set S := sizeParam C'
    set n := maxWidth C'
    set B := 2 * expH n S + 2 * expR S + 2 * numSteps n S + 2
    set st := (ellipsoidStep (makeParamOf C'))^[i] (initStateOf C')
    have hnS : n ≤ S := by dsimp only [n, S]; rw [sizeParam_eq]; omega
    have hcen_len : (encList encIntBin st.center).length ≤ S * (2 * (B + 2) + 1) :=
      (length_encList_le encIntBin st.center fun z hz =>
        length_encIntBin_le_of_abs_two_pow (hcen_bd z hz)).trans
        (by rw [hclen]; exact Nat.mul_le_mul_right _ hnS)
    have hshp_len : (encIntTable st.shape).length ≤ S * (2 * (S * (2 * (B + 2) + 1)) + 1) := by
      refine (length_encList_le (encList encIntBin) st.shape (b := S * (2 * (B + 2) + 1)) ?_).trans
        ?_
      · intro row hrow
        exact (length_encList_le encIntBin row fun z hz =>
          length_encIntBin_le_of_abs_two_pow (hshp_bd row hrow z hz)).trans
          (by rw [hshape.2 row hrow]; exact Nat.mul_le_mul_right _ hnS)
      · rw [hshape.1]; exact Nat.mul_le_mul_right _ hnS
    have hst_len : (encEllipsoidState st).length ≤
        3 + 2 * (S * (2 * (B + 2) + 1)) + 1 + S * (2 * (S * (2 * (B + 2) + 1)) + 1) := by
      rw [encEllipsoidState_apply, length_encPair, length_encPair]
      dsimp only
      have hbf : (encBool st.found).length = 1 := by cases st.found <;> rfl
      rw [hbf]
      omega
    have hS_le : S ≤ 3 * L + 1 := sizeParam_le_encLength C
    have hn_le : n ≤ 3 * L + 1 := hnS.trans hS_le
    have hN_le : numSteps n S ≤ numSteps (3 * L + 1) (3 * L + 1) := by
      rw [numSteps_eq, numSteps_eq, expE_eq, expE_eq]
      gcongr
    have hH_le : expH n S ≤ expH (3 * L + 1) (3 * L + 1) := by rw [expH_eq, expH_eq]; omega
    have hR_le : expR S ≤ expR (3 * L + 1) := by rw [expR_eq, expR_eq, expE_eq, expE_eq]; gcongr
    have hB_le : B ≤ 2 * expH (3 * L + 1) (3 * L + 1) + 2 * expR (3 * L + 1) +
        2 * numSteps (3 * L + 1) (3 * L + 1) + 2 := by
      unfold B; omega
    refine hst_len.trans ?_
    dsimp only [sizeFn]
    have h1 : S * (2 * (B + 2) + 1) ≤ (3 * L + 1) * (2 * (2 * expH (3 * L + 1) (3 * L + 1) +
        2 * expR (3 * L + 1) + 2 * numSteps (3 * L + 1) (3 * L + 1) + 2 + 2) + 1) := by
      gcongr
    have h2 : S * (2 * (S * (2 * (B + 2) + 1)) + 1) ≤ (3 * L + 1) * (2 * ((3 * L + 1) *
        (2 * (2 * expH (3 * L + 1) (3 * L + 1) + 2 * expR (3 * L + 1) +
          2 * numSteps (3 * L + 1) (3 * L + 1) + 2 + 2) + 1)) + 1) := by
      gcongr
    omega

/-- `lpFeasible` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_lpFeasible :
    ComputableInPolyTime lpFeasible LPFeasibility.encSystem encBool := by
  have hzero : ComputableInPolyTime (fun C => decide (maxWidth (nonZeroRows C) = 0))
      LPFeasibility.encSystem encBool :=
    (unary_le.comp ((poly_maxWidth.comp poly_nonZeroRows).prod (const 0))).of_enc_eq fun C => by
      simp
  have hfound := encEllipsoidState_found_polyTime poly_runEllipsoid
  exact (poly_hasBadZeroRow.ite' (const false) (hzero.ite' (const true) hfound)).of_enc_eq
    fun _ => rfl

/-- **Khachiyan's theorem**: rational linear-programming feasibility belongs to `P`. -/
theorem LPFeasibility_mem_P :
    LPFeasibility ∈ P LPFeasibility.encSystem :=
  ⟨lpFeasible, computableInPolyTime_lpFeasible, lpFeasible_eq_true_iff⟩

/-! ### Exact rational witness extraction for nonnegative linear programs -/

/-- Explicit nonnegativity constraints `-x_j ≤ 0` for `j < n`. -/
@[expose] def nonnegRows (n : ℕ) : List LinearInequality :=
  (List.range n).map fun j =>
    ⟨(List.range n).map fun k => if k == j then (-1 : ℤ) else 0, 0⟩

/-- Negate a linear inequality `a · x ≤ b` to its opposite `(-a) · x ≤ -b`. -/
@[expose] def negateIneq (c : LinearInequality) : LinearInequality :=
  ⟨c.coeffs.map (-·), -c.bound⟩

/-- Greedy step testing whether forcing `c` to hold with equality preserves feasibility. -/
@[expose] def activeEqStep
    (acc : List LinearInequality × List LinearInequality) (c : LinearInequality) :
    List LinearInequality × List LinearInequality :=
  let rev := negateIneq c
  if lpFeasible (rev :: acc.1) then (rev :: acc.1, c :: acc.2) else acc

/-- Convert a list of integer equalities on `n` variables to a `LinearSystemInput` for
`Cslib.LinearAlgebra.ratSolve`. -/
@[expose] def eqsToLinearSystem (n : ℕ) (eqs : List LinearInequality) : LinearSystemInput :=
  { matrix :=
      { numRows := eqs.length
        numCols := n
        rows := eqs.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ) }
    rhs := eqs.map fun c => (c.bound : ℚ) }

/-- Polynomial-time exact rational witness finder for nonnegative linear inequality systems
`A x ≤ b, x ≥ 0` on `n` variables. -/
@[expose] def pointedLPWitness (p : ℕ × List LinearInequality) : Option (List ℚ) :=
  let n := p.1
  let C0 := p.2 ++ nonnegRows n
  if !lpFeasible C0 then none
  else
    let res := C0.foldl activeEqStep (C0, [])
    (ratSolve (eqsToLinearSystem n res.2)).solution

private lemma eval_negateIneq (c : LinearInequality) (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range (negateIneq c).coeffs.length,
      ((negateIneq c).coeffs.getD j 0 : ℚ) * x j =
      -(∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j) := by
  simp only [negateIneq, List.length_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < c.coeffs.length := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ hj',
    List.getElem_map]
  push_cast
  ring

private lemma satisfies_nonnegRows_iff (n : ℕ) (x : ℕ → ℚ) :
    (∀ c ∈ nonnegRows n,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) ↔
      ∀ j < n, 0 ≤ x j := by
  simp only [nonnegRows, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h j hj
    have h1 := h j hj
    simp only [List.length_map, List.length_range, Int.cast_zero] at h1
    have hsum : ∑ k ∈ Finset.range n,
        (((List.range n).map fun k => if k == j then (-1 : ℤ) else 0).getD k 0 : ℚ) * x k =
        -x j := by
      have hterm : ∀ k ∈ Finset.range n,
          (((List.range n).map fun k => if k == j then (-1 : ℤ) else 0).getD k 0 : ℚ) * x k =
            if k = j then -x j else 0 := by
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map, List.getElem_range]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hbeq : (k == j) = false := beq_false_of_ne hkj
          simp [hkj, hbeq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
    linarith
  · intro h j hj
    simp only [List.length_map, List.length_range, Int.cast_zero]
    have hterm : ∀ k ∈ Finset.range n,
        (((List.range n).map fun k => if k == j then (-1 : ℤ) else 0).getD k 0 : ℚ) * x k =
          if k = j then -x j else 0 := by
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map, List.getElem_range]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hbeq : (k == j) = false := beq_false_of_ne hkj
        simp [hkj, hbeq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hj)]
    linarith [h j hj]

/-- Correctness of `pointedLPWitness`: when all rows have width `≤ n`, `pointedLPWitness (n, C)`
returns an exact nonnegative rational solution iff one exists. -/
theorem pointedLPWitness_spec (n : ℕ) (C : List LinearInequality)
    (hwidth : ∀ c ∈ C, c.coeffs.length ≤ n) :
    (∀ x, pointedLPWitness (n, C) = some x →
      x.length = n ∧ (∀ j < n, 0 ≤ x.getD j 0) ∧
        ∀ c ∈ C,
          ∑ j ∈ Finset.range c.coeffs.length,
            (c.coeffs.getD j 0 : ℚ) * x.getD j 0 ≤ c.bound) ∧
    (pointedLPWitness (n, C) = none ↔
      ¬ ∃ x : ℕ → ℚ, (∀ j < n, 0 ≤ x j) ∧
        ∀ c ∈ C,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) := by
  set C0 := C ++ nonnegRows n
  have hC0_mem_iff : C0 ∈ LPFeasibility ↔
      ∃ x : ℕ → ℚ, (∀ j < n, 0 ≤ x j) ∧
        ∀ c ∈ C,
          ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound := by
    simp only [LPFeasibility, Set.mem_ofPred_eq, C0, List.mem_append]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (satisfies_nonnegRows_iff n x).mp fun c hc => hx c (Or.inr hc),
        fun c hc => hx c (Or.inl hc)⟩
    · rintro ⟨x, hnn, hC⟩
      exact ⟨x, fun c hc => hc.elim (hC c) ((satisfies_nonnegRows_iff n x).mpr hnn c)⟩
  have hC0_width : ∀ c ∈ C0, c.coeffs.length ≤ n := by
    intro c hc
    simp only [C0, List.mem_append, nonnegRows, List.mem_map, List.mem_range] at hc
    rcases hc with hc | ⟨j, _, rfl⟩
    · exact hwidth c hc
    · simp
  unfold pointedLPWitness
  dsimp only
  change (∀ x, (if !lpFeasible C0 then none else
      (ratSolve (eqsToLinearSystem n
        (C0.foldl activeEqStep (C0, [])).2)).solution) = some x → _) ∧
    ((if !lpFeasible C0 then none else
      (ratSolve (eqsToLinearSystem n
        (C0.foldl activeEqStep (C0, [])).2)).solution) = none ↔ _)
  by_cases hfeas : lpFeasible C0 = true
  · have hC0_feas : C0 ∈ LPFeasibility := (lpFeasible_eq_true_iff C0).mpr hfeas
    simp only [hfeas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Fold invariant: `curSys ∈ LPFeasibility`, `C0 ⊆ curSys`, `eqs ⊆ C0`,
    -- `∀ c ∈ eqs, negateIneq c ∈ curSys`, and every consumed row is either in `eqs` or
    -- strictly satisfied by every solution of `curSys`.
    have hfold_inv :
        ∀ (L : List LinearInequality) (acc : List LinearInequality × List LinearInequality),
        acc.1 ∈ LPFeasibility →
        (∀ c ∈ C0, c ∈ acc.1) →
        (∀ c ∈ acc.2, c ∈ C0 ∧ negateIneq c ∈ acc.1) →
        (∀ c ∈ L, c ∈ C0) →
        let final := L.foldl activeEqStep acc
        final.1 ∈ LPFeasibility ∧
        (∀ c ∈ acc.1, c ∈ final.1) ∧
        (∀ c ∈ final.2, c ∈ C0 ∧ negateIneq c ∈ final.1) ∧
        (∀ c ∈ L, c ∈ final.2 ∨
          ∀ x : ℕ → ℚ, (∀ d ∈ final.1,
            ∑ j ∈ Finset.range d.coeffs.length, (d.coeffs.getD j 0 : ℚ) * x j ≤ d.bound) →
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j < c.bound) := by
      intro L
      induction L with
      | nil =>
        intro acc h1 _ h3 _
        exact ⟨h1, fun _ h => h, h3, fun _ h => by cases h⟩
      | cons c cs ih =>
        intro acc h1 h2 h3 h4
        simp only [List.foldl_cons]
        have hcC0 : c ∈ C0 := h4 c (List.mem_cons_self ..)
        have hcsC0 : ∀ d ∈ cs, d ∈ C0 := fun d hd => h4 d (List.mem_cons_of_mem _ hd)
        unfold activeEqStep
        by_cases hstep : lpFeasible (negateIneq c :: acc.1) = true
        · rw [ite_eq_left hstep]
          have h1' : negateIneq c :: acc.1 ∈ LPFeasibility :=
            (lpFeasible_eq_true_iff _).mpr hstep
          have h2' : ∀ d ∈ C0, d ∈ negateIneq c :: acc.1 := fun d hd =>
            List.mem_cons_of_mem _ (h2 d hd)
          have h3' : ∀ d ∈ c :: acc.2, d ∈ C0 ∧ negateIneq d ∈ negateIneq c :: acc.1 := by
            intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact ⟨hcC0, List.mem_cons_self ..⟩
            · exact ⟨(h3 d hd').1, List.mem_cons_of_mem _ (h3 d hd').2⟩
          obtain ⟨hf1, hf2, hf3, hf4⟩ :=
            ih (negateIneq c :: acc.1, c :: acc.2) h1' h2' h3' hcsC0
          have hc_in_eqs : ∀ (M : List LinearInequality)
              (a : List LinearInequality × List LinearInequality),
              c ∈ a.2 → c ∈ (M.foldl activeEqStep a).2 := by
            intro M
            induction M with
            | nil => intro a ha; exact ha
            | cons m ms ihm =>
              intro a ha
              simp only [List.foldl_cons]
              apply ihm
              dsimp only [activeEqStep]
              split_ifs
              · exact List.mem_cons_of_mem _ ha
              · exact ha
          refine ⟨hf1, fun d hd => hf2 d (List.mem_cons_of_mem _ hd), hf3, fun d hd => ?_⟩
          simp only [List.mem_cons] at hd
          rcases hd with hdc | hd'
          · subst hdc
            exact Or.inl (hc_in_eqs cs (negateIneq d :: acc.1, d :: acc.2) (List.mem_cons_self ..))
          · exact hf4 d hd'
        · rw [ite_eq_right hstep]
          have hinfeas : negateIneq c :: acc.1 ∉ LPFeasibility := fun h =>
            hstep ((lpFeasible_eq_true_iff _).mp h)
          obtain ⟨hf1, hf2, hf3, hf4⟩ := ih acc h1 h2 h3 hcsC0
          refine ⟨hf1, hf2, hf3, fun d hd => ?_⟩
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd'
          · right
            intro x hx
            by_contra hge
            push Not at hge
            apply hinfeas
            refine ⟨x, fun e he => ?_⟩
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · rw [eval_negateIneq]
              simp only [negateIneq, Int.cast_neg]
              linarith
            · exact hx e (hf2 e he')
          · exact hf4 d hd'
    obtain ⟨hf_feas, hC0_sub, heqs_spec, hstrict_or_eq⟩ :=
      hfold_inv C0 (C0, []) hC0_feas (fun _ h => h) (fun _ h => by cases h) (fun _ h => h)
    set res := C0.foldl activeEqStep (C0, [])
    set sys := eqsToLinearSystem n res.2
    obtain ⟨x0, hx0⟩ := hf_feas
    -- Every `x` solving `sys` equals `x0` on `Fin n`!
    have hx0_solves_sys : sys.matrix.toMatrix *ᵥ (fun j : Fin n => x0 j.1) =
        fun i : Fin res.2.length => sys.rhs.getD i.1 0 := by
      ext i
      have hi_lt : i.1 < res.2.length := i.2
      have hc_eq : res.2[i.1] ∈ C0 ∧ negateIneq res.2[i.1] ∈ res.1 :=
        heqs_spec _ (List.getElem_mem hi_lt)
      have hle := hx0 _ (hC0_sub _ hc_eq.1)
      have hge := hx0 _ hc_eq.2
      rw [eval_negateIneq] at hge
      simp only [negateIneq, Int.cast_neg] at hge
      have heq_sum : ∑ j ∈ Finset.range res.2[i.1].coeffs.length,
          (res.2[i.1].coeffs.getD j 0 : ℚ) * x0 j = (res.2[i.1].bound : ℚ) := by linarith
      change (∑ j : Fin n, ((sys.matrix.rows.getD i.1 []).getD j.1 0) * x0 j.1) =
        sys.rhs.getD i.1 0
      dsimp only [sys, eqsToLinearSystem]
      rw [List.getD_eq_getElem (res.2.map fun c => (c.bound : ℚ)) 0
          (by rw [List.length_map]; exact hi_lt), List.getElem_map]
      have hrow_sum : ∑ j : Fin n,
          (((res.2.map fun c => (List.range n).map fun k =>
            (c.coeffs.getD k 0 : ℚ)).getD i.1 []).getD j.1 0) * x0 j.1 =
          ∑ j : Fin n, (res.2[i.1].coeffs.getD j.1 0 : ℚ) * x0 j.1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.getD_eq_getElem
            (res.2.map fun c => (List.range n).map fun k => (c.coeffs.getD k 0 : ℚ)) []
            (by rw [List.length_map]; exact hi_lt), List.getElem_map,
          List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_range]; exact j.2),
          List.getElem_map, List.getElem_range]
      rw [hrow_sum, Fin.sum_eq_sum_range_of_eq_zero (hC0_width _ hc_eq.1)
        (fun j => (res.2[i.1].coeffs.getD j 0 : ℚ) * x0 j)
        fun j hj => by rw [List.getD_eq_default _ _ hj, Int.cast_zero, zero_mul]]
      exact heq_sum
    have hrat := ratSolve_spec sys
    dsimp only at hrat
    have hnot_none : (ratSolve sys).solution ≠ none := fun hnone =>
      (hrat.2.mp hnone) ⟨fun j : Fin n => x0 j.1, hx0_solves_sys⟩
    -- Key uniqueness lemma: ANY solution `y : Fin n → ℚ` of `sys` equals `fun j => x0 j.1`!
    have huniq : ∀ y : Fin n → ℚ,
        sys.matrix.toMatrix *ᵥ y = (fun i : Fin res.2.length => sys.rhs.getD i.1 0) →
        ∀ j : Fin n, y j = x0 j.1 := by
      intro y hy
      by_contra hne
      push Not at hne
      obtain ⟨j0, hj0⟩ := hne
      -- Define direction `d : ℕ → ℚ` with `d j0 < 0` so moving along `x0 + t d` hits a facet.
      let d0 : ℕ → ℚ := fun j => if h : j < n then y ⟨j, h⟩ - x0 j else 0
      obtain ⟨d, hd_eq, hd_neg, hd_zero_hi⟩ : ∃ d : ℕ → ℚ,
          (∀ c ∈ res.2,
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * d j = 0) ∧
          (∃ j < n, d j < 0) ∧ (∀ j ≥ n, d j = 0) := by
        have hker0 : ∀ c ∈ res.2,
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * d0 j = 0 := by
          intro c hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hyi := congrFun hy ⟨i, hi⟩
          have hx0i := congrFun hx0_solves_sys ⟨i, hi⟩
          have hdiff : ∑ j : Fin n, (res.2[i].coeffs.getD j.1 0 : ℚ) * (y j - x0 j.1) = 0 := by
            have h1 (v : Fin n → ℚ) :
                (sys.matrix.toMatrix *ᵥ v) ⟨i, hi⟩ =
                  ∑ j : Fin n, (res.2[i].coeffs.getD j.1 0 : ℚ) * v j := by
              change (∑ j : Fin n, ((sys.matrix.rows.getD i []).getD j.1 0) * v j) = _
              dsimp only [sys, eqsToLinearSystem]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [List.getD_eq_getElem
                  (res.2.map fun c => (List.range n).map fun k => (c.coeffs.getD k 0 : ℚ)) []
                  (by rw [List.length_map]; exact hi), List.getElem_map,
                List.getD_eq_getElem _ 0
                  (by rw [List.length_map, List.length_range]; exact j.2),
                List.getElem_map, List.getElem_range]
            rw [h1 y] at hyi
            rw [h1 (fun j => x0 j.1)] at hx0i
            have : ∑ j : Fin n, (res.2[i].coeffs.getD j.1 0 : ℚ) * y j -
                ∑ j : Fin n, (res.2[i].coeffs.getD j.1 0 : ℚ) * x0 j.1 = 0 := by linarith
            rw [← Finset.sum_sub_distrib] at this
            simpa only [← mul_sub] using this
          rw [← Fin.sum_eq_sum_range_of_eq_zero (hC0_width _ (heqs_spec _ hc).1)
            (fun j => (res.2[i].coeffs.getD j 0 : ℚ) * d0 j)
            fun j hj => by rw [List.getD_eq_default _ _ hj, Int.cast_zero, zero_mul]]
          simpa only [d0, Fin.is_lt, dite_true, Fin.eta] using hdiff
        rcases lt_or_gt_of_ne hj0 with hlt | hgt
        · exact ⟨d0, hker0, ⟨j0.1, j0.2, by simp [d0, j0.2, hlt]⟩,
            fun j hj => by simp [d0, not_lt.mpr hj]⟩
        · refine ⟨fun j => -d0 j, fun c hc => ?_, ⟨j0.1, j0.2, by simp [d0, j0.2, hgt]⟩,
            fun j hj => by simp [d0, not_lt.mpr hj]⟩
          simp only [mul_neg, Finset.sum_neg_distrib, hker0 c hc, neg_zero]
      obtain ⟨j_neg, hj_neg_lt, hd_j_neg⟩ := hd_neg
      -- Every `c ∈ C0 \ res.2` is strictly satisfied at `x0`.
      let evalForm (c : LinearInequality) (v : ℕ → ℚ) : ℚ :=
        ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * v j
      let posSet : Finset (Fin C0.length) :=
        Finset.univ.filter fun idx => 0 < evalForm C0[idx.1] d
      -- At least the nonnegativity row for `j_neg` has `evalForm > 0`!
      have hpos_nonempty : posSet.Nonempty := by
        let c_nn : LinearInequality :=
          ⟨(List.range n).map fun k => if k == j_neg then (-1 : ℤ) else 0, 0⟩
        have hc_nn_mem : c_nn ∈ C0 :=
          List.mem_append_right C (List.mem_map.mpr ⟨j_neg, List.mem_range.mpr hj_neg_lt, rfl⟩)
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hc_nn_mem
        refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hidx_eq]
        have hev : evalForm c_nn d = -d j_neg := by
          simp only [evalForm, c_nn, List.length_map, List.length_range]
          have hterm : ∀ k ∈ Finset.range n,
              (((List.range n).map fun k => if k == j_neg then (-1 : ℤ) else 0).getD k 0 : ℚ) *
                d k = if k = j_neg then -d j_neg else 0 := by
            intro k hk
            have hk' : k < n := Finset.mem_range.mp hk
            rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map, List.getElem_range]
            by_cases hkj : k = j_neg
            · subst hkj; simp
            · have hbeq : (k == j_neg) = false := beq_false_of_ne hkj
              simp [hkj, hbeq]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.mpr hj_neg_lt)]
        linarith
      -- Pick `idx_min ∈ posSet` minimizing `(bound - evalForm c x0) / evalForm c d`.
      obtain ⟨idx_min, hmin_mem, hmin_le⟩ :=
        Finset.exists_min_image posSet
          (fun idx => ((C0[idx.1].bound : ℚ) - evalForm C0[idx.1] x0) / evalForm C0[idx.1] d)
          hpos_nonempty
      have hmin_pos : 0 < evalForm C0[idx_min.1] d := (Finset.mem_filter.mp hmin_mem).2
      have hmin_not_eq : C0[idx_min.1] ∉ res.2 := fun hmem => by
        linarith [hd_eq _ hmem]
      have hmin_strict : evalForm C0[idx_min.1] x0 < C0[idx_min.1].bound := by
        rcases hstrict_or_eq _ (List.getElem_mem idx_min.2) with h1 | h2
        · exact absurd h1 hmin_not_eq
        · exact h2 x0 hx0
      set t_star : ℚ :=
        ((C0[idx_min.1].bound : ℚ) - evalForm C0[idx_min.1] x0) / evalForm C0[idx_min.1] d
      have ht_pos : 0 < t_star := div_pos (sub_pos.mpr hmin_strict) hmin_pos
      let x_star : ℕ → ℚ := fun j => x0 j + t_star * d j
      have heval_star (c : LinearInequality) :
          evalForm c x_star = evalForm c x0 + t_star * evalForm c d := by
        simp only [evalForm, x_star, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      -- `x_star` satisfies every constraint in `res.1`!
      have hx_star_res : ∀ e ∈ res.1, evalForm e x_star ≤ e.bound := by
        -- Every `e ∈ res.1` is either in `C0` or `negateIneq c` for some `c ∈ res.2`.
        have hres1_mem : ∀ (L : List LinearInequality)
            (acc : List LinearInequality × List LinearInequality),
            (∀ e ∈ acc.1, e ∈ C0 ∨ ∃ c ∈ acc.2, e = negateIneq c) →
            ∀ e ∈ (L.foldl activeEqStep acc).1,
              e ∈ C0 ∨ ∃ c ∈ (L.foldl activeEqStep acc).2, e = negateIneq c := by
          intro L
          induction L with
          | nil => intro acc h; exact h
          | cons m ms ihm =>
            intro acc h
            simp only [List.foldl_cons]
            apply ihm
            dsimp only [activeEqStep]
            split_ifs
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he'
              · exact Or.inr ⟨m, List.mem_cons_self .., rfl⟩
              · rcases h e he' with h1 | ⟨c, hc, rfl⟩
                · exact Or.inl h1
                · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
            · exact h
        intro e he
        rcases hres1_mem C0 (C0, []) (fun _ h => Or.inl h) e he with heC0 | ⟨c, hc_eq, rfl⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heC0
          rw [heval_star]
          by_cases hdp : 0 < evalForm C0[idx] d
          · have hle := hmin_le ⟨idx, hidx⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdp⟩)
            have hmul := (le_div_iff₀ hdp).mp hle
            linarith
          · have hle0 : evalForm C0[idx] d ≤ 0 := not_lt.mp hdp
            have hprod : t_star * evalForm C0[idx] d ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0
            linarith [hx0 _ (hC0_sub _ heC0)]
        · rw [heval_star]
          dsimp only [evalForm]
          rw [eval_negateIneq, eval_negateIneq]
          have hd0 : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * d j = 0 :=
            hd_eq c hc_eq
          have h1 := hx0 (negateIneq c) (heqs_spec c hc_eq).2
          rw [eval_negateIneq] at h1
          simp only [negateIneq, Int.cast_neg, hd0, neg_zero, mul_zero, add_zero] at h1 ⊢
          exact h1
      -- Yet `evalForm C0[idx_min] x_star = C0[idx_min].bound`, contradicting `hstrict_or_eq`!
      have htight : evalForm C0[idx_min.1] x_star = C0[idx_min.1].bound := by
        rw [heval_star]
        have : t_star * evalForm C0[idx_min.1] d =
            (C0[idx_min.1].bound : ℚ) - evalForm C0[idx_min.1] x0 :=
          div_mul_cancel₀ _ hmin_pos.ne'
        linarith
      rcases hstrict_or_eq _ (List.getElem_mem idx_min.2) with h1 | h2
      · exact hmin_not_eq h1
      · linarith [h2 x_star hx_star_res]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨hxlen, hsys_eq⟩ := hrat.1 x hx
      have hx_eq : ∀ j : Fin n, x.getD j.1 0 = x0 j.1 := huniq _ hsys_eq
      refine ⟨hxlen, fun j hj => ?_, fun c hc => ?_⟩
      · rw [hx_eq ⟨j, hj⟩]
        exact (satisfies_nonnegRows_iff n x0).mp
          (fun d hd => hx0 d (hC0_sub d (List.mem_append_right C hd))) j hj
      · have hsum :
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x.getD j 0 =
            ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x0 j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < n := (Finset.mem_range.mp hj).trans_le (hwidth c hc)
          rw [hx_eq ⟨j, hjlt⟩]
        rw [hsum]
        exact hx0 c (hC0_sub c (List.mem_append_left _ hc))
    · simp only [hnot_none, false_iff, not_not]
      exact hC0_mem_iff.mp hC0_feas
  · have hC0_infeas : C0 ∉ LPFeasibility := fun h => hfeas ((lpFeasible_eq_true_iff C0).mp h)
    have hfeas_f : lpFeasible C0 = false := Bool.eq_false_iff.mpr hfeas
    simp only [hfeas_f, Bool.not_false, ↓reduceIte]
    constructor
    · intro _ h
      cases h
    · simp only [true_iff]
      exact mt hC0_mem_iff.mpr hC0_infeas

/-! ### Polynomial-time computability of `pointedLPWitness` -/

private lemma poly_nonnegRows :
    ComputableInPolyTime nonnegRows encUnary LPFeasibility.encSystem := by
  unfold nonnegRows
  refine mapWithInput (range.comp id') ?_
  have hcoeffs : ComputableInPolyTime (fun p : ℕ × ℕ =>
      (List.range p.1).map fun k => if k == p.2 then (-1 : ℤ) else 0)
      (encPair encUnary encUnary) (encList encIntBin) := by
    refine mapWithInput (range.comp (fst _ _)) ?_
    exact (unary_beq (snd _ _) ((snd _ _).comp (fst _ _))).ite' (const (-1)) (const 0)
  exact encLinearInequality_mk_polyTime hcoeffs (const 0)

private lemma poly_negateIneq :
    ComputableInPolyTime negateIneq encLinearInequality encLinearInequality := by
  unfold negateIneq
  have hc : ComputableInPolyTime (fun c : LinearInequality => c.coeffs.map (-·))
      encLinearInequality (encList encIntBin) :=
    mapWithInput (by fun_prop) (intBin_neg.comp (snd _ _))
  have hb : ComputableInPolyTime (fun c : LinearInequality => -c.bound)
      encLinearInequality encIntBin :=
    intBin_neg.comp (by fun_prop)
  exact encLinearInequality_mk_polyTime hc hb

private lemma length_encIntBin_neg (z : ℤ) : (encIntBin (-z)).length = (encIntBin z).length := by
  simp

private lemma length_encLinearInequality_negateIneq (c : LinearInequality) :
    (encLinearInequality (negateIneq c)).length = (encLinearInequality c).length := by
  rw [encLinearInequality_apply, encLinearInequality_apply, length_encPair, length_encPair]
  dsimp only [negateIneq]
  rw [length_encIntBin_neg]
  congr 1
  congr 1
  induction c.coeffs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, length_encIntBin_neg]
    omega

/-- `pointedLPWitness` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_pointedLPWitness :
    ComputableInPolyTime pointedLPWitness (encPair encUnary LPFeasibility.encSystem)
      (encOption (encList encRat)) := by
  unfold pointedLPWitness
  set E := encPair encUnary LPFeasibility.encSystem
  have hn : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) E encUnary := fst _ _
  have hC0 : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2 ++ nonnegRows p.1)
      E LPFeasibility.encSystem :=
    (listAppend encLinearInequality).comp ((snd _ _).prod (poly_nonnegRows.comp hn))
  have hcheck := bool_not.comp (computableInPolyTime_lpFeasible.comp hC0)
  refine hcheck.ite' (const none) ?_
  set encAcc := encPair LPFeasibility.encSystem LPFeasibility.encSystem
  have hstep : ComputableInPolyTime
      (fun q : (List LinearInequality × List LinearInequality) × LinearInequality =>
        activeEqStep q.1 q.2) (encPair encAcc encLinearInequality) encAcc := by
    unfold activeEqStep
    have hrev := poly_negateIneq.comp (snd encAcc encLinearInequality)
    have hsys := (fst LPFeasibility.encSystem LPFeasibility.encSystem).comp
      (fst encAcc encLinearInequality)
    have heqs := (snd LPFeasibility.encSystem LPFeasibility.encSystem).comp
      (fst encAcc encLinearInequality)
    have hnewSys := (ComputableInPolyTime.cons encLinearInequality).comp (hrev.prod hsys)
    have hnewEqs := (ComputableInPolyTime.cons encLinearInequality).comp
      ((snd encAcc encLinearInequality).prod heqs)
    have hcond := computableInPolyTime_lpFeasible.comp hnewSys
    exact hcond.ite' (hnewSys.prod hnewEqs) (fst encAcc encLinearInequality)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        (p.2 ++ nonnegRows p.1).foldl activeEqStep (p.2 ++ nonnegRows p.1, [])) E encAcc := by
    have hstep' : ComputableInPolyTime
        (fun q : (Bool × (List LinearInequality × List LinearInequality)) × LinearInequality =>
          activeEqStep q.1.2 q.2)
        (encPair (encPair encBool encAcc) encLinearInequality) encAcc :=
      (hstep.comp (((snd encBool encAcc).comp
        (fst (encPair encBool encAcc) encLinearInequality)).prod
        (snd (encPair encBool encAcc) encLinearInequality))).of_enc_eq fun _ => rfl
    have hfold0 : ComputableInPolyTime
        (fun p : ℕ × List LinearInequality =>
          (p.2 ++ nonnegRows p.1).foldl (fun acc c => activeEqStep acc c)
            (p.2 ++ nonnegRows p.1, [])) E encAcc := by
      refine foldlWith_of_bounded_growth (encIn := E) (encA := encLinearInequality)
        (encL := LPFeasibility.encSystem) (encB := encAcc) (encP := encBool)
        (par := fun _ => false) (list := fun p => p.2 ++ nonnegRows p.1)
        (init := fun p => (p.2 ++ nonnegRows p.1, []))
        (step := fun _ acc c => activeEqStep acc c)
        (const false) hC0 (hC0.prod (const [])) hstep'
        (growth := fun p => 6 * (LPFeasibility.encSystem (p.2 ++ nonnegRows p.1)).length + 12)
        (((PolyBounded.const 6).mul hC0.polyBounded_length).add (.const 12)) ?_
      intro p acc c hc
      have hclen : (encLinearInequality c).length ≤
          (LPFeasibility.encSystem (p.2 ++ nonnegRows p.1)).length :=
        length_le_encList_of_mem encLinearInequality hc
      dsimp only [activeEqStep]
      split_ifs
      · simp only [LPFeasibility.encSystem] at hclen
        simp only [encAcc, LPFeasibility.encSystem, length_encPair, encList_cons,
          List.length_append, length_frame, length_encLinearInequality_negateIneq]
        omega
      · omega
    exact hfold0.of_enc_eq fun _ => rfl
  have heqs_out := (snd LPFeasibility.encSystem LPFeasibility.encSystem).comp hfold
  have hsys_in : ComputableInPolyTime (fun p : ℕ × List LinearInequality =>
      eqsToLinearSystem p.1
        ((p.2 ++ nonnegRows p.1).foldl activeEqStep (p.2 ++ nonnegRows p.1, [])).2)
      E LinearSystemInput.enc := by
    unfold eqsToLinearSystem
    have hm := (length (enc := encLinearInequality)).comp heqs_out
    have hrows : ComputableInPolyTime (fun p : ℕ × List LinearInequality =>
        ((p.2 ++ nonnegRows p.1).foldl activeEqStep (p.2 ++ nonnegRows p.1, [])).2.map fun c =>
          (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ))
        E (encList (encList encRat)) := by
      refine mapWithInput heqs_out ?_
      refine mapWithInput (range.comp (hn.comp (fst E encLinearInequality))) ?_
      have hc : ComputableInPolyTime
          (fun q : ((ℕ × List LinearInequality) × LinearInequality) × ℕ =>
            q.1.2.coeffs)
          (encPair (encPair E encLinearInequality) encUnary) (encList encIntBin) := by
        fun_prop
      exact rat_intCast.comp ((listGetD (encA := encIntBin) 0).comp
        (hc.prod (snd (encPair E encLinearInequality) encUnary)))
    have hrhs : ComputableInPolyTime (fun p : ℕ × List LinearInequality =>
        ((p.2 ++ nonnegRows p.1).foldl activeEqStep (p.2 ++ nonnegRows p.1, [])).2.map fun c =>
          (c.bound : ℚ)) E (encList encRat) :=
      mapWithInput heqs_out (rat_intCast.comp (by fun_prop))
    have hmat := RatTable.enc_mk_polyTime hm hn hrows
    exact LinearSystemInput.enc_mk_polyTime hmat hrhs
  exact LinearSolveResult.enc_solution_polyTime (ratSolve_computableInPolyTime.comp hsys_in)

end EllipsoidLP

end Papers.arxiv_2112_03605
