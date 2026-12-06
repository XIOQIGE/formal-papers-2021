module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import Papers.lipics_icalp_2021_37.IntLinearPolyTime
public import Papers.lipics_icalp_2021_37.LPPolyTime
public import Papers.lipics_icalp_2021_37.PCSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.PolyTime.CSP.Boolean
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Executable BLP + Affine Solver and Polynomial-Time Certificate

This module defines the executable BLP + Affine relaxation solver (`blpAffineSolve`) for a fixed
finite Boolean PCSP template `Γ` using `LPPolyTime.lpFeasible` and
`IntLinearPolyTime.intLinearFeasible`, proves that it runs in deterministic polynomial time
(`blpAffineSolve_computableInPolyTime`), provides list-indexing helpers (`getD_map_range_blp`),
and establishes the exact feasibility characterizations of its base LP, homogenized support-probe
LPs, and restricted integer affine system.
-/

namespace Papers.lipics_icalp_2021_37

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open Turing.MultiTapeTM ComputableInPolyTime BigOperators
open scoped IntTable

public section

/-! ### Executable BLP + Affine construction -/

/-- All strong-satisfying Boolean tuples of relation `r` in template `Γ`. -/
@[expose] def satTuples {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (r : Rel) : List (List Bool) :=
  (BitString.enumList (Γ.arity r)).filter (Γ.semA r)

/-- Total number of LP / affine variables for a CSP instance `F` with arity bound `kMax`. -/
@[expose] def blpNumVars (kMax m : ℕ) : ℕ :=
  2 * m * kMax + m * 2 ^ kMax

/-- Variable index for the occurrence-variable `x_{i, p, b}` (`i < m, p < kMax, b < 2`). -/
@[expose] def blpXIdx (kMax i p b : ℕ) : ℕ :=
  2 * (i * kMax + p) + b

/-- Variable index for the tuple-distribution variable `λ_{i, t}` (`i < m, t < 2^kMax`). -/
@[expose] def blpLIdx (kMax m i t : ℕ) : ℕ :=
  2 * m * kMax + i * 2 ^ kMax + t

/-- Whether the `t`-th strong-satisfying tuple of relation `r` exists and has bit `(b == 1)` at
position `p`. -/
@[expose] def satTupleBitMatches {Rel : Type} (Γ : BooleanPCSPTemplate Rel)
    (r : Rel) (p b t : ℕ) : Bool :=
  decide (t < (satTuples Γ r).length) &&
    decide (((satTuples Γ r).getD t []).getD p false = decide (b = 1))

/-- Family 1: `x_{i, p, 0} + x_{i, p, 1} = 1` for all `i < m, p < kMax`. -/
@[expose] def xNormRows (kMax m : ℕ) : List (List ℤ × ℤ) :=
  let N := blpNumVars kMax m
  (List.range m).flatMap fun i =>
    (List.range kMax).map fun p =>
      ((List.range N).map fun col =>
        if decide (col = blpXIdx kMax i p 0) || decide (col = blpXIdx kMax i p 1) then
          (1 : ℤ)
        else 0,
       (1 : ℤ))

/-- Family 2: `x_{i, p, b} - x_{j, q, b} = 0` whenever constraint `i` position `p` and constraint
`j` position `q` refer to the same CSP variable. -/
@[expose] def xMatchRows {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) (F : CSP Rel ℕ) :
    List (List ℤ × ℤ) :=
  let N := blpNumVars kMax F.length
  F.zipIdx.flatMap fun ci =>
    F.zipIdx.flatMap fun cj =>
      (List.range kMax).flatMap fun p =>
        (List.range kMax).flatMap fun q =>
          [0, 1].map fun b =>
            let cond := decide (p < Γ.arity ci.1.rel) && decide (q < Γ.arity cj.1.rel) &&
              decide (ci.1.scope.getD p 0 = cj.1.scope.getD q 0)
            ((List.range N).map fun col =>
              if cond then
                (if decide (col = blpXIdx kMax ci.2 p b) then (1 : ℤ) else 0) -
                  (if decide (col = blpXIdx kMax cj.2 q b) then (1 : ℤ) else 0)
              else 0,
             (0 : ℤ))

/-- Family 3: `∑_{t < (satTuples c_i.rel).length} λ_{i, t} = 1` for each constraint `i`. -/
@[expose] def lNormRows {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) (F : CSP Rel ℕ) :
    List (List ℤ × ℤ) :=
  let m := F.length
  let N := blpNumVars kMax m
  F.zipIdx.map fun ci =>
    ((List.range N).map fun col =>
      if (List.range (2 ^ kMax)).any fun t =>
          decide (t < (satTuples Γ ci.1.rel).length) &&
            decide (col = blpLIdx kMax m ci.2 t) then
        (1 : ℤ)
      else 0,
     (1 : ℤ))

/-- Family 4: `λ_{i, t} = 0` for unused tuple slots `t ≥ (satTuples c_i.rel).length`. -/
@[expose] def lUnusedRows {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) (F : CSP Rel ℕ) :
    List (List ℤ × ℤ) :=
  let m := F.length
  let N := blpNumVars kMax m
  F.zipIdx.flatMap fun ci =>
    (List.range (2 ^ kMax)).map fun t =>
      ((List.range N).map fun col =>
        if decide ((satTuples Γ ci.1.rel).length ≤ t) &&
            decide (col = blpLIdx kMax m ci.2 t) then
          (1 : ℤ)
        else 0,
       (0 : ℤ))

/-- Family 5: marginal consistency `x_{i, p, b} - ∑_{t : tuple_t[p] = b} λ_{i, t} = 0`. -/
@[expose] def margRows {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) (F : CSP Rel ℕ) :
    List (List ℤ × ℤ) :=
  let m := F.length
  let N := blpNumVars kMax m
  F.zipIdx.flatMap fun ci =>
    (List.range kMax).flatMap fun p =>
      [0, 1].map fun b =>
        ((List.range N).map fun col =>
          if decide (p < Γ.arity ci.1.rel) then
            if decide (col = blpXIdx kMax ci.2 p b) then (1 : ℤ)
            else if (List.range (2 ^ kMax)).any fun t =>
                satTupleBitMatches Γ ci.1.rel p b t &&
                  decide (col = blpLIdx kMax m ci.2 t) then
              (-1 : ℤ)
            else 0
          else 0,
         (0 : ℤ))

/-- All linear equality constraints `(row, rhs)` defining the BLP / affine relaxation of `F`. -/
@[expose] def blpEqRows {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) (F : CSP Rel ℕ) :
    List (List ℤ × ℤ) :=
  xNormRows kMax F.length ++ xMatchRows Γ kMax F ++ lNormRows Γ kMax F ++
    lUnusedRows Γ kMax F ++ margRows Γ kMax F

/-- Base BLP inequality system: `A z = b` (as `A z ≤ b`, `-A z ≤ -b`) and `z ≥ 0` (`-z ≤ 0`). -/
@[expose] def blpBaseLP (rows : List (List ℤ × ℤ)) (N : ℕ) : List LinearInequality :=
  let eqIneqs := rows.flatMap fun r => [⟨r.1, r.2⟩, ⟨r.1.map Neg.neg, -r.2⟩]
  let nonnegIneqs := (List.range N).map fun j =>
    ⟨(List.range N).map fun col => if decide (col = j) then (-1 : ℤ) else 0, (0 : ℤ)⟩
  eqIneqs ++ nonnegIneqs

/-- Homogenized support-probe LP over `N + 1` variables `(z, t)`:
`A z - b t = 0`, `z ≥ 0`, `t ≥ 1`, `z_j ≥ 1`. Feasible iff `∃ z ≥ 0, A z = b ∧ z_j > 0`. -/
@[expose] def blpSupportLP (rows : List (List ℤ × ℤ)) (N j : ℕ) : List LinearInequality :=
  let eqIneqs := rows.flatMap fun r =>
    [⟨r.1 ++ [-r.2], (0 : ℤ)⟩, ⟨r.1.map Neg.neg ++ [r.2], (0 : ℤ)⟩]
  let nonnegIneqs := (List.range N).map fun k =>
    ⟨((List.range N).map fun col => if decide (col = k) then (-1 : ℤ) else 0) ++ [0], (0 : ℤ)⟩
  let tBound : LinearInequality := ⟨List.replicate N (0 : ℤ) ++ [-1], -1⟩
  let zjBound : LinearInequality :=
    ⟨((List.range N).map fun col => if decide (col = j) then (-1 : ℤ) else 0) ++ [0], -1⟩
  eqIneqs ++ nonnegIneqs ++ [tBound, zjBound]

/-- Restricted integer affine system: `A z = b` together with `z_j = 0` for all `j` where
`suppMask[j] = false`. -/
@[expose] def blpAffineSys (rows : List (List ℤ × ℤ)) (N : ℕ) (suppMask : List Bool) :
    IntLinearSystem :=
  let extraRows : List (List ℤ) := (List.range N).map fun j =>
    if suppMask.getD j false then List.replicate N (0 : ℤ)
    else (List.range N).map fun col => if decide (col = j) then (1 : ℤ) else 0
  let allRows := rows.map Prod.fst ++ extraRows
  let allRhs := rows.map Prod.snd ++ List.replicate N (0 : ℤ)
  ⟨⟨allRows.length, N, allRows⟩, allRhs⟩

/-- The BLP + Affine algorithm for `PCSP(Γ)` with arity bound `kMax`. -/
@[expose] def blpAffineSolve {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) : Bool :=
  if !CSP.validArity Γ.arity F then false
  else
    let N := blpNumVars kMax F.length
    let rows := blpEqRows Γ kMax F
    if !lpFeasible (blpBaseLP rows N) then false
    else
      let suppMask := (List.range N).map fun j => lpFeasible (blpSupportLP rows N j)
      intLinearFeasible (blpAffineSys rows N suppMask)

/-- Semantic characterization of `blpXIdx`. -/
theorem blpXIdx_eq_add (kMax i p b : ℕ) : blpXIdx kMax i p b = 2 * (i * kMax + p) + b := rfl

/-- Semantic characterization of `blpLIdx`. -/
theorem blpLIdx_eq_add (kMax m i t : ℕ) :
    blpLIdx kMax m i t = 2 * m * kMax + i * 2 ^ kMax + t := rfl

/-- Semantic characterization of `satTupleBitMatches`. -/
theorem satTupleBitMatches_eq_and {Rel : Type} (Γ : BooleanPCSPTemplate Rel)
    (r : Rel) (p b t : ℕ) :
    satTupleBitMatches Γ r p b t =
      (decide (t < (satTuples Γ r).length) &&
        decide (((satTuples Γ r).getD t []).getD p false = decide (b = 1))) := rfl

/-- Semantic characterization of `xNormRows`. -/
theorem xNormRows_eq_flatMap (kMax m : ℕ) :
    xNormRows kMax m =
      (List.range m).flatMap fun i =>
        (List.range kMax).map fun p =>
          ((List.range (blpNumVars kMax m)).map fun col =>
            if decide (col = blpXIdx kMax i p 0) || decide (col = blpXIdx kMax i p 1) then
              (1 : ℤ)
            else 0,
           (1 : ℤ)) := rfl

/-- Semantic characterization of `xMatchRows`. -/
theorem xMatchRows_eq_flatMap {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    xMatchRows Γ kMax F =
      F.zipIdx.flatMap fun ci =>
        F.zipIdx.flatMap fun cj =>
          (List.range kMax).flatMap fun p =>
            (List.range kMax).flatMap fun q =>
              [0, 1].map fun b =>
                let cond := decide (p < Γ.arity ci.1.rel) && decide (q < Γ.arity cj.1.rel) &&
                  decide (ci.1.scope.getD p 0 = cj.1.scope.getD q 0)
                ((List.range (blpNumVars kMax F.length)).map fun col =>
                  if cond then
                    (if decide (col = blpXIdx kMax ci.2 p b) then (1 : ℤ) else 0) -
                      (if decide (col = blpXIdx kMax cj.2 q b) then (1 : ℤ) else 0)
                  else 0,
                 (0 : ℤ)) := rfl

/-- Semantic characterization of `lNormRows`. -/
theorem lNormRows_eq_map {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    lNormRows Γ kMax F =
      F.zipIdx.map fun ci =>
        ((List.range (blpNumVars kMax F.length)).map fun col =>
          if (List.range (2 ^ kMax)).any fun t =>
              decide (t < (satTuples Γ ci.1.rel).length) &&
                decide (col = blpLIdx kMax F.length ci.2 t) then
            (1 : ℤ)
          else 0,
         (1 : ℤ)) := rfl

/-- Semantic characterization of `lUnusedRows`. -/
theorem lUnusedRows_eq_flatMap {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    lUnusedRows Γ kMax F =
      F.zipIdx.flatMap fun ci =>
        (List.range (2 ^ kMax)).map fun t =>
          ((List.range (blpNumVars kMax F.length)).map fun col =>
            if decide ((satTuples Γ ci.1.rel).length ≤ t) &&
                decide (col = blpLIdx kMax F.length ci.2 t) then
              (1 : ℤ)
            else 0,
           (0 : ℤ)) := rfl

/-- Semantic characterization of `margRows`. -/
theorem margRows_eq_flatMap {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    margRows Γ kMax F =
      F.zipIdx.flatMap fun ci =>
        (List.range kMax).flatMap fun p =>
          [0, 1].map fun b =>
            ((List.range (blpNumVars kMax F.length)).map fun col =>
              if decide (p < Γ.arity ci.1.rel) then
                if decide (col = blpXIdx kMax ci.2 p b) then (1 : ℤ)
                else if (List.range (2 ^ kMax)).any fun t =>
                    satTupleBitMatches Γ ci.1.rel p b t &&
                      decide (col = blpLIdx kMax F.length ci.2 t) then
                  (-1 : ℤ)
                else 0
              else 0,
             (0 : ℤ)) := rfl

/-- Semantic characterization of `blpEqRows`. -/
theorem blpEqRows_eq_append {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    blpEqRows Γ kMax F =
      xNormRows kMax F.length ++ xMatchRows Γ kMax F ++ lNormRows Γ kMax F ++
        lUnusedRows Γ kMax F ++ margRows Γ kMax F := rfl

/-- Semantic characterization of `blpAffineSolve`. -/
theorem blpAffineSolve_eq_ite {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) :
    blpAffineSolve Γ kMax F =
      if !CSP.validArity Γ.arity F then false
      else
        let N := blpNumVars kMax F.length
        let rows := blpEqRows Γ kMax F
        if !lpFeasible (blpBaseLP rows N) then false
        else
          let suppMask := (List.range N).map fun j => lpFeasible (blpSupportLP rows N j)
          intLinearFeasible (blpAffineSys rows N suppMask) := rfl

/-! ### Polynomial-time computability of `blpAffineSolve` -/

private lemma polyTime_unary_mul_const {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (c : ℕ) :
    ComputableInPolyTime (fun x => f x * c) encIn encUnary :=
  unary_mul.comp (hf.prod (const c))

private lemma polyTime_unary_const_mul {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (c : ℕ) :
    ComputableInPolyTime (fun x => c * f x) encIn encUnary :=
  unary_mul.comp ((const c).prod hf)

private lemma polyTime_unary_add {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x + g x) encIn encUnary :=
  unary_add.comp (hf.prod hg)

private lemma polyTime_bool_and {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (of_finite (encIn := encPair encBool encBool) (encOut := encBool) fun p => p.1 && p.2).comp
    (hf.prod hg)

private lemma polyTime_bool_not {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  (of_finite (encIn := encBool) (encOut := encBool) fun b => !b).comp hf

private lemma polyTime_blpNumVars (kMax : ℕ) :
    ComputableInPolyTime (blpNumVars kMax) encUnary encUnary := by
  unfold blpNumVars
  exact polyTime_unary_add
    (polyTime_unary_mul_const (polyTime_unary_const_mul id' 2) kMax)
    (polyTime_unary_mul_const id' (2 ^ kMax))

private lemma polyTime_blpXIdx {α : Type} {encIn : α ↪ List Bool} (kMax p b : ℕ)
    {fi : α → ℕ} (hfi : ComputableInPolyTime fi encIn encUnary) :
    ComputableInPolyTime (fun x => blpXIdx kMax (fi x) p b) encIn encUnary := by
  unfold blpXIdx
  exact polyTime_unary_add
    (polyTime_unary_const_mul (polyTime_unary_add (polyTime_unary_mul_const hfi kMax) (const p)) 2)
    (const b)

private lemma polyTime_blpLIdx {α : Type} {encIn : α ↪ List Bool} (kMax t : ℕ)
    {fm fi : α → ℕ} (hfm : ComputableInPolyTime fm encIn encUnary)
    (hfi : ComputableInPolyTime fi encIn encUnary) :
    ComputableInPolyTime (fun x => blpLIdx kMax (fm x) (fi x) t) encIn encUnary := by
  unfold blpLIdx
  exact polyTime_unary_add
    (polyTime_unary_add
      (polyTime_unary_mul_const (polyTime_unary_const_mul hfm 2) kMax)
      (polyTime_unary_mul_const hfi (2 ^ kMax)))
    (const t)

private abbrev encRowPair : (List ℤ × ℤ) ↪ List Bool :=
  encPair (encList encIntBin) encIntBin

private lemma polyTime_xNormRows (kMax : ℕ) :
    ComputableInPolyTime (xNormRows kMax) encUnary (encList encRowPair) := by
  unfold xNormRows
  refine flatMapWithInput (list := List.range) range ?_
  refine mapConst (List.range kMax) fun p _ => ?_
  have hm := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hN := (polyTime_blpNumVars kMax).comp hm
  have hrow : ComputableInPolyTime
      (fun mi : ℕ × ℕ => (List.range (blpNumVars kMax mi.1)).map fun col =>
        if decide (col = blpXIdx kMax mi.2 p 0) || decide (col = blpXIdx kMax mi.2 p 1) then
          (1 : ℤ)
        else 0)
      (encPair encUnary encUnary) (encList encIntBin) := by
    refine mapWithInput (list := fun mi : ℕ × ℕ => List.range (blpNumVars kMax mi.1))
      (range.comp hN) ?_
    have hmi := fst (encPair encUnary encUnary) encUnary
    have hcol := snd (encPair encUnary encUnary) encUnary
    have hi' := hi.comp hmi
    have hc0 := unary_eq' hcol (polyTime_blpXIdx kMax p 0 hi')
    have hc1 := unary_eq' hcol (polyTime_blpXIdx kMax p 1 hi')
    exact (bool_or' hc0 hc1).ite' (const (encOut := encIntBin) (1 : ℤ))
      (const (encOut := encIntBin) (0 : ℤ))
  exact hrow.prod (const (encOut := encIntBin) (1 : ℤ))

private lemma polyTime_csp_zipIdx_flatMap {Rel β : Type} (encRel : Rel ↪ List Bool)
    (encOut : β ↪ List Bool) {g : CSP Rel ℕ → Constraint Rel ℕ × ℕ → List β}
    (hg : ComputableInPolyTime (fun p : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) => g p.1 p.2)
      (encPair (encCSP encRel encNat) (encPair (encConstraint encRel encNat) encUnary))
      (encList encOut)) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => F.zipIdx.flatMap fun ci => g F ci)
      (encCSP encRel encNat) (encList encOut) :=
  flatMapWithInput (list := fun F : CSP Rel ℕ => F.zipIdx)
    (ComputableInPolyTime.zipIdx (encConstraint encRel encNat)) hg

private lemma polyTime_csp_zipIdx_map {Rel β : Type} (encRel : Rel ↪ List Bool)
    (encOut : β ↪ List Bool) {g : CSP Rel ℕ → Constraint Rel ℕ × ℕ → β}
    (hg : ComputableInPolyTime (fun p : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) => g p.1 p.2)
      (encPair (encCSP encRel encNat) (encPair (encConstraint encRel encNat) encUnary))
      encOut) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => F.zipIdx.map fun ci => g F ci)
      (encCSP encRel encNat) (encList encOut) :=
  mapWithInput (list := fun F : CSP Rel ℕ => F.zipIdx)
    (ComputableInPolyTime.zipIdx (encConstraint encRel encNat)) hg

private lemma polyTime_csp_rowPair {Rel : Type} (encRel : Rel ↪ List Bool) (kMax : ℕ) (rhs : ℤ)
    {entry : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) → ℕ → ℤ}
    (hentry : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ => entry p.1 p.2)
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encIntBin) :
    ComputableInPolyTime
      (fun s : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) =>
        ((List.range (blpNumVars kMax s.1.length)).map fun col => entry s col, rhs))
      (encPair (encCSP encRel encNat) (encPair (encConstraint encRel encNat) encUnary))
      encRowPair := by
  let encC := encConstraint encRel encNat
  let encCI := encPair encC encUnary
  let encF := encCSP encRel encNat
  have hN := (polyTime_blpNumVars kMax).comp ((length_list encC).comp (fst encF encCI))
  have hrow := mapWithInput (list := fun s : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) =>
      List.range (blpNumVars kMax s.1.length)) (range.comp hN) hentry
  exact hrow.prod (const (encOut := encIntBin) rhs)

private lemma polyTime_xMatchRows {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (xMatchRows Γ kMax) (encCSP encRel encNat) (encList encRowPair) := by
  unfold xMatchRows
  dsimp only
  let encC := encConstraint encRel encNat
  let encCI := encPair encC encUnary
  let encF := encCSP encRel encNat
  refine polyTime_csp_zipIdx_flatMap encRel encRowPair ?_
  refine flatMapWithInput (list := fun p : CSP Rel ℕ × (Constraint Rel ℕ × ℕ) => p.1.zipIdx)
    ((ComputableInPolyTime.zipIdx encC).comp (fst encF encCI)) ?_
  refine flatMapConst (List.range kMax) fun p _ => ?_
  refine flatMapConst (List.range kMax) fun q _ => ?_
  refine mapConst ([0, 1] : List ℕ) fun b _ => ?_
  let encS := encPair (encPair encF encCI) encCI
  have hF : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.1) encS encF :=
    (fst encF encCI).comp (fst (encPair encF encCI) encCI)
  have hci : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.2) encS encCI :=
    (snd encF encCI).comp (fst (encPair encF encCI) encCI)
  have hcj : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.2) encS encCI :=
    snd (encPair encF encCI) encCI
  have hc1 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.2.1) encS encC := (fst encC encUnary).comp hci
  have hi : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.2.2) encS encUnary := (snd encC encUnary).comp hci
  have hc2 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.2.1) encS encC := (fst encC encUnary).comp hcj
  have hj : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.2.2) encS encUnary := (snd encC encUnary).comp hcj
  have hr1 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.2.1.rel) encS encRel := encConstraint_rel_polyTime hc1
  have hr2 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.2.1.rel) encS encRel := encConstraint_rel_polyTime hc2
  have hsc1 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.1.2.1.scope) encS (encList encNat) :=
    encConstraint_scope_polyTime hc1
  have hsc2 : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => s.2.1.scope) encS (encList encNat) :=
    encConstraint_scope_polyTime hc2
  have hp_lt : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => decide (p < Γ.arity s.1.2.1.rel)) encS encBool :=
    (of_finite (encIn := encRel) (encOut := encBool) fun r => decide (p < Γ.arity r)).comp hr1
  have hq_lt : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => decide (q < Γ.arity s.2.1.rel)) encS encBool :=
    (of_finite (encIn := encRel) (encOut := encBool) fun r => decide (q < Γ.arity r)).comp hr2
  have hv1 := listGetDWithInput hsc1 (const (encOut := encUnary) p) (0 : ℕ)
  have hv2 := listGetDWithInput hsc2 (const (encOut := encUnary) q) (0 : ℕ)
  have hveq : ComputableInPolyTime (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
      (Constraint Rel ℕ × ℕ) => decide (s.1.2.1.scope.getD p 0 = s.2.1.scope.getD q 0))
      encS encBool := hv1.decide_eq' hv2
  have hcond := polyTime_bool_and (polyTime_bool_and hp_lt hq_lt) hveq
  have hN := (polyTime_blpNumVars kMax).comp ((length_list encC).comp hF)
  have hrow : ComputableInPolyTime
      (fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × (Constraint Rel ℕ × ℕ) =>
        (List.range (blpNumVars kMax s.1.1.length)).map fun col =>
          if decide (p < Γ.arity s.1.2.1.rel) && decide (q < Γ.arity s.2.1.rel) &&
              decide (s.1.2.1.scope.getD p 0 = s.2.1.scope.getD q 0) then
            (if decide (col = blpXIdx kMax s.1.2.2 p b) then (1 : ℤ) else 0) -
              (if decide (col = blpXIdx kMax s.2.2 q b) then (1 : ℤ) else 0)
          else 0)
      encS (encList encIntBin) := by
    refine mapWithInput (list := fun s : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) ×
        (Constraint Rel ℕ × ℕ) => List.range (blpNumVars kMax s.1.1.length))
      (range.comp hN) ?_
    have hs := fst encS encUnary
    have hcol := snd encS encUnary
    have ht1 : ComputableInPolyTime
        (fun x : ((CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × (Constraint Rel ℕ × ℕ)) × ℕ =>
          if decide (x.2 = blpXIdx kMax x.1.1.2.2 p b) then (1 : ℤ) else 0)
        (encPair encS encUnary) encIntBin :=
      (unary_eq' hcol (polyTime_blpXIdx kMax p b (hi.comp hs))).ite'
        (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))
    have ht2 : ComputableInPolyTime
        (fun x : ((CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × (Constraint Rel ℕ × ℕ)) × ℕ =>
          if decide (x.2 = blpXIdx kMax x.1.2.2 q b) then (1 : ℤ) else 0)
        (encPair encS encUnary) encIntBin :=
      (unary_eq' hcol (polyTime_blpXIdx kMax q b (hj.comp hs))).ite'
        (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))
    have hdiff := intBin_sub.comp (ht1.prod ht2)
    exact (hcond.comp hs).ite' hdiff (const (encOut := encIntBin) (0 : ℤ))
  exact hrow.prod (const (encOut := encIntBin) (0 : ℤ))

private lemma polyTime_csp_rel_pred {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (P : Rel → Bool) :
    ComputableInPolyTime
      (fun p : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ => P p.1.2.1.rel)
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encBool := by
  let encC := encConstraint encRel encNat
  let encS := encPair (encCSP encRel encNat) (encPair encC encUnary)
  have hci := (snd (encCSP encRel encNat) (encPair encC encUnary)).comp (fst encS encUnary)
  exact (of_finite (encIn := encRel) (encOut := encBool) P).comp
    (encConstraint_rel_polyTime ((fst encC encUnary).comp hci))

private lemma polyTime_csp_col_eq_blpLIdx {Rel : Type} (encRel : Rel ↪ List Bool)
    (kMax t : ℕ) :
    ComputableInPolyTime
      (fun p : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ =>
        decide (p.2 = blpLIdx kMax p.1.1.length p.1.2.2 t))
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encBool := by
  let encC := encConstraint encRel encNat
  let encS := encPair (encCSP encRel encNat) (encPair encC encUnary)
  have hs := fst encS encUnary
  have hm := ((length_list encC).comp (fst (encCSP encRel encNat) (encPair encC encUnary))).comp hs
  have hi := (snd encC encUnary).comp
    ((snd (encCSP encRel encNat) (encPair encC encUnary)).comp hs)
  exact unary_eq' (snd encS encUnary) (polyTime_blpLIdx kMax t hm hi)

private lemma polyTime_csp_col_eq_blpXIdx {Rel : Type} (encRel : Rel ↪ List Bool)
    (kMax p b : ℕ) :
    ComputableInPolyTime
      (fun q : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ =>
        decide (q.2 = blpXIdx kMax q.1.2.2 p b))
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encBool := by
  let encC := encConstraint encRel encNat
  let encS := encPair (encCSP encRel encNat) (encPair encC encUnary)
  have hi := (snd encC encUnary).comp
    ((snd (encCSP encRel encNat) (encPair encC encUnary)).comp (fst encS encUnary))
  exact unary_eq' (snd encS encUnary) (polyTime_blpXIdx kMax p b hi)

private lemma polyTime_lNormRows {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (lNormRows Γ kMax) (encCSP encRel encNat) (encList encRowPair) := by
  unfold lNormRows
  dsimp only
  refine polyTime_csp_zipIdx_map encRel encRowPair ?_
  refine polyTime_csp_rowPair encRel kMax 1 ?_
  have hany : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ =>
        (List.range (2 ^ kMax)).any fun t =>
          decide (t < (satTuples Γ p.1.2.1.rel).length) &&
            decide (p.2 = blpLIdx kMax p.1.1.length p.1.2.2 t))
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encBool :=
    anyConst (List.range (2 ^ kMax)) fun t _ =>
      polyTime_bool_and
        (polyTime_csp_rel_pred encRel fun r => decide (t < (satTuples Γ r).length))
        (polyTime_csp_col_eq_blpLIdx encRel kMax t)
  exact hany.ite' (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))

private lemma polyTime_lUnusedRows {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (lUnusedRows Γ kMax) (encCSP encRel encNat) (encList encRowPair) := by
  unfold lUnusedRows
  dsimp only
  refine polyTime_csp_zipIdx_flatMap encRel encRowPair ?_
  refine mapConst (List.range (2 ^ kMax)) fun t _ => ?_
  refine polyTime_csp_rowPair encRel kMax 0 ?_
  exact (polyTime_bool_and
    (polyTime_csp_rel_pred encRel fun r => decide ((satTuples Γ r).length ≤ t))
    (polyTime_csp_col_eq_blpLIdx encRel kMax t)).ite'
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))

private lemma polyTime_margRows {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (margRows Γ kMax) (encCSP encRel encNat) (encList encRowPair) := by
  unfold margRows
  dsimp only
  refine polyTime_csp_zipIdx_flatMap encRel encRowPair ?_
  refine flatMapConst (List.range kMax) fun p _ => ?_
  refine mapConst ([0, 1] : List ℕ) fun b _ => ?_
  refine polyTime_csp_rowPair encRel kMax 0 ?_
  have hany : ComputableInPolyTime
      (fun q : (CSP Rel ℕ × (Constraint Rel ℕ × ℕ)) × ℕ =>
        (List.range (2 ^ kMax)).any fun t =>
          satTupleBitMatches Γ q.1.2.1.rel p b t &&
            decide (q.2 = blpLIdx kMax q.1.1.length q.1.2.2 t))
      (encPair (encPair (encCSP encRel encNat)
        (encPair (encConstraint encRel encNat) encUnary)) encUnary) encBool :=
    anyConst (List.range (2 ^ kMax)) fun t _ =>
      polyTime_bool_and
        (polyTime_csp_rel_pred encRel fun r => satTupleBitMatches Γ r p b t)
        (polyTime_csp_col_eq_blpLIdx encRel kMax t)
  exact (polyTime_csp_rel_pred encRel fun r => decide (p < Γ.arity r)).ite'
    ((polyTime_csp_col_eq_blpXIdx encRel kMax p b).ite'
      (const (encOut := encIntBin) (1 : ℤ))
      (hany.ite' (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))))
    (const (encOut := encIntBin) (0 : ℤ))

private lemma polyTime_blpEqRows {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (blpEqRows Γ kMax) (encCSP encRel encNat) (encList encRowPair) := by
  unfold blpEqRows
  have h1 := (polyTime_xNormRows kMax).comp (length_list (encConstraint encRel encNat))
  have h2 := polyTime_xMatchRows encRel Γ kMax
  have h3 := polyTime_lNormRows encRel Γ kMax
  have h4 := polyTime_lUnusedRows encRel Γ kMax
  have h5 := polyTime_margRows encRel Γ kMax
  have h12 := (listAppend encRowPair).comp (h1.prod h2)
  have h123 := (listAppend encRowPair).comp (h12.prod h3)
  have h1234 := (listAppend encRowPair).comp (h123.prod h4)
  exact (listAppend encRowPair).comp (h1234.prod h5)

private lemma polyTime_blpBaseLP :
    ComputableInPolyTime (fun p : List (List ℤ × ℤ) × ℕ => blpBaseLP p.1 p.2)
      (encPair (encList encRowPair) encUnary) LPFeasibility.encSystem := by
  unfold blpBaseLP
  have hrows := fst (encList encRowPair) encUnary
  have hN := snd (encList encRowPair) encUnary
  have heq : ComputableInPolyTime
      (fun p : List (List ℤ × ℤ) × ℕ =>
        p.1.flatMap fun r =>
          [LinearInequality.mk r.1 r.2, LinearInequality.mk (r.1.map Neg.neg) (-r.2)])
      (encPair (encList encRowPair) encUnary) LPFeasibility.encSystem := by
    refine flatMapWithInput hrows ?_
    have hr := snd (encPair (encList encRowPair) encUnary) encRowPair
    have h1 : ComputableInPolyTime
        (fun q : (List (List ℤ × ℤ) × ℕ) × (List ℤ × ℤ) => LinearInequality.mk q.2.1 q.2.2)
        (encPair (encPair (encList encRowPair) encUnary) encRowPair) encLinearInequality := by
      have ha := (fst (encList encIntBin) encIntBin).comp hr
      have hb := (snd (encList encIntBin) encIntBin).comp hr
      fun_prop
    have h2 : ComputableInPolyTime
        (fun q : (List (List ℤ × ℤ) × ℕ) × (List ℤ × ℤ) =>
          LinearInequality.mk (q.2.1.map Neg.neg) (-q.2.2))
        (encPair (encPair (encList encRowPair) encUnary) encRowPair) encLinearInequality := by
      have ha := (map intBin_neg).comp ((fst (encList encIntBin) encIntBin).comp hr)
      have hb := intBin_neg.comp ((snd (encList encIntBin) encIntBin).comp hr)
      fun_prop
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.cons encLinearInequality).comp
        (h1.prod ((ComputableInPolyTime.cons encLinearInequality).comp
          (h2.prod (const (encOut := encList encLinearInequality) []))))
  have hnn : ComputableInPolyTime
      (fun p : List (List ℤ × ℤ) × ℕ =>
        (List.range p.2).map fun j =>
          LinearInequality.mk
            ((List.range p.2).map fun col => if decide (col = j) then (-1 : ℤ) else 0) (0 : ℤ))
      (encPair (encList encRowPair) encUnary) LPFeasibility.encSystem := by
    refine mapWithInput (list := fun p : List (List ℤ × ℤ) × ℕ => List.range p.2)
      (range.comp hN) ?_
    let encS := encPair (encPair (encList encRowPair) encUnary) encUnary
    have hp := fst (encPair (encList encRowPair) encUnary) encUnary
    have hj := snd (encPair (encList encRowPair) encUnary) encUnary
    have hrow : ComputableInPolyTime
        (fun q : (List (List ℤ × ℤ) × ℕ) × ℕ =>
          (List.range q.1.2).map fun col => if decide (col = q.2) then (-1 : ℤ) else 0)
        encS (encList encIntBin) := by
      refine mapWithInput (list := fun q : (List (List ℤ × ℤ) × ℕ) × ℕ => List.range q.1.2)
        (range.comp (hN.comp hp)) ?_
      have hq := fst encS encUnary
      have hcol := snd encS encUnary
      exact (unary_eq' hcol (hj.comp hq)).ite' (const (encOut := encIntBin) (-1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))
    have hb : ComputableInPolyTime
        (fun _ : (List (List ℤ × ℤ) × ℕ) × ℕ => (0 : ℤ)) encS encIntBin := const 0
    fun_prop
  exact (listAppend encLinearInequality).comp (heq.prod hnn)

private lemma polyTime_blpSupportLP :
    ComputableInPolyTime (fun p : (List (List ℤ × ℤ) × ℕ) × ℕ => blpSupportLP p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRowPair) encUnary) encUnary) LPFeasibility.encSystem := by
  unfold blpSupportLP
  let encP := encPair (encList encRowPair) encUnary
  let encS := encPair encP encUnary
  have hp := fst encP encUnary
  have hj := snd encP encUnary
  have hrows := (fst (encList encRowPair) encUnary).comp hp
  have hN := (snd (encList encRowPair) encUnary).comp hp
  have heq : ComputableInPolyTime
      (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
        s.1.1.flatMap fun r =>
          [LinearInequality.mk (r.1 ++ [-r.2]) (0 : ℤ),
           LinearInequality.mk (r.1.map Neg.neg ++ [r.2]) (0 : ℤ)])
      encS LPFeasibility.encSystem := by
    refine flatMapWithInput hrows ?_
    have hr := snd encS encRowPair
    have ha := (fst (encList encIntBin) encIntBin).comp hr
    have hb := (snd (encList encIntBin) encIntBin).comp hr
    have ha1 : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × (List ℤ × ℤ) => q.2.1 ++ [-q.2.2])
        (encPair encS encRowPair) (encList encIntBin) :=
      (listAppend encIntBin).comp
        (ha.prod ((ComputableInPolyTime.cons encIntBin).comp
          ((intBin_neg.comp hb).prod (const (encOut := encList encIntBin) []))))
    have ha2 : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × (List ℤ × ℤ) => q.2.1.map Neg.neg ++ [q.2.2])
        (encPair encS encRowPair) (encList encIntBin) :=
      (listAppend encIntBin).comp
        (((map intBin_neg).comp ha).prod
          ((ComputableInPolyTime.cons encIntBin).comp
            (hb.prod (const (encOut := encList encIntBin) []))))
    have hz : ComputableInPolyTime
        (fun _ : ((List (List ℤ × ℤ) × ℕ) × ℕ) × (List ℤ × ℤ) => (0 : ℤ))
        (encPair encS encRowPair) encIntBin := const 0
    have h1 : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × (List ℤ × ℤ) =>
          LinearInequality.mk (q.2.1 ++ [-q.2.2]) (0 : ℤ))
        (encPair encS encRowPair) encLinearInequality := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × (List ℤ × ℤ) =>
          LinearInequality.mk (q.2.1.map Neg.neg ++ [q.2.2]) (0 : ℤ))
        (encPair encS encRowPair) encLinearInequality := by fun_prop
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.cons encLinearInequality).comp
        (h1.prod ((ComputableInPolyTime.cons encLinearInequality).comp
          (h2.prod (const (encOut := encList encLinearInequality) []))))
  have hnn : ComputableInPolyTime
      (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
        (List.range s.1.2).map fun k =>
          LinearInequality.mk
            (((List.range s.1.2).map fun col => if decide (col = k) then (-1 : ℤ) else 0) ++ [0])
            (0 : ℤ))
      encS LPFeasibility.encSystem := by
    refine mapWithInput (list := fun s : (List (List ℤ × ℤ) × ℕ) × ℕ => List.range s.1.2)
      (range.comp hN) ?_
    let encSK := encPair encS encUnary
    have hs := fst encS encUnary
    have hk := snd encS encUnary
    have hvec : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.2).map fun col => if decide (col = q.2) then (-1 : ℤ) else 0)
        encSK (encList encIntBin) := by
      refine mapWithInput (list := fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × ℕ =>
          List.range q.1.1.2) (range.comp (hN.comp hs)) ?_
      have hq := fst encSK encUnary
      have hcol := snd encSK encUnary
      exact (unary_eq' hcol (hk.comp hq)).ite' (const (encOut := encIntBin) (-1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))
    have hrow : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × ℕ) × ℕ =>
          ((List.range q.1.1.2).map fun col => if decide (col = q.2) then (-1 : ℤ) else 0) ++ [0])
        encSK (encList encIntBin) :=
      (listAppend encIntBin).comp (hvec.prod (const (encOut := encList encIntBin) [(0 : ℤ)]))
    have hz : ComputableInPolyTime
        (fun _ : ((List (List ℤ × ℤ) × ℕ) × ℕ) × ℕ => (0 : ℤ)) encSK encIntBin := const 0
    fun_prop
  have htBound : ComputableInPolyTime
      (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
        LinearInequality.mk (List.replicate s.1.2 (0 : ℤ) ++ [-1]) (-1 : ℤ))
      encS encLinearInequality := by
    have hrow : ComputableInPolyTime
        (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ => List.replicate s.1.2 (0 : ℤ) ++ [-1])
        encS (encList encIntBin) :=
      (listAppend encIntBin).comp
        ((replicate (encA := encIntBin) hN (const (encOut := encIntBin) (0 : ℤ))).prod
          (const (encOut := encList encIntBin) [(-1 : ℤ)]))
    have hb : ComputableInPolyTime
        (fun _ : (List (List ℤ × ℤ) × ℕ) × ℕ => (-1 : ℤ)) encS encIntBin := const (-1)
    fun_prop
  have hzjBound : ComputableInPolyTime
      (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
        LinearInequality.mk
          (((List.range s.1.2).map fun col => if decide (col = s.2) then (-1 : ℤ) else 0) ++ [0])
          (-1 : ℤ))
      encS encLinearInequality := by
    have hvec : ComputableInPolyTime
        (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
          (List.range s.1.2).map fun col => if decide (col = s.2) then (-1 : ℤ) else 0)
        encS (encList encIntBin) := by
      refine mapWithInput (list := fun s : (List (List ℤ × ℤ) × ℕ) × ℕ => List.range s.1.2)
        (range.comp hN) ?_
      have hs := fst encS encUnary
      have hcol := snd encS encUnary
      exact (unary_eq' hcol (hj.comp hs)).ite' (const (encOut := encIntBin) (-1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))
    have hrow : ComputableInPolyTime
        (fun s : (List (List ℤ × ℤ) × ℕ) × ℕ =>
          ((List.range s.1.2).map fun col => if decide (col = s.2) then (-1 : ℤ) else 0) ++ [0])
        encS (encList encIntBin) :=
      (listAppend encIntBin).comp (hvec.prod (const (encOut := encList encIntBin) [(0 : ℤ)]))
    have hb : ComputableInPolyTime
        (fun _ : (List (List ℤ × ℤ) × ℕ) × ℕ => (-1 : ℤ)) encS encIntBin := const (-1)
    fun_prop
  have htail := (ComputableInPolyTime.cons encLinearInequality).comp
    (htBound.prod ((ComputableInPolyTime.cons encLinearInequality).comp (hzjBound.prod (const []))))
  have h12 := (listAppend encLinearInequality).comp (heq.prod hnn)
  exact (listAppend encLinearInequality).comp (h12.prod htail)

private lemma polyTime_blpAffineSys :
    ComputableInPolyTime
      (fun p : (List (List ℤ × ℤ) × ℕ) × List Bool => blpAffineSys p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encRowPair) encUnary) (encList encBool)) encIntLinearSystem := by
  let encP := encPair (encList encRowPair) encUnary
  let encS := encPair encP (encList encBool)
  have hp := fst encP (encList encBool)
  have hmask := snd encP (encList encBool)
  have hrows := (fst (encList encRowPair) encUnary).comp hp
  have hN := (snd (encList encRowPair) encUnary).comp hp
  let mkExtra : ((List (List ℤ × ℤ) × ℕ) × List Bool) → List (List ℤ) := fun s =>
    (List.range s.1.2).map fun j =>
      if s.2.getD j false then List.replicate s.1.2 (0 : ℤ)
      else (List.range s.1.2).map fun col => if decide (col = j) then (1 : ℤ) else 0
  have hextra : ComputableInPolyTime mkExtra encS (encList (encList encIntBin)) := by
    refine mapWithInput (list := fun s : (List (List ℤ × ℤ) × ℕ) × List Bool => List.range s.1.2)
      (range.comp hN) ?_
    let encSJ := encPair encS encUnary
    have hs := fst encS encUnary
    have hj := snd encS encUnary
    have hbit := listGetDWithInput (hmask.comp hs) hj false
    have hrep := replicate (encA := encIntBin) (hN.comp hs) (const (encOut := encIntBin) (0 : ℤ))
    have hunit : ComputableInPolyTime
        (fun q : ((List (List ℤ × ℤ) × ℕ) × List Bool) × ℕ =>
          (List.range q.1.1.2).map fun col => if decide (col = q.2) then (1 : ℤ) else 0)
        encSJ (encList encIntBin) := by
      refine mapWithInput (list := fun q : ((List (List ℤ × ℤ) × ℕ) × List Bool) × ℕ =>
          List.range q.1.1.2) (range.comp (hN.comp hs)) ?_
      have hq := fst encSJ encUnary
      have hcol := snd encSJ encUnary
      exact (unary_eq' hcol (hj.comp hq)).ite' (const (encOut := encIntBin) (1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))
    exact hbit.ite' hrep hunit
  let mkAllRows : ((List (List ℤ × ℤ) × ℕ) × List Bool) → List (List ℤ) :=
    fun s => s.1.1.map Prod.fst ++ mkExtra s
  have hallRows : ComputableInPolyTime mkAllRows encS (encList (encList encIntBin)) :=
    (listAppend (encList encIntBin)).comp
      (((map (fst (encList encIntBin) encIntBin)).comp hrows).prod hextra)
  let mkAllRhs : ((List (List ℤ × ℤ) × ℕ) × List Bool) → List ℤ :=
    fun s => s.1.1.map Prod.snd ++ List.replicate s.1.2 (0 : ℤ)
  have hallRhs : ComputableInPolyTime mkAllRhs encS (encList encIntBin) :=
    (listAppend encIntBin).comp
      (((map (snd (encList encIntBin) encIntBin)).comp hrows).prod
        (replicate (encA := encIntBin) hN (const (encOut := encIntBin) (0 : ℤ))))
  have hnumRows : ComputableInPolyTime (fun s => (mkAllRows s).length) encS encUnary :=
    (length_list (encList encIntBin)).comp hallRows
  have htbl : ComputableInPolyTime
      (fun s => (⟨(mkAllRows s).length, s.1.2, mkAllRows s⟩ : IntTable))
      encS IntTable.enc := by fun_prop
  have hsys : ComputableInPolyTime
      (fun s => IntLinearSystem.mk ⟨(mkAllRows s).length, s.1.2, mkAllRows s⟩ (mkAllRhs s))
      encS encIntLinearSystem := by fun_prop
  exact hsys

/-- For any finite Boolean PCSP template `Γ`, `blpAffineSolve Γ kMax` is computable in deterministic
polynomial time. -/
theorem blpAffineSolve_computableInPolyTime {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ) :
    ComputableInPolyTime (blpAffineSolve Γ kMax) (encCSP encRel encNat) encBool := by
  have hval := CSP.computableInPolyTime_validArity encRel Γ.arity
  have hN : ComputableInPolyTime (fun F : CSP Rel ℕ => blpNumVars kMax F.length)
      (encCSP encRel encNat) encUnary :=
    (polyTime_blpNumVars kMax).comp (length_list (encConstraint encRel encNat))
  have hrows : ComputableInPolyTime (blpEqRows Γ kMax)
      (encCSP encRel encNat) (encList encRowPair) :=
    polyTime_blpEqRows encRel Γ kMax
  have hrowsN := hrows.prod hN
  have hbase : ComputableInPolyTime
      (fun F : CSP Rel ℕ => lpFeasible (blpBaseLP (blpEqRows Γ kMax F) (blpNumVars kMax F.length)))
      (encCSP encRel encNat) encBool := by
    simpa only [Function.comp_def] using
      lpFeasible_computableInPolyTime.comp (polyTime_blpBaseLP.comp hrowsN)
  have hmask : ComputableInPolyTime
      (fun F : CSP Rel ℕ =>
        (List.range (blpNumVars kMax F.length)).map fun j =>
          lpFeasible (blpSupportLP (blpEqRows Γ kMax F) (blpNumVars kMax F.length) j))
      (encCSP encRel encNat) (encList encBool) := by
    refine mapWithInput (list := fun F : CSP Rel ℕ => List.range (blpNumVars kMax F.length))
      (range.comp hN) ?_
    have hF := fst (encCSP encRel encNat) encUnary
    have hj := snd (encCSP encRel encNat) encUnary
    simpa only [Function.comp_def] using lpFeasible_computableInPolyTime.comp
      (polyTime_blpSupportLP.comp ((hrowsN.comp hF).prod hj))
  have haff : ComputableInPolyTime
      (fun F : CSP Rel ℕ =>
        intLinearFeasible (blpAffineSys (blpEqRows Γ kMax F) (blpNumVars kMax F.length)
          ((List.range (blpNumVars kMax F.length)).map fun j =>
            lpFeasible (blpSupportLP (blpEqRows Γ kMax F) (blpNumVars kMax F.length) j))))
      (encCSP encRel encNat) encBool := by
    simpa only [Function.comp_def] using
      intLinearFeasible_computableInPolyTime.comp
        (polyTime_blpAffineSys.comp (hrowsN.prod hmask))
  exact ((polyTime_bool_not hval).ite' (const (encOut := encBool) false)
    ((polyTime_bool_not hbase).ite' (const (encOut := encBool) false) haff)).of_enc_eq fun F => by
      simp [blpAffineSolve]

/-! ### Helper lemmas for indexing and LP / affine characterizations -/

lemma getD_map_range_blp {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

lemma blpXIdx_lt {kMax m i p b : ℕ} (hi : i < m) (hp : p < kMax) (hb : b < 2) :
    blpXIdx kMax i p b < 2 * m * kMax := by
  unfold blpXIdx
  have h1 : i * kMax + p < m * kMax := by
    calc i * kMax + p < i * kMax + kMax := Nat.add_lt_add_left hp _
      _ = (i + 1) * kMax := by ring
      _ ≤ m * kMax := Nat.mul_le_mul_right kMax hi
  have h2 : 2 * m * kMax = 2 * (m * kMax) := by ring
  omega

lemma blpXIdx_lt_N {kMax m i p b : ℕ} (hi : i < m) (hp : p < kMax) (hb : b < 2) :
    blpXIdx kMax i p b < blpNumVars kMax m :=
  lt_of_lt_of_le (blpXIdx_lt hi hp hb) (Nat.le_add_right _ _)

lemma blpLIdx_lt_N {kMax m i t : ℕ} (hi : i < m) (ht : t < 2 ^ kMax) :
    blpLIdx kMax m i t < blpNumVars kMax m := by
  unfold blpLIdx blpNumVars
  have h1 : i * 2 ^ kMax + t < m * 2 ^ kMax := by
    calc i * 2 ^ kMax + t < i * 2 ^ kMax + 2 ^ kMax := Nat.add_lt_add_left ht _
      _ = (i + 1) * 2 ^ kMax := by ring
      _ ≤ m * 2 ^ kMax := Nat.mul_le_mul_right (2 ^ kMax) hi
  omega

lemma blpXIdx_ne_blpLIdx {kMax m i p b i' t : ℕ}
    (hi : i < m) (hp : p < kMax) (hb : b < 2) :
    blpXIdx kMax i p b ≠ blpLIdx kMax m i' t := by
  have h1 := blpXIdx_lt hi hp hb
  unfold blpLIdx
  omega

lemma blpLIdx_inj_t {kMax m i t₁ t₂ : ℕ}
    (h : blpLIdx kMax m i t₁ = blpLIdx kMax m i t₂) : t₁ = t₂ := by
  unfold blpLIdx at h; omega

lemma satTuples_length_le {Rel : Type} (Γ : BooleanPCSPTemplate Rel) {kMax : ℕ}
    (hk : ∀ r : Rel, Γ.arity r ≤ kMax) (r : Rel) :
    (satTuples Γ r).length ≤ 2 ^ kMax := by
  unfold satTuples
  calc ((BitString.enumList (Γ.arity r)).filter (Γ.semA r)).length
      ≤ (BitString.enumList (Γ.arity r)).length := List.length_filter_le _ _
    _ = 2 ^ (Γ.arity r) := BitString.length_enumList _
    _ ≤ 2 ^ kMax := Nat.pow_le_pow_right (by omega) (hk r)

lemma mem_satTuples_iff {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (r : Rel) (w : List Bool) :
    w ∈ satTuples Γ r ↔ w.length = Γ.arity r ∧ Γ.semA r w = true := by
  simp [satTuples, BitString.mem_enumList]

lemma blpEqRows_length {Rel : Type} (Γ : BooleanPCSPTemplate Rel) (kMax : ℕ)
    (F : CSP Rel ℕ) {r : List ℤ × ℤ} (hr : r ∈ blpEqRows Γ kMax F) :
    r.1.length = blpNumVars kMax F.length := by
  unfold blpEqRows at hr
  simp only [List.mem_append] at hr
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · unfold xNormRows at hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; simp
  · unfold xMatchRows at hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; simp
  · unfold lNormRows at hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨_, _, rfl⟩; simp
  · unfold lUnusedRows at hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; simp
  · unfold margRows at hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨_, _, _, _, _, _, rfl⟩; simp

lemma lpBase_iff {rows : List (List ℤ × ℤ)} {N : ℕ}
    (hlen : ∀ r ∈ rows, r.1.length = N) :
    blpBaseLP rows N ∈ LPFeasibility ↔
      ∃ z : Fin N → ℚ, (∀ j, 0 ≤ z j) ∧
        ∀ r ∈ rows, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col = r.2 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x j.1, fun j => ?_, fun r hr => ?_⟩
    · have hmem : LinearInequality.mk
          ((List.range N).map fun col => if decide (col = j.1) then (-1 : ℤ) else 0) (0 : ℤ) ∈
          blpBaseLP rows N := by
        unfold blpBaseLP
        exact List.mem_append_right _ (List.mem_map.2 ⟨j.1, List.mem_range.2 j.2, rfl⟩)
      have hle := hx _ hmem
      simp only [List.length_map, List.length_range] at hle
      have hsum : ∑ col ∈ Finset.range N,
          ((((List.range N).map fun c => if decide (c = j.1) then (-1 : ℤ) else 0).getD col 0 :
            ℤ) : ℚ) * x col = -x j.1 := by
        calc _ = ∑ col ∈ Finset.range N, if col = j.1 then -x col else 0 := by
                refine Finset.sum_congr rfl fun col hcol => ?_
                rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hcol)]
                by_cases hc : col = j.1 <;> simp [hc]
          _ = -x j.1 := by simp [Finset.mem_range.2 j.2]
      rw [hsum] at hle
      push_cast at hle; linarith
    · have h1 : LinearInequality.mk r.1 r.2 ∈ blpBaseLP rows N := by
        unfold blpBaseLP
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, by simp⟩)
      have h2 : LinearInequality.mk (r.1.map Neg.neg) (-r.2) ∈ blpBaseLP rows N := by
        unfold blpBaseLP
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨r, hr, by simp⟩)
      have hle1 := hx _ h1
      have hle2 := hx _ h2
      have hrl := hlen r hr
      rw [hrl] at hle1
      simp only [List.length_map, hrl] at hle2
      have hneg : ∑ col ∈ Finset.range N,
          (((r.1.map Neg.neg).getD col 0 : ℤ) : ℚ) * x col =
          -(∑ col ∈ Finset.range N, ((r.1.getD col 0 : ℤ) : ℚ) * x col) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun col hcol => ?_
        have hc : col < r.1.length := hrl.symm ▸ Finset.mem_range.1 hcol
        rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map,
          List.getD_eq_getElem _ _ hc]
        simp
      rw [hneg] at hle2
      have heq_range : ∑ col ∈ Finset.range N, ((r.1.getD col 0 : ℤ) : ℚ) * x col = r.2 := by
        push_cast at hle2; linarith
      rw [← heq_range, ← Fin.sum_univ_eq_sum_range]
  · rintro ⟨z, hz_nn, hz_eq⟩
    refine ⟨fun j => if hj : j < N then z ⟨j, hj⟩ else 0, fun c hc => ?_⟩
    unfold blpBaseLP at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rw [List.mem_flatMap] at hc
      rcases hc with ⟨r, hr, hmem⟩
      have hrl := hlen r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hrl]
        have hsum : ∑ col ∈ Finset.range N,
            ((r.1.getD col 0 : ℤ) : ℚ) * (if h : col < N then z ⟨col, h⟩ else 0) =
            ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun col _ => by simp [col.2]
        rw [hsum, hz_eq r hr]
      · simp only [List.length_map, hrl]
        have hsum : ∑ col ∈ Finset.range N,
            (((r.1.map Neg.neg).getD col 0 : ℤ) : ℚ) *
              (if h : col < N then z ⟨col, h⟩ else 0) =
            -(∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col) := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun col _ => ?_
          have hc' : col.1 < r.1.length := hrl.symm ▸ col.2
          rw [List.getD_eq_getElem _ _ (by simp [hc']), List.getElem_map,
            List.getD_eq_getElem _ _ hc']
          simp [col.2]
        rw [hsum, hz_eq r hr]
        push_cast; linarith
    · rw [List.mem_map] at hc
      rcases hc with ⟨j, hj, rfl⟩
      have hjN : j < N := List.mem_range.1 hj
      simp only [List.length_map, List.length_range]
      have hsum : ∑ col ∈ Finset.range N,
          ((((List.range N).map fun c => if decide (c = j) then (-1 : ℤ) else 0).getD col 0 :
            ℤ) : ℚ) * (if h : col < N then z ⟨col, h⟩ else 0) = -z ⟨j, hjN⟩ := by
        calc _ = ∑ col ∈ Finset.range N, if col = j then -z ⟨j, hjN⟩ else 0 := by
                refine Finset.sum_congr rfl fun col hcol => ?_
                rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hcol)]
                by_cases h1 : col = j
                · subst h1; simp [hjN]
                · simp [h1]
          _ = -z ⟨j, hjN⟩ := by simp [Finset.mem_range.2 hjN]
      rw [hsum]
      have := hz_nn ⟨j, hjN⟩
      push_cast; linarith

lemma lpSupport_iff {rows : List (List ℤ × ℤ)} {N j : ℕ}
    (hlen : ∀ r ∈ rows, r.1.length = N) (hj : j < N) :
    blpSupportLP rows N j ∈ LPFeasibility ↔
      ∃ z : Fin N → ℚ, (∀ k, 0 ≤ z k) ∧ 0 < z ⟨j, hj⟩ ∧
        ∀ r ∈ rows, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col = r.2 := by
  have hsum_append : ∀ (a : List ℤ) (b : ℤ) (x : ℕ → ℚ), a.length = N →
      ∑ col ∈ Finset.range (a ++ [b]).length, (((a ++ [b]).getD col 0 : ℤ) : ℚ) * x col =
        (∑ col : Fin N, (a.getD col.1 0 : ℚ) * x col.1) + (b : ℚ) * x N := by
    intro a b x ha
    rw [List.length_append, ha, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_append_left (ha.symm ▸ col.2),
        List.getD_eq_getElem _ _ (ha.symm ▸ col.2)]
    · rw [List.getD_eq_getElem _ _ (by simp [ha]),
        List.getElem_append_right (by omega)]
      simp [ha]
  constructor
  · rintro ⟨x, hx⟩
    have ht_ge1 : (1 : ℚ) ≤ x N := by
      have hmem : LinearInequality.mk (List.replicate N (0 : ℤ) ++ [-1]) (-1 : ℤ) ∈
          blpSupportLP rows N j := by
        unfold blpSupportLP; simp
      have hle := hx _ hmem
      rw [hsum_append _ _ _ (List.length_replicate)] at hle
      have hz0 : ∑ col : Fin N, ((List.replicate N (0 : ℤ)).getD col.1 0 : ℚ) * x col.1 = 0 := by
        refine Finset.sum_eq_zero fun col _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [col.2]), List.getElem_replicate]
        simp
      rw [hz0] at hle
      push_cast at hle; linarith
    have ht_pos : (0 : ℚ) < x N := by linarith
    have hzj_ge1 : (1 : ℚ) ≤ x j := by
      have hmem : LinearInequality.mk
          (((List.range N).map fun col => if decide (col = j) then (-1 : ℤ) else 0) ++ [0])
          (-1 : ℤ) ∈ blpSupportLP rows N j := by
        unfold blpSupportLP; simp
      have hle := hx _ hmem
      rw [hsum_append _ _ _ (by simp)] at hle
      have hsum : ∑ col : Fin N,
          ((((List.range N).map fun c => if decide (c = j) then (-1 : ℤ) else 0).getD col.1 0 :
            ℤ) : ℚ) * x col.1 = -x j := by
        calc _ = ∑ col : Fin N, if col = ⟨j, hj⟩ then -x col.1 else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = j
                · have hc : col = ⟨j, hj⟩ := Fin.ext h
                  simp [hc]
                · have hc : col ≠ ⟨j, hj⟩ := fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = -x j := by simp
      rw [hsum] at hle
      push_cast at hle; linarith
    refine ⟨fun k => x k.1 / x N, fun k => ?_, div_pos (by linarith) ht_pos, fun r hr => ?_⟩
    · have hmem : LinearInequality.mk
          (((List.range N).map fun col => if decide (col = k.1) then (-1 : ℤ) else 0) ++ [0])
          (0 : ℤ) ∈ blpSupportLP rows N j := by
        unfold blpSupportLP
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨k.1, List.mem_range.2 k.2, rfl⟩))
      have hle := hx _ hmem
      rw [hsum_append _ _ _ (by simp)] at hle
      have hsum : ∑ col : Fin N,
          ((((List.range N).map fun c => if decide (c = k.1) then (-1 : ℤ) else 0).getD col.1 0 :
            ℤ) : ℚ) * x col.1 = -x k.1 := by
        calc _ = ∑ col : Fin N, if col = k then -x col.1 else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = k.1
                · have hc : col = k := Fin.ext h
                  simp [hc]
                · have hc : col ≠ k := fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = -x k.1 := by simp
      rw [hsum] at hle
      exact div_nonneg (by push_cast at hle; linarith) ht_pos.le
    · have h1 : LinearInequality.mk (r.1 ++ [-r.2]) (0 : ℤ) ∈ blpSupportLP rows N j := by
        unfold blpSupportLP
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨r, hr, by simp⟩))
      have h2 : LinearInequality.mk (r.1.map Neg.neg ++ [r.2]) (0 : ℤ) ∈
          blpSupportLP rows N j := by
        unfold blpSupportLP
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨r, hr, by simp⟩))
      have hle1 := hx _ h1
      have hle2 := hx _ h2
      have hrl := hlen r hr
      rw [hsum_append _ _ _ hrl] at hle1
      rw [hsum_append _ _ _ (by simp [hrl])] at hle2
      have hneg : ∑ col : Fin N, (((r.1.map Neg.neg).getD col.1 0 : ℤ) : ℚ) * x col.1 =
          -(∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * x col.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun col _ => ?_
        have hc : col.1 < r.1.length := hrl.symm ▸ col.2
        rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map,
          List.getD_eq_getElem _ _ hc]
        simp
      rw [hneg] at hle2
      have heq_t : ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * x col.1 = (r.2 : ℚ) * x N := by
        push_cast at hle1 hle2; linarith
      calc ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * (x col.1 / x N)
          = (∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * x col.1) / x N := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((r.2 : ℚ) * x N) / x N := by rw [heq_t]
        _ = (r.2 : ℚ) := mul_div_cancel_right₀ _ ht_pos.ne'
  · rintro ⟨z, hz_nn, hzj_pos, hz_eq⟩
    let t : ℚ := max 1 (1 / z ⟨j, hj⟩)
    have ht1 : (1 : ℚ) ≤ t := le_max_left _ _
    have ht_inv : 1 / z ⟨j, hj⟩ ≤ t := le_max_right _ _
    have ht_pos : (0 : ℚ) < t := by linarith
    refine ⟨fun col => if h : col < N then t * z ⟨col, h⟩ else if col = N then t else 0,
      fun c hc => ?_⟩
    unfold blpSupportLP at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | hc) | (rfl | rfl)
    · rw [List.mem_flatMap] at hc
      rcases hc with ⟨r, hr, hmem⟩
      have hrl := hlen r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hsum_append _ _ _ hrl]
        have hsum : ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) *
            (if h : col.1 < N then t * z ⟨col.1, h⟩ else if col.1 = N then t else 0) =
            t * ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by simp [col.2]; ring
        rw [hsum, hz_eq r hr]
        simp; linarith
      · rw [hsum_append _ _ _ (by simp [hrl])]
        have hsum : ∑ col : Fin N, (((r.1.map Neg.neg).getD col.1 0 : ℤ) : ℚ) *
            (if h : col.1 < N then t * z ⟨col.1, h⟩ else if col.1 = N then t else 0) =
            -(t * ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun col _ => ?_
          have hc' : col.1 < r.1.length := hrl.symm ▸ col.2
          rw [List.getD_eq_getElem _ _ (by simp [hc']), List.getElem_map,
            List.getD_eq_getElem _ _ hc']
          simp [col.2]; ring
        rw [hsum, hz_eq r hr]
        simp; linarith
    · rw [List.mem_map] at hc
      rcases hc with ⟨k, hk, rfl⟩
      have hkN : k < N := List.mem_range.1 hk
      rw [hsum_append _ _ _ (by simp)]
      have hsum : ∑ col : Fin N,
          ((((List.range N).map fun c => if decide (c = k) then (-1 : ℤ) else 0).getD col.1 0 :
            ℤ) : ℚ) * (if h : col.1 < N then t * z ⟨col.1, h⟩ else if col.1 = N then t else 0) =
          -(t * z ⟨k, hkN⟩) := by
        calc _ = ∑ col : Fin N, if col = ⟨k, hkN⟩ then -(t * z ⟨k, hkN⟩) else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = k
                · have hc : col = ⟨k, hkN⟩ := Fin.ext h
                  subst hc; simp [hkN]
                · have hc : col ≠ ⟨k, hkN⟩ := fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = -(t * z ⟨k, hkN⟩) := by simp
      rw [hsum]
      have hnn := mul_nonneg ht_pos.le (hz_nn ⟨k, hkN⟩)
      simp; linarith
    · rw [hsum_append _ _ _ List.length_replicate]
      have hz0 : ∑ col : Fin N, ((List.replicate N (0 : ℤ)).getD col.1 0 : ℚ) *
          (if h : col.1 < N then t * z ⟨col.1, h⟩ else if col.1 = N then t else 0) = 0 := by
        refine Finset.sum_eq_zero fun col _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [col.2]), List.getElem_replicate]
        simp
      rw [hz0]; simp; linarith
    · rw [hsum_append _ _ _ (by simp)]
      have hsum : ∑ col : Fin N,
          ((((List.range N).map fun c => if decide (c = j) then (-1 : ℤ) else 0).getD col.1 0 :
            ℤ) : ℚ) * (if h : col.1 < N then t * z ⟨col.1, h⟩ else if col.1 = N then t else 0) =
          -(t * z ⟨j, hj⟩) := by
        calc _ = ∑ col : Fin N, if col = ⟨j, hj⟩ then -(t * z ⟨j, hj⟩) else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = j
                · have hc : col = ⟨j, hj⟩ := Fin.ext h
                  subst hc; simp [hj]
                · have hc : col ≠ ⟨j, hj⟩ := fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = -(t * z ⟨j, hj⟩) := by simp
      rw [hsum]
      have hge1 : 1 ≤ t * z ⟨j, hj⟩ := by
        calc (1 : ℚ) = (1 / z ⟨j, hj⟩) * z ⟨j, hj⟩ := by field_simp
          _ ≤ t * z ⟨j, hj⟩ := mul_le_mul_of_nonneg_right ht_inv hzj_pos.le
      simp; linarith

lemma affineSys_iff {rows : List (List ℤ × ℤ)} {N : ℕ} {suppMask : List Bool} :
    blpAffineSys rows N suppMask ∈ IntLinearFeasibility ↔
      ∃ μ : Fin N → ℤ,
        (∀ r ∈ rows, ∑ col : Fin N, r.1.getD col.1 0 * μ col = r.2) ∧
        (∀ j : Fin N, suppMask.getD j.1 false = false → μ j = 0) := by
  let extraRows : List (List ℤ) := (List.range N).map fun j =>
    if suppMask.getD j false then List.replicate N (0 : ℤ)
    else (List.range N).map fun col => if decide (col = j) then (1 : ℤ) else 0
  have hrow_left : ∀ idx (hidx : idx < rows.length),
      (rows.map Prod.fst ++ extraRows).getD idx [] = rows[idx].1 := fun idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp [extraRows]; omega),
      List.getElem_append_left (by simp [hidx]), List.getElem_map]
  have hrhs_left : ∀ idx (hidx : idx < rows.length),
      (rows.map Prod.snd ++ List.replicate N (0 : ℤ)).getD idx 0 = rows[idx].2 := fun idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp [hidx]), List.getElem_map]
  have hrow_right : ∀ j (hj : j < N),
      (rows.map Prod.fst ++ extraRows).getD (rows.length + j) [] =
        if suppMask.getD j false then List.replicate N (0 : ℤ)
        else (List.range N).map fun col => if decide (col = j) then (1 : ℤ) else 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [extraRows]; omega),
      List.getElem_append_right (by simp)]
    simp only [extraRows, List.length_map, Nat.add_sub_cancel_left, List.getElem_map,
      List.getElem_range]
  have hrhs_right : ∀ j (hj : j < N),
      (rows.map Prod.snd ++ List.replicate N (0 : ℤ)).getD (rows.length + j) 0 = 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_replicate]
  constructor
  · rintro ⟨μ, hμ⟩
    let μ' : Fin N → ℤ := μ
    refine ⟨μ', fun r hr => ?_, fun j hj => ?_⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
      have hrow_lt : idx < (blpAffineSys rows N suppMask).matrix.numRows := by
        simp [blpAffineSys]; omega
      have heq := congrFun hμ ⟨idx, hrow_lt⟩
      simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply, RowTable.entry,
        blpAffineSys] at heq
      change ∑ col : Fin N, ((rows.map Prod.fst ++ extraRows).getD idx []).getD col.1 0 * μ' col =
        (rows.map Prod.snd ++ List.replicate N (0 : ℤ)).getD idx 0 at heq
      rw [hrow_left idx hidx, hrhs_left idx hidx] at heq
      exact heq
    · have hrow_lt : rows.length + j.1 < (blpAffineSys rows N suppMask).matrix.numRows := by
        simp [blpAffineSys]
      have heq := congrFun hμ ⟨rows.length + j.1, hrow_lt⟩
      simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply, RowTable.entry,
        blpAffineSys] at heq
      change ∑ col : Fin N,
        ((rows.map Prod.fst ++ extraRows).getD (rows.length + j.1) []).getD col.1 0 * μ' col =
        (rows.map Prod.snd ++ List.replicate N (0 : ℤ)).getD (rows.length + j.1) 0 at heq
      rw [hrow_right j.1 j.2, hrhs_right j.1 j.2, hj] at heq
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      have hsum : ∑ col : Fin N,
          (((List.range N).map fun c => if decide (c = j.1) then (1 : ℤ) else 0).getD col.1 0) *
            μ' col = μ' j := by
        calc _ = ∑ col : Fin N, if col = j then μ' col else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = j.1
                · have hc : col = j := Fin.ext h
                  simp [hc]
                · have hc : col ≠ j := fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = μ' j := by simp
      rw [hsum] at heq
      exact heq
  · rintro ⟨μ, hrows, hzero⟩
    refine ⟨μ, ?_⟩
    ext row
    change ∑ col : Fin N, ((rows.map Prod.fst ++ extraRows).getD row.1 []).getD col.1 0 * μ col =
      (rows.map Prod.snd ++ List.replicate N (0 : ℤ)).getD row.1 0
    by_cases hlt : row.1 < rows.length
    · rw [hrow_left row.1 hlt, hrhs_left row.1 hlt]
      exact hrows rows[row.1] (List.getElem_mem hlt)
    · have hrow_lt : row.1 < rows.length + N := by
        have := row.2; simp [blpAffineSys] at this; omega
      have hjN : row.1 - rows.length < N := by omega
      have hidx_eq : row.1 = rows.length + (row.1 - rows.length) := by omega
      rw [hidx_eq, hrow_right (row.1 - rows.length) hjN, hrhs_right (row.1 - rows.length) hjN]
      cases hm : suppMask.getD (row.1 - rows.length) false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ∑ col : Fin N,
              (((List.range N).map fun c =>
                if decide (c = row.1 - rows.length) then (1 : ℤ) else 0).getD col.1 0) * μ col
            = ∑ col : Fin N, if col = ⟨row.1 - rows.length, hjN⟩ then μ col else 0 := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                by_cases h : col.1 = row.1 - rows.length
                · have hc : col = ⟨row.1 - rows.length, hjN⟩ := Fin.ext h
                  simp [hc]
                · have hc : col ≠ ⟨row.1 - rows.length, hjN⟩ :=
                    fun hEq => h (congrArg Fin.val hEq)
                  simp [h, hc]
          _ = μ ⟨row.1 - rows.length, hjN⟩ := by simp
          _ = 0 := hzero ⟨row.1 - rows.length, hjN⟩ hm
      · simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun col _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [col.2]), List.getElem_replicate, zero_mul]

end

end Papers.lipics_icalp_2021_37
