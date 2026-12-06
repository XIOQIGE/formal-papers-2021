module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.PolyTimePV1ToPV2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time `(PV2*) → (PV1)` and `(PV2) → (PV1)` (`arXiv:2110.05644`, Theorem 2)

Formalizes Algorithm 1 (`alg:find nonpositive minor`, `main.tex` L852–883) and Corollary 1
(`main.tex` L813–818) as genuine multi-tape Turing machine polynomial-time reductions
(`Turing.MultiTapeTM.ComputableInPolyTime`) with an unconditional common-denominator bit-length
invariant across all `n` reduction rounds and exact correctness proofs.

## Main definitions

* `vecNorm`, `reduceAtPos`, `pv2StarStep`, `pv2StarToPV1`, `pv2ToPV1`.

## Main results

* `pv2StarToPV1_computableInPolyTime`, `pv2StarToPV1_spec`: Theorem 2 / Algorithm 1.
* `pv2ToPV1_computableInPolyTime`, `pv2ToPV1_spec`: Corollary 1 + Theorem 2.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

private theorem getD_map_range_p2 {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem getD_map_p2 {α β : Type*} (f : α → β) (l : List α) (d : β) {i : ℕ}
    (hi : i < l.length) :
    (l.map f).getD i d = f (l[i]'hi) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]

/-! ### Theorem 2 / Algorithm 1 (`(PV2*) → (PV1)` and `(PV2) → (PV1)`) -/

section PV2ToPV1

/-- Normalize a rational vector list to length `n`. -/
@[expose] def vecNorm (n : ℕ) (x : List ℚ) : List ℚ :=
  (List.range n).map fun j ↦ x.getD j 0

theorem vecNorm_length (n : ℕ) (x : List ℚ) : (vecNorm n x).length = n := by
  simp [vecNorm]

theorem vecNorm_getD (n : ℕ) (x : List ℚ) {i : ℕ} (hi : i < n) :
    (vecNorm n x).getD i 0 = x.getD i 0 := by
  unfold vecNorm
  exact getD_map_range_p2 _ 0 hi

theorem vecNorm_getElem (n : ℕ) (x : List ℚ) {i : ℕ} (hi : i < (vecNorm n x).length) :
    (vecNorm n x)[i] = x.getD i 0 := by
  simp [vecNorm]

theorem vecOfList_vecNorm (n : ℕ) (x : List ℚ) :
    vecOfList n (vecNorm n x) = vecOfList n x := by
  ext i
  rw [vecOfList_apply, vecOfList_apply, vecNorm_getD _ _ i.isLt]

/-- Single candidate reduction of `(M, mask, x)` along local index `pos` (`main.tex` L822–825). -/
@[expose] def reduceAtPos (M : RatTable) (mask : List Bool) (x : List ℚ) (pos : ℕ) : List ℚ :=
  let n := M.numRows
  let idxs := selectedIndices n mask
  let k := idxs.length
  let b := ratSolveVec (principalSubtable M mask) (unitList k pos)
  let xSub := idxs.map fun r ↦ x.getD r 0
  (findMinRatioIdx k xSub b).elim (vecNorm n x) fun kPos ↦
    let θ := xSub.getD kPos 0 / b.getD kPos 0
    let ySub := (List.range k).map fun j ↦ xSub.getD j 0 - θ * b.getD j 0
    liftSubVec n idxs ySub

/-- One round of Algorithm 1 (`alg:find nonpositive minor`, `main.tex` L852–883). -/
@[expose] def pv2StarStep (M : RatTable) (st : List Bool × List ℚ) : List Bool × List ℚ :=
  let n := M.numRows
  let mask := maskNorm n st.1
  let x := vecNorm n st.2
  if principalMinorSign M mask ≤ 0 then
    (mask, x)
  else
    let optErase := (List.range n).find? fun i ↦
      mask.getD i false && decide (principalMinorSign M (maskErase n mask i) ≤ 0)
    optErase.elim
      (let k := (selectedIndices n mask).length
       let optPos := (List.range k).find? fun pos ↦
         let y := reduceAtPos M mask x pos
         (List.range n).any fun j ↦ decide (0 < y.getD j 0)
       optPos.elim (mask, x) fun pos ↦
         let y := reduceAtPos M mask x pos
         (maskPosSupp n y, y))
      fun i ↦ (maskErase n mask i, x)

/-- **Theorem 2 / Algorithm 1 (`alg:find nonpositive minor`, `main.tex` L852–883)** executable
algorithm converting `(PV2*)` into `(PV1)`. -/
@[expose] def pv2StarToPV1 (p : RatTable × List ℚ) : List Bool :=
  ((pv2StarStep p.1)^[p.1.numRows] (maskPosSupp p.1.numRows p.2, vecNorm p.1.numRows p.2)).1

/-- **Corollary 1 + Theorem 2 (`main.tex` L813–883)** executable algorithm converting `(PV2)` into
`(PV1)` via signature conjugation `D M D` and `pv2StarToPV1`. -/
@[expose] def pv2ToPV1 (p : RatTable × List ℚ) : List Bool :=
  let M' := ratSignConjugate p.1 p.2
  let x' := (List.range p.1.numRows).map fun i ↦
    if p.2.getD i 0 < 0 then -(p.2.getD i 0) else p.2.getD i 0
  pv2StarToPV1 (M', x')

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- `vecNorm` is computable in polynomial time. -/
@[fun_prop]
theorem vecNorm_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {x : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ vecNorm (n a) (x a)) encIn (encList encRat) :=
  mapWithInput (unary_range' hn) (listGetDWithInput (hx.comp (fst encIn encUnary))
    (snd encIn encUnary) 0)

private theorem reduceAtPos_base :
    ComputableInPolyTime
      (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦ reduceAtPos p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary)
      (encList encRat) := by
  let encP := encPair (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary
  have hMP : ComputableInPolyTime (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦ p.1.1.1)
      encP RatTable.enc :=
    (fst RatTable.enc encBits).comp ((fst (encPair RatTable.enc encBits) (encList encRat)).comp
      (fst (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary))
  have hmP : ComputableInPolyTime (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦ p.1.1.2)
      encP encBits :=
    (snd RatTable.enc encBits).comp ((fst (encPair RatTable.enc encBits) (encList encRat)).comp
      (fst (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary))
  have hxP : ComputableInPolyTime (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦ p.1.2)
      encP (encList encRat) :=
    (snd (encPair RatTable.enc encBits) (encList encRat)).comp
      (fst (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary)
  have hposP : ComputableInPolyTime (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦ p.2)
      encP encUnary :=
    snd (encPair (encPair RatTable.enc encBits) (encList encRat)) encUnary
  have hnrP : ComputableInPolyTime (fun p : ((RatTable × List Bool) × List ℚ) × ℕ ↦
      p.1.1.1.numRows) encP encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hMP
  let idxsOf : ((RatTable × List Bool) × List ℚ) × ℕ → List ℕ :=
    fun p ↦ selectedIndices p.1.1.1.numRows p.1.1.2
  let bOf : ((RatTable × List Bool) × List ℚ) × ℕ → List ℚ :=
    fun p ↦ ratSolveVec (principalSubtable p.1.1.1 p.1.1.2) (unitList (idxsOf p).length p.2)
  let xSubOf : ((RatTable × List Bool) × List ℚ) × ℕ → List ℚ :=
    fun p ↦ (idxsOf p).map fun r ↦ p.1.2.getD r 0
  have hidxs : ComputableInPolyTime idxsOf encP (encList encUnary) :=
    selectedIndices_poly hnrP hmP
  have hkP : ComputableInPolyTime (fun p ↦ (idxsOf p).length) encP encUnary :=
    (length_list encUnary).comp hidxs
  have hb : ComputableInPolyTime bOf encP (encList encRat) :=
    ratSolveVec_poly (principalSubtable_poly hMP hmP) (unitList_poly hkP hposP)
  have hxSub : ComputableInPolyTime xSubOf encP (encList encRat) :=
    mapWithInput hidxs (listGetDWithInput (hxP.comp (fst encP encUnary)) (snd encP encUnary) 0)
  have hfind : ComputableInPolyTime
      (fun p ↦ findMinRatioIdx (idxsOf p).length (xSubOf p) (bOf p)) encP (encOption encUnary) :=
    findMinRatioIdx_poly hkP hxSub hb
  have hbody : ComputableInPolyTime
      (fun q : (((RatTable × List Bool) × List ℚ) × ℕ) × ℕ ↦
        let θ := (xSubOf q.1).getD q.2 0 / (bOf q.1).getD q.2 0
        let ySub := (List.range (idxsOf q.1).length).map fun j ↦
          (xSubOf q.1).getD j 0 - θ * (bOf q.1).getD j 0
        liftSubVec q.1.1.1.1.numRows (idxsOf q.1) ySub)
      (encPair encP encUnary) (encList encRat) := by
    let θOf : ((((RatTable × List Bool) × List ℚ) × ℕ) × ℕ) → ℚ :=
      fun q ↦ (xSubOf q.1).getD q.2 0 / (bOf q.1).getD q.2 0
    have hθ : ComputableInPolyTime θOf (encPair encP encUnary) encRat :=
      rat_div' (listGetDWithInput (hxSub.comp (fst encP encUnary)) (snd encP encUnary) 0)
        (listGetDWithInput (hb.comp (fst encP encUnary)) (snd encP encUnary) 0)
    have hySub : ComputableInPolyTime
        (fun q : (((RatTable × List Bool) × List ℚ) × ℕ) × ℕ ↦
          (List.range (idxsOf q.1).length).map fun j ↦
            (xSubOf q.1).getD j 0 - θOf q * (bOf q.1).getD j 0)
        (encPair encP encUnary) (encList encRat) := by
      refine mapWithInput (unary_range' (hkP.comp (fst encP encUnary))) ?_
      refine rat_sub'
        (listGetDWithInput (hxSub.comp ((fst encP encUnary).comp (fst _ _))) (snd _ _) 0)
        (rat_mul' (hθ.comp (fst _ _))
          (listGetDWithInput (hb.comp ((fst encP encUnary).comp (fst _ _))) (snd _ _) 0))
    exact liftSubVec_poly (hnrP.comp (fst encP encUnary)) (hidxs.comp (fst encP encUnary)) hySub
  exact (optionElimWithInput hfind (vecNorm_poly hnrP hxP) hbody).of_enc_eq fun _ ↦ rfl

private theorem reduceAtPos_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {mask : α → List Bool} {x : α → List ℚ} {pos : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hm : ComputableInPolyTime mask encIn encBits)
    (hx : ComputableInPolyTime x encIn (encList encRat))
    (hpos : ComputableInPolyTime pos encIn encUnary) :
    ComputableInPolyTime (fun a ↦ reduceAtPos (M a) (mask a) (x a) (pos a))
      encIn (encList encRat) :=
  (reduceAtPos_base.comp (((hM.prod hm).prod hx).prod hpos)).of_enc_eq fun _ ↦ rfl

private theorem pv2StarStep_poly :
    ComputableInPolyTime (fun p : RatTable × (List Bool × List ℚ) ↦ pv2StarStep p.1 p.2)
      (encPair RatTable.enc (encPair encBits (encList encRat)))
      (encPair encBits (encList encRat)) := by
  let encS := encPair RatTable.enc (encPair encBits (encList encRat))
  let maskOf : RatTable × (List Bool × List ℚ) → List Bool := fun p ↦ maskNorm p.1.numRows p.2.1
  let xOf : RatTable × (List Bool × List ℚ) → List ℚ := fun p ↦ vecNorm p.1.numRows p.2.2
  have hnrS : ComputableInPolyTime (fun p : RatTable × (List Bool × List ℚ) ↦ p.1.numRows)
      encS encUnary := by fun_prop
  have hmask : ComputableInPolyTime maskOf encS encBits :=
    maskNorm_poly hnrS ((fst encBits (encList encRat)).comp (snd RatTable.enc _))
  have hx : ComputableInPolyTime xOf encS (encList encRat) :=
    vecNorm_poly hnrS ((snd encBits (encList encRat)).comp (snd RatTable.enc _))
  have hcond : ComputableInPolyTime
      (fun p : RatTable × (List Bool × List ℚ) ↦ decide (principalMinorSign p.1 (maskOf p) ≤ 0))
      encS encBool :=
    intBin_le' (principalMinorSign_poly (fst _ _) hmask) (.const 0)
  have hoptErase : ComputableInPolyTime
      (fun p : RatTable × (List Bool × List ℚ) ↦
        (List.range p.1.numRows).find? fun i ↦
          (maskOf p).getD i false &&
            decide (principalMinorSign p.1 (maskErase p.1.numRows (maskOf p) i) ≤ 0))
      encS (encOption encUnary) := by
    refine findWithInput (unary_range' hnrS) ?_
    exact bool_and.comp
      ((bitsGetDWithInput (hmask.comp (fst encS encUnary)) (snd encS encUnary) false).prod
        (intBin_le' (principalMinorSign_poly ((fst _ _).comp (fst encS encUnary))
          (maskErase_poly (hnrS.comp (fst encS encUnary)) (hmask.comp (fst encS encUnary))
            (snd encS encUnary)))
          (.const 0)))
  have hyQ : ComputableInPolyTime
      (fun q : (RatTable × (List Bool × List ℚ)) × ℕ ↦
        reduceAtPos q.1.1 (maskOf q.1) (xOf q.1) q.2)
      (encPair encS encUnary) (encList encRat) :=
    reduceAtPos_poly ((fst _ _).comp (fst encS encUnary)) (hmask.comp (fst encS encUnary))
      (hx.comp (fst encS encUnary)) (snd encS encUnary)
  have hoptPos : ComputableInPolyTime
      (fun p : RatTable × (List Bool × List ℚ) ↦
        (List.range (selectedIndices p.1.numRows (maskOf p)).length).find? fun pos ↦
          let y := reduceAtPos p.1 (maskOf p) (xOf p) pos
          (List.range p.1.numRows).any fun j ↦ decide (0 < y.getD j 0))
      encS (encOption encUnary) := by
    refine findWithInput
      (unary_range' ((length_list encUnary).comp (selectedIndices_poly hnrS hmask))) ?_
    refine anyWithInput (unary_range' (hnrS.comp (fst encS encUnary))) ?_
    exact rat_lt' (.const 0)
      (listGetDWithInput (hyQ.comp (fst (encPair encS encUnary) encUnary))
        (snd (encPair encS encUnary) encUnary) 0)
  have hbranchPos : ComputableInPolyTime
      (fun p : RatTable × (List Bool × List ℚ) ↦
        ((List.range (selectedIndices p.1.numRows (maskOf p)).length).find? fun pos ↦
          let y := reduceAtPos p.1 (maskOf p) (xOf p) pos
          (List.range p.1.numRows).any fun j ↦ decide (0 < y.getD j 0)).elim
          (maskOf p, xOf p) fun pos ↦
            let y := reduceAtPos p.1 (maskOf p) (xOf p) pos
            (maskPosSupp p.1.numRows y, y))
      encS (encPair encBits (encList encRat)) :=
    optionElimWithInput hoptPos (hmask.prod hx)
      ((maskPosSupp_poly (hnrS.comp (fst encS encUnary)) hyQ).prod hyQ)
  have hbranchErase : ComputableInPolyTime
      (fun q : (RatTable × (List Bool × List ℚ)) × ℕ ↦
        (maskErase q.1.1.numRows (maskOf q.1) q.2, xOf q.1))
      (encPair encS encUnary) (encPair encBits (encList encRat)) :=
    (maskErase_poly (hnrS.comp (fst encS encUnary)) (hmask.comp (fst encS encUnary))
      (snd encS encUnary)).prod (hx.comp (fst encS encUnary))
  have helse := optionElimWithInput
    (body := fun (p : RatTable × (List Bool × List ℚ)) (i : ℕ) ↦
      (maskErase p.1.numRows (maskOf p) i, xOf p))
    hoptErase hbranchPos hbranchErase
  have heq : (fun p : RatTable × (List Bool × List ℚ) ↦ pv2StarStep p.1 p.2) =
      fun p ↦ if decide (principalMinorSign p.1 (maskOf p) ≤ 0) = true then
        (maskOf p, xOf p)
      else
        ((List.range p.1.numRows).find? fun i ↦
          (maskOf p).getD i false &&
            decide (principalMinorSign p.1 (maskErase p.1.numRows (maskOf p) i) ≤ 0)).elim
          (((List.range (selectedIndices p.1.numRows (maskOf p)).length).find? fun pos ↦
            let y := reduceAtPos p.1 (maskOf p) (xOf p) pos
            (List.range p.1.numRows).any fun j ↦ decide (0 < y.getD j 0)).elim
            (maskOf p, xOf p) fun pos ↦
              let y := reduceAtPos p.1 (maskOf p) (xOf p) pos
              (maskPosSupp p.1.numRows y, y))
          fun i ↦ (maskErase p.1.numRows (maskOf p) i, xOf p) := by
    funext p
    simp only [pv2StarStep, maskOf, xOf, decide_eq_true_eq]
  rw [heq]
  exact hcond.ite (hmask.prod hx) helse

/-- Unconditional single-step common-denominator preservation for `reduceAtPos`. -/
private theorem hasCommonDenBound_reduceAtPos (M : RatTable) (mask : List Bool) (x : List ℚ)
    (pos : ℕ) (hpos : pos < (selectedIndices M.numRows mask).length)
    (hdet : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) ≠ 0)
    {Dmax Nmax : ℕ} (hx : HasCommonDenBound M.numRows x Dmax Nmax) :
    let n := M.numRows
    let L := (RatTable.enc M).length
    let B₀ := 2 ^ ((n * n + 1) * L)
    let C₁ := 2 ^ (n * n * L) * (n.factorial * (B₀ + 1) ^ n)
    HasCommonDenBound n (reduceAtPos M mask x pos) (Dmax * C₁) (2 * C₁ * Nmax) := by
  intro n L B₀ C₁
  have hC1_pos : 1 ≤ C₁ :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (Nat.factorial_pos n)
      (Nat.pow_pos (Nat.succ_pos B₀)))
  let idxs := selectedIndices n mask
  let k := idxs.length
  let b := ratSolveVec (principalSubtable M mask) (unitList k pos)
  let xSub := idxs.map fun r ↦ x.getD r 0
  unfold reduceAtPos
  dsimp only
  rcases hopt : findMinRatioIdx k xSub b with _ | kPos
  · simp only [Option.elim_none]
    obtain ⟨_, D, hDpos, hDle, hP⟩ := hx
    refine ⟨by simp [vecNorm, n], D, hDpos,
      hDle.trans (Nat.le_mul_of_pos_right Dmax hC1_pos), fun j ↦ ?_⟩
    obtain ⟨P, hPle, hxeq⟩ := hP j
    refine ⟨P, hPle.trans (Nat.le_mul_of_pos_left Nmax (by omega)), ?_⟩
    rw [vecNorm, getD_map_range_p2 _ 0 j.isLt, hxeq]
  · simp only [Option.elim_some]
    obtain ⟨hkPos_lt, hbk_pos, _⟩ := findMinRatioIdx_some hopt
    have hmSub_det : (toSquareMatrix (principalSubtable M mask)).det ≠ 0 := by
      change (principalSubtable M mask).toMatrix.det ≠ 0
      rw [principalSubtable_det_eq]; exact hdet
    have hb_spec := (ratSolveVec_spec_of_det_ne_zero (A := principalSubtable M mask) rfl hmSub_det
      (unitList k pos)).2
    obtain ⟨Δ, Q, hΔ_ne, _, hQ_bd, hQ_eq⟩ :=
      principalSubmatrix_inv_single_common_den M mask hdet ⟨pos, hpos⟩
    have hb_eq : ∀ j : Fin k, b.getD j.val 0 = (Q j : ℚ) / (Δ : ℚ) := by
      intro j
      have h1 := congrFun hb_spec j
      change b.getD j.val 0 =
        ((toSquareMatrix (principalSubtable M mask))⁻¹ *ᵥ vecOfList k (unitList k pos)) j at h1
      rw [h1, vecOfList_unitList ⟨pos, hpos⟩]
      exact hQ_eq j
    let kFin : Fin k := ⟨kPos, hkPos_lt⟩
    have hQk_ne : Q kFin ≠ 0 := by
      intro h0
      have hb0 : b.getD kPos 0 = 0 := by rw [hb_eq kFin, h0]; simp
      linarith
    have hQk_pos : 0 < (Q kFin).natAbs := Int.natAbs_pos.mpr hQk_ne
    have hQk_le : (Q kFin).natAbs ≤ C₁ := hQ_bd kFin
    obtain ⟨_, D, hDpos, hDle, hP⟩ := hx
    let D' : ℕ := D * (Q kFin).natAbs
    have hD'_pos : 0 < D' := Nat.mul_pos hDpos hQk_pos
    have hD'_le : D' ≤ Dmax * C₁ := Nat.mul_le_mul hDle hQk_le
    let sgn : ℤ := if Q kFin < 0 then -1 else 1
    have hsgn_mul : sgn * Q kFin = ((Q kFin).natAbs : ℤ) := by
      dsimp only [sgn]
      cases hq : Q kFin with
      | ofNat m => simp
      | negSucc m => simp
    have hsgn_abs : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> decide
    refine ⟨liftSubVec_length n idxs _, D', hD'_pos, hD'_le, fun r ↦ ?_⟩
    by_cases hr : r ∈ finsetOfMask n mask
    · let eS := selectedIndicesEquiv n mask
      let j := eS.symm ⟨r, hr⟩
      have hreq : (eS j).1 = r := congrArg Subtype.val (eS.apply_symm_apply ⟨r, hr⟩)
      have hl := liftSubVec_getD_of_mem
        ((List.range k).map fun t ↦ xSub.getD t 0 - (xSub.getD kPos 0 / b.getD kPos 0) * b.getD t 0)
        j
      rw [hreq] at hl
      rw [hl, getD_map_range_p2 _ 0 j.isLt]
      have hxSub_j : xSub.getD j.val 0 = x.getD r.val 0 := by
        dsimp only [xSub]
        rw [getD_map_p2 _ _ 0 j.isLt, ← selectedIndicesEquiv_val, hreq]
      let rK : Fin n := (eS kFin).1
      have hxSub_k : xSub.getD kPos 0 = x.getD rK.val 0 := by
        dsimp only [xSub]
        rw [getD_map_p2 _ _ 0 hkPos_lt]
        have := selectedIndicesEquiv_val n mask kFin
        change x.getD idxs[kFin.val] 0 = x.getD (eS kFin).1.val 0
        rw [this]
      obtain ⟨Pj, hPj_bd, hPj_eq⟩ := hP r
      obtain ⟨Pk, hPk_bd, hPk_eq⟩ := hP rK
      refine ⟨sgn * (Q kFin * Pj - Pk * Q j), ?_, ?_⟩
      · rw [Int.natAbs_mul, hsgn_abs, one_mul]
        calc
          (Q kFin * Pj - Pk * Q j).natAbs
            ≤ (Q kFin * Pj).natAbs + (Pk * Q j).natAbs := Int.natAbs_sub_le _ _
          _ = (Q kFin).natAbs * Pj.natAbs + Pk.natAbs * (Q j).natAbs := by
              simp [Int.natAbs_mul]
          _ ≤ C₁ * Nmax + Nmax * C₁ :=
              Nat.add_le_add (Nat.mul_le_mul hQk_le hPj_bd) (Nat.mul_le_mul hPk_bd (hQ_bd j))
          _ = 2 * C₁ * Nmax := by ring
      · rw [hxSub_j, hxSub_k, hPj_eq, hPk_eq, hb_eq kFin, hb_eq j]
        have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        have hΔ_ne_q : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ_ne
        have hQk_ne_q : (Q kFin : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQk_ne
        have hD'_cast : (D' : ℚ) = (D : ℚ) * ((sgn : ℚ) * (Q kFin : ℚ)) := by
          have h1 : ((Q kFin).natAbs : ℚ) = (sgn : ℚ) * (Q kFin : ℚ) := by
            have := congrArg (Int.cast (R := ℚ)) hsgn_mul.symm
            simpa [Int.cast_mul, Int.cast_natCast] using this
          dsimp only [D']
          rw [Nat.cast_mul, h1]
        have hsgn_ne : (sgn : ℚ) ≠ 0 := by
          dsimp only [sgn]; split_ifs <;> norm_num
        rw [hD'_cast]
        push_cast
        field_simp [hD_ne, hΔ_ne_q, hQk_ne_q, hsgn_ne]
    · rw [liftSubVec_getD_of_notMem _ hr]
      exact ⟨0, Nat.zero_le _, by simp⟩

/-- **Theorem 2 / Algorithm 1 (`alg:find nonpositive minor`)** runs in polynomial time on multi-tape
Turing machines (unconditional common-denominator bit-length bound across all `n` rounds). -/
@[fun_prop]
theorem pv2StarToPV1_computableInPolyTime :
    ComputableInPolyTime pv2StarToPV1 (encPair RatTable.enc (encList encRat)) encBits := by
  let encIn := encPair RatTable.enc (encList encRat)
  let encSt := encPair encBits (encList encRat)
  let C₁Of : RatTable → ℕ := fun M ↦
    let n := M.numRows
    let L := (RatTable.enc M).length
    let B₀ := 2 ^ ((n * n + 1) * L)
    2 ^ (n * n * L) * (n.factorial * (B₀ + 1) ^ n)
  have hC1_pos : ∀ M, 1 ≤ C₁Of M := fun M ↦
    Nat.mul_pos Nat.one_le_two_pow
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos _)))
  have hC1_size : PolyBounded (fun p : RatTable × List ℚ ↦ (encIn p).length)
      (fun p ↦ (C₁Of p.1).size) := by
    have hle : ∀ p : RatTable × List ℚ,
        (C₁Of p.1).size ≤
          let L := (encIn p).length
          L * L * L + L * L + L * ((L * L + 1) * L + 2) + 8 := by
      intro p
      let M := p.1
      let n := M.numRows
      let LM := (RatTable.enc M).length
      let L := (encIn p).length
      let B₀ := 2 ^ ((n * n + 1) * LM)
      have hLM_le : LM ≤ L := length_le_encPair_left RatTable.enc (encList encRat) p
      have hn_le : n ≤ L := (ratTable_square_encoding_bounds M).1.trans hLM_le
      have hB0_size : (B₀ + 1).size ≤ (n * n + 1) * LM + 2 := by
        refine Nat.size_le.mpr ?_
        have h1 : 1 ≤ B₀ := Nat.one_le_two_pow
        have h2 : B₀ + 1 ≤ 2 * B₀ := by omega
        have h3 : 2 * B₀ = 2 ^ ((n * n + 1) * LM + 1) := by
          dsimp only [B₀]; rw [Nat.pow_succ]; ring
        have h4 : 2 ^ ((n * n + 1) * LM + 1) < 2 ^ ((n * n + 1) * LM + 2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have ha1 : n * n * LM ≤ L * L * L :=
        Nat.mul_le_mul (Nat.mul_le_mul hn_le hn_le) hLM_le
      have ha2 : n * n.size ≤ L * L := Nat.mul_le_mul hn_le ((Nat.size_le_self n).trans hn_le)
      have ha3 : n * ((n * n + 1) * LM + 2) ≤ L * ((L * L + 1) * L + 2) :=
        Nat.mul_le_mul hn_le (Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hn_le hn_le) 1) hLM_le) 2)
      have ha4 : n * (B₀ + 1).size ≤ n * ((n * n + 1) * LM + 2) :=
        Nat.mul_le_mul_left n hB0_size
      calc
        (C₁Of M).size
          ≤ (2 ^ (n * n * LM)).size + (n.factorial * (B₀ + 1) ^ n).size :=
            Nat.size_mul_le _ _
        _ ≤ (n * n * LM + 1) + (n.factorial.size + ((B₀ + 1) ^ n).size) :=
            Nat.add_le_add (by rw [Nat.size_pow]) (Nat.size_mul_le _ _)
        _ ≤ (n * n * LM + 1) + ((n * n.size + 1) + (n * (B₀ + 1).size + 1)) :=
            Nat.add_le_add_left
              (Nat.add_le_add (Nat.size_factorial_le n) (Nat.size_pow_le _ _)) _
        _ ≤ L * L * L + L * L + L * ((L * L + 1) * L + 2) + 8 := by omega
    exact (by growth_poly : PolyBounded (fun p : RatTable × List ℚ ↦ (encIn p).length)
      (fun p ↦
        let L := (encIn p).length
        L * L * L + L * L + L * ((L * L + 1) * L + 2) + 8)).mono hle
  let sizeBound : RatTable × List ℚ → ℕ := fun p ↦
    let L := (encIn p).length
    let sC := (C₁Of p.1).size
    2 * L + 1 + L * (2 * (2 * (2 * L + L * (sC + 2) + 2) + (L + L * sC + 2) + 3) + 1)
  have hpoly_bound : PolyBounded (fun p : RatTable × List ℚ ↦ (encIn p).length) sizeBound := by
    dsimp only [sizeBound]
    growth_poly [hC1_size]
  have hiter := (iterateWith_spec
    (encPar := RatTable.enc) (encState := encSt)
    (par := Prod.fst) (count := fun p ↦ p.1.numRows)
    (init := fun p ↦ (maskPosSupp p.1.numRows p.2, vecNorm p.1.numRows p.2))
    (step := pv2StarStep)
    (fst RatTable.enc (encList encRat)) (by fun_prop)
    ((maskPosSupp_poly (by fun_prop) (snd _ _)).prod (vecNorm_poly (by fun_prop) (snd _ _)))
    pv2StarStep_poly
    (fun p t st ↦
      st.1.length = p.1.numRows ∧
        HasCommonDenBound p.1.numRows st.2
          (2 ^ (encList encRat p.2).length * (C₁Of p.1) ^ t)
          (2 ^ (2 * (encList encRat p.2).length) * (2 * C₁Of p.1) ^ t))
    (fun p ↦ by
      refine ⟨by simp [maskPosSupp_length], ?_⟩
      unfold vecNorm
      simpa only [pow_zero, mul_one] using hasCommonDenBound_init p.1.numRows p.2)
    (fun p t st _ ⟨_, hcd⟩ ↦ ?_)
    hpoly_bound
    (fun p t st ht ⟨hlen, hcd⟩ ↦ ?_)).1
  · exact (fst encBits (encList encRat)).comp hiter
  · let M := p.1
    let n := M.numRows
    let Lx := (encList encRat p.2).length
    let Dmax := 2 ^ Lx * (C₁Of M) ^ t
    let Nmax := 2 ^ (2 * Lx) * (2 * C₁Of M) ^ t
    have hD_step : 2 ^ Lx * (C₁Of M) ^ (t + 1) = Dmax * C₁Of M := by
      dsimp only [Dmax]; rw [Nat.pow_succ]; ring
    have hN_step : 2 ^ (2 * Lx) * (2 * C₁Of M) ^ (t + 1) = 2 * C₁Of M * Nmax := by
      dsimp only [Nmax]; rw [Nat.pow_succ]; ring
    have hkeep : ∀ (m : List Bool), m.length = n →
        m.length = n ∧
          HasCommonDenBound n (vecNorm n st.2) (2 ^ Lx * (C₁Of M) ^ (t + 1))
            (2 ^ (2 * Lx) * (2 * C₁Of M) ^ (t + 1)) := by
      intro m hm
      refine ⟨hm, ?_⟩
      obtain ⟨_, D, hDpos, hDle, hP⟩ := hcd
      have hC1p := hC1_pos M
      refine ⟨by simp [vecNorm], D, hDpos,
        hDle.trans (hD_step ▸ Nat.le_mul_of_pos_right Dmax hC1p), fun j ↦ ?_⟩
      obtain ⟨P, hPle, hxeq⟩ := hP j
      refine ⟨P, hPle.trans (hN_step ▸ Nat.le_mul_of_pos_left Nmax (by omega)), ?_⟩
      rw [vecNorm, getD_map_range_p2 _ 0 j.isLt, hxeq]
    dsimp only [pv2StarStep]
    split_ifs with hsign
    · exact hkeep (maskNorm n st.1) (by simp [maskNorm_length])
    · rcases hoptE : (List.range n).find? _ with _ | i
      · simp only [Option.elim_none]
        rcases hoptP : (List.range (selectedIndices n (maskNorm n st.1)).length).find? _ with
          _ | pos
        · simp only [Option.elim_none]
          exact hkeep (maskNorm n st.1) (by simp [maskNorm_length])
        · simp only [Option.elim_some]
          have hpos_lt : pos < (selectedIndices n (maskNorm n st.1)).length :=
            List.mem_range.mp (List.mem_of_find?_eq_some hoptP)
          have hdet_pos : 0 < (toSquareMatrix M).principalMinor
              (finsetOfMask n (maskNorm n st.1)) :=
            (principalMinorSign_pos_iff M (maskNorm n st.1)).mp (not_le.mp hsign)
          have hcd_norm : HasCommonDenBound n (vecNorm n st.2) Dmax Nmax := by
            obtain ⟨_, D, hDpos, hDle, hP⟩ := hcd
            refine ⟨by simp [vecNorm], D, hDpos, hDle, fun j ↦ ?_⟩
            obtain ⟨P, hPle, hxeq⟩ := hP j
            exact ⟨P, hPle, by rw [vecNorm, getD_map_range_p2 _ 0 j.isLt, hxeq]⟩
          refine ⟨by simp [maskPosSupp_length], ?_⟩
          rw [hD_step, hN_step]
          exact hasCommonDenBound_reduceAtPos M (maskNorm n st.1) (vecNorm n st.2) pos hpos_lt
            (ne_of_gt hdet_pos) hcd_norm
      · simp only [Option.elim_some]
        exact hkeep (maskErase n (maskNorm n st.1) i) (by simp [maskErase_length])
  · let L := (encIn p).length
    let Lx := (encList encRat p.2).length
    have hLx_le : Lx ≤ L := length_le_encPair_right RatTable.enc (encList encRat) p
    have hn_le : p.1.numRows ≤ L :=
      (ratTable_square_encoding_bounds p.1).1.trans
        (length_le_encPair_left RatTable.enc (encList encRat) p)
    have hD_sz : (2 ^ Lx * (C₁Of p.1) ^ t).size ≤ L + L * (C₁Of p.1).size + 2 := by
      have hm := Nat.size_mul_le (2 ^ Lx) ((C₁Of p.1) ^ t)
      have hp1 : (2 ^ Lx).size ≤ Lx + 1 := by rw [Nat.size_pow]
      have hp2 : ((C₁Of p.1) ^ t).size ≤ t * (C₁Of p.1).size + 1 := Nat.size_pow_le _ _
      have ht_le : t * (C₁Of p.1).size ≤ L * (C₁Of p.1).size :=
        Nat.mul_le_mul_right _ (ht.trans hn_le)
      omega
    have hN_sz : (2 ^ (2 * Lx) * (2 * C₁Of p.1) ^ t).size ≤
        2 * L + L * ((C₁Of p.1).size + 2) + 2 := by
      have hm := Nat.size_mul_le (2 ^ (2 * Lx)) ((2 * C₁Of p.1) ^ t)
      have hp1 : (2 ^ (2 * Lx)).size ≤ 2 * Lx + 1 := by rw [Nat.size_pow]
      have h2C : (2 * C₁Of p.1).size ≤ (C₁Of p.1).size + 2 := by
        have := Nat.size_mul_le 2 (C₁Of p.1)
        have h2s : (2 : ℕ).size = 2 := by decide
        omega
      have hp2 : ((2 * C₁Of p.1) ^ t).size ≤ t * (2 * C₁Of p.1).size + 1 := Nat.size_pow_le _ _
      have ht_le : t * (2 * C₁Of p.1).size ≤ L * ((C₁Of p.1).size + 2) :=
        Nat.mul_le_mul (ht.trans hn_le) h2C
      omega
    have hvec_len : (encList encRat st.2).length ≤
        p.1.numRows * (2 * (2 * (2 ^ (2 * Lx) * (2 * C₁Of p.1) ^ t).size +
          (2 ^ Lx * (C₁Of p.1) ^ t).size + 3) + 1) :=
      length_encList_encRat_of_commonDen hcd
    have hlen_pair : (encSt st).length = 2 * st.1.length + 1 + (encList encRat st.2).length := by
      simp [encSt, encBits_apply]
    rw [hlen_pair, hlen]
    have hmul_le : p.1.numRows * (2 * (2 * (2 ^ (2 * Lx) * (2 * C₁Of p.1) ^ t).size +
        (2 ^ Lx * (C₁Of p.1) ^ t).size + 3) + 1) ≤
        L * (2 * (2 * (2 * L + L * ((C₁Of p.1).size + 2) + 2) +
          (L + L * (C₁Of p.1).size + 2) + 3) + 1) :=
      Nat.mul_le_mul hn_le (by omega)
    have hvec_le : (encList encRat st.2).length ≤
        L * (2 * (2 * (2 * L + L * ((C₁Of p.1).size + 2) + 2) +
          (L + L * (C₁Of p.1).size + 2) + 3) + 1) :=
      hvec_len.trans hmul_le
    change 2 * p.1.numRows + 1 + (encList encRat st.2).length ≤
      2 * L + 1 + L * (2 * (2 * (2 * L + L * ((C₁Of p.1).size + 2) + 2) +
        (L + L * (C₁Of p.1).size + 2) + 3) + 1)
    omega

/-- Helper correctness of `pv2StarToPV1` under the sharp positive-support condition: `x ≥ 0`,
`x ≠ 0`, and `∀ i ∈ posSupp x, (M *ᵥ x) i ≤ 0`. -/
theorem pv2StarToPV1_spec_of_posSupp (M : RatTable) (x₀ : List ℚ)
    (hne0 : vecOfList M.numRows x₀ ≠ 0)
    (hnonneg : ∀ i : Fin M.numRows, 0 ≤ vecOfList M.numRows x₀ i)
    (hmul_pos : ∀ i ∈ posSupp (vecOfList M.numRows x₀),
      (toSquareMatrix M *ᵥ vecOfList M.numRows x₀) i ≤ 0) :
    IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv2StarToPV1 (M, x₀))) := by
  let n := M.numRows
  let Good : List Bool × List ℚ → Prop := fun st ↦
    let S := finsetOfMask n st.1
    let xv := vecOfList n st.2
    S = posSupp xv ∧ S.Nonempty ∧ (∀ i : Fin n, 0 ≤ xv i) ∧
      (∀ i : Fin n, i ∉ S → xv i = 0) ∧
      (∀ i ∈ S, (toSquareMatrix M *ᵥ xv) i ≤ 0)
  have hinv : ∀ t ≤ n,
      let st := (pv2StarStep M)^[t] (maskPosSupp n x₀, vecNorm n x₀)
      IsPV1 (toSquareMatrix M) (finsetOfMask n st.1) ∨
        (Good st ∧ (finsetOfMask n st.1).card + t ≤ n) := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      simp only [Function.iterate_zero_apply]
      have hvec_eq : vecOfList n (vecNorm n x₀) = vecOfList n x₀ := vecOfList_vecNorm n x₀
      have hS_eq : finsetOfMask n (maskPosSupp n x₀) = posSupp (vecOfList n x₀) :=
        finsetOfMask_maskPosSupp n x₀
      have hS_ne : (posSupp (vecOfList n x₀)).Nonempty := by
        have hex : ∃ i, vecOfList n x₀ i ≠ 0 := by
          by_contra h; push Not at h; exact hne0 (funext h)
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hnonneg i) hi.symm⟩⟩
      refine ⟨⟨by rw [hvec_eq, hS_eq], hS_eq ▸ hS_ne, fun i ↦ hvec_eq ▸ hnonneg i,
        fun i hi ↦ ?_, fun i hi ↦ hvec_eq ▸ hmul_pos i (hS_eq ▸ hi)⟩, ?_⟩
      · rw [hvec_eq]
        have hnot : ¬ 0 < vecOfList n x₀ i := by
          rw [hS_eq, mem_posSupp] at hi
          exact hi
        exact le_antisymm (not_lt.mp hnot) (hnonneg i)
      · have hcard := Finset.card_le_univ (finsetOfMask n (maskPosSupp n x₀))
        simpa using hcard
    | succ t ih =>
      intro ht
      obtain hdone | ⟨hgood, hcard⟩ := ih (Nat.le_of_succ_le ht)
      · left
        let st := (pv2StarStep M)^[t] (maskPosSupp n x₀, vecNorm n x₀)
        rw [Function.iterate_succ_apply']
        dsimp only [pv2StarStep]
        have hsign : principalMinorSign M (maskNorm n st.1) ≤ 0 := by
          rw [principalMinorSign_nonpos_iff, finsetOfMask_maskNorm]
          exact hdone
        split_ifs with hs
        · rw [finsetOfMask_maskNorm]; exact hdone
        · exact absurd hsign hs
      · let st := (pv2StarStep M)^[t] (maskPosSupp n x₀, vecNorm n x₀)
        let mask := maskNorm n st.1
        let x := vecNorm n st.2
        have hx_eq : vecOfList n x = vecOfList n st.2 := vecOfList_vecNorm n st.2
        have hm_eq : finsetOfMask n mask = finsetOfMask n st.1 := finsetOfMask_maskNorm n st.1
        rw [Function.iterate_succ_apply']
        dsimp only [pv2StarStep]
        split_ifs with hsign
        · left
          exact (principalMinorSign_nonpos_iff M mask).mp hsign
        · rcases hoptE : (List.range n).find? (fun i ↦
              mask.getD i false && decide (principalMinorSign M (maskErase n mask i) ≤ 0)) with
            _ | i
          · simp only [Option.elim_none]
            have hdet_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask n mask) :=
              (principalMinorSign_pos_iff M mask).mp (not_le.mp hsign)
            have hdet_erase : ∀ r ∈ finsetOfMask n mask,
                0 < (toSquareMatrix M).principalMinor ((finsetOfMask n mask).erase r) := by
              intro r hr
              have hnot := List.find?_eq_none.mp hoptE r.val (List.mem_range.mpr r.isLt)
              have hrm : mask.getD r.val false = true := mem_finsetOfMask.mp hr
              simp only [hrm, Bool.true_and, decide_eq_true_eq, not_le] at hnot
              have hp := (principalMinorSign_pos_iff M (maskErase n mask r.val)).mp hnot
              rwa [finsetOfMask_maskErase] at hp
            let S := finsetOfMask n mask
            let idxs := selectedIndices n mask
            let mSub := principalSubtable M mask
            let k := idxs.length
            let eS : Fin k ≃ ↥S := selectedIndicesEquiv n mask
            let A : Matrix (Fin k) (Fin k) ℚ := toSquareMatrix mSub
            have hA_det_pos : 0 < A.det := by
              change 0 < (principalSubtable M mask).toMatrix.det
              rwa [principalSubtable_det_eq]
            have hA_erase_pos : ∀ p : Fin k, 0 < A.principalMinor (Finset.univ.erase p) := by
              intro p
              let emb : Fin k ↪ Fin n :=
                ⟨fun j ↦ (eS j).1, fun a b h ↦ eS.injective (Subtype.ext h)⟩
              have hmat : A = (toSquareMatrix M).submatrix emb emb := by
                ext r c; exact principalSubtable_toMatrix_apply M mask r c
              rw [hmat, Matrix.principalMinor_submatrix]
              have hset : (Finset.univ.erase p).map emb = S.erase (eS p).1 := by
                ext y
                simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, emb]
                constructor
                · rintro ⟨j, hjne, rfl⟩
                  exact ⟨fun h ↦ hjne (eS.injective (Subtype.ext h)), (eS j).2⟩
                · rintro ⟨hyne, hyS⟩
                  refine ⟨eS.symm ⟨y, hyS⟩, ?_,
                    congrArg Subtype.val (eS.apply_symm_apply ⟨y, hyS⟩)⟩
                  intro heq
                  apply hyne
                  have := congrArg (fun u ↦ (eS u).1) heq
                  simpa using this
              rw [hset]
              exact hdet_erase (eS p).1 (eS p).2
            let xSubVec : Fin k → ℚ := fun j ↦ vecOfList n x (eS j).1
            have hxSub_pos : ∀ j : Fin k, 0 < xSubVec j := by
              intro j
              have hjS : (eS j).1 ∈ posSupp (vecOfList n st.2) := by
                rw [← hgood.1, ← hm_eq]; exact (eS j).2
              simpa [xSubVec, hx_eq, mem_posSupp] using hjS
            have hk_pos : 0 < k := by
              change 0 < (selectedIndices n mask).length
              rw [selectedIndices_length]
              exact Finset.card_pos.mpr (hm_eq ▸ hgood.2.1)
            have hxSub_pv2s : IsPV2Star A xSubVec := by
              refine ⟨?_, hxSub_pos, fun j ↦ ?_⟩
              · intro h0
                have hzero0 : xSubVec ⟨0, hk_pos⟩ = 0 := congrFun h0 ⟨0, hk_pos⟩
                linarith [hxSub_pos ⟨0, hk_pos⟩]
              · have hAx : (A *ᵥ xSubVec) j = (toSquareMatrix M *ᵥ vecOfList n x) (eS j).1 := by
                  simp only [Matrix.mulVec, dotProduct]
                  rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc ↦ by
                    rw [hx_eq, hgood.2.2.2.1 c (hm_eq ▸ hc), mul_zero])]
                  rw [← Finset.sum_coe_sort S]
                  refine Fintype.sum_equiv eS _ _ fun c ↦ ?_
                  change (principalSubtable M mask).toMatrix j c * xSubVec c =
                    toSquareMatrix M (eS j).1 (eS c).1 * vecOfList n x (eS c).1
                  rw [principalSubtable_toMatrix_apply]
                rw [hAx, hx_eq]
                exact hgood.2.2.2.2 (eS j).1 (hm_eq ▸ (eS j).2)
            have hk_ge2 : 2 ≤ k := by
              by_contra hlt2
              have hk1 : k = 1 := by omega
              let j0 : Fin k := ⟨0, hk_pos⟩
              have hdet1 : A.det = A j0 j0 := by
                have hu : ∀ j : Fin k, j = j0 := fun j ↦ Fin.ext (by omega)
                rw [Matrix.det_apply]
                have huniv : (Finset.univ : Finset (Equiv.Perm (Fin k))) = {1} := by
                  ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
                  ext j; rw [hu (σ j), hu j]; rfl
                rw [huniv, Finset.sum_singleton, map_one, one_smul]
                have hf1 : (Finset.univ : Finset (Fin k)) = {j0} := by
                  ext j; simp [hu j]
                rw [hf1, Finset.prod_singleton]; rfl
              have hAx0 : (A *ᵥ xSubVec) j0 = A j0 j0 * xSubVec j0 := by
                simp only [Matrix.mulVec, dotProduct]
                have hu : ∀ j : Fin k, j = j0 := fun j ↦ Fin.ext (by omega)
                have hf1 : (Finset.univ : Finset (Fin k)) = {j0} := by
                  ext j; simp [hu j]
                rw [hf1, Finset.sum_singleton]
              have hpos_prod : 0 < A j0 j0 * xSubVec j0 :=
                mul_pos (hdet1 ▸ hA_det_pos) (hxSub_pos j0)
              linarith [hxSub_pv2s.2.2 j0]
            have hred_eq : ∀ p : Fin k,
                ∃ kPos : Fin k,
                  let b := A⁻¹ *ᵥ Pi.single p (1 : ℚ)
                  0 < b kPos ∧
                  (∀ j : Fin k, 0 < b j → xSubVec kPos / b kPos ≤ xSubVec j / b j) ∧
                  (∀ j : Fin k, (reduceAtPos M mask x p.val).getD (eS j).1.val 0 =
                    xSubVec j - (xSubVec kPos / b kPos) * b j) ∧
                  (∀ r : Fin n, r ∉ S → (reduceAtPos M mask x p.val).getD r.val 0 = 0) := by
              intro p
              have hb_pos_p : 0 < (A⁻¹ *ᵥ Pi.single p (1 : ℚ)) p := by
                have hdiag := inv_diag_eq_principalMinor_erase_div_det (ne_of_gt hA_det_pos) p
                have hbpp : (A⁻¹ *ᵥ Pi.single p (1 : ℚ)) p = A⁻¹ p p := by
                  rw [Matrix.mulVec_single]; simp
                rw [hbpp, hdiag]
                exact div_pos (hA_erase_pos p) hA_det_pos
              have hb_solve : vecOfList k (ratSolveVec mSub (unitList k p.val)) =
                  A⁻¹ *ᵥ vecOfList k (unitList k p.val) :=
                (ratSolveVec_spec_of_det_ne_zero (A := mSub) rfl
                  (ne_of_gt hA_det_pos) (unitList k p.val)).2
              have hb_get : ∀ j : Fin k,
                  (ratSolveVec mSub (unitList k p.val)).getD j.val 0 =
                    (A⁻¹ *ᵥ Pi.single p (1 : ℚ)) j := by
                intro j
                have h1 := congrFun hb_solve j
                simpa only [vecOfList_apply, vecOfList_unitList p] using h1
              have hxSub_get : ∀ j : Fin k,
                  (idxs.map fun r ↦ x.getD r 0).getD j.val 0 = xSubVec j := by
                intro j
                rw [getD_map_p2 _ _ 0 j.isLt, ← selectedIndicesEquiv_val]
                rfl
              have hex_pos : ∃ j : Fin k,
                  0 < (ratSolveVec mSub (unitList k p.val)).getD j.val 0 := by
                refine ⟨p, ?_⟩
                rw [hb_get p]
                exact hb_pos_p
              obtain ⟨kPos, hkPos_eq⟩ := findMinRatioIdx_exists
                (xSub := idxs.map fun r ↦ x.getD r 0) hex_pos
              obtain ⟨hkPos_lt, hbk_pos, hkPos_min⟩ := findMinRatioIdx_some hkPos_eq
              let kFin : Fin k := ⟨kPos, hkPos_lt⟩
              refine ⟨kFin, hb_get kFin ▸ hbk_pos, fun j hbj ↦ ?_, fun j ↦ ?_, fun r hr ↦ ?_⟩
              · have h1 := hkPos_min j.val j.isLt (hb_get j ▸ hbj)
                have hxK : (idxs.map fun r ↦ x.getD r 0).getD kPos 0 = xSubVec kFin :=
                  hxSub_get kFin
                have hbK : (ratSolveVec mSub (unitList k p.val)).getD kPos 0 =
                    (A⁻¹ *ᵥ Pi.single p (1 : ℚ)) kFin := hb_get kFin
                rw [hxK, hbK, hxSub_get j, hb_get j] at h1
                exact h1
              · unfold reduceAtPos
                dsimp only
                rw [hkPos_eq, Option.elim_some, liftSubVec_getD_of_mem _ j,
                  getD_map_range_p2 _ 0 j.isLt, hxSub_get j, hxSub_get kFin, hb_get j, hb_get kFin]
              · unfold reduceAtPos
                dsimp only
                rw [hkPos_eq, Option.elim_some]
                exact liftSubVec_getD_of_notMem _ hr
            obtain ⟨p₀, hp₀_ne⟩ := exists_reduceVec_ne_zero hk_ge2 ⟨hA_det_pos, hA_erase_pos⟩
              hxSub_pos
            have hex_optPos : ∃ pos ∈ List.range k,
                ((List.range n).any fun j ↦ decide (0 < (reduceAtPos M mask x pos).getD j 0)) =
                  true := by
              refine ⟨p₀.val, List.mem_range.mpr p₀.isLt, ?_⟩
              obtain ⟨kPos, hbk_pos, hk_min, hy_mem, _⟩ := hred_eq p₀
              have hcan : CanReduceAt A p₀ := ⟨hA_det_pos, hA_erase_pos p₀⟩
              have hcol : ∀ j, (A⁻¹ *ᵥ Pi.single p₀ (1 : ℚ)) j = A⁻¹ j p₀ := fun j ↦ by
                simp [Matrix.mulVec_single]
              have hθ_eq : xSubVec kPos / (A⁻¹ *ᵥ Pi.single p₀ (1 : ℚ)) kPos =
                  reduceTheta A xSubVec p₀ := by
                have hspec := reduceTheta_spec hcan hxSub_pos
                apply le_antisymm
                · obtain ⟨j₀, hj₀b, hj₀eq⟩ := hspec.2.2
                  rw [hj₀eq, ← hcol j₀]
                  exact hk_min j₀ (by rwa [hcol])
                · rw [hcol] at hbk_pos ⊢
                  exact hspec.2.1 kPos hbk_pos
              have hy_eq_red : ∀ j : Fin k,
                  (reduceAtPos M mask x p₀.val).getD (eS j).1.val 0 = reduceVec A xSubVec p₀ j := by
                intro j
                rw [hy_mem j, hθ_eq]
                rfl
              have hred_nn := (reduceVec_nonneg_mulVec_nonpos hcan hxSub_pos hxSub_pv2s.2.2).1
              have hex_j : ∃ j : Fin k, reduceVec A xSubVec p₀ j ≠ 0 := by
                by_contra h; push Not at h; exact hp₀_ne (funext h)
              obtain ⟨j, hjne⟩ := hex_j
              have hjpos : 0 < (reduceAtPos M mask x p₀.val).getD (eS j).1.val 0 := by
                rw [hy_eq_red j]
                exact lt_of_le_of_ne (hred_nn j) hjne.symm
              simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨(eS j).1.val, (eS j).1.isLt, hjpos⟩
            rcases hoptP : (List.range k).find? (fun pos ↦
                (List.range n).any fun j ↦ decide (0 < (reduceAtPos M mask x pos).getD j 0)) with
              _ | pos
            · obtain ⟨p', hp'm, hp'p⟩ := hex_optPos
              have hfalse := List.find?_eq_none.mp hoptP p' hp'm
              rw [hp'p] at hfalse
              exact (hfalse rfl).elim
            · right
              have hpos_lt : pos < k := List.mem_range.mp (List.mem_of_find?_eq_some hoptP)
              have hpos_any := List.find?_some hoptP
              simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hpos_any
              obtain ⟨jPos, hjPos_lt, hjPos_gt⟩ := hpos_any
              let pFin : Fin k := ⟨pos, hpos_lt⟩
              obtain ⟨kPos, hbk_pos, hk_min, hy_mem, hy_out⟩ := hred_eq pFin
              let y := reduceAtPos M mask x pos
              let yv := vecOfList n y
              have hy_nn : ∀ r : Fin n, 0 ≤ yv r := by
                intro r
                by_cases hr : r ∈ S
                · let j := eS.symm ⟨r, hr⟩
                  have hreq : (eS j).1 = r := congrArg Subtype.val (eS.apply_symm_apply ⟨r, hr⟩)
                  have hyj : yv r = xSubVec j -
                      (xSubVec kPos / (A⁻¹ *ᵥ Pi.single pFin 1) kPos) *
                        (A⁻¹ *ᵥ Pi.single pFin 1) j := by
                    change y.getD r.val 0 = _
                    rw [← hreq, hy_mem j]
                  rw [hyj]
                  set b := A⁻¹ *ᵥ Pi.single pFin (1 : ℚ)
                  have hθ_nn : 0 ≤ xSubVec kPos / b kPos :=
                    div_nonneg (hxSub_pos kPos).le hbk_pos.le
                  by_cases hbj : 0 < b j
                  · have hle := hk_min j hbj
                    have hmul := (le_div_iff₀ hbj).mp hle
                    linarith
                  · have hmul : (xSubVec kPos / b kPos) * b j ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos hθ_nn (not_lt.mp hbj)
                    linarith [hxSub_pos j]
                · have h0 : yv r = 0 := hy_out r hr
                  rw [h0]
              have hy_kPos : yv (eS kPos).1 = 0 := by
                change y.getD (eS kPos).1.val 0 = 0
                rw [hy_mem kPos, div_mul_cancel₀ _ (ne_of_gt hbk_pos), sub_self]
              have hS'_sub : posSupp yv ⊆ S.erase (eS kPos).1 := by
                intro r hr
                have hr_pos : 0 < yv r := (Finset.mem_filter.mp hr).2
                have hrS : r ∈ S := by
                  by_contra hnot
                  have h0 : yv r = 0 := hy_out r hnot
                  linarith
                refine Finset.mem_erase.mpr ⟨?_, hrS⟩
                intro heq
                rw [heq] at hr_pos
                linarith
              have hS'_eq : finsetOfMask n (maskPosSupp n y) = posSupp yv :=
                finsetOfMask_maskPosSupp n y
              have hS'_ne : (posSupp yv).Nonempty :=
                ⟨⟨jPos, hjPos_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjPos_gt⟩⟩
              have hS'_mul : ∀ r ∈ posSupp yv, (toSquareMatrix M *ᵥ yv) r ≤ 0 := by
                intro r hr
                have hrS : r ∈ S := (Finset.erase_subset _ S) (hS'_sub hr)
                let j := eS.symm ⟨r, hrS⟩
                have hreq : (eS j).1 = r := congrArg Subtype.val (eS.apply_symm_apply ⟨r, hrS⟩)
                have hMy : (toSquareMatrix M *ᵥ yv) r =
                    (A *ᵥ fun c : Fin k ↦ yv (eS c).1) j := by
                  rw [← hreq]
                  simp only [Matrix.mulVec, dotProduct]
                  rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc ↦ by
                    have h0 : yv c = 0 := hy_out c hc
                    rw [h0, mul_zero])]
                  rw [← Finset.sum_coe_sort S]
                  refine (Fintype.sum_equiv eS _ _ fun c ↦ ?_).symm
                  change (principalSubtable M mask).toMatrix j c * yv (eS c).1 =
                    toSquareMatrix M (eS j).1 (eS c).1 * yv (eS c).1
                  rw [principalSubtable_toMatrix_apply]
                rw [hMy]
                set θ := xSubVec kPos / (A⁻¹ *ᵥ Pi.single pFin (1 : ℚ)) kPos
                have hθ_nn : 0 ≤ θ := div_nonneg (hxSub_pos kPos).le hbk_pos.le
                have hy_fun : (fun c : Fin k ↦ yv (eS c).1) =
                    xSubVec - θ • (A⁻¹ *ᵥ Pi.single pFin (1 : ℚ)) := by
                  ext c
                  exact hy_mem c
                rw [hy_fun, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
                  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hA_det_pos)),
                  Matrix.one_mulVec]
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                have h1 : (A *ᵥ xSubVec) j ≤ 0 := hxSub_pv2s.2.2 j
                have h2 : (0 : ℚ) ≤ θ * (Pi.single pFin (1 : ℚ) : Fin k → ℚ) j := by
                  by_cases hjp : j = pFin
                  · rw [hjp, Pi.single_eq_same, mul_one]; exact hθ_nn
                  · simp [Pi.single_eq_of_ne hjp]
                linarith
              change Good (maskPosSupp n y, y) ∧
                (finsetOfMask n (maskPosSupp n y)).card + (t + 1) ≤ n
              refine ⟨⟨hS'_eq, hS'_eq ▸ hS'_ne, hy_nn, fun r hr ↦ ?_,
                fun r hr ↦ hS'_mul r (hS'_eq ▸ hr)⟩, ?_⟩
              · have hnot : ¬ 0 < yv r := by
                  rw [hS'_eq, mem_posSupp] at hr
                  exact hr
                exact le_antisymm (not_lt.mp hnot) (hy_nn r)
              · rw [hS'_eq]
                have hle1 : (posSupp yv).card ≤ (S.erase (eS kPos).1).card :=
                  Finset.card_le_card hS'_sub
                have hlt1 : (S.erase (eS kPos).1).card + 1 = S.card :=
                  Finset.card_erase_add_one (eS kPos).2
                have hS_card : S.card = (finsetOfMask n st.1).card := congrArg Finset.card hm_eq
                dsimp only [st] at hS_card
                omega
          · left
            simp only [Option.elim_some]
            have hip := List.find?_some hoptE
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hip
            exact (principalMinorSign_nonpos_iff M (maskErase n mask i)).mp hip.2
  obtain hdone | ⟨hgood, hcard⟩ := hinv n le_rfl
  · exact hdone
  · have hpos := Finset.card_pos.mpr hgood.2.1
    omega

/-- **Theorem 2 / Algorithm 1 (`main.tex` L852–883)** correctness: given any `(PV2*)` witness `x`
for `M`, `pv2StarToPV1 (M, x)` returns a `(PV1)` witness for `toSquareMatrix M`. -/
theorem pv2StarToPV1_spec (M : RatTable) (x : List ℚ)
    (hPV2S : IsPV2Star (toSquareMatrix M) (vecOfList M.numRows x)) :
    IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv2StarToPV1 (M, x))) :=
  pv2StarToPV1_spec_of_posSupp M x hPV2S.1 (fun i ↦ (hPV2S.2.1 i).le) fun i _ ↦ hPV2S.2.2 i

/-- **Corollary 1 + Theorem 2 (`main.tex` L813–883)** runs in polynomial time on multi-tape Turing
machines. -/
@[fun_prop]
theorem pv2ToPV1_computableInPolyTime :
    ComputableInPolyTime pv2ToPV1 (encPair RatTable.enc (encList encRat)) encBits := by
  unfold pv2ToPV1
  refine pv2StarToPV1_computableInPolyTime.comp
    ((ratSignConjugate_poly (fst _ _) (snd _ _)).prod ?_)
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  let encQ := encPair (encPair RatTable.enc (encList encRat)) encUnary
  have hget : ComputableInPolyTime (fun q : (RatTable × List ℚ) × ℕ ↦ q.1.2.getD q.2 0)
      encQ encRat :=
    listGetDWithInput ((snd RatTable.enc (encList encRat)).comp
      (fst (encPair RatTable.enc (encList encRat)) encUnary))
      (snd (encPair RatTable.enc (encList encRat)) encUnary) 0
  have hcond : ComputableInPolyTime
      (fun q : (RatTable × List ℚ) × ℕ ↦ decide (q.1.2.getD q.2 0 < 0)) encQ encBool :=
    rat_lt' hget (.const 0)
  have hite := hcond.ite (rat_neg' hget) hget
  simpa only [decide_eq_true_eq] using hite

/-- **Corollary 1 + Theorem 2 (`main.tex` L813–883)** correctness: given any `(PV2)` sign-reversing
vector `x` for `M`, `pv2ToPV1 (M, x)` returns a `(PV1)` witness for `toSquareMatrix M`. -/
theorem pv2ToPV1_spec (M : RatTable) (x : List ℚ)
    (hPV2 : IsPV2 (toSquareMatrix M) (vecOfList M.numRows x)) :
    IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv2ToPV1 (M, x))) := by
  let M' := ratSignConjugate M x
  let x' := (List.range M.numRows).map fun i ↦
    if x.getD i 0 < 0 then -(x.getD i 0) else x.getD i 0
  let s : Fin M.numRows → Bool := fun i ↦ decide (x.getD i.val 0 < 0)
  let D : Matrix (Fin M.numRows) (Fin M.numRows) ℚ := signatureMatrix s
  have hD_sig : IsSignatureMatrix D :=
    ⟨fun i ↦ if s i then (-1 : ℚ) else 1, fun i ↦ by by_cases h : s i <;> simp [h], rfl⟩
  have hM'_eq : toSquareMatrix M' = D * toSquareMatrix M * D := ratSignConjugate_toMatrix M x
  have hx'_eq : vecOfList M.numRows x' = D *ᵥ vecOfList M.numRows x := by
    ext i
    rw [vecOfList_apply]
    dsimp only [x', D]
    rw [signatureMatrix_mulVec, getD_map_range_p2 _ 0 i.isLt, vecOfList_apply]
    dsimp only [s]
    by_cases hi : x.getD i.val 0 < 0
    · simp only [hi, ↓reduceIte, decide_true, neg_mul, one_mul]
    · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true, one_mul]
  have hx'_abs : ∀ i : Fin M.numRows, vecOfList M.numRows x' i = |vecOfList M.numRows x i| := by
    intro i
    rw [vecOfList_apply, vecOfList_apply]
    dsimp only [x']
    rw [getD_map_range_p2 _ 0 i.isLt]
    by_cases hi : x.getD i.val 0 < 0
    · simp only [hi, ↓reduceIte, abs_of_neg hi]
    · simp only [hi, ↓reduceIte, abs_of_nonneg (not_lt.mp hi)]
  have hD_sq : D * D = 1 := isSignatureMatrix_mul_self hD_sig
  have hne0' : vecOfList M.numRows x' ≠ 0 := by
    intro h0
    apply hPV2.1
    ext i
    have hi : |vecOfList M.numRows x i| = 0 := by rw [← hx'_abs i, h0]; rfl
    exact abs_eq_zero.mp hi
  have hnn' : ∀ i : Fin M.numRows, 0 ≤ vecOfList M.numRows x' i := fun i ↦ by
    rw [hx'_abs i]; exact abs_nonneg _
  have hmul' : ∀ i ∈ posSupp (vecOfList M.numRows x'),
      (toSquareMatrix M' *ᵥ vecOfList M.numRows x') i ≤ 0 := by
    intro i hi
    have hx'_pos : 0 < vecOfList M.numRows x' i := (Finset.mem_filter.mp hi).2
    have hprod :
        vecOfList M.numRows x' i * (toSquareMatrix M' *ᵥ vecOfList M.numRows x') i ≤ 0 := by
      have hMx' : toSquareMatrix M' *ᵥ vecOfList M.numRows x' =
          D *ᵥ (toSquareMatrix M *ᵥ vecOfList M.numRows x) := by
        have h1 : (D * toSquareMatrix M * D) *ᵥ (D *ᵥ vecOfList M.numRows x) =
            D *ᵥ (toSquareMatrix M *ᵥ vecOfList M.numRows x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (D * toSquareMatrix M), hD_sq, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        ext j
        have hmat : ∀ r c : Fin M.numRows,
            toSquareMatrix M' r c = (D * toSquareMatrix M * D) r c :=
          fun r c ↦ congrFun (congrFun hM'_eq r) c
        have h2 : (toSquareMatrix M' *ᵥ vecOfList M.numRows x') j =
            ((D * toSquareMatrix M * D) *ᵥ (D *ᵥ vecOfList M.numRows x)) j := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hmat j c, hx'_eq]; rfl
        exact h2.trans (congrFun h1 j)
      rw [hMx', hx'_eq]
      dsimp only [D]
      rw [signatureMatrix_mulVec, signatureMatrix_mulVec]
      by_cases hsi : s i
      · simp only [hsi, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul]
        exact hPV2.2 i
      · simp only [hsi, Bool.false_eq_true, ↓reduceIte, one_mul]
        exact hPV2.2 i
    nlinarith
  have hpv1' : IsPV1 (toSquareMatrix M') (finsetOfMask M.numRows (pv2StarToPV1 (M', x'))) :=
    pv2StarToPV1_spec_of_posSupp M' x' hne0' hnn' hmul'
  change (toSquareMatrix M).principalMinor (finsetOfMask M.numRows (pv2StarToPV1 (M', x'))) ≤ 0
  have hminor_eq : (toSquareMatrix M').principalMinor
        (finsetOfMask M.numRows (pv2StarToPV1 (M', x'))) =
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows (pv2StarToPV1 (M', x'))) := by
    change (toSquareMatrix (ratSignConjugate M x)).principalMinor _ = _
    rw [hM'_eq]
    exact principalMinor_conj_signatureMatrix hD_sig (toSquareMatrix M) _
  rw [← hminor_eq]
  exact hpv1'

end PV2ToPV1

end Papers.arxiv_2110_05644
