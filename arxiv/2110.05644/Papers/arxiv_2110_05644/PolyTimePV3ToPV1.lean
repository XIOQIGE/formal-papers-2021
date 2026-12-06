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

public import Papers.arxiv_2110_05644.PolyTimePV1ToPV3
public import Papers.arxiv_2110_05644.PolyTimeTwoSinksSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial-time reduction `(PV3) → (PV1)` and full equivalence (`arXiv:2110.05644`)

Formalizes the genuine multi-tape Turing machine polynomial-time reduction
(`Turing.MultiTapeTM.ComputableInPolyTime`) and exact correctness proof for
**Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)** of Gordon–Shu (`arXiv:2110.05644`),
completes all six pairwise polynomial-time reductions among `(PV1)`, `(PV2)`, and `(PV3)`, and
provides concrete non-degenerate intended-domain joint non-vacuity witnesses.

## Main definitions

* `liftMask`: embed a subset bitstring indexed by `idxs` into a length-`n` bitstring.
* `pv3ToPV1`: Theorem 4 reduction on the USO-violation branch `(M, q, α, β)` (restriction to
  `T = α ∪ β`, Schur complement on `S = α ∩ β`, signature conjugation to two sinks, and
  `twoSinksToPV1`).
* `pv3WitnessToPV1`: full Theorem 4 reduction on `encPV3Witness` handling both singular and
  USO-violation branches.
* `pv2ToPV3`, `pv3ToPV2`: composed polynomial-time reductions completing the 6-way equivalence.

## Main results

* `pv3ToPV1_computableInPolyTime`, `pv3ToPV1_spec`: polynomial-time computability and correctness
  of Theorem 4 on USO violations.
* `pv3WitnessToPV1_computableInPolyTime`, `pv3WitnessToPV1_spec`: full `(PV3) → (PV1)` certificate.
* `pv2ToPV3_computableInPolyTime`, `pv2ToPV3_spec`, `pv3ToPV2_computableInPolyTime`,
  `pv3ToPV2_spec`: remaining pairwise polynomial-time reductions.
* `nonvacuity_n2_nonsymmetric`, `nonvacuity_n3_twoSinks`: concrete non-symmetric rational witnesses
  inhabiting every headline theorem.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

private theorem getD_map_range_p3 {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem getD_map_p3 {α β : Type*} (f : α → β) (l : List α) (d : β) {i : ℕ}
    (hi : i < l.length) :
    (l.map f).getD i d = f (l[i]'hi) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]

/-! ### Helper: lifting a subset bitstring back through `selectedIndices` -/

section LiftMask

/-- Embed a subset mask `subMask` indexed by `idxs` into a length-`n` mask (`false` outside). -/
@[expose] def liftMask (n : ℕ) (idxs : List ℕ) (subMask : List Bool) : List Bool :=
  (List.range n).map fun r ↦
    ((List.range idxs.length).find? fun pos ↦ decide (idxs.getD pos 0 = r)).elim false
      fun pos ↦ subMask.getD pos false

theorem finsetOfMask_liftMask {n : ℕ} (maskT subMask : List Bool) :
    let idxs := selectedIndices n maskT
    let eT := selectedIndicesEquiv n maskT
    let emb : Fin idxs.length ↪ Fin n :=
      ⟨fun j ↦ (eT j).1, fun _ _ h ↦ eT.injective (Subtype.ext h)⟩
    finsetOfMask n (liftMask n idxs subMask) = (finsetOfMask idxs.length subMask).map emb := by
  intro idxs eT emb
  ext r
  simp only [mem_finsetOfMask, Finset.mem_map, emb]
  unfold liftMask
  rw [getD_map_range_p3 _ false r.isLt]
  rcases hfind : (List.range idxs.length).find? (fun pos ↦ decide (idxs.getD pos 0 = r.val)) with
    _ | pos
  · simp only [Option.elim_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j _ hjeq
    have hj_val : idxs.getD j.val 0 = r.val := by
      rw [List.getD_eq_getElem _ _ j.isLt, ← selectedIndicesEquiv_val n maskT j]
      exact congrArg Fin.val hjeq
    have hfalse := List.find?_eq_none.mp hfind j.val (List.mem_range.mpr j.isLt)
    rw [decide_eq_true hj_val] at hfalse
    exact hfalse rfl
  · simp only [Option.elim_some]
    have hpos_lt : pos < idxs.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hdec := List.find?_some (p := fun pos ↦ decide (idxs.getD pos 0 = r.val)) hfind
    have hpos_val : idxs.getD pos 0 = r.val := of_decide_eq_true hdec
    let pFin : Fin idxs.length := ⟨pos, hpos_lt⟩
    have hp_eq : (eT pFin).1 = r := by
      apply Fin.ext
      rw [selectedIndicesEquiv_val, ← List.getD_eq_getElem _ _ hpos_lt]
      exact hpos_val
    constructor
    · intro htrue
      exact ⟨pFin, htrue, hp_eq⟩
    · rintro ⟨j, hjtrue, hjeq⟩
      have hjp : j = pFin := eT.injective (Subtype.ext (hjeq.trans hp_eq.symm))
      have hpos_eq : pos = j.val := (congrArg Fin.val hjp).symm
      rwa [hpos_eq]

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

private theorem liftMask_base :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ liftMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBits) encBits := by
  let encA := encPair (encPair encUnary (encList encUnary)) encBits
  have hnA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.1.1) encA encUnary :=
    (fst _ _).comp (fst _ _)
  have hidxsA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.1.2)
      encA (encList encUnary) := (snd _ _).comp (fst _ _)
  have hmA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.2) encA encBits :=
    snd _ _
  apply mask_of_encList
  unfold liftMask
  refine mapWithInput (unary_range' hnA) ?_
  let encQ := encPair encA encUnary
  refine optionElimWithInput (encB := encUnary) ?_ (.const false)
    (bitsGetDWithInput (hmA.comp ((fst encA encUnary).comp (fst encQ encUnary)))
      (snd encQ encUnary) false)
  refine findWithInput (unary_range' ((length_list encUnary).comp
    (hidxsA.comp (fst encA encUnary)))) ?_
  exact ComputableInPolyTime.decide_eq' (encB := encUnary)
    (listGetDWithInput (hidxsA.comp ((fst encA encUnary).comp (fst encQ encUnary)))
      (snd encQ encUnary) 0)
    ((snd encA encUnary).comp (fst encQ encUnary))

/-- `liftMask` is computable in polynomial time. -/
theorem liftMask_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {idxs : α → List ℕ} {subMask : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hidxs : ComputableInPolyTime idxs encIn (encList encUnary))
    (hm : ComputableInPolyTime subMask encIn encBits) :
    ComputableInPolyTime (fun a ↦ liftMask (n a) (idxs a) (subMask a)) encIn encBits :=
  (liftMask_base.comp ((hn.prod hidxs).prod hm)).of_enc_eq fun _ ↦ rfl

end LiftMask

/-! ### Theorem 4 (`(PV3) → (PV1)`) and full 6-way polynomial-time equivalence -/

section PV3ToPV1

/-- **Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)** executable algorithm on the
USO-violation branch `(M, q, maskα, maskβ)`: restricts to `T = α ∪ β`, takes the Schur complement
on `S = α ∩ β` (returning `S` immediately if `det(M|_S) ≤ 0`), conjugates by the diagonal
signature matrix `D` so `α \ S` and `β \ S` become sinks, runs `twoSinksToPV1`, and lifts the
resulting non-positive minor back to `Fin n`. -/
@[expose] def pv3ToPV1 (p : (RatTable × List ℚ) × (List Bool × List Bool)) : List Bool :=
  let M := p.1.1
  let q := p.1.2
  let n := M.numRows
  let mα := maskNorm n p.2.1
  let mβ := maskNorm n p.2.2
  let maskT := maskUnion n mα mβ
  let tIdxs := selectedIndices n maskT
  let kT := tIdxs.length
  let MT := principalSubtable M maskT
  let qT := tIdxs.map fun r ↦ q.getD r 0
  let αT := tIdxs.map fun r ↦ mα.getD r false
  let βT := tIdxs.map fun r ↦ mβ.getD r false
  let maskS := maskInter kT αT βT
  if principalMinorSign MT maskS ≤ 0 then
    liftMask n tIdxs maskS
  else
    let M' := ratSchurComplementTable MT maskS
    let q' := ratSchurVecList MT qT maskS
    let scIdxs := selectedIndices kT (maskNot kT maskS)
    let kS := scIdxs.length
    let α' := scIdxs.map fun r ↦ αT.getD r false
    let β' := scIdxs.map fun r ↦ βT.getD r false
    let uα' := ratSolveVec (complementaryTable M' α') q'
    let M'' := ratSignConjugate M' uα'
    let q'' := (List.range kS).map fun j ↦
      if uα'.getD j 0 < 0 then -(q'.getD j 0) else q'.getD j 0
    let γ'' := twoSinksToPV1 ((M'', q''), (α', β'))
    let γT := maskUnion kT maskS (liftMask kT scIdxs γ'')
    liftMask n tIdxs γT

/-- Full **Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)** executable algorithm accepting an
arbitrary `(PV3)` witness (`Sum.inl α` for singular `𝒞(α, M)` or `Sum.inr (q, α, β)` for a USO
violation). -/
@[expose] def pv3WitnessToPV1
    (p : RatTable × (List Bool ⊕ (List ℚ × List Bool × List Bool))) : List Bool :=
  p.2.elim (fun maskα ↦ maskNorm p.1.numRows maskα) (fun qαβ ↦ pv3ToPV1 ((p.1, qαβ.1), qαβ.2))

/-- Composed polynomial-time reduction `(PV2) → (PV3)` via `(PV2) → (PV1) → (PV3)`. -/
@[expose] def pv2ToPV3 (p : RatTable × List ℚ) :
    List Bool ⊕ (List ℚ × List Bool × List Bool) :=
  pv1ToPV3 (p.1, pv2ToPV1 p)

/-- Composed polynomial-time reduction `(PV3) → (PV2)` via `(PV3) → (PV1) → (PV2)`. -/
@[expose] def pv3ToPV2
    (p : RatTable × (List Bool ⊕ (List ℚ × List Bool × List Bool))) : List ℚ :=
  pv1ToPV2 (p.1, pv3WitnessToPV1 p)

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- **Theorem 4 (`(PV3) → (PV1)`)** on USO violations runs in polynomial time on multi-tape Turing
machines. -/
@[fun_prop]
theorem pv3ToPV1_computableInPolyTime :
    ComputableInPolyTime pv3ToPV1
      (encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits)) encBits := by
  let encA := encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits)
  have hM : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.1)
      encA RatTable.enc := (fst _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.2)
      encA (encList encRat) := (snd _ _).comp (fst _ _)
  have hmα0 : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.2.1)
      encA encBits := (fst _ _).comp (snd _ _)
  have hmβ0 : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.2.2)
      encA encBits := (snd _ _).comp (snd _ _)
  have hnr : ComputableInPolyTime
      (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.1.numRows) encA encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  let mαOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ maskNorm p.1.1.numRows p.2.1
  let mβOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ maskNorm p.1.1.numRows p.2.2
  let maskTOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ maskUnion p.1.1.numRows (mαOf p) (mβOf p)
  let tIdxsOf : (RatTable × List ℚ) × (List Bool × List Bool) → List ℕ :=
    fun p ↦ selectedIndices p.1.1.numRows (maskTOf p)
  let kTOf : (RatTable × List ℚ) × (List Bool × List Bool) → ℕ := fun p ↦ (tIdxsOf p).length
  let MTOf : (RatTable × List ℚ) × (List Bool × List Bool) → RatTable :=
    fun p ↦ principalSubtable p.1.1 (maskTOf p)
  let qTOf : (RatTable × List ℚ) × (List Bool × List Bool) → List ℚ :=
    fun p ↦ (tIdxsOf p).map fun r ↦ p.1.2.getD r 0
  let αTOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ (tIdxsOf p).map fun r ↦ (mαOf p).getD r false
  let βTOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ (tIdxsOf p).map fun r ↦ (mβOf p).getD r false
  let maskSOf : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ maskInter (kTOf p) (αTOf p) (βTOf p)
  have hmα : ComputableInPolyTime mαOf encA encBits := maskNorm_poly hnr hmα0
  have hmβ : ComputableInPolyTime mβOf encA encBits := maskNorm_poly hnr hmβ0
  have hmaskT : ComputableInPolyTime maskTOf encA encBits := maskUnion_poly hnr hmα hmβ
  have htIdxs : ComputableInPolyTime tIdxsOf encA (encList encUnary) :=
    selectedIndices_poly hnr hmaskT
  have hkT : ComputableInPolyTime kTOf encA encUnary := (length_list encUnary).comp htIdxs
  have hMT : ComputableInPolyTime MTOf encA RatTable.enc := principalSubtable_poly hM hmaskT
  have hqT : ComputableInPolyTime qTOf encA (encList encRat) :=
    mapWithInput htIdxs (listGetDWithInput (hq.comp (fst encA encUnary)) (snd encA encUnary) 0)
  have hαT : ComputableInPolyTime αTOf encA encBits :=
    mask_of_encList (mapWithInput htIdxs
      (bitsGetDWithInput (hmα.comp (fst encA encUnary)) (snd encA encUnary) false))
  have hβT : ComputableInPolyTime βTOf encA encBits :=
    mask_of_encList (mapWithInput htIdxs
      (bitsGetDWithInput (hmβ.comp (fst encA encUnary)) (snd encA encUnary) false))
  have hmaskS : ComputableInPolyTime maskSOf encA encBits := maskInter_poly hkT hαT hβT
  have hcond : ComputableInPolyTime
      (fun p ↦ decide (principalMinorSign (MTOf p) (maskSOf p) ≤ 0)) encA encBool :=
    intBin_le' (principalMinorSign_poly hMT hmaskS) (.const 0)
  have hthen : ComputableInPolyTime (fun p ↦ liftMask p.1.1.numRows (tIdxsOf p) (maskSOf p))
      encA encBits :=
    liftMask_poly hnr htIdxs hmaskS
  let M'Of : (RatTable × List ℚ) × (List Bool × List Bool) → RatTable :=
    fun p ↦ ratSchurComplementTable (MTOf p) (maskSOf p)
  let q'Of : (RatTable × List ℚ) × (List Bool × List Bool) → List ℚ :=
    fun p ↦ ratSchurVecList (MTOf p) (qTOf p) (maskSOf p)
  let scIdxsOf : (RatTable × List ℚ) × (List Bool × List Bool) → List ℕ :=
    fun p ↦ selectedIndices (kTOf p) (maskNot (kTOf p) (maskSOf p))
  let kSOf : (RatTable × List ℚ) × (List Bool × List Bool) → ℕ := fun p ↦ (scIdxsOf p).length
  let α'Of : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ (scIdxsOf p).map fun r ↦ (αTOf p).getD r false
  let β'Of : (RatTable × List ℚ) × (List Bool × List Bool) → List Bool :=
    fun p ↦ (scIdxsOf p).map fun r ↦ (βTOf p).getD r false
  let uα'Of : (RatTable × List ℚ) × (List Bool × List Bool) → List ℚ :=
    fun p ↦ ratSolveVec (complementaryTable (M'Of p) (α'Of p)) (q'Of p)
  let M''Of : (RatTable × List ℚ) × (List Bool × List Bool) → RatTable :=
    fun p ↦ ratSignConjugate (M'Of p) (uα'Of p)
  let q''Of : (RatTable × List ℚ) × (List Bool × List Bool) → List ℚ :=
    fun p ↦ (List.range (kSOf p)).map fun j ↦
      if (uα'Of p).getD j 0 < 0 then -((q'Of p).getD j 0) else (q'Of p).getD j 0
  have hM' : ComputableInPolyTime M'Of encA RatTable.enc :=
    ratSchurComplementTable_poly hMT hmaskS
  have hq' : ComputableInPolyTime q'Of encA (encList encRat) :=
    ratSchurVecList_poly hMT hqT hmaskS
  have hscIdxs : ComputableInPolyTime scIdxsOf encA (encList encUnary) :=
    selectedIndices_poly hkT (maskNot_poly hkT hmaskS)
  have hkS : ComputableInPolyTime kSOf encA encUnary := (length_list encUnary).comp hscIdxs
  have hα' : ComputableInPolyTime α'Of encA encBits :=
    mask_of_encList (mapWithInput hscIdxs
      (bitsGetDWithInput (hαT.comp (fst encA encUnary)) (snd encA encUnary) false))
  have hβ' : ComputableInPolyTime β'Of encA encBits :=
    mask_of_encList (mapWithInput hscIdxs
      (bitsGetDWithInput (hβT.comp (fst encA encUnary)) (snd encA encUnary) false))
  have huα' : ComputableInPolyTime uα'Of encA (encList encRat) :=
    ratSolveVec_poly (complementaryTable_poly hM' hα') hq'
  have hM'' : ComputableInPolyTime M''Of encA RatTable.enc := ratSignConjugate_poly hM' huα'
  have hq'' : ComputableInPolyTime q''Of encA (encList encRat) := by
    refine mapWithInput (unary_range' hkS) ?_
    have hu_j := listGetDWithInput (huα'.comp (fst encA encUnary)) (snd encA encUnary) 0
    have hq_j := listGetDWithInput (hq'.comp (fst encA encUnary)) (snd encA encUnary) 0
    exact ((rat_lt' hu_j (.const 0)).ite (rat_neg' hq_j) hq_j).of_enc_eq fun _ ↦ by simp
  have hγ'' : ComputableInPolyTime
      (fun p ↦ twoSinksToPV1 ((M''Of p, q''Of p), (α'Of p, β'Of p))) encA encBits :=
    (twoSinksToPV1_computableInPolyTime.comp ((hM''.prod hq'').prod (hα'.prod hβ'))).of_enc_eq
      fun _ ↦ rfl
  have hγT : ComputableInPolyTime
      (fun p ↦ maskUnion (kTOf p) (maskSOf p)
        (liftMask (kTOf p) (scIdxsOf p) (twoSinksToPV1 ((M''Of p, q''Of p), (α'Of p, β'Of p)))))
      encA encBits :=
    maskUnion_poly hkT hmaskS (liftMask_poly hkT hscIdxs hγ'')
  have helse : ComputableInPolyTime
      (fun p ↦ liftMask p.1.1.numRows (tIdxsOf p)
        (maskUnion (kTOf p) (maskSOf p)
          (liftMask (kTOf p) (scIdxsOf p) (twoSinksToPV1 ((M''Of p, q''Of p), (α'Of p, β'Of p))))))
      encA encBits :=
    liftMask_poly hnr htIdxs hγT
  refine (hcond.ite hthen helse).of_enc_eq fun p ↦ ?_
  apply congrArg encBits
  have hdef : pv3ToPV1 p =
      if principalMinorSign (MTOf p) (maskSOf p) ≤ 0 then
        liftMask p.1.1.numRows (tIdxsOf p) (maskSOf p)
      else
        liftMask p.1.1.numRows (tIdxsOf p)
          (maskUnion (kTOf p) (maskSOf p)
            (liftMask (kTOf p) (scIdxsOf p)
              (twoSinksToPV1 ((M''Of p, q''Of p), (α'Of p, β'Of p))))) := rfl
  rw [hdef]
  simp only [decide_eq_true_eq]

section WitnessAndComposedPoly

attribute [local irreducible] pv3ToPV1 pv3WitnessToPV1 pv1ToPV2 pv2ToPV1 pv1ToPV3

/-- **Theorem 4 (`(PV3) → (PV1)`)** on full `(PV3)` witnesses (`encPV3Witness`) runs in polynomial
time on multi-tape Turing machines. -/
@[fun_prop]
theorem pv3WitnessToPV1_computableInPolyTime :
    ComputableInPolyTime pv3WitnessToPV1 (encPair RatTable.enc encPV3Witness) encBits := by
  have hl : ComputableInPolyTime (fun p : RatTable × List Bool ↦ maskNorm p.1.numRows p.2)
      (encPair RatTable.enc encBits) encBits :=
    maskNorm_poly
      ((show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp
        (fst RatTable.enc encBits))
      (snd RatTable.enc encBits)
  have hr : ComputableInPolyTime
      (fun p : RatTable × (List ℚ × List Bool × List Bool) ↦
        pv3ToPV1 ((p.1, p.2.1), p.2.2))
      (encPair RatTable.enc (encPair (encList encRat) (encPair encBits encBits))) encBits := by
    let encB := encPair RatTable.enc (encPair (encList encRat) (encPair encBits encBits))
    have hM : ComputableInPolyTime (fun p : RatTable × (List ℚ × List Bool × List Bool) ↦ p.1)
        encB RatTable.enc := fst _ _
    have hq : ComputableInPolyTime (fun p : RatTable × (List ℚ × List Bool × List Bool) ↦ p.2.1)
        encB (encList encRat) := (fst _ _).comp (snd _ _)
    have hαβ : ComputableInPolyTime (fun p : RatTable × (List ℚ × List Bool × List Bool) ↦ p.2.2)
        encB (encPair encBits encBits) := (snd _ _).comp (snd _ _)
    exact pv3ToPV1_computableInPolyTime.comp ((hM.prod hq).prod hαβ)
  refine (sumElimSnd (left := fun M mask ↦ maskNorm M.numRows mask)
    (right := fun M w ↦ pv3ToPV1 ((M, w.1), w.2)) hl hr).of_enc_eq fun p ↦ ?_
  unfold pv3WitnessToPV1
  rfl

/-- Composed reduction `(PV2) → (PV3)` runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem pv2ToPV3_computableInPolyTime :
    ComputableInPolyTime pv2ToPV3 (encPair RatTable.enc (encList encRat)) encPV3Witness :=
  (pv1ToPV3_computableInPolyTime.comp
    ((fst RatTable.enc (encList encRat)).prod pv2ToPV1_computableInPolyTime)).of_enc_eq
    fun _ ↦ rfl

/-- Composed reduction `(PV3) → (PV2)` runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem pv3ToPV2_computableInPolyTime :
    ComputableInPolyTime pv3ToPV2 (encPair RatTable.enc encPV3Witness) (encList encRat) :=
  (pv1ToPV2_computableInPolyTime.comp
    ((fst RatTable.enc encPV3Witness).prod pv3WitnessToPV1_computableInPolyTime)).of_enc_eq
    fun _ ↦ rfl

end WitnessAndComposedPoly

/-- **Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)** correctness on USO violations: given
`(M, q, maskα, maskβ)` satisfying `IsPV3 (toSquareMatrix M) (Sum.inr (q, α, β))`, `pv3ToPV1`
returns a valid `(PV1)` non-positive principal minor witness for `toSquareMatrix M`. -/
theorem pv3ToPV1_spec (M : RatTable) (q : List ℚ) (maskα maskβ : List Bool)
    (hw : IsPV3 (toSquareMatrix M)
      (Sum.inr (vecOfList M.numRows q, finsetOfMask M.numRows maskα,
        finsetOfMask M.numRows maskβ))) :
    IsPV1 (toSquareMatrix M)
      (finsetOfMask M.numRows (pv3ToPV1 ((M, q), (maskα, maskβ)))) := by
  rcases hw with ⟨hne, hCα, hCβ, hnz, hout⟩
  let n := M.numRows
  let mα := maskNorm n maskα
  let mβ := maskNorm n maskβ
  let α := finsetOfMask n maskα
  let β := finsetOfMask n maskβ
  have hmα_eq : finsetOfMask n mα = α := finsetOfMask_maskNorm n maskα
  have hmβ_eq : finsetOfMask n mβ = β := finsetOfMask_maskNorm n maskβ
  let maskT := maskUnion n mα mβ
  let T := α ∪ β
  have hT_eq : finsetOfMask n maskT = T := by
    rw [finsetOfMask_maskUnion, hmα_eq, hmβ_eq]
  let tIdxs := selectedIndices n maskT
  let MT := principalSubtable M maskT
  let kT := MT.numRows
  let eT0 : Fin kT ≃ ↥(finsetOfMask n maskT) := selectedIndicesEquiv n maskT
  let eT : Fin kT ≃ ↥T := eT0.trans (Equiv.subtypeEquivRight fun i ↦ by rw [hT_eq])
  let embT : Fin kT ↪ Fin n := ⟨fun j ↦ (eT j).1, fun _ _ h ↦ eT.injective (Subtype.ext h)⟩
  let qT := tIdxs.map fun r ↦ q.getD r 0
  let αT := tIdxs.map fun r ↦ mα.getD r false
  let βT := tIdxs.map fun r ↦ mβ.getD r false
  let maskS := maskInter kT αT βT
  have hMT_sub : toSquareMatrix MT = (toSquareMatrix M).submatrix embT embT := by
    ext a b
    exact principalSubtable_toMatrix_apply M maskT a b
  have hqT_vec : vecOfList kT qT = fun j ↦ vecOfList n q (eT j).1 := by
    ext j
    simp only [vecOfList_apply, qT]
    rw [getD_map_p3 _ _ 0 j.isLt]
    have hv : tIdxs[j.val]'j.isLt = (eT j).1.val := (selectedIndicesEquiv_val n maskT j).symm
    rw [hv]
  have hαT_set : finsetOfMask kT αT = Finset.univ.filter fun j ↦ (eT j).1 ∈ α := by
    ext j
    simp only [mem_finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, αT]
    rw [getD_map_p3 _ _ false j.isLt]
    have hv : tIdxs[j.val]'j.isLt = (eT j).1.val := (selectedIndicesEquiv_val n maskT j).symm
    rw [hv, ← mem_finsetOfMask, hmα_eq]
  have hβT_set : finsetOfMask kT βT = Finset.univ.filter fun j ↦ (eT j).1 ∈ β := by
    ext j
    simp only [mem_finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, βT]
    rw [getD_map_p3 _ _ false j.isLt]
    have hv : tIdxs[j.val]'j.isLt = (eT j).1.val := (selectedIndicesEquiv_val n maskT j).symm
    rw [hv, ← mem_finsetOfMask, hmβ_eq]
  -- Compare `MT` with the canonical `Fintype.equivFinOfCardEq` restriction from `USOToMinor.lean`.
  let eFinT : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  let σT : Fin kT ≃ Fin T.card := eT.trans eFinT
  let MT_c : Matrix (Fin T.card) (Fin T.card) ℚ :=
    (principalSubmatrix (toSquareMatrix M) T).submatrix eFinT.symm eFinT.symm
  let qT_c : Fin T.card → ℚ := fun j ↦ vecOfList n q (eFinT.symm j).1
  let αT_c : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (eFinT.symm j).1 ∈ α
  let βT_c : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (eFinT.symm j).1 ∈ β
  obtain ⟨hCαT_c, hvalαT_c⟩ :=
    complementaryMatrix_inv_mulVec_restrict_superset (α := α) (T := T)
      (toSquareMatrix M) (vecOfList n q) Finset.subset_union_left hCα
  obtain ⟨hCβT_c, hvalβT_c⟩ :=
    complementaryMatrix_inv_mulVec_restrict_superset (α := β) (T := T)
      (toSquareMatrix M) (vecOfList n q) Finset.subset_union_right hCβ
  -- Transfer `complementaryMatrix` inverse across the bijection `σT : Fin kT ≃ Fin T.card`.
  have htransfer : ∀ (γ : Finset (Fin kT)) (γ_c : Finset (Fin T.card)),
      (∀ j : Fin kT, j ∈ γ ↔ σT j ∈ γ_c) →
      (complementaryMatrix γ_c MT_c).det ≠ 0 →
      (complementaryMatrix γ (toSquareMatrix MT)).det ≠ 0 ∧
        ∀ j : Fin kT,
          ((complementaryMatrix γ (toSquareMatrix MT))⁻¹ *ᵥ vecOfList kT qT) j =
            ((complementaryMatrix γ_c MT_c)⁻¹ *ᵥ qT_c) (σT j) := by
    intro γ γ_c hiff hdet_c
    have hCsub : complementaryMatrix γ (toSquareMatrix MT) =
        (complementaryMatrix γ_c MT_c).submatrix σT σT := by
      ext r c
      simp only [Matrix.submatrix_apply, complementaryMatrix_apply, hiff c]
      by_cases hc : σT c ∈ γ_c
      · simp only [hc, ↓reduceIte]
        simp only [hMT_sub, MT_c, Matrix.submatrix_apply, principalSubmatrix_apply, embT, σT,
          Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      · simp only [hc, ↓reduceIte]
        by_cases h : r = c
        · subst h; simp
        · have h' : σT r ≠ σT c := fun h' ↦ h (σT.injective h')
          simp [h, h']
    have hdet : (complementaryMatrix γ (toSquareMatrix MT)).det ≠ 0 := by
      rw [hCsub, Matrix.det_submatrix_equiv_self]
      exact hdet_c
    refine ⟨hdet, fun j ↦ ?_⟩
    set v_c := (complementaryMatrix γ_c MT_c)⁻¹ *ᵥ qT_c
    have hCv_c : complementaryMatrix γ_c MT_c *ᵥ v_c = qT_c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_c),
        Matrix.one_mulVec]
    have hCv : complementaryMatrix γ (toSquareMatrix MT) *ᵥ (fun i ↦ v_c (σT i)) =
        vecOfList kT qT := by
      ext r
      rw [hqT_vec, hCsub]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [Fintype.sum_equiv σT _ (fun c ↦ complementaryMatrix γ_c MT_c (σT r) c * v_c c)
        fun _ ↦ rfl]
      have hr := congrFun hCv_c (σT r)
      simpa only [Matrix.mulVec, dotProduct, qT_c, σT, Equiv.trans_apply,
        Equiv.symm_apply_apply] using hr
    have hinv : (complementaryMatrix γ (toSquareMatrix MT))⁻¹ *ᵥ vecOfList kT qT =
        fun i ↦ v_c (σT i) := by
      rw [← hCv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    exact congrFun hinv j
  have ⟨hCαT, hvalαT⟩ := htransfer (finsetOfMask kT αT) αT_c
    (fun j ↦ by simp [hαT_set, αT_c, σT]) hCαT_c
  have ⟨hCβT, hvalβT⟩ := htransfer (finsetOfMask kT βT) βT_c
    (fun j ↦ by simp [hβT_set, βT_c, σT]) hCβT_c
  have hvalαT' : ∀ j : Fin kT,
      ((complementaryMatrix (finsetOfMask kT αT) (toSquareMatrix MT))⁻¹ *ᵥ vecOfList kT qT) j =
        ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q) (eT j).1 := fun j ↦ by
    rw [hvalαT j, hvalαT_c (σT j)]
    simp only [σT, eFinT, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hvalβT' : ∀ j : Fin kT,
      ((complementaryMatrix (finsetOfMask kT βT) (toSquareMatrix MT))⁻¹ *ᵥ vecOfList kT qT) j =
        ((complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q) (eT j).1 := fun j ↦ by
    rw [hvalβT j, hvalβT_c (σT j)]
    simp only [σT, eFinT, Equiv.trans_apply, Equiv.symm_apply_apply]
  let S := finsetOfMask kT maskS
  have hS_eq : S = finsetOfMask kT αT ∩ finsetOfMask kT βT := finsetOfMask_maskInter kT αT βT
  unfold pv3ToPV1
  dsimp only
  split_ifs with hS_le
  · have hminorS : (toSquareMatrix MT).principalMinor S ≤ 0 :=
      (principalMinorSign_nonpos_iff MT maskS).mp hS_le
    change (toSquareMatrix M).principalMinor (finsetOfMask n (liftMask n tIdxs maskS)) ≤ 0
    rw [finsetOfMask_liftMask maskT maskS]
    change (toSquareMatrix M).principalMinor (S.map embT) ≤ 0
    rwa [← Matrix.principalMinor_submatrix (toSquareMatrix M) embT S, ← hMT_sub]
  · have hMS_pos : 0 < (toSquareMatrix MT).principalMinor S :=
      (principalMinorSign_pos_iff MT maskS).mp (not_le.mp hS_le)
    let M' := ratSchurComplementTable MT maskS
    let q' := ratSchurVecList MT qT maskS
    let scIdxs := selectedIndices kT (maskNot kT maskS)
    let kS := M'.numRows
    let eC : Fin kS ≃ ↥Sᶜ := complIndicesEquiv kT maskS
    let α' := scIdxs.map fun r ↦ αT.getD r false
    let β' := scIdxs.map fun r ↦ βT.getD r false
    have hM'_eq : toSquareMatrix M' =
        (principalSchurComplement (toSquareMatrix MT) S).submatrix eC eC :=
      (ratSchurComplementTable_toMatrix (ne_of_gt hMS_pos)).2.2
    have hq'_eq : vecOfList kS q' =
        fun a ↦ schurVec (toSquareMatrix MT) S (vecOfList kT qT) (eC a) :=
      (ratSchurVecList_eq (ne_of_gt hMS_pos)).2
    have hα'_set : finsetOfMask kS α' =
        Finset.univ.filter fun a ↦ (eC a).1 ∈ finsetOfMask kT αT := by
      ext a
      simp only [mem_finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, α']
      rw [getD_map_p3 _ _ false a.isLt]
      have hv : scIdxs[a.val]'a.isLt = (eC a).1.val := (complIndicesEquiv_val kT maskS a).symm
      rw [hv, ← mem_finsetOfMask]
    have hβ'_set : finsetOfMask kS β' =
        Finset.univ.filter fun a ↦ (eC a).1 ∈ finsetOfMask kT βT := by
      ext a
      simp only [mem_finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, β']
      rw [getD_map_p3 _ _ false a.isLt]
      have hv : scIdxs[a.val]'a.isLt = (eC a).1.val := (complIndicesEquiv_val kT maskS a).symm
      rw [hv, ← mem_finsetOfMask]
    -- Transfer `complementaryMatrix_inv_mulVec_schurComplement` across `eC` vs `eFinS`.
    let eFinS : ↥Sᶜ ≃ Fin Sᶜ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)
    let σS : Fin kS ≃ Fin Sᶜ.card := eC.trans eFinS
    let M'_c : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) ℚ :=
      (principalSchurComplement (toSquareMatrix MT) S).submatrix eFinS.symm eFinS.symm
    let q'_c : Fin Sᶜ.card → ℚ :=
      fun j ↦ schurVec (toSquareMatrix MT) S (vecOfList kT qT) (eFinS.symm j)
    let α'_c : Finset (Fin Sᶜ.card) :=
      Finset.univ.filter fun j ↦ (eFinS.symm j).1 ∈ finsetOfMask kT αT
    let β'_c : Finset (Fin Sᶜ.card) :=
      Finset.univ.filter fun j ↦ (eFinS.symm j).1 ∈ finsetOfMask kT βT
    obtain ⟨hCα'_c, hvalα'_c⟩ := complementaryMatrix_inv_mulVec_schurComplement (toSquareMatrix MT)
      (vecOfList kT qT) (hS_eq ▸ Finset.inter_subset_left) (ne_of_gt hMS_pos) hCαT
    obtain ⟨hCβ'_c, hvalβ'_c⟩ := complementaryMatrix_inv_mulVec_schurComplement (toSquareMatrix MT)
      (vecOfList kT qT) (hS_eq ▸ Finset.inter_subset_right) (ne_of_gt hMS_pos) hCβT
    have htransferS : ∀ (γ : Finset (Fin kS)) (γ_c : Finset (Fin Sᶜ.card)),
        (∀ a : Fin kS, a ∈ γ ↔ σS a ∈ γ_c) →
        (complementaryMatrix γ_c M'_c).det ≠ 0 →
        (complementaryMatrix γ (toSquareMatrix M')).det ≠ 0 ∧
          ∀ a : Fin kS,
            ((complementaryMatrix γ (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') a =
              ((complementaryMatrix γ_c M'_c)⁻¹ *ᵥ q'_c) (σS a) := by
      intro γ γ_c hiff hdet_c
      have hCsub : complementaryMatrix γ (toSquareMatrix M') =
          (complementaryMatrix γ_c M'_c).submatrix σS σS := by
        ext r c
        simp only [Matrix.submatrix_apply, complementaryMatrix_apply, hiff c]
        by_cases hc : σS c ∈ γ_c
        · simp only [hc, ↓reduceIte]
          rw [hM'_eq]
          change -(principalSchurComplement (toSquareMatrix MT) S (eC r) (eC c)) =
            -(principalSchurComplement (toSquareMatrix MT) S
              (eFinS.symm (eFinS (eC r))) (eFinS.symm (eFinS (eC c))))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        · simp only [hc, ↓reduceIte]
          by_cases h : r = c
          · subst h; simp
          · have h' : σS r ≠ σS c := fun h' ↦ h (σS.injective h')
            simp [h, h']
      have hdet : (complementaryMatrix γ (toSquareMatrix M')).det ≠ 0 := by
        rw [hCsub, Matrix.det_submatrix_equiv_self]
        exact hdet_c
      refine ⟨hdet, fun a ↦ ?_⟩
      set v_c := (complementaryMatrix γ_c M'_c)⁻¹ *ᵥ q'_c
      have hCv_c : complementaryMatrix γ_c M'_c *ᵥ v_c = q'_c := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_c),
          Matrix.one_mulVec]
      have hCv : complementaryMatrix γ (toSquareMatrix M') *ᵥ (fun i ↦ v_c (σS i)) =
          vecOfList kS q' := by
        ext r
        rw [hq'_eq, hCsub]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rw [Fintype.sum_equiv σS _ (fun c ↦ complementaryMatrix γ_c M'_c (σS r) c * v_c c)
          fun _ ↦ rfl]
        have hr := congrFun hCv_c (σS r)
        simpa only [Matrix.mulVec, dotProduct, q'_c, σS, Equiv.trans_apply,
          Equiv.symm_apply_apply] using hr
      have hinv : (complementaryMatrix γ (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q' =
          fun i ↦ v_c (σS i) := by
        rw [← hCv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      exact congrFun hinv a
    obtain ⟨hCα', hvalα'⟩ := htransferS (finsetOfMask kS α') α'_c
      (fun a ↦ by simp [hα'_set, α'_c, σS]) hCα'_c
    obtain ⟨hCβ', hvalβ'⟩ := htransferS (finsetOfMask kS β') β'_c
      (fun a ↦ by simp [hβ'_set, β'_c, σS]) hCβ'_c
    have hvalα'' : ∀ a : Fin kS,
        ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') a =
          ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q) (eT (eC a).1).1 := by
      intro a
      rw [hvalα' a]
      dsimp only [α'_c, M'_c, q'_c, eFinS]
      rw [hvalα'_c (σS a)]
      simp only [σS, eFinS, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hvalαT' (eC a).1
    have hvalβ'' : ∀ a : Fin kS,
        ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') a =
          ((complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q) (eT (eC a).1).1 := by
      intro a
      rw [hvalβ' a]
      dsimp only [β'_c, M'_c, q'_c, eFinS]
      rw [hvalβ'_c (σS a)]
      simp only [σS, eFinS, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hvalβT' (eC a).1
    have hcoord_sd : ∀ a : Fin kS, (eT (eC a).1).1 ∈ symmDiff α β := by
      intro a
      set y : Fin kT := (eC a).1
      have hxT : (eT y).1 ∈ T := (eT y).2
      have hxNotS : y ∉ S := Finset.mem_compl.mp (eC a).2
      rw [hS_eq, Finset.mem_inter, hαT_set, hβT_set] at hxNotS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hxNotS
      simp only [T, Finset.mem_union] at hxT
      simp only [Finset.mem_symmDiff]
      rcases hxT with h1 | h2
      · exact Or.inl ⟨h1, hxNotS h1⟩
      · exact Or.inr ⟨h2, fun h1 ↦ hxNotS h1 h2⟩
    have hne' : finsetOfMask kS α' ≠ finsetOfMask kS β' := by
      intro heq
      apply hne
      ext x
      by_cases hxT : x ∈ T
      · let y : Fin kT := eT.symm ⟨x, hxT⟩
        have hy_val : (eT y).1 = x := congrArg Subtype.val (eT.apply_symm_apply ⟨x, hxT⟩)
        by_cases hyS : y ∈ S
        · rw [hS_eq, Finset.mem_inter, hαT_set, hβT_set] at hyS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_val] at hyS
          exact ⟨fun _ ↦ hyS.2, fun _ ↦ hyS.1⟩
        · let a : Fin kS := eC.symm ⟨y, Finset.mem_compl.mpr hyS⟩
          have ha_val : (eC a).1 = y := congrArg Subtype.val (eC.apply_symm_apply ⟨y, _⟩)
          have hmem := congrArg (a ∈ ·) heq
          simp only [hα'_set, hβ'_set, Finset.mem_filter, Finset.mem_univ, true_and, ha_val,
            hαT_set, hβT_set, hy_val] at hmem
          exact eq_iff_iff.mp hmem
      · have hna : x ∉ α := fun h ↦ hxT (Finset.mem_union_left _ h)
        have hnb : x ∉ β := fun h ↦ hxT (Finset.mem_union_right _ h)
        exact ⟨fun h ↦ (hna h).elim, fun h ↦ (hnb h).elim⟩
    -- Signature conjugation `M'' = D M' D`, `q'' = D q'` creates two distinct sinks `α'`, `β'`.
    let uα' := ratSolveVec (complementaryTable M' α') q'
    have huα'_vec : vecOfList kS uα' =
        (complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q' :=
      (ratSolveVec_complementaryTable (M := M') (mask := α') hCα' q').2
    let sgnBool : Fin kS → Bool := fun j ↦ decide (uα'.getD j.val 0 < 0)
    let D : Matrix (Fin kS) (Fin kS) ℚ := signatureMatrix sgnBool
    have hD_sig : IsSignatureMatrix D :=
      ⟨fun j ↦ if sgnBool j then (-1 : ℚ) else 1, fun j ↦ by by_cases h : sgnBool j <;> simp [h],
        rfl⟩
    let M'' := ratSignConjugate M' uα'
    let q'' := (List.range kS).map fun j ↦
      if uα'.getD j 0 < 0 then -(q'.getD j 0) else q'.getD j 0
    have hM''_eq : toSquareMatrix M'' = D * toSquareMatrix M' * D :=
      ratSignConjugate_toMatrix M' uα'
    have hq''_eq : vecOfList kS q'' = D *ᵥ vecOfList kS q' := by
      ext j
      dsimp only [q'', D]
      rw [vecOfList_apply, signatureMatrix_mulVec, getD_map_range_p3 _ 0 j.isLt, vecOfList_apply]
      dsimp only [sgnBool]
      by_cases hj : uα'.getD j.val 0 < 0
      · simp only [hj, ↓reduceIte, decide_true, neg_mul, one_mul]
      · simp only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, one_mul]
    have hCα'' : (complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'')).det ≠ 0 := by
      rw [hM''_eq, det_complementaryMatrix, principalMinor_conj_signatureMatrix hD_sig]
      rwa [det_complementaryMatrix] at hCα'
    have hCβ'' : (complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'')).det ≠ 0 := by
      rw [hM''_eq, det_complementaryMatrix, principalMinor_conj_signatureMatrix hD_sig]
      rwa [det_complementaryMatrix] at hCβ'
    have hsinkα'' : IsSink (toSquareMatrix M'') (vecOfList kS q'') (finsetOfMask kS α') := by
      refine ⟨hCα'', fun j ↦ ?_⟩
      change 0 < ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M''))⁻¹ *ᵥ
        vecOfList kS q'') j
      rw [hM''_eq, hq''_eq,
        complementaryMatrix_conj_signatureMatrix_inv_mulVec hD_sig _ _ _ hCα']
      have hdiag : (D *ᵥ ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ
          vecOfList kS q')) j = (if sgnBool j then (-1 : ℚ) else 1) *
          ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') j :=
        Matrix.mulVec_diagonal _ _ j
      change 0 < (D *ᵥ ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ
        vecOfList kS q')) j
      rw [hdiag]
      have hu_j : uα'.getD j.val 0 =
          ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') j :=
        congrFun huα'_vec j
      have hne0 : ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ
          vecOfList kS q') j ≠ 0 := by
        rw [hvalα'' j]; exact (hnz _ (hcoord_sd j)).1
      dsimp only [sgnBool]
      by_cases hj : uα'.getD j.val 0 < 0
      · simp only [hj, decide_true, ↓reduceIte]
        rw [hu_j] at hj
        linarith
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [hu_j] at hj
        exact lt_of_le_of_ne (not_lt.mp hj) hne0.symm
    have hsinkβ'' : IsSink (toSquareMatrix M'') (vecOfList kS q'') (finsetOfMask kS β') := by
      refine ⟨hCβ'', fun j ↦ ?_⟩
      change 0 < ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M''))⁻¹ *ᵥ
        vecOfList kS q'') j
      rw [hM''_eq, hq''_eq,
        complementaryMatrix_conj_signatureMatrix_inv_mulVec hD_sig _ _ _ hCβ']
      have hdiag : (D *ᵥ ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ
          vecOfList kS q')) j = (if sgnBool j then (-1 : ℚ) else 1) *
          ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') j :=
        Matrix.mulVec_diagonal _ _ j
      change 0 < (D *ᵥ ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ
        vecOfList kS q')) j
      rw [hdiag]
      have hu_j : uα'.getD j.val 0 =
          ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ vecOfList kS q') j :=
        congrFun huα'_vec j
      have hout_eq := (outmap_eq_iff (vecOfList n q) α β (toSquareMatrix M)
        (eT (eC j).1).1).mp (hout _ (hcoord_sd j))
      have hα_ne0 : ((complementaryMatrix (finsetOfMask kS α') (toSquareMatrix M'))⁻¹ *ᵥ
          vecOfList kS q') j ≠ 0 := by
        rw [hvalα'' j]; exact (hnz _ (hcoord_sd j)).1
      have hβ_ne0 : ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ
          vecOfList kS q') j ≠ 0 := by
        rw [hvalβ'' j]; exact (hnz _ (hcoord_sd j)).2
      dsimp only [sgnBool]
      by_cases hj : uα'.getD j.val 0 < 0
      · simp only [hj, decide_true, ↓reduceIte]
        rw [hu_j, hvalα'' j] at hj
        have hnotpos : ¬ 0 < ((complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q)
            (eT (eC j).1).1 := fun hp ↦ (not_lt.mpr hj.le) (hout_eq.mpr hp)
        rw [← hvalβ'' j] at hnotpos
        have hlt : ((complementaryMatrix (finsetOfMask kS β') (toSquareMatrix M'))⁻¹ *ᵥ
            vecOfList kS q') j < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) hβ_ne0
        linarith
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [hu_j] at hj
        have hαpos : 0 < ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q)
            (eT (eC j).1).1 := by
          rw [← hvalα'' j]; exact lt_of_le_of_ne (not_lt.mp hj) hα_ne0.symm
        rw [hvalβ'' j]
        exact hout_eq.mp hαpos
    -- Apply `twoSinksToPV1_spec` and lift `γ''` back through `D`, `S`, and `T`.
    let γ'' := twoSinksToPV1 ((M'', q''), (α', β'))
    have hγ'' : IsPV1 (toSquareMatrix M'') (finsetOfMask kS γ'') :=
      twoSinksToPV1_spec M'' q'' α' β' hne' hsinkα'' hsinkβ''
    have hγ'_minor : (toSquareMatrix M').principalMinor (finsetOfMask kS γ'') ≤ 0 := by
      have h1 : (toSquareMatrix M'').principalMinor (finsetOfMask kS γ'') ≤ 0 := hγ''
      rw [hM''_eq] at h1
      change (D * toSquareMatrix M' * D).principalMinor (finsetOfMask kS γ'') ≤ 0 at h1
      rwa [principalMinor_conj_signatureMatrix hD_sig] at h1
    let embC : Fin kS ↪ ↥Sᶜ := ⟨eC, eC.injective⟩
    let γSc : Finset ↥Sᶜ := (finsetOfMask kS γ'').map embC
    have hminorSc : (principalSchurComplement (toSquareMatrix MT) S).principalMinor γSc ≤ 0 := by
      rw [hM'_eq] at hγ'_minor
      change ((principalSchurComplement (toSquareMatrix MT) S).submatrix embC embC).principalMinor
        (finsetOfMask kS γ'') ≤ 0 at hγ'_minor
      rwa [Matrix.principalMinor_submatrix] at hγ'_minor
    let embVal : ↥Sᶜ ↪ Fin kT := ⟨Subtype.val, Subtype.val_injective⟩
    have hminorT : (toSquareMatrix MT).principalMinor (S ∪ γSc.map embVal) ≤ 0 := by
      rw [principalMinor_union_eq_mul_schurComplement (toSquareMatrix MT) (ne_of_gt hMS_pos) γSc]
      exact mul_nonpos_of_nonneg_of_nonpos hMS_pos.le hminorSc
    let γT := maskUnion kT maskS (liftMask kT scIdxs γ'')
    have heC_eq : ∀ a : Fin kS,
        (eC a).1 = (selectedIndicesEquiv kT (maskNot kT maskS) a).1 := fun a ↦
      Fin.ext ((complIndicesEquiv_val kT maskS a).trans
        (selectedIndicesEquiv_val kT (maskNot kT maskS) a).symm)
    have hγT_eq : finsetOfMask kT γT = S ∪ γSc.map embVal := by
      rw [finsetOfMask_maskUnion, finsetOfMask_liftMask (maskNot kT maskS) γ'']
      congr 1
      ext y
      simp only [Finset.mem_map, γSc, embC, embVal]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨eC a, ⟨a, ha, rfl⟩, heC_eq a⟩
      · rintro ⟨⟨z, hz⟩, ⟨a, ha, hza⟩, rfl⟩
        refine ⟨a, ha, ?_⟩
        change (selectedIndicesEquiv kT (maskNot kT maskS) a).1 = z
        rw [← heC_eq a]
        exact congrArg Subtype.val hza
    change (toSquareMatrix M).principalMinor (finsetOfMask n (liftMask n tIdxs γT)) ≤ 0
    rw [finsetOfMask_liftMask maskT γT]
    change (toSquareMatrix M).principalMinor ((finsetOfMask kT γT).map embT) ≤ 0
    rw [← Matrix.principalMinor_submatrix (toSquareMatrix M) embT (finsetOfMask kT γT),
      ← hMT_sub, hγT_eq]
    exact hminorT

/-- Full **Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)** correctness on `encPV3Witness`. -/
theorem pv3WitnessToPV1_spec (M : RatTable)
    (w : List Bool ⊕ (List ℚ × List Bool × List Bool))
    (hw : IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows w)) :
    IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv3WitnessToPV1 (M, w))) := by
  cases w with
  | inl maskα =>
    simp only [pv3WitnessToPV1, Sum.elim_inl, finsetOfMask_maskNorm]
    rw [decodePV3Witness_inl, isPV3_inl_iff, det_complementaryMatrix] at hw
    have hpow : (-1 : ℚ) ^ (finsetOfMask M.numRows maskα).card ≠ 0 := pow_ne_zero _ (by norm_num)
    have h0 : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskα) = 0 :=
      (mul_eq_zero.mp hw).resolve_left hpow
    rw [isPV1_iff, h0]
  | inr qαβ =>
    rcases qαβ with ⟨q, maskα, maskβ⟩
    exact pv3ToPV1_spec M q maskα maskβ hw

/-- Correctness of the composed polynomial-time reduction `(PV2) → (PV3)`. -/
theorem pv2ToPV3_spec (M : RatTable) (x : List ℚ)
    (hPV2 : IsPV2 (toSquareMatrix M) (vecOfList M.numRows x)) :
    IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows (pv2ToPV3 (M, x))) ∧
      (∀ q α' β', decodePV3Witness M.numRows (pv2ToPV3 (M, x)) = Sum.inr (q, α', β') →
        IsNondegenerateMatrix (toSquareMatrix M) →
        IsNondegenerateVector (toSquareMatrix M) q) :=
  pv1ToPV3_spec M (pv2ToPV1 (M, x)) (pv2ToPV1_spec M x hPV2)

/-- Correctness of the composed polynomial-time reduction `(PV3) → (PV2)`. -/
theorem pv3ToPV2_spec (M : RatTable)
    (w : List Bool ⊕ (List ℚ × List Bool × List Bool))
    (hw : IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows w)) :
    (pv3ToPV2 (M, w)).length = M.numRows ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows (pv3ToPV2 (M, w))) :=
  pv1ToPV2_spec M (pv3WitnessToPV1 (M, w)) (pv3WitnessToPV1_spec M w hw)

end PV3ToPV1

/-! ### Concrete non-degenerate intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

private theorem nonvacuity_n2_aux (M : RatTable) (mask : List Bool) (x : List ℚ)
    (hrows : M.numRows = 2)
    (hnsym : toSquareMatrix M ≠ (toSquareMatrix M)ᵀ)
    (hnd : IsNondegenerateMatrix (toSquareMatrix M))
    (hPV1 : IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask))
    (hPV2 : IsPV2 (toSquareMatrix M) (vecOfList M.numRows x)) :
    ∃ (M : RatTable) (mask : List Bool) (x : List ℚ)
      (w : List Bool ⊕ (List ℚ × List Bool × List Bool)),
      M.numRows = 2 ∧
      toSquareMatrix M ≠ (toSquareMatrix M)ᵀ ∧
      IsNondegenerateMatrix (toSquareMatrix M) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask) ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows x) ∧
      IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows w) ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows (pv1ToPV2 (M, mask))) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv2ToPV1 (M, x))) ∧
      IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows (pv1ToPV3 (M, mask))) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv3WitnessToPV1 (M, w))) := by
  have hw0 : IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows (pv1ToPV3 (M, mask))) :=
    (pv1ToPV3_spec M mask hPV1).1
  exact ⟨M, mask, x, pv1ToPV3 (M, mask), hrows, hnsym, hnd, hPV1, hPV2, hw0,
    (pv1ToPV2_spec M mask hPV1).2, pv2ToPV1_spec M x hPV2, hw0,
    pv3WitnessToPV1_spec M (pv1ToPV3 (M, mask)) hw0⟩

/-- Concrete `2 × 2` non-symmetric non-degenerate rational non-P-matrix `M₂ = [[1, 3], [2, 1]]`
(`det(M₂) = -5 < 0`, all proper principal minors `+1`), simultaneously inhabiting
`IsNondegenerateMatrix`, `IsPV1`, `IsPV2`, `IsPV3`, and all six polynomial-time reductions. -/
theorem nonvacuity_n2_nonsymmetric :
    ∃ (M : RatTable) (mask : List Bool) (x : List ℚ)
      (w : List Bool ⊕ (List ℚ × List Bool × List Bool)),
      M.numRows = 2 ∧
      toSquareMatrix M ≠ (toSquareMatrix M)ᵀ ∧
      IsNondegenerateMatrix (toSquareMatrix M) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask) ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows x) ∧
      IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows w) ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows (pv1ToPV2 (M, mask))) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv2ToPV1 (M, x))) ∧
      IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows (pv1ToPV3 (M, mask))) ∧
      IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (pv3WitnessToPV1 (M, w))) := by
  let M : RatTable := ⟨2, 2, [[1, 3], [2, 1]]⟩
  let mask : List Bool := [true, true]
  let x : List ℚ := [-1, 1]
  have hM_eq : toSquareMatrix M = !![(1 : ℚ), 3; 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hx_eq : vecOfList M.numRows x = ![-1, 1] := by
    ext i; fin_cases i <;> rfl
  have hnsym : toSquareMatrix M ≠ (toSquareMatrix M)ᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hM_eq] at h01
    norm_num [Matrix.transpose_apply] at h01
  have hdet_univ : (!![(1 : ℚ), 3; 2, 1]).principalMinor Finset.univ = -5 := by
    have h := det_complementaryMatrix Finset.univ !![(1 : ℚ), 3; 2, 1]
    rw [Matrix.det_fin_two] at h
    norm_num [complementaryMatrix_apply] at h
    linarith
  have hdet_0 : (!![(1 : ℚ), 3; 2, 1]).principalMinor {0} = 1 := by
    have h := det_complementaryMatrix {0} !![(1 : ℚ), 3; 2, 1]
    rw [Matrix.det_fin_two] at h
    norm_num [complementaryMatrix_apply] at h
    linarith
  have hdet_1 : (!![(1 : ℚ), 3; 2, 1]).principalMinor {1} = 1 := by
    have h := det_complementaryMatrix {1} !![(1 : ℚ), 3; 2, 1]
    rw [Matrix.det_fin_two] at h
    norm_num [complementaryMatrix_apply] at h
    linarith
  have hPV1 : IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask) := by
    have huniv : finsetOfMask M.numRows mask = Finset.univ := by
      ext i; fin_cases i <;> decide
    rw [isPV1_iff, huniv, hM_eq, hdet_univ]
    norm_num
  have hnd : IsNondegenerateMatrix (toSquareMatrix M) := by
    rw [hM_eq]
    intro α
    by_cases h0 : (0 : Fin 2) ∈ α <;> by_cases h1 : (1 : Fin 2) ∈ α
    · have hα : α = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hα, hdet_univ]; norm_num
    · have hα : α = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hα, hdet_0]; norm_num
    · have hα : α = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hα, hdet_1]; norm_num
    · have hα : α = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hα, Matrix.principalMinor_empty]; norm_num
  have hPV2 : IsPV2 (toSquareMatrix M) (vecOfList M.numRows x) := by
    rw [hM_eq, hx_eq]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num at this
    · fin_cases i
      · change (-1 : ℚ) * (∑ j : Fin 2, !![(1 : ℚ), 3; 2, 1] 0 j * ![-1, 1] j) ≤ 0
        simp [Fin.sum_univ_two]
      · change (1 : ℚ) * (∑ j : Fin 2, !![(1 : ℚ), 3; 2, 1] 1 j * ![-1, 1] j) ≤ 0
        simp [Fin.sum_univ_two]
  exact nonvacuity_n2_aux M mask x rfl hnsym hnd hPV1 hPV2

/-- Concrete `3 × 3` non-symmetric rational instance (`M₃ = [[1, 0, 2], [-1, 1, -3], [-2, 2, -3]]`,
`α = {0}`, `β = {1, 2}`, `q = (-1, 6, 3)`) with `|α ∆ β| = 3 ≥ 2`, simultaneously inhabiting two
distinct sinks for `(M₃, q)` and verifying `twoSinksToPV1_spec`. -/
theorem nonvacuity_n3_twoSinks :
    ∃ (M : RatTable) (q : List ℚ) (maskα maskβ : List Bool),
      M.numRows = 3 ∧
      toSquareMatrix M ≠ (toSquareMatrix M)ᵀ ∧
      (symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ)).card = 3 ∧
      IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskα) ∧
      IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskβ) ∧
      IsPV1 (toSquareMatrix M)
        (finsetOfMask M.numRows (twoSinksToPV1 ((M, q), (maskα, maskβ)))) := by
  let M : RatTable := ⟨3, 3, [[1, 0, 2], [-1, 1, -3], [-2, 2, -3]]⟩
  let q : List ℚ := [-1, 6, 3]
  let maskα : List Bool := [true, false, false]
  let maskβ : List Bool := [false, true, true]
  have hM_eq : toSquareMatrix M = !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hq_eq : vecOfList M.numRows q = ![-1, 6, 3] := by
    ext i; fin_cases i <;> rfl
  have hα_eq : finsetOfMask M.numRows maskα = {0} := by
    ext i; fin_cases i <;> decide
  have hβ_eq : finsetOfMask M.numRows maskβ = {1, 2} := by
    ext i; fin_cases i <;> decide
  have hnsym : toSquareMatrix M ≠ (toSquareMatrix M)ᵀ := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    rw [hM_eq] at h02
    norm_num [Matrix.transpose_apply] at h02
  have hcard :
      (symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ)).card = 3 := by
    rw [hα_eq, hβ_eq]; decide
  have hne : finsetOfMask M.numRows maskα ≠ finsetOfMask M.numRows maskβ := by
    rw [hα_eq, hβ_eq]; decide
  have hsinkα' :
      IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskα) := by
    rw [hM_eq, hq_eq, hα_eq]
    have hdet : (complementaryMatrix ({0} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3]).det = -1 := by
      rw [Matrix.det_fin_three]; norm_num [complementaryMatrix_apply]
    have hmul : complementaryMatrix ({0} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3] *ᵥ ![1, 5, 1] = ![-1, 6, 3] := by
      ext i; fin_cases i <;>
        simp [complementaryMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    refine ⟨by rw [hdet]; norm_num, ?_⟩
    have hinv : (complementaryMatrix ({0} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3])⁻¹ *ᵥ ![-1, 6, 3] = ![1, 5, 1] := by
      rw [← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)),
        Matrix.one_mulVec]
    rw [hinv]; intro i; fin_cases i <;> norm_num
  have hsinkβ' :
      IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskβ) := by
    rw [hM_eq, hq_eq, hβ_eq]
    have hdet : (complementaryMatrix ({1, 2} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3]).det = 3 := by
      rw [Matrix.det_fin_three]; norm_num [complementaryMatrix_apply]
    have hmul : complementaryMatrix ({1, 2} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3] *ᵥ ![5, 3, 3] = ![-1, 6, 3] := by
      ext i; fin_cases i <;>
        simp [complementaryMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    refine ⟨by rw [hdet]; norm_num, ?_⟩
    have hinv : (complementaryMatrix ({1, 2} : Finset (Fin 3))
        !![(1 : ℚ), 0, 2; -1, 1, -3; -2, 2, -3])⁻¹ *ᵥ ![-1, 6, 3] = ![5, 3, 3] := by
      rw [← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)),
        Matrix.one_mulVec]
    rw [hinv]; intro i; fin_cases i <;> norm_num
  exact ⟨M, q, maskα, maskβ, rfl, hnsym, hcard, hsinkα', hsinkβ',
    twoSinksToPV1_spec M q maskα maskβ hne hsinkα' hsinkβ'⟩

end NonVacuityWitnesses

end Papers.arxiv_2110_05644
