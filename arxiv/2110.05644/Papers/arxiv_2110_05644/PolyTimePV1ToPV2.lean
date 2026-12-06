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

public import Papers.arxiv_2110_05644.PolyTimeCerts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time minimal non-positive minor and `(PV1) → (PV2)` (`arXiv:2110.05644`)

Formalizes genuine multi-tape Turing machine polynomial-time reductions
(`Turing.MultiTapeTM.ComputableInPolyTime`) together with exact mathematical correctness proofs for:

* `liftSubVec`, `findMinRatioIdx`: shared vector-lifting and argmin-ratio helpers.
* **Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909)**: `minimalWitnessAlg`, shrinking any
  `(PV1)` witness `α` to a nonempty subset `α' ⊆ α` with `det(M|_{α'}) ≤ 0` and
  `∀ i ∈ α', det(M|_{α' \ {i}}) > 0`.
* **Theorem 1 (`main.tex` L772–780)**: `pv1ToPV2`, converting any `(PV1)` witness into an exact
  rational `(PV2)` sign-reversing vector.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

private theorem getD_map_range_p1 {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-! ### Helper: lifting a submatrix vector back to `ℚ^n` and finding argmin ratios -/

section LiftAndMinRatio

/-- Embed a vector `v` indexed by `idxs` into a length-`n` list (zero outside `idxs`). -/
@[expose] def liftSubVec (n : ℕ) (idxs : List ℕ) (v : List ℚ) : List ℚ :=
  (List.range n).map fun r ↦
    ((List.range idxs.length).find? fun pos ↦ decide (idxs.getD pos 0 = r)).elim (0 : ℚ)
      fun pos ↦ v.getD pos 0

/-- Index `pos < k` with `0 < b[pos]` minimizing `xSub[pos] / b[pos]`, or `none` if none exists. -/
@[expose] def findMinRatioIdx (k : ℕ) (xSub b : List ℚ) : Option ℕ :=
  (List.range k).find? fun pos ↦
    decide (0 < b.getD pos 0) &&
      (List.range k).all fun j ↦
        !decide (0 < b.getD j 0) ||
          decide (xSub.getD pos 0 / b.getD pos 0 ≤ xSub.getD j 0 / b.getD j 0)

theorem liftSubVec_length (n : ℕ) (idxs : List ℕ) (v : List ℚ) :
    (liftSubVec n idxs v).length = n := by
  simp [liftSubVec]

theorem liftSubVec_getD_of_mem {n : ℕ} {mask : List Bool} (v : List ℚ)
    (pos : Fin (selectedIndices n mask).length) :
    (liftSubVec n (selectedIndices n mask) v).getD (selectedIndicesEquiv n mask pos).1.val 0 =
      v.getD pos.val 0 := by
  let idxs := selectedIndices n mask
  let r := (selectedIndicesEquiv n mask pos).1
  unfold liftSubVec
  rw [getD_map_range_p1 _ 0 r.isLt]
  have hpos_val : idxs.getD pos.val 0 = r.val := by
    rw [List.getD_eq_getElem _ _ pos.isLt, selectedIndicesEquiv_val]
  have hex : ∃ p ∈ List.range idxs.length, decide (idxs.getD p 0 = r.val) = true :=
    ⟨pos.val, List.mem_range.mpr pos.isLt, decide_eq_true hpos_val⟩
  rcases hfind : (List.range idxs.length).find? (fun p ↦ decide (idxs.getD p 0 = r.val)) with
    _ | p
  · obtain ⟨p', hp'm, hp'p⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind p' hp'm
    rw [hp'p] at hfalse
    exact (hfalse rfl).elim
  · have hpm := List.mem_of_find?_eq_some hfind
    have hpp := List.find?_some hfind
    have hp_lt : p < idxs.length := List.mem_range.mp hpm
    have hpeq : idxs[p]'hp_lt = idxs[pos.val]'pos.isLt := by
      have h1 : idxs.getD p 0 = r.val := of_decide_eq_true hpp
      rw [List.getD_eq_getElem _ _ hp_lt] at h1
      rw [h1, ← hpos_val, List.getD_eq_getElem _ _ pos.isLt]
    have hinj := List.nodup_iff_injective_getElem.mp (selectedIndices_nodup n mask)
    have hp_eq_pos : p = pos.val := congrArg Fin.val (@hinj ⟨p, hp_lt⟩ pos hpeq)
    simp [hp_eq_pos]

theorem liftSubVec_getD_of_notMem {n : ℕ} {mask : List Bool} (v : List ℚ) {r : Fin n}
    (hr : r ∉ finsetOfMask n mask) :
    (liftSubVec n (selectedIndices n mask) v).getD r.val 0 = 0 := by
  let idxs := selectedIndices n mask
  unfold liftSubVec
  rw [getD_map_range_p1 _ 0 r.isLt]
  have hnone : (List.range idxs.length).find? (fun p ↦ decide (idxs.getD p 0 = r.val)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hp_lt : p < idxs.length := List.mem_range.mp hp
    simp only [decide_eq_true_eq]
    intro heq
    rw [List.getD_eq_getElem _ _ hp_lt] at heq
    have hmem : r.val ∈ idxs := heq ▸ List.getElem_mem hp_lt
    obtain ⟨_, hrm⟩ := mem_selectedIndices.mp hmem
    exact hr hrm
  rw [hnone]
  rfl

theorem findMinRatioIdx_some {k : ℕ} {xSub b : List ℚ} {pos : ℕ}
    (h : findMinRatioIdx k xSub b = some pos) :
    pos < k ∧ 0 < b.getD pos 0 ∧
      ∀ j < k, 0 < b.getD j 0 →
        xSub.getD pos 0 / b.getD pos 0 ≤ xSub.getD j 0 / b.getD j 0 := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpred
  refine ⟨List.mem_range.mp hmem, hpred.1, fun j hj hbj ↦ ?_⟩
  rcases hpred.2 j hj with hnot | hle
  · exact absurd hbj hnot
  · exact hle

theorem findMinRatioIdx_exists {k : ℕ} {xSub b : List ℚ}
    (hex : ∃ j : Fin k, 0 < b.getD j.val 0) :
    ∃ pos : ℕ, findMinRatioIdx k xSub b = some pos := by
  classical
  let posSet : Finset (Fin k) := Finset.univ.filter fun j ↦ 0 < b.getD j.val 0
  have hne : posSet.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ :=
    posSet.exists_min_image (fun j ↦ xSub.getD j.val 0 / b.getD j.val 0) hne
  have hpred : (decide (0 < b.getD jstar.val 0) &&
      (List.range k).all fun j ↦
        !decide (0 < b.getD j 0) ||
          decide (xSub.getD jstar.val 0 / b.getD jstar.val 0 ≤
            xSub.getD j 0 / b.getD j 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨(Finset.mem_filter.mp hjstar_mem).2, fun j hj ↦ ?_⟩
    by_cases hbj : 0 < b.getD j 0
    · right
      exact hjstar_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩)
    · exact Or.inl hbj
  rcases hopt : findMinRatioIdx k xSub b with _ | pos
  · have hfalse := List.find?_eq_none.mp hopt jstar.val (List.mem_range.mpr jstar.isLt)
    rw [hpred] at hfalse
    exact (hfalse rfl).elim
  · exact ⟨pos, rfl⟩

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- `liftSubVec` is computable in polynomial time. -/
@[fun_prop]
theorem liftSubVec_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {idxs : α → List ℕ} {v : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hidxs : ComputableInPolyTime idxs encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ liftSubVec (n a) (idxs a) (v a)) encIn (encList encRat) := by
  let encA := encPair (encPair encUnary (encList encUnary)) (encList encRat)
  have hbase : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℚ ↦ liftSubVec p.1.1 p.1.2 p.2) encA (encList encRat) := by
    unfold liftSubVec
    have hnA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℚ ↦ p.1.1) encA encUnary :=
      (fst encUnary (encList encUnary)).comp (fst (encPair encUnary (encList encUnary))
        (encList encRat))
    have hidxsA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℚ ↦ p.1.2)
        encA (encList encUnary) :=
      (snd encUnary (encList encUnary)).comp (fst (encPair encUnary (encList encUnary))
        (encList encRat))
    have hvA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℚ ↦ p.2)
        encA (encList encRat) :=
      snd (encPair encUnary (encList encUnary)) (encList encRat)
    refine mapWithInput (unary_range' hnA) ?_
    let encQ := encPair encA encUnary
    refine optionElimWithInput (encB := encUnary) ?_ (.const 0)
      (listGetDWithInput (hvA.comp ((fst encA encUnary).comp (fst encQ encUnary)))
        (snd encQ encUnary) 0)
    refine findWithInput (unary_range' ((length_list encUnary).comp
      (hidxsA.comp (fst encA encUnary)))) ?_
    exact ComputableInPolyTime.decide_eq' (encB := encUnary)
      (listGetDWithInput (hidxsA.comp ((fst encA encUnary).comp (fst encQ encUnary)))
        (snd encQ encUnary) 0)
      ((snd encA encUnary).comp (fst encQ encUnary))
  exact hbase.comp ((hn.prod hidxs).prod hv)

private theorem findMinRatioIdx_base :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ ↦ findMinRatioIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) (encList encRat)) (encOption encUnary) := by
  let encA := encPair (encPair encUnary (encList encRat)) (encList encRat)
  unfold findMinRatioIdx
  have hkA : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ ↦ p.1.1) encA encUnary :=
    (fst _ _).comp (fst _ _)
  have hxA : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ ↦ p.1.2)
      encA (encList encRat) := (snd _ _).comp (fst _ _)
  have hbA : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List ℚ ↦ p.2)
      encA (encList encRat) := snd _ _
  let encQ := encPair encA encUnary
  let encR := encPair encQ encUnary
  have hkQ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦ q.1.1.1)
      encQ encUnary := hkA.comp (fst _ _)
  have hxQ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦ q.1.1.2)
      encQ (encList encRat) := hxA.comp (fst _ _)
  have hbQ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦ q.1.2)
      encQ (encList encRat) := hbA.comp (fst _ _)
  have hposQ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦ q.2)
      encQ encUnary := snd _ _
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦ decide (0 < q.1.2.getD q.2 0)) encQ encBool :=
    rat_lt' (.const 0) (listGetDWithInput hbQ hposQ 0)
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × List ℚ) × List ℚ) × ℕ ↦
        (List.range q.1.1.1).all fun j ↦
          !decide (0 < q.1.2.getD j 0) ||
            decide (q.1.1.2.getD q.2 0 / q.1.2.getD q.2 0 ≤
              q.1.1.2.getD j 0 / q.1.2.getD j 0))
      encQ encBool := by
    refine allWithInput (unary_range' hkQ) ?_
    have hxR : ComputableInPolyTime (fun r : (((ℕ × List ℚ) × List ℚ) × ℕ) × ℕ ↦ r.1.1.1.2)
        encR (encList encRat) := hxQ.comp (fst _ _)
    have hbR : ComputableInPolyTime (fun r : (((ℕ × List ℚ) × List ℚ) × ℕ) × ℕ ↦ r.1.1.2)
        encR (encList encRat) := hbQ.comp (fst _ _)
    have hposR : ComputableInPolyTime (fun r : (((ℕ × List ℚ) × List ℚ) × ℕ) × ℕ ↦ r.1.2)
        encR encUnary := hposQ.comp (fst _ _)
    have hjR : ComputableInPolyTime (fun r : (((ℕ × List ℚ) × List ℚ) × ℕ) × ℕ ↦ r.2)
        encR encUnary := snd _ _
    have hb_j := listGetDWithInput hbR hjR 0
    have hnot_pos := bool_not.comp (rat_lt' (.const 0) hb_j)
    have hrat_pos := rat_div' (listGetDWithInput hxR hposR 0) (listGetDWithInput hbR hposR 0)
    have hrat_j := rat_div' (listGetDWithInput hxR hjR 0) hb_j
    exact bool_or' hnot_pos (rat_le' hrat_pos hrat_j)
  refine findWithInput (unary_range' hkA) ?_
  exact bool_and.comp (h1.prod h2)

/-- `findMinRatioIdx` is computable in polynomial time. -/
theorem findMinRatioIdx_poly {α : Type} {encIn : α ↪ List Bool}
    {k : α → ℕ} {xSub b : α → List ℚ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hx : ComputableInPolyTime xSub encIn (encList encRat))
    (hb : ComputableInPolyTime b encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ findMinRatioIdx (k a) (xSub a) (b a))
      encIn (encOption encUnary) :=
  (findMinRatioIdx_base.comp ((hk.prod hx).prod hb)).of_enc_eq fun _ ↦ rfl

end LiftAndMinRatio

/-! ### Lemma 7 (`lem:minimalWitness`): polynomial-time minimal non-positive minor -/

section MinimalWitness

/-- One shrinking step of Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909): if some `i ∈ cur`
has `det(M|_{cur \ {i}}) ≤ 0`, drop the first such `i`; otherwise keep `cur` normalized. -/
@[expose] def minimalWitnessStep (M : RatTable) (cur : List Bool) : List Bool :=
  match (List.range M.numRows).find? (fun i ↦
      cur.getD i false && decide (principalMinorSign M (maskErase M.numRows cur i) ≤ 0)) with
  | some i => maskErase M.numRows cur i
  | none => maskNorm M.numRows cur

/-- **Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909)** executable algorithm: iterates
`minimalWitnessStep` `M.numRows` times from `maskNorm M.numRows mask`. -/
@[expose] def minimalWitnessAlg (p : RatTable × List Bool) : List Bool :=
  (minimalWitnessStep p.1)^[p.1.numRows] (maskNorm p.1.numRows p.2)

private theorem minimalWitnessStep_length (M : RatTable) (cur : List Bool) :
    (minimalWitnessStep M cur).length = M.numRows := by
  unfold minimalWitnessStep
  cases (List.range M.numRows).find? _ <;> simp [maskErase_length, maskNorm_length]

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- **Lemma 7 (`lem:minimalWitness`)** runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem minimalWitnessAlg_computableInPolyTime :
    ComputableInPolyTime minimalWitnessAlg (encPair RatTable.enc encBits) encBits := by
  unfold minimalWitnessAlg
  let encA := encPair RatTable.enc encBits
  let encQ := encPair encA encUnary
  have hstep : ComputableInPolyTime (fun p : RatTable × List Bool ↦ minimalWitnessStep p.1 p.2)
      encA encBits := by
    dsimp only [minimalWitnessStep]
    option_match_to_elim
    have hMQ : ComputableInPolyTime (fun q : (RatTable × List Bool) × ℕ ↦ q.1.1)
        encQ RatTable.enc :=
      (fst RatTable.enc encBits).comp (fst encA encUnary)
    have hmQ : ComputableInPolyTime (fun q : (RatTable × List Bool) × ℕ ↦ q.1.2) encQ encBits :=
      (snd RatTable.enc encBits).comp (fst encA encUnary)
    have hiQ : ComputableInPolyTime (fun q : (RatTable × List Bool) × ℕ ↦ q.2) encQ encUnary :=
      snd encA encUnary
    have hnrQ : ComputableInPolyTime (fun q : (RatTable × List Bool) × ℕ ↦ q.1.1.numRows)
        encQ encUnary := by fun_prop
    have herase : ComputableInPolyTime
        (fun q : (RatTable × List Bool) × ℕ ↦ maskErase q.1.1.numRows q.1.2 q.2) encQ encBits :=
      maskErase_poly hnrQ hmQ hiQ
    have hpred : ComputableInPolyTime
        (fun q : (RatTable × List Bool) × ℕ ↦
          q.1.2.getD q.2 false && decide (principalMinorSign q.1.1
            (maskErase q.1.1.numRows q.1.2 q.2) ≤ 0)) encQ encBool :=
      bool_and.comp ((bitsGetDWithInput hmQ hiQ false).prod
        (intBin_le' (principalMinorSign_poly hMQ herase) (.const 0)))
    refine optionElimWithInput (encB := encUnary)
      (findWithInput (unary_range' (by fun_prop)) hpred)
      (maskNorm_poly (by fun_prop) (snd RatTable.enc encBits)) herase
  have hbound : PolyBounded (fun p : RatTable × List Bool ↦ (encA p).length)
      (fun p ↦ p.1.numRows) :=
    PolyBounded.self.mono fun p ↦
      (ratTable_square_encoding_bounds p.1).1.trans (length_le_encPair_left RatTable.enc encBits p)
  refine (iterateWith_spec
    (encPar := RatTable.enc) (encState := encBits)
    (par := Prod.fst) (count := fun p ↦ p.1.numRows)
    (init := fun p ↦ maskNorm p.1.numRows p.2) (step := minimalWitnessStep)
    (fst RatTable.enc encBits) (by fun_prop)
    (maskNorm_poly (by fun_prop) (snd RatTable.enc encBits)) hstep
    (fun p _ cur ↦ cur.length = p.1.numRows)
    (fun p ↦ by simp [maskNorm_length])
    (fun p _ _ _ _ ↦ minimalWitnessStep_length p.1 _)
    hbound
    (fun p _ cur _ hlen ↦ by simp only [encBits_apply, hlen, le_rfl])).1

/-- **Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909)** correctness: for any `(PV1)` witness
`α`, `minimalWitnessAlg (M, mask)` returns a nonempty subset `α' ⊆ α` with `det(M|_{α'}) ≤ 0`
and `∀ i ∈ α', det(M|_{α' \ {i}}) > 0`. -/
theorem minimalWitnessAlg_spec (M : RatTable) (mask : List Bool)
    (hPV1 : IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask)) :
    let α' := finsetOfMask M.numRows (minimalWitnessAlg (M, mask))
    α' ⊆ finsetOfMask M.numRows mask ∧
      IsPV1 (toSquareMatrix M) α' ∧
      α'.Nonempty ∧
      ∀ i ∈ α', 0 < (toSquareMatrix M).principalMinor (α'.erase i) := by
  intro α'
  let α₀ := finsetOfMask M.numRows mask
  have hinv : ∀ t ≤ M.numRows,
      let cur := (minimalWitnessStep M)^[t] (maskNorm M.numRows mask)
      let S := finsetOfMask M.numRows cur
      S ⊆ α₀ ∧ IsPV1 (toSquareMatrix M) S ∧
        (S.card + t ≤ α₀.card ∨ ∀ i ∈ S, 0 < (toSquareMatrix M).principalMinor (S.erase i)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Function.iterate_zero_apply, finsetOfMask_maskNorm]
      exact ⟨Finset.Subset.refl _, hPV1, Or.inl (by dsimp only [α₀]; omega)⟩
    | succ t ih =>
      intro ht
      obtain ⟨hsub, hdet, hprog⟩ := ih (Nat.le_of_succ_le ht)
      set cur := (minimalWitnessStep M)^[t] (maskNorm M.numRows mask)
      set S := finsetOfMask M.numRows cur
      rw [Function.iterate_succ_apply']
      dsimp only [minimalWitnessStep]
      rcases hfind : (List.range M.numRows).find? (fun i ↦
          cur.getD i false && decide (principalMinorSign M (maskErase M.numRows cur i) ≤ 0)) with
        _ | i
      · simp only [finsetOfMask_maskNorm]
        refine ⟨hsub, hdet, Or.inr fun j hj ↦ ?_⟩
        have hnot := List.find?_eq_none.mp hfind j.val (List.mem_range.mpr j.isLt)
        have hjm : cur.getD j.val false = true := mem_finsetOfMask.mp hj
        simp only [hjm, Bool.true_and, decide_eq_true_eq, not_le] at hnot
        have hpos := (principalMinorSign_pos_iff M (maskErase M.numRows cur j.val)).mp hnot
        rwa [finsetOfMask_maskErase] at hpos
      · have him := List.mem_of_find?_eq_some hfind
        have hip := List.find?_some hfind
        have hi_lt : i < M.numRows := List.mem_range.mp him
        let iFin : Fin M.numRows := ⟨i, hi_lt⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hip
        have hi_mem : iFin ∈ S := mem_finsetOfMask.mpr hip.1
        have hS' : finsetOfMask M.numRows (maskErase M.numRows cur i) = S.erase iFin :=
          finsetOfMask_maskErase M.numRows cur iFin
        rw [hS']
        have hdet' : IsPV1 (toSquareMatrix M) (S.erase iFin) := by
          have hle := (principalMinorSign_nonpos_iff M (maskErase M.numRows cur i)).mp hip.2
          rwa [hS'] at hle
        refine ⟨(Finset.erase_subset iFin S).trans hsub, hdet', ?_⟩
        rcases hprog with hcard | hmin
        · left
          have hlt : (S.erase iFin).card + 1 = S.card := Finset.card_erase_add_one hi_mem
          omega
        · exact absurd hdet' (not_le.mpr (hmin iFin hi_mem))
  obtain ⟨hsub, hdet, hprog⟩ := hinv M.numRows le_rfl
  have hne : α'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : (toSquareMatrix M).principalMinor ∅ = 1 := by simp [Matrix.principalMinor_def]
    have hle : (1 : ℚ) ≤ 0 := by
      rw [← h1, ← hemp]
      exact hdet
    norm_num at hle
  refine ⟨hsub, hdet, hne, ?_⟩
  rcases hprog with hcard | hmin
  · have hle_n : α₀.card ≤ M.numRows :=
      (Finset.card_le_univ α₀).trans_eq (Fintype.card_fin M.numRows)
    have hpos_card : 0 < α'.card := Finset.card_pos.mpr hne
    change α'.card + M.numRows ≤ α₀.card at hcard
    omega
  · exact hmin

end MinimalWitness

/-! ### Theorem 1 (`(PV1) → (PV2)`): polynomial-time exact rational reduction -/

section PV1ToPV2

/-- **Theorem 1 (`main.tex` L772–780)** executable algorithm: shrinks `α` via `minimalWitnessAlg`,
then solves `M|_{α'} *ᵥ u = 0` (if singular) or `M|_{α'} *ᵥ u = e_0` (if `det < 0`) and lifts `u`
by zero-padding outside `α'`. -/
@[expose] def pv1ToPV2 (p : RatTable × List Bool) : List ℚ :=
  let M := p.1
  let minMask := minimalWitnessAlg p
  let idxs := selectedIndices M.numRows minMask
  let mSub := principalSubtable M minMask
  let subVec :=
    if principalMinorSign M minMask = 0 then
      ratKernelVec mSub
    else
      ratSolveVec mSub (unitList idxs.length 0)
  liftSubVec M.numRows idxs subVec

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- **Theorem 1** runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem pv1ToPV2_computableInPolyTime :
    ComputableInPolyTime pv1ToPV2 (encPair RatTable.enc encBits) (encList encRat) := by
  let minMaskOf : RatTable × List Bool → List Bool := minimalWitnessAlg
  let idxsOf : RatTable × List Bool → List ℕ := fun p ↦ selectedIndices p.1.numRows (minMaskOf p)
  let mSubOf : RatTable × List Bool → RatTable := fun p ↦ principalSubtable p.1 (minMaskOf p)
  let subVecOf : RatTable × List Bool → List ℚ := fun p ↦
    if principalMinorSign p.1 (minMaskOf p) = 0 then
      ratKernelVec (mSubOf p)
    else
      ratSolveVec (mSubOf p) (unitList (idxsOf p).length 0)
  have hmin : ComputableInPolyTime minMaskOf (encPair RatTable.enc encBits) encBits :=
    minimalWitnessAlg_computableInPolyTime
  have hidxs : ComputableInPolyTime idxsOf (encPair RatTable.enc encBits) (encList encUnary) :=
    selectedIndices_poly (by fun_prop) hmin
  have hmSub : ComputableInPolyTime mSubOf (encPair RatTable.enc encBits) RatTable.enc :=
    principalSubtable_poly (fst RatTable.enc encBits) hmin
  have hsub : ComputableInPolyTime subVecOf (encPair RatTable.enc encBits) (encList encRat) := by
    have hcond : ComputableInPolyTime
        (fun p : RatTable × List Bool ↦ decide (principalMinorSign p.1 (minMaskOf p) = 0))
        (encPair RatTable.enc encBits) encBool :=
      ComputableInPolyTime.decide_eq' (encB := encIntBin)
        (principalMinorSign_poly (fst _ _) hmin) (.const 0)
    have hite := hcond.ite (ratKernelVec_poly hmSub)
      (ratSolveVec_poly hmSub (unitList_poly ((length_list encUnary).comp hidxs) (.const 0)))
    simpa only [subVecOf, decide_eq_true_eq, Function.comp_apply] using hite
  have heq : pv1ToPV2 = fun p ↦ liftSubVec p.1.numRows (idxsOf p) (subVecOf p) := rfl
  rw [heq]
  exact liftSubVec_poly (by fun_prop) hidxs hsub

/-- **Theorem 1 (`main.tex` L772–780)** correctness: given any `(PV1)` witness `mask` for `M`,
`pv1ToPV2 (M, mask)` produces an exact rational `(PV2)` sign-reversing vector for
`toSquareMatrix M`. -/
theorem pv1ToPV2_spec (M : RatTable) (mask : List Bool)
    (hPV1 : IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask)) :
    (pv1ToPV2 (M, mask)).length = M.numRows ∧
      IsPV2 (toSquareMatrix M) (vecOfList M.numRows (pv1ToPV2 (M, mask))) := by
  obtain ⟨_, hdet_le, hne, hmin_pos⟩ := minimalWitnessAlg_spec M mask hPV1
  let minMask := minimalWitnessAlg (M, mask)
  let α' := finsetOfMask M.numRows minMask
  let idxs := selectedIndices M.numRows minMask
  let mSub := principalSubtable M minMask
  let k := mSub.numRows
  let eS : Fin k ≃ ↥α' := selectedIndicesEquiv M.numRows minMask
  have hk_pos : 0 < k := by
    change 0 < (selectedIndices M.numRows minMask).length
    rw [selectedIndices_length]
    exact Finset.card_pos.mpr hne
  let subVec : List ℚ :=
    if principalMinorSign M minMask = 0 then
      ratKernelVec mSub
    else
      ratSolveVec mSub (unitList k 0)
  have hpv_eq : pv1ToPV2 (M, mask) = liftSubVec M.numRows idxs subVec := rfl
  rw [hpv_eq]
  refine ⟨liftSubVec_length M.numRows idxs subVec, ?_⟩
  let x : Fin M.numRows → ℚ := vecOfList M.numRows (liftSubVec M.numRows idxs subVec)
  let u : Fin k → ℚ := vecOfList k subVec
  change IsPV2 (toSquareMatrix M) x
  have hx_mem : ∀ pos : Fin k, x (eS pos).1 = u pos := fun pos ↦
    liftSubVec_getD_of_mem subVec pos
  have hx_notMem : ∀ r : Fin M.numRows, r ∉ α' → x r = 0 := fun r hr ↦
    liftSubVec_getD_of_notMem subVec hr
  have hmul_sub : ∀ pos : Fin k,
      (toSquareMatrix M *ᵥ x) (eS pos).1 = (toSquareMatrix mSub *ᵥ u) pos := by
    intro pos
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ α') (fun j _ hj ↦ by rw [hx_notMem j hj, mul_zero])]
    rw [← Finset.sum_coe_sort α']
    refine (Fintype.sum_equiv eS _ _ fun c ↦ ?_).symm
    exact congrArg₂ (· * ·) (principalSubtable_toMatrix_apply M minMask pos c) (hx_mem c).symm
  have hmSub_det : (toSquareMatrix mSub).det = (toSquareMatrix M).principalMinor α' :=
    principalSubtable_det_eq M minMask
  by_cases hzero : principalMinorSign M minMask = 0
  · have hdet0 : (toSquareMatrix mSub).det = 0 := by
      rw [hmSub_det]
      exact (principalMinorSign_eq_zero_iff M minMask).mp hzero
    have hsub_eq : subVec = ratKernelVec mSub := by simp only [subVec, hzero, ↓reduceIte]
    have ⟨_, hu_ne, hu_ker⟩ := ratKernelVec_spec_of_det_eq_zero (A := mSub) rfl hdet0
    have hu_ne' : u ≠ 0 := by simpa only [u, hsub_eq] using hu_ne
    have hu_ker' : toSquareMatrix mSub *ᵥ u = 0 := by simpa only [u, hsub_eq] using hu_ker
    refine ⟨?_, fun r ↦ ?_⟩
    · intro hx0
      apply hu_ne'
      ext pos
      rw [← hx_mem pos, hx0]
      rfl
    · by_cases hr : r ∈ α'
      · let pos : Fin k := eS.symm ⟨r, hr⟩
        have hreq : (eS pos).1 = r := congrArg Subtype.val (eS.apply_symm_apply ⟨r, hr⟩)
        rw [← hreq, hmul_sub pos, hu_ker']
        simp
      · rw [hx_notMem r hr, zero_mul]
  · have hdet_ne : (toSquareMatrix mSub).det ≠ 0 := by
      rw [hmSub_det]
      intro h0
      exact hzero ((principalMinorSign_eq_zero_iff M minMask).mpr h0)
    have hdet_neg : (toSquareMatrix mSub).det < 0 :=
      lt_of_le_of_ne (hmSub_det ▸ hdet_le) hdet_ne
    have hsub_eq : subVec = ratSolveVec mSub (unitList k 0) := by
      simp only [subVec, hzero, ↓reduceIte]
    let p0 : Fin k := ⟨0, hk_pos⟩
    have hsolve := (ratSolveVec_spec_of_det_ne_zero (A := mSub) rfl hdet_ne (unitList k 0)).2
    have hunit : vecOfList mSub.numRows (unitList k 0) = Pi.single p0 (1 : ℚ) :=
      vecOfList_unitList p0
    have hu_eq : u = (toSquareMatrix mSub)⁻¹ *ᵥ Pi.single p0 (1 : ℚ) := by
      dsimp only [u, k]
      rw [hsub_eq, hsolve, hunit]
    have hmu : toSquareMatrix mSub *ᵥ u = Pi.single p0 (1 : ℚ) := by
      rw [hu_eq, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
    have hu0_eq : u p0 = (toSquareMatrix mSub)⁻¹ p0 p0 := by
      rw [hu_eq, Matrix.mulVec_single]
      simp
    have hminor_erase : (toSquareMatrix mSub).principalMinor (Finset.univ.erase p0) =
        (toSquareMatrix M).principalMinor (α'.erase (eS p0).1) := by
      let emb : Fin k ↪ Fin M.numRows :=
        ⟨fun j ↦ (eS j).1, fun a b h ↦ eS.injective (Subtype.ext h)⟩
      have hmat : toSquareMatrix mSub = (toSquareMatrix M).submatrix emb emb := by
        ext r c
        exact principalSubtable_toMatrix_apply M minMask r c
      rw [hmat, Matrix.principalMinor_submatrix]
      congr 1
      ext y
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, emb]
      constructor
      · rintro ⟨j, hjne, rfl⟩
        exact ⟨fun h ↦ hjne (eS.injective (Subtype.ext h)), (eS j).2⟩
      · rintro ⟨hyne, hyα⟩
        refine ⟨eS.symm ⟨y, hyα⟩, ?_, congrArg Subtype.val (eS.apply_symm_apply ⟨y, hyα⟩)⟩
        intro heq
        apply hyne
        have := congrArg (fun t ↦ (eS t).1) heq
        simpa using this
    have hu0_neg : u p0 < 0 := by
      rw [hu0_eq, inv_diag_eq_principalMinor_erase_div_det hdet_ne, hminor_erase]
      exact div_neg_of_pos_of_neg (hmin_pos (eS p0).1 (eS p0).2) hdet_neg
    refine ⟨?_, fun r ↦ ?_⟩
    · intro hx0
      have h0 : u p0 = 0 := by rw [← hx_mem p0, hx0]; rfl
      linarith
    · by_cases hr : r ∈ α'
      · let pos : Fin k := eS.symm ⟨r, hr⟩
        have hreq : (eS pos).1 = r := congrArg Subtype.val (eS.apply_symm_apply ⟨r, hr⟩)
        rw [← hreq, hmul_sub pos, hmu]
        by_cases hp : pos = p0
        · rw [hp, Pi.single_eq_same, mul_one, hx_mem p0]
          exact hu0_neg.le
        · rw [Pi.single_eq_of_ne hp, mul_zero]
      · rw [hx_notMem r hr, zero_mul]

end PV1ToPV2

end Papers.arxiv_2110_05644
