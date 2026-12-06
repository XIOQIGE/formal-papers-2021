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

public import Papers.arxiv_2110_05644.PolyTimePV2ToPV1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time two-sinks step (Lemma 9 and repaired Lemma 10, `arXiv:2110.05644`)

Formalizes the guarded single-step algorithm, multi-tape Turing machine polynomial-time
computability (`twoSinksStep_poly`), and unconditional common-denominator growth invariant
(`twoSinksStep_commonDen`) for **Lemma 9** (`main.tex` L1083–1102) and the sharp repaired
**Lemma 10 (`lem:newsink`, `main.tex` L1092–1136)** of Gordon–Shu (`arXiv:2110.05644`). The full
iterated reduction `twoSinksToPV1`, its polynomial-time proof, and its correctness proofs live in
`PolyTimeTwoSinksSpec.lean`.

## Main definitions

* `isSinkBool`: executable polynomial-time predicate deciding `IsSink M q α`.
* `twoSinksStep`: one guarded step of repaired Lemma 10 reducing `|α ∆ β|` by `1` while keeping
  both `α` and `β' = β ∆ {k}` as sinks and controlling bit-length via integer-floor constants `K`
  and `M_z`.
* `twoSinksGrowthFactor`: uniform multiplicative denominator/numerator growth bound per step.

## Main results

* `isSinkBool_eq_true_iff`: exact soundness/completeness of `isSinkBool`.
* `twoSinksStep_poly`: `ComputableInPolyTime` for one step of `twoSinksStep`.
* `twoSinksStep_commonDen`: unconditional common-denominator invariant across one step of
  `twoSinksStep` via `ratTable_global_integer_lift`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

private theorem getD_map_range_ts {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Idempotence of `maskNorm`. -/
theorem maskNorm_idem (n : ℕ) (mask : List Bool) :
    maskNorm n (maskNorm n mask) = maskNorm n mask := by
  refine List.ext_getElem (by rw [maskNorm_length, maskNorm_length]) fun i hi1 hi2 ↦ ?_
  have hi : i < n := by rwa [maskNorm_length] at hi1
  rw [maskNorm_getElem, maskNorm_getElem, maskNorm_getD _ _ hi]

/-- Idempotence of `vecNorm`. -/
theorem vecNorm_idem (n : ℕ) (x : List ℚ) : vecNorm n (vecNorm n x) = vecNorm n x := by
  refine List.ext_getElem (by rw [vecNorm_length, vecNorm_length]) fun i hi1 hi2 ↦ ?_
  have hi : i < n := by rwa [vecNorm_length] at hi1
  rw [vecNorm_getElem, vecNorm_getElem, vecNorm_getD _ _ hi]

/-- `toSquareMatrix` view of `complementaryTable_toMatrix`. -/
theorem toSquareMatrix_complementaryTable (M : RatTable) (mask : List Bool) :
    toSquareMatrix (complementaryTable M mask) =
      complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M) :=
  complementaryTable_toMatrix M mask

/-- Exact specification of `ratSolveVec` on `complementaryTable M mask`. -/
theorem ratSolveVec_complementaryTable {M : RatTable} {mask : List Bool}
    (hdet : (complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M)).det ≠ 0)
    (b : List ℚ) :
    (ratSolveVec (complementaryTable M mask) b).length = M.numRows ∧
      vecOfList M.numRows (ratSolveVec (complementaryTable M mask) b) =
        (complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M))⁻¹ *ᵥ
          vecOfList M.numRows b := by
  have h1 : (toSquareMatrix (complementaryTable M mask)).det ≠ 0 := by
    rwa [toSquareMatrix_complementaryTable M mask]
  have h2 := ratSolveVec_spec_of_det_ne_zero (A := complementaryTable M mask) rfl h1 b
  refine ⟨h2.1, ?_⟩
  change vecOfList (complementaryTable M mask).numRows _ = _
  rw [h2.2, toSquareMatrix_complementaryTable M mask]
  rfl

/-- Exact specification of `ratListMulVec` on `complementaryTable M mask`. -/
theorem ratListMulVec_complementaryTable (M : RatTable) (mask : List Bool) (x : List ℚ) :
    (ratListMulVec (complementaryTable M mask) x).length = M.numRows ∧
      vecOfList M.numRows (ratListMulVec (complementaryTable M mask) x) =
        complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M) *ᵥ
          vecOfList M.numRows x := by
  have h2 := ratListMulVec_eq (complementaryTable M mask) x
  refine ⟨h2.1, ?_⟩
  change vecOfList (complementaryTable M mask).numRows _ = _
  rw [h2.2, toSquareMatrix_complementaryTable M mask]
  rfl

private theorem ratAbsSumList_eq_fin_sum {n : ℕ} {xs : List ℚ} (hlen : xs.length = n) :
    ratAbsSumList xs = ∑ j : Fin n, |xs.getD j.val 0| := by
  rw [ratAbsSumList_eq_sum]
  have heq : xs = (List.range n).map fun j ↦ xs.getD j 0 := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi1]
  conv_lhs => rw [heq]
  rw [List.map_map]
  have hsum : ∀ (m : ℕ) (f : ℕ → ℚ), ((List.range m).map f).sum = ∑ j : Fin m, f j.val := by
    intro m f
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih, Fin.sum_univ_castSucc]
      rfl
  exact hsum n (fun j ↦ |xs.getD j 0|)

/-! ### Executable two-sinks step and polynomial-time certification -/

section TwoSinksAlg

/-- Executable polynomial-time test deciding whether `mask` is a sink for `(M, q)`. -/
@[expose] def isSinkBool (M : RatTable) (mask : List Bool) (q : List ℚ) : Bool :=
  !decide (principalMinorSign M mask = 0) &&
    let u := ratSolveVec (complementaryTable M mask) q
    (List.range M.numRows).all fun j ↦ decide (0 < u.getD j 0)

/-- Inner unguarded step of repaired Lemma 10 (`lem:newsink`, `main.tex` L1092–1136), using
integer floor bounds `K_int = 2 + ⌊∑ |w₀|⌋` and `Mz_int = 2 + ⌊∑ |zα|⌋` to control rational
denominators. -/
@[expose] def twoSinksStepInner (M : RatTable) (maskα maskβ : List Bool) (q : List ℚ) :
    List Bool × List ℚ :=
  let n := M.numRows
  let mα := maskNorm n maskα
  let mβ := maskNorm n maskβ
  let qn := vecNorm n q
  let sdMask := maskSymmDiff n mα mβ
  let sdIdxs := selectedIndices n sdMask
  let i0 := sdIdxs.getD 0 0
  let cα := complementaryTable M mα
  let cβ := complementaryTable M mβ
  let v0 := (List.range n).map fun r ↦ cα.entry r i0
  let w0 := ratSolveVec cβ v0
  let kRat : ℚ := ((2 + (ratAbsSumList w0).floor : ℤ) : ℚ)
  let eCompl := (List.range n).map fun j ↦ if sdMask.getD j false then (0 : ℚ) else 1
  let a := ratListMulVec cβ eCompl
  let v := (List.range n).map fun j ↦ v0.getD j 0 + kRat * a.getD j 0
  let wNeg := (List.range n).map fun j ↦ -(w0.getD j 0 + kRat * eCompl.getD j 0)
  let u := ratSolveVec cβ qn
  (findMinRatioIdx n u wNeg).elim (mβ, qn) fun k ↦
    let t := u.getD k 0 / wNeg.getD k 0
    let q1 := (List.range n).map fun j ↦ qn.getD j 0 + t * v.getD j 0
    let mβ' := maskFlip n mβ k
    let ones := (List.range n).map fun _ ↦ (1 : ℚ)
    let s := ratListMulVec (complementaryTable M mβ') ones
    let uα := ratSolveVec cα q1
    let zα := ratSolveVec cα s
    let mzRat : ℚ := ((2 + (ratAbsSumList zα).floor : ℤ) : ℚ)
    (findMinRatioIdx n uα ones).elim (mβ, qn) fun jmin ↦
      let eps := uα.getD jmin 0 / (2 * mzRat)
      let q' := (List.range n).map fun j ↦ q1.getD j 0 + eps * s.getD j 0
      (mβ', q')

/-- Guarded step of repaired Lemma 10: leaves `(maskNorm n st.1, vecNorm n st.2)` fixed if a
non-positive minor is already exposed, `|α ∆ β| ≤ 1`, or either `α` or `β` fails to be a sink;
otherwise executes `twoSinksStepInner`. -/
@[expose] def twoSinksStep (par : RatTable × List Bool) (st : List Bool × List ℚ) :
    List Bool × List ℚ :=
  let M := par.1
  let n := M.numRows
  let mα := maskNorm n par.2
  let mβ := maskNorm n st.1
  let qn := vecNorm n st.2
  let sdIdxs := selectedIndices n (maskSymmDiff n mα mβ)
  let bad : Bool :=
    decide (principalMinorSign M mα ≤ 0) || decide (principalMinorSign M mβ ≤ 0) ||
    decide (sdIdxs.length ≤ 1) ||
    sdIdxs.any (fun k ↦ decide (principalMinorSign M (maskFlip n mβ k) ≤ 0)) ||
    !(isSinkBool M mα qn) || !(isSinkBool M mβ qn)
  if bad then (mβ, qn) else twoSinksStepInner M mα mβ qn

theorem isSinkBool_eq_true_iff (M : RatTable) (mask : List Bool) (q : List ℚ) :
    isSinkBool M mask q = true ↔
      IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows mask) := by
  unfold isSinkBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  have hdet_iff : principalMinorSign M mask ≠ 0 ↔
      (complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M)).det ≠ 0 := by
    rw [det_complementaryMatrix, mul_ne_zero_iff]
    constructor
    · intro h
      refine ⟨pow_ne_zero _ (by norm_num),
        fun h0 ↦ h ((principalMinorSign_eq_zero_iff M mask).mpr h0)⟩
    · intro ⟨_, hne⟩ h0
      exact hne ((principalMinorSign_eq_zero_iff M mask).mp h0)
  constructor
  · rintro ⟨hne, hall⟩
    have hCdet : (complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M)).det ≠ 0 :=
      hdet_iff.mp hne
    have hsolve := (ratSolveVec_complementaryTable hCdet q).2
    refine ⟨hCdet, fun j ↦ ?_⟩
    have hj := congrFun hsolve j
    simp only [vecOfList_apply] at hj
    rw [← hj]
    exact hall j.val j.isLt
  · rintro ⟨hCdet, hpos⟩
    refine ⟨hdet_iff.mpr hCdet, fun j hj ↦ ?_⟩
    have hsolve := (ratSolveVec_complementaryTable hCdet q).2
    have h1 := congrFun hsolve ⟨j, hj⟩
    simp only [vecOfList_apply] at h1
    rw [h1]
    exact hpos ⟨j, hj⟩

theorem twoSinksStep_of_done (M : RatTable) (maskα maskβ : List Bool) (q : List ℚ)
    (hdone : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskα) ≤ 0 ∨
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskβ) ≤ 0 ∨
      ∃ k ∈ symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ),
        (toSquareMatrix M).principalMinor (symmDiff (finsetOfMask M.numRows maskβ) {k}) ≤ 0) :
    twoSinksStep (M, maskα) (maskβ, q) = (maskNorm M.numRows maskβ, vecNorm M.numRows q) := by
  let n := M.numRows; unfold twoSinksStep; dsimp only
  have hbad : (decide (principalMinorSign M (maskNorm n maskα) ≤ 0) ||
      decide (principalMinorSign M (maskNorm n maskβ) ≤ 0) ||
      decide ((selectedIndices n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ))).length ≤ 1)
      || (selectedIndices n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ))).any
        (fun k ↦ decide (principalMinorSign M (maskFlip n (maskNorm n maskβ) k) ≤ 0)) ||
      !(isSinkBool M (maskNorm n maskα) (vecNorm n q)) ||
      !(isSinkBool M (maskNorm n maskβ) (vecNorm n q))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rcases hdone with hα0 | hβ0 | ⟨k, hk_sd, hk0⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        (principalMinorSign_nonpos_iff M _).mpr (by rwa [finsetOfMask_maskNorm])
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <|
        (principalMinorSign_nonpos_iff M _).mpr (by rwa [finsetOfMask_maskNorm])
    · refine Or.inl <| Or.inl <| Or.inr ⟨k.val, mem_selectedIndices.mpr ⟨k.isLt, ?_⟩, ?_⟩
      · rwa [finsetOfMask_maskSymmDiff, finsetOfMask_maskNorm, finsetOfMask_maskNorm]
      · exact (principalMinorSign_nonpos_iff M _).mpr
          (by rw [finsetOfMask_maskFlip n _ k, finsetOfMask_maskNorm]; exact hk0)
  rw [hbad]; rfl

theorem twoSinksStep_of_good (M : RatTable) (maskα maskβ : List Bool) (q : List ℚ)
    (hα_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskα))
    (hβ_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskβ))
    (hsd_ge2 : 2 ≤ (symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ)).card)
    (hadj : ∀ k ∈ symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ),
      0 < (toSquareMatrix M).principalMinor (symmDiff (finsetOfMask M.numRows maskβ) {k}))
    (hsa : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskα))
    (hsb : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskβ)) :
    twoSinksStep (M, maskα) (maskβ, q) =
      twoSinksStepInner M (maskNorm M.numRows maskα) (maskNorm M.numRows maskβ)
        (vecNorm M.numRows q) := by
  let n := M.numRows; unfold twoSinksStep; dsimp only
  have hsd_m : finsetOfMask n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ)) =
      symmDiff (finsetOfMask n maskα) (finsetOfMask n maskβ) := by
    rw [finsetOfMask_maskSymmDiff, finsetOfMask_maskNorm, finsetOfMask_maskNorm]
  have hsd_len : (selectedIndices n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ))).length =
      (symmDiff (finsetOfMask n maskα) (finsetOfMask n maskβ)).card := by
    rw [selectedIndices_length, hsd_m]
  have hbad : (decide (principalMinorSign M (maskNorm n maskα) ≤ 0) ||
      decide (principalMinorSign M (maskNorm n maskβ) ≤ 0) ||
      decide ((selectedIndices n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ))).length ≤ 1)
      || (selectedIndices n (maskSymmDiff n (maskNorm n maskα) (maskNorm n maskβ))).any
        (fun k ↦ decide (principalMinorSign M (maskFlip n (maskNorm n maskβ) k) ≤ 0)) ||
      !(isSinkBool M (maskNorm n maskα) (vecNorm n q)) ||
      !(isSinkBool M (maskNorm n maskβ) (vecNorm n q))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, not_le,
      List.any_eq_false, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨(principalMinorSign_pos_iff M _).mpr (by rwa [finsetOfMask_maskNorm]),
      (principalMinorSign_pos_iff M _).mpr (by rwa [finsetOfMask_maskNorm])⟩,
      by rw [hsd_len]; exact hsd_ge2⟩, ?_⟩, ?_⟩, ?_⟩
    · intro k hk
      obtain ⟨hk_lt, hk_mem⟩ := mem_selectedIndices.mp hk
      have hpos := (principalMinorSign_pos_iff M (maskFlip n (maskNorm n maskβ) k)).mpr
        (by rw [finsetOfMask_maskFlip n _ ⟨k, hk_lt⟩, finsetOfMask_maskNorm]
            exact hadj ⟨k, hk_lt⟩ (hsd_m ▸ hk_mem))
      omega
    · exact (isSinkBool_eq_true_iff M _ _).mpr
        (by rw [finsetOfMask_maskNorm, vecOfList_vecNorm]; exact hsa)
    · exact (isSinkBool_eq_true_iff M _ _).mpr
        (by rw [finsetOfMask_maskNorm, vecOfList_vecNorm]; exact hsb)
  rw [hbad]; rfl

theorem twoSinksStepInner_of_some (M : RatTable) (maskα maskβ : List Bool) (q : List ℚ)
    {k jmin : ℕ} :
    let n := M.numRows; let mα := maskNorm n maskα; let mβ := maskNorm n maskβ
    let qn := vecNorm n q; let sdMask := maskSymmDiff n mα mβ
    let i0 := (selectedIndices n sdMask).getD 0 0
    let cα := complementaryTable M mα; let cβ := complementaryTable M mβ
    let v0 := (List.range n).map fun r ↦ cα.entry r i0; let w0 := ratSolveVec cβ v0
    let kRat : ℚ := ((2 + (ratAbsSumList w0).floor : ℤ) : ℚ)
    let eCompl := (List.range n).map fun j ↦ if sdMask.getD j false then (0 : ℚ) else 1
    let a := ratListMulVec cβ eCompl
    let v := (List.range n).map fun j ↦ v0.getD j 0 + kRat * a.getD j 0
    let wNeg := (List.range n).map fun j ↦ -(w0.getD j 0 + kRat * eCompl.getD j 0)
    let u := ratSolveVec cβ qn
    let q1 := (List.range n).map fun j ↦ qn.getD j 0 + (u.getD k 0 / wNeg.getD k 0) * v.getD j 0
    let mβ' := maskFlip n mβ k; let ones := (List.range n).map fun _ ↦ (1 : ℚ)
    let s := ratListMulVec (complementaryTable M mβ') ones
    let uα := ratSolveVec cα q1; let zα := ratSolveVec cα s
    let mzRat : ℚ := ((2 + (ratAbsSumList zα).floor : ℤ) : ℚ)
    let eps := uα.getD jmin 0 / (2 * mzRat)
    findMinRatioIdx n u wNeg = some k → findMinRatioIdx n uα ones = some jmin →
    twoSinksStepInner M mα mβ qn =
      (mβ', (List.range n).map fun j ↦ q1.getD j 0 + eps * s.getD j 0) := by
  intro n mα mβ qn sdMask i0 cα cβ v0 w0 kRat eCompl a v wNeg u q1 mβ' ones s uα zα mzRat eps
    hk hjmin
  unfold twoSinksStepInner; dsimp only
  rw [maskNorm_idem, maskNorm_idem, vecNorm_idem, hk, Option.elim_some, hjmin, Option.elim_some]

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

private theorem isSinkBool_base :
    ComputableInPolyTime (fun p : (RatTable × List Bool) × List ℚ ↦ isSinkBool p.1.1 p.1.2 p.2)
      (encPair (encPair RatTable.enc encBits) (encList encRat)) encBool := by
  let encA := encPair (encPair RatTable.enc encBits) (encList encRat)
  have hMA : ComputableInPolyTime (fun p : (RatTable × List Bool) × List ℚ ↦ p.1.1)
      encA RatTable.enc := (fst _ _).comp (fst _ _)
  have hmA : ComputableInPolyTime (fun p : (RatTable × List Bool) × List ℚ ↦ p.1.2)
      encA encBits := (snd _ _).comp (fst _ _)
  have hqA : ComputableInPolyTime (fun p : (RatTable × List Bool) × List ℚ ↦ p.2)
      encA (encList encRat) := snd _ _
  have hnrA : ComputableInPolyTime (fun p : (RatTable × List Bool) × List ℚ ↦ p.1.1.numRows)
      encA encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hMA
  have hne0 : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List ℚ ↦ !decide (principalMinorSign p.1.1 p.1.2 = 0))
      encA encBool :=
    bool_not.comp (ComputableInPolyTime.decide_eq' (encB := encIntBin)
      (principalMinorSign_poly hMA hmA) (.const 0))
  have hu : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List ℚ ↦
        ratSolveVec (complementaryTable p.1.1 p.1.2) p.2) encA (encList encRat) :=
    ratSolveVec_poly (complementaryTable_poly hMA hmA) hqA
  have hall : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List ℚ ↦
        (List.range p.1.1.numRows).all fun j ↦
          decide (0 < (ratSolveVec (complementaryTable p.1.1 p.1.2) p.2).getD j 0))
      encA encBool := by
    refine allWithInput (unary_range' hnrA) ?_
    exact rat_lt' (.const 0) (listGetDWithInput (hu.comp (fst encA encUnary)) (snd encA encUnary) 0)
  exact (bool_and.comp (hne0.prod hall)).of_enc_eq fun _ ↦ rfl

/-- `isSinkBool` is computable in polynomial time. -/
theorem isSinkBool_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {mask : α → List Bool} {q : α → List ℚ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hm : ComputableInPolyTime mask encIn encBits)
    (hq : ComputableInPolyTime q encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ isSinkBool (M a) (mask a) (q a)) encIn encBool :=
  (isSinkBool_base.comp ((hM.prod hm).prod hq)).of_enc_eq fun _ ↦ rfl

private theorem twoSinksStepInner_poly :
    ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦
        twoSinksStepInner p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair RatTable.enc encBits) (encPair encBits (encList encRat)))
      (encPair encBits (encList encRat)) := by
  let encPar := encPair RatTable.enc encBits
  let encSt := encPair encBits (encList encRat)
  let encA := encPair encPar encSt
  have hM : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.1)
      encA RatTable.enc := (fst _ _).comp (fst _ _)
  have hmα0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.2)
      encA encBits := (snd _ _).comp (fst _ _)
  have hmβ0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.2.1)
      encA encBits := (fst _ _).comp (snd _ _)
  have hq0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.2.2)
      encA (encList encRat) := (snd _ _).comp (snd _ _)
  have hnr : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.1.numRows) encA encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  let mαOf : (RatTable × List Bool) × (List Bool × List ℚ) → List Bool :=
    fun p ↦ maskNorm p.1.1.numRows p.1.2
  let mβOf : (RatTable × List Bool) × (List Bool × List ℚ) → List Bool :=
    fun p ↦ maskNorm p.1.1.numRows p.2.1
  let qnOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ vecNorm p.1.1.numRows p.2.2
  let sdMaskOf : (RatTable × List Bool) × (List Bool × List ℚ) → List Bool :=
    fun p ↦ maskSymmDiff p.1.1.numRows (mαOf p) (mβOf p)
  let i0Of : (RatTable × List Bool) × (List Bool × List ℚ) → ℕ :=
    fun p ↦ (selectedIndices p.1.1.numRows (sdMaskOf p)).getD 0 0
  let cαOf : (RatTable × List Bool) × (List Bool × List ℚ) → RatTable :=
    fun p ↦ complementaryTable p.1.1 (mαOf p)
  let cβOf : (RatTable × List Bool) × (List Bool × List ℚ) → RatTable :=
    fun p ↦ complementaryTable p.1.1 (mβOf p)
  let v0Of : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ (List.range p.1.1.numRows).map fun r ↦ (cαOf p).entry r (i0Of p)
  let w0Of : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ ratSolveVec (cβOf p) (v0Of p)
  let kRatOf : (RatTable × List Bool) × (List Bool × List ℚ) → ℚ :=
    fun p ↦ ((2 + (ratAbsSumList (w0Of p)).floor : ℤ) : ℚ)
  let eComplOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ (List.range p.1.1.numRows).map fun j ↦ if (sdMaskOf p).getD j false then (0 : ℚ) else 1
  let aOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ ratListMulVec (cβOf p) (eComplOf p)
  let vOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ (List.range p.1.1.numRows).map fun j ↦ (v0Of p).getD j 0 + kRatOf p * (aOf p).getD j 0
  let wNegOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ (List.range p.1.1.numRows).map fun j ↦
      -((w0Of p).getD j 0 + kRatOf p * (eComplOf p).getD j 0)
  let uOf : (RatTable × List Bool) × (List Bool × List ℚ) → List ℚ :=
    fun p ↦ ratSolveVec (cβOf p) (qnOf p)
  have hmα : ComputableInPolyTime mαOf encA encBits := maskNorm_poly hnr hmα0
  have hmβ : ComputableInPolyTime mβOf encA encBits := maskNorm_poly hnr hmβ0
  have hqn : ComputableInPolyTime qnOf encA (encList encRat) := vecNorm_poly hnr hq0
  have hsdMask : ComputableInPolyTime sdMaskOf encA encBits := maskSymmDiff_poly hnr hmα hmβ
  have hi0 : ComputableInPolyTime i0Of encA encUnary :=
    listGetDWithInput (selectedIndices_poly hnr hsdMask) (.const 0) 0
  have hcα : ComputableInPolyTime cαOf encA RatTable.enc := complementaryTable_poly hM hmα
  have hcβ : ComputableInPolyTime cβOf encA RatTable.enc := complementaryTable_poly hM hmβ
  have hv0 : ComputableInPolyTime v0Of encA (encList encRat) :=
    mapWithInput (unary_range' hnr)
      (ratTable_entry_poly (hcα.comp (fst encA encUnary)) (snd encA encUnary)
        (hi0.comp (fst encA encUnary)))
  have hw0 : ComputableInPolyTime w0Of encA (encList encRat) := ratSolveVec_poly hcβ hv0
  have hkRat : ComputableInPolyTime kRatOf encA encRat :=
    rat_intCast.comp (intBin_add' (.const (2 : ℤ)) (rat_floor' (ratAbsSumList_poly hw0)))
  have heCompl : ComputableInPolyTime eComplOf encA (encList encRat) :=
    mapWithInput (unary_range' hnr)
      ((bitsGetDWithInput (hsdMask.comp (fst encA encUnary)) (snd encA encUnary) false).ite
        (.const (0 : ℚ)) (.const (1 : ℚ)))
  have ha : ComputableInPolyTime aOf encA (encList encRat) := ratListMulVec_poly hcβ heCompl
  have hv : ComputableInPolyTime vOf encA (encList encRat) :=
    mapWithInput (unary_range' hnr)
      (rat_add' (listGetDWithInput (hv0.comp (fst encA encUnary)) (snd encA encUnary) 0)
        (rat_mul' (hkRat.comp (fst encA encUnary))
          (listGetDWithInput (ha.comp (fst encA encUnary)) (snd encA encUnary) 0)))
  have hwNeg : ComputableInPolyTime wNegOf encA (encList encRat) :=
    mapWithInput (unary_range' hnr)
      (rat_neg' (rat_add'
        (listGetDWithInput (hw0.comp (fst encA encUnary)) (snd encA encUnary) 0)
        (rat_mul' (hkRat.comp (fst encA encUnary))
          (listGetDWithInput (heCompl.comp (fst encA encUnary)) (snd encA encUnary) 0))))
  have hu : ComputableInPolyTime uOf encA (encList encRat) := ratSolveVec_poly hcβ hqn
  have hfind1 : ComputableInPolyTime
      (fun p ↦ findMinRatioIdx p.1.1.numRows (uOf p) (wNegOf p)) encA (encOption encUnary) :=
    findMinRatioIdx_poly hnr hu hwNeg
  have hbranch1 : ComputableInPolyTime
      (fun q : ((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ ↦
        let t := (uOf q.1).getD q.2 0 / (wNegOf q.1).getD q.2 0
        let q1 := (List.range q.1.1.1.numRows).map fun j ↦
          (qnOf q.1).getD j 0 + t * (vOf q.1).getD j 0
        let mβ' := maskFlip q.1.1.1.numRows (mβOf q.1) q.2
        let ones := (List.range q.1.1.1.numRows).map fun _ ↦ (1 : ℚ)
        let s := ratListMulVec (complementaryTable q.1.1.1 mβ') ones
        let uα := ratSolveVec (cαOf q.1) q1
        let zα := ratSolveVec (cαOf q.1) s
        let mzRat : ℚ := ((2 + (ratAbsSumList zα).floor : ℤ) : ℚ)
        (findMinRatioIdx q.1.1.1.numRows uα ones).elim (mβOf q.1, qnOf q.1) fun jmin ↦
          let eps := uα.getD jmin 0 / (2 * mzRat)
          let q' := (List.range q.1.1.1.numRows).map fun j ↦ q1.getD j 0 + eps * s.getD j 0
          (mβ', q'))
      (encPair encA encUnary) encSt := by
    let encB := encPair encA encUnary
    have hMB := hM.comp (fst encA encUnary)
    have hnrB := hnr.comp (fst encA encUnary)
    have hmβB := hmβ.comp (fst encA encUnary)
    have hqnB := hqn.comp (fst encA encUnary)
    have hcαB := hcα.comp (fst encA encUnary)
    have hvB := hv.comp (fst encA encUnary)
    have huB := hu.comp (fst encA encUnary)
    have hwNegB := hwNeg.comp (fst encA encUnary)
    have hkB : ComputableInPolyTime
        (fun q : ((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ ↦ q.2)
        encB encUnary := snd encA encUnary
    let tOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → ℚ :=
      fun q ↦ (uOf q.1).getD q.2 0 / (wNegOf q.1).getD q.2 0
    let q1Of : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List ℚ :=
      fun q ↦ (List.range q.1.1.1.numRows).map fun j ↦
        (qnOf q.1).getD j 0 + tOf q * (vOf q.1).getD j 0
    let mβ'Of : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List Bool :=
      fun q ↦ maskFlip q.1.1.1.numRows (mβOf q.1) q.2
    let onesOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List ℚ :=
      fun q ↦ (List.range q.1.1.1.numRows).map fun _ ↦ (1 : ℚ)
    let sOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List ℚ :=
      fun q ↦ ratListMulVec (complementaryTable q.1.1.1 (mβ'Of q)) (onesOf q)
    let uαOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List ℚ :=
      fun q ↦ ratSolveVec (cαOf q.1) (q1Of q)
    let zαOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → List ℚ :=
      fun q ↦ ratSolveVec (cαOf q.1) (sOf q)
    let mzRatOf : (((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) → ℚ :=
      fun q ↦ ((2 + (ratAbsSumList (zαOf q)).floor : ℤ) : ℚ)
    have ht : ComputableInPolyTime tOf encB encRat :=
      rat_div' (listGetDWithInput huB hkB 0) (listGetDWithInput hwNegB hkB 0)
    have hq1 : ComputableInPolyTime q1Of encB (encList encRat) :=
      mapWithInput (unary_range' hnrB)
        (rat_add' (listGetDWithInput (hqnB.comp (fst encB encUnary)) (snd encB encUnary) 0)
          (rat_mul' (ht.comp (fst encB encUnary))
            (listGetDWithInput (hvB.comp (fst encB encUnary)) (snd encB encUnary) 0)))
    have hmβ' : ComputableInPolyTime mβ'Of encB encBits := maskFlip_poly hnrB hmβB hkB
    have hones : ComputableInPolyTime onesOf encB (encList encRat) :=
      mapWithInput (unary_range' hnrB) (.const (1 : ℚ))
    have hs : ComputableInPolyTime sOf encB (encList encRat) :=
      ratListMulVec_poly (complementaryTable_poly hMB hmβ') hones
    have huα : ComputableInPolyTime uαOf encB (encList encRat) := ratSolveVec_poly hcαB hq1
    have hzα : ComputableInPolyTime zαOf encB (encList encRat) := ratSolveVec_poly hcαB hs
    have hmzRat : ComputableInPolyTime mzRatOf encB encRat :=
      rat_intCast.comp (intBin_add' (.const (2 : ℤ)) (rat_floor' (ratAbsSumList_poly hzα)))
    have hfind2 : ComputableInPolyTime
        (fun q ↦ findMinRatioIdx q.1.1.1.numRows (uαOf q) (onesOf q)) encB (encOption encUnary) :=
      findMinRatioIdx_poly hnrB huα hones
    have hbranch2 : ComputableInPolyTime
        (fun r : ((((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) × ℕ) ↦
          let eps := (uαOf r.1).getD r.2 0 / (2 * mzRatOf r.1)
          (mβ'Of r.1,
            (List.range r.1.1.1.1.numRows).map fun j ↦
              (q1Of r.1).getD j 0 + eps * (sOf r.1).getD j 0))
        (encPair encB encUnary) encSt := by
      let encC := encPair encB encUnary
      have hnrC := hnrB.comp (fst encB encUnary)
      have hmβ'C := hmβ'.comp (fst encB encUnary)
      have hq1C := hq1.comp (fst encB encUnary)
      have hsC := hs.comp (fst encB encUnary)
      have heps : ComputableInPolyTime
          (fun r : ((((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) × ℕ) ↦
            (uαOf r.1).getD r.2 0 / (2 * mzRatOf r.1)) encC encRat :=
        rat_div' (listGetDWithInput (huα.comp (fst encB encUnary)) (snd encB encUnary) 0)
          (rat_mul' (.const (2 : ℚ)) (hmzRat.comp (fst encB encUnary)))
      have hq' : ComputableInPolyTime
          (fun r : ((((RatTable × List Bool) × (List Bool × List ℚ)) × ℕ) × ℕ) ↦
            (List.range r.1.1.1.1.numRows).map fun j ↦
              (q1Of r.1).getD j 0 +
                ((uαOf r.1).getD r.2 0 / (2 * mzRatOf r.1)) * (sOf r.1).getD j 0)
          encC (encList encRat) :=
        mapWithInput (unary_range' hnrC)
          (rat_add' (listGetDWithInput (hq1C.comp (fst encC encUnary)) (snd encC encUnary) 0)
            (rat_mul' (heps.comp (fst encC encUnary))
              (listGetDWithInput (hsC.comp (fst encC encUnary)) (snd encC encUnary) 0)))
      exact hmβ'C.prod hq'
    exact (optionElimWithInput hfind2 (hmβB.prod hqnB) hbranch2).of_enc_eq fun _ ↦ rfl
  exact (optionElimWithInput hfind1 (hmβ.prod hqn) hbranch1).of_enc_eq fun _ ↦ rfl

/-- `twoSinksStep` runs in polynomial time on multi-tape Turing machines. -/
theorem twoSinksStep_poly :
    ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ twoSinksStep p.1 p.2)
      (encPair (encPair RatTable.enc encBits) (encPair encBits (encList encRat)))
      (encPair encBits (encList encRat)) := by
  let encPar := encPair RatTable.enc encBits
  let encSt := encPair encBits (encList encRat)
  let encA := encPair encPar encSt
  have hM : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.1)
      encA RatTable.enc := (fst _ _).comp (fst _ _)
  have hmα0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.2)
      encA encBits := (snd _ _).comp (fst _ _)
  have hmβ0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.2.1)
      encA encBits := (fst _ _).comp (snd _ _)
  have hq0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.2.2)
      encA (encList encRat) := (snd _ _).comp (snd _ _)
  have hnr : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦ p.1.1.numRows) encA encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  have hmα := maskNorm_poly hnr hmα0
  have hmβ := maskNorm_poly hnr hmβ0
  have hqn := vecNorm_poly hnr hq0
  have hsd := selectedIndices_poly hnr (maskSymmDiff_poly hnr hmα hmβ)
  have hb1 := intBin_le' (principalMinorSign_poly hM hmα) (.const 0)
  have hb2 := intBin_le' (principalMinorSign_poly hM hmβ) (.const 0)
  have hb3 := unary_le' ((length_list encUnary).comp hsd) (.const 1)
  have hb4 : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦
        (selectedIndices p.1.1.numRows
          (maskSymmDiff p.1.1.numRows (maskNorm p.1.1.numRows p.1.2)
            (maskNorm p.1.1.numRows p.2.1))).any fun k ↦
          decide (principalMinorSign p.1.1
            (maskFlip p.1.1.numRows (maskNorm p.1.1.numRows p.2.1) k) ≤ 0))
      encA encBool := by
    refine anyWithInput hsd ?_
    exact intBin_le'
      (principalMinorSign_poly (hM.comp (fst encA encUnary))
        (maskFlip_poly (hnr.comp (fst encA encUnary)) (hmβ.comp (fst encA encUnary))
          (snd encA encUnary)))
      (.const 0)
  have hb5 := bool_not.comp (isSinkBool_poly hM hmα hqn)
  have hb6 := bool_not.comp (isSinkBool_poly hM hmβ hqn)
  have hbad := bool_or' (bool_or' (bool_or' (bool_or' (bool_or' hb1 hb2) hb3) hb4) hb5) hb6
  have hinner : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × (List Bool × List ℚ) ↦
        twoSinksStepInner p.1.1 (maskNorm p.1.1.numRows p.1.2)
          (maskNorm p.1.1.numRows p.2.1) (vecNorm p.1.1.numRows p.2.2))
      encA encSt :=
    (twoSinksStepInner_poly.comp ((hM.prod hmα).prod (hmβ.prod hqn))).of_enc_eq fun _ ↦ rfl
  exact (hbad.ite (hmβ.prod hqn) hinner).of_enc_eq fun p ↦ by simp [twoSinksStep]

end TwoSinksAlg

/-! ### Unconditional common-denominator invariant for `twoSinksStep` -/

section TwoSinksCommonDen

/-- Uniform multiplicative growth factor `G(M)` controlling denominators and numerators in a
single step of `twoSinksStep`. -/
def twoSinksGrowthFactor (M : RatTable) : ℕ :=
  let n := M.numRows
  let L := (RatTable.enc M).length
  let B₀ := 2 ^ ((n * n + 1) * L)
  let C₀ := n.factorial * (B₀ + 1) ^ n
  (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1)

/-- Lower bound `16 ≤ twoSinksGrowthFactor M`. -/
theorem twoSinksGrowthFactor_ge_16 (M : RatTable) : 16 ≤ twoSinksGrowthFactor M := by
  dsimp only [twoSinksGrowthFactor]
  have h1 : 2 ≤ M.numRows + 2 := by omega
  have h2 : 2 ≤ 2 ^ (M.numRows * M.numRows * (RatTable.enc M).length) + 1 :=
    Nat.succ_le_succ (Nat.one_le_pow _ _ (by omega))
  have h3 : 2 ≤ 2 ^ ((M.numRows * M.numRows + 1) * (RatTable.enc M).length) + 1 :=
    Nat.succ_le_succ (Nat.one_le_pow _ _ (by omega))
  have h4 : 2 ≤ M.numRows.factorial *
      (2 ^ ((M.numRows * M.numRows + 1) * (RatTable.enc M).length) + 1) ^ M.numRows + 1 :=
    Nat.succ_le_succ (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by omega)))
  calc
    16 = 2 * 2 * 2 * 2 := by norm_num
    _ ≤ (M.numRows + 2) * (2 ^ (M.numRows * M.numRows * (RatTable.enc M).length) + 1) *
        (2 ^ ((M.numRows * M.numRows + 1) * (RatTable.enc M).length) + 1) *
        (M.numRows.factorial *
          (2 ^ ((M.numRows * M.numRows + 1) * (RatTable.enc M).length) + 1) ^ M.numRows + 1) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private theorem pow_add_pow_le {g a b c : ℕ} (hg : 2 ≤ g) (ha : a < c) (hb : b < c) :
    g ^ a + g ^ b ≤ g ^ c := by
  have h1 : g ^ a ≤ g ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : g ^ b ≤ g ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g ^ a + g ^ b ≤ g ^ (c - 1) + g ^ (c - 1) := Nat.add_le_add h1 h2
    _ = 2 * g ^ (c - 1) := by ring
    _ ≤ g * g ^ (c - 1) := Nat.mul_le_mul_right _ hg
    _ = g ^ c := by rw [← Nat.pow_succ']; congr 1; omega

private theorem natAbs_fin_sum_le {n : ℕ} (f : Fin n → ℤ) (B : ℕ) (hB : ∀ j, (f j).natAbs ≤ B) :
    (∑ j : Fin n, f j).natAbs ≤ n * B := by
  have h1 : (∑ j : Fin n, f j).natAbs ≤ ∑ j : Fin n, (f j).natAbs := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  calc
    (∑ j : Fin n, f j).natAbs ≤ ∑ j : Fin n, (f j).natAbs := h1
    _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ ↦ hB j
    _ = n * B := by simp

private theorem int_floor_add_two_bound {n : ℕ} {v : Fin n → ℚ} {Δ : ℤ} {W : Fin n → ℤ} {B : ℕ}
    (hΔ : Δ ≠ 0) (hv : ∀ j, v j = (W j : ℚ) / (Δ : ℚ)) (hW : ∀ j, (W j).natAbs ≤ B) :
    let K : ℤ := 2 + (∑ j : Fin n, |v j|).floor
    2 ≤ K ∧ (1 : ℚ) + ∑ j : Fin n, |v j| < (K : ℚ) ∧ K.natAbs ≤ 2 + n * B := by
  intro K
  have hfl : (∑ j : Fin n, |v j|).floor = ⌊∑ j : Fin n, |v j|⌋ := rfl
  have hsum_nn : 0 ≤ ∑ j : Fin n, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hfloor_nn : 0 ≤ ⌊∑ j : Fin n, |v j|⌋ := Int.floor_nonneg.mpr hsum_nn
  have hK_ge : 2 ≤ K := by dsimp only [K]; rw [hfl]; omega
  have hK_gt : (1 : ℚ) + ∑ j : Fin n, |v j| < (K : ℚ) := by
    have hlt := Int.lt_floor_add_one (∑ j : Fin n, |v j|)
    dsimp only [K]
    rw [hfl]
    push_cast
    linarith
  have hΔ_ge1 : (1 : ℚ) ≤ |(Δ : ℚ)| := by
    have h1 : (1 : ℕ) ≤ Δ.natAbs := Int.natAbs_pos.mpr hΔ
    have h2 : |(Δ : ℚ)| = (Δ.natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [h2]; exact_mod_cast h1
  have hsum_le : ∑ j : Fin n, |v j| ≤ ((n * B : ℕ) : ℚ) := by
    calc
      ∑ j : Fin n, |v j| = ∑ j : Fin n, |(W j : ℚ)| / |(Δ : ℚ)| := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hv j, abs_div]
      _ ≤ ∑ j : Fin n, |(W j : ℚ)| := by
        refine Finset.sum_le_sum fun j _ ↦ div_le_self (abs_nonneg _) hΔ_ge1
      _ ≤ ∑ _j : Fin n, (B : ℚ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h2 : |(W j : ℚ)| = ((W j).natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h2]; exact_mod_cast hW j
      _ = ((n * B : ℕ) : ℚ) := by simp
  have hfloor_le : ⌊∑ j : Fin n, |v j|⌋ ≤ (n * B : ℤ) :=
    Int.floor_le_iff.mpr (by push_cast at hsum_le ⊢; linarith)
  have hK_natAbs : K.natAbs ≤ 2 + n * B := by
    dsimp only [K]
    rw [hfl]
    omega
  exact ⟨hK_ge, hK_gt, hK_natAbs⟩

private theorem growthFactor_bounds (M : RatTable) :
    let n := M.numRows
    let L := (RatTable.enc M).length
    let B₀ := 2 ^ ((n * n + 1) * L)
    let C₀ := n.factorial * (B₀ + 1) ^ n
    let G := twoSinksGrowthFactor M
    16 ≤ G ∧ n + 2 ≤ G ∧ 2 ^ (n * n * L) ≤ G ∧ B₀ ≤ G ∧ C₀ ≤ G := by
  intro n L B₀ C₀ G
  have h1 : 1 ≤ (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  have h2 : 1 ≤ (n + 2) * (B₀ + 1) * (C₀ + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos _)
  have h3 : 1 ≤ (n + 2) * (2 ^ (n * n * L) + 1) * (C₀ + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos _)
  have h4 : 1 ≤ (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos _)
  refine ⟨twoSinksGrowthFactor_ge_16 M, ?_, ?_, ?_, ?_⟩
  · dsimp only [G, twoSinksGrowthFactor]
    calc n + 2 = (n + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 2) * ((2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1)) := Nat.mul_le_mul_left _ h1
      _ = (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1) := by ring
  · dsimp only [G, twoSinksGrowthFactor]
    calc 2 ^ (n * n * L) ≤ 2 ^ (n * n * L) + 1 := Nat.le_succ _
      _ = (2 ^ (n * n * L) + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ (n * n * L) + 1) * ((n + 2) * (B₀ + 1) * (C₀ + 1)) := Nat.mul_le_mul_left _ h2
      _ = (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1) := by ring
  · dsimp only [G, twoSinksGrowthFactor]
    calc B₀ ≤ B₀ + 1 := Nat.le_succ _
      _ = (B₀ + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (B₀ + 1) * ((n + 2) * (2 ^ (n * n * L) + 1) * (C₀ + 1)) := Nat.mul_le_mul_left _ h3
      _ = (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1) := by ring
  · dsimp only [G, twoSinksGrowthFactor]
    calc C₀ ≤ C₀ + 1 := Nat.le_succ _
      _ = (C₀ + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (C₀ + 1) * ((n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1)) := Nat.mul_le_mul_left _ h4
      _ = (n + 2) * (2 ^ (n * n * L) + 1) * (B₀ + 1) * (C₀ + 1) := by ring

private theorem twoSinksStep_stage2_commonDen (M : RatTable) (mα mβ' : List Bool) (q1 : List ℚ)
    {D1max N1max jmin : ℕ}
    (hCα_det : (complementaryMatrix (finsetOfMask M.numRows mα) (toSquareMatrix M)).det ≠ 0)
    (hq1 : HasCommonDenBound M.numRows q1 D1max N1max) (hjmin_lt : jmin < M.numRows) :
    let n := M.numRows
    let G := twoSinksGrowthFactor M
    let ones := (List.range n).map fun _ ↦ (1 : ℚ)
    let s := ratListMulVec (complementaryTable M mβ') ones
    let uα := ratSolveVec (complementaryTable M mα) q1
    let zα := ratSolveVec (complementaryTable M mα) s
    let mzRat : ℚ := ((2 + (ratAbsSumList zα).floor : ℤ) : ℚ)
    let eps := uα.getD jmin 0 / (2 * mzRat)
    let q' := (List.range n).map fun j ↦ q1.getD j 0 + eps * s.getD j 0
    HasCommonDenBound n q' (D1max * G ^ 9) (G ^ 10 * N1max) := by
  intro n G ones s uα zα mzRat eps q'
  obtain ⟨hG16, hn_le_G, hDmaxM_le_G, hB0_le_G, hC0_le_G⟩ := growthFactor_bounds M
  have hn_le_G' : n ≤ G := by omega
  obtain ⟨D_M, hDM_pos, hDM_le, _, hlift⟩ := ratTable_global_integer_lift M
  have hDM_le_G : D_M ≤ G := hDM_le.trans hDmaxM_le_G
  have hDM_ne_q : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDM_pos.ne'
  obtain ⟨Aα, _, _, hΔα_bd, hAdjα_bd, hα_inv_fn⟩ := hlift (finsetOfMask n mα)
  obtain ⟨hΔα_ne, hα_inv⟩ := hα_inv_fn hCα_det
  have hΔα_ne_q : (Aα.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔα_ne
  obtain ⟨Aβ', hAβ'_bd, hAβ'_eq, _, _, _⟩ := hlift (finsetOfMask n mβ')
  obtain ⟨_, D1, hD1_pos, hD1_le, hP1⟩ := hq1
  classical
  choose P1 hP1_bd hq1_eq using hP1
  have hD1_ne_q : (D1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD1_pos.ne'
  let jminFin : Fin n := ⟨jmin, hjmin_lt⟩
  let S_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, Aβ' j r
  have hS_bd : ∀ j : Fin n, (S_int j).natAbs ≤ G ^ 2 := by
    intro j
    calc (S_int j).natAbs ≤ n * 2 ^ ((n * n + 1) * (RatTable.enc M).length) :=
          natAbs_fin_sum_le (fun r ↦ Aβ' j r) _ (hAβ'_bd j)
      _ ≤ G * G := Nat.mul_le_mul hn_le_G' hB0_le_G
      _ = G ^ 2 := by ring
  have hs_eq : ∀ j : Fin n, s.getD j.val 0 = (S_int j : ℚ) / (D_M : ℚ) := by
    intro j
    have h1 := congrFun (ratListMulVec_complementaryTable M mβ' ones).2 j
    simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
    rw [h1]
    have hsum : ∑ r : Fin n, complementaryMatrix (finsetOfMask n mβ') (toSquareMatrix M) j r *
          ones.getD r.val 0 =
        ∑ r : Fin n, (Aβ' j r : ℚ) / (D_M : ℚ) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [getD_map_range_ts _ 0 r.isLt, mul_one, ← hAβ'_eq j r, mul_div_cancel_left₀ _ hDM_ne_q]
    rw [hsum, ← Finset.sum_div]
    simp only [S_int, Int.cast_sum]
  let Uα_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, (D_M : ℤ) * Aα.adjugate j r * P1 r
  have huα_eq : ∀ j : Fin n,
      uα.getD j.val 0 = (Uα_int j : ℚ) / ((D1 : ℚ) * (Aα.det : ℚ)) := by
    intro j
    have h1 := congrFun (ratSolveVec_complementaryTable hCα_det q1).2 j
    simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
    rw [h1]
    have hsum :
        ∑ r : Fin n, (complementaryMatrix (finsetOfMask n mα) (toSquareMatrix M))⁻¹ j r *
          q1.getD r.val 0 =
        ∑ r : Fin n, (((D_M : ℤ) * Aα.adjugate j r * P1 r : ℤ) : ℚ) /
          ((D1 : ℚ) * (Aα.det : ℚ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hα_inv j r, hq1_eq r]
      simp only [Int.cast_mul, Int.cast_natCast]
      field_simp [hD1_ne_q, hΔα_ne_q]
    rw [hsum, ← Finset.sum_div]
    simp only [Uα_int, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have hUα_bd : ∀ j : Fin n, (Uα_int j).natAbs ≤ G ^ 3 * N1max := by
    intro j
    have h1 := natAbs_fin_sum_le (fun r ↦ (D_M : ℤ) * Aα.adjugate j r * P1 r)
        (G * G * N1max) fun r ↦ by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul hDM_le_G ((hAdjα_bd j r).trans hC0_le_G)) (hP1_bd r)
    calc (Uα_int j).natAbs ≤ n * (G * G * N1max) := h1
      _ ≤ G * (G * G * N1max) := Nat.mul_le_mul_right _ hn_le_G'
      _ = G ^ 3 * N1max := by ring
  let Zα_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, Aα.adjugate j r * S_int r
  have hZα_bd : ∀ j : Fin n, (Zα_int j).natAbs ≤ G ^ 4 := by
    intro j
    have h1 := natAbs_fin_sum_le (fun r ↦ Aα.adjugate j r * S_int r) (G * G ^ 2) fun r ↦ by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul ((hAdjα_bd j r).trans hC0_le_G) (hS_bd r)
    calc (Zα_int j).natAbs ≤ n * (G * G ^ 2) := h1
      _ ≤ G * (G * G ^ 2) := Nat.mul_le_mul_right _ hn_le_G'
      _ = G ^ 4 := by ring
  have hzα_spec := ratSolveVec_complementaryTable hCα_det s
  have hzα_eq : ∀ j : Fin n, zα.getD j.val 0 = (Zα_int j : ℚ) / (Aα.det : ℚ) := by
    intro j
    have h1 := congrFun hzα_spec.2 j
    simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
    rw [h1]
    have hsum :
        ∑ r : Fin n, (complementaryMatrix (finsetOfMask n mα) (toSquareMatrix M))⁻¹ j r *
          s.getD r.val 0 =
        ∑ r : Fin n, ((Aα.adjugate j r * S_int r : ℤ) : ℚ) / (Aα.det : ℚ) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hα_inv j r, hs_eq r]
      simp only [Int.cast_mul, Int.cast_natCast]
      field_simp [hDM_ne_q, hΔα_ne_q]
    rw [hsum, ← Finset.sum_div]
    simp only [Zα_int, Int.cast_sum, Int.cast_mul]
  let mzInt : ℤ := 2 + (ratAbsSumList zα).floor
  have hzα_abs_eq : ratAbsSumList zα = ∑ j : Fin n, |zα.getD j.val 0| :=
    ratAbsSumList_eq_fin_sum hzα_spec.1
  have ⟨hmz_ge2, _, hmz_bd⟩ := int_floor_add_two_bound hΔα_ne hzα_eq hZα_bd
  have hmz_ge2' : 2 ≤ mzInt := by rwa [← hzα_abs_eq] at hmz_ge2
  have hmz_le : mzInt.natAbs ≤ G ^ 6 := by
    have h1 : mzInt.natAbs ≤ 2 + n * G ^ 4 := by rwa [← hzα_abs_eq] at hmz_bd
    calc mzInt.natAbs ≤ 2 + n * G ^ 4 := h1
      _ ≤ G ^ 1 + G ^ 5 := by
          rw [pow_one, show G ^ 5 = G * G ^ 4 by ring]
          exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn_le_G')
      _ ≤ G ^ 6 := pow_add_pow_le (by omega) (by omega) (by omega)
  have hmz_pos : 0 < mzInt.natAbs := by omega
  have hmz_cast : (mzInt : ℚ) = (mzInt.natAbs : ℚ) := by
    have h : (mzInt.natAbs : ℤ) = mzInt := Int.natAbs_of_nonneg (by omega)
    exact (congrArg Int.cast h.symm).trans (Int.cast_natCast _)
  let sgnα : ℤ := if Aα.det < 0 then -1 else 1
  have hsgnα_mul : sgnα * Aα.det = (Aα.det.natAbs : ℤ) := by
    dsimp only [sgnα]
    cases Aα.det with
    | ofNat m => simp
    | negSucc m => simp
  have hsgnα_abs : sgnα.natAbs = 1 := by dsimp only [sgnα]; split_ifs <;> decide
  have hΔα_pos : 0 < Aα.det.natAbs := Int.natAbs_pos.mpr hΔα_ne
  let D' : ℕ := D1 * Aα.det.natAbs * (2 * mzInt.natAbs) * D_M
  have hD'_pos : 0 < D' :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD1_pos hΔα_pos) (by omega)) hDM_pos
  have h2le : 2 * mzInt.natAbs ≤ G ^ 7 := by
    calc 2 * mzInt.natAbs ≤ 2 * G ^ 6 := Nat.mul_le_mul_left 2 hmz_le
      _ ≤ G * G ^ 6 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 7 := by ring
  have hD'_le : D' ≤ D1max * G ^ 9 := by
    calc D' ≤ D1max * G * G ^ 7 * G :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hD1_le (hΔα_bd.trans hC0_le_G)) h2le)
            hDM_le_G
      _ = D1max * G ^ 9 := by ring
  have hΔα_nat_ne : (Aα.det.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΔα_pos.ne'
  have hmz_nat_ne : (mzInt.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmz_pos.ne'
  have heps_eq : eps = ((sgnα * Uα_int jminFin : ℤ) : ℚ) /
      ((D1 * Aα.det.natAbs * (2 * mzInt.natAbs) : ℕ) : ℚ) := by
    dsimp only [eps, mzRat]
    rw [huα_eq jminFin]
    change (Uα_int jminFin : ℚ) / ((D1 : ℚ) * (Aα.det : ℚ)) / (2 * (mzInt : ℚ)) = _
    rw [hmz_cast]
    have hnum_cast : (sgnα : ℚ) * (Aα.det : ℚ) = (Aα.det.natAbs : ℚ) := by
      rw [← Int.cast_mul, hsgnα_mul, Int.cast_natCast]
    simp only [Int.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hden1 : (D1 : ℚ) * (Aα.det : ℚ) * (2 * (mzInt.natAbs : ℚ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hD1_ne_q hΔα_ne_q) (mul_ne_zero (by norm_num) hmz_nat_ne)
    have hden2 : (D1 : ℚ) * (Aα.det.natAbs : ℚ) * (2 * (mzInt.natAbs : ℚ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hD1_ne_q hΔα_nat_ne) (mul_ne_zero (by norm_num) hmz_nat_ne)
    rw [div_div, div_eq_div_iff hden1 hden2]
    calc
      (Uα_int jminFin : ℚ) * ((D1 : ℚ) * (Aα.det.natAbs : ℚ) * (2 * (mzInt.natAbs : ℚ)))
        = (Uα_int jminFin : ℚ) *
            ((D1 : ℚ) * ((sgnα : ℚ) * (Aα.det : ℚ)) * (2 * (mzInt.natAbs : ℚ))) := by
            rw [hnum_cast]
      _ = (sgnα : ℚ) * (Uα_int jminFin : ℚ) *
            ((D1 : ℚ) * (Aα.det : ℚ) * (2 * (mzInt.natAbs : ℚ))) := by ring
  refine ⟨by rw [List.length_map, List.length_range], D', hD'_pos, hD'_le, fun j ↦ ?_⟩
  let P'j : ℤ :=
    P1 j * ((Aα.det.natAbs * (2 * mzInt.natAbs) * D_M : ℕ) : ℤ) +
      sgnα * Uα_int jminFin * S_int j
  refine ⟨P'j, ?_, ?_⟩
  · calc P'j.natAbs
        ≤ (P1 j * ((Aα.det.natAbs * (2 * mzInt.natAbs) * D_M : ℕ) : ℤ)).natAbs +
            (sgnα * Uα_int jminFin * S_int j).natAbs := Int.natAbs_add_le _ _
      _ = (P1 j).natAbs * (Aα.det.natAbs * (2 * mzInt.natAbs) * D_M) +
            sgnα.natAbs * (Uα_int jminFin).natAbs * (S_int j).natAbs := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ N1max * (G * G ^ 7 * G) + 1 * (G ^ 3 * N1max) * G ^ 2 := by
          rw [hsgnα_abs]
          refine Nat.add_le_add
            (Nat.mul_le_mul (hP1_bd j)
              (Nat.mul_le_mul (Nat.mul_le_mul (hΔα_bd.trans hC0_le_G) h2le) hDM_le_G))
            (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hUα_bd jminFin)) (hS_bd j))
      _ = (G ^ 9 + G ^ 5) * N1max := by ring
      _ ≤ G ^ 10 * N1max :=
          Nat.mul_le_mul_right N1max (pow_add_pow_le (by omega) (by omega) (by omega))
  · rw [getD_map_range_ts _ 0 j.isLt, hq1_eq j, hs_eq j, heps_eq]
    dsimp only [P'j, D']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hD1_ne_q, hΔα_nat_ne, hmz_nat_ne, hDM_ne_q]
    ring

/-- Unconditional common-denominator bound across one step of `twoSinksStep`. -/
theorem twoSinksStep_commonDen (M : RatTable) (maskα : List Bool) (st : List Bool × List ℚ)
    {Dmax Nmax : ℕ} (hcd : HasCommonDenBound M.numRows st.2 Dmax Nmax) :
    let G := twoSinksGrowthFactor M
    let next := twoSinksStep (M, maskα) st
    next.1.length = M.numRows ∧
      HasCommonDenBound M.numRows next.2 (Dmax * G ^ 17) (G ^ 22 * Nmax) := by
  intro G next
  let n := M.numRows
  let L := (RatTable.enc M).length
  let DmaxM := 2 ^ (n * n * L)
  let B₀ := 2 ^ ((n * n + 1) * L)
  let C₀ := n.factorial * (B₀ + 1) ^ n
  have hG16 : 16 ≤ G := twoSinksGrowthFactor_ge_16 M
  have hG17_pos : 1 ≤ G ^ 17 := Nat.one_le_pow 17 G (by omega)
  have hG22_pos : 1 ≤ G ^ 22 := Nat.one_le_pow 22 G (by omega)
  let mα := maskNorm n maskα
  let mβ := maskNorm n st.1
  let qn := vecNorm n st.2
  have hkeep : mβ.length = n ∧ HasCommonDenBound n qn (Dmax * G ^ 17) (G ^ 22 * Nmax) := by
    obtain ⟨_, D, hDpos, hDle, hP⟩ := hcd
    refine ⟨maskNorm_length n st.1, vecNorm_length n st.2, D, hDpos,
      hDle.trans (Nat.le_mul_of_pos_right Dmax hG17_pos), fun j ↦ ?_⟩
    obtain ⟨P, hPle, hqeq⟩ := hP j
    refine ⟨P, hPle.trans (Nat.le_mul_of_pos_left Nmax hG22_pos), ?_⟩
    dsimp only [qn]
    rw [vecNorm_getD _ _ j.isLt, hqeq]
  have hnext_def : next = twoSinksStep (M, maskα) st := rfl
  rw [hnext_def]
  unfold twoSinksStep
  dsimp only
  split_ifs with hbad
  · exact hkeep
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true,
      not_or, not_le, not_exists, not_and, Bool.not_eq_false] at hbad
    obtain ⟨⟨⟨⟨⟨hα_pos_s, hβ_pos_s⟩, hsd_gt1⟩, hadj_pos⟩, hsinkα_b⟩, hsinkβ_b⟩ := hbad
    let α := finsetOfMask n mα
    let β := finsetOfMask n mβ
    have hα_pos : 0 < (toSquareMatrix M).principalMinor α :=
      (principalMinorSign_pos_iff M mα).mp hα_pos_s
    have hβ_pos : 0 < (toSquareMatrix M).principalMinor β :=
      (principalMinorSign_pos_iff M mβ).mp hβ_pos_s
    have hCα_det : (complementaryMatrix α (toSquareMatrix M)).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hα_pos)
    have hCβ_det : (complementaryMatrix β (toSquareMatrix M)).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hβ_pos)
    have hCα_tab : (toSquareMatrix (complementaryTable M mα)).det ≠ 0 := by
      rwa [toSquareMatrix_complementaryTable M mα]
    have hCβ_tab : (toSquareMatrix (complementaryTable M mβ)).det ≠ 0 := by
      rwa [toSquareMatrix_complementaryTable M mβ]
    obtain ⟨D_M, hDM_pos, hDM_le, _, hlift⟩ := ratTable_global_integer_lift M
    obtain ⟨Aα, hAα_bd, hAα_eq, hΔα_bd, hAdjα_bd, hα_inv_fn⟩ := hlift α
    obtain ⟨hΔα_ne, hα_inv⟩ := hα_inv_fn hCα_det
    obtain ⟨Aβ, hAβ_bd, hAβ_eq, hΔβ_bd, hAdjβ_bd, hβ_inv_fn⟩ := hlift β
    obtain ⟨hΔβ_ne, hβ_inv⟩ := hβ_inv_fn hCβ_det
    obtain ⟨hG16', hn_le_G, hDmaxM_le_G, hB0_le_G, hC0_le_G⟩ := growthFactor_bounds M
    have hDM_le_G : D_M ≤ G := hDM_le.trans hDmaxM_le_G
    have hn_le_G' : n ≤ G := by omega
    have hDM_ne_q : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDM_pos.ne'
    have hΔα_ne_q : (Aα.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔα_ne
    have hΔβ_ne_q : (Aβ.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔβ_ne
    -- Unfold `twoSinksStepInner` and track every intermediate rational vector.
    unfold twoSinksStepInner
    dsimp only
    rw [maskNorm_idem n maskα, maskNorm_idem n st.1, vecNorm_idem n st.2]
    let sdMask := maskSymmDiff n mα mβ
    let sdIdxs := selectedIndices n sdMask
    have hsd_pos : 0 < sdIdxs.length := by dsimp only [sdIdxs, sdMask, mα, mβ, n]; omega
    let i0 := sdIdxs.getD 0 0
    have hi0_lt : i0 < n := by
      have hm : sdIdxs[0]'hsd_pos ∈ sdIdxs := List.getElem_mem hsd_pos
      simpa only [i0, List.getD_eq_getElem _ _ hsd_pos] using selectedIndices_lt hm
    let i0Fin : Fin n := ⟨i0, hi0_lt⟩
    let cα := complementaryTable M mα
    let cβ := complementaryTable M mβ
    let v0 := (List.range n).map fun r ↦ cα.entry r i0
    let w0 := ratSolveVec cβ v0
    let kInt : ℤ := 2 + (ratAbsSumList w0).floor
    let kRat : ℚ := (kInt : ℚ)
    let eCompl := (List.range n).map fun j ↦ if sdMask.getD j false then (0 : ℚ) else 1
    let a := ratListMulVec cβ eCompl
    let v := (List.range n).map fun j ↦ v0.getD j 0 + kRat * a.getD j 0
    let wNeg := (List.range n).map fun j ↦ -(w0.getD j 0 + kRat * eCompl.getD j 0)
    let u := ratSolveVec cβ qn
    rcases hopt1 : findMinRatioIdx n u wNeg with _ | k
    · simp only [Option.elim_none]; exact hkeep
    · simp only [Option.elim_some]
      obtain ⟨hk_lt, hwNeg_k_pos, _⟩ := findMinRatioIdx_some hopt1
      let kFin : Fin n := ⟨k, hk_lt⟩
      -- Representation of `v0`: `v0[r] = Aα r i0Fin / D_M`.
      have hv0_eq : ∀ r : Fin n, v0.getD r.val 0 = (Aα r i0Fin : ℚ) / (D_M : ℚ) := by
        intro r
        rw [getD_map_range_ts _ 0 r.isLt]
        have h1 : cα.entry r.val i0 = complementaryMatrix α (toSquareMatrix M) r i0Fin :=
          congrFun (congrFun (toSquareMatrix_complementaryTable M mα) r) i0Fin
        rw [h1, ← hAα_eq r i0Fin, mul_div_cancel_left₀ _ hDM_ne_q]
      -- Representation of `w0`: `w0[j] = W0_int j / Δβ` (with `D_M` canceling).
      let W0_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, Aβ.adjugate j r * Aα r i0Fin
      have hW0_bd : ∀ j, (W0_int j).natAbs ≤ G ^ 3 := by
        intro j
        have h1 := natAbs_fin_sum_le (fun r ↦ Aβ.adjugate j r * Aα r i0Fin) (C₀ * B₀) fun r ↦ by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hAdjβ_bd j r) (hAα_bd r i0Fin)
        calc (W0_int j).natAbs ≤ n * (C₀ * B₀) := h1
          _ ≤ G * (G * G) := Nat.mul_le_mul hn_le_G' (Nat.mul_le_mul hC0_le_G hB0_le_G)
          _ = G ^ 3 := by ring
      have hw0_len_eq := ratSolveVec_complementaryTable hCβ_det v0
      have hw0_eq : ∀ j : Fin n, w0.getD j.val 0 = (W0_int j : ℚ) / (Aβ.det : ℚ) := by
        intro j
        have h1 := congrFun hw0_len_eq.2 j
        simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
        rw [h1]
        have hsum :
            ∑ r : Fin n, (complementaryMatrix β (toSquareMatrix M))⁻¹ j r * v0.getD r.val 0 =
            ∑ r : Fin n, ((Aβ.adjugate j r * Aα r i0Fin : ℤ) : ℚ) / (Aβ.det : ℚ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hβ_inv j r, hv0_eq r]
          simp only [Int.cast_mul, Int.cast_natCast]
          field_simp [hDM_ne_q, hΔβ_ne_q]
        change ∑ r : Fin n, (complementaryMatrix β (toSquareMatrix M))⁻¹ j r * v0.getD r.val 0 = _
        rw [hsum, ← Finset.sum_div]
        simp only [W0_int, Int.cast_sum, Int.cast_mul]
      -- Bounds on `kInt = 2 + ⌊∑ |w0|⌋`.
      have hw0_abs_eq : ratAbsSumList w0 = ∑ j : Fin n, |w0.getD j.val 0| :=
        ratAbsSumList_eq_fin_sum hw0_len_eq.1
      have ⟨hkInt_ge2, hkInt_gt, hkInt_bd⟩ :=
        int_floor_add_two_bound hΔβ_ne hw0_eq hW0_bd
      have hkInt_le : kInt.natAbs ≤ G ^ 5 := by
        have h1 : kInt.natAbs ≤ 2 + n * G ^ 3 := by rwa [← hw0_abs_eq] at hkInt_bd
        calc kInt.natAbs ≤ 2 + n * G ^ 3 := h1
          _ ≤ G ^ 1 + G ^ 4 := by
              rw [pow_one, show G ^ 4 = G * G ^ 3 by ring]
              exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn_le_G')
          _ ≤ G ^ 5 := pow_add_pow_le (by omega) (by omega) (by omega)
      -- Representation of `w = w0 + kRat • eCompl` and `kFin ∈ α ∆ β`.
      let eComplInt : Fin n → ℤ := fun j ↦ if sdMask.getD j.val false then 0 else 1
      let W_int : Fin n → ℤ := fun j ↦ W0_int j + kInt * Aβ.det * eComplInt j
      have heCompl_eq : ∀ j : Fin n, eCompl.getD j.val 0 = (eComplInt j : ℚ) := by
        intro j
        rw [getD_map_range_ts _ 0 j.isLt]
        dsimp only [eComplInt]; split_ifs <;> simp
      have hwNeg_eq : ∀ j : Fin n, wNeg.getD j.val 0 = -((W_int j : ℚ) / (Aβ.det : ℚ)) := by
        intro j
        rw [getD_map_range_ts _ 0 j.isLt, hw0_eq j, heCompl_eq j]
        dsimp only [W_int, kRat]
        simp only [Int.cast_add, Int.cast_mul]
        field_simp [hΔβ_ne_q]
      have hW_bd : ∀ j : Fin n, (W_int j).natAbs ≤ G ^ 7 := by
        intro j
        have he_bd : (eComplInt j).natAbs ≤ 1 := by dsimp only [eComplInt]; split_ifs <;> decide
        calc (W_int j).natAbs
            ≤ (W0_int j).natAbs + (kInt * Aβ.det * eComplInt j).natAbs := Int.natAbs_add_le _ _
          _ = (W0_int j).natAbs + kInt.natAbs * Aβ.det.natAbs * (eComplInt j).natAbs := by
              simp [Int.natAbs_mul]
          _ ≤ G ^ 3 + G ^ 6 := by
              rw [show G ^ 6 = G ^ 5 * G * 1 by ring]
              refine Nat.add_le_add (hW0_bd j) (Nat.mul_le_mul
                (Nat.mul_le_mul hkInt_le (hΔβ_bd.trans hC0_le_G)) he_bd)
          _ ≤ G ^ 7 := pow_add_pow_le (by omega) (by omega) (by omega)
      -- Representation of `v`: `v[j] = V_int j / D_M`.
      let A_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, Aβ j r * eComplInt r
      let V_int : Fin n → ℤ := fun j ↦ Aα j i0Fin + kInt * A_int j
      have ha_eq : ∀ j : Fin n, a.getD j.val 0 = (A_int j : ℚ) / (D_M : ℚ) := by
        intro j
        have h1 := congrFun (ratListMulVec_complementaryTable M mβ eCompl).2 j
        simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
        rw [h1]
        have hsum :
            ∑ r : Fin n, complementaryMatrix β (toSquareMatrix M) j r * eCompl.getD r.val 0 =
            ∑ r : Fin n, ((Aβ j r * eComplInt r : ℤ) : ℚ) / (D_M : ℚ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [heCompl_eq r, Int.cast_mul, ← hAβ_eq j r]
          field_simp [hDM_ne_q]
        change ∑ r : Fin n, complementaryMatrix β (toSquareMatrix M) j r * eCompl.getD r.val 0 = _
        rw [hsum, ← Finset.sum_div]
        simp only [A_int, Int.cast_sum, Int.cast_mul]
      have hv_eq : ∀ j : Fin n, v.getD j.val 0 = (V_int j : ℚ) / (D_M : ℚ) := by
        intro j
        rw [getD_map_range_ts _ 0 j.isLt, hv0_eq j, ha_eq j]
        dsimp only [V_int, kRat]
        simp only [Int.cast_add, Int.cast_mul]
        ring
      have hV_bd : ∀ j : Fin n, (V_int j).natAbs ≤ G ^ 8 := by
        intro j
        have hA_bd : (A_int j).natAbs ≤ G ^ 2 := by
          have h1 := natAbs_fin_sum_le (fun r ↦ Aβ j r * eComplInt r) B₀ fun r ↦ by
            have he : (eComplInt r).natAbs ≤ 1 := by dsimp only [eComplInt]; split_ifs <;> decide
            rw [Int.natAbs_mul]
            simpa only [mul_one] using Nat.mul_le_mul (hAβ_bd j r) he
          calc (A_int j).natAbs ≤ n * B₀ := h1
            _ ≤ G * G := Nat.mul_le_mul hn_le_G' hB0_le_G
            _ = G ^ 2 := by ring
        calc (V_int j).natAbs
            ≤ (Aα j i0Fin).natAbs + (kInt * A_int j).natAbs := Int.natAbs_add_le _ _
          _ = (Aα j i0Fin).natAbs + kInt.natAbs * (A_int j).natAbs := by rw [Int.natAbs_mul]
          _ ≤ G ^ 1 + G ^ 7 := by
              rw [pow_one, show G ^ 7 = G ^ 5 * G ^ 2 by ring]
              exact Nat.add_le_add ((hAα_bd j i0Fin).trans hB0_le_G)
                (Nat.mul_le_mul hkInt_le hA_bd)
          _ ≤ G ^ 8 := pow_add_pow_le (by omega) (by omega) (by omega)
      -- Representation of `u = 𝒞(β, M)⁻¹ *ᵥ qn`: `u[j] = U_int j / (D * Δβ)`.
      obtain ⟨_, D, hDpos, hDle, hP⟩ := hcd
      classical
      choose P hPle hPeq using hP
      have hD_ne_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      let U_int : Fin n → ℤ := fun j ↦ ∑ r : Fin n, (D_M : ℤ) * Aβ.adjugate j r * P r
      have hu_eq : ∀ j : Fin n, u.getD j.val 0 = (U_int j : ℚ) / ((D : ℚ) * (Aβ.det : ℚ)) := by
        intro j
        have h1 := congrFun (ratSolveVec_complementaryTable hCβ_det qn).2 j
        simp only [vecOfList_apply, Matrix.mulVec, dotProduct] at h1
        rw [h1]
        have hsum :
            ∑ r : Fin n, (complementaryMatrix β (toSquareMatrix M))⁻¹ j r * qn.getD r.val 0 =
            ∑ r : Fin n, (((D_M : ℤ) * Aβ.adjugate j r * P r : ℤ) : ℚ) /
              ((D : ℚ) * (Aβ.det : ℚ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [qn]
          rw [hβ_inv j r, vecNorm_getD _ _ r.isLt, hPeq r]
          simp only [Int.cast_mul, Int.cast_natCast]
          field_simp [hD_ne_q, hΔβ_ne_q]
        change ∑ r : Fin n, (complementaryMatrix β (toSquareMatrix M))⁻¹ j r * qn.getD r.val 0 = _
        rw [hsum, ← Finset.sum_div]
        simp only [U_int, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have hU_bd : ∀ j : Fin n, (U_int j).natAbs ≤ G ^ 3 * Nmax := by
        intro j
        have h1 := natAbs_fin_sum_le (fun r ↦ (D_M : ℤ) * Aβ.adjugate j r * P r)
            (G * G * Nmax) fun r ↦ by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul (Nat.mul_le_mul hDM_le_G ((hAdjβ_bd j r).trans hC0_le_G)) (hPle r)
        calc (U_int j).natAbs ≤ n * (G * G * Nmax) := h1
          _ ≤ G * (G * G * Nmax) := Nat.mul_le_mul_right _ hn_le_G'
          _ = G ^ 3 * Nmax := by ring
      -- `t = u[k] / wNeg[k] = U_int k / (D * (-W_int k))` (`Δβ` cancels!).
      have hWk_ne : W_int kFin ≠ 0 := by
        intro h0
        have hw0k : wNeg.getD k 0 = 0 := by rw [hwNeg_eq kFin, h0]; simp
        linarith
      let sgnW : ℤ := if -(W_int kFin) < 0 then -1 else 1
      have hsgnW_mul : sgnW * (-(W_int kFin)) = ((W_int kFin).natAbs : ℤ) := by
        dsimp only [sgnW]
        cases h : -(W_int kFin) with
        | ofNat m =>
          have h1 : (W_int kFin).natAbs = m := by
            have : (-(W_int kFin)).natAbs = m := by rw [h]; rfl
            rwa [Int.natAbs_neg] at this
          simp [h1]
        | negSucc m =>
          have h1 : (W_int kFin).natAbs = m + 1 := by
            have : (-(W_int kFin)).natAbs = m + 1 := by rw [h]; rfl
            rwa [Int.natAbs_neg] at this
          simp [h1]
      have hsgnW_abs : sgnW.natAbs = 1 := by dsimp only [sgnW]; split_ifs <;> decide
      have hWk_pos : 0 < (W_int kFin).natAbs := Int.natAbs_pos.mpr hWk_ne
      have hWk_ne_q : (-(W_int kFin) : ℚ) ≠ 0 := by
        exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hWk_ne)
      have ht_eq : u.getD k 0 / wNeg.getD k 0 =
          ((sgnW * U_int kFin : ℤ) : ℚ) / ((D * (W_int kFin).natAbs : ℕ) : ℚ) := by
        rw [hu_eq kFin, hwNeg_eq kFin]
        have hnum_cast : (sgnW : ℚ) * (-(W_int kFin : ℚ)) = ((W_int kFin).natAbs : ℚ) := by
          rw [← Int.cast_neg, ← Int.cast_mul, hsgnW_mul, Int.cast_natCast]
        have hWk_nat_ne : ((W_int kFin).natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hWk_pos.ne'
        simp only [Int.cast_mul, Nat.cast_mul]
        have h1 : (U_int kFin : ℚ) / ((D : ℚ) * (Aβ.det : ℚ)) /
            -((W_int kFin : ℚ) / (Aβ.det : ℚ)) =
            (U_int kFin : ℚ) / ((D : ℚ) * (-(W_int kFin : ℚ))) := by
          field_simp [hD_ne_q, hΔβ_ne_q, hWk_ne_q]
        rw [h1]
        rw [div_eq_div_iff (mul_ne_zero hD_ne_q hWk_ne_q) (mul_ne_zero hD_ne_q hWk_nat_ne)]
        calc
          (U_int kFin : ℚ) * ((D : ℚ) * ((W_int kFin).natAbs : ℚ))
            = (U_int kFin : ℚ) * ((D : ℚ) * ((sgnW : ℚ) * (-(W_int kFin : ℚ)))) := by
                rw [hnum_cast]
          _ = (sgnW : ℚ) * (U_int kFin : ℚ) * ((D : ℚ) * -(W_int kFin : ℚ)) := by ring
      -- Common denominator for `q1 = qn + t • v`: `D1 = D * |W_k| * D_M ≤ Dmax * G^8`.
      let tVal := u.getD k 0 / wNeg.getD k 0
      let q1 := (List.range n).map fun j ↦ qn.getD j 0 + tVal * v.getD j 0
      let D1 : ℕ := D * (W_int kFin).natAbs * D_M
      have hD1_pos : 0 < D1 := Nat.mul_pos (Nat.mul_pos hDpos hWk_pos) hDM_pos
      have hD1_le : D1 ≤ Dmax * G ^ 8 := by
        calc D1 ≤ Dmax * G ^ 7 * G := Nat.mul_le_mul (Nat.mul_le_mul hDle (hW_bd kFin)) hDM_le_G
          _ = Dmax * G ^ 8 := by ring
      let P1 : Fin n → ℤ := fun j ↦
        P j * ((W_int kFin).natAbs : ℤ) * (D_M : ℤ) + sgnW * U_int kFin * V_int j
      have hP1_bd : ∀ j : Fin n, (P1 j).natAbs ≤ G ^ 12 * Nmax := by
        intro j
        calc (P1 j).natAbs
            ≤ (P j * ((W_int kFin).natAbs : ℤ) * (D_M : ℤ)).natAbs +
                (sgnW * U_int kFin * V_int j).natAbs := Int.natAbs_add_le _ _
          _ = (P j).natAbs * (W_int kFin).natAbs * D_M +
                sgnW.natAbs * (U_int kFin).natAbs * (V_int j).natAbs := by
              simp only [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ Nmax * G ^ 7 * G + 1 * (G ^ 3 * Nmax) * G ^ 8 := by
              rw [hsgnW_abs]
              refine Nat.add_le_add
                (Nat.mul_le_mul (Nat.mul_le_mul (hPle j) (hW_bd kFin)) hDM_le_G)
                (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hU_bd kFin)) (hV_bd j))
          _ = (G ^ 8 + G ^ 11) * Nmax := by ring
          _ ≤ G ^ 12 * Nmax :=
              Nat.mul_le_mul_right Nmax (pow_add_pow_le (by omega) (by omega) (by omega))
      have hq1_eq : ∀ j : Fin n, q1.getD j.val 0 = (P1 j : ℚ) / (D1 : ℚ) := by
        intro j
        dsimp only [q1]
        rw [getD_map_range_ts _ 0 j.isLt]
        dsimp only [qn]
        rw [vecNorm_getD _ _ j.isLt, hPeq j, hv_eq j]
        dsimp only [tVal]
        rw [ht_eq]
        dsimp only [P1, D1]
        have hWk_nat_ne : ((W_int kFin).natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hWk_pos.ne'
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        field_simp [hD_ne_q, hWk_nat_ne, hDM_ne_q]
      have hq1_cd : HasCommonDenBound n q1 (Dmax * G ^ 8) (G ^ 12 * Nmax) :=
        ⟨by rw [List.length_map, List.length_range], D1, hD1_pos, hD1_le,
          fun j ↦ ⟨P1 j, hP1_bd j, hq1_eq j⟩⟩
      -- Second stage via `twoSinksStep_stage2_commonDen`.
      let mβ' := maskFlip n mβ k
      let ones := (List.range n).map fun _ ↦ (1 : ℚ)
      let s := ratListMulVec (complementaryTable M mβ') ones
      let uα := ratSolveVec cα q1
      rcases hopt2 : findMinRatioIdx n uα ones with _ | jmin
      · simp only [Option.elim_none]; exact hkeep
      · simp only [Option.elim_some]
        obtain ⟨hjmin_lt, _, _⟩ := findMinRatioIdx_some hopt2
        have hstage2 := twoSinksStep_stage2_commonDen M mα mβ' q1 hCα_det hq1_cd hjmin_lt
        dsimp only at hstage2
        have hD_eq : Dmax * G ^ 8 * G ^ 9 = Dmax * G ^ 17 := by ring
        have hN_eq : G ^ 10 * (G ^ 12 * Nmax) = G ^ 22 * Nmax := by ring
        rw [hD_eq, hN_eq] at hstage2
        exact ⟨maskFlip_length n mβ k, hstage2⟩

/-- Polynomial bound on the bit-size of `twoSinksGrowthFactor`. -/
theorem twoSinksGrowthFactor_size_polyBounded :
    PolyBounded (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦
      (encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits) p).length)
      (fun p ↦ (twoSinksGrowthFactor p.1.1).size) := by
  let encIn := encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits)
  have hle : ∀ p : (RatTable × List ℚ) × (List Bool × List Bool),
      (twoSinksGrowthFactor p.1.1).size ≤
        let L := (encIn p).length
        L + 2 + (L * L * L + 2) + ((L * L + 1) * L + 2) +
          (L * L + L * ((L * L + 1) * L + 2) + 4) + 6 := by
    intro p
    let M := p.1.1
    let n := M.numRows
    let LM := (RatTable.enc M).length
    let L := (encIn p).length
    have hLM_le : LM ≤ L :=
      (length_le_encPair_left RatTable.enc (encList encRat) p.1).trans
        (length_le_encPair_left (encPair RatTable.enc (encList encRat)) (encPair encBits encBits) p)
    have hn_le : n ≤ L := (ratTable_square_encoding_bounds M).1.trans hLM_le
    let DmaxM := 2 ^ (n * n * LM)
    let B₀ := 2 ^ ((n * n + 1) * LM)
    let C₀ := n.factorial * (B₀ + 1) ^ n
    have hs1 : (n + 2).size ≤ L + 2 := (Nat.size_le_self _).trans (by omega)
    have hpow_succ_size : ∀ k : ℕ, (2 ^ k + 1).size ≤ k + 2 := fun k ↦ by
      refine Nat.size_le.mpr ?_
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ k + 1 ≤ 2 * 2 ^ k := by omega
      have h3 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have h4 : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hs2 : (DmaxM + 1).size ≤ L * L * L + 2 := by
      have h1 : (DmaxM + 1).size ≤ n * n * LM + 2 := hpow_succ_size (n * n * LM)
      have h2 : n * n * LM ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul hn_le hn_le) hLM_le
      omega
    have hs3 : (B₀ + 1).size ≤ (L * L + 1) * L + 2 := by
      have h1 : (B₀ + 1).size ≤ (n * n + 1) * LM + 2 := hpow_succ_size ((n * n + 1) * LM)
      have h2 : (n * n + 1) * LM ≤ (L * L + 1) * L :=
        Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hn_le hn_le) 1) hLM_le
      omega
    have hs4 : (C₀ + 1).size ≤ L * L + L * ((L * L + 1) * L + 2) + 4 := by
      have hC0_pos : 1 ≤ C₀ := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos _))
      have hadd : (C₀ + 1).size ≤ C₀.size + 1 := by
        refine Nat.size_le.mpr ?_
        have hlt : C₀ < 2 ^ C₀.size := Nat.lt_size_self C₀
        have h2 : 2 ^ (C₀.size + 1) = 2 * 2 ^ C₀.size := by rw [Nat.pow_succ]; ring
        omega
      have hmul : C₀.size ≤ n.factorial.size + ((B₀ + 1) ^ n).size :=
        Nat.size_mul_le n.factorial ((B₀ + 1) ^ n)
      have hfac : n.factorial.size ≤ n * n + 1 := by
        have h1 : n.factorial.size ≤ n * n.size + 1 := Nat.size_factorial_le n
        have h2 : n * n.size ≤ n * n := Nat.mul_le_mul_left n (Nat.size_le_self n)
        omega
      have hpow : ((B₀ + 1) ^ n).size ≤ n * (B₀ + 1).size + 1 := Nat.size_pow_le (B₀ + 1) n
      have hnn : n * n ≤ L * L := Nat.mul_le_mul hn_le hn_le
      have hnb : n * (B₀ + 1).size ≤ L * ((L * L + 1) * L + 2) := Nat.mul_le_mul hn_le hs3
      omega
    have hG_eq : twoSinksGrowthFactor p.1.1 = (n + 2) * (DmaxM + 1) * (B₀ + 1) * (C₀ + 1) := rfl
    rw [hG_eq]
    have hm1 := Nat.size_mul_le ((n + 2) * (DmaxM + 1) * (B₀ + 1)) (C₀ + 1)
    have hm2 := Nat.size_mul_le ((n + 2) * (DmaxM + 1)) (B₀ + 1)
    have hm3 := Nat.size_mul_le (n + 2) (DmaxM + 1)
    change ((n + 2) * (DmaxM + 1) * (B₀ + 1) * (C₀ + 1)).size ≤
      L + 2 + (L * L * L + 2) + ((L * L + 1) * L + 2) +
        (L * L + L * ((L * L + 1) * L + 2) + 4) + 6
    omega
  exact (by growth_poly : PolyBounded (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦
    (encIn p).length) (fun p ↦
      let L := (encIn p).length
      L + 2 + (L * L * L + 2) + ((L * L + 1) * L + 2) +
        (L * L + L * ((L * L + 1) * L + 2) + 4) + 6)).mono hle

end TwoSinksCommonDen

end Papers.arxiv_2110_05644
