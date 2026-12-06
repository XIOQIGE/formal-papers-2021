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

public import Papers.arxiv_2110_05644.PolyTimeTwoSinks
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
# Polynomial-time two-sinks reduction and correctness (Lemma 9 and repaired Lemma 10)

Defines `twoSinksExtract` and the full iterated reduction `twoSinksToPV1`, proves its genuine
multi-tape Turing machine polynomial-time computability (`twoSinksToPV1_computableInPolyTime`),
and proves exact mathematical correctness (`twoSinksStep_spec` and `twoSinksToPV1_spec`) for
**Lemma 9** (`main.tex` L1083–1102) and repaired **Lemma 10 (`lem:newsink`, `main.tex` L1092–1136)**
of Gordon–Shu (`arXiv:2110.05644`).

## Main definitions

* `twoSinksExtract`: extracts a `(PV1)` witness from `(M, maskα, maskβ)` by checking `α`, `β`, and
  all single flips `β ∆ {k}` for `k ∈ α ∆ β`.
* `twoSinksToPV1`: iterates `twoSinksStep` `M.numRows` times and calls `twoSinksExtract`.

## Main results

* `twoSinksToPV1_computableInPolyTime`: `ComputableInPolyTime twoSinksToPV1 ... encBits`, proved
  via the unconditional common-denominator invariant `twoSinksStep_commonDen`.
* `twoSinksStep_spec`: one step of `twoSinksStep` maintains both `α` and `β' = β ∆ {k}` as sinks
  while decrementing `|α ∆ β|` by `1`.
* `twoSinksToPV1_spec`: exact `(PV1)` witness correctness of `twoSinksToPV1` given two distinct
  sinks `α ≠ β` for `(M, q)`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

/-- Extract a `(PV1)` witness from `(M, maskα, maskβ)` by checking `maskα`, `maskβ`, and all
single flips `maskFlip n maskβ k` for `k ∈ α ∆ β`. -/
@[expose] def twoSinksExtract (M : RatTable) (maskα maskβ : List Bool) : List Bool :=
  let n := M.numRows
  let mα := maskNorm n maskα
  let mβ := maskNorm n maskβ
  if principalMinorSign M mα ≤ 0 then mα
  else if principalMinorSign M mβ ≤ 0 then mβ
  else
    let sd := selectedIndices n (maskSymmDiff n mα mβ)
    (sd.find? fun k ↦ decide (principalMinorSign M (maskFlip n mβ k) ≤ 0)).elim mβ
      fun k ↦ maskFlip n mβ k

/-- **Lemma 9 (`main.tex` L1083–1102) + repaired Lemma 10 (`main.tex` L1092–1136)** executable
algorithm converting two distinct sinks `(α, β)` of `(M, q)` into a `(PV1)` non-positive principal
minor. -/
@[expose] def twoSinksToPV1 (p : (RatTable × List ℚ) × (List Bool × List Bool)) : List Bool :=
  let M := p.1.1
  let q := p.1.2
  let mα := maskNorm M.numRows p.2.1
  let final := (twoSinksStep (M, mα))^[M.numRows] (maskNorm M.numRows p.2.2, vecNorm M.numRows q)
  twoSinksExtract M mα final.1

section TwoSinksPolyTime

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

private theorem twoSinksExtract_poly :
    ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List Bool ↦ twoSinksExtract p.1.1 p.1.2 p.2)
      (encPair (encPair RatTable.enc encBits) encBits) encBits := by
  let encA := encPair (encPair RatTable.enc encBits) encBits
  have hM : ComputableInPolyTime (fun p : (RatTable × List Bool) × List Bool ↦ p.1.1)
      encA RatTable.enc := (fst _ _).comp (fst _ _)
  have hmα0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × List Bool ↦ p.1.2)
      encA encBits := (snd _ _).comp (fst _ _)
  have hmβ0 : ComputableInPolyTime (fun p : (RatTable × List Bool) × List Bool ↦ p.2)
      encA encBits := snd _ _
  have hnr : ComputableInPolyTime (fun p : (RatTable × List Bool) × List Bool ↦ p.1.1.numRows)
      encA encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  have hmα := maskNorm_poly hnr hmα0
  have hmβ := maskNorm_poly hnr hmβ0
  have hc1 := intBin_le' (principalMinorSign_poly hM hmα) (.const 0)
  have hc2 := intBin_le' (principalMinorSign_poly hM hmβ) (.const 0)
  have hsd := selectedIndices_poly hnr (maskSymmDiff_poly hnr hmα hmβ)
  have hfind : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List Bool ↦
        (selectedIndices p.1.1.numRows
          (maskSymmDiff p.1.1.numRows (maskNorm p.1.1.numRows p.1.2)
            (maskNorm p.1.1.numRows p.2))).find? fun k ↦
          decide (principalMinorSign p.1.1
            (maskFlip p.1.1.numRows (maskNorm p.1.1.numRows p.2) k) ≤ 0))
      encA (encOption encUnary) := by
    refine findWithInput hsd ?_
    exact intBin_le'
      (principalMinorSign_poly (hM.comp (fst encA encUnary))
        (maskFlip_poly (hnr.comp (fst encA encUnary)) (hmβ.comp (fst encA encUnary))
          (snd encA encUnary)))
      (.const 0)
  have hflip : ComputableInPolyTime
      (fun q : ((RatTable × List Bool) × List Bool) × ℕ ↦
        maskFlip q.1.1.1.numRows (maskNorm q.1.1.1.numRows q.1.2) q.2)
      (encPair encA encUnary) encBits :=
    maskFlip_poly (hnr.comp (fst encA encUnary)) (hmβ.comp (fst encA encUnary)) (snd encA encUnary)
  have helse : ComputableInPolyTime
      (fun p : (RatTable × List Bool) × List Bool ↦
        ((selectedIndices p.1.1.numRows
            (maskSymmDiff p.1.1.numRows (maskNorm p.1.1.numRows p.1.2)
              (maskNorm p.1.1.numRows p.2))).find? fun k ↦
            decide (principalMinorSign p.1.1
              (maskFlip p.1.1.numRows (maskNorm p.1.1.numRows p.2) k) ≤ 0)).elim
          (maskNorm p.1.1.numRows p.2)
          fun k ↦ maskFlip p.1.1.numRows (maskNorm p.1.1.numRows p.2) k)
      encA encBits :=
    optionElimWithInput (encB := encUnary) hfind hmβ hflip
  exact (hc1.ite hmα (hc2.ite hmβ helse)).of_enc_eq fun p ↦ by simp [twoSinksExtract]

/-- **Lemma 9 (`main.tex` L1083–1102) + repaired Lemma 10 (`main.tex` L1092–1136)** runs in
polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem twoSinksToPV1_computableInPolyTime :
    ComputableInPolyTime twoSinksToPV1
      (encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits)) encBits := by
  let encIn := encPair (encPair RatTable.enc (encList encRat)) (encPair encBits encBits)
  let encPar := encPair RatTable.enc encBits
  let encSt := encPair encBits (encList encRat)
  have hM : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.1)
      encIn RatTable.enc := (fst _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.2)
      encIn (encList encRat) := (snd _ _).comp (fst _ _)
  have hmα0 : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.2.1)
      encIn encBits := (fst _ _).comp (snd _ _)
  have hmβ0 : ComputableInPolyTime (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.2.2)
      encIn encBits := (snd _ _).comp (snd _ _)
  have hnr : ComputableInPolyTime
      (fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦ p.1.1.numRows) encIn encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  have hmα := maskNorm_poly hnr hmα0
  have hmβ := maskNorm_poly hnr hmβ0
  have hqn := vecNorm_poly hnr hq
  have hG_size := twoSinksGrowthFactor_size_polyBounded
  let sizeBound : (RatTable × List ℚ) × (List Bool × List Bool) → ℕ := fun p ↦
    let L := (encIn p).length
    let sG := (twoSinksGrowthFactor p.1.1).size
    2 * L + 1 + L * (2 * (2 * (2 * L + 22 * L * sG + 2) + (L + 17 * L * sG + 2) + 3) + 1)
  have hpoly_bound : PolyBounded (fun p ↦ (encIn p).length) sizeBound := by
    dsimp only [sizeBound]
    growth_poly [hG_size]
  have hiter := (iterateWith_spec
    (encPar := encPar) (encState := encSt)
    (par := fun p : (RatTable × List ℚ) × (List Bool × List Bool) ↦
      (p.1.1, maskNorm p.1.1.numRows p.2.1))
    (count := fun p ↦ p.1.1.numRows)
    (init := fun p ↦ (maskNorm p.1.1.numRows p.2.2, vecNorm p.1.1.numRows p.1.2))
    (step := twoSinksStep)
    (hM.prod hmα) hnr (hmβ.prod hqn) twoSinksStep_poly
    (fun p t st ↦
      st.1.length = p.1.1.numRows ∧
        HasCommonDenBound p.1.1.numRows st.2
          (2 ^ (encList encRat p.1.2).length * (twoSinksGrowthFactor p.1.1) ^ (17 * t))
          ((twoSinksGrowthFactor p.1.1) ^ (22 * t) * 2 ^ (2 * (encList encRat p.1.2).length)))
    (fun p ↦ by
      refine ⟨maskNorm_length _ _, ?_⟩
      change HasCommonDenBound p.1.1.numRows
        ((List.range p.1.1.numRows).map fun j ↦ p.1.2.getD j 0) _ _
      simpa only [mul_zero, pow_zero, mul_one, one_mul] using
        hasCommonDenBound_init p.1.1.numRows p.1.2)
    (fun p t st _ ⟨_, hcd⟩ ↦ by
      have hnext := twoSinksStep_commonDen p.1.1 (maskNorm p.1.1.numRows p.2.1) st hcd
      refine ⟨hnext.1, ?_⟩
      have hD : 2 ^ (encList encRat p.1.2).length * (twoSinksGrowthFactor p.1.1) ^ (17 * (t + 1)) =
          2 ^ (encList encRat p.1.2).length * (twoSinksGrowthFactor p.1.1) ^ (17 * t) *
            (twoSinksGrowthFactor p.1.1) ^ 17 := by
        have h17 : 17 * (t + 1) = 17 * t + 17 := by omega
        rw [h17, pow_add, mul_assoc]
      have hN : (twoSinksGrowthFactor p.1.1) ^ (22 * (t + 1)) *
            2 ^ (2 * (encList encRat p.1.2).length) =
          (twoSinksGrowthFactor p.1.1) ^ 22 *
            ((twoSinksGrowthFactor p.1.1) ^ (22 * t) *
              2 ^ (2 * (encList encRat p.1.2).length)) := by
        have h22 : 22 * (t + 1) = 22 + 22 * t := by omega
        rw [h22, pow_add, mul_assoc]
      rw [hD, hN]
      exact hnext.2)
    hpoly_bound
    (fun p t st ht ⟨hlen, hcd⟩ ↦ by
      let L := (encIn p).length
      let Lq := (encList encRat p.1.2).length
      let sG := (twoSinksGrowthFactor p.1.1).size
      have hLq_le : Lq ≤ L :=
        (length_le_encPair_right RatTable.enc (encList encRat) p.1).trans
          (length_le_encPair_left (encPair RatTable.enc (encList encRat))
            (encPair encBits encBits) p)
      have hn_le : p.1.1.numRows ≤ L :=
        (ratTable_square_encoding_bounds p.1.1).1.trans
          ((length_le_encPair_left RatTable.enc (encList encRat) p.1).trans
            (length_le_encPair_left (encPair RatTable.enc (encList encRat))
              (encPair encBits encBits) p))
      have hD_sz : (2 ^ Lq * (twoSinksGrowthFactor p.1.1) ^ (17 * t)).size ≤
          L + 17 * L * sG + 2 := by
        have hm := Nat.size_mul_le (2 ^ Lq) ((twoSinksGrowthFactor p.1.1) ^ (17 * t))
        have hp1 : (2 ^ Lq).size ≤ Lq + 1 := by rw [Nat.size_pow]
        have hp2 : ((twoSinksGrowthFactor p.1.1) ^ (17 * t)).size ≤ (17 * t) * sG + 1 :=
          Nat.size_pow_le _ _
        have ht_le : (17 * t) * sG ≤ 17 * L * sG :=
          Nat.mul_le_mul_right sG (Nat.mul_le_mul_left 17 (ht.trans hn_le))
        omega
      have hN_sz : ((twoSinksGrowthFactor p.1.1) ^ (22 * t) * 2 ^ (2 * Lq)).size ≤
          2 * L + 22 * L * sG + 2 := by
        have hm := Nat.size_mul_le ((twoSinksGrowthFactor p.1.1) ^ (22 * t)) (2 ^ (2 * Lq))
        have hp1 : (2 ^ (2 * Lq)).size ≤ 2 * Lq + 1 := by rw [Nat.size_pow]
        have hp2 : ((twoSinksGrowthFactor p.1.1) ^ (22 * t)).size ≤ (22 * t) * sG + 1 :=
          Nat.size_pow_le _ _
        have ht_le : (22 * t) * sG ≤ 22 * L * sG :=
          Nat.mul_le_mul_right sG (Nat.mul_le_mul_left 22 (ht.trans hn_le))
        omega
      have hvec_len : (encList encRat st.2).length ≤
          p.1.1.numRows *
            (2 * (2 * ((twoSinksGrowthFactor p.1.1) ^ (22 * t) * 2 ^ (2 * Lq)).size +
              (2 ^ Lq * (twoSinksGrowthFactor p.1.1) ^ (17 * t)).size + 3) + 1) :=
        length_encList_encRat_of_commonDen hcd
      have hlen_pair : (encSt st).length = 2 * st.1.length + 1 + (encList encRat st.2).length := by
        simp [encSt, encBits_apply]
      rw [hlen_pair, hlen]
      have hmul_le : p.1.1.numRows *
          (2 * (2 * ((twoSinksGrowthFactor p.1.1) ^ (22 * t) * 2 ^ (2 * Lq)).size +
            (2 ^ Lq * (twoSinksGrowthFactor p.1.1) ^ (17 * t)).size + 3) + 1) ≤
          L * (2 * (2 * (2 * L + 22 * L * sG + 2) + (L + 17 * L * sG + 2) + 3) + 1) :=
        Nat.mul_le_mul hn_le (by omega)
      have hvec_le : (encList encRat st.2).length ≤
          L * (2 * (2 * (2 * L + 22 * L * sG + 2) + (L + 17 * L * sG + 2) + 3) + 1) :=
        hvec_len.trans hmul_le
      change 2 * p.1.1.numRows + 1 + (encList encRat st.2).length ≤
        2 * L + 1 + L * (2 * (2 * (2 * L + 22 * L * sG + 2) + (L + 17 * L * sG + 2) + 3) + 1)
      omega)).1
  have hfinal_fst := (fst encBits (encList encRat)).comp hiter
  exact (twoSinksExtract_poly.comp ((hM.prod hmα).prod hfinal_fst)).of_enc_eq fun _ ↦ rfl

end TwoSinksPolyTime

private theorem getD_map_range_ts {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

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

section TwoSinksSpec

/-- Exact correctness of `twoSinksStep`: when `α ≠ β` are sinks for `(M, q)`, `|α ∆ β| ≥ 2`,
`det(M|_α) > 0`, `det(M|_β) > 0`, and `∀ k ∈ α ∆ β, det(M|_{β ∆ {k}}) > 0`, `twoSinksStep`
produces `(β', q')` such that both `α` and `β'` are sinks for `(M, q')`, `α ≠ β'`, and
`|α ∆ β'| + 1 = |α ∆ β|`. -/
theorem twoSinksStep_spec (M : RatTable) (maskα maskβ : List Bool) (q : List ℚ)
    (hα_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskα))
    (hβ_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskβ))
    (hsd_ge2 : 2 ≤ (symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ)).card)
    (hadj_pos : ∀ k ∈ symmDiff (finsetOfMask M.numRows maskα) (finsetOfMask M.numRows maskβ),
      0 < (toSquareMatrix M).principalMinor (symmDiff (finsetOfMask M.numRows maskβ) {k}))
    (hsinkα : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskα))
    (hsinkβ : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskβ)) :
    let next := twoSinksStep (M, maskα) (maskβ, q)
    let α := finsetOfMask M.numRows maskα
    let β' := finsetOfMask M.numRows next.1
    IsSink (toSquareMatrix M) (vecOfList M.numRows next.2) α ∧
      IsSink (toSquareMatrix M) (vecOfList M.numRows next.2) β' ∧
      α ≠ β' ∧
      (symmDiff α β').card + 1 =
        (symmDiff α (finsetOfMask M.numRows maskβ)).card := by
  intro next α β'
  let n := M.numRows
  let mα := maskNorm n maskα
  let mβ := maskNorm n maskβ
  let qn := vecNorm n q
  let β := finsetOfMask n maskβ
  have hmα_eq : finsetOfMask n mα = α := finsetOfMask_maskNorm n maskα
  have hmβ_eq : finsetOfMask n mβ = β := finsetOfMask_maskNorm n maskβ
  have hqn_eq : vecOfList n qn = vecOfList n q := vecOfList_vecNorm n q
  let sdMask := maskSymmDiff n mα mβ
  let sdIdxs := selectedIndices n sdMask
  have hsd_mask : finsetOfMask n sdMask = symmDiff α β := by
    rw [finsetOfMask_maskSymmDiff, hmα_eq, hmβ_eq]
  have hsd_len : sdIdxs.length = (symmDiff α β).card := by
    rw [selectedIndices_length, hsd_mask]
  have hsd_ge2' : 2 ≤ sdIdxs.length := by rw [hsd_len]; exact hsd_ge2
  have hnext_inner : next = twoSinksStepInner M mα mβ qn :=
    twoSinksStep_of_good M maskα maskβ q hα_pos hβ_pos hsd_ge2 hadj_pos hsinkα hsinkβ
  -- Now follow `lem_newsink_repaired` step-by-step on `twoSinksStepInner`.
  have hsd_pos : 0 < sdIdxs.length := by omega
  let i0 := sdIdxs.getD 0 0
  have hi0_mem_list : i0 ∈ sdIdxs := by
    rw [show i0 = sdIdxs[0]'hsd_pos from List.getD_eq_getElem _ _ hsd_pos]
    exact List.getElem_mem hsd_pos
  obtain ⟨hi0_lt, hi0_sd_raw⟩ := mem_selectedIndices.mp hi0_mem_list
  let i0Fin : Fin n := ⟨i0, hi0_lt⟩
  have hi0_sd : i0Fin ∈ symmDiff α β := by rwa [hsd_mask] at hi0_sd_raw
  let cα := complementaryTable M mα
  let cβ := complementaryTable M mβ
  have hCα_det : (complementaryMatrix (finsetOfMask n mα) (toSquareMatrix M)).det ≠ 0 := by
    rw [hmα_eq]; exact hsinkα.1
  have hCβ_det : (complementaryMatrix (finsetOfMask n mβ) (toSquareMatrix M)).det ≠ 0 := by
    rw [hmβ_eq]; exact hsinkβ.1
  let v0 := (List.range n).map fun r ↦ cα.entry r i0
  let v0Vec : Fin n → ℚ := complementaryMatrix α (toSquareMatrix M) *ᵥ Pi.single i0Fin 1
  have hv0_vec : vecOfList n v0 = v0Vec := by
    ext r
    simp only [vecOfList_apply, v0, v0Vec, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      Matrix.col_apply]
    rw [getD_map_range_ts _ 0 r.isLt]
    have h1 : cα.entry r.val i0 =
        complementaryMatrix (finsetOfMask n mα) (toSquareMatrix M) r i0Fin :=
      congrFun (congrFun (toSquareMatrix_complementaryTable M mα) r) i0Fin
    rw [hmα_eq] at h1
    exact h1
  let w0 := ratSolveVec cβ v0
  let w0Vec : Fin n → ℚ := (complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ v0Vec
  have hw0_spec := ratSolveVec_complementaryTable hCβ_det v0
  have hw0_vec : vecOfList n w0 = w0Vec := by
    have h1 := hw0_spec.2
    rw [hmβ_eq, hv0_vec] at h1
    exact h1
  have hα_v0 : (complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ v0Vec = Pi.single i0Fin 1 := by
    dsimp only [v0Vec]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsinkα.1),
      Matrix.one_mulVec]
  have hβ_v0_neg : w0Vec i0Fin < 0 := by
    dsimp only [w0Vec]
    rw [inv_mulVec_apply_eq_det_updateCol_div hsinkβ.1]
    have hupd : (complementaryMatrix β (toSquareMatrix M)).updateCol i0Fin v0Vec =
        complementaryMatrix (symmDiff β {i0Fin}) (toSquareMatrix M) := by
      ext r c
      by_cases hci : c = i0Fin
      · rw [hci]
        have hiff : i0Fin ∈ symmDiff β {i0Fin} ↔ i0Fin ∈ α := by
          have hc := hi0_sd
          simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hc ⊢
          tauto
        simp [v0Vec, complementaryMatrix_apply, hiff]
      · have hiff : c ∈ symmDiff β {i0Fin} ↔ c ∈ β := by simp [Finset.mem_symmDiff, hci]
        simp [hci, complementaryMatrix_apply, hiff]
    rw [hupd, det_complementaryMatrix, det_complementaryMatrix, neg_one_pow_card_symmDiff_singleton]
    have hpow : (-1 : ℚ) ^ β.card ≠ 0 := pow_ne_zero _ (by norm_num)
    have hdiv : (-((-1 : ℚ) ^ β.card) * (toSquareMatrix M).principalMinor (symmDiff β {i0Fin})) /
        ((-1 : ℚ) ^ β.card * (toSquareMatrix M).principalMinor β) =
        -((toSquareMatrix M).principalMinor (symmDiff β {i0Fin}) /
          (toSquareMatrix M).principalMinor β) := by
      field_simp [hpow, ne_of_gt hβ_pos]
    rw [hdiv]
    exact neg_lt_zero.mpr (div_pos (hadj_pos i0Fin hi0_sd) hβ_pos)
  let kRat : ℚ := ((2 + (ratAbsSumList w0).floor : ℤ) : ℚ)
  have hkRat_gt : (1 : ℚ) + ∑ j : Fin n, |w0Vec j| < kRat := by
    have hsum_eq : ratAbsSumList w0 = ∑ j : Fin n, |w0Vec j| := by
      rw [ratAbsSumList_eq_fin_sum hw0_spec.1]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← hw0_vec]; rfl
    have hlt := Int.lt_floor_add_one (∑ j : Fin n, |w0Vec j|)
    have hfl : (∑ j : Fin n, |w0Vec j|).floor = ⌊∑ j : Fin n, |w0Vec j|⌋ := rfl
    dsimp only [kRat]; rw [hsum_eq, hfl]; push_cast; linarith
  have hkRat_pos : 0 < kRat := by
    have hnn : 0 ≤ ∑ j : Fin n, |w0Vec j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let eCompl := (List.range n).map fun j ↦ if sdMask.getD j false then (0 : ℚ) else 1
  let eComplVec : Fin n → ℚ := fun j ↦ if j ∈ symmDiff α β then 0 else 1
  have heCompl_vec : vecOfList n eCompl = eComplVec := by
    ext j
    simp only [vecOfList_apply, eCompl, eComplVec]
    rw [getD_map_range_ts _ 0 j.isLt]
    by_cases hj : j ∈ symmDiff α β
    · have ht : sdMask.getD j.val false = true :=
        mem_finsetOfMask.mp (hsd_mask.symm ▸ hj)
      simp only [hj, ht, ↓reduceIte]
    · have hf : sdMask.getD j.val false = false :=
        Bool.eq_false_iff.mpr fun h ↦ hj (hsd_mask ▸ mem_finsetOfMask.mpr h)
      simp only [hj, hf, Bool.false_eq_true, ↓reduceIte]
  let a := ratListMulVec cβ eCompl
  let aVec : Fin n → ℚ := complementaryMatrix β (toSquareMatrix M) *ᵥ eComplVec
  have ha_vec : vecOfList n a = aVec := by
    have h1 := (ratListMulVec_complementaryTable M mβ eCompl).2
    rw [hmβ_eq, heCompl_vec] at h1
    exact h1
  have hα_a : (complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ aVec = eComplVec := by
    have ha_eq : aVec = complementaryMatrix α (toSquareMatrix M) *ᵥ eComplVec := by
      ext r
      simp only [aVec, Matrix.mulVec, dotProduct, eComplVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ symmDiff α β
      · simp [hj]
      · have hiff : j ∈ α ↔ j ∈ β := by
          simp only [Finset.mem_symmDiff, not_or, not_and, not_not] at hj
          exact ⟨hj.1, hj.2⟩
        simp [complementaryMatrix_apply, hiff]
    rw [ha_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsinkα.1),
      Matrix.one_mulVec]
  have hβ_a : (complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ aVec = eComplVec := by
    dsimp only [aVec]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsinkβ.1),
      Matrix.one_mulVec]
  let v := (List.range n).map fun j ↦ v0.getD j 0 + kRat * a.getD j 0
  let vVec : Fin n → ℚ := v0Vec + kRat • aVec
  have hv_vec : vecOfList n v = vVec := by
    ext j
    simp only [vecOfList_apply, v, vVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [getD_map_range_ts _ 0 j.isLt, ← hv0_vec, ← ha_vec]
    rfl
  have hα_v : ∀ j, 0 ≤ ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ vVec) j := by
    intro j
    have h1 : (complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ vVec =
        Pi.single i0Fin 1 + kRat • eComplVec := by
      simp only [vVec, Matrix.mulVec_add, Matrix.mulVec_smul, hα_v0, hα_a]
    rw [h1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eComplVec]
    have h1' : (0 : ℚ) ≤ if j = i0Fin then 1 else 0 := by split_ifs <;> norm_num
    have h2' : (0 : ℚ) ≤ kRat * (if j ∈ symmDiff α β then 0 else 1) := by split_ifs <;> linarith
    linarith
  let wVec : Fin n → ℚ := w0Vec + kRat • eComplVec
  have hβ_v : (complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ vVec = wVec := by
    simp only [vVec, wVec, w0Vec, Matrix.mulVec_add, Matrix.mulVec_smul, hβ_a]
  let wNeg := (List.range n).map fun j ↦ -(w0.getD j 0 + kRat * eCompl.getD j 0)
  have hwNeg_get : ∀ j : Fin n, wNeg.getD j.val 0 = -(wVec j) := by
    intro j
    rw [getD_map_range_ts _ 0 j.isLt]
    have h1 : w0.getD j.val 0 = w0Vec j := congrFun hw0_vec j
    have h2 : eCompl.getD j.val 0 = eComplVec j := congrFun heCompl_vec j
    simp only [wVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  have hw_pos_out : ∀ j, j ∉ symmDiff α β → 0 < wVec j := by
    intro j hj
    simp only [wVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eComplVec, hj, ↓reduceIte, mul_one]
    have hle : |w0Vec j| ≤ ∑ r : Fin n, |w0Vec r| :=
      Finset.single_le_sum (f := fun r : Fin n ↦ |w0Vec r|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    have hneg : -|w0Vec j| ≤ w0Vec j := neg_abs_le _
    linarith
  have hw_i0 : wVec i0Fin < 0 := by simpa [wVec, eComplVec, hi0_sd] using hβ_v0_neg
  let u := ratSolveVec cβ qn
  let uVec : Fin n → ℚ := (complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ vecOfList n q
  have hu_vec : vecOfList n u = uVec := by
    have h1 := (ratSolveVec_complementaryTable hCβ_det qn).2
    rw [hmβ_eq, hqn_eq] at h1
    exact h1
  have hex_k : ∃ j : Fin n, 0 < wNeg.getD j.val 0 := ⟨i0Fin, by rw [hwNeg_get i0Fin]; linarith⟩
  obtain ⟨k, hk_opt⟩ := findMinRatioIdx_exists (xSub := u) hex_k
  obtain ⟨hk_lt, hwNeg_k_pos, hk_min⟩ := findMinRatioIdx_some hk_opt
  let kFin : Fin n := ⟨k, hk_lt⟩
  have hwk_neg : wVec kFin < 0 := by rw [hwNeg_get kFin] at hwNeg_k_pos; linarith
  have hk_sd : kFin ∈ symmDiff α β := by
    by_contra hnot; linarith [hw_pos_out kFin hnot]
  let tVal : ℚ := u.getD k 0 / wNeg.getD k 0
  have ht_eq : tVal = uVec kFin / (-wVec kFin) := by
    dsimp only [tVal]
    rw [hwNeg_get kFin]
    have h1 : u.getD k 0 = uVec kFin := congrFun hu_vec kFin
    rw [h1]
  have ht_pos : 0 < tVal := by rw [ht_eq]; exact div_pos (hsinkβ.2 kFin) (neg_pos.mpr hwk_neg)
  let q1 := (List.range n).map fun j ↦ qn.getD j 0 + tVal * v.getD j 0
  let q1Vec : Fin n → ℚ := vecOfList n q + tVal • vVec
  have hq1_vec : vecOfList n q1 = q1Vec := by
    ext j
    simp only [vecOfList_apply, q1, q1Vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [getD_map_range_ts _ 0 j.isLt]
    have h1 : qn.getD j.val 0 = vecOfList n q j := congrFun hqn_eq j
    have h2 : v.getD j.val 0 = vVec j := congrFun hv_vec j
    rw [h1, h2]
    rfl
  have hα_q1 : ∀ j, 0 < ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ q1Vec) j := by
    intro j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hsinkα.2 j
    have h2 := mul_nonneg ht_pos.le (hα_v j)
    linarith
  let w'Vec : Fin n → ℚ := (complementaryMatrix β (toSquareMatrix M))⁻¹ *ᵥ q1Vec
  have hw'_eq : w'Vec = uVec + tVal • wVec := by
    simp only [w'Vec, q1Vec, uVec, Matrix.mulVec_add, Matrix.mulVec_smul, hβ_v]
  have hw'_nonneg : ∀ j, 0 ≤ w'Vec j := by
    intro j
    rw [hw'_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwj : wVec j < 0
    · have h1 := hk_min j.val j.isLt (by rw [hwNeg_get j]; linarith)
      have hu_j : u.getD j.val 0 = uVec j := congrFun hu_vec j
      rw [hwNeg_get j, hu_j] at h1
      have hmul : tVal * (-wVec j) ≤ uVec j := (le_div_iff₀ (neg_pos.mpr hwj)).mp h1
      linarith
    · have hmul : 0 ≤ tVal * wVec j := mul_nonneg ht_pos.le (not_lt.mp hwj)
      linarith [hsinkβ.2 j]
  have hw'_k : w'Vec kFin = 0 := by
    rw [hw'_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht_eq]
    have hne0 : -wVec kFin ≠ 0 := ne_of_gt (neg_pos.mpr hwk_neg)
    have hcancel : uVec kFin / (-wVec kFin) * wVec kFin = -uVec kFin := by
      calc uVec kFin / (-wVec kFin) * wVec kFin = -(uVec kFin / (-wVec kFin) * (-wVec kFin)) := by
            ring
        _ = -uVec kFin := by rw [div_mul_cancel₀ _ hne0]
    linarith
  let mβ' := maskFlip n mβ k
  have hmβ'_eq : finsetOfMask n mβ' = symmDiff β {kFin} := by
    rw [finsetOfMask_maskFlip n mβ kFin, hmβ_eq]
  have hCβ'_det : (complementaryMatrix (symmDiff β {kFin}) (toSquareMatrix M)).det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (hadj_pos kFin hk_sd))
  have hβ'_q1 :
      (complementaryMatrix (symmDiff β {kFin}) (toSquareMatrix M))⁻¹ *ᵥ q1Vec = w'Vec := by
    have h1 : complementaryMatrix (symmDiff β {kFin}) (toSquareMatrix M) *ᵥ w'Vec = q1Vec := by
      rw [complementaryMatrix_symmDiff_singleton_mulVec_of_zero β (toSquareMatrix M) kFin hw'_k]
      dsimp only [w'Vec]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsinkβ.1),
        Matrix.one_mulVec]
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCβ'_det),
      Matrix.one_mulVec]
  let ones := (List.range n).map fun _ ↦ (1 : ℚ)
  let onesVec : Fin n → ℚ := fun _ ↦ 1
  let s := ratListMulVec (complementaryTable M mβ') ones
  let sVec : Fin n → ℚ := complementaryMatrix (symmDiff β {kFin}) (toSquareMatrix M) *ᵥ onesVec
  have hs_vec : vecOfList n s = sVec := by
    have h1 : vecOfList n ones = onesVec := by
      ext j; simp [vecOfList_apply, ones, onesVec]
    have h2 := (ratListMulVec_complementaryTable M mβ' ones).2
    rw [hmβ'_eq, h1] at h2
    exact h2
  have hβ'_s :
      (complementaryMatrix (symmDiff β {kFin}) (toSquareMatrix M))⁻¹ *ᵥ sVec = onesVec := by
    dsimp only [sVec]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCβ'_det),
      Matrix.one_mulVec]
  let uα := ratSolveVec cα q1
  let uαVec : Fin n → ℚ := (complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ q1Vec
  have huα_vec : vecOfList n uα = uαVec := by
    have h1 := (ratSolveVec_complementaryTable hCα_det q1).2
    rw [hmα_eq, hq1_vec] at h1
    exact h1
  let zα := ratSolveVec cα s
  let zαVec : Fin n → ℚ := (complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ sVec
  have hzα_spec := ratSolveVec_complementaryTable hCα_det s
  have hzα_vec : vecOfList n zα = zαVec := by
    have h1 := hzα_spec.2
    rw [hmα_eq, hs_vec] at h1
    exact h1
  let mzRat : ℚ := ((2 + (ratAbsSumList zα).floor : ℤ) : ℚ)
  have hmz_gt : (1 : ℚ) + ∑ j : Fin n, |zαVec j| < mzRat := by
    have hsum_eq : ratAbsSumList zα = ∑ j : Fin n, |zαVec j| := by
      rw [ratAbsSumList_eq_fin_sum hzα_spec.1]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← hzα_vec]; rfl
    have hlt := Int.lt_floor_add_one (∑ j : Fin n, |zαVec j|)
    have hfl : (∑ j : Fin n, |zαVec j|).floor = ⌊∑ j : Fin n, |zαVec j|⌋ := rfl
    dsimp only [mzRat]; rw [hsum_eq, hfl]; push_cast; linarith
  have hmz_pos : 0 < mzRat := by
    have hnn : 0 ≤ ∑ j : Fin n, |zαVec j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hex_jmin : ∃ j : Fin n, 0 < ones.getD j.val 0 :=
    ⟨i0Fin, by rw [getD_map_range_ts _ 0 i0Fin.isLt]; norm_num⟩
  obtain ⟨jmin, hjmin_opt⟩ := findMinRatioIdx_exists (xSub := uα) hex_jmin
  obtain ⟨hjmin_lt, _, hjmin_min⟩ := findMinRatioIdx_some hjmin_opt
  let jminFin : Fin n := ⟨jmin, hjmin_lt⟩
  have humin_eq : uα.getD jmin 0 = uαVec jminFin := congrFun huα_vec jminFin
  have humin_pos : 0 < uαVec jminFin := hα_q1 jminFin
  have humin_le : ∀ j : Fin n, uαVec jminFin ≤ uαVec j := by
    intro j
    have h1 := hjmin_min j.val j.isLt (by rw [getD_map_range_ts _ 0 j.isLt]; norm_num)
    rw [getD_map_range_ts _ 0 hjmin_lt, getD_map_range_ts _ 0 j.isLt, div_one, div_one,
      humin_eq] at h1
    have hj_eq : uα.getD j.val 0 = uαVec j := congrFun huα_vec j
    rwa [hj_eq] at h1
  let eps : ℚ := uα.getD jmin 0 / (2 * mzRat)
  have heps_pos : 0 < eps := div_pos (humin_eq ▸ humin_pos) (by linarith)
  let q' := (List.range n).map fun j ↦ q1.getD j 0 + eps * s.getD j 0
  have hnext_val : next = (mβ', q') := by
    rw [hnext_inner]
    exact twoSinksStepInner_of_some M maskα maskβ q hk_opt hjmin_opt
  have hβ'_eq : β' = symmDiff β {kFin} := by
    dsimp only [β']; rw [hnext_val, hmβ'_eq]
  have hq'_vec : vecOfList n next.2 = q1Vec + eps • sVec := by
    rw [hnext_val]
    ext j
    simp only [vecOfList_apply, q', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [getD_map_range_ts _ 0 j.isLt]
    have h1 : q1.getD j.val 0 = q1Vec j := congrFun hq1_vec j
    have h2 : s.getD j.val 0 = sVec j := congrFun hs_vec j
    rw [h1, h2]
  have hsd_next : symmDiff α β' = (symmDiff α β).erase kFin := by
    rw [hβ'_eq]
    ext j
    by_cases hjk : j = kFin
    · rw [hjk]
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, iff_false]
      simp only [Finset.mem_symmDiff] at hk_sd
      tauto
    · simp [Finset.mem_symmDiff, hjk]
  have hcard_eq : (symmDiff α β').card + 1 = (symmDiff α β).card := by
    rw [hsd_next]
    exact Finset.card_erase_add_one hk_sd
  refine ⟨⟨hsinkα.1, fun j ↦ ?_⟩, ?_, ?_, hcard_eq⟩
  · rw [hq'_vec, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hzj_le : |zαVec j| ≤ mzRat := by
      have hle : |zαVec j| ≤ ∑ r : Fin n, |zαVec r| :=
        Finset.single_le_sum (f := fun r : Fin n ↦ |zαVec r|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
      linarith only [hle, hmz_gt]
    have habs_mul : eps * |zαVec j| ≤ uαVec jminFin / 2 := by
      calc eps * |zαVec j| ≤ eps * mzRat := mul_le_mul_of_nonneg_left hzj_le heps_pos.le
        _ = uαVec jminFin / 2 := by
            dsimp only [eps]
            rw [humin_eq]
            field_simp [ne_of_gt hmz_pos]
    have hlow : -(eps * |zαVec j|) ≤ eps * zαVec j := by
      have hmul := mul_le_mul_of_nonneg_left (neg_abs_le (zαVec j)) heps_pos.le
      linarith only [hmul]
    have h1 : ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ q1Vec) j = uαVec j := rfl
    have h2 : ((complementaryMatrix α (toSquareMatrix M))⁻¹ *ᵥ sVec) j = zαVec j := rfl
    rw [h1, h2]
    linarith only [humin_le j, humin_pos, habs_mul, hlow]
  · rw [hβ'_eq]
    refine ⟨hCβ'_det, fun j ↦ ?_⟩
    rw [hq'_vec, Matrix.mulVec_add, Matrix.mulVec_smul, hβ'_q1, hβ'_s]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec, mul_one]
    linarith only [hw'_nonneg j, heps_pos]
  · intro heq
    have h0 : (symmDiff α β').card = 0 := by rw [heq, symmDiff_self]; rfl
    omega

/-- **Lemma 9 (`main.tex` L1083–1102) + repaired Lemma 10 (`main.tex` L1092–1136)** correctness:
given any two distinct sinks `α ≠ β` for `(M, q)`, `twoSinksToPV1 ((M, q), (maskα, maskβ))`
returns a valid `(PV1)` witness for `toSquareMatrix M`. -/
theorem twoSinksToPV1_spec (M : RatTable) (q : List ℚ) (maskα maskβ : List Bool)
    (hne : finsetOfMask M.numRows maskα ≠ finsetOfMask M.numRows maskβ)
    (hsinkα : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskα))
    (hsinkβ : IsSink (toSquareMatrix M) (vecOfList M.numRows q) (finsetOfMask M.numRows maskβ)) :
    IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows (twoSinksToPV1 ((M, q), (maskα, maskβ)))) := by
  let n := M.numRows
  let mα := maskNorm n maskα
  let α := finsetOfMask n maskα
  have hmα_eq : finsetOfMask n mα = α := finsetOfMask_maskNorm n maskα
  let Done : List Bool × List ℚ → Prop := fun st ↦
    let β := finsetOfMask n st.1
    (toSquareMatrix M).principalMinor α ≤ 0 ∨
    (toSquareMatrix M).principalMinor β ≤ 0 ∨
    ∃ k ∈ symmDiff α β, (toSquareMatrix M).principalMinor (symmDiff β {k}) ≤ 0
  let Active : ℕ → List Bool × List ℚ → Prop := fun t st ↦
    let β := finsetOfMask n st.1
    IsSink (toSquareMatrix M) (vecOfList n st.2) α ∧
    IsSink (toSquareMatrix M) (vecOfList n st.2) β ∧
    α ≠ β ∧
    (symmDiff α β).card + t ≤ n
  have hinv : ∀ t ≤ n,
      let st := (twoSinksStep (M, mα))^[t] (maskNorm n maskβ, vecNorm n q)
      Done st ∨ Active t st := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      simp only [Function.iterate_zero_apply, Active, finsetOfMask_maskNorm]
      have hqn_eq : vecOfList n (vecNorm n q) = vecOfList n q := vecOfList_vecNorm n q
      rw [hqn_eq]
      refine ⟨hsinkα, hsinkβ, hne, ?_⟩
      have hle := (Finset.card_le_univ (symmDiff α (finsetOfMask n maskβ))).trans_eq
        (Fintype.card_fin n)
      omega
    | succ t ih =>
      intro ht
      let st := (twoSinksStep (M, mα))^[t] (maskNorm n maskβ, vecNorm n q)
      let β := finsetOfMask n st.1
      rw [Function.iterate_succ_apply']
      rcases ih (Nat.le_of_succ_le ht) with hdone | ⟨hsa, hsb, hne_t, hcard_t⟩
      · left
        have hstep_eq : twoSinksStep (M, mα) st = (maskNorm n st.1, vecNorm n st.2) :=
          twoSinksStep_of_done M mα st.1 st.2 (by
            have hmα' : finsetOfMask M.numRows mα = α := hmα_eq
            rw [hmα']
            exact hdone)
        change Done (twoSinksStep (M, mα) st)
        rw [hstep_eq]
        simpa only [Done, finsetOfMask_maskNorm] using hdone
      · by_cases hα0 : (toSquareMatrix M).principalMinor α ≤ 0
        · left; exact Or.inl hα0
        · by_cases hβ0 : (toSquareMatrix M).principalMinor β ≤ 0
          · left
            have hstep_eq : twoSinksStep (M, mα) st = (maskNorm n st.1, vecNorm n st.2) :=
              twoSinksStep_of_done M mα st.1 st.2 (Or.inr (Or.inl hβ0))
            change Done (twoSinksStep (M, mα) st)
            rw [hstep_eq]
            exact Or.inr (Or.inl (by rw [finsetOfMask_maskNorm]; exact hβ0))
          · by_cases hcard1 : (symmDiff α β).card ≤ 1
            · have hpos : 0 < (symmDiff α β).card := by
                rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
                intro h; exact hne_t (symmDiff_eq_bot.mp h)
              obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : (symmDiff α β).card = 1)
              have hβ_eq : β = symmDiff α {i} := by
                ext j
                have hj : j ∈ symmDiff α β ↔ j = i := by rw [hi, Finset.mem_singleton]
                simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj ⊢; tauto
              have hsb' : IsSink (toSquareMatrix M) (vecOfList n st.2) β := hsb
              rcases adjacent_sinks_nonpos_minor hsa (hβ_eq ▸ hsb') with h1 | h2
              · exact absurd h1 hα0
              · exact absurd (hβ_eq.symm ▸ h2) hβ0
            · by_cases hadj : ∃ k ∈ symmDiff α β,
                  (toSquareMatrix M).principalMinor (symmDiff β {k}) ≤ 0
              · left
                obtain ⟨k, hk_sd, hk0⟩ := hadj
                have hstep_eq : twoSinksStep (M, mα) st = (maskNorm n st.1, vecNorm n st.2) :=
                  twoSinksStep_of_done M mα st.1 st.2 (Or.inr (Or.inr ⟨k, by rwa [hmα_eq], hk0⟩))
                change Done (twoSinksStep (M, mα) st)
                rw [hstep_eq]
                exact Or.inr (Or.inr ⟨k, by rw [finsetOfMask_maskNorm]; exact hk_sd,
                  by rw [finsetOfMask_maskNorm]; exact hk0⟩)
              · right
                push Not at hα0 hβ0 hcard1 hadj
                have hge2 : 2 ≤ (symmDiff (finsetOfMask M.numRows mα)
                    (finsetOfMask M.numRows st.1)).card := by
                  rw [hmα_eq]; exact hcard1
                obtain ⟨hsa', hsb', hne', hcard'⟩ := twoSinksStep_spec M mα st.1 st.2
                  (hmα_eq ▸ hα0) hβ0 hge2 (by rw [hmα_eq]; exact hadj)
                  (hmα_eq ▸ hsa) hsb
                rw [hmα_eq] at hsa' hne' hcard'
                have hcard'' : (symmDiff α (finsetOfMask n (twoSinksStep (M, mα) st).1)).card + 1 =
                    (symmDiff α (finsetOfMask n st.1)).card := hcard'
                dsimp only [st] at hcard''
                exact ⟨hsa', hsb', hne', by omega⟩
  have hdone_final : Done ((twoSinksStep (M, mα))^[n] (maskNorm n maskβ, vecNorm n q)) := by
    rcases hinv n le_rfl with hdone | ⟨_, _, hne_n, hcard_n⟩
    · exact hdone
    · have hpos : 0 < (symmDiff α
          (finsetOfMask n
            ((twoSinksStep (M, mα))^[n] (maskNorm n maskβ, vecNorm n q)).1)).card := by
        rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
        intro h; exact hne_n (symmDiff_eq_bot.mp h)
      omega
  set final := (twoSinksStep (M, mα))^[n] (maskNorm n maskβ, vecNorm n q)
  change IsPV1 (toSquareMatrix M) (finsetOfMask n (twoSinksExtract M mα final.1))
  unfold twoSinksExtract
  dsimp only
  split_ifs with h1 h2
  · have := (principalMinorSign_nonpos_iff M (maskNorm n mα)).mp h1
    exact this
  · have := (principalMinorSign_nonpos_iff M (maskNorm n final.1)).mp h2
    exact this
  · have hα_pos : 0 < (toSquareMatrix M).principalMinor α := by
      have hp := (principalMinorSign_pos_iff M (maskNorm n mα)).mp (not_le.mp h1)
      rwa [finsetOfMask_maskNorm, hmα_eq] at hp
    have hβ_pos : 0 < (toSquareMatrix M).principalMinor (finsetOfMask n final.1) := by
      have hp := (principalMinorSign_pos_iff M (maskNorm n final.1)).mp (not_le.mp h2)
      rwa [finsetOfMask_maskNorm] at hp
    rcases hdone_final with hα0 | hβ0 | ⟨k, hk_sd, hk0⟩
    · linarith
    · linarith
    · let sd := selectedIndices n (maskSymmDiff n (maskNorm n mα) (maskNorm n final.1))
      rcases hfind : sd.find? (fun k ↦
          decide (principalMinorSign M (maskFlip n (maskNorm n final.1) k) ≤ 0)) with _ | kOut
      · have hk_mem : k.val ∈ sd := by
          rw [mem_selectedIndices]
          refine ⟨k.isLt, ?_⟩
          rw [finsetOfMask_maskSymmDiff, finsetOfMask_maskNorm, finsetOfMask_maskNorm,
            finsetOfMask_maskNorm]
          exact hk_sd
        have hfalse := List.find?_eq_none.mp hfind k.val hk_mem
        have htrue : decide (principalMinorSign M (maskFlip n (maskNorm n final.1) k.val) ≤ 0) =
            true := decide_eq_true ((principalMinorSign_nonpos_iff M _).mpr
          (by rw [finsetOfMask_maskFlip n (maskNorm n final.1) k, finsetOfMask_maskNorm]
              exact hk0))
        rw [htrue] at hfalse
        exact (hfalse rfl).elim
      · simp only [Option.elim_some]
        have hpred := List.find?_some hfind
        exact (principalMinorSign_nonpos_iff M _).mp (of_decide_eq_true hpred)

end TwoSinksSpec

end Papers.arxiv_2110_05644

