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

public import Papers.arxiv_2110_05644.MinorToUSO
public import Papers.arxiv_2110_05644.PolyTimePV1ToPV2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD

/-!
# Polynomial-time reduction `(PV1) → (PV3)` (`arXiv:2110.05644`)

Formalizes the genuine multi-tape Turing machine polynomial-time reduction
(`Turing.MultiTapeTM.ComputableInPolyTime`) and exact correctness specification for
**Theorem 3 (`(PV1) → (PV3)`, `main.tex` L913–1005)** of Gordon–Shu (`arXiv:2110.05644`).

## Main definitions

* `encPV3Witness`: binary encoding for `(PV3)` witnesses (`Sum.inl α` or `Sum.inr (q, α, β)`).
* `pv1ToPV3`: executable reduction shrinking a `(PV1)` witness via Lemma 7 (`minimalWitnessAlg`)
  and returning either a singular complementary-matrix witness `Sum.inl α'` or the explicit
  non-degenerate USO-violation triple `Sum.inr (nondegVecList n σ, α', α' \ {i₀})`.

## Main results

* `pv1ToPV3_computableInPolyTime`: `ComputableInPolyTime pv1ToPV3 (encPair RatTable.enc encBits)
  encPV3Witness`.
* `pv1ToPV3_spec`: exact `(PV3)` witness correctness and global non-degeneracy whenever `M` is
  non-degenerate.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

section PV1ToPV3

/-- Binary encoding of a `(PV3)` witness: either a singular subset bitstring (`Sum.inl α`), or a
rational vector together with two distinct subset bitstrings (`Sum.inr (q, α, β)`). -/
@[expose] def encPV3Witness :
    (List Bool ⊕ (List ℚ × List Bool × List Bool)) ↪ List Bool :=
  encSum encBits (encPair (encList encRat) (encPair encBits encBits))

/-- Decode an executable `(PV3)` witness for an `n × n` matrix into its `Fin n` mathematical
representation. -/
@[expose] def decodePV3Witness (n : ℕ) :
    (List Bool ⊕ (List ℚ × List Bool × List Bool)) →
      Finset (Fin n) ⊕ ((Fin n → ℚ) × Finset (Fin n) × Finset (Fin n))
  | Sum.inl mask => Sum.inl (finsetOfMask n mask)
  | Sum.inr (q, maskα, maskβ) =>
      Sum.inr (vecOfList n q, finsetOfMask n maskα, finsetOfMask n maskβ)

theorem decodePV3Witness_inl (n : ℕ) (mask : List Bool) :
    decodePV3Witness n (Sum.inl mask) = Sum.inl (finsetOfMask n mask) := rfl

theorem decodePV3Witness_inr (n : ℕ) (q : List ℚ) (maskα maskβ : List Bool) :
    decodePV3Witness n (Sum.inr (q, maskα, maskβ)) =
      Sum.inr (vecOfList n q, finsetOfMask n maskα, finsetOfMask n maskβ) := rfl

/-- **Theorem 3 (`(PV1) → (PV3)`, `main.tex` L913–1005)** executable algorithm:
shrinks `mask` via Lemma 7 (`minimalWitnessAlg`) to `minMask`. If `det(M|_{minMask}) = 0`, returns
`Sum.inl minMask`; otherwise picks `i₀ ∈ minMask`, sets `β = minMask \ {i₀}` and
`σ = max 1 (ratMatrixBitSize M)`, and returns `Sum.inr (nondegVecList n σ, minMask, β)`. -/
@[expose] def pv1ToPV3 (p : RatTable × List Bool) :
    List Bool ⊕ (List ℚ × List Bool × List Bool) :=
  let M := p.1
  let n := M.numRows
  let minMask := minimalWitnessAlg p
  if principalMinorSign M minMask = 0 then
    Sum.inl minMask
  else
    let i0 := (selectedIndices n minMask).getD 0 0
    let β := maskErase n minMask i0
    let bs := ratMatrixBitSize M
    let σ := if bs = 0 then 1 else bs
    let q := nondegVecList n σ
    Sum.inr (q, minMask, β)

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- **Theorem 3 (`(PV1) → (PV3)`)** runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem pv1ToPV3_computableInPolyTime :
    ComputableInPolyTime pv1ToPV3 (encPair RatTable.enc encBits) encPV3Witness := by
  let encIn := encPair RatTable.enc encBits
  have hM : ComputableInPolyTime (fun p : RatTable × List Bool ↦ p.1) encIn RatTable.enc :=
    fst RatTable.enc encBits
  have hnr : ComputableInPolyTime (fun p : RatTable × List Bool ↦ p.1.numRows) encIn encUnary :=
    (show ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary by fun_prop).comp hM
  have hmin : ComputableInPolyTime minimalWitnessAlg encIn encBits :=
    minimalWitnessAlg_computableInPolyTime
  have hcond : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦ decide (principalMinorSign p.1 (minimalWitnessAlg p) = 0))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' (encB := encIntBin)
      (principalMinorSign_poly hM hmin) (.const 0)
  have hidxs : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦ selectedIndices p.1.numRows (minimalWitnessAlg p))
      encIn (encList encUnary) :=
    selectedIndices_poly hnr hmin
  have hi0 : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦ (selectedIndices p.1.numRows (minimalWitnessAlg p)).getD 0 0)
      encIn encUnary :=
    listGetDWithInput hidxs (.const 0) 0
  have hβ : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        maskErase p.1.numRows (minimalWitnessAlg p)
          ((selectedIndices p.1.numRows (minimalWitnessAlg p)).getD 0 0))
      encIn encBits :=
    maskErase_poly hnr hmin hi0
  have hbs : ComputableInPolyTime (fun p : RatTable × List Bool ↦ ratMatrixBitSize p.1)
      encIn encUnary :=
    ratMatrixBitSize_poly hM
  have hσ : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        if ratMatrixBitSize p.1 = 0 then 1 else ratMatrixBitSize p.1)
      encIn encUnary :=
    ((ComputableInPolyTime.decide_eq' (encB := encUnary) hbs (.const 0)).ite (.const 1)
      hbs).of_enc_eq fun p ↦ by simp
  have hq : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        nondegVecList p.1.numRows
          (if ratMatrixBitSize p.1 = 0 then 1 else ratMatrixBitSize p.1))
      encIn (encList encRat) :=
    nondegVecList_poly hnr hσ
  have hinl : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        (Sum.inl (minimalWitnessAlg p) : List Bool ⊕ (List ℚ × List Bool × List Bool)))
      encIn encPV3Witness :=
    (sumInl encBits (encPair (encList encRat) (encPair encBits encBits))).comp hmin
  have hinr : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        (Sum.inr (nondegVecList p.1.numRows
            (if ratMatrixBitSize p.1 = 0 then 1 else ratMatrixBitSize p.1),
          minimalWitnessAlg p,
          maskErase p.1.numRows (minimalWitnessAlg p)
            ((selectedIndices p.1.numRows (minimalWitnessAlg p)).getD 0 0)) :
          List Bool ⊕ (List ℚ × List Bool × List Bool)))
      encIn encPV3Witness :=
    (sumInr encBits (encPair (encList encRat) (encPair encBits encBits))).comp
      (hq.prod (hmin.prod hβ))
  exact (hcond.ite hinl hinr).of_enc_eq fun p ↦ by simp [pv1ToPV3]

/-- **Theorem 3 (`(PV1) → (PV3)`, `main.tex` L913–1005)** correctness: for any `(PV1)` witness
`mask` of `M`, `pv1ToPV3 (M, mask)` decodes to a valid `(PV3)` witness of `toSquareMatrix M`, and
whenever `toSquareMatrix M` is non-degenerate, outputs a `Sum.inr (q, α', β)` whose vector `q` is
globally non-degenerate for `toSquareMatrix M`. -/
theorem pv1ToPV3_spec (M : RatTable) (mask : List Bool)
    (hPV1 : IsPV1 (toSquareMatrix M) (finsetOfMask M.numRows mask)) :
    IsPV3 (toSquareMatrix M) (decodePV3Witness M.numRows (pv1ToPV3 (M, mask))) ∧
      (∀ q α' β', decodePV3Witness M.numRows (pv1ToPV3 (M, mask)) = Sum.inr (q, α', β') →
        IsNondegenerateMatrix (toSquareMatrix M) →
        IsNondegenerateVector (toSquareMatrix M) q) := by
  have ⟨_, hdet_le, hne, hmin_pos⟩ := minimalWitnessAlg_spec M mask hPV1
  let n := M.numRows
  let minMask := minimalWitnessAlg (M, mask)
  let α' := finsetOfMask n minMask
  by_cases hzero : principalMinorSign M minMask = 0
  · have hdec : decodePV3Witness n (pv1ToPV3 (M, mask)) = Sum.inl α' := by
      simp only [pv1ToPV3, minMask, hzero, ↓reduceIte, decodePV3Witness, α', n]
    rw [hdec]
    refine ⟨?_, fun _ _ _ h _ ↦ nomatch h⟩
    have hdet0 : (toSquareMatrix M).principalMinor α' = 0 :=
      (principalMinorSign_eq_zero_iff M minMask).mp hzero
    rw [isPV3_inl_iff, det_complementaryMatrix, hdet0, mul_zero]
  · have hdet_ne : (toSquareMatrix M).principalMinor α' ≠ 0 := fun h0 ↦
      hzero ((principalMinorSign_eq_zero_iff M minMask).mpr h0)
    have hdet_neg : (toSquareMatrix M).principalMinor α' < 0 :=
      lt_of_le_of_ne hdet_le hdet_ne
    have hsel_pos : 0 < (selectedIndices n minMask).length := by
      rw [selectedIndices_length]
      exact Finset.card_pos.mpr hne
    let p0 : Fin (selectedIndices n minMask).length := ⟨0, hsel_pos⟩
    let i0Fin : Fin n := (selectedIndicesEquiv n minMask p0).1
    have hi0_mem : i0Fin ∈ α' := (selectedIndicesEquiv n minMask p0).2
    have hi0_val : (selectedIndices n minMask).getD 0 0 = i0Fin.val := by
      rw [List.getD_eq_getElem _ _ hsel_pos]
      exact (selectedIndicesEquiv_val n minMask p0).symm
    have hσ_eq : (if ratMatrixBitSize M = 0 then 1 else ratMatrixBitSize M) =
        max 1 (matrixBitSize (toSquareMatrix M)) := by
      rw [ratMatrixBitSize_eq]
      split_ifs with h <;> omega
    let βMask := maskErase n minMask ((selectedIndices n minMask).getD 0 0)
    have hβ_eq : finsetOfMask n βMask = α'.erase i0Fin := by
      dsimp only [βMask]
      rw [hi0_val]
      exact finsetOfMask_maskErase n minMask i0Fin
    have hq_eq : vecOfList n
          (nondegVecList n (if ratMatrixBitSize M = 0 then 1 else ratMatrixBitSize M)) =
        nondegVec n (max 1 (matrixBitSize (toSquareMatrix M))) := by
      rw [hσ_eq]
      exact (nondegVecList_eq n _).2
    have hdec : decodePV3Witness n (pv1ToPV3 (M, mask)) =
        Sum.inr (nondegVec n (max 1 (matrixBitSize (toSquareMatrix M))), α', α'.erase i0Fin) := by
      simp only [pv1ToPV3, minMask, hzero, ↓reduceIte, decodePV3Witness]
      rw [hq_eq, hβ_eq]
    rw [hdec]
    set q := nondegVec n (max 1 (matrixBitSize (toSquareMatrix M)))
    set β := α'.erase i0Fin
    have hpos : 0 < (toSquareMatrix M).principalMinor β := hmin_pos i0Fin hi0_mem
    have hsd : symmDiff α' {i0Fin} = β := by
      ext j
      by_cases hji : j = i0Fin
      · subst hji; simp [β, Finset.mem_symmDiff, hi0_mem]
      · simp [β, Finset.mem_symmDiff, hji]
    have hsd_ab : symmDiff α' β = {i0Fin} := by
      ext j
      by_cases hji : j = i0Fin
      · subst hji; simp [β, Finset.mem_symmDiff, hi0_mem]
      · simp [β, Finset.mem_symmDiff, hji]
    have hne_ab : α' ≠ β := fun h ↦ by
      have hiβ : i0Fin ∈ β := h ▸ hi0_mem
      exact (Finset.notMem_erase i0Fin α') hiβ
    have hCα' : (complementaryMatrix α' (toSquareMatrix M)).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_lt hdet_neg)
    have hCβ : (complementaryMatrix β (toSquareMatrix M)).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hpos)
    refine ⟨⟨hne_ab, hCα', hCβ, ?_, ?_⟩, ?_⟩
    · intro j hj
      rw [hsd_ab, Finset.mem_singleton] at hj
      subst hj
      have hβ_erase : β.erase i0Fin = β := Finset.erase_eq_of_notMem (Finset.notMem_erase i0Fin α')
      exact ⟨complementaryMatrix_inv_mulVec_nondegVec_ne_zero (toSquareMatrix M) α' i0Fin
          (ne_of_lt hdet_neg) (ne_of_gt hpos),
        complementaryMatrix_inv_mulVec_nondegVec_ne_zero (toSquareMatrix M) β i0Fin (ne_of_gt hpos)
          (hβ_erase.symm ▸ ne_of_gt hpos)⟩
    · intro j hj
      rw [hsd_ab, Finset.mem_singleton] at hj
      subst hj
      rw [← hsd]
      exact adjacent_outmap_eq_of_det_neg_pos hdet_neg (hsd.symm ▸ hpos) q
    · intro q' _ _ heq hnd
      cases heq
      exact isNondegenerateVector_nondegVec (toSquareMatrix M) hnd

end PV1ToPV3

end Papers.arxiv_2110_05644
