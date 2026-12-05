module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, and
   Yerlan Amanbek, "Inverse properties of a class of seven-diagonal (near) Toeplitz matrices",
   arXiv:2103.09868 (v1), https://arxiv.org/abs/2103.09868. Original paper copyright (c) 2021
   Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2103_09868.Preliminaries

/-!
# Pentadiagonal Rank-Two Factorizations and Positive Definiteness

Rank-two factorizations of the seven-diagonal Toeplitz and clamped-beam near-Toeplitz matrices,
together with symmetric positive definiteness, invertibility, and strict determinant positivity for
the pentadiagonal factors `pentadiagBMat` (`B_n`), `pentadiagBTildeMat` (`B̃_n`), and the product
factors `prodDMat` (`D_n = B_n C_n`) and `prodDTildeMat` (`D̃_n = B̃_n C_n`).

## Main declarations

- `SevenDiagToeplitz.toeplitzSevenDiagMat_eq_lowRank`,
  `SevenDiagToeplitz.nearToeplitzSevenDiagMat_eq_lowRank`,
  `SevenDiagToeplitz.dotProduct_pentadiagBMat_mulVec`,
  `SevenDiagToeplitz.posDef_pentadiagBMat`,
  `SevenDiagToeplitz.isUnit_pentadiagBMat`,
  `SevenDiagToeplitz.det_pentadiagBMat_pos`,
  `SevenDiagToeplitz.posDef_pentadiagBTildeMat`,
  `SevenDiagToeplitz.isUnit_pentadiagBTildeMat`,
  `SevenDiagToeplitz.det_pentadiagBTildeMat_pos`,
  `SevenDiagToeplitz.isUnit_prodDMat`,
  `SevenDiagToeplitz.det_prodDMat_pos`,
  `SevenDiagToeplitz.isUnit_prodDTildeMat`,
  `SevenDiagToeplitz.det_prodDTildeMat_pos`.

## Source correspondence

`seven_diag_man.tex` (`arXiv:2103.09868v1`), Sections 3–4
(`\label{sec:Toeplitz}`, `\label{banded}`, lines 333–370; `\label{lemma:spdB}`, lines 378–389;
`\label{sec:Toeplitznear}`, lines 684–703; `\label{lem:btspd}`, lines 715–726).

## Formalization notes

None in this module; see `Papers/arxiv-2103.09868/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Real

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

private lemma sum_fin_ite_int_eq {n : ℕ} (f : Fin n → ℝ) (t : ℤ) (d : ℝ)
    (hin : ∀ k : Fin n, (k : ℤ) = t → f k = d) (hout : (t < 0 ∨ (n : ℤ) ≤ t) → d = 0) :
    (∑ k : Fin n, if (k : ℤ) = t then f k else 0) = d := by
  by_cases ht : 0 ≤ t ∧ t < (n : ℤ)
  · let k₀ : Fin n := ⟨t.toNat, by omega⟩
    have heq : ∀ k : Fin n, ((k : ℤ) = t) ↔ k = k₀ := fun k ↦ by simp only [Fin.ext_iff, k₀]; omega
    simp [heq, hin k₀ (by dsimp [k₀]; omega)]
  · rw [hout (by omega)]
    exact Finset.sum_eq_zero fun k _ ↦ by have := k.isLt; simp [show (k : ℤ) ≠ t by omega]

/-! ### 1. Rank-two decompositions of `toeplitzSevenDiagMat` and `nearToeplitzSevenDiagMat` -/

section LowRankDecompositions

private def bBandSeq (d : ℤ) : ℝ :=
  if d = 0 then 6 else if d = 1 ∨ d = -1 then -4 else if d = 2 ∨ d = -2 then 1 else 0

private lemma bBandSeq_of_abs_gt_two {d : ℤ} (hd : 3 ≤ d ∨ d ≤ -3) : bBandSeq d = 0 := by
  dsimp only [bBandSeq]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma pentadiagBMat_eq_bBandSeq (n : ℕ) (i k : Fin n) :
    pentadiagBMat n i k = bBandSeq ((i : ℤ) - (k : ℤ)) := by
  rw [pentadiagBMat_apply]; dsimp only [bBandSeq]
  have h0 : (i = k) ↔ (i : ℤ) - (k : ℤ) = 0 := by simp [Fin.ext_iff]; omega
  have h1 : (((i : ℤ) - (k : ℤ)).natAbs = 1) ↔
      ((i : ℤ) - (k : ℤ) = 1 ∨ (i : ℤ) - (k : ℤ) = -1) := by omega
  have h2 : (((i : ℤ) - (k : ℤ)).natAbs = 2) ↔
      ((i : ℤ) - (k : ℤ) = 2 ∨ (i : ℤ) - (k : ℤ) = -2) := by omega
  simp only [h0, h1, h2]

private lemma bBandSeq_conv (n : ℕ) (i j : Fin n) :
    8 * bBandSeq ((i : ℤ) - (j : ℤ)) +
      (-bBandSeq ((i : ℤ) - (j : ℤ) + 1) + -bBandSeq ((i : ℤ) - (j : ℤ) - 1)) =
      toeplitzSevenDiagMat n i j := by
  rw [toeplitzSevenDiagMat_apply]
  set d : ℤ := (i : ℤ) - (j : ℤ)
  rcases hd : d.natAbs with _ | _ | _ | _ | m
  · rw [show d = 0 by omega]; norm_num [bBandSeq]
  · rcases (by omega : d = 1 ∨ d = -1) with h | h <;> (rw [h]; norm_num [bBandSeq])
  · rcases (by omega : d = 2 ∨ d = -2) with h | h <;> (rw [h]; norm_num [bBandSeq])
  · rcases (by omega : d = 3 ∨ d = -3) with h | h <;> (rw [h]; norm_num [bBandSeq])
  · rw [bBandSeq_of_abs_gt_two (by omega), bBandSeq_of_abs_gt_two (by omega),
      bBandSeq_of_abs_gt_two (by omega)]
    change (8 : ℝ) * 0 + (-0 + -0) = 0; ring

/-- **Rank-two factorization of the seven-diagonal Toeplitz matrix**:
`toeplitzSevenDiagMat n = prodDMat n + cornerUMat n * (cornerVMat n)ᵀ` for every `n : ℕ`. -/
theorem toeplitzSevenDiagMat_eq_lowRank (n : ℕ) :
    toeplitzSevenDiagMat n = prodDMat n + cornerUMat n * (cornerVMat n)ᵀ := by
  ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  rw [prodDMat_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hterm : ∀ k : Fin n, pentadiagBMat n i k * tridiagCMat n k j =
      (if k = j then 8 * bBandSeq ((i : ℤ) - (j : ℤ)) else 0) +
        ((if (k : ℤ) = (j : ℤ) - 1 then -bBandSeq ((i : ℤ) - (j : ℤ) + 1) else 0) +
          (if (k : ℤ) = (j : ℤ) + 1 then -bBandSeq ((i : ℤ) - (j : ℤ) - 1) else 0)) := fun k ↦ by
    rw [pentadiagBMat_eq_bBandSeq, tridiagCMat_apply]
    by_cases hkj : k = j
    · subst hkj; simp [show ¬ ((k : ℤ) = (k : ℤ) - 1) by omega,
        show ¬ ((k : ℤ) = (k : ℤ) + 1) by omega]; ring
    · have hkj_val : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hkj
      simp only [hkj, ↓reduceIte]
      by_cases h1 : ((k : ℤ) - (j : ℤ)).natAbs = 1
      · simp only [h1, ↓reduceIte]
        rcases (by omega : (k : ℤ) = (j : ℤ) - 1 ∨ (k : ℤ) = (j : ℤ) + 1) with hc | hc
        · simp only [hc, show ¬ ((j : ℤ) - 1 = (j : ℤ) + 1) by omega, ↓reduceIte,
            show (i : ℤ) - ((j : ℤ) - 1) = (i : ℤ) - (j : ℤ) + 1 by ring]; ring
        · simp only [hc, show ¬ ((j : ℤ) + 1 = (j : ℤ) - 1) by omega, ↓reduceIte,
            show (i : ℤ) - ((j : ℤ) + 1) = (i : ℤ) - (j : ℤ) - 1 by ring]; ring
      · simp only [h1, show ¬ ((k : ℤ) = (j : ℤ) - 1) by omega,
          show ¬ ((k : ℤ) = (j : ℤ) + 1) by omega, ↓reduceIte]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hdiag : (if j ∈ Finset.univ then 8 * bBandSeq ((i : ℤ) - (j : ℤ)) else 0) =
      8 * bBandSeq ((i : ℤ) - (j : ℤ)) := by simp
  have hsub : (∑ k : Fin n, if (k : ℤ) = (j : ℤ) - 1 then -bBandSeq ((i : ℤ) - (j : ℤ) + 1)
      else 0) + cornerUMat n i 0 * (cornerVMat n)ᵀ 0 j = -bBandSeq ((i : ℤ) - (j : ℤ) + 1) := by
    rw [Matrix.transpose_apply, cornerUMat_apply, cornerVMat_apply]
    dsimp only [Fin.val_zero, ↓reduceIte]
    by_cases hj0 : (j : ℕ) = 0
    · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
      simp only [hj0, ↓reduceIte, mul_one, zero_add, Nat.cast_zero, sub_zero]
      by_cases hi0 : (i : ℕ) = 0
      · norm_num [hi0, show (i : ℤ) = 0 by omega, bBandSeq]
      · by_cases hi1 : (i : ℕ) = 1
        · norm_num [hi0, hi1, show (i : ℤ) = 1 by omega, bBandSeq]
        · simp only [hi0, hi1, ↓reduceIte]; rw [bBandSeq_of_abs_gt_two (by omega), neg_zero]
    · rw [sum_fin_ite_int_eq _ _ (-bBandSeq ((i : ℤ) - (j : ℤ) + 1)) (fun _ _ ↦ rfl)
        (fun h ↦ absurd h (by omega))]
      simp [hj0]
  have hsup : (∑ k : Fin n, if (k : ℤ) = (j : ℤ) + 1 then -bBandSeq ((i : ℤ) - (j : ℤ) - 1)
      else 0) + cornerUMat n i 1 * (cornerVMat n)ᵀ 1 j = -bBandSeq ((i : ℤ) - (j : ℤ) - 1) := by
    rw [Matrix.transpose_apply, cornerUMat_apply, cornerVMat_apply]
    simp only [show ((1 : Fin 2) : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases hjn : (j : ℕ) + 1 = n
    · rw [Finset.sum_eq_zero fun k _ ↦ by
          have := k.isLt; exact ite_eq_right_iff.mpr fun h ↦ by omega]
      simp only [hjn, ↓reduceIte, mul_one, zero_add]
      by_cases hin1 : (i : ℕ) + 1 = n
      · norm_num [hin1, show (i : ℤ) - (j : ℤ) - 1 = -1 by omega, bBandSeq]
      · by_cases hin2 : (i : ℕ) + 2 = n
        · norm_num [hin1, hin2, show (i : ℤ) - (j : ℤ) - 1 = -2 by omega, bBandSeq]
        · simp only [hin1, hin2, ↓reduceIte]; rw [bBandSeq_of_abs_gt_two (by omega), neg_zero]
    · rw [sum_fin_ite_int_eq _ _ (-bBandSeq ((i : ℤ) - (j : ℤ) - 1)) (fun _ _ ↦ rfl)
        (fun h ↦ absurd h (by omega))]
      simp [hjn]
  rw [hdiag, ← bBandSeq_conv n i j]; linarith

/-- **Rank-two factorization of the clamped-beam near-Toeplitz seven-diagonal matrix** (`3 ≤ n`):
`nearToeplitzSevenDiagMat n = prodDTildeMat n + (2 : ℝ) • (cornerUMat n * (cornerVMat n)ᵀ)`. -/
theorem nearToeplitzSevenDiagMat_eq_lowRank {n : ℕ} (hn : 3 ≤ n) :
    nearToeplitzSevenDiagMat n =
      prodDTildeMat n + (2 : ℝ) • (cornerUMat n * (cornerVMat n)ᵀ) := by
  let e₀ : Fin n := ⟨0, by omega⟩; let eₙ : Fin n := ⟨n - 1, by omega⟩
  have hdecomp : prodDTildeMat n + (2 : ℝ) • (cornerUMat n * (cornerVMat n)ᵀ) =
      toeplitzSevenDiagMat n + ((Matrix.single e₀ e₀ (1 : ℝ) * tridiagCMat n +
        Matrix.single eₙ eₙ (1 : ℝ) * tridiagCMat n) + cornerUMat n * (cornerVMat n)ᵀ) := by
    rw [prodDTildeMat_def, pentadiagBTildeMat_eq_add_single (by omega), Matrix.add_mul,
      Matrix.add_mul, ← prodDMat_def, two_smul, toeplitzSevenDiagMat_eq_lowRank]
    dsimp only [e₀, eₙ]; abel
  rw [hdecomp]; ext i j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hs : ∀ p : Fin n, (Matrix.single p p (1 : ℝ) * tridiagCMat n) i j =
      if i = p then tridiagCMat n p j else 0 := fun p ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · by_cases hip : i = p <;> simp [hip, eq_comm]
    · intro k _ hkp; simp [Ne.symm hkp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [nearToeplitzSevenDiagMat_def, toeplitzSevenDiagMat_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, hs e₀, hs eₙ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.transpose_apply, cornerUMat_apply, cornerUMat_apply, cornerVMat_apply, cornerVMat_apply]
  dsimp only [Fin.val_zero, ↓reduceIte]
  simp only [show ((1 : Fin 2) : ℕ) ≠ 0 by decide, ↓reduceIte]
  suffices hdiff : ((if i = e₀ then tridiagCMat n e₀ j else 0) +
      (if i = eₙ then tridiagCMat n eₙ j else 0)) +
      ((if (i : ℕ) = 0 then (4 : ℝ) else if (i : ℕ) = 1 then -1 else 0) *
        (if (j : ℕ) = 0 then 1 else 0) +
        (if (i : ℕ) + 1 = n then 4 else if (i : ℕ) + 2 = n then -1 else 0) *
          (if (j : ℕ) + 1 = n then 1 else 0)) =
      sevenDiagMat n 68 (-40) i j - sevenDiagMat n 56 (-39) i j by linarith
  have hsub : sevenDiagMat n 68 (-40) i j - sevenDiagMat n 56 (-39) i j =
      if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 12 else 0)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
            ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n) then -1
        else 0
      else 0 := by
    rw [sevenDiagMat_apply, sevenDiagMat_apply]
    by_cases h1 : i = j
    · simp only [h1, ↓reduceIte]; by_cases h2 : (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n <;> norm_num [h2]
    · have hv : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne h1
      have hd1 : (((i : ℤ) - (j : ℤ)).natAbs = 1) ↔
          ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [h1, hv, hd1, ↓reduceIte]
      split_ifs <;> norm_num
  rw [hsub]
  have he0_iff : (i = e₀) ↔ (i : ℕ) = 0 := by simp [Fin.ext_iff, e₀]
  have hen_iff : (i = eₙ) ↔ (i : ℕ) + 1 = n := by simp only [Fin.ext_iff, eₙ]; omega
  have hc0 : tridiagCMat n e₀ j =
      if (j : ℕ) = 0 then 8 else if (j : ℕ) = 1 then -1 else 0 := by
    rw [tridiagCMat_apply]
    have h0 : (e₀ = j) ↔ (j : ℕ) = 0 := by simp [Fin.ext_iff, e₀, eq_comm]
    have h1 : (((e₀ : ℤ) - (j : ℤ)).natAbs = 1) ↔ (j : ℕ) = 1 := by dsimp [e₀]; omega
    simp only [h0, h1]
  have hcn : tridiagCMat n eₙ j =
      if (j : ℕ) + 1 = n then 8 else if (j : ℕ) + 2 = n then -1 else 0 := by
    rw [tridiagCMat_apply]
    have h0 : (eₙ = j) ↔ (j : ℕ) + 1 = n := by simp only [Fin.ext_iff, eₙ]; omega
    have h1 : (((eₙ : ℤ) - (j : ℤ)).natAbs = 1) ↔ (j : ℕ) + 2 = n := by dsimp [eₙ]; omega
    simp only [h0, h1]
  rw [ite_congr (propext he0_iff) (fun _ ↦ hc0) (fun _ ↦ rfl),
    ite_congr (propext hen_iff) (fun _ ↦ hcn) (fun _ ↦ rfl)]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp only [hij, ↓reduceIte]
    rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n ∨ (1 ≤ (j : ℕ) ∧ (j : ℕ) + 1 < n)) with
      h0 | hn1 | hmid
    · norm_num [h0, show ¬ ((0 : ℕ) + 1 = n) by omega]
    · norm_num [hn1, show ¬ ((j : ℕ) = 0) by omega, show ¬ ((j : ℕ) = 1) by omega,
        show ¬ ((j : ℕ) + 2 = n) by omega]
    · norm_num [show ¬ ((j : ℕ) = 0) by omega, show ¬ ((j : ℕ) + 1 = n) by omega]
  · simp only [hij, ↓reduceIte]
    by_cases h01 : (i : ℕ) = 0 ∧ (j : ℕ) = 1
    · norm_num [h01.1, h01.2, show ¬ (0 + 1 = n) by omega, show ¬ (1 + 1 = n) by omega]
    · by_cases h10 : (i : ℕ) = 1 ∧ (j : ℕ) = 0
      · norm_num [h10.1, h10.2, show ¬ (1 + 1 = n) by omega, show ¬ (0 + 1 = n) by omega]
      · by_cases hn21 : (i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n
        · have hi0 : ¬ ((i : ℕ) = 0) := by omega
          have hj0 : ¬ ((j : ℕ) = 0) := by omega
          have hij1 : (i : ℕ) + 1 = (j : ℕ) := by omega
          simp [hn21.1, hn21.2, hi0, hj0, hij1, hj_lt.ne]
        · by_cases hn12 : (i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n
          · have hi0 : ¬ ((i : ℕ) = 0) := by omega
            have hj0 : ¬ ((j : ℕ) = 0) := by omega
            have hji : (j : ℕ) + 1 = (i : ℕ) := by omega
            simp [hn12.1, hn12.2, hi0, hj0, hji, hi_lt.ne]
          · have hfalse : ¬ (((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
                ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n)) := by
              tauto
            rw [show (if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
                if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
                  ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n)
                then (-1 : ℝ) else 0 else 0) = 0 by simp [hfalse]]
            have ha : (if (i : ℕ) = 0 then if (j : ℕ) = 0 then (8 : ℝ) else if (j : ℕ) = 1 then -1
                else 0 else 0) + (if (i : ℕ) = 0 then (4 : ℝ) else if (i : ℕ) = 1 then -1 else 0) *
                (if (j : ℕ) = 0 then 1 else 0) = 0 := by
              by_cases hj0 : (j : ℕ) = 0
              · norm_num [hj0, show ¬ ((i : ℕ) = 0) by omega, show ¬ ((i : ℕ) = 1) by omega]
              · by_cases hi0 : (i : ℕ) = 0
                · norm_num [hi0, hj0, show ¬ ((j : ℕ) = 1) by omega]
                · norm_num [hi0, hj0]
            have hb : (if (i : ℕ) + 1 = n then if (j : ℕ) + 1 = n then (8 : ℝ)
                else if (j : ℕ) + 2 = n then -1 else 0 else 0) +
                (if (i : ℕ) + 1 = n then (4 : ℝ) else if (i : ℕ) + 2 = n then -1 else 0) *
                  (if (j : ℕ) + 1 = n then 1 else 0) = 0 := by
              by_cases hjn1 : (j : ℕ) + 1 = n
              · norm_num [hjn1, show ¬ ((i : ℕ) + 1 = n) by omega,
                  show ¬ ((i : ℕ) + 2 = n) by omega]
              · by_cases hin1 : (i : ℕ) + 1 = n
                · norm_num [hin1, hjn1, show ¬ ((j : ℕ) + 2 = n) by omega]
                · norm_num [hin1, hjn1]
            linarith

end LowRankDecompositions

/-! ### 2. Positive definiteness of `pentadiagBMat`, `pentadiagBTildeMat`, and product matrices -/

section PositiveDefiniteness

private def secondDiffMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin n) ℝ :=
  Matrix.of fun r j ↦ if (r : ℕ) = (j : ℕ) then 1 else if (r : ℕ) = (j : ℕ) + 1 then -2
    else if (r : ℕ) = (j : ℕ) + 2 then 1 else 0

private lemma secondDiffMat_transpose_mul_self (n : ℕ) :
    (secondDiffMat n)ᵀ * secondDiffMat n = pentadiagBMat n := by
  have hle : ∀ i j : Fin n, i ≤ j →
      ((secondDiffMat n)ᵀ * secondDiffMat n) i j = pentadiagBMat n i j := fun i j hij ↦ by
    have hi_lt := i.isLt; have hj_lt := j.isLt
    rw [Matrix.mul_apply, pentadiagBMat_apply]
    let row₀ : Fin (n + 2) := ⟨(i : ℕ), by omega⟩
    let row₁ : Fin (n + 2) := ⟨(i : ℕ) + 1, by omega⟩
    let row₂ : Fin (n + 2) := ⟨(i : ℕ) + 2, by omega⟩
    have h01 : row₀ ≠ row₁ := fun h ↦ by simpa [row₀, row₁] using congrArg Fin.val h
    have h02 : row₀ ≠ row₂ := fun h ↦ by simpa [row₀, row₂] using congrArg Fin.val h
    have h12 : row₁ ≠ row₂ := fun h ↦ by simpa [row₁, row₂] using congrArg Fin.val h
    rw [← Finset.sum_subset (s₁ := {row₀, row₁, row₂}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      dsimp only [Matrix.transpose_apply, secondDiffMat, Matrix.of_apply, row₀, row₁, row₂]
      rcases (by omega : (i : ℕ) = (j : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) ∨
          (i : ℕ) + 2 = (j : ℕ) ∨ (i : ℕ) + 3 ≤ (j : ℕ)) with h | h | h | h
      · have heq : i = j := Fin.ext h
        subst heq; simp; norm_num
      · have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
        simp [hne, ← h, show ¬ ((i : ℕ) = (i : ℕ) + 1 + 1) by omega,
          show ¬ ((i : ℕ) = (i : ℕ) + 1 + 2) by omega]; norm_num
      · have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
        simp [hne, ← h, show ¬ ((i : ℕ) = (i : ℕ) + 2 + 1) by omega,
          show ¬ ((i : ℕ) = (i : ℕ) + 2 + 2) by omega]
      · have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
        simp [hne, show ¬ (((i : ℤ) - (j : ℤ)).natAbs = 1) by omega,
          show ¬ (((i : ℤ) - (j : ℤ)).natAbs = 2) by omega,
          show ¬ ((i : ℕ) = (j : ℕ)) by omega, show ¬ ((i : ℕ) = (j : ℕ) + 1) by omega,
          show ¬ ((i : ℕ) = (j : ℕ) + 2) by omega, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega,
          show ¬ ((i : ℕ) + 2 = (j : ℕ)) by omega, show ¬ ((i : ℕ) + 2 = (j : ℕ) + 1) by omega]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
        row₀, row₁, row₂] at hr
      simp [Matrix.transpose_apply, secondDiffMat, Matrix.of_apply, hr.1, hr.2.1, hr.2.2]
  ext i j
  by_cases hij : i ≤ j
  · exact hle i j hij
  · have hsymL : ((secondDiffMat n)ᵀ * secondDiffMat n) i j =
        ((secondDiffMat n)ᵀ * secondDiffMat n) j i := by
      simpa using (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
        (Matrix.transpose_mul (secondDiffMat n)ᵀ (secondDiffMat n))).symm
    have hsymR : pentadiagBMat n j i = pentadiagBMat n i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) (pentadiagBMat_isSymm n).symm
    rw [hsymL, hle j i (lt_of_not_ge hij).le, hsymR]

private lemma secondDiffMat_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (r : Fin (n + 2)) :
    let g : ℤ → ℝ := fun t ↦ if ht : 0 ≤ t ∧ t < (n : ℤ) then x ⟨t.toNat, by omega⟩ else 0
    (secondDiffMat n *ᵥ x) r = g (r : ℤ) - 2 * g ((r : ℤ) - 1) + g ((r : ℤ) - 2) := by
  intro g; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin n, secondDiffMat n r j * x j =
      (if (j : ℤ) = (r : ℤ) then x j else 0) +
        ((if (j : ℤ) = (r : ℤ) - 1 then -2 * x j else 0) +
          (if (j : ℤ) = (r : ℤ) - 2 then x j else 0)) := fun j ↦ by
    dsimp only [secondDiffMat, Matrix.of_apply]
    have h0' : (r : ℕ) = (j : ℕ) ↔ (j : ℤ) = (r : ℤ) := by omega
    have h1' : (r : ℕ) = (j : ℕ) + 1 ↔ (j : ℤ) = (r : ℤ) - 1 := by omega
    have h2' : (r : ℕ) = (j : ℕ) + 2 ↔ (j : ℤ) = (r : ℤ) - 2 := by omega
    rw [ite_congr (propext h0') (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext h1') (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext h2') (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rcases eq_or_ne (j : ℤ) (r : ℤ) with h0 | h0 <;>
      rcases eq_or_ne (j : ℤ) ((r : ℤ) - 1) with h1 | h1 <;>
      rcases eq_or_ne (j : ℤ) ((r : ℤ) - 2) with h2 | h2
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · simp only [h0, ↓reduceIte, show ¬ ((r : ℤ) = (r : ℤ) - 1) by omega,
        show ¬ ((r : ℤ) = (r : ℤ) - 2) by omega]; ring
    · exfalso; omega
    · simp only [h1, show ¬ ((r : ℤ) - 1 = (r : ℤ)) by omega,
        show ¬ ((r : ℤ) - 1 = (r : ℤ) - 2) by omega, ↓reduceIte]; ring
    · simp only [h2, show ¬ ((r : ℤ) - 2 = (r : ℤ)) by omega,
        show ¬ ((r : ℤ) - 2 = (r : ℤ) - 1) by omega, ↓reduceIte]; ring
    · simp only [h0, h1, h2, ↓reduceIte]; ring
  have hg : ∀ (t : ℤ) (k : Fin n), (k : ℤ) = t → x k = g t := fun t k hk ↦ by
    dsimp only [g]
    rw [dite_eq_left (⟨by omega, by have := k.isLt; omega⟩ : 0 ≤ t ∧ t < (n : ℤ))]
    exact congrArg x (Fin.ext (by dsimp only; omega))
  have hg_out : ∀ t : ℤ, (t < 0 ∨ (n : ℤ) ≤ t) → g t = 0 := fun t ht ↦
    dite_eq_right_iff.mpr fun h ↦ by omega
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_fin_ite_int_eq _ _ _ (hg _) (hg_out _),
    sum_fin_ite_int_eq _ _ (-2 * g ((r : ℤ) - 1)) (fun k hk ↦ by rw [hg _ k hk])
      (fun h ↦ by rw [hg_out _ h, mul_zero]),
    sum_fin_ite_int_eq _ _ _ (hg _) (hg_out _)]
  ring

private lemma secondDiffMat_mulVec_injective (n : ℕ) :
    Function.Injective (secondDiffMat n).mulVec := by
  have hzero : ∀ x : Fin n → ℝ, secondDiffMat n *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    suffices hall : ∀ m : ℕ, (hm : m < n) → x ⟨m, hm⟩ = 0 by ext ⟨m, hm⟩; exact hall m hm
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hrow : (secondDiffMat n *ᵥ x) ⟨m, by omega⟩ = 0 := by
        simpa using congr_fun hx ⟨m, by omega⟩
      rw [secondDiffMat_mulVec_apply] at hrow
      dsimp only at hrow
      have h0 : (if ht : 0 ≤ (m : ℤ) ∧ (m : ℤ) < (n : ℤ) then x ⟨(m : ℤ).toNat, by omega⟩
          else 0) = x ⟨m, hm⟩ := by
        rw [dite_eq_left (⟨by omega, by omega⟩ : 0 ≤ (m : ℤ) ∧ (m : ℤ) < (n : ℤ))]
        exact congrArg x (Fin.ext (by dsimp only; omega))
      have h1 : (if ht : 0 ≤ (m : ℤ) - 1 ∧ (m : ℤ) - 1 < (n : ℤ) then
          x ⟨((m : ℤ) - 1).toNat, by omega⟩ else 0) = 0 := by
        split_ifs with ht
        · exact ih (((m : ℤ) - 1).toNat) (by omega) _
        · rfl
      have h2 : (if ht : 0 ≤ (m : ℤ) - 2 ∧ (m : ℤ) - 2 < (n : ℤ) then
          x ⟨((m : ℤ) - 2).toNat, by omega⟩ else 0) = 0 := by
        split_ifs with ht
        · exact ih (((m : ℤ) - 2).toNat) (by omega) _
        · rfl
      rw [h0, h1, h2] at hrow; linarith
  intro x y hxy
  exact sub_eq_zero.mp (hzero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- Explicit sum-of-squares quadratic form identity for `pentadiagBMat n` when `2 ≤ n`. -/
theorem dotProduct_pentadiagBMat_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (pentadiagBMat n *ᵥ x) =
      (x ⟨0, by omega⟩) ^ 2 + (2 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 +
        (∑ k : Fin (n - 2),
          (x ⟨k, by omega⟩ - 2 * x ⟨(k : ℕ) + 1, by omega⟩ + x ⟨(k : ℕ) + 2, by omega⟩) ^ 2) +
        (2 * x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) ^ 2 + (x ⟨n - 1, by omega⟩) ^ 2 := by
  let y : Fin (n + 2) → ℝ := secondDiffMat n *ᵥ x
  let g : ℤ → ℝ := fun t ↦ if ht : 0 ≤ t ∧ t < (n : ℤ) then x ⟨t.toNat, by omega⟩ else 0
  have hgi : ∀ (m : ℕ) (hm : m < n), g (m : ℤ) = x ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [g]; rw [dite_eq_left (⟨by omega, by omega⟩ : 0 ≤ (m : ℤ) ∧ (m : ℤ) < (n : ℤ))]
    exact congrArg x (Fin.ext (by dsimp only; omega))
  let e : Fin ((n - 2) + 4) ≃ Fin (n + 2) := finCongr (by omega)
  have hgram : x ⬝ᵥ (pentadiagBMat n *ᵥ x) = ∑ s : Fin ((n - 2) + 4), (y (e s)) ^ 2 := by
    rw [← secondDiffMat_transpose_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hgram, Fin.sum_univ_castSucc (n := (n - 2) + 3), Fin.sum_univ_castSucc (n := (n - 2) + 2),
    Fin.sum_univ_succ (n := (n - 2) + 1), Fin.sum_univ_succ (n := n - 2)]
  have heval : ∀ s : Fin ((n - 2) + 4), y (e s) =
      g (s : ℤ) - 2 * g ((s : ℤ) - 1) + g ((s : ℤ) - 2) := fun s ↦ by
    have hs := secondDiffMat_mulVec_apply n x (e s)
    dsimp only [e, finCongr_apply, Fin.val_cast] at hs ⊢
    exact hs
  simp only [heval, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ]
  have hg_m1 : g (-1) = 0 := dite_eq_right_iff.mpr fun h ↦ by omega
  have hg_m2 : g (-2) = 0 := dite_eq_right_iff.mpr fun h ↦ by omega
  have hg_n : g (n : ℤ) = 0 := dite_eq_right_iff.mpr fun h ↦ by omega
  have hg_n1 : g ((n : ℤ) + 1) = 0 := dite_eq_right_iff.mpr fun h ↦ by omega
  have ht0 : g ((0 : ℕ) : ℤ) - 2 * g (((0 : ℕ) : ℤ) - 1) + g (((0 : ℕ) : ℤ) - 2) =
      x ⟨0, by omega⟩ := by
    rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, show ((0 : ℕ) : ℤ) - 2 = -2 by norm_num,
      hg_m1, hg_m2, hgi 0 (by omega)]; ring
  have ht1 : g ((0 + 1 : ℕ) : ℤ) - 2 * g (((0 + 1 : ℕ) : ℤ) - 1) +
      g (((0 + 1 : ℕ) : ℤ) - 2) = x ⟨1, by omega⟩ - 2 * x ⟨0, by omega⟩ := by
    rw [show ((0 + 1 : ℕ) : ℤ) = (1 : ℕ) by norm_num,
      show ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) by norm_num,
      show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, hgi 1 (by omega), hgi 0 (by omega), hg_m1]; ring
  have htn : g (((n - 2) + 2 : ℕ) : ℤ) - 2 * g ((((n - 2) + 2 : ℕ) : ℤ) - 1) +
      g ((((n - 2) + 2 : ℕ) : ℤ) - 2) = x ⟨n - 2, by omega⟩ - 2 * x ⟨n - 1, by omega⟩ := by
    rw [show (((n - 2) + 2 : ℕ) : ℤ) = (n : ℤ) by omega,
      show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
      show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, hg_n, hgi (n - 1) (by omega),
      hgi (n - 2) (by omega)]; ring
  have htn1 : g (((n - 2) + 3 : ℕ) : ℤ) - 2 * g ((((n - 2) + 3 : ℕ) : ℤ) - 1) +
      g ((((n - 2) + 3 : ℕ) : ℤ) - 2) = x ⟨n - 1, by omega⟩ := by
    rw [show (((n - 2) + 3 : ℕ) : ℤ) = (n : ℤ) + 1 by omega,
      show (n : ℤ) + 1 - 1 = (n : ℤ) by ring,
      show (n : ℤ) + 1 - 2 = ((n - 1 : ℕ) : ℤ) by omega, hg_n1, hg_n, hgi (n - 1) (by omega)]; ring
  have hmid : (∑ k : Fin (n - 2), (g (((k : ℕ) + 1 + 1 : ℕ) : ℤ) -
      2 * g ((((k : ℕ) + 1 + 1 : ℕ) : ℤ) - 1) + g ((((k : ℕ) + 1 + 1 : ℕ) : ℤ) - 2)) ^ 2) =
      ∑ k : Fin (n - 2),
        (x ⟨k, by omega⟩ - 2 * x ⟨(k : ℕ) + 1, by omega⟩ + x ⟨(k : ℕ) + 2, by omega⟩) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      have := k.isLt
      have hc2 : (((k : ℕ) + 1 + 1 : ℕ) : ℤ) = (((k : ℕ) + 2 : ℕ) : ℤ) := by omega
      have hc1 : ((((k : ℕ) + 1 + 1 : ℕ) : ℤ) - 1) = (((k : ℕ) + 1 : ℕ) : ℤ) := by omega
      have hc0 : ((((k : ℕ) + 1 + 1 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
      rw [hc2, hc1, hc0, hgi ((k : ℕ) + 2) (by omega), hgi ((k : ℕ) + 1) (by omega),
        hgi k (by omega)]
      ring
  rw [ht0, ht1, htn, htn1, hmid]; ring

/-- `pentadiagBMat n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_pentadiagBMat (n : ℕ) : (pentadiagBMat n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (pentadiagBMat_isSymm n)) fun x hx ↦ ?_
  rw [star_trivial, ← secondDiffMat_transpose_mul_self, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨r, hr⟩ := Function.ne_iff.mp fun h0 : secondDiffMat n *ᵥ x = 0 ↦
    hx ((secondDiffMat_mulVec_injective n) (by rw [h0, Matrix.mulVec_zero]))
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩

/-- `pentadiagBMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_pentadiagBMat (n : ℕ) : IsUnit (pentadiagBMat n) := (posDef_pentadiagBMat n).isUnit

/-- The determinant of `pentadiagBMat n` is strictly positive for every `n : ℕ`. -/
theorem det_pentadiagBMat_pos (n : ℕ) : 0 < (pentadiagBMat n).det :=
  (posDef_pentadiagBMat n).det_pos

/-- `pentadiagBTildeMat n` is symmetric positive definite for every `n : ℕ`. -/
theorem posDef_pentadiagBTildeMat (n : ℕ) : (pentadiagBTildeMat n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (pentadiagBTildeMat_isSymm n)) fun x hx ↦ ?_
  rw [star_trivial]
  rcases n with _ | _ | m
  · exact absurd (Subsingleton.elim x 0) hx
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hval : x ⬝ᵥ (pentadiagBTildeMat 1 *ᵥ x) = 7 * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, pentadiagBTildeMat_apply]; ring
    rw [hval]; positivity
  · rw [dotProduct_pentadiagBTildeMat_mulVec (by omega) x]
    have hBpos : 0 < x ⬝ᵥ (pentadiagBMat (m + 2) *ᵥ x) := by
      simpa using (posDef_pentadiagBMat (m + 2)).dotProduct_mulVec_pos hx
    linarith [sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨m + 2 - 1, by omega⟩)]

/-- `pentadiagBTildeMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_pentadiagBTildeMat (n : ℕ) : IsUnit (pentadiagBTildeMat n) :=
  (posDef_pentadiagBTildeMat n).isUnit

/-- The determinant of `pentadiagBTildeMat n` is strictly positive for every `n : ℕ`. -/
theorem det_pentadiagBTildeMat_pos (n : ℕ) : 0 < (pentadiagBTildeMat n).det :=
  (posDef_pentadiagBTildeMat n).det_pos

/-- `prodDMat n = pentadiagBMat n * tridiagCMat n` is invertible (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_prodDMat (n : ℕ) : IsUnit (prodDMat n) := by
  rw [prodDMat_def]; exact (isUnit_pentadiagBMat n).mul (isUnit_tridiagCMat n)

/-- The determinant of `prodDMat n` is strictly positive for every `n : ℕ`. -/
theorem det_prodDMat_pos (n : ℕ) : 0 < (prodDMat n).det := by
  rw [prodDMat_def, Matrix.det_mul]; exact mul_pos (det_pentadiagBMat_pos n) (det_tridiagCMat_pos n)

/-- `prodDTildeMat n = pentadiagBTildeMat n * tridiagCMat n` is invertible for every `n : ℕ`. -/
theorem isUnit_prodDTildeMat (n : ℕ) : IsUnit (prodDTildeMat n) := by
  rw [prodDTildeMat_def]; exact (isUnit_pentadiagBTildeMat n).mul (isUnit_tridiagCMat n)

/-- The determinant of `prodDTildeMat n` is strictly positive for every `n : ℕ`. -/
theorem det_prodDTildeMat_pos (n : ℕ) : 0 < (prodDTildeMat n).det := by
  rw [prodDTildeMat_def, Matrix.det_mul]
  exact mul_pos (det_pentadiagBTildeMat_pos n) (det_tridiagCMat_pos n)

end PositiveDefiniteness

end Papers.arxiv_2103_09868.SevenDiagToeplitz
