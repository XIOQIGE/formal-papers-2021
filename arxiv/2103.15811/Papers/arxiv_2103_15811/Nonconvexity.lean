module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.HyperbolicityEmbedding

import Papers.arxiv_2103_15811.EliminationIdeal

/-!
# Nonconvexity of `λ(S^{4,2})` and Strict Inclusion in `H(e^4_2)`

Formalizes the nonconvexity of the set `λ(S^{4,2})` of permuted eigenvalue vectors of `4 × 4`
`2`-locally positive semidefinite matrices and its strict inclusion `λ(S^{4,2}) ⊂ H(e^4_2)` inside
the closed hyperbolicity cone of the second elementary symmetric polynomial `e^4_2`. Specifically,
`(4, 4, -1, -1)` belongs to `H(e^4_2)` and equals the midpoint of `(4, 4, 0, -2)` and
`(4, 4, -2, 0)` in `λ(S^{4,2})`, yet `(4, 4, -1, -1) ∉ λ(S^{4,2})`.

## Main declarations

- `Papers.arxiv_2103_15811.vec44Neg1_mem_esymmHyperbolicityCone`:
  `(4, 4, -1, -1) ∈ H(e^4_2)`.
- `Papers.arxiv_2103_15811.vec44Neg20_mem_permutedEigenvalueSet`,
  `Papers.arxiv_2103_15811.vec440Neg2_mem_permutedEigenvalueSet`:
  `(4, 4, -2, 0), (4, 4, 0, -2) ∈ λ(S^{4,2})`.
- `Papers.arxiv_2103_15811.vec44Neg1_notMem_permutedEigenvalueSet`:
  `(4, 4, -1, -1) ∉ λ(S^{4,2})`.
- `Papers.arxiv_2103_15811.permutedEigenvalueSet_four_two_ssubset_esymmHyperbolicityCone`:
  strict inclusion `λ(S^{4,2}) ⊂ H(e^4_2)`.
- `Papers.arxiv_2103_15811.not_convex_permutedEigenvalueSet_four_two`:
  nonconvexity `¬ Convex ℝ (λ(S^{4,2}))`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`):
- Section 1 (line 62; ``, lines 63–69; ``, lines 71–73):
  `permutedEigenvalueSet_four_two_ssubset_esymmHyperbolicityCone`,
  `not_convex_permutedEigenvalueSet_four_two`, `vec44Neg1_notMem_permutedEigenvalueSet`,
  `vec440Neg2_mem_permutedEigenvalueSet`, `vec44Neg20_mem_permutedEigenvalueSet`.
- Section 4 (``, lines 410–412; elimination argument, lines 180–265):
  `vec44Neg1_mem_esymmHyperbolicityCone`, `vec44Neg1_notMem_permutedEigenvalueSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section Nonconvexity

/-- The vector `(4, 4, -1, -1)` belongs to the closed hyperbolicity cone `H(e^4_2)`. -/
theorem vec44Neg1_mem_esymmHyperbolicityCone :
    (![4, 4, -1, -1] : Fin 4 → ℝ) ∈ esymmHyperbolicityCone 4 2 := by
  rw [mem_esymmHyperbolicityCone_iff (by omega)]
  intro t ht
  rw [eval_esymm_four_two] at ht
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
  nlinarith

private def witnessThreeTwoMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -2

private lemma witnessThreeTwoMatrix_isHermitian : witnessThreeTwoMatrix.IsHermitian := by
  ext i j
  simp [witnessThreeTwoMatrix, eq_comm]

private lemma witnessThreeTwoMatrix_mem_locallyPosSemidefSet :
    witnessThreeTwoMatrix ∈ locallyPosSemidefSet 3 2 := by
  rw [mem_locallyPosSemidefSet_iff]
  refine isLocallyPosSemidef_two_of_diag_and_minors witnessThreeTwoMatrix_isHermitian
    (fun i ↦ by simp [witnessThreeTwoMatrix]) (fun i j hij ↦ ?_)
  simp only [witnessThreeTwoMatrix, Matrix.of_apply, ↓reduceIte, hij]
  norm_num

private lemma witnessThreeTwo_mem_permutedEigenvalueSet :
    (![4, 4, -2] : Fin 3 → ℝ) ∈ permutedEigenvalueSet 3 2 := by
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq]
  refine ⟨witnessThreeTwoMatrix,
    mem_locallyPosSemidefSet_iff.mp witnessThreeTwoMatrix_mem_locallyPosSemidefSet, ?_⟩
  rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h01 : ((0 : Fin 3) = 1) = False := by decide
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    witnessThreeTwoMatrix, Matrix.of_apply, ↓reduceIte, h01, h02, h10, h12, h20, h21,
    map_neg, map_ofNat]
  ring

/-- The vector `(4, 4, -2, 0)` belongs to `λ(S^{4,2})`. -/
theorem vec44Neg20_mem_permutedEigenvalueSet :
    (![4, 4, -2, 0] : Fin 4 → ℝ) ∈ permutedEigenvalueSet 4 2 := by
  have h := finAppend_zero_mem_permutedEigenvalueSet (n' := 3) (m := 1) (k := 2) (by omega)
    witnessThreeTwo_mem_permutedEigenvalueSet
  have heq : Fin.append (![4, 4, -2] : Fin 3 → ℝ) (0 : Fin 1 → ℝ) = ![4, 4, -2, 0] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at h

/-- The vector `(4, 4, 0, -2)` belongs to `λ(S^{4,2})`. -/
theorem vec440Neg2_mem_permutedEigenvalueSet :
    (![4, 4, 0, -2] : Fin 4 → ℝ) ∈ permutedEigenvalueSet 4 2 := by
  have heq : (![4, 4, 0, -2] : Fin 4 → ℝ) =
      (![4, 4, -2, 0] : Fin 4 → ℝ) ∘ Equiv.swap (2 : Fin 4) 3 := by
    ext i
    fin_cases i <;> rfl
  rw [heq, comp_perm_mem_permutedEigenvalueSet_iff]
  exact vec44Neg20_mem_permutedEigenvalueSet

private lemma offDiag_prod_neg_of_bounds {d x y z : ℝ}
    (hdiff : d * x = -(y + z)) (hd : d ^ 2 ≤ 1 / 9) (hx : x ^ 2 ≤ 25 / 9)
    (hy : 49 / 81 ≤ y ^ 2) :
    y * z < 0 := by
  have hbnd : d ^ 2 * x ^ 2 ≤ 25 / 81 :=
    (mul_le_mul hd hx (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hcsq := congrArg (· ^ 2) hdiff
  nlinarith only [hcsq, hbnd, hy]

/-- The vector `(4, 4, -1, -1)` does not belong to `λ(S^{4,2})`. -/
theorem vec44Neg1_notMem_permutedEigenvalueSet :
    (![4, 4, -1, -1] : Fin 4 → ℝ) ∉ permutedEigenvalueSet 4 2 := by
  intro hmem
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq] at hmem
  obtain ⟨X, hX, hcp⟩ := hmem
  have hXh : X.IsHermitian := hX.isHermitian
  have htr : X.trace = 6 := trace_eq_six_of_charpoly hcp
  have hsq : X * X = (3 : ℝ) • X + (4 : ℝ) • 1 := sq_eq_three_mul_add_four hXh hcp
  have hsym : ∀ i j : Fin 4, X j i = X i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hXh.eq i) j
  let m : Fin 4 → ℝ := fun i ↦ X i i
  let m01 : ℝ := m 0 * m 1 - X 0 1 ^ 2
  let m02 : ℝ := m 0 * m 2 - X 0 2 ^ 2
  let m03 : ℝ := m 0 * m 3 - X 0 3 ^ 2
  let m12 : ℝ := m 1 * m 2 - X 1 2 ^ 2
  let m13 : ℝ := m 1 * m 3 - X 1 3 ^ 2
  let m23 : ℝ := m 2 * m 3 - X 2 3 ^ 2
  have hm01 : 0 ≤ m01 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (0 : Fin 4) ≠ 1)
  have hm02 : 0 ≤ m02 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (0 : Fin 4) ≠ 2)
  have hm03 : 0 ≤ m03 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (0 : Fin 4) ≠ 3)
  have hm12 : 0 ≤ m12 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (1 : Fin 4) ≠ 2)
  have hm13 : 0 ≤ m13 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (1 : Fin 4) ≠ 3)
  have hm23 : 0 ≤ m23 := hX.two_by_two_minor_nonneg le_rfl (by simp) (by decide : (2 : Fin 4) ≠ 3)
  have htr4 : m 0 + m 1 + m 2 + m 3 = 6 := by
    simpa [m, Matrix.trace, Matrix.diag, Fin.sum_univ_four] using htr
  have hdiag (i : Fin 4) : (X * X) i i = 3 * m i + 4 := by
    simpa [m] using congr_fun (congr_fun hsq i) i
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hd3 := hdiag 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2,
    hsym 1 3, hsym 2 3] at hd0 hd1 hd2 hd3
  have heq0 : 3 * m 0 = 4 + m01 + m02 + m03 := by
    dsimp [m01, m02, m03, m] at *; linear_combination hd0 - m 0 * htr4
  have heq1 : 3 * m 1 = 4 + m01 + m12 + m13 := by
    dsimp [m01, m12, m13, m] at *; linear_combination hd1 - m 1 * htr4
  have heq2 : 3 * m 2 = 4 + m02 + m12 + m23 := by
    dsimp [m02, m12, m23, m] at *; linear_combination hd2 - m 2 * htr4
  have heq3 : 3 * m 3 = 4 + m03 + m13 + m23 := by
    dsimp [m03, m13, m23, m] at *; linear_combination hd3 - m 3 * htr4
  have hmsum : m01 + m02 + m03 + m12 + m13 + m23 = 1 := by
    linarith only [htr4, heq0, heq1, heq2, heq3]
  have hm0_lo : 4 / 3 ≤ m 0 := by linarith only [heq0, hm01, hm02, hm03]
  have hm1_lo : 4 / 3 ≤ m 1 := by linarith only [heq1, hm01, hm12, hm13]
  have hm2_lo : 4 / 3 ≤ m 2 := by linarith only [heq2, hm02, hm12, hm23]
  have hm3_lo : 4 / 3 ≤ m 3 := by linarith only [heq3, hm03, hm13, hm23]
  have hm0_hi : m 0 ≤ 5 / 3 := by linarith only [heq0, hmsum, hm12, hm13, hm23]
  have hm1_hi : m 1 ≤ 5 / 3 := by linarith only [heq1, hmsum, hm02, hm03, hm23]
  have hm2_hi : m 2 ≤ 5 / 3 := by linarith only [heq2, hmsum, hm01, hm03, hm13]
  have hm3_hi : m 3 ≤ 5 / 3 := by linarith only [heq3, hmsum, hm01, hm02, hm12]
  have hx01_lo : 7 / 9 ≤ X 0 1 ^ 2 := by
    dsimp [m01] at hmsum hm02 hm03 hm12 hm13 hm23
    nlinarith only [hm0_lo, hm1_lo, hmsum, hm02, hm03, hm12, hm13, hm23]
  have hx02_lo : 7 / 9 ≤ X 0 2 ^ 2 := by
    dsimp [m02] at hmsum hm01 hm03 hm12 hm13 hm23
    nlinarith only [hm0_lo, hm2_lo, hmsum, hm01, hm03, hm12, hm13, hm23]
  have hx03_lo : 7 / 9 ≤ X 0 3 ^ 2 := by
    dsimp [m03] at hmsum hm01 hm02 hm12 hm13 hm23
    nlinarith only [hm0_lo, hm3_lo, hmsum, hm01, hm02, hm12, hm13, hm23]
  have hx12_lo : 7 / 9 ≤ X 1 2 ^ 2 := by
    dsimp [m12] at hmsum hm01 hm02 hm03 hm13 hm23
    nlinarith only [hm1_lo, hm2_lo, hmsum, hm01, hm02, hm03, hm13, hm23]
  have hx13_lo : 7 / 9 ≤ X 1 3 ^ 2 := by
    dsimp [m13] at hmsum hm01 hm02 hm03 hm12 hm23
    nlinarith only [hm1_lo, hm3_lo, hmsum, hm01, hm02, hm03, hm12, hm23]
  have hx23_lo : 7 / 9 ≤ X 2 3 ^ 2 := by
    dsimp [m23] at hmsum hm01 hm02 hm03 hm12 hm13
    nlinarith only [hm2_lo, hm3_lo, hmsum, hm01, hm02, hm03, hm12, hm13]
  have hx01_hi : X 0 1 ^ 2 ≤ 25 / 9 := by
    dsimp [m01] at hm01; nlinarith only [hm0_lo, hm1_lo, hm0_hi, hm1_hi, hm01]
  have hx02_hi : X 0 2 ^ 2 ≤ 25 / 9 := by
    dsimp [m02] at hm02; nlinarith only [hm0_lo, hm2_lo, hm0_hi, hm2_hi, hm02]
  have hx03_hi : X 0 3 ^ 2 ≤ 25 / 9 := by
    dsimp [m03] at hm03; nlinarith only [hm0_lo, hm3_lo, hm0_hi, hm3_hi, hm03]
  have hoff {i j : Fin 4} (hij : i ≠ j) : (X * X) i j = 3 * X i j := by
    simpa [hij] using congr_fun (congr_fun hsq i) j
  have ho01 := hoff (by decide : (0 : Fin 4) ≠ 1)
  have ho02 := hoff (by decide : (0 : Fin 4) ≠ 2)
  have ho03 := hoff (by decide : (0 : Fin 4) ≠ 3)
  simp only [Matrix.mul_apply, Fin.sum_univ_four,
    hsym 1 2, hsym 1 3, hsym 2 3] at ho01 ho02 ho03
  have hd01 : (m 0 + m 1 - 3) * X 0 1 = -(X 0 2 * X 1 2 + X 0 3 * X 1 3) := by
    dsimp [m]; linarith only [ho01]
  have hd02 : (m 0 + m 2 - 3) * X 0 2 = -(X 0 1 * X 1 2 + X 0 3 * X 2 3) := by
    dsimp [m]; linarith only [ho02]
  have hd03 : (m 0 + m 3 - 3) * X 0 3 = -(X 0 1 * X 1 3 + X 0 2 * X 2 3) := by
    dsimp [m]; linarith only [ho03]
  have hp1 : X 0 2 * X 1 2 * (X 0 3 * X 1 3) < 0 :=
    offDiag_prod_neg_of_bounds hd01
      (by nlinarith only [hm0_lo, hm1_lo, hm0_hi, hm1_hi]) hx01_hi
      (by nlinarith only [hx02_lo, hx12_lo])
  have hp2 : X 0 1 * X 1 2 * (X 0 3 * X 2 3) < 0 :=
    offDiag_prod_neg_of_bounds hd02
      (by nlinarith only [hm0_lo, hm2_lo, hm0_hi, hm2_hi]) hx02_hi
      (by nlinarith only [hx01_lo, hx12_lo])
  have hp3 : X 0 1 * X 1 3 * (X 0 2 * X 2 3) < 0 :=
    offDiag_prod_neg_of_bounds hd03
      (by nlinarith only [hm0_lo, hm3_lo, hm0_hi, hm3_hi]) hx03_hi
      (by nlinarith only [hx01_lo, hx13_lo])
  have hprod_neg :
      (X 0 2 * X 1 2 * (X 0 3 * X 1 3)) * (X 0 1 * X 1 2 * (X 0 3 * X 2 3)) *
        (X 0 1 * X 1 3 * (X 0 2 * X 2 3)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hp1 hp2) hp3
  have hprod_sq :
      (X 0 2 * X 1 2 * (X 0 3 * X 1 3)) * (X 0 1 * X 1 2 * (X 0 3 * X 2 3)) *
        (X 0 1 * X 1 3 * (X 0 2 * X 2 3)) =
        (X 0 1 * X 0 2 * X 0 3 * X 1 2 * X 1 3 * X 2 3) ^ 2 := by ring
  rw [hprod_sq] at hprod_neg
  exact absurd (sq_nonneg (X 0 1 * X 0 2 * X 0 3 * X 1 2 * X 1 3 * X 2 3)) (not_le.mpr hprod_neg)

/-- Strict inclusion `λ(S^{4,2}) ⊂ H(e^4_2)` (Section 1, line 62). -/
theorem permutedEigenvalueSet_four_two_ssubset_esymmHyperbolicityCone :
    permutedEigenvalueSet 4 2 ⊂ esymmHyperbolicityCone 4 2 :=
  ⟨permutedEigenvalueSet_subset_esymmHyperbolicityCone (by omega), fun hsub ↦
    vec44Neg1_notMem_permutedEigenvalueSet (hsub vec44Neg1_mem_esymmHyperbolicityCone)⟩

/-- Nonconvexity theorem (``, ``): the eigenvalue set
`λ(S^{4,2})` is not convex. -/
theorem not_convex_permutedEigenvalueSet_four_two :
    ¬ Convex ℝ (permutedEigenvalueSet 4 2) := by
  intro hconv
  have hmid :
      (1 / 2 : ℝ) • (![4, 4, 0, -2] : Fin 4 → ℝ) +
          (1 / 2 : ℝ) • (![4, 4, -2, 0] : Fin 4 → ℝ) ∈
        permutedEigenvalueSet 4 2 :=
    hconv vec440Neg2_mem_permutedEigenvalueSet vec44Neg20_mem_permutedEigenvalueSet
      (by norm_num) (by norm_num) (by norm_num)
  have heq :
      (1 / 2 : ℝ) • (![4, 4, 0, -2] : Fin 4 → ℝ) +
          (1 / 2 : ℝ) • (![4, 4, -2, 0] : Fin 4 → ℝ) =
        (![4, 4, -1, -1] : Fin 4 → ℝ) := by
    ext i
    fin_cases i <;> norm_num
  rw [heq] at hmid
  exact vec44Neg1_notMem_permutedEigenvalueSet hmid

end Nonconvexity

end Papers.arxiv_2103_15811

end
