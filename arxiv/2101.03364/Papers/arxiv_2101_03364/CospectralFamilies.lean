module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.BlockQuotient

/-!
# Families of Non-Isomorphic Seidel-Cospectral Threshold Graphs

Formalization of Section 5 of Santanu Mandal and Ranjit Mehatari,
*On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`): the infinite pair of
binary threshold creation sequences `cospectralSeqOne n` (`0^{n-2} 1^2`) and
`cospectralSeqTwo n` (`0 1 0^{n-3} 1`), their Seidel quotient matrices and characteristic
polynomials, their shared Seidel spectrum, their non-isomorphism for `4 ≤ n`, and the
`4`-vertex witness `0011` vs `0101` with distinct Seidel eigenvalues `{1, -1, √5, -√5}`.

## Main declarations

1. **Cospectral threshold sequences and connectivity**:
   - `Papers.arxiv_2101_03364.cospectralSeqOne`,
     `Papers.arxiv_2101_03364.cospectralSeqOne_def`,
     `Papers.arxiv_2101_03364.length_cospectralSeqOne`,
     `Papers.arxiv_2101_03364.cospectralSeqOne_four`,
     `Papers.arxiv_2101_03364.connected_creationThresholdGraph_cospectralSeqOne`.
   - `Papers.arxiv_2101_03364.cospectralSeqTwo`,
     `Papers.arxiv_2101_03364.cospectralSeqTwo_def`,
     `Papers.arxiv_2101_03364.length_cospectralSeqTwo`,
     `Papers.arxiv_2101_03364.cospectralSeqTwo_four`,
     `Papers.arxiv_2101_03364.connected_creationThresholdGraph_cospectralSeqTwo`.
2. **Quotient matrices, Seidel characteristic polynomials, cospectrality, and non-isomorphism**:
   - `Papers.arxiv_2101_03364.seidelQuotientMatrix_cospectralSeqOne`,
     `Papers.arxiv_2101_03364.charpoly_seidelQuotientMatrix_cospectralSeqOne`.
   - `Papers.arxiv_2101_03364.seidelQuotientMatrix_cospectralSeqTwo`,
     `Papers.arxiv_2101_03364.charpoly_seidelQuotientMatrix_cospectralSeqTwo_expanded`,
     `Papers.arxiv_2101_03364.charpoly_seidelQuotientMatrix_cospectralSeqTwo`.
   - `Papers.arxiv_2101_03364.charpoly_seidelMatrix_cospectralSeqOne`,
     `Papers.arxiv_2101_03364.charpoly_seidelMatrix_cospectralSeqTwo`,
     `Papers.arxiv_2101_03364.seidelSpectrumMultiset_cospectralSeqOne`,
     `Papers.arxiv_2101_03364.seidelSpectrumMultiset_cospectralSeqTwo`.
   - `Papers.arxiv_2101_03364.theorem_5_1_cospectral`,
     `Papers.arxiv_2101_03364.theorem_5_1_nonisomorphic`.
3. **Four-vertex non-isomorphic Seidel-cospectral witness (`0011` vs `0101`)**:
   - `Papers.arxiv_2101_03364.example_5_1_cospectral_nonisomorphic_four`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`, Section 5 (lines 657–694):
- Lines 659–682 (``): `cospectralSeqOne`, `cospectralSeqTwo`,
  `seidelQuotientMatrix_cospectralSeqOne`, `charpoly_seidelQuotientMatrix_cospectralSeqOne`,
  `seidelQuotientMatrix_cospectralSeqTwo`,
  `charpoly_seidelQuotientMatrix_cospectralSeqTwo_expanded`,
  `charpoly_seidelQuotientMatrix_cospectralSeqTwo`,
  `charpoly_seidelMatrix_cospectralSeqOne`, `charpoly_seidelMatrix_cospectralSeqTwo`,
  `seidelSpectrumMultiset_cospectralSeqOne`, `seidelSpectrumMultiset_cospectralSeqTwo`,
  `theorem_5_1_cospectral`, `theorem_5_1_nonisomorphic`.
- Lines 684–686 (Example 5.1, `n = 4`): `cospectralSeqOne_four`, `cospectralSeqTwo_four`,
  `example_5_1_cospectral_nonisomorphic_four`.

## Formalization notes

- For `` (line 661), cospectrality holds for `3 ≤ n` (at `n = 3`, both
  strings reduce to `011`), while distinct block strings and non-isomorphism require `4 ≤ n`
  (`n - 3 ≥ 1` in `0 1 0^{n-3} 1`).
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

section CospectralSequences

/-- First cospectral family creation sequence `0^{n-2} 1^2`, encoded as
`blockBinaryString ![n - 2] ![2]`. -/
@[expose] def cospectralSeqOne (n : ℕ) : List Bool :=
  blockBinaryString ![n - 2] ![2]

/-- Definitional unfolding of `Papers.arxiv_2101_03364.cospectralSeqOne`. -/
theorem cospectralSeqOne_def (n : ℕ) :
    cospectralSeqOne n = blockBinaryString ![n - 2] ![2] := rfl

/-- Second cospectral family creation sequence `0 1 0^{n-3} 1`, encoded as
`blockBinaryString ![1, n - 3] ![1, 1]`. -/
@[expose] def cospectralSeqTwo (n : ℕ) : List Bool :=
  blockBinaryString ![1, n - 3] ![1, 1]

/-- Definitional unfolding of `Papers.arxiv_2101_03364.cospectralSeqTwo`. -/
theorem cospectralSeqTwo_def (n : ℕ) :
    cospectralSeqTwo n = blockBinaryString ![1, n - 3] ![1, 1] := rfl

private lemma one_le_cospectralOne_s {n : ℕ} (hn : 3 ≤ n) (i : Fin 1) :
    1 ≤ (![n - 2] : Fin 1 → ℕ) i := by fin_cases i; simp; omega

private lemma one_le_cospectralOne_t (i : Fin 1) : 1 ≤ (![2] : Fin 1 → ℕ) i := by
  fin_cases i; simp

private lemma one_le_cospectralTwo_s {n : ℕ} (hn : 4 ≤ n) (i : Fin 2) :
    1 ≤ (![1, n - 3] : Fin 2 → ℕ) i := by
  fin_cases i
  · simp
  · simp; omega

private lemma one_le_cospectralTwo_t (i : Fin 2) : 1 ≤ (![1, 1] : Fin 2 → ℕ) i := by
  fin_cases i <;> simp

/-- For `2 ≤ n`, `cospectralSeqOne n` has length `n`. -/
theorem length_cospectralSeqOne {n : ℕ} (hn : 2 ≤ n) : (cospectralSeqOne n).length = n := by
  rw [cospectralSeqOne_def, length_blockBinaryString]; simp; omega

/-- For `3 ≤ n`, `cospectralSeqTwo n` has length `n`. -/
theorem length_cospectralSeqTwo {n : ℕ} (hn : 3 ≤ n) : (cospectralSeqTwo n).length = n := by
  rw [cospectralSeqTwo_def, length_blockBinaryString, Fin.sum_univ_two]; simp; omega

/-- At `n = 4`, `cospectralSeqOne 4` is `[false, false, true, true]` (`0011`). -/
theorem cospectralSeqOne_four : cospectralSeqOne 4 = [false, false, true, true] := by
  rw [cospectralSeqOne_def, show (4 : ℕ) - 2 = 2 from rfl, blockBinaryString_two_two]

/-- At `n = 4`, `cospectralSeqTwo 4` is `[false, true, false, true]` (`0101`). -/
theorem cospectralSeqTwo_four : cospectralSeqTwo 4 = [false, true, false, true] := by
  rw [cospectralSeqTwo_def, show (4 : ℕ) - 3 = 1 from rfl, blockBinaryString_one_one_one_one]

/-- For `3 ≤ n`, `creationThresholdGraph (cospectralSeqOne n)` is connected. -/
theorem connected_creationThresholdGraph_cospectralSeqOne {n : ℕ} (hn : 3 ≤ n) :
    (creationThresholdGraph (cospectralSeqOne n)).Connected := by
  rw [cospectralSeqOne_def]
  exact connected_creationThresholdGraph_blockBinaryString le_rfl
    (one_le_cospectralOne_s hn) one_le_cospectralOne_t

/-- For `4 ≤ n`, `creationThresholdGraph (cospectralSeqTwo n)` is connected. -/
theorem connected_creationThresholdGraph_cospectralSeqTwo {n : ℕ} (hn : 4 ≤ n) :
    (creationThresholdGraph (cospectralSeqTwo n)).Connected := by
  rw [cospectralSeqTwo_def]
  exact connected_creationThresholdGraph_blockBinaryString (by omega)
    (one_le_cospectralTwo_s hn) one_le_cospectralTwo_t

private lemma cospectralSeqOne_three : cospectralSeqOne 3 = [false, true, true] := by
  rw [cospectralSeqOne_def, show (3 : ℕ) - 2 = 1 from rfl, blockBinaryString_succ,
    blockBinaryString_zero]; simp

private lemma cospectralSeqTwo_three : cospectralSeqTwo 3 = [false, true, true] := by
  rw [cospectralSeqTwo_def, show (3 : ℕ) - 3 = 0 from rfl, blockBinaryString_succ,
    blockBinaryString_succ, blockBinaryString_zero]; simp

end CospectralSequences

section QuotientMatricesAndCharpoly

/-- Explicit `2 × 2` Seidel quotient matrix `Q_S` of `cospectralSeqOne n` (`0^{n-2} 1^2`) for
`3 ≤ n`. -/
theorem seidelQuotientMatrix_cospectralSeqOne {n : ℕ} (hn : 3 ≤ n) :
    seidelQuotientMatrix ![n - 2] ![2] =
      Matrix.of fun i j : Fin (2 * 1) ↦
        if i = 0 then (if j = 0 then (n : ℝ) - 3 else -2)
        else (if j = 0 then 2 - (n : ℝ) else -1) := by
  ext i j
  have h2 : 2 ≤ n := by omega
  have h3 : n - 2 - 1 = n - 3 := by omega
  fin_cases i <;> fin_cases j
  · simp [seidelQuotientMatrix_apply, blockPartSize_def, h3, Nat.cast_sub hn]
  · simp [seidelQuotientMatrix_apply, blockPartSize_def]
  · simp [seidelQuotientMatrix_apply, blockPartSize_def, Nat.cast_sub h2]
  · simp [seidelQuotientMatrix_apply, blockPartSize_def]

/-- Characteristic polynomial of the `2 × 2` Seidel quotient matrix of `cospectralSeqOne n` for
`3 ≤ n`. -/
theorem charpoly_seidelQuotientMatrix_cospectralSeqOne {n : ℕ} (hn : 3 ≤ n) :
    (seidelQuotientMatrix ![n - 2] ![2]).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
        Polynomial.C (7 - 3 * (n : ℝ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (n : ℝ) - 3 else -2) else (if j = 0 then 2 - (n : ℝ) else -1)
  have hre : Matrix.reindex (finCongr rfl : Fin (2 * 1) ≃ Fin 2)
      (finCongr rfl : Fin (2 * 1) ≃ Fin 2) (seidelQuotientMatrix ![n - 2] ![2]) = M := by
    rw [seidelQuotientMatrix_cospectralSeqOne hn]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.charpoly_reindex (finCongr rfl : Fin (2 * 1) ≃ Fin 2), hre, Matrix.charpoly_fin_two]
  simp only [M, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
  ring

/-- Explicit `4 × 4` Seidel quotient matrix `Q_S` of `cospectralSeqTwo n` (`0 1 0^{n-3} 1`) for
`4 ≤ n`. -/
theorem seidelQuotientMatrix_cospectralSeqTwo {n : ℕ} (hn : 4 ≤ n) :
    seidelQuotientMatrix ![1, n - 3] ![1, 1] =
      Matrix.of fun i j : Fin (2 * 2) ↦ match i, j with
        | 0, 0 => 0  | 0, 1 => -1 | 0, 2 => (n : ℝ) - 3 | 0, 3 => -1
        | 1, 0 => -1 | 1, 1 => 0  | 1, 2 => (n : ℝ) - 3 | 1, 3 => -1
        | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => (n : ℝ) - 4 | 2, 3 => -1
        | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 3 - (n : ℝ) | 3, 3 => 0 := by
  ext i j
  have h3 : 3 ≤ n := by omega
  have h4 : n - 3 - 1 = n - 4 := by omega
  have hev3 : ¬ Even 3 := by decide
  fin_cases i <;> fin_cases j <;>
    simp [seidelQuotientMatrix_apply, blockPartSize_def, h4, hev3,
      Nat.cast_sub hn, Nat.cast_sub h3]

/-- Expanded quartic form of the characteristic polynomial of the `4 × 4` Seidel quotient matrix of
`cospectralSeqTwo n` for `4 ≤ n`. -/
theorem charpoly_seidelQuotientMatrix_cospectralSeqTwo_expanded {n : ℕ} (hn : 4 ≤ n) :
    (seidelQuotientMatrix ![1, n - 3] ![1, 1]).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X ^ 3 +
        Polynomial.C (6 - 3 * (n : ℝ)) * Polynomial.X ^ 2 +
        Polynomial.C ((n : ℝ) - 4) * Polynomial.X + Polynomial.C (3 * (n : ℝ) - 7) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0  | 0, 1 => -1 | 0, 2 => (n : ℝ) - 3 | 0, 3 => -1
    | 1, 0 => -1 | 1, 1 => 0  | 1, 2 => (n : ℝ) - 3 | 1, 3 => -1
    | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => (n : ℝ) - 4 | 2, 3 => -1
    | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 3 - (n : ℝ) | 3, 3 => 0
  have hre : Matrix.reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4)
      (finCongr rfl : Fin (2 * 2) ≃ Fin 4) (seidelQuotientMatrix ![1, n - 3] ![1, 1]) = M := by
    rw [seidelQuotientMatrix_cospectralSeqTwo hn]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.charpoly_reindex (finCongr rfl : Fin (2 * 2) ≃ Fin 4), hre, Matrix.charpoly,
    det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, M, Matrix.of_apply,
    ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_sub, map_mul, map_neg, map_zero,
    map_one, map_ofNat]
  ring

/-- Factored form of the characteristic polynomial of the `4 × 4` Seidel quotient matrix of
`cospectralSeqTwo n` for `4 ≤ n`. -/
theorem charpoly_seidelQuotientMatrix_cospectralSeqTwo {n : ℕ} (hn : 4 ≤ n) :
    (seidelQuotientMatrix ![1, n - 3] ![1, 1]).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
          Polynomial.C (7 - 3 * (n : ℝ))) := by
  rw [charpoly_seidelQuotientMatrix_cospectralSeqTwo_expanded hn]
  simp only [map_sub, map_mul, map_ofNat]
  ring

end QuotientMatricesAndCharpoly

section SeidelCharpolyAndTheorem51

/-- Characteristic polynomial of the Seidel matrix of `creationThresholdGraph (cospectralSeqOne n)`
for `3 ≤ n`. -/
theorem charpoly_seidelMatrix_cospectralSeqOne {n : ℕ} (hn : 3 ≤ n) :
    ((creationThresholdGraph (cospectralSeqOne n)).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 3) * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
          Polynomial.C (7 - 3 * (n : ℝ))) := by
  rw [cospectralSeqOne_def,
    charpoly_seidelMatrix_blockBinaryString (one_le_cospectralOne_s hn) one_le_cospectralOne_t,
    charpoly_seidelQuotientMatrix_cospectralSeqOne hn]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.cons_val_fin_one, show 2 - 1 = 1 from rfl, pow_one,
    show n - 2 - 1 = n - 3 from by omega]
  ring

/-- Characteristic polynomial of the Seidel matrix of `creationThresholdGraph (cospectralSeqTwo n)`
for `3 ≤ n`. -/
theorem charpoly_seidelMatrix_cospectralSeqTwo {n : ℕ} (hn : 3 ≤ n) :
    ((creationThresholdGraph (cospectralSeqTwo n)).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 3) * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
          Polynomial.C (7 - 3 * (n : ℝ))) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [cospectralSeqTwo_three, ← cospectralSeqOne_three]
    exact charpoly_seidelMatrix_cospectralSeqOne le_rfl
  · have hn4 : 4 ≤ n := hgt
    rw [cospectralSeqTwo_def,
      charpoly_seidelMatrix_blockBinaryString (one_le_cospectralTwo_s hn4) one_le_cospectralTwo_t,
      charpoly_seidelQuotientMatrix_cospectralSeqTwo hn4]
    have hsum_s : (∑ i : Fin 2, (![1, n - 3] : Fin 2 → ℕ) i) - 2 = n - 4 := by
      rw [Fin.sum_univ_two]; simp; omega
    rw [hsum_s, show (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) - 2 = 0 from by
        rw [Fin.sum_univ_two]; simp,
      pow_zero, mul_one,
      show (Polynomial.X + (1 : ℝ[X])) ^ (n - 3) =
        (Polynomial.X + 1) * (Polynomial.X + 1) ^ (n - 4) from by
        rw [← pow_succ', show n - 4 + 1 = n - 3 from by omega]]
    ring

private lemma seidelSpectrumMultiset_of_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n)
    (hcp : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 3) * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
          Polynomial.C (7 - 3 * (n : ℝ)))) :
    seidelSpectrumMultiset G =
      (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
        Polynomial.C (7 - 3 * (n : ℝ))).roots + Multiset.replicate (n - 3) (-1) + {1} := by
  have hq : Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
      Polynomial.C (7 - 3 * (n : ℝ)) ≠ 0 := by
    rw [← charpoly_seidelQuotientMatrix_cospectralSeqOne hn]
    exact (Matrix.charpoly_monic _).ne_zero
  rw [seidelSpectrumMultiset_def, hcp,
    show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1) by simp,
    show (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero
      ((Polynomial.monic_X_sub_C (-1 : ℝ)).pow _).ne_zero
      (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero) hq),
    Polynomial.roots_mul (mul_ne_zero
      ((Polynomial.monic_X_sub_C (-1 : ℝ)).pow _).ne_zero
      (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]
  ac_rfl

/-- Seidel spectrum multiset of `creationThresholdGraph (cospectralSeqOne n)` for `3 ≤ n`. -/
theorem seidelSpectrumMultiset_cospectralSeqOne {n : ℕ} (hn : 3 ≤ n) :
    seidelSpectrumMultiset (creationThresholdGraph (cospectralSeqOne n)) =
      (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
        Polynomial.C (7 - 3 * (n : ℝ))).roots + Multiset.replicate (n - 3) (-1) + {1} :=
  seidelSpectrumMultiset_of_charpoly_eq hn (charpoly_seidelMatrix_cospectralSeqOne hn)

/-- Seidel spectrum multiset of `creationThresholdGraph (cospectralSeqTwo n)` for `3 ≤ n`. -/
theorem seidelSpectrumMultiset_cospectralSeqTwo {n : ℕ} (hn : 3 ≤ n) :
    seidelSpectrumMultiset (creationThresholdGraph (cospectralSeqTwo n)) =
      (Polynomial.X ^ 2 + Polynomial.C (4 - (n : ℝ)) * Polynomial.X +
        Polynomial.C (7 - 3 * (n : ℝ))).roots + Multiset.replicate (n - 3) (-1) + {1} :=
  seidelSpectrumMultiset_of_charpoly_eq hn (charpoly_seidelMatrix_cospectralSeqTwo hn)

/-- For `3 ≤ n`, `creationThresholdGraph (cospectralSeqOne n)` and
`creationThresholdGraph (cospectralSeqTwo n)` are Seidel cospectral. -/
theorem theorem_5_1_cospectral {n : ℕ} (hn : 3 ≤ n) :
    AreSeidelCospectral (creationThresholdGraph (cospectralSeqOne n))
      (creationThresholdGraph (cospectralSeqTwo n)) := by
  rw [areSeidelCospectral_iff, charpoly_seidelMatrix_cospectralSeqOne hn,
    charpoly_seidelMatrix_cospectralSeqTwo hn]

/-- For `4 ≤ n`, `creationThresholdGraph (cospectralSeqOne n)` and
`creationThresholdGraph (cospectralSeqTwo n)` are not isomorphic. -/
theorem theorem_5_1_nonisomorphic {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (creationThresholdGraph (cospectralSeqOne n) ≃g
      creationThresholdGraph (cospectralSeqTwo n)) := by
  rw [cospectralSeqOne_def, cospectralSeqTwo_def,
    iso_creationThresholdGraph_blockBinaryString_iff (one_le_cospectralOne_s (by omega))
      one_le_cospectralOne_t (one_le_cospectralTwo_s hn) one_le_cospectralTwo_t]
  rintro ⟨hk, _, _⟩
  omega

end SeidelCharpolyAndTheorem51

section Example51

private lemma seidelDistinctEigenvalues_of_charpoly_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcp : (G.seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 5)) :
    seidelDistinctEigenvalues G = {1, -1, Real.sqrt 5, -Real.sqrt 5} := by
  have hsq : Polynomial.C (Real.sqrt 5) ^ 2 = Polynomial.C (5 : ℝ) := by
    rw [← Polynomial.C.map_pow, Real.sq_sqrt (by norm_num)]
  have hfac :
      (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C (5 : ℝ)) =
        (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C 1) *
          (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
          (Polynomial.X - Polynomial.C (-Real.sqrt 5)) := by
    rw [← hsq]; simp only [map_neg, map_one]; ring
  have hne (a : ℝ) : Polynomial.X - Polynomial.C a ≠ 0 := (Polynomial.monic_X_sub_C a).ne_zero
  have hroots : seidelSpectrumMultiset G = {-1, 1, Real.sqrt 5, -Real.sqrt 5} := by
    rw [seidelSpectrumMultiset_def, hcp, hfac,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))
        (hne _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      Polynomial.roots_mul (mul_ne_zero (hne _) (hne _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  rw [seidelDistinctEigenvalues_def, hroots]
  ext x; simp [or_left_comm]

private lemma card_four_seidel_eigs :
    ({1, -1, Real.sqrt 5, -Real.sqrt 5} : Finset ℝ).card = 4 := by
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) ∉ ({-1, Real.sqrt 5, -Real.sqrt 5} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by norm_num, by linarith, by linarith⟩
  have h2 : (-1 : ℝ) ∉ ({Real.sqrt 5, -Real.sqrt 5} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_inj, not_or]
    exact ⟨by linarith, by linarith⟩
  have h3 : Real.sqrt 5 ∉ ({-Real.sqrt 5} : Finset ℝ) := by
    simp only [Finset.mem_singleton]; linarith
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Concrete `n = 4` witness (`0011` vs `0101`): the creation threshold graphs of
`cospectralSeqOne 4` and `cospectralSeqTwo 4` are Seidel cospectral and non-isomorphic, share
characteristic polynomial `(X + 1) * (X - 1) * (X ^ 2 - C 5)`, and each have `4` distinct
real Seidel eigenvalues `{1, -1, √5, -√5}`. -/
theorem example_5_1_cospectral_nonisomorphic_four :
    AreSeidelCospectral (creationThresholdGraph (cospectralSeqOne 4))
        (creationThresholdGraph (cospectralSeqTwo 4)) ∧
      ¬ Nonempty (creationThresholdGraph (cospectralSeqOne 4) ≃g
        creationThresholdGraph (cospectralSeqTwo 4)) ∧
      ((creationThresholdGraph (cospectralSeqOne 4)).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 5) ∧
      ((creationThresholdGraph (cospectralSeqTwo 4)).seidelMatrix ℝ).charpoly =
        (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 5) ∧
      seidelDistinctEigenvalues (creationThresholdGraph (cospectralSeqOne 4)) =
        {1, -1, Real.sqrt 5, -Real.sqrt 5} ∧
      seidelDistinctEigenvalues (creationThresholdGraph (cospectralSeqTwo 4)) =
        {1, -1, Real.sqrt 5, -Real.sqrt 5} ∧
      (seidelDistinctEigenvalues (creationThresholdGraph (cospectralSeqOne 4))).card = 4 ∧
      (seidelDistinctEigenvalues (creationThresholdGraph (cospectralSeqTwo 4))).card = 4 := by
  have hcosp : AreSeidelCospectral (creationThresholdGraph (cospectralSeqOne 4))
      (creationThresholdGraph (cospectralSeqTwo 4)) := theorem_5_1_cospectral (by omega)
  have hcp1 : ((creationThresholdGraph (cospectralSeqOne 4)).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 5) := by
    simpa [show (4 : ℕ) - 3 = 1 from rfl, show (4 : ℝ) - 4 = 0 from by norm_num,
      show (7 : ℝ) - 3 * 4 = -5 from by norm_num, sub_eq_add_neg] using
      charpoly_seidelMatrix_cospectralSeqOne (n := 4) (by omega)
  have hcp2 : ((creationThresholdGraph (cospectralSeqTwo 4)).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C 5) :=
    ((areSeidelCospectral_iff _ _).mp hcosp).symm.trans hcp1
  have heig1 := seidelDistinctEigenvalues_of_charpoly_four hcp1
  have heig2 := seidelDistinctEigenvalues_of_charpoly_four hcp2
  refine ⟨hcosp, theorem_5_1_nonisomorphic (by omega), hcp1, hcp2, heig1, heig2, ?_, ?_⟩
  · rw [heig1, card_four_seidel_eigs]
  · rw [heig2, card_four_seidel_eigs]

end Example51

end Papers.arxiv_2101_03364
