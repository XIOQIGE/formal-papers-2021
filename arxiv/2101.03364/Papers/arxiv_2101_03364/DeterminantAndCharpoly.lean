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

public import Papers.arxiv_2101_03364.Basic

/-!
# Determinant and Characteristic Polynomial of the Seidel Matrix of Threshold Graphs

Recursive determinant and characteristic polynomial formulas for the Seidel matrix of a threshold
graph specified by its binary creation sequence `b : List Bool`, formalizing Section 2 of Santanu
Mandal and Ranjit Mehatari, *On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`):

1. **Bapat's congruence**: congruence reduction of `Matrix.symmetricMaxMatrix α n` to the
   symmetric tridiagonal matrix `Matrix.bapatTridiagonal α n` via the unit-determinant matrix
   `Matrix.bapatCongruenceMatrix (R := ℝ) n`.
2. **Seidel tridiagonal matrix and Mikkawy pivot recurrence**: specialization to the Seidel matrix
   `(creationThresholdGraph b).seidelMatrix ℝ` via `seidelBapatTridiagonal b` and the nonvanishing
   Mikkawy diagonal-pivot sequence `seidelPivotSeq b`, yielding the product formula for `det S`.
3. **Six-vertex witness (`b = 001111`)**: exact pivot sequence
   `[-2, 5 / 2, 8 / 5, 11 / 8, 14 / 11, -11 / 14]` and `det S = 11`.
4. **Three-term prefix characteristic polynomial recurrence**: base formulas for `r = 1, 2` and the
   repaired three-term recurrence for `seidelPrefixCharpoly b r` (`3 ≤ r ≤ b.length`), together
   with a counterexample on `b = 001` (`P₃`) to the misprinted extra factor `2`.

## Main declarations

- `Papers.arxiv_2101_03364.theorem_2_1_bapat_congruence`
- `Papers.arxiv_2101_03364.seidelBapatTridiagonal`,
  `Papers.arxiv_2101_03364.seidelBapatTridiagonal_def`,
  `Papers.arxiv_2101_03364.seidelBapatTridiagonal_apply`,
  `Papers.arxiv_2101_03364.det_seidelMatrix_creationThresholdGraph_eq_det_seidelBapatTridiagonal`
- `Papers.arxiv_2101_03364.seidelPivotSeq`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_def`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_zero`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_succ_lt`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_last`,
  `Papers.arxiv_2101_03364.one_lt_abs_seidelPivotSeq`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_ne_zero`,
  `Papers.arxiv_2101_03364.seidelPivotSeq_ne_zero_of_two_le`,
  `Papers.arxiv_2101_03364.det_seidelMatrix_creationThresholdGraph_eq_prod_pivot`
- `Papers.arxiv_2101_03364.exampleTwoOneSeq`,
  `Papers.arxiv_2101_03364.exampleTwoOneSeq_def`,
  `Papers.arxiv_2101_03364.example_2_1_pivots`,
  `Papers.arxiv_2101_03364.example_2_1_det`,
  `Papers.arxiv_2101_03364.example_2_1_printed_counterexample`
- `Papers.arxiv_2101_03364.seidelPrefixCharpoly`,
  `Papers.arxiv_2101_03364.seidelPrefixCharpoly_def`,
  `Papers.arxiv_2101_03364.seidelPrefixCharpoly_one`,
  `Papers.arxiv_2101_03364.seidelPrefixCharpoly_two`,
  `Papers.arxiv_2101_03364.theorem_2_2_seidel_charpoly_rec`,
  `Papers.arxiv_2101_03364.theorem_2_2_printed_counterexample`

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`, Section 2:
- Lines 113–136: `theorem_2_1_bapat_congruence`.
- Lines 139–181: `seidelBapatTridiagonal`, `seidelPivotSeq`, `seidelPivotSeq_zero`,
  `seidelPivotSeq_succ_lt`, `seidelPivotSeq_last`, `one_lt_abs_seidelPivotSeq`,
  `seidelPivotSeq_ne_zero`, `det_seidelMatrix_creationThresholdGraph_eq_prod_pivot`.
- Lines 184–196: `exampleTwoOneSeq`, `example_2_1_pivots`, `example_2_1_det`,
  `example_2_1_printed_counterexample`.
- Lines 197–300 (``): `seidelPrefixCharpoly`, `seidelPrefixCharpoly_one`,
  `seidelPrefixCharpoly_two`, `theorem_2_2_seidel_charpoly_rec`,
  `theorem_2_2_printed_counterexample`.

## Formalization notes

- In Section 2 (line 195 of `Seidel_Threshold_21_01_09_RM.tex`), for `b = 001111`, the fifth and
  sixth Mikkawy pivots are printed as `d_5 = 30 / 11` and `d_6 = -11 / 30` (from adding `8 / 11`
  to `2` instead of subtracting), whereas the true values are `14 / 11` and `-11 / 14`
  (`example_2_1_pivots`, `example_2_1_printed_counterexample`); the determinant `11` is unaffected.
- In Section 2 (``, lines 200 and 298), the characteristic polynomial recurrence is
  printed with an extra factor of `2` in the second term,
  `2 (x + β_{r-1}) Φ_{r-1}(x) - 2 (x + β_{r-1})^2 Φ_{r-2}(x)`, whereas lines 249 and 285 of the
  preprint's own proof derive `2 (x + β_{r-1}) Φ_{r-1}(x) - (x + β_{r-1})^2 Φ_{r-2}(x)`
  (`theorem_2_2_seidel_charpoly_rec`); the printed formula fails at `b = 001`, `r = 3`
  (`theorem_2_2_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Bapat's Congruence -/

section BapatCongruence

/-- **Bapat's congruence**: for any real sequence `α : ℕ → ℝ` and size `n : ℕ`, the
unit-determinant upper-bidiagonal matrix `P = Matrix.bapatCongruenceMatrix (R := ℝ) n` transforms
`Matrix.symmetricMaxMatrix α n` by congruence `P * M * Pᵀ = Matrix.bapatTridiagonal α n` and
satisfies `(Matrix.symmetricMaxMatrix α n).det = (Matrix.bapatTridiagonal α n).det`. -/
theorem theorem_2_1_bapat_congruence (α : ℕ → ℝ) (n : ℕ) :
    Matrix.bapatCongruenceMatrix n * Matrix.symmetricMaxMatrix α n *
        (Matrix.bapatCongruenceMatrix n)ᵀ =
      Matrix.bapatTridiagonal α n ∧
      (Matrix.bapatCongruenceMatrix (R := ℝ) n).det = 1 ∧
      (Matrix.symmetricMaxMatrix α n).det = (Matrix.bapatTridiagonal α n).det :=
  ⟨Matrix.bapatCongruenceMatrix_mul_symmetricMaxMatrix_mul_transpose α n,
    Matrix.det_bapatCongruenceMatrix n,
    Matrix.det_symmetricMaxMatrix_eq_det_bapatTridiagonal α n⟩

end BapatCongruence

/-! ### 2. Seidel Tridiagonal Matrix and Mikkawy Pivot Formula -/

section SeidelTridiagonalPivot

/-- The symmetric tridiagonal matrix obtained by applying Bapat's congruence reduction to
`(creationThresholdGraph b).seidelMatrix ℝ`. -/
def seidelBapatTridiagonal (b : List Bool) : Matrix (Fin b.length) (Fin b.length) ℝ :=
  Matrix.bapatTridiagonal (seidelCreationBeta b) b.length

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelBapatTridiagonal`. -/
theorem seidelBapatTridiagonal_def (b : List Bool) :
    seidelBapatTridiagonal b = Matrix.bapatTridiagonal (seidelCreationBeta b) b.length := by
  delta seidelBapatTridiagonal; rfl

/-- Entrywise evaluation of `Papers.arxiv_2101_03364.seidelBapatTridiagonal`. -/
@[simp, grind =]
theorem seidelBapatTridiagonal_apply (b : List Bool) (i j : Fin b.length) :
    seidelBapatTridiagonal b i j =
      if (i : ℕ) = j then
        if (i : ℕ) + 1 < b.length then -2 * seidelCreationBeta b ((i : ℕ) + 1) else 0
      else if (i : ℕ) + 1 = j then seidelCreationBeta b ((i : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then seidelCreationBeta b ((j : ℕ) + 1)
      else 0 := by
  rw [seidelBapatTridiagonal_def, Matrix.bapatTridiagonal_apply]

/-- The determinant of `(creationThresholdGraph b).seidelMatrix ℝ` equals the determinant of
`seidelBapatTridiagonal b`. -/
theorem det_seidelMatrix_creationThresholdGraph_eq_det_seidelBapatTridiagonal (b : List Bool) :
    ((creationThresholdGraph b).seidelMatrix ℝ).det = (seidelBapatTridiagonal b).det := by
  rw [seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix, seidelBapatTridiagonal_def,
    Matrix.det_symmetricMaxMatrix_eq_det_bapatTridiagonal]

/-- Mikkawy's recursive diagonal-pivot sequence associated with `seidelBapatTridiagonal b`. -/
noncomputable def seidelPivotSeq (b : List Bool) : ℕ → ℝ :=
  Matrix.tridiagonalPivot (fun j ↦ seidelCreationBeta b (j + 1))
    (fun k ↦ if k + 1 < b.length then -2 * seidelCreationBeta b (k + 1) else 0)
    (fun k ↦ seidelCreationBeta b (k + 1))

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelPivotSeq`. -/
theorem seidelPivotSeq_def (b : List Bool) :
    seidelPivotSeq b =
      Matrix.tridiagonalPivot (fun j ↦ seidelCreationBeta b (j + 1))
        (fun k ↦ if k + 1 < b.length then -2 * seidelCreationBeta b (k + 1) else 0)
        (fun k ↦ seidelCreationBeta b (k + 1)) := by
  delta seidelPivotSeq; rfl

private lemma seidelCreationBeta_div_mul_self (b : List Bool) {k : ℕ} (hk : k < b.length)
    (x : ℝ) :
    (seidelCreationBeta (R := ℝ) b k / x) * seidelCreationBeta (R := ℝ) b k = 1 / x := by
  rcases seidelCreationBeta_eq_one_or_neg_one (R := ℝ) b hk with h | h <;>
    simp [h, div_eq_mul_inv]

/-- Initial Mikkawy pivot `seidelPivotSeq b 0 = -2 * seidelCreationBeta b 1` (which also equals
`0` when `b.length ≤ 1`). -/
@[simp, grind =]
theorem seidelPivotSeq_zero (b : List Bool) :
    seidelPivotSeq b 0 = -2 * seidelCreationBeta b 1 := by
  rw [seidelPivotSeq_def, Matrix.tridiagonalPivot_zero]
  by_cases h : 1 < b.length
  · simp [h]
  · have hle : b.length ≤ 1 := by omega
    simp [h, seidelCreationBeta_of_le b hle]

/-- Interior Mikkawy pivot recurrence: for `i + 2 < b.length`,
`seidelPivotSeq b (i + 1) = -2 * seidelCreationBeta b (i + 2) - 1 / seidelPivotSeq b i`. -/
theorem seidelPivotSeq_succ_lt (b : List Bool) {i : ℕ} (hi : i + 2 < b.length) :
    seidelPivotSeq b (i + 1) = -2 * seidelCreationBeta b (i + 2) - 1 / seidelPivotSeq b i := by
  rw [seidelPivotSeq_def, Matrix.tridiagonalPivot_succ]
  have hi1 : i + 1 < b.length := by omega
  have hi2 : (i + 1) + 1 < b.length := hi
  simp only [hi2, ↓reduceIte, ← seidelPivotSeq_def]
  rw [seidelCreationBeta_div_mul_self b hi1]

/-- Terminal Mikkawy pivot formula: for `2 ≤ b.length`,
`seidelPivotSeq b (b.length - 1) = -1 / seidelPivotSeq b (b.length - 2)`. -/
theorem seidelPivotSeq_last (b : List Bool) (hb : 2 ≤ b.length) :
    seidelPivotSeq b (b.length - 1) = -1 / seidelPivotSeq b (b.length - 2) := by
  obtain ⟨k, hk⟩ : ∃ k, b.length = k + 2 := ⟨b.length - 2, by omega⟩
  rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rw [seidelPivotSeq_def, Matrix.tridiagonalPivot_succ]
  have hk1 : ¬ ((k + 1) + 1 < k + 2) := by omega
  have hk_lt : k + 1 < b.length := by omega
  simp only [hk, hk1, ↓reduceIte, zero_sub]
  rw [seidelCreationBeta_div_mul_self b hk_lt, neg_div]

/-- Every non-terminal Seidel Mikkawy pivot (`i + 1 < b.length`) has `1 < |seidelPivotSeq b i|`.
-/
theorem one_lt_abs_seidelPivotSeq (b : List Bool) {i : ℕ} (hi : i + 1 < b.length) :
    1 < |seidelPivotSeq b i| := by
  rw [seidelPivotSeq_def]
  exact Matrix.one_lt_abs_tridiagonalPivot_bapat
    (fun j hj ↦ abs_seidelCreationBeta_eq_one b hj) hi

/-- Every non-terminal Seidel Mikkawy pivot (`i + 1 < b.length`) is nonzero. -/
theorem seidelPivotSeq_ne_zero (b : List Bool) {i : ℕ} (hi : i + 1 < b.length) :
    seidelPivotSeq b i ≠ 0 := by
  rw [seidelPivotSeq_def]
  exact Matrix.tridiagonalPivot_bapat_ne_zero
    (fun j hj ↦ abs_seidelCreationBeta_eq_one b hj) hi

/-- When `2 ≤ b.length`, every Seidel Mikkawy pivot `seidelPivotSeq b i` (`i < b.length`) is
nonzero. -/
theorem seidelPivotSeq_ne_zero_of_two_le (b : List Bool) (hb : 2 ≤ b.length) {i : ℕ}
    (hi : i < b.length) :
    seidelPivotSeq b i ≠ 0 := by
  by_cases hlt : i + 1 < b.length
  · exact seidelPivotSeq_ne_zero b hlt
  · have heq : i = b.length - 1 := by omega
    rw [heq, seidelPivotSeq_last b hb]
    have hprev : seidelPivotSeq b (b.length - 2) ≠ 0 :=
      seidelPivotSeq_ne_zero b (by omega)
    exact div_ne_zero (by norm_num) hprev

/-- **Seidel determinant product formula**: for every binary creation sequence `b : List Bool`,
the determinant of `(creationThresholdGraph b).seidelMatrix ℝ` equals
`∏ i : Fin b.length, seidelPivotSeq b i`. -/
theorem det_seidelMatrix_creationThresholdGraph_eq_prod_pivot (b : List Bool) :
    ((creationThresholdGraph b).seidelMatrix ℝ).det = ∏ i : Fin b.length, seidelPivotSeq b i := by
  rw [seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix, seidelPivotSeq_def]
  exact Matrix.det_symmetricMaxMatrix_eq_prod_tridiagonalPivot
    (fun i hi ↦ abs_seidelCreationBeta_eq_one b hi)

end SeidelTridiagonalPivot

/-! ### 3. Six-Vertex Witness (`b = 001111`) -/

section Example21

/-- Binary creation sequence `001111` on six vertices. -/
@[expose] def exampleTwoOneSeq : List Bool := [false, false, true, true, true, true]

/-- Definitional unfolding of `Papers.arxiv_2101_03364.exampleTwoOneSeq`. -/
theorem exampleTwoOneSeq_def :
    exampleTwoOneSeq = [false, false, true, true, true, true] := rfl

private lemma example_2_1_pivots_tuple :
    seidelPivotSeq exampleTwoOneSeq 0 = -2 ∧
      seidelPivotSeq exampleTwoOneSeq 1 = 5 / 2 ∧
      seidelPivotSeq exampleTwoOneSeq 2 = 8 / 5 ∧
      seidelPivotSeq exampleTwoOneSeq 3 = 11 / 8 ∧
      seidelPivotSeq exampleTwoOneSeq 4 = 14 / 11 ∧
      seidelPivotSeq exampleTwoOneSeq 5 = -11 / 14 := by
  have hb : exampleTwoOneSeq.length = 6 := by rw [exampleTwoOneSeq_def]; rfl
  have h0 : seidelPivotSeq exampleTwoOneSeq 0 = -2 := by
    rw [seidelPivotSeq_zero, exampleTwoOneSeq_def, seidelCreationBeta_of_lt _ (by decide)]
    norm_num
  have h1 : seidelPivotSeq exampleTwoOneSeq 1 = 5 / 2 := by
    rw [seidelPivotSeq_succ_lt exampleTwoOneSeq (by rw [hb]; omega), h0, exampleTwoOneSeq_def,
      seidelCreationBeta_of_lt _ (by decide)]
    norm_num
  have h2 : seidelPivotSeq exampleTwoOneSeq 2 = 8 / 5 := by
    rw [seidelPivotSeq_succ_lt exampleTwoOneSeq (by rw [hb]; omega), h1, exampleTwoOneSeq_def,
      seidelCreationBeta_of_lt _ (by decide)]
    norm_num
  have h3 : seidelPivotSeq exampleTwoOneSeq 3 = 11 / 8 := by
    rw [seidelPivotSeq_succ_lt exampleTwoOneSeq (by rw [hb]; omega), h2, exampleTwoOneSeq_def,
      seidelCreationBeta_of_lt _ (by decide)]
    norm_num
  have h4 : seidelPivotSeq exampleTwoOneSeq 4 = 14 / 11 := by
    rw [seidelPivotSeq_succ_lt exampleTwoOneSeq (by rw [hb]; omega), h3, exampleTwoOneSeq_def,
      seidelCreationBeta_of_lt _ (by decide)]
    norm_num
  have h5 : seidelPivotSeq exampleTwoOneSeq 5 = -11 / 14 := by
    have hlast := seidelPivotSeq_last exampleTwoOneSeq (by rw [hb]; omega)
    rw [hb] at hlast
    norm_num at hlast
    rw [hlast, h4]
    norm_num
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- The first six Mikkawy pivots of `exampleTwoOneSeq` (`001111`) are
`[-2, 5 / 2, 8 / 5, 11 / 8, 14 / 11, -11 / 14]`. -/
theorem example_2_1_pivots :
    (List.ofFn fun i : Fin 6 ↦ seidelPivotSeq exampleTwoOneSeq i) =
      [-2, 5 / 2, 8 / 5, 11 / 8, 14 / 11, -11 / 14] := by
  rcases example_2_1_pivots_tuple with ⟨h0, h1, h2, h3, h4, h5⟩
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5]

/-- The Seidel determinant of `creationThresholdGraph exampleTwoOneSeq` (`001111`) equals `11`. -/
theorem example_2_1_det :
    ((creationThresholdGraph exampleTwoOneSeq).seidelMatrix ℝ).det = 11 := by
  rcases example_2_1_pivots_tuple with ⟨h0, h1, h2, h3, h4, h5⟩
  have hb : exampleTwoOneSeq.length = 6 := by rw [exampleTwoOneSeq_def]; rfl
  rw [det_seidelMatrix_creationThresholdGraph_eq_prod_pivot, Fin.prod_univ_eq_prod_range, hb]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, h0, h1, h2, h3, h4, h5]
  norm_num

/-- Counterexample on the connected threshold graph `creationThresholdGraph exampleTwoOneSeq`
(`001111`) witnessing the arithmetic discrepancy in the last two Mikkawy pivots: the fifth and
sixth pivots are `14 / 11` and `-11 / 14`, not `30 / 11` and `-11 / 30`. -/
theorem example_2_1_printed_counterexample :
    (creationThresholdGraph exampleTwoOneSeq).IsThresholdGraph ∧
      (creationThresholdGraph exampleTwoOneSeq).Connected ∧
      seidelPivotSeq exampleTwoOneSeq 4 ≠ 30 / 11 ∧
      seidelPivotSeq exampleTwoOneSeq 5 ≠ -11 / 30 := by
  rcases example_2_1_pivots_tuple with ⟨_, _, _, _, h4, h5⟩
  refine ⟨isThresholdGraph_creationThresholdGraph exampleTwoOneSeq,
    (connected_creationThresholdGraph_iff (b := exampleTwoOneSeq) (by decide)).mpr
      (Or.inr (by decide)),
    ?_, ?_⟩
  · rw [h4]; norm_num
  · rw [h5]; norm_num

end Example21

/-! ### 4. Characteristic Polynomial Three-Term Recurrence -/

section PrefixCharpolyRecurrence

/-- Characteristic polynomial `Φ_r(X)` of the Seidel matrix of the `r`-vertex prefix threshold
graph `creationThresholdGraph (b.take r)`. -/
noncomputable def seidelPrefixCharpoly (b : List Bool) (r : ℕ) : ℝ[X] :=
  ((creationThresholdGraph (b.take r)).seidelMatrix ℝ).charpoly

/-- Definitional unfolding of `Papers.arxiv_2101_03364.seidelPrefixCharpoly`. -/
theorem seidelPrefixCharpoly_def (b : List Bool) (r : ℕ) :
    seidelPrefixCharpoly b r = ((creationThresholdGraph (b.take r)).seidelMatrix ℝ).charpoly := by
  delta seidelPrefixCharpoly; rfl

private lemma seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix (b : List Bool) {k : ℕ}
    (hk : k ≤ b.length) :
    seidelPrefixCharpoly b k =
      (Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) b) k).charpoly := by
  have hlen : (b.take k).length = k := List.length_take_of_le hk
  rw [seidelPrefixCharpoly_def, seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix]
  have hre :
      (Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) (b.take k))
          (b.take k).length).reindex (finCongr hlen) (finCongr hlen) =
        Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) b) k := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.symmetricMaxMatrix_apply,
      Matrix.symmetricMaxMatrix_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [hij]
    · have hij' : ((finCongr hlen).symm i : ℕ) ≠ ((finCongr hlen).symm j : ℕ) := by
        simpa using hij
      have hmax : max ((finCongr hlen).symm i : ℕ) ((finCongr hlen).symm j : ℕ) =
          max (i : ℕ) (j : ℕ) := by simp
      have hlt_take : max (i : ℕ) (j : ℕ) < (b.take k).length := by
        rw [hlen]; exact max_lt i.isLt j.isLt
      have hlt_b : max (i : ℕ) (j : ℕ) < b.length := lt_of_lt_of_le (max_lt i.isLt j.isLt) hk
      simp only [hij, hij', ↓reduceIte, hmax]
      rw [seidelCreationBeta_of_lt (b.take k) hlt_take, seidelCreationBeta_of_lt b hlt_b,
        List.getElem_take]
  rw [← hre, Matrix.charpoly_reindex]

/-- Base case `r = 1`: when `1 ≤ b.length`, `seidelPrefixCharpoly b 1 = Polynomial.X`. -/
theorem seidelPrefixCharpoly_one (b : List Bool) (hb : 1 ≤ b.length) :
    seidelPrefixCharpoly b 1 = Polynomial.X := by
  rw [seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix b hb]
  have hzero : Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) b) 1 = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.symmetricMaxMatrix_apply]
  rw [hzero, Matrix.charpoly_zero, Fintype.card_fin, pow_one]

/-- Base case `r = 2`: when `2 ≤ b.length`, `seidelPrefixCharpoly b 2 = Polynomial.X ^ 2 - 1`. -/
theorem seidelPrefixCharpoly_two (b : List Bool) (hb : 2 ≤ b.length) :
    seidelPrefixCharpoly b 2 = Polynomial.X ^ 2 - 1 := by
  rw [seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix b hb, Matrix.charpoly_fin_two]
  have htr : (Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) b) 2).trace = 0 := by
    rw [Matrix.trace_fin_two, Matrix.symmetricMaxMatrix_apply, Matrix.symmetricMaxMatrix_apply]
    simp
  have hsq : seidelCreationBeta (R := ℝ) b 1 * seidelCreationBeta (R := ℝ) b 1 = 1 := by
    rcases seidelCreationBeta_eq_one_or_neg_one (R := ℝ) b (by omega : 1 < b.length) with h | h <;>
      simp [h]
  have hdet : (Matrix.symmetricMaxMatrix (seidelCreationBeta (R := ℝ) b) 2).det = -1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.symmetricMaxMatrix_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, zero_mul, zero_sub]
    rw [show max (0 : ℕ) 1 = 1 from rfl, show max (1 : ℕ) 0 = 1 from rfl, hsq]
  rw [htr, hdet, map_zero, zero_mul, sub_zero, map_neg, map_one, ← sub_eq_add_neg]

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | .inl _ => Fin.last n
    | .inr i => i.castSucc
  invFun j := if hj : j.1 < n then .inr ⟨j.1, hj⟩ else .inl 0
  left_inv x := by
    rcases x with i | i
    · have : i = 0 := Subsingleton.elim i 0
      subst this; simp
    · simp [i.isLt]
  right_inv j := by
    by_cases hj : j.1 < n
    · simp [hj]
    · have hjeq : j.1 = n := by omega
      simp [Fin.ext_iff, hjeq]

private lemma charmatrix_symmetricMaxMatrix_isSymm (α : ℕ → ℝ) (n : ℕ) :
    (Matrix.symmetricMaxMatrix α n).charmatrix.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.charmatrix_transpose, Matrix.symmetricMaxMatrix_transpose]

private lemma charmatrix_symmetricMaxMatrix_castSucc (α : ℕ → ℝ) (n : ℕ) (a b : Fin n) :
    (Matrix.symmetricMaxMatrix α (n + 1)).charmatrix a.castSucc b.castSucc =
      (Matrix.symmetricMaxMatrix α n).charmatrix a b := by
  by_cases hab : a = b
  · subst hab
    rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.symmetricMaxMatrix_apply,
      Matrix.symmetricMaxMatrix_apply]
    simp
  · have hab' : a.castSucc ≠ b.castSucc := (Fin.castSucc_injective n).ne hab
    rw [Matrix.charmatrix_apply_ne _ _ _ hab, Matrix.charmatrix_apply_ne _ _ _ hab',
      Matrix.symmetricMaxMatrix_apply, Matrix.symmetricMaxMatrix_apply]
    have hne : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hab
    simp [hne]

private lemma charmatrix_symmetricMaxMatrix_last_castSucc (α : ℕ → ℝ) (n : ℕ) (a : Fin n) :
    (Matrix.symmetricMaxMatrix α (n + 1)).charmatrix (Fin.last n) a.castSucc =
      -Polynomial.C (α n) := by
  have hne : Fin.last n ≠ a.castSucc := Fin.ne_of_val_ne (by simp; omega)
  have hne' : (Fin.last n : ℕ) ≠ (a.castSucc : ℕ) := Fin.val_ne_of_ne hne
  have hmax : max (Fin.last n : ℕ) (a.castSucc : ℕ) = n := by
    simp only [Fin.val_last, Fin.val_castSucc]
    exact Nat.max_eq_left (Nat.le_of_lt a.isLt)
  rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.symmetricMaxMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), hmax]

private lemma charmatrix_symmetricMaxMatrix_border_comb (α : ℕ → ℝ) (m : ℕ)
    (hp2 : α (m + 1) * α (m + 1) = 1) (v : Fin (m + 2)) :
    let p := α (m + 1)
    let q := α (m + 2)
    let s := -(p * q)
    (Matrix.symmetricMaxMatrix α (m + 3)).charmatrix (Fin.last (m + 2)) v.castSucc +
        Polynomial.C s *
          (Matrix.symmetricMaxMatrix α (m + 3)).charmatrix (Fin.last (m + 1)).castSucc
            v.castSucc =
      if v = Fin.last (m + 1) then Polynomial.C s * (Polynomial.X + Polynomial.C p) else 0 := by
  intro p q s
  have hsp : s * p = -q := by
    calc s * p = -(p * p) * q := by dsimp [s]; ring
      _ = -q := by rw [hp2]; ring
  by_cases hv : v = Fin.last (m + 1)
  · subst hv
    rw [charmatrix_symmetricMaxMatrix_last_castSucc]
    have hdiag :
        (Matrix.symmetricMaxMatrix α (m + 3)).charmatrix (Fin.last (m + 1)).castSucc
            (Fin.last (m + 1)).castSucc =
          Polynomial.X := by
      rw [Matrix.charmatrix_apply_eq, Matrix.symmetricMaxMatrix_apply]
      simp
    rw [hdiag, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    calc -Polynomial.C q + Polynomial.C s * Polynomial.X
        = Polynomial.C (-q) + Polynomial.C s * Polynomial.X := by rw [map_neg Polynomial.C q]
      _ = Polynomial.C (s * p) + Polynomial.C s * Polynomial.X := by rw [hsp]
      _ = Polynomial.C s * (Polynomial.X + Polynomial.C p) := by rw [map_mul]; ring
  · have hv_lt : v.1 < m + 1 := by
      have hlt := v.isLt
      have hne : v.1 ≠ m + 1 := fun h ↦ hv (Fin.ext h)
      omega
    let v' : Fin (m + 1) := ⟨v.1, hv_lt⟩
    have hv'_cast : v'.castSucc.castSucc = v.castSucc := by ext; rfl
    rw [charmatrix_symmetricMaxMatrix_last_castSucc, ← hv'_cast,
      charmatrix_symmetricMaxMatrix_castSucc, charmatrix_symmetricMaxMatrix_last_castSucc,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
    calc -Polynomial.C q + Polynomial.C s * -Polynomial.C p
        = Polynomial.C (-q) + Polynomial.C s * Polynomial.C (-p) := by
          rw [map_neg Polynomial.C q, map_neg Polynomial.C p]
      _ = Polynomial.C (-q + s * -p) := by rw [← map_mul, ← map_add]
      _ = 0 := by rw [show -q + s * -p = -q - s * p by ring, hsp, sub_self, map_zero]

private lemma dotProduct_mulVec_single_last {n : ℕ} (s : ℝ) (bPoly : ℝ[X])
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X]) (hs : s * s = 1) :
    let x : Fin (n + 1) → ℝ[X] := fun i ↦ if i = Fin.last n then Polynomial.C s * bPoly else 0
    x ⬝ᵥ (A *ᵥ x) = bPoly ^ 2 * A (Fin.last n) (Fin.last n) := by
  intro x
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [x, ↓reduceIte]
      calc (Polynomial.C s * bPoly) * (A (Fin.last n) (Fin.last n) * (Polynomial.C s * bPoly))
          = Polynomial.C (s * s) * bPoly ^ 2 * A (Fin.last n) (Fin.last n) := by
            rw [map_mul]; ring
        _ = bPoly ^ 2 * A (Fin.last n) (Fin.last n) := by rw [hs, map_one, one_mul]
    · intro j _ hj; simp [x, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi; simp [x, hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma adjugate_charmatrix_symmetricMaxMatrix_last (α : ℕ → ℝ) (m : ℕ) :
    (Matrix.symmetricMaxMatrix α (m + 2)).charmatrix.adjugate (Fin.last (m + 1))
        (Fin.last (m + 1)) =
      (Matrix.symmetricMaxMatrix α (m + 1)).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.succAbove_last]
  have hpow : (-1 : ℝ[X]) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsub :
      (Matrix.symmetricMaxMatrix α (m + 2)).charmatrix.submatrix Fin.castSucc Fin.castSucc =
        (Matrix.symmetricMaxMatrix α (m + 1)).charmatrix :=
    Matrix.ext fun i j ↦ charmatrix_symmetricMaxMatrix_castSucc α (m + 1) i j
  rw [hpow, one_mul, hsub, Matrix.charpoly]

private lemma charpoly_symmetricMaxMatrix_add_three (α : ℕ → ℝ) (m : ℕ)
    (h1 : α (m + 1) = 1 ∨ α (m + 1) = -1) (h2 : α (m + 2) = 1 ∨ α (m + 2) = -1) :
    (Matrix.symmetricMaxMatrix α (m + 3)).charpoly =
      2 * (Polynomial.X + Polynomial.C (α (m + 1))) *
          (Matrix.symmetricMaxMatrix α (m + 2)).charpoly -
        (Polynomial.X + Polynomial.C (α (m + 1))) ^ 2 *
          (Matrix.symmetricMaxMatrix α (m + 1)).charpoly := by
  let p : ℝ := α (m + 1)
  let q : ℝ := α (m + 2)
  let s : ℝ := -(p * q)
  have hp2 : p * p = 1 := by rcases h1 with h | h <;> simp [p, h]
  have hq2 : q * q = 1 := by rcases h2 with h | h <;> simp [q, h]
  have hs2 : s * s = 1 := by
    calc s * s = (p * p) * (q * q) := by dsimp [s]; ring
      _ = 1 := by rw [hp2, hq2, mul_one]
  have hsq : s * q = -p := by
    calc s * q = -p * (q * q) := by dsimp [s]; ring
      _ = -p := by rw [hq2]; ring
  let iLast : Fin (m + 3) := Fin.last (m + 2)
  let iPrev : Fin (m + 3) := (Fin.last (m + 1)).castSucc
  have hne : iLast ≠ iPrev := Fin.ne_of_val_ne (by simp [iLast, iPrev])
  let C3 : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ[X] :=
    (Matrix.symmetricMaxMatrix α (m + 3)).charmatrix
  let M : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ[X] :=
    Matrix.transvection iLast iPrev (Polynomial.C s) * C3 *
      Matrix.transvection iPrev iLast (Polynomial.C s)
  have hdetM : M.det = (Matrix.symmetricMaxMatrix α (m + 3)).charpoly := by
    simp only [M, Matrix.det_mul, Matrix.det_transvection_of_ne iLast iPrev hne,
      Matrix.det_transvection_of_ne iPrev iLast hne.symm, one_mul, mul_one, C3, Matrix.charpoly]
  let bPoly : ℝ[X] := Polynomial.X + Polynomial.C p
  let x : Fin (m + 2) → ℝ[X] := fun i ↦
    if i = Fin.last (m + 1) then Polynomial.C s * bPoly else 0
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ[X] :=
    (Matrix.symmetricMaxMatrix α (m + 2)).charmatrix
  have hC3_symm : C3.IsSymm := charmatrix_symmetricMaxMatrix_isSymm α (m + 3)
  have hC3_prev_prev : C3 iPrev iPrev = Polynomial.X := by
    simp [C3, Matrix.charmatrix_apply_eq, Matrix.symmetricMaxMatrix_apply]
  have hC3_last_last : C3 iLast iLast = Polynomial.X := by
    simp [C3, Matrix.charmatrix_apply_eq, Matrix.symmetricMaxMatrix_apply]
  have hC3_last_prev : C3 iLast iPrev = -Polynomial.C q :=
    charmatrix_symmetricMaxMatrix_last_castSucc α (m + 2) (Fin.last (m + 1))
  have hC3_prev_last : C3 iPrev iLast = -Polynomial.C q :=
    (hC3_symm.apply iLast iPrev).trans hC3_last_prev
  have hsub_M :
      M.submatrix (finOneSumEquiv (m + 2)) (finOneSumEquiv (m + 2)) =
        Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * bPoly)
          (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) x) B := by
    refine Matrix.ext fun u v ↦ ?_
    rcases u with u | u <;> rcases v with v | v
    · simp only [Matrix.submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      dsimp only [M]
      rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
        Matrix.transvection_mul_apply_same, hC3_last_last, hC3_prev_last, hC3_last_prev,
        hC3_prev_prev]
      calc (Polynomial.X + Polynomial.C s * -Polynomial.C q) +
              Polynomial.C s * (-Polynomial.C q + Polynomial.C s * Polynomial.X)
          = (1 + Polynomial.C (s * s)) * Polynomial.X + Polynomial.C (-2 * (s * q)) := by
            simp only [map_mul, map_neg, map_ofNat]; ring
        _ = 2 * bPoly := by
          rw [hs2, hsq, map_one, show (-2 : ℝ) * -p = 2 * p by ring, map_mul, map_ofNat]
          dsimp [bPoly]; ring
    · simp only [Matrix.submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₁₂, Matrix.replicateRow_apply]
      have hv_ne : v.castSucc ≠ iLast :=
        Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_last, iLast]; omega)
      dsimp only [M]
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hv_ne, Matrix.transvection_mul_apply_same]
      exact charmatrix_symmetricMaxMatrix_border_comb α m hp2 v
    · simp only [Matrix.submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₁, Matrix.replicateCol_apply]
      have hu_ne : u.castSucc ≠ iLast :=
        Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_last, iLast]; omega)
      dsimp only [M]
      rw [Matrix.mul_transvection_apply_same,
        Matrix.transvection_mul_apply_of_ne (ha := hu_ne),
        Matrix.transvection_mul_apply_of_ne (ha := hu_ne),
        hC3_symm.apply iLast u.castSucc, hC3_symm.apply iPrev u.castSucc]
      exact charmatrix_symmetricMaxMatrix_border_comb α m hp2 u
    · simp only [Matrix.submatrix_apply, finOneSumEquiv, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂]
      have hu_ne : u.castSucc ≠ iLast :=
        Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_last, iLast]; omega)
      have hv_ne : v.castSucc ≠ iLast :=
        Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_last, iLast]; omega)
      dsimp only [M]
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hv_ne,
        Matrix.transvection_mul_apply_of_ne (ha := hu_ne)]
      exact charmatrix_symmetricMaxMatrix_castSucc α (m + 2) u v
  have hdet_block : M.det = 2 * bPoly * B.det - x ⬝ᵥ (B.adjugate *ᵥ x) := by
    have h :=
      Matrix.det_fromBlocks_replicateRow_replicateCol_self (ι := Fin 1) (2 * bPoly) x B
    rw [← hsub_M] at h
    refine Eq.trans ?_ h
    convert (Matrix.det_submatrix_equiv_self (finOneSumEquiv (m + 2)) M).symm
  have hdot := dotProduct_mulVec_single_last s bPoly B.adjugate hs2
  have hadj := adjugate_charmatrix_symmetricMaxMatrix_last α m
  rw [← hdetM, hdet_block, hdot, hadj]
  rfl

/-- **Three-term Seidel characteristic polynomial recurrence**: for any binary creation sequence
`b : List Bool` and prefix length `r` with `3 ≤ r` and `r ≤ b.length`, `seidelPrefixCharpoly b r`
equals `2 * (X + C β) * seidelPrefixCharpoly b (r - 1) - (X + C β) ^ 2 *`
`seidelPrefixCharpoly b (r - 2)`, where `β = seidelCreationBeta b (r - 2)`. -/
theorem theorem_2_2_seidel_charpoly_rec (b : List Bool) {r : ℕ} (hr : 3 ≤ r)
    (hrb : r ≤ b.length) :
    seidelPrefixCharpoly b r =
      2 * (Polynomial.X + Polynomial.C (seidelCreationBeta b (r - 2))) *
          seidelPrefixCharpoly b (r - 1) -
        (Polynomial.X + Polynomial.C (seidelCreationBeta b (r - 2))) ^ 2 *
          seidelPrefixCharpoly b (r - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h1 : seidelCreationBeta (R := ℝ) b (m + 1) = 1 ∨
      seidelCreationBeta (R := ℝ) b (m + 1) = -1 :=
    seidelCreationBeta_eq_one_or_neg_one b (by omega)
  have h2 : seidelCreationBeta (R := ℝ) b (m + 2) = 1 ∨
      seidelCreationBeta (R := ℝ) b (m + 2) = -1 :=
    seidelCreationBeta_eq_one_or_neg_one b (by omega)
  have hr1 : m + 2 ≤ b.length := by omega
  have hr2 : m + 1 ≤ b.length := by omega
  simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
  rw [seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix b hrb,
    seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix b hr1,
    seidelPrefixCharpoly_eq_charpoly_symmetricMaxMatrix b hr2]
  exact charpoly_symmetricMaxMatrix_add_three (seidelCreationBeta b) m h1 h2

/-- Counterexample on the connected threshold graph `creationThresholdGraph [false, false, true]`
(`P₃`, `r = 3`) refuting the extra factor of `2` in the printed recurrence:
`Φ_3(X) ≠ 2 (X + β_2) Φ_2(X) - 2 (X + β_2)^2 Φ_1(X)`. -/
theorem theorem_2_2_printed_counterexample :
    (creationThresholdGraph [false, false, true]).IsThresholdGraph ∧
      (creationThresholdGraph [false, false, true]).Connected ∧
      seidelPrefixCharpoly [false, false, true] 3 ≠
        2 * (Polynomial.X + Polynomial.C (seidelCreationBeta [false, false, true] 1)) *
            seidelPrefixCharpoly [false, false, true] 2 -
          2 * (Polynomial.X + Polynomial.C (seidelCreationBeta [false, false, true] 1)) ^ 2 *
            seidelPrefixCharpoly [false, false, true] 1 := by
  refine ⟨isThresholdGraph_creationThresholdGraph _,
    (connected_creationThresholdGraph_iff (b := [false, false, true]) (by decide)).mpr
      (Or.inr (by decide)),
    fun h ↦ ?_⟩
  have hrec := theorem_2_2_seidel_charpoly_rec [false, false, true] (r := 3) (by decide) (by decide)
  rw [hrec] at h
  simp only [Nat.reduceSub] at h
  rw [seidelPrefixCharpoly_two _ (by decide), seidelPrefixCharpoly_one _ (by decide),
    seidelCreationBeta_of_lt _ (by decide)] at h
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true,
    ↓reduceIte, map_one] at h
  have heval := congrArg (Polynomial.eval (1 : ℝ)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] at heval
  norm_num at heval

end PrefixCharpolyRecurrence

end Papers.arxiv_2101_03364
