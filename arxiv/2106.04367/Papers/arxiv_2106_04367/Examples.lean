module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Xu, Yingzhou Lee, "New discovery of
   a conversion of generalized singular values", arXiv:2106.04367 (v1),
   https://arxiv.org/abs/2106.04367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_04367.Remark

import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Concrete Non-Vacuity Benchmarks and Scale-Normalization Counterexample

This module provides explicit, non-degenerate instances of Grassmann matrix pairs (GMP over `ℂ`)
and real matrix pairs (RMP over `ℝ`) across the dimension regimes of Theorem 3.1 and Remark 3.1
in Weiwei Xu and Yingzhou Lee, *New discovery of a conversion of generalized singular values*
(`arXiv:2106.04367v1`), together with an explicit witness for the Definition 2.2 scale-invariance
erratum.

## Main declarations

* `Papers.arxiv_2106_04367.gmpExampleA`, `Papers.arxiv_2106_04367.gmpExampleB`,
  `Papers.arxiv_2106_04367.gmpExample_isGrassmanMatrixPair`,
  `Papers.arxiv_2106_04367.gmpExample_gsvAlpha_zero`,
  `Papers.arxiv_2106_04367.gmpExample_gsvAlpha_one`,
  `Papers.arxiv_2106_04367.gmpExample_gsvBeta_zero`,
  `Papers.arxiv_2106_04367.gmpExample_gsvBeta_one`,
  `Papers.arxiv_2106_04367.gmpExample_joint_theorem31`,
  `Papers.arxiv_2106_04367.gmpExample_joint_gsvd_and_remark31`: a non-trivial
  `(2, 2, 2)`-Grassmann matrix pair over `ℂ` with complex entries and distinct generalized
  singular values `(3 / 5, 4 / 5)` and `(5 / 13, 12 / 13)`, jointly satisfying Definition 2.1,
  Definition 2.2, GSVD polar factorization, Theorem 3.1, and Remark 3.1.
* `Papers.arxiv_2106_04367.rmpTallBExampleA`, `Papers.arxiv_2106_04367.rmpTallBExampleB`,
  `Papers.arxiv_2106_04367.rmpTallBExample_isRealMatrixPair`,
  `Papers.arxiv_2106_04367.rmpTallBExample_gsvAlpha_one_eq_zero`: a `(1, 2, 2)`-real matrix
  pair (`m = 1 < n = 2`) exhibiting the trailing zero-padding `\alpha_1 = 0` in Theorem 3.1.
* `Papers.arxiv_2106_04367.rmpTallAExampleA`, `Papers.arxiv_2106_04367.rmpTallAExampleB`,
  `Papers.arxiv_2106_04367.rmpTallAExample_isRealMatrixPair`,
  `Papers.arxiv_2106_04367.rmpTallAExample_gsvBeta_zero_eq_zero`: a `(2, 1, 2)`-real matrix
  pair (`p = 1 < n = 2`) exhibiting the leading zero-padding `\beta_0 = 0` in Theorem 3.1.
* `Papers.arxiv_2106_04367.unnormalizedGSVSet_contains_non_unit_pair`: concrete `(1, 1, 1)`-RMP
  witness showing `(1, 1) ∈ unnormalizedGSVSet A B` while `(1, 1) ∉ normalizedGSVSet A B`
  (`template.tex:37`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2106_04367

/-! ### 1. Non-Trivial `(2, 2, 2)`-Grassmann Matrix Pair (`ℂ`) -/

section ComplexGMPBenchmark

/-- Left matrix `A = diag(5, 3)` of a concrete `(2, 2, 2)`-Grassmann matrix pair over `ℂ`. -/
def gmpExampleA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![5, 3]

/-- Right matrix `B = diag(12i, 4)` of a concrete `(2, 2, 2)`-Grassmann matrix pair over `ℂ`. -/
def gmpExampleB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![12 * Complex.I, 4]

private lemma gmpExample_gram :
    gmpExampleAᴴ * gmpExampleA + gmpExampleBᴴ * gmpExampleB =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(169 : ℝ), 25] i : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · suffices (5 : ℂ) * 5 + -(12 * Complex.I * (12 * Complex.I)) = 169 by
      simpa [gmpExampleA, gmpExampleB, Complex.conj_ofNat] using this
    calc (5 : ℂ) * 5 + -(12 * Complex.I * (12 * Complex.I))
          = 25 - 144 * Complex.I ^ 2 := by ring
        _ = 169 := by rw [Complex.I_sq]; norm_num
  · simp [gmpExampleA, gmpExampleB]
  · simp [gmpExampleA, gmpExampleB]
  · simp [gmpExampleA, gmpExampleB, Complex.conj_ofNat]
    norm_num

/-- `(gmpExampleA, gmpExampleB)` is a genuine `(2, 2, 2)`-Grassmann matrix pair over `ℂ`
(Definition 2.1, `template.tex:27`). -/
theorem gmpExample_isGrassmanMatrixPair : IsGrassmanMatrixPair gmpExampleA gmpExampleB := by
  rw [isGrassmanMatrixPair_iff, ← isFullColumnRankPair_iff,
    isFullColumnRankPair_iff_isUnit_conjTranspose_mul_add,
    gmpExample_gram, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  fin_cases i <;> norm_num

private lemma gmpExample_posDefInvSqrt :
    ((isFullColumnRankPair_iff _ _).mpr ((isGrassmanMatrixPair_iff _ _).mp
      gmpExample_isGrassmanMatrixPair)).posDef_conjTranspose_mul_add.1.invSqrt =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 / 13 : ℝ), 1 / 5] i : ℝ) : ℂ)) := by
  have hdiag :
      gmpExampleAᴴ * gmpExampleA + gmpExampleBᴴ * gmpExampleB =
        ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (fun i : Fin 2 ↦ ((![(169 : ℝ), 25] i : ℝ) : ℂ)) *
          star ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa using gmpExample_gram
  rw [((isFullColumnRankPair_iff _ _).mpr ((isGrassmanMatrixPair_iff _ _).mp
    gmpExample_isGrassmanMatrixPair)).posDef_conjTranspose_mul_add.invSqrt_eq_unitary_conj_diagonal
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) ![(169 : ℝ), 25]
    (fun i ↦ by fin_cases i <;> norm_num) hdiag]
  simp only [OneMemClass.coe_one, Matrix.one_mul, star_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma gmpExample_leftGram :
    let M := gmpExampleA *
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 / 13 : ℝ), 1 / 5] i : ℝ) : ℂ))
    let W : Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.permutationUnitary (Equiv.swap (0 : Fin 2) 1)
    Mᴴ * M = (W : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun j : Fin 2 ↦ ((![(3 / 5 : ℝ), 5 / 13] j ^ 2 : ℝ) : ℂ)) *
      (W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  dsimp only
  rw [Matrix.coe_permutationUnitary]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [gmpExampleA, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [gmpExampleA, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [gmpExampleA, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [gmpExampleA, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- First generalized singular value `\alpha_0 = 3 / 5` of `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_gsvAlpha_zero :
    gsvAlpha ((isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)) 0 = 3 / 5 := by
  rw [gsvAlpha_def, gmpExample_posDefInvSqrt]
  exact singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal _
    ![3 / 5, 5 / 13]
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · norm_num
      · exact absurd hab (by decide)
      · exact le_rfl)
    (Matrix.permutationUnitary (Equiv.swap (0 : Fin 2) 1))
    gmpExample_leftGram 0

/-- Second generalized singular value `\alpha_1 = 5 / 13` of `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_gsvAlpha_one :
    gsvAlpha ((isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)) 1 = 5 / 13 := by
  rw [gsvAlpha_def, gmpExample_posDefInvSqrt]
  exact singularValues_eq_of_conjTranspose_mul_self_unitary_diagonal _
    ![3 / 5, 5 / 13]
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · norm_num
      · exact absurd hab (by decide)
      · exact le_rfl)
    (Matrix.permutationUnitary (Equiv.swap (0 : Fin 2) 1))
    gmpExample_leftGram 1

/-- First generalized singular value `\beta_0 = 4 / 5` of `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_gsvBeta_zero :
    gsvBeta ((isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)) 0 = 4 / 5 := by
  rw [gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq, gmpExample_gsvAlpha_zero]
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Second generalized singular value `\beta_1 = 12 / 13` of `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_gsvBeta_one :
    gsvBeta ((isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)) 1 = 12 / 13 := by
  rw [gsvBeta_eq_sqrt_one_sub_gsvAlpha_sq, gmpExample_gsvAlpha_one]
  rw [show (1 : ℝ) - (5 / 13) ^ 2 = (12 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Joint non-vacuity check: Theorem 3.1 (`gmp_gsv_conversion`), Pythagorean normalization,
and `normalizedGSVSet` membership hold simultaneously on `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_joint_theorem31 :
    let hAB := (isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)
    ∃ D : StackedSVD gmpExampleA gmpExampleB,
      (∀ i : Fin 2, gsvAlpha hAB i = D.gamma i) ∧
      (∀ i : Fin 2, gsvBeta hAB i = D.theta i) ∧
      (∀ i : Fin 2, gsvAlpha hAB i ^ 2 + gsvBeta hAB i ^ 2 = 1) ∧
      (∀ i : Fin 2, gsvPair hAB i ∈ normalizedGSVSet gmpExampleA gmpExampleB) := by
  intro hAB
  obtain ⟨D⟩ := exists_stackedSVD hAB
  have hconv := gmp_gsv_conversion gmpExample_isGrassmanMatrixPair D
  exact ⟨D, fun i ↦ hconv.1 le_rfl i, fun i ↦ hconv.2.2.1 le_rfl i,
    fun i ↦ gsvAlpha_sq_add_gsvBeta_sq hAB i,
    fun i ↦ gsvPair_mem_normalizedGSVSet hAB i⟩

/-- Joint non-vacuity check: `exists_gsvd_polar_factorization` and `remark31_one_sided_conversion`
hold simultaneously on `(gmpExampleA, gmpExampleB)`. -/
theorem gmpExample_joint_gsvd_and_remark31 :
    let hAB := (isFullColumnRankPair_iff _ _).mpr
      ((isGrassmanMatrixPair_iff _ _).mp gmpExample_isGrassmanMatrixPair)
    ∃ (G : GSVD gmpExampleA gmpExampleB) (W : Matrix.unitaryGroup (Fin 2) ℂ)
      (D : StackedSVD gmpExampleA gmpExampleB),
      G.α = gsvAlpha hAB ∧
      G.β = gsvBeta hAB ∧
      G.R * G.posDef_R_gram.1.invSqrt = (W : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ i : Fin 2,
        gsvAlpha hAB i = D.gamma i ∧
        gsvBeta hAB i = Real.sqrt (1 - D.gamma i ^ 2)) ∧
      (∀ i : Fin 2,
        gsvBeta hAB i = D.theta i ∧
        gsvAlpha hAB i = Real.sqrt (1 - D.theta i ^ 2)) := by
  intro hAB
  obtain ⟨G, W, hα, hβ, _, hpolar, _, _⟩ := exists_gsvd_polar_factorization hAB
  obtain ⟨D⟩ := exists_stackedSVD hAB
  obtain ⟨_, hL₁, hL₂⟩ := remark31_one_sided_conversion hAB D
  refine ⟨G, W, D, hα, hβ, hpolar, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := hL₁ le_rfl i
    simp only [i.isLt, ↓reduceDIte] at hi
    exact hi
  · have hi := hL₂ le_rfl i
    simp only [Nat.sub_self, not_lt_zero, ↓reduceDIte] at hi
    obtain ⟨_, hβi, hαi⟩ := hi
    exact ⟨hβi, hαi⟩

end ComplexGMPBenchmark

/-! ### 2. Rectangular Real Matrix Pairs (`m < n` and `p < n` Zero-Padding Regimes) -/

section RectangularRMPBenchmarks

/-- Left matrix `A = [1, 0]` of a `(1, 2, 2)`-real matrix pair (`m = 1 < n = 2`). -/
def rmpTallBExampleA : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 0]

/-- Right matrix `B = [[0, 0], [0, 1]]` of a `(1, 2, 2)`-real matrix pair. -/
def rmpTallBExampleB : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, 1]

private lemma rmpTallBExample_gram :
    rmpTallBExampleAᴴ * rmpTallBExampleA + rmpTallBExampleBᴴ * rmpTallBExampleB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rmpTallBExampleA, rmpTallBExampleB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(rmpTallBExampleA, rmpTallBExampleB)` is a `(1, 2, 2)`-real matrix pair (`m < n`). -/
theorem rmpTallBExample_isRealMatrixPair : IsRealMatrixPair rmpTallBExampleA rmpTallBExampleB := by
  rw [isRealMatrixPair_iff, ← isFullColumnRankPair_iff,
    isFullColumnRankPair_iff_isUnit_conjTranspose_mul_add, rmpTallBExample_gram]
  exact isUnit_one

/-- For the `(1, 2, 2)`-RMP `(rmpTallBExampleA, rmpTallBExampleB)` (`m = 1 < n = 2`), the trailing
generalized singular value vanishes (`\alpha_1 = 0`), illustrating Theorem 3.1 (`template.tex:70`)
and Remark 3.1 (`template.tex:117`). -/
theorem rmpTallBExample_gsvAlpha_one_eq_zero :
    gsvAlpha ((isFullColumnRankPair_iff _ _).mpr
      ((isRealMatrixPair_iff _ _).mp rmpTallBExample_isRealMatrixPair)) 1 = 0 := by
  let hAB := (isFullColumnRankPair_iff _ _).mpr
    ((isRealMatrixPair_iff _ _).mp rmpTallBExample_isRealMatrixPair)
  obtain ⟨D⟩ := exists_stackedSVD hAB
  exact gsvAlpha_eq_zero_of_ge hAB D 1 le_rfl

/-- Left matrix `A = [[1, 0], [0, 0]]` of a `(2, 1, 2)`-real matrix pair (`p = 1 < n = 2`). -/
def rmpTallAExampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

/-- Right matrix `B = [0, 1]` of a `(2, 1, 2)`-real matrix pair (`p = 1 < n = 2`). -/
def rmpTallAExampleB : Matrix (Fin 1) (Fin 2) ℝ :=
  !![0, 1]

private lemma rmpTallAExample_gram :
    rmpTallAExampleAᴴ * rmpTallAExampleA + rmpTallAExampleBᴴ * rmpTallAExampleB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rmpTallAExampleA, rmpTallAExampleB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(rmpTallAExampleA, rmpTallAExampleB)` is a `(2, 1, 2)`-real matrix pair (`p < n`). -/
theorem rmpTallAExample_isRealMatrixPair : IsRealMatrixPair rmpTallAExampleA rmpTallAExampleB := by
  rw [isRealMatrixPair_iff, ← isFullColumnRankPair_iff,
    isFullColumnRankPair_iff_isUnit_conjTranspose_mul_add, rmpTallAExample_gram]
  exact isUnit_one

/-- For the `(2, 1, 2)`-RMP `(rmpTallAExampleA, rmpTallAExampleB)` (`p = 1 < n = 2`), the leading
generalized singular value vanishes (`\beta_0 = 0`), illustrating Theorem 3.1 (`template.tex:73`)
and Remark 3.1 (`template.tex:118`). -/
theorem rmpTallAExample_gsvBeta_zero_eq_zero :
    gsvBeta ((isFullColumnRankPair_iff _ _).mpr
      ((isRealMatrixPair_iff _ _).mp rmpTallAExample_isRealMatrixPair)) 0 = 0 := by
  let hAB := (isFullColumnRankPair_iff _ _).mpr
    ((isRealMatrixPair_iff _ _).mp rmpTallAExample_isRealMatrixPair)
  obtain ⟨D⟩ := exists_stackedSVD hAB
  exact gsvBeta_eq_zero_of_lt hAB D (by decide) 0 (by decide)

end RectangularRMPBenchmarks

/-! ### 3. Definition 2.2 Scale-Invariance Erratum Counterexample -/

section ErratumWitness

/-- For the `(1, 1, 1)`-RMP `A = [1]`, `B = [1]`, the unnormalized homogeneous determinant
equation in Definition 2.2 (`template.tex:37`) admits `(1, 1) ∈ unnormalizedGSVSet A B` with
`1^2 + 1^2 = 2 ≠ 1`, so `(1, 1) ∉ normalizedGSVSet A B`. -/
theorem unnormalizedGSVSet_contains_non_unit_pair :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsRealMatrixPair A B ∧
      ((1 : ℝ), (1 : ℝ)) ∈ unnormalizedGSVSet A B ∧
      ((1 : ℝ), (1 : ℝ)) ∉ normalizedGSVSet A B := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isRealMatrixPair_iff, ← isFullColumnRankPair_iff,
      isFullColumnRankPair_iff_isUnit_conjTranspose_mul_add,
      show (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ * 1 + 1ᴴ * 1 = Matrix.diagonal ![(2 : ℝ)] by
        ext i j; fin_cases i; fin_cases j; simp; norm_num,
      Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i; fin_cases i; norm_num
  · rw [mem_unnormalizedGSVSet_iff]
    refine ⟨?_, zero_le_one, zero_le_one, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst h
      norm_num at h1
    · simp
  · rw [mem_normalizedGSVSet_iff]
    rintro ⟨_, _, hnorm, _⟩
    norm_num at hnorm

end ErratumWitness

end Papers.arxiv_2106_04367
