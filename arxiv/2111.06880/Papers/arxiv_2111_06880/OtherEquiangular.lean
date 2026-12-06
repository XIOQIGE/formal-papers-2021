module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06880.EquiangularTensors

import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Equiangular Tight Frames, Icosahedral Tensors, and Non-ETF Equiangular Sets

Formalizes Section 4.5 (*Other Equiangular Tensors*, including Examples 4.10 and 4.11) of Muller,
Robeva, and Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3`, under
standard Lean axioms, together with the icosahedral indefinite-weight counterexample to the
indefinite `‖V Λ Vᵀ‖₂` form of Theorem 4.2 Eq. (4.4).

## Main declarations
* `cubeDiagonalsMatrix`, `isUnitETF_cubeDiagonalsMatrix`,
  `isRobustEigenvector_cubeDiagonalsMatrix_of_even`, `goldenRatio`, `icosahedralMatrix`,
  `transpose_mul_icosahedralMatrix`, `isUnitETF_icosahedralMatrix`, `sixteenLinesIntMatrix`,
  `sixteenLinesMatrix`, `isUnitETF_sixteenLinesMatrix`,
  `isRobustEigenvector_sixteenLinesMatrix_of_even`: concrete unit ETFs in $\mathbb{R}^3$ and
  $\mathbb{R}^6$.
* `icosahedralBound_lt_one`, `isRobustEigenvector_icosahedralMatrix_of_even`,
  `not_isEuclidEigenvector_icosahedralMatrix_of_odd`, `isEuclidEigenpair_icosahedralMatrix_zero`,
  `isRobustEigenvector_icosahedralMatrix_zero`: Example 4.10 (icosahedral tensor).
* `nonETFEquiangularMatrix`, `isUnitEquiangularSet_nonETFEquiangularMatrix`,
  `not_isETF_nonETFEquiangularMatrix`,
  `not_exists_smul_sum_equiangularSign_nonETFEquiangularMatrix`,
  `not_isEuclidEigenvector_etfAllOnesTensor_nonETFEquiangularMatrix`,
  `mulVec_nonETFEquiangularMatrix_eq_zero_iff`, `isEuclidEigenpair_nonETFEquiangularMatrix_of_odd`,
  `isEuclidEigenpair_nonETFEquiangularMatrix_zero_of_even`,
  `not_exists_ne_zero_eigenpair_nonETFEquiangularMatrix_of_even`,
  `not_isEuclidEigenvector_nonETFEquiangularMatrix_of_even`,
  `zero_eigenpair_nonETFEquiangularMatrix_even_kernel_witness`: Example 4.11 (non-ETF equiangular
  set).
* `errata_thm4_2_indefinite_bound_not_robust`: icosahedral ETF counterexample at $d = 5$ with
  indefinite kernel weights showing Theorem 4.2 Eq. (4.4) (`‖V Λ Vᵀ‖₂`) does not imply robustness.

## Source correspondence
* `main_revision1.tex`: Section 4.5 (`main_revision1.tex:768–792`,
  Eq. (4.12)), Example 4.10 (Eqs. (4.13)–(4.14), `main_revision1.tex:800–819`), and Example 4.11
  (`main_revision1.tex:820–833`).

## Formalization notes
* `main_revision1.tex:379–383, 401–402` (Theorem 4.2 Eq. (4.4), `arXiv:2111.06880v3`):
  `errata_thm4_2_indefinite_bound_not_robust` exhibits an indefinite kernel vector `lam` on
  `icosahedralMatrix` at $d = 5$ with `0 < lam 1` where Eq. (4.4) is strictly `< 1` ($\approx 0.89$)
  yet `icosahedralMatrix.frameCol 1` fails to be robust (even up to sign).
-/

public section
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology
namespace Papers.arxiv_2111_06880
open CubicTensor Matrix EuclideanSpace Filter

section ConcreteETFs
private lemma isUnitETF_of_intMatrix {n r : ℕ} (hn : 1 ≤ n) (hnr : n ≤ r)
    (B : Matrix (Fin n) (Fin r) ℤ) {m : ℕ}
    (htight : B * Bᵀ = (r : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hdiag : ∀ j : Fin r, (Bᵀ * B) j j = (n : ℤ))
    (hoff : ∀ j k : Fin r, j ≠ k → ((Bᵀ * B) j k) ^ 2 = (m ^ 2 : ℤ)) :
    IsUnitETF ((1 / √(n : ℝ)) • B.map Int.cast) ((m : ℝ) / (n : ℝ)) := by
  let s : ℝ := 1 / √(n : ℝ)
  let C : Matrix (Fin n) (Fin r) ℝ := B.map Int.cast
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_sq : s * s = 1 / (n : ℝ) := by
    dsimp [s]; rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hn_pos.le]
  have hcast_tight : C * Cᵀ = (r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b; have hab := congrFun (congrFun htight a) b
    simp only [C, Matrix.mul_apply, transpose_apply, map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hab ⊢
    exact_mod_cast hab
  have hgram (j k : Fin r) :
      ⟪(s • C).frameCol j, (s • C).frameCol k⟫_ℝ = (1 / (n : ℝ)) * (((Bᵀ * B) j k : ℤ) : ℝ) := by
    rw [inner_frameCol_eq_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_sq, Matrix.smul_apply, smul_eq_mul]
    congr 1; simp [C, Matrix.mul_apply]
  refine ⟨hn, hnr, ⟨div_pos (Nat.cast_pos.mpr (by omega)) hn_pos, ?_⟩,
    zero_lt_one, div_nonneg (Nat.cast_nonneg m) hn_pos.le, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hs_sq, hcast_tight, smul_smul, one_div_mul_eq_div]; simp
  · rw [← real_inner_self_eq_norm_sq, hgram j j, hdiag j, Int.cast_natCast,
      one_div_mul_cancel hn_pos.ne']
  · rw [Real.norm_eq_abs, hgram j k, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    have hsq_abs : |(((Bᵀ * B) j k : ℤ) : ℝ)| ^ 2 = (m : ℝ) ^ 2 := by
      rw [sq_abs]; exact_mod_cast hoff j k hjk
    rw [(sq_eq_sq₀ (abs_nonneg _) (Nat.cast_nonneg m)).mp hsq_abs, one_div_mul_eq_div]

private def cubeDiagonalsIntMatrix : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![![1, -1, -1, -1], ![1, 1, -1, 1], ![1, 1, 1, -1]]
/-- The $3 \times 4$ matrix of unit cube diagonals in $\mathbb{R}^3$. -/
@[expose] noncomputable def cubeDiagonalsMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  (1 / √3 : ℝ) • Matrix.of ![![1, -1, -1, -1], ![1, 1, -1, 1], ![1, 1, 1, -1]]
theorem cubeDiagonalsMatrix_def : cubeDiagonalsMatrix =
    (1 / √3 : ℝ) • Matrix.of ![![1, -1, -1, -1], ![1, 1, -1, 1], ![1, 1, 1, -1]] := rfl
/-- `cubeDiagonalsMatrix` is a unit-norm ETF in $\mathbb{R}^3$ with coherence $\alpha = 1 / 3$. -/
theorem isUnitETF_cubeDiagonalsMatrix : IsUnitETF cubeDiagonalsMatrix (1 / 3) := by
  have heq : cubeDiagonalsMatrix =
      (1 / √((3 : ℕ) : ℝ)) • cubeDiagonalsIntMatrix.map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cubeDiagonalsMatrix, cubeDiagonalsIntMatrix]
  rw [heq, show (1 / 3 : ℝ) = ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) by norm_num]
  exact isUnitETF_of_intMatrix (by decide) (by decide) cubeDiagonalsIntMatrix
    (by decide) (by decide) (by decide)

private lemma mul_add_one_lt_three_mul_pow {c : ℕ} (hc : c ≤ 8) {m : ℕ} (hm : 2 ≤ m) :
    (c : ℝ) * ((m : ℝ) + 1) < 3 * (3 : ℝ) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  have hc' : (c : ℝ) ≤ 8 := Nat.cast_le.mpr hc
  induction k with
  | zero => push_cast; norm_num; linarith
  | succ k ih =>
    have hpow : (9 : ℝ) ≤ (3 : ℝ) ^ (k + 2) :=
      (by norm_num : (9 : ℝ) = (3 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hstep : (c : ℝ) * (((k + 1 + 2 : ℕ) : ℝ) + 1) =
        (c : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) + (c : ℝ) := by push_cast; ring
    rw [hstep, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; linarith

/-- Every column of `cubeDiagonalsMatrix` is a robust eigenvector of
`etfAllOnesTensor d cubeDiagonalsMatrix` for all even $d \ge 4$. -/
theorem isRobustEigenvector_cubeDiagonalsMatrix_of_even {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    (j : Fin 4) :
    IsRobustEigenvector (etfAllOnesTensor d cubeDiagonalsMatrix)
      (cubeDiagonalsMatrix.frameCol j) := by
  refine isRobustEigenvector_etfAllOnesTensor_of_bound heven (by omega)
    isUnitETF_cubeDiagonalsMatrix ?_ j
  let m : ℕ := d - 2
  have hlt := mul_add_one_lt_three_mul_pow (c := 4) (by decide) (m := m) (by omega)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos (by norm_num) m
  have hnum_lt : ((4 : ℝ) / (3 : ℝ)) * (1 / 3 : ℝ) ^ m * ((d : ℝ) - 1) < 1 := by
    rw [div_pow, one_pow, show (d : ℝ) - 1 = (m : ℝ) + 1 by
      rw [show d = m + 2 by omega]; push_cast; ring,
      show ((4 : ℝ) / 3) * (1 / (3 : ℝ) ^ m) * ((m : ℝ) + 1) =
        ((4 : ℝ) * ((m : ℝ) + 1)) / (3 * (3 : ℝ) ^ m) by field_simp [hpow_pos.ne']]
    exact (div_lt_one (by positivity)).mpr hlt
  have hden_ge : 1 ≤ 1 + (1 / 3 : ℝ) ^ m * (((4 : ℝ) / (3 : ℝ)) - 1) :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num) m) (by norm_num))
  exact (div_lt_one (zero_lt_one.trans_le hden_ge)).mpr (hnum_lt.trans_le hden_ge)

/-- The golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$. -/
@[expose] noncomputable def goldenRatio : ℝ := (1 + √5) / 2
theorem goldenRatio_def : goldenRatio = (1 + √5) / 2 := rfl
/-- Defining quadratic identity $\varphi^2 = \varphi + 1$ for `goldenRatio`. -/
theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  rw [goldenRatio_def]; have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [h5]; ring
/-- Normalization identity $1 + \varphi^2 = \sqrt{5}\,\varphi$ for `goldenRatio`. -/
theorem one_add_goldenRatio_sq : 1 + goldenRatio ^ 2 = √5 * goldenRatio := by
  rw [goldenRatio_sq, goldenRatio_def]; have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [h5]; ring

private noncomputable def icosahedralRaw : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![![0, 0, 1, -1, goldenRatio, -goldenRatio],
              ![1, -1, goldenRatio, goldenRatio, 0, 0],
              ![goldenRatio, goldenRatio, 0, 0, 1, 1]]
private noncomputable def icosahedralEntry (a : Fin 3) (j : Fin 6) : ℝ :=
  if a = 0 then
    if j = 2 then 1 else if j = 3 then -1 else if j = 4 then goldenRatio
    else if j = 5 then -goldenRatio else 0
  else if a = 1 then
    if j = 0 then 1 else if j = 1 then -1 else if j = 2 ∨ j = 3 then goldenRatio else 0
  else if j = 0 ∨ j = 1 then goldenRatio else if j = 4 ∨ j = 5 then 1 else 0
private lemma icosahedralRaw_apply (a : Fin 3) (j : Fin 6) :
    icosahedralRaw a j = icosahedralEntry a j := by
  fin_cases a <;> fin_cases j <;> simp [icosahedralRaw, icosahedralEntry]
private def icosahedralSign (i j : Fin 6) : ℝ :=
  if (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ (j = 1 ∨ j = 5)) ∨ (i = 3 ∧ (j = 1 ∨ j = 4)) ∨
      (i = 4 ∧ (j = 3 ∨ j = 5)) ∨ (i = 5 ∧ (j = 2 ∨ j = 4)) then -1 else 1

/-- The $3 \times 6$ icosahedral frame matrix in $\mathbb{R}^3$ built from the six vertex-pair
diagonals of a regular icosahedron. -/
@[expose] noncomputable def icosahedralMatrix : Matrix (Fin 3) (Fin 6) ℝ :=
  (1 / √(1 + goldenRatio ^ 2)) •
    Matrix.of ![![0, 0, 1, -1, goldenRatio, -goldenRatio],
                ![1, -1, goldenRatio, goldenRatio, 0, 0],
                ![goldenRatio, goldenRatio, 0, 0, 1, 1]]
theorem icosahedralMatrix_def : icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) •
    Matrix.of ![![0, 0, 1, -1, goldenRatio, -goldenRatio],
                ![1, -1, goldenRatio, goldenRatio, 0, 0],
                ![goldenRatio, goldenRatio, 0, 0, 1, 1]] := rfl
private lemma goldenRatio_pos : 0 < goldenRatio := by rw [goldenRatio_def]; positivity

private lemma transpose_mul_icosahedralRaw (i j : Fin 6) :
    (icosahedralRawᵀ * icosahedralRaw) i j =
      if i = j then 1 + goldenRatio ^ 2 else icosahedralSign i j * goldenRatio := by
  have hφ2 := goldenRatio_sq
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply, icosahedralRaw_apply]
  fin_cases i <;> fin_cases j <;> dsimp [icosahedralEntry, icosahedralSign] <;>
    ring_nf <;> linarith [hφ2]

private lemma transpose_mul_icosahedralMatrix_apply (i j : Fin 6) :
    (icosahedralMatrixᵀ * icosahedralMatrix) i j =
      if i = j then 1 else icosahedralSign i j * (1 / √5) := by
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ_pos : 0 < goldenRatio := goldenRatio_pos
  have heq : icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw := rfl
  rw [heq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_one_div,
    ← sq, hsq, Matrix.smul_apply, smul_eq_mul, transpose_mul_icosahedralRaw]
  split_ifs with hij
  · exact one_div_mul_cancel h1p_pos.ne'
  · rw [one_add_goldenRatio_sq]; field_simp [h5_pos.ne', hφ_pos.ne']

/-- Explicit $6 \times 6$ Gram matrix of `icosahedralMatrix` with off-diagonal entries
$\pm 1 / \sqrt{5}$. -/
theorem transpose_mul_icosahedralMatrix :
    icosahedralMatrixᵀ * icosahedralMatrix =
      Matrix.of ![![1, 1 / √5, 1 / √5, 1 / √5, 1 / √5, 1 / √5],
                  ![1 / √5, 1, -(1 / √5), -(1 / √5), 1 / √5, 1 / √5],
                  ![1 / √5, -(1 / √5), 1, 1 / √5, 1 / √5, -(1 / √5)],
                  ![1 / √5, -(1 / √5), 1 / √5, 1, -(1 / √5), 1 / √5],
                  ![1 / √5, 1 / √5, 1 / √5, -(1 / √5), 1, -(1 / √5)],
                  ![1 / √5, 1 / √5, -(1 / √5), 1 / √5, -(1 / √5), 1]] := by
  ext i j; rw [transpose_mul_icosahedralMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [icosahedralSign]

/-- `icosahedralMatrix` is a unit-norm ETF in $\mathbb{R}^3$ with coherence
$\alpha = 1 / \sqrt{5}$. -/
theorem isUnitETF_icosahedralMatrix : IsUnitETF icosahedralMatrix (1 / √5) := by
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  have hraw_tight : icosahedralRaw * icosahedralRawᵀ =
      (2 * (1 + goldenRatio ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply, smul_eq_mul]
    simp only [transpose_apply, icosahedralRaw_apply]
    fin_cases a <;> fin_cases b <;> dsimp [icosahedralEntry, Matrix.one_apply] <;> ring
  have h5_nn : (0 : ℝ) ≤ 1 / √5 := by positivity
  refine ⟨by decide, by decide, ⟨by norm_num, ?_⟩, zero_lt_one, h5_nn, fun j ↦ ?_,
    fun j k hjk ↦ ?_⟩
  · rw [conjTranspose_eq_transpose_of_trivial,
      show icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw from rfl,
      transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_one_div, ← sq,
      hsq, hraw_tight, smul_smul]
    congr 1; field_simp [h1p_pos.ne']; norm_num
  · rw [← real_inner_self_eq_norm_sq, inner_frameCol_eq_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul_icosahedralMatrix_apply]; simp
  · rw [Real.norm_eq_abs, inner_frameCol_eq_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul_icosahedralMatrix_apply]
    simp only [hjk, ↓reduceIte, abs_mul, abs_of_nonneg h5_nn]
    have hsign : |icosahedralSign j k| = 1 := by
      fin_cases j <;> fin_cases k <;> simp [icosahedralSign]
    rw [hsign, one_mul]

/-- Exact $6 \times 16$ integer $\pm 1$ matrix whose scaled columns yield $16$ equiangular lines in
$\mathbb{R}^6$. -/
@[expose] def sixteenLinesIntMatrix : Matrix (Fin 6) (Fin 16) ℤ := Matrix.of
  ![![1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1],
    ![1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1],
    ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1],
    ![1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1],
    ![1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1]]
theorem sixteenLinesIntMatrix_def : sixteenLinesIntMatrix = Matrix.of
    ![![1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1],
      ![1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1],
      ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1],
      ![1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1],
      ![1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1]] := rfl
/-- The $6 \times 16$ unit-column matrix of $16$ equiangular lines in $\mathbb{R}^6$. -/
@[expose] noncomputable def sixteenLinesMatrix : Matrix (Fin 6) (Fin 16) ℝ :=
  (1 / √6 : ℝ) • sixteenLinesIntMatrix.map Int.cast
theorem sixteenLinesMatrix_def :
    sixteenLinesMatrix = (1 / √6 : ℝ) • sixteenLinesIntMatrix.map Int.cast := rfl

/-- `sixteenLinesMatrix` is a unit-norm ETF in $\mathbb{R}^6$ with coherence $\alpha = 1 / 3$. -/
theorem isUnitETF_sixteenLinesMatrix : IsUnitETF sixteenLinesMatrix (1 / 3) := by
  have hoff : ∀ j k : Fin 16, j ≠ k →
      ((sixteenLinesIntMatrixᵀ * sixteenLinesIntMatrix) j k) ^ 2 = ((2 : ℕ) ^ 2 : ℤ) := by
    intro j; fin_cases j <;> decide
  have heq : (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by norm_num
  rw [sixteenLinesMatrix_def, show (√6 : ℝ) = √((6 : ℕ) : ℝ) by norm_num, heq]
  exact isUnitETF_of_intMatrix (by decide) (by decide) sixteenLinesIntMatrix
    (by decide) (by decide) hoff

/-- Every column of `sixteenLinesMatrix` is a robust eigenvector of
`etfAllOnesTensor d sixteenLinesMatrix` for all even $d \ge 4$. -/
theorem isRobustEigenvector_sixteenLinesMatrix_of_even {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    (j : Fin 16) :
    IsRobustEigenvector (etfAllOnesTensor d sixteenLinesMatrix)
      (sixteenLinesMatrix.frameCol j) := by
  refine isRobustEigenvector_etfAllOnesTensor_of_bound heven (by omega)
    isUnitETF_sixteenLinesMatrix ?_ j
  let m : ℕ := d - 2
  have hlt := mul_add_one_lt_three_mul_pow (c := 8) (by decide) (m := m) (by omega)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos (by norm_num) m
  have hnum_lt : ((16 : ℝ) / (6 : ℝ)) * (1 / 3 : ℝ) ^ m * ((d : ℝ) - 1) < 1 := by
    rw [div_pow, one_pow, show (d : ℝ) - 1 = (m : ℝ) + 1 by
      rw [show d = m + 2 by omega]; push_cast; ring,
      show ((16 : ℝ) / 6) * (1 / (3 : ℝ) ^ m) * ((m : ℝ) + 1) =
        ((8 : ℝ) * ((m : ℝ) + 1)) / (3 * (3 : ℝ) ^ m) by field_simp [hpow_pos.ne']; ring]
    exact (div_lt_one (by positivity)).mpr hlt
  have hden_ge : 1 ≤ 1 + (1 / 3 : ℝ) ^ m * (((16 : ℝ) / (6 : ℝ)) - 1) :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num) m) (by norm_num))
  exact (div_lt_one (zero_lt_one.trans_le hden_ge)).mpr (hnum_lt.trans_le hden_ge)
end ConcreteETFs

section IcosahedralTensor
private lemma two_mul_add_one_lt_sqrt_five_pow {m : ℕ} (hm : 3 ≤ m) :
    2 * ((m : ℝ) + 1) < √(5 : ℝ) ^ m := by
  have hsq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_lt_sq5 : (2 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    have h10 : (10 : ℝ) < 5 * √5 := by nlinarith
    push_cast; rw [pow_succ, hsq5]; linarith
  | succ k ih =>
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hstep : 2 * (((k + 1 + 3 : ℕ) : ℝ) + 1) ≤ 2 * (2 * (((k + 3 : ℕ) : ℝ) + 1)) := by
      push_cast; linarith
    have hpos : 0 < 2 * (((k + 3 : ℕ) : ℝ) + 1) := by positivity
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
    exact hstep.trans_lt ((mul_lt_mul_of_pos_right h2_lt_sq5 hpos).trans
      (mul_lt_mul_of_pos_left ih (by positivity)))

/-- For every order $d \ge 5$, the icosahedral spectral-radius ratio
$\frac{2 (d - 1) (1 / \sqrt{5})^{d - 2}}{1 + (1 / \sqrt{5})^{d - 2}}$ is strictly less than $1$. -/
theorem icosahedralBound_lt_one {d : ℕ} (hd : 5 ≤ d) :
    (2 * ((d : ℝ) - 1) * (1 / √5) ^ (d - 2)) / (1 + (1 / √5) ^ (d - 2)) < 1 := by
  let m : ℕ := d - 2
  have hpow_pos : (0 : ℝ) < √(5 : ℝ) ^ m := pow_pos (Real.sqrt_pos.mpr (by norm_num)) m
  have hlt := two_mul_add_one_lt_sqrt_five_pow (m := m) (by omega)
  have hnum_lt : 2 * ((d : ℝ) - 1) * (1 / √5) ^ m < 1 := by
    rw [div_pow, one_pow, show (d : ℝ) - 1 = (m : ℝ) + 1 by
      rw [show d = m + 2 by omega]; push_cast; ring, mul_one_div]
    exact (div_lt_one hpow_pos).mpr hlt
  have hden_gt : 1 < 1 + (1 / √5 : ℝ) ^ m := lt_add_of_pos_right 1 (pow_pos (by positivity) m)
  exact (div_lt_one (zero_lt_one.trans hden_gt)).mpr (hnum_lt.trans hden_gt)

/-- Every column of `icosahedralMatrix` is a robust eigenvector of
`etfAllOnesTensor d icosahedralMatrix` for all even $d \ge 6$. -/
theorem isRobustEigenvector_icosahedralMatrix_of_even {d : ℕ} (heven : Even d) (hd : 6 ≤ d)
    (j : Fin 6) :
    IsRobustEigenvector (etfAllOnesTensor d icosahedralMatrix) (icosahedralMatrix.frameCol j) := by
  refine isRobustEigenvector_etfAllOnesTensor_of_bound heven (by omega)
    isUnitETF_icosahedralMatrix ?_ j
  have hbd := icosahedralBound_lt_one (by omega : 5 ≤ d)
  convert hbd using 2 <;> ring

private lemma sum_frameCol_icosahedralMatrix :
    ∑ i : Fin 6, icosahedralMatrix.frameCol i =
      (2 * goldenRatio) • icosahedralMatrix.frameCol 0 := by
  have hraw (a : Fin 3) :
      ∑ i : Fin 6, icosahedralRaw a i = 2 * goldenRatio * icosahedralRaw a 0 := by
    rw [Fin.sum_univ_six]; simp only [icosahedralRaw_apply]
    fin_cases a <;> dsimp [icosahedralEntry] <;> ring_nf; linarith [goldenRatio_sq]
  have heq : icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw := rfl
  ext a; rw [WithLp.ofLp_sum, Finset.sum_apply, heq]
  simp only [PiLp.smul_apply, frameCol_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    hraw]; ring

private lemma inner_frameCol_icosahedralMatrix_zero {i : Fin 6} (hi : i ≠ 0) :
    ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol 0⟫_ℝ = 1 / √5 := by
  rw [inner_frameCol_eq_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_mul_icosahedralMatrix_apply]
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [icosahedralSign]

/-- For odd $d$, none of the columns `icosahedralMatrix.frameCol j` with $j \ne 0$ is an
eigenvector of `etfAllOnesTensor d icosahedralMatrix`. -/
theorem not_isEuclidEigenvector_icosahedralMatrix_of_odd {d : ℕ} (hodd : Odd d) {j : Fin 6}
    (hj : j ≠ 0) :
    ¬ IsEuclidEigenvector (etfAllOnesTensor d icosahedralMatrix)
      (icosahedralMatrix.frameCol j) := by
  rintro ⟨mu, _, hec⟩; obtain ⟨k, hk⟩ := hodd; have hd1 : 1 ≤ d := by omega
  have hetf := isUnitETF_icosahedralMatrix
  have hj_norm := hetf.isUnitEquiangularSet.norm_frameCol_eq_one j
  have h0_norm := hetf.isUnitEquiangularSet.norm_frameCol_eq_one 0
  let α : ℝ := 1 / √5; have hα_pos : 0 < α := by positivity
  have hoff_pow (i : Fin 6) (hi : i ≠ j) :
      ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol j⟫_ℝ ^ (d - 1) = α ^ (d - 1) := by
    rw [show d - 1 = 2 * k by omega, pow_mul, pow_mul, ← sq_abs,
      hetf.isUnitEquiangularSet.abs_inner_frameCol_of_ne hi]
  rw [etfAllOnesTensor_def, euclidVecContract_symmDecompTensor hd1,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
    hj_norm, one_pow, one_pow, one_mul, one_smul] at hec
  have herase : (∑ i ∈ Finset.univ.erase j,
      (1 * ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol j⟫_ℝ ^ (d - 1)) •
        icosahedralMatrix.frameCol i) =
      α ^ (d - 1) • ((2 * goldenRatio) • icosahedralMatrix.frameCol 0 -
        icosahedralMatrix.frameCol j) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [one_mul, hoff_pow i (Finset.ne_of_mem_erase hi)], ← Finset.smul_sum,
      eq_sub_of_add_eq' ((Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).trans
        sum_frameCol_icosahedralMatrix)]
  rw [herase, smul_sub, smul_smul] at hec
  let c : ℝ := α ^ (d - 1) * (2 * goldenRatio)
  have hc_pos : 0 < c := mul_pos (pow_pos hα_pos _) (mul_pos two_pos goldenRatio_pos)
  have hcol : c • icosahedralMatrix.frameCol 0 =
      (mu - 1 + α ^ (d - 1)) • icosahedralMatrix.frameCol j := by
    ext a; have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w a) hec
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at ha ⊢; linarith
  have hnorm_eq : c = |mu - 1 + α ^ (d - 1)| := by
    have hn := congrArg norm hcol
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc_pos,
      h0_norm, hj_norm, mul_one, mul_one] at hn
  have hinner_eq : c * α = (mu - 1 + α ^ (d - 1)) := by
    have hin := congrArg (⟪·, icosahedralMatrix.frameCol j⟫_ℝ) hcol
    rwa [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm, inner_frameCol_icosahedralMatrix_zero hj,
      real_inner_self_eq_norm_sq, hj_norm, one_pow, mul_one] at hin
  have habs : c * α = c :=
    (abs_of_pos (mul_pos hc_pos hα_pos)).symm.trans (hinner_eq ▸ hnorm_eq.symm)
  have hα_eq_one : α = 1 := mul_left_cancel₀ hc_pos.ne' (habs.trans (mul_one c).symm)
  have hsq : α ^ 2 = 1 / 5 := by dsimp [α]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hα_eq_one] at hsq; norm_num at hsq

/-- For all $d \ge 2$ (both even and odd), the first column `icosahedralMatrix.frameCol 0` is an
eigenvector of `etfAllOnesTensor d icosahedralMatrix` with eigenvalue
$1 + (1 / \sqrt{5})^{d - 2}$. -/
theorem isEuclidEigenpair_icosahedralMatrix_zero {d : ℕ} (hd : 2 ≤ d) :
    IsEuclidEigenpair (etfAllOnesTensor d icosahedralMatrix)
      (1 + (1 / √5) ^ (d - 2)) (icosahedralMatrix.frameCol 0) := by
  have hetf := isUnitETF_icosahedralMatrix
  have h0_norm := hetf.isUnitEquiangularSet.norm_frameCol_eq_one 0
  refine ⟨norm_ne_zero_iff.mp (by rw [h0_norm]; exact one_ne_zero), ?_⟩
  rw [etfAllOnesTensor_def, euclidVecContract_symmDecompTensor (by omega : 1 ≤ d),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), real_inner_self_eq_norm_sq,
    h0_norm, one_pow, one_pow, one_mul, one_smul]
  have herase_sum : ∑ i ∈ Finset.univ.erase (0 : Fin 6), icosahedralMatrix.frameCol i =
      √(5 : ℝ) • icosahedralMatrix.frameCol 0 := by
    rw [eq_sub_of_add_eq' ((Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).trans
      sum_frameCol_icosahedralMatrix),
      show (2 * goldenRatio) • icosahedralMatrix.frameCol 0 - icosahedralMatrix.frameCol 0 =
        (2 * goldenRatio - 1) • icosahedralMatrix.frameCol 0 by rw [sub_smul, one_smul],
      show 2 * goldenRatio - 1 = √5 by rw [goldenRatio_def]; ring]
  have herase : (∑ i ∈ Finset.univ.erase (0 : Fin 6),
      (1 * ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol 0⟫_ℝ ^ (d - 1)) •
        icosahedralMatrix.frameCol i) =
      ((1 / √5 : ℝ) ^ (d - 2)) • icosahedralMatrix.frameCol 0 := by
    have hcongr : (∑ i ∈ Finset.univ.erase (0 : Fin 6),
        (1 * ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol 0⟫_ℝ ^ (d - 1)) •
          icosahedralMatrix.frameCol i) =
        (1 / √5 : ℝ) ^ (d - 1) •
          ∑ i ∈ Finset.univ.erase (0 : Fin 6), icosahedralMatrix.frameCol i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [one_mul, inner_frameCol_icosahedralMatrix_zero (Finset.ne_of_mem_erase hi)]
    have h5_ne : (√(5 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hcongr, herase_sum, smul_smul, show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_assoc,
      one_div_mul_cancel h5_ne, mul_one]
  rw [herase, add_smul, one_smul]

/-- For all $d \ge 5$ (regardless of parity of $d$), `icosahedralMatrix.frameCol 0` is a robust
eigenvector of `etfAllOnesTensor d icosahedralMatrix`. -/
theorem isRobustEigenvector_icosahedralMatrix_zero {d : ℕ} (hd : 5 ≤ d) :
    IsRobustEigenvector (etfAllOnesTensor d icosahedralMatrix)
      (icosahedralMatrix.frameCol 0) := by
  have hetf := isUnitETF_icosahedralMatrix
  have heig := isEuclidEigenpair_icosahedralMatrix_zero (by omega : 2 ≤ d)
  let α : ℝ := 1 / √5
  have hmu_pos : 0 < 1 + α ^ (d - 2) := add_pos_of_pos_of_nonneg zero_lt_one
    (pow_nonneg (by positivity) _)
  rw [etfAllOnesTensor_def] at heig ⊢
  have hjac := realSpectralRadius_jacobianMatrix_symmDecompTensor_le_opNorm (by omega : 2 ≤ d)
    (fun _ ↦ 1) hetf.isUnitEquiangularSet.norm_frameCol_eq_one 0 heig hmu_pos.ne'
  have hop_le : ‖∑ i ∈ Finset.univ.erase (0 : Fin 6),
      ((1 : ℝ) * ⟪icosahedralMatrix.frameCol i, icosahedralMatrix.frameCol 0⟫_ℝ ^ (d - 2)) •
        vecMulVec (icosahedralMatrix.frameCol i).ofLp (icosahedralMatrix.frameCol i).ofLp‖ ≤
      α ^ (d - 2) * 2 := by
    have hnorm2 : ‖icosahedralMatrix * icosahedralMatrixᵀ‖ = 2 := by
      rw [hetf.l2_opNorm_mul_transpose]; norm_num
    rw [← hnorm2]
    refine l2_opNorm_sum_smul_vecMulVec_le icosahedralMatrix _ _ (pow_nonneg (by positivity) _)
      fun i hi ↦ ?_
    rw [one_mul, inner_frameCol_icosahedralMatrix_zero (Finset.ne_of_mem_erase hi),
      abs_of_nonneg (pow_nonneg (by positivity) _)]
  have hd_nn : 0 ≤ ((d : ℝ) - 1) / |1 + α ^ (d - 2)| :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))) (abs_nonneg _)
  refine isRobustEigenvector_of_realSpectralRadius_lt_one
    (hetf.isUnitEquiangularSet.norm_frameCol_eq_one 0) heig hmu_pos
    ((hjac.trans (mul_le_mul_of_nonneg_left hop_le hd_nn)).trans_lt ?_)
  rw [abs_of_pos hmu_pos, show (((d : ℝ) - 1) / (1 + α ^ (d - 2))) * (α ^ (d - 2) * 2) =
    (2 * ((d : ℝ) - 1) * α ^ (d - 2)) / (1 + α ^ (d - 2)) by ring]
  exact icosahedralBound_lt_one hd
end IcosahedralTensor

section NonETFEquiangularSet
/-- Six unit vectors in $\mathbb{R}^4$ with pairwise inner products $\pm 1 / 3$ forming an
equiangular set that is not an equiangular tight frame. -/
@[expose] noncomputable def nonETFEquiangularMatrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of ![![1, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3],
              ![0, 2 * √2 / 3, -√2 / 3, -√2 / 3, -√2 / 3, -√2 / 3],
              ![0, 0, √6 / 3, 0, -√6 / 3, 0],
              ![0, 0, 0, √6 / 3, 0, -√6 / 3]]
theorem nonETFEquiangularMatrix_def : nonETFEquiangularMatrix =
    Matrix.of ![![1, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3],
                ![0, 2 * √2 / 3, -√2 / 3, -√2 / 3, -√2 / 3, -√2 / 3],
                ![0, 0, √6 / 3, 0, -√6 / 3, 0],
                ![0, 0, 0, √6 / 3, 0, -√6 / 3]] := rfl

private noncomputable def nonETFRowScale (c : Fin 4) : ℝ :=
  if c = 0 then 1 / 3 else if c = 1 then √2 / 3 else √6 / 3
private lemma nonETFRowScale_pos (c : Fin 4) : 0 < nonETFRowScale c := by
  fin_cases c <;> dsimp [nonETFRowScale] <;> positivity
private def nonETFInt (c : Fin 4) (j : Fin 6) : ℝ :=
  if c = 0 then (if j = 0 then 3 else 1)
  else if c = 1 then (if j = 0 then 0 else if j = 1 then 2 else -1)
  else if c = 2 then (if j = 2 then 1 else if j = 4 then -1 else 0)
  else (if j = 3 then 1 else if j = 5 then -1 else 0)
private lemma nonETFEquiangularMatrix_apply (c : Fin 4) (j : Fin 6) :
    nonETFEquiangularMatrix c j = nonETFRowScale c * nonETFInt c j := by
  have h11 : (√(2 : ℝ) / 3) * 2 = 2 * √2 / 3 := by ring
  fin_cases c <;> fin_cases j <;> dsimp [nonETFRowScale, nonETFInt] <;>
    simp [nonETFEquiangularMatrix, neg_div, h11]
private def nonETFSign (i j : Fin 6) : ℝ :=
  if i = 0 ∨ j = 0 ∨ i = j then 1
  else if i = 1 ∨ j = 1 then -1
  else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) then -1
  else 1
private lemma nonETFSign_pow_even {m : ℕ} (hm : Even m) (i j : Fin 6) :
    nonETFSign i j ^ m = 1 := by
  fin_cases i <;> fin_cases j <;> dsimp [nonETFSign] <;> simp [hm.neg_one_pow]
private lemma nonETFSign_pow_odd {m : ℕ} (hm : Odd m) (i j : Fin 6) :
    nonETFSign i j ^ m = nonETFSign i j := by
  fin_cases i <;> fin_cases j <;> dsimp [nonETFSign] <;> simp [hm.neg_one_pow]

private lemma inner_frameCol_nonETFEquiangularMatrix (i j : Fin 6) :
    ⟪nonETFEquiangularMatrix.frameCol i, nonETFEquiangularMatrix.frameCol j⟫_ℝ =
      if i = j then 1 else nonETFSign i j * (1 / 3) := by
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, frameCol_apply, nonETFEquiangularMatrix_apply]
  fin_cases i <;> fin_cases j <;> dsimp [nonETFRowScale, nonETFInt, nonETFSign] <;>
    ring_nf <;> linarith [hsq2, hsq6]

private lemma nonETF_contract_int_coord {d : ℕ} (hd : 1 ≤ d) (lam : Fin 6 → ℝ) (j : Fin 6)
    {mu : ℝ}
    (hec : euclidVecContract (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol)
      (nonETFEquiangularMatrix.frameCol j) = mu • nonETFEquiangularMatrix.frameCol j)
    (c : Fin 4) :
    (∑ i : Fin 6, lam i *
      (if i = j then (1 : ℝ) else nonETFSign i j ^ (d - 1) * (1 / 3 : ℝ) ^ (d - 1)) *
        nonETFInt c i) = mu * nonETFInt c j := by
  have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u c)
    ((euclidVecContract_symmDecompTensor hd lam nonETFEquiangularMatrix.frameCol
      (nonETFEquiangularMatrix.frameCol j)).symm.trans hec)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, frameCol_apply, smul_eq_mul,
    inner_frameCol_nonETFEquiangularMatrix, nonETFEquiangularMatrix_apply] at hc
  have hlhs : (∑ i : Fin 6, (lam i *
      (if i = j then (1 : ℝ) else nonETFSign i j * (1 / 3)) ^ (d - 1)) *
        (nonETFRowScale c * nonETFInt c i)) =
      nonETFRowScale c * ∑ i : Fin 6, lam i *
        (if i = j then (1 : ℝ) else nonETFSign i j ^ (d - 1) * (1 / 3 : ℝ) ^ (d - 1)) *
          nonETFInt c i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [one_pow]; ring
    · rw [mul_pow]; ring
  rw [hlhs, show mu * (nonETFRowScale c * nonETFInt c j) =
    nonETFRowScale c * (mu * nonETFInt c j) by ring] at hc
  exact mul_left_cancel₀ (nonETFRowScale_pos c).ne' hc

/-- `nonETFEquiangularMatrix` is a unit-norm equiangular set of $6$ vectors in $\mathbb{R}^4$ with
common off-diagonal inner-product modulus $1 / 3$. -/
theorem isUnitEquiangularSet_nonETFEquiangularMatrix :
    IsUnitEquiangularSet nonETFEquiangularMatrix (1 / 3) := by
  refine ⟨by decide, zero_lt_one, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, inner_frameCol_nonETFEquiangularMatrix]; simp
  · rw [Real.norm_eq_abs, inner_frameCol_nonETFEquiangularMatrix]
    simp only [hjk, ↓reduceIte, abs_mul, show |(1 / 3 : ℝ)| = 1 / 3 by norm_num]
    have hsign : |nonETFSign j k| = 1 := by fin_cases j <;> fin_cases k <;> simp [nonETFSign]
    rw [hsign, one_mul]

/-- `nonETFEquiangularMatrix` is not an equiangular tight frame for any parameters `A`, `b`, `a`. -/
theorem not_isETF_nonETFEquiangularMatrix (A b a : ℝ) :
    ¬ nonETFEquiangularMatrix.IsETF A b a := by
  rintro ⟨⟨_, htight⟩, _⟩
  rw [conjTranspose_eq_transpose_of_trivial] at htight
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 1) htight
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1), smul_zero] at h01
  simp only [transpose_apply, nonETFEquiangularMatrix_apply] at h01
  dsimp [nonETFRowScale, nonETFInt] at h01
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- The signed sum of the columns $i \ne 0$ of `nonETFEquiangularMatrix` weighted by
`equiangularSign` is not a scalar multiple of `nonETFEquiangularMatrix.frameCol 0`. -/
theorem not_exists_smul_sum_equiangularSign_nonETFEquiangularMatrix :
    ¬ ∃ C : ℝ, ∑ i ∈ Finset.univ.erase (0 : Fin 6),
        equiangularSign nonETFEquiangularMatrix i 0 • nonETFEquiangularMatrix.frameCol i =
      C • nonETFEquiangularMatrix.frameCol 0 := by
  rintro ⟨C, hC⟩
  have hsign (i : Fin 6) (hi : i ≠ 0) : equiangularSign nonETFEquiangularMatrix i 0 = 1 := by
    rw [equiangularSign_def, inner_frameCol_nonETFEquiangularMatrix]
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [nonETFSign]
  have hcoord1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) hC
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_congr rfl fun i hi ↦ by
    rw [PiLp.smul_apply, hsign i (Finset.ne_of_mem_erase hi), one_smul]] at hcoord1
  have huniv : ∑ i : Fin 6, (nonETFEquiangularMatrix.frameCol i) 1 = -2 * √2 / 3 := by
    rw [Fin.sum_univ_six]; simp only [frameCol_apply, nonETFEquiangularMatrix_apply]
    dsimp [nonETFRowScale, nonETFInt]; ring
  have herase : ∑ i ∈ Finset.univ.erase (0 : Fin 6), (nonETFEquiangularMatrix.frameCol i) 1 =
      -2 * √2 / 3 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun i : Fin 6 ↦ (nonETFEquiangularMatrix.frameCol i) 1) (Finset.mem_univ 0)
    rw [huniv, show (nonETFEquiangularMatrix.frameCol 0) 1 = 0 by simp [nonETFEquiangularMatrix],
      zero_add] at hadd
    exact hadd
  rw [herase, PiLp.smul_apply,
    show (nonETFEquiangularMatrix.frameCol 0) 1 = 0 by simp [nonETFEquiangularMatrix],
    smul_zero] at hcoord1
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- For all $d \ge 2$, none of the six columns of `nonETFEquiangularMatrix` is an eigenvector of
the all-ones tensor `etfAllOnesTensor d nonETFEquiangularMatrix`. -/
theorem not_isEuclidEigenvector_etfAllOnesTensor_nonETFEquiangularMatrix {d : ℕ} (hd : 2 ≤ d)
    (j : Fin 6) :
    ¬ IsEuclidEigenvector (etfAllOnesTensor d nonETFEquiangularMatrix)
      (nonETFEquiangularMatrix.frameCol j) := by
  rintro ⟨mu, _, hec⟩
  have hcoord := nonETF_contract_int_coord (by omega : 1 ≤ d) (fun _ ↦ 1) j hec
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (d - 1) := pow_pos (by norm_num) (d - 1)
  rcases Nat.even_or_odd (d - 1) with hev1 | hodd1
  · have h0 := hcoord 0; have h1 := hcoord 1
    simp only [nonETFSign_pow_even hev1, one_mul, Fin.sum_univ_six] at h0 h1
    fin_cases j <;> dsimp [nonETFInt] at h0 h1 <;> linarith
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
    simp only [nonETFSign_pow_odd hodd1, one_mul, Fin.sum_univ_six] at h0 h1 h2 h3
    fin_cases j <;> dsimp [nonETFInt, nonETFSign] at h0 h1 h2 h3 <;> linarith

/-- Explicit two-parameter characterization of the right kernel of `nonETFEquiangularMatrix`. -/
theorem mulVec_nonETFEquiangularMatrix_eq_zero_iff (lam : Fin 6 → ℝ) :
    nonETFEquiangularMatrix *ᵥ lam = 0 ↔
      ∃ a b : ℝ, lam = ![-(a + b), a + b, a, b, a, b] := by
  have hrow (c : Fin 4) (v : Fin 6 → ℝ) :
      (nonETFEquiangularMatrix *ᵥ v) c = nonETFRowScale c * ∑ i : Fin 6, nonETFInt c i * v i := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [nonETFEquiangularMatrix_apply]; ring
  constructor
  · intro hker
    have hr (c : Fin 4) : ∑ i : Fin 6, nonETFInt c i * lam i = 0 :=
      mul_left_cancel₀ (nonETFRowScale_pos c).ne'
        ((hrow c lam).symm.trans ((congrFun hker c).trans (mul_zero _).symm))
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    rw [Fin.sum_univ_six] at h0 h1 h2 h3; dsimp [nonETFInt] at h0 h1 h2 h3
    refine ⟨lam 2, lam 3, ?_⟩; ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩
    let w : Fin 6 → ℝ := fun i ↦
      if i = 0 then -(a + b) else if i = 1 then a + b else if i = 2 ∨ i = 4 then a else b
    have hw (i : Fin 6) : (![-(a + b), a + b, a, b, a, b] : Fin 6 → ℝ) i = w i := by
      fin_cases i <;> simp [w]
    ext c; rw [hrow, Pi.zero_apply, Fin.sum_univ_six]; simp only [hw]
    fin_cases c <;> dsimp [w, nonETFInt] <;> ring

/-- When $d$ is odd and `nonETFEquiangularMatrix *ᵥ lam = 0`, every column
`nonETFEquiangularMatrix.frameCol j` is an eigenvector of
`symmDecompTensor d lam nonETFEquiangularMatrix.frameCol` with eigenvalue
`lam j * (1 - (1 / 3) ^ (d - 1))`. -/
theorem isEuclidEigenpair_nonETFEquiangularMatrix_of_odd {d : ℕ} (hodd : Odd d)
    {lam : Fin 6 → ℝ} (hker : nonETFEquiangularMatrix *ᵥ lam = 0) (j : Fin 6) :
    IsEuclidEigenpair (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol)
      (lam j * (1 - (1 / 3 : ℝ) ^ (d - 1))) (nonETFEquiangularMatrix.frameCol j) :=
  isEuclidEigenpair_of_odd_of_mulVec_eq_zero hodd
    isUnitEquiangularSet_nonETFEquiangularMatrix.2 hker j

/-- When $d \ge 2$ is even and `nonETFEquiangularMatrix *ᵥ lam = 0`, the first column
`nonETFEquiangularMatrix.frameCol 0` is an eigenvector of
`symmDecompTensor d lam nonETFEquiangularMatrix.frameCol` with eigenvalue
`lam 0 * (1 - (1 / 3) ^ (d - 1))`. -/
theorem isEuclidEigenpair_nonETFEquiangularMatrix_zero_of_even {d : ℕ} (heven : Even d)
    (hd : 2 ≤ d) {lam : Fin 6 → ℝ} (hker : nonETFEquiangularMatrix *ᵥ lam = 0) :
    IsEuclidEigenpair (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol)
      (lam 0 * (1 - (1 / 3 : ℝ) ^ (d - 1))) (nonETFEquiangularMatrix.frameCol 0) := by
  obtain ⟨m, rfl⟩ := heven
  have hodd_pow (i : Fin 6) :
      equiangularSign nonETFEquiangularMatrix i 0 ^ (m + m - 1) =
        equiangularSign nonETFEquiangularMatrix i 0 := by
    rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, equiangularSign_sq,
      one_pow, one_mul]
  have hsign (i : Fin 6) (hi : i ≠ 0) : equiangularSign nonETFEquiangularMatrix i 0 = 1 := by
    rw [equiangularSign_def, inner_frameCol_nonETFEquiangularMatrix]
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [nonETFSign]
  have hupd : Function.update
      (fun i : Fin 6 ↦ lam i * equiangularSign nonETFEquiangularMatrix i 0 ^ (m + m - 1)) 0
      (lam 0) = lam := by
    ext i; by_cases hi : i = 0
    · subst hi; simp
    · rw [Function.update_of_ne hi, hodd_pow i, hsign i hi, mul_one]
  have heig := isEuclidEigenpair_of_mulVec_update_eq_zero (by omega : 1 ≤ m + m)
    isUnitEquiangularSet_nonETFEquiangularMatrix.2 lam 0 (mu := lam 0) (by rwa [hupd])
  rwa [show lam 0 - (1 / 3 : ℝ) ^ (m + m - 1) * lam 0 =
    lam 0 * (1 - (1 / 3 : ℝ) ^ (m + m - 1)) by ring] at heig

private lemma even_eigenpair_nonETFEquiangularMatrix_forces_zero {d : ℕ} (heven : Even d)
    (hd : 2 ≤ d) {lam : Fin 6 → ℝ} (hker : nonETFEquiangularMatrix *ᵥ lam = 0) {j : Fin 6}
    (hj : j ≠ 0) {mu : ℝ}
    (heig : IsEuclidEigenpair (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol)
      mu (nonETFEquiangularMatrix.frameCol j)) :
    lam 0 = 0 ∧ mu = 0 := by
  obtain ⟨a, b, rfl⟩ := (mulVec_nonETFEquiangularMatrix_eq_zero_iff lam).mp hker
  obtain ⟨k, rfl⟩ := heven
  have hodd1 : Odd (k + k - 1) := ⟨k - 1, by omega⟩
  let β : ℝ := (1 / 3 : ℝ) ^ (k + k - 1)
  have hβ_pos : 0 < β := pow_pos (by norm_num) _
  let w : Fin 6 → ℝ := fun i ↦
    if i = 0 then -(a + b) else if i = 1 then a + b else if i = 2 ∨ i = 4 then a else b
  have hw_eq : (![-(a + b), a + b, a, b, a, b] : Fin 6 → ℝ) = w := by
    ext i; fin_cases i <;> simp [w]
  rw [hw_eq] at heig
  have hcoord := nonETF_contract_int_coord (by omega : 1 ≤ k + k) w j heig.2
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  simp only [nonETFSign_pow_odd hodd1, show (1 / 3 : ℝ) ^ (k + k - 1) = β from rfl,
    Fin.sum_univ_six] at h0 h1 h2 h3
  fin_cases j
  · exact absurd rfl hj
  all_goals
    dsimp [w, nonETFInt, nonETFSign] at h0 h1 h2 h3
    exact ⟨by simp; nlinarith, by nlinarith⟩

/-- When $d \ge 2$ is even and `nonETFEquiangularMatrix *ᵥ lam = 0`, no column
`nonETFEquiangularMatrix.frameCol j` with $j \ne 0$ is an eigenvector of
`symmDecompTensor d lam nonETFEquiangularMatrix.frameCol` with nonzero eigenvalue. -/
theorem not_exists_ne_zero_eigenpair_nonETFEquiangularMatrix_of_even {d : ℕ} (heven : Even d)
    (hd : 2 ≤ d) {lam : Fin 6 → ℝ} (hker : nonETFEquiangularMatrix *ᵥ lam = 0) {j : Fin 6}
    (hj : j ≠ 0) :
    ¬ ∃ mu ≠ 0, IsEuclidEigenpair
        (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol) mu
        (nonETFEquiangularMatrix.frameCol j) := by
  rintro ⟨mu, hmu_ne, heig⟩
  exact hmu_ne (even_eigenpair_nonETFEquiangularMatrix_forces_zero heven hd hker hj heig).2

/-- When $d \ge 2$ is even, `nonETFEquiangularMatrix *ᵥ lam = 0`, and `lam 0 ≠ 0` (in particular
whenever all weights `lam i` are nonzero), no column `nonETFEquiangularMatrix.frameCol j` with
$j \ne 0$ is an eigenvector of `symmDecompTensor d lam nonETFEquiangularMatrix.frameCol`. -/
theorem not_isEuclidEigenvector_nonETFEquiangularMatrix_of_even {d : ℕ} (heven : Even d)
    (hd : 2 ≤ d) {lam : Fin 6 → ℝ} (hker : nonETFEquiangularMatrix *ᵥ lam = 0)
    (hlam0 : lam 0 ≠ 0) {j : Fin 6} (hj : j ≠ 0) :
    ¬ IsEuclidEigenvector (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol)
      (nonETFEquiangularMatrix.frameCol j) := by
  rintro ⟨mu, heig⟩
  exact hlam0 (even_eigenpair_nonETFEquiangularMatrix_forces_zero heven hd hker hj heig).1

/-- Explicit nonzero kernel vector `lam = ![0, 0, 1, -1, 1, -1]` for which
`nonETFEquiangularMatrix.frameCol 1` is an eigenvector with eigenvalue $0$ for every $d \ge 2$. -/
theorem zero_eigenpair_nonETFEquiangularMatrix_even_kernel_witness :
    let lam : Fin 6 → ℝ := ![0, 0, 1, -1, 1, -1]
    nonETFEquiangularMatrix *ᵥ lam = 0 ∧ lam ≠ 0 ∧
      ∀ d ≥ 2, IsEuclidEigenpair (symmDecompTensor d lam nonETFEquiangularMatrix.frameCol) 0
        (nonETFEquiangularMatrix.frameCol 1) := by
  intro lam
  have hker : nonETFEquiangularMatrix *ᵥ lam = 0 :=
    (mulVec_nonETFEquiangularMatrix_eq_zero_iff lam).mpr
      ⟨1, -1, by ext i; fin_cases i <;> norm_num [lam]⟩
  have hne : lam ≠ 0 := fun h0 ↦ by have h2 := congrFun h0 2; norm_num [lam] at h2
  refine ⟨hker, hne, fun d hd ↦ ?_⟩
  have hv1_norm := isUnitEquiangularSet_nonETFEquiangularMatrix.norm_frameCol_eq_one 1
  refine ⟨norm_ne_zero_iff.mp (by rw [hv1_norm]; exact one_ne_zero), ?_⟩
  rw [zero_smul, euclidVecContract_symmDecompTensor (by omega : 1 ≤ d)]
  let w : Fin 6 → ℝ := fun i ↦
    if i = 0 ∨ i = 1 then 0 else if i = 2 ∨ i = 4 then 1 else -1
  have hw (i : Fin 6) : lam i = w i := by fin_cases i <;> simp [lam, w]
  ext c
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, frameCol_apply,
    smul_eq_mul, inner_frameCol_nonETFEquiangularMatrix, nonETFEquiangularMatrix_apply, hw]
  rw [Fin.sum_univ_six]
  fin_cases c <;> dsimp [w, nonETFRowScale, nonETFInt, nonETFSign] <;> ring
end NonETFEquiangularSet

section Theorem42IndefiniteCounterexample

private noncomputable def icoCounterLam : Fin 6 → ℝ :=
  ![-(7 + 10 * goldenRatio), 10 * goldenRatio - 7, 10, 10, 7 * goldenRatio, 7 * goldenRatio]

private noncomputable def icoCounterW : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, goldenRatio / √(1 + goldenRatio ^ 2), 1 / √(1 + goldenRatio ^ 2)]

private noncomputable def icoPolyA (p q : ℝ) : ℝ :=
  ((-48 + 120 * √5) * p ^ 4 + (-138 - 102 * √5) * p ^ 2 * q ^ 2 +
    (-108 - 28 * √5) * p * q ^ 3 + (-96 - 58 * √5) * q ^ 4) / 25

private noncomputable def icoPolyB (p q : ℝ) : ℝ :=
  ((-92 - 68 * √5) * p ^ 3 * q + (-162 - 42 * √5) * p ^ 2 * q ^ 2 +
    (-384 - 232 * √5) * p * q ^ 3 + (-131 - 45 * √5) * q ^ 4) / 25

private lemma sqrt_five_bounds : (2236 / 1000 : ℝ) < √5 ∧ √5 < 2237 / 1000 := by
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, by nlinarith⟩

private lemma icoCounterLam_mulVec : icosahedralMatrix *ᵥ icoCounterLam = 0 := by
  have heq : icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw := rfl
  rw [heq, Matrix.smul_mulVec]
  suffices h : icosahedralRaw *ᵥ icoCounterLam = 0 by rw [h, smul_zero]
  ext a
  rw [mulVec, dotProduct, Fin.sum_univ_six, Pi.zero_apply]
  simp only [icosahedralRaw_apply]
  fin_cases a <;> dsimp [icosahedralEntry, icoCounterLam] <;> ring

private lemma icoCounterLam_inf :
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 6 ↦ |icoCounterLam i|) =
      10 * goldenRatio - 7 := by
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hφ : goldenRatio = (1 + √5) / 2 := goldenRatio_def
  have h1_pos : 0 < 10 * goldenRatio - 7 := by rw [hφ]; linarith
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 10 * goldenRatio - 7 ≤ |icoCounterLam i| := by
    intro i _
    fin_cases i <;> dsimp [icoCounterLam]
    · have hneg : -(7 + 10 * goldenRatio) < 0 := by rw [hφ]; linarith
      rw [abs_of_neg hneg, hφ]; linarith
    · rw [abs_of_pos h1_pos]
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 10), hφ]; linarith
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 10), hφ]; linarith
    · have hp : 0 < 7 * goldenRatio := by rw [hφ]; linarith
      rw [abs_of_pos hp, hφ]; linarith
    · have hp : 0 < 7 * goldenRatio := by rw [hφ]; linarith
      rw [abs_of_pos hp, hφ]; linarith
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr hle)
  have h1 := Finset.inf'_le (fun i : Fin 6 ↦ |icoCounterLam i|) (Finset.mem_univ (1 : Fin 6))
  have h1eq : |icoCounterLam 1| = 10 * goldenRatio - 7 := by
    change |10 * goldenRatio - 7| = 10 * goldenRatio - 7
    exact abs_of_pos h1_pos
  exact h1.trans_eq h1eq

private lemma quad_bound_22 {m00 m11 m12 m22 x0 x1 x2 : ℝ}
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (h00_ge : -22 ≤ m00) (h00_le : m00 ≤ 22)
    (h11_lo : 10 ≤ m11) (h11_hi : m11 ≤ 11)
    (h22_lo : -4 ≤ m22) (h22_hi : m22 ≤ -3)
    (h12_lo : -15 ≤ m12) (h12_hi : m12 ≤ -14) :
    |m00 * x0 ^ 2 + m11 * x1 ^ 2 + 2 * m12 * x1 * x2 + m22 * x2 ^ 2| ≤ 22 := by
  have h2m12_lo : -15 * (x1 ^ 2 + x2 ^ 2) ≤ 2 * m12 * x1 * x2 := by
    rcases le_or_gt 0 (x1 * x2) with h | h
    · have h1 : -15 * (2 * (x1 * x2)) ≤ m12 * (2 * (x1 * x2)) :=
        mul_le_mul_of_nonneg_right h12_lo (by linarith)
      have h2 : 2 * (x1 * x2) ≤ x1 ^ 2 + x2 ^ 2 := by nlinarith [sq_nonneg (x1 - x2)]
      linarith
    · have h1 : 0 ≤ (-m12) * (-(2 * (x1 * x2))) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ x1 ^ 2 + x2 ^ 2 := add_nonneg (sq_nonneg x1) (sq_nonneg x2)
      linarith
  have h_tight_hi : 2 * m12 * x1 * x2 ≤ 11 * x1 ^ 2 + 25 * x2 ^ 2 := by
    rcases le_or_gt 0 (x1 * x2) with h | h
    · have h1 : m12 * (2 * (x1 * x2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 11 * x1 ^ 2 + 25 * x2 ^ 2 := by positivity
      linarith
    · have h1 : (-m12) * (-(2 * (x1 * x2))) ≤ 15 * (-(2 * (x1 * x2))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : -(30 * (x1 * x2)) ≤ 11 * x1 ^ 2 + 25 * x2 ^ 2 := by
        nlinarith [sq_nonneg (3 * x1 + 5 * x2), sq_nonneg x1]
      linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hm0 : -22 * x0 ^ 2 ≤ m00 * x0 ^ 2 := mul_le_mul_of_nonneg_right h00_ge (sq_nonneg x0)
    have hm1 : 10 * x1 ^ 2 ≤ m11 * x1 ^ 2 := mul_le_mul_of_nonneg_right h11_lo (sq_nonneg x1)
    have hm2 : -4 * x2 ^ 2 ≤ m22 * x2 ^ 2 := mul_le_mul_of_nonneg_right h22_lo (sq_nonneg x2)
    have hx1 : 0 ≤ x1 ^ 2 := sq_nonneg x1
    have hx2 : 0 ≤ x2 ^ 2 := sq_nonneg x2
    linarith
  · have hm0 : m00 * x0 ^ 2 ≤ 22 * x0 ^ 2 := mul_le_mul_of_nonneg_right h00_le (sq_nonneg x0)
    have hm1 : m11 * x1 ^ 2 ≤ 11 * x1 ^ 2 := mul_le_mul_of_nonneg_right h11_hi (sq_nonneg x1)
    have hm2 : m22 * x2 ^ 2 ≤ -3 * x2 ^ 2 := mul_le_mul_of_nonneg_right h22_hi (sq_nonneg x2)
    linarith

private lemma icoCounter_opNorm_le :
    ‖icosahedralMatrix * Matrix.diagonal icoCounterLam * icosahedralMatrixᵀ‖ ≤ 22 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    icosahedralMatrix * Matrix.diagonal icoCounterLam * icosahedralMatrixᵀ
  have hMsymm : M.IsSymm := by
    dsimp [M, IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hM_smul : M = (1 / (1 + goldenRatio ^ 2)) •
      (icosahedralRaw * Matrix.diagonal icoCounterLam * icosahedralRawᵀ) := by
    change ((1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw) * Matrix.diagonal icoCounterLam *
      ((1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw)ᵀ = _
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      one_div_mul_one_div, ← sq, hsq]
  have hM_entry (a b : Fin 3) :
      M a b = (1 / (√5 * goldenRatio)) *
        ∑ k : Fin 6, icosahedralEntry a k * icoCounterLam k * icosahedralEntry b k := by
    rw [hM_smul, Matrix.smul_apply, smul_eq_mul, one_add_goldenRatio_sq, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, transpose_apply, icosahedralRaw_apply, icosahedralRaw_apply]
  have hM00 : M 0 0 = 17 + 11 / √5 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']; nlinarith [h5_sq]
  have hM11 : M 1 1 = 3 + 17 / √5 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']; nlinarith [h5_sq]
  have hM22 : M 2 2 = -7 + 7 / √5 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']; nlinarith [h5_sq]
  have hM12 : M 1 2 = -10 - 10 / √5 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']; nlinarith [h5_sq]
  have hM21 : M 2 1 = M 1 2 := by
    have := congrFun (congrFun hMsymm.eq 2) 1; simpa [transpose_apply] using this.symm
  have hM01 : M 0 1 = 0 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]; ring
  have hM02 : M 0 2 = 0 := by
    rw [hM_entry, Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]; ring
  have hM10 : M 1 0 = 0 := by
    have := congrFun (congrFun hMsymm.eq 1) 0; simpa [transpose_apply, hM01] using this.symm
  have hM20 : M 2 0 = 0 := by
    have := congrFun (congrFun hMsymm.eq 2) 0; simpa [transpose_apply, hM02] using this.symm
  change ‖M‖ ≤ 22
  rw [← hMsymm.realSpectralRadius_eq_l2_opNorm, hMsymm.realSpectralRadius_eq_max_abs_eigenvalues]
  let hH := isHermitian_iff_isSymm.mpr hMsymm
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let x : EuclideanSpace ℝ (Fin 3) := hH.eigenvectorBasis k
  have hx_norm : ‖x‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one k
  have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 1 := by
    have h := norm_sq_eq x
    rw [hx_norm, one_pow, Fin.sum_univ_three] at h
    have h0 : ‖x.ofLp 0‖ ^ 2 = x.ofLp 0 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h1 : ‖x.ofLp 1‖ ^ 2 = x.ofLp 1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have h2 : ‖x.ofLp 2‖ ^ 2 = x.ofLp 2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [dotProduct, Fin.sum_univ_three]; nlinarith [hx_sq]
  have heig_eq : hH.eigenvalues k =
      M 0 0 * x.ofLp 0 ^ 2 + M 1 1 * x.ofLp 1 ^ 2 +
        2 * M 1 2 * x.ofLp 1 * x.ofLp 2 + M 2 2 * x.ofLp 2 ^ 2 := by
    have hdot := congrArg (x.ofLp ⬝ᵥ ·) (hH.mulVec_eigenvectorBasis k)
    change x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (hH.eigenvalues k • x.ofLp) at hdot
    rw [dotProduct_smul, hxx, smul_eq_mul, mul_one] at hdot
    rw [← hdot, dotProduct, Fin.sum_univ_three]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, hM01, hM02, hM10, hM20, hM21]
    ring
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hinv_lo : (1000 / 2237 : ℝ) < (√5)⁻¹ := by
    rw [show (1000 / 2237 : ℝ) = (2237 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ h5_pos hhi
  have hinv_hi : (√5)⁻¹ < (1000 / 2236 : ℝ) := by
    rw [show (1000 / 2236 : ℝ) = (2236 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hlo
  have h00_le : M 0 0 ≤ 22 := by rw [hM00, div_eq_mul_inv]; linarith
  have h00_ge : -22 ≤ M 0 0 := by rw [hM00, div_eq_mul_inv]; linarith
  have h11_lo : 10 ≤ M 1 1 := by rw [hM11, div_eq_mul_inv]; linarith
  have h11_hi : M 1 1 ≤ 11 := by rw [hM11, div_eq_mul_inv]; linarith
  have h22_lo : -4 ≤ M 2 2 := by rw [hM22, div_eq_mul_inv]; linarith
  have h22_hi : M 2 2 ≤ -3 := by rw [hM22, div_eq_mul_inv]; linarith
  have h12_lo : -15 ≤ M 1 2 := by rw [hM12, div_eq_mul_inv]; linarith
  have h12_hi : M 1 2 ≤ -14 := by rw [hM12, div_eq_mul_inv]; linarith
  rw [heig_eq]
  exact quad_bound_22 hx_sq h00_ge h00_le h11_lo h11_hi h22_lo h22_hi h12_lo h12_hi

private lemma icoCounter_orthonormal :
    ‖icosahedralMatrix.frameCol 1‖ = 1 ∧ ‖icoCounterW‖ = 1 ∧
      ⟪icosahedralMatrix.frameCol 1, icoCounterW⟫_ℝ = 0 := by
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  refine ⟨isUnitETF_icosahedralMatrix.isUnitEquiangularSet.norm_frameCol_eq_one 1, ?_, ?_⟩
  · have hnsq : ‖icoCounterW‖ ^ 2 = 1 := by
      rw [norm_sq_eq, Fin.sum_univ_three]
      simp only [icoCounterW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, div_pow, one_pow, hsq]
      field_simp [h1p_pos.ne']; ring
    nlinarith [norm_nonneg icoCounterW]
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, frameCol_apply, icosahedralMatrix_def, icoCounterW,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_eq_mul]
    ring

private lemma icoCounter_plane_decomp {z : EuclideanSpace ℝ (Fin 3)} (hz0 : z 0 = 0) :
    z = ⟪icosahedralMatrix.frameCol 1, z⟫_ℝ • icosahedralMatrix.frameCol 1 +
      ⟪icoCounterW, z⟫_ℝ • icoCounterW := by
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  ext a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, frameCol_apply, icosahedralMatrix_def, icoCounterW,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  match a with
  | 0 => simp [hz0]
  | 1 =>
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [Real.sqrt_ne_zero'.mpr h1p_pos]; rw [hsq]; ring
  | 2 =>
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [Real.sqrt_ne_zero'.mpr h1p_pos]; rw [hsq]; ring

private lemma icoCounter_inner_w (k : Fin 6) :
    ⟪icosahedralMatrix.frameCol k, icoCounterW⟫_ℝ =
      (![2, 0, goldenRatio, goldenRatio, goldenRatio - 1, goldenRatio - 1] k) / √5 := by
  have h1p_pos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hsq : √(1 + goldenRatio ^ 2) ^ 2 = 1 + goldenRatio ^ 2 := Real.sq_sqrt h1p_pos.le
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ2 := goldenRatio_sq
  have h1p_eq := one_add_goldenRatio_sq
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, frameCol_apply,
    show icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw from rfl,
    Matrix.smul_apply, icosahedralRaw_apply, icoCounterW, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  fin_cases k <;> dsimp [icosahedralEntry] <;>
    (field_simp [Real.sqrt_ne_zero'.mpr h1p_pos, h5_pos.ne']; rw [hsq, h1p_eq]; nlinarith [hφ2])

private lemma icoCounter_inner_v1 (k : Fin 6) :
    ⟪icosahedralMatrix.frameCol k, icosahedralMatrix.frameCol 1⟫_ℝ =
      ![1 / √5, 1, -(1 / √5), -(1 / √5), 1 / √5, 1 / √5] k := by
  rw [inner_frameCol_eq_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_mul_icosahedralMatrix_apply]
  fin_cases k <;> simp [icosahedralSign]

private lemma icoCounter_contract_plane (p q : ℝ) :
    euclidVecContract (symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol)
      (p • icosahedralMatrix.frameCol 1 + q • icoCounterW) =
      icoPolyA p q • icosahedralMatrix.frameCol 1 + icoPolyB p q • icoCounterW := by
  let T := symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol
  let v₁ := icosahedralMatrix.frameCol 1
  let w := icoCounterW
  let x := p • v₁ + q • w
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : √(5 : ℝ) ^ 3 = 5 * √5 := by
    calc √(5 : ℝ) ^ 3 = √5 ^ 2 * √5 := by ring
    _ = 5 * √5 := by rw [h5_sq]
  have h5_4 : √(5 : ℝ) ^ 4 = 25 := by
    calc √(5 : ℝ) ^ 4 = (√5 ^ 2) ^ 2 := by ring
    _ = 25 := by rw [h5_sq]; norm_num
  have h5_5 : √(5 : ℝ) ^ 5 = 25 * √5 := by
    calc √(5 : ℝ) ^ 5 = (√5 ^ 2) ^ 2 * √5 := by ring
    _ = 25 * √5 := by rw [h5_sq]; ring
  have h5_6 : √(5 : ℝ) ^ 6 = 125 := by
    calc √(5 : ℝ) ^ 6 = (√5 ^ 2) ^ 3 := by ring
    _ = 125 := by rw [h5_sq]; norm_num
  have hx_in (k : Fin 6) :
      ⟪icosahedralMatrix.frameCol k, x⟫_ℝ =
        p * (![1 / √5, 1, -(1 / √5), -(1 / √5), 1 / √5, 1 / √5] k) +
        q * ((![2, 0, goldenRatio, goldenRatio, goldenRatio - 1, goldenRatio - 1] k) / √5) := by
    rw [show x = p • v₁ + q • w from rfl, inner_add_right, inner_smul_right, inner_smul_right,
      icoCounter_inner_v1, icoCounter_inner_w]
  have hcontract : euclidVecContract T x =
      ∑ k : Fin 6, (icoCounterLam k * ⟪icosahedralMatrix.frameCol k, x⟫_ℝ ^ 4) •
        icosahedralMatrix.frameCol k :=
    euclidVecContract_symmDecompTensor (by decide : 1 ≤ 5) icoCounterLam
      icosahedralMatrix.frameCol x
  have hz0 : (euclidVecContract T x) 0 = 0 := by
    rw [hcontract, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hx_in,
      show ∀ k, (icosahedralMatrix.frameCol k).ofLp 0 =
        (1 / √(1 + goldenRatio ^ 2)) * icosahedralEntry 0 k from fun k ↦ by
        rw [frameCol_apply,
          show icosahedralMatrix = (1 / √(1 + goldenRatio ^ 2)) • icosahedralRaw from rfl,
          Matrix.smul_apply, smul_eq_mul, icosahedralRaw_apply]]
    rw [Fin.sum_univ_six]
    dsimp [icosahedralEntry, icoCounterLam]
    ring
  change euclidVecContract T x = icoPolyA p q • v₁ + icoPolyB p q • w
  rw [icoCounter_plane_decomp hz0]
  refine congrArg₂ (· + ·) (congrArg (· • v₁) ?_) (congrArg (· • w) ?_)
  · have hv1k (k : Fin 6) : ⟪icosahedralMatrix.frameCol 1, icosahedralMatrix.frameCol k⟫_ℝ =
        ![1 / √5, 1, -(1 / √5), -(1 / √5), 1 / √5, 1 / √5] k := by
      rw [real_inner_comm]; exact icoCounter_inner_v1 k
    rw [hcontract, inner_sum]
    simp only [inner_smul_right, hx_in, hv1k]
    rw [Fin.sum_univ_six]
    dsimp [icoCounterLam, icoPolyA]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']
    ring_nf; rw [h5_6, h5_5, h5_4, h5_3, h5_sq]; ring
  · have hwk (k : Fin 6) : ⟪icoCounterW, icosahedralMatrix.frameCol k⟫_ℝ =
        (![2, 0, goldenRatio, goldenRatio, goldenRatio - 1, goldenRatio - 1] k) / √5 := by
      rw [real_inner_comm]; exact icoCounter_inner_w k
    rw [hcontract, inner_sum]
    simp only [inner_smul_right, hx_in, hwk]
    rw [Fin.sum_univ_six]
    dsimp [icoCounterLam, icoPolyB]
    rw [goldenRatio_def]; field_simp [h5_pos.ne']
    ring_nf; rw [h5_6, h5_5, h5_4, h5_3, h5_sq]; ring

private lemma icoPoly_bounds_mid {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < icoPolyA 1 t ∧
      (101 / 100 : ℝ) * |t| * icoPolyA 1 t ≤ |icoPolyB 1 t| := by
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
  have ht3 : -1 / 8 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 / 8 := ⟨by nlinarith [ht.1, ht.2, ht2],
    by nlinarith [ht.1, ht.2, ht2]⟩
  have ht4 : t ^ 4 ≤ 1 / 16 := by nlinarith [ht2, sq_nonneg t]
  have ha : 0 < icoPolyA 1 t := by
    dsimp [icoPolyA]
    nlinarith [ht2, ht3.1, ht3.2, ht4, sq_nonneg t]
  -- Direct expansion via `icoPolyB 1 t = t * Q(t)` with `Q(t) + (101/100) * icoPolyA 1 t ≤ 0`
  have hfac : icoPolyB 1 t = t * (((-92 - 68 * √5) + (-162 - 42 * √5) * t +
      (-384 - 232 * √5) * t ^ 2 + (-131 - 45 * √5) * t ^ 3) / 25) := by
    dsimp [icoPolyB]; ring
  have hnegQ : (((-92 - 68 * √5) + (-162 - 42 * √5) * t +
      (-384 - 232 * √5) * t ^ 2 + (-131 - 45 * √5) * t ^ 3) / 25) +
      (101 / 100 : ℝ) * icoPolyA 1 t ≤ 0 := by
    dsimp [icoPolyA]
    have hP0 : (85 / 100 : ℝ) ≤ (3512 - 1330 * √5) / 625 := by linarith
    have hP1 : (162 + 42 * √5) / 25 ≤ 1024 / 100 := by linarith
    have hP2 : (5089 / 100 : ℝ) ≤ (26169 + 16751 * √5) / 1250 := by linarith
    have hP3 : (6002 + 1832 * √5) / 625 ≤ 162 / 10 := by linarith
    have hP4 : (0 : ℝ) ≤ (4848 + 2929 * √5) / 1250 := by linarith
    have hcub : -(162 / 10 : ℝ) * (1 / 2) * t ^ 2 ≤ ((6002 + 1832 * √5) / 625) * t ^ 3 := by
      have h1 : |t ^ 3| ≤ (1 / 2 : ℝ) * t ^ 2 := by
        rw [abs_pow, pow_succ, sq_abs]
        have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        nlinarith [sq_nonneg t]
      have h2 : -(1 / 2 : ℝ) * t ^ 2 ≤ t ^ 3 := by linarith [(abs_le.mp h1).1]
      nlinarith [sq_nonneg t]
    have hlin : -(1024 / 100 : ℝ) * |t| ≤ ((162 + 42 * √5) / 25) * t := by
      have h1 : -|t| ≤ t := neg_abs_le t
      nlinarith [abs_nonneg t]
    have hquad : 0 ≤ (85 / 100 : ℝ) - (1024 / 100 : ℝ) * |t| + (4279 / 100 : ℝ) * t ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 12 / 100)]
    have hsum : -(((((-92 - 68 * √5) + (-162 - 42 * √5) * t +
        (-384 - 232 * √5) * t ^ 2 + (-131 - 45 * √5) * t ^ 3) / 25) +
        (101 / 100 : ℝ) * (((-48 + 120 * √5) * 1 ^ 4 + (-138 - 102 * √5) * 1 ^ 2 * t ^ 2 +
          (-108 - 28 * √5) * 1 * t ^ 3 + (-96 - 58 * √5) * t ^ 4) / 25))) =
        (3512 - 1330 * √5) / 625 + ((162 + 42 * √5) / 25) * t +
        ((26169 + 16751 * √5) / 1250) * t ^ 2 + ((6002 + 1832 * √5) / 625) * t ^ 3 +
        ((4848 + 2929 * √5) / 1250) * t ^ 4 := by ring
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  refine ⟨ha, ?_⟩
  rw [hfac, abs_mul]
  have hQ_neg : (((-92 - 68 * √5) + (-162 - 42 * √5) * t +
      (-384 - 232 * √5) * t ^ 2 + (-131 - 45 * √5) * t ^ 3) / 25) ≤
      -((101 / 100 : ℝ) * icoPolyA 1 t) := by linarith
  have hQ_abs : (101 / 100 : ℝ) * icoPolyA 1 t ≤
      |((-92 - 68 * √5) + (-162 - 42 * √5) * t +
        (-384 - 232 * √5) * t ^ 2 + (-131 - 45 * √5) * t ^ 3) / 25| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  nlinarith [abs_nonneg t]

private lemma icoPoly_invariant_unit {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    icoPolyA s 1 < 0 ∧ icoPolyB s 1 < 0 ∧ icoPolyB s 1 ≤ icoPolyA s 1 := by
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs4 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [icoPolyA]; nlinarith [sq_nonneg s, hs4]
  · dsimp [icoPolyB]; nlinarith [sq_nonneg s, mul_nonneg hs0 (sq_nonneg s)]
  · dsimp [icoPolyA, icoPolyB]; nlinarith [sq_nonneg s, hs2, hs4, mul_nonneg hs0 (sq_nonneg s)]

private lemma icoCounter_not_robustUpToSign :
    ¬ IsRobustEigenvectorUpToSign
        (symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol)
        (icosahedralMatrix.frameCol 1) := by
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  let T := symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol
  let v₁ := icosahedralMatrix.frameCol 1
  let w := icoCounterW
  obtain ⟨hv₁_norm, hw_norm, hv₁w⟩ := icoCounter_orthonormal
  have hwv₁ : ⟪w, v₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv₁w
  have hnorm_lin (p q : ℝ) : ‖p • v₁ + q • w‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hv₁_norm, hw_norm, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hv₁w]; ring
  have htp_scale {c : ℝ} (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin 3)) :
      tensorPowerMap T (c • y) = tensorPowerMap T y := by
    have hc4 : 0 < c ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
    have hec : euclidVecContract T (c • y) = c ^ 4 • euclidVecContract T y := by
      rw [show T = symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol from rfl,
        euclidVecContract_symmDecompTensor (by decide : 1 ≤ 5),
        euclidVecContract_symmDecompTensor (by decide : 1 ≤ 5), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, mul_pow, smul_smul]; congr 1; ring
    rw [tensorPowerMap_def, tensorPowerMap_def, hec, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc4, mul_inv, smul_smul]
    congr 1; field_simp [hc4.ne']
  let f : ℝ → ℝ := fun t ↦ icoPolyB 1 t / icoPolyA 1 t
  have hf_cont : ContinuousOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.div ?_ ?_ fun t ht ↦ (icoPoly_bounds_mid ht).1.ne'
    · exact (by unfold icoPolyB; fun_prop : Continuous fun t : ℝ ↦ icoPolyB 1 t).continuousOn
    · exact (by unfold icoPolyA; fun_prop : Continuous fun t : ℝ ↦ icoPolyA 1 t).continuousOn
  have hf0 : f 0 = 0 := by simp [f, icoPolyB]
  have hf_neg : (1 : ℝ) ≤ f (-1 / 2) := by
    have ha := (icoPoly_bounds_mid ⟨le_rfl, by norm_num⟩).1
    rw [show f (-1 / 2) = icoPolyB 1 (-1 / 2) / icoPolyA 1 (-1 / 2) from rfl, le_div_iff₀ ha,
      one_mul]
    dsimp [icoPolyA, icoPolyB]; linarith
  have hf_pos : f (1 / 2) ≤ -1 / 2 := by
    have ha := (icoPoly_bounds_mid ⟨by norm_num, le_rfl⟩).1
    rw [show f (1 / 2) = icoPolyB 1 (1 / 2) / icoPolyA 1 (1 / 2) from rfl, div_le_iff₀ ha]
    dsimp [icoPolyA, icoPolyB]; linarith
  have hf_expand {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      (101 / 100 : ℝ) * |t| ≤ |f t| := by
    obtain ⟨ha, hb⟩ := icoPoly_bounds_mid ht
    rw [show f t = icoPolyB 1 t / icoPolyA 1 t from rfl, abs_div, abs_of_pos ha, le_div_iff₀ ha]
    exact hb
  have hback : ∀ m : ℕ, ∃ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |t| ≤ (100 / 101 : ℝ) ^ m * (1 / 2) ∧ f^[m] t = -1 / 2 ∧
        ∀ k ≤ m, f^[k] t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro m; induction m with
    | zero =>
      refine ⟨-1 / 2, ⟨le_rfl, by norm_num⟩, by norm_num, rfl, fun k hk ↦ ?_⟩
      rw [Nat.le_zero.mp hk]; exact ⟨le_rfl, by norm_num⟩
    | succ m ih =>
      obtain ⟨tm, htm_mem, htm_abs, htm_end, htm_stay⟩ := ih
      have hex : ∃ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), f s = tm := by
        rcases le_or_gt tm 0 with hle0 | hgt0
        · have hsub := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (hf_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
          obtain ⟨s, hs, hfs⟩ := hsub ⟨hf_pos.trans htm_mem.1, hle0.trans_eq hf0.symm⟩
          exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, hfs⟩
        · have hsub := intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 0)
            (hf_cont.mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
          obtain ⟨s, hs, hfs⟩ := hsub ⟨hf0.symm ▸ hgt0.le, htm_mem.2.trans (by linarith [hf_neg])⟩
          exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hfs⟩
      obtain ⟨s, hs_mem, hfs⟩ := hex
      refine ⟨s, hs_mem, ?_, ?_, fun k hk ↦ ?_⟩
      · have h1 := hf_expand hs_mem; rw [hfs] at h1
        rw [pow_succ', mul_assoc]; linarith
      · rw [Function.iterate_succ_apply, hfs]; exact htm_end
      · cases k with
        | zero => exact hs_mem
        | succ k =>
          rw [Function.iterate_succ_apply, hfs]
          exact htm_stay k (Nat.le_of_succ_le_succ hk)
  have hstep_mid {c t : ℝ} (hc : c ≠ 0) (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      ∃ c' : ℝ, c' ≠ 0 ∧ tensorPowerMap T (c • (v₁ + t • w)) = c' • (v₁ + f t • w) := by
    have ha := (icoPoly_bounds_mid ht).1
    rw [htp_scale hc, tensorPowerMap_def,
      show v₁ + t • w = (1 : ℝ) • v₁ + t • w by rw [one_smul], icoCounter_contract_plane]
    let r := ‖icoPolyA 1 t • v₁ + icoPolyB 1 t • w‖
    have hr_pos : 0 < r := by
      have hsq : r ^ 2 = icoPolyA 1 t ^ 2 + icoPolyB 1 t ^ 2 := hnorm_lin _ _
      nlinarith [norm_nonneg (icoPolyA 1 t • v₁ + icoPolyB 1 t • w), sq_nonneg (icoPolyB 1 t)]
    refine ⟨r⁻¹ * icoPolyA 1 t, mul_ne_zero (inv_ne_zero hr_pos.ne') ha.ne', ?_⟩
    change r⁻¹ • (icoPolyA 1 t • v₁ + icoPolyB 1 t • w) =
      (r⁻¹ * icoPolyA 1 t) • (v₁ + f t • w)
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    refine congrArg₂ (· + ·) rfl (congrArg (· • w) ?_)
    dsimp [f]; field_simp [ha.ne']
  have hstep_unit {c s : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ (c' : ℝ) (s' : ℝ), c' ≠ 0 ∧ s' ∈ Set.Icc (0 : ℝ) 1 ∧
        tensorPowerMap T (c • (s • v₁ + w)) = c' • (s' • v₁ + w) ∧
        ‖tensorPowerMap T (c • (s • v₁ + w))‖ = 1 := by
    obtain ⟨ha, hb, hba⟩ := icoPoly_invariant_unit hs
    rw [htp_scale hc, tensorPowerMap_def,
      show s • v₁ + w = s • v₁ + (1 : ℝ) • w by rw [one_smul], icoCounter_contract_plane]
    let r := ‖icoPolyA s 1 • v₁ + icoPolyB s 1 • w‖
    have hr_pos : 0 < r := by
      have hsq : r ^ 2 = icoPolyA s 1 ^ 2 + icoPolyB s 1 ^ 2 := hnorm_lin _ _
      nlinarith [norm_nonneg (icoPolyA s 1 • v₁ + icoPolyB s 1 • w), sq_nonneg (icoPolyA s 1)]
    refine ⟨r⁻¹ * icoPolyB s 1, icoPolyA s 1 / icoPolyB s 1,
      mul_ne_zero (inv_ne_zero hr_pos.ne') hb.ne,
      ⟨(div_pos_of_neg_of_neg ha hb).le, (div_le_iff_of_neg hb).mpr (by linarith)⟩, ?_, ?_⟩
    · change r⁻¹ • (icoPolyA s 1 • v₁ + icoPolyB s 1 • w) =
        (r⁻¹ * icoPolyB s 1) • ((icoPolyA s 1 / icoPolyB s 1) • v₁ + w)
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      refine congrArg₂ (· + ·) (congrArg (· • v₁) ?_) rfl
      field_simp [hb.ne]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  rintro ⟨_, _, ε, hε, hconv⟩
  have htend0 : Tendsto (fun m : ℕ ↦ (100 / 101 : ℝ) ^ m * (1 / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (100 / 101 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 ε hε)
  obtain ⟨t₀, _, ht₀_abs, ht₀_end, ht₀_stay⟩ := hback m
  let x₀ : EuclideanSpace ℝ (Fin 3) := v₁ + t₀ • w
  have hx₀_ball : x₀ ∈ Metric.ball v₁ ε := by
    rw [Metric.mem_ball, dist_eq_norm, show x₀ - v₁ = t₀ • w by simp [x₀],
      norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
    exact ht₀_abs.trans_lt (hm m le_rfl)
  have hprefix : ∀ k ≤ m, ∃ c : ℝ, c ≠ 0 ∧
      (tensorPowerMap T)^[k] x₀ = c • (v₁ + f^[k] t₀ • w) := by
    intro k; induction k with
    | zero => intro _; exact ⟨1, one_ne_zero, by simp [x₀]⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc, hxk⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply', hxk, Function.iterate_succ_apply']
      exact hstep_mid hc (ht₀_stay k (Nat.le_of_succ_le hk))
  have htail : ∀ j : ℕ, ∃ (c : ℝ) (s : ℝ), c ≠ 0 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      (tensorPowerMap T)^[m + 1 + j] x₀ = c • (s • v₁ + w) ∧
      ‖(tensorPowerMap T)^[m + 1 + j] x₀‖ = 1 := by
    intro j; induction j with
    | zero =>
      obtain ⟨cm, hcm, hxm⟩ := hprefix m le_rfl
      rw [add_zero, Function.iterate_succ_apply', hxm, ht₀_end]
      have ha := (icoPoly_bounds_mid ⟨le_rfl, by norm_num⟩).1
      rw [htp_scale hcm, tensorPowerMap_def,
        show v₁ + (-1 / 2 : ℝ) • w = (1 : ℝ) • v₁ + (-1 / 2 : ℝ) • w by rw [one_smul],
        icoCounter_contract_plane]
      let r := ‖icoPolyA 1 (-1 / 2) • v₁ + icoPolyB 1 (-1 / 2) • w‖
      have hr_pos : 0 < r := by
        have hsq : r ^ 2 = icoPolyA 1 (-1 / 2) ^ 2 + icoPolyB 1 (-1 / 2) ^ 2 := hnorm_lin _ _
        have hr0 : 0 ≤ r := norm_nonneg _
        nlinarith [sq_nonneg (icoPolyB 1 (-1 / 2))]
      have hb_pos : 0 < icoPolyB 1 (-1 / 2) := by
        have := (le_div_iff₀ ha).mp hf_neg; linarith
      have hba : icoPolyA 1 (-1 / 2) ≤ icoPolyB 1 (-1 / 2) := by
        have := (le_div_iff₀ ha).mp hf_neg; linarith
      refine ⟨r⁻¹ * icoPolyB 1 (-1 / 2), icoPolyA 1 (-1 / 2) / icoPolyB 1 (-1 / 2),
        mul_ne_zero (inv_ne_zero hr_pos.ne') hb_pos.ne',
        ⟨(div_pos ha hb_pos).le, (div_le_one hb_pos).mpr hba⟩, ?_, ?_⟩
      · change r⁻¹ • (icoPolyA 1 (-1 / 2) • v₁ + icoPolyB 1 (-1 / 2) • w) =
          (r⁻¹ * icoPolyB 1 (-1 / 2)) • ((icoPolyA 1 (-1 / 2) / icoPolyB 1 (-1 / 2)) • v₁ + w)
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        refine congrArg₂ (· + ·) (congrArg (· • v₁) ?_) rfl
        rw [mul_assoc, mul_div_cancel₀ _ hb_pos.ne']
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
          inv_mul_cancel₀ hr_pos.ne']
    | succ j ih =>
      obtain ⟨c, s, hc, hs, hxj, _⟩ := ih
      rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, Function.iterate_succ_apply', hxj]
      exact hstep_unit hc hs
  obtain ⟨sgn, hsgn, htend⟩ := hconv x₀ hx₀_ball
  have hsq_ge : ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ⟪w, sgn k • (tensorPowerMap T)^[k] x₀⟫_ℝ ^ 2 := by
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨c, s, _, hs, hxk, hnorm1⟩ := htail j
    rw [hxk, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right, hwv₁,
      real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_zero, zero_add]
    have hsq1 : c ^ 2 * (s ^ 2 + 1) = 1 := by
      have h1 : ‖c • (s • v₁ + w)‖ ^ 2 = 1 := by rw [← hxk, hnorm1, one_pow]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show s • v₁ + w = s • v₁ + (1 : ℝ) • w by rw [one_smul], hnorm_lin, one_pow] at h1
      exact h1
    have hsgn2 : sgn (m + 1 + j) ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [mul_pow, hsgn2, one_mul]
    nlinarith [sq_nonneg c]
  have hsq_tend : Tendsto (fun k : ℕ ↦ ⟪w, sgn k • (tensorPowerMap T)^[k] x₀⟫_ℝ ^ 2)
      atTop (𝓝 0) := by
    have h0 : ⟪w, v₁⟫_ℝ ^ 2 = 0 := by rw [hwv₁, zero_pow two_ne_zero]
    rw [← h0]
    exact (((continuous_const.inner continuous_id).pow 2).tendsto v₁).comp htend
  linarith [ge_of_tendsto hsq_tend hsq_ge]

/-- **Counterexample to the indefinite `‖V Λ Vᵀ‖₂` form of Theorem 4.2 Eq. (4.4)**
(`arXiv:2111.06880v3`, `main_revision1.tex:379–383, 401–402`): on `icosahedralMatrix` in `ℝ³`
(`α = 1 / √5`) at odd order `d = 5` with indefinite kernel weights `lam ∈ ker(Φ)`, every `lam i ≠ 0`
and `0 < lam 1`, the paper's Eq. (4.4) bound `(‖Φ * diag(lam) * Φᵀ‖ * α^3 * 4) /
((min_i |lam i|) * (1 - α^4))` is strictly `< 1`, yet `icosahedralMatrix.frameCol 1` is neither
robust nor robust up to sign. -/
theorem errata_thm4_2_indefinite_bound_not_robust :
    let Φ := icosahedralMatrix
    let lam : Fin 6 → ℝ :=
      ![-(7 + 10 * goldenRatio), 10 * goldenRatio - 7, 10, 10, 7 * goldenRatio, 7 * goldenRatio]
    IsUnitETF Φ (1 / √5) ∧ Φ *ᵥ lam = 0 ∧ (∀ i, lam i ≠ 0) ∧ 0 < lam 1 ∧
      (‖Φ * Matrix.diagonal lam * Φᵀ‖ * (1 / √5 : ℝ) ^ (5 - 2) * ((5 : ℝ) - 1)) /
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |lam i|) *
          (1 - (1 / √5 : ℝ) ^ (5 - 1))) < 1 ∧
      ¬ IsRobustEigenvector (symmDecompTensor 5 lam Φ.frameCol) (Φ.frameCol 1) ∧
      ¬ IsRobustEigenvectorUpToSign (symmDecompTensor 5 lam Φ.frameCol) (Φ.frameCol 1) := by
  intro Φ lam
  change IsUnitETF icosahedralMatrix (1 / √5) ∧ icosahedralMatrix *ᵥ icoCounterLam = 0 ∧
    (∀ i, icoCounterLam i ≠ 0) ∧ 0 < icoCounterLam 1 ∧
    (‖icosahedralMatrix * Matrix.diagonal icoCounterLam * icosahedralMatrixᵀ‖ *
      (1 / √5 : ℝ) ^ (5 - 2) * ((5 : ℝ) - 1)) /
      ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |icoCounterLam i|) *
        (1 - (1 / √5 : ℝ) ^ (5 - 1))) < 1 ∧
    ¬ IsRobustEigenvector (symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol)
        (icosahedralMatrix.frameCol 1) ∧
    ¬ IsRobustEigenvectorUpToSign (symmDecompTensor 5 icoCounterLam icosahedralMatrix.frameCol)
        (icosahedralMatrix.frameCol 1)
  have ⟨hlo, hhi⟩ := sqrt_five_bounds
  have h5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_sq : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : goldenRatio = (1 + √5) / 2 := goldenRatio_def
  have hlam1_pos : 0 < icoCounterLam 1 := by
    change 0 < 10 * goldenRatio - 7; rw [hφ]; linarith
  have hlam_ne : ∀ i : Fin 6, icoCounterLam i ≠ 0 := fun i ↦ by
    fin_cases i <;> dsimp [icoCounterLam] <;> (try rw [hφ]) <;> linarith
  have hbd : (‖icosahedralMatrix * Matrix.diagonal icoCounterLam * icosahedralMatrixᵀ‖ *
      (1 / √5 : ℝ) ^ (5 - 2) * ((5 : ℝ) - 1)) /
      ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ |icoCounterLam i|) *
        (1 - (1 / √5 : ℝ) ^ (5 - 1))) < 1 := by
    rw [icoCounterLam_inf]
    have hpow3 : (1 / √(5 : ℝ)) ^ (5 - 2) = 1 / (5 * √5) := by
      rw [show (5 - 2 : ℕ) = 3 by rfl, div_pow, one_pow,
        show √(5 : ℝ) ^ 3 = 5 * √5 by
          calc √(5 : ℝ) ^ 3 = √5 ^ 2 * √5 := by ring
          _ = 5 * √5 := by rw [h5_sq]]
    have hpow4 : (1 / √(5 : ℝ)) ^ (5 - 1) = 1 / 25 := by
      rw [show (5 - 1 : ℕ) = 4 by rfl, div_pow, one_pow,
        show √(5 : ℝ) ^ 4 = 25 by
          calc √(5 : ℝ) ^ 4 = (√5 ^ 2) ^ 2 := by ring
          _ = 25 := by rw [h5_sq]; norm_num]
    rw [hpow3, hpow4]
    have hden_pos : 0 < (10 * goldenRatio - 7) * (1 - 1 / 25 : ℝ) := by
      rw [hφ]; nlinarith
    rw [div_lt_one hden_pos]
    have hop := icoCounter_opNorm_le
    have hstep1 : ‖icosahedralMatrix * Matrix.diagonal icoCounterLam * icosahedralMatrixᵀ‖ *
        (1 / (5 * √5)) * ((5 : ℝ) - 1) ≤ 22 * (1 / (5 * √5)) * 4 := by
      have hc : (0 : ℝ) ≤ (1 / (5 * √5)) * 4 := by positivity
      linarith [mul_le_mul_of_nonneg_right hop hc]
    refine hstep1.trans_lt ?_
    have hmul : 22 * (1 / (5 * √5)) * 4 < (10 * goldenRatio - 7) * (1 - 1 / 25 : ℝ) ↔
        88 < (5 * √5) * ((10 * goldenRatio - 7) * (24 / 25 : ℝ)) := by
      have hp : (0 : ℝ) < 5 * √5 := by positivity
      constructor <;> intro h
      · have := mul_lt_mul_of_pos_left h hp; field_simp [h5_pos.ne'] at this; linarith
      · rw [show 22 * (1 / (5 * √5)) * 4 = 88 / (5 * √5) by ring, div_lt_iff₀ hp]; linarith
    rw [hmul, hφ]; nlinarith [h5_sq]
  exact ⟨isUnitETF_icosahedralMatrix, icoCounterLam_mulVec, hlam_ne, hlam1_pos, hbd,
    fun hrob ↦ icoCounter_not_robustUpToSign hrob.isRobustEigenvectorUpToSign,
    icoCounter_not_robustUpToSign⟩

end Theorem42IndefiniteCounterexample

end Papers.arxiv_2111_06880
