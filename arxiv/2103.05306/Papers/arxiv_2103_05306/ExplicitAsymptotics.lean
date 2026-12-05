module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05306.Concatenation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Explicit Binet Formulas, Floor Expressions, and Ratio Asymptotics

This module formalizes the second half of Section 2 of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05306».phiReal`: the quadratic unit $\varphi = 19 + 6\sqrt{10} > 1$.
- `Papers.«arxiv-2103.05306».coeffA` and `Papers.«arxiv-2103.05306».coeffB`: the spectral
  coefficients $A_k$ and $B_k$ ($k \in \{1, 2, 3\}$) in the diagonalization of the step-3
  affine recurrence.
- `Papers.«arxiv-2103.05306».recMatrix` and `Papers.«arxiv-2103.05306».eigenMat`: the $3 \times 3$
  step-3 recurrence matrix and its eigenbasis matrix.
- `Papers.«arxiv-2103.05306».solX_three_mul_add_eq` and
  `Papers.«arxiv-2103.05306».solY_three_mul_add_eq`: explicit Binet-type formulas
  (`\label{explicita llarga}`) for $(x_{3n+k}, y_{3n+k})$.
- `Papers.«arxiv-2103.05306».solX_three_mul_add_eq_floor` and
  `Papers.«arxiv-2103.05306».solY_three_mul_add_eq_floor`: **Proposition 3** (`\label{explicit}`),
  expressing $x_{3n+k} = \lfloor A_k \sqrt{10}\,\varphi^n \rfloor$ and
  $y_{3n+k} = \lfloor A_k \varphi^n \rfloor$.
- `Papers.«arxiv-2103.05306».tendsto_solY_div_solX`,
  `Papers.«arxiv-2103.05306».tendsto_solX_div_solY`,
  `Papers.«arxiv-2103.05306».tendsto_solY_add_one_div_solX_add_one`,
  `Papers.«arxiv-2103.05306».strictMono_solY_div_solX`, and
  `Papers.«arxiv-2103.05306».strictAnti_solY_add_one_div_solX_add_one`: **Proposition 4**
  (`\label{limit}`), establishing convergence and strict monotonicity of the solution ratios.

## Source correspondence

- `main.tex`, Section 2 (`\label{explicit}`,
  `\label{explicita llarga}`, `\label{limit}`), lines 456–577.
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

open Filter Topology Matrix

/-- The quadratic unit $\varphi = \varepsilon^2 = 19 + 6\sqrt{10}$. -/
noncomputable def phiReal : ℝ := 19 + 6 * Real.sqrt 10

/-- Definitional unfolding of `phiReal`. -/
lemma phiReal_def : phiReal = 19 + 6 * Real.sqrt 10 := rfl

/-- Leading spectral coefficient
$A_k = \frac{1}{2}(x_k / \sqrt{10} + y_k + (10 + \sqrt{10})/20)$. -/
noncomputable def coeffA (k : ℕ) : ℝ :=
  ((solX k : ℝ) / Real.sqrt 10 + (solY k : ℝ) + (10 + Real.sqrt 10) / 20) / 2

/-- Definitional unfolding of `coeffA`. -/
lemma coeffA_def (k : ℕ) :
    coeffA k = ((solX k : ℝ) / Real.sqrt 10 + (solY k : ℝ) + (10 + Real.sqrt 10) / 20) / 2 :=
  rfl

/-- Conjugate spectral coefficient
$B_k = \frac{1}{2}(-x_k / \sqrt{10} + y_k + (10 - \sqrt{10})/20)$. -/
noncomputable def coeffB (k : ℕ) : ℝ :=
  (-(solX k : ℝ) / Real.sqrt 10 + (solY k : ℝ) + (10 - Real.sqrt 10) / 20) / 2

/-- Definitional unfolding of `coeffB`. -/
lemma coeffB_def (k : ℕ) :
    coeffB k = (-(solX k : ℝ) / Real.sqrt 10 + (solY k : ℝ) + (10 - Real.sqrt 10) / 20) / 2 :=
  rfl

private lemma sqrt_ten_pos : (0 : ℝ) < Real.sqrt 10 := by positivity

private lemma sqrt_ten_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)

private lemma sqrt_ten_bounds :
    (3162 / 1000 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 3163 / 1000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3162 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3163 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma one_lt_phiReal : 1 < phiReal := by
  rw [phiReal_def]
  have h := sqrt_ten_pos
  linarith

private lemma phiReal_pos : 0 < phiReal := lt_trans zero_lt_one one_lt_phiReal

private lemma phiReal_inv : phiReal⁻¹ = 19 - 6 * Real.sqrt 10 := by
  rw [phiReal_def, inv_eq_of_mul_eq_one_right]
  have hsq := sqrt_ten_sq
  linear_combination -36 * hsq

private lemma phiReal_inv_nonneg : 0 ≤ phiReal⁻¹ := inv_nonneg.mpr phiReal_pos.le

private lemma phiReal_inv_lt_one : phiReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_phiReal

private lemma phiReal_inv_pow_pos (n : ℕ) : 0 < phiReal⁻¹ ^ n :=
  pow_pos (inv_pos.mpr phiReal_pos) n

private lemma phiReal_inv_pow_le_one (n : ℕ) : phiReal⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ phiReal_inv_nonneg phiReal_inv_lt_one.le

/-- Positivity of $A_k$ for $k \in \{1, 2, 3\}$. -/
theorem coeffA_pos {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) : 0 < coeffA k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  have hs := sqrt_ten_pos
  rcases hk with rfl | rfl | rfl <;>
    simp only [coeffA_def, solX_one, solY_one, solX_two, solY_two, solX_three, solY_three,
      Int.cast_ofNat] <;>
    positivity

private lemma coeffB_mul_sqrt_ten_eq (k : ℕ) :
    coeffB k * Real.sqrt 10 =
      ((2 * (solY k : ℝ) + 1) * Real.sqrt 10 - (2 * (solX k : ℝ) + 1)) / 4 := by
  have hs : Real.sqrt 10 ≠ 0 := sqrt_ten_pos.ne'
  have hsq := sqrt_ten_sq
  rw [coeffB_def]
  field_simp [hs]
  nlinarith

private lemma coeffB_mul_sqrt_ten_bounds {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    0 < coeffB k * Real.sqrt 10 ∧ coeffB k * Real.sqrt 10 < 1 / 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  obtain ⟨hlo, hhi⟩ := sqrt_ten_bounds
  rw [coeffB_mul_sqrt_ten_eq]
  rcases hk with rfl | rfl | rfl <;>
    simp only [solX_one, solY_one, solX_two, solY_two, solX_three, solY_three, Int.cast_ofNat] <;>
    constructor <;> linarith

/-- The error coefficient $|B_k \sqrt{10}|$ is strictly less than $1/2$ for $k \in \{1, 2, 3\}$. -/
theorem abs_coeffB_mul_sqrt_ten_lt_half {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    |coeffB k * Real.sqrt 10| < 1 / 2 := by
  obtain ⟨hpos, hlt⟩ := coeffB_mul_sqrt_ten_bounds hk
  rwa [abs_of_pos hpos]

private lemma coeffB_bounds {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    0 < coeffB k ∧ coeffB k < 1 / 2 := by
  obtain ⟨hpos, hlt⟩ := coeffB_mul_sqrt_ten_bounds hk
  have hs := sqrt_ten_pos
  have hgt1 : (1 : ℝ) < Real.sqrt 10 := by linarith [sqrt_ten_bounds.1]
  have hb_pos : 0 < coeffB k := (mul_pos_iff_of_pos_right hs).mp hpos
  refine ⟨hb_pos, ?_⟩
  nlinarith

/-- The error coefficient $|B_k|$ is strictly less than $1/2$ for $k \in \{1, 2, 3\}$. -/
theorem abs_coeffB_lt_half {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    |coeffB k| < 1 / 2 := by
  obtain ⟨hpos, hlt⟩ := coeffB_bounds hk
  rwa [abs_of_pos hpos]

/-- The $3 \times 3$ step-3 transition matrix for $(x_n, y_n, 1)^{\mathsf{T}}$. -/
def recMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![19, 60, 39], ![6, 19, 12], ![0, 0, 1]]

/-- Definitional unfolding of `recMatrix`. -/
lemma recMatrix_def :
    recMatrix = Matrix.of ![![19, 60, 39], ![6, 19, 12], ![0, 0, 1]] :=
  rfl

/-- The eigenbasis matrix $P$ diagonalizing `recMatrix`. -/
noncomputable def eigenMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.sqrt 10, -Real.sqrt 10, -1], ![1, 1, -1], ![0, 0, 2]]

/-- Definitional unfolding of `eigenMat`. -/
lemma eigenMat_def :
    eigenMat = Matrix.of ![![Real.sqrt 10, -Real.sqrt 10, -1], ![1, 1, -1], ![0, 0, 2]] :=
  rfl

/-- Eigenvalue relation $M P = P \mathrm{diag}(\varphi, \varphi^{-1}, 1)$. -/
theorem recMatrix_mul_eigenMat :
    recMatrix * eigenMat = eigenMat * Matrix.diagonal ![phiReal, phiReal⁻¹, 1] := by
  have hsq := sqrt_ten_sq
  rw [phiReal_inv, phiReal_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recMatrix_def, eigenMat_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith

private lemma recMatrix_pow_mul_eigenMat (n : ℕ) :
    recMatrix ^ n * eigenMat = eigenMat * Matrix.diagonal ![phiReal ^ n, phiReal⁻¹ ^ n, 1] := by
  induction n with
  | zero =>
      have hdiag : Matrix.diagonal (![1, 1, 1] : Fin 3 → ℝ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp [hdiag]
  | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, recMatrix_mul_eigenMat, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ]

private lemma eigenMat_mulVec_coeff (k : ℕ) :
    eigenMat.mulVec ![coeffA k, coeffB k, 1 / 2] = ![(solX k : ℝ), (solY k : ℝ), 1] := by
  have hs : Real.sqrt 10 ≠ 0 := sqrt_ten_pos.ne'
  have hsq := sqrt_ten_sq
  ext i
  fin_cases i <;>
    simp [eigenMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, coeffA_def, coeffB_def]
  · field_simp [hs]
    nlinarith
  · ring

private lemma recMatrix_pow_mulVec_sol {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (recMatrix ^ n).mulVec ![(solX k : ℝ), (solY k : ℝ), 1] =
      ![(solX (3 * n + k) : ℝ), (solY (3 * n + k) : ℝ), 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      have hidx : 3 * (n + 1) + k = (3 * n + k) + 3 := by omega
      have hge : 1 ≤ 3 * n + k := by omega
      rw [hidx, solX_add_three hge, solY_add_three hge]
      push_cast
      ext i
      fin_cases i <;>
        simp [recMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma sol_vec_eq_eigen_diag (k n : ℕ) :
    (recMatrix ^ n).mulVec ![(solX k : ℝ), (solY k : ℝ), 1] =
      (eigenMat * Matrix.diagonal ![phiReal ^ n, phiReal⁻¹ ^ n, 1]).mulVec
        ![coeffA k, coeffB k, 1 / 2] := by
  rw [← eigenMat_mulVec_coeff k, Matrix.mulVec_mulVec, recMatrix_pow_mul_eigenMat]

/-- Explicit Binet-type formula (`\label{explicita llarga}`) for $x_{3n+k}$. -/
theorem solX_three_mul_add_eq {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    (solX (3 * n + k) : ℝ) =
      coeffA k * Real.sqrt 10 * phiReal ^ n - coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n - 1 / 2 := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have h0 := congr_fun (recMatrix_pow_mulVec_sol hk1 n) 0
  rw [sol_vec_eq_eigen_diag k n] at h0
  simp [eigenMat_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three] at h0
  rw [inv_pow]
  linarith

/-- Explicit Binet-type formula (`\label{explicita llarga}`) for $y_{3n+k}$. -/
theorem solY_three_mul_add_eq {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    (solY (3 * n + k) : ℝ) =
      coeffA k * phiReal ^ n + coeffB k * phiReal⁻¹ ^ n - 1 / 2 := by
  have hk1 : 1 ≤ k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  have h1 := congr_fun (recMatrix_pow_mulVec_sol hk1 n) 1
  rw [sol_vec_eq_eigen_diag k n] at h1
  simp [eigenMat_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three] at h1
  rw [inv_pow]
  linarith

/-- **Proposition 3** (`\label{explicit}`): For $k \in \{1, 2, 3\}$ and $n \ge 0$ (in particular
$n \ge 1$), $x_{3n+k} = \lfloor A_k \sqrt{10}\,\varphi^n \rfloor$. -/
theorem solX_three_mul_add_eq_floor {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    solX (3 * n + k) = ⌊coeffA k * Real.sqrt 10 * phiReal ^ n⌋ := by
  symm
  rw [Int.floor_eq_iff]
  obtain ⟨hb_pos, hb_lt⟩ := coeffB_mul_sqrt_ten_bounds hk
  have hp_pos := phiReal_inv_pow_pos n
  have hp_le := phiReal_inv_pow_le_one n
  have hprod_pos : 0 < coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n := mul_pos hb_pos hp_pos
  have hprod_lt : coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n < 1 / 2 := by
    calc coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ n
        ≤ coeffB k * Real.sqrt 10 * 1 :=
          mul_le_mul_of_nonneg_left hp_le hb_pos.le
      _ < 1 / 2 := by linarith
  have hx := solX_three_mul_add_eq hk n
  constructor <;> linarith

/-- **Proposition 3** (`\label{explicit}`): For $k \in \{1, 2, 3\}$ and $n \ge 0$ (in particular
$n \ge 1$), $y_{3n+k} = \lfloor A_k \varphi^n \rfloor$. -/
theorem solY_three_mul_add_eq_floor {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℕ) :
    solY (3 * n + k) = ⌊coeffA k * phiReal ^ n⌋ := by
  symm
  rw [Int.floor_eq_iff]
  obtain ⟨hb_pos, hb_lt⟩ := coeffB_bounds hk
  have hp_pos := phiReal_inv_pow_pos n
  have hp_le := phiReal_inv_pow_le_one n
  have hprod_pos : 0 < coeffB k * phiReal⁻¹ ^ n := mul_pos hb_pos hp_pos
  have hprod_lt : coeffB k * phiReal⁻¹ ^ n < 1 / 2 := by
    calc coeffB k * phiReal⁻¹ ^ n
        ≤ coeffB k * 1 := mul_le_mul_of_nonneg_left hp_le hb_pos.le
      _ < 1 / 2 := by linarith
  have hy := solY_three_mul_add_eq hk n
  constructor <;> linarith

private lemma solX_nonneg_and_solY_nonneg :
    ∀ n : ℕ, 1 ≤ n → (0 : ℤ) ≤ solX n ∧ (0 : ℤ) ≤ solY n
  | 0, h => by omega
  | 1, _ => by simp [solX_one, solY_one]
  | 2, _ => by simp [solX_two, solY_two]
  | 3, _ => by simp [solX_three, solY_three]
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      obtain ⟨ihx, ihy⟩ := solX_nonneg_and_solY_nonneg (m + 1) hm1
      rw [solX_add_three hm1, solY_add_three hm1]
      constructor <;> linarith

private lemma solX_ge_id : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ≤ solX n
  | 0, h => by omega
  | 1, _ => by simp [solX_one]
  | 2, _ => by simp [solX_two]
  | 3, _ => by simp [solX_three]
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have ihx := solX_ge_id (m + 1) hm1
      have ihy := (solX_nonneg_and_solY_nonneg (m + 1) hm1).2
      rw [solX_add_three hm1]
      push_cast at ihx ⊢
      linarith

private lemma solX_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℤ) < solX n :=
  lt_of_lt_of_le (by exact_mod_cast hn) (solX_ge_id n hn)

private lemma tendsto_solY_div_solX_subseq {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    Tendsto (fun m : ℕ ↦ (solY (3 * m + k) : ℝ) / (solX (3 * m + k) : ℝ))
      atTop (nhds (1 / Real.sqrt 10)) := by
  have hA : 0 < coeffA k := coeffA_pos hk
  have hs : 0 < Real.sqrt 10 := sqrt_ten_pos
  have hphi : 0 < phiReal := phiReal_pos
  have hinv_t : Tendsto (fun m : ℕ ↦ phiReal⁻¹ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one phiReal_inv_nonneg phiReal_inv_lt_one
  have hinv2_t : Tendsto (fun m : ℕ ↦ (phiReal⁻¹ ^ 2) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ phiReal_inv_nonneg phiReal_inv_lt_one (by norm_num))
  have hnum : Tendsto
      (fun m : ℕ ↦ coeffA k + coeffB k * (phiReal⁻¹ ^ 2) ^ m - (1 / 2) * phiReal⁻¹ ^ m)
      atTop (nhds (coeffA k)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2_t)).sub
      (tendsto_const_nhds.mul hinv_t)
  have hden : Tendsto
      (fun m : ℕ ↦ coeffA k * Real.sqrt 10 - coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ 2) ^ m -
        (1 / 2) * phiReal⁻¹ ^ m)
      atTop (nhds (coeffA k * Real.sqrt 10)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv2_t)).sub
      (tendsto_const_nhds.mul hinv_t)
  have hdiv : Tendsto
      (fun m : ℕ ↦
        (coeffA k + coeffB k * (phiReal⁻¹ ^ 2) ^ m - (1 / 2) * phiReal⁻¹ ^ m) /
        (coeffA k * Real.sqrt 10 - coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ 2) ^ m -
          (1 / 2) * phiReal⁻¹ ^ m))
      atTop (nhds (coeffA k / (coeffA k * Real.sqrt 10))) :=
    hnum.div hden (mul_ne_zero hA.ne' hs.ne')
  have hlim_eq : coeffA k / (coeffA k * Real.sqrt 10) = 1 / Real.sqrt 10 := by
    field_simp [hA.ne', hs.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun m ↦ ?_
  rw [solX_three_mul_add_eq hk m, solY_three_mul_add_eq hk m]
  have hp_ne : phiReal ^ m ≠ 0 := (pow_pos hphi m).ne'
  have hmul_inv : phiReal ^ m * phiReal⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hphi.ne', one_pow]
  have hmul_inv2 : phiReal⁻¹ ^ m * phiReal⁻¹ ^ m = (phiReal⁻¹ ^ 2) ^ m := by
    rw [← mul_pow, sq]
  calc (coeffA k + coeffB k * (phiReal⁻¹ ^ 2) ^ m - 1 / 2 * phiReal⁻¹ ^ m) /
        (coeffA k * Real.sqrt 10 - coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ 2) ^ m -
          1 / 2 * phiReal⁻¹ ^ m)
      = ((coeffA k + coeffB k * (phiReal⁻¹ ^ 2) ^ m - 1 / 2 * phiReal⁻¹ ^ m) * phiReal ^ m) /
        ((coeffA k * Real.sqrt 10 - coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ 2) ^ m -
          1 / 2 * phiReal⁻¹ ^ m) * phiReal ^ m) := by
          rw [mul_div_mul_right _ _ hp_ne]
    _ = (coeffA k * phiReal ^ m + coeffB k * phiReal⁻¹ ^ m - 1 / 2) /
        (coeffA k * Real.sqrt 10 * phiReal ^ m -
          coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ m - 1 / 2) := by
          congr 1
          · calc (coeffA k + coeffB k * (phiReal⁻¹ ^ 2) ^ m - 1 / 2 * phiReal⁻¹ ^ m) * phiReal ^ m
                = coeffA k * phiReal ^ m +
                    coeffB k * (phiReal⁻¹ ^ m * (phiReal ^ m * phiReal⁻¹ ^ m)) -
                    1 / 2 * (phiReal ^ m * phiReal⁻¹ ^ m) := by
                    rw [← hmul_inv2]; ring
              _ = coeffA k * phiReal ^ m + coeffB k * phiReal⁻¹ ^ m - 1 / 2 := by
                    rw [hmul_inv]; ring
          · calc (coeffA k * Real.sqrt 10 - coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ 2) ^ m -
                    1 / 2 * phiReal⁻¹ ^ m) * phiReal ^ m
                = coeffA k * Real.sqrt 10 * phiReal ^ m -
                    coeffB k * Real.sqrt 10 * (phiReal⁻¹ ^ m * (phiReal ^ m * phiReal⁻¹ ^ m)) -
                    1 / 2 * (phiReal ^ m * phiReal⁻¹ ^ m) := by
                    rw [← hmul_inv2]; ring
              _ = coeffA k * Real.sqrt 10 * phiReal ^ m -
                    coeffB k * Real.sqrt 10 * phiReal⁻¹ ^ m - 1 / 2 := by
                    rw [hmul_inv]; ring

/-- **Proposition 4** (`\label{limit}`): $\lim_{n \to \infty} y_n / x_n = 1 / \sqrt{10}$. -/
theorem tendsto_solY_div_solX :
    Tendsto (fun n ↦ (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ))
      atTop (nhds (1 / Real.sqrt 10)) := by
  have hsub := fun {k : ℕ} (hk : k ∈ ({1, 2, 3} : Set ℕ)) ↦
    Metric.tendsto_atTop.mp (tendsto_solY_div_solX_subseq hk)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hsub (by simp : (1 : ℕ) ∈ ({1, 2, 3} : Set ℕ)) ε hε
  obtain ⟨N2, hN2⟩ := hsub (by simp : (2 : ℕ) ∈ ({1, 2, 3} : Set ℕ)) ε hε
  obtain ⟨N3, hN3⟩ := hsub (by simp : (3 : ℕ) ∈ ({1, 2, 3} : Set ℕ)) ε hε
  refine ⟨3 * max N1 (max N2 N3), fun n hn ↦ ?_⟩
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hdiv : n + 1 = 3 * (n / 3) + (n % 3 + 1) := by omega
  rw [hdiv]
  rcases hmod with h0 | h1 | h2
  · rw [h0]
    exact hN1 (n / 3) (by omega)
  · rw [h1]
    exact hN2 (n / 3) (by omega)
  · rw [h2]
    exact hN3 (n / 3) (by omega)

/-- **Proposition 4** (`\label{limit}`): $\lim_{n \to \infty} x_n / y_n = \sqrt{10}$. -/
theorem tendsto_solX_div_solY :
    Tendsto (fun n ↦ (solX (n + 1) : ℝ) / (solY (n + 1) : ℝ))
      atTop (nhds (Real.sqrt 10)) := by
  have hs : Real.sqrt 10 ≠ 0 := sqrt_ten_pos.ne'
  have hinv := tendsto_solY_div_solX.inv₀ (one_div_ne_zero hs)
  rw [one_div, inv_inv] at hinv
  refine hinv.congr fun n ↦ ?_
  simp [inv_div]

private lemma tendsto_one_div_solX :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (solX (n + 1) : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hx_ge : ((n + 1 : ℕ) : ℝ) ≤ (solX (n + 1) : ℝ) := by
    exact_mod_cast solX_ge_id (n + 1) (by omega)
  have hx_pos : (0 : ℝ) < (solX (n + 1) : ℝ) := by
    exact_mod_cast solX_pos (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hx_pos), div_lt_iff₀ hx_pos]
  have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have h2 : (N : ℝ) ≤ (solX (n + 1) : ℝ) :=
    le_trans (by exact_mod_cast (by omega : N ≤ n + 1)) hx_ge
  nlinarith

/-- **Proposition 4** (`\label{limit}`):
$\lim_{n \to \infty} (y_n + 1) / (x_n + 1) = 1 / \sqrt{10}$. -/
theorem tendsto_solY_add_one_div_solX_add_one :
    Tendsto (fun n ↦ ((solY (n + 1) : ℝ) + 1) / ((solX (n + 1) : ℝ) + 1))
      atTop (nhds (1 / Real.sqrt 10)) := by
  have hnum : Tendsto (fun n ↦ (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ) +
      1 / (solX (n + 1) : ℝ)) atTop (nhds (1 / Real.sqrt 10 + 0)) :=
    tendsto_solY_div_solX.add tendsto_one_div_solX
  have hden : Tendsto (fun n ↦ (1 : ℝ) + 1 / (solX (n + 1) : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_solX
  have hq := hnum.div hden (by norm_num)
  simp only [add_zero, div_one] at hq
  refine hq.congr fun n ↦ ?_
  simp only [Pi.div_apply]
  have hx_ne : (solX (n + 1) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (solX (n + 1) : ℝ) := by exact_mod_cast solX_pos (by omega)
    exact this.ne'
  have hx1_ne : (solX (n + 1) : ℝ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (solX (n + 1) : ℝ) := by exact_mod_cast solX_pos (by omega)
    linarith
  field_simp [hx_ne, hx1_ne]

private def crossGamma (n : ℕ) : ℤ :=
  solX n * solY (n + 1) - solX (n + 1) * solY n

private lemma crossGamma_one : crossGamma 1 = 4 := by
  simp [crossGamma, solX_one, solY_one, solX_two, solY_two]

private lemma crossGamma_two : crossGamma 2 = 6 := by
  simp [crossGamma, solX_two, solY_two, solX_three, solY_three]

private lemma crossGamma_three : crossGamma 3 = 45 := by
  have hx4 : solX 4 = 175 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solX_add_three (by omega), solX_one, solY_one]
    norm_num
  have hy4 : solY 4 = 55 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solY_add_three (by omega), solX_one, solY_one]
    norm_num
  simp [crossGamma, solX_three, solY_three, hx4, hy4]

private lemma crossGamma_add_three {n : ℕ} (hn : 1 ≤ n) :
    crossGamma (n + 3) =
      crossGamma n + 6 * (solX (n + 1) - solX n) + 21 * (solY (n + 1) - solY n) := by
  simp only [crossGamma]
  rw [show n + 3 + 1 = (n + 1) + 3 by omega,
    solX_add_three hn, solY_add_three hn,
    solX_add_three (by omega : 1 ≤ n + 1), solY_add_three (by omega : 1 ≤ n + 1)]
  ring

private lemma solX_lt_succ_and_solY_lt_succ :
    ∀ n : ℕ, 1 ≤ n → solX n < solX (n + 1) ∧ solY n < solY (n + 1)
  | 0, h => by omega
  | 1, _ => by simp [solX_one, solY_one, solX_two, solY_two]
  | 2, _ => by simp [solX_two, solY_two, solX_three, solY_three]
  | 3, _ => by
      have hx4 : solX 4 = 175 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, solX_add_three (by omega), solX_one, solY_one]
        norm_num
      have hy4 : solY 4 = 55 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, solY_add_three (by omega), solX_one, solY_one]
        norm_num
      simp [solX_three, solY_three, hx4, hy4]
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      obtain ⟨ihx, ihy⟩ := solX_lt_succ_and_solY_lt_succ (m + 1) hm1
      rw [show m + 4 + 1 = (m + 2) + 3 by omega,
        solX_add_three hm1, solY_add_three hm1,
        solX_add_three (by omega : 1 ≤ m + 2), solY_add_three (by omega : 1 ≤ m + 2)]
      constructor <;> linarith

private lemma crossGamma_pos : ∀ n : ℕ, 1 ≤ n → 0 < crossGamma n
  | 0, h => by omega
  | 1, _ => by simp [crossGamma_one]
  | 2, _ => by simp [crossGamma_two]
  | 3, _ => by simp [crossGamma_three]
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have ih := crossGamma_pos (m + 1) hm1
      obtain ⟨hx_lt, hy_lt⟩ := solX_lt_succ_and_solY_lt_succ (m + 1) hm1
      rw [crossGamma_add_three hm1]
      linarith

/-- **Proposition 4** (`\label{limit}`): The sequence $n \mapsto y_{n+1} / x_{n+1}$ is strictly
increasing. -/
theorem strictMono_solY_div_solX :
    StrictMono (fun n ↦ (solY (n + 1) : ℝ) / (solX (n + 1) : ℝ)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hx1 : (0 : ℝ) < (solX (n + 1) : ℝ) := by exact_mod_cast solX_pos (by omega)
  have hx2 : (0 : ℝ) < (solX (n + 2) : ℝ) := by exact_mod_cast solX_pos (by omega)
  rw [div_lt_div_iff₀ hx1 hx2]
  have hg : (0 : ℝ) < (crossGamma (n + 1) : ℝ) := by
    exact_mod_cast crossGamma_pos (n + 1) (by omega)
  simp only [crossGamma, Int.cast_sub, Int.cast_mul] at hg
  linarith

private def crossDelta (n : ℕ) : ℤ :=
  (solX (n + 1) - solX n) - (solY (n + 1) - solY n) - crossGamma n

private lemma crossDelta_one : crossDelta 1 = 7 := by
  simp [crossDelta, crossGamma_one, solX_one, solY_one, solX_two, solY_two]

private lemma crossDelta_two : crossDelta 2 = 7 := by
  simp [crossDelta, crossGamma_two, solX_two, solY_two, solX_three, solY_three]

private lemma crossDelta_three : crossDelta 3 = 48 := by
  have hx4 : solX 4 = 175 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solX_add_three (by omega), solX_one, solY_one]
    norm_num
  have hy4 : solY 4 = 55 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, solY_add_three (by omega), solX_one, solY_one]
    norm_num
  simp [crossDelta, crossGamma_three, solX_three, solY_three, hx4, hy4]

private lemma crossDelta_add_three {n : ℕ} (hn : 1 ≤ n) :
    crossDelta (n + 3) =
      crossDelta n + 6 * (solX (n + 1) - solX n) + 21 * (solY (n + 1) - solY n) := by
  simp only [crossDelta]
  rw [crossGamma_add_three hn,
    show n + 3 + 1 = (n + 1) + 3 by omega,
    solX_add_three hn, solY_add_three hn,
    solX_add_three (by omega : 1 ≤ n + 1), solY_add_three (by omega : 1 ≤ n + 1)]
  ring

private lemma crossDelta_pos : ∀ n : ℕ, 1 ≤ n → 0 < crossDelta n
  | 0, h => by omega
  | 1, _ => by simp [crossDelta_one]
  | 2, _ => by simp [crossDelta_two]
  | 3, _ => by simp [crossDelta_three]
  | m + 4, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have ih := crossDelta_pos (m + 1) hm1
      obtain ⟨hx_lt, hy_lt⟩ := solX_lt_succ_and_solY_lt_succ (m + 1) hm1
      rw [crossDelta_add_three hm1]
      linarith

/-- **Proposition 4** (`\label{limit}`): The sequence $n \mapsto (y_{n+1} + 1) / (x_{n+1} + 1)$ is
strictly decreasing. -/
theorem strictAnti_solY_add_one_div_solX_add_one :
    StrictAnti (fun n ↦ ((solY (n + 1) : ℝ) + 1) / ((solX (n + 1) : ℝ) + 1)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hx1 : (0 : ℝ) < (solX (n + 1) : ℝ) + 1 := by
    have : (0 : ℝ) < (solX (n + 1) : ℝ) := by exact_mod_cast solX_pos (by omega)
    linarith
  have hx2 : (0 : ℝ) < (solX (n + 2) : ℝ) + 1 := by
    have : (0 : ℝ) < (solX (n + 2) : ℝ) := by exact_mod_cast solX_pos (by omega)
    linarith
  rw [div_lt_div_iff₀ hx2 hx1]
  have hd : (0 : ℝ) < (crossDelta (n + 1) : ℝ) := by
    exact_mod_cast crossDelta_pos (n + 1) (by omega)
  simp only [crossDelta, crossGamma, Int.cast_sub, Int.cast_mul] at hd
  linarith

end Papers.arxiv_2103_05306
