module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# Skew-Circulant Matrices, Gram Forms, and Associated Metrics

This module formalizes the `4 × 4` right skew-circulant matrix algebra and pointwise bilinear
forms of Section 2 (``) of Iva Dokuzova, *Curvature properties of Riemannian manifolds
with skew-circulant structures* (`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.skewCirculantMatrix` and `skewCirculantMatrix_pow_four`: the `4 × 4`
  right skew-circulant structure matrix `(Sᵢʲ)` (`\eqref{S}`) and `S⁴ = -1` (`\eqref{q4}`).
* `Papers.arxiv_2108_04569.skewCirculantGram` and `skewCirculantGramInv`: the metric Gram
  matrix `(gᵢⱼ)` (`\eqref{metricg}`) and its inverse `(gⁱʲ)` (`\eqref{g-obr}`), with
  `det_skewCirculantGram`, `inv_skewCirculantGram`, and `posDef_skewCirculantGram_iff`.
* `Papers.arxiv_2108_04569.assocSkewCirculantGram` and `assocSkewCirculantGramInv`: the
  associated metric matrix `(g̃ᵢⱼ)` (`\eqref{g-tilde}`) and its inverse `(g̃ⁱʲ)` (`\eqref{f-obr}`),
  with `det_assocSkewCirculantGram`, `inv_assocSkewCirculantGram`, and
  `exists_pos_and_neg_dotProduct_assocSkewCirculantGram`.
* `Papers.arxiv_2108_04569.IsSkewCirculantFrame` and `Papers.arxiv_2108_04569.assocMetric`:
  right skew-circulant frames and the associated symmetric bilinear form
  `g̃(x, y) = ⟪x, S y⟫ + ⟪S x, y⟫` (`\eqref{metricf}`), represented by `S - S³` with
  `(S - S³)² = 2 • id`, metric trace `0`, nondegeneracy, and strict indefiniteness.

## Source correspondence

* Section `sec:1` (`\eqref{S}`, `\eqref{q4}`, `\eqref{2.1}`, `\eqref{metricg}`, `\eqref{metricf}`,
  `\eqref{g-tilde}`) and Section `sec:2` (`\eqref{g-obr}`, `\eqref{f-obr}`).

## Formalization Notes

None.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

/-! ### Right skew-circulant `4 × 4` matrices -/

/-- The canonical `4 × 4` right skew-circulant structure matrix with superdiagonal ones and
bottom-left entry `-1`. -/
def skewCirculantMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0]]

/-- Unfolded matrix literal definition of `skewCirculantMatrix`. -/
theorem skewCirculantMatrix_def : skewCirculantMatrix =
    Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0]] := by rfl

@[simp, grind =] theorem skewCirculantMatrix_apply (i j : Fin 4) : skewCirculantMatrix i j =
    (![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) i j := by
  rfl

/-- `skewCirculantMatrix` is orthogonal on the left. -/
theorem skewCirculantMatrix_transpose_mul_self :
    skewCirculantMatrixᵀ * skewCirculantMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `skewCirculantMatrix` is orthogonal on the right. -/
theorem skewCirculantMatrix_mul_transpose_self :
    skewCirculantMatrix * skewCirculantMatrixᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The fourth power of `skewCirculantMatrix` is `-1`. -/
theorem skewCirculantMatrix_pow_four : skewCirculantMatrix ^ 4 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four]

/-- The determinant of `skewCirculantMatrix` equals `1`. -/
@[simp] theorem det_skewCirculantMatrix : skewCirculantMatrix.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

/-- The symmetric `4 × 4` right skew-circulant Gram matrix with parameters `A` and `B`. -/
def skewCirculantGram (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![A, B, 0, -B], ![B, A, B, 0], ![0, B, A, B], ![-B, 0, B, A]]

/-- Unfolded matrix literal definition of `skewCirculantGram`. -/
theorem skewCirculantGram_def (A B : ℝ) : skewCirculantGram A B =
    Matrix.of ![![A, B, 0, -B], ![B, A, B, 0], ![0, B, A, B], ![-B, 0, B, A]] := by rfl

@[simp, grind =] theorem skewCirculantGram_apply (A B : ℝ) (i j : Fin 4) :
    skewCirculantGram A B i j = (![![A, B, 0, -B], ![B, A, B, 0], ![0, B, A, B], ![-B, 0, B, A]] :
      Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- `skewCirculantGram A B` is symmetric. -/
theorem isSymm_skewCirculantGram (A B : ℝ) : (skewCirculantGram A B).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem transpose_skewCirculantGram (A B : ℝ) :
    (skewCirculantGram A B)ᵀ = skewCirculantGram A B := isSymm_skewCirculantGram A B

/-- `skewCirculantGram A B` is Hermitian over `ℝ`. -/
theorem isHermitian_skewCirculantGram (A B : ℝ) : (skewCirculantGram A B).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- The determinant of `skewCirculantGram A B` is `(A ^ 2 - 2 * B ^ 2) ^ 2`. -/
theorem det_skewCirculantGram (A B : ℝ) :
    (skewCirculantGram A B).det = (A ^ 2 - 2 * B ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]; ring

/-- Explicit inverse matrix candidate for `skewCirculantGram A B`. -/
def skewCirculantGramInv (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (A ^ 2 - 2 * B ^ 2)) •
    Matrix.of ![![A, -B, 0, B], ![-B, A, -B, 0], ![0, -B, A, -B], ![B, 0, -B, A]]

/-- Unfolded definition of `skewCirculantGramInv`. -/
theorem skewCirculantGramInv_def (A B : ℝ) : skewCirculantGramInv A B = (1 / (A ^ 2 - 2 * B ^ 2)) •
    Matrix.of ![![A, -B, 0, B], ![-B, A, -B, 0], ![0, -B, A, -B], ![B, 0, -B, A]] := by rfl

@[simp, grind =] theorem skewCirculantGramInv_apply (A B : ℝ) (i j : Fin 4) :
    skewCirculantGramInv A B i j = (1 / (A ^ 2 - 2 * B ^ 2)) *
      (![![A, -B, 0, B], ![-B, A, -B, 0], ![0, -B, A, -B], ![B, 0, -B, A]] :
        Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- `skewCirculantGramInv A B` is symmetric. -/
theorem isSymm_skewCirculantGramInv (A B : ℝ) : (skewCirculantGramInv A B).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Right-inverse identity for `skewCirculantGram` and `skewCirculantGramInv`. -/
theorem skewCirculantGram_mul_skewCirculantGramInv {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    skewCirculantGram A B * skewCirculantGramInv A B = 1 := by
  rw [skewCirculantGramInv_def, Matrix.mul_smul]
  have hadj : skewCirculantGram A B *
      Matrix.of ![![A, -B, 0, B], ![-B, A, -B, 0], ![0, -B, A, -B], ![B, 0, -B, A]] =
      (A ^ 2 - 2 * B ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hadj, smul_smul, one_div_mul_cancel h, one_smul]

/-- Left-inverse identity for `skewCirculantGramInv` and `skewCirculantGram`. -/
theorem skewCirculantGramInv_mul_skewCirculantGram {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    skewCirculantGramInv A B * skewCirculantGram A B = 1 := by
  rw [skewCirculantGramInv_def, Matrix.smul_mul]
  have hadj : Matrix.of ![![A, -B, 0, B], ![-B, A, -B, 0], ![0, -B, A, -B], ![B, 0, -B, A]] *
      skewCirculantGram A B = (A ^ 2 - 2 * B ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hadj, smul_smul, one_div_mul_cancel h, one_smul]

/-- Nonsingular inverse of `skewCirculantGram A B` when `A ^ 2 - 2 * B ^ 2 ≠ 0`. -/
theorem inv_skewCirculantGram {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    (skewCirculantGram A B)⁻¹ = skewCirculantGramInv A B :=
  Matrix.inv_eq_left_inv (skewCirculantGramInv_mul_skewCirculantGram h)

private theorem dotProduct_skewCirculantGram_mulVec (A B : ℝ) (v : Fin 4 → ℝ) :
    dotProduct v (skewCirculantGram A B *ᵥ v) =
      (A + Real.sqrt 2 * B) *
          ((Real.sqrt 2 / 2 * v 0 + (v 1 - v 3) / 2) ^ 2 +
            ((v 1 + v 3) / 2 + Real.sqrt 2 / 2 * v 2) ^ 2) +
        (A - Real.sqrt 2 * B) *
          ((Real.sqrt 2 / 2 * v 0 - (v 1 - v 3) / 2) ^ 2 +
            (-(v 1 + v 3) / 2 + Real.sqrt 2 / 2 * v 2) ^ 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [dotProduct, mulVec, Fin.sum_univ_four, skewCirculantGram_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-(B * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 - v 0 * v 3)) -
    A * (v 0 ^ 2 + v 2 ^ 2) / 2) * hsq

private theorem dotProduct_skewCirculantGram_eigvec (A B c : ℝ) (hc : c ^ 2 = 1) :
    dotProduct ![Real.sqrt 2, c, 0, -c]
        (skewCirculantGram A B *ᵥ ![Real.sqrt 2, c, 0, -c]) =
      4 * (A + c * Real.sqrt 2 * B) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, mulVec, Fin.sum_univ_four, skewCirculantGram_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination A * hsq + 2 * A * hc

/-- `skewCirculantGram A B` is positive definite if and only if `√2 * |B| < A`. -/
theorem posDef_skewCirculantGram_iff (A B : ℝ) :
    (skewCirculantGram A B).PosDef ↔ Real.sqrt 2 * |B| < A := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hp := hpos (x := ![Real.sqrt 2, 1, 0, -1]) (fun h0 ↦ by simpa using congrFun h0 1)
    have hn := hpos (x := ![Real.sqrt 2, -1, 0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
    have eq_pos := dotProduct_skewCirculantGram_eigvec A B 1 (by norm_num)
    have eq_neg := dotProduct_skewCirculantGram_eigvec A B (-1) (by norm_num)
    simp only [star_trivial] at hp hn
    simp only [one_mul, neg_neg, neg_one_mul] at eq_pos eq_neg
    rw [eq_pos] at hp; rw [eq_neg] at hn
    rcases le_or_gt 0 B with hB | hB
    · rw [abs_of_nonneg hB]; linarith
    · rw [abs_of_neg hB]; linarith
  · intro hAB
    refine ⟨isHermitian_skewCirculantGram A B, fun v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.mp
      (by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] : |Real.sqrt 2 * B| < A)
    have hp : 0 < A + Real.sqrt 2 * B := by linarith
    have hn : 0 < A - Real.sqrt 2 * B := by linarith
    set u1 : ℝ := (Real.sqrt 2 / 2 * v 0 + (v 1 - v 3) / 2) ^ 2 +
      ((v 1 + v 3) / 2 + Real.sqrt 2 / 2 * v 2) ^ 2
    set u2 : ℝ := (Real.sqrt 2 / 2 * v 0 - (v 1 - v 3) / 2) ^ 2 +
      (-(v 1 + v 3) / 2 + Real.sqrt 2 / 2 * v 2) ^ 2
    have hu1 : 0 ≤ u1 := by positivity
    have hu2 : 0 ≤ u2 := by positivity
    have hsum : u1 + u2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      dsimp only [u1, u2]; linear_combination ((v 0 ^ 2 + v 2 ^ 2) / 2) * hsq
    have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      by_contra hle; push Not at hle
      have s0 := sq_nonneg (v 0); have s1 := sq_nonneg (v 1)
      have s2 := sq_nonneg (v 2); have s3 := sq_nonneg (v 3)
      have h0 : v 0 = 0 := by nlinarith
      have h1' : v 1 = 0 := by nlinarith
      have h2' : v 2 = 0 := by nlinarith
      have h3' : v 3 = 0 := by nlinarith
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    have hu12 : 0 < u1 + u2 := by linarith
    rw [star_trivial, dotProduct_skewCirculantGram_mulVec]
    change 0 < (A + Real.sqrt 2 * B) * u1 + (A - Real.sqrt 2 * B) * u2
    let m := min (A + Real.sqrt 2 * B) (A - Real.sqrt 2 * B)
    calc
      0 < m * (u1 + u2) := mul_pos (lt_min hp hn) hu12
      _ = m * u1 + m * u2 := mul_add m u1 u2
      _ ≤ (A + Real.sqrt 2 * B) * u1 + (A - Real.sqrt 2 * B) * u2 :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hu1)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hu2)

/-- Positive-definiteness of `skewCirculantGram A B` under `0 < B` and `√2 * B < A`. -/
theorem posDef_skewCirculantGram_of_pos {A B : ℝ} (hB : 0 < B) (hAB : Real.sqrt 2 * B < A) :
    (skewCirculantGram A B).PosDef := by rw [posDef_skewCirculantGram_iff, abs_of_pos hB]; exact hAB

/-- Positive-definiteness of `skewCirculantGram A 0` when `0 < A`. -/
theorem posDef_skewCirculantGram_zero {A : ℝ} (hA : 0 < A) : (skewCirculantGram A 0).PosDef := by
  rw [posDef_skewCirculantGram_iff]; simpa using hA

/-- The `4 × 4` right skew-circulant Gram matrix of the associated metric `g̃`. -/
def assocSkewCirculantGram (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2 * B, A, 0, -A], ![A, 2 * B, A, 0], ![0, A, 2 * B, A], ![-A, 0, A, 2 * B]]

/-- Unfolded matrix literal definition of `assocSkewCirculantGram`. -/
theorem assocSkewCirculantGram_def (A B : ℝ) : assocSkewCirculantGram A B =
    Matrix.of ![![2 * B, A, 0, -A], ![A, 2 * B, A, 0], ![0, A, 2 * B, A], ![-A, 0, A, 2 * B]] := by
  rfl

@[simp, grind =]
theorem assocSkewCirculantGram_apply (A B : ℝ) (i j : Fin 4) : assocSkewCirculantGram A B i j =
    (![![2 * B, A, 0, -A], ![A, 2 * B, A, 0], ![0, A, 2 * B, A], ![-A, 0, A, 2 * B]] :
      Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- `assocSkewCirculantGram A B` coincides with `skewCirculantGram (2 * B) A`. -/
theorem assocSkewCirculantGram_eq_skewCirculantGram (A B : ℝ) :
    assocSkewCirculantGram A B = skewCirculantGram (2 * B) A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `assocSkewCirculantGram A B` is symmetric. -/
theorem isSymm_assocSkewCirculantGram (A B : ℝ) : (assocSkewCirculantGram A B).IsSymm := by
  rw [assocSkewCirculantGram_eq_skewCirculantGram]; exact isSymm_skewCirculantGram (2 * B) A

@[simp]
theorem transpose_assocSkewCirculantGram (A B : ℝ) :
    (assocSkewCirculantGram A B)ᵀ = assocSkewCirculantGram A B := isSymm_assocSkewCirculantGram A B

/-- `assocSkewCirculantGram A B` is Hermitian over `ℝ`. -/
theorem isHermitian_assocSkewCirculantGram (A B : ℝ) :
    (assocSkewCirculantGram A B).IsHermitian := by simp [Matrix.IsHermitian]

/-- The determinant of `assocSkewCirculantGram A B` is `4 * (A ^ 2 - 2 * B ^ 2) ^ 2`. -/
theorem det_assocSkewCirculantGram (A B : ℝ) :
    (assocSkewCirculantGram A B).det = 4 * (A ^ 2 - 2 * B ^ 2) ^ 2 := by
  rw [assocSkewCirculantGram_eq_skewCirculantGram, det_skewCirculantGram]; ring

/-- Explicit inverse matrix candidate for `assocSkewCirculantGram A B`. -/
def assocSkewCirculantGramInv (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (2 * (A ^ 2 - 2 * B ^ 2))) •
    Matrix.of ![![-2 * B, A, 0, -A], ![A, -2 * B, A, 0], ![0, A, -2 * B, A], ![-A, 0, A, -2 * B]]

/-- Unfolded definition of `assocSkewCirculantGramInv`. -/
theorem assocSkewCirculantGramInv_def (A B : ℝ) : assocSkewCirculantGramInv A B =
    (1 / (2 * (A ^ 2 - 2 * B ^ 2))) • Matrix.of
      ![![-2 * B, A, 0, -A], ![A, -2 * B, A, 0], ![0, A, -2 * B, A], ![-A, 0, A, -2 * B]] := by rfl

@[simp, grind =]
theorem assocSkewCirculantGramInv_apply (A B : ℝ) (i j : Fin 4) :
    assocSkewCirculantGramInv A B i j = (1 / (2 * (A ^ 2 - 2 * B ^ 2))) *
      (![![-2 * B, A, 0, -A], ![A, -2 * B, A, 0], ![0, A, -2 * B, A], ![-A, 0, A, -2 * B]] :
        Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- `assocSkewCirculantGramInv A B` coincides with `skewCirculantGramInv (2 * B) A`. -/
theorem assocSkewCirculantGramInv_eq_skewCirculantGramInv (A B : ℝ) :
    assocSkewCirculantGramInv A B = skewCirculantGramInv (2 * B) A := by
  have hdiv : (1 : ℝ) / ((2 * B) ^ 2 - 2 * A ^ 2) = -(1 / (2 * (A ^ 2 - 2 * B ^ 2))) := by
    rw [show (2 * B) ^ 2 - 2 * A ^ 2 = -(2 * (A ^ 2 - 2 * B ^ 2)) by ring, div_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hdiv]

/-- `assocSkewCirculantGramInv A B` is symmetric. -/
theorem isSymm_assocSkewCirculantGramInv (A B : ℝ) : (assocSkewCirculantGramInv A B).IsSymm := by
  rw [assocSkewCirculantGramInv_eq_skewCirculantGramInv]
  exact isSymm_skewCirculantGramInv (2 * B) A

/-- Right-inverse identity for `assocSkewCirculantGram` and `assocSkewCirculantGramInv`. -/
theorem assocSkewCirculantGram_mul_assocSkewCirculantGramInv {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    assocSkewCirculantGram A B * assocSkewCirculantGramInv A B = 1 := by
  rw [assocSkewCirculantGram_eq_skewCirculantGram,
    assocSkewCirculantGramInv_eq_skewCirculantGramInv]
  exact skewCirculantGram_mul_skewCirculantGramInv (by intro h0; apply h; linarith)

/-- Left-inverse identity for `assocSkewCirculantGramInv` and `assocSkewCirculantGram`. -/
theorem assocSkewCirculantGramInv_mul_assocSkewCirculantGram {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    assocSkewCirculantGramInv A B * assocSkewCirculantGram A B = 1 := by
  rw [assocSkewCirculantGram_eq_skewCirculantGram,
    assocSkewCirculantGramInv_eq_skewCirculantGramInv]
  exact skewCirculantGramInv_mul_skewCirculantGram (by intro h0; apply h; linarith)

/-- Nonsingular inverse of `assocSkewCirculantGram A B` when `A ^ 2 - 2 * B ^ 2 ≠ 0`. -/
theorem inv_assocSkewCirculantGram {A B : ℝ} (h : A ^ 2 - 2 * B ^ 2 ≠ 0) :
    (assocSkewCirculantGram A B)⁻¹ = assocSkewCirculantGramInv A B :=
  Matrix.inv_eq_left_inv (assocSkewCirculantGramInv_mul_assocSkewCirculantGram h)

/-- Whenever `0 < A ^ 2 - 2 * B ^ 2`, the quadratic form of `assocSkewCirculantGram A B` is
strictly indefinite, taking both strictly positive and strictly negative values. -/
theorem exists_pos_and_neg_dotProduct_assocSkewCirculantGram {A B : ℝ}
    (h : 0 < A ^ 2 - 2 * B ^ 2) :
    (∃ v : Fin 4 → ℝ, 0 < dotProduct v (assocSkewCirculantGram A B *ᵥ v)) ∧
      (∃ w : Fin 4 → ℝ, dotProduct w (assocSkewCirculantGram A B *ᵥ w) < 0) := by
  let vPos : Fin 4 → ℝ := ![Real.sqrt 2, 1, 0, -1]
  let vNeg : Fin 4 → ℝ := ![Real.sqrt 2, -1, 0, 1]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hqPos : dotProduct vPos (assocSkewCirculantGram A B *ᵥ vPos) =
      4 * (2 * B + Real.sqrt 2 * A) := by
    simpa [vPos, assocSkewCirculantGram_eq_skewCirculantGram] using
      dotProduct_skewCirculantGram_eigvec (2 * B) A 1 (by norm_num)
  have hqNeg : dotProduct vNeg (assocSkewCirculantGram A B *ᵥ vNeg) =
      4 * (2 * B - Real.sqrt 2 * A) := by
    simpa [vNeg, assocSkewCirculantGram_eq_skewCirculantGram, sub_eq_add_neg] using
      dotProduct_skewCirculantGram_eigvec (2 * B) A (-1) (by norm_num)
  have hprod : (2 * B + Real.sqrt 2 * A) * (2 * B - Real.sqrt 2 * A) < 0 := by
    have hp : (2 * B + Real.sqrt 2 * A) * (2 * B - Real.sqrt 2 * A) =
        -2 * (A ^ 2 - 2 * B ^ 2) := by linear_combination -(A ^ 2) * hsq
    linarith
  rcases mul_neg_iff.mp hprod with ⟨hp1, hn1⟩ | ⟨hn1, hp1⟩
  · exact ⟨⟨vPos, by linarith⟩, ⟨vNeg, by linarith⟩⟩
  · exact ⟨⟨vNeg, by linarith⟩, ⟨vPos, by linarith⟩⟩

/-! ### Pointwise skew-circulant frames and associated bilinear form -/

section Pointwise

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A basis `b : Module.Basis (Fin 4) ℝ W` is a right skew-circulant frame for `S : W →L[ℝ] W`
when `S (b 0) = -b 3`, `S (b 1) = b 0`, `S (b 2) = b 1`, and `S (b 3) = b 2`. -/
def IsSkewCirculantFrame (S : W →L[ℝ] W) (b : Module.Basis (Fin 4) ℝ W) : Prop :=
  S (b 0) = -b 3 ∧ S (b 1) = b 0 ∧ S (b 2) = b 1 ∧ S (b 3) = b 2

/-- Unfolded definition of `IsSkewCirculantFrame`. -/
theorem isSkewCirculantFrame_def (S : W →L[ℝ] W) (b : Module.Basis (Fin 4) ℝ W) :
    IsSkewCirculantFrame S b =
      (S (b 0) = -b 3 ∧ S (b 1) = b 0 ∧ S (b 2) = b 1 ∧ S (b 3) = b 2) := by rfl

@[simp, grind =]
theorem isSkewCirculantFrame_iff (S : W →L[ℝ] W) (b : Module.Basis (Fin 4) ℝ W) :
    IsSkewCirculantFrame S b ↔
      S (b 0) = -b 3 ∧ S (b 1) = b 0 ∧ S (b 2) = b 1 ∧ S (b 3) = b 2 := by rfl

/-- `b` is a right skew-circulant frame for `S` if and only if the matrix of `S` in `b` equals
`skewCirculantMatrix`. -/
theorem isSkewCirculantFrame_iff_toMatrix (S : W →L[ℝ] W) (b : Module.Basis (Fin 4) ℝ W) :
    IsSkewCirculantFrame S b ↔ LinearMap.toMatrix b b S.toLinearMap = skewCirculantMatrix := by
  classical
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    fin_cases j <;> fin_cases i <;> simp [h0, h1, h2, h3]
  · intro hmat
    have hcol (j : Fin 4) : S (b j) = ∑ i : Fin 4, skewCirculantMatrix i j • b i := by
      refine (b.sum_repr (S (b j))).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hij := congrFun (congrFun hmat i) j
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe] at hij; rw [hij]
    exact ⟨by simpa [Fin.sum_univ_four] using hcol 0,
      by simpa [Fin.sum_univ_four] using hcol 1,
      by simpa [Fin.sum_univ_four] using hcol 2,
      by simpa [Fin.sum_univ_four] using hcol 3⟩

/-- Any inner product space admitting a skew-circulant frame is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_of_exists_isSkewCirculantFrame {S : W →L[ℝ] W}
    (h : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame S b) :
    FiniteDimensional ℝ W := by
  rcases h with ⟨b, -⟩; exact Module.Basis.finiteDimensional_of_finite b

/-- Any inner product space admitting a skew-circulant frame has real dimension `4`. -/
theorem finrank_eq_four_of_exists_isSkewCirculantFrame {S : W →L[ℝ] W}
    (h : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame S b) :
    Module.finrank ℝ W = 4 := by
  rcases h with ⟨b, -⟩; simpa using Module.finrank_eq_card_basis b

/-- If `S` admits a right skew-circulant frame, its fourth iterate is `-x` on every vector `x`. -/
theorem IsSkewCirculantFrame.apply_four {S : W →L[ℝ] W} {b : Module.Basis (Fin 4) ℝ W}
    (h : IsSkewCirculantFrame S b) (x : W) : S (S (S (S x))) = -x := by
  rcases h with ⟨h0, h1, h2, h3⟩
  have hlin :
      ((S.comp S).comp (S.comp S)).toLinearMap = (-ContinuousLinearMap.id ℝ W).toLinearMap := by
    refine b.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1, h2, h3]
  exact congrArg (fun L : W →ₗ[ℝ] W ↦ L x) hlin

/-- If `S` admits a right skew-circulant frame, its fourth power as a continuous linear map is
`-id`. -/
theorem IsSkewCirculantFrame.comp_four_eq_neg_id {S : W →L[ℝ] W} {b : Module.Basis (Fin 4) ℝ W}
    (h : IsSkewCirculantFrame S b) :
    (S.comp S).comp (S.comp S) = -ContinuousLinearMap.id ℝ W := by
  ext x; exact h.apply_four x

/-- In a right skew-circulant frame `b` for `S`, `S` preserves the inner product if and only if
the Gram matrix of `b` equals `skewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ`. -/
theorem IsSkewCirculantFrame.forall_inner_map_iff_gram {S : W →L[ℝ] W}
    {b : Module.Basis (Fin 4) ℝ W} (h : IsSkewCirculantFrame S b) :
    (∀ x y : W, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) ↔
      Matrix.gram ℝ b = skewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ := by
  rcases h with ⟨h0, h1, h2, h3⟩
  constructor
  · intro hiso
    have hb11 : ⟪b 1, b 1⟫_ℝ = ⟪b 0, b 0⟫_ℝ := by rw [← hiso, h1]
    have hb22 : ⟪b 2, b 2⟫_ℝ = ⟪b 0, b 0⟫_ℝ := by rw [← hiso, h2, hb11]
    have hb33 : ⟪b 3, b 3⟫_ℝ = ⟪b 0, b 0⟫_ℝ := by rw [← hiso, h3, hb22]
    have hb10 : ⟪b 1, b 0⟫_ℝ = ⟪b 0, b 1⟫_ℝ := real_inner_comm _ _
    have hb12 : ⟪b 1, b 2⟫_ℝ = ⟪b 0, b 1⟫_ℝ := by rw [← hiso, h1, h2]
    have hb21 : ⟪b 2, b 1⟫_ℝ = ⟪b 0, b 1⟫_ℝ := by rw [real_inner_comm, hb12]
    have hb23 : ⟪b 2, b 3⟫_ℝ = ⟪b 0, b 1⟫_ℝ := by rw [← hiso, h2, h3, hb12]
    have hb32 : ⟪b 3, b 2⟫_ℝ = ⟪b 0, b 1⟫_ℝ := by rw [real_inner_comm, hb23]
    have hb30 : ⟪b 3, b 0⟫_ℝ = -⟪b 0, b 1⟫_ℝ := by rw [← hiso, h3, h0, inner_neg_right, hb23]
    have hb03 : ⟪b 0, b 3⟫_ℝ = -⟪b 0, b 1⟫_ℝ := by rw [real_inner_comm, hb30]
    have hb02 : ⟪b 0, b 2⟫_ℝ = 0 := by
      have step1 : ⟪b 0, b 2⟫_ℝ = -⟪b 3, b 1⟫_ℝ := by rw [← hiso, h0, h2, inner_neg_left]
      have step2 : ⟪b 1, b 3⟫_ℝ = ⟪b 0, b 2⟫_ℝ := by rw [← hiso, h1, h3]
      rw [real_inner_comm] at step2; linarith
    have hb20 : ⟪b 2, b 0⟫_ℝ = 0 := by rw [real_inner_comm, hb02]
    have hb13 : ⟪b 1, b 3⟫_ℝ = 0 := by rw [← hiso, h1, h3, hb02]
    have hb31 : ⟪b 3, b 1⟫_ℝ = 0 := by rw [real_inner_comm, hb13]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [Matrix.gram, skewCirculantGram] <;> assumption
  · intro hgram x y
    obtain ⟨A₀, B₀, hgram'⟩ : ∃ A₀ B₀, Matrix.gram ℝ b = skewCirculantGram A₀ B₀ := ⟨_, _, hgram⟩
    have entry (p q : Fin 4) : ⟪b p, b q⟫_ℝ = skewCirculantGram A₀ B₀ p q := by
      simpa [Matrix.gram_apply] using congrFun (congrFun hgram' p) q
    have hnorm (k : Fin 4) : ‖b k‖ = Real.sqrt A₀ := by
      rw [norm_eq_sqrt_real_inner, entry k k]; fin_cases k <;> simp
    have hbasis (i j : Fin 4) : ⟪S (b i), S (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ := by
      fin_cases i <;> fin_cases j <;>
        simp [h0, h1, h2, h3, hnorm, entry 0 1, entry 0 2, entry 0 3,
          entry 1 0, entry 1 2, entry 1 3, entry 2 0, entry 2 1, entry 2 3,
          entry 3 0, entry 3 1, entry 3 2]
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, inner_smul_right,
      hbasis]

/-- Gram matrix of an isometric right skew-circulant frame. -/
theorem IsSkewCirculantFrame.gram_eq {S : W →L[ℝ] W} {b : Module.Basis (Fin 4) ℝ W}
    (h : IsSkewCirculantFrame S b) (hiso : ∀ x y : W, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) :
    Matrix.gram ℝ b = skewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ :=
  h.forall_inner_map_iff_gram.mp hiso

/-- Strict positive-definiteness inequality `√2 * |⟪b 0, b 1⟫| < ⟪b 0, b 0⟫` for an isometric
right skew-circulant frame. -/
theorem IsSkewCirculantFrame.sqrt_two_mul_abs_inner_lt {S : W →L[ℝ] W}
    {b : Module.Basis (Fin 4) ℝ W} (h : IsSkewCirculantFrame S b)
    (hiso : ∀ x y : W, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) :
    Real.sqrt 2 * |⟪b 0, b 1⟫_ℝ| < ⟪b 0, b 0⟫_ℝ := by
  have hpd : (skewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ).PosDef := by
    rw [← h.gram_eq hiso]; exact Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  exact (posDef_skewCirculantGram_iff _ _).mp hpd

/-- Strict positivity `0 < ⟪b 0, b 0⟫ ^ 2 - 2 * ⟪b 0, b 1⟫ ^ 2` for an isometric right
skew-circulant frame. -/
theorem IsSkewCirculantFrame.sub_two_mul_sq_inner_pos {S : W →L[ℝ] W}
    {b : Module.Basis (Fin 4) ℝ W} (h : IsSkewCirculantFrame S b)
    (hiso : ∀ x y : W, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) :
    0 < ⟪b 0, b 0⟫_ℝ ^ 2 - 2 * ⟪b 0, b 1⟫_ℝ ^ 2 := by
  have hlt := h.sqrt_two_mul_abs_inner_lt hiso
  have hnn : 0 ≤ Real.sqrt 2 * |⟪b 0, b 1⟫_ℝ| := by positivity
  have hsq : (Real.sqrt 2 * |⟪b 0, b 1⟫_ℝ|) ^ 2 < ⟪b 0, b 0⟫_ℝ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt hnn hlt), abs_of_nonneg hnn])
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq; linarith

/-- Inverse Gram matrix of an isometric right skew-circulant frame. -/
theorem IsSkewCirculantFrame.inv_gram_eq {S : W →L[ℝ] W} {b : Module.Basis (Fin 4) ℝ W}
    (h : IsSkewCirculantFrame S b) (hiso : ∀ x y : W, ⟪S x, S y⟫_ℝ = ⟪x, y⟫_ℝ) :
    (Matrix.gram ℝ b)⁻¹ = skewCirculantGramInv ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ := by
  rw [h.gram_eq hiso]; exact inv_skewCirculantGram (h.sub_two_mul_sq_inner_pos hiso).ne'

/-- The symmetric associated bilinear form `g̃(x, y) = ⟪x, S y⟫_ℝ + ⟪S x, y⟫_ℝ` attached to an
operator `S : W →L[ℝ] W`. -/
def assocMetric (S : W →L[ℝ] W) : LinearMap.BilinForm ℝ W :=
  LinearMap.BilinForm.compRight (innerₗ W) S.toLinearMap +
    LinearMap.BilinForm.compLeft (innerₗ W) S.toLinearMap

/-- Unfolded bilinear-form definition of `assocMetric`. -/
theorem assocMetric_def (S : W →L[ℝ] W) :
    assocMetric S =
      LinearMap.BilinForm.compRight (innerₗ W) S.toLinearMap +
        LinearMap.BilinForm.compLeft (innerₗ W) S.toLinearMap := by rfl

@[simp, grind =]
theorem assocMetric_apply (S : W →L[ℝ] W) (x y : W) :
    assocMetric S x y = ⟪x, S y⟫_ℝ + ⟪S x, y⟫_ℝ := by rfl

/-- Symmetry of `assocMetric S` in its two arguments. -/
theorem assocMetric_comm (S : W →L[ℝ] W) (x y : W) :
    assocMetric S x y = assocMetric S y x := by
  rw [assocMetric_apply, assocMetric_apply, real_inner_comm x (S y), real_inner_comm (S x) y,
    add_comm]

/-- `assocMetric S` is a symmetric bilinear form. -/
theorem isSymm_assocMetric (S : W →L[ℝ] W) : (assocMetric S).IsSymm := ⟨assocMetric_comm S⟩

/-- Diagonal value `assocMetric S x x = 2 * ⟪x, S x⟫_ℝ`. -/
theorem assocMetric_self (S : W →L[ℝ] W) (x : W) :
    assocMetric S x x = 2 * ⟪x, S x⟫_ℝ := by
  rw [assocMetric_apply, real_inner_comm (S x) x]; ring

/-- Isometric invariance `assocMetric S (S x) (S y) = assocMetric S x y` when `S` preserves the
inner product. -/
theorem assocMetric_map_map {S : W →L[ℝ] W} (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x y : W) : assocMetric S (S x) (S y) = assocMetric S x y := by
  simp only [assocMetric_apply, hiso]

/-- Component matrix of `assocMetric S` in an isometric right skew-circulant frame `b`. -/
theorem IsSkewCirculantFrame.matrix_assocMetric {S : W →L[ℝ] W} {b : Module.Basis (Fin 4) ℝ W}
    (h : IsSkewCirculantFrame S b) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    Matrix.of (fun i j ↦ assocMetric S (b i) (b j)) =
      assocSkewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hgram'⟩ :
      ∃ A₀ B₀, A₀ = ⟪b 0, b 0⟫_ℝ ∧ B₀ = ⟪b 0, b 1⟫_ℝ ∧
        Matrix.gram ℝ b = skewCirculantGram A₀ B₀ := ⟨_, _, rfl, rfl, h.gram_eq hiso⟩
  rw [← hA₀, ← hB₀]
  have entry (p q : Fin 4) : ⟪b p, b q⟫_ℝ = skewCirculantGram A₀ B₀ p q := by
    simpa [Matrix.gram_apply] using congrFun (congrFun hgram' p) q
  have hA₀_nn : 0 ≤ A₀ := hA₀ ▸ real_inner_self_nonneg
  have hnorm (k : Fin 4) : ‖b k‖ = Real.sqrt A₀ := by
    rw [norm_eq_sqrt_real_inner, entry k k]; fin_cases k <;> simp
  rcases h with ⟨h0, h1, h2, h3⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [assocMetric_apply, h0, h1, h2, h3, two_mul, hnorm, Real.sq_sqrt hA₀_nn,
      entry 0 1, entry 0 2, entry 0 3, entry 1 0, entry 1 2, entry 1 3,
      entry 2 0, entry 2 1, entry 2 3, entry 3 0, entry 3 1, entry 3 2]

/-- Inverse of the component matrix of `assocMetric S` in an isometric right skew-circulant
frame `b`. -/
theorem IsSkewCirculantFrame.inv_matrix_assocMetric {S : W →L[ℝ] W}
    {b : Module.Basis (Fin 4) ℝ W} (h : IsSkewCirculantFrame S b)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (Matrix.of (fun i j ↦ assocMetric S (b i) (b j)))⁻¹ =
      assocSkewCirculantGramInv ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ := by
  rw [h.matrix_assocMetric hiso]
  exact inv_assocSkewCirculantGram (h.sub_two_mul_sq_inner_pos hiso).ne'

/-- When `S⁴ = -id`, the operator `S - S³` satisfies `(S - S³)² = 2 • id`. -/
theorem sub_cube_comp_self_eq_two_smul_id {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) :
    (S - S.comp (S.comp S)).comp (S - S.comp (S.comp S)) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ W := by
  ext x
  change S (S x - S (S (S x))) - S (S (S (S x - S (S (S x))))) = (2 : ℝ) • x
  simp only [map_sub, hS4, map_neg, two_smul]; abel

/-- Operator representation `assocMetric S x y = ⟪(S - S³) x, y⟫_ℝ` when `S⁴ = -id` and `S` is
isometric. -/
theorem assocMetric_eq_inner_sub_cube {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x y : W) : assocMetric S x y = ⟪(S - S.comp (S.comp S)) x, y⟫_ℝ := by
  have hadj : ⟪x, S y⟫_ℝ = -⟪S (S (S x)), y⟫_ℝ := by
    calc
      ⟪x, S y⟫_ℝ = ⟪S (S (S x)), S (S (S (S y)))⟫_ℝ := by rw [hiso, hiso, hiso]
      _ = -⟪S (S (S x)), y⟫_ℝ := by rw [hS4 y, inner_neg_right]
  simp only [assocMetric_apply, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left, hadj]
  ring

/-- Nondegeneracy of `assocMetric S` when `S⁴ = -id` and `S` is isometric. -/
theorem nondegenerate_assocMetric {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (assocMetric S).Nondegenerate := by
  have hinj : Function.Injective (S - S.comp (S.comp S)) := by
    intro u v huv
    have hsq := congrArg (fun L : W →L[ℝ] W ↦ L (u - v)) (sub_cube_comp_self_eq_two_smul_id hS4)
    change (S - S.comp (S.comp S)) ((S - S.comp (S.comp S)) (u - v)) = (2 : ℝ) • (u - v) at hsq
    rw [map_sub, huv, sub_self, map_zero] at hsq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsq.symm).resolve_left (by norm_num : (2 : ℝ) ≠ 0))
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h0 : ⟪(S - S.comp (S.comp S)) x, (S - S.comp (S.comp S)) x⟫_ℝ = 0 := by
      rw [← assocMetric_eq_inner_sub_cube hS4 hiso]; exact hx _
    exact hinj (by simpa using inner_self_eq_zero.mp h0)
  · have h0 : ⟪(S - S.comp (S.comp S)) y, (S - S.comp (S.comp S)) y⟫_ℝ = 0 := by
      rw [← assocMetric_eq_inner_sub_cube hS4 hiso, assocMetric_comm]; exact hy _
    exact hinj (by simpa using inner_self_eq_zero.mp h0)

/-- The metric trace of `assocMetric S` vanishes when `S` admits an isometric right skew-circulant
frame. -/
theorem bilinFormTrace_assocMetric [FiniteDimensional ℝ W] {S : W →L[ℝ] W}
    (hb : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame S b)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    TauCeti.bilinFormTrace (assocMetric S) = 0 := by
  rcases hb with ⟨b, hframe⟩
  have hmat := hframe.matrix_assocMetric hiso
  have entry (i j : Fin 4) :
      assocMetric S (b i) (b j) = assocSkewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ i j := by
    simpa using congrFun (congrFun hmat i) j
  rw [TauCeti.bilinFormTrace_eq_sum_inv_gram (assocMetric S) b, hframe.inv_gram_eq hiso]
  simp only [entry, Fin.sum_univ_four, skewCirculantGramInv_apply, assocSkewCirculantGram_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `assocMetric S` is strictly indefinite whenever `S` admits an isometric right skew-circulant
frame. -/
theorem exists_pos_and_neg_assocMetric {S : W →L[ℝ] W}
    (hb : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame S b)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (∃ u : W, 0 < assocMetric S u u) ∧ (∃ v : W, assocMetric S v v < 0) := by
  rcases hb with ⟨b, hframe⟩
  obtain ⟨⟨cPos, hcPos⟩, ⟨cNeg, hcNeg⟩⟩ :=
    exists_pos_and_neg_dotProduct_assocSkewCirculantGram (hframe.sub_two_mul_sq_inner_pos hiso)
  have hmat := hframe.matrix_assocMetric hiso
  have eval_quad (c : Fin 4 → ℝ) :
      assocMetric S (∑ i, c i • b i) (∑ j, c j • b j) =
        dotProduct c (assocSkewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ *ᵥ c) := by
    have entry (i j : Fin 4) :
        assocMetric S (b i) (b j) = assocSkewCirculantGram ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ i j := by
      simpa using congrFun (congrFun hmat i) j
    simp only [Fin.sum_univ_four, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, dotProduct, mulVec, entry, assocSkewCirculantGram_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨⟨∑ i, cPos i • b i, by rwa [eval_quad]⟩, ⟨∑ i, cNeg i • b i, by rwa [eval_quad]⟩⟩

end Pointwise

end Papers.arxiv_2108_04569

end
