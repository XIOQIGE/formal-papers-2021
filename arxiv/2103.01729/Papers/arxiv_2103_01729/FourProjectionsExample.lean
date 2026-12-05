module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.FourProjectionsRecipe

/-!
# Explicit `k = 2` Four-Projection Example in `M₅(ℂ)` (Appendix B)

This module formalizes the explicit `k = 2` worked example from Appendix B of Laura Mančinska,
Jitendra Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for states and
measurements of unbounded dimension"* (`arXiv:2103.01729v1`), constructing four explicit rank-2
orthogonal projections `P̃_{2, 1}, ..., P̃_{2, 4} ∈ M₅(ℂ)` summing to `(8 / 5) I₅` from the `k = 1`
tetrahedron configuration via `krsFourStep_of_svd_and_nullspace`.

## Main declarations

- `Papers.«arxiv-2103.01729».qOneMat`, `Papers.«arxiv-2103.01729».qOneMat_eq`: the rank-2
  complement matrices `Q̃_{1, v} = I₃ - P̃_{1, v}`.
- `Papers.«arxiv-2103.01729».uOneMat`, `Papers.«arxiv-2103.01729».uOneMat_conjTranspose_mul_self`,
  `Papers.«arxiv-2103.01729».uOneMat_mul_conjTranspose_self`,
  `Papers.«arxiv-2103.01729».qOneMat_svd`: explicit orthogonal singular-value matrices `U_{1, v}`
  for `Q̃_{1, v}`.
- `Papers.«arxiv-2103.01729».gamma1Mat`, `Papers.«arxiv-2103.01729».gamma1Mat_eq`: the `3 × 8`
  concatenated block matrix `Γ₁`.
- `Papers.«arxiv-2103.01729».gamma2Mat`,
  `Papers.«arxiv-2103.01729».gamma1Mat_mul_gamma2Mat_transpose`,
  `Papers.«arxiv-2103.01729».gamma2Mat_mul_gamma2Mat_conjTranspose`: the `5 × 8` orthonormal
  nullspace basis matrix `Γ₂` of `Γ₁`.
- `Papers.«arxiv-2103.01729».pTwoMat`, `Papers.«arxiv-2103.01729».pTwoMat_eq`,
  `Papers.«arxiv-2103.01729».pTwoMat_isStarProjection_trace_and_sum`: the explicit `5 × 5`
  rank-2 orthogonal projections `P̃_{2, v} = (8 / 5) R_v R_v*` summing to `(8 / 5) I₅`.

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`), Appendix B (L971–1043).
-/

public noncomputable section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2103_01729

section RealHelpers

private def ofRealMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofReal

private lemma ofRealMat_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j
  simp [ofRealMat, Matrix.mul_apply]

private lemma ofRealMat_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (ofRealMat A)ᴴ = ofRealMat Aᵀ := by
  ext i j
  simp [ofRealMat]

private lemma ofRealMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (ofRealMat A)ᵀ = ofRealMat Aᵀ := rfl

private lemma ofRealMat_one {n : ℕ} : ofRealMat (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [ofRealMat, Matrix.one_apply, h]

private lemma ofRealMat_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (A - B) = ofRealMat A - ofRealMat B := by
  ext i j
  simp [ofRealMat]

private lemma ofRealMat_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by
  ext i j
  simp [ofRealMat]

private def vec3 {α : Type*} (a₀ a₁ a₂ : α) : Fin 3 → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂

private def vec5 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) : Fin 5 → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄

private def vec8 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) : Fin 8 → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | 5 => a₅
  | 6 => a₆
  | 7 => a₇

private lemma diagSVD_3_2 :
    diagSVD 3 2 = ofRealMat (Matrix.of (vec3 (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 0))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSVD_apply, ofRealMat, vec3]

private lemma one_fin3 :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of (vec3 (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec3]

private lemma one_fin5 :
    (1 : Matrix (Fin 5) (Fin 5) ℝ) =
      Matrix.of (vec5 (vec5 1 0 0 0 0) (vec5 0 1 0 0 0) (vec5 0 0 1 0 0)
        (vec5 0 0 0 1 0) (vec5 0 0 0 0 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec5]

private def colBlockReal {m r : ℕ} (Γ₂ : Matrix (Fin m) (Fin (4 * r)) ℝ) (v : Fin 4) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Γ₂ i (finProdFinEquiv (v, j))

private lemma colBlock_ofRealMat {m r : ℕ} (Γ₂ : Matrix (Fin m) (Fin (4 * r)) ℝ) (v : Fin 4) :
    colBlock (ofRealMat Γ₂) v = ofRealMat (colBlockReal Γ₂ v) := by
  ext i j
  simp [ofRealMat, colBlockReal]

private lemma finProd_4_2 (v : Fin 4) (j : Fin 2) :
    finProdFinEquiv (v, j) = ⟨2 * v.1 + j.1, by omega⟩ := by
  fin_cases v <;> fin_cases j <;> rfl

private lemma sq_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sq_7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private lemma sq_11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
private lemma sq_83 : Real.sqrt 83 ^ 2 = 83 := Real.sq_sqrt (by norm_num)
private lemma sq_89 : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)

private lemma inv_rt (p : ℝ) (hp : 0 < p) : (Real.sqrt p)⁻¹ = Real.sqrt p * p⁻¹ := by
  have hne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [← div_eq_mul_inv, eq_div_iff hp.ne', inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt hp.le]

private lemma inv_2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 * (2 : ℝ)⁻¹ := inv_rt 2 (by norm_num)
private lemma inv_3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 * (3 : ℝ)⁻¹ := inv_rt 3 (by norm_num)
private lemma inv_5 : (Real.sqrt 5)⁻¹ = Real.sqrt 5 * (5 : ℝ)⁻¹ := inv_rt 5 (by norm_num)
private lemma inv_7 : (Real.sqrt 7)⁻¹ = Real.sqrt 7 * (7 : ℝ)⁻¹ := inv_rt 7 (by norm_num)
private lemma inv_11 : (Real.sqrt 11)⁻¹ = Real.sqrt 11 * (11 : ℝ)⁻¹ := inv_rt 11 (by norm_num)
private lemma inv_83 : (Real.sqrt 83)⁻¹ = Real.sqrt 83 * (83 : ℝ)⁻¹ := inv_rt 83 (by norm_num)
private lemma inv_89 : (Real.sqrt 89)⁻¹ = Real.sqrt 89 * (89 : ℝ)⁻¹ := inv_rt 89 (by norm_num)

private lemma rt_mul {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 = x) : Real.sqrt x = y := by
  rw [← h, Real.sqrt_sq hy]

private lemma rt_div {a b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (h : y ^ 2 = a * b) :
    Real.sqrt (a / b) = y / b := by
  refine rt_mul (div_nonneg hy hb.le) ?_
  rw [div_pow, h]
  field_simp

private lemma rt_10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_2, sq_5]; norm_num)

private lemma rt_21 : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_3, sq_7]; norm_num)

private lemma rt_55 : Real.sqrt 55 = Real.sqrt 5 * Real.sqrt 11 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_5, sq_11]; norm_num)

private lemma rt_66 : Real.sqrt 66 = Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 11 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_11]; norm_num)

private lemma rt_70 : Real.sqrt 70 = Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 7 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_2, sq_5, sq_7]; norm_num)

private lemma rt_415 : Real.sqrt 415 = Real.sqrt 5 * Real.sqrt 83 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_5, sq_83]; norm_num)

private lemma rt_445 : Real.sqrt 445 = Real.sqrt 5 * Real.sqrt 89 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_5, sq_89]; norm_num)

private lemma rt_979 : Real.sqrt 979 = Real.sqrt 11 * Real.sqrt 89 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_11, sq_89]; norm_num)

private lemma rt_2905 : Real.sqrt 2905 = Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 83 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_5, sq_7, sq_83]; norm_num)

private lemma rt_9130 : Real.sqrt 9130 =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 83 :=
  rt_mul (by positivity) (by simp only [mul_pow, sq_2, sq_5, sq_11, sq_83]; norm_num)

private lemma rt_2_3 : Real.sqrt (2 / 3) = Real.sqrt 2 * Real.sqrt 3 / 3 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3])

private lemma rt_6_7 : Real.sqrt (6 / 7) = Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 7 / 7 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_7]; norm_num)

private lemma rt_2_89 : Real.sqrt (2 / 89) = Real.sqrt 2 * Real.sqrt 89 / 89 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_89])

private lemma rt_3_178 : Real.sqrt (3 / 178) = Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 89 / 178 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_89]; norm_num)

private lemma rt_42_89 : Real.sqrt (42 / 89) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 7 * Real.sqrt 89 / 89 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_7, sq_89]; norm_num)

private lemma rt_10_979 : Real.sqrt (10 / 979) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 89 / 979 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_11, sq_89]; norm_num)

private lemma rt_3_9790 : Real.sqrt (3 / 9790) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 89 / 9790 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_3, sq_5, sq_11, sq_89]; norm_num)

private lemma rt_178_385 : Real.sqrt (178 / 385) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 11 * Real.sqrt 89 / 385 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_7, sq_11, sq_89]; norm_num)

private lemma rt_6_34265 : Real.sqrt (6 / 34265) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 11 * Real.sqrt 89 / 34265 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_3, sq_5, sq_7, sq_11, sq_89]; norm_num)

private lemma rt_30_913 : Real.sqrt (30 / 913) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 83 / 913 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_3, sq_5, sq_11, sq_83]; norm_num)

private lemma rt_83_110 : Real.sqrt (83 / 110) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 83 / 110 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_11, sq_83]; norm_num)

private lemma rt_385_166 : Real.sqrt (385 / 166) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 11 * Real.sqrt 83 / 166 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_7, sq_11, sq_83]; norm_num)

private lemma rt_42_4565 : Real.sqrt (42 / 4565) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 11 * Real.sqrt 83 / 4565 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_3, sq_5, sq_7, sq_11, sq_83]; norm_num)

private lemma rt_7_9130 : Real.sqrt (7 / 9130) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 11 * Real.sqrt 83 / 9130 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_7, sq_11, sq_83]; norm_num)

private lemma rt_15_83 : Real.sqrt (15 / 83) = Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 83 / 83 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_3, sq_5, sq_83]; norm_num)

private lemma rt_83_35 : Real.sqrt (83 / 35) = Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 83 / 35 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_5, sq_7, sq_83]; norm_num)

private lemma rt_3_2905 : Real.sqrt (3 / 2905) =
    Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 * Real.sqrt 83 / 2905 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_3, sq_5, sq_7, sq_83]; norm_num)

private lemma rt_5_2 : Real.sqrt (5 / 2) = Real.sqrt 2 * Real.sqrt 5 / 2 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_5]; norm_num)

private lemma rt_3_70 : Real.sqrt (3 / 70) =
    Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 / 70 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_5, sq_7]; norm_num)

private lemma rt_3_406285 : Real.sqrt (3 / 406285) =
    Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11 * Real.sqrt 83 * Real.sqrt 89 / 406285 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_3, sq_5, sq_11, sq_83, sq_89]; norm_num)

private lemma rt_2_36935 : Real.sqrt (2 / 36935) =
    Real.sqrt 2 * Real.sqrt 5 * Real.sqrt 83 * Real.sqrt 89 / 36935 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_5, sq_83, sq_89]; norm_num)

private lemma rt_3_7387 : Real.sqrt (3 / 7387) =
    Real.sqrt 3 * Real.sqrt 83 * Real.sqrt 89 / 7387 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_3, sq_83, sq_89]; norm_num)

private lemma rt_2_81257 : Real.sqrt (2 / 81257) =
    Real.sqrt 2 * Real.sqrt 11 * Real.sqrt 83 * Real.sqrt 89 / 81257 :=
  rt_div (by norm_num) (by positivity)
    (by simp only [mul_pow, sq_2, sq_11, sq_83, sq_89]; norm_num)

private lemma rt_6_11 : Real.sqrt (6 / 11) = Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 11 / 11 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_3, sq_11]; norm_num)

private lemma rt_3_913 : Real.sqrt (3 / 913) = Real.sqrt 3 * Real.sqrt 11 * Real.sqrt 83 / 913 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_3, sq_11, sq_83]; norm_num)

private lemma rt_2_83 : Real.sqrt (2 / 83) = Real.sqrt 2 * Real.sqrt 83 / 83 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_2, sq_83])

private lemma rt_33_83 : Real.sqrt (33 / 83) = Real.sqrt 3 * Real.sqrt 11 * Real.sqrt 83 / 83 :=
  rt_div (by norm_num) (by positivity) (by simp only [mul_pow, sq_3, sq_11, sq_83]; norm_num)

end RealHelpers

section ExplicitMatrices

private def qOneReal : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of (vec3 (vec3 0 0 0) (vec3 0 1 0) (vec3 0 0 1))
  | 1 => Matrix.of (vec3
      (vec3 (8 / 9) (2 * Real.sqrt 2 / 9) 0)
      (vec3 (2 * Real.sqrt 2 / 9) (1 / 9) 0)
      (vec3 0 0 1))
  | 2 => Matrix.of (vec3
      (vec3 (8 / 9) (-Real.sqrt 2 / 9) (Real.sqrt 2 / (3 * Real.sqrt 3)))
      (vec3 (-Real.sqrt 2 / 9) (7 / 9) (2 / (3 * Real.sqrt 3)))
      (vec3 (Real.sqrt 2 / (3 * Real.sqrt 3)) (2 / (3 * Real.sqrt 3)) (1 / 3)))
  | 3 => Matrix.of (vec3
      (vec3 (8 / 9) (-Real.sqrt 2 / 9) (-Real.sqrt 2 / (3 * Real.sqrt 3)))
      (vec3 (-Real.sqrt 2 / 9) (7 / 9) (-2 / (3 * Real.sqrt 3)))
      (vec3 (-Real.sqrt 2 / (3 * Real.sqrt 3)) (-2 / (3 * Real.sqrt 3)) (1 / 3)))

/-- Explicit `3 × 3` complement projections `Q̃_{1, 1}, ..., Q̃_{1, 4}` from Appendix B. -/
def qOneMat (v : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  ofRealMat (qOneReal v)

private def uOneReal : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of (vec3 (vec3 0 0 1) (vec3 0 1 0) (vec3 1 0 0))
  | 1 => Matrix.of (vec3
      (vec3 0 (2 * Real.sqrt 2 / 3) (-1 / 3))
      (vec3 0 (1 / 3) (2 * Real.sqrt 2 / 3))
      (vec3 1 0 0))
  | 2 => Matrix.of (vec3
      (vec3 (Real.sqrt (6 / 7)) (-Real.sqrt 2 / (3 * Real.sqrt 7)) (-1 / 3))
      (vec3 0 (Real.sqrt 7 / 3) (-Real.sqrt 2 / 3))
      (vec3 (1 / Real.sqrt 7) (2 / Real.sqrt 21) (Real.sqrt (2 / 3))))
  | 3 => Matrix.of (vec3
      (vec3 (-Real.sqrt (6 / 7)) (-Real.sqrt 2 / (3 * Real.sqrt 7)) (1 / 3))
      (vec3 0 (Real.sqrt 7 / 3) (Real.sqrt 2 / 3))
      (vec3 (1 / Real.sqrt 7) (-2 / Real.sqrt 21) (Real.sqrt (2 / 3))))

/-- Explicit `3 × 3` singular-value orthogonal matrices `U_{1, 1}, ..., U_{1, 4}` from Appendix B.
-/
def uOneMat (v : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  ofRealMat (uOneReal v)

private def gamma1Real : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of (vec3
    (vec8 0 0 0 (2 * Real.sqrt 2 / 3) (Real.sqrt (6 / 7))
      (-Real.sqrt 2 / (3 * Real.sqrt 7)) (-Real.sqrt (6 / 7)) (-Real.sqrt 2 / (3 * Real.sqrt 7)))
    (vec8 0 1 0 (1 / 3) 0 (Real.sqrt 7 / 3) 0 (Real.sqrt 7 / 3))
    (vec8 1 0 1 0 (1 / Real.sqrt 7) (2 / Real.sqrt 21) (1 / Real.sqrt 7) (-(2 / Real.sqrt 21))))

/-- Explicit `3 × 8` concatenated singular-vector matrix `Γ₁` for `k = 2`. -/
def gamma1Mat : Matrix (Fin 3) (Fin 8) ℂ :=
  ofRealMat gamma1Real

private def gamma2Real : Matrix (Fin 5) (Fin 8) ℝ :=
  Matrix.of (vec5
    (vec8 (2 * Real.sqrt (2 / 89)) (-5 * Real.sqrt (3 / 178)) 0 (Real.sqrt (3 / 178))
      0 0 0 (Real.sqrt (42 / 89)))
    (vec8 (-3 * Real.sqrt (10 / 979)) (-7 * Real.sqrt (3 / 9790)) 0 (37 * Real.sqrt (3 / 9790))
      0 0 (Real.sqrt (178 / 385)) (-8 * Real.sqrt (6 / 34265)))
    (vec8 (-2 * Real.sqrt (30 / 913)) (-Real.sqrt (83 / 110) / 2) 0 (-17 / (2 * Real.sqrt 9130))
      0 (Real.sqrt (385 / 166) / 2) (-2 * Real.sqrt (42 / 4565))
      (-(1 / 2) * (17 * Real.sqrt (7 / 9130))))
    (vec8 (-6 / Real.sqrt 415) 0 0 (-Real.sqrt (15 / 83))
      (Real.sqrt (83 / 35) / 2) (-(1 / 2) * (3 * Real.sqrt (3 / 2905)))
      (33 / (2 * Real.sqrt 2905)) (13 * Real.sqrt (3 / 2905) / 2))
    (vec8 (-3 / (2 * Real.sqrt 10)) 0 (Real.sqrt (5 / 2) / 2) 0
      (-3 / (2 * Real.sqrt 70)) (-Real.sqrt (3 / 70)) (-3 / (2 * Real.sqrt 70))
      (Real.sqrt (3 / 70))))

/-- Explicit `5 × 8` orthonormal nullspace matrix `Γ₂` of `Γ₁` from Appendix B. -/
def gamma2Mat : Matrix (Fin 5) (Fin 8) ℂ :=
  ofRealMat gamma2Real

private def pTwoReal : Fin 4 → Matrix (Fin 5) (Fin 5) ℝ
  | 0 => Matrix.of (vec5
      (vec5 (364 / 445) (-12 / (89 * Real.sqrt 55)) (102 * Real.sqrt (3 / 406285))
        (-96 / 5 * Real.sqrt (2 / 36935)) (-24 / (5 * Real.sqrt 445)))
      (vec5 (-12 / (89 * Real.sqrt 55)) (4188 / 24475) (3562 / 275 * Real.sqrt (3 / 7387))
        (144 / 5 * Real.sqrt (2 / 81257)) (36 / (5 * Real.sqrt 979)))
      (vec5 (102 * Real.sqrt (3 / 406285)) (3562 / 275 * Real.sqrt (3 / 7387)) (11689 / 22825)
        (96 / 415 * Real.sqrt (6 / 11)) (24 / 5 * Real.sqrt (3 / 913)))
      (vec5 (-96 / 5 * Real.sqrt (2 / 36935)) (144 / 5 * Real.sqrt (2 / 81257))
        (96 / 415 * Real.sqrt (6 / 11)) (288 / 2075) (36 / 25 * Real.sqrt (2 / 83)))
      (vec5 (-24 / (5 * Real.sqrt 445)) (36 / (5 * Real.sqrt 979))
        (24 / 5 * Real.sqrt (3 / 913)) (36 / 25 * Real.sqrt (2 / 83)) (9 / 25)))
  | 1 => Matrix.of (vec5
      (vec5 (12 / 445) (444 / (445 * Real.sqrt 55)) (-34 / 5 * Real.sqrt (3 / 406285))
        (-12 * Real.sqrt (2 / 36935)) 0)
      (vec5 (444 / (445 * Real.sqrt 55)) (16428 / 24475) (-1258 / 275 * Real.sqrt (3 / 7387))
        (-444 / 5 * Real.sqrt (2 / 81257)) 0)
      (vec5 (-34 / 5 * Real.sqrt (3 / 406285)) (-1258 / 275 * Real.sqrt (3 / 7387))
        (289 / 22825) (34 / 415 * Real.sqrt (6 / 11)) 0)
      (vec5 (-12 * Real.sqrt (2 / 36935)) (-444 / 5 * Real.sqrt (2 / 81257))
        (34 / 415 * Real.sqrt (6 / 11)) (24 / 83) 0)
      (vec5 0 0 0 0 1))
  | 2 => Matrix.of (vec5
      (vec5 0 0 0 0 0)
      (vec5 0 0 0 0 0)
      (vec5 0 0 (77 / 83) (-3 * Real.sqrt 66 / 415) (-2 / 5 * Real.sqrt (33 / 83)))
      (vec5 0 0 (-3 * Real.sqrt 66 / 415) (1976 / 2075) (-33 / 25 * Real.sqrt (2 / 83)))
      (vec5 0 0 (-2 / 5 * Real.sqrt (33 / 83)) (-33 / 25 * Real.sqrt (2 / 83)) (3 / 25)))
  | 3 => Matrix.of (vec5
      (vec5 (336 / 445) (-384 / (445 * Real.sqrt 55)) (-476 / 5 * Real.sqrt (3 / 406285))
        (156 / 5 * Real.sqrt (2 / 36935)) (24 / (5 * Real.sqrt 445)))
      (vec5 (-384 / (445 * Real.sqrt 55)) (18544 / 24475) (-2304 / 275 * Real.sqrt (3 / 7387))
        (60 * Real.sqrt (2 / 81257)) (-36 / (5 * Real.sqrt 979)))
      (vec5 (-476 / 5 * Real.sqrt (3 / 406285)) (-2304 / 275 * Real.sqrt (3 / 7387))
        (3367 / 22825) (-97 / 415 * Real.sqrt (6 / 11)) (-2 / 5 * Real.sqrt (3 / 913)))
      (vec5 (156 / 5 * Real.sqrt (2 / 36935)) (60 * Real.sqrt (2 / 81257))
        (-97 / 415 * Real.sqrt (6 / 11)) (456 / 2075) (-3 / 25 * Real.sqrt (2 / 83)))
      (vec5 (24 / (5 * Real.sqrt 445)) (-36 / (5 * Real.sqrt 979))
        (-2 / 5 * Real.sqrt (3 / 913)) (-3 / 25 * Real.sqrt (2 / 83)) (3 / 25)))

/-- Explicit `5 × 5` rank-2 projections `P̃_{2, 1}, ..., P̃_{2, 4}` from Appendix B. -/
def pTwoMat (v : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ :=
  ofRealMat (pTwoReal v)

end ExplicitMatrices

section Verifications

private lemma one_sub_tetrahedronProjMat_eq (v : Fin 4) :
    1 - tetrahedronProjMat v =
      ofRealMat (1 - Matrix.vecMulVec (fun i ↦ tetrahedronVecs v i)
        (fun j ↦ tetrahedronVecs v j)) := by
  rw [tetrahedronProjMat_eq_vecMulVec v, ofRealMat_sub, ofRealMat_one]
  congr 1
  ext i j
  simp [ofRealMat, Matrix.vecMulVec_apply]

/-- Each explicit complement matrix `qOneMat v` equals `I₃ - P̃_{1, v}`. -/
theorem qOneMat_eq : ∀ v : Fin 4, qOneMat v = 1 - tetrahedronProjMat v := by
  intro v
  rw [qOneMat, one_sub_tetrahedronProjMat_eq v]
  congr 1
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [qOneReal, one_fin3, vec3, Matrix.of_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, tetrahedronVecs_apply, rt_2_3] <;>
    (try simp only [div_eq_mul_inv, mul_inv_rev, inv_3]) <;>
    ring_nf <;>
    simp only [sq_2, sq_3] <;>
    ring_nf

/-- Each matrix `uOneMat v` satisfies `U_{1, v}* U_{1, v} = I₃`. -/
theorem uOneMat_conjTranspose_mul_self : ∀ v : Fin 4, (uOneMat v)ᴴ * uOneMat v = 1 := by
  intro v
  rw [uOneMat, ofRealMat_conjTranspose, ← ofRealMat_mul, ← ofRealMat_one]
  congr 1
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, one_fin3, Fin.sum_univ_three,
      uOneReal, vec3, Matrix.of_apply, rt_21, rt_6_7, rt_2_3] <;>
    (try simp only [div_eq_mul_inv, mul_inv_rev, inv_3, inv_7]) <;>
    ring_nf <;>
    simp only [sq_2, sq_3, sq_7] <;>
    ring_nf

/-- Each matrix `uOneMat v` satisfies `U_{1, v} U_{1, v}* = I₃`. -/
theorem uOneMat_mul_conjTranspose_self : ∀ v : Fin 4, uOneMat v * (uOneMat v)ᴴ = 1 :=
  fun v ↦ mul_eq_one_comm.mp (uOneMat_conjTranspose_mul_self v)

/-- Singular-value decomposition `I₃ - P̃_{1, v} = U_{1, v} diag(1, 1, 0) U_{1, v}*`. -/
theorem qOneMat_svd :
    ∀ v : Fin 4, 1 - tetrahedronProjMat v = uOneMat v * diagSVD 3 2 * (uOneMat v)ᴴ := by
  intro v
  rw [← qOneMat_eq v, qOneMat, uOneMat, diagSVD_3_2, ofRealMat_conjTranspose,
    ← ofRealMat_mul, ← ofRealMat_mul]
  congr 1
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, qOneReal, uOneReal,
      vec3, Matrix.of_apply, rt_21, rt_6_7, rt_2_3] <;>
    (try simp only [div_eq_mul_inv, mul_inv_rev, inv_3, inv_7]) <;>
    ring_nf <;>
    simp only [sq_2, sq_3, sq_7] <;>
    ring_nf

/-- `gamma1Mat` is the horizontal join of the first two columns of `uOneMat 0, ..., uOneMat 3`. -/
theorem gamma1Mat_eq : gamma1Mat = joinFirstCols (by omega : 2 ≤ 3) uOneMat := by
  ext a c
  obtain ⟨⟨v, j⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective c
  rw [joinFirstCols_apply_prod, finProd_4_2 v j]
  fin_cases a <;> fin_cases v <;> fin_cases j <;>
    simp [gamma1Mat, uOneMat, ofRealMat, gamma1Real, uOneReal, vec3, vec8, neg_div]

/-- The rows of `gamma2Mat` lie in the nullspace of `gamma1Mat`: `Γ₁ Γ₂ᵀ = 0`. -/
theorem gamma1Mat_mul_gamma2Mat_transpose : gamma1Mat * gamma2Matᵀ = 0 := by
  rw [gamma1Mat, gamma2Mat, ofRealMat_transpose, ← ofRealMat_mul]
  rw [show (0 : Matrix (Fin 3) (Fin 5) ℂ) = ofRealMat 0 by ext i j; simp [ofRealMat]]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_eight,
      gamma1Real, gamma2Real, vec3, vec5, vec8, Matrix.of_apply, rt_10, rt_21, rt_415, rt_70,
      rt_2905, rt_9130, rt_6_7, rt_2_89, rt_3_178, rt_42_89, rt_10_979, rt_3_9790, rt_178_385,
      rt_6_34265, rt_30_913, rt_83_110, rt_385_166, rt_42_4565, rt_7_9130, rt_15_83, rt_83_35,
      rt_3_2905, rt_5_2, rt_3_70] <;>
    simp only [div_eq_mul_inv, mul_inv_rev, inv_2, inv_3, inv_5, inv_7, inv_11, inv_83] <;>
    ring_nf <;>
    simp only [sq_2, sq_3, sq_7] <;>
    ring_nf

/-- The rows of `gamma2Mat` are orthonormal: `Γ₂ Γ₂* = I₅`. -/
theorem gamma2Mat_mul_gamma2Mat_conjTranspose : gamma2Mat * gamma2Matᴴ = 1 := by
  rw [gamma2Mat, ofRealMat_conjTranspose, ← ofRealMat_mul, ← ofRealMat_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, one_fin5, Fin.sum_univ_eight,
      gamma2Real, vec5, vec8, Matrix.of_apply, rt_10, rt_70, rt_415, rt_2905, rt_9130, rt_2_89,
      rt_3_178, rt_42_89, rt_10_979, rt_3_9790, rt_178_385, rt_6_34265, rt_30_913, rt_83_110,
      rt_385_166, rt_42_4565, rt_7_9130, rt_15_83, rt_83_35, rt_3_2905, rt_5_2, rt_3_70] <;>
    simp only [div_eq_mul_inv, mul_inv_rev, inv_2, inv_5, inv_7, inv_11, inv_83] <;>
    ring_nf <;>
    simp only [sq_2, sq_3, sq_5, sq_7, sq_11, sq_83, sq_89] <;>
    ring_nf

/-- Each explicit matrix `pTwoMat v` equals `(8 / 5) R_v R_v*` for the `v`-th column block
`R_v` of `gamma2Mat`. -/
theorem pTwoMat_eq :
    ∀ v : Fin 4,
      pTwoMat v =
        (8 / 5 : ℂ) • (colBlock (r := 2) gamma2Mat v * (colBlock (r := 2) gamma2Mat v)ᴴ) := by
  intro v
  rw [pTwoMat, gamma2Mat, colBlock_ofRealMat, ofRealMat_conjTranspose, ← ofRealMat_mul,
    show (8 / 5 : ℂ) = ((8 / 5 : ℝ) : ℂ) by norm_num, ← ofRealMat_smul]
  congr 1
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, colBlockReal, finProd_4_2, pTwoReal,
      gamma2Real, vec5, vec8, Matrix.of_apply, rt_10, rt_55, rt_66, rt_70, rt_415, rt_445, rt_979,
      rt_2905, rt_9130, rt_2_89, rt_3_178, rt_42_89, rt_10_979, rt_3_9790, rt_178_385,
      rt_6_34265, rt_30_913, rt_83_110, rt_385_166, rt_42_4565, rt_7_9130, rt_15_83, rt_83_35,
      rt_3_2905, rt_5_2, rt_3_70, rt_3_406285, rt_2_36935, rt_3_7387, rt_2_81257, rt_6_11,
      rt_3_913, rt_2_83, rt_33_83] <;>
    simp only [div_eq_mul_inv, mul_inv_rev, inv_2, inv_5, inv_7, inv_11, inv_83, inv_89] <;>
    ring_nf <;>
    simp only [sq_2, sq_3, sq_5, sq_7, sq_11, sq_83, sq_89] <;>
    ring_nf

/-- Explicit `k = 2` Appendix B verification: `pTwoMat 0, ..., pTwoMat 3` are orthogonal
projections of trace `2` in `M₅(ℂ)` summing to `(8 / 5) I₅`, derived via
`krsFourStep_of_svd_and_nullspace`. -/
theorem pTwoMat_isStarProjection_trace_and_sum :
    (∀ v : Fin 4, IsStarProjection (pTwoMat v)) ∧
      (∀ v : Fin 4, (pTwoMat v).trace = 2) ∧
      ∑ v : Fin 4, pTwoMat v = (8 / 5 : ℂ) • 1 := by
  have hP_sum : ∑ v : Fin 4, tetrahedronProjMat v =
      ((4 * (1 : ℕ) : ℂ) / (2 * (1 : ℕ) + 1 : ℂ)) • 1 := by
    rw [tetrahedronProjMat_sum]
    congr 1
    norm_num
  have hΓ₁₂ : joinFirstCols (by omega : 1 + 1 ≤ 2 * 1 + 1) uOneMat * gamma2Matᵀ = 0 := by
    rw [← gamma1Mat_eq]
    exact gamma1Mat_mul_gamma2Mat_transpose
  obtain ⟨hproj, htr, hsum⟩ :=
    krsFourStep_of_svd_and_nullspace (k := 1) hP_sum uOneMat_conjTranspose_mul_self
      qOneMat_svd hΓ₁₂ gamma2Mat_mul_gamma2Mat_conjTranspose
  have hP'_eq : ∀ v : Fin 4,
      ((4 * ((1 : ℕ) + 1) : ℂ) / (2 * ((1 : ℕ) + 1) + 1 : ℂ)) •
          (colBlock (r := 1 + 1) gamma2Mat v * (colBlock (r := 1 + 1) gamma2Mat v)ᴴ) =
        pTwoMat v := fun v ↦ by
    rw [pTwoMat_eq v]
    congr 1
    norm_num
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [← hP'_eq v]
    exact hproj v
  · rw [← hP'_eq v, htr v]
    norm_num
  · simp_rw [← hP'_eq]
    rw [hsum]
    congr 1
    norm_num

end Verifications

end Papers.arxiv_2103_01729
