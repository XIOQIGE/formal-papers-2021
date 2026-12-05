module

/- Source paper attribution (adapted work):
Juan Tolosa, "Length-Preserving Directions and Some Diophantine Equations", arXiv:2106.12019v1
(2021-06-22), https://arxiv.org/abs/2106.12019 (Amer. Math. Monthly 128:2 (2021), 125-139,
DOI: 10.1080/00029890). Original paper copyright © 2021 Juan Tolosa, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2106_12019.ThreeByThreeEx12
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

/-!
# Length-Preserving Directions: Piezas's Parameterization and Example 4

Formalization of Section 4.4 of Juan Tolosa, *"Length-Preserving Directions and Some Diophantine
Equations"* (`arXiv:2106.12019v1`, lines 828–876): Piezas's two-parameter solution family for
`a y² + b y z + c z² = d u²` on `TauCeti.BinaryQuadraticForm`, the sign discrepancy in the
printed `z` formula and its sharp repair, and the `3 × 3` matrix `ex4Matrix` with infinitely many
distinct integer norm-preserving lines and the explicit `(s, t) = (1, 1)` and `(1, 2)` examples.

## Main declarations

- `Papers.arxiv_2106_12019.piezasLiteralY`, `Papers.arxiv_2106_12019.piezasLiteralZ`,
  `Papers.arxiv_2106_12019.piezasY`, `Papers.arxiv_2106_12019.piezasZ`,
  `Papers.arxiv_2106_12019.piezasU`: literal printed and repaired Piezas maps.
- `Papers.arxiv_2106_12019.piezasLiteral_counterexample`,
  `Papers.arxiv_2106_12019.not_piezasLiteral_universal`: disproof of the printed formula at
  `(a, b, c, d) = (1, 1, 1, 3)`, `(m, n, p) = (1, 1, 1)`, `(s, t) = (1, 0)` (`7 ≠ 3`).
- `Papers.arxiv_2106_12019.piezas_eval_eq`, `Papers.arxiv_2106_12019.piezas_identity`,
  `Papers.arxiv_2106_12019.piezasLiteralZ_eq_piezasZ_of_n_eq_zero`: sharp repair over any
  commutative ring and agreement when `n = 0`.
- `Papers.arxiv_2106_12019.ex4Matrix`, `Papers.arxiv_2106_12019.quadFormFin3_ex4Matrix`,
  `Papers.arxiv_2106_12019.ex4_cone_iff`, `Papers.arxiv_2106_12019.ex4_cone_eq_pm_sqrt_iff`,
  `Papers.arxiv_2106_12019.ex4_intVec_iff_discriminant_sq`: Section 4.4 matrix and cone form.
- `Papers.arxiv_2106_12019.ex4Form`, `Papers.arxiv_2106_12019.ex4ParamY`,
  `Papers.arxiv_2106_12019.ex4ParamZ`, `Papers.arxiv_2106_12019.ex4ParamU`,
  `Papers.arxiv_2106_12019.ex4FamilyRatVec`, `Papers.arxiv_2106_12019.ex4FamilyIntVec`,
  `Papers.arxiv_2106_12019.ex4FamilyRatVec_lines_ne`,
  `Papers.arxiv_2106_12019.infinite_isIntegerNormPreservingLine_ex4`: parameterized family,
  distinctness of the two lines per `(s, t)`, infinitude of integer solution lines, and concrete
  `(1, 1)` and `(1, 2)` examples (`isIntegerNormPreservingLine_ex4_*` and
  `ex4Family_one_one_lines_ne`, `ex4Family_one_two_lines_ne`).

## Source correspondence (`arXiv:2106.12019v1`, `LenghPreservDirsTolosa.tex`)

- Section 4.4 (lines 834–845): `piezasLiteralY`, `piezasLiteralZ`, `piezasY`, `piezasZ`,
  `piezasU`, `piezas_eval_eq`, `piezas_identity`, `piezasLiteralZ_eq_piezasZ_of_n_eq_zero`.
- Section 4.4 (lines 847–859, Eq. ``): `ex4Matrix`,
  `ex4Matrix_transpose_mul_self`, `quadFormFin3_ex4Matrix`, `ex4_cone_iff`,
  `ex4_cone_eq_pm_sqrt_iff`, `ex4_intVec_iff_discriminant_sq`.
- Section 4.4 (lines 860–869): `ex4Form`, `ex4Form_particular_sol`, `ex4ParamY`, `ex4ParamZ`,
  `ex4ParamU`, `ex4Form_param_eval`, `ex4_param_diophantine`, `ex4FamilyRatVec`,
  `ex4FamilyIntVec`, `isIntegerNormPreservingLine_ex4FamilyRatVec`,
  `ex4FamilyRatVec_lines_ne`, `infinite_isIntegerNormPreservingLine_ex4`.
- Section 4.4 (lines 870–875): `ex4Family_one_one_pos`, `ex4Family_one_one_neg`,
  `isIntegerNormPreservingLine_ex4_neg2402_neg39_1612`,
  `isIntegerNormPreservingLine_ex4_neg302_neg3_124`, `ex4Family_one_one_lines_ne`,
  `ex4Family_one_two_pos`, `ex4Family_one_two_neg`,
  `isIntegerNormPreservingLine_ex4_neg4976_neg1560_4576`,
  `isIntegerNormPreservingLine_ex4_neg656_neg120_352`, `ex4Family_one_two_lines_ne`.

## Formalization notes

- Section 4.4 (line 842 of `arXiv:2106.12019v1`): the printed `z`-equation writes `+a n s^2`
  where `-a n s^2` is needed for the identity when `n ≠ 0` (`not_piezasLiteral_universal`,
  witnessed by `piezasLiteral_counterexample` with `7 ≠ 3`). Replacing `+a n s^2` by `-a n s^2`
  (`piezasZ`) yields `piezas_eval_eq` and `piezas_identity`. Since lines 860–875 take
  `(m, n, p) = (1, 0, 6)` with `n = 0`, both formulas agree there
  (`piezasLiteralZ_eq_piezasZ_of_n_eq_zero`).
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

/-! ### Piezas's two-parameter family, printed discrepancy, and sharp repair -/

/-- The literal printed first coordinate `(a m + b n) s² + 2 c n s t - c m t²` in Piezas's
parameterization for a binary quadratic form `f = ⟨a, b, c⟩`. -/
@[expose] def piezasLiteralY {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) : R :=
  (f.a * m + f.b * n) * s ^ 2 + 2 * f.c * n * s * t - f.c * m * t ^ 2

theorem piezasLiteralY_def {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    piezasLiteralY f m n s t =
      (f.a * m + f.b * n) * s ^ 2 + 2 * f.c * n * s * t - f.c * m * t ^ 2 := rfl

/-- The literal printed second coordinate `a n s² + 2 a m s t + (b m + c n) t²` in Piezas's
parameterization, containing `+a n s²` instead of `-a n s²`. -/
@[expose] def piezasLiteralZ {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) : R :=
  f.a * n * s ^ 2 + 2 * f.a * m * s * t + (f.b * m + f.c * n) * t ^ 2

theorem piezasLiteralZ_def {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    piezasLiteralZ f m n s t =
      f.a * n * s ^ 2 + 2 * f.a * m * s * t + (f.b * m + f.c * n) * t ^ 2 := rfl

/-- The first coordinate `(a m + b n) s² + 2 c n s t - c m t²` in the repaired Piezas
parameterization for `f = ⟨a, b, c⟩`. -/
@[expose] def piezasY {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) : R :=
  (f.a * m + f.b * n) * s ^ 2 + 2 * f.c * n * s * t - f.c * m * t ^ 2

theorem piezasY_def {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    piezasY f m n s t =
      (f.a * m + f.b * n) * s ^ 2 + 2 * f.c * n * s * t - f.c * m * t ^ 2 := rfl

/-- `piezasLiteralY` coincides identically with `piezasY`. -/
theorem piezasLiteralY_eq_piezasY {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    piezasLiteralY f m n s t = piezasY f m n s t := rfl

/-- The repaired second coordinate `-a n s² + 2 a m s t + (b m + c n) t²` in Piezas's
parameterization for `f = ⟨a, b, c⟩`. -/
@[expose] def piezasZ {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) : R :=
  -f.a * n * s ^ 2 + 2 * f.a * m * s * t + (f.b * m + f.c * n) * t ^ 2

theorem piezasZ_def {R : Type*} [Ring R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    piezasZ f m n s t =
      -f.a * n * s ^ 2 + 2 * f.a * m * s * t + (f.b * m + f.c * n) * t ^ 2 := rfl

/-- The right-hand-side parameter `p (a s² + b s t + c t²)` in Piezas's parameterization for
`f = ⟨a, b, c⟩`. -/
@[expose] def piezasU {R : Type*} [Semiring R] (f : TauCeti.BinaryQuadraticForm R)
    (p s t : R) : R :=
  p * (f.a * s ^ 2 + f.b * s * t + f.c * t ^ 2)

theorem piezasU_def {R : Type*} [Semiring R] (f : TauCeti.BinaryQuadraticForm R)
    (p s t : R) :
    piezasU f p s t = p * (f.a * s ^ 2 + f.b * s * t + f.c * t ^ 2) := rfl

/-- `piezasU` expressed directly via `TauCeti.BinaryQuadraticForm.eval`. -/
theorem piezasU_eq_mul_eval {R : Type*} [Semiring R] (f : TauCeti.BinaryQuadraticForm R)
    (p s t : R) :
    piezasU f p s t = p * f.eval s t := by
  rw [piezasU_def, TauCeti.BinaryQuadraticForm.eval_def]

/-- Concrete counterexample showing that the literal printed Piezas formula fails for
`(a, b, c, d) = (1, 1, 1, 3)`, `(m, n, p) = (1, 1, 1)`, and `(s, t) = (1, 0)`, yielding
`7 ≠ 3` on `TauCeti.BinaryQuadraticForm ℤ`. -/
theorem piezasLiteral_counterexample :
    let f : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 1, 1⟩
    f.eval 1 1 = 3 * 1 ^ 2 ∧
      f.eval (piezasLiteralY f 1 1 1 0) (piezasLiteralZ f 1 1 1 0) = 7 ∧
      (3 : ℤ) * (piezasU f 1 1 0) ^ 2 = 3 ∧
      f.eval (piezasLiteralY f 1 1 1 0) (piezasLiteralZ f 1 1 1 0) ≠
        3 * (piezasU f 1 1 0) ^ 2 := by
  dsimp only
  simp only [TauCeti.BinaryQuadraticForm.eval_mk, piezasLiteralY_def, piezasLiteralZ_def,
    piezasU_def]
  norm_num

/-- The literal printed Piezas formula does not hold universally for integer binary quadratic
forms. -/
theorem not_piezasLiteral_universal_form :
    ¬ ∀ (f : TauCeti.BinaryQuadraticForm ℤ) (d m n p s t : ℤ),
      f.eval m n = d * p ^ 2 →
      f.eval (piezasLiteralY f m n s t) (piezasLiteralZ f m n s t) =
        d * (piezasU f p s t) ^ 2 := by
  intro h
  exact piezasLiteral_counterexample.2.2.2 (h ⟨1, 1, 1⟩ 3 1 1 1 1 0 (by simp))

/-- The literal printed Piezas formula does not hold universally as a Diophantine equation over
the integers. -/
theorem not_piezasLiteral_universal :
    ¬ ∀ (a b c d m n p s t : ℤ),
      a * m ^ 2 + b * m * n + c * n ^ 2 = d * p ^ 2 →
      a * (piezasLiteralY ⟨a, b, c⟩ m n s t) ^ 2 +
        b * (piezasLiteralY ⟨a, b, c⟩ m n s t) * (piezasLiteralZ ⟨a, b, c⟩ m n s t) +
        c * (piezasLiteralZ ⟨a, b, c⟩ m n s t) ^ 2 =
        d * (piezasU ⟨a, b, c⟩ p s t) ^ 2 := by
  intro h
  have hbad := h 1 1 1 3 1 1 1 1 0 (by norm_num)
  have hdiff := piezasLiteral_counterexample.2.2.2
  simp only [TauCeti.BinaryQuadraticForm.eval_mk] at hdiff
  exact hdiff hbad

/-- **Sharp repair of Piezas's identity on binary quadratic forms**: over any commutative ring
`R`, `f.eval (piezasY f m n s t) (piezasZ f m n s t) = f.eval m n * (f.eval s t) ^ 2`. -/
theorem piezas_eval_eq {R : Type*} [CommRing R] (f : TauCeti.BinaryQuadraticForm R)
    (m n s t : R) :
    f.eval (piezasY f m n s t) (piezasZ f m n s t) = f.eval m n * (f.eval s t) ^ 2 := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, piezasY_def, piezasZ_def,
    TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
  ring

/-- Binary quadratic form version of Piezas's solution-generating identity. -/
theorem piezas_eval_eq_mul_sq {R : Type*} [CommRing R] {f : TauCeti.BinaryQuadraticForm R}
    {d m n p : R} (hsol : f.eval m n = d * p ^ 2) (s t : R) :
    f.eval (piezasY f m n s t) (piezasZ f m n s t) = d * (piezasU f p s t) ^ 2 := by
  rw [piezas_eval_eq, hsol, piezasU_eq_mul_eval]
  ring

/-- **Sharp repair of Piezas's Diophantine parameterization**: if `(m, n, p)` solves
`a y² + b y z + c z² = d u²` over a commutative ring `R`, then `(piezasY, piezasZ, piezasU)`
solves the same equation for all `s t : R`. -/
theorem piezas_identity {R : Type*} [CommRing R] {a b c d m n p : R}
    (hsol : a * m ^ 2 + b * m * n + c * n ^ 2 = d * p ^ 2) (s t : R) :
    a * (piezasY ⟨a, b, c⟩ m n s t) ^ 2 +
      b * (piezasY ⟨a, b, c⟩ m n s t) * (piezasZ ⟨a, b, c⟩ m n s t) +
      c * (piezasZ ⟨a, b, c⟩ m n s t) ^ 2 =
      d * (piezasU ⟨a, b, c⟩ p s t) ^ 2 := by
  have hform : (⟨a, b, c⟩ : TauCeti.BinaryQuadraticForm R).eval m n = d * p ^ 2 := by
    simpa only [TauCeti.BinaryQuadraticForm.eval_mk] using hsol
  simpa only [TauCeti.BinaryQuadraticForm.eval_mk] using piezas_eval_eq_mul_sq hform s t

/-- When `n = 0`, the literal printed `piezasLiteralZ` coincides with the repaired `piezasZ`. -/
theorem piezasLiteralZ_eq_piezasZ_of_n_eq_zero {R : Type*} [Ring R]
    (f : TauCeti.BinaryQuadraticForm R) (m s t : R) :
    piezasLiteralZ f m 0 s t = piezasZ f m 0 s t := by
  simp [piezasLiteralZ_def, piezasZ_def]

/-- When `n = 0`, the literal printed Piezas parameterization also produces valid solutions. -/
theorem piezasLiteral_eval_eq_of_n_eq_zero {R : Type*} [CommRing R]
    {f : TauCeti.BinaryQuadraticForm R} {d m p : R} (hsol : f.eval m 0 = d * p ^ 2) (s t : R) :
    f.eval (piezasLiteralY f m 0 s t) (piezasLiteralZ f m 0 s t) = d * (piezasU f p s t) ^ 2 := by
  rw [piezasLiteralY_eq_piezasY, piezasLiteralZ_eq_piezasZ_of_n_eq_zero]
  exact piezas_eval_eq_mul_sq hsol s t

/-! ### Matrix `ex4Matrix` and discriminant quadratic form -/

private lemma intVec_fin3_eq (x y z : ℤ) :
    intVec ![x, y, z] = WithLp.toLp 2 ![(x : ℝ), (y : ℝ), (z : ℝ)] := by
  ext i
  fin_cases i <;> simp

private lemma inner_gram_sub_one_eq_norm_sq_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, norm_sq_toEuclideanLin_eq_inner_gram]

/-- The `3 × 3` integer matrix `[[1, 2, 3], [3, 4, 5], [2, 3, 4]]`. -/
@[expose] def ex4Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 3], ![3, 4, 5], ![2, 3, 4]]

theorem ex4Matrix_def :
    ex4Matrix = Matrix.of ![![1, 2, 3], ![3, 4, 5], ![2, 3, 4]] := rfl

/-- Entrywise formula for `ex4Matrixᵀ * ex4Matrix`. -/
theorem ex4Matrix_transpose_mul_self :
    ex4Matrixᵀ * ex4Matrix =
      Matrix.of ![![14, 20, 26], ![20, 29, 38], ![26, 38, 50]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit polynomial expansion of `quadFormFin3 ex4Matrix x y z`. -/
theorem quadFormFin3_ex4Matrix (x y z : ℝ) :
    quadFormFin3 ex4Matrix x y z =
      13 * x ^ 2 + 40 * x * y + 52 * x * z + 28 * y ^ 2 + 76 * y * z + 49 * z ^ 2 := by
  have hB1 : ex4Matrixᵀ * ex4Matrix - 1 =
      Matrix.of ![![13, 20, 26], ![20, 28, 38], ![26, 38, 49]] := by
    rw [ex4Matrix_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [quadFormFin3_def, hB1, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, RCLike.inner_apply', conj_trivial,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The norm-preservation cone equation for `ex4Matrix`. -/
theorem ex4_cone_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ex4Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      13 * v 0 ^ 2 + 40 * v 0 * v 1 + 52 * v 0 * v 2 +
        28 * v 1 ^ 2 + 76 * v 1 * v 2 + 49 * v 2 ^ 2 = 0 := by
  have hnorm : ‖ex4Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      ‖ex4Matrix.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    ⟨fun h ↦ congrArg (· ^ 2) h, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  rw [hnorm, ← sub_eq_zero, ← inner_gram_sub_one_eq_norm_sq_sub, ← quadFormFin3_coords,
    quadFormFin3_ex4Matrix]

private lemma ex4_quad_nonneg (y z : ℝ) : 0 ≤ 36 * y ^ 2 + 52 * y * z + 39 * z ^ 2 := by
  have h : 36 * (36 * y ^ 2 + 52 * y * z + 39 * z ^ 2) =
      (36 * y + 26 * z) ^ 2 + 728 * z ^ 2 := by ring
  nlinarith [sq_nonneg (36 * y + 26 * z), sq_nonneg z]

private lemma ex4_cone_real_iff_discriminant_sq (x y z : ℝ) :
    quadFormFin3 ex4Matrix x y z = 0 ↔
      (13 * x + 20 * y + 26 * z) ^ 2 = 36 * y ^ 2 + 52 * y * z + 39 * z ^ 2 := by
  rw [quadFormFin3_ex4Matrix]
  have hid : 13 * (13 * x ^ 2 + 40 * x * y + 52 * x * z + 28 * y ^ 2 + 76 * y * z +
      49 * z ^ 2) =
      (13 * x + 20 * y + 26 * z) ^ 2 - (36 * y ^ 2 + 52 * y * z + 39 * z ^ 2) := by ring
  constructor <;> intro h <;> linarith

/-- Explicit solution of the cone equation of `ex4Matrix` for `x` in terms of `y` and `z`. -/
theorem ex4_cone_eq_pm_sqrt_iff (x y z : ℝ) :
    quadFormFin3 ex4Matrix x y z = 0 ↔
      x = -20 * y / 13 - 2 * z + Real.sqrt (36 * y ^ 2 + 52 * y * z + 39 * z ^ 2) / 13 ∨
      x = -20 * y / 13 - 2 * z - Real.sqrt (36 * y ^ 2 + 52 * y * z + 39 * z ^ 2) / 13 := by
  rw [ex4_cone_real_iff_discriminant_sq]
  nth_rw 1 [← Real.sq_sqrt (ex4_quad_nonneg y z)]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩

/-- An integer vector `⟨x, y, z⟩` is norm-preserving for `ex4Matrix` iff it is nonzero and
satisfies `(13 * x + 20 * y + 26 * z) ^ 2 = 36 * y ^ 2 + 52 * y * z + 39 * z ^ 2`. -/
theorem ex4_intVec_iff_discriminant_sq (x y z : ℤ) :
    IsNormPreservingVector ex4Matrix (intVec ![x, y, z]) ↔
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (13 * x + 20 * y + 26 * z) ^ 2 = 36 * y ^ 2 + 52 * y * z + 39 * z ^ 2 := by
  rw [intVec_fin3_eq, isNormPreservingVector_fin3_iff_quadFormFin3,
    ex4_cone_real_iff_discriminant_sq]
  simp only [Int.cast_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  exact_mod_cast Iff.rfl

/-! ### Two-parameter solution family and infinitely many integer solution lines -/

/-- The discriminant binary quadratic form `36 y² + 52 y z + 39 z²` associated to `ex4Matrix`. -/
@[expose] def ex4Form : TauCeti.BinaryQuadraticForm ℤ := ⟨36, 52, 39⟩

theorem ex4Form_def : ex4Form = ⟨36, 52, 39⟩ := rfl

/-- Explicit evaluation formula for `ex4Form`. -/
theorem ex4Form_eval (y z : ℤ) : ex4Form.eval y z = 36 * y ^ 2 + 52 * y * z + 39 * z ^ 2 := by
  rw [ex4Form_def, TauCeti.BinaryQuadraticForm.eval_mk]

/-- The particular integer solution `(y, z, u) = (1, 0, 6)` of `36 y² + 52 y z + 39 z² = u²`. -/
theorem ex4Form_particular_sol : ex4Form.eval 1 0 = 6 ^ 2 := by
  rw [ex4Form_eval]
  norm_num

/-- The two-parameter `y`-coordinate `36 s² - 39 t²` generated by Piezas's method from
`(m, n, p) = (1, 0, 6)`. -/
@[expose] def ex4ParamY (s t : ℤ) : ℤ := 36 * s ^ 2 - 39 * t ^ 2

theorem ex4ParamY_def (s t : ℤ) : ex4ParamY s t = 36 * s ^ 2 - 39 * t ^ 2 := rfl

/-- The two-parameter `z`-coordinate `72 s t + 52 t²` generated by Piezas's method from
`(m, n, p) = (1, 0, 6)`. -/
@[expose] def ex4ParamZ (s t : ℤ) : ℤ := 72 * s * t + 52 * t ^ 2

theorem ex4ParamZ_def (s t : ℤ) : ex4ParamZ s t = 72 * s * t + 52 * t ^ 2 := rfl

/-- The two-parameter `u`-coordinate `216 s² + 312 s t + 234 t²` generated by Piezas's method
from `(m, n, p) = (1, 0, 6)`. -/
@[expose] def ex4ParamU (s t : ℤ) : ℤ := 216 * s ^ 2 + 312 * s * t + 234 * t ^ 2

theorem ex4ParamU_def (s t : ℤ) : ex4ParamU s t = 216 * s ^ 2 + 312 * s * t + 234 * t ^ 2 := rfl

/-- `ex4ParamY` equals `piezasY ex4Form 1 0`. -/
theorem ex4ParamY_eq_piezasY (s t : ℤ) : ex4ParamY s t = piezasY ex4Form 1 0 s t := by
  rw [ex4ParamY_def, piezasY_def, ex4Form_def]
  ring

/-- `ex4ParamZ` equals `piezasZ ex4Form 1 0`. -/
theorem ex4ParamZ_eq_piezasZ (s t : ℤ) : ex4ParamZ s t = piezasZ ex4Form 1 0 s t := by
  rw [ex4ParamZ_def, piezasZ_def, ex4Form_def]
  ring

/-- `ex4ParamZ` also equals `piezasLiteralZ ex4Form 1 0` because `n = 0`. -/
theorem ex4ParamZ_eq_piezasLiteralZ (s t : ℤ) :
    ex4ParamZ s t = piezasLiteralZ ex4Form 1 0 s t := by
  rw [ex4ParamZ_eq_piezasZ, piezasLiteralZ_eq_piezasZ_of_n_eq_zero]

/-- `ex4ParamU` equals `piezasU ex4Form 6`. -/
theorem ex4ParamU_eq_piezasU (s t : ℤ) : ex4ParamU s t = piezasU ex4Form 6 s t := by
  rw [ex4ParamU_def, piezasU_def, ex4Form_def]
  ring

/-- The two-parameter family satisfies `ex4Form.eval (ex4ParamY s t) (ex4ParamZ s t) = u²`,
derived from `piezas_eval_eq_mul_sq`. -/
theorem ex4Form_param_eval (s t : ℤ) :
    ex4Form.eval (ex4ParamY s t) (ex4ParamZ s t) = (ex4ParamU s t) ^ 2 := by
  rw [ex4ParamY_eq_piezasY, ex4ParamZ_eq_piezasZ, ex4ParamU_eq_piezasU]
  simpa only [one_mul] using piezas_eval_eq_mul_sq (d := 1) ex4Form_particular_sol s t

/-- Explicit Diophantine identity `36 y² + 52 y z + 39 z² = u²` for the two-parameter family,
derived from `piezas_identity`. -/
theorem ex4_param_diophantine (s t : ℤ) :
    36 * (ex4ParamY s t) ^ 2 + 52 * (ex4ParamY s t) * (ex4ParamZ s t) + 39 * (ex4ParamZ s t) ^ 2 =
      (ex4ParamU s t) ^ 2 := by
  have hpart : (36 : ℤ) * 1 ^ 2 + 52 * 1 * 0 + 39 * 0 ^ 2 = 1 * 6 ^ 2 := by norm_num
  have h := piezas_identity hpart s t
  rw [← ex4Form_def, ← ex4ParamY_eq_piezasY, ← ex4ParamZ_eq_piezasZ, ← ex4ParamU_eq_piezasU] at h
  simpa only [one_mul] using h

/-- For `(s, t) ≠ (0, 0)`, `ex4ParamU s t` is strictly positive. -/
theorem ex4ParamU_pos {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) : 0 < ex4ParamU s t := by
  rw [ex4ParamU_def]
  have hid : 6 * (216 * s ^ 2 + 312 * s * t + 234 * t ^ 2) =
      (36 * s + 26 * t) ^ 2 + 728 * t ^ 2 := by ring
  rcases hst with hs | ht
  · by_cases ht0 : t = 0
    · subst ht0
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      linarith
    · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      nlinarith [sq_nonneg (36 * s + 26 * t)]
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    nlinarith [sq_nonneg (36 * s + 26 * t)]

/-- Whenever `(s, t) ≠ (0, 0)`, `(ex4ParamY s t, ex4ParamZ s t) ≠ (0, 0)`. -/
theorem ex4Param_ne_zero {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    ex4ParamY s t ≠ 0 ∨ ex4ParamZ s t ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have hu : 0 < ex4ParamU s t := ex4ParamU_pos hst
  have hev := ex4Form_param_eval s t
  rw [h.1, h.2, ex4Form_eval] at hev
  nlinarith

/-- Rational norm-preserving vector parameterized by `(s, t)` and sign `eps ∈ {1, -1}`. -/
@[expose] def ex4FamilyRatVec (s t eps : ℤ) : Fin 3 → ℚ :=
  ![(-20 * (ex4ParamY s t : ℚ) + (eps : ℚ) * (ex4ParamU s t : ℚ)) / 13 -
      2 * (ex4ParamZ s t : ℚ),
    (ex4ParamY s t : ℚ), (ex4ParamZ s t : ℚ)]

theorem ex4FamilyRatVec_def (s t eps : ℤ) :
    ex4FamilyRatVec s t eps =
      ![(-20 * (ex4ParamY s t : ℚ) + (eps : ℚ) * (ex4ParamU s t : ℚ)) / 13 -
          2 * (ex4ParamZ s t : ℚ),
        (ex4ParamY s t : ℚ), (ex4ParamZ s t : ℚ)] := rfl

/-- Integer norm-preserving vector obtained by scaling `ex4FamilyRatVec s t eps` by `13`. -/
@[expose] def ex4FamilyIntVec (s t eps : ℤ) : Fin 3 → ℤ :=
  ![-20 * ex4ParamY s t + eps * ex4ParamU s t - 26 * ex4ParamZ s t,
    13 * ex4ParamY s t, 13 * ex4ParamZ s t]

theorem ex4FamilyIntVec_def (s t eps : ℤ) :
    ex4FamilyIntVec s t eps =
      ![-20 * ex4ParamY s t + eps * ex4ParamU s t - 26 * ex4ParamZ s t,
        13 * ex4ParamY s t, 13 * ex4ParamZ s t] := rfl

/-- Clearing the denominator `13` relates `ex4FamilyIntVec` and `ex4FamilyRatVec`. -/
theorem ex4FamilyIntVec_eq_smul_ratVec (s t eps : ℤ) :
    intVec (ex4FamilyIntVec s t eps) = (13 : ℝ) • ratVec (ex4FamilyRatVec s t eps) := by
  ext i
  fin_cases i <;>
    simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul, ratVec_apply, ex4FamilyIntVec_def,
      ex4FamilyRatVec_def] <;>
    push_cast <;> ring

/-- The lines spanned by `ratVec (ex4FamilyRatVec s t eps)` and
`intVec (ex4FamilyIntVec s t eps)` coincide. -/
theorem span_ratVec_ex4Family_eq_intVec (s t eps : ℤ) :
    ℝ ∙ ratVec (ex4FamilyRatVec s t eps) = ℝ ∙ intVec (ex4FamilyIntVec s t eps) := by
  rw [ex4FamilyIntVec_eq_smul_ratVec]
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 (13 : ℝ) (by norm_num)) _).symm

/-- Whenever `(s, t) ≠ (0, 0)`, `ex4FamilyIntVec s t eps` is nonzero. -/
theorem ex4FamilyIntVec_ne_zero {s t : ℤ} (eps : ℤ) (hst : s ≠ 0 ∨ t ≠ 0) :
    ex4FamilyIntVec s t eps ≠ 0 := by
  intro h
  rcases ex4Param_ne_zero hst with hy | hz
  · have h1 : ex4FamilyIntVec s t eps 1 = 0 := congrFun h 1
    rw [ex4FamilyIntVec_def] at h1
    change 13 * ex4ParamY s t = 0 at h1
    exact hy (by omega)
  · have h2 : ex4FamilyIntVec s t eps 2 = 0 := congrFun h 2
    rw [ex4FamilyIntVec_def] at h2
    change 13 * ex4ParamZ s t = 0 at h2
    exact hz (by omega)

/-- For `(s, t) ≠ (0, 0)` and `eps ∈ {1, -1}`, `intVec (ex4FamilyIntVec s t eps)` is a
norm-preserving vector for `ex4Matrix`. -/
theorem isNormPreservingVector_ex4FamilyIntVec {s t eps : ℤ} (heps : eps ∈ ({1, -1} : Set ℤ))
    (hst : s ≠ 0 ∨ t ≠ 0) :
    IsNormPreservingVector ex4Matrix (intVec (ex4FamilyIntVec s t eps)) := by
  rw [ex4FamilyIntVec_def, ex4_intVec_iff_discriminant_sq]
  refine ⟨?_, ?_⟩
  · rcases ex4Param_ne_zero hst with hy | hz
    · right; left; exact mul_ne_zero (by decide) hy
    · right; right; exact mul_ne_zero (by decide) hz
  · have hdioph :
        36 * (13 * ex4ParamY s t) ^ 2 + 52 * (13 * ex4ParamY s t) * (13 * ex4ParamZ s t) +
          39 * (13 * ex4ParamZ s t) ^ 2 = (13 * ex4ParamU s t) ^ 2 := by
      linear_combination 169 * ex4_param_diophantine s t
    have heps_sq : eps ^ 2 = 1 := by
      rcases heps with rfl | rfl <;> rfl
    have hlin :
        13 * (-20 * ex4ParamY s t + eps * ex4ParamU s t - 26 * ex4ParamZ s t) +
          20 * (13 * ex4ParamY s t) + 26 * (13 * ex4ParamZ s t) =
          eps * (13 * ex4ParamU s t) := by ring
    rw [hlin, mul_pow, heps_sq, one_mul, hdioph]

/-- For `(s, t) ≠ (0, 0)` and `eps ∈ {1, -1}`, `ℝ ∙ ratVec (ex4FamilyRatVec s t eps)` is an
integer norm-preserving line for `ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4FamilyRatVec {s t eps : ℤ}
    (heps : eps ∈ ({1, -1} : Set ℤ)) (hst : s ≠ 0 ∨ t ≠ 0) :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ ratVec (ex4FamilyRatVec s t eps)) := by
  rw [span_ratVec_ex4Family_eq_intVec, isIntegerNormPreservingLine_span_intVec_iff]
  have hv := isNormPreservingVector_ex4FamilyIntVec heps hst
  rw [isNormPreservingVector_iff, ne_eq, intVec_eq_zero_iff] at hv
  exact hv

/-- For `(s, t) ≠ (0, 0)` and `eps ∈ {1, -1}`, `ℝ ∙ intVec (ex4FamilyIntVec s t eps)` is an
integer norm-preserving line for `ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4FamilyIntVec {s t eps : ℤ}
    (heps : eps ∈ ({1, -1} : Set ℤ)) (hst : s ≠ 0 ∨ t ≠ 0) :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ intVec (ex4FamilyIntVec s t eps)) := by
  rw [← span_ratVec_ex4Family_eq_intVec]
  exact isIntegerNormPreservingLine_ex4FamilyRatVec heps hst

/-- `ex4Matrix` has at least one integer norm-preserving line. -/
theorem hasIntegerNormPreservingLine_ex4 : HasIntegerNormPreservingLine ex4Matrix :=
  (hasIntegerNormPreservingLine_iff ex4Matrix).mpr
    ⟨ℝ ∙ ratVec (ex4FamilyRatVec 1 1 1),
      isIntegerNormPreservingLine_ex4FamilyRatVec (Set.mem_insert 1 _) (Or.inl one_ne_zero)⟩

/-- For each `(s, t) ≠ (0, 0)`, the two choices `eps = 1` and `eps = -1` produce distinct
integer solution lines. -/
theorem ex4FamilyRatVec_lines_ne {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    ℝ ∙ ratVec (ex4FamilyRatVec s t 1) ≠ ℝ ∙ ratVec (ex4FamilyRatVec s t (-1)) := by
  intro heq
  have hmem : ratVec (ex4FamilyRatVec s t 1) ∈ ℝ ∙ ratVec (ex4FamilyRatVec s t (-1)) := by
    rw [← heq]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
  simp only [PiLp.smul_apply, smul_eq_mul, ratVec_apply, ex4FamilyRatVec_def, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  push_cast at h0 h1 h2
  have hc1 : c = 1 := by
    rcases ex4Param_ne_zero hst with hy | hz
    · have hyR : (ex4ParamY s t : ℝ) ≠ 0 := by exact_mod_cast hy
      exact mul_right_cancel₀ hyR (by simpa only [one_mul] using h1)
    · have hzR : (ex4ParamZ s t : ℝ) ≠ 0 := by exact_mod_cast hz
      exact mul_right_cancel₀ hzR (by simpa only [one_mul] using h2)
  rw [hc1, one_mul] at h0
  have hu : 0 < (ex4ParamU s t : ℝ) := by exact_mod_cast ex4ParamU_pos hst
  linarith

private lemma ex4_ratio_lt_of_lt {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    (36 * s₁ ^ 2 - 39) / (72 * s₁ + 52) < (36 * s₂ ^ 2 - 39) / (72 * s₂ + 52) := by
  have hd₁ : 0 < 72 * s₁ + 52 := by linarith
  have hd₂ : 0 < 72 * s₂ + 52 := by linarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff :
      (36 * s₂ ^ 2 - 39) * (72 * s₁ + 52) - (36 * s₁ ^ 2 - 39) * (72 * s₂ + 52) =
        (s₂ - s₁) * (2592 * s₁ * s₂ + 1872 * (s₁ + s₂) + 2808) := by ring
  have hpos : 0 < (s₂ - s₁) * (2592 * s₁ * s₂ + 1872 * (s₁ + s₂) + 2808) :=
    mul_pos (sub_pos.mpr hlt) (by have hs₂ : 0 ≤ s₂ := le_trans hs₁ hlt.le; nlinarith)
  linarith

/-- `ex4Matrix` admits infinitely many integer norm-preserving lines. -/
theorem infinite_isIntegerNormPreservingLine_ex4 :
    Set.Infinite {L | IsIntegerNormPreservingLine ex4Matrix L} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ℝ ∙ ratVec (ex4FamilyRatVec ((n : ℤ) + 2) 1 1)) ?_ ?_
  · intro n₁ n₂ heq
    dsimp only at heq
    have hmem : ratVec (ex4FamilyRatVec ((n₁ : ℤ) + 2) 1 1) ∈
        ℝ ∙ ratVec (ex4FamilyRatVec ((n₂ : ℤ) + 2) 1 1) := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    simp only [PiLp.smul_apply, smul_eq_mul, ratVec_apply, ex4FamilyRatVec_def, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val, ex4ParamY_def, ex4ParamZ_def, mul_one] at h1 h2
    push_cast at h1 h2
    have hratio :
        (36 * ((n₁ : ℝ) + 2) ^ 2 - 39) / (72 * ((n₁ : ℝ) + 2) + 52) =
          (36 * ((n₂ : ℝ) + 2) ^ 2 - 39) / (72 * ((n₂ : ℝ) + 2) + 52) := by
      have hd₁ : 72 * ((n₁ : ℝ) + 2) + 52 ≠ 0 := by positivity
      have hd₂ : 72 * ((n₂ : ℝ) + 2) + 52 ≠ 0 := by positivity
      rw [div_eq_div_iff hd₁ hd₂, ← h1, ← h2]
      ring
    rcases lt_trichotomy n₁ n₂ with hlt | heqn | hgt
    · have hltR : (n₁ : ℝ) + 2 < (n₂ : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
      linarith [ex4_ratio_lt_of_lt (by positivity) hltR]
    · exact heqn
    · have hltR : (n₂ : ℝ) + 2 < (n₁ : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hgt 2
      linarith [ex4_ratio_lt_of_lt (by positivity) hltR]
  · intro n
    exact isIntegerNormPreservingLine_ex4FamilyRatVec (Set.mem_insert 1 _) (Or.inr one_ne_zero)

/-! ### Concrete numerical examples for `(s, t) = (1, 1)` and `(1, 2)` -/

/-- For `(s, t) = (1, 1)` and `eps = 1`, `ex4FamilyRatVec` yields the line spanned by
`⟨-2402, -39, 1612⟩`. -/
theorem ex4Family_one_one_pos :
    ℝ ∙ ratVec (ex4FamilyRatVec 1 1 1) = ℝ ∙ intVec ![-2402, -39, 1612] := by
  have hint : ex4FamilyIntVec 1 1 1 = ![-2402, -39, 1612] := by
    ext i
    fin_cases i <;>
      simp [ex4FamilyIntVec_def, ex4ParamY_def, ex4ParamZ_def, ex4ParamU_def]
  rw [span_ratVec_ex4Family_eq_intVec, hint]

/-- For `(s, t) = (1, 1)` and `eps = -1`, `ex4FamilyRatVec` yields the line spanned by
`⟨-302, -3, 124⟩`. -/
theorem ex4Family_one_one_neg :
    ℝ ∙ ratVec (ex4FamilyRatVec 1 1 (-1)) = ℝ ∙ intVec ![-302, -3, 124] := by
  have hrat : ratVec (ex4FamilyRatVec 1 1 (-1)) = intVec ![-302, -3, 124] := by
    ext i
    fin_cases i <;>
      simp [ratVec_apply, intVec_apply, ex4FamilyRatVec_def, ex4ParamY_def, ex4ParamZ_def,
        ex4ParamU_def]; norm_num
  rw [hrat]

/-- The line spanned by `⟨-2402, -39, 1612⟩` is an integer norm-preserving line for
`ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4_neg2402_neg39_1612 :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ intVec ![-2402, -39, 1612]) := by
  rw [← ex4Family_one_one_pos]
  exact isIntegerNormPreservingLine_ex4FamilyRatVec (Set.mem_insert 1 _) (Or.inl one_ne_zero)

/-- The line spanned by `⟨-302, -3, 124⟩` is an integer norm-preserving line for
`ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4_neg302_neg3_124 :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ intVec ![-302, -3, 124]) := by
  rw [← ex4Family_one_one_neg]
  exact isIntegerNormPreservingLine_ex4FamilyRatVec
    (Set.mem_insert_of_mem 1 rfl) (Or.inl one_ne_zero)

/-- The two lines obtained for `(s, t) = (1, 1)` are distinct. -/
theorem ex4Family_one_one_lines_ne :
    ℝ ∙ intVec ![-2402, -39, 1612] ≠ ℝ ∙ intVec ![-302, -3, 124] := by
  rw [← ex4Family_one_one_pos, ← ex4Family_one_one_neg]
  exact ex4FamilyRatVec_lines_ne (Or.inl one_ne_zero)

/-- For `(s, t) = (1, 2)` and `eps = 1`, `ex4FamilyRatVec` yields the line spanned by
`⟨-4976, -1560, 4576⟩`. -/
theorem ex4Family_one_two_pos :
    ℝ ∙ ratVec (ex4FamilyRatVec 1 2 1) = ℝ ∙ intVec ![-4976, -1560, 4576] := by
  have hint : ex4FamilyIntVec 1 2 1 = ![-4976, -1560, 4576] := by
    ext i
    fin_cases i <;>
      simp [ex4FamilyIntVec_def, ex4ParamY_def, ex4ParamZ_def, ex4ParamU_def]
  rw [span_ratVec_ex4Family_eq_intVec, hint]

/-- For `(s, t) = (1, 2)` and `eps = -1`, `ex4FamilyRatVec` yields the line spanned by
`⟨-656, -120, 352⟩`. -/
theorem ex4Family_one_two_neg :
    ℝ ∙ ratVec (ex4FamilyRatVec 1 2 (-1)) = ℝ ∙ intVec ![-656, -120, 352] := by
  have hrat : ratVec (ex4FamilyRatVec 1 2 (-1)) = intVec ![-656, -120, 352] := by
    ext i
    fin_cases i <;>
      simp [ratVec_apply, intVec_apply, ex4FamilyRatVec_def, ex4ParamY_def, ex4ParamZ_def,
        ex4ParamU_def]; norm_num
  rw [hrat]

/-- The line spanned by `⟨-4976, -1560, 4576⟩` is an integer norm-preserving line for
`ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4_neg4976_neg1560_4576 :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ intVec ![-4976, -1560, 4576]) := by
  rw [← ex4Family_one_two_pos]
  exact isIntegerNormPreservingLine_ex4FamilyRatVec (Set.mem_insert 1 _) (Or.inl one_ne_zero)

/-- The line spanned by `⟨-656, -120, 352⟩` is an integer norm-preserving line for
`ex4Matrix`. -/
theorem isIntegerNormPreservingLine_ex4_neg656_neg120_352 :
    IsIntegerNormPreservingLine ex4Matrix (ℝ ∙ intVec ![-656, -120, 352]) := by
  rw [← ex4Family_one_two_neg]
  exact isIntegerNormPreservingLine_ex4FamilyRatVec
    (Set.mem_insert_of_mem 1 rfl) (Or.inl one_ne_zero)

/-- The two lines obtained for `(s, t) = (1, 2)` are distinct. -/
theorem ex4Family_one_two_lines_ne :
    ℝ ∙ intVec ![-4976, -1560, 4576] ≠ ℝ ∙ intVec ![-656, -120, 352] := by
  rw [← ex4Family_one_two_pos, ← ex4Family_one_two_neg]
  exact ex4FamilyRatVec_lines_ne (Or.inl one_ne_zero)

end Papers.arxiv_2106_12019

end
