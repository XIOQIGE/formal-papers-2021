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

public import Papers.arxiv_2106_12019.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Data.Rat.Lemmas

/-!
# Length-Preserving Directions: The 2 × 2 Case

Formalization of Section 3 (`The 2 × 2 case`, lines 152–482) of Juan Tolosa,
*"Length-Preserving Directions and Some Diophantine Equations"* (`arXiv:2106.12019v1`),
proved under standard Lean axioms:

- Section 3.1: explicit `2 × 2` Gram quadratic form, both the analytic First Proof and the
  spectral / geometric Second Proof of `a^2 + b^2 + c^2 + d^2 ≥ 1 + (a * d - b * c)^2`, the
  ellipse half-axes `1 / √λ_max` and `1 / √λ_min`, and the ellipse–unit circle intersection
  characterization.
- Section 3.2: the rational-slope dichotomy for integer solution lines, the `(3/5, 4/5)`
  two-parameter family (including full two-line classification and orthogonal degeneracy), the
  integer discriminant criterion `p^2 - (m - 1) * (n - 1) = k^2`, transpose invariance, the four
  two-parameter integer families with explicit `k` formula and their transposes, and Robert
  Lopez's general two-parameter family (orthogonal degeneracy, full two-line classification,
  the `(4, -2)` and `(2, -3)` examples, and the `(3, -2)` tangency uniqueness case).

## Main declarations

- `Papers.arxiv_2106_12019.mat2`, `Papers.arxiv_2106_12019.quadFormFin2`,
  `Papers.arxiv_2106_12019.quadFormFin2_mat2`,
  `Papers.arxiv_2106_12019.isNormPreservingVector_fin2_iff_quadFormFin2`: explicit `2 × 2`
  matrix constructor and Gram quadratic form `Φ(x, y)`.
- `Papers.arxiv_2106_12019.hasNormPreservingLine_fin2_iff_analytic`,
  `Papers.arxiv_2106_12019.charpoly_toEuclideanLin_gram`,
  `Papers.arxiv_2106_12019.gramEigenvalues_fin2_sum`,
  `Papers.arxiv_2106_12019.gramEigenvalues_fin2_mul`,
  `Papers.arxiv_2106_12019.boundOne`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_fin2_iff_spectral`,
  `Papers.arxiv_2106_12019.ellipse_semiAxis_mem`,
  `Papers.arxiv_2106_12019.ellipse_semiAxis_norm`,
  `Papers.arxiv_2106_12019.ellipse_norm_bounds`,
  `Papers.arxiv_2106_12019.ellipse_halfAxes_sharp`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_fin2_iff_ellipse_inter_sphere_nonempty`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_fin2_iff`: analytic and spectral proofs of
  Theorem 1, ellipse half-axes, and equivalence with ellipse–circle intersection.
- `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_iff_vertical_or_rat_slope`,
  `Papers.arxiv_2106_12019.threeFifthsMatrix`,
  `Papers.arxiv_2106_12019.threeFifthsMatrix_mem_orthogonalGroup_iff`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_threeFifthsMatrix_of_orthogonal`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_threeFifthsMatrix_iff`,
  `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_threeFifthsMatrix_v2_rat`: rational-slope
  dichotomy and full classification of the `(3/5, 4/5)` family.
- `Papers.arxiv_2106_12019.hasIntegerNormPreservingLine_mat2_iff_of_ne_one`,
  `Papers.arxiv_2106_12019.hasIntegerNormPreservingLine_mat2_iff_sq`,
  `Papers.arxiv_2106_12019.hasIntegerNormPreservingLine_fin2_transpose_iff`: integer
  discriminant criterion and transpose invariance.
- `Papers.arxiv_2106_12019.sq_add_sq_eq_two_iff_abs_eq_one`,
  `Papers.arxiv_2106_12019.pm_family_k_formula`,
  `Papers.arxiv_2106_12019.hasIntegerNormPreservingLine_pm_family`,
  `Papers.arxiv_2106_12019.hasIntegerNormPreservingLine_pm_family_transpose`,
  `Papers.arxiv_2106_12019.lopezFamilyMatrix`,
  `Papers.arxiv_2106_12019.lopezFamily_k_eq`,
  `Papers.arxiv_2106_12019.lopezFamilyMatrix_mem_orthogonalGroup_iff`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_lopezFamilyMatrix_iff`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_lopezExampleMatrix_iff`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_lopezFamily_two_neg_three_iff`,
  `Papers.arxiv_2106_12019.existsUnique_isNormPreservingLine_lopezFamily_three_neg_two`:
  four two-parameter families, explicit `k` formulas, transposes, and Lopez's general family.

## Source correspondence

Anchored to `LenghPreservDirsTolosa.tex` (`arXiv:2106.12019v1`):

- Section 3.1 (lines 165–204, Eqs. ``–``, ``): `mat2`,
  `mat2_transpose_mul_self`, `quadFormFin2`, `quadFormFin2_mat2`,
  `isNormPreservingVector_fin2_iff_quadFormFin2`.
- Section 3.1, Theorem 1, First Proof (lines 206–259, Eqs. ``,
  ``): `fin2_gram_det_identity`, `fin2_discriminant_eq`,
  `fin2_quadForm_ne_zero_left`, `fin2_quadForm_ratio_sq_iff`, `fin2_quadForm_ratio_iff`,
  `hasNormPreservingLine_fin2_iff_analytic`.
- Section 3.1, Theorem 1, Second Proof (lines 262–332, Eqs. ``,
  ``): `charpoly_toEuclideanLin_gram`, `gramEigenvalues_fin2_sum`,
  `gramEigenvalues_fin2_mul`, `boundOne`, `gramEigenvalues_fin2_one_le_of_trace_ge`,
  `hasNormPreservingLine_fin2_iff_spectral`, `ellipse_semiAxis_mem`,
  `ellipse_semiAxis_mem_norm_sq`, `ellipse_semiAxis_norm`, `ellipse_norm_bounds`,
  `ellipse_halfAxes_sharp`, `hasNormPreservingLine_fin2_iff_ellipse_inter_sphere_nonempty`,
  `hasNormPreservingLine_fin2_iff`.
- Section 3.2 (lines 343–347 footnote; lines 363–368):
  `isIntegerNormPreservingLine_iff_vertical_or_rat_slope`, `threeFifthsMatrix`,
  `threeFifthsMatrix_mem_orthogonalGroup_iff`,
  `isNormPreservingLine_threeFifthsMatrix_of_orthogonal`,
  `isNormPreservingVector_threeFifthsMatrix_v1`, `isNormPreservingVector_threeFifthsMatrix_v2`,
  `isNormPreservingLine_threeFifthsMatrix_iff`,
  `isIntegerNormPreservingLine_threeFifthsMatrix_v2_rat`.
- Section 3.2 (lines 372–386, Eq. ``):
  `hasIntegerNormPreservingLine_mat2_of_sq_add_sq_eq_one`,
  `hasIntegerNormPreservingLine_mat2_iff_of_ne_one`,
  `hasIntegerNormPreservingLine_mat2_iff_sq`, `hasIntegerNormPreservingLine_fin2_transpose_iff`.
- Section 3.2 (lines 388–432, Eqs. ``–``, ``):
  `sq_add_sq_eq_two_iff_abs_eq_one`, `sub_sq_add_sub_sq_eq_two_iff`,
  `diophantine_ansatz_implies_eq4_eq5`, `pm_family_k_formula`, `pm_family_eq5_iff`,
  `isNormPreservingVector_pm_family_v1`, `hasIntegerNormPreservingLine_pm_family`,
  `hasIntegerNormPreservingLine_pm_family_transpose`.
- Section 3.2 (lines 434–481, Eq. ``): `lopezFamilyMatrix`,
  `lopezFamily_k_eq`, `lopezFamily_k_identities`, `lopezFamilyMatrix_mem_orthogonalGroup_iff`,
  `isNormPreservingLine_lopezFamilyMatrix_of_orthogonal`, `lopezFamilyMatrix_four_neg_two`,
  `isNormPreservingVector_lopezFamilyMatrix_v1`, `isNormPreservingVector_lopezFamilyMatrix_v2`,
  `isNormPreservingLine_lopezFamilyMatrix_iff`, `isIntegerNormPreservingLine_lopezFamilyMatrix_iff`,
  `lopezFamilyMatrix_v2_four_neg_two`, `isNormPreservingLine_lopezExampleMatrix_iff`,
  `span_intVec_sixteen_neg_twelve_eq`, `isNormPreservingLine_lopezFamily_two_neg_three_iff`,
  `lopezFamily_two_neg_three_lines_ne`, `isNormPreservingLine_lopezFamily_three_neg_two_iff`,
  `existsUnique_isNormPreservingLine_lopezFamily_three_neg_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

/-! ### Private `Fin 2` coordinate helpers -/

private lemma toLp2_fin2_zero : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by
  ext i; fin_cases i <;> simp

private lemma toLp2_fin2_neg (x y : ℝ) : WithLp.toLp 2 ![-x, -y] = -WithLp.toLp 2 ![x, y] := by
  ext i; fin_cases i <;> simp

private lemma toLp2_fin2_smul (c x y : ℝ) :
    WithLp.toLp 2 ![c * x, c * y] = c • WithLp.toLp 2 ![x, y] := by
  ext i; fin_cases i <;> simp

private lemma toLp2_fin2_coords (v : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ![v 0, v 1] = v := by
  ext i; fin_cases i <;> simp

private lemma toLp2_fin2_eq_zero_iff (x y : ℝ) :
    WithLp.toLp 2 ![x, y] = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; exact toLp2_fin2_zero⟩
  have h0 : (WithLp.toLp 2 ![x, y]) 0 = 0 := congrArg (fun v ↦ v 0) h
  have h1 : (WithLp.toLp 2 ![x, y]) 1 = 0 := congrArg (fun v ↦ v 1) h
  simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using And.intro h0 h1

private lemma intVec_fin2_eq (x y : ℤ) : intVec ![x, y] = WithLp.toLp 2 ![(x : ℝ), (y : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma ratVec_fin2_eq (x y : ℚ) : ratVec ![x, y] = WithLp.toLp 2 ![(x : ℝ), (y : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma norm_sq_toLp2_fin2 (x y : ℝ) : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### 2 × 2 matrix helper and Gram quadratic form -/

/-- Explicit constructor for a `2 × 2` real matrix `[[a, b], [c, d]]`. -/
@[expose] def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, b], ![c, d]]

theorem mat2_def (a b c d : ℝ) :
    mat2 a b c d = Matrix.of ![![a, b], ![c, d]] := rfl

@[simp, grind =]
theorem mat2_apply_zero_zero (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl

@[simp, grind =]
theorem mat2_apply_zero_one (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl

@[simp, grind =]
theorem mat2_apply_one_zero (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl

@[simp, grind =]
theorem mat2_apply_one_one (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-- Any `2 × 2` real matrix equals `mat2` of its four entries. -/
theorem mat2_eta (A : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `mat2 a b c d`. -/
@[simp, grind =]
theorem mat2_det (a b c d : ℝ) : (mat2 a b c d).det = a * d - b * c := by
  rw [mat2_def, Matrix.det_fin_two]; rfl

/-- Transpose of `mat2 a b c d`. -/
@[simp, grind =]
theorem mat2_transpose (a b c d : ℝ) : (mat2 a b c d)ᵀ = mat2 a c b d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries `m = a² + c²`, `n = b² + d²`, `p = ab + cd` of the Gram matrix
`Aᵀ * A` for `A = mat2 a b c d`. -/
theorem mat2_transpose_mul_self (a b c d : ℝ) :
    (mat2 a b c d)ᵀ * mat2 a b c d =
      mat2 (a ^ 2 + c ^ 2) (a * b + c * d) (a * b + c * d) (b ^ 2 + d ^ 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat2_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Trace of the Gram matrix `Aᵀ * A` for `A = mat2 a b c d`. -/
theorem mat2_transpose_mul_self_trace (a b c d : ℝ) :
    ((mat2 a b c d)ᵀ * mat2 a b c d).trace = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [mat2_transpose_mul_self, Matrix.trace_fin_two]
  simp only [Fin.isValue, mat2_apply_zero_zero, mat2_apply_one_one]; ring

/-- Trace of the Gram matrix `Aᵀ * A` for a general `2 × 2` real matrix `A`. -/
theorem transpose_mul_self_fin2_trace (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Aᵀ * A).trace = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  conv_lhs => rw [← mat2_eta A]
  exact mat2_transpose_mul_self_trace (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- Action of `(mat2 a b c d).toEuclideanLin` on coordinate vectors. -/
theorem toEuclideanLin_mat2_apply (a b c d x y : ℝ) :
    (mat2 a b c d).toEuclideanLin (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![a * x + b * y, c * x + d * y] := by
  ext i; fin_cases i <;> (simp [mat2_def, Matrix.toLpLin_apply]; ring)

/-- The Gram quadratic form `⟪v, (Aᵀ * A - 1) v⟫_ℝ` at `v = ⟨x, y⟩` in `ℝ²`. -/
@[expose] noncomputable def quadFormFin2 (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  ⟪WithLp.toLp 2 ![x, y], (Aᵀ * A - 1).toEuclideanLin (WithLp.toLp 2 ![x, y])⟫_ℝ

theorem quadFormFin2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadFormFin2 A x y =
      ⟪WithLp.toLp 2 ![x, y], (Aᵀ * A - 1).toEuclideanLin (WithLp.toLp 2 ![x, y])⟫_ℝ := rfl

@[simp, grind =]
theorem quadFormFin2_zero (A : Matrix (Fin 2) (Fin 2) ℝ) : quadFormFin2 A 0 0 = 0 := by
  rw [quadFormFin2_def, toLp2_fin2_zero, map_zero, inner_zero_left]

@[simp, grind =]
theorem quadFormFin2_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadFormFin2 A (-x) (-y) = quadFormFin2 A x y := by
  rw [quadFormFin2_def, quadFormFin2_def, toLp2_fin2_neg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg]

@[simp, grind =]
theorem quadFormFin2_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c x y : ℝ) :
    quadFormFin2 A (c * x) (c * y) = c ^ 2 * quadFormFin2 A x y := by
  rw [quadFormFin2_def, quadFormFin2_def, toLp2_fin2_smul, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]; ring

/-- `quadFormFin2 A x y` equals `‖A ⟨x, y⟩‖² - (x² + y²)`. -/
theorem quadFormFin2_eq_norm_sq_sub (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    quadFormFin2 A x y =
      ‖A.toEuclideanLin (WithLp.toLp 2 ![x, y])‖ ^ 2 - (x ^ 2 + y ^ 2) := by
  rw [quadFormFin2_def, map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, ← norm_sq_toEuclideanLin_eq_inner_gram,
    norm_sq_toLp2_fin2]

/-- Evaluation of `quadFormFin2` on the coordinates of any `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem quadFormFin2_coords (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    quadFormFin2 A (v 0) (v 1) = ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ := by
  rw [quadFormFin2_def, toLp2_fin2_coords]

/-- Explicit expansion of `quadFormFin2 (mat2 a b c d) x y` as
`(a² + c² - 1) x² + 2 (a b + c d) x y + (b² + d² - 1) y²`. -/
theorem quadFormFin2_mat2 (a b c d x y : ℝ) :
    quadFormFin2 (mat2 a b c d) x y =
      (a ^ 2 + c ^ 2 - 1) * x ^ 2 + 2 * (a * b + c * d) * x * y +
        (b ^ 2 + d ^ 2 - 1) * y ^ 2 := by
  rw [quadFormFin2_eq_norm_sq_sub, toEuclideanLin_mat2_apply, norm_sq_toLp2_fin2]; ring

/-- A vector `⟨x, y⟩` in `ℝ²` is norm-preserving for `A` iff `(x, y) ≠ (0, 0)` and
`quadFormFin2 A x y = 0`. -/
theorem isNormPreservingVector_fin2_iff_quadFormFin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : ℝ) :
    IsNormPreservingVector A (WithLp.toLp 2 ![x, y]) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ quadFormFin2 A x y = 0 := by
  rw [isNormPreservingVector_iff_inner_gram, ← quadFormFin2_def]
  refine and_congr_left fun _ ↦ ?_
  rw [ne_eq, toLp2_fin2_eq_zero_iff]; tauto

/-- Coordinate characterization of norm preservation for `mat2 a b c d`. -/
theorem isNormPreservingVector_fin2_mat2_iff (a b c d x y : ℝ) :
    IsNormPreservingVector (mat2 a b c d) (WithLp.toLp 2 ![x, y]) ↔
      (x ≠ 0 ∨ y ≠ 0) ∧
        (a ^ 2 + c ^ 2 - 1) * x ^ 2 + 2 * (a * b + c * d) * x * y +
          (b ^ 2 + d ^ 2 - 1) * y ^ 2 = 0 := by
  rw [isNormPreservingVector_fin2_iff_quadFormFin2, quadFormFin2_mat2]

/-! ### Analytic First Proof -/

/-- Algebraic identity relating `(a² + c²) - (a d - b c)² - (a b + c d)²` to `1 - (b² + d²)`. -/
theorem fin2_gram_det_identity (a b c d : ℝ) :
    (a ^ 2 + c ^ 2) - (a * d - b * c) ^ 2 - (a * b + c * d) ^ 2 =
      (1 - (b ^ 2 + d ^ 2)) * (a ^ 2 + c ^ 2) := by ring

/-- Discriminant identity `p² - (m - 1)(n - 1) = m + n - 1 - (a d - b c)²`. -/
theorem fin2_discriminant_eq (a b c d : ℝ) :
    (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 1 - (a * d - b * c) ^ 2 := by ring

/-- When `b² + d² ≠ 1`, every nontrivial solution of `Φ(x, y) = 0` satisfies `x ≠ 0`. -/
theorem fin2_quadForm_ne_zero_left {a b c d x y : ℝ} (hn : b ^ 2 + d ^ 2 ≠ 1)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hq : quadFormFin2 (mat2 a b c d) x y = 0) : x ≠ 0 := by
  intro hx
  rw [quadFormFin2_mat2, hx] at hq
  have hy0 : (b ^ 2 + d ^ 2 - 1) * y ^ 2 = 0 := by nlinarith
  have hn1 : b ^ 2 + d ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hn
  have hy : y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left hn1)
  exact hxy.elim (· hx) (· hy)

/-- Completed-square ratio characterization when `b² + d² ≠ 1` and `x ≠ 0`. -/
theorem fin2_quadForm_ratio_sq_iff {a b c d x y : ℝ} (hn : b ^ 2 + d ^ 2 ≠ 1) (hx : x ≠ 0) :
    quadFormFin2 (mat2 a b c d) x y = 0 ↔
      ((b ^ 2 + d ^ 2 - 1) * (y / x) + (a * b + c * d)) ^ 2 =
        (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) := by
  have hn1 : b ^ 2 + d ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hn
  have hid :
      ((b ^ 2 + d ^ 2 - 1) * (y / x) + (a * b + c * d)) ^ 2 -
          ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)) =
        (b ^ 2 + d ^ 2 - 1) / x ^ 2 * quadFormFin2 (mat2 a b c d) x y := by
    rw [quadFormFin2_mat2]; field_simp [hx]; ring
  have hmul :
      (b ^ 2 + d ^ 2 - 1) / x ^ 2 * quadFormFin2 (mat2 a b c d) x y = 0 ↔
        quadFormFin2 (mat2 a b c d) x y = 0 := by simp [hn1, hx]
  rw [← hmul, ← hid, sub_eq_zero]

/-- Quadratic-formula slope characterization when `b² + d² ≠ 1`, `x ≠ 0`, and the discriminant
is nonnegative. -/
theorem fin2_quadForm_ratio_iff {a b c d x y : ℝ} (hn : b ^ 2 + d ^ 2 ≠ 1) (hx : x ≠ 0)
    (hΔ : 0 ≤ (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)) :
    quadFormFin2 (mat2 a b c d) x y = 0 ↔
      y / x = (-(a * b + c * d) +
          Real.sqrt ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1))) /
            (b ^ 2 + d ^ 2 - 1) ∨
        y / x = (-(a * b + c * d) -
          Real.sqrt ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1))) /
            (b ^ 2 + d ^ 2 - 1) := by
  have hn1 : b ^ 2 + d ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hn
  have hΔsq :
      Real.sqrt ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)) ^ 2 =
        (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) :=
    Real.sq_sqrt hΔ
  rw [fin2_quadForm_ratio_sq_iff hn hx]
  conv_lhs => rhs; rw [← hΔsq]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h)
  · exact Or.inl (eq_div_of_mul_eq hn1 (by linarith))
  · exact Or.inr (eq_div_of_mul_eq hn1 (by linarith))
  · have hm : (b ^ 2 + d ^ 2 - 1) * (y / x) = -(a * b + c * d) +
        Real.sqrt ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)) := by
      rw [h, mul_div_cancel₀ _ hn1]
    exact Or.inl (by linarith)
  · have hm : (b ^ 2 + d ^ 2 - 1) * (y / x) = -(a * b + c * d) -
        Real.sqrt ((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)) := by
      rw [h, mul_div_cancel₀ _ hn1]
    exact Or.inr (by linarith)

/-- **Analytic norm-preserving characterization in dimension 2**: a real matrix `mat2 a b c d`
has a norm-preserving line iff `1 + det(mat2 a b c d)² ≤ a² + b² + c² + d²`. -/
theorem hasNormPreservingLine_fin2_iff_analytic (a b c d : ℝ) :
    HasNormPreservingLine (mat2 a b c d) ↔
      1 + (mat2 a b c d).det ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [hasNormPreservingLine_iff_hasNormPreservingVector, hasNormPreservingVector_iff, mat2_det]
  by_cases hn : b ^ 2 + d ^ 2 = 1
  · constructor
    · intro _; have hid := fin2_gram_det_identity a b c d; nlinarith [sq_nonneg (a * b + c * d)]
    · intro _
      refine ⟨WithLp.toLp 2 ![0, 1], (isNormPreservingVector_fin2_iff_quadFormFin2 _ 0 1).mpr ?_⟩
      refine ⟨Or.inr one_ne_zero, ?_⟩; rw [quadFormFin2_mat2, hn]; ring
  · constructor
    · rintro ⟨v, hv⟩
      rw [← toLp2_fin2_coords v, isNormPreservingVector_fin2_iff_quadFormFin2] at hv
      have hx : v 0 ≠ 0 := fin2_quadForm_ne_zero_left hn hv.1 hv.2
      have hsq := (fin2_quadForm_ratio_sq_iff hn hx).mp hv.2
      have hnonneg : 0 ≤ (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) := by
        rw [← hsq]; exact sq_nonneg _
      linarith [fin2_discriminant_eq a b c d]
    · intro hcond
      set D := (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1)
      have hD : 0 ≤ D := by dsimp [D]; linarith [fin2_discriminant_eq a b c d]
      let x : ℝ := b ^ 2 + d ^ 2 - 1
      let y : ℝ := -(a * b + c * d) + Real.sqrt D
      have hx : x ≠ 0 := sub_ne_zero.mpr hn
      refine ⟨WithLp.toLp 2 ![x, y], (isNormPreservingVector_fin2_iff_quadFormFin2 _ x y).mpr ?_⟩
      refine ⟨Or.inl hx, ?_⟩
      rw [quadFormFin2_mat2]
      have hsqrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
      have hzero : (a ^ 2 + c ^ 2 - 1) * x + 2 * (a * b + c * d) * y + y ^ 2 = 0 := by
        dsimp [x, y]
        nlinarith [hsqrt, show D = (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) *
          (b ^ 2 + d ^ 2 - 1) from rfl]
      change (a ^ 2 + c ^ 2 - 1) * x ^ 2 + 2 * (a * b + c * d) * x * y + x * y ^ 2 = 0
      linear_combination x * hzero

/-! ### Geometric / Spectral Second Proof -/

private lemma gram_isSymmetric (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Aᵀ * A).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self A))

/-- Characteristic polynomial of the `2 × 2` Gram operator `(Aᵀ * A).toEuclideanLin`:
`λ² - trace(Aᵀ * A) λ + det(A)²`. -/
theorem charpoly_toEuclideanLin_gram (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Aᵀ * A).toEuclideanLin.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Aᵀ * A).trace * Polynomial.X +
        Polynomial.C (A.det ^ 2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (Aᵀ * A).toEuclideanLin = Aᵀ * A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin b b (Aᵀ * A)
  rw [← LinearMap.charpoly_toMatrix (Aᵀ * A).toEuclideanLin b, hmat, Matrix.charpoly_fin_two,
    Matrix.det_mul, Matrix.det_transpose, ← sq]

private lemma charpoly_gram_eq_expanded (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Polynomial.X ^ 2 - Polynomial.C (Aᵀ * A).trace * Polynomial.X + Polynomial.C (A.det ^ 2) =
      Polynomial.X ^ 2 -
        Polynomial.C (gramEigenvalues A 0 + gramEigenvalues A 1) * Polynomial.X +
        Polynomial.C (gramEigenvalues A 0 * gramEigenvalues A 1) := by
  have hcp := (gram_isSymmetric A).charpoly_eq finrank_euclideanSpace_fin
  rw [← gramEigenvalues_def, charpoly_toEuclideanLin_gram, Fin.prod_univ_two] at hcp
  simp only [RCLike.ofReal_real_eq_id, Function.id_def] at hcp
  rw [hcp, Polynomial.C_add, Polynomial.C_mul]; ring

/-- The sum of the two Gram eigenvalues equals `trace (Aᵀ * A)`. -/
theorem gramEigenvalues_fin2_sum (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gramEigenvalues A 0 + gramEigenvalues A 1 = (Aᵀ * A).trace := by
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) (charpoly_gram_eq_expanded A)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
  norm_num at hcoeff; linarith

/-- The product of the two Gram eigenvalues equals `det(A)²`. -/
theorem gramEigenvalues_fin2_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gramEigenvalues A 0 * gramEigenvalues A 1 = A.det ^ 2 := by
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) (charpoly_gram_eq_expanded A)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
  norm_num at hcoeff; linarith

/-- Lower bound on the largest Gram eigenvalue:
when `1 + det(A)² ≤ trace(Aᵀ * A)`, one has `max (det(A)²) 1 ≤ gramEigenvalues A 0`. -/
theorem boundOne (A : Matrix (Fin 2) (Fin 2) ℝ) (h : 1 + A.det ^ 2 ≤ (Aᵀ * A).trace) :
    max (A.det ^ 2) 1 ≤ gramEigenvalues A 0 := by
  have hsum := gramEigenvalues_fin2_sum A
  have hmul := gramEigenvalues_fin2_mul A
  have hant : gramEigenvalues A 1 ≤ gramEigenvalues A 0 :=
    gramEigenvalues_antitone A (by decide)
  have hdiff_nonneg : 0 ≤ gramEigenvalues A 0 - gramEigenvalues A 1 := sub_nonneg.mpr hant
  have ht_ge : 1 + A.det ^ 2 ≤ gramEigenvalues A 0 + gramEigenvalues A 1 := hsum ▸ h
  have hsq : (1 - A.det ^ 2) ^ 2 ≤ (gramEigenvalues A 0 - gramEigenvalues A 1) ^ 2 := by
    nlinarith [sq_nonneg A.det]
  have habs : |1 - A.det ^ 2| ≤ gramEigenvalues A 0 - gramEigenvalues A 1 := by
    have hsqrt : Real.sqrt ((1 - A.det ^ 2) ^ 2) ≤
        Real.sqrt ((gramEigenvalues A 0 - gramEigenvalues A 1) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hdiff_nonneg] at hsqrt
  refine max_le ?_ (by linarith [le_trans (le_abs_self (1 - A.det ^ 2)) habs])
  rcases le_total (A.det ^ 2) 1 with hΔ | hΔ
  · linarith [le_trans (le_abs_self (1 - A.det ^ 2)) habs]
  · have hneg : A.det ^ 2 - 1 ≤ |1 - A.det ^ 2| := by
      rw [abs_of_nonpos (by linarith)]; ring_nf; rfl
    linarith [le_trans hneg habs]

/-- Under `1 + det(A)² ≤ trace(Aᵀ * A)`, the smallest Gram eigenvalue satisfies `λ₁ ≤ 1`. -/
theorem gramEigenvalues_fin2_one_le_of_trace_ge (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : 1 + A.det ^ 2 ≤ (Aᵀ * A).trace) : gramEigenvalues A 1 ≤ 1 := by
  have hbound := boundOne A h
  have h0_ge_one : 1 ≤ gramEigenvalues A 0 := le_trans (le_max_right _ _) hbound
  have h0_ge_det : A.det ^ 2 ≤ gramEigenvalues A 0 := le_trans (le_max_left _ _) hbound
  have hmul := gramEigenvalues_fin2_mul A
  nlinarith

/-- **Spectral norm-preserving characterization in dimension 2**: `HasNormPreservingLine A`
holds iff `1 + det(A)² ≤ trace(Aᵀ * A)`, proved via the Gram eigenvalue straddling criterion. -/
theorem hasNormPreservingLine_fin2_iff_spectral (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasNormPreservingLine A ↔ 1 + A.det ^ 2 ≤ (Aᵀ * A).trace := by
  rw [hasNormPreservingLine_iff_gramEigenvalues_straddle_one]
  change (gramEigenvalues A 1 ≤ 1 ∧ 1 ≤ gramEigenvalues A 0) ↔ 1 + A.det ^ 2 ≤ (Aᵀ * A).trace
  refine ⟨fun ⟨hmin, hmax⟩ ↦ ?_, fun h ↦
    ⟨gramEigenvalues_fin2_one_le_of_trace_ge A h, le_trans (le_max_right _ _) (boundOne A h)⟩⟩
  have hprod : 0 ≤ (gramEigenvalues A 0 - 1) * (1 - gramEigenvalues A 1) :=
    mul_nonneg (sub_nonneg.mpr hmax) (sub_nonneg.mpr hmin)
  linarith [gramEigenvalues_fin2_sum A, gramEigenvalues_fin2_mul A]

/-- The level set `{v | ‖A v‖² = 1}` equals `{v | ⟪v, (Aᵀ * A) v⟫_ℝ = 1}`. -/
theorem ellipse_eq_gram_level_set (A : Matrix (Fin 2) (Fin 2) ℝ) :
    {v : EuclideanSpace ℝ (Fin 2) | ‖A.toEuclideanLin v‖ ^ 2 = 1} =
      {v : EuclideanSpace ℝ (Fin 2) | ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = 1} := by
  ext v; simp only [Set.mem_ofPred_eq, norm_sq_toEuclideanLin_eq_inner_gram]

private lemma gramEigenvalues_fin2_pos_of_one_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < gramEigenvalues A 1) (i : Fin 2) : 0 < gramEigenvalues A i := by
  fin_cases i
  · exact lt_of_lt_of_le hpos (gramEigenvalues_antitone A (by decide))
  · exact hpos

/-- When `0 < gramEigenvalues A 1`, the semi-axis point `(1 / √(λ_i)) • b_i` lies on the
ellipse `{v | ⟪v, (Aᵀ * A) v⟫_ℝ = 1}`. -/
theorem ellipse_semiAxis_mem (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : 0 < gramEigenvalues A 1) (i : Fin 2) :
    ((1 / Real.sqrt (gramEigenvalues A i)) • gramEigenvectorBasis A i) ∈
      {v : EuclideanSpace ℝ (Fin 2) | ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = 1} := by
  have hi : 0 < gramEigenvalues A i := gramEigenvalues_fin2_pos_of_one_pos hpos i
  have hsq : Real.sqrt (gramEigenvalues A i) ^ 2 = gramEigenvalues A i := Real.sq_sqrt hi.le
  change ⟪(1 / Real.sqrt (gramEigenvalues A i)) • gramEigenvectorBasis A i,
    (Aᵀ * A).toEuclideanLin
      ((1 / Real.sqrt (gramEigenvalues A i)) • gramEigenvectorBasis A i)⟫_ℝ = 1
  rw [← norm_sq_toEuclideanLin_eq_inner_gram, map_smul, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
    norm_sq_toEuclideanLin_gramEigenvectorBasis, one_div, inv_pow, hsq,
    inv_mul_cancel₀ hi.ne']

/-- Equivalent `‖A v‖² = 1` form of `ellipse_semiAxis_mem`. -/
theorem ellipse_semiAxis_mem_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : 0 < gramEigenvalues A 1) (i : Fin 2) :
    ((1 / Real.sqrt (gramEigenvalues A i)) • gramEigenvectorBasis A i) ∈
      {v : EuclideanSpace ℝ (Fin 2) | ‖A.toEuclideanLin v‖ ^ 2 = 1} := by
  rw [ellipse_eq_gram_level_set]
  exact ellipse_semiAxis_mem A hpos i

/-- The semi-axis point `(1 / √(λ_i)) • b_i` has Euclidean norm `1 / √(λ_i)`. -/
theorem ellipse_semiAxis_norm (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    ‖(1 / Real.sqrt (gramEigenvalues A i)) • gramEigenvectorBasis A i‖ =
      1 / Real.sqrt (gramEigenvalues A i) := by
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)),
    (gramEigenvectorBasis A).orthonormal.1 i, mul_one]

/-- When `0 < gramEigenvalues A 1`, every point `v` on the ellipse `{v | ⟪v, (Aᵀ * A) v⟫_ℝ = 1}`
satisfies the sharp norm bounds `1 / √(λ_0) ≤ ‖v‖ ≤ 1 / √(λ_1)`. -/
theorem ellipse_norm_bounds (A : Matrix (Fin 2) (Fin 2) ℝ) (hpos : 0 < gramEigenvalues A 1)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ {v : EuclideanSpace ℝ (Fin 2) | ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = 1}) :
    1 / Real.sqrt (gramEigenvalues A 0) ≤ ‖v‖ ∧ ‖v‖ ≤ 1 / Real.sqrt (gramEigenvalues A 1) := by
  have hAv : ‖A.toEuclideanLin v‖ ^ 2 = 1 := by
    rw [norm_sq_toEuclideanLin_eq_inner_gram]; exact hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero, sq, mul_zero] at hAv
    exact zero_ne_one hAv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hvsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvpos
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hvpos.ne']
  have hAu : ‖A.toEuclideanLin u‖ ^ 2 = (‖v‖ ^ 2)⁻¹ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      mul_pow, hAv, mul_one, inv_pow]
  have hmin : gramEigenvalues A 1 ≤ (‖v‖ ^ 2)⁻¹ := by
    have h := min_gramEigenvalue_le_norm_sq_of_norm_eq_one A hu
    rw [hAu] at h
    exact h
  have hmax : (‖v‖ ^ 2)⁻¹ ≤ gramEigenvalues A 0 := by
    have h := norm_sq_le_max_gramEigenvalue_of_norm_eq_one A hu
    rw [hAu] at h
    exact h
  have h0pos : 0 < gramEigenvalues A 0 := gramEigenvalues_fin2_pos_of_one_pos hpos 0
  have hs0 : 0 < Real.sqrt (gramEigenvalues A 0) := Real.sqrt_pos.mpr h0pos
  have hs1 : 0 < Real.sqrt (gramEigenvalues A 1) := Real.sqrt_pos.mpr hpos
  have hmul_lo : 1 ≤ (Real.sqrt (gramEigenvalues A 0) * ‖v‖) ^ 2 := by
    have h1 : 1 ≤ gramEigenvalues A 0 * ‖v‖ ^ 2 := by
      calc
        1 = (‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 := (inv_mul_cancel₀ hvsq_pos.ne').symm
        _ ≤ gramEigenvalues A 0 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmax hvsq_pos.le
    simpa only [mul_pow, Real.sq_sqrt h0pos.le] using h1
  have hmul_hi : (Real.sqrt (gramEigenvalues A 1) * ‖v‖) ^ 2 ≤ 1 := by
    have h1 : gramEigenvalues A 1 * ‖v‖ ^ 2 ≤ 1 := by
      calc
        gramEigenvalues A 1 * ‖v‖ ^ 2 ≤ (‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin hvsq_pos.le
        _ = 1 := inv_mul_cancel₀ hvsq_pos.ne'
    simpa only [mul_pow, Real.sq_sqrt hpos.le] using h1
  have hle_lo : 1 ≤ Real.sqrt (gramEigenvalues A 0) * ‖v‖ := by
    nlinarith [mul_nonneg hs0.le hvpos.le]
  have hle_hi : Real.sqrt (gramEigenvalues A 1) * ‖v‖ ≤ 1 := by
    nlinarith [mul_nonneg hs1.le hvpos.le]
  exact ⟨(div_le_iff₀' hs0).mpr hle_lo, (le_div_iff₀' hs1).mpr hle_hi⟩

/-- Sharpness of the ellipse half-axes: `1 / √(λ_0)` and `1 / √(λ_1)` are the minimum and
maximum Euclidean norms achieved on the ellipse `{v | ⟪v, (Aᵀ * A) v⟫_ℝ = 1}`. -/
theorem ellipse_halfAxes_sharp (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hpos : 0 < gramEigenvalues A 1) :
    IsLeast
      (norm '' {v : EuclideanSpace ℝ (Fin 2) | ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = 1})
      (1 / Real.sqrt (gramEigenvalues A 0)) ∧
    IsGreatest
      (norm '' {v : EuclideanSpace ℝ (Fin 2) | ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = 1})
      (1 / Real.sqrt (gramEigenvalues A 1)) := by
  refine ⟨⟨⟨_, ellipse_semiAxis_mem A hpos 0, ellipse_semiAxis_norm A 0⟩, ?_⟩,
    ⟨⟨_, ellipse_semiAxis_mem A hpos 1, ellipse_semiAxis_norm A 1⟩, ?_⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (ellipse_norm_bounds A hpos hv).1
  · rintro _ ⟨v, hv, rfl⟩
    exact (ellipse_norm_bounds A hpos hv).2

/-- Geometric characterization: `A` has a norm-preserving line iff the ellipse `{v | ‖A v‖² = 1}`
intersects the unit circle `Metric.sphere 0 1`. -/
theorem hasNormPreservingLine_fin2_iff_ellipse_inter_sphere_nonempty
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasNormPreservingLine A ↔
      ({v : EuclideanSpace ℝ (Fin 2) | ‖A.toEuclideanLin v‖ ^ 2 = 1} ∩
        Metric.sphere 0 1).Nonempty := by
  rw [hasNormPreservingLine_iff_hasNormPreservingVector, hasNormPreservingVector_iff]
  constructor
  · rintro ⟨v, hv⟩
    rw [isNormPreservingVector_iff] at hv
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.1
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hv.2, inv_mul_cancel₀ hvnorm,
        one_pow]
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hvnorm]
  · rintro ⟨v, hvA, hvS⟩
    change ‖A.toEuclideanLin v‖ ^ 2 = 1 at hvA
    have hvnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
    have hv0 : v ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hvnorm)
    have hAnorm : ‖A.toEuclideanLin v‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hvA)
    exact ⟨v, (isNormPreservingVector_iff A v).mpr ⟨hv0, hAnorm.trans hvnorm.symm⟩⟩

/-- Entrywise criterion for existence of a norm-preserving line for `mat2 a b c d`. -/
theorem hasNormPreservingLine_fin2_iff (a b c d : ℝ) :
    HasNormPreservingLine (mat2 a b c d) ↔
      1 + (mat2 a b c d).det ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 :=
  hasNormPreservingLine_fin2_iff_analytic a b c d

/-- Entrywise criterion for existence of a norm-preserving line for a `2 × 2` real matrix `A`. -/
theorem hasNormPreservingLine_fin2_matrix_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasNormPreservingLine A ↔
      1 + A.det ^ 2 ≤ A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [hasNormPreservingLine_fin2_iff_spectral, transpose_mul_self_fin2_trace]

/-- A `2 × 2` real matrix `A` has a norm-preserving line iff its transpose `Aᵀ` does. -/
theorem hasNormPreservingLine_fin2_transpose_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasNormPreservingLine Aᵀ ↔ HasNormPreservingLine A := by
  rw [hasNormPreservingLine_fin2_matrix_iff, hasNormPreservingLine_fin2_matrix_iff,
    Matrix.det_transpose]
  simp only [Matrix.transpose_apply]; ring_nf

/-! ### Section 3.2: Rational-slope dichotomy for 2 × 2 integer solution lines -/

/-- **Rational-slope dichotomy** (Section 3.2 footnote): in `ℝ²`, an integer norm-preserving line
for `A` is a norm-preserving line that is either the vertical axis `ℝ ∙ ⟨0, 1⟩` or a line
`ℝ ∙ ⟨1, s⟩` of rational slope `s : ℚ`. -/
theorem isIntegerNormPreservingLine_iff_vertical_or_rat_slope
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsIntegerNormPreservingLine A L ↔
      IsNormPreservingLine A L ∧
        (L = ℝ ∙ intVec ![0, 1] ∨ ∃ s : ℚ, L = ℝ ∙ WithLp.toLp 2 ![1, (s : ℝ)]) := by
  rw [isIntegerNormPreservingLine_iff]
  constructor
  · rintro ⟨hL, z, hz_ne, hzL⟩
    refine ⟨hL, ?_⟩
    have hz_lp : intVec z ≠ 0 := intVec_eq_zero_iff.not.mpr hz_ne
    have hspan : L = ℝ ∙ intVec z := hL.eq_span_of_mem hzL hz_lp
    by_cases hz0 : z 0 = 0
    · have hz1 : z 1 ≠ 0 := by
        intro h1
        apply hz_ne
        ext i; fin_cases i
        · exact hz0
        · exact h1
      have hz1R : (z 1 : ℝ) ≠ 0 := by exact_mod_cast hz1
      have hz_eq : intVec z = (z 1 : ℝ) • intVec ![0, 1] := by
        ext i; fin_cases i <;> simp [hz0]
      left
      rw [hspan, hz_eq]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hz1R) _
    · have hz0R : (z 0 : ℝ) ≠ 0 := by exact_mod_cast hz0
      right
      refine ⟨(z 1 : ℚ) / (z 0 : ℚ), ?_⟩
      have hz_eq : intVec z =
          (z 0 : ℝ) • WithLp.toLp 2 ![1, (((z 1 : ℚ) / (z 0 : ℚ) : ℚ) : ℝ)] := by
        ext i; fin_cases i
        · simp
        · simp [mul_div_cancel₀ _ hz0R]
      rw [hspan, hz_eq]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hz0R) _
  · rintro ⟨hL, hvert | ⟨s, hs⟩⟩
    · refine ⟨hL, ![0, 1], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
      rw [hvert]
      exact Submodule.mem_span_singleton_self _
    · let z : Fin 2 → ℤ := ![(s.den : ℤ), s.num]
      have hz_ne : z ≠ 0 := fun h ↦
        s.den_nz (by have h0 : z 0 = 0 := congrFun h 0; simp [z] at h0)
      have hdenR : (s.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have hz_eq : intVec z = (s.den : ℝ) • WithLp.toLp 2 ![1, (s : ℝ)] := by
        ext i; fin_cases i
        · simp [z]
        · simp [z, Rat.cast_def, mul_div_cancel₀ _ hdenR]
      refine ⟨hL, z, hz_ne, ?_⟩
      rw [hs, hz_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma span_eq_of_cross_mul_eq {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v ≠ 0)
    {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hcross : q * v 0 = p * v 1) :
    ℝ ∙ v = ℝ ∙ WithLp.toLp 2 ![p, q] := by
  have hv_coords : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · exfalso; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      · exact Or.inr h1
    · exact Or.inl h0
  have hex : ∃ c : ℝ, c ≠ 0 ∧ v = c • WithLp.toLp 2 ![p, q] := by
    by_cases hp : p = 0
    · have hq : q ≠ 0 := hpq.resolve_left (not_not.mpr hp)
      have hv0_0 : v 0 = 0 := (mul_eq_zero.mp (by rw [hcross, hp, zero_mul])).resolve_left hq
      have hv1_ne : v 1 ≠ 0 := hv_coords.resolve_left (not_not.mpr hv0_0)
      refine ⟨v 1 / q, div_ne_zero hv1_ne hq, ?_⟩
      ext i; fin_cases i
      · simp [hp, hv0_0]
      · simp [div_mul_cancel₀ _ hq]
    · have hc_ne : v 0 / p ≠ 0 := by
        intro hc0
        have hv0_0 : v 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hp
        have hv1_0 : v 1 = 0 :=
          (mul_eq_zero.mp (by rw [← hcross, hv0_0, mul_zero])).resolve_left hp
        exact hv_coords.elim (· hv0_0) (· hv1_0)
      refine ⟨v 0 / p, hc_ne, ?_⟩
      ext i; fin_cases i
      · change v 0 = v 0 / p * p
        exact (div_mul_cancel₀ _ hp).symm
      · change v 1 = v 0 / p * q
        rw [show v 0 / p * q = q * v 0 / p by ring, hcross]
        exact (mul_div_cancel_left₀ _ hp).symm
  obtain ⟨c, hc, rfl⟩ := hex
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) _

/-! ### Section 3.2: The `(3/5, 4/5)` two-parameter family -/

/-- The `(3/5, 4/5)` two-parameter family `[[3/5, b], [4/5, d]]`. -/
@[expose] noncomputable def threeFifthsMatrix (b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (3 / 5) b (4 / 5) d

theorem threeFifthsMatrix_def (b d : ℝ) :
    threeFifthsMatrix b d = mat2 (3 / 5) b (4 / 5) d := rfl

/-- The vector `⟨1, 0⟩` is always norm-preserving for `threeFifthsMatrix b d`. -/
theorem isNormPreservingVector_threeFifthsMatrix_v1 (b d : ℝ) :
    IsNormPreservingVector (threeFifthsMatrix b d) (intVec ![1, 0]) := by
  rw [threeFifthsMatrix_def, intVec_fin2_eq, isNormPreservingVector_fin2_mat2_iff]
  refine ⟨Or.inl (by norm_num), ?_⟩
  norm_num

/-- The line spanned by `⟨1, 0⟩` is an integer norm-preserving line for
`threeFifthsMatrix b d`. -/
theorem isIntegerNormPreservingLine_threeFifthsMatrix_v1 (b d : ℝ) :
    IsIntegerNormPreservingLine (threeFifthsMatrix b d) (ℝ ∙ intVec ![1, 0]) := by
  rw [isIntegerNormPreservingLine_span_intVec_iff]
  have hv := (isNormPreservingVector_iff _ _).mp (isNormPreservingVector_threeFifthsMatrix_v1 b d)
  exact ⟨fun h ↦ hv.1 (by simp [h]), hv.2⟩

/-- The second direction `v₂ = ⟨5(1 - b² - d²), 2(3b + 4d)⟩` always annihilates the Gram form
of `threeFifthsMatrix b d`. -/
theorem quadFormFin2_threeFifthsMatrix_v2 (b d : ℝ) :
    quadFormFin2 (threeFifthsMatrix b d) (5 * (1 - b ^ 2 - d ^ 2)) (2 * (3 * b + 4 * d)) = 0 := by
  rw [threeFifthsMatrix_def, quadFormFin2_mat2]; ring

/-- Norm identity for `v₂ = ⟨5(1 - b² - d²), 2(3b + 4d)⟩` under `threeFifthsMatrix b d`. -/
theorem norm_toEuclideanLin_threeFifthsMatrix_v2 (b d : ℝ) :
    ‖(threeFifthsMatrix b d).toEuclideanLin
        (WithLp.toLp 2 ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)])‖ =
      ‖WithLp.toLp 2 ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)]‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hq := quadFormFin2_threeFifthsMatrix_v2 b d
  rw [quadFormFin2_eq_norm_sq_sub, sub_eq_zero] at hq
  rw [hq, norm_sq_toLp2_fin2]

/-- Whenever `b² + d² ≠ 1` or `3b + 4d ≠ 0`, `v₂ = ⟨5(1 - b² - d²), 2(3b + 4d)⟩` is a
norm-preserving vector for `threeFifthsMatrix b d`. -/
theorem isNormPreservingVector_threeFifthsMatrix_v2 (b d : ℝ)
    (h : b ^ 2 + d ^ 2 ≠ 1 ∨ 3 * b + 4 * d ≠ 0) :
    IsNormPreservingVector (threeFifthsMatrix b d)
      (WithLp.toLp 2 ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)]) := by
  rw [isNormPreservingVector_fin2_iff_quadFormFin2]
  refine ⟨?_, quadFormFin2_threeFifthsMatrix_v2 b d⟩
  rcases h with h1 | h2
  · exact Or.inl fun h0 ↦ h1 (by linarith)
  · exact Or.inr fun h0 ↦ h2 (by linarith)

/-- For rational parameters `b, d : ℚ` with `b² + d² ≠ 1 ∨ 3b + 4d ≠ 0`, `v₂` spans an integer
norm-preserving line for `threeFifthsMatrix (b : ℝ) (d : ℝ)`. -/
theorem isIntegerNormPreservingLine_threeFifthsMatrix_v2_rat (b d : ℚ)
    (h : b ^ 2 + d ^ 2 ≠ 1 ∨ 3 * b + 4 * d ≠ 0) :
    IsIntegerNormPreservingLine (threeFifthsMatrix (b : ℝ) (d : ℝ))
      (ℝ ∙ ratVec ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)]) := by
  let q : Fin 2 → ℚ := ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)]
  have hq_ne : q ≠ 0 := by
    intro hq0
    rcases h with h1 | h2
    · have h0 : q 0 = 0 := congrFun hq0 0
      simp only [q, Matrix.cons_val_zero] at h0; exact h1 (by linarith)
    · have h1 : q 1 = 0 := congrFun hq0 1
      simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; exact h2 (by linarith)
  have hr : ((b : ℝ) ^ 2 + (d : ℝ) ^ 2 ≠ 1) ∨ (3 * (b : ℝ) + 4 * (d : ℝ) ≠ 0) :=
    h.elim (fun h1 ↦ Or.inl (by exact_mod_cast h1)) (fun h2 ↦ Or.inr (by exact_mod_cast h2))
  have hv_eq : ratVec q =
      WithLp.toLp 2 ![5 * (1 - (b : ℝ) ^ 2 - (d : ℝ) ^ 2),
        2 * (3 * (b : ℝ) + 4 * (d : ℝ))] := by
    rw [ratVec_fin2_eq]; simp
  have hnp : IsNormPreservingVector (threeFifthsMatrix (b : ℝ) (d : ℝ)) (ratVec q) := by
    rw [hv_eq]; exact isNormPreservingVector_threeFifthsMatrix_v2 (b : ℝ) (d : ℝ) hr
  obtain ⟨_, -, z, hz_eq, hz_ne⟩ := exists_intVec_eq_smul_ratVec q
  refine (isIntegerNormPreservingLine_iff _ _).mpr
    ⟨(isNormPreservingLine_span_singleton_iff _ _).mpr hnp, z, hz_ne hq_ne, ?_⟩
  rw [hz_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `threeFifthsMatrix b d` belongs to `O(2)` iff `b² + d² = 1` and `3b + 4d = 0`. -/
theorem threeFifthsMatrix_mem_orthogonalGroup_iff (b d : ℝ) :
    threeFifthsMatrix b d ∈ Matrix.orthogonalGroup (Fin 2) ℝ ↔
      b ^ 2 + d ^ 2 = 1 ∧ 3 * b + 4 * d = 0 := by
  rw [Matrix.mem_orthogonalGroup_iff', threeFifthsMatrix_def, mat2_transpose_mul_self]
  constructor
  · intro h
    have h01 : (3 / 5 : ℝ) * b + (4 / 5 : ℝ) * d = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    have h11 : b ^ 2 + d ^ 2 = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    exact ⟨h11, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i j; fin_cases i <;> fin_cases j
    · change (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1; norm_num
    · change (3 / 5 : ℝ) * b + (4 / 5 : ℝ) * d = 0; linarith
    · change (3 / 5 : ℝ) * b + (4 / 5 : ℝ) * d = 0; linarith
    · change b ^ 2 + d ^ 2 = 1; exact h1

/-- In the orthogonal degenerate case `b² + d² = 1` and `3b + 4d = 0`, every one-dimensional
subspace `L` is a norm-preserving line for `threeFifthsMatrix b d`. -/
theorem isNormPreservingLine_threeFifthsMatrix_of_orthogonal {b d : ℝ}
    (h1 : b ^ 2 + d ^ 2 = 1) (h2 : 3 * b + 4 * d = 0)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 1) :
    IsNormPreservingLine (threeFifthsMatrix b d) L :=
  isNormPreservingLine_of_mem_orthogonalGroup
    ((threeFifthsMatrix_mem_orthogonalGroup_iff b d).mpr ⟨h1, h2⟩) hL

private lemma quadFormFin2_threeFifthsMatrix_eq (b d x y : ℝ) :
    quadFormFin2 (threeFifthsMatrix b d) x y =
      (1 / 5) * y * (2 * (3 * b + 4 * d) * x - 5 * (1 - b ^ 2 - d ^ 2) * y) := by
  rw [threeFifthsMatrix_def, quadFormFin2_mat2]; ring

/-- Complete two-line classification for the `(3/5, 4/5)` family whenever `threeFifthsMatrix b d`
is non-orthogonal (`b² + d² ≠ 1 ∨ 3b + 4d ≠ 0`). -/
theorem isNormPreservingLine_threeFifthsMatrix_iff {b d : ℝ}
    (h : b ^ 2 + d ^ 2 ≠ 1 ∨ 3 * b + 4 * d ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine (threeFifthsMatrix b d) L ↔
      L = ℝ ∙ intVec ![1, 0] ∨
        L = ℝ ∙ WithLp.toLp 2 ![5 * (1 - b ^ 2 - d ^ 2), 2 * (3 * b + 4 * d)] := by
  constructor
  · intro hL
    have hL' := (isNormPreservingLine_iff _ _).mp hL
    have hbot : L ≠ ⊥ := fun hbot ↦
      one_ne_zero (by have hd := hL'.1; rw [hbot, finrank_bot] at hd; exact hd.symm)
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_np : IsNormPreservingVector (threeFifthsMatrix b d) v :=
      (isNormPreservingVector_iff _ _).mpr ⟨hv0, hL'.2 v hvL⟩
    rw [← toLp2_fin2_coords v, isNormPreservingVector_fin2_iff_quadFormFin2,
      quadFormFin2_threeFifthsMatrix_eq] at hv_np
    have hmul :
        v 1 = 0 ∨ 2 * (3 * b + 4 * d) * v 0 - 5 * (1 - b ^ 2 - d ^ 2) * v 1 = 0 := by
      have h0 : (1 / 5 : ℝ) * v 1 = 0 ∨
          2 * (3 * b + 4 * d) * v 0 - 5 * (1 - b ^ 2 - d ^ 2) * v 1 = 0 :=
        mul_eq_zero.mp hv_np.2
      exact h0.imp (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left (by norm_num)) id
    rcases hmul with hv1 | hlin
    · have hv0_0 : v 0 ≠ 0 := hv_np.1.resolve_right (not_not.mpr hv1)
      have hv_eq : v = (v 0) • intVec ![1, 0] := by
        ext i; fin_cases i <;> simp [intVec_apply, hv1]
      left
      rw [hL.eq_span_of_mem hvL hv0, hv_eq,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 0) hv0_0)]
    · have hpq : 5 * (1 - b ^ 2 - d ^ 2) ≠ 0 ∨ 2 * (3 * b + 4 * d) ≠ 0 :=
        h.imp (fun h1 h0 ↦ h1 (by linarith)) (fun h2 h0 ↦ h2 (by linarith))
      right
      rw [hL.eq_span_of_mem hvL hv0]
      exact span_eq_of_cross_mul_eq hv0 hpq (by linarith)
  · rintro (rfl | rfl)
    · exact (isNormPreservingLine_span_singleton_iff _ _).mpr
        (isNormPreservingVector_threeFifthsMatrix_v1 b d)
    · exact (isNormPreservingLine_span_singleton_iff _ _).mpr
        (isNormPreservingVector_threeFifthsMatrix_v2 b d h)

/-! ### Section 3.2: Integer discriminant criterion and transpose invariance -/

/-- If `a, b, c, d : ℤ` satisfy `b² + d² = 1`, then `mat2 a b c d` has an integer
norm-preserving line (spanned by `⟨0, 1⟩`). -/
theorem hasIntegerNormPreservingLine_mat2_of_sq_add_sq_eq_one (a b c d : ℤ)
    (h : b ^ 2 + d ^ 2 = 1) :
    HasIntegerNormPreservingLine (mat2 a b c d) := by
  rw [hasIntegerNormPreservingLine_iff_exists_intVec]
  refine ⟨![0, 1], fun hz ↦ one_ne_zero (congrFun hz 1), ?_⟩
  have hv : IsNormPreservingVector (mat2 a b c d) (intVec ![0, 1]) := by
    rw [intVec_fin2_eq, isNormPreservingVector_fin2_mat2_iff]
    refine ⟨Or.inr (by norm_num), ?_⟩
    have hr : (b : ℝ) ^ 2 + (d : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [hr]; ring
  exact ((isNormPreservingVector_iff _ _).mp hv).2

/-- Integer discriminant criterion: for `a, b, c, d : ℤ` with `b² + d² ≠ 1`, `mat2 a b c d` has
an integer norm-preserving line iff `(a² + c² - 1)(b² + d² - 1) = (ab + cd + k)(ab + cd - k)`
for some integer `k`. -/
theorem hasIntegerNormPreservingLine_mat2_iff_of_ne_one (a b c d : ℤ) (h : b ^ 2 + d ^ 2 ≠ 1) :
    HasIntegerNormPreservingLine (mat2 a b c d) ↔
      ∃ k : ℤ,
        (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) =
          (a * b + c * d + k) * (a * b + c * d - k) := by
  have hnR : (b : ℝ) ^ 2 + (d : ℝ) ^ 2 ≠ 1 := by exact_mod_cast h
  constructor
  · intro hint
    rw [hasIntegerNormPreservingLine_iff_exists_ratVec] at hint
    obtain ⟨q, hq_ne, hnorm⟩ := hint
    have hv : IsNormPreservingVector (mat2 a b c d) (ratVec q) :=
      (isNormPreservingVector_iff _ _).mpr ⟨ratVec_eq_zero_iff.not.mpr hq_ne, hnorm⟩
    have hq_eq : ratVec q = WithLp.toLp 2 ![(q 0 : ℝ), (q 1 : ℝ)] := by
      ext i; fin_cases i <;> simp [ratVec_apply]
    rw [hq_eq, isNormPreservingVector_fin2_iff_quadFormFin2] at hv
    have hxR : (q 0 : ℝ) ≠ 0 := fin2_quadForm_ne_zero_left hnR hv.1 hv.2
    have hratio := (fin2_quadForm_ratio_sq_iff hnR hxR).mp hv.2
    set r : ℚ := q 1 / q 0
    have hrat_sq :
        (((((b ^ 2 + d ^ 2 - 1 : ℤ) : ℚ) * r + ((a * b + c * d : ℤ) : ℚ)) ^ 2 : ℚ) : ℝ) =
          ((((((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) : ℤ) : ℚ) :
            ℝ))) := by
      push_cast [r]; exact hratio
    have hrat_eq := Rat.cast_injective hrat_sq
    have hsqQ :
        IsSquare (((a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) : ℤ) : ℚ) :=
      ⟨((b ^ 2 + d ^ 2 - 1 : ℤ) : ℚ) * r + ((a * b + c * d : ℤ) : ℚ),
        by rw [← sq, hrat_eq]⟩
    obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsqQ
    exact ⟨k, by linear_combination -hk⟩
  · rintro ⟨k, hk⟩
    rw [hasIntegerNormPreservingLine_iff_exists_intVec]
    let z : Fin 2 → ℤ := ![b ^ 2 + d ^ 2 - 1, -(a * b + c * d) + k]
    have hz0 : z 0 ≠ 0 := fun h0 ↦ h (by simp only [z, Matrix.cons_val_zero] at h0; linarith)
    refine ⟨z, fun hz ↦ hz0 (congrFun hz 0), ?_⟩
    have hv : IsNormPreservingVector (mat2 a b c d) (intVec z) := by
      rw [intVec_fin2_eq, isNormPreservingVector_fin2_mat2_iff]
      refine ⟨Or.inl (by exact_mod_cast hz0), ?_⟩
      have hid :
          (a ^ 2 + c ^ 2 - 1) * (z 0) ^ 2 + 2 * (a * b + c * d) * (z 0) * (z 1) +
              (b ^ 2 + d ^ 2 - 1) * (z 1) ^ 2 =
            (b ^ 2 + d ^ 2 - 1) *
              ((a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) -
                (a * b + c * d + k) * (a * b + c * d - k)) := by
        dsimp [z]; ring
      have hidZ :
          (a ^ 2 + c ^ 2 - 1) * (z 0) ^ 2 + 2 * (a * b + c * d) * (z 0) * (z 1) +
              (b ^ 2 + d ^ 2 - 1) * (z 1) ^ 2 = 0 := by
        rw [hid, hk, sub_self, mul_zero]
      exact_mod_cast hidZ
    exact ((isNormPreservingVector_iff _ _).mp hv).2

/-- Symmetric integer criterion valid for all `a, b, c, d : ℤ`:
`mat2 a b c d` has an integer norm-preserving line iff
`a² + b² + c² + d² - 1 - (a d - b c)² = k²` for some integer `k`. -/
theorem hasIntegerNormPreservingLine_mat2_iff_sq (a b c d : ℤ) :
    HasIntegerNormPreservingLine (mat2 a b c d) ↔
      ∃ k : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 1 - (a * d - b * c) ^ 2 = k ^ 2 := by
  by_cases hn : b ^ 2 + d ^ 2 = 1
  · refine ⟨fun _ ↦ ⟨a * b + c * d, ?_⟩,
      fun _ ↦ hasIntegerNormPreservingLine_mat2_of_sq_add_sq_eq_one a b c d hn⟩
    have hid : (a ^ 2 + c ^ 2) - (a * d - b * c) ^ 2 - (a * b + c * d) ^ 2 =
        (1 - (b ^ 2 + d ^ 2)) * (a ^ 2 + c ^ 2) := by ring
    rw [hn, sub_self, zero_mul] at hid; linarith
  · rw [hasIntegerNormPreservingLine_mat2_iff_of_ne_one a b c d hn]
    refine exists_congr fun k ↦ ?_
    have hid :
        (a * b + c * d) ^ 2 - (a ^ 2 + c ^ 2 - 1) * (b ^ 2 + d ^ 2 - 1) =
          a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 1 - (a * d - b * c) ^ 2 := by ring
    constructor <;> intro h <;> linear_combination -h + hid

/-- Transpose invariance for integer `mat2` matrices. -/
theorem hasIntegerNormPreservingLine_mat2_transpose_iff (a b c d : ℤ) :
    HasIntegerNormPreservingLine (mat2 a c b d) ↔
      HasIntegerNormPreservingLine (mat2 a b c d) := by
  rw [hasIntegerNormPreservingLine_mat2_iff_sq, hasIntegerNormPreservingLine_mat2_iff_sq]
  refine exists_congr fun k ↦ ?_
  have hid :
      a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2 - 1 - (a * d - c * b) ^ 2 =
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 1 - (a * d - b * c) ^ 2 := by ring
  rw [hid]

/-- Transpose invariance for arbitrary `2 × 2` integer matrices. -/
theorem hasIntegerNormPreservingLine_fin2_transpose_iff (A : Matrix (Fin 2) (Fin 2) ℤ) :
    HasIntegerNormPreservingLine (Aᵀ.map Int.cast) ↔
      HasIntegerNormPreservingLine (A.map Int.cast) := by
  have hA : A.map (Int.cast : ℤ → ℝ) = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAt : Aᵀ.map (Int.cast : ℤ → ℝ) = mat2 (A 0 0) (A 1 0) (A 0 1) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hA, hAt]
  exact hasIntegerNormPreservingLine_mat2_transpose_iff (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-! ### Section 3.2: Four two-parameter families and their transposes -/

/-- Sum of two integer squares equals `2` iff each entry has absolute value `1`. -/
theorem sq_add_sq_eq_two_iff_abs_eq_one (u v : ℤ) :
    u ^ 2 + v ^ 2 = 2 ↔ |u| = 1 ∧ |v| = 1 := by
  constructor
  · intro h
    have hu_lo : -1 ≤ u := by by_contra!; nlinarith [sq_nonneg v]
    have hu_hi : u ≤ 1 := by by_contra!; nlinarith [sq_nonneg v]
    have hv_lo : -1 ≤ v := by by_contra!; nlinarith [sq_nonneg u]
    have hv_hi : v ≤ 1 := by by_contra!; nlinarith [sq_nonneg u]
    have hu_cases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
    have hv_cases : v = -1 ∨ v = 0 ∨ v = 1 := by omega
    rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl <;>
      first | (norm_num; done) | (exfalso; revert h; decide)
  · rintro ⟨hu, hv⟩
    rw [← sq_abs u, ← sq_abs v, hu, hv]; norm_num

/-- Difference-of-entries form:
`(a - b)² + (c - d)² = 2 ↔ |a - b| = 1 ∧ |c - d| = 1`. -/
theorem sub_sq_add_sub_sq_eq_two_iff (a b c d : ℤ) :
    (a - b) ^ 2 + (c - d) ^ 2 = 2 ↔ |a - b| = 1 ∧ |c - d| = 1 :=
  sq_add_sq_eq_two_iff_abs_eq_one (a - b) (c - d)

/-- The Diophantine ansatz `m - 1 = p + k` and `n - 1 = p - k` forces
`(a - b)² + (c - d)² = 2`, `|a - b| = 1 ∧ |c - d| = 1`, and
`(a - b)(a + b) + (c - d)(c + d) = 2k`. -/
theorem diophantine_ansatz_implies_eq4_eq5 (a b c d k : ℤ)
    (h1 : a ^ 2 + c ^ 2 - 1 = a * b + c * d + k)
    (h2 : b ^ 2 + d ^ 2 - 1 = a * b + c * d - k) :
    (a - b) ^ 2 + (c - d) ^ 2 = 2 ∧
      (|a - b| = 1 ∧ |c - d| = 1) ∧
      (a - b) * (a + b) + (c - d) * (c + d) = 2 * k := by
  have heq4 : (a - b) ^ 2 + (c - d) ^ 2 = 2 := by linarith
  exact ⟨heq4, (sub_sq_add_sub_sq_eq_two_iff a b c d).mp heq4, by linarith⟩

/-- The integer vector `⟨1, -1⟩` is norm-preserving for all four two-parameter families
`mat2 a (a + s₁) c (c + s₂)` with `s₁, s₂ ∈ {1, -1}`. -/
theorem isNormPreservingVector_pm_family_v1 (a c s₁ s₂ : ℤ)
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    IsNormPreservingVector (mat2 a (a + s₁) c (c + s₂)) (intVec ![1, -1]) := by
  rw [intVec_fin2_eq, isNormPreservingVector_fin2_mat2_iff]
  refine ⟨Or.inl (by norm_num), ?_⟩
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> (push_cast; ring)

/-- Each of the four two-parameter families `mat2 a (a + s₁) c (c + s₂)` (`s₁, s₂ ∈ {1, -1}`)
has an integer norm-preserving line. -/
theorem hasIntegerNormPreservingLine_pm_family (a c s₁ s₂ : ℤ)
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    HasIntegerNormPreservingLine (mat2 a (a + s₁) c (c + s₂)) := by
  rw [hasIntegerNormPreservingLine_iff_exists_intVec]
  have hv := (isNormPreservingVector_iff _ _).mp
    (isNormPreservingVector_pm_family_v1 a c s₁ s₂ hs₁ hs₂)
  exact ⟨![1, -1], fun h ↦ one_ne_zero (congrFun h 0), hv.2⟩

/-- The transpose of each of the four two-parameter families, `mat2 a c (a + s₁) (c + s₂)`,
also has an integer norm-preserving line. -/
theorem hasIntegerNormPreservingLine_pm_family_transpose (a c s₁ s₂ : ℤ)
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    HasIntegerNormPreservingLine (mat2 a c (a + s₁) (c + s₂)) := by
  have htr : HasIntegerNormPreservingLine (mat2 (a : ℝ) (c : ℝ) ((a + s₁ : ℤ) : ℝ)
      ((c + s₂ : ℤ) : ℝ)) ↔
      HasIntegerNormPreservingLine (mat2 (a : ℝ) ((a + s₁ : ℤ) : ℝ) (c : ℝ)
        ((c + s₂ : ℤ) : ℝ)) :=
    hasIntegerNormPreservingLine_mat2_transpose_iff a (a + s₁) c (c + s₂)
  push_cast at htr
  exact htr.mpr (hasIntegerNormPreservingLine_pm_family a c s₁ s₂ hs₁ hs₂)

/-- Explicit `k` formula for all four two-parameter families `mat2 a (a + s₁) c (c + s₂)` with
`s₁, s₂ ∈ {1, -1}`: setting `k = -(s₁ * a + s₂ * c + 1)`, we have `m - 1 = p + k`,
`n - 1 = p - k`, `(a - b) * (a + b) + (c - d) * (c + d) = 2 * k`, and
`p² - (m - 1)(n - 1) = k²`. -/
theorem pm_family_k_formula (a c s₁ s₂ : ℤ)
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    let b := a + s₁
    let d := c + s₂
    let m := a ^ 2 + c ^ 2
    let n := b ^ 2 + d ^ 2
    let p := a * b + c * d
    let k := -(s₁ * a + s₂ * c + 1)
    m - 1 = p + k ∧ n - 1 = p - k ∧
      (a - b) * (a + b) + (c - d) * (c + d) = 2 * k ∧
      p ^ 2 - (m - 1) * (n - 1) = k ^ 2 := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- The difference identity `(a - b) * (a + b) + (c - d) * (c + d) = 2 * k` uniquely determines
`k = -(s₁ * a + s₂ * c + 1)` across all four two-parameter families
`mat2 a (a + s₁) c (c + s₂)` (`s₁, s₂ ∈ {1, -1}`). -/
theorem pm_family_eq5_iff (a c s₁ s₂ k : ℤ)
    (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) (hs₂ : s₂ ∈ ({1, -1} : Set ℤ)) :
    (a - (a + s₁)) * (a + (a + s₁)) + (c - (c + s₂)) * (c + (c + s₂)) = 2 * k ↔
      k = -(s₁ * a + s₂ * c + 1) := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Section 3.2: Lopez's general two-parameter family -/

/-- Robert Lopez's general two-parameter family `[[a, a - 1], [c, c - 1]]`. -/
@[expose] def lopezFamilyMatrix (a c : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 a (a - 1) c (c - 1)

theorem lopezFamilyMatrix_def (a c : ℤ) :
    lopezFamilyMatrix a c = mat2 a (a - 1) c (c - 1) := rfl

/-- Specializing `lopezFamilyMatrix` to `(a, c) = (4, -2)` recovers `lopezExampleMatrix`. -/
theorem lopezFamilyMatrix_four_neg_two :
    lopezFamilyMatrix 4 (-2) = lopezExampleMatrix := by
  rw [lopezFamilyMatrix_def, lopezExampleMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The integer vector `v₁ = ⟨1, -1⟩` is always norm-preserving for `lopezFamilyMatrix a c`. -/
theorem isNormPreservingVector_lopezFamilyMatrix_v1 (a c : ℤ) :
    IsNormPreservingVector (lopezFamilyMatrix a c) (intVec ![1, -1]) := by
  rw [lopezFamilyMatrix_def]
  have hv := isNormPreservingVector_pm_family_v1 a c (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  simpa only [show (a : ℝ) + ((-1 : ℤ) : ℝ) = (a : ℝ) - 1 by push_cast; ring,
    show (c : ℝ) + ((-1 : ℤ) : ℝ) = (c : ℝ) - 1 by push_cast; ring] using hv

/-- The second integer direction `v₂ = ⟨(a - 1)² + (c - 1)² - 1, 1 - a² - c²⟩` always
annihilates the Gram quadratic form of `lopezFamilyMatrix a c`. -/
theorem quadFormFin2_lopezFamilyMatrix_v2 (a c : ℤ) :
    quadFormFin2 (lopezFamilyMatrix a c)
      (((a - 1) ^ 2 + (c - 1) ^ 2 - 1 : ℤ) : ℝ) ((1 - a ^ 2 - c ^ 2 : ℤ) : ℝ) = 0 := by
  rw [lopezFamilyMatrix_def, quadFormFin2_mat2]; push_cast; ring

private lemma lopezFamilyMatrix_v2_eq_zero_iff (a c : ℤ) :
    (a - 1) ^ 2 + (c - 1) ^ 2 - 1 = 0 ∧ 1 - a ^ 2 - c ^ 2 = 0 ↔
      (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have ha_lo : -1 ≤ a := by by_contra!; nlinarith [sq_nonneg c]
    have ha_hi : a ≤ 1 := by by_contra!; nlinarith [sq_nonneg c]
    have hc_lo : -1 ≤ c := by by_contra!; nlinarith [sq_nonneg a]
    have hc_hi : c ≤ 1 := by by_contra!; nlinarith [sq_nonneg a]
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hc : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      · revert h1 h2; decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Whenever `(a, c) ≠ (1, 0)` and `(a, c) ≠ (0, 1)`, the second direction
`v₂ = ⟨(a - 1)² + (c - 1)² - 1, 1 - a² - c²⟩` is a norm-preserving integer vector for
`lopezFamilyMatrix a c`. -/
theorem isNormPreservingVector_lopezFamilyMatrix_v2 (a c : ℤ)
    (h : (a, c) ≠ (1, 0) ∧ (a, c) ≠ (0, 1)) :
    IsNormPreservingVector (lopezFamilyMatrix a c)
      (intVec ![(a - 1) ^ 2 + (c - 1) ^ 2 - 1, 1 - a ^ 2 - c ^ 2]) := by
  rw [intVec_fin2_eq, isNormPreservingVector_fin2_iff_quadFormFin2]
  refine ⟨?_, ?_⟩
  · have hne : ¬((a - 1) ^ 2 + (c - 1) ^ 2 - 1 = 0 ∧ 1 - a ^ 2 - c ^ 2 = 0) := by
      rw [lopezFamilyMatrix_v2_eq_zero_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h.1 rfl
      · exact h.2 rfl
    rcases not_and_or.mp hne with h0 | h1
    · exact Or.inl (by exact_mod_cast h0)
    · exact Or.inr (by exact_mod_cast h1)
  · simpa only [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_one] using
      quadFormFin2_lopezFamilyMatrix_v2 a c

/-- For `(a, c) = (4, -2)`, `v₂` evaluates to `intVec ![17, -19]`. -/
theorem lopezFamilyMatrix_v2_four_neg_two :
    intVec ![((4 : ℤ) - 1) ^ 2 + ((-2 : ℤ) - 1) ^ 2 - 1, 1 - (4 : ℤ) ^ 2 - (-2 : ℤ) ^ 2] =
      intVec ![17, -19] := by
  congr 1

/-- For `(a, c) = (2, -3)`, `⟨1, -1⟩` is norm-preserving for `lopezFamilyMatrix 2 (-3)`. -/
theorem isNormPreservingVector_lopezFamily_two_neg_three_v1 :
    IsNormPreservingVector (lopezFamilyMatrix 2 (-3)) (intVec ![1, -1]) :=
  isNormPreservingVector_lopezFamilyMatrix_v1 2 (-3)

/-- For `(a, c) = (2, -3)`, `⟨4, -3⟩` is norm-preserving for `lopezFamilyMatrix 2 (-3)`. -/
theorem isNormPreservingVector_lopezFamily_two_neg_three_v2 :
    IsNormPreservingVector (lopezFamilyMatrix 2 (-3)) (intVec ![4, -3]) := by
  have hv := isNormPreservingVector_lopezFamilyMatrix_v2 2 (-3) (by decide)
  have hsmul : intVec ![(2 - 1 : ℤ) ^ 2 + (-3 - 1 : ℤ) ^ 2 - 1, 1 - 2 ^ 2 - (-3) ^ 2] =
      (4 : ℝ) • intVec ![4, -3] := by
    ext i; fin_cases i <;> (simp [intVec_apply]; norm_num)
  rw [hsmul] at hv
  exact (isNormPreservingVector_smul_iff (by norm_num)).mp hv

/-- `ℝ ∙ ⟨1, -1⟩` is an integer norm-preserving line for `lopezFamilyMatrix 2 (-3)`. -/
theorem isIntegerNormPreservingLine_lopezFamily_two_neg_three_v1 :
    IsIntegerNormPreservingLine (lopezFamilyMatrix 2 (-3)) (ℝ ∙ intVec ![1, -1]) := by
  rw [isIntegerNormPreservingLine_span_intVec_iff]
  have hv := (isNormPreservingVector_iff _ _).mp
    isNormPreservingVector_lopezFamily_two_neg_three_v1
  exact ⟨fun h ↦ one_ne_zero (congrFun h 0), hv.2⟩

/-- `ℝ ∙ ⟨4, -3⟩` is an integer norm-preserving line for `lopezFamilyMatrix 2 (-3)`. -/
theorem isIntegerNormPreservingLine_lopezFamily_two_neg_three_v2 :
    IsIntegerNormPreservingLine (lopezFamilyMatrix 2 (-3)) (ℝ ∙ intVec ![4, -3]) := by
  rw [isIntegerNormPreservingLine_span_intVec_iff]
  have hv := (isNormPreservingVector_iff _ _).mp
    isNormPreservingVector_lopezFamily_two_neg_three_v2
  exact ⟨fun h ↦ absurd (congrFun h 0) (by decide), hv.2⟩

/-- The two norm-preserving lines `ℝ ∙ ⟨1, -1⟩` and `ℝ ∙ ⟨4, -3⟩` for
`lopezFamilyMatrix 2 (-3)` are distinct. -/
theorem lopezFamily_two_neg_three_lines_ne :
    (ℝ ∙ intVec ![1, -1]) ≠ (ℝ ∙ intVec ![4, -3]) := by
  intro heq
  have hmem : intVec ![1, -1] ∈ ℝ ∙ intVec ![4, -3] := by
    rw [← heq]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : (c • intVec ![4, -3]) 0 = (intVec ![1, -1]) 0 := congrArg (fun v ↦ v 0) hc
  have h1 : (c • intVec ![4, -3]) 1 = (intVec ![1, -1]) 1 := congrArg (fun v ↦ v 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, intVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg] at h0 h1
  linarith

/-- For `(a, c) = (3, -2)`, the Gram quadratic form simplifies to `12 (x + y)²`. -/
theorem quadFormFin2_lopezFamily_three_neg_two (x y : ℝ) :
    quadFormFin2 (lopezFamilyMatrix 3 (-2)) x y = 12 * (x + y) ^ 2 := by
  rw [lopezFamilyMatrix_def, quadFormFin2_mat2]; push_cast; ring

/-- Tangency case `(a, c) = (3, -2)`: `L` is a norm-preserving line for
`lopezFamilyMatrix 3 (-2)` iff `L = ℝ ∙ ⟨1, -1⟩`. -/
theorem isNormPreservingLine_lopezFamily_three_neg_two_iff
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine (lopezFamilyMatrix 3 (-2)) L ↔ L = ℝ ∙ intVec ![1, -1] := by
  constructor
  · intro hL
    have hL' := (isNormPreservingLine_iff _ _).mp hL
    have hbot : L ≠ ⊥ := fun hbot ↦
      one_ne_zero (by have hd := hL'.1; rw [hbot, finrank_bot] at hd; exact hd.symm)
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_np : IsNormPreservingVector (lopezFamilyMatrix 3 (-2)) v :=
      (isNormPreservingVector_iff _ _).mpr ⟨hv0, hL'.2 v hvL⟩
    rw [← toLp2_fin2_coords v, isNormPreservingVector_fin2_iff_quadFormFin2,
      quadFormFin2_lopezFamily_three_neg_two] at hv_np
    have hxy : v 0 + v 1 = 0 := sq_eq_zero_iff.mp (by linarith [hv_np.2])
    have hv_eq : v = (v 0) • intVec ![1, -1] := by
      ext i; fin_cases i <;> simp [intVec_apply]; linarith
    have hv0_0 : v 0 ≠ 0 := fun hz ↦ hv0 (by rw [hv_eq, hz, zero_smul])
    rw [hL.eq_span_of_mem hvL hv0, hv_eq,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 0) hv0_0)]
  · rintro rfl
    exact (isNormPreservingLine_span_singleton_iff _ _).mpr
      (isNormPreservingVector_lopezFamilyMatrix_v1 3 (-2))

/-- For `(a, c) = (3, -2)`, there exists a unique norm-preserving line. -/
theorem existsUnique_isNormPreservingLine_lopezFamily_three_neg_two :
    ∃! L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      IsNormPreservingLine (lopezFamilyMatrix 3 (-2)) L :=
  ⟨ℝ ∙ intVec ![1, -1],
    (isNormPreservingLine_lopezFamily_three_neg_two_iff _).mpr rfl,
    fun _ hL ↦ (isNormPreservingLine_lopezFamily_three_neg_two_iff _).mp hL⟩

/-- For `(a, c) = (3, -2)`, there exists a unique integer norm-preserving line. -/
theorem existsUnique_isIntegerNormPreservingLine_lopezFamily_three_neg_two :
    ∃! L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      IsIntegerNormPreservingLine (lopezFamilyMatrix 3 (-2)) L := by
  refine ⟨ℝ ∙ intVec ![1, -1], ?_, ?_⟩
  · dsimp only
    rw [isIntegerNormPreservingLine_span_intVec_iff]
    have hv := (isNormPreservingVector_iff _ _).mp
      (isNormPreservingVector_lopezFamilyMatrix_v1 3 (-2))
    exact ⟨fun h ↦ one_ne_zero (congrFun h 0), hv.2⟩
  · intro L hL
    exact (isNormPreservingLine_lopezFamily_three_neg_two_iff L).mp
      ((isIntegerNormPreservingLine_iff _ _).mp hL).1

/-- For Robert Lopez's family `lopezFamilyMatrix a c`, the difference identity
`(a - (a - 1)) * (a + (a - 1)) + (c - (c - 1)) * (c + (c - 1)) = 2 * k` uniquely yields
`k = a + c - 1`. -/
theorem lopezFamily_k_eq (a c k : ℤ) :
    (a - (a - 1)) * (a + (a - 1)) + (c - (c - 1)) * (c + (c - 1)) = 2 * k ↔
      k = a + c - 1 := by
  have h := pm_family_eq5_iff a c (-1) (-1) k (Or.inr rfl) (Or.inr rfl)
  convert h using 2 <;> ring

/-- With `k = a + c - 1`, `lopezFamilyMatrix a c` satisfies the ansatz identities
`m - 1 = p + k`, `n - 1 = p - k`, and `p² - (m - 1)(n - 1) = k²`. -/
theorem lopezFamily_k_identities (a c : ℤ) :
    let m := a ^ 2 + c ^ 2
    let n := (a - 1) ^ 2 + (c - 1) ^ 2
    let p := a * (a - 1) + c * (c - 1)
    let k := a + c - 1
    m - 1 = p + k ∧ n - 1 = p - k ∧ p ^ 2 - (m - 1) * (n - 1) = k ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- `lopezFamilyMatrix a c` belongs to `O(2)` iff `(a, c) = (1, 0)` or `(a, c) = (0, 1)`. -/
theorem lopezFamilyMatrix_mem_orthogonalGroup_iff (a c : ℤ) :
    lopezFamilyMatrix a c ∈ Matrix.orthogonalGroup (Fin 2) ℝ ↔
      (a, c) = (1, 0) ∨ (a, c) = (0, 1) := by
  rw [Matrix.mem_orthogonalGroup_iff', lopezFamilyMatrix_def, mat2_transpose_mul_self]
  constructor
  · intro h
    have h00 : (a : ℝ) ^ 2 + (c : ℝ) ^ 2 = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have h11 : ((a : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    have h00Z : 1 - a ^ 2 - c ^ 2 = 0 := by
      have : ((1 - a ^ 2 - c ^ 2 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact Int.cast_eq_zero.mp this
    have h11Z : (a - 1) ^ 2 + (c - 1) ^ 2 - 1 = 0 := by
      have : (((a - 1) ^ 2 + (c - 1) ^ 2 - 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact Int.cast_eq_zero.mp this
    rcases (lopezFamilyMatrix_v2_eq_zero_iff a c).mp ⟨h11Z, h00Z⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- In the orthogonal degenerate cases `(a, c) = (1, 0)` or `(a, c) = (0, 1)`, every
one-dimensional subspace `L` is a norm-preserving line for `lopezFamilyMatrix a c`. -/
theorem isNormPreservingLine_lopezFamilyMatrix_of_orthogonal {a c : ℤ}
    (h : (a, c) = (1, 0) ∨ (a, c) = (0, 1))
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 1) :
    IsNormPreservingLine (lopezFamilyMatrix a c) L :=
  isNormPreservingLine_of_mem_orthogonalGroup
    ((lopezFamilyMatrix_mem_orthogonalGroup_iff a c).mpr h) hL

private lemma quadFormFin2_lopezFamilyMatrix_eq (a c : ℤ) (x y : ℝ) :
    quadFormFin2 (lopezFamilyMatrix a c) x y =
      (x + y) * ((((a : ℝ) ^ 2 + (c : ℝ) ^ 2 - 1) * x) +
        ((((a : ℝ) - 1) ^ 2 + ((c : ℝ) - 1) ^ 2 - 1) * y)) := by
  rw [lopezFamilyMatrix_def, quadFormFin2_mat2]; ring

/-- Complete two-line classification for `lopezFamilyMatrix a c` whenever `(a, c) ≠ (1, 0)` and
`(a, c) ≠ (0, 1)`: every norm-preserving line equals either `ℝ ∙ ⟨1, -1⟩` or
`ℝ ∙ ⟨(a - 1)² + (c - 1)² - 1, 1 - a² - c²⟩`. -/
theorem isNormPreservingLine_lopezFamilyMatrix_iff (a c : ℤ)
    (h : (a, c) ≠ (1, 0) ∧ (a, c) ≠ (0, 1))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine (lopezFamilyMatrix a c) L ↔
      L = ℝ ∙ intVec ![1, -1] ∨
        L = ℝ ∙ intVec ![(a - 1) ^ 2 + (c - 1) ^ 2 - 1, 1 - a ^ 2 - c ^ 2] := by
  constructor
  · intro hL
    have hL' := (isNormPreservingLine_iff _ _).mp hL
    have hbot : L ≠ ⊥ := fun hbot ↦
      one_ne_zero (by have hd := hL'.1; rw [hbot, finrank_bot] at hd; exact hd.symm)
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_np : IsNormPreservingVector (lopezFamilyMatrix a c) v :=
      (isNormPreservingVector_iff _ _).mpr ⟨hv0, hL'.2 v hvL⟩
    rw [← toLp2_fin2_coords v, isNormPreservingVector_fin2_iff_quadFormFin2,
      quadFormFin2_lopezFamilyMatrix_eq] at hv_np
    rcases mul_eq_zero.mp hv_np.2 with hxy | hlin
    · have hv_eq : v = (v 0) • intVec ![1, -1] := by
        ext i; fin_cases i <;> simp [intVec_apply]; linarith
      have hv0_0 : v 0 ≠ 0 := fun hz ↦ hv0 (by rw [hv_eq, hz, zero_smul])
      left
      rw [hL.eq_span_of_mem hvL hv0, hv_eq,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 0) hv0_0)]
    · have hne : ¬((a - 1) ^ 2 + (c - 1) ^ 2 - 1 = 0 ∧ 1 - a ^ 2 - c ^ 2 = 0) := by
        rw [lopezFamilyMatrix_v2_eq_zero_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h.1 rfl
        · exact h.2 rfl
      have hpq :
          (((a - 1) ^ 2 + (c - 1) ^ 2 - 1 : ℤ) : ℝ) ≠ 0 ∨
            ((1 - a ^ 2 - c ^ 2 : ℤ) : ℝ) ≠ 0 := by
        rcases not_and_or.mp hne with h0 | h1
        · exact Or.inl (by exact_mod_cast h0)
        · exact Or.inr (by exact_mod_cast h1)
      have hcross :
          ((1 - a ^ 2 - c ^ 2 : ℤ) : ℝ) * v 0 =
            (((a - 1) ^ 2 + (c - 1) ^ 2 - 1 : ℤ) : ℝ) * v 1 := by
        push_cast; linarith
      right
      rw [hL.eq_span_of_mem hvL hv0, intVec_fin2_eq]
      exact span_eq_of_cross_mul_eq hv0 hpq hcross
  · rintro (rfl | rfl)
    · exact (isNormPreservingLine_span_singleton_iff _ _).mpr
        (isNormPreservingVector_lopezFamilyMatrix_v1 a c)
    · exact (isNormPreservingLine_span_singleton_iff _ _).mpr
        (isNormPreservingVector_lopezFamilyMatrix_v2 a c h)

/-- When `(a, c) ≠ (1, 0)` and `(a, c) ≠ (0, 1)`, every norm-preserving line of
`lopezFamilyMatrix a c` is an integer norm-preserving line, giving the full two-line
classification for `IsIntegerNormPreservingLine`. -/
theorem isIntegerNormPreservingLine_lopezFamilyMatrix_iff (a c : ℤ)
    (h : (a, c) ≠ (1, 0) ∧ (a, c) ≠ (0, 1))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsIntegerNormPreservingLine (lopezFamilyMatrix a c) L ↔
      L = ℝ ∙ intVec ![1, -1] ∨
        L = ℝ ∙ intVec ![(a - 1) ^ 2 + (c - 1) ^ 2 - 1, 1 - a ^ 2 - c ^ 2] := by
  constructor
  · intro hL
    exact (isNormPreservingLine_lopezFamilyMatrix_iff a c h L).mp
      ((isIntegerNormPreservingLine_iff _ _).mp hL).1
  · rintro (rfl | rfl)
    · rw [isIntegerNormPreservingLine_span_intVec_iff]
      have hv := (isNormPreservingVector_iff _ _).mp
        (isNormPreservingVector_lopezFamilyMatrix_v1 a c)
      exact ⟨fun hz ↦ one_ne_zero (congrFun hz 0), hv.2⟩
    · rw [isIntegerNormPreservingLine_span_intVec_iff]
      have hv := (isNormPreservingVector_iff _ _).mp
        (isNormPreservingVector_lopezFamilyMatrix_v2 a c h)
      exact ⟨fun hz ↦ hv.1 (by rw [hz, intVec_zero]), hv.2⟩

/-- Complete two-line classification for `lopezExampleMatrix` (`a = 4, c = -2`): the only
norm-preserving lines are `ℝ ∙ ⟨1, -1⟩` and `ℝ ∙ ⟨17, -19⟩`. -/
theorem isNormPreservingLine_lopezExampleMatrix_iff
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine lopezExampleMatrix L ↔
      L = ℝ ∙ intVec ![1, -1] ∨ L = ℝ ∙ intVec ![17, -19] := by
  rw [← lopezFamilyMatrix_four_neg_two,
    isNormPreservingLine_lopezFamilyMatrix_iff 4 (-2) (by decide),
    lopezFamilyMatrix_v2_four_neg_two]

/-- For `(a, c) = (2, -3)`, the raw formula vector `⟨16, -12⟩` spans the same line as
`⟨4, -3⟩`. -/
theorem span_intVec_sixteen_neg_twelve_eq :
    (ℝ ∙ intVec ![16, -12]) = ℝ ∙ intVec ![4, -3] := by
  have hsmul : intVec ![16, -12] = (4 : ℝ) • intVec ![4, -3] := by
    ext i; fin_cases i <;> (simp [intVec_apply]; norm_num)
  rw [hsmul, Submodule.span_singleton_smul_eq (IsUnit.mk0 (4 : ℝ) (by norm_num))]

/-- Complete two-line classification for Figure 2 (`a = 2, c = -3`): the only norm-preserving
lines for `lopezFamilyMatrix 2 (-3)` are `ℝ ∙ ⟨1, -1⟩` and `ℝ ∙ ⟨4, -3⟩`. -/
theorem isNormPreservingLine_lopezFamily_two_neg_three_iff
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine (lopezFamilyMatrix 2 (-3)) L ↔
      L = ℝ ∙ intVec ![1, -1] ∨ L = ℝ ∙ intVec ![4, -3] := by
  have h := isNormPreservingLine_lopezFamilyMatrix_iff 2 (-3) (by decide) L
  have hv2 :
      intVec ![((2 : ℤ) - 1) ^ 2 + ((-3 : ℤ) - 1) ^ 2 - 1,
        1 - (2 : ℤ) ^ 2 - (-3 : ℤ) ^ 2] = intVec ![16, -12] := by
    congr 1
  rwa [hv2, span_intVec_sixteen_neg_twelve_eq] at h

end Papers.arxiv_2106_12019

end
