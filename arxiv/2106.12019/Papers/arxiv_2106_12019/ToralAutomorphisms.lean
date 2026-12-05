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
public import PaperLib.Dynamics.Torus.Automorphism
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Length-Preserving Directions: Application to Toral Automorphisms

Formalization of Section 5, Bullet 3 (*"Application to toral automorphisms"*, lines 895–941) from
Juan Tolosa, *"Length-Preserving Directions and Some Diophantine Equations"*
(`arXiv:2106.12019v1`).

## Main declarations and source correspondence

- Eq. `` (lines 895–908): `toralFamilyIntMatrix`, `toralFamilyGL`,
  `toralFamilyMatrix`, `toralFamilyAutomorphism`, `measurePreserving_toralFamilyAutomorphism`,
  `ergodic_toralFamilyAutomorphism`, `isStronglyMixing_toralFamilyAutomorphism`,
  `toralFamilyEigvalPos`, `toralFamilyEigvalNeg`, `toralFamilyEigvalPos_gt_one_of_pos`,
  `abs_toralFamilyEigvalNeg_lt_one_of_pos`, `abs_toralFamilyEigvalPos_lt_one_of_neg`,
  `one_lt_abs_toralFamilyEigvalNeg_of_neg`, `abs_toralFamilyEigvalPos_ne_one`,
  `abs_toralFamilyEigvalNeg_ne_one`, `irrational_eigenvector_slope_of_toralFamilyMatrix`.
- Lines 909–911: `toralV1`, `toralV2`, `isNormPreservingLine_toralFamilyMatrix_iff`,
  `isIntegerNormPreservingLine_toralFamilyMatrix_iff`, `toralV3`, `toralUnstableVec`,
  `toralStableVec`, `hasEigenvector_toralUnstableVec`, `hasEigenvector_toralStableVec`,
  `toralFamily_pow_toralUnstableVec_decomp`, `toralFamily_pow_toralStableVec_decomp`,
  `eigendirection_unstable_bisects_normPreserving`,
  `eigendirection_stable_bisects_normPreserving`.
- Eq. `` (lines 912–941): `toralExMatrix`, `toralExGL`,
  `isNormPreservingLine_toralExMatrix_iff`, `isIntegerNormPreservingLine_toralExMatrix_iff`,
  `irrational_toralEx_eigvalPos`, `irrational_toralEx_eigvalNeg`, `toralEx_pow_u`,
  `toralEx_pow_u_decomp`, `toralEx_pow_w`, `toralEx_pow_w_decomp`,
  `toralExAutomorphism_iterate_coe`, `toralExIntMatrix_pow_ten`, `toralEx_pow_ten_v1`,
  `toralEx_pow_ten_v2`, `toralEx_pow_ten_u`, `toralEx_pow_ten_w`.

## Formalization notes

- Section 5, line 909: prose claims integer solution lines bisect eigendirections. Actually
  eigendirections bisect norm-preserving lines, while for `q ≠ 0`, `⟪v₁, v₂⟫ = -2q ≠ 0`
  (`inner_toralV1_toralV2_ne_zero`) and norm-preserving lines do not bisect eigendirections
  (`not_normPreserving_bisects_eigendirections`, `not_normPreserving_v2_bisects_eigendirections`).
- Section 5, line 927: `(1 + √5)ⁿ u` misprints `(2 + √5)ⁿ u`; for every `n ≥ 1`,
  `Aⁿ u ≠ (1 + √5)ⁿ u` (`toralEx_pow_u_ne_one_add_sqrt_five`).
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

/-! ### 1. Symmetric `det = -1` matrix family and canonical torus automorphisms -/

/-- The `2 × 2` integer matrix family `A(q) = [[q + 1, q], [q, q - 1]]` from Section 5. -/
@[expose] def toralFamilyIntMatrix (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![q + 1, q], ![q, q - 1]]

theorem toralFamilyIntMatrix_def (q : ℤ) :
    toralFamilyIntMatrix q = Matrix.of ![![q + 1, q], ![q, q - 1]] := rfl
@[simp, grind =] theorem toralFamilyIntMatrix_zero_zero (q : ℤ) :
    toralFamilyIntMatrix q 0 0 = q + 1 := rfl
@[simp, grind =] theorem toralFamilyIntMatrix_zero_one (q : ℤ) :
    toralFamilyIntMatrix q 0 1 = q := rfl
@[simp, grind =] theorem toralFamilyIntMatrix_one_zero (q : ℤ) :
    toralFamilyIntMatrix q 1 0 = q := rfl
@[simp, grind =] theorem toralFamilyIntMatrix_one_one (q : ℤ) :
    toralFamilyIntMatrix q 1 1 = q - 1 := rfl

/-- `toralFamilyIntMatrix q` is symmetric. -/
theorem toralFamilyIntMatrix_transpose (q : ℤ) :
    (toralFamilyIntMatrix q)ᵀ = toralFamilyIntMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `toralFamilyIntMatrix q` satisfies `Matrix.IsSymm`. -/
theorem toralFamilyIntMatrix_isSymm (q : ℤ) : (toralFamilyIntMatrix q).IsSymm :=
  toralFamilyIntMatrix_transpose q

/-- `toralFamilyIntMatrix q` has determinant `-1` for every `q : ℤ`. -/
theorem toralFamilyIntMatrix_det (q : ℤ) : (toralFamilyIntMatrix q).det = -1 := by
  rw [toralFamilyIntMatrix_def, Matrix.det_fin_two]; simp; ring

/-- `toralFamilyIntMatrix q` has trace `2 * q`. -/
theorem toralFamilyIntMatrix_trace (q : ℤ) : (toralFamilyIntMatrix q).trace = 2 * q := by
  rw [toralFamilyIntMatrix_def, Matrix.trace_fin_two]; simp; ring

/-- `toralFamilyIntMatrix q` in `GL (Fin 2) ℤ` with inverse `[[1 - q, q], [q, -q - 1]]`. -/
@[expose] def toralFamilyGL (q : ℤ) : GL (Fin 2) ℤ where
  val := toralFamilyIntMatrix q
  inv := Matrix.of ![![1 - q, q], ![q, -q - 1]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp, grind =] theorem toralFamilyGL_val (q : ℤ) :
    (toralFamilyGL q : Matrix (Fin 2) (Fin 2) ℤ) = toralFamilyIntMatrix q := rfl
@[grind =] theorem toralFamilyGL_inv_val (q : ℤ) :
    ((toralFamilyGL q)⁻¹ : GL (Fin 2) ℤ).val = Matrix.of ![![1 - q, q], ![q, -q - 1]] := rfl

/-- The real matrix `A(q)` on `EuclideanSpace ℝ (Fin 2)` induced by `toralFamilyIntMatrix q`. -/
@[expose] def toralFamilyMatrix (q : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (toralFamilyIntMatrix q).map (Int.castRingHom ℝ)

theorem toralFamilyMatrix_def (q : ℤ) :
    toralFamilyMatrix q = (toralFamilyIntMatrix q).map (Int.castRingHom ℝ) := rfl
theorem toralFamilyMatrix_eq (q : ℤ) :
    toralFamilyMatrix q = Matrix.of ![![(q : ℝ) + 1, (q : ℝ)], ![(q : ℝ), (q : ℝ) - 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toralFamilyMatrix]
@[simp, grind =] theorem toralFamilyMatrix_zero_zero (q : ℤ) :
    toralFamilyMatrix q 0 0 = (q : ℝ) + 1 := by simp [toralFamilyMatrix]
@[simp, grind =] theorem toralFamilyMatrix_zero_one (q : ℤ) :
    toralFamilyMatrix q 0 1 = (q : ℝ) := by simp [toralFamilyMatrix]
@[simp, grind =] theorem toralFamilyMatrix_one_zero (q : ℤ) :
    toralFamilyMatrix q 1 0 = (q : ℝ) := by simp [toralFamilyMatrix]
@[simp, grind =] theorem toralFamilyMatrix_one_one (q : ℤ) :
    toralFamilyMatrix q 1 1 = (q : ℝ) - 1 := by simp [toralFamilyMatrix]

/-- `toralFamilyMatrix q` is symmetric. -/
theorem toralFamilyMatrix_transpose (q : ℤ) : (toralFamilyMatrix q)ᵀ = toralFamilyMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `toralFamilyMatrix q` satisfies `Matrix.IsSymm`. -/
theorem toralFamilyMatrix_isSymm (q : ℤ) : (toralFamilyMatrix q).IsSymm :=
  toralFamilyMatrix_transpose q

/-- `toralFamilyMatrix q` has determinant `-1`. -/
theorem toralFamilyMatrix_det (q : ℤ) : (toralFamilyMatrix q).det = -1 := by
  rw [toralFamilyMatrix_eq, Matrix.det_fin_two]; simp; ring

/-- `toralFamilyMatrix q` has trace `2 * (q : ℝ)`. -/
theorem toralFamilyMatrix_trace (q : ℤ) : (toralFamilyMatrix q).trace = 2 * (q : ℝ) := by
  rw [toralFamilyMatrix_eq, Matrix.trace_fin_two]; simp; ring

private lemma toralFamilyIntMatrix_pow_map (q : ℤ) (m : ℕ) :
    ((toralFamilyIntMatrix q) ^ m).map (Int.castRingHom ℝ) = toralFamilyMatrix q ^ m :=
  map_pow (Int.castRingHom ℝ).mapMatrix (toralFamilyIntMatrix q) m

private lemma toEuclideanLin_toralFamilyMatrix_apply (q : ℤ) (x y : ℝ) :
    (toralFamilyMatrix q).toEuclideanLin (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![((q : ℝ) + 1) * x + (q : ℝ) * y, (q : ℝ) * x + ((q : ℝ) - 1) * y] := by
  ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_pow_of_hasEigenvector {A : Matrix (Fin 2) (Fin 2) ℝ}
    {μ : ℝ} {e : EuclideanSpace ℝ (Fin 2)}
    (he : Module.End.HasEigenvector A.toEuclideanLin μ e) (n : ℕ) :
    (A ^ n).toEuclideanLin e = μ ^ n • e := by
  induction n with
  | zero => simp [Matrix.toLpLin_one]
  | succ n ih =>
    rw [pow_succ, Matrix.toLpLin_mul_same, LinearMap.comp_apply, he.apply_eq_smul, map_smul, ih,
      smul_smul, mul_comm, ← pow_succ]

/-- The topological group automorphism of `UnitAddTorus (Fin 2)` induced by `toralFamilyGL q`. -/
@[expose] def toralFamilyAutomorphism (q : ℤ) : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2) :=
  UnitAddTorus.matrixAutomorphism (toralFamilyGL q)

theorem toralFamilyAutomorphism_def (q : ℤ) :
    (toralFamilyAutomorphism q : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      UnitAddTorus.matrixEndomorphism (toralFamilyIntMatrix q) :=
  UnitAddTorus.matrixAutomorphism_def (toralFamilyGL q)

@[simp, grind =] theorem toralFamilyAutomorphism_apply (q : ℤ) (x : UnitAddTorus (Fin 2)) :
    toralFamilyAutomorphism q x = UnitAddTorus.matrixEndomorphism (toralFamilyIntMatrix q) x :=
  UnitAddTorus.matrixAutomorphism_apply (toralFamilyGL q) x

/-- Iterates of `toralFamilyAutomorphism q` correspond to `(toralFamilyIntMatrix q) ^ m`. -/
theorem toralFamilyAutomorphism_iterate (q : ℤ) (m : ℕ) :
    (toralFamilyAutomorphism q)^[m] =
      UnitAddTorus.matrixEndomorphism ((toralFamilyIntMatrix q) ^ m) :=
  UnitAddTorus.matrixAutomorphism_iterate (toralFamilyGL q) m

/-- Lift of `toralFamilyAutomorphism q` to `Fin 2 → ℝ` via `toralFamilyMatrix q`. -/
theorem toralFamilyAutomorphism_coe (q : ℤ) (v : Fin 2 → ℝ) :
    toralFamilyAutomorphism q (fun j ↦ (v j : UnitAddCircle)) =
      fun i ↦ (((toralFamilyMatrix q).toEuclideanLin (WithLp.toLp 2 v)) i : UnitAddCircle) := by
  rw [toralFamilyAutomorphism_apply, UnitAddTorus.matrixEndomorphism_coe,
    Matrix.toLpLin_apply]
  rfl

/-- Lift of iterates `(toralFamilyAutomorphism q)^[m]` to `Fin 2 → ℝ`. -/
theorem toralFamilyAutomorphism_iterate_coe (q : ℤ) (m : ℕ) (v : Fin 2 → ℝ) :
    (toralFamilyAutomorphism q)^[m] (fun j ↦ (v j : UnitAddCircle)) = fun i ↦
      ((((toralFamilyMatrix q) ^ m).toEuclideanLin (WithLp.toLp 2 v)) i : UnitAddCircle) := by
  rw [toralFamilyAutomorphism_iterate, UnitAddTorus.matrixEndomorphism_coe,
    toralFamilyIntMatrix_pow_map, Matrix.toLpLin_apply]

/-- Every `toralFamilyAutomorphism q` preserves Haar measure on `UnitAddTorus (Fin 2)`. -/
theorem measurePreserving_toralFamilyAutomorphism (q : ℤ) :
    MeasureTheory.MeasurePreserving (toralFamilyAutomorphism q)
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2)))
      MeasureTheory.volume :=
  UnitAddTorus.measurePreserving_matrixAutomorphism (toralFamilyGL q)

/-- `FlatTorus 2 ≃ₜ+ UnitAddTorus (Fin 2)` intertwines `toralEndomorphism` and
`toralFamilyAutomorphism q`. -/
theorem flatTorusContinuousAddEquivUnitAddTorus_toralFamilyEndomorphism (q : ℤ)
    (z : Dynamics.FlatTorus 2) :
    Dynamics.flatTorusContinuousAddEquivUnitAddTorus 2
        (Dynamics.toralEndomorphism (toralFamilyIntMatrix q) z) =
      toralFamilyAutomorphism q (Dynamics.flatTorusContinuousAddEquivUnitAddTorus 2 z) := by
  rw [Dynamics.flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism,
    toralFamilyAutomorphism_apply]

/-- `Dynamics.toralEndomorphism (toralFamilyIntMatrix q)` preserves `flatTorusHaarMeasure 2`. -/
theorem measurePreserving_toralFamilyEndomorphism (q : ℤ) :
    MeasureTheory.MeasurePreserving (Dynamics.toralEndomorphism (toralFamilyIntMatrix q))
      (Dynamics.flatTorusHaarMeasure 2) (Dynamics.flatTorusHaarMeasure 2) :=
  Dynamics.measurePreserving_toralEndomorphism
    (by rw [toralFamilyIntMatrix_det]; exact neg_ne_zero.mpr one_ne_zero)

/-- `(FlatTorus 2, toralEndomorphism (toralFamilyIntMatrix q))` is measurably isomorphic to
`(UnitAddTorus (Fin 2), toralFamilyAutomorphism q)`. -/
theorem isMeasurablyIsomorphic_toralFamily (q : ℤ) :
    MeasureTheory.IsMeasurablyIsomorphic (Dynamics.toralEndomorphism (toralFamilyIntMatrix q))
      (Dynamics.flatTorusHaarMeasure 2) (toralFamilyAutomorphism q)
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))) := by
  simpa only [toralFamilyAutomorphism_def] using
    Dynamics.isMeasurablyIsomorphic_toralEndomorphism_matrixEndomorphism (toralFamilyIntMatrix q)

/-! ### 2. Eigenvalues, irrationality, and irrational eigenvector slopes -/

/-- For every nonzero integer `q`, `√(q² + 1)` is irrational. -/
theorem irrational_sqrt_sq_add_one {q : ℤ} (hq : q ≠ 0) :
    Irrational (Real.sqrt ((q : ℝ) ^ 2 + 1)) := by
  let n : ℕ := q.natAbs; have hn_pos : 0 < n := Int.natAbs_pos.mpr hq
  have hcast : ((q : ℝ) ^ 2 + 1) = (((n ^ 2 + 1 : ℕ) : ℝ)) := by
    have hq_sq : (q : ℤ) ^ 2 = (n ^ 2 : ℕ) := by
      simpa only [n, Int.natCast_pow] using (Int.natAbs_sq q).symm
    exact_mod_cast congrArg (· + (1 : ℤ)) hq_sq
  rw [hcast, irrational_sqrt_natCast_iff]; rintro ⟨r, hr⟩
  have hr_gt : n < r := by
    by_contra hle; have hsq : r * r ≤ n * n := Nat.mul_le_mul (not_lt.mp hle) (not_lt.mp hle)
    nlinarith
  have hsq2 : (n + 1) * (n + 1) ≤ r * r := Nat.mul_le_mul hr_gt hr_gt; nlinarith

/-- The larger eigenvalue `q + √(q² + 1)` of `toralFamilyMatrix q`. -/
@[expose] noncomputable def toralFamilyEigvalPos (q : ℤ) : ℝ :=
  (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 1)

/-- The smaller eigenvalue `q - √(q² + 1)` of `toralFamilyMatrix q`. -/
@[expose] noncomputable def toralFamilyEigvalNeg (q : ℤ) : ℝ :=
  (q : ℝ) - Real.sqrt ((q : ℝ) ^ 2 + 1)

theorem toralFamilyEigvalPos_def (q : ℤ) :
    toralFamilyEigvalPos q = (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 1) := rfl
theorem toralFamilyEigvalNeg_def (q : ℤ) :
    toralFamilyEigvalNeg q = (q : ℝ) - Real.sqrt ((q : ℝ) ^ 2 + 1) := rfl

private lemma sqrt_sq_add_one_sq (q : ℤ) :
    (Real.sqrt ((q : ℝ) ^ 2 + 1)) ^ 2 = (q : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
private lemma sqrt_sq_add_one_pos (q : ℤ) : 0 < Real.sqrt ((q : ℝ) ^ 2 + 1) :=
  Real.sqrt_pos.mpr (by positivity)

/-- `toralFamilyEigvalPos q` satisfies `λ² - 2q λ - 1 = 0`. -/
theorem toralFamilyEigvalPos_sq (q : ℤ) :
    (toralFamilyEigvalPos q) ^ 2 - 2 * (q : ℝ) * toralFamilyEigvalPos q - 1 = 0 := by
  have hs := sqrt_sq_add_one_sq q; rw [toralFamilyEigvalPos_def]; nlinarith

/-- `toralFamilyEigvalNeg q` satisfies `λ² - 2q λ - 1 = 0`. -/
theorem toralFamilyEigvalNeg_sq (q : ℤ) :
    (toralFamilyEigvalNeg q) ^ 2 - 2 * (q : ℝ) * toralFamilyEigvalNeg q - 1 = 0 := by
  have hs := sqrt_sq_add_one_sq q; rw [toralFamilyEigvalNeg_def]; nlinarith

/-- Product of the two eigenvalues is `-1`. -/
theorem toralFamilyEigvalPos_mul_neg (q : ℤ) :
    toralFamilyEigvalPos q * toralFamilyEigvalNeg q = -1 := by
  have hs := sqrt_sq_add_one_sq q; rw [toralFamilyEigvalPos_def, toralFamilyEigvalNeg_def]
  nlinarith

/-- Sum of the two eigenvalues is `2q`. -/
theorem toralFamilyEigvalPos_add_neg (q : ℤ) :
    toralFamilyEigvalPos q + toralFamilyEigvalNeg q = 2 * (q : ℝ) := by
  rw [toralFamilyEigvalPos_def, toralFamilyEigvalNeg_def]; ring

private lemma abs_toralFamilyEigvalPos_mul_neg (q : ℤ) :
    |toralFamilyEigvalPos q| * |toralFamilyEigvalNeg q| = 1 := by
  rw [← abs_mul, toralFamilyEigvalPos_mul_neg, abs_neg, abs_one]

/-- For `q > 0`, `toralFamilyEigvalPos q = q + √(q² + 1) > 1` (unstable eigenvalue). -/
theorem toralFamilyEigvalPos_gt_one_of_pos {q : ℤ} (hq : 0 < q) :
    1 < toralFamilyEigvalPos q := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  have hs : 0 < Real.sqrt ((q : ℝ) ^ 2 + 1) := sqrt_sq_add_one_pos q
  rw [toralFamilyEigvalPos_def]; linarith

/-- For `q > 0`, `|toralFamilyEigvalNeg q| = |q - √(q² + 1)| < 1` (stable eigenvalue). -/
theorem abs_toralFamilyEigvalNeg_lt_one_of_pos {q : ℤ} (hq : 0 < q) :
    |toralFamilyEigvalNeg q| < 1 := by
  have hpos := toralFamilyEigvalPos_gt_one_of_pos hq
  have habs := abs_toralFamilyEigvalPos_mul_neg q
  rw [abs_of_pos (by linarith)] at habs
  nlinarith [abs_nonneg (toralFamilyEigvalNeg q)]

/-- For `q < 0`, `|toralFamilyEigvalNeg q| = |q - √(q² + 1)| > 1` (unstable eigenvalue). -/
theorem one_lt_abs_toralFamilyEigvalNeg_of_neg {q : ℤ} (hq : q < 0) :
    1 < |toralFamilyEigvalNeg q| := by
  have hq1 : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
  have hs : 0 < Real.sqrt ((q : ℝ) ^ 2 + 1) := sqrt_sq_add_one_pos q
  have hlt : toralFamilyEigvalNeg q < -1 := by rw [toralFamilyEigvalNeg_def]; linarith
  rw [abs_of_neg (by linarith)]; linarith

/-- For `q < 0`, `|toralFamilyEigvalPos q| = |q + √(q² + 1)| < 1` (stable eigenvalue). -/
theorem abs_toralFamilyEigvalPos_lt_one_of_neg {q : ℤ} (hq : q < 0) :
    |toralFamilyEigvalPos q| < 1 := by
  have hneg := one_lt_abs_toralFamilyEigvalNeg_of_neg hq
  have habs := abs_toralFamilyEigvalPos_mul_neg q
  nlinarith [abs_nonneg (toralFamilyEigvalPos q)]

/-- For every `q ≠ 0`, `|toralFamilyEigvalPos q| ≠ 1` (hyperbolicity). -/
theorem abs_toralFamilyEigvalPos_ne_one {q : ℤ} (hq : q ≠ 0) :
    |toralFamilyEigvalPos q| ≠ 1 := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact (abs_toralFamilyEigvalPos_lt_one_of_neg hlt).ne
  · have hpos := toralFamilyEigvalPos_gt_one_of_pos hgt
    rw [abs_of_pos (by linarith)]
    exact hpos.ne'

/-- For every `q ≠ 0`, `|toralFamilyEigvalNeg q| ≠ 1` (hyperbolicity). -/
theorem abs_toralFamilyEigvalNeg_ne_one {q : ℤ} (hq : q ≠ 0) :
    |toralFamilyEigvalNeg q| ≠ 1 := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact (one_lt_abs_toralFamilyEigvalNeg_of_neg hlt).ne'
  · exact (abs_toralFamilyEigvalNeg_lt_one_of_pos hgt).ne

/-- Characteristic polynomial of `toralFamilyMatrix q`. -/
theorem toralFamilyMatrix_charpoly (q : ℤ) :
    (toralFamilyMatrix q).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * (q : ℝ)) * Polynomial.X - 1 := by
  rw [Matrix.charpoly_fin_two, toralFamilyMatrix_trace, toralFamilyMatrix_det, map_neg, map_one]
  ring

private lemma isRoot_toralFamilyCharpoly {q : ℤ} {μ : ℝ}
    (h : μ ^ 2 - 2 * (q : ℝ) * μ - 1 = 0) : (toralFamilyMatrix q).charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, toralFamilyMatrix_charpoly]; simpa using h

/-- `toralFamilyEigvalPos q` is a root of `(toralFamilyMatrix q).charpoly`. -/
theorem isRoot_charpoly_toralFamilyEigvalPos (q : ℤ) :
    (toralFamilyMatrix q).charpoly.IsRoot (toralFamilyEigvalPos q) :=
  isRoot_toralFamilyCharpoly (toralFamilyEigvalPos_sq q)

/-- `toralFamilyEigvalNeg q` is a root of `(toralFamilyMatrix q).charpoly`. -/
theorem isRoot_charpoly_toralFamilyEigvalNeg (q : ℤ) :
    (toralFamilyMatrix q).charpoly.IsRoot (toralFamilyEigvalNeg q) :=
  isRoot_toralFamilyCharpoly (toralFamilyEigvalNeg_sq q)

private lemma toralFamilyMatrix_eigen_coords {q : ℤ} {μ : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin μ v) :
    ((q : ℝ) + 1) * v 0 + (q : ℝ) * v 1 = μ * v 0 ∧
      (q : ℝ) * v 0 + ((q : ℝ) - 1) * v 1 = μ * v 1 := by
  have ha := hv.apply_eq_smul
  have hp : v = WithLp.toLp 2 ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hp, toEuclideanLin_toralFamilyMatrix_apply] at ha
  exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ha,
    by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha⟩

/-- Every real eigenvalue `μ` of `toralFamilyMatrix q` is `q + √(q² + 1)` or `q - √(q² + 1)`. -/
theorem toralFamilyEigval_eq_or_eq_of_hasEigenvector {q : ℤ} {μ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin μ v) :
    μ = toralFamilyEigvalPos q ∨ μ = toralFamilyEigvalNeg q := by
  obtain ⟨h0, h1⟩ := toralFamilyMatrix_eigen_coords hv
  have hc1 : (μ ^ 2 - 2 * (q : ℝ) * μ - 1) * v 0 = 0 := by
    linear_combination (-(μ - (q : ℝ) + 1)) * h0 - (q : ℝ) * h1
  have hc2 : (μ ^ 2 - 2 * (q : ℝ) * μ - 1) * v 1 = 0 := by
    linear_combination -(q : ℝ) * h0 + (-(μ - (q : ℝ) - 1)) * h1
  have hpoly : μ ^ 2 - 2 * (q : ℝ) * μ - 1 = 0 := by
    by_contra hne
    have hv0 := (mul_eq_zero.mp hc1).resolve_left hne
    have hv1 := (mul_eq_zero.mp hc2).resolve_left hne
    apply hv.2; ext i; fin_cases i <;> simp [hv0, hv1]
  have hs := sqrt_sq_add_one_sq q
  have hprod : (μ - toralFamilyEigvalPos q) * (μ - toralFamilyEigvalNeg q) = 0 := by
    rw [toralFamilyEigvalPos_def, toralFamilyEigvalNeg_def]; nlinarith
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp

/-- For `q ≠ 0`, `toralFamilyEigvalPos q` is irrational. -/
theorem irrational_toralFamilyEigvalPos {q : ℤ} (hq : q ≠ 0) :
    Irrational (toralFamilyEigvalPos q) := by
  rw [toralFamilyEigvalPos_def]; exact (irrational_sqrt_sq_add_one hq).intCast_add q

/-- For `q ≠ 0`, `toralFamilyEigvalNeg q` is irrational. -/
theorem irrational_toralFamilyEigvalNeg {q : ℤ} (hq : q ≠ 0) :
    Irrational (toralFamilyEigvalNeg q) := by
  rw [toralFamilyEigvalNeg_def, sub_eq_add_neg]
  exact (irrational_sqrt_sq_add_one hq).neg.intCast_add q

/-- For `q ≠ 0`, every eigenvector of `toralFamilyMatrix q` has nonzero coordinates and irrational
slopes `v 1 / v 0` and `v 0 / v 1`. -/
theorem irrational_eigenvector_slope_of_toralFamilyMatrix {q : ℤ} (hq : q ≠ 0) {μ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin μ v) :
    v 0 ≠ 0 ∧ Irrational (v 1 / v 0) ∧ v 1 ≠ 0 ∧ Irrational (v 0 / v 1) := by
  obtain ⟨h0, h1⟩ := toralFamilyMatrix_eigen_coords hv
  have hqr : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hv0 : v 0 ≠ 0 := by
    intro hz; rw [hz, mul_zero, zero_add, mul_zero] at h0
    have hv1 := (mul_eq_zero.mp h0).resolve_left hqr
    apply hv.2; ext i; fin_cases i <;> simp [hz, hv1]
  have hv1 : v 1 ≠ 0 := by
    intro hz; rw [hz, mul_zero, add_zero, mul_zero] at h1
    exact hv0 ((mul_eq_zero.mp h1).resolve_left hqr)
  have hquad : (q : ℝ) * v 1 ^ 2 + 2 * v 0 * v 1 - (q : ℝ) * v 0 ^ 2 = 0 := by
    linear_combination v 1 * h0 - v 0 * h1
  have hsq : ((q : ℝ) * (v 1 / v 0) + 1) ^ 2 = (q : ℝ) ^ 2 + 1 := by
    have hdiv : (q : ℝ) * (v 1 / v 0) ^ 2 + 2 * (v 1 / v 0) - (q : ℝ) = 0 := by
      field_simp [hv0]; linarith
    linear_combination (q : ℝ) * hdiv
  have hirr : Irrational (v 1 / v 0) := by
    rintro ⟨r, hr⟩
    have hsqrt : Real.sqrt ((q : ℝ) ^ 2 + 1) = |(q : ℝ) * (r : ℝ) + 1| := by
      rw [← hsq, hr, Real.sqrt_sq_eq_abs]
    have hrat : (|(q : ℤ) * r + 1| : ℚ) = |(q : ℝ) * (r : ℝ) + 1| := by push_cast; rfl
    exact irrational_sqrt_sq_add_one hq ⟨|(q : ℤ) * r + 1|, hrat.trans hsqrt.symm⟩
  exact ⟨hv0, hirr, hv1, (by field_simp [hv0, hv1] : v 0 / v 1 = (v 1 / v 0)⁻¹) ▸ hirr.inv⟩

/-! ### 3. Integer norm-preserving lines, equal-norm vectors, and bisection -/

/-- First integer norm-preserving vector `v₁ = ⟨1, -1⟩` for `toralFamilyMatrix q`. -/
@[expose] def toralV1 : Fin 2 → ℤ := ![1, -1]
/-- Second integer norm-preserving vector `v₂(q) = ⟨1 - q, 1 + q⟩` for `toralFamilyMatrix q`. -/
@[expose] def toralV2 (q : ℤ) : Fin 2 → ℤ := ![1 - q, 1 + q]

theorem toralV1_def : toralV1 = ![1, -1] := rfl
theorem toralV2_def (q : ℤ) : toralV2 q = ![1 - q, 1 + q] := rfl
@[simp, grind =] theorem toralV1_zero : toralV1 0 = 1 := rfl
@[simp, grind =] theorem toralV1_one : toralV1 1 = -1 := rfl
@[simp, grind =] theorem toralV2_zero (q : ℤ) : toralV2 q 0 = 1 - q := rfl
@[simp, grind =] theorem toralV2_one (q : ℤ) : toralV2 q 1 = 1 + q := rfl

private lemma intVec_fin2_eq' (a b : ℤ) :
    intVec ![a, b] = WithLp.toLp 2 ![(a : ℝ), (b : ℝ)] := by ext i; fin_cases i <;> simp
private lemma toralV1_intVec_eq : intVec toralV1 = WithLp.toLp 2 ![(1 : ℝ), -1] := by
  ext i; fin_cases i <;> simp
private lemma toralV2_intVec_eq (q : ℤ) :
    intVec (toralV2 q) = WithLp.toLp 2 ![1 - (q : ℝ), 1 + (q : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma toEuclideanLin_toralFamilyMatrix_v1 (q : ℤ) :
    (toralFamilyMatrix q).toEuclideanLin (intVec toralV1) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  rw [toralV1_intVec_eq, toEuclideanLin_toralFamilyMatrix_apply]; ext i; fin_cases i <;> simp
private lemma toEuclideanLin_toralFamilyMatrix_v2 (q : ℤ) :
    (toralFamilyMatrix q).toEuclideanLin (intVec (toralV2 q)) =
      WithLp.toLp 2 ![1 + (q : ℝ), (q : ℝ) - 1] := by
  rw [toralV2_intVec_eq, toEuclideanLin_toralFamilyMatrix_apply]
  ext i; fin_cases i <;> simp <;> ring

private lemma toralV2_ne_zero (q : ℤ) : toralV2 q ≠ 0 := by
  intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
  simp only [toralV2_zero, toralV2_one, Pi.zero_apply] at h0 h1; omega

/-- `intVec toralV1` is norm-preserving for `toralFamilyMatrix q` for every `q : ℤ`. -/
theorem isNormPreservingVector_toralV1 (q : ℤ) :
    IsNormPreservingVector (toralFamilyMatrix q) (intVec toralV1) := by
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr ⟨fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0, ?_⟩
  rw [toEuclideanLin_toralFamilyMatrix_v1, toralV1_intVec_eq]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- `intVec (toralV2 q)` is norm-preserving for `toralFamilyMatrix q` for every `q : ℤ`. -/
theorem isNormPreservingVector_toralV2 (q : ℤ) :
    IsNormPreservingVector (toralFamilyMatrix q) (intVec (toralV2 q)) := by
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr ⟨fun h ↦ toralV2_ne_zero q (by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h
    simpa [intVec_apply] using hi), ?_⟩
  rw [toEuclideanLin_toralFamilyMatrix_v2, toralV2_intVec_eq]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `ℝ ∙ intVec toralV1` is an integer norm-preserving line for `toralFamilyMatrix q`. -/
theorem isIntegerNormPreservingLine_toralV1 (q : ℤ) :
    IsIntegerNormPreservingLine (toralFamilyMatrix q) (ℝ ∙ intVec toralV1) :=
  (isIntegerNormPreservingLine_span_intVec_iff (toralFamilyMatrix q) toralV1).mpr
    ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0,
      ((isNormPreservingVector_iff _ _).mp (isNormPreservingVector_toralV1 q)).2⟩

/-- `ℝ ∙ intVec (toralV2 q)` is an integer norm-preserving line for `toralFamilyMatrix q`. -/
theorem isIntegerNormPreservingLine_toralV2 (q : ℤ) :
    IsIntegerNormPreservingLine (toralFamilyMatrix q) (ℝ ∙ intVec (toralV2 q)) :=
  (isIntegerNormPreservingLine_span_intVec_iff (toralFamilyMatrix q) (toralV2 q)).mpr
    ⟨toralV2_ne_zero q,
      ((isNormPreservingVector_iff _ _).mp (isNormPreservingVector_toralV2 q)).2⟩

/-- The integer norm-preserving lines `ℝ ∙ intVec toralV1` and `ℝ ∙ intVec (toralV2 q)` differ. -/
theorem span_intVec_toralV1_ne_toralV2 (q : ℤ) :
    (ℝ ∙ intVec toralV1) ≠ (ℝ ∙ intVec (toralV2 q)) := by
  intro heq
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Submodule.mem_span_singleton_self (intVec (toralV2 q)))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  simp at h0 h1; linarith

private lemma toralFamilyMatrix_norm_sq_sub (q : ℤ) (x y : ℝ) :
    ‖(toralFamilyMatrix q).toEuclideanLin (WithLp.toLp 2 ![x, y])‖ ^ 2 -
        ‖WithLp.toLp 2 ![x, y]‖ ^ 2 =
      2 * (q : ℝ) * (x + y) * (((q : ℝ) + 1) * x + ((q : ℝ) - 1) * y) := by
  calc
    ‖(toralFamilyMatrix q).toEuclideanLin (WithLp.toLp 2 ![x, y])‖ ^ 2 -
        ‖WithLp.toLp 2 ![x, y]‖ ^ 2
      = (2 * (q : ℝ) * ((q : ℝ) + 1)) * x ^ 2 + (4 * (q : ℝ) ^ 2) * x * y +
          (2 * (q : ℝ) * ((q : ℝ) - 1)) * y ^ 2 := by
        rw [toEuclideanLin_toralFamilyMatrix_apply]
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
    _ = 2 * (q : ℝ) * (x + y) * (((q : ℝ) + 1) * x + ((q : ℝ) - 1) * y) := by ring

/-- For every `q ≠ 0`, `toralFamilyMatrix q` has exactly two norm-preserving lines:
`ℝ ∙ intVec toralV1` and `ℝ ∙ intVec (toralV2 q)`. -/
theorem isNormPreservingLine_toralFamilyMatrix_iff {q : ℤ} (hq : q ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine (toralFamilyMatrix q) L ↔
      L = ℝ ∙ intVec toralV1 ∨ L = ℝ ∙ intVec (toralV2 q) := by
  constructor
  · intro hL
    have hL' := (isNormPreservingLine_iff _ _).mp hL
    have hbot : L ≠ ⊥ := fun hbot ↦
      one_ne_zero (by have hd := hL'.1; rw [hbot, finrank_bot] at hd; exact hd.symm)
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hnorm := hL'.2 v hvL
    have hvp : v = WithLp.toLp 2 ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    have hdiff : ‖(toralFamilyMatrix q).toEuclideanLin (WithLp.toLp 2 ![v 0, v 1])‖ ^ 2 -
        ‖WithLp.toLp 2 ![v 0, v 1]‖ ^ 2 = 0 := by
      rw [← hvp, hnorm, sub_self]
    rw [toralFamilyMatrix_norm_sq_sub] at hdiff
    have h2q : 2 * (q : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hq)
    have hfac : (v 0 + v 1) * (((q : ℝ) + 1) * v 0 + ((q : ℝ) - 1) * v 1) = 0 := by
      apply (mul_eq_zero.mp (by rw [← mul_assoc]; exact hdiff)).resolve_left
      exact h2q
    rcases mul_eq_zero.mp hfac with hsum | hlin
    · left
      have hv_eq : v = v 0 • intVec toralV1 := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, intVec_apply,
            toralV1_zero, Int.cast_one, mul_one]
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, intVec_apply,
            toralV1_one, Int.cast_neg, Int.cast_one]
          linarith
      have hc0 : v 0 ≠ 0 := fun hz ↦ hv0 (by rw [hv_eq, hz, zero_smul])
      rw [hL.eq_span_of_mem hvL hv0, hv_eq,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 (v 0) hc0)]
    · right
      let c : ℝ := ((1 - (q : ℝ)) * v 0 + (1 + (q : ℝ)) * v 1) / (2 * ((q : ℝ) ^ 2 + 1))
      have hden : 2 * ((q : ℝ) ^ 2 + 1) ≠ 0 := by positivity
      have hv_eq : v = c • intVec (toralV2 q) := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, intVec_apply,
            toralV2_zero, Int.cast_sub, Int.cast_one, c]
          field_simp; linear_combination ((q : ℝ) + 1) * hlin
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, intVec_apply,
            toralV2_one, Int.cast_add, Int.cast_one, c]
          field_simp; linear_combination ((q : ℝ) - 1) * hlin
      have hc0 : c ≠ 0 := fun hz ↦ hv0 (by rw [hv_eq, hz, zero_smul])
      rw [hL.eq_span_of_mem hvL hv0, hv_eq,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
  · rintro (rfl | rfl)
    · exact ((isIntegerNormPreservingLine_iff _ _).mp (isIntegerNormPreservingLine_toralV1 q)).1
    · exact ((isIntegerNormPreservingLine_iff _ _).mp (isIntegerNormPreservingLine_toralV2 q)).1

/-- For every `q ≠ 0`, `toralFamilyMatrix q` has exactly two integer norm-preserving lines:
`ℝ ∙ intVec toralV1` and `ℝ ∙ intVec (toralV2 q)`. -/
theorem isIntegerNormPreservingLine_toralFamilyMatrix_iff {q : ℤ} (hq : q ≠ 0)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsIntegerNormPreservingLine (toralFamilyMatrix q) L ↔
      L = ℝ ∙ intVec toralV1 ∨ L = ℝ ∙ intVec (toralV2 q) := by
  constructor
  · intro hL
    exact (isNormPreservingLine_toralFamilyMatrix_iff hq L).mp
      ((isIntegerNormPreservingLine_iff _ _).mp hL).1
  · rintro (rfl | rfl)
    · exact isIntegerNormPreservingLine_toralV1 q
    · exact isIntegerNormPreservingLine_toralV2 q

/-- Rescaled partner vector `v₃(q) = (q² + 1)⁻¹/² • v₂(q)`, having the same norm as `v₁`. -/
@[expose] noncomputable def toralV3 (q : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt ((q : ℝ) ^ 2 + 1)) • intVec (toralV2 q)

theorem toralV3_def (q : ℤ) :
    toralV3 q = (1 / Real.sqrt ((q : ℝ) ^ 2 + 1)) • intVec (toralV2 q) := rfl

/-- `‖intVec toralV1‖ = √2`. -/
theorem norm_intVec_toralV1 : ‖intVec toralV1‖ = Real.sqrt 2 := by
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq,
    toralV1_intVec_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- `‖intVec (toralV2 q)‖ = √2 * √(q² + 1)`. -/
theorem norm_intVec_toralV2 (q : ℤ) :
    ‖intVec (toralV2 q)‖ = Real.sqrt 2 * Real.sqrt ((q : ℝ) ^ 2 + 1) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [toralV2_intVec_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    Real.sq_sqrt (by positivity), sqrt_sq_add_one_sq]; simp; ring

/-- `‖toralV3 q‖ = √2`. -/
theorem norm_toralV3 (q : ℤ) : ‖toralV3 q‖ = Real.sqrt 2 := by
  have hs := sqrt_sq_add_one_pos q
  rw [toralV3_def, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hs.le), norm_intVec_toralV2]
  field_simp [hs.ne']

/-- `toralV3 q` and `intVec toralV1` have the exact same Euclidean norm. -/
theorem norm_toralV3_eq_norm_toralV1 (q : ℤ) : ‖toralV3 q‖ = ‖intVec toralV1‖ :=
  (norm_toralV3 q).trans norm_intVec_toralV1.symm

/-- `toralV3 q` is norm-preserving for `toralFamilyMatrix q`. -/
theorem isNormPreservingVector_toralV3 (q : ℤ) :
    IsNormPreservingVector (toralFamilyMatrix q) (toralV3 q) :=
  isNormPreservingVector_smul (isNormPreservingVector_toralV2 q)
    (one_div_ne_zero (sqrt_sq_add_one_pos q).ne')

/-- Sum vector `u(q) = v₁ + v₃(q)` along the `(q + √(q² + 1))`-eigendirection (unstable for
`q > 0`, stable for `q < 0`; eigenvalue `1` for `q = 0`). -/
@[expose] noncomputable def toralUnstableVec (q : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  intVec toralV1 + toralV3 q
/-- Difference vector `w(q) = v₁ - v₃(q)` along the `(q - √(q² + 1))`-eigendirection (stable for
`q > 0`, unstable for `q < 0`; eigenvalue `-1` for `q = 0`). -/
@[expose] noncomputable def toralStableVec (q : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  intVec toralV1 - toralV3 q

theorem toralUnstableVec_def (q : ℤ) : toralUnstableVec q = intVec toralV1 + toralV3 q := rfl
theorem toralStableVec_def (q : ℤ) : toralStableVec q = intVec toralV1 - toralV3 q := rfl

private lemma toral_pm_v3_ne_zero (q : ℤ) {s : ℝ} (hs : s ≠ 0) :
    intVec toralV1 + s • toralV3 q ≠ 0 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, toralV3_def,
    intVec_apply, toralV1_zero, toralV1_one, toralV2_zero, toralV2_one, Int.cast_one,
    Int.cast_neg, Int.cast_sub, Int.cast_add] at h0 h1
  exact mul_ne_zero (mul_ne_zero hs (one_div_ne_zero (sqrt_sq_add_one_pos q).ne'))
    two_ne_zero (by linear_combination h0 + h1)

/-- `toralUnstableVec q` is nonzero for every `q : ℤ`. -/
theorem toralUnstableVec_ne_zero (q : ℤ) : toralUnstableVec q ≠ 0 := by
  rw [toralUnstableVec_def, ← one_smul ℝ (toralV3 q)]; exact toral_pm_v3_ne_zero q one_ne_zero

/-- `toralStableVec q` is nonzero for every `q : ℤ`. -/
theorem toralStableVec_ne_zero (q : ℤ) : toralStableVec q ≠ 0 := by
  rw [toralStableVec_def, sub_eq_add_neg, ← neg_one_smul ℝ (toralV3 q)]
  exact toral_pm_v3_ne_zero q (neg_ne_zero.mpr one_ne_zero)

/-- The eigenvectors `toralUnstableVec q` and `toralStableVec q` are orthogonal. -/
theorem inner_toralUnstableVec_toralStableVec (q : ℤ) :
    ⟪toralUnstableVec q, toralStableVec q⟫_ℝ = 0 := by
  rw [toralUnstableVec_def, toralStableVec_def, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_toralV3_eq_norm_toralV1,
    real_inner_comm (toralV3 q)]; ring

private lemma toralFamily_pm_eigenspace (q : ℤ) {s : ℝ} (hs2 : s ^ 2 = 1) :
    (toralFamilyMatrix q).toEuclideanLin (intVec toralV1 + s • toralV3 q) =
      ((q : ℝ) + s * Real.sqrt ((q : ℝ) ^ 2 + 1)) • (intVec toralV1 + s • toralV3 q) := by
  have hp := sqrt_sq_add_one_pos q; have hsq := sqrt_sq_add_one_sq q
  have hne : Real.sqrt ((q : ℝ) ^ 2 + 1) ≠ 0 := hp.ne'
  rw [map_add, map_smul, toralV3_def, map_smul, toEuclideanLin_toralFamilyMatrix_v1,
    toEuclideanLin_toralFamilyMatrix_v2, toralV1_intVec_eq, toralV2_intVec_eq]
  ext i; revert i; rw [Fin.forall_fin_two]; simp
  constructor
  · field_simp [hne]
    linear_combination -((1 - (q : ℝ)) * Real.sqrt ((q : ℝ) ^ 2 + 1)) * hs2 - s * hsq
  · field_simp [hne]
    linear_combination -((1 + (q : ℝ)) * Real.sqrt ((q : ℝ) ^ 2 + 1)) * hs2 + s * hsq

/-- `toralUnstableVec q` is an eigenvector of `toralFamilyMatrix q` for `q + √(q² + 1)`
(unstable for `q > 0`, stable for `q < 0`). -/
theorem hasEigenvector_toralUnstableVec (q : ℤ) :
    Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin
      (toralFamilyEigvalPos q) (toralUnstableVec q) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, toralUnstableVec_ne_zero q⟩
  simpa [toralUnstableVec_def, toralFamilyEigvalPos_def] using
    toralFamily_pm_eigenspace q (one_pow 2)

/-- `toralStableVec q` is an eigenvector of `toralFamilyMatrix q` for `q - √(q² + 1)`
(stable for `q > 0`, unstable for `q < 0`). -/
theorem hasEigenvector_toralStableVec (q : ℤ) :
    Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin
      (toralFamilyEigvalNeg q) (toralStableVec q) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, toralStableVec_ne_zero q⟩
  have h := toralFamily_pm_eigenspace q (neg_one_sq : (-1 : ℝ) ^ 2 = 1)
  rwa [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg,
    ← toralStableVec_def, ← toralFamilyEigvalNeg_def] at h

/-- Iterate formula `(A(q) ^ n) u(q) = (q + √(q² + 1)) ^ n • u(q)`. -/
theorem toralFamily_pow_toEuclideanLin_toralUnstableVec (q : ℤ) (n : ℕ) :
    (toralFamilyMatrix q ^ n).toEuclideanLin (toralUnstableVec q) =
      (toralFamilyEigvalPos q) ^ n • toralUnstableVec q :=
  toEuclideanLin_pow_of_hasEigenvector (hasEigenvector_toralUnstableVec q) n

/-- Iterate formula `(A(q) ^ n) w(q) = (q - √(q² + 1)) ^ n • w(q)`. -/
theorem toralFamily_pow_toEuclideanLin_toralStableVec (q : ℤ) (n : ℕ) :
    (toralFamilyMatrix q ^ n).toEuclideanLin (toralStableVec q) =
      (toralFamilyEigvalNeg q) ^ n • toralStableVec q :=
  toEuclideanLin_pow_of_hasEigenvector (hasEigenvector_toralStableVec q) n

private lemma toEuclideanLin_toralFamilyMatrix_pow_intVec (q : ℤ) (n : ℕ) (v : Fin 2 → ℤ) :
    (toralFamilyMatrix q ^ n).toEuclideanLin (intVec v) =
      intVec ((toralFamilyIntMatrix q ^ n) *ᵥ v) := by
  rw [← toralFamilyIntMatrix_pow_map]
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, intVec_apply, Matrix.map_apply,
    Int.coe_castRingHom, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]

/-- Integer-arithmetic iterate decomposition along the `(q + √(q² + 1))`-eigendirection
`toralUnstableVec q` (unstable for `q > 0`, stable for `q < 0`) for every `q : ℤ` and `n : ℕ`. -/
theorem toralFamily_pow_toralUnstableVec_decomp (q : ℤ) (n : ℕ) :
    (toralFamilyMatrix q ^ n).toEuclideanLin (toralUnstableVec q) =
      intVec ((toralFamilyIntMatrix q ^ n) *ᵥ toralV1) +
        (1 / Real.sqrt ((q : ℝ) ^ 2 + 1)) •
          intVec ((toralFamilyIntMatrix q ^ n) *ᵥ toralV2 q) := by
  rw [toralUnstableVec_def, toralV3_def, map_add, map_smul,
    toEuclideanLin_toralFamilyMatrix_pow_intVec, toEuclideanLin_toralFamilyMatrix_pow_intVec]

/-- Integer-arithmetic iterate decomposition along the `(q - √(q² + 1))`-eigendirection
`toralStableVec q` (stable for `q > 0`, unstable for `q < 0`) for every `q : ℤ` and `n : ℕ`. -/
theorem toralFamily_pow_toralStableVec_decomp (q : ℤ) (n : ℕ) :
    (toralFamilyMatrix q ^ n).toEuclideanLin (toralStableVec q) =
      intVec ((toralFamilyIntMatrix q ^ n) *ᵥ toralV1) -
        (1 / Real.sqrt ((q : ℝ) ^ 2 + 1)) •
          intVec ((toralFamilyIntMatrix q ^ n) *ᵥ toralV2 q) := by
  rw [toralStableVec_def, toralV3_def, map_sub, map_smul,
    toEuclideanLin_toralFamilyMatrix_pow_intVec, toEuclideanLin_toralFamilyMatrix_pow_intVec]

private lemma unit_toralV3_eq_unit_toralV2 (q : ℤ) :
    (‖toralV3 q‖)⁻¹ • toralV3 q = (‖intVec (toralV2 q)‖)⁻¹ • intVec (toralV2 q) := by
  have hs := sqrt_sq_add_one_pos q
  rw [norm_toralV3, toralV3_def, norm_intVec_toralV2, smul_smul]; congr 1; field_simp [hs.ne']

private lemma inner_pm_v3_bisects (q : ℤ) {s : ℝ} (hs2 : s ^ 2 = 1) :
    ⟪intVec toralV1 + s • toralV3 q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ =
      s * ⟪intVec toralV1 + s • toralV3 q, (‖toralV3 q‖)⁻¹ • toralV3 q⟫_ℝ := by
  rw [inner_smul_right, inner_smul_right, inner_add_left, inner_add_left, inner_smul_left,
    inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_toralV3_eq_norm_toralV1, real_inner_comm (toralV3 q)]
  linear_combination (-(‖intVec toralV1‖⁻¹ * ‖intVec toralV1‖ ^ 2)) * hs2

/-- The `(q + √(q² + 1))`-eigendirection `toralUnstableVec q` (unstable for `q > 0`, stable for
`q < 0`) bisects `intVec toralV1` and `toralV3 q`. -/
theorem eigendirection_unstable_bisects_normPreserving (q : ℤ) :
    ⟪toralUnstableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ =
      ⟪toralUnstableVec q, (‖toralV3 q‖)⁻¹ • toralV3 q⟫_ℝ := by
  simpa [toralUnstableVec_def] using inner_pm_v3_bisects q (one_pow 2)

/-- The `(q + √(q² + 1))`-eigendirection `toralUnstableVec q` (unstable for `q > 0`, stable for
`q < 0`) bisects `intVec toralV1` and `intVec (toralV2 q)`. -/
theorem eigendirection_unstable_bisects_normPreserving_v2 (q : ℤ) :
    ⟪toralUnstableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ =
      ⟪toralUnstableVec q, (‖intVec (toralV2 q)‖)⁻¹ • intVec (toralV2 q)⟫_ℝ :=
  (eigendirection_unstable_bisects_normPreserving q).trans
    (congrArg (⟪toralUnstableVec q, ·⟫_ℝ) (unit_toralV3_eq_unit_toralV2 q))

/-- The `(q - √(q² + 1))`-eigendirection `toralStableVec q` (stable for `q > 0`, unstable for
`q < 0`) bisects `intVec toralV1` and `toralV3 q` (opposite sign). -/
theorem eigendirection_stable_bisects_normPreserving (q : ℤ) :
    ⟪toralStableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ =
      -⟪toralStableVec q, (‖toralV3 q‖)⁻¹ • toralV3 q⟫_ℝ := by
  have h := inner_pm_v3_bisects q (neg_one_sq : (-1 : ℝ) ^ 2 = 1)
  rwa [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← toralStableVec_def] at h

/-- The `(q - √(q² + 1))`-eigendirection `toralStableVec q` (stable for `q > 0`, unstable for
`q < 0`) bisects `intVec toralV1` and `intVec (toralV2 q)` (opposite sign). -/
theorem eigendirection_stable_bisects_normPreserving_v2 (q : ℤ) :
    ⟪toralStableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ =
      -⟪toralStableVec q, (‖intVec (toralV2 q)‖)⁻¹ • intVec (toralV2 q)⟫_ℝ :=
  (eigendirection_stable_bisects_normPreserving q).trans
    (congrArg (-⟪toralStableVec q, ·⟫_ℝ) (unit_toralV3_eq_unit_toralV2 q))

/-- Normalized `(q + √(q² + 1))`-eigendirection `toralUnstableVec q` (unstable for `q > 0`,
stable for `q < 0`) has equal absolute cosine with both norm-preserving lines. -/
theorem abs_inner_unit_toralUnstableVec_normPreserving (q : ℤ) :
    |⟪(‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ| =
      |⟪(‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q,
          (‖intVec (toralV2 q)‖)⁻¹ • intVec (toralV2 q)⟫_ℝ| := by
  simp only [inner_smul_left, eigendirection_unstable_bisects_normPreserving_v2]

/-- Normalized `(q - √(q² + 1))`-eigendirection `toralStableVec q` (stable for `q > 0`, unstable
for `q < 0`) has equal absolute cosine with both norm-preserving lines. -/
theorem abs_inner_unit_toralStableVec_normPreserving (q : ℤ) :
    |⟪(‖toralStableVec q‖)⁻¹ • toralStableVec q, (‖intVec toralV1‖)⁻¹ • intVec toralV1⟫_ℝ| =
      |⟪(‖toralStableVec q‖)⁻¹ • toralStableVec q,
          (‖intVec (toralV2 q)‖)⁻¹ • intVec (toralV2 q)⟫_ℝ| := by
  simp only [inner_smul_left, eigendirection_stable_bisects_normPreserving_v2, mul_neg, abs_neg]

/-! ### 4. Formalization note for line 909: non-orthogonality and failure of converse bisection -/

/-- Exact inner product `⟪v₁, v₂(q)⟫ = -2q`. -/
theorem inner_toralV1_toralV2 (q : ℤ) :
    ⟪intVec toralV1, intVec (toralV2 q)⟫_ℝ = -2 * (q : ℝ) := by
  rw [toralV1_intVec_eq, toralV2_intVec_eq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]; ring

/-- For every `q ≠ 0`, `v₁` and `v₂(q)` are not orthogonal. -/
theorem inner_toralV1_toralV2_ne_zero {q : ℤ} (hq : q ≠ 0) :
    ⟪intVec toralV1, intVec (toralV2 q)⟫_ℝ ≠ 0 := by
  rw [inner_toralV1_toralV2]; exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hq)

private lemma inner_toralV1_toralV3 (q : ℤ) :
    ⟪intVec toralV1, toralV3 q⟫_ℝ = -2 * (q : ℝ) / Real.sqrt ((q : ℝ) ^ 2 + 1) := by
  rw [toralV3_def, inner_smul_right, inner_toralV1_toralV2]; ring

private lemma norm_sq_toral_pm_v3 (q : ℤ) {s : ℝ} (hs2 : s ^ 2 = 1) :
    ‖intVec toralV1 + s • toralV3 q‖ ^ 2 = 4 - 4 * s * (q : ℝ) / Real.sqrt ((q : ℝ) ^ 2 + 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_toralV3_eq_norm_toralV1,
    norm_intVec_toralV1, Real.sq_sqrt (by positivity),
    real_inner_comm (intVec toralV1) (toralV3 q), inner_toralV1_toralV3]
  linear_combination 2 * hs2

private lemma norm_sq_toralUnstableVec (q : ℤ) :
    ‖toralUnstableVec q‖ ^ 2 = 4 - 4 * (q : ℝ) / Real.sqrt ((q : ℝ) ^ 2 + 1) := by
  simpa [toralUnstableVec_def] using norm_sq_toral_pm_v3 q (one_pow 2)

private lemma norm_sq_toralStableVec (q : ℤ) :
    ‖toralStableVec q‖ ^ 2 = 4 + 4 * (q : ℝ) / Real.sqrt ((q : ℝ) ^ 2 + 1) := by
  have h := norm_sq_toral_pm_v3 q (neg_one_sq : (-1 : ℝ) ^ 2 = 1)
  rw [neg_one_smul, ← sub_eq_add_neg, ← toralStableVec_def] at h
  rw [h]; ring

private lemma norm_sq_toralUnstableVec_ne_stable {q : ℤ} (hq : q ≠ 0) :
    ‖toralUnstableVec q‖ ^ 2 ≠ ‖toralStableVec q‖ ^ 2 := by
  intro heq; rw [norm_sq_toralUnstableVec, norm_sq_toralStableVec] at heq
  have hdiff : 4 * (q : ℝ) / Real.sqrt ((q : ℝ) ^ 2 + 1) = 0 := by linarith
  have hmul := (div_eq_zero_iff.mp hdiff).resolve_right (sqrt_sq_add_one_pos q).ne'
  exact hq (Int.cast_eq_zero.mp (by linarith : (q : ℝ) = 0))

private lemma abs_inner_unit_ne_of_half_norm_sq {z : EuclideanSpace ℝ (Fin 2)} {q : ℤ}
    (hq : q ≠ 0) (hu : |⟪z, toralUnstableVec q⟫_ℝ| = ‖toralUnstableVec q‖ ^ 2 / 2)
    (hw : |⟪z, toralStableVec q⟫_ℝ| = ‖toralStableVec q‖ ^ 2 / 2) :
    |⟪z, (‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q⟫_ℝ| ≠
      |⟪z, (‖toralStableVec q‖)⁻¹ • toralStableVec q⟫_ℝ| := by
  intro heq
  have hu_pos : 0 < ‖toralUnstableVec q‖ := norm_pos_iff.mpr (toralUnstableVec_ne_zero q)
  have hw_pos : 0 < ‖toralStableVec q‖ := norm_pos_iff.mpr (toralStableVec_ne_zero q)
  rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hu_pos.le), abs_of_nonneg (inv_nonneg.mpr hw_pos.le), hu, hw]
    at heq
  have h1 : (‖toralUnstableVec q‖)⁻¹ * (‖toralUnstableVec q‖ ^ 2 / 2) =
      ‖toralUnstableVec q‖ / 2 := by field_simp [hu_pos.ne']
  have h2 : (‖toralStableVec q‖)⁻¹ * (‖toralStableVec q‖ ^ 2 / 2) =
      ‖toralStableVec q‖ / 2 := by field_simp [hw_pos.ne']
  exact norm_sq_toralUnstableVec_ne_stable hq (congrArg (· ^ 2) (by linarith))

private lemma inner_v1_pm_v3 (q : ℤ) {s : ℝ} (hs2 : s ^ 2 = 1) :
    ⟪intVec toralV1, intVec toralV1 + s • toralV3 q⟫_ℝ =
      ‖intVec toralV1 + s • toralV3 q‖ ^ 2 / 2 := by
  rw [norm_sq_toral_pm_v3 q hs2, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_intVec_toralV1, Real.sq_sqrt (by positivity), inner_toralV1_toralV3]; ring

/-- Counterexample for Section 5, line 909: for every `q ≠ 0`, `v₁` does not bisect the two
eigendirections `toralUnstableVec q` and `toralStableVec q`. -/
theorem not_normPreserving_bisects_eigendirections {q : ℤ} (hq : q ≠ 0) :
    |⟪intVec toralV1, (‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q⟫_ℝ| ≠
      |⟪intVec toralV1, (‖toralStableVec q‖)⁻¹ • toralStableVec q⟫_ℝ| := by
  refine abs_inner_unit_ne_of_half_norm_sq hq ?_ ?_
  · rw [show ⟪intVec toralV1, toralUnstableVec q⟫_ℝ = ‖toralUnstableVec q‖ ^ 2 / 2 by
      simpa [toralUnstableVec_def] using inner_v1_pm_v3 q (one_pow 2),
      abs_of_nonneg (by positivity)]
  · rw [show ⟪intVec toralV1, toralStableVec q⟫_ℝ = ‖toralStableVec q‖ ^ 2 / 2 by
      have h := inner_v1_pm_v3 q (neg_one_sq : (-1 : ℝ) ^ 2 = 1)
      rwa [neg_one_smul, ← sub_eq_add_neg, ← toralStableVec_def] at h,
      abs_of_nonneg (by positivity)]

/-- Counterexample for Section 5, line 909 (for `v₂(q)`): for every `q ≠ 0`, `v₂(q)` does not bisect
the two eigendirections `toralUnstableVec q` and `toralStableVec q`. -/
theorem not_normPreserving_v2_bisects_eigendirections {q : ℤ} (hq : q ≠ 0) :
    |⟪intVec (toralV2 q), (‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q⟫_ℝ| ≠
      |⟪intVec (toralV2 q), (‖toralStableVec q‖)⁻¹ • toralStableVec q⟫_ℝ| := by
  have hs := sqrt_sq_add_one_pos q
  have hv3 : |⟪toralV3 q, (‖toralUnstableVec q‖)⁻¹ • toralUnstableVec q⟫_ℝ| ≠
      |⟪toralV3 q, (‖toralStableVec q‖)⁻¹ • toralStableVec q⟫_ℝ| := by
    refine abs_inner_unit_ne_of_half_norm_sq hq ?_ ?_
    · rw [show ⟪toralV3 q, toralUnstableVec q⟫_ℝ = ‖toralUnstableVec q‖ ^ 2 / 2 by
        rw [norm_sq_toralUnstableVec, toralUnstableVec_def, inner_add_right,
          real_inner_self_eq_norm_sq, norm_toralV3, Real.sq_sqrt (by positivity),
          real_inner_comm (intVec toralV1) (toralV3 q), inner_toralV1_toralV3]
        ring, abs_of_nonneg (by positivity)]
    · rw [show ⟪toralV3 q, toralStableVec q⟫_ℝ = -(‖toralStableVec q‖ ^ 2 / 2) by
        rw [norm_sq_toralStableVec, toralStableVec_def, inner_sub_right,
          real_inner_self_eq_norm_sq, norm_toralV3, Real.sq_sqrt (by positivity),
          real_inner_comm (intVec toralV1) (toralV3 q), inner_toralV1_toralV3]
        ring, abs_neg, abs_of_nonneg (by positivity)]
  intro heq; apply hv3
  have hscale (e : EuclideanSpace ℝ (Fin 2)) :
      |⟪toralV3 q, e⟫_ℝ| = (Real.sqrt ((q : ℝ) ^ 2 + 1))⁻¹ * |⟪intVec (toralV2 q), e⟫_ℝ| := by
    rw [toralV3_def, one_div, inner_smul_left, conj_trivial, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [hscale, hscale, heq]

/-! ### 5. Halmos ergodicity and strong mixing for `q ≠ 0` -/

private lemma eigval_pow_ne_one {q : ℤ} (hq : q ≠ 0) {μ : ℝ}
    (hquad : μ ^ 2 - 2 * (q : ℝ) * μ - 1 = 0) {m : ℕ} (hm : 0 < m) : μ ^ m ≠ 1 := by
  intro hpow; have habs_pow : |μ| ^ m = 1 := by rw [← abs_pow, hpow, abs_one]
  have habs : |μ| = 1 := by
    rcases lt_trichotomy |μ| 1 with hlt | heq | hgt
    · have : |μ| ^ m < 1 := pow_lt_one₀ (abs_nonneg μ) hlt hm.ne'; linarith
    · exact heq
    · have : 1 < |μ| ^ m := one_lt_pow₀ hgt hm.ne'; linarith
  rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> (norm_num at hquad; exact hq hquad)

/-- For every `q ≠ 0` and `m > 0`, `det (I - A(q)^m) ≠ 0`. -/
theorem det_one_sub_toralFamilyIntMatrix_pow_ne_zero {q : ℤ} (hq : q ≠ 0)
    {m : ℕ} (hm : 0 < m) : (1 - toralFamilyIntMatrix q ^ m).det ≠ 0 := by
  intro hdet
  have hdet_real : (1 - toralFamilyMatrix q ^ m).det = 0 := by
    have hm1 : (Int.castRingHom ℝ).mapMatrix (1 - toralFamilyIntMatrix q ^ m) =
        1 - toralFamilyMatrix q ^ m := by rw [map_sub, map_one, map_pow]; rfl
    rw [← hm1, ← RingHom.map_det (Int.castRingHom ℝ), hdet, map_zero]
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_real
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hv0 : v ≠ 0 := fun h ↦
    hx0 (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) h)
  have hfix : (toralFamilyMatrix q ^ m).toEuclideanLin v = v := by
    ext i; have hi := congrFun hx i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    rw [Matrix.toLpLin_apply]; exact hi.symm
  have hinner_eigen : ∀ {μ : ℝ} {e : EuclideanSpace ℝ (Fin 2)},
      Module.End.HasEigenvector (toralFamilyMatrix q).toEuclideanLin μ e →
      μ ^ m ≠ 1 → ⟪e, v⟫_ℝ = 0 := by
    intro μ e he hμ
    have hadj : ⟪(toralFamilyMatrix q ^ m).toEuclideanLin e, v⟫_ℝ =
        ⟪e, (toralFamilyMatrix q ^ m).toEuclideanLin v⟫_ℝ := by
      have h1 : (toralFamilyMatrix q ^ m).toEuclideanLin =
          LinearMap.adjoint (toralFamilyMatrix q ^ m).toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow,
          toralFamilyMatrix_transpose]
      conv_rhs => rw [h1]
      exact (LinearMap.adjoint_inner_right _ e v).symm
    rw [toEuclideanLin_pow_of_hasEigenvector he m, hfix, inner_smul_left, conj_trivial] at hadj
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hμ)
  have hu := hinner_eigen (hasEigenvector_toralUnstableVec q)
    (eigval_pow_ne_one hq (toralFamilyEigvalPos_sq q) hm)
  have hw := hinner_eigen (hasEigenvector_toralStableVec q)
    (eigval_pow_ne_one hq (toralFamilyEigvalNeg_sq q) hm)
  rw [toralUnstableVec_def, inner_add_left] at hu; rw [toralStableVec_def, inner_sub_left] at hw
  have hv1 : ⟪intVec toralV1, v⟫_ℝ = 0 := by linarith
  have hv2 : ⟪intVec (toralV2 q), v⟫_ℝ = 0 := by
    have h3 : ⟪toralV3 q, v⟫_ℝ = 0 := by linarith
    rw [toralV3_def, inner_smul_left] at h3
    exact (mul_eq_zero.mp h3).resolve_left (one_div_ne_zero (sqrt_sq_add_one_pos q).ne')
  rw [toralV1_intVec_eq, PiLp.inner_apply, Fin.sum_univ_two] at hv1
  rw [toralV2_intVec_eq, PiLp.inner_apply, Fin.sum_univ_two] at hv2
  simp only [RCLike.inner_apply, conj_trivial, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv1 hv2
  have hv_zero0 : v 0 = 0 := by linear_combination ((1 + (q : ℝ)) * hv1 + hv2) / 2
  have hv_zero1 : v 1 = 0 := by linarith
  apply hv0; ext i; fin_cases i <;> simp [hv_zero0, hv_zero1]

/-- For `q ≠ 0`, `toralFamilyAutomorphism q` is ergodic on `(UnitAddTorus (Fin 2), volume)`. -/
theorem ergodic_toralFamilyAutomorphism {q : ℤ} (hq : q ≠ 0) :
    Ergodic (toralFamilyAutomorphism q)
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))) :=
  (UnitAddTorus.ergodic_matrixAutomorphism_iff_det_one_sub_pow_ne_zero
    (toralFamilyGL q)).mpr fun _ hm ↦ det_one_sub_toralFamilyIntMatrix_pow_ne_zero hq hm

/-- For `q ≠ 0`, `toralFamilyAutomorphism q` is strongly mixing on `UnitAddTorus (Fin 2)`. -/
theorem isStronglyMixing_toralFamilyAutomorphism {q : ℤ} (hq : q ≠ 0) :
    MeasureTheory.IsStronglyMixing (toralFamilyAutomorphism q)
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))) :=
  UnitAddTorus.isStronglyMixing_of_ergodic_matrixAutomorphism (ergodic_toralFamilyAutomorphism hq)

/-- For `q ≠ 0`, `toralFamilyAutomorphism q` is weakly mixing on `UnitAddTorus (Fin 2)`. -/
theorem isWeaklyMixing_toralFamilyAutomorphism {q : ℤ} (hq : q ≠ 0) :
    MeasureTheory.IsWeaklyMixing (toralFamilyAutomorphism q)
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin 2))) :=
  UnitAddTorus.isWeaklyMixing_of_ergodic_matrixAutomorphism (ergodic_toralFamilyAutomorphism hq)

/-- For `q ≠ 0`, `toralEndomorphism (toralFamilyIntMatrix q)` is ergodic on `FlatTorus 2`. -/
theorem ergodic_toralFamilyEndomorphism {q : ℤ} (hq : q ≠ 0) :
    Ergodic (Dynamics.toralEndomorphism (toralFamilyIntMatrix q))
      (Dynamics.flatTorusHaarMeasure 2) :=
  ((Dynamics.ergodic_toralEndomorphism_tfae (toralFamilyGL q)).out 1 5).mpr
    fun _ hm ↦ det_one_sub_toralFamilyIntMatrix_pow_ne_zero hq hm

/-- For `q ≠ 0`, `toralEndomorphism (toralFamilyIntMatrix q)` is strongly mixing on
`FlatTorus 2`. -/
theorem isStronglyMixing_toralFamilyEndomorphism {q : ℤ} (hq : q ≠ 0) :
    MeasureTheory.IsStronglyMixing (Dynamics.toralEndomorphism (toralFamilyIntMatrix q))
      (Dynamics.flatTorusHaarMeasure 2) :=
  Dynamics.isStronglyMixing_of_ergodic_toralEndomorphism (A := toralFamilyGL q)
    (ergodic_toralFamilyEndomorphism hq)

/-! ### 6. Concrete example `A = [[3, 2], [2, 1]]` (`q = 2`, ``) and note -/

/-- The `q = 2` example matrix `[[3, 2], [2, 1]]` from Section 5 (``). -/
@[expose] def toralExMatrix : Matrix (Fin 2) (Fin 2) ℝ := toralFamilyMatrix 2
/-- The `q = 2` integer matrix `[[3, 2], [2, 1]]` packaged in `GL (Fin 2) ℤ`. -/
@[expose] def toralExGL : GL (Fin 2) ℤ := toralFamilyGL 2

theorem toralExMatrix_def : toralExMatrix = toralFamilyMatrix 2 := rfl
theorem toralExMatrix_eq : toralExMatrix = Matrix.of ![![3, 2], ![2, 1]] := by
  rw [toralExMatrix_def, toralFamilyMatrix_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
theorem toralExGL_def : toralExGL = toralFamilyGL 2 := rfl
theorem toralExGL_val :
    (toralExGL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![3, 2], ![2, 1]] := by
  rw [toralExGL_def, toralFamilyGL_val, toralFamilyIntMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- For `q = 2`, `toralV2 2 = ![-1, 3]`. -/
theorem toralV2_two : toralV2 2 = ![-1, 3] := by ext i; fin_cases i <;> simp

/-- For `q = 2`, `toralExMatrix` has exactly two norm-preserving lines: `ℝ ∙ intVec ![1, -1]`
and `ℝ ∙ intVec ![-1, 3]`. -/
theorem isNormPreservingLine_toralExMatrix_iff
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsNormPreservingLine toralExMatrix L ↔
      L = ℝ ∙ intVec ![1, -1] ∨ L = ℝ ∙ intVec ![-1, 3] := by
  simpa only [toralExMatrix_def, toralV1_def, toralV2_two] using
    isNormPreservingLine_toralFamilyMatrix_iff (q := 2) (by decide) L

/-- For `q = 2`, `toralExMatrix` has exactly two integer norm-preserving lines:
`ℝ ∙ intVec ![1, -1]` and `ℝ ∙ intVec ![-1, 3]`. -/
theorem isIntegerNormPreservingLine_toralExMatrix_iff
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsIntegerNormPreservingLine toralExMatrix L ↔
      L = ℝ ∙ intVec ![1, -1] ∨ L = ℝ ∙ intVec ![-1, 3] := by
  simpa only [toralExMatrix_def, toralV1_def, toralV2_two] using
    isIntegerNormPreservingLine_toralFamilyMatrix_iff (q := 2) (by decide) L

/-- For `q = 2`, `toralFamilyEigvalPos 2 = 2 + √5`. -/
theorem toralFamilyEigvalPos_two : toralFamilyEigvalPos 2 = 2 + Real.sqrt 5 := by
  rw [toralFamilyEigvalPos_def]; norm_num
/-- For `q = 2`, `toralFamilyEigvalNeg 2 = 2 - √5`. -/
theorem toralFamilyEigvalNeg_two : toralFamilyEigvalNeg 2 = 2 - Real.sqrt 5 := by
  rw [toralFamilyEigvalNeg_def]; norm_num

/-- `2 + √5 > 1` (unstable eigenvalue). -/
theorem toralEx_eigvalPos_gt_one : 1 < toralFamilyEigvalPos 2 := by
  rw [toralFamilyEigvalPos_two]
  have : (0 : ℝ) < Real.sqrt 5 := by positivity
  linarith

/-- `|2 - √5| < 1` (stable eigenvalue). -/
theorem abs_toralEx_eigvalNeg_lt_one : |toralFamilyEigvalNeg 2| < 1 := by
  rw [toralFamilyEigvalNeg_two, abs_lt]
  have hlo : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- `2 + √5` is irrational. -/
theorem irrational_toralEx_eigvalPos : Irrational (2 + Real.sqrt 5) := by
  simpa only [toralFamilyEigvalPos_two] using
    irrational_toralFamilyEigvalPos (q := 2) (by decide)

/-- `2 - √5` is irrational. -/
theorem irrational_toralEx_eigvalNeg : Irrational (2 - Real.sqrt 5) := by
  simpa only [toralFamilyEigvalNeg_two] using
    irrational_toralFamilyEigvalNeg (q := 2) (by decide)

/-- For `q = 2`, `toralV3 2 = (1 / √5) • intVec ![-1, 3]`. -/
theorem toralV3_two : toralV3 2 = (1 / Real.sqrt 5) • intVec ![-1, 3] := by
  rw [toralV3_def, toralV2_two]; norm_num

/-- `toralUnstableVec 2` is an eigenvector of `toralExMatrix` with eigenvalue `2 + √5`. -/
theorem hasEigenvector_toralEx_unstable :
    Module.End.HasEigenvector toralExMatrix.toEuclideanLin (2 + Real.sqrt 5)
      (toralUnstableVec 2) := by
  simpa only [toralExMatrix_def, toralFamilyEigvalPos_two] using hasEigenvector_toralUnstableVec 2

/-- `toralStableVec 2` is an eigenvector of `toralExMatrix` with eigenvalue `2 - √5`. -/
theorem hasEigenvector_toralEx_stable :
    Module.End.HasEigenvector toralExMatrix.toEuclideanLin (2 - Real.sqrt 5)
      (toralStableVec 2) := by
  simpa only [toralExMatrix_def, toralFamilyEigvalNeg_two] using hasEigenvector_toralStableVec 2

/-- Unstable iterate formula: `(toralExMatrix ^ n) u = (2 + √5)ⁿ • u` for all `n : ℕ`. -/
theorem toralEx_pow_u (n : ℕ) :
    (toralExMatrix ^ n).toEuclideanLin (toralUnstableVec 2) =
      (2 + Real.sqrt 5) ^ n • toralUnstableVec 2 := by
  simpa only [toralExMatrix_def, toralFamilyEigvalPos_two] using
    toralFamily_pow_toEuclideanLin_toralUnstableVec 2 n

/-- Norm-preserving decomposition of unstable iterates of `u`. -/
theorem toralEx_pow_u_decomp (n : ℕ) :
    (toralExMatrix ^ n).toEuclideanLin (toralUnstableVec 2) =
      (toralExMatrix ^ n).toEuclideanLin (intVec toralV1) +
        (1 / Real.sqrt 5) • (toralExMatrix ^ n).toEuclideanLin (intVec (toralV2 2)) := by
  rw [toralUnstableVec_def, toralV3_def, show ((2 : ℤ) : ℝ) ^ 2 + 1 = 5 by norm_num,
    map_add, map_smul]

/-- Stable iterate formula: `(toralExMatrix ^ n) w = (2 - √5)ⁿ • w` for all `n : ℕ`. -/
theorem toralEx_pow_w (n : ℕ) :
    (toralExMatrix ^ n).toEuclideanLin (toralStableVec 2) =
      (2 - Real.sqrt 5) ^ n • toralStableVec 2 := by
  simpa only [toralExMatrix_def, toralFamilyEigvalNeg_two] using
    toralFamily_pow_toEuclideanLin_toralStableVec 2 n

/-- Norm-preserving decomposition of stable iterates of `w`. -/
theorem toralEx_pow_w_decomp (n : ℕ) :
    (toralExMatrix ^ n).toEuclideanLin (toralStableVec 2) =
      (toralExMatrix ^ n).toEuclideanLin (intVec toralV1) -
        (1 / Real.sqrt 5) • (toralExMatrix ^ n).toEuclideanLin (intVec (toralV2 2)) := by
  rw [toralStableVec_def, toralV3_def, show ((2 : ℤ) : ℝ) ^ 2 + 1 = 5 by norm_num,
    map_sub, map_smul]

/-- Torus lift of `UnitAddTorus.matrixAutomorphism toralExGL` iterates to integer powers. -/
theorem toralExAutomorphism_iterate_coe (n : ℕ) (v : Fin 2 → ℝ) :
    (UnitAddTorus.matrixAutomorphism toralExGL)^[n] (fun j ↦ (v j : UnitAddCircle)) =
      fun i ↦
        ((((toralFamilyIntMatrix 2 ^ n).map (Int.castRingHom ℝ)) *ᵥ v) i : UnitAddCircle) := by
  rw [UnitAddTorus.matrixAutomorphism_iterate, toralExGL_def, toralFamilyGL_val,
    UnitAddTorus.matrixEndomorphism_coe]

/-- Torus lift of `UnitAddTorus.matrixAutomorphism toralExGL` iterates to `toralExMatrix ^ n`. -/
theorem toralExAutomorphism_iterate_toEuclideanLin (n : ℕ) (v : Fin 2 → ℝ) :
    (UnitAddTorus.matrixAutomorphism toralExGL)^[n] (fun j ↦ (v j : UnitAddCircle)) =
      fun i ↦ (((toralExMatrix ^ n).toEuclideanLin (WithLp.toLp 2 v)) i : UnitAddCircle) :=
  toralFamilyAutomorphism_iterate_coe 2 n v

/-- Counterexample for Section 5, line 927: for every `n ≥ 1`,
`(toralExMatrix ^ n) u ≠ (1 + √5)ⁿ u`, refuting the displayed misprint `(1 + √5)ⁿ u` (intended
`(2 + √5)ⁿ u`). -/
theorem toralEx_pow_u_ne_one_add_sqrt_five {n : ℕ} (hn : 0 < n) :
    (toralExMatrix ^ n).toEuclideanLin (toralUnstableVec 2) ≠
      (1 + Real.sqrt 5) ^ n • toralUnstableVec 2 := by
  rw [toralEx_pow_u]; intro h
  have hsub : ((2 + Real.sqrt 5) ^ n - (1 + Real.sqrt 5) ^ n) • toralUnstableVec 2 = 0 := by
    rw [sub_smul, h, sub_self]
  have hcoeff := (smul_eq_zero.mp hsub).resolve_right (toralUnstableVec_ne_zero 2)
  have hpow : (1 + Real.sqrt 5) ^ n < (2 + Real.sqrt 5) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by positivity) hn.ne'
  linarith

/-- Explicit 10th power of `toralFamilyIntMatrix 2`: `[[1346269, 832040], [832040, 514229]]`. -/
theorem toralExIntMatrix_pow_ten :
    (toralFamilyIntMatrix 2) ^ 10 = Matrix.of ![![1346269, 832040], ![832040, 514229]] := by
  decide

/-- Explicit 10th power of `toralExMatrix`: `[[1346269, 832040], [832040, 514229]]`. -/
theorem toralExMatrix_pow_ten :
    toralExMatrix ^ 10 = Matrix.of ![![1346269, 832040], ![832040, 514229]] := by
  rw [toralExMatrix_def, ← toralFamilyIntMatrix_pow_map 2 10, toralExIntMatrix_pow_ten]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma toralEx_pow_ten_eval (a b : ℤ) :
    (toralExMatrix ^ 10).toEuclideanLin (intVec ![a, b]) =
      intVec ![1346269 * a + 832040 * b, 832040 * a + 514229 * b] := by
  rw [toralExMatrix_pow_ten, intVec_fin2_eq', intVec_fin2_eq']
  ext i
  fin_cases i <;>
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]

/-- Explicit image `(toralExMatrix ^ 10) v₁ = ⟨514229, 317811⟩`. -/
theorem toralEx_pow_ten_v1 :
    (toralExMatrix ^ 10).toEuclideanLin (intVec toralV1) = intVec ![514229, 317811] := by
  rw [toralV1_def, toralEx_pow_ten_eval]; congr 1

/-- Explicit image `(toralExMatrix ^ 10) v₂ = ⟨1149851, 710647⟩`. -/
theorem toralEx_pow_ten_v2 :
    (toralExMatrix ^ 10).toEuclideanLin (intVec (toralV2 2)) = intVec ![1149851, 710647] := by
  rw [toralV2_two, toralEx_pow_ten_eval]; congr 1

/-- Exact 10th-power unstable evaluation `(2 + √5)¹⁰ u`. -/
theorem toralEx_eigvalPos_pow_ten_smul_u :
    (2 + Real.sqrt 5) ^ 10 • toralUnstableVec 2 =
      WithLp.toLp 2 ![514229 + 1149851 / Real.sqrt 5, 317811 + 710647 / Real.sqrt 5] := by
  rw [← toralEx_pow_u, toralEx_pow_u_decomp, toralEx_pow_ten_v1, toralEx_pow_ten_v2]
  ext i; revert i; rw [Fin.forall_fin_two]
  simp only [one_div, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
  exact ⟨by ring, by ring⟩

/-- Exact 10th-power image `(toralExMatrix ^ 10) u`. -/
theorem toralEx_pow_ten_u :
    (toralExMatrix ^ 10).toEuclideanLin (toralUnstableVec 2) =
      WithLp.toLp 2 ![514229 + 1149851 / Real.sqrt 5, 317811 + 710647 / Real.sqrt 5] :=
  (toralEx_pow_u 10).trans toralEx_eigvalPos_pow_ten_smul_u

/-- Exact 10th-power stable evaluation `(2 - √5)¹⁰ w`. -/
theorem toralEx_eigvalNeg_pow_ten_smul_w :
    (2 - Real.sqrt 5) ^ 10 • toralStableVec 2 =
      WithLp.toLp 2 ![514229 - 1149851 / Real.sqrt 5, 317811 - 710647 / Real.sqrt 5] := by
  rw [← toralEx_pow_w, toralEx_pow_w_decomp, toralEx_pow_ten_v1, toralEx_pow_ten_v2]
  ext i; revert i; rw [Fin.forall_fin_two]
  simp only [one_div, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
  exact ⟨by ring, by ring⟩

/-- Exact 10th-power image `(toralExMatrix ^ 10) w`. -/
theorem toralEx_pow_ten_w :
    (toralExMatrix ^ 10).toEuclideanLin (toralStableVec 2) =
      WithLp.toLp 2 ![514229 - 1149851 / Real.sqrt 5, 317811 - 710647 / Real.sqrt 5] :=
  (toralEx_pow_w 10).trans toralEx_eigvalNeg_pow_ten_smul_w

end Papers.arxiv_2106_12019

end
