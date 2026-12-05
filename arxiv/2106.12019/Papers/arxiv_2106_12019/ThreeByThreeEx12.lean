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
import Mathlib.NumberTheory.Real.Irrational

/-!
# Length-Preserving Directions: The 3 × 3 Case, Examples 1 and 2

Formalization of the Section 4 introduction, the general `3 × 3` quadratic-form cone and
ellipsoid-sphere intersection characterization, Example 1 (``, no integer solution
lines despite infinitely many real norm-preserving lines), Example 2 (a dense set of integer
solution lines in the degenerate solution plane `x + y + z = 0`, together with a non-integer real
norm-preserving line and the containment and tangency of the ellipsoid `{v | ‖A v‖² = 1}` inside
the closed unit ball), and a counterexample to the Section 4 prose misprint (`‖B v‖² = 1` in place
of `‖A v‖² = 1`) from Juan Tolosa, *"Length-Preserving Directions and Some Diophantine Equations"*
(`arXiv:2106.12019v1`, Section 4, lines 484–679).

## Main declarations

- `Papers.arxiv_2106_12019.hasNormPreservingLine_iff_ellipsoid_inter_sphere_nonempty`,
  `Papers.arxiv_2106_12019.isNormPreservingVector_of_mem_ellipsoid_inter_sphere`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_fin3_iff_gramEigenvalues_straddle_one`:
  equivalence between having a norm-preserving line and nonempty intersection of `{v | ‖A v‖² = 1}`
  with the unit sphere, together with the `3 × 3` eigenvalue straddling criterion.
- `Papers.arxiv_2106_12019.quadFormFin3`,
  `Papers.arxiv_2106_12019.isNormPreservingVector_fin3_iff_quadFormFin3`: explicit coordinate
  form of `⟪v, (Aᵀ * A - 1) v⟫_ℝ` in `ℝ³`.
- `Papers.arxiv_2106_12019.sec4MisprintMatrix`,
  `Papers.arxiv_2106_12019.sec4MisprintVec`,
  `Papers.arxiv_2106_12019.gram_norm_sq_ne_one_of_norm_preserving_sphere`: counterexample showing
  that `‖(Aᵀ * A) v‖² = 1` does not intersect the norm-preserving cone on the unit sphere for
  `A = diag(1/2, 2, 2)`.
- `Papers.arxiv_2106_12019.ex1Matrix`, `Papers.arxiv_2106_12019.ex1_cone_iff`,
  `Papers.arxiv_2106_12019.ex1_cone_eq_pm_sqrt_iff`,
  `Papers.arxiv_2106_12019.ex1_intVec_iff_discriminant_sq`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_ex1`,
  `Papers.arxiv_2106_12019.infinite_isNormPreservingLine_ex1`,
  `Papers.arxiv_2106_12019.no_nontrivial_sol_theo2`,
  `Papers.arxiv_2106_12019.not_hasIntegerNormPreservingLine_ex1`,
  `Papers.arxiv_2106_12019.ex1Matrix_rat_entries`,
  `Papers.arxiv_2106_12019.ex1_all_normPreservingLines_not_integer`: Example 1 and Theorem 2.
- `Papers.arxiv_2106_12019.ex2Matrix`,
  `Papers.arxiv_2106_12019.inner_gram_sub_one_ex2Matrix`,
  `Papers.arxiv_2106_12019.ex2_cone_iff`,
  `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_ex2_iff`,
  `Papers.arxiv_2106_12019.infinite_isIntegerNormPreservingLine_ex2`,
  `Papers.arxiv_2106_12019.closure_isIntegerNormPreservingLine_ex2`,
  `Papers.arxiv_2106_12019.dense_sphere_isIntegerNormPreservingLine_ex2`,
  `Papers.arxiv_2106_12019.ex2_ellipsoid_subset_closedBall`,
  `Papers.arxiv_2106_12019.ex2_ellipsoid_subset_closedBall_set`,
  `Papers.arxiv_2106_12019.ex2_ellipsoid_inter_sphere_eq`,
  `Papers.arxiv_2106_12019.ex2Matrix_int_entries`,
  `Papers.arxiv_2106_12019.ex2_nonInt_isNormPreservingLine`,
  `Papers.arxiv_2106_12019.ex2_nonInt_not_isIntegerNormPreservingLine`,
  `Papers.arxiv_2106_12019.exists_normPreservingLine_not_integer_ex2`: Example 2, integer basis
  classification, topological density in the solution plane and spheres, ellipsoid containment in
  the closed unit ball with exact sphere tangency along `x + y + z = 0`, and existence of
  non-integer real norm-preserving lines for integer/rational `3 × 3` matrices.

## Source correspondence

Anchored to `LenghPreservDirsTolosa.tex` (`arXiv:2106.12019v1`):

- Section 4 (lines 490–507, Eq. ``): `quadFormFin3`,
  `isNormPreservingVector_fin3_iff_quadFormFin3`.
- Section 4 (lines 509–531, Eq. ``):
  `hasNormPreservingLine_iff_ellipsoid_inter_sphere_nonempty`,
  `isNormPreservingVector_of_mem_ellipsoid_inter_sphere`,
  `hasNormPreservingLine_fin3_iff_gramEigenvalues_straddle_one`.
- Section 4 (lines 556–561): `ex1Matrix_rat_entries`,
  `ex1_all_normPreservingLines_not_integer`, `ex2Matrix_int_entries`,
  `ex2_nonInt_isNormPreservingLine`, `ex2_nonInt_not_isIntegerNormPreservingLine`,
  `exists_normPreservingLine_not_integer_ex2`.
- Section 4.1 (lines 564–603, Eqs. ``, ``): `ex1Matrix`,
  `ex1Matrix_transpose_mul_self`, `ex1Matrix_transpose_mul_self_eq_sq`, `ex1_cone_iff`,
  `ex1_cone_eq_pm_sqrt_iff`, `ex1_intVec_iff_discriminant_sq`, `hasNormPreservingLine_ex1`,
  `infinite_isNormPreservingLine_ex1`.
- Section 4.1, Theorem 2 (lines 604–626, ``, Eq. ``):
  `no_nontrivial_sol_theo2`, `not_hasIntegerNormPreservingLine_ex1`.
- Section 4.2 (lines 629–668, Eqs. ``, ``): `ex2Matrix`,
  `ex2Matrix_transpose_mul_self`, `ex2Matrix_transpose_mul_self_eq_sq`,
  `inner_gram_sub_one_ex2Matrix`, `ex2_cone_iff`, `isIntegerNormPreservingLine_ex2_iff`,
  `infinite_isIntegerNormPreservingLine_ex2`, `closure_isIntegerNormPreservingLine_ex2`,
  `dense_sphere_isIntegerNormPreservingLine_ex2`, `ex2_ellipsoid_subset_closedBall`,
  `ex2_ellipsoid_subset_closedBall_set`, `ex2_ellipsoid_inter_sphere_eq`.

## Formalization notes

- Section 4 (lines 518–525 of `arXiv:2106.12019v1`): the prose states that
  `λ₁ ≤ 1 ≤ λ₃` guarantees a nonempty intersection of `‖B v‖² = 1` (where `B = Aᵀ * A`) with
  the unit sphere `‖v‖² = 1`, and that the cone `(v, (B - I) v) = 0` passes through this
  intersection. Surrounding text (lines 492 and 528) confirms that the intended ellipsoid is
  `‖A v‖² = 1`. The counterexample `Papers.arxiv_2106_12019.sec4MisprintMatrix`
  (`diag(1/2, 2, 2)`) satisfies `Papers.arxiv_2106_12019.HasNormPreservingLine`, yet for every
  `v` on the unit sphere satisfying `‖A v‖ = ‖v‖`, one has `‖(Aᵀ * A) v‖² = 13 / 4 ≠ 1`
  (`Papers.arxiv_2106_12019.gram_norm_sq_ne_one_of_norm_preserving_sphere`, witnessed explicitly
  by `Papers.arxiv_2106_12019.sec4MisprintVec`).
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

/-! ### General ellipsoid-sphere characterization -/

/-- A matrix `A` has a norm-preserving line iff the ellipsoid `{v | ‖A v‖² = 1}` has nonempty
intersection with the unit sphere `Metric.sphere 0 1`. -/
theorem hasNormPreservingLine_iff_ellipsoid_inter_sphere_nonempty {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingLine A ↔
      ({v : EuclideanSpace ℝ (Fin n) | ‖A.toEuclideanLin v‖ ^ 2 = 1} ∩
        Metric.sphere 0 1).Nonempty := by
  rw [hasNormPreservingLine_iff_hasNormPreservingVector, hasNormPreservingVector_iff]
  constructor
  · rintro ⟨v, hv⟩
    rw [isNormPreservingVector_iff] at hv
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.1
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg v)), hv.2, inv_mul_cancel₀ hvnorm, one_pow]
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hvnorm]
  · rintro ⟨v, hvA, hvS⟩
    change ‖A.toEuclideanLin v‖ ^ 2 = 1 at hvA
    have hvnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvS
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hvnorm
      exact zero_ne_one hvnorm
    have hAnorm : ‖A.toEuclideanLin v‖ = 1 := by
      have hsq : ‖A.toEuclideanLin v‖ ^ 2 = 1 ^ 2 := by
        simpa only [one_pow] using hvA
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    exact ⟨v, (isNormPreservingVector_iff A v).mpr ⟨hv0, hAnorm.trans hvnorm.symm⟩⟩

/-- Every point in the intersection `{v | ‖A v‖² = 1} ∩ Metric.sphere 0 1` is a norm-preserving
vector lying on the Gram cone `⟪v, (Aᵀ * A - 1) v⟫_ℝ = 0`. -/
theorem isNormPreservingVector_of_mem_ellipsoid_inter_sphere {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ {v : EuclideanSpace ℝ (Fin n) | ‖A.toEuclideanLin v‖ ^ 2 = 1} ∩
      Metric.sphere 0 1) :
    IsNormPreservingVector A v ∧ ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = 0 := by
  have hvnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv.2
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvnorm
    exact zero_ne_one hvnorm
  have hAnorm : ‖A.toEuclideanLin v‖ = ‖v‖ := by
    have hsq : ‖A.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hv.1, hvnorm, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnp : IsNormPreservingVector A v := (isNormPreservingVector_iff A v).mpr ⟨hv0, hAnorm⟩
  exact ⟨hnp, ((isNormPreservingVector_iff_inner_gram A v).mp hnp).2⟩

/-- In dimension `3`, `A` has a norm-preserving line iff the smallest and largest eigenvalues of
`Aᵀ * A` straddle `1`. -/
theorem hasNormPreservingLine_fin3_iff_gramEigenvalues_straddle_one
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasNormPreservingLine A ↔ gramEigenvalues A 2 ≤ 1 ∧ 1 ≤ gramEigenvalues A 0 := by
  simpa using hasNormPreservingLine_iff_gramEigenvalues_straddle_one A

/-! ### Section 4: Quadratic form on `ℝ³` and cone characterization -/

/-- The Gram cone quadratic form `⟪v, (Aᵀ * A - 1) v⟫_ℝ` at `v = ⟨x, y, z⟩` in `ℝ³`. -/
@[expose] noncomputable def quadFormFin3 (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) : ℝ :=
  ⟪WithLp.toLp 2 ![x, y, z], (Aᵀ * A - 1).toEuclideanLin (WithLp.toLp 2 ![x, y, z])⟫_ℝ

theorem quadFormFin3_def (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) :
    quadFormFin3 A x y z =
      ⟪WithLp.toLp 2 ![x, y, z],
        (Aᵀ * A - 1).toEuclideanLin (WithLp.toLp 2 ![x, y, z])⟫_ℝ :=
  rfl

private lemma toLp2_fin3_smul (c x y z : ℝ) :
    WithLp.toLp 2 ![c * x, c * y, c * z] = c • WithLp.toLp 2 ![x, y, z] := by
  ext i
  fin_cases i <;> simp

private lemma toLp2_fin3_neg (x y z : ℝ) :
    WithLp.toLp 2 ![-x, -y, -z] = -WithLp.toLp 2 ![x, y, z] := by
  ext i
  fin_cases i <;> simp

private lemma toLp2_fin3_zero :
    WithLp.toLp 2 ![(0 : ℝ), 0, 0] = 0 := by
  ext i
  fin_cases i <;> simp

private lemma toLp2_fin3_coords (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![v 0, v 1, v 2] = v := by
  ext i
  fin_cases i <;> simp

private lemma toLp2_fin3_eq_zero_iff (x y z : ℝ) :
    WithLp.toLp 2 ![x, y, z] = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have h0 : (WithLp.toLp 2 ![x, y, z]) 0 = 0 := congrArg (fun v ↦ v 0) h
    have h1 : (WithLp.toLp 2 ![x, y, z]) 1 = 0 := congrArg (fun v ↦ v 1) h
    have h2 : (WithLp.toLp 2 ![x, y, z]) 2 = 0 := congrArg (fun v ↦ v 2) h
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact toLp2_fin3_zero

private lemma intVec_fin3_eq (x y z : ℤ) :
    intVec ![x, y, z] = WithLp.toLp 2 ![(x : ℝ), (y : ℝ), (z : ℝ)] := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem quadFormFin3_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : quadFormFin3 A 0 0 0 = 0 := by
  rw [quadFormFin3_def, toLp2_fin3_zero, map_zero, inner_zero_left]

@[simp, grind =]
theorem quadFormFin3_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) :
    quadFormFin3 A (-x) (-y) (-z) = quadFormFin3 A x y z := by
  rw [quadFormFin3_def, quadFormFin3_def, toLp2_fin3_neg, map_neg, inner_neg_left,
    inner_neg_right, neg_neg]

@[simp, grind =]
theorem quadFormFin3_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c x y z : ℝ) :
    quadFormFin3 A (c * x) (c * y) (c * z) = c ^ 2 * quadFormFin3 A x y z := by
  rw [quadFormFin3_def, quadFormFin3_def, toLp2_fin3_smul, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]
  ring

@[simp, grind =]
theorem quadFormFin3_one (x y z : ℝ) : quadFormFin3 1 x y z = 0 := by
  rw [quadFormFin3_def, Matrix.transpose_one, one_mul, sub_self, map_zero, LinearMap.zero_apply,
    inner_zero_right]

/-- `quadFormFin3 A x y z` equals `‖A ⟨x, y, z⟩‖² - (x² + y² + z²)`. -/
theorem quadFormFin3_eq_norm_sq_sub (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ) :
    quadFormFin3 A x y z =
      ‖A.toEuclideanLin (WithLp.toLp 2 ![x, y, z])‖ ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [quadFormFin3_def, map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, ← norm_sq_toEuclideanLin_eq_inner_gram]
  have hnorm : ‖WithLp.toLp 2 ![x, y, z]‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hnorm]

/-- Evaluation of `quadFormFin3` on the coordinates of any `v : EuclideanSpace ℝ (Fin 3)`. -/
theorem quadFormFin3_coords (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    quadFormFin3 A (v 0) (v 1) (v 2) = ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ := by
  rw [quadFormFin3_def, toLp2_fin3_coords]

/-- A vector `⟨x, y, z⟩` in `ℝ³` is norm-preserving for `A` iff it is nonzero and satisfies
`quadFormFin3 A x y z = 0`. -/
theorem isNormPreservingVector_fin3_iff_quadFormFin3 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x y z : ℝ) :
    IsNormPreservingVector A (WithLp.toLp 2 ![x, y, z]) ↔
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ quadFormFin3 A x y z = 0 := by
  rw [isNormPreservingVector_iff_inner_gram, ← quadFormFin3_def]
  refine and_congr_left fun _ ↦ ?_
  rw [ne_eq, toLp2_fin3_eq_zero_iff]
  tauto

/-! ### Section 4 counterexample: `‖B v‖² = 1` vs `‖A v‖² = 1` -/

/-- Diagonal matrix `diag(1/2, 2, 2)` illustrating that the cone `(v, (B - I) v) = 0` need not
pass through `{v | ‖B v‖² = 1} ∩ Metric.sphere 0 1` where `B = Aᵀ * A`. -/
@[expose] noncomputable def sec4MisprintMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 / 2 : ℝ), 2, 2]

theorem sec4MisprintMatrix_def :
    sec4MisprintMatrix = Matrix.diagonal ![(1 / 2 : ℝ), 2, 2] := rfl

/-- Explicit point `⟨2 / √5, 1 / √5, 0⟩` on the intersection of the unit sphere and the
norm-preserving cone of `sec4MisprintMatrix`. -/
@[expose] noncomputable def sec4MisprintVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0]

theorem sec4MisprintVec_def :
    sec4MisprintVec = WithLp.toLp 2 ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0] := rfl

private lemma sec4MisprintMatrix_toEuclideanLin_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖sec4MisprintMatrix.toEuclideanLin v‖ ^ 2 =
      (1 / 4 : ℝ) * v 0 ^ 2 + 4 * v 1 ^ 2 + 4 * v 2 ^ 2 := by
  have hmul : sec4MisprintMatrix.toEuclideanLin v =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, 2 * v 1, 2 * v 2] := by
    ext i
    fin_cases i <;>
      simp [sec4MisprintMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hmul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sec4MisprintMatrix_gram_toEuclideanLin_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(sec4MisprintMatrixᵀ * sec4MisprintMatrix).toEuclideanLin v‖ ^ 2 =
      (1 / 16 : ℝ) * v 0 ^ 2 + 16 * v 1 ^ 2 + 16 * v 2 ^ 2 := by
  have hB : sec4MisprintMatrixᵀ * sec4MisprintMatrix = Matrix.diagonal ![(1 / 4 : ℝ), 4, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sec4MisprintMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmul : (sec4MisprintMatrixᵀ * sec4MisprintMatrix).toEuclideanLin v =
      WithLp.toLp 2 ![(1 / 4 : ℝ) * v 0, 4 * v 1, 4 * v 2] := by
    ext i
    fin_cases i <;>
      simp [hB, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hmul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `sec4MisprintVec` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem sec4MisprintVec_mem_sphere :
    sec4MisprintVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖sec4MisprintVec‖ ^ 2 = 1 ^ 2 := by
    rw [sec4MisprintVec_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [h5]
    rw [h5]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `sec4MisprintVec` is a norm-preserving vector for `sec4MisprintMatrix`. -/
theorem sec4MisprintVec_isNormPreserving :
    IsNormPreservingVector sec4MisprintMatrix sec4MisprintVec := by
  have hvnorm : ‖sec4MisprintVec‖ = 1 := mem_sphere_zero_iff_norm.mp sec4MisprintVec_mem_sphere
  have hv0 : sec4MisprintVec ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvnorm
    exact zero_ne_one hvnorm
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr ⟨hv0, ?_⟩
  rw [sec4MisprintMatrix_toEuclideanLin_norm_sq, hvnorm, sec4MisprintVec_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [h5]
  rw [h5]
  ring

/-- `sec4MisprintMatrix` admits norm-preserving lines. -/
theorem hasNormPreservingLine_sec4MisprintMatrix :
    HasNormPreservingLine sec4MisprintMatrix :=
  (hasNormPreservingLine_iff_hasNormPreservingVector _).mpr
    ((hasNormPreservingVector_iff _).mpr ⟨sec4MisprintVec, sec4MisprintVec_isNormPreserving⟩)

/-- Every unit-sphere vector on the norm-preserving cone of `sec4MisprintMatrix` satisfies
`‖(Aᵀ * A) v‖² = 13 / 4 ≠ 1`, disproving the Section 4 prose claim for `‖B v‖² = 1`. -/
theorem gram_norm_sq_eq_of_norm_preserving_sphere (v : EuclideanSpace ℝ (Fin 3))
    (hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv_norm : ‖sec4MisprintMatrix.toEuclideanLin v‖ = ‖v‖) :
    ‖(sec4MisprintMatrixᵀ * sec4MisprintMatrix).toEuclideanLin v‖ ^ 2 = 13 / 4 := by
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv1, one_pow]
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using hsq
  have hA : (1 / 4 : ℝ) * v 0 ^ 2 + 4 * v 1 ^ 2 + 4 * v 2 ^ 2 = 1 := by
    rw [← sec4MisprintMatrix_toEuclideanLin_norm_sq, hv_norm, hv1, one_pow]
  rw [sec4MisprintMatrix_gram_toEuclideanLin_norm_sq]
  linarith

/-- No unit-sphere norm-preserving vector of `sec4MisprintMatrix` lies on `‖(Aᵀ * A) v‖² = 1`. -/
theorem gram_norm_sq_ne_one_of_norm_preserving_sphere (v : EuclideanSpace ℝ (Fin 3))
    (hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv_norm : ‖sec4MisprintMatrix.toEuclideanLin v‖ = ‖v‖) :
    ‖(sec4MisprintMatrixᵀ * sec4MisprintMatrix).toEuclideanLin v‖ ^ 2 ≠ 1 := by
  rw [gram_norm_sq_eq_of_norm_preserving_sphere v hv_sph hv_norm]
  norm_num

/-- On `sec4MisprintVec`, `‖(Aᵀ * A) v‖² = 13 / 4`. -/
theorem sec4MisprintVec_gram_norm_sq :
    ‖(sec4MisprintMatrixᵀ * sec4MisprintMatrix).toEuclideanLin sec4MisprintVec‖ ^ 2 = 13 / 4 :=
  gram_norm_sq_eq_of_norm_preserving_sphere sec4MisprintVec sec4MisprintVec_mem_sphere
    ((isNormPreservingVector_iff _ _).mp sec4MisprintVec_isNormPreserving).2

/-! ### Section 4.1 — Example 1 (no integer solution lines, Theorem 2) -/

/-- The symmetric `3 × 3` matrix from Section 4.1 (Example 1). -/
@[expose] noncomputable def ex1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1 / 2], ![1, 1 / 2, 1], ![1 / 2, 1, 1]]

theorem ex1Matrix_def :
    ex1Matrix = Matrix.of ![![1, 1, 1 / 2], ![1, 1 / 2, 1], ![1 / 2, 1, 1]] := rfl

/-- `ex1Matrix` is symmetric. -/
theorem ex1Matrix_transpose : ex1Matrixᵀ = ex1Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex1Matrix_def]

/-- Entrywise formula for `ex1Matrixᵀ * ex1Matrix`. -/
theorem ex1Matrix_transpose_mul_self :
    ex1Matrixᵀ * ex1Matrix = Matrix.of ![![9 / 4, 2, 2], ![2, 9 / 4, 2], ![2, 2, 9 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Since `ex1Matrix` is symmetric, `ex1Matrixᵀ * ex1Matrix = ex1Matrix ^ 2`. -/
theorem ex1Matrix_transpose_mul_self_eq_sq :
    ex1Matrixᵀ * ex1Matrix = ex1Matrix ^ 2 := by
  rw [sq, ex1Matrix_transpose]

/-- Explicit polynomial expansion of `quadFormFin3 ex1Matrix x y z`. -/
theorem quadFormFin3_ex1Matrix (x y z : ℝ) :
    quadFormFin3 ex1Matrix x y z =
      (5 / 4) * x ^ 2 + 4 * x * y + 4 * x * z + (5 / 4) * y ^ 2 + 4 * y * z + (5 / 4) * z ^ 2 := by
  have hB1 : ex1Matrixᵀ * ex1Matrix - 1 =
      Matrix.of ![![5 / 4, 2, 2], ![2, 5 / 4, 2], ![2, 2, 5 / 4]] := by
    rw [ex1Matrix_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [quadFormFin3_def, hB1, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, RCLike.inner_apply',
    conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma inner_gram_sub_one_eq_norm_sq_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, norm_sq_toEuclideanLin_eq_inner_gram]

/-- The norm-preservation cone equation for `ex1Matrix`. -/
theorem ex1_cone_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ex1Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      (5 / 4) * v 0 ^ 2 + 4 * v 0 * v 1 + 4 * v 0 * v 2 +
        (5 / 4) * v 1 ^ 2 + 4 * v 1 * v 2 + (5 / 4) * v 2 ^ 2 = 0 := by
  have hnorm : ‖ex1Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      ‖ex1Matrix.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    ⟨fun h ↦ congrArg (· ^ 2) h, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  rw [hnorm, ← sub_eq_zero, ← inner_gram_sub_one_eq_norm_sq_sub, ← quadFormFin3_coords,
    quadFormFin3_ex1Matrix]

/-- Explicit radical solution of `quadFormFin3 ex1Matrix x y z = 0` for `z` in terms of `x` and
`y`. -/
theorem ex1_cone_eq_pm_sqrt_iff (x y z : ℝ) :
    quadFormFin3 ex1Matrix x y z = 0 ↔
      z = -(8 / 5) * (x + y) + Real.sqrt (39 * x ^ 2 + 48 * x * y + 39 * y ^ 2) / 5 ∨
        z = -(8 / 5) * (x + y) - Real.sqrt (39 * x ^ 2 + 48 * x * y + 39 * y ^ 2) / 5 := by
  rw [quadFormFin3_ex1Matrix]
  have hdisc_nonneg : 0 ≤ 39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have hsq_sqrt :
      Real.sqrt (39 * x ^ 2 + 48 * x * y + 39 * y ^ 2) ^ 2 =
        39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 :=
    Real.sq_sqrt hdisc_nonneg
  have hquad :
      (5 / 4) * x ^ 2 + 4 * x * y + 4 * x * z + (5 / 4) * y ^ 2 + 4 * y * z +
          (5 / 4) * z ^ 2 = 0 ↔
        (5 * z + 8 * (x + y)) ^ 2 =
          Real.sqrt (39 * x ^ 2 + 48 * x * y + 39 * y ^ 2) ^ 2 := by
    rw [hsq_sqrt]
    constructor <;> intro h <;> linarith
  rw [hquad, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- An integer vector `⟨x, y, z⟩` is norm-preserving for `ex1Matrix` iff it is nonzero and
`(5 * z + 8 * (x + y)) ^ 2 = 39 * x ^ 2 + 48 * x * y + 39 * y ^ 2`. -/
theorem ex1_intVec_iff_discriminant_sq (x y z : ℤ) :
    IsNormPreservingVector ex1Matrix (intVec ![x, y, z]) ↔
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 * z + 8 * (x + y)) ^ 2 = 39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 := by
  rw [intVec_fin3_eq, isNormPreservingVector_fin3_iff_quadFormFin3, quadFormFin3_ex1Matrix]
  simp only [Int.cast_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  have hreal :
      (5 / 4 : ℝ) * (x : ℝ) ^ 2 + 4 * x * y + 4 * x * z +
          (5 / 4) * y ^ 2 + 4 * y * z + (5 / 4) * z ^ 2 = 0 ↔
        ((5 * z + 8 * (x + y)) ^ 2 : ℝ) = (39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hreal]
  exact_mod_cast Iff.rfl

private noncomputable def ex1RealSolution (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, t, (-8 * (1 + t) + Real.sqrt (39 + 48 * t + 39 * t ^ 2)) / 5]

private lemma ex1RealSolution_isNormPreserving (t : ℝ) :
    IsNormPreservingVector ex1Matrix (ex1RealSolution t) := by
  rw [ex1RealSolution, isNormPreservingVector_fin3_iff_quadFormFin3, quadFormFin3_ex1Matrix]
  refine ⟨Or.inl one_ne_zero, ?_⟩
  have hdisc_nonneg : 0 ≤ 39 + 48 * t + 39 * t ^ 2 := by
    nlinarith [sq_nonneg (t + 1), sq_nonneg t]
  have hsq : Real.sqrt (39 + 48 * t + 39 * t ^ 2) ^ 2 = 39 + 48 * t + 39 * t ^ 2 :=
    Real.sq_sqrt hdisc_nonneg
  linear_combination (1 / 20 : ℝ) * hsq

/-- `ex1Matrix` admits at least one real norm-preserving line. -/
theorem hasNormPreservingLine_ex1 : HasNormPreservingLine ex1Matrix :=
  (hasNormPreservingLine_iff_hasNormPreservingVector _).mpr
    ((hasNormPreservingVector_iff _).mpr ⟨ex1RealSolution 0, ex1RealSolution_isNormPreserving 0⟩)

/-- `ex1Matrix` has infinitely many real norm-preserving lines. -/
theorem infinite_isNormPreservingLine_ex1 :
    Set.Infinite {L | IsNormPreservingLine ex1Matrix L} := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ ↦ ℝ ∙ ex1RealSolution t) ?_ ?_
  · intro t₁ t₂ heq
    dsimp only at heq
    have hmem : ex1RealSolution t₁ ∈ ℝ ∙ ex1RealSolution t₂ := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : (c • ex1RealSolution t₂) 0 = (ex1RealSolution t₁) 0 := congrArg (fun v ↦ v 0) hc
    have h1 : (c • ex1RealSolution t₂) 1 = (ex1RealSolution t₁) 1 := congrArg (fun v ↦ v 1) hc
    simp only [ex1RealSolution, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0, one_mul] at h1
    exact h1.symm
  · intro t
    exact (isNormPreservingLine_span_singleton_iff ex1Matrix _).mpr
      (ex1RealSolution_isNormPreserving t)

private lemma sq_emod_four (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  have hu : u % 2 = 0 ∨ u % 2 = 1 := Int.emod_two_eq_zero_or_one u
  rcases hu with h | h
  · left
    have hdiv : u = 2 * (u / 2) := by omega
    rw [hdiv]
    ring_nf
    omega
  · right
    have hdiv : u = 2 * (u / 2) + 1 := by omega
    rw [hdiv]
    ring_nf
    omega

private lemma no_nontrivial_sol_theo2_aux :
    ∀ n : ℕ, ∀ x y u : ℤ, x.natAbs + y.natAbs ≤ n →
      39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 = u ^ 2 → x = 0 ∧ y = 0 ∧ u = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y u hn heq
    by_cases hx2 : x % 2 = 0
    · by_cases hy2 : y % 2 = 0
      · obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
        obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
        by_cases hxy0 : x' = 0 ∧ y' = 0
        · rcases hxy0 with ⟨rfl, rfl⟩
          have hu2 : u ^ 2 = 0 := by linarith
          exact ⟨rfl, rfl, sq_eq_zero_iff.mp hu2⟩
        · have heq_exp : 4 * (39 * x' ^ 2 + 48 * x' * y' + 39 * y' ^ 2) = u ^ 2 := by
            linarith [show 39 * (2 * x') ^ 2 + 48 * (2 * x') * (2 * y') + 39 * (2 * y') ^ 2 =
              4 * (39 * x' ^ 2 + 48 * x' * y' + 39 * y' ^ 2) by ring]
          have hu2_mod : u ^ 2 % 2 = 0 := by omega
          have hu_mod : u % 2 = 0 := by
            by_contra hu1
            obtain ⟨u', rfl⟩ : ∃ u', u = 2 * u' + 1 := ⟨u / 2, by omega⟩
            ring_nf at hu2_mod
            omega
          obtain ⟨u', rfl⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
          have heq' : 39 * x' ^ 2 + 48 * x' * y' + 39 * y' ^ 2 = u' ^ 2 := by
            linarith [show (2 * u') ^ 2 = 4 * u' ^ 2 by ring]
          have hnat : (2 * x').natAbs = 2 * x'.natAbs ∧ (2 * y').natAbs = 2 * y'.natAbs :=
            ⟨by rw [Int.natAbs_mul]; norm_num, by rw [Int.natAbs_mul]; norm_num⟩
          have hlt : x'.natAbs + y'.natAbs < n := by
            have hpos : 0 < x'.natAbs + y'.natAbs := by omega
            omega
          obtain ⟨hx0, hy0, hu0⟩ := ih (x'.natAbs + y'.natAbs) hlt x' y' u' le_rfl heq'
          simp [hx0, hy0, hu0]
      · obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
        obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by omega⟩
        have hmod3 : u ^ 2 % 4 = 3 := by
          have heq' := heq
          ring_nf at heq'
          omega
        rcases sq_emod_four u with h0 | h1 <;> omega
    · obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' + 1 := ⟨x / 2, by omega⟩
      by_cases hy2 : y % 2 = 0
      · obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
        have hmod3 : u ^ 2 % 4 = 3 := by
          have heq' := heq
          ring_nf at heq'
          omega
        rcases sq_emod_four u with h0 | h1 <;> omega
      · obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' + 1 := ⟨y / 2, by omega⟩
        have hmod2 : u ^ 2 % 4 = 2 := by
          have heq' := heq
          ring_nf at heq'
          omega
        rcases sq_emod_four u with h0 | h1 <;> omega

/-- **Theorem 2 (``)**: The Diophantine equation
`39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 = u ^ 2` has no nonzero integer solutions. -/
theorem no_nontrivial_sol_theo2 :
    ∀ x y u : ℤ, 39 * x ^ 2 + 48 * x * y + 39 * y ^ 2 = u ^ 2 → x = 0 ∧ y = 0 ∧ u = 0 :=
  fun x y u heq ↦ no_nontrivial_sol_theo2_aux (x.natAbs + y.natAbs) x y u le_rfl heq

/-- `ex1Matrix` has no integer norm-preserving lines. -/
theorem not_hasIntegerNormPreservingLine_ex1 : ¬ HasIntegerNormPreservingLine ex1Matrix := by
  intro h
  rw [hasIntegerNormPreservingLine_iff_exists_intVec] at h
  obtain ⟨z, hz0, hnorm⟩ := h
  have hz_eq : z = ![z 0, z 1, z 2] := by
    ext i
    fin_cases i <;> rfl
  have hvec : IsNormPreservingVector ex1Matrix (intVec ![z 0, z 1, z 2]) := by
    rw [isNormPreservingVector_iff]
    refine ⟨?_, ?_⟩
    · rw [ne_eq, intVec_eq_zero_iff, ← hz_eq]
      exact hz0
    · rw [← hz_eq]
      exact hnorm
  obtain ⟨hne, hdisc⟩ := (ex1_intVec_iff_discriminant_sq (z 0) (z 1) (z 2)).mp hvec
  obtain ⟨hx0, hy0, hu0⟩ :=
    no_nontrivial_sol_theo2 (z 0) (z 1) (5 * z 2 + 8 * (z 0 + z 1)) hdisc.symm
  have hz2 : z 2 = 0 := by omega
  rcases hne with h | h | h
  · exact h hx0
  · exact h hy0
  · exact h hz2

/-- `ex1Matrix` has rational entries. -/
theorem ex1Matrix_rat_entries (i j : Fin 3) : ∃ q : ℚ, ex1Matrix i j = (q : ℝ) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [ex1Matrix_def]⟩
  · exact ⟨1, by simp [ex1Matrix_def]⟩
  · exact ⟨1 / 2, by simp [ex1Matrix_def]⟩
  · exact ⟨1, by simp [ex1Matrix_def]⟩
  · exact ⟨1 / 2, by simp [ex1Matrix_def]⟩
  · exact ⟨1, by simp [ex1Matrix_def]⟩
  · exact ⟨1 / 2, by simp [ex1Matrix_def]⟩
  · exact ⟨1, by simp [ex1Matrix_def]⟩
  · exact ⟨1, by simp [ex1Matrix_def]⟩

/-- Although `ex1Matrix` has rational entries and infinitely many real norm-preserving lines, none
of them are integer solution lines. -/
theorem ex1_all_normPreservingLines_not_integer :
    ∀ L, IsNormPreservingLine ex1Matrix L → ¬ IsIntegerNormPreservingLine ex1Matrix L :=
  fun L _ hInt ↦ not_hasIntegerNormPreservingLine_ex1
    ((hasIntegerNormPreservingLine_iff ex1Matrix).mpr ⟨L, hInt⟩)

/-! ### Section 4.2 — Example 2 (dense set of integer solution lines) -/

/-- The symmetric `3 × 3` matrix from Section 4.2 (Example 2). -/
@[expose] def ex2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 1]]

theorem ex2Matrix_def :
    ex2Matrix = Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 1]] := rfl

/-- `ex2Matrix` is symmetric. -/
theorem ex2Matrix_transpose : ex2Matrixᵀ = ex2Matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex2Matrix_def]

/-- Entrywise formula for `ex2Matrixᵀ * ex2Matrix`. -/
theorem ex2Matrix_transpose_mul_self :
    ex2Matrixᵀ * ex2Matrix = Matrix.of ![![9, 8, 8], ![8, 9, 8], ![8, 8, 9]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex2Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Since `ex2Matrix` is symmetric, `ex2Matrixᵀ * ex2Matrix = ex2Matrix ^ 2`. -/
theorem ex2Matrix_transpose_mul_self_eq_sq :
    ex2Matrixᵀ * ex2Matrix = ex2Matrix ^ 2 := by
  rw [sq, ex2Matrix_transpose]

/-- The Gram cone quadratic form `⟪v, (ex2Matrixᵀ * ex2Matrix - 1) v⟫_ℝ` equals
`8 * (v 0 + v 1 + v 2) ^ 2`. -/
theorem inner_gram_sub_one_ex2Matrix (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, (ex2Matrixᵀ * ex2Matrix - 1).toEuclideanLin v⟫_ℝ = 8 * (v 0 + v 1 + v 2) ^ 2 := by
  have hB1 : ex2Matrixᵀ * ex2Matrix - 1 =
      Matrix.of ![![8, 8, 8], ![8, 8, 8], ![8, 8, 8]] := by
    rw [ex2Matrix_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hB1, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.inner_apply', conj_trivial,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit formula for `quadFormFin3 ex2Matrix x y z`. -/
theorem quadFormFin3_ex2Matrix (x y z : ℝ) :
    quadFormFin3 ex2Matrix x y z = 8 * (x + y + z) ^ 2 := by
  rw [quadFormFin3_def, inner_gram_sub_one_ex2Matrix]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- For `ex2Matrix`, the norm-preservation cone degenerates to the plane `v 0 + v 1 + v 2 = 0`. -/
theorem ex2_cone_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖ ↔ v 0 + v 1 + v 2 = 0 := by
  have hnorm : ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      ‖ex2Matrix.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    ⟨fun h ↦ congrArg (· ^ 2) h, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  rw [hnorm, ← sub_eq_zero, ← inner_gram_sub_one_eq_norm_sq_sub, inner_gram_sub_one_ex2Matrix]
  constructor
  · intro h
    have hsq : (v 0 + v 1 + v 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h
    rw [h, zero_pow two_ne_zero, mul_zero]

/-- Every integer norm-preserving line of `ex2Matrix` is spanned by an integer combination
`α • ![1, 0, -1] + β • ![0, 1, -1]` with `(α, β) ≠ (0, 0)`, and conversely. -/
theorem isIntegerNormPreservingLine_ex2_iff (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsIntegerNormPreservingLine ex2Matrix L ↔
      ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧
        L = ℝ ∙ intVec (α • ![1, 0, -1] + β • ![0, 1, -1]) := by
  constructor
  · intro hL
    rw [isIntegerNormPreservingLine_iff] at hL
    obtain ⟨hnp, z, hz0, hzL⟩ := hL
    have hL_eq : L = ℝ ∙ intVec z :=
      hnp.eq_span_of_mem hzL (fun h ↦ hz0 (intVec_eq_zero_iff.mp h))
    have hsumR : intVec z 0 + intVec z 1 + intVec z 2 = 0 :=
      (ex2_cone_iff (intVec z)).mp (((isNormPreservingLine_iff _ _).mp hnp).2 _ hzL)
    simp only [intVec_apply] at hsumR
    have hsumZ : z 0 + z 1 + z 2 = 0 := by exact_mod_cast hsumR
    refine ⟨z 0, z 1, ?_, ?_⟩
    · by_contra hab
      rw [not_or, not_not, not_not] at hab
      have hz2 : z 2 = 0 := by omega
      apply hz0
      ext i
      fin_cases i
      · exact hab.1
      · exact hab.2
      · exact hz2
    · have hz_comb : z = z 0 • ![1, 0, -1] + z 1 • ![0, 1, -1] := by
        ext i
        fin_cases i <;> simp
        omega
      rw [hL_eq]
      exact congrArg (fun u ↦ ℝ ∙ intVec u) hz_comb
  · rintro ⟨α, β, hab, rfl⟩
    rw [isIntegerNormPreservingLine_span_intVec_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, Pi.zero_apply] at h0 h1
      rcases hab with hα | hβ
      · exact hα h0
      · exact hβ h1
    · rw [ex2_cone_iff]
      simp only [intVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      ring

/-- `ex2Matrix` admits infinitely many integer norm-preserving lines. -/
theorem infinite_isIntegerNormPreservingLine_ex2 :
    Set.Infinite {L | IsIntegerNormPreservingLine ex2Matrix L} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ℝ ∙ intVec ((1 : ℤ) • ![1, 0, -1] + (n : ℤ) • ![0, 1, -1])) ?_ ?_
  · intro n₁ n₂ heq
    dsimp only at heq
    have hmem : intVec ((1 : ℤ) • ![1, 0, -1] + (n₁ : ℤ) • ![0, 1, -1]) ∈
        ℝ ∙ intVec ((1 : ℤ) • ![1, 0, -1] + (n₂ : ℤ) • ![0, 1, -1]) := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      zero_add, Int.cast_one, Int.cast_natCast] at h0 h1
    have hc1 : c = 1 := by linarith
    rw [hc1, one_mul] at h1
    exact Nat.cast_injective h1.symm
  · intro n
    exact (isIntegerNormPreservingLine_ex2_iff _).mpr ⟨1, n, Or.inl one_ne_zero, rfl⟩

private lemma exists_nonzero_rat_abs_sub_lt (a δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ) - a| < δ := by
  by_cases ha : 0 ≤ a
  · have hlt : max (a - δ) 0 < a + δ := max_lt (by linarith) (by linarith)
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn hlt
    have hq_pos : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hql
    have hq_ne : q ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hql' : a - δ < q := lt_of_le_of_lt (le_max_left _ _) hql
    exact ⟨q, hq_ne, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · push Not at ha
    have hlt : a - δ < min (a + δ) 0 := lt_min (by linarith) (by linarith)
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn hlt
    have hq_neg : (q : ℝ) < 0 := lt_of_lt_of_le hqr (min_le_right _ _)
    have hq_ne : q ≠ 0 := by exact_mod_cast hq_neg.ne
    have hqr' : (q : ℝ) < a + δ := lt_of_lt_of_le hqr (min_le_left _ _)
    exact ⟨q, hq_ne, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma exists_ex2_integerLine_rat_near (v : EuclideanSpace ℝ (Fin 3))
    (hv : v 0 + v 1 + v 2 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, IsIntegerNormPreservingLine ex2Matrix L ∧
      ∃ u ∈ L, u ≠ 0 ∧ dist u v < ε := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨q₀, hq₀_ne, hq₀⟩ := exists_nonzero_rat_abs_sub_lt (v 0) δ hδ
  obtain ⟨q₁, _, hq₁⟩ := exists_nonzero_rat_abs_sub_lt (v 1) δ hδ
  let q : Fin 3 → ℚ := ![q₀, q₁, -q₀ - q₁]
  have hq_ne : q ≠ 0 := by
    intro h
    have h0 : q 0 = 0 := congrFun h 0
    exact hq₀_ne h0
  obtain ⟨k, hk_pos, z, hz_eq, hz_ne⟩ := exists_intVec_eq_smul_ratVec q
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hz_plane : (z 0 : ℝ) + z 1 + z 2 = 0 := by
    have hq_sum : (q 0 : ℝ) + q 1 + q 2 = 0 := by
      simp only [q, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      ring
    have hz0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hz_eq
    have hz1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hz_eq
    have hz2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hz_eq
    simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul, ratVec_apply] at hz0 hz1 hz2
    rw [hz0, hz1, hz2]
    linear_combination (k : ℝ) * hq_sum
  have hL : IsIntegerNormPreservingLine ex2Matrix (ℝ ∙ intVec z) := by
    rw [isIntegerNormPreservingLine_span_intVec_iff]
    refine ⟨hz_ne hq_ne, (ex2_cone_iff _).mpr ?_⟩
    simpa only [intVec_apply] using hz_plane
  refine ⟨ℝ ∙ intVec z, hL, ratVec q, ?_, ?_, ?_⟩
  · refine Submodule.mem_span_singleton.mpr ⟨(k : ℝ)⁻¹, ?_⟩
    rw [hz_eq, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
  · exact fun h ↦ hq_ne (ratVec_eq_zero_iff.mp h)
  · rw [dist_eq_norm]
    have hdiff_sq : ‖ratVec q - v‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, ratVec_apply, q, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h0_sq : ((q₀ : ℝ) - v 0) ^ 2 < δ ^ 2 := by
        simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp hq₀]) (abs_lt.mp hq₀).2
      have h1_sq : ((q₁ : ℝ) - v 1) ^ 2 < δ ^ 2 := by
        simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp hq₁]) (abs_lt.mp hq₁).2
      have h2_abs : |((-q₀ - q₁ : ℚ) : ℝ) - v 2| < 2 * δ := by
        have hv2 : v 2 = -v 0 - v 1 := by linarith
        rw [hv2]
        push_cast
        have htri : |-(q₀ : ℝ) - q₁ - (-v 0 - v 1)| = |((q₀ : ℝ) - v 0) + ((q₁ : ℝ) - v 1)| := by
          rw [← abs_neg]
          congr 1
          ring
        rw [htri]
        linarith [abs_add_le ((q₀ : ℝ) - v 0) ((q₁ : ℝ) - v 1)]
      have h2_sq : (((-q₀ - q₁ : ℚ) : ℝ) - v 2) ^ 2 < (2 * δ) ^ 2 := by
        simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp h2_abs]) (abs_lt.mp h2_abs).2
      have h6 : δ ^ 2 + δ ^ 2 + (2 * δ) ^ 2 < ε ^ 2 := by
        have : δ ^ 2 + δ ^ 2 + (2 * δ) ^ 2 = (6 / 9 : ℝ) * ε ^ 2 := by
          simp only [δ]
          ring
        nlinarith [sq_pos_of_pos hε]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hdiff_sq

/-- The union of all integer norm-preserving lines of `ex2Matrix` is dense in the solution
plane `{v | ‖ex2Matrix v‖ = ‖v‖}`. -/
theorem closure_isIntegerNormPreservingLine_ex2 :
    closure (⋃ L ∈ {L | IsIntegerNormPreservingLine ex2Matrix L},
        (L : Set (EuclideanSpace ℝ (Fin 3)))) =
      {v | ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖} := by
  have hsub : (⋃ L ∈ {L | IsIntegerNormPreservingLine ex2Matrix L},
        (L : Set (EuclideanSpace ℝ (Fin 3)))) ⊆
      {v | ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖} := by
    intro v hv
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hv
    obtain ⟨L, hL, hvL⟩ := hv
    exact ((isNormPreservingLine_iff _ _).mp
      ((isIntegerNormPreservingLine_iff _ _).mp hL).1).2 v hvL
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 3) | ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖} := by
    have heq : {v : EuclideanSpace ℝ (Fin 3) | ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖} =
        {v : EuclideanSpace ℝ (Fin 3) | v 0 + v 1 + v 2 = 0} := by
      ext v
      exact ex2_cone_iff v
    rw [heq]
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 + v 1 + v 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).add
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).add
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
    exact isClosed_eq hcont continuous_const
  refine Set.Subset.antisymm (closure_minimal hsub hclosed) ?_
  intro v hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨L, hL, u, huL, -, hdist⟩ :=
    exists_ex2_integerLine_rat_near v ((ex2_cone_iff v).mp hv) hε
  refine ⟨u, ?_, by simpa only [dist_comm] using hdist⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨L, hL, huL⟩

/-- For every norm-preserving vector `v` of `ex2Matrix` and `ε > 0`, there is an integer
norm-preserving line `L` and a vector `w ∈ L` of the exact same norm `‖w‖ = ‖v‖` within
distance `ε` of `v`. -/
theorem dense_sphere_isIntegerNormPreservingLine_ex2 (v : EuclideanSpace ℝ (Fin 3))
    (hv : IsNormPreservingVector ex2Matrix v) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, IsIntegerNormPreservingLine ex2Matrix L ∧ ∃ w ∈ L, ‖w‖ = ‖v‖ ∧ dist w v < ε := by
  have hv_plane : v 0 + v 1 + v 2 = 0 :=
    (ex2_cone_iff v).mp ((isNormPreservingVector_iff _ _).mp hv).2
  obtain ⟨L, hL, u, huL, hu0, hduv⟩ := exists_ex2_integerLine_rat_near v hv_plane (half_pos hε)
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let w : EuclideanSpace ℝ (Fin 3) := (‖v‖ / ‖u‖) • u
  refine ⟨L, hL, w, L.smul_mem _ huL, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg v) hu_norm_pos.le),
      div_mul_cancel₀ _ hu_norm_pos.ne']
  · have hwu : ‖w - u‖ = |‖v‖ - ‖u‖| := by
      have hsub : w - u = ((‖v‖ - ‖u‖) / ‖u‖) • u := by
        have hcoeff : ‖v‖ / ‖u‖ - 1 = (‖v‖ - ‖u‖) / ‖u‖ := by
          field_simp [hu_norm_pos.ne']
        rw [← hcoeff, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu_norm_pos,
        div_mul_cancel₀ _ hu_norm_pos.ne']
    have htri : ‖w - v‖ ≤ ‖w - u‖ + ‖u - v‖ := norm_sub_le_norm_sub_add_norm_sub w u v
    have hrev : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le v u
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hduv
    linarith

/-- The ellipsoid `{v | ‖ex2Matrix v‖² = 1}` lies inside the closed unit ball `‖v‖ ≤ 1` and
touches the unit sphere `‖v‖ = 1` along the solution plane `v 0 + v 1 + v 2 = 0`. -/
theorem ex2_ellipsoid_subset_closedBall :
    ∀ v : EuclideanSpace ℝ (Fin 3), ‖ex2Matrix.toEuclideanLin v‖ ^ 2 = 1 →
      ‖v‖ ≤ 1 ∧ (‖v‖ = 1 ↔ v 0 + v 1 + v 2 = 0) := by
  intro v hv
  have hgram : ‖ex2Matrix.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 = 8 * (v 0 + v 1 + v 2) ^ 2 := by
    rw [← inner_gram_sub_one_eq_norm_sq_sub, inner_gram_sub_one_ex2Matrix]
  have hvsq : ‖v‖ ^ 2 = 1 - 8 * (v 0 + v 1 + v 2) ^ 2 := by linarith
  have hle1 : ‖v‖ ≤ 1 := by
    have hsq_le : ‖v‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (v 0 + v 1 + v 2)]
    exact (sq_le_sq₀ (norm_nonneg v) zero_le_one).mp hsq_le
  refine ⟨hle1, ⟨fun h1 ↦ ?_, fun hplane ↦ ?_⟩⟩
  · have hsq : (v 0 + v 1 + v 2) ^ 2 = 0 := by
      have hv1 : ‖v‖ ^ 2 = 1 := by rw [h1, one_pow]
      linarith
    exact sq_eq_zero_iff.mp hsq
  · have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [hvsq, hplane]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp hsq

/-- Set-level containment of the `ex2Matrix` ellipsoid `{v | ‖ex2Matrix v‖² = 1}` inside the
closed unit ball `Metric.closedBall 0 1`. -/
theorem ex2_ellipsoid_subset_closedBall_set :
    {v : EuclideanSpace ℝ (Fin 3) | ‖ex2Matrix.toEuclideanLin v‖ ^ 2 = 1} ⊆
      Metric.closedBall 0 1 := by
  intro v hv
  exact mem_closedBall_zero_iff.mpr (ex2_ellipsoid_subset_closedBall v hv).1

/-- The ellipsoid `{v | ‖ex2Matrix v‖² = 1}` intersects the unit sphere `Metric.sphere 0 1`
precisely along the intersection of the unit sphere with the solution plane
`v 0 + v 1 + v 2 = 0`. -/
theorem ex2_ellipsoid_inter_sphere_eq :
    {v : EuclideanSpace ℝ (Fin 3) | ‖ex2Matrix.toEuclideanLin v‖ ^ 2 = 1} ∩ Metric.sphere 0 1 =
      Metric.sphere 0 1 ∩ {v : EuclideanSpace ℝ (Fin 3) | v 0 + v 1 + v 2 = 0} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hvE, hvS⟩
    exact ⟨hvS, (ex2_ellipsoid_subset_closedBall v hvE).2.mp hvS⟩
  · rintro ⟨hvS, hvP⟩
    have hnorm : ‖ex2Matrix.toEuclideanLin v‖ = ‖v‖ := (ex2_cone_iff v).mpr hvP
    refine ⟨?_, hvS⟩
    rw [hnorm, hvS, one_pow]

/-- `ex2Matrix` has integer entries. -/
theorem ex2Matrix_int_entries (i j : Fin 3) : ∃ n : ℤ, ex2Matrix i j = (n : ℝ) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨1, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨2, by simp [ex2Matrix_def]⟩
  · exact ⟨1, by simp [ex2Matrix_def]⟩

/-- The explicit line `ℝ ∙ ⟨1, √2, -1 - √2⟩` is a real norm-preserving line for `ex2Matrix`. -/
theorem ex2_nonInt_isNormPreservingLine :
    IsNormPreservingLine ex2Matrix
      (ℝ ∙ WithLp.toLp 2 ![1, Real.sqrt 2, -1 - Real.sqrt 2]) := by
  rw [isNormPreservingLine_span_singleton_iff, isNormPreservingVector_iff]
  refine ⟨?_, ?_⟩
  · rw [ne_eq, toLp2_fin3_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact one_ne_zero h0
  · rw [ex2_cone_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- The explicit real norm-preserving line `ℝ ∙ ⟨1, √2, -1 - √2⟩` for `ex2Matrix` is not an
integer norm-preserving line. -/
theorem ex2_nonInt_not_isIntegerNormPreservingLine :
    ¬ IsIntegerNormPreservingLine ex2Matrix
      (ℝ ∙ WithLp.toLp 2 ![1, Real.sqrt 2, -1 - Real.sqrt 2]) := by
  intro hInt
  obtain ⟨-, z, hz0, hzL⟩ := (isIntegerNormPreservingLine_iff _ _).mp hInt
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzL
  have h0 : (c • WithLp.toLp 2 ![1, Real.sqrt 2, -1 - Real.sqrt 2]) 0 = intVec z 0 :=
    congrArg (fun v ↦ v 0) hc
  have h1 : (c • WithLp.toLp 2 ![1, Real.sqrt 2, -1 - Real.sqrt 2]) 1 = intVec z 1 :=
    congrArg (fun v ↦ v 1) hc
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, intVec_apply] at h0 h1
  have hz0_ne : z 0 ≠ 0 := by
    intro hz0_eq
    have hc0 : c = 0 := by simpa [hz0_eq] using h0
    rw [hc0, zero_smul] at hc
    exact hz0 (intVec_eq_zero_iff.mp hc.symm)
  have hz0R_ne : (z 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz0_ne
  have hsqrt : Real.sqrt 2 = (z 1 : ℝ) / (z 0 : ℝ) := by
    rw [h0] at h1
    exact eq_div_of_mul_eq hz0R_ne (by linarith)
  exact irrational_sqrt_two.ne_rational (z 1) (z 0) hsqrt

/-- Even for the integer matrix `ex2Matrix` (which has a dense set of integer solution lines),
not every real norm-preserving line in its cone is an integer solution line. -/
theorem exists_normPreservingLine_not_integer_ex2 :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
      IsNormPreservingLine ex2Matrix L ∧ ¬ IsIntegerNormPreservingLine ex2Matrix L :=
  ⟨ℝ ∙ WithLp.toLp 2 ![1, Real.sqrt 2, -1 - Real.sqrt 2],
    ex2_nonInt_isNormPreservingLine, ex2_nonInt_not_isIntegerNormPreservingLine⟩

end Papers.arxiv_2106_12019

end
