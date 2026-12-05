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

public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2106_12019.ThreeByThreeEx12

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas

/-!
# Length-Preserving Directions: The 3 × 3 Case, Example 3

Formalization of Section 4.3 (`Example 3: infinitely many integer solution lines`, lines 682–826)
of Juan Tolosa, *"Length-Preserving Directions and Some Diophantine Equations"*
(`arXiv:2106.12019v1`), proved under standard Lean axioms.

The matrix `ex3Matrix` has eigenvalue `-1` with integer eigenvector `⟨-1, 1, 0⟩`, and its Gram
cone reduces on integer vectors to the Diophantine equation
`(5*x + 5*y + 6*z)^2 = -20*y*z - 14*z^2`. Through parity analysis and squarefree decomposition
of `z / 2`, we derive Tolosa's complete two-parameter family of integer solution lines and verify
the four concrete examples from the paper.

## Main declarations

- `Papers.arxiv_2106_12019.ex3Matrix`,
  `Papers.arxiv_2106_12019.hasEigenvector_ex3_neg_one`,
  `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_ex3_eigenline`: the `3 × 3` matrix from
  Section 4.3 and its `-1`-eigenline `ℝ ∙ ⟨-1, 1, 0⟩`.
- `Papers.arxiv_2106_12019.ex3Matrix_transpose_mul_self`,
  `Papers.arxiv_2106_12019.quadFormFin3_ex3Matrix`,
  `Papers.arxiv_2106_12019.ex3_cone_iff`,
  `Papers.arxiv_2106_12019.ex3_cone_eq_pm_sqrt_iff`,
  `Papers.arxiv_2106_12019.ex3_intVec_iff_discriminant_sq`: Gram matrix `Aᵀ * A`, cone equation,
  radical solution formula for `x`, and equivalence with
  `(5*x + 5*y + 6*z)^2 = -20*y*z - 14*z^2`.
- `Papers.arxiv_2106_12019.span_ex3_intVec_of_z_eq_zero`,
  `Papers.arxiv_2106_12019.ex3_diophantine_divisibility`,
  `Papers.arxiv_2106_12019.int_eq_sq_mul_squarefree`,
  `Papers.arxiv_2106_12019.ex3_diophantine_p_formula`,
  `Papers.arxiv_2106_12019.ex3_diophantine_iff_of_z_ne_zero`,
  `Papers.arxiv_2106_12019.ex3_diophantine_param_of_z_ne_zero`: complete integer solution of
  `-20*y*z - 14*z^2 = u^2` via parity and squarefree factorization.
- `Papers.arxiv_2106_12019.ex3ParamRatVec`,
  `Papers.arxiv_2106_12019.ex3ParamIntVec`,
  `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_ex3ParamRatVec`,
  `Papers.arxiv_2106_12019.isIntegerNormPreservingLine_ex3_iff`,
  `Papers.arxiv_2106_12019.infinite_isIntegerNormPreservingLine_ex3`: soundness, full
  classification, and infinitude of integer solution lines for `ex3Matrix`.

## Source correspondence

Anchored to `LenghPreservDirsTolosa.tex` (`arXiv:2106.12019v1`):

- Section 4.3 (lines 688–697, Eq. ``): `ex3Matrix`,
  `hasEigenvector_ex3_neg_one`, `isIntegerNormPreservingLine_ex3_eigenline`.
- Section 4.3 (lines 698–720, Eq. ``): `ex3Matrix_transpose_mul_self`,
  `quadFormFin3_ex3Matrix`, `ex3_cone_iff`, `ex3_cone_eq_pm_sqrt_iff`,
  `ex3_intVec_iff_discriminant_sq`.
- Section 4.3 (lines 722–765, Eqs. ``, ``,
  ``): `span_ex3_intVec_of_z_eq_zero`, `ex3_diophantine_divisibility`,
  `int_eq_sq_mul_squarefree`, `ex3_diophantine_p_formula`.
- Section 4.3 (lines 766–817, Eqs. ``, ``, ``,
  ``): `ex3_diophantine_iff_of_z_ne_zero`, `ex3_diophantine_param_of_z_ne_zero`,
  `ex3ParamRatVec`, `ex3ParamIntVec`, `isIntegerNormPreservingLine_ex3ParamRatVec`,
  `isIntegerNormPreservingLine_ex3ParamIntVec`, `isIntegerNormPreservingLine_ex3_iff`,
  `infinite_isIntegerNormPreservingLine_ex3`.
- Section 4.3 (lines 819–825): `span_ex3ParamRatVec_one_four_one`,
  `isIntegerNormPreservingLine_ex3_11_neg15_10`, `span_ex3ParamRatVec_one_four_neg_one`,
  `isIntegerNormPreservingLine_ex3_1_3_neg2`, `span_ex3ParamRatVec_one_one_one`,
  `isIntegerNormPreservingLine_ex3_1_3_neg4`, `span_ex3ParamRatVec_one_one_neg_one`,
  `isIntegerNormPreservingLine_ex3_13_15_neg20`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

private lemma intVec_fin3_eq (x y z : ℤ) :
    intVec ![x, y, z] = WithLp.toLp 2 ![(x : ℝ), (y : ℝ), (z : ℝ)] := by
  ext i
  fin_cases i <;> simp

private lemma inner_gram_sub_one_eq_norm_sq_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq, norm_sq_toEuclideanLin_eq_inner_gram]

private lemma sq_emod_four (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one u with h | h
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

/-! ### Section 4.3: Matrix, `-1`-eigenline, Gram matrix, and cone equation -/

/-- The `3 × 3` matrix from Section 4.3 (Example 3). -/
@[expose] def ex3Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 3], ![2, 1, 1], ![1, 1, 1]]

theorem ex3Matrix_def :
    ex3Matrix = Matrix.of ![![1, 2, 3], ![2, 1, 1], ![1, 1, 1]] := rfl

private lemma toEuclideanLin_ex3Matrix_apply (x y z : ℝ) :
    ex3Matrix.toEuclideanLin (WithLp.toLp 2 ![x, y, z]) =
      WithLp.toLp 2 ![x + 2 * y + 3 * z, 2 * x + y + z, x + y + z] := by
  ext i
  fin_cases i <;> (simp [ex3Matrix_def, Matrix.toLpLin_apply]; ring)

/-- `⟨-1, 1, 0⟩` is an eigenvector of `ex3Matrix` with eigenvalue `-1`. -/
theorem hasEigenvector_ex3_neg_one :
    Module.End.HasEigenvector ex3Matrix.toEuclideanLin (-1) (intVec ![-1, 1, 0]) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [intVec_fin3_eq, toEuclideanLin_ex3Matrix_apply, neg_one_smul]
    ext i
    fin_cases i <;> simp <;> norm_num
  · rw [ne_eq, intVec_eq_zero_iff]
    intro h
    have h1 := congrFun h 1
    simp at h1

/-- The `-1`-eigenline `ℝ ∙ ⟨-1, 1, 0⟩` is an integer norm-preserving line for `ex3Matrix`. -/
theorem isIntegerNormPreservingLine_ex3_eigenline :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec ![-1, 1, 0]) := by
  rw [isIntegerNormPreservingLine_iff]
  refine ⟨?_, ![-1, 1, 0], hasEigenvector_ex3_neg_one.2 |> fun hne h ↦
    hne (by rw [h, intVec_zero]), Submodule.mem_span_singleton_self _⟩
  exact (isNormPreservingLine_span_singleton_iff ex3Matrix _).mpr
    (isNormPreservingVector_of_hasEigenvector_neg_one hasEigenvector_ex3_neg_one)

/-- Entrywise formula for the Gram matrix `ex3Matrixᵀ * ex3Matrix`. -/
theorem ex3Matrix_transpose_mul_self :
    ex3Matrixᵀ * ex3Matrix = Matrix.of ![![6, 5, 6], ![5, 6, 8], ![6, 8, 11]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3Matrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Explicit polynomial expansion of `quadFormFin3 ex3Matrix x y z`. -/
theorem quadFormFin3_ex3Matrix (x y z : ℝ) :
    quadFormFin3 ex3Matrix x y z =
      5 * x ^ 2 + 10 * x * y + 12 * x * z + 5 * y ^ 2 + 16 * y * z + 10 * z ^ 2 := by
  have hB1 : ex3Matrixᵀ * ex3Matrix - 1 =
      Matrix.of ![![5, 5, 6], ![5, 5, 8], ![6, 8, 10]] := by
    rw [ex3Matrix_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [quadFormFin3_def, hB1, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, RCLike.inner_apply', conj_trivial,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The norm-preservation cone equation for `ex3Matrix`. -/
theorem ex3_cone_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ex3Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      5 * v 0 ^ 2 + 10 * v 0 * v 1 + 12 * v 0 * v 2 +
        5 * v 1 ^ 2 + 16 * v 1 * v 2 + 10 * v 2 ^ 2 = 0 := by
  have hnorm : ‖ex3Matrix.toEuclideanLin v‖ = ‖v‖ ↔
      ‖ex3Matrix.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 :=
    ⟨fun h ↦ congrArg (· ^ 2) h, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩
  rw [hnorm, ← sub_eq_zero, ← inner_gram_sub_one_eq_norm_sq_sub, ← quadFormFin3_coords,
    quadFormFin3_ex3Matrix]

/-- Solving the norm-preservation cone equation `quadFormFin3 ex3Matrix x y z = 0` for `x` over `ℝ`
yields `x = -y - 6 / 5 * z ± √(-20 * y * z - 14 * z ^ 2) / 5` with nonnegative radicand. -/
theorem ex3_cone_eq_pm_sqrt_iff (x y z : ℝ) :
    quadFormFin3 ex3Matrix x y z = 0 ↔
      0 ≤ -20 * y * z - 14 * z ^ 2 ∧
        (x = -y - 6 / 5 * z + Real.sqrt (-20 * y * z - 14 * z ^ 2) / 5 ∨
          x = -y - 6 / 5 * z - Real.sqrt (-20 * y * z - 14 * z ^ 2) / 5) := by
  rw [quadFormFin3_ex3Matrix]
  have hident :
      5 * (5 * x ^ 2 + 10 * x * y + 12 * x * z + 5 * y ^ 2 + 16 * y * z + 10 * z ^ 2) =
        (5 * x + 5 * y + 6 * z) ^ 2 - (-20 * y * z - 14 * z ^ 2) := by ring
  constructor
  · intro h
    have hsq : (5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2 := by linarith
    have hd : 0 ≤ -20 * y * z - 14 * z ^ 2 := by
      rw [← hsq]
      exact sq_nonneg _
    refine ⟨hd, ?_⟩
    have hsq' : (5 * x + 5 * y + 6 * z) ^ 2 = (Real.sqrt (-20 * y * z - 14 * z ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hd, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨hd, hx | hx⟩
    · have hlin : 5 * x + 5 * y + 6 * z = Real.sqrt (-20 * y * z - 14 * z ^ 2) := by linarith
      have hsq : (5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2 := by
        rw [hlin, Real.sq_sqrt hd]
      linarith
    · have hlin : 5 * x + 5 * y + 6 * z = -Real.sqrt (-20 * y * z - 14 * z ^ 2) := by linarith
      have hsq : (5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2 := by
        rw [hlin, neg_sq, Real.sq_sqrt hd]
      linarith

/-- An integer vector `⟨x, y, z⟩` is norm-preserving for `ex3Matrix` iff it is nonzero and
`(5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2`. -/
theorem ex3_intVec_iff_discriminant_sq (x y z : ℤ) :
    IsNormPreservingVector ex3Matrix (intVec ![x, y, z]) ↔
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        (5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2 := by
  rw [intVec_fin3_eq, isNormPreservingVector_fin3_iff_quadFormFin3, quadFormFin3_ex3Matrix]
  simp only [Int.cast_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  have hreal :
      5 * (x : ℝ) ^ 2 + 10 * x * y + 12 * x * z +
          5 * y ^ 2 + 16 * y * z + 10 * z ^ 2 = 0 ↔
        ((5 * x + 5 * y + 6 * z) ^ 2 : ℝ) = (-20 * y * z - 14 * z ^ 2 : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hreal]
  exact_mod_cast Iff.rfl

/-! ### Diophantine analysis of `-20 * y * z - 14 * z ^ 2 = u ^ 2` -/

/-- When `z = 0`, any norm-preserving integer vector `⟨x, y, 0⟩` for `ex3Matrix` spans the
`-1`-eigenline `ℝ ∙ ⟨-1, 1, 0⟩`. -/
theorem span_ex3_intVec_of_z_eq_zero {x y : ℤ}
    (h : IsNormPreservingVector ex3Matrix (intVec ![x, y, 0])) :
    ℝ ∙ intVec ![x, y, 0] = ℝ ∙ intVec ![-1, 1, 0] := by
  obtain ⟨hne, hdisc⟩ := (ex3_intVec_iff_discriminant_sq x y 0).mp h
  have hsq : (5 * x + 5 * y) ^ 2 = 0 := by simpa using hdisc
  have hxy : x = -y := by
    have h0 := sq_eq_zero_iff.mp hsq
    omega
  have hy0 : y ≠ 0 := by
    rcases hne with hx | hy | hz
    · exact fun h0 ↦ hx (by omega)
    · exact hy
    · exact absurd rfl hz
  have hvec : intVec ![x, y, 0] = (y : ℝ) • intVec ![-1, 1, 0] := by
    ext i
    fin_cases i <;> simp [hxy]
  rw [hvec]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (y : ℝ) (Int.cast_ne_zero.mpr hy0)) _

/-- For `z ≠ 0`, any integer solution to `-20 * y * z - 14 * z ^ 2 = u ^ 2` has `2 ∣ z` and
`4 ∣ u`, reducing with `z = 2 * a` and `u = 4 * b` to `a * (-5 * y - 7 * a) = 2 * b ^ 2`. -/
theorem ex3_diophantine_divisibility {y z u : ℤ} (hz : z ≠ 0)
    (heq : -20 * y * z - 14 * z ^ 2 = u ^ 2) :
    ∃ a b : ℤ, a ≠ 0 ∧ z = 2 * a ∧ u = 4 * b ∧ a * (-5 * y - 7 * a) = 2 * b ^ 2 := by
  have hz_even : z % 2 = 0 := by
    by_contra hz2
    obtain ⟨k, rfl⟩ : ∃ k, z = 2 * k + 1 := ⟨z / 2, by omega⟩
    have hmod2 : u ^ 2 % 4 = 2 := by
      have heq' := heq
      ring_nf at heq'
      omega
    rcases sq_emod_four u with h0 | h1 <;> omega
  obtain ⟨a, rfl⟩ : ∃ a, z = 2 * a := ⟨z / 2, by omega⟩
  have ha0 : a ≠ 0 := by omega
  have h8 : 8 * (a * (-5 * y - 7 * a)) = u ^ 2 := by linear_combination heq
  have hu_even : u % 2 = 0 := by
    by_contra hu2
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    ring_nf at h8
    omega
  obtain ⟨u', rfl⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
  have h2 : 2 * (a * (-5 * y - 7 * a)) = u' ^ 2 := by linarith
  have hu'_even : u' % 2 = 0 := by
    by_contra hu2'
    obtain ⟨k, rfl⟩ : ∃ k, u' = 2 * k + 1 := ⟨u' / 2, by omega⟩
    ring_nf at h2
    omega
  obtain ⟨b, rfl⟩ : ∃ b, u' = 2 * b := ⟨u' / 2, by omega⟩
  exact ⟨a, b, ha0, rfl, by ring, by linarith⟩

/-- Every nonzero integer `a` decomposes as `v ^ 2 * q` with `v ≠ 0`, `q ≠ 0`, and `q`
squarefree. -/
theorem int_eq_sq_mul_squarefree (a : ℤ) (ha : a ≠ 0) :
    ∃ v q : ℤ, v ≠ 0 ∧ q ≠ 0 ∧ Squarefree q ∧ a = v ^ 2 * q := by
  obtain ⟨q₀, v₀, hq₀, hv₀, hmul, hsf₀⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr ha)
  have hcast : (a.natAbs : ℤ) = (v₀ : ℤ) ^ 2 * (q₀ : ℤ) := by exact_mod_cast hmul.symm
  rcases Int.natAbs_eq a with ha_pos | ha_neg
  · refine ⟨(v₀ : ℤ), (q₀ : ℤ), by omega, by omega,
      Int.squarefree_natAbs.mp (by simpa using hsf₀), ?_⟩
    linarith
  · refine ⟨(v₀ : ℤ), -(q₀ : ℤ), by omega, by omega,
      Int.squarefree_natAbs.mp (by simpa using hsf₀), ?_⟩
    linarith

private lemma even_or_even_of_sq_mul_eq_two_mul_sq {v p q b : ℤ} (hv : v ≠ 0)
    (h : v ^ 2 * p * q = 2 * b ^ 2) : (2 : ℤ) ∣ p ∨ (2 : ℤ) ∣ q := by
  let u : ℚ := (b : ℚ) / (v : ℚ)
  have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hu : ((p * q : ℤ) : ℚ) = 2 * u ^ 2 := by
    have hQ : ((v ^ 2 * p * q : ℤ) : ℚ) = ((2 * b ^ 2 : ℤ) : ℚ) := by exact_mod_cast h
    simp only [u]
    push_cast at hQ ⊢
    field_simp [hvQ]
    linear_combination hQ
  have hdenQ : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hnum : (p * q : ℤ) * (u.den : ℤ) ^ 2 = 2 * u.num ^ 2 := by
    have hQ : ((p * q : ℤ) : ℚ) * (u.den : ℚ) ^ 2 = 2 * (u.num : ℚ) ^ 2 := by
      have hmul : u * (u.den : ℚ) = (u.num : ℚ) :=
        ((div_eq_iff hdenQ).mp (Rat.num_div_den u)).symm
      calc
        ((p * q : ℤ) : ℚ) * (u.den : ℚ) ^ 2
            = (2 * u ^ 2) * (u.den : ℚ) ^ 2 := by rw [hu]
        _ = 2 * (u * (u.den : ℚ)) ^ 2 := by ring
        _ = 2 * (u.num : ℚ) ^ 2 := by rw [hmul]
    exact_mod_cast hQ
  have hd_odd : ¬ (2 : ℕ) ∣ u.den := by
    intro h2d
    obtain ⟨d', hd'⟩ := h2d
    have h2num : (2 : ℤ) ∣ u.num ^ 2 := by
      have hdiv : 2 * ((p * q : ℤ) * (d' : ℤ) ^ 2) = u.num ^ 2 := by
        have hdZ : (u.den : ℤ) = 2 * (d' : ℤ) := by exact_mod_cast hd'
        rw [hdZ] at hnum
        linarith
      exact ⟨(p * q : ℤ) * (d' : ℤ) ^ 2, hdiv.symm⟩
    have h2n : (2 : ℕ) ∣ u.num.natAbs := by
      have hdiv : u.num % 2 = 0 := by
        by_contra h1
        obtain ⟨m, hm⟩ : ∃ m, u.num = 2 * m + 1 := ⟨u.num / 2, by omega⟩
        obtain ⟨k, hk⟩ := h2num
        rw [hm] at hk
        ring_nf at hk
        omega
      omega
    have hgcd : 2 ∣ Nat.gcd u.num.natAbs u.den := Nat.dvd_gcd h2n ⟨d', hd'⟩
    rw [u.reduced.gcd_eq_one] at hgcd
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (u.den : ℤ) = 2 * k + 1 := ⟨(u.den : ℤ) / 2, by omega⟩
  have hpq_even : (p * q) % 2 = 0 := by
    rw [hk] at hnum
    ring_nf at hnum
    omega
  rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1
  · exact Or.inl (Int.dvd_of_emod_eq_zero hp0)
  · rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
    · exact Or.inr (Int.dvd_of_emod_eq_zero hq0)
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, q = 2 * n + 1 := ⟨q / 2, by omega⟩
      ring_nf at hpq_even
      omega

private lemma eq_sq_mul_of_sq_mul_squarefree {v t q b : ℤ}
    (hv : v ≠ 0) (hq : Squarefree q) (h : v ^ 2 * t * q = b ^ 2) :
    ∃ r : ℤ, t = q * r ^ 2 ∧ ∃ s ∈ ({1, -1} : Set ℤ), b = s * v * q * r := by
  have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hsqQ : IsSquare (((t * q : ℤ) : ℚ)) := by
    refine ⟨(b : ℚ) / (v : ℚ), ?_⟩
    have hQ : ((v ^ 2 * t * q : ℤ) : ℚ) = ((b ^ 2 : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at hQ ⊢
    field_simp [hvQ]
    linear_combination hQ
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hsqQ
  have hq_dvd : q ∣ w ^ 2 := ⟨t, by rw [sq, ← hw, mul_comm]⟩
  obtain ⟨r, hr⟩ := (hq.dvd_pow_iff_dvd two_ne_zero).mp hq_dvd
  have ht : t = q * r ^ 2 := by
    apply mul_right_cancel₀ hq.ne_zero
    calc
      t * q = w * w := hw
      _ = (q * r) * (q * r) := by rw [hr]
      _ = q * r ^ 2 * q := by ring
  have hb2 : b ^ 2 = (v * q * r) ^ 2 := by
    calc
      b ^ 2 = v ^ 2 * t * q := h.symm
      _ = v ^ 2 * (q * r ^ 2) * q := by rw [ht]
      _ = (v * q * r) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb | hb
  · exact ⟨r, ht, 1, Set.mem_insert _ _, by linear_combination hb⟩
  · exact ⟨r, ht, -1, Set.mem_insert_of_mem _ rfl, by linear_combination hb⟩

/-- Unified parity and squarefree reduction of `v ^ 2 * p * q = 2 * b ^ 2`: both when `p` is
even and when `p` is odd (forcing `q` even), `2 * p = q * r ^ 2` and `4 * b = 2 * s * v * q * r`
for some `r : ℤ` and `s ∈ {1, -1}`. -/
theorem ex3_diophantine_p_formula {v p q b : ℤ} (hv : v ≠ 0) (hq : Squarefree q)
    (h : v ^ 2 * p * q = 2 * b ^ 2) :
    ∃ r : ℤ, ∃ s ∈ ({1, -1} : Set ℤ),
      2 * p = q * r ^ 2 ∧ 4 * b = 2 * s * v * q * r := by
  rcases even_or_even_of_sq_mul_eq_two_mul_sq hv h with ⟨t, rfl⟩ | ⟨k, rfl⟩
  · have h' : v ^ 2 * t * q = b ^ 2 := by linarith
    obtain ⟨r', ht, s, hs, hb⟩ := eq_sq_mul_of_sq_mul_squarefree hv hq h'
    exact ⟨2 * r', s, hs, by linear_combination 4 * ht, by linear_combination 4 * hb⟩
  · have hk : Squarefree k := fun d hd ↦ hq d (hd.trans ⟨2, by ring⟩)
    have h' : v ^ 2 * p * k = b ^ 2 := by linarith
    obtain ⟨r, hp, s, hs, hb⟩ := eq_sq_mul_of_sq_mul_squarefree hv hk h'
    exact ⟨r, s, hs, by linear_combination 2 * hp, by linear_combination 4 * hb⟩

/-- Complete characterization of integer solutions `(y, z, u)` with `z ≠ 0` to the Diophantine
equation `-20 * y * z - 14 * z ^ 2 = u ^ 2`: they are precisely given by
`10 * y = -q * (14 * v ^ 2 + r ^ 2)`, `z = 2 * v ^ 2 * q`, and `u = 2 * s * v * q * r` for
integers `q ≠ 0`, `v ≠ 0`, `r`, and `s ∈ {1, -1}`. -/
theorem ex3_diophantine_iff_of_z_ne_zero {y z u : ℤ} (hz : z ≠ 0) :
    -20 * y * z - 14 * z ^ 2 = u ^ 2 ↔
      ∃ q v r : ℤ, ∃ s ∈ ({1, -1} : Set ℤ),
        q ≠ 0 ∧ v ≠ 0 ∧
          10 * y = -q * (14 * v ^ 2 + r ^ 2) ∧
          z = 2 * v ^ 2 * q ∧
          u = 2 * s * v * q * r := by
  constructor
  · intro heq
    obtain ⟨a, b, ha0, hza, hub, hab⟩ := ex3_diophantine_divisibility hz heq
    obtain ⟨v, q, hv0, hq0, hqsf, ha_eq⟩ := int_eq_sq_mul_squarefree a ha0
    let p : ℤ := -5 * y - 7 * v ^ 2 * q
    have hp_eq : v ^ 2 * p * q = 2 * b ^ 2 := by
      rw [ha_eq] at hab
      linear_combination hab
    obtain ⟨r, s, hs, h2p, h4b⟩ := ex3_diophantine_p_formula hv0 hqsf hp_eq
    have hy10 : 10 * y = -q * (14 * v ^ 2 + r ^ 2) := by
      dsimp only [p] at h2p
      linear_combination -h2p
    have hz2 : z = 2 * v ^ 2 * q := by linear_combination hza + 2 * ha_eq
    have hu_eq : u = 2 * s * v * q * r := by linear_combination hub + h4b
    exact ⟨q, v, r, s, hs, hq0, hv0, hy10, hz2, hu_eq⟩
  · rintro ⟨q, v, r, s, hs, -, -, hy10, hz2, hu⟩
    rw [hz2, hu]
    rcases hs with rfl | rfl <;> linear_combination -4 * v ^ 2 * q * hy10

/-- Every integer solution `(x, y, z)` to `(5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2`
with `z ≠ 0` is given by `10 * x = q * (r ^ 2 - 10 * v ^ 2 + 4 * s * v * r)`,
`10 * y = -q * (14 * v ^ 2 + r ^ 2)`, and `z = 2 * v ^ 2 * q` with `q ≠ 0`, `v ≠ 0`, and
`s ∈ {1, -1}`. -/
theorem ex3_diophantine_param_of_z_ne_zero {x y z : ℤ} (hz : z ≠ 0)
    (heq : (5 * x + 5 * y + 6 * z) ^ 2 = -20 * y * z - 14 * z ^ 2) :
    ∃ q v r : ℤ, ∃ s ∈ ({1, -1} : Set ℤ),
      q ≠ 0 ∧ v ≠ 0 ∧
        10 * x = q * (r ^ 2 - 10 * v ^ 2 + 4 * s * v * r) ∧
        10 * y = -q * (14 * v ^ 2 + r ^ 2) ∧
        z = 2 * v ^ 2 * q := by
  obtain ⟨q, v, r, s, hs, hq0, hv0, hy10, hz2, hu_eq⟩ :=
    (ex3_diophantine_iff_of_z_ne_zero hz).mp heq.symm
  have hx10 : 10 * x = q * (r ^ 2 - 10 * v ^ 2 + 4 * s * v * r) := by
    linear_combination 2 * hu_eq - hy10 - 12 * hz2
  exact ⟨q, v, r, s, hs, hq0, hv0, hx10, hy10, hz2⟩

/-! ### Complete classification and infinitude of integer solution lines -/

/-- Tolosa's rational two-parameter vector for Section 4.3 (Example 3). -/
@[expose] def ex3ParamRatVec (v r s : ℤ) : Fin 3 → ℚ :=
  ![((r ^ 2 - 10 * v ^ 2 + 4 * s * v * r : ℤ) : ℚ) / 10,
    -((14 * v ^ 2 + r ^ 2 : ℤ) : ℚ) / 10, ((2 * v ^ 2 : ℤ) : ℚ)]

theorem ex3ParamRatVec_def (v r s : ℤ) :
    ex3ParamRatVec v r s =
      ![((r ^ 2 - 10 * v ^ 2 + 4 * s * v * r : ℤ) : ℚ) / 10,
        -((14 * v ^ 2 + r ^ 2 : ℤ) : ℚ) / 10, ((2 * v ^ 2 : ℤ) : ℚ)] := rfl

@[simp]
theorem ex3ParamRatVec_zero (v r s : ℤ) :
    ex3ParamRatVec v r s 0 = ((r ^ 2 - 10 * v ^ 2 + 4 * s * v * r : ℤ) : ℚ) / 10 := rfl

@[simp]
theorem ex3ParamRatVec_one (v r s : ℤ) :
    ex3ParamRatVec v r s 1 = -((14 * v ^ 2 + r ^ 2 : ℤ) : ℚ) / 10 := rfl

@[simp]
theorem ex3ParamRatVec_two (v r s : ℤ) :
    ex3ParamRatVec v r s 2 = ((2 * v ^ 2 : ℤ) : ℚ) := rfl

/-- Integer-scaled version `10 • ex3ParamRatVec v r s` of Tolosa's parameterization. -/
@[expose] def ex3ParamIntVec (v r s : ℤ) : Fin 3 → ℤ :=
  ![r ^ 2 - 10 * v ^ 2 + 4 * s * v * r, -(14 * v ^ 2 + r ^ 2), 20 * v ^ 2]

theorem ex3ParamIntVec_def (v r s : ℤ) :
    ex3ParamIntVec v r s =
      ![r ^ 2 - 10 * v ^ 2 + 4 * s * v * r, -(14 * v ^ 2 + r ^ 2), 20 * v ^ 2] := rfl

@[simp]
theorem ex3ParamIntVec_zero (v r s : ℤ) :
    ex3ParamIntVec v r s 0 = r ^ 2 - 10 * v ^ 2 + 4 * s * v * r := rfl

@[simp]
theorem ex3ParamIntVec_one (v r s : ℤ) :
    ex3ParamIntVec v r s 1 = -(14 * v ^ 2 + r ^ 2) := rfl

@[simp]
theorem ex3ParamIntVec_two (v r s : ℤ) :
    ex3ParamIntVec v r s 2 = 20 * v ^ 2 := rfl

/-- In `ℝ³`, `ratVec (ex3ParamRatVec v r s) = (1 / 10) • intVec (ex3ParamIntVec v r s)`. -/
theorem ratVec_ex3ParamRatVec_eq_smul_intVec (v r s : ℤ) :
    ratVec (ex3ParamRatVec v r s) = (1 / 10 : ℝ) • intVec (ex3ParamIntVec v r s) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `ratVec (ex3ParamRatVec v r s)` and `intVec (ex3ParamIntVec v r s)` span the same line. -/
theorem span_ratVec_ex3ParamRatVec_eq_span_intVec (v r s : ℤ) :
    ℝ ∙ ratVec (ex3ParamRatVec v r s) = ℝ ∙ intVec (ex3ParamIntVec v r s) := by
  rw [ratVec_ex3ParamRatVec_eq_smul_intVec]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (1 / 10 : ℝ) (by norm_num)) _

/-- Soundness: every parameter choice `(v, r) ≠ (0, 0)` with `s ∈ {1, -1}` produces an integer
norm-preserving line via `ex3ParamIntVec`. -/
theorem isIntegerNormPreservingLine_ex3ParamIntVec {v r s : ℤ}
    (hvr : v ≠ 0 ∨ r ≠ 0) (hs : s ∈ ({1, -1} : Set ℤ)) :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec (ex3ParamIntVec v r s)) := by
  have hne : ex3ParamIntVec v r s 0 ≠ 0 ∨ ex3ParamIntVec v r s 1 ≠ 0 ∨
      ex3ParamIntVec v r s 2 ≠ 0 := by
    refine Or.inr (Or.inl ?_)
    simp only [ex3ParamIntVec_one]
    intro h
    have hv0 : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg r]
    have hr0 : r = 0 := by nlinarith [sq_nonneg v, sq_nonneg r]
    rcases hvr with h' | h' <;> exact h' (by assumption)
  have hdisc :
      (5 * ex3ParamIntVec v r s 0 + 5 * ex3ParamIntVec v r s 1 + 6 * ex3ParamIntVec v r s 2) ^ 2 =
        -20 * ex3ParamIntVec v r s 1 * ex3ParamIntVec v r s 2 -
          14 * ex3ParamIntVec v r s 2 ^ 2 := by
    simp only [ex3ParamIntVec_zero, ex3ParamIntVec_one, ex3ParamIntVec_two]
    rcases hs with rfl | rfl <;> ring
  have hvec : IsNormPreservingVector ex3Matrix (intVec (ex3ParamIntVec v r s)) := by
    have hcons : ex3ParamIntVec v r s =
        ![ex3ParamIntVec v r s 0, ex3ParamIntVec v r s 1, ex3ParamIntVec v r s 2] := by
      ext i
      fin_cases i <;> rfl
    rw [hcons]
    exact (ex3_intVec_iff_discriminant_sq _ _ _).mpr ⟨hne, hdisc⟩
  rw [isIntegerNormPreservingLine_span_intVec_iff]
  refine ⟨fun h ↦ ?_, (isNormPreservingVector_iff _ _).mp hvec |>.2⟩
  rcases hne with h0 | h1 | h2
  · exact h0 (congrFun h 0)
  · exact h1 (congrFun h 1)
  · exact h2 (congrFun h 2)

/-- Soundness: every parameter choice `(v, r) ≠ (0, 0)` with `s ∈ {1, -1}` produces an integer
norm-preserving line via `ex3ParamRatVec`. -/
theorem isIntegerNormPreservingLine_ex3ParamRatVec {v r s : ℤ}
    (hvr : v ≠ 0 ∨ r ≠ 0) (hs : s ∈ ({1, -1} : Set ℤ)) :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ ratVec (ex3ParamRatVec v r s)) := by
  rw [span_ratVec_ex3ParamRatVec_eq_span_intVec]
  exact isIntegerNormPreservingLine_ex3ParamIntVec hvr hs

/-- **Complete classification of integer solution lines for Example 3**: a subspace `L` of `ℝ³`
is an integer norm-preserving line for `ex3Matrix` iff `L = ℝ ∙ ratVec (ex3ParamRatVec v r s)`
for some integers `v, r` not both zero and `s ∈ {1, -1}`. -/
theorem isIntegerNormPreservingLine_ex3_iff (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsIntegerNormPreservingLine ex3Matrix L ↔
      ∃ v r s : ℤ, (v ≠ 0 ∨ r ≠ 0) ∧ s ∈ ({1, -1} : Set ℤ) ∧
        L = ℝ ∙ ratVec (ex3ParamRatVec v r s) := by
  constructor
  · intro hL
    rw [isIntegerNormPreservingLine_iff] at hL
    obtain ⟨hnp, z₀, hz₀, hzL⟩ := hL
    have hL_eq : L = ℝ ∙ intVec z₀ :=
      hnp.eq_span_of_mem hzL (fun h ↦ hz₀ (intVec_eq_zero_iff.mp h))
    have hvec : IsNormPreservingVector ex3Matrix (intVec ![z₀ 0, z₀ 1, z₀ 2]) := by
      have hz_eq : ![z₀ 0, z₀ 1, z₀ 2] = z₀ := by
        ext i
        fin_cases i <;> rfl
      rw [hz_eq]
      exact (isNormPreservingVector_iff _ _).mpr
        ⟨fun h ↦ hz₀ (intVec_eq_zero_iff.mp h), ((isNormPreservingLine_iff _ _).mp hnp).2 _ hzL⟩
    by_cases hz2 : z₀ 2 = 0
    · have hvec0 : IsNormPreservingVector ex3Matrix (intVec ![z₀ 0, z₀ 1, 0]) := by
        simpa [hz2] using hvec
      have hspan : ℝ ∙ intVec ![z₀ 0, z₀ 1, 0] = ℝ ∙ intVec ![-1, 1, 0] :=
        span_ex3_intVec_of_z_eq_zero hvec0
      have heigen : ratVec (ex3ParamRatVec 0 1 1) = (-1 / 10 : ℝ) • intVec ![-1, 1, 0] := by
        ext i
        fin_cases i <;> simp
        ring
      refine ⟨0, 1, 1, Or.inr one_ne_zero, Set.mem_insert _ _, ?_⟩
      rw [hL_eq]
      have hz_eq : intVec z₀ = intVec ![z₀ 0, z₀ 1, 0] := by
        ext i
        fin_cases i <;> simp [hz2]
      rw [hz_eq, hspan, heigen]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 / 10 : ℝ) (by norm_num)) _).symm
    · obtain ⟨-, hdisc⟩ := (ex3_intVec_iff_discriminant_sq (z₀ 0) (z₀ 1) (z₀ 2)).mp hvec
      obtain ⟨q, v, r, s, hs, hq0, hv0, hx10, hy10, hz_eq⟩ :=
        ex3_diophantine_param_of_z_ne_zero hz2 hdisc
      have hvec_q : (10 : ℝ) • intVec z₀ = (q : ℝ) • intVec (ex3ParamIntVec v r s) := by
        rw [show (10 : ℝ) = ((10 : ℤ) : ℝ) by norm_num, ← intVec_smul, ← intVec_smul]
        congr 1
        ext i
        fin_cases i
        · simpa using hx10
        · simp
          linarith
        · simp [hz_eq]
          ring
      refine ⟨v, r, s, Or.inl hv0, hs, ?_⟩
      rw [hL_eq, span_ratVec_ex3ParamRatVec_eq_span_intVec,
        ← Submodule.span_singleton_smul_eq (IsUnit.mk0 (10 : ℝ) (by norm_num)) (intVec z₀),
        hvec_q]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (q : ℝ) (Int.cast_ne_zero.mpr hq0)) _
  · rintro ⟨v, r, s, hvr, hs, rfl⟩
    exact isIntegerNormPreservingLine_ex3ParamRatVec hvr hs

/-- `ex3Matrix` admits infinitely many integer norm-preserving lines. -/
theorem infinite_isIntegerNormPreservingLine_ex3 :
    Set.Infinite {L | IsIntegerNormPreservingLine ex3Matrix L} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ℝ ∙ ratVec (ex3ParamRatVec 1 (n : ℤ) 1)) ?_ ?_
  · intro n₁ n₂ heq
    dsimp only at heq
    have hmem : ratVec (ex3ParamRatVec 1 (n₁ : ℤ) 1) ∈
        ℝ ∙ ratVec (ex3ParamRatVec 1 (n₂ : ℤ) 1) := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, ratVec_apply, ex3ParamRatVec_one,
      ex3ParamRatVec_two] at h1 h2
    push_cast at h1 h2
    norm_num at h1 h2
    have hc1 : c = 1 := by linarith
    rw [hc1, one_mul] at h1
    have hsq : (n₁ : ℝ) ^ 2 = (n₂ : ℝ) ^ 2 := by linarith
    exact Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂)).mp hsq)
  · intro n
    exact isIntegerNormPreservingLine_ex3ParamRatVec (Or.inl one_ne_zero) (Set.mem_insert _ _)

/-! ### Concrete examples from Section 4.3 -/

/-- For `(v, r, s) = (1, 4, 1)`, the parameterized line equals `ℝ ∙ ⟨11, -15, 10⟩`. -/
theorem span_ex3ParamRatVec_one_four_one :
    ℝ ∙ ratVec (ex3ParamRatVec 1 4 1) = ℝ ∙ intVec ![11, -15, 10] := by
  have h : ratVec (ex3ParamRatVec 1 4 1) = (1 / 5 : ℝ) • intVec ![11, -15, 10] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  rw [h]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (1 / 5 : ℝ) (by norm_num)) _

/-- `ℝ ∙ ⟨11, -15, 10⟩` is an integer norm-preserving line for `ex3Matrix`. -/
theorem isIntegerNormPreservingLine_ex3_11_neg15_10 :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec ![11, -15, 10]) := by
  rw [← span_ex3ParamRatVec_one_four_one]
  exact isIntegerNormPreservingLine_ex3ParamRatVec (Or.inl one_ne_zero) (Set.mem_insert _ _)

/-- For `(v, r, s) = (1, 4, -1)`, the parameterized line equals `ℝ ∙ ⟨1, 3, -2⟩`. -/
theorem span_ex3ParamRatVec_one_four_neg_one :
    ℝ ∙ ratVec (ex3ParamRatVec 1 4 (-1)) = ℝ ∙ intVec ![1, 3, -2] := by
  have h : ratVec (ex3ParamRatVec 1 4 (-1)) = (-1 : ℝ) • intVec ![1, 3, -2] := by
    ext i
    fin_cases i <;> simp
    norm_num
  rw [h]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 : ℝ) (by norm_num)) _

/-- `ℝ ∙ ⟨1, 3, -2⟩` is an integer norm-preserving line for `ex3Matrix`. -/
theorem isIntegerNormPreservingLine_ex3_1_3_neg2 :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec ![1, 3, -2]) := by
  rw [← span_ex3ParamRatVec_one_four_neg_one]
  exact isIntegerNormPreservingLine_ex3ParamRatVec
    (Or.inl one_ne_zero) (Set.mem_insert_of_mem _ rfl)

/-- For `(v, r, s) = (1, 1, 1)`, the parameterized line equals `ℝ ∙ ⟨1, 3, -4⟩`. -/
theorem span_ex3ParamRatVec_one_one_one :
    ℝ ∙ ratVec (ex3ParamRatVec 1 1 1) = ℝ ∙ intVec ![1, 3, -4] := by
  have h : ratVec (ex3ParamRatVec 1 1 1) = (-1 / 2 : ℝ) • intVec ![1, 3, -4] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  rw [h]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 / 2 : ℝ) (by norm_num)) _

/-- `ℝ ∙ ⟨1, 3, -4⟩` is an integer norm-preserving line for `ex3Matrix`. -/
theorem isIntegerNormPreservingLine_ex3_1_3_neg4 :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec ![1, 3, -4]) := by
  rw [← span_ex3ParamRatVec_one_one_one]
  exact isIntegerNormPreservingLine_ex3ParamRatVec (Or.inl one_ne_zero) (Set.mem_insert _ _)

/-- For `(v, r, s) = (1, 1, -1)`, the parameterized line equals `ℝ ∙ ⟨13, 15, -20⟩`. -/
theorem span_ex3ParamRatVec_one_one_neg_one :
    ℝ ∙ ratVec (ex3ParamRatVec 1 1 (-1)) = ℝ ∙ intVec ![13, 15, -20] := by
  have h : ratVec (ex3ParamRatVec 1 1 (-1)) = (-1 / 10 : ℝ) • intVec ![13, 15, -20] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  rw [h]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-1 / 10 : ℝ) (by norm_num)) _

/-- `ℝ ∙ ⟨13, 15, -20⟩` is an integer norm-preserving line for `ex3Matrix`. -/
theorem isIntegerNormPreservingLine_ex3_13_15_neg20 :
    IsIntegerNormPreservingLine ex3Matrix (ℝ ∙ intVec ![13, 15, -20]) := by
  rw [← span_ex3ParamRatVec_one_one_neg_one]
  exact isIntegerNormPreservingLine_ex3ParamRatVec
    (Or.inl one_ne_zero) (Set.mem_insert_of_mem _ rfl)

end Papers.arxiv_2106_12019

end
