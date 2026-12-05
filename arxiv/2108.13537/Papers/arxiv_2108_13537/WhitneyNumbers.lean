module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13537.Defs
public import Papers.arxiv_2108_13537.RowPartialSum

/-!
# Whitney Numbers and the Knight's-Move Pascal Triangle (§6)

Formalizes Section 6 ("Whitney numbers") of `arXiv:2108.13537v1`
(`main.tex:722-773`): the bivariate generating function of the
row partial sum of Pascal's triangle, the Whitney number array `W_{n,k}` (`A004070`) and its
upper-Hessenberg finite inverses, the Whitney number triangle `((1-x)⁻¹, x(1+x))`, and the
knight's-move Pascal reflection `A052509`. All results hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex:722-773`, `arXiv:2108.13537v1`)

- `main.tex:723-735`: `oneSubXUnit`,
  `one_sub_y_mul_one_sub_x_sub_xy_bivariateGF_rowPartialSum_pascal`,
  `bivariateGF_rowPartialSum_pascal`.
- `main.tex:736-748`: `whitneyMatrix`, `whitneyMatrix_eq_sum_choose`,
  `one_sub_x_mul_one_sub_y_sub_xy_bivariateGF_whitneyMatrix`, `bivariateGF_whitneyMatrix`,
  `leadPrincipal_whitneyMatrix_mul_inv`, `whitneyMatrix_six_by_six_witness`.
- `main.tex:748-761`: `whitneyTriangle`, `whitneyTriangle_entry`,
  `one_sub_x_mul_bivariateGF_whitneyTriangle`, `bivariateGF_whitneyTriangle`,
  `whitneyTriangle_six_by_six_witness`.
- `main.tex:762-773`: `knightsMovePascal`, `knightsMovePascal_eq_reflect_whitneyTriangle`,
  `isLowerTriangular_knightsMovePascal`, `one_sub_xy_mul_bivariateGF_knightsMovePascal`,
  `bivariateGF_knightsMovePascal`, `knightsMovePascal_six_by_six_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

section Helpers

private lemma invOfUnit_eq {R : Type*} [CommRing R] {f g : R⟦X⟧} (u : Rˣ)
    (hc : PowerSeries.constantCoeff f = (u : R)) (hfg : f * g = 1) : invOfUnit f u = g :=
  (isUnit_iff_constantCoeff.mpr (by rw [hc]; exact Units.isUnit u)).mul_left_cancel
    (by rw [mul_invOfUnit _ u hc, hfg])

private lemma rescale_C {R : Type*} [CommRing R] (a b : R) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by ext n; cases n <;> simp

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (k n : ℕ) :
    PowerSeries.coeff n ((1 + PowerSeries.X : R⟦X⟧) ^ k) = (k.choose n : R) := by
  have hp : (((1 + Polynomial.X : Polynomial R) ^ k : Polynomial R) : R⟦X⟧) =
      (1 + X : R⟦X⟧) ^ k := by simp
  rw [← hp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

end Helpers

section WhitneyNumbers

variable (R : Type*) [CommRing R]

/-- The unit `1 - X` in `R⟦X⟧` with inverse `invOneSubX R`. -/
noncomputable def oneSubXUnit : (R⟦X⟧)ˣ :=
  ⟨1 - PowerSeries.X, invOneSubX R, one_sub_X_mul_invOneSubX R, invOneSubX_mul_one_sub_X R⟩

/-- Unfolding formula for `oneSubXUnit`. -/
theorem oneSubXUnit_def : oneSubXUnit R =
    ⟨1 - PowerSeries.X, invOneSubX R, one_sub_X_mul_invOneSubX R,
      invOneSubX_mul_one_sub_X R⟩ := by rfl

/-- Coercion of `oneSubXUnit R` to `R⟦X⟧`. -/
@[simp] theorem oneSubXUnit_val : ((oneSubXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 - PowerSeries.X := by rfl

/-- Cleared-denominator bivariate generating function of `rowPartialSum (pascal R).toMatrix`. -/
theorem one_sub_y_mul_one_sub_x_sub_xy_bivariateGF_rowPartialSum_pascal : (1 - PowerSeries.X) *
      (1 - PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X) *
      bivariateGF (rowPartialSum (RiordanArray.pascal R).toMatrix) = 1 := by
  have hmul := congrArg (fun φ ↦ C (1 - X : R⟦X⟧) * φ)
    (one_sub_y_mul_one_sub_y_f_mul_bivariateGF_rowPartialSum (RiordanArray.pascal R))
  rw [RiordanArray.pascal_g, ← map_mul, one_sub_X_mul_invOneSubX, map_one] at hmul
  have hx : C (1 - X : R⟦X⟧) * C (X * invOneSubX R) = C X := by
    rw [← map_mul, mul_comm X (invOneSubX R), ← mul_assoc, one_sub_X_mul_invOneSubX, one_mul]
  rwa [← mul_assoc, show C (1 - X : R⟦X⟧) *
      ((1 - X) * (1 - X * C (RiordanArray.pascal R).f)) = (1 - X) * (1 - C X - C X * X) by
      rw [RiordanArray.pascal_f, show C (1 - X : R⟦X⟧) * ((1 - X) *
          (1 - X * C (X * invOneSubX R))) = (1 - X) * (C (1 - X : R⟦X⟧) -
          X * (C (1 - X : R⟦X⟧) * C (X * invOneSubX R))) by ring, hx, map_sub, map_one]; ring]
    at hmul

/-- Explicit `invOfUnit` bivariate generating function of `rowPartialSum (pascal R).toMatrix`. -/
theorem bivariateGF_rowPartialSum_pascal :
    bivariateGF (rowPartialSum (RiordanArray.pascal R).toMatrix) = PowerSeries.invOfUnit
      ((1 - PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X *
        PowerSeries.X)) (oneSubXUnit R) :=
  (invOfUnit_eq (oneSubXUnit R) (by simp)
    (one_sub_y_mul_one_sub_x_sub_xy_bivariateGF_rowPartialSum_pascal R)).symm

/-- The Whitney number matrix `W_{n, k} = ∑ i ≤ n, choose k i` (`A004070`). -/
noncomputable def whitneyMatrix : Matrix ℕ ℕ R :=
  Matrix.transpose (rowPartialSum (RiordanArray.pascal R).toMatrix)

/-- Unfolding formula for `whitneyMatrix`. -/
theorem whitneyMatrix_def :
    whitneyMatrix R = Matrix.transpose (rowPartialSum (RiordanArray.pascal R).toMatrix) := by rfl

/-- Entry evaluation for `whitneyMatrix`. -/
@[simp, grind =] theorem whitneyMatrix_apply (n k : ℕ) :
    whitneyMatrix R n k = rowPartialSum (RiordanArray.pascal R).toMatrix k n := by rfl

/-- Explicit binomial partial-sum formula `whitneyMatrix R n k = ∑ i ≤ n, choose k i`. -/
theorem whitneyMatrix_eq_sum_choose (n k : ℕ) :
    whitneyMatrix R n k = ∑ i ∈ Finset.range (n + 1), (k.choose i : R) := by
  rw [whitneyMatrix_apply, rowPartialSum_pascal_eq_sum_choose]

/-- Cleared-denominator bivariate generating function of `whitneyMatrix R`. -/
theorem one_sub_x_mul_one_sub_y_sub_xy_bivariateGF_whitneyMatrix :
    PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
        (1 - PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X) *
        bivariateGF (whitneyMatrix R) = 1 := by
  have hcol : C (1 - X : R⟦X⟧) * bivariateGF (whitneyMatrix R) =
      mk fun k ↦ (1 + X : R⟦X⟧) ^ k := by
    ext k n; rw [coeff_C_mul, coeff_bivariateGF, coeff_mk, coeff_one_add_X_pow]
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_mk,
        whitneyMatrix_eq_sum_choose]; simp
    | succ n =>
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk, coeff_mk,
        whitneyMatrix_eq_sum_choose, whitneyMatrix_eq_sum_choose, Finset.sum_range_succ,
        add_sub_cancel_left]
  rw [show C (1 - X : R⟦X⟧) * (1 - X - C X * X) * bivariateGF (whitneyMatrix R) =
      (1 - X * C (1 + X : R⟦X⟧)) * (C (1 - X : R⟦X⟧) * bivariateGF (whitneyMatrix R)) by
      rw [map_add, map_one]; ring, hcol, one_sub_X_mul_C_mul_mk_pow]

/-- Explicit `invOfUnit` bivariate generating function of `whitneyMatrix R`. -/
theorem bivariateGF_whitneyMatrix :
    bivariateGF (whitneyMatrix R) = PowerSeries.invOfUnit
      (PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
        (1 - PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X)) (oneSubXUnit R) :=
  (invOfUnit_eq (oneSubXUnit R) (by simp)
    (one_sub_x_mul_one_sub_y_sub_xy_bivariateGF_whitneyMatrix R)).symm

/-- Upper Hessenberg inverse of every leading principal submatrix of `whitneyMatrix R`. -/
theorem leadPrincipal_whitneyMatrix_mul_inv (n : ℕ) : (whitneyMatrix R).leadPrincipal n *
      Matrix.transpose (rowPartialSumFinInv (RiordanArray.pascal R) n) = 1 ∧
    ∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
      Matrix.transpose (rowPartialSumFinInv (RiordanArray.pascal R) n) i j = 0 := by
  have hprod : (whitneyMatrix R).leadPrincipal n *
      Matrix.transpose (rowPartialSumFinInv (RiordanArray.pascal R) n) = 1 := by
    have hT : (whitneyMatrix R).leadPrincipal n = Matrix.transpose
        ((rowPartialSum (RiordanArray.pascal R).toMatrix).leadPrincipal n) := rfl
    rw [hT, ← Matrix.transpose_mul, finInv_mul_leadPrincipal_rowPartialSum, Matrix.transpose_one]
  exact ⟨hprod, fun i j hij ↦ by
    rw [Matrix.transpose_apply]; exact (Matrix.isLowerHessenberg_iff.mp
      (isLowerHessenberg_rowPartialSumFinInv (RiordanArray.pascal R) n)) j i hij⟩

/-- The Whitney number triangle `((1 - x)⁻¹, x(1 + x))` as a proper Riordan array. -/
noncomputable def whitneyTriangle : RiordanArray R :=
  ⟨invOneSubX R, X * (1 + X), by simp, by simp, by simp [coeff_succ_X_mul 0]⟩

/-- Unfolding formula for `whitneyTriangle`. -/
theorem whitneyTriangle_def : whitneyTriangle R =
    ⟨invOneSubX R, PowerSeries.X * (1 + PowerSeries.X), by simp, by simp,
      by simp [PowerSeries.coeff_succ_X_mul 0]⟩ := by rfl

/-- First generating series of `whitneyTriangle R`. -/
@[simp] theorem whitneyTriangle_g : (whitneyTriangle R).g = invOneSubX R := by rfl

/-- Second generating series of `whitneyTriangle R`. -/
@[simp] theorem whitneyTriangle_f :
    (whitneyTriangle R).f = PowerSeries.X * (1 + PowerSeries.X) := by rfl

/-- Entry formula relating `whitneyTriangle R` to `whitneyMatrix R`. -/
theorem whitneyTriangle_entry (n k : ℕ) :
    (whitneyTriangle R).entry n k = if k ≤ n then whitneyMatrix R (n - k) k else 0 := by
  by_cases hk : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), RiordanArray.entry_def, whitneyTriangle_g,
      whitneyTriangle_f, mul_pow, ← mul_assoc, mul_comm (invOneSubX R) (X ^ k), mul_assoc,
      coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_comm (invOneSubX R),
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ coeff i ((1 + X) ^ k) * coeff j (invOneSubX R)) (n - k),
      whitneyMatrix_eq_sum_choose]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_one_add_X_pow, coeff_invOneSubX, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    exact (whitneyTriangle R).entry_eq_zero_of_lt (Nat.lt_of_not_ge hk)

/-- Cleared-denominator bivariate generating function of `whitneyTriangle R`. -/
theorem one_sub_x_mul_bivariateGF_whitneyTriangle : PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) *
      (1 - PowerSeries.C PowerSeries.X * PowerSeries.X -
        PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X) *
      bivariateGF (whitneyTriangle R).toMatrix = 1 := by
  have hmul := congrArg (fun φ ↦ C (1 - X : R⟦X⟧) * φ)
    (one_sub_X_mul_C_mul_bivariateGF_riordan (whitneyTriangle R))
  rw [whitneyTriangle_g, ← map_mul, one_sub_X_mul_invOneSubX, map_one] at hmul
  rwa [← mul_assoc, show C (1 - X : R⟦X⟧) * (1 - X * C (whitneyTriangle R).f) =
      C (1 - X : R⟦X⟧) * (1 - C X * X - C (X ^ 2) * X) by
      rw [whitneyTriangle_f]; congr 1; rw [mul_add, mul_one, ← sq, map_add]; ring] at hmul

/-- Explicit `invOfUnit` bivariate generating function of `whitneyTriangle R`. -/
theorem bivariateGF_whitneyTriangle :
    bivariateGF (whitneyTriangle R).toMatrix = PowerSeries.invOfUnit
      (PowerSeries.C (1 - PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.C PowerSeries.X *
        PowerSeries.X - PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X)) (oneSubXUnit R) :=
  (invOfUnit_eq (oneSubXUnit R) (by simp) (one_sub_x_mul_bivariateGF_whitneyTriangle R)).symm

/-- The knight's-move Pascal triangle (`A052509`), obtained by reflecting rows of
`whitneyTriangle`. -/
noncomputable def knightsMovePascal : Matrix ℕ ℕ R := Matrix.of fun n k ↦
  if k ≤ n then rowPartialSum (RiordanArray.pascal R).toMatrix (n - k) k else 0

/-- Unfolding formula for `knightsMovePascal`. -/
theorem knightsMovePascal_def : knightsMovePascal R = Matrix.of fun n k ↦
    if k ≤ n then rowPartialSum (RiordanArray.pascal R).toMatrix (n - k) k else 0 := by rfl

/-- Entry evaluation for `knightsMovePascal`. -/
@[simp, grind =] theorem knightsMovePascal_apply (n k : ℕ) : knightsMovePascal R n k =
    if k ≤ n then rowPartialSum (RiordanArray.pascal R).toMatrix (n - k) k else 0 := by rfl

/-- `knightsMovePascal R` is the row-reversal reflection of `whitneyTriangle R`. -/
theorem knightsMovePascal_eq_reflect_whitneyTriangle (n k : ℕ) :
    knightsMovePascal R n k = if k ≤ n then (whitneyTriangle R).entry n (n - k) else 0 := by
  rw [knightsMovePascal_apply]; by_cases hk : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      whitneyTriangle_entry, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n k) h),
      Nat.sub_sub_self hk, whitneyMatrix_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- `knightsMovePascal R` is lower triangular. -/
theorem isLowerTriangular_knightsMovePascal : (knightsMovePascal R).IsLowerTriangular := by
  intro n k hik; rw [knightsMovePascal_apply, ite_eq_right_iff.mpr
    (fun h ↦ absurd h (Nat.not_le_of_gt (OrderDual.toDual_lt_toDual.mp hik)))]

/-- Cleared-denominator bivariate generating function of `knightsMovePascal R`. -/
theorem one_sub_xy_mul_bivariateGF_knightsMovePascal :
    (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) *
        (1 - PowerSeries.C PowerSeries.X - PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X) *
        bivariateGF (knightsMovePascal R) = 1 := by
  have h0 := congrArg (rescale (X : R⟦X⟧))
    (one_sub_y_mul_one_sub_x_sub_xy_bivariateGF_rowPartialSum_pascal R)
  have hres : rescale (X : R⟦X⟧) (bivariateGF (rowPartialSum (RiordanArray.pascal R).toMatrix)) =
      bivariateGF (knightsMovePascal R) := by
    ext k n; simp only [coeff_bivariateGF, coeff_rescale, coeff_mk, knightsMovePascal_apply,
      coeff_X_pow_mul']
  rwa [map_mul, map_mul, show rescale (X : R⟦X⟧) (1 - X : (R⟦X⟧)⟦X⟧) = 1 - C X * X by
      rw [map_sub, map_one, rescale_X], show rescale (X : R⟦X⟧) (1 - C X - C X * X) =
      1 - C X - C (X ^ 2) * X by
      rw [map_sub, map_sub, map_one, map_mul, rescale_C, rescale_X, ← mul_assoc, ← map_mul, sq],
    hres, map_one] at h0

/-- Explicit `invOfUnit` bivariate generating function of `knightsMovePascal R`. -/
theorem bivariateGF_knightsMovePascal :
    bivariateGF (knightsMovePascal R) = PowerSeries.invOfUnit
      ((1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * (1 - PowerSeries.C PowerSeries.X -
        PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X)) (oneSubXUnit R) :=
  (invOfUnit_eq (oneSubXUnit R) (by simp) (one_sub_xy_mul_bivariateGF_knightsMovePascal R)).symm

end WhitneyNumbers

section WhitneyWitnesses

/-- Concrete `6 × 6` witness for `whitneyMatrix ℤ` (`A004070`). -/
theorem whitneyMatrix_six_by_six_witness : (whitneyMatrix ℤ).leadPrincipal 5 =
    !![1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6; 1, 2, 4, 7, 11, 16; 1, 2, 4, 8, 15, 26;
       1, 2, 4, 8, 16, 31; 1, 2, 4, 8, 16, 32] := by
  ext i j; rw [Matrix.leadPrincipal_apply, whitneyMatrix_eq_sum_choose]
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete `6 × 6` witness for `whitneyTriangle ℤ`. -/
theorem whitneyTriangle_six_by_six_witness : (whitneyTriangle ℤ).leadPrincipal 5 =
    !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 2, 1, 0, 0, 0; 1, 2, 3, 1, 0, 0; 1, 2, 4, 4, 1, 0;
       1, 2, 4, 7, 5, 1] := by
  ext i j; rw [RiordanArray.leadPrincipal_apply, whitneyTriangle_entry]
  simp only [whitneyMatrix_eq_sum_choose]; fin_cases i <;> fin_cases j <;> decide

/-- Concrete `6 × 6` witness for `knightsMovePascal ℤ` (`A052509`). -/
theorem knightsMovePascal_six_by_six_witness : (knightsMovePascal ℤ).leadPrincipal 5 =
    !![1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 1, 2, 1, 0, 0, 0; 1, 3, 2, 1, 0, 0; 1, 4, 4, 2, 1, 0;
       1, 5, 7, 4, 2, 1] := by
  ext i j; rw [Matrix.leadPrincipal_apply, knightsMovePascal_apply]
  simp only [rowPartialSum_pascal_eq_sum_choose]; fin_cases i <;> fin_cases j <;> decide

end WhitneyWitnesses

end Papers.arxiv_2108_13537
