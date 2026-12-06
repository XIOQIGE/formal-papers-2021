module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_07293.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.GroupTheory.Index.NSmul

/-!
# Diagonal 2-Descent Engine and Rank Bounds

This module provides the reusable integral diagonal Weierstrass model
`y^2 = x (x + A) (x + B)` (`0 < A < B`) and elementary $2$-descent lower and upper rank
machinery used to certify exact Mordell–Weil ranks for the high-rank induced elliptic curves in
Sections 2–4 of `arXiv:2105.07293v1`:

1. **Diagonal integral model (`diagCurve`, `diagQ`)**:
   coefficients, discriminant, ellipticity, `IsCharNeTwoNF` normal form, canonical $2$-torsion
   points `diagPtA`, `diagPtB`, `diagPtC`, integer-coordinate point constructor `ptOfInts`,
   doubling formula `diag_two_nsmul_of_eq`, and `diag_exists_two_nsmul_of_squares`.
2. **2-descent parity homomorphisms (`diagS0`, `diagV0`, `diagVA`, `diagVB`)**:
   explicit evaluation rules at $2$-torsion points and rational affine points, plus kernel-decidable
   `peelP` / `ratValParity` / `checkRatVal` valuation evaluators and torsion-vanishing lemmas for
   `ZMod 2 × ZMod 2`, `ZMod 2 × ZMod 4`, and `ZMod 2 × ZMod 6`.
3. **Rank lower and upper bounds**:
   `le_finrank_of_zmod2_leftInv` and `diag_finrank_ge_of_block_inv` (certifying linear
   independence of `r` points via a `ZMod 2` matrix left-inverse `L * M = 1`),
   `diag_finrank_le_of_ker` (certifying `Module.finrank ℤ ≤ r` via
   `AddSubgroup.index_range_nsmul_of_fg`), and boolean linear-system kernel solvers
   `eq_false_of_bool_dot` and `eq_false_of_bool_leftInv`. (Integral squarefree decomposition,
   modular Legendre criteria, and $2$-adic congruences live in `TwoDescentCongruences`.)

## Source correspondence

* `arXiv:2105.07293v1`, Sections 2–4 (2-descent verification of exact Mordell–Weil ranks).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

/-! ### Diagonal integral model `y^2 = x (x + A) (x + B)` -/

section DiagonalModel

/-- Integral diagonal Weierstrass model `y^2 = x (x + A) (x + B)`. -/
def diagCurve (A B : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, (A : ℤ) + B, 0, (A : ℤ) * B, 0⟩

@[simp] theorem diagCurve_a₁ (A B : ℕ) : (diagCurve A B).a₁ = 0 := by rw [diagCurve]
@[simp] theorem diagCurve_a₂ (A B : ℕ) : (diagCurve A B).a₂ = (A : ℤ) + B := by rw [diagCurve]
@[simp] theorem diagCurve_a₃ (A B : ℕ) : (diagCurve A B).a₃ = 0 := by rw [diagCurve]
@[simp] theorem diagCurve_a₄ (A B : ℕ) : (diagCurve A B).a₄ = (A : ℤ) * B := by rw [diagCurve]
@[simp] theorem diagCurve_a₆ (A B : ℕ) : (diagCurve A B).a₆ = 0 := by rw [diagCurve]

/-- Rational base change of `diagCurve A B`. -/
def diagQ (A B : ℕ) : WeierstrassCurve ℚ :=
  (diagCurve A B).baseChange ℚ

theorem diagQ_a₁ (A B : ℕ) : (diagQ A B).a₁ = 0 := by
  simp [diagQ, WeierstrassCurve.baseChange]

@[simp] theorem diagQ_a₂ (A B : ℕ) : (diagQ A B).a₂ = (A : ℚ) + B := by
  simp [diagQ, WeierstrassCurve.baseChange]

theorem diagQ_a₃ (A B : ℕ) : (diagQ A B).a₃ = 0 := by
  simp [diagQ, WeierstrassCurve.baseChange]

@[simp] theorem diagQ_a₄ (A B : ℕ) : (diagQ A B).a₄ = (A : ℚ) * B := by
  simp [diagQ, WeierstrassCurve.baseChange]

@[simp] theorem diagQ_a₆ (A B : ℕ) : (diagQ A B).a₆ = 0 := by
  simp [diagQ, WeierstrassCurve.baseChange]

scoped instance instIsCharNeTwoNFDiagQ (A B : ℕ) : (diagQ A B).IsCharNeTwoNF :=
  ⟨diagQ_a₁ A B, diagQ_a₃ A B⟩

theorem diagQ_equation_iff (A B : ℕ) (x y : ℚ) :
    (diagQ A B).toAffine.Equation x y ↔ y ^ 2 = x * (x + A) * (x + B) := by
  rw [(diagQ A B).toAffine.equation_iff, diagQ_a₁, diagQ_a₂, diagQ_a₃, diagQ_a₄, diagQ_a₆]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

theorem diagQ_Δ (A B : ℕ) :
    (diagQ A B).Δ = 16 * (A : ℚ) ^ 2 * (B : ℚ) ^ 2 * ((B : ℚ) - A) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈, diagQ_a₁, diagQ_a₂, diagQ_a₃, diagQ_a₄, diagQ_a₆]
  ring

theorem diagQ_isElliptic {A B : ℕ} (hA : 0 < A) (hAB : A < B) : (diagQ A B).IsElliptic := by
  rw [isElliptic_iff, diagQ_Δ, isUnit_iff_ne_zero]
  have hAq : (0 : ℚ) < A := Nat.cast_pos.mpr hA
  have hBq : (0 : ℚ) < B := Nat.cast_pos.mpr (hA.trans hAB)
  have hBA : (B : ℚ) - A ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hAB).ne'
  positivity

theorem diagQ_nonsingular_of_eq {A B : ℕ} (hA : 0 < A) (hAB : A < B) {x y : ℚ}
    (h : y ^ 2 = x * (x + A) * (x + B)) : (diagQ A B).toAffine.Nonsingular x y := by
  have := diagQ_isElliptic hA hAB
  exact Affine.equation_iff_nonsingular.mp ((diagQ_equation_iff A B x y).mpr h)

theorem diagQ_eval_f (A B : ℕ) (x : ℚ) :
    (diagQ A B).toAffine.f.eval x = x * (x + A) * (x + B) := by
  rw [Affine.eval_f, diagQ_a₂, diagQ_a₄, diagQ_a₆]; ring

theorem diagQ_f_zero (A B : ℕ) : (diagQ A B).toAffine.f.eval 0 = 0 := by
  rw [diagQ_eval_f]; ring

theorem diagQ_f_negA (A B : ℕ) : (diagQ A B).toAffine.f.eval (-(A : ℚ)) = 0 := by
  rw [diagQ_eval_f]; ring

theorem diagQ_f_negB (A B : ℕ) : (diagQ A B).toAffine.f.eval (-(B : ℚ)) = 0 := by
  rw [diagQ_eval_f]; ring

theorem diagQ_f_ne_zero {A B : ℕ} {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y)
    (hy : y ≠ 0) : (diagQ A B).toAffine.f.eval x ≠ 0 :=
  fun h0 ↦ pow_ne_zero 2 hy (by rw [(diagQ_equation_iff A B x y).mp hns.left, ← diagQ_eval_f, h0])

/-- Canonical `2`-torsion point `(0, 0)` on `diagQ A B`. -/
def diagPtA (A B : ℕ) (hA : 0 < A) (hAB : A < B) : (diagQ A B).toAffine.Point :=
  .some 0 0 (diagQ_nonsingular_of_eq hA hAB (by ring))

/-- Canonical `2`-torsion point `(-A, 0)` on `diagQ A B`. -/
def diagPtB (A B : ℕ) (hA : 0 < A) (hAB : A < B) : (diagQ A B).toAffine.Point :=
  .some (-(A : ℚ)) 0 (diagQ_nonsingular_of_eq hA hAB (by ring))

/-- Canonical `2`-torsion point `(-B, 0)` on `diagQ A B`. -/
def diagPtC (A B : ℕ) (hA : 0 < A) (hAB : A < B) : (diagQ A B).toAffine.Point :=
  .some (-(B : ℚ)) 0 (diagQ_nonsingular_of_eq hA hAB (by ring))

theorem diagPtA_def (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtA A B hA hAB = .some 0 0 (diagQ_nonsingular_of_eq hA hAB (by ring)) := by
  rw [diagPtA]

theorem diagPtB_def (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtB A B hA hAB = .some (-(A : ℚ)) 0 (diagQ_nonsingular_of_eq hA hAB (by ring)) := by
  rw [diagPtB]

theorem diagPtC_def (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtC A B hA hAB = .some (-(B : ℚ)) 0 (diagQ_nonsingular_of_eq hA hAB (by ring)) := by
  rw [diagPtC]

@[simp] theorem diagPtA_ne_zero (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtA A B hA hAB ≠ 0 := by
  rw [diagPtA_def]; exact Point.some_ne_zero _

@[simp] theorem diagPtB_ne_zero (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtB A B hA hAB ≠ 0 := by
  rw [diagPtB_def]; exact Point.some_ne_zero _

@[simp] theorem diagPtC_ne_zero (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtC A B hA hAB ≠ 0 := by
  rw [diagPtC_def]; exact Point.some_ne_zero _

theorem two_nsmul_diagPtA (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    2 • diagPtA A B hA hAB = 0 := by
  rw [diagPtA_def, two_nsmul, Point.add_self_of_Y_eq (by simp [negY])]

theorem two_nsmul_diagPtB (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    2 • diagPtB A B hA hAB = 0 := by
  rw [diagPtB_def, two_nsmul, Point.add_self_of_Y_eq (by simp [negY])]

theorem two_nsmul_diagPtC (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    2 • diagPtC A B hA hAB = 0 := by
  rw [diagPtC_def, two_nsmul, Point.add_self_of_Y_eq (by simp [negY])]

theorem diagPtA_ne_diagPtB (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtA A B hA hAB ≠ diagPtB A B hA hAB := by
  rw [diagPtA_def, diagPtB_def, Ne, Point.some.injEq]
  intro h
  have hA0 : (A : ℚ) = 0 := by linear_combination h.1
  exact absurd hA0 (Nat.cast_ne_zero.mpr hA.ne')

theorem diagPtA_ne_diagPtC (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtA A B hA hAB ≠ diagPtC A B hA hAB := by
  rw [diagPtA_def, diagPtC_def, Ne, Point.some.injEq]
  intro h
  have hB0 : (B : ℚ) = 0 := by linear_combination h.1
  exact absurd hB0 (Nat.cast_ne_zero.mpr (hA.trans hAB).ne')

theorem diagPtB_ne_diagPtC (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtB A B hA hAB ≠ diagPtC A B hA hAB := by
  rw [diagPtB_def, diagPtC_def, Ne, Point.some.injEq]
  intro h
  have hAB0 : (A : ℚ) = B := by linear_combination -h.1
  exact absurd hAB0 (Nat.cast_lt.mpr hAB).ne

theorem diagPtA_add_diagPtB (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagPtA A B hA hAB + diagPtB A B hA hAB = diagPtC A B hA hAB := by
  have hxne : (0 : ℚ) ≠ -(A : ℚ) := by
    intro h
    have hA0 : (A : ℚ) = 0 := by linear_combination h
    exact absurd hA0 (Nat.cast_ne_zero.mpr hA.ne')
  rw [diagPtA_def, diagPtB_def, diagPtC_def, Point.add_of_X_ne hxne, Point.some.injEq]
  have hsl : (diagQ A B).toAffine.slope 0 (-(A : ℚ)) 0 0 = 0 := by
    rw [Affine.slope_of_X_ne hxne]; ring
  refine ⟨?_, ?_⟩
  · simp only [addX, hsl, diagQ_a₁, diagQ_a₂]; ring
  · simp only [addY, addX, negAddY, negY, hsl, diagQ_a₁, diagQ_a₂, diagQ_a₃]; ring

theorem eq_zero_or_diagPt_of_two_nsmul_eq_zero {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    {P : (diagQ A B).toAffine.Point} (h2 : 2 • P = 0) :
    P = 0 ∨ P = diagPtA A B hA hAB ∨ P = diagPtB A B hA hAB ∨ P = diagPtC A B hA hAB := by
  cases P with
  | zero => exact Or.inl rfl
  | @some x y hns =>
    have hneg : Point.some x y hns = -Point.some x y hns :=
      eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using h2)
    rw [Point.neg_some, Point.some.injEq] at hneg
    have hy0 : y = 0 := by
      have := hneg.2
      simp only [negY, diagQ_a₁, diagQ_a₃] at this
      linear_combination (1 / 2 : ℚ) * this
    subst hy0
    have heq : x * (x + A) * (x + B) = 0 := by
      rw [← (diagQ_equation_iff A B x 0).mp hns.left]; ring
    rcases mul_eq_zero.mp heq with h12 | hxB
    · rcases mul_eq_zero.mp h12 with rfl | hxA
      · exact Or.inr (Or.inl (by rw [diagPtA_def]))
      · obtain rfl : x = -(A : ℚ) := by linear_combination hxA
        exact Or.inr (Or.inr (Or.inl (by rw [diagPtB_def])))
    · obtain rfl : x = -(B : ℚ) := by linear_combination hxB
      exact Or.inr (Or.inr (Or.inr (by rw [diagPtC_def])))

theorem diag_two_nsmul_of_eq {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (diagQ A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (diagQ A B).toAffine.Nonsingular x₂ y₂) (hy : y₁ ≠ 0)
    (hx : ((3 * x₁ ^ 2 + 2 * ((A : ℚ) + B) * x₁ + (A : ℚ) * B) / (2 * y₁)) ^ 2 -
      ((A : ℚ) + B) - 2 * x₁ = x₂)
    (hy' : -((3 * x₁ ^ 2 + 2 * ((A : ℚ) + B) * x₁ + (A : ℚ) * B) / (2 * y₁) *
      (x₂ - x₁) + y₁) = y₂) :
    2 • (Point.some x₁ y₁ h₁ : (diagQ A B).toAffine.Point) = .some x₂ y₂ h₂ := by
  have := diagQ_isElliptic hA hAB
  have hne : y₁ ≠ (diagQ A B).toAffine.negY x₁ y₁ := fun h ↦ hy (by
    simp only [negY, diagQ_a₁, diagQ_a₃] at h; linear_combination (1 / 2 : ℚ) * h)
  have hsl : (diagQ A B).toAffine.slope x₁ x₁ y₁ y₁ =
      (3 * x₁ ^ 2 + 2 * ((A : ℚ) + B) * x₁ + (A : ℚ) * B) / (2 * y₁) := by
    rw [Affine.slope_of_Y_ne rfl hne, diagQ_a₁, diagQ_a₂, diagQ_a₄, zero_mul, sub_zero,
      show y₁ - (diagQ A B).toAffine.negY x₁ y₁ = 2 * y₁ by
        simp only [negY, diagQ_a₁, diagQ_a₃]; ring]
  rw [two_nsmul, Point.add_self_of_Y_ne hne, Point.some.injEq]
  refine ⟨by simp only [addX, hsl, diagQ_a₁, diagQ_a₂]; linear_combination hx, ?_⟩
  simp only [addY, addX, negAddY, negY, hsl, diagQ_a₁, diagQ_a₂, diagQ_a₃]
  rw [show ((3 * x₁ ^ 2 + 2 * ((A : ℚ) + B) * x₁ + (A : ℚ) * B) / (2 * y₁)) ^ 2 + 0 * _ -
      ((A : ℚ) + B) - x₁ - x₁ = x₂ by linear_combination hx]
  linear_combination hy'

theorem diag_exists_two_nsmul_of_squares {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    {x₁ y₁ : ℚ} (hns₁ : (diagQ A B).toAffine.Nonsingular x₁ y₁)
    (hs₀ : IsSquare x₁) (hs₁ : IsSquare (x₁ + A)) (hs₂ : IsSquare (x₁ + B)) :
    ∃ R : (diagQ A B).toAffine.Point, 2 • R = .some x₁ y₁ hns₁ := by
  rcases hs₀ with ⟨r₀, hr₀_raw⟩; rcases hs₁ with ⟨r₁, hr₁_raw⟩; rcases hs₂ with ⟨r₂, hr₂_raw⟩
  have hr₀ : r₀ ^ 2 = x₁ := by linear_combination -hr₀_raw
  have hr₁ : r₁ ^ 2 = x₁ + A := by linear_combination -hr₁_raw
  have hr₂ : r₂ ^ 2 = x₁ + B := by linear_combination -hr₂_raw
  have heq : y₁ ^ 2 = x₁ * (x₁ + A) * (x₁ + B) := (diagQ_equation_iff A B x₁ y₁).mp hns₁.left
  have hy_sq : (r₀ * r₁ * r₂) ^ 2 = y₁ ^ 2 := by
    rw [heq]; calc (r₀ * r₁ * r₂) ^ 2 = r₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by ring
      _ = x₁ * (x₁ + A) * (x₁ + B) := by rw [hr₀, hr₁, hr₂]
  have hex_good : ∃ u₀ u₁ u₂ : ℚ,
      u₀ ^ 2 = x₁ ∧ u₁ ^ 2 = x₁ + A ∧ u₂ ^ 2 = x₁ + B ∧ u₀ * u₁ * u₂ = y₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h | h
    · exact ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, h⟩
    · exact ⟨-r₀, r₁, r₂, by linear_combination hr₀, hr₁, hr₂, by linear_combination -h⟩
  rcases hex_good with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hyprod⟩
  have hdouble : ∀ (v₀ v₁ v₂ : ℚ) (hv₀ : v₀ ^ 2 = x₁) (hv₁ : v₁ ^ 2 = x₁ + A)
      (hv₂ : v₂ ^ 2 = x₁ + B) (hvy : v₀ * v₁ * v₂ = y₁)
      (hvyR : (v₀ + v₁) * (v₀ + v₂) * (v₁ + v₂) ≠ 0),
      ∃ R : (diagQ A B).toAffine.Point, 2 • R = .some x₁ y₁ hns₁ := by
    intro v₀ v₁ v₂ hv₀ hv₁ hv₂ hvy hvyR
    have hA_eq : (A : ℚ) = v₁ ^ 2 - v₀ ^ 2 := by linear_combination -hv₁ + hv₀
    have hB_eq : (B : ℚ) = v₂ ^ 2 - v₀ ^ 2 := by linear_combination -hv₂ + hv₀
    have hnsR : (diagQ A B).toAffine.Nonsingular ((v₀ + v₁) * (v₀ + v₂))
        ((v₀ + v₁) * (v₀ + v₂) * (v₁ + v₂)) :=
      diagQ_nonsingular_of_eq hA hAB (by rw [hA_eq, hB_eq]; ring)
    have h2y : 2 * ((v₀ + v₁) * (v₀ + v₂) * (v₁ + v₂)) ≠ 0 := mul_ne_zero two_ne_zero hvyR
    have hsl_eq : (3 * ((v₀ + v₁) * (v₀ + v₂)) ^ 2 +
          2 * (v₁ ^ 2 - v₀ ^ 2 + (v₂ ^ 2 - v₀ ^ 2)) * ((v₀ + v₁) * (v₀ + v₂)) +
          (v₁ ^ 2 - v₀ ^ 2) * (v₂ ^ 2 - v₀ ^ 2)) /
          (2 * ((v₀ + v₁) * (v₀ + v₂) * (v₁ + v₂))) = v₀ + v₁ + v₂ := by
      rw [div_eq_iff h2y]; ring
    refine ⟨.some ((v₀ + v₁) * (v₀ + v₂)) ((v₀ + v₁) * (v₀ + v₂) * (v₁ + v₂)) hnsR,
      diag_two_nsmul_of_eq hA hAB hnsR hns₁ hvyR ?_ ?_⟩
    · rw [hA_eq, hB_eq, hsl_eq, ← hv₀]; ring
    · rw [hA_eq, hB_eq, hsl_eq, ← hv₀, ← hvy]; ring
  have hAq : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.trans hAB).ne'
  have hBA : (B : ℚ) - A ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hAB).ne'
  have hu01_ne : u₀ + u₁ ≠ 0 := fun h ↦ hAq (by
    linear_combination -hu₁ + hu₀ + (u₁ - u₀) * h)
  have hu02_ne : u₀ + u₂ ≠ 0 := fun h ↦ hBq (by
    linear_combination -hu₂ + hu₀ + (u₂ - u₀) * h)
  by_cases hu12 : u₁ + u₂ = 0
  · have hu0_zero : u₀ = 0 := by
      have hsq : u₂ ^ 2 - u₁ ^ 2 = 0 := by linear_combination (u₂ - u₁) * hu12
      exact absurd (by linear_combination -hu₂ + hu₁ + hsq : (B : ℚ) - A = 0) hBA
    have hu2'_ne : u₀ + -u₂ ≠ 0 := by
      rw [hu0_zero, zero_add, neg_ne_zero]; intro h0
      rw [hu0_zero] at hu₀; rw [h0] at hu₂
      exact hBq (by linear_combination -hu₂ + hu₀)
    have hu12'_ne : u₁ + -u₂ ≠ 0 := by
      intro h0
      have hu1_zero : u₁ = 0 := by linear_combination (1 / 2 : ℚ) * (hu12 + h0)
      rw [hu0_zero] at hu₀; rw [hu1_zero] at hu₁
      exact hAq (by linear_combination -hu₁ + hu₀)
    have hyprod' : u₀ * u₁ * (-u₂) = y₁ := by rw [hu0_zero] at hyprod ⊢; linarith
    exact hdouble u₀ u₁ (-u₂) hu₀ hu₁ (by linear_combination hu₂) hyprod'
      (mul_ne_zero (mul_ne_zero hu01_ne hu2'_ne) hu12'_ne)
  · exact hdouble u₀ u₁ u₂ hu₀ hu₁ hu₂ hyprod (mul_ne_zero (mul_ne_zero hu01_ne hu02_ne) hu12)

end DiagonalModel

/-! ### Diagonal 2-descent parity homomorphisms and valuation helpers -/

section DiagonalParity

theorem padicValRat_eq_of_split {p : ℕ} (hp : p.Prime) {q : ℚ} (e m : ℤ) (n : ℕ)
    (hm : m.natAbs % p ≠ 0) (hn : n % p ≠ 0) (hq : q = (p : ℚ) ^ e * (m / n)) :
    padicValRat p q = e := by
  have : Fact p.Prime := ⟨hp⟩
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hm (by simp [h])
  have hnq : ((n : ℤ) : ℚ) ≠ 0 := by simpa using fun h : n = 0 ↦ hn (by simp [h])
  have hzv : ∀ k : ℤ, k.natAbs % p ≠ 0 → padicValRat p (k : ℚ) = 0 := fun k hk ↦ by
    rw [padicValRat.of_int]; exact_mod_cast padicValInt.eq_zero_of_not_dvd fun hd ↦ hk
      (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hd))
  rw [hq, padicValRat.mul (zpow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))
    (div_ne_zero hmq (by simpa using hnq)), padicValRat.zpow, padicValRat.self hp.one_lt,
    show (m : ℚ) / n = m / (n : ℤ) by simp, padicValRat.div hmq hnq, hzv m hm, hzv n (by simpa)]
  ring

theorem not_isSquare_of_odd_padicValRat {p : ℕ} (hp : p.Prime) {q : ℚ}
    (e : ℤ) (he : e % 2 ≠ 0) (hval : padicValRat p q = e) : ¬ IsSquare q := by
  intro hsq
  obtain ⟨_, h⟩ := Rat.isSquare_iff_even_factorization.mp hsq
  obtain ⟨k, hk⟩ := hval ▸ h p hp
  omega

theorem isPrime_of_trial {n b : ℕ} (hn : 2 ≤ n) (hb : n < (b + 1) ^ 2)
    (h : ∀ m ∈ Finset.Icc 2 b, ¬ m ∣ n) : n.Prime := by_contra fun hnp ↦
  h _ (Finset.mem_Icc.mpr ⟨(Nat.minFac_prime (by omega)).two_le,
    by nlinarith [Nat.minFac_sq_le_self (by omega) hnp]⟩) (Nat.minFac_dvd n)

private lemma mul_zmod2_sq (f : ℚˣ →* Multiplicative (ZMod 2)) (u : ℚˣ) : f (u ^ 2) = 1 := by
  rw [map_pow, ← ofAdd_toAdd (f u), ← ofAdd_nsmul, nsmul_eq_mul]; simp [CharTwo.two_eq_zero]

private noncomputable def diagValHom (p : ℕ) (hp : p.Prime) :
    ℚˣ →* Multiplicative (ZMod 2) :=
  ⟨⟨fun u ↦ Multiplicative.ofAdd (padicValRat p (u : ℚ) : ZMod 2), by simp⟩, fun u v ↦ by
    have : Fact p.Prime := ⟨hp⟩
    simp only [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, Int.cast_add, ofAdd_add]⟩

private noncomputable def diagSgnHom : ℚˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if (u : ℚ) < 0 then 1 else 0)
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, ← ofAdd_add]
    congr 1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;>
      rcases lt_or_gt_of_ne v.ne_zero with hv | hv
    · simp only [hu, hv, ite_true, not_lt.mpr (mul_pos_of_neg_of_neg hu hv).le, ite_false, h11]
    · simp only [hu, ite_true, not_lt.mpr hv.le, ite_false, mul_neg_of_neg_of_pos hu hv, add_zero]
    · simp only [not_lt.mpr hu.le, hv, ite_false, ite_true, mul_neg_of_pos_of_neg hu hv, zero_add]
    · simp only [not_lt.mpr hu.le, not_lt.mpr hv.le, not_lt.mpr (mul_pos hu hv).le, ite_false,
        add_zero]

private lemma diagParity_root_of_root (A B : ℕ) (hA : 0 < A) (hAB : A < B)
    {r₁ r₂ : ℚ} (hr₁ : (diagQ A B).toAffine.f.eval r₁ = 0)
    (hr₂ : (diagQ A B).toAffine.f.eval r₂ = 0) (hns : (diagQ A B).toAffine.Nonsingular r₂ 0)
    (hne : r₂ - r₁ ≠ 0) (χ : ℚˣ →* Multiplicative (ZMod 2)) (hχ : ∀ u, χ (u ^ 2) = 1) :
    have := diagQ_isElliptic hA hAB
    descentParityHom (diagQ A B) (evalAtRoot (diagQ A B) hr₁) χ hχ (.some r₂ 0 hns) =
      Multiplicative.toAdd (χ (Units.mk0 (r₂ - r₁) hne)) := by
  have := diagQ_isElliptic hA hAB
  dsimp only
  rw [descentParityHom_some_of_eq _ _ χ hχ hns hr₂]; congr 2; ext
  change evalAtRoot (diagQ A B) hr₁ (AdjoinRoot.mk (diagQ A B).toAffine.f
    (Polynomial.C r₂ - Polynomial.X + (diagQ A B).toAffine.fCofactor r₂)) = r₂ - r₁
  rw [evalAtRoot_mk]
  have h0 := congrArg (Polynomial.eval r₁) ((diagQ A B).toAffine.fCofactor_mul_eq r₂)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hr₁, hr₂, sub_self, mul_eq_zero] at h0
  simp [h0.resolve_right fun h ↦ hne (by linear_combination -h)]

/-- Sign parity homomorphism at `x = 0` on `diagQ A B`. -/
noncomputable def diagS0 (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    (diagQ A B).toAffine.Point →+ ZMod 2 :=
  have := diagQ_isElliptic hA hAB
  descentParityHom (diagQ A B) (evalAtRoot (diagQ A B) (diagQ_f_zero A B))
    diagSgnHom (mul_zmod2_sq _)

/-- `p`-adic valuation parity homomorphism at `x = 0` on `diagQ A B`. -/
noncomputable def diagV0 (A B : ℕ) (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    (diagQ A B).toAffine.Point →+ ZMod 2 :=
  have := diagQ_isElliptic hA hAB
  descentParityHom (diagQ A B) (evalAtRoot (diagQ A B) (diagQ_f_zero A B))
    (diagValHom p hp) (mul_zmod2_sq _)

/-- `p`-adic valuation parity homomorphism at `x = -A` (`x + A`) on `diagQ A B`. -/
noncomputable def diagVA (A B : ℕ) (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    (diagQ A B).toAffine.Point →+ ZMod 2 :=
  have := diagQ_isElliptic hA hAB
  descentParityHom (diagQ A B) (evalAtRoot (diagQ A B) (diagQ_f_negA A B))
    (diagValHom p hp) (mul_zmod2_sq _)

/-- `p`-adic valuation parity homomorphism at `x = -B` (`x + B`) on `diagQ A B`. -/
noncomputable def diagVB (A B : ℕ) (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    (diagQ A B).toAffine.Point →+ ZMod 2 :=
  have := diagQ_isElliptic hA hAB
  descentParityHom (diagQ A B) (evalAtRoot (diagQ A B) (diagQ_f_negB A B))
    (diagValHom p hp) (mul_zmod2_sq _)

theorem diagS0_ptA (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagS0 A B hA hAB (diagPtA A B hA hAB) = 0 := by
  have := diagQ_isElliptic hA hAB
  have hd : 3 * (0 : ℚ) ^ 2 + 2 * (diagQ A B).a₂ * 0 + (diagQ A B).a₄ = (A : ℚ) * B := by
    simp only [diagQ_a₂, diagQ_a₄]; ring
  have hpos : (0 : ℚ) < A * B := mul_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr (hA.trans hAB))
  rw [diagS0, diagPtA_def,
    descentParityHom_evalAtRoot_self _ _ _ _ _ (hd.symm ▸ hpos.ne')]
  change (if (3 * (0 : ℚ) ^ 2 + 2 * (diagQ A B).a₂ * 0 + (diagQ A B).a₄) < 0 then
    (1 : ZMod 2) else 0) = 0
  rw [hd]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hpos.not_gt

theorem diagS0_ptB (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagS0 A B hA hAB (diagPtB A B hA hAB) = 1 := by
  have hneg : -(A : ℚ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr hA)
  have hne : -(A : ℚ) - 0 ≠ 0 := by rw [sub_zero]; exact hneg.ne
  rw [diagS0, diagPtB_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_zero A B) (diagQ_f_negA A B) _ hne]
  change (if -(A : ℚ) - 0 < 0 then (1 : ZMod 2) else 0) = 1
  rw [sub_zero]; exact ite_eq_left_iff.mpr fun h ↦ absurd hneg h

theorem diagS0_ptC (A B : ℕ) (hA : 0 < A) (hAB : A < B) :
    diagS0 A B hA hAB (diagPtC A B hA hAB) = 1 := by
  have hneg : -(B : ℚ) < 0 := neg_neg_of_pos (Nat.cast_pos.mpr (hA.trans hAB))
  have hne : -(B : ℚ) - 0 ≠ 0 := by rw [sub_zero]; exact hneg.ne
  rw [diagS0, diagPtC_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_zero A B) (diagQ_f_negB A B) _ hne]
  change (if -(B : ℚ) - 0 < 0 then (1 : ZMod 2) else 0) = 1
  rw [sub_zero]; exact ite_eq_left_iff.mpr fun h ↦ absurd hneg h

theorem diagS0_some_pos {A B : ℕ} (hA : 0 < A) (hAB : A < B) {x y : ℚ}
    (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0) (hx : 0 < x) :
    diagS0 A B hA hAB (.some x y hns) = 0 := by
  have := diagQ_isElliptic hA hAB
  have hfx := diagQ_f_ne_zero hns hy
  rw [diagS0, descentParityHom_evalAtRoot_of_ne _ _ _ _ hns hfx (by simpa using hx.ne')]
  change (if x - 0 < 0 then (1 : ZMod 2) else 0) = 0
  rw [sub_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt

theorem diagS0_some_neg {A B : ℕ} (hA : 0 < A) (hAB : A < B) {x y : ℚ}
    (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0) (hx : x < 0) :
    diagS0 A B hA hAB (.some x y hns) = 1 := by
  have := diagQ_isElliptic hA hAB
  have hfx := diagQ_f_ne_zero hns hy
  rw [diagS0, descentParityHom_evalAtRoot_of_ne _ _ _ _ hns hfx (by simpa using hx.ne)]
  change (if x - 0 < 0 then (1 : ZMod 2) else 0) = 1
  rw [sub_zero]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem diagV0_some_eq {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    diagV0 A B hA hAB p hp (.some x y hns) = (padicValRat p x : ZMod 2) := by
  have := diagQ_isElliptic hA hAB
  have hfx := diagQ_f_ne_zero hns hy
  have hx : x ≠ 0 := fun h ↦ hfx (by rw [diagQ_eval_f, h]; ring)
  rw [diagV0, descentParityHom_evalAtRoot_of_ne _ _ _ _ hns hfx (by simpa using hx)]
  simp [diagValHom]

theorem diagVA_some_eq {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    diagVA A B hA hAB p hp (.some x y hns) = (padicValRat p (x + A) : ZMod 2) := by
  have := diagQ_isElliptic hA hAB
  have hfx := diagQ_f_ne_zero hns hy
  have hxA : x + A ≠ 0 := fun h ↦ hfx (by rw [diagQ_eval_f, h]; ring)
  rw [diagVA, descentParityHom_evalAtRoot_of_ne _ _ _ _ hns hfx
    (by simpa [sub_neg_eq_add] using hxA)]
  simp [diagValHom, sub_neg_eq_add]

theorem diagVB_some_eq {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    diagVB A B hA hAB p hp (.some x y hns) = (padicValRat p (x + B) : ZMod 2) := by
  have := diagQ_isElliptic hA hAB
  have hfx := diagQ_f_ne_zero hns hy
  have hxB : x + B ≠ 0 := fun h ↦ hfx (by rw [diagQ_eval_f, h]; ring)
  rw [diagVB, descentParityHom_evalAtRoot_of_ne _ _ _ _ hns hfx
    (by simpa [sub_neg_eq_add] using hxB)]
  simp [diagValHom, sub_neg_eq_add]

theorem diagV0_some {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (e m : ℤ) (n : ℕ) (hx : x = (p : ℚ) ^ e * (m / n))
    (hm : m.natAbs % p ≠ 0 := by norm_num) (hn : n % p ≠ 0 := by norm_num) :
    diagV0 A B hA hAB p hp (.some x y hns) = (e : ZMod 2) := by
  rw [diagV0_some_eq hA hAB p hp hns hy, padicValRat_eq_of_split hp e m n hm hn hx]

theorem diagVA_some {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (e m : ℤ) (n : ℕ) (hx : x + A = (p : ℚ) ^ e * (m / n))
    (hm : m.natAbs % p ≠ 0 := by norm_num) (hn : n % p ≠ 0 := by norm_num) :
    diagVA A B hA hAB p hp (.some x y hns) = (e : ZMod 2) := by
  rw [diagVA_some_eq hA hAB p hp hns hy, padicValRat_eq_of_split hp e m n hm hn hx]

theorem diagVB_some {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {x y : ℚ} (hns : (diagQ A B).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (e m : ℤ) (n : ℕ) (hx : x + B = (p : ℚ) ^ e * (m / n))
    (hm : m.natAbs % p ≠ 0 := by norm_num) (hn : n % p ≠ 0 := by norm_num) :
    diagVB A B hA hAB p hp (.some x y hns) = (e : ZMod 2) := by
  rw [diagVB_some_eq hA hAB p hp hns hy, padicValRat_eq_of_split hp e m n hm hn hx]

theorem diagV0_ptA {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagV0 A B hA hAB p hp (diagPtA A B hA hAB) = (padicValRat p ((A : ℚ) * B) : ZMod 2) := by
  have := diagQ_isElliptic hA hAB
  have hd : 3 * (0 : ℚ) ^ 2 + 2 * (diagQ A B).a₂ * 0 + (diagQ A B).a₄ = (A : ℚ) * B := by
    simp only [diagQ_a₂, diagQ_a₄]; ring
  have hne : (A : ℚ) * B ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hA.ne') (Nat.cast_ne_zero.mpr (hA.trans hAB).ne')
  rw [diagV0, diagPtA_def, descentParityHom_evalAtRoot_self _ _ _ _ _ (hd.symm ▸ hne)]
  change (padicValRat p (3 * (0 : ℚ) ^ 2 + 2 * (diagQ A B).a₂ * 0 + (diagQ A B).a₄) : ZMod 2) = _
  rw [hd]

theorem diagV0_ptB {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagV0 A B hA hAB p hp (diagPtB A B hA hAB) = (padicValRat p (A : ℚ) : ZMod 2) := by
  have hne : -(A : ℚ) - 0 ≠ 0 := by rw [sub_zero, neg_ne_zero]; exact Nat.cast_ne_zero.mpr hA.ne'
  rw [diagV0, diagPtB_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_zero A B) (diagQ_f_negA A B) _ hne]
  have : Fact p.Prime := ⟨hp⟩
  change (padicValRat p (-(A : ℚ) - 0) : ZMod 2) = _
  rw [sub_zero, padicValRat.neg]

theorem diagVA_ptA {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagVA A B hA hAB p hp (diagPtA A B hA hAB) = (padicValRat p (A : ℚ) : ZMod 2) := by
  have hne : (0 : ℚ) - -(A : ℚ) ≠ 0 := by
    rw [sub_neg_eq_add, zero_add]; exact Nat.cast_ne_zero.mpr hA.ne'
  rw [diagVA, diagPtA_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_negA A B) (diagQ_f_zero A B) _ hne]
  change (padicValRat p ((0 : ℚ) - -(A : ℚ)) : ZMod 2) = _
  rw [sub_neg_eq_add, zero_add]

theorem diagVA_ptB {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagVA A B hA hAB p hp (diagPtB A B hA hAB) =
      (padicValRat p ((A : ℚ) * (A - B)) : ZMod 2) := by
  have := diagQ_isElliptic hA hAB
  have hd : 3 * (-(A : ℚ)) ^ 2 + 2 * (diagQ A B).a₂ * (-(A : ℚ)) + (diagQ A B).a₄ =
      (A : ℚ) * (A - B) := by
    simp only [diagQ_a₂, diagQ_a₄]; ring
  have hne : (A : ℚ) * (A - B) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hA.ne') (sub_ne_zero.mpr (Nat.cast_lt.mpr hAB).ne)
  rw [diagVA, diagPtB_def, descentParityHom_evalAtRoot_self _ _ _ _ _ (hd.symm ▸ hne)]
  change (padicValRat p
    (3 * (-(A : ℚ)) ^ 2 + 2 * (diagQ A B).a₂ * (-(A : ℚ)) + (diagQ A B).a₄) : ZMod 2) = _
  rw [hd]

theorem diagVB_ptA {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagVB A B hA hAB p hp (diagPtA A B hA hAB) = (padicValRat p (B : ℚ) : ZMod 2) := by
  have hne : (0 : ℚ) - -(B : ℚ) ≠ 0 := by
    rw [sub_neg_eq_add, zero_add]; exact Nat.cast_ne_zero.mpr (hA.trans hAB).ne'
  rw [diagVB, diagPtA_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_negB A B) (diagQ_f_zero A B) _ hne]
  change (padicValRat p ((0 : ℚ) - -(B : ℚ)) : ZMod 2) = _
  rw [sub_neg_eq_add, zero_add]

theorem diagVB_ptB {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime) :
    diagVB A B hA hAB p hp (diagPtB A B hA hAB) = (padicValRat p ((B : ℚ) - A) : ZMod 2) := by
  have hne : -(A : ℚ) - -(B : ℚ) ≠ 0 := by
    rw [sub_neg_eq_add, neg_add_eq_sub]; exact sub_ne_zero.mpr (Nat.cast_lt.mpr hAB).ne'
  rw [diagVB, diagPtB_def,
    diagParity_root_of_root A B hA hAB (diagQ_f_negB A B) (diagQ_f_negA A B) _ hne]
  change (padicValRat p (-(A : ℚ) - -(B : ℚ)) : ZMod 2) = _
  rw [sub_neg_eq_add, neg_add_eq_sub]

end DiagonalParity

/-! ### Torsion vanishing, matrix left-inverse lower bounds, and upper bounds -/

section RankCertificates

theorem diag_tor_vanish_of_six_nsmul_eq_zero {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (hsix : ∀ T : (diagQ A B).toAffine.Point, IsOfFinAddOrder T → (6 : ℕ) • T = 0)
    (φ : (diagQ A B).toAffine.Point →+ ZMod 2)
    (hptA : φ (diagPtA A B hA hAB) = 0) (hptB : φ (diagPtB A B hA hAB) = 0) :
    ∀ T : (diagQ A B).toAffine.Point, IsOfFinAddOrder T → φ T = 0 := by
  intro T hT
  have h2z : (2 : ℕ) • φ T = 0 := by rw [nsmul_eq_mul]; simp [CharTwo.two_eq_zero]
  have hφ3 : φ T = φ ((3 : ℕ) • T) := by
    rw [map_nsmul, show (3 : ℕ) • φ T = (2 : ℕ) • φ T + φ T by module, h2z, zero_add]
  have h23 : 2 • ((3 : ℕ) • T) = 0 := by
    rw [show 2 • ((3 : ℕ) • T) = (6 : ℕ) • T by module]; exact hsix T hT
  rw [hφ3]
  rcases eq_zero_or_diagPt_of_two_nsmul_eq_zero hA hAB h23 with h | h | h | h
  · rw [h, map_zero]
  · rw [h]; exact hptA
  · rw [h]; exact hptB
  · rw [h, ← diagPtA_add_diagPtB A B hA hAB, map_add, hptA, hptB, add_zero]

theorem diag_tor_vanish_z2z2 {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (htor : Nonempty (AddCommGroup.torsion (diagQ A B).toAffine.Point ≃+ ZMod 2 × ZMod 2))
    (φ : (diagQ A B).toAffine.Point →+ ZMod 2)
    (hptA : φ (diagPtA A B hA hAB) = 0) (hptB : φ (diagPtB A B hA hAB) = 0) :
    ∀ T : (diagQ A B).toAffine.Point, IsOfFinAddOrder T → φ T = 0 := by
  obtain ⟨e⟩ := htor
  refine diag_tor_vanish_of_six_nsmul_eq_zero hA hAB (fun T hT ↦ ?_) φ hptA hptB
  have h6e : (6 : ℕ) • e ⟨T, hT⟩ = 0 := by
    rcases e ⟨T, hT⟩ with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  have h6T : (6 : ℕ) • (⟨T, hT⟩ : AddCommGroup.torsion _) = 0 :=
    e.injective (by rw [map_nsmul, h6e, map_zero])
  exact congrArg Subtype.val h6T

theorem diag_tor_vanish_z2z6 {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (htor : Nonempty (AddCommGroup.torsion (diagQ A B).toAffine.Point ≃+ ZMod 2 × ZMod 6))
    (φ : (diagQ A B).toAffine.Point →+ ZMod 2)
    (hptA : φ (diagPtA A B hA hAB) = 0) (hptB : φ (diagPtB A B hA hAB) = 0) :
    ∀ T : (diagQ A B).toAffine.Point, IsOfFinAddOrder T → φ T = 0 := by
  obtain ⟨e⟩ := htor
  refine diag_tor_vanish_of_six_nsmul_eq_zero hA hAB (fun T hT ↦ ?_) φ hptA hptB
  have h6e : (6 : ℕ) • e ⟨T, hT⟩ = 0 := by
    rcases e ⟨T, hT⟩ with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  have h6T : (6 : ℕ) • (⟨T, hT⟩ : AddCommGroup.torsion _) = 0 :=
    e.injective (by rw [map_nsmul, h6e, map_zero])
  exact congrArg Subtype.val h6T

theorem diag_tor_vanish_z2z4 {A B : ℕ} (_hA : 0 < A) (_hAB : A < B)
    (htor : Nonempty (AddCommGroup.torsion (diagQ A B).toAffine.Point ≃+ ZMod 2 × ZMod 4))
    {T₂ T₂' R : (diagQ A B).toAffine.Point} (hT₂ : T₂ ≠ 0) (h2T₂ : 2 • T₂ = 0)
    (hT₂' : T₂' ≠ 0) (h2T₂' : 2 • T₂' = 0) (hne : T₂' ≠ T₂) (h2R : 2 • R = T₂)
    (φ : (diagQ A B).toAffine.Point →+ ZMod 2) (hT₂'_φ : φ T₂' = 0) (hR_φ : φ R = 0) :
    ∀ T : (diagQ A B).toAffine.Point, IsOfFinAddOrder T → φ T = 0 := by
  obtain ⟨e⟩ := htor
  have h4R : (4 : ℕ) • R = 0 := by
    rw [show (4 : ℕ) • R = 2 • (2 • R) by module, h2R, h2T₂]
  have hordT2 : addOrderOf T₂ = 2 := by
    have hd := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
      (addOrderOf_dvd_of_nsmul_eq_zero h2T₂)
    exact hd.resolve_left fun h1 ↦ by
      have h1T : (1 : ℕ) • T₂ = 0 := h1 ▸ addOrderOf_nsmul_eq_zero T₂
      rw [one_nsmul] at h1T; exact hT₂ h1T
  have hm : ∀ (n : ℕ) [NeZero n] (P : (diagQ A B).toAffine.Point) (_ : n • P = 0) (x y : ZMod n),
      (x + y).val • P = x.val • P + y.val • P := fun n _ P hP x y ↦ by
    rw [ZMod.val_add]; conv_rhs =>
      rw [← add_nsmul, ← Nat.div_add_mod (x.val + y.val) n, add_nsmul, mul_nsmul, hP,
        nsmul_zero, zero_add]
  let ψ : ZMod 2 × ZMod 4 →+ AddCommGroup.torsion (diagQ A B).toAffine.Point :=
    (AddMonoidHom.mk' (fun p : ZMod 2 × ZMod 4 ↦ p.1.val • T₂' + p.2.val • R) fun p q ↦ by
      rw [Prod.fst_add, Prod.snd_add, hm 2 T₂' h2T₂', hm 4 R h4R]; abel).codRestrict _
      fun p ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, by
        have h4T₂' : (4 : ℕ) • T₂' = 0 := by
          rw [show (4 : ℕ) • T₂' = 2 • (2 • T₂') by module, h2T₂', nsmul_zero]
        change (4 : ℕ) • (p.1.val • T₂' + p.2.val • R) = 0
        rw [nsmul_add, ← mul_nsmul, mul_comm p.1.val 4, mul_nsmul, h4T₂', nsmul_zero, zero_add,
          ← mul_nsmul, mul_comm p.2.val 4, mul_nsmul, h4R, nsmul_zero]⟩
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun ⟨a, b⟩ hab ↦ by
    have h0 : a.val • T₂' + b.val • R = 0 := congrArg Subtype.val hab
    have h2 : b.val • T₂ = 0 := by
      have := congrArg (2 • ·) h0
      rw [nsmul_add, ← mul_nsmul, mul_comm a.val 2, mul_nsmul, h2T₂', nsmul_zero, zero_add,
        ← mul_nsmul, mul_comm b.val 2, mul_nsmul, h2R] at this
      exact this
    have hb2 : b.val = 0 ∨ b.val = 2 := by
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h2
      rw [hordT2] at hdvd; have := b.val_lt; omega
    rcases hb2 with hb0 | hb2 <;>
      rcases (by have := a.val_lt; omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
    · exact Prod.ext (ZMod.val_injective 2 ha0) (ZMod.val_injective 4 hb0)
    · rw [hb0, zero_nsmul, add_zero, ha1, one_nsmul] at h0; exact absurd h0 hT₂'
    · rw [hb2, h2R, ha0, zero_nsmul, zero_add] at h0; exact absurd h0 hT₂
    · rw [hb2, h2R, ha1, one_nsmul] at h0
      have h_eq : T₂' = T₂ := eq_neg_of_add_eq_zero_left h0 |>.trans <|
        (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using h2T₂)).symm
      exact absurd h_eq hne
  have : Finite (AddCommGroup.torsion (diagQ A B).toAffine.Point) :=
    Finite.of_equiv _ e.symm.toEquiv
  intro T hT
  obtain ⟨⟨a, b⟩, hab⟩ :=
    ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, Nat.card_congr e.symm.toEquiv⟩).2
      ⟨T, hT⟩
  have hT_eq : T = a.val • T₂' + b.val • R := (congrArg Subtype.val hab).symm
  rw [hT_eq, map_add, map_nsmul, map_nsmul, hT₂'_φ, hR_φ, nsmul_zero, nsmul_zero, add_zero]

theorem le_finrank_of_zmod2_leftInv (W : WeierstrassCurve ℚ) [W.IsElliptic] {m r : ℕ}
    (ψ : Fin m → (W.toAffine.Point →+ ZMod 2)) (P : Fin r → W.toAffine.Point)
    (M : Matrix (Fin m) (Fin r) (ZMod 2)) (L : Matrix (Fin r) (Fin m) (ZMod 2))
    (htor : ∀ k : Fin m, ∀ T : W.toAffine.Point, IsOfFinAddOrder T → ψ k T = 0)
    (hval : ∀ k : Fin m, ∀ j : Fin r, ψ k (P j) = M k j)
    (hLM : L * M = 1) :
    r ≤ Module.finrank ℤ W.toAffine.Point := by
  let φ : Fin r → (W.toAffine.Point →+ ZMod 2) := fun i ↦
    AddMonoidHom.mk' (fun Q ↦ ∑ k : Fin m, if L i k = 1 then ψ k Q else 0) fun Q₁ Q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
  have htor' : ∀ i : Fin r, ∀ T : W.toAffine.Point, IsOfFinAddOrder T → φ i T = 0 := by
    intro i T hT
    change (∑ k : Fin m, if L i k = 1 then ψ k T else 0) = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs <;> simp [htor k T hT]
  have hφ_eval : ∀ i j : Fin r, φ i (P j) = (1 : Matrix (Fin r) (Fin r) (ZMod 2)) i j := by
    intro i j
    change (∑ k : Fin m, if L i k = 1 then ψ k (P j) else 0) = _
    rw [← hLM, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (L i k) with h0 | h1
    · simp [h0]
    · simp [h1, hval k j]
  refine le_finrank_of_parity_hom_of_torsion W φ P htor' fun v hv ↦ ?_
  ext i
  have hvi := hv i
  simpa [hφ_eval, Matrix.one_apply] using hvi

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem b2z_false : b2z false = 0 := by rw [b2z]; rfl
@[simp] theorem b2z_true : b2z true = 1 := by rw [b2z]; rfl

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

/-- Structural `Fin`-indexed boolean XOR fold for kernel `decide` matrix checks. -/
@[expose] def foldXor : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (foldXor fun i ↦ f i.castSucc) (f (Fin.last _))

theorem b2z_foldXor : ∀ {n : ℕ} (f : Fin n → Bool), b2z (foldXor f) = ∑ i : Fin n, b2z (f i)
  | 0, _ => by simp [foldXor]
  | n + 1, f => by
      rw [foldXor, b2z_xor, b2z_foldXor, Fin.sum_univ_castSucc]

theorem diag_finrank_ge_of_block_inv {A B : ℕ} (hA : 0 < A) (hAB : A < B) {m r : ℕ}
    (Φ : (diagQ A B).toAffine.Point →+ (Fin m → ZMod 2))
    (T₀ T₁ : (diagQ A B).toAffine.Point) (P : Fin r → (diagQ A B).toAffine.Point)
    (Tmat : Fin m → Fin 2 → Bool) (Pmat : Fin m → Fin r → Bool) (L : Fin r → Fin m → Bool)
    (hvanish : ∀ φ : (diagQ A B).toAffine.Point →+ ZMod 2,
      φ T₀ = 0 → φ T₁ = 0 → ∀ Q : (diagQ A B).toAffine.Point, IsOfFinAddOrder Q → φ Q = 0)
    (hT0 : ∀ k : Fin m, Φ T₀ k = b2z (Tmat k 0))
    (hT1 : ∀ k : Fin m, Φ T₁ k = b2z (Tmat k 1))
    (hP : ∀ k : Fin m, ∀ j : Fin r, Φ (P j) k = b2z (Pmat k j))
    (hLT : ∀ i : Fin r, ∀ c : Fin 2, foldXor (fun k : Fin m ↦ L i k && Tmat k c) = false)
    (hLP : ∀ i j : Fin r, foldXor (fun k : Fin m ↦ L i k && Pmat k j) = decide (i = j)) :
    r ≤ Module.finrank ℤ (diagQ A B).toAffine.Point := by
  have := diagQ_isElliptic hA hAB
  let φ : Fin r → ((diagQ A B).toAffine.Point →+ ZMod 2) := fun i ↦
    AddMonoidHom.mk' (fun Q ↦ ∑ k : Fin m, b2z (L i k) * Φ Q k) fun Q₁ Q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_add, Pi.add_apply, mul_add]
  have hφT0 : ∀ i : Fin r, φ i T₀ = 0 := fun i ↦ by
    change (∑ k : Fin m, b2z (L i k) * Φ T₀ k) = 0
    have hd := congrArg b2z (hLT i 0)
    rw [b2z_foldXor, b2z_false] at hd
    calc ∑ k : Fin m, b2z (L i k) * Φ T₀ k
        = ∑ k : Fin m, b2z (L i k) * b2z (Tmat k 0) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hT0 k]
      _ = ∑ k : Fin m, b2z (L i k && Tmat k 0) :=
            Finset.sum_congr rfl fun k _ ↦ (b2z_and _ _).symm
      _ = 0 := hd
  have hφT1 : ∀ i : Fin r, φ i T₁ = 0 := fun i ↦ by
    change (∑ k : Fin m, b2z (L i k) * Φ T₁ k) = 0
    have hd := congrArg b2z (hLT i 1)
    rw [b2z_foldXor, b2z_false] at hd
    calc ∑ k : Fin m, b2z (L i k) * Φ T₁ k
        = ∑ k : Fin m, b2z (L i k) * b2z (Tmat k 1) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hT1 k]
      _ = ∑ k : Fin m, b2z (L i k && Tmat k 1) :=
            Finset.sum_congr rfl fun k _ ↦ (b2z_and _ _).symm
      _ = 0 := hd
  have hφ_eval : ∀ i j : Fin r, φ i (P j) = (1 : Matrix (Fin r) (Fin r) (ZMod 2)) i j := by
    intro i j
    change (∑ k : Fin m, b2z (L i k) * Φ (P j) k) = _
    have hd := congrArg b2z (hLP i j)
    rw [b2z_foldXor] at hd
    have heq : (∑ k : Fin m, b2z (L i k) * Φ (P j) k) = b2z (decide (i = j)) := by
      calc ∑ k : Fin m, b2z (L i k) * Φ (P j) k
          = ∑ k : Fin m, b2z (L i k) * b2z (Pmat k j) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hP k j]
        _ = ∑ k : Fin m, b2z (L i k && Pmat k j) :=
              Finset.sum_congr rfl fun k _ ↦ (b2z_and _ _).symm
        _ = b2z (decide (i = j)) := hd
    rw [heq, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  refine le_finrank_of_parity_hom_of_torsion (diagQ A B) φ P
    (fun i Q hQ ↦ hvanish (φ i) (hφT0 i) (hφT1 i) Q hQ) fun v hv ↦ ?_
  ext i
  have hvi := hv i
  simpa [hφ_eval, Matrix.one_apply] using hvi

theorem eq_false_of_bool_leftInv {M k : ℕ} (b : Fin k → Bool)
    (H : Fin M → Fin k → Bool) (L : Fin k → Fin M → Bool)
    (hH : ∀ i : Fin M, ∑ j : Fin k, b2z (H i j) * b2z (b j) = 0)
    (hLH : ∀ i j : Fin k, foldXor (fun m : Fin M ↦ L i m && H m j) = decide (i = j)) :
    ∀ j : Fin k, b j = false := by
  intro i
  have h1 : ∑ m : Fin M, b2z (L i m) * ∑ j : Fin k, b2z (H m j) * b2z (b j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hH m, mul_zero]
  have h2 : ∑ j : Fin k, (∑ m : Fin M, b2z (L i m) * b2z (H m j)) * b2z (b j) = 0 := by
    calc ∑ j : Fin k, (∑ m : Fin M, b2z (L i m) * b2z (H m j)) * b2z (b j)
        = ∑ j : Fin k, ∑ m : Fin M, b2z (L i m) * (b2z (H m j) * b2z (b j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin M, ∑ j : Fin k, b2z (L i m) * (b2z (H m j) * b2z (b j)) := Finset.sum_comm
      _ = ∑ m : Fin M, b2z (L i m) * ∑ j : Fin k, b2z (H m j) * b2z (b j) :=
            Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := h1
  have hcoef : ∀ j : Fin k, (∑ m : Fin M, b2z (L i m) * b2z (H m j)) = if i = j then 1 else 0 :=
    fun j ↦ by
      have hd := congrArg b2z (hLH i j)
      rw [b2z_foldXor] at hd
      have hs : (∑ m : Fin M, b2z (L i m) * b2z (H m j)) = b2z (decide (i = j)) := by
        simpa only [← b2z_and] using hd
      rw [hs]; by_cases hij : i = j <;> simp [hij]
  simp only [hcoef, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    at h2
  cases hbi : b i
  · rfl
  · simp [hbi] at h2

theorem diag_finrank_le_of_ker {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    {m r : ℕ} (Φ : (diagQ A B).toAffine.Point →+ (Fin m → ZMod 2))
    (hmr : m ≤ r + 2)
    (hker : Φ.ker ≤ (nsmulAddMonoidHom (α := (diagQ A B).toAffine.Point) 2).range) :
    Module.finrank ℤ (diagQ A B).toAffine.Point ≤ r := by
  have := diagQ_isElliptic hA hAB
  have : AddGroup.FG (diagQ A B).toAffine.Point := (diagQ A B).toAffine.fg_point_of_numberField
  have hidx := AddSubgroup.index_range_nsmul_of_fg (diagQ A B).toAffine.Point 2
  have : Finite Φ.range := Finite.of_injective _ Subtype.val_injective
  let tor4 : (nsmulAddMonoidHom (α := (diagQ A B).toAffine.Point) 2).ker → Fin 4 := fun x ↦
    if x.1 = 0 then 0 else if x.1 = diagPtA A B hA hAB then 1
    else if x.1 = diagPtB A B hA hAB then 2 else 3
  have htor4_inj : Function.Injective tor4 := by
    intro x y hxy
    apply Subtype.ext
    rcases eq_zero_or_diagPt_of_two_nsmul_eq_zero hA hAB x.2 with hx | hx | hx | hx <;>
      rcases eq_zero_or_diagPt_of_two_nsmul_eq_zero hA hAB y.2 with hy | hy | hy | hy
    all_goals dsimp only [tor4] at hxy
    all_goals simp only [hx, hy, ↓reduceIte, diagPtA_ne_zero, diagPtB_ne_zero, diagPtC_ne_zero,
      (diagPtA_ne_diagPtB A B hA hAB).symm, (diagPtA_ne_diagPtC A B hA hAB).symm,
      (diagPtB_ne_diagPtC A B hA hAB).symm] at hxy
    all_goals first | exact hx.trans hy.symm | exact absurd hxy (by decide)
  have : Finite (nsmulAddMonoidHom (α := (diagQ A B).toAffine.Point) 2).ker :=
    Finite.of_injective tor4 htor4_inj
  let f : Fin 4 → (nsmulAddMonoidHom (α := (diagQ A B).toAffine.Point) 2).ker := fun
    | 0 => ⟨0, nsmul_zero 0⟩
    | 1 => ⟨diagPtA A B hA hAB, two_nsmul_diagPtA A B hA hAB⟩
    | 2 => ⟨diagPtB A B hA hAB, two_nsmul_diagPtB A B hA hAB⟩
    | 3 => ⟨diagPtC A B hA hAB, two_nsmul_diagPtC A B hA hAB⟩
  have hcard_ker : 4 ≤ Nat.card (nsmulAddMonoidHom (α := (diagQ A B).toAffine.Point) 2).ker := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f fun i j hij ↦ by
      have h' := congrArg (Subtype.val : _ → (diagQ A B).toAffine.Point) hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at h'
      all_goals first
        | rfl
        | exact absurd h' (diagPtA_ne_zero A B hA hAB).symm
        | exact absurd h' (diagPtB_ne_zero A B hA hAB).symm
        | exact absurd h' (diagPtC_ne_zero A B hA hAB).symm
        | exact absurd h' (diagPtA_ne_zero A B hA hAB)
        | exact absurd h' (diagPtB_ne_zero A B hA hAB)
        | exact absurd h' (diagPtC_ne_zero A B hA hAB)
        | exact absurd h' (diagPtA_ne_diagPtB A B hA hAB)
        | exact absurd h' (diagPtA_ne_diagPtC A B hA hAB)
        | exact absurd h' (diagPtB_ne_diagPtC A B hA hAB)
        | exact absurd h' (diagPtA_ne_diagPtB A B hA hAB).symm
        | exact absurd h' (diagPtA_ne_diagPtC A B hA hAB).symm
        | exact absurd h' (diagPtB_ne_diagPtC A B hA hAB).symm
  have hphi_le : Φ.ker.index ≤ 2 ^ m := by
    rw [AddSubgroup.index_ker]
    simpa only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using
      Nat.card_le_card_of_injective (Subtype.val : Φ.range → Fin m → ZMod 2) Subtype.val_injective
  have h2m : 2 ^ m ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) hmr
  have h2pow : 2 ^ Module.finrank ℤ (diagQ A B).toAffine.Point * 4 ≤ 2 ^ (r + 2) :=
    (Nat.mul_le_mul_left _ hcard_ker).trans
      (hidx.symm.trans_le ((AddSubgroup.index_antitone hker).trans (hphi_le.trans h2m)))
  rw [show 2 ^ (r + 2) = 2 ^ r * 4 by rw [pow_add]; ring] at h2pow
  by_contra hlt
  have hle : 2 ^ (r + 1) ≤ 2 ^ Module.finrank ℤ (diagQ A B).toAffine.Point :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have : 2 ^ (r + 1) * 4 ≤ 2 ^ r * 4 := le_trans (Nat.mul_le_mul_right 4 hle) h2pow
  have : 2 ^ (r + 1) ≤ 2 ^ r := Nat.le_of_mul_le_mul_right this (by decide)
  rw [pow_succ] at this
  have : 0 < 2 ^ r := by positivity
  omega

theorem finrank_eq_of_variableChange_diagQ {a b c d : ℚ} {A B : ℕ}
    (C : VariableChange ℚ) (hC : C • inducedCurve a b c d = diagQ A B)
    (r : ℕ) (hr : Module.finrank ℤ (diagQ A B).toAffine.Point = r) :
    Module.finrank ℤ (inducedCurve a b c d).toAffine.Point = r := by
  let g : (inducedCurve a b c d).toAffine.Point ≃+ (diagQ A B).toAffine.Point :=
    (Point.addEquivVariableChange _ C).symm.trans (by rw [hC])
  rw [g.toIntLinearEquiv.finrank_eq]; exact hr

theorem torsion_equiv_of_variableChange_diagQ {a b c d : ℚ} {A B : ℕ}
    (C : VariableChange ℚ) (hC : C • inducedCurve a b c d = diagQ A B) {k : ℕ}
    (htor : Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+
      ZMod 2 × ZMod k)) :
    Nonempty (AddCommGroup.torsion (diagQ A B).toAffine.Point ≃+ ZMod 2 × ZMod k) := by
  obtain ⟨e1⟩ := htor
  let g : (inducedCurve a b c d).toAffine.Point ≃+ (diagQ A B).toAffine.Point :=
    (Point.addEquivVariableChange _ C).symm.trans (by rw [hC])
  have hf : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
      (x : AddCommGroup.torsion X), f x.1 ∈ AddCommGroup.torsion Y := fun f x ↦
    let ⟨m, hm, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, h0, map_zero]⟩
  let e2 : AddCommGroup.torsion (diagQ A B).toAffine.Point ≃+
      AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point :=
    { toFun := fun x ↦ ⟨g.symm x.1, hf g.symm.toAddMonoidHom x⟩
      invFun := fun y ↦ ⟨g y.1, hf g.toAddMonoidHom y⟩
      left_inv := fun _ ↦ Subtype.ext (g.apply_symm_apply _)
      right_inv := fun _ ↦ Subtype.ext (g.symm_apply_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (g.symm.map_add _ _) }
  exact ⟨e2.trans e1⟩

theorem eq_false_of_bool_dot {M k : ℕ} (b : Fin k → Bool)
    (H : Fin M → Fin k → Bool) (v : Fin M → Bool) (j₀ : Fin k)
    (hH : ∀ i : Fin M, ∑ j : Fin k, b2z (H i j) * b2z (b j) = 0)
    (hvH : ∀ j : Fin k, foldXor (fun m : Fin M ↦ v m && H m j) = decide (j = j₀)) :
    b j₀ = false := by
  have h1 : ∑ m : Fin M, b2z (v m) * ∑ j : Fin k, b2z (H m j) * b2z (b j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [hH m, mul_zero]
  have h2 : ∑ j : Fin k, (∑ m : Fin M, b2z (v m) * b2z (H m j)) * b2z (b j) = 0 := by
    calc ∑ j : Fin k, (∑ m : Fin M, b2z (v m) * b2z (H m j)) * b2z (b j)
        = ∑ j : Fin k, ∑ m : Fin M, b2z (v m) * (b2z (H m j) * b2z (b j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin M, ∑ j : Fin k, b2z (v m) * (b2z (H m j) * b2z (b j)) := Finset.sum_comm
      _ = ∑ m : Fin M, b2z (v m) * ∑ j : Fin k, b2z (H m j) * b2z (b j) :=
            Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := h1
  have hcoef : ∀ j : Fin k,
      (∑ m : Fin M, b2z (v m) * b2z (H m j)) = if j₀ = j then 1 else 0 := fun j ↦ by
    have hd := congrArg b2z (hvH j)
    rw [b2z_foldXor] at hd
    have hs : (∑ m : Fin M, b2z (v m) * b2z (H m j)) = b2z (decide (j = j₀)) := by
      simpa only [← b2z_and] using hd
    rw [hs]; by_cases hij : j₀ = j <;> simp [hij, eq_comm]
  simp only [hcoef, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    at h2
  cases hb0 : b j₀
  · rfl
  · simp [hb0] at h2

end RankCertificates

/-! ### Kernel-decidable integer coordinate and prime-valuation evaluators -/

section KernelEvaluators

/-- Bounded prime-power peeling returning `(e, m)` with `n = p ^ e * m`. -/
@[expose] def peelP (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if p ≤ 1 then (0, n)
    else if n = 0 then (0, 0)
    else if n % p = 0 then
      let r := peelP p fuel (n / p)
      (r.1 + 1, r.2)
    else (0, n)

theorem peelP_eq (p : ℕ) : ∀ fuel n : ℕ, n = p ^ (peelP p fuel n).1 * (peelP p fuel n).2
  | 0, n => by simp [peelP]
  | fuel + 1, n => by
    dsimp only [peelP]
    split_ifs with hp hn hd
    · simp
    · simp [hn]
    · have ih := peelP_eq p fuel (n / p)
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      calc n = p * (n / p) := hmul.symm
        _ = p * (p ^ (peelP p fuel (n / p)).1 * (peelP p fuel (n / p)).2) := by
            conv_lhs => rw [ih]
        _ = p ^ ((peelP p fuel (n / p)).1 + 1) * (peelP p fuel (n / p)).2 := by
            rw [pow_succ']; ring
    · simp

/-- `p`-adic valuation parity of `num / den` computed via `peelP`. -/
@[expose] def ratValParity (p : ℕ) (num : ℤ) (den : ℕ) : Bool :=
  decide (((peelP p 256 num.natAbs).1 + (peelP p 256 den).1) % 2 = 1)

/-- Kernel-decidable check that `peelP` completely stripped all factors of `p` from `num` and
`den`. -/
@[expose] def checkRatVal (p : ℕ) (num : ℤ) (den : ℕ) : Bool :=
  decide (num ≠ 0 ∧ den ≠ 0 ∧
    (peelP p 256 num.natAbs).2 % p ≠ 0 ∧ (peelP p 256 den).2 % p ≠ 0)

private lemma natCast_zmod2_eq_b2z (n : ℕ) : (n : ZMod 2) = b2z (decide (n % 2 = 1)) := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

theorem padicValRat_parity_of_checkRatVal {p : ℕ} (hp : p.Prime) {num : ℤ} {den : ℕ}
    (hchk : checkRatVal p num den = true) :
    (padicValRat p ((num : ℚ) / (den : ℚ)) : ZMod 2) = b2z (ratValParity p num den) := by
  simp only [checkRatVal, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hnum0, hden0, hm1, hm2⟩
  set e₁ := (peelP p 256 num.natAbs).1
  set m₁ := (peelP p 256 num.natAbs).2
  set e₂ := (peelP p 256 den).1
  set m₂ := (peelP p 256 den).2
  have h1 : num.natAbs = p ^ e₁ * m₁ := peelP_eq p 256 num.natAbs
  have h2 : den = p ^ e₂ * m₂ := peelP_eq p 256 den
  let s : ℤ := if num < 0 then -1 else 1
  have hs_abs : (s * (m₁ : ℤ)).natAbs = m₁ := by
    have hs : s.natAbs = 1 := by dsimp only [s]; split_ifs <;> decide
    rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast]
  have hnum_eq : num = (p : ℤ) ^ e₁ * (s * (m₁ : ℤ)) := by
    have hsign : s * (num.natAbs : ℤ) = num := by
      dsimp only [s]; split_ifs with hlt <;> omega
    have h1z : (num.natAbs : ℤ) = (p : ℤ) ^ e₁ * (m₁ : ℤ) := by exact_mod_cast h1
    calc num = s * (num.natAbs : ℤ) := hsign.symm
      _ = s * ((p : ℤ) ^ e₁ * (m₁ : ℤ)) := by rw [h1z]
      _ = (p : ℤ) ^ e₁ * (s * (m₁ : ℤ)) := by ring
  have hq : (num : ℚ) / (den : ℚ) =
      (p : ℚ) ^ ((e₁ : ℤ) - (e₂ : ℤ)) * (((s * (m₁ : ℤ) : ℤ) : ℚ) / (m₂ : ℚ)) := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm2q : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hm2 (by simp [h0])
    have hnq : (num : ℚ) = (p : ℚ) ^ e₁ * ((s * (m₁ : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hnum_eq
    have hdq : (den : ℚ) = (p : ℚ) ^ e₂ * (m₂ : ℚ) := by exact_mod_cast h2
    rw [hnq, hdq, zpow_sub₀ hpq, zpow_natCast, zpow_natCast]
    field_simp [hpq, hm2q]
  have hval : padicValRat p ((num : ℚ) / (den : ℚ)) = (e₁ : ℤ) - (e₂ : ℤ) :=
    padicValRat_eq_of_split hp ((e₁ : ℤ) - (e₂ : ℤ)) (s * m₁) m₂ (by rwa [hs_abs]) hm2 hq
  rw [hval, ratValParity, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    sub_eq_add_neg, CharTwo.neg_eq, natCast_zmod2_eq_b2z e₁, natCast_zmod2_eq_b2z e₂, ← b2z_xor]
  congr 1
  change xor (decide (e₁ % 2 = 1)) (decide (e₂ % 2 = 1)) = decide ((e₁ + e₂) % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one e₁ with h₁ | h₁ <;>
    rcases Nat.mod_two_eq_zero_or_one e₂ with h₂ | h₂ <;>
    simp [Nat.add_mod, h₁, h₂]

theorem diagQ_nonsingular_of_ints {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    (xN yN : ℤ) (xD yD : ℕ) (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2) :
    (diagQ A B).toAffine.Nonsingular ((xN : ℚ) / xD) ((yN : ℚ) / yD) :=
  diagQ_nonsingular_of_eq hA hAB <| by
    have hxDq : (xD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hxD
    have hyDq : (yD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hyD
    have hq := congrArg (Int.cast : ℤ → ℚ) heq
    push_cast at hq; field_simp [hxDq, hyDq]; linear_combination hq

/-- Rational point on `diagQ A B` built from cleared integer coordinates `(xN / xD, yN / yD)`. -/
def ptOfInts (A B : ℕ) (hA : 0 < A) (hAB : A < B) (xN yN : ℤ) (xD yD : ℕ)
    (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2) :
    (diagQ A B).toAffine.Point :=
  .some ((xN : ℚ) / xD) ((yN : ℚ) / yD)
    (diagQ_nonsingular_of_ints hA hAB xN yN xD yD hxD hyD heq)

theorem diagS0_ptOfInts {A B : ℕ} (hA : 0 < A) (hAB : A < B)
    {xN yN : ℤ} {xD yD : ℕ} (hxN : xN ≠ 0) (hyN : yN ≠ 0) (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2) :
    diagS0 A B hA hAB (ptOfInts A B hA hAB xN yN xD yD hxD hyD heq) =
      b2z (decide (xN < 0)) := by
  have hyq : ((yN : ℚ) / yD) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hyN) (Nat.cast_ne_zero.mpr hyD)
  have hxDq : (0 : ℚ) < xD := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxD)
  rcases lt_or_gt_of_ne hxN with hxneg | hxpos
  · have hxlt : ((xN : ℚ) / xD) < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hxneg) hxDq
    rw [ptOfInts, diagS0_some_neg hA hAB _ hyq hxlt, decide_eq_true hxneg, b2z_true]
  · have hxgt : 0 < ((xN : ℚ) / xD) := div_pos (Int.cast_pos.mpr hxpos) hxDq
    rw [ptOfInts, diagS0_some_pos hA hAB _ hyq hxgt, decide_eq_false (not_lt.mpr hxpos.le),
      b2z_false]

theorem diagV0_ptOfInts {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {xN yN : ℤ} {xD yD : ℕ} (hyN : yN ≠ 0) (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2)
    (hchk : checkRatVal p xN xD = true) :
    diagV0 A B hA hAB p hp (ptOfInts A B hA hAB xN yN xD yD hxD hyD heq) =
      b2z (ratValParity p xN xD) := by
  have hyq : ((yN : ℚ) / yD) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hyN) (Nat.cast_ne_zero.mpr hyD)
  rw [ptOfInts, diagV0_some_eq hA hAB p hp _ hyq]
  exact padicValRat_parity_of_checkRatVal hp hchk

theorem diagVA_ptOfInts {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    {xN yN : ℤ} {xD yD : ℕ} (hyN : yN ≠ 0) (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2)
    (hchk : checkRatVal p (xN + (A : ℤ) * xD) xD = true) :
    diagVA A B hA hAB p hp (ptOfInts A B hA hAB xN yN xD yD hxD hyD heq) =
      b2z (ratValParity p (xN + (A : ℤ) * xD) xD) := by
  have hyq : ((yN : ℚ) / yD) ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hyN) (Nat.cast_ne_zero.mpr hyD)
  have hxDq : (xD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hxD
  have hsum : ((xN : ℚ) / xD) + (A : ℚ) = ((xN + (A : ℤ) * xD : ℤ) : ℚ) / xD := by
    push_cast; field_simp [hxDq]
  rw [ptOfInts, diagVA_some_eq hA hAB p hp _ hyq, hsum]
  exact padicValRat_parity_of_checkRatVal hp hchk

theorem diagV0_ptA_of_check {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    (hchk : checkRatVal p ((A : ℤ) * B) 1 = true) :
    diagV0 A B hA hAB p hp (diagPtA A B hA hAB) = b2z (ratValParity p ((A : ℤ) * B) 1) := by
  rw [diagV0_ptA, show (A : ℚ) * B = (((((A : ℤ) * B : ℤ) : ℚ) / ((1 : ℕ) : ℚ))) by
    push_cast; simp]
  exact padicValRat_parity_of_checkRatVal hp hchk

theorem diagVA_ptA_of_check {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    (hchk : checkRatVal p (A : ℤ) 1 = true) :
    diagVA A B hA hAB p hp (diagPtA A B hA hAB) = b2z (ratValParity p (A : ℤ) 1) := by
  rw [diagVA_ptA, show (A : ℚ) = (((A : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) by push_cast; simp]
  exact padicValRat_parity_of_checkRatVal hp hchk

theorem diagV0_ptB_of_check {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    (hchk : checkRatVal p (A : ℤ) 1 = true) :
    diagV0 A B hA hAB p hp (diagPtB A B hA hAB) = b2z (ratValParity p (A : ℤ) 1) := by
  rw [diagV0_ptB, show (A : ℚ) = (((A : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) by push_cast; simp]
  exact padicValRat_parity_of_checkRatVal hp hchk

theorem diagVA_ptB_of_check {A B : ℕ} (hA : 0 < A) (hAB : A < B) (p : ℕ) (hp : p.Prime)
    (hchk : checkRatVal p ((A : ℤ) * ((A : ℤ) - B)) 1 = true) :
    diagVA A B hA hAB p hp (diagPtB A B hA hAB) =
      b2z (ratValParity p ((A : ℤ) * ((A : ℤ) - B)) 1) := by
  rw [diagVA_ptB, show (A : ℚ) * (A - B) =
    ((((A : ℤ) * ((A : ℤ) - B) : ℤ) : ℚ) / ((1 : ℕ) : ℚ)) by push_cast; simp]
  exact padicValRat_parity_of_checkRatVal hp hchk

/-- Standard `2`-descent parity homomorphism with `diagS0` at index `0` and `s` prime-valuation
components (`diagV0` when `false`, `diagVA` when `true`) at indices `1 .. s`. -/
noncomputable def diagHom (A B : ℕ) (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime) :
    (diagQ A B).toAffine.Point →+ (Fin (s + 1) → ZMod 2) :=
  AddMonoidHom.pi fun k ↦ Fin.cases (diagS0 A B hA hAB)
    (fun i ↦ if (spec i).1 then diagVA A B hA hAB (spec i).2 (hpr i)
      else diagV0 A B hA hAB (spec i).2 (hpr i)) k

theorem diagHom_zero (A B : ℕ) (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime)
    (P : (diagQ A B).toAffine.Point) :
    diagHom A B hA hAB spec hpr P 0 = diagS0 A B hA hAB P := by
  simp [diagHom]

theorem diagHom_succ (A B : ℕ) (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime)
    (P : (diagQ A B).toAffine.Point) (i : Fin s) :
    diagHom A B hA hAB spec hpr P i.succ =
      if (spec i).1 then diagVA A B hA hAB (spec i).2 (hpr i) P
      else diagV0 A B hA hAB (spec i).2 (hpr i) P := by
  simp [diagHom]; cases (spec i).1 <;> rfl

/-- Boolean parity bit vector corresponding to `diagHom` at `ptOfInts`. -/
@[expose] def diagHomBit (A : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) (xN : ℤ) (xD : ℕ) :
    Fin (s + 1) → Bool :=
  Fin.cases (decide (xN < 0)) fun i ↦
    ratValParity (spec i).2 (if (spec i).1 then xN + (A : ℤ) * xD else xN) xD

/-- Decidable valuation guard for `diagHom_ptOfInts`. -/
@[expose] def diagHomCheck (A : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) (xN : ℤ) (xD : ℕ) : Bool :=
  decide (∀ i : Fin s,
    checkRatVal (spec i).2 (if (spec i).1 then xN + (A : ℤ) * xD else xN) xD = true)

theorem diagHom_ptOfInts {A B : ℕ} (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime)
    {xN yN : ℤ} {xD yD : ℕ} (hxN : xN ≠ 0) (hyN : yN ≠ 0) (hxD : xD ≠ 0) (hyD : yD ≠ 0)
    (heq : yN ^ 2 * (xD : ℤ) ^ 3 =
      xN * (xN + (A : ℤ) * xD) * (xN + (B : ℤ) * xD) * (yD : ℤ) ^ 2)
    (hchk : diagHomCheck A spec xN xD = true) :
    ∀ k : Fin (s + 1),
      diagHom A B hA hAB spec hpr (ptOfInts A B hA hAB xN yN xD yD hxD hyD heq) k =
        b2z (diagHomBit A spec xN xD k) := by
  simp only [diagHomCheck, decide_eq_true_eq] at hchk
  intro k
  induction k using Fin.cases with
  | zero =>
    rw [diagHom_zero, diagS0_ptOfInts hA hAB hxN hyN hxD hyD heq]; rfl
  | succ i =>
    rw [diagHom_succ]
    change (if (spec i).1 then diagVA _ _ _ _ _ _ _ else diagV0 _ _ _ _ _ _ _) =
      b2z (ratValParity (spec i).2 (if (spec i).1 then xN + (A : ℤ) * xD else xN) xD)
    have hci := hchk i
    cases hs : (spec i).1
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hci ⊢
      exact diagV0_ptOfInts hA hAB (spec i).2 (hpr i) hyN hxD hyD heq hci
    · simp only [hs, ↓reduceIte] at hci ⊢
      exact diagVA_ptOfInts hA hAB (spec i).2 (hpr i) hyN hxD hyD heq hci

/-- Boolean parity bit vector corresponding to `diagHom` at `diagPtA`. -/
@[expose] def diagHomBitA (A B : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) : Fin (s + 1) → Bool :=
  Fin.cases false fun i ↦
    ratValParity (spec i).2 (if (spec i).1 then (A : ℤ) else (A : ℤ) * B) 1

/-- Decidable valuation guard for `diagHom_ptA`. -/
@[expose] def diagHomCheckA (A B : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) : Bool :=
  decide (∀ i : Fin s,
    checkRatVal (spec i).2 (if (spec i).1 then (A : ℤ) else (A : ℤ) * B) 1 = true)

theorem diagHom_ptA {A B : ℕ} (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime)
    (hchk : diagHomCheckA A B spec = true) :
    ∀ k : Fin (s + 1),
      diagHom A B hA hAB spec hpr (diagPtA A B hA hAB) k = b2z (diagHomBitA A B spec k) := by
  simp only [diagHomCheckA, decide_eq_true_eq] at hchk
  intro k
  induction k using Fin.cases with
  | zero => rw [diagHom_zero, diagS0_ptA]; rfl
  | succ i =>
    rw [diagHom_succ]
    change (if (spec i).1 then diagVA _ _ _ _ _ _ _ else diagV0 _ _ _ _ _ _ _) =
      b2z (ratValParity (spec i).2 (if (spec i).1 then (A : ℤ) else (A : ℤ) * B) 1)
    have hci := hchk i
    cases hs : (spec i).1
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hci ⊢
      exact diagV0_ptA_of_check hA hAB (spec i).2 (hpr i) hci
    · simp only [hs, ↓reduceIte] at hci ⊢
      exact diagVA_ptA_of_check hA hAB (spec i).2 (hpr i) hci

/-- Boolean parity bit vector corresponding to `diagHom` at `diagPtB`. -/
@[expose] def diagHomBitB (A B : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) : Fin (s + 1) → Bool :=
  Fin.cases true fun i ↦
    ratValParity (spec i).2 (if (spec i).1 then (A : ℤ) * ((A : ℤ) - B) else (A : ℤ)) 1

/-- Decidable valuation guard for `diagHom_ptB`. -/
@[expose] def diagHomCheckB (A B : ℕ) {s : ℕ} (spec : Fin s → Bool × ℕ) : Bool :=
  decide (∀ i : Fin s,
    checkRatVal (spec i).2 (if (spec i).1 then (A : ℤ) * ((A : ℤ) - B) else (A : ℤ)) 1 = true)

theorem diagHom_ptB {A B : ℕ} (hA : 0 < A) (hAB : A < B) {s : ℕ}
    (spec : Fin s → Bool × ℕ) (hpr : ∀ i : Fin s, (spec i).2.Prime)
    (hchk : diagHomCheckB A B spec = true) :
    ∀ k : Fin (s + 1),
      diagHom A B hA hAB spec hpr (diagPtB A B hA hAB) k = b2z (diagHomBitB A B spec k) := by
  simp only [diagHomCheckB, decide_eq_true_eq] at hchk
  intro k
  induction k using Fin.cases with
  | zero => rw [diagHom_zero, diagS0_ptB]; rfl
  | succ i =>
    rw [diagHom_succ]
    change (if (spec i).1 then diagVA _ _ _ _ _ _ _ else diagV0 _ _ _ _ _ _ _) =
      b2z (ratValParity (spec i).2 (if (spec i).1 then (A : ℤ) * ((A : ℤ) - B) else (A : ℤ)) 1)
    have hci := hchk i
    cases hs : (spec i).1
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hci ⊢
      exact diagV0_ptB_of_check hA hAB (spec i).2 (hpr i) hci
    · simp only [hs, ↓reduceIte] at hci ⊢
      exact diagVA_ptB_of_check hA hAB (spec i).2 (hpr i) hci

theorem diag_two_nsmul_halfPtA {rA rB : ℕ} (hrA : 0 < rA) (hrB : rA < rB)
    (heq : (((rA : ℤ) * rB * ((rA : ℤ) + rB)) ^ 2 * ((1 : ℕ) : ℤ) ^ 3 : ℤ) =
      ((rA : ℤ) * rB) * (((rA : ℤ) * rB) + ((rA ^ 2 : ℕ) : ℤ) * 1) *
        (((rA : ℤ) * rB) + ((rB ^ 2 : ℕ) : ℤ) * 1) * ((1 : ℕ) : ℤ) ^ 2) :
    let hA0 : 0 < rA ^ 2 := pow_pos hrA 2
    let hAB : rA ^ 2 < rB ^ 2 := Nat.pow_lt_pow_left hrB (by decide)
    2 • ptOfInts (rA ^ 2) (rB ^ 2) hA0 hAB ((rA : ℤ) * rB)
        ((rA : ℤ) * rB * ((rA : ℤ) + rB)) 1 1 (by decide) (by decide) heq =
      diagPtA (rA ^ 2) (rB ^ 2) hA0 hAB := by
  intro hA0 hAB
  rw [ptOfInts, diagPtA_def]
  have hrAq : (0 : ℚ) < rA := Nat.cast_pos.mpr hrA
  have hrBq : (0 : ℚ) < rB := Nat.cast_pos.mpr (lt_trans hrA hrB)
  have hy_ne : (((((rA : ℤ) * rB * ((rA : ℤ) + rB)) : ℤ) : ℚ) / (1 : ℕ)) ≠ 0 := by
    push_cast; positivity
  refine diag_two_nsmul_of_eq hA0 hAB _ _ hy_ne ?_ ?_
  · push_cast
    have h1 : (3 * ((rA : ℚ) * rB) ^ 2 + 2 * ((rA : ℚ) ^ 2 + (rB : ℚ) ^ 2) * ((rA : ℚ) * rB) +
        (rA : ℚ) ^ 2 * (rB : ℚ) ^ 2) / (2 * ((rA : ℚ) * rB * ((rA : ℚ) + rB))) =
        (rA : ℚ) + rB := by
      rw [div_eq_iff (by positivity)]; ring
    rw [div_one, div_one, h1]; ring
  · push_cast
    have h1 : (3 * ((rA : ℚ) * rB) ^ 2 + 2 * ((rA : ℚ) ^ 2 + (rB : ℚ) ^ 2) * ((rA : ℚ) * rB) +
        (rA : ℚ) ^ 2 * (rB : ℚ) ^ 2) / (2 * ((rA : ℚ) * rB * ((rA : ℚ) + rB))) =
        (rA : ℚ) + rB := by
      rw [div_eq_iff (by positivity)]; ring
    rw [div_one, div_one, h1]; ring

end KernelEvaluators

end Papers.arxiv_2105_07293

end
