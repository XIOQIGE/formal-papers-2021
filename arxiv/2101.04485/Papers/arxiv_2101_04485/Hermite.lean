module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Polynomial Input Interpolation and $C^1$ Interface Gluing

Formalization of the polynomial input interpolation schemes (degrees $0$, $2$, and $3$) and
macro-step $C^1$ interface gluing used in the IFOSMONDI-JFM co-simulation method of
Yohan Eguillon, Bruno Lacabanne, and Damien Tromeur-Dervout,
*IFOSMONDI Co-simulation Algorithm with Jacobian-Free Methods in PETSc* (`arXiv:2101.04485`).

## Main declarations

- **Case 1 (Moving on) quadratic interpolant**:
  `Papers.«arxiv-2101.04485».movingOnPoly`, `Papers.«arxiv-2101.04485».movingOnPoly_natDegree_le`,
  `Papers.«arxiv-2101.04485».movingOnPoly_eval_left`,
  `Papers.«arxiv-2101.04485».movingOnPoly_deriv_eval_left`,
  `Papers.«arxiv-2101.04485».hasDerivAt_movingOnPoly_eval_left`,
  `Papers.«arxiv-2101.04485».movingOnPoly_eval_right`,
  `Papers.«arxiv-2101.04485».movingOnPoly_unique`,
  `Papers.«arxiv-2101.04485».movingOnPoly_eval_midpoint`,
  `Papers.«arxiv-2101.04485».abs_movingOnPoly_eval_sub_le`.
- **Case 2.1 (Step replay) cubic Hermite interpolant**:
  `Papers.«arxiv-2101.04485».hermiteH00`, `Papers.«arxiv-2101.04485».hermiteH10`,
  `Papers.«arxiv-2101.04485».hermiteH01`, `Papers.«arxiv-2101.04485».hermiteH11`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_natDegree_le`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_eval_left`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_deriv_eval_left`,
  `Papers.«arxiv-2101.04485».hasDerivAt_cubicHermitePoly_eval_left`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_eval_right`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_deriv_eval_right`,
  `Papers.«arxiv-2101.04485».hasDerivAt_cubicHermitePoly_eval_right`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_unique`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_of_natDegree_le_three`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_const`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_eval_affine_right`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_deriv_eval_affine_right`.
- **Case 3 (First step) degree-0 and degree-2 interpolants**:
  `Papers.«arxiv-2101.04485».firstStepInitPoly`,
  `Papers.«arxiv-2101.04485».firstStepInitPoly_natDegree_le`,
  `Papers.«arxiv-2101.04485».firstStepInitPoly_eval`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_natDegree_le`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_eval_left`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_eval_right`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_deriv_eval_right`,
  `Papers.«arxiv-2101.04485».hasDerivAt_firstStepReplayPoly_eval_right`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_unique`.
- **Vector-valued interpolants and $C^1$ piecewise gluing**:
  `Papers.«arxiv-2101.04485».movingOnVec`, `Papers.«arxiv-2101.04485».cubicHermiteVec`,
  `Papers.«arxiv-2101.04485».firstStepInitVec`, `Papers.«arxiv-2101.04485».firstStepReplayVec`,
  `Papers.«arxiv-2101.04485».hasDerivAt_piecewise_of_match`,
  `Papers.«arxiv-2101.04485».contDiff_one_piecewise_of_match`,
  `Papers.«arxiv-2101.04485».contDiff_one_glue_cubicHermite_movingOn`,
  `Papers.«arxiv-2101.04485».contDiff_one_glue_cubicHermite_cubicHermite`.

## Source correspondence

- Section 3.1, Eq. (18): left $C^1$ continuity constraints at communication times,
  formalized by `Papers.«arxiv-2101.04485».hasDerivAt_piecewise_of_match`,
  `Papers.«arxiv-2101.04485».contDiff_one_piecewise_of_match`,
  `Papers.«arxiv-2101.04485».contDiff_one_glue_cubicHermite_movingOn`, and
  `Papers.«arxiv-2101.04485».contDiff_one_glue_cubicHermite_cubicHermite`.
- Section 3.1.1, Eq. (20): Case 1 quadratic polynomial satisfying
  $p(a) = u_0$, $p'(a) = d_0$, $p(b) = u_0$, formalized by
  `Papers.«arxiv-2101.04485».movingOnPoly`, `Papers.«arxiv-2101.04485».movingOnPoly_unique`, and
  `Papers.«arxiv-2101.04485».abs_movingOnPoly_eval_sub_le`.
- Section 3.1.2, Eq. (22): Subcase 2.1 cubic Hermite polynomial
  matching endpoint values and derivatives on $[a, b]$, formalized by
  `Papers.«arxiv-2101.04485».cubicHermitePoly`,
  `Papers.«arxiv-2101.04485».cubicHermitePoly_unique`, and
  `Papers.«arxiv-2101.04485».cubicHermitePoly_of_natDegree_le_three`.
- Section 3.1.3: Case 3 degree-0 initial constant polynomial and degree-2
  first-step replay polynomial, formalized by `Papers.«arxiv-2101.04485».firstStepInitPoly`,
  `Papers.«arxiv-2101.04485».firstStepReplayPoly`, and
  `Papers.«arxiv-2101.04485».firstStepReplayPoly_unique`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_04485

open Polynomial

public section

/-! ### Helper lemmas for degree-bounded polynomial expansion and uniqueness -/

private lemma poly_eq_sum_range_four_of_natDegree_le {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 + C (p.coeff 3) * X ^ 3 := by
  ext n
  rcases n with _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · have hlt : p.natDegree < k + 4 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma poly_eq_sum_range_three_of_natDegree_le {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have hlt : p.natDegree < k + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma poly_eq_zero_of_natDegree_le_two_left {q : ℝ[X]} {a b : ℝ} (hab : a ≠ b)
    (hdeg : q.natDegree ≤ 2) (h0 : q.eval a = 0) (hd0 : (derivative q).eval a = 0)
    (h1 : q.eval b = 0) : q = 0 := by
  have hq := poly_eq_sum_range_three_of_natDegree_le hdeg
  have h0' : q.coeff 0 + q.coeff 1 * a + q.coeff 2 * a ^ 2 = 0 := by
    have := h0
    rw [hq] at this
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow] using this
  have hd0' : q.coeff 1 + 2 * q.coeff 2 * a = 0 := by
    have := hd0
    rw [hq] at this
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_add, eval_mul,
      eval_C, eval_X] at this
    linarith
  have h1' : q.coeff 0 + q.coeff 1 * b + q.coeff 2 * b ^ 2 = 0 := by
    have := h1
    rw [hq] at this
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow] using this
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc2 : q.coeff 2 = 0 := by
    have hmul : q.coeff 2 * (b - a) ^ 2 = 0 := by
      calc q.coeff 2 * (b - a) ^ 2
          = (q.coeff 0 + q.coeff 1 * b + q.coeff 2 * b ^ 2) -
              (q.coeff 0 + q.coeff 1 * a + q.coeff 2 * a ^ 2) -
              (b - a) * (q.coeff 1 + 2 * q.coeff 2 * a) := by ring
        _ = 0 := by rw [h1', h0', hd0']; ring
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hba)
  have hc1 : q.coeff 1 = 0 := by
    rw [hc2] at hd0'
    linarith
  have hc0 : q.coeff 0 = 0 := by
    rw [hc2, hc1] at h0'
    linarith
  rw [hq, hc0, hc1, hc2]
  simp

private lemma poly_eq_zero_of_natDegree_le_three_hermite {q : ℝ[X]} {a b : ℝ} (hab : a ≠ b)
    (hdeg : q.natDegree ≤ 3) (h0 : q.eval a = 0) (hd0 : (derivative q).eval a = 0)
    (h1 : q.eval b = 0) (hd1 : (derivative q).eval b = 0) : q = 0 := by
  have hq := poly_eq_sum_range_four_of_natDegree_le hdeg
  have h0' : q.coeff 0 + q.coeff 1 * a + q.coeff 2 * a ^ 2 + q.coeff 3 * a ^ 3 = 0 := by
    have := h0
    rw [hq] at this
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow] using this
  have hd0' : q.coeff 1 + 2 * q.coeff 2 * a + 3 * q.coeff 3 * a ^ 2 = 0 := by
    have := hd0
    rw [hq] at this
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_add, eval_mul,
      eval_C, eval_X, eval_pow] at this
    linarith
  have h1' : q.coeff 0 + q.coeff 1 * b + q.coeff 2 * b ^ 2 + q.coeff 3 * b ^ 3 = 0 := by
    have := h1
    rw [hq] at this
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow] using this
  have hd1' : q.coeff 1 + 2 * q.coeff 2 * b + 3 * q.coeff 3 * b ^ 2 = 0 := by
    have := hd1
    rw [hq] at this
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_add, eval_mul,
      eval_C, eval_X, eval_pow] at this
    linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc3 : q.coeff 3 = 0 := by
    have hmul : q.coeff 3 * (b - a) ^ 3 = 0 := by
      calc q.coeff 3 * (b - a) ^ 3
          = (b - a) * (q.coeff 1 + 2 * q.coeff 2 * b + 3 * q.coeff 3 * b ^ 2) +
              (b - a) * (q.coeff 1 + 2 * q.coeff 2 * a + 3 * q.coeff 3 * a ^ 2) -
              2 * ((q.coeff 0 + q.coeff 1 * b + q.coeff 2 * b ^ 2 + q.coeff 3 * b ^ 3) -
                (q.coeff 0 + q.coeff 1 * a + q.coeff 2 * a ^ 2 + q.coeff 3 * a ^ 3)) := by ring
        _ = 0 := by rw [hd1', hd0', h1', h0']; ring
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 3 hba)
  have hc2 : q.coeff 2 = 0 := by
    have hmul : 2 * q.coeff 2 * (b - a) = 0 := by
      calc 2 * q.coeff 2 * (b - a)
          = (q.coeff 1 + 2 * q.coeff 2 * b + 3 * q.coeff 3 * b ^ 2) -
              (q.coeff 1 + 2 * q.coeff 2 * a + 3 * q.coeff 3 * a ^ 2) -
              3 * q.coeff 3 * (b ^ 2 - a ^ 2) := by ring
        _ = 0 := by rw [hd1', hd0', hc3]; ring
    have h2ba : 2 * (b - a) ≠ 0 := mul_ne_zero two_ne_zero hba
    have : q.coeff 2 * (2 * (b - a)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h2ba
  have hc1 : q.coeff 1 = 0 := by
    rw [hc3, hc2] at hd0'
    linarith
  have hc0 : q.coeff 0 = 0 := by
    rw [hc3, hc2, hc1] at h0'
    linarith
  rw [hq, hc0, hc1, hc2, hc3]
  simp

private lemma natDegree_C_mul_sub_C_pow_le (c a : ℝ) (k : ℕ) :
    (C c * (X - C a) ^ k).natDegree ≤ k := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (X - C a).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le X (C a)).trans ?_
    simp
  nlinarith

private lemma derivative_sub_C (a : ℝ) :
    derivative (X - C a) = (1 : ℝ[X]) := by
  simp

private lemma contDiff_poly_eval (p : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t : ℝ ↦ p.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    Polynomial.contDiff_aeval (𝕜 := ℝ) p m

/-! ### Section 1: Case 1 (Moving on) quadratic polynomial -/

/-- The Case 1 (Moving on) quadratic input interpolant on `[a, b]`,
`p(t) = u₀ + d₀ (t - a) - (d₀ / (b - a)) (t - a)²`, satisfying `p(a) = u₀`, `p'(a) = d₀`,
and `p(b) = u₀` whenever `a ≠ b`. -/
noncomputable def movingOnPoly (a b u₀ d₀ : ℝ) : ℝ[X] :=
  C u₀ + C d₀ * (X - C a) - C (d₀ / (b - a)) * (X - C a) ^ 2

/-- Unfolding identity for `movingOnPoly`. -/
theorem movingOnPoly_def (a b u₀ d₀ : ℝ) :
    movingOnPoly a b u₀ d₀ =
      C u₀ + C d₀ * (X - C a) - C (d₀ / (b - a)) * (X - C a) ^ 2 := by
  rfl

/-- Evaluation formula for `movingOnPoly`. -/
@[simp, grind =]
theorem movingOnPoly_eval (a b u₀ d₀ t : ℝ) :
    (movingOnPoly a b u₀ d₀).eval t =
      u₀ + d₀ * (t - a) - d₀ / (b - a) * (t - a) ^ 2 := by
  simp [movingOnPoly]

/-- Derivative evaluation formula for `movingOnPoly`. -/
@[simp, grind =]
theorem movingOnPoly_deriv_eval (a b u₀ d₀ t : ℝ) :
    (derivative (movingOnPoly a b u₀ d₀)).eval t =
      d₀ - 2 * (d₀ / (b - a)) * (t - a) := by
  simp only [movingOnPoly, derivative_sub, derivative_add, derivative_C, derivative_mul, zero_mul,
    zero_add, derivative_X, sub_zero, mul_one, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- The Case 1 quadratic interpolant has degree at most `2`. -/
theorem movingOnPoly_natDegree_le (a b u₀ d₀ : ℝ) :
    (movingOnPoly a b u₀ d₀).natDegree ≤ 2 := by
  rw [movingOnPoly_def]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_sub_C_pow_le _ _ 2))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (by simpa using natDegree_C_mul_sub_C_pow_le d₀ a 1 : _ ≤ 1).trans (by decide)

/-- The Case 1 quadratic interpolant matches `u₀` at the left endpoint `a`. -/
@[grind =]
theorem movingOnPoly_eval_left (a b u₀ d₀ : ℝ) :
    (movingOnPoly a b u₀ d₀).eval a = u₀ := by
  simp

/-- The algebraic derivative of `movingOnPoly` matches `d₀` at the left endpoint `a`. -/
@[grind =]
theorem movingOnPoly_deriv_eval_left (a b u₀ d₀ : ℝ) :
    (derivative (movingOnPoly a b u₀ d₀)).eval a = d₀ := by
  simp

/-- Analytic derivative of `movingOnPoly` at the left endpoint `a`. -/
theorem hasDerivAt_movingOnPoly_eval_left (a b u₀ d₀ : ℝ) :
    HasDerivAt (fun t ↦ (movingOnPoly a b u₀ d₀).eval t) d₀ a := by
  simpa using (movingOnPoly a b u₀ d₀).hasDerivAt a

/-- The Case 1 quadratic interpolant returns to `u₀` at the right endpoint `b` when `a ≠ b`. -/
theorem movingOnPoly_eval_right {a b : ℝ} (hab : a ≠ b) (u₀ d₀ : ℝ) :
    (movingOnPoly a b u₀ d₀).eval b = u₀ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [movingOnPoly_eval]
  field_simp [hba]
  ring

/-- Uniqueness of the Case 1 quadratic interpolant: any polynomial of degree at most `2`
matching `p(a) = u₀`, `p'(a) = d₀`, and `p(b) = u₀` with `a ≠ b` equals
`movingOnPoly a b u₀ d₀`. -/
theorem movingOnPoly_unique {p : ℝ[X]} {a b u₀ d₀ : ℝ} (hab : a ≠ b)
    (hdeg : p.natDegree ≤ 2) (h0 : p.eval a = u₀) (hd0 : (derivative p).eval a = d₀)
    (h1 : p.eval b = u₀) : p = movingOnPoly a b u₀ d₀ := by
  have hq : p - movingOnPoly a b u₀ d₀ = 0 := by
    refine poly_eq_zero_of_natDegree_le_two_left hab ?_ ?_ ?_ ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeg (movingOnPoly_natDegree_le a b u₀ d₀))
    · simp [h0]
    · simp [hd0]
    · simp [h1, movingOnPoly_eval_right hab]
  exact sub_eq_zero.mp hq

/-- Evaluation of `movingOnPoly` at the midpoint `(a + b) / 2`. -/
theorem movingOnPoly_eval_midpoint {a b : ℝ} (hab : a ≠ b) (u₀ d₀ : ℝ) :
    (movingOnPoly a b u₀ d₀).eval ((a + b) / 2) = u₀ + d₀ * (b - a) / 4 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [movingOnPoly_eval]
  field_simp [hba]
  ring

/-- Range overshoot bound for the Case 1 quadratic interpolant on `[a, b]`: for `a < b` and
`t ∈ [a, b]`, `|p(t) - u₀| ≤ |d₀| * (b - a) / 4`, attained at the midpoint `(a + b) / 2`. -/
theorem abs_movingOnPoly_eval_sub_le {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (u₀ d₀ : ℝ) :
    |(movingOnPoly a b u₀ d₀).eval t - u₀| ≤ |d₀| * (b - a) / 4 := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hfactor :
      (movingOnPoly a b u₀ d₀).eval t - u₀ = d₀ * ((t - a) * (b - t) / (b - a)) := by
    rw [movingOnPoly_eval]
    field_simp [hba_ne]
    ring
  rw [hfactor, abs_mul]
  have hnonneg : 0 ≤ (t - a) * (b - t) / (b - a) :=
    div_nonneg (mul_nonneg hta hbt) (le_of_lt hba_pos)
  rw [abs_of_nonneg hnonneg]
  have hprod : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    have hsq : 0 ≤ ((t - a) - (b - t)) ^ 2 := sq_nonneg _
    nlinarith
  have hdiv : (t - a) * (b - t) / (b - a) ≤ (b - a) / 4 := by
    rw [div_le_iff₀ hba_pos]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (abs_nonneg d₀)
  linarith

/-! ### Section 2: Case 2.1 (Step replay) cubic Hermite polynomial -/

/-- Cubic Hermite basis polynomial `H₀₀(s) = 2s³ - 3s² + 1` on `[0, 1]`. -/
noncomputable def hermiteH00 : ℝ[X] :=
  C 2 * X ^ 3 - C 3 * X ^ 2 + 1

/-- Cubic Hermite basis polynomial `H₁₀(s) = s³ - 2s² + s` on `[0, 1]`. -/
noncomputable def hermiteH10 : ℝ[X] :=
  X ^ 3 - C 2 * X ^ 2 + X

/-- Cubic Hermite basis polynomial `H₀₁(s) = -2s³ + 3s²` on `[0, 1]`. -/
noncomputable def hermiteH01 : ℝ[X] :=
  C (-2) * X ^ 3 + C 3 * X ^ 2

/-- Cubic Hermite basis polynomial `H₁₁(s) = s³ - s²` on `[0, 1]`. -/
noncomputable def hermiteH11 : ℝ[X] :=
  X ^ 3 - X ^ 2

/-- Unfolding identity for `hermiteH00`. -/
theorem hermiteH00_def : hermiteH00 = C 2 * X ^ 3 - C 3 * X ^ 2 + 1 := by rfl

/-- Unfolding identity for `hermiteH10`. -/
theorem hermiteH10_def : hermiteH10 = X ^ 3 - C 2 * X ^ 2 + X := by rfl

/-- Unfolding identity for `hermiteH01`. -/
theorem hermiteH01_def : hermiteH01 = C (-2) * X ^ 3 + C 3 * X ^ 2 := by rfl

/-- Unfolding identity for `hermiteH11`. -/
theorem hermiteH11_def : hermiteH11 = X ^ 3 - X ^ 2 := by rfl

@[simp, grind =]
theorem hermiteH00_eval (s : ℝ) : hermiteH00.eval s = 2 * s ^ 3 - 3 * s ^ 2 + 1 := by
  simp [hermiteH00]

@[simp, grind =]
theorem hermiteH10_eval (s : ℝ) : hermiteH10.eval s = s ^ 3 - 2 * s ^ 2 + s := by
  simp [hermiteH10]

@[simp, grind =]
theorem hermiteH01_eval (s : ℝ) : hermiteH01.eval s = -2 * s ^ 3 + 3 * s ^ 2 := by
  simp [hermiteH01]

@[simp, grind =]
theorem hermiteH11_eval (s : ℝ) : hermiteH11.eval s = s ^ 3 - s ^ 2 := by
  simp [hermiteH11]

@[simp, grind =]
theorem hermiteH00_deriv_eval (s : ℝ) :
    (derivative hermiteH00).eval s = 6 * s ^ 2 - 6 * s := by
  simp only [hermiteH00, derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_one, add_zero, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, derivative_X, mul_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

@[simp, grind =]
theorem hermiteH10_deriv_eval (s : ℝ) :
    (derivative hermiteH10).eval s = 3 * s ^ 2 - 4 * s + 1 := by
  simp only [hermiteH10, derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, derivative_X, mul_one,
    eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  ring

@[simp, grind =]
theorem hermiteH01_deriv_eval (s : ℝ) :
    (derivative hermiteH01).eval s = -6 * s ^ 2 + 6 * s := by
  simp only [hermiteH01, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, derivative_X, mul_one,
    eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

@[simp, grind =]
theorem hermiteH11_deriv_eval (s : ℝ) :
    (derivative hermiteH11).eval s = 3 * s ^ 2 - 2 * s := by
  simp only [hermiteH11, derivative_sub, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, derivative_X, mul_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X]

private lemma hermiteH00_natDegree_le : hermiteH00.natDegree ≤ 3 := by
  rw [hermiteH00_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by simp)
  · exact le_trans (Polynomial.natDegree_mul_le) (by simp)

private lemma hermiteH10_natDegree_le : hermiteH10.natDegree ≤ 3 := by
  rw [hermiteH10_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact le_trans (Polynomial.natDegree_mul_le) (by simp)

private lemma hermiteH01_natDegree_le : hermiteH01.natDegree ≤ 3 := by
  rw [hermiteH01_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by simp)
  · exact le_trans (Polynomial.natDegree_mul_le) (by simp)

private lemma hermiteH11_natDegree_le : hermiteH11.natDegree ≤ 3 := by
  rw [hermiteH11_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

/-- The Case 2.1 (Step replay) cubic Hermite interpolant on `[a, b]`, matching value `u₀` and
derivative `d₀` at `a`, and value `u₁` and derivative `d₁` at `b` whenever `a ≠ b`. -/
noncomputable def cubicHermitePoly (a b u₀ d₀ u₁ d₁ : ℝ) : ℝ[X] :=
  let s : ℝ[X] := C (b - a)⁻¹ * (X - C a)
  C u₀ * hermiteH00.comp s + C (d₀ * (b - a)) * hermiteH10.comp s +
    C u₁ * hermiteH01.comp s + C (d₁ * (b - a)) * hermiteH11.comp s

/-- Unfolding identity for `cubicHermitePoly`. -/
theorem cubicHermitePoly_def (a b u₀ d₀ u₁ d₁ : ℝ) :
    cubicHermitePoly a b u₀ d₀ u₁ d₁ =
      C u₀ * hermiteH00.comp (C (b - a)⁻¹ * (X - C a)) +
      C (d₀ * (b - a)) * hermiteH10.comp (C (b - a)⁻¹ * (X - C a)) +
      C u₁ * hermiteH01.comp (C (b - a)⁻¹ * (X - C a)) +
      C (d₁ * (b - a)) * hermiteH11.comp (C (b - a)⁻¹ * (X - C a)) := by
  rfl

/-- Evaluation formula for `cubicHermitePoly` in terms of the normalized coordinate
`s = (t - a) / (b - a)`. -/
theorem cubicHermitePoly_eval (a b u₀ d₀ u₁ d₁ t : ℝ) :
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval t =
      let s := (b - a)⁻¹ * (t - a)
      u₀ * (2 * s ^ 3 - 3 * s ^ 2 + 1) + d₀ * (b - a) * (s ^ 3 - 2 * s ^ 2 + s) +
        u₁ * (-2 * s ^ 3 + 3 * s ^ 2) + d₁ * (b - a) * (s ^ 3 - s ^ 2) := by
  simp [cubicHermitePoly, Polynomial.eval_comp]

/-- Derivative evaluation formula for `cubicHermitePoly`. -/
theorem cubicHermitePoly_deriv_eval (a b u₀ d₀ u₁ d₁ t : ℝ) :
    (derivative (cubicHermitePoly a b u₀ d₀ u₁ d₁)).eval t =
      let s := (b - a)⁻¹ * (t - a)
      (b - a)⁻¹ * (u₀ * (6 * s ^ 2 - 6 * s) + d₀ * (b - a) * (3 * s ^ 2 - 4 * s + 1) +
        u₁ * (-6 * s ^ 2 + 6 * s) + d₁ * (b - a) * (3 * s ^ 2 - 2 * s)) := by
  have hds : derivative (C (b - a)⁻¹ * (X - C a)) = C (b - a)⁻¹ := by
    simp
  simp only [cubicHermitePoly, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_comp, hds, eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    hermiteH00_deriv_eval, hermiteH10_deriv_eval, hermiteH01_deriv_eval, hermiteH11_deriv_eval]
  ring

/-- The cubic Hermite interpolant has degree at most `3`. -/
theorem cubicHermitePoly_natDegree_le (a b u₀ d₀ u₁ d₁ : ℝ) :
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).natDegree ≤ 3 := by
  rw [cubicHermitePoly_def]
  have hs : (C (b - a)⁻¹ * (X - C a)).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_sub_C_pow_le (b - a)⁻¹ a 1
  have hterm : ∀ (c : ℝ) (H : ℝ[X]), H.natDegree ≤ 3 →
      (C c * H.comp (C (b - a)⁻¹ * (X - C a))).natDegree ≤ 3 := by
    intro c H hH
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_comp_le).trans ?_
    nlinarith
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hterm _ _ hermiteH11_natDegree_le))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hterm _ _ hermiteH01_natDegree_le))
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (hterm _ _ hermiteH00_natDegree_le) (hterm _ _ hermiteH10_natDegree_le))

/-- The cubic Hermite interpolant matches `u₀` at the left endpoint `a`. -/
@[simp, grind =]
theorem cubicHermitePoly_eval_left (a b u₀ d₀ u₁ d₁ : ℝ) :
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval a = u₀ := by
  rw [cubicHermitePoly_eval]
  simp

/-- The algebraic derivative of `cubicHermitePoly` matches `d₀` at `a` when `a ≠ b`. -/
theorem cubicHermitePoly_deriv_eval_left {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    (derivative (cubicHermitePoly a b u₀ d₀ u₁ d₁)).eval a = d₀ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermitePoly_deriv_eval]
  simp only [sub_self, mul_zero]
  field_simp [hba]
  ring

/-- Analytic derivative of `cubicHermitePoly` at the left endpoint `a` when `a ≠ b`. -/
theorem hasDerivAt_cubicHermitePoly_eval_left {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    HasDerivAt (fun t ↦ (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval t) d₀ a := by
  simpa [cubicHermitePoly_deriv_eval_left hab] using
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).hasDerivAt a

/-- The cubic Hermite interpolant matches `u₁` at the right endpoint `b` when `a ≠ b`. -/
theorem cubicHermitePoly_eval_right {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval b = u₁ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermitePoly_eval]
  simp only [inv_mul_cancel₀ hba]
  ring

/-- The algebraic derivative of `cubicHermitePoly` matches `d₁` at `b` when `a ≠ b`. -/
theorem cubicHermitePoly_deriv_eval_right {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    (derivative (cubicHermitePoly a b u₀ d₀ u₁ d₁)).eval b = d₁ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [cubicHermitePoly_deriv_eval]
  dsimp only
  rw [inv_mul_cancel₀ hba]
  field_simp [hba]
  ring

/-- Analytic derivative of `cubicHermitePoly` at the right endpoint `b` when `a ≠ b`. -/
theorem hasDerivAt_cubicHermitePoly_eval_right {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : ℝ) :
    HasDerivAt (fun t ↦ (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval t) d₁ b := by
  simpa [cubicHermitePoly_deriv_eval_right hab] using
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).hasDerivAt b

/-- Uniqueness of the cubic Hermite interpolant: any polynomial of degree at most `3`
matching the four endpoint value and derivative constraints at distinct points `a ≠ b`
equals `cubicHermitePoly a b u₀ d₀ u₁ d₁`. -/
theorem cubicHermitePoly_unique {p : ℝ[X]} {a b u₀ d₀ u₁ d₁ : ℝ} (hab : a ≠ b)
    (hdeg : p.natDegree ≤ 3) (h0 : p.eval a = u₀) (hd0 : (derivative p).eval a = d₀)
    (h1 : p.eval b = u₁) (hd1 : (derivative p).eval b = d₁) :
    p = cubicHermitePoly a b u₀ d₀ u₁ d₁ := by
  have hq : p - cubicHermitePoly a b u₀ d₀ u₁ d₁ = 0 := by
    refine poly_eq_zero_of_natDegree_le_three_hermite hab ?_ ?_ ?_ ?_ ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeg (cubicHermitePoly_natDegree_le a b u₀ d₀ u₁ d₁))
    · simp [h0]
    · simp [hd0, cubicHermitePoly_deriv_eval_left hab]
    · simp [h1, cubicHermitePoly_eval_right hab]
    · simp [hd1, cubicHermitePoly_deriv_eval_right hab]
  exact sub_eq_zero.mp hq

/-- Exact reproduction of polynomials of degree at most `3` by cubic Hermite interpolation. -/
theorem cubicHermitePoly_of_natDegree_le_three {p : ℝ[X]} {a b : ℝ} (hab : a ≠ b)
    (hdeg : p.natDegree ≤ 3) :
    cubicHermitePoly a b (p.eval a) ((derivative p).eval a)
      (p.eval b) ((derivative p).eval b) = p :=
  (cubicHermitePoly_unique hab hdeg rfl rfl rfl rfl).symm

/-- Constant data `(c, 0, c, 0)` reproduces the constant polynomial `C c`. -/
theorem cubicHermitePoly_const {a b : ℝ} (hab : a ≠ b) (c : ℝ) :
    cubicHermitePoly a b c 0 c 0 = C c := by
  have hdeg : (C c : ℝ[X]).natDegree ≤ 3 := by simp
  exact (cubicHermitePoly_unique hab hdeg (by simp) (by simp) (by simp) (by simp)).symm

/-- Affine dependence of `cubicHermitePoly` on the right endpoint data `(u₁, d₁)`. -/
theorem cubicHermitePoly_eval_affine_right (a b u₀ d₀ u₁ d₁ t : ℝ) :
    (cubicHermitePoly a b u₀ d₀ u₁ d₁).eval t =
      (cubicHermitePoly a b u₀ d₀ 0 0).eval t +
        u₁ * hermiteH01.eval ((b - a)⁻¹ * (t - a)) +
        d₁ * (b - a) * hermiteH11.eval ((b - a)⁻¹ * (t - a)) := by
  simp only [cubicHermitePoly_eval, hermiteH01_eval, hermiteH11_eval]
  ring

/-- Affine dependence of the derivative of `cubicHermitePoly` on the right endpoint data
`(u₁, d₁)`. -/
theorem cubicHermitePoly_deriv_eval_affine_right (a b u₀ d₀ u₁ d₁ t : ℝ) :
    (derivative (cubicHermitePoly a b u₀ d₀ u₁ d₁)).eval t =
      (derivative (cubicHermitePoly a b u₀ d₀ 0 0)).eval t +
        (b - a)⁻¹ * u₁ * (derivative hermiteH01).eval ((b - a)⁻¹ * (t - a)) +
        (b - a)⁻¹ * (d₁ * (b - a)) * (derivative hermiteH11).eval ((b - a)⁻¹ * (t - a)) := by
  simp only [cubicHermitePoly_deriv_eval, hermiteH01_deriv_eval, hermiteH11_deriv_eval]
  ring

/-! ### Section 3: Case 3 (First step) degree-0 and degree-2 polynomials -/

/-- The initial first-step constant (degree `0`) input polynomial `p(t) = u₀`. -/
noncomputable def firstStepInitPoly (u₀ : ℝ) : ℝ[X] :=
  C u₀

/-- Unfolding identity for `firstStepInitPoly`. -/
theorem firstStepInitPoly_def (u₀ : ℝ) : firstStepInitPoly u₀ = C u₀ := by rfl

/-- The initial first-step polynomial has degree `0`. -/
@[simp, grind =]
theorem firstStepInitPoly_natDegree (u₀ : ℝ) : (firstStepInitPoly u₀).natDegree = 0 := by
  simp [firstStepInitPoly]

/-- The initial first-step polynomial has degree at most `0`. -/
theorem firstStepInitPoly_natDegree_le (u₀ : ℝ) : (firstStepInitPoly u₀).natDegree ≤ 0 := by
  simp

/-- Evaluation of `firstStepInitPoly` at any time `t`. -/
@[simp, grind =]
theorem firstStepInitPoly_eval (u₀ t : ℝ) : (firstStepInitPoly u₀).eval t = u₀ := by
  simp [firstStepInitPoly]

/-- The first-step replay quadratic polynomial on `[a, b]` without a left-derivative constraint:
`p(t) = u₁ + d₁ (t - b) + ((u₀ - u₁ + d₁ (b - a)) / (b - a)²) (t - b)²`, satisfying
`p(a) = u₀`, `p(b) = u₁`, and `p'(b) = d₁` whenever `a ≠ b`. -/
noncomputable def firstStepReplayPoly (a b u₀ u₁ d₁ : ℝ) : ℝ[X] :=
  C u₁ + C d₁ * (X - C b) + C ((u₀ - u₁ + d₁ * (b - a)) / (b - a) ^ 2) * (X - C b) ^ 2

/-- Unfolding identity for `firstStepReplayPoly`. -/
theorem firstStepReplayPoly_def (a b u₀ u₁ d₁ : ℝ) :
    firstStepReplayPoly a b u₀ u₁ d₁ =
      C u₁ + C d₁ * (X - C b) + C ((u₀ - u₁ + d₁ * (b - a)) / (b - a) ^ 2) * (X - C b) ^ 2 := by
  rfl

/-- Evaluation formula for `firstStepReplayPoly`. -/
@[simp, grind =]
theorem firstStepReplayPoly_eval (a b u₀ u₁ d₁ t : ℝ) :
    (firstStepReplayPoly a b u₀ u₁ d₁).eval t =
      u₁ + d₁ * (t - b) + (u₀ - u₁ + d₁ * (b - a)) / (b - a) ^ 2 * (t - b) ^ 2 := by
  simp [firstStepReplayPoly]

/-- Derivative evaluation formula for `firstStepReplayPoly`. -/
@[simp, grind =]
theorem firstStepReplayPoly_deriv_eval (a b u₀ u₁ d₁ t : ℝ) :
    (derivative (firstStepReplayPoly a b u₀ u₁ d₁)).eval t =
      d₁ + 2 * ((u₀ - u₁ + d₁ * (b - a)) / (b - a) ^ 2) * (t - b) := by
  simp only [firstStepReplayPoly, derivative_add, derivative_C, derivative_mul, zero_mul, zero_add,
    derivative_sub_C, mul_one, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    eval_add, eval_mul, eval_C, eval_sub, eval_X]
  ring

/-- The first-step replay polynomial has degree at most `2`. -/
theorem firstStepReplayPoly_natDegree_le (a b u₀ u₁ d₁ : ℝ) :
    (firstStepReplayPoly a b u₀ u₁ d₁).natDegree ≤ 2 := by
  rw [firstStepReplayPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_sub_C_pow_le _ _ 2))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (by simpa using natDegree_C_mul_sub_C_pow_le d₁ b 1 : _ ≤ 1).trans (by decide)

/-- The first-step replay polynomial matches `u₀` at the left endpoint `a` when `a ≠ b`. -/
theorem firstStepReplayPoly_eval_left {a b : ℝ} (hab : a ≠ b) (u₀ u₁ d₁ : ℝ) :
    (firstStepReplayPoly a b u₀ u₁ d₁).eval a = u₀ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [firstStepReplayPoly_eval]
  field_simp [hba]
  ring

/-- The first-step replay polynomial matches `u₁` at the right endpoint `b`. -/
@[grind =]
theorem firstStepReplayPoly_eval_right (a b u₀ u₁ d₁ : ℝ) :
    (firstStepReplayPoly a b u₀ u₁ d₁).eval b = u₁ := by
  simp

/-- The algebraic derivative of `firstStepReplayPoly` matches `d₁` at the right endpoint `b`. -/
@[grind =]
theorem firstStepReplayPoly_deriv_eval_right (a b u₀ u₁ d₁ : ℝ) :
    (derivative (firstStepReplayPoly a b u₀ u₁ d₁)).eval b = d₁ := by
  simp

/-- Analytic derivative of `firstStepReplayPoly` at the right endpoint `b`. -/
theorem hasDerivAt_firstStepReplayPoly_eval_right (a b u₀ u₁ d₁ : ℝ) :
    HasDerivAt (fun t ↦ (firstStepReplayPoly a b u₀ u₁ d₁).eval t) d₁ b := by
  simpa using (firstStepReplayPoly a b u₀ u₁ d₁).hasDerivAt b

/-- Uniqueness of the first-step replay polynomial: any polynomial of degree at most `2`
matching `p(a) = u₀`, `p(b) = u₁`, and `p'(b) = d₁` with `a ≠ b` equals
`firstStepReplayPoly a b u₀ u₁ d₁`. -/
theorem firstStepReplayPoly_unique {p : ℝ[X]} {a b u₀ u₁ d₁ : ℝ} (hab : a ≠ b)
    (hdeg : p.natDegree ≤ 2) (h0 : p.eval a = u₀) (h1 : p.eval b = u₁)
    (hd1 : (derivative p).eval b = d₁) : p = firstStepReplayPoly a b u₀ u₁ d₁ := by
  have hq : p - firstStepReplayPoly a b u₀ u₁ d₁ = 0 := by
    refine poly_eq_zero_of_natDegree_le_two_left hab.symm ?_ ?_ ?_ ?_
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeg (firstStepReplayPoly_natDegree_le a b u₀ u₁ d₁))
    · simp [h1]
    · simp [hd1]
    · simp [h0, firstStepReplayPoly_eval_left hab]
  exact sub_eq_zero.mp hq

/-! ### Section 4: Vector-valued interpolants and $C^1$ piecewise gluing -/

/-- Vector-valued Case 1 (Moving on) quadratic interpolant on `[a, b]`. -/
noncomputable def movingOnVec {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  fun t i ↦ (movingOnPoly a b (u₀ i) (d₀ i)).eval t

/-- Vector-valued Case 2.1 (Step replay) cubic Hermite interpolant on `[a, b]`. -/
noncomputable def cubicHermiteVec {n : ℕ} (a b : ℝ) (u₀ d₀ u₁ d₁ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  fun t i ↦ (cubicHermitePoly a b (u₀ i) (d₀ i) (u₁ i) (d₁ i)).eval t

/-- Vector-valued Case 3 initial constant (degree `0`) interpolant. -/
noncomputable def firstStepInitVec {n : ℕ} (u₀ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  fun t i ↦ (firstStepInitPoly (u₀ i)).eval t

/-- Vector-valued Case 3 first-step replay quadratic interpolant on `[a, b]`. -/
noncomputable def firstStepReplayVec {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  fun t i ↦ (firstStepReplayPoly a b (u₀ i) (u₁ i) (d₁ i)).eval t

@[simp, grind =]
theorem movingOnVec_apply {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    movingOnVec a b u₀ d₀ t i = (movingOnPoly a b (u₀ i) (d₀ i)).eval t := by
  rfl

@[simp, grind =]
theorem cubicHermiteVec_apply {n : ℕ} (a b : ℝ) (u₀ d₀ u₁ d₁ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    cubicHermiteVec a b u₀ d₀ u₁ d₁ t i =
      (cubicHermitePoly a b (u₀ i) (d₀ i) (u₁ i) (d₁ i)).eval t := by
  rfl

@[simp, grind =]
theorem firstStepInitVec_apply {n : ℕ} (u₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    firstStepInitVec u₀ t i = u₀ i := by
  simp [firstStepInitVec]

@[simp, grind =]
theorem firstStepReplayVec_apply {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    firstStepReplayVec a b u₀ u₁ d₁ t i =
      (firstStepReplayPoly a b (u₀ i) (u₁ i) (d₁ i)).eval t := by
  rfl

/-- `movingOnVec` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_movingOnVec {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (movingOnVec a b u₀ d₀) :=
  contDiff_pi.mpr fun i ↦ contDiff_poly_eval (movingOnPoly a b (u₀ i) (d₀ i)) ⊤

/-- `cubicHermiteVec` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_cubicHermiteVec {n : ℕ} (a b : ℝ) (u₀ d₀ u₁ d₁ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (cubicHermiteVec a b u₀ d₀ u₁ d₁) :=
  contDiff_pi.mpr fun i ↦ contDiff_poly_eval (cubicHermitePoly a b (u₀ i) (d₀ i) (u₁ i) (d₁ i)) ⊤

/-- `firstStepInitVec` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_firstStepInitVec {n : ℕ} (u₀ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (firstStepInitVec u₀) :=
  contDiff_pi.mpr fun i ↦ contDiff_poly_eval (firstStepInitPoly (u₀ i)) ⊤

/-- `firstStepReplayVec` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_firstStepReplayVec {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (firstStepReplayVec a b u₀ u₁ d₁) :=
  contDiff_pi.mpr fun i ↦ contDiff_poly_eval (firstStepReplayPoly a b (u₀ i) (u₁ i) (d₁ i)) ⊤

/-- Value of `movingOnVec` at the left endpoint `a`. -/
@[simp, grind =]
theorem movingOnVec_left {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) :
    movingOnVec a b u₀ d₀ a = u₀ := by
  ext i
  simp

/-- Value of `movingOnVec` at the right endpoint `b` when `a ≠ b`. -/
theorem movingOnVec_right {n : ℕ} {a b : ℝ} (hab : a ≠ b) (u₀ d₀ : Fin n → ℝ) :
    movingOnVec a b u₀ d₀ b = u₀ := by
  ext i
  exact movingOnPoly_eval_right hab (u₀ i) (d₀ i)

/-- Analytic derivative of `movingOnVec` at any time `t`. -/
theorem hasDerivAt_movingOnVec {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (movingOnVec a b u₀ d₀)
      (fun i ↦ (derivative (movingOnPoly a b (u₀ i) (d₀ i))).eval t) t :=
  hasDerivAt_pi.mpr fun i ↦ (movingOnPoly a b (u₀ i) (d₀ i)).hasDerivAt t

/-- Analytic derivative of `movingOnVec` at the left endpoint `a`. -/
theorem hasDerivAt_movingOnVec_left {n : ℕ} (a b : ℝ) (u₀ d₀ : Fin n → ℝ) :
    HasDerivAt (movingOnVec a b u₀ d₀) d₀ a :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_movingOnPoly_eval_left a b (u₀ i) (d₀ i)

/-- Value of `cubicHermiteVec` at the left endpoint `a`. -/
@[simp, grind =]
theorem cubicHermiteVec_left {n : ℕ} (a b : ℝ) (u₀ d₀ u₁ d₁ : Fin n → ℝ) :
    cubicHermiteVec a b u₀ d₀ u₁ d₁ a = u₀ := by
  ext i
  simp

/-- Value of `cubicHermiteVec` at the right endpoint `b` when `a ≠ b`. -/
theorem cubicHermiteVec_right {n : ℕ} {a b : ℝ} (hab : a ≠ b) (u₀ d₀ u₁ d₁ : Fin n → ℝ) :
    cubicHermiteVec a b u₀ d₀ u₁ d₁ b = u₁ := by
  ext i
  exact cubicHermitePoly_eval_right hab (u₀ i) (d₀ i) (u₁ i) (d₁ i)

/-- Analytic derivative of `cubicHermiteVec` at any time `t`. -/
theorem hasDerivAt_cubicHermiteVec {n : ℕ} (a b : ℝ) (u₀ d₀ u₁ d₁ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (cubicHermiteVec a b u₀ d₀ u₁ d₁)
      (fun i ↦ (derivative (cubicHermitePoly a b (u₀ i) (d₀ i) (u₁ i) (d₁ i))).eval t) t :=
  hasDerivAt_pi.mpr fun i ↦ (cubicHermitePoly a b (u₀ i) (d₀ i) (u₁ i) (d₁ i)).hasDerivAt t

/-- Analytic derivative of `cubicHermiteVec` at the left endpoint `a` when `a ≠ b`. -/
theorem hasDerivAt_cubicHermiteVec_left {n : ℕ} {a b : ℝ} (hab : a ≠ b)
    (u₀ d₀ u₁ d₁ : Fin n → ℝ) :
    HasDerivAt (cubicHermiteVec a b u₀ d₀ u₁ d₁) d₀ a :=
  hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_cubicHermitePoly_eval_left hab (u₀ i) (d₀ i) (u₁ i) (d₁ i)

/-- Analytic derivative of `cubicHermiteVec` at the right endpoint `b` when `a ≠ b`. -/
theorem hasDerivAt_cubicHermiteVec_right {n : ℕ} {a b : ℝ} (hab : a ≠ b)
    (u₀ d₀ u₁ d₁ : Fin n → ℝ) :
    HasDerivAt (cubicHermiteVec a b u₀ d₀ u₁ d₁) d₁ b :=
  hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_cubicHermitePoly_eval_right hab (u₀ i) (d₀ i) (u₁ i) (d₁ i)

/-- Value of `firstStepInitVec` at any time `t` equals `u₀`. -/
@[simp, grind =]
theorem firstStepInitVec_eval {n : ℕ} (u₀ : Fin n → ℝ) (t : ℝ) :
    firstStepInitVec u₀ t = u₀ := by
  ext i
  simp

/-- Analytic derivative of `firstStepInitVec` at any time `t` is `0`. -/
theorem hasDerivAt_firstStepInitVec {n : ℕ} (u₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (firstStepInitVec u₀) 0 t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa [firstStepInitVec, firstStepInitPoly] using (firstStepInitPoly (u₀ i)).hasDerivAt t

/-- Value of `firstStepReplayVec` at the left endpoint `a` when `a ≠ b`. -/
theorem firstStepReplayVec_left {n : ℕ} {a b : ℝ} (hab : a ≠ b) (u₀ u₁ d₁ : Fin n → ℝ) :
    firstStepReplayVec a b u₀ u₁ d₁ a = u₀ := by
  ext i
  exact firstStepReplayPoly_eval_left hab (u₀ i) (u₁ i) (d₁ i)

/-- Value of `firstStepReplayVec` at the right endpoint `b`. -/
@[simp, grind =]
theorem firstStepReplayVec_right {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) :
    firstStepReplayVec a b u₀ u₁ d₁ b = u₁ := by
  ext i
  simp

/-- Analytic derivative of `firstStepReplayVec` at any time `t`. -/
theorem hasDerivAt_firstStepReplayVec {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (firstStepReplayVec a b u₀ u₁ d₁)
      (fun i ↦ (derivative (firstStepReplayPoly a b (u₀ i) (u₁ i) (d₁ i))).eval t) t :=
  hasDerivAt_pi.mpr fun i ↦ (firstStepReplayPoly a b (u₀ i) (u₁ i) (d₁ i)).hasDerivAt t

/-- Analytic derivative of `firstStepReplayVec` at the right endpoint `b`. -/
theorem hasDerivAt_firstStepReplayVec_right {n : ℕ} (a b : ℝ) (u₀ u₁ d₁ : Fin n → ℝ) :
    HasDerivAt (firstStepReplayVec a b u₀ u₁ d₁) d₁ b :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_firstStepReplayPoly_eval_right a b (u₀ i) (u₁ i) (d₁ i)

/-- If two functions `f, g : ℝ → E` into a real normed space are differentiable at `t₀` with
matching values `f t₀ = g t₀` and matching derivatives `f' = g'` at `t₀`, then the piecewise
glued function `fun t ↦ if t < t₀ then f t else g t` has derivative `f'` at `t₀`. -/
theorem hasDerivAt_piecewise_of_match {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' : E} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g f' t₀) (hval : f t₀ = g t₀) :
    HasDerivAt (fun t ↦ if t < t₀ then f t else g t) f' t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hf_left : Filter.Tendsto (slope f t₀) (nhdsWithin t₀ (Set.Iio t₀)) (nhds f') :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
    refine hf_left.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < t₀ := Set.mem_Iio.mp ht
    have hnot : ¬ t₀ < t₀ := lt_irrefl t₀
    simp only [slope_def_module, hlt, hnot, ↓reduceIte, hval]
  · have hg_right : Filter.Tendsto (slope g t₀) (nhdsWithin t₀ (Set.Ioi t₀)) (nhds f') :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
    refine hg_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnot_t : ¬ t < t₀ := not_lt.mpr (le_of_lt (Set.mem_Ioi.mp ht))
    have hnot_t₀ : ¬ t₀ < t₀ := lt_irrefl t₀
    simp only [slope_def_module, hnot_t, hnot_t₀, ↓reduceIte]

/-- Piecewise $C^1$ gluing theorem: if `f, g : ℝ → E` are `ContDiff ℝ 1` on `ℝ` and agree in
both value and derivative at `t₀`, then `fun t ↦ if t < t₀ then f t else g t` is globally
`ContDiff ℝ 1` on `ℝ`. -/
theorem contDiff_one_piecewise_of_match {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f t₀ = g t₀) (hderiv : deriv f t₀ = deriv g t₀) :
    ContDiff ℝ 1 (fun t ↦ if t < t₀ then f t else g t) := by
  set h : ℝ → E := fun t ↦ if t < t₀ then f t else g t
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hderiv_eq : ∀ t, HasDerivAt h (if t < t₀ then deriv f t else deriv g t) t := by
    intro t
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · have hev : h =ᶠ[nhds t] f := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        have hslt : s < t₀ := Set.mem_Iio.mp hs
        simp [h, hslt]
      simpa [hlt] using (hfd t).hasDerivAt.congr_of_eventuallyEq hev
    · subst heq
      have hg' : HasDerivAt g (deriv f t) t := by
        rw [hderiv]
        exact (hgd t).hasDerivAt
      have h0 := hasDerivAt_piecewise_of_match (hfd t).hasDerivAt hg' hval
      simpa [h, lt_irrefl t, hderiv] using h0
    · have hev : h =ᶠ[nhds t] g := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        have hnot : ¬ s < t₀ := not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hs))
        simp [h, hnot]
      have hnot : ¬ t < t₀ := not_lt.mpr (le_of_lt hgt)
      simpa [hnot] using (hgd t).hasDerivAt.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv_eq t).differentiableAt, ?_⟩
  have hderiv_fun : deriv h = fun t ↦ if t ≤ t₀ then deriv f t else deriv g t := by
    ext t
    rw [(hderiv_eq t).deriv]
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · simp [hlt, le_of_lt hlt]
    · subst heq
      simp [hderiv]
    · have hnot_lt : ¬ t < t₀ := not_lt.mpr (le_of_lt hgt)
      have hnot_le : ¬ t ≤ t₀ := not_le.mpr hgt
      simp [hnot_lt, hnot_le]
  rw [hderiv_fun]
  exact Continuous.if_le hf.continuous_deriv_one hg.continuous_deriv_one
    continuous_id continuous_const fun t ht ↦ by subst ht; exact hderiv

/-- Gluing a cubic Hermite trajectory on `[t_prev, t_N]` with a Case 1 (Moving on) quadratic
trajectory on `[t_N, t_next]` at communication time `t_N` yields a globally `C^1` trajectory. -/
theorem contDiff_one_glue_cubicHermite_movingOn {n : ℕ} {t_prev t_N t_next : ℝ}
    (hprev : t_prev ≠ t_N) (u_prev d_prev u_N d_N : Fin n → ℝ) :
    ContDiff ℝ 1 (fun t ↦
      if t < t_N then cubicHermiteVec t_prev t_N u_prev d_prev u_N d_N t
      else movingOnVec t_N t_next u_N d_N t) := by
  refine contDiff_one_piecewise_of_match
    ((contDiff_cubicHermiteVec t_prev t_N u_prev d_prev u_N d_N).of_le le_top)
    ((contDiff_movingOnVec t_N t_next u_N d_N).of_le le_top) ?_ ?_
  · rw [cubicHermiteVec_right hprev, movingOnVec_left]
  · rw [(hasDerivAt_cubicHermiteVec_right hprev u_prev d_prev u_N d_N).deriv,
      (hasDerivAt_movingOnVec_left t_N t_next u_N d_N).deriv]

/-- Gluing two adjacent cubic Hermite trajectories across communication time `t_N` yields a
globally `C^1` trajectory. -/
theorem contDiff_one_glue_cubicHermite_cubicHermite {n : ℕ} {t_prev t_N t_next : ℝ}
    (hprev : t_prev ≠ t_N) (hnext : t_N ≠ t_next)
    (u_prev d_prev u_N d_N u_next d_next : Fin n → ℝ) :
    ContDiff ℝ 1 (fun t ↦
      if t < t_N then cubicHermiteVec t_prev t_N u_prev d_prev u_N d_N t
      else cubicHermiteVec t_N t_next u_N d_N u_next d_next t) := by
  refine contDiff_one_piecewise_of_match
    ((contDiff_cubicHermiteVec t_prev t_N u_prev d_prev u_N d_N).of_le le_top)
    ((contDiff_cubicHermiteVec t_N t_next u_N d_N u_next d_next).of_le le_top) ?_ ?_
  · rw [cubicHermiteVec_right hprev, cubicHermiteVec_left]
  · rw [(hasDerivAt_cubicHermiteVec_right hprev u_prev d_prev u_N d_N).deriv,
      (hasDerivAt_cubicHermiteVec_left hnext u_N d_N u_next d_next).deriv]

end

end Papers.arxiv_2101_04485
