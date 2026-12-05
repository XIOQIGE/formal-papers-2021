module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cell-Normalized Shifted Legendre Modal Basis, Petrov–Galerkin Mass Matrix, and Shu–Osher RK

Exact $L^2$ normalization of shifted Legendre polynomials on `[0, 1]`, the cell-normalized
orthonormal polynomial basis on `[a, b]` with modal reconstruction, $L^2$ projection, exact
polynomial reproduction, Parseval identity, and Bessel contractivity, the time-dependent
Petrov–Galerkin shifted Gram matrix $A_j(t)$ linking reference-cell trial functions and adjoint
test functions (lower triangularity, closed-form diagonal and determinant, unconditional
invertibility, and basis transmission identities), and explicit Shu–Osher Runge–Kutta tableaus with
recursive effective quadrature weights under standard Lean axioms.

## Main declarations

* `integral_shiftedLegendreReal_sq`, `integral_shiftedLegendreReal_mul`: unit-interval $L^2$ norm
  and orthogonality pairing of `Quadrature.shiftedLegendreReal`.
* `cellLegendrePoly`, `cellLegendrePoly_orthonormal`, `centeredLegendrePoly0`,
  `centeredLegendrePoly1`, `centeredLegendrePoly2`: cell-normalized orthonormal Legendre basis on
  `[a, b]` and scalar relations with centered low-degree test polynomials.
* `modalEval`, `modalPoly`, `modalProject`, `modalProject_modalEval`,
  `modalPoly_modalProject_of_natDegree_le`, `integral_modalEval`, `integral_modalEval_sq`,
  `integral_modalEval_modalProject_sq_le`: modal polynomial evaluation, $L^2$ projection, exact
  degree-`k` reproduction, cell-average mode, Parseval identity, and Bessel contractivity.
* `shiftedLegendreGram`, `shiftedLegendreGram_eq_zero_of_lt`, `shiftedLegendreGram_diag`,
  `det_shiftedLegendreGram_pos`, `isUnit_shiftedLegendreGram`, `shiftedLegendreGram_mulVec_basis`,
  `shiftedLegendreGram_inv_mulVec_test`: Petrov–Galerkin shifted Gram matrix $A_j(t)$, lower
  triangularity, diagonal scaling, positive determinant, invertibility, and basis transmission.
* `ShuOsherRK`, `ShuOsherRK.effectiveWeight`, `ShuOsherRK.sum_effectiveWeight_eq_stageNode`,
  `ShuOsherRK.HasQuadratureOrderTwo`, `forwardEulerShuOsher`, `sspRK2ShuOsher`, `sspRK3ShuOsher`,
  `rk4ShuOsher`: Shu–Osher Runge–Kutta tableaus, effective quadrature weights, and concrete schemes.

## Source correspondence

* `algorithm_Q1.tex`:
  * `\label{eq: basis}`, `\label{eq: test function_t}`, `\label{eq: basis function_t}`,
    `\label{representation of basis}`, `\label{tilde{u} for scalar}` (lines 191–224):
    `cellLegendrePoly`, `cellLegendrePoly_orthonormal`, `modalEval`, `modalPoly`, `modalProject`,
    `modalPoly_modalProject_of_natDegree_le`, `integral_modalEval_sq`,
    `integral_modalEval_modalProject_sq_le`.
  * `\label{eqn of time dependent matrix element}`, `\label{matrix representation of U}`,
    `\label{transmision between basis function and test function}` (lines 225–231, 1068–1118):
    `shiftedLegendreGram`, `shiftedLegendreGram_eq_zero_of_lt`, `shiftedLegendreGram_diag`,
    `det_shiftedLegendreGram_pos`, `isUnit_shiftedLegendreGram`,
    `shiftedLegendreGram_mulVec_basis`, `shiftedLegendreGram_inv_mulVec_test`.
  * `\label{(4)fully discrete scheme}`, `\label{table:ssprk}` (lines 299–344, 1376–1380):
    `ShuOsherRK`, `ShuOsherRK.effectiveWeight`, `ShuOsherRK.HasQuadratureOrderTwo`,
    `forwardEulerShuOsher`, `sspRK2ShuOsher`, `sspRK3ShuOsher`, `rk4ShuOsher`.
  * `\label{The GCL related parameters settings}` (lines 1160–1175): `centeredLegendrePoly0`,
    `centeredLegendrePoly1`, `centeredLegendrePoly2`,
    `cellLegendrePoly_one_eq_smul_centeredLegendrePoly1`,
    `cellLegendrePoly_two_eq_smul_centeredLegendrePoly2`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2102_11383

/-! ### Shifted Legendre $L^2$ norm and cell-normalized orthonormal basis on `[a, b]` -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem exists_mul_eq_iterate_derivative_rodrigues :
    ∀ (k n : ℕ), k ≤ n →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n) =
        Polynomial.X ^ (n - k) * (1 - Polynomial.X) ^ (n - k) * r
  | 0, _, _ => ⟨1, by simp⟩
  | k + 1, n, hk => by
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_rodrigues k n (Nat.le_of_succ_le hk)
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    set m : ℕ := n - (k + 1)
    refine ⟨(Polynomial.C ((m + 1 : ℕ) : ℝ) * (1 - 2 * Polynomial.X)) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative, ?_⟩
    rw [Function.iterate_succ_apply', hr, hnk]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    ring

private theorem integral_iterate_derivative_rodrigues_mul (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            q.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, _ => by simp
  | k + 1, hk, q => by
    rw [integral_iterate_derivative_rodrigues_mul n k (Nat.le_of_succ_le hk) q]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    set u : ℝ[X] := Polynomial.derivative^[n - (k + 1)] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)
    set v : ℝ[X] := Polynomial.derivative^[k] q
    obtain ⟨r, hr⟩ := exists_mul_eq_iterate_derivative_rodrigues (n - (k + 1)) n (by omega)
    have hpos : n - (n - (k + 1)) ≠ 0 := by omega
    have hu0 : u.eval 0 = 0 := by simp [u, hr, zero_pow hpos]
    have hu1 : u.eval 1 = 0 := by simp [u, hr, zero_pow hpos]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
      (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
      (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
      ((poly_eval_continuous v.derivative).intervalIntegrable _ _)
      ((poly_eval_continuous u.derivative).intervalIntegrable _ _)
    simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
    have hstep : ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
        -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
      simp_rw [mul_comm (u.derivative.eval _) (v.eval _), hibp, mul_comm (v.derivative.eval _)]
    rw [hsub, Function.iterate_succ_apply', hstep,
      ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring

private theorem mul_choose_integral_pow_mul_one_sub_pow :
    ∀ (b a : ℕ), ((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ) *
      (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) = 1
  | 0, a => by
    have hint : ∫ x in (0 : ℝ)..1, x ^ a = ((a : ℝ) + 1)⁻¹ := by simp
    simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero, hint]
    push_cast; exact mul_inv_cancel₀ (by positivity)
  | b + 1, a => by
    let w : ℝ[X] := Polynomial.X ^ (a + 1) * (1 - Polynomial.X) ^ (b + 1)
    have hw_int : ∫ x in (0 : ℝ)..1, w.derivative.eval x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ w.eval x)
        (fun x _ ↦ w.hasDerivAt x) ((poly_eval_continuous w.derivative).intervalIntegrable _ _)]
      simp [w]
    have hw_eval : ∀ x : ℝ, w.derivative.eval x =
        ((a + 1 : ℕ) : ℝ) * (x ^ a * (1 - x) ^ (b + 1)) -
          ((b + 1 : ℕ) : ℝ) * (x ^ (a + 1) * (1 - x) ^ b) := fun x ↦ by
      simp only [w, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
        Nat.add_sub_cancel, Polynomial.C_eq_natCast, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      ring
    simp_rw [hw_eval] at hw_int
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((a + 1 : ℕ) : ℝ) * (x ^ a * (1 - x) ^ (b + 1)))
        MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((b + 1 : ℕ) : ℝ) * (x ^ (a + 1) * (1 - x) ^ b))
        MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, sub_eq_zero] at hw_int
    have hchoose_nat : (a + (b + 1)).choose a * (b + 1) = (a + 1 + b).choose (a + 1) * (a + 1) := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b + 1 by omega)
      have hfac2 := Nat.choose_mul_factorial_mul_factorial (show a + 1 ≤ a + b + 1 by omega)
      rw [show a + b + 1 - a = b + 1 by omega, Nat.factorial_succ b] at hfac1
      rw [show a + b + 1 - (a + 1) = b by omega, Nat.factorial_succ a] at hfac2
      have hpos := Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
      rw [show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega]
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    have hchoose : ((a + (b + 1)).choose a : ℝ) * ((b + 1 : ℕ) : ℝ) =
        ((a + 1 + b).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
    have hih := mul_choose_integral_pow_mul_one_sub_pow b (a + 1)
    refine mul_left_cancel₀ (show ((a + 1 : ℕ) : ℝ) ≠ 0 by positivity) ?_
    calc ((a + 1 : ℕ) : ℝ) * (((a + (b + 1) + 1 : ℕ) : ℝ) * ((a + (b + 1)).choose a : ℝ) *
            ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1))
        = ((a + (b + 1) + 1 : ℕ) : ℝ) * (((a + (b + 1)).choose a : ℝ) * ((b + 1 : ℕ) : ℝ)) *
            ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
          linear_combination ((a + (b + 1) + 1 : ℕ) : ℝ) * ((a + (b + 1)).choose a : ℝ) * hw_int
      _ = ((a + 1 : ℕ) : ℝ) * (((a + 1 + b + 1 : ℕ) : ℝ) * ((a + 1 + b).choose (a + 1) : ℝ) *
            ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b) := by
          rw [hchoose, show a + (b + 1) + 1 = a + 1 + b + 1 by omega]; ring
      _ = ((a + 1 : ℕ) : ℝ) * 1 := by rw [hih]

/-- Exact unit-interval squared $L^2$ norm of the `n`-th shifted Legendre polynomial:
$\int_0^1 P_n(x)^2 \, dx = \frac{1}{2n + 1}$. -/
theorem integral_shiftedLegendreReal_sq (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (Quadrature.shiftedLegendreReal n).eval x *
      (Quadrature.shiftedLegendreReal n).eval x = 1 / (2 * (n : ℝ) + 1) := by
  set P : ℝ[X] := Quadrature.shiftedLegendreReal n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff : P.coeff n = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
    rw [show P = Quadrature.shiftedLegendreReal n from rfl, Quadrature.shiftedLegendreReal_def,
      Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp [two_mul]
  have hderiv : Polynomial.derivative^[n] P =
      Polynomial.C ((n.factorial : ℝ) * ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ))) := by
    ext k; rw [Polynomial.coeff_iterate_derivative]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Nat.zero_add, Nat.descFactorial_self, Polynomial.coeff_C_zero, hcoeff, nsmul_eq_mul]
    · have hlt : P.natDegree < k + n := by rw [Quadrature.natDegree_shiftedLegendreReal]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_C_of_ne_zero hk, smul_zero]
  have hrod : (n.factorial : ℝ) * (∫ x in (0 : ℝ)..1, P.eval x * P.eval x) =
      (n.factorial : ℝ) * (((2 * n).choose n : ℝ) * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n) := by
    rw [← intervalIntegral.integral_const_mul]
    have hfun : ∀ x : ℝ, (n.factorial : ℝ) * (P.eval x * P.eval x) =
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
          P.eval x := fun x ↦ by
      have hx := congrArg (Polynomial.eval x) (Quadrature.factorial_mul_shiftedLegendreReal_eq n)
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hx; rw [← mul_assoc, hx]
    simp_rw [hfun]
    rw [integral_iterate_derivative_rodrigues_mul n n le_rfl P, Nat.sub_self, hderiv]
    simp only [Function.iterate_zero_apply, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hconst : ∀ x : ℝ,
        x ^ n * (1 - x) ^ n * ((n.factorial : ℝ) * ((-1 : ℝ) ^ n * ((2 * n).choose n : ℝ))) =
          ((n.factorial : ℝ) * (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)) *
            (x ^ n * (1 - x) ^ n) := fun _ ↦ by ring
    simp_rw [hconst, intervalIntegral.integral_const_mul]
    linear_combination (n.factorial : ℝ) * ((2 * n).choose n : ℝ) *
      (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n) * hsign
  have heq := mul_left_cancel₀ hfac_ne hrod
  have hbeta := mul_choose_integral_pow_mul_one_sub_pow n n
  rw [show n + n = 2 * n by omega] at hbeta
  rw [heq, eq_div_iff (show (2 * (n : ℝ) + 1) ≠ 0 by positivity)]
  calc (((2 * n).choose n : ℝ) * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n) * (2 * (n : ℝ) + 1)
      = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ) *
          ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n := by push_cast; ring
    _ = 1 := hbeta

/-- Full unit-interval $L^2$ pairing of shifted Legendre polynomials:
$\int_0^1 P_i(x) P_m(x) \, dx = \delta_{i, m} / (2i + 1)$. -/
theorem integral_shiftedLegendreReal_mul (i m : ℕ) :
    ∫ x in (0 : ℝ)..1, (Quadrature.shiftedLegendreReal i).eval x *
      (Quadrature.shiftedLegendreReal m).eval x =
      if i = m then 1 / (2 * (i : ℝ) + 1) else 0 := by
  rcases lt_trichotomy i m with him | rfl | hmi
  · split_ifs with h
    · exact absurd h him.ne
    · simp_rw [mul_comm ((Quadrature.shiftedLegendreReal i).eval _)]
      exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero (by simpa using him)
  · simp [integral_shiftedLegendreReal_sq]
  · split_ifs with h
    · exact absurd h hmi.ne'
    · exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero (by simpa using hmi)

/-- The `m`-th cell-normalized orthonormal Legendre basis polynomial on `[a, b]`:
$\Psi_m(x) = \sqrt{2m + 1}\, P_m\!\left(\frac{x - a}{b - a}\right)$. -/
noncomputable def cellLegendrePoly (a b : ℝ) (m : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * (m : ℝ) + 1)) *
    (Quadrature.shiftedLegendreReal m).comp
      (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a))

theorem cellLegendrePoly_def (a b : ℝ) (m : ℕ) :
    cellLegendrePoly a b m = Polynomial.C (Real.sqrt (2 * (m : ℝ) + 1)) *
      (Quadrature.shiftedLegendreReal m).comp
        (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)) := rfl

theorem eval_cellLegendrePoly (a b : ℝ) (m : ℕ) (x : ℝ) :
    (cellLegendrePoly a b m).eval x = Real.sqrt (2 * (m : ℝ) + 1) *
      (Quadrature.shiftedLegendreReal m).eval ((b - a)⁻¹ * (x - a)) := by
  simp [cellLegendrePoly_def]

/-- The degree-`0` cell-normalized Legendre basis polynomial is identically `1`. -/
@[simp, grind =]
theorem cellLegendrePoly_zero (a b : ℝ) : cellLegendrePoly a b 0 = 1 := by
  rw [cellLegendrePoly_def, Quadrature.shiftedLegendreReal_def]; simp [Polynomial.shiftedLegendre]

/-- Pointwise evaluation of `cellLegendrePoly a b 0` at any point is `1`. -/
theorem eval_cellLegendrePoly_zero (a b x : ℝ) : (cellLegendrePoly a b 0).eval x = 1 := by simp

/-- Every `cellLegendrePoly a b m` has degree at most `m` unconditionally. -/
theorem natDegree_cellLegendrePoly_le (a b : ℝ) (m : ℕ) :
    (cellLegendrePoly a b m).natDegree ≤ m := by
  rw [cellLegendrePoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  rw [Quadrature.natDegree_shiftedLegendreReal]
  have haff : (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
  exact (Nat.mul_le_mul_left m haff).trans (by simp)

/-- On any non-degenerate cell `a < b`, `cellLegendrePoly a b m` has exact degree `m`. -/
@[simp, grind =]
theorem natDegree_cellLegendrePoly {a b : ℝ} (hab : a < b) (m : ℕ) :
    (cellLegendrePoly a b m).natDegree = m := by
  have hba : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab.ne')
  have hsqrt : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [cellLegendrePoly_def, Polynomial.natDegree_C_mul hsqrt, Polynomial.natDegree_comp,
    Quadrature.natDegree_shiftedLegendreReal, Polynomial.natDegree_C_mul hba,
    Polynomial.natDegree_X_sub_C, mul_one]

/-- On any non-degenerate cell `a < b`, `cellLegendrePoly a b m` is nonzero. -/
theorem cellLegendrePoly_ne_zero {a b : ℝ} (hab : a < b) (m : ℕ) :
    cellLegendrePoly a b m ≠ 0 := by
  rcases m with _ | m
  · simp
  · intro h0; have hdeg := natDegree_cellLegendrePoly hab (m + 1)
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega

/-- Affine reference-to-dynamic cell invariance: evaluating `cellLegendrePoly a b m` at the affine
pullback `a + ((b - a) / (d - c)) * (x - c)` agrees with `cellLegendrePoly c d m` at `x`. -/
theorem cellLegendrePoly_eval_affine {a b : ℝ} (hab : a < b) (c d : ℝ) (m : ℕ) (x : ℝ) :
    (cellLegendrePoly a b m).eval (a + ((b - a) / (d - c)) * (x - c)) =
      (cellLegendrePoly c d m).eval x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [eval_cellLegendrePoly, eval_cellLegendrePoly]; congr 2; field_simp [hba]; ring

private theorem integral_cell_to_unit {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    (b - a)⁻¹ * (∫ x in a..b, g ((b - a)⁻¹ * (x - a))) = ∫ ξ in (0 : ℝ)..1, g ξ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [intervalIntegral.integral_comp_sub_right (fun y ↦ g ((b - a)⁻¹ * y)) a, sub_self,
    intervalIntegral.integral_comp_mul_left g (inv_ne_zero hba), smul_eq_mul, inv_inv, mul_zero,
    inv_mul_cancel₀ hba, inv_mul_cancel_left₀ hba]

/-- **Cell Orthonormality**: on any non-degenerate cell `[a, b]`, the normalized shifted Legendre
basis satisfies $\frac{1}{b - a} \int_a^b \Psi_i(x) \Psi_m(x)\, dx = \delta_{i, m}$. -/
theorem cellLegendrePoly_orthonormal {a b : ℝ} (hab : a < b) (i m : ℕ) :
    (b - a)⁻¹ * (∫ x in a..b, (cellLegendrePoly a b i).eval x * (cellLegendrePoly a b m).eval x) =
      if i = m then 1 else 0 := by
  have hfun : ∀ x : ℝ, (cellLegendrePoly a b i).eval x * (cellLegendrePoly a b m).eval x =
      (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
        ((Quadrature.shiftedLegendreReal i).eval ((b - a)⁻¹ * (x - a)) *
          (Quadrature.shiftedLegendreReal m).eval ((b - a)⁻¹ * (x - a))) := fun x ↦ by
    rw [eval_cellLegendrePoly, eval_cellLegendrePoly]; ring
  simp_rw [hfun]
  rw [integral_cell_to_unit hab (fun ξ ↦
      (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
        ((Quadrature.shiftedLegendreReal i).eval ξ * (Quadrature.shiftedLegendreReal m).eval ξ)),
    intervalIntegral.integral_const_mul, integral_shiftedLegendreReal_mul]
  split_ifs with him
  · subst him; have hpos : 0 < 2 * (i : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt hpos.le, mul_one_div_cancel hpos.ne']
  · simp

/-! ### Unnormalized centered polynomials of degrees `0`, `1`, `2` -/

/-- The unnormalized centered constant polynomial `1` on `[a, b]`. -/
noncomputable def centeredLegendrePoly0 : ℝ → ℝ → ℝ[X] := fun _ _ ↦ 1

theorem centeredLegendrePoly0_def (a b : ℝ) : centeredLegendrePoly0 a b = 1 := rfl

@[simp, grind =]
theorem eval_centeredLegendrePoly0 (a b x : ℝ) : (centeredLegendrePoly0 a b).eval x = 1 := by
  simp [centeredLegendrePoly0_def]

/-- The unnormalized centered linear polynomial `(x - (a + b) / 2) / (b - a)` on `[a, b]`. -/
noncomputable def centeredLegendrePoly1 (a b : ℝ) : ℝ[X] :=
  Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))

theorem centeredLegendrePoly1_def (a b : ℝ) :
    centeredLegendrePoly1 a b =
      Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2)) := rfl

@[simp, grind =]
theorem eval_centeredLegendrePoly1 (a b x : ℝ) :
    (centeredLegendrePoly1 a b).eval x = (b - a)⁻¹ * (x - (a + b) / 2) := by
  simp [centeredLegendrePoly1_def]

/-- The unnormalized centered zero-mean quadratic polynomial
`((x - (a + b) / 2) / (b - a)) ^ 2 - 1 / 12` on `[a, b]`. -/
noncomputable def centeredLegendrePoly2 (a b : ℝ) : ℝ[X] :=
  (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))) ^ 2 - Polynomial.C (1 / 12)

theorem centeredLegendrePoly2_def (a b : ℝ) :
    centeredLegendrePoly2 a b =
      (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C ((a + b) / 2))) ^ 2 -
        Polynomial.C (1 / 12) := rfl

@[simp, grind =]
theorem eval_centeredLegendrePoly2 (a b x : ℝ) :
    (centeredLegendrePoly2 a b).eval x = ((b - a)⁻¹ * (x - (a + b) / 2)) ^ 2 - 1 / 12 := by
  simp [centeredLegendrePoly2_def]

/-- Exact agreement of `cellLegendrePoly a b 0` and `centeredLegendrePoly0 a b`. -/
theorem cellLegendrePoly_zero_eq_centeredLegendrePoly0 (a b : ℝ) :
    cellLegendrePoly a b 0 = centeredLegendrePoly0 a b := by simp [centeredLegendrePoly0_def]

/-- Exact scalar multiple relation between `cellLegendrePoly a b 1` and `centeredLegendrePoly1`. -/
theorem cellLegendrePoly_one_eq_smul_centeredLegendrePoly1 {a b : ℝ} (hab : a < b) :
    cellLegendrePoly a b 1 = Polynomial.C (-2 * Real.sqrt 3) * centeredLegendrePoly1 a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  apply Polynomial.funext; intro x
  have hrod := congrArg (Polynomial.eval ((b - a)⁻¹ * (x - a)))
    (Quadrature.factorial_mul_shiftedLegendreReal_eq 1)
  simp only [Nat.factorial_one, Nat.cast_one, Polynomial.C_1, one_mul, Function.iterate_one,
    pow_one, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
    Polynomial.derivative_one, zero_sub, mul_neg, mul_one, Polynomial.eval_add,
    Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at hrod
  rw [eval_cellLegendrePoly, Polynomial.eval_mul, Polynomial.eval_C, eval_centeredLegendrePoly1]
  norm_num; rw [hrod]; field_simp [hba]; ring

/-- Inverse scalar relation expressing `centeredLegendrePoly1` in terms of `cellLegendrePoly`. -/
theorem centeredLegendrePoly1_eq_smul_cellLegendrePoly_one {a b : ℝ} (hab : a < b) :
    centeredLegendrePoly1 a b = Polynomial.C ((-2 * Real.sqrt 3)⁻¹) * cellLegendrePoly a b 1 := by
  have hne : -2 * Real.sqrt 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [cellLegendrePoly_one_eq_smul_centeredLegendrePoly1 hab, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ hne, Polynomial.C_1, one_mul]

/-- Exact scalar multiple relation between `cellLegendrePoly a b 2` and `centeredLegendrePoly2`. -/
theorem cellLegendrePoly_two_eq_smul_centeredLegendrePoly2 {a b : ℝ} (hab : a < b) :
    cellLegendrePoly a b 2 = Polynomial.C (6 * Real.sqrt 5) * centeredLegendrePoly2 a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  apply Polynomial.funext; intro x
  have hrod := Quadrature.factorial_mul_shiftedLegendreReal_eq 2
  rw [Function.iterate_succ_apply', Function.iterate_one] at hrod
  have hP2_poly : Polynomial.C (2 : ℝ) * Quadrature.shiftedLegendreReal 2 =
      2 - 12 * Polynomial.X + 12 * Polynomial.X ^ 2 := by
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using hrod.trans (by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_add,
        Polynomial.derivative_ofNat, Polynomial.derivative_zero, Polynomial.C_eq_natCast,
        Polynomial.C_ofNat, Nat.cast_ofNat]
      ring)
  have hP2 : (Quadrature.shiftedLegendreReal 2).eval ((b - a)⁻¹ * (x - a)) =
      1 - 6 * ((b - a)⁻¹ * (x - a)) + 6 * ((b - a)⁻¹ * (x - a)) ^ 2 := by
    have hev := congrArg (Polynomial.eval ((b - a)⁻¹ * (x - a))) hP2_poly
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X] at hev
    linarith
  rw [eval_cellLegendrePoly, Polynomial.eval_mul, Polynomial.eval_C, eval_centeredLegendrePoly2]
  norm_num; rw [hP2]; field_simp [hba]; ring

/-- Inverse scalar relation expressing `centeredLegendrePoly2` in terms of `cellLegendrePoly`. -/
theorem centeredLegendrePoly2_eq_smul_cellLegendrePoly_two {a b : ℝ} (hab : a < b) :
    centeredLegendrePoly2 a b = Polynomial.C ((6 * Real.sqrt 5)⁻¹) * cellLegendrePoly a b 2 := by
  have hne : 6 * Real.sqrt 5 ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [cellLegendrePoly_two_eq_smul_centeredLegendrePoly2 hab, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ hne, Polynomial.C_1, one_mul]

/-! ### Modal polynomial reconstruction, $L^2$ projection, Parseval, and Bessel bounds -/

/-- Pointwise evaluation of a degree-`k` modal polynomial expansion on `[a, b]`. -/
noncomputable def modalEval (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ m : Fin (k + 1), U m * (cellLegendrePoly a b m.val).eval x

theorem modalEval_def (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) (x : ℝ) :
    modalEval a b U x = ∑ m : Fin (k + 1), U m * (cellLegendrePoly a b m.val).eval x := rfl

@[simp, grind =]
theorem modalEval_zero (a b : ℝ) (k : ℕ) (x : ℝ) :
    modalEval a b (0 : Fin (k + 1) → ℝ) x = 0 := by simp [modalEval_def]

theorem modalEval_add (a b : ℝ) {k : ℕ} (U V : Fin (k + 1) → ℝ) (x : ℝ) :
    modalEval a b (U + V) x = modalEval a b U x + modalEval a b V x := by
  simp [modalEval_def, add_mul, Finset.sum_add_distrib]

theorem modalEval_smul (a b : ℝ) {k : ℕ} (c : ℝ) (U : Fin (k + 1) → ℝ) (x : ℝ) :
    modalEval a b (c • U) x = c * modalEval a b U x := by
  simp [modalEval_def, mul_assoc, ← Finset.mul_sum]

/-- Polynomial in `ℝ[X]` reconstructed from modal coefficients `U : Fin (k + 1) → ℝ` on `[a, b]`. -/
noncomputable def modalPoly (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ m : Fin (k + 1), Polynomial.C (U m) * cellLegendrePoly a b m.val

theorem modalPoly_def (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    modalPoly a b U = ∑ m : Fin (k + 1), Polynomial.C (U m) * cellLegendrePoly a b m.val := rfl

/-- Evaluating `modalPoly a b U` at `x` agrees with `modalEval a b U x`. -/
@[simp, grind =]
theorem eval_modalPoly (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) (x : ℝ) :
    (modalPoly a b U).eval x = modalEval a b U x := by
  simp [modalPoly_def, modalEval_def, Polynomial.eval_finsetSum]

/-- Every reconstructed modal polynomial `modalPoly a b U` has degree at most `k`. -/
theorem natDegree_modalPoly_le (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    (modalPoly a b U).natDegree ≤ k := by
  rw [modalPoly_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
  simp only [Finset.fold_max_le]
  exact ⟨Nat.zero_le k, fun m _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
    ((natDegree_cellLegendrePoly_le a b m.val).trans (Nat.le_of_lt_succ m.isLt))⟩

/-- Cell-normalized $L^2$ modal projection of `f : ℝ → ℝ` onto `P^k([a, b])`. -/
noncomputable def modalProject (a b : ℝ) (k : ℕ) (f : ℝ → ℝ) : Fin (k + 1) → ℝ :=
  fun m ↦ (b - a)⁻¹ * ∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x

theorem modalProject_def (a b : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    modalProject a b k f =
      fun m ↦ (b - a)⁻¹ * ∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x := rfl

@[simp, grind =]
theorem modalProject_apply (a b : ℝ) (k : ℕ) (f : ℝ → ℝ) (m : Fin (k + 1)) :
    modalProject a b k f m =
      (b - a)⁻¹ * ∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x := rfl

/-- Projecting a modal reconstruction `modalEval a b U` recovers its exact coefficients `U`. -/
@[simp, grind =]
theorem modalProject_modalEval {a b : ℝ} (hab : a < b) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    modalProject a b k (modalEval a b U) = U := by
  ext m; rw [modalProject_apply]
  have hfun : ∀ x : ℝ, modalEval a b U x * (cellLegendrePoly a b m.val).eval x =
      ∑ j : Fin (k + 1), U j *
        ((cellLegendrePoly a b j.val).eval x * (cellLegendrePoly a b m.val).eval x) := fun x ↦ by
    simp only [modalEval_def, Finset.sum_mul, mul_assoc]
  simp_rw [hfun]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
      IntervalIntegrable (fun x : ℝ ↦ U j *
        ((cellLegendrePoly a b j.val).eval x * (cellLegendrePoly a b m.val).eval x))
        MeasureTheory.volume a b := fun j _ ↦
    ((poly_eval_continuous _).mul (poly_eval_continuous _)).const_mul (U j)
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  have hterm : ∀ j : Fin (k + 1), (b - a)⁻¹ * (∫ x in a..b, U j *
      ((cellLegendrePoly a b j.val).eval x * (cellLegendrePoly a b m.val).eval x)) =
      if j = m then U j else 0 := fun j ↦ by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (b - a)⁻¹ (U j), mul_assoc,
      cellLegendrePoly_orthonormal hab j.val m.val]
    simp [Fin.ext_iff]
  simp_rw [hterm]; simp

private theorem exists_modalPoly_eq_of_natDegree_le {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {p : ℝ[X]}, p.natDegree ≤ k → ∃ U : Fin (k + 1) → ℝ, modalPoly a b U = p
  | 0, p, hp => ⟨fun _ ↦ p.coeff 0, by
      rw [modalPoly_def, Fin.sum_univ_one]
      simpa using (Polynomial.eq_C_of_natDegree_le_zero hp).symm⟩
  | k + 1, p, hp => by
    set P : ℝ[X] := cellLegendrePoly a b (k + 1)
    have hPdeg : P.natDegree = k + 1 := natDegree_cellLegendrePoly hab (k + 1)
    have hlead : P.coeff (k + 1) ≠ 0 := by
      rw [← hPdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr (cellLegendrePoly_ne_zero hab (k + 1))
    set c : ℝ := p.coeff (k + 1) / P.coeff (k + 1)
    set q : ℝ[X] := p - Polynomial.C c * P
    have hq_deg : q.natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · simp [c, div_mul_cancel₀ _ hlead]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.le.trans_lt hgt), mul_zero, sub_self]
    obtain ⟨V, hV⟩ := exists_modalPoly_eq_of_natDegree_le hab k hq_deg
    refine ⟨Fin.snoc V c, ?_⟩
    rw [modalPoly_def, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    rw [← modalPoly_def, hV]; simp [q, P]

/-- **Exact Polynomial Reproduction**: for every polynomial `p : ℝ[X]` of degree at most `k`,
reconstructing from its modal $L^2$ projection on `[a, b]` reproduces `p` identically. -/
theorem modalPoly_modalProject_of_natDegree_le {a b : ℝ} (hab : a < b) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    modalPoly a b (modalProject a b k (fun x ↦ p.eval x)) = p := by
  obtain ⟨U, rfl⟩ := exists_modalPoly_eq_of_natDegree_le hab k hp
  rw [show (fun x ↦ (modalPoly a b U).eval x) = modalEval a b U from funext (eval_modalPoly a b U),
    modalProject_modalEval hab U]

/-- Pointwise form of exact polynomial reproduction on `[a, b]`. -/
theorem modalEval_modalProject_of_natDegree_le {a b : ℝ} (hab : a < b) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (x : ℝ) :
    modalEval a b (modalProject a b k (fun y ↦ p.eval y)) x = p.eval x := by
  rw [← eval_modalPoly, modalPoly_modalProject_of_natDegree_le hab hp]

/-- Integrating a modal polynomial over `[a, b]` recovers `(b - a)` times its `0`-th mode `U 0`. -/
theorem integral_modalEval {a b : ℝ} (hab : a < b) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    ∫ x in a..b, modalEval a b U x = (b - a) * U 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h0 := congrFun (modalProject_modalEval hab U) 0
  rw [modalProject_apply] at h0
  simp only [Fin.val_zero, cellLegendrePoly_zero, Polynomial.eval_one, mul_one] at h0
  rw [← mul_inv_cancel_left₀ hba (∫ x in a..b, modalEval a b U x), h0]

/-- Bilinear $L^2$ inner-product identity for modal expansions on `[a, b]`. -/
theorem integral_modalEval_mul {a b : ℝ} (hab : a < b) {k : ℕ} (U V : Fin (k + 1) → ℝ) :
    ∫ x in a..b, modalEval a b U x * modalEval a b V x =
      (b - a) * ∑ m : Fin (k + 1), U m * V m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hcont : Continuous (modalEval a b U) := by
    rw [show modalEval a b U = fun x ↦ (modalPoly a b U).eval x from
      funext fun x ↦ (eval_modalPoly a b U x).symm]
    exact poly_eval_continuous _
  have hfun : ∀ x : ℝ, modalEval a b U x * modalEval a b V x =
      ∑ m : Fin (k + 1), V m * (modalEval a b U x * (cellLegendrePoly a b m.val).eval x) :=
    fun x ↦ by simp only [modalEval_def, Finset.mul_sum]; congr 1; ext m; ring
  simp_rw [hfun]
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))), IntervalIntegrable
      (fun x : ℝ ↦ V m * (modalEval a b U x * (cellLegendrePoly a b m.val).eval x))
      MeasureTheory.volume a b := fun m _ ↦
    (hcont.mul (poly_eval_continuous _)).const_mul (V m) |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hm := congrFun (modalProject_modalEval hab U) m
  rw [modalProject_apply] at hm; rw [← mul_inv_cancel_left₀ hba (∫ x in a..b, _), hm]; ring

/-- **Parseval Identity**: the squared $L^2([a, b])$ norm of a modal polynomial equals `(b - a)`
times the Euclidean squared norm of its modal coefficients. -/
theorem integral_modalEval_sq {a b : ℝ} (hab : a < b) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    ∫ x in a..b, (modalEval a b U x) ^ 2 = (b - a) * ∑ m : Fin (k + 1), (U m) ^ 2 := by
  simp_rw [sq]; exact integral_modalEval_mul hab U U

/-- Pythagorean $L^2$ identity for `modalProject`: the squared $L^2([a, b])$ projection error
equals `∫ f^2 - ∫ (Π_k f)^2`. -/
theorem integral_sub_modalEval_modalProject_sq {a b : ℝ} (hab : a < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, (f x - modalEval a b (modalProject a b k f) x) ^ 2 =
      (∫ x in a..b, (f x) ^ 2) - ∫ x in a..b, (modalEval a b (modalProject a b k f) x) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set U : Fin (k + 1) → ℝ := modalProject a b k f
  set P : ℝ → ℝ := modalEval a b U
  have hP_cont : Continuous P := by
    rw [show P = fun x ↦ (modalPoly a b U).eval x from funext fun x ↦ (eval_modalPoly a b U x).symm]
    exact poly_eval_continuous _
  have hf_uIcc : ContinuousOn f (Set.uIcc a b) := (Set.uIcc_of_le hab.le).symm ▸ hf
  have hcross : ∫ x in a..b, f x * P x = ∫ x in a..b, (P x) ^ 2 := by
    have hfun : ∀ x : ℝ, f x * P x =
        ∑ m : Fin (k + 1), U m * (f x * (cellLegendrePoly a b m.val).eval x) := fun x ↦ by
      simp only [P, modalEval_def, Finset.mul_sum]; congr 1; ext m; ring
    simp_rw [hfun]
    have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))),
        IntervalIntegrable (fun x : ℝ ↦ U m * (f x * (cellLegendrePoly a b m.val).eval x))
          MeasureTheory.volume a b := fun m _ ↦
      ((hf_uIcc.mul (poly_eval_continuous _).continuousOn).const_mul (U m)).intervalIntegrable
    rw [intervalIntegral.integral_finsetSum hint_m, integral_modalEval_sq hab U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      ← mul_inv_cancel_left₀ hba (∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x)]
    change U m * ((b - a) * U m) = (b - a) * U m ^ 2; ring
  have hsq : ∀ x : ℝ, (f x - P x) ^ 2 = (f x) ^ 2 - (2 * (f x * P x) - (P x) ^ 2) := fun _ ↦ by ring
  simp_rw [hsq]
  have hint_f2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) MeasureTheory.volume a b :=
    (hf_uIcc.pow 2).intervalIntegrable
  have hint_fP : IntervalIntegrable (fun x ↦ 2 * (f x * P x)) MeasureTheory.volume a b :=
    ((hf_uIcc.mul hP_cont.continuousOn).const_mul 2).intervalIntegrable
  have hint_P2 : IntervalIntegrable (fun x ↦ (P x) ^ 2) MeasureTheory.volume a b :=
    (hP_cont.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint_f2 (hint_fP.sub hint_P2),
    intervalIntegral.integral_sub hint_fP hint_P2, intervalIntegral.integral_const_mul, hcross]
  ring

/-- **Bessel $L^2$ Projection Contractivity**: for every continuous function `f` on `[a, b]`,
its modal $L^2$ projection onto `P^k([a, b])` never increases the squared $L^2([a, b])$ norm. -/
theorem integral_modalEval_modalProject_sq_le {a b : ℝ} (hab : a < b) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, (modalEval a b (modalProject a b k f) x) ^ 2 ≤ ∫ x in a..b, (f x) ^ 2 := by
  have hnonneg : 0 ≤ ∫ x in a..b, (f x - modalEval a b (modalProject a b k f) x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  rw [integral_sub_modalEval_modalProject_sq hab k hf] at hnonneg; linarith

/-! ### Petrov–Galerkin shifted Gram matrix $A_j(t)$ (`shiftedLegendreGram`) -/

/-- The $(k + 1) \times (k + 1)$ Petrov–Galerkin shifted Gram matrix $A_j(t)$ pairing reference
basis functions on `[a, b]` mapped to `[c, d]` against shifted test functions `Ψ_i(x - shift)`. -/
noncomputable def shiftedLegendreGram (a b c d shift : ℝ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i m ↦ (d - c)⁻¹ * ∫ x in c..d,
    (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) *
      (cellLegendrePoly a b i.val).eval (x - shift)

theorem shiftedLegendreGram_def (a b c d shift : ℝ) (k : ℕ) :
    shiftedLegendreGram a b c d shift k = Matrix.of fun i m ↦ (d - c)⁻¹ * ∫ x in c..d,
      (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) *
        (cellLegendrePoly a b i.val).eval (x - shift) := rfl

@[simp, grind =]
theorem shiftedLegendreGram_apply (a b c d shift : ℝ) (k : ℕ) (i m : Fin (k + 1)) :
    shiftedLegendreGram a b c d shift k i m = (d - c)⁻¹ * ∫ x in c..d,
      (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) *
        (cellLegendrePoly a b i.val).eval (x - shift) := rfl

private theorem shiftedLegendreGram_eq_modalProject {a b : ℝ} (hab : a < b)
    (c d shift : ℝ) (k : ℕ) (i m : Fin (k + 1)) :
    shiftedLegendreGram a b c d shift k i m =
      modalProject c d k (fun x ↦ (cellLegendrePoly a b i.val).eval (x - shift)) m := by
  rw [shiftedLegendreGram_apply, modalProject_apply]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [cellLegendrePoly_eval_affine hab c d m.val x, mul_comm]

/-- At the unshifted reference cell (`c = a`, `d = b`, `shift = 0`), `shiftedLegendreGram` is
`1`. -/
@[simp, grind =]
theorem shiftedLegendreGram_self {a b : ℝ} (hab : a < b) (k : ℕ) :
    shiftedLegendreGram a b a b 0 k = 1 := by
  ext i m; rw [shiftedLegendreGram_eq_modalProject hab, modalProject_apply, Matrix.one_apply]
  simp only [sub_zero, cellLegendrePoly_orthonormal hab i.val m.val, Fin.ext_iff]

/-- Row `0` of `shiftedLegendreGram` is the first standard unit vector `(1, 0, ..., 0)`. -/
theorem shiftedLegendreGram_zero_row {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    {k : ℕ} (m : Fin (k + 1)) :
    shiftedLegendreGram a b c d shift k 0 m = if m.val = 0 then 1 else 0 := by
  rw [shiftedLegendreGram_eq_modalProject hab, modalProject_apply]
  have h0 : ∀ x : ℝ, (cellLegendrePoly a b (0 : Fin (k + 1)).val).eval (x - shift) *
      (cellLegendrePoly c d m.val).eval x =
      (cellLegendrePoly c d 0).eval x * (cellLegendrePoly c d m.val).eval x := fun _ ↦ by simp
  simp_rw [h0, cellLegendrePoly_orthonormal hcd 0 m.val, eq_comm]

private theorem natDegree_affine_le_one (lam mu : ℝ) :
    (Polynomial.C lam * Polynomial.X + Polynomial.C mu).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private theorem natDegree_pow_affine_sub_lt (lam mu : ℝ) :
    ∀ {n : ℕ}, 1 ≤ n →
      ((Polynomial.C lam * Polynomial.X + Polynomial.C mu) ^ n -
        Polynomial.C (lam ^ n) * Polynomial.X ^ n).natDegree < n
  | 1, _ => by
    rw [show (Polynomial.C lam * Polynomial.X + Polynomial.C mu) ^ 1 -
        Polynomial.C (lam ^ 1) * Polynomial.X ^ 1 = Polynomial.C mu by simp,
      Polynomial.natDegree_C]
    omega
  | n + 2, _ => by
    set A : ℝ[X] := Polynomial.C lam * Polynomial.X + Polynomial.C mu
    have hih : (A ^ (n + 1) - Polynomial.C (lam ^ (n + 1)) * Polynomial.X ^ (n + 1)).natDegree <
        n + 1 := natDegree_pow_affine_sub_lt lam mu (n := n + 1) (by omega)
    have hsplit : A ^ (n + 2) - Polynomial.C (lam ^ (n + 2)) * Polynomial.X ^ (n + 2) =
        (A ^ (n + 1) - Polynomial.C (lam ^ (n + 1)) * Polynomial.X ^ (n + 1)) * A +
          Polynomial.C (lam ^ (n + 1) * mu) * Polynomial.X ^ (n + 1) := by
      simp only [A, pow_succ, Polynomial.C_mul]; ring
    rw [hsplit]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (Nat.le_of_lt_succ hih) (natDegree_affine_le_one lam mu))).trans_lt
        (by omega)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X_pow]; omega)

private theorem natDegree_comp_affine_sub_pow_lt (P : ℝ[X]) {n : ℕ} (hdeg : P.natDegree = n)
    (lam mu : ℝ) :
    (P.comp (Polynomial.C lam * Polynomial.X + Polynomial.C mu) -
      Polynomial.C (lam ^ n) * P).natDegree < n ∨ n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inr rfl
  · refine Or.inl ?_
    set A : ℝ[X] := Polynomial.C lam * Polynomial.X + Polynomial.C mu
    set Q : ℝ[X] := P - Polynomial.C (P.coeff n) * Polynomial.X ^ n
    have hQ_lt : Q.natDegree < n := by
      refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
        (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl | hgt
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.le.trans_lt hgt), hgt.ne']
    have hdecomp : P.comp A - Polynomial.C (lam ^ n) * P =
        (Q.comp A - Polynomial.C (lam ^ n) * Q) +
          Polynomial.C (P.coeff n) * (A ^ n - Polynomial.C (lam ^ n) * Polynomial.X ^ n) := by
      conv_lhs => rw [show P = Q + Polynomial.C (P.coeff n) * Polynomial.X ^ n by simp [Q]]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      ring
    rw [hdecomp]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.natDegree_comp_le.trans
          ((Nat.mul_le_mul_left _ (natDegree_affine_le_one lam mu)).trans (by simp))).trans_lt hQ_lt
      · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hQ_lt
    · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
        (natDegree_pow_affine_sub_lt lam mu (Nat.pos_of_ne_zero hn0))

/-- **Lower Triangularity**: `shiftedLegendreGram` vanishes strictly above the diagonal
(`i < m`). -/
theorem shiftedLegendreGram_eq_zero_of_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    {k : ℕ} {i m : Fin (k + 1)} (him : i < m) :
    shiftedLegendreGram a b c d shift k i m = 0 := by
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
  rw [shiftedLegendreGram_eq_modalProject hab, modalProject_apply]
  let q : ℝ[X] := (cellLegendrePoly a b i.val).comp
    (Polynomial.C (d - c) * Polynomial.X + Polynomial.C (c - shift))
  have hfun : ∀ x : ℝ,
      (cellLegendrePoly a b i.val).eval (x - shift) * (cellLegendrePoly c d m.val).eval x =
        Real.sqrt (2 * (m.val : ℝ) + 1) *
          ((Quadrature.shiftedLegendreReal m.val).eval ((d - c)⁻¹ * (x - c)) *
            q.eval ((d - c)⁻¹ * (x - c))) := fun x ↦ by
    have harg : (d - c) * ((d - c)⁻¹ * (x - c)) + (c - shift) = x - shift := by
      rw [mul_inv_cancel_left₀ hdc]; ring
    have hq_x : q.eval ((d - c)⁻¹ * (x - c)) = (cellLegendrePoly a b i.val).eval (x - shift) := by
      simp [q, harg]
    rw [← hq_x, eval_cellLegendrePoly c d m.val x]; ring
  simp_rw [hfun]
  rw [integral_cell_to_unit hcd (fun ξ ↦ Real.sqrt (2 * (m.val : ℝ) + 1) *
      ((Quadrature.shiftedLegendreReal m.val).eval ξ * q.eval ξ)),
    intervalIntegral.integral_const_mul]
  have hq_deg : q.natDegree < m.val := by
    refine (Polynomial.natDegree_comp_le.trans ?_).trans_lt (Fin.lt_def.mp him)
    rw [natDegree_cellLegendrePoly hab]
    exact (Nat.mul_le_mul_left i.val (natDegree_affine_le_one (d - c) (c - shift))).trans (by simp)
  rw [Quadrature.integral_shiftedLegendreReal_mul_eq_zero hq_deg, mul_zero]

/-- `shiftedLegendreGram` is a lower-triangular matrix. -/
theorem isLowerTriangular_shiftedLegendreGram {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (shift : ℝ) (k : ℕ) : (shiftedLegendreGram a b c d shift k).IsLowerTriangular :=
  fun _ _ him ↦ shiftedLegendreGram_eq_zero_of_lt hab hcd shift him

/-- **Diagonal Scaling**: the `i`-th diagonal entry of `shiftedLegendreGram` equals
`((d - c) / (b - a)) ^ i.val`, independent of `shift`. -/
@[grind =]
theorem shiftedLegendreGram_diag {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    {k : ℕ} (i : Fin (k + 1)) :
    shiftedLegendreGram a b c d shift k i i = ((d - c) / (b - a)) ^ i.val := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
  rw [shiftedLegendreGram_eq_modalProject hab, modalProject_apply]
  set P : ℝ[X] := Quadrature.shiftedLegendreReal i.val
  set lam : ℝ := (d - c) / (b - a)
  set mu : ℝ := (c - shift - a) / (b - a)
  let r : ℝ[X] := P.comp (Polynomial.C lam * Polynomial.X + Polynomial.C mu) -
    Polynomial.C (lam ^ i.val) * P
  have hfun : ∀ x : ℝ,
      (cellLegendrePoly a b i.val).eval (x - shift) * (cellLegendrePoly c d i.val).eval x =
        (2 * (i.val : ℝ) + 1) *
          (lam ^ i.val * (P.eval ((d - c)⁻¹ * (x - c)) * P.eval ((d - c)⁻¹ * (x - c))) +
            P.eval ((d - c)⁻¹ * (x - c)) * r.eval ((d - c)⁻¹ * (x - c))) := fun x ↦ by
    have hpos : 0 ≤ 2 * (i.val : ℝ) + 1 := by positivity
    rw [eval_cellLegendrePoly, eval_cellLegendrePoly]
    have harg : (b - a)⁻¹ * (x - shift - a) = lam * ((d - c)⁻¹ * (x - c)) + mu := by
      simp only [lam, mu]; field_simp [hba, hdc]; ring
    rw [harg]
    simp only [r, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    calc (Real.sqrt (2 * (i.val : ℝ) + 1) * P.eval (lam * ((d - c)⁻¹ * (x - c)) + mu)) *
            (Real.sqrt (2 * (i.val : ℝ) + 1) * P.eval ((d - c)⁻¹ * (x - c)))
        = (Real.sqrt (2 * (i.val : ℝ) + 1) * Real.sqrt (2 * (i.val : ℝ) + 1)) *
            (lam ^ i.val * (P.eval ((d - c)⁻¹ * (x - c)) * P.eval ((d - c)⁻¹ * (x - c))) +
              P.eval ((d - c)⁻¹ * (x - c)) *
                (P.eval (lam * ((d - c)⁻¹ * (x - c)) + mu) -
                  lam ^ i.val * P.eval ((d - c)⁻¹ * (x - c)))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hpos]
  simp_rw [hfun]
  rw [integral_cell_to_unit hcd (fun ξ ↦
      (2 * (i.val : ℝ) + 1) * (lam ^ i.val * (P.eval ξ * P.eval ξ) + P.eval ξ * r.eval ξ)),
    intervalIntegral.integral_const_mul]
  have hr_int : ∫ ξ in (0 : ℝ)..1, P.eval ξ * r.eval ξ = 0 := by
    rcases natDegree_comp_affine_sub_pow_lt P (Quadrature.natDegree_shiftedLegendreReal i.val)
        lam mu with hlt | hi0
    · exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero hlt
    · have hP0 : P = 1 := by
        simp [P, hi0, Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre]
      simp [r, hP0, hi0]
  have hint1 : IntervalIntegrable (fun ξ ↦ lam ^ i.val * (P.eval ξ * P.eval ξ))
      MeasureTheory.volume (0 : ℝ) 1 :=
    (((poly_eval_continuous P).mul (poly_eval_continuous P)).const_mul _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ξ ↦ P.eval ξ * r.eval ξ) MeasureTheory.volume (0 : ℝ) 1 :=
    ((poly_eval_continuous P).mul (poly_eval_continuous r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, hr_int, add_zero,
    intervalIntegral.integral_const_mul, integral_shiftedLegendreReal_sq]
  have hpos : (2 * (i.val : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- Closed-form determinant of `shiftedLegendreGram`. -/
theorem det_shiftedLegendreGram {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ) (k : ℕ) :
    (shiftedLegendreGram a b c d shift k).det =
      ∏ i : Fin (k + 1), ((d - c) / (b - a)) ^ i.val := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_shiftedLegendreGram hab hcd shift k)]
  exact Finset.prod_congr rfl fun i _ ↦ shiftedLegendreGram_diag hab hcd shift i

/-- **Strict Positivity of Determinant**: whenever `a < b` and `c < d`, `shiftedLegendreGram` has
strictly positive determinant regardless of `shift`. -/
theorem det_shiftedLegendreGram_pos {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    (k : ℕ) : 0 < (shiftedLegendreGram a b c d shift k).det := by
  rw [det_shiftedLegendreGram hab hcd shift k]
  exact Finset.prod_pos fun _ _ ↦ pow_pos (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)) _

/-- **Unconditional Invertibility**: whenever `a < b` and `c < d`, `shiftedLegendreGram` is
invertible regardless of `shift`. -/
theorem isUnit_shiftedLegendreGram {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    (k : ℕ) : IsUnit (shiftedLegendreGram a b c d shift k) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_shiftedLegendreGram_pos hab hcd shift k).ne')

/-- **Basis Transmission Identity**: multiplying `shiftedLegendreGram` against the reference-cell
trial basis vector produces the shifted adjoint test vector `Ψ(x - shift)` at every `x : ℝ`. -/
theorem shiftedLegendreGram_mulVec_basis {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    (k : ℕ) (x : ℝ) :
    (shiftedLegendreGram a b c d shift k).mulVec
        (fun m ↦ (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c))) =
      fun i ↦ (cellLegendrePoly a b i.val).eval (x - shift) := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ m : Fin (k + 1),
      shiftedLegendreGram a b c d shift k i m *
        (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) =
        modalProject c d k (fun y ↦ (cellLegendrePoly a b i.val).eval (y - shift)) m *
          (cellLegendrePoly c d m.val).eval x := fun m ↦ by
    rw [shiftedLegendreGram_eq_modalProject hab, cellLegendrePoly_eval_affine hab]
  simp_rw [hrow, ← modalEval_def]
  let q : ℝ[X] := (cellLegendrePoly a b i.val).comp (Polynomial.X - Polynomial.C shift)
  have hq_eval : ∀ y : ℝ, q.eval y = (cellLegendrePoly a b i.val).eval (y - shift) :=
    fun y ↦ by simp [q]
  have hq_deg : q.natDegree ≤ k := by
    refine Polynomial.natDegree_comp_le.trans ?_
    rw [natDegree_cellLegendrePoly hab, Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.le_of_lt_succ i.isLt
  simp_rw [← hq_eval]; exact modalEval_modalProject_of_natDegree_le hcd hq_deg x

/-- **Inverse Basis Transmission Identity**: multiplying `(shiftedLegendreGram)⁻¹` against the
shifted adjoint test vector recovers the reference-cell trial basis vector at every `x : ℝ`. -/
theorem shiftedLegendreGram_inv_mulVec_test {a b c d : ℝ} (hab : a < b) (hcd : c < d) (shift : ℝ)
    (k : ℕ) (x : ℝ) :
    (shiftedLegendreGram a b c d shift k)⁻¹.mulVec
        (fun i ↦ (cellLegendrePoly a b i.val).eval (x - shift)) =
      fun m ↦ (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) := by
  have hdet : IsUnit (shiftedLegendreGram a b c d shift k).det :=
    isUnit_iff_ne_zero.mpr (det_shiftedLegendreGram_pos hab hcd shift k).ne'
  rw [← shiftedLegendreGram_mulVec_basis hab hcd shift k x, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Petrov–Galerkin modal moment identity: pairing a modal polynomial on `[c, d]` against the
shifted test function `Ψ_i(x - shift)` produces `(d - c)` times `(A_j(t) U)_i`. -/
theorem integral_modalEval_mul_shifted_test {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (shift : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    ∫ x in c..d, modalEval a b U (a + ((b - a) / (d - c)) * (x - c)) *
      (cellLegendrePoly a b i.val).eval (x - shift) =
      (d - c) * ((shiftedLegendreGram a b c d shift k).mulVec U) i := by
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.ne'
  have hfun : ∀ x : ℝ, modalEval a b U (a + ((b - a) / (d - c)) * (x - c)) *
      (cellLegendrePoly a b i.val).eval (x - shift) = ∑ m : Fin (k + 1), U m *
        ((cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) *
          (cellLegendrePoly a b i.val).eval (x - shift)) := fun x ↦ by
    simp only [modalEval_def, Finset.sum_mul, mul_assoc]
  simp_rw [hfun]
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))), IntervalIntegrable (fun x : ℝ ↦ U m *
      ((cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) *
        (cellLegendrePoly a b i.val).eval (x - shift))) MeasureTheory.volume c d := fun m _ ↦ by
    have h1 : Continuous fun x : ℝ ↦
        (cellLegendrePoly a b m.val).eval (a + ((b - a) / (d - c)) * (x - c)) := by
      simp_rw [cellLegendrePoly_eval_affine hab c d m.val]; exact poly_eval_continuous _
    have h2 : Continuous fun x : ℝ ↦ (cellLegendrePoly a b i.val).eval (x - shift) :=
      (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
    exact (h1.mul h2).const_mul (U m) |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, shiftedLegendreGram_apply]; field_simp [hdc]

/-! ### Shu–Osher Runge–Kutta tableaus and concrete schemes -/

/-- Explicit `s`-stage Shu–Osher Runge–Kutta tableau with lower-triangular stage combination
weights `alpha`, `beta` and stage time abscissas `stageNode : Fin (s + 1) → ℝ`. -/
@[ext]
structure ShuOsherRK (s : ℕ) where
  /-- Convex/linear stage combination weights `α_{i, l}` for `0 ≤ l ≤ i < s`. -/
  alpha : (i : Fin s) → Fin (i.val + 1) → ℝ
  /-- Explicit operator evaluation weights `β_{i, l}` for `0 ≤ l ≤ i < s`. -/
  beta : (i : Fin s) → Fin (i.val + 1) → ℝ
  /-- Stage time abscissas `d_0, ..., d_s` with `t^{(l)} = t^n + d_l Δt`. -/
  stageNode : Fin (s + 1) → ℝ

namespace ShuOsherRK

/-- Unit row-sum normalization of `alpha` together with endpoint bounds `d_0 = 0`, `d_s = 1`. -/
def IsRowNormalized {s : ℕ} (rk : ShuOsherRK s) : Prop :=
  (∀ i : Fin s, ∑ l : Fin (i.val + 1), rk.alpha i l = 1) ∧
    rk.stageNode 0 = 0 ∧ rk.stageNode (Fin.last s) = 1

@[simp, grind =]
theorem isRowNormalized_iff {s : ℕ} (rk : ShuOsherRK s) :
    rk.IsRowNormalized ↔ (∀ i : Fin s, ∑ l : Fin (i.val + 1), rk.alpha i l = 1) ∧
      rk.stageNode 0 = 0 ∧ rk.stageNode (Fin.last s) = 1 := Iff.rfl

/-- Stage-time consistency: row normalization plus `∑_{l=0}^i (α_{i, l} d_l + β_{i, l}) = d_{i+1}`
at every stage `i : Fin s`. -/
def IsStageTimeConsistent {s : ℕ} (rk : ShuOsherRK s) : Prop :=
  rk.IsRowNormalized ∧ ∀ i : Fin s,
    ∑ l : Fin (i.val + 1), (rk.alpha i l * rk.stageNode ⟨l.val, by omega⟩ + rk.beta i l) =
      rk.stageNode i.succ

@[simp, grind =]
theorem isStageTimeConsistent_iff {s : ℕ} (rk : ShuOsherRK s) :
    rk.IsStageTimeConsistent ↔ rk.IsRowNormalized ∧ ∀ i : Fin s,
      ∑ l : Fin (i.val + 1), (rk.alpha i l * rk.stageNode ⟨l.val, by omega⟩ + rk.beta i l) =
        rk.stageNode i.succ := Iff.rfl

/-- Strong-stability-preserving sign condition: all `alpha` and `beta` entries are nonnegative. -/
def IsNonnegSSP {s : ℕ} (rk : ShuOsherRK s) : Prop :=
  (∀ i l, 0 ≤ rk.alpha i l) ∧ (∀ i l, 0 ≤ rk.beta i l)

@[simp, grind =]
theorem isNonnegSSP_iff {s : ℕ} (rk : ShuOsherRK s) :
    rk.IsNonnegSSP ↔ (∀ i l, 0 ≤ rk.alpha i l) ∧ (∀ i l, 0 ≤ rk.beta i l) := Iff.rfl

/-- Recursive effective quadrature weights `w_{r, j}` accumulating the contribution of stage
forcing `g_j` (`0 ≤ j < r`) at stage `r : Fin (s + 1)`. -/
def effectiveWeight {s : ℕ} (rk : ShuOsherRK s) (r : Fin (s + 1)) : Fin r.val → ℝ :=
  match r with
  | ⟨0, _⟩ => fun j ↦ Fin.elim0 j
  | ⟨i + 1, hm⟩ => fun j ↦
    rk.beta ⟨i, Nat.lt_of_succ_lt_succ hm⟩ j + ∑ l : Fin (i + 1),
      if hjl : j.val < l.val then
        rk.alpha ⟨i, Nat.lt_of_succ_lt_succ hm⟩ l *
          rk.effectiveWeight ⟨l.val, by omega⟩ ⟨j.val, hjl⟩
      else 0
termination_by r.val

theorem effectiveWeight_zero {s : ℕ} (rk : ShuOsherRK s) (j : Fin (0 : Fin (s + 1)).val) :
    rk.effectiveWeight 0 j = Fin.elim0 j := Fin.elim0 j

theorem effectiveWeight_mk_succ {s i : ℕ} (rk : ShuOsherRK s) (hm : i + 1 < s + 1)
    (j : Fin (i + 1)) :
    rk.effectiveWeight ⟨i + 1, hm⟩ j =
      rk.beta ⟨i, Nat.lt_of_succ_lt_succ hm⟩ j + ∑ l : Fin (i + 1),
        if hjl : j.val < l.val then
          rk.alpha ⟨i, Nat.lt_of_succ_lt_succ hm⟩ l *
            rk.effectiveWeight ⟨l.val, by omega⟩ ⟨j.val, hjl⟩
        else 0 := by
  conv_lhs => unfold effectiveWeight

@[simp, grind =]
theorem effectiveWeight_succ {s : ℕ} (rk : ShuOsherRK s) (i : Fin s) (j : Fin (i.val + 1)) :
    rk.effectiveWeight i.succ j = rk.beta i j + ∑ l : Fin (i.val + 1),
      if hjl : j.val < l.val then
        rk.alpha i l * rk.effectiveWeight ⟨l.val, by omega⟩ ⟨j.val, hjl⟩
      else 0 :=
  effectiveWeight_mk_succ rk i.succ.isLt j

/-- Canonical pure quadrature stage sequence `Y_0 = y0`,
`Y_{i+1} = ∑_{l=0}^i (α_{i, l} • Y_l + (dt * β_{i, l}) • g_l)` in an `ℝ`-module `E`. -/
def quadratureStage {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rk : ShuOsherRK s) (dt : ℝ) (g : Fin s → E) (y0 : E) (r : Fin (s + 1)) : E :=
  match r with
  | ⟨0, _⟩ => y0
  | ⟨i + 1, hm⟩ => ∑ l : Fin (i + 1),
      (rk.alpha ⟨i, Nat.lt_of_succ_lt_succ hm⟩ l • rk.quadratureStage dt g y0 ⟨l.val, by omega⟩ +
        (dt * rk.beta ⟨i, Nat.lt_of_succ_lt_succ hm⟩ l) • g ⟨l.val, by omega⟩)
termination_by r.val

@[simp, grind =]
theorem quadratureStage_zero {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rk : ShuOsherRK s) (dt : ℝ) (g : Fin s → E) (y0 : E) :
    rk.quadratureStage dt g y0 0 = y0 := by
  change rk.quadratureStage dt g y0 ⟨0, Nat.zero_lt_succ s⟩ = y0
  conv_lhs => unfold quadratureStage

@[simp, grind =]
theorem quadratureStage_succ {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rk : ShuOsherRK s) (dt : ℝ) (g : Fin s → E) (y0 : E) (i : Fin s) :
    rk.quadratureStage dt g y0 i.succ = ∑ l : Fin (i.val + 1),
      (rk.alpha i l • rk.quadratureStage dt g y0 ⟨l.val, by omega⟩ +
        (dt * rk.beta i l) • g ⟨l.val, by omega⟩) := by
  change rk.quadratureStage dt g y0 ⟨i.val + 1, i.succ.isLt⟩ = _
  conv_lhs => unfold quadratureStage

private theorem sum_fin_lt_dite {E : Type*} [AddCommMonoid E] {n r : ℕ} (hr : r ≤ n)
    (f : Fin r → E) :
    (∑ j : Fin n, if h : j.val < r then f ⟨j.val, h⟩ else 0) = ∑ j' : Fin r, f j' := by
  induction n with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; have hj := j.isLt; simp [hj]
    · rw [Fin.sum_univ_castSucc, Fin.val_last]
      have hnot : ¬ m < r := by omega
      simp only [hnot, ↓reduceDIte, add_zero]
      simpa [Fin.val_castSucc] using ih (Nat.le_of_lt_succ hlt)

/-- **Pure Quadrature Unrolling**: on any stage sequence `Y : Fin (s + 1) → E` satisfying
`Y 0 = y0` and `Y (i + 1) = ∑ l, (α_{i, l} • Y l + (dt * β_{i, l}) • g l)`, row normalization
yields `Y r = y0 + dt • ∑ j : Fin r.val, w_{r, j} • g j` at every stage `r`. -/
theorem IsRowNormalized.eq_add_smul_sum_effectiveWeight {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized)
    {dt : ℝ} {g : Fin s → E} {y0 : E} {Y : Fin (s + 1) → E} (hY0 : Y 0 = y0)
    (hYsucc : ∀ i : Fin s, Y i.succ = ∑ l : Fin (i.val + 1),
      (rk.alpha i l • Y ⟨l.val, by omega⟩ + (dt * rk.beta i l) • g ⟨l.val, by omega⟩))
    (r : Fin (s + 1)) :
    Y r = y0 + dt • ∑ j : Fin r.val, rk.effectiveWeight r j • g ⟨j.val, by omega⟩ := by
  obtain ⟨m, hm⟩ := r
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | i
    · change Y 0 = y0 + dt • ∑ j : Fin 0, rk.effectiveWeight 0 j • g ⟨j.val, by omega⟩
      rw [hY0, Fin.sum_univ_zero, smul_zero, add_zero]
    · have hi : i < s := by omega
      change Y (⟨i, hi⟩ : Fin s).succ =
        y0 + dt • ∑ j : Fin (i + 1), rk.effectiveWeight (⟨i, hi⟩ : Fin s).succ j •
          g ⟨j.val, by omega⟩
      rw [hYsucc ⟨i, hi⟩]
      have hl_eq : ∀ l : Fin (i + 1),
          rk.alpha ⟨i, hi⟩ l • Y ⟨l.val, by omega⟩ +
            (dt * rk.beta ⟨i, hi⟩ l) • g ⟨l.val, by omega⟩ =
          rk.alpha ⟨i, hi⟩ l • y0 + (dt • (rk.beta ⟨i, hi⟩ l • g ⟨l.val, by omega⟩) +
            dt • ∑ j : Fin (i + 1),
              if hjl : j.val < l.val then
                (rk.alpha ⟨i, hi⟩ l *
                  rk.effectiveWeight ⟨l.val, by omega⟩ ⟨j.val, hjl⟩) • g ⟨j.val, by omega⟩
              else 0) := fun l ↦ by
        rw [ih l.val (by omega) (by omega), smul_add,
          ← sum_fin_lt_dite l.isLt.le
            (fun j' ↦ rk.effectiveWeight ⟨l.val, by omega⟩ j' • g ⟨j'.val, by omega⟩),
          smul_comm (rk.alpha ⟨i, hi⟩ l) dt, Finset.smul_sum, mul_smul, add_assoc]
        congr 1; rw [add_comm]; congr 1
        exact congrArg (fun v : E ↦ dt • v)
          (Finset.sum_congr rfl fun j _ ↦ by split_ifs with hjl <;> simp [smul_smul])
      simp_rw [hl_eq, Finset.sum_add_distrib, ← Finset.sum_smul, hrk.1 ⟨i, hi⟩, one_smul,
        ← Finset.smul_sum]
      congr 1; rw [← smul_add, Finset.sum_comm, ← Finset.sum_add_distrib]
      refine congrArg (dt • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [effectiveWeight_succ, add_smul, Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> simp

/-- Final-stage specialization (`r = Fin.last s`) of pure quadrature unrolling. -/
theorem IsRowNormalized.eq_add_smul_sum_effectiveWeight_last {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized)
    {dt : ℝ} {g : Fin s → E} {y0 : E} {Y : Fin (s + 1) → E} (hY0 : Y 0 = y0)
    (hYsucc : ∀ i : Fin s, Y i.succ = ∑ l : Fin (i.val + 1),
      (rk.alpha i l • Y ⟨l.val, by omega⟩ + (dt * rk.beta i l) • g ⟨l.val, by omega⟩)) :
    Y (Fin.last s) = y0 + dt • ∑ l : Fin s, rk.effectiveWeight (Fin.last s) l • g l :=
  hrk.eq_add_smul_sum_effectiveWeight hY0 hYsucc (Fin.last s)

/-- Explicit formula for `quadratureStage` in terms of `effectiveWeight` under row normalization. -/
theorem IsRowNormalized.quadratureStage_eq_add_smul_sum_effectiveWeight {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized)
    (dt : ℝ) (g : Fin s → E) (y0 : E) (r : Fin (s + 1)) :
    rk.quadratureStage dt g y0 r =
      y0 + dt • ∑ j : Fin r.val, rk.effectiveWeight r j • g ⟨j.val, by omega⟩ :=
  hrk.eq_add_smul_sum_effectiveWeight (Y := rk.quadratureStage dt g y0)
    (quadratureStage_zero rk dt g y0) (quadratureStage_succ rk dt g y0) r

/-- Every row-normalized Shu–Osher RK scheme preserves any linear functional `I : E →ₗ[ℝ] ℝ`
annihilating the stage forcing vectors `L l`. -/
theorem IsRowNormalized.map_stage_eq {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {rk : ShuOsherRK s} (hrk : rk.IsRowNormalized) (I : E →ₗ[ℝ] ℝ)
    {dt : ℝ} {L : Fin s → E} (hL : ∀ l : Fin s, I (L l) = 0) {Y : Fin (s + 1) → E}
    (hYsucc : ∀ i : Fin s, Y i.succ = ∑ l : Fin (i.val + 1),
      (rk.alpha i l • Y ⟨l.val, by omega⟩ + (dt * rk.beta i l) • L ⟨l.val, by omega⟩))
    (r : Fin (s + 1)) : I (Y r) = I (Y 0) := by
  rw [hrk.eq_add_smul_sum_effectiveWeight rfl hYsucc r, map_add, map_smul, map_sum]
  simp [map_smul, hL]

/-- **Stage-Node Weight Sum**: under `IsStageTimeConsistent`, the effective quadrature weights at
stage `r` sum to the stage time abscissa `rk.stageNode r`. -/
theorem sum_effectiveWeight_eq_stageNode {s : ℕ} {rk : ShuOsherRK s}
    (hrk : rk.IsStageTimeConsistent) (r : Fin (s + 1)) :
    (∑ l : Fin r.val, rk.effectiveWeight r l) = rk.stageNode r := by
  have h := hrk.1.eq_add_smul_sum_effectiveWeight (dt := 1) (g := fun _ ↦ (1 : ℝ)) (y0 := 0)
    (Y := rk.stageNode) hrk.1.2.1
    (fun i ↦ by rw [← hrk.2 i]; exact Finset.sum_congr rfl fun _ _ ↦ by simp) r
  simpa using h.symm

/-- Under `IsStageTimeConsistent`, the final-stage effective quadrature weights sum to `1`. -/
theorem sum_effectiveWeight_last_eq_one {s : ℕ} {rk : ShuOsherRK s}
    (hrk : rk.IsStageTimeConsistent) :
    (∑ l : Fin s, rk.effectiveWeight (Fin.last s) l) = 1 :=
  (sum_effectiveWeight_eq_stageNode hrk (Fin.last s)).trans hrk.1.2.2

/-- Second-order quadrature condition for a Shu–Osher RK tableau: stage-time consistency together
with `∑_{l=0}^{s-1} w_{s, l} d_l = 1 / 2`. -/
def HasQuadratureOrderTwo {s : ℕ} (rk : ShuOsherRK s) : Prop :=
  rk.IsStageTimeConsistent ∧
    (∑ l : Fin s, rk.effectiveWeight (Fin.last s) l * rk.stageNode l.castSucc) = 1 / 2

@[simp, grind =]
theorem hasQuadratureOrderTwo_iff {s : ℕ} (rk : ShuOsherRK s) :
    rk.HasQuadratureOrderTwo ↔ rk.IsStageTimeConsistent ∧
      (∑ l : Fin s, rk.effectiveWeight (Fin.last s) l * rk.stageNode l.castSucc) = 1 / 2 :=
  Iff.rfl

/-- Under `HasQuadratureOrderTwo`, the final-stage effective quadrature rule integrates every
affine function of time `t ↦ c₀ + c₁ * (t - t₀)` over `[t₀, t₀ + dt]` without error. -/
theorem HasQuadratureOrderTwo.sum_effectiveWeight_affine_eq_integral {s : ℕ} {rk : ShuOsherRK s}
    (hrk : rk.HasQuadratureOrderTwo) (t₀ dt c₀ c₁ : ℝ) :
    dt * (∑ l : Fin s,
        rk.effectiveWeight (Fin.last s) l * (c₀ + c₁ * (dt * rk.stageNode l.castSucc))) =
      ∫ t in t₀..(t₀ + dt), (c₀ + c₁ * (t - t₀)) := by
  have hsum1 := sum_effectiveWeight_last_eq_one hrk.1
  have hlin : ∀ l : Fin s,
      rk.effectiveWeight (Fin.last s) l * (c₀ + c₁ * (dt * rk.stageNode l.castSucc)) =
        c₀ * rk.effectiveWeight (Fin.last s) l +
          (c₁ * dt) * (rk.effectiveWeight (Fin.last s) l * rk.stageNode l.castSucc) :=
    fun _ ↦ by ring
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hrk.2]
  have hint : ∫ t in t₀..(t₀ + dt), (c₀ + c₁ * (t - t₀)) = c₀ * dt + c₁ * (dt ^ 2 / 2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ c₀ + c₁ * u) t₀, sub_self,
      add_sub_cancel_left]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (0 : ℝ) dt :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) MeasureTheory.volume (0 : ℝ) dt :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have hpow1 : ∫ x in (0 : ℝ)..dt, x = dt ^ 2 / 2 := by simp
    rw [hpow1, smul_eq_mul]; ring
  rw [hint]; ring

end ShuOsherRK

/-- Explicit 1-stage first-order forward Euler tableau in Shu–Osher form. -/
def forwardEulerShuOsher : ShuOsherRK 1 where
  alpha _ _ := 1
  beta _ _ := 1
  stageNode | 0 => 0 | 1 => 1

/-- Explicit 2-stage second-order SSP Runge–Kutta (Heun) tableau in Shu–Osher form. -/
noncomputable def sspRK2ShuOsher : ShuOsherRK 2 where
  alpha | ⟨0, _⟩, _ => 1 | ⟨1, _⟩, _ => 1 / 2
  beta | ⟨0, _⟩, _ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2
  stageNode | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1

/-- Explicit 3-stage third-order SSP Shu–Osher Runge–Kutta tableau. -/
noncomputable def sspRK3ShuOsher : ShuOsherRK 3 where
  alpha
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 3 / 4 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 4
    | ⟨2, _⟩, ⟨0, _⟩ => 1 / 3 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 2 / 3
  beta
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 4
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 2 / 3
  stageNode | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 / 2 | ⟨3, _⟩ => 1

/-- Classical 4-stage fourth-order Runge–Kutta tableau written in Shu–Osher form. -/
noncomputable def rk4ShuOsher : ShuOsherRK 4 where
  alpha
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 0
    | ⟨3, _⟩, ⟨0, _⟩ => -1 / 3 | ⟨3, _⟩, ⟨1, _⟩ => 1 / 3
    | ⟨3, _⟩, ⟨2, _⟩ => 2 / 3 | ⟨3, _⟩, ⟨3, _⟩ => 1 / 3
  beta
    | ⟨0, _⟩, _ => 1 / 2
    | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 1
    | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨3, _⟩, ⟨2, _⟩ => 0 | ⟨3, _⟩, ⟨3, _⟩ => 1 / 6
  stageNode | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 2 | ⟨2, _⟩ => 1 / 2 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 1

private theorem effectiveWeight_one_eq {s : ℕ} (rk : ShuOsherRK s) (hm : 1 < s + 1) (j : Fin 1) :
    rk.effectiveWeight ⟨1, hm⟩ j = rk.beta ⟨0, by omega⟩ j := by
  rw [ShuOsherRK.effectiveWeight_mk_succ (i := 0), Fin.sum_univ_one]; simp

private theorem effectiveWeight_two_eq {s : ℕ} (rk : ShuOsherRK s) (hm : 2 < s + 1) (j : Fin 2) :
    rk.effectiveWeight ⟨2, hm⟩ j = rk.beta ⟨1, by omega⟩ j +
      if hj : j.val < 1 then rk.alpha ⟨1, by omega⟩ 1 * rk.beta ⟨0, by omega⟩ ⟨j.val, hj⟩
      else 0 := by
  rw [ShuOsherRK.effectiveWeight_mk_succ (i := 1), Fin.sum_univ_two]
  have hj0 : ¬ j.val < 0 := Nat.not_lt_zero _
  simp only [Fin.val_zero, Fin.val_one, hj0, ↓reduceDIte, zero_add]
  by_cases hj : j.val < 1
  · simp only [hj, ↓reduceDIte]; rw [effectiveWeight_one_eq]
  · simp only [hj, ↓reduceDIte]

private theorem effectiveWeight_three_eq {s : ℕ} (rk : ShuOsherRK s) (hm : 3 < s + 1) (j : Fin 3) :
    rk.effectiveWeight ⟨3, hm⟩ j = rk.beta ⟨2, by omega⟩ j +
      ((if hj1 : j.val < 1 then
          rk.alpha ⟨2, by omega⟩ 1 * rk.beta ⟨0, by omega⟩ ⟨j.val, hj1⟩ else 0) +
        if hj2 : j.val < 2 then rk.alpha ⟨2, by omega⟩ 2 * (rk.beta ⟨1, by omega⟩ ⟨j.val, hj2⟩ +
          if hj1 : j.val < 1 then
            rk.alpha ⟨1, by omega⟩ 1 * rk.beta ⟨0, by omega⟩ ⟨j.val, hj1⟩ else 0) else 0) := by
  rw [ShuOsherRK.effectiveWeight_mk_succ (i := 2), Fin.sum_univ_three]
  have hj0 : ¬ j.val < 0 := Nat.not_lt_zero _
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hj0, ↓reduceDIte, zero_add]
  congr 1; congr 1
  · by_cases hj1 : j.val < 1
    · simp only [hj1, ↓reduceDIte]; rw [effectiveWeight_one_eq]
    · simp only [hj1, ↓reduceDIte]
  · by_cases hj2 : j.val < 2
    · simp only [hj2, ↓reduceDIte]; rw [effectiveWeight_two_eq]
    · simp only [hj2, ↓reduceDIte]

private theorem isStageTimeConsistent_of_fin {s : ℕ} {rk : ShuOsherRK s}
    (hα : ∀ i : Fin s, ∑ l : Fin (i.val + 1), rk.alpha i l = 1)
    (hd0 : rk.stageNode 0 = 0) (hds : rk.stageNode (Fin.last s) = 1)
    (ht : ∀ i : Fin s,
      ∑ l : Fin (i.val + 1), (rk.alpha i l * rk.stageNode ⟨l.val, by omega⟩ + rk.beta i l) =
        rk.stageNode i.succ) : rk.IsStageTimeConsistent := ⟨⟨hα, hd0, hds⟩, ht⟩

/-- `forwardEulerShuOsher` is stage-time consistent. -/
theorem isStageTimeConsistent_forwardEulerShuOsher :
    forwardEulerShuOsher.IsStageTimeConsistent := by
  refine isStageTimeConsistent_of_fin (fun i ↦ ?_) rfl rfl (fun i ↦ ?_) <;>
    fin_cases i <;> dsimp only <;>
    norm_num [Fin.sum_univ_castSucc, Fin.sum_univ_zero, forwardEulerShuOsher]

/-- `forwardEulerShuOsher` has nonnegative SSP coefficients. -/
theorem isNonnegSSP_forwardEulerShuOsher : forwardEulerShuOsher.IsNonnegSSP := by
  refine ⟨?_, ?_⟩ <;> simp [forwardEulerShuOsher]

/-- `forwardEulerShuOsher` does not have quadrature order two. -/
theorem not_hasQuadratureOrderTwo_forwardEulerShuOsher :
    ¬ forwardEulerShuOsher.HasQuadratureOrderTwo := by
  rintro ⟨_, h2⟩
  change (∑ l : Fin 1, forwardEulerShuOsher.effectiveWeight ⟨1, by decide⟩ l *
      forwardEulerShuOsher.stageNode l.castSucc) = 1 / 2 at h2
  rw [Fin.sum_univ_one, effectiveWeight_one_eq] at h2; norm_num [forwardEulerShuOsher] at h2

/-- `sspRK2ShuOsher` is stage-time consistent. -/
theorem isStageTimeConsistent_sspRK2ShuOsher : sspRK2ShuOsher.IsStageTimeConsistent := by
  refine isStageTimeConsistent_of_fin (fun i ↦ ?_) rfl rfl (fun i ↦ ?_) <;>
    fin_cases i <;> dsimp only <;>
    norm_num [Fin.sum_univ_castSucc, Fin.sum_univ_zero, sspRK2ShuOsher]

/-- `sspRK2ShuOsher` has nonnegative SSP coefficients. -/
theorem isNonnegSSP_sspRK2ShuOsher : sspRK2ShuOsher.IsNonnegSSP := by
  refine ⟨fun i l ↦ ?_, fun i l ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases l <;> dsimp only <;> norm_num [sspRK2ShuOsher]

/-- `sspRK2ShuOsher` satisfies the second-order quadrature condition. -/
theorem hasQuadratureOrderTwo_sspRK2ShuOsher : sspRK2ShuOsher.HasQuadratureOrderTwo := by
  refine ⟨isStageTimeConsistent_sspRK2ShuOsher, ?_⟩
  change (∑ l : Fin 2, sspRK2ShuOsher.effectiveWeight ⟨2, by decide⟩ l *
      sspRK2ShuOsher.stageNode l.castSucc) = 1 / 2
  rw [Fin.sum_univ_two, effectiveWeight_two_eq, effectiveWeight_two_eq]; norm_num [sspRK2ShuOsher]

/-- `sspRK3ShuOsher` is stage-time consistent. -/
theorem isStageTimeConsistent_sspRK3ShuOsher : sspRK3ShuOsher.IsStageTimeConsistent := by
  refine isStageTimeConsistent_of_fin (fun i ↦ ?_) rfl rfl (fun i ↦ ?_) <;>
    fin_cases i <;> dsimp only <;>
    norm_num [Fin.sum_univ_castSucc, Fin.sum_univ_zero, sspRK3ShuOsher]

/-- `sspRK3ShuOsher` has nonnegative SSP coefficients. -/
theorem isNonnegSSP_sspRK3ShuOsher : sspRK3ShuOsher.IsNonnegSSP := by
  refine ⟨fun i l ↦ ?_, fun i l ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases l <;> dsimp only <;> norm_num [sspRK3ShuOsher]

/-- Explicit final-stage effective quadrature weights `(1/6, 1/6, 2/3)` of `sspRK3ShuOsher`. -/
theorem effectiveWeight_sspRK3ShuOsher_last :
    sspRK3ShuOsher.effectiveWeight (Fin.last 3) (0 : Fin 3) = 1 / 6 ∧
      sspRK3ShuOsher.effectiveWeight (Fin.last 3) (1 : Fin 3) = 1 / 6 ∧
      sspRK3ShuOsher.effectiveWeight (Fin.last 3) (2 : Fin 3) = 2 / 3 := by
  change sspRK3ShuOsher.effectiveWeight ⟨3, by decide⟩ 0 = 1 / 6 ∧
    sspRK3ShuOsher.effectiveWeight ⟨3, by decide⟩ 1 = 1 / 6 ∧
    sspRK3ShuOsher.effectiveWeight ⟨3, by decide⟩ 2 = 2 / 3
  rw [effectiveWeight_three_eq, effectiveWeight_three_eq, effectiveWeight_three_eq]
  norm_num [sspRK3ShuOsher]

/-- `sspRK3ShuOsher` satisfies the second-order quadrature condition. -/
theorem hasQuadratureOrderTwo_sspRK3ShuOsher : sspRK3ShuOsher.HasQuadratureOrderTwo := by
  obtain ⟨hw0, hw1, hw2⟩ := effectiveWeight_sspRK3ShuOsher_last
  refine ⟨isStageTimeConsistent_sspRK3ShuOsher, ?_⟩
  change (∑ l : Fin 3, sspRK3ShuOsher.effectiveWeight (Fin.last 3) l *
      sspRK3ShuOsher.stageNode l.castSucc) = 1 / 2
  rw [Fin.sum_univ_three, hw0, hw1, hw2]; norm_num [sspRK3ShuOsher]

/-- `rk4ShuOsher` is stage-time consistent. -/
theorem isStageTimeConsistent_rk4ShuOsher : rk4ShuOsher.IsStageTimeConsistent := by
  refine isStageTimeConsistent_of_fin (fun i ↦ ?_) rfl rfl (fun i ↦ ?_) <;>
    fin_cases i <;> dsimp only <;>
    norm_num [Fin.sum_univ_castSucc, Fin.sum_univ_zero, rk4ShuOsher]

/-- `rk4ShuOsher` does not have nonnegative SSP coefficients because `α_{3, 0} = -1/3 < 0`. -/
theorem not_isNonnegSSP_rk4ShuOsher : ¬ rk4ShuOsher.IsNonnegSSP := by
  rintro ⟨hα, _⟩; have hneg := hα 3 0; norm_num [rk4ShuOsher] at hneg

/-- Explicit final-stage effective quadrature weights `(1/6, 1/3, 1/3, 1/6)` of `rk4ShuOsher`. -/
theorem effectiveWeight_rk4ShuOsher_last :
    rk4ShuOsher.effectiveWeight (Fin.last 4) (0 : Fin 4) = 1 / 6 ∧
      rk4ShuOsher.effectiveWeight (Fin.last 4) (1 : Fin 4) = 1 / 3 ∧
      rk4ShuOsher.effectiveWeight (Fin.last 4) (2 : Fin 4) = 1 / 3 ∧
      rk4ShuOsher.effectiveWeight (Fin.last 4) (3 : Fin 4) = 1 / 6 := by
  have step4 : ∀ j : Fin 4, rk4ShuOsher.effectiveWeight ⟨4, by decide⟩ j =
      rk4ShuOsher.beta 3 j +
        (((if hj1 : j.val < 1 then
            rk4ShuOsher.alpha 3 1 * rk4ShuOsher.effectiveWeight ⟨1, by decide⟩ ⟨j.val, hj1⟩
           else 0) +
          if hj2 : j.val < 2 then
            rk4ShuOsher.alpha 3 2 * rk4ShuOsher.effectiveWeight ⟨2, by decide⟩ ⟨j.val, hj2⟩
          else 0) +
          if hj3 : j.val < 3 then
            rk4ShuOsher.alpha 3 3 * rk4ShuOsher.effectiveWeight ⟨3, by decide⟩ ⟨j.val, hj3⟩
          else 0) := fun j ↦ by
    rw [ShuOsherRK.effectiveWeight_mk_succ (i := 3), Fin.sum_univ_four]
    have hj0 : ¬ j.val < 0 := Nat.not_lt_zero _
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hj0, ↓reduceDIte, zero_add]
    rfl
  change rk4ShuOsher.effectiveWeight ⟨4, by decide⟩ 0 = 1 / 6 ∧
    rk4ShuOsher.effectiveWeight ⟨4, by decide⟩ 1 = 1 / 3 ∧
    rk4ShuOsher.effectiveWeight ⟨4, by decide⟩ 2 = 1 / 3 ∧
    rk4ShuOsher.effectiveWeight ⟨4, by decide⟩ 3 = 1 / 6
  simp only [step4, effectiveWeight_one_eq, effectiveWeight_two_eq, effectiveWeight_three_eq]
  norm_num [rk4ShuOsher]

/-- `rk4ShuOsher` satisfies the second-order quadrature condition. -/
theorem hasQuadratureOrderTwo_rk4ShuOsher : rk4ShuOsher.HasQuadratureOrderTwo := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := effectiveWeight_rk4ShuOsher_last
  refine ⟨isStageTimeConsistent_rk4ShuOsher, ?_⟩
  change (∑ l : Fin 4, rk4ShuOsher.effectiveWeight (Fin.last 4) l *
      rk4ShuOsher.stageNode l.castSucc) = 1 / 2
  rw [Fin.sum_univ_four, hw0, hw1, hw2, hw3]; norm_num [rk4ShuOsher]

end Papers.arxiv_2102_11383
