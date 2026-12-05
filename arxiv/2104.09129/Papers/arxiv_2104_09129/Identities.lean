module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Analysis of
   Bell based Euler polynomials and thier application", arXiv:2104.09129,
   https://arxiv.org/abs/2104.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2104_09129.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Implicit Summation and Derivative Formulae for Bell-Based Euler Polynomials

This module formalizes Sections 4 and 5 of Nabiullah Khan and Saddam Husain, *Analysis of Bell
Based Euler polynomial and their Application* (`arXiv:2104.09129`), over arbitrary commutative
$\mathbb{Q}$-algebras $R$, nontrivial normed $\mathbb{Q}$-algebra fields, $\mathbb{R}$, and
$\mathbb{C}$:

* Implicit summation formulae for ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y)$: addition in
  order and both parameters, unit $x$-shift and forward difference formulas, classical Euler
  specializations, the half-sum identity expressing $\mathcal{B}_n(x; y)$ via
  ${}_{\mathcal{B}}\mathcal{E}_n(x + 1; y) + {}_{\mathcal{B}}\mathcal{E}_n(x; y)$, and the
  falling-factorial/Stirling-second-kind expansion;
* Algebraic and analytic derivative formulae in both variables $x$ and $y$, including the
  polynomial derivatives $\partial_x$ and $\partial_y$, `HasDerivAt` / `deriv` statements on
  normed $\mathbb{Q}$-algebra fields, and the real and complex exponential generating kernel
  partial derivatives.

## Main declarations

- `Papers.arxiv_2104_09129.bellBasedEuler_add`: general addition formula in $(\alpha, x, y)$
- `Papers.arxiv_2104_09129.bellBasedEuler_add_one`,
  `Papers.arxiv_2104_09129.bellBasedEulerPoly_comp_X_add_one`,
  `Papers.arxiv_2104_09129.aeval_euler_add_one`,
  `Papers.arxiv_2104_09129.bellBasedEuler_add_one_sub`: unit shift and forward difference
  identities
- `Papers.arxiv_2104_09129.bivariateBell_eq_half_add_bellBasedEuler`,
  `Papers.arxiv_2104_09129.two_mul_bivariateBell_eq`,
  `Papers.arxiv_2104_09129.pow_eq_half_add_euler`: half-sum formulas for bivariate Bell
  polynomials and monomials
- `Papers.arxiv_2104_09129.bellBasedEuler_eq_sum_descPochhammer_stirlingSecond`,
  `Papers.arxiv_2104_09129.bellBasedEuler_eq_sum_descPochhammer_stirlingSecond_zero`,
  `Papers.arxiv_2104_09129.tsum_descPochhammer_mul_stirlingSecond`,
  `Papers.arxiv_2104_09129.bellBasedEuler_eq_tsum_descPochhammer_stirlingSecond`:
  descending-Pochhammer and Stirling-number expansions
- `Papers.arxiv_2104_09129.derivative_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.hasDerivAt_bellBasedEuler_left`,
  `Papers.arxiv_2104_09129.hasDerivAt_bivariateBell_expKernel_complex`,
  `Papers.arxiv_2104_09129.hasDerivAt_bivariateBell_expKernel_real`: algebraic and analytic
  $\partial_x$ formulas
- `Papers.arxiv_2104_09129.bellBasedEulerPolyInY`,
  `Papers.arxiv_2104_09129.derivative_bellBasedEulerPolyInY`,
  `Papers.arxiv_2104_09129.hasDerivAt_bellBasedEuler_right`,
  `Papers.arxiv_2104_09129.hasDerivAt_bivariateBell_expKernel_right_complex`,
  `Papers.arxiv_2104_09129.hasDerivAt_bivariateBell_expKernel_right_real`: polynomial-in-$y$
  representation, algebraic $\partial_y$ identity, and analytic $\partial_y$ formulas

## Source correspondence

- `main.tex` (`\label{4.1}`–`\label{4.7}`,
  `\label{5.1}`–`\label{5.4}`)

## Formalization notes

- Eq. (4.3) prints a stray `; y` parameter on the right-hand side (`\mathcal{E}_k(x; y)` instead
  of `\mathcal{E}_k(x)`); formalized in repaired form as `aeval_euler_add_one`.
- Eq. (4.7) prints `{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(y)` with constant index `n` instead
  of `{}_{\mathcal{B}}\mathcal{E}_{n-j}^{(\alpha)}(y)` inside the sum over `j`; formalized in
  repaired form as `bellBasedEuler_eq_sum_descPochhammer_stirlingSecond` (and variants).
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset
open scoped Polynomial PowerSeries

/-! ### Implicit Summation Formulae (Section 4) -/

section ImplicitSummation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma half_mul_two_eq_one_ring :
    algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

private lemma two_mul_C_half_eq_one :
    (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul, mul_comm, half_mul_two_eq_one_ring,
    map_one]

/-- Addition formula in the order and both polynomial variables for Bell-based Euler polynomials:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha_1 + \alpha_2)}(x_1 + x_2; y_1 + y_2) =
\sum_{k=0}^n \binom{n}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha_1)}(x_1; y_1)
{}_{\mathcal{B}}\mathcal{E}_{n-k}^{(\alpha_2)}(x_2; y_2)$. -/
theorem bellBasedEuler_add (α₁ α₂ : R) (n : ℕ) (x₁ x₂ y₁ y₂ : R) :
    bellBasedEuler (α₁ + α₂) n (x₁ + x₂) (y₁ + y₂) =
      ∑ k ∈ range (n + 1),
        (n.choose k : R) * bellBasedEuler α₁ k x₁ y₁ * bellBasedEuler α₂ (n - k) x₂ y₂ := by
  have h := bellBasedEulerSeries_add α₁ α₂ x₁ x₂ y₁ y₂
  rw [bellBasedEuler_egf, bellBasedEuler_egf, bellBasedEuler_egf, PowerSeries.egf_mul] at h
  have hid := congrFun (PowerSeries.egf_injective h) n
  rw [hid, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Unit shift identity for Bell-based Euler polynomials in the first variable:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x + 1; y) =
\sum_{k=0}^n \binom{n}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(x; y)$. -/
theorem bellBasedEuler_add_one (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n (x + 1) y =
      ∑ k ∈ range (n + 1), (n.choose k : R) * bellBasedEuler α k x y := by
  have h := bellBasedEuler_add α (0 : R) n x 1 y 0
  rw [add_zero, add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bellBasedEuler_zero_right, higherOrderEuler_zero_left, one_pow, mul_one]

/-- Polynomial unit shift identity for `bellBasedEulerPoly`:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X + 1; y) =
\sum_{k=0}^n \binom{n}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(X; y)$. -/
theorem bellBasedEulerPoly_comp_X_add_one (α y : R) (n : ℕ) :
    (bellBasedEulerPoly α y n).comp (Polynomial.X + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : R[X]) * bellBasedEulerPoly α y k := by
  have h := bellBasedEulerPoly_comp_X_add_C α y n (1 : R)
  simp only [Polynomial.C_1, one_pow, mul_one, Polynomial.C_eq_natCast] at h
  exact h

/-- Unit shift identity for classical Euler polynomials (specializing the Bell-based Euler unit
shift to `α = 1` and `y = 0`):
$\mathcal{E}_n(x + 1) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_k(x)$. -/
theorem aeval_euler_add_one (n : ℕ) (x : R) :
    Polynomial.aeval (x + 1) (Polynomial.euler n) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * Polynomial.aeval x (Polynomial.euler k) := by
  have h := bellBasedEuler_add_one (1 : R) n x 0
  simp_rw [bellBasedEuler_one_zero_right] at h
  exact h

/-- Forward difference summation formula for Bell-based Euler polynomials:
${}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(x + 1; y) -
{}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(x; y) =
\sum_{k=0}^n \binom{n+1}{k} {}_{\mathcal{B}}\mathcal{E}_k^{(\alpha)}(x; y)$. -/
theorem bellBasedEuler_add_one_sub (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α (n + 1) (x + 1) y - bellBasedEuler α (n + 1) x y =
      ∑ k ∈ range (n + 1), ((n + 1).choose k : R) * bellBasedEuler α k x y := by
  have h := bellBasedEuler_add_one α (n + 1) x y
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
  linear_combination h

private lemma exp_mul_bellBasedEulerSeries (α x y : R) :
    PowerSeries.exp R * bellBasedEulerSeries α x y = bellBasedEulerSeries α (x + 1) y := by
  rw [bellBasedEulerSeries_eq_zero_mul_rescale_exp α x y,
    bellBasedEulerSeries_eq_zero_mul_rescale_exp α (x + 1) y,
    ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  ring

/-- Cleared-denominator half-sum identity connecting bivariate Bell polynomials and order-$1$
Bell-based Euler polynomials:
$2 \mathcal{B}_n(x; y) =
{}_{\mathcal{B}}\mathcal{E}_n^{(1)}(x + 1; y) + {}_{\mathcal{B}}\mathcal{E}_n^{(1)}(x; y)$. -/
theorem two_mul_bivariateBell_eq (n : ℕ) (x y : R) :
    (2 : R) * bivariateBell n x y =
      bellBasedEuler 1 n (x + 1) y + bellBasedEuler 1 n x y := by
  have hL : (PowerSeries.exp R + 1) * bellBasedEulerSeries (1 : R) x y =
      PowerSeries.C (2 : R) * PowerSeries.egf (fun m ↦ bivariateBell m x y) := by
    have h2 : (PowerSeries.exp R + 1) * eulerBaseSeries R 1 = PowerSeries.C (2 : R) := by
      rw [eulerBaseSeries_one, PowerSeries.exp_add_one_mul_eulerPoly_zero, map_ofNat]
    rw [bellBasedEulerSeries_def, ← bivariateBell_egf]
    calc
      (PowerSeries.exp R + 1) * (eulerBaseSeries R 1 * PowerSeries.rescale x (PowerSeries.exp R) *
          (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)))
        = ((PowerSeries.exp R + 1) * eulerBaseSeries R 1) *
            (PowerSeries.rescale x (PowerSeries.exp R) *
              (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1))) := by ring
      _ = PowerSeries.C (2 : R) *
            (PowerSeries.rescale x (PowerSeries.exp R) *
              (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1))) := by
          rw [h2]
  have hR : (PowerSeries.exp R + 1) * bellBasedEulerSeries (1 : R) x y =
      PowerSeries.egf (fun m ↦ bellBasedEuler 1 m (x + 1) y + bellBasedEuler 1 m x y) := by
    rw [add_mul, one_mul, exp_mul_bellBasedEulerSeries, bellBasedEuler_egf, bellBasedEuler_egf,
      ← PowerSeries.egf_add]
    rfl
  have hegf := hL.symm.trans hR
  rw [PowerSeries.C_mul_egf] at hegf
  exact congrFun (PowerSeries.egf_injective hegf) n

/-- Half-sum identity expressing bivariate Bell polynomials via order-$1$ Bell-based Euler
polynomials:
$\mathcal{B}_n(x; y) = \frac{1}{2}\left({}_{\mathcal{B}}\mathcal{E}_n^{(1)}(x + 1; y) +
{}_{\mathcal{B}}\mathcal{E}_n^{(1)}(x; y)\right)$. -/
theorem bivariateBell_eq_half_add_bellBasedEuler (n : ℕ) (x y : R) :
    bivariateBell n x y =
      algebraMap ℚ R (1 / 2) * (bellBasedEuler 1 n (x + 1) y + bellBasedEuler 1 n x y) := by
  rw [← two_mul_bivariateBell_eq, ← mul_assoc, half_mul_two_eq_one_ring, one_mul]

/-- At `y = 0`, the bivariate Bell polynomial `bivariateBell n x 0` reduces to `x ^ n`. -/
@[simp]
theorem bivariateBell_zero_right (n : ℕ) (x : R) : bivariateBell n x 0 = x ^ n := by
  rw [← bellBasedEuler_zero_order, bellBasedEuler_zero_right, higherOrderEuler_zero_left]

/-- Classical Euler half-sum identity (specializing the bivariate Bell half-sum to `y = 0`):
$x^n = \frac{1}{2}\left(\mathcal{E}_n(x + 1) + \mathcal{E}_n(x)\right)$. -/
theorem pow_eq_half_add_euler (n : ℕ) (x : R) :
    x ^ n =
      algebraMap ℚ R (1 / 2) *
        (Polynomial.aeval (x + 1) (Polynomial.euler n) +
          Polynomial.aeval x (Polynomial.euler n)) := by
  have h := bivariateBell_eq_half_add_bellBasedEuler n x 0
  rwa [bivariateBell_zero_right, bellBasedEuler_one_zero_right, bellBasedEuler_one_zero_right] at h

private lemma rescale_exp_eq_egf_sum_descPochhammer_stirlingSecond (x : R) :
    PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.egf (fun j ↦ ∑ k ∈ range (j + 1),
        (descPochhammer R k).eval x * (Nat.stirlingSecond j k : R)) := by
  ext j
  rw [← PowerSeries.oneAddPow_exp_sub_one_eq_rescale_exp, PowerSeries.oneAddPow_def,
    PowerSeries.coeff_subst_eq_sum_range _ (by simp [PowerSeries.constantCoeff_exp]) j,
    PowerSeries.coeff_egf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_stirlingSecondPow]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hq : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) *
      algebraMap ℚ R ((Nat.stirlingSecond j k : ℚ) / (j.factorial : ℚ)) =
      algebraMap ℚ R (1 / (j.factorial : ℚ)) * (Nat.stirlingSecond j k : R) := by
    rw [← map_natCast (algebraMap ℚ R) k.factorial,
      ← map_natCast (algebraMap ℚ R) (Nat.stirlingSecond j k), ← map_mul, ← map_mul, ← map_mul]
    congr 1
    field_simp [hk0, hj0]
  linear_combination (descPochhammer R k).eval x * hq

/-- Expansion of Bell-based Euler polynomials in terms of descending Pochhammer symbols, Stirling
numbers of the second kind, and `x = 0` values:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\sum_{j=0}^n \sum_{k=0}^j \binom{n}{j} (x)_k \mathcal{S}_2(j, k)\,
{}_{\mathcal{B}}\mathcal{E}_{n-j}^{(\alpha)}(0; y)$. -/
theorem bellBasedEuler_eq_sum_descPochhammer_stirlingSecond (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : R) * (descPochhammer R k).eval x *
          (Nat.stirlingSecond j k : R) * bellBasedEuler α (n - j) 0 y := by
  have hps : bellBasedEulerSeries α x y =
      PowerSeries.rescale x (PowerSeries.exp R) * bellBasedEulerSeries α 0 y := by
    rw [bellBasedEulerSeries_eq_zero_mul_rescale_exp, mul_comm]
  rw [bellBasedEuler_egf, rescale_exp_eq_egf_sum_descPochhammer_stirlingSecond,
    bellBasedEuler_egf, PowerSeries.egf_mul] at hps
  have hid := congrFun (PowerSeries.egf_injective hps) n
  rw [hid, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Variant of the descending-Pochhammer / Stirling-second-kind expansion expressed directly in
terms of `bellBasedEulerZero`. -/
theorem bellBasedEuler_eq_sum_descPochhammer_stirlingSecond_zero (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : R) * (descPochhammer R k).eval x *
          (Nat.stirlingSecond j k : R) * bellBasedEulerZero α y (n - j) := by
  rw [bellBasedEuler_eq_sum_descPochhammer_stirlingSecond]
  simp_rw [bellBasedEuler_zero_left]

omit [Algebra ℚ R] in
/-- Equivalence between the infinite `tsum` over `k : ℕ` and the finite `range (j + 1)` sum for
$\sum_{k \ge 0} (x)_k \mathcal{S}_2(j, k)$, valid in any topological space structure on `R`. -/
theorem tsum_descPochhammer_mul_stirlingSecond [TopologicalSpace R] (j : ℕ) (x : R) :
    (∑' k : ℕ, (descPochhammer R k).eval x * (Nat.stirlingSecond j k : R)) =
      ∑ k ∈ range (j + 1),
        (descPochhammer R k).eval x * (Nat.stirlingSecond j k : R) := by
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [Nat.stirlingSecond_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]

/-- Infinite-sum form of the descending-Pochhammer / Stirling-second-kind expansion of
Bell-based Euler polynomials, valid for any topology on `R`. -/
theorem bellBasedEuler_eq_tsum_descPochhammer_stirlingSecond [TopologicalSpace R]
    (α : R) (n : ℕ) (x y : R) :
    bellBasedEuler α n x y =
      ∑ j ∈ range (n + 1), ∑' k : ℕ,
        (n.choose j : R) * (descPochhammer R k).eval x *
          (Nat.stirlingSecond j k : R) * bellBasedEuler α (n - j) 0 y := by
  rw [bellBasedEuler_eq_sum_descPochhammer_stirlingSecond]
  refine Finset.sum_congr rfl fun j _ ↦ (tsum_eq_sum fun k hk ↦ ?_).symm
  rw [mem_range, not_lt] at hk
  rw [Nat.stirlingSecond_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, zero_mul]

end ImplicitSummation

/-! ### Algebraic Derivative Formulae (Section 5) -/

section DerivativeFormulae

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Algebraic derivative identity for `bellBasedEulerPoly` with respect to the first variable
over any commutative $\mathbb{Q}$-algebra $R$:
$\frac{d}{dX} {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X; y) =
n\, {}_{\mathcal{B}}\mathcal{E}_{n-1}^{(\alpha)}(X; y)$ for all $n \in \mathbb{N}$. -/
theorem derivative_bellBasedEulerPoly (α y : R) (n : ℕ) :
    Polynomial.derivative (bellBasedEulerPoly α y n) =
      (n : R[X]) * bellBasedEulerPoly α y (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [bellBasedEulerPoly_eq_sum_monomial, bellBasedEulerPoly_eq_sum_monomial,
      Polynomial.derivative_sum, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Polynomial.derivative_monomial, Nat.cast_zero, mul_zero,
      Polynomial.monomial_zero_right, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]
    congr 1
    have hch : ((n + 1 : ℕ) : R) * (n.choose i : R) =
        ((n + 1).choose (i + 1) : R) * ((i + 1 : ℕ) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
    rw [mul_right_comm _ (bellBasedEulerZero α y (n - i)), ← hch]
    ring

/-- Successor form of the algebraic derivative identity for `bellBasedEulerPoly`. -/
theorem derivative_bellBasedEulerPoly_succ (α y : R) (n : ℕ) :
    Polynomial.derivative (bellBasedEulerPoly α y (n + 1)) =
      (n + 1 : R[X]) * bellBasedEulerPoly α y n := by
  simpa using derivative_bellBasedEulerPoly α y (n + 1)

/-- The Bell-based Euler polynomial ${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; Y) \in R[Y]$
viewed as a polynomial in its second variable `y`. -/
noncomputable def bellBasedEulerPolyInY (α x : R) (n : ℕ) : R[X] :=
  bellBasedEuler (Polynomial.C α) n (Polynomial.C x) Polynomial.X

/-- Definitional formula for `bellBasedEulerPolyInY`. -/
theorem bellBasedEulerPolyInY_def (α x : R) (n : ℕ) :
    bellBasedEulerPolyInY α x n =
      bellBasedEuler (Polynomial.C α) n (Polynomial.C x) Polynomial.X := rfl

/-- At `n = 0`, `bellBasedEulerPolyInY α x 0 = 1`. -/
@[simp]
theorem bellBasedEulerPolyInY_zero (α x : R) :
    bellBasedEulerPolyInY α x 0 = 1 := by
  rw [bellBasedEulerPolyInY_def, bellBasedEuler_zero]

/-- Evaluating `bellBasedEulerPolyInY α x n` at `y : R` recovers `bellBasedEuler α n x y`. -/
@[simp]
theorem eval_bellBasedEulerPolyInY (α x : R) (n : ℕ) (y : R) :
    (bellBasedEulerPolyInY α x n).eval y = bellBasedEuler α n x y := by
  rw [bellBasedEulerPolyInY_def, ← Polynomial.coe_evalRingHom, map_bellBasedEuler]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with
`bellBasedEulerPolyInY`. -/
@[simp]
theorem map_bellBasedEulerPolyInY {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α x : R) (n : ℕ) :
    (bellBasedEulerPolyInY α x n).map f = bellBasedEulerPolyInY (f α) (f x) n := by
  rw [bellBasedEulerPolyInY_def, bellBasedEulerPolyInY_def, ← Polynomial.coe_mapRingHom,
    map_bellBasedEuler, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_C,
    Polynomial.map_X]

omit [Algebra ℚ R] in
private lemma polyDeriv_map_C (F : R⟦X⟧) :
    PowerSeries.polyDeriv (PowerSeries.map Polynomial.C F) = 0 :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_polyDeriv, PowerSeries.coeff_map, Polynomial.derivative_C, map_zero]

private lemma exp_sub_one_mul_eulerBaseSeries {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    (PowerSeries.exp A - 1) * eulerBaseSeries A a =
      (-2 : A⟦X⟧) * (eulerBaseSeries A a - eulerBaseSeries A (a - 1)) := by
  have hsub : eulerBaseSeries A (a - 1) =
      eulerBaseSeries A a * (PowerSeries.C (algebraMap ℚ A (1 / 2 : ℚ)) *
        (PowerSeries.exp A + 1)) := by
    rw [sub_eq_add_neg, eulerBaseSeries_add, eulerBaseSeries_neg_one]
  rw [hsub]
  linear_combination
    -(eulerBaseSeries A a * (PowerSeries.exp A + 1)) * two_mul_C_half_eq_one (R := A)

/-- Algebraic derivative identity in the second variable `y` for Bell-based Euler polynomials over
any commutative $\mathbb{Q}$-algebra $R$:
$\frac{\partial}{\partial y} {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
(-2)\left({}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) -
{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha - 1)}(x; y)\right)$. -/
theorem derivative_bellBasedEulerPolyInY (α x : R) (n : ℕ) :
    Polynomial.derivative (bellBasedEulerPolyInY α x n) =
      (-2 : R[X]) * (bellBasedEulerPolyInY α x n - bellBasedEulerPolyInY (α - 1) x n) := by
  let G : (R[X])⟦X⟧ := PowerSeries.C Polynomial.X * (PowerSeries.exp R[X] - 1)
  have hG0 : PowerSeries.constantCoeff G = 0 := by simp [G, PowerSeries.constantCoeff_exp]
  have hexp_eq : PowerSeries.exp R[X] = PowerSeries.map Polynomial.C (PowerSeries.exp R) := by
    rw [PowerSeries.map_exp]
  have hd_exp : PowerSeries.polyDeriv (PowerSeries.exp R[X]) = 0 := by
    rw [hexp_eq]; exact polyDeriv_map_C _
  have hd_G : PowerSeries.polyDeriv G = PowerSeries.exp R[X] - 1 := by
    dsimp [G]
    rw [PowerSeries.polyDeriv_mul, PowerSeries.polyDeriv_C_X, one_mul, map_sub, hd_exp,
      Derivation.map_one_eq_zero, sub_zero, mul_zero, add_zero]
  have hd_subst : PowerSeries.polyDeriv ((PowerSeries.exp R[X]).subst G) =
      (PowerSeries.exp R[X] - 1) * (PowerSeries.exp R[X]).subst G := by
    rw [PowerSeries.polyDeriv_subst _ hG0, hd_exp, PowerSeries.subst_zero, zero_add,
      PowerSeries.derivative_exp, hd_G, mul_comm]
  have hbase_map :
      eulerBaseSeries R[X] (Polynomial.C α) * PowerSeries.rescale (Polynomial.C x)
          (PowerSeries.exp R[X]) =
        PowerSeries.map Polynomial.C
          (eulerBaseSeries R α * PowerSeries.rescale x (PowerSeries.exp R)) := by
    rw [map_mul, map_eulerBaseSeries]
    congr 1
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow,
      RingHom.map_rat_algebraMap]
  have hd_base :
      PowerSeries.polyDeriv (eulerBaseSeries R[X] (Polynomial.C α) *
        PowerSeries.rescale (Polynomial.C x) (PowerSeries.exp R[X])) = 0 := by
    rw [hbase_map]; exact polyDeriv_map_C _
  have hpd_series :
      PowerSeries.polyDeriv (bellBasedEulerSeries (Polynomial.C α) (Polynomial.C x) Polynomial.X) =
        (PowerSeries.exp R[X] - 1) *
          bellBasedEulerSeries (Polynomial.C α) (Polynomial.C x) Polynomial.X := by
    rw [bellBasedEulerSeries_def, PowerSeries.polyDeriv_mul, hd_base, zero_mul, zero_add, hd_subst]
    change _ = _ * (_ * _ * (PowerSeries.exp R[X]).subst G)
    ring
  have h_ode :
      (PowerSeries.exp R[X] - 1) *
          bellBasedEulerSeries (Polynomial.C α) (Polynomial.C x) Polynomial.X =
        (-2 : (R[X])⟦X⟧) *
          (bellBasedEulerSeries (Polynomial.C α) (Polynomial.C x) Polynomial.X -
            bellBasedEulerSeries (Polynomial.C (α - 1)) (Polynomial.C x) Polynomial.X) := by
    have he := exp_sub_one_mul_eulerBaseSeries (A := R[X]) (Polynomial.C α)
    rw [← map_one Polynomial.C, ← map_sub Polynomial.C] at he
    rw [bellBasedEulerSeries_def, bellBasedEulerSeries_def, ← mul_assoc, ← mul_assoc, he,
      mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_sub]
    ring
  have hseries := hpd_series.trans h_ode
  rw [bellBasedEuler_egf, bellBasedEuler_egf, PowerSeries.polyDeriv_egf] at hseries
  have hrhs : (-2 : (R[X])⟦X⟧) *
      (PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY α x m) -
        PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY (α - 1) x m)) =
      PowerSeries.egf (fun m ↦
        (-2 : R[X]) * (bellBasedEulerPolyInY α x m - bellBasedEulerPolyInY (α - 1) x m)) := by
    have hsub : PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY α x m) -
        PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY (α - 1) x m) =
        PowerSeries.egf
          (fun m ↦ bellBasedEulerPolyInY α x m - bellBasedEulerPolyInY (α - 1) x m) := by
      ext m
      rw [map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf, mul_sub]
    change (-PowerSeries.C (2 : R[X])) * _ = _
    rw [hsub, ← map_neg PowerSeries.C (2 : R[X]), PowerSeries.C_mul_egf]
  change PowerSeries.egf (fun m ↦ Polynomial.derivative (bellBasedEulerPolyInY α x m)) =
      (-2 : (R[X])⟦X⟧) *
        (PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY α x m) -
          PowerSeries.egf (fun m ↦ bellBasedEulerPolyInY (α - 1) x m)) at hseries
  rw [hrhs] at hseries
  exact congrFun (PowerSeries.egf_injective hseries) n

end DerivativeFormulae

/-! ### Analytic Derivative Formulae (Section 5) -/

section AnalyticDerivatives

/-- Analytic `HasDerivAt` formula with respect to `x` for Bell-based Euler polynomials over any
nontrivially normed $\mathbb{Q}$-algebra field (in particular $\mathbb{R}$ and $\mathbb{C}$). -/
theorem hasDerivAt_bellBasedEuler_left {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (n : ℕ) (x y : 𝕜) :
    HasDerivAt (fun t ↦ bellBasedEuler α n t y)
      ((n : 𝕜) * bellBasedEuler α (n - 1) x y) x := by
  have h := (bellBasedEulerPoly α y n).hasDerivAt x
  simp_rw [← bellBasedEuler_def] at h
  rw [derivative_bellBasedEulerPoly, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← bellBasedEuler_def] at h
  exact h

/-- Analytic `deriv` formula with respect to `x` for Bell-based Euler polynomials over any
nontrivially normed $\mathbb{Q}$-algebra field. -/
theorem deriv_bellBasedEuler_left {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (n : ℕ) (x y : 𝕜) :
    deriv (fun t ↦ bellBasedEuler α n t y) x = (n : 𝕜) * bellBasedEuler α (n - 1) x y :=
  (hasDerivAt_bellBasedEuler_left α n x y).deriv

/-- Complex analytic `HasDerivAt` formula with respect to `x` for the bivariate Bell exponential
generating kernel $\exp(x t + y(e^t - 1))$. -/
theorem hasDerivAt_bivariateBell_expKernel_complex (t x y : ℂ) :
    HasDerivAt (fun u ↦ Complex.exp (u * t + y * (Complex.exp t - 1)))
      (t * Complex.exp (x * t + y * (Complex.exp t - 1))) x := by
  have h := (((hasDerivAt_id x).mul_const t).add_const (y * (Complex.exp t - 1))).cexp
  simpa [mul_comm t] using h

/-- Complex `deriv` formula with respect to `x` for $\exp(x t + y(e^t - 1))$. -/
theorem deriv_bivariateBell_expKernel_complex (t x y : ℂ) :
    deriv (fun u ↦ Complex.exp (u * t + y * (Complex.exp t - 1))) x =
      t * Complex.exp (x * t + y * (Complex.exp t - 1)) :=
  (hasDerivAt_bivariateBell_expKernel_complex t x y).deriv

/-- Real analytic `HasDerivAt` formula with respect to `x` for the bivariate Bell exponential
generating kernel $\exp(x t + y(e^t - 1))$. -/
theorem hasDerivAt_bivariateBell_expKernel_real (t x y : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (u * t + y * (Real.exp t - 1)))
      (t * Real.exp (x * t + y * (Real.exp t - 1))) x := by
  have h := (((hasDerivAt_id x).mul_const t).add_const (y * (Real.exp t - 1))).exp
  simpa [mul_comm t] using h

/-- Real `deriv` formula with respect to `x` for $\exp(x t + y(e^t - 1))$. -/
theorem deriv_bivariateBell_expKernel_real (t x y : ℝ) :
    deriv (fun u ↦ Real.exp (u * t + y * (Real.exp t - 1))) x =
      t * Real.exp (x * t + y * (Real.exp t - 1)) :=
  (hasDerivAt_bivariateBell_expKernel_real t x y).deriv

/-- Analytic `HasDerivAt` formula with respect to `y` for Bell-based Euler polynomials over any
nontrivially normed $\mathbb{Q}$-algebra field:
$\frac{\partial}{\partial y}{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
(-2)\left({}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) -
{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha - 1)}(x; y)\right)$. -/
theorem hasDerivAt_bellBasedEuler_right {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (n : ℕ) (x y : 𝕜) :
    HasDerivAt (fun v ↦ bellBasedEuler α n x v)
      ((-2 : 𝕜) * (bellBasedEuler α n x y - bellBasedEuler (α - 1) n x y)) y := by
  have h := (bellBasedEulerPolyInY α x n).hasDerivAt y
  simp_rw [eval_bellBasedEulerPolyInY] at h
  rw [derivative_bellBasedEulerPolyInY, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_ofNat, Polynomial.eval_sub, eval_bellBasedEulerPolyInY,
    eval_bellBasedEulerPolyInY] at h
  exact h

/-- Analytic `deriv` formula with respect to `y` for Bell-based Euler polynomials over any
nontrivially normed $\mathbb{Q}$-algebra field. -/
theorem deriv_bellBasedEuler_right {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (n : ℕ) (x y : 𝕜) :
    deriv (fun v ↦ bellBasedEuler α n x v) y =
      (-2 : 𝕜) * (bellBasedEuler α n x y - bellBasedEuler (α - 1) n x y) :=
  (hasDerivAt_bellBasedEuler_right α n x y).deriv

/-- Complex analytic `HasDerivAt` formula with respect to `y` for the bivariate Bell exponential
generating kernel $\exp(x t + y(e^t - 1))$. -/
theorem hasDerivAt_bivariateBell_expKernel_right_complex (t x y : ℂ) :
    HasDerivAt (fun v ↦ Complex.exp (x * t + v * (Complex.exp t - 1)))
      ((Complex.exp t - 1) * Complex.exp (x * t + y * (Complex.exp t - 1))) y := by
  have h := (((hasDerivAt_id y).mul_const (Complex.exp t - 1)).const_add (x * t)).cexp
  simpa [mul_comm (Complex.exp t - 1)] using h

/-- Complex `deriv` formula with respect to `y` for $\exp(x t + y(e^t - 1))$. -/
theorem deriv_bivariateBell_expKernel_right_complex (t x y : ℂ) :
    deriv (fun v ↦ Complex.exp (x * t + v * (Complex.exp t - 1))) y =
      (Complex.exp t - 1) * Complex.exp (x * t + y * (Complex.exp t - 1)) :=
  (hasDerivAt_bivariateBell_expKernel_right_complex t x y).deriv

/-- Real analytic `HasDerivAt` formula with respect to `y` for the bivariate Bell exponential
generating kernel $\exp(x t + y(e^t - 1))$. -/
theorem hasDerivAt_bivariateBell_expKernel_right_real (t x y : ℝ) :
    HasDerivAt (fun v ↦ Real.exp (x * t + v * (Real.exp t - 1)))
      ((Real.exp t - 1) * Real.exp (x * t + y * (Real.exp t - 1))) y := by
  have h := (((hasDerivAt_id y).mul_const (Real.exp t - 1)).const_add (x * t)).exp
  simpa [mul_comm (Real.exp t - 1)] using h

/-- Real `deriv` formula with respect to `y` for $\exp(x t + y(e^t - 1))$. -/
theorem deriv_bivariateBell_expKernel_right_real (t x y : ℝ) :
    deriv (fun v ↦ Real.exp (x * t + v * (Real.exp t - 1))) y =
      (Real.exp t - 1) * Real.exp (x * t + y * (Real.exp t - 1)) :=
  (hasDerivAt_bivariateBell_expKernel_right_real t x y).deriv

end AnalyticDerivatives

end Papers.arxiv_2104_09129
