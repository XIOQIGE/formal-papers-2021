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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09129.Defs
public import Papers.arxiv_2104_09129.Identities
public import Papers.arxiv_2104_09129.UmbralCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Umbral Applications of Bell-Based Euler Polynomials

This module formalizes the Bell-based Euler applications in Section 6 of Nabiullah Khan and
Saddam Husain, *Analysis of Bell Based Euler polynomial and their Application* (`arXiv:2104.09129`),
over arbitrary commutative $\mathbb{Q}$-algebras $R$, $\mathbb{R}$, and $\mathbb{C}$:

* Invertibility and order zero of `bellBasedEulerSeries`, the Appell companion series
  `bellBasedEulerShefferG`, the Appell/Sheffer characterization of `bellBasedEulerPoly` for general
  order $\alpha$ as well as $\alpha = 1$ and $\alpha = \mu \in \mathbb{N}$, the derivative umbral
  operator action `umbralOp PowerSeries.X`, the operator realization from monomials, and the
  Sheffer orthogonality pairing;
* Repaired basis expansion and coefficient-uniqueness theorems for polynomials of degree at most
  $n$ in the Bell-based Euler bases of general order $\alpha$, order $1$, and order $\mu$;
* The formal integration series `expSubOneDivX`, algebraic integration operator formulas, real and
  complex unit-interval Fundamental Theorem of Calculus identities, the degree-lowering identity
  with `umbralOp PowerSeries.X`, and the repaired definite-integral umbral functional identities;
* The umbral functional evaluation of `bellBasedEulerSeries` on $X^n$ and the repaired multinomial
  decomposition of order-$\mu$ Bell-based Euler numbers/polynomials for $1 \le \mu$;
* Explicit non-vacuity witnesses over $\mathbb{Q}[X]$, $\mathbb{Q}$, and $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2104_09129.bellBasedEulerShefferG`,
  `Papers.arxiv_2104_09129.isUnit_bellBasedEulerSeries`,
  `Papers.arxiv_2104_09129.order_bellBasedEulerSeries`,
  `Papers.arxiv_2104_09129.isAppellFor_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.umbralOp_X_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.bellBasedEulerPoly_eq_umbralOp_bellBasedEulerSeries`,
  `Papers.arxiv_2104_09129.umbralFunctional_bellBasedEulerShefferG_mul_X_pow`: Appell/Sheffer
  characterization and orthogonality
- `Papers.arxiv_2104_09129.polynomial_eq_sum_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.eq_of_eq_sum_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.polynomial_eq_sum_bellBasedEulerPoly_one`,
  `Papers.arxiv_2104_09129.polynomial_eq_sum_bellBasedEulerPoly_natCast`: polynomial expansions
- `Papers.arxiv_2104_09129.expSubOneDivX`,
  `Papers.arxiv_2104_09129.umbralOp_expSubOneDivX_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.intervalIntegral_bellBasedEuler_eq_eval_umbralOp`,
  `Papers.arxiv_2104_09129.intervalIntegral_bellBasedEuler_complex_eq_eval_umbralOp`,
  `Papers.arxiv_2104_09129.bellBasedEulerPoly_eq_div_mul_umbralOp_X`,
  `Papers.arxiv_2104_09129.umbralFunctional_expSubOneDivX_bellBasedEulerPoly`,
  `Papers.arxiv_2104_09129.intervalIntegral_zero_bellBasedEuler_eq_umbralFunctional`:
  integration operator and integral identities
- `Papers.arxiv_2104_09129.umbralFunctional_bellBasedEulerSeries_X_pow`,
  `Papers.arxiv_2104_09129.bellBasedEulerZero_natCast_eq_sum_multinomial`,
  `Papers.arxiv_2104_09129.bellBasedEuler_natCast_zero_left_eq_sum_multinomial`: multinomial
  expansions
- `Papers.arxiv_2104_09129.polynomial_eq_sum_bellBasedEulerPoly_X_sq_witness`,
  `Papers.arxiv_2104_09129.intervalIntegral_bellBasedEuler_one_witness`,
  `Papers.arxiv_2104_09129.bellBasedEulerZero_two_two_witness`: non-vacuity witnesses

## Source correspondence

- `main.tex`, Section 6 (`\label{6.18}`–`\label{6.33}`,
  lines 526–695)

## Formalization notes

- Eq. (6.18) omits the exponent $\alpha$ on $2 / (e^t + 1)$ on the right-hand side and prints
  $|t| < 2\pi$ instead of $|t| < \pi$; the subsequent Eqs. (6.19)–(6.25) specialize to $\alpha = 1$.
- Eqs. (6.21)–(6.22) omit the degree hypothesis $\deg \mathfrak{q} \le n$ (printing
  $\mathfrak{q}(x) \in \mathcal{P}$) and print constant index $n$ on
  ${}_{\mathcal{B}}\mathcal{E}_n(x; y)$ instead of the summation index $k$ (and similarly in
  Eqs. (6.31)–(6.32), which print ${}_{\mathcal{B}}\mathcal{E}_n^{(\mu)}(x; y)$ or omit $(\mu)$);
  formalized in repaired form with hypothesis `q.natDegree ≤ n` and summand index `k`.
- Eq. (6.24) and its proof write the scalar ${}_{\mathcal{B}}\mathcal{E}_n(y)$ (at $x = 0$) inside
  the umbral functional instead of the polynomial ${}_{\mathcal{B}}\mathcal{E}_n(x; y)$ (at
  $n = 1, y = 0, z = 1$, $\int_0^1 \mathcal{E}_1(v)\,dv = 0$ whereas
  $\langle (e^t - 1)/t \mid \mathcal{E}_1(0) \rangle = -1/2$); formalized in repaired form with
  `bellBasedEulerPoly`.
- Eq. (6.27) requires $1 \le \mu$ (at $\mu = 0$ the index $i_\mu$ and product $\prod_{j=1}^{\mu-1}$
  are ill-formed since no factor $2/(e^t+1)$ exists); Eq. (6.29) also drops $e^{zt}$ on the
  right-hand side and prints order superscript $(\mu)$ instead of $1$ on
  ${}_{\mathcal{B}}\mathcal{E}_{i_\mu}(y)$; formalized in repaired form under `1 ≤ μ`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset
open scoped Polynomial PowerSeries

/-! ### Appell and Sheffer Characterization of Bell-Based Euler Polynomials -/

section AppellSheffer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Appell/Sheffer companion series
$\left(\frac{e^t + 1}{2}\right)^\alpha e^{-y(e^t - 1)} \in R\llbracket X \rrbracket$
associated to `bellBasedEulerPoly α y`. -/
noncomputable def bellBasedEulerShefferG (α y : R) : R⟦X⟧ :=
  eulerBaseSeries R (-α) * (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1))

/-- Definitional formula for `bellBasedEulerShefferG`. -/
theorem bellBasedEulerShefferG_def (α y : R) :
    bellBasedEulerShefferG α y =
      eulerBaseSeries R (-α) *
        (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) := rfl

/-- Identification of `bellBasedEulerShefferG α y` with `bellBasedEulerSeries (-α) 0 (-y)`. -/
theorem bellBasedEulerShefferG_eq_bellBasedEulerSeries (α y : R) :
    bellBasedEulerShefferG α y = bellBasedEulerSeries (-α) 0 (-y) := by
  rw [bellBasedEulerShefferG_def, bellBasedEulerSeries_def, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp]
  simp

/-- Constant term of `bellBasedEulerShefferG α y` equals `1`. -/
@[simp]
theorem constantCoeff_bellBasedEulerShefferG (α y : R) :
    PowerSeries.constantCoeff (bellBasedEulerShefferG α y) = 1 := by
  rw [bellBasedEulerShefferG_eq_bellBasedEulerSeries, constantCoeff_bellBasedEulerSeries]

/-- `bellBasedEulerShefferG α y` is an invertible formal power series. -/
theorem isUnit_bellBasedEulerShefferG (α y : R) : IsUnit (bellBasedEulerShefferG α y) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_bellBasedEulerShefferG]
    exact isUnit_one

/-- Ring homomorphisms commute with `bellBasedEulerShefferG`. -/
@[simp]
theorem map_bellBasedEulerShefferG {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α y : R) :
    PowerSeries.map f (bellBasedEulerShefferG α y) = bellBasedEulerShefferG (f α) (f y) := by
  rw [bellBasedEulerShefferG_eq_bellBasedEulerSeries,
    bellBasedEulerShefferG_eq_bellBasedEulerSeries, map_bellBasedEulerSeries, map_neg, map_zero,
    map_neg]

/-- `bellBasedEulerShefferG α y` and `bellBasedEulerSeries α 0 y` are multiplicative inverses in
`R⟦X⟧`. -/
theorem bellBasedEulerShefferG_mul_bellBasedEulerSeries (α y : R) :
    bellBasedEulerShefferG α y * bellBasedEulerSeries α 0 y = 1 := by
  rw [bellBasedEulerShefferG_eq_bellBasedEulerSeries, ← bellBasedEulerSeries_add,
    neg_add_cancel, add_zero, neg_add_cancel]
  ext n
  rw [coeff_bellBasedEulerSeries, bellBasedEuler_zero_order, bivariateBell_zero_right,
    PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp

/-- The ring inverse of `bellBasedEulerShefferG α y` equals `bellBasedEulerSeries α 0 y`. -/
theorem ringInverse_bellBasedEulerShefferG (α y : R) :
    Ring.inverse (bellBasedEulerShefferG α y) = bellBasedEulerSeries α 0 y := by
  have hmul := bellBasedEulerShefferG_mul_bellBasedEulerSeries α y
  have hu := isUnit_bellBasedEulerShefferG α y
  calc
    Ring.inverse (bellBasedEulerShefferG α y)
      = Ring.inverse (bellBasedEulerShefferG α y) *
          (bellBasedEulerShefferG α y * bellBasedEulerSeries α 0 y) := by rw [hmul, mul_one]
    _ = (Ring.inverse (bellBasedEulerShefferG α y) * bellBasedEulerShefferG α y) *
          bellBasedEulerSeries α 0 y := by rw [mul_assoc]
    _ = bellBasedEulerSeries α 0 y := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

/-- Order-$1$ specialization of `bellBasedEulerShefferG`:
$\frac{e^t + 1}{2} e^{-y(e^t - 1)}$. -/
theorem bellBasedEulerShefferG_one (y : R) :
    bellBasedEulerShefferG (1 : R) y =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1) *
        (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) := by
  rw [bellBasedEulerShefferG_def, eulerBaseSeries_neg_one]

/-- Nonnegative-integer order specialization of `bellBasedEulerShefferG`:
$\left(\frac{e^t + 1}{2}\right)^\mu e^{-y(e^t - 1)}$. -/
theorem bellBasedEulerShefferG_natCast (μ : ℕ) (y : R) :
    bellBasedEulerShefferG (μ : R) y =
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1)) ^ μ *
        (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) := by
  have heul : eulerBaseSeries R (-(μ : R)) =
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1)) ^ μ := by
    induction μ with
    | zero => simp
    | succ μ ih =>
      rw [Nat.cast_add, Nat.cast_one, neg_add, eulerBaseSeries_add, ih,
        eulerBaseSeries_neg_one, pow_succ]
  rw [bellBasedEulerShefferG_def, heul]

/-- Every `bellBasedEulerSeries α x y` is invertible in `R⟦X⟧`. -/
theorem isUnit_bellBasedEulerSeries (α x y : R) : IsUnit (bellBasedEulerSeries α x y) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_bellBasedEulerSeries]
    exact isUnit_one

/-- Over any field $\mathbb{Q}$-algebra $K$, `bellBasedEulerSeries α x y` has order $0$. -/
theorem order_bellBasedEulerSeries {K : Type*} [Field K] [Algebra ℚ K] (α x y : K) :
    (bellBasedEulerSeries α x y).order = 0 :=
  (isUnit_iff_order_eq_zero _).mp (isUnit_bellBasedEulerSeries α x y)

/-- `bellBasedEulerPoly α y` is an Appell sequence for `bellBasedEulerShefferG α y` over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem isAppellFor_bellBasedEulerPoly (α y : R) :
    IsAppellFor (bellBasedEulerPoly α y) (bellBasedEulerShefferG α y) := by
  refine (isAppellFor_iff_egf ?_).mpr fun x ↦ ?_
  · rw [constantCoeff_bellBasedEulerShefferG]
    exact isUnit_one
  · rw [ringInverse_bellBasedEulerShefferG, ← bellBasedEulerSeries_eq_zero_mul_rescale_exp,
      bellBasedEuler_egf]
    simp_rw [bellBasedEuler_def]

/-- Order-$1$ Bell-based Euler polynomials form an Appell sequence for
$\frac{e^t + 1}{2} e^{-y(e^t - 1)}$. -/
theorem isAppellFor_bellBasedEulerPoly_one (y : R) :
    IsAppellFor (bellBasedEulerPoly (1 : R) y)
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1) *
        (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1))) := by
  rw [← bellBasedEulerShefferG_one]
  exact isAppellFor_bellBasedEulerPoly 1 y

/-- Order-$\mu$ Bell-based Euler polynomials form an Appell sequence for
$\left(\frac{e^t + 1}{2}\right)^\mu e^{-y(e^t - 1)}$. -/
theorem isAppellFor_bellBasedEulerPoly_natCast (μ : ℕ) (y : R) :
    IsAppellFor (bellBasedEulerPoly (μ : R) y)
      ((PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1)) ^ μ *
        (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1))) := by
  rw [← bellBasedEulerShefferG_natCast]
  exact isAppellFor_bellBasedEulerPoly (μ : R) y

/-- `bellBasedEulerPoly α y` is a Sheffer sequence for `(bellBasedEulerShefferG α y, X)`. -/
theorem isShefferFor_bellBasedEulerPoly (α y : R) :
    IsShefferFor (bellBasedEulerPoly α y) (bellBasedEulerShefferG α y) PowerSeries.X :=
  (isAppellFor_bellBasedEulerPoly α y).isShefferFor

/-- Umbral derivative action of $t$ on `bellBasedEulerPoly α y n`:
$t\, {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
n\, {}_{\mathcal{B}}\mathcal{E}_{n-1}^{(\alpha)}(x; y)$. -/
theorem umbralOp_X_bellBasedEulerPoly (α y : R) (n : ℕ) :
    umbralOp (PowerSeries.X : R⟦X⟧) (bellBasedEulerPoly α y n) =
      (n : R[X]) * bellBasedEulerPoly α y (n - 1) := by
  rw [umbralOp_X]
  exact isAppellFor_derivative (isAppellFor_bellBasedEulerPoly α y) n

/-- Umbral operator construction of `bellBasedEulerPoly α y n` from $X^n$:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X; y) =
\mathrm{umbralOp}(G^{(\alpha)}(0, y; t))(X^n)$. -/
theorem bellBasedEulerPoly_eq_umbralOp_bellBasedEulerSeries (α y : R) (n : ℕ) :
    bellBasedEulerPoly α y n =
      umbralOp (bellBasedEulerSeries α 0 y) (Polynomial.X ^ n) := by
  rw [← ringInverse_bellBasedEulerShefferG,
    ← isAppellFor_eq_umbralOp_inv (isAppellFor_bellBasedEulerPoly α y) n]

/-- Sheffer orthogonality pairing for Bell-based Euler polynomials:
$\langle g_{\alpha, y}(t)\, t^k \mid {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) \rangle =
n!\, \delta_{n, k}$. -/
theorem umbralFunctional_bellBasedEulerShefferG_mul_X_pow (α y : R) (n k : ℕ) :
    umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k)
        (bellBasedEulerPoly α y n) =
      if n = k then (n.factorial : R) else 0 :=
  (isAppellFor_bellBasedEulerPoly α y).umbralFunctional_eq n k

end AppellSheffer

/-! ### Polynomial Expansions in Bell-Based Euler Bases -/

section PolynomialExpansions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma umbralFunctional_mul_X_pow_eq_zero_of_natDegree_lt (h : R⟦X⟧) {q : R[X]} {k : ℕ}
    (hk : q.natDegree < k) : umbralFunctional (h * PowerSeries.X ^ k) q = 0 := by
  rw [umbralFunctional_mul, umbralOp_X_pow, Polynomial.iterate_derivative_eq_zero hk, map_zero]

/-- Repaired expansion of any polynomial of degree at most $n$ in the Bell-based Euler basis
`bellBasedEulerPoly α y`. -/
theorem polynomial_eq_sum_bellBasedEulerPoly (α y : R) {n : ℕ} {q : R[X]}
    (hq : q.natDegree ≤ n) :
    q = ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k) q) •
          bellBasedEulerPoly α y k := by
  have hbase := polynomial_eq_sum_sheffer (isAppellFor_bellBasedEulerPoly α y).isShefferFor q
  have hsub :
      ∑ k ∈ Finset.range (q.natDegree + 1),
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k) q) •
            bellBasedEulerPoly α y k =
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k) q) •
            bellBasedEulerPoly α y k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    rw [umbralFunctional_mul_X_pow_eq_zero_of_natDegree_lt _ hk, mul_zero, zero_smul]
  exact hbase.trans hsub

/-- Uniqueness of coefficients in a finite Bell-based Euler polynomial expansion. -/
theorem eq_of_eq_sum_bellBasedEulerPoly (α y : R) {n : ℕ} {q : R[X]} {b : ℕ → R}
    (hq : q = ∑ k ∈ Finset.range (n + 1), b k • bellBasedEulerPoly α y k)
    {k : ℕ} (hk : k ≤ n) :
    b k = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k) q := by
  have hpair : umbralFunctional (bellBasedEulerShefferG α y * PowerSeries.X ^ k) q =
      b k * (k.factorial : R) := by
    conv_lhs => rw [hq]
    rw [map_sum, Finset.sum_eq_single k]
    · rw [LinearMap.map_smul, umbralFunctional_bellBasedEulerShefferG_mul_X_pow, ite_eq_left rfl,
        smul_eq_mul]
    · intro l _ hlk
      rw [LinearMap.map_smul, umbralFunctional_bellBasedEulerShefferG_mul_X_pow,
        ite_eq_right hlk, smul_zero]
    · intro hkmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinv : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel hk0, map_one]
  rw [hpair, mul_left_comm, hinv, mul_one]

/-- Repaired order-$1$ polynomial expansion in the Bell-based Euler basis
`bellBasedEulerPoly 1 y`. -/
theorem polynomial_eq_sum_bellBasedEulerPoly_one (y : R) {n : ℕ} {q : R[X]}
    (hq : q.natDegree ≤ n) :
    q = ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        umbralFunctional
          (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (PowerSeries.exp R + 1) *
            (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) *
            PowerSeries.X ^ k) q) •
        bellBasedEulerPoly (1 : R) y k := by
  simpa only [← bellBasedEulerShefferG_one] using polynomial_eq_sum_bellBasedEulerPoly (1 : R) y hq

/-- Factoring the $2^{-\mu}$ scalar out of the order-$\mu$ Sheffer functional. -/
theorem umbralFunctional_bellBasedEulerShefferG_natCast_mul_X_pow (μ : ℕ) (y : R) (k : ℕ)
    (q : R[X]) :
    umbralFunctional (bellBasedEulerShefferG (μ : R) y * PowerSeries.X ^ k) q =
      algebraMap ℚ R (1 / ((2 ^ μ : ℕ) : ℚ)) *
        umbralFunctional
          ((PowerSeries.exp R + 1) ^ μ *
            (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) *
            PowerSeries.X ^ k) q := by
  have hpow : (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ))) ^ μ =
      PowerSeries.C (algebraMap ℚ R (1 / ((2 ^ μ : ℕ) : ℚ))) := by
    rw [← map_pow PowerSeries.C, ← map_pow (algebraMap ℚ R)]
    congr 2
    rw [one_div, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hser : bellBasedEulerShefferG (μ : R) y * PowerSeries.X ^ k =
      algebraMap ℚ R (1 / ((2 ^ μ : ℕ) : ℚ)) •
        ((PowerSeries.exp R + 1) ^ μ *
          (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) *
          PowerSeries.X ^ k) := by
    rw [bellBasedEulerShefferG_natCast, mul_pow, hpow, PowerSeries.smul_eq_C_mul]
    ring
  rw [hser, umbralFunctional_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Repaired order-$\mu$ polynomial expansion in the Bell-based Euler basis
`bellBasedEulerPoly (μ : R) y`. -/
theorem polynomial_eq_sum_bellBasedEulerPoly_natCast (μ : ℕ) (y : R) {n : ℕ} {q : R[X]}
    (hq : q.natDegree ≤ n) :
    q = ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℚ R (1 / (((2 ^ μ) * k.factorial : ℕ) : ℚ)) *
        umbralFunctional
          ((PowerSeries.exp R + 1) ^ μ *
            (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) *
            PowerSeries.X ^ k) q) •
        bellBasedEulerPoly (μ : R) y k := by
  conv_lhs => rw [polynomial_eq_sum_bellBasedEulerPoly (μ : R) y hq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [umbralFunctional_bellBasedEulerShefferG_natCast_mul_X_pow]
  have hrat : (1 / (k.factorial : ℚ)) * (1 / ((2 ^ μ : ℕ) : ℚ)) =
      1 / (((2 ^ μ) * k.factorial : ℕ) : ℚ) := by
    push_cast
    ring
  rw [← mul_assoc, ← map_mul, hrat]

/-- Uniqueness of coefficients in an order-$\mu$ Bell-based Euler polynomial expansion. -/
theorem eq_of_eq_sum_bellBasedEulerPoly_natCast (μ : ℕ) (y : R) {n : ℕ} {q : R[X]} {b : ℕ → R}
    (hq : q = ∑ k ∈ Finset.range (n + 1), b k • bellBasedEulerPoly (μ : R) y k)
    {k : ℕ} (hk : k ≤ n) :
    b k = algebraMap ℚ R (1 / (((2 ^ μ) * k.factorial : ℕ) : ℚ)) *
      umbralFunctional
        ((PowerSeries.exp R + 1) ^ μ *
          (PowerSeries.exp R).subst (PowerSeries.C (-y) * (PowerSeries.exp R - 1)) *
          PowerSeries.X ^ k) q := by
  have h := eq_of_eq_sum_bellBasedEulerPoly (μ : R) y hq hk
  rw [umbralFunctional_bellBasedEulerShefferG_natCast_mul_X_pow] at h
  have hrat : (1 / (k.factorial : ℚ)) * (1 / ((2 ^ μ : ℕ) : ℚ)) =
      1 / (((2 ^ μ) * k.factorial : ℕ) : ℚ) := by
    push_cast
    ring
  rwa [← mul_assoc, ← map_mul, hrat] at h

end PolynomialExpansions

/-! ### Integration Operator and Integral Identities -/

section IntegrationIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal power series $\frac{e^{zt} - 1}{t} = \sum_{k \ge 0} \frac{z^{k+1}}{(k+1)!} t^k$
in `R⟦X⟧`. -/
noncomputable def expSubOneDivX (z : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * z ^ (k + 1)

/-- Definitional formula for `expSubOneDivX`. -/
theorem expSubOneDivX_def (z : R) :
    expSubOneDivX z =
      PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * z ^ (k + 1) := rfl

/-- Coefficient extraction for `expSubOneDivX z`. -/
@[simp]
theorem coeff_expSubOneDivX (z : R) (k : ℕ) :
    PowerSeries.coeff k (expSubOneDivX z) =
      algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * z ^ (k + 1) :=
  PowerSeries.coeff_mk k _

/-- Constant term of `expSubOneDivX z` equals `z`. -/
@[simp]
theorem constantCoeff_expSubOneDivX (z : R) :
    PowerSeries.constantCoeff (expSubOneDivX z) = z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expSubOneDivX, zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, map_one, one_mul, pow_one]

/-- At `z = 0`, `expSubOneDivX 0` vanishes. -/
@[simp]
theorem expSubOneDivX_zero : expSubOneDivX (0 : R) = 0 := by
  ext k
  rw [coeff_expSubOneDivX, zero_pow (Nat.succ_ne_zero k), mul_zero, map_zero]

/-- Ring homomorphisms commute with `expSubOneDivX`. -/
@[simp]
theorem map_expSubOneDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (z : R) :
    PowerSeries.map f (expSubOneDivX z) = expSubOneDivX (f z) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_expSubOneDivX, coeff_expSubOneDivX, map_mul,
    RingHom.map_rat_algebraMap, map_pow]

/-- Fundamental identity $t \cdot \frac{e^{zt} - 1}{t} = e^{zt} - 1$ in `R⟦X⟧`. -/
theorem X_mul_expSubOneDivX (z : R) :
    PowerSeries.X * expSubOneDivX z = PowerSeries.rescale z (PowerSeries.exp R) - 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
      PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_expSubOneDivX, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero, mul_comm]

/-- Degree-lowering umbral identity:
${}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) =
\frac{t}{n + 1}\, {}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(x; y)$. -/
theorem bellBasedEulerPoly_eq_div_mul_umbralOp_X (α y : R) (n : ℕ) :
    bellBasedEulerPoly α y n =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) •
        umbralOp (PowerSeries.X : R⟦X⟧) (bellBasedEulerPoly α y (n + 1)) := by
  rw [umbralOp_X_bellBasedEulerPoly, Nat.add_sub_cancel, ← Polynomial.C_eq_natCast,
    ← Polynomial.smul_eq_C_mul, smul_smul]
  have hn0 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hcast : ((n + 1 : ℕ) : R) = algebraMap ℚ R ((n : ℚ) + 1) := by
    rw [Nat.cast_add_one, map_add, map_natCast, map_one]
  rw [hcast, ← map_mul, one_div_mul_cancel hn0, map_one, one_smul]

/-- Algebraic integration operator identity for `bellBasedEulerPoly`:
$\frac{e^{zt} - 1}{t}\, {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(X; y) =
\frac{1}{n + 1}\left({}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(X + z; y) -
{}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(X; y)\right)$. -/
theorem umbralOp_expSubOneDivX_bellBasedEulerPoly (α : R) (n : ℕ) (y z : R) :
    umbralOp (expSubOneDivX z) (bellBasedEulerPoly α y n) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) •
        ((bellBasedEulerPoly α y (n + 1)).comp (Polynomial.X + Polynomial.C z) -
          bellBasedEulerPoly α y (n + 1)) := by
  conv_lhs => rw [bellBasedEulerPoly_eq_div_mul_umbralOp_X α y n]
  rw [LinearMap.map_smul, ← mul_apply_eq_comp, ← map_mul, mul_comm (expSubOneDivX z),
    X_mul_expSubOneDivX, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self,
    umbralOp_rescale_exp]

/-- Order-$1$ algebraic integration operator identity for Bell-based Euler polynomials. -/
theorem umbralOp_expSubOneDivX_bellBasedEulerPoly_one (n : ℕ) (y z : R) :
    umbralOp (expSubOneDivX z) (bellBasedEulerPoly (1 : R) y n) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) •
        ((bellBasedEulerPoly (1 : R) y (n + 1)).comp (Polynomial.X + Polynomial.C z) -
          bellBasedEulerPoly (1 : R) y (n + 1)) :=
  umbralOp_expSubOneDivX_bellBasedEulerPoly 1 n y z

/-- Umbral functional evaluation of `expSubOneDivX z` on `bellBasedEulerPoly α y n`:
$\left\langle \frac{e^{zt} - 1}{t} \,\middle|\,
{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(x; y) \right\rangle =
\frac{1}{n + 1}\left({}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(z; y) -
{}_{\mathcal{B}}\mathcal{E}_{n+1}^{(\alpha)}(0; y)\right)$. -/
theorem umbralFunctional_expSubOneDivX_bellBasedEulerPoly (α : R) (n : ℕ) (y z : R) :
    umbralFunctional (expSubOneDivX z) (bellBasedEulerPoly α y n) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) *
        (bellBasedEuler α (n + 1) z y - bellBasedEuler α (n + 1) 0 y) := by
  rw [← one_mul (expSubOneDivX z), umbralFunctional_mul, umbralFunctional_one_apply,
    umbralOp_expSubOneDivX_bellBasedEulerPoly, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add, ← bellBasedEuler_def, ← bellBasedEuler_def]

end IntegrationIdentities

section AnalyticIntegration

/-- Real definite integral formula for Bell-based Euler polynomials of arbitrary real order
$\alpha$:
$\int_x^{x+z} {}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(v; y)\,dv =
\left(\mathrm{umbralOp}\left(\frac{e^{zt} - 1}{t}\right)
{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(\cdot; y)\right)(x)$. -/
theorem intervalIntegral_bellBasedEuler_eq_eval_umbralOp (α : ℝ) (n : ℕ) (x y z : ℝ) :
    ∫ v in x..(x + z), bellBasedEuler α n v y =
      (umbralOp (expSubOneDivX z) (bellBasedEulerPoly α y n)).eval x := by
  let F : ℝ → ℝ := fun v ↦ (1 / ((n : ℝ) + 1)) * bellBasedEuler α (n + 1) v y
  have hderiv : ∀ v ∈ Set.uIcc x (x + z), HasDerivAt F (bellBasedEuler α n v y) v := by
    intro v _
    have hd := (hasDerivAt_bellBasedEuler_left α (n + 1) v y).const_mul (1 / ((n : ℝ) + 1))
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.cast_add_one, ← mul_assoc, one_div_mul_cancel hn0, one_mul] at hd
    exact hd
  have hcont : Continuous (fun v : ℝ ↦ bellBasedEuler α n v y) := by
    simp_rw [bellBasedEuler_def]
    exact (bellBasedEulerPoly α y n).continuous
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [hint, umbralOp_expSubOneDivX_bellBasedEulerPoly, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← bellBasedEuler_def, ← bellBasedEuler_def, eq_ratCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  dsimp only [F]
  ring

/-- Order-$1$ real definite integral formula for Bell-based Euler polynomials. -/
theorem intervalIntegral_bellBasedEuler_one_eq_eval_umbralOp (n : ℕ) (x y z : ℝ) :
    ∫ v in x..(x + z), bellBasedEuler (1 : ℝ) n v y =
      (umbralOp (expSubOneDivX z) (bellBasedEulerPoly (1 : ℝ) y n)).eval x :=
  intervalIntegral_bellBasedEuler_eq_eval_umbralOp 1 n x y z

/-- Complex path integral Fundamental Theorem of Calculus counterpart on $[0, 1]$ for Bell-based
Euler polynomials. -/
theorem intervalIntegral_bellBasedEuler_complex_eq_eval_umbralOp (α : ℂ) (n : ℕ) (x y z : ℂ) :
    (∫ u in (0 : ℝ)..1, z * bellBasedEuler α n (x + (u : ℂ) * z) y) =
      (umbralOp (expSubOneDivX z) (bellBasedEulerPoly α y n)).eval x := by
  let F : ℂ → ℂ := fun t ↦ (1 / ((n : ℂ) + 1)) * bellBasedEuler α (n + 1) t y
  let F' : ℂ → ℂ := fun t ↦ bellBasedEuler α n t y
  have hcontF' : Continuous (fun u : ℝ ↦ F' (x + u • z)) := by
    have hpoly : Continuous F' := by
      simp_rw [F', bellBasedEuler_def]
      exact (bellBasedEulerPoly α y n).continuous
    have hlin : Continuous (fun u : ℝ ↦ x + u • z) := by
      simp_rw [Complex.real_smul]
      fun_prop
    exact hpoly.comp hlin
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' (x + u • z)) (x + u • z) := by
    intro u _
    have hd := (hasDerivAt_bellBasedEuler_left α (n + 1) (x + u • z) y).const_mul
      (1 / ((n : ℂ) + 1))
    have hn0 : (n : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero n
    rw [Nat.add_sub_cancel, Nat.cast_add_one, ← mul_assoc, one_div_mul_cancel hn0, one_mul] at hd
    exact hd
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcontF'.continuousOn hderiv
  have hsmul : (∫ u in (0 : ℝ)..1, z * bellBasedEuler α n (x + (u : ℂ) * z) y) =
      z • ∫ u in (0 : ℝ)..1, F' (x + u • z) := by
    simp_rw [F', Complex.real_smul]
    exact intervalIntegral.integral_smul z (fun u : ℝ ↦ bellBasedEuler α n (x + (u : ℂ) * z) y)
  rw [hsmul, hftc, umbralOp_expSubOneDivX_bellBasedEulerPoly, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← bellBasedEuler_def, ← bellBasedEuler_def, eq_ratCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  dsimp only [F]
  ring

/-- Repaired definite-integral umbral functional formula from $0$ to $z$ for arbitrary real order
$\alpha$. -/
theorem intervalIntegral_zero_bellBasedEuler_eq_umbralFunctional (α : ℝ) (n : ℕ) (y z : ℝ) :
    ∫ v in (0 : ℝ)..z, bellBasedEuler α n v y =
      umbralFunctional (expSubOneDivX z) (bellBasedEulerPoly α y n) := by
  have h := intervalIntegral_bellBasedEuler_eq_eval_umbralOp α n 0 y z
  rwa [zero_add, ← umbralFunctional_one_apply, ← umbralFunctional_mul, one_mul] at h

/-- Repaired definite-integral umbral functional formula from $0$ to $z$ at order $1$. -/
theorem intervalIntegral_zero_bellBasedEuler_one_eq_umbralFunctional (n : ℕ) (y z : ℝ) :
    ∫ v in (0 : ℝ)..z, bellBasedEuler (1 : ℝ) n v y =
      umbralFunctional (expSubOneDivX z) (bellBasedEulerPoly (1 : ℝ) y n) :=
  intervalIntegral_zero_bellBasedEuler_eq_umbralFunctional 1 n y z

end AnalyticIntegration

/-! ### Multinomial Decomposition of Order-$\mu$ Bell-Based Euler Numbers and Polynomials -/

section MultinomialFormula

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Umbral evaluation of `bellBasedEulerSeries α z y` on $X^n$:
$\langle G^{(\alpha)}(z, y; t) \mid x^n \rangle =
{}_{\mathcal{B}}\mathcal{E}_n^{(\alpha)}(z; y)$. -/
theorem umbralFunctional_bellBasedEulerSeries_X_pow (α : R) (n : ℕ) (y z : R) :
    umbralFunctional (bellBasedEulerSeries α z y) (Polynomial.X ^ n) =
      bellBasedEuler α n z y := by
  rw [umbralFunctional_X_pow, ← bellBasedEuler_eq_factorial_mul_coeff]

/-- Binomial sum expansion of `umbralFunctional (bellBasedEulerSeries α z y) (Polynomial.X ^ n)`:
$\langle G^{(\alpha)}(z, y; t) \mid x^n \rangle =
\sum_{l=0}^n \binom{n}{l} {}_{\mathcal{B}}\mathcal{E}_{n-l}^{(\alpha)}(y)\, z^l$. -/
theorem umbralFunctional_bellBasedEulerSeries_X_pow_eq_sum (α : R) (n : ℕ) (y z : R) :
    umbralFunctional (bellBasedEulerSeries α z y) (Polynomial.X ^ n) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * bellBasedEulerZero α y (n - l) * z ^ l := by
  rw [umbralFunctional_bellBasedEulerSeries_X_pow, bellBasedEuler_eq_sum_bellBasedEuler_zero,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.add_succ_sub_one, add_zero, Nat.choose_symm hle, Nat.sub_sub_self hle,
    bellBasedEuler_zero_left]

private lemma bellBasedEulerSeries_natCast_eq_prod (m : ℕ) (y z : R) :
    bellBasedEulerSeries ((m + 1 : ℕ) : R) z y =
      ∏ j : Fin (m + 1),
        Fin.snoc (fun _ : Fin m ↦ eulerBaseSeries R 1) (bellBasedEulerSeries (1 : R) z y) j := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h1 : bellBasedEulerSeries (1 : R) z y =
      eulerBaseSeries R 1 * PowerSeries.rescale z (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) :=
    bellBasedEulerSeries_def 1 z y
  have hm : bellBasedEulerSeries ((m + 1 : ℕ) : R) z y =
      (eulerBaseSeries R 1) ^ (m + 1) * PowerSeries.rescale z (PowerSeries.exp R) *
        (PowerSeries.exp R).subst (PowerSeries.C y * (PowerSeries.exp R - 1)) := by
    rw [bellBasedEulerSeries_def, eulerBaseSeries_natCast, eulerBaseSeries_one]
  rw [hm, h1, pow_succ']
  ring

/-- Repaired general-$z$ multinomial umbral identity for nonnegative integer order $1 \le \mu$:
$\langle G^{(\mu)}(z, y; t) \mid x^n \rangle =
\sum_{i_1 + \cdots + i_\mu = n} \binom{n}{i_1, \dots, i_\mu}
{}_{\mathcal{B}}\mathcal{E}_{i_\mu}(z; y) \prod_{j=1}^{\mu-1} \mathcal{E}_{i_j}$. -/
theorem umbralFunctional_bellBasedEulerSeries_natCast_X_pow_eq_sum_multinomial {μ : ℕ}
    (hμ : 1 ≤ μ) (n : ℕ) (y z : R) :
    umbralFunctional (bellBasedEulerSeries (μ : R) z y) (Polynomial.X ^ n) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple μ n,
        (Nat.multinomial Finset.univ l : R) *
          bellBasedEuler (1 : R) (l ⟨μ - 1, by omega⟩) z y *
          ∏ j : Fin (μ - 1), higherOrderEulerNumber (1 : R) (l ⟨j.val, by omega⟩) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : μ ≠ 0) with ⟨m, rfl⟩
  let g : Fin (m + 1) → R⟦X⟧ :=
    Fin.snoc (fun _ : Fin m ↦ eulerBaseSeries R 1) (bellBasedEulerSeries (1 : R) z y)
  have hprod := umbralFunctional_prod_X_pow (m + 1) n g
  rw [← bellBasedEulerSeries_natCast_eq_prod m y z] at hprod
  rw [hprod]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
  have hlast : umbralFunctional (bellBasedEulerSeries (1 : R) z y)
      (Polynomial.X ^ (l (Fin.last m))) =
      bellBasedEuler (1 : R) (l ⟨m.succ - 1, by omega⟩) z y := by
    rw [umbralFunctional_bellBasedEulerSeries_X_pow]
    rfl
  have heul : ∀ j : Fin m,
      umbralFunctional (eulerBaseSeries R 1) (Polynomial.X ^ (l j.castSucc)) =
        higherOrderEulerNumber (1 : R) (l ⟨j.val, by omega⟩) := fun j ↦ by
    rw [umbralFunctional_X_pow, ← higherOrderEulerNumber_def]
    rfl
  rw [hlast]
  simp_rw [heul]
  rw [mul_comm (∏ j : Fin m, _), ← mul_assoc]
  congr 1

/-- Repaired multinomial decomposition of `bellBasedEulerZero (μ : R) y n` for $1 \le \mu$:
${}_{\mathcal{B}}\mathcal{E}_n^{(\mu)}(y) =
\sum_{i_1 + \cdots + i_\mu = n} \binom{n}{i_1, \dots, i_\mu}
{}_{\mathcal{B}}\mathcal{E}_{i_\mu}(y) \prod_{j=1}^{\mu-1} \mathcal{E}_{i_j}$. -/
theorem bellBasedEulerZero_natCast_eq_sum_multinomial {μ : ℕ} (hμ : 1 ≤ μ) (n : ℕ) (y : R) :
    bellBasedEulerZero (μ : R) y n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple μ n,
        (Nat.multinomial Finset.univ l : R) *
          bellBasedEulerZero (1 : R) y (l ⟨μ - 1, by omega⟩) *
          ∏ j : Fin (μ - 1), higherOrderEulerNumber (1 : R) (l ⟨j.val, by omega⟩) := by
  have h := umbralFunctional_bellBasedEulerSeries_natCast_X_pow_eq_sum_multinomial hμ n y 0
  rw [umbralFunctional_bellBasedEulerSeries_X_pow, bellBasedEuler_zero_left] at h
  simpa only [bellBasedEuler_zero_left] using h

/-- Classical Euler polynomial form of the repaired multinomial decomposition for
`bellBasedEuler (μ : R) n 0 y` ($1 \le \mu$). -/
theorem bellBasedEuler_natCast_zero_left_eq_sum_multinomial {μ : ℕ} (hμ : 1 ≤ μ) (n : ℕ)
    (y : R) :
    bellBasedEuler (μ : R) n 0 y =
      ∑ l ∈ Finset.Nat.antidiagonalTuple μ n,
        (Nat.multinomial Finset.univ l : R) *
          bellBasedEuler (1 : R) (l ⟨μ - 1, by omega⟩) 0 y *
          ∏ j : Fin (μ - 1),
            Polynomial.aeval (0 : R) (Polynomial.euler (l ⟨j.val, by omega⟩)) := by
  rw [bellBasedEuler_zero_left, bellBasedEulerZero_natCast_eq_sum_multinomial hμ]
  simp only [bellBasedEuler_zero_left, higherOrderEulerNumber_one]

end MultinomialFormula

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma touchardBellPoly_one_zero :
    Combinatorics.touchardBellPoly 0 (1 : ℚ) = 1 := by
  rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.completeBellPoly_zero]

private lemma touchardBellPoly_one_one :
    Combinatorics.touchardBellPoly 1 (1 : ℚ) = 1 := by
  rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.completeBellPoly_one]

private lemma touchardBellPoly_one_two :
    Combinatorics.touchardBellPoly 2 (1 : ℚ) = 2 := by
  rw [← Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.completeBellPoly_two]
  norm_num

private lemma bellBasedEulerZero_rat_one_one_zero :
    bellBasedEulerZero (1 : ℚ) 1 0 = 1 := bellBasedEulerZero_zero 1 1

private lemma bellBasedEulerZero_rat_one_one_one :
    bellBasedEulerZero (1 : ℚ) 1 1 = 1 / 2 := by
  rw [← bellBasedEuler_zero_left, bellBasedEuler_eq_sum_higherOrderEuler_touchard,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
    one_mul, higherOrderEuler_one, Polynomial.euler_zero, Polynomial.euler_one, map_one, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    touchardBellPoly_one_zero, touchardBellPoly_one_one, mul_one]
  norm_num

private lemma bellBasedEulerZero_rat_one_one_two :
    bellBasedEulerZero (1 : ℚ) 1 2 = 1 := by
  rw [← bellBasedEuler_zero_left, bellBasedEuler_eq_sum_higherOrderEuler_touchard,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, higherOrderEuler_one, Polynomial.euler_zero, Polynomial.euler_one,
    Polynomial.euler_two, map_one, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, touchardBellPoly_one_zero, touchardBellPoly_one_one,
    touchardBellPoly_one_two]
  norm_num

/-- Explicit values of `bellBasedEulerPoly (1 : ℚ) 1 k` for `k = 0, 1, 2`. -/
theorem bellBasedEulerPoly_rat_one_one_evals :
    bellBasedEulerPoly (1 : ℚ) 1 0 = 1 ∧
      bellBasedEulerPoly (1 : ℚ) 1 1 = Polynomial.X + Polynomial.C (1 / 2) ∧
      bellBasedEulerPoly (1 : ℚ) 1 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  refine ⟨bellBasedEulerPoly_zero 1 1, ?_, ?_⟩
  · rw [bellBasedEulerPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      one_mul, bellBasedEulerZero_rat_one_one_zero, bellBasedEulerZero_rat_one_one_one,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, map_one, mul_one, one_mul]
  · rw [bellBasedEulerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
      bellBasedEulerZero_rat_one_one_zero, bellBasedEulerZero_rat_one_one_one,
      bellBasedEulerZero_rat_one_one_two, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hc : (2 : ℚ) * (1 / 2) = 1 := by norm_num
    simp only [hc, pow_zero, pow_one, map_one, one_mul, mul_one]

/-- Explicit expansion witness of `polynomial_eq_sum_bellBasedEulerPoly` on `X ^ 2 : ℚ[X]`,
showing both the concrete decomposition and the exact umbral expansion coefficients. -/
theorem polynomial_eq_sum_bellBasedEulerPoly_X_sq_witness :
    (Polynomial.X ^ 2 : ℚ[X]) =
        (-1 / 2 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 0 +
          (-1 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 1 +
          (1 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 2 ∧
      algebraMap ℚ ℚ (1 / ((0 : ℕ).factorial : ℚ)) *
          umbralFunctional (bellBasedEulerShefferG (1 : ℚ) 1 * PowerSeries.X ^ 0)
            (Polynomial.X ^ 2) = -1 / 2 ∧
      algebraMap ℚ ℚ (1 / ((1 : ℕ).factorial : ℚ)) *
          umbralFunctional (bellBasedEulerShefferG (1 : ℚ) 1 * PowerSeries.X ^ 1)
            (Polynomial.X ^ 2) = -1 ∧
      algebraMap ℚ ℚ (1 / ((2 : ℕ).factorial : ℚ)) *
          umbralFunctional (bellBasedEulerShefferG (1 : ℚ) 1 * PowerSeries.X ^ 2)
            (Polynomial.X ^ 2) = 1 := by
  rcases bellBasedEulerPoly_rat_one_one_evals with ⟨h0, h1, h2⟩
  have hsum : (Polynomial.X ^ 2 : ℚ[X]) =
      (-1 / 2 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 0 +
        (-1 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 1 +
        (1 : ℚ) • bellBasedEulerPoly (1 : ℚ) 1 2 := by
    rw [h0, h1, h2]
    simp only [Polynomial.smul_eq_C_mul, map_neg, map_one]
    have hc : Polynomial.C (-1 / 2 : ℚ) - Polynomial.C (1 / 2 : ℚ) = -1 := by
      rw [← map_sub]
      norm_num
    linear_combination -hc
  let b : ℕ → ℚ := fun k ↦ if k = 0 then -1 / 2 else if k = 1 then -1 else 1
  have hsum' : (Polynomial.X ^ 2 : ℚ[X]) =
      ∑ k ∈ Finset.range 3, b k • bellBasedEulerPoly (1 : ℚ) 1 k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simpa [b] using hsum
  have hb0 := eq_of_eq_sum_bellBasedEulerPoly (1 : ℚ) 1 hsum' (k := 0) (by decide)
  have hb1 := eq_of_eq_sum_bellBasedEulerPoly (1 : ℚ) 1 hsum' (k := 1) (by decide)
  have hb2 := eq_of_eq_sum_bellBasedEulerPoly (1 : ℚ) 1 hsum' (k := 2) (by decide)
  refine ⟨hsum, ?_, ?_, ?_⟩
  · simpa [b] using hb0.symm
  · simpa [b] using hb1.symm
  · simpa [b] using hb2.symm

/-- Real `intervalIntegral` witness at `n = 1, x = 0, y = 1, z = 1`, evaluating to `1`. -/
theorem intervalIntegral_bellBasedEuler_one_witness :
    (∫ v in (0 : ℝ)..(0 + 1), bellBasedEuler (1 : ℝ) 1 v 1) = 1 ∧
      (umbralOp (expSubOneDivX (1 : ℝ)) (bellBasedEulerPoly (1 : ℝ) 1 1)).eval 0 = 1 := by
  have hint := intervalIntegral_bellBasedEuler_one_eq_eval_umbralOp 1 0 1 1
  have hmap : ∀ n : ℕ,
      (bellBasedEulerPoly (1 : ℚ) 1 n).map (algebraMap ℚ ℝ) = bellBasedEulerPoly (1 : ℝ) 1 n := by
    intro n
    simp
  rcases bellBasedEulerPoly_rat_one_one_evals with ⟨_, _, h2⟩
  have h2R : bellBasedEulerPoly (1 : ℝ) 1 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have := congrArg (Polynomial.map (algebraMap ℚ ℝ)) h2
    simpa [hmap 2] using this
  have hrhs : (umbralOp (expSubOneDivX (1 : ℝ)) (bellBasedEulerPoly (1 : ℝ) 1 1)).eval 0 = 1 := by
    rw [umbralOp_expSubOneDivX_bellBasedEulerPoly_one, h2R]
    simp [Polynomial.eval_smul]
  exact ⟨hint.trans hrhs, hrhs⟩

/-- Multinomial witness at `μ = 2, n = 2, y = 1` over `ℚ`: both `bellBasedEulerZero 2 1 2` and
the multinomial sum evaluate to `1 / 2`. -/
theorem bellBasedEulerZero_two_two_witness :
    bellBasedEulerZero (2 : ℚ) 1 2 = 1 / 2 ∧
      (∑ l ∈ Finset.Nat.antidiagonalTuple 2 2,
        (Nat.multinomial Finset.univ l : ℚ) *
          bellBasedEulerZero (1 : ℚ) 1 (l ⟨2 - 1, by omega⟩) *
          ∏ j : Fin (2 - 1), higherOrderEulerNumber (1 : ℚ) (l ⟨j.val, by omega⟩)) = 1 / 2 := by
  have hmult := bellBasedEulerZero_natCast_eq_sum_multinomial (R := ℚ) (by decide : 1 ≤ 2) 2 1
  have hsum :
      (∑ l ∈ Finset.Nat.antidiagonalTuple 2 2,
        (Nat.multinomial Finset.univ l : ℚ) *
          bellBasedEulerZero (1 : ℚ) 1 (l ⟨2 - 1, by omega⟩) *
          ∏ j : Fin (2 - 1), higherOrderEulerNumber (1 : ℚ) (l ⟨j.val, by omega⟩)) = 1 / 2 := by
    rw [Finset.Nat.antidiagonalTuple_two, Finset.sum_map,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hm02 : Nat.multinomial (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (0, 2)) = 1 := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (0, 2))
      rw [Fin.prod_univ_two, Fin.sum_univ_two] at hs
      simpa using hs
    have hm11 : Nat.multinomial (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (1, 1)) = 2 := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (1, 1))
      rw [Fin.prod_univ_two, Fin.sum_univ_two] at hs
      simpa using hs
    have hm20 : Nat.multinomial (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (2, 0)) = 1 := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin 2))
        ((piFinTwoEquiv fun _ ↦ ℕ).symm (2, 0))
      rw [Fin.prod_univ_two, Fin.sum_univ_two] at hs
      simpa using hs
    have hidx0 : ∀ a b : ℕ, ((piFinTwoEquiv fun _ ↦ ℕ).symm (a, b)) ⟨0, by omega⟩ = a :=
      fun _ _ ↦ rfl
    have hidx1 : ∀ a b : ℕ, ((piFinTwoEquiv fun _ ↦ ℕ).symm (a, b)) ⟨2 - 1, by omega⟩ = b :=
      fun _ _ ↦ rfl
    dsimp only [Function.Embedding.coeFn_mk]
    rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Fin.val_zero, hidx0, hidx1, hm02, hm11, hm20, higherOrderEulerNumber_one]
    norm_num
    rw [bellBasedEulerZero_rat_one_one_one, bellBasedEulerZero_rat_one_one_two]
    norm_num
  exact ⟨hmult.trans hsum, hsum⟩

end Witnesses

end Papers.arxiv_2104_09129
