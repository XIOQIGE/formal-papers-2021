module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On a polynomial congruence
for Eulerian polynomials", arXiv:2101.07384 (v1), https://arxiv.org/abs/2101.07384. Original
paper copyright (c) 2021 Ira M. Gessel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Exponential Quotient Generating Series and Denominator Divisibility

This module formalizes the exponential generating-function identity and rational-function
denominator analysis from Ira M. Gessel, *"On a polynomial congruence for Eulerian polynomials"*
(`arXiv:2101.07384v1`).

Working in the formal power series ring `K⟮X⟯⟦X⟧` over the rational function field `K⟮X⟯` of a
characteristic-zero field `K` (modeling the polynomial indeterminate `t` by `RatFunc.X` and the
exponential generating-function variable `x` by `PowerSeries.X`), we construct:

* `Papers.«arxiv-2101.07384».expGeomSeries`: the truncated exponential geometric sum
  $1 + t e^x + t^2 e^{2x} + \cdots + t^{j-1} e^{(j-1)x}$, together with its polynomial-coefficient
  expansion $1 + t + \cdots + t^{m-1} + x P(t, x)$;
* `Papers.«arxiv-2101.07384».expDiffQuotient`: the exponential difference quotient
  $(1 - t^j e^{jx}) / (1 - t^m e^{mx})$, its ratio representation in terms of
  `Papers.«arxiv-2101.07384».expGeomSeries`, and the generating-function difference decomposition of
  $m / (1 - t^m e^{mx}) - 1 / (1 - t e^x)$;
* reduced-denominator divisibility of the $x^n / n!$ coefficients of
  `Papers.«arxiv-2101.07384».expDiffQuotient` into $(1 + t + \cdots + t^{m-1})^{n+1}$, yielding
  non-divisibility of the reduced denominator by $t - 1$, along with the prime-$m$ exact-power
  characterization over $\mathbb{Q}$ and a concrete composite-$m$ witness at $(m, j, n) = (4, 2,
  1)$.

## Main declarations

* `Papers.«arxiv-2101.07384».expGeomSeries`, `Papers.«arxiv-2101.07384».expGeomSeries_def`,
  `Papers.«arxiv-2101.07384».expGeomSeries_zero`, `Papers.«arxiv-2101.07384».expGeomSeries_one`,
  `Papers.«arxiv-2101.07384».expGeomSeries_succ`: truncated exponential geometric sum
  $1 + t e^x + \cdots + t^{j-1} e^{(j-1)x}$ in `K⟮X⟯⟦X⟧` and its basic recurrences.
* `Papers.«arxiv-2101.07384».constantCoeff_expGeomSeries`,
  `Papers.«arxiv-2101.07384».isUnit_expGeomSeries`,
  `Papers.«arxiv-2101.07384».coeff_expGeomSeries_eq_algebraMap`,
  `Papers.«arxiv-2101.07384».expGeomSeries_eq_C_add_X_mul`: constant term, invertibility,
  polynomial coefficients, and $C + X \cdot P$ decomposition of
  `Papers.«arxiv-2101.07384».expGeomSeries`.
* `Papers.«arxiv-2101.07384».expDiffQuotient`, `Papers.«arxiv-2101.07384».expDiffQuotient_def`,
  `Papers.«arxiv-2101.07384».expDiffQuotient_zero_right`,
  `Papers.«arxiv-2101.07384».expDiffQuotient_self`: exponential difference quotient
  $(1 - t^j e^{jx})(1 - t^m e^{mx})^{-1}$ in `K⟮X⟯⟦X⟧` and boundary values.
* `Papers.«arxiv-2101.07384».expDiffQuotient_eq_expGeomSeries_mul_inv`: ratio identity equating
  `Papers.«arxiv-2101.07384».expDiffQuotient` to
  `Papers.«arxiv-2101.07384».expGeomSeries K j * (Papers.«arxiv-2101.07384».expGeomSeries K m)⁻¹`.
* `Papers.«arxiv-2101.07384».C_mul_inv_sub_inv_eq_sub_expGeomSeries_mul_inv`,
  `Papers.«arxiv-2101.07384».C_mul_inv_sub_inv_eq_sum_expDiffQuotient`: generating-function
  difference decomposition
  $m (1 - t^m e^{mx})^{-1} - (1 - t e^x)^{-1} =
    m (1 - t^m e^{mx})^{-1} - (1 + t e^x + \cdots + t^{m-1} e^{(m-1)x})(1 - t^m e^{mx})^{-1} =
    \sum_{j=0}^{m-1} (1 - t^j e^{jx})(1 - t^m e^{mx})^{-1}$.
* `Papers.«arxiv-2101.07384».exists_coeff_inv_expGeomSeries_eq_div`,
  `Papers.«arxiv-2101.07384».exists_coeff_expDiffQuotient_eq_div`: unreduced fraction
  representations over $(1 + t + \cdots + t^{m-1})^{n+1}$.
* `Papers.«arxiv-2101.07384».denom_coeff_expDiffQuotient_dvd_geomSum_pow`,
  `Papers.«arxiv-2101.07384».denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow`:
  reduced-denominator divisibility into $(1 + t + \cdots + t^{m-1})^{n+1}$ for all $m \ge 1$.
* `Papers.«arxiv-2101.07384».not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient`:
  non-divisibility of the reduced denominator of the $x^n / n!$ coefficient of
  `Papers.«arxiv-2101.07384».expDiffQuotient` by $t - 1$.
* `Papers.«arxiv-2101.07384».exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow`: over
  $\mathbb{Q}$ for prime $m$, the monic reduced denominator is an exact power of
  $1 + t + \cdots + t^{m-1}$.
* `Papers.«arxiv-2101.07384».expDiffQuotient_four_two`,
  `Papers.«arxiv-2101.07384».coeff_one_expDiffQuotient_four_two`,
  `Papers.«arxiv-2101.07384».denom_factorial_mul_coeff_one_expDiffQuotient_four_two`, and
`Papers.«arxiv-2101.07384».not_exists_denom_coeff_one_expDiffQuotient_four_two_eq_C_mul_geomSum_pow`
  : explicit evaluation at $(m, j, n) = (4, 2, 1)$ showing the reduced denominator is
  $(1 + t^2)^2$.

## Source correspondence

* `Eulerian_congruence.tex`, lines 64–68 (unnumbered displayed
  identity): `Papers.«arxiv-2101.07384».C_mul_inv_sub_inv_eq_sub_expGeomSeries_mul_inv` and
  `Papers.«arxiv-2101.07384».C_mul_inv_sub_inv_eq_sum_expDiffQuotient`.
* `Eulerian_congruence.tex`, Equation (4) (lines 70–73):
  `Papers.«arxiv-2101.07384».expDiffQuotient` and
  `Papers.«arxiv-2101.07384».expDiffQuotient_eq_expGeomSeries_mul_inv`.
* `Eulerian_congruence.tex`, lines 75–77:
  `Papers.«arxiv-2101.07384».expGeomSeries_eq_C_add_X_mul`,
  `Papers.«arxiv-2101.07384».denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow`,
  `Papers.«arxiv-2101.07384».not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient`, and
  `Papers.«arxiv-2101.07384».exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow`
  (`arXiv:2101.07384v1`).

## Formalization notes

* Statement discrepancy / formalization note on line 77 of
  `Eulerian_congruence.tex`: the text remarks that the denominator
  of the coefficient of $x^n / n!$ in Equation (4) is a constant times a power of
  $1 + t + \cdots + t^{m-1}$ and is therefore not divisible by $t - 1$. For an unreduced common
  denominator this holds for every $m \ge 1$
  (`Papers.«arxiv-2101.07384».exists_coeff_expDiffQuotient_eq_div`), so the monic reduced
  denominator `RatFunc.denom` always divides $(1 + t + \cdots + t^{m-1})^{n+1}$
  (`Papers.«arxiv-2101.07384».denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow`), which
  already implies non-divisibility by $t - 1$
  (`Papers.«arxiv-2101.07384».not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient`). Over
  $\mathbb{Q}$, the stronger exact-power statement holds for prime $m$ by irreducibility of
  $\Phi_m(t)$
  (`Papers.«arxiv-2101.07384».exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow`),
  whereas for composite $m$ proper cyclotomic factors of $1 + t + \cdots + t^{m-1}$ may cancel: at
  $(m, j, n) = (4, 2, 1)$, Equation (4) simplifies to $(1 + t^2 e^{2x})^{-1}$, whose $x^1 / 1!$
  coefficient $-2 t^2 / (1 + t^2)^2$ has reduced denominator $(1 + t^2)^2$
  (`Papers.«arxiv-2101.07384».denom_factorial_mul_coeff_one_expDiffQuotient_four_two`), and
`Papers.«arxiv-2101.07384».not_exists_denom_coeff_one_expDiffQuotient_four_two_eq_C_mul_geomSum_pow`
  shows this is not a scalar multiple of any power of $1 + t + t^2 + t^3$.
-/

public section

namespace Papers.arxiv_2101_07384

open scoped Polynomial PowerSeries RatFunc

/-! ### Private polynomial and power-series helpers -/

private lemma eval_one_geomSum_X (K : Type*) [CommSemiring K] (m : ℕ) :
    Polynomial.eval 1 (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) = (m : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.eval_add, ih]
    simp

private lemma geomSum_X_ne_zero (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) ≠ 0 := by
  intro h
  have heval := congrArg (Polynomial.eval 1) h
  rw [eval_one_geomSum_X, Polynomial.eval_zero, Nat.cast_eq_zero] at heval
  omega

private lemma poly_one_sub_X_pow_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    (1 - (Polynomial.X : K[X]) ^ m) ≠ 0 := by
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  have hm0 : m ≠ 0 := by omega
  simp [zero_pow hm0] at heval

private lemma C_X_pow_mul_rescale_exp_eq_pow (K : Type*) [Field K] [CharZero K] (i : ℕ) :
    PowerSeries.C (RatFunc.X ^ i : K⟮X⟯) *
        PowerSeries.rescale (i : K⟮X⟯) (PowerSeries.exp K⟮X⟯) =
      (PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) ^ i := by
  rw [mul_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]

private lemma constantCoeff_one_sub_C_X_pow_mul_rescale_exp_ne_zero
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.constantCoeff
        (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
          PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) ≠ 0 := by
  have hconst :
      PowerSeries.constantCoeff
          (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
            PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) =
        algebraMap K[X] K⟮X⟯ (1 - (Polynomial.X : K[X]) ^ m) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_one,
      ite_eq_left rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp, mul_one,
      map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  rw [hconst]
  exact RatFunc.algebraMap_ne_zero (poly_one_sub_X_pow_ne_zero K hm)

private lemma denom_div_eq_of_isCoprime_of_monic {K : Type*} [Field K] {p q : K[X]}
    (hcop : IsCoprime p q) (hq : q.Monic) :
    (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom = q := by
  set x : K⟮X⟯ := algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q
  have hx : x.num * q = p * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hq.ne_zero).mpr rfl
  have hq_dvd : q ∣ x.denom :=
    hcop.symm.dvd_of_dvd_mul_left (hx ▸ dvd_mul_left q x.num)
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom x) hq
    (associated_of_dvd_dvd (RatFunc.denom_div_dvd p q) hq_dvd)

/-! ### Exponential geometric sum series -/

/-- The truncated exponential geometric sum
$1 + t e^x + t^2 e^{2x} + \cdots + t^{j - 1} e^{(j - 1)x}$ in `K⟮X⟯⟦X⟧`, where `t = RatFunc.X`
and `x = PowerSeries.X`. -/
noncomputable def expGeomSeries (K : Type*) [Field K] [CharZero K] (j : ℕ) : K⟮X⟯⟦X⟧ :=
  ∑ i ∈ Finset.range j,
    PowerSeries.C (RatFunc.X ^ i : K⟮X⟯) * PowerSeries.rescale (i : K⟮X⟯) (PowerSeries.exp K⟮X⟯)

/-- Explicit sum unfolding of `Papers.«arxiv-2101.07384».expGeomSeries`. -/
theorem expGeomSeries_def (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    expGeomSeries K j =
      ∑ i ∈ Finset.range j,
        PowerSeries.C (RatFunc.X ^ i : K⟮X⟯) *
          PowerSeries.rescale (i : K⟮X⟯) (PowerSeries.exp K⟮X⟯) := by
  rfl

/-- At $j = 0$, `Papers.«arxiv-2101.07384».expGeomSeries K 0` vanishes. -/
@[simp, grind =]
theorem expGeomSeries_zero (K : Type*) [Field K] [CharZero K] :
    expGeomSeries K 0 = 0 := by
  simp [expGeomSeries_def]

/-- At $j = 1$, `Papers.«arxiv-2101.07384».expGeomSeries K 1` equals `1`. -/
@[simp, grind =]
theorem expGeomSeries_one (K : Type*) [Field K] [CharZero K] :
    expGeomSeries K 1 = 1 := by
  simp [expGeomSeries_def]

/-- Recurrence splitting off the top summand of `Papers.«arxiv-2101.07384».expGeomSeries`. -/
theorem expGeomSeries_succ (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    expGeomSeries K (j + 1) =
      expGeomSeries K j +
        PowerSeries.C (RatFunc.X ^ j : K⟮X⟯) *
          PowerSeries.rescale (j : K⟮X⟯) (PowerSeries.exp K⟮X⟯) := by
  rw [expGeomSeries_def, Finset.sum_range_succ, ← expGeomSeries_def]

/-- Each coefficient of `Papers.«arxiv-2101.07384».expGeomSeries K j` lies in the polynomial
subring image of `K[X]` inside `K⟮X⟯`, given explicitly by
$\sum_{i=0}^{j-1} (i^n / n!) t^i$. -/
theorem coeff_expGeomSeries_eq_algebraMap (K : Type*) [Field K] [CharZero K] (j n : ℕ) :
    PowerSeries.coeff n (expGeomSeries K j) =
      algebraMap K[X] K⟮X⟯
        (∑ i ∈ Finset.range j,
          Polynomial.C ((i : K) ^ n / (n.factorial : K)) * (Polynomial.X : K[X]) ^ i) := by
  rw [expGeomSeries_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hrat :
      algebraMap ℚ K⟮X⟯ (1 / (n.factorial : ℚ)) = RatFunc.C ((n.factorial : K)⁻¹) := by
    rw [← RatFunc.algebraMap_eq_C, one_div, map_inv₀, map_natCast, map_inv₀, map_natCast]
  have hi : ((i : K⟮X⟯) ^ n) = RatFunc.C ((i : K) ^ n) := by
    rw [← RatFunc.algebraMap_eq_C, map_pow, map_natCast]
  rw [hrat, hi, div_eq_mul_inv, map_mul]
  ring

/-- The constant term of `Papers.«arxiv-2101.07384».expGeomSeries K j` is the polynomial
$1 + t + \cdots + t^{j - 1}$ embedded in `K⟮X⟯`. -/
@[simp, grind =]
theorem constantCoeff_expGeomSeries (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    PowerSeries.constantCoeff (expGeomSeries K j) =
      algebraMap K[X] K⟮X⟯ (∑ i ∈ Finset.range j, (Polynomial.X : K[X]) ^ i) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expGeomSeries_eq_algebraMap]
  simp

/-- For $m \ge 1$, the truncated exponential geometric sum
`Papers.«arxiv-2101.07384».expGeomSeries K m` is a unit in `K⟮X⟯⟦X⟧` because its constant term
$1 + t + \cdots + t^{m-1}$ is nonzero in `K⟮X⟯`. -/
theorem isUnit_expGeomSeries (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (expGeomSeries K m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_expGeomSeries, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (geomSum_X_ne_zero K hm)

/-- Decomposition $1 + t e^x + \cdots + t^{m-1} e^{(m-1)x} = (1 + t + \cdots + t^{m-1}) + x P(t, x)$
where every $x^k$-coefficient of $P(t, x)$ is a polynomial in $t$. -/
theorem expGeomSeries_eq_C_add_X_mul (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ∃ P : K⟮X⟯⟦X⟧,
      (∀ k, ∃ p : K[X], PowerSeries.coeff k P = algebraMap K[X] K⟮X⟯ p) ∧
        expGeomSeries K m =
          PowerSeries.C (algebraMap K[X] K⟮X⟯ (∑ i ∈ Finset.range m, Polynomial.X ^ i)) +
            PowerSeries.X * P := by
  refine ⟨PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (expGeomSeries K m), ?_, ?_⟩
  · intro k
    rw [PowerSeries.coeff_mk, coeff_expGeomSeries_eq_algebraMap]
    exact ⟨_, rfl⟩
  · have hshift := PowerSeries.sub_const_eq_X_mul_shift (expGeomSeries K m)
    rw [constantCoeff_expGeomSeries] at hshift
    exact eq_add_of_sub_eq' hshift

/-! ### Exponential difference quotient series -/

/-- The exponential difference quotient generating series
$(1 - t^j e^{jx})(1 - t^m e^{mx})^{-1}$ in `K⟮X⟯⟦X⟧`, where `t = RatFunc.X` and
`x = PowerSeries.X`. -/
noncomputable def expDiffQuotient (K : Type*) [Field K] [CharZero K] (m j : ℕ) : K⟮X⟯⟦X⟧ :=
  (1 - PowerSeries.C (RatFunc.X ^ j : K⟮X⟯) *
      PowerSeries.rescale (j : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) *
    (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
      PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹

/-- Explicit product-inverse unfolding of `Papers.«arxiv-2101.07384».expDiffQuotient`. -/
theorem expDiffQuotient_def (K : Type*) [Field K] [CharZero K] (m j : ℕ) :
    expDiffQuotient K m j =
      (1 - PowerSeries.C (RatFunc.X ^ j : K⟮X⟯) *
          PowerSeries.rescale (j : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) *
        (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
          PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ := by
  rfl

/-- At $j = 0$, the exponential difference quotient
`Papers.«arxiv-2101.07384».expDiffQuotient K m 0` vanishes. -/
@[simp, grind =]
theorem expDiffQuotient_zero_right (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    expDiffQuotient K m 0 = 0 := by
  simp [expDiffQuotient_def]

/-- When $m \ge 1$, the diagonal exponential difference quotient
`Papers.«arxiv-2101.07384».expDiffQuotient K m m` equals `1` in `K⟮X⟯⟦X⟧`. -/
theorem expDiffQuotient_self (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    expDiffQuotient K m m = 1 := by
  rw [expDiffQuotient_def]
  exact PowerSeries.mul_inv_cancel _
    (constantCoeff_one_sub_C_X_pow_mul_rescale_exp_ne_zero K hm)

private lemma mul_expGeomSeries_eq_one_sub (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) * expGeomSeries K k =
      1 - PowerSeries.C (RatFunc.X ^ k : K⟮X⟯) *
        PowerSeries.rescale (k : K⟮X⟯) (PowerSeries.exp K⟮X⟯) := by
  rw [expGeomSeries_def]
  simp_rw [C_X_pow_mul_rescale_exp_eq_pow]
  exact mul_neg_geom_sum (PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) k

/-- For $m \ge 1$, the exponential difference quotient $(1 - t^j e^{jx})(1 - t^m e^{mx})^{-1}$
equals the quotient of truncated exponential geometric sums
$(1 + t e^x + \cdots + t^{j-1} e^{(j-1)x})(1 + t e^x + \cdots + t^{m-1} e^{(m-1)x})^{-1}$. -/
theorem expDiffQuotient_eq_expGeomSeries_mul_inv (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    expDiffQuotient K m j = expGeomSeries K j * (expGeomSeries K m)⁻¹ := by
  have hcm : PowerSeries.constantCoeff (expGeomSeries K m) ≠ 0 := by
    rw [constantCoeff_expGeomSeries]
    exact RatFunc.algebraMap_ne_zero (geomSum_X_ne_zero K hm)
  have hc1 :
      PowerSeries.constantCoeff
          (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) ≠ 0 := by
    simpa using constantCoeff_one_sub_C_X_pow_mul_rescale_exp_ne_zero K (le_refl 1)
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcm, expDiffQuotient_def,
    ← mul_expGeomSeries_eq_one_sub K j, ← mul_expGeomSeries_eq_one_sub K m,
    PowerSeries.mul_inv_rev]
  calc
    (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) * expGeomSeries K j *
        ((expGeomSeries K m)⁻¹ *
          (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹) *
        expGeomSeries K m
      = expGeomSeries K j *
          ((1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) *
            (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹) *
          (expGeomSeries K m * (expGeomSeries K m)⁻¹) := by ring
    _ = expGeomSeries K j := by
      rw [PowerSeries.mul_inv_cancel _ hc1, PowerSeries.mul_inv_cancel _ hcm, mul_one, mul_one]

/-- Intermediate generating-function identity: for $m \ge 1$,
$m (1 - t^m e^{mx})^{-1} - (1 - t e^x)^{-1} =
  m (1 - t^m e^{mx})^{-1} - (1 + t e^x + \cdots + t^{m-1} e^{(m-1)x})(1 - t^m e^{mx})^{-1}$. -/
theorem C_mul_inv_sub_inv_eq_sub_expGeomSeries_mul_inv (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.C (m : K⟮X⟯) *
        (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
          PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ -
      (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹ =
      PowerSeries.C (m : K⟮X⟯) *
          (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
            PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ -
        expGeomSeries K m *
          (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
            PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ := by
  have hcm : PowerSeries.constantCoeff (expGeomSeries K m) ≠ 0 := by
    rw [constantCoeff_expGeomSeries]
    exact RatFunc.algebraMap_ne_zero (geomSum_X_ne_zero K hm)
  congr 1
  symm
  rw [← mul_expGeomSeries_eq_one_sub K m, PowerSeries.mul_inv_rev, ← mul_assoc,
    PowerSeries.mul_inv_cancel _ hcm, one_mul]

/-- Generating-function difference decomposition: for $m \ge 1$,
$m (1 - t^m e^{mx})^{-1} - (1 - t e^x)^{-1} =
  \sum_{j=0}^{m-1} (1 - t^j e^{jx})(1 - t^m e^{mx})^{-1}$. -/
theorem C_mul_inv_sub_inv_eq_sum_expDiffQuotient (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.C (m : K⟮X⟯) *
        (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
          PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ -
      (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹ =
      ∑ j ∈ Finset.range m, expDiffQuotient K m j := by
  rw [C_mul_inv_sub_inv_eq_sub_expGeomSeries_mul_inv K hm]
  simp_rw [expDiffQuotient_def, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, ← expGeomSeries_def, sub_mul, map_natCast]

/-! ### Denominator divisibility and non-divisibility by `X - 1` -/

private lemma exists_div_pow_sum {K : Type*} [Field K] {g : K[X]} {N : ℕ} {α : Type*}
    (s : Finset α) (f : α → K⟮X⟯)
    (hf : ∀ a ∈ s, ∃ p : K[X], f a = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (g ^ N)) :
    ∃ p : K[X], ∑ a ∈ s, f a = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (g ^ N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨p₁, hp₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨p₂, hp₂⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    exact ⟨p₁ + p₂, by rw [hp₁, hp₂, ← add_div, ← map_add]⟩

private lemma exists_div_pow_of_le {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0)
    {k N : ℕ} (hk : k ≤ N) {r : K⟮X⟯}
    (hr : ∃ p : K[X], r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (g ^ k)) :
    ∃ p : K[X], r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (g ^ N) := by
  obtain ⟨p, rfl⟩ := hr
  refine ⟨p * g ^ (N - k), ?_⟩
  have hpow : g ^ N = g ^ k * g ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hne : algebraMap K[X] K⟮X⟯ (g ^ (N - k)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ hg)
  rw [hpow, map_mul, map_mul, mul_div_mul_right _ _ hne]

/-- For $m \ge 1$ and every $n \ge 0$, the $x^n$-coefficient of
`(Papers.«arxiv-2101.07384».expGeomSeries K m)⁻¹` can be written over the unreduced denominator
$(1 + t + \cdots + t^{m-1})^{n+1}$. -/
theorem exists_coeff_inv_expGeomSeries_eq_div (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ p : K[X],
      PowerSeries.coeff n (expGeomSeries K m)⁻¹ =
        algebraMap K[X] K⟮X⟯ p /
          algebraMap K[X] K⟮X⟯ ((∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1)) := by
  set g : K[X] := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  have hg : g ≠ 0 := geomSum_X_ne_zero K hm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_inv, constantCoeff_expGeomSeries]
    split_ifs with hn
    · subst hn
      exact ⟨1, by rw [zero_add, pow_one, map_one, one_div]⟩
    · have hsum :
          ∃ p : K[X],
            (∑ x ∈ Finset.antidiagonal n,
                if x.2 < n then
                  PowerSeries.coeff x.1 (expGeomSeries K m) *
                    PowerSeries.coeff x.2 (expGeomSeries K m)⁻¹
                else 0) =
              algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ (g ^ n) := by
        refine exists_div_pow_sum (Finset.antidiagonal n) _ fun x _ ↦ ?_
        split_ifs with hx
        · obtain ⟨p₂, hp₂⟩ := exists_div_pow_of_le hg (Nat.succ_le_of_lt hx) (ih x.2 hx)
          rw [coeff_expGeomSeries_eq_algebraMap, hp₂, ← mul_div_assoc, ← map_mul]
          exact ⟨_, rfl⟩
        · exact ⟨0, by simp⟩
      obtain ⟨p, hp⟩ := hsum
      refine ⟨-p, ?_⟩
      change -(algebraMap K[X] K⟮X⟯ g)⁻¹ * _ = _
      rw [hp, map_neg, neg_mul, ← div_eq_inv_mul, div_div, ← map_mul, ← pow_succ, neg_div]

/-- For $m \ge 1$ and all $j, n \ge 0$, the $x^n$-coefficient of
`Papers.«arxiv-2101.07384».expDiffQuotient K m j` can be written over the unreduced denominator
$(1 + t + \cdots + t^{m-1})^{n+1}$. -/
theorem exists_coeff_expDiffQuotient_eq_div (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (j n : ℕ) :
    ∃ p : K[X],
      PowerSeries.coeff n (expDiffQuotient K m j) =
        algebraMap K[X] K⟮X⟯ p /
          algebraMap K[X] K⟮X⟯ ((∑ i ∈ Finset.range m, Polynomial.X ^ i) ^ (n + 1)) := by
  set g : K[X] := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  have hg : g ≠ 0 := geomSum_X_ne_zero K hm
  rw [expDiffQuotient_eq_expGeomSeries_mul_inv K hm j, PowerSeries.coeff_mul]
  refine exists_div_pow_sum (Finset.antidiagonal n) _ fun x hx ↦ ?_
  have hx_le : x.2 + 1 ≤ n + 1 :=
    Nat.add_le_add_right (Nat.le_of_add_left_le (Finset.mem_antidiagonal.mp hx).le) 1
  obtain ⟨p₂, hp₂⟩ :=
    exists_div_pow_of_le hg hx_le (exists_coeff_inv_expGeomSeries_eq_div K hm x.2)
  rw [coeff_expGeomSeries_eq_algebraMap, hp₂, ← mul_div_assoc, ← map_mul]
  exact ⟨_, rfl⟩

/-- For $m \ge 1$, the monic reduced denominator of the $x^n$-coefficient of
`Papers.«arxiv-2101.07384».expDiffQuotient K m j` divides $(1 + t + \cdots + t^{m-1})^{n+1}$ in
`K[X]`. -/
theorem denom_coeff_expDiffQuotient_dvd_geomSum_pow (K : Type*) [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (j n : ℕ) :
    (PowerSeries.coeff n (expDiffQuotient K m j)).denom ∣
      (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) ^ (n + 1) := by
  obtain ⟨p, hp⟩ := exists_coeff_expDiffQuotient_eq_div K hm j n
  rw [hp]
  exact RatFunc.denom_div_dvd p _

/-- For $m \ge 1$, the monic reduced denominator of the $x^n / n!$ coefficient
`n! * coeff n (Papers.«arxiv-2101.07384».expDiffQuotient K m j)` divides
$(1 + t + \cdots + t^{m-1})^{n+1}$ in `K[X]`. -/
theorem denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (j n : ℕ) :
    ((n.factorial : K⟮X⟯) * PowerSeries.coeff n (expDiffQuotient K m j)).denom ∣
      (∑ i ∈ Finset.range m, (Polynomial.X : K[X]) ^ i) ^ (n + 1) := by
  obtain ⟨p, hp⟩ := exists_coeff_expDiffQuotient_eq_div K hm j n
  have hcast : (n.factorial : K⟮X⟯) = algebraMap K[X] K⟮X⟯ (n.factorial : K[X]) := by
    rw [map_natCast]
  rw [hp, hcast, ← mul_div_assoc, ← map_mul]
  exact RatFunc.denom_div_dvd ((n.factorial : K[X]) * p) _

/-- For $m \ge 1$ over any field $K$ of characteristic zero, $t - 1$ does not divide the monic
reduced denominator of the $x^n / n!$ coefficient of
`Papers.«arxiv-2101.07384».expDiffQuotient K m j`. -/
theorem not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (j n : ℕ) :
    ¬ (Polynomial.X - 1 : K[X]) ∣
      ((n.factorial : K⟮X⟯) * PowerSeries.coeff n (expDiffQuotient K m j)).denom := by
  intro hdvd
  obtain ⟨q, hq⟩ :=
    dvd_trans hdvd (denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow K hm j n)
  have heval := congrArg (Polynomial.eval 1) hq
  rw [Polynomial.eval_pow, eval_one_geomSum_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, pow_eq_zero_iff',
    Nat.cast_eq_zero] at heval
  exact absurd heval.1 (by omega)

/-! ### Prime-`m` exact power characterization and composite-`m` counterexample over `ℚ` -/

/-- When $m$ is prime, $1 + t + \cdots + t^{m-1} = \Phi_m(t)$ is irreducible over $\mathbb{Q}$, so
the monic reduced denominator of the $x^n / n!$ coefficient of
`Papers.«arxiv-2101.07384».expDiffQuotient ℚ m j` is an exact power
$(1 + t + \cdots + t^{m-1})^k$ with $k \le n + 1$. -/
theorem exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow
    {m : ℕ} (hm : m.Prime) (j n : ℕ) :
    ∃ k ≤ n + 1,
      ((n.factorial : ℚ⟮X⟯) * PowerSeries.coeff n (expDiffQuotient ℚ m j)).denom =
        (∑ i ∈ Finset.range m, (Polynomial.X : ℚ[X]) ^ i) ^ k := by
  have : Fact m.Prime := ⟨hm⟩
  have hprime : Prime (Polynomial.cyclotomic m ℚ) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Polynomial.cyclotomic.irreducible_rat hm.pos)
  have hdvd :
      ((n.factorial : ℚ⟮X⟯) * PowerSeries.coeff n (expDiffQuotient ℚ m j)).denom ∣
        (Polynomial.cyclotomic m ℚ) ^ (n + 1) := by
    rw [Polynomial.cyclotomic_prime ℚ m]
    exact denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow ℚ hm.one_le j n
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow hprime (n + 1)).mp hdvd
  refine ⟨k, hk, ?_⟩
  rw [← Polynomial.cyclotomic_prime ℚ m]
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _)
    ((Polynomial.cyclotomic.monic m ℚ).pow k) hassoc

/-- At $(m, j) = (4, 2)$, the difference-of-squares factorization
$1 - t^4 e^{4x} = (1 - t^2 e^{2x})(1 + t^2 e^{2x})$ simplifies
`Papers.«arxiv-2101.07384».expDiffQuotient ℚ 4 2` to $(1 + t^2 e^{2x})^{-1}$. -/
theorem expDiffQuotient_four_two :
    expDiffQuotient ℚ 4 2 =
      (1 + PowerSeries.C (RatFunc.X ^ 2 : ℚ⟮X⟯) *
        PowerSeries.rescale (2 : ℚ⟮X⟯) (PowerSeries.exp ℚ⟮X⟯))⁻¹ := by
  set E : ℚ⟮X⟯⟦X⟧ := PowerSeries.C (RatFunc.X : ℚ⟮X⟯) * PowerSeries.exp ℚ⟮X⟯
  have hc2 : PowerSeries.constantCoeff (1 - E ^ 2) ≠ 0 := by
    rw [← C_X_pow_mul_rescale_exp_eq_pow ℚ 2]
    exact constantCoeff_one_sub_C_X_pow_mul_rescale_exp_ne_zero ℚ (by decide)
  have hfac : (1 - E ^ 4) = (1 - E ^ 2) * (1 + E ^ 2) := by ring
  have hE2_rhs :
      PowerSeries.C (RatFunc.X ^ 2 : ℚ⟮X⟯) *
          PowerSeries.rescale (2 : ℚ⟮X⟯) (PowerSeries.exp ℚ⟮X⟯) = E ^ 2 := by
    simpa [Nat.cast_ofNat] using C_X_pow_mul_rescale_exp_eq_pow ℚ 2
  rw [expDiffQuotient_def, C_X_pow_mul_rescale_exp_eq_pow ℚ 2,
    C_X_pow_mul_rescale_exp_eq_pow ℚ 4, hE2_rhs, hfac, PowerSeries.mul_inv_rev, ← mul_assoc,
    mul_right_comm (1 - E ^ 2), PowerSeries.mul_inv_cancel _ hc2, one_mul]

/-- The $x^1$-coefficient of `Papers.«arxiv-2101.07384».expDiffQuotient ℚ 4 2` equals
$-2 t^2 / (1 + t^2)^2$ in `ℚ⟮X⟯`. -/
theorem coeff_one_expDiffQuotient_four_two :
    PowerSeries.coeff 1 (expDiffQuotient ℚ 4 2) =
      algebraMap ℚ[X] ℚ⟮X⟯ (-2 * Polynomial.X ^ 2) /
        algebraMap ℚ[X] ℚ⟮X⟯ ((1 + Polynomial.X ^ 2) ^ 2) := by
  set φ : ℚ⟮X⟯⟦X⟧ :=
    1 + PowerSeries.C (RatFunc.X ^ 2 : ℚ⟮X⟯) *
      PowerSeries.rescale (2 : ℚ⟮X⟯) (PowerSeries.exp ℚ⟮X⟯)
  have hφ0 : PowerSeries.constantCoeff φ = algebraMap ℚ[X] ℚ⟮X⟯ (1 + Polynomial.X ^ 2) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.coeff_one,
      ite_eq_left rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp, mul_one,
      map_add, map_one, map_pow, RatFunc.algebraMap_X]
  have hφ1 : PowerSeries.coeff 1 φ = algebraMap ℚ[X] ℚ⟮X⟯ (2 * Polynomial.X ^ 2) := by
    rw [map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one,
      map_one, pow_one, mul_one, map_mul, map_ofNat, map_pow, RatFunc.algebraMap_X]
    ring
  rw [expDiffQuotient_four_two, PowerSeries.coeff_inv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [one_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, lt_self_iff_false, tsub_self, zero_lt_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hφ0, hφ1]
  simp_rw [map_pow, map_mul, map_neg, map_ofNat]
  ring

/-- At $(m, j, n) = (4, 2, 1)$, the monic reduced denominator of the $x^1 / 1!$ coefficient of
`Papers.«arxiv-2101.07384».expDiffQuotient ℚ 4 2` equals $(1 + t^2)^2$. -/
theorem denom_factorial_mul_coeff_one_expDiffQuotient_four_two :
    (((1).factorial : ℚ⟮X⟯) * PowerSeries.coeff 1 (expDiffQuotient ℚ 4 2)).denom =
      (1 + Polynomial.X ^ 2 : ℚ[X]) ^ 2 := by
  have hcop : IsCoprime (-2 * Polynomial.X ^ 2 : ℚ[X]) ((1 + Polynomial.X ^ 2 : ℚ[X]) ^ 2) := by
    refine ⟨Polynomial.C (1 / 2 : ℚ) * (Polynomial.X ^ 2 + 2), 1, ?_⟩
    have hC : (Polynomial.C (1 / 2 : ℚ) : ℚ[X]) * (-2 : ℚ[X]) = -1 := by
      have h2 : (-2 : ℚ[X]) = Polynomial.C (-2 : ℚ) := by
        rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_neg]
      rw [h2, ← Polynomial.C_mul]
      norm_num
    calc
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X ^ 2 + 2) * (-2 * Polynomial.X ^ 2) +
          1 * (1 + Polynomial.X ^ 2) ^ 2
        = (Polynomial.C (1 / 2 : ℚ) * (-2)) * ((Polynomial.X ^ 2 + 2) * Polynomial.X ^ 2) +
            (1 + Polynomial.X ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hC]; ring
  have hmonic : ((1 + Polynomial.X ^ 2 : ℚ[X]) ^ 2).Monic := by
    refine Polynomial.Monic.pow ?_ 2
    monicity!
  rw [Nat.factorial_one, Nat.cast_one, one_mul, coeff_one_expDiffQuotient_four_two]
  exact denom_div_eq_of_isCoprime_of_monic hcop hmonic

/-- Composite-$m$ counterexample at $(m, j, n) = (4, 2, 1)$: the reduced denominator of the
$x^1 / 1!$ coefficient of `Papers.«arxiv-2101.07384».expDiffQuotient ℚ 4 2` is not of the form
$c (1 + t + t^2 + t^3)^k$ for any $c \in \mathbb{Q}$ and $k \in \mathbb{N}$. -/
theorem not_exists_denom_coeff_one_expDiffQuotient_four_two_eq_C_mul_geomSum_pow :
    ¬ ∃ (c : ℚ) (k : ℕ),
      (((1).factorial : ℚ⟮X⟯) * PowerSeries.coeff 1 (expDiffQuotient ℚ 4 2)).denom =
        Polynomial.C c * (∑ i ∈ Finset.range 4, (Polynomial.X : ℚ[X]) ^ i) ^ k := by
  rintro ⟨c, k, h⟩
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, zero_mul] at h
    exact RatFunc.denom_ne_zero _ h
  · rw [denom_factorial_mul_coeff_one_expDiffQuotient_four_two] at h
    have h1_deg : (1 + Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hg_deg : (∑ i ∈ Finset.range 4, (Polynomial.X : ℚ[X]) ^ i).natDegree = 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        pow_one]
      compute_degree!
    have hdeg := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, h1_deg, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_pow,
      hg_deg] at hdeg
    omega

end Papers.arxiv_2101_07384

end
