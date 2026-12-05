module

/- Source paper attribution (adapted work):
   Adapted from: Zeynep Özat, Bayram Çekim, Can Kızılateş, and Feng Qi,
   "Parametric kinds of generalized Apostol--Bernoulli polynomials and their
   properties", arXiv:2110.09411 (2021-10-11), https://arxiv.org/abs/2110.09411.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original authors is implied.
-/

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Operational Calculus, Power-Trigonometric Polynomials, and Khan--Raza Operators

This module develops three foundational layers needed for parametric generalized Apostol--Bernoulli
polynomials:

1. **Formal power series trigonometric and regularized `sinc`/`tan`/`cot` calculus**:
   coefficient formulas, derivatives, Pythagorean and addition/double-angle identities, the
   complex Euler identity for `PowerSeries.sin` and `PowerSeries.cos`, the unit series
   `PowerSeries.sincSeries`, `PowerSeries.tanSeries`, and `PowerSeries.zCotMulSeries`, together
   with `HasSum` analytic bridges over `ℝ` and `ℂ`.
2. **Formal operational calculus on univariate polynomials**: the `R`-algebra homomorphism
   `PowerSeries.derivAction : R⟦X⟧ →ₐ[R] Module.End R R[X]` sending `F(t)` to the differential
   operator `F(D_x)`, together with its evaluation on `X ^ n`, Pincherle commutator with `X`,
   multiplicative recurrence `derivAction_mulOp_X_pow`, and unit-free operational differential
   equation `derivAction_diffEq_X_pow`.
3. **Power-trigonometric and Khan--Raza polynomials**: the two-variable power-trigonometric
   polynomials `ApostolBernoulli.cosPowerTrig` ($C_n(x, y)$) and
   `ApostolBernoulli.sinPowerTrig` ($S_n(x, y)$) with their closed-form sums, exponential
   generating functions, complex binomial relation, and `HasSum` expansions, followed by the
   Khan--Raza general polynomials `ApostolBernoulli.khanRazaPoly` and `ApostolBernoulli.khanRaza`
   ($T_n(x, y)$) with their multiplicative and derivative operators (recording the normalization
   `constantCoeff U = 1` needed for $T_0 = 1$ and $\exp(\hat{M}_T t)\{1\}$ in (1.6)/(1.12), while
   $\hat{M}_T(T_n) = T_{n+1}$ holds under the weaker condition `IsUnit (constantCoeff U)`).

## Main declarations

* `PowerSeries.coeff_sin`, `PowerSeries.coeff_cos`, `PowerSeries.constantCoeff_sin`,
  `PowerSeries.constantCoeff_cos`, `PowerSeries.isUnit_cos`, `PowerSeries.derivative_sin`,
  `PowerSeries.derivative_cos`, `PowerSeries.sin_sq_add_cos_sq`, `PowerSeries.rescale_cos_add`,
  `PowerSeries.rescale_sin_add`, `PowerSeries.rescale_two_mul_sin`,
  `PowerSeries.rescale_add_mul_exp`, `PowerSeries.derivative_rescale_exp`,
  `PowerSeries.derivative_rescale_cos`, `PowerSeries.derivative_rescale_sin`.
* `PowerSeries.sincSeries`, `PowerSeries.X_mul_sincSeries_eq_sin`,
  `PowerSeries.two_mul_sincSeries_eq_rescale_dividedExp_add`.
* `PowerSeries.tanSeries`, `PowerSeries.cos_mul_tanSeries`,
  `PowerSeries.X_mul_derivative_rescale_cos`.
* `PowerSeries.zCotMulSeries`, `PowerSeries.rescale_sin_mul_zCotMulSeries`,
  `PowerSeries.X_mul_derivative_rescale_sin`.
* `PowerSeries.hasSum_coeff_exp_mul_pow`, `PowerSeries.hasSum_coeff_cos_mul_pow`,
  `PowerSeries.hasSum_coeff_sin_mul_pow`, `PowerSeries.hasSum_coeff_exp_mul_pow_real`,
  `PowerSeries.hasSum_coeff_cos_mul_pow_real`, `PowerSeries.hasSum_coeff_sin_mul_pow_real`.
* `PowerSeries.derivAction`, `PowerSeries.derivAction_X_pow`, `PowerSeries.eval_derivAction_X_pow`,
  `PowerSeries.derivAction_map`, `PowerSeries.derivAction_mulOp_X_pow`,
  `PowerSeries.derivAction_diffEq_X_pow`.
* `ApostolBernoulli.cosTrigPoly`, `ApostolBernoulli.sinTrigPoly`,
  `ApostolBernoulli.cosPowerTrig`, `ApostolBernoulli.sinPowerTrig`,
  `ApostolBernoulli.cosPowerTrig_eq_sum`, `ApostolBernoulli.sinPowerTrig_eq_sum`,
  `ApostolBernoulli.egf_cosPowerTrig`, `ApostolBernoulli.egf_sinPowerTrig`,
  `ApostolBernoulli.add_mul_pow_eq_cosPowerTrig_add_mul_sinPowerTrig`,
  `ApostolBernoulli.complex_add_mul_I_pow`, `ApostolBernoulli.hasSum_cosPowerTrig`,
  `ApostolBernoulli.hasSum_sinPowerTrig`, `ApostolBernoulli.hasSum_cosPowerTrig_real`,
  `ApostolBernoulli.hasSum_sinPowerTrig_real`.
* `ApostolBernoulli.khanRazaPoly`, `ApostolBernoulli.khanRaza`,
  `ApostolBernoulli.khanRazaMulOp`, `ApostolBernoulli.khanRazaDerivOp`,
  `ApostolBernoulli.khanRaza_coeff_series`, `ApostolBernoulli.khanRazaMulOp_khanRazaPoly`,
  `ApostolBernoulli.khanRazaDerivOp_khanRazaPoly`,
  `ApostolBernoulli.khanRazaMulOp_khanRazaDerivOp_khanRazaPoly`,
  `ApostolBernoulli.iterate_khanRazaMulOp_one`, `ApostolBernoulli.khanRazaMulOp_exp_series`,
  `ApostolBernoulli.khanRazaPoly_zero_ne_one_of_constantCoeff_ne_one`.

## Source correspondence

Formalizes Section 1 (equations (1.2)--(1.3) and (1.6)--(1.12)) of
Z. Özat, B. Çekim, C. Kızılateş, and F. Qi, *Parametric kinds of generalized Apostol--Bernoulli
polynomials and their properties*, arXiv:2110.09411v2:
* Equations (1.2)--(1.3): `ApostolBernoulli.cosPowerTrig`, `ApostolBernoulli.sinPowerTrig`,
  `ApostolBernoulli.cosPowerTrig_eq_sum`, `ApostolBernoulli.sinPowerTrig_eq_sum`,
  `ApostolBernoulli.egf_cosPowerTrig`, `ApostolBernoulli.egf_sinPowerTrig`,
  `ApostolBernoulli.hasSum_cosPowerTrig`, `ApostolBernoulli.hasSum_sinPowerTrig`.
* Equations (1.6)--(1.12): `ApostolBernoulli.khanRazaPoly`, `ApostolBernoulli.khanRaza`,
  `ApostolBernoulli.khanRazaMulOp`, `ApostolBernoulli.khanRazaDerivOp`,
  `ApostolBernoulli.khanRaza_coeff_series`, `ApostolBernoulli.khanRazaMulOp_khanRazaPoly`,
  `ApostolBernoulli.khanRazaDerivOp_khanRazaPoly`,
  `ApostolBernoulli.khanRazaMulOp_khanRazaDerivOp_khanRazaPoly`,
  `ApostolBernoulli.iterate_khanRazaMulOp_one`, `ApostolBernoulli.khanRazaMulOp_exp_series`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace PowerSeries

open _root_.PowerSeries

section TrigSeries

section Ring

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The `n`-th coefficient of `PowerSeries.sin R`. -/
@[simp, grind =]
theorem coeff_sin (n : ℕ) :
    coeff n (sin R) = if Even n then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n ! : ℚ)) :=
  coeff_mk _ _

/-- The `n`-th coefficient of `PowerSeries.cos R`. -/
@[simp, grind =]
theorem coeff_cos (n : ℕ) :
    coeff n (cos R) = if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n ! : ℚ)) else 0 :=
  coeff_mk _ _

/-- The constant coefficient of `PowerSeries.sin R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_sin : constantCoeff (sin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sin]
  simp

/-- The constant coefficient of `PowerSeries.cos R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_cos : constantCoeff (cos R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos]
  simp

/-- `PowerSeries.cos R` has constant coefficient `1`, hence is a unit in `R⟦X⟧`. -/
theorem isUnit_cos : IsUnit (cos R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

end Ring

section CommRing

variable {R : Type*} [CommRing R]

private theorem constantCoeff_rescale_eq (a : R) (f : R⟦X⟧) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

variable [Algebra ℚ R]

private theorem eq_of_mul_natCast_succ_eq {n : ℕ} {a b : R}
    (h : a * ((n : R) + 1) = b * ((n : R) + 1)) : a = b := by
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hmul := congrArg (· * algebraMap ℚ R (((n : ℚ) + 1)⁻¹)) h
  have hinv : algebraMap ℚ R ((n : ℚ) + 1) * algebraMap ℚ R (((n : ℚ) + 1)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  rw [hcast, mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
  exact hmul

private theorem eq_of_derivative_eq {f g : R⟦X⟧} (hd : d⁄dX f = d⁄dX g)
    (hc : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n =>
    have hn := congrArg (coeff n) hd
    rw [coeff_derivative, coeff_derivative] at hn
    exact eq_of_mul_natCast_succ_eq hn

private theorem eq_of_derivative_eq_mul_C {a : R} {f g : R⟦X⟧}
    (hf : d⁄dX f = C a * f) (hg : d⁄dX g = C a * g) (hc : constantCoeff f = constantCoeff g) :
    f = g := by
  ext n
  induction n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    have hn1 := congrArg (coeff n) hf
    have hn2 := congrArg (coeff n) hg
    rw [coeff_derivative, coeff_C_mul] at hn1 hn2
    exact eq_of_mul_natCast_succ_eq (hn1.trans (by rw [ih, hn2]))

/-- The formal derivative of `PowerSeries.sin R` is `PowerSeries.cos R`. -/
@[simp]
theorem derivative_sin : d⁄dX (sin R) = cos R := by
  ext n
  rw [coeff_derivative, coeff_sin, coeff_cos]
  by_cases hn : Even n
  · have hn1 : ¬Even (n + 1) := by simpa [Nat.even_add_one] using hn
    have hdiv : (n + 1) / 2 = n / 2 := by
      rcases hn with ⟨k, rfl⟩
      omega
    have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [ite_eq_left hn, ite_eq_right hn1, hdiv, hcast, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have h1 : (n ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
    simp [hn, hn1]

/-- The formal derivative of `PowerSeries.cos R` is `-PowerSeries.sin R`. -/
@[simp]
theorem derivative_cos : d⁄dX (cos R) = -sin R := by
  ext n
  rw [coeff_derivative, map_neg, coeff_cos, coeff_sin]
  by_cases hn : Even n
  · have hn1 : ¬Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp [hn, hn1]
  · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
    have hdiv : (n + 1) / 2 = n / 2 + 1 := by
      rw [Nat.even_iff] at hn
      omega
    have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [ite_eq_right hn, ite_eq_left hn1, hdiv, hcast, ← map_mul, ← map_neg]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have h1 : (n ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp

/-- The formal derivative of `rescale a (exp R)` is `C a * rescale a (exp R)`. -/
theorem derivative_rescale_exp (a : R) :
    d⁄dX (rescale a (exp R)) = C a * rescale a (exp R) := by
  rw [derivative_rescale, derivative_exp]

/-- The formal derivative of `rescale a (cos R)` is `-(C a * rescale a (sin R))`. -/
theorem derivative_rescale_cos (a : R) :
    d⁄dX (rescale a (cos R)) = -(C a * rescale a (sin R)) := by
  rw [derivative_rescale, derivative_cos, map_neg, mul_neg]

/-- The formal derivative of `rescale a (sin R)` is `C a * rescale a (cos R)`. -/
theorem derivative_rescale_sin (a : R) :
    d⁄dX (rescale a (sin R)) = C a * rescale a (cos R) := by
  rw [derivative_rescale, derivative_sin]

/-- Formal Pythagorean identity: `sin R ^ 2 + cos R ^ 2 = 1`. -/
theorem sin_sq_add_cos_sq : sin R ^ 2 + cos R ^ 2 = 1 := by
  refine eq_of_derivative_eq ?_ (by simp)
  rw [map_add, derivative_pow, derivative_pow, derivative_sin, derivative_cos, derivative_one]
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

private theorem zero_pair_of_trig_ode {c : R} {F G : R⟦X⟧}
    (hF : d⁄dX F = -C c * G) (hG : d⁄dX G = C c * F)
    (hF0 : constantCoeff F = 0) (hG0 : constantCoeff G = 0) : F = 0 ∧ G = 0 := by
  have hboth : ∀ n : ℕ, coeff n F = 0 ∧ coeff n G = 0 := by
    intro n
    induction n with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using And.intro hF0 hG0
    | succ n ih =>
      have hnF := congrArg (coeff n) hF
      have hnG := congrArg (coeff n) hG
      rw [coeff_derivative, neg_mul, map_neg, coeff_C_mul, ih.2, mul_zero, neg_zero] at hnF
      rw [coeff_derivative, coeff_C_mul, ih.1, mul_zero] at hnG
      exact ⟨eq_of_mul_natCast_succ_eq (by simpa using hnF),
        eq_of_mul_natCast_succ_eq (by simpa using hnG)⟩
  exact ⟨ext fun n ↦ (hboth n).1, ext fun n ↦ (hboth n).2⟩

private theorem rescale_trig_add_zero_pair (a b : R) :
    (rescale a (cos R) * rescale b (cos R) - rescale a (sin R) * rescale b (sin R) -
        rescale (a + b) (cos R) = 0) ∧
      (rescale a (sin R) * rescale b (cos R) + rescale a (cos R) * rescale b (sin R) -
        rescale (a + b) (sin R) = 0) := by
  refine zero_pair_of_trig_ode (c := a + b) ?_ ?_
    (by simp [constantCoeff_rescale_eq]) (by simp [constantCoeff_rescale_eq])
  · simp only [map_sub, Derivation.leibniz, derivative_rescale_cos, derivative_rescale_sin,
      smul_eq_mul, map_add]
    ring
  · simp only [map_sub, map_add, Derivation.leibniz, derivative_rescale_cos,
      derivative_rescale_sin, smul_eq_mul]
    ring

/-- Cosine addition formula in `R⟦X⟧`:
`cos ((a + b) X) = cos (a X) * cos (b X) - sin (a X) * sin (b X)`. -/
theorem rescale_cos_add (a b : R) :
    rescale (a + b) (cos R) =
      rescale a (cos R) * rescale b (cos R) - rescale a (sin R) * rescale b (sin R) :=
  (sub_eq_zero.mp (rescale_trig_add_zero_pair a b).1).symm

/-- Sine addition formula in `R⟦X⟧`:
`sin ((a + b) X) = sin (a X) * cos (b X) + cos (a X) * sin (b X)`. -/
theorem rescale_sin_add (a b : R) :
    rescale (a + b) (sin R) =
      rescale a (sin R) * rescale b (cos R) + rescale a (cos R) * rescale b (sin R) :=
  (sub_eq_zero.mp (rescale_trig_add_zero_pair a b).2).symm

/-- Sine double-angle formula in `R⟦X⟧`:
`sin (2 z X) = 2 * sin (z X) * cos (z X)`. -/
theorem rescale_two_mul_sin (z : R) :
    rescale (2 * z) (sin R) = 2 * rescale z (sin R) * rescale z (cos R) := by
  rw [two_mul, rescale_sin_add]
  ring

/-- Formal Euler identity over any commutative `ℚ`-algebra with an element `i` satisfying
`i ^ 2 = -1`: `exp (i z X) = cos (z X) + C i * sin (z X)`. -/
theorem rescale_mul_exp_of_sq_eq_neg_one {i : R} (hi : i ^ 2 = -1) (z : R) :
    rescale (i * z) (exp R) = rescale z (cos R) + C i * rescale z (sin R) := by
  refine eq_of_derivative_eq_mul_C (a := i * z) (derivative_rescale_exp (i * z)) ?_
    (by simp [constantCoeff_rescale_eq])
  rw [map_add, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
    derivative_rescale_cos, derivative_rescale_sin, map_mul, mul_add]
  have hi2 : C i * C z * (C i * rescale z (sin R)) = -(C z * rescale z (sin R)) := by
    calc
      C i * C z * (C i * rescale z (sin R)) = (C i * C i) * (C z * rescale z (sin R)) := by ring
      _ = C (i ^ 2) * (C z * rescale z (sin R)) := by rw [← map_mul, ← sq]
      _ = -(C z * rescale z (sin R)) := by rw [hi, map_neg, map_one, neg_one_mul]
  rw [hi2]
  ring

/-- Complex Euler addition identity in `R⟦X⟧`: for `i : R` with `i ^ 2 = -1`,
`exp ((x + i * z) X) = exp (x X) * (cos (z X) + C i * sin (z X))`. -/
theorem rescale_add_mul_exp {i : R} (hi : i ^ 2 = -1) (x z : R) :
    rescale (x + i * z) (exp R) =
      rescale x (exp R) * (rescale z (cos R) + C i * rescale z (sin R)) := by
  rw [← exp_mul_exp_eq_exp_add, rescale_mul_exp_of_sq_eq_neg_one hi]

end CommRing

section RegularizedTrig

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The regularized sinc power series `sin(X) / X = ∑_{n ≥ 0} (-1)ⁿ X^{2n} / (2n + 1)!`. -/
def sincSeries : R⟦X⟧ :=
  mk fun n ↦ if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n + 1)! : ℚ)) else 0

variable {R}

/-- Definitional expansion of `PowerSeries.sincSeries`. -/
theorem sincSeries_def :
    sincSeries R =
      mk fun n ↦ if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n + 1)! : ℚ)) else 0 :=
  rfl

/-- The `n`-th coefficient of `PowerSeries.sincSeries R`. -/
@[simp, grind =]
theorem coeff_sincSeries (n : ℕ) :
    coeff n (sincSeries R) =
      if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / ((n + 1)! : ℚ)) else 0 :=
  coeff_mk _ _

/-- The constant coefficient of `PowerSeries.sincSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_sincSeries : constantCoeff (sincSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sincSeries]
  simp

/-- `PowerSeries.sincSeries R` has constant coefficient `1`, hence is a unit in `R⟦X⟧`. -/
theorem isUnit_sincSeries : IsUnit (sincSeries R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Change of coefficients preserves `PowerSeries.sincSeries`. -/
@[simp]
theorem map_sincSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (sincSeries R) = sincSeries S := by
  ext n
  simp [apply_ite f, RingHom.map_rat_algebraMap]

/-- Multiplying `PowerSeries.sincSeries R` by `X` recovers `PowerSeries.sin R`. -/
theorem X_mul_sincSeries_eq_sin : X * sincSeries R = sin R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_sincSeries, coeff_sin]
    by_cases hn : Even n
    · have hn1 : ¬Even (n + 1) := by simpa [Nat.even_add_one] using hn
      have hdiv : (n + 1) / 2 = n / 2 := by
        rcases hn with ⟨k, rfl⟩
        omega
      simp [hn, hn1, hdiv]
    · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
      simp [hn, hn1]

/-- Rescaled form of `X * sincSeries R = sin R`:
`C z * X * rescale z (sincSeries R) = rescale z (sin R)`. -/
theorem C_mul_X_mul_rescale_sincSeries (z : R) :
    C z * X * rescale z (sincSeries R) = rescale z (sin R) := by
  rw [← rescale_X, ← map_mul, X_mul_sincSeries_eq_sin]

variable (R) in
/-- The divided exponential power series `(exp X - 1) / X = ∑_{n ≥ 0} X^n / (n + 1)!`. -/
def dividedExp : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R (1 / ((n + 1)! : ℚ))

private theorem coeff_dividedExp (n : ℕ) :
    coeff n (dividedExp R) = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) :=
  coeff_mk _ _

/-- Relation between `PowerSeries.sincSeries` and `PowerSeries.dividedExp` when `i ^ 2 = -1`:
`dividedExp (i X) + dividedExp (-i X) = 2 * sincSeries`. -/
theorem two_mul_sincSeries_eq_rescale_dividedExp_add {i : R} (hi : i ^ 2 = -1) :
    rescale i (dividedExp R) + rescale (-i) (dividedExp R) = 2 * sincSeries R := by
  ext n
  rw [map_add, coeff_rescale, coeff_rescale, coeff_dividedExp, coeff_ofNat_mul, coeff_sincSeries]
  by_cases hn : Even n
  · rcases hn with ⟨k, rfl⟩
    have heven : Even (k + k) := ⟨k, rfl⟩
    have hpow : i ^ (k + k) = (-1 : R) ^ k := by
      rw [← two_mul, pow_mul, hi]
    have hneg : (-i) ^ (k + k) = (-1 : R) ^ k := by
      rw [← two_mul, pow_mul, neg_sq, hi]
    have hdiv : (k + k) / 2 = k := by omega
    have hcast : (-1 : R) ^ k = algebraMap ℚ R ((-1 : ℚ) ^ k) := by simp
    have h2 : (2 : R) = algebraMap ℚ R ((2 : ℕ) : ℚ) := by
      rw [map_natCast, Nat.cast_ofNat]
    rw [ite_eq_left heven, hpow, hneg, hdiv, ← two_mul, hcast, h2, ← map_mul, ← map_mul,
      ← map_mul]
    congr 1
    push_cast
    ring
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [hodd.neg_pow, neg_mul, add_neg_cancel, ite_eq_right hn, mul_zero]

variable (R) in
/-- The formal tangent power series `tan(X) = sin(X) * (cos(X))⁻¹` in `R⟦X⟧`. -/
noncomputable def tanSeries : R⟦X⟧ :=
  sin R * Ring.inverse (cos R)

/-- Definitional expansion of `PowerSeries.tanSeries`. -/
theorem tanSeries_def : tanSeries R = sin R * Ring.inverse (cos R) :=
  rfl

/-- The constant coefficient of `PowerSeries.tanSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_tanSeries : constantCoeff (tanSeries R) = 0 := by
  rw [tanSeries_def, map_mul, constantCoeff_sin, zero_mul]

/-- Change of coefficients preserves `PowerSeries.tanSeries`. -/
@[simp]
theorem map_tanSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (tanSeries R) = tanSeries S := by
  rw [tanSeries_def, tanSeries_def, map_mul, map_sin,
    (isUnit_cos (R := R)).map_ringInverse (map f), map_cos]

variable (R) in
/-- Fundamental tangent identity: `cos R * tanSeries R = sin R`. -/
theorem cos_mul_tanSeries : cos R * tanSeries R = sin R := by
  rw [tanSeries_def, mul_left_comm, Ring.mul_inverse_cancel _ isUnit_cos, mul_one]

/-- Rescaled tangent identity: `rescale z (cos R) * rescale z (tanSeries R) = rescale z (sin R)`. -/
theorem rescale_cos_mul_rescale_tanSeries (z : R) :
    rescale z (cos R) * rescale z (tanSeries R) = rescale z (sin R) := by
  rw [← map_mul, cos_mul_tanSeries]

/-- Operational differential relation for rescaled cosine:
`X * d⁄dX (rescale z (cos R)) = -(C z * X * rescale z (tanSeries R)) * rescale z (cos R)`. -/
theorem X_mul_derivative_rescale_cos (z : R) :
    X * d⁄dX (rescale z (cos R)) = -(C z * X * rescale z (tanSeries R)) * rescale z (cos R) := by
  rw [derivative_rescale_cos, ← rescale_cos_mul_rescale_tanSeries z]
  ring

variable (R) in
/-- The regularized cotangent multiplier `z X cot(z X) = cos(z X) / sinc(z X)` in `R⟦X⟧`,
which has constant coefficient `1` for every `z : R` (including `z = 0`). -/
noncomputable def zCotMulSeries (z : R) : R⟦X⟧ :=
  rescale z (cos R) * Ring.inverse (rescale z (sincSeries R))

/-- Definitional expansion of `PowerSeries.zCotMulSeries`. -/
theorem zCotMulSeries_def (z : R) :
    zCotMulSeries R z = rescale z (cos R) * Ring.inverse (rescale z (sincSeries R)) :=
  rfl

/-- `PowerSeries.zCotMulSeries R z` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_zCotMulSeries (z : R) : constantCoeff (zCotMulSeries R z) = 1 := by
  have hu : IsUnit (rescale z (sincSeries R)) := isUnit_sincSeries.map (rescale z)
  have hinv : constantCoeff (Ring.inverse (rescale z (sincSeries R))) = 1 := by
    have hmul := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
    rwa [map_mul, map_one, constantCoeff_rescale_eq, constantCoeff_sincSeries, one_mul] at hmul
  rw [zCotMulSeries_def, map_mul, constantCoeff_rescale_eq, constantCoeff_cos, hinv, mul_one]

/-- `PowerSeries.zCotMulSeries R z` is a unit in `R⟦X⟧`. -/
theorem isUnit_zCotMulSeries (z : R) : IsUnit (zCotMulSeries R z) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- Change of coefficients preserves `PowerSeries.zCotMulSeries`. -/
@[simp]
theorem map_zCotMulSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (z : R) :
    map f (zCotMulSeries R z) = zCotMulSeries S (f z) := by
  have hu : IsUnit (rescale z (sincSeries R)) := isUnit_sincSeries.map (rescale z)
  rw [zCotMulSeries_def, zCotMulSeries_def, map_mul, ← rescale_map, map_cos,
    hu.map_ringInverse (map f), ← rescale_map, map_sincSeries]

/-- Rescaled sine-cotangent identity:
`rescale z (sin R) * zCotMulSeries R z = C z * X * rescale z (cos R)`. -/
theorem rescale_sin_mul_zCotMulSeries (z : R) :
    rescale z (sin R) * zCotMulSeries R z = C z * X * rescale z (cos R) := by
  have hu : IsUnit (rescale z (sincSeries R)) := isUnit_sincSeries.map (rescale z)
  rw [zCotMulSeries_def, ← C_mul_X_mul_rescale_sincSeries z]
  calc
    C z * X * rescale z (sincSeries R) *
        (rescale z (cos R) * Ring.inverse (rescale z (sincSeries R)))
      = C z * X * rescale z (cos R) *
          (rescale z (sincSeries R) * Ring.inverse (rescale z (sincSeries R))) := by ring
    _ = C z * X * rescale z (cos R) := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- Operational differential relation for rescaled sine (valid for all `z : R`, including `z = 0`):
`X * d⁄dX (rescale z (sin R)) = zCotMulSeries R z * rescale z (sin R)`. -/
theorem X_mul_derivative_rescale_sin (z : R) :
    X * d⁄dX (rescale z (sin R)) = zCotMulSeries R z * rescale z (sin R) := by
  rw [derivative_rescale_sin, mul_comm (zCotMulSeries R z), rescale_sin_mul_zCotMulSeries]
  ring

end RegularizedTrig

section AnalyticBridges

/-- Analytic `HasSum` bridge for `PowerSeries.exp ℂ`. -/
theorem hasSum_coeff_exp_mul_pow (x : ℂ) :
    HasSum (fun n ↦ coeff n (exp ℂ) * x ^ n) (Complex.exp x) := by
  simpa [coeff_exp, div_eq_inv_mul, mul_comm] using
    (Complex.exp_eq_exp_ℂ.symm ▸ NormedSpace.expSeries_div_hasSum_exp x)

/-- Analytic `HasSum` bridge for `PowerSeries.cos ℂ`. -/
theorem hasSum_coeff_cos_mul_pow (x : ℂ) :
    HasSum (fun n ↦ coeff n (cos ℂ) * x ^ n) (Complex.cos x) := by
  have h := Complex.hasSum_cos x
  refine (Function.Injective.hasSum_iff (f := fun n ↦ coeff n (cos ℂ) * x ^ n)
    (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)) ?_).mp ?_
  · intro n hn
    have hnot : ¬Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by linarith⟩
    simp [hnot]
  · convert h using 1
    ext k
    have heven : Even (2 * k) := even_two_mul k
    simp only [Function.comp_apply, coeff_cos, ite_eq_left heven, Nat.mul_div_right k two_pos,
      eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    ring

/-- Analytic `HasSum` bridge for `PowerSeries.sin ℂ`. -/
theorem hasSum_coeff_sin_mul_pow (x : ℂ) :
    HasSum (fun n ↦ coeff n (sin ℂ) * x ^ n) (Complex.sin x) := by
  have h := Complex.hasSum_sin x
  refine (Function.Injective.hasSum_iff (f := fun n ↦ coeff n (sin ℂ) * x ^ n)
    (g := fun k ↦ 2 * k + 1) (fun a b hab ↦ by dsimp at hab; omega) ?_).mp ?_
  · intro n hn
    have heven : Even n := by
      by_contra hodd
      rw [Nat.even_iff] at hodd
      have h2 : 2 * (n / 2) + 1 = n := by omega
      exact hn ⟨n / 2, h2⟩
    simp [heven]
  · convert h using 1
    ext k
    have hodd : ¬Even (2 * k + 1) := by simp
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [Function.comp_apply, coeff_sin, ite_eq_right hodd, hdiv, eq_ratCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    ring

/-- Analytic `HasSum` bridge for `PowerSeries.exp ℝ`. -/
theorem hasSum_coeff_exp_mul_pow_real (x : ℝ) :
    HasSum (fun n ↦ coeff n (exp ℝ) * x ^ n) (Real.exp x) := by
  rw [← Complex.hasSum_ofReal, Complex.ofReal_exp]
  simpa [coeff_exp] using hasSum_coeff_exp_mul_pow (x : ℂ)

/-- Analytic `HasSum` bridge for `PowerSeries.cos ℝ`. -/
theorem hasSum_coeff_cos_mul_pow_real (x : ℝ) :
    HasSum (fun n ↦ coeff n (cos ℝ) * x ^ n) (Real.cos x) := by
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cos]
  simpa [coeff_cos, apply_ite Complex.ofReal] using hasSum_coeff_cos_mul_pow (x : ℂ)

/-- Analytic `HasSum` bridge for `PowerSeries.sin ℝ`. -/
theorem hasSum_coeff_sin_mul_pow_real (x : ℝ) :
    HasSum (fun n ↦ coeff n (sin ℝ) * x ^ n) (Real.sin x) := by
  rw [← Complex.hasSum_ofReal, Complex.ofReal_sin]
  simpa [coeff_sin, apply_ite Complex.ofReal] using hasSum_coeff_sin_mul_pow (x : ℂ)

end AnalyticBridges

end TrigSeries

section DerivAction

section CommRing

variable {R : Type*} [CommRing R]

private theorem derivAction_sum_range (F : R⟦X⟧) (p : R[X]) {N : ℕ}
    (hN : p.natDegree + 1 ≤ N) :
    (∑ k ∈ Finset.range (p.natDegree + 1), coeff k F • Polynomial.derivative^[k] p) =
      ∑ k ∈ Finset.range N, coeff k F • Polynomial.derivative^[k] p := by
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hlt : p.natDegree < k := by
    rw [Finset.mem_range] at hk
    omega
  rw [Polynomial.iterate_derivative_eq_zero hlt, smul_zero]

/-- The operational action of `R⟦X⟧` on `R[X]`, sending `F = ∑ aₖ tᵏ` to the differential operator
`F(D_x) = ∑ aₖ (d/dx)ᵏ`, as an `R`-algebra homomorphism `R⟦X⟧ →ₐ[R] Module.End R R[X]`. -/
noncomputable def derivAction : R⟦X⟧ →ₐ[R] Module.End R R[X] where
  toFun F :=
    { toFun p := ∑ k ∈ Finset.range (p.natDegree + 1), coeff k F • Polynomial.derivative^[k] p
      map_add' p q := by
        let N := max p.natDegree q.natDegree + 1
        have hpq : (p + q).natDegree + 1 ≤ N :=
          Nat.add_le_add_right (Polynomial.natDegree_add_le p q) 1
        have hp : p.natDegree + 1 ≤ N := Nat.add_le_add_right (le_max_left _ _) 1
        have hq : q.natDegree + 1 ≤ N := Nat.add_le_add_right (le_max_right _ _) 1
        rw [derivAction_sum_range F (p + q) hpq, derivAction_sum_range F p hp,
          derivAction_sum_range F q hq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iterate_map_add, smul_add]
      map_smul' r p := by
        let N := p.natDegree + 1
        have hrp : (r • p).natDegree + 1 ≤ N :=
          Nat.add_le_add_right (Polynomial.natDegree_smul_le r p) 1
        rw [derivAction_sum_range F (r • p) hrp, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.iterate_derivative_smul, smul_comm] }
  map_one' := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ k ∈ Finset.range (p.natDegree + 1),
      coeff k (1 : R⟦X⟧) • Polynomial.derivative^[k] p) = p
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h0
      simp at h0
  map_mul' F G := by
    refine LinearMap.ext fun p ↦ ?_
    let N := p.natDegree + 1
    let gsum := ∑ j ∈ Finset.range N, coeff j G • Polynomial.derivative^[j] p
    have hRHS : (∑ j ∈ Finset.range N, coeff j G •
        (∑ i ∈ Finset.range ((Polynomial.derivative^[j] p).natDegree + 1),
          coeff i F • Polynomial.derivative^[i] (Polynomial.derivative^[j] p))) =
        ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
          (coeff i F * coeff j G) • Polynomial.derivative^[i + j] p := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjdeg : (Polynomial.derivative^[j] p).natDegree + 1 ≤ N := by
        have hle := Polynomial.natDegree_iterate_derivative p j
        omega
      rw [derivAction_sum_range F _ hjdeg, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm (coeff j G), ← Function.iterate_add_apply]
    change (∑ n ∈ Finset.range N, coeff n (F * G) • Polynomial.derivative^[n] p) =
      ∑ k ∈ Finset.range (gsum.natDegree + 1), coeff k F • Polynomial.derivative^[k] gsum
    have hlin : (∑ k ∈ Finset.range (gsum.natDegree + 1),
        coeff k F • Polynomial.derivative^[k] gsum) =
        ∑ j ∈ Finset.range N, coeff j G •
          (∑ i ∈ Finset.range ((Polynomial.derivative^[j] p).natDegree + 1),
            coeff i F • Polynomial.derivative^[i] (Polynomial.derivative^[j] p)) := by
      have hgdeg : gsum.natDegree + 1 ≤ N := by
        refine Nat.add_le_add_right (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_) 1
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        have hle := Polynomial.natDegree_iterate_derivative p j
        omega
      rw [derivAction_sum_range F gsum hgdeg]
      have hterm : ∀ i ∈ Finset.range N, coeff i F • Polynomial.derivative^[i] gsum =
          ∑ j ∈ Finset.range N, coeff j G •
            (coeff i F • Polynomial.derivative^[i] (Polynomial.derivative^[j] p)) := by
        intro i _
        simp only [gsum, Polynomial.iterate_derivative_sum, Polynomial.iterate_derivative_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjdeg : (Polynomial.derivative^[j] p).natDegree + 1 ≤ N := by
        have hle := Polynomial.natDegree_iterate_derivative p j
        omega
      rw [← Finset.smul_sum, derivAction_sum_range F _ hjdeg]
    rw [hlin, hRHS, ← Finset.sum_product']
    have hLHS : (∑ n ∈ Finset.range N, coeff n (F * G) • Polynomial.derivative^[n] p) =
        ∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n,
          (coeff ij.1 F * coeff ij.2 G) • Polynomial.derivative^[ij.1 + ij.2] p := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [coeff_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal.mp hij]
    rw [hLHS]
    symm
    let S := (Finset.range N ×ˢ Finset.range N).filter (fun x ↦ x.2 + x.1 < N)
    have hfilt : (∑ x ∈ Finset.range N ×ˢ Finset.range N,
        (coeff x.2 F * coeff x.1 G) • Polynomial.derivative^[x.2 + x.1] p) =
        ∑ x ∈ S, (coeff x.2 F * coeff x.1 G) • Polynomial.derivative^[x.2 + x.1] p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and, not_lt] at hx
      have hdeg : p.natDegree < x.2 + x.1 := by omega
      rw [Polynomial.iterate_derivative_eq_zero hdeg, smul_zero]
    rw [hfilt]
    symm
    rw [← Finset.sum_sigma (Finset.range N) Finset.antidiagonal
      (fun x ↦ (coeff x.2.1 F * coeff x.2.2 G) • Polynomial.derivative^[x.2.1 + x.2.2] p)]
    refine Finset.sum_bij (fun x _ ↦ (x.2.2, x.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨n, ⟨i, j⟩⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hmem
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨n₁, ⟨i₁, j₁⟩⟩ h₁ ⟨n₂, ⟨i₂, j₂⟩⟩ h₂ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h₁ h₂
      have hi : i₁ = i₂ := congrArg Prod.snd h
      have hj : j₁ = j₂ := congrArg Prod.fst h
      have hn : n₁ = n₂ := by rw [← h₁.2, ← h₂.2, hi, hj]
      subst hn; subst hi; subst hj; rfl
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      exact ⟨⟨x.2 + x.1, (x.2, x.1)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hx.2, Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩
    · rintro ⟨n, ⟨i, j⟩⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmem
      simp [hmem.2]
  map_zero' := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ k ∈ Finset.range (p.natDegree + 1),
      coeff k (0 : R⟦X⟧) • Polynomial.derivative^[k] p) = 0
    simp
  map_add' F G := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ k ∈ Finset.range (p.natDegree + 1),
        coeff k (F + G) • Polynomial.derivative^[k] p) =
      (∑ k ∈ Finset.range (p.natDegree + 1), coeff k F • Polynomial.derivative^[k] p) +
        (∑ k ∈ Finset.range (p.natDegree + 1), coeff k G • Polynomial.derivative^[k] p)
    simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    refine LinearMap.ext fun p ↦ ?_
    change (∑ k ∈ Finset.range (p.natDegree + 1),
        coeff k (algebraMap R R⟦X⟧ r) • Polynomial.derivative^[k] p) =
      (algebraMap R (Module.End R R[X]) r) p
    rw [algebraMap_eq, Finset.sum_eq_single 0]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro k _ hk
      simp [coeff_C, hk]
    · intro h0
      simp at h0

/-- Function-level definitional expansion of `PowerSeries.derivAction`. -/
theorem derivAction_def (F : R⟦X⟧) :
    ⇑(derivAction F) = fun p : R[X] ↦
      ∑ k ∈ Finset.range (p.natDegree + 1), coeff k F • Polynomial.derivative^[k] p :=
  rfl

/-- Applied definitional expansion of `PowerSeries.derivAction`. -/
theorem derivAction_apply (F : R⟦X⟧) (p : R[X]) :
    derivAction F p =
      ∑ k ∈ Finset.range (p.natDegree + 1), coeff k F • Polynomial.derivative^[k] p :=
  rfl

/-- Truncated sum formula for `PowerSeries.derivAction` over any range `N ≥ p.natDegree + 1`. -/
theorem derivAction_eq_sum_range (F : R⟦X⟧) (p : R[X]) {N : ℕ} (hN : p.natDegree + 1 ≤ N) :
    derivAction F p = ∑ k ∈ Finset.range N, coeff k F • Polynomial.derivative^[k] p :=
  (derivAction_apply F p).trans (derivAction_sum_range F p hN)

/-- `derivAction 1` acts as the identity on polynomials. -/
theorem derivAction_one (p : R[X]) : derivAction (1 : R⟦X⟧) p = p := by
  simp

/-- `derivAction (C a)` acts as scalar multiplication by `a` on polynomials. -/
@[simp]
theorem derivAction_C (a : R) (p : R[X]) : derivAction (C a) p = a • p := by
  rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]

/-- `derivAction X` acts as formal differentiation `Polynomial.derivative` on polynomials. -/
@[simp]
theorem derivAction_X (p : R[X]) : derivAction (X : R⟦X⟧) p = Polynomial.derivative p := by
  rw [derivAction_eq_sum_range X p (N := max (p.natDegree + 1) 2) (le_max_left _ _)]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    simp [coeff_X, hk]
  · intro h1
    simp [Finset.mem_range] at h1

/-- Multiplicativity of `PowerSeries.derivAction` as operator composition. -/
theorem derivAction_mul (F G : R⟦X⟧) (p : R[X]) :
    derivAction (F * G) p = derivAction F (derivAction G p) := by
  rw [map_mul, mul_apply_eq_comp]

/-- Power compatibility of `PowerSeries.derivAction` as operator iteration. -/
theorem derivAction_pow (F : R⟦X⟧) (n : ℕ) (p : R[X]) :
    derivAction (F ^ n) p = (derivAction F)^[n] p := by
  rw [map_pow, pow_apply_eq_iterate]

/-- `derivAction F` commutes with `Polynomial.derivative`. -/
theorem derivAction_derivative (F : R⟦X⟧) (p : R[X]) :
    Polynomial.derivative (derivAction F p) = derivAction F (Polynomial.derivative p) := by
  rw [← derivAction_X (derivAction F p), ← derivAction_X p, ← derivAction_mul,
    ← derivAction_mul, mul_comm]

/-- Pincherle / Heisenberg commutator identity:
`derivAction F (X * p) = X * derivAction F p + derivAction (d⁄dX F) p`. -/
theorem derivAction_X_mul (F : R⟦X⟧) (p : R[X]) :
    derivAction F (Polynomial.X * p) = Polynomial.X * derivAction F p + derivAction (d⁄dX F) p := by
  have hXdeg : (Polynomial.X * p).natDegree ≤ p.natDegree + 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hx := Polynomial.natDegree_X_le (R := R)
    omega
  have hdeg : (Polynomial.X * p).natDegree + 1 ≤ p.natDegree + 2 := Nat.add_le_add_right hXdeg 1
  rw [derivAction_eq_sum_range F (Polynomial.X * p) hdeg]
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 2),
      coeff k F • Polynomial.derivative^[k] (Polynomial.X * p) =
        Polynomial.X * (coeff k F • Polynomial.derivative^[k] p) +
          coeff k F • (k • Polynomial.derivative^[k - 1] p) := by
    intro k _
    rw [mul_comm Polynomial.X p, Polynomial.iterate_derivative_mul_X, smul_add,
      mul_comm _ Polynomial.X, mul_smul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← derivAction_eq_sum_range F p (Nat.le_succ _), Finset.sum_range_succ', zero_smul, smul_zero,
    add_zero]
  congr 1
  rw [derivAction_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul R (m + 1), smul_smul, coeff_derivative,
    mul_comm, Nat.cast_add_one, mul_comm ((m : R) + 1)]

/-- Coefficient change compatibility for `PowerSeries.derivAction`. -/
theorem derivAction_map {S : Type*} [CommRing S] (f : R →+* S) (F : R⟦X⟧) (p : R[X]) :
    (derivAction F p).map f = derivAction (PowerSeries.map f F) (p.map f) := by
  have hdeg : (p.map f).natDegree + 1 ≤ p.natDegree + 1 :=
    Nat.add_le_add_right Polynomial.natDegree_map_le 1
  rw [derivAction_apply, derivAction_eq_sum_range _ (p.map f) hdeg, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.iterate_derivative_map, ← coeff_map, Polynomial.smul_eq_C_mul]

/-- Master operational monomiality theorem: whenever `constantCoeff F` is a unit,
`(X + F'/F) (F(D_x) X^n) = F(D_x) X^{n+1}`. -/
theorem derivAction_mulOp_X_pow {F : R⟦X⟧} (hF : IsUnit (constantCoeff F)) (n : ℕ) :
    Polynomial.X * derivAction F (Polynomial.X ^ n) +
        derivAction (d⁄dX F * Ring.inverse F) (derivAction F (Polynomial.X ^ n)) =
      derivAction F (Polynomial.X ^ (n + 1)) := by
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr hF
  rw [← derivAction_mul, mul_assoc, Ring.inverse_mul_cancel F hu, mul_one, ← derivAction_X_mul,
    pow_succ']

/-- Master operational differential equation theorem (requiring no invertibility of `F`):
whenever `X * d⁄dX F = Q * F`, every `F(D_x) X^n` satisfies
`(X D_x + Q(D_x) - n)(F(D_x) X^n) = 0`. -/
theorem derivAction_diffEq_X_pow {F Q : R⟦X⟧} (hQ : X * d⁄dX F = Q * F) (n : ℕ) :
    Polynomial.X * Polynomial.derivative (derivAction F (Polynomial.X ^ n)) +
        derivAction Q (derivAction F (Polynomial.X ^ n)) -
        (n : R) • derivAction F (Polynomial.X ^ n) = 0 := by
  have hQterm : derivAction Q (derivAction F (Polynomial.X ^ n)) =
      derivAction (d⁄dX F) (Polynomial.derivative (Polynomial.X ^ n)) := by
    rw [← derivAction_mul, ← hQ, mul_comm X, derivAction_mul, derivAction_X]
  have hXderiv : Polynomial.X * Polynomial.derivative (Polynomial.X ^ n : R[X]) =
      (n : R) • (Polynomial.X ^ n : R[X]) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_X_pow_succ, ← Polynomial.smul_eq_C_mul, mul_smul_comm,
        ← pow_succ', Nat.cast_add_one]
  rw [derivAction_derivative, hQterm, ← derivAction_X_mul, hXderiv, map_smul, sub_self]

end CommRing

section QAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Explicit expansion of `derivAction F (X ^ n)`. -/
theorem derivAction_X_pow (F : R⟦X⟧) (n : ℕ) :
    derivAction F (Polynomial.X ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) * coeff k F)) • Polynomial.X ^ (n - k) := by
  have hdeg : (Polynomial.X ^ n : R[X]).natDegree + 1 ≤ n + 1 :=
    Nat.add_le_add_right (Polynomial.natDegree_X_pow_le n) 1
  rw [derivAction_eq_sum_range F (Polynomial.X ^ n) hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_smul, smul_smul,
    Nat.descFactorial_eq_factorial_mul_choose]
  congr 1
  rw [Nat.cast_mul, ← map_natCast (algebraMap ℚ R) (k !)]
  ring

/-- Evaluation formula connecting `derivAction F (X ^ n)` at `x` to the `n`-th coefficient of
`e^{x t} F(t)`. -/
theorem eval_derivAction_X_pow (F : R⟦X⟧) (n : ℕ) (x : R) :
    (derivAction F (Polynomial.X ^ n)).eval x =
      algebraMap ℚ R (n ! : ℚ) * coeff n (rescale x (exp R) * F) := by
  rw [derivAction_X_pow, Polynomial.eval_finsetSum, mul_comm (rescale x (exp R)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    coeff_rescale, coeff_exp]
  have hchoose : ((n.choose k : ℚ) * (k ! : ℚ)) * ((n - k)! : ℚ) = (n ! : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hk_le)
    push_cast at h
    exact h
  have hfact : algebraMap ℚ R (n ! : ℚ) * algebraMap ℚ R (1 / ((n - k)! : ℚ)) =
      (n.choose k : R) * algebraMap ℚ R (k ! : ℚ) := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 1
    have hne : ((n - k)! : ℚ) ≠ 0 := by positivity
    rw [mul_one_div, div_eq_iff hne, hchoose]
  calc
    (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) * coeff k F) * x ^ (n - k)
      = ((n.choose k : R) * algebraMap ℚ R (k ! : ℚ)) * coeff k F * x ^ (n - k) := by ring
    _ = algebraMap ℚ R (n ! : ℚ) * algebraMap ℚ R (1 / ((n - k)! : ℚ)) * coeff k F *
          x ^ (n - k) := by rw [hfact]
    _ = algebraMap ℚ R (n ! : ℚ) *
          (coeff k F * (x ^ (n - k) * algebraMap ℚ R (1 / ((n - k)! : ℚ)))) := by ring

end QAlgebra

end DerivAction

end PowerSeries

namespace ApostolBernoulli

section PowerTrig

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The cosine power-trigonometric polynomial `C_n(X, y)` as an element of `R[X]`, defined
operationally by `cos (y D_x) (X ^ n)`. -/
noncomputable def cosTrigPoly (n : ℕ) (y : R) : R[X] :=
  PowerSeries.derivAction (PowerSeries.rescale y (PowerSeries.cos R)) (Polynomial.X ^ n)

/-- The sine power-trigonometric polynomial `S_n(X, y)` as an element of `R[X]`, defined
operationally by `sin (y D_x) (X ^ n)`. -/
noncomputable def sinTrigPoly (n : ℕ) (y : R) : R[X] :=
  PowerSeries.derivAction (PowerSeries.rescale y (PowerSeries.sin R)) (Polynomial.X ^ n)

/-- The two-variable cosine power-trigonometric polynomial value `C_n(x, y)`. -/
noncomputable def cosPowerTrig (n : ℕ) (x y : R) : R :=
  (cosTrigPoly n y).eval x

/-- The two-variable sine power-trigonometric polynomial value `S_n(x, y)`. -/
noncomputable def sinPowerTrig (n : ℕ) (x y : R) : R :=
  (sinTrigPoly n y).eval x

/-- Definitional expansion of `ApostolBernoulli.cosTrigPoly`. -/
theorem cosTrigPoly_def (n : ℕ) (y : R) :
    cosTrigPoly n y =
      PowerSeries.derivAction (PowerSeries.rescale y (PowerSeries.cos R)) (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.sinTrigPoly`. -/
theorem sinTrigPoly_def (n : ℕ) (y : R) :
    sinTrigPoly n y =
      PowerSeries.derivAction (PowerSeries.rescale y (PowerSeries.sin R)) (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.cosPowerTrig`. -/
theorem cosPowerTrig_def (n : ℕ) (x y : R) :
    cosPowerTrig n x y = (cosTrigPoly n y).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.sinPowerTrig`. -/
theorem sinPowerTrig_def (n : ℕ) (x y : R) :
    sinPowerTrig n x y = (sinTrigPoly n y).eval x :=
  rfl

@[simp]
theorem cosTrigPoly_zero (y : R) : cosTrigPoly 0 y = 1 := by
  simp [cosTrigPoly_def, PowerSeries.derivAction_apply]

@[simp]
theorem cosTrigPoly_one (y : R) : cosTrigPoly 1 y = Polynomial.X := by
  have hdeg : (Polynomial.X : R[X]).natDegree + 1 ≤ 2 :=
    Nat.add_le_add_right Polynomial.natDegree_X_le 1
  rw [cosTrigPoly_def, pow_one, PowerSeries.derivAction_eq_sum_range _ _ hdeg]
  simp [Finset.sum_range_succ, PowerSeries.coeff_cos]

@[simp]
theorem sinTrigPoly_zero (y : R) : sinTrigPoly 0 y = 0 := by
  simp [sinTrigPoly_def, PowerSeries.derivAction_apply]

@[simp]
theorem sinTrigPoly_one (y : R) : sinTrigPoly 1 y = Polynomial.C y := by
  have hdeg : (Polynomial.X : R[X]).natDegree + 1 ≤ 2 :=
    Nat.add_le_add_right Polynomial.natDegree_X_le 1
  rw [sinTrigPoly_def, pow_one, PowerSeries.derivAction_eq_sum_range _ _ hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [PowerSeries.coeff_rescale, pow_zero, PowerSeries.coeff_sin, Even.zero, ↓reduceIte,
    mul_zero, Function.iterate_zero, id_eq, zero_smul, pow_one, Nat.not_even_one, Nat.reduceDiv,
    Nat.factorial_one, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, map_one,
    mul_one, Function.iterate_one, Polynomial.derivative_X, zero_add, Polynomial.smul_eq_C_mul]

@[simp]
theorem cosPowerTrig_zero (x y : R) : cosPowerTrig 0 x y = 1 := by
  simp [cosPowerTrig_def]

@[simp]
theorem cosPowerTrig_one (x y : R) : cosPowerTrig 1 x y = x := by
  simp [cosPowerTrig_def]

@[simp]
theorem sinPowerTrig_zero (x y : R) : sinPowerTrig 0 x y = 0 := by
  simp [sinPowerTrig_def]

@[simp]
theorem sinPowerTrig_one (x y : R) : sinPowerTrig 1 x y = y := by
  simp [sinPowerTrig_def]

/-- Change of coefficients preserves `ApostolBernoulli.cosTrigPoly`. -/
@[simp]
theorem map_cosTrigPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) (y : R) :
    (cosTrigPoly n y).map f = cosTrigPoly n (f y) := by
  rw [cosTrigPoly_def, PowerSeries.derivAction_map, ← PowerSeries.rescale_map,
    PowerSeries.map_cos, Polynomial.map_pow, Polynomial.map_X, cosTrigPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.sinTrigPoly`. -/
@[simp]
theorem map_sinTrigPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) (y : R) :
    (sinTrigPoly n y).map f = sinTrigPoly n (f y) := by
  rw [sinTrigPoly_def, PowerSeries.derivAction_map, ← PowerSeries.rescale_map,
    PowerSeries.map_sin, Polynomial.map_pow, Polynomial.map_X, sinTrigPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.cosPowerTrig`. -/
theorem map_cosPowerTrig {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ)
    (x y : R) :
    f (cosPowerTrig n x y) = cosPowerTrig n (f x) (f y) := by
  rw [cosPowerTrig_def, cosPowerTrig_def, ← map_cosTrigPoly f, Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.sinPowerTrig`. -/
theorem map_sinPowerTrig {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ)
    (x y : R) :
    f (sinPowerTrig n x y) = sinPowerTrig n (f x) (f y) := by
  rw [sinPowerTrig_def, sinPowerTrig_def, ← map_sinTrigPoly f, Polynomial.eval_map_apply]

/-- Closed-form floor sum for `C_n(x, y)` (equation (1.5)):
`C_n(x, y) = ∑_{r=0}^{⌊n/2⌋} (-1)^r * binom(n, 2r) * x^{n-2r} * y^{2r}`. -/
theorem cosPowerTrig_eq_sum (n : ℕ) (x y : R) :
    cosPowerTrig n x y =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ r * (n.choose (2 * r) : R) * x ^ (n - 2 * r) * y ^ (2 * r) := by
  rw [cosPowerTrig_def, cosTrigPoly_def, PowerSeries.derivAction_X_pow, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_cos]
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
        (y ^ k * if Even k then algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)) else 0)) *
        x ^ (n - k)) =
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (-1 : R) ^ (k / 2) * (n.choose k : R) * x ^ (n - k) * y ^ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Even k
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hfac : algebraMap ℚ R (k ! : ℚ) * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)) =
          (-1 : R) ^ (k / 2) := by
        rw [← map_mul, mul_div_cancel₀ _ (by positivity), map_pow, map_neg, map_one]
      calc
        (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
            (y ^ k * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)))) * x ^ (n - k)
          = (algebraMap ℚ R (k ! : ℚ) * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ))) *
              (n.choose k : R) * x ^ (n - k) * y ^ k := by ring
        _ = (-1 : R) ^ (k / 2) * (n.choose k : R) * x ^ (n - k) * y ^ k := by rw [hfac]
    · simp [hk]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hr
    exact ⟨by omega, even_two_mul r⟩
  · intro r₁ _ r₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / 2, Finset.mem_range.mpr (by omega), ?_⟩
    rcases hk.2 with ⟨m, rfl⟩
    omega
  · intro r _
    rw [Nat.mul_div_right r two_pos]

/-- Closed-form floor sum for `S_n(x, y)` (equation (1.6)):
`S_n(x, y) = ∑_{r=0}^{⌊(n-1)/2⌋} (-1)^r * binom(n, 2r+1) * x^{n-(2r+1)} * y^{2r+1}`. -/
theorem sinPowerTrig_eq_sum (n : ℕ) (x y : R) :
    sinPowerTrig n x y =
      ∑ r ∈ Finset.range ((n + 1) / 2),
        (-1 : R) ^ r * (n.choose (2 * r + 1) : R) * x ^ (n - (2 * r + 1)) * y ^ (2 * r + 1) := by
  rw [sinPowerTrig_def, sinTrigPoly_def, PowerSeries.derivAction_X_pow, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_sin]
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
        (y ^ k * if Even k then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)))) *
        x ^ (n - k)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ ¬Even k),
        (-1 : R) ^ (k / 2) * (n.choose k : R) * x ^ (n - k) * y ^ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Even k
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_left hk]
      have hfac : algebraMap ℚ R (k ! : ℚ) * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)) =
          (-1 : R) ^ (k / 2) := by
        rw [← map_mul, mul_div_cancel₀ _ (by positivity), map_pow, map_neg, map_one]
      calc
        (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
            (y ^ k * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ)))) * x ^ (n - k)
          = (algebraMap ℚ R (k ! : ℚ) * algebraMap ℚ R ((-1 : ℚ) ^ (k / 2) / (k ! : ℚ))) *
              (n.choose k : R) * x ^ (n - k) * y ^ k := by ring
        _ = (-1 : R) ^ (k / 2) * (n.choose k : R) * x ^ (n - k) * y ^ k := by rw [hfac]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun r _ ↦ 2 * r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hr
    exact ⟨by omega, by simp⟩
  · intro r₁ _ r₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Nat.even_iff] at hk
    refine ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    rw [show (2 * r + 1) / 2 = r by omega]

/-- Formal exponential generating function identity for `C_n(x, y)` (equation (1.5)). -/
theorem egf_cosPowerTrig (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * cosPowerTrig n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * PowerSeries.rescale y (PowerSeries.cos R) := by
  ext n
  rw [PowerSeries.coeff_mk, cosPowerTrig_def, cosTrigPoly_def, PowerSeries.eval_derivAction_X_pow,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Formal exponential generating function identity for `S_n(x, y)` (equation (1.6)). -/
theorem egf_sinPowerTrig (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * sinPowerTrig n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * PowerSeries.rescale y (PowerSeries.sin R) := by
  ext n
  rw [PowerSeries.coeff_mk, sinPowerTrig_def, sinTrigPoly_def, PowerSeries.eval_derivAction_X_pow,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Complex binomial decomposition for power-trigonometric polynomials over any commutative
`ℚ`-algebra with `i ^ 2 = -1`: `(x + i * y) ^ n = C_n(x, y) + i * S_n(x, y)`. -/
theorem add_mul_pow_eq_cosPowerTrig_add_mul_sinPowerTrig {i : R} (hi : i ^ 2 = -1)
    (n : ℕ) (x y : R) :
    (x + i * y) ^ n = cosPowerTrig n x y + i * sinPowerTrig n x y := by
  have heul := congrArg (PowerSeries.coeff n) (PowerSeries.rescale_add_mul_exp hi x y)
  rw [mul_add, ← mul_assoc, mul_comm _ (PowerSeries.C i), mul_assoc, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at heul
  have hmul := congrArg (algebraMap ℚ R (n ! : ℚ) * ·) heul
  have hLHS : algebraMap ℚ R (n ! : ℚ) *
      ((x + i * y) ^ n * algebraMap ℚ R (1 / (n ! : ℚ))) = (x + i * y) ^ n := by
    rw [mul_left_comm, ← map_mul, mul_one_div_cancel (by positivity), map_one, mul_one]
  rw [hLHS, mul_add, mul_left_comm (algebraMap ℚ R (n ! : ℚ)) i,
    ← PowerSeries.eval_derivAction_X_pow, ← PowerSeries.eval_derivAction_X_pow] at hmul
  exact hmul

/-- Specialization to `ℂ`: `(x + y * Complex.I) ^ n = C_n(x, y) + Complex.I * S_n(x, y)`. -/
theorem complex_add_mul_I_pow (n : ℕ) (x y : ℂ) :
    (x + y * Complex.I) ^ n = cosPowerTrig n x y + Complex.I * sinPowerTrig n x y := by
  rw [mul_comm y Complex.I]
  exact add_mul_pow_eq_cosPowerTrig_add_mul_sinPowerTrig Complex.I_sq n x y

private theorem summable_norm_coeff_exp_mul_pow (a : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.exp ℂ) * a ^ n‖ := by
  simpa [PowerSeries.coeff_exp, norm_div, norm_pow, div_eq_inv_mul] using
    Real.summable_pow_div_factorial ‖a‖

private theorem summable_norm_coeff_cos_mul_pow (a : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.cos ℂ) * a ^ n‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖a‖)
  rw [PowerSeries.coeff_cos]
  split_ifs
  · simp [norm_pow, div_eq_inv_mul, mul_comm]
  · simp [div_nonneg (pow_nonneg (norm_nonneg a) n) (Nat.cast_nonneg _)]

private theorem summable_norm_coeff_sin_mul_pow (a : ℂ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (PowerSeries.sin ℂ) * a ^ n‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial ‖a‖)
  rw [PowerSeries.coeff_sin]
  split_ifs
  · simp [div_nonneg (pow_nonneg (norm_nonneg a) n) (Nat.cast_nonneg _)]
  · simp [norm_pow, div_eq_inv_mul, mul_comm]

private theorem hasSum_rescale_exp_mul_series {G : PowerSeries ℂ} {val : ℂ}
    (x y t : ℂ)
    (hG : HasSum (fun n ↦ PowerSeries.coeff n G * (y * t) ^ n) val)
    (hGnorm : Summable fun n ↦ ‖PowerSeries.coeff n G * (y * t) ^ n‖) :
    HasSum
      (fun n ↦
        PowerSeries.coeff n (PowerSeries.rescale x (PowerSeries.exp ℂ) * PowerSeries.rescale y G) *
          t ^ n)
      (Complex.exp (x * t) * val) := by
  have hexp := PowerSeries.hasSum_coeff_exp_mul_pow (x * t)
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_coeff_exp_mul_pow (x * t)) hGnorm
  rw [hexp.tsum_eq, hG.tsum_eq] at hprod
  convert hprod using 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, mul_pow, mul_pow, ← hpow]
  ring

/-- Analytic `HasSum` identity for `C_n(x, y)` over `ℂ` (equation (1.5)):
`∑' n, C_n(x, y) * t^n / n! = Complex.exp (x * t) * Complex.cos (y * t)`. -/
theorem hasSum_cosPowerTrig (x y t : ℂ) :
    HasSum (fun n ↦ cosPowerTrig n x y * t ^ n / (n ! : ℂ))
      (Complex.exp (x * t) * Complex.cos (y * t)) := by
  have h := hasSum_rescale_exp_mul_series x y t
    (PowerSeries.hasSum_coeff_cos_mul_pow (y * t)) (summable_norm_coeff_cos_mul_pow (y * t))
  convert h using 1
  ext n
  rw [← egf_cosPowerTrig x y, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  ring

/-- Analytic `HasSum` identity for `S_n(x, y)` over `ℂ` (equation (1.6)):
`∑' n, S_n(x, y) * t^n / n! = Complex.exp (x * t) * Complex.sin (y * t)`. -/
theorem hasSum_sinPowerTrig (x y t : ℂ) :
    HasSum (fun n ↦ sinPowerTrig n x y * t ^ n / (n ! : ℂ))
      (Complex.exp (x * t) * Complex.sin (y * t)) := by
  have h := hasSum_rescale_exp_mul_series x y t
    (PowerSeries.hasSum_coeff_sin_mul_pow (y * t)) (summable_norm_coeff_sin_mul_pow (y * t))
  convert h using 1
  ext n
  rw [← egf_sinPowerTrig x y, PowerSeries.coeff_mk, eq_ratCast]
  push_cast
  ring

/-- Analytic `HasSum` identity for `C_n(x, y)` over `ℝ` (equation (1.5)). -/
theorem hasSum_cosPowerTrig_real (x y t : ℝ) :
    HasSum (fun n ↦ cosPowerTrig n x y * t ^ n / (n ! : ℝ))
      (Real.exp (x * t) * Real.cos (y * t)) := by
  rw [← Complex.hasSum_ofReal]
  have h := hasSum_cosPowerTrig (x : ℂ) (y : ℂ) (t : ℂ)
  have hmap : ∀ n : ℕ, ((cosPowerTrig n x y : ℝ) : ℂ) = cosPowerTrig n (x : ℂ) (y : ℂ) :=
    fun n ↦ map_cosPowerTrig Complex.ofRealHom n x y
  simpa [hmap, Complex.ofReal_exp, Complex.ofReal_cos] using h

/-- Analytic `HasSum` identity for `S_n(x, y)` over `ℝ` (equation (1.6)). -/
theorem hasSum_sinPowerTrig_real (x y t : ℝ) :
    HasSum (fun n ↦ sinPowerTrig n x y * t ^ n / (n ! : ℝ))
      (Real.exp (x * t) * Real.sin (y * t)) := by
  rw [← Complex.hasSum_ofReal]
  have h := hasSum_sinPowerTrig (x : ℂ) (y : ℂ) (t : ℂ)
  have hmap : ∀ n : ℕ, ((sinPowerTrig n x y : ℝ) : ℂ) = sinPowerTrig n (x : ℂ) (y : ℂ) :=
    fun n ↦ map_sinPowerTrig Complex.ofRealHom n x y
  simpa [hmap, Complex.ofReal_exp, Complex.ofReal_sin] using h

end PowerTrig

section KhanRaza

/-- The Khan--Raza derivative operator `\hat{P}_T = D_x` on `R[X]`. -/
noncomputable def khanRazaDerivOp (R : Type*) [CommRing R] : R[X] →ₗ[R] R[X] :=
  Polynomial.derivative

variable {R : Type*} [CommRing R]

/-- Definitional expansion of `ApostolBernoulli.khanRazaDerivOp`. -/
theorem khanRazaDerivOp_def : khanRazaDerivOp R = Polynomial.derivative :=
  rfl

/-- The Khan--Raza operational polynomial `U(D_x) X^n` associated to a formal series `U : R⟦X⟧`. -/
noncomputable def khanRazaPoly (U : R⟦X⟧) (n : ℕ) : R[X] :=
  PowerSeries.derivAction U (Polynomial.X ^ n)

/-- The Khan--Raza 2-variable general polynomial
`T_n(x, y) = (U(y, D_x) x^n)` (equation (1.9)). -/
noncomputable def khanRaza (U : R → R⟦X⟧) (n : ℕ) (x y : R) : R :=
  (khanRazaPoly (U y) n).eval x

/-- The Khan--Raza multiplicative operator
`\hat{M}_T = X + U'(D_x) / U(D_x)` (equation (1.11)). -/
noncomputable def khanRazaMulOp (U : R⟦X⟧) : R[X] →ₗ[R] R[X] :=
  LinearMap.mulLeft R Polynomial.X + PowerSeries.derivAction (d⁄dX U * Ring.inverse U)

/-- Definitional expansion of `ApostolBernoulli.khanRazaPoly`. -/
theorem khanRazaPoly_def (U : R⟦X⟧) (n : ℕ) :
    khanRazaPoly U n = PowerSeries.derivAction U (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.khanRaza`. -/
theorem khanRaza_def (U : R → R⟦X⟧) (n : ℕ) (x y : R) :
    khanRaza U n x y = (khanRazaPoly (U y) n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.khanRazaMulOp`. -/
theorem khanRazaMulOp_def (U : R⟦X⟧) :
    khanRazaMulOp U =
      LinearMap.mulLeft R Polynomial.X + PowerSeries.derivAction (d⁄dX U * Ring.inverse U) :=
  rfl

/-- Degree-zero Khan--Raza polynomial equals the constant polynomial `C (constantCoeff U)`. -/
@[simp]
theorem khanRazaPoly_zero (U : R⟦X⟧) :
    khanRazaPoly U 0 = Polynomial.C (PowerSeries.constantCoeff U) := by
  simp [khanRazaPoly_def, PowerSeries.derivAction_apply, Polynomial.smul_eq_C_mul]

/-- Degree-zero Khan--Raza evaluation equals `constantCoeff (U y)`. -/
@[simp]
theorem khanRaza_zero (U : R → R⟦X⟧) (x y : R) :
    khanRaza U 0 x y = PowerSeries.constantCoeff (U y) := by
  simp [khanRaza_def]

/-- Multiplicative quasi-monomiality for `khanRazaPoly` (equation (1.13)):
if `constantCoeff U` is a unit, then `\hat{M}_T(T_n) = T_{n+1}`. -/
theorem khanRazaMulOp_khanRazaPoly {U : R⟦X⟧} (hU : IsUnit (PowerSeries.constantCoeff U))
    (n : ℕ) :
    khanRazaMulOp U (khanRazaPoly U n) = khanRazaPoly U (n + 1) := by
  rw [khanRazaMulOp_def, LinearMap.add_apply, LinearMap.mulLeft_apply, khanRazaPoly_def,
    PowerSeries.derivAction_mulOp_X_pow hU, ← khanRazaPoly_def]

/-- Derivative quasi-monomiality for `khanRazaPoly` (equation (1.14)):
`\hat{P}_T(T_n) = n • T_{n-1}`. -/
theorem khanRazaDerivOp_khanRazaPoly (U : R⟦X⟧) (n : ℕ) :
    khanRazaDerivOp R (khanRazaPoly U n) = (n : R) • khanRazaPoly U (n - 1) := by
  rw [khanRazaDerivOp_def, khanRazaPoly_def, PowerSeries.derivAction_derivative]
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_X_pow_succ, ← Polynomial.smul_eq_C_mul, map_smul,
      Nat.add_one_sub_one, Nat.cast_add_one, khanRazaPoly_def]

/-- Monomiality differential equation for `khanRazaPoly` (equation (1.15)):
if `constantCoeff U` is a unit, then `\hat{M}_T(\hat{P}_T(T_n)) = n • T_n`. -/
theorem khanRazaMulOp_khanRazaDerivOp_khanRazaPoly {U : R⟦X⟧}
    (hU : IsUnit (PowerSeries.constantCoeff U)) (n : ℕ) :
    khanRazaMulOp U (khanRazaDerivOp R (khanRazaPoly U n)) = (n : R) • khanRazaPoly U n := by
  rw [khanRazaDerivOp_khanRazaPoly]
  cases n with
  | zero => simp
  | succ m =>
    rw [map_smul, Nat.add_one_sub_one, khanRazaMulOp_khanRazaPoly hU m]

/-- Iterated multiplicative action (equation (1.16)): when `constantCoeff U = 1`,
`\hat{M}_T^n(1) = T_n`. -/
theorem iterate_khanRazaMulOp_one {U : R⟦X⟧} (hU : PowerSeries.constantCoeff U = 1) (n : ℕ) :
    (khanRazaMulOp U)^[n] 1 = khanRazaPoly U n := by
  have hu : IsUnit (PowerSeries.constantCoeff U) := hU ▸ isUnit_one
  induction n with
  | zero => simp [hU]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, khanRazaMulOp_khanRazaPoly hu n]

/-- Non-vacuity and normalization witness: whenever `constantCoeff U ≠ 1`, the degree-zero
Khan--Raza polynomial `T_0` is not `1` (explaining why equation (1.9)/(1.16) requires `U_0 = 1`). -/
theorem khanRazaPoly_zero_ne_one_of_constantCoeff_ne_one {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U ≠ 1) :
    khanRazaPoly U 0 ≠ 1 := by
  rw [khanRazaPoly_zero, ← Polynomial.C_1]
  exact fun h ↦ hU (Polynomial.C_injective h)

section QAlgebra

variable [Algebra ℚ R]

/-- Formal exponential generating function for `T_n(x, y)` (equation (1.9)):
`∑_{n ≥ 0} T_n(x, y) t^n / n! = e^{x t} U(y, t)`. -/
theorem khanRaza_coeff_series (U : R → R⟦X⟧) (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * khanRaza U n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * U y := by
  ext n
  rw [PowerSeries.coeff_mk, khanRaza_def, khanRazaPoly_def, PowerSeries.eval_derivAction_X_pow,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Exponential operator generating series (equation (1.16)): when `constantCoeff U = 1`,
applying `exp (\hat{M}_T t)` to `1` and evaluating at `x` gives `e^{x t} U(t)`. -/
theorem khanRazaMulOp_exp_series {U : R⟦X⟧} (hU : PowerSeries.constantCoeff U = 1) (x : R) :
    PowerSeries.map (Polynomial.evalRingHom x)
        (PowerSeries.mk fun n ↦
          (PowerSeries.coeff n (PowerSeries.exp (Module.End R R[X])) *
            (khanRazaMulOp U : Module.End R R[X]) ^ n) 1) =
      PowerSeries.rescale x (PowerSeries.exp R) * U := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, mul_apply_eq_comp,
    pow_apply_eq_iterate, iterate_khanRazaMulOp_one hU n, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ R (Module.End R R[X]), Module.algebraMap_end_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, one_div,
    ← khanRaza_def (fun _ ↦ U) n x 0]
  have hcs := congrArg (PowerSeries.coeff n) (khanRaza_coeff_series (fun _ ↦ U) x 0)
  rw [PowerSeries.coeff_mk] at hcs
  exact hcs

/-- Scalar evaluation form of `khanRazaMulOp_exp_series` (equation (1.16)): when
`constantCoeff U = 1`, `∑_{n ≥ 0} ((\hat{M}_T^[n] 1).eval x) t^n / n! = e^{x t} U(t)`. -/
theorem khanRazaMulOp_exp_series_eval {U : R⟦X⟧} (hU : PowerSeries.constantCoeff U = 1)
    (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * ((khanRazaMulOp U)^[n] 1).eval x) =
      PowerSeries.rescale x (PowerSeries.exp R) * U := by
  ext n
  rw [PowerSeries.coeff_mk, iterate_khanRazaMulOp_one hU n, ← khanRaza_def (fun _ ↦ U) n x 0]
  have hcs := congrArg (PowerSeries.coeff n) (khanRaza_coeff_series (fun _ ↦ U) x 0)
  rwa [PowerSeries.coeff_mk] at hcs

end QAlgebra

end KhanRaza

end ApostolBernoulli

end Papers.arxiv_2110_09411
