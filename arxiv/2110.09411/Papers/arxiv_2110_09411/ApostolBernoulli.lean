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

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2110_09411.OperationalCalculus

/-!
# Parametric Kinds of Generalized Apostol--Bernoulli Polynomials

This module formalizes the formal generating kernel, logarithmic-derivative multiplier,
generalized and parametric Apostol--Bernoulli polynomials, formal exponential generating
functions, operational representations, and derivative quasi-monomiality.

## Main declarations

* `ApostolBernoulli.apostolKernel`, `ApostolBernoulli.apostolLogDerivSeries`: the formal
  Apostol--Bernoulli kernel $t / (\lambda e^t + \mu)$ (extended by $\lambda^{-1} t / (e^t - 1)$
  when $\lambda + \mu = 0$) and its logarithmic derivative multiplier
  $t K'(t) / K(t)$.
* `ApostolBernoulli.apostolBernoulliPoly`, `ApostolBernoulli.apostolBernoulli`,
  `ApostolBernoulli.apostolBernoulliCosPoly`, `ApostolBernoulli.apostolBernoulliSinPoly`,
  `ApostolBernoulli.apostolBernoulliCos`, `ApostolBernoulli.apostolBernoulliSin`:
  generalized Apostol--Bernoulli polynomials and their cosine/sine power-trigonometric
  versions, together with specializations, ring-map compatibility, and formal exponential
  generating functions.
* `ApostolBernoulli.paramApostolBernoulliPoly`, `ApostolBernoulli.paramApostolBernoulli`,
  `ApostolBernoulli.paramApostolBernoulliCosPoly`,
  `ApostolBernoulli.paramApostolBernoulliSinPoly`,
  `ApostolBernoulli.paramApostolBernoulliCos`, `ApostolBernoulli.paramApostolBernoulliSin`:
  Khan--Raza parametric generalized Apostol--Bernoulli polynomials, their operational
  representation via `Polynomial.aeval (khanRazaMulOp U) ... 1`, formal exponential generating
  functions, and derivative quasi-monomiality `khanRazaDerivOp`.

## Source correspondence

Formalizes Section 1 (equations (1.1), (1.4)--(1.5)) and Section 2 (Theorems 2.1--2.2 and
derivative operators (2.4), (2.6)) of Z. Özat, B. Çekim, C. Kızılateş, and F. Qi, *Parametric
kinds of generalized Apostol--Bernoulli polynomials and their properties*, arXiv:2110.09411v2:
* Equations (1.1), (1.4)--(1.5): `ApostolBernoulli.apostolKernel`,
  `ApostolBernoulli.apostolBernoulli`, `ApostolBernoulli.apostolBernoulliCos`,
  `ApostolBernoulli.apostolBernoulliSin`, `ApostolBernoulli.egf_apostolBernoulli`,
  `ApostolBernoulli.egf_apostolBernoulliCos`, `ApostolBernoulli.egf_apostolBernoulliSin`.
* Theorem 2.1--2.2, equations (2.1)--(2.2): `ApostolBernoulli.paramApostolBernoulliCos`,
  `ApostolBernoulli.paramApostolBernoulliSin`, `ApostolBernoulli.egf_paramApostolBernoulliCos`,
  `ApostolBernoulli.egf_paramApostolBernoulliSin`,
  `ApostolBernoulli.paramApostolBernoulliCosPoly_eq_aeval_khanRazaMulOp`,
  `ApostolBernoulli.paramApostolBernoulliSinPoly_eq_aeval_khanRazaMulOp`.
* Equations (2.4), (2.6): `ApostolBernoulli.khanRazaDerivOp_paramApostolBernoulliCosPoly`,
  `ApostolBernoulli.khanRazaDerivOp_paramApostolBernoulliSinPoly`.

## Formalization notes

None in the algebraic formal series layer (`ApostolAnalysis.lean` documents the operator and
convergence-disk discrepancies in Section 2).
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace ApostolBernoulli

section FormalKernel

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal Apostol--Bernoulli generating kernel in `R⟦X⟧`:
`C (Ring.inverse lam) * bernoulliPowerSeries R` when `lam + mu = 0`, and
`X * Ring.inverse (C lam * exp R + C mu)` otherwise. -/
noncomputable def apostolKernel (lam mu : R) : R⟦X⟧ :=
  @ite _ (lam + mu = 0) (Classical.propDecidable _)
    (PowerSeries.C (Ring.inverse lam) * _root_.bernoulliPowerSeries R)
    (PowerSeries.X * Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu))

/-- The formal logarithmic-derivative multiplier `X * K'(X) / K(X)` associated to
`ApostolBernoulli.apostolKernel`. -/
noncomputable def apostolLogDerivSeries (lam mu : R) : R⟦X⟧ :=
  @ite _ (lam + mu = 0) (Classical.propDecidable _)
    (1 - PowerSeries.exp R * _root_.bernoulliPowerSeries R)
    ((PowerSeries.C lam * PowerSeries.exp R * (1 - PowerSeries.X) + PowerSeries.C mu) *
      Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu))

variable {R}

/-- Definitional expansion of `ApostolBernoulli.apostolKernel`. -/
theorem apostolKernel_def (lam mu : R) :
    apostolKernel R lam mu =
      @ite _ (lam + mu = 0) (Classical.propDecidable _)
        (PowerSeries.C (Ring.inverse lam) * _root_.bernoulliPowerSeries R)
        (PowerSeries.X * Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu)) :=
  rfl

/-- Explicit branch of `ApostolBernoulli.apostolKernel` when `lam + mu = 0`. -/
theorem apostolKernel_of_add_eq_zero {lam mu : R} (h : lam + mu = 0) :
    apostolKernel R lam mu =
      PowerSeries.C (Ring.inverse lam) * _root_.bernoulliPowerSeries R := by
  rw [apostolKernel_def, ite_eq_left h]

/-- Explicit branch of `ApostolBernoulli.apostolKernel` when `lam + mu ≠ 0`. -/
theorem apostolKernel_of_add_ne_zero {lam mu : R} (h : lam + mu ≠ 0) :
    apostolKernel R lam mu =
      PowerSeries.X * Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) := by
  rw [apostolKernel_def, ite_eq_right h]

/-- Specialization of `ApostolBernoulli.apostolKernel` at `mu = -lam`. -/
@[simp, grind =]
theorem apostolKernel_neg_self (lam : R) :
    apostolKernel R lam (-lam) =
      PowerSeries.C (Ring.inverse lam) * _root_.bernoulliPowerSeries R :=
  apostolKernel_of_add_eq_zero (add_neg_cancel lam)

/-- Classical Bernoulli specialization `apostolKernel R 1 (-1) = bernoulliPowerSeries R`. -/
@[grind =]
theorem apostolKernel_one_neg_one :
    apostolKernel R 1 (-1) = _root_.bernoulliPowerSeries R := by
  simp

private theorem constantCoeff_bernoulliPowerSeries :
    PowerSeries.constantCoeff (_root_.bernoulliPowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.bernoulliPowerSeries,
    PowerSeries.coeff_mk]
  simp

/-- The constant coefficient of `apostolKernel R lam mu`. -/
@[simp, grind =]
theorem constantCoeff_apostolKernel (lam mu : R) :
    PowerSeries.constantCoeff (apostolKernel R lam mu) =
      @ite _ (lam + mu = 0) (Classical.propDecidable _) (Ring.inverse lam) 0 := by
  by_cases h : lam + mu = 0
  · simp [apostolKernel_of_add_eq_zero h, constantCoeff_bernoulliPowerSeries, h]
  · simp [apostolKernel_of_add_ne_zero h, h]

/-- When `lam + mu = 0`, the constant coefficient of `apostolKernel R lam mu` is
`Ring.inverse lam`. -/
theorem constantCoeff_apostolKernel_of_add_eq_zero {lam mu : R} (h : lam + mu = 0) :
    PowerSeries.constantCoeff (apostolKernel R lam mu) = Ring.inverse lam := by
  rw [constantCoeff_apostolKernel, ite_eq_left h]

/-- When `lam + mu ≠ 0`, the constant coefficient of `apostolKernel R lam mu` is `0`. -/
theorem constantCoeff_apostolKernel_of_add_ne_zero {lam mu : R} (h : lam + mu ≠ 0) :
    PowerSeries.constantCoeff (apostolKernel R lam mu) = 0 := by
  rw [constantCoeff_apostolKernel, ite_eq_right h]

/-- At `mu = -lam`, the constant coefficient of `apostolKernel R lam (-lam)` is
`Ring.inverse lam`. -/
@[grind =]
theorem constantCoeff_apostolKernel_neg_self (lam : R) :
    PowerSeries.constantCoeff (apostolKernel R lam (-lam)) = Ring.inverse lam :=
  constantCoeff_apostolKernel_of_add_eq_zero (add_neg_cancel lam)

private theorem powerSeries_eq_of_isUnit_zero {S : Type*} [CommRing S] (h : IsUnit (0 : S))
    (a b : S⟦X⟧) : a = b := by
  have hsub : Subsingleton S := by
    rcases h with ⟨u, hu⟩
    refine subsingleton_of_zero_eq_one ?_
    calc
      (0 : S) = (u⁻¹ : Sˣ) * 0 := (mul_zero _).symm
      _ = (u⁻¹ : Sˣ) * (u : S) := by rw [hu]
      _ = 1 := by simp
  ext n
  exact Subsingleton.elim _ _

private theorem map_bernoulliPowerSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) :
    PowerSeries.map f (_root_.bernoulliPowerSeries R) = _root_.bernoulliPowerSeries S := by
  ext n
  rw [PowerSeries.coeff_map, _root_.bernoulliPowerSeries, _root_.bernoulliPowerSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, RingHom.map_rat_algebraMap]

private theorem isUnit_apostolDenom {lam mu : R} (hu : IsUnit (lam + mu)) :
    IsUnit (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hu)

/-- Ring-homomorphism compatibility for `ApostolBernoulli.apostolKernel` on the regular locus
`IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
theorem map_apostolKernel {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {lam mu : R} (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    PowerSeries.map f (apostolKernel R lam mu) = apostolKernel S (f lam) (f mu) := by
  rcases h with hu | ⟨h0, hlam⟩
  · by_cases hR : lam + mu = 0
    · have hu0 : IsUnit (0 : S) := by
        have hm := hu.map f
        rwa [hR, map_zero] at hm
      exact powerSeries_eq_of_isUnit_zero hu0 _ _
    · by_cases hS : f lam + f mu = 0
      · have hu0 : IsUnit (0 : S) := by
          have hm := hu.map f
          rw [map_add] at hm
          rwa [hS] at hm
        exact powerSeries_eq_of_isUnit_zero hu0 _ _
      · have hD := isUnit_apostolDenom hu
        rw [apostolKernel_of_add_ne_zero hR, apostolKernel_of_add_ne_zero hS, map_mul,
          PowerSeries.map_X, hD.map_ringInverse (PowerSeries.map f), map_add, map_mul,
          PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_exp]
  · have hS0 : f lam + f mu = 0 := by rw [← map_add, h0, map_zero]
    rw [apostolKernel_of_add_eq_zero h0, apostolKernel_of_add_eq_zero hS0, map_mul,
      PowerSeries.map_C, hlam.map_ringInverse f, map_bernoulliPowerSeries]

/-- Fundamental denominator cancellation for `ApostolBernoulli.apostolKernel`:
`apostolKernel R lam mu * (C lam * exp R + C mu) = X`. -/
theorem apostolKernel_mul_denom {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    apostolKernel R lam mu * (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) =
      PowerSeries.X := by
  rcases h with hu | ⟨h0, hlam⟩
  · by_cases hR : lam + mu = 0
    · exact powerSeries_eq_of_isUnit_zero (hR ▸ hu) _ _
    · have hD := isUnit_apostolDenom hu
      rw [apostolKernel_of_add_ne_zero hR, mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one]
  · have hdenom : PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu =
        PowerSeries.C lam * (PowerSeries.exp R - 1) := by
      rw [add_eq_zero_iff_eq_neg.mp h0, map_neg]
      ring
    rw [apostolKernel_of_add_eq_zero h0, hdenom]
    calc
      PowerSeries.C (Ring.inverse lam) * _root_.bernoulliPowerSeries R *
          (PowerSeries.C lam * (PowerSeries.exp R - 1))
        = PowerSeries.C (Ring.inverse lam * lam) *
            (_root_.bernoulliPowerSeries R * (PowerSeries.exp R - 1)) := by
          rw [map_mul]; ring
      _ = PowerSeries.X := by
          rw [Ring.inverse_mul_cancel lam hlam, map_one, one_mul,
            _root_.bernoulliPowerSeries_mul_exp_sub_one]

/-- Definitional expansion of `ApostolBernoulli.apostolLogDerivSeries`. -/
theorem apostolLogDerivSeries_def (lam mu : R) :
    apostolLogDerivSeries R lam mu =
      @ite _ (lam + mu = 0) (Classical.propDecidable _)
        (1 - PowerSeries.exp R * _root_.bernoulliPowerSeries R)
        ((PowerSeries.C lam * PowerSeries.exp R * (1 - PowerSeries.X) + PowerSeries.C mu) *
          Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu)) :=
  rfl

/-- Explicit branch of `ApostolBernoulli.apostolLogDerivSeries` when `lam + mu = 0`. -/
theorem apostolLogDerivSeries_of_add_eq_zero {lam mu : R} (h : lam + mu = 0) :
    apostolLogDerivSeries R lam mu =
      1 - PowerSeries.exp R * _root_.bernoulliPowerSeries R := by
  rw [apostolLogDerivSeries_def, ite_eq_left h]

/-- Explicit branch of `ApostolBernoulli.apostolLogDerivSeries` when `lam + mu ≠ 0`. -/
theorem apostolLogDerivSeries_of_add_ne_zero {lam mu : R} (h : lam + mu ≠ 0) :
    apostolLogDerivSeries R lam mu =
      (PowerSeries.C lam * PowerSeries.exp R * (1 - PowerSeries.X) + PowerSeries.C mu) *
        Ring.inverse (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) := by
  rw [apostolLogDerivSeries_def, ite_eq_right h]

/-- Specialization of `ApostolBernoulli.apostolLogDerivSeries` at `mu = -lam`. -/
@[simp, grind =]
theorem apostolLogDerivSeries_neg_self (lam : R) :
    apostolLogDerivSeries R lam (-lam) =
      1 - PowerSeries.exp R * _root_.bernoulliPowerSeries R :=
  apostolLogDerivSeries_of_add_eq_zero (add_neg_cancel lam)

/-- Constant coefficient of `ApostolBernoulli.apostolLogDerivSeries`. -/
@[simp, grind =]
theorem constantCoeff_apostolLogDerivSeries (lam mu : R) :
    PowerSeries.constantCoeff (apostolLogDerivSeries R lam mu) =
      @ite _ (lam + mu = 0) (Classical.propDecidable _) 0
        ((lam + mu) * Ring.inverse (lam + mu)) := by
  by_cases h : lam + mu = 0
  · simp [apostolLogDerivSeries_of_add_eq_zero h, constantCoeff_bernoulliPowerSeries, h]
  · simp only [apostolLogDerivSeries_of_add_ne_zero h, map_mul, map_add, map_sub,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_one,
      PowerSeries.constantCoeff_X, sub_zero, mul_one, ite_eq_right h]
    by_cases hu : IsUnit (lam + mu)
    · have hD := isUnit_apostolDenom hu
      have hmul := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hD)
      simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
        mul_one, map_one] at hmul
      have hinv := hu.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ hu).symm)
      rw [hinv]
    · have hDn : ¬ IsUnit (PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu) :=
        fun hD ↦ hu (by simpa using hD.map PowerSeries.constantCoeff)
      rw [Ring.inverse_non_unit _ hDn, Ring.inverse_non_unit _ hu, map_zero, mul_zero]

/-- Ring-homomorphism compatibility for `ApostolBernoulli.apostolLogDerivSeries` on the regular
locus `IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)`. -/
theorem map_apostolLogDerivSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {lam mu : R} (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    PowerSeries.map f (apostolLogDerivSeries R lam mu) =
      apostolLogDerivSeries S (f lam) (f mu) := by
  rcases h with hu | ⟨h0, _⟩
  · by_cases hR : lam + mu = 0
    · have hu0 : IsUnit (0 : S) := by
        have hm := hu.map f
        rwa [hR, map_zero] at hm
      exact powerSeries_eq_of_isUnit_zero hu0 _ _
    · by_cases hS : f lam + f mu = 0
      · have hu0 : IsUnit (0 : S) := by
          have hm := hu.map f
          rw [map_add] at hm
          rwa [hS] at hm
        exact powerSeries_eq_of_isUnit_zero hu0 _ _
      · have hD := isUnit_apostolDenom hu
        rw [apostolLogDerivSeries_of_add_ne_zero hR, apostolLogDerivSeries_of_add_ne_zero hS,
          map_mul, hD.map_ringInverse (PowerSeries.map f)]
        simp [map_add, map_mul, map_sub, PowerSeries.map_C, PowerSeries.map_exp,
          PowerSeries.map_X]
  · have hS0 : f lam + f mu = 0 := by rw [← map_add, h0, map_zero]
    rw [apostolLogDerivSeries_of_add_eq_zero h0, apostolLogDerivSeries_of_add_eq_zero hS0,
      map_sub, map_one, map_mul, PowerSeries.map_exp, map_bernoulliPowerSeries]

/-- Operational logarithmic-derivative identity for `apostolKernel R lam mu`:
`X * d⁄dX (apostolKernel R lam mu) = apostolLogDerivSeries R lam mu * apostolKernel R lam mu`. -/
theorem X_mul_derivative_apostolKernel {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    PowerSeries.X * d⁄dX (apostolKernel R lam mu) =
      apostolLogDerivSeries R lam mu * apostolKernel R lam mu := by
  rcases h with hu | ⟨h0, _⟩
  · by_cases hR : lam + mu = 0
    · exact powerSeries_eq_of_isUnit_zero (hR ▸ hu) _ _
    · set K := apostolKernel R lam mu
      set D := PowerSeries.C lam * PowerSeries.exp R + PowerSeries.C mu
      have hD := isUnit_apostolDenom hu
      have hKD : K * D = PowerSeries.X := apostolKernel_mul_denom (Or.inl hu)
      have hderiv := congrArg (fun p : R⟦X⟧ ↦ d⁄dX p) hKD
      have hdD : d⁄dX D = PowerSeries.C lam * PowerSeries.exp R := by
        simp [D, PowerSeries.derivative_exp]
      rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, hdD] at hderiv
      have hmulX := congrArg (PowerSeries.X * ·) hderiv
      rw [mul_one, mul_add] at hmulX
      have hsolve : PowerSeries.X * (D * d⁄dX K) =
          PowerSeries.X - PowerSeries.X * (K * (PowerSeries.C lam * PowerSeries.exp R)) :=
        eq_sub_of_add_eq' hmulX
      refine hD.mul_right_cancel ?_
      calc
        (PowerSeries.X * d⁄dX K) * D = PowerSeries.X * (D * d⁄dX K) := by ring
        _ = PowerSeries.X - PowerSeries.X * (K * (PowerSeries.C lam * PowerSeries.exp R)) := hsolve
        _ = K * D - PowerSeries.X * (K * (PowerSeries.C lam * PowerSeries.exp R)) := by rw [hKD]
        _ = (PowerSeries.C lam * PowerSeries.exp R * (1 - PowerSeries.X) + PowerSeries.C mu) *
              K := by dsimp [D]; ring
        _ = ((PowerSeries.C lam * PowerSeries.exp R * (1 - PowerSeries.X) + PowerSeries.C mu) *
              (Ring.inverse D * D)) * K := by rw [Ring.inverse_mul_cancel _ hD, mul_one]
        _ = (apostolLogDerivSeries R lam mu * K) * D := by
            rw [apostolLogDerivSeries_of_add_ne_zero hR]; dsimp [D]; ring
  · set B := _root_.bernoulliPowerSeries R
    have hB : B * (PowerSeries.exp R - 1) = PowerSeries.X :=
      _root_.bernoulliPowerSeries_mul_exp_sub_one R
    have hderiv := congrArg (fun p : R⟦X⟧ ↦ d⁄dX p) hB
    rw [Derivation.leibniz, PowerSeries.derivative_X, map_sub, PowerSeries.derivative_exp,
      PowerSeries.derivative_one, sub_zero, smul_eq_mul, smul_eq_mul] at hderiv
    have hmulB := congrArg (· * B) hderiv
    rw [one_mul, add_mul] at hmulB
    have hsolve : (PowerSeries.exp R - 1) * d⁄dX B * B = B - B * PowerSeries.exp R * B :=
      eq_sub_of_add_eq' hmulB
    have hXB : PowerSeries.X * d⁄dX B = (1 - PowerSeries.exp R * B) * B := by
      calc
        PowerSeries.X * d⁄dX B = (PowerSeries.exp R - 1) * d⁄dX B * B := by rw [← hB]; ring
        _ = B - B * PowerSeries.exp R * B := hsolve
        _ = (1 - PowerSeries.exp R * B) * B := by ring
    have hdC : d⁄dX (PowerSeries.C (Ring.inverse lam) * B) =
        PowerSeries.C (Ring.inverse lam) * d⁄dX B := by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    rw [apostolKernel_of_add_eq_zero h0, apostolLogDerivSeries_of_add_eq_zero h0, hdC]
    calc
      PowerSeries.X * (PowerSeries.C (Ring.inverse lam) * d⁄dX B)
        = PowerSeries.C (Ring.inverse lam) * (PowerSeries.X * d⁄dX B) := by ring
      _ = (1 - PowerSeries.exp R * B) * (PowerSeries.C (Ring.inverse lam) * B) := by
          rw [hXB]; ring

/-- Power operational logarithmic-derivative identity for `apostolKernel R lam mu ^ v`:
`X * d⁄dX (K^v) = (v • apostolLogDerivSeries R lam mu) * K^v`. -/
theorem X_mul_derivative_apostolKernel_pow {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v : ℕ) :
    PowerSeries.X * d⁄dX (apostolKernel R lam mu ^ v) =
      (v • apostolLogDerivSeries R lam mu) * apostolKernel R lam mu ^ v := by
  cases v with
  | zero => simp
  | succ m =>
    rw [PowerSeries.derivative_pow, Nat.add_one_sub_one, Nat.cast_add_one]
    calc
      PowerSeries.X * (((m : R⟦X⟧) + 1) * apostolKernel R lam mu ^ m *
          d⁄dX (apostolKernel R lam mu))
        = ((m : R⟦X⟧) + 1) * apostolKernel R lam mu ^ m *
            (PowerSeries.X * d⁄dX (apostolKernel R lam mu)) := by ring
      _ = ((m : R⟦X⟧) + 1) * apostolKernel R lam mu ^ m *
            (apostolLogDerivSeries R lam mu * apostolKernel R lam mu) := by
          rw [X_mul_derivative_apostolKernel h]
      _ = ((m + 1) • apostolLogDerivSeries R lam mu) * apostolKernel R lam mu ^ (m + 1) := by
          rw [nsmul_eq_mul, pow_succ]; push_cast; ring

/-- When `lam + mu = 0` and `IsUnit lam`, the constant coefficient of `apostolKernel R lam mu` is
a unit. -/
theorem isUnit_apostolKernel_neg_self {lam mu : R} (h : lam + mu = 0 ∧ IsUnit lam) :
    IsUnit (PowerSeries.constantCoeff (apostolKernel R lam mu)) := by
  rw [constantCoeff_apostolKernel_of_add_eq_zero h.1]
  exact h.2.ringInverse

/-- When `v = 0` or `lam + mu = 0 ∧ IsUnit lam`, the constant coefficient of
`apostolKernel R lam mu ^ v` is a unit. -/
theorem isUnit_constantCoeff_apostolKernel_pow {lam mu : R} {v : ℕ}
    (h : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    IsUnit (PowerSeries.constantCoeff (apostolKernel R lam mu ^ v)) := by
  rcases h with rfl | hneg
  · simp
  · rw [map_pow]
    exact (isUnit_apostolKernel_neg_self hneg).pow v

/-- On the removable-singularity locus `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)`, multiplying the
regularized logarithmic derivative `d⁄dX (K^v) * Ring.inverse (K^v)` by `X` recovers
`v • apostolLogDerivSeries R lam mu`. -/
theorem X_mul_derivative_apostolKernel_pow_eq {lam mu : R} {v : ℕ}
    (h : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) :
    v • apostolLogDerivSeries R lam mu =
      PowerSeries.X *
        (d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v)) := by
  rcases h with rfl | hneg
  · simp
  · have hK : IsUnit (apostolKernel R lam mu ^ v) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (isUnit_constantCoeff_apostolKernel_pow (Or.inr hneg))
    calc
      v • apostolLogDerivSeries R lam mu
        = ((v • apostolLogDerivSeries R lam mu) * apostolKernel R lam mu ^ v) *
            Ring.inverse (apostolKernel R lam mu ^ v) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hK, mul_one]
      _ = PowerSeries.X *
            (d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v)) := by
          rw [← X_mul_derivative_apostolKernel_pow (Or.inr hneg) v, mul_assoc]

end FormalKernel

section Polynomials

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generalized Apostol--Bernoulli polynomial `B_{n, μ}^{(v)}(X; λ)` in `R[X]`, defined
operationally by `apostolKernel R lam mu ^ v (D_x) X^n`. -/
noncomputable def apostolBernoulliPoly (lam mu : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction (apostolKernel R lam mu ^ v) (Polynomial.X ^ n)

/-- Scalar evaluation `B_{n, μ}^{(v)}(x; λ)` of the generalized Apostol--Bernoulli polynomial. -/
noncomputable def apostolBernoulli (lam mu : R) (v n : ℕ) (x : R) : R :=
  (apostolBernoulliPoly lam mu v n).eval x

/-- The cosine generalized Apostol--Bernoulli polynomial `B_{n, μ}^{(c, v)}(X, z; λ)` in
`R[X]`. -/
noncomputable def apostolBernoulliCosPoly (lam mu z : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction
    (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R)) (Polynomial.X ^ n)

/-- The sine generalized Apostol--Bernoulli polynomial `B_{n, μ}^{(s, v)}(X, z; λ)` in
`R[X]`. -/
noncomputable def apostolBernoulliSinPoly (lam mu z : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction
    (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R)) (Polynomial.X ^ n)

/-- Scalar evaluation `B_{n, μ}^{(c, v)}(x, z; λ)` of the cosine generalized Apostol--Bernoulli
polynomial. -/
noncomputable def apostolBernoulliCos (lam mu : R) (v n : ℕ) (x z : R) : R :=
  (apostolBernoulliCosPoly lam mu z v n).eval x

/-- Scalar evaluation `B_{n, μ}^{(s, v)}(x, z; λ)` of the sine generalized Apostol--Bernoulli
polynomial. -/
noncomputable def apostolBernoulliSin (lam mu : R) (v n : ℕ) (x z : R) : R :=
  (apostolBernoulliSinPoly lam mu z v n).eval x

/-- The parametric generalized Apostol--Bernoulli polynomial `{}_T B_{n, μ}^{(v)}(X; λ)` in
`R[X]` associated to a formal series `U : R⟦X⟧`. -/
noncomputable def paramApostolBernoulliPoly (U : R⟦X⟧) (lam mu : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction (apostolKernel R lam mu ^ v * U) (Polynomial.X ^ n)

/-- Scalar evaluation `{}_T B_{n, μ}^{(v)}(x, y; λ)` of the parametric generalized
Apostol--Bernoulli polynomial. -/
noncomputable def paramApostolBernoulli (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y : R) : R :=
  (paramApostolBernoulliPoly (U y) lam mu v n).eval x

/-- The parametric cosine generalized Apostol--Bernoulli polynomial
`{}_T B_{n, μ}^{(c, v)}(X, z; λ)` in `R[X]`. -/
noncomputable def paramApostolBernoulliCosPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction
    (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R))
    (Polynomial.X ^ n)

/-- The parametric sine generalized Apostol--Bernoulli polynomial
`{}_T B_{n, μ}^{(s, v)}(X, z; λ)` in `R[X]`. -/
noncomputable def paramApostolBernoulliSinPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) : R[X] :=
  PowerSeries.derivAction
    (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R))
    (Polynomial.X ^ n)

/-- Scalar evaluation `{}_T B_{n, μ}^{(c, v)}(x, y, z; λ)` of the parametric cosine generalized
Apostol--Bernoulli polynomial. -/
noncomputable def paramApostolBernoulliCos (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) : R :=
  (paramApostolBernoulliCosPoly (U y) lam mu z v n).eval x

/-- Scalar evaluation `{}_T B_{n, μ}^{(s, v)}(x, y, z; λ)` of the parametric sine generalized
Apostol--Bernoulli polynomial. -/
noncomputable def paramApostolBernoulliSin (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) : R :=
  (paramApostolBernoulliSinPoly (U y) lam mu z v n).eval x

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulliPoly`. -/
theorem apostolBernoulliPoly_def (lam mu : R) (v n : ℕ) :
    apostolBernoulliPoly lam mu v n =
      PowerSeries.derivAction (apostolKernel R lam mu ^ v) (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulli`. -/
theorem apostolBernoulli_def (lam mu : R) (v n : ℕ) (x : R) :
    apostolBernoulli lam mu v n x = (apostolBernoulliPoly lam mu v n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulliCosPoly`. -/
theorem apostolBernoulliCosPoly_def (lam mu z : R) (v n : ℕ) :
    apostolBernoulliCosPoly lam mu z v n =
      PowerSeries.derivAction
        (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R))
        (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulliSinPoly`. -/
theorem apostolBernoulliSinPoly_def (lam mu z : R) (v n : ℕ) :
    apostolBernoulliSinPoly lam mu z v n =
      PowerSeries.derivAction
        (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R))
        (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulliCos`. -/
theorem apostolBernoulliCos_def (lam mu : R) (v n : ℕ) (x z : R) :
    apostolBernoulliCos lam mu v n x z = (apostolBernoulliCosPoly lam mu z v n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.apostolBernoulliSin`. -/
theorem apostolBernoulliSin_def (lam mu : R) (v n : ℕ) (x z : R) :
    apostolBernoulliSin lam mu v n x z = (apostolBernoulliSinPoly lam mu z v n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliPoly`. -/
theorem paramApostolBernoulliPoly_def (U : R⟦X⟧) (lam mu : R) (v n : ℕ) :
    paramApostolBernoulliPoly U lam mu v n =
      PowerSeries.derivAction (apostolKernel R lam mu ^ v * U) (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulli`. -/
theorem paramApostolBernoulli_def (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y : R) :
    paramApostolBernoulli U lam mu v n x y =
      (paramApostolBernoulliPoly (U y) lam mu v n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliCosPoly`. -/
theorem paramApostolBernoulliCosPoly_def (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z v n =
      PowerSeries.derivAction
        (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R))
        (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliSinPoly`. -/
theorem paramApostolBernoulliSinPoly_def (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z v n =
      PowerSeries.derivAction
        (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R))
        (Polynomial.X ^ n) :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliCos`. -/
theorem paramApostolBernoulliCos_def (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliCos U lam mu v n x y z =
      (paramApostolBernoulliCosPoly (U y) lam mu z v n).eval x :=
  rfl

/-- Definitional expansion of `ApostolBernoulli.paramApostolBernoulliSin`. -/
theorem paramApostolBernoulliSin_def (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliSin U lam mu v n x y z =
      (paramApostolBernoulliSinPoly (U y) lam mu z v n).eval x :=
  rfl

omit [Algebra ℚ R] in
private theorem constantCoeff_rescale_eq (a : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem rescale_zero_cos :
    PowerSeries.rescale (0 : R) (PowerSeries.cos R) = 1 := by
  rw [PowerSeries.rescale_zero]
  simp

private theorem rescale_zero_sin :
    PowerSeries.rescale (0 : R) (PowerSeries.sin R) = 0 := by
  rw [PowerSeries.rescale_zero]
  simp

omit [Algebra ℚ R] in
private theorem derivAction_one_eq_C (F : R⟦X⟧) :
    PowerSeries.derivAction F (1 : R[X]) = Polynomial.C (PowerSeries.constantCoeff F) := by
  rw [PowerSeries.derivAction_apply]
  simp [Polynomial.smul_eq_C_mul]

@[simp, grind =]
theorem apostolBernoulliPoly_zero_order (lam mu : R) (n : ℕ) :
    apostolBernoulliPoly lam mu 0 n = Polynomial.X ^ n := by
  simp [apostolBernoulliPoly_def]

@[simp, grind =]
theorem apostolBernoulli_zero_order (lam mu : R) (n : ℕ) (x : R) :
    apostolBernoulli lam mu 0 n x = x ^ n := by
  simp [apostolBernoulli_def]

@[simp, grind =]
theorem apostolBernoulliCosPoly_zero_order (lam mu z : R) (n : ℕ) :
    apostolBernoulliCosPoly lam mu z 0 n = cosTrigPoly n z := by
  simp [apostolBernoulliCosPoly_def, cosTrigPoly_def]

@[simp, grind =]
theorem apostolBernoulliSinPoly_zero_order (lam mu z : R) (n : ℕ) :
    apostolBernoulliSinPoly lam mu z 0 n = sinTrigPoly n z := by
  simp [apostolBernoulliSinPoly_def, sinTrigPoly_def]

@[simp, grind =]
theorem apostolBernoulliCos_zero_order (lam mu : R) (n : ℕ) (x z : R) :
    apostolBernoulliCos lam mu 0 n x z = cosPowerTrig n x z := by
  simp [apostolBernoulliCos_def, cosPowerTrig_def]

@[simp, grind =]
theorem apostolBernoulliSin_zero_order (lam mu : R) (n : ℕ) (x z : R) :
    apostolBernoulliSin lam mu 0 n x z = sinPowerTrig n x z := by
  simp [apostolBernoulliSin_def, sinPowerTrig_def]

@[simp, grind =]
theorem paramApostolBernoulliPoly_zero_order (U : R⟦X⟧) (lam mu : R) (n : ℕ) :
    paramApostolBernoulliPoly U lam mu 0 n = khanRazaPoly U n := by
  simp [paramApostolBernoulliPoly_def, khanRazaPoly_def]

@[simp, grind =]
theorem paramApostolBernoulli_zero_order (U : R → R⟦X⟧) (lam mu : R) (n : ℕ) (x y : R) :
    paramApostolBernoulli U lam mu 0 n x y = khanRaza U n x y := by
  simp [paramApostolBernoulli_def, khanRaza_def]

@[simp, grind =]
theorem apostolBernoulliPoly_zero (lam mu : R) (v : ℕ) :
    apostolBernoulliPoly lam mu v 0 =
      Polynomial.C (PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v) := by
  rw [apostolBernoulliPoly_def, pow_zero, derivAction_one_eq_C, map_pow]

@[simp, grind =]
theorem apostolBernoulli_zero (lam mu : R) (v : ℕ) (x : R) :
    apostolBernoulli lam mu v 0 x = PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v := by
  simp [apostolBernoulli_def]

@[simp, grind =]
theorem apostolBernoulliCosPoly_zero (lam mu z : R) (v : ℕ) :
    apostolBernoulliCosPoly lam mu z v 0 =
      Polynomial.C (PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v) := by
  rw [apostolBernoulliCosPoly_def, pow_zero, derivAction_one_eq_C, map_mul, map_pow,
    constantCoeff_rescale_eq, PowerSeries.constantCoeff_cos, mul_one]

@[simp, grind =]
theorem apostolBernoulliSinPoly_zero (lam mu z : R) (v : ℕ) :
    apostolBernoulliSinPoly lam mu z v 0 = 0 := by
  rw [apostolBernoulliSinPoly_def, pow_zero, derivAction_one_eq_C, map_mul,
    constantCoeff_rescale_eq, PowerSeries.constantCoeff_sin, mul_zero, map_zero]

@[simp, grind =]
theorem apostolBernoulliCos_zero (lam mu : R) (v : ℕ) (x z : R) :
    apostolBernoulliCos lam mu v 0 x z =
      PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v := by
  simp [apostolBernoulliCos_def]

@[simp, grind =]
theorem apostolBernoulliSin_zero (lam mu : R) (v : ℕ) (x z : R) :
    apostolBernoulliSin lam mu v 0 x z = 0 := by
  simp [apostolBernoulliSin_def]

@[simp, grind =]
theorem paramApostolBernoulliPoly_zero (U : R⟦X⟧) (lam mu : R) (v : ℕ) :
    paramApostolBernoulliPoly U lam mu v 0 =
      Polynomial.C
        (PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v * PowerSeries.constantCoeff U) := by
  rw [paramApostolBernoulliPoly_def, pow_zero, derivAction_one_eq_C, map_mul, map_pow]

@[simp, grind =]
theorem paramApostolBernoulli_zero (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y : R) :
    paramApostolBernoulli U lam mu v 0 x y =
      PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v *
        PowerSeries.constantCoeff (U y) := by
  simp [paramApostolBernoulli_def]

@[simp, grind =]
theorem paramApostolBernoulliCosPoly_zero (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z v 0 =
      Polynomial.C
        (PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v * PowerSeries.constantCoeff U) := by
  rw [paramApostolBernoulliCosPoly_def, pow_zero, derivAction_one_eq_C]
  simp only [map_mul, map_pow, constantCoeff_rescale_eq, PowerSeries.constantCoeff_cos, mul_one]

@[simp, grind =]
theorem paramApostolBernoulliSinPoly_zero (U : R⟦X⟧) (lam mu z : R) (v : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z v 0 = 0 := by
  rw [paramApostolBernoulliSinPoly_def, pow_zero, derivAction_one_eq_C, map_mul,
    constantCoeff_rescale_eq, PowerSeries.constantCoeff_sin, mul_zero, map_zero]

@[simp, grind =]
theorem paramApostolBernoulliCos_zero (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    paramApostolBernoulliCos U lam mu v 0 x y z =
      PowerSeries.constantCoeff (apostolKernel R lam mu) ^ v *
        PowerSeries.constantCoeff (U y) := by
  simp [paramApostolBernoulliCos_def]

@[simp, grind =]
theorem paramApostolBernoulliSin_zero (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    paramApostolBernoulliSin U lam mu v 0 x y z = 0 := by
  simp [paramApostolBernoulliSin_def]

@[simp, grind =]
theorem apostolBernoulliCosPoly_zero_param (lam mu : R) (v n : ℕ) :
    apostolBernoulliCosPoly lam mu 0 v n = apostolBernoulliPoly lam mu v n := by
  rw [apostolBernoulliCosPoly_def, rescale_zero_cos, mul_one, apostolBernoulliPoly_def]

@[simp, grind =]
theorem apostolBernoulliSinPoly_zero_param (lam mu : R) (v n : ℕ) :
    apostolBernoulliSinPoly lam mu 0 v n = 0 := by
  rw [apostolBernoulliSinPoly_def, rescale_zero_sin, mul_zero, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem apostolBernoulliCos_zero_param (lam mu : R) (v n : ℕ) (x : R) :
    apostolBernoulliCos lam mu v n x 0 = apostolBernoulli lam mu v n x := by
  simp [apostolBernoulliCos_def, apostolBernoulli_def]

@[simp, grind =]
theorem apostolBernoulliSin_zero_param (lam mu : R) (v n : ℕ) (x : R) :
    apostolBernoulliSin lam mu v n x 0 = 0 := by
  simp [apostolBernoulliSin_def]

@[simp, grind =]
theorem paramApostolBernoulliCosPoly_zero_param (U : R⟦X⟧) (lam mu : R) (v n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu 0 v n = paramApostolBernoulliPoly U lam mu v n := by
  rw [paramApostolBernoulliCosPoly_def, rescale_zero_cos, mul_one, paramApostolBernoulliPoly_def]

@[simp, grind =]
theorem paramApostolBernoulliSinPoly_zero_param (U : R⟦X⟧) (lam mu : R) (v n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu 0 v n = 0 := by
  rw [paramApostolBernoulliSinPoly_def, rescale_zero_sin, mul_zero, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem paramApostolBernoulliCos_zero_param (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y : R) :
    paramApostolBernoulliCos U lam mu v n x y 0 = paramApostolBernoulli U lam mu v n x y := by
  simp [paramApostolBernoulliCos_def, paramApostolBernoulli_def]

@[simp, grind =]
theorem paramApostolBernoulliSin_zero_param (U : R → R⟦X⟧) (lam mu : R) (v n : ℕ) (x y : R) :
    paramApostolBernoulliSin U lam mu v n x y 0 = 0 := by
  simp [paramApostolBernoulliSin_def]

@[simp, grind =]
theorem paramApostolBernoulliPoly_one (lam mu : R) (v n : ℕ) :
    paramApostolBernoulliPoly (1 : R⟦X⟧) lam mu v n = apostolBernoulliPoly lam mu v n := by
  rw [paramApostolBernoulliPoly_def, mul_one, apostolBernoulliPoly_def]

@[simp, grind =]
theorem paramApostolBernoulliCosPoly_one (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliCosPoly (1 : R⟦X⟧) lam mu z v n =
      apostolBernoulliCosPoly lam mu z v n := by
  rw [paramApostolBernoulliCosPoly_def, mul_one, apostolBernoulliCosPoly_def]

@[simp, grind =]
theorem paramApostolBernoulliSinPoly_one (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliSinPoly (1 : R⟦X⟧) lam mu z v n =
      apostolBernoulliSinPoly lam mu z v n := by
  rw [paramApostolBernoulliSinPoly_def, mul_one, apostolBernoulliSinPoly_def]

@[simp, grind =]
theorem paramApostolBernoulli_one (lam mu : R) (v n : ℕ) (x y : R) :
    paramApostolBernoulli (fun _ ↦ (1 : R⟦X⟧)) lam mu v n x y = apostolBernoulli lam mu v n x := by
  simp [paramApostolBernoulli_def, apostolBernoulli_def]

@[simp, grind =]
theorem paramApostolBernoulliCos_one (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliCos (fun _ ↦ (1 : R⟦X⟧)) lam mu v n x y z =
      apostolBernoulliCos lam mu v n x z := by
  simp [paramApostolBernoulliCos_def, apostolBernoulliCos_def]

@[simp, grind =]
theorem paramApostolBernoulliSin_one (lam mu : R) (v n : ℕ) (x y z : R) :
    paramApostolBernoulliSin (fun _ ↦ (1 : R⟦X⟧)) lam mu v n x y z =
      apostolBernoulliSin lam mu v n x z := by
  simp [paramApostolBernoulliSin_def, apostolBernoulliSin_def]

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulliPoly`. -/
theorem map_apostolBernoulliPoly (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) :
    (apostolBernoulliPoly lam mu v n).map f = apostolBernoulliPoly (f lam) (f mu) v n := by
  rw [apostolBernoulliPoly_def, PowerSeries.derivAction_map, map_pow, map_apostolKernel f h,
    Polynomial.map_pow, Polynomial.map_X, apostolBernoulliPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulli`. -/
theorem map_apostolBernoulli (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x : R) :
    f (apostolBernoulli lam mu v n x) = apostolBernoulli (f lam) (f mu) v n (f x) := by
  rw [apostolBernoulli_def, apostolBernoulli_def, ← map_apostolBernoulliPoly f h,
    Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulliCosPoly`. -/
theorem map_apostolBernoulliCosPoly (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    (apostolBernoulliCosPoly lam mu z v n).map f =
      apostolBernoulliCosPoly (f lam) (f mu) (f z) v n := by
  rw [apostolBernoulliCosPoly_def, PowerSeries.derivAction_map, map_mul, map_pow,
    map_apostolKernel f h, ← PowerSeries.rescale_map, PowerSeries.map_cos, Polynomial.map_pow,
    Polynomial.map_X, apostolBernoulliCosPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulliSinPoly`. -/
theorem map_apostolBernoulliSinPoly (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    (apostolBernoulliSinPoly lam mu z v n).map f =
      apostolBernoulliSinPoly (f lam) (f mu) (f z) v n := by
  rw [apostolBernoulliSinPoly_def, PowerSeries.derivAction_map, map_mul, map_pow,
    map_apostolKernel f h, ← PowerSeries.rescale_map, PowerSeries.map_sin, Polynomial.map_pow,
    Polynomial.map_X, apostolBernoulliSinPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulliCos`. -/
theorem map_apostolBernoulliCos (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x z : R) :
    f (apostolBernoulliCos lam mu v n x z) =
      apostolBernoulliCos (f lam) (f mu) v n (f x) (f z) := by
  rw [apostolBernoulliCos_def, apostolBernoulliCos_def, ← map_apostolBernoulliCosPoly f h,
    Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.apostolBernoulliSin`. -/
theorem map_apostolBernoulliSin (f : R →+* S) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x z : R) :
    f (apostolBernoulliSin lam mu v n x z) =
      apostolBernoulliSin (f lam) (f mu) v n (f x) (f z) := by
  rw [apostolBernoulliSin_def, apostolBernoulliSin_def, ← map_apostolBernoulliSinPoly f h,
    Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulliPoly`. -/
theorem map_paramApostolBernoulliPoly (f : R →+* S) (U : R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) :
    (paramApostolBernoulliPoly U lam mu v n).map f =
      paramApostolBernoulliPoly (PowerSeries.map f U) (f lam) (f mu) v n := by
  rw [paramApostolBernoulliPoly_def, PowerSeries.derivAction_map, map_mul, map_pow,
    map_apostolKernel f h, Polynomial.map_pow, Polynomial.map_X, paramApostolBernoulliPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulli`. -/
theorem map_paramApostolBernoulli (f : R →+* S) (U : R → R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x y : R) :
    f (paramApostolBernoulli U lam mu v n x y) =
      (paramApostolBernoulliPoly (PowerSeries.map f (U y)) (f lam) (f mu) v n).eval (f x) := by
  rw [paramApostolBernoulli_def, ← map_paramApostolBernoulliPoly f _ h, Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulliCosPoly`. -/
theorem map_paramApostolBernoulliCosPoly (f : R →+* S) (U : R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    (paramApostolBernoulliCosPoly U lam mu z v n).map f =
      paramApostolBernoulliCosPoly (PowerSeries.map f U) (f lam) (f mu) (f z) v n := by
  rw [paramApostolBernoulliCosPoly_def, PowerSeries.derivAction_map,
    _root_.map_mul (PowerSeries.map f), _root_.map_mul (PowerSeries.map f),
    _root_.map_pow (PowerSeries.map f), map_apostolKernel f h, ← PowerSeries.rescale_map,
    PowerSeries.map_cos, Polynomial.map_pow, Polynomial.map_X, paramApostolBernoulliCosPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulliSinPoly`. -/
theorem map_paramApostolBernoulliSinPoly (f : R →+* S) (U : R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    (paramApostolBernoulliSinPoly U lam mu z v n).map f =
      paramApostolBernoulliSinPoly (PowerSeries.map f U) (f lam) (f mu) (f z) v n := by
  rw [paramApostolBernoulliSinPoly_def, PowerSeries.derivAction_map,
    _root_.map_mul (PowerSeries.map f), _root_.map_mul (PowerSeries.map f),
    _root_.map_pow (PowerSeries.map f), map_apostolKernel f h, ← PowerSeries.rescale_map,
    PowerSeries.map_sin, Polynomial.map_pow, Polynomial.map_X, paramApostolBernoulliSinPoly_def]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulliCos`. -/
theorem map_paramApostolBernoulliCos (f : R →+* S) (U : R → R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x y z : R) :
    f (paramApostolBernoulliCos U lam mu v n x y z) =
      (paramApostolBernoulliCosPoly (PowerSeries.map f (U y)) (f lam) (f mu) (f z) v n).eval
        (f x) := by
  rw [paramApostolBernoulliCos_def, ← map_paramApostolBernoulliCosPoly f _ h,
    Polynomial.eval_map_apply]

/-- Change of coefficients preserves `ApostolBernoulli.paramApostolBernoulliSin`. -/
theorem map_paramApostolBernoulliSin (f : R →+* S) (U : R → R⟦X⟧) {lam mu : R}
    (h : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (v n : ℕ) (x y z : R) :
    f (paramApostolBernoulliSin U lam mu v n x y z) =
      (paramApostolBernoulliSinPoly (PowerSeries.map f (U y)) (f lam) (f mu) (f z) v n).eval
        (f x) := by
  rw [paramApostolBernoulliSin_def, ← map_paramApostolBernoulliSinPoly f _ h,
    Polynomial.eval_map_apply]

end Map

/-- Classical Bernoulli specialization: `apostolBernoulliPoly 1 (-1) 1 n` equals
`(Polynomial.bernoulli n).map (algebraMap ℚ R)`. -/
theorem apostolBernoulliPoly_one_neg_one_one (n : ℕ) :
    apostolBernoulliPoly (1 : R) (-1) 1 n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [apostolBernoulliPoly_def, pow_one, apostolKernel_one_neg_one,
    PowerSeries.derivAction_X_pow, Polynomial.bernoulli, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    _root_.bernoulliPowerSeries, PowerSeries.coeff_mk]
  congr 1
  have hfac : (k ! : ℚ) * (_root_.bernoulli k / (k ! : ℚ)) = _root_.bernoulli k := by
    have hne : (k ! : ℚ) ≠ 0 := by positivity
    field_simp
  rw [← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul, ← map_mul, hfac]
  congr 1
  ring

/-- Scalar classical Bernoulli specialization: `apostolBernoulli 1 (-1) 1 n x = B_n(x)`. -/
theorem apostolBernoulli_one_neg_one_one (n : ℕ) (x : R) :
    apostolBernoulli (1 : R) (-1) 1 n x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [apostolBernoulli_def, apostolBernoulliPoly_one_neg_one_one, Polynomial.eval_map_algebraMap]

private theorem egf_derivAction_eq (F : R⟦X⟧) (x : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ R (n ! : ℚ)⁻¹ * (PowerSeries.derivAction F (Polynomial.X ^ n)).eval x) =
      PowerSeries.rescale x (PowerSeries.exp R) * F := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.eval_derivAction_X_pow, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (by positivity), map_one, one_mul]

/-- Formal exponential generating function for `ApostolBernoulli.apostolBernoulli`. -/
theorem egf_apostolBernoulli (lam mu : R) (v : ℕ) (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * apostolBernoulli lam mu v n x) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) := by
  simpa only [apostolBernoulli_def, apostolBernoulliPoly_def, mul_comm] using
    egf_derivAction_eq (apostolKernel R lam mu ^ v) x

/-- Formal exponential generating function for `ApostolBernoulli.apostolBernoulliCos`. -/
theorem egf_apostolBernoulliCos (lam mu : R) (v : ℕ) (x z : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * apostolBernoulliCos lam mu v n x z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        PowerSeries.rescale z (PowerSeries.cos R) := by
  rw [show apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
      PowerSeries.rescale z (PowerSeries.cos R) =
      PowerSeries.rescale x (PowerSeries.exp R) *
        (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R)) by ring]
  simpa only [apostolBernoulliCos_def, apostolBernoulliCosPoly_def] using
    egf_derivAction_eq (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.cos R)) x

/-- Formal exponential generating function for `ApostolBernoulli.apostolBernoulliSin`. -/
theorem egf_apostolBernoulliSin (lam mu : R) (v : ℕ) (x z : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * apostolBernoulliSin lam mu v n x z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        PowerSeries.rescale z (PowerSeries.sin R) := by
  rw [show apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
      PowerSeries.rescale z (PowerSeries.sin R) =
      PowerSeries.rescale x (PowerSeries.exp R) *
        (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R)) by ring]
  simpa only [apostolBernoulliSin_def, apostolBernoulliSinPoly_def] using
    egf_derivAction_eq (apostolKernel R lam mu ^ v * PowerSeries.rescale z (PowerSeries.sin R)) x

/-- Formal exponential generating function for `ApostolBernoulli.paramApostolBernoulli`. -/
theorem egf_paramApostolBernoulli (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * paramApostolBernoulli U lam mu v n x y) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y := by
  rw [show apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y =
      PowerSeries.rescale x (PowerSeries.exp R) * (apostolKernel R lam mu ^ v * U y) by ring]
  simpa only [paramApostolBernoulli_def, paramApostolBernoulliPoly_def] using
    egf_derivAction_eq (apostolKernel R lam mu ^ v * U y) x

/-- Formal exponential generating function for `ApostolBernoulli.paramApostolBernoulliCos`. -/
theorem egf_paramApostolBernoulliCos (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * paramApostolBernoulliCos U lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y *
        PowerSeries.rescale z (PowerSeries.cos R) := by
  rw [show apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y *
      PowerSeries.rescale z (PowerSeries.cos R) =
      PowerSeries.rescale x (PowerSeries.exp R) *
        (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.cos R)) by ring]
  simpa only [paramApostolBernoulliCos_def, paramApostolBernoulliCosPoly_def] using
    egf_derivAction_eq
      (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.cos R)) x

/-- Formal exponential generating function for `ApostolBernoulli.paramApostolBernoulliSin`. -/
theorem egf_paramApostolBernoulliSin (U : R → R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * paramApostolBernoulliSin U lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y *
        PowerSeries.rescale z (PowerSeries.sin R) := by
  rw [show apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) * U y *
      PowerSeries.rescale z (PowerSeries.sin R) =
      PowerSeries.rescale x (PowerSeries.exp R) *
        (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.sin R)) by ring]
  simpa only [paramApostolBernoulliSin_def, paramApostolBernoulliSinPoly_def] using
    egf_derivAction_eq
      (apostolKernel R lam mu ^ v * U y * PowerSeries.rescale z (PowerSeries.sin R)) x

omit [Algebra ℚ R] in
/-- Operational evaluation of any polynomial in the Khan--Raza multiplicative operator
`khanRazaMulOp U` acting on `1` equals `PowerSeries.derivAction U p`, provided
`constantCoeff U = 1`. -/
theorem aeval_khanRazaMulOp_one {U : R⟦X⟧} (hU : PowerSeries.constantCoeff U = 1) (p : R[X]) :
    Polynomial.aeval (khanRazaMulOp U) p 1 = PowerSeries.derivAction U p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      LinearMap.smul_apply, map_pow, Polynomial.aeval_X, pow_apply_eq_iterate,
      iterate_khanRazaMulOp_one hU k, khanRazaPoly_def]

/-- Operational representation of the parametric generalized Apostol--Bernoulli polynomial:
when `constantCoeff U = 1`, `paramApostolBernoulliPoly U lam mu v n` equals
`Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliPoly lam mu v n) 1`. -/
theorem paramApostolBernoulliPoly_eq_aeval_khanRazaMulOp {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) (lam mu : R) (v n : ℕ) :
    paramApostolBernoulliPoly U lam mu v n =
      Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliPoly lam mu v n) 1 := by
  rw [aeval_khanRazaMulOp_one hU, apostolBernoulliPoly_def, ← PowerSeries.derivAction_mul,
    mul_comm U, paramApostolBernoulliPoly_def]

/-- Operational representation of the parametric cosine generalized Apostol--Bernoulli polynomial:
when `constantCoeff U = 1`, `paramApostolBernoulliCosPoly U lam mu z v n` equals
`Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliCosPoly lam mu z v n) 1`. -/
theorem paramApostolBernoulliCosPoly_eq_aeval_khanRazaMulOp {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliCosPoly U lam mu z v n =
      Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliCosPoly lam mu z v n) 1 := by
  rw [aeval_khanRazaMulOp_one hU, apostolBernoulliCosPoly_def, ← PowerSeries.derivAction_mul,
    paramApostolBernoulliCosPoly_def]
  congr 2
  ring

/-- Operational representation of the parametric sine generalized Apostol--Bernoulli polynomial:
when `constantCoeff U = 1`, `paramApostolBernoulliSinPoly U lam mu z v n` equals
`Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliSinPoly lam mu z v n) 1`. -/
theorem paramApostolBernoulliSinPoly_eq_aeval_khanRazaMulOp {U : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) (lam mu z : R) (v n : ℕ) :
    paramApostolBernoulliSinPoly U lam mu z v n =
      Polynomial.aeval (khanRazaMulOp U) (apostolBernoulliSinPoly lam mu z v n) 1 := by
  rw [aeval_khanRazaMulOp_one hU, apostolBernoulliSinPoly_def, ← PowerSeries.derivAction_mul,
    paramApostolBernoulliSinPoly_def]
  congr 2
  ring

omit [Algebra ℚ R] in
private theorem khanRazaDerivOp_derivAction_X_pow (F : R⟦X⟧) (n : ℕ) :
    khanRazaDerivOp R (PowerSeries.derivAction F (Polynomial.X ^ n)) =
      (n : R) • PowerSeries.derivAction F (Polynomial.X ^ (n - 1)) := by
  rw [khanRazaDerivOp_def, PowerSeries.derivAction_derivative]
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_X_pow_succ, ← Polynomial.smul_eq_C_mul, map_smul,
      Nat.add_one_sub_one, Nat.cast_add_one]

/-- Derivative quasi-monomiality for `ApostolBernoulli.paramApostolBernoulliPoly`. -/
theorem khanRazaDerivOp_paramApostolBernoulliPoly (U : R⟦X⟧) (lam mu : R) (v n : ℕ) :
    khanRazaDerivOp R (paramApostolBernoulliPoly U lam mu v n) =
      (n : R) • paramApostolBernoulliPoly U lam mu v (n - 1) := by
  simpa only [paramApostolBernoulliPoly_def] using
    khanRazaDerivOp_derivAction_X_pow (apostolKernel R lam mu ^ v * U) n

/-- Derivative quasi-monomiality for `ApostolBernoulli.paramApostolBernoulliCosPoly`. -/
theorem khanRazaDerivOp_paramApostolBernoulliCosPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    khanRazaDerivOp R (paramApostolBernoulliCosPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliCosPoly U lam mu z v (n - 1) := by
  simpa only [paramApostolBernoulliCosPoly_def] using
    khanRazaDerivOp_derivAction_X_pow
      (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.cos R)) n

/-- Derivative quasi-monomiality for `ApostolBernoulli.paramApostolBernoulliSinPoly`. -/
theorem khanRazaDerivOp_paramApostolBernoulliSinPoly (U : R⟦X⟧) (lam mu z : R) (v n : ℕ) :
    khanRazaDerivOp R (paramApostolBernoulliSinPoly U lam mu z v n) =
      (n : R) • paramApostolBernoulliSinPoly U lam mu z v (n - 1) := by
  simpa only [paramApostolBernoulliSinPoly_def] using
    khanRazaDerivOp_derivAction_X_pow
      (apostolKernel R lam mu ^ v * U * PowerSeries.rescale z (PowerSeries.sin R)) n

end Polynomials

end ApostolBernoulli

end Papers.arxiv_2110_09411
