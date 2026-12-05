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

public import Papers.arxiv_2110_09411.ApostolAnalysis

/-!
# Special Parametric Apostol--Bernoulli Polynomial Families (Section 5 Examples)

This module instantiates the parametric generalized Apostol--Bernoulli polynomials, operational
multiplicative and differential operators, formal exponential generating functions, and analytic
`HasSum` convergence theorems on four generating-series families:

1. **Gould--Hopper and Hermite--Kampé de Fériet**: $\mathcal{U}(y, t) = e^{y t^m}$ ($m \ge 1$).
2. **Hermite--Appell**: $\mathcal{U}(y, t) = \mathcal{A}(t) e^{y t^2}$.
3. **Truncated exponential**: $\mathcal{U}(y, t) = (1 - y t^m)^{-1}$ ($m \ge 1$).
4. **Miller--Lee** (extension): $\mathcal{U}(y, t) = (1 - t)^{m + 1}$.

It also formalizes counterexamples to the statement discrepancies in the Hermite--Appell
differential equations, together with joint intended-domain non-vacuity witnesses.

## Main declarations

* `ApostolBernoulli.gouldHopperSeries`, `ApostolBernoulli.gouldHopperPoly`,
  `ApostolBernoulli.gouldHopper`, `ApostolBernoulli.hermiteKampeDeFerietPoly`,
  `ApostolBernoulli.hermiteKampeDeFeriet`, `ApostolBernoulli.gouldHopper_eq_sum`:
  Gould--Hopper generating series and polynomials $H_n^{(m)}(x, y)$.
* `ApostolBernoulli.hermiteAppellSeries`, `ApostolBernoulli.hermiteAppellPoly`,
  `ApostolBernoulli.hermiteAppell`: Hermite--Appell generating series and polynomials.
* `ApostolBernoulli.millerLeeSeries`, `ApostolBernoulli.millerLeePoly`,
  `ApostolBernoulli.millerLee`: Miller--Lee generating series and polynomials.
* `ApostolBernoulli.truncExpSeries`, `ApostolBernoulli.truncExpPoly`,
  `ApostolBernoulli.truncExp`: truncated exponential generating series and polynomials.
* `ApostolBernoulli.gouldHopperApostolBernoulliCos`,
  `ApostolBernoulli.gouldHopperApostolBernoulliSin`,
  `ApostolBernoulli.hermiteApostolBernoulliCos`, `ApostolBernoulli.hermiteApostolBernoulliSin`,
  `ApostolBernoulli.gouldHopperApostolBernoulliCosMulOp`,
  `ApostolBernoulli.gouldHopperApostolBernoulliCosDiffOp`,
  `ApostolBernoulli.gouldHopperApostolBernoulliSinDiffOp`: Subsection 5.1 polynomials,
  operators, EGFs, and `HasSum` theorems.
* `ApostolBernoulli.hermiteAppellApostolBernoulliCos`,
  `ApostolBernoulli.hermiteAppellApostolBernoulliSin`,
  `ApostolBernoulli.hermiteAppellApostolBernoulliCosMulOp`,
  `ApostolBernoulli.hermiteAppellApostolBernoulliCosDiffOp`,
  `ApostolBernoulli.hermiteAppellApostolBernoulliSinDiffOp`,
  `ApostolBernoulli.hermiteAppell_paper_diffEq_ne_two`,
  `ApostolBernoulli.hermiteAppell_paper_diffEq_ne_logDeriv`,
  `ApostolBernoulli.hermiteAppell_sin_diffEq_cos_ne`: Subsection 5.2 polynomials, corrected
  operators, and differential-equation counterexamples.
* `ApostolBernoulli.millerLeeApostolBernoulliCos`,
  `ApostolBernoulli.millerLeeApostolBernoulliSin`,
  `ApostolBernoulli.millerLeeApostolBernoulliCosMulOp`,
  `ApostolBernoulli.millerLeeApostolBernoulliCosDiffOp`,
  `ApostolBernoulli.millerLeeApostolBernoulliSinDiffOp`,
  `ApostolBernoulli.millerLee_sin_diffEq_cos_ne`: Subsection 5.3 polynomials, operators, and
  sine-equation counterexample.
* `ApostolBernoulli.truncExpApostolBernoulliCos`,
  `ApostolBernoulli.truncExpApostolBernoulliSin`,
  `ApostolBernoulli.truncExpApostolBernoulliCosMulOp`,
  `ApostolBernoulli.truncExpApostolBernoulliCosDiffOp`,
  `ApostolBernoulli.truncExpApostolBernoulliSinDiffOp`: Subsection 5.4 polynomials, operators, and
  convergent generating series on $\|y t^m\| < 1$.
* `ApostolBernoulli.joint_witness_gouldHopper_hasSum`,
  `ApostolBernoulli.joint_witness_hermiteAppell_hasSum`,
  `ApostolBernoulli.joint_witness_truncExp_hasSum_real`,
  `ApostolBernoulli.joint_witness_mulOp_ne_zero`,
  `ApostolBernoulli.joint_witness_diffEq`: joint intended-domain non-vacuity witnesses.

## Source correspondence

Formalizes Section 5 (equations (5.1)--(5.4) and Subsections 5.1--5.3) of Z. Özat, B. Çekim,
C. Kızılateş, and F. Qi, *Parametric kinds of generalized Apostol--Bernoulli polynomials and their
properties*, arXiv:2110.09411v2:
* Preliminaries (items 1--3): `ApostolBernoulli.gouldHopper`,
  `ApostolBernoulli.hermiteKampeDeFeriet`, `ApostolBernoulli.hermiteAppell`,
  `ApostolBernoulli.truncExp` (plus `ApostolBernoulli.millerLee` as an extension).
* Subsection 5.1, eqs. (5.1)--(5.4): `ApostolBernoulli.gouldHopperApostolBernoulliCos`,
  `ApostolBernoulli.gouldHopperApostolBernoulliSin`,
  `ApostolBernoulli.hasSum_gouldHopperApostolBernoulliCos`,
  `ApostolBernoulli.hasSum_gouldHopperApostolBernoulliSin`,
  `ApostolBernoulli.gouldHopperApostolBernoulliCosMulOp_apply_eq_succ`,
  `ApostolBernoulli.gouldHopperApostolBernoulliCosDiffOp_apply`,
  `ApostolBernoulli.gouldHopperApostolBernoulliSinDiffOp_apply`,
  `ApostolBernoulli.hermiteApostolBernoulliCos`, `ApostolBernoulli.hermiteApostolBernoulliSin`.
* Subsection 5.2: `ApostolBernoulli.hermiteAppellApostolBernoulliCos`,
  `ApostolBernoulli.hermiteAppellApostolBernoulliSin`.
* Subsection 5.3 (Truncated exponential): `ApostolBernoulli.truncExpApostolBernoulliCos`,
  `ApostolBernoulli.truncExpApostolBernoulliSin` (plus `millerLeeApostolBernoulli*` as an
  extension), and their corresponding `hasSum_*`, `*MulOp_apply_eq_succ`, and `*DiffOp_apply`
  theorems.

## Formalization notes

* In Subsection 5.2, the stated differential equations write $y D_x^2$ instead of $2 y D_x^2$,
  omit the factor $D_x$ on $\mathcal{A}'(D_x)/\mathcal{A}(D_x)$, and write the cosine polynomial
  ${}_{{}_{\mathcal{H}}\mathcal{A}} B_{n}^{(c,v)}$ in the second equation instead of the
  sine polynomial ${}_{{}_{\mathcal{H}}\mathcal{A}} B_{n}^{(s,v)}$.
-/

@[expose] public section

open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_2110_09411

namespace ApostolBernoulli

section MillerLeeAndTruncExpSeries

variable (R : Type*) [CommRing R]

/-- Formal Miller--Lee generating series `(1 - X)^(m + 1)` in `R⟦X⟧`. -/
noncomputable def millerLeeSeries (m : ℕ) : R⟦X⟧ :=
  (1 - PowerSeries.X) ^ (m + 1)

/-- Formal truncated exponential generating series `(1 - y X^m)⁻¹` in `R⟦X⟧` (`1 ≤ m`). -/
noncomputable def truncExpSeries (m : ℕ) (y : R) : R⟦X⟧ :=
  Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m)

variable {R}

/-- Definitional expansion of `ApostolBernoulli.millerLeeSeries`. -/
theorem millerLeeSeries_def (m : ℕ) :
    millerLeeSeries R m = (1 - PowerSeries.X) ^ (m + 1) := rfl

/-- Constant coefficient of `ApostolBernoulli.millerLeeSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_millerLeeSeries (m : ℕ) :
    PowerSeries.constantCoeff (millerLeeSeries R m) = 1 := by
  simp [millerLeeSeries_def]

/-- `ApostolBernoulli.millerLeeSeries R m` is a unit in `R⟦X⟧`. -/
theorem isUnit_millerLeeSeries (m : ℕ) : IsUnit (millerLeeSeries R m) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Change of coefficients preserves `ApostolBernoulli.millerLeeSeries`. -/
@[simp]
theorem map_millerLeeSeries {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (millerLeeSeries R m) = millerLeeSeries S m := by
  simp [millerLeeSeries_def]

/-- Logarithmic derivative of `millerLeeSeries R m`. -/
theorem derivative_millerLeeSeries_mul_inv (m : ℕ) :
    d⁄dX (millerLeeSeries R m) * Ring.inverse (millerLeeSeries R m) =
      -(PowerSeries.C ((m : R) + 1) * Ring.inverse (1 - PowerSeries.X)) := by
  have h1X : IsUnit (1 - PowerSeries.X : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hM := isUnit_millerLeeSeries (R := R) m
  refine hM.mul_right_cancel ?_
  rw [mul_assoc, Ring.inverse_mul_cancel _ hM, mul_one, millerLeeSeries_def,
    PowerSeries.derivative_pow, Nat.add_one_sub_one, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_X, zero_sub, mul_neg_one, neg_mul]
  congr 1
  calc
    ((m + 1 : ℕ) : R⟦X⟧) * (1 - PowerSeries.X) ^ m
      = PowerSeries.C ((m : R) + 1) *
          ((Ring.inverse (1 - PowerSeries.X) * (1 - PowerSeries.X)) *
            (1 - PowerSeries.X) ^ m) := by
        rw [Ring.inverse_mul_cancel _ h1X, one_mul, map_add, map_natCast, map_one]
        push_cast; rfl
    _ = PowerSeries.C ((m : R) + 1) * Ring.inverse (1 - PowerSeries.X) *
          (1 - PowerSeries.X) ^ (m + 1) := by rw [pow_succ']; ring

/-- Definitional expansion of `ApostolBernoulli.truncExpSeries`. -/
theorem truncExpSeries_def (m : ℕ) (y : R) :
    truncExpSeries R m y = Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) := rfl

private theorem isUnit_one_sub_C_mul_X_pow {m : ℕ} (hm : 1 ≤ m) (y : R) :
    IsUnit (1 - PowerSeries.C y * PowerSeries.X ^ m) := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  rw [map_sub, PowerSeries.constantCoeff_one, map_mul, PowerSeries.constantCoeff_C,
    map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, sub_zero]
  exact isUnit_one

/-- Coefficient formula for `ApostolBernoulli.truncExpSeries` when `1 ≤ m`. -/
@[simp, grind =]
theorem coeff_truncExpSeries {m : ℕ} (hm : 1 ≤ m) (y : R) (k : ℕ) :
    PowerSeries.coeff k (truncExpSeries R m y) = if m ∣ k then y ^ (k / m) else 0 := by
  let G : R⟦X⟧ := PowerSeries.mk fun j ↦ if m ∣ j then y ^ (j / m) else 0
  have hGmul : G * (1 - PowerSeries.C y * PowerSeries.X ^ m) = 1 := by
    ext n
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, ← mul_assoc, mul_comm G (PowerSeries.C y),
      mul_assoc, PowerSeries.coeff_C_mul, mul_comm G, PowerSeries.coeff_X_pow_mul']
    by_cases hn : m ≤ n
    · have hn0 : n ≠ 0 := by omega
      rw [ite_eq_left hn, ite_eq_right hn0]
      simp only [G, PowerSeries.coeff_mk]
      by_cases hmn : m ∣ n
      · have hdiv : m ∣ n - m := Nat.dvd_sub hmn dvd_rfl
        have hq : n / m = (n - m) / m + 1 := by
          rcases hmn with ⟨q, rfl⟩
          cases q with
          | zero => simp at hn0
          | succ r =>
            have hs : m * (r + 1) - m = m * r := by rw [mul_add, mul_one, Nat.add_sub_cancel]
            rw [hs, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]
        rw [ite_eq_left hmn, ite_eq_left hdiv, hq, pow_succ', sub_self]
      · have hndiv : ¬ m ∣ n - m := fun ⟨r, hr⟩ ↦ hmn ⟨r + 1, by rw [mul_add, mul_one]; omega⟩
        rw [ite_eq_right hmn, ite_eq_right hndiv, mul_zero, sub_zero]
    · have hlt : n < m := not_le.mp hn
      rw [ite_eq_right hn, mul_zero, sub_zero]
      cases n with
      | zero => simp [G]
      | succ j => simp [G, Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hlt]
  have hu := isUnit_one_sub_C_mul_X_pow hm y
  have hEq : truncExpSeries R m y = G :=
    hu.mul_right_cancel (by rw [truncExpSeries_def, Ring.inverse_mul_cancel _ hu, hGmul])
  rw [hEq, PowerSeries.coeff_mk]

/-- Constant coefficient of `ApostolBernoulli.truncExpSeries` is `1` when `1 ≤ m`. -/
@[simp, grind =]
theorem constantCoeff_truncExpSeries {m : ℕ} (hm : 1 ≤ m) (y : R) :
    PowerSeries.constantCoeff (truncExpSeries R m y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_truncExpSeries hm]; simp

/-- `ApostolBernoulli.truncExpSeries R m y` is a unit in `R⟦X⟧` when `1 ≤ m`. -/
theorem isUnit_truncExpSeries {m : ℕ} (hm : 1 ≤ m) (y : R) : IsUnit (truncExpSeries R m y) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hm])

/-- Change of coefficients preserves `ApostolBernoulli.truncExpSeries` when `1 ≤ m`. -/
@[simp]
theorem map_truncExpSeries {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} (hm : 1 ≤ m) (y : R) :
    PowerSeries.map f (truncExpSeries R m y) = truncExpSeries S m (f y) := by
  ext k; rw [PowerSeries.coeff_map, coeff_truncExpSeries hm, coeff_truncExpSeries hm]
  split_ifs <;> simp

/-- Logarithmic derivative of `truncExpSeries R m y` when `1 ≤ m`. -/
theorem derivative_truncExpSeries_mul_inv {m : ℕ} (hm : 1 ≤ m) (y : R) :
    d⁄dX (truncExpSeries R m y) * Ring.inverse (truncExpSeries R m y) =
      PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) *
        Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) := by
  set D : R⟦X⟧ := 1 - PowerSeries.C y * PowerSeries.X ^ m
  have hD := isUnit_one_sub_C_mul_X_pow hm y
  have hT := isUnit_truncExpSeries hm y
  have hinvT : Ring.inverse (truncExpSeries R m y) = D := hT.mul_left_cancel
    (by rw [Ring.mul_inverse_cancel _ hT, truncExpSeries_def, Ring.inverse_mul_cancel _ hD])
  have hderiv : d⁄dX (truncExpSeries R m y * D) = 0 := by
    rw [truncExpSeries_def, Ring.inverse_mul_cancel _ hD, PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hderiv
  have hdD : d⁄dX D = -(PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1)) := by
    dsimp [D]
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, map_mul, map_natCast]
    ring
  rw [hdD, mul_neg] at hderiv
  have hsolve : d⁄dX (truncExpSeries R m y) * D =
      truncExpSeries R m y * (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1)) := by
    linear_combination hderiv
  rw [hinvT, hsolve, truncExpSeries_def]; ring

end MillerLeeAndTruncExpSeries

section SpecialSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal Gould--Hopper generating series `exp(y t^m)` in `R⟦X⟧` (intended for `1 ≤ m`). -/
def gouldHopperSeries (m : ℕ) (y : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦
    if m ∣ k then y ^ (k / m) * algebraMap ℚ R (1 / ((k / m)! : ℚ)) else 0

variable {R}

/-- Definitional expansion of `ApostolBernoulli.gouldHopperSeries`. -/
theorem gouldHopperSeries_def (m : ℕ) (y : R) :
    gouldHopperSeries R m y =
      PowerSeries.mk fun k ↦
        if m ∣ k then y ^ (k / m) * algebraMap ℚ R (1 / ((k / m)! : ℚ)) else 0 := rfl

/-- The `k`-th coefficient of `ApostolBernoulli.gouldHopperSeries`. -/
@[simp, grind =]
theorem coeff_gouldHopperSeries (m : ℕ) (y : R) (k : ℕ) :
    PowerSeries.coeff k (gouldHopperSeries R m y) =
      if m ∣ k then y ^ (k / m) * algebraMap ℚ R (1 / ((k / m)! : ℚ)) else 0 :=
  PowerSeries.coeff_mk _ _

/-- The constant coefficient of `ApostolBernoulli.gouldHopperSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_gouldHopperSeries (m : ℕ) (y : R) :
    PowerSeries.constantCoeff (gouldHopperSeries R m y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gouldHopperSeries]; simp

/-- `ApostolBernoulli.gouldHopperSeries R m y` is a unit in `R⟦X⟧`. -/
theorem isUnit_gouldHopperSeries (m : ℕ) (y : R) : IsUnit (gouldHopperSeries R m y) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Change of coefficients preserves `ApostolBernoulli.gouldHopperSeries`. -/
@[simp]
theorem map_gouldHopperSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (m : ℕ)
    (y : R) :
    PowerSeries.map f (gouldHopperSeries R m y) = gouldHopperSeries S m (f y) := by
  ext k; simp [apply_ite f, RingHom.map_rat_algebraMap]

private theorem nat_sub_eq_of_add_one_eq_mul_succ {m n k : ℕ} (hm : 1 ≤ m)
    (hq : n + 1 = m * (k + 1)) : m - 1 ≤ n ∧ n - (m - 1) = m * k := by
  have h1 : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
  rw [mul_add, mul_one] at hq h1; omega

/-- Formal derivative of `gouldHopperSeries R m y` for `1 ≤ m`. -/
theorem derivative_gouldHopperSeries {m : ℕ} (hm : 1 ≤ m) (y : R) :
    d⁄dX (gouldHopperSeries R m y) =
      PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) * gouldHopperSeries R m y := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_gouldHopperSeries, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  by_cases hmn : m ∣ n + 1
  · rcases hmn with ⟨q, hq⟩
    cases q with
    | zero => simp at hq
    | succ k =>
      obtain ⟨hge, hsub⟩ := nat_sub_eq_of_add_one_eq_mul_succ hm hq
      have hdiv1 : m ∣ n + 1 := ⟨k + 1, hq⟩
      have hdiv2 : m ∣ n - (m - 1) := ⟨k, hsub⟩
      rw [ite_eq_left hdiv1, ite_eq_left hge, coeff_gouldHopperSeries, ite_eq_left hdiv2, hq,
        hsub, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]
      have hcast : ((n : R) + 1) = (m : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by
        have hc := congrArg (Nat.cast (R := R)) hq
        push_cast at hc; simpa [map_natCast] using hc
      have hrat : ((k + 1 : ℕ) : ℚ) * (1 / ((k + 1)! : ℚ)) = 1 / (k ! : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : (k ! : ℚ) ≠ 0 := by positivity
        field_simp
      rw [pow_succ, hcast]
      calc
        (y ^ k * y * algebraMap ℚ R (1 / ((k + 1)! : ℚ))) *
            ((m : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ))
          = (m : R) * y * y ^ k *
              algebraMap ℚ R (((k + 1 : ℕ) : ℚ) * (1 / ((k + 1)! : ℚ))) := by
            rw [map_mul]; ring
        _ = (m : R) * y * (y ^ k * algebraMap ℚ R (1 / (k ! : ℚ))) := by rw [hrat]; ring
  · rw [ite_eq_right hmn, zero_mul]
    by_cases hge : m - 1 ≤ n
    · have hndiv : ¬ m ∣ n - (m - 1) := fun ⟨k, hk⟩ ↦ hmn ⟨k + 1, by rw [mul_add, mul_one]; omega⟩
      rw [ite_eq_left hge, coeff_gouldHopperSeries, ite_eq_right hndiv, mul_zero]
    · rw [ite_eq_right hge, mul_zero]

/-- Logarithmic derivative of `gouldHopperSeries R m y` for `1 ≤ m`. -/
theorem derivative_gouldHopperSeries_mul_inv {m : ℕ} (hm : 1 ≤ m) (y : R) :
    d⁄dX (gouldHopperSeries R m y) * Ring.inverse (gouldHopperSeries R m y) =
      PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) := by
  rw [derivative_gouldHopperSeries hm y, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_gouldHopperSeries m y), mul_one]

/-- The Gould--Hopper polynomial `H_n^{(m)}(X, y)` in `R[X]`. -/
noncomputable def gouldHopperPoly (m n : ℕ) (y : R) : R[X] :=
  khanRazaPoly (gouldHopperSeries R m y) n

/-- Scalar evaluation `H_n^{(m)}(x, y)` of the Gould--Hopper polynomial. -/
noncomputable def gouldHopper (m n : ℕ) (x y : R) : R :=
  khanRaza (gouldHopperSeries R m) n x y

/-- The Hermite--Kampé de Fériet polynomial `H_n(X, y) = H_n^{(2)}(X, y)` in `R[X]`. -/
noncomputable def hermiteKampeDeFerietPoly (n : ℕ) (y : R) : R[X] := gouldHopperPoly 2 n y

/-- Scalar evaluation `H_n(x, y) = H_n^{(2)}(x, y)` of the Hermite--Kampé de Fériet
polynomial. -/
noncomputable def hermiteKampeDeFeriet (n : ℕ) (x y : R) : R := gouldHopper 2 n x y

/-- Definitional expansion of `ApostolBernoulli.gouldHopperPoly`. -/
theorem gouldHopperPoly_def (m n : ℕ) (y : R) :
    gouldHopperPoly m n y = khanRazaPoly (gouldHopperSeries R m y) n := rfl

/-- Definitional expansion of `ApostolBernoulli.gouldHopper`. -/
theorem gouldHopper_def (m n : ℕ) (x y : R) :
    gouldHopper m n x y = khanRaza (gouldHopperSeries R m) n x y := rfl

/-- Formal exponential generating function for `ApostolBernoulli.gouldHopper`. -/
theorem egf_gouldHopper (m : ℕ) (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * gouldHopper m n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * gouldHopperSeries R m y :=
  khanRaza_coeff_series (gouldHopperSeries R m) x y

/-- Closed-form sum for the Gould--Hopper polynomial `H_n^{(m)}(x, y)` when `1 ≤ m`. -/
theorem gouldHopper_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x y : R) :
    gouldHopper m n x y =
      ∑ r ∈ Finset.range (n / m + 1),
        algebraMap ℚ R ((n ! : ℚ) / ((r ! : ℚ) * ((n - m * r)! : ℚ))) *
          x ^ (n - m * r) * y ^ r := by
  rw [gouldHopper_def, khanRaza_def, khanRazaPoly_def, PowerSeries.derivAction_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    coeff_gouldHopperSeries]
  have hsplit : (∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
        if m ∣ k then y ^ (k / m) * algebraMap ℚ R (1 / ((k / m)! : ℚ)) else 0) *
        x ^ (n - k)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (m ∣ ·),
        algebraMap ℚ R ((n ! : ℚ) / (((k / m)! : ℚ) * ((n - k)! : ℚ))) *
          x ^ (n - k) * y ^ (k / m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hmk : m ∣ k
    · rw [ite_eq_left hmk, ite_eq_left hmk]
      have hchoose : ((n.choose k : ℚ) * (k ! : ℚ)) * ((n - k)! : ℚ) = (n ! : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      have hrat : (n.choose k : ℚ) * ((k ! : ℚ) * (1 / ((k / m)! : ℚ))) =
          (n ! : ℚ) / (((k / m)! : ℚ) * ((n - k)! : ℚ)) := by
        have h1 : ((k / m)! : ℚ) ≠ 0 := by positivity
        have h2 : ((n - k)! : ℚ) ≠ 0 := by positivity
        field_simp; exact hchoose
      calc
        (n.choose k : R) * (algebraMap ℚ R (k ! : ℚ) *
            (y ^ (k / m) * algebraMap ℚ R (1 / ((k / m)! : ℚ)))) * x ^ (n - k)
          = algebraMap ℚ R ((n.choose k : ℚ) * ((k ! : ℚ) * (1 / ((k / m)! : ℚ)))) *
              x ^ (n - k) * y ^ (k / m) := by simp only [map_mul, map_natCast]; ring
        _ = algebraMap ℚ R ((n ! : ℚ) / (((k / m)! : ℚ) * ((n - k)! : ℚ))) *
              x ^ (n - k) * y ^ (k / m) := by rw [hrat]
    · simp [hmk]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun r _ ↦ m * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range]
    have hr_le : r ≤ n / m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact ⟨Nat.lt_succ_of_le (le_trans (Nat.mul_le_mul_left m hr_le) (Nat.mul_div_le n m)),
      dvd_mul_right m r⟩
  · exact fun _ _ _ _ h ↦ Nat.mul_left_cancel hm h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk.2 with ⟨r, rfl⟩
    refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
    exact (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using Nat.lt_succ_iff.mp hk.1)
  · intro r _; rw [Nat.mul_div_right r hm]

/-- The Hermite--Appell generating series `A(X) * exp(y X^2)` in `R⟦X⟧`. -/
noncomputable def hermiteAppellSeries (A : R⟦X⟧) (y : R) : R⟦X⟧ :=
  A * gouldHopperSeries R 2 y

/-- The Hermite--Appell polynomial `{}_H A_n(X, y)` in `R[X]`. -/
noncomputable def hermiteAppellPoly (A : R⟦X⟧) (n : ℕ) (y : R) : R[X] :=
  khanRazaPoly (hermiteAppellSeries A y) n

/-- Scalar evaluation `{}_H A_n(x, y)` of the Hermite--Appell polynomial. -/
noncomputable def hermiteAppell (A : R⟦X⟧) (n : ℕ) (x y : R) : R :=
  khanRaza (hermiteAppellSeries A) n x y

/-- Definitional expansion of `ApostolBernoulli.hermiteAppellSeries`. -/
theorem hermiteAppellSeries_def (A : R⟦X⟧) (y : R) :
    hermiteAppellSeries A y = A * gouldHopperSeries R 2 y := rfl

/-- Constant coefficient of `ApostolBernoulli.hermiteAppellSeries`. -/
@[simp, grind =]
theorem constantCoeff_hermiteAppellSeries (A : R⟦X⟧) (y : R) :
    PowerSeries.constantCoeff (hermiteAppellSeries A y) = PowerSeries.constantCoeff A := by
  rw [hermiteAppellSeries_def, map_mul, constantCoeff_gouldHopperSeries, mul_one]

/-- Formal exponential generating function for `ApostolBernoulli.hermiteAppell`. -/
theorem egf_hermiteAppell (A : R⟦X⟧) (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * hermiteAppell A n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * hermiteAppellSeries A y :=
  khanRaza_coeff_series (hermiteAppellSeries A) x y

/-- Logarithmic derivative of `hermiteAppellSeries A y` when `IsUnit (constantCoeff A)`. -/
theorem derivative_hermiteAppellSeries_mul_inv {A : R⟦X⟧}
    (hA : IsUnit (PowerSeries.constantCoeff A)) (y : R) :
    d⁄dX (hermiteAppellSeries A y) * Ring.inverse (hermiteAppellSeries A y) =
      PowerSeries.C (2 * y) * PowerSeries.X + d⁄dX A * Ring.inverse A := by
  set G := gouldHopperSeries R 2 y
  have hAu : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr hA
  have hAG : IsUnit (A * G) := hAu.mul (isUnit_gouldHopperSeries 2 y)
  refine hAG.mul_right_cancel ?_
  rw [hermiteAppellSeries_def, mul_assoc, Ring.inverse_mul_cancel _ hAG, mul_one]
  change d⁄dX (A * G) = (PowerSeries.C (2 * y) * PowerSeries.X + d⁄dX A * Ring.inverse A) * (A * G)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
  have hdG : d⁄dX G = PowerSeries.C (2 * y) * PowerSeries.X * G := by
    simpa [G] using derivative_gouldHopperSeries (R := R) (m := 2) (by decide) y
  have h1 : (PowerSeries.C (2 * y) * PowerSeries.X) * (A * G) = A * d⁄dX G := by rw [hdG]; ring
  have h2 : (d⁄dX A * Ring.inverse A) * (A * G) = d⁄dX A * G := by
    calc
      (d⁄dX A * Ring.inverse A) * (A * G) = d⁄dX A * (Ring.inverse A * A) * G := by ring
      _ = d⁄dX A * G := by rw [Ring.inverse_mul_cancel _ hAu, mul_one]
  rw [h1, h2]; ring

/-- The Miller--Lee polynomial `G_n^{(m)}(X)` in `R[X]`. -/
noncomputable def millerLeePoly (m n : ℕ) : R[X] := khanRazaPoly (millerLeeSeries R m) n

/-- Scalar evaluation `G_n^{(m)}(x)` of the Miller--Lee polynomial. -/
noncomputable def millerLee (m n : ℕ) (x : R) : R :=
  khanRaza (fun _ ↦ millerLeeSeries R m) n x 0

/-- Formal exponential generating function for `ApostolBernoulli.millerLee`. -/
theorem egf_millerLee (m : ℕ) (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * millerLee m n x) =
      PowerSeries.rescale x (PowerSeries.exp R) * millerLeeSeries R m :=
  khanRaza_coeff_series (fun _ ↦ millerLeeSeries R m) x 0

/-- The truncated exponential polynomial `e_n^{(m)}(X, y)` in `R[X]`. -/
noncomputable def truncExpPoly (m n : ℕ) (y : R) : R[X] :=
  khanRazaPoly (truncExpSeries R m y) n

/-- Scalar evaluation `e_n^{(m)}(x, y)` of the truncated exponential polynomial. -/
noncomputable def truncExp (m n : ℕ) (x y : R) : R :=
  khanRaza (truncExpSeries R m) n x y

/-- Formal exponential generating function for `ApostolBernoulli.truncExp`. -/
theorem egf_truncExp (m : ℕ) (x y : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * truncExp m n x y) =
      PowerSeries.rescale x (PowerSeries.exp R) * truncExpSeries R m y :=
  khanRaza_coeff_series (truncExpSeries R m) x y

end SpecialSeries

section AnalyticSpecialSeries

private theorem hasSum_and_summable_ofReal {F : ℝ⟦X⟧} {u t : ℝ}
    (hc : HasSum (fun k ↦ PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom F) * (t : ℂ) ^ k)
        (u : ℂ) ∧
      Summable (fun k ↦
        ‖PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom F) * (t : ℂ) ^ k‖)) :
    HasSum (fun k ↦ PowerSeries.coeff k F * t ^ k) u ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k F * t ^ k‖) := by
  have hterm : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom F) * (t : ℂ) ^ k =
        ((PowerSeries.coeff k F * t ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [PowerSeries.coeff_map]; push_cast; rfl
  refine ⟨?_, hc.2.congr fun k ↦ by rw [hterm k, Complex.norm_real]⟩
  rw [← Complex.hasSum_ofReal]
  exact hc.1.congr_fun fun k ↦ (hterm k).symm

private theorem hasSum_and_summable_gouldHopperSeries {m : ℕ} (hm : 1 ≤ m) (y t : ℂ) :
    HasSum (fun k ↦ PowerSeries.coeff k (gouldHopperSeries ℂ m y) * t ^ k)
        (Complex.exp (y * t ^ m)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (gouldHopperSeries ℂ m y) * t ^ k‖) := by
  have hinj : Function.Injective (fun r : ℕ ↦ m * r) :=
    mul_right_injective₀ (by omega : m ≠ 0)
  have hsupp : ∀ k ∉ Set.range (fun r : ℕ ↦ m * r),
      PowerSeries.coeff k (gouldHopperSeries ℂ m y) * t ^ k = 0 := fun k hk ↦ by
    have hndiv : ¬ m ∣ k := fun ⟨r, hr⟩ ↦ hk ⟨r, hr.symm⟩
    simp [hndiv]
  refine ⟨(hinj.hasSum_iff hsupp).mp ?_, (hinj.summable_iff fun k hk ↦ ?_).mp ?_⟩
  · refine (PowerSeries.hasSum_coeff_exp_mul_pow (y * t ^ m)).congr_fun fun r ↦ ?_
    simp only [Function.comp_apply, coeff_gouldHopperSeries, ite_eq_left (dvd_mul_right m r),
      Nat.mul_div_right r hm, PowerSeries.coeff_exp, eq_ratCast, one_div, mul_pow, pow_mul]
    ring
  · rw [hsupp k hk, norm_zero]
  · refine (Real.summable_pow_div_factorial ‖y * t ^ m‖).congr fun r ↦ ?_
    simp only [Function.comp_apply, coeff_gouldHopperSeries, ite_eq_left (dvd_mul_right m r),
      Nat.mul_div_right r hm, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, one_div, norm_mul,
      norm_pow, norm_inv, Complex.norm_natCast, pow_mul]
    ring

private theorem hasSum_and_summable_gouldHopperSeries_real {m : ℕ} (hm : 1 ≤ m) (y t : ℝ) :
    HasSum (fun k ↦ PowerSeries.coeff k (gouldHopperSeries ℝ m y) * t ^ k)
        (Real.exp (y * t ^ m)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (gouldHopperSeries ℝ m y) * t ^ k‖) := by
  refine hasSum_and_summable_ofReal ?_
  have hmap : PowerSeries.map Complex.ofRealHom (gouldHopperSeries ℝ m y) =
      gouldHopperSeries ℂ m (y : ℂ) := map_gouldHopperSeries Complex.ofRealHom m y
  rw [hmap, Complex.ofReal_exp]
  simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
    hasSum_and_summable_gouldHopperSeries hm (y : ℂ) (t : ℂ)

private theorem hasSum_and_summable_millerLeeSeries (m : ℕ) (t : ℂ) :
    HasSum (fun k ↦ PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k) ((1 - t) ^ (m + 1)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k‖) := by
  let p : ℂ[X] := (1 - Polynomial.X) ^ (m + 1)
  have hp_coe : (p : ℂ⟦X⟧) = millerLeeSeries ℂ m := by simp [p, millerLeeSeries_def]
  have hp_deg : p.natDegree < m + 2 := by
    have h1 : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by compute_degree!
    have hpow : p.natDegree ≤ m + 1 :=
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)).trans_eq (mul_one _)
    omega
  have hzero : ∀ k ∉ Finset.range (m + 2),
      PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [← hp_coe, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      zero_mul]
  refine ⟨?_, summable_of_ne_finset_zero fun k hk ↦ by rw [hzero k hk, norm_zero]⟩
  have hev : (∑' k, PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k) =
      ∑ k ∈ Finset.range (m + 2), PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k :=
    tsum_eq_sum hzero
  have heval : (∑ k ∈ Finset.range (m + 2),
      PowerSeries.coeff k (millerLeeSeries ℂ m) * t ^ k) = (1 - t) ^ (m + 1) := by
    have hp := (Polynomial.eval_eq_sum_range' hp_deg t).symm
    have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (millerLeeSeries ℂ m) = p.coeff k := fun k ↦ by
      rw [← hp_coe, Polynomial.coeff_coe]
    simpa [p, hcoeff] using hp
  rw [← heval, ← hev]
  exact (summable_of_ne_finset_zero hzero).hasSum

private theorem hasSum_and_summable_millerLeeSeries_real (m : ℕ) (t : ℝ) :
    HasSum (fun k ↦ PowerSeries.coeff k (millerLeeSeries ℝ m) * t ^ k) ((1 - t) ^ (m + 1)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (millerLeeSeries ℝ m) * t ^ k‖) := by
  refine hasSum_and_summable_ofReal ?_
  rw [map_millerLeeSeries]
  simpa using hasSum_and_summable_millerLeeSeries m (t : ℂ)

private theorem hasSum_and_summable_truncExpSeries {m : ℕ} (hm : 1 ≤ m) {y t : ℂ}
    (ht : ‖y * t ^ m‖ < 1) :
    HasSum (fun k ↦ PowerSeries.coeff k (truncExpSeries ℂ m y) * t ^ k) (1 / (1 - y * t ^ m)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (truncExpSeries ℂ m y) * t ^ k‖) := by
  have hinj : Function.Injective (fun r : ℕ ↦ m * r) :=
    mul_right_injective₀ (by omega : m ≠ 0)
  have hsupp : ∀ k ∉ Set.range (fun r : ℕ ↦ m * r),
      PowerSeries.coeff k (truncExpSeries ℂ m y) * t ^ k = 0 := fun k hk ↦ by
    have hndiv : ¬ m ∣ k := fun ⟨r, hr⟩ ↦ hk ⟨r, hr.symm⟩
    simp [hm, hndiv]
  refine ⟨(hinj.hasSum_iff hsupp).mp ?_, (hinj.summable_iff fun k hk ↦ ?_).mp ?_⟩
  · rw [one_div]
    refine (hasSum_geometric_of_norm_lt_one ht).congr_fun fun r ↦ ?_
    simp only [Function.comp_apply, coeff_truncExpSeries hm, ite_eq_left (dvd_mul_right m r),
      Nat.mul_div_right r hm, mul_pow, pow_mul]
  · rw [hsupp k hk, norm_zero]
  · refine (summable_norm_geometric_of_norm_lt_one ht).congr fun r ↦ ?_
    simp only [Function.comp_apply, coeff_truncExpSeries hm, ite_eq_left (dvd_mul_right m r),
      Nat.mul_div_right r hm, mul_pow, pow_mul]

private theorem hasSum_and_summable_truncExpSeries_real {m : ℕ} (hm : 1 ≤ m) {y t : ℝ}
    (ht : ‖y * t ^ m‖ < 1) :
    HasSum (fun k ↦ PowerSeries.coeff k (truncExpSeries ℝ m y) * t ^ k) (1 / (1 - y * t ^ m)) ∧
      Summable (fun k ↦ ‖PowerSeries.coeff k (truncExpSeries ℝ m y) * t ^ k‖) := by
  refine hasSum_and_summable_ofReal ?_
  have htC : ‖(y : ℂ) * (t : ℂ) ^ m‖ < 1 := by
    have heq : (y : ℂ) * (t : ℂ) ^ m = ((y * t ^ m : ℝ) : ℂ) := by push_cast; rfl
    rwa [heq, Complex.norm_real]
  rw [map_truncExpSeries _ hm]
  simpa using hasSum_and_summable_truncExpSeries hm htC

private theorem hasSum_and_summable_mul_generic {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {F G : R⟦X⟧} {valF valG t : R}
    (hF : HasSum (fun n ↦ PowerSeries.coeff n F * t ^ n) valF)
    (hFnorm : Summable (fun n ↦ ‖PowerSeries.coeff n F * t ^ n‖))
    (hG : HasSum (fun n ↦ PowerSeries.coeff n G * t ^ n) valG)
    (hGnorm : Summable (fun n ↦ ‖PowerSeries.coeff n G * t ^ n‖)) :
    HasSum (fun n ↦ PowerSeries.coeff n (F * G) * t ^ n) (valF * valG) ∧
      Summable (fun n ↦ ‖PowerSeries.coeff n (F * G) * t ^ n‖) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm hFnorm hGnorm
  rw [hF.tsum_eq, hG.tsum_eq] at hprod
  have hcoeff : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k F * t ^ k) * (PowerSeries.coeff (n - k) G * t ^ (n - k))) =
        PowerSeries.coeff n (F * G) * t ^ n := fun n ↦ by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
    calc
      (PowerSeries.coeff k F * t ^ k) * (PowerSeries.coeff (n - k) G * t ^ (n - k))
        = (PowerSeries.coeff k F * PowerSeries.coeff (n - k) G) * (t ^ k * t ^ (n - k)) := by ring
      _ = PowerSeries.coeff k F * PowerSeries.coeff (n - k) G * t ^ n := by rw [hpow]
  exact ⟨hprod.congr_fun fun n ↦ (hcoeff n).symm,
    (summable_norm_sum_mul_range_of_summable_norm hFnorm hGnorm).congr fun n ↦ by rw [hcoeff n]⟩

end AnalyticSpecialSeries

section GouldHopperApostolBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Gould--Hopper--Apostol--Bernoulli cosine polynomial in `R[X]`. -/
noncomputable def gouldHopperApostolBernoulliCosPoly (m : ℕ) (lam mu y z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliCosPoly (gouldHopperSeries R m y) lam mu z v n

/-- Gould--Hopper--Apostol--Bernoulli sine polynomial in `R[X]`. -/
noncomputable def gouldHopperApostolBernoulliSinPoly (m : ℕ) (lam mu y z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliSinPoly (gouldHopperSeries R m y) lam mu z v n

/-- Scalar Gould--Hopper--Apostol--Bernoulli cosine polynomial (equation (5.1)). -/
noncomputable def gouldHopperApostolBernoulliCos (m : ℕ) (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  paramApostolBernoulliCos (gouldHopperSeries R m) lam mu v n x y z

/-- Scalar Gould--Hopper--Apostol--Bernoulli sine polynomial (equation (5.2)). -/
noncomputable def gouldHopperApostolBernoulliSin (m : ℕ) (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  paramApostolBernoulliSin (gouldHopperSeries R m) lam mu v n x y z

/-- Hermite--Kampé de Fériet--Apostol--Bernoulli cosine polynomial (`m = 2`). -/
noncomputable def hermiteApostolBernoulliCos (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  gouldHopperApostolBernoulliCos 2 lam mu v n x y z

/-- Hermite--Kampé de Fériet--Apostol--Bernoulli sine polynomial (`m = 2`). -/
noncomputable def hermiteApostolBernoulliSin (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  gouldHopperApostolBernoulliSin 2 lam mu v n x y z

/-- Formal exponential generating function for `gouldHopperApostolBernoulliCos`. -/
theorem egf_gouldHopperApostolBernoulliCos (m : ℕ) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * gouldHopperApostolBernoulliCos m lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        gouldHopperSeries R m y * PowerSeries.rescale z (PowerSeries.cos R) :=
  egf_paramApostolBernoulliCos (gouldHopperSeries R m) lam mu v x y z

/-- Formal exponential generating function for `gouldHopperApostolBernoulliSin`. -/
theorem egf_gouldHopperApostolBernoulliSin (m : ℕ) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * gouldHopperApostolBernoulliSin m lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        gouldHopperSeries R m y * PowerSeries.rescale z (PowerSeries.sin R) :=
  egf_paramApostolBernoulliSin (gouldHopperSeries R m) lam mu v x y z

/-- Multiplicative raising operator for `gouldHopperApostolBernoulliCosPoly` (equation (5.3)). -/
noncomputable def gouldHopperApostolBernoulliCosMulOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Multiplicative quasi-monomiality for `gouldHopperApostolBernoulliCosPoly` (equation (5.3)). -/
theorem gouldHopperApostolBernoulliCosMulOp_apply_eq_succ {m : ℕ} (hm : 1 ≤ m) {lam mu : R}
    {v : ℕ} (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (n : ℕ) :
    gouldHopperApostolBernoulliCosMulOp m lam mu y z v
        (gouldHopperApostolBernoulliCosPoly m lam mu y z v n) =
      gouldHopperApostolBernoulliCosPoly m lam mu y z v (n + 1) := by
  have hop : gouldHopperApostolBernoulliCosMulOp m lam mu y z v =
      paramApostolBernoulliCosMulOp (gouldHopperSeries R m y) lam mu z v := by
    rw [gouldHopperApostolBernoulliCosMulOp, paramApostolBernoulliCosMulOp_def,
      derivative_gouldHopperSeries_mul_inv hm y]
  rw [hop, gouldHopperApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosMulOp_apply_eq_succ (by simp) hv z n

/-- Differential operator for `gouldHopperApostolBernoulliCosPoly`. -/
noncomputable def gouldHopperApostolBernoulliCosDiffOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m +
        v • apostolLogDerivSeries R lam mu -
        PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Differential operator for `gouldHopperApostolBernoulliSinPoly` (equation (5.8)). -/
noncomputable def gouldHopperApostolBernoulliSinDiffOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m +
        v • apostolLogDerivSeries R lam mu +
        PowerSeries.zCotMulSeries R z)

/-- Differential equation for `gouldHopperApostolBernoulliCosPoly` when `1 ≤ m`. -/
theorem gouldHopperApostolBernoulliCosDiffOp_apply {m : ℕ} (hm : 1 ≤ m) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    gouldHopperApostolBernoulliCosDiffOp m lam mu y z v
        (gouldHopperApostolBernoulliCosPoly m lam mu y z v n) =
      (n : R) • gouldHopperApostolBernoulliCosPoly m lam mu y z v n := by
  have hop : gouldHopperApostolBernoulliCosDiffOp m lam mu y z v =
      paramApostolBernoulliCosDiffOp (gouldHopperSeries R m y) lam mu z v := by
    rw [gouldHopperApostolBernoulliCosDiffOp, paramApostolBernoulliCosDiffOp_def,
      derivative_gouldHopperSeries_mul_inv hm y, mul_assoc (PowerSeries.C ((m : R) * y)),
      ← pow_succ, Nat.sub_add_cancel hm]
  rw [hop, gouldHopperApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosDiffOp_apply (by simp) hlam z v n

/-- Differential equation for `gouldHopperApostolBernoulliSinPoly` (equation (5.8)) when
`1 ≤ m`. -/
theorem gouldHopperApostolBernoulliSinDiffOp_apply {m : ℕ} (hm : 1 ≤ m) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    gouldHopperApostolBernoulliSinDiffOp m lam mu y z v
        (gouldHopperApostolBernoulliSinPoly m lam mu y z v n) =
      (n : R) • gouldHopperApostolBernoulliSinPoly m lam mu y z v n := by
  have hop : gouldHopperApostolBernoulliSinDiffOp m lam mu y z v =
      paramApostolBernoulliSinDiffOp (gouldHopperSeries R m y) lam mu z v := by
    rw [gouldHopperApostolBernoulliSinDiffOp, paramApostolBernoulliSinDiffOp_def,
      derivative_gouldHopperSeries_mul_inv hm y, mul_assoc (PowerSeries.C ((m : R) * y)),
      ← pow_succ, Nat.sub_add_cancel hm]
  rw [hop, gouldHopperApostolBernoulliSinPoly]
  exact paramApostolBernoulliSinDiffOp_apply (by simp) hlam z v n

/-- Analytic generating function for `gouldHopperApostolBernoulliCos` over `ℂ` (equation (5.1)). -/
theorem hasSum_gouldHopperApostolBernoulliCos {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ) :
    HasSum (fun n ↦ gouldHopperApostolBernoulliCos m lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ m) * Complex.cos (z * t)) := by
  have hc := hasSum_and_summable_gouldHopperSeries hm y t
  have h := hasSum_paramApostolBernoulliCos (gouldHopperSeries ℂ m) hlam ht v x y z hc.1 hc.2
  simpa only [gouldHopperApostolBernoulliCos, Complex.exp_add, mul_assoc] using h

/-- Analytic generating function for `gouldHopperApostolBernoulliSin` over `ℂ` (equation (5.2)). -/
theorem hasSum_gouldHopperApostolBernoulliSin {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ) :
    HasSum (fun n ↦ gouldHopperApostolBernoulliSin m lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ m) * Complex.sin (z * t)) := by
  have hc := hasSum_and_summable_gouldHopperSeries hm y t
  have h := hasSum_paramApostolBernoulliSin (gouldHopperSeries ℂ m) hlam ht v x y z hc.1 hc.2
  simpa only [gouldHopperApostolBernoulliSin, Complex.exp_add, mul_assoc] using h

/-- Analytic generating function for `gouldHopperApostolBernoulliCos` over `ℝ`. -/
theorem hasSum_gouldHopperApostolBernoulliCos_real {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    (v : ℕ) (x y z : ℝ) :
    HasSum (fun n ↦ gouldHopperApostolBernoulliCos m lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ m) * Real.cos (z * t)) := by
  have hc := hasSum_and_summable_gouldHopperSeries_real hm y t
  have h := hasSum_paramApostolBernoulliCos_real (gouldHopperSeries ℝ m) hlam ht v x y z hc.1 hc.2
  simpa only [gouldHopperApostolBernoulliCos, Real.exp_add, mul_assoc] using h

/-- Analytic generating function for `gouldHopperApostolBernoulliSin` over `ℝ`. -/
theorem hasSum_gouldHopperApostolBernoulliSin_real {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    (v : ℕ) (x y z : ℝ) :
    HasSum (fun n ↦ gouldHopperApostolBernoulliSin m lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ m) * Real.sin (z * t)) := by
  have hc := hasSum_and_summable_gouldHopperSeries_real hm y t
  have h := hasSum_paramApostolBernoulliSin_real (gouldHopperSeries ℝ m) hlam ht v x y z hc.1 hc.2
  simpa only [gouldHopperApostolBernoulliSin, Real.exp_add, mul_assoc] using h

end GouldHopperApostolBernoulli

section HermiteAppellApostolBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Hermite--Appell--Apostol--Bernoulli cosine polynomial in `R[X]`. -/
noncomputable def hermiteAppellApostolBernoulliCosPoly (A : R⟦X⟧) (lam mu y z : R) (v n : ℕ) :
    R[X] :=
  paramApostolBernoulliCosPoly (hermiteAppellSeries A y) lam mu z v n

/-- Hermite--Appell--Apostol--Bernoulli sine polynomial in `R[X]`. -/
noncomputable def hermiteAppellApostolBernoulliSinPoly (A : R⟦X⟧) (lam mu y z : R) (v n : ℕ) :
    R[X] :=
  paramApostolBernoulliSinPoly (hermiteAppellSeries A y) lam mu z v n

/-- Scalar Hermite--Appell--Apostol--Bernoulli cosine polynomial. -/
noncomputable def hermiteAppellApostolBernoulliCos (A : R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) : R :=
  paramApostolBernoulliCos (hermiteAppellSeries A) lam mu v n x y z

/-- Scalar Hermite--Appell--Apostol--Bernoulli sine polynomial. -/
noncomputable def hermiteAppellApostolBernoulliSin (A : R⟦X⟧) (lam mu : R) (v n : ℕ)
    (x y z : R) : R :=
  paramApostolBernoulliSin (hermiteAppellSeries A) lam mu v n x y z

/-- Formal exponential generating function for `hermiteAppellApostolBernoulliCos`. -/
theorem egf_hermiteAppellApostolBernoulliCos (A : R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * hermiteAppellApostolBernoulliCos A lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        hermiteAppellSeries A y * PowerSeries.rescale z (PowerSeries.cos R) :=
  egf_paramApostolBernoulliCos (hermiteAppellSeries A) lam mu v x y z

/-- Formal exponential generating function for `hermiteAppellApostolBernoulliSin`. -/
theorem egf_hermiteAppellApostolBernoulliSin (A : R⟦X⟧) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * hermiteAppellApostolBernoulliSin A lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        hermiteAppellSeries A y * PowerSeries.rescale z (PowerSeries.sin R) :=
  egf_paramApostolBernoulliSin (hermiteAppellSeries A) lam mu v x y z

/-- Multiplicative raising operator for `hermiteAppellApostolBernoulliCosPoly`. -/
noncomputable def hermiteAppellApostolBernoulliCosMulOp (A : R⟦X⟧) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X +
    PowerSeries.derivAction
      (PowerSeries.C (2 * y) * PowerSeries.X + d⁄dX A * Ring.inverse A +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Multiplicative quasi-monomiality for `hermiteAppellApostolBernoulliCosPoly`. -/
theorem hermiteAppellApostolBernoulliCosMulOp_apply_eq_succ {A : R⟦X⟧}
    (hA : IsUnit (PowerSeries.constantCoeff A)) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (n : ℕ) :
    hermiteAppellApostolBernoulliCosMulOp A lam mu y z v
        (hermiteAppellApostolBernoulliCosPoly A lam mu y z v n) =
      hermiteAppellApostolBernoulliCosPoly A lam mu y z v (n + 1) := by
  have hop : hermiteAppellApostolBernoulliCosMulOp A lam mu y z v =
      paramApostolBernoulliCosMulOp (hermiteAppellSeries A y) lam mu z v := by
    rw [hermiteAppellApostolBernoulliCosMulOp, paramApostolBernoulliCosMulOp_def,
      derivative_hermiteAppellSeries_mul_inv hA y]
  rw [hop, hermiteAppellApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosMulOp_apply_eq_succ (by simpa using hA) hv z n

/-- Corrected differential operator for `hermiteAppellApostolBernoulliCosPoly`, containing
`2 * y * D_x^2 + (A'(D_x) / A(D_x)) * D_x`. -/
noncomputable def hermiteAppellApostolBernoulliCosDiffOp (A : R⟦X⟧) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C (2 * y) * PowerSeries.X ^ 2 +
        d⁄dX A * Ring.inverse A * PowerSeries.X +
        v • apostolLogDerivSeries R lam mu -
        PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Corrected differential operator for `hermiteAppellApostolBernoulliSinPoly`, containing
`2 * y * D_x^2 + (A'(D_x) / A(D_x)) * D_x`. -/
noncomputable def hermiteAppellApostolBernoulliSinDiffOp (A : R⟦X⟧) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C (2 * y) * PowerSeries.X ^ 2 +
        d⁄dX A * Ring.inverse A * PowerSeries.X +
        v • apostolLogDerivSeries R lam mu +
        PowerSeries.zCotMulSeries R z)

/-- Corrected differential equation for `hermiteAppellApostolBernoulliCosPoly`. -/
theorem hermiteAppellApostolBernoulliCosDiffOp_apply {A : R⟦X⟧}
    (hA : IsUnit (PowerSeries.constantCoeff A)) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    hermiteAppellApostolBernoulliCosDiffOp A lam mu y z v
        (hermiteAppellApostolBernoulliCosPoly A lam mu y z v n) =
      (n : R) • hermiteAppellApostolBernoulliCosPoly A lam mu y z v n := by
  have hop : hermiteAppellApostolBernoulliCosDiffOp A lam mu y z v =
      paramApostolBernoulliCosDiffOp (hermiteAppellSeries A y) lam mu z v := by
    rw [hermiteAppellApostolBernoulliCosDiffOp, paramApostolBernoulliCosDiffOp_def,
      derivative_hermiteAppellSeries_mul_inv hA y, add_mul]
    congr 2; ring
  rw [hop, hermiteAppellApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosDiffOp_apply (by simpa using hA) hlam z v n

/-- Corrected differential equation for `hermiteAppellApostolBernoulliSinPoly`. -/
theorem hermiteAppellApostolBernoulliSinDiffOp_apply {A : R⟦X⟧}
    (hA : IsUnit (PowerSeries.constantCoeff A)) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    hermiteAppellApostolBernoulliSinDiffOp A lam mu y z v
        (hermiteAppellApostolBernoulliSinPoly A lam mu y z v n) =
      (n : R) • hermiteAppellApostolBernoulliSinPoly A lam mu y z v n := by
  have hop : hermiteAppellApostolBernoulliSinDiffOp A lam mu y z v =
      paramApostolBernoulliSinDiffOp (hermiteAppellSeries A y) lam mu z v := by
    rw [hermiteAppellApostolBernoulliSinDiffOp, paramApostolBernoulliSinDiffOp_def,
      derivative_hermiteAppellSeries_mul_inv hA y, add_mul]
    congr 2; ring
  rw [hop, hermiteAppellApostolBernoulliSinPoly]
  exact paramApostolBernoulliSinDiffOp_apply (by simpa using hA) hlam z v n

/-- Counterexample to the Subsection 5.2 differential equation written with `y D_x^2` instead of
`2 y D_x^2`: at `A = 1, lam = 1, mu = -1, v = 0, y = 1, z = 0, n = 2`, the polynomial is
`X^2 + 2`, on which `(X D_x + y D_x^2 - 2)(X^2 + 2) = -2 ≠ 0`. -/
theorem hermiteAppell_paper_diffEq_ne_two :
    Polynomial.X * Polynomial.derivative
          (hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 1 0 0 2) +
        PowerSeries.derivAction (PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 2)
          (hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 1 0 0 2) -
        (2 : ℚ) • hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 1 0 0 2 ≠ 0 := by
  have hP : hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 1 0 0 2 =
      Polynomial.X ^ 2 + 2 := by
    rw [hermiteAppellApostolBernoulliCosPoly, paramApostolBernoulliCosPoly_zero_param,
      paramApostolBernoulliPoly_def, pow_zero, one_mul, hermiteAppellSeries_def, one_mul]
    have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree + 1 ≤ 3 :=
      Nat.add_le_add_right (Polynomial.natDegree_X_pow_le 2) 1
    rw [PowerSeries.derivAction_eq_sum_range _ _ hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [coeff_gouldHopperSeries]; ring
  rw [hP]
  have hdeg0 : (Polynomial.X ^ 2 + 2 : ℚ[X]).natDegree ≤ 2 := by compute_degree!
  have hdeg : (Polynomial.X ^ 2 + 2 : ℚ[X]).natDegree + 1 ≤ 3 := Nat.add_le_add_right hdeg0 1
  rw [PowerSeries.derivAction_eq_sum_range _ _ hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  intro h0
  have hc := congrArg (Polynomial.eval (0 : ℚ)) h0
  simp at hc
  norm_num at hc

/-- Counterexample to the Subsection 5.2 differential equation omitting `D_x` on `A'/A`:
at `A = exp ℚ, lam = 1, mu = -1, v = 0, y = 0, z = 0, n = 0`, the polynomial is `1`, on which
`(X D_x + A'(D_x)/A(D_x) - 0)(1) = 1 ≠ 0`. -/
theorem hermiteAppell_paper_diffEq_ne_logDeriv :
    Polynomial.X * Polynomial.derivative
          (hermiteAppellApostolBernoulliCosPoly (PowerSeries.exp ℚ) 1 (-1) 0 0 0 0) +
        (PowerSeries.derivAction
          (d⁄dX (PowerSeries.exp ℚ) * Ring.inverse (PowerSeries.exp ℚ)))
          (hermiteAppellApostolBernoulliCosPoly (PowerSeries.exp ℚ) 1 (-1) 0 0 0 0) -
        (0 : ℚ) • hermiteAppellApostolBernoulliCosPoly (PowerSeries.exp ℚ) 1 (-1) 0 0 0 0 ≠ 0 := by
  have hA : IsUnit (PowerSeries.exp ℚ) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hlog : d⁄dX (PowerSeries.exp ℚ) * Ring.inverse (PowerSeries.exp ℚ) = 1 := by
    rw [PowerSeries.derivative_exp, Ring.mul_inverse_cancel _ hA]
  have hP : hermiteAppellApostolBernoulliCosPoly (PowerSeries.exp ℚ) 1 (-1) 0 0 0 0 = 1 := by
    simp [hermiteAppellApostolBernoulliCosPoly]
  rw [hP, hlog, PowerSeries.derivAction_one, Polynomial.derivative_one, mul_zero, zero_add,
    zero_smul, sub_zero]
  exact one_ne_zero

/-- Counterexample to the Subsection 5.2 second differential equation naming the cosine polynomial
instead of the sine polynomial. -/
theorem hermiteAppell_sin_diffEq_cos_ne :
    Polynomial.X * Polynomial.derivative
          (hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 0 1 0 0) +
        PowerSeries.derivAction (PowerSeries.zCotMulSeries ℚ 1)
          (hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 0 1 0 0) -
        (0 : ℚ) • hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 0 1 0 0 ≠ 0 := by
  have hP : hermiteAppellApostolBernoulliCosPoly (1 : ℚ⟦X⟧) 1 (-1) 0 1 0 0 = 1 := by
    simp [hermiteAppellApostolBernoulliCosPoly]
  rw [hP, Polynomial.derivative_one, mul_zero, zero_add, zero_smul, sub_zero,
    PowerSeries.derivAction_apply]
  simp

/-- Analytic generating function for `hermiteAppellApostolBernoulliCos` over `ℂ`. -/
theorem hasSum_hermiteAppellApostolBernoulliCos (A : ℂ⟦X⟧) {lam mu t a : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ)
    (hA : HasSum (fun n ↦ PowerSeries.coeff n A * t ^ n) a)
    (hAnorm : Summable (fun n ↦ ‖PowerSeries.coeff n A * t ^ n‖)) :
    HasSum (fun n ↦ hermiteAppellApostolBernoulliCos A lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ 2) * a *
        Complex.cos (z * t)) := by
  have hg := hasSum_and_summable_gouldHopperSeries (by decide : 1 ≤ 2) y t
  have hprod := hasSum_and_summable_mul_generic hA hAnorm hg.1 hg.2
  have h := hasSum_paramApostolBernoulliCos (hermiteAppellSeries A) hlam ht v x y z
    hprod.1 hprod.2
  have hrhs : apostolGenKernel lam mu t ^ v * Complex.exp (x * t) *
      (a * Complex.exp (y * t ^ 2)) * Complex.cos (z * t) =
      apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ 2) * a *
        Complex.cos (z * t) := by rw [Complex.exp_add]; ring
  simpa only [hermiteAppellApostolBernoulliCos, hrhs] using h

/-- Analytic generating function for `hermiteAppellApostolBernoulliSin` over `ℂ`. -/
theorem hasSum_hermiteAppellApostolBernoulliSin (A : ℂ⟦X⟧) {lam mu t a : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x y z : ℂ)
    (hA : HasSum (fun n ↦ PowerSeries.coeff n A * t ^ n) a)
    (hAnorm : Summable (fun n ↦ ‖PowerSeries.coeff n A * t ^ n‖)) :
    HasSum (fun n ↦ hermiteAppellApostolBernoulliSin A lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ 2) * a *
        Complex.sin (z * t)) := by
  have hg := hasSum_and_summable_gouldHopperSeries (by decide : 1 ≤ 2) y t
  have hprod := hasSum_and_summable_mul_generic hA hAnorm hg.1 hg.2
  have h := hasSum_paramApostolBernoulliSin (hermiteAppellSeries A) hlam ht v x y z
    hprod.1 hprod.2
  have hrhs : apostolGenKernel lam mu t ^ v * Complex.exp (x * t) *
      (a * Complex.exp (y * t ^ 2)) * Complex.sin (z * t) =
      apostolGenKernel lam mu t ^ v * Complex.exp (x * t + y * t ^ 2) * a *
        Complex.sin (z * t) := by rw [Complex.exp_add]; ring
  simpa only [hermiteAppellApostolBernoulliSin, hrhs] using h

/-- Analytic generating function for `hermiteAppellApostolBernoulliCos` over `ℝ`. -/
theorem hasSum_hermiteAppellApostolBernoulliCos_real (A : ℝ⟦X⟧) {lam mu t a : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    (v : ℕ) (x y z : ℝ)
    (hA : HasSum (fun n ↦ PowerSeries.coeff n A * t ^ n) a)
    (hAnorm : Summable (fun n ↦ ‖PowerSeries.coeff n A * t ^ n‖)) :
    HasSum (fun n ↦ hermiteAppellApostolBernoulliCos A lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ 2) * a *
        Real.cos (z * t)) := by
  have hg := hasSum_and_summable_gouldHopperSeries_real (by decide : 1 ≤ 2) y t
  have hprod := hasSum_and_summable_mul_generic hA hAnorm hg.1 hg.2
  have h := hasSum_paramApostolBernoulliCos_real (hermiteAppellSeries A) hlam ht v x y z
    hprod.1 hprod.2
  have hrhs : apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) *
      (a * Real.exp (y * t ^ 2)) * Real.cos (z * t) =
      apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ 2) * a *
        Real.cos (z * t) := by rw [Real.exp_add]; ring
  simpa only [hermiteAppellApostolBernoulliCos, hrhs] using h

/-- Analytic generating function for `hermiteAppellApostolBernoulliSin` over `ℝ`. -/
theorem hasSum_hermiteAppellApostolBernoulliSin_real (A : ℝ⟦X⟧) {lam mu t a : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    (v : ℕ) (x y z : ℝ)
    (hA : HasSum (fun n ↦ PowerSeries.coeff n A * t ^ n) a)
    (hAnorm : Summable (fun n ↦ ‖PowerSeries.coeff n A * t ^ n‖)) :
    HasSum (fun n ↦ hermiteAppellApostolBernoulliSin A lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ 2) * a *
        Real.sin (z * t)) := by
  have hg := hasSum_and_summable_gouldHopperSeries_real (by decide : 1 ≤ 2) y t
  have hprod := hasSum_and_summable_mul_generic hA hAnorm hg.1 hg.2
  have h := hasSum_paramApostolBernoulliSin_real (hermiteAppellSeries A) hlam ht v x y z
    hprod.1 hprod.2
  have hrhs : apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) *
      (a * Real.exp (y * t ^ 2)) * Real.sin (z * t) =
      apostolGenKernelReal lam mu t ^ v * Real.exp (x * t + y * t ^ 2) * a *
        Real.sin (z * t) := by rw [Real.exp_add]; ring
  simpa only [hermiteAppellApostolBernoulliSin, hrhs] using h

end HermiteAppellApostolBernoulli

section MillerLeeApostolBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Miller--Lee--Apostol--Bernoulli cosine polynomial in `R[X]`. -/
noncomputable def millerLeeApostolBernoulliCosPoly (m : ℕ) (lam mu z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliCosPoly (millerLeeSeries R m) lam mu z v n

/-- Miller--Lee--Apostol--Bernoulli sine polynomial in `R[X]`. -/
noncomputable def millerLeeApostolBernoulliSinPoly (m : ℕ) (lam mu z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliSinPoly (millerLeeSeries R m) lam mu z v n

/-- Scalar Miller--Lee--Apostol--Bernoulli cosine polynomial (`U(y, t) = (1 - t)^(m+1)` is
independent of `y`). -/
noncomputable def millerLeeApostolBernoulliCos (m : ℕ) (lam mu : R) (v n : ℕ) (x z : R) : R :=
  paramApostolBernoulliCos (fun _ ↦ millerLeeSeries R m) lam mu v n x 0 z

/-- Scalar Miller--Lee--Apostol--Bernoulli sine polynomial (`U(y, t) = (1 - t)^(m+1)` is
independent of `y`). -/
noncomputable def millerLeeApostolBernoulliSin (m : ℕ) (lam mu : R) (v n : ℕ) (x z : R) : R :=
  paramApostolBernoulliSin (fun _ ↦ millerLeeSeries R m) lam mu v n x 0 z

/-- Formal exponential generating function for `millerLeeApostolBernoulliCos`. -/
theorem egf_millerLeeApostolBernoulliCos (m : ℕ) (lam mu : R) (v : ℕ) (x z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * millerLeeApostolBernoulliCos m lam mu v n x z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        millerLeeSeries R m * PowerSeries.rescale z (PowerSeries.cos R) :=
  egf_paramApostolBernoulliCos (fun _ ↦ millerLeeSeries R m) lam mu v x 0 z

/-- Formal exponential generating function for `millerLeeApostolBernoulliSin`. -/
theorem egf_millerLeeApostolBernoulliSin (m : ℕ) (lam mu : R) (v : ℕ) (x z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * millerLeeApostolBernoulliSin m lam mu v n x z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        millerLeeSeries R m * PowerSeries.rescale z (PowerSeries.sin R) :=
  egf_paramApostolBernoulliSin (fun _ ↦ millerLeeSeries R m) lam mu v x 0 z

/-- Multiplicative raising operator for `millerLeeApostolBernoulliCosPoly`. -/
noncomputable def millerLeeApostolBernoulliCosMulOp (m : ℕ) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X +
    PowerSeries.derivAction
      (-(PowerSeries.C ((m : R) + 1) * Ring.inverse (1 - PowerSeries.X)) +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Multiplicative quasi-monomiality for `millerLeeApostolBernoulliCosPoly`. -/
theorem millerLeeApostolBernoulliCosMulOp_apply_eq_succ (m : ℕ) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (n : ℕ) :
    millerLeeApostolBernoulliCosMulOp m lam mu z v
        (millerLeeApostolBernoulliCosPoly m lam mu z v n) =
      millerLeeApostolBernoulliCosPoly m lam mu z v (n + 1) := by
  have hop : millerLeeApostolBernoulliCosMulOp m lam mu z v =
      paramApostolBernoulliCosMulOp (millerLeeSeries R m) lam mu z v := by
    rw [millerLeeApostolBernoulliCosMulOp, paramApostolBernoulliCosMulOp_def,
      derivative_millerLeeSeries_mul_inv m]
  rw [hop, millerLeeApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosMulOp_apply_eq_succ (by simp) hv z n

/-- Differential operator for `millerLeeApostolBernoulliCosPoly`. -/
noncomputable def millerLeeApostolBernoulliCosDiffOp (m : ℕ) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (-(PowerSeries.C ((m : R) + 1) * Ring.inverse (1 - PowerSeries.X) * PowerSeries.X) +
        v • apostolLogDerivSeries R lam mu -
        PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Differential operator for `millerLeeApostolBernoulliSinPoly`. -/
noncomputable def millerLeeApostolBernoulliSinDiffOp (m : ℕ) (lam mu z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (-(PowerSeries.C ((m : R) + 1) * Ring.inverse (1 - PowerSeries.X) * PowerSeries.X) +
        v • apostolLogDerivSeries R lam mu +
        PowerSeries.zCotMulSeries R z)

/-- Differential equation for `millerLeeApostolBernoulliCosPoly`. -/
theorem millerLeeApostolBernoulliCosDiffOp_apply (m : ℕ) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    millerLeeApostolBernoulliCosDiffOp m lam mu z v
        (millerLeeApostolBernoulliCosPoly m lam mu z v n) =
      (n : R) • millerLeeApostolBernoulliCosPoly m lam mu z v n := by
  have hop : millerLeeApostolBernoulliCosDiffOp m lam mu z v =
      paramApostolBernoulliCosDiffOp (millerLeeSeries R m) lam mu z v := by
    rw [millerLeeApostolBernoulliCosDiffOp, paramApostolBernoulliCosDiffOp_def,
      derivative_millerLeeSeries_mul_inv m, neg_mul]
  rw [hop, millerLeeApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosDiffOp_apply (by simp) hlam z v n

/-- Differential equation for `millerLeeApostolBernoulliSinPoly`. -/
theorem millerLeeApostolBernoulliSinDiffOp_apply (m : ℕ) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (z : R) (v n : ℕ) :
    millerLeeApostolBernoulliSinDiffOp m lam mu z v
        (millerLeeApostolBernoulliSinPoly m lam mu z v n) =
      (n : R) • millerLeeApostolBernoulliSinPoly m lam mu z v n := by
  have hop : millerLeeApostolBernoulliSinDiffOp m lam mu z v =
      paramApostolBernoulliSinDiffOp (millerLeeSeries R m) lam mu z v := by
    rw [millerLeeApostolBernoulliSinDiffOp, paramApostolBernoulliSinDiffOp_def,
      derivative_millerLeeSeries_mul_inv m, neg_mul]
  rw [hop, millerLeeApostolBernoulliSinPoly]
  exact paramApostolBernoulliSinDiffOp_apply (by simp) hlam z v n

/-- Counterexample to the Subsection 5.3 second differential equation naming the cosine polynomial
instead of the sine polynomial. -/
theorem millerLee_sin_diffEq_cos_ne :
    millerLeeApostolBernoulliSinDiffOp 0 (1 : ℚ) (-1) 1 0
        (millerLeeApostolBernoulliCosPoly 0 1 (-1) 1 0 0) ≠
      (0 : ℚ) • millerLeeApostolBernoulliCosPoly 0 1 (-1) 1 0 0 := by
  have hP : millerLeeApostolBernoulliCosPoly (0 : ℕ) (1 : ℚ) (-1) 1 0 0 = 1 := by
    simp [millerLeeApostolBernoulliCosPoly]
  rw [hP, zero_smul, millerLeeApostolBernoulliSinDiffOp, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Polynomial.derivative_one, mul_zero, zero_add,
    PowerSeries.derivAction_apply]
  simp [Polynomial.natDegree_one]

/-- Analytic generating function for `millerLeeApostolBernoulliCos` over `ℂ`. -/
theorem hasSum_millerLeeApostolBernoulliCos (m : ℕ) {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ millerLeeApostolBernoulliCos m lam mu v n x z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * (1 - t) ^ (m + 1) *
        Complex.cos (z * t)) := by
  have hc := hasSum_and_summable_millerLeeSeries m t
  exact hasSum_paramApostolBernoulliCos (fun _ ↦ millerLeeSeries ℂ m) hlam ht v x 0 z hc.1 hc.2

/-- Analytic generating function for `millerLeeApostolBernoulliSin` over `ℂ`. -/
theorem hasSum_millerLeeApostolBernoulliSin (m : ℕ) {lam mu t : ℂ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖t‖ₑ < apostolRadius lam mu) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ millerLeeApostolBernoulliSin m lam mu v n x z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * (1 - t) ^ (m + 1) *
        Complex.sin (z * t)) := by
  have hc := hasSum_and_summable_millerLeeSeries m t
  exact hasSum_paramApostolBernoulliSin (fun _ ↦ millerLeeSeries ℂ m) hlam ht v x 0 z hc.1 hc.2

/-- Analytic generating function for `millerLeeApostolBernoulliCos` over `ℝ`. -/
theorem hasSum_millerLeeApostolBernoulliCos_real (m : ℕ) {lam mu t : ℝ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ)) (v : ℕ) (x z : ℝ) :
    HasSum (fun n ↦ millerLeeApostolBernoulliCos m lam mu v n x z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * (1 - t) ^ (m + 1) *
        Real.cos (z * t)) := by
  have hc := hasSum_and_summable_millerLeeSeries_real m t
  exact hasSum_paramApostolBernoulliCos_real (fun _ ↦ millerLeeSeries ℝ m) hlam ht v x 0 z
    hc.1 hc.2

/-- Analytic generating function for `millerLeeApostolBernoulliSin` over `ℝ`. -/
theorem hasSum_millerLeeApostolBernoulliSin_real (m : ℕ) {lam mu t : ℝ} (hlam : lam ≠ 0 ∨ mu ≠ 0)
    (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ)) (v : ℕ) (x z : ℝ) :
    HasSum (fun n ↦ millerLeeApostolBernoulliSin m lam mu v n x z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * (1 - t) ^ (m + 1) *
        Real.sin (z * t)) := by
  have hc := hasSum_and_summable_millerLeeSeries_real m t
  exact hasSum_paramApostolBernoulliSin_real (fun _ ↦ millerLeeSeries ℝ m) hlam ht v x 0 z
    hc.1 hc.2

end MillerLeeApostolBernoulli

section TruncExpApostolBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Truncated exponential Apostol--Bernoulli cosine polynomial in `R[X]`. -/
noncomputable def truncExpApostolBernoulliCosPoly (m : ℕ) (lam mu y z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliCosPoly (truncExpSeries R m y) lam mu z v n

/-- Truncated exponential Apostol--Bernoulli sine polynomial in `R[X]`. -/
noncomputable def truncExpApostolBernoulliSinPoly (m : ℕ) (lam mu y z : R) (v n : ℕ) : R[X] :=
  paramApostolBernoulliSinPoly (truncExpSeries R m y) lam mu z v n

/-- Scalar truncated exponential Apostol--Bernoulli cosine polynomial. -/
noncomputable def truncExpApostolBernoulliCos (m : ℕ) (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  paramApostolBernoulliCos (truncExpSeries R m) lam mu v n x y z

/-- Scalar truncated exponential Apostol--Bernoulli sine polynomial. -/
noncomputable def truncExpApostolBernoulliSin (m : ℕ) (lam mu : R) (v n : ℕ) (x y z : R) : R :=
  paramApostolBernoulliSin (truncExpSeries R m) lam mu v n x y z

/-- Formal exponential generating function for `truncExpApostolBernoulliCos`. -/
theorem egf_truncExpApostolBernoulliCos (m : ℕ) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * truncExpApostolBernoulliCos m lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        truncExpSeries R m y * PowerSeries.rescale z (PowerSeries.cos R) :=
  egf_paramApostolBernoulliCos (truncExpSeries R m) lam mu v x y z

/-- Formal exponential generating function for `truncExpApostolBernoulliSin`. -/
theorem egf_truncExpApostolBernoulliSin (m : ℕ) (lam mu : R) (v : ℕ) (x y z : R) :
    PowerSeries.mk
        (fun n ↦ algebraMap ℚ R (n ! : ℚ)⁻¹ * truncExpApostolBernoulliSin m lam mu v n x y z) =
      apostolKernel R lam mu ^ v * PowerSeries.rescale x (PowerSeries.exp R) *
        truncExpSeries R m y * PowerSeries.rescale z (PowerSeries.sin R) :=
  egf_paramApostolBernoulliSin (truncExpSeries R m) lam mu v x y z

/-- Multiplicative raising operator for `truncExpApostolBernoulliCosPoly`. -/
noncomputable def truncExpApostolBernoulliCosMulOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) *
          Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) +
        d⁄dX (apostolKernel R lam mu ^ v) * Ring.inverse (apostolKernel R lam mu ^ v) -
        PowerSeries.C z * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Multiplicative quasi-monomiality for `truncExpApostolBernoulliCosPoly` when `1 ≤ m`. -/
theorem truncExpApostolBernoulliCosMulOp_apply_eq_succ {m : ℕ} (hm : 1 ≤ m) {lam mu : R} {v : ℕ}
    (hv : v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (n : ℕ) :
    truncExpApostolBernoulliCosMulOp m lam mu y z v
        (truncExpApostolBernoulliCosPoly m lam mu y z v n) =
      truncExpApostolBernoulliCosPoly m lam mu y z v (n + 1) := by
  have hop : truncExpApostolBernoulliCosMulOp m lam mu y z v =
      paramApostolBernoulliCosMulOp (truncExpSeries R m y) lam mu z v := by
    rw [truncExpApostolBernoulliCosMulOp, paramApostolBernoulliCosMulOp_def,
      derivative_truncExpSeries_mul_inv hm y]
  rw [hop, truncExpApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosMulOp_apply_eq_succ (by simp [hm]) hv z n

/-- Differential operator for `truncExpApostolBernoulliCosPoly`. -/
noncomputable def truncExpApostolBernoulliCosDiffOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m *
          Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) +
        v • apostolLogDerivSeries R lam mu -
        PowerSeries.C z * PowerSeries.X * PowerSeries.rescale z (PowerSeries.tanSeries R))

/-- Differential operator for `truncExpApostolBernoulliSinPoly`. -/
noncomputable def truncExpApostolBernoulliSinDiffOp (m : ℕ) (lam mu y z : R) (v : ℕ) :
    Module.End R R[X] :=
  LinearMap.mulLeft R Polynomial.X ∘ₗ Polynomial.derivative +
    PowerSeries.derivAction
      (PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m *
          Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) +
        v • apostolLogDerivSeries R lam mu +
        PowerSeries.zCotMulSeries R z)

omit [Algebra ℚ R] in
private theorem truncExp_mul_X_eq {m : ℕ} (hm : 1 ≤ m) (y : R) :
    PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m *
        Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) =
      d⁄dX (truncExpSeries R m y) * Ring.inverse (truncExpSeries R m y) * PowerSeries.X := by
  rw [derivative_truncExpSeries_mul_inv hm y]
  calc
    PowerSeries.C ((m : R) * y) * PowerSeries.X ^ m *
        Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m)
      = PowerSeries.C ((m : R) * y) * (PowerSeries.X ^ (m - 1) * PowerSeries.X) *
          Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
    _ = PowerSeries.C ((m : R) * y) * PowerSeries.X ^ (m - 1) *
          Ring.inverse (1 - PowerSeries.C y * PowerSeries.X ^ m) * PowerSeries.X := by ring

/-- Differential equation for `truncExpApostolBernoulliCosPoly` when `1 ≤ m`. -/
theorem truncExpApostolBernoulliCosDiffOp_apply {m : ℕ} (hm : 1 ≤ m) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    truncExpApostolBernoulliCosDiffOp m lam mu y z v
        (truncExpApostolBernoulliCosPoly m lam mu y z v n) =
      (n : R) • truncExpApostolBernoulliCosPoly m lam mu y z v n := by
  have hop : truncExpApostolBernoulliCosDiffOp m lam mu y z v =
      paramApostolBernoulliCosDiffOp (truncExpSeries R m y) lam mu z v := by
    rw [truncExpApostolBernoulliCosDiffOp, paramApostolBernoulliCosDiffOp_def, truncExp_mul_X_eq hm]
  rw [hop, truncExpApostolBernoulliCosPoly]
  exact paramApostolBernoulliCosDiffOp_apply (by simp [hm]) hlam z v n

/-- Differential equation for `truncExpApostolBernoulliSinPoly` when `1 ≤ m`. -/
theorem truncExpApostolBernoulliSinDiffOp_apply {m : ℕ} (hm : 1 ≤ m) {lam mu : R}
    (hlam : IsUnit (lam + mu) ∨ (lam + mu = 0 ∧ IsUnit lam)) (y z : R) (v n : ℕ) :
    truncExpApostolBernoulliSinDiffOp m lam mu y z v
        (truncExpApostolBernoulliSinPoly m lam mu y z v n) =
      (n : R) • truncExpApostolBernoulliSinPoly m lam mu y z v n := by
  have hop : truncExpApostolBernoulliSinDiffOp m lam mu y z v =
      paramApostolBernoulliSinDiffOp (truncExpSeries R m y) lam mu z v := by
    rw [truncExpApostolBernoulliSinDiffOp, paramApostolBernoulliSinDiffOp_def, truncExp_mul_X_eq hm]
  rw [hop, truncExpApostolBernoulliSinPoly]
  exact paramApostolBernoulliSinDiffOp_apply (by simp [hm]) hlam z v n

/-- Analytic generating function for `truncExpApostolBernoulliCos` over `ℂ`. -/
theorem hasSum_truncExpApostolBernoulliCos {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) {y : ℂ}
    (hyt : ‖y * t ^ m‖ < 1) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ truncExpApostolBernoulliCos m lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * (1 / (1 - y * t ^ m)) *
        Complex.cos (z * t)) := by
  have hc := hasSum_and_summable_truncExpSeries hm hyt
  exact hasSum_paramApostolBernoulliCos (truncExpSeries ℂ m) hlam ht v x y z hc.1 hc.2

/-- Analytic generating function for `truncExpApostolBernoulliSin` over `ℂ`. -/
theorem hasSum_truncExpApostolBernoulliSin {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℂ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖t‖ₑ < apostolRadius lam mu) {y : ℂ}
    (hyt : ‖y * t ^ m‖ < 1) (v : ℕ) (x z : ℂ) :
    HasSum (fun n ↦ truncExpApostolBernoulliSin m lam mu v n x y z * t ^ n / (n ! : ℂ))
      (apostolGenKernel lam mu t ^ v * Complex.exp (x * t) * (1 / (1 - y * t ^ m)) *
        Complex.sin (z * t)) := by
  have hc := hasSum_and_summable_truncExpSeries hm hyt
  exact hasSum_paramApostolBernoulliSin (truncExpSeries ℂ m) hlam ht v x y z hc.1 hc.2

/-- Analytic generating function for `truncExpApostolBernoulliCos` over `ℝ`. -/
theorem hasSum_truncExpApostolBernoulliCos_real {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    {y : ℝ} (hyt : ‖y * t ^ m‖ < 1) (v : ℕ) (x z : ℝ) :
    HasSum (fun n ↦ truncExpApostolBernoulliCos m lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * (1 / (1 - y * t ^ m)) *
        Real.cos (z * t)) := by
  have hc := hasSum_and_summable_truncExpSeries_real hm hyt
  exact hasSum_paramApostolBernoulliCos_real (truncExpSeries ℝ m) hlam ht v x y z hc.1 hc.2

/-- Analytic generating function for `truncExpApostolBernoulliSin` over `ℝ`. -/
theorem hasSum_truncExpApostolBernoulliSin_real {m : ℕ} (hm : 1 ≤ m) {lam mu t : ℝ}
    (hlam : lam ≠ 0 ∨ mu ≠ 0) (ht : ‖(t : ℂ)‖ₑ < apostolRadius (lam : ℂ) (mu : ℂ))
    {y : ℝ} (hyt : ‖y * t ^ m‖ < 1) (v : ℕ) (x z : ℝ) :
    HasSum (fun n ↦ truncExpApostolBernoulliSin m lam mu v n x y z * t ^ n / (n ! : ℝ))
      (apostolGenKernelReal lam mu t ^ v * Real.exp (x * t) * (1 / (1 - y * t ^ m)) *
        Real.sin (z * t)) := by
  have hc := hasSum_and_summable_truncExpSeries_real hm hyt
  exact hasSum_paramApostolBernoulliSin_real (truncExpSeries ℝ m) hlam ht v x y z hc.1 hc.2

end TruncExpApostolBernoulli

section JointWitnesses

private theorem one_fourth_lt_apostolRadius_one_two :
    ‖(1 / 4 : ℂ)‖ₑ < apostolRadius (1 : ℂ) (2 : ℂ) := by
  have hnorm_ge : Real.log 2 ≤ ‖Complex.log (-2 / (1 : ℂ))‖ := by
    have hre : (Complex.log (-2 / (1 : ℂ))).re = Real.log 2 := by
      rw [div_one, Complex.log_re, norm_neg, Complex.norm_ofNat]
    calc
      Real.log 2 = |(Complex.log (-2 / (1 : ℂ))).re| := by
        rw [hre, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      _ ≤ ‖Complex.log (-2 / (1 : ℂ))‖ := Complex.abs_re_le_norm _
  have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by
    have hneg := Real.add_one_lt_exp (by norm_num : -(1 / 4 : ℝ) ≠ 0)
    rw [Real.exp_neg] at hneg
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have hexp : Real.exp (1 / 4 : ℝ) < 2 := by nlinarith [mul_inv_cancel₀ hpos.ne']
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hrad : apostolRadius (1 : ℂ) (2 : ℂ) = ENNReal.ofReal ‖Complex.log (-2 / (1 : ℂ))‖ := by
    simp [apostolRadius_def]; norm_num
  rw [hrad]
  have hlt : ‖(1 / 4 : ℂ)‖ < ‖Complex.log (-2 / (1 : ℂ))‖ := by
    have heq : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact lt_of_lt_of_le hlog2 hnorm_ge
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) (lt_of_lt_of_le hlog2 hnorm_ge))]
  exact hlt

/-- Intended-domain joint non-vacuity witness for the complex Gould--Hopper--Apostol--Bernoulli
generating function with `lam = 1, mu = 2, v = 2, m = 2, x = 3, y = 1/2, z = 1, t = 1/4`. -/
theorem joint_witness_gouldHopper_hasSum :
    HasSum
        (fun n ↦
          gouldHopperApostolBernoulliCos 2 (1 : ℂ) 2 2 n 3 (1 / 2) 1 * (1 / 4 : ℂ) ^ n /
            (n ! : ℂ))
        (apostolGenKernel (1 : ℂ) 2 (1 / 4) ^ 2 *
          Complex.exp (3 * (1 / 4) + (1 / 2) * (1 / 4) ^ 2) * Complex.cos (1 * (1 / 4))) :=
  hasSum_gouldHopperApostolBernoulliCos (by decide : 1 ≤ 2) (Or.inl one_ne_zero)
    one_fourth_lt_apostolRadius_one_two 2 3 (1 / 2) 1

/-- Intended-domain joint non-vacuity witness for the complex Hermite--Appell--Apostol--Bernoulli
generating function with non-unit `A(t) = e^t` (`lam = 1, mu = 2, v = 2, x = 3, y = 1/2,
z = 1, t = 1/4`). -/
theorem joint_witness_hermiteAppell_hasSum :
    HasSum
        (fun n ↦
          hermiteAppellApostolBernoulliCos (PowerSeries.exp ℂ) (1 : ℂ) 2 2 n 3 (1 / 2) 1 *
            (1 / 4 : ℂ) ^ n / (n ! : ℂ))
        (apostolGenKernel (1 : ℂ) 2 (1 / 4) ^ 2 *
          Complex.exp (3 * (1 / 4) + (1 / 2) * (1 / 4) ^ 2) * Complex.exp (1 / 4) *
          Complex.cos (1 * (1 / 4))) :=
  hasSum_hermiteAppellApostolBernoulliCos (PowerSeries.exp ℂ) (Or.inl one_ne_zero)
    one_fourth_lt_apostolRadius_one_two 2 3 (1 / 2) 1
    (PowerSeries.hasSum_coeff_exp_mul_pow (1 / 4))
    (by
      simpa [PowerSeries.coeff_exp, div_eq_inv_mul, mul_comm] using
        Real.summable_pow_div_factorial ‖(1 / 4 : ℂ)‖)

/-- Intended-domain joint non-vacuity witness for the real truncated exponential
Apostol--Bernoulli generating function with `lam = 1, mu = 2, v = 2, m = 2, x = 3, y = 1/2,
z = 1, t = 1/4`. -/
theorem joint_witness_truncExp_hasSum_real :
    HasSum
        (fun n ↦
          truncExpApostolBernoulliSin 2 (1 : ℝ) 2 2 n 3 (1 / 2) 1 * (1 / 4 : ℝ) ^ n /
            (n ! : ℝ))
        (apostolGenKernelReal (1 : ℝ) 2 (1 / 4) ^ 2 * Real.exp (3 * (1 / 4)) *
          (1 / (1 - (1 / 2) * (1 / 4) ^ 2)) * Real.sin (1 * (1 / 4))) :=
  hasSum_truncExpApostolBernoulliSin_real (by decide : 1 ≤ 2) (Or.inl one_ne_zero)
    (by simpa using one_fourth_lt_apostolRadius_one_two)
    (by norm_num : ‖(1 / 2 : ℝ) * (1 / 4) ^ 2‖ < 1) 2 3 1

/-- Intended-domain joint non-vacuity witness for the multiplicative raising operator and
non-degeneracy of the polynomial family at `lam = 1, mu = -1, v = 2, m = 2, y = 1/2, z = 1,
n = 0`: `P_0 = 1 ≠ 0` and `M(P_0) = P_1`. -/
theorem joint_witness_mulOp_ne_zero :
    gouldHopperApostolBernoulliCosPoly (2 : ℕ) (1 : ℚ) (-1) (1 / 2) 1 2 0 = 1 ∧
      gouldHopperApostolBernoulliCosMulOp (2 : ℕ) (1 : ℚ) (-1) (1 / 2) 1 2
          (gouldHopperApostolBernoulliCosPoly 2 1 (-1) (1 / 2) 1 2 0) =
        gouldHopperApostolBernoulliCosPoly 2 1 (-1) (1 / 2) 1 2 1 := by
  refine ⟨?_, ?_⟩
  · rw [gouldHopperApostolBernoulliCosPoly, paramApostolBernoulliCosPoly_zero,
      constantCoeff_apostolKernel_neg_self, constantCoeff_gouldHopperSeries]
    simp
  · exact gouldHopperApostolBernoulliCosMulOp_apply_eq_succ (by decide : 1 ≤ 2)
      (Or.inr ⟨add_neg_cancel _, isUnit_one⟩) (1 / 2) 1 0

/-- Intended-domain joint non-vacuity witness for the differential equation with `lam = 1, mu = 2,
v = 2, m = 2, y = 1/2, z = 1, n = 2`. -/
theorem joint_witness_diffEq :
    gouldHopperApostolBernoulliSinDiffOp (2 : ℕ) (1 : ℚ) 2 (1 / 2) 1 2
        (gouldHopperApostolBernoulliSinPoly 2 1 2 (1 / 2) 1 2 2) =
      (2 : ℚ) • gouldHopperApostolBernoulliSinPoly 2 1 2 (1 / 2) 1 2 2 :=
  gouldHopperApostolBernoulliSinDiffOp_apply (by decide : 1 ≤ 2)
    (Or.inl (isUnit_iff_ne_zero.mpr (by norm_num))) (1 / 2) 1 2 2

end JointWitnesses

end ApostolBernoulli

end Papers.arxiv_2110_09411
