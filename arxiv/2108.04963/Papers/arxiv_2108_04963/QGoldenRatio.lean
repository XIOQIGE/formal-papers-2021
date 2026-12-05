module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carde, "The $q$-golden ratio, Catalan
   numbers, and an identity of Sauermann--Wigderson", arXiv:2108.04963 (v1),
   https://arxiv.org/abs/2108.04963. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Trunc
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2108_04963.QFibonacci

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The $q$-Golden Ratio and Convergence of Consecutive $q$-Fibonacci Ratios

This module formalizes Section 2 of Kevin Carde, *"The $q$-golden ratio, Catalan numbers, and an
identity of Sauermann--Wigderson"* (`arXiv:2108.04963v1`), under standard Lean axioms.

Working in the formal power series ring $R⟦X⟧$ (whenever $2$ is invertible in $R$) and in the
formal Laurent series field $K⸨X⸩$ (over any characteristic-zero field $K$), we define the
$q$-golden ratio
$$\varphi(X) = \frac{1 + \sqrt{1 + 4X}}{2}$$
using the canonical formal square root `PowerSeries.posSqrt (1 + 4 * X)` and prove by induction on
$n \ge 0$ via the reciprocal equivalence
$$\frac{F_n(X)}{F_{n+1}(X)} = -\frac{1 - \sqrt{1 + 4X}}{2X} + O(X^{n+1})$$
that
$$\frac{F_{n+1}(X)}{F_n(X)} = \frac{1 + \sqrt{1 + 4X}}{2} + O(X^{n+1}).$$
We deduce coefficientwise formal power series convergence and $(X)$-adic order convergence as
$n \to \infty$, verify the quadratic identity $\varphi(X)^2 - \varphi(X) - X = 0$, and establish
that at $q = 1$ the real algebraic expression $\frac{1 + \sqrt{1 + 4q}}{2}$ equals
`Real.goldenRatio` while the numerical ratio $F_{n+1}(1) / F_n(1)$ converges to `Real.goldenRatio`.

## Main declarations

* `Papers.arxiv_2108_04963.qFibRatio`, `Papers.arxiv_2108_04963.qFibInvRatio`: formal power
  series ratios $F_{n+1}(X) / F_n(X)$ and $F_n(X) / F_{n+1}(X)$ in $R⟦X⟧$.
* `Papers.arxiv_2108_04963.qGoldenRatio`, `Papers.arxiv_2108_04963.qGoldenRatioInv`: the
  $q$-golden ratio $\varphi(X) = \frac{1 + \sqrt{1 + 4X}}{2}$ and its multiplicative inverse in
  $R⟦X⟧$.
* `Papers.arxiv_2108_04963.X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub`: reciprocal
  equivalence of $O(X^m)$ agreement.
* `Papers.arxiv_2108_04963.X_pow_dvd_qFibRatio_sub_qGoldenRatio`,
  `Papers.arxiv_2108_04963.X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv`,
  `Papers.arxiv_2108_04963.le_order_qFibRatio_sub_qGoldenRatio`,
  `Papers.arxiv_2108_04963.coeff_qFibRatio_eq_coeff_qGoldenRatio`,
  `Papers.arxiv_2108_04963.trunc_qFibRatio_eq_trunc_qGoldenRatio`: main $O(X^{n+1})$ power series
  identities.
* `Papers.arxiv_2108_04963.laurentSeries_qFib_ratio_eq`,
  `Papers.arxiv_2108_04963.laurentSeries_qFib_inv_ratio_eq`: exact field-division formulations in
  $K⸨X⸩$ writing $-\frac{1 - \sqrt{1 + 4X}}{2X}$ directly.
* `Papers.arxiv_2108_04963.tendsto_qFibRatio_atTop`,
  `Papers.arxiv_2108_04963.tendsto_order_qFibRatio_sub_qGoldenRatio_atTop`: formal power series
  convergence $F_{n+1}(X) / F_n(X) \to \varphi(X)$ as $n \to \infty$.
* `Papers.arxiv_2108_04963.qGoldenRatio_sq_sub_self_sub_X`,
  `Papers.arxiv_2108_04963.one_add_X_mul_qGoldenRatioInv`: quadratic equation
  $\varphi(X)^2 - \varphi(X) - X = 0$ and fixed-point relation $\varphi(X) = 1 + X / \varphi(X)$.
* `Papers.arxiv_2108_04963.qGoldenRatioReal`,
  `Papers.arxiv_2108_04963.qGoldenRatioReal_one`,
  `Papers.arxiv_2108_04963.tendsto_eval_one_qFib_ratio_atTop`: specialization at $q = 1$
  recovering `Real.goldenRatio` and numerical convergence $F_{n+1}(1) / F_n(1) \to \varphi$.

## Source correspondence

* `main.tex` (`arXiv:2108.04963v1`), Section 2:
  * Classical motivation (`main.tex:56, 95`): `tendsto_eval_one_qFib_ratio_atTop`.
  * Main theorem (`main.tex:59-66`, proof `main.tex:68-88`):
    `qFibRatio`, `qFibInvRatio`, `qGoldenRatio`, `qGoldenRatioInv`,
    `X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub`,
    `X_pow_dvd_qFibRatio_sub_qGoldenRatio`, `X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv`,
    `le_order_qFibRatio_sub_qGoldenRatio`, `coeff_qFibRatio_eq_coeff_qGoldenRatio`,
    `trunc_qFibRatio_eq_trunc_qGoldenRatio`, `laurentSeries_qFib_ratio_eq`,
    `laurentSeries_qFib_inv_ratio_eq`, `tendsto_qFibRatio_atTop`,
    `tendsto_order_qFibRatio_sub_qGoldenRatio_atTop`, `qGoldenRatioReal`,
    `qGoldenRatioReal_one`.
  * Quadratic identity remark (`main.tex:90-95`): `one_add_X_mul_qGoldenRatioInv`,
    `qGoldenRatio_sq_sub_self_sub_X`, `qGoldenRatioReal_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04963

open Filter PowerSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Formal Power Series Ratios of Consecutive $q$-Fibonacci Polynomials -/

/-- The formal power series ratio `F_{n+1}(X) / F_n(X)` in `R⟦X⟧`, defined via the unit inverse of
`F_n(X)` (whose constant coefficient is `1`). -/
noncomputable def qFibRatio (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (qFib R (n + 1) : R⟦X⟧) * PowerSeries.invOfUnit (qFib R n) 1

/-- Definitional unfolding of `qFibRatio`. -/
theorem qFibRatio_def (R : Type*) [CommRing R] (n : ℕ) :
    qFibRatio R n = (qFib R (n + 1) : R⟦X⟧) * PowerSeries.invOfUnit (qFib R n) 1 := by
  rfl

/-- The formal power series reciprocal ratio `F_n(X) / F_{n+1}(X)` in `R⟦X⟧`. -/
noncomputable def qFibInvRatio (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (qFib R n : R⟦X⟧) * PowerSeries.invOfUnit (qFib R (n + 1)) 1

/-- Definitional unfolding of `qFibInvRatio`. -/
theorem qFibInvRatio_def (R : Type*) [CommRing R] (n : ℕ) :
    qFibInvRatio R n = (qFib R n : R⟦X⟧) * PowerSeries.invOfUnit (qFib R (n + 1)) 1 := by
  rfl

/-- At `n = 0`, `F_1(X) / F_0(X) = 1`. -/
@[simp]
theorem qFibRatio_zero (R : Type*) [CommRing R] : qFibRatio R 0 = 1 := by
  have h1 : PowerSeries.invOfUnit (1 : R⟦X⟧) 1 = 1 := by
    simpa only [_root_.one_mul] using PowerSeries.mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)
  simp [qFibRatio_def, h1]

/-- The constant coefficient of `qFibRatio R n` is `1`. -/
@[simp]
theorem constantCoeff_qFibRatio (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (qFibRatio R n) = 1 := by
  simp [qFibRatio_def]

/-- The constant coefficient of `qFibInvRatio R n` is `1`. -/
@[simp]
theorem constantCoeff_qFibInvRatio (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (qFibInvRatio R n) = 1 := by
  simp [qFibInvRatio_def]

/-- Multiplying `qFibRatio R n` by `F_n(X)` recovers `F_{n+1}(X)` in `R⟦X⟧`. -/
theorem qFibRatio_mul_qFib (R : Type*) [CommRing R] (n : ℕ) :
    qFibRatio R n * (qFib R n : R⟦X⟧) = (qFib R (n + 1) : R⟦X⟧) := by
  rw [qFibRatio_def, mul_assoc,
    PowerSeries.invOfUnit_mul (qFib R n : R⟦X⟧) 1 (by simp), mul_one]

/-- Multiplying `qFibInvRatio R n` by `F_{n+1}(X)` recovers `F_n(X)` in `R⟦X⟧`. -/
theorem qFibInvRatio_mul_qFib_succ (R : Type*) [CommRing R] (n : ℕ) :
    qFibInvRatio R n * (qFib R (n + 1) : R⟦X⟧) = (qFib R n : R⟦X⟧) := by
  rw [qFibInvRatio_def, mul_assoc,
    PowerSeries.invOfUnit_mul (qFib R (n + 1) : R⟦X⟧) 1 (by simp), mul_one]

/-- `qFibRatio R n` and `qFibInvRatio R n` are multiplicative inverses in `R⟦X⟧`. -/
@[simp]
theorem qFibRatio_mul_qFibInvRatio (R : Type*) [CommRing R] (n : ℕ) :
    qFibRatio R n * qFibInvRatio R n = 1 := by
  calc
    qFibRatio R n * qFibInvRatio R n
        = (qFibRatio R n * (qFib R n : R⟦X⟧)) * PowerSeries.invOfUnit (qFib R (n + 1)) 1 := by
          rw [qFibInvRatio_def, mul_assoc]
    _ = (qFib R (n + 1) : R⟦X⟧) * PowerSeries.invOfUnit (qFib R (n + 1)) 1 := by
          rw [qFibRatio_mul_qFib]
    _ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)

/-- Over a field `K`, `qFibRatio K n` equals `(qFib K (n + 1) : K⟦X⟧) * (qFib K n : K⟦X⟧)⁻¹`. -/
theorem qFibRatio_eq_mul_inv (K : Type*) [Field K] (n : ℕ) :
    qFibRatio K n = (qFib K (n + 1) : K⟦X⟧) * (qFib K n : K⟦X⟧)⁻¹ := by
  rw [qFibRatio_def, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Over a field `K`, `qFibInvRatio K n` equals `(qFib K n : K⟦X⟧) * (qFib K (n + 1) : K⟦X⟧)⁻¹`. -/
theorem qFibInvRatio_eq_mul_inv (K : Type*) [Field K] (n : ℕ) :
    qFibInvRatio K n = (qFib K n : K⟦X⟧) * (qFib K (n + 1) : K⟦X⟧)⁻¹ := by
  rw [qFibInvRatio_def, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Functoriality of `qFibRatio` under ring homomorphisms. -/
@[simp]
theorem map_qFibRatio {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (qFibRatio R n) = qFibRatio S n := by
  have hmul : PowerSeries.map f (qFibRatio R n) * (qFib S n : S⟦X⟧) = (qFib S (n + 1) : S⟦X⟧) := by
    have h := congrArg (PowerSeries.map f) (qFibRatio_mul_qFib R n)
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, map_qFib,
      map_qFib] at h
    exact h
  calc
    PowerSeries.map f (qFibRatio R n)
        = (PowerSeries.map f (qFibRatio R n) * (qFib S n : S⟦X⟧)) *
            PowerSeries.invOfUnit (qFib S n) 1 := by
          rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
    _ = qFibRatio S n := by rw [hmul, qFibRatio_def]

/-- Functoriality of `qFibInvRatio` under ring homomorphisms. -/
@[simp]
theorem map_qFibInvRatio {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (qFibInvRatio R n) = qFibInvRatio S n := by
  have hmul :
      PowerSeries.map f (qFibInvRatio R n) * (qFib S (n + 1) : S⟦X⟧) = (qFib S n : S⟦X⟧) := by
    have h := congrArg (PowerSeries.map f) (qFibInvRatio_mul_qFib_succ R n)
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, map_qFib,
      map_qFib] at h
    exact h
  calc
    PowerSeries.map f (qFibInvRatio R n)
        = (PowerSeries.map f (qFibInvRatio R n) * (qFib S (n + 1) : S⟦X⟧)) *
            PowerSeries.invOfUnit (qFib S (n + 1)) 1 := by
          rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
    _ = qFibInvRatio S n := by rw [hmul, qFibInvRatio_def]

/-- Recurrence relation for consecutive `q`-Fibonacci ratios:
`F_{n+2}(X) / F_{n+1}(X) = 1 + X * (F_n(X) / F_{n+1}(X))`. -/
theorem qFibRatio_succ_eq_one_add_X_mul_qFibInvRatio (R : Type*) [CommRing R] (n : ℕ) :
    qFibRatio R (n + 1) = 1 + X * qFibInvRatio R n := by
  rw [qFibRatio_def, qFib_add_two, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X,
    add_mul, PowerSeries.mul_invOfUnit _ 1 (by simp), mul_assoc, qFibInvRatio_def]

/-! ### The Formal $q$-Golden Ratio $\varphi(X) = \frac{1 + \sqrt{1 + 4X}}{2}$ -/

/-- The formal $q$-golden ratio power series
`φ(X) = C (⅟2) * (1 + posSqrt (1 + 4 * X))` in `R⟦X⟧`, defined over any commutative ring `R` in
which `2` is invertible. -/
noncomputable def qGoldenRatio (R : Type*) [CommRing R] [Invertible (2 : R)] : R⟦X⟧ :=
  C (⅟(2 : R)) * (1 + posSqrt (1 + 4 * X))

/-- Definitional unfolding of `qGoldenRatio`. -/
theorem qGoldenRatio_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    qGoldenRatio R = C (⅟(2 : R)) * (1 + posSqrt (1 + 4 * X)) := by
  rfl

/-- Doubling `qGoldenRatio R` gives `1 + posSqrt (1 + 4 * X)`. -/
theorem two_mul_qGoldenRatio (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * qGoldenRatio R = 1 + posSqrt (1 + 4 * X) := by
  have hC2 : (2 : R⟦X⟧) * C (⅟(2 : R)) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_invOf_self, map_one]
  rw [qGoldenRatio_def, ← mul_assoc, hC2, _root_.one_mul]

/-- The constant coefficient of `qGoldenRatio R` is `1`. -/
@[simp]
theorem constantCoeff_qGoldenRatio (R : Type*) [CommRing R] [Invertible (2 : R)] :
    constantCoeff (qGoldenRatio R) = 1 := by
  have h11 : (1 + 1 : R) = 2 := one_add_one_eq_two
  rw [qGoldenRatio_def, map_mul, constantCoeff_C, map_add, map_one, constantCoeff_posSqrt, h11,
    invOf_mul_self]

/-- The formal $q$-golden ratio satisfies the quadratic equation `φ(X)^2 - φ(X) - X = 0`. -/
theorem qGoldenRatio_sq_sub_self_sub_X (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (qGoldenRatio R) ^ 2 - qGoldenRatio R - X = 0 := by
  have h14 : constantCoeff (1 + 4 * X : R⟦X⟧) = 1 := by simp
  have hsq : (2 * qGoldenRatio R - 1) ^ 2 = 1 + 4 * X := by
    rw [two_mul_qGoldenRatio, add_sub_cancel_left, posSqrt_sq h14]
  have h4 : 4 * ((qGoldenRatio R) ^ 2 - qGoldenRatio R - X) = 0 := by
    linear_combination hsq
  have hC4 : C (⅟(2 : R) * ⅟(2 : R)) * (4 : R⟦X⟧) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]
    have h4inv : ⅟(2 : R) * ⅟(2 : R) * 4 = 1 := by
      calc
        ⅟(2 : R) * ⅟(2 : R) * 4 = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
        _ = 1 := by rw [invOf_mul_self, _root_.mul_one]
    rw [h4inv, map_one]
  calc
    (qGoldenRatio R) ^ 2 - qGoldenRatio R - X
        = (C (⅟(2 : R) * ⅟(2 : R)) * 4) * ((qGoldenRatio R) ^ 2 - qGoldenRatio R - X) := by
          rw [hC4, _root_.one_mul]
    _ = C (⅟(2 : R) * ⅟(2 : R)) * (4 * ((qGoldenRatio R) ^ 2 - qGoldenRatio R - X)) := by
          rw [mul_assoc]
    _ = 0 := by rw [h4, mul_zero]

/-- The multiplicative inverse `φ(X)⁻¹` of `qGoldenRatio R` in `R⟦X⟧`. -/
noncomputable def qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] : R⟦X⟧ :=
  PowerSeries.invOfUnit (qGoldenRatio R) 1

/-- Definitional unfolding of `qGoldenRatioInv`. -/
theorem qGoldenRatioInv_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    qGoldenRatioInv R = PowerSeries.invOfUnit (qGoldenRatio R) 1 := by
  rfl

/-- `qGoldenRatio R` and `qGoldenRatioInv R` are multiplicative inverses in `R⟦X⟧`. -/
@[simp]
theorem qGoldenRatio_mul_qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    qGoldenRatio R * qGoldenRatioInv R = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp)

/-- Over a field `K` of characteristic zero, `qGoldenRatioInv K = (qGoldenRatio K)⁻¹`. -/
theorem qGoldenRatioInv_eq_inv (K : Type*) [Field K] [CharZero K] :
    qGoldenRatioInv K = (qGoldenRatio K)⁻¹ := by
  rw [qGoldenRatioInv_def, PowerSeries.invOfUnit_eq' _ 1 (by simp)]

/-- Algebraic identity `2 * X * φ(X)⁻¹ = -(1 - posSqrt (1 + 4 * X))` corresponding to
`φ(X)⁻¹ = -(1 - √(1 + 4X)) / (2X)`. -/
theorem two_mul_X_mul_qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * X * qGoldenRatioInv R = -(1 - posSqrt (1 + 4 * X)) := by
  have hquad := qGoldenRatio_sq_sub_self_sub_X R
  have hmul : qGoldenRatio R * (qGoldenRatio R - 1) = X := by
    linear_combination hquad
  have hinv : X * qGoldenRatioInv R = qGoldenRatio R - 1 := by
    calc
      X * qGoldenRatioInv R
          = (qGoldenRatio R - 1) * (qGoldenRatio R * qGoldenRatioInv R) := by
            rw [← hmul]; ring
      _ = qGoldenRatio R - 1 := by rw [qGoldenRatio_mul_qGoldenRatioInv, mul_one]
  calc
    2 * X * qGoldenRatioInv R = 2 * (X * qGoldenRatioInv R) := by ring
    _ = 2 * (qGoldenRatio R - 1) := by rw [hinv]
    _ = 2 * qGoldenRatio R - 2 := by ring
    _ = -(1 - posSqrt (1 + 4 * X)) := by
        rw [two_mul_qGoldenRatio]
        ring

/-- Fixed-point identity `1 + X * φ(X)⁻¹ = φ(X)` (`φ(X) = 1 + X / φ(X)`). -/
theorem one_add_X_mul_qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    1 + X * qGoldenRatioInv R = qGoldenRatio R := by
  have hquad := qGoldenRatio_sq_sub_self_sub_X R
  have hmul : qGoldenRatio R * (qGoldenRatio R - 1) = X := by
    linear_combination hquad
  calc
    1 + X * qGoldenRatioInv R
        = 1 + (qGoldenRatio R - 1) * (qGoldenRatio R * qGoldenRatioInv R) := by
          rw [← hmul]; ring
    _ = qGoldenRatio R := by
        rw [qGoldenRatio_mul_qGoldenRatioInv, mul_one]
        ring

/-! ### Reciprocal Equivalence and Inductive Proof of the $O(X^{n+1})$ Identity -/

private lemma dvd_sub_of_mul_eq_one {R : Type*} [CommRing R] {u u' v v' d : R⟦X⟧}
    (hu : u * u' = 1) (hv : v * v' = 1) (hd : d ∣ u - v) :
    d ∣ u' - v' := by
  rcases hd with ⟨h, hh⟩
  refine ⟨-(u' * v' * h), ?_⟩
  calc
    u' - v' = u' * (v * v') - (u * u') * v' := by rw [hv, hu, mul_one, _root_.one_mul]
    _ = -(u' * v' * (u - v)) := by ring
    _ = d * -(u' * v' * h) := by rw [hh]; ring

/-- Taking reciprocals preserves `X^m`-divisibility of the error term:
`X^m ∣ (F_{n+1}(X) / F_n(X) - φ(X)) ↔ X^m ∣ (F_n(X) / F_{n+1}(X) - φ(X)⁻¹)`. -/
theorem X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub
    (R : Type*) [CommRing R] [Invertible (2 : R)] (n m : ℕ) :
    X ^ m ∣ qFibRatio R n - qGoldenRatio R ↔
      X ^ m ∣ qFibInvRatio R n - qGoldenRatioInv R :=
  ⟨dvd_sub_of_mul_eq_one (qFibRatio_mul_qFibInvRatio R n) (qGoldenRatio_mul_qGoldenRatioInv R),
    dvd_sub_of_mul_eq_one
      (mul_comm (qFibInvRatio R n) _ ▸ qFibRatio_mul_qFibInvRatio R n)
      (mul_comm (qGoldenRatioInv R) _ ▸ qGoldenRatio_mul_qGoldenRatioInv R)⟩

/-- For every `n ≥ 0`, as formal power series around `X = 0`,
`F_{n+1}(X) / F_n(X) = (1 + √(1 + 4X)) / 2 + O(X^{n+1})`, expressed via exact divisibility by
`X ^ (n + 1)` in `R⟦X⟧`. -/
theorem X_pow_dvd_qFibRatio_sub_qGoldenRatio
    (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    X ^ (n + 1) ∣ qFibRatio R n - qGoldenRatio R := by
  induction n with
  | zero =>
    rw [pow_one, X_dvd_iff, map_sub, qFibRatio_zero, map_one, constantCoeff_qGoldenRatio,
      sub_self]
  | succ k ih =>
    have hrec : X ^ (k + 1) ∣ qFibInvRatio R k - qGoldenRatioInv R :=
      (X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub R k (k + 1)).mp ih
    rcases hrec with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [qFibRatio_succ_eq_one_add_X_mul_qFibInvRatio, ← one_add_X_mul_qGoldenRatioInv R]
    calc
      1 + X * qFibInvRatio R k - (1 + X * qGoldenRatioInv R)
          = X * (qFibInvRatio R k - qGoldenRatioInv R) := by ring
      _ = X * (X ^ (k + 1) * g) := by rw [hg]
      _ = X ^ (k + 2) * g := by rw [← mul_assoc, ← pow_succ']

/-- Reciprocal `O(X^{n+1})` power series identity:
`X ^ (n + 1)` divides `F_n(X) / F_{n+1}(X) - φ(X)⁻¹` in `R⟦X⟧`. -/
theorem X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv
    (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    X ^ (n + 1) ∣ qFibInvRatio R n - qGoldenRatioInv R :=
  (X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub R n (n + 1)).mp
    (X_pow_dvd_qFibRatio_sub_qGoldenRatio R n)

/-- Valuation-order formulation of `F_{n+1}(X) / F_n(X) = φ(X) + O(X^{n+1})`:
the order of `qFibRatio R n - qGoldenRatio R` is at least `n + 1`. -/
theorem le_order_qFibRatio_sub_qGoldenRatio
    (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (qFibRatio R n - qGoldenRatio R).order := by
  rw [PowerSeries.nat_le_order_iff]
  exact PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_qFibRatio_sub_qGoldenRatio R n)

/-- For all `k ≤ n`, the `X^k` coefficient of `F_{n+1}(X) / F_n(X)` agrees with that of `φ(X)`. -/
theorem coeff_qFibRatio_eq_coeff_qGoldenRatio
    (R : Type*) [CommRing R] [Invertible (2 : R)] {n k : ℕ} (hk : k ≤ n) :
    coeff k (qFibRatio R n) = coeff k (qGoldenRatio R) := by
  have hzero : coeff k (qFibRatio R n - qGoldenRatio R) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_qFibRatio_sub_qGoldenRatio R n) k (by omega)
  rwa [map_sub, sub_eq_zero] at hzero

/-- For all `k ≤ n`, the `X^k` coefficient of `F_n(X) / F_{n+1}(X)` agrees with that of `φ(X)⁻¹`. -/
theorem coeff_qFibInvRatio_eq_coeff_qGoldenRatioInv
    (R : Type*) [CommRing R] [Invertible (2 : R)] {n k : ℕ} (hk : k ≤ n) :
    coeff k (qFibInvRatio R n) = coeff k (qGoldenRatioInv R) := by
  have hzero : coeff k (qFibInvRatio R n - qGoldenRatioInv R) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv R n) k (by omega)
  rwa [map_sub, sub_eq_zero] at hzero

/-- Truncating `F_{n+1}(X) / F_n(X)` below degree `n + 1` gives the exact truncation of `φ(X)`. -/
theorem trunc_qFibRatio_eq_trunc_qGoldenRatio
    (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    trunc (n + 1) (qFibRatio R n) = trunc (n + 1) (qGoldenRatio R) := by
  ext k
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hk
  · exact coeff_qFibRatio_eq_coeff_qGoldenRatio R (Nat.lt_succ_iff.mp hk)
  · rfl

/-! ### Exact Field-Division Formulation in Formal Laurent Series $K⸨X⸩$ -/

private lemma laurentSeries_X_ne_zero (K : Type*) [Field K] :
    ((X : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff ((1 : ℕ) : ℤ)) h
  rw [LaurentSeries.coeff_coe_powerSeries] at hc
  simp at hc

private lemma laurentSeries_two_ne_zero (K : Type*) [Field K] [CharZero K] :
    (2 : K⸨X⸩) ≠ 0 := by
  intro h
  have hcoe : (HahnSeries.ofPowerSeries ℤ K) (2 : K⟦X⟧) = 0 := by
    rwa [map_ofNat]
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff ((0 : ℕ) : ℤ)) hcoe
  rw [LaurentSeries.coeff_coe_powerSeries, coeff_zero_eq_constantCoeff, map_ofNat] at hc
  simp at hc

private lemma laurentSeries_qFib_ne_zero (K : Type*) [Field K] (m : ℕ) :
    ((qFib K m : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff ((0 : ℕ) : ℤ)) h0
  rw [LaurentSeries.coeff_coe_powerSeries] at hc
  simp at hc

/-- Over any characteristic-zero field `K`, in the formal Laurent series field `K⸨X⸩`,
`F_{n+1}(X) / F_n(X) = (1 + √(1 + 4X)) / 2 + X^{n+1} * h` for a formal power series `h : K⟦X⟧`. -/
theorem laurentSeries_qFib_ratio_eq (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ h : K⟦X⟧,
      (((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩) / ((qFib K n : K⟦X⟧) : K⸨X⸩)) =
        (1 + (posSqrt (1 + 4 * X : K⟦X⟧) : K⸨X⸩)) / 2 +
          ((X : K⟦X⟧) : K⸨X⸩) ^ (n + 1) * (h : K⸨X⸩) := by
  rcases X_pow_dvd_qFibRatio_sub_qGoldenRatio K n with ⟨h, hh⟩
  refine ⟨h, ?_⟩
  have hdiv :
      (((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩) / ((qFib K n : K⟦X⟧) : K⸨X⸩)) =
        (qFibRatio K n : K⸨X⸩) := by
    rw [div_eq_iff (laurentSeries_qFib_ne_zero K n)]
    have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) (qFibRatio_mul_qFib K n)
    simpa only [map_mul] using hm.symm
  have hphi :
      (qGoldenRatio K : K⸨X⸩) = (1 + (posSqrt (1 + 4 * X : K⟦X⟧) : K⸨X⸩)) / 2 := by
    rw [eq_div_iff (laurentSeries_two_ne_zero K), mul_comm]
    have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_qGoldenRatio K)
    simpa [map_mul, map_add, map_one, map_ofNat] using hm
  have hsub := congrArg (HahnSeries.ofPowerSeries ℤ K) hh
  simp only [map_sub, map_mul, map_pow] at hsub
  rw [hdiv, ← hphi]
  linear_combination hsub

/-- Over any characteristic-zero field `K`, in the formal Laurent series field `K⸨X⸩`,
`F_n(X) / F_{n+1}(X) = -(1 - √(1 + 4X)) / (2X) + X^{n+1} * h` for a formal power series
`h : K⟦X⟧`. -/
theorem laurentSeries_qFib_inv_ratio_eq (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ h : K⟦X⟧,
      (((qFib K n : K⟦X⟧) : K⸨X⸩) / ((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩)) =
        -(1 - (posSqrt (1 + 4 * X : K⟦X⟧) : K⸨X⸩)) / (2 * ((X : K⟦X⟧) : K⸨X⸩)) +
          ((X : K⟦X⟧) : K⸨X⸩) ^ (n + 1) * (h : K⸨X⸩) := by
  rcases X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv K n with ⟨h, hh⟩
  refine ⟨h, ?_⟩
  have hdiv :
      (((qFib K n : K⟦X⟧) : K⸨X⸩) / ((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩)) =
        (qFibInvRatio K n : K⸨X⸩) := by
    rw [div_eq_iff (laurentSeries_qFib_ne_zero K (n + 1))]
    have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) (qFibInvRatio_mul_qFib_succ K n)
    simpa only [map_mul] using hm.symm
  have h2X_ne : (2 : K⸨X⸩) * ((X : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
    mul_ne_zero (laurentSeries_two_ne_zero K) (laurentSeries_X_ne_zero K)
  have hphiInv :
      (qGoldenRatioInv K : K⸨X⸩) =
        -(1 - (posSqrt (1 + 4 * X : K⟦X⟧) : K⸨X⸩)) / (2 * ((X : K⟦X⟧) : K⸨X⸩)) := by
    rw [eq_div_iff h2X_ne, mul_comm]
    have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_X_mul_qGoldenRatioInv K)
    simpa [map_mul, map_sub, map_neg, map_one, map_ofNat] using hm
  have hsub := congrArg (HahnSeries.ofPowerSeries ℤ K) hh
  simp only [map_sub, map_mul, map_pow] at hsub
  rw [hdiv, ← hphiInv]
  linear_combination hsub

/-! ### Convergence as $n \to \infty$ and Specialization at $q = 1$ -/

/-- As `n → ∞`, `F_{n+1}(X) / F_n(X)` converges to `φ(X)` in the coefficientwise topology on
`R⟦X⟧`. -/
theorem tendsto_qFibRatio_atTop (R : Type*) [CommRing R] [Invertible (2 : R)]
    [TopologicalSpace R] :
    Tendsto (qFibRatio R) atTop (𝓝 (qGoldenRatio R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  exact tendsto_atTop_of_eventually_const fun n (hdn : d ≤ n) ↦
    coeff_qFibRatio_eq_coeff_qGoldenRatio R hdn

/-- As `n → ∞`, the formal `(X)`-adic order of `F_{n+1}(X) / F_n(X) - φ(X)` tends to `⊤`. -/
theorem tendsto_order_qFibRatio_sub_qGoldenRatio_atTop
    (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Tendsto (fun n ↦ (qFibRatio R n - qGoldenRatio R).order) atTop (𝓝 ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro m
  rw [Filter.eventually_atTop]
  refine ⟨m, fun n hmn ↦ ?_⟩
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : m < n + 1))
    (le_order_qFibRatio_sub_qGoldenRatio R n)

/-- The real algebraic $q$-golden ratio function `φ_ℝ(q) = (1 + √(1 + 4q)) / 2` for real `q`. -/
noncomputable def qGoldenRatioReal (q : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * q)) / 2

/-- Definitional unfolding of `qGoldenRatioReal`. -/
theorem qGoldenRatioReal_def (q : ℝ) :
    qGoldenRatioReal q = (1 + Real.sqrt (1 + 4 * q)) / 2 := by
  rfl

/-- At `q = 0`, `qGoldenRatioReal 0 = 1`. -/
@[simp]
theorem qGoldenRatioReal_zero : qGoldenRatioReal 0 = 1 := by
  rw [qGoldenRatioReal_def]
  norm_num

/-- At `q = 1`, `qGoldenRatioReal 1` equals `Real.goldenRatio = (1 + √5) / 2`. -/
@[simp]
theorem qGoldenRatioReal_one : qGoldenRatioReal 1 = Real.goldenRatio := by
  rw [qGoldenRatioReal_def, Real.goldenRatio]
  norm_num

/-- Whenever `1 + 4 * q ≥ 0` (i.e. `-(1 / 4) ≤ q`), `qGoldenRatioReal q` satisfies
`φ_ℝ(q)^2 - φ_ℝ(q) - q = 0`. -/
theorem qGoldenRatioReal_sq {q : ℝ} (hq : -(1 / 4 : ℝ) ≤ q) :
    (qGoldenRatioReal q) ^ 2 - qGoldenRatioReal q - q = 0 := by
  have hnonneg : 0 ≤ 1 + 4 * q := by linarith
  have hsq : Real.sqrt (1 + 4 * q) ^ 2 = 1 + 4 * q := Real.sq_sqrt hnonneg
  rw [qGoldenRatioReal_def]
  linear_combination (1 / 4 : ℝ) * hsq

/-- Evaluating `F_n(X)` at `X = 1` over `ℝ` always yields a strictly positive real number. -/
theorem eval_one_qFib_real_pos (n : ℕ) : 0 < (qFib ℝ n).eval 1 := by
  rw [eval_one_qFib]
  exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))

/-- At `q = 1`, the numerical ratio `F_{n+1}(1) / F_n(1) = fib(n + 2) / fib(n + 1)` converges to
`Real.goldenRatio` as `n → ∞`. -/
theorem tendsto_eval_one_qFib_ratio_atTop :
    Tendsto (fun n : ℕ ↦ (qFib ℝ (n + 1)).eval 1 / (qFib ℝ n).eval 1) atTop
      (𝓝 Real.goldenRatio) := by
  open scoped goldenRatio in
  have hsub : ∀ n : ℕ,
      (qFib ℝ (n + 1)).eval 1 / (qFib ℝ n).eval 1 - Real.goldenRatio =
        Real.goldenConj ^ (n + 1) / (Nat.fib (n + 1) : ℝ) := by
    intro n
    have hpos : (Nat.fib (n + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))).ne'
    rw [eval_one_qFib, eval_one_qFib, div_sub' hpos, mul_comm _ Real.goldenRatio,
      Real.fib_succ_sub_goldenRatio_mul_fib (n + 1)]
  have hconj_abs : |Real.goldenConj| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg zero_lt_one⟩
  have hpow : Tendsto (fun n : ℕ ↦ |Real.goldenConj| ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hconj_abs).comp
      (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun n : ℕ ↦ Real.goldenConj ^ (n + 1) / (Nat.fib (n + 1) : ℝ))
      atTop (𝓝 0) := by
    have habs : ∀ n : ℕ,
        |Real.goldenConj ^ (n + 1) / (Nat.fib (n + 1) : ℝ)| ≤ |Real.goldenConj| ^ (n + 1) := by
      intro n
      have hfib_ge_one : (1 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (Nat.succ_pos n))
      rw [abs_div, abs_pow, abs_of_nonneg (le_trans zero_le_one hfib_ge_one)]
      exact div_le_self (pow_nonneg (abs_nonneg _) _) hfib_ge_one
    have hpow_neg : Tendsto (fun n : ℕ ↦ -(|Real.goldenConj| ^ (n + 1))) atTop (𝓝 0) := by
      simpa using hpow.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpow_neg hpow
      (fun n ↦ (abs_le.mp (habs n)).1) (fun n ↦ (abs_le.mp (habs n)).2)
  have hlim := herr.add_const Real.goldenRatio
  rw [zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  linarith [hsub n]

end Papers.arxiv_2108_04963
