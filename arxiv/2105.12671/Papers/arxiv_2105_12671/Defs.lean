module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candice Marshall, Asamoah Nkwanta,
   "Constructing Pseudo-involutions in the Riordan Group", arXiv:2105.12671,
   https://arxiv.org/abs/2105.12671. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Core Definitions for Pseudo-Involutions in the Riordan Group

This module defines the foundational sequences, formal power-series operations, general Riordan
pairs, stochastic arrays, the alternating sign matrix `M = (1, -z)`, involutions, and
pseudo-involutions used throughout the formalization of Marshall and Nkwanta (`arXiv:2105.12671`).

## Main declarations

- **Power-series inversion and substitution helpers**: `constantCoeff_subst_eq`, `subst_neg_X`,
  `mul_ringInverse_of_isUnit_constantCoeff`, `ringInverse_mul_of_isUnit_constantCoeff`,
  `constantCoeff_ringInverse`, `isUnit_constantCoeff_ringInverse`, `subst_ringInverse`,
  `map_ringInverse`.
- **Fibonacci and modified Lucas sequences**: `fibSeq`, `fibSeq_binet`, `fibSeries`,
  `modLucasSeq`, `modLucasSeries`.
- **Formal square roots of power series**: `sqrtSeries`, `constantCoeff_sqrtSeries`,
  `sqrtSeries_sq`, `eq_sqrtSeries_of_sq`, `two_mul_sqrtSeries_mul_derivative`,
  `sqrtSeries_subst`, `coeff_sqrtSeries_succ`.
- **Stochastic and general Riordan arrays**: `IsStochasticArray`, `RiordanPair`,
  `RiordanPair.entry`, `RiordanPair.toMatrix`, `RiordanPair.IsStochastic`,
  `IsStochasticRiordanMatrix`.
- **Alternating sign matrix and pseudo-involutions**: `signMatrix`, `IsInvolution`,
  `IsPseudoInvolution`, `IsCompositionalInvolution`, `HasCompositionalOrderTwo`.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries
open scoped BigOperators

/-! ### 1. Power-Series Inversion and Substitution Helpers -/

section PowerSeriesInv

variable {R : Type*} [CommRing R]

/-- Constant coefficient of `φ.subst ψ` when `constantCoeff ψ = 0`. -/
theorem constantCoeff_subst_eq {φ ψ : R⟦X⟧} (hψ : PowerSeries.constantCoeff ψ = 0) :
    PowerSeries.constantCoeff (φ.subst ψ) = PowerSeries.constantCoeff φ := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hψ φ
  simpa [PowerSeries.constantCoeff_eq] using h

/-- Substitution of `-X` into `-X` yields `X`, and more generally `(-X).subst u = -u`. -/
theorem subst_neg_X {u : R⟦X⟧} (hu : PowerSeries.HasSubst u) :
    (-X : R⟦X⟧).subst u = -u := by
  rw [← PowerSeries.coe_substAlgHom (R := R) hu, map_neg, PowerSeries.substAlgHom_X]

/-- If `g ∈ R⟦X⟧` has unit constant coefficient, then `g * Ring.inverse g = 1`. -/
theorem mul_ringInverse_of_isUnit_constantCoeff {g : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) : g * Ring.inverse g = 1 :=
  Ring.mul_inverse_cancel g (PowerSeries.isUnit_iff_constantCoeff.mpr hg)

/-- If `g ∈ R⟦X⟧` has unit constant coefficient, then `Ring.inverse g * g = 1`. -/
theorem ringInverse_mul_of_isUnit_constantCoeff {g : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) : Ring.inverse g * g = 1 :=
  Ring.inverse_mul_cancel g (PowerSeries.isUnit_iff_constantCoeff.mpr hg)

/-- The constant coefficient of `Ring.inverse g` is the ring inverse of `constantCoeff g`. -/
theorem constantCoeff_ringInverse {g : R⟦X⟧} (hg : IsUnit (PowerSeries.constantCoeff g)) :
    PowerSeries.constantCoeff (Ring.inverse g) = Ring.inverse (PowerSeries.constantCoeff g) := by
  have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr hg
  have hmul : PowerSeries.constantCoeff g * PowerSeries.constantCoeff (Ring.inverse g) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel g hu, map_one]
  exact hg.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ hg).symm)

/-- The constant coefficient of `Ring.inverse g` is a unit whenever `constantCoeff g` is. -/
theorem isUnit_constantCoeff_ringInverse {g : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) :
    IsUnit (PowerSeries.constantCoeff (Ring.inverse g)) := by
  rw [constantCoeff_ringInverse hg]
  exact hg.ringInverse

/-- Substitution commutes with `Ring.inverse` on units of `R⟦X⟧`. -/
theorem subst_ringInverse {g u : R⟦X⟧} (hg : IsUnit (PowerSeries.constantCoeff g))
    (hu : PowerSeries.constantCoeff u = 0) :
    (Ring.inverse g).subst u = Ring.inverse (g.subst u) := by
  have hsub : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu
  have hg' : IsUnit (g.subst u) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_subst_eq hu]
    exact hg
  have h1 : g.subst u * (Ring.inverse g).subst u = 1 := by
    rw [← PowerSeries.subst_mul hsub, mul_ringInverse_of_isUnit_constantCoeff hg,
      PowerSeries.subst_one]
  exact hg'.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hg').symm)

/-- A ring homomorphism preserves `Ring.inverse` on power series with unit constant coefficient. -/
theorem map_ringInverse {S : Type*} [CommRing S] (φ : R →+* S) {g : R⟦X⟧}
    (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (Ring.inverse g).map φ = Ring.inverse (g.map φ) := by
  have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr hg
  have hu' : IsUnit (g.map φ) := hu.map (PowerSeries.map φ)
  have h1 : g.map φ * (Ring.inverse g).map φ = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel g hu, map_one]
  exact hu'.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hu').symm)

end PowerSeriesInv

/-! ### 2. Fibonacci and Modified Lucas Numbers (`main.tex:87–92`) -/

/-- The paper's shifted Fibonacci sequence `\mathcal{F}_n = Nat.fib (n + 1)` starting
`1, 1, 2, 3, 5, 8, 13, ...` (`main.tex:87`). -/
def fibSeq (n : ℕ) : ℕ :=
  Nat.fib (n + 1)

/-- Unfolding identity for `fibSeq`. -/
theorem fibSeq_def (n : ℕ) : fibSeq n = Nat.fib (n + 1) := by
  rfl

/-- `\mathcal{F}_0 = 1`. -/
@[simp]
theorem fibSeq_zero : fibSeq 0 = 1 := by
  rfl

/-- `\mathcal{F}_1 = 1`. -/
@[simp]
theorem fibSeq_one : fibSeq 1 = 1 := by
  rfl

/-- Fibonacci recurrence `\mathcal{F}_{n+2} = \mathcal{F}_{n+1} + \mathcal{F}_n`. -/
theorem fibSeq_add_two (n : ℕ) : fibSeq (n + 2) = fibSeq (n + 1) + fibSeq n := by
  rw [fibSeq_def, fibSeq_def, fibSeq_def, Nat.fib_add_two, add_comm]

/-- Binet's formula for `\mathcal{F}_n` (`main.tex:89`). -/
theorem fibSeq_binet (n : ℕ) :
    (fibSeq n : ℝ) =
      (((1 + √5) / 2) ^ (n + 1) - ((1 - √5) / 2) ^ (n + 1)) / √5 := by
  rw [fibSeq_def, Real.coe_fib_eq]

/-- Ordinary generating function `\mathcal{F}(z) = \sum_{n \ge 0} \mathcal{F}_n z^n` of the
Fibonacci sequence (`main.tex:90`). -/
def fibSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (fibSeq n : R)

/-- Unfolding identity for `fibSeries`. -/
theorem fibSeries_def (R : Type*) [CommRing R] :
    fibSeries R = PowerSeries.mk fun n ↦ (fibSeq n : R) := by
  rfl

/-- The `n`-th coefficient of `fibSeries R` is `\mathcal{F}_n`. -/
@[simp]
theorem coeff_fibSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (fibSeries R) = (fibSeq n : R) := by
  rw [fibSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `fibSeries R` is `1`. -/
@[simp]
theorem constantCoeff_fibSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (fibSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fibSeries, fibSeq_zero, Nat.cast_one]

/-- The linear coefficient of `fibSeries R` is `1`. -/
theorem coeff_one_fibSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (fibSeries R) = 1 := by
  rw [coeff_fibSeries, fibSeq_one, Nat.cast_one]

/-- Generating function identity `\mathcal{F}(z)(1 - z - z^2) = 1` (`main.tex:90`). -/
theorem fibSeries_mul_denom (R : Type*) [CommRing R] :
    fibSeries R * (1 - X - X ^ 2) = 1 := by
  have hmul : fibSeries R * (1 - X - X ^ 2) =
      fibSeries R - X * fibSeries R - X ^ 2 * fibSeries R := by ring
  rw [hmul]
  ext n
  cases n with
  | zero =>
    simp
  | succ m =>
    cases m with
    | zero =>
      rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
      simp
    | succ k =>
      rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
      have hk : (2 : ℕ) ≤ k + 1 + 1 := by omega
      have hsub : k + 1 + 1 - 2 = k := by omega
      have hne : k + 1 + 1 ≠ 0 := by omega
      simp only [hk, ↓reduceIte, hsub, coeff_fibSeries, PowerSeries.coeff_one, hne]
      have hrec : (fibSeq (k + 1 + 1) : R) = (fibSeq (k + 1) : R) + (fibSeq k : R) := by
        rw [show k + 1 + 1 = k + 2 from rfl, fibSeq_add_two k, Nat.cast_add]
      rw [hrec]
      ring

/-- Commuted generating function identity `(1 - z - z^2)\mathcal{F}(z) = 1`. -/
theorem denom_mul_fibSeries (R : Type*) [CommRing R] :
    (1 - X - X ^ 2) * fibSeries R = 1 := by
  rw [mul_comm, fibSeries_mul_denom]

/-- `fibSeries R` equals `Ring.inverse (1 - X - X ^ 2)`. -/
theorem fibSeries_eq_ringInverse (R : Type*) [CommRing R] :
    fibSeries R = Ring.inverse (1 - X - X ^ 2 : R⟦X⟧) := by
  have hu : IsUnit (1 - X - X ^ 2 : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  exact hu.mul_left_cancel ((denom_mul_fibSeries R).trans (Ring.mul_inverse_cancel _ hu).symm)

/-- Mapping `fibSeries` along a ring homomorphism preserves it. -/
@[simp]
theorem map_fibSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (fibSeries R).map φ = fibSeries S := by
  ext n
  simp

/-- The modified Lucas sequence `\mathcal{L}_n` (OEIS A000204 with `\mathcal{L}_0 = 1`),
starting `1, 1, 3, 4, 7, 11, 18, 29, 47, 76, ...` (`main.tex:91–92`). -/
def modLucasSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.fib n + Nat.fib (n + 2)

/-- `\mathcal{L}_0 = 1`. -/
@[simp]
theorem modLucasSeq_zero : modLucasSeq 0 = 1 := by
  rfl

/-- `\mathcal{L}_1 = 1`. -/
@[simp]
theorem modLucasSeq_one : modLucasSeq 1 = 1 := by
  rfl

/-- `\mathcal{L}_2 = 3`. -/
@[simp]
theorem modLucasSeq_two : modLucasSeq 2 = 3 := by
  rfl

/-- For `n ≥ 1`, `\mathcal{L}_{n+2} = \mathcal{L}_{n+1} + \mathcal{L}_n`. -/
theorem modLucasSeq_add_three (n : ℕ) :
    modLucasSeq (n + 3) = modLucasSeq (n + 2) + modLucasSeq (n + 1) := by
  simp only [modLucasSeq, Nat.fib_add_two]
  omega

/-- Relation `\mathcal{L}_{n+2} = \mathcal{F}_{n+2} + \mathcal{F}_n`. -/
theorem modLucasSeq_add_two_eq_fib (n : ℕ) :
    modLucasSeq (n + 2) = fibSeq (n + 2) + fibSeq n := by
  simp only [modLucasSeq, fibSeq, Nat.fib_add_two]
  omega

/-- Ordinary generating function `\mathcal{L}(z) = \frac{1 + z^2}{1 - z - z^2}` of the modified
Lucas numbers (`main.tex:92`). -/
noncomputable def modLucasSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 + X ^ 2) * fibSeries R

/-- Unfolding identity for `modLucasSeries`. -/
theorem modLucasSeries_def (R : Type*) [CommRing R] :
    modLucasSeries R = (1 + X ^ 2) * fibSeries R := by
  rfl

/-- The `n`-th coefficient of `modLucasSeries R` is `\mathcal{L}_n` (`main.tex:92`). -/
@[simp]
theorem coeff_modLucasSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (modLucasSeries R) = (modLucasSeq n : R) := by
  rw [modLucasSeries_def, add_mul, one_mul, map_add, coeff_fibSeries, PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : (2 : ℕ) ≤ k + 1 + 1 := by omega
      have hsub : k + 1 + 1 - 2 = k := by omega
      simp only [hk, ↓reduceIte, hsub, coeff_fibSeries]
      rw [show k + 1 + 1 = k + 2 from rfl, modLucasSeq_add_two_eq_fib k, Nat.cast_add]

/-- The constant coefficient of `modLucasSeries R` is `1`. -/
@[simp]
theorem constantCoeff_modLucasSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (modLucasSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_modLucasSeries, modLucasSeq_zero,
    Nat.cast_one]

/-- The linear coefficient of `modLucasSeries R` is `1`. -/
theorem coeff_one_modLucasSeries (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 (modLucasSeries R) = 1 := by
  rw [coeff_modLucasSeries, modLucasSeq_one, Nat.cast_one]

/-- Generating function identity `\mathcal{L}(z)(1 - z - z^2) = 1 + z^2` (`main.tex:92`). -/
theorem modLucasSeries_mul_denom (R : Type*) [CommRing R] :
    modLucasSeries R * (1 - X - X ^ 2) = 1 + X ^ 2 := by
  rw [modLucasSeries_def, mul_assoc, fibSeries_mul_denom, mul_one]

/-- Mapping `modLucasSeries` along a ring homomorphism preserves it. -/
@[simp]
theorem map_modLucasSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (modLucasSeries R).map φ = modLucasSeries S := by
  ext n
  simp

/-! ### 3. Formal Power-Series Square Root -/

section SqrtSeries

variable {K : Type*} [Field K] [CharZero K]

/-- Canonical formal power-series square root `\sqrt{p(z)} = (1 + (p(z) - 1))^{1/2}` with
constant coefficient `1`, defined via the binomial series `PowerSeries.binomialSeries K (1/2 : ℚ)`
for any `p ∈ K⟦X⟧` with `constantCoeff p = 1`. -/
noncomputable def sqrtSeries (p : K⟦X⟧) : K⟦X⟧ :=
  (PowerSeries.binomialSeries K (1 / 2 : ℚ)).subst (p - 1)

/-- Unfolding identity for `sqrtSeries`. -/
theorem sqrtSeries_def (p : K⟦X⟧) :
    sqrtSeries p = (PowerSeries.binomialSeries K (1 / 2 : ℚ)).subst (p - 1) := by
  rfl

/-- If `constantCoeff p = 1`, then `constantCoeff (sqrtSeries p) = 1`. -/
@[simp]
theorem constantCoeff_sqrtSeries {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1) :
    PowerSeries.constantCoeff (sqrtSeries p) = 1 := by
  have hp0 : PowerSeries.constantCoeff (p - 1) = 0 := by simp [hp]
  rw [sqrtSeries_def, constantCoeff_subst_eq hp0]
  exact PowerSeries.binomialSeries_constantCoeff (A := K) (1 / 2 : ℚ)

/-- If `constantCoeff p = 1`, then `(sqrtSeries p) ^ 2 = p`. -/
theorem sqrtSeries_sq {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1) :
    sqrtSeries p ^ 2 = p := by
  have hp0 : PowerSeries.constantCoeff (p - 1) = 0 := by simp [hp]
  have hsub : PowerSeries.HasSubst (p - 1) := .of_constantCoeff_zero' hp0
  have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℚ) := by norm_num
  have hbin : PowerSeries.binomialSeries K (1 / 2 : ℚ) *
      PowerSeries.binomialSeries K (1 / 2 : ℚ) = 1 + X := by
    rw [← PowerSeries.binomialSeries_add, hhalf]
    simpa using PowerSeries.binomialSeries_nat (R := ℚ) (A := K) 1
  rw [sq, sqrtSeries_def, ← PowerSeries.subst_mul hsub, hbin, PowerSeries.subst_add hsub,
    PowerSeries.subst_one, PowerSeries.subst_X hsub]
  ring

/-- Multiplicative form `sqrtSeries p * sqrtSeries p = p`. -/
theorem sqrtSeries_mul_self {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1) :
    sqrtSeries p * sqrtSeries p = p := by
  rw [← sq, sqrtSeries_sq hp]

/-- Uniqueness of the formal square root with constant coefficient `1`. -/
theorem eq_sqrtSeries_of_sq {p q : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1)
    (hq0 : PowerSeries.constantCoeff q = 1) (hq2 : q ^ 2 = p) :
    q = sqrtSeries p := by
  have hprod : (q - sqrtSeries p) * (q + sqrtSeries p) = 0 := by
    have : (q - sqrtSeries p) * (q + sqrtSeries p) = q ^ 2 - sqrtSeries p ^ 2 := by ring
    rw [this, hq2, sqrtSeries_sq hp, sub_self]
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff hadd
    simp [hq0, constantCoeff_sqrtSeries hp] at hc

/-- Derivative relation `2 * sqrtSeries p * (sqrtSeries p)' = p'`. -/
theorem two_mul_sqrtSeries_mul_derivative {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1) :
    2 * sqrtSeries p * PowerSeries.derivative (sqrtSeries p) = PowerSeries.derivative p := by
  have h := congrArg (PowerSeries.derivative (R := K)) (sqrtSeries_mul_self hp)
  rw [Derivation.leibniz] at h
  have : 2 * sqrtSeries p * PowerSeries.derivative (sqrtSeries p) =
      sqrtSeries p • PowerSeries.derivative (sqrtSeries p) +
        sqrtSeries p • PowerSeries.derivative (sqrtSeries p) := by
    simp only [smul_eq_mul]
    ring
  rw [this, h]

/-- Substitution commutes with `sqrtSeries`. -/
theorem sqrtSeries_subst {p u : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1)
    (hu : PowerSeries.constantCoeff u = 0) :
    (sqrtSeries p).subst u = sqrtSeries (p.subst u) := by
  have hsub : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu
  have hpu : PowerSeries.constantCoeff (p.subst u) = 1 := by
    rw [constantCoeff_subst_eq hu, hp]
  refine eq_sqrtSeries_of_sq hpu ?_ ?_
  · rw [constantCoeff_subst_eq hu, constantCoeff_sqrtSeries hp]
  · rw [sq, ← PowerSeries.subst_mul hsub, sqrtSeries_mul_self hp]

/-- Coefficient recurrence for `sqrtSeries p`: for `n ≥ 0`,
`2 * coeff (n + 1) (sqrtSeries p) = coeff (n + 1) p - ∑ k ∈ Ioo 0 (n + 1), c_k * c_{n+1-k}`. -/
theorem coeff_sqrtSeries_succ {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p = 1) (n : ℕ) :
    2 * PowerSeries.coeff (n + 1) (sqrtSeries p) =
      PowerSeries.coeff (n + 1) p -
        ∑ k ∈ Finset.Ioo 0 (n + 1),
          PowerSeries.coeff k (sqrtSeries p) * PowerSeries.coeff (n + 1 - k) (sqrtSeries p) := by
  have hmul := congrArg (PowerSeries.coeff (n + 1)) (sqrtSeries_mul_self hp)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
  have hc0 : PowerSeries.coeff 0 (sqrtSeries p) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_sqrtSeries hp]
  simp only [Nat.sub_zero, Nat.sub_self, hc0, one_mul, mul_one] at hmul
  have hIoo :
      ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) (sqrtSeries p) *
          PowerSeries.coeff (n + 1 - (k + 1)) (sqrtSeries p) =
      ∑ k ∈ Finset.Ioo 0 (n + 1),
        PowerSeries.coeff k (sqrtSeries p) *
          PowerSeries.coeff (n + 1 - k) (sqrtSeries p) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Ioo]
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      simp only [Finset.mem_Ioo] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  rw [hIoo] at hmul
  linear_combination hmul

/-- Mapping `sqrtSeries` along a field homomorphism commutes with `sqrtSeries`. -/
theorem map_sqrtSeries {L : Type*} [Field L] [CharZero L] (φ : K →+* L) {p : K⟦X⟧}
    (hp : PowerSeries.constantCoeff p = 1) :
    (sqrtSeries p).map φ = sqrtSeries (p.map φ) := by
  have hp' : PowerSeries.constantCoeff (p.map φ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_one]
  refine eq_sqrtSeries_of_sq hp' ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_sqrtSeries hp, map_one]
  · rw [← map_pow, sqrtSeries_sq hp]

end SqrtSeries

/-! ### 4. Stochastic Arrays and General Riordan Pairs (Definitions 6 & 7, `main.tex:170–176`) -/

section StochasticAndPairs

variable {R : Type*} [CommRing R]

/-- Definition 6 (`main.tex:170–172`): an infinite lower-triangular array whose row sums all
equal `1`. -/
def IsStochasticArray (M : Matrix ℕ ℕ R) : Prop :=
  M.IsLowerTriangular ∧ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), M n k = 1

/-- Unfolding identity for `IsStochasticArray`. -/
theorem isStochasticArray_def (M : Matrix ℕ ℕ R) :
    IsStochasticArray M =
      (M.IsLowerTriangular ∧ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), M n k = 1) := by
  rfl

/-- Characterization of `IsStochasticArray`. -/
@[simp]
theorem isStochasticArray_iff {M : Matrix ℕ ℕ R} :
    IsStochasticArray M ↔
      M.IsLowerTriangular ∧ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), M n k = 1 :=
  Iff.rfl

end StochasticAndPairs

/-- A general (not necessarily proper) Riordan array `(g, f)` over `R`, with `f(0) = 0` so that
its matrix entries `[Xⁿ](g * f^k)` form a lower-triangular array (`main.tex:157, 174–176, 250`). -/
@[ext]
structure RiordanPair (R : Type*) [CommRing R] where
  /-- Column-`0` generating series `g(z)`. -/
  g : R⟦X⟧
  /-- Multiplier generating series `f(z)` with `f(0) = 0`. -/
  f : R⟦X⟧
  /-- Vanishing of `f(0)`, ensuring the resulting matrix is lower triangular. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0

section StochasticAndPairs

variable {R : Type*} [CommRing R]

namespace RiordanPair

/-- The `(n, k)` entry `[Xⁿ](g(z) * f(z)^k)` of a general Riordan pair. -/
noncomputable def entry (P : RiordanPair R) (n k : ℕ) : R :=
  PowerSeries.coeff n (P.g * P.f ^ k)

/-- Unfolding identity for `RiordanPair.entry`. -/
theorem entry_def (P : RiordanPair R) (n k : ℕ) :
    P.entry n k = PowerSeries.coeff n (P.g * P.f ^ k) := by
  rfl

/-- The infinite matrix representation of a general Riordan pair. -/
noncomputable def toMatrix (P : RiordanPair R) : Matrix ℕ ℕ R :=
  Matrix.of P.entry

/-- Entry evaluation for `RiordanPair.toMatrix`. -/
@[simp]
theorem toMatrix_apply (P : RiordanPair R) (n k : ℕ) : P.toMatrix n k = P.entry n k := by
  rfl

/-- Entries strictly above the diagonal vanish for any `RiordanPair`. -/
theorem entry_eq_zero_of_lt (P : RiordanPair R) {n k : ℕ} (h : n < k) : P.entry n k = 0 := by
  rw [entry_def]
  refine PowerSeries.coeff_mul_of_lt_order ?_
  exact lt_of_lt_of_le (Nat.cast_lt.mpr h)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k P.constantCoeff_f)

/-- The infinite matrix of any `RiordanPair` is lower triangular. -/
theorem isLowerTriangular_toMatrix (P : RiordanPair R) : P.toMatrix.IsLowerTriangular :=
  fun _ _ hij ↦ P.entry_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

/-- Entrywise Fundamental Theorem of Riordan Arrays for general (possibly improper) pairs. -/
theorem ltMulVec_toMatrix_apply (P : RiordanPair R) (h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P.entry n k * PowerSeries.coeff k h =
      PowerSeries.coeff n (P.g * h.subst P.f) := by
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ m ≤ n,
      PowerSeries.coeff m (h.subst P.f) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k h * PowerSeries.coeff m (P.f ^ k) := by
    intro m hm
    rw [PowerSeries.coeff_subst_eq_sum_range h P.constantCoeff_f m]
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))
    · simp only [Finset.mem_range, not_lt] at hk2
      have hord : (m : ℕ∞) < (P.f ^ k).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk2))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k P.constantCoeff_f)
      rw [PowerSeries.coeff_of_lt_order m hord, smul_zero]
  have hcalc :
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 P.g * PowerSeries.coeff p.2 (h.subst P.f) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 P.g *
          ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k h * PowerSeries.coeff p.2 (P.f ^ k) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [hsub p.2 hp2]
  rw [hcalc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [entry_def, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Embed a proper `Combinatorics.RiordanArray R` as a `RiordanPair R`. -/
def ofRiordanArray (D : RiordanArray R) : RiordanPair R :=
  ⟨D.g, D.f, D.constantCoeff_f⟩

/-- Entry equality for `ofRiordanArray`. -/
@[simp]
theorem ofRiordanArray_entry (D : RiordanArray R) (n k : ℕ) :
    (ofRiordanArray D).entry n k = D.entry n k := by
  rfl

/-- Matrix equality for `ofRiordanArray`. -/
@[simp]
theorem ofRiordanArray_toMatrix (D : RiordanArray R) :
    (ofRiordanArray D).toMatrix = D.toMatrix := by
  rfl

/-- Definition 7 (`main.tex:174–176`): a general Riordan pair is stochastic when its row sums all
equal `1`. -/
def IsStochastic (P : RiordanPair R) : Prop :=
  IsStochasticArray P.toMatrix

/-- Unfolding identity for `RiordanPair.IsStochastic`. -/
theorem isStochastic_def (P : RiordanPair R) :
    P.IsStochastic = IsStochasticArray P.toMatrix := by
  rfl

/-- Characterization of `RiordanPair.IsStochastic`. -/
@[simp]
theorem isStochastic_iff {P : RiordanPair R} :
    P.IsStochastic ↔ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), P.entry n k = 1 := by
  rw [isStochastic_def, isStochasticArray_iff]
  exact and_iff_right P.isLowerTriangular_toMatrix

end RiordanPair

/-- Definition 7 (`main.tex:175–176`): a stochastic Riordan matrix is a proper Riordan array whose
row sums all equal `1`. -/
def IsStochasticRiordanMatrix (D : RiordanArray R) : Prop :=
  IsStochasticArray D.toMatrix

/-- Unfolding identity for `IsStochasticRiordanMatrix`. -/
theorem isStochasticRiordanMatrix_def (D : RiordanArray R) :
    IsStochasticRiordanMatrix D = IsStochasticArray D.toMatrix := by
  rfl

/-- Characterization of `IsStochasticRiordanMatrix`. -/
@[simp]
theorem isStochasticRiordanMatrix_iff {D : RiordanArray R} :
    IsStochasticRiordanMatrix D ↔ ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), D.entry n k = 1 := by
  rw [isStochasticRiordanMatrix_def, isStochasticArray_iff]
  exact and_iff_right D.isLowerTriangular_toMatrix

end StochasticAndPairs

/-! ### 5. Sign Matrix `M = (1, -z)` and Pseudo-Involutions (Def. 8, `main.tex:179–183`) -/

/-- The alternating sign Riordan matrix `M = (1, -z)` (`main.tex:181–182`). -/
noncomputable def signMatrix (R : Type*) [CommRing R] : RiordanArray R where
  g := 1
  f := -X
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp

section PseudoInvolutions

variable {R : Type*} [CommRing R]

/-- First generating series of `signMatrix R`. -/
@[simp]
theorem signMatrix_g : (signMatrix R).g = 1 := by
  rfl

/-- Second generating series of `signMatrix R`. -/
@[simp]
theorem signMatrix_f : (signMatrix R).f = -X := by
  rfl

/-- Entries of `M = (1, -z)`: alternating `(-1)^n` on the main diagonal and `0` elsewhere
(`main.tex:182`). -/
@[simp]
theorem signMatrix_entry (n k : ℕ) :
    (signMatrix R).entry n k = if n = k then (-1 : R) ^ n else 0 := by
  rw [RiordanArray.entry_def, signMatrix_g, signMatrix_f, one_mul]
  have hpow : (-X : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) * X ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  rw [hpow, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : n = k
  · subst h
    simp
  · simp [h]

/-- `M * M = 1`. -/
@[simp]
theorem signMatrix_mul_self : signMatrix R * signMatrix R = 1 := by
  ext1
  · simp [RiordanArray.mul_g]
  · rw [RiordanArray.mul_f, signMatrix_f, RiordanArray.one_f]
    have hsub : PowerSeries.HasSubst (-X : R⟦X⟧) := .of_constantCoeff_zero' (by simp)
    rw [subst_neg_X hsub, neg_neg]

/-- `M⁻¹ = M`. -/
@[simp]
theorem signMatrix_inv : (signMatrix R)⁻¹ = signMatrix R :=
  inv_eq_of_mul_eq_one_right signMatrix_mul_self

/-- First generating series of `L * M`. -/
theorem mul_signMatrix_g (L : RiordanArray R) : (L * signMatrix R).g = L.g := by
  simp [RiordanArray.mul_g]

/-- Second generating series of `L * M`. -/
theorem mul_signMatrix_f (L : RiordanArray R) : (L * signMatrix R).f = -L.f := by
  rw [RiordanArray.mul_f, signMatrix_f, subst_neg_X L.hasSubst_f]

/-- First generating series of `M * L`. -/
theorem signMatrix_mul_g (L : RiordanArray R) :
    (signMatrix R * L).g = L.g.subst (-X : R⟦X⟧) := by
  simp [RiordanArray.mul_g]

/-- Second generating series of `M * L`. -/
theorem signMatrix_mul_f (L : RiordanArray R) :
    (signMatrix R * L).f = L.f.subst (-X : R⟦X⟧) := by
  simp [RiordanArray.mul_f]

/-- A Riordan matrix `L` is an involution when `L * L = 1` (`main.tex:199–204`). -/
def IsInvolution (L : RiordanArray R) : Prop :=
  L * L = 1

/-- Unfolding identity for `IsInvolution`. -/
theorem isInvolution_def (L : RiordanArray R) : IsInvolution L = (L * L = 1) := by
  rfl

/-- Characterization of `IsInvolution`. -/
@[simp]
theorem isInvolution_iff {L : RiordanArray R} : IsInvolution L ↔ L * L = 1 :=
  Iff.rfl

/-- Definition 8 (`main.tex:179–183`): a Riordan matrix `L` is a pseudo-involution when `L * M`
is an involution (i.e. `(L * M) * (L * M) = 1`). -/
def IsPseudoInvolution (L : RiordanArray R) : Prop :=
  IsInvolution (L * signMatrix R)

/-- Unfolding identity for `IsPseudoInvolution`. -/
theorem isPseudoInvolution_def (L : RiordanArray R) :
    IsPseudoInvolution L = IsInvolution (L * signMatrix R) := by
  rfl

/-- Characterization of `IsPseudoInvolution`. -/
@[simp]
theorem isPseudoInvolution_iff {L : RiordanArray R} :
    IsPseudoInvolution L ↔ (L * signMatrix R) * (L * signMatrix R) = 1 :=
  Iff.rfl

/-- Equivalence of `LM` and `ML` being involutions (`main.tex:181`). -/
theorem isPseudoInvolution_iff_mul_left {L : RiordanArray R} :
    IsPseudoInvolution L ↔ IsInvolution (signMatrix R * L) := by
  simp only [isPseudoInvolution_iff, isInvolution_iff]
  constructor
  · intro h
    calc
      signMatrix R * L * (signMatrix R * L)
          = signMatrix R * (L * signMatrix R * (L * signMatrix R)) * signMatrix R := by
            simp only [mul_assoc, signMatrix_mul_self, mul_one]
      _ = signMatrix R * 1 * signMatrix R := by rw [h]
      _ = 1 := by simp
  · intro h
    calc
      L * signMatrix R * (L * signMatrix R)
          = signMatrix R * (signMatrix R * L * (signMatrix R * L)) * signMatrix R := by
            simp only [← mul_assoc, signMatrix_mul_self, one_mul]
      _ = signMatrix R * 1 * signMatrix R := by rw [h]
      _ = 1 := by simp

/-- Equivalence of exact group order `orderOf (L * M) = 2 ↔ orderOf (M * L) = 2`
(`main.tex:181`). -/
theorem orderOf_mul_signMatrix_iff (L : RiordanArray R) :
    orderOf (L * signMatrix R) = 2 ↔ orderOf (signMatrix R * L) = 2 := by
  have hconj : signMatrix R * L = MulAut.conj (signMatrix R) (L * signMatrix R) := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hconj, MulEquiv.orderOf_eq]

/-- A formal power series `F` is a compositional involution if `F(F(z)) = z`. -/
def IsCompositionalInvolution (F : R⟦X⟧) : Prop :=
  F.subst F = X

/-- Unfolding identity for `IsCompositionalInvolution`. -/
theorem isCompositionalInvolution_def (F : R⟦X⟧) :
    IsCompositionalInvolution F = (F.subst F = X) := by
  rfl

/-- Characterization of `IsCompositionalInvolution`. -/
@[simp]
theorem isCompositionalInvolution_iff {F : R⟦X⟧} :
    IsCompositionalInvolution F ↔ F.subst F = X :=
  Iff.rfl

/-- A formal power series `F` has exact compositional order `2` if `F(F(z)) = z` and `F ≠ z`. -/
def HasCompositionalOrderTwo (F : R⟦X⟧) : Prop :=
  F.subst F = X ∧ F ≠ X

/-- Unfolding identity for `HasCompositionalOrderTwo`. -/
theorem hasCompositionalOrderTwo_def (F : R⟦X⟧) :
    HasCompositionalOrderTwo F = (F.subst F = X ∧ F ≠ X) := by
  rfl

/-- Characterization of `HasCompositionalOrderTwo`. -/
@[simp]
theorem hasCompositionalOrderTwo_iff {F : R⟦X⟧} :
    HasCompositionalOrderTwo F ↔ F.subst F = X ∧ F ≠ X :=
  Iff.rfl

end PseudoInvolutions

end Papers.arxiv_2105_12671
