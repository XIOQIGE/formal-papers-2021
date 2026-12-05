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

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Exp

import PaperLib.Combinatorics.Derangements.DerangementPolynomial

/-!
# Univariate Eulerian Polynomials and Exponential Generating Series

This module formalizes the univariate Eulerian polynomials $A_n(X) \in R[X]$ under the degree-$n$
convention ($A_0(X) = 1$ and $A_n(X) = X \cdot p_n(X)$ for $n \ge 1$, where $p_n(X)$ is the
Hirzebruch–Eulerian polynomial) together with the exponential generating function identity from
Ira M. Gessel, *On a polynomial congruence for Eulerian polynomials* (`arXiv:2101.07384v1`):
$$
  \sum_{n = 0}^\infty \frac{A_n(t)}{(1 - t)^{n + 1}} \frac{x^n}{n!} = \frac{1}{1 - t e^x}.
$$
Over any characteristic-zero field $K$, we establish this generating-series identity in the formal
power series ring $K(t)\llbracket x \rrbracket$ (`PowerSeries (RatFunc K)`), prove that it uniquely
characterizes the sequence of polynomials $A_n(t) \in K[t]$, and extract the rational-function
coefficients of $x^n / n!$ in both $(1 - t e^x)^{-1}$ and $(1 - t^m e^{m x})^{-1}$ for $m \ge 1$.

## Main declarations

* `Papers.«arxiv-2101.07384».eulerianPoly`, `Papers.«arxiv-2101.07384».eulerianPoly_def`,
  `Papers.«arxiv-2101.07384».eulerianPoly_zero`, `Papers.«arxiv-2101.07384».eulerianPoly_succ`,
  `Papers.«arxiv-2101.07384».eulerianPoly_of_pos`: univariate Eulerian polynomial
  $A_n(X) \in R[X]$ with $A_0(X) = 1$ and $A_{n + 1}(X) = X \cdot p_{n + 1}(X)$.
* `Papers.«arxiv-2101.07384».coeff_eulerianPoly`, `Papers.«arxiv-2101.07384».map_eulerianPoly`,
  `Papers.«arxiv-2101.07384».eulerianPoly_one`, `Papers.«arxiv-2101.07384».eulerianPoly_two`,
  `Papers.«arxiv-2101.07384».eulerianPoly_three`, `Papers.«arxiv-2101.07384».eulerianPoly_four`,
  `Papers.«arxiv-2101.07384».monic_eulerianPoly`,
  `Papers.«arxiv-2101.07384».natDegree_eulerianPoly`,
  `Papers.«arxiv-2101.07384».eulerianPoly_ne_zero`,
  `Papers.«arxiv-2101.07384».eval_one_eulerianPoly`,
  `Papers.«arxiv-2101.07384».eval_zero_eulerianPoly_of_pos`: coefficient extraction, base change,
  low-degree evaluations ($1 \le n \le 4$), monicity, degree $n$, non-vanishing, and boundary
  evaluations.
* `Papers.«arxiv-2101.07384».eulerianPoly_eq_sum_weakExcedanceCount`,
  `Papers.«arxiv-2101.07384».eulerianPoly_eq_sum_descentCount_succ`,
  `Papers.«arxiv-2101.07384».eulerianPoly_eq_sum_excedanceCount_succ`: combinatorial interpretations
  over `Equiv.Perm (Fin n)` via weak excedances (for all $n \in \mathbb{N}$) and shifted descents
  or strict excedances (for $n \ge 1$).
* `Papers.«arxiv-2101.07384».one_sub_X_pow_mul_mk_pow_eq_eulerianPoly`,
  `Papers.«arxiv-2101.07384».eulerianPoly_eq_X_mul_sum_choose`: uniform power-sum generating
  identity $(1 - X)^{n + 1} \sum_{r = 0}^\infty r^n X^r = A_n(X)$ for all $n \in \mathbb{N}$, and
  the resulting binomial recurrence
  $A_n(X) = X \sum_{k = 0}^n \binom{n}{k} (1 - X)^{n - k} A_k(X)$ for $n \ge 1$.
* `Papers.«arxiv-2101.07384».mk_eval_eulerianPoly_div_one_sub_pow_eq_inv`: exponential generating
  series $\sum_{n = 0}^\infty \frac{A_n(u)}{(1 - u)^{n + 1}} \frac{X^n}{n!} = (1 - u e^X)^{-1}$
  over any characteristic-zero field $F$ at any $u \in F$ with $1 - u \ne 0$.
* `Papers.«arxiv-2101.07384».one_sub_X_pow_ne_zero`, `Papers.«arxiv-2101.07384».one_sub_X_ne_zero`,
  `Papers.«arxiv-2101.07384».isUnit_one_sub_X_mul_exp`,
  `Papers.«arxiv-2101.07384».isUnit_one_sub_X_pow_mul_rescale_exp`,
  `Papers.«arxiv-2101.07384».eulerianGeneratingSeries_eq_inv`,
  `Papers.«arxiv-2101.07384».factorial_mul_coeff_inv_one_sub_X_mul_exp`,
  `Papers.«arxiv-2101.07384».factorial_mul_coeff_inv_one_sub_X_pow_mul_rescale_exp`,
  `Papers.«arxiv-2101.07384».mk_div_one_sub_X_pow_eq_inv_iff`: formalization of the exponential
  generating function identity in $K(t)\llbracket x \rrbracket$, uniqueness characterization of
  $A_n(t)$, and coefficient extractions for $(1 - t e^x)^{-1}$ and $(1 - t^m e^{m x})^{-1}$.

## Source correspondence

- `Eulerian_congruence.tex` (`arXiv:2101.07384v1`):
  - Equation (2) (lines 49–53): `Papers.«arxiv-2101.07384».eulerianPoly`,
    `Papers.«arxiv-2101.07384».eulerianPoly_eq_X_mul_sum_choose`,
    `Papers.«arxiv-2101.07384».one_sub_X_pow_mul_mk_pow_eq_eulerianPoly`,
    `Papers.«arxiv-2101.07384».mk_eval_eulerianPoly_div_one_sub_pow_eq_inv`,
    `Papers.«arxiv-2101.07384».one_sub_X_pow_ne_zero`,
    `Papers.«arxiv-2101.07384».one_sub_X_ne_zero`,
    `Papers.«arxiv-2101.07384».isUnit_one_sub_X_mul_exp`,
    `Papers.«arxiv-2101.07384».isUnit_one_sub_X_pow_mul_rescale_exp`,
    `Papers.«arxiv-2101.07384».eulerianGeneratingSeries_eq_inv`,
    `Papers.«arxiv-2101.07384».factorial_mul_coeff_inv_one_sub_X_mul_exp`,
    `Papers.«arxiv-2101.07384».factorial_mul_coeff_inv_one_sub_X_pow_mul_rescale_exp`,
    `Papers.«arxiv-2101.07384».mk_div_one_sub_X_pow_eq_inv_iff`.
-/

public section

namespace Papers.arxiv_2101_07384

open scoped Polynomial PowerSeries RatFunc

/-! ### Univariate Eulerian polynomials -/

section

open Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The univariate Eulerian polynomial $A_n(X) \in R[X]$ over a semiring $R$, defined by
$A_0(X) = 1$ and $A_n(X) = X \cdot p_n(X)$ for $n \ge 1$, where $p_n(X)$ is the univariate
Hirzebruch–Eulerian polynomial `Polynomial.hirzebruchEulerianPoly R n`. -/
noncomputable def eulerianPoly (n : ℕ) : R[X] :=
  if n = 0 then 1 else X * hirzebruchEulerianPoly R n

/-- Definitional `if`-characterization of `Papers.«arxiv-2101.07384».eulerianPoly`. -/
theorem eulerianPoly_def (n : ℕ) :
    eulerianPoly R n = if n = 0 then 1 else X * hirzebruchEulerianPoly R n := by
  rfl

/-- At degree $n = 0$, `eulerianPoly R 0 = 1`. -/
@[simp, grind =]
theorem eulerianPoly_zero : eulerianPoly R 0 = 1 := by
  rfl

/-- For every $n \in \mathbb{N}$,
`eulerianPoly R (n + 1) = X * hirzebruchEulerianPoly R (n + 1)`. -/
@[simp, grind =]
theorem eulerianPoly_succ (n : ℕ) :
    eulerianPoly R (n + 1) = X * hirzebruchEulerianPoly R (n + 1) := by
  rw [eulerianPoly_def]
  exact ite_eq_right (Nat.succ_ne_zero n)

/-- For $1 \le n$, `eulerianPoly R n = X * hirzebruchEulerianPoly R n`. -/
theorem eulerianPoly_of_pos {n : ℕ} (hn : 1 ≤ n) :
    eulerianPoly R n = X * hirzebruchEulerianPoly R n := by
  rw [eulerianPoly_def]
  exact ite_eq_right (by omega)

/-- Coefficient extraction for `Papers.«arxiv-2101.07384».eulerianPoly`: at $n = 0$ the
coefficients are those of $1$, and for $n \ge 1$ the constant coefficient vanishes while the
$(k + 1)$-st coefficient is $E(n, k)$. -/
@[simp, grind =]
theorem coeff_eulerianPoly (n k : ℕ) :
    (eulerianPoly R n).coeff k =
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0 else (n.eulerianNumber (k - 1) : R) := by
  rcases n with _ | n
  · simp [coeff_one]
  · rcases k with _ | k
    · simp
    · rw [eulerianPoly_succ, coeff_X_mul,
        coeff_hirzebruchEulerianPoly_of_pos R (Nat.succ_pos n)]
      simp

/-- Explicit evaluation $A_1(X) = X$. -/
theorem eulerianPoly_one : eulerianPoly R 1 = X := by
  simp

/-- Explicit evaluation $A_2(X) = X^2 + X$. -/
theorem eulerianPoly_two : eulerianPoly R 2 = X ^ 2 + X := by
  rw [eulerianPoly_succ, hirzebruchEulerianPoly_two, mul_add, sq, mul_one]

/-- Explicit evaluation $A_3(X) = X^3 + 4 X^2 + X$. -/
theorem eulerianPoly_three : eulerianPoly R 3 = X ^ 3 + 4 * X ^ 2 + X := by
  rw [eulerianPoly_succ, hirzebruchEulerianPoly_three, mul_add, mul_add, ← pow_succ', ← mul_assoc,
    (commute_X (4 : R[X])).eq, mul_assoc, ← sq, mul_one]

/-- Explicit evaluation $A_4(X) = X^4 + 11 X^3 + 11 X^2 + X$. -/
theorem eulerianPoly_four : eulerianPoly R 4 = X ^ 4 + 11 * X ^ 3 + 11 * X ^ 2 + X := by
  rw [eulerianPoly_succ, hirzebruchEulerianPoly_four, mul_add, mul_add, mul_add, ← pow_succ',
    ← mul_assoc, (commute_X (11 : R[X])).eq, mul_assoc, ← pow_succ', ← mul_assoc,
    (commute_X (11 : R[X])).eq, mul_assoc, ← sq, mul_one]

/-- Over any semiring $R$, `eulerianPoly R n` is monic for every $n \in \mathbb{N}$. -/
theorem monic_eulerianPoly (n : ℕ) : (eulerianPoly R n).Monic := by
  rcases n with _ | n
  · rw [eulerianPoly_zero]
    exact monic_one
  · rw [eulerianPoly_succ]
    exact monic_X.mul (monic_hirzebruchEulerianPoly R (Nat.succ_pos n))

/-- Over any nontrivial semiring $R$, `eulerianPoly R n` has `natDegree` equal to $n$ for every
$n \in \mathbb{N}$. -/
theorem natDegree_eulerianPoly [Nontrivial R] (n : ℕ) :
    (eulerianPoly R n).natDegree = n := by
  rcases n with _ | n
  · simp
  · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_eulerianPoly, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by omega),
        Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) (by omega), Nat.cast_zero]
    · refine le_natDegree_of_ne_zero ?_
      have hpred : (n + 1).eulerianNumber n = 1 := by
        simpa using Nat.eulerianNumber_pred (Nat.succ_pos n)
      rw [coeff_eulerianPoly, ite_eq_right (Nat.succ_ne_zero n),
        ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, hpred, Nat.cast_one]
      exact one_ne_zero

/-- Over any nontrivial semiring $R$, `eulerianPoly R n` is nonzero for every $n \in \mathbb{N}$. -/
theorem eulerianPoly_ne_zero [Nontrivial R] (n : ℕ) : eulerianPoly R n ≠ 0 :=
  (monic_eulerianPoly R n).ne_zero

/-- Evaluating `eulerianPoly R n` at $1$ yields $n!$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem eval_one_eulerianPoly (n : ℕ) :
    (eulerianPoly R n).eval 1 = n.factorial := by
  rcases n with _ | n
  · simp
  · rw [eulerianPoly_succ, (commute_X _).eq, eval_mul_X, mul_one,
      eval_one_hirzebruchEulerianPoly R (Nat.succ_pos n)]

/-- For $1 \le n$, evaluating `eulerianPoly R n` at $0$ yields $0$. -/
theorem eval_zero_eulerianPoly_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (eulerianPoly R n).eval 0 = 0 := by
  rw [eulerianPoly_of_pos R hn, (commute_X _).eq, eval_mul_X, mul_zero]

end Semiring

section Map

/-- Ring homomorphisms preserve `Papers.«arxiv-2101.07384».eulerianPoly`. -/
theorem map_eulerianPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (eulerianPoly R n).map f = eulerianPoly S n := by
  rcases n with _ | n
  · simp
  · rw [eulerianPoly_succ, eulerianPoly_succ, Polynomial.map_mul, Polynomial.map_X,
      map_hirzebruchEulerianPoly]

end Map

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Combinatorial interpretation of `eulerianPoly R n` via weak excedances: for every
$n \in \mathbb{N}$,
$$
  A_n(X) = \sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{wexc}(\sigma)}.
$$ -/
theorem eulerianPoly_eq_sum_weakExcedanceCount (n : ℕ) :
    eulerianPoly R n = ∑ σ : Equiv.Perm (Fin n), (X : R[X]) ^ σ.weakExcedanceCount := by
  rcases n with _ | n
  · simp [Finset.univ_unique]
  · calc
      eulerianPoly R (n + 1)
        = X * hirzebruchEulerianPoly R (n + 1) := eulerianPoly_succ R n
      _ = X * Equiv.Perm.eulerianPoly (X : R[X]) 1 (n + 1) := by
          rw [hirzebruchEulerianPoly_eq_eulerianPoly R (Nat.succ_pos n)]
      _ = X * Equiv.Perm.eulerianPoly 1 (X : R[X]) (n + 1) := by
          rw [Equiv.Perm.eulerianPoly_comm]
      _ = X * ∑ τ : Equiv.Perm (Fin (n + 1)),
            (1 : R[X]) ^ τ.excedanceCount * (X : R[X]) ^ (n + 1 - 1 - τ.excedanceCount) := by
          rw [← Equiv.Perm.sum_perm_excedanceCount_eq_eulerianPoly]
      _ = ∑ τ : Equiv.Perm (Fin (n + 1)), (X : R[X]) ^ (n + 1 - τ.excedanceCount) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          have hle : τ.excedanceCount ≤ n := by
            simpa using Equiv.Perm.excedanceCount_le_pred τ
          rw [one_pow, one_mul, Nat.add_sub_cancel, ← pow_succ',
            show n - τ.excedanceCount + 1 = n + 1 - τ.excedanceCount by omega]
      _ = ∑ σ : Equiv.Perm (Fin (n + 1)), (X : R[X]) ^ (n + 1 - σ⁻¹.excedanceCount) :=
          (_root_.Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (n + 1))))
            (fun τ : Equiv.Perm (Fin (n + 1)) ↦ (X : R[X]) ^ (n + 1 - τ.excedanceCount))).symm
      _ = ∑ σ : Equiv.Perm (Fin (n + 1)), (X : R[X]) ^ σ.weakExcedanceCount := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hw := σ.weakExcedanceCount_eq_excedanceCount_add_fixedPointCount
          have hinv := σ.excedanceCount_inv_add_excedanceCount_add_fixedPointCount
          rw [show n + 1 - σ⁻¹.excedanceCount = σ.weakExcedanceCount by omega]

/-- For $1 \le n$, `eulerianPoly R n` is the shifted descent generating polynomial
$\sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{des}(\sigma) + 1}$. -/
theorem eulerianPoly_eq_sum_descentCount_succ {n : ℕ} (hn : 1 ≤ n) :
    eulerianPoly R n = ∑ σ : Equiv.Perm (Fin n), (X : R[X]) ^ (σ.descentCount + 1) := by
  rw [eulerianPoly_of_pos R hn, hirzebruchEulerianPoly_eq_eulerianPoly R hn,
    Equiv.Perm.eulerianPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [one_pow, mul_one, pow_succ']

/-- For $1 \le n$, `eulerianPoly R n` is the shifted strict-excedance generating polynomial
$\sum_{\sigma \in \mathfrak{S}_n} X^{\mathrm{exc}(\sigma) + 1}$. -/
theorem eulerianPoly_eq_sum_excedanceCount_succ {n : ℕ} (hn : 1 ≤ n) :
    eulerianPoly R n = ∑ σ : Equiv.Perm (Fin n), (X : R[X]) ^ (σ.excedanceCount + 1) := by
  rw [eulerianPoly_eq_sum_descentCount_succ R hn]
  exact (Equiv.Perm.sum_perm_excedanceCount_eq_sum_perm_descentCount n
    (fun k ↦ (X : R[X]) ^ (k + 1))).symm

end CommSemiring

end

/-! ### Power series generating identity and binomial recurrence -/

section

open PowerSeries

/-- Uniform formal power series identity for Eulerian polynomials over any commutative ring $R$:
for every $n \in \mathbb{N}$ (including $n = 0$),
$$
  (1 - X)^{n + 1} \sum_{r = 0}^\infty r^n X^r = A_n(X).
$$ -/
theorem one_sub_X_pow_mul_mk_pow_eq_eulerianPoly (R : Type*) [CommRing R] (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n) =
      (eulerianPoly R n : R⟦X⟧) := by
  rcases n with _ | n
  · have h1 : (PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ 0) : R⟦X⟧) = PowerSeries.mk 1 := by
      ext r
      simp
    rw [pow_one, h1, mul_comm, mk_one_mul_one_sub_eq_one, eulerianPoly_zero,
      Polynomial.coe_one]
  · rw [one_sub_X_pow_mul_sum_pow R (Nat.succ_pos n), eulerianPoly_succ,
      Polynomial.coe_mul, Polynomial.coe_X]

end

section

open Polynomial

/-- Binomial recurrence for Eulerian polynomials over any commutative ring $R$: for every
$n \ge 1$,
$$
  A_n(X) = X \sum_{k = 0}^n \binom{n}{k} (1 - X)^{n - k} A_k(X).
$$ -/
theorem eulerianPoly_eq_X_mul_sum_choose (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    eulerianPoly R n =
      X * ∑ k ∈ Finset.range (n + 1), C (n.choose k : R) * (1 - X) ^ (n - k) * eulerianPoly R k :=
  by
  have hps :
      PowerSeries.X *
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.C (n.choose k : R) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k) =
        PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n) := by
    ext r
    rw [PowerSeries.coeff_mk]
    rcases r with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, Nat.cast_zero, zero_pow (by omega)]
    · rw [PowerSeries.coeff_succ_X_mul, map_sum]
      simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      calc
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (m : R) ^ k
          = ∑ k ∈ Finset.range (n + 1), (m : R) ^ k * (1 : R) ^ (n - k) * (n.choose k : R) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ((m : R) + 1) ^ n := (add_pow (m : R) 1 n).symm
        _ = ((m + 1 : ℕ) : R) ^ n := by push_cast; rfl
  refine Polynomial.coe_inj.mp ?_
  calc
    (eulerianPoly R n : R⟦X⟧)
      = (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n) :=
        (one_sub_X_pow_mul_mk_pow_eq_eulerianPoly R n).symm
    _ = (1 - PowerSeries.X) ^ (n + 1) *
          (PowerSeries.X *
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.C (n.choose k : R) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) := by
        rw [hps]
    _ = PowerSeries.X *
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X) ^ (n - k) *
              ((1 - PowerSeries.X) ^ (k + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) := by
        rw [← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ (n + 1)) PowerSeries.X, mul_assoc,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : n + 1 = (n - k) + (k + 1) := by omega
        rw [hexp, pow_add]
        ring
    _ = PowerSeries.X *
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.C (n.choose k : R) * (1 - PowerSeries.X) ^ (n - k) *
              (eulerianPoly R k : R⟦X⟧) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_sub_X_pow_mul_mk_pow_eq_eulerianPoly]
    _ = ((X *
          ∑ k ∈ Finset.range (n + 1),
            C (n.choose k : R) * (1 - X) ^ (n - k) * eulerianPoly R k : R[X]) : R⟦X⟧) := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_sum,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [map_mul, map_pow, map_sub, map_one,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

end

/-! ### Exponential generating series over characteristic-zero fields -/

section

open PowerSeries

private lemma algebraMap_inv_factorial_mul {F : Type*} [Field F] [CharZero F] {n k : ℕ}
    (hk : k ≤ n) :
    algebraMap ℚ F (k.factorial : ℚ)⁻¹ * algebraMap ℚ F ((n - k).factorial : ℚ)⁻¹ =
      (n.choose k : F) * algebraMap ℚ F (n.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ F) (n.choose k), ← map_mul, ← map_mul]
  congr 1
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk_ne, hnk_ne, hn_ne]
  linarith

/-- Exponential generating series for Eulerian polynomials over a characteristic-zero field $F$:
for every $u \in F$ with $1 - u \ne 0$,
$$
  \sum_{n = 0}^\infty \frac{A_n(u)}{(1 - u)^{n + 1}} \frac{X^n}{n!} = \frac{1}{1 - u e^X}.
$$ -/
theorem mk_eval_eulerianPoly_div_one_sub_pow_eq_inv {F : Type*} [Field F] [CharZero F]
    {u : F} (hu : 1 - u ≠ 0) :
    PowerSeries.mk (fun n ↦
        ((eulerianPoly F n).eval u / (1 - u) ^ (n + 1)) *
          algebraMap ℚ F (n.factorial : ℚ)⁻¹) =
      (1 - PowerSeries.C u * PowerSeries.exp F)⁻¹ := by
  have hconst : constantCoeff (1 - PowerSeries.C u * PowerSeries.exp F) ≠ 0 := by
    simpa using hu
  rw [eq_inv_iff_mul_eq_one hconst]
  ext n
  rw [mul_sub, mul_one, map_sub]
  rcases n with _ | m
  · simp only [coeff_mk, eulerianPoly_zero, Polynomial.eval_one, zero_add, pow_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, map_one, mul_one, coeff_one, ite_true,
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_mk, constantCoeff_C,
      constantCoeff_exp]
    have hmul : 1 / (1 - u) * u = u / (1 - u) := one_div_mul_eq_div (1 - u) u
    rw [hmul, ← sub_div, div_self hu]
  · set d : ℕ := m + 1
    have hd : 1 ≤ d := Nat.succ_pos m
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_eq_zero]
    have hcomm :
        PowerSeries.mk (fun n ↦
            ((eulerianPoly F n).eval u / (1 - u) ^ (n + 1)) *
              algebraMap ℚ F (n.factorial : ℚ)⁻¹) *
          (PowerSeries.C u * PowerSeries.exp F) =
        PowerSeries.C u *
          (PowerSeries.mk (fun n ↦
              ((eulerianPoly F n).eval u / (1 - u) ^ (n + 1)) *
                algebraMap ℚ F (n.factorial : ℚ)⁻¹) *
            PowerSeries.exp F) := by
      ring
    rw [hcomm, coeff_C_mul, coeff_mul, coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
        coeff k (PowerSeries.mk fun n ↦
          ((eulerianPoly F n).eval u / (1 - u) ^ (n + 1)) *
            algebraMap ℚ F (n.factorial : ℚ)⁻¹) *
          coeff j (PowerSeries.exp F))]
    have hsum :
        ∑ k ∈ Finset.range (d + 1),
            coeff k (PowerSeries.mk fun n ↦
              ((eulerianPoly F n).eval u / (1 - u) ^ (n + 1)) *
                algebraMap ℚ F (n.factorial : ℚ)⁻¹) *
              coeff (d - k) (PowerSeries.exp F) =
          (∑ k ∈ Finset.range (d + 1),
              (d.choose k : F) * (1 - u) ^ (d - k) * (eulerianPoly F k).eval u) /
            (1 - u) ^ (d + 1) * algebraMap ℚ F (d.factorial : ℚ)⁻¹ := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_mk, coeff_exp, one_div, mul_assoc, algebraMap_inv_factorial_mul hkd, ← mul_assoc]
      congr 1
      have h1u_k : (1 - u) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hu
      have h1u_d : (1 - u) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) hu
      have hexp : d + 1 = (d - k) + (k + 1) := by omega
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_eq_div_iff h1u_k h1u_d, hexp, pow_add]
      ring
    rw [hsum, ← mul_assoc, ← mul_div_assoc]
    congr 2
    have heval := congr_arg (Polynomial.evalRingHom u)
      (eulerianPoly_eq_X_mul_sum_choose F hd)
    simp only [map_mul, map_sum, map_pow, map_sub, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at heval
    exact heval

end

/-! ### Exponential generating series over `RatFunc K` -/

/-- For any field $K$ and $m \ge 1$, the rational function $1 - X^m \in K(X)$ is nonzero. -/
theorem one_sub_X_pow_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    (1 - RatFunc.X ^ m : K⟮X⟯) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ m : K[X]) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun p : K[X] ↦ p.coeff 0) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_X_pow,
      ite_eq_right (show (0 : ℕ) ≠ m by omega), sub_zero, Polynomial.coeff_zero] at h0
    exact one_ne_zero h0
  have halg : (1 - RatFunc.X ^ m : K⟮X⟯) = algebraMap K[X] K⟮X⟯ (1 - Polynomial.X ^ m) := by
    simp
  rw [halg]
  exact RatFunc.algebraMap_ne_zero hpoly

/-- For any field $K$, the rational function $1 - X \in K(X)$ is nonzero. -/
theorem one_sub_X_ne_zero (K : Type*) [Field K] : (1 - RatFunc.X : K⟮X⟯) ≠ 0 := by
  simpa using one_sub_X_pow_ne_zero K le_rfl

/-- Over any characteristic-zero field $K$, the power series $1 - X e^y \in K(X)\llbracket y
\rrbracket$ is a unit. -/
theorem isUnit_one_sub_X_mul_exp (K : Type*) [Field K] [CharZero K] :
    IsUnit (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  simpa using one_sub_X_ne_zero K

/-- Over any characteristic-zero field $K$ and for every $m \ge 1$, the rescaled power series
$1 - X^m e^{m y} \in K(X)\llbracket y \rrbracket$ is a unit. -/
theorem isUnit_one_sub_X_pow_mul_rescale_exp (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) :
    IsUnit (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
      PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.exp, PowerSeries.rescale_mk,
      PowerSeries.coeff_mk]
    simp
  simpa [hconst] using one_sub_X_pow_ne_zero K hm

private lemma eval_eulerianPoly_X_pow (K : Type*) [Field K] (n m : ℕ) :
    (eulerianPoly K⟮X⟯ n).eval (RatFunc.X ^ m : K⟮X⟯) =
      algebraMap K[X] K⟮X⟯ ((eulerianPoly K n).comp (Polynomial.X ^ m)) := by
  calc
    (eulerianPoly K⟮X⟯ n).eval (RatFunc.X ^ m : K⟮X⟯)
      = ((eulerianPoly K n).map (algebraMap K K⟮X⟯)).eval (RatFunc.X ^ m : K⟮X⟯) := by
        rw [map_eulerianPoly]
    _ = Polynomial.aeval (RatFunc.X ^ m : K⟮X⟯) (eulerianPoly K n) := by
        rw [Polynomial.eval_map, Polynomial.aeval_def]
    _ = Polynomial.aeval (Polynomial.aeval (RatFunc.X : K⟮X⟯) (Polynomial.X ^ m : K[X]))
          (eulerianPoly K n) := by
        simp
    _ = Polynomial.aeval (RatFunc.X : K⟮X⟯)
          ((eulerianPoly K n).comp (Polynomial.X ^ m)) := by
        rw [Polynomial.aeval_comp]
    _ = algebraMap K[X] K⟮X⟯ ((eulerianPoly K n).comp (Polynomial.X ^ m)) :=
        RatFunc.aeval_X_left_eq_algebraMap _

/-- **Exponential generating function for Eulerian polynomials** in $K(X)\llbracket y \rrbracket$:
over any characteristic-zero field $K$,
$$
  \sum_{n = 0}^\infty \frac{A_n(X)}{(1 - X)^{n + 1}} \frac{y^n}{n!} = \frac{1}{1 - X e^y}.
$$ -/
theorem eulerianGeneratingSeries_eq_inv (K : Type*) [Field K] [CharZero K] :
    PowerSeries.mk (fun n ↦
        (algebraMap K[X] K⟮X⟯ (eulerianPoly K n) /
          (1 - RatFunc.X) ^ (n + 1)) *
          algebraMap ℚ K⟮X⟯ (n.factorial : ℚ)⁻¹) =
      (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹ := by
  rw [← mk_eval_eulerianPoly_div_one_sub_pow_eq_inv (one_sub_X_ne_zero K)]
  congr 1
  ext n
  have heval := eval_eulerianPoly_X_pow K n 1
  simp only [pow_one, Polynomial.comp_X] at heval
  rw [← heval]

private lemma factorial_mul_algebraMap_inv {F : Type*} [Field F] [CharZero F] (n : ℕ)
    (x : F) :
    (n.factorial : F) * (x * algebraMap ℚ F (n.factorial : ℚ)⁻¹) = x := by
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (n.factorial : F) * (x * algebraMap ℚ F (n.factorial : ℚ)⁻¹)
      = x * (algebraMap ℚ F (n.factorial : ℚ) * algebraMap ℚ F (n.factorial : ℚ)⁻¹) := by
        rw [map_natCast]; ring
    _ = x * algebraMap ℚ F ((n.factorial : ℚ) * (n.factorial : ℚ)⁻¹) := by rw [← map_mul]
    _ = x := by rw [mul_inv_cancel₀ hn_ne, map_one, mul_one]

/-- Coefficient extraction for $(1 - X e^y)^{-1}$ in $K(X)\llbracket y \rrbracket$: for every
$n \in \mathbb{N}$, multiplying the $n$-th coefficient by $n!$ yields
$A_n(X) / (1 - X)^{n + 1}$. -/
theorem factorial_mul_coeff_inv_one_sub_X_mul_exp (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    (n.factorial : K⟮X⟯) *
        PowerSeries.coeff n
          (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹ =
      algebraMap K[X] K⟮X⟯ (eulerianPoly K n) /
        (1 - RatFunc.X) ^ (n + 1) := by
  rw [← eulerianGeneratingSeries_eq_inv K, PowerSeries.coeff_mk, factorial_mul_algebraMap_inv]

/-- Coefficient extraction for the rescaled series $(1 - X^m e^{m y})^{-1}$ in
$K(X)\llbracket y \rrbracket$: for every $m \ge 1$ and $n \in \mathbb{N}$, multiplying the $n$-th
coefficient by $n!$ yields $m^n A_n(X^m) / (1 - X^m)^{n + 1}$. -/
theorem factorial_mul_coeff_inv_one_sub_X_pow_mul_rescale_exp
    (K : Type*) [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (n.factorial : K⟮X⟯) *
        PowerSeries.coeff n
          (1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
            PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯))⁻¹ =
      (m : K⟮X⟯) ^ n *
        (algebraMap K[X] K⟮X⟯ ((eulerianPoly K n).comp (Polynomial.X ^ m)) /
          (1 - RatFunc.X ^ m) ^ (n + 1)) := by
  set ψ : K⟮X⟯⟦X⟧ := 1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) * PowerSeries.exp K⟮X⟯
  have hψ_const : PowerSeries.constantCoeff ψ ≠ 0 := by
    simpa [ψ] using one_sub_X_pow_ne_zero K hm
  have hresc_C (c : K⟮X⟯) :
      PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.C c) = PowerSeries.C c := by
    ext k
    rw [PowerSeries.coeff_rescale]
    rcases k with _ | k <;> simp [PowerSeries.coeff_C]
  have hresc_ψ :
      1 - PowerSeries.C (RatFunc.X ^ m : K⟮X⟯) *
          PowerSeries.rescale (m : K⟮X⟯) (PowerSeries.exp K⟮X⟯) =
        PowerSeries.rescale (m : K⟮X⟯) ψ := by
    rw [map_sub, map_one, map_mul, hresc_C]
  have hresc_const : PowerSeries.constantCoeff (PowerSeries.rescale (m : K⟮X⟯) ψ) ≠ 0 := by
    rw [← hresc_ψ]
    exact isUnit_iff_ne_zero.mp
      (PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_one_sub_X_pow_mul_rescale_exp K hm))
  have hinv_resc :
      (PowerSeries.rescale (m : K⟮X⟯) ψ)⁻¹ = PowerSeries.rescale (m : K⟮X⟯) ψ⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hresc_const, ← map_mul,
      PowerSeries.inv_mul_cancel ψ hψ_const, map_one]
  have hψ_inv :
      ψ⁻¹ = PowerSeries.mk (fun k ↦
        (algebraMap K[X] K⟮X⟯ ((eulerianPoly K k).comp (Polynomial.X ^ m)) /
          (1 - RatFunc.X ^ m) ^ (k + 1)) *
          algebraMap ℚ K⟮X⟯ (k.factorial : ℚ)⁻¹) := by
    rw [← mk_eval_eulerianPoly_div_one_sub_pow_eq_inv (one_sub_X_pow_ne_zero K hm)]
    congr 1
    ext k
    rw [eval_eulerianPoly_X_pow]
  rw [hresc_ψ, hinv_resc, hψ_inv, PowerSeries.rescale_mk, PowerSeries.coeff_mk, ← mul_assoc,
    mul_comm (n.factorial : K⟮X⟯) ((m : K⟮X⟯) ^ n), mul_assoc, factorial_mul_algebraMap_inv]

/-- Uniqueness characterization of the Eulerian polynomials via their exponential generating
function: a sequence of polynomials $P_n(X) \in K[X]$ satisfies
$$
  \sum_{n = 0}^\infty \frac{P_n(X)}{(1 - X)^{n + 1}} \frac{y^n}{n!} = \frac{1}{1 - X e^y}
$$
in $K(X)\llbracket y \rrbracket$ if and only if $P_n = A_n$ for all $n \in \mathbb{N}$. -/
theorem mk_div_one_sub_X_pow_eq_inv_iff (K : Type*) [Field K] [CharZero K] (P : ℕ → K[X]) :
    PowerSeries.mk (fun n ↦
        (algebraMap K[X] K⟮X⟯ (P n) / (1 - RatFunc.X) ^ (n + 1)) *
          algebraMap ℚ K⟮X⟯ (n.factorial : ℚ)⁻¹) =
      (1 - PowerSeries.C (RatFunc.X : K⟮X⟯) * PowerSeries.exp K⟮X⟯)⁻¹ ↔
      ∀ n, P n = eulerianPoly K n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← eulerianGeneratingSeries_eq_inv K] at h
    have hn := congr_arg (PowerSeries.coeff n) h
    simp only [PowerSeries.coeff_mk] at hn
    have hfac_ne : algebraMap ℚ K⟮X⟯ (n.factorial : ℚ)⁻¹ ≠ 0 := by
      rw [map_ne_zero_iff (algebraMap ℚ K⟮X⟯) (RingHom.injective _)]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hdiv := mul_right_cancel₀ hfac_ne hn
    have hpow_ne : ((1 - RatFunc.X : K⟮X⟯) ^ (n + 1)) ≠ 0 :=
      pow_ne_zero (n + 1) (one_sub_X_ne_zero K)
    have halg : algebraMap K[X] K⟮X⟯ (P n) =
        algebraMap K[X] K⟮X⟯ (eulerianPoly K n) :=
      (div_left_inj₀ hpow_ne).mp hdiv
    exact RatFunc.algebraMap_injective K halg
  · simp_rw [h]
    exact eulerianGeneratingSeries_eq_inv K

end Papers.arxiv_2101_07384
