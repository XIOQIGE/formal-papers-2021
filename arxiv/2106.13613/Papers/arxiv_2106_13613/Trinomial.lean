module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Cai Liu, "On the divisibility of
   $q$-trinomial coefficients", arXiv:2106.13613, https://arxiv.org/abs/2106.13613, DOI:
   https://doi.org/10.1007/s11139-022-00558-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.RingTheory.HabiroRing.QFallingFactorial

/-!
# Trinomial Coefficients and Andrews--Baxter $q$-Trinomial Coefficients

The classical integer-offset trinomial coefficients $\binom{n}{j}$ ($n \in \mathbb{N}$,
$j \in \mathbb{Z}$) are defined as the coefficients of the shifted generating polynomial
\[
  (1 + X + X^2)^n = \sum_{j = -n}^{n} \binom{n}{j} X^{j + n}.
\]
They admit two classical binomial-sum representations (recorded by Sills): a positive double
binomial sum $\sum_{k = 0}^n \binom{n}{k} \binom{n - k}{k + j}$ and an alternating binomial sum
$\sum_{k = 0}^n (-1)^k \binom{n}{k} \binom{2n - 2k}{n - j - k}$.

Among the six $q$-analogues of trinomial coefficients introduced by Andrews and Baxter (1987) in
their solution of the generalized hard-hexagon model, the primary polynomial $q$-trinomial
coefficient is given by
\[
  \binom{n}{j}_q = \sum_{k = 0}^{n} q^{k(k + j)} \binom{n}{k}_q \binom{n - k}{k + j}_q,
\]
where $\binom{m}{r}_q$ denotes the Gaussian $q$-binomial coefficient extended by zero outside
$0 \le r \le m$. Because $\binom{n - k}{k + j}_q = 0$ whenever $k + j < 0$, every nonzero summand
has $k(k + j) \ge 0$, so $\binom{n}{j}_q$ is well-defined over any semiring without inverting $q$,
while agreeing in the rational function field $R(X)$ with the signed-exponent sum involving
$X^{k(k + j)}$ and the rational product formula for $\binom{n}{r}_X$.

This module formalizes the classical integer-offset trinomial coefficients, their generating
expansion and both Sills formulas, the piecewise integer-bottom Gaussian $q$-binomial API and its
rational-function product representation in $R(X)$, the characteristic-free Andrews--Baxter
$q$-trinomial coefficients `qTrinom` and their universal polynomial lifts `polyQTrinom`,
specialization at $q = 1$, negation symmetry, the exact integer-power sum in $R(X)$, the
half-range sum truncations for $\binom{n}{0}_q$ and $\binom{2n}{n}_q$, and concrete polynomial
evaluations, all inside `namespace Papers.arxiv_2106_13613`.

## Main declarations

- `Papers.arxiv_2106_13613.trinomialCoeff`: classical integer-offset trinomial coefficient
  $\binom{n}{j} \in \mathbb{N}$ for $n \in \mathbb{N}$ and $j \in \mathbb{Z}$.
- `Papers.arxiv_2106_13613.trinomialCoeff_succ`,
  `Papers.arxiv_2106_13613.trinomialCoeff_neg`: three-term recurrence and negation symmetry
  $\binom{n}{-j} = \binom{n}{j}$.
- `Papers.arxiv_2106_13613.one_add_X_add_X_sq_pow_eq_sum_trinomialCoeff`: generating polynomial
  expansion of $(1 + X + X^2)^n$ over `Finset.Icc (-n) n`.
- `Papers.arxiv_2106_13613.trinomialCoeff_eq_sum_choose_mul_choose`,
  `Papers.arxiv_2106_13613.trinomialCoeff_eq_alternating_sum_choose`: Sills' positive and
  alternating binomial sum formulas for $\binom{n}{j}$ across all $n \in \mathbb{N}$ and
  $j \in \mathbb{Z}$.
- `Papers.arxiv_2106_13613.extendZero_qBinom_eq_zero_of_gt`,
  `Papers.arxiv_2106_13613.extendZero_qBinom_eq_ite`,
  `Papers.arxiv_2106_13613.qBinom_mul_prod_one_sub_pow`,
  `Papers.arxiv_2106_13613.extendZero_qBinom_ratFunc_eq_ite`: integer-bottom Gaussian
  $q$-binomial boundary API, denominator-cleared product identity, and piecewise rational product
  formula in `R⟮X⟯`.
- `Papers.arxiv_2106_13613.qTrinom`, `Papers.arxiv_2106_13613.polyQTrinom`: Andrews--Baxter
  $q$-trinomial coefficient $\binom{n}{j}_q$ over any semiring and its universal polynomial lift
  $\binom{n}{j}_X \in R[X]$.
- `Papers.arxiv_2106_13613.qTrinom_neg`, `Papers.arxiv_2106_13613.qTrinom_one_left`,
  `Papers.arxiv_2106_13613.polyQTrinom_eval_one`,
  `Papers.arxiv_2106_13613.algebraMap_polyQTrinom_eq_sum_zpow`: negation symmetry, classical
  $q = 1$ specialization, and exact signed-exponent expansion in `R⟮X⟯`.
- `Papers.arxiv_2106_13613.qTrinom_zero_right_eq_sum`,
  `Papers.arxiv_2106_13613.qTrinom_zero_right_eq_one_add_sum_Icc`,
  `Papers.arxiv_2106_13613.qTrinom_two_mul_self_eq_sum`,
  `Papers.arxiv_2106_13613.qTrinom_two_mul_self_eq_qBinom_add_sum_Icc` (and `polyQTrinom`
  counterparts): half-range sum truncations for $\binom{n}{0}_q$ and $\binom{2n}{n}_q$.

## Source correspondence

Corresponds to `main.tex`:

- Section 1, `\eqref{new-1}` (lines 66--70): `trinomialCoeff`,
  `one_add_X_add_X_sq_pow_eq_sum_trinomialCoeff`.
- Section 1, Sills' two trinomial formulas (lines 71--78):
  `trinomialCoeff_eq_sum_choose_mul_choose`, `trinomialCoeff_eq_alternating_sum_choose`.
- Section 1, piecewise $q$-binomial product definition (lines 86--92):
  `extendZero_qBinom_eq_ite`, `extendZero_qBinom_ratFunc_eq_ite`.
- Section 1, `\eqref{new-2}` (lines 80--85): `qTrinom`, `polyQTrinom`, `qTrinom_one_left`,
  `algebraMap_polyQTrinom_eq_sum_zpow`.
- Section 3 (lines 238--242): `qTrinom_zero_right_eq_sum`,
  `qTrinom_zero_right_eq_one_add_sum_Icc`, `polyQTrinom_zero_right_eq_sum`,
  `polyQTrinom_zero_right_eq_one_add_sum_Icc`.
- Section 4 (lines 265--268): `qTrinom_two_mul_self_eq_sum`,
  `qTrinom_two_mul_self_eq_qBinom_add_sum_Icc`, `polyQTrinom_two_mul_self_eq_sum`,
  `polyQTrinom_two_mul_self_eq_polyQBinom_add_sum_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_13613

open QAnalogue

section ClassicalTrinomial
open scoped Polynomial

/-- The classical integer-offset trinomial coefficient $\binom{n}{j} \in \mathbb{N}$ for
$n \in \mathbb{N}$ and $j \in \mathbb{Z}$, defined as the coefficient of $X^{j + n}$ in
$(1 + X + X^2)^n \in \mathbb{N}[X]$ for $-n \le j \le n$ and $0$ otherwise. -/
noncomputable def trinomialCoeff (n : ℕ) (j : ℤ) : ℕ :=
  if -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) then
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (j + (n : ℤ)).toNat
  else 0

/-- Explicit unfolding of `trinomialCoeff`. -/
lemma trinomialCoeff_def (n : ℕ) (j : ℤ) :
    trinomialCoeff n j =
      if -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ) then
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (j + (n : ℤ)).toNat
      else 0 := rfl

/-- Base evaluation of `trinomialCoeff` at $n = 0$: $\binom{0}{j} = 1$ if $j = 0$ and $0$
otherwise. -/
@[simp, grind =] lemma trinomialCoeff_zero_left (j : ℤ) :
    trinomialCoeff 0 j = if j = 0 then 1 else 0 := by
  rw [trinomialCoeff_def]; by_cases hj : j = 0
  · subst hj; simp
  · rw [ite_eq_right (by omega), ite_eq_right hj]

/-- Lower vanishing of `trinomialCoeff`: $\binom{n}{j} = 0$ for $j < -n$. -/
lemma trinomialCoeff_eq_zero_of_lt_neg {n : ℕ} {j : ℤ} (h : j < -(n : ℤ)) :
    trinomialCoeff n j = 0 := by rw [trinomialCoeff_def, ite_eq_right (by omega)]

/-- Upper vanishing of `trinomialCoeff`: $\binom{n}{j} = 0$ for $n < j$. -/
lemma trinomialCoeff_eq_zero_of_gt {n : ℕ} {j : ℤ} (h : (n : ℤ) < j) :
    trinomialCoeff n j = 0 := by rw [trinomialCoeff_def, ite_eq_right (by omega)]

/-- Within the support interval $-n \le j \le n$, `trinomialCoeff n j` equals the
$(j + n)$-th coefficient of $(1 + X + X^2)^n \in \mathbb{N}[X]$. -/
lemma trinomialCoeff_eq_coeff {n : ℕ} {j : ℤ} (hlo : -(n : ℤ) ≤ j) (hhi : j ≤ (n : ℤ)) :
    trinomialCoeff n j =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (j + (n : ℤ)).toNat := by
  rw [trinomialCoeff_def, ite_eq_left ⟨hlo, hhi⟩]

private lemma natDegree_one_add_X_add_X_sq_pow_le {R : Type*} [Semiring R] (n : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) ^ n).natDegree ≤ 2 * n := by
  have hbase : (1 + Polynomial.X + Polynomial.X ^ 2 : R[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_X_le.trans (by decide))))
      (Polynomial.natDegree_X_pow_le 2))
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma coeff_two_mul_one_add_X_add_X_sq_pow (n : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).coeff (2 * n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    set p : ℕ[X] := (1 + Polynomial.X + Polynomial.X ^ 2) ^ n
    have hpdeg : p.natDegree ≤ 2 * n := natDegree_one_add_X_add_X_sq_pow_le n
    have hexp : (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ (n + 1) =
        p + p * Polynomial.X + p * Polynomial.X ^ 2 := by
      rw [pow_succ]; change p * (1 + Polynomial.X + Polynomial.X ^ 2) = _
      rw [mul_add, mul_add, mul_one]
    rw [hexp, show 2 * (n + 1) = 2 * n + 2 by omega, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2 * n + 2),
      show 2 * n + 2 = (2 * n + 1) + 1 from rfl, Polynomial.coeff_mul_X,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2 * n + 1),
      show (2 * n + 1) + 1 = 2 * n + 2 from rfl, Polynomial.coeff_mul_X_pow, zero_add, zero_add,
      ih]

/-- Right boundary evaluation $\binom{n}{n} = 1$. -/
@[simp, grind =] lemma trinomialCoeff_self_right (n : ℕ) : trinomialCoeff n (n : ℤ) = 1 := by
  rw [trinomialCoeff_eq_coeff (by omega) (le_refl _),
    show ((n : ℤ) + (n : ℤ)).toNat = 2 * n by omega]
  exact coeff_two_mul_one_add_X_add_X_sq_pow n

/-- Left boundary evaluation $\binom{n}{-n} = 1$. -/
@[simp, grind =] lemma trinomialCoeff_neg_self_right (n : ℕ) : trinomialCoeff n (-(n : ℤ)) = 1 := by
  rw [trinomialCoeff_eq_coeff (le_refl _) (by omega), neg_add_cancel, Int.toNat_zero,
    Polynomial.coeff_zero_eq_eval_zero]; simp

private lemma coeff_one_add_X_add_X_sq_pow_nat (n m : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).coeff m =
      trinomialCoeff n ((m : ℤ) - (n : ℤ)) := by
  rcases le_or_gt m (2 * n) with hle | hgt
  · rw [trinomialCoeff_eq_coeff (by omega) (by omega),
      show ((m : ℤ) - (n : ℤ) + (n : ℤ)).toNat = m by omega]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_one_add_X_add_X_sq_pow_le n).trans_lt hgt),
      trinomialCoeff_eq_zero_of_gt (by omega)]

/-- Every coefficient of $(1 + X + X^2)^n \in R[X]$ at degree $m \in \mathbb{N}$ equals the cast of
`trinomialCoeff n (m - n)` over any semiring `R`. -/
lemma coeff_one_add_X_add_X_sq_pow {R : Type*} [Semiring R] (n m : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) ^ n).coeff m =
      (trinomialCoeff n ((m : ℤ) - (n : ℤ)) : R) := by
  have hmap : (((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).map (Nat.castRingHom R)) =
      (1 + Polynomial.X + Polynomial.X ^ 2 : R[X]) ^ n := by simp [Polynomial.map_pow]
  rw [← hmap, Polynomial.coeff_map, coeff_one_add_X_add_X_sq_pow_nat, Nat.coe_castRingHom]

/-- Three-term Pascal-type recurrence
$\binom{n + 1}{j} = \binom{n}{j - 1} + \binom{n}{j} + \binom{n}{j + 1}$ for all $n \in \mathbb{N}$
and $j \in \mathbb{Z}$. -/
theorem trinomialCoeff_succ (n : ℕ) (j : ℤ) :
    trinomialCoeff (n + 1) j =
      trinomialCoeff n (j - 1) + trinomialCoeff n j + trinomialCoeff n (j + 1) := by
  rcases lt_or_ge j (-((n + 1 : ℕ) : ℤ)) with hlt | hge
  · rw [trinomialCoeff_eq_zero_of_lt_neg hlt, trinomialCoeff_eq_zero_of_lt_neg (by omega),
      trinomialCoeff_eq_zero_of_lt_neg (by omega), trinomialCoeff_eq_zero_of_lt_neg (by omega)]
  · set m : ℕ := (j + ((n + 1 : ℕ) : ℤ)).toNat
    have hj : j = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
    rw [hj, ← coeff_one_add_X_add_X_sq_pow_nat (n + 1) m]
    set p : ℕ[X] := (1 + Polynomial.X + Polynomial.X ^ 2) ^ n
    have hexp : (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ (n + 1) =
        Polynomial.X ^ 2 * p + Polynomial.X * p + p := by
      rw [pow_succ']; change (1 + Polynomial.X + Polynomial.X ^ 2) * p = _
      rw [add_mul, add_mul, one_mul]; abel
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add]
    have hp0 : p.coeff m = trinomialCoeff n ((m : ℤ) - ((n + 1 : ℕ) : ℤ) + 1) := by
      rw [coeff_one_add_X_add_X_sq_pow_nat]; congr 1; omega
    have hp1 : (Polynomial.X * p).coeff m = trinomialCoeff n ((m : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
      cases m with
      | zero => rw [Polynomial.coeff_X_mul_zero, trinomialCoeff_eq_zero_of_lt_neg (by omega)]
      | succ r => rw [Polynomial.coeff_X_mul, coeff_one_add_X_add_X_sq_pow_nat]; congr 1; omega
    have hp2 : (Polynomial.X ^ 2 * p).coeff m =
        trinomialCoeff n ((m : ℤ) - ((n + 1 : ℕ) : ℤ) - 1) := by
      rcases m with _ | _ | r
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by decide),
          trinomialCoeff_eq_zero_of_lt_neg (by omega)]
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by decide),
          trinomialCoeff_eq_zero_of_lt_neg (by omega)]
      · rw [Polynomial.coeff_X_pow_mul, coeff_one_add_X_add_X_sq_pow_nat]; congr 1; omega
    rw [hp2, hp1, hp0]

/-- Negation symmetry $\binom{n}{-j} = \binom{n}{j}$ of classical trinomial coefficients for all
$n \in \mathbb{N}$ and $j \in \mathbb{Z}$. -/
theorem trinomialCoeff_neg (n : ℕ) (j : ℤ) : trinomialCoeff n (-j) = trinomialCoeff n j := by
  induction n generalizing j with
  | zero => simp [neg_eq_zero]
  | succ n ih =>
    rw [trinomialCoeff_succ, trinomialCoeff_succ,
      show -j - 1 = -(j + 1) by omega, show -j + 1 = -(j - 1) by omega,
      ih (j + 1), ih j, ih (j - 1)]
    omega

/-- Generating polynomial expansion
$(1 + X + X^2)^n = \sum_{j = -n}^{n} \binom{n}{j} X^{j + n}$ over any commutative semiring `R`. -/
theorem one_add_X_add_X_sq_pow_eq_sum_trinomialCoeff {R : Type*} [CommSemiring R] (n : ℕ) :
    (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Polynomial.C (trinomialCoeff n j : R) * Polynomial.X ^ (j + (n : ℤ)).toNat := by
  ext m; rw [coeff_one_add_X_add_X_sq_pow, Polynomial.finsetSum_coeff]
  rcases le_or_gt m (2 * n) with hle | hgt
  · rw [Finset.sum_eq_single ((m : ℤ) - (n : ℤ))]
    · rw [Polynomial.coeff_C_mul_X_pow,
        ite_eq_left (by omega : m = ((m : ℤ) - (n : ℤ) + (n : ℤ)).toNat)]
    · intro j hj hne; rw [Finset.mem_Icc] at hj
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hmem; rw [Finset.mem_Icc] at hmem; omega
  · rw [trinomialCoeff_eq_zero_of_gt (by omega), Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma coeff_one_add_X_pow_eq_choose {R : Type*} [CommSemiring R] (d r : ℕ) :
    ((1 + Polynomial.X : R[X]) ^ d).coeff r = (d.choose r : R) := by
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

/-- Sills' positive binomial sum formula
$\binom{n}{j} = \sum_{k = 0}^n \binom{n}{k} \binom{n - k}{k + j}$, valid unconditionally for all
$n \in \mathbb{N}$ and all $j \in \mathbb{Z}$. -/
theorem trinomialCoeff_eq_sum_choose_mul_choose (n : ℕ) (j : ℤ) :
    trinomialCoeff n j =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * Int.extendZero (Nat.choose (n - k)) ((k : ℤ) + j) := by
  rcases lt_or_ge j (-(n : ℤ)) with hlt | hge
  · rw [trinomialCoeff_eq_zero_of_lt_neg hlt, eq_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [Int.extendZero_of_neg _ (by omega : (k : ℤ) + j < 0), mul_zero]
  · set m : ℕ := (j + (n : ℤ)).toNat
    have hj : j = (m : ℤ) - (n : ℤ) := by omega
    rw [hj, ← coeff_one_add_X_add_X_sq_pow_nat n m,
      show (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) =
        1 + Polynomial.X * (1 + Polynomial.X) by ring,
      add_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hterm : (1 : ℕ[X]) ^ k * (Polynomial.X * (1 + Polynomial.X)) ^ (n - k) *
        (n.choose k : ℕ[X]) =
        Polynomial.C (n.choose k) * (Polynomial.X ^ (n - k) * (1 + Polynomial.X) ^ (n - k)) := by
      rw [one_pow, one_mul, mul_pow, ← map_natCast Polynomial.C, Nat.cast_id, mul_comm]
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hkm : n - k ≤ m
    · rw [ite_eq_left hkm, coeff_one_add_X_pow_eq_choose, Nat.cast_id,
        Int.extendZero_of_nonneg _ (by omega : 0 ≤ (k : ℤ) + ((m : ℤ) - (n : ℤ))),
        show ((k : ℤ) + ((m : ℤ) - (n : ℤ))).toNat = m - (n - k) by omega]
    · rw [ite_eq_right hkm, Int.extendZero_of_neg _ (by omega : (k : ℤ) + ((m : ℤ) - (n : ℤ)) < 0),
        mul_zero]

/-- Sills' alternating binomial sum formula
$\binom{n}{j} = \sum_{k = 0}^n (-1)^k \binom{n}{k} \binom{2n - 2k}{n - j - k}$, valid
unconditionally in $\mathbb{Z}$ for all $n \in \mathbb{N}$ and all $j \in \mathbb{Z}$. -/
theorem trinomialCoeff_eq_alternating_sum_choose (n : ℕ) (j : ℤ) :
    (trinomialCoeff n j : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (n.choose k : ℤ) *
          (↑(Int.extendZero (Nat.choose (2 * n - 2 * k)) ((n : ℤ) - j - k)) : ℤ) := by
  rcases lt_or_ge (n : ℤ) j with hgt | hle
  · rw [trinomialCoeff_eq_zero_of_gt hgt, Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Int.extendZero_of_neg _ (by omega : (n : ℤ) - j - k < 0), Nat.cast_zero, mul_zero]
  · set m : ℕ := ((n : ℤ) - j).toNat
    have hjneg : -j = (m : ℤ) - (n : ℤ) := by omega
    rw [← trinomialCoeff_neg, hjneg, ← coeff_one_add_X_add_X_sq_pow (R := ℤ) n m,
      show (1 + Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) =
        (-Polynomial.X) + (1 + Polynomial.X) ^ 2 by ring,
      add_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hterm : (-Polynomial.X : ℤ[X]) ^ k * ((1 + Polynomial.X) ^ 2) ^ (n - k) *
        (n.choose k : ℤ[X]) =
        Polynomial.C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) *
          (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * n - 2 * k)) := by
      rw [neg_eq_neg_one_mul (Polynomial.X : ℤ[X]), mul_pow, ← pow_mul, Nat.mul_sub_left_distrib,
        map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm, coeff_one_add_X_pow_eq_choose,
        Int.extendZero_of_nonneg _ (by omega : 0 ≤ (n : ℤ) - j - k),
        show ((n : ℤ) - j - k).toNat = m - k by omega]
    · rw [ite_eq_right hkm, Int.extendZero_of_neg _ (by omega : (n : ℤ) - j - k < 0),
        Nat.cast_zero, mul_zero]

end ClassicalTrinomial

section ExtendZeroQBinom

/-- Negative-bottom vanishing of the zero-extended Gaussian $q$-binomial coefficient:
for $m < 0$, $\binom{n}{m}_q = 0$ in any semiring `A`. -/
lemma extendZero_qBinom_eq_zero_of_neg {A : Type*} [Semiring A] (q : A) (n : ℕ) {m : ℤ}
    (hm : m < 0) : Int.extendZero (qBinom q n) m = 0 :=
  Int.extendZero_of_neg (qBinom q n) hm

/-- Upper-bottom vanishing of the zero-extended Gaussian $q$-binomial coefficient:
for $n < m$, $\binom{n}{m}_q = 0$ in any semiring `A`. -/
lemma extendZero_qBinom_eq_zero_of_gt {A : Type*} [Semiring A] (q : A) {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) : Int.extendZero (qBinom q n) m = 0 := by
  rw [Int.extendZero_of_nonneg _ (by omega : 0 ≤ m)]
  exact qBinom_eq_zero_of_lt q (by omega : n < m.toNat)

/-- Piecewise characterization of `Int.extendZero (qBinom q n) m` over any semiring `A`:
it agrees with `qBinom q n m.toNat` on $0 \le m \le n$ and vanishes outside $[0, n]$. -/
lemma extendZero_qBinom_eq_ite {A : Type*} [Semiring A] (q : A) (n : ℕ) (m : ℤ) :
    Int.extendZero (qBinom q n) m =
      if 0 ≤ m ∧ m ≤ (n : ℤ) then qBinom q n m.toNat else 0 := by
  rcases lt_or_ge m 0 with hneg | hnonneg
  · rw [Int.extendZero_of_neg _ hneg, ite_eq_right (by omega)]
  · rcases le_or_gt m (n : ℤ) with hle | hgt
    · rw [Int.extendZero_of_nonneg _ hnonneg, ite_eq_left ⟨hnonneg, hle⟩]
    · rw [extendZero_qBinom_eq_zero_of_gt q hgt, ite_eq_right (by omega)]

/-- Denominator-cleared product formula for Gaussian $q$-binomial coefficients over any commutative
ring `A`: for all $n, k \in \mathbb{N}$,
$\binom{n}{k}_q \prod_{i = 0}^{k - 1} (1 - q^{i + 1}) = \prod_{i = 0}^{k - 1} (1 - q^{n - i})$. -/
theorem qBinom_mul_prod_one_sub_pow {A : Type*} [CommRing A] (q : A) (n k : ℕ) :
    qBinom q n k * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1)) =
      ∏ i ∈ Finset.range k, (1 - q ^ (n - i)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [qBinom_zero_left_succ, zero_mul, Finset.prod_range_succ' (fun i ↦ 1 - q ^ (0 - i)) k]
      simp
    | succ d =>
      have habs : qBinom q (d + 1) (k + 1) * (1 - q ^ (k + 1)) =
          (1 - q ^ (d + 1)) * qBinom q d k := by
        calc
          qBinom q (d + 1) (k + 1) * (1 - q ^ (k + 1))
            = (qBinom q (d + 1) (k + 1) * qInt q (k + 1)) * (1 - q) := by
                rw [← one_sub_mul_qInt]; ring
          _ = (qInt q (d + 1) * qBinom q d k) * (1 - q) := by rw [qBinom_succ_mul_qInt]
          _ = ((1 - q) * qInt q (d + 1)) * qBinom q d k := by ring
          _ = (1 - q ^ (d + 1)) * qBinom q d k := by rw [one_sub_mul_qInt]
      calc
        qBinom q (d + 1) (k + 1) * ∏ i ∈ Finset.range (k + 1), (1 - q ^ (i + 1))
          = (qBinom q (d + 1) (k + 1) * (1 - q ^ (k + 1))) *
              ∏ i ∈ Finset.range k, (1 - q ^ (i + 1)) := by rw [Finset.prod_range_succ]; ring
        _ = (1 - q ^ (d + 1)) * (qBinom q d k * ∏ i ∈ Finset.range k, (1 - q ^ (i + 1))) := by
              rw [habs, mul_assoc]
        _ = (1 - q ^ (d + 1)) * ∏ i ∈ Finset.range k, (1 - q ^ (d - i)) := by rw [ih d]
        _ = ∏ i ∈ Finset.range (k + 1), (1 - q ^ (d + 1 - i)) := by
              rw [Finset.prod_range_succ' (fun i ↦ 1 - q ^ (d + 1 - i)) k]
              simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]

end ExtendZeroQBinom

section RatFuncQBinom
open scoped Polynomial RatFunc

private lemma prod_one_sub_ratFunc_X_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - (RatFunc.X : R⟮X⟯) ^ (i + 1))) ≠ 0 := by
  have hmap : (∏ i ∈ Finset.range k, (1 - (RatFunc.X : R⟮X⟯) ^ (i + 1))) =
      algebraMap R[X] R⟮X⟯ (polyQPochhammer R k) := by
    rw [polyQPochhammer_def, qPochhammer_self_eq_prod_range, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hmap]
  exact RatFunc.algebraMap_ne_zero (isRegular_polyQPochhammer R k).ne_zero

/-- Rational-function product representation of $\binom{n}{k}_X$ in $R(X)$ (`RatFunc R`) over any
integral domain `R`. -/
theorem qBinom_ratFunc_eq_div {R : Type*} [CommRing R] [IsDomain R] (n k : ℕ) :
    qBinom (RatFunc.X : R⟮X⟯) n k =
      (∏ i ∈ Finset.range k, (1 - (RatFunc.X : R⟮X⟯) ^ (n - i))) /
        (∏ i ∈ Finset.range k, (1 - (RatFunc.X : R⟮X⟯) ^ (i + 1))) := by
  rw [eq_div_iff (prod_one_sub_ratFunc_X_pow_ne_zero k)]
  exact qBinom_mul_prod_one_sub_pow (RatFunc.X : R⟮X⟯) n k

/-- Piecewise rational-function product formula for the integer-bottom Gaussian $q$-binomial
coefficient in $R(X)$ (`RatFunc R`) over any integral domain `R`. -/
theorem extendZero_qBinom_ratFunc_eq_ite {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (m : ℤ) :
    Int.extendZero (qBinom (RatFunc.X : R⟮X⟯) n) m =
      if 0 ≤ m ∧ m ≤ (n : ℤ) then
        (∏ i ∈ Finset.range m.toNat, (1 - (RatFunc.X : R⟮X⟯) ^ (n - i))) /
          (∏ i ∈ Finset.range m.toNat, (1 - (RatFunc.X : R⟮X⟯) ^ (i + 1)))
      else 0 := by
  rw [extendZero_qBinom_eq_ite]; split_ifs with h
  · exact qBinom_ratFunc_eq_div n m.toNat
  · rfl

end RatFuncQBinom

section QTrinomSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The Andrews--Baxter $q$-trinomial coefficient
$\binom{n}{j}_q = \sum_{k = 0}^n q^{k(k + j)} \binom{n}{k}_q \binom{n - k}{k + j}_q$ over any
semiring `A`. Whenever $k + j < 0$, the factor `Int.extendZero (qBinom q (n - k)) (k + j)`
vanishes, whereas for $k + j \ge 0$ we have $k(k + j) \ge 0$. -/
def qTrinom (q : A) (n : ℕ) (j : ℤ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ ((k : ℤ) * ((k : ℤ) + j)).toNat * qBinom q n k *
      Int.extendZero (qBinom q (n - k)) ((k : ℤ) + j)

/-- Explicit sum unfolding of `qTrinom`. -/
lemma qTrinom_def (q : A) (n : ℕ) (j : ℤ) :
    qTrinom q n j =
      ∑ k ∈ Finset.range (n + 1),
        q ^ ((k : ℤ) * ((k : ℤ) + j)).toNat * qBinom q n k *
          Int.extendZero (qBinom q (n - k)) ((k : ℤ) + j) := rfl

/-- Every ring homomorphism between semirings preserves Andrews--Baxter $q$-trinomial
coefficients. -/
@[simp, grind =] lemma map_qTrinom (f : A →+* B) (q : A) (n : ℕ) (j : ℤ) :
    f (qTrinom q n j) = qTrinom (f q) n j := by
  rw [qTrinom_def, qTrinom_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_qBinom, Int.map_extendZero]
  simp only [map_qBinom]

/-- Base evaluation of `qTrinom` at $n = 0$: $\binom{0}{j}_q = 1$ if $j = 0$ and $0$
otherwise. -/
@[simp, grind =] lemma qTrinom_zero_left (q : A) (j : ℤ) :
    qTrinom q 0 j = if j = 0 then 1 else 0 := by
  rw [qTrinom_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, zero_mul, Int.toNat_zero, pow_zero, qBinom_zero_right, mul_one,
    Nat.sub_zero, zero_add, one_mul, extendZero_qBinom_eq_ite]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [ite_eq_right (by omega), ite_eq_right hj]

/-- Lower vanishing of `qTrinom`: $\binom{n}{j}_q = 0$ for $j < -n$ in any semiring `A`. -/
lemma qTrinom_eq_zero_of_lt_neg (q : A) {n : ℕ} {j : ℤ} (h : j < -(n : ℤ)) :
    qTrinom q n j = 0 := by
  rw [qTrinom_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [Int.extendZero_of_neg _ (by omega : (k : ℤ) + j < 0), mul_zero]

/-- Upper vanishing of `qTrinom`: $\binom{n}{j}_q = 0$ for $n < j$ in any semiring `A`. -/
lemma qTrinom_eq_zero_of_gt (q : A) {n : ℕ} {j : ℤ} (h : (n : ℤ) < j) :
    qTrinom q n j = 0 := by
  rw [qTrinom_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [extendZero_qBinom_eq_zero_of_gt q (by omega : ((n - k : ℕ) : ℤ) < (k : ℤ) + j), mul_zero]

/-- Right boundary evaluation $\binom{n}{n}_q = 1$ in any semiring `A`. -/
@[simp, grind =] lemma qTrinom_self_right (q : A) (n : ℕ) : qTrinom q n (n : ℤ) = 1 := by
  rw [qTrinom_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [extendZero_qBinom_eq_zero_of_gt q (by omega : ((n - k : ℕ) : ℤ) < (k : ℤ) + (n : ℤ)),
      mul_zero]
  · simp

/-- Left boundary evaluation $\binom{n}{-n}_q = 1$ in any semiring `A`. -/
@[simp, grind =] lemma qTrinom_neg_self_right (q : A) (n : ℕ) : qTrinom q n (-(n : ℤ)) = 1 := by
  rw [qTrinom_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn; rw [Finset.mem_range] at hk
    rw [Int.extendZero_of_neg _ (by omega : (k : ℤ) + -(n : ℤ) < 0), mul_zero]
  · simp

/-- Specialization $\binom{n}{j}_1 = \binom{n}{j}$ of Andrews--Baxter $q$-trinomial coefficients at
$q = 1$ in any semiring `A`. -/
@[simp, grind =] theorem qTrinom_one_left (n : ℕ) (j : ℤ) :
    qTrinom (1 : A) n j = (trinomialCoeff n j : A) := by
  rw [qTrinom_def, trinomialCoeff_eq_sum_choose_mul_choose, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul, qBinom_one_left, Nat.cast_mul, Int.natCast_extendZero]
  congr 2; ext m; exact qBinom_one_left (n - k) m

private lemma qBinom_mul_qBinom_sub_comm (q : A) {n k m : ℕ} (h : k + m ≤ n) :
    qBinom q n k * qBinom q (n - k) m = qBinom q n m * qBinom q (n - m) k := by
  calc
    qBinom q n k * qBinom q (n - k) m
      = qBinom q n (m + k) * qBinom q (m + k) k :=
          (qBinom_mul_qBinom_add q (by omega : m + k ≤ n)).symm
    _ = qBinom q n (k + m) * qBinom q (k + m) m := by
          rw [add_comm m k, ← qBinom_sub_self q (Nat.le_add_left m k), Nat.add_sub_cancel]
    _ = qBinom q n m * qBinom q (n - m) k := qBinom_mul_qBinom_add q h

/-- Negation symmetry $\binom{n}{-j}_q = \binom{n}{j}_q$ of Andrews--Baxter $q$-trinomial
coefficients in any semiring `A`. -/
theorem qTrinom_neg (q : A) (n : ℕ) (j : ℤ) : qTrinom q n (-j) = qTrinom q n j := by
  have hfilter : ∀ i : ℤ, qTrinom q n i =
      ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ 0 ≤ (k : ℤ) + i ∧ 2 * (k : ℤ) + i ≤ (n : ℤ)),
        q ^ (k * ((k : ℤ) + i).toNat) * qBinom q n k *
          qBinom q (n - k) ((k : ℤ) + i).toNat := by
    intro i
    rw [qTrinom_def, ← Finset.sum_filter_of_ne (p := fun k : ℕ ↦
      0 ≤ (k : ℤ) + i ∧ 2 * (k : ℤ) + i ≤ (n : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [Int.extendZero_of_nonneg _ hk.2.1,
        show ((k : ℤ) * ((k : ℤ) + i)).toNat = k * ((k : ℤ) + i).toNat by
          have h1 : ((k : ℤ) * ((k : ℤ) + i)) = ((k * ((k : ℤ) + i).toNat : ℕ) : ℤ) := by
            push_cast; congr 1; omega
          rw [h1, Int.toNat_natCast]]
    · intro k hk hne; rw [Finset.mem_range] at hk
      by_contra hnot; apply hne
      rw [extendZero_qBinom_eq_ite, ite_eq_right (by omega), mul_zero]
  rw [hfilter (-j), hfilter j]
  refine Finset.sum_nbij' (fun m ↦ ((m : ℤ) + -j).toNat) (fun k ↦ ((k : ℤ) + j).toNat)
      ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm; omega
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    set k : ℕ := ((m : ℤ) + -j).toNat
    have hkm : ((k : ℤ) + j).toNat = m := by omega
    rw [hkm, Nat.mul_comm m k, mul_assoc, mul_assoc, qBinom_mul_qBinom_sub_comm q (by omega)]

private lemma sum_range_succ_eq_zero_add_sum_Icc {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 m, f k := by
  have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Half-range truncation of the central $q$-trinomial coefficient:
$\binom{n}{0}_q = \sum_{k = 0}^{\lfloor n / 2 \rfloor} q^{k^2} \binom{n}{k}_q \binom{n - k}{k}_q$
over any semiring `A`. -/
theorem qTrinom_zero_right_eq_sum (q : A) (n : ℕ) :
    qTrinom q n 0 =
      ∑ k ∈ Finset.range (n / 2 + 1), q ^ (k ^ 2) * qBinom q n k * qBinom q (n - k) k := by
  rw [qTrinom_def]; symm
  refine (Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1)) ?_).trans ?_
  · intro k hk hnot; rw [Finset.mem_range] at hk hnot
    rw [qBinom_eq_zero_of_lt q (by omega : n - k < k), mul_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_zero, Int.extendZero_natCast, ← Nat.cast_mul, Int.toNat_natCast, sq]

/-- Split half-range formula for the central $q$-trinomial coefficient:
$\binom{n}{0}_q = 1 + \sum_{k = 1}^{\lfloor n / 2 \rfloor} q^{k^2} \binom{n}{k}_q
\binom{n - k}{k}_q$ over any semiring `A`. -/
theorem qTrinom_zero_right_eq_one_add_sum_Icc (q : A) (n : ℕ) :
    qTrinom q n 0 =
      1 + ∑ k ∈ Finset.Icc 1 (n / 2), q ^ (k ^ 2) * qBinom q n k * qBinom q (n - k) k := by
  rw [qTrinom_zero_right_eq_sum, sum_range_succ_eq_zero_add_sum_Icc]; simp

/-- Half-range truncation of $\binom{2n}{n}_q$:
$\binom{2n}{n}_q = \sum_{k = 0}^{\lfloor n / 2 \rfloor} q^{k(k + n)} \binom{2n}{k}_q
\binom{2n - k}{n + k}_q$ over any semiring `A`. -/
theorem qTrinom_two_mul_self_eq_sum (q : A) (n : ℕ) :
    qTrinom q (2 * n) (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        q ^ (k * (k + n)) * qBinom q (2 * n) k * qBinom q (2 * n - k) (n + k) := by
  rw [qTrinom_def]; symm
  refine (Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ 2 * n + 1)) ?_).trans ?_
  · intro k hk hnot; rw [Finset.mem_range] at hk hnot
    rw [qBinom_eq_zero_of_lt q (by omega : 2 * n - k < n + k), mul_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℤ) + (n : ℤ) = ((n + k : ℕ) : ℤ) by omega, Int.extendZero_natCast,
      show ((k : ℤ) * ((n + k : ℕ) : ℤ)).toNat = k * (k + n) by
        rw [← Nat.cast_mul, Int.toNat_natCast, add_comm n k]]

/-- Split half-range formula for $\binom{2n}{n}_q$:
$\binom{2n}{n}_q = \binom{2n}{n}_q^{\mathrm{bin}} + \sum_{k = 1}^{\lfloor n / 2 \rfloor}
q^{k(k + n)} \binom{2n}{k}_q \binom{2n - k}{n + k}_q$ over any semiring `A`. -/
theorem qTrinom_two_mul_self_eq_qBinom_add_sum_Icc (q : A) (n : ℕ) :
    qTrinom q (2 * n) (n : ℤ) =
      qBinom q (2 * n) n +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          q ^ (k * (k + n)) * qBinom q (2 * n) k * qBinom q (2 * n - k) (n + k) := by
  rw [qTrinom_two_mul_self_eq_sum, sum_range_succ_eq_zero_add_sum_Icc]; simp

end QTrinomSemiring

section PolyQTrinom
open scoped Polynomial RatFunc

/-- The universal Andrews--Baxter $q$-trinomial polynomial $\binom{n}{j}_X \in R[X]$ over any
semiring `R`. -/
noncomputable def polyQTrinom (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) : Polynomial R :=
  qTrinom (Polynomial.X : Polynomial R) n j

/-- Explicit unfolding of `polyQTrinom` in terms of `qTrinom`. -/
lemma polyQTrinom_def (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) :
    polyQTrinom R n j = qTrinom (Polynomial.X : Polynomial R) n j := rfl

/-- Evaluating `polyQTrinom` at $q \in R$ recovers `qTrinom q n j` over any
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQTrinom {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).eval q = qTrinom q n j := by
  rw [polyQTrinom_def, ← Polynomial.coe_evalRingHom, map_qTrinom, Polynomial.coe_evalRingHom,
    Polynomial.eval_X]

/-- Algebra evaluation of `polyQTrinom` at $q \in A$ recovers `qTrinom q n j`. -/
@[simp, grind =] lemma aeval_polyQTrinom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (n : ℕ) (j : ℤ) :
    Polynomial.aeval q (polyQTrinom R n j) = qTrinom q n j := by
  rw [polyQTrinom_def, ← AlgHom.coe_toRingHom, map_qTrinom, AlgHom.coe_toRingHom,
    Polynomial.aeval_X]

/-- Mapping `polyQTrinom` along a ring homomorphism $f : R \to+* S$ gives `polyQTrinom` over
`S`. -/
@[simp, grind =]
lemma map_polyQTrinom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).map f = polyQTrinom S n j := by
  rw [polyQTrinom_def, polyQTrinom_def, ← Polynomial.coe_mapRingHom, map_qTrinom,
    Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Specialization of `polyQTrinom` at $X = 1$ recovers `trinomialCoeff n j` in any commutative
semiring `R`. -/
theorem polyQTrinom_eval_one {R : Type*} [CommSemiring R] (n : ℕ) (j : ℤ) :
    (polyQTrinom R n j).eval 1 = (trinomialCoeff n j : R) := by
  rw [eval_polyQTrinom, qTrinom_one_left]

/-- Base evaluation of `polyQTrinom` at $n = 0$ over any semiring `R`. -/
@[simp, grind =] lemma polyQTrinom_zero_left (R : Type*) [Semiring R] (j : ℤ) :
    polyQTrinom R 0 j = if j = 0 then 1 else 0 := qTrinom_zero_left (Polynomial.X : R[X]) j

/-- Lower vanishing of `polyQTrinom` for $j < -n$ over any semiring `R`. -/
lemma polyQTrinom_eq_zero_of_lt_neg (R : Type*) [Semiring R] {n : ℕ} {j : ℤ}
    (h : j < -(n : ℤ)) : polyQTrinom R n j = 0 := qTrinom_eq_zero_of_lt_neg (Polynomial.X : R[X]) h

/-- Upper vanishing of `polyQTrinom` for $n < j$ over any semiring `R`. -/
lemma polyQTrinom_eq_zero_of_gt (R : Type*) [Semiring R] {n : ℕ} {j : ℤ} (h : (n : ℤ) < j) :
    polyQTrinom R n j = 0 := qTrinom_eq_zero_of_gt (Polynomial.X : R[X]) h

/-- Right boundary evaluation $\binom{n}{n}_X = 1$ in $R[X]$ over any semiring `R`. -/
@[simp, grind =] lemma polyQTrinom_self_right (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R n (n : ℤ) = 1 := qTrinom_self_right (Polynomial.X : R[X]) n

/-- Left boundary evaluation $\binom{n}{-n}_X = 1$ in $R[X]$ over any semiring `R`. -/
@[simp, grind =] lemma polyQTrinom_neg_self_right (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R n (-(n : ℤ)) = 1 := qTrinom_neg_self_right (Polynomial.X : R[X]) n

/-- Negation symmetry $\binom{n}{-j}_X = \binom{n}{j}_X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_neg (R : Type*) [Semiring R] (n : ℕ) (j : ℤ) :
    polyQTrinom R n (-j) = polyQTrinom R n j := qTrinom_neg (Polynomial.X : R[X]) n j

/-- Exact integer-power (`zpow`) expansion of `polyQTrinom` inside the rational function field
$R(X)$ (`RatFunc R`) over any integral domain `R`, valid unconditionally for all $n \in \mathbb{N}$
and all $j \in \mathbb{Z}$. -/
theorem algebraMap_polyQTrinom_eq_sum_zpow {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (j : ℤ) :
    algebraMap (Polynomial R) R⟮X⟯ (polyQTrinom R n j) =
      ∑ k ∈ Finset.range (n + 1),
        (RatFunc.X : R⟮X⟯) ^ ((k : ℤ) * ((k : ℤ) + j)) *
          qBinom (RatFunc.X : R⟮X⟯) n k *
          Int.extendZero (qBinom (RatFunc.X : R⟮X⟯) (n - k)) ((k : ℤ) + j) := by
  rw [polyQTrinom_def, map_qTrinom, RatFunc.algebraMap_X, qTrinom_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge ((k : ℤ) + j) 0 with hneg | hnonneg
  · rw [Int.extendZero_of_neg _ hneg, mul_zero, mul_zero]
  · have hexp : (((k : ℤ) * ((k : ℤ) + j)).toNat : ℤ) = (k : ℤ) * ((k : ℤ) + j) :=
      Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hnonneg)
    conv_rhs => rw [← hexp, zpow_natCast]

/-- Polynomial half-range truncation for $\binom{n}{0}_X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_zero_right_eq_sum (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R n 0 =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.X ^ (k ^ 2) * polyQBinom R n k * polyQBinom R (n - k) k :=
  qTrinom_zero_right_eq_sum (Polynomial.X : R[X]) n

/-- Polynomial split half-range formula for $\binom{n}{0}_X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_zero_right_eq_one_add_sum_Icc (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R n 0 =
      1 + ∑ k ∈ Finset.Icc 1 (n / 2),
        Polynomial.X ^ (k ^ 2) * polyQBinom R n k * polyQBinom R (n - k) k :=
  qTrinom_zero_right_eq_one_add_sum_Icc (Polynomial.X : R[X]) n

/-- Polynomial half-range truncation for $\binom{2n}{n}_X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_two_mul_self_eq_sum (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R (2 * n) (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.X ^ (k * (k + n)) * polyQBinom R (2 * n) k * polyQBinom R (2 * n - k) (n + k) :=
  qTrinom_two_mul_self_eq_sum (Polynomial.X : R[X]) n

/-- Polynomial split half-range formula for $\binom{2n}{n}_X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_two_mul_self_eq_polyQBinom_add_sum_Icc (R : Type*) [Semiring R] (n : ℕ) :
    polyQTrinom R (2 * n) (n : ℤ) =
      polyQBinom R (2 * n) n +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          Polynomial.X ^ (k * (k + n)) * polyQBinom R (2 * n) k *
            polyQBinom R (2 * n - k) (n + k) :=
  qTrinom_two_mul_self_eq_qBinom_add_sum_Icc (Polynomial.X : R[X]) n

end PolyQTrinom

section Benchmarks
open scoped Polynomial

/-- Concrete central trinomial evaluation $\binom{2}{0} = 3$. -/
theorem trinomialCoeff_two_zero : trinomialCoeff 2 0 = 3 := by
  rw [trinomialCoeff_eq_sum_choose_mul_choose]; decide

/-- Concrete offset trinomial evaluation $\binom{2}{1} = 2$. -/
theorem trinomialCoeff_two_one : trinomialCoeff 2 1 = 2 := by
  rw [trinomialCoeff_eq_sum_choose_mul_choose]; decide

/-- Concrete central trinomial evaluation $\binom{3}{0} = 7$. -/
theorem trinomialCoeff_three_zero : trinomialCoeff 3 0 = 7 := by
  rw [trinomialCoeff_eq_sum_choose_mul_choose]; decide

/-- Concrete offset trinomial evaluation $\binom{4}{2} = 10$. -/
theorem trinomialCoeff_four_two : trinomialCoeff 4 2 = 10 := by
  rw [trinomialCoeff_eq_sum_choose_mul_choose]; decide

/-- Concrete polynomial evaluation $\binom{2}{0}_X = 1 + X + X^2$ in $R[X]$ over any semiring
`R`. -/
theorem polyQTrinom_two_zero (R : Type*) [Semiring R] :
    polyQTrinom R 2 0 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [polyQTrinom_zero_right_eq_one_add_sum_Icc, show (2 : ℕ) / 2 = 1 from rfl, Finset.Icc_self,
    Finset.sum_singleton, one_pow, pow_one, polyQBinom_def, qBinom_one_right,
    show 2 - 1 = 1 from rfl, polyQBinom_def, qBinom_self, mul_one, qInt_succ, qInt_succ,
    qInt_zero, zero_add, pow_zero, pow_one, mul_add, mul_one, ← sq, add_assoc]

/-- Concrete polynomial evaluation $\binom{2}{1}_X = 1 + X$ in $R[X]$ over any semiring `R`. -/
theorem polyQTrinom_two_one (R : Type*) [Semiring R] :
    polyQTrinom R 2 1 = 1 + Polynomial.X := by
  simpa [polyQBinom_def, qBinom_one_right, qInt_succ, qInt_zero] using
    polyQTrinom_two_mul_self_eq_polyQBinom_add_sum_Icc R 1

/-- Concrete polynomial evaluation $\binom{3}{0}_X = 1 + X + 2 X^2 + 2 X^3 + X^4$ in $R[X]$ over
any commutative semiring `R`. -/
theorem polyQTrinom_three_zero (R : Type*) [CommSemiring R] :
    polyQTrinom R 3 0 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [polyQTrinom_zero_right_eq_one_add_sum_Icc, show (3 : ℕ) / 2 = 1 from rfl, Finset.Icc_self,
    Finset.sum_singleton, one_pow, pow_one, polyQBinom_def, polyQBinom_def, qBinom_one_right,
    show 3 - 1 = 2 from rfl, qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_zero]
  ring

/-- Concrete polynomial evaluation
$\binom{4}{2}_X = 1 + X + 2 X^2 + 2 X^3 + 2 X^4 + X^5 + X^6$ in $R[X]$ over any commutative
semiring `R`. -/
theorem polyQTrinom_four_two (R : Type*) [CommSemiring R] :
    polyQTrinom R 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have hbin : polyQBinom R 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [polyQBinom_def, qBinom_succ_succ, qBinom_succ_succ, qBinom_self, qBinom_one_right,
      qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_zero, qInt_succ, qInt_succ,
      qInt_zero]
    ring
  rw [show (4 : ℕ) = 2 * 2 from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    polyQTrinom_two_mul_self_eq_polyQBinom_add_sum_Icc, show (2 : ℕ) / 2 = 1 from rfl,
    Finset.Icc_self, Finset.sum_singleton, hbin, polyQBinom_def, qBinom_one_right,
    show 2 * 2 - 1 = 3 from rfl, show 2 + 1 = 3 from rfl, polyQBinom_def, qBinom_self, mul_one,
    qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_zero]
  ring

end Benchmarks

end Papers.arxiv_2106_13613
