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

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.RingTheory.PowerSeries.Catalan
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2108_04963.QGoldenRatio

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Catalan Coefficients and the Sauermann--Wigderson Identity

This module formalizes Section 3 of Kevin Carde, *"The $q$-golden ratio, Catalan numbers, and an
identity of Sauermann--Wigderson"* (`arXiv:2108.04963v1`), under standard Lean axioms.

Starting from the reciprocal $q$-golden ratio $\varphi(X)^{-1} = -\frac{1 - \sqrt{1 + 4X}}{2X}$,
we show that substituting $X \mapsto -X$ yields the Catalan generating function
`PowerSeries.catalanSeries`, so that for every commutative ring $R$ and every $k \le n$ the $X^k$
coefficient of $F_n(X) / F_{n+1}(X)$ equals $(-1)^k C_k$. We then expand
$-X F_{n-1}(X) / F_n(X) = -X F_{n-1}(X) \sum_{r \ge 0} (-1)^r (F_n(X) - 1)^r$ in powers of
$F_n(X) - 1$ to derive the strengthened Sauermann--Wigderson identity: for $1 \le m \le n$,
$$\sum_{(m_1,\dots,m_t)} (-1)^t \binom{n - m_1}{m_1 - 1}
  \binom{n - m_2}{m_2} \cdots \binom{n - m_t}{m_t} = (-1)^m C_{m-1},$$
summed over all compositions of $m$ into positive integers (both on `Composition m` and on
`Combinatorics.posCompositions m`).

## Main declarations

* `Papers.arxiv_2108_04963.coeff_qGoldenRatioInv`,
  `Papers.arxiv_2108_04963.rescale_neg_one_qGoldenRatioInv`,
  `Papers.arxiv_2108_04963.qGoldenRatioInv_eq_rescale_neg_one_catalanSeries`: identification of
  $\varphi(-X)^{-1}$ with the Catalan generating function `PowerSeries.catalanSeries`.
* `Papers.arxiv_2108_04963.coeff_qFibInvRatio_eq_signed_catalan`,
  `Papers.arxiv_2108_04963.coeff_laurentSeries_qFib_inv_ratio_eq_signed_catalan`: Catalan
  corollary giving $[X^k](F_n(X)/F_{n+1}(X)) = (-1)^k C_k$ for all $k \le n$, along with explicit
  initial values $1, -1, 2, -5, 14$.
* `Papers.arxiv_2108_04963.X_mul_qFib_pred_eq_sum`,
  `Papers.arxiv_2108_04963.coeff_qFib_sub_one`,
  `Papers.arxiv_2108_04963.X_pow_dvd_invOfUnit_qFib_sub_geomSum`,
  `Papers.arxiv_2108_04963.coeff_neg_X_mul_qFibInvRatio_eq_geomSum`: generating-function and
  geometric-series steps for $-X F_{n-1}(X) / F_n(X)$.
* `Papers.arxiv_2108_04963.sauermannWigdersonTerm`,
  `Papers.arxiv_2108_04963.sum_posCompositionsOfLength_sauermannWigdersonTerm`,
  `Papers.arxiv_2108_04963.sauermann_wigderson_identity_posCompositions`,
  `Papers.arxiv_2108_04963.sauermann_wigderson_identity`,
  `Papers.arxiv_2108_04963.sauermann_wigderson_identity_int`: the Sauermann--Wigderson
  composition identity over any commutative ring $R$ and over $\mathbb{Z}$, plus concrete small-case
  and cutoff-sharpness checks (`coeff_qFibInvRatio_sharp_one_two`,
  `not_X_pow_two_dvd_qFibRatio_zero_sub_qGoldenRatio`).

## Source correspondence

* `main.tex` (`arXiv:2108.04963v1`), Section 3:
  * Catalan generating function identification (`main.tex:99-104`):
    `coeff_qGoldenRatioInv`, `rescale_neg_one_qGoldenRatioInv`,
    `qGoldenRatioInv_eq_rescale_neg_one_catalanSeries`.
  * Catalan coefficients corollary (`main.tex:108-110`):
    `coeff_qFibInvRatio_eq_signed_catalan`, `coeff_laurentSeries_qFib_inv_ratio_eq_signed_catalan`,
    `coeff_zero_qFibInvRatio`, `coeff_one_qFibInvRatio`, `coeff_two_qFibInvRatio`,
    `coeff_three_qFibInvRatio`, `coeff_four_qFibInvRatio`.
  * Sauermann--Wigderson corollary (`main.tex:115-121`, proof `main.tex:122-140`):
    `X_mul_qFib_pred_eq_sum`, `coeff_qFib_sub_one`, `X_pow_dvd_invOfUnit_qFib_sub_geomSum`,
    `coeff_neg_X_mul_qFibInvRatio_eq_geomSum`, `sauermannWigdersonTerm`,
    `sum_posCompositionsOfLength_sauermannWigdersonTerm`,
    `sauermann_wigderson_identity_posCompositions`, `sauermann_wigderson_identity`,
    `sauermann_wigderson_identity_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04963

open PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Catalan Generating Function and Coefficients of $F_n(X) / F_{n+1}(X)$ -/

/-- Every coefficient of the reciprocal $q$-golden ratio $\varphi(X)^{-1}$ is a signed Catalan
number: `[X^k] φ(X)⁻¹ = (-1)^k * C_k`. -/
theorem coeff_qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] (k : ℕ) :
    coeff k (qGoldenRatioInv R) = (-1 : R) ^ k * (catalan k : R) := by
  have hcoeff := congrArg (coeff (k + 1)) (two_mul_X_mul_qGoldenRatioInv R)
  have hmul : coeff (k + 1) (2 * X * qGoldenRatioInv R) = 2 * coeff k (qGoldenRatioInv R) := by
    rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_succ_X_mul]
  have hrhs :
      coeff (k + 1) (-(1 - posSqrt (1 + 4 * X : R⟦X⟧))) =
        2 * (-1 : R) ^ k * (catalan k : R) := by
    rw [neg_sub, map_sub, coeff_succ_posSqrt_one_add_four_mul_X, coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero]
  rw [hmul, hrhs] at hcoeff
  calc
    coeff k (qGoldenRatioInv R)
        = ⅟(2 : R) * (2 * coeff k (qGoldenRatioInv R)) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(2 : R) * (2 * ((-1 : R) ^ k * (catalan k : R))) := by
          rw [hcoeff, mul_assoc]
    _ = (-1 : R) ^ k * (catalan k : R) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]

/-- Replacing `X` by `-X` in $\varphi(X)^{-1} = -\frac{1 - \sqrt{1 + 4X}}{2X}$ yields the Catalan
generating function `PowerSeries.catalanSeries` mapped to `R⟦X⟧`. -/
theorem rescale_neg_one_qGoldenRatioInv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    rescale (-1 : R) (qGoldenRatioInv R) = catalanSeries.map (Nat.castRingHom R) := by
  ext k
  rw [coeff_rescale, coeff_qGoldenRatioInv, coeff_map, catalanSeries_coeff]
  simp only [Nat.coe_castRingHom, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The reciprocal $q$-golden ratio $\varphi(X)^{-1}$ equals `catalanSeries` evaluated at `-X`. -/
theorem qGoldenRatioInv_eq_rescale_neg_one_catalanSeries
    (R : Type*) [CommRing R] [Invertible (2 : R)] :
    qGoldenRatioInv R = rescale (-1 : R) (catalanSeries.map (Nat.castRingHom R)) := by
  ext k
  rw [coeff_qGoldenRatioInv, coeff_rescale, coeff_map, catalanSeries_coeff]
  simp

/-- For every `k : ℕ`, the degree-`(k + 1)` coefficient of $\varphi(X)$ is `(-1)^k * C_k`. -/
theorem coeff_qGoldenRatio_succ (R : Type*) [CommRing R] [Invertible (2 : R)] (k : ℕ) :
    coeff (k + 1) (qGoldenRatio R) = (-1 : R) ^ k * (catalan k : R) := by
  rw [← one_add_X_mul_qGoldenRatioInv R, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero k),
    zero_add, coeff_succ_X_mul, coeff_qGoldenRatioInv]

private lemma coeff_qFibInvRatio_int_eq_signed_catalan {n k : ℕ} (hk : k ≤ n) :
    coeff k (qFibInvRatio ℤ n) = (-1 : ℤ) ^ k * (catalan k : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hmap :
      ((coeff k (qFibInvRatio ℤ n) : ℤ) : ℚ) = coeff k (qFibInvRatio ℚ n) := by
    rw [← map_qFibInvRatio (Int.castRingHom ℚ) n, coeff_map]
    rfl
  rw [hmap, coeff_qFibInvRatio_eq_coeff_qGoldenRatioInv ℚ hk, coeff_qGoldenRatioInv]
  push_cast
  rfl

/-- Catalan coefficients corollary: over any commutative ring `R`, the coefficients on
`1, X, X^2, ..., X^n` of `F_n(X) / F_{n+1}(X)` are the alternating Catalan numbers
`(-1)^k * C_k` for all `k ≤ n`. -/
theorem coeff_qFibInvRatio_eq_signed_catalan (R : Type*) [CommRing R] {n k : ℕ} (hk : k ≤ n) :
    coeff k (qFibInvRatio R n) = (-1 : R) ^ k * (catalan k : R) := by
  rw [← map_qFibInvRatio (Int.castRingHom R) n, coeff_map,
    coeff_qFibInvRatio_int_eq_signed_catalan hk]
  simp

/-- Field-division formulation of the Catalan coefficients corollary in `K⸨X⸩`: for every field
`K` and all `k ≤ n`, the `X^k` coefficient of `(F_n(X) : K⸨X⸩) / (F_{n+1}(X) : K⸨X⸩)` equals
`(-1)^k * C_k`. -/
theorem coeff_laurentSeries_qFib_inv_ratio_eq_signed_catalan (K : Type*) [Field K] {n k : ℕ}
    (hk : k ≤ n) :
    (((qFib K n : K⟦X⟧) : K⸨X⸩) / ((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩)).coeff (k : ℤ) =
      (-1 : K) ^ k * (catalan k : K) := by
  have hne : ((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff ((0 : ℕ) : ℤ)) h0
    rw [LaurentSeries.coeff_coe_powerSeries] at hc
    simp at hc
  have hdiv :
      (((qFib K n : K⟦X⟧) : K⸨X⸩) / ((qFib K (n + 1) : K⟦X⟧) : K⸨X⸩)) =
        (qFibInvRatio K n : K⸨X⸩) := by
    rw [div_eq_iff hne]
    have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) (qFibInvRatio_mul_qFib_succ K n)
    simpa only [map_mul] using hm.symm
  rw [hdiv, LaurentSeries.coeff_coe_powerSeries, coeff_qFibInvRatio_eq_signed_catalan K hk]

/-- The constant coefficient of `F_n(X) / F_{n+1}(X)` is `1`. -/
theorem coeff_zero_qFibInvRatio (R : Type*) [CommRing R] (n : ℕ) :
    coeff 0 (qFibInvRatio R n) = 1 := by
  simp [coeff_qFibInvRatio_eq_signed_catalan R (Nat.zero_le n)]

/-- For `n ≥ 1`, the `X`-coefficient of `F_n(X) / F_{n+1}(X)` is `-1`. -/
theorem coeff_one_qFibInvRatio (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    coeff 1 (qFibInvRatio R n) = -1 := by
  simpa [catalan_one] using coeff_qFibInvRatio_eq_signed_catalan R hn

/-- For `n ≥ 2`, the `X^2`-coefficient of `F_n(X) / F_{n+1}(X)` is `2`. -/
theorem coeff_two_qFibInvRatio (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    coeff 2 (qFibInvRatio R n) = 2 := by
  simpa [catalan_two] using coeff_qFibInvRatio_eq_signed_catalan R hn

/-- For `n ≥ 3`, the `X^3`-coefficient of `F_n(X) / F_{n+1}(X)` is `-5`. -/
theorem coeff_three_qFibInvRatio (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    coeff 3 (qFibInvRatio R n) = -5 := by
  have hc3 : catalan 3 = 5 := catalan_three
  rw [coeff_qFibInvRatio_eq_signed_catalan R hn, hc3]
  norm_num

/-- For `n ≥ 4`, the `X^4`-coefficient of `F_n(X) / F_{n+1}(X)` is `14`. -/
theorem coeff_four_qFibInvRatio (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    coeff 4 (qFibInvRatio R n) = 14 := by
  have hc4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    decide
  rw [coeff_qFibInvRatio_eq_signed_catalan R hn, hc4]
  norm_num

/-! ### Generating-Function Steps and Geometric Series Expansion -/

private lemma coeff_X_mul_qFib_pred (R : Type*) [Semiring R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Polynomial.X * qFib R (n - 1)).coeff k = (((n - k).choose (k - 1) : ℕ) : R) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Polynomial.coeff_X_mul, coeff_qFib R (by omega)]
  have hsub1 : n - 1 - j = n - (j + 1) := by omega
  have hsub2 : j + 1 - 1 = j := by omega
  rw [hsub1, hsub2]

private lemma coeff_X_mul_coe_qFib_pred (R : Type*) [Semiring R] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    coeff k (X * (qFib R (n - 1) : R⟦X⟧)) = (((n - k).choose (k - 1) : ℕ) : R) := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_mul, Polynomial.coeff_coe,
    coeff_X_mul_qFib_pred R hk hkn]

/-- Explicit binomial expansion
`X * F_{n-1}(X) = ∑_{k=1}^{\lfloor (n+1)/2 \rfloor} \binom{n-k}{k-1} X^k` for `n ≥ 1`. -/
theorem X_mul_qFib_pred_eq_sum (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X * qFib R (n - 1) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        Polynomial.C (((n - k).choose (k - 1) : ℕ) : R) * Polynomial.X ^ k := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Icc]
  cases k with
  | zero => simp
  | succ j =>
    split_ifs with hk
    · exact coeff_X_mul_qFib_pred R (Nat.succ_pos j) (by omega)
    · rw [Polynomial.coeff_X_mul]
      exact coeff_qFib_eq_zero_of_gt R (by omega)

/-- The constant coefficient of `F_n(X) - 1` vanishes in `R⟦X⟧`. -/
@[simp]
theorem constantCoeff_qFib_sub_one (R : Type*) [Ring R] (n : ℕ) :
    constantCoeff ((qFib R n : R⟦X⟧) - 1) = 0 := by
  simp

/-- For every `1 ≤ k ≤ n`, `[X^k] (F_n(X) - 1) = \binom{n - k}{k}` in `R⟦X⟧`. -/
theorem coeff_qFib_sub_one (R : Type*) [Ring R] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coeff k ((qFib R n : R⟦X⟧) - 1) = (((n - k).choose k : ℕ) : R) := by
  rw [map_sub, Polynomial.coeff_coe, coeff_qFib R hkn, coeff_one, ite_eq_right (by omega), sub_zero]

private lemma one_add_mul_alternating_geomSum {A : Type*} [CommRing A] (g : A) (m : ℕ) :
    (1 + g) * ∑ r ∈ Finset.range (m + 1), (-1 : A) ^ r * g ^ r =
      1 - (-1 : A) ^ (m + 1) * g ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Formal geometric series expansion of `1 / F_n(X)`:
`1 / F_n(X) = ∑_{r=0}^m (-1)^r (F_n(X) - 1)^r + O(X^{m+1})` in `R⟦X⟧`. -/
theorem X_pow_dvd_invOfUnit_qFib_sub_geomSum (R : Type*) [CommRing R] (n m : ℕ) :
    X ^ (m + 1) ∣
      PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
        ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * ((qFib R n : R⟦X⟧) - 1) ^ r := by
  set g : R⟦X⟧ := (qFib R n : R⟦X⟧) - 1
  have hFn : (qFib R n : R⟦X⟧) = 1 + g := by
    simp [g]
  have hXg : X ∣ g := by
    rw [X_dvd_iff]
    exact constantCoeff_qFib_sub_one R n
  have hXpow : X ^ (m + 1) ∣ g ^ (m + 1) := pow_dvd_pow_of_dvd hXg (m + 1)
  have hmul :
      (qFib R n : R⟦X⟧) *
          (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
            ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * g ^ r) =
        (-1 : R⟦X⟧) ^ (m + 1) * g ^ (m + 1) := by
    rw [mul_sub, PowerSeries.mul_invOfUnit _ 1 (by simp)]
    conv_lhs => rw [hFn]
    rw [one_add_mul_alternating_geomSum g m]
    ring
  have hdiff :
      PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
          ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * g ^ r =
        PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 * ((-1 : R⟦X⟧) ^ (m + 1) * g ^ (m + 1)) := by
    calc
      PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
          ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * g ^ r
          = (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 * (qFib R n : R⟦X⟧)) *
              (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
                ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * g ^ r) := by
            rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]
      _ = PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 *
            ((qFib R n : R⟦X⟧) *
              (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
                ∑ r ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ r * g ^ r)) := by
            rw [mul_assoc]
      _ = PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 * ((-1 : R⟦X⟧) ^ (m + 1) * g ^ (m + 1)) := by
            rw [hmul]
  rw [hdiff]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hXpow _) _

/-- Expressing `[X^m] (-X * F_{n-1}(X) / F_n(X))` as the truncated geometric series
`∑_{r=0}^{m-1} (-1)^{r+1} [X^m] (X * F_{n-1}(X) * (F_n(X) - 1)^r)`. -/
theorem coeff_neg_X_mul_qFibInvRatio_eq_geomSum (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) :
    coeff m (-X * qFibInvRatio R (n - 1)) =
      ∑ r ∈ Finset.range m,
        (-1 : R) ^ (r + 1) *
          coeff m (X * (qFib R (n - 1) : R⟦X⟧) * ((qFib R n : R⟦X⟧) - 1) ^ r) := by
  cases m with
  | zero =>
    simp
  | succ k =>
    have hsucc : n - 1 + 1 = n := by omega
    have hInv :
        -X * qFibInvRatio R (n - 1) =
          -(X * (qFib R (n - 1) : R⟦X⟧)) * PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 := by
      rw [qFibInvRatio_def, hsucc]
      ring
    have hdvd := X_pow_dvd_invOfUnit_qFib_sub_geomSum R n k
    have hX_dvd :
        X ^ (k + 2) ∣
          -(X * (qFib R (n - 1) : R⟦X⟧)) *
            (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
              ∑ r ∈ Finset.range (k + 1), (-1 : R⟦X⟧) ^ r * ((qFib R n : R⟦X⟧) - 1) ^ r) := by
      rcases hdvd with ⟨h, hh⟩
      refine ⟨-((qFib R (n - 1) : R⟦X⟧) * h), ?_⟩
      rw [hh]
      ring
    have hzero :
        coeff (k + 1)
          (-(X * (qFib R (n - 1) : R⟦X⟧)) *
            (PowerSeries.invOfUnit (qFib R n : R⟦X⟧) 1 -
              ∑ r ∈ Finset.range (k + 1), (-1 : R⟦X⟧) ^ r * ((qFib R n : R⟦X⟧) - 1) ^ r)) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp hX_dvd (k + 1) (by omega)
    rw [mul_sub, map_sub, sub_eq_zero] at hzero
    rw [hInv, hzero, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hterm :
        -(X * (qFib R (n - 1) : R⟦X⟧)) * ((-1 : R⟦X⟧) ^ r * ((qFib R n : R⟦X⟧) - 1) ^ r) =
          C ((-1 : R) ^ (r + 1)) *
            (X * (qFib R (n - 1) : R⟦X⟧) * ((qFib R n : R⟦X⟧) - 1) ^ r) := by
      rw [map_pow, map_neg, map_one]
      ring
    rw [hterm, coeff_C_mul]

/-! ### The Sauermann--Wigderson Identity -/

/-- The signed binomial-product summand associated to a list of positive parts
`[m₁, m₂, ..., mₜ]`:
`(-1)^t * \binom{n - m₁}{m₁ - 1} * \prod_{j=2}^t \binom{n - m_j}{m_j}` (and `0` on `[]`). -/
def sauermannWigdersonTerm (R : Type*) [Ring R] (n : ℕ) : List ℕ → R
  | [] => 0
  | m₁ :: ms =>
      (-1 : R) ^ (ms.length + 1) * (((n - m₁).choose (m₁ - 1) : ℕ) : R) *
        (ms.map fun mᵢ ↦ (((n - mᵢ).choose mᵢ : ℕ) : R)).prod

/-- Evaluating `sauermannWigdersonTerm` on the empty list gives `0`. -/
@[simp]
theorem sauermannWigdersonTerm_nil (R : Type*) [Ring R] (n : ℕ) :
    sauermannWigdersonTerm R n [] = 0 := by
  rfl

/-- Evaluating `sauermannWigdersonTerm` on a nonempty list `m₁ :: ms`. -/
@[simp]
theorem sauermannWigdersonTerm_cons (R : Type*) [Ring R] (n m₁ : ℕ) (ms : List ℕ) :
    sauermannWigdersonTerm R n (m₁ :: ms) =
      (-1 : R) ^ (ms.length + 1) * (((n - m₁).choose (m₁ - 1) : ℕ) : R) *
        (ms.map fun mᵢ ↦ (((n - mᵢ).choose mᵢ : ℕ) : R)).prod := by
  rfl

private lemma le_list_sum_of_mem {a : ℕ} : ∀ {L : List ℕ}, a ∈ L → a ≤ L.sum
  | [], h => by cases h
  | b :: bs, h => by
    rcases List.mem_cons.mp h with rfl | hbs
    · simp
    · exact le_trans (le_list_sum_of_mem hbs) (Nat.le_add_left _ _)

private lemma sum_posCompositionsOfLength_sauermannWigdersonTerm_aux
    (R : Type*) [CommRing R] {n m : ℕ} (r : ℕ) (hmn : m ≤ n) :
    ∑ K ∈ Combinatorics.posCompositionsOfLength (r + 1) m, sauermannWigdersonTerm R n K =
      (-1 : R) ^ (r + 1) *
        coeff m (X * (qFib R (n - 1) : R⟦X⟧) * ((qFib R n : R⟦X⟧) - 1) ^ r) := by
  have hpart :
      Combinatorics.posCompositionsOfLength (r + 1) m =
        (Finset.Icc 1 m).biUnion fun k ↦
          (Combinatorics.posCompositionsOfLength r (m - k)).image (List.cons k) := by
    ext K
    simp only [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨hlen, hpos, hsum⟩
      cases K with
      | nil => simp at hlen
      | cons k L =>
        have hk1 : 1 ≤ k := hpos k (by simp)
        have hkm : k ≤ m := by
          simp only [List.sum_cons] at hsum
          omega
        refine ⟨k, ⟨hk1, hkm⟩, L, ?_, rfl⟩
        refine ⟨by simpa using hlen, fun j hj ↦ hpos j (by simp [hj]), ?_⟩
        simp only [List.sum_cons] at hsum
        omega
    · rintro ⟨k, ⟨hk1, hkm⟩, L, ⟨hlenL, hposL, hsumL⟩, rfl⟩
      refine ⟨by simp [hlenL], ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hjL
        · exact hk1
        · exact hposL j hjL
      · simp only [List.sum_cons]
        omega
  rw [hpart, Finset.sum_biUnion]
  · have hstep :
        ∑ k ∈ Finset.Icc 1 m,
            ∑ K ∈ (Combinatorics.posCompositionsOfLength r (m - k)).image (List.cons k),
              sauermannWigdersonTerm R n K =
          ∑ k ∈ Finset.Icc 1 m,
            (-1 : R) ^ (r + 1) *
              (coeff k (X * (qFib R (n - 1) : R⟦X⟧)) *
                coeff (m - k) (((qFib R n : R⟦X⟧) - 1) ^ r)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      rw [Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength
        (constantCoeff_qFib_sub_one R n) r (m - k)]
      rw [coeff_X_mul_coe_qFib_pred R hk.1 (le_trans hk.2 hmn), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rcases Combinatorics.mem_posCompositionsOfLength_iff.mp hL with ⟨hLlen, hLpos, hLsum⟩
      rw [sauermannWigdersonTerm_cons, hLlen]
      have hmap :
          L.map (fun mᵢ ↦ (((n - mᵢ).choose mᵢ : ℕ) : R)) =
            L.map (fun j ↦ coeff j ((qFib R n : R⟦X⟧) - 1)) := by
        refine List.map_congr_left fun j hj ↦ ?_
        have hjn : j ≤ n := by
          have hjL := le_list_sum_of_mem hj
          omega
        exact (coeff_qFib_sub_one R (hLpos j hj) hjn).symm
      rw [hmap, mul_assoc]
    rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (X * (qFib R (n - 1) : R⟦X⟧)) *
        coeff j (((qFib R n : R⟦X⟧) - 1) ^ r))]
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m' + 1)), coeff_zero_X_mul, zero_mul,
        zero_add]
      rfl
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact hne (List.cons.inj h).1.symm

/-- For fixed length `r + 1` and `m ≤ n + 1`, the sum of `sauermannWigdersonTerm R (n + 1) K` over
compositions of `m` of length `r + 1` equals
`(-1)^{r + 1} [X^m] (X * F_n(X) * (F_{n+1}(X) - 1)^r)`. -/
theorem sum_posCompositionsOfLength_sauermannWigdersonTerm
    (R : Type*) [CommRing R] {n m : ℕ} (r : ℕ) (hm : m ≤ n + 1) :
    ∑ K ∈ Combinatorics.posCompositionsOfLength (r + 1) m, sauermannWigdersonTerm R (n + 1) K =
      (-1 : R) ^ (r + 1) *
        coeff m (X * (qFib R n : R⟦X⟧) * ((qFib R (n + 1) : R⟦X⟧) - 1) ^ r) :=
  sum_posCompositionsOfLength_sauermannWigdersonTerm_aux R r hm

/-- The Sauermann--Wigderson composition sum equals `[X^m] (-X * F_{n-1}(X) / F_n(X))` for every
`1 ≤ m ≤ n`. -/
theorem sum_posCompositions_sauermannWigdersonTerm_eq_coeff
    (R : Type*) [CommRing R] {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ K ∈ Combinatorics.posCompositions m, sauermannWigdersonTerm R n K =
      coeff m (-X * qFibInvRatio R (n - 1)) := by
  have hn : 1 ≤ n := le_trans hm hmn
  rw [Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength,
    coeff_neg_X_mul_qFibInvRatio_eq_geomSum R hn m]
  rw [Finset.sum_range_succ']
  have hzero : Combinatorics.posCompositionsOfLength 0 m = ∅ := by
    rw [Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right (by omega)]
  rw [hzero, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact sum_posCompositionsOfLength_sauermannWigdersonTerm_aux R r hmn

/-- Sauermann--Wigderson identity on `Combinatorics.posCompositions m`: for `1 ≤ m ≤ n`,
`∑ K ∈ posCompositions m, (-1)^|K| * \binom{n - K₁}{K₁ - 1} * ∏_{j≥2} \binom{n - K_j}{K_j} =
  (-1)^m C_{m-1}`. -/
theorem sauermann_wigderson_identity_posCompositions
    (R : Type*) [CommRing R] {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ K ∈ Combinatorics.posCompositions m, sauermannWigdersonTerm R n K =
      (-1 : R) ^ m * (catalan (m - 1) : R) := by
  rw [sum_posCompositions_sauermannWigdersonTerm_eq_coeff R hm hmn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [neg_mul, map_neg, coeff_succ_X_mul,
    coeff_qFibInvRatio_eq_signed_catalan R (by omega : k ≤ n - 1)]
  simp only [Nat.add_sub_cancel]
  ring

private lemma list_map_prod_eq_fin_prod {R : Type*} [CommRing R] (g : ℕ → R) :
    ∀ (ms : List ℕ),
      (∏ j : Fin ms.length, g (ms[j])) = (ms.map g).prod
  | [] => by simp
  | a :: as => by
    have hcons :
        (∏ j : Fin (a :: as).length, g ((a :: as)[j])) =
          (∏ j : Fin (as.length + 1), g ((a :: as)[(j : ℕ)])) := rfl
    rw [hcons, Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    exact list_map_prod_eq_fin_prod g as

private lemma prod_fin_eq_list_map_prod {R : Type*} [CommRing R] (f g : ℕ → R)
    (m₁ : ℕ) (ms : List ℕ) :
    (∏ i : Fin (m₁ :: ms).length,
        if (i : ℕ) = 0 then f ((m₁ :: ms)[i]) else g ((m₁ :: ms)[i])) =
      f m₁ * (ms.map g).prod := by
  have hcons :
      (∏ i : Fin (m₁ :: ms).length,
          if (i : ℕ) = 0 then f ((m₁ :: ms)[i]) else g ((m₁ :: ms)[i])) =
        (∏ i : Fin (ms.length + 1),
          if (i : ℕ) = 0 then f ((m₁ :: ms)[(i : ℕ)]) else g ((m₁ :: ms)[(i : ℕ)])) := rfl
  rw [hcons, Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, List.getElem_cons_zero, Fin.val_succ,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, List.getElem_cons_succ]
  congr 1
  exact list_map_prod_eq_fin_prod g ms

private lemma composition_term_eq_sauermannWigdersonTerm (R : Type*) [CommRing R]
    {m n : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    (-1 : R) ^ c.length *
        (∏ i : Fin c.length,
          if (i : ℕ) = 0 then
            (((n - c.blocksFun i).choose (c.blocksFun i - 1) : ℕ) : R)
          else
            (((n - c.blocksFun i).choose (c.blocksFun i) : ℕ) : R)) =
      sauermannWigdersonTerm R n c.blocks := by
  have hne : c.blocks ≠ [] := by
    intro hnil
    have hm0 : m = 0 := c.blocks_eq_nil.mp hnil
    omega
  rcases List.exists_cons_of_ne_nil hne with ⟨m₁, ms, hblk⟩
  have hlen : c.length = (m₁ :: ms).length := by
    rw [← c.blocks_length, hblk]
  let e : Fin c.length ≃ Fin (m₁ :: ms).length := finCongr hlen
  have hequiv :
      (∏ i : Fin c.length,
          if (i : ℕ) = 0 then
            (((n - c.blocksFun i).choose (c.blocksFun i - 1) : ℕ) : R)
          else
            (((n - c.blocksFun i).choose (c.blocksFun i) : ℕ) : R)) =
        (∏ j : Fin (m₁ :: ms).length,
          if (j : ℕ) = 0 then
            (((n - (m₁ :: ms)[j]).choose ((m₁ :: ms)[j] - 1) : ℕ) : R)
          else
            (((n - (m₁ :: ms)[j]).choose ((m₁ :: ms)[j]) : ℕ) : R)) := by
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    have hval : (e i : ℕ) = (i : ℕ) := rfl
    have hget : c.blocksFun i = (m₁ :: ms)[e i] := by
      have hi' : (i : ℕ) < (List.ofFn c.blocksFun).length := by
        rw [List.length_ofFn]
        exact i.isLt
      have h1 : (List.ofFn c.blocksFun)[(i : ℕ)]'hi' = c.blocksFun i :=
        List.getElem_ofFn hi'
      have h2 : List.ofFn c.blocksFun = m₁ :: ms := c.ofFn_blocksFun.trans hblk
      have h3 : (List.ofFn c.blocksFun)[(i : ℕ)]'hi' = (m₁ :: ms)[(e i : ℕ)] := by
        simp only [h2, hval]
      exact h1.symm.trans h3
    simp only [hval, hget]
  rw [hequiv, prod_fin_eq_list_map_prod
    (fun x ↦ (((n - x).choose (x - 1) : ℕ) : R))
    (fun x ↦ (((n - x).choose x : ℕ) : R)) m₁ ms,
    hblk, sauermannWigdersonTerm_cons, ← c.blocks_length, hblk, List.length_cons, mul_assoc]

/-- Sauermann--Wigderson identity on canonical `Composition m`: for any commutative ring `R` and
integers `1 ≤ m ≤ n`,
$$\sum_{(m_1,\dots,m_t)} (-1)^t \binom{n - m_1}{m_1 - 1}
  \binom{n - m_2}{m_2} \cdots \binom{n - m_t}{m_t} = (-1)^m C_{m-1},$$
summed over all compositions `c : Composition m` of `m` into positive parts. -/
theorem sauermann_wigderson_identity (R : Type*) [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ c : Composition m,
        (-1 : R) ^ c.length *
          (∏ i : Fin c.length,
            if (i : ℕ) = 0 then
              (((n - c.blocksFun i).choose (c.blocksFun i - 1) : ℕ) : R)
            else
              (((n - c.blocksFun i).choose (c.blocksFun i) : ℕ) : R)) =
      (-1 : R) ^ m * (catalan (m - 1) : R) := by
  calc
    ∑ c : Composition m,
        (-1 : R) ^ c.length *
          (∏ i : Fin c.length,
            if (i : ℕ) = 0 then
              (((n - c.blocksFun i).choose (c.blocksFun i - 1) : ℕ) : R)
            else
              (((n - c.blocksFun i).choose (c.blocksFun i) : ℕ) : R))
        = ∑ c : Composition m, sauermannWigdersonTerm R n c.blocks := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          exact composition_term_eq_sauermannWigdersonTerm R hm c
    _ = ∑ K ∈ Combinatorics.posCompositions m, sauermannWigdersonTerm R n K := by
          rw [Combinatorics.posCompositions_def, Finset.sum_map]
          rfl
    _ = (-1 : R) ^ m * (catalan (m - 1) : R) :=
          sauermann_wigderson_identity_posCompositions R hm hmn

/-- Integer specialization of the Sauermann--Wigderson identity for `1 ≤ m ≤ n`. -/
theorem sauermann_wigderson_identity_int {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ c : Composition m,
        (-1 : ℤ) ^ c.length *
          (∏ i : Fin c.length,
            if (i : ℕ) = 0 then
              (((n - c.blocksFun i).choose (c.blocksFun i - 1) : ℕ) : ℤ)
            else
              (((n - c.blocksFun i).choose (c.blocksFun i) : ℕ) : ℤ)) =
      (-1 : ℤ) ^ m * (catalan (m - 1) : ℤ) :=
  sauermann_wigderson_identity ℤ hm hmn

/-! ### Concrete Non-Vacuity and Sharpness Checks -/

/-- Explicit verification of the Sauermann--Wigderson identity at `(m, n) = (3, 3)`:
the sum over all four compositions of `3` equals `(-1)^3 * C_2 = -2`. -/
theorem sauermann_wigderson_three_three :
    ∑ K ∈ Combinatorics.posCompositions 3, sauermannWigdersonTerm ℤ 3 K = -2 := by
  rw [sauermann_wigderson_identity_posCompositions ℤ (by omega) (by omega), catalan_two]
  norm_num

/-- Sharpness of the degree bound `k ≤ n` in the Catalan coefficients corollary: at
`(n, k) = (1, 2)`, `F_1(X) / F_2(X) = 1 / (1 + X)` has `X^2`-coefficient `1`, whereas
`(-1)^2 * C_2 = 2`. -/
theorem coeff_qFibInvRatio_sharp_one_two :
    coeff 2 (qFibInvRatio ℤ 1) ≠ (-1 : ℤ) ^ (2 : ℕ) * (catalan 2 : ℤ) := by
  have hmul : qFibInvRatio ℤ 1 * (1 + X : ℤ⟦X⟧) = 1 := by
    have h := qFibInvRatio_mul_qFib_succ ℤ 1
    rw [qFib_two, qFib_one, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at h
    exact h
  have hc1 : coeff 1 (qFibInvRatio ℤ 1) = -1 := coeff_one_qFibInvRatio ℤ le_rfl
  have h2 := congrArg (coeff 2) hmul
  have hlhs : coeff 2 (qFibInvRatio ℤ 1 * (1 + X : ℤ⟦X⟧)) =
      coeff 2 (qFibInvRatio ℤ 1) + coeff 1 (qFibInvRatio ℤ 1) := by
    rw [mul_add, mul_one, map_add, mul_comm, coeff_succ_X_mul]
  have hrhs : coeff 2 (1 : ℤ⟦X⟧) = 0 := by simp
  rw [hlhs, hrhs, hc1] at h2
  have hc2 : coeff 2 (qFibInvRatio ℤ 1) = 1 := by omega
  rw [hc2, catalan_two]
  norm_num

/-- Sharpness of the `O(X^{n+1})` error bound in the $q$-golden ratio theorem: at `n = 0`, `X^2`
does not divide `F_1(X) / F_0(X) - φ(X) = 1 - φ(X)` because `[X^1] φ(X) = 1`. -/
theorem not_X_pow_two_dvd_qFibRatio_zero_sub_qGoldenRatio :
    ¬ (X ^ 2 ∣ qFibRatio ℚ 0 - qGoldenRatio ℚ) := by
  intro hdvd
  have h1 : coeff 1 (qFibRatio ℚ 0 - qGoldenRatio ℚ) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hdvd 1 (by omega)
  rw [map_sub, qFibRatio_zero, coeff_one, ite_eq_right (by omega),
    coeff_qGoldenRatio_succ ℚ 0, catalan_zero] at h1
  norm_num at h1

end Papers.arxiv_2108_04963
