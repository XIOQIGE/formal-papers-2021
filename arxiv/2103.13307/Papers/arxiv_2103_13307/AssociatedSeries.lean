module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Remarkable Binomial Identities and Associated Exponential Power Series

This module formalizes the algebraic and analytic foundations of Haddad's associated power
series transform (`arXiv:2103.13307v1`), establishing:

1. **Remarkable polynomial and binomial identities**: the polynomial
   $$P(X, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} (X + n)^s$$
   and Haddad's auxiliary integer coefficient sequences $b(q, s)$ and $a(q, s) = \binom{s}{q}
   b(q, s)$, their binomial recurrence, vanishing $P(x, s) = 0$ over arbitrary commutative
   rings, and explicit specializations at $s = 0, 1, 2, 3$.
2. **Associated series coefficient transforms**: the forward transform
   $$v_0 = u_0, \qquad v_k = \sum_{n=1}^{k} \binom{k}{n} (-n)^{k-n} u_n \quad (k \ge 1),$$
   the inverse transform
   $$u_0 = v_0, \qquad u_n = \sum_{h=1}^{n} \binom{n-1}{h-1} n^{n-h} v_h \quad (n \ge 1),$$
   the Leibniz iterated-derivative formula for $t^n e^{-nt} / n!$ at $t = 0$, the transition
   orthogonality deduced from $P(h, k - h - 1) = 0$, mutual inversion, and the bundled linear
   equivalence `PowerSeries.assocCoeffLinearEquiv`.
3. **Prototype families and analytic series composition**: Kolberg's shifted-power family
   $v_n = y^{n-1} \leftrightarrow u_n = (y + n)^{n-1}$ (with $G(t) = e^{yt}/y$ for $y \ne 0$),
   the Opus 2 tree coefficients $v = \delta_{n,1} \leftrightarrow u_n = n^{n-1}$ ($n \ge 1$),
   Haddad's Kolbergisation coefficients $v = \delta_{n,2} \leftrightarrow u_n = (n - 1) n^{n-2}$
   ($n \ge 2$), the absolute-summability composition theorem $G(t) = H(t e^{-t})$ over $\mathbb{C}$
   and $\mathbb{R}$, and its analytic-continuation extension across $[0, 1)$ and
   $\{t \in (-1, 1) \mid |t e^{-t}| < e^{-1}\}$.

## Main declarations

* `Polynomial.kolbergRemarkablePoly`, `kolbergRemarkableSum`, `kolbergCoeffB`, `kolbergCoeffA`:
  Haddad's polynomial $P(X, s)$, its evaluation $P(x, s)$, and its integer coefficient sequences
  $b(q, s)$ and $a(q, s)$.
* `Polynomial.kolbergRemarkablePoly_eq_zero`, `kolbergRemarkableSum_eq_zero`: the vanishing
  identities $P(X, s) = 0$ and $P(x, s) = 0$ over any commutative ring.
* `PowerSeries.assocForwardCoeff`, `PowerSeries.assocInverseCoeff`,
  `PowerSeries.assocCoeffLinearEquiv`: the forward and inverse associated-series coefficient
  transforms and their bundled $R$-linear equivalence on $\mathbb{N} \to R$.
* `Real.iteratedDeriv_pow_mul_exp_neg_div_factorial_zero`: evaluation of the $k$-th derivative of
  $t \mapsto t^n e^{-nt} / n!$ at $t = 0$.
* `PowerSeries.sum_choose_mul_choose_sub_one_orthogonality`: transition matrix orthogonality
  between `assocInverseCoeff` and `assocForwardCoeff`.
* `PowerSeries.assocInverseCoeff_zpow_sub_one`, `PowerSeries.assocInverseCoeff_single_one`,
  `PowerSeries.assocInverseCoeff_single_two`: explicit associated-series pairs for Kolberg's
  prototype, Opus 2, and Kolbergisation.
* `Complex.hasSum_assocForwardCoeff_of_summable_mul_exp`,
  `Real.hasSum_assocForwardCoeff_of_summable_mul_exp`,
  `Complex.tsum_assocForwardCoeff_eq_of_ball`, `Real.tsum_assocForwardCoeff_eq_of_ball`:
  analytic composition $G(t) = H(t e^{-t})$ via Fubini summation and real-analytic continuation.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Quelques identités remarquables` (lines 182–221): `Polynomial.kolbergRemarkablePoly`,
    `kolbergRemarkableSum`, `kolbergCoeffB`, `kolbergCoeffA`,
    `Polynomial.coeff_kolbergRemarkablePoly_sub`, `kolbergCoeffB_zero`,
    `kolbergCoeffB_succ_succ_eq_sum`, `kolbergCoeffB_eq_zero_of_le`, `kolbergCoeffB_succ_succ`,
    `kolbergCoeffA_eq_zero`, `Polynomial.kolbergRemarkablePoly_eq_zero`,
    `kolbergRemarkableSum_eq_zero`, `kolbergRemarkableSum_zero`, `kolbergRemarkableSum_one`,
    `kolbergRemarkableSum_two`, `kolbergRemarkableSum_three`.
  - `Série associée` (lines 230–289) and `Une classe très particulière de quatuors` (lines
    447–454): `PowerSeries.assocForwardCoeff`, `PowerSeries.assocForwardCoeff_eq_sum_range`,
    `PowerSeries.assocInverseCoeff`, `Real.iteratedDeriv_pow_mul_exp_neg_div_factorial_zero`,
    `Real.iteratedDeriv_sum_pow_mul_exp_neg_div_factorial_zero`,
    `PowerSeries.sum_choose_mul_choose_sub_one_orthogonality`,
    `PowerSeries.assocForwardCoeff_assocInverseCoeff`,
    `PowerSeries.assocInverseCoeff_assocForwardCoeff`, `PowerSeries.eq_assocForwardCoeff_iff`,
    `PowerSeries.assocCoeffLinearEquiv`,
    `Complex.hasSum_assocForwardCoeff_of_summable_mul_exp`,
    `Real.hasSum_assocForwardCoeff_of_summable_mul_exp`,
    `Complex.tsum_assocForwardCoeff_eq_of_ball`, `Real.tsum_assocForwardCoeff_eq_of_ball`,
    `Complex.tsum_assocForwardCoeff_eq_of_abs_mul_exp_neg_lt`,
    `Real.tsum_assocForwardCoeff_eq_of_abs_mul_exp_neg_lt`.
  - `Un exemple prototype` (lines 292–302):
    `PowerSeries.sum_choose_sub_one_mul_pow_eq_add_pow`,
    `PowerSeries.assocInverseCoeff_zpow_sub_one`,
    `PowerSeries.assocForwardCoeff_add_nat_zpow_sub_one`,
    `Complex.hasSum_zpow_sub_one_mul_pow_div_factorial`,
    `Real.hasSum_zpow_sub_one_mul_pow_div_factorial`.
  - `Pour y = 0` / Opus 2 coefficients (lines 551–562):
    `PowerSeries.assocInverseCoeff_single_one`,
    `PowerSeries.assocForwardCoeff_ite_pow_sub_one`.
  - `Kolbergisation` coefficients (lines 697–703):
    `PowerSeries.assocInverseCoeff_single_two`,
    `PowerSeries.assocForwardCoeff_ite_sub_one_mul_pow_sub_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology

/-! ### 1. Remarkable polynomial and binomial identities -/

section RemarkableIdentities

namespace Polynomial

open _root_.Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- Haddad's alternating binomial polynomial
$P(X, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} (X + n)^s$ over a commutative ring $R$. -/
noncomputable def kolbergRemarkablePoly (s : ℕ) : Polynomial R :=
  ∑ n ∈ Finset.range (s + 2),
    Polynomial.C ((-1 : R) ^ n * (s + 1).choose n) * (Polynomial.X + Polynomial.C (n : R)) ^ s

/-- Explicit sum expansion of `Polynomial.kolbergRemarkablePoly`. -/
theorem kolbergRemarkablePoly_def (s : ℕ) :
    kolbergRemarkablePoly (R := R) s =
      ∑ n ∈ Finset.range (s + 2),
        Polynomial.C ((-1 : R) ^ n * (s + 1).choose n) *
          (Polynomial.X + Polynomial.C (n : R)) ^ s := by
  rfl

/-- Mapping `Polynomial.kolbergRemarkablePoly` along a ring homomorphism preserves it. -/
theorem map_kolbergRemarkablePoly {S : Type*} [CommRing S] (f : R →+* S) (s : ℕ) :
    (kolbergRemarkablePoly (R := R) s).map f = kolbergRemarkablePoly (R := S) s := by
  rw [kolbergRemarkablePoly_def, kolbergRemarkablePoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Every coefficient of `Polynomial.kolbergRemarkablePoly s` strictly above degree $s$ is zero. -/
theorem coeff_kolbergRemarkablePoly_eq_zero_of_lt {s k : ℕ} (hsk : s < k) :
    (kolbergRemarkablePoly (R := R) s).coeff k = 0 := by
  rw [kolbergRemarkablePoly_def]
  change Polynomial.lcoeff R k _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  change (Polynomial.C _ * (Polynomial.X + Polynomial.C (n : R)) ^ s).coeff k = 0
  rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hsk, Nat.cast_zero, mul_zero,
    mul_zero]

end CommRing

end Polynomial

section SumAndCoeffs

variable {R : Type*} [CommRing R]

/-- Haddad's alternating binomial sum
$P(x, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} (x + n)^s$ evaluated at $x \in R$. -/
def kolbergRemarkableSum (x : R) (s : ℕ) : R :=
  ∑ n ∈ Finset.range (s + 2), (-1 : R) ^ n * (s + 1).choose n * (x + n) ^ s

/-- Explicit sum expansion of `kolbergRemarkableSum`. -/
theorem kolbergRemarkableSum_def (x : R) (s : ℕ) :
    kolbergRemarkableSum x s =
      ∑ n ∈ Finset.range (s + 2), (-1 : R) ^ n * (s + 1).choose n * (x + n) ^ s := by
  rfl

/-- Evaluating `Polynomial.kolbergRemarkablePoly s` at $x \in R$ gives
`kolbergRemarkableSum x s`. -/
@[grind =]
theorem Polynomial.eval_kolbergRemarkablePoly (x : R) (s : ℕ) :
    (Polynomial.kolbergRemarkablePoly s).eval x = kolbergRemarkableSum x s := by
  rw [Polynomial.kolbergRemarkablePoly_def, kolbergRemarkableSum_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Haddad's auxiliary alternating power sum
$b(q, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} n^q \in \mathbb{Z}$. -/
def kolbergCoeffB (q s : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (s + 2), (-1 : ℤ) ^ n * (s + 1).choose n * (n : ℤ) ^ q

/-- Explicit sum expansion of `kolbergCoeffB`. -/
theorem kolbergCoeffB_def (q s : ℕ) :
    kolbergCoeffB q s =
      ∑ n ∈ Finset.range (s + 2), (-1 : ℤ) ^ n * (s + 1).choose n * (n : ℤ) ^ q := by
  rfl

/-- Haddad's polynomial coefficient sequence $a(q, s) = \binom{s}{q} b(q, s) \in \mathbb{Z}$,
representing the coefficient of $X^{s-q}$ in $P(X, s)$ for $q \le s$. -/
def kolbergCoeffA (q s : ℕ) : ℤ :=
  s.choose q * kolbergCoeffB q s

/-- Explicit formula for `kolbergCoeffA` in terms of `kolbergCoeffB`. -/
theorem kolbergCoeffA_def (q s : ℕ) :
    kolbergCoeffA q s = s.choose q * kolbergCoeffB q s := by
  rfl

/-- For $q \le s$, the coefficient of $X^{s-q}$ in `Polynomial.kolbergRemarkablePoly s` over
$\mathbb{Z}$ equals `kolbergCoeffA q s`. -/
theorem Polynomial.coeff_kolbergRemarkablePoly_sub {q s : ℕ} (hq : q ≤ s) :
    (Polynomial.kolbergRemarkablePoly (R := ℤ) s).coeff (s - q) = kolbergCoeffA q s := by
  rw [Polynomial.kolbergRemarkablePoly_def, kolbergCoeffA_def, kolbergCoeffB_def, Finset.mul_sum]
  change Polynomial.lcoeff ℤ (s - q) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (Polynomial.C _ * (Polynomial.X + Polynomial.C (n : ℤ)) ^ s).coeff (s - q) = _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.sub_sub_self hq,
    Nat.choose_symm hq]
  ring

/-- Base case $b(0, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} = 0$ for all $s \in \mathbb{N}$. -/
@[simp]
theorem kolbergCoeffB_zero (s : ℕ) : kolbergCoeffB 0 s = 0 := by
  simpa [kolbergCoeffB] using Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero s)

/-- Unrestricted binomial recurrence for `kolbergCoeffB`: shifting the summation index $n = m + 1$
yields $b(q + 1, s + 1) = -(s + 2) \sum_{j=0}^{q} \binom{q}{j} b(j, s)$ for all $q, s \in
\mathbb{N}$. -/
theorem kolbergCoeffB_succ_succ_eq_sum (q s : ℕ) :
    kolbergCoeffB (q + 1) (s + 1) =
      -((s : ℤ) + 2) * ∑ j ∈ Finset.range (q + 1), (q.choose j : ℤ) * kolbergCoeffB j s := by
  rw [kolbergCoeffB_def, Finset.sum_range_succ' _ (s + 2)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, CharP.cast_eq_zero,
    zero_pow (Nat.succ_ne_zero q), mul_zero, add_zero]
  have hterm : ∀ m ∈ Finset.range (s + 2),
      (-1 : ℤ) ^ (m + 1) * ((s + 2).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) ^ (q + 1) =
        -((s : ℤ) + 2) * ((-1 : ℤ) ^ m * ((s + 1).choose m : ℤ) * ((m : ℤ) + 1) ^ q) := by
    intro m _
    have hch : (s + 2) * (s + 1).choose m = (s + 2).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq (s + 1) m
    have hchZ : ((s + 2 : ℕ) : ℤ) * ((s + 1).choose m : ℤ) =
        ((s + 2).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
      exact_mod_cast hch
    rw [pow_succ (-1 : ℤ), pow_succ ((m + 1 : ℕ) : ℤ)]
    calc
      ((-1 : ℤ) ^ m * -1) * ((s + 2).choose (m + 1) : ℤ) *
          (((m + 1 : ℕ) : ℤ) ^ q * ((m + 1 : ℕ) : ℤ))
          = -((-1 : ℤ) ^ m * (((s + 2).choose (m + 1) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              ((m + 1 : ℕ) : ℤ) ^ q) := by ring
      _ = -((-1 : ℤ) ^ m * (((s + 2 : ℕ) : ℤ) * ((s + 1).choose m : ℤ)) *
              ((m + 1 : ℕ) : ℤ) ^ q) := by rw [← hchZ]
      _ = -((s : ℤ) + 2) * ((-1 : ℤ) ^ m * ((s + 1).choose m : ℤ) * ((m : ℤ) + 1) ^ q) := by
          push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  simp_rw [fun m : ℕ ↦ add_pow (m : ℤ) 1 q, one_pow, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kolbergCoeffB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Vanishing of Haddad's sequence $b(q, s)$ for all $q \le s$. -/
theorem kolbergCoeffB_eq_zero_of_le {q s : ℕ} (hq : q ≤ s) : kolbergCoeffB q s = 0 := by
  induction s generalizing q with
  | zero =>
    obtain rfl : q = 0 := Nat.eq_zero_of_le_zero hq
    exact kolbergCoeffB_zero 0
  | succ s ih =>
    cases q with
    | zero => exact kolbergCoeffB_zero (s + 1)
    | succ q =>
      rw [kolbergCoeffB_succ_succ_eq_sum]
      have hsum : ∑ j ∈ Finset.range (q + 1), (q.choose j : ℤ) * kolbergCoeffB j s = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjq : j ≤ s := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans
          (Nat.succ_le_succ_iff.mp hq)
        rw [ih hjq, mul_zero]
      rw [hsum, mul_zero]

/-- Two-term recurrence $b(q + 1, s + 1) = -(s + 2) b(q, s)$ valid for all $q \le s + 1$
(covering Haddad's range $q \le s$ as well as the first nonzero diagonal $q = s + 1$). -/
theorem kolbergCoeffB_succ_succ {q s : ℕ} (hq : q ≤ s + 1) :
    kolbergCoeffB (q + 1) (s + 1) = -((s : ℤ) + 2) * kolbergCoeffB q s := by
  rw [kolbergCoeffB_succ_succ_eq_sum, Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range q, (q.choose j : ℤ) * kolbergCoeffB j s = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjs : j ≤ s := by
      have hjlt : j < q := Finset.mem_range.mp hj
      omega
    rw [kolbergCoeffB_eq_zero_of_le hjs, mul_zero]
  rw [hlow, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

/-- Sharpness check for `kolbergCoeffB_succ_succ`: at $(q, s) = (2, 0)$ (where $q = s + 2$),
$b(3, 1) = 6$ whereas $-(0 + 2) b(2, 0) = 2$. -/
theorem kolbergCoeffB_three_one_ne :
    kolbergCoeffB 3 1 = 6 ∧ -((0 : ℤ) + 2) * kolbergCoeffB 2 0 = 2 := by
  decide

/-- Vanishing of Haddad's coefficient sequence $a(q, s) = 0$ for all $q, s \in \mathbb{N}$. -/
@[simp]
theorem kolbergCoeffA_eq_zero (q s : ℕ) : kolbergCoeffA q s = 0 := by
  rw [kolbergCoeffA_def]
  by_cases hq : q ≤ s
  · rw [kolbergCoeffB_eq_zero_of_le hq, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hq), Nat.cast_zero, zero_mul]

/-- **Remarkable polynomial identity**: for every $s \in \mathbb{N}$ and every commutative ring $R$,
$P(X, s) = \sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} (X + n)^s = 0$ in $R[X]$. -/
@[simp]
theorem Polynomial.kolbergRemarkablePoly_eq_zero (s : ℕ) :
    Polynomial.kolbergRemarkablePoly (R := R) s = 0 := by
  have hZ : Polynomial.kolbergRemarkablePoly (R := ℤ) s = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hks : k ≤ s
    · have hsub : s - (s - k) = k := Nat.sub_sub_self hks
      rw [← hsub, Polynomial.coeff_kolbergRemarkablePoly_sub (Nat.sub_le s k),
        kolbergCoeffA_eq_zero]
    · exact Polynomial.coeff_kolbergRemarkablePoly_eq_zero_of_lt (Nat.lt_of_not_ge hks)
  rw [← Polynomial.map_kolbergRemarkablePoly (Int.castRingHom R) s, hZ, Polynomial.map_zero]

/-- **Remarkable binomial sum identity**: for every $s \in \mathbb{N}$ and every element $x$ of a
commutative ring $R$, $\sum_{n=0}^{s+1} (-1)^n \binom{s+1}{n} (x + n)^s = 0$. -/
@[simp, grind =]
theorem kolbergRemarkableSum_eq_zero (x : R) (s : ℕ) : kolbergRemarkableSum x s = 0 := by
  rw [← Polynomial.eval_kolbergRemarkablePoly, Polynomial.kolbergRemarkablePoly_eq_zero,
    Polynomial.eval_zero]

/-- Explicit $s = 0$ expansion $P(x, 0) = 1 - 1 = 0$. -/
theorem kolbergRemarkableSum_zero (x : R) :
    kolbergRemarkableSum x 0 = 1 - 1 ∧ (1 - 1 : R) = 0 := by
  simp

/-- Explicit $s = 1$ expansion $P(x, 1) = x - 2(x + 1) + (x + 2) = 0$. -/
theorem kolbergRemarkableSum_one (x : R) :
    kolbergRemarkableSum x 1 = x - 2 * (x + 1) + (x + 2) ∧
      x - 2 * (x + 1) + (x + 2) = 0 := by
  have hexp : kolbergRemarkableSum x 1 = x - 2 * (x + 1) + (x + 2) := by
    simp only [kolbergRemarkableSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num
    ring
  exact ⟨hexp, hexp ▸ kolbergRemarkableSum_eq_zero x 1⟩

/-- Explicit $s = 2$ expansion $P(x, 2) = x^2 - 3(x + 1)^2 + 3(x + 2)^2 - (x + 3)^2 = 0$. -/
theorem kolbergRemarkableSum_two (x : R) :
    kolbergRemarkableSum x 2 =
        x ^ 2 - 3 * (x + 1) ^ 2 + 3 * (x + 2) ^ 2 - (x + 3) ^ 2 ∧
      x ^ 2 - 3 * (x + 1) ^ 2 + 3 * (x + 2) ^ 2 - (x + 3) ^ 2 = 0 := by
  have hexp : kolbergRemarkableSum x 2 =
      x ^ 2 - 3 * (x + 1) ^ 2 + 3 * (x + 2) ^ 2 - (x + 3) ^ 2 := by
    simp only [kolbergRemarkableSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num
    ring
  exact ⟨hexp, hexp ▸ kolbergRemarkableSum_eq_zero x 2⟩

/-- Explicit $s = 3$ expansion
$P(x, 3) = x^3 - 4(x + 1)^3 + 6(x + 2)^3 - 4(x + 3)^3 + (x + 4)^3 = 0$. -/
theorem kolbergRemarkableSum_three (x : R) :
    kolbergRemarkableSum x 3 =
        x ^ 3 - 4 * (x + 1) ^ 3 + 6 * (x + 2) ^ 3 - 4 * (x + 3) ^ 3 + (x + 4) ^ 3 ∧
      x ^ 3 - 4 * (x + 1) ^ 3 + 6 * (x + 2) ^ 3 - 4 * (x + 3) ^ 3 + (x + 4) ^ 3 = 0 := by
  have hexp : kolbergRemarkableSum x 3 =
      x ^ 3 - 4 * (x + 1) ^ 3 + 6 * (x + 2) ^ 3 - 4 * (x + 3) ^ 3 + (x + 4) ^ 3 := by
    simp only [kolbergRemarkableSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
    ring
  exact ⟨hexp, hexp ▸ kolbergRemarkableSum_eq_zero x 3⟩

end SumAndCoeffs

end RemarkableIdentities

/-! ### 2. Associated series coefficient transforms and orthogonality -/

namespace PowerSeries

section Transforms

variable {R : Type*} [CommRing R]

/-- Forward associated-series coefficient transform mapping the exponential Taylor coefficients
$u = (u_n)_{n \ge 0}$ of $H(x) = \sum_{n \ge 0} u_n x^n / n!$ to the exponential Taylor
coefficients $v = (v_k)_{k \ge 0}$ of $G(t) = H(t e^{-t})$:
$v_0 = u_0$ and $v_k = \sum_{n=1}^{k} \binom{k}{n} (-n)^{k-n} u_n$ for $k \ge 1$. -/
def assocForwardCoeff (u : ℕ → R) : ℕ → R
  | 0 => u 0
  | k + 1 => ∑ n ∈ Finset.Icc 1 (k + 1),
      ((k + 1).choose n : R) * (-(n : R)) ^ (k + 1 - n) * u n

/-- Explicit piecewise definition of `PowerSeries.assocForwardCoeff`. -/
theorem assocForwardCoeff_def (u : ℕ → R) (k : ℕ) :
    assocForwardCoeff u k =
      match k with
      | 0 => u 0
      | k + 1 => ∑ n ∈ Finset.Icc 1 (k + 1),
          ((k + 1).choose n : R) * (-(n : R)) ^ (k + 1 - n) * u n := by
  cases k <;> rfl

/-- Zero-index value $v_0 = u_0$ of `PowerSeries.assocForwardCoeff`. -/
@[simp, grind =]
theorem assocForwardCoeff_zero (u : ℕ → R) : assocForwardCoeff u 0 = u 0 := by rfl

/-- Successor formula $v_{k+1} = \sum_{n=1}^{k+1} \binom{k+1}{n} (-n)^{k+1-n} u_n$. -/
theorem assocForwardCoeff_succ (u : ℕ → R) (k : ℕ) :
    assocForwardCoeff u (k + 1) =
      ∑ n ∈ Finset.Icc 1 (k + 1), ((k + 1).choose n : R) * (-(n : R)) ^ (k + 1 - n) * u n := by
  rfl

/-- Positive-index formula $v_k = \sum_{n=1}^{k} \binom{k}{n} (-n)^{k-n} u_n$ for $k \ge 1$. -/
theorem assocForwardCoeff_of_pos (u : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    assocForwardCoeff u k =
      ∑ n ∈ Finset.Icc 1 k, (k.choose n : R) * (-(n : R)) ^ (k - n) * u n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Uniform range-sum representation $v_k = \sum_{n=0}^{k} \binom{k}{n} (-n)^{k-n} u_n$ valid for
every $k \in \mathbb{N}$ (under the standard convention $0^0 = 1$). -/
theorem assocForwardCoeff_eq_sum_range (u : ℕ → R) (k : ℕ) :
    assocForwardCoeff u k =
      ∑ n ∈ Finset.range (k + 1), (k.choose n : R) * (-(n : R)) ^ (k - n) * u n := by
  cases k with
  | zero => simp
  | succ k =>
    rw [assocForwardCoeff_succ]
    have hsplit : Finset.range (k + 2) = insert 0 (Finset.Icc 1 (k + 1)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [zero_pow (Nat.succ_ne_zero k)]

/-- First-order value $v_1 = u_1$ of `PowerSeries.assocForwardCoeff`. -/
@[simp]
theorem assocForwardCoeff_one (u : ℕ → R) : assocForwardCoeff u 1 = u 1 := by
  simp [assocForwardCoeff_succ]

/-- `PowerSeries.assocForwardCoeff` maps the zero sequence to the zero sequence. -/
@[simp]
theorem assocForwardCoeff_zero_fun : assocForwardCoeff (0 : ℕ → R) = 0 := by
  ext k
  rw [assocForwardCoeff_eq_sum_range]
  simp

/-- Additivity of `PowerSeries.assocForwardCoeff`. -/
theorem assocForwardCoeff_add (u₁ u₂ : ℕ → R) :
    assocForwardCoeff (u₁ + u₂) = assocForwardCoeff u₁ + assocForwardCoeff u₂ := by
  ext k
  simp only [Pi.add_apply, assocForwardCoeff_eq_sum_range, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `PowerSeries.assocForwardCoeff`. -/
theorem assocForwardCoeff_smul (c : R) (u : ℕ → R) :
    assocForwardCoeff (c • u) = c • assocForwardCoeff u := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, assocForwardCoeff_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Ring homomorphisms commute with `PowerSeries.assocForwardCoeff`. -/
theorem map_assocForwardCoeff {S : Type*} [CommRing S] (f : R →+* S) (u : ℕ → R) (k : ℕ) :
    f (assocForwardCoeff u k) = assocForwardCoeff (f ∘ u) k := by
  simp [assocForwardCoeff_eq_sum_range]

/-- Inverse associated-series coefficient transform recovering the coefficients
$u = (u_n)_{n \ge 0}$ of $H(x)$ from the coefficients $v = (v_h)_{h \ge 0}$ of $G(t) = H(t e^{-t})$:
$u_0 = v_0$ and $u_n = \sum_{h=1}^{n} \binom{n-1}{h-1} n^{n-h} v_h$ for $n \ge 1$. -/
def assocInverseCoeff (v : ℕ → R) : ℕ → R
  | 0 => v 0
  | n + 1 => ∑ h ∈ Finset.Icc 1 (n + 1),
      (n.choose (h - 1) : R) * ((n + 1 : ℕ) : R) ^ (n + 1 - h) * v h

/-- Explicit piecewise definition of `PowerSeries.assocInverseCoeff`. -/
theorem assocInverseCoeff_def (v : ℕ → R) (n : ℕ) :
    assocInverseCoeff v n =
      match n with
      | 0 => v 0
      | n + 1 => ∑ h ∈ Finset.Icc 1 (n + 1),
          (n.choose (h - 1) : R) * ((n + 1 : ℕ) : R) ^ (n + 1 - h) * v h := by
  cases n <;> rfl

/-- Zero-index value $u_0 = v_0$ of `PowerSeries.assocInverseCoeff`. -/
@[simp, grind =]
theorem assocInverseCoeff_zero (v : ℕ → R) : assocInverseCoeff v 0 = v 0 := by rfl

/-- Successor formula $u_{n+1} = \sum_{h=1}^{n+1} \binom{n}{h-1} (n + 1)^{n+1-h} v_h$. -/
theorem assocInverseCoeff_succ (v : ℕ → R) (n : ℕ) :
    assocInverseCoeff v (n + 1) =
      ∑ h ∈ Finset.Icc 1 (n + 1),
        (n.choose (h - 1) : R) * ((n + 1 : ℕ) : R) ^ (n + 1 - h) * v h := by
  rfl

/-- Positive-index formula $u_n = \sum_{h=1}^{n} \binom{n-1}{h-1} n^{n-h} v_h$ for $n \ge 1$. -/
theorem assocInverseCoeff_of_pos (v : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    assocInverseCoeff v n =
      ∑ h ∈ Finset.Icc 1 n, ((n - 1).choose (h - 1) : R) * (n : R) ^ (n - h) * v h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- First-order value $u_1 = v_1$ of `PowerSeries.assocInverseCoeff`. -/
@[simp]
theorem assocInverseCoeff_one (v : ℕ → R) : assocInverseCoeff v 1 = v 1 := by
  simp [assocInverseCoeff_succ]

/-- `PowerSeries.assocInverseCoeff` maps the zero sequence to the zero sequence. -/
@[simp]
theorem assocInverseCoeff_zero_fun : assocInverseCoeff (0 : ℕ → R) = 0 := by
  ext n
  cases n <;> simp [assocInverseCoeff_succ]

/-- Additivity of `PowerSeries.assocInverseCoeff`. -/
theorem assocInverseCoeff_add (v₁ v₂ : ℕ → R) :
    assocInverseCoeff (v₁ + v₂) = assocInverseCoeff v₁ + assocInverseCoeff v₂ := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [assocInverseCoeff_succ, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `PowerSeries.assocInverseCoeff`. -/
theorem assocInverseCoeff_smul (c : R) (v : ℕ → R) :
    assocInverseCoeff (c • v) = c • assocInverseCoeff v := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Pi.smul_apply, smul_eq_mul, assocInverseCoeff_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring

/-- Ring homomorphisms commute with `PowerSeries.assocInverseCoeff`. -/
theorem map_assocInverseCoeff {S : Type*} [CommRing S] (f : R →+* S) (v : ℕ → R) (n : ℕ) :
    f (assocInverseCoeff v n) = assocInverseCoeff (f ∘ v) n := by
  cases n with
  | zero => simp
  | succ n => simp [assocInverseCoeff_succ]

/-- **Transition orthogonality**: for $1 \le h \le k$ and any commutative ring $R$,
$$\sum_{n=h}^{k} \binom{k}{n} \binom{n-1}{h-1} (-n)^{k-n} n^{n-h} = \delta_{h,k}.$$
For $h < k$, this reduces directly to `kolbergRemarkableSum_eq_zero` at $x = h$ and
$s = k - h - 1$. -/
theorem sum_choose_mul_choose_sub_one_orthogonality {h k : ℕ} (hh : 1 ≤ h) (hhk : h ≤ k) :
    ∑ n ∈ Finset.Icc h k,
      (k.choose n : R) * ((n - 1).choose (h - 1) : R) *
        (-(n : R)) ^ (k - n) * (n : R) ^ (n - h) =
      if h = k then 1 else 0 := by
  rcases eq_or_lt_of_le hhk with rfl | hlt
  · simp
  · rw [ite_eq_right (ne_of_lt hlt)]
    set s : ℕ := k - h - 1
    have hk_eq : k = h + s + 1 := by omega
    have hmap : Finset.Icc h k =
        (Finset.range (s + 2)).map ⟨fun m ↦ h + m, add_right_injective h⟩ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hn
        exact ⟨n - h, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hmap, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ m ∈ Finset.range (s + 2),
        (k.choose (h + m) : R) * ((h + m - 1).choose (h - 1) : R) *
            (-((h + m : ℕ) : R)) ^ (k - (h + m)) * ((h + m : ℕ) : R) ^ (h + m - h) =
          (h : R) * (k.choose h : R) * (-1 : R) ^ (s + 1) *
            ((-1 : R) ^ m * ((s + 1).choose m : R) * ((h : R) + (m : R)) ^ s) := by
      intro m hm
      have hm_le : m ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub1 : k - (h + m) = s + 1 - m := by omega
      have hsub2 : h + m - h = m := Nat.add_sub_cancel_left h m
      have hch1 : (h + m) * (h + m - 1).choose (h - 1) = (h + m).choose h * h := by
        have h1 := Nat.add_one_mul_choose_eq (h - 1 + m) (h - 1)
        have ha : h - 1 + m + 1 = h + m := by omega
        have hb : h - 1 + m = h + m - 1 := by omega
        have hc : h - 1 + 1 = h := by omega
        rw [ha, hb, hc] at h1
        exact h1
      have hch2 : k.choose (h + m) * (h + m).choose h = k.choose h * (s + 1).choose m := by
        have h2 := Nat.choose_mul (n := k) (k := h + m) (s := h) (Nat.le_add_right h m)
        have hd : k - h = s + 1 := by omega
        rw [hd, hsub2] at h2
        exact h2
      have hcomb_nat :
          k.choose (h + m) * (h + m - 1).choose (h - 1) * (h + m) =
            h * k.choose h * (s + 1).choose m := by
        calc
          k.choose (h + m) * (h + m - 1).choose (h - 1) * (h + m)
              = k.choose (h + m) * ((h + m) * (h + m - 1).choose (h - 1)) := by ring
          _ = k.choose (h + m) * ((h + m).choose h * h) := by rw [hch1]
          _ = (k.choose (h + m) * (h + m).choose h) * h := by ring
          _ = (k.choose h * (s + 1).choose m) * h := by rw [hch2]
          _ = h * k.choose h * (s + 1).choose m := by ring
      have hcomb :
          (k.choose (h + m) : R) * ((h + m - 1).choose (h - 1) : R) * ((h + m : ℕ) : R) =
            (h : R) * (k.choose h : R) * ((s + 1).choose m : R) := by
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hcomb_nat
      have hsign : (-1 : R) ^ (s + 1 - m) = (-1 : R) ^ (s + 1) * (-1 : R) ^ m := by
        have hexp : s + 1 = (s + 1 - m) + m := by omega
        have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        calc
          (-1 : R) ^ (s + 1 - m)
              = (-1 : R) ^ (s + 1 - m) * ((-1 : R) ^ m * (-1 : R) ^ m) := by rw [hm2, mul_one]
          _ = ((-1 : R) ^ (s + 1 - m) * (-1 : R) ^ m) * (-1 : R) ^ m := by ring
          _ = (-1 : R) ^ (s + 1) * (-1 : R) ^ m := by rw [← pow_add, ← hexp]
      have hpow :
          (-((h + m : ℕ) : R)) ^ (s + 1 - m) * ((h + m : ℕ) : R) ^ m =
            (-1 : R) ^ (s + 1) * (-1 : R) ^ m * ((h + m : ℕ) : R) * ((h : R) + (m : R)) ^ s := by
        rw [neg_eq_neg_one_mul ((h + m : ℕ) : R), mul_pow, mul_assoc, ← pow_add,
          Nat.sub_add_cancel hm_le, pow_succ' ((h + m : ℕ) : R) s, hsign, Nat.cast_add]
        ring
      rw [hsub1, hsub2, mul_assoc (_ * _), hpow]
      calc
        (k.choose (h + m) : R) * ((h + m - 1).choose (h - 1) : R) *
            ((-1 : R) ^ (s + 1) * (-1 : R) ^ m * ((h + m : ℕ) : R) * ((h : R) + (m : R)) ^ s)
            = ((k.choose (h + m) : R) * ((h + m - 1).choose (h - 1) : R) * ((h + m : ℕ) : R)) *
                ((-1 : R) ^ (s + 1) * (-1 : R) ^ m * ((h : R) + (m : R)) ^ s) := by ring
        _ = ((h : R) * (k.choose h : R) * ((s + 1).choose m : R)) *
                ((-1 : R) ^ (s + 1) * (-1 : R) ^ m * ((h : R) + (m : R)) ^ s) := by rw [hcomb]
        _ = (h : R) * (k.choose h : R) * (-1 : R) ^ (s + 1) *
              ((-1 : R) ^ m * ((s + 1).choose m : R) * ((h : R) + (m : R)) ^ s) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← kolbergRemarkableSum_def,
      kolbergRemarkableSum_eq_zero, mul_zero]

/-- Applying `PowerSeries.assocForwardCoeff` after `PowerSeries.assocInverseCoeff` is the identity
on sequences $\mathbb{N} \to R$. -/
@[simp, grind =]
theorem assocForwardCoeff_assocInverseCoeff (v : ℕ → R) :
    assocForwardCoeff (assocInverseCoeff v) = v := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [assocForwardCoeff_succ]
    have hexpand : ∀ n ∈ Finset.Icc 1 (k + 1),
        ((k + 1).choose n : R) * (-(n : R)) ^ (k + 1 - n) * assocInverseCoeff v n =
          ∑ h ∈ Finset.Icc 1 n,
            ((k + 1).choose n : R) * ((n - 1).choose (h - 1) : R) *
              (-(n : R)) ^ (k + 1 - n) * (n : R) ^ (n - h) * v h := by
      intro n hn
      rw [assocInverseCoeff_of_pos v (Finset.mem_Icc.mp hn).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hexpand]
    have hswap :
        (∑ n ∈ Finset.Icc 1 (k + 1), ∑ h ∈ Finset.Icc 1 n,
            ((k + 1).choose n : R) * ((n - 1).choose (h - 1) : R) *
              (-(n : R)) ^ (k + 1 - n) * (n : R) ^ (n - h) * v h) =
          ∑ h ∈ Finset.Icc 1 (k + 1), ∑ n ∈ Finset.Icc h (k + 1),
            ((k + 1).choose n : R) * ((n - 1).choose (h - 1) : R) *
              (-(n : R)) ^ (k + 1 - n) * (n : R) ^ (n - h) * v h := by
      simp_rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨n, h⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨n₁, h₁⟩ _ ⟨n₂, h₂⟩ _ heq
        obtain ⟨rfl, heq'⟩ := Sigma.mk.inj_iff.mp heq
        obtain rfl := eq_of_heq heq'
        rfl
      · rintro ⟨h, n⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨hh1, _⟩, ⟨hhn, hnk⟩⟩ := hp
        exact ⟨⟨n, h⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_Icc.mpr ⟨hh1.trans hhn, hnk⟩, Finset.mem_Icc.mpr ⟨hh1, hhn⟩⟩), rfl⟩
    rw [hswap]
    have horth : ∀ h ∈ Finset.Icc 1 (k + 1),
        (∑ n ∈ Finset.Icc h (k + 1),
            ((k + 1).choose n : R) * ((n - 1).choose (h - 1) : R) *
              (-(n : R)) ^ (k + 1 - n) * (n : R) ^ (n - h) * v h) =
          if h = k + 1 then v (k + 1) else 0 := by
      intro h hh
      have hh' := Finset.mem_Icc.mp hh
      rw [← Finset.sum_mul, sum_choose_mul_choose_sub_one_orthogonality hh'.1 hh'.2]
      split_ifs with h_eq
      · rw [one_mul, h_eq]
      · exact zero_mul (v h)
    have hmem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq', ite_eq_left hmem]

private lemma eq_zero_of_assocForwardCoeff_eq_zero {w : ℕ → R} (hw : assocForwardCoeff w = 0) :
    w = 0 := by
  ext n
  simp only [Pi.zero_apply]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa using congrFun hw 0
    | succ k =>
      have hwk : assocForwardCoeff w (k + 1) = 0 := congrFun hw (k + 1)
      rw [assocForwardCoeff_succ] at hwk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)] at hwk
      have hlow : ∑ m ∈ Finset.Icc 1 k,
          ((k + 1).choose m : R) * (-(m : R)) ^ (k + 1 - m) * w m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmk : m < k + 1 := by
          have := (Finset.mem_Icc.mp hm).2
          omega
        rw [ih m hmk, mul_zero]
      rw [hlow, add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        one_mul] at hwk
      exact hwk

/-- Injectivity of `PowerSeries.assocForwardCoeff`, proved by unitriangular strong induction. -/
theorem assocForwardCoeff_injective : Function.Injective (assocForwardCoeff (R := R)) := by
  intro u₁ u₂ h
  have hsub : assocForwardCoeff (u₁ - u₂) = 0 := by
    have hadd : assocForwardCoeff (u₁ - u₂) + assocForwardCoeff u₂ = assocForwardCoeff u₁ := by
      rw [← assocForwardCoeff_add, sub_add_cancel]
    rw [h] at hadd
    exact add_eq_right.mp hadd
  exact sub_eq_zero.mp (eq_zero_of_assocForwardCoeff_eq_zero hsub)

/-- Applying `PowerSeries.assocInverseCoeff` after `PowerSeries.assocForwardCoeff` is the identity
on sequences $\mathbb{N} \to R$. -/
@[simp, grind =]
theorem assocInverseCoeff_assocForwardCoeff (u : ℕ → R) :
    assocInverseCoeff (assocForwardCoeff u) = u :=
  assocForwardCoeff_injective (assocForwardCoeff_assocInverseCoeff (assocForwardCoeff u))

/-- Mutual equivalence between the forward and inverse associated-series coefficient relations:
$v = \mathrm{assocForwardCoeff}(u) \iff u = \mathrm{assocInverseCoeff}(v)$. -/
theorem eq_assocForwardCoeff_iff {u v : ℕ → R} :
    v = assocForwardCoeff u ↔ u = assocInverseCoeff v := by
  constructor
  · rintro rfl
    exact (assocInverseCoeff_assocForwardCoeff u).symm
  · rintro rfl
    exact (assocForwardCoeff_assocInverseCoeff v).symm

/-- Symmetric form of `PowerSeries.eq_assocForwardCoeff_iff`:
$\mathrm{assocForwardCoeff}(u) = v \iff u = \mathrm{assocInverseCoeff}(v)$. -/
theorem assocForwardCoeff_eq_iff {u v : ℕ → R} :
    assocForwardCoeff u = v ↔ u = assocInverseCoeff v := by
  rw [eq_comm, eq_assocForwardCoeff_iff]

end Transforms

section LinearEquiv

/-- Bundled $R$-linear equivalence on $\mathbb{N} \to R$ induced by Haddad's forward and inverse
associated-series coefficient transforms. -/
def assocCoeffLinearEquiv (R : Type*) [CommRing R] : (ℕ → R) ≃ₗ[R] (ℕ → R) where
  toFun := assocForwardCoeff
  map_add' := assocForwardCoeff_add
  map_smul' := assocForwardCoeff_smul
  invFun := assocInverseCoeff
  left_inv := assocInverseCoeff_assocForwardCoeff
  right_inv := assocForwardCoeff_assocInverseCoeff

/-- Applying `PowerSeries.assocCoeffLinearEquiv R` evaluates `PowerSeries.assocForwardCoeff`. -/
@[simp, grind =]
theorem assocCoeffLinearEquiv_apply (R : Type*) [CommRing R] (u : ℕ → R) :
    assocCoeffLinearEquiv R u = assocForwardCoeff u := by
  rfl

/-- Applying `(PowerSeries.assocCoeffLinearEquiv R).symm` evaluates
`PowerSeries.assocInverseCoeff`. -/
@[simp, grind =]
theorem assocCoeffLinearEquiv_symm_apply (R : Type*) [CommRing R] (v : ℕ → R) :
    (assocCoeffLinearEquiv R).symm v = assocInverseCoeff v := by
  rfl

end LinearEquiv

end PowerSeries

/-! ### Leibniz derivative formula for $t^n e^{-nt} / n!$ at $t = 0$ -/

namespace Real

/-- **Leibniz derivative formula for the associated-series basis functions**: for all
$k, n \in \mathbb{N}$, the $k$-th derivative of $t \mapsto t^n e^{-nt} / n!$ at $t = 0$ vanishes
when $k < n$ and equals $\binom{k}{n} (-n)^{k-n}$ when $n \le k$. -/
theorem iteratedDeriv_pow_mul_exp_neg_div_factorial_zero (k n : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ n * Real.exp (-(n : ℝ) * t) / (n.factorial : ℝ)) 0 =
      if k < n then 0 else (k.choose n : ℝ) * (-(n : ℝ)) ^ (k - n) := by
  have hdiv :
      (fun t : ℝ ↦ t ^ n * Real.exp (-(n : ℝ) * t) / (n.factorial : ℝ)) =
        fun t : ℝ ↦ (t ^ n * Real.exp (-(n : ℝ) * t)) / (n.factorial : ℝ) :=
    rfl
  rw [hdiv, iteratedDeriv_div_const]
  have hf : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ n) 0 := (contDiff_id.pow n).contDiffAt
  have hg : ContDiffAt ℝ k (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t)) 0 :=
    ((contDiff_const.mul contDiff_id).exp).contDiffAt
  rw [iteratedDeriv_fun_mul hf hg]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t ^ n) 0 *
          iteratedDeriv (k - i) (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t)) 0 =
        if i = n then (k.choose n : ℝ) * (n.factorial : ℝ) * (-(n : ℝ)) ^ (k - n) else 0 := by
    intro i _
    rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_exp_const_mul]
    simp only [mul_zero, Real.exp_zero, mul_one]
    split_ifs with hin
    · subst hin
      ring
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, ite_eq_right (by simp; omega), zero_div]
  · rw [ite_eq_right hkn, ite_eq_left (Finset.mem_range.mpr (by omega))]
    calc
      (k.choose n : ℝ) * (n.factorial : ℝ) * (-(n : ℝ)) ^ (k - n) / (n.factorial : ℝ)
          = (k.choose n : ℝ) * (-(n : ℝ)) ^ (k - n) * ((n.factorial : ℝ) / (n.factorial : ℝ)) := by
            ring
      _ = (k.choose n : ℝ) * (-(n : ℝ)) ^ (k - n) := by rw [div_self hfac_ne, mul_one]

/-- Finite Taylor-coefficient extraction: for any $u : \mathbb{N} \to \mathbb{R}$ and $k \le N$,
the $k$-th derivative at $0$ of $\sum_{n=0}^{N} u_n t^n e^{-nt} / n!$ equals
`PowerSeries.assocForwardCoeff u k`. -/
theorem iteratedDeriv_sum_pow_mul_exp_neg_div_factorial_zero (u : ℕ → ℝ) {k N : ℕ} (hkN : k ≤ N) :
    iteratedDeriv k
        (fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
          u n * (t ^ n * Real.exp (-(n : ℝ) * t) / (n.factorial : ℝ))) 0 =
      PowerSeries.assocForwardCoeff u k := by
  have hsmooth : ∀ n ∈ Finset.range (N + 1),
      ContDiffAt ℝ k (fun t : ℝ ↦
        u n * (t ^ n * Real.exp (-(n : ℝ) * t) / (n.factorial : ℝ))) 0 := by
    intro n _
    exact (contDiff_const.mul (((contDiff_id.pow n).mul
      ((contDiff_const.mul contDiff_id).exp)).div_const _)).contDiffAt
  rw [iteratedDeriv_fun_sum hsmooth]
  have hsplit : Finset.range (N + 1) =
      Finset.range (k + 1) ∪ Finset.Ico (k + 1) (N + 1) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_range, Finset.mem_Ico] at hn₁ hn₂
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ n ∈ Finset.Ico (k + 1) (N + 1),
      iteratedDeriv k (fun t : ℝ ↦
        u n * (t ^ n * Real.exp (-(n : ℝ) * t) / (n.factorial : ℝ))) 0 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hkn : k < n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_exp_neg_div_factorial_zero,
      ite_eq_left hkn, mul_zero]
  rw [htail, add_zero, PowerSeries.assocForwardCoeff_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : ¬ k < n := by
    have := Finset.mem_range.mp hn
    omega
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_exp_neg_div_factorial_zero,
    ite_eq_right hnk]
  ring

end Real

/-! ### 3. Prototype examples and analytic composition -/

namespace PowerSeries

section Prototypes

/-- **Kolberg's shifted-power binomial identity** (division-free over any commutative ring $R$):
for every $n \ge 1$ and $y \in R$,
$$\sum_{h=1}^{n} \binom{n-1}{h-1} n^{n-h} y^{h-1} = (y + n)^{n-1}.$$ -/
theorem sum_choose_sub_one_mul_pow_eq_add_pow {R : Type*} [CommRing R] (y : R) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ h ∈ Finset.Icc 1 n,
      ((n - 1).choose (h - 1) : R) * (n : R) ^ (n - h) * y ^ (h - 1) =
      (y + n) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmap : Finset.Icc 1 (m + 1) =
      (Finset.range (m + 1)).map ⟨fun j ↦ j + 1, add_left_injective 1⟩ := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hh
      exact ⟨h - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hmap, Finset.sum_map, Nat.add_sub_cancel, add_pow y ((m + 1 : ℕ) : R) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  ring

/-- **Prototype 1 (inverse direction)**: over any field $K$, the inverse associated-series
transform maps $v_n = y^{n-1}$ to $u_n = (y + n)^{n-1}$ for all $y \in K$. -/
theorem assocInverseCoeff_zpow_sub_one {K : Type*} [Field K] (y : K) :
    assocInverseCoeff (fun n : ℕ ↦ y ^ ((n : ℤ) - 1)) =
      fun n : ℕ ↦ (y + n) ^ ((n : ℤ) - 1) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [assocInverseCoeff_succ]
    have hterm : ∀ h ∈ Finset.Icc 1 (m + 1),
        (m.choose (h - 1) : K) * ((m + 1 : ℕ) : K) ^ (m + 1 - h) * y ^ ((h : ℤ) - 1) =
          (m.choose (h - 1) : K) * ((m + 1 : ℕ) : K) ^ (m + 1 - h) * y ^ (h - 1) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hz : (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]
    rw [Finset.sum_congr rfl hterm]
    have hsum := sum_choose_sub_one_mul_pow_eq_add_pow (R := K) y (n := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hsum
    have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsum, hm, zpow_natCast]

/-- **Prototype 1 (forward direction)**: over any field $K$, the forward associated-series
transform maps $u_n = (y + n)^{n-1}$ to $v_n = y^{n-1}$ for all $y \in K$. -/
theorem assocForwardCoeff_add_nat_zpow_sub_one {K : Type*} [Field K] (y : K) :
    assocForwardCoeff (fun n : ℕ ↦ (y + n) ^ ((n : ℤ) - 1)) =
      fun n : ℕ ↦ y ^ ((n : ℤ) - 1) := by
  rw [← assocInverseCoeff_zpow_sub_one y, assocForwardCoeff_assocInverseCoeff]

/-- **Prototype 2 — Opus 2 tree coefficients (inverse direction)**: over any commutative ring $R$,
`assocInverseCoeff (Pi.single 1 1)` yields the Cayley tree coefficient sequence
$u_0 = 0$, $u_n = n^{n-1}$ ($n \ge 1$). -/
theorem assocInverseCoeff_single_one {R : Type*} [CommRing R] :
    assocInverseCoeff (Pi.single 1 (1 : R)) =
      fun n : ℕ ↦ if n = 0 then 0 else (n : R) ^ (n - 1) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [assocInverseCoeff_succ, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro h _ hh1
      simp [Pi.single_eq_of_ne hh1]
    · intro h1
      exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- **Prototype 2 — Opus 2 tree coefficients (forward direction)**: over any commutative ring $R$,
the forward associated-series transform maps $u_0 = 0$, $u_n = n^{n-1}$ ($n \ge 1$) to
`Pi.single 1 1`. -/
theorem assocForwardCoeff_ite_pow_sub_one {R : Type*} [CommRing R] :
    assocForwardCoeff (fun n : ℕ ↦ if n = 0 then 0 else (n : R) ^ (n - 1)) =
      Pi.single 1 (1 : R) := by
  rw [← assocInverseCoeff_single_one, assocForwardCoeff_assocInverseCoeff]

/-- **Prototype 3 — Kolbergisation coefficients (inverse direction)**: over any commutative ring
$R$, `assocInverseCoeff (Pi.single 2 1)` yields Haddad's Kolbergisation sequence
$u_0 = u_1 = 0$, $u_n = (n - 1) n^{n-2}$ ($n \ge 2$). -/
theorem assocInverseCoeff_single_two {R : Type*} [CommRing R] :
    assocInverseCoeff (Pi.single 2 (1 : R)) =
      fun n : ℕ ↦ if n ≤ 1 then 0 else ((n : R) - 1) * (n : R) ^ (n - 2) := by
  ext n
  match n with
  | 0 => simp
  | 1 =>
    simp [assocInverseCoeff_succ]
  | m + 2 =>
    have hnotle : ¬ m + 2 ≤ 1 := by omega
    rw [assocInverseCoeff_succ (Pi.single 2 (1 : R)) (m + 1), ite_eq_right hnotle]
    rw [Finset.sum_eq_single 2]
    · simp only [Nat.add_sub_cancel, Pi.single_eq_same, mul_one]
      rw [Nat.choose_one_right]
      push_cast
      ring
    · intro h _ hh2
      simp [Pi.single_eq_of_ne hh2]
    · intro h2
      exact False.elim (h2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- **Prototype 3 — Kolbergisation coefficients (forward direction)**: over any commutative ring
$R$, the forward associated-series transform maps $u_0 = u_1 = 0$,
$u_n = (n - 1) n^{n-2}$ ($n \ge 2$) to `Pi.single 2 1`. -/
theorem assocForwardCoeff_ite_sub_one_mul_pow_sub_two {R : Type*} [CommRing R] :
    assocForwardCoeff (fun n : ℕ ↦ if n ≤ 1 then 0 else ((n : R) - 1) * (n : R) ^ (n - 2)) =
      Pi.single 2 (1 : R) := by
  rw [← assocInverseCoeff_single_two, assocForwardCoeff_assocInverseCoeff]

end Prototypes

end PowerSeries

/-! ### Analytic exponential generating series and composition $G(t) = H(t e^{-t})$ -/

section AnalyticComposition

/-- Exponential generating series of Kolberg's prototype coefficients over $\mathbb{C}$: for
$y \ne 0$ and all $t \in \mathbb{C}$,
$\sum_{n=0}^{\infty} y^{n-1} t^n / n! = e^{yt} / y$. -/
theorem Complex.hasSum_zpow_sub_one_mul_pow_div_factorial {y : ℂ} (t : ℂ) (hy : y ≠ 0) :
    HasSum (fun n : ℕ ↦ y ^ ((n : ℤ) - 1) * t ^ n / (n.factorial : ℂ))
      (Complex.exp (y * t) / y) := by
  have hexp : HasSum (fun n : ℕ ↦ (y * t) ^ n / (n.factorial : ℂ)) (Complex.exp (y * t)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (y * t)
  have hmul := hexp.mul_right y⁻¹
  rw [← div_eq_mul_inv] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [zpow_sub₀ hy, zpow_natCast, zpow_one, mul_pow]
  ring

/-- Exponential generating series of Kolberg's prototype coefficients over $\mathbb{R}$: for
$y \ne 0$ and all $t \in \mathbb{R}$,
$\sum_{n=0}^{\infty} y^{n-1} t^n / n! = e^{yt} / y$. -/
theorem Real.hasSum_zpow_sub_one_mul_pow_div_factorial {y : ℝ} (t : ℝ) (hy : y ≠ 0) :
    HasSum (fun n : ℕ ↦ y ^ ((n : ℤ) - 1) * t ^ n / (n.factorial : ℝ))
      (Real.exp (y * t) / y) := by
  have hexp : HasSum (fun n : ℕ ↦ (y * t) ^ n / (n.factorial : ℝ)) (Real.exp (y * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (y * t)
  have hmul := hexp.mul_right y⁻¹
  rw [← div_eq_mul_inv] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [zpow_sub₀ hy, zpow_natCast, zpow_one, mul_pow]
  ring

/-- **Complex associated-series composition theorem (Fubini domain)**: if
$\sum_{n=0}^{\infty} \|u_n\| (\|t\| e^{\|t\|})^n / n! < \infty$, then both the substituted series
$\sum_{n=0}^{\infty} u_n (t e^{-t})^n / n!$ and the associated Taylor series
$\sum_{k=0}^{\infty} v_k t^k / k!$ converge and have the same sum. -/
theorem Complex.hasSum_assocForwardCoeff_of_summable_mul_exp {u : ℕ → ℂ} {t : ℂ}
    (hu : Summable (fun n : ℕ ↦ ‖u n‖ * (‖t‖ * Real.exp ‖t‖) ^ n / n.factorial)) :
    Summable (fun n : ℕ ↦ u n * (t * Complex.exp (-t)) ^ n / n.factorial) ∧
      HasSum (fun k : ℕ ↦ PowerSeries.assocForwardCoeff u k * t ^ k / k.factorial)
        (∑' n : ℕ, u n * (t * Complex.exp (-t)) ^ n / n.factorial) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    (u p.1 * t ^ p.1 / (p.1.factorial : ℂ)) *
      ((-(p.1 : ℂ) * t) ^ p.2 / (p.2.factorial : ℂ))
  have hF_norm_row : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ ‖F (n, m)‖)
        (‖u n‖ * (‖t‖ * Real.exp ‖t‖) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hexp : HasSum (fun m : ℕ ↦ ((n : ℝ) * ‖t‖) ^ m / (m.factorial : ℝ))
        (Real.exp ((n : ℝ) * ‖t‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) * ‖t‖)
    have hmul := hexp.mul_left (‖u n‖ * ‖t‖ ^ n / (n.factorial : ℝ))
    have hrhs : (‖u n‖ * ‖t‖ ^ n / (n.factorial : ℝ)) * Real.exp ((n : ℝ) * ‖t‖) =
        ‖u n‖ * (‖t‖ * Real.exp ‖t‖) ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_nat_mul, mul_pow]
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    simp only [F, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  have hF_summable_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun p ↦ norm_nonneg (F p))]
    refine ⟨fun n ↦ (hF_norm_row n).summable, ?_⟩
    simpa only [(hF_norm_row _).tsum_eq] using hu
  have hF_summable : Summable F := hF_summable_norm.of_norm
  have hrow : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ F (n, m))
        (u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ)) := by
    intro n
    have hexp : HasSum (fun m : ℕ ↦ (-(n : ℂ) * t) ^ m / (m.factorial : ℂ))
        (Complex.exp (-(n : ℂ) * t)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-(n : ℂ) * t)
    have hmul := hexp.mul_left (u n * t ^ n / (n.factorial : ℂ))
    have hrhs : (u n * t ^ n / (n.factorial : ℂ)) * Complex.exp (-(n : ℂ) * t) =
        u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ) := by
      rw [mul_pow, ← Complex.exp_nat_mul, mul_neg, neg_mul]
      ring
    rw [hrhs] at hmul
    exact hmul
  have hH_hasSum : HasSum (fun n : ℕ ↦ u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ))
      (∑' p : ℕ × ℕ, F p) :=
    hF_summable.hasSum.prod_fiberwise hrow
  refine ⟨hH_hasSum.summable, ?_⟩
  rw [hH_hasSum.tsum_eq]
  let e : (Σ k : ℕ, Finset.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : HasSum (F ∘ e) (∑' p : ℕ × ℕ, F p) := e.hasSum_iff.mpr hF_summable.hasSum
  have hanti : HasSum (fun k : ℕ ↦ ∑ nm ∈ Finset.antidiagonal k, F nm) (∑' p : ℕ × ℕ, F p) := by
    refine hsigma.sigma fun k ↦ ?_
    have hfin := hasSum_fintype (fun x : Finset.antidiagonal k ↦ F (x : ℕ × ℕ))
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal k) F] at hfin
    exact hfin
  refine hanti.congr_fun fun k ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n m ↦ F (n, m)) k,
    PowerSeries.assocForwardCoeff_eq_sum_range, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← div_eq_mul_inv]
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hfac_nat : k.choose n * n.factorial * (k - n).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hnk
  have hfac : (k.choose n : ℂ) * (n.factorial : ℂ) * ((k - n).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast hfac_nat
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkn_ne : ((k - n).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - n))
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  dsimp only [F]
  rw [mul_pow (-(n : ℂ)) t (k - n)]
  have hpow : t ^ n * t ^ (k - n) = t ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hnk]
  rw [div_mul_div_comm, div_eq_div_iff hk_ne (mul_ne_zero hn_ne hkn_ne)]
  calc
    (k.choose n : ℂ) * (-(n : ℂ)) ^ (k - n) * u n * t ^ k *
        ((n.factorial : ℂ) * ((k - n).factorial : ℂ))
        = u n * (-(n : ℂ)) ^ (k - n) * (t ^ n * t ^ (k - n)) *
            ((k.choose n : ℂ) * (n.factorial : ℂ) * ((k - n).factorial : ℂ)) := by
          rw [hpow]; ring
    _ = u n * t ^ n * ((-(n : ℂ)) ^ (k - n) * t ^ (k - n)) * (k.factorial : ℂ) := by
          rw [hfac]; ring

/-- **Real associated-series composition theorem (Fubini domain)**: if
$\sum_{n=0}^{\infty} |u_n| (|t| e^{|t|})^n / n! < \infty$, then both the substituted series
$\sum_{n=0}^{\infty} u_n (t e^{-t})^n / n!$ and the associated Taylor series
$\sum_{k=0}^{\infty} v_k t^k / k!$ converge in $\mathbb{R}$ and have the same sum. -/
theorem Real.hasSum_assocForwardCoeff_of_summable_mul_exp {u : ℕ → ℝ} {t : ℝ}
    (hu : Summable (fun n : ℕ ↦ |u n| * (|t| * Real.exp |t|) ^ n / n.factorial)) :
    Summable (fun n : ℕ ↦ u n * (t * Real.exp (-t)) ^ n / n.factorial) ∧
      HasSum (fun k : ℕ ↦ PowerSeries.assocForwardCoeff u k * t ^ k / k.factorial)
        (∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / n.factorial) := by
  let uC : ℕ → ℂ := fun n ↦ (u n : ℂ)
  have huC : Summable (fun n : ℕ ↦ ‖uC n‖ * (‖(t : ℂ)‖ * Real.exp ‖(t : ℂ)‖) ^ n /
      n.factorial) := by
    simpa only [uC, Complex.norm_real, Real.norm_eq_abs] using hu
  obtain ⟨hsumC, hhasC⟩ := Complex.hasSum_assocForwardCoeff_of_summable_mul_exp huC
  have hcastH : (fun n : ℕ ↦ ((u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) =
      fun n : ℕ ↦ uC n * ((t : ℂ) * Complex.exp (-(t : ℂ))) ^ n / (n.factorial : ℂ) := by
    ext n
    simp [uC, Complex.ofReal_exp]
  have hcastG : (fun k : ℕ ↦
      ((PowerSeries.assocForwardCoeff u k * t ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) =
      fun k : ℕ ↦ PowerSeries.assocForwardCoeff uC k * (t : ℂ) ^ k / (k.factorial : ℂ) := by
    ext k
    have hmap : ((PowerSeries.assocForwardCoeff u k : ℝ) : ℂ) =
        PowerSeries.assocForwardCoeff uC k :=
      PowerSeries.map_assocForwardCoeff Complex.ofRealHom u k
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] using congrArg (fun z : ℂ ↦ z * (t : ℂ) ^ k / (k.factorial : ℂ)) hmap
  have hsumR : Summable (fun n : ℕ ↦ u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ)) := by
    rw [← Complex.summable_ofReal, hcastH]
    exact hsumC
  refine ⟨hsumR, ?_⟩
  have htsum : (((∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) =
      ∑' n : ℕ, uC n * ((t : ℂ) * Complex.exp (-(t : ℂ))) ^ n / (n.factorial : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (congrFun hcastH)
  rw [← Complex.hasSum_ofReal, hcastG, htsum]
  exact hhasC

/-- For every $t \in [0, 1)$, $0 \le t e^{-t} < e^{-1}$. -/
theorem Real.mul_exp_neg_lt_exp_neg_one {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    t * Real.exp (-t) < (Real.exp 1)⁻¹ := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp [Real.exp_pos]
  · have hlt : t < Real.exp (t - 1) := by
      have h1 := Real.add_one_lt_exp (by linarith : t - 1 ≠ 0)
      linarith
    calc
      t * Real.exp (-t) < Real.exp (t - 1) * Real.exp (-t) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos (-t))
      _ = Real.exp ((t - 1) + (-t)) := (Real.exp_add (t - 1) (-t)).symm
      _ = Real.exp (-1) := by ring_nf
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

private lemma analyticOnNhd_tsum_pow_div_factorial {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n / n.factorial)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℂ))
      (Metric.ball 0 R) := by
  let c : ℕ → ℂ := fun n ↦ a n / (n.factorial : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let R_nn : NNReal := ⟨R, hR.le⟩
  have hrad : (R_nn : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hr)
    refine p.le_radius_of_summable ?_
    have hsum := ha (r : ℝ) r.coe_nonneg hrR
    refine hsum.congr fun n ↦ ?_
    simp only [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast]
    ring
  have hsub : Metric.ball (0 : ℂ) R ⊆ Metric.eball (0 : ℂ) p.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hznn : ‖z‖₊ < R_nn := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hznn).trans_le hrad
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball 0 R) := p.analyticOnNhd.mono hsub
  have heq : p.sum = fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n / (n.factorial : ℂ) := by
    ext z
    change FormalMultilinearSeries.ofScalarsSum c z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  rwa [heq] at han

/-- **Complex associated-series analytic continuation across $[0, 1)$**: if
$H(x) = \sum_{n=0}^{\infty} u_n x^n / n!$ converges absolutely on the open disk of radius $e^{-1}$
and its associated series $G(z) = \sum_{k=0}^{\infty} v_k z^k / k!$ converges absolutely on the
open unit disk, then $G(t) = H(t e^{-t})$ holds for every $t \in [0, 1)$. -/
theorem Complex.tsum_assocForwardCoeff_eq_of_ball {u : ℕ → ℂ} {t : ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ ‖u n‖ * r ^ n / n.factorial))
    (hv : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ ‖PowerSeries.assocForwardCoeff u k‖ * r ^ k / k.factorial))
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (∑' k : ℕ, PowerSeries.assocForwardCoeff u k * (t : ℂ) ^ k / (k.factorial : ℂ)) =
      ∑' n : ℕ, u n * ((t : ℂ) * Complex.exp (-t)) ^ n / (n.factorial : ℂ) := by
  let H : ℂ → ℂ := fun w ↦ ∑' n : ℕ, u n * w ^ n / (n.factorial : ℂ)
  let G : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, PowerSeries.assocForwardCoeff u k * z ^ k / (k.factorial : ℂ)
  have hexp_inv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp 1)⁻¹) :=
    analyticOnNhd_tsum_pow_div_factorial hexp_inv_pos hu
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    analyticOnNhd_tsum_pow_div_factorial zero_lt_one hv
  have hcont : ContinuousAt (fun x : ℝ ↦ |x| * Real.exp |x|) 0 := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 0, |x| * Real.exp |x| < (Real.exp 1)⁻¹ := by
    have h0 : |(0 : ℝ)| * Real.exp |(0 : ℝ)| < (Real.exp 1)⁻¹ := by simp [hexp_inv_pos]
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let I : Set ℝ := Set.Ioo (-δ) 1
  have hG_real : AnalyticOnNhd ℝ (fun x : ℝ ↦ G (x : ℂ)) I := by
    intro x hx
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], hx.2⟩
    exact ((hG_an (x : ℂ) hx_ball).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt x)
  let φ : ℂ → ℂ := fun z ↦ z * Complex.exp (-z)
  have hφ_an : ∀ z : ℂ, AnalyticAt ℂ φ z := fun z ↦
    analyticAt_id.mul (analyticAt_id.neg.cexp')
  have hH_real : AnalyticOnNhd ℝ (fun x : ℝ ↦ H ((x : ℂ) * Complex.exp (-(x : ℂ)))) I := by
    intro x hx
    have hmap_ball : φ (x : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp 1)⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖φ (x : ℂ)‖ = |x| * Real.exp (-x) := by
        dsimp only [φ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos (-x))]
      rw [hnorm]
      by_cases hx0 : 0 ≤ x
      · rw [abs_of_nonneg hx0]
        exact Real.mul_exp_neg_lt_exp_neg_one hx0 hx.2
      · push Not at hx0
        have habs_lt : |x| < δ₀ := by
          rw [abs_of_neg hx0]
          have : -x < δ := by linarith [hx.1]
          exact this.trans_le (min_le_left _ _)
        have h1 := hδ₀ (y := x) (by simpa [Real.dist_eq] using habs_lt)
        rw [abs_of_neg hx0] at h1 ⊢
        exact h1
    have hcompC : AnalyticAt ℂ (H ∘ φ) (x : ℂ) :=
      (hH_an (φ (x : ℂ)) hmap_ball).comp (hφ_an (x : ℂ))
    exact (hcompC.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
  have hev_eq : (fun x : ℝ ↦ G (x : ℂ)) =ᶠ[𝓝 0]
      (fun x : ℝ ↦ H ((x : ℂ) * Complex.exp (-(x : ℂ)))) := by
    filter_upwards [hev] with x hx
    have hnorm_x : ‖(x : ℂ)‖ * Real.exp ‖(x : ℂ)‖ = |x| * Real.exp |x| := by
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ ‖(x : ℂ)‖ * Real.exp ‖(x : ℂ)‖ :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hlt : ‖(x : ℂ)‖ * Real.exp ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := hnorm_x ▸ hx
    exact (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp
      (hu _ hnonneg hlt)).2.tsum_eq
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, zero_lt_one⟩
  have htI : t ∈ I := ⟨by linarith, ht₁⟩
  exact hG_real.eqOn_of_preconnected_of_eventuallyEq hH_real isPreconnected_Ioo h0I hev_eq htI

/-- **Real associated-series analytic continuation across $[0, 1)$**: if
$H(x) = \sum_{n=0}^{\infty} u_n x^n / n!$ converges absolutely for $|x| < e^{-1}$ and
$G(t) = \sum_{k=0}^{\infty} v_k t^k / k!$ converges absolutely for $|t| < 1$, then
$G(t) = H(t e^{-t})$ holds for every $t \in [0, 1)$. -/
theorem Real.tsum_assocForwardCoeff_eq_of_ball {u : ℕ → ℝ} {t : ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ |u n| * r ^ n / n.factorial))
    (hv : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ |PowerSeries.assocForwardCoeff u k| * r ^ k / k.factorial))
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (∑' k : ℕ, PowerSeries.assocForwardCoeff u k * t ^ k / (k.factorial : ℝ)) =
      ∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ) := by
  let uC : ℕ → ℂ := fun n ↦ (u n : ℂ)
  have huC : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ ‖uC n‖ * r ^ n / n.factorial) := by
    intro r hr0 hr1
    simpa only [uC, Complex.norm_real, Real.norm_eq_abs] using hu r hr0 hr1
  have hvC : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ ‖PowerSeries.assocForwardCoeff uC k‖ * r ^ k / k.factorial) := by
    intro r hr0 hr1
    refine (hv r hr0 hr1).congr fun k ↦ ?_
    have hmap : ((PowerSeries.assocForwardCoeff u k : ℝ) : ℂ) =
        PowerSeries.assocForwardCoeff uC k :=
      PowerSeries.map_assocForwardCoeff Complex.ofRealHom u k
    have hnorm : ‖PowerSeries.assocForwardCoeff uC k‖ = |PowerSeries.assocForwardCoeff u k| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        congrArg (Norm.norm : ℂ → ℝ) hmap.symm
    rw [hnorm]
  have heqC := Complex.tsum_assocForwardCoeff_eq_of_ball huC hvC ht₀ ht₁
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hlhs : (fun k : ℕ ↦
      ((PowerSeries.assocForwardCoeff u k * t ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) =
      fun k : ℕ ↦ PowerSeries.assocForwardCoeff uC k * (t : ℂ) ^ k / (k.factorial : ℂ) := by
    ext k
    have hmap : ((PowerSeries.assocForwardCoeff u k : ℝ) : ℂ) =
        PowerSeries.assocForwardCoeff uC k :=
      PowerSeries.map_assocForwardCoeff Complex.ofRealHom u k
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] using congrArg (fun z : ℂ ↦ z * (t : ℂ) ^ k / (k.factorial : ℂ)) hmap
  have hrhs : (fun n : ℕ ↦ ((u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) =
      fun n : ℕ ↦ uC n * ((t : ℂ) * Complex.exp (-(t : ℂ))) ^ n / (n.factorial : ℂ) := by
    ext n
    simp [uC, Complex.ofReal_exp]
  simpa only [hlhs, hrhs] using heqC

/-- **Two-sided complex associated-series identity** for all $t \in (-1, 1)$ satisfying
$|t e^{-t}| < e^{-1}$ (covering both negative and nonnegative $x = t e^{-t} \in (-e^{-1}, e^{-1})$
in Kolberg's change of variable). -/
theorem Complex.tsum_assocForwardCoeff_eq_of_abs_mul_exp_neg_lt {u : ℕ → ℂ} {t : ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ ‖u n‖ * r ^ n / n.factorial))
    (hv : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ ‖PowerSeries.assocForwardCoeff u k‖ * r ^ k / k.factorial))
    (ht₁ : |t| < 1) (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    (∑' k : ℕ, PowerSeries.assocForwardCoeff u k * (t : ℂ) ^ k / (k.factorial : ℂ)) =
      ∑' n : ℕ, u n * ((t : ℂ) * Complex.exp (-t)) ^ n / (n.factorial : ℂ) := by
  by_cases ht0 : 0 ≤ t
  · exact Complex.tsum_assocForwardCoeff_eq_of_ball hu hv ht0 (abs_lt.mp ht₁).2
  · push Not at ht0
    have hnorm : ‖(t : ℂ)‖ * Real.exp ‖(t : ℂ)‖ = |t * Real.exp (-t)| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_neg ht0,
        abs_of_pos (Real.exp_pos (-t))]
    have hsum := hu (‖(t : ℂ)‖ * Real.exp ‖(t : ℂ)‖)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hnorm ▸ htx)
    exact (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp hsum).2.tsum_eq

/-- **Two-sided real associated-series identity** for all $t \in (-1, 1)$ satisfying
$|t e^{-t}| < e^{-1}$. -/
theorem Real.tsum_assocForwardCoeff_eq_of_abs_mul_exp_neg_lt {u : ℕ → ℝ} {t : ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ |u n| * r ^ n / n.factorial))
    (hv : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k : ℕ ↦ |PowerSeries.assocForwardCoeff u k| * r ^ k / k.factorial))
    (ht₁ : |t| < 1) (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    (∑' k : ℕ, PowerSeries.assocForwardCoeff u k * t ^ k / (k.factorial : ℝ)) =
      ∑' n : ℕ, u n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ) := by
  by_cases ht0 : 0 ≤ t
  · exact Real.tsum_assocForwardCoeff_eq_of_ball hu hv ht0 (abs_lt.mp ht₁).2
  · push Not at ht0
    have hnorm : |t| * Real.exp |t| = |t * Real.exp (-t)| := by
      rw [abs_mul, abs_of_neg ht0, abs_of_pos (Real.exp_pos (-t))]
    have hsum := hu (|t| * Real.exp |t|)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hnorm ▸ htx)
    exact (Real.hasSum_assocForwardCoeff_of_summable_mul_exp hsum).2.tsum_eq

end AnalyticComposition

end Papers.arxiv_2103_13307
