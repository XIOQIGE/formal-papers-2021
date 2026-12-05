module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, "Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications", arXiv:2101.10686 (v8), https://arxiv.org/abs/2101.10686v8,
DOI: 10.2298/AADM210401017G. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Stirling-Binomial Quantity $Q(m, k; \alpha)$ and Polynomial Coefficient Identifications

This module defines the core Stirling-binomial sum
$$Q(m, k; \alpha) = \sum_{\ell=0}^{k} \binom{m + \ell - 1}{m - 1}
  s(m + k - 1, m + \ell - 1) \left(\frac{m + k - \alpha}{2}\right)^\ell$$
introduced in Section 2 of Guo–Lim–Qi (`arXiv:2101.10686v8`) together with the shifted Pochhammer
polynomial families whose monomial coefficients are governed by $Q(m, k; 2)$ and $Q(m, k; 3)$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2101.10686»`:

- `stirlingQ`, `stirlingQ_def`: the quantity $Q(m, k; \alpha)$ over $\mathbb{R}$.
- `stirlingQ_succ_eq_sum_stirlingFirst`: shifted-index reformulation
  $Q(m + 1, k; \alpha) = \sum_{\ell=0}^k \binom{m + \ell}{m} s(m + k, m + \ell)
  \left(\frac{m + 1 + k - \alpha}{2}\right)^\ell$.
- `stirlingQ_zero_right`: $Q(m, 0; \alpha) = 1$ for $m \ge 1$.
- `stirlingQ_one_left`: $Q(1, k; \alpha) = \sum_{\ell=0}^{k} s(k, \ell)
  \left(\frac{1 + k - \alpha}{2}\right)^\ell = k! \binom{(1 + k - \alpha) / 2}{k}$.
- `stirlingQ_eq_coeff_descPochhammer_mul_X`: for $m \ge 1$ and $k \ge 0$,
  $Q(m, k; 2) = [X^m]\!\left(X \cdot \mathrm{descPochhammer}\!\left(X + \frac{m + k - 2}{2},\,
  m + k - 1\right)\right)$.
- `stirlingQ_three_eq_coeff_descPochhammer`: for $m \ge 0$ and $k \ge 0$,
  $Q(m + 1, k; 3) = [X^m]\!\left(\mathrm{descPochhammer}\!\left(X + \frac{m + k - 2}{2},\,
  m + k\right)\right)$.
- `arcsinhCoeffPoly`, `arcsinhCoeffPoly_succ_succ`, `coeff_arcsinhCoeffPoly`: the polynomial
  family $b_n(X)$ satisfying $b_0(X) = 1$, $b_1(X) = 2X$,
  $b_{n+2}(X) = (4X^2 - n^2) b_n(X)$, and $[X^m] b_{m+k}(X) = 2^{m+k} Q(m, k; 2)$ for $m \ge 1$.
- `arcsinhShiftPoly`, `arcsinhShiftPoly_def`, `arcsinhShiftPoly_succ_succ`,
  `coeff_arcsinhShiftPoly`: the polynomial family $c_n(X)$ satisfying $c_0(X) = 1$,
  $c_1(X) = 2X - 1$, $c_{n+2}(X) = ((2X - 1)^2 - (n + 1)^2) c_n(X)$, and
  $[X^m] c_{m+k}(X) = 2^{m+k} Q(m + 1, k; 3)$.
- `stirlingQ_one_two_mul_add_one`, `stirlingQ_succ_two_mul_sub_one`, `stirlingQ_odd_eq_zero`:
  odd-index vanishing $Q(1, 2k + 1; 2) = 0$ and $Q(m + 1, 2k - 1; 2) = 0$.
- `stirlingQ_one_three_odd`, `stirlingQ_one_three_even`: closed-form and vanishing identities
  $Q(1, 2k + 1; 3) = (2k + 1)! \binom{(2k - 1) / 2}{2k + 1}$ and $Q(1, 2k + 2; 3) = 0$.
- `stirlingQ_two_two_mul`: closed form $Q(2, 2k; 2) = (-1)^k (k!)^2$.
- `neg_one_pow_mul_stirlingQ_nonneg`: nonnegativity $(-1)^k Q(m, 2k; 2) \ge 0$ for $m \ge 1$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `main.tex` label `Q(m-k)-sum-dfn` (line 137): `stirlingQ`, `stirlingQ_def`.
- `main.tex` labels `arcsin-deriv-comb-id-cor`, `1st-stirling-2k+1`, `3rd-comb-id`
  (lines 322–337): `stirlingQ_one_two_mul_add_one`, `stirlingQ_succ_two_mul_sub_one`,
  `stirlingQ_odd_eq_zero`.
- `main.tex` labels `Comb-ID-Q(3)-One`, `Comb-ID-Q(3)-Two` (lines 607–613):
  `stirlingQ_one_three_odd`, `stirlingQ_one_three_even`.
- `main.tex` label `2n-stirling-n!square` (line 840): `stirlingQ_two_two_mul`.
- `main.tex` label `sum-(12.1)-Quaintance` (line 1126): `stirlingQ_succ_eq_sum_stirlingFirst`.
-/

public section

namespace Papers.arxiv_2101_10686

open Finset Polynomial Real
open scoped Nat

/-! ### Core definition of $Q(m, k; \alpha)$ -/

/-- The Stirling-binomial quantity
$$Q(m, k; \alpha) = \sum_{\ell=0}^{k} \binom{m + \ell - 1}{m - 1}
  s(m + k - 1, m + \ell - 1) \left(\frac{m + k - \alpha}{2}\right)^\ell$$
over $\mathbb{R}$, where $s(n, r)$ denotes the signed Stirling number of the first kind
`Nat.signedStirlingFirst n r`. -/
noncomputable def stirlingQ (m k : ℕ) (α : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1),
    (((m + l - 1).choose (m - 1) : ℕ) : ℝ) *
      (Nat.signedStirlingFirst (m + k - 1) (m + l - 1) : ℝ) *
      (((m + k : ℝ) - α) / 2) ^ l

/-- Definitional unfolding of `stirlingQ`. -/
theorem stirlingQ_def (m k : ℕ) (α : ℝ) :
    stirlingQ m k α =
      ∑ l ∈ Finset.range (k + 1),
        (((m + l - 1).choose (m - 1) : ℕ) : ℝ) *
          (Nat.signedStirlingFirst (m + k - 1) (m + l - 1) : ℝ) *
          (((m + k : ℝ) - α) / 2) ^ l := by
  rfl

/-- Shifted-index reformulation of `stirlingQ` as a finite sum over $0 \le \ell \le k$:
for all $m, k \in \mathbb{N}$ and $\alpha \in \mathbb{R}$,
$$Q(m + 1, k; \alpha)
  = \sum_{\ell = 0}^{k} \binom{m + \ell}{m} s(m + k, m + \ell)
      \left(\frac{m + 1 + k - \alpha}{2}\right)^\ell.$$ -/
theorem stirlingQ_succ_eq_sum_stirlingFirst (m k : ℕ) (α : ℝ) :
    stirlingQ (m + 1) k α =
      ∑ l ∈ Finset.range (k + 1),
        (((m + l).choose m : ℕ) : ℝ) *
          (Nat.signedStirlingFirst (m + k) (m + l) : ℝ) *
          (((m + 1 + k : ℝ) - α) / 2) ^ l := by
  rw [stirlingQ_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show m + 1 + l - 1 = m + l by omega, Nat.add_sub_cancel,
    show m + 1 + k - 1 = m + k by omega]
  push_cast
  ring

/-- At $k = 0$, $Q(m, 0; \alpha) = 1$ for every $m \in \mathbb{N}$ and $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem stirlingQ_zero_right (m : ℕ) (α : ℝ) :
    stirlingQ m 0 α = 1 := by
  rw [stirlingQ_def, Finset.sum_range_one]
  simp [Nat.choose_self]

/-- At $m = 1$, $Q(1, k; \alpha) = \sum_{\ell=0}^{k} s(k, \ell)
\left(\frac{1 + k - \alpha}{2}\right)^\ell = k! \binom{(1 + k - \alpha)/2}{k}$. -/
theorem stirlingQ_one_left (k : ℕ) (α : ℝ) :
    stirlingQ 1 k α = (k ! : ℝ) * Ring.choose (((1 + k : ℝ) - α) / 2) k := by
  rw [stirlingQ_def]
  have h1 :
      ∑ l ∈ Finset.range (k + 1),
          (((1 + l - 1).choose (1 - 1) : ℕ) : ℝ) *
            (Nat.signedStirlingFirst (1 + k - 1) (1 + l - 1) : ℝ) *
            ((((1 : ℕ) : ℝ) + (k : ℝ) - α) / 2) ^ l =
        ∑ l ∈ Finset.range (k + 1),
          (Nat.signedStirlingFirst k l : ℝ) * (((1 + k : ℝ) - α) / 2) ^ l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  rw [h1]
  have hdesc := congrArg (Polynomial.eval (((1 + k : ℝ) - α) / 2))
    (descPochhammer_eq_sum_C_signedStirlingFirst ℝ k)
  rw [Polynomial.eval_finsetSum] at hdesc
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hdesc
  rw [← hdesc]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose (((1 + k : ℝ) - α) / 2) k
  rw [nsmul_eq_mul] at hch
  rw [← hch]
  have hsmeval : ∀ (n : ℕ) (x : ℝ),
      Polynomial.eval x (descPochhammer ℝ n) = (descPochhammer ℤ n).smeval x := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, ih]
      simp
  exact hsmeval k (((1 + k : ℝ) - α) / 2)

/-! ### Shifted falling-Pochhammer coefficient characterizations -/

/-- General shifted falling-Pochhammer monomial expansion: for every $n \in \mathbb{N}$ and
$c \in \mathbb{R}$, the coefficient of $X^r$ in
$\mathrm{descPochhammer}(X + c, n)$ is
$\sum_{\ell = 0}^{n - r} \binom{r + \ell}{r} s(n, r + \ell) c^\ell$ whenever $r \le n$. -/
theorem coeff_descPochhammer_comp_X_add_C (n r : ℕ) (c : ℝ) (hr : r ≤ n) :
    ((descPochhammer ℝ n).comp (X + C c)).coeff r =
      ∑ l ∈ Finset.range (n - r + 1),
        (((r + l).choose r : ℕ) : ℝ) * (Nat.signedStirlingFirst n (r + l) : ℝ) * c ^ l := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst ℝ n, Polynomial.sum_comp,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((C (Nat.signedStirlingFirst n j : ℝ) * X ^ j).comp (X + C c)).coeff r =
        if r ≤ j then
          (Nat.signedStirlingFirst n j : ℝ) * ((j.choose r : ℕ) : ℝ) * c ^ (j - r)
        else 0 := fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ i ∈ Finset.range (j + 1),
        (X ^ i * C c ^ (j - i) * (j.choose i : ℝ[X])).coeff r =
          if i = r then c ^ (j - r) * ((j.choose r : ℕ) : ℝ) else 0 := fun i _ ↦ by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (X ^ i),
        Polynomial.coeff_C_mul_X_pow]
      by_cases h : i = r
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
    by_cases h : r ≤ j
    · have hmem : r ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
      simp only [hmem, ↓reduceIte, h]; ring
    · have hmem : r ∉ Finset.range (j + 1) := by rw [Finset.mem_range]; omega
      simp only [hmem, ↓reduceIte, h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j - r) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    omega
  · intro l hl
    rw [Finset.mem_range] at hl
    exact ⟨r + l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hadd : r + (j - r) = j := Nat.add_sub_of_le hj.2
    rw [hadd]
    ring

/-- Coefficient characterization of $Q(m, k; 2)$: for $m \ge 1$ and $k \ge 0$,
$$Q(m, k; 2) = [X^m]\!\left(X \cdot \mathrm{descPochhammer}\!\left(X + \frac{m + k - 2}{2},\,
  m + k - 1\right)\right).$$ -/
theorem stirlingQ_eq_coeff_descPochhammer_mul_X {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    stirlingQ m k 2 =
      (X * (descPochhammer ℝ (m + k - 1)).comp
        (X + C ((((m + k : ℝ) - 2) / 2)))).coeff m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Polynomial.coeff_X_mul]
  have hrle : r ≤ r + 1 + k - 1 := by omega
  rw [coeff_descPochhammer_comp_X_add_C (r + 1 + k - 1) r _ hrle, stirlingQ_def]
  have hsub : r + 1 + k - 1 - r = k := by omega
  rw [hsub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : r + 1 + l - 1 = r + l := by omega
  have h2 : r + 1 - 1 = r := by omega
  rw [h1, h2]

/-- Coefficient characterization of $Q(m + 1, k; 3)$: for all $m, k \in \mathbb{N}$,
$$Q(m + 1, k; 3) = [X^m]\!\left(\mathrm{descPochhammer}\!\left(X + \frac{m + k - 2}{2},\,
  m + k\right)\right).$$ -/
theorem stirlingQ_three_eq_coeff_descPochhammer (m k : ℕ) :
    stirlingQ (m + 1) k 3 =
      ((descPochhammer ℝ (m + k)).comp (X + C ((((m + k : ℝ) - 2) / 2)))).coeff m := by
  have hmle : m ≤ m + k := Nat.le_add_right m k
  rw [coeff_descPochhammer_comp_X_add_C (m + k) m _ hmle, stirlingQ_def]
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  rw [hsub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : m + 1 + l - 1 = m + l := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : m + 1 + k - 1 = m + k := by omega
  rw [h1, h2, h3]
  have hc : (((m + 1 + k : ℕ) : ℝ) - 3) / 2 = ((m + k : ℝ) - 2) / 2 := by
    push_cast; ring
  have hc' : ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) - 3) / 2 = ((m + k : ℝ) - 2) / 2 := by
    push_cast; ring
  rw [hc']

/-! ### The recursive polynomial families $b_n(X)$ and $c_n(X)$ -/

/-- The polynomial family $b_n(X) \in \mathbb{R}[X]$ defined by $b_0(X) = 1$ and, for $n \ge 1$,
$$b_n(X) = 2^n X \cdot \mathrm{descPochhammer}\!\left(X + \frac{n - 2}{2},\, n - 1\right).$$
It satisfies $b_0(X) = 1$, $b_1(X) = 2 X$, and the two-step recurrence
$b_{n+2}(X) = (4 X^2 - n^2) b_n(X)$, and gives the Taylor coefficients of
$e^{2 X \mathrm{arcsinh} t}$. -/
noncomputable def arcsinhCoeffPoly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    C ((2 : ℝ) ^ (n + 1)) * X *
      (descPochhammer ℝ n).comp (X + C ((((n + 1 : ℕ) : ℝ) - 2) / 2))

/-- Definitional characterization of `arcsinhCoeffPoly` at $n = 0$. -/
@[simp, grind =]
theorem arcsinhCoeffPoly_zero : arcsinhCoeffPoly 0 = 1 := by rfl

/-- Explicit formula for `arcsinhCoeffPoly` at $n + 1$. -/
theorem arcsinhCoeffPoly_succ (n : ℕ) :
    arcsinhCoeffPoly (n + 1) =
      C ((2 : ℝ) ^ (n + 1)) * X *
        (descPochhammer ℝ n).comp (X + C ((((n + 1 : ℕ) : ℝ) - 2) / 2)) := by
  rfl

/-- Base value $b_1(X) = 2 X$. -/
@[simp, grind =]
theorem arcsinhCoeffPoly_one : arcsinhCoeffPoly 1 = C 2 * X := by
  simp [arcsinhCoeffPoly_succ]

/-- Base value $b_2(X) = 4 X^2$. -/
@[simp, grind =]
theorem arcsinhCoeffPoly_two : arcsinhCoeffPoly 2 = C 4 * X ^ 2 := by
  rw [arcsinhCoeffPoly_succ]
  have h0 : ((((1 + 1 : ℕ) : ℝ) - 2) / 2) = 0 := by norm_num
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [descPochhammer_one, Polynomial.X_comp, h0, map_zero, add_zero, h4, mul_assoc, ← sq]

/-- Product-of-linear-factors formula for `descPochhammer ℝ n` composed with $X + C c$. -/
private lemma descPochhammer_comp_X_add_C_eq_prod (n : ℕ) (c : ℝ) :
    (descPochhammer ℝ n).comp (X + C c) =
      ∏ j ∈ Finset.range n, (X + C (c - (j : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, ih, Finset.prod_range_succ]
    congr 1
    rw [← Polynomial.C_eq_natCast, map_sub]
    ring

/-- Product formula for $b_{n+1}(X)$:
$b_{n+1}(X) = 2 X \prod_{j=0}^{n-1} (2 X + (n - 1 - 2 j))$. -/
theorem arcsinhCoeffPoly_succ_eq_prod (n : ℕ) :
    arcsinhCoeffPoly (n + 1) =
      C 2 * X * ∏ j ∈ Finset.range n, (C 2 * X + C ((n : ℝ) - 1 - 2 * (j : ℝ))) := by
  rw [arcsinhCoeffPoly_succ, descPochhammer_comp_X_add_C_eq_prod]
  have h2 : C ((2 : ℝ) ^ (n + 1)) = C 2 * C ((2 : ℝ) ^ n) := by
    rw [pow_succ', map_mul]
  have hprod2 : C ((2 : ℝ) ^ n) = ∏ _j ∈ Finset.range n, (C 2 : ℝ[X]) := by
    rw [Finset.prod_const, Finset.card_range, ← map_pow]
  rw [h2, mul_assoc (C 2), mul_comm (C ((2 : ℝ) ^ n)) X, ← mul_assoc (C 2), mul_assoc (C 2 * X),
    hprod2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_add, ← map_mul]
  congr 2
  push_cast
  ring

/-- Two-step recurrence $b_{n+2}(X) = (4 X^2 - n^2) b_n(X)$ for all $n \in \mathbb{N}$. -/
theorem arcsinhCoeffPoly_succ_succ (n : ℕ) :
    arcsinhCoeffPoly (n + 2) = (C 4 * X ^ 2 - C ((n : ℝ) ^ 2)) * arcsinhCoeffPoly n := by
  cases n with
  | zero =>
    simp [arcsinhCoeffPoly_two]
  | succ n =>
    rw [arcsinhCoeffPoly_succ_eq_prod (n + 2), arcsinhCoeffPoly_succ_eq_prod n]
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hshift :
        ∏ j ∈ Finset.range n,
            (C 2 * X + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((j + 1 : ℕ) : ℝ))) =
          ∏ j ∈ Finset.range n, (C 2 * X + C (((n : ℕ) : ℝ) - 1 - 2 * (j : ℝ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      push_cast
      ring
    rw [hshift]
    have hlast :
        C 2 * X + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((n + 1 : ℕ) : ℝ)) =
          C 2 * X - C ((n + 1 : ℕ) : ℝ) := by
      have : (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [this, map_neg]; ring
    have hfirst :
        C 2 * X + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) =
          C 2 * X + C ((n + 1 : ℕ) : ℝ) := by
      have : (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [this]
    rw [hlast, hfirst]
    have hsq :
        (C 2 * X + C ((n + 1 : ℕ) : ℝ)) * (C 2 * X - C ((n + 1 : ℕ) : ℝ)) =
          C 4 * X ^ 2 - C (((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [show (C 4 : ℝ[X]) = C 2 * C 2 by rw [← map_mul]; norm_num, map_pow]
      ring
    rw [← hsq]
    ring

/-- Monomial coefficient identity: for $m \ge 1$ and $k \ge 0$,
$[X^m] b_{m + k}(X) = 2^{m + k} Q(m, k; 2)$. -/
theorem coeff_arcsinhCoeffPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (arcsinhCoeffPoly (m + k)).coeff m = (2 : ℝ) ^ (m + k) * stirlingQ m k 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hmk : r + 1 + k = (r + k) + 1 := by omega
  rw [hmk, arcsinhCoeffPoly_succ, mul_assoc, Polynomial.coeff_C_mul]
  congr 1
  rw [stirlingQ_eq_coeff_descPochhammer_mul_X (Nat.succ_pos r) k]
  have h1 : r + 1 + k - 1 = r + k := by omega
  rw [h1]
  have hc : (((r + k + 1 : ℕ) : ℝ) - 2) / 2 = (((r + 1 : ℕ) + (k : ℝ)) - 2) / 2 := by
    push_cast; ring
  rw [hc]

/-- Parity of $b_n(X)$: $b_n(-X) = (-1)^n b_n(X)$ for all $n \in \mathbb{N}$. -/
theorem arcsinhCoeffPoly_comp_neg_X (n : ℕ) :
    (arcsinhCoeffPoly n).comp (-X) = (-1 : ℝ) ^ n • arcsinhCoeffPoly n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [arcsinhCoeffPoly_one, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      simp
    | n + 2 =>
      rw [arcsinhCoeffPoly_succ_succ, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.C_comp, neg_sq, ih n (by omega)]
      rw [pow_add, neg_one_sq, mul_one, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
      ring

/-- Even-index / odd-index vanishing of coefficients of $b_n$:
$[X^m] b_n(X) = 0$ whenever $m$ and $n$ have opposite parity. -/
theorem coeff_arcsinhCoeffPoly_eq_zero_of_odd_sub {n m : ℕ} (hodd : Odd (n + m)) :
    (arcsinhCoeffPoly n).coeff m = 0 := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff m) (arcsinhCoeffPoly_comp_neg_X n)
  have hneg : ∀ p : ℝ[X], (p.comp (-X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, mul_add]
    | monomial k a =>
      rw [Polynomial.monomial_comp, show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow, ← map_pow,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hkm : k = m
      · subst hkm; simp only [↓reduceIte, Finsupp.single_eq_same]; ring
      · simp only [Finsupp.single_apply, ite_eq_right hkm, ite_eq_right (Ne.symm hkm), mul_zero]
  rw [hneg, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at h
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ m) := by
    have hsum := hodd.neg_one_pow (α := ℝ)
    rw [pow_add] at hsum
    have hm2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ n = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by rw [hm2, mul_one]
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ m) * (-1 : ℝ) ^ m := by ring
      _ = -((-1 : ℝ) ^ m) := by rw [hsum]; ring
  rw [hsign] at h
  have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hzero : 2 * ((-1 : ℝ) ^ m * (arcsinhCoeffPoly n).coeff m) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h2 | hrest
  · norm_num at h2
  · exact (mul_eq_zero.mp hrest).resolve_left hne

/-- Evaluation at $n = 2r$ in terms of $4 X^2$:
$b_{2r}(X) = \prod_{j=0}^{r-1} (4 X^2 - (2 j)^2)$. -/
theorem arcsinhCoeffPoly_two_mul (r : ℕ) :
    arcsinhCoeffPoly (2 * r) = ∏ j ∈ Finset.range r, (C 4 * X ^ 2 - C (((2 * j : ℕ) : ℝ) ^ 2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, arcsinhCoeffPoly_succ_succ, ih,
      Finset.prod_range_succ, mul_comm]

/-- Evaluation at $n = 2r + 1$ in terms of $4 X^2$:
$b_{2r+1}(X) = 2 X \prod_{j=0}^{r-1} (4 X^2 - (2 j + 1)^2)$. -/
theorem arcsinhCoeffPoly_two_mul_add_one (r : ℕ) :
    arcsinhCoeffPoly (2 * r + 1) =
      C 2 * X * ∏ j ∈ Finset.range r, (C 4 * X ^ 2 - C (((2 * j + 1 : ℕ) : ℝ) ^ 2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, arcsinhCoeffPoly_succ_succ, ih,
      Finset.prod_range_succ]
    ring

/-! ### Odd-index vanishing and exact evaluations of $Q(m, k; 2)$ -/

/-- General odd-$k$ vanishing: $Q(m, k; 2) = 0$ for every $m \ge 1$ and every odd $k$. -/
theorem stirlingQ_odd_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : Odd k) :
    stirlingQ m k 2 = 0 := by
  have hcoeff := coeff_arcsinhCoeffPoly hm k
  have hodd : Odd (m + k + m) := by
    obtain ⟨r, rfl⟩ := hk
    exact ⟨m + r, by omega⟩
  rw [coeff_arcsinhCoeffPoly_eq_zero_of_odd_sub hodd] at hcoeff
  have h2ne : (2 : ℝ) ^ (m + k) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hcoeff.symm).resolve_left h2ne

/-- Vanishing identity $Q(1, 2k + 1; 2) = 0$ for all $k \in \mathbb{N}$. -/
theorem stirlingQ_one_two_mul_add_one (k : ℕ) :
    stirlingQ 1 (2 * k + 1) 2 = 0 :=
  stirlingQ_odd_eq_zero (by omega) ⟨k, rfl⟩

/-- Vanishing identity $Q(m + 1, 2k - 1; 2) = 0$ for all $m \in \mathbb{N}$ and $k \ge 1$. -/
theorem stirlingQ_succ_two_mul_sub_one {m k : ℕ} (hk : 1 ≤ k) :
    stirlingQ (m + 1) (2 * k - 1) 2 = 0 :=
  stirlingQ_odd_eq_zero (Nat.succ_pos m) ⟨k - 1, by omega⟩

/-- Closed-form evaluation $Q(2, 2k; 2) = (-1)^k (k!)^2$ for all $k \in \mathbb{N}$. -/
theorem stirlingQ_two_two_mul (k : ℕ) :
    stirlingQ 2 (2 * k) 2 = (-1 : ℝ) ^ k * ((k ! : ℝ) ^ 2) := by
  have heval : ∀ r : ℕ,
      ∏ j ∈ Finset.range r, -(((2 * (j + 1) : ℕ) : ℝ) ^ 2) =
        (-1 : ℝ) ^ r * (4 : ℝ) ^ r * ((r ! : ℝ) ^ 2) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hcoeff := coeff_arcsinhCoeffPoly (m := 2) (by omega) (2 * k)
  rw [show 2 + 2 * k = 2 * (k + 1) by omega, arcsinhCoeffPoly_two_mul (k + 1),
    Finset.prod_range_succ'] at hcoeff
  simp only [mul_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    map_zero, sub_zero] at hcoeff
  set P : ℝ[X] := ∏ j ∈ Finset.range k, (C 4 * X ^ 2 - C (((2 * (j + 1) : ℕ) : ℝ) ^ 2))
  have hprod : (P * (C 4 * X ^ 2)).coeff 2 = 4 * P.coeff 0 := by
    rw [show P * (C 4 * X ^ 2) = C 4 * (X ^ 2 * P) by ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp
  rw [hprod, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] at hcoeff
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub] at hcoeff
  rw [heval k] at hcoeff
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (4 : ℝ) ^ k := by
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]; norm_num
  rw [hpow] at hcoeff
  have hne : (4 : ℝ) * (4 : ℝ) ^ k ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linarith

/-! ### Positivity of $(-1)^k Q(m, 2k; 2)$ -/

/-- Helper: a product of linear factors $(4 Y - c_j)$ with $c_j \ge 0$ has sign $(-1)^{r - d}$ at
degree $d \le r$. -/
private lemma coeff_prod_four_X_sub_nonneg (r : ℕ) (c : ℕ → ℝ) (hc : ∀ j < r, 0 ≤ c j) :
    ∀ d ≤ r, 0 ≤ (-1 : ℝ) ^ (r - d) * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff d := by
  induction r with
  | zero =>
    intro d hd
    obtain rfl : d = 0 := by omega
    simp
  | succ r ih =>
    intro d hd
    rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub]
    have h1 : ((∏ j ∈ Finset.range r, (C 4 * X - C (c j))) * (C 4 * X)).coeff d =
        if d = 0 then 0 else 4 * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff (d - 1) := by
      cases d with
      | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
      | succ d =>
        rw [show (∏ j ∈ Finset.range r, (C 4 * X - C (c j))) * (C 4 * X) =
            C 4 * ((∏ j ∈ Finset.range r, (C 4 * X - C (c j))) * X) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
        simp
    have h2 : ((∏ j ∈ Finset.range r, (C 4 * X - C (c j))) * C (c r)).coeff d =
        c r * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff d := by
      rw [mul_comm, Polynomial.coeff_C_mul]
    rw [h1, h2]
    have hcr : 0 ≤ c r := hc r (Nat.lt_succ_self r)
    have ih' := ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))
    cases d with
    | zero =>
      simp only [↓reduceIte, zero_sub, tsub_zero]
      have hrew :
          (-1 : ℝ) ^ (r + 1) * -(c r * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff 0) =
            c r * ((-1 : ℝ) ^ r * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff 0) := by
        rw [pow_succ]; ring
      rw [hrew]
      exact mul_nonneg hcr (ih' 0 (Nat.zero_le r))
    | succ d =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hterm1 : 0 ≤ 4 * ((-1 : ℝ) ^ (r - d) *
          (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff d) :=
        mul_nonneg (by norm_num) (ih' d (by omega))
      by_cases hdr : d + 1 ≤ r
      · have hterm2 : 0 ≤ c r * ((-1 : ℝ) ^ (r - (d + 1)) *
            (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff (d + 1)) :=
          mul_nonneg hcr (ih' (d + 1) hdr)
        have hpow : (-1 : ℝ) ^ (r - d) = -((-1 : ℝ) ^ (r - (d + 1))) := by
          rw [show r - d = (r - (d + 1)) + 1 by omega, pow_succ]; ring
        have hrew :
            (-1 : ℝ) ^ (r + 1 - (d + 1)) *
                (4 * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff d -
                  c r * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff (d + 1)) =
              4 * ((-1 : ℝ) ^ (r - d) * (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff d) +
                c r * ((-1 : ℝ) ^ (r - (d + 1)) *
                  (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff (d + 1)) := by
          rw [Nat.add_sub_add_right, hpow]; ring
        rw [hrew]
        linarith
      · have hdeg : (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).natDegree ≤ r := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have hle : ∀ j ∈ Finset.range r, (C 4 * X - C (c j) : ℝ[X]).natDegree ≤ 1 := fun j _ ↦ by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          exact (Finset.sum_le_sum hle).trans (by simp)
        have hzero : (∏ j ∈ Finset.range r, (C 4 * X - C (c j))).coeff (d + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, mul_zero, sub_zero, Nat.add_sub_add_right]
        linarith

/-- Nonnegativity of $(-1)^k Q(m, 2k; 2)$ for all $m \ge 1$ and $k \ge 0$. -/
theorem neg_one_pow_mul_stirlingQ_nonneg {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ k * stirlingQ m (2 * k) 2 := by
  have hcoeff := coeff_arcsinhCoeffPoly hm (2 * k)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 2 * k) := by positivity
  suffices h : 0 ≤ (-1 : ℝ) ^ k * (arcsinhCoeffPoly (m + 2 * k)).coeff m by
    rw [hcoeff] at h
    have hmul : 0 ≤ (2 : ℝ) ^ (m + 2 * k) * ((-1 : ℝ) ^ k * stirlingQ m (2 * k) 2) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul h2pos
  have hcomp_sq : ∀ (p : ℝ[X]) (d : ℕ), (p.comp (X ^ 2)).coeff (2 * d) = p.coeff d := by
    intro p d
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]
    | monomial j a =>
      rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial]
      by_cases hjd : j = d
      · subst hjd; simp only [↓reduceIte, Finsupp.single_eq_same]
      · rw [ite_eq_right (by omega)]
        simp only [Finsupp.single_apply, ite_eq_right hjd]
  rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [show d + d + 2 * k = 2 * (d + k) by omega, arcsinhCoeffPoly_two_mul]
    set P : ℝ[X] := ∏ j ∈ Finset.range (d + k), (C 4 * X - C (((2 * j : ℕ) : ℝ) ^ 2))
    have hP : ∏ j ∈ Finset.range (d + k), (C 4 * X ^ 2 - C (((2 * j : ℕ) : ℝ) ^ 2)) =
        P.comp (X ^ 2) := by
      simp [P, Polynomial.prod_comp]
    rw [hP, show d + d = 2 * d by omega, hcomp_sq]
    have hsub : d + k - d = k := Nat.add_sub_cancel_left d k
    rw [← hsub]
    exact coeff_prod_four_X_sub_nonneg (d + k) (fun j ↦ ((2 * j : ℕ) : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) d (Nat.le_add_right d k)
  · rw [show 2 * d + 1 + 2 * k = 2 * (d + k) + 1 by omega, arcsinhCoeffPoly_two_mul_add_one]
    set P : ℝ[X] := ∏ j ∈ Finset.range (d + k), (C 4 * X - C (((2 * j + 1 : ℕ) : ℝ) ^ 2))
    have hP : ∏ j ∈ Finset.range (d + k), (C 4 * X ^ 2 - C (((2 * j + 1 : ℕ) : ℝ) ^ 2)) =
        P.comp (X ^ 2) := by
      simp [P, Polynomial.prod_comp]
    rw [hP, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcomp_sq]
    have hsub : d + k - d = k := Nat.add_sub_cancel_left d k
    have hge := coeff_prod_four_X_sub_nonneg (d + k) (fun j ↦ ((2 * j + 1 : ℕ) : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) d (Nat.le_add_right d k)
    rw [hsub] at hge
    linarith

/-! ### The shifted polynomial family $c_n(X)$ and $Q(m + 1, k; 3)$ -/

/-- The polynomial family $c_n(X) \in \mathbb{R}[X]$ defined by
$$c_n(X) = 2^n \cdot \mathrm{descPochhammer}\!\left(X + \frac{n - 2}{2},\, n\right).$$
It satisfies $c_0(X) = 1$, $c_1(X) = 2 X - 1$, and the two-step recurrence
$c_{n+2}(X) = ((2 X - 1)^2 - (n + 1)^2) c_n(X)$, and gives the Taylor coefficients of
$(1 + t^2)^{-1/2} e^{(2 X - 1) \mathrm{arcsinh} t}$. -/
noncomputable def arcsinhShiftPoly (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ n) * (descPochhammer ℝ n).comp (X + C (((n : ℝ) - 2) / 2))

/-- Definitional unfolding of `arcsinhShiftPoly`. -/
theorem arcsinhShiftPoly_def (n : ℕ) :
    arcsinhShiftPoly n =
      C ((2 : ℝ) ^ n) * (descPochhammer ℝ n).comp (X + C (((n : ℝ) - 2) / 2)) := by
  rfl

/-- Base value $c_0(X) = 1$. -/
@[simp, grind =]
theorem arcsinhShiftPoly_zero : arcsinhShiftPoly 0 = 1 := by
  simp [arcsinhShiftPoly]

/-- Base value $c_1(X) = 2 X - 1$. -/
@[simp, grind =]
theorem arcsinhShiftPoly_one : arcsinhShiftPoly 1 = C 2 * X - 1 := by
  rw [arcsinhShiftPoly]
  simp only [pow_one, descPochhammer_one, Polynomial.X_comp, Nat.cast_one]
  rw [mul_add, ← map_mul]
  have h : (2 : ℝ) * ((1 - 2) / 2) = -1 := by norm_num
  rw [h, map_neg, map_one, sub_eq_add_neg]

/-- Product formula for $c_n(X)$:
$c_n(X) = \prod_{j=0}^{n-1} ((2 X - 1) + (n - 1 - 2 j))$. -/
theorem arcsinhShiftPoly_eq_prod (n : ℕ) :
    arcsinhShiftPoly n =
      ∏ j ∈ Finset.range n, (C 2 * X - 1 + C ((n : ℝ) - 1 - 2 * (j : ℝ))) := by
  rw [arcsinhShiftPoly, descPochhammer_comp_X_add_C_eq_prod]
  have hprod2 : C ((2 : ℝ) ^ n) = ∏ _j ∈ Finset.range n, (C 2 : ℝ[X]) := by
    rw [Finset.prod_const, Finset.card_range, ← map_pow]
  rw [hprod2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_add, ← map_mul]
  have hconst : (2 : ℝ) * (((n : ℝ) - 2) / 2 - (j : ℝ)) = ((n : ℝ) - 1 - 2 * (j : ℝ)) - 1 := by
    ring
  rw [hconst, map_sub, map_one]
  ring

/-- Two-step recurrence $c_{n+2}(X) = ((2 X - 1)^2 - (n + 1)^2) c_n(X)$ for all
$n \in \mathbb{N}$. -/
theorem arcsinhShiftPoly_succ_succ (n : ℕ) :
    arcsinhShiftPoly (n + 2) =
      ((C 2 * X - 1) ^ 2 - C (((n + 1 : ℕ) : ℝ) ^ 2)) * arcsinhShiftPoly n := by
  rw [arcsinhShiftPoly_eq_prod (n + 2), arcsinhShiftPoly_eq_prod n,
    Finset.prod_range_succ, Finset.prod_range_succ']
  have hshift :
      ∏ j ∈ Finset.range n,
          (C 2 * X - 1 + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((j + 1 : ℕ) : ℝ))) =
        ∏ j ∈ Finset.range n, (C 2 * X - 1 + C ((n : ℝ) - 1 - 2 * (j : ℝ))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hshift]
  have hlast :
      C 2 * X - 1 + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((n + 1 : ℕ) : ℝ)) =
        (C 2 * X - 1) - C ((n + 1 : ℕ) : ℝ) := by
    have : (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, map_neg]; ring
  have hfirst :
      C 2 * X - 1 + C (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) =
        (C 2 * X - 1) + C ((n + 1 : ℕ) : ℝ) := by
    have : (((n + 2 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
  rw [hlast, hfirst]
  have hsq :
      ((C 2 * X - 1) + C ((n + 1 : ℕ) : ℝ)) * ((C 2 * X - 1) - C ((n + 1 : ℕ) : ℝ)) =
        (C 2 * X - 1) ^ 2 - C (((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [map_pow]; ring
  rw [← hsq]
  ring

/-- Monomial coefficient identity: for all $m, k \in \mathbb{N}$,
$[X^m] c_{m + k}(X) = 2^{m + k} Q(m + 1, k; 3)$. -/
theorem coeff_arcsinhShiftPoly (m k : ℕ) :
    (arcsinhShiftPoly (m + k)).coeff m = (2 : ℝ) ^ (m + k) * stirlingQ (m + 1) k 3 := by
  rw [arcsinhShiftPoly, Polynomial.coeff_C_mul, stirlingQ_three_eq_coeff_descPochhammer]
  push_cast
  rfl

/-- Evaluation of `arcsinhShiftPoly` at $0$ gives $2^n Q(1, n; 3)$. -/
theorem eval_zero_arcsinhShiftPoly (n : ℕ) :
    (arcsinhShiftPoly n).eval 0 = (2 : ℝ) ^ n * stirlingQ 1 n 3 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simpa using coeff_arcsinhShiftPoly 0 n

/-- Closed-form evaluation $Q(1, 2k + 1; 3) = (2k + 1)! \binom{(2k - 1)/2}{2k + 1}$ for all
$k \in \mathbb{N}$. -/
theorem stirlingQ_one_three_odd (k : ℕ) :
    stirlingQ 1 (2 * k + 1) 3 =
      ((2 * k + 1)! : ℝ) * Ring.choose ((((2 * k : ℝ) - 1) / 2)) (2 * k + 1) := by
  rw [stirlingQ_one_left]
  congr 1
  congr 1
  push_cast
  ring

/-- Vanishing identity $Q(1, 2k + 2; 3) = 0$ for all $k \in \mathbb{N}$. -/
theorem stirlingQ_one_three_even (k : ℕ) :
    stirlingQ 1 (2 * k + 2) 3 = 0 := by
  have hev := eval_zero_arcsinhShiftPoly (2 * k + 2)
  rw [arcsinhShiftPoly_eq_prod (2 * k + 2), Polynomial.eval_prod] at hev
  have hzero :
      ∏ j ∈ Finset.range (2 * k + 2),
          (C 2 * X - 1 + C (((2 * k + 2 : ℕ) : ℝ) - 1 - 2 * (j : ℝ))).eval 0 = 0 := by
    refine Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (by omega)) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_sub]
    push_cast
    ring
  rw [hzero] at hev
  have h2ne : (2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hev.symm).resolve_left h2ne

/-- Explicit evaluation $Q(2, 0; 3) = 1$. -/
theorem stirlingQ_two_zero_three : stirlingQ 2 0 3 = 1 :=
  stirlingQ_zero_right 2 3

/-- Explicit evaluation $Q(2, 1; 3) = -1$. -/
theorem stirlingQ_two_one_three : stirlingQ 2 1 3 = -1 := by
  have h := coeff_arcsinhShiftPoly 1 1
  rw [show 1 + 1 = 2 by rfl, arcsinhShiftPoly_succ_succ 0, arcsinhShiftPoly_zero, mul_one] at h
  have hc : (((C 2 * X - 1) ^ 2 - C (((0 + 1 : ℕ) : ℝ) ^ 2)) : ℝ[X]).coeff 1 = -4 := by
    have hpoly : ((C 2 * X - 1) ^ 2 - C (((0 + 1 : ℕ) : ℝ) ^ 2) : ℝ[X]) =
        C 4 * X ^ 2 - C 4 * X := by
      have h4 : (C 4 : ℝ[X]) = 4 := map_ofNat C 4
      have h2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
      rw [h4, h2]
      simp only [zero_add, Nat.cast_one, one_pow, map_one]
      ring
    rw [hpoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    norm_num
  rw [hc] at h
  norm_num at h
  linarith

/-- Explicit evaluation $Q(3, 0; 3) = 1$. -/
theorem stirlingQ_three_zero_three : stirlingQ 3 0 3 = 1 :=
  stirlingQ_zero_right 3 3

end Papers.arxiv_2101_10686
