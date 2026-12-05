module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hyunseok Lee,
   Seong Ho Park, Jongkyum Kwon, "A study on properties of degenerate and zero-truncated
   degenerate Poisson random variables", arXiv:2106.13481, https://arxiv.org/abs/2106.13481.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degenerate Factorial Sequences, Degenerate Stirling Numbers, Lah Numbers, and Bell Polynomials

This module formalizes the algebraic and formal power series foundations of Kim, Kim, Lee,
Park, and Kwon (`arXiv:2106.13481`, Sections 1 and 2):

- the $\lambda$-falling factorial sequence $(x)_{n,\lambda} = \prod_{j=0}^{n-1} (x - j\lambda)$,
  with specializations to ordinary falling factorials ($\lambda = 1$), rising factorials
  ($\lambda = -1$), and powers ($\lambda = 0$);
- the degenerate exponential series $e_\lambda^x(T) = \sum_{n=0}^\infty (x)_{n,\lambda} T^n / n!$
  and the degenerate logarithm series $\log_\lambda(1 + T)$;
- the degenerate Stirling numbers of the first kind $S_{1,\lambda}(n, l)$ and second kind
  $S_{2,\lambda}(n, l)$, their polynomial basis-change identities, exponential generating
  functions, and mutual orthogonality relations;
- the Lah numbers $L(n, k)$ and Lah-Bell polynomials $B_n^L(x)$;
- the fully degenerate Bell polynomials $\beta_{n,\lambda}(x)$ and their inversion formulas.

## Main declarations

- `degDescFactorial`: the $\lambda$-falling factorial $(x)_{n,\lambda}$.
- `degExpSeries`, `degExpOneSeries`, `degLogOnePlusSeries`: formal power series for $e_\lambda^x$,
  $e_\lambda$, and $\log_\lambda(1 + T)$.
- `degStirlingFirst`, `degStirlingSecond`: degenerate Stirling numbers $S_{1,\lambda}(n, l)$ and
  $S_{2,\lambda}(n, l)$.
- `descFactorial_eq_sum_degStirlingFirst`, `degDescFactorial_eq_sum_degStirlingSecond`: polynomial
  inversion relations between ordinary and degenerate falling factorials.
- `sum_degStirlingFirst_mul_degStirlingSecond`, `sum_degStirlingSecond_mul_degStirlingFirst`:
  orthogonality relations for $S_{1,\lambda}$ and $S_{2,\lambda}$.
- `lahNumber`, `lahBellPoly`: Lah numbers $L(n, k)$ and Lah-Bell polynomials $B_n^L(x)$.
- `fullyDegBellPoly`, `degDescFactorial_eq_sum_fullyDegBellPoly`,
  `fullyDegBellPoly_eq_sum_degStirlingSecond`: fully degenerate Bell polynomials and their
  Stirling inversion identities.

## Source correspondence

Source file: `main.tex`:

- Equation `(1)`: `degDescFactorial`, `degExpSeries`, `degExpOneSeries`.
- Equation `(2)`: `degLogOnePlusSeries`.
- Equation `(3)`: `degDescFactorial_one_eq_descFactorial`,
  `degDescFactorial_neg_one_eq_ascFactorial`.
- Equation `(4)`: `degStirlingFirst`, `descFactorial_eq_sum_degStirlingFirst`,
  `degLogOnePlusSeries_pow`, `degStirlingFirst_zero_eq`.
- Equation `(5)`: `degStirlingSecond`, `degDescFactorial_eq_sum_degStirlingSecond`,
  `degExpOneSeries_sub_one_pow`.
- Equation `(6)`: `sum_degStirlingFirst_mul_degStirlingSecond`,
  `sum_degStirlingSecond_mul_degStirlingFirst`.
- Equations `(13)`–`(15)`: `lahNumber`,
  `lahNumber_mul_factorial`, `ascFactorial_eq_sum_lahNumber_mul_descFactorial`,
  `lahBellPoly`.
- Equation `(17)`, Theorem 1, Corollary 2: `fullyDegBellPoly`,
  `degExpSeries_subst_degExpOneSeries_sub_one`, `degDescFactorial_eq_sum_fullyDegBellPoly`,
  `fullyDegBellPoly_eq_sum_degStirlingSecond`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Nat

namespace Papers.arxiv_2106_13481

/-! ### The $\lambda$-falling factorial sequence -/

section DegDescFactorial

variable {R : Type*} [CommRing R]

/-- The $\lambda$-falling factorial sequence $(x)_{n,\lambda} = x(x-\lambda)\cdots(x-(n-1)\lambda)$
over a ring `R`, with $(x)_{0,\lambda} = 1$. -/
def degDescFactorial (x lam : R) : ℕ → R
  | 0 => 1
  | n + 1 => degDescFactorial x lam n * (x - n * lam)

@[simp]
theorem degDescFactorial_zero (x lam : R) : degDescFactorial x lam 0 = 1 := rfl

@[simp]
theorem degDescFactorial_succ (x lam : R) (n : ℕ) :
    degDescFactorial x lam (n + 1) = degDescFactorial x lam n * (x - n * lam) := rfl

theorem degDescFactorial_one (x lam : R) : degDescFactorial x lam 1 = x := by
  simp

/-- Left-peeling recurrence $(x)_{n+1,\lambda} = x (x - \lambda)_{n,\lambda}$. -/
theorem degDescFactorial_succ_left (x lam : R) (n : ℕ) :
    degDescFactorial x lam (n + 1) = x * degDescFactorial (x - lam) lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degDescFactorial_succ, ih, degDescFactorial_succ, mul_assoc]
    congr 1
    push_cast
    ring

/-- Additive splitting $(x)_{m+n,\lambda} = (x)_{m,\lambda} (x - m\lambda)_{n,\lambda}$. -/
theorem degDescFactorial_add (x lam : R) (m n : ℕ) :
    degDescFactorial x lam (m + n) =
      degDescFactorial x lam m * degDescFactorial (x - m * lam) lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, degDescFactorial_succ, ih, degDescFactorial_succ, mul_assoc]
    congr 1
    push_cast
    ring

/-- Forward difference identity $(x + \lambda)_{n+1,\lambda} - (x)_{n+1,\lambda} =
(n + 1)\lambda (x)_{n,\lambda}$. -/
theorem degDescFactorial_add_lam_sub (x lam : R) (n : ℕ) :
    degDescFactorial (x + lam) lam (n + 1) - degDescFactorial x lam (n + 1) =
      (n + 1 : R) * lam * degDescFactorial x lam n := by
  rw [degDescFactorial_succ_left, add_sub_cancel_right, degDescFactorial_succ]
  ring

/-- At $\lambda = 0$, the $\lambda$-falling factorial reduces to the ordinary power $x^n$. -/
@[simp]
theorem degDescFactorial_zero_right (x : R) (n : ℕ) : degDescFactorial x 0 n = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ]

/-- At $\lambda = 1$ and $x = k \in \mathbb{N}$, $(k)_{n,1}$ agrees with `Nat.descFactorial k n`. -/
theorem degDescFactorial_one_eq_descFactorial (k n : ℕ) :
    degDescFactorial (k : R) 1 n = (k.descFactorial n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hnk : n ≤ k
    · rw [degDescFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm,
        Nat.cast_sub hnk, mul_one]
    · have hlt : k < n := Nat.lt_of_not_ge hnk
      have hk_zero : k.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [degDescFactorial_succ, ih, hk_zero]

/-- At $\lambda = -1$ and $x = k \in \mathbb{N}$, $(k)_{n,-1}$ agrees with
`Nat.ascFactorial k n`. -/
theorem degDescFactorial_neg_one_eq_ascFactorial (k n : ℕ) :
    degDescFactorial (k : R) (-1) n = (k.ascFactorial n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degDescFactorial_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add]
    ring

end DegDescFactorial

/-! ### Sign and vanishing lemmas on `ℝ` -/

section RealBounds

/-- When $\lambda \le 0$, $(1)_{n,\lambda} > 0$ for every $n \in \mathbb{N}$. -/
theorem degDescFactorial_one_pos_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n : ℕ) :
    0 < degDescFactorial (1 : ℝ) lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degDescFactorial_succ]
    refine mul_pos ih ?_
    have h1 : (n : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlam
    linarith

/-- When $\lambda = 1/m$ for $m > 0$, $(1)_{n,\lambda} \ge 0$ for every $n \in \mathbb{N}$. -/
theorem degDescFactorial_one_inv_nat_nonneg {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 ≤ degDescFactorial (1 : ℝ) (1 / (m : ℝ)) n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degDescFactorial_succ]
    by_cases hnm : n ≤ m
    · refine mul_nonneg ih ?_
      have h1 : (n : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hm_pos]
        exact Nat.cast_le.mpr hnm
      linarith
    · have hgt : m < n := Nat.lt_of_not_ge hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have hzero : degDescFactorial (1 : ℝ) (1 / (m : ℝ)) (m + 1) = 0 := by
        rw [degDescFactorial_succ, mul_one_div, div_self hm_pos.ne', sub_self, mul_zero]
      have hvanish : ∀ r : ℕ, degDescFactorial (1 : ℝ) (1 / (m : ℝ)) (m + 1 + r) = 0 := by
        intro r
        induction r with
        | zero => exact hzero
        | succ r ihr => rw [← Nat.add_assoc, degDescFactorial_succ, ihr, zero_mul]
      have heq : m + k + 1 = m + 1 + k := by omega
      rw [heq, hvanish k, zero_mul]

/-- When $\lambda = 1/m$ for $m > 0$ and $m < n$, $(1)_{n,\lambda} = 0$. -/
theorem degDescFactorial_one_inv_nat_eq_zero_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    degDescFactorial (1 : ℝ) (1 / (m : ℝ)) n = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  have hzero : degDescFactorial (1 : ℝ) (1 / (m : ℝ)) (m + 1) = 0 := by
    rw [degDescFactorial_succ, mul_one_div, div_self hm_pos.ne', sub_self, mul_zero]
  induction k with
  | zero => exact hzero
  | succ k ih => rw [← Nat.add_assoc, degDescFactorial_succ, ih, zero_mul]

end RealBounds

/-! ### Degenerate Stirling numbers of the first and second kinds -/

section DegStirling

variable {R : Type*} [CommRing R]

/-- The degenerate Stirling numbers of the first kind $S_{1,\lambda}(n, l)$ over a commutative
ring `R`, defined recursively so that $(x)_n = \sum_{l=0}^n S_{1,\lambda}(n, l)(x)_{l,\lambda}$. -/
def degStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, l + 1 =>
    degStirlingFirst lam n l + ((l + 1 : R) * lam - n) * degStirlingFirst lam n (l + 1)

@[simp]
theorem degStirlingFirst_zero_zero (lam : R) : degStirlingFirst lam 0 0 = 1 := rfl

@[simp]
theorem degStirlingFirst_succ_zero (lam : R) (n : ℕ) : degStirlingFirst lam (n + 1) 0 = 0 := rfl

@[simp]
theorem degStirlingFirst_zero_succ (lam : R) (l : ℕ) : degStirlingFirst lam 0 (l + 1) = 0 := rfl

theorem degStirlingFirst_succ_succ (lam : R) (n l : ℕ) :
    degStirlingFirst lam (n + 1) (l + 1) =
      degStirlingFirst lam n l + ((l + 1 : R) * lam - n) * degStirlingFirst lam n (l + 1) := rfl

/-- $S_{1,\lambda}(n, l) = 0$ whenever $n < l$. -/
theorem degStirlingFirst_eq_zero_of_lt (lam : R) :
    ∀ {n l : ℕ}, n < l → degStirlingFirst lam n l = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, l + 1, h => by
    rw [degStirlingFirst_succ_succ,
      degStirlingFirst_eq_zero_of_lt lam (Nat.lt_of_succ_lt_succ h),
      degStirlingFirst_eq_zero_of_lt lam (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal values $S_{1,\lambda}(n, n) = 1$. -/
theorem degStirlingFirst_self (lam : R) (n : ℕ) : degStirlingFirst lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingFirst_succ_succ, ih, degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- At $\lambda = 0$, $S_{1,0}(n, l) = (-1)^{n-l} |S_1(n, l)|$. -/
theorem degStirlingFirst_zero_eq (n l : ℕ) :
    degStirlingFirst (0 : R) n l = (-1 : R) ^ (n - l) * (Nat.stirlingFirst n l : R) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp
  | succ n ih =>
    cases l with
    | zero => simp
    | succ l =>
      rw [degStirlingFirst_succ_succ, ih l, ih (l + 1), Nat.stirlingFirst_succ_succ,
        Nat.cast_add, Nat.cast_mul, mul_zero, zero_sub]
      by_cases hnl : n < l
      · have h1 : Nat.stirlingFirst n l = 0 := Nat.stirlingFirst_eq_zero_of_lt hnl
        have h2 : Nat.stirlingFirst n (l + 1) = 0 :=
          Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_of_lt hnl)
        simp [h1, h2]
      · have hle : l ≤ n := Nat.le_of_not_gt hnl
        have hsub : n + 1 - (l + 1) = n - l := by omega
        rw [hsub]
        by_cases hnl' : n < l + 1
        · have h2 : Nat.stirlingFirst n (l + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt hnl'
          simp [h2]
        · have hle' : l + 1 ≤ n := Nat.le_of_not_gt hnl'
          have hsub' : n - l = (n - (l + 1)) + 1 := by omega
          rw [hsub', pow_succ]
          ring

/-- Basis expansion $(x)_n = \sum_{l=0}^n S_{1,\lambda}(n, l) (x)_{l,\lambda}$. -/
theorem descFactorial_eq_sum_degStirlingFirst (x lam : R) (n : ℕ) :
    degDescFactorial x 1 n =
      ∑ l ∈ Finset.range (n + 1), degStirlingFirst lam n l * degDescFactorial x lam l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ l : ℕ,
        degDescFactorial x lam l * (x - (n : R) * 1) =
          degDescFactorial x lam (l + 1) + ((l : R) * lam - n) * degDescFactorial x lam l := by
      intro l
      rw [degDescFactorial_succ]
      ring
    rw [degDescFactorial_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ l ∈ Finset.range (n + 1),
          degStirlingFirst lam n l * degDescFactorial x lam (l + 1) =
        ∑ l ∈ Finset.range (n + 2),
          (if l = 0 then 0 else degStirlingFirst lam n (l - 1)) * degDescFactorial x lam l := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp
    have h2 : ∑ l ∈ Finset.range (n + 1),
          degStirlingFirst lam n l * (((l : R) * lam - n) * degDescFactorial x lam l) =
        ∑ l ∈ Finset.range (n + 2),
          (((l : R) * lam - n) * degStirlingFirst lam n l) * degDescFactorial x lam l := by
      rw [Finset.sum_range_succ _ (n + 1), degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_self n),
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero =>
      cases n <;> simp
    | succ l =>
      rw [degStirlingFirst_succ_succ]
      push_cast
      ring

/-- The degenerate Stirling numbers of the second kind $S_{2,\lambda}(n, l)$ over a commutative
ring `R`, defined recursively so that $(x)_{n,\lambda} = \sum_{l=0}^n S_{2,\lambda}(n, l)(x)_l$. -/
def degStirlingSecond (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, l + 1 =>
    degStirlingSecond lam n l + ((l + 1 : R) - n * lam) * degStirlingSecond lam n (l + 1)

@[simp]
theorem degStirlingSecond_zero_zero (lam : R) : degStirlingSecond lam 0 0 = 1 := rfl

@[simp]
theorem degStirlingSecond_succ_zero (lam : R) (n : ℕ) : degStirlingSecond lam (n + 1) 0 = 0 := rfl

@[simp]
theorem degStirlingSecond_zero_succ (lam : R) (l : ℕ) : degStirlingSecond lam 0 (l + 1) = 0 := rfl

theorem degStirlingSecond_succ_succ (lam : R) (n l : ℕ) :
    degStirlingSecond lam (n + 1) (l + 1) =
      degStirlingSecond lam n l + ((l + 1 : R) - n * lam) * degStirlingSecond lam n (l + 1) := rfl

/-- $S_{2,\lambda}(n, l) = 0$ whenever $n < l$. -/
theorem degStirlingSecond_eq_zero_of_lt (lam : R) :
    ∀ {n l : ℕ}, n < l → degStirlingSecond lam n l = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, l + 1, h => by
    rw [degStirlingSecond_succ_succ,
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_lt_succ h),
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal values $S_{2,\lambda}(n, n) = 1$. -/
theorem degStirlingSecond_self (lam : R) (n : ℕ) : degStirlingSecond lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingSecond_succ_succ, ih, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- At $\lambda = 0$, $S_{2,0}(n, l) = S_2(n, l)$. -/
theorem degStirlingSecond_zero_eq (n l : ℕ) :
    degStirlingSecond (0 : R) n l = (Nat.stirlingSecond n l : R) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp
  | succ n ih =>
    cases l with
    | zero => simp
    | succ l =>
      rw [degStirlingSecond_succ_succ, ih l, ih (l + 1), Nat.stirlingSecond_succ_succ,
        Nat.cast_add, Nat.cast_mul, mul_zero, sub_zero, add_comm]
      push_cast
      ring

/-- Basis expansion $(x)_{n,\lambda} = \sum_{l=0}^n S_{2,\lambda}(n, l) (x)_l$. -/
theorem degDescFactorial_eq_sum_degStirlingSecond (x lam : R) (n : ℕ) :
    degDescFactorial x lam n =
      ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * degDescFactorial x 1 l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ l : ℕ,
        degDescFactorial x 1 l * (x - (n : R) * lam) =
          degDescFactorial x 1 (l + 1) + ((l : R) - n * lam) * degDescFactorial x 1 l := by
      intro l
      rw [degDescFactorial_succ]
      ring
    rw [degDescFactorial_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * degDescFactorial x 1 (l + 1) =
        ∑ l ∈ Finset.range (n + 2),
          (if l = 0 then 0 else degStirlingSecond lam n (l - 1)) * degDescFactorial x 1 l := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp
    have h2 : ∑ l ∈ Finset.range (n + 1),
          degStirlingSecond lam n l * (((l : R) - n * lam) * degDescFactorial x 1 l) =
        ∑ l ∈ Finset.range (n + 2),
          (((l : R) - n * lam) * degStirlingSecond lam n l) * degDescFactorial x 1 l := by
      rw [Finset.sum_range_succ _ (n + 1), degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n),
        mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero =>
      cases n <;> simp
    | succ l =>
      rw [degStirlingSecond_succ_succ]
      push_cast
      ring

/-- First orthogonality relation $\sum_{l=0}^n S_{1,\lambda}(n, l) S_{2,\lambda}(l, k) =
\delta_{n, k}$. -/
theorem sum_degStirlingFirst_mul_degStirlingSecond (lam : R) (n k : ℕ) :
    ∑ l ∈ Finset.range (n + 1), degStirlingFirst lam n l * degStirlingSecond lam l k =
      if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Finset.sum_range_succ']
      simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [degStirlingFirst_succ_zero, zero_mul, add_zero, degStirlingFirst_succ_succ]
      have hsplit : ∑ l ∈ Finset.range (n + 1),
            (degStirlingFirst lam n l + ((l + 1 : R) * lam - n) * degStirlingFirst lam n (l + 1)) *
              degStirlingSecond lam (l + 1) (k + 1) =
          (∑ l ∈ Finset.range (n + 1),
            degStirlingFirst lam n l * degStirlingSecond lam (l + 1) (k + 1)) +
          ∑ l ∈ Finset.range (n + 1),
            ((l + 1 : R) * lam - n) * degStirlingFirst lam n (l + 1) *
              degStirlingSecond lam (l + 1) (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
      have hterm1 : ∑ l ∈ Finset.range (n + 1),
            degStirlingFirst lam n l * degStirlingSecond lam (l + 1) (k + 1) =
          (∑ l ∈ Finset.range (n + 1), degStirlingFirst lam n l * degStirlingSecond lam l k) +
          ∑ l ∈ Finset.range (n + 1),
            degStirlingFirst lam n l *
              (((k + 1 : R) - l * lam) * degStirlingSecond lam l (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [degStirlingSecond_succ_succ]
        ring
      have hterm2 : ∑ l ∈ Finset.range (n + 1),
            ((l + 1 : R) * lam - n) * degStirlingFirst lam n (l + 1) *
              degStirlingSecond lam (l + 1) (k + 1) =
          ∑ l ∈ Finset.range (n + 1),
            ((l : R) * lam - n) * degStirlingFirst lam n l * degStirlingSecond lam l (k + 1) := by
        let g : ℕ → R := fun l =>
          ((l : R) * lam - n) * degStirlingFirst lam n l * degStirlingSecond lam l (k + 1)
        have hchg : ∑ l ∈ Finset.range (n + 1), g (l + 1) = ∑ l ∈ Finset.range (n + 1), g l := by
          rw [Finset.sum_range_succ (fun l => g (l + 1)) n, Finset.sum_range_succ' g n]
          have hg0 : g 0 = 0 := by simp [g]
          have hgn : g (n + 1) = 0 := by
            simp [g, degStirlingFirst_eq_zero_of_lt lam (Nat.lt_succ_self n)]
          rw [hg0, hgn]
        simpa [g] using hchg
      rw [hterm1, hterm2, ih k, add_assoc]
      have hcancel : (∑ l ∈ Finset.range (n + 1),
            degStirlingFirst lam n l *
              (((k + 1 : R) - l * lam) * degStirlingSecond lam l (k + 1))) +
          (∑ l ∈ Finset.range (n + 1),
            ((l : R) * lam - n) * degStirlingFirst lam n l * degStirlingSecond lam l (k + 1)) =
          ((k + 1 : R) - n) *
            ∑ l ∈ Finset.range (n + 1),
              degStirlingFirst lam n l * degStirlingSecond lam l (k + 1) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hcancel, ih (k + 1)]
      by_cases hnk : n = k
      · subst hnk
        simp
      · by_cases hnk1 : n = k + 1
        · subst hnk1
          simp
        · simp [hnk, hnk1]

/-- Second orthogonality relation $\sum_{l=0}^n S_{2,\lambda}(n, l) S_{1,\lambda}(l, k) =
\delta_{n, k}$. -/
theorem sum_degStirlingSecond_mul_degStirlingFirst (lam : R) (n k : ℕ) :
    ∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * degStirlingFirst lam l k =
      if n = k then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Finset.sum_range_succ']
      simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [degStirlingSecond_succ_zero, zero_mul, add_zero, degStirlingSecond_succ_succ]
      have hsplit : ∑ l ∈ Finset.range (n + 1),
            (degStirlingSecond lam n l +
                ((l + 1 : R) - n * lam) * degStirlingSecond lam n (l + 1)) *
              degStirlingFirst lam (l + 1) (k + 1) =
          (∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l * degStirlingFirst lam (l + 1) (k + 1)) +
          ∑ l ∈ Finset.range (n + 1),
            ((l + 1 : R) - n * lam) * degStirlingSecond lam n (l + 1) *
              degStirlingFirst lam (l + 1) (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
      have hterm1 : ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l * degStirlingFirst lam (l + 1) (k + 1) =
          (∑ l ∈ Finset.range (n + 1), degStirlingSecond lam n l * degStirlingFirst lam l k) +
          ∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l *
              (((k + 1 : R) * lam - l) * degStirlingFirst lam l (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [degStirlingFirst_succ_succ]
        ring
      have hterm2 : ∑ l ∈ Finset.range (n + 1),
            ((l + 1 : R) - n * lam) * degStirlingSecond lam n (l + 1) *
              degStirlingFirst lam (l + 1) (k + 1) =
          ∑ l ∈ Finset.range (n + 1),
            ((l : R) - n * lam) * degStirlingSecond lam n l * degStirlingFirst lam l (k + 1) := by
        let g : ℕ → R := fun l =>
          ((l : R) - n * lam) * degStirlingSecond lam n l * degStirlingFirst lam l (k + 1)
        have hchg : ∑ l ∈ Finset.range (n + 1), g (l + 1) = ∑ l ∈ Finset.range (n + 1), g l := by
          rw [Finset.sum_range_succ (fun l => g (l + 1)) n, Finset.sum_range_succ' g n]
          have hg0 : g 0 = 0 := by simp [g]
          have hgn : g (n + 1) = 0 := by
            simp [g, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
          rw [hg0, hgn]
        simpa [g] using hchg
      rw [hterm1, hterm2, ih k, add_assoc]
      have hcancel : (∑ l ∈ Finset.range (n + 1),
            degStirlingSecond lam n l *
              (((k + 1 : R) * lam - l) * degStirlingFirst lam l (k + 1))) +
          (∑ l ∈ Finset.range (n + 1),
            ((l : R) - n * lam) * degStirlingSecond lam n l * degStirlingFirst lam l (k + 1)) =
          ((k + 1 : R) * lam - n * lam) *
            ∑ l ∈ Finset.range (n + 1),
              degStirlingSecond lam n l * degStirlingFirst lam l (k + 1) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hcancel, ih (k + 1)]
      by_cases hnk : n = k
      · subst hnk
        simp
      · by_cases hnk1 : n = k + 1
        · subst hnk1
          simp
        · simp [hnk, hnk1]

end DegStirling

/-! ### Lah numbers and Lah-Bell polynomials -/

section Lah

/-- Unsigned Lah numbers $L(n, k) = \frac{n!}{k!} \binom{n-1}{k-1}$, defined recursively with
$L(0, 0) = 1$, $L(n+1, 0) = L(0, k+1) = 0$, and
$L(n+1, k+1) = L(n, k) + (n + k + 1) L(n, k+1)$. -/
def lahNumber : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, k + 1 => lahNumber n k + (n + k + 1) * lahNumber n (k + 1)

@[simp]
theorem lahNumber_zero_zero : lahNumber 0 0 = 1 := rfl

@[simp]
theorem lahNumber_succ_zero (n : ℕ) : lahNumber (n + 1) 0 = 0 := rfl

@[simp]
theorem lahNumber_zero_succ (k : ℕ) : lahNumber 0 (k + 1) = 0 := rfl

theorem lahNumber_succ_succ (n k : ℕ) :
    lahNumber (n + 1) (k + 1) = lahNumber n k + (n + k + 1) * lahNumber n (k + 1) := rfl

/-- $L(n, k) = 0$ whenever $n < k$. -/
theorem lahNumber_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → lahNumber n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [lahNumber_succ_succ, lahNumber_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      lahNumber_eq_zero_of_lt (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal values $L(n, n) = 1$. -/
theorem lahNumber_self (n : ℕ) : lahNumber n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lahNumber_succ_succ, ih, lahNumber_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

/-- Closed-form factorial-binomial identity $L(n, k) \cdot k! = n! \binom{n - 1}{k - 1}$ for
$1 \le k \le n$. -/
theorem lahNumber_mul_factorial {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    lahNumber n k * k ! = n ! * (n - 1).choose (k - 1) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hkn) with rfl | hkn'
      · simp [lahNumber_self]
      · rw [lahNumber_succ_succ, Nat.add_mul]
        cases k with
        | zero =>
          have h1 : lahNumber n 1 * 1 ! = n ! * (n - 1).choose 0 := ih (le_refl 1) (by omega)
          simp only [Nat.factorial_one, mul_one, Nat.choose_zero_right] at h1
          cases n with
          | zero => omega
          | succ n =>
            simp only [lahNumber_succ_zero, Nat.add_zero, Nat.factorial_one, mul_one, zero_add,
              Nat.add_sub_cancel]
            rw [Nat.choose_zero_right, mul_one, h1, Nat.factorial_succ (n + 1)]
        | succ k =>
          have h1 : lahNumber n (k + 1) * (k + 1)! = n ! * (n - 1).choose k :=
            ih (by omega) (by omega)
          have h2 : lahNumber n (k + 2) * (k + 2)! = n ! * (n - 1).choose (k + 1) :=
            ih (by omega) hkn'
          have hfact : (k + 2)! = (k + 2) * (k + 1)! := Nat.factorial_succ (k + 1)
          have hleft1 : lahNumber n (k + 1) * (k + 2)! =
              (lahNumber n (k + 1) * (k + 1)!) * (k + 2) := by
            rw [hfact]; ring
          have hleft2 : (n + (k + 1) + 1) * lahNumber n (k + 1 + 1) * (k + 1 + 1)! =
              (n + (k + 1) + 1) * (lahNumber n (k + 2) * (k + 2)!) := by ring
          rw [hleft1, hleft2, h1, h2]
          obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ N by omega)
          have hch : (k + 1 + m).choose (k + 1) * (k + 1) =
              (k + 1 + m).choose k * (m + 1) := by
            have := Nat.choose_succ_right_eq (k + 1 + m) k
            have hsub : k + 1 + m - k = m + 1 := by omega
            rwa [hsub] at this
          simp only [Nat.add_sub_cancel]
          apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
          have hstep1 : (k + 1 + m + 1 + 1)! =
              (k + m + 3) * (k + 1 + m + 1)! := by
            have heq : k + 1 + m + 1 + 1 = (k + 1 + m + 1) + 1 := rfl
            rw [heq, Nat.factorial_succ]
            ring
          rw [hstep1]
          calc
            ((k + 1 + m + 1)! * (k + 1 + m).choose k * (k + 2) +
                (k + 1 + m + 1 + (k + 1) + 1) * ((k + 1 + m + 1)! *
                  (k + 1 + m).choose (k + 1))) * (k + 1)
              = (k + 1 + m + 1)! * ((k + 2) * (k + 1) * (k + 1 + m).choose k +
                  (2 * k + m + 4) * ((k + 1 + m).choose (k + 1) * (k + 1))) := by ring
            _ = (k + 1 + m + 1)! * ((k + 2) * (k + 1) * (k + 1 + m).choose k +
                  (2 * k + m + 4) * ((k + 1 + m).choose k * (m + 1))) := by rw [hch]
            _ = (k + m + 3) * (k + 1 + m + 1)! *
                  ((k + 1 + m).choose k * (k + 1) +
                    (k + 1 + m).choose (k + 1) * (k + 1)) := by
              rw [hch]; ring
            _ = (k + m + 3) * (k + 1 + m + 1)! *
                  (k + 1 + m + 1).choose (k + 1) * (k + 1) := by
              rw [Nat.choose_succ_succ]; ring

/-- Rising-to-falling factorial conversion $\langle x \rangle_n = \sum_{k=0}^n L(n, k) (x)_k$. -/
theorem ascFactorial_eq_sum_lahNumber_mul_descFactorial {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    degDescFactorial x (-1) n =
      ∑ k ∈ Finset.range (n + 1), (lahNumber n k : R) * degDescFactorial x 1 k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        degDescFactorial x 1 k * (x - (n : R) * (-1)) =
          degDescFactorial x 1 (k + 1) + ((n + k : ℕ) : R) * degDescFactorial x 1 k := by
      intro k
      rw [degDescFactorial_succ]
      push_cast
      ring
    rw [degDescFactorial_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (n + 1), (lahNumber n k : R) * degDescFactorial x 1 (k + 1) =
        ∑ k ∈ Finset.range (n + 2),
          ((if k = 0 then 0 else lahNumber n (k - 1)) : R) * degDescFactorial x 1 k := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp
    have h2 : ∑ k ∈ Finset.range (n + 1),
          (lahNumber n k : R) * (((n + k : ℕ) : R) * degDescFactorial x 1 k) =
        ∑ k ∈ Finset.range (n + 2),
          (((n + k : ℕ) * lahNumber n k : ℕ) : R) * degDescFactorial x 1 k := by
      rw [Finset.sum_range_succ _ (n + 1), lahNumber_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.mul_zero, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Nat.cast_mul]
        ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero =>
      cases n <;> simp
    | succ k =>
      rw [lahNumber_succ_succ]
      push_cast
      ring

/-- The $n$-th Lah-Bell polynomial $B_n^L(x) = \sum_{k=0}^n L(n, k) x^k$. -/
def lahBellPoly {R : Type*} [Semiring R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), (lahNumber n k : R) * x ^ k

@[simp]
theorem lahBellPoly_zero {R : Type*} [Semiring R] (x : R) : lahBellPoly 0 x = 1 := by
  simp [lahBellPoly]

end Lah

/-! ### Fully degenerate Bell polynomials and formal power series identities -/

section FullyDegBell

variable {R : Type*} [CommRing R]

/-- The $n$-th fully degenerate Bell polynomial
$\beta_{n,\lambda}(x) = \sum_{k=0}^n S_{2,\lambda}(n, k) (x)_{k,\lambda}$. -/
def fullyDegBellPoly (n : ℕ) (lam x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * degDescFactorial x lam k

/-- **Corollary 2**: $\beta_{n,\lambda}(x) = \sum_{k=0}^n S_{2,\lambda}(n, k) (x)_{k,\lambda}$. -/
theorem fullyDegBellPoly_eq_sum_degStirlingSecond (n : ℕ) (lam x : R) :
    fullyDegBellPoly n lam x =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * degDescFactorial x lam k := rfl

/-- **Theorem 1**: $(x)_{n,\lambda} = \sum_{k=0}^n \beta_{k,\lambda}(x) S_{1,\lambda}(n, k)$. -/
theorem degDescFactorial_eq_sum_fullyDegBellPoly (n : ℕ) (lam x : R) :
    degDescFactorial x lam n =
      ∑ k ∈ Finset.range (n + 1), fullyDegBellPoly k lam x * degStirlingFirst lam n k := by
  simp_rw [fullyDegBellPoly, Finset.sum_mul]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        if j ≤ k then
          degStirlingSecond lam k j * degDescFactorial x lam j * degStirlingFirst lam n k
        else 0) =
      degDescFactorial x lam j *
        ∑ k ∈ Finset.range (n + 1), degStirlingFirst lam n k * degStirlingSecond lam k j := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hjk
    · ring
    · have hlt : k < j := Nat.lt_of_not_ge hjk
      simp [degStirlingSecond_eq_zero_of_lt lam hlt]
  have htri : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        degStirlingSecond lam k j * degDescFactorial x lam j * degStirlingFirst lam n k) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if j ≤ k then
          degStirlingSecond lam k j * degDescFactorial x lam j * degStirlingFirst lam n k
        else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_range] at hk ⊢
    omega
  rw [htri, Finset.sum_comm]
  calc
    degDescFactorial x lam n
      = ∑ j ∈ Finset.range (n + 1),
          degDescFactorial x lam j * (if n = j then 1 else 0) := by simp
    _ = ∑ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            if j ≤ k then
              degStirlingSecond lam k j * degDescFactorial x lam j * degStirlingFirst lam n k
            else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner j hj, sum_degStirlingFirst_mul_degStirlingSecond]

end FullyDegBell

/-! ### Formal power series generating functions -/

section PowerSeriesEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal degenerate exponential power series
$e_\lambda^x(T) = \sum_{n=0}^\infty \frac{(x)_{n,\lambda}}{n!} T^n$. -/
noncomputable def degExpSeries (x lam : R) : PowerSeries R :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / (n ! : ℚ)) * degDescFactorial x lam n

@[simp]
theorem coeff_degExpSeries (x lam : R) (n : ℕ) :
    PowerSeries.coeff n (degExpSeries x lam) =
      algebraMap ℚ R (1 / (n ! : ℚ)) * degDescFactorial x lam n :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_degExpSeries (x lam : R) :
    PowerSeries.constantCoeff (degExpSeries x lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpSeries]
  simp

/-- The formal degenerate exponential power series $e_\lambda(T) = e_\lambda^1(T)$. -/
noncomputable def degExpOneSeries (lam : R) : PowerSeries R :=
  degExpSeries 1 lam

@[simp]
theorem constantCoeff_degExpOneSeries_sub_one (lam : R) :
    PowerSeries.constantCoeff (degExpOneSeries lam - 1) = 0 := by
  simp [degExpOneSeries]

/-- The formal degenerate logarithm power series
$\log_\lambda(1 + T) = \sum_{n=1}^\infty \frac{(\lambda - 1)_{n-1, 1}}{n!} T^n$. -/
noncomputable def degLogOnePlusSeries (lam : R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else algebraMap ℚ R (1 / (n ! : ℚ)) * degDescFactorial (lam - 1) 1 (n - 1)

@[simp]
theorem coeff_degLogOnePlusSeries_zero (lam : R) :
    PowerSeries.coeff 0 (degLogOnePlusSeries lam) = 0 := by
  simp [degLogOnePlusSeries]

@[simp]
theorem coeff_degLogOnePlusSeries_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degLogOnePlusSeries lam) =
      algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * degDescFactorial (lam - 1) 1 n := by
  simp [degLogOnePlusSeries]

@[simp]
theorem constantCoeff_degLogOnePlusSeries (lam : R) :
    PowerSeries.constantCoeff (degLogOnePlusSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLogOnePlusSeries_zero]

/-- Fundamental differential equation
$(1 + \lambda T) \frac{d}{dT}(e_\lambda(T)) = e_\lambda(T)$. -/
theorem one_add_C_lam_mul_X_mul_derivative_degExpOneSeries (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative (degExpOneSeries lam) =
      degExpOneSeries lam := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mul, degExpOneSeries, PowerSeries.coeff_derivative]
  | succ n =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [degExpOneSeries, coeff_degExpSeries]
    have h1 : algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * ((n + 1 : ℕ) + 1 : R) =
        algebraMap ℚ R (1 / ((n + 1)! : ℚ)) := by
      have : ((n + 1 : ℕ) + 1 : R) = algebraMap ℚ R ((n + 2 : ℕ) : ℚ) := by norm_cast
      rw [this, ← map_mul]
      congr 1
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      field_simp
    have h2 : algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * ((n : R) + 1) =
        algebraMap ℚ R (1 / (n ! : ℚ)) := by
      have : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by norm_cast
      rw [this, ← map_mul]
      congr 1
      rw [Nat.factorial_succ n, Nat.cast_mul]
      field_simp
    calc
      algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * degDescFactorial (1 : R) lam (n + 1 + 1) *
          ((n + 1 : ℕ) + 1 : R) +
        lam * (algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * degDescFactorial (1 : R) lam (n + 1) *
          ((n : R) + 1))
        = (algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * ((n + 1 : ℕ) + 1 : R)) *
            degDescFactorial (1 : R) lam (n + 2) +
          lam * ((algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * ((n : R) + 1)) *
            degDescFactorial (1 : R) lam (n + 1)) := by ring
      _ = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
            (degDescFactorial (1 : R) lam (n + 2) +
              (n + 1 : R) * lam * degDescFactorial (1 : R) lam (n + 1)) := by
          rw [h1, h2]
          have : algebraMap ℚ R (1 / (n ! : ℚ)) =
              algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * ((n : R) + 1) := h2.symm
          rw [this]
          ring
      _ = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * degDescFactorial (1 : R) lam (n + 1) := by
          congr 1
          rw [degDescFactorial_succ (1 : R) lam (n + 1)]
          push_cast
          ring

/-- Exponential generating function `(5b)` for degenerate Stirling numbers of the second kind:
$(e_\lambda(T) - 1)^k = \sum_{n=0}^\infty k! \, S_{2,\lambda}(n, k) \frac{T^n}{n!}$. -/
theorem degExpOneSeries_sub_one_pow (lam : R) (k : ℕ) :
    (degExpOneSeries lam - 1) ^ k =
      PowerSeries.mk fun n =>
        algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) * degStirlingSecond lam n k := by
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    have hode : (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative ((degExpOneSeries lam - 1) ^ (k + 1)) =
        PowerSeries.C ((k + 1 : ℕ) : R) *
          ((degExpOneSeries lam - 1) ^ k + (degExpOneSeries lam - 1) ^ (k + 1)) := by
      rw [PowerSeries.derivative_pow]
      have hsub : PowerSeries.derivative (degExpOneSeries lam - 1) =
          PowerSeries.derivative (degExpOneSeries lam) := by
        rw [map_sub, PowerSeries.derivative_one, sub_zero]
      rw [hsub]
      calc
        (1 + PowerSeries.C lam * PowerSeries.X) *
            (((k + 1 : ℕ) : PowerSeries R) * (degExpOneSeries lam - 1) ^ k *
              PowerSeries.derivative (degExpOneSeries lam))
          = ((k + 1 : ℕ) : PowerSeries R) * (degExpOneSeries lam - 1) ^ k *
              ((1 + PowerSeries.C lam * PowerSeries.X) *
                PowerSeries.derivative (degExpOneSeries lam)) := by ring
        _ = ((k + 1 : ℕ) : PowerSeries R) * (degExpOneSeries lam - 1) ^ k *
              degExpOneSeries lam := by
              rw [one_add_C_lam_mul_X_mul_derivative_degExpOneSeries]
        _ = PowerSeries.C ((k + 1 : ℕ) : R) *
              ((degExpOneSeries lam - 1) ^ k + (degExpOneSeries lam - 1) ^ (k + 1)) := by
              rw [pow_succ, ← map_natCast PowerSeries.C]
              ring
    ext n
    induction n with
    | zero =>
      rw [PowerSeries.coeff_mk, degStirlingSecond_zero_succ, mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        constantCoeff_degExpOneSeries_sub_one, zero_pow (Nat.succ_ne_zero k)]
    | succ n ihn =>
      have hcoeff := congrArg (PowerSeries.coeff n) hode
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, ih, ihn] at hcoeff
      simp only [PowerSeries.coeff_mk] at hcoeff
      have hx : PowerSeries.coeff n (PowerSeries.X *
          PowerSeries.derivative ((degExpOneSeries lam - 1) ^ (k + 1))) =
          if n = 0 then 0 else PowerSeries.coeff (n - 1)
            (PowerSeries.derivative ((degExpOneSeries lam - 1) ^ (k + 1))) := by
        cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ m => simp [PowerSeries.coeff_succ_X_mul]
      rw [hx] at hcoeff
      have hsub_term : (if n = 0 then 0 else PowerSeries.coeff (n - 1)
          (PowerSeries.derivative ((degExpOneSeries lam - 1) ^ (k + 1)))) =
          (n : R) * (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
            degStirlingSecond lam n (k + 1)) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [PowerSeries.coeff_derivative, ihn, PowerSeries.coeff_mk]
          push_cast
          ring
      rw [hsub_term] at hcoeff
      rw [PowerSeries.coeff_mk, degStirlingSecond_succ_succ]
      have hfact_n : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      have hfact_k : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by norm_cast
      have hinv_n : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n : R) + 1) = 1 := by
        rw [hfact_n, ← map_mul]
        have : (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : ℚ) = 1 := by field_simp
        rw [this, map_one]
      symm
      calc
        algebraMap ℚ R (((k + 1)! : ℚ) / ((n + 1)! : ℚ)) *
            (degStirlingSecond lam n k + ((k + 1 : R) - n * lam) * degStirlingSecond lam n (k + 1))
          = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
                (degStirlingSecond lam n k +
                  ((k + 1 : R) - n * lam) * degStirlingSecond lam n (k + 1))) := by
            rw [← mul_assoc, ← map_mul]
            congr 2
            rw [Nat.factorial_succ n, Nat.cast_mul]
            field_simp
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (((k + 1 : ℕ) : R) *
                (algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) * degStirlingSecond lam n k +
                  algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) * degStirlingSecond lam n (k + 1)) -
              lam * ((n : R) * (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
                degStirlingSecond lam n (k + 1)))) := by
            congr 1
            have hq : (((k + 1)! : ℚ) / (n ! : ℚ)) =
                ((k + 1 : ℕ) : ℚ) * ((k ! : ℚ) / (n ! : ℚ)) := by
              rw [Nat.factorial_succ k, Nat.cast_mul]
              ring
            rw [hfact_k, hq, map_mul, ← hfact_k]
            push_cast
            ring
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (PowerSeries.coeff (n + 1) ((degExpOneSeries lam - 1) ^ (k + 1)) *
                ((n : R) + 1)) := by
            rw [← hcoeff]
            ring
        _ = (algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n : R) + 1)) *
              PowerSeries.coeff (n + 1) ((degExpOneSeries lam - 1) ^ (k + 1)) := by ring
        _ = PowerSeries.coeff (n + 1) ((degExpOneSeries lam - 1) ^ (k + 1)) := by
            rw [hinv_n, one_mul]

/-- Fundamental differential equation $(1 + T) \frac{d}{dT}(\log_\lambda(1 + T)) =
1 + \lambda \log_\lambda(1 + T)$. -/
theorem one_add_X_mul_derivative_degLogOnePlusSeries (lam : R) :
    (1 + PowerSeries.X) * PowerSeries.derivative (degLogOnePlusSeries lam) =
      1 + PowerSeries.C lam * degLogOnePlusSeries lam := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
  | succ n =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero n)),
      zero_add, PowerSeries.coeff_C_mul, coeff_degLogOnePlusSeries_succ,
      coeff_degLogOnePlusSeries_succ]
    have h1 : algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * ((n + 1 : ℕ) + 1 : R) =
        algebraMap ℚ R (1 / ((n + 1)! : ℚ)) := by
      have : ((n + 1 : ℕ) + 1 : R) = algebraMap ℚ R ((n + 2 : ℕ) : ℚ) := by norm_cast
      rw [this, ← map_mul]
      congr 1
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      field_simp
    calc
      algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * degDescFactorial (lam - 1) 1 (n + 1) *
          ((n + 1 : ℕ) + 1 : R) +
        algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * degDescFactorial (lam - 1) 1 n * ((n : R) + 1)
        = (algebraMap ℚ R (1 / ((n + 1 + 1)! : ℚ)) * ((n + 1 : ℕ) + 1 : R)) *
            degDescFactorial (lam - 1) 1 (n + 1) +
          algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
            ((n + 1 : R) * degDescFactorial (lam - 1) 1 n) := by
          ring
      _ = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
            (degDescFactorial (lam - 1) 1 (n + 1) +
              (n + 1 : R) * degDescFactorial (lam - 1) 1 n) := by
          rw [h1]; ring
      _ = lam * (algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * degDescFactorial (lam - 1) 1 n) := by
          rw [degDescFactorial_succ (lam - 1) 1 n]
          ring

/-- Exponential generating function `(4b)` for degenerate Stirling numbers of the first kind:
$(\log_\lambda(1 + T))^k = \sum_{n=0}^\infty k! \, S_{1,\lambda}(n, k) \frac{T^n}{n!}$. -/
theorem degLogOnePlusSeries_pow (lam : R) (k : ℕ) :
    (degLogOnePlusSeries lam) ^ k =
      PowerSeries.mk fun n =>
        algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) * degStirlingFirst lam n k := by
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    have hode : (1 + PowerSeries.X) *
        PowerSeries.derivative ((degLogOnePlusSeries lam) ^ (k + 1)) =
        PowerSeries.C ((k + 1 : ℕ) : R) *
          ((degLogOnePlusSeries lam) ^ k +
            PowerSeries.C lam * (degLogOnePlusSeries lam) ^ (k + 1)) := by
      rw [PowerSeries.derivative_pow]
      calc
        (1 + PowerSeries.X) *
            (((k + 1 : ℕ) : PowerSeries R) * (degLogOnePlusSeries lam) ^ k *
              PowerSeries.derivative (degLogOnePlusSeries lam))
          = ((k + 1 : ℕ) : PowerSeries R) * (degLogOnePlusSeries lam) ^ k *
              ((1 + PowerSeries.X) * PowerSeries.derivative (degLogOnePlusSeries lam)) := by ring
        _ = ((k + 1 : ℕ) : PowerSeries R) * (degLogOnePlusSeries lam) ^ k *
              (1 + PowerSeries.C lam * degLogOnePlusSeries lam) := by
              rw [one_add_X_mul_derivative_degLogOnePlusSeries]
        _ = PowerSeries.C ((k + 1 : ℕ) : R) *
              ((degLogOnePlusSeries lam) ^ k +
                PowerSeries.C lam * (degLogOnePlusSeries lam) ^ (k + 1)) := by
              rw [pow_succ, ← map_natCast PowerSeries.C]
              ring
    ext n
    induction n with
    | zero =>
      rw [PowerSeries.coeff_mk, degStirlingFirst_zero_succ, mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        constantCoeff_degLogOnePlusSeries, zero_pow (Nat.succ_ne_zero k)]
    | succ n ihn =>
      have hcoeff := congrArg (PowerSeries.coeff n) hode
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
        PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, ih, ihn] at hcoeff
      simp only [PowerSeries.coeff_mk] at hcoeff
      have hx : PowerSeries.coeff n (PowerSeries.X *
          PowerSeries.derivative ((degLogOnePlusSeries lam) ^ (k + 1))) =
          if n = 0 then 0 else PowerSeries.coeff (n - 1)
            (PowerSeries.derivative ((degLogOnePlusSeries lam) ^ (k + 1))) := by
        cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ m => simp [PowerSeries.coeff_succ_X_mul]
      rw [hx] at hcoeff
      have hsub_term : (if n = 0 then 0 else PowerSeries.coeff (n - 1)
          (PowerSeries.derivative ((degLogOnePlusSeries lam) ^ (k + 1)))) =
          (n : R) * (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
            degStirlingFirst lam n (k + 1)) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [PowerSeries.coeff_derivative, ihn, PowerSeries.coeff_mk]
          push_cast
          ring
      rw [hsub_term] at hcoeff
      rw [PowerSeries.coeff_mk, degStirlingFirst_succ_succ]
      have hfact_n : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      have hfact_k : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by norm_cast
      have hinv_n : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n : R) + 1) = 1 := by
        rw [hfact_n, ← map_mul]
        have : (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : ℚ) = 1 := by field_simp
        rw [this, map_one]
      symm
      calc
        algebraMap ℚ R (((k + 1)! : ℚ) / ((n + 1)! : ℚ)) *
            (degStirlingFirst lam n k +
              ((k + 1 : R) * lam - n) * degStirlingFirst lam n (k + 1))
          = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
                (degStirlingFirst lam n k +
                  ((k + 1 : R) * lam - n) * degStirlingFirst lam n (k + 1))) := by
            rw [← mul_assoc, ← map_mul]
            congr 2
            rw [Nat.factorial_succ n, Nat.cast_mul]
            field_simp
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (((k + 1 : ℕ) : R) *
                (algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) * degStirlingFirst lam n k +
                  lam * (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
                    degStirlingFirst lam n (k + 1))) -
              (n : R) * (algebraMap ℚ R (((k + 1)! : ℚ) / (n ! : ℚ)) *
                degStirlingFirst lam n (k + 1))) := by
            congr 1
            have hq : (((k + 1)! : ℚ) / (n ! : ℚ)) =
                ((k + 1 : ℕ) : ℚ) * ((k ! : ℚ) / (n ! : ℚ)) := by
              rw [Nat.factorial_succ k, Nat.cast_mul]
              ring
            rw [hfact_k, hq, map_mul, ← hfact_k]
            push_cast
            ring
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
              (PowerSeries.coeff (n + 1) ((degLogOnePlusSeries lam) ^ (k + 1)) *
                ((n : R) + 1)) := by
            rw [← hcoeff]
            ring
        _ = (algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n : R) + 1)) *
              PowerSeries.coeff (n + 1) ((degLogOnePlusSeries lam) ^ (k + 1)) := by ring
        _ = PowerSeries.coeff (n + 1) ((degLogOnePlusSeries lam) ^ (k + 1)) := by
            rw [hinv_n, one_mul]

/-- Formal power series generating function `(17)` for the fully degenerate Bell polynomials:
$e_\lambda^x(e_\lambda(T) - 1) = \sum_{n=0}^\infty \beta_{n,\lambda}(x) \frac{T^n}{n!}$. -/
theorem degExpSeries_subst_degExpOneSeries_sub_one (x lam : R) :
    (degExpSeries x lam).subst (degExpOneSeries lam - 1) =
      PowerSeries.mk fun n =>
        algebraMap ℚ R (1 / (n ! : ℚ)) * fullyDegBellPoly n lam x := by
  ext n
  have hsubst : PowerSeries.HasSubst (degExpOneSeries lam - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_degExpOneSeries_sub_one lam)
  rw [PowerSeries.coeff_subst' hsubst, PowerSeries.coeff_mk, fullyDegBellPoly, Finset.mul_sum]
  have hvanish : ∀ k : ℕ, k ∉ Finset.range (n + 1) →
      PowerSeries.coeff k (degExpSeries x lam) •
        PowerSeries.coeff n ((degExpOneSeries lam - 1) ^ k) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [degExpOneSeries_sub_one_pow, PowerSeries.coeff_mk,
      degStirlingSecond_eq_zero_of_lt lam hk, mul_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun k hk => by
    by_contra hmem
    exact Function.mem_support.mp hk (hvanish k hmem))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, coeff_degExpSeries, degExpOneSeries_sub_one_pow, PowerSeries.coeff_mk]
  have hcancel : algebraMap ℚ R (1 / (k ! : ℚ)) * algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) =
      algebraMap ℚ R (1 / (n ! : ℚ)) := by
    rw [← map_mul]
    congr 1
    have hk_ne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  calc
    algebraMap ℚ R (1 / (k ! : ℚ)) * degDescFactorial x lam k *
        (algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ)) * degStirlingSecond lam n k)
      = (algebraMap ℚ R (1 / (k ! : ℚ)) * algebraMap ℚ R ((k ! : ℚ) / (n ! : ℚ))) *
          (degStirlingSecond lam n k * degDescFactorial x lam k) := by ring
    _ = algebraMap ℚ R (1 / (n ! : ℚ)) *
          (degStirlingSecond lam n k * degDescFactorial x lam k) := by rw [hcancel]

end PowerSeriesEGF

end Papers.arxiv_2106_13481
