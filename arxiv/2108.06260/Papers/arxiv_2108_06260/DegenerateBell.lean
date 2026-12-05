module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Seongho Park, "Some new properties on degenerate Bell polynomials", arXiv:2108.06260,
   https://arxiv.org/abs/2108.06260. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2108_06260.DegenerateAbsStirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Degenerate Bell Polynomials and Numbers: Definitions, Dobinski Series, and Recurrences

Core definitions and foundational identities for the degenerate Bell polynomials
$\mathrm{Bel}_{n, \lambda}(x)$ and degenerate Bell numbers $\mathrm{Bel}_{n, \lambda}$ of Kim,
Kim, Lee, and Park (`arXiv:2108.06260`), including their Stirling-number expansion, Dobinski-type
infinite series, classical $\lambda \to 0$ limit, differential-difference recurrence, binomial
recurrences, and derivative identities.

## Main declarations

- `Papers.arxiv_2108_06260.degBellPoly`, `Papers.arxiv_2108_06260.degBell`,
  `Papers.arxiv_2108_06260.degBellNumber`, `Papers.arxiv_2108_06260.degBellExpSum`:
  degenerate Bell polynomials $\mathrm{Bel}_{n, \lambda}(X) \in A[X]$, evaluated values
  $\mathrm{Bel}_{n, \lambda}(x)$, degenerate Bell numbers $\mathrm{Bel}_{n, \lambda}$, and the
  exponential-Bell sum $S_{n, \lambda} = \sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!}$.
- `Papers.arxiv_2108_06260.hasSum_degBell_dobinski`,
  `Papers.arxiv_2108_06260.tsum_degBell_dobinski`,
  `Papers.arxiv_2108_06260.exp_mul_degBellNumber_eq_degBellExpSum`: Dobinski-type infinite
  series $\mathrm{Bel}_{n, \lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^k$
  and $e\,\mathrm{Bel}_{n, \lambda} = S_{n, \lambda}$.
- `Papers.arxiv_2108_06260.degBellPoly_succ_eq_derivative_add`,
  `Papers.arxiv_2108_06260.degBell_succ_eq_deriv_add`: Theorem 4 differential-difference
  recurrence $\mathrm{Bel}_{n+1, \lambda}(x) = x(\mathrm{Bel}'_{n, \lambda}(x) +
  \mathrm{Bel}_{n, \lambda}(x)) - n\lambda\,\mathrm{Bel}_{n, \lambda}(x)$.
- `Papers.arxiv_2108_06260.degBellPoly_succ`, `Papers.arxiv_2108_06260.degBell_succ`,
  `Papers.arxiv_2108_06260.degBellNumber_succ`: Theorem 5 and Theorem 2 binomial recurrences.
- `Papers.arxiv_2108_06260.derivative_degBellPoly`,
  `Papers.arxiv_2108_06260.remark6_degBellPoly_decomp`,
  `Papers.arxiv_2108_06260.nsmul_degBellPoly_eq_sum`,
  `Papers.arxiv_2108_06260.X_mul_derivative_degBellPoly`: Equation `(29)`, Remark 6, and
  Corollary 7.

## Source correspondence

Source file: `main.tex`:

- Equations `(10)`--`(11)`, `(14)` (`main.tex:130--143, 150--154`): `degBellPoly`, `degBell`,
  `degBellNumber`, `degBell_zero_left`, `tendsto_degBell_zero`, `hasSum_degBell_dobinski`,
  `tsum_degBell_dobinski`.
- Equations `(18)`--`(19)`, `(23)`--`(24)` (`main.tex:180--187, 228--239`): `degBellExpSum`,
  `exp_mul_degBellNumber_eq_degBellExpSum`, `degBellExpSum_zero`, `degBellExpSum_one`,
  `degBellExpSum_two`, `degBellExpSum_three`.
- Theorem 2 (`main.tex:205--210`): `degBellNumber_succ`.
- Theorem 4 (`main.tex:257--263`): `degBellPoly_succ_eq_derivative_add`,
  `degBell_succ_eq_deriv_add`.
- Equation `(29)`, Theorem 5 (`main.tex:271--291`): `derivative_degBellPoly`, `degBellPoly_succ`,
  `degBell_succ`.
- Remark 6, Corollary 7 (`main.tex:293--317`): `remark6_degBellPoly_decomp`,
  `nsmul_degBellPoly_eq_sum`, `X_mul_derivative_degBellPoly`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Polynomial Filter
open scoped Topology

namespace Papers.arxiv_2108_06260

/-! ### Core definitions and basic API -/

section Definitions

variable (A : Type*) [CommRing A]

/-- The $n$-th degenerate Bell polynomial
$\mathrm{Bel}_{n, \lambda}(X) = \sum_{k=0}^n S_{2, \lambda}(n, k) X^k \in A[X]$
over a commutative ring $A$. -/
noncomputable def degBellPoly (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (degStirlingSecond lam n k) * X ^ k

/-- Unfolding identity for `degBellPoly`. -/
theorem degBellPoly_def (lam : A) (n : ℕ) :
    degBellPoly A lam n = ∑ k ∈ Finset.range (n + 1), C (degStirlingSecond lam n k) * X ^ k := rfl

variable {A}

/-- Evaluated degenerate Bell polynomial
$\mathrm{Bel}_{n, \lambda}(x) = \sum_{k=0}^n S_{2, \lambda}(n, k) x^k$ in $A$. -/
def degBell (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * x ^ k

/-- Unfolding identity for `degBell`. -/
theorem degBell_def (lam x : A) (n : ℕ) :
    degBell lam x n = ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * x ^ k := rfl

/-- The $n$-th degenerate Bell number $\mathrm{Bel}_{n, \lambda} = \mathrm{Bel}_{n, \lambda}(1)$. -/
def degBellNumber (lam : A) (n : ℕ) : A :=
  degBell lam 1 n

/-- Unfolding identity for `degBellNumber`. -/
theorem degBellNumber_def (lam : A) (n : ℕ) :
    degBellNumber lam n = degBell lam 1 n := rfl

@[simp, grind =] theorem eval_degBellPoly (lam x : A) (n : ℕ) :
    (degBellPoly A lam n).eval x = degBell lam x n := by
  simp only [degBellPoly_def, degBell_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

@[simp, grind =] theorem coeff_degBellPoly (lam : A) (n k : ℕ) :
    (degBellPoly A lam n).coeff k = degStirlingSecond lam n k := by
  rw [degBellPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degStirlingSecond_eq_zero_of_lt lam (by omega)).symm

@[simp, grind =] theorem degBellPoly_zero (lam : A) : degBellPoly A lam 0 = 1 := by
  simp [degBellPoly_def]

@[simp, grind =] theorem degBellPoly_one (lam : A) : degBellPoly A lam 1 = X := by
  rw [degBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

@[simp, grind =] theorem degBell_zero (lam x : A) : degBell lam x 0 = 1 := by
  simp [degBell_def]

@[simp, grind =] theorem degBell_one (lam x : A) : degBell lam x 1 = x := by
  rw [← eval_degBellPoly, degBellPoly_one, Polynomial.eval_X]

/-- Degree-2 evaluation $\mathrm{Bel}_{2, \lambda}(x) = (1 - \lambda) x + x^2$. -/
theorem degBell_two (lam x : A) : degBell lam x 2 = (1 - lam) * x + x ^ 2 := by
  rw [degBell_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hs21 : degStirlingSecond lam 2 1 = 1 - lam := by
    rw [degStirlingSecond_succ_succ lam 1 0, degStirlingSecond_succ_succ lam 0 0]
    simp
  simp [hs21]

/-- Degree-3 evaluation
$\mathrm{Bel}_{3, \lambda}(x) = (1 - \lambda)(1 - 2\lambda) x + (3 - 3\lambda) x^2 + x^3$. -/
theorem degBell_three (lam x : A) :
    degBell lam x 3 = (1 - lam) * (1 - 2 * lam) * x + (3 - 3 * lam) * x ^ 2 + x ^ 3 := by
  rw [degBell_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hs21 : degStirlingSecond lam 2 1 = 1 - lam := by
    rw [degStirlingSecond_succ_succ lam 1 0, degStirlingSecond_succ_succ lam 0 0]
    simp
  have hs31 : degStirlingSecond lam 3 1 = (1 - lam) * (1 - 2 * lam) := by
    rw [degStirlingSecond_succ_succ lam 2 0, hs21]
    simp only [zero_add, Nat.cast_ofNat, degStirlingSecond_succ_zero]
    ring
  have hs32 : degStirlingSecond lam 3 2 = 3 - 3 * lam := by
    rw [degStirlingSecond_succ_succ lam 2 1, hs21]
    simp only [Nat.cast_ofNat, degStirlingSecond_self]
    ring
  simp only [degStirlingSecond_succ_zero, zero_mul, hs31, pow_one, hs32, degStirlingSecond_self,
    one_mul, zero_add]

@[simp, grind =] theorem degBell_zero_arg (lam : A) (n : ℕ) :
    degBell lam 0 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [degBell_def, Finset.sum_range_succ']
    simp

@[simp, grind =] theorem degBell_zero_left (x : A) (n : ℕ) :
    degBell (0 : A) x n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k := by
  simp [degBell_def]

@[simp, grind =] theorem degBell_one_left (x : A) (n : ℕ) :
    degBell (1 : A) x n = x ^ n := by
  rw [degBell_def, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [Ne.symm hkn]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

@[simp, grind =] theorem degBellNumber_zero (lam : A) : degBellNumber lam 0 = 1 := by
  simp [degBellNumber_def]

@[simp, grind =] theorem degBellNumber_one (lam : A) : degBellNumber lam 1 = 1 := by
  simp [degBellNumber_def]

/-- Degree-2 degenerate Bell number $\mathrm{Bel}_{2, \lambda} = 2 - \lambda$. -/
theorem degBellNumber_two (lam : A) : degBellNumber lam 2 = 2 - lam := by
  rw [degBellNumber_def, degBell_two]
  ring

/-- Degree-3 degenerate Bell number $\mathrm{Bel}_{3, \lambda} = 2\lambda^2 - 6\lambda + 5$. -/
theorem degBellNumber_three (lam : A) :
    degBellNumber lam 3 = 2 * lam ^ 2 - 6 * lam + 5 := by
  rw [degBellNumber_def, degBell_three]
  ring

/-- Ring homomorphisms preserve `degBellPoly`. -/
@[simp] theorem map_degBellPoly {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    (degBellPoly A lam n).map f = degBellPoly B (f lam) n := by
  rw [degBellPoly_def, degBellPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, degStirlingSecond_map, Polynomial.map_pow,
    Polynomial.map_X]

/-- Ring homomorphisms preserve `degBell`. -/
@[simp] theorem degBell_map {B : Type*} [CommRing B] (f : A →+* B) (lam x : A) (n : ℕ) :
    f (degBell lam x n) = degBell (f lam) (f x) n := by
  simp [degBell_def, map_sum]

/-- Ring homomorphisms preserve `degBellNumber`. -/
@[simp] theorem degBellNumber_map {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    f (degBellNumber lam n) = degBellNumber (f lam) n := by
  simp [degBellNumber_def]

end Definitions

/-! ### Classical limit and Dobinski-type infinite series on `ℝ` -/

/-- Classical limit $\lim_{\lambda \to 0} \mathrm{Bel}_{n, \lambda}(x) = \mathrm{Bel}_n(x)$ on
$\mathbb{R}$. -/
theorem tendsto_degBell_zero (x : ℝ) (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degBell lam x n) (𝓝 0) (𝓝 (degBell 0 x n)) := by
  have hc : Continuous (fun lam : ℝ ↦ degBell lam x n) := by
    simp only [degBell_def, degStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa using hc.tendsto 0

private theorem descPochhammer_eval_natCast_eq_zero_of_lt {j k : ℕ} (h : k < j) :
    (descPochhammer ℝ j).eval (k : ℝ) = 0 := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · rw [ih hlt, zero_mul]
    · simp

private theorem descPochhammer_eval_add_mul_factorial (j m : ℕ) :
    (descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) * (m.factorial : ℝ) =
      ((m + j).factorial : ℝ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    have hcast : ((m + (j + 1) : ℕ) : ℝ) - (j : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have hassoc : m + (j + 1) = (m + 1) + j := by omega
    rw [hcast, hassoc, mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ m, ih (m + 1)]

private theorem hasSum_descPochhammer_div_factorial_mul_pow (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k)
      (x ^ j * Real.exp x) := by
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ i ∈ Finset.range j,
      (descPochhammer ℝ j).eval (i : ℝ) / (i.factorial : ℝ) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [descPochhammer_eval_natCast_eq_zero_of_lt (Finset.mem_range.mp hi), zero_div, zero_mul]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun m : ℕ ↦ x ^ j * (x ^ m / (m.factorial : ℝ))) (x ^ j * Real.exp x) := by
    have h0 : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
      simpa using Real.hasSum_degenerateExp (lam := 0) (x := 1) (t := x) (by simp)
    exact h0.mul_left (x ^ j)
  refine hexp.congr_fun fun m ↦ ?_
  have hfac : (descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) / ((m + j).factorial : ℝ) =
      (m.factorial : ℝ)⁻¹ := by
    have hmul := descPochhammer_eval_add_mul_factorial j m
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmj0 : ((m + j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
    rw [div_eq_iff hmj0]
    calc
      (descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ)
          = ((descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) * (m.factorial : ℝ)) *
              (m.factorial : ℝ)⁻¹ := by field_simp [hm0]
      _ = (m.factorial : ℝ)⁻¹ * ((m + j).factorial : ℝ) := by rw [hmul]; ring
  rw [hfac, pow_add]
  ring

/-- Dobinski-type series
$\sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^k = e^x \mathrm{Bel}_{n, \lambda}(x)$
for all $\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem hasSum_degBell_dobinski (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k)
      (Real.exp x * degBell lam x n) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
      degStirlingSecond lam n j *
        ((descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k))
      (∑ j ∈ Finset.range (n + 1), degStirlingSecond lam n j * (x ^ j * Real.exp x)) :=
    hasSum_sum fun j _ ↦ (hasSum_descPochhammer_div_factorial_mul_pow x j).mul_left _
  have hrhs : (∑ j ∈ Finset.range (n + 1), degStirlingSecond lam n j * (x ^ j * Real.exp x)) =
      Real.exp x * degBell lam x n := by
    rw [degBell_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [degDescFactorial_eq_sum_degStirlingSecond lam (k : ℝ) n, div_eq_mul_inv, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dobinski-type formula
$\mathrm{Bel}_{n, \lambda}(x) = e^{-x} \sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^k$
for all $\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tsum_degBell_dobinski (lam x : ℝ) (n : ℕ) :
    degBell lam x n =
      Real.exp (-x) *
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) * x ^ k := by
  rw [(hasSum_degBell_dobinski lam x n).tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- The exponential-Bell sum $S_{n, \lambda} = \sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!}$. -/
noncomputable def degBellExpSum (lam : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)

/-- Unfolding identity for `degBellExpSum`. -/
theorem degBellExpSum_def (lam : ℝ) (n : ℕ) :
    degBellExpSum lam n =
      ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) := rfl

/-- Equation `(19)`: $e \cdot \mathrm{Bel}_{n, \lambda} = S_{n, \lambda}$ for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem exp_mul_degBellNumber_eq_degBellExpSum (lam : ℝ) (n : ℕ) :
    Real.exp 1 * degBellNumber lam n = degBellExpSum lam n := by
  have h := (hasSum_degBell_dobinski lam 1 n).tsum_eq.symm
  simpa [degBellNumber_def, degBellExpSum_def] using h

@[simp] theorem degBellExpSum_zero (lam : ℝ) : degBellExpSum lam 0 = Real.exp 1 := by
  rw [← exp_mul_degBellNumber_eq_degBellExpSum]; simp

@[simp] theorem degBellExpSum_one (lam : ℝ) : degBellExpSum lam 1 = Real.exp 1 := by
  rw [← exp_mul_degBellNumber_eq_degBellExpSum]; simp

/-- Explicit evaluation $S_{2, \lambda} = (2 - \lambda) e$. -/
theorem degBellExpSum_two (lam : ℝ) : degBellExpSum lam 2 = (2 - lam) * Real.exp 1 := by
  rw [← exp_mul_degBellNumber_eq_degBellExpSum, degBellNumber_two]; ring

/-- Explicit evaluation $S_{3, \lambda} = (2\lambda^2 - 6\lambda + 5) e$. -/
theorem degBellExpSum_three (lam : ℝ) :
    degBellExpSum lam 3 = (2 * lam ^ 2 - 6 * lam + 5) * Real.exp 1 := by
  rw [← exp_mul_degBellNumber_eq_degBellExpSum, degBellNumber_three]; ring

/-! ### Recurrences and derivative identities -/

section Recurrences

variable {A : Type*} [CommRing A]

/-- **Theorem 4**: Differential-difference recurrence
$\mathrm{Bel}_{n + 1, \lambda}(X) = X(\mathrm{Bel}'_{n, \lambda}(X) + \mathrm{Bel}_{n, \lambda}(X))
- n\lambda\,\mathrm{Bel}_{n, \lambda}(X)$ in $A[X]$ over any commutative ring $A$. -/
theorem degBellPoly_succ_eq_derivative_add (lam : A) (n : ℕ) :
    degBellPoly A lam (n + 1) =
      X * (Polynomial.derivative (degBellPoly A lam n) + degBellPoly A lam n) -
        C ((n : A) * lam) * degBellPoly A lam n := by
  rw [degBellPoly_def, Finset.sum_range_succ' _ (n + 1)]
  simp only [degStirlingSecond_succ_zero, map_zero, pow_zero, mul_one, add_zero]
  have hstep : ∀ k ∈ Finset.range (n + 1),
      C (degStirlingSecond lam (n + 1) (k + 1)) * (X : A[X]) ^ (k + 1) =
        X * (C (degStirlingSecond lam n k) * X ^ k) +
          X * (C (degStirlingSecond lam n (k + 1)) * Polynomial.derivative ((X : A[X]) ^ (k + 1))) -
          C ((n : A) * lam) * (C (degStirlingSecond lam n (k + 1)) * X ^ (k + 1)) := by
    intro k _
    rw [degStirlingSecond_succ_succ, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    simp only [map_add, map_sub, map_mul, C_eq_natCast, pow_succ']
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← degBellPoly_def]
  have hderiv :
      ∑ k ∈ Finset.range (n + 1),
        C (degStirlingSecond lam n (k + 1)) * Polynomial.derivative ((X : A[X]) ^ (k + 1)) =
      Polynomial.derivative (degBellPoly A lam n) := by
    rw [degBellPoly_def, Polynomial.derivative_sum, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ n,
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
    simp only [map_zero, zero_mul, add_zero, pow_zero, mul_one, Polynomial.derivative_C]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.derivative_C_mul]
  have htail :
      ∑ k ∈ Finset.range (n + 1), C (degStirlingSecond lam n (k + 1)) * (X : A[X]) ^ (k + 1) =
      degBellPoly A lam n - C (degStirlingSecond lam n 0) := by
    rw [degBellPoly_def, Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n,
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
    simp only [map_zero, zero_mul, add_zero, pow_zero, mul_one, add_sub_cancel_right]
  have hlam0 :
      C ((n : A) * lam) * (degBellPoly A lam n - C (degStirlingSecond lam n 0)) =
      C ((n : A) * lam) * degBellPoly A lam n := by
    cases n with
    | zero => simp
    | succ n => simp
  rw [hderiv, htail, hlam0, mul_add, add_comm (X * degBellPoly A lam n)]

/-- **Theorem 4 (evaluated form)**:
$\mathrm{Bel}_{n + 1, \lambda}(x) = x(\mathrm{Bel}'_{n, \lambda}(x) + \mathrm{Bel}_{n, \lambda}(x))
- n\lambda\,\mathrm{Bel}_{n, \lambda}(x)$ in $A$. -/
theorem degBell_succ_eq_deriv_add (lam x : A) (n : ℕ) :
    degBell lam x (n + 1) =
      x * ((Polynomial.derivative (degBellPoly A lam n)).eval x + degBell lam x n) -
        (n : A) * lam * degBell lam x n := by
  have h := congrArg (Polynomial.eval x) (degBellPoly_succ_eq_derivative_add lam n)
  simpa only [eval_degBellPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] using h

/-- **Theorem 5**: Binomial polynomial recurrence
$\mathrm{Bel}_{n + 1, \lambda}(X) = X \sum_{m=0}^n \binom{n}{m} (1)_{n - m + 1, \lambda}
\mathrm{Bel}_{m, \lambda}(X)$ in $A[X]$ over any commutative ring $A$. -/
theorem degBellPoly_succ (lam : A) (n : ℕ) :
    degBellPoly A lam (n + 1) =
      X * ∑ m ∈ Finset.range (n + 1),
        C ((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
          degBellPoly A lam m := by
  induction n with
  | zero => simp
  | succ n ih =>
    let c : ℕ → A := fun m ↦ (n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)
    have hderiv : Polynomial.derivative (degBellPoly A lam (n + 1)) =
        (∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) +
          X * ∑ m ∈ Finset.range (n + 1),
            C (c m) * Polynomial.derivative (degBellPoly A lam m) := by
      have h0 := congrArg Polynomial.derivative ih
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_sum] at h0
      refine h0.trans ?_
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦
        Polynomial.derivative_C_mul (c m) (degBellPoly A lam m)
    rw [degBellPoly_succ_eq_derivative_add, hderiv]
    have hmid :
        X * (X * ∑ m ∈ Finset.range (n + 1),
          C (c m) * Polynomial.derivative (degBellPoly A lam m)) =
        X * ∑ m ∈ Finset.range (n + 1),
          C (c m) * (degBellPoly A lam (m + 1) -
            (X - C ((m : A) * lam)) * degBellPoly A lam m) := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := degBellPoly_succ_eq_derivative_add lam m
      have hxm : X * Polynomial.derivative (degBellPoly A lam m) =
          degBellPoly A lam (m + 1) - (X - C ((m : A) * lam)) * degBellPoly A lam m := by
        calc
          X * Polynomial.derivative (degBellPoly A lam m)
              = (X * (Polynomial.derivative (degBellPoly A lam m) + degBellPoly A lam m) -
                  C ((m : A) * lam) * degBellPoly A lam m) -
                (X - C ((m : A) * lam)) * degBellPoly A lam m := by ring
          _ = degBellPoly A lam (m + 1) -
                (X - C ((m : A) * lam)) * degBellPoly A lam m := by rw [← hm]
      calc
        X * (C (c m) * Polynomial.derivative (degBellPoly A lam m)) =
            C (c m) * (X * Polynomial.derivative (degBellPoly A lam m)) := by ring
        _ = C (c m) * (degBellPoly A lam (m + 1) -
              (X - C ((m : A) * lam)) * degBellPoly A lam m) := by rw [hxm]
    rw [mul_add, mul_add, hmid]
    rw [ih]
    have hcomb :
        X * (∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) +
          X * (∑ m ∈ Finset.range (n + 1),
            C (c m) * (degBellPoly A lam (m + 1) -
              (X - C ((m : A) * lam)) * degBellPoly A lam m)) +
          X * (X * ∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) -
          C (((n + 1 : ℕ) : A) * lam) *
            (X * ∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) =
        X * ((∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam (m + 1)) +
          ∑ m ∈ Finset.range (n + 1),
            C ((n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m + 1)) *
              degBellPoly A lam m) := by
      have hxp : X * (X * ∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) =
          X * ∑ m ∈ Finset.range (n + 1), C (c m) * (X * degBellPoly A lam m) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlam_ih : C (((n + 1 : ℕ) : A) * lam) *
          (X * ∑ m ∈ Finset.range (n + 1), C (c m) * degBellPoly A lam m) =
          X * ∑ m ∈ Finset.range (n + 1),
            C (c m * (((n + 1 : ℕ) : A) * lam)) * degBellPoly A lam m := by
        rw [mul_left_comm (C (((n + 1 : ℕ) : A) * lam)), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
      rw [hxp, hlam_ih, ← mul_add, ← mul_add, ← mul_sub]
      congr 1
      have hterm : ∀ m ∈ Finset.range (n + 1),
          C (c m) * degBellPoly A lam m +
            C (c m) * (degBellPoly A lam (m + 1) -
              (X - C ((m : A) * lam)) * degBellPoly A lam m) +
            C (c m) * (X * degBellPoly A lam m) -
            C (c m * (((n + 1 : ℕ) : A) * lam)) * degBellPoly A lam m =
          C (c m) * degBellPoly A lam (m + 1) +
            C ((n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m + 1)) *
              degBellPoly A lam m := by
        intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub_cast :
            ((n + 1 : ℕ) : A) - (m : A) = ((n - m + 1 : ℕ) : A) := by
          push_cast [Nat.cast_sub hmn]; ring
        have hfac :
            c m * (1 + (m : A) * lam - ((n + 1 : ℕ) : A) * lam) =
              (n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m + 1) := by
          have hrw : n + 1 - m + 1 = (n - m + 1) + 1 := by omega
          rw [hrw, degenerateDescFactorial_succ, ← mul_assoc]
          dsimp only [c]
          congr 1
          rw [← hsub_cast]
          ring
        calc
          C (c m) * degBellPoly A lam m +
              C (c m) * (degBellPoly A lam (m + 1) -
                (X - C ((m : A) * lam)) * degBellPoly A lam m) +
              C (c m) * (X * degBellPoly A lam m) -
              C (c m * (((n + 1 : ℕ) : A) * lam)) * degBellPoly A lam m
              = C (c m) * degBellPoly A lam (m + 1) +
                  C (c m * (1 + (m : A) * lam - ((n + 1 : ℕ) : A) * lam)) *
                    degBellPoly A lam m := by
                simp only [map_mul, map_sub, map_add, map_one]; ring
          _ = C (c m) * degBellPoly A lam (m + 1) +
                C ((n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m + 1)) *
                  degBellPoly A lam m := by rw [hfac]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hcomb]
    congr 1
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n,
      Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, Nat.choose_self,
      Nat.sub_self, zero_add, c]
    have hmid_sum :
        (∑ m ∈ Finset.range n,
          C ((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) *
            degBellPoly A lam (m + 1)) +
        ∑ m ∈ Finset.range n,
          C ((n.choose (m + 1) : A) * degenerateDescFactorial lam 1 (n + 1 - (m + 1) + 1)) *
            degBellPoly A lam (m + 1) =
        ∑ m ∈ Finset.range n,
          C (((n + 1).choose (m + 1) : A) * degenerateDescFactorial lam 1 (n + 1 - (m + 1) + 1)) *
            degBellPoly A lam (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hidx : n + 1 - (m + 1) + 1 = n - m + 1 := by omega
      rw [hidx, Nat.choose_succ_succ, Nat.cast_add, add_mul, map_add, add_mul]
    linear_combination hmid_sum

/-- **Theorem 5 (evaluated form)**:
$\mathrm{Bel}_{n + 1, \lambda}(x) = x \sum_{m=0}^n \binom{n}{m} \mathrm{Bel}_{m, \lambda}(x)
(1)_{n - m + 1, \lambda}$ in $A$. -/
theorem degBell_succ (lam x : A) (n : ℕ) :
    degBell lam x (n + 1) =
      x * ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degBell lam x m * degenerateDescFactorial lam 1 (n - m + 1) := by
  have h := congrArg (Polynomial.eval x) (degBellPoly_succ lam n)
  simp only [eval_degBellPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_C] at h
  refine h.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem 2**: Binomial recurrence for degenerate Bell numbers
$\mathrm{Bel}_{n + 1, \lambda} = \sum_{m=0}^n \binom{n}{m} \mathrm{Bel}_{m, \lambda}
(1)_{n - m + 1, \lambda}$ over any commutative ring $A$. -/
theorem degBellNumber_succ (lam : A) (n : ℕ) :
    degBellNumber lam (n + 1) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degBellNumber lam m * degenerateDescFactorial lam 1 (n - m + 1) := by
  simpa [degBellNumber_def] using degBell_succ lam 1 n

/-- **Corollary 7**: For $n \ge 0$,
$X \mathrm{Bel}'_{n, \lambda}(X) = X \sum_{m=0}^{n - 1} \binom{n}{m} (1)_{n + 1 - m, \lambda}
\mathrm{Bel}_{m, \lambda}(X) + n\lambda\,\mathrm{Bel}_{n, \lambda}(X)$ in $A[X]$. -/
theorem X_mul_derivative_degBellPoly (lam : A) (n : ℕ) :
    X * Polynomial.derivative (degBellPoly A lam n) =
      X * ∑ m ∈ Finset.range n,
        C ((n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m)) *
          degBellPoly A lam m +
      C ((n : A) * lam) * degBellPoly A lam n := by
  have h4 := degBellPoly_succ_eq_derivative_add lam n
  have h5 := degBellPoly_succ lam n
  rw [Finset.sum_range_succ] at h5
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, zero_add, degenerateDescFactorial_one,
    mul_one, map_one, one_mul] at h5
  have hidx : ∀ m ∈ Finset.range n, n - m + 1 = n + 1 - m := fun m hm ↦ by
    have := Finset.mem_range.mp hm; omega
  have hsum :
      ∑ m ∈ Finset.range n,
        C ((n.choose m : A) * degenerateDescFactorial lam 1 (n - m + 1)) * degBellPoly A lam m =
      ∑ m ∈ Finset.range n,
        C ((n.choose m : A) * degenerateDescFactorial lam 1 (n + 1 - m)) * degBellPoly A lam m :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hidx m hm]
  rw [hsum] at h5
  linear_combination h5 - h4

private theorem choose_succ_mul_sub_eq_nat (n' m : ℕ) (hm : m ≤ n') :
    (n' + 1).choose m * (n' + 1 - m) = (n' + 1) * n'.choose m := by
  have h1 : (n' + 1).choose m * m.factorial * (n' + 1 - m).factorial = (n' + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hm)
  have h2 : n'.choose m * m.factorial * (n' - m).factorial = n'.factorial :=
    Nat.choose_mul_factorial_mul_factorial hm
  have hpos : 0 < m.factorial * (n' - m).factorial :=
    Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n' - m))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hsub : n' + 1 - m = (n' - m) + 1 := by omega
  calc
    (n' + 1).choose m * (n' + 1 - m) * (m.factorial * (n' - m).factorial)
        = (n' + 1).choose m * m.factorial * ((n' + 1 - m) * (n' - m).factorial) := by ring
    _ = (n' + 1).choose m * m.factorial * (n' + 1 - m).factorial := by
          rw [hsub, Nat.factorial_succ]
    _ = (n' + 1).factorial := h1
    _ = (n' + 1) * (n'.choose m * m.factorial * (n' - m).factorial) := by
          rw [h2, Nat.factorial_succ]
    _ = (n' + 1) * n'.choose m * (m.factorial * (n' - m).factorial) := by ring

/-- **Equation `(29)`**: Polynomial derivative of degenerate Bell polynomials for $n \ge 1$:
$\mathrm{Bel}'_{n, \lambda}(X) = \sum_{m=0}^{n - 1} \binom{n}{m} (1)_{n - m, \lambda}
\mathrm{Bel}_{m, \lambda}(X)$ in $A[X]$. -/
theorem derivative_degBellPoly (lam : A) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (degBellPoly A lam n) =
      ∑ m ∈ Finset.range n,
        C ((n.choose m : A) * degenerateDescFactorial lam 1 (n - m)) * degBellPoly A lam m := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul :
      X * Polynomial.derivative (degBellPoly A lam (n' + 1)) =
      X * ∑ m ∈ Finset.range (n' + 1),
        C (((n' + 1).choose m : A) * degenerateDescFactorial lam 1 (n' + 1 - m)) *
          degBellPoly A lam m := by
    rw [X_mul_derivative_degBellPoly lam (n' + 1), degBellPoly_succ lam n']
    have hscale :
        C (((n' + 1 : ℕ) : A) * lam) *
          (X * ∑ m ∈ Finset.range (n' + 1),
            C ((n'.choose m : A) * degenerateDescFactorial lam 1 (n' - m + 1)) *
              degBellPoly A lam m) =
        X * ∑ m ∈ Finset.range (n' + 1),
          C (((n' + 1 : ℕ) : A) * lam * (n'.choose m : A) *
            degenerateDescFactorial lam 1 (n' + 1 - m)) * degBellPoly A lam m := by
      rw [mul_left_comm (C (((n' + 1 : ℕ) : A) * lam)), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hidx : n' - m + 1 = n' + 1 - m := by omega
      rw [hidx]
      simp only [map_mul]
      ring
    rw [hscale, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsplit : n' + 1 + 1 - m = (n' + 1 - m) + 1 := by omega
    rw [hsplit, degenerateDescFactorial_succ, ← add_mul, ← map_add]
    congr 2
    have hch_nat :
        ((n' + 1).choose m : A) * ((n' + 1 - m : ℕ) : A) =
          ((n' + 1 : ℕ) : A) * (n'.choose m : A) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → A) (choose_succ_mul_sub_eq_nat n' m hmn)
    calc
      ((n' + 1).choose m : A) *
          (degenerateDescFactorial lam 1 (n' + 1 - m) *
            ((1 : A) - ((n' + 1 - m : ℕ) : A) * lam)) +
          ((n' + 1 : ℕ) : A) * lam * (n'.choose m : A) *
            degenerateDescFactorial lam 1 (n' + 1 - m)
          = (((n' + 1).choose m : A) -
              (((n' + 1).choose m : A) * ((n' + 1 - m : ℕ) : A) -
                ((n' + 1 : ℕ) : A) * (n'.choose m : A)) * lam) *
              degenerateDescFactorial lam 1 (n' + 1 - m) := by ring
      _ = ((n' + 1).choose m : A) * degenerateDescFactorial lam 1 (n' + 1 - m) := by
            rw [hch_nat]; ring
  ext k
  simpa [Polynomial.coeff_X_mul] using congrArg (fun p : A[X] ↦ p.coeff (k + 1)) hmul

/-- **Remark 6 (first identity)**:
$\mathrm{Bel}_{n + 1, \lambda}(x) = x \sum_{m=0}^n \binom{n}{m} \mathrm{Bel}_{m, \lambda}(x)
(1)_{n - m, \lambda} (1 - (n - m)\lambda)$. -/
theorem remark6_degBellPoly_decomp (lam x : A) (n : ℕ) :
    degBell lam x (n + 1) =
      x * ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degBell lam x m *
          degenerateDescFactorial lam 1 (n - m) * ((1 : A) - ((n - m : ℕ) : A) * lam) := by
  rw [degBell_succ]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [degenerateDescFactorial_succ]
  ring

/-- **Remark 6 (second identity)**:
$n\,\mathrm{Bel}_{n, \lambda}(x) = x \sum_{m=0}^n \binom{n}{m} (n - m)
\mathrm{Bel}_{m, \lambda}(x) (1)_{n - m, \lambda}$ for all $n \in \mathbb{N}$. -/
theorem nsmul_degBellPoly_eq_sum (lam x : A) (n : ℕ) :
    (n : A) * degBell lam x n =
      x * ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * ((n - m : ℕ) : A) * degBell lam x m *
          degenerateDescFactorial lam 1 (n - m) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [degBell_succ, Finset.sum_range_succ _ (n + 1)]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [mul_left_comm ((n + 1 : ℕ) : A), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : n + 1 - m = (n - m) + 1 := by omega
    have hch :
        ((n + 1).choose m : A) * (((n - m) + 1 : ℕ) : A) =
          ((n + 1 : ℕ) : A) * (n.choose m : A) := by
      rw [← hidx]
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → A) (choose_succ_mul_sub_eq_nat n m hmn)
    rw [hidx]
    calc
      ((n + 1 : ℕ) : A) * ((n.choose m : A) * degBell lam x m *
          degenerateDescFactorial lam 1 (n - m + 1))
          = (((n + 1 : ℕ) : A) * (n.choose m : A)) * degBell lam x m *
              degenerateDescFactorial lam 1 ((n - m) + 1) := by ring
      _ = ((n + 1).choose m : A) * (((n - m) + 1 : ℕ) : A) * degBell lam x m *
            degenerateDescFactorial lam 1 ((n - m) + 1) := by rw [← hch]

end Recurrences

end Papers.arxiv_2108_06260
