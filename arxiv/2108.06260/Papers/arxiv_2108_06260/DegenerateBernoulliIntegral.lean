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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2108_06260.DegenerateBell

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carlitz's Degenerate Bernoulli Numbers and Antiderivatives of Degenerate Bell Polynomials

Formal power-series theory of Carlitz's degenerate Bernoulli numbers $\beta_{n, \lambda}$ defined
by $\frac{t}{e_\lambda(t) - 1} = \sum_{n=0}^\infty \beta_{n, \lambda} \frac{t^n}{n!}$, their
recurrence relations, low-order evaluations, classical $\lambda \to 0$ limit
$\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$, and Theorem 9 giving the polynomial antiderivative
and definite integral $\int_0^x \mathrm{Bel}_{n, \lambda}(t)\,dt$.

## Main declarations

- `Papers.arxiv_2108_06260.degExpShiftSeries`,
  `Papers.arxiv_2108_06260.degBernoulliSeries`,
  `Papers.arxiv_2108_06260.degBernoulliSeries_mul_degExp_sub_one`: formal exponential generating
  series for $(e_\lambda(X) - 1) / X$ and Carlitz's degenerate Bernoulli numbers (Equation `(3)`).
- `Papers.arxiv_2108_06260.degBernoulli`,
  `Papers.arxiv_2108_06260.sum_choose_degBernoulli`,
  `Papers.arxiv_2108_06260.degBernoulli_succ`: Carlitz's degenerate Bernoulli numbers
  $\beta_{n, \lambda}$ and their binomial recurrence.
- `Papers.arxiv_2108_06260.degBernoulli_zero_left`,
  `Papers.arxiv_2108_06260.tendsto_degBernoulli_zero`: specialization at $\lambda = 0$ and
  classical limit $\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$ (Equation `(4)`).
- `Papers.arxiv_2108_06260.degBellAntiderivPoly`,
  `Papers.arxiv_2108_06260.derivative_degBellAntiderivPoly`,
  `Papers.arxiv_2108_06260.integral_degBell`: Theorem 9 polynomial antiderivative and definite
  integral $\int_0^x \mathrm{Bel}_{n, \lambda}(t)\,dt = \frac{1}{n + 1} \sum_{k=1}^{n+1}
  \binom{n+1}{k} \beta_{n + 1 - k, \lambda} \mathrm{Bel}_{k, \lambda}(x)$.
- `Papers.arxiv_2108_06260.exists_degBernoulli_integral_witness`: concrete non-vacuity and
  $\lambda$-separation witness on $\mathbb{Q}$ and $\mathbb{R}$.

## Source correspondence

Source file: `main.tex`:

- Equations `(3)`--`(4)` (`main.tex:95--102`): `degBernoulliSeries`,
  `degBernoulliSeries_mul_degExp_sub_one`, `degBernoulli`, `degBernoulli_zero_left`,
  `tendsto_degBernoulli_zero`.
- Equations `(36)`--`(37)` and Theorem 9 (`main.tex:341--361`): `degBellAntiderivPoly`,
  `derivative_degBellAntiderivPoly`, `eval_zero_degBellAntiderivPoly`, `integral_degBell`.

## Formalization Notes

None in this module. (Equation `(36)` and Theorem 9 in `main.tex:343, 358` write
$\int_0^x \mathrm{Bel}_{n, \lambda}(x)\,dx$ reusing $x$ as both integration variable and upper
limit; `integral_degBell` uses a distinct bound variable $t$.)
-/

@[expose] public section

open Finset Polynomial Filter
open scoped Topology PowerSeries

namespace Papers.arxiv_2108_06260

/-! ### Carlitz's degenerate Bernoulli numbers and generating series -/

section DegenerateBernoulli

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal power series
$\frac{e_\lambda(X) - 1}{X} = \sum_{n=0}^{\infty} \frac{(1)_{n + 1, \lambda}}{(n + 1)!} X^n
\in R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degExpShiftSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1)

/-- Unfolding identity for `degExpShiftSeries`. -/
theorem degExpShiftSeries_def (lam : R) :
    degExpShiftSeries R lam =
      PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1) :=
  rfl

@[simp, grind =] theorem coeff_degExpShiftSeries (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degExpShiftSeries R lam) =
      ((n + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (n + 1) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_degExpShiftSeries (lam : R) :
    PowerSeries.constantCoeff (degExpShiftSeries R lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpShiftSeries]
  simp

/-- Invertibility of `degExpShiftSeries R lam` in $R\llbracket X \rrbracket$. -/
theorem isUnit_degExpShiftSeries (lam : R) :
    IsUnit (degExpShiftSeries R lam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_degExpShiftSeries]; exact isUnit_one)

/-- Formal exponential generating series of Carlitz's degenerate Bernoulli numbers
$\sum_{n=0}^{\infty} \beta_{n, \lambda} \frac{X^n}{n!} =
\left(\frac{e_\lambda(X) - 1}{X}\right)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def degBernoulliSeries (lam : R) : R⟦X⟧ :=
  ↑(isUnit_degExpShiftSeries R lam).unit⁻¹

/-- Unfolding identity for `degBernoulliSeries`. -/
theorem degBernoulliSeries_def (lam : R) :
    degBernoulliSeries R lam = ↑(isUnit_degExpShiftSeries R lam).unit⁻¹ := rfl

variable {R}

/-- Factorization $X \cdot \frac{e_\lambda(X) - 1}{X} = e_\lambda(X) - 1$ in
$R\llbracket X \rrbracket$. -/
theorem X_mul_degExpShiftSeries (lam : R) :
    PowerSeries.X * degExpShiftSeries R lam = PowerSeries.degExp lam 1 - 1 := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_degExp, map_one,
      sub_self]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_degExpShiftSeries, map_sub, PowerSeries.coeff_degExp,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
      sub_zero]

/-- Two-sided inverse identity `degBernoulliSeries R lam * degExpShiftSeries R lam = 1`. -/
theorem degBernoulliSeries_mul_degExpShiftSeries (lam : R) :
    degBernoulliSeries R lam * degExpShiftSeries R lam = 1 :=
  (isUnit_degExpShiftSeries R lam).val_inv_mul

/-- Two-sided inverse identity `degExpShiftSeries R lam * degBernoulliSeries R lam = 1`. -/
theorem degExpShiftSeries_mul_degBernoulliSeries (lam : R) :
    degExpShiftSeries R lam * degBernoulliSeries R lam = 1 :=
  (isUnit_degExpShiftSeries R lam).mul_val_inv

/-- **Equation `(3)` (formal generating function)**:
$\left(\sum_{n=0}^{\infty} \beta_{n, \lambda} \frac{X^n}{n!}\right) (e_\lambda(X) - 1) = X$ in
$R\llbracket X \rrbracket$. -/
theorem degBernoulliSeries_mul_degExp_sub_one (lam : R) :
    degBernoulliSeries R lam * (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  rw [← X_mul_degExpShiftSeries, mul_comm PowerSeries.X, ← mul_assoc,
    degBernoulliSeries_mul_degExpShiftSeries, one_mul]

/-- Carlitz's $n$-th degenerate Bernoulli number $\beta_{n, \lambda}$ over a commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def degBernoulli (lam : R) (n : ℕ) : R :=
  (n.factorial : ℚ) • PowerSeries.coeff n (degBernoulliSeries R lam)

/-- Unfolding identity for `degBernoulli`. -/
theorem degBernoulli_def (lam : R) (n : ℕ) :
    degBernoulli lam n = (n.factorial : ℚ) • PowerSeries.coeff n (degBernoulliSeries R lam) :=
  rfl

/-- Coefficient recovery $\frac{\beta_{n, \lambda}}{n!} = [X^n] \text{degBernoulliSeries}$. -/
@[simp, grind =] theorem inv_factorial_smul_degBernoulli (lam : R) (n : ℕ) :
    (n.factorial : ℚ)⁻¹ • degBernoulli lam n = PowerSeries.coeff n (degBernoulliSeries R lam) := by
  rw [degBernoulli_def, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_smul]

/-- Base value $\beta_{0, \lambda} = 1$. -/
@[simp, grind =] theorem degBernoulli_zero (lam : R) : degBernoulli lam 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (degBernoulliSeries_mul_degExpShiftSeries lam)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_degExpShiftSeries, PowerSeries.coeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    degenerateDescFactorial_one, mul_one] at h
  rw [degBernoulli_def, h]
  simp

private lemma factorial_mul_choose_mul_inv_factorial_succ {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * ((n - k + 1).factorial : ℚ)⁻¹) =
      ((n + 1).choose k : ℚ) * ((n + 1 : ℚ)⁻¹) := by
  have hch : ((n + 1).choose k : ℚ) * (k.factorial : ℚ) * ((n - k + 1).factorial : ℚ) =
      (n + 1 : ℚ) * (n.factorial : ℚ) := by
    have hnat : (n + 1).choose k * k.factorial * (n - k + 1).factorial =
        (n + 1) * n.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hk)
      have hidx : n + 1 - k = n - k + 1 := by omega
      rwa [hidx, Nat.factorial_succ] at h
    exact_mod_cast hnat
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k + 1))
  have hn10 : ((n + 1 : ℚ)) ≠ 0 := by positivity
  field_simp [hk0, hnk0, hn10]
  linarith [hch]

/-- Orthogonality / defining recurrence identity for Carlitz's degenerate Bernoulli numbers:
$\sum_{k=0}^n \binom{n + 1}{k} (1)_{n + 1 - k, \lambda} \beta_{k, \lambda} =
\begin{cases} 1 & n = 0, \\ 0 & n \ge 1. \end{cases}$ -/
theorem sum_choose_degBernoulli (lam : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
        degBernoulli lam k) = if n = 0 then 1 else 0 := by
  have h := congrArg (fun p : R⟦X⟧ ↦ (n + 1 : ℚ) • ((n.factorial : ℚ) • PowerSeries.coeff n p))
    (degBernoulliSeries_mul_degExpShiftSeries lam)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.smul_sum, Finset.smul_sum] at h
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (n + 1 : ℚ) • ((n.factorial : ℚ) •
          (PowerSeries.coeff k (degBernoulliSeries R lam) *
            PowerSeries.coeff (n - k) (degExpShiftSeries R lam)))) =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
          degBernoulli lam k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← inv_factorial_smul_degBernoulli, coeff_degExpShiftSeries, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have hq : algebraMap ℚ R ((n + 1 : ℚ) * ((n.factorial : ℚ) *
        ((k.factorial : ℚ)⁻¹ * ((n - k + 1).factorial : ℚ)⁻¹))) =
        ((n + 1).choose k : R) := by
      rw [factorial_mul_choose_mul_inv_factorial_succ hkn]
      have hn10 : ((n + 1 : ℚ)) ≠ 0 := by positivity
      have hrat : (n + 1 : ℚ) * (((n + 1).choose k : ℚ) * (n + 1 : ℚ)⁻¹) =
          ((n + 1).choose k : ℚ) := by
        rw [mul_comm (n + 1 : ℚ), mul_assoc, inv_mul_cancel₀ hn10, mul_one]
      rw [hrat, map_natCast]
    have hidx : n - k + 1 = n + 1 - k := by omega
    rw [hidx]
    calc
      algebraMap ℚ R (n + 1 : ℚ) * (algebraMap ℚ R (n.factorial : ℚ) *
          (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degBernoulli lam k *
            (algebraMap ℚ R ((n + 1 - k).factorial : ℚ)⁻¹ *
              degenerateDescFactorial lam 1 (n + 1 - k))))
          = algebraMap ℚ R ((n + 1 : ℚ) * ((n.factorial : ℚ) *
              ((k.factorial : ℚ)⁻¹ * ((n + 1 - k).factorial : ℚ)⁻¹))) *
              degenerateDescFactorial lam 1 (n + 1 - k) * degBernoulli lam k := by
            simp only [map_mul]; ring
      _ = ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
            degBernoulli lam k := by rw [← hidx, hq]
  rw [hsum] at h
  refine h.trans ?_
  cases n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n => simp [PowerSeries.coeff_one]

/-- Recursive formula for Carlitz's degenerate Bernoulli numbers ($n \ge 1$):
$\beta_{n, \lambda} = -\frac{1}{n + 1} \sum_{k=0}^{n - 1} \binom{n + 1}{k}
(1)_{n + 1 - k, \lambda} \beta_{k, \lambda}$. -/
theorem degBernoulli_succ (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degBernoulli lam n =
      -((n + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.range n,
        ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
          degBernoulli lam k := by
  have h := sum_choose_degBernoulli lam n
  have hch_n : ((n + 1).choose n : R) = algebraMap ℚ R (n + 1 : ℚ) := by
    simp
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), Finset.sum_range_succ,
    hch_n, Nat.add_sub_cancel_left, degenerateDescFactorial_succ,
    degenerateDescFactorial_zero, map_add, map_natCast, map_one] at h
  simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one] at h
  have hne : ((n + 1 : ℚ)) ≠ 0 := by positivity
  have h1 : ((n + 1 : ℚ)) • degBernoulli lam n =
      -∑ k ∈ Finset.range n,
        ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
          degBernoulli lam k := by
    rw [Algebra.smul_def, map_add, map_natCast, map_one]
    linear_combination h
  calc
    degBernoulli lam n = ((n + 1 : ℚ)⁻¹ * (n + 1 : ℚ)) • degBernoulli lam n := by
      rw [inv_mul_cancel₀ hne, one_smul]
    _ = ((n + 1 : ℚ)⁻¹) • (((n + 1 : ℚ)) • degBernoulli lam n) := by rw [smul_smul]
    _ = -((n + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.range n,
          ((n + 1).choose k : R) * degenerateDescFactorial lam 1 (n + 1 - k) *
            degBernoulli lam k := by
      rw [h1, smul_neg, neg_smul]

/-- Explicit degree-1 evaluation $\beta_{1, \lambda} = \frac{\lambda - 1}{2}$. -/
theorem degBernoulli_one (lam : R) : degBernoulli lam 1 = (2 : ℚ)⁻¹ • (lam - 1) := by
  rw [degBernoulli_succ lam le_rfl, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, degBernoulli_zero, mul_one]
  rw [degenerateDescFactorial_two, Algebra.smul_def, Algebra.smul_def]
  have hq : algebraMap ℚ R (-(1 + 1 : ℚ)⁻¹) = -algebraMap ℚ R (2 : ℚ)⁻¹ := by norm_num
  rw [hq]
  ring

/-- Explicit degree-2 evaluation $\beta_{2, \lambda} = \frac{1 - \lambda^2}{6}$. -/
theorem degBernoulli_two (lam : R) : degBernoulli lam 2 = (6 : ℚ)⁻¹ • (1 - lam ^ 2) := by
  rw [degBernoulli_succ lam (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  have h30 : ((3 : ℕ).choose 0 : R) = 1 := by norm_num
  have h31 : ((3 : ℕ).choose 1 : R) = 3 := by norm_num
  have hf3 : degenerateDescFactorial lam 1 3 = 1 * (1 - lam) * (1 - 2 * lam) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two]
    push_cast; ring
  rw [h30, h31, hf3, degenerateDescFactorial_two, degBernoulli_zero, degBernoulli_one]
  simp only [Algebra.smul_def]
  have hq1 : algebraMap ℚ R (-(2 + 1 : ℚ)⁻¹) = (-2 : R) * algebraMap ℚ R (6 : ℚ)⁻¹ := by
    have : (-(2 + 1 : ℚ)⁻¹) = (-2 : ℚ) * (6 : ℚ)⁻¹ := by norm_num
    rw [this, map_mul, map_neg, map_ofNat]
  have hq2 : algebraMap ℚ R (-(2 + 1 : ℚ)⁻¹) * (3 * algebraMap ℚ R (2 : ℚ)⁻¹) =
      (-3 : R) * algebraMap ℚ R (6 : ℚ)⁻¹ := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul, ← map_mul]
    have : (-(2 + 1 : ℚ)⁻¹) * (3 * (2 : ℚ)⁻¹) = (-3 : ℚ) * (6 : ℚ)⁻¹ := by norm_num
    rw [this, map_mul, map_neg, map_ofNat]
  calc
    algebraMap ℚ R (-(2 + 1 : ℚ)⁻¹) *
        (1 * (1 * (1 - lam) * (1 - 2 * lam)) * 1 +
          3 * (1 * (1 - lam)) * (algebraMap ℚ R (2 : ℚ)⁻¹ * (lam - 1)))
        = algebraMap ℚ R (-(2 + 1 : ℚ)⁻¹) * ((1 - lam) * (1 - 2 * lam)) +
            (algebraMap ℚ R (-(2 + 1 : ℚ)⁻¹) * (3 * algebraMap ℚ R (2 : ℚ)⁻¹)) *
              ((1 - lam) * (lam - 1)) := by ring
    _ = ((-2 : R) * algebraMap ℚ R (6 : ℚ)⁻¹) * ((1 - lam) * (1 - 2 * lam)) +
          ((-3 : R) * algebraMap ℚ R (6 : ℚ)⁻¹) * ((1 - lam) * (lam - 1)) := by
          rw [hq2, hq1]
    _ = algebraMap ℚ R (6 : ℚ)⁻¹ * (1 - lam ^ 2) := by ring

/-- Specialization at $\lambda = 0$: $\beta_{n, 0} = B_n$ recovers the ordinary Bernoulli
numbers. -/
@[simp, grind =] theorem degBernoulli_zero_left (n : ℕ) :
    degBernoulli (0 : R) n = algebraMap ℚ R (bernoulli n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [degBernoulli_succ (0 : R) (Nat.succ_pos n)]
      have hspec := bernoulli_spec' (n + 1)
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero n),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hspec
      simp only [Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
        div_one, one_mul] at hspec
      have hsum_eq :
          (∑ k ∈ Finset.range (n + 1),
            ((n + 1 + 1).choose k : R) * degenerateDescFactorial (0 : R) 1 (n + 1 + 1 - k) *
              degBernoulli (0 : R) k) =
          algebraMap ℚ R ((n + 1 + 1 : ℚ) *
            ∑ k ∈ Finset.range (n + 1),
              (((n + 1).choose k : ℚ) / ((n + 1 + 1 - k : ℕ) : ℚ) * bernoulli k)) := by
        rw [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [degenerateDescFactorial_zero_left, one_pow, mul_one, ih k (Nat.lt_succ_of_le hkn),
          ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
        congr 1
        have hch : ((n + 1 + 1).choose k : ℚ) * ((n + 1 + 1 - k : ℕ) : ℚ) =
            ((n + 1 + 1 : ℚ)) * ((n + 1).choose k : ℚ) := by
          have h1 : (n + 1 + 1).choose k * k.factorial * (n + 1 + 1 - k).factorial =
              (n + 1 + 1).factorial :=
            Nat.choose_mul_factorial_mul_factorial (by omega)
          have h2 : (n + 1).choose k * k.factorial * (n + 1 - k).factorial = (n + 1).factorial :=
            Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkn)
          have hsub : n + 1 + 1 - k = (n + 1 - k) + 1 := by omega
          rw [hsub, Nat.factorial_succ] at h1
          rw [Nat.factorial_succ (n + 1)] at h1
          have hpos : 0 < k.factorial * (n + 1 - k).factorial :=
            Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n + 1 - k))
          have hnat : (n + 1 + 1).choose k * (n + 1 + 1 - k) = (n + 1 + 1) * (n + 1).choose k := by
            refine Nat.eq_of_mul_eq_mul_right hpos ?_
            calc
              (n + 1 + 1).choose k * (n + 1 + 1 - k) * (k.factorial * (n + 1 - k).factorial)
                  = (n + 1 + 1).choose k * k.factorial *
                      ((n + 1 - k + 1) * (n + 1 - k).factorial) := by
                    rw [hsub]; ring
              _ = (n + 1 + 1) * ((n + 1).choose k * k.factorial * (n + 1 - k).factorial) := by
                    rw [h1, h2]
              _ = (n + 1 + 1) * (n + 1).choose k * (k.factorial * (n + 1 - k).factorial) := by
                    ring
          exact_mod_cast hnat
        have hden0 : ((n + 1 + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc
          ((n + 1 + 1).choose k : ℚ) * bernoulli k
              = (((n + 1 + 1).choose k : ℚ) * ((n + 1 + 1 - k : ℕ) : ℚ)) * bernoulli k /
                  ((n + 1 + 1 - k : ℕ) : ℚ) := by
                rw [mul_assoc, mul_comm (((n + 1 + 1 - k : ℕ) : ℚ)), ← mul_assoc,
                  mul_div_cancel_right₀ _ hden0]
          _ = ((n + 1 + 1 : ℚ) * ((n + 1).choose k : ℚ)) * bernoulli k /
                ((n + 1 + 1 - k : ℕ) : ℚ) := by rw [hch]
          _ = (n + 1 + 1 : ℚ) *
                (((n + 1).choose k : ℚ) / ((n + 1 + 1 - k : ℕ) : ℚ) * bernoulli k) := by ring
      rw [hsum_eq, Algebra.smul_def, ← map_mul]
      congr 1
      have hne : ((n + 1 + 1 : ℚ)) ≠ 0 := by positivity
      have hcast : ((n.succ : ℚ) + 1) = (n + 1 + 1 : ℚ) := by push_cast; ring
      rw [hcast, neg_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have hsum_den :
          (∑ k ∈ Finset.range (n + 1),
            (((n + 1).choose k : ℚ) / ((n + 1 + 1 - k : ℕ) : ℚ) * bernoulli k)) =
          ∑ k ∈ Finset.range (n + 1),
            (((k + (n + 1 - k)).choose (n + 1 - k) : ℚ) / (((n + 1 - k : ℕ) : ℚ) + 1) *
              bernoulli k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hadd : k + (n + 1 - k) = n + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le hkn)
        have hden : ((n + 1 + 1 - k : ℕ) : ℚ) = ((n + 1 - k : ℕ) : ℚ) + 1 := by
          have hsub1 : n + 1 + 1 - k = (n + 1 - k) + 1 := by omega
          rw [hsub1, Nat.cast_add, Nat.cast_one]
        rw [hadd, Nat.choose_symm (Nat.le_succ_of_le hkn), hden]
      rw [hsum_den]
      linear_combination -(hspec : _)

/-- **Equation `(4)`**: Classical limit $\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$ on
$\mathbb{R}$. -/
theorem tendsto_degBernoulli_zero (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degBernoulli lam n) (𝓝 0) (𝓝 (bernoulli n : ℝ)) := by
  have hcont : ∀ m : ℕ, Continuous (fun lam : ℝ ↦ degBernoulli lam m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero =>
        simp only [degBernoulli_zero]
        exact continuous_const
      | succ m =>
        have heq : (fun lam : ℝ ↦ degBernoulli lam (m + 1)) = fun lam : ℝ ↦
            -((m + 1 + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.range (m + 1),
              ((m + 1 + 1).choose k : ℝ) * degenerateDescFactorial lam 1 (m + 1 + 1 - k) *
                degBernoulli lam k := by
          ext lam
          have hs := degBernoulli_succ lam (Nat.succ_pos m)
          simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hs
        rw [heq]
        refine Continuous.smul (f := fun _ : ℝ ↦ -((m + 1 + 1 : ℚ)⁻¹)) continuous_const ?_
        have hsum_cont : ∀ s : Finset ℕ, (∀ k ∈ s, k < m + 1) →
            Continuous (fun lam : ℝ ↦ ∑ k ∈ s,
              ((m + 1 + 1).choose k : ℝ) * degenerateDescFactorial lam 1 (m + 1 + 1 - k) *
                degBernoulli lam k) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            simp only [Finset.sum_empty]
            exact continuous_const
          | @insert a s ha ihs =>
            intro hs
            simp only [Finset.sum_insert ha]
            have ha_lt : a < m + 1 := hs a (Finset.mem_insert_self a s)
            have hfac : Continuous (fun lam : ℝ ↦
                degenerateDescFactorial lam 1 (m + 1 + 1 - a)) := by
              simp only [degenerateDescFactorial_def]
              fun_prop
            exact ((continuous_const.mul hfac).mul (ih a ha_lt)).add
              (ihs fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
        exact hsum_cont _ fun _ hk ↦ Finset.mem_range.mp hk
  simpa using (hcont n).tendsto 0

end DegenerateBernoulli

/-! ### Theorem 9: Polynomial antiderivative and definite integral of degenerate Bell polynomials -/

section Theorem9

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The explicit polynomial antiderivative of $\mathrm{Bel}_{n, \lambda}(X)$ in $R[X]$:
$P_{n, \lambda}(X) = \frac{1}{n + 1} \sum_{k=1}^{n + 1} \binom{n + 1}{k}
\beta_{n + 1 - k, \lambda} \mathrm{Bel}_{k, \lambda}(X)$. -/
noncomputable def degBellAntiderivPoly (lam : R) (n : ℕ) : R[X] :=
  ((n + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.Icc 1 (n + 1),
    C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k)) * degBellPoly R lam k

/-- Unfolding identity for `degBellAntiderivPoly`. -/
theorem degBellAntiderivPoly_def (lam : R) (n : ℕ) :
    degBellAntiderivPoly R lam n =
      ((n + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.Icc 1 (n + 1),
        C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k)) * degBellPoly R lam k :=
  rfl

variable {R}

/-- Vanishing at the origin: $P_{n, \lambda}(0) = 0$. -/
@[simp] theorem eval_zero_degBellAntiderivPoly (lam : R) (n : ℕ) :
    (degBellAntiderivPoly R lam n).eval 0 = 0 := by
  rw [degBellAntiderivPoly_def, Polynomial.eval_smul, Polynomial.eval_finsetSum]
  have hzero : ∀ k ∈ Finset.Icc 1 (n + 1),
      (C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k)) *
        degBellPoly R lam k).eval 0 = 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_degBellPoly, degBell_zero_arg,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0, mul_zero]
  rw [Finset.sum_eq_zero hzero, smul_zero]

private lemma choose_succ_mul_choose_eq (n m j : ℕ) (hmn : m ≤ n) (hjm : j ≤ n - m) :
    (n + 1).choose (n + 1 - j) * (n + 1 - j).choose m =
      ((n + 1).choose m) * (n - m + 1).choose j := by
  have h1 : (n + 1).choose (n + 1 - j) * (n + 1 - j).factorial * j.factorial =
      (n + 1).factorial := by
    have hsub : n + 1 - (n + 1 - j) = j := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 - j ≤ n + 1)
  have h2 : (n + 1 - j).choose m * m.factorial * (n + 1 - j - m).factorial =
      (n + 1 - j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + 1 - j)
  have h3 : (n + 1).choose m * m.factorial * (n - m + 1).factorial = (n + 1).factorial := by
    have hsub : n + 1 - m = n - m + 1 := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + 1)
  have h4 : (n - m + 1).choose j * j.factorial * (n - m + 1 - j).factorial =
      (n - m + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n - m + 1)
  have hpos :
      0 < m.factorial * j.factorial * (n - m + 1).factorial * (n - m + 1 - j).factorial := by
    positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hidx1 : n + 1 - j - m = n - m + 1 - j := by omega
  rw [hidx1] at h2
  calc
    (n + 1).choose (n + 1 - j) * (n + 1 - j).choose m *
        (m.factorial * j.factorial * (n - m + 1).factorial * (n - m + 1 - j).factorial)
        = (n + 1).choose (n + 1 - j) *
            ((n + 1 - j).choose m * m.factorial * (n - m + 1 - j).factorial) *
            j.factorial * (n - m + 1).factorial := by ring
    _ = ((n + 1).choose (n + 1 - j) * (n + 1 - j).factorial * j.factorial) *
          (n - m + 1).factorial := by rw [h2]
    _ = (n + 1).factorial * (n - m + 1).factorial := by rw [h1]
    _ = ((n + 1).choose m * m.factorial * (n - m + 1).factorial) * (n - m + 1).factorial := by
          rw [h3]
    _ = ((n + 1).choose m * m.factorial * (n - m + 1).factorial) *
          ((n - m + 1).choose j * j.factorial * (n - m + 1 - j).factorial) := by rw [h4]
    _ = (n + 1).choose m * (n - m + 1).choose j *
          (m.factorial * j.factorial * (n - m + 1).factorial * (n - m + 1 - j).factorial) := by ring

/-- **Theorem 9 (polynomial derivative verification)**:
$\frac{d}{dX} P_{n, \lambda}(X) = \mathrm{Bel}_{n, \lambda}(X)$ in $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem derivative_degBellAntiderivPoly (lam : R) (n : ℕ) :
    Polynomial.derivative (degBellAntiderivPoly R lam n) = degBellPoly R lam n := by
  rw [degBellAntiderivPoly_def, Polynomial.derivative_smul, Polynomial.derivative_sum]
  have hderiv_k : ∀ k ∈ Finset.Icc 1 (n + 1),
      Polynomial.derivative
        (C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k)) * degBellPoly R lam k) =
      ∑ m ∈ Finset.range (n + 1),
        if m < k then
          C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
            ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))) * degBellPoly R lam m
        else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
    rw [Polynomial.derivative_C_mul, derivative_degBellPoly lam hk1, Finset.mul_sum,
      ← Finset.sum_subset (s₁ := Finset.range k) (s₂ := Finset.range (n + 1))
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun m _ hmk ↦ by
          rw [Finset.mem_range] at hmk
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hmk)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hm) h, ← mul_assoc, ← map_mul]
  rw [Finset.sum_congr rfl hderiv_k, Finset.sum_comm, Finset.smul_sum]
  have hterm_m : ∀ m ∈ Finset.range (n + 1),
      ((n + 1 : ℚ)⁻¹) • ∑ k ∈ Finset.Icc 1 (n + 1),
        (if m < k then
          C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
            ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))) * degBellPoly R lam m
        else 0) =
      if m = n then degBellPoly R lam n else 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hbij :
        (∑ k ∈ Finset.Icc 1 (n + 1),
          if m < k then
            C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
              ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))) * degBellPoly R lam m
          else 0) =
        C (((n + 1).choose m : R) *
          ∑ j ∈ Finset.range (n - m + 1),
            ((n - m + 1).choose j : R) * degenerateDescFactorial lam 1 (n - m + 1 - j) *
              degBernoulli lam j) * degBellPoly R lam m := by
      have hsub :
          (∑ k ∈ Finset.Icc 1 (n + 1),
            if m < k then
              C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
                ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))) * degBellPoly R lam m
            else 0) =
          ∑ k ∈ Finset.Icc (m + 1) (n + 1),
            C (((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
              ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))) *
              degBellPoly R lam m := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc (m + 1) (n + 1)) (s₂ := Finset.Icc 1 (n + 1))
          (fun k hk ↦ Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
          (fun k hk hnot ↦ by
            rw [Finset.mem_Icc] at hk hnot
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkgt : m < k := by have := (Finset.mem_Icc.mp hk).1; omega
        exact ite_eq_left_iff.mpr fun h ↦ absurd hkgt h
      rw [hsub, map_mul, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hidx1 : n + 1 - (n + 1 - k) = k := by omega
        have hidx2 : n - m + 1 - (n + 1 - k) = k - m := by omega
        have hch : ((n + 1).choose k : R) * (k.choose m : R) =
            ((n + 1).choose m : R) * ((n - m + 1).choose (n + 1 - k) : R) := by
          have hnat := choose_succ_mul_choose_eq n m (n + 1 - k) hmn (by omega)
          rw [hidx1] at hnat
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hnat
        rw [hidx2, ← mul_assoc (Polynomial.C ((n + 1).choose m : R))]
        congr 1
        rw [← map_mul]
        congr 1
        calc
          ((n + 1).choose k : R) * degBernoulli lam (n + 1 - k) *
              ((k.choose m : R) * degenerateDescFactorial lam 1 (k - m))
              = (((n + 1).choose k : R) * (k.choose m : R)) *
                  degenerateDescFactorial lam 1 (k - m) * degBernoulli lam (n + 1 - k) := by ring
          _ = ((n + 1).choose m : R) *
                (((n - m + 1).choose (n + 1 - k) : R) *
                  degenerateDescFactorial lam 1 (k - m) * degBernoulli lam (n + 1 - k)) := by
              rw [hch]; ring
    rw [hbij, sum_choose_degBernoulli]
    by_cases hmn_eq : m = n
    · subst hmn_eq
      rw [Nat.sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.choose_succ_self_right, mul_one,
        Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R R[X], Polynomial.algebraMap_eq,
        ← mul_assoc, ← Polynomial.C_mul, ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
        Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity : ((m : ℚ) + 1) ≠ 0),
        map_one, Polynomial.C_1, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hmn_eq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmn_eq, mul_zero, map_zero, zero_mul, smul_zero]
  rw [Finset.sum_congr rfl hterm_m, Finset.sum_ite_eq']
  simp

/-- **Theorem 9 (definite integral of degenerate Bell polynomials)**:
For all $\lambda, x \in \mathbb{R}$ and $n \in \mathbb{N}$,
$\int_0^x \mathrm{Bel}_{n, \lambda}(t)\,dt = \frac{1}{n + 1} \sum_{k=1}^{n + 1} \binom{n + 1}{k}
\beta_{n + 1 - k, \lambda} \mathrm{Bel}_{k, \lambda}(x)$. -/
theorem integral_degBell (lam x : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..x, degBell lam t n =
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * degBernoulli lam (n + 1 - k) * degBell lam x k := by
  let P := degBellAntiderivPoly ℝ lam n
  have hderiv :
      ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun s : ℝ ↦ P.eval s) (degBell lam t n) t := by
    intro t _
    have hp := P.hasDerivAt t
    rw [derivative_degBellAntiderivPoly, eval_degBellPoly] at hp
    exact hp
  have hint : IntervalIntegrable (fun t : ℝ ↦ degBell lam t n) MeasureTheory.volume 0 x := by
    have hcont : Continuous (fun t : ℝ ↦ degBell lam t n) := by
      simp only [degBell_def]
      fun_prop
    exact hcont.intervalIntegrable 0 x
  have halg : (algebraMap ℚ ℝ[X]) ((n + 1 : ℚ)⁻¹) = Polynomial.C (((n + 1 : ℝ))⁻¹) := by
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, eval_zero_degBellAntiderivPoly,
    sub_zero]
  simp only [P, degBellAntiderivPoly_def, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, eval_degBellPoly, Algebra.smul_def, halg]

end Theorem9

/-! ### Non-vacuity and separation witness -/

/-- Non-vacuity and $\lambda$-separation witness on $\mathbb{Q}$ and $\mathbb{R}$ for Carlitz's
degenerate Bernoulli numbers and Theorem 9: exhibits $\beta_{1, 2} = 1/2 \ne -1/2 = B_1$,
$\beta_{2, 2} = -1/2 \ne 1/6 = B_2$, and $\int_0^3 \mathrm{Bel}_{1, 2}(t)\,dt = 9/2$. -/
theorem exists_degBernoulli_integral_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degBernoulli (2 : ℚ) 1 = 1 / 2 ∧
      degBernoulli (0 : ℚ) 1 = -1 / 2 ∧
      degBernoulli (2 : ℚ) 2 = -1 / 2 ∧
      degBernoulli (0 : ℚ) 2 = 1 / 6 ∧
      ∫ t in (0 : ℝ)..3, degBell (2 : ℝ) t 1 = 9 / 2 := by
  have hb1_2 : degBernoulli (2 : ℚ) 1 = 1 / 2 := by
    rw [degBernoulli_one]; norm_num [Algebra.smul_def]
  have hb1_0 : degBernoulli (0 : ℚ) 1 = -1 / 2 := by
    rw [degBernoulli_one]; norm_num [Algebra.smul_def]
  have hb2_2 : degBernoulli (2 : ℚ) 2 = -1 / 2 := by
    rw [degBernoulli_two]; norm_num [Algebra.smul_def]
  have hb2_0 : degBernoulli (0 : ℚ) 2 = 1 / 6 := by
    rw [degBernoulli_two]; norm_num [Algebra.smul_def]
  have hint : ∫ t in (0 : ℝ)..3, degBell (2 : ℝ) t 1 = 9 / 2 := by
    rw [integral_degBell]
    have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.sub_self, degBernoulli_zero, degBell_one, degBell_two]
    rw [degBernoulli_one]
    norm_num [Algebra.smul_def]
  exact ⟨inferInstance, inferInstance, hb1_2, hb1_0, hb2_2, hb2_0, hint⟩

end Papers.arxiv_2108_06260
