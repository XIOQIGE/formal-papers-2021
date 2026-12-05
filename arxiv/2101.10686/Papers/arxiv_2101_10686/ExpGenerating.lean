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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2101_10686.StirlingQ

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exponential Generating Series of $\arcsin$ and $\mathrm{arcsinh}$

This module proves the foundational exponential generating power series on $|t| < 1$ used in
Sections 2 and 5 of Guo–Lim–Qi (`arXiv:2101.10686v8`) (Hansen (10.49.32), (10.49.33), (10.49.35)
and Borwein–Chamberland (2.7)):

1. $\displaystyle e^{2 a \mathrm{arcsinh} t} = \sum_{n=0}^{\infty} b_n(a) \frac{t^n}{n!}$,
2. $\displaystyle e^{2 a \arcsin t} = \sum_{n=0}^{\infty} b_n^{\mathrm{sin}}(a) \frac{t^n}{n!}$,
3. $\displaystyle \frac{e^{(2 a - 1) \mathrm{arcsinh} t}}{\sqrt{1 + t^2}}
     = \sum_{n=0}^{\infty} c_n(a) \frac{t^n}{n!}$,
4. $\displaystyle \sum_{n=0}^{\infty} c_n(a) \frac{t^{n+1}}{(n + 1)!}
     = \sum_{\ell = 0}^{\infty} (2 a - 1)^\ell \frac{(\mathrm{arcsinh} t)^{\ell + 1}}{(\ell + 1)!}$.

All series are proved under standard Lean axioms from the second-order linear ODEs satisfied by
the closed-form functions and the absolutely convergent power series on $(-1, 1)$, coupled with an
energy-estimate uniqueness lemma.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2101.10686»`:

- `arcsinCoeffPoly`, `arcsinCoeffPoly_zero`, `arcsinCoeffPoly_one`, `arcsinCoeffPoly_succ_succ`,
  `coeff_arcsinCoeffPoly_eq_neg_one_pow_mul`, `coeff_arcsinCoeffPoly_even`,
  `coeff_arcsinCoeffPoly_odd`: the polynomial sequence $b_n^{\mathrm{sin}}(X)$ governing
  $e^{2 X \arcsin t}$ and its monomial coefficients in terms of $Q(m, 2k; 2)$.
- `hasSum_exp_two_mul_arsinh`: Hansen (10.49.32) for all $a \in \mathbb{R}$ and $|t| < 1$.
- `hasSum_exp_two_mul_arcsin`: Hansen (10.49.33) / Borwein–Chamberland (2.7) for all
  $a \in \mathbb{R}$ and $|t| < 1$.
- `hasSum_exp_mul_arsinh_div_sqrt`: Hansen (10.49.35) for all $a \in \mathbb{R}$ and $|t| < 1$.
- `hasSum_exp_mul_arsinh_sub_one_div_series`: integrated form of Hansen (10.49.35) on $|t| < 1$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{arcsin-pochhammer}`, `\label{arcsin-pochhammer-binomial}`,
  `\label{exp-arsin-b(t)0series}` (lines 145, 164, 1088): `hasSum_exp_two_mul_arcsin`.
- `\label{(10.49.32)-first}`, `\label{(10.49.32)-rplace}` (lines 502, 512):
  `hasSum_exp_two_mul_arsinh`.
- `\label{(10.49.35)-first}`, `\label{(10.49.35)-first-replace}`,
  `\label{(10.49.35)-first-replace-INT}` (lines 507, 517, 523):
  `hasSum_exp_mul_arsinh_div_sqrt`, `hasSum_exp_mul_arsinh_sub_one_div_series`.
-/

public section

namespace Papers.arxiv_2101_10686

open Filter Finset MeasureTheory Polynomial Real Set
open scoped Nat Topology

/-! ### Growth bounds, shifted power series, and ODE uniqueness -/

/-- General growth bound for sequences satisfying a two-step recurrence
$|a_{n+2}| \le (M + (n + c)^2) |a_n|$: shows $|a_n| / n! \le C \cdot R^n$ for every $R > 1$. -/
private lemma abs_div_factorial_le_of_two_step {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (c : ℕ)
    (hrec : ∀ n, |a (n + 2)| ≤ (M + ((n + c : ℕ) : ℝ) ^ 2) * |a n|) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |a n| / (n ! : ℝ) ≤ C * R ^ n := by
  intro R hR
  have hR2 : 1 < R ^ 2 := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N,
      (M + ((n + c : ℕ) : ℝ) ^ 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ R ^ 2 := by
    have hlim : Tendsto
        (fun n : ℕ ↦ (M + ((n + c : ℕ) : ℝ) ^ 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          (M + ((n + c : ℕ) : ℝ) ^ 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
            (M / (n : ℝ) ^ 2 + (1 + (c : ℝ) / (n : ℝ)) ^ 2) /
              ((1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hn0]
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_nhds_zero_nat
      have h0 : Tendsto (fun n : ℕ ↦ M / (n : ℝ) ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (0 ^ 2)) := hinv.pow 2
        simpa [div_eq_mul_inv, zero_pow] using hsq.const_mul M
      have h1 : Tendsto (fun n : ℕ ↦ (1 + (c : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
        have hc : Tendsto (fun n : ℕ ↦ (c : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 ((c : ℝ) * 0)) :=
          hinv.const_mul (c : ℝ)
        simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (1 : ℝ))).add hc).pow 2
      have h2 : Tendsto (fun n : ℕ ↦ 1 + 2 / (n : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (2 : ℝ))
      have h3 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (1 : ℝ))
      convert (h0.add h1).div (h2.mul h3) (by norm_num) using 1; simp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hR2))
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 2), (|a k| / (k ! : ℝ)) / R ^ k
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 2), (|a k| / (k ! : ℝ)) / R ^ k :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  refine ⟨C, hCpos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N + 2
    · have hle : (|a n| / (n ! : ℝ)) / R ^ n ≤ C := by
        have h1 : (|a n| / (n ! : ℝ)) / R ^ n ≤
            ∑ k ∈ Finset.range (N + 2), (|a k| / (k ! : ℝ)) / R ^ k :=
          Finset.single_le_sum (f := fun k ↦ (|a k| / (k ! : ℝ)) / R ^ k)
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr hn)
        linarith
      exact (div_le_iff₀ (by positivity)).mp hle
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hstep := hN k (by omega)
      have hih := ih k (by omega)
      have hrec_k := hrec k
      have hfac2 : (((k + 2)! : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
      calc
        |a (k + 2)| / ((k + 2)! : ℝ)
            ≤ ((M + ((k + c : ℕ) : ℝ) ^ 2) * |a k|) /
                (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k ! : ℝ)) := by
              rw [hfac2]
              exact div_le_div_of_nonneg_right hrec_k (by positivity)
        _ = ((M + ((k + c : ℕ) : ℝ) ^ 2) / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
              (|a k| / (k ! : ℝ)) := by ring
        _ ≤ R ^ 2 * (C * R ^ k) :=
            mul_le_mul hstep hih (by positivity) (by positivity)
        _ = C * R ^ (k + 2) := by rw [pow_add]; ring

/-- Summability of $n \mapsto n^d (|a_n| / n!) r^n$ for $0 \le r < 1$. -/
private lemma summable_abs_pow_div_factorial_of_bound {a : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |a n| / (n ! : ℝ) ≤ C * R ^ n)
    (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) ^ d) * (|a n| / (n ! : ℝ)) * r ^ n := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let R : ℝ := (1 + r⁻¹) / 2
    have hR1 : 1 < R := by
      have : 1 < r⁻¹ := (one_lt_inv₀ hrpos).mpr hr1
      dsimp only [R]; linarith
    have hRr : R * r < 1 := by
      have h1 : R * r = (r + 1) / 2 := by dsimp only [R]; field_simp [hrpos.ne']
      linarith
    obtain ⟨C, _, hC⟩ := hbd R hR1
    have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) ^ d) * (R * r) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one d (by
        rw [Real.norm_of_nonneg (by positivity)]; exact hRr)
    refine (hgeom.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hle := hC n
    rw [mul_pow]
    calc
      (n : ℝ) ^ d * (|a n| / (n ! : ℝ)) * r ^ n
          ≤ (n : ℝ) ^ d * (C * R ^ n) * r ^ n := by gcongr
      _ = C * ((n : ℝ) ^ d * (R ^ n * r ^ n)) := by ring

/-- Shifted bound for $n \mapsto a_{n + k}$. -/
private lemma bound_shift {a : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |a n| / (n ! : ℝ) ≤ C * R ^ n) (k : ℕ) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |a (n + k)| / (n ! : ℝ) ≤ C * R ^ n := by
  induction k with
  | zero => simpa using hbd
  | succ k ih =>
    intro R hR
    let R' : ℝ := (1 + R) / 2
    have hR'1 : 1 < R' := by dsimp only [R']; linarith
    have hR'R : R' < R := by dsimp only [R']; linarith
    obtain ⟨C, _, hC⟩ := ih R' hR'1
    have hratio : 0 < R' / R ∧ R' / R < 1 := ⟨by positivity, (div_lt_one (by linarith)).mpr hR'R⟩
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (R' / R) ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (R' / R) ^ n) atTop (𝓝 0) := by
        simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hratio.1.le hratio.2
      have h2 : Tendsto (fun n : ℕ ↦ (R' / R) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hratio.1.le hratio.2
      simpa [add_mul, one_mul] using h1.add h2
    obtain ⟨M, _, hM⟩ : ∃ M > 0, ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (R' / R) ^ n ≤ M := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
      let M := 1 + ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (R' / R) ^ j
      refine ⟨M, by
        have : 0 ≤ ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (R' / R) ^ j :=
          Finset.sum_nonneg fun j _ ↦ by positivity
        linarith, fun n ↦ ?_⟩
      by_cases hn : n < N
      · have hle : ((n + 1 : ℕ) : ℝ) * (R' / R) ^ n ≤
            ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (R' / R) ^ j :=
          Finset.single_le_sum (f := fun j ↦ ((j + 1 : ℕ) : ℝ) * (R' / R) ^ j)
            (fun j _ ↦ by positivity) (Finset.mem_range.mpr hn)
        linarith
      · have h1 := (hN n (by omega)).le
        have hsum : 0 ≤ ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (R' / R) ^ j :=
          Finset.sum_nonneg fun j _ ↦ by positivity
        linarith
    refine ⟨C * R' * M, by positivity, fun n ↦ ?_⟩
    have hcn := hC (n + 1)
    rw [show n + (k + 1) = (n + 1) + k by omega]
    have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 : |a (n + 1 + k)| / (n ! : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (|a (n + 1 + k)| / ((n + 1)! : ℝ)) := by
      rw [hfac]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
    rw [h1]
    have hRpos : 0 < R := by linarith
    have hpow : R' ^ n = (R' / R) ^ n * R ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hRpos.ne']
    calc
      ((n + 1 : ℕ) : ℝ) * (|a (n + 1 + k)| / ((n + 1)! : ℝ))
          ≤ ((n + 1 : ℕ) : ℝ) * (C * R' ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hcn (by positivity)
      _ = C * R' * (((n + 1 : ℕ) : ℝ) * (R' / R) ^ n) * R ^ n := by
        rw [pow_succ, hpow]; ring
      _ ≤ C * R' * M * R ^ n := by gcongr; exact hM n

/-- Reusable summability helpers for $A_n x^n / n!$, $n A_n x^n / n!$, and
$n (n - 1) A_n x^n / n!$. -/
private lemma summable_term0 {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ A n * x ^ n / (n ! : ℝ) := by
  refine Summable.of_norm ?_
  refine (summable_abs_pow_div_factorial_of_bound hbd 0 (abs_nonneg x) hx).congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, pow_zero, one_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (n ! : ℝ) from Nat.cast_nonneg _)]
  ring

private lemma summable_term1 {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) * A n * x ^ n / (n ! : ℝ) := by
  refine Summable.of_norm ?_
  refine (summable_abs_pow_div_factorial_of_bound hbd 1 (abs_nonneg x) hx).congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, pow_one,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ (n ! : ℝ) from Nat.cast_nonneg _)]
  ring

private lemma summable_term2 {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * A n * x ^ n / (n ! : ℝ) := by
  refine Summable.of_norm ?_
  have hb2 := summable_abs_pow_div_factorial_of_bound hbd 2 (abs_nonneg x) hx
  refine hb2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1)! : ℝ) from Nat.cast_nonneg _)]
    have hsub : |((n + 1 : ℕ) : ℝ) - 1| ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]
      push_cast; linarith
    calc
      ((n + 1 : ℕ) : ℝ) * |((n + 1 : ℕ) : ℝ) - 1| * |A (n + 1)| * |x| ^ (n + 1) /
            ((n + 1)! : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * |A (n + 1)| * |x| ^ (n + 1) /
              ((n + 1)! : ℝ) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 * (|A (n + 1)| / ((n + 1)! : ℝ)) * |x| ^ (n + 1) := by ring

/-- Algebraic index shifts for $x S'(x)$ and $x^2 S''(x)$ of a power series
$S(x) = \sum A_n x^n / n!$. -/
private lemma mul_tsum_deriv1 {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    {x : ℝ} (hx : |x| < 1) :
    x * (∑' n : ℕ, A (n + 1) * x ^ n / (n ! : ℝ)) =
      ∑' n : ℕ, (n : ℝ) * A n * x ^ n / (n ! : ℝ) := by
  have hs := summable_term1 hbd hx
  rw [← tsum_mul_left, hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  congr 1; ext n
  rw [Nat.factorial_succ n, pow_succ]
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h1]

private lemma mul_tsum_deriv2 {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * (∑' n : ℕ, A (n + 2) * x ^ n / (n ! : ℝ)) =
      ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * A n * x ^ n / (n ! : ℝ) := by
  have hs := summable_term2 hbd hx
  have hs1 : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * A (n + 1) * x ^ (n + 1) / ((n + 1)! : ℝ) :=
    (summable_nat_add_iff 1).mpr hs
  rw [← tsum_mul_left, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, sub_self, mul_zero]
  congr 1; ext n
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_add]
  have h1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h1, h2]; ring

/-- Unified ODE identity for an exponential power series $S(x) = \sum A_n x^n / n!$ whose
coefficients satisfy a two-step recurrence. -/
private lemma tsum_second_order_ode {A : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |A n| / (n ! : ℝ) ≤ C * R ^ n)
    (s α β : ℝ)
    (hrec : ∀ n : ℕ, A (n + 2) + s * (n : ℝ) * ((n : ℝ) - 1) * A n + α * (n : ℝ) * A n +
      β * A n = 0)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 + s * x ^ 2) * (∑' n : ℕ, A (n + 2) * x ^ n / (n ! : ℝ)) +
      α * x * (∑' n : ℕ, A (n + 1) * x ^ n / (n ! : ℝ)) +
      β * (∑' n : ℕ, A n * x ^ n / (n ! : ℝ)) = 0 := by
  have hxabs : |x| < 1 := abs_lt.mpr hx
  have hsum0 := (summable_term0 hbd hxabs).mul_left β
  have hsum2 := summable_term0 (bound_shift hbd 2) hxabs
  have hsum_t2 := (summable_term2 hbd hxabs).mul_left s
  have hsum_t1 := (summable_term1 hbd hxabs).mul_left α
  rw [add_mul, one_mul, mul_assoc s (x ^ 2), mul_tsum_deriv2 hbd hxabs,
    mul_assoc α x, mul_tsum_deriv1 hbd hxabs, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← hsum2.tsum_add hsum_t2, ← (hsum2.add hsum_t2).tsum_add hsum_t1,
    ← ((hsum2.add hsum_t2).add hsum_t1).tsum_add hsum0]
  have hzero : (fun n : ℕ ↦ A (n + 2) * x ^ n / (n ! : ℝ) +
      s * ((n : ℝ) * ((n : ℝ) - 1) * A n * x ^ n / (n ! : ℝ)) +
      α * ((n : ℝ) * A n * x ^ n / (n ! : ℝ)) +
      β * (A n * x ^ n / (n ! : ℝ))) = fun _ ↦ 0 := by
    ext n
    have hn := hrec n
    calc
      A (n + 2) * x ^ n / (n ! : ℝ) +
          s * ((n : ℝ) * ((n : ℝ) - 1) * A n * x ^ n / (n ! : ℝ)) +
          α * ((n : ℝ) * A n * x ^ n / (n ! : ℝ)) +
          β * (A n * x ^ n / (n ! : ℝ))
          = (A (n + 2) + s * (n : ℝ) * ((n : ℝ) - 1) * A n + α * (n : ℝ) * A n + β * A n) *
              (x ^ n / (n ! : ℝ)) := by ring
      _ = 0 := by rw [hn, zero_mul]
  rw [hzero, tsum_zero]

/-- Term-by-term derivative of an exponential power series $F(t) = \sum_{n=0}^{\infty} a_n t^n / n!$
on $(-1, 1)$. -/
private lemma hasDerivAt_tsum_div_factorial {a : ℕ → ℝ}
    (hbd : ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |a n| / (n ! : ℝ) ≤ C * R ^ n)
    {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, a n * x ^ n / (n ! : ℝ))
      (∑' n : ℕ, a (n + 1) * t ^ n / (n ! : ℝ)) t := by
  let r : ℝ := (|t| + 1) / 2
  have htr : |t| < r := by dsimp only [r]; linarith
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [abs_nonneg t]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  have hsum_deriv_bound : Summable fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else ((n : ℝ) * (|a n| / (n ! : ℝ)) * r ^ (n - 1)) := by
    have h1 := summable_abs_pow_div_factorial_of_bound hbd 1 hr0 hr1
    refine (h1.mul_right r⁻¹).of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        pow_succ]
      have heq :
          ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| / ((n + 1)! : ℝ)) * r ^ n =
            ((n + 1 : ℕ) : ℝ) ^ 1 * (|a (n + 1)| / ((n + 1)! : ℝ)) * (r ^ n * r) * r⁻¹ := by
        field_simp [hrpos.ne']
      exact heq.le
  have hsum_t : Summable fun n : ℕ ↦ a n * t ^ n / (n ! : ℝ) := summable_term0 hbd ht
  have hmem : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htr
  have hhasDeriv := @hasDerivAt_tsum_of_isPreconnected ℕ ℝ ℝ _ _ _ _
    (fun n ↦ if n = 0 then (0 : ℝ) else (n : ℝ) * (|a n| / (n ! : ℝ)) * r ^ (n - 1)) _
    (fun (n : ℕ) (x : ℝ) ↦ a n * x ^ n / (n ! : ℝ))
    (fun (n : ℕ) (x : ℝ) ↦ if n = 0 then 0 else a n * (n : ℝ) * x ^ (n - 1) / (n ! : ℝ))
    (Metric.ball (0 : ℝ) r) t t
    hsum_deriv_bound Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n x _ ↦ by
      cases n with
      | zero => simpa using hasDerivAt_const x (a 0)
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hd := ((hasDerivAt_pow (n + 1) x).const_mul (a (n + 1))).div_const ((n + 1)! : ℝ)
        simpa [Nat.add_sub_cancel, mul_assoc] using hd)
    (fun n x hx ↦ by
      have hxr : |x| ≤ r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _),
          abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1)! : ℝ) from Nat.cast_nonneg _)]
        have hpow : |x| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg x) hxr n
        calc
          |a (n + 1)| * ((n + 1 : ℕ) : ℝ) * |x| ^ n / ((n + 1)! : ℝ)
              = ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| / ((n + 1)! : ℝ)) * |x| ^ n := by ring
          _ ≤ ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| / ((n + 1)! : ℝ)) * r ^ n := by gcongr)
    hmem hsum_t hmem
  have hshift :
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else a n * (n : ℝ) * t ^ (n - 1) / (n ! : ℝ)) =
        ∑' n : ℕ, a (n + 1) * t ^ n / (n ! : ℝ) := by
    have hsum1 : Summable fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else a n * (n : ℝ) * t ^ (n - 1) / (n ! : ℝ) := by
      refine Summable.of_norm_bounded hsum_deriv_bound fun n ↦ ?_
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _),
          abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1)! : ℝ) from Nat.cast_nonneg _)]
        have hpow : |t| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg t) htr.le n
        calc
          |a (n + 1)| * ((n + 1 : ℕ) : ℝ) * |t| ^ n / ((n + 1)! : ℝ)
              = ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| / ((n + 1)! : ℝ)) * |t| ^ n := by ring
          _ ≤ ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| / ((n + 1)! : ℝ)) * r ^ n := by gcongr
    rw [hsum1.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    congr 1; ext n
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
  rwa [hshift] at hhasDeriv

/-- Uniqueness for second-order linear ODEs on $(-1, 1)$ via the energy method. -/
private lemma eq_zero_of_second_order_ode {f f' f'' p q r : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hp_cont : ContinuousOn p (Ioo (-1 : ℝ) 1))
    (hq_cont : ContinuousOn q (Ioo (-1 : ℝ) 1))
    (hr_cont : ContinuousOn r (Ioo (-1 : ℝ) 1))
    (hp_pos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < p t)
    (hode : ∀ t ∈ Ioo (-1 : ℝ) 1, p t * f'' t + q t * f' t + r t * f t = 0)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, f t = 0 := by
  intro t ht
  let R : ℝ := (|t| + 1) / 2
  have htR : |t| < R := by dsimp only [R]; linarith [abs_lt.mpr ht]
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg t) htR
  have hR1 : R < 1 := by dsimp only [R]; linarith [abs_lt.mpr ht]
  have hsub : Icc (-R) R ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiv_cont : ContinuousOn (fun x ↦ (|q x| + |r x|) / p x) (Icc (-R) R) :=
    ((hq_cont.mono hsub).abs.add (hr_cont.mono hsub).abs).div (hp_cont.mono hsub)
      fun x hx ↦ (hp_pos x (hsub hx)).ne'
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hdiv_cont
  let M : ℝ := max 0 ((|q x₀| + |r x₀|) / p x₀)
  let K : ℝ := 2 + 4 * M
  have hM : ∀ x ∈ Icc (-R) R, (|q x| + |r x|) / p x ≤ M := fun x hx ↦
    (hmax hx).trans (le_max_right _ _)
  let E : ℝ → ℝ := fun x ↦ f x ^ 2 + f' x ^ 2
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE0 : E 0 = 0 := by simp [E, hf0, hf'0]
  have hE_deriv : ∀ x ∈ Icc (-R) R, HasDerivAt E (2 * f x * f' x + 2 * f' x * f'' x) x :=
    fun x hx ↦ by
      have h1 : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f' x) x := by
        convert (hf x (hsub hx)).pow 2 using 1; ring
      have h2 : HasDerivAt (fun y ↦ f' y ^ 2) (2 * f' x * f'' x) x := by
        convert (hf' x (hsub hx)).pow 2 using 1; ring
      exact h1.add h2
  have hE_bound : ∀ x ∈ Icc (-R) R, |2 * f x * f' x + 2 * f' x * f'' x| ≤ K * E x := fun x hx ↦ by
    have hpx : 0 < p x := hp_pos x (hsub hx)
    have hf''_eq : f'' x = -(q x * f' x + r x * f x) / p x := by
      have h0 := hode x (hsub hx)
      field_simp [hpx.ne']
      linarith
    have habs_f'' : |f'' x| ≤ M * (|f' x| + |f x|) := by
      rw [hf''_eq, abs_div, abs_neg, abs_of_pos hpx]
      have htri : |q x * f' x + r x * f x| ≤ |q x| * |f' x| + |r x| * |f x| := by
        calc
          |q x * f' x + r x * f x| ≤ |q x * f' x| + |r x * f x| := abs_add_le _ _
          _ = |q x| * |f' x| + |r x| * |f x| := by rw [abs_mul, abs_mul]
      have hle_sum : |q x| * |f' x| + |r x| * |f x| ≤ (|q x| + |r x|) * (|f' x| + |f x|) := by
        nlinarith [abs_nonneg (q x), abs_nonneg (r x), abs_nonneg (f' x), abs_nonneg (f x)]
      calc
        |q x * f' x + r x * f x| / p x
            ≤ ((|q x| + |r x|) * (|f' x| + |f x|)) / p x :=
              div_le_div_of_nonneg_right (htri.trans hle_sum) hpx.le
        _ = ((|q x| + |r x|) / p x) * (|f' x| + |f x|) := by ring
        _ ≤ M * (|f' x| + |f x|) := mul_le_mul_of_nonneg_right (hM x hx) (by positivity)
    have h2ab : 2 * |f x| * |f' x| ≤ f x ^ 2 + f' x ^ 2 := by
      have : 0 ≤ (|f x| - |f' x|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f x), sq_abs (f' x)]
    have h2prod : |f' x| * (|f' x| + |f x|) ≤ 2 * (f x ^ 2 + f' x ^ 2) := by
      nlinarith [sq_abs (f x), sq_abs (f' x)]
    have hM0 : 0 ≤ M := le_max_left _ _
    calc
      |2 * f x * f' x + 2 * f' x * f'' x|
          ≤ |2 * f x * f' x| + |2 * f' x * f'' x| := abs_add_le _ _
      _ = 2 * |f x| * |f' x| + 2 * |f' x| * |f'' x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ (f x ^ 2 + f' x ^ 2) + 2 * |f' x| * (M * (|f' x| + |f x|)) := by gcongr
      _ = (f x ^ 2 + f' x ^ 2) + 2 * M * (|f' x| * (|f' x| + |f x|)) := by ring
      _ ≤ (f x ^ 2 + f' x ^ 2) + 2 * M * (2 * (f x ^ 2 + f' x ^ 2)) := by gcongr
      _ ≤ K * E x := by dsimp only [K, E]; nlinarith [sq_nonneg (f x), sq_nonneg (f' x)]
  have hE_t : E t = 0 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · let G : ℝ → ℝ := fun x ↦ exp (-K * x) * E x
      let G' : ℝ → ℝ := fun x ↦ exp (-K * x) * ((2 * f x * f' x + 2 * f' x * f'' x) - K * E x)
      have hG_deriv : ∀ x ∈ Icc 0 R, HasDerivAt G (G' x) x := fun x hx ↦ by
        have hxR : x ∈ Icc (-R) R := ⟨by linarith [hx.1], hx.2⟩
        have he : HasDerivAt (fun y ↦ exp (-K * y)) (exp (-K * x) * (-K)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-K)).exp
        exact (he.mul (hE_deriv x hxR)).congr_deriv (by dsimp only [G']; ring)
      have hG_anti : AntitoneOn G (Icc 0 R) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R)
          (fun x hx ↦ (hG_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx' : x ∈ Ioo 0 R := by rwa [interior_Icc] at hx
            have hxR : x ∈ Icc (-R) R := ⟨by linarith [hx'.1], hx'.2.le⟩
            have hbd := (abs_le.mp (hE_bound x hxR)).2
            exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith))
      have hle := hG_anti ⟨le_rfl, hR0.le⟩ ⟨ht0, (le_abs_self t).trans htR.le⟩ ht0
      have hG0 : G 0 = 0 := by simp [G, hE0]
      rw [hG0] at hle
      have hGt0 : G t = 0 := le_antisymm hle (mul_nonneg (exp_pos _).le (hE_nonneg t))
      exact (mul_eq_zero.mp hGt0).resolve_left (exp_pos _).ne'
    · let G : ℝ → ℝ := fun x ↦ exp (K * x) * E x
      let G' : ℝ → ℝ := fun x ↦ exp (K * x) * ((2 * f x * f' x + 2 * f' x * f'' x) + K * E x)
      have hG_deriv : ∀ x ∈ Icc (-R) 0, HasDerivAt G (G' x) x := fun x hx ↦ by
        have hxR : x ∈ Icc (-R) R := ⟨hx.1, by linarith [hx.2]⟩
        have he : HasDerivAt (fun y ↦ exp (K * y)) (exp (K * x) * K) x := by
          simpa using ((hasDerivAt_id x).const_mul K).exp
        exact (he.mul (hE_deriv x hxR)).congr_deriv (by dsimp only [G']; ring)
      have hG_mono : MonotoneOn G (Icc (-R) 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-R) 0)
          (fun x hx ↦ (hG_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx' : x ∈ Ioo (-R) 0 := by rwa [interior_Icc] at hx
            have hxR : x ∈ Icc (-R) R := ⟨hx'.1.le, by linarith [hx'.2]⟩
            have hbd := (abs_le.mp (hE_bound x hxR)).1
            exact mul_nonneg (exp_pos _).le (by linarith))
      have hle := hG_mono ⟨by linarith [neg_abs_le t], ht0.le⟩ ⟨by linarith, le_rfl⟩ ht0.le
      have hG0 : G 0 = 0 := by simp [G, hE0]
      rw [hG0] at hle
      have hGt0 : G t = 0 := le_antisymm hle (mul_nonneg (exp_pos _).le (hE_nonneg t))
      exact (mul_eq_zero.mp hGt0).resolve_left (exp_pos _).ne'
  exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f t), sq_nonneg (f' t)])

/-! ### Exponential generating series of $\mathrm{arcsinh}$ (Hansen (10.49.32)) -/

private lemma arcsinhCoeffPoly_eval_bound (a : ℝ) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |(arcsinhCoeffPoly n).eval a| / (n ! : ℝ) ≤ C * R ^ n := by
  refine abs_div_factorial_le_of_two_step (M := 4 * a ^ 2) (by positivity) 0 fun n ↦ ?_
  rw [arcsinhCoeffPoly_succ_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, abs_mul]
  have htri : |4 * a ^ 2 - (n : ℝ) ^ 2| ≤ 4 * a ^ 2 + ((n + 0 : ℕ) : ℝ) ^ 2 := by
    have h1 := abs_sub (4 * a ^ 2) ((n : ℝ) ^ 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * a ^ 2),
      abs_of_nonneg (sq_nonneg (n : ℝ))] at h1
    simpa using h1
  exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)

/-- Exponential generating series of $\mathrm{arcsinh}$ (Hansen (10.49.32)):
for every $a \in \mathbb{R}$ and every real $t$ with $|t| < 1$,
$$\sum_{n=0}^{\infty} b_n(a) \frac{t^n}{n!} = e^{2 a \mathrm{arcsinh} t},$$
where $b_n = \mathrm{arcsinhCoeffPoly } n$. -/
theorem hasSum_exp_two_mul_arsinh (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinhCoeffPoly n).eval a * t ^ n / (n ! : ℝ))
      (exp (2 * a * arsinh t)) := by
  let A : ℕ → ℝ := fun n ↦ (arcsinhCoeffPoly n).eval a
  have hbd := arcsinhCoeffPoly_eval_bound a
  have hsum := summable_term0 hbd ht
  suffices hval : (∑' n : ℕ, A n * t ^ n / (n ! : ℝ)) = exp (2 * a * arsinh t) by
    rw [← hval]; exact hsum.hasSum
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A n * x ^ n / (n ! : ℝ)
  let S₁ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 1) * x ^ n / (n ! : ℝ)
  let S₂ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 2) * x ^ n / (n ! : ℝ)
  let Y : ℝ → ℝ := fun x ↦ exp (2 * a * arsinh x)
  let Y₁ : ℝ → ℝ := fun x ↦ 2 * a / √(1 + x ^ 2) * exp (2 * a * arsinh x)
  let Y₂ : ℝ → ℝ := fun x ↦ (4 * a ^ 2 - 2 * a * x / √(1 + x ^ 2)) / (1 + x ^ 2) *
      exp (2 * a * arsinh x)
  have hS_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S (S₁ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial hbd (abs_lt.mpr hx)
  have hS1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S₁ (S₂ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial (bound_shift hbd 1) (abs_lt.mpr hx)
  have hY_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Y (Y₁ x) x := fun x _ ↦
    (((Real.hasDerivAt_arsinh x).const_mul (2 * a)).exp).congr_deriv (by dsimp only [Y₁]; ring)
  have hY1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Y₁ (Y₂ x) x := fun x _ ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsqrt_pos : 0 < √(1 + x ^ 2) := sqrt_pos.mpr hpos
    have hsqrt_d : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      refine (h1.sqrt hpos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    have hinv_d : HasDerivAt (fun y : ℝ ↦ 2 * a / √(1 + y ^ 2))
        (-(2 * a * x) / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
      have h1 := (hasDerivAt_const x (2 * a)).div hsqrt_d hsqrt_pos.ne'
      refine h1.congr_deriv ?_
      rw [sq_sqrt hpos.le]
      field_simp [hpos.ne', hsqrt_pos.ne']; ring
    have hexp_d : HasDerivAt (fun y : ℝ ↦ exp (2 * a * arsinh y))
        (2 * a / √(1 + x ^ 2) * exp (2 * a * arsinh x)) x :=
      (((Real.hasDerivAt_arsinh x).const_mul (2 * a)).exp).congr_deriv (by ring)
    refine (hinv_d.mul hexp_d).congr_deriv ?_
    dsimp only [Y₂]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_pos.ne']
    linear_combination -4 * a ^ 2 * hsq
  have hS_ode : ∀ x ∈ Ioo (-1 : ℝ) 1, (1 + x ^ 2) * S₂ x + x * S₁ x - 4 * a ^ 2 * S x = 0 := by
    intro x hx
    have h0 := tsum_second_order_ode hbd 1 1 (-(4 * a ^ 2)) (fun n ↦ by
      rw [arcsinhCoeffPoly_succ_succ]; simp; ring) hx
    dsimp only [S, S₁, S₂, A]
    linarith
  have hY_ode : ∀ x ∈ Ioo (-1 : ℝ) 1, (1 + x ^ 2) * Y₂ x + x * Y₁ x - 4 * a ^ 2 * Y x = 0 := by
    intro x _
    have hpos : 0 < 1 + x ^ 2 := by positivity
    dsimp only [Y, Y₁, Y₂]
    field_simp [hpos.ne']; ring
  have hdiff := eq_zero_of_second_order_ode
    (f := fun x ↦ S x - Y x) (f' := fun x ↦ S₁ x - Y₁ x) (f'' := fun x ↦ S₂ x - Y₂ x)
    (p := fun x ↦ 1 + x ^ 2) (q := fun x ↦ x) (r := fun _ ↦ -(4 * a ^ 2))
    (fun x hx ↦ (hS_deriv x hx).sub (hY_deriv x hx))
    (fun x hx ↦ (hS1_deriv x hx).sub (hY1_deriv x hx))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun x _ ↦ by positivity)
    (fun x hx ↦ by have h1 := hS_ode x hx; have h2 := hY_ode x hx; linarith)
    (by
      have hS0 : S 0 = 1 := by
        dsimp only [S]; rw [tsum_eq_single 0]
        · simp [A]
        · intro n hn; simp [zero_pow hn]
      simp [hS0, Y])
    (by
      have hS10 : S₁ 0 = 2 * a := by
        dsimp only [S₁]; rw [tsum_eq_single 0]
        · simp [A]
        · intro n hn; simp [zero_pow hn]
      simp [hS10, Y₁])
    t (abs_lt.mp ht)
  exact sub_eq_zero.mp hdiff

/-! ### Exponential generating series of $\arcsin$ (Hansen (10.49.33)) -/

/-- The real polynomial family $b_n^{\mathrm{sin}}(X) \in \mathbb{R}[X]$ governing the Taylor
expansion of $e^{2 a \arcsin t}$:
$b_0^{\mathrm{sin}}(X) = 1$, $b_1^{\mathrm{sin}}(X) = 2 X$, and
$b_{n+2}^{\mathrm{sin}}(X) = (4 X^2 + n^2) b_n^{\mathrm{sin}}(X)$. -/
noncomputable def arcsinCoeffPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => (C 4 * X ^ 2 + C ((n : ℝ) ^ 2)) * arcsinCoeffPoly n

/-- Base value $b_0^{\mathrm{sin}}(X) = 1$. -/
@[simp, grind =]
theorem arcsinCoeffPoly_zero : arcsinCoeffPoly 0 = 1 := by rfl

/-- Base value $b_1^{\mathrm{sin}}(X) = 2 X$. -/
@[simp, grind =]
theorem arcsinCoeffPoly_one : arcsinCoeffPoly 1 = C 2 * X := by rfl

/-- Two-step recurrence $b_{n+2}^{\mathrm{sin}}(X) = (4 X^2 + n^2) b_n^{\mathrm{sin}}(X)$. -/
theorem arcsinCoeffPoly_succ_succ (n : ℕ) :
    arcsinCoeffPoly (n + 2) = (C 4 * X ^ 2 + C ((n : ℝ) ^ 2)) * arcsinCoeffPoly n := by rfl

private lemma natDegree_arcsinhCoeffPoly_le (n : ℕ) :
    (arcsinhCoeffPoly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind k ihk =>
    match k with
    | 0 => simp
    | 1 =>
      rw [arcsinhCoeffPoly_one]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    | k + 2 =>
      rw [arcsinhCoeffPoly_succ_succ]
      refine Polynomial.natDegree_mul_le.trans ?_
      have hd1 : (C 4 * X ^ 2 - C ((k : ℝ) ^ 2) : ℝ[X]).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have := ihk k (by omega)
      omega

/-- Exact monomial coefficient relation between `arcsinCoeffPoly` and `arcsinhCoeffPoly`:
for all $n, m \in \mathbb{N}$,
$[X^m] b_n^{\mathrm{sin}}(X) = (-1)^{(n - m) / 2} [X^m] b_n(X)$ when $n + m$ is even, and $0$
when $n + m$ is odd. -/
theorem coeff_arcsinCoeffPoly_eq_neg_one_pow_mul (n m : ℕ) :
    (arcsinCoeffPoly n).coeff m =
      if Even (n + m) then (-1 : ℝ) ^ ((n - m) / 2) * (arcsinhCoeffPoly n).coeff m else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    match n with
    | 0 =>
      cases m with
      | zero => simp
      | succ m =>
        rw [arcsinCoeffPoly_zero, arcsinhCoeffPoly_zero, Polynomial.coeff_one]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, ite_self]
    | 1 =>
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ m => split_ifs <;> simp
    | n + 2 =>
      rw [arcsinCoeffPoly_succ_succ, arcsinhCoeffPoly_succ_succ,
        add_mul, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub]
      have h4 : ∀ p : ℝ[X], ((C 4 * X ^ 2) * p).coeff m =
          if 2 ≤ m then 4 * p.coeff (m - 2) else 0 := fun p ↦ by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        split_ifs <;> simp
      have hsq : ∀ p : ℝ[X], (C ((n : ℝ) ^ 2) * p).coeff m = (n : ℝ) ^ 2 * p.coeff m := fun p ↦
        Polynomial.coeff_C_mul p
      rw [h4, h4, hsq, hsq]
      by_cases hev : Even (n + 2 + m)
      · rw [ite_eq_left hev]
        have hev_n : Even (n + m) := by obtain ⟨r, hr⟩ := hev; exact ⟨r - 1, by omega⟩
        rw [ih n (by omega) m, ite_eq_left hev_n]
        by_cases hm2 : 2 ≤ m
        · rw [ite_eq_left hm2, ite_eq_left hm2]
          have hev_m2 : Even (n + (m - 2)) := by obtain ⟨r, hr⟩ := hev_n; exact ⟨r - 1, by omega⟩
          rw [ih n (by omega) (m - 2), ite_eq_left hev_m2]
          by_cases hmn : m ≤ n + 2
          · by_cases hmn' : m ≤ n
            · have hsub1 : (n - (m - 2)) / 2 = (n + 2 - m) / 2 := by omega
              have hsub2 : (n + 2 - m) / 2 = (n - m) / 2 + 1 := by omega
              rw [hsub1, hsub2, pow_succ]; ring
            · have hdeg := natDegree_arcsinhCoeffPoly_le n
              have hzero : (arcsinhCoeffPoly n).coeff m = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hsub1 : (n - (m - 2)) / 2 = (n + 2 - m) / 2 := by omega
              rw [hzero, hsub1]; ring
          · have hdeg := natDegree_arcsinhCoeffPoly_le n
            have hz1 : (arcsinhCoeffPoly n).coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hz2 : (arcsinhCoeffPoly n).coeff (m - 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hz1, hz2]
        · rw [ite_eq_right hm2, ite_eq_right hm2, zero_add, zero_sub]
          by_cases hmn : m ≤ n
          · have hsub2 : (n + 2 - m) / 2 = (n - m) / 2 + 1 := by omega
            rw [hsub2, pow_succ]; ring
          · have hdeg := natDegree_arcsinhCoeffPoly_le n
            have hz : (arcsinhCoeffPoly n).coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hz]
      · rw [ite_eq_right hev]
        have hnev_n : ¬ Even (n + m) := fun ⟨r, hr⟩ ↦ hev ⟨r + 1, by omega⟩
        rw [ih n (by omega) m, ite_eq_right hnev_n, mul_zero, add_zero]
        split_ifs with hm2
        · have hnev_m2 : ¬ Even (n + (m - 2)) := fun ⟨r, hr⟩ ↦ hev ⟨r + 2, by omega⟩
          rw [ih n (by omega) (m - 2), ite_eq_right hnev_m2, mul_zero]
        · rfl

/-- Even-offset coefficient of `arcsinCoeffPoly`: for $m \ge 1$ and $k \in \mathbb{N}$,
$[X^m] b_{m + 2k}^{\mathrm{sin}}(X) = (-1)^k 2^{m + 2k} Q(m, 2k; 2)$. -/
theorem coeff_arcsinCoeffPoly_even {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (arcsinCoeffPoly (m + 2 * k)).coeff m =
      (-1 : ℝ) ^ k * (2 : ℝ) ^ (m + 2 * k) * stirlingQ m (2 * k) 2 := by
  rw [coeff_arcsinCoeffPoly_eq_neg_one_pow_mul]
  have hev : Even (m + 2 * k + m) := ⟨m + k, by omega⟩
  rw [ite_eq_left hev, show (m + 2 * k - m) / 2 = k by omega, coeff_arcsinhCoeffPoly hm (2 * k)]
  ring

/-- Odd-offset coefficient of `arcsinCoeffPoly` vanishes. -/
theorem coeff_arcsinCoeffPoly_odd (m k : ℕ) :
    (arcsinCoeffPoly (m + (2 * k + 1))).coeff m = 0 := by
  rw [coeff_arcsinCoeffPoly_eq_neg_one_pow_mul]
  have hnev : ¬ Even (m + (2 * k + 1) + m) := by rintro ⟨r, hr⟩; omega
  rw [ite_eq_right hnev]

private lemma arcsinCoeffPoly_eval_bound (a : ℝ) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |(arcsinCoeffPoly n).eval a| / (n ! : ℝ) ≤ C * R ^ n := by
  refine abs_div_factorial_le_of_two_step (M := 4 * a ^ 2) (by positivity) 0 fun n ↦ ?_
  rw [arcsinCoeffPoly_succ_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * a ^ 2 + (n : ℝ) ^ 2)]
  simp

/-- Exponential generating series of $\arcsin$ (Hansen (10.49.33) / Borwein–Chamberland (2.7)):
for every $a \in \mathbb{R}$ and every real $t$ with $|t| < 1$,
$$\sum_{n=0}^{\infty} b_n^{\mathrm{sin}}(a) \frac{t^n}{n!} = e^{2 a \arcsin t}.$$ -/
theorem hasSum_exp_two_mul_arcsin (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinCoeffPoly n).eval a * t ^ n / (n ! : ℝ))
      (exp (2 * a * arcsin t)) := by
  let A : ℕ → ℝ := fun n ↦ (arcsinCoeffPoly n).eval a
  have hbd := arcsinCoeffPoly_eval_bound a
  have hsum := summable_term0 hbd ht
  suffices hval : (∑' n : ℕ, A n * t ^ n / (n ! : ℝ)) = exp (2 * a * arcsin t) by
    rw [← hval]; exact hsum.hasSum
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A n * x ^ n / (n ! : ℝ)
  let S₁ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 1) * x ^ n / (n ! : ℝ)
  let S₂ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 2) * x ^ n / (n ! : ℝ)
  let Y : ℝ → ℝ := fun x ↦ exp (2 * a * arcsin x)
  let Y₁ : ℝ → ℝ := fun x ↦ 2 * a / √(1 - x ^ 2) * exp (2 * a * arcsin x)
  let Y₂ : ℝ → ℝ := fun x ↦ (4 * a ^ 2 + 2 * a * x / √(1 - x ^ 2)) / (1 - x ^ 2) *
      exp (2 * a * arcsin x)
  have hS_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S (S₁ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial hbd (abs_lt.mpr hx)
  have hS1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S₁ (S₂ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial (bound_shift hbd 1) (abs_lt.mpr hx)
  have hY_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Y (Y₁ x) x := fun x hx ↦
    (((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul (2 * a)).exp).congr_deriv
      (by dsimp only [Y₁]; ring)
  have hY1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Y₁ (Y₂ x) x := fun x hx ↦ by
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsqrt_pos : 0 < √(1 - x ^ 2) := sqrt_pos.mpr hpos
    have hsqrt_d : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-x / √(1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub 1
      refine (h1.sqrt hpos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    have hinv_d : HasDerivAt (fun y : ℝ ↦ 2 * a / √(1 - y ^ 2))
        ((2 * a * x) / ((1 - x ^ 2) * √(1 - x ^ 2))) x := by
      have h1 := (hasDerivAt_const x (2 * a)).div hsqrt_d hsqrt_pos.ne'
      refine h1.congr_deriv ?_
      rw [sq_sqrt hpos.le]
      field_simp [hpos.ne', hsqrt_pos.ne']; ring
    refine (hinv_d.mul (hY_deriv x hx)).congr_deriv ?_
    dsimp only [Y, Y₁, Y₂]
    have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_pos.ne']
    linear_combination -4 * a ^ 2 * hsq
  have hS_ode : ∀ x ∈ Ioo (-1 : ℝ) 1, (1 - x ^ 2) * S₂ x - x * S₁ x - 4 * a ^ 2 * S x = 0 := by
    intro x hx
    have h0 := tsum_second_order_ode hbd (-1) (-1) (-(4 * a ^ 2)) (fun n ↦ by
      rw [arcsinCoeffPoly_succ_succ]; simp; ring) hx
    have heq : (1 + (-1 : ℝ) * x ^ 2) = 1 - x ^ 2 := by ring
    rw [heq] at h0
    dsimp only [S, S₁, S₂, A]
    linarith
  have hY_ode : ∀ x ∈ Ioo (-1 : ℝ) 1, (1 - x ^ 2) * Y₂ x - x * Y₁ x - 4 * a ^ 2 * Y x = 0 := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only [Y, Y₁, Y₂]
    field_simp [hpos.ne']; ring
  have hdiff := eq_zero_of_second_order_ode
    (f := fun x ↦ S x - Y x) (f' := fun x ↦ S₁ x - Y₁ x) (f'' := fun x ↦ S₂ x - Y₂ x)
    (p := fun x ↦ 1 - x ^ 2) (q := fun x ↦ -x) (r := fun _ ↦ -(4 * a ^ 2))
    (fun x hx ↦ (hS_deriv x hx).sub (hY_deriv x hx))
    (fun x hx ↦ (hS1_deriv x hx).sub (hY1_deriv x hx))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun x hx ↦ by nlinarith [hx.1, hx.2])
    (fun x hx ↦ by have h1 := hS_ode x hx; have h2 := hY_ode x hx; linarith)
    (by
      have hS0 : S 0 = 1 := by
        dsimp only [S]; rw [tsum_eq_single 0]
        · simp [A]
        · intro n hn; simp [zero_pow hn]
      simp [hS0, Y])
    (by
      have hS10 : S₁ 0 = 2 * a := by
        dsimp only [S₁]; rw [tsum_eq_single 0]
        · simp [A]
        · intro n hn; simp [zero_pow hn]
      simp [hS10, Y₁])
    t (abs_lt.mp ht)
  exact sub_eq_zero.mp hdiff

/-! ### Shifted exponential generating series (Hansen (10.49.35)) -/

private lemma arcsinhShiftPoly_eval_bound (a : ℝ) :
    ∀ R : ℝ, 1 < R → ∃ C > 0, ∀ n : ℕ, |(arcsinhShiftPoly n).eval a| / (n ! : ℝ) ≤ C * R ^ n := by
  refine abs_div_factorial_le_of_two_step (M := (2 * a - 1) ^ 2) (by positivity) 1 fun n ↦ ?_
  rw [arcsinhShiftPoly_succ_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, abs_mul]
  have htri : |(2 * a - 1) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2| ≤
      (2 * a - 1) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := abs_sub ((2 * a - 1) ^ 2) (((n + 1 : ℕ) : ℝ) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (2 * a - 1)),
      abs_of_nonneg (sq_nonneg (((n + 1 : ℕ) : ℝ)))] at h1
    exact h1
  exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)

/-- Shifted exponential generating series of $\mathrm{arcsinh}$ (Hansen (10.49.35)):
for every $a \in \mathbb{R}$ and every real $t$ with $|t| < 1$,
$$\sum_{n=0}^{\infty} c_n(a) \frac{t^n}{n!}
  = \frac{e^{(2 a - 1) \mathrm{arcsinh} t}}{\sqrt{1 + t^2}},$$
where $c_n = \mathrm{arcsinhShiftPoly } n$. -/
theorem hasSum_exp_mul_arsinh_div_sqrt (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinhShiftPoly n).eval a * t ^ n / (n ! : ℝ))
      (exp ((2 * a - 1) * arsinh t) / √(1 + t ^ 2)) := by
  let w : ℝ := 2 * a - 1
  let A : ℕ → ℝ := fun n ↦ (arcsinhShiftPoly n).eval a
  have hbd := arcsinhShiftPoly_eval_bound a
  have hsum := summable_term0 hbd ht
  suffices hval : (∑' n : ℕ, A n * t ^ n / (n ! : ℝ)) = exp (w * arsinh t) / √(1 + t ^ 2) by
    rw [← hval]; exact hsum.hasSum
  let S : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A n * x ^ n / (n ! : ℝ)
  let S₁ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 1) * x ^ n / (n ! : ℝ)
  let S₂ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, A (n + 2) * x ^ n / (n ! : ℝ)
  let U : ℝ → ℝ := fun x ↦ exp (w * arsinh x) / √(1 + x ^ 2)
  let U₁ : ℝ → ℝ := fun x ↦ (w - x / √(1 + x ^ 2)) / (1 + x ^ 2) * exp (w * arsinh x)
  let U₂ : ℝ → ℝ := fun x ↦ (-(3 * x * U₁ x) - (1 - w ^ 2) * U x) / (1 + x ^ 2)
  have hS_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S (S₁ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial hbd (abs_lt.mpr hx)
  have hS1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt S₁ (S₂ x) x := fun x hx ↦
    hasDerivAt_tsum_div_factorial (bound_shift hbd 1) (abs_lt.mpr hx)
  have hU_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt U (U₁ x) x := fun x _ ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsqrt_pos : 0 < √(1 + x ^ 2) := sqrt_pos.mpr hpos
    have hsqrt_d : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      refine (h1.sqrt hpos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    have hexp_d : HasDerivAt (fun y : ℝ ↦ exp (w * arsinh y))
        (w / √(1 + x ^ 2) * exp (w * arsinh x)) x :=
      (((Real.hasDerivAt_arsinh x).const_mul w).exp).congr_deriv (by ring)
    refine (hexp_d.div hsqrt_d hsqrt_pos.ne').congr_deriv ?_
    dsimp only [U₁]
    rw [sq_sqrt hpos.le]
    field_simp [hpos.ne', hsqrt_pos.ne']
  have hU1_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt U₁ (U₂ x) x := fun x _ ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsqrt_pos : 0 < √(1 + x ^ 2) := sqrt_pos.mpr hpos
    have hsqrt_d : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      refine (h1.sqrt hpos.ne').congr_deriv ?_
      field_simp [hsqrt_pos.ne']
    have hnum_d : HasDerivAt (fun y : ℝ ↦ w - y / √(1 + y ^ 2))
        (-1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
      have hq := (hasDerivAt_id x).div hsqrt_d hsqrt_pos.ne'
      refine (hq.const_sub w).congr_deriv ?_
      simp only [id_eq]
      rw [sq_sqrt hpos.le]
      field_simp [hpos.ne', hsqrt_pos.ne']
      rw [sq_sqrt hpos.le]
      ring
    have hden_d : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hfrac_d : HasDerivAt (fun y : ℝ ↦ (w - y / √(1 + y ^ 2)) / (1 + y ^ 2))
        ((-1 / ((1 + x ^ 2) * √(1 + x ^ 2)) * (1 + x ^ 2) -
          (w - x / √(1 + x ^ 2)) * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
      hnum_d.div hden_d hpos.ne'
    have hexp_d : HasDerivAt (fun y : ℝ ↦ exp (w * arsinh y))
        (w / √(1 + x ^ 2) * exp (w * arsinh x)) x :=
      (((Real.hasDerivAt_arsinh x).const_mul w).exp).congr_deriv (by ring)
    refine (hfrac_d.mul hexp_d).congr_deriv ?_
    dsimp only [U₂, U₁, U]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_pos.ne']
    dsimp only [w]
    linear_combination (2 * a - 1) * x * hsq
  have hS_ode : ∀ x ∈ Ioo (-1 : ℝ) 1,
      (1 + x ^ 2) * S₂ x + 3 * x * S₁ x + (1 - w ^ 2) * S x = 0 := by
    intro x hx
    have h0 := tsum_second_order_ode hbd 1 3 (1 - w ^ 2) (fun n ↦ by
      dsimp only [w]; rw [arcsinhShiftPoly_succ_succ]; simp; ring) hx
    dsimp only [S, S₁, S₂, A]
    linarith
  have hU_ode : ∀ x ∈ Ioo (-1 : ℝ) 1,
      (1 + x ^ 2) * U₂ x + 3 * x * U₁ x + (1 - w ^ 2) * U x = 0 := by
    intro x _
    have hpos : 0 < 1 + x ^ 2 := by positivity
    dsimp only [U₂]
    field_simp [hpos.ne']; ring
  have hdiff := eq_zero_of_second_order_ode
    (f := fun x ↦ S x - U x) (f' := fun x ↦ S₁ x - U₁ x) (f'' := fun x ↦ S₂ x - U₂ x)
    (p := fun x ↦ 1 + x ^ 2) (q := fun x ↦ 3 * x) (r := fun _ ↦ 1 - w ^ 2)
    (fun x hx ↦ (hS_deriv x hx).sub (hU_deriv x hx))
    (fun x hx ↦ (hS1_deriv x hx).sub (hU1_deriv x hx))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun x _ ↦ by positivity)
    (fun x hx ↦ by have h1 := hS_ode x hx; have h2 := hU_ode x hx; linarith)
    (by
      have hS0 : S 0 = 1 := by
        dsimp only [S]; rw [tsum_eq_single 0]
        · simp [A]
        · intro n hn; simp [zero_pow hn]
      simp [hS0, U])
    (by
      have hS10 : S₁ 0 = w := by
        dsimp only [S₁]; rw [tsum_eq_single 0]
        · simp [A, w]
        · intro n hn; simp [zero_pow hn]
      simp [hS10, U₁])
    t (abs_lt.mp ht)
  exact sub_eq_zero.mp hdiff

/-- Integrated form of the shifted exponential generating series (Hansen (10.49.35)):
for every $a \in \mathbb{R}$ and every real $t$ with $|t| < 1$,
$$\sum_{n=0}^{\infty} c_n(a) \frac{t^{n+1}}{(n + 1)!}
  = \sum_{\ell = 0}^{\infty} (2 a - 1)^\ell \frac{(\mathrm{arcsinh} t)^{\ell + 1}}{(\ell + 1)!}.$$
-/
theorem hasSum_exp_mul_arsinh_sub_one_div_series (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinhShiftPoly n).eval a * t ^ (n + 1) / ((n + 1)! : ℝ))
      (∑' l : ℕ, (2 * a - 1) ^ l * (arsinh t) ^ (l + 1) / ((l + 1)! : ℝ)) := by
  have hbd := arcsinhShiftPoly_eval_bound a
  have hsum_int :
      HasSum (fun n : ℕ ↦ (arcsinhShiftPoly n).eval a * t ^ (n + 1) / ((n + 1)! : ℝ))
        (∫ x in (0 : ℝ)..t, exp ((2 * a - 1) * arsinh x) / √(1 + x ^ 2)) := by
    have hdom : Summable fun n : ℕ ↦
        |(arcsinhShiftPoly n).eval a| / (n ! : ℝ) * |t| ^ n := by
      simpa using summable_abs_pow_div_factorial_of_bound hbd 0 (abs_nonneg t) ht
    have hxle_of_mem : ∀ x ∈ Set.uIoc (0 : ℝ) t, |x| ≤ |t| := fun x hx ↦ by
      rw [Set.uIoc_eq_union] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]; linarith
    have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n x ↦ (arcsinhShiftPoly n).eval a * x ^ n / (n ! : ℝ))
      (fun n _ ↦ |(arcsinhShiftPoly n).eval a| / (n ! : ℝ) * |t| ^ n)
      (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦
        (arcsinhShiftPoly n).eval a * x ^ n / (n ! : ℝ)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun x hx ↦ by
        have hxle : |x| ≤ |t| := hxle_of_mem x hx
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_nonneg (show (0 : ℝ) ≤ (n ! : ℝ) from Nat.cast_nonneg _)]
        calc
          |(arcsinhShiftPoly n).eval a| * |x| ^ n / (n ! : ℝ)
              = |(arcsinhShiftPoly n).eval a| / (n ! : ℝ) * |x| ^ n := by ring
          _ ≤ |(arcsinhShiftPoly n).eval a| / (n ! : ℝ) * |t| ^ n := by gcongr)
      (ae_of_all _ fun _ _ ↦ hdom) (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun x hx ↦ hasSum_exp_mul_arsinh_div_sqrt a ((hxle_of_mem x hx).trans_lt ht))
    refine hint.congr_fun fun n ↦ ?_
    rw [show (fun x : ℝ ↦ (arcsinhShiftPoly n).eval a * x ^ n / (n ! : ℝ)) =
        fun x : ℝ ↦ ((arcsinhShiftPoly n).eval a / (n ! : ℝ)) * x ^ n by ext x; ring,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.factorial_succ]
    have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn0, hn1]
  have hval :
      (∫ x in (0 : ℝ)..t, exp ((2 * a - 1) * arsinh x) / √(1 + x ^ 2)) =
        ∑' l : ℕ, (2 * a - 1) ^ l * (arsinh t) ^ (l + 1) / ((l + 1)! : ℝ) := by
    by_cases hw : 2 * a - 1 = 0
    · rw [hw]
      simp only [zero_mul, exp_zero]
      have hcont : Continuous fun x : ℝ ↦ (1 : ℝ) / √(1 + x ^ 2) := by
        refine continuous_const.div (by fun_prop) fun x ↦ (sqrt_pos.mpr (by positivity)).ne'
      have hftc : ∫ x in (0 : ℝ)..t, (1 : ℝ) / √(1 + x ^ 2) = arsinh t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := arsinh)
          (fun x _ ↦ by simpa [one_div] using Real.hasDerivAt_arsinh x)
          (hcont.intervalIntegrable 0 t), arsinh_zero, sub_zero]
      rw [hftc, tsum_eq_single 0]
      · simp
      · intro l hl; simp [zero_pow hl]
    · have hcont : Continuous fun x : ℝ ↦ exp ((2 * a - 1) * arsinh x) / √(1 + x ^ 2) := by
        refine (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arsinh)).div
          (by fun_prop) fun x ↦ (sqrt_pos.mpr (by positivity)).ne'
      have hftc :
          ∫ x in (0 : ℝ)..t, exp ((2 * a - 1) * arsinh x) / √(1 + x ^ 2) =
            (exp ((2 * a - 1) * arsinh t) - 1) / (2 * a - 1) := by
        have hd : ∀ x : ℝ, HasDerivAt
            (fun y : ℝ ↦ (exp ((2 * a - 1) * arsinh y) - 1) / (2 * a - 1))
            (exp ((2 * a - 1) * arsinh x) / √(1 + x ^ 2)) x := fun x ↦ by
          have h1 :=
            ((((Real.hasDerivAt_arsinh x).const_mul (2 * a - 1)).exp).sub_const 1).div_const
              (2 * a - 1)
          refine h1.congr_deriv ?_
          field_simp [hw]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
          (hcont.intervalIntegrable 0 t)]
        simp
      rw [hftc]
      have hexp : HasSum (fun n : ℕ ↦ ((2 * a - 1) * arsinh t) ^ n / (n ! : ℝ))
          (exp ((2 * a - 1) * arsinh t)) := by
        simpa only [← Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((2 * a - 1) * arsinh t)
      have hshift :
          HasSum (fun l : ℕ ↦ ((2 * a - 1) * arsinh t) ^ (l + 1) / ((l + 1)! : ℝ))
            (exp ((2 * a - 1) * arsinh t) - 1) := by
        have h1 := (hasSum_nat_add_iff' 1).mpr hexp
        simpa [Finset.sum_range_one] using h1
      have hdiv := hshift.div_const (2 * a - 1)
      rw [← hdiv.tsum_eq]
      congr 1; ext l
      rw [mul_pow, pow_succ]
      field_simp [hw]
  rwa [hval] at hsum_int

end Papers.arxiv_2101_10686
