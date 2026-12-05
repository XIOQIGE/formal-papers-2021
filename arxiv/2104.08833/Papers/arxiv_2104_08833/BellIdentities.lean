module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2104_08833.Defs

import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bell Polynomial Identities and Explicit Formulas for Degenerate Fubini-Type Polynomials

This module formalizes Section 2 and Theorems 3.1--3.2 of `arXiv:2104.08833` (M. C. Dağlı,
*Degenerate Fubini-type polynomials associated with degenerate Apostol-Bernoulli and
Apostol-Euler polynomials of order $\alpha$*):

- Section 2 (`eqs. (2), (5), (12), (14), (15), (17)`): formal and real-analytic Faà di Bruno
  composition formulas (`coeff_subst_expGenSeries`, `iteratedDeriv_comp_eq_sum_incompleteBellPoly`),
  homogeneity (`incompleteBellPoly_smul_pow`), Stirling specialization
  (`incompleteBellPoly_const_one_eq_stirlingSecond`), falling-factorial and linear-product Bell
  identities (`incompleteBellPoly_fallingFactorial_eq_sum`, `incompleteBellPoly_prod_sub_eq_sum`,
  `incompleteBellPoly_prod_sub_eq_sum_ringChoose`,
  `incompleteBellPoly_fallingFactorial_eq_sum_ringChoose`), and `ringChoose_eq_gammaChoose`.
- Theorem 3.1 (`eqs. (23), (24)`): repaired formulas in both `Ring.choose` and `Real.gammaChoose`
  forms (`degFubiniNum_eq_sum_ringChoose`, `degApostolEulerPoly_zero_neg_half_eq_sum_ringChoose`,
  `degFubiniNum_eq_sum_gammaChoose`, `degApostolEulerPoly_zero_neg_half_eq_sum_gammaChoose`),
  counterexamples at $(1, 1, 1)$ (`eq23_counterexample`, `eq24_counterexample`), and universally
  quantified refutations (`not_source_eq23`, `not_source_eq24`, `not_source_eq23_gammaChoose`,
  `not_source_eq24_gammaChoose`) of the source prefactor and sign.
- Theorem 3.2 (`eqs. (11), (25)`): Stirling-number formulas (`fubiniTypeNum_eq_sum_stirlingSecond`,
  `fubiniTypePoly_eq_sum_stirlingSecond`, `apostolEulerPoly_neg_half_eq_sum_stirlingSecond`).

## Source correspondence

- `main.tex`, Section 2 and Section 3, Theorems 3.1--3.2.

## Formalization Notes

- In `main.tex` (Theorem 3.1, Eqs. `(23)` and `(24)`), the proof
  differentiates $(1 + t)^\lambda$ in place of $(1 + \lambda t)^{1/\lambda}$, evaluates
  $(2 - u)^{-2\alpha - k}$ at $u = 0$ instead of $u = 1$, and omits $(-1)^k$ from
  $\frac{\mathrm{d}^k}{\mathrm{d}u^k}(2 - u)^{-2\alpha}$, yielding prefactor
  $2^{-(\alpha + k)} \lambda^{-(k - 1)}$ instead of $2^\alpha \lambda^{n - 1}$ and an extra
  $(-1)^k$ sign factor.
-/

public section

namespace Papers.arxiv_2104_08833

open Finset
open scoped PowerSeries Topology

/-! ### Section 2: Properties of second-kind Bell polynomials -/

/-- Formal Faà di Bruno composition formula in terms of incomplete exponential Bell polynomials:
for any $f \in \mathbb{R}\llbracket X \rrbracket$ and sequence $x : \mathbb{N} \to \mathbb{R}$,
$n!\, [X^n]\bigl(f(E_x(X))\bigr) =
\sum_{k=0}^n \bigl(k!\, [X^k] f\bigr)\, B_{n, k}(x_1, \dots, x_{n-k+1})$. -/
theorem coeff_subst_expGenSeries (f : ℝ⟦X⟧) (x : ℕ → ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (f.subst (PowerSeries.expGenSeries x)) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ) * PowerSeries.coeff k f) *
          Combinatorics.incompleteBellPoly n k x := by
  rw [PowerSeries.coeff_subst_eq_sum_range f (PowerSeries.constantCoeff_expGenSeries x) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k x
  rw [PowerSeries.coeff_smul, smul_eq_mul, eq_ratCast, eq_ratCast] at hbell
  push_cast at hbell
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_eq_iff_eq_mul₀ hk0] at hbell
  rw [smul_eq_mul, hbell]
  field_simp [hn0]

private lemma coeff_taylorSeries_eq {g : ℝ → ℝ} {a : ℝ} (hg : AnalyticAt ℝ g a) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries g a) =
      iteratedDeriv n g a / (n.factorial : ℝ) := by
  rw [hg.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries {g : ℝ → ℝ} {a : ℝ}
    (hg : AnalyticAt ℝ g a) (n : ℕ) :
    iteratedDeriv n g a = (n.factorial : ℝ) * PowerSeries.coeff n (TauCeti.taylorSeries g a) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_taylorSeries_eq hg n, mul_div_cancel₀ _ hn]

private lemma derivative_taylorSeries {g : ℝ → ℝ} {a : ℝ} (hg : AnalyticAt ℝ g a) :
    PowerSeries.derivative (TauCeti.taylorSeries g a) = TauCeti.taylorSeries (deriv g) a := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_taylorSeries_eq hg (n + 1),
    coeff_taylorSeries_eq hg.deriv n, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero n]

private lemma deriv_comp_eventuallyEq {f h : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f (h t)) (hh : AnalyticAt ℝ h t) :
    deriv (f ∘ h) =ᶠ[𝓝 t] (deriv f ∘ h) * deriv h := by
  filter_upwards [hh.continuousAt.eventually hf.eventually_analyticAt, hh.eventually_analyticAt]
    with s hfs hhs
  exact (hfs.differentiableAt.hasDerivAt.comp s hhs.differentiableAt.hasDerivAt).deriv

private lemma constantCoeff_taylorSeries_sub {h : ℝ → ℝ} {t : ℝ} (hh : AnalyticAt ℝ h t) :
    PowerSeries.constantCoeff (TauCeti.taylorSeries h t - PowerSeries.C (h t)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, coeff_taylorSeries_eq hh 0,
    Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, PowerSeries.coeff_zero_C,
    sub_self]

private lemma coeff_taylorSeries_comp (n : ℕ) :
    ∀ {f h : ℝ → ℝ} {t : ℝ}, AnalyticAt ℝ f (h t) → AnalyticAt ℝ h t →
      PowerSeries.coeff n (TauCeti.taylorSeries (f ∘ h) t) =
        PowerSeries.coeff n ((TauCeti.taylorSeries f (h t)).subst
          (TauCeti.taylorSeries h t - PowerSeries.C (h t))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f h t hf hh
    have hc0 := constantCoeff_taylorSeries_sub hh
    cases n with
    | zero =>
      rw [PowerSeries.coeff_subst_eq_sum_range _ hc0 0]
      simp [coeff_taylorSeries_eq (hf.comp hh) 0]
    | succ n =>
      have hsubst : PowerSeries.HasSubst (TauCeti.taylorSeries h t - PowerSeries.C (h t)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero hc0
      have hprod :
          PowerSeries.coeff n
              (TauCeti.taylorSeries (deriv f ∘ h) t * TauCeti.taylorSeries (deriv h) t) =
            PowerSeries.coeff n
              (((TauCeti.taylorSeries (deriv f) (h t)).subst
                (TauCeti.taylorSeries h t - PowerSeries.C (h t))) *
                TauCeti.taylorSeries (deriv h) t) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [ih x.1 (Nat.lt_succ_of_le (Nat.le.intro (Finset.mem_antidiagonal.mp hx))) hf.deriv hh]
      refine mul_right_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative,
        derivative_taylorSeries (hf.comp hh),
        TauCeti.taylorSeries_congr (deriv_comp_eventuallyEq hf hh),
        TauCeti.taylorSeries_mul (hf.deriv.comp hh) hh.deriv,
        PowerSeries.derivative_subst hsubst, derivative_taylorSeries hf, map_sub,
        PowerSeries.derivative_C, sub_zero, derivative_taylorSeries hh, hprod]

private lemma taylorSeries_sub_C_eq_expGenSeries {h : ℝ → ℝ} {t : ℝ} (hh : AnalyticAt ℝ h t) :
    TauCeti.taylorSeries h t - PowerSeries.C (h t) =
      PowerSeries.expGenSeries (fun m ↦ iteratedDeriv m h t) := by
  ext m
  cases m with
  | zero =>
    rw [map_sub, PowerSeries.coeff_zero_C, PowerSeries.coeff_expGenSeries_zero,
      coeff_taylorSeries_eq hh 0]
    simp
  | succ m =>
    rw [map_sub, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), sub_zero,
      PowerSeries.coeff_expGenSeries_succ, coeff_taylorSeries_eq hh (m + 1), eq_ratCast]
    push_cast
    ring

/-- Real-analytic Faà di Bruno formula (`eq. (2)`): for real-analytic functions $f, h : \mathbb{R}
\to \mathbb{R}$ at $h(t)$ and $t$ respectively,
$\frac{\mathrm{d}^n}{\mathrm{d}t^n} (f \circ h)(t) =
\sum_{k=0}^n f^{(k)}(h(t))\, B_{n, k}(h'(t), h''(t), \dots, h^{(n-k+1)}(t))$. -/
theorem iteratedDeriv_comp_eq_sum_incompleteBellPoly {f h : ℝ → ℝ} {t : ℝ}
    (hf : AnalyticAt ℝ f (h t)) (hh : AnalyticAt ℝ h t) (n : ℕ) :
    iteratedDeriv n (f ∘ h) t =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f (h t) *
          Combinatorics.incompleteBellPoly n k (fun m ↦ iteratedDeriv m h t) := by
  have hcomp : TauCeti.taylorSeries (f ∘ h) t =
      (TauCeti.taylorSeries f (h t)).subst
        (PowerSeries.expGenSeries (fun m ↦ iteratedDeriv m h t)) := by
    rw [← taylorSeries_sub_C_eq_expGenSeries hh]
    ext m
    exact coeff_taylorSeries_comp m hf hh
  rw [iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (hf.comp hh) n, hcomp,
    coeff_subst_expGenSeries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← iteratedDeriv_eq_factorial_mul_coeff_taylorSeries hf k]

/-- Homogeneity property of incomplete Bell polynomials (`eq. (5)`):
$B_{n, k}(a b x_1, a b^2 x_2, \dots, a b^{n-k+1} x_{n-k+1}) =
a^k b^n B_{n, k}(x_1, x_2, \dots, x_{n-k+1})$. -/
theorem incompleteBellPoly_smul_pow (n k : ℕ) (a b : ℝ) (x : ℕ → ℝ) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ a * b ^ m * x m) =
      a ^ k * b ^ n * Combinatorics.incompleteBellPoly n k x := by
  have hfun : (fun m ↦ a * b ^ m * x m) = fun m ↦ a * (b ^ m * x m) := by ext m; ring
  rw [hfun, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_pow_mul]
  ring

/-- Stirling specialization of incomplete Bell polynomials (`eq. (12)`):
$B_{n, k}(1, 1, \dots, 1) = S(n, k)$. -/
theorem incompleteBellPoly_const_one_eq_stirlingSecond (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun _ ↦ (1 : ℝ)) = (Nat.stirlingSecond n k : ℝ) :=
  Combinatorics.incompleteBellPoly_const_one n k

private lemma degExp_pow_natCast (a lam : ℝ) (l : ℕ) :
    (PowerSeries.degExp a lam) ^ l = PowerSeries.degExp a (lam * (l : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ih, ← PowerSeries.degExp_add]
    congr 1; push_cast; ring

private lemma incompleteBellPoly_degenerateDescFactorial (a lam : ℝ) (n k : ℕ) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial a lam m) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ l * (k.choose l : ℝ) *
            degenerateDescFactorial a (lam * (l : ℝ)) n := by
  have hexp : PowerSeries.expGenSeries (fun m ↦ degenerateDescFactorial a lam m) =
      PowerSeries.degExp a lam - 1 := by
    ext m
    cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_degExp,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero, Algebra.smul_def,
        eq_ratCast]
  have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k
    (fun m ↦ degenerateDescFactorial a lam m)
  rw [PowerSeries.coeff_smul, smul_eq_mul, hexp, eq_ratCast, eq_ratCast] at hbell
  push_cast at hbell
  have hbin : (PowerSeries.degExp a lam - 1) ^ k =
      (-1 : ℝ) ^ k • ∑ l ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ l * (k.choose l : ℝ)) • PowerSeries.degExp a (lam * (l : ℝ)) := by
    rw [sub_eq_add_neg, add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [degExp_pow_natCast]
    have hneg : ((-1 : ℝ⟦X⟧) ^ (k - l)) = PowerSeries.C ((-1 : ℝ) ^ (k - l)) := by simp
    have hsign : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ l * (k.choose l : ℝ)) =
        (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) := by
      have hkl : (-1 : ℝ) ^ k = (-1 : ℝ) ^ l * (-1 : ℝ) ^ (k - l) := by
        rw [← pow_add, Nat.add_sub_of_le hlk]
      have hsq : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hkl]
      linear_combination (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) * hsq
    rw [hneg, smul_smul, PowerSeries.smul_eq_C_mul,
      ← map_natCast (PowerSeries.C : ℝ →+* ℝ⟦X⟧), hsign, map_mul]
    ring
  rw [hbin, PowerSeries.coeff_smul, map_sum] at hbell
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_degExp, smul_eq_mul] at hbell
  simp only [Algebra.smul_def, eq_ratCast] at hbell
  push_cast at hbell
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg ((n.factorial : ℝ) * ·) hbell
  rw [← mul_assoc (n.factorial : ℝ) ((n.factorial : ℝ)⁻¹), mul_inv_cancel₀ hn0, one_mul] at hmul
  rw [← hmul, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
  field_simp [hn0, Nat.factorial_ne_zero k]

/-- Falling-factorial evaluation of incomplete Bell polynomials (`eq. (15)`):
$B_{n, k}(\langle \lambda \rangle_1, \dots, \langle \lambda \rangle_{n-k+1}) =
\frac{(-1)^k}{k!} \sum_{l=0}^k (-1)^l \binom{k}{l} \langle \lambda l \rangle_n$. -/
theorem incompleteBellPoly_fallingFactorial_eq_sum (n k : ℕ) (lam : ℝ) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial 1 lam m) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ l * (k.choose l : ℝ) *
            degenerateDescFactorial 1 (lam * (l : ℝ)) n :=
  incompleteBellPoly_degenerateDescFactorial 1 lam n k

/-- Product-of-linear-factors evaluation of incomplete Bell polynomials (`eq. (14)`):
$B_{n, k}\!\left(1, 1 - \lambda, \dots, \prod_{q=0}^{n-k}(1 - q\lambda)\right) =
\frac{(-1)^k}{k!} \sum_{l=0}^k (-1)^l \binom{k}{l} \prod_{q=0}^{n-1}(l - q\lambda)$. -/
theorem incompleteBellPoly_prod_sub_eq_sum (n k : ℕ) (lam : ℝ) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial lam 1 m) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ l * (k.choose l : ℝ) * degenerateDescFactorial lam (l : ℝ) n := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [Combinatorics.incompleteBellPoly_const_one] using
      incompleteBellPoly_degenerateDescFactorial 0 1 n k
  · have hscale1 : (fun m ↦ degenerateDescFactorial lam 1 m) =
        fun m ↦ 1 * lam ^ m * degenerateDescFactorial 1 (lam⁻¹) m := by
      ext m; rw [one_mul, pow_mul_degenerateDescFactorial, mul_one, mul_inv_cancel₀ hlam]
    rw [hscale1, incompleteBellPoly_smul_pow, one_pow, one_mul,
      incompleteBellPoly_fallingFactorial_eq_sum, mul_left_comm (lam ^ n), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    rw [mul_left_comm (lam ^ n), pow_mul_degenerateDescFactorial, mul_one, ← mul_assoc,
      mul_inv_cancel₀ hlam, one_mul]

private lemma factorial_mul_ringChoose (x : ℝ) (m : ℕ) :
    (m.factorial : ℝ) * Ring.choose x m = degenerateDescFactorial 1 x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_smul_choose x (Nat.le_add_right m 1)
    simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul] at h
    rw [Nat.factorial_succ, degenerateDescFactorial_succ, mul_one, ← ih]
    push_cast at h ⊢
    rw [mul_comm ((m : ℝ) + 1) (m.factorial : ℝ), mul_assoc (m.factorial : ℝ), h]
    ring

private lemma degenerateDescFactorial_one_succ_eq_mul_ringChoose (x : ℝ) (m : ℕ) :
    degenerateDescFactorial 1 x (m + 1) = x * (m.factorial : ℝ) * Ring.choose (x - 1) m := by
  have h1 : degenerateDescFactorial 1 x (m + 1) = x * degenerateDescFactorial 1 (x - 1) m := by
    rw [degenerateDescFactorial_def, Finset.prod_range_succ', degenerateDescFactorial_def,
      mul_comm x]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, mul_one]
    refine congrArg (· * x) (Finset.prod_congr rfl fun k _ ↦ ?_)
    ring
  rw [h1, ← factorial_mul_ringChoose (x - 1) m, mul_assoc]

/-- Generalized-binomial form of the falling-factorial Bell polynomial identity (`eq. (17)`):
for $n \ge 1$ and $\lambda \neq 0$,
$B_{n, k}(\langle \lambda \rangle_1, \dots, \langle \lambda \rangle_{n-k+1}) =
(-1)^k \lambda \frac{(n - 1)!}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{\lambda l - 1}{n - 1}$. -/
theorem incompleteBellPoly_fallingFactorial_eq_sum_ringChoose {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial 1 lam m) =
      (-1 : ℝ) ^ k * lam * (((n - 1).factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
            Ring.choose (lam * (l : ℝ) - 1) (n - 1) := by
  rw [incompleteBellPoly_fallingFactorial_eq_sum,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
    show Finset.Ico 1 (k + 1) = Finset.Icc 1 k by ext; simp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.cast_zero, mul_zero, degenerateDescFactorial_zero_arg_succ, zero_add]
  have hterm :
      ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ l * (k.choose l : ℝ) *
            degenerateDescFactorial 1 (lam * (l : ℝ)) (m + 1) =
        lam * (m.factorial : ℝ) *
          ∑ l ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
              Ring.choose (lam * (l : ℝ) - 1) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    rw [degenerateDescFactorial_one_succ_eq_mul_ringChoose]
    ring
  rw [hterm]
  simp only [Nat.add_sub_cancel]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hlam, hk0]

/-- Generalized-binomial form of the linear-product Bell polynomial identity
(`main.tex`, Section 2): for $n \ge 1$ and $\lambda \neq 0$,
$B_{n, k}\!\left(1, 1 - \lambda, \dots, \prod_{q=0}^{n-k}(1 - q\lambda)\right) =
(-1)^k \frac{\lambda^{n - 1} (n - 1)!}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}$. -/
theorem incompleteBellPoly_prod_sub_eq_sum_ringChoose {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial lam 1 m) =
      (-1 : ℝ) ^ k * lam ^ (n - 1) * (((n - 1).factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
            Ring.choose ((l : ℝ) / lam - 1) (n - 1) := by
  have hscale : (fun m ↦ degenerateDescFactorial lam 1 m) =
      fun m ↦ 1 * lam ^ m * degenerateDescFactorial 1 (lam⁻¹) m := by
    ext m; rw [one_mul, pow_mul_degenerateDescFactorial, mul_one, mul_inv_cancel₀ hlam]
  rw [hscale, incompleteBellPoly_smul_pow, one_pow, one_mul,
    incompleteBellPoly_fallingFactorial_eq_sum_ringChoose hn k (inv_ne_zero hlam)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, inv_mul_eq_div]
  have hpre : lam ^ (m + 1) * ((-1 : ℝ) ^ k * lam⁻¹ * ((m.factorial : ℝ) / (k.factorial : ℝ))) =
      (-1 : ℝ) ^ k * lam ^ m * ((m.factorial : ℝ) / (k.factorial : ℝ)) := by
    rw [pow_succ]; field_simp [hlam]
  rw [← mul_assoc (lam ^ (m + 1)), hpre]

/-- Bridge between `Ring.choose` and Euler's Gamma-binomial coefficient `Real.gammaChoose` at
natural lower indices (`main.tex`, Section 2): for all $z \in \mathbb{R}$ with
$z + 1 \notin -\mathbb{N}$ and all $k \in \mathbb{N}$,
`Ring.choose z k = Real.gammaChoose z k`. -/
theorem ringChoose_eq_gammaChoose (z : ℝ) (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℝ)) (k : ℕ) :
    Ring.choose z k = Real.gammaChoose z k := by
  by_cases hnat : ∃ n : ℕ, z = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hnat
    rw [Ring.choose_natCast, Real.gammaChoose_natCast]
  · have hne : ∀ m : ℕ, z - (m : ℝ) ≠ 0 := fun m hm ↦ hnat ⟨m, by linarith⟩
    induction k with
    | zero =>
      rw [Ring.choose_zero_right, Nat.cast_zero,
        Real.gammaChoose_zero_right (Real.Gamma_ne_zero hz)]
    | succ k ih =>
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hrec : Ring.choose z (k + 1) = (z - (k : ℝ)) / ((k : ℝ) + 1) * Ring.choose z k := by
        have h := Ring.choose_smul_choose z (Nat.le_add_right k 1)
        simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
          nsmul_eq_mul] at h
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hk1]
        push_cast at h
        linarith
      rw [hrec, Nat.cast_succ, Real.gammaChoose_add_one_right hk1 (hne k), ih]

/-! ### Theorem 3.1: Explicit formula for degenerate Fubini-type numbers and counterexamples -/

private lemma degApostolEulerPoly_neg_half_eq (α x lam : ℝ) (n : ℕ) :
    degApostolEulerPoly (2 * α) x lam (-1 / 2) n =
      (2 : ℝ) ^ (3 * α) * degFubiniPoly α x lam n := by
  have hbase : (2 : ℝ) / ((-1 / 2 : ℝ) + 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hpow : ((2 : ℝ) / ((-1 / 2 : ℝ) + 1)) ^ (2 * α) =
      (2 : ℝ) ^ (3 * α) * (2 : ℝ) ^ α := by
    rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hgamma : ((-1 / 2 : ℝ) / ((-1 / 2 : ℝ) + 1)) = -1 := by norm_num
  have hser : degApostolEulerSeries (2 * α) x lam (-1 / 2) =
      PowerSeries.C ((2 : ℝ) ^ (3 * α)) * degFubiniSeries α x lam := by
    rw [degApostolEulerSeries_def, degFubiniSeries_def, fubiniKernelSeries_def, hpow, hgamma,
      map_neg, map_one, neg_one_mul, neg_sub, neg_mul, map_mul]
    ring
  rw [degApostolEulerPoly_def, degFubiniPoly_def, hser, PowerSeries.coeff_C_mul]
  ring

private lemma factorial_mul_coeff_fubiniKernelSeries (α lam : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (fubiniKernelSeries α lam) =
      ∑ k ∈ Finset.range (n + 1),
        degenerateDescFactorial 1 (-2 * α) k * (-1 : ℝ) ^ k *
          Combinatorics.incompleteBellPoly n k (fun m ↦ degenerateDescFactorial lam 1 m) := by
  have hneg : 1 - PowerSeries.degExp lam 1 =
      PowerSeries.expGenSeries (fun m ↦ -degenerateDescFactorial lam 1 m) := by
    ext m
    cases m with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_expGenSeries_succ, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), zero_sub, PowerSeries.coeff_degExp,
        Algebra.smul_def, eq_ratCast]
      ring
  rw [fubiniKernelSeries_def, hneg, coeff_subst_expGenSeries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfun : (fun m ↦ -degenerateDescFactorial lam 1 m) =
      fun m ↦ (-1 : ℝ) * (1 : ℝ) ^ m * degenerateDescFactorial lam 1 m := by ext m; ring
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, factorial_mul_ringChoose,
    hfun, incompleteBellPoly_smul_pow, one_pow, mul_one]
  ring

/-- Explicit formula for degenerate Fubini-type numbers $a_n^{(\alpha)}(\lambda)$ for $n \ge 1$
and $\lambda \neq 0$ (repaired Theorem 3.1, Eq. `(23)`):
$a_n^{(\alpha)}(\lambda) =
2^\alpha (n - 1)! \lambda^{n - 1} \sum_{k=1}^n \frac{(-2\alpha)_{k, 1}}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}$. -/
theorem degFubiniNum_eq_sum_ringChoose (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : lam ≠ 0) :
    degFubiniNum α lam n =
      (2 : ℝ) ^ α * ((n - 1).factorial : ℝ) * lam ^ (n - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (degenerateDescFactorial 1 (-2 * α) k / (k.factorial : ℝ)) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Ring.choose ((l : ℝ) / lam - 1) (n - 1) := by
  have hzero :
      Combinatorics.incompleteBellPoly n 0 (fun m ↦ degenerateDescFactorial lam 1 m) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Combinatorics.incompleteBellPoly_succ_zero m _
  rw [degFubiniNum_def, degFubiniPoly_def, degFubiniSeries_def, PowerSeries.degExp_zero_right,
    mul_one, PowerSeries.coeff_C_mul, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc,
    factorial_mul_coeff_fubiniKernelSeries, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp, hzero, mul_zero, zero_add,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  rw [incompleteBellPoly_prod_sub_eq_sum_ringChoose hn k hlam]
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (2 : ℝ) ^ α * degenerateDescFactorial 1 (-2 * α) k * lam ^ (n - 1) *
    (((n - 1).factorial : ℝ) / (k.factorial : ℝ)) *
    (∑ l ∈ Finset.Icc 1 k, (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
      Ring.choose ((l : ℝ) / lam - 1) (n - 1)) * hpow

/-- Explicit formula for degenerate Apostol--Euler values $E_n^{(2\alpha)}(0; \lambda; -1/2)$
for $n \ge 1$ and $\lambda \neq 0$ (repaired Theorem 3.1, Eq. `(24)`):
$E_n^{(2\alpha)}(0; \lambda; -1/2) =
2^{4\alpha} (n - 1)! \lambda^{n - 1} \sum_{k=1}^n \frac{(-2\alpha)_{k, 1}}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}$. -/
theorem degApostolEulerPoly_zero_neg_half_eq_sum_ringChoose (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : lam ≠ 0) :
    degApostolEulerPoly (2 * α) 0 lam (-1 / 2) n =
      (2 : ℝ) ^ (4 * α) * ((n - 1).factorial : ℝ) * lam ^ (n - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (degenerateDescFactorial 1 (-2 * α) k / (k.factorial : ℝ)) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Ring.choose ((l : ℝ) / lam - 1) (n - 1) := by
  rw [degApostolEulerPoly_neg_half_eq, ← degFubiniNum_def,
    degFubiniNum_eq_sum_ringChoose α hn hlam, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 3 * α + α = 4 * α by ring]

/-- Explicit Euler Gamma-binomial formula for degenerate Fubini-type numbers
$a_n^{(\alpha)}(\lambda)$ for $n \ge 1$ and $\lambda > 0$ (repaired Theorem 3.1, Eq. `(23)`):
$a_n^{(\alpha)}(\lambda) =
2^\alpha (n - 1)! \lambda^{n - 1} \sum_{k=1}^n \frac{(-2\alpha)_{k, 1}}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}$. -/
theorem degFubiniNum_eq_sum_gammaChoose (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    degFubiniNum α lam n =
      (2 : ℝ) ^ α * ((n - 1).factorial : ℝ) * lam ^ (n - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (degenerateDescFactorial 1 (-2 * α) k / (k.factorial : ℝ)) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Real.gammaChoose ((l : ℝ) / lam - 1) (n - 1) := by
  rw [degFubiniNum_eq_sum_ringChoose α hn hlam.ne']
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦
    congrArg (_ * ·) (Finset.sum_congr rfl fun l hl ↦ ?_))
  have hl1 : (0 : ℝ) < l := Nat.cast_pos.mpr (Finset.mem_Icc.mp hl).1
  rw [ringChoose_eq_gammaChoose _ (fun m hm ↦ by
    have hpos : (0 : ℝ) < (l : ℝ) / lam := div_pos hl1 hlam
    linarith [Nat.cast_nonneg (α := ℝ) m]), Nat.cast_sub hn, Nat.cast_one]

/-- Explicit Euler Gamma-binomial formula for degenerate Apostol--Euler values
$E_n^{(2\alpha)}(0; \lambda; -1/2)$ for $n \ge 1$ and $\lambda > 0$ (repaired Theorem 3.1,
Eq. `(24)`):
$E_n^{(2\alpha)}(0; \lambda; -1/2) =
2^{4\alpha} (n - 1)! \lambda^{n - 1} \sum_{k=1}^n \frac{(-2\alpha)_{k, 1}}{k!}
\sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}$. -/
theorem degApostolEulerPoly_zero_neg_half_eq_sum_gammaChoose (α : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    degApostolEulerPoly (2 * α) 0 lam (-1 / 2) n =
      (2 : ℝ) ^ (4 * α) * ((n - 1).factorial : ℝ) * lam ^ (n - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (degenerateDescFactorial 1 (-2 * α) k / (k.factorial : ℝ)) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Real.gammaChoose ((l : ℝ) / lam - 1) (n - 1) := by
  rw [degApostolEulerPoly_neg_half_eq, ← degFubiniNum_def,
    degFubiniNum_eq_sum_gammaChoose α hn hlam, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 3 * α + α = 4 * α by ring]

/-- Counterexample to `main.tex` Eq. `(23)` at
$(n, \alpha, \lambda) = (1, 1, 1)$ under both `Ring.choose` and `Real.gammaChoose`: the true
value is $a_1^{(1)}(1) = 4$, whereas the source paper's Eq. `(23)` evaluates to $-1 / 2$. -/
theorem eq23_counterexample :
    degFubiniNum 1 1 1 = 4 ∧
      (((1 - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -1 / 2 ∧
      (((1 - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -1 / 2 ∧
      degFubiniNum 1 1 1 ≠
        (((1 - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 1,
            (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
              ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) ∧
      degFubiniNum 1 1 1 ≠
        (((1 - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 1,
            (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
              ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) := by
  have htrue : degFubiniNum 1 1 1 = 4 := by
    rw [degFubiniNum_eq_sum_ringChoose 1 le_rfl one_ne_zero]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have hwrongRing :
      (((1 - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k, (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
              Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -1 / 2 := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have hwrongGamma :
      (((1 - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((1 : ℝ) + (k : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k, (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
              Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -1 / 2 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, sub_self,
      Real.gammaChoose_zero_zero]
    norm_num [Nat.factorial]
  exact ⟨htrue, hwrongRing, hwrongGamma, by rw [htrue, hwrongRing]; norm_num,
    by rw [htrue, hwrongGamma]; norm_num⟩

/-- Counterexample to `main.tex` Eq. `(24)` at
$(n, \alpha, \lambda) = (1, 1, 1)$ under both `Ring.choose` and `Real.gammaChoose`: the true
value is $E_1^{(2)}(0; 1; -1/2) = 32$, whereas the source paper's Eq. `(24)` evaluates to $-4$. -/
theorem eq24_counterexample :
    degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 = 32 ∧
      (((1 - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -4 ∧
      (((1 - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -4 ∧
      degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 ≠
        (((1 - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 1,
            (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
              ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) ∧
      degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 ≠
        (((1 - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 1,
            (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
              ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) := by
  have htrue : degApostolEulerPoly (2 * 1) 0 1 (-1 / 2) 1 = 32 := by
    rw [degApostolEulerPoly_zero_neg_half_eq_sum_ringChoose 1 le_rfl one_ne_zero]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have hwrongRing :
      (((1 - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k, (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
              Ring.choose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -4 := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num [Nat.factorial]
  have hwrongGamma :
      (((1 - 1).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 1,
          (degenerateDescFactorial 1 (-2 * (1 : ℝ)) k / (2 : ℝ) ^ ((k : ℝ) - 2 * (1 : ℝ))) *
            ((-1 : ℝ) ^ k / ((1 : ℝ) ^ (k - 1) * (k.factorial : ℝ))) *
            ∑ l ∈ Finset.Icc 1 k, (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
              Real.gammaChoose ((1 : ℝ) * (l : ℝ) - 1) (1 - 1)) = -4 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one, sub_self,
      Real.gammaChoose_zero_zero]
    norm_num [Nat.factorial]
  exact ⟨htrue, hwrongRing, hwrongGamma, by rw [htrue, hwrongRing]; norm_num,
    by rw [htrue, hwrongGamma]; norm_num⟩

/-- Universally quantified refutation of the source paper's Eq. `(23)` under `Ring.choose` and
all standing and local hypotheses. -/
theorem not_source_eq23 :
    ¬ (∀ (α : ℝ) (n : ℕ), 1 ≤ n → ∀ lam : ℝ, lam ≠ 0 →
      degFubiniNum α lam n =
        ((n - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 n,
            (degenerateDescFactorial 1 (-2 * α) k / (2 : ℝ) ^ (α + (k : ℝ))) *
              ((-1 : ℝ) ^ k / (lam ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Ring.choose (lam * (l : ℝ) - 1) (n - 1)) :=
  fun h ↦ eq23_counterexample.2.2.2.1 (h 1 1 le_rfl 1 one_ne_zero)

/-- Universally quantified refutation of the source paper's Eq. `(24)` under `Ring.choose` and
all standing and local hypotheses. -/
theorem not_source_eq24 :
    ¬ (∀ (α : ℝ) (n : ℕ), 1 ≤ n → ∀ lam : ℝ, lam ≠ 0 →
      degApostolEulerPoly (2 * α) 0 lam (-1 / 2) n =
        ((n - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 n,
            (degenerateDescFactorial 1 (-2 * α) k / (2 : ℝ) ^ ((k : ℝ) - 2 * α)) *
              ((-1 : ℝ) ^ k / (lam ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Ring.choose (lam * (l : ℝ) - 1) (n - 1)) :=
  fun h ↦ eq24_counterexample.2.2.2.1 (h 1 1 le_rfl 1 one_ne_zero)

/-- Universally quantified refutation of the source paper's Eq. `(23)` under `Real.gammaChoose`
and all standing and local hypotheses. -/
theorem not_source_eq23_gammaChoose :
    ¬ (∀ (α : ℝ) (n : ℕ), 1 ≤ n → ∀ lam : ℝ, lam ≠ 0 →
      degFubiniNum α lam n =
        ((n - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 n,
            (degenerateDescFactorial 1 (-2 * α) k / (2 : ℝ) ^ (α + (k : ℝ))) *
              ((-1 : ℝ) ^ k / (lam ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Real.gammaChoose (lam * (l : ℝ) - 1) (n - 1)) := fun h ↦ by
  have h1 := h 1 1 le_rfl 1 one_ne_zero
  rw [Nat.cast_one] at h1
  exact eq23_counterexample.2.2.2.2 h1

/-- Universally quantified refutation of the source paper's Eq. `(24)` under `Real.gammaChoose`
and all standing and local hypotheses. -/
theorem not_source_eq24_gammaChoose :
    ¬ (∀ (α : ℝ) (n : ℕ), 1 ≤ n → ∀ lam : ℝ, lam ≠ 0 →
      degApostolEulerPoly (2 * α) 0 lam (-1 / 2) n =
        ((n - 1).factorial : ℝ) *
          ∑ k ∈ Finset.Icc 1 n,
            (degenerateDescFactorial 1 (-2 * α) k / (2 : ℝ) ^ ((k : ℝ) - 2 * α)) *
              ((-1 : ℝ) ^ k / (lam ^ (k - 1) * (k.factorial : ℝ))) *
              ∑ l ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ l * (l : ℝ) * (k.choose l : ℝ) *
                  Real.gammaChoose (lam * (l : ℝ) - 1) (n - 1)) := fun h ↦ by
  have h1 := h 1 1 le_rfl 1 one_ne_zero
  rw [Nat.cast_one] at h1
  exact eq24_counterexample.2.2.2.2 h1

/-! ### Theorem 3.2: Explicit formulas for Fubini-type polynomials and numbers -/

/-- Explicit formula for Fubini-type numbers $a_n^{(\alpha)}$ in terms of Stirling numbers of the
second kind (Theorem 3.2, Eq. `(11)`):
$a_n^{(\alpha)} = 2^\alpha \sum_{i=0}^n (-2\alpha)_{i, 1} (-1)^i S(n, i)$. -/
theorem fubiniTypeNum_eq_sum_stirlingSecond (α : ℝ) (n : ℕ) :
    fubiniTypeNum α n =
      (2 : ℝ) ^ α *
        ∑ i ∈ Finset.range (n + 1),
          degenerateDescFactorial 1 (-2 * α) i * (-1 : ℝ) ^ i *
            (Nat.stirlingSecond n i : ℝ) := by
  rw [fubiniTypeNum_def, fubiniTypePoly_def, degFubiniPoly_def, degFubiniSeries_def,
    PowerSeries.degExp_zero_right, mul_one, PowerSeries.coeff_C_mul, ← mul_assoc,
    mul_comm (n.factorial : ℝ), mul_assoc, factorial_mul_coeff_fubiniKernelSeries]
  simp only [degenerateDescFactorial_zero_left, one_pow,
    incompleteBellPoly_const_one_eq_stirlingSecond]

/-- Explicit formula for Fubini-type polynomials $a_n^{(\alpha)}(x)$ in terms of Stirling numbers
of the second kind (Theorem 3.2):
$a_n^{(\alpha)}(x) =
2^\alpha \sum_{k=0}^n \binom{n}{k}
\sum_{i=0}^k (-2\alpha)_{i, 1} (-1)^i S(k, i) x^{n - k}$. -/
theorem fubiniTypePoly_eq_sum_stirlingSecond (α x : ℝ) (n : ℕ) :
    fubiniTypePoly α x n =
      (2 : ℝ) ^ α *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (∑ i ∈ Finset.range (k + 1),
              degenerateDescFactorial 1 (-2 * α) i * (-1 : ℝ) ^ i *
                (Nat.stirlingSecond k i : ℝ)) *
            x ^ (n - k) := by
  rw [fubiniTypePoly_def, degFubiniPoly_def, degFubiniSeries_eq_zero_mul_degExp,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  change (n.factorial : ℝ) * (PowerSeries.coeff k (degFubiniSeries α 0 0) *
      PowerSeries.coeff (n - k) (PowerSeries.degExp 0 x)) = _
  rw [coeff_degFubiniSeries, ← fubiniTypePoly_def, ← fubiniTypeNum_def,
    fubiniTypeNum_eq_sum_stirlingSecond, PowerSeries.coeff_degExp,
    degenerateDescFactorial_zero_left, Algebra.smul_def, eq_ratCast, ← hch]
  push_cast
  field_simp [Nat.factorial_ne_zero k, Nat.factorial_ne_zero (n - k)]

/-- Explicit formula for generalized Apostol--Euler polynomials $E_n^{(2\alpha)}(x; -1/2)$
(Theorem 3.2, Eq. `(25)`):
$E_n^{(2\alpha)}(x; -1/2) =
2^{4\alpha} \sum_{k=0}^n \binom{n}{k}
\sum_{i=0}^k (-2\alpha)_{i, 1} (-1)^i S(k, i) x^{n - k}$. -/
theorem apostolEulerPoly_neg_half_eq_sum_stirlingSecond (α x : ℝ) (n : ℕ) :
    apostolEulerPoly (2 * α) x (-1 / 2) n =
      (2 : ℝ) ^ (4 * α) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (∑ i ∈ Finset.range (k + 1),
              degenerateDescFactorial 1 (-2 * α) i * (-1 : ℝ) ^ i *
                (Nat.stirlingSecond k i : ℝ)) *
            x ^ (n - k) := by
  rw [apostolEulerPoly_def, degApostolEulerPoly_neg_half_eq, ← fubiniTypePoly_def,
    fubiniTypePoly_eq_sum_stirlingSecond, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 3 * α + α = 4 * α by ring]

end Papers.arxiv_2104_08833
