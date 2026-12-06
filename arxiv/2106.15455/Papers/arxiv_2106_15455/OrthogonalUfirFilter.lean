module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_15455.ThomaeTransformations

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Orthogonal Unbiased FIR Low-Pass Filter

This module formalizes Section 4 of Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn
polynomials"* (`arXiv:2106.15455v1`), developing the zero-order discrete Hahn low-pass filter, its
$z$-domain and frequency-domain transfer functions, its Jacobi polynomial representation,
DC/Nyquist limits, explicit rational specializations, and exact frequency-domain integrals (the
orthogonal derivative limit Theorem 4.1 is formalized in
`Papers/arxiv-2106.15455/OrthogonalDerivative.lean`):

- `Papers.«arxiv-2106.15455».hahnLowPassFilter`: the discrete Hahn low-pass filter `(4.1)` and its
  specializations at $\beta = 0$, $\alpha = 0$, and $\alpha = 1$.
- `Papers.«arxiv-2106.15455».hahnFilterZTransform` and
  `Papers.«arxiv-2106.15455».hahnFilterFreqResponse`: the transfer function `(4.2)`, hypergeometric
  representations `(4.3)`, `(4.4)`, and `(4.5)`, Jacobi polynomial form, frequency specialization
  $z = e^{i\omega T}$, DC/Nyquist limits `(4.6)`, and explicit rational forms for
  $\alpha = 0, 1, 2$.
- `Papers.«arxiv-2106.15455».integral_hahnFilterFreqResponse` and
  `Papers.«arxiv-2106.15455».integral_norm_sq_hahnFilterFreqResponse`: exact closed-form integrals
  over $[0, 2\pi]$.

## Main declarations

* `Papers.«arxiv-2106.15455».hahnLowPassFilter`: discrete Hahn low-pass filter `(4.1)`.
* `Papers.«arxiv-2106.15455».hahnFilterZTransform`: $z$-domain transfer function `(4.2)`.
* `Papers.«arxiv-2106.15455».hahnFilterFreqResponse`: frequency-domain transfer function
  $H(e^{i\theta}, N, \alpha)$.
* `Papers.«arxiv-2106.15455».integral_hahnFilterFreqResponse`,
  `Papers.«arxiv-2106.15455».integral_norm_sq_hahnFilterFreqResponse`: exact $[0, 2\pi]$
  frequency integrals.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 4):
* `\label{4.0}` and lines 408–424: `Papers.«arxiv-2106.15455».hahnLowPassFilter`,
  `Papers.«arxiv-2106.15455».hahnLowPassFilter_eq_gamma`,
  `Papers.«arxiv-2106.15455».hahnLowPassFilter_beta_zero`,
  `Papers.«arxiv-2106.15455».hahnLowPassFilter_alpha_zero`,
  `Papers.«arxiv-2106.15455».hahnLowPassFilter_alpha_one`.
* `\label{4.0a}`: `Papers.«arxiv-2106.15455».hahnFilterZTransform`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_beta_zero`.
* `\label{4.0b}`: `Papers.«arxiv-2106.15455».hahnFilterZTransform_eq_twoF1_4_0b`.
* `\label{4.0c}`: `Papers.«arxiv-2106.15455».hahnFilterZTransform_beta_zero_eq_4_0c_nat`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_beta_zero_eq_4_0c_real`.
* `\label{4.1}` and lines 468–472:
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_beta_zero_eq_4_1`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_beta_zero_eq_jacobiPoly`,
  `Papers.«arxiv-2106.15455».hahnFilterFreqResponse_eq_4_1`.
* `\label{4.2a}` and lines 479, 490–492:
  `Papers.«arxiv-2106.15455».tendsto_hahnFilterFreqResponse_zero`,
  `Papers.«arxiv-2106.15455».tendsto_hahnFilterFreqResponse_two_pi`,
  `Papers.«arxiv-2106.15455».tendsto_hahnFilterFreqResponse_dc_atTop`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_alpha_zero`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_alpha_one`,
  `Papers.«arxiv-2106.15455».hahnFilterZTransform_alpha_two`.

## Formalization notes

* In Section 4 (lines 506–510), the preprint claims that both
  $\int_0^{2\pi} H(e^{j\omega T})\,d(\omega T)$ and
  $\int_0^{2\pi} |H(e^{j\omega T})|^2\,d(\omega T)$ equal zero. In fact, the $m = 0$ constant
  term in $H(e^{j\theta}, N, \alpha)$ integrates to $2\pi N! / (\alpha + 2)_N > 0$ (for
  $N \ge 1, \alpha > -2$), and the $L^2$ integral equals
  $2\pi \sum_{m=0}^{N-1} (N! (\alpha + 1)_m / ((\alpha + 2)_N m!))^2 > 0$; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_15455

open Filter Finset MeasureTheory Polynomial Hypergeometric
open scoped Nat Topology

section Definitions

/-- The zero-order discrete Hahn low-pass filter `(4.1)` (`\label{4.0}`):
$y(x, N) = \frac{N!}{(\alpha + 2)_N} \sum_{m=0}^{N-1} f(x + m)
\frac{(\alpha + 1)_m (\beta + 1)_{N - m}}{(N - m)!\, m!}$. -/
def hahnLowPassFilter {K : Type*} [Field K] (f : ℕ → K) (x N : ℕ) (α β : K) : K :=
  ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
    ∑ m ∈ range N,
      f (x + m) *
        (((ascPochhammer K m).eval (α + 1) * (ascPochhammer K (N - m)).eval (β + 1)) /
          (((N - m).factorial : K) * (m.factorial : K)))

/-- Definitional expansion of `hahnLowPassFilter`. -/
theorem hahnLowPassFilter_def {K : Type*} [Field K] (f : ℕ → K) (x N : ℕ) (α β : K) :
    hahnLowPassFilter f x N α β =
      ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
        ∑ m ∈ range N,
          f (x + m) *
            (((ascPochhammer K m).eval (α + 1) * (ascPochhammer K (N - m)).eval (β + 1)) /
              (((N - m).factorial : K) * (m.factorial : K))) := rfl

@[simp]
theorem hahnLowPassFilter_zero_window {K : Type*} [Field K] (f : ℕ → K) (x : ℕ) (α β : K) :
    hahnLowPassFilter f x 0 α β = 0 := by
  simp [hahnLowPassFilter_def]

/-- The $z$-domain transfer function `(4.2)` (`\label{4.0a}`) of the discrete Hahn low-pass filter:
$H(z, N) = \frac{N!}{(\alpha + 2)_N} \sum_{m=0}^{N-1}
\frac{(\alpha + 1)_m (\beta + 1)_{N - m}}{(N - m)!\, m!} z^{-m}$. -/
def hahnFilterZTransform {K : Type*} [Field K] (z : K) (N : ℕ) (α β : K) : K :=
  ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
    ∑ m ∈ range N,
      (((ascPochhammer K m).eval (α + 1) * (ascPochhammer K (N - m)).eval (β + 1)) /
        (((N - m).factorial : K) * (m.factorial : K))) * z⁻¹ ^ m

/-- Definitional expansion of `hahnFilterZTransform`. -/
theorem hahnFilterZTransform_def {K : Type*} [Field K] (z : K) (N : ℕ) (α β : K) :
    hahnFilterZTransform z N α β =
      ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
        ∑ m ∈ range N,
          (((ascPochhammer K m).eval (α + 1) * (ascPochhammer K (N - m)).eval (β + 1)) /
            (((N - m).factorial : K) * (m.factorial : K))) * z⁻¹ ^ m := rfl

/-- `hahnFilterZTransform` is `hahnLowPassFilter` applied to the impulse sequence `m ↦ z⁻¹ ^ m`. -/
theorem hahnFilterZTransform_eq_lowPass {K : Type*} [Field K] (z : K) (N : ℕ) (α β : K) :
    hahnFilterZTransform z N α β = hahnLowPassFilter (fun m ↦ z⁻¹ ^ m) 0 N α β := by
  rw [hahnFilterZTransform_def, hahnLowPassFilter_def]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [zero_add, mul_comm])

@[simp]
theorem hahnFilterZTransform_zero_window {K : Type*} [Field K] (z : K) (α β : K) :
    hahnFilterZTransform z 0 α β = 0 := by
  simp [hahnFilterZTransform_def]

/-- The frequency-domain transfer function $H(e^{i\theta}, N, \alpha)$ at $\beta = 0$. -/
def hahnFilterFreqResponse (θ : ℝ) (N : ℕ) (α : ℂ) : ℂ :=
  hahnFilterZTransform (Complex.exp ((θ : ℂ) * Complex.I)) N α 0

/-- Definitional expansion of `hahnFilterFreqResponse`. -/
theorem hahnFilterFreqResponse_def (θ : ℝ) (N : ℕ) (α : ℂ) :
    hahnFilterFreqResponse θ N α =
      hahnFilterZTransform (Complex.exp ((θ : ℂ) * Complex.I)) N α 0 := rfl

end Definitions

section Helpers

private lemma ascPochhammer_eval_two {R : Type*} [CommSemiring R] (N : ℕ) :
    (ascPochhammer R N).eval (2 : R) = ((N + 1).factorial : R) := by
  have h1 := ascPochhammer_eval_succ_left (R := R) N (1 : R)
  rw [one_add_one_eq_two, ascPochhammer_eval_one, one_mul] at h1
  rw [← h1, Nat.factorial_succ, Nat.cast_mul]

private lemma ascPochhammer_eval_three {R : Type*} [CommSemiring R] (N : ℕ) :
    2 * (ascPochhammer R N).eval (3 : R) = ((N + 2).factorial : R) := by
  have h1 := ascPochhammer_eval_succ_left (R := R) N (2 : R)
  rw [show (2 : R) + 1 = 3 by norm_num, ascPochhammer_eval_two] at h1
  rw [← h1, Nat.factorial_succ (N + 1), Nat.cast_mul]

private lemma ascPochhammer_eval_four {R : Type*} [CommSemiring R] (N : ℕ) :
    6 * (ascPochhammer R N).eval (4 : R) = ((N + 3).factorial : R) := by
  have h1 := ascPochhammer_eval_succ_left (R := R) N (3 : R)
  rw [show (3 : R) + 1 = 4 by norm_num] at h1
  calc 6 * (ascPochhammer R N).eval (4 : R)
      = 2 * (3 * (ascPochhammer R N).eval (4 : R)) := by ring
    _ = 2 * (ascPochhammer R (N + 1)).eval (3 : R) := by rw [← h1]
    _ = ((N + 3).factorial : R) := ascPochhammer_eval_three (N + 1)

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma zpow_one_sub_natCast {K : Type*} [DivisionRing K] (z : K) (n : ℕ) :
    z ^ (1 - ((n + 1 : ℕ) : ℤ)) = z⁻¹ ^ n := by
  have heq : 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
  rw [heq, zpow_neg, zpow_natCast, inv_pow]

private lemma integral_exp_int_mul_I_mul_ofReal (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero hkC Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt
          (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) θ := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt).const_mul (k : ℂ)).mul_const Complex.I
      refine (((Complex.hasDerivAt_exp _).comp θ hlin).div_const
        ((k : ℂ) * Complex.I)).congr_deriv ?_
      field_simp [hki]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have heq : (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [h2pi]; simp

private lemma ascPochhammer_eval_neg_natCast_eq' {K : Type*} [Field K] (n k : ℕ) :
    (ascPochhammer K k).eval (-(n : K)) = (-1 : K) ^ k * (n.choose k : K) * (k.factorial : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; ring

private lemma ascPochhammer_eval_split' {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (a : R) :
    (ascPochhammer R n).eval a =
      (ascPochhammer R k).eval a * (ascPochhammer R (n - k)).eval (a + k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add]

private lemma natCast_choose_succ_mul {K : Type*} [CommRing K] {r k : ℕ} (hkr : k ≤ r) :
    ((r + 1).choose (k + 1) : K) * ((k : K) + 1) = ((r : K) + 1) * (r.choose k : K) ∧
      (r.choose (k + 1) : K) * ((k : K) + 1) = (r.choose k : K) * ((r : K) - (k : K)) := by
  have h1 : (r.choose (k + 1) : K) * ((k : K) + 1) = (r.choose k : K) * ((r : K) - (k : K)) := by
    have hsub : ((r - k : ℕ) : K) = (r : K) - (k : K) := Nat.cast_sub hkr
    have hnat : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) :=
      Nat.choose_succ_right_eq r k
    have hcast := congrArg (Nat.cast (R := K)) hnat
    push_cast at hcast; rwa [← hsub]
  have hpas : ((r + 1).choose (k + 1) : K) = (r.choose k : K) + (r.choose (k + 1) : K) := by
    have hcast := congrArg (Nat.cast (R := K)) (Nat.choose_succ_succ r k)
    push_cast at hcast; exact hcast
  exact ⟨by rw [hpas]; linear_combination h1, h1⟩

private lemma terminating2F1_nat_succ_eq {K : Type*} [Field K] [CharZero K]
    (a N : ℕ) (hN : 1 ≤ N) (x : K) :
    terminating2F1 a (N : K) ((N : K) + 1) x =
      ∑ k ∈ range (a + 1),
        (-1 : K) ^ k * (a.choose k : K) * ((N : K) / ((N : K) + (k : K))) * x ^ k := by
  rw [terminating2F1_eq_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hNk : (N : K) + (k : K) ≠ 0 := by exact_mod_cast (by omega : N + k ≠ 0)
  have hpoch_rel : (ascPochhammer K k).eval (N : K) * ((N : K) + (k : K)) =
      (N : K) * (ascPochhammer K k).eval ((N : K) + 1) := by
    rw [← ascPochhammer_succ_eval, ← ascPochhammer_eval_succ_left]
  have hpoch_ne : (ascPochhammer K k).eval ((N : K) + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    have : (N : K) + 1 + (j : K) ≠ 0 := by exact_mod_cast (by omega : N + 1 + j ≠ 0)
    exact this (by linear_combination hj)
  rw [ascPochhammer_eval_neg_natCast_eq']
  set s := (-1 : K) ^ k
  field_simp [hfk, hNk, hpoch_ne]
  linear_combination s * (a.choose k : K) * x ^ k * hpoch_rel

private lemma sum_binomial_ascPochhammer_identity {K : Type*} [Field K] [CharZero K]
    (a N : ℕ) (hN : 1 ≤ N) (x : K) :
    (1 - x) ^ (a + 1) *
        ∑ m ∈ range N, ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * x ^ m =
      1 - ((ascPochhammer K N).eval ((a : K) + 1) / (N.factorial : K)) * x ^ N *
        terminating2F1 a (N : K) ((N : K) + 1) x := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  induction M with
  | zero =>
    rw [Nat.succ_eq_add_one, zero_add, sum_range_one, terminating2F1_nat_succ_eq a 1 le_rfl x]
    simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one, ascPochhammer_one, eval_X,
      Nat.factorial_one, pow_one]
    rw [sub_eq_add_neg, add_comm, add_pow, sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero]
    have hsum_eq :
        ∑ k ∈ range (a + 1), (1 : K) ^ (a + 1 - (k + 1)) * (-x) ^ (k + 1) *
          ((a + 1).choose (k + 1) : K) =
        -((a : K) + 1) * x * ∑ k ∈ range (a + 1),
          (-1 : K) ^ k * (a.choose k : K) * ((1 : K) / ((1 : K) + (k : K))) * x ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk1 : (1 : K) + (k : K) ≠ 0 := by exact_mod_cast (by omega : 1 + k ≠ 0)
      have hcomb := (natCast_choose_succ_mul (K := K) (Nat.lt_succ_iff.mp (mem_range.mp hk))).1
      rw [one_pow, one_mul, neg_pow, pow_succ' (-1 : K) k, neg_one_mul, pow_succ']
      set s := (-1 : K) ^ k
      field_simp [hk1]
      linear_combination -(s * x * x ^ k * hcomb)
    simp only [one_pow, one_mul] at hsum_eq
    rw [hsum_eq]; ring
  | succ M ih =>
    rw [Nat.succ_eq_add_one] at ih ⊢
    have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
    have hM2 : 1 ≤ M + 2 := Nat.succ_pos (M + 1)
    have hM1_cast : ((M + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    have hM2_cast : ((M + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (M + 1))
    have hM1_fac : ((M + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (M + 1).factorial_ne_zero
    rw [show M + 1 + 1 = M + 2 by omega, sum_range_succ, mul_add, ih hM1]
    have hcoeff : (ascPochhammer K (M + 2)).eval ((a : K) + 1) / ((M + 2).factorial : K) =
        ((ascPochhammer K (M + 1)).eval ((a : K) + 1) / ((M + 1).factorial : K)) *
          (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) := by
      rw [show M + 2 = (M + 1) + 1 by omega, ascPochhammer_succ_eval, Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [hM1_fac, hM2_cast]
    suffices hstep : (1 - x) ^ (a + 1) =
        terminating2F1 a ((M + 1 : ℕ) : K) (((M + 1 : ℕ) : K) + 1) x -
          (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) * x *
            terminating2F1 a ((M + 2 : ℕ) : K) (((M + 2 : ℕ) : K) + 1) x by
      rw [hcoeff, pow_succ]
      linear_combination
        ((ascPochhammer K (M + 1)).eval ((a : K) + 1) / ((M + 1).factorial : K)) *
        x ^ (M + 1) * hstep
    rw [terminating2F1_nat_succ_eq a (M + 1) hM1 x, terminating2F1_nat_succ_eq a (M + 2) hM2 x]
    have hbinom : (1 - x) ^ (a + 1) =
        ∑ k ∈ range (a + 2), (-1 : K) ^ k * ((a + 1).choose k : K) * x ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, neg_pow]; ring
    rw [hbinom, mul_sum, sum_range_succ',
      sum_range_succ (fun k ↦ (-1 : K) ^ (k + 1) * ((a + 1).choose (k + 1) : K) * x ^ (k + 1)),
      sum_range_succ' (fun k ↦ (-1 : K) ^ k * (a.choose k : K) *
        (((M + 1 : ℕ) : K) / (((M + 1 : ℕ) : K) + (k : K))) * x ^ k),
      sum_range_succ (fun k ↦ (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) * x *
        ((-1 : K) ^ k * (a.choose k : K) *
          (((M + 2 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K))) * x ^ k))]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero,
      div_self hM1_cast, Nat.choose_self]
    have hmid :
        ∑ k ∈ range a, (-1 : K) ^ (k + 1) * ((a + 1).choose (k + 1) : K) * x ^ (k + 1) =
        ∑ k ∈ range a, (-1 : K) ^ (k + 1) * (a.choose (k + 1) : K) *
            (((M + 1 : ℕ) : K) / (((M + 1 : ℕ) : K) + ((k + 1 : ℕ) : K))) * x ^ (k + 1) -
          ∑ k ∈ range a, (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) * x *
            ((-1 : K) ^ k * (a.choose k : K) *
              (((M + 2 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K))) * x ^ k) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hMk : ((M + 2 : ℕ) : K) + (k : K) ≠ 0 := by exact_mod_cast (by omega : M + 2 + k ≠ 0)
      have hMk' : ((M + 1 : ℕ) : K) + ((k + 1 : ℕ) : K) = ((M + 2 : ℕ) : K) + (k : K) := by
        push_cast; ring
      have hpas : ((a + 1).choose (k + 1) : K) = (a.choose k : K) + (a.choose (k + 1) : K) := by
        exact_mod_cast Nat.choose_succ_succ a k
      have hcomb := (natCast_choose_succ_mul (K := K) (Nat.le_of_lt (mem_range.mp hk))).2
      rw [hMk', pow_succ' (-1 : K) k, neg_one_mul, pow_succ', hpas]
      have hlhs : -(-1 : K) ^ k * ((a.choose k : K) + (a.choose (k + 1) : K)) * (x * x ^ k) =
          ((-1 : K) ^ k * (x * x ^ k)) * (-((a.choose k : K) + (a.choose (k + 1) : K))) := by ring
      have hrhs :
          -(-1 : K) ^ k * (a.choose (k + 1) : K) *
              (((M + 1 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K))) * (x * x ^ k) -
            (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) * x *
              ((-1 : K) ^ k * (a.choose k : K) *
                (((M + 2 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K))) * x ^ k) =
          ((-1 : K) ^ k * (x * x ^ k)) *
            (-(a.choose (k + 1) : K) * (((M + 1 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K))) -
              (((a : K) + 1 + ((M + 1 : ℕ) : K)) / ((M + 2 : ℕ) : K)) * (a.choose k : K) *
                (((M + 2 : ℕ) : K) / (((M + 2 : ℕ) : K) + (k : K)))) := by ring
      rw [hlhs, hrhs]
      refine congrArg (((-1 : K) ^ k * (x * x ^ k)) * ·) ?_
      field_simp [hM2_cast, hMk]
      push_cast
      linear_combination -hcomb
    have hMa : ((M + 2 : ℕ) : K) + (a : K) ≠ 0 := by exact_mod_cast (by omega : M + 2 + a ≠ 0)
    have heq : (a : K) + 1 + ((M + 1 : ℕ) : K) = ((M + 2 : ℕ) : K) + (a : K) := by
      push_cast; ring
    have hlast : (-1 : K) ^ (a + 1) * x ^ (a + 1) =
        -((((M + 2 : ℕ) : K) + (a : K)) / ((M + 2 : ℕ) : K) * x *
          ((-1 : K) ^ a * (((M + 2 : ℕ) : K) / (((M + 2 : ℕ) : K) + (a : K))) * x ^ a)) := by
      rw [pow_succ' (-1 : K) a, pow_succ' x a]
      field_simp [hM2_cast, hMa]
    rw [hmid, heq, hlast]; ring

private lemma sum_ascPochhammer_eq_terminating2F1_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (α z : K) (hα : (ascPochhammer K n).eval (α + 2) ≠ 0) :
    ∑ m ∈ range (n + 1), ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z ^ (n - m) =
      ((ascPochhammer K n).eval (α + 2) / (n.factorial : K)) *
        terminating2F1 n 1 (α + 2) (1 - z) := by
  let G : ℕ → K := fun r ↦
    ∑ k ∈ range (r + 1), (r.choose k : K) * (k.factorial : K) * (z - 1) ^ k *
      (ascPochhammer K (r - k)).eval (α + 2 + k)
  have hG_eq : ∀ r : ℕ, (ascPochhammer K r).eval (α + 2) ≠ 0 →
      G r = (ascPochhammer K r).eval (α + 2) * terminating2F1 r 1 (α + 2) (1 - z) := by
    intro r hr
    rw [terminating2F1_eq_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hck : (ascPochhammer K k).eval (α + 2) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkr hr
    rw [ascPochhammer_eval_neg_natCast_eq', ascPochhammer_eval_one, ascPochhammer_eval_split' hkr,
      show z - 1 = -(1 - z) by ring, neg_pow]
    field_simp [hfk, hck]
  have hF_eq : ∀ r : ℕ,
      ∑ m ∈ range (r + 1), ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z ^ (r - m) =
        G r / (r.factorial : K) := by
    intro r
    induction r with
    | zero => simp [G]
    | succ r ih =>
      have hfr : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [sum_range_succ]
      have hshift :
          ∑ m ∈ range (r + 1),
              ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z ^ (r + 1 - m) =
            z * ∑ m ∈ range (r + 1),
              ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z ^ (r - m) := by
        rw [mul_sum]
        exact sum_congr rfl fun m hm ↦ by
          rw [show r + 1 - m = (r - m) + 1 by
            have := Nat.lt_succ_iff.mp (mem_range.mp hm); omega, pow_succ']; ring
      rw [hshift, ih, Nat.sub_self, pow_zero, mul_one]
      suffices hG_rec : G (r + 1) =
          ((r + 1 : ℕ) : K) * z * G r + (ascPochhammer K (r + 1)).eval (α + 1) by
        rw [hG_rec, Nat.factorial_succ, Nat.cast_mul]; field_simp [hfr, hr1]
      have hGr_sum : G r =
          ∑ k ∈ range r, (r.choose k : K) * (k.factorial : K) * (z - 1) ^ k *
            (ascPochhammer K (r - k)).eval (α + 2 + k) +
            (r.factorial : K) * (z - 1) ^ r := by
        simp only [G]; rw [sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ascPochhammer_zero,
          eval_one, mul_one]
      have hGr1 : G (r + 1) =
          (ascPochhammer K (r + 1)).eval (α + 2) +
            ∑ k ∈ range r, ((r + 1).choose (k + 1) : K) * ((k + 1).factorial : K) *
              (z - 1) ^ (k + 1) * (ascPochhammer K (r - k)).eval (α + 2 + ((k + 1 : ℕ) : K)) +
            ((r + 1).factorial : K) * (z - 1) ^ (r + 1) := by
        simp only [G]; rw [sum_range_succ', sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, pow_zero, mul_one,
          one_mul, Nat.sub_zero, Nat.cast_zero, add_zero, Nat.choose_self, Nat.sub_self,
          ascPochhammer_zero, eval_one, Nat.succ_sub_succ]
        push_cast; ring
      have hGr_shift : G r =
          (ascPochhammer K r).eval (α + 2) +
            ∑ k ∈ range r, (r.choose (k + 1) : K) * ((k + 1).factorial : K) *
              (z - 1) ^ (k + 1) *
              (ascPochhammer K (r - (k + 1))).eval (α + 2 + ((k + 1 : ℕ) : K)) := by
        simp only [G]; rw [sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, pow_zero, mul_one,
          one_mul, Nat.sub_zero, Nat.cast_zero, add_zero]; ring
      have hmid :
          ∑ k ∈ range r, ((r + 1).choose (k + 1) : K) * ((k + 1).factorial : K) *
            (z - 1) ^ (k + 1) * (ascPochhammer K (r - k)).eval (α + 2 + ((k + 1 : ℕ) : K)) =
          ((r + 1 : ℕ) : K) *
              ∑ k ∈ range r, (r.choose k : K) * (k.factorial : K) * (z - 1) ^ (k + 1) *
                (ascPochhammer K (r - k)).eval (α + 2 + k) +
            ((r + 1 : ℕ) : K) *
              ∑ k ∈ range r, (r.choose (k + 1) : K) * ((k + 1).factorial : K) *
                (z - 1) ^ (k + 1) *
                (ascPochhammer K (r - (k + 1))).eval (α + 2 + ((k + 1 : ℕ) : K)) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkr : k < r := mem_range.mp hk
        obtain ⟨hcomb, hcomb2⟩ := natCast_choose_succ_mul (K := K) (le_of_lt hkr)
        have hpoch1 : (ascPochhammer K (r - k)).eval (α + 2 + ((k + 1 : ℕ) : K)) =
            (ascPochhammer K (r - (k + 1))).eval (α + 2 + ((k + 1 : ℕ) : K)) *
              (α + 2 + (r : K)) := by
          rw [show r - k = (r - (k + 1)) + 1 by omega, ascPochhammer_succ_eval,
            Nat.cast_sub (by omega)]
          push_cast; ring
        have hpoch2 : (ascPochhammer K (r - k)).eval (α + 2 + k) =
            (α + 2 + k) * (ascPochhammer K (r - (k + 1))).eval (α + 2 + ((k + 1 : ℕ) : K)) := by
          have h1 := ascPochhammer_eval_succ_left (r - (k + 1)) (α + 2 + (k : K))
          rw [show r - k = (r - (k + 1)) + 1 by omega,
            show α + 2 + ((k + 1 : ℕ) : K) = α + 2 + (k : K) + 1 by push_cast; ring, h1]
        rw [Nat.factorial_succ, Nat.cast_mul, hpoch1, hpoch2]; push_cast
        rw [← mul_assoc ((r + 1).choose (k + 1) : K), hcomb,
          ← mul_assoc (r.choose (k + 1) : K), hcomb2]; ring
      have hpoch_alpha : (ascPochhammer K (r + 1)).eval (α + 2) -
          ((r : K) + 1) * (ascPochhammer K r).eval (α + 2) =
          (ascPochhammer K (r + 1)).eval (α + 1) := by
        have h1 := ascPochhammer_eval_succ_left r (α + 1)
        rw [show α + 1 + 1 = α + 2 by ring] at h1
        rw [ascPochhammer_succ_eval, h1]; ring
      have hz_split : ((r + 1 : ℕ) : K) * z * G r =
          ((r + 1 : ℕ) : K) * ((z - 1) * G r) + ((r + 1 : ℕ) : K) * G r := by ring
      have hGr_sum_mul : (z - 1) * G r =
          ∑ k ∈ range r, (r.choose k : K) * (k.factorial : K) * (z - 1) ^ (k + 1) *
            (ascPochhammer K (r - k)).eval (α + 2 + k) +
            (r.factorial : K) * (z - 1) ^ (r + 1) := by
        rw [hGr_sum, mul_add, mul_sum]
        exact congrArg₂ (· + ·)
          (sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring)
          (by rw [pow_succ']; ring)
      rw [hGr1, hmid, hz_split, hGr_sum_mul]
      nth_rw 1 [hGr_shift]
      rw [mul_add, Nat.factorial_succ, Nat.cast_mul]; push_cast; linear_combination hpoch_alpha
  rw [hF_eq n, hG_eq n hα]
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfn]

private lemma ascPochhammer_tail_coeff_eq {α : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα_ne : (ascPochhammer ℝ N).eval (α + 2) ≠ 0) (k : ℕ) :
    ((α + 1) / ((N : ℝ) + α + 1)) *
        ordinaryHypergeometricCoefficient ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) k =
      ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
        ((ascPochhammer ℝ (k + N)).eval (α + 1) / ((k + N).factorial : ℝ)) := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hfkN : ((k + N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + N).factorial_ne_zero
  have hNa_ne : ((N : ℝ) + α + 1) ≠ 0 := by
    intro h0; apply hα_ne
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [ascPochhammer_succ_eval, show α + 2 + (M : ℝ) = ((M + 1 : ℕ) : ℝ) + α + 1 by
      push_cast; ring, h0, mul_zero]
  have hpoch_N1 : (ascPochhammer ℝ k).eval ((N : ℝ) + 1) * (N.factorial : ℝ) =
      ((k + N).factorial : ℝ) := by
    rw [add_comm k N, ← ascPochhammer_eval_one (S := ℝ) (N + k),
      ascPochhammer_eval_add N k (1 : ℝ), ascPochhammer_eval_one, add_comm (1 : ℝ) (N : ℝ)]; ring
  have hpoch_N1_ne : (ascPochhammer ℝ k).eval ((N : ℝ) + 1) ≠ 0 :=
    left_ne_zero_of_mul (hpoch_N1.symm ▸ hfkN)
  have hpoch_a1 : ((α + 1) / ((N : ℝ) + α + 1)) *
      (ascPochhammer ℝ k).eval ((N : ℝ) + α + 1) =
      (ascPochhammer ℝ (k + N)).eval (α + 1) / (ascPochhammer ℝ N).eval (α + 2) := by
    have hsucc_a := ascPochhammer_eval_succ_left (R := ℝ) N (α + 1)
    have hsucc_a' := ascPochhammer_succ_eval N (α + 1)
    rw [show α + 1 + 1 = α + 2 by ring] at hsucc_a
    have hrel : (α + 1) * (ascPochhammer ℝ N).eval (α + 2) =
        (ascPochhammer ℝ N).eval (α + 1) * ((N : ℝ) + α + 1) := by
      rw [← hsucc_a, hsucc_a']; ring
    rw [add_comm k N, ascPochhammer_eval_add N k (α + 1),
      show α + 1 + (N : ℝ) = (N : ℝ) + α + 1 by ring]
    field_simp [hα_ne, hNa_ne]
    linear_combination (ascPochhammer ℝ k).eval ((N : ℝ) + α + 1) * hrel
  calc ((α + 1) / ((N : ℝ) + α + 1)) *
          ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ((N : ℝ) + α + 1) *
            (k.factorial : ℝ) * ((ascPochhammer ℝ k).eval ((N : ℝ) + 1))⁻¹)
      = (((α + 1) / ((N : ℝ) + α + 1)) * (ascPochhammer ℝ k).eval ((N : ℝ) + α + 1)) *
          ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
          ((ascPochhammer ℝ k).eval ((N : ℝ) + 1))⁻¹ := by ring
    _ = ((ascPochhammer ℝ (k + N)).eval (α + 1) / (ascPochhammer ℝ N).eval (α + 2)) *
          1 * ((ascPochhammer ℝ k).eval ((N : ℝ) + 1))⁻¹ := by
        rw [hpoch_a1, inv_mul_cancel₀ hfk]
    _ = ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
          ((ascPochhammer ℝ (k + N)).eval (α + 1) / ((k + N).factorial : ℝ)) := by
        rw [← hpoch_N1]; field_simp [hfN, hpoch_N1_ne]

private lemma hasSum_ascPochhammer_zpow {z α : ℝ} (hz : 1 < |z|) :
    HasSum (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval (α + 1) / (m.factorial : ℝ)) * z⁻¹ ^ m)
      ((z / (z - 1)) ^ (α + 1)) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hz; linarith
  have hz1 : z ≠ 1 := fun h1 ↦ by rw [h1, abs_one] at hz; linarith
  have hzinv_lt : |z⁻¹| < 1 := by rw [abs_inv, inv_lt_one₀ (by positivity)]; exact hz
  have h1zinv_pos : 0 < 1 - z⁻¹ := by rw [abs_lt] at hzinv_lt; linarith
  have hinv_eq : (1 - z⁻¹)⁻¹ = z / (z - 1) := by field_simp [hz0, sub_ne_zero.mpr hz1]
  have hbinom_hg := Real.ordinaryHypergeometric_euler_transform (α + 1) 1 (c := 1) (x := z⁻¹)
    (fun k ↦ by positivity) hzinv_lt
  have hzero_hg : ordinaryHypergeometric (1 - (α + 1)) (1 - 1) 1 z⁻¹ = 1 := by
    rw [sub_self, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
    · simp
    · intro k hk
      have h0 : (ascPochhammer ℝ k).eval 0 = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨0, Nat.pos_of_ne_zero hk, by simp⟩
      simp [h0]
  rw [hzero_hg, mul_one, show (1 : ℝ) - (α + 1) - 1 = -(α + 1) by ring,
    Real.rpow_neg (le_of_lt h1zinv_pos), ← Real.inv_rpow (le_of_lt h1zinv_pos),
    hinv_eq] at hbinom_hg
  rw [← hbinom_hg]
  refine (hasSum_ordinaryHypergeometric (α + 1) 1 1 (by simpa using hzinv_lt)).congr_fun fun m ↦ ?_
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]

private lemma hasSum_ascPochhammer_zpow_tail {z α : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hz : 1 < |z|) (hα_ne : (ascPochhammer ℝ N).eval (α + 2) ≠ 0) :
    HasSum (fun k : ℕ ↦
      ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
        ((ascPochhammer ℝ (k + N)).eval (α + 1) / ((k + N).factorial : ℝ)) *
        z⁻¹ ^ (k + N))
      ((((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) * (z / (z - 1)) ^ (α + 1) *
        ordinaryHypergeometric (-α) (N : ℝ) ((N : ℝ) + 1) z⁻¹) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hz; linarith
  have hz1 : z ≠ 1 := fun h1 ↦ by rw [h1, abs_one] at hz; linarith
  have hzinv_lt : |z⁻¹| < 1 := by rw [abs_inv, inv_lt_one₀ (by positivity)]; exact hz
  have h1zinv_pos : 0 < 1 - z⁻¹ := by rw [abs_lt] at hzinv_lt; linarith
  have hinv_eq : (1 - z⁻¹)⁻¹ = z / (z - 1) := by field_simp [hz0, sub_ne_zero.mpr hz1]
  have hzz1_pos : 0 < z / (z - 1) := hinv_eq ▸ inv_pos.mpr h1zinv_pos
  have heuler2 := Real.ordinaryHypergeometric_euler_transform (-α) (N : ℝ)
    (c := (N : ℝ) + 1) (x := z⁻¹) (fun k ↦ by positivity) hzinv_lt
  rw [show ((N : ℝ) + 1) - -α - (N : ℝ) = α + 1 by ring,
    show ((N : ℝ) + 1) - -α = (N : ℝ) + α + 1 by ring,
    show ((N : ℝ) + 1) - (N : ℝ) = 1 by ring] at heuler2
  have hpow_cancel : (z / (z - 1)) ^ (α + 1) * (1 - z⁻¹) ^ (α + 1) = 1 := by
    rw [← Real.mul_rpow (le_of_lt hzz1_pos) (le_of_lt h1zinv_pos),
      show (z / (z - 1)) * (1 - z⁻¹) = 1 by field_simp [hz0, sub_ne_zero.mpr hz1], Real.one_rpow]
  have hsum2 := (hasSum_ordinaryHypergeometric ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1)
    (z := z⁻¹) (by simpa using hzinv_lt)).mul_left (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N)
  have hrhs_eq : (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) *
      ordinaryHypergeometric ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) z⁻¹ =
      (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) * (z / (z - 1)) ^ (α + 1) *
        ordinaryHypergeometric (-α) (N : ℝ) ((N : ℝ) + 1) z⁻¹ := by
    rw [heuler2]
    calc (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) *
            ordinaryHypergeometric ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) z⁻¹
        = (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) *
            ((z / (z - 1)) ^ (α + 1) * (1 - z⁻¹) ^ (α + 1)) *
            ordinaryHypergeometric ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) z⁻¹ := by
          rw [hpow_cancel, mul_one]
      _ = _ := by ring
  rw [← hrhs_eq]
  refine hsum2.congr_fun fun k ↦ ?_
  calc ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
          ((ascPochhammer ℝ (k + N)).eval (α + 1) / ((k + N).factorial : ℝ)) *
          z⁻¹ ^ (k + N)
      = (((α + 1) / ((N : ℝ) + α + 1)) *
          ordinaryHypergeometricCoefficient ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) k) *
          (z⁻¹ ^ N * z⁻¹ ^ k) := by
        rw [← ascPochhammer_tail_coeff_eq hN hα_ne k, ← pow_add, add_comm N k]
    _ = (((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) *
          (ordinaryHypergeometricCoefficient ((N : ℝ) + α + 1) 1 ((N : ℝ) + 1) k *
            z⁻¹ ^ k) := by ring

private lemma ascPochhammer_eval_ofReal (k : ℕ) (u : ℝ) :
    (ascPochhammer ℂ k).eval (u : ℂ) = (((ascPochhammer ℝ k).eval u : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun θ ↦ ∑ i ∈ t, f i θ) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | @insert x t hx iht =>
      intro hft
      have h1 : (fun θ ↦ ∑ i ∈ insert x t, f i θ) = fun θ ↦ f x θ + ∑ i ∈ t, f i θ := by
        ext θ; exact Finset.sum_insert hx
      rw [h1]
      exact (hft x (mem_insert_self x t)).add (iht fun i hi ↦ hft i (mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (mem_insert_self x s))
      (hint s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

end Helpers

section LowPassFilter

/-- Equation `(4.1)` (`\label{4.0}`) over `ℝ` expressed with `Real.Gamma (N + 1)` in place of
`N!`. -/
theorem hahnLowPassFilter_eq_gamma (f : ℕ → ℝ) (x N : ℕ) (α β : ℝ) :
    hahnLowPassFilter f x N α β =
      (Real.Gamma ((N : ℝ) + 1) / (ascPochhammer ℝ N).eval (α + 2)) *
        ∑ m ∈ range N,
          f (x + m) *
            (((ascPochhammer ℝ m).eval (α + 1) * (ascPochhammer ℝ (N - m)).eval (β + 1)) /
              (((N - m).factorial : ℝ) * (m.factorial : ℝ))) := by
  rw [hahnLowPassFilter_def, Real.Gamma_nat_eq_factorial]

/-- Specialization of `(4.1)` (`\label{4.0}`) at $\beta = 0$ (`Ufir.tex`, line 410):
$y(x, N) = \frac{N!}{(\alpha + 2)_N} \sum_{m=0}^{N-1} f(x + m) \frac{(\alpha + 1)_m}{m!}$. -/
theorem hahnLowPassFilter_beta_zero {K : Type*} [Field K] [CharZero K]
    (f : ℕ → K) (x N : ℕ) (α : K) :
    hahnLowPassFilter f x N α 0 =
      ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
        ∑ m ∈ range N, f (x + m) * ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) := by
  rw [hahnLowPassFilter_def]
  refine congrArg _ (sum_congr rfl fun m _ ↦ ?_)
  have hnm_ne : ((N - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - m).factorial_ne_zero
  rw [zero_add, ascPochhammer_eval_one]; congr 1; field_simp [hnm_ne]

/-- Specialization of `(4.1)` (`\label{4.0}`) at $\alpha = 0, \beta = 0$ (`Ufir.tex`, line 419):
the simple moving average $y(x, N) = \frac{1}{N + 1} \sum_{m=0}^{N-1} f(x + m)$. -/
theorem hahnLowPassFilter_alpha_zero {K : Type*} [Field K] [CharZero K]
    (f : ℕ → K) (x N : ℕ) :
    hahnLowPassFilter f x N 0 0 =
      (1 / ((N : K) + 1)) * ∑ m ∈ range N, f (x + m) := by
  rw [hahnLowPassFilter_beta_zero, zero_add, ascPochhammer_eval_two]
  have hN_ne : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hN1_ne : ((N : K) + 1) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have hpref : (N.factorial : K) / ((N + 1).factorial : K) = 1 / ((N : K) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hN_ne, hN1_ne]
  rw [hpref]
  refine congrArg _ (sum_congr rfl fun m _ ↦ ?_)
  rw [zero_add, ascPochhammer_eval_one, div_self (Nat.cast_ne_zero.mpr m.factorial_ne_zero),
    mul_one]

/-- Specialization of `(4.1)` (`\label{4.0}`) at $\alpha = 1, \beta = 0$ (`Ufir.tex`, line 423):
$y(x, N) = \frac{2}{(N + 1)(N + 2)} \sum_{m=0}^{N-1} (m + 1) f(x + m)$. -/
theorem hahnLowPassFilter_alpha_one {K : Type*} [Field K] [CharZero K]
    (f : ℕ → K) (x N : ℕ) :
    hahnLowPassFilter f x N 1 0 =
      (2 / (((N : K) + 1) * ((N : K) + 2))) *
        ∑ m ∈ range N, ((m : K) + 1) * f (x + m) := by
  rw [hahnLowPassFilter_beta_zero, show (1 : K) + 2 = 3 by norm_num]
  have hN1_ne : ((N : K) + 1) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have hN2_ne : ((N : K) + 2) ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
  have hpoch3 := ascPochhammer_eval_three (R := K) N
  have hpoch3_ne : (ascPochhammer K N).eval (3 : K) ≠ 0 := fun h0 ↦
    (Nat.cast_ne_zero.mpr (N + 2).factorial_ne_zero) (by rw [← hpoch3, h0, mul_zero])
  have hpref : (N.factorial : K) / (ascPochhammer K N).eval (3 : K) =
      2 / (((N : K) + 1) * ((N : K) + 2)) := by
    rw [div_eq_div_iff hpoch3_ne (mul_ne_zero hN1_ne hN2_ne)]
    calc (N.factorial : K) * (((N : K) + 1) * ((N : K) + 2))
        = ((N + 2).factorial : K) := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; push_cast; ring
      _ = 2 * (ascPochhammer K N).eval (3 : K) := hpoch3.symm
  rw [hpref]
  refine congrArg _ (sum_congr rfl fun m _ ↦ ?_)
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [one_add_one_eq_two, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hm_ne]

end LowPassFilter

section TransferFunction

/-- Specialization of the transfer function `(4.2)` (`\label{4.0a}`) at $\beta = 0$:
$H(z, N, \alpha) = \frac{N!}{(\alpha + 2)_N} \sum_{m=0}^{N-1} \frac{(\alpha + 1)_m}{m!} z^{-m}$. -/
theorem hahnFilterZTransform_beta_zero {K : Type*} [Field K] [CharZero K]
    (z : K) (N : ℕ) (α : K) :
    hahnFilterZTransform z N α 0 =
      ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) *
        ∑ m ∈ range N, ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z⁻¹ ^ m := by
  rw [hahnFilterZTransform_eq_lowPass, hahnLowPassFilter_beta_zero]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [zero_add, mul_comm])

/-- **Equation `(4.3)` (`\label{4.0b}`, `Ufir.tex`, lines 436–438)**:
For $\beta \notin \{-N, \dots, -1\}$ (i.e. $(\beta + 1)_N \ne 0$),
$H(z, N) = \frac{(\beta + 1)_N}{(\alpha + 2)_N} {}_2F_1(-N, \alpha + 1; -\beta - N; z^{-1}) -
\frac{(\alpha + 1)_N}{(\alpha + 2)_N} z^{-N}$. -/
theorem hahnFilterZTransform_eq_twoF1_4_0b {K : Type*} [Field K] [CharZero K]
    (z : K) (N : ℕ) (α β : K) (hβ : (ascPochhammer K N).eval (β + 1) ≠ 0) :
    hahnFilterZTransform z N α β =
      ((ascPochhammer K N).eval (β + 1) / (ascPochhammer K N).eval (α + 2)) *
          terminating2F1 N (α + 1) (-β - N) z⁻¹ -
        ((ascPochhammer K N).eval (α + 1) / (ascPochhammer K N).eval (α + 2)) * z⁻¹ ^ N := by
  by_cases hα2 : (ascPochhammer K N).eval (α + 2) = 0
  · simp [hahnFilterZTransform_def, hα2]
  rw [hahnFilterZTransform_def, terminating2F1_eq_sum, sum_range_succ, mul_add]
  have hN_ne : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hrev_N : (ascPochhammer K N).eval (-β - N) =
      (-1 : K) ^ N * (ascPochhammer K N).eval (β + 1) := by
    have h1 := ascPochhammer_eval_one_sub_sub_nat N (β + 1)
    rwa [show 1 - (β + 1) - (N : K) = -β - N by ring] at h1
  have htop :
      ((ascPochhammer K N).eval (β + 1) / (ascPochhammer K N).eval (α + 2)) *
        ((((ascPochhammer K N).eval (-(N : K)) * (ascPochhammer K N).eval (α + 1)) /
          ((N.factorial : K) * (ascPochhammer K N).eval (-β - N))) * z⁻¹ ^ N) =
      ((ascPochhammer K N).eval (α + 1) / (ascPochhammer K N).eval (α + 2)) * z⁻¹ ^ N := by
    rw [ascPochhammer_eval_neg_natCast_eq', Nat.choose_self, Nat.cast_one, mul_one, hrev_N]
    field_simp [hN_ne, hβ, hα2, (pow_ne_zero N (by norm_num) : ((-1 : K) ^ N) ≠ 0)]
  rw [htop, add_sub_cancel_right, mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmN : m ≤ N := le_of_lt (mem_range.mp hm)
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((N - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - m).factorial_ne_zero
  have hchoose : (N.choose m : K) * (m.factorial : K) * ((N - m).factorial : K) =
      (N.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN
  have hrev_m : (ascPochhammer K m).eval (-β - N) *
      (ascPochhammer K (N - m)).eval (β + 1) =
      (-1 : K) ^ m * (ascPochhammer K N).eval (β + 1) := by
    have h1 := ascPochhammer_eval_one_sub_sub_nat m (β + 1 + ((N - m : ℕ) : K))
    rw [show 1 - (β + 1 + ((N - m : ℕ) : K)) - (m : K) = -β - N by
      rw [Nat.cast_sub hmN]; ring] at h1
    calc (ascPochhammer K m).eval (-β - N) * (ascPochhammer K (N - m)).eval (β + 1)
        = (-1 : K) ^ m * ((ascPochhammer K (N - m)).eval (β + 1) *
            (ascPochhammer K m).eval (β + 1 + ((N - m : ℕ) : K))) := by rw [h1]; ring
      _ = (-1 : K) ^ m * (ascPochhammer K N).eval (β + 1) := by
          rw [← ascPochhammer_eval_add (N - m) m (β + 1), Nat.sub_add_cancel hmN]
  have hrev_m_ne : (ascPochhammer K m).eval (-β - N) ≠ 0 :=
    left_ne_zero_of_mul (hrev_m.symm ▸ mul_ne_zero (pow_ne_zero m (by norm_num)) hβ)
  rw [ascPochhammer_eval_neg_natCast_eq']
  field_simp [hm_ne, hnm_ne, hα2, hrev_m_ne, (pow_ne_zero m (by norm_num) : ((-1 : K) ^ m) ≠ 0)]
  simp only [one_div]
  have hsq : ((-1 : K) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (N.factorial : K) * (ascPochhammer K m).eval (α + 1) *
          (ascPochhammer K (N - m)).eval (β + 1) * (z⁻¹) ^ m *
          (ascPochhammer K m).eval (-β - N)
      = (N.factorial : K) * (ascPochhammer K m).eval (α + 1) *
          (-1 : K) ^ m * (ascPochhammer K N).eval (β + 1) * (z⁻¹) ^ m := by
        linear_combination (N.factorial : K) * (ascPochhammer K m).eval (α + 1) *
          (z⁻¹) ^ m * hrev_m
    _ = ((N.choose m : K) * (m.factorial : K) * ((N - m).factorial : K)) *
          (ascPochhammer K m).eval (α + 1) * (ascPochhammer K N).eval (β + 1) *
          (z⁻¹) ^ m * (-1 : K) ^ m := by
        rw [hchoose]; ring
    _ = _ := by ring

/-- **Equation `(4.4)` (`\label{4.0c}`, `Ufir.tex`, lines 442–445)** for non-negative integer
$\alpha = a \in \mathbb{N}$ over any characteristic-zero field `K` and $z \ne 0, 1$:
$H(z, N, a) = \left(\frac{z}{z - 1}\right)^{a + 1} \frac{N!}{(a + 2)_N} -
\frac{a + 1}{N + a + 1} z^{-N} \left(\frac{z}{z - 1}\right)^{a + 1}
{}_2F_1(-a, N; N + 1; z^{-1})$. -/
theorem hahnFilterZTransform_beta_zero_eq_4_0c_nat {K : Type*} [Field K] [CharZero K]
    (z : K) (N a : ℕ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    hahnFilterZTransform z N (a : K) 0 =
      (z / (z - 1)) ^ (a + 1) * ((N.factorial : K) / (ascPochhammer K N).eval ((a : K) + 2)) -
        (((a : K) + 1) / ((N : K) + (a : K) + 1)) * z⁻¹ ^ N * (z / (z - 1)) ^ (a + 1) *
          terminating2F1 a (N : K) ((N : K) + 1) z⁻¹ := by
  by_cases hN0 : N = 0
  · subst hN0
    have ha1 : ((a : K) + 1) ≠ 0 := by exact_mod_cast (by omega : a + 1 ≠ 0)
    have h2f1 : terminating2F1 a (0 : K) 1 z⁻¹ = 1 := by
      rw [terminating2F1_eq_sum, Finset.sum_eq_single 0]
      · simp only [ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
          div_one, pow_zero]
      · intro k _ hk0
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have h0 : (ascPochhammer K (m + 1)).eval (0 : K) = 0 := by
          rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨0, Nat.succ_pos m, by simp⟩
        simp only [h0, mul_zero, zero_div, zero_mul]
      · exact fun h0 ↦ False.elim (h0 (mem_range.mpr (Nat.succ_pos a)))
    simp only [Nat.cast_zero, zero_add, div_self ha1, pow_zero, mul_one, one_mul,
      ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one, h2f1,
      hahnFilterZTransform_zero_window]
    ring
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hz_sub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hpow_inv : (1 - z⁻¹) ^ (a + 1) * (z / (z - 1)) ^ (a + 1) = 1 := by
      have h1 : 1 - z⁻¹ = (z / (z - 1))⁻¹ := by field_simp [hz0, hz_sub_ne]
      rw [h1, ← mul_pow, inv_mul_cancel₀ (div_ne_zero hz0 hz_sub_ne), one_pow]
    have hN_ne : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hNa_ne : ((N : K) + (a : K) + 1) ≠ 0 := by exact_mod_cast (by omega : N + a + 1 ≠ 0)
    have hpoch_a2_ne : (ascPochhammer K N).eval ((a : K) + 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      have : (a : K) + 2 + (k : K) ≠ 0 := by exact_mod_cast (by omega : a + 2 + k ≠ 0)
      exact this (by linear_combination hk)
    have hratio : ((N.factorial : K) / (ascPochhammer K N).eval ((a : K) + 2)) *
        ((ascPochhammer K N).eval ((a : K) + 1) / (N.factorial : K)) =
        ((a : K) + 1) / ((N : K) + (a : K) + 1) := by
      have hshift : ((a : K) + 1) * (ascPochhammer K N).eval ((a : K) + 2) =
          (ascPochhammer K N).eval ((a : K) + 1) * ((N : K) + (a : K) + 1) := by
        have h1 := ascPochhammer_eval_succ_left N ((a : K) + 1)
        have h2 := ascPochhammer_succ_eval N ((a : K) + 1)
        rw [show (a : K) + 1 + 1 = (a : K) + 2 by ring] at h1
        rw [← h1, h2]; ring
      field_simp [hN_ne, hpoch_a2_ne, hNa_ne]; linear_combination -hshift
    rw [hahnFilterZTransform_beta_zero]
    set P := (N.factorial : K) / (ascPochhammer K N).eval ((a : K) + 2)
    set Q := (z / (z - 1)) ^ (a + 1)
    have h1 : P * ∑ m ∈ range N,
          ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * z⁻¹ ^ m =
        Q * P * ((1 - z⁻¹) ^ (a + 1) * ∑ m ∈ range N,
          ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * z⁻¹ ^ m) := by
      calc P * ∑ m ∈ range N,
              ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * z⁻¹ ^ m
          = P * (((1 - z⁻¹) ^ (a + 1) * Q) * ∑ m ∈ range N,
              ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * z⁻¹ ^ m) := by
            rw [hpow_inv, one_mul]
        _ = Q * P * ((1 - z⁻¹) ^ (a + 1) * ∑ m ∈ range N,
              ((ascPochhammer K m).eval ((a : K) + 1) / (m.factorial : K)) * z⁻¹ ^ m) := by ring
    rw [h1, sum_binomial_ascPochhammer_identity a N hN z⁻¹, mul_sub, mul_one]
    congr 1
    calc Q * P * (((ascPochhammer K N).eval ((a : K) + 1) / (N.factorial : K)) * z⁻¹ ^ N *
            terminating2F1 a (N : K) ((N : K) + 1) z⁻¹)
        = (P * ((ascPochhammer K N).eval ((a : K) + 1) / (N.factorial : K))) * z⁻¹ ^ N *
            Q * terminating2F1 a (N : K) ((N : K) + 1) z⁻¹ := by ring
      _ = (((a : K) + 1) / ((N : K) + (a : K) + 1)) * z⁻¹ ^ N * Q *
            terminating2F1 a (N : K) ((N : K) + 1) z⁻¹ := by rw [hratio]

/-- **Equation `(4.4)` (`\label{4.0c}`, `Ufir.tex`, lines 442–445)** for general real $\alpha
\in \mathbb{R}$,
$N \ge 1$, and $|z| > 1$ (`1 < |z|`) in terms of `ordinaryHypergeometric`:
$H(z, N, \alpha) = \left(\frac{z}{z - 1}\right)^{\alpha + 1} \frac{N!}{(\alpha + 2)_N} -
\frac{\alpha + 1}{N + \alpha + 1} z^{-N} \left(\frac{z}{z - 1}\right)^{\alpha + 1}
{}_2F_1(-\alpha, N; N + 1; z^{-1})$. -/
theorem hahnFilterZTransform_beta_zero_eq_4_0c_real {z α : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hz : 1 < |z|) (hα_ne : (ascPochhammer ℝ N).eval (α + 2) ≠ 0) :
    hahnFilterZTransform z N α 0 =
      (z / (z - 1)) ^ (α + 1) * ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) -
        ((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N * (z / (z - 1)) ^ (α + 1) *
          ordinaryHypergeometric (-α) (N : ℝ) ((N : ℝ) + 1) z⁻¹ := by
  let P : ℝ := (N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)
  have hfull : HasSum
      (fun m : ℕ ↦ P * (((ascPochhammer ℝ m).eval (α + 1) / (m.factorial : ℝ)) * z⁻¹ ^ m))
      (P * (z / (z - 1)) ^ (α + 1)) :=
    (hasSum_ascPochhammer_zpow hz).mul_left P
  have htail : HasSum
      (fun k : ℕ ↦
        P * (((ascPochhammer ℝ (k + N)).eval (α + 1) / ((k + N).factorial : ℝ)) * z⁻¹ ^ (k + N)))
      ((((α + 1) / ((N : ℝ) + α + 1)) * z⁻¹ ^ N) * (z / (z - 1)) ^ (α + 1) *
        ordinaryHypergeometric (-α) (N : ℝ) ((N : ℝ) + 1) z⁻¹) := by
    simpa only [P, mul_assoc] using hasSum_ascPochhammer_zpow_tail hN hz hα_ne
  have hsplit := (hasSum_nat_add_iff' N (f := fun m : ℕ ↦
    P * (((ascPochhammer ℝ m).eval (α + 1) / (m.factorial : ℝ)) * z⁻¹ ^ m))).mpr hfull
  have hsum_eq := hsplit.unique htail
  rw [← mul_sum] at hsum_eq
  rw [hahnFilterZTransform_beta_zero]
  dsimp only [P] at hsum_eq
  linarith

/-- **Equation `(4.5)` (`\label{4.1}`, `Ufir.tex`, line 463)** over any characteristic-zero
field `K`:
for $N \ge 1$, $z \ne 0$, and $(\alpha + 2)_N \ne 0$,
$H(z, N, \alpha) = \frac{N}{N + \alpha + 1} z^{1 - N} {}_2F_1(1 - N, 1; \alpha + 2; 1 - z)$. -/
theorem hahnFilterZTransform_beta_zero_eq_4_1 {K : Type*} [Field K] [CharZero K]
    (z : K) {N : ℕ} (hN : 1 ≤ N) (α : K) (hz : z ≠ 0)
    (hα : (ascPochhammer K N).eval (α + 2) ≠ 0) :
    hahnFilterZTransform z N α 0 =
      ((N : K) / ((N : K) + α + 1)) * z ^ (1 - (N : ℤ)) *
        terminating2F1 (N - 1) 1 (α + 2) (1 - z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, hahnFilterZTransform_beta_zero]
  have hα_n : (ascPochhammer K n).eval (α + 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.le_succ n) hα
  have hlhs_rewrite :
      ∑ m ∈ range (n + 1), ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z⁻¹ ^ m =
      z⁻¹ ^ n * ∑ m ∈ range (n + 1),
        ((ascPochhammer K m).eval (α + 1) / (m.factorial : K)) * z ^ (n - m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hzn : z ^ n = z ^ (n - m) * z ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [inv_pow, inv_pow]
    field_simp [pow_ne_zero m hz, pow_ne_zero n hz]
    rw [hzn]; ring
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hNa1 : ((n + 1 : ℕ) : K) + α + 1 ≠ 0 := fun h0 ↦ hα (by
    rw [ascPochhammer_succ_eval, show α + 2 + (n : K) = ((n + 1 : ℕ) : K) + α + 1 by
      push_cast; ring, h0, mul_zero])
  have hpref : (((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (α + 2)) *
      ((ascPochhammer K n).eval (α + 2) / (n.factorial : K)) =
      ((n + 1 : ℕ) : K) / (((n + 1 : ℕ) : K) + α + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval,
      show α + 2 + (n : K) = ((n + 1 : ℕ) : K) + α + 1 by push_cast; ring]
    field_simp [hfn, hα_n, hNa1]
  rw [hlhs_rewrite, sum_ascPochhammer_eq_terminating2F1_one n α z hα_n, zpow_one_sub_natCast]
  calc (((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (α + 2)) *
          (z⁻¹ ^ n * (((ascPochhammer K n).eval (α + 2) / (n.factorial : K)) *
            terminating2F1 n 1 (α + 2) (1 - z)))
      = ((((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (α + 2)) *
          ((ascPochhammer K n).eval (α + 2) / (n.factorial : K))) * z⁻¹ ^ n *
          terminating2F1 n 1 (α + 2) (1 - z) := by ring
    _ = _ := by rw [hpref]

/-- **Equation `(4.5)` (`\label{4.1}`, `Ufir.tex`, line 463)** in terms of
`ordinaryHypergeometric` over any
topological field of characteristic zero. -/
theorem hahnFilterZTransform_beta_zero_eq_4_1_ordinaryHypergeometric
    {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (z : K) {N : ℕ} (hN : 1 ≤ N) (α : K) (hz : z ≠ 0)
    (hα : (ascPochhammer K N).eval (α + 2) ≠ 0) :
    hahnFilterZTransform z N α 0 =
      ((N : K) / ((N : K) + α + 1)) * z ^ (1 - (N : ℤ)) *
        ordinaryHypergeometric (1 - (N : K)) 1 (α + 2) (1 - z) := by
  rw [hahnFilterZTransform_beta_zero_eq_4_1 z hN α hz hα,
    terminating2F1_eq_ordinaryHypergeometric, Nat.cast_sub hN, Nat.cast_one]
  congr 2; ring

/-- **Jacobi polynomial representation (`Ufir.tex`, line 468)**:
$H(z, N, \alpha) = \frac{N!}{(\alpha + 2)_N} z^{1 - N}
P_{N - 1}^{(\alpha + 1, -\alpha - N)}(2z - 1)$
for $N \ge 1$, $z \ne 0$, and $(\alpha + 2)_N \ne 0$. -/
theorem hahnFilterZTransform_beta_zero_eq_jacobiPoly
    {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    (z : K) {N : ℕ} (hN : 1 ≤ N) (α : K) (hz : z ≠ 0)
    (hα : (ascPochhammer K N).eval (α + 2) ≠ 0) :
    hahnFilterZTransform z N α 0 =
      ((N.factorial : K) / (ascPochhammer K N).eval (α + 2)) * z ^ (1 - (N : ℤ)) *
        (Polynomial.jacobiPoly K (α + 1) (-α - (N : K)) (N - 1)).eval (2 * z - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Nat.succ_sub_one, hahnFilterZTransform_beta_zero_eq_4_1_ordinaryHypergeometric z hN α hz hα]
  have hα_n : (ascPochhammer K n).eval (α + 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (Nat.le_succ n) hα
  have hα_cond : ∀ k < n, (α + 1) + 1 + k ≠ 0 := fun k hk h0 ↦ hα_n (by
    rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨k, hk, by linear_combination h0⟩)
  rw [Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric (α + 1) (-α - ((n + 1 : ℕ) : K))
    n hα_cond (2 * z - 1)]
  rw [show (1 - (2 * z - 1)) / 2 = 1 - z by ring,
    show (n : K) + (α + 1) + (-α - ((n + 1 : ℕ) : K)) + 1 = 1 by push_cast; ring,
    show 1 - ((n + 1 : ℕ) : K) = -(n : K) by push_cast; ring,
    show (α + 1) + 1 = α + 2 by ring]
  have hchoose : (n.factorial : K) * Ring.choose ((α + 1) + n) n =
      (ascPochhammer K n).eval (α + 2) := by
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 2) n
    rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
    convert h1 using 3; ring
  have hNa1 : ((n + 1 : ℕ) : K) + α + 1 ≠ 0 := fun h0 ↦ hα (by
    rw [ascPochhammer_succ_eval, show α + 2 + (n : K) = ((n + 1 : ℕ) : K) + α + 1 by
      push_cast; ring, h0, mul_zero])
  have hpref : (((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (α + 2)) *
      Ring.choose ((α + 1) + n) n =
      ((n + 1 : ℕ) : K) / (((n + 1 : ℕ) : K) + α + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval,
      show α + 2 + (n : K) = ((n + 1 : ℕ) : K) + α + 1 by push_cast; ring]
    field_simp [hα_n, hNa1]
    exact hchoose
  calc ((n.succ : ℕ) : K) / (((n.succ : ℕ) : K) + α + 1) * z ^ (1 - ((n.succ : ℕ) : ℤ)) *
          ordinaryHypergeometric (-(n : K)) 1 (α + 2) (1 - z)
      = ((((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (α + 2)) *
          Ring.choose ((α + 1) + n) n) * z ^ (1 - ((n.succ : ℕ) : ℤ)) *
          ordinaryHypergeometric (-(n : K)) 1 (α + 2) (1 - z) := by rw [← hpref]
    _ = (((n.succ).factorial : K) / (ascPochhammer K n.succ).eval (α + 2)) *
          z ^ (1 - ((n.succ : ℕ) : ℤ)) *
          (Ring.choose ((α + 1) + n) n *
            ordinaryHypergeometric (-(n : K)) 1 (α + 2) (1 - z)) := by ring

/-- Explicit exponential-sum expansion of the frequency response $H(e^{i\theta}, N, \alpha)$. -/
theorem hahnFilterFreqResponse_eq_sum (θ : ℝ) (N : ℕ) (α : ℂ) :
    hahnFilterFreqResponse θ N α =
      ((N.factorial : ℂ) / (ascPochhammer ℂ N).eval (α + 2)) *
        ∑ m ∈ range N,
          ((ascPochhammer ℂ m).eval (α + 1) / (m.factorial : ℂ)) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [hahnFilterFreqResponse_def, hahnFilterZTransform_beta_zero]
  refine congrArg _ (sum_congr rfl fun m _ ↦ congrArg _ ?_)
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring

/-- Continuity of $\theta \mapsto H(e^{i\theta}, N, \alpha)$ on $\mathbb{R}$. -/
theorem continuous_hahnFilterFreqResponse (N : ℕ) (α : ℂ) :
    Continuous (fun θ : ℝ ↦ hahnFilterFreqResponse θ N α) := by
  have heq : (fun θ : ℝ ↦ hahnFilterFreqResponse θ N α) =
      fun θ : ℝ ↦ ((N.factorial : ℂ) / (ascPochhammer ℂ N).eval (α + 2)) *
        ∑ m ∈ range N,
          ((ascPochhammer ℂ m).eval (α + 1) / (m.factorial : ℂ)) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := funext fun θ ↦
    hahnFilterFreqResponse_eq_sum θ N α
  rw [heq]
  exact continuous_const.mul (continuous_finset_sum' _ _ fun _ _ ↦ continuous_const.mul
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))

/-- Frequency-domain specialization of `(4.5)` (`\label{4.1}`, `Ufir.tex`, line 472) at $z =
e^{i\omega T}$. -/
theorem hahnFilterFreqResponse_eq_4_1 (ω T : ℝ) {N : ℕ} (hN : 1 ≤ N) (α : ℂ)
    (hα : (ascPochhammer ℂ N).eval (α + 2) ≠ 0) :
    hahnFilterFreqResponse (ω * T) N α =
      ((N : ℂ) / ((N : ℂ) + α + 1)) *
        Complex.exp ((1 - (N : ℂ)) * ((ω * T : ℝ) : ℂ) * Complex.I) *
        terminating2F1 (N - 1) 1 (α + 2)
          (1 - Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I)) := by
  rw [hahnFilterFreqResponse_def,
    hahnFilterZTransform_beta_zero_eq_4_1 _ hN α (Complex.exp_ne_zero _) hα]
  congr 2; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

/-- **DC limit `(4.6)` (`\label{4.2a}`, `Ufir.tex`, line 476)**:
$\lim_{\theta \to 0} H(e^{i\theta}, N, \alpha) = \frac{N}{N + \alpha + 1}$ for $N \ge 1$ and
$(\alpha + 2)_N \ne 0$. -/
theorem tendsto_hahnFilterFreqResponse_zero {N : ℕ} (hN : 1 ≤ N) (α : ℂ)
    (hα : (ascPochhammer ℂ N).eval (α + 2) ≠ 0) :
    Tendsto (fun θ : ℝ ↦ hahnFilterFreqResponse θ N α) (𝓝 0)
      (𝓝 ((N : ℂ) / ((N : ℂ) + α + 1))) := by
  have hval : hahnFilterFreqResponse 0 N α = (N : ℂ) / ((N : ℂ) + α + 1) := by
    rw [hahnFilterFreqResponse_def,
      hahnFilterZTransform_beta_zero_eq_4_1 _ hN α (Complex.exp_ne_zero _) hα]; simp
  rw [← hval]; exact (continuous_hahnFilterFreqResponse N α).tendsto 0

/-- **Nyquist / $2\pi$ periodicity limit `(4.6)` (`\label{4.2a}`, `Ufir.tex`, line 476)**:
$\lim_{\theta \to 2\pi} H(e^{i\theta}, N, \alpha) = \frac{N}{N + \alpha + 1}$ for $N \ge 1$ and
$(\alpha + 2)_N \ne 0$. -/
theorem tendsto_hahnFilterFreqResponse_two_pi {N : ℕ} (hN : 1 ≤ N) (α : ℂ)
    (hα : (ascPochhammer ℂ N).eval (α + 2) ≠ 0) :
    Tendsto (fun θ : ℝ ↦ hahnFilterFreqResponse θ N α) (𝓝 (2 * Real.pi))
      (𝓝 ((N : ℂ) / ((N : ℂ) + α + 1))) := by
  have hval : hahnFilterFreqResponse (2 * Real.pi) N α = (N : ℂ) / ((N : ℂ) + α + 1) := by
    rw [hahnFilterFreqResponse_def,
      hahnFilterZTransform_beta_zero_eq_4_1 _ hN α (Complex.exp_ne_zero _) hα]
    have hexp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [mul_assoc] using Complex.exp_two_pi_mul_I
    rw [hexp]; simp
  rw [← hval]; exact (continuous_hahnFilterFreqResponse N α).tendsto (2 * Real.pi)

/-- Frequency-parameter DC limit $\lim_{\omega \to 0} H(e^{i\omega T}, N, \alpha) =
\frac{N}{N + \alpha + 1}$ (`Ufir.tex`, line 476). -/
theorem tendsto_hahnFilterFreqResponse_omega_zero (T : ℝ) {N : ℕ} (hN : 1 ≤ N) (α : ℂ)
    (hα : (ascPochhammer ℂ N).eval (α + 2) ≠ 0) :
    Tendsto (fun ω : ℝ ↦ hahnFilterFreqResponse (ω * T) N α) (𝓝 0)
      (𝓝 ((N : ℂ) / ((N : ℂ) + α + 1))) := by
  have hmul : Tendsto (fun ω : ℝ ↦ ω * T) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.mul_const T).tendsto 0
  exact (tendsto_hahnFilterFreqResponse_zero hN α hα).comp hmul

/-- Frequency-parameter $2\pi$ limit $\lim_{\omega \to 2\pi / T} H(e^{i\omega T}, N, \alpha) =
\frac{N}{N + \alpha + 1}$ for $T \ne 0$ (`Ufir.tex`, line 476). -/
theorem tendsto_hahnFilterFreqResponse_omega_two_pi_div {T : ℝ} (hT : T ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (α : ℂ) (hα : (ascPochhammer ℂ N).eval (α + 2) ≠ 0) :
    Tendsto (fun ω : ℝ ↦ hahnFilterFreqResponse (ω * T) N α) (𝓝 (2 * Real.pi / T))
      (𝓝 ((N : ℂ) / ((N : ℂ) + α + 1))) := by
  have hmul : Tendsto (fun ω : ℝ ↦ ω * T) (𝓝 (2 * Real.pi / T)) (𝓝 (2 * Real.pi)) := by
    simpa [div_mul_cancel₀ _ hT] using (continuous_id.mul_const T).tendsto (2 * Real.pi / T)
  exact (tendsto_hahnFilterFreqResponse_two_pi hN α hα).comp hmul

/-- Large-window asymptotic DC gain (`Ufir.tex`, line 479):
$\lim_{N \to \infty} \frac{N}{N + \alpha + 1} = 1$ over $\mathbb{R}$. -/
theorem tendsto_hahnFilterFreqResponse_dc_atTop (α : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + α + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 - (α + 1) / ((N : ℝ) + α + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Tendsto.div_atTop tendsto_const_nhds
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (|α| + 2))] with N hN
  have hpos : (0 : ℝ) < (N : ℝ) + α + 1 := by
    have hlt : (Nat.ceil (|α| + 2) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
    have hle := Nat.le_ceil (|α| + 2)
    linarith [neg_abs_le α]
  field_simp [ne_of_gt hpos]; ring

/-- Explicit rational transfer function for $\alpha = 0$ (`Ufir.tex`, line 490):
$H(z, N, 0) = \frac{z^{1 - N}(z^N - 1)}{(N + 1)(z - 1)}$ for $z \ne 0, 1$. -/
theorem hahnFilterZTransform_alpha_zero {K : Type*} [Field K] [CharZero K]
    (z : K) (N : ℕ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    hahnFilterZTransform z N 0 0 =
      z ^ (1 - (N : ℤ)) * (z ^ N - 1) / (((N : K) + 1) * (z - 1)) := by
  cases N with
  | zero => simp
  | succ n =>
    have h40c := hahnFilterZTransform_beta_zero_eq_4_0c_nat z (n + 1) 0 hz0 hz1
    rw [Nat.cast_zero, zero_add, zero_add, zero_add, pow_one,
      terminating2F1_zero, ascPochhammer_eval_two] at h40c
    have hfac : (((n + 1).factorial : K) / ((n + 2).factorial : K)) =
        1 / (((n + 1 : ℕ) : K) + 1) := by
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero,
        (by exact_mod_cast (by omega : n + 2 ≠ 0) : ((n + 2 : ℕ) : K) ≠ 0)]
      push_cast; ring
    have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hn1 : ((n + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
    have hinv : (1 / z) * z = 1 := one_div_mul_cancel hz0
    have hzn : (1 / z) ^ n * z ^ (n + 1) = z := by
      rw [one_div, pow_succ, inv_pow]; field_simp [pow_ne_zero n hz0]
    rw [add_zero] at h40c
    rw [h40c, hfac, zpow_one_sub_natCast]; field_simp [hz0, hz_sub, hn1]
    rw [pow_succ' (1 / z) n]; linear_combination -(1 / z) ^ n * hinv - hzn

/-- Explicit rational transfer function for $\alpha = 1$ (`Ufir.tex`, line 491):
$H(z, N, 1) = \frac{2 z^{1 - N}(z^{N + 1} - (N + 1)z + N)}{(N + 1)(N + 2)(z - 1)^2}$
for $z \ne 0, 1$. -/
theorem hahnFilterZTransform_alpha_one {K : Type*} [Field K] [CharZero K]
    (z : K) (N : ℕ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    hahnFilterZTransform z N 1 0 =
      2 * z ^ (1 - (N : ℤ)) * (z ^ (N + 1) - ((N : K) + 1) * z + (N : K)) /
        (((N : K) + 1) * ((N : K) + 2) * (z - 1) ^ 2) := by
  cases N with
  | zero => simp
  | succ n =>
    have h40c := hahnFilterZTransform_beta_zero_eq_4_0c_nat z (n + 1) 1 hz0 hz1
    rw [Nat.cast_one, show (1 : K) + 2 = 3 by norm_num, show (1 : K) + 1 = 2 by norm_num,
      terminating2F1_nat_succ_eq 1 (n + 1) (by omega), sum_range_succ, sum_range_one] at h40c
    simp only [Nat.cast_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, Nat.choose_self, pow_one] at h40c
    have hpoch3 := ascPochhammer_eval_three (R := K) (n + 1)
    have hpoch3_ne : (ascPochhammer K (n + 1)).eval (3 : K) ≠ 0 := fun h0 ↦
      (Nat.cast_ne_zero.mpr (n + 3).factorial_ne_zero) (by rw [← hpoch3, h0, mul_zero])
    have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hn1 : ((n + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
    have hn2 : ((n + 1 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 2 ≠ 0)
    have hpref : (((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (3 : K)) =
        2 / (((n + 1 : ℕ) : K) + 1) / (((n + 1 : ℕ) : K) + 2) := by
      rw [div_div, div_eq_div_iff hpoch3_ne (mul_ne_zero hn1 hn2)]
      calc ((n + 1).factorial : K) * ((((n + 1 : ℕ) : K) + 1) * (((n + 1 : ℕ) : K) + 2))
          = ((n + 3).factorial : K) := by
            rw [Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1), Nat.cast_mul,
              Nat.cast_mul]; push_cast; ring
        _ = 2 * (ascPochhammer K (n + 1)).eval (3 : K) := hpoch3.symm
    rw [show ((n + 1 : ℕ) : K) + 1 + 1 = ((n + 1 : ℕ) : K) + 2 by ring] at h40c
    rw [h40c, hpref, div_pow, zpow_one_sub_natCast]
    simp only [inv_pow]
    field_simp [hz0, hz_sub, hn1, hn2, pow_ne_zero n hz0, pow_ne_zero (n + 1) hz0]
    rw [show n + 1 + 1 = n + 2 by omega, pow_add (z : K) n 2, pow_succ (z : K) n]
    ring

/-- Explicit rational transfer function for $\alpha = 2$ (`Ufir.tex`, line 492):
$H(z, N, 2) = \frac{3 z^{1 - N}(2 z^{N + 2} - (N + 1)(N + 2)z^2 + 2N(N + 2)z - N(N + 1))}
{(N + 1)(N + 2)(N + 3)(z - 1)^3}$ for $z \ne 0, 1$. -/
theorem hahnFilterZTransform_alpha_two {K : Type*} [Field K] [CharZero K]
    (z : K) (N : ℕ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    hahnFilterZTransform z N 2 0 =
      3 * z ^ (1 - (N : ℤ)) *
        (2 * z ^ (N + 2) - ((N : K) + 1) * ((N : K) + 2) * z ^ 2 +
          2 * (N : K) * ((N : K) + 2) * z - (N : K) * ((N : K) + 1)) /
        (((N : K) + 1) * ((N : K) + 2) * ((N : K) + 3) * (z - 1) ^ 3) := by
  cases N with
  | zero => simp
  | succ n =>
    have h40c := hahnFilterZTransform_beta_zero_eq_4_0c_nat z (n + 1) 2 hz0 hz1
    rw [Nat.cast_ofNat, show (2 : K) + 2 = 4 by norm_num, show (2 : K) + 1 = 3 by norm_num,
      terminating2F1_nat_succ_eq 2 (n + 1) (by omega), sum_range_succ, sum_range_succ,
      sum_range_one] at h40c
    simp only [Nat.cast_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, pow_one, Nat.choose_self, Nat.cast_ofNat] at h40c
    have hpoch4 := ascPochhammer_eval_four (R := K) (n + 1)
    have hpoch4_ne : (ascPochhammer K (n + 1)).eval (4 : K) ≠ 0 := fun h0 ↦
      (Nat.cast_ne_zero.mpr (n + 4).factorial_ne_zero) (by rw [← hpoch4, h0, mul_zero])
    have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hn1 : ((n + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
    have hn2 : ((n + 1 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 2 ≠ 0)
    have hn3 : ((n + 1 : ℕ) : K) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 1 + 3 ≠ 0)
    have hpref : (((n + 1).factorial : K) / (ascPochhammer K (n + 1)).eval (4 : K)) =
        6 / (((n + 1 : ℕ) : K) + 1) / (((n + 1 : ℕ) : K) + 2) / (((n + 1 : ℕ) : K) + 3) := by
      rw [div_div, div_div, div_eq_div_iff hpoch4_ne (mul_ne_zero hn1 (mul_ne_zero hn2 hn3))]
      calc ((n + 1).factorial : K) *
              ((((n + 1 : ℕ) : K) + 1) * ((((n + 1 : ℕ) : K) + 2) * (((n + 1 : ℕ) : K) + 3)))
          = ((n + 4).factorial : K) := by
            rw [Nat.factorial_succ (n + 3), Nat.factorial_succ (n + 2),
              Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
            push_cast; ring
        _ = 6 * (ascPochhammer K (n + 1)).eval (4 : K) := hpoch4.symm
    have hc21 : ((2 : ℕ).choose 1 : K) = 2 := by norm_num
    rw [show ((n + 1 : ℕ) : K) + 2 + 1 = ((n + 1 : ℕ) : K) + 3 by ring] at h40c
    rw [h40c, hpref, hc21, div_pow, zpow_one_sub_natCast]
    simp only [inv_pow]
    field_simp [hz0, hz_sub, hn1, hn2, hn3, pow_ne_zero n hz0, pow_ne_zero (n + 1) hz0,
      pow_ne_zero 2 hz0]
    rw [show n + 1 + 2 = n + 3 by omega, pow_add (z : K) n 3, pow_succ (z : K) n]
    ring

end TransferFunction

section FrequencyIntegrals

/-- **Exact first frequency integral on $[0, 2\pi]$ (`Ufir.tex`, lines 506–510)**:
for $N \ge 1$,
$\int_0^{2\pi} H(e^{i\theta}, N, \alpha)\,d\theta = \frac{2\pi\, N!}{(\alpha + 2)_N}$. -/
theorem integral_hahnFilterFreqResponse {N : ℕ} (hN : 1 ≤ N) (α : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), hahnFilterFreqResponse θ N α =
      (2 * Real.pi : ℂ) * ((N.factorial : ℂ) / (ascPochhammer ℂ N).eval (α + 2)) := by
  simp_rw [hahnFilterFreqResponse_eq_sum]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum (range N)
      (fun m θ ↦ ((ascPochhammer ℂ m).eval (α + 1) / (m.factorial : ℂ)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) 0 (2 * Real.pi) fun _ _ ↦
      (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const))).intervalIntegrable _ _]
  have hsum : ∑ m ∈ range N,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ascPochhammer ℂ m).eval (α + 1) / (m.factorial : ℂ)) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) = 2 * Real.pi := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      rw [intervalIntegral.integral_const_mul]
      simp_rw [show ∀ θ : ℝ, Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) from fun θ ↦ by
          push_cast; ring_nf]
      rw [integral_exp_int_mul_I_mul_ofReal (-(m : ℤ)),
        ite_eq_right (fun h ↦ Int.neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hm0) h), mul_zero]
    · exact fun h0 ↦ False.elim (h0 (mem_range.mpr hN))
  rw [hsum, mul_comm]

/-- For $N \ge 1$ and real $\alpha > -2$, the real part of
$\int_0^{2\pi} H(e^{i\theta}, N, \alpha)\,d\theta$ is strictly positive (hence the integral is
nonzero, refuting the zero-integral claim in `Ufir.tex` lines 506–510). -/
theorem integral_hahnFilterFreqResponse_ne_zero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -2 < α) :
    0 < (∫ θ in (0 : ℝ)..(2 * Real.pi), hahnFilterFreqResponse θ N (α : ℂ)).re ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), hahnFilterFreqResponse θ N (α : ℂ) ≠ 0 := by
  rw [integral_hahnFilterFreqResponse hN (α : ℂ),
    show (α : ℂ) + 2 = ((α + 2 : ℝ) : ℂ) by push_cast; ring,
    ascPochhammer_eval_ofReal N (α + 2)]
  have hre : ((2 * (Real.pi : ℂ)) *
      ((N.factorial : ℂ) / (((ascPochhammer ℝ N).eval (α + 2) : ℝ) : ℂ))).re =
      2 * Real.pi * ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) := by norm_cast
  have hpos_poch : 0 < (ascPochhammer ℝ N).eval (α + 2) :=
    ascPochhammer_pos_of_pos (by linarith) N
  have hpos_val : 0 < 2 * Real.pi * ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) := by
    have := Real.pi_pos; have := Nat.cast_pos (α := ℝ).mpr N.factorial_pos; positivity
  exact ⟨by rwa [hre], fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith⟩

/-- **Exact Parseval $L^2$ frequency integral on $[0, 2\pi]$ (`Ufir.tex`, lines 506–510)**:
for real $\alpha \in \mathbb{R}$,
$\int_0^{2\pi} \|H(e^{i\theta}, N, \alpha)\|^2\,d\theta =
2\pi \sum_{m=0}^{N-1} \left(\frac{N!}{(\alpha + 2)_N} \frac{(\alpha + 1)_m}{m!}\right)^2$. -/
theorem integral_norm_sq_hahnFilterFreqResponse (N : ℕ) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hahnFilterFreqResponse θ N (α : ℂ)‖ ^ 2 =
      2 * Real.pi * ∑ m ∈ range N,
        (((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
          ((ascPochhammer ℝ m).eval (α + 1) / (m.factorial : ℝ))) ^ 2 := by
  let c : ℕ → ℝ := fun m ↦
    ((N.factorial : ℝ) / (ascPochhammer ℝ N).eval (α + 2)) *
      ((ascPochhammer ℝ m).eval (α + 1) / (m.factorial : ℝ))
  have hH_eq : ∀ θ : ℝ, hahnFilterFreqResponse θ N (α : ℂ) =
      ∑ m ∈ range N, (c m : ℂ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ; rw [hahnFilterFreqResponse_eq_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [show (α : ℂ) + 2 = ((α + 2 : ℝ) : ℂ) by push_cast; ring,
      show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring,
      ascPochhammer_eval_ofReal N (α + 2), ascPochhammer_eval_ofReal m (α + 1)]
    dsimp only [c]; push_cast; ring
  have hnorm_sq : ∀ θ : ℝ, ‖hahnFilterFreqResponse θ N (α : ℂ)‖ ^ 2 =
      (∑ m ∈ range N, ∑ k ∈ range N,
        ((c m * c k : ℝ) : ℂ) *
          Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)).re := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq,
      show Complex.normSq (hahnFilterFreqResponse θ N (α : ℂ)) =
        (starRingEnd ℂ (hahnFilterFreqResponse θ N (α : ℂ)) *
          hahnFilterFreqResponse θ N (α : ℂ)).re by
        simpa using congrArg Complex.re Complex.normSq_eq_conj_mul_self,
      hH_eq θ, map_sum, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      show starRingEnd ℂ (-(m : ℂ) * (θ : ℂ) * Complex.I) = (m : ℂ) * (θ : ℂ) * Complex.I by
        simp [mul_comm]]
    calc ((c m : ℂ) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) *
            ((c k : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))
        = ((c m * c k : ℝ) : ℂ) *
            (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by push_cast; ring
      _ = ((c m * c k : ℝ) : ℂ) *
            Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I + -(k : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
      _ = _ := by congr 2; push_cast; ring
  simp_rw [hnorm_sq, ← Complex.reCLM_apply]
  have hcont_term : ∀ m k : ℕ, Continuous fun θ : ℝ ↦
      ((c m * c k : ℝ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := fun _ _ ↦
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hint_term : ∀ m k : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ ((c m * c k : ℝ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    fun m k ↦ (hcont_term m k).intervalIntegrable _ _
  have hint_inner : ∀ m : ℕ, IntervalIntegrable
      (fun θ : ℝ ↦ ∑ k ∈ range N, ((c m * c k : ℝ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    fun m ↦ (continuous_finset_sum' _ _ fun k _ ↦ hcont_term m k).intervalIntegrable _ _
  have hint_double : IntervalIntegrable
      (fun θ : ℝ ↦ ∑ m ∈ range N, ∑ k ∈ range N, ((c m * c k : ℝ) : ℂ) *
        Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    (continuous_finset_sum' _ _ fun m _ ↦
      continuous_finset_sum' _ _ fun k _ ↦ hcont_term m k).intervalIntegrable _ _
  rw [Complex.reCLM.intervalIntegral_comp_comm hint_double,
    intervalIntegral_finset_sum _ _ _ _ fun m _ ↦ hint_inner m]
  simp only [Complex.reCLM_apply, Complex.re_sum]
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [intervalIntegral_finset_sum _ _ _ _ fun k _ ↦ hint_term m k]
  simp only [Complex.re_sum]
  rw [Finset.sum_eq_single m]
  · rw [intervalIntegral.integral_const_mul]
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, sub_zero]
    norm_cast; ring
  · intro k _ hkm
    rw [intervalIntegral.integral_const_mul]
    have hint_km : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
      rw [← Int.cast_sub, integral_exp_int_mul_I_mul_ofReal ((m : ℤ) - (k : ℤ)),
        ite_eq_right (fun h ↦ sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hkm.symm) h)]
    rw [hint_km, mul_zero, Complex.zero_re]
  · exact fun hm_nmem ↦ False.elim (hm_nmem hm)

/-- For $N \ge 1$ and $\alpha > -2$, the $L^2$ frequency integral
$\int_0^{2\pi} \|H(e^{i\theta}, N, \alpha)\|^2\,d\theta$ is strictly positive (and hence
nonzero). -/
theorem integral_norm_sq_hahnFilterFreqResponse_pos {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -2 < α) :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hahnFilterFreqResponse θ N (α : ℂ)‖ ^ 2 := by
  rw [integral_norm_sq_hahnFilterFreqResponse N α]
  refine mul_pos (by positivity) (lt_of_lt_of_le ?_
    (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_range.mpr hN)))
  have hpoch := ascPochhammer_pos_of_pos (by linarith : 0 < α + 2) N
  have hfac := Nat.cast_pos (α := ℝ).mpr N.factorial_pos
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  positivity

/-- Explicit evaluation at $N = 1, \alpha = 0$ giving $\int_0^{2\pi} H(e^{i\theta}, 1, 0)\,d\theta
= \pi \ne 0$. -/
theorem integral_hahnFilterFreqResponse_one_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), hahnFilterFreqResponse θ 1 0 = (Real.pi : ℂ) := by
  rw [integral_hahnFilterFreqResponse (by omega : 1 ≤ 1) 0]; norm_num; ring

/-- Explicit evaluation at $N = 1, \alpha = 0$ giving
$\int_0^{2\pi} \|H(e^{i\theta}, 1, 0)\|^2\,d\theta = \pi / 2 \ne 0$. -/
theorem integral_norm_sq_hahnFilterFreqResponse_one_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hahnFilterFreqResponse θ 1 0‖ ^ 2 = Real.pi / 2 := by
  have h := integral_norm_sq_hahnFilterFreqResponse 1 0
  rw [Complex.ofReal_zero] at h; rw [h, range_one, sum_singleton]; simp; ring

end FrequencyIntegrals

end Papers.arxiv_2106_15455
