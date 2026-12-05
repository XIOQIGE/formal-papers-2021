module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Computing the Barnes
   $G$-function and the gamma function in the entire complex plane", arXiv:2109.12061,
   https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Kuznetsov, "Computing the Barnes G-function and the gamma function in the entire complex
plane", arXiv:2109.12061 (v2), https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021
Alexey Kuznetsov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Kernel Function `f(x)`, Derivatives at Zero, Mellin Transform, and Moments

This module formalizes the kernel function $f(x)$ from Sections 1–3 of Alexey Kuznetsov,
*Computing the Barnes $G$-function and the gamma function in the entire complex plane*
(arXiv:2109.12061v2), together with its Mellin transform, Lemma 1 (derivatives at zero and exact
moments), and the proof that neither $f$ nor $-f$ is completely monotone on $(0, \infty)$.

## Main declarations

* `kernelF`, `kernelF_def`, `kernelF_zero`, `kernelF_eq_of_pos`, `kernelF_eq_exp_sub_one`,
  `kernelF_eq_exp_mul_binetKernelRem`, `kernelF_neg_of_pos`, `abs_kernelF_le`,
  `contDiffOn_kernelF_Ioi`, `differentiableOn_kernelF_Ioi`, `continuous_kernelF`,
  `analyticAt_kernelF_zero`, `deriv_kernelF_zero`, `abs_deriv_kernelF_le`,
  `integrableOn_pow_mul_deriv_kernelF`: definition, equivalent representations, strict negativity,
  exponential decay bounds for `kernelF` and its derivative, smoothness, and real analyticity at
  `0`.
* `iteratedDeriv_kernelF_zero`: Lemma 1(i), explicit formula for $f^{(n)}(0)$ in terms of Bernoulli
  numbers.
* `kernelMoment`, `kernelMoment_def`, `integrableOn_cpow_mul_kernelF`,
  `integrableOn_pow_mul_kernelF`, `integral_cpow_mul_kernelF`, `deriv_riemannZeta_neg_two`,
  `kernelMoment_zero`, `kernelMoment_zero_eq`, `kernelMoment_one`, `kernelMoment_one_eq`,
  `kernelMoment_two`, `kernelMoment_two_eq`, `kernelMoment_three`, `kernelMoment_of_four_le`: Mellin
  transform of `kernelF` on $\mathrm{Re}(s) > -3$ and all Lemma 1(ii) moment identities.
* `kernelF_not_completely_monotone`, `neg_kernelF_not_completely_monotone`: neither `kernelF` nor
  `-kernelF` is completely monotone on $(0, \infty)$.

## Source correspondence

* `Barnes_G_function_revision2.tex`: - Eq. (3) ``:
  `kernelF`, `kernelF_eq_of_pos`. - Eq. (6) ``: `kernelF_eq_exp_sub_one`. - Lemma
  1 ``: - Eq. (17) ``: `iteratedDeriv_kernelF_zero`. - Eq.
  (18) ``: `integral_cpow_mul_kernelF`. - Lemma 1(ii) moments:
  `kernelMoment_zero`, `kernelMoment_zero_eq`, `kernelMoment_one`, `kernelMoment_one_eq`,
  `kernelMoment_two`, `kernelMoment_two_eq`, `kernelMoment_three`, `kernelMoment_of_four_le`. -
  Section 3 (line 501): `kernelF_not_completely_monotone`, `neg_kernelF_not_completely_monotone`.

## Formalization Notes

* In the proof of Lemma 1 (`Barnes_G_function_revision2.tex`, lines 385–387), the displayed factor
  $(s - 2)$ in the limit as $s \to -2$ is a typographical slip for $(s + 2)$; the stated formula for
  $\mu_0$ is unaffected.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Nat NNReal

namespace Papers.arxiv_2109_12061

/-! ### 1. Kernel function `kernelF` and decay bounds -/

/-- The kernel function
$f(x) = \frac{e^{-x}}{x^3}\left(\frac{1}{2}\coth\left(\frac{x}{2}\right) - \frac{1}{x}
- \frac{x}{12}\right)$ for $x \ne 0$, extended by continuity at $0$ with $f(0) = -1 / 720$. -/
noncomputable def kernelF (x : ℝ) : ℝ :=
  if x = 0 then -1 / 720
  else Real.exp (-x) / x ^ 3 * ((1 / 2) * Real.coth (x / 2) - 1 / x - x / 12)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.kernelF`. -/
theorem kernelF_def (x : ℝ) :
    kernelF x = if x = 0 then -1 / 720
      else Real.exp (-x) / x ^ 3 * ((1 / 2) * Real.coth (x / 2) - 1 / x - x / 12) :=
  rfl

/-- Value of `Papers.arxiv_2109_12061.kernelF` at `0`: `kernelF 0 = -1 / 720`. -/
@[simp, grind =]
theorem kernelF_zero : kernelF 0 = -1 / 720 := by
  simp [kernelF_def]

/-- Hyperbolic-cotangent formula for `Papers.arxiv_2109_12061.kernelF x` when `0 < x`. -/
theorem kernelF_eq_of_pos {x : ℝ} (hx : 0 < x) :
    kernelF x = Real.exp (-x) / x ^ 3 * ((1 / 2) * Real.coth (x / 2) - 1 / x - x / 12) := by
  simp [kernelF_def, hx.ne']

private lemma half_coth_half_eq_inv_exp_sub_one_add_half {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℝ) * Real.coth (x / 2) = 1 / (Real.exp x - 1) + 1 / 2 := by
  have hexp_ne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [Real.exp_eq_one_iff] using hx)
  have hexp_half : Real.exp (x / 2) ≠ 0 := (Real.exp_pos (x / 2)).ne'
  have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have hsq_ne : Real.exp (x / 2) ^ 2 - 1 ≠ 0 := by rwa [hsq]
  have hcoth : Real.coth (x / 2) = (Real.exp (x / 2) ^ 2 + 1) / (Real.exp (x / 2) ^ 2 - 1) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp [hexp_half, hsq_ne]
  rw [hcoth, hsq]; field_simp [hexp_ne]; ring

/-- Exponential-denominator representation of `Papers.arxiv_2109_12061.kernelF x` for `x ≠ 0`. -/
theorem kernelF_eq_exp_sub_one {x : ℝ} (hx : x ≠ 0) :
    kernelF x =
      Real.exp (-x) / x ^ 3 * (1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12) := by
  rw [kernelF_def, ite_eq_right hx, half_coth_half_eq_inv_exp_sub_one_add_half hx]
  ring_nf

private lemma kernelF_eq_exp_mul_binetKernelRem_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    kernelF x = Real.exp (-x) * (Real.binetKernelRem 1 x / x ^ 2) := by
  rw [kernelF_eq_exp_sub_one hx, Real.binetKernelRem_def, Finset.sum_range_one,
    Real.binetKernel_def]
  simp only [Nat.reduceAdd, mul_zero, pow_zero, mul_one, bernoulli_two,
    Nat.factorial_two, Rat.cast_inv, Rat.cast_ofNat, Nat.cast_ofNat]
  field_simp [hx]; ring

/-- Binet-kernel remainder representation of `Papers.arxiv_2109_12061.kernelF x` for `0 < x`. -/
theorem kernelF_eq_exp_mul_binetKernelRem {x : ℝ} (hx : 0 < x) :
    kernelF x = Real.exp (-x) * (Real.binetKernelRem 1 x / x ^ 2) :=
  kernelF_eq_exp_mul_binetKernelRem_of_ne_zero hx.ne'

/-- `Papers.arxiv_2109_12061.kernelF x` is strictly negative on `(0, ∞)`. -/
theorem kernelF_neg_of_pos {x : ℝ} (hx : 0 < x) : kernelF x < 0 := by
  rw [kernelF_eq_exp_mul_binetKernelRem hx]
  have hrem := Real.neg_one_pow_mul_binetKernelRem_pos 1 hx
  rw [pow_one, neg_one_mul, neg_pos] at hrem
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos hrem (sq_pos_of_pos hx))

private lemma sum_range_two_mul (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k =
      (∑ k ∈ Finset.range m, f (2 * k)) + ∑ k ∈ Finset.range m, f (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

private lemma sum_bernoulli_even {m : ℕ} (hm : 1 ≤ m) :
    (2 * m + 1 : ℚ) * bernoulli (2 * m) +
      ∑ k ∈ Finset.range m, ((2 * m + 1).choose (2 * k) : ℚ) * bernoulli (2 * k) -
      (2 * m + 1 : ℚ) / 2 = 0 := by
  have h := sum_bernoulli (2 * m + 1)
  rw [ite_eq_right (by omega), Finset.sum_range_succ, Nat.choose_succ_self_right,
    sum_range_two_mul _ m] at h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hodd : ∑ k ∈ Finset.range (r + 1),
      ((2 * (r + 1) + 1).choose (2 * k + 1) : ℚ) * bernoulli (2 * k + 1) =
      -((2 * (r + 1) + 1 : ℚ) / 2) := by
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range r,
        ((2 * (r + 1) + 1).choose (2 * (k + 1) + 1) : ℚ) * bernoulli (2 * (k + 1) + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [bernoulli_eq_zero_of_odd ⟨k + 1, by omega⟩ (by omega), mul_zero]
    rw [hrest, zero_add, Nat.mul_zero, zero_add, Nat.choose_one_right, bernoulli_one]
    push_cast; ring
  rw [hodd] at h
  push_cast at h ⊢; linarith

private def bEven : ℕ → ℚ
  | 0 => 1 | 1 => 1 / 6 | 2 => -1 / 30 | 3 => 1 / 42 | 4 => -1 / 30
  | 5 => 5 / 66 | 6 => -691 / 2730 | 7 => 7 / 6 | 8 => -3617 / 510 | 9 => 43867 / 798
  | _ => 0

private lemma choose_cast_rat {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]
  have hden : (k.factorial : ℚ) * ((n - k).factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden]; exact_mod_cast hnat

private lemma bernoulli_step (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ k < m, bernoulli (2 * k) = bEven k)
    (hc : (2 * m + 1 : ℚ) * bEven m +
      ∑ k ∈ Finset.range m, ((2 * m + 1).factorial : ℚ) /
        (((2 * k).factorial : ℚ) * ((2 * m + 1 - 2 * k).factorial : ℚ)) * bEven k -
      (2 * m + 1 : ℚ) / 2 = 0) :
    bernoulli (2 * m) = bEven m := by
  have hrec := sum_bernoulli_even hm
  have hsum_eq : ∑ k ∈ Finset.range m, ((2 * m + 1).choose (2 * k) : ℚ) * bernoulli (2 * k) =
      ∑ k ∈ Finset.range m, ((2 * m + 1).factorial : ℚ) /
        (((2 * k).factorial : ℚ) * ((2 * m + 1 - 2 * k).factorial : ℚ)) * bEven k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [h k hk', choose_cast_rat (by omega)]
  rw [hsum_eq] at hrec
  exact mul_left_cancel₀ (by positivity : (2 * (m : ℚ) + 1) ≠ 0) (by linarith)

private lemma bernoulli_two_mul_eq_bEven : ∀ m ≤ 9, bernoulli (2 * m) = bEven m := by
  have b0 : bernoulli (2 * 0) = bEven 0 := by simp [bEven]
  have b1 : bernoulli (2 * 1) = bEven 1 := by norm_num [bEven]
  have b2 : bernoulli (2 * 2) = bEven 2 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]; rfl
  have b3 : bernoulli (2 * 3) = bEven 3 := by
    refine bernoulli_step 3 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b4 : bernoulli (2 * 4) = bEven 4 := by
    refine bernoulli_step 4 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b5 : bernoulli (2 * 5) = bEven 5 := by
    refine bernoulli_step 5 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b6 : bernoulli (2 * 6) = bEven 6 := by
    refine bernoulli_step 6 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b7 : bernoulli (2 * 7) = bEven 7 := by
    refine bernoulli_step 7 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b8 : bernoulli (2 * 8) = bEven 8 := by
    refine bernoulli_step 8 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  have b9 : bernoulli (2 * 9) = bEven 9 := by
    refine bernoulli_step 9 (by decide) (fun k hk ↦ by
      interval_cases k <;> assumption) ?_
    norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
  intro m hm
  interval_cases m <;> assumption

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := bernoulli_two_mul_eq_bEven 2 (by decide)
private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := bernoulli_two_mul_eq_bEven 3 (by decide)

/-- Global exponential decay bound `|kernelF x| ≤ (1 / 720) * Real.exp (-x)` for `0 ≤ x`. -/
theorem abs_kernelF_le {x : ℝ} (hx : 0 ≤ x) :
    |kernelF x| ≤ (1 / 720) * Real.exp (-x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp; norm_num
  · have hlt := Real.neg_one_pow_mul_binetKernelRem_lt 1 hx_pos
    simp only [pow_one, neg_one_mul, Nat.reduceAdd] at hlt
    rw [show bernoulli (2 * 2) = (-1 / 30 : ℚ) from bernoulli_four_eq] at hlt
    have h4fac : ((2 * 2 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial_succ]
    have hcast : |((-1 / 30 : ℚ) : ℝ)| = 1 / 30 := by norm_num
    rw [hcast, h4fac] at hlt
    have hneg_rem := Real.neg_one_pow_mul_binetKernelRem_pos 1 hx_pos
    rw [pow_one, neg_one_mul, neg_pos] at hneg_rem
    have habs_rem : |Real.binetKernelRem 1 x| ≤ (1 / 720) * x ^ 2 := by
      rw [abs_of_neg hneg_rem]; linarith
    rw [kernelF_eq_exp_mul_binetKernelRem hx_pos, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_pos (sq_pos_of_pos hx_pos)]
    calc Real.exp (-x) * (|Real.binetKernelRem 1 x| / x ^ 2)
        ≤ Real.exp (-x) * (((1 / 720) * x ^ 2) / x ^ 2) := by gcongr
      _ = (1 / 720) * Real.exp (-x) := by
          rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hx_pos).ne', mul_comm]

/-! ### Mittag-Leffler series of `kernelF` and derivative bound on `[0, ∞)` -/

private noncomputable def mlFreq (n : ℕ) : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
private lemma mlFreq_pos (n : ℕ) : 0 < mlFreq n := by dsimp only [mlFreq]; positivity

private lemma hasSum_inv_mlFreq_pow_four :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / mlFreq n ^ 4) (1 / 1440) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 4 ≠ 0), div_zero,
    sub_zero] at hshift
  have hscaled := hshift.mul_left (1 / (2 * Real.pi) ^ 4)
  have heq : 1 / (2 * Real.pi) ^ 4 * (Real.pi ^ 4 / 90) = 1 / 1440 := by
    field_simp [Real.pi_ne_zero]; norm_num
  rw [heq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [mlFreq, Nat.cast_add, Nat.cast_one, mul_pow]; field_simp [Real.pi_ne_zero, hn1]

private lemma hasSum_inv_mlFreq_pow_six :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / mlFreq n ^ 6) (1 / 60480) := by
  have hz := hasSum_zeta_nat (k := 3) (by decide)
  rw [bernoulli_six_eq] at hz
  have hshift := (hasSum_nat_add_iff' 1).mpr hz
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 * 3 ≠ 0), div_zero,
    sub_zero] at hshift
  have h6fac : ((2 * 3).factorial : ℝ) = 720 := by norm_num [Nat.factorial_succ]
  rw [h6fac] at hshift
  have hscaled := hshift.mul_left (1 / (2 * Real.pi) ^ 6)
  have heq : 1 / (2 * Real.pi) ^ 6 *
      ((-1 : ℝ) ^ (3 + 1) * (2 : ℝ) ^ (2 * 3 - 1) * Real.pi ^ (2 * 3) *
        ((1 / 42 : ℚ) : ℝ) / 720) = 1 / 60480 := by
    norm_num; field_simp [Real.pi_ne_zero]; norm_num
  rw [heq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [mlFreq, Nat.cast_add, Nat.cast_one, mul_pow]; field_simp [Real.pi_ne_zero, hn1]

private noncomputable def mlTerm (n : ℕ) (x : ℝ) : ℝ := -2 / (mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2))
private noncomputable def mlTermDeriv (n : ℕ) (x : ℝ) : ℝ :=
  4 * x / (mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2)

private lemma hasDerivAt_mlTerm (n : ℕ) (x : ℝ) : HasDerivAt (mlTerm n) (mlTermDeriv n x) x := by
  have ha : mlFreq n ≠ 0 := (mlFreq_pos n).ne'
  have hden : x ^ 2 + mlFreq n ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + mlFreq n ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (mlFreq n ^ 2)
  refine ((hq.inv hden).const_mul (-2 / mlFreq n ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp only [mlTerm, Pi.inv_apply, div_eq_mul_inv, mul_inv]; ring
  · dsimp only [mlTermDeriv]; field_simp [ha, hden]; ring

private lemma abs_mlTermDeriv_le (n : ℕ) (x : ℝ) : ‖mlTermDeriv n x‖ ≤ 2 / mlFreq n ^ 5 := by
  have ha : 0 < mlFreq n := mlFreq_pos n
  have hden_pos : 0 < x ^ 2 + mlFreq n ^ 2 := by positivity
  have ham : 2 * |x| * mlFreq n ≤ x ^ 2 + mlFreq n ^ 2 := by
    nlinarith [sq_nonneg (|x| - mlFreq n), sq_abs x]
  have hden2 : 2 * |x| * mlFreq n ^ 3 ≤ (x ^ 2 + mlFreq n ^ 2) ^ 2 := by
    have hsq : mlFreq n ^ 2 ≤ x ^ 2 + mlFreq n ^ 2 := by linarith [sq_nonneg x]
    calc 2 * |x| * mlFreq n ^ 3 = (2 * |x| * mlFreq n) * mlFreq n ^ 2 := by ring
      _ ≤ (x ^ 2 + mlFreq n ^ 2) * (x ^ 2 + mlFreq n ^ 2) :=
        mul_le_mul ham hsq (by positivity) hden_pos.le
      _ = (x ^ 2 + mlFreq n ^ 2) ^ 2 := by ring
  rw [Real.norm_eq_abs, mlTermDeriv, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_pos (by positivity : 0 < mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 4 * |x| * mlFreq n ^ 5 = 2 * mlFreq n ^ 2 * (2 * |x| * mlFreq n ^ 3) := by ring
    _ ≤ 2 * mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2 := by gcongr
    _ = 2 * (mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2) := by ring

private lemma summable_two_div_mlFreq_pow_five :
    Summable (fun n : ℕ ↦ (2 : ℝ) / mlFreq n ^ 5) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 5) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5))
  refine ((h1.hasSum.mul_left (2 / (2 * Real.pi) ^ 5)).congr_fun fun n ↦ ?_).summable
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [mlFreq, Nat.cast_add, Nat.cast_one, mul_pow]; field_simp [Real.pi_ne_zero, hn1]

private lemma hasSum_mlTerm (x : ℝ) : HasSum (fun n : ℕ ↦ mlTerm n x) (kernelF x * Real.exp x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hrem := Real.hasSum_neg_one_pow_mul_binetKernelRem 1 (neg_pos.mpr hx)
    rw [pow_one, neg_one_mul] at hrem
    have hscaled := hrem.mul_left (-1 / x ^ 2)
    have heq_sum : -1 / x ^ 2 * -Real.binetKernelRem 1 (-x) = kernelF x * Real.exp x := by
      have hbin : Real.binetKernelRem 1 (-x) = Real.binetKernelRem 1 x := by
        simp [Real.binetKernelRem_def]
      rw [hbin, kernelF_eq_exp_mul_binetKernelRem_of_ne_zero hx.ne, mul_assoc,
        mul_comm _ (Real.exp x), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul]
      field_simp [hx.ne]
    rw [heq_sum] at hscaled
    exact hscaled.congr_fun fun n ↦ by dsimp only [mlTerm, mlFreq]; field_simp [hx.ne]; ring
  · simp only [kernelF_zero, Real.exp_zero, mul_one]
    have h := hasSum_inv_mlFreq_pow_four.mul_left (-2 : ℝ)
    rw [show (-2 : ℝ) * (1 / 1440) = -1 / 720 by norm_num] at h
    exact h.congr_fun fun n ↦ by dsimp only [mlTerm]; ring
  · have hrem := Real.hasSum_neg_one_pow_mul_binetKernelRem 1 hx
    rw [pow_one, neg_one_mul] at hrem
    have hscaled := hrem.mul_left (-1 / x ^ 2)
    have heq_sum : -1 / x ^ 2 * -Real.binetKernelRem 1 x = kernelF x * Real.exp x := by
      rw [kernelF_eq_exp_mul_binetKernelRem hx, mul_assoc, mul_comm _ (Real.exp x),
        ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      field_simp [hx.ne']
    rw [heq_sum] at hscaled
    exact hscaled.congr_fun fun n ↦ by dsimp only [mlTerm, mlFreq]; field_simp [hx.ne']; ring

private lemma kernelF_eq_exp_neg_mul_tsum (x : ℝ) :
    kernelF x = Real.exp (-x) * ∑' n : ℕ, mlTerm n x := by
  rw [(hasSum_mlTerm x).tsum_eq, mul_comm (kernelF x), ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

private lemma hasDerivAt_kernelF (x : ℝ) :
    HasDerivAt kernelF
      (Real.exp (-x) * (-(∑' n : ℕ, mlTerm n x) + ∑' n : ℕ, mlTermDeriv n x)) x := by
  have hg : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, mlTerm n t) (∑' n : ℕ, mlTermDeriv n x) x :=
    hasDerivAt_tsum summable_two_div_mlFreq_pow_five hasDerivAt_mlTerm abs_mlTermDeriv_le
      (hasSum_mlTerm 0).summable x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  exact ((hexp.mul hg).congr_of_eventuallyEq
    (Eventually.of_forall kernelF_eq_exp_neg_mul_tsum)).congr_deriv (by ring)

/-- Derivative of `Papers.arxiv_2109_12061.kernelF` at `0`: `deriv kernelF 0 = 1 / 720`. -/
theorem deriv_kernelF_zero : deriv kernelF 0 = 1 / 720 := by
  rw [(hasDerivAt_kernelF 0).deriv, (hasSum_mlTerm 0).tsum_eq]
  have h0 : ∑' n : ℕ, mlTermDeriv n 0 = 0 := by simp [mlTermDeriv]
  rw [h0, neg_zero, Real.exp_zero, mul_one, kernelF_zero, add_zero]; norm_num

/-- Global derivative decay bound for `Papers.arxiv_2109_12061.kernelF` on `[0, ∞)`:
`|deriv kernelF x| ≤ (1 / 720 + x / 15120) * Real.exp (-x)` for `0 ≤ x`. -/
theorem abs_deriv_kernelF_le {x : ℝ} (hx : 0 ≤ x) :
    |deriv kernelF x| ≤ (1 / 720 + x / 15120) * Real.exp (-x) := by
  have hderiv := (hasDerivAt_kernelF x).deriv
  have hsum_g : ∑' n : ℕ, mlTerm n x = kernelF x * Real.exp x := (hasSum_mlTerm x).tsum_eq
  have hneg_g_le : -(∑' n : ℕ, mlTerm n x) ≤ 1 / 720 := by
    rw [hsum_g]
    have h1 : -(1 / 720 * Real.exp (-x)) ≤ kernelF x := (abs_le.mp (abs_kernelF_le hx)).1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rw [neg_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    linarith
  have hneg_g_nonneg : 0 ≤ -(∑' n : ℕ, mlTerm n x) := by
    rw [hsum_g]
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp; norm_num
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (kernelF_neg_of_pos hx_pos).le
        (Real.exp_pos _).le)
  have hsum_gp : Summable (fun n : ℕ ↦ mlTermDeriv n x) :=
    summable_two_div_mlFreq_pow_five.of_norm_bounded fun n ↦ abs_mlTermDeriv_le n x
  have hgp_nonneg : 0 ≤ ∑' n : ℕ, mlTermDeriv n x :=
    tsum_nonneg fun n ↦ by dsimp only [mlTermDeriv]; positivity
  have hgp_le : ∑' n : ℕ, mlTermDeriv n x ≤ x / 15120 := by
    have hmaj := hasSum_inv_mlFreq_pow_six.mul_left (4 * x)
    have hterm_le (n : ℕ) : mlTermDeriv n x ≤ 4 * x * (1 / mlFreq n ^ 6) := by
      have hml : 0 < mlFreq n := mlFreq_pos n
      dsimp only [mlTermDeriv]
      have hden1 : mlFreq n ^ 4 ≤ (x ^ 2 + mlFreq n ^ 2) ^ 2 := by
        have h : mlFreq n ^ 2 ≤ x ^ 2 + mlFreq n ^ 2 := by linarith [sq_nonneg x]
        calc mlFreq n ^ 4 = mlFreq n ^ 2 * mlFreq n ^ 2 := by ring
          _ ≤ (x ^ 2 + mlFreq n ^ 2) * (x ^ 2 + mlFreq n ^ 2) :=
            mul_le_mul h h (by positivity) (by positivity)
          _ = (x ^ 2 + mlFreq n ^ 2) ^ 2 := by ring
      have hden2 : mlFreq n ^ 6 ≤ mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2 := by
        calc mlFreq n ^ 6 = mlFreq n ^ 2 * mlFreq n ^ 4 := by ring
          _ ≤ mlFreq n ^ 2 * (x ^ 2 + mlFreq n ^ 2) ^ 2 := by gcongr
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
    have hle := hsum_gp.tsum_le_tsum hterm_le hmaj.summable
    rw [hmaj.tsum_eq] at hle; linarith
  have hderiv_nonneg : 0 ≤ deriv kernelF x := by
    rw [hderiv]; exact mul_nonneg (Real.exp_pos _).le (add_nonneg hneg_g_nonneg hgp_nonneg)
  rw [abs_of_nonneg hderiv_nonneg, hderiv]
  calc Real.exp (-x) * (-(∑' n : ℕ, mlTerm n x) + ∑' n : ℕ, mlTermDeriv n x)
      ≤ Real.exp (-x) * (1 / 720 + x / 15120) := by gcongr
    _ = (1 / 720 + x / 15120) * Real.exp (-x) := mul_comm _ _

/-! ### 2. Real analyticity at zero, regularity, and Lemma 1(i) (`f^(n)(0)`) -/

private noncomputable def kernelSeriesCoeff (m : ℕ) : ℝ :=
  if Even m then (bernoulli (m + 4) : ℝ) / ((m + 4).factorial : ℝ) else 0

private lemma abs_kernelSeriesCoeff_le (m : ℕ) :
    |kernelSeriesCoeff m| ≤ (1 / 720) * (2 * Real.pi)⁻¹ ^ m := by
  by_cases hm : Even m
  · obtain ⟨k, rfl⟩ := hm
    rw [← two_mul]
    have hz := hasSum_zeta_nat (k := k + 2) (by omega)
    have hterm_le (n : ℕ) : (1 : ℝ) / (n : ℝ) ^ (2 * (k + 2)) ≤ 1 / (n : ℝ) ^ 4 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))
    have hsum_le :
        (-1 : ℝ) ^ (k + 2 + 1) * (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) *
            (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) ≤ Real.pi ^ 4 / 90 := by
      rw [← hz.tsum_eq, ← hasSum_zeta_four.tsum_eq]
      exact hz.summable.tsum_le_tsum hterm_le hasSum_zeta_four.summable
    have hsum_nonneg :
        0 ≤ (-1 : ℝ) ^ (k + 2 + 1) * (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) *
          (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) := by
      rw [← hz.tsum_eq]; exact tsum_nonneg fun n ↦ by positivity
    have hden_pos : 0 < (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) := by positivity
    have hprod_abs :
        |(-1 : ℝ) ^ (k + 2 + 1) * (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) *
            (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ)| =
          ((2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2))) *
            |(bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ)| := by
      rw [show (-1 : ℝ) ^ (k + 2 + 1) * (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) *
          (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ) =
          (-1 : ℝ) ^ (k + 2 + 1) * ((2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2))) *
            ((bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ)) by ring,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hden_pos]
    have habs_val :
        |(bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ)| =
          ((-1 : ℝ) ^ (k + 2 + 1) * (2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2)) *
            (bernoulli (2 * (k + 2)) : ℝ) / ((2 * (k + 2)).factorial : ℝ)) /
            ((2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2))) := by
      rw [show 2 * k + 4 = 2 * (k + 2) by omega, ← abs_of_nonneg hsum_nonneg, hprod_abs,
        mul_div_cancel_left₀ _ hden_pos.ne']
    have hpow2 : (2 : ℝ) ^ (2 * (k + 2) - 1) = 8 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 2) - 1 = 3 + 2 * k by omega, pow_add]; norm_num
    have hpowpi : Real.pi ^ (2 * (k + 2)) = Real.pi ^ 4 * Real.pi ^ (2 * k) := by
      rw [show 2 * (k + 2) = 4 + 2 * k by omega, pow_add]
    have hbound : (Real.pi ^ 4 / 90) /
        ((2 : ℝ) ^ (2 * (k + 2) - 1) * Real.pi ^ (2 * (k + 2))) =
        (1 / 720) * (2 * Real.pi)⁻¹ ^ (2 * k) := by
      rw [hpow2, hpowpi, inv_pow, mul_pow]; field_simp [Real.pi_ne_zero]; norm_num
    rw [kernelSeriesCoeff, ite_eq_left (even_two_mul k), habs_val]
    exact (div_le_div_of_nonneg_right hsum_le hden_pos.le).trans_eq hbound
  · rw [kernelSeriesCoeff, ite_eq_right hm, abs_zero]; positivity

private noncomputable def kernelP : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ kernelSeriesCoeff

private noncomputable def kernelRadius : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩

private lemma kernelP_radius_ge : (kernelRadius : ℝ≥0∞) ≤ kernelP.radius := by
  refine kernelP.le_radius_of_bound (1 / 720) fun m ↦ ?_
  rw [kernelP, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hr : (kernelRadius : ℝ) = 2 * Real.pi := rfl
  rw [hr]
  calc |kernelSeriesCoeff m| * (2 * Real.pi) ^ m
      ≤ ((1 / 720) * (2 * Real.pi)⁻¹ ^ m) * (2 * Real.pi) ^ m := by
        gcongr; exact abs_kernelSeriesCoeff_le m
    _ = 1 / 720 := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one]

private lemma kernelP_radius_pos : 0 < kernelP.radius := by
  have hrad_pos : (0 : ℝ≥0∞) < kernelRadius := by
    rw [ENNReal.coe_pos]
    change (0 : ℝ) < 2 * Real.pi
    positivity
  exact lt_of_lt_of_le hrad_pos kernelP_radius_ge

private lemma kernelF_eq_exp_neg_mul_kernelP_sum {x : ℝ} (hx : |x| < 2 * Real.pi) :
    kernelF x = Real.exp (-x) * kernelP.sum x := by
  have hx_eb : x ∈ Metric.eball (0 : ℝ) kernelP.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ kernelP_radius_ge
    have hr : (kernelRadius : ℝ) = 2 * Real.pi := rfl
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := kernelRadius), hr,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    simpa [Real.norm_eq_abs] using hx
  have hsum_g : HasSum (fun m : ℕ ↦ kernelSeriesCoeff m * x ^ m) (kernelP.sum x) := by
    have hs := (kernelP.hasFPowerSeriesOnBall kernelP_radius_pos).hasSum hx_eb
    rw [zero_add] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [kernelP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rcases eq_or_ne x 0 with rfl | hx_ne
  · rw [kernelF_zero, neg_zero, Real.exp_zero, one_mul]
    have h0 : kernelP.sum 0 = kernelSeriesCoeff 0 := by
      rw [kernelP, ← FormalMultilinearSeries.ofScalarsSum,
        FormalMultilinearSeries.ofScalarsSum_zero, smul_eq_mul, mul_one]
    rw [h0, kernelSeriesCoeff, ite_eq_left Even.zero, zero_add, bernoulli_four_eq]
    norm_num [Nat.factorial_succ]
  · let b : ℕ → ℝ := fun n ↦ (bernoulli n : ℝ) / (n.factorial : ℝ)
    let e : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n.factorial : ℝ)⁻¹
    have hb_shift (m : ℕ) : b (m + 4) = kernelSeriesCoeff m := by
      dsimp only [b, kernelSeriesCoeff]
      by_cases hm : Even m
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        have hodd : Odd (m + 4) := Nat.odd_add.mpr (iff_of_true (Nat.not_even_iff_odd.mp hm)
          (by decide : Even 4))
        rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, zero_div]
    have hsumm_b_abs : Summable (fun n : ℕ ↦ ‖b n * x ^ n‖) := by
      rw [← summable_nat_add_iff 4]
      refine ((hsum_g.summable.abs.hasSum.mul_left (|x| ^ 4)).congr_fun fun m ↦ ?_).summable
      rw [hb_shift m, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, pow_add]; ring
    have hB_eq : ∑' n : ℕ, b n * x ^ n = 1 - x / 2 + x ^ 2 / 12 + x ^ 4 * kernelP.sum x := by
      rw [← hsumm_b_abs.of_norm.sum_add_tsum_nat_add 4]
      have hhead : ∑ i ∈ Finset.range 4, b i * x ^ i = 1 - x / 2 + x ^ 2 / 12 := by
        simp only [b, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          bernoulli_zero, bernoulli_one, bernoulli_two,
          bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)]
        norm_num [Nat.factorial_succ]; ring
      have htail : ∑' m : ℕ, b (m + 4) * x ^ (m + 4) = x ^ 4 * kernelP.sum x := by
        rw [← hsum_g.tsum_eq, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [hb_shift m, pow_add]; ring
      rw [hhead, htail]
    have hsum_e : HasSum (fun n : ℕ ↦ e n * x ^ n) (Real.exp x - 1) := by
      have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
      have hshift := (hasSum_nat_add_iff' 1).mpr hexp
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one] at hshift
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [Finset.sum_range_one, e, ite_true, zero_mul, sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ite_false]
      exact hshift.congr_fun fun n ↦ by rw [div_eq_mul_inv, mul_comm]
    have hsumm_e_abs : Summable (fun n : ℕ ↦ ‖e n * x ^ n‖) := by
      have hexp_abs : Summable (fun n : ℕ ↦ |x| ^ n / (n.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp |x|).summable
      refine hexp_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [e]
      split_ifs with hn
      · simp only [zero_mul, norm_zero]; positivity
      · rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)), inv_mul_eq_div]
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumm_b_abs hsumm_e_abs
    rw [hB_eq, hsum_e.tsum_eq] at hprod
    have hps_id (n : ℕ) : ∑ kl ∈ Finset.antidiagonal n, (b kl.1 * x ^ kl.1) * (e kl.2 * x ^ kl.2) =
        if n = 1 then x else 0 := by
      have hcoeff : ∑ kl ∈ Finset.antidiagonal n, b kl.1 * e kl.2 = if n = 1 then 1 else 0 := by
        have hps := congrArg (PowerSeries.coeff n) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at hps
        refine Eq.trans ?_ hps
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        dsimp only [b, e]
        rw [bernoulliPowerSeries, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_exp,
          PowerSeries.coeff_one, eq_ratCast]
        split_ifs with h0 <;> simp [h0]
      calc ∑ kl ∈ Finset.antidiagonal n, (b kl.1 * x ^ kl.1) * (e kl.2 * x ^ kl.2)
          = (∑ kl ∈ Finset.antidiagonal n, b kl.1 * e kl.2) * x ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun kl hkl ↦ ?_
            rw [Finset.mem_antidiagonal] at hkl
            rw [← hkl, pow_add]; ring
        _ = (if n = 1 then (1 : ℝ) else 0) * x ^ n := by rw [hcoeff]
        _ = if n = 1 then x else 0 := by split_ifs with hn <;> simp [hn]
    have htsum_rhs :
        ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, (b kl.1 * x ^ kl.1) * (e kl.2 * x ^ kl.2) = x := by
      simp_rw [hps_id]
      exact (hasSum_single (α := ℝ) 1 fun n hn ↦ by simp [hn]).tsum_eq
    rw [htsum_rhs] at hprod
    have hexp_ne : Real.exp x - 1 ≠ 0 :=
      sub_ne_zero.mpr (by simpa [Real.exp_eq_one_iff] using hx_ne)
    have hP_eq : kernelP.sum x =
        (1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12) / x ^ 3 := by
      field_simp [hx_ne, hexp_ne]; linarith [hprod]
    rw [kernelF_eq_exp_sub_one hx_ne, hP_eq]; ring

private lemma analyticAt_kernelF (x : ℝ) : AnalyticAt ℝ kernelF x := by
  by_cases hx : x = 0
  · subst hx
    have han_g : AnalyticAt ℝ kernelP.sum 0 :=
      (kernelP.hasFPowerSeriesOnBall kernelP_radius_pos).hasFPowerSeriesAt.analyticAt
    refine ((analyticAt_rexp.comp analyticAt_id.neg).mul han_g).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * Real.pi)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact (kernelF_eq_exp_neg_mul_kernelP_sum ht).symm
  · have hexp_ne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [Real.exp_eq_one_iff] using hx)
    have han_rhs : AnalyticAt ℝ
        (fun t : ℝ ↦ Real.exp (-t) / t ^ 3 * (1 / (Real.exp t - 1) - 1 / t + 1 / 2 - t / 12))
        x :=
      ((analyticAt_rexp.comp analyticAt_id.neg).div (analyticAt_id.pow 3) (pow_ne_zero 3 hx)).mul
        ((((analyticAt_const.div (analyticAt_rexp.sub analyticAt_const) hexp_ne).sub
          (analyticAt_const.div analyticAt_id hx)).add analyticAt_const).sub
          (analyticAt_id.div analyticAt_const (by norm_num)))
    refine han_rhs.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with t ht
    exact (kernelF_eq_exp_sub_one ht).symm

private lemma analyticAt_iteratedDeriv (n : ℕ) {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- `Papers.arxiv_2109_12061.kernelF` is real-analytic at `0`. -/
@[fun_prop]
theorem analyticAt_kernelF_zero : AnalyticAt ℝ kernelF 0 := analyticAt_kernelF 0

/-- `Papers.arxiv_2109_12061.kernelF` is globally continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_kernelF : Continuous kernelF :=
  continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_kernelF x).continuousAt

/-- `Papers.arxiv_2109_12061.kernelF` is infinitely differentiable on `(0, ∞)`. -/
theorem contDiffOn_kernelF_Ioi : ContDiffOn ℝ ∞ kernelF (Set.Ioi 0) :=
  ((AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_kernelF x).contDiffOn).of_le le_top

/-- `Papers.arxiv_2109_12061.kernelF` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_kernelF_Ioi : DifferentiableOn ℝ kernelF (Set.Ioi 0) :=
  fun x _ ↦ (analyticAt_kernelF x).differentiableAt.differentiableWithinAt

/-- Integrability of `x ↦ x ^ n * deriv kernelF x` on `(0, ∞)` for every `n : ℕ`. -/
theorem integrableOn_pow_mul_deriv_kernelF (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * deriv kernelF x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ n * deriv kernelF x)
      (volume.restrict (Set.Ioi 0)) := by
    have hd : Continuous (deriv kernelF) :=
      continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_kernelF x).deriv.continuousAt
    exact ((continuous_pow n).mul hd).continuousOn.aestronglyMeasurable measurableSet_Ioi
  have h1 := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := 1)
    (by positivity) one_pos).const_mul (1 / 720 : ℝ)
  have h2 := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 2) (r := 1)
    (by positivity) one_pos).const_mul (1 / 15120 : ℝ)
  refine (h1.add h2).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx n)]
  calc x ^ n * |deriv kernelF x|
      ≤ x ^ n * ((1 / 720 + x / 15120) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (abs_deriv_kernelF_le hx.le) (pow_nonneg hx.le n)
    _ = 1 / 720 * (x ^ ((n : ℝ) + 1 - 1) * Real.exp (-(1 * x))) +
        1 / 15120 * (x ^ ((n : ℝ) + 2 - 1) * Real.exp (-(1 * x))) := by
        rw [add_sub_cancel_right, show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring,
          Real.rpow_add hx, Real.rpow_one, Real.rpow_natCast, one_mul]; ring

private lemma iteratedDeriv_exp_neg_zero (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ Real.exp (-t)) 0 = (-1 : ℝ) ^ m := by
  have h (x : ℝ) :
      iteratedDeriv m (fun t : ℝ ↦ Real.exp (-t)) x = (-1 : ℝ) ^ m * Real.exp (-x) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-t))
          ((-1 : ℝ) ^ (m + 1) * Real.exp (-x)) x := by
        have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        simpa [pow_succ, mul_assoc] using he.const_mul ((-1 : ℝ) ^ m)
      exact hd.deriv
  simpa using h 0

private lemma iteratedDeriv_kernelP_sum_zero (m : ℕ) :
    iteratedDeriv m kernelP.sum 0 = (m.factorial : ℝ) * kernelSeriesCoeff m := by
  have hfac := (kernelP.hasFPowerSeriesOnBall kernelP_radius_pos).factorial_smul (1 : ℝ) m
  rw [kernelP, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  exact hfac.symm

/-- **Lemma 1(i)** (``): explicit formula for `iteratedDeriv n kernelF 0`
in terms of Bernoulli numbers. -/
theorem iteratedDeriv_kernelF_zero (n : ℕ) :
    iteratedDeriv n kernelF 0 = (-1 : ℝ) ^ n * (n.factorial : ℝ) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        (bernoulli (2 * k + 4) : ℝ) /
          (((n - 2 * k).factorial : ℝ) * ((2 * k + 4).factorial : ℝ)) := by
  have heq : kernelF =ᶠ[𝓝 0] (fun t : ℝ ↦ kernelP.sum t * Real.exp (-t)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * Real.pi)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [kernelF_eq_exp_neg_mul_kernelP_sum ht, mul_comm]
  have hcd_g : ContDiffAt ℝ n kernelP.sum 0 :=
    (kernelP.hasFPowerSeriesOnBall kernelP_radius_pos).hasFPowerSeriesAt.analyticAt.contDiffAt
  have hcd_e : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (-t)) 0 :=
    (analyticAt_rexp.comp analyticAt_id.neg).contDiffAt
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_fun_mul hcd_g hcd_e]
  have hsplit :
      ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i kernelP.sum 0 *
            iteratedDeriv (n - i) (fun t : ℝ ↦ Real.exp (-t)) 0 =
        ∑ i ∈ (Finset.range (n + 1)).filter Even,
          (n.choose i : ℝ) * iteratedDeriv i kernelP.sum 0 *
            iteratedDeriv (n - i) (fun t : ℝ ↦ Real.exp (-t)) 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
    have hodd_zero :
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ ¬Even i),
          (n.choose i : ℝ) * iteratedDeriv i kernelP.sum 0 *
            iteratedDeriv (n - i) (fun t : ℝ ↦ Real.exp (-t)) 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        rw [iteratedDeriv_kernelP_sum_zero, kernelSeriesCoeff, ite_eq_right hi.2, mul_zero,
          mul_zero, zero_mul]
    rw [hodd_zero, add_zero]
  have hbij :
      ∑ i ∈ (Finset.range (n + 1)).filter Even,
          (n.choose i : ℝ) * iteratedDeriv i kernelP.sum 0 *
            iteratedDeriv (n - i) (fun t : ℝ ↦ Real.exp (-t)) 0 =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (n.choose (2 * k) : ℝ) * iteratedDeriv (2 * k) kernelP.sum 0 *
            iteratedDeriv (n - 2 * k) (fun t : ℝ ↦ Real.exp (-t)) 0 := by
    refine (Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul k⟩
    · intro _ _ _ _ h; omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨k, rfl⟩ := hi.2
      exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩
    · intro _ _; rfl
  rw [hsplit, hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [iteratedDeriv_kernelP_sum_zero, iteratedDeriv_exp_neg_zero, kernelSeriesCoeff,
    ite_eq_left (even_two_mul k)]
  have hchoose : (n.choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) =
      (n.factorial : ℝ) / ((n - 2 * k).factorial : ℝ) := by
    have hnat : n.choose (2 * k) * (2 * k).factorial * (n - 2 * k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hk_le
    have hden : ((n - 2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hden]; exact_mod_cast hnat
  have hsign : (-1 : ℝ) ^ (n - 2 * k) = (-1 : ℝ) ^ n := by
    have hpow : (-1 : ℝ) ^ (n - 2 * k) * (-1 : ℝ) ^ (2 * k) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rwa [show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num, mul_one] at hpow
  rw [hsign]
  calc (n.choose (2 * k) : ℝ) * (((2 * k).factorial : ℝ) *
          ((bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ))) * (-1 : ℝ) ^ n
      = (-1 : ℝ) ^ n * ((n.choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ)) *
          ((bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ)) := by ring
    _ = (-1 : ℝ) ^ n * ((n.factorial : ℝ) / ((n - 2 * k).factorial : ℝ)) *
          ((bernoulli (2 * k + 4) : ℝ) / ((2 * k + 4).factorial : ℝ)) := by rw [hchoose]
    _ = (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((bernoulli (2 * k + 4) : ℝ) /
          (((n - 2 * k).factorial : ℝ) * ((2 * k + 4).factorial : ℝ))) := by ring

/-! ### 3. Mellin transform and Lemma 1(ii) moments -/

/-- The $n$-th moment $\mu_n = \int_0^\infty x^n f(x)\,\mathrm{d}x$ of
`Papers.arxiv_2109_12061.kernelF`. -/
noncomputable def kernelMoment (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ n * kernelF x

/-- Definitional unfolding of `Papers.arxiv_2109_12061.kernelMoment`. -/
theorem kernelMoment_def (n : ℕ) :
    kernelMoment n = ∫ x in Set.Ioi (0 : ℝ), x ^ n * kernelF x :=
  rfl

/-- Integrability of `x ↦ (x : ℂ) ^ (s + 2) * (kernelF x : ℂ)` on `(0, ∞)` for `-3 < s.re`. -/
theorem integrableOn_cpow_mul_kernelF {s : ℂ} (hs : -3 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s + 2) * (kernelF x : ℂ)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (s + 2) * (kernelF x : ℂ)) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp continuous_kernelF).continuousOn
    intro x (hx : 0 < x)
    exact (Complex.continuousAt_ofReal_cpow_const x (s + 2) (Or.inr hx.ne')).continuousWithinAt
  have hdom := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re + 3) (r := 1)
    (by linarith) one_pos).const_mul (1 / 720 : ℝ)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.add_re, Complex.re_ofNat, one_mul]
  rw [show x ^ (s.re + 2) = x ^ (s.re + 3 - 1) by congr 1; ring, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_kernelF_le hx.le) (Real.rpow_pos_of_pos hx _).le

/-- Integrability of `x ↦ x ^ n * kernelF x` on `(0, ∞)` for every `n : ℕ`. -/
theorem integrableOn_pow_mul_kernelF (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * kernelF x) (Set.Ioi 0) := by
  have hc := integrableOn_cpow_mul_kernelF (s := (n : ℂ) - 2) (by simp; linarith)
  have hre : IntegrableOn (fun x : ℝ ↦ Complex.reCLM ((x : ℂ) ^ ((n : ℂ) - 2 + 2) *
      (kernelF x : ℂ))) (Set.Ioi 0) := Complex.reCLM.integrable_comp hc
  refine hre.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Complex.reCLM_apply, sub_add_cancel, Complex.cpow_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrableOn_exp_neg_div_exp_sub_one_mellin {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((Real.exp (-x) / (Real.exp x - 1) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((Real.exp (-x) / (Real.exp x - 1) : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · intro x (hx : 0 < x)
      exact (Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.ne')).continuousWithinAt
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div
          ((Real.continuous_exp.sub continuous_const).continuousOn) fun x (hx : 0 < x) ↦
          sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne')
  have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re - 1) (r := 1)
    (by linarith) one_pos
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hexp_gt : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hbound : Real.exp (-x) / (Real.exp x - 1) ≤ Real.exp (-x) / x :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hx (by linarith [Real.add_one_le_exp x])
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos _) hexp_gt), Complex.sub_re, Complex.one_re, one_mul]
  calc x ^ (s.re - 1) * (Real.exp (-x) / (Real.exp x - 1))
      ≤ x ^ (s.re - 1) * (Real.exp (-x) / x) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_pos_of_pos hx _).le
    _ = x ^ (s.re - 1 - 1) * Real.exp (-x) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← mul_assoc, mul_right_comm _ (Real.exp (-x)),
          ← Real.rpow_add hx]; ring_nf

private lemma integral_cpow_mul_kernelF_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s + 2) * (kernelF x : ℂ) =
      Complex.Gamma s * (riemannZeta s - 1 / (s - 1) - 1 / 2 - s / 12) := by
  have hs_pos : 0 < s.re := by linarith
  have hsm1_pos : 0 < (s - 1).re := by simp; linarith
  have hsp1_pos : 0 < (s + 1).re := by simp; linarith
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hsm1 : s - 1 ≠ 0 := fun h ↦ by simp [h] at hsm1_pos
  let F : ℝ → ℂ := fun x ↦ ((Real.exp (-x) / (Real.exp x - 1) : ℝ) : ℂ)
  let f1 : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * F x
  let f2 : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * ((Real.exp (-x) / x : ℝ) : ℂ)
  let f3 : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * (Real.exp (-x) : ℂ)
  let f4 : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * ((x * Real.exp (-x) : ℝ) : ℂ)
  have hF_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ (1 : ℂ) * Real.exp (-((n : ℝ) + 2) * t)) (F t) := by
    intro t (ht : 0 < t)
    have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left (Real.exp (-2 * t))
    have hratio : Real.exp (-2 * t) * (1 - Real.exp (-t))⁻¹ = Real.exp (-t) / (Real.exp t - 1) := by
      have hexp_pos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hexp_ne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
      have h1et_ne : 1 - Real.exp (-t) ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
      rw [show (-2 : ℝ) * t = -t + -t by ring, Real.exp_add, Real.exp_neg]
      field_simp [hexp_pos, hexp_ne, h1et_ne]
    rw [hratio] at hgeom
    refine (Complex.ofRealCLM.hasSum hgeom).congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, one_mul, Complex.ofReal_inj]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h_summ : Summable fun n : ℕ ↦ ‖(1 : ℂ)‖ / ((n : ℝ) + 2) ^ s.re := by
    have h := ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_rpow.mpr hs)).hasSum
    exact (h.congr_fun fun n ↦ by simp [Nat.cast_add, Nat.cast_ofNat]).summable
  have hmellin := hasSum_mellin (a := fun _ : ℕ ↦ (1 : ℂ)) (p := fun n : ℕ ↦ (n : ℝ) + 2)
    (fun _ ↦ Or.inr (by positivity)) hs_pos hF_sum h_summ
  have hzeta_sum : HasSum (fun n : ℕ ↦ Complex.Gamma s / ((n : ℝ) + 2 : ℂ) ^ s)
      (Complex.Gamma s * (riemannZeta s - 1)) := by
    have hζ := zeta_eq_tsum_one_div_nat_add_one_cpow hs
    have hsζ : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
      have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
      exact (h.hasSum.congr_fun fun n ↦ by push_cast; rfl).summable
    have hs1 := (hasSum_nat_add_iff' 1).mpr hsζ.hasSum
    rw [← hζ, Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, div_one] at hs1
    refine (hs1.mul_left (Complex.Gamma s)).congr_fun fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast, add_assoc, one_add_one_eq_two]
    ring
  have hI1 : ∫ x in Set.Ioi (0 : ℝ), f1 x = Complex.Gamma s * (riemannZeta s - 1) := by
    have heq := hmellin.unique (hzeta_sum.congr_fun fun n ↦ by push_cast; simp only [mul_one])
    simpa only [mellin, smul_eq_mul, f1] using heq
  have hpow_m1 (x : ℝ) (hx : 0 < x) : f2 x = (Real.exp (-x) : ℂ) * (x : ℂ) ^ ((s - 1) - 1) := by
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    dsimp only [f2]
    rw [Complex.ofReal_div, div_eq_mul_inv, ← Complex.cpow_neg_one, ← mul_assoc,
      mul_right_comm _ (Real.exp (-x) : ℂ), ← Complex.cpow_add _ _ hxC, mul_comm]
    congr 2
  have hpow_p1 (x : ℝ) (hx : 0 < x) : f4 x = (Real.exp (-x) : ℂ) * (x : ℂ) ^ ((s + 1) - 1) := by
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hmul : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ ((s + 1) - 1) := by
      calc (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by
            rw [Complex.cpow_one]
        _ = (x : ℂ) ^ ((s - 1) + 1) := (Complex.cpow_add _ _ hxC).symm
        _ = (x : ℂ) ^ ((s + 1) - 1) := by congr 1; ring
    dsimp only [f4]
    rw [Complex.ofReal_mul, ← mul_assoc, hmul, mul_comm]
  have hI2 : ∫ x in Set.Ioi (0 : ℝ), f2 x = Complex.Gamma (s - 1) := by
    have hg := Complex.integral_cpow_mul_exp_neg_mul_Ioi hsm1_pos one_pos
    simp only [one_div, inv_one, Complex.ofReal_one, Complex.one_cpow, one_mul] at hg
    rw [← hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hpow_m1 x hx, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hI3 : ∫ x in Set.Ioi (0 : ℝ), f3 x = Complex.Gamma s := by
    have hg := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs_pos one_pos
    simp only [one_div, inv_one, Complex.ofReal_one, Complex.one_cpow, one_mul] at hg
    simpa [f3, Complex.ofReal_exp] using hg
  have hI4 : ∫ x in Set.Ioi (0 : ℝ), f4 x = Complex.Gamma (s + 1) := by
    have hg := Complex.integral_cpow_mul_exp_neg_mul_Ioi hsp1_pos one_pos
    simp only [one_div, inv_one, Complex.ofReal_one, Complex.one_cpow, one_mul] at hg
    rw [← hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hpow_p1 x hx, mul_comm, Complex.ofReal_exp, Complex.ofReal_neg]
  have hint1 : IntegrableOn f1 (Set.Ioi 0) := integrableOn_exp_neg_div_exp_sub_one_mellin hs
  have hint2 : IntegrableOn f2 (Set.Ioi 0) :=
    (Complex.GammaIntegral_convergent hsm1_pos).congr_fun (fun x hx ↦ (hpow_m1 x hx).symm)
      measurableSet_Ioi
  have hint3 : IntegrableOn f3 (Set.Ioi 0) :=
    (Complex.GammaIntegral_convergent hs_pos).congr_fun (fun x _ ↦ by simp [f3, mul_comm])
      measurableSet_Ioi
  have hint4 : IntegrableOn f4 (Set.Ioi 0) :=
    (Complex.GammaIntegral_convergent hsp1_pos).congr_fun (fun x hx ↦ (hpow_p1 x hx).symm)
      measurableSet_Ioi
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s + 2) * (kernelF x : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), (f1 x - f2 x + (1 / 2 : ℂ) * f3 x - (1 / 12 : ℂ) * f4 x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpow3 : (x : ℂ) ^ (s + 2) / (x : ℂ) ^ (3 : ℕ) = (x : ℂ) ^ (s - 1) := by
      rw [← Complex.cpow_natCast (x : ℂ) 3, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hxC]
      congr 1; push_cast; ring
    rw [kernelF_eq_exp_sub_one hx.ne']; dsimp only [f1, f2, f3, f4, F]
    push_cast; rw [← hpow3]; field_simp [hxC]
  rw [hcongr,
    integral_sub (f := fun x ↦ f1 x - f2 x + (1 / 2 : ℂ) * f3 x) (g := fun x ↦ (1 / 12 : ℂ) * f4 x)
      ((hint1.sub hint2).add (hint3.const_mul _)) (hint4.const_mul _),
    integral_add (f := fun x ↦ f1 x - f2 x) (g := fun x ↦ (1 / 2 : ℂ) * f3 x)
      (hint1.sub hint2) (hint3.const_mul _),
    integral_sub hint1 hint2, integral_const_mul, integral_const_mul, hI1, hI2, hI3, hI4]
  have hG1 : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa only [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hsm1
  have hG2 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hG_m1 : Complex.Gamma (s - 1) = Complex.Gamma s / (s - 1) :=
    eq_div_of_mul_eq hsm1 (by rw [mul_comm]; exact hG1.symm)
  rw [hG2, hG_m1]
  ring

private lemma lt_convex_comb {a b c : ℝ} {t : unitInterval} (ha : c < a) (hb : c < b) :
    c < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · rw [← ht0]; simpa using ha
  · have h1 : (1 - (t : ℝ)) * c ≤ (1 - (t : ℝ)) * a :=
      mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr t.2.2)
    have h2 : (t : ℝ) * c < (t : ℝ) * b := mul_lt_mul_of_pos_left hb ht0
    linarith

private lemma joinedIn_segment_mellin {S : Set ℂ} {a b : ℂ}
    (h : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ S) : JoinedIn S a b :=
  ⟨Path.mk ⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩
    (by simp) (by simp), h⟩

private lemma isPreconnected_mellinDomain :
    IsPreconnected ({s : ℂ | -3 < s.re} \ {(-2 : ℂ), -1, 0, 1}) := by
  let S : Set ℂ := {s : ℂ | -3 < s.re} \ {(-2 : ℂ), -1, 0, 1}
  suffices IsPathConnected S from this.isConnected.isPreconnected
  refine ⟨2, ⟨by norm_num, by norm_num⟩, fun s hs ↦ ?_⟩
  have hs_re : -3 < s.re := hs.1
  have hgt_one {w : ℂ} (hw : 1 < w.re) : w ∈ S := by
    refine ⟨show -3 < w.re by linarith, fun hmem ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num at hw
  have him_ne {w : ℂ} (hw_re : -3 < w.re) (hw_im : w.im ≠ 0) : w ∈ S := by
    refine ⟨hw_re, fun hmem ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp at hw_im
  have hre_seg (a b : ℂ) (t : unitInterval) :
      ((1 - (t : ℝ)) • a + (t : ℝ) • b).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by simp
  have him_seg (a b : ℂ) (t : unitInterval) :
      ((1 - (t : ℝ)) • a + (t : ℝ) • b).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by simp
  have h2_re : (2 : ℂ).re = 2 := rfl
  have h2_im : (2 : ℂ).im = 0 := rfl
  by_cases hsim : s.im = 0
  · by_cases hs1 : 1 < s.re
    · refine joinedIn_segment_mellin fun t ↦ hgt_one ?_
      rw [hre_seg, h2_re]; exact lt_convex_comb (by norm_num) hs1
    · have h1 : JoinedIn S (2 : ℂ) (2 + Complex.I) := joinedIn_segment_mellin fun t ↦ hgt_one (by
        rw [hre_seg]; simp only [Complex.add_re, h2_re, Complex.I_re, add_zero]
        exact lt_convex_comb (by norm_num) (by norm_num))
      have h2 : JoinedIn S (2 + Complex.I) (s + Complex.I) := joinedIn_segment_mellin fun t ↦ by
        refine him_ne ?_ ?_
        · rw [hre_seg]; simp only [Complex.add_re, h2_re, Complex.I_re, add_zero]
          exact lt_convex_comb (by norm_num) hs_re
        · rw [him_seg]; simp [hsim]
      have h3 : JoinedIn S (s + Complex.I) s := joinedIn_segment_mellin fun t ↦ by
        rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · have hpt : (1 - (t : ℝ)) • (s + Complex.I) + (t : ℝ) • s = s := by simp [ht1]
          rwa [hpt]
        · refine him_ne ?_ ?_
          · rw [hre_seg]; simp only [Complex.add_re, Complex.I_re, add_zero]
            exact lt_convex_comb hs_re hs_re
          · rw [him_seg]; simp only [Complex.add_im, Complex.I_im, hsim, zero_add, mul_one,
              mul_zero, add_zero]; linarith
      exact (h1.trans h2).trans h3
  · have h1 : JoinedIn S (2 : ℂ) (2 + (s.im : ℂ) * Complex.I) := joinedIn_segment_mellin fun t ↦
      hgt_one (by
        rw [hre_seg]; simp only [Complex.add_re, h2_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
        exact lt_convex_comb (by norm_num) (by norm_num))
    have h2 : JoinedIn S (2 + (s.im : ℂ) * Complex.I) s := joinedIn_segment_mellin fun t ↦ by
      refine him_ne ?_ ?_
      · rw [hre_seg]; simp only [Complex.add_re, h2_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
        exact lt_convex_comb (by norm_num) hs_re
      · rw [him_seg]; simp only [Complex.add_im, h2_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
        ring_nf; exact hsim
    exact h1.trans h2

private lemma differentiableAt_kernelMellin {s : ℂ} (hs : -3 < s.re) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (z + 2) * (kernelF x : ℂ)) s := by
  let g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 3 * (kernelF x : ℂ)
  have hloc : LocallyIntegrableOn g (Set.Ioi 0) :=
    ((Complex.continuous_ofReal.comp continuous_id).pow 3 |>.mul
      (Complex.continuous_ofReal.comp continuous_kernelF)).locallyIntegrable.locallyIntegrableOn _
  have htop : g =O[atTop] fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t) := by
    have hpow :
        (fun t : ℝ ↦ t ^ 3 * Real.exp (-t)) =O[atTop] fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t) := by
      have h1 : (fun t : ℝ ↦ t ^ 3) =o[atTop] fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t) :=
        isLittleO_pow_exp_pos_mul_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)
      refine (h1.isBigO.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ Real.exp (-t)) atTop)).congr'
        (Eventually.of_forall fun _ ↦ rfl) (eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    refine (Asymptotics.IsBigO.of_bound (1 / 720) ?_).trans hpow
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le 3) (Real.exp_pos _).le)]
    dsimp only [g]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_real,
      Real.norm_eq_abs]
    calc t ^ 3 * |kernelF t| ≤ t ^ 3 * ((1 / 720) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (abs_kernelF_le ht.le) (pow_nonneg ht.le 3)
      _ = (1 / 720) * (t ^ 3 * Real.exp (-t)) := by ring
  have hbot : g =O[𝓝[>] 0] (· ^ (-(-3 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (1 / 720) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [g]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_real,
      Real.norm_eq_abs, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg ht.le 3)]
    have hbd := (abs_kernelF_le ht.le).trans (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
    calc t ^ 3 * |kernelF t| ≤ t ^ 3 * (1 / 720) :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg ht.le 3)
      _ = (1 / 720) * t ^ 3 := by ring
  have hdiff := mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1 / 2)
    hloc htop hbot hs
  refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  dsimp only [mellin, smul_eq_mul, g]
  rw [← Complex.cpow_natCast (x : ℂ) 3, ← mul_assoc, ← Complex.cpow_add _ _ hxC]
  congr 2; push_cast; ring

/-- **Mellin transform of `kernelF`** (``):
`∫ x in Ioi 0, (x : ℂ) ^ (s + 2) * (kernelF x : ℂ) = Γ(s) * (ζ(s) - 1 / (s - 1) - 1 / 2 - s / 12)`
for `-3 < s.re` and `s ∉ {-2, -1, 0, 1}`. -/
theorem integral_cpow_mul_kernelF {s : ℂ} (hs : -3 < s.re) (hs_neg2 : s ≠ -2)
    (hs_neg1 : s ≠ -1) (hs_zero : s ≠ 0) (hs_one : s ≠ 1) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s + 2) * (kernelF x : ℂ) =
      Complex.Gamma s * (riemannZeta s - 1 / (s - 1) - 1 / 2 - s / 12) := by
  let U : Set ℂ := {z : ℂ | -3 < z.re} \ {(-2 : ℂ), -1, 0, 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff (Set.toFinite _).isClosed
  let L : ℂ → ℂ := fun z ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (z + 2) * (kernelF x : ℂ)
  let R : ℂ → ℂ := fun z ↦ Complex.Gamma z * (riemannZeta z - 1 / (z - 1) - 1 / 2 - z / 12)
  have hL_an : AnalyticOnNhd ℂ L U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_kernelMellin hz.1).differentiableWithinAt) hU_open
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hnonpole : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
      have hm3 : m < 3 := by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        have : -3 < z.re := hz.1
        have : (m : ℝ) < 3 := by linarith
        exact_mod_cast this
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        exact hz.2 (by simp [hm])
    have hz1 : z ≠ 1 := fun h ↦ hz.2 (by simp [h])
    exact ((Complex.differentiableAt_Gamma z hnonpole).mul
      ((((differentiableAt_riemannZeta hz1).sub ((differentiableAt_const _).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1))).sub
        (differentiableAt_const _)).sub (differentiableAt_id.div_const _))).differentiableWithinAt
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (2 : ℂ), L z = R z := by
    have hmem : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    exact ((hmem.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦
      integral_cpow_mul_kernelF_of_one_lt_re hz).frequently
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an isPreconnected_mellinDomain
    ⟨by norm_num, by norm_num⟩ hfreq ⟨hs, by simp [hs_neg2, hs_neg1, hs_zero, hs_one]⟩

/-- Derivative of the Riemann zeta function at `-2`: `ζ'(-2) = -ζ(3) / (4 * π ^ 2)`. -/
theorem deriv_riemannZeta_neg_two :
    deriv riemannZeta (-2 : ℂ) = -riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (3 : ℂ)] fun s : ℂ ↦
      2 * ((2 * (Real.pi : ℂ)) ^ (-s)) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) *
        riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (3 : ℂ).re)] with s (hs : 1 < s.re)
    exact riemannZeta_one_sub (fun n h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by simp [h] at hs)
  have hd_lhs : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-2 : ℂ)) 3 := by
    simpa [Function.comp_def] using (show HasDerivAt riemannZeta (deriv riemannZeta (-2 : ℂ))
      ((1 : ℂ) - 3) by rw [show (1 : ℂ) - 3 = (-2 : ℂ) by norm_num]
                       exact (differentiableAt_riemannZeta (by norm_num)).hasDerivAt).comp (3 : ℂ)
      ((hasDerivAt_id (3 : ℂ)).const_sub 1)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_cos : HasDerivAt (fun s : ℂ ↦ Complex.cos ((Real.pi : ℂ) * s / 2))
      ((Real.pi : ℂ) / 2) 3 := by
    have h := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * 3 / 2)).comp (3 : ℂ)
      (by simpa using ((hasDerivAt_id (3 : ℂ)).const_mul (Real.pi : ℂ)).div_const (2 : ℂ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hsin : Complex.sin ((Real.pi : ℂ) * 3 / 2) = -1 := by
      rw [show (Real.pi : ℂ) * 3 / 2 = (((Real.pi * 3 / 2 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_sin, show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
    rw [hsin]; ring
  have hcos_val : Complex.cos ((Real.pi : ℂ) * 3 / 2) = 0 := by
    rw [show (Real.pi : ℂ) * 3 / 2 = (((Real.pi * 3 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cos, show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, Complex.ofReal_zero]
  have hd_pre : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s)) *
      Complex.Gamma s) 3 :=
    ((((hasDerivAt_neg (3 : ℂ)).const_cpow (Or.inl (by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'))).const_mul
      (2 : ℂ)).differentiableAt).mul (Complex.differentiableAt_Gamma 3 fun m h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
  have heq := hd_lhs.unique (((hd_pre.hasDerivAt.mul hd_cos).mul
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt).congr_of_eventuallyEq hev)
  simp only [Pi.mul_apply, hcos_val, mul_zero, zero_mul, zero_add] at heq
  have h2pow : 2 * ((2 * (Real.pi : ℂ)) ^ (-(3 : ℂ))) = 1 / (4 * (Real.pi : ℂ) ^ 3) := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, mul_pow]
    field_simp [hpi_ne]; ring
  have hGam3 : Complex.Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial_succ]
  rw [h2pow, hGam3] at heq
  have hsim : -deriv riemannZeta (-2 : ℂ) = riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
    rw [heq]; field_simp [hpi_ne]; ring
  calc deriv riemannZeta (-2 : ℂ) = -(-deriv riemannZeta (-2 : ℂ)) := by ring
    _ = -(riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2)) := by rw [hsim]
    _ = -riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := (neg_div _ _).symm

private lemma kernelMoment_eq_mellin_eval (n : ℕ) :
    (kernelMoment n : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (((n : ℂ) - 2) + 2) * (kernelF x : ℂ) := by
  rw [kernelMoment_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [sub_add_cancel, Complex.cpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

private lemma kernelMoment_eq_limit_residue {n : ℕ} {s₀ res slope : ℂ}
    (hs₀_eq : s₀ = (n : ℂ) - 2)
    (hres : Tendsto (fun s : ℂ ↦ (s - s₀) * Complex.Gamma s) (𝓝[≠] s₀) (𝓝 res))
    (hH_zero : riemannZeta s₀ - 1 / (s₀ - 1) - 1 / 2 - s₀ / 12 = 0)
    (hH_deriv : HasDerivAt (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1) - 1 / 2 - s / 12) slope s₀) :
    kernelMoment n = (res * slope).re := by
  let M : ℂ → ℂ := fun z ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (z + 2) * (kernelF x : ℂ)
  let H : ℂ → ℂ := fun z ↦ riemannZeta z - 1 / (z - 1) - 1 / 2 - z / 12
  have hs₀_re : -3 < s₀.re := by rw [hs₀_eq]; simp; linarith
  have hM_cont : Tendsto M (𝓝[≠] s₀) (𝓝 (M s₀)) :=
    (differentiableAt_kernelMellin hs₀_re).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun s : ℂ ↦ ((s - s₀) * Complex.Gamma s) * ((s - s₀)⁻¹ * (H s - H s₀)))
      (𝓝[≠] s₀) (𝓝 (res * slope)) :=
    hres.mul (hasDerivAt_iff_tendsto_slope.mp hH_deriv)
  have hev_eq : (fun s : ℂ ↦ ((s - s₀) * Complex.Gamma s) * ((s - s₀)⁻¹ * (H s - H s₀))) =ᶠ[𝓝[≠] s₀]
      M := by
    have hball_re : {z : ℂ | -3 < z.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_re
    have hfin : ({(-2 : ℂ), -1, 0, 1} \ {s₀})ᶜ ∈ 𝓝 s₀ :=
      (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hball_re, nhdsWithin_le_nhds hfin,
      self_mem_nhdsWithin] with s hs_re hs_fin hs_ne
    have hs_mem : s ∉ ({(-2 : ℂ), -1, 0, 1} : Set ℂ) := fun hmem ↦ hs_fin ⟨hmem, hs_ne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs_mem
    have hM_eq := integral_cpow_mul_kernelF hs_re hs_mem.1 hs_mem.2.1 hs_mem.2.2.1 hs_mem.2.2.2
    have hss : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    rw [show H s₀ = 0 from hH_zero, sub_zero, show M s = Complex.Gamma s * H s from hM_eq]
    field_simp [hss]
  have hM_eq : M s₀ = res * slope := tendsto_nhds_unique hM_cont (hprod.congr' hev_eq)
  have hkm : (kernelMoment n : ℂ) = M s₀ := by
    simpa only [M, hs₀_eq] using kernelMoment_eq_mellin_eval n
  have hkn := congrArg Complex.re (hkm.trans hM_eq)
  simpa using hkn

private lemma hasDerivAt_H_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ riemannZeta z - 1 / (z - 1) - 1 / 2 - z / 12)
      (deriv riemannZeta s + 1 / (s - 1) ^ 2 - 1 / 12) s := by
  have hdZ := (differentiableAt_riemannZeta hs).hasDerivAt
  have hd1 : HasDerivAt (fun z : ℂ ↦ 1 / (z - 1)) (-1 / (s - 1) ^ 2) s := by
    simp only [one_div]
    exact (((hasDerivAt_id s).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hs)).congr_deriv
      (by dsimp only [id_eq])
  refine (((hdZ.sub hd1).sub (hasDerivAt_const s (1 / 2 : ℂ))).sub
    ((hasDerivAt_id s).div_const (12 : ℂ))).congr_deriv (by ring)

private lemma differentiableAt_Gamma_one_comp_add (k : ℂ) :
    ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + (1 - k))) k :=
  (Complex.differentiableAt_Gamma 1 (fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp_of_eq
    (continuousAt_id.add continuousAt_const) (by ring)

/-- **Lemma 1(ii) (`μ₀`)**: `kernelMoment 0 = (1 / 2) * (deriv riemannZeta (-2)).re + 1 / 72`. -/
theorem kernelMoment_zero :
    kernelMoment 0 = (1 / 2) * (deriv riemannZeta (-2 : ℂ)).re + 1 / 72 := by
  have hres : Tendsto (fun s : ℂ ↦ (s - (-2 : ℂ)) * Complex.Gamma s) (𝓝[≠] (-2 : ℂ))
      (𝓝 (1 / 2 : ℂ)) := by
    have hgam : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 3)) (-2 : ℂ) := by
      simpa [show (1 : ℂ) - (-2 : ℂ) = 3 by norm_num] using differentiableAt_Gamma_one_comp_add (-2)
    have hcont : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 3) / ((s + 1) * s)) (-2 : ℂ) :=
      hgam.div ((continuousAt_id.add continuousAt_const).mul continuousAt_id) (by norm_num)
    have hlim : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 3) / ((s + 1) * s))
        (𝓝[≠] (-2 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-2 : ℂ)}ᶜ))
      rwa [show Complex.Gamma ((-2 : ℂ) + 3) / (((-2 : ℂ) + 1) * (-2 : ℂ)) = 1 / 2 by
        rw [show (-2 : ℂ) + 3 = 1 by norm_num, Complex.Gamma_one]; norm_num] at ht
    refine hlim.congr' ?_
    have hne0 : {(0 : ℂ), -1}ᶜ ∈ 𝓝 (-2 : ℂ) :=
      (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with s hs_mem hs_ne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs_mem
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
    have hs2 : s + 2 ≠ 0 := fun h ↦ hs_ne (by linear_combination h)
    have hs1 : s + 1 ≠ 0 := fun h ↦ hs_mem.2 (by linear_combination h)
    have hG : Complex.Gamma (s + 3) = (s + 2) * (s + 1) * s * Complex.Gamma s := by
      rw [show s + 3 = (s + 2) + 1 by ring, Complex.Gamma_add_one _ hs2,
        show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1,
        Complex.Gamma_add_one _ hs_mem.1]
      ring
    rw [hG]; field_simp [hs1, hs_mem.1]; ring
  have hH0 : riemannZeta (-2 : ℂ) - 1 / ((-2 : ℂ) - 1) - 1 / 2 - (-2 : ℂ) / 12 = 0 := by
    have hz := riemannZeta_neg_two_mul_nat_add_one 0
    simp only [Nat.cast_zero, zero_add, mul_one] at hz; rw [hz]; norm_num
  have hk := kernelMoment_eq_limit_residue (n := 0) (s₀ := -2) (by norm_num)
    hres hH0 (hasDerivAt_H_of_ne_one (by norm_num : (-2 : ℂ) ≠ 1))
  rw [hk]; simp only [Complex.mul_re, Complex.add_re, Complex.sub_re]
  norm_num [Complex.div_ofReal_re]; ring

/-- **Lemma 1(ii) (`μ₀` via `ζ(3)`)**:
`kernelMoment 0 = -(riemannZeta 3).re / (8 * π ^ 2) + 1 / 72`. -/
theorem kernelMoment_zero_eq :
    kernelMoment 0 = -(riemannZeta 3).re / (8 * Real.pi ^ 2) + 1 / 72 := by
  rw [kernelMoment_zero, deriv_riemannZeta_neg_two,
    show 4 * (Real.pi : ℂ) ^ 2 = (((4 * Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.neg_re]; ring

/-- **Lemma 1(ii) (`μ₁`)**: `kernelMoment 1 = -(deriv riemannZeta (-1)).re - 1 / 6`. -/
theorem kernelMoment_one :
    kernelMoment 1 = -(deriv riemannZeta (-1 : ℂ)).re - 1 / 6 := by
  have hres : Tendsto (fun s : ℂ ↦ (s - (-1 : ℂ)) * Complex.Gamma s) (𝓝[≠] (-1 : ℂ))
      (𝓝 (-1 : ℂ)) := by
    have hgam : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 2)) (-1 : ℂ) := by
      simpa [show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num] using differentiableAt_Gamma_one_comp_add (-1)
    have hcont : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 2) / s) (-1 : ℂ) :=
      hgam.div continuousAt_id (by norm_num)
    have hlim : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 2) / s) (𝓝[≠] (-1 : ℂ)) (𝓝 (-1 : ℂ)) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1 : ℂ)}ᶜ))
      rwa [show Complex.Gamma ((-1 : ℂ) + 2) / (-1 : ℂ) = -1 by
        rw [show (-1 : ℂ) + 2 = 1 by norm_num, Complex.Gamma_one]; norm_num] at ht
    refine hlim.congr' ?_
    have hne0 : ({(0 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (-1 : ℂ) :=
      isOpen_compl_singleton.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with s hs_mem hs_ne
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
    have hs0 : s ≠ 0 := by simpa using hs_mem
    have hs1 : s + 1 ≠ 0 := fun h ↦ hs_ne (by linear_combination h)
    have hG : Complex.Gamma (s + 2) = (s + 1) * s * Complex.Gamma s := by
      rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1,
        Complex.Gamma_add_one _ hs0]
      ring
    rw [hG]; field_simp [hs0]; ring
  have hH0 : riemannZeta (-1 : ℂ) - 1 / ((-1 : ℂ) - 1) - 1 / 2 - (-1 : ℂ) / 12 = 0 := by
    have hz := riemannZeta_neg_nat_eq_bernoulli 1
    simp only [Nat.cast_one, pow_one, neg_mul, one_mul, Nat.reduceAdd, bernoulli_two] at hz
    rw [hz]; norm_num
  have hk := kernelMoment_eq_limit_residue (n := 1) (s₀ := -1) (by norm_num)
    hres hH0 (hasDerivAt_H_of_ne_one (by norm_num : (-1 : ℂ) ≠ 1))
  rw [hk]; simp only [neg_mul, Complex.neg_re]
  norm_num [Complex.div_ofReal_re]; ring

/-- **Lemma 1(ii) (`μ₁` via Glaisher–Kinkelin `A`)**:
`kernelMoment 1 = Real.log Real.glaisherKinkelinConstant - 1 / 4`. -/
theorem kernelMoment_one_eq :
    kernelMoment 1 = Real.log Real.glaisherKinkelinConstant - 1 / 4 := by
  rw [kernelMoment_one, Real.log_glaisherKinkelinConstant]; ring

/-- **Lemma 1(ii) (`μ₂`)**: `kernelMoment 2 = (deriv riemannZeta 0).re + 11 / 12`. -/
theorem kernelMoment_two :
    kernelMoment 2 = (deriv riemannZeta 0).re + 11 / 12 := by
  have hres : Tendsto (fun s : ℂ ↦ (s - (0 : ℂ)) * Complex.Gamma s) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 1)) (0 : ℂ) := by
      simpa using differentiableAt_Gamma_one_comp_add 0
    have hlim : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
      simpa [Complex.Gamma_one] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs_ne
    rw [Complex.Gamma_add_one s hs_ne, sub_zero]
  have hH0 : riemannZeta (0 : ℂ) - 1 / ((0 : ℂ) - 1) - 1 / 2 - (0 : ℂ) / 12 = 0 := by
    rw [riemannZeta_zero]; norm_num
  have hk := kernelMoment_eq_limit_residue (n := 2) (s₀ := 0) (by norm_num)
    hres hH0 (hasDerivAt_H_of_ne_one (by norm_num : (0 : ℂ) ≠ 1))
  rw [hk]; simp only [one_mul, Complex.sub_re, Complex.add_re]
  norm_num [Complex.div_ofReal_re]; ring

/-- **Lemma 1(ii) (`μ₂` via `log(2π)`)**: `kernelMoment 2 = -Real.log (2 * π) / 2 + 11 / 12`. -/
theorem kernelMoment_two_eq :
    kernelMoment 2 = -Real.log (2 * Real.pi) / 2 + 11 / 12 := by
  rw [kernelMoment_two, deriv_riemannZeta_zero,
    show (2 : ℂ) * Real.pi = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_neg,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.ofReal_re]

/-- **Lemma 1(ii) (`μ₃`)**: `kernelMoment 3 = Real.eulerMascheroniConstant - 7 / 12`. -/
theorem kernelMoment_three :
    kernelMoment 3 = Real.eulerMascheroniConstant - 7 / 12 := by
  let M : ℂ → ℂ := fun z ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (z + 2) * (kernelF x : ℂ)
  have hM_cont : Tendsto M (𝓝[≠] (1 : ℂ)) (𝓝 (M 1)) :=
    (differentiableAt_kernelMellin (by norm_num : -3 < (1 : ℂ).re)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hGam_lim : Tendsto Complex.Gamma (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    simpa [Complex.Gamma_one] using
      Complex.differentiableAt_Gamma_one.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hZ_lim : Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) (𝓝[≠] (1 : ℂ))
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    tendsto_riemannZeta_sub_one_div
  have hlin_lim : Tendsto (fun s : ℂ ↦ -(1 / 2 : ℂ) - s / 12) (𝓝[≠] (1 : ℂ))
      (𝓝 (-(1 / 2 : ℂ) - 1 / 12)) :=
    (tendsto_const_nhds.sub (tendsto_id.div_const 12)).mono_left nhdsWithin_le_nhds
  have hprod := hGam_lim.mul (hZ_lim.add hlin_lim)
  have hev_eq : (fun s : ℂ ↦ Complex.Gamma s * ((riemannZeta s - 1 / (s - 1)) +
      (-(1 / 2 : ℂ) - s / 12))) =ᶠ[𝓝[≠] (1 : ℂ)] M := by
    have hball_re : {z : ℂ | -3 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : -3 < (1 : ℂ).re)
    have hfin : ({(-2 : ℂ), -1, 0} : Set ℂ)ᶜ ∈ 𝓝 (1 : ℂ) :=
      (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp; norm_num)
    filter_upwards [nhdsWithin_le_nhds hball_re, nhdsWithin_le_nhds hfin,
      self_mem_nhdsWithin] with s hs_re hs_fin hs_ne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs_fin
    have hM_eq := integral_cpow_mul_kernelF hs_re hs_fin.1 hs_fin.2.1 hs_fin.2.2 hs_ne
    dsimp only [M]; rw [hM_eq]; ring
  have hM1 : M 1 = 1 * ((Real.eulerMascheroniConstant : ℂ) + (-(1 / 2 : ℂ) - 1 / 12)) :=
    tendsto_nhds_unique hM_cont (hprod.congr' hev_eq)
  have hkm : (kernelMoment 3 : ℂ) = M 1 := by
    simpa only [M, show (((3 : ℕ) : ℂ) - 2) + 2 = (1 : ℂ) + 2 by norm_num] using
      kernelMoment_eq_mellin_eval 3
  have hkn := congrArg Complex.re (hkm.trans hM1)
  simpa using hkn.trans (by norm_num; ring)

/-- **Lemma 1(ii) (`μₙ` for `n ≥ 4`)**:
`kernelMoment n = ((n - 3).factorial : ℝ) * ((riemannZeta (n - 2)).re - 1 / (n - 3) - 1 / 2 -
(n - 2) / 12)`. -/
theorem kernelMoment_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    kernelMoment n = ((n - 3).factorial : ℝ) *
      ((riemannZeta ((n - 2 : ℕ) : ℂ)).re - 1 / ((n : ℝ) - 3) - 1 / 2 - ((n : ℝ) - 2) / 12) := by
  let s : ℂ := ((n - 2 : ℕ) : ℂ)
  have hs_eq : s = (n : ℂ) - 2 := by
    have h2 : 2 ≤ n := by omega
    simp only [s, Nat.cast_sub h2, Nat.cast_ofNat]
  have hs_re : 2 ≤ s.re := by
    rw [hs_eq]; simp
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hM := integral_cpow_mul_kernelF (s := s) (by linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
    (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  have hkm := kernelMoment_eq_mellin_eval n
  rw [← hs_eq, hM] at hkm
  have hGam : Complex.Gamma s = ((n - 3).factorial : ℝ) := by
    rw [show s = ((n - 3 : ℕ) : ℂ) + 1 by simp only [s]; norm_cast; omega,
      Complex.Gamma_nat_eq_factorial]
    simp
  rw [hGam] at hkm
  have hre := congrArg Complex.re hkm
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.sub_re] at hre
  have hdiv1 : (1 / (s - 1)).re = 1 / ((n : ℝ) - 3) := by
    rw [show s - 1 = (((n : ℝ) - 3 : ℝ) : ℂ) by rw [hs_eq]; push_cast; ring,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.ofReal_re]
  have hdiv2 : (s / 12).re = ((n : ℝ) - 2) / 12 := by
    rw [show s = (((n : ℝ) - 2 : ℝ) : ℂ) by rw [hs_eq]; push_cast; rfl,
      show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.ofReal_re]
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  rw [hdiv1, hhalf, hdiv2] at hre
  exact hre

/-! ### 4. Non-complete-monotonicity of `kernelF` and `-kernelF` -/

/-- `Papers.arxiv_2109_12061.kernelF` is not completely monotone on `(0, ∞)` (already `kernelF 1
< 0`). -/
theorem kernelF_not_completely_monotone :
    ¬ (∀ n : ℕ, ∀ x > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n kernelF x) := by
  intro h
  have h0 := h 0 1 zero_lt_one
  simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
  exact (kernelF_neg_of_pos zero_lt_one).not_ge h0

/-- `-Papers.arxiv_2109_12061.kernelF` is not completely monotone on `(0, ∞)` (Section 3, line
501):
`(-1) ^ 14 * (-kernelF)^(14)(0) = -f^(14)(0) = -14951 / 29302560 < 0`, so by continuity of the
14th derivative at `0`, `(-1) ^ 14 * iteratedDeriv 14 (-kernelF) x < 0` for small `x > 0`. -/
theorem neg_kernelF_not_completely_monotone :
    ¬ (∀ n : ℕ, ∀ x > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ -kernelF t) x) := by
  have hf14 : iteratedDeriv 14 kernelF 0 = ((14951 / 29302560 : ℚ) : ℝ) := by
    have hsum :
        ∑ k ∈ Finset.range (14 / 2 + 1),
          (bernoulli (2 * k + 4) : ℝ) /
            (((14 - 2 * k).factorial : ℝ) * ((2 * k + 4).factorial : ℝ)) =
          ((∑ k ∈ Finset.range (14 / 2 + 1),
            bEven (k + 2) / (((14 - 2 * k).factorial : ℚ) * ((2 * k + 4).factorial : ℚ)) : ℚ) :
            ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hb : bernoulli (2 * k + 4) = bEven (k + 2) := by
        rw [show 2 * k + 4 = 2 * (k + 2) by omega]
        exact bernoulli_two_mul_eq_bEven (k + 2) (by omega)
      rw [hb]; push_cast; rfl
    have hrat :
        (-1 : ℚ) ^ 14 * ((Nat.factorial 14 : ℕ) : ℚ) *
          ∑ k ∈ Finset.range (14 / 2 + 1),
            bEven (k + 2) / (((14 - 2 * k).factorial : ℚ) * ((2 * k + 4).factorial : ℚ)) =
          14951 / 29302560 := by
      norm_num [Finset.sum_range_succ, bEven, Nat.factorial_succ]
    rw [iteratedDeriv_kernelF_zero 14, hsum]
    exact_mod_cast hrat
  have hcont : ContinuousAt (iteratedDeriv 14 kernelF) 0 :=
    (analyticAt_iteratedDeriv 14 analyticAt_kernelF_zero).continuousAt
  have hpos_nhds : ∀ᶠ x : ℝ in 𝓝 0, 0 < iteratedDeriv 14 kernelF x :=
    hcont.eventually (isOpen_Ioi.mem_nhds (by rw [hf14]; norm_num))
  rw [Metric.eventually_nhds_iff] at hpos_nhds
  obtain ⟨ε, hε, hε_pos⟩ := hpos_nhds
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have h14_pos : 0 < iteratedDeriv 14 kernelF (ε / 2) := hε_pos hmem
  intro h
  have hle := h 14 (ε / 2) (half_pos hε)
  have hneg_eq : iteratedDeriv 14 (fun t : ℝ ↦ -kernelF t) (ε / 2) =
      -iteratedDeriv 14 kernelF (ε / 2) := by
    simp
  rw [hneg_eq, show (-1 : ℝ) ^ 14 = 1 by norm_num, one_mul] at hle
  linarith

end Papers.arxiv_2109_12061
