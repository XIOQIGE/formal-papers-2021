module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04072.Defs

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Analytical Background for Elliptic Integral and Inverse Hyperbolic Tangent Bounds

This module proves the power series expansions, derivative formulas, asymptotic boundary limits,
and cited literature monotonicity lemmas underlying Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`),
built from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.04072».seqA_pos`, `Papers.«arxiv-2103.04072».seqA_succ`: basic positivity and
  recurrence for $a_n = ((1/2)_n / n!)^2$.
* `Papers.«arxiv-2103.04072».hasSum_artanh`, `Papers.«arxiv-2103.04072».hasSum_artanh_div`,
  `Papers.«arxiv-2103.04072».log_artanh_div_pos`,
  `Papers.«arxiv-2103.04072».funF1_sq_eq_artanh_div`: Maclaurin series, positivity, and
  hypergeometric identity for $\mathrm{arth}\,r / r$ (`\eqref{arth}`).
* `Papers.«arxiv-2103.04072».hasDerivAt_funF0`, `Papers.«arxiv-2103.04072».hasDerivAt_funF1`,
  `Papers.«arxiv-2103.04072».hasSum_legendreEc_sub_sq_mul_legendreK_div_sq`: derivative relations
  `\eqref{F0'F1'}` and series identity `\eqref{Form3}`.
* `Papers.«arxiv-2103.04072».image_Ioo_of_strictMonoOn_of_tendsto`,
  `Papers.«arxiv-2103.04072».strictMonoOn_div_of_tendsto_zero_left`: interval-range and
  endpoint-limit monotone l'Hôpital helpers.
* `Papers.«arxiv-2103.04072».strictAntiOn_one_sub_sq_mul_artanh_div`,
  `Papers.«arxiv-2103.04072».strictAntiOn_funH1`,
  `Papers.«arxiv-2103.04072».strictMonoOn_legendreK_sub_legendreEc_div_sq_mul_legendreK`,
  `Papers.«arxiv-2103.04072».strictAntiOn_funH5`–`strictAntiOn_funH7`: cited special-function
  monotonicity lemmas proved unconditionally.

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - `\eqref{K-E}`, `\eqref{arth}`, `\eqref{F0'F1'}` (Section 1).
  - `\eqref{Form1}`–`\eqref{Form3}` and cited literature lemmas in Sections 2–4.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Polynomial Set TauCeti.Real
open scoped Nat Topology

/-! ### Basic Properties of $a_n$ and $\tilde{a}_n$ -/

lemma seqA_zero : seqA 0 = 1 := by rw [seqA_def]; norm_num

lemma seqA_one : seqA 1 = 1 / 4 := by
  have h1 : Real.centralBinomHalf 1 = 1 / 2 := by
    have hb : Nat.centralBinom 1 = 2 := rfl
    rw [Real.centralBinomHalf_def, hb]; norm_num
  rw [seqA_def, h1]; norm_num

lemma seqA_two : seqA 2 = 9 / 64 := by
  have h2 : Real.centralBinomHalf 2 = 3 / 8 := by
    have hb : Nat.centralBinom 2 = 6 := rfl
    rw [Real.centralBinomHalf_def, hb]; norm_num
  rw [seqA_def, h2]; norm_num

lemma seqA_three : seqA 3 = 25 / 256 := by
  have h3 : Real.centralBinomHalf 3 = 5 / 16 := by
    have hb : Nat.centralBinom 3 = 20 := rfl
    rw [Real.centralBinomHalf_def, hb]; norm_num
  rw [seqA_def, h3]; norm_num

lemma seqA_four : seqA 4 = 1225 / 16384 := by
  have h4 : Real.centralBinomHalf 4 = 35 / 128 := by
    have hb : Nat.centralBinom 4 = 70 := rfl
    rw [Real.centralBinomHalf_def, hb]; norm_num
  rw [seqA_def, h4]; norm_num

lemma seqA_pos (n : ℕ) : 0 < seqA n := pow_pos (Real.centralBinomHalf_pos n) 2

lemma seqA_succ (n : ℕ) :
    seqA (n + 1) = ((2 * (n : ℝ) + 1) / (2 * (n + 1 : ℝ))) ^ 2 * seqA n := by
  simp only [seqA_def, Real.centralBinomHalf_succ]; ring

lemma seqATilde_zero : seqATilde 0 = -1 / 4 := by norm_num [seqATilde_def, seqA_zero]

lemma seqATilde_one : seqATilde 1 = 0 := by norm_num [seqATilde_def, seqA_one]

lemma seqATilde_two : seqATilde 2 = 3 / 320 := by norm_num [seqATilde_def, seqA_two]

/-! ### Hypergeometric Coefficients and Series Expansions -/

lemma ordinaryHypergeometricCoefficient_half_half_one (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n = seqA n := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient, seqA_zero]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [seqA_succ, ← ih]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_inv, mul_inv]; field_simp [hn]; ring

lemma ordinaryHypergeometricCoefficient_neg_half_half_one (n : ℕ) :
    ordinaryHypergeometricCoefficient (-1 / 2 : ℝ) (1 / 2) 1 n =
      -seqA n / (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient, seqA_zero]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [seqA_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
      intro h
      exact absurd (by exact_mod_cast (by linarith : 2 * (n : ℝ) = 1) : 2 * n = 1) (by omega)
    have h2n1' : 2 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep :
        (((n : ℝ) + 1) * (n ! : ℝ))⁻¹ *
          ((ascPochhammer ℝ n).eval (-1 / 2) * (-1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval 1 * (1 + (n : ℝ)))⁻¹ =
        ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ^ 2) *
          ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-1 / 2) *
            (ascPochhammer ℝ n).eval (1 / 2) * ((ascPochhammer ℝ n).eval 1)⁻¹) := by
      rw [mul_inv, mul_inv]; field_simp [hn1]; ring
    rw [hstep, ih]
    field_simp [hn1, h2n1, h2n1']; ring

lemma ordinaryHypergeometricCoefficient_half_one_three_halves (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 (3 / 2) n = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ih ⊢
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hstep :
        (((n : ℝ) + 1) * (n ! : ℝ))⁻¹ *
          ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval 1 * (1 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (3 / 2) * (3 / 2 + (n : ℝ)))⁻¹ =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 3)) *
          ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 *
            ((ascPochhammer ℝ n).eval (3 / 2))⁻¹) := by
      rw [mul_inv, mul_inv]; field_simp [hn1]; ring
    rw [hstep, ih]
    field_simp [h2n1, h2n3]; ring

lemma ordinaryHypergeometricCoefficient_half_half_two (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 2 n = seqA n / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient, seqA_zero]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [seqA_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hstep :
        (((n : ℝ) + 1) * (n ! : ℝ))⁻¹ *
          ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval 2 * (2 + (n : ℝ)))⁻¹ =
        ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) *
            (ascPochhammer ℝ n).eval (1 / 2) * ((ascPochhammer ℝ n).eval 2)⁻¹) := by
      rw [mul_inv, mul_inv]; field_simp [hn1]; ring
    rw [hstep, ih]
    field_simp [hn1, hn2]; ring

lemma ordinaryHypergeometricCoefficient_half_one_five_halves (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 (5 / 2) n =
      3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at ih ⊢
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n5 : 2 * ((n : ℝ) + 1) + 3 ≠ 0 := by positivity
    have hstep :
        (((n : ℝ) + 1) * (n ! : ℝ))⁻¹ *
          ((ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval 1 * (1 + (n : ℝ))) *
          ((ascPochhammer ℝ n).eval (5 / 2) * (5 / 2 + (n : ℝ)))⁻¹ =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 5)) *
          ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval 1 *
            ((ascPochhammer ℝ n).eval (5 / 2))⁻¹) := by
      rw [mul_inv, mul_inv]; field_simp [hn1]; ring
    rw [hstep, ih]
    field_simp [h2n1, h2n3, h2n5]; ring

lemma hasSum_funF0 {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ ↦ seqA n * x ^ n) (funF0 x) := by
  have h := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (by simpa using hx)
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [ordinaryHypergeometricCoefficient_half_half_one]

lemma hasSum_funF1 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n / (2 * (n : ℝ) + 1)) (funF1 x) := by
  have h := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (by simpa using hx)
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [ordinaryHypergeometricCoefficient_half_one_three_halves, one_div_mul_eq_div]

lemma hasSum_funG0 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ seqA n / ((n : ℝ) + 1) * x ^ n) (funG0 x) := by
  have h := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 (by simpa using hx)
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [ordinaryHypergeometricCoefficient_half_half_two]

lemma hasSum_funG1 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ 3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * x ^ n) (funG1 x) := by
  have h := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) 1 (5 / 2) (by simpa using hx)
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [ordinaryHypergeometricCoefficient_half_one_five_halves]

lemma legendreK_eq_pi_div_two_mul_funF0 {r : ℝ} (hr : r ^ 2 < 1) :
    legendreK r = Real.pi / 2 * funF0 (r ^ 2) :=
  legendreK_eq_ordinaryHypergeometric hr

lemma legendreEc_eq_pi_div_two_mul_2F1 {r : ℝ} (hr : r ^ 2 < 1) :
    legendreEc r = Real.pi / 2 * ₂F₁ (-1 / 2 : ℝ) (1 / 2) 1 (r ^ 2) :=
  legendreEc_eq_ordinaryHypergeometric hr

lemma hasSum_two_div_pi_mul_legendreK {r : ℝ} (hr : r ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ seqA n * r ^ (2 * n)) (2 / Real.pi * legendreK r) := by
  have hr2 : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  have h := hasSum_funF0 hr2
  have heq : 2 / Real.pi * legendreK r = funF0 (r ^ 2) := by
    rw [legendreK_eq_pi_div_two_mul_funF0 hr]; field_simp [Real.pi_ne_zero]
  rw [heq]
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [pow_mul]

lemma hasSum_two_div_pi_mul_legendreEc {r : ℝ} (hr : r ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ (-seqA n / (2 * (n : ℝ) - 1)) * r ^ (2 * n))
      (2 / Real.pi * legendreEc r) := by
  have hr2 : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  have h := hasSum_ordinaryHypergeometric (-1 / 2 : ℝ) (1 / 2) (1 : ℝ) hr2
  have heq : 2 / Real.pi * legendreEc r = ₂F₁ (-1 / 2 : ℝ) (1 / 2) 1 (r ^ 2) := by
    rw [legendreEc_eq_pi_div_two_mul_2F1 hr]; field_simp [Real.pi_ne_zero]
  rw [heq]
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [ordinaryHypergeometricCoefficient_neg_half_half_one, pow_mul]

/-! ### Derivatives of $F_0, F_1$ and Series of $\mathrm{arth}\,r$ -/

/-- Derivative relation $F_0'(x) = \frac{G_0(x)}{4(1-x)}$ on $(-1, 1)$ (`\eqref{F0'F1'}`). -/
theorem hasDerivAt_funF0 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt funF0 (funG0 x / (4 * (1 - x))) x := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have hd := hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc (by simpa using hx)
  have heul := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (3 / 2) (c := 2)
    (fun _ ↦ by positivity) hx
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hsimp : (1 / 2 : ℝ) * (1 / 2) / 1 *
      ₂F₁ ((1 / 2 : ℝ) + 1) ((1 / 2 : ℝ) + 1) ((1 : ℝ) + 1) x = funG0 x / (4 * (1 - x)) := by
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, heul]
    have hpow : (1 - x) ^ ((2 : ℝ) - 3 / 2 - 3 / 2) = (1 - x)⁻¹ := by
      rw [show (2 : ℝ) - 3 / 2 - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
    have harg : ₂F₁ ((2 : ℝ) - 3 / 2) ((2 : ℝ) - 3 / 2) 2 x = funG0 x := by
      norm_num [funG0_def]
    rw [hpow, harg]
    field_simp [h1x]; ring
  exact hsimp ▸ hd

/-- Derivative relation $F_1'(x) = \frac{G_1(x)}{3(1-x)}$ on $(-1, 1)$ (`\eqref{F0'F1'}`). -/
theorem hasDerivAt_funF1 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt funF1 (funG1 x / (3 * (1 - x))) x := by
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have hd := hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) 1 hc (by simpa using hx)
  have heul := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (2 : ℝ) (c := 5 / 2)
    (fun _ ↦ by positivity) hx
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hsimp : (1 / 2 : ℝ) * 1 / (3 / 2) *
      ₂F₁ ((1 / 2 : ℝ) + 1) ((1 : ℝ) + 1) ((3 / 2 : ℝ) + 1) x = funG1 x / (3 * (1 - x)) := by
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, heul]
    have hpow : (1 - x) ^ ((5 / 2 : ℝ) - 3 / 2 - 2) = (1 - x)⁻¹ := by
      rw [show (5 / 2 : ℝ) - 3 / 2 - 2 = -1 by norm_num, Real.rpow_neg_one]
    have harg : ₂F₁ ((5 / 2 : ℝ) - 3 / 2) ((5 / 2 : ℝ) - 2) (5 / 2) x = funG1 x := by
      have hsym := ordinaryHypergeometric_symm (1 : ℝ) (1 / 2) (5 / 2) (x := x)
      convert hsym using 2 <;> norm_num [funG1_def]
    rw [hpow, harg]
    field_simp [h1x]
  exact hsimp ▸ hd

lemma deriv_funF0 {x : ℝ} (hx : |x| < 1) : deriv funF0 x = funG0 x / (4 * (1 - x)) :=
  (hasDerivAt_funF0 hx).deriv

lemma deriv_funF1 {x : ℝ} (hx : |x| < 1) : deriv funF1 x = funG1 x / (3 * (1 - x)) :=
  (hasDerivAt_funF1 hx).deriv

private lemma funF1_add_mul_funG1_eq_inv {x : ℝ} (hx : |x| < 1) :
    funF1 x + 2 * x / (3 * (1 - x)) * funG1 x = (1 - x)⁻¹ := by
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hsum := ((hasSum_funF1 hx).mul_left (1 - x)).add ((hasSum_funG1 hx).mul_left (2 / 3 * x))
  let a : ℕ → ℝ := fun n ↦ x ^ n / (2 * (n : ℝ) + 1)
  have hcongr : (fun n : ℕ ↦ (1 - x) * (x ^ n / (2 * (n : ℝ) + 1)) +
      2 / 3 * x * (3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * x ^ n)) =
      fun n : ℕ ↦ a n - a (n + 1) := by
    ext n
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h2n3' : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    dsimp only [a]; push_cast; rw [pow_succ']; field_simp [h2n1, h2n3, h2n3']; ring
  rw [hcongr] at hsum
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (a n - a (n + 1))) atTop
      (𝓝 ((1 - x) * funF1 x + 2 / 3 * x * funG1 x)) := hsum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (a n - a (n + 1))) atTop (𝓝 1) := by
    have hpow : Tendsto (fun N : ℕ ↦ x ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx
    have hinv : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
    have haN : Tendsto a atTop (𝓝 0) := by
      simpa only [a, div_eq_mul_inv, mul_zero] using hpow.mul hinv
    have ha0 : a 0 = 1 := by simp [a]
    have ht := tendsto_const_nhds (x := (1 : ℝ)).sub haN
    rw [sub_zero] at ht
    refine ht.congr fun N ↦ ?_
    rw [Finset.sum_range_sub' a N, ha0]
  have heq := tendsto_nhds_unique ht1 ht2
  field_simp [h1x] at heq ⊢
  linear_combination heq

/-- Product identity $r F_1(r^2) = \mathrm{arth}\,r$ on $(-1, 1)$. -/
theorem mul_funF1_sq_eq_artanh {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    r * funF1 (r ^ 2) = Real.artanh r := by
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun u ↦ u * funF1 (u ^ 2) - Real.artanh u) 0 t := by
    intro t ht
    have ht2 : |t ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    have hcomp : HasDerivAt (fun u : ℝ ↦ funF1 (u ^ 2))
        (funG1 (t ^ 2) / (3 * (1 - t ^ 2)) * (2 * t)) t :=
      HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) (h₂ := funF1) t (hasDerivAt_funF1 ht2) hsq
    have h1 := ((hasDerivAt_id' t).mul hcomp).sub (Real.hasDerivAt_artanh ht)
    refine h1.congr_deriv ?_
    have hid := funF1_add_mul_funG1_eq_inv ht2
    linear_combination hid
  have hconst : ∀ t ∈ Ioo (-1 : ℝ) 1,
      t * funF1 (t ^ 2) - Real.artanh t = (0 : ℝ) * funF1 ((0 : ℝ) ^ 2) - Real.artanh 0 := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) ht ⟨by norm_num, by norm_num⟩
  have h0 := hconst r hr
  simp only [zero_mul, Real.artanh_zero, sub_zero, sub_eq_zero] at h0
  exact h0

/-- Maclaurin series of $\mathrm{arth}\,r$ on $(-1, 1)$. -/
theorem hasSum_artanh {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (Real.artanh r) := by
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2]
  have h := (hasSum_funF1 hr2).mul_left r
  rw [mul_funF1_sq_eq_artanh hr] at h
  refine h.congr_fun fun n : ℕ ↦ ?_
  rw [← pow_mul, pow_succ', mul_div_assoc']

/-- Hypergeometric identity $\mathrm{arth}\,r / r = F_1(r^2)$ for $r \in (-1, 1) \setminus \{0\}$
(`\eqref{arth}`). -/
theorem funF1_sq_eq_artanh_div {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    funF1 (r ^ 2) = Real.artanh r / r := by
  rw [← mul_funF1_sq_eq_artanh hr, mul_div_cancel_left₀ _ hr0]

/-- Maclaurin series of $\mathrm{arth}\,r / r$ for $r \in (-1, 1) \setminus \{0\}$
(`\eqref{arth}`). -/
theorem hasSum_artanh_div {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun n : ℕ ↦ r ^ (2 * n) / (2 * (n : ℝ) + 1)) (Real.artanh r / r) := by
  have hr2 : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2]
  rw [← funF1_sq_eq_artanh_div hr hr0]
  refine (hasSum_funF1 hr2).congr_fun fun n : ℕ ↦ ?_
  rw [pow_mul]

/-- Derivative-series bridge
$(\mathscr{E}(r) - (1-r^2)\mathscr{K}(r)) / r^2 = \frac{\pi}{4}G_0(r^2)$ (`\eqref{Form3}`). -/
theorem legendreEc_sub_sq_mul_legendreK_div_sq_eq {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1) :
    (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 = Real.pi / 4 * funG0 (r ^ 2) := by
  have hr2 : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  have hd1 := hasDerivAt_legendreK hr1
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1; ring
  have hcomp : HasDerivAt (fun u : ℝ ↦ funF0 (u ^ 2))
      (funG0 (r ^ 2) / (4 * (1 - r ^ 2)) * (2 * r)) r :=
    HasDerivAt.comp (h := fun u : ℝ ↦ u ^ 2) (h₂ := funF0) r (hasDerivAt_funF0 hr2) hsq
  have hd2 := hcomp.const_mul (Real.pi / 2)
  have heq : (fun t ↦ Real.pi / 2 * funF0 (t ^ 2)) =ᶠ[𝓝 r] legendreK := by
    filter_upwards [(isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hr1] with t ht
    exact (legendreK_eq_pi_div_two_mul_funF0 ht).symm
  have hd2' := hd2.congr_of_eventuallyEq heq.symm
  have hderiv := hd1.unique hd2'
  calc
    (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2
      = ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))) * ((1 - r ^ 2) / r) := by
          field_simp [hr0, h1r]
    _ = (Real.pi / 2 * (funG0 (r ^ 2) / (4 * (1 - r ^ 2)) * (2 * r))) * ((1 - r ^ 2) / r) := by
          rw [hderiv]
    _ = Real.pi / 4 * funG0 (r ^ 2) := by field_simp [hr0, h1r]

/-- Series expansion `\eqref{Form3}` for $(\mathscr{E}(r) - (1-r^2)\mathscr{K}(r)) / r^2$. -/
theorem hasSum_legendreEc_sub_sq_mul_legendreK_div_sq {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ Real.pi / 4 * (seqA n / ((n : ℝ) + 1)) * r ^ (2 * n))
      ((legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2) := by
  have hr2 : |r ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg r)]
  rw [legendreEc_sub_sq_mul_legendreK_div_sq_eq hr0 hr1]
  refine ((hasSum_funG0 hr2).mul_left (Real.pi / 4)).congr_fun fun n : ℕ ↦ ?_
  rw [pow_mul, mul_assoc]

/-! ### Elementary Strict Bounds on $(0, 1)$ -/

lemma artanh_div_gt_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 1 < Real.artanh r / r := by
  have h1 : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs := hasSum_artanh_div h1 hr.1.ne'
  have hle := hs.summable.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun n _ ↦ div_nonneg (pow_nonneg hr.1.le _) (by positivity))
  rw [hs.tsum_eq, Finset.sum_pair (by decide)] at hle
  simp only [Nat.cast_zero, mul_zero, pow_zero, zero_add, div_one, Nat.cast_one, mul_one] at hle
  have hr2 : 0 < r ^ 2 / 3 := div_pos (sq_pos_of_pos hr.1) (by norm_num)
  linarith

lemma log_artanh_div_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < Real.log (Real.artanh r / r) :=
  Real.log_pos (artanh_div_gt_one hr)

lemma legendreK_gt_pi_div_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Real.pi / 2 < legendreK r := by
  have hlt := strictMonoOn_legendreK ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
  simpa only [legendreK_zero] using hlt

lemma log_two_div_pi_mul_legendreK_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (2 * legendreK r / Real.pi) := by
  refine Real.log_pos ?_
  have hK := legendreK_gt_pi_div_two hr
  rw [lt_div_iff₀ Real.pi_pos]
  linarith

lemma one_sub_sq_mul_legendreK_lt_legendreEc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) * legendreK r < legendreEc r := by
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs := hasSum_legendreEc_sub_sq_mul_legendreK_div_sq hr.1.ne' hr1
  have hpos : 0 < (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2 := by
    rw [← hs.tsum_eq]
    refine hs.summable.tsum_pos (fun n ↦ ?_) 0
      (by simp only [seqA_zero, CharP.cast_eq_zero, zero_add, div_one, mul_zero, pow_zero,
        mul_one]; positivity)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (seqA_pos n).le (by linarith)))
      (pow_nonneg hr.1.le (2 * n))
  have hnum := (div_pos_iff_of_pos_right (sq_pos_of_pos hr.1)).mp hpos
  linarith

lemma legendreEc_lt_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    legendreEc r < legendreK r := by
  have h1 := legendreEc_lt_of_sq_lt (k := 0) (l := r) (by simpa using sq_pos_of_pos hr.1)
  rw [legendreEc_zero] at h1
  exact h1.trans (legendreK_gt_pi_div_two hr)

lemma one_sub_sq_mul_artanh_lt_self {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) * Real.artanh r < r := by
  have h1 : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs := hasSum_artanh_div h1 hr.1.ne'
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r) hr2
  have hlt : Real.artanh r / r < (1 - r ^ 2)⁻¹ := by
    rw [← hs.tsum_eq, ← hg.tsum_eq]
    have hle_term : (fun n : ℕ ↦ r ^ (2 * n) / (2 * (n : ℝ) + 1)) ≤ fun n : ℕ ↦ (r ^ 2) ^ n := by
      intro n
      dsimp only
      rw [← pow_mul]
      exact div_le_self (pow_nonneg hr.1.le (2 * n)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine hs.summable.tsum_lt_tsum hle_term (i := 1) ?_ hg.summable
    simp only [Nat.cast_one, mul_one, pow_one]
    nlinarith [sq_pos_of_pos hr.1]
  have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ hr.1).mp hlt) h1r
  rwa [← mul_assoc, mul_inv_cancel₀ h1r.ne', one_mul] at hmul

lemma self_lt_one_add_sq_mul_artanh {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    r < (1 + r ^ 2) * Real.artanh r := by
  have h1 := (one_lt_div hr.1).mp (artanh_div_gt_one hr)
  nlinarith [sq_pos_of_pos hr.1, Real.artanh_pos hr]

/-! ### Interval Range and Endpoint Monotone l'Hôpital Helpers -/

theorem image_Ioo_of_strictMonoOn_of_tendsto {h : ℝ → ℝ} {a b L₀ L₁ : ℝ} (hab : a < b)
    (hmono : StrictMonoOn h (Ioo a b)) (hcont : ContinuousOn h (Ioo a b))
    (hL₀ : Tendsto h (𝓝[>] a) (𝓝 L₀)) (hL₁ : Tendsto h (𝓝[<] b) (𝓝 L₁)) :
    h '' Ioo a b = Ioo L₀ L₁ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx₀ : a < (a + x) / 2 := by linarith [hx.1]
    have hx₁ : (x + b) / 2 < b := by linarith [hx.2]
    have hlow : L₀ ≤ h ((a + x) / 2) :=
      le_of_tendsto hL₀ (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx₀) fun t ht ↦
        (hmono ⟨ht.1, ht.2.trans (by linarith [hx.2])⟩ ⟨hx₀, by linarith [hx.2]⟩ ht.2).le)
    have hhigh : h ((x + b) / 2) ≤ L₁ :=
      ge_of_tendsto hL₁ (Filter.eventually_of_mem (Ioo_mem_nhdsLT hx₁) fun t ht ↦
        (hmono ⟨by linarith [hx.1], hx₁⟩ ⟨(by linarith [hx.1] : a < (x + b) / 2).trans ht.1, ht.2⟩
          ht.1).le)
    exact ⟨hlow.trans_lt (hmono ⟨hx₀, by linarith [hx.2]⟩ hx (by linarith [hx.1])),
      (hmono hx ⟨by linarith [hx.1], hx₁⟩ (by linarith [hx.2])).trans_le hhigh⟩
  · rintro ⟨hy₀, hy₁⟩
    obtain ⟨u, hu_lt, hu_mem⟩ :=
      ((hL₀.eventually (Iio_mem_nhds hy₀)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨v, hv_gt, hv_mem⟩ :=
      ((hL₁.eventually (Ioi_mem_nhds hy₁)).and (Ioo_mem_nhdsLT hu_mem.2)).exists
    have huv : u ≤ v := hv_mem.1.le
    have hsub : Icc u v ⊆ Ioo a b := fun t ht ↦ ⟨hu_mem.1.trans_le ht.1, ht.2.trans_lt hv_mem.2⟩
    obtain ⟨x, hx_cc, rfl⟩ := intermediate_value_Icc huv (hcont.mono hsub) ⟨hu_lt.le, hv_gt.le⟩
    exact ⟨x, hsub hx_cc, rfl⟩

theorem image_Ioo_of_strictMonoOn_of_tendsto_atTop {h : ℝ → ℝ} {a b L₀ : ℝ} (hab : a < b)
    (hmono : StrictMonoOn h (Ioo a b)) (hcont : ContinuousOn h (Ioo a b))
    (hL₀ : Tendsto h (𝓝[>] a) (𝓝 L₀)) (hL₁ : Tendsto h (𝓝[<] b) atTop) :
    h '' Ioo a b = Set.Ioi L₀ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx₀ : a < (a + x) / 2 := by linarith [hx.1]
    have hlow : L₀ ≤ h ((a + x) / 2) :=
      le_of_tendsto hL₀ (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx₀) fun t ht ↦
        (hmono ⟨ht.1, ht.2.trans (by linarith [hx.2])⟩ ⟨hx₀, by linarith [hx.2]⟩ ht.2).le)
    exact hlow.trans_lt (hmono ⟨hx₀, by linarith [hx.2]⟩ hx (by linarith [hx.1]))
  · intro hy₀
    obtain ⟨u, hu_lt, hu_mem⟩ :=
      ((hL₀.eventually (Iio_mem_nhds hy₀)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨v, hv_gt, hv_mem⟩ :=
      ((hL₁.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsLT hu_mem.2)).exists
    have huv : u ≤ v := hv_mem.1.le
    have hsub : Icc u v ⊆ Set.Ioo a b := fun t ht ↦ ⟨hu_mem.1.trans_le ht.1, ht.2.trans_lt hv_mem.2⟩
    obtain ⟨x, hx_cc, rfl⟩ := intermediate_value_Icc huv (hcont.mono hsub) ⟨hu_lt.le, hv_gt.le⟩
    exact ⟨x, hsub hx_cc, rfl⟩

theorem image_Ioo_of_strictAntiOn_of_tendsto {h : ℝ → ℝ} {a b L₀ L₁ : ℝ} (hab : a < b)
    (hanti : StrictAntiOn h (Ioo a b)) (hcont : ContinuousOn h (Ioo a b))
    (hL₁ : Tendsto h (𝓝[>] a) (𝓝 L₁)) (hL₀ : Tendsto h (𝓝[<] b) (𝓝 L₀)) :
    h '' Ioo a b = Ioo L₀ L₁ := by
  have himg := image_Ioo_of_strictMonoOn_of_tendsto hab hanti.neg hcont.neg hL₁.neg hL₀.neg
  ext y
  simp only [mem_image, Set.mem_Ioo] at himg ⊢
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : -h x ∈ Ioo (-L₁) (-L₀) := himg ▸ ⟨x, hx, rfl⟩
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · rintro ⟨hy₀, hy₁⟩
    obtain ⟨x, hx, hnx⟩ := (himg ▸ (show -y ∈ Ioo (-L₁) (-L₀) by constructor <;> linarith))
    exact ⟨x, hx, by linarith⟩

theorem image_Ioo_of_strictAntiOn_of_tendsto_atTop {h : ℝ → ℝ} {a b L₀ : ℝ} (hab : a < b)
    (hanti : StrictAntiOn h (Ioo a b)) (hcont : ContinuousOn h (Ioo a b))
    (hL₁ : Tendsto h (𝓝[>] a) atTop) (hL₀ : Tendsto h (𝓝[<] b) (𝓝 L₀)) :
    h '' Ioo a b = Set.Ioi L₀ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx₁ : (x + b) / 2 < b := by linarith [hx.2]
    have hlow : L₀ ≤ h ((x + b) / 2) :=
      le_of_tendsto hL₀ (Filter.eventually_of_mem (Ioo_mem_nhdsLT hx₁) fun t ht ↦
        (hanti ⟨by linarith [hx.1], hx₁⟩
          ⟨(by linarith [hx.1] : a < (x + b) / 2).trans ht.1, ht.2⟩ ht.1).le)
    exact hlow.trans_lt (hanti hx ⟨by linarith [hx.1], hx₁⟩ (by linarith [hx.2]))
  · intro hy₀
    obtain ⟨u, hu_gt, hu_mem⟩ :=
      ((hL₁.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨v, hv_lt, hv_mem⟩ :=
      ((hL₀.eventually (Iio_mem_nhds hy₀)).and (Ioo_mem_nhdsLT hu_mem.2)).exists
    have huv : u ≤ v := hv_mem.1.le
    have hsub : Icc u v ⊆ Set.Ioo a b := fun t ht ↦ ⟨hu_mem.1.trans_le ht.1, ht.2.trans_lt hv_mem.2⟩
    obtain ⟨x, hx_cc, rfl⟩ := intermediate_value_Icc' huv (hcont.mono hsub) ⟨hv_lt.le, hu_gt.le⟩
    exact ⟨x, hsub hx_cc, rfl⟩

/-- Left-endpoint monotone l'Hôpital rule on `(0, 1)` when `f(0⁺) = g(0⁺) = 0`. -/
theorem strictMonoOn_div_of_tendsto_zero_left {f g : ℝ → ℝ}
    (hfd : DifferentiableOn ℝ f (Ioo 0 1)) (hgd : DifferentiableOn ℝ g (Ioo 0 1))
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Ioo 0 1)) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioo 0 1) := by
  intro x hx y hy hxy
  let b : ℝ := (y + 1) / 2
  have hyb : y < b := by dsimp only [b]; linarith [hy.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hy.2]
  let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else f t
  let g₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else g t
  have hsub : Set.Ioo 0 b ⊆ Set.Ioo 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hb1⟩
  have hfc : ContinuousOn f₀ (Icc 0 b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, show f₀ 0 = 0 by simp [f₀], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf0 ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa [f₀] using hε
      · simpa [f₀, hu0.ne'] using hlim hu0 hdist
    · have ht1 : t ∈ Set.Ioo 0 1 := ⟨ht0, ht.2.trans_lt hb1⟩
      have hcont : ContinuousAt f₀ t :=
        (hfd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht1)).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun u (hu : u ∈ Set.Ioi 0) ↦ by
            simp [f₀, hu.ne'])
      exact hcont.continuousWithinAt
  have hgc : ContinuousOn g₀ (Icc 0 b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [ContinuousWithinAt, show g₀ 0 = 0 by simp [g₀], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg0 ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa [g₀] using hε
      · simpa [g₀, hu0.ne'] using hlim hu0 hdist
    · have ht1 : t ∈ Set.Ioo 0 1 := ⟨ht0, ht.2.trans_lt hb1⟩
      have hcont : ContinuousAt g₀ t :=
        (hgd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht1)).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun u (hu : u ∈ Set.Ioi 0) ↦ by
            simp [g₀, hu.ne'])
      exact hcont.continuousWithinAt
  have hfeq : ∀ t ∈ Set.Ioo 0 b, f₀ t = f t := fun t ht ↦ by simp [f₀, ht.1.ne']
  have hgeq : ∀ t ∈ Set.Ioo 0 b, g₀ t = g t := fun t ht ↦ by simp [g₀, ht.1.ne']
  have hfd0 : DifferentiableOn ℝ f₀ (Set.Ioo 0 b) :=
    (hfd.mono hsub).congr (fun t ht ↦ hfeq t ht)
  have hgd0 : DifferentiableOn ℝ g₀ (Set.Ioo 0 b) :=
    (hgd.mono hsub).congr (fun t ht ↦ hgeq t ht)
  have hderiv_f : ∀ t ∈ Set.Ioo 0 b, deriv f₀ t = deriv f t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hfeq u hu)
  have hderiv_g : ∀ t ∈ Set.Ioo 0 b, deriv g₀ t = deriv g t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hgeq u hu)
  have hres := PaperLib.Real.strictMonoOn_div_of_deriv_div hfc hgc hfd0 hgd0
    (fun t ht ↦ by rw [hderiv_g t ht]; exact hg' t (hsub ht))
    (by simp [f₀]) (by simp [g₀])
    (fun u hu v hv huv ↦ by
      dsimp only
      rw [hderiv_f u hu, hderiv_g u hu, hderiv_f v hv, hderiv_g v hv]
      exact hmono (hsub hu) (hsub hv) huv)
    ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  dsimp only at hres
  rwa [hfeq x ⟨hx.1, hxy.trans hyb⟩, hgeq x ⟨hx.1, hxy.trans hyb⟩,
    hfeq y ⟨hy.1, hyb⟩, hgeq y ⟨hy.1, hyb⟩] at hres

/-- Left-endpoint antitone l'Hôpital rule on `(0, 1)` when `f(0⁺) = g(0⁺) = 0`. -/
theorem strictAntiOn_div_of_tendsto_zero_left {f g : ℝ → ℝ}
    (hfd : DifferentiableOn ℝ f (Ioo 0 1)) (hgd : DifferentiableOn ℝ g (Ioo 0 1))
    (hg' : ∀ x ∈ Ioo (0 : ℝ) 1, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Ioo 0 1)) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioo 0 1) := by
  have hf0' : Tendsto (-f) (𝓝[>] 0) (𝓝 0) := by
    rw [Pi.neg_def]
    simpa using hf0.neg
  have hmono := strictMonoOn_div_of_tendsto_zero_left hfd.neg hgd hg' hf0' hg0
    (fun x hx y hy hxy ↦ by
      have hd1 : deriv (-f) x = -deriv f x := deriv.neg
      have hd2 : deriv (-f) y = -deriv f y := deriv.neg
      simp only [hd1, hd2, neg_div, neg_lt_neg_iff]
      exact hanti hx hy hxy)
  intro x hx y hy hxy
  have hlt := hmono hx hy hxy
  simp only [Pi.neg_apply, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-! ### Cited Literature Monotonicity Lemmas -/

/-- `[QVV1, Lemma 3(1)]`: $r \mapsto (1 - r^2)\mathrm{arth}\,r / r$ is strictly decreasing on
$(0, 1)$ with limits $1$ at $0^+$ and $0$ at $1^-$. -/
theorem strictAntiOn_one_sub_sq_mul_artanh_div :
    StrictAntiOn (fun r ↦ (1 - r ^ 2) * Real.artanh r / r) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact (((continuousAt_const.sub (continuousAt_id.pow 2)).mul
      (Real.continuousAt_artanh hr')).div continuousAt_id hr.1.ne').continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr0.1], hr0.2⟩
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr0.1, hr0.2]
    have h1r_deriv : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * Real.artanh t)
        (-2 * r * Real.artanh r + (1 - r ^ 2) * (1 - r ^ 2)⁻¹) r :=
      h1r_deriv.mul (Real.hasDerivAt_artanh hr')
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * Real.artanh t / t) _ r :=
      hd1.div (hasDerivAt_id r) hr0.1.ne'
    rw [hd.deriv, mul_inv_cancel₀ h1r]
    have hnum : (-2 * r * Real.artanh r + 1) * r - (1 - r ^ 2) * Real.artanh r * 1 =
        r - (1 + r ^ 2) * Real.artanh r := by ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (self_lt_one_add_sq_mul_artanh hr0))
      (sq_pos_of_pos hr0.1)

theorem tendsto_one_sub_sq_mul_artanh_div_nhdsGT_zero :
    Tendsto (fun r ↦ (1 - r ^ 2) * Real.artanh r / r) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦ 1 - r ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun r ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
  simpa only [mul_div_assoc, one_mul] using h1.mul h2

theorem tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one :
    Tendsto (fun r ↦ (1 - r ^ 2) * Real.artanh r / r) (𝓝[<] 1) (𝓝 0) := by
  have hmem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT (by norm_num)
  have hcont : Continuous (fun r : ℝ ↦ 4 * √2 * √(1 - r)) := by fun_prop
  have htop : Tendsto (fun r : ℝ ↦ 4 * √2 * √(1 - r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hcont.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
  refine tendsto_const_nhds.squeeze' htop ?_ ?_
  · filter_upwards [hmem] with r hr
    exact div_nonneg (mul_nonneg (by nlinarith [hr.1, hr.2])
      (Real.artanh_nonneg (by linarith [hr.1]))) (by linarith [hr.1])
  · filter_upwards [hmem] with r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have hs : 0 < √(1 - r) := Real.sqrt_pos.mpr h1r
    have hq_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) h1r
    have hsqrt_q : 0 < √((1 + r) / (1 - r)) := Real.sqrt_pos.mpr hq_pos
    have hart_le : Real.artanh r ≤ √2 / √(1 - r) := by
      have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr.2⟩
      have hlog_eq : Real.artanh r = Real.log (√((1 + r) / (1 - r))) := by
        rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hr'), Real.log_sqrt hq_pos.le]
        ring
      have hlog_sub : Real.log (√((1 + r) / (1 - r))) ≤ √((1 + r) / (1 - r)) :=
        (Real.log_le_sub_one_of_pos hsqrt_q).trans (by linarith)
      have hsq_le : √((1 + r) / (1 - r)) ≤ √2 / √(1 - r) := by
        rw [← Real.sqrt_div two_pos.le]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hr.2]) h1r.le)
      linarith
    have hfac_le : (1 - r ^ 2) / r ≤ 4 * √(1 - r) ^ 2 := by
      rw [Real.sq_sqrt h1r.le, div_le_iff₀ hr0]
      nlinarith [hr.1, hr.2]
    calc
      (1 - r ^ 2) * Real.artanh r / r
        = ((1 - r ^ 2) / r) * Real.artanh r := by ring
      _ ≤ (4 * √(1 - r) ^ 2) * (√2 / √(1 - r)) :=
          mul_le_mul hfac_le hart_le (Real.artanh_nonneg hr0.le) (by positivity)
      _ = 4 * √2 * √(1 - r) := by field_simp [hs.ne']

/-- `[AVV2, Theorem 3.10]` & `\eqref{lim}`: $h_1(r) = r\mathscr{K}(r)/\mathrm{arth}\,r$ is
strictly decreasing from $(0, 1)$ onto $(1, \pi/2)$. -/
theorem strictAntiOn_funH1 : StrictAntiOn funH1 (Ioo 0 1) := by
  have hmono_ratio : StrictMonoOn (fun x ↦ funF1 x / funF0 x) (Ioo 0 1) := by
    have ha : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 1)) * x ^ n) := by
      intro x hx
      have hs1 : Summable (fun n : ℕ ↦ x ^ n / (2 * (n : ℝ) + 1)) := (hasSum_funF1 hx).summable
      refine hs1.congr fun n ↦ ?_
      ring
    have hb : ∀ x : ℝ, |x| < 1 → Summable (fun n : ℕ ↦ seqA n * x ^ n) :=
      fun x hx ↦ (hasSum_funF0 hx).summable
    have hc : StrictMono (fun n : ℕ ↦ (1 / (2 * (n : ℝ) + 1)) / seqA n) := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have hpos1 : 0 < (2 * (n : ℝ) + 1) * seqA n := mul_pos (by positivity) (seqA_pos n)
      have hpos2 : 0 < (2 * ((n + 1 : ℕ) : ℝ) + 1) * seqA (n + 1) :=
        mul_pos (by positivity) (seqA_pos (n + 1))
      rw [div_div, div_div]
      refine (one_div_lt_one_div hpos1 hpos2).mpr ?_
      rw [seqA_succ]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hdiff : (2 * ((n : ℝ) + 1) + 1) *
            (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n) -
          (2 * (n : ℝ) + 1) * seqA n =
          -(2 * (n : ℝ) + 1) / (4 * ((n : ℝ) + 1) ^ 2) * seqA n := by
        field_simp [hn1]; ring
      have hlt0 : -(2 * (n : ℝ) + 1) / (4 * ((n : ℝ) + 1) ^ 2) * seqA n < 0 := by
        rw [neg_div, neg_mul]
        exact neg_lt_zero.mpr (mul_pos (by positivity) (seqA_pos n))
      linarith
    have hsm := PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ha hb seqA_pos hc
    refine hsm.congr fun x hx ↦ ?_
    have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have heq1 : (∑' n : ℕ, (1 / (2 * (n : ℝ) + 1)) * x ^ n) =
        ∑' n : ℕ, x ^ n / (2 * (n : ℝ) + 1) := tsum_congr fun n ↦ by ring
    have hf1 : (∑' n : ℕ, x ^ n / (2 * (n : ℝ) + 1)) = funF1 x := (hasSum_funF1 hx').tsum_eq
    have hf0 : (∑' n : ℕ, seqA n * x ^ n) = funF0 x := (hasSum_funF0 hx').tsum_eq
    dsimp only
    rw [heq1, hf1, hf0]
  intro r hr s hs hrs
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hrs2 : r ^ 2 < s ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  have hlt := hmono_ratio hr2 hs2 hrs2
  dsimp only at hlt
  rw [funF1_sq_eq_artanh_div hr' hr.1.ne', funF1_sq_eq_artanh_div hs' hs.1.ne'] at hlt
  have hKr : funF0 (r ^ 2) = 2 / Real.pi * legendreK r := by
    rw [legendreK_eq_pi_div_two_mul_funF0 hr2.2]; field_simp [Real.pi_ne_zero]
  have hKs : funF0 (s ^ 2) = 2 / Real.pi * legendreK s := by
    rw [legendreK_eq_pi_div_two_mul_funF0 hs2.2]; field_simp [Real.pi_ne_zero]
  rw [hKr, hKs] at hlt
  have hdenr : 0 < Real.artanh r := Real.artanh_pos hr
  have hdens : 0 < Real.artanh s := Real.artanh_pos hs
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  rw [div_div, div_div, div_lt_div_iff₀ (mul_pos hr.1 (mul_pos hpi (legendreK_pos hr2.2)))
    (mul_pos hs.1 (mul_pos hpi (legendreK_pos hs2.2)))] at hlt
  rw [funH1_def, funH1_def, div_lt_div_iff₀ hdens hdenr]
  have hmul_pi : (2 / Real.pi) * (s * legendreK s * Real.artanh r) <
      (2 / Real.pi) * (r * legendreK r * Real.artanh s) := by
    convert hlt using 1 <;> ring
  exact lt_of_mul_lt_mul_left hmul_pi hpi.le

theorem tendsto_funH1_nhdsGT_zero : Tendsto funH1 (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hu ↦ ne_of_gt hu
  have h1 : Tendsto (fun r ↦ r / Real.artanh r) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 hsub0)).inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have h2 : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    simpa [legendreK_zero] using
      hasDerivAt_legendreK_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using (h1.mul h2).congr fun r ↦ by rw [funH1_def]; ring

theorem tendsto_funH1_nhdsLT_one : Tendsto funH1 (𝓝[<] 1) (𝓝 1) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart : Tendsto Real.artanh (𝓝[<] 1) atTop := by
    have hcont1 : Continuous (fun r : ℝ ↦ 1 + r) := by fun_prop
    have hcont2 : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
      simpa [one_add_one_eq_two] using (hcont1.tendsto 1).mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (hcont2.tendsto 1).mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem hmem fun r hr ↦ Set.mem_Ioi.mpr (by linarith [hr.2])⟩
    have hden : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_lim
    have hinf : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hden
    refine ((Real.tendsto_log_atTop.comp hinf).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [hmem] with r hr
    exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm
  have h1 : Tendsto (fun r : ℝ ↦ r * Real.log (4 / √(1 - r ^ 2)) / Real.artanh r)
      (𝓝[<] 1) (𝓝 1) := by
    have hlog : Tendsto (fun r : ℝ ↦ Real.artanh r - Real.log (4 / √(1 - r ^ 2)))
        (𝓝[<] 1) (𝓝 (-Real.log 2)) := by
      have hcont_add : Continuous (fun r : ℝ ↦ 1 + r) := by fun_prop
      have hc : Tendsto (fun r : ℝ ↦ Real.log (1 + r) - Real.log 4) (𝓝[<] 1)
          (𝓝 (Real.log 2 - Real.log 4)) := by
        have h : ContinuousAt (fun r : ℝ ↦ Real.log (1 + r) - Real.log 4) 1 :=
          ((hcont_add.continuousAt.log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).sub
            continuousAt_const)
        simpa [one_add_one_eq_two] using h.tendsto.mono_left nhdsWithin_le_nhds
      have heq : Real.log 2 - Real.log 4 = -Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
      rw [heq] at hc
      refine hc.congr' ?_
      filter_upwards [hmem] with r hr
      have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
      rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        Real.log_div (by linarith [hr.1]) (by linarith [hr.2]),
        Real.log_div (by norm_num) hs.ne', Real.log_sqrt (by nlinarith [hr.1, hr.2]),
        show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
        Real.log_mul (by linarith [hr.2]) (by linarith [hr.1])]
      ring
    have hdiv0 : Tendsto (fun r : ℝ ↦ (Real.artanh r - Real.log (4 / √(1 - r ^ 2))) / Real.artanh r)
        (𝓝[<] 1) (𝓝 0) :=
      hlog.div_atTop hart
    have h1r : Tendsto (fun r : ℝ ↦ (1 - r) * Real.log (4 / √(1 - r ^ 2)) / Real.artanh r)
        (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbound : Tendsto (fun r : ℝ ↦ (1 - r) * 3) (𝓝[<] 1) (𝓝 0) := by
        have hsub_cont : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
        have h : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
          (hsub_cont.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
        simpa using h.mul_const (3 : ℝ)
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have h1r_pos : 0 < 1 - r := by linarith [hr.2]
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
      have hs_pos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r2_pos
      have hart_pos : 0 < Real.artanh r := Real.artanh_pos ⟨hr0, hr.2⟩
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hlog_inv_ge : Real.log 4 ≤ Real.log (1 / (1 - r)) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ h1r_pos]; linarith [hr.1])
      have hart_ge : 1 / 2 * Real.log (1 / (1 - r)) ≤ Real.artanh r := by
        rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
        gcongr; linarith
      have hlog_inv : Real.log (1 / (1 - r)) = -Real.log (1 - r) := by
        rw [one_div, Real.log_inv]
      have hlog_le : Real.log (4 / √(1 - r ^ 2)) ≤
          Real.log 4 + 1 / 2 * Real.log (1 / (1 - r)) := by
        rw [Real.log_div (by norm_num) hs_pos.ne', Real.log_sqrt h1r2_pos.le,
          show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
          Real.log_mul h1r_pos.ne' (by linarith)]
        have h1pr : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
        linarith
      have hlog_pos : 0 ≤ Real.log (4 / √(1 - r ^ 2)) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hs_pos, Real.sqrt_le_iff]
        refine ⟨by norm_num, by nlinarith⟩
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_div_assoc]
      have hq_le : Real.log (4 / √(1 - r ^ 2)) / Real.artanh r ≤ 3 := by
        have h1 : Real.log (4 / √(1 - r ^ 2)) / Real.artanh r ≤
            (Real.log 4 + 1 / 2 * Real.log (1 / (1 - r))) / (1 / 2 * Real.log (1 / (1 - r))) :=
          div_le_div₀ (by linarith) hlog_le (by linarith) hart_ge
        have h2 : (Real.log 4 + 1 / 2 * Real.log (1 / (1 - r))) /
            (1 / 2 * Real.log (1 / (1 - r))) ≤ 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hq_le h1r_pos.le
    have hsum : Tendsto (fun r : ℝ ↦
        (Real.artanh r - (Real.artanh r - Real.log (4 / √(1 - r ^ 2))) -
          (1 - r) * Real.log (4 / √(1 - r ^ 2))) / Real.artanh r) (𝓝[<] 1) (𝓝 1) := by
      have hone : Tendsto (fun r : ℝ ↦ Real.artanh r / Real.artanh r) (𝓝[<] 1) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem] with r hr
        rw [div_self (Real.artanh_pos hr).ne']
      simpa only [sub_div, sub_zero] using (hone.sub hdiv0).sub h1r
    refine hsum.congr' ?_
    filter_upwards [hmem] with _ _
    ring
  have h2 : Tendsto (fun r : ℝ ↦ r * (legendreK r - Real.log (4 / √(1 - r ^ 2))) / Real.artanh r)
      (𝓝[<] 1) (𝓝 0) := by
    have hK := tendsto_legendreK_sub_log_nhdsLT_one
    have hdiv : Tendsto (fun r : ℝ ↦ r / Real.artanh r) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h1 : Tendsto (fun r : ℝ ↦ 1 / Real.artanh r) (𝓝[<] 1) (𝓝 0) :=
        hart.const_div_atTop 1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hmem] with r hr
      rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.1.le (Real.artanh_pos hr).le)]
      exact div_le_div_of_nonneg_right hr.2.le (Real.artanh_pos hr).le
    simpa only [zero_mul] using (hK.mul hdiv).congr fun r ↦ by ring
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hmem] with r _
  rw [funH1_def]; ring

theorem image_funH1_Ioo : funH1 '' Ioo 0 1 = Ioo 1 (Real.pi / 2) := by
  refine image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funH1 ?_
    tendsto_funH1_nhdsGT_zero tendsto_funH1_nhdsLT_one
  intro r hr
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact ((continuousAt_id.mul (continuousOn_legendreK.continuousAt
    (isOpen_lt (by fun_prop) continuous_const |>.mem_nhds hr1))).div
    (Real.continuousAt_artanh hr') (Real.artanh_pos hr).ne').continuousWithinAt

/-- `[AQVV, Lemma 5.2(3)]`: $r \mapsto (\mathscr{K}(r) - \mathscr{E}(r)) / (r^2 \mathscr{K}(r))$
is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_legendreK_sub_legendreEc_div_sq_mul_legendreK :
    StrictMonoOn (fun r ↦ (legendreK r - legendreEc r) / (r ^ 2 * legendreK r)) (Ioo 0 1) := by
  have hseries : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * r ^ (2 * n))
        ((2 / Real.pi) * ((legendreK r - legendreEc r) / r ^ 2)) := by
    intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hdiff := (hasSum_two_div_pi_mul_legendreK hr1).sub (hasSum_two_div_pi_mul_legendreEc hr1)
    have hshift := (hasSum_nat_add_iff' 1).mpr hdiff
    rw [Finset.sum_range_one] at hshift
    simp only [Nat.cast_zero, seqA_zero] at hshift
    norm_num at hshift
    have hdiv := hshift.div_const (r ^ 2)
    have heq_rhs : (2 / Real.pi) * ((legendreK r - legendreEc r) / r ^ 2) =
        (2 / Real.pi * legendreK r - 2 / Real.pi * legendreEc r) / r ^ 2 := by ring
    rw [heq_rhs]
    refine hdiv.congr_fun fun n ↦ ?_
    have h2n1 : 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 := by ring
    rw [h2n1, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    field_simp [hr.1.ne']; ring
  have hmono_x : StrictMonoOn
      (fun x ↦ (∑' n : ℕ, (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * x ^ n) /
        (∑' n : ℕ, seqA n * x ^ n)) (Ioo 0 1) := by
    refine PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ?_ ?_ seqA_pos ?_
    · intro x hx
      have hdom : Summable (fun n : ℕ ↦ 2 * (seqA n * |x| ^ n)) :=
        ((hasSum_funF0 (by simpa using hx)).summable).mul_left 2
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by have := seqA_pos (n + 1); positivity)]
      have hle : 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1) ≤ 2 * seqA n := by
        rw [seqA_succ]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        have hdiff : 2 * seqA n -
            2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) *
              (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n) =
            (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * seqA n := by
          field_simp [hn1, h2n1]; ring
        have hpos : 0 ≤ (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * seqA n :=
          mul_nonneg (by positivity) (seqA_pos n).le
        linarith
      exact (mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) n)).trans_eq (by ring)
    · intro x hx
      exact (hasSum_funF0 hx).summable
    · refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have hrat : ∀ m : ℕ, (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) * seqA (m + 1)) / seqA m =
          (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by
        intro m
        rw [seqA_succ]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have hAm : seqA m ≠ 0 := (seqA_pos m).ne'
        field_simp [hm1, h2m1, hAm]
      rw [hrat n, hrat (n + 1), div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
  intro r hr s hs hrs
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hrs2 : r ^ 2 < s ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  have hlt := hmono_x hr2 hs2 hrs2
  dsimp only at hlt
  have heq_quot : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ 2 < 1 →
      (∑' n : ℕ, (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * (t ^ 2) ^ n) /
        (∑' n : ℕ, seqA n * (t ^ 2) ^ n) =
      (legendreK t - legendreEc t) / (t ^ 2 * legendreK t) := by
    intro t ht ht1
    have hnum := (hseries t ht).tsum_eq
    have hden := (hasSum_two_div_pi_mul_legendreK ht1).tsum_eq
    simp only [pow_mul] at hnum hden
    rw [hnum, hden]
    have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht.1).ne'
    have hK : legendreK t ≠ 0 := (legendreK_pos ht1).ne'
    field_simp [ht2, hK, Real.pi_ne_zero]
  rw [heq_quot r hr hr2.2, heq_quot s hs hs2.2] at hlt
  exact hlt

/-- `[AQVV, Lemma 5.2(3)]`: $r \mapsto (\mathscr{K}(r) - \mathscr{E}(r)) / r^2$ is strictly
increasing on $(0, 1)$. -/
theorem strictMonoOn_legendreK_sub_legendreEc_div_sq :
    StrictMonoOn (fun r ↦ (legendreK r - legendreEc r) / r ^ 2) (Ioo 0 1) := by
  intro r hr s hs hrs
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs1 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  have h1 := strictMonoOn_legendreK_sub_legendreEc_div_sq_mul_legendreK hr hs hrs
  have h2 := strictMonoOn_legendreK ⟨hr.1.le, hr.2⟩ ⟨hs.1.le, hs.2⟩ hrs
  have hKpos : 0 < legendreK r := legendreK_pos hr1
  have hdiff_pos : 0 < legendreK r - legendreEc r := sub_pos.mpr (legendreEc_lt_legendreK hr)
  have hq_pos : 0 < (legendreK r - legendreEc r) / (r ^ 2 * legendreK r) :=
    div_pos hdiff_pos (mul_pos (sq_pos_of_pos hr.1) hKpos)
  have hmul := mul_lt_mul'' h1 h2 hq_pos.le hKpos.le
  dsimp only at hmul ⊢
  rw [div_mul_eq_div_div, div_mul_eq_div_div, div_mul_cancel₀ _ hKpos.ne',
    div_mul_cancel₀ _ (legendreK_pos hs1).ne'] at hmul
  exact hmul

/-- `[AVVb, Theorem 3.21(6)]`: $r \mapsto \mathscr{E}(r) / \sqrt{1 - r^2}$ is strictly increasing
on $(0, 1)$. -/
theorem strictMonoOn_legendreEc_div_sqrt :
    StrictMonoOn (fun r ↦ legendreEc r / √(1 - r ^ 2)) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_
  · intro r hr
    have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
    exact (continuous_legendreEc.continuousAt.div
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt) hs.ne').continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr1 : r ^ 2 < 1 := by nlinarith [hr0.1, hr0.2]
    have h1r : 0 < 1 - r ^ 2 := by linarith
    have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
    have hd_sq : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-2 * r / (2 * √(1 - r ^ 2))) r :=
      ((Real.hasDerivAt_sqrt h1r.ne').comp r h1sub).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ legendreEc t / √(1 - t ^ 2)) _ r :=
      (hasDerivAt_legendreEc hr1).div hd_sq hs.ne'
    rw [hd.deriv]
    have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    have hnum : (legendreEc r - legendreK r) / r * √(1 - r ^ 2) -
        legendreEc r * (-2 * r / (2 * √(1 - r ^ 2))) =
        (legendreEc r - (1 - r ^ 2) * legendreK r) / (r * √(1 - r ^ 2)) := by
      field_simp [hr0.1.ne', hs.ne']; rw [hsq]; ring
    rw [hnum]
    exact div_pos (div_pos (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc hr0))
      (mul_pos hr0.1 hs)) (sq_pos_of_pos hs)

/-- `[AVVb, Theorem 3.21(6)]`: $r \mapsto \sqrt{1 - r^2}\mathscr{K}(r)$ is strictly decreasing
on $(0, 1)$. -/
theorem strictAntiOn_sqrt_mul_legendreK :
    StrictAntiOn (fun r ↦ √(1 - r ^ 2) * legendreK r) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_
  · intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    exact (((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt).mul
      (continuousOn_legendreK.continuousAt
        (isOpen_lt (by fun_prop) continuous_const |>.mem_nhds hr1))).continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr1 : r ^ 2 < 1 := by nlinarith [hr0.1, hr0.2]
    have h1r : 0 < 1 - r ^ 2 := by linarith
    have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
    have hd_sq : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-2 * r / (2 * √(1 - r ^ 2))) r :=
      ((Real.hasDerivAt_sqrt h1r.ne').comp r h1sub).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2) * legendreK t) _ r :=
      hd_sq.mul (hasDerivAt_legendreK hr1)
    rw [hd.deriv]
    have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    have heq : -2 * r / (2 * √(1 - r ^ 2)) * legendreK r +
        √(1 - r ^ 2) * ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))) =
        (legendreEc r - legendreK r) / (r * √(1 - r ^ 2)) := by
      field_simp [hr0.1.ne', h1r.ne', hs.ne']; rw [hsq]; ring
    rw [heq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (legendreEc_lt_legendreK hr0)) (mul_pos hr0.1 hs)

/-- `[AVVb, Theorem 3.21(8)]`: $r \mapsto (\mathscr{K}(r) - \mathscr{E}(r)) /
(\mathscr{E}(r) - (1-r^2)\mathscr{K}(r))$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_legendreK_sub_legendreEc_div :
    StrictMonoOn (fun r ↦ (legendreK r - legendreEc r) /
      (legendreEc r - (1 - r ^ 2) * legendreK r)) (Ioo 0 1) := by
  have hnum_ser : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * r ^ (2 * n))
        ((2 / Real.pi) * ((legendreK r - legendreEc r) / r ^ 2)) := by
    intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hdiff := (hasSum_two_div_pi_mul_legendreK hr1).sub (hasSum_two_div_pi_mul_legendreEc hr1)
    have hshift := (hasSum_nat_add_iff' 1).mpr hdiff
    rw [Finset.sum_range_one] at hshift
    simp only [Nat.cast_zero, seqA_zero] at hshift
    norm_num at hshift
    have hdiv := hshift.div_const (r ^ 2)
    have heq_rhs : (2 / Real.pi) * ((legendreK r - legendreEc r) / r ^ 2) =
        (2 / Real.pi * legendreK r - 2 / Real.pi * legendreEc r) / r ^ 2 := by ring
    rw [heq_rhs]
    refine hdiv.congr_fun fun n ↦ ?_
    have h2n1 : 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 := by ring
    rw [h2n1, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    field_simp [hr.1.ne']; ring
  have hmono_x : StrictMonoOn
      (fun x ↦ (∑' n : ℕ, (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * x ^ n) /
        (∑' n : ℕ, (seqA n / (2 * ((n : ℝ) + 1))) * x ^ n)) (Ioo 0 1) := by
    refine PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ?_ ?_
      (fun n ↦ div_pos (seqA_pos n) (by linarith [Nat.cast_nonneg (α := ℝ) n])) ?_
    · intro x hx
      have hdom : Summable (fun n : ℕ ↦ 2 * (seqA n * |x| ^ n)) :=
        ((hasSum_funF0 (by simpa using hx)).summable).mul_left 2
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by have := seqA_pos (n + 1); positivity)]
      have hle : 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1) ≤ 2 * seqA n := by
        rw [seqA_succ]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        have hdiff : 2 * seqA n -
            2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) *
              (((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 * seqA n) =
            (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * seqA n := by
          field_simp [hn1, h2n1]; ring
        have hpos : 0 ≤ (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1)) * seqA n :=
          mul_nonneg (by positivity) (seqA_pos n).le
        linarith
      exact (mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg x) n)).trans_eq (by ring)
    · intro x hx
      have h := (hasSum_funG0 hx).div_const 2
      refine h.summable.congr fun n ↦ ?_
      field_simp
    · refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have hrat : ∀ m : ℕ,
          (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) * seqA (m + 1)) /
            (seqA m / (2 * ((m : ℝ) + 1))) = 2 * (m : ℝ) + 1 := by
        intro m
        rw [seqA_succ]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have hAm : seqA m ≠ 0 := (seqA_pos m).ne'
        field_simp [hm1, h2m1, hAm]
      rw [hrat n, hrat (n + 1)]
      push_cast; linarith
  intro r hr s hs hrs
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hlt := hmono_x hr2 hs2 (sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs))
  dsimp only at hlt
  have heq : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ 2 < 1 →
      (∑' n : ℕ, (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * seqA (n + 1)) * (t ^ 2) ^ n) /
        (∑' n : ℕ, (seqA n / (2 * ((n : ℝ) + 1))) * (t ^ 2) ^ n) =
      (legendreK t - legendreEc t) / (legendreEc t - (1 - t ^ 2) * legendreK t) := by
    intro t ht ht1
    have hnum := (hnum_ser t ht).tsum_eq
    have hden_raw := (hasSum_legendreEc_sub_sq_mul_legendreK_div_sq ht.1.ne' ht1).div_const
      (Real.pi / 2)
    have hden : ∑' n : ℕ, (seqA n / (2 * ((n : ℝ) + 1))) * t ^ (2 * n) =
        ((legendreEc t - (1 - t ^ 2) * legendreK t) / t ^ 2) / (Real.pi / 2) := by
      rw [← hden_raw.tsum_eq]
      congr 1; ext n; field_simp [Real.pi_ne_zero]; ring
    simp only [pow_mul] at hnum hden
    rw [hnum, hden]
    have hden_ne : legendreEc t - (1 - t ^ 2) * legendreK t ≠ 0 :=
      (sub_pos.mpr (one_sub_sq_mul_legendreK_lt_legendreEc ht)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [ht.1.ne', hden_ne, hpi]
  rw [heq r hr hr2.2, heq s hs hs2.2] at hlt
  exact hlt

/-- `[QVu3, Lemma 2.15(1)]`: $H_7(x) = (1 - x)F_0(x)$ is strictly decreasing from $(0, 1)$ onto
$(0, 1)$. -/
theorem strictAntiOn_funH7 : StrictAntiOn (fun x ↦ (1 - x) * funF0 x) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun x hx0 ↦ ?_
  · intro x hx
    have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    exact ((continuous_const.sub continuous_id).continuousAt.mul
      ((hasDerivAt_funF0 hx').continuousAt)).continuousWithinAt
  · rw [interior_Ioo] at hx0
    have hx' : |x| < 1 := by rw [abs_of_pos hx0.1]; exact hx0.2
    have h1x : 1 - x ≠ 0 := by linarith [hx0.2]
    have h1x_deriv : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) * funF0 t) _ x :=
      h1x_deriv.mul (hasDerivAt_funF0 hx')
    rw [hd.deriv]
    have heq : -1 * funF0 x + (1 - x) * (funG0 x / (4 * (1 - x))) =
        funG0 x / 4 - funF0 x := by field_simp [h1x]; ring
    rw [heq]
    have hF0_ge : 1 ≤ funF0 x := by
      rw [← (hasSum_funF0 hx').tsum_eq]
      have h := (hasSum_funF0 hx').summable.sum_le_tsum (Finset.range 1)
        (fun n _ ↦ mul_nonneg (seqA_pos n).le (pow_nonneg hx0.1.le n))
      simpa [seqA_zero] using h
    have hGF : funG0 x < funF0 x := by
      rw [← (hasSum_funG0 hx').tsum_eq, ← (hasSum_funF0 hx').tsum_eq]
      refine (hasSum_funG0 hx').summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_
        (hasSum_funF0 hx').summable
      · exact mul_le_mul_of_nonneg_right
          (div_le_self (seqA_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (pow_nonneg hx0.1.le n)
      · have hA1 : 0 < seqA 1 := seqA_pos 1
        have hx1 : 0 < x ^ 1 := pow_pos hx0.1 1
        simp only [Nat.cast_one, pow_one]
        nlinarith
    linarith

/-- `[QVu3, Lemma 2.15(1)]`: $H_5(x) = (1 - x)^{1/4} F_0(x)$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funH5 : StrictAntiOn (fun x ↦ (1 - x) ^ (1 / 4 : ℝ) * funF0 x) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun x hx0 ↦ ?_
  · intro x hx
    have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    exact (((continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inl (sub_ne_zero.mpr hx.2.ne'))).mul
      ((hasDerivAt_funF0 hx').continuousAt)).continuousWithinAt
  · rw [interior_Ioo] at hx0
    have hx' : |x| < 1 := by rw [abs_of_pos hx0.1]; exact hx0.2
    have h1x : 0 < 1 - x := by linarith [hx0.2]
    have h1x_deriv : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 4 : ℝ))
        (1 / 4 * (1 - x) ^ (1 / 4 - 1 : ℝ) * (-1)) x :=
      (h1x_deriv.rpow_const (Or.inl h1x.ne')).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 4 : ℝ) * funF0 t) _ x :=
      hd_pow.mul (hasDerivAt_funF0 hx')
    rw [hd.deriv]
    have hrpow : (1 - x) ^ (1 / 4 : ℝ) = (1 - x) * (1 - x) ^ (1 / 4 - 1 : ℝ) := by
      rw [← Real.rpow_one_add' h1x.le (by norm_num)]
      norm_num
    have heq : 1 / 4 * (1 - x) ^ (1 / 4 - 1 : ℝ) * (-1) * funF0 x +
        (1 - x) ^ (1 / 4 : ℝ) * (funG0 x / (4 * (1 - x))) =
        1 / 4 * (1 - x) ^ (1 / 4 - 1 : ℝ) * (funG0 x - funF0 x) := by
      rw [hrpow]; field_simp [h1x.ne']; ring
    rw [heq]
    have hGF : funG0 x < funF0 x := by
      rw [← (hasSum_funG0 hx').tsum_eq, ← (hasSum_funF0 hx').tsum_eq]
      refine (hasSum_funG0 hx').summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_
        (hasSum_funF0 hx').summable
      · exact mul_le_mul_of_nonneg_right
          (div_le_self (seqA_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (pow_nonneg hx0.1.le n)
      · have hA1 : 0 < seqA 1 := seqA_pos 1
        have hx1 : 0 < x ^ 1 := pow_pos hx0.1 1
        simp only [Nat.cast_one, pow_one]
        nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1x _))
      (sub_neg.mpr hGF)

/-- `[QVu3, Lemma 2.15(1)]`: $H_6(x) = (1 - x)^{1/3} F_1(x)$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funH6 : StrictAntiOn (fun x ↦ (1 - x) ^ (1 / 3 : ℝ) * funF1 x) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ fun x hx0 ↦ ?_
  · intro x hx
    have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    exact (((continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inl (sub_ne_zero.mpr hx.2.ne'))).mul
      ((hasDerivAt_funF1 hx').continuousAt)).continuousWithinAt
  · rw [interior_Ioo] at hx0
    have hx' : |x| < 1 := by rw [abs_of_pos hx0.1]; exact hx0.2
    have h1x : 0 < 1 - x := by linarith [hx0.2]
    have h1x_deriv : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 3 : ℝ))
        (1 / 3 * (1 - x) ^ (1 / 3 - 1 : ℝ) * (-1)) x :=
      (h1x_deriv.rpow_const (Or.inl h1x.ne')).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 3 : ℝ) * funF1 t) _ x :=
      hd_pow.mul (hasDerivAt_funF1 hx')
    rw [hd.deriv]
    have hrpow : (1 - x) ^ (1 / 3 : ℝ) = (1 - x) * (1 - x) ^ (1 / 3 - 1 : ℝ) := by
      rw [← Real.rpow_one_add' h1x.le (by norm_num)]
      norm_num
    have heq : 1 / 3 * (1 - x) ^ (1 / 3 - 1 : ℝ) * (-1) * funF1 x +
        (1 - x) ^ (1 / 3 : ℝ) * (funG1 x / (3 * (1 - x))) =
        1 / 3 * (1 - x) ^ (1 / 3 - 1 : ℝ) * (funG1 x - funF1 x) := by
      rw [hrpow]; field_simp [h1x.ne']; ring
    rw [heq]
    have hGF : funG1 x < funF1 x := by
      rw [← (hasSum_funG1 hx').tsum_eq, ← (hasSum_funF1 hx').tsum_eq]
      have hle_term : (fun n : ℕ ↦ 3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * x ^ n) ≤
          fun n : ℕ ↦ x ^ n / (2 * (n : ℝ) + 1) := by
        intro n
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : 3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) ≤ 1 / (2 * (n : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc
          3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) * x ^ n
            ≤ 1 / (2 * (n : ℝ) + 1) * x ^ n :=
              mul_le_mul_of_nonneg_right hle (pow_nonneg hx0.1.le n)
          _ = x ^ n / (2 * (n : ℝ) + 1) := one_div_mul_eq_div _ _
      refine (hasSum_funG1 hx').summable.tsum_lt_tsum hle_term (i := 1) ?_
        (hasSum_funF1 hx').summable
      simp only [Nat.cast_one, pow_one]; linarith [hx0.1]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1x _))
      (sub_neg.mpr hGF)

end Papers.arxiv_2103_04072
