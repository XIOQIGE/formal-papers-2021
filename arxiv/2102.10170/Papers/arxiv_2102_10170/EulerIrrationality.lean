module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Integral
   Recurrences from A to Z", arXiv:2102.10170 (v1), https://arxiv.org/abs/2102.10170. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Irrationality of Euler's Constant via Almkvist–Zeilberger

This module formalizes Section 5 ("Irrationality and Euler's Constant") of Robert
Dougherty-Bliss, *Integral Recurrences from A to Z* (`arXiv:2102.10170v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `eulerIntegrand`, `eulerIntegral`, `eulerCertPoly`, and `hasDerivAt_eulerCert`: the
  Almkvist–Zeilberger differential certificate for `I(n) = ∫ x in 0..1, (x * (1 - x))^n * exp (-x)`.
- `eulerIntegral_az_recurrence` and `eulerIntegral_add_two`: Proposition 1 of Section 5, the
  second-order recurrence for `I(n)`.
- `eulerA`, `eulerB`, and `eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one`: the integer
  sequences satisfying `I(n) = a_n + b_n * e⁻¹`, together with their initial values for `n = 0..4`.
- `eulerIntegral_pos`, `eulerIntegral_le`, `abs_eulerA_add_eulerB_mul_exp_neg_one_le`,
  `four_pow_mul_factorial_sq_le_abs_eulerB_succ`, `abs_eulerB_ge_four_pow_of_ne_one`, and
  `tendsto_neg_eulerA_div_eulerB`: strict positivity, exponential decay, sign alternation, growth
  of `|b_n|`, and convergence `-a_n / b_n → e⁻¹`.
- `irrational_of_rational_approx`, `rational_approx_without_ne_counterexample`, and
  `irrational_of_linear_form_tendsto_zero`: Proposition 2 of Section 5 (repaired with the
  non-vanishing hypothesis `∀ n, α ≠ a_n / b_n`), a counterexample when that hypothesis is omitted,
  and the direct linear-form irrationality criterion.
- `irrational_exp_neg_one`, `irrational_exp_one`, `two_le_irrationalityExponent_exp_one`,
  `two_le_irrationalityExponent_exp_neg_one`, `exists_rational_approx_delta_one_exp_one`, and
  `exists_rational_approx_delta_one_exp_neg_one`: Proposition 3 of Section 5, irrationality of
  `e⁻¹` and `e`, irrationality exponent `≥ 2`, and `δ = 1` rational approximation witnesses.
- `not_one_div_four_pow_le_div_abs_eulerB` and `not_abs_eulerA_add_eulerB_exp_le_div_abs_eulerB`:
  counterexamples showing that the paper's `eulerB` sequence grows superexponentially, so neither
  `1 / 4^n ≤ C' / |b_n|` nor `|a_n + b_n e⁻¹| ≤ C' / |b_n|` holds for any constant `C'`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10170

open Filter Topology

/-! ### Almkvist–Zeilberger recurrence for `I(n)` -/

/-- The integrand `(x (1 - x))^n e^{-x}` of Section 5. -/
noncomputable def eulerIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  (x * (1 - x)) ^ n * Real.exp (-x)

/-- The integral sequence `I(n) = ∫_0^1 (x (1 - x))^n e^{-x} dx` of Section 5. -/
noncomputable def eulerIntegral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, eulerIntegrand n x

/-- The Almkvist–Zeilberger certificate polynomial from Equation (4) of Section 5. -/
def eulerCertPoly (n : ℕ) (x : ℝ) : ℝ :=
  -2 * (n : ℝ) * x ^ 3 - x ^ 4 + 3 * (n : ℝ) * x ^ 2 - 2 * x ^ 3 - (n : ℝ) * x + 5 * x ^ 2 - 2 * x

lemma eulerCertPoly_eq_mul (n : ℕ) (x : ℝ) :
    eulerCertPoly n x = x * (1 - x) * ((n : ℝ) * (2 * x - 1) + x ^ 2 + 3 * x - 2) := by
  unfold eulerCertPoly
  ring

@[simp]
lemma eulerCertPoly_zero_right (n : ℕ) : eulerCertPoly n 0 = 0 := by
  simp [eulerCertPoly]

@[simp]
lemma eulerCertPoly_one_right (n : ℕ) : eulerCertPoly n 1 = 0 := by
  rw [eulerCertPoly_eq_mul]
  ring

lemma continuous_eulerIntegrand (n : ℕ) : Continuous (eulerIntegrand n) := by
  unfold eulerIntegrand
  fun_prop

lemma eulerIntegrand_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ eulerIntegrand n x := by
  unfold eulerIntegrand
  exact mul_nonneg (pow_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) n) (Real.exp_pos _).le

/-- The Almkvist–Zeilberger differential identity (Equation (4) of Section 5). -/
theorem hasDerivAt_eulerCert (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => eulerCertPoly n t * eulerIntegrand n t)
      (eulerIntegrand (n + 2) x +
        2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * eulerIntegrand (n + 1) x -
        ((n : ℝ) + 1) * ((n : ℝ) + 2) * eulerIntegrand n x) x := by
  have hfun : (fun t : ℝ => eulerCertPoly n t * eulerIntegrand n t) =
      fun t : ℝ => ((n : ℝ) * (2 * t - 1) + t ^ 2 + 3 * t - 2) *
        (t * (1 - t)) ^ (n + 1) * Real.exp (-t) := by
    funext t
    rw [eulerCertPoly_eq_mul, eulerIntegrand]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * (2 * t - 1) + t ^ 2 + 3 * t - 2)
      ((n : ℝ) * (2 * 1 - 0) + 2 * x ^ 1 + 3 * 1 - 0) x := by
    have ha : HasDerivAt (fun t : ℝ => (n : ℝ) * (2 * t - 1)) ((n : ℝ) * (2 * 1 - 0)) x :=
      ((hasDerivAt_id x).const_mul 2 |>.sub (hasDerivAt_const x 1)).const_mul (n : ℝ)
    have hb : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := by
      simpa using hasDerivAt_pow 2 x
    have hc : HasDerivAt (fun t : ℝ => 3 * t) (3 * 1) x := (hasDerivAt_id x).const_mul 3
    exact ((ha.add hb).add hc).sub (hasDerivAt_const x 2)
  have h2 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
    have ht : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * (0 - 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    convert ht using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => (t * (1 - t)) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (x * (1 - x)) ^ n * (1 - 2 * x)) x := by
    have hpow := (hasDerivAt_pow (n + 1) (x * (1 - x))).comp x h2
    exact hpow
  have h4 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id x).neg.exp
  have h13 : HasDerivAt
      (fun t : ℝ => ((n : ℝ) * (2 * t - 1) + t ^ 2 + 3 * t - 2) * (t * (1 - t)) ^ (n + 1))
      (((n : ℝ) * (2 * 1 - 0) + 2 * x ^ 1 + 3 * 1 - 0) * (x * (1 - x)) ^ (n + 1) +
        ((n : ℝ) * (2 * x - 1) + x ^ 2 + 3 * x - 2) *
          (((n + 1 : ℕ) : ℝ) * (x * (1 - x)) ^ n * (1 - 2 * x))) x :=
    h1.mul h3
  have h134 := h13.mul h4
  convert h134 using 1
  simp only [eulerIntegrand, Nat.cast_add, Nat.cast_one]
  ring

/-- Proposition 1 of Section 5: second-order Almkvist–Zeilberger recurrence for `I(n)`. -/
theorem eulerIntegral_az_recurrence (n : ℕ) :
    eulerIntegral (n + 2) + 2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * eulerIntegral (n + 1) -
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * eulerIntegral n = 0 := by
  have hint : IntervalIntegrable
      (fun x : ℝ => eulerIntegrand (n + 2) x +
        2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * eulerIntegrand (n + 1) x -
        ((n : ℝ) + 1) * ((n : ℝ) + 2) * eulerIntegrand n x) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((continuous_eulerIntegrand (n + 2)).add
      (continuous_const.mul (continuous_eulerIntegrand (n + 1)))).sub
      (continuous_const.mul (continuous_eulerIntegrand n))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_eulerCert n x) hint
  have h0 : eulerCertPoly n 0 * eulerIntegrand n 0 = 0 := by simp
  have h1 : eulerCertPoly n 1 * eulerIntegrand n 1 = 0 := by simp
  rw [h1, h0, sub_self] at hftc
  have hi2 : IntervalIntegrable (eulerIntegrand (n + 2)) MeasureTheory.volume 0 1 :=
    (continuous_eulerIntegrand (n + 2)).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable
      (fun x => 2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * eulerIntegrand (n + 1) x)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_eulerIntegrand (n + 1))).intervalIntegrable 0 1
  have hi0 : IntervalIntegrable
      (fun x => ((n : ℝ) + 1) * ((n : ℝ) + 2) * eulerIntegrand n x)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_eulerIntegrand n)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hi2.add hi1) hi0,
    intervalIntegral.integral_add hi2 hi1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  exact hftc

/-- Explicit recurrence form for `I(n + 2)` in terms of `I(n + 1)` and `I(n)`. -/
theorem eulerIntegral_add_two (n : ℕ) :
    eulerIntegral (n + 2) =
      -2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * eulerIntegral (n + 1) +
        ((n : ℝ) + 1) * ((n : ℝ) + 2) * eulerIntegral n := by
  linarith [eulerIntegral_az_recurrence n]

/-! ### Base integrals and integer sequences `a_n`, `b_n` -/

/-- The base integral `I(0) = ∫_0^1 e^{-x} dx = 1 - e^{-1}`. -/
theorem eulerIntegral_zero : eulerIntegral 0 = 1 - Real.exp (-1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-t)) (eulerIntegrand 0 x) x := by
    intro x
    have h : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * (-1))) x :=
      (hasDerivAt_id x).neg.exp.neg
    convert h using 1
    simp [eulerIntegrand]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) ((continuous_eulerIntegrand 0).intervalIntegrable 0 1)
  rw [eulerIntegral, hftc]
  simp
  ring

/-- The integral `I(1) = ∫_0^1 x (1 - x) e^{-x} dx = -1 + 3 e^{-1}`. -/
theorem eulerIntegral_one : eulerIntegral 1 = -1 + 3 * Real.exp (-1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t ^ 2 + t + 1) * Real.exp (-t))
      (eulerIntegrand 1 x) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => t ^ 2 + t + 1) (2 * x ^ 1 + 1 + 0) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hsq.add (hasDerivAt_id x)).add (hasDerivAt_const x 1)
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    convert hp.mul he using 1
    simp [eulerIntegrand]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) ((continuous_eulerIntegrand 1).intervalIntegrable 0 1)
  rw [eulerIntegral, hftc]
  norm_num
  ring

/-- The integer sequence `a_n` in `I(n) = a_n + b_n e^{-1}`. -/
def eulerA : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 2) * eulerA (n + 1) +
      ((n : ℤ) + 1) * ((n : ℤ) + 2) * eulerA n

/-- The integer sequence `b_n` in `I(n) = a_n + b_n e^{-1}`. -/
def eulerB : ℕ → ℤ
  | 0 => -1
  | 1 => 3
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 2) * eulerB (n + 1) +
      ((n : ℤ) + 1) * ((n : ℤ) + 2) * eulerB n

@[simp] lemma eulerA_zero : eulerA 0 = 1 := rfl
@[simp] lemma eulerA_one : eulerA 1 = -1 := rfl
lemma eulerA_two : eulerA 2 = 14 := by decide
lemma eulerA_three : eulerA 3 = -426 := by decide
lemma eulerA_four : eulerA 4 = 24024 := by decide

@[simp] lemma eulerB_zero : eulerB 0 = -1 := rfl
@[simp] lemma eulerB_one : eulerB 1 = 3 := rfl
lemma eulerB_two : eulerB 2 = -38 := by decide
lemma eulerB_three : eulerB 3 = 1158 := by decide
lemma eulerB_four : eulerB 4 = -65304 := by decide

/-- For every `n`, the integral `I(n)` equals the integer linear form `a_n + b_n e^{-1}`. -/
theorem eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one (n : ℕ) :
    eulerIntegral n = (eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [eulerIntegral_zero]
      simp
      ring
    | 1 =>
      rw [eulerIntegral_one]
      simp
    | m + 2 =>
      rw [eulerIntegral_add_two, ih (m + 1) (by omega), ih m (by omega)]
      simp only [eulerA, eulerB, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
        Int.cast_natCast]
      ring

/-! ### Exponential decay, sign alternation, and convergence `-a_n / b_n → e⁻¹` -/

private lemma mul_one_sub_le_quarter {x : ℝ} : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

lemma eulerIntegrand_le_quarter_pow (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    eulerIntegrand n x ≤ (1 / 4 : ℝ) ^ n * Real.exp (-x) := by
  unfold eulerIntegrand
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hx0 (sub_nonneg.mpr hx1)) mul_one_sub_le_quarter n)
    (Real.exp_pos _).le

/-- Strict lower bound on `I(n)` obtained from the subinterval `[1/4, 3/4]`. -/
theorem eulerIntegral_ge_subinterval (n : ℕ) :
    (1 / (2 * Real.exp 1)) * (3 / 16 : ℝ) ^ n ≤ eulerIntegral n := by
  have hcont := continuous_eulerIntegrand n
  have h1 : IntervalIntegrable (eulerIntegrand n) MeasureTheory.volume 0 (1 / 4) :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (eulerIntegrand n) MeasureTheory.volume (1 / 4) (3 / 4) :=
    hcont.intervalIntegrable _ _
  have h3 : IntervalIntegrable (eulerIntegrand n) MeasureTheory.volume (3 / 4) 1 :=
    hcont.intervalIntegrable _ _
  have hsplit : eulerIntegral n =
      (∫ x in (0 : ℝ)..(1 / 4), eulerIntegrand n x) +
      (∫ x in (1 / 4 : ℝ)..(3 / 4), eulerIntegrand n x) +
      (∫ x in (3 / 4 : ℝ)..1, eulerIntegrand n x) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    rw [eulerIntegral, ← h123, ← h12]
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 4), eulerIntegrand n x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      eulerIntegrand_nonneg n hx.1 (by linarith [hx.2])
  have hnn3 : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, eulerIntegrand n x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      eulerIntegrand_nonneg n (by linarith [hx.1]) hx.2
  have hmid : (1 / (2 * Real.exp 1)) * (3 / 16 : ℝ) ^ n ≤
      ∫ x in (1 / 4 : ℝ)..(3 / 4), eulerIntegrand n x := by
    have hconst : ∫ _x in (1 / 4 : ℝ)..(3 / 4), ((3 / 16 : ℝ) ^ n * Real.exp (-1)) =
        (1 / (2 * Real.exp 1)) * (3 / 16 : ℝ) ^ n := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_neg]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const h2 ?_
    intro x hx
    unfold eulerIntegrand
    have hquad : (3 / 16 : ℝ) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hquad n) hexp (Real.exp_pos _).le
      (pow_nonneg (by linarith) n)
  linarith

/-- Strict positivity `0 < I(n)` for every `n`. -/
theorem eulerIntegral_pos (n : ℕ) : 0 < eulerIntegral n := by
  have hpos : (0 : ℝ) < (1 / (2 * Real.exp 1)) * (3 / 16 : ℝ) ^ n := by positivity
  exact lt_of_lt_of_le hpos (eulerIntegral_ge_subinterval n)

/-- Upper bound `I(n) ≤ (1 / 4)^n ∫_0^1 e^{-x} dx` (Section 5). -/
theorem eulerIntegral_le (n : ℕ) :
    eulerIntegral n ≤ (1 / 4 : ℝ) ^ n * (∫ x in (0 : ℝ)..1, Real.exp (-x)) := by
  rw [eulerIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_eulerIntegrand n).intervalIntegrable 0 1)
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 1) ?_
  intro x hx
  exact eulerIntegrand_le_quarter_pow n hx.1 hx.2

/-- Exponential decay bound `|a_n + b_n e^{-1}| ≤ (1 - e^{-1}) / 4^n`. -/
theorem abs_eulerA_add_eulerB_mul_exp_neg_one_le (n : ℕ) :
    |(eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1)| ≤ (1 - Real.exp (-1)) / 4 ^ n := by
  rw [← eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one,
    abs_of_pos (eulerIntegral_pos n)]
  have h0 : (∫ x in (0 : ℝ)..1, Real.exp (-x)) = 1 - Real.exp (-1) := by
    have := eulerIntegral_zero
    simpa [eulerIntegral, eulerIntegrand] using this
  have hle := eulerIntegral_le n
  rw [h0] at hle
  simpa [one_div, inv_pow, div_eq_mul_inv, mul_comm] using hle

/-- Exponential decay `|a_n + b_n e^{-1}| → 0`. -/
theorem tendsto_abs_eulerA_add_eulerB_mul_exp_neg_one :
    Tendsto (fun n : ℕ => |(eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1)|) atTop (nhds 0) := by
  refine squeeze_zero (fun n => abs_nonneg _) abs_eulerA_add_eulerB_mul_exp_neg_one_le ?_
  have hpow : Tendsto (fun n : ℕ => ((1 / 4 : ℝ) ^ n)) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun n : ℕ => (1 - Real.exp (-1)) * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using hpow.const_mul (1 - Real.exp (-1))
  convert hmul using 1
  funext n
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Signed magnitude sequence `(-1)^(n + 1) * eulerB n`, which is strictly positive and
satisfies a recurrence with positive coefficients. -/
private def signedEulerB (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n + 1) * eulerB n

private lemma signedEulerB_zero : signedEulerB 0 = 1 := by decide
private lemma signedEulerB_one : signedEulerB 1 = 3 := by decide

private lemma signedEulerB_add_two (n : ℕ) :
    signedEulerB (n + 2) =
      2 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 2) * signedEulerB (n + 1) +
        ((n : ℤ) + 1) * ((n : ℤ) + 2) * signedEulerB n := by
  unfold signedEulerB
  simp only [eulerB, pow_succ]
  ring

/-- Sign alternation of `eulerB`: `(-1)^(n + 1) * eulerB n > 0` for all `n`. -/
theorem signed_eulerB_pos (n : ℕ) : 0 < (-1 : ℤ) ^ (n + 1) * eulerB n := by
  change 0 < signedEulerB n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [signedEulerB_zero]; norm_num
    | 1 => rw [signedEulerB_one]; norm_num
    | m + 2 =>
      rw [signedEulerB_add_two]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      positivity

/-- The denominator `eulerB n` is never zero. -/
theorem eulerB_ne_zero (n : ℕ) : eulerB n ≠ 0 := by
  intro h
  have hpos := signed_eulerB_pos n
  rw [h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma abs_eulerB_eq_signed (n : ℕ) :
    |(eulerB n : ℝ)| = (signedEulerB n : ℝ) := by
  have hpos : (0 : ℝ) < (signedEulerB n : ℝ) := by
    exact_mod_cast signed_eulerB_pos n
  have hsign : |(signedEulerB n : ℝ)| = |(eulerB n : ℝ)| := by
    unfold signedEulerB
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← hsign, abs_of_pos hpos]

/-- Superlinear one-step growth `|b_{n + 2}| ≥ 2 (2n + 3)(n + 2) |b_{n + 1}|`. -/
theorem abs_eulerB_add_two_ge (n : ℕ) :
    2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) * |(eulerB (n + 1) : ℝ)| ≤ |(eulerB (n + 2) : ℝ)| := by
  rw [abs_eulerB_eq_signed, abs_eulerB_eq_signed, signedEulerB_add_two]
  push_cast
  have hpos : (0 : ℝ) < (signedEulerB n : ℝ) := by exact_mod_cast signed_eulerB_pos n
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * (signedEulerB n : ℝ) := by positivity
  linarith

/-- One-step factorial-square growth `|b_{n + 2}| ≥ (n + 2)^2 * |b_{n + 1}|`. -/
theorem abs_eulerB_add_two_ge_sq_mul (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 * |(eulerB (n + 1) : ℝ)| ≤ |(eulerB (n + 2) : ℝ)| := by
  have h1 := abs_eulerB_add_two_ge n
  have hcoeff : ((n : ℝ) + 2) ^ 2 ≤ 2 * (2 * (n : ℝ) + 3) * ((n : ℝ) + 2) := by
    nlinarith
  have hnn : (0 : ℝ) ≤ |(eulerB (n + 1) : ℝ)| := abs_nonneg _
  nlinarith

/-- Superexponential lower bound `4^n * (n!)^2 ≤ |b_{n + 1}|` for all `n`. -/
theorem four_pow_mul_factorial_sq_le_abs_eulerB_succ (n : ℕ) :
    (4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) ≤ |(eulerB (n + 1) : ℝ)| := by
  induction n with
  | zero =>
    simp [eulerB_one]
  | succ k ih =>
    have hstep := abs_eulerB_add_two_ge k
    have hcoeff : (4 : ℝ) * (((k : ℝ) + 1) ^ 2) ≤ 2 * (2 * (k : ℝ) + 3) * ((k : ℝ) + 2) := by
      nlinarith
    have hmul : (4 : ℝ) * (((k : ℝ) + 1) ^ 2) * |(eulerB (k + 1) : ℝ)| ≤
        |(eulerB (k + 2) : ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)) hstep
    have hprod : (4 : ℝ) ^ (k + 1) * ((((k + 1).factorial : ℕ) : ℝ) ^ 2) =
        (4 : ℝ) * (((k : ℝ) + 1) ^ 2) * ((4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hprod]
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hmul

/-- Exponential lower bound `4^n ≤ |b_n|` for every `n ≠ 1` (at `n = 1`, `|b_1| = 3`). -/
theorem abs_eulerB_ge_four_pow_of_ne_one (n : ℕ) (hn : n ≠ 1) :
    (4 : ℝ) ^ n ≤ |(eulerB n : ℝ)| := by
  match n with
  | 0 => simp [eulerB_zero]
  | 1 => exact (hn rfl).elim
  | 2 =>
    rw [eulerB_two]
    norm_num
  | k + 3 =>
    have h := four_pow_mul_factorial_sq_le_abs_eulerB_succ (k + 2)
    have hfact : (2 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      have : 2 ≤ (k + 2).factorial := by
        rw [Nat.factorial_succ]
        have := Nat.factorial_pos (k + 1)
        nlinarith
      exact_mod_cast this
    have hsq : (4 : ℝ) ≤ ((k + 2).factorial : ℝ) ^ 2 := by nlinarith
    have hpow : (4 : ℝ) ^ (k + 3) = (4 : ℝ) ^ (k + 2) * 4 := by rw [pow_succ]
    rw [hpow]
    exact le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) h

/-- Exponential lower bound `(3 / 4) * 4^n ≤ |b_n|` valid for every `n : ℕ`. -/
theorem three_quarters_mul_four_pow_le_abs_eulerB (n : ℕ) :
    (3 / 4 : ℝ) * (4 : ℝ) ^ n ≤ |(eulerB n : ℝ)| := by
  by_cases hn : n = 1
  · subst hn
    rw [eulerB_one]
    norm_num
  · have h := abs_eulerB_ge_four_pow_of_ne_one n hn
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    linarith

/-- Divergence `|b_n| → ∞`. -/
theorem tendsto_abs_eulerB_atTop :
    Tendsto (fun n : ℕ => |(eulerB n : ℝ)|) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact abs_eulerB_ge_four_pow_of_ne_one n (by omega)

/-- Convergence of the rational approximations `-a_n / b_n → e⁻¹` (Section 5). -/
theorem tendsto_neg_eulerA_div_eulerB :
    Tendsto (fun n : ℕ => -(eulerA n : ℝ) / (eulerB n : ℝ)) atTop (nhds (Real.exp (-1))) := by
  have hinv : Tendsto (fun n : ℕ => |(eulerB n : ℝ)|⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_abs_eulerB_atTop
  have hprod : Tendsto
      (fun n : ℕ => |(eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1)| * |(eulerB n : ℝ)|⁻¹)
      atTop (nhds (0 * 0)) :=
    tendsto_abs_eulerA_add_eulerB_mul_exp_neg_one.mul hinv
  rw [mul_zero] at hprod
  have hdiff : Tendsto
      (fun n : ℕ => |-(eulerA n : ℝ) / (eulerB n : ℝ) - Real.exp (-1)|) atTop (nhds 0) := by
    convert hprod using 1
    funext n
    have hbn : (eulerB n : ℝ) ≠ 0 := by exact_mod_cast eulerB_ne_zero n
    have heq : -(eulerA n : ℝ) / (eulerB n : ℝ) - Real.exp (-1) =
        -((eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1)) / (eulerB n : ℝ) := by
      field_simp [hbn]
      ring
    rw [heq, abs_div, abs_neg, div_eq_mul_inv]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiff)

/-! ### Proposition 2: Irrationality criteria and non-vanishing counterexample -/

/-- Proposition 2 of Section 5 (repaired with the non-vanishing condition `∀ n, α ≠ a_n / b_n`):
if integer sequences `a_n, b_n` satisfy `|b_n| → ∞`, `α ≠ a_n / b_n`, and
`|α - a_n / b_n| ≤ C / |b_n|^(1 + δ)` for constants `C > 0` and `δ > 0`, then `α` is irrational. -/
theorem irrational_of_rational_approx {α : ℝ} (a b : ℕ → ℤ) {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hb : Tendsto (fun n : ℕ => |(b n : ℝ)|) atTop atTop)
    (hne : ∀ n, α ≠ (a n : ℝ) / (b n : ℝ))
    (happrox : ∀ n, |α - (a n : ℝ) / (b n : ℝ)| ≤ C / |(b n : ℝ)| ^ (1 + δ)) :
    Irrational α := by
  intro ⟨q, hq⟩
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hpow_atTop : Tendsto (fun n : ℕ => |(b n : ℝ)| ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hb
  have hev_b : ∀ᶠ n in atTop, (0 : ℝ) < |(b n : ℝ)| :=
    hb.eventually (Filter.eventually_gt_atTop 0)
  have hev_pow : ∀ᶠ n in atTop, (q.den : ℝ) * C < |(b n : ℝ)| ^ δ :=
    hpow_atTop.eventually (Filter.eventually_gt_atTop ((q.den : ℝ) * C))
  obtain ⟨n, hbn_pos, hbig⟩ := (hev_b.and hev_pow).exists
  have hbn_ne : (b n : ℝ) ≠ 0 := abs_pos.mp hbn_pos
  have hnum_ne : (q.num : ℤ) * b n - (q.den : ℤ) * a n ≠ 0 := by
    intro hzero
    apply hne n
    rw [← hq, Rat.cast_def]
    have hreal : (q.num : ℝ) * (b n : ℝ) - (q.den : ℝ) * (a n : ℝ) = 0 := by
      exact_mod_cast hzero
    field_simp [hden_pos.ne', hbn_ne]
    linarith
  have hnum_ge_one : (1 : ℝ) ≤ |(q.num : ℝ) * (b n : ℝ) - (q.den : ℝ) * (a n : ℝ)| := by
    have hz : (1 : ℤ) ≤ |(q.num : ℤ) * b n - (q.den : ℤ) * a n| :=
      Int.one_le_abs hnum_ne
    exact_mod_cast hz
  have hlower : (1 : ℝ) / ((q.den : ℝ) * |(b n : ℝ)|) ≤ |α - (a n : ℝ) / (b n : ℝ)| := by
    have hdiff : α - (a n : ℝ) / (b n : ℝ) =
        ((q.num : ℝ) * (b n : ℝ) - (q.den : ℝ) * (a n : ℝ)) / ((q.den : ℝ) * (b n : ℝ)) := by
      rw [← hq, Rat.cast_def]
      field_simp [hden_pos.ne', hbn_ne]
    rw [hdiff, abs_div, abs_mul, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hnum_ge_one (by positivity)
  have hcomb : (1 : ℝ) / ((q.den : ℝ) * |(b n : ℝ)|) ≤ C / |(b n : ℝ)| ^ (1 + δ) :=
    hlower.trans (happrox n)
  have hrpow : |(b n : ℝ)| ^ (1 + δ) = |(b n : ℝ)| * |(b n : ℝ)| ^ δ := by
    rw [Real.rpow_add hbn_pos, Real.rpow_one]
  rw [hrpow] at hcomb
  have hpow_pos : (0 : ℝ) < |(b n : ℝ)| ^ δ := lt_trans (mul_pos hden_pos hC) hbig
  have hmul_le : |(b n : ℝ)| ^ δ ≤ (q.den : ℝ) * C := by
    have h1 := (div_le_div_iff₀ (by positivity : 0 < (q.den : ℝ) * |(b n : ℝ)|)
      (mul_pos hbn_pos hpow_pos)).mp hcomb
    nlinarith
  linarith

/-- Counterexample showing that the literal statement of Proposition 2 without `α ≠ a_n / b_n`
is false (witness: `α = 0`, `a_n = 0`, `b_n = n + 1`, `C = 1`, `δ = 1`). -/
theorem rational_approx_without_ne_counterexample :
    ∃ (α : ℝ) (a b : ℕ → ℤ) (C δ : ℝ),
      0 < C ∧ 0 < δ ∧
      Tendsto (fun n : ℕ => |(b n : ℝ)|) atTop atTop ∧
      (∀ n, |α - (a n : ℝ) / (b n : ℝ)| ≤ C / |(b n : ℝ)| ^ (1 + δ)) ∧
      ¬ Irrational α := by
  refine ⟨0, fun _ => 0, fun n => (n : ℤ) + 1, 1, 1, zero_lt_one, zero_lt_one, ?_, ?_, ?_⟩
  · have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    refine hnat.congr fun n => ?_
    push_cast
    rw [abs_of_pos (by positivity)]
  · intro n
    simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
    positivity
  · intro h
    exact h ⟨0, by simp⟩

/-- Direct linear-form irrationality criterion: if `a_n, b_n ∈ ℤ` satisfy
`0 < |a_n + b_n α|` for all `n` and `|a_n + b_n α| → 0`, then `α` is irrational. -/
theorem irrational_of_linear_form_tendsto_zero {α : ℝ} (a b : ℕ → ℤ)
    (hpos : ∀ n, 0 < |(a n : ℝ) + (b n : ℝ) * α|)
    (htend : Tendsto (fun n : ℕ => |(a n : ℝ) + (b n : ℝ) * α|) atTop (nhds 0)) :
    Irrational α := by
  intro ⟨q, hq⟩
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hev : ∀ᶠ n in atTop, |(a n : ℝ) + (b n : ℝ) * α| < (q.den : ℝ)⁻¹ :=
    htend.eventually (gt_mem_nhds (inv_pos.mpr hden_pos))
  obtain ⟨n, hn⟩ := hev.exists
  have hne_int : (q.den : ℤ) * a n + b n * q.num ≠ 0 := by
    intro hzero
    have hreal : (q.den : ℝ) * (a n : ℝ) + (b n : ℝ) * (q.num : ℝ) = 0 := by
      exact_mod_cast hzero
    have hform : (a n : ℝ) + (b n : ℝ) * α = 0 := by
      rw [← hq, Rat.cast_def]
      field_simp [hden_pos.ne']
      linarith
    have := hpos n
    rw [hform, abs_zero] at this
    exact lt_irrefl 0 this
  have hge_one : (1 : ℝ) ≤ |(q.den : ℝ) * (a n : ℝ) + (b n : ℝ) * (q.num : ℝ)| := by
    have hz : (1 : ℤ) ≤ |(q.den : ℤ) * a n + b n * q.num| := Int.one_le_abs hne_int
    exact_mod_cast hz
  have hmul : (q.den : ℝ) * |(a n : ℝ) + (b n : ℝ) * α| =
      |(q.den : ℝ) * (a n : ℝ) + (b n : ℝ) * (q.num : ℝ)| := by
    calc (q.den : ℝ) * |(a n : ℝ) + (b n : ℝ) * α|
        = |(q.den : ℝ)| * |(a n : ℝ) + (b n : ℝ) * α| := by rw [abs_of_pos hden_pos]
      _ = |(q.den : ℝ) * ((a n : ℝ) + (b n : ℝ) * α)| := (abs_mul _ _).symm
      _ = |(q.den : ℝ) * (a n : ℝ) + (b n : ℝ) * (q.num : ℝ)| := by
          congr 1
          rw [← hq, Rat.cast_def]
          field_simp [hden_pos.ne']
  have hlt_one : (q.den : ℝ) * |(a n : ℝ) + (b n : ℝ) * α| < 1 := by
    calc (q.den : ℝ) * |(a n : ℝ) + (b n : ℝ) * α|
        < (q.den : ℝ) * (q.den : ℝ)⁻¹ := mul_lt_mul_of_pos_left hn hden_pos
      _ = 1 := mul_inv_cancel₀ hden_pos.ne'
  linarith

/-! ### Proposition 3: Irrationality of `e`, irrationality exponent `≥ 2`, and `b_n` erratum -/

/-- Irrationality of `e⁻¹`, proved directly from the Section 5 integral sequence `I(n)`. -/
theorem irrational_exp_neg_one : Irrational (Real.exp (-1)) := by
  refine irrational_of_linear_form_tendsto_zero eulerA eulerB (fun n => ?_)
    tendsto_abs_eulerA_add_eulerB_mul_exp_neg_one
  rw [← eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one,
    abs_of_pos (eulerIntegral_pos n)]
  exact eulerIntegral_pos n

/-- Proposition 3 of Section 5: `e = Real.exp 1` is irrational. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  have h : (Real.exp (-1))⁻¹ = Real.exp 1 := by
    rw [Real.exp_neg, inv_inv]
  rw [← h]
  exact irrational_exp_neg_one.inv

/-- Irrationality exponent lower bound `μ(e) ≥ 2` (Section 5). -/
theorem two_le_irrationalityExponent_exp_one :
    2 ≤ TauCeti.irrationalityExponent (Real.exp 1) :=
  (TauCeti.two_le_irrationalityExponent_iff _).mpr irrational_exp_one

/-- Irrationality exponent lower bound `μ(e⁻¹) ≥ 2`. -/
theorem two_le_irrationalityExponent_exp_neg_one :
    2 ≤ TauCeti.irrationalityExponent (Real.exp (-1)) :=
  (TauCeti.two_le_irrationalityExponent_iff _).mpr irrational_exp_neg_one

/-- Helper: any irrational number admits integer sequences `a_n, b_n` satisfying the `δ = 1`
approximation bound of Proposition 2 (`|b_n| → ∞`, `α ≠ a_n / b_n`, and
`|α - a_n / b_n| ≤ 1 / |b_n|^2`). -/
private lemma exists_rational_approx_delta_one_of_irrational {α : ℝ} (hα : Irrational α) :
    ∃ a b : ℕ → ℤ,
      Tendsto (fun n : ℕ => |(b n : ℝ)|) atTop atTop ∧
      (∀ n, α ≠ (a n : ℝ) / (b n : ℝ)) ∧
      (∀ n, |α - (a n : ℝ) / (b n : ℝ)| ≤ 1 / |(b n : ℝ)| ^ (1 + (1 : ℝ))) := by
  have hinf : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite := by
    convert Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα using 4 with r
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, Real.rpow_two]
  have hex : ∀ n : ℕ, ∃ r : ℚ, |α - (r : ℝ)| < (r.den : ℝ) ^ (-(2 : ℝ)) ∧ n + 1 ≤ r.den :=
    fun n => TauCeti.exists_le_den_of_infinite hinf (n + 1)
  choose r hr_lt hr_den using hex
  refine ⟨fun n => (r n).num, fun n => ((r n).den : ℤ), ?_, ?_, ?_⟩
  · have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun n => ?_) hnat
    have hpos : (0 : ℝ) ≤ ((r n).den : ℝ) := Nat.cast_nonneg _
    simpa [abs_of_nonneg hpos] using (show (n : ℝ) + 1 ≤ ((r n).den : ℝ) by exact_mod_cast hr_den n)
  · intro n heq
    apply hα
    refine ⟨r n, ?_⟩
    rw [Rat.cast_def]
    simpa using heq.symm
  · intro n
    have hpos : (0 : ℝ) ≤ ((r n).den : ℝ) := Nat.cast_nonneg _
    have hlt := hr_lt n
    rw [Rat.cast_def, Real.rpow_neg hpos, ← one_div] at hlt
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11]
    simpa [abs_of_nonneg hpos] using hlt.le

/-- Existence of `δ = 1` rational approximation sequences for `e = Real.exp 1`
(Proposition 3 of Section 5). -/
theorem exists_rational_approx_delta_one_exp_one :
    ∃ a b : ℕ → ℤ,
      Tendsto (fun n : ℕ => |(b n : ℝ)|) atTop atTop ∧
      (∀ n, Real.exp 1 ≠ (a n : ℝ) / (b n : ℝ)) ∧
      (∀ n, |Real.exp 1 - (a n : ℝ) / (b n : ℝ)| ≤ 1 / |(b n : ℝ)| ^ (1 + (1 : ℝ))) :=
  exists_rational_approx_delta_one_of_irrational irrational_exp_one

/-- Existence of `δ = 1` rational approximation sequences for `e⁻¹ = Real.exp (-1)`. -/
theorem exists_rational_approx_delta_one_exp_neg_one :
    ∃ a b : ℕ → ℤ,
      Tendsto (fun n : ℕ => |(b n : ℝ)|) atTop atTop ∧
      (∀ n, Real.exp (-1) ≠ (a n : ℝ) / (b n : ℝ)) ∧
      (∀ n, |Real.exp (-1) - (a n : ℝ) / (b n : ℝ)| ≤ 1 / |(b n : ℝ)| ^ (1 + (1 : ℝ))) :=
  exists_rational_approx_delta_one_of_irrational irrational_exp_neg_one

/-- Counterexample to the asymptotic step `1 / 4^n ≤ C' / |b_n|` in the proof of Proposition 3:
since `|b_{n + 1}| ≥ 4^n * (n!)^2`, the ratio `|b_n| / 4^n` is unbounded. -/
theorem not_one_div_four_pow_le_div_abs_eulerB :
    ¬ ∃ C' : ℝ, ∀ n : ℕ, (1 : ℝ) / 4 ^ n ≤ C' / |(eulerB n : ℝ)| := by
  rintro ⟨C', hC'⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * C') 1)
  have hbig : 4 * C' < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hbn_pos : (0 : ℝ) < |(eulerB (N + 1) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast eulerB_ne_zero (N + 1))
  have hbound := hC' (N + 1)
  have hmul : |(eulerB (N + 1) : ℝ)| ≤ C' * 4 ^ (N + 1) := by
    have h1 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ (N + 1)) hbn_pos).mp hbound
    linarith
  have hlower := four_pow_mul_factorial_sq_le_abs_eulerB_succ N
  have hfact_ge : (N : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial N
  have hsq_ge : (N : ℝ) ≤ (N.factorial : ℝ) ^ 2 := by nlinarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  have h4N : (4 : ℝ) ^ N * (N : ℝ) ≤ C' * 4 ^ (N + 1) := by
    calc (4 : ℝ) ^ N * (N : ℝ)
        ≤ (4 : ℝ) ^ N * ((N.factorial : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge h4pos.le
      _ ≤ |(eulerB (N + 1) : ℝ)| := hlower
      _ ≤ C' * 4 ^ (N + 1) := hmul
  have h4eq : C' * (4 : ℝ) ^ (N + 1) = (4 : ℝ) ^ N * (4 * C') := by
    rw [pow_succ]; ring
  rw [h4eq] at h4N
  have hle : (N : ℝ) ≤ 4 * C' := le_of_mul_le_mul_left h4N h4pos
  linarith

/-- Divergence `I(n) * |b_n| → ∞`: the product of the integral `I(n) = a_n + b_n e^{-1}` and
`|b_n|` grows without bound, since `I(n) ≥ (1 / (2e)) (3/16)^n` while `|b_{n + 1}| ≥ 4^n (n!)^2`. -/
theorem tendsto_eulerIntegral_mul_abs_eulerB_atTop :
    Tendsto (fun n : ℕ => eulerIntegral n * |(eulerB n : ℝ)|) atTop atTop := by
  have hsub : Tendsto
      (fun n : ℕ => eulerIntegral (n + 1) * |(eulerB (n + 1) : ℝ)|) atTop atTop := by
    have hlow : ∀ n : ℕ,
        (3 / (32 * Real.exp 1)) * ((3 / 4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) ≤
          eulerIntegral (n + 1) * |(eulerB (n + 1) : ℝ)| := by
      intro n
      have hI := eulerIntegral_ge_subinterval (n + 1)
      have hB := four_pow_mul_factorial_sq_le_abs_eulerB_succ n
      have hprod := mul_le_mul hI hB (by positivity) (eulerIntegral_pos (n + 1)).le
      have hsimp : (1 / (2 * Real.exp 1)) * (3 / 16 : ℝ) ^ (n + 1) *
            ((4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) =
          (3 / (32 * Real.exp 1)) * ((3 / 4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) := by
        rw [pow_succ (3 / 16 : ℝ) n]
        have hpow : (3 / 16 : ℝ) ^ n * (4 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
        calc (1 / (2 * Real.exp 1)) * ((3 / 16 : ℝ) ^ n * (3 / 16)) *
              ((4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2))
            = (3 / (32 * Real.exp 1)) * (((3 / 16 : ℝ) ^ n * (4 : ℝ) ^ n) *
              ((n.factorial : ℝ) ^ 2)) := by ring
          _ = (3 / (32 * Real.exp 1)) * ((3 / 4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) := by
              rw [hpow]
      linarith
    have hfac_dom : Tendsto
        (fun n : ℕ => (3 / 4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2)) atTop atTop := by
      have hfact : ∀ k : ℕ, 2 ≤ k → (4 / 3 : ℝ) ^ k ≤ (k.factorial : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h2 : (4 / 3 : ℝ) ≤ (m : ℝ) + 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          calc (4 / 3 : ℝ) ^ m * (4 / 3)
              ≤ (m.factorial : ℝ) * (4 / 3) := by gcongr
            _ ≤ (m.factorial : ℝ) * ((m : ℝ) + 1) := by gcongr
            _ = ((m : ℝ) + 1) * (m.factorial : ℝ) := by ring
      refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have h1 := hfact n hn
      have h2 : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial n
      have hpow_mul : (3 / 4 : ℝ) ^ n * (4 / 3 : ℝ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      have h3 : (1 : ℝ) ≤ (3 / 4 : ℝ) ^ n * (n.factorial : ℝ) := by
        calc (1 : ℝ) = (3 / 4 : ℝ) ^ n * (4 / 3 : ℝ) ^ n := hpow_mul.symm
          _ ≤ (3 / 4 : ℝ) ^ n * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ ((3 / 4 : ℝ) ^ n * (n.factorial : ℝ)) * (n.factorial : ℝ) :=
          mul_le_mul h3 h2 (Nat.cast_nonneg _) (by positivity)
        _ = (3 / 4 : ℝ) ^ n * ((n.factorial : ℝ) ^ 2) := by ring
    have hconst : (0 : ℝ) < 3 / (32 * Real.exp 1) := by positivity
    exact tendsto_atTop_mono hlow (hfac_dom.const_mul_atTop hconst)
  exact (tendsto_add_atTop_iff_nat 1).mp hsub

/-- Counterexample showing that `|a_n + b_n e^{-1}| ≤ C' / |b_n|` fails for every constant `C'`. -/
theorem not_abs_eulerA_add_eulerB_exp_le_div_abs_eulerB :
    ¬ ∃ C' : ℝ, ∀ n : ℕ, |(eulerA n : ℝ) + (eulerB n : ℝ) * Real.exp (-1)| ≤
      C' / |(eulerB n : ℝ)| := by
  rintro ⟨C', hC'⟩
  have hev : ∀ᶠ n in atTop, C' < eulerIntegral n * |(eulerB n : ℝ)| :=
    tendsto_eulerIntegral_mul_abs_eulerB_atTop.eventually (Filter.eventually_gt_atTop C')
  obtain ⟨n, hn⟩ := hev.exists
  have hbn_pos : (0 : ℝ) < |(eulerB n : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast eulerB_ne_zero n)
  have hbound := hC' n
  rw [← eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one,
    abs_of_pos (eulerIntegral_pos n)] at hbound
  have hle : eulerIntegral n * |(eulerB n : ℝ)| ≤ C' :=
    (le_div_iff₀ hbn_pos).mp hbound
  linarith

end Papers.arxiv_2102_10170
