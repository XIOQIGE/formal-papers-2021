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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Binomial Coefficient Integrals

Formalization of the central binomial coefficient integral sequence from Robert Dougherty-Bliss,
*Integral Recurrences from A to Z* (`arXiv:2102.10170v1`), proved under standard Lean axioms.

We define `centralBinomIntegrand`, `centralBinomIntegral` (`I(n) = ∫ x in 0..1, (x * (1 - x)) ^ n`),
and the Almkvist–Zeilberger certificate `centralBinomCert`. From the raw and normalized
Almkvist–Zeilberger differential identities (`hasDerivAt_centralBinomCert` and
`hasDerivAt_centralBinomCert_normalized`, together with the explicit counterexample
`centralBinom_eq3_unnormalized_counterexample` showing that the un-normalized right-hand side
misses the factor `-1 / (2(2n + 3))`), we deduce the first-order recurrence
(`centralBinomIntegral_az_recurrence`), initial values (`centralBinomIntegral_initial_values`),
closed form in terms of central binomial coefficients (`centralBinomIntegral_eq`), binomial
expansion (`centralBinomIntegral_eq_alternating_sum`), and the resulting alternating-sum identity
(`sum_choose_alternating_div_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10170

/-! ### Integrand, Integral, and Almkvist–Zeilberger Certificate -/

/-- The integrand `(x * (1 - x)) ^ n` of the central binomial integral sequence. -/
def centralBinomIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  (x * (1 - x)) ^ n

/-- Definitional characterization of `centralBinomIntegrand`. -/
theorem centralBinomIntegrand_def (n : ℕ) :
    centralBinomIntegrand n = fun x => (x * (1 - x)) ^ n :=
  rfl

/-- Evaluation formula for `centralBinomIntegrand`. -/
@[simp]
theorem centralBinomIntegrand_apply (n : ℕ) (x : ℝ) :
    centralBinomIntegrand n x = (x * (1 - x)) ^ n :=
  rfl

/-- At `n = 0`, the central binomial integrand is identically `1`. -/
theorem centralBinomIntegrand_zero (x : ℝ) : centralBinomIntegrand 0 x = 1 := by
  simp

/-- Successor relation for `centralBinomIntegrand`. -/
theorem centralBinomIntegrand_succ (n : ℕ) (x : ℝ) :
    centralBinomIntegrand (n + 1) x = x * (1 - x) * centralBinomIntegrand n x := by
  simp [pow_succ']

/-- Continuity of `centralBinomIntegrand n`. -/
theorem continuous_centralBinomIntegrand (n : ℕ) : Continuous (centralBinomIntegrand n) := by
  rw [centralBinomIntegrand_def]
  fun_prop

/-- Interval integrability of `centralBinomIntegrand n` on `[0, 1]`. -/
theorem intervalIntegrable_centralBinomIntegrand (n : ℕ) :
    IntervalIntegrable (centralBinomIntegrand n) MeasureTheory.volume 0 1 :=
  (continuous_centralBinomIntegrand n).intervalIntegrable 0 1

/-- The integral sequence `I(n) = ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ n`. -/
noncomputable def centralBinomIntegral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, centralBinomIntegrand n x

/-- Definitional formula for `centralBinomIntegral`. -/
theorem centralBinomIntegral_def (n : ℕ) :
    centralBinomIntegral n = ∫ x in (0 : ℝ)..1, centralBinomIntegrand n x :=
  rfl

/-- The Almkvist–Zeilberger certificate `(2 * x - 1) * (x - 1) * x * (x * (1 - x)) ^ n`. -/
def centralBinomCert (n : ℕ) (x : ℝ) : ℝ :=
  (2 * x - 1) * (x - 1) * x * centralBinomIntegrand n x

/-- Definitional characterization of `centralBinomCert`. -/
theorem centralBinomCert_def (n : ℕ) :
    centralBinomCert n = fun x => (2 * x - 1) * (x - 1) * x * centralBinomIntegrand n x :=
  rfl

/-- Evaluation formula for `centralBinomCert`. -/
theorem centralBinomCert_apply (n : ℕ) (x : ℝ) :
    centralBinomCert n x = (2 * x - 1) * (x - 1) * x * centralBinomIntegrand n x :=
  rfl

/-- Compact factored form of the Almkvist–Zeilberger certificate. -/
theorem centralBinomCert_eq_mul_pow (n : ℕ) (x : ℝ) :
    centralBinomCert n x = (1 - 2 * x) * (x * (1 - x)) ^ (n + 1) := by
  rw [centralBinomCert_apply, centralBinomIntegrand_apply, pow_succ']
  ring

/-- The Almkvist–Zeilberger certificate vanishes at `x = 0`. -/
@[simp]
theorem centralBinomCert_at_zero (n : ℕ) : centralBinomCert n 0 = 0 := by
  simp [centralBinomCert_apply]

/-- The Almkvist–Zeilberger certificate vanishes at `x = 1`. -/
@[simp]
theorem centralBinomCert_at_one (n : ℕ) : centralBinomCert n 1 = 0 := by
  simp [centralBinomCert_apply]

/-! ### Almkvist–Zeilberger Differential Identities -/

/-- The raw Almkvist–Zeilberger differential identity:
`d/dx [(2x - 1)(x - 1)x (x(1 - x))^n] = (n + 1)(x(1 - x))^n - (4n + 6)(x(1 - x))^(n + 1)`. -/
theorem hasDerivAt_centralBinomCert (n : ℕ) (x : ℝ) :
    HasDerivAt (centralBinomCert n)
      (((n : ℝ) + 1) * centralBinomIntegrand n x -
        (4 * (n : ℝ) + 6) * centralBinomIntegrand (n + 1) x) x := by
  have hfun : centralBinomCert n = fun t => (1 - 2 * t) * (t * (1 - t)) ^ (n + 1) := by
    funext t
    exact centralBinomCert_eq_mul_pow n t
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
    convert h using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      convert h using 1
      ring
    have hmul := (hasDerivAt_id' x).fun_mul hsub
    convert hmul using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => (t * (1 - t)) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (x * (1 - x)) ^ n * (1 - 2 * x)) x := by
    simpa using h2.fun_pow (n + 1)
  have hprod := h1.fun_mul h3
  convert hprod using 1
  simp only [centralBinomIntegrand_apply, Nat.cast_add, Nat.cast_one, pow_succ']
  ring

/-- The derivative of `centralBinomCert n` equals `-2 * (2 * n + 3)` times the monic
Almkvist–Zeilberger difference operator applied to `centralBinomIntegrand`. -/
theorem deriv_centralBinomCert (n : ℕ) (x : ℝ) :
    deriv (centralBinomCert n) x =
      -2 * (2 * (n : ℝ) + 3) *
        (centralBinomIntegrand (n + 1) x -
          ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegrand n x) := by
  rw [(hasDerivAt_centralBinomCert n x).deriv]
  have hne : (2 * (2 * (n : ℝ) + 3)) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Normalized Almkvist–Zeilberger differential identity: dividing the certificate by
`-2 * (2 * n + 3)` yields an antiderivative of the monic recurrence operator. -/
theorem hasDerivAt_centralBinomCert_normalized (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => -centralBinomCert n t / (2 * (2 * (n : ℝ) + 3)))
      (centralBinomIntegrand (n + 1) x -
        ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegrand n x) x := by
  have hne : (2 * (2 * (n : ℝ) + 3)) ≠ 0 := by positivity
  have hderiv := ((hasDerivAt_centralBinomCert n x).neg).div_const (2 * (2 * (n : ℝ) + 3))
  convert hderiv using 1
  field_simp [hne]
  ring

/-- Explicit counterexample showing that omitting the normalization factor `-1 / (2 * (2 * n + 3))`
on the certificate breaks the differential identity at `n = 0`, `x = 1 / 2`. -/
theorem centralBinom_eq3_unnormalized_counterexample :
    deriv (centralBinomCert 0) (1 / 2 : ℝ) ≠
      centralBinomIntegrand 1 (1 / 2 : ℝ) -
        ((0 : ℝ) + 1) / (2 * (2 * (0 : ℝ) + 3)) * centralBinomIntegrand 0 (1 / 2 : ℝ) := by
  rw [(hasDerivAt_centralBinomCert 0 (1 / 2 : ℝ)).deriv]
  simp only [centralBinomIntegrand_apply]
  norm_num

/-! ### First-Order Recurrence and Initial Values -/

/-- The integral sequence satisfies the first-order Almkvist–Zeilberger recurrence
`(N - (n + 1) / (2 * (2 * n + 3))) I(n) = 0`. -/
theorem centralBinomIntegral_az_recurrence (n : ℕ) :
    centralBinomIntegral (n + 1) -
      ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegral n = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -centralBinomCert n t / (2 * (2 * (n : ℝ) + 3)))
        (centralBinomIntegrand (n + 1) x -
          ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegrand n x) x :=
    fun x _ => hasDerivAt_centralBinomCert_normalized n x
  have hint1 : IntervalIntegrable (centralBinomIntegrand (n + 1)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_centralBinomIntegrand (n + 1)
  have hint0 : IntervalIntegrable
      (fun x => ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegrand n x)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_centralBinomIntegrand n).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint0)
  rw [intervalIntegral.integral_sub hint1 hint0, intervalIntegral.integral_const_mul] at hftc
  simpa [centralBinomIntegral_def] using hftc

/-- Explicit successor recurrence for `centralBinomIntegral`. -/
theorem centralBinomIntegral_succ (n : ℕ) :
    centralBinomIntegral (n + 1) =
      ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) * centralBinomIntegral n :=
  sub_eq_zero.mp (centralBinomIntegral_az_recurrence n)

/-- Base value `I(0) = 1`. -/
@[simp]
theorem centralBinomIntegral_zero : centralBinomIntegral 0 = 1 := by
  simp [centralBinomIntegral_def]

/-- Initial terms `I(1)` through `I(7)` computed from the recurrence and `I(0) = 1`. -/
theorem centralBinomIntegral_initial_values :
    centralBinomIntegral 1 = 1 / 6 ∧
    centralBinomIntegral 2 = 1 / 30 ∧
    centralBinomIntegral 3 = 1 / 140 ∧
    centralBinomIntegral 4 = 1 / 630 ∧
    centralBinomIntegral 5 = 1 / 2772 ∧
    centralBinomIntegral 6 = 1 / 12012 ∧
    centralBinomIntegral 7 = 1 / 51480 := by
  have h1 : centralBinomIntegral 1 = 1 / 6 := by
    rw [centralBinomIntegral_succ 0, centralBinomIntegral_zero]
    norm_num
  have h2 : centralBinomIntegral 2 = 1 / 30 := by
    rw [centralBinomIntegral_succ 1, h1]
    norm_num
  have h3 : centralBinomIntegral 3 = 1 / 140 := by
    rw [centralBinomIntegral_succ 2, h2]
    norm_num
  have h4 : centralBinomIntegral 4 = 1 / 630 := by
    rw [centralBinomIntegral_succ 3, h3]
    norm_num
  have h5 : centralBinomIntegral 5 = 1 / 2772 := by
    rw [centralBinomIntegral_succ 4, h4]
    norm_num
  have h6 : centralBinomIntegral 6 = 1 / 12012 := by
    rw [centralBinomIntegral_succ 5, h5]
    norm_num
  have h7 : centralBinomIntegral 7 = 1 / 51480 := by
    rw [centralBinomIntegral_succ 6, h6]
    norm_num
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Closed Form in Terms of Central Binomial Coefficients -/

/-- The candidate closed-form sequence `1 / ((2 * n + 1) * Nat.centralBinom n)` satisfies the
same first-order recurrence as `centralBinomIntegral`. -/
theorem centralBinom_closed_form_succ (n : ℕ) :
    (1 : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) =
      ((n : ℝ) + 1) / (2 * (2 * (n : ℝ) + 3)) *
        (1 / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))) := by
  have hcb_nat : ((n + 1) * Nat.centralBinom (n + 1) : ℝ) =
      (2 * (2 * n + 1) * Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hpos_n : (0 : ℝ) < (Nat.centralBinom n : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have hpos_succ : (0 : ℝ) < (Nat.centralBinom (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralBinom_pos (n + 1))
  have h1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (2 * (n : ℝ) + 3)) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (Nat.centralBinom n : ℝ) ≠ 0 := ne_of_gt hpos_n
  have h5 : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 := ne_of_gt hpos_succ
  field_simp [h1, h2, h3, h4, h5]
  push_cast at hcb_nat ⊢
  nlinarith [hcb_nat]

/-- Closed form of the integral sequence using `Nat.centralBinom`. -/
theorem centralBinomIntegral_eq_centralBinom (n : ℕ) :
    centralBinomIntegral n = 1 / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) := by
  induction n with
  | zero =>
    simp [Nat.centralBinom_zero]
  | succ n ih =>
    rw [centralBinomIntegral_succ, ih, ← centralBinom_closed_form_succ]

/-- Closed form of the integral sequence using `(2 * n).choose n`. -/
theorem centralBinomIntegral_eq (n : ℕ) :
    centralBinomIntegral n = 1 / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  simpa [Nat.centralBinom_eq_two_mul_choose] using centralBinomIntegral_eq_centralBinom n

/-- Positivity of `centralBinomIntegral n` for every `n : ℕ`. -/
theorem centralBinomIntegral_pos (n : ℕ) : 0 < centralBinomIntegral n := by
  rw [centralBinomIntegral_eq_centralBinom]
  have hcb : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  positivity

/-! ### Binomial Expansion and Alternating-Sum Identity -/

/-- Pointwise binomial expansion of the integrand `(x * (1 - x)) ^ n`. -/
theorem centralBinomIntegrand_eq_sum (n : ℕ) (x : ℝ) :
    centralBinomIntegrand n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * x ^ (n + k) := by
  rw [centralBinomIntegrand_apply, mul_pow]
  have hsub : (1 - x) ^ n = (-x + 1) ^ n := by ring
  rw [hsub, add_pow (-x) 1 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
  ring

/-- Evaluation of `I(n)` by integrating the binomial expansion term-by-term on `[0, 1]`. -/
theorem centralBinomIntegral_eq_alternating_sum (n : ℕ) :
    centralBinomIntegral n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ) + 1)) := by
  rw [centralBinomIntegral_def]
  have hcongr : (∫ x in (0 : ℝ)..1, centralBinomIntegrand n x) =
      ∫ x in (0 : ℝ)..1,
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * x ^ (n + k) :=
    intervalIntegral.integral_congr fun x _ => centralBinomIntegrand_eq_sum n x
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (n + k)), sub_zero, Nat.cast_add]
    ring
  · intro k _
    have hcont : Continuous (fun x : ℝ => (n.choose k : ℝ) * (-1 : ℝ) ^ k * x ^ (n + k)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Alternating-sum evaluation paired with the central binomial closed form. -/
theorem sum_choose_alternating_div_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ) + 1))) =
      1 / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  rw [← centralBinomIntegral_eq_alternating_sum, centralBinomIntegral_eq]

end Papers.arxiv_2102_10170
