module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Radial Integrals $i_m(x; a)$

Formalizes Appendix A.1 of Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 333–390).

## Main declarations

* `Papers.arxiv_2103_17196.rAux`: radial distance $r(x, a) = \sqrt{x^2 + a^2}$.
* `Papers.arxiv_2103_17196.integralI`: closed-form and recursive antiderivative $i_m(x; a)$ of
  $r(x, a)^m$ for all $m \in \mathbb{Z}$ (`(A1)`–`(A6.1)`).
* `Papers.arxiv_2103_17196.hasDerivAt_integralI`: Fundamental Theorem of Calculus derivative
  $\frac{d}{dx} i_m(x; a) = r(x, a)^m$ for all $m \in \mathbb{Z}$ and $a \ne 0$.
* `Papers.arxiv_2103_17196.integralI_add_two`: two-step recurrence `(A1.3)`
  $i_{m+2}(x; a) = \frac{x r^{m+2}}{m+3} + \frac{m+2}{m+3} a^2 i_m(x; a)$ for $m \ne -3$.
* `Papers.arxiv_2103_17196.integralI_two_mul`: explicit binomial sum `(A2)` for $i_{2n}(x; a)$.
* `Papers.arxiv_2103_17196.integralI_two_mul_add_one`: explicit factorial/logarithmic sum
  `(A6)` for $i_{2n+1}(x; a)$.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(A1)`, `(A1.1)`, `(A1.2)`,
  `(A1.3)`, `(A2)`, `(A5)`, `(A6)`, and `(A6.1)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_17196

open Real Finset

/-- Radial distance $r(x, a) = \sqrt{x^2 + a^2}$ appearing in Eq. `(A1)`. -/
@[expose] noncomputable def rAux (x a : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + a ^ 2)

theorem rAux_def (x a : ℝ) : rAux x a = Real.sqrt (x ^ 2 + a ^ 2) :=
  rfl

@[simp]
theorem rAux_nonneg (x a : ℝ) : 0 ≤ rAux x a :=
  Real.sqrt_nonneg _

@[simp]
theorem rAux_sq (x a : ℝ) : rAux x a ^ 2 = x ^ 2 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rAux_pos_of_ne_zero {x a : ℝ} (ha : a ≠ 0) : 0 < rAux x a := by
  rw [rAux_def, Real.sqrt_pos]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  linarith [sq_nonneg x]

theorem rAux_ne_zero_of_ne_zero {x a : ℝ} (ha : a ≠ 0) : rAux x a ≠ 0 :=
  (rAux_pos_of_ne_zero ha).ne'

@[simp]
theorem rAux_zero_right (x : ℝ) : rAux x 0 = |x| := by
  rw [rAux_def]
  simp [Real.sqrt_sq_eq_abs]

@[simp]
theorem rAux_zero_left (a : ℝ) : rAux 0 a = |a| := by
  rw [rAux_def]
  simp [Real.sqrt_sq_eq_abs]

theorem rAux_neg_left (x a : ℝ) : rAux (-x) a = rAux x a := by
  simp [rAux_def]

theorem rAux_add_self_pos_of_ne_zero (x : ℝ) {a : ℝ} (ha : a ≠ 0) : 0 < rAux x a + x := by
  have hlt : |x| < rAux x a := by
    rw [← Real.sqrt_sq_eq_abs x, rAux_def]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_ne_zero ha])
  linarith [neg_abs_le x]

theorem rAux_add_self_ne_zero_of_ne_zero (x : ℝ) {a : ℝ} (ha : a ≠ 0) : rAux x a + x ≠ 0 :=
  (rAux_add_self_pos_of_ne_zero x ha).ne'

theorem continuous_rAux (a : ℝ) : Continuous (fun x ↦ rAux x a) := by
  unfold rAux
  fun_prop

theorem hasDerivAt_rAux (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ rAux t a) (x / rAux x a) x := by
  have hne : x ^ 2 + a ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero ha]
  have h1 : HasDerivAt (fun t ↦ t ^ 2 + a ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (a ^ 2))
  refine (h1.sqrt hne).congr_deriv ?_
  rw [rAux_def]
  field_simp

theorem hasDerivAt_rAux_zpow (m : ℤ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ rAux t a ^ m) ((m : ℝ) * x * rAux x a ^ (m - 2)) x := by
  have hne : rAux x a ≠ 0 := rAux_ne_zero_of_ne_zero ha
  have h1 := (hasDerivAt_zpow m (rAux x a) (Or.inl hne)).comp x (hasDerivAt_rAux x ha)
  refine h1.congr_deriv ?_
  have hsub : m - 1 - 1 = m - 2 := by ring
  calc
    (m : ℝ) * rAux x a ^ (m - 1) * (x / rAux x a)
        = (m : ℝ) * x * (rAux x a ^ (m - 1) * (rAux x a)⁻¹) := by ring
    _ = (m : ℝ) * x * rAux x a ^ (m - 1 - 1) := by rw [← zpow_sub_one₀ hne]
    _ = (m : ℝ) * x * rAux x a ^ (m - 2) := by rw [hsub]

/-- Recursive helper for `integralI` on non-negative integer indices $n \ge 0$ when $a \ne 0$,
implementing Eqs. `(A1.1)` and `(A1.3)`. -/
@[expose] noncomputable def integralINat (x a : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => (x * rAux x a + a ^ 2 * Real.log |rAux x a + x|) / 2
  | n + 2 =>
      (x * rAux x a ^ ((n + 2 : ℕ) : ℤ) +
        ((n : ℝ) + 2) * a ^ 2 * integralINat x a n) / ((n : ℝ) + 3)

/-- Recursive helper for `integralI` on indices $m \le -4$ via downward recurrence from Eq. `(A1.3)`
when $a \ne 0$. -/
@[expose] noncomputable def integralINeg (x a : ℝ) : ℕ → ℝ
  | 0 => (1 / a) * Real.arctan (x / a)
  | 1 => x / (a ^ 2 * rAux x a)
  | k + 2 =>
      let m : ℤ := -((k + 4 : ℕ) : ℤ)
      (((m : ℝ) + 3) * integralINeg x a k - x * rAux x a ^ (m + 2)) /
        (((m : ℝ) + 2) * a ^ 2)

/-- Antiderivative $i_m(x; a) = \int \sqrt{x^2 + a^2}^m \, dx$ for all $m \in \mathbb{Z}$,
defined by Eqs. `(A1.1)` and `(A1.3)` for $a \ne 0$, and Eq. `(A6.1)` for $a = 0$. -/
@[expose] noncomputable def integralI (m : ℤ) (x a : ℝ) : ℝ :=
  if a = 0 then
    if m = -1 then (SignType.sign x : ℝ) * Real.log |x|
    else x * |x| ^ m / ((m : ℝ) + 1)
  else
    match m with
    | Int.ofNat n => integralINat x a n
    | Int.negSucc 0 => Real.log |rAux x a + x|
    | Int.negSucc 1 => (1 / a) * Real.arctan (x / a)
    | Int.negSucc 2 => x / (a ^ 2 * rAux x a)
    | Int.negSucc (k + 3) => integralINeg x a (k + 2)

/-- Eq. `(A6.1)` for $m \ne -1$: $i_m(x; 0) = \frac{x |x|^m}{m + 1}$. -/
theorem integralI_zero_of_ne_neg_one {m : ℤ} (hm : m ≠ -1) (x : ℝ) :
    integralI m x 0 = x * |x| ^ m / ((m : ℝ) + 1) := by
  simp [integralI, hm]

/-- Eq. `(A6.1)` for $m = -1$: $i_{-1}(x; 0) = \mathrm{sgn}(x) \ln |x|$. -/
theorem integralI_neg_one_zero (x : ℝ) :
    integralI (-1) x 0 = (SignType.sign x : ℝ) * Real.log |x| := by
  simp [integralI]

/-- Eq. `(A1.1)` for $m = 0$: $i_0(x; a) = x$. -/
theorem integralI_zero (x a : ℝ) : integralI 0 x a = x := by
  by_cases ha : a = 0
  · subst ha
    simp [integralI]
  · simp [integralI, ha, integralINat]

/-- Eq. `(A1.1)` for $m = -1$ ($a \ne 0$): $i_{-1}(x; a) = \ln |r + x|$. -/
theorem integralI_neg_one (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (-1) x a = Real.log |rAux x a + x| := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  simp only [integralI, ha, ↓reduceIte]

/-- Eq. `(A1.1)` for $m = -2$ ($a \ne 0$): $i_{-2}(x; a) = \frac{1}{a} \arctan \frac{x}{a}$. -/
theorem integralI_neg_two (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (-2) x a = (1 / a) * Real.arctan (x / a) := by
  rw [show (-2 : ℤ) = Int.negSucc 1 from rfl]
  simp only [integralI, ha, ↓reduceIte]

/-- Eq. `(A1.1)` for $m = -3$ ($a \ne 0$): $i_{-3}(x; a) = \frac{x}{a^2 r}$. -/
theorem integralI_neg_three (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (-3) x a = x / (a ^ 2 * rAux x a) := by
  rw [show (-3 : ℤ) = Int.negSucc 2 from rfl]
  simp only [integralI, ha, ↓reduceIte]

/-- Eq. `(A1.3)` for $m = -1$ ($a \ne 0$): $i_1(x; a) = \frac{x r + a^2 i_{-1}(x; a)}{2}$. -/
theorem integralI_one (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI 1 x a = (x * rAux x a + a ^ 2 * integralI (-1) x a) / 2 := by
  rw [integralI_neg_one x ha]
  simp [integralI, ha, integralINat]

/-- Two-step recurrence Eq. `(A1.3)`:
$i_{m+2}(x; a) = \frac{x r^{m+2}}{m+3} + \frac{m+2}{m+3} a^2 i_m(x; a)$ for all $m \ne -3$
and $a \ne 0$. -/
theorem integralI_add_two {m : ℤ} (hm : m ≠ -3) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (m + 2) x a =
      x * rAux x a ^ (m + 2) / ((m : ℝ) + 3) +
        ((m : ℝ) + 2) / ((m : ℝ) + 3) * a ^ 2 * integralI m x a := by
  cases m with
  | ofNat n =>
    have hnat : integralI ((n + 2 : ℕ) : ℤ) x a =
        (x * rAux x a ^ ((n + 2 : ℕ) : ℤ) +
          ((n : ℝ) + 2) * a ^ 2 * integralINat x a n) / ((n : ℝ) + 3) := by
      simp [integralI, ha, integralINat]
    have hm2 : (Int.ofNat n + 2) = ((n + 2 : ℕ) : ℤ) := rfl
    have hmn : integralI (Int.ofNat n) x a = integralINat x a n := by simp [integralI, ha]
    have hne : ((n : ℝ) + 3) ≠ 0 := by positivity
    have hcast : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) := rfl
    rw [hm2, hnat, hmn, hcast]
    simp only [Nat.cast_add, Nat.cast_ofNat] at *
    field_simp
  | negSucc k =>
    rcases k with _ | _ | _ | k'
    · have h1 : Int.negSucc 0 + 2 = (1 : ℤ) := rfl
      have h2 : Int.negSucc 0 = (-1 : ℤ) := rfl
      rw [h1, h2, integralI_one x ha]
      simp only [Int.cast_neg, Int.cast_one, zpow_one]
      ring
    · have h0 : Int.negSucc 1 + 2 = (0 : ℤ) := rfl
      have h2 : Int.negSucc 1 = (-2 : ℤ) := rfl
      rw [h0, h2, integralI_zero, integralI_neg_two x ha]
      simp only [Int.cast_neg, Int.cast_ofNat, zpow_zero]
      ring
    · exact absurd rfl hm
    · have hm_eq : Int.negSucc (k' + 3) = -((k' + 4 : ℕ) : ℤ) := rfl
      have hne1 : ((Int.negSucc (k' + 3) : ℤ) : ℝ) + 3 ≠ 0 := by
        rw [hm_eq]; push_cast; linarith
      have hne2 : ((Int.negSucc (k' + 3) : ℤ) : ℝ) + 2 ≠ 0 := by
        rw [hm_eq]; push_cast; linarith
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have hstep : integralI (Int.negSucc (k' + 3)) x a =
          ((((Int.negSucc (k' + 3) : ℤ) : ℝ) + 3) * integralI (Int.negSucc (k' + 3) + 2) x a -
            x * rAux x a ^ (Int.negSucc (k' + 3) + 2)) /
          ((((Int.negSucc (k' + 3) : ℤ) : ℝ) + 2) * a ^ 2) := by
        cases k' with
        | zero =>
          have h1 : Int.negSucc 3 + 2 = (-2 : ℤ) := rfl
          rw [h1, integralI_neg_two x ha]
          simp only [integralI, ha, ↓reduceIte, integralINeg]
          rfl
        | succ k'' =>
          have hlhs : integralI (Int.negSucc (k'' + 4)) x a = integralINeg x a (k'' + 3) := by
            simp only [integralI, ha, ↓reduceIte]
          have hrhs : integralI (Int.negSucc (k'' + 4) + 2) x a = integralINeg x a (k'' + 1) := by
            have h2 : Int.negSucc (k'' + 4) + 2 = Int.negSucc (k'' + 2) := by omega
            rw [h2]
            simp only [integralI, ha, ↓reduceIte]
            cases k'' <;> rfl
          have hcast : ((Int.negSucc (k'' + 4) : ℤ) : ℝ) = ((-((k'' + 5 : ℕ) : ℤ) : ℤ) : ℝ) :=
            rfl
          rw [hlhs, hrhs, hcast]
          simp only [integralINeg]
          rfl
      rw [hstep]
      field_simp
      ring

/-- Derivative of $i_0(x; a)$ is $r(x, a)^0 = 1$. -/
theorem hasDerivAt_integralI_zero (x a : ℝ) :
    HasDerivAt (fun t ↦ integralI 0 t a) (rAux x a ^ (0 : ℤ)) x := by
  have hfun : (fun t ↦ integralI 0 t a) = id := funext (fun t ↦ integralI_zero t a)
  rw [hfun, zpow_zero]
  exact hasDerivAt_id x

/-- Derivative of $i_{-1}(x; a)$ is $r(x, a)^{-1}$ for $a \ne 0$. -/
theorem hasDerivAt_integralI_neg_one (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ integralI (-1) t a) (rAux x a ^ (-1 : ℤ)) x := by
  have hfun : (fun t ↦ integralI (-1) t a) = fun t ↦ Real.log (rAux t a + t) := by
    ext t
    rw [integralI_neg_one t ha, Real.log_abs]
  rw [hfun]
  have hne : rAux x a + x ≠ 0 := rAux_add_self_ne_zero_of_ne_zero x ha
  have hr_ne : rAux x a ≠ 0 := rAux_ne_zero_of_ne_zero ha
  have hsum : HasDerivAt (fun t ↦ rAux t a + t) (x / rAux x a + 1) x :=
    (hasDerivAt_rAux x ha).add (hasDerivAt_id x)
  refine (hsum.log hne).congr_deriv ?_
  rw [zpow_neg_one]
  field_simp
  ring

/-- Derivative of $i_{-2}(x; a)$ is $r(x, a)^{-2}$ for $a \ne 0$. -/
theorem hasDerivAt_integralI_neg_two (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ integralI (-2) t a) (rAux x a ^ (-2 : ℤ)) x := by
  have hfun : (fun t ↦ integralI (-2) t a) = fun t ↦ (1 / a) * Real.arctan (t / a) :=
    funext (fun t ↦ integralI_neg_two t ha)
  rw [hfun]
  have hdiv : HasDerivAt (fun t ↦ t / a) (1 / a) x := (hasDerivAt_id x).div_const a
  have harc := HasDerivAt.comp x (Real.hasDerivAt_arctan (x / a)) hdiv
  have hmul := harc.const_mul (1 / a)
  refine hmul.congr_deriv ?_
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, rAux_sq]
  field_simp
  ring

/-- Derivative of $i_{-3}(x; a)$ is $r(x, a)^{-3}$ for $a \ne 0$. -/
theorem hasDerivAt_integralI_neg_three (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ integralI (-3) t a) (rAux x a ^ (-3 : ℤ)) x := by
  have hfun : (fun t ↦ integralI (-3) t a) = fun t ↦ t / (a ^ 2 * rAux t a) :=
    funext (fun t ↦ integralI_neg_three t ha)
  rw [hfun]
  have hr_ne : rAux x a ≠ 0 := rAux_ne_zero_of_ne_zero ha
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hden : HasDerivAt (fun t ↦ a ^ 2 * rAux t a) (a ^ 2 * (x / rAux x a)) x :=
    (hasDerivAt_rAux x ha).const_mul (a ^ 2)
  have hquot := (hasDerivAt_id x).div hden (mul_ne_zero ha2_ne hr_ne)
  refine hquot.congr_deriv ?_
  have hr2 : rAux x a ^ 2 = x ^ 2 + a ^ 2 := rAux_sq x a
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
  have hpos : rAux x a ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
  simp only [id]
  field_simp
  rw [hr2]
  ring

/-- Product-rule step Eq. `(A1.2)`:
$\frac{d}{dx}\bigl(x \, r(x, a)^{m+2}\bigr) = (m + 3) r(x, a)^{m+2} - (m + 2) a^2 r(x, a)^m$. -/
theorem hasDerivAt_mul_rAux_zpow (m : ℤ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ t * rAux t a ^ (m + 2))
      (((m : ℝ) + 3) * rAux x a ^ (m + 2) - ((m : ℝ) + 2) * a ^ 2 * rAux x a ^ m) x := by
  have hr_ne : rAux x a ≠ 0 := rAux_ne_zero_of_ne_zero ha
  have hprod := (hasDerivAt_id x).mul (hasDerivAt_rAux_zpow (m + 2) x ha)
  refine hprod.congr_deriv ?_
  have hsub : m + 2 - 2 = m := by ring
  have hsplit : rAux x a ^ (m + 2) = rAux x a ^ m * (x ^ 2 + a ^ 2) := by
    rw [zpow_add₀ hr_ne, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, rAux_sq]
  rw [hsub]
  simp only [id, Int.cast_add, Int.cast_ofNat]
  calc
    1 * rAux x a ^ (m + 2) + x * (((m : ℝ) + 2) * x * rAux x a ^ m)
        = rAux x a ^ m * (x ^ 2 + a ^ 2) + x * (((m : ℝ) + 2) * x * rAux x a ^ m) := by
          rw [hsplit, one_mul]
    _ = ((m : ℝ) + 3) * (rAux x a ^ m * (x ^ 2 + a ^ 2)) -
          ((m : ℝ) + 2) * a ^ 2 * rAux x a ^ m := by ring
    _ = ((m : ℝ) + 3) * rAux x a ^ (m + 2) - ((m : ℝ) + 2) * a ^ 2 * rAux x a ^ m := by
          rw [← hsplit]

/-- Fundamental Theorem of Calculus derivative $\frac{d}{dx} i_m(x; a) = r(x, a)^m$
for every integer $m \in \mathbb{Z}$ and $a \ne 0$. -/
theorem hasDerivAt_integralI (m : ℤ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t ↦ integralI m t a) (rAux x a ^ m) x := by
  cases m with
  | ofNat n =>
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      rcases n with _ | _ | n'
      · exact hasDerivAt_integralI_zero x a
      · have hfun : (fun t ↦ integralI (Int.ofNat 1) t a) =
            fun t ↦ (t * rAux t a ^ (1 : ℤ) + a ^ 2 * integralI (-1) t a) / 2 := by
          ext t
          rw [zpow_one]
          exact integralI_one t ha
        rw [hfun]
        have hm1 : (-1 : ℤ) + 2 = 1 := rfl
        have h1 := hasDerivAt_mul_rAux_zpow (-1) x ha
        rw [hm1] at h1
        have h2 := (hasDerivAt_integralI_neg_one x ha).const_mul (a ^ 2)
        have h3 := (h1.add h2).div_const 2
        refine h3.congr_deriv ?_
        simp only [Int.cast_neg, Int.cast_one, Int.ofNat_eq_natCast]
        ring
      · have hm : ((n' : ℤ)) ≠ -3 := by omega
        have hfun : (fun t ↦ integralI (Int.ofNat (n' + 2)) t a) =
            fun t ↦ t * rAux t a ^ ((n' : ℤ) + 2) / (((n' : ℤ) : ℝ) + 3) +
              (((n' : ℤ) : ℝ) + 2) / (((n' : ℤ) : ℝ) + 3) * a ^ 2 *
                integralI (Int.ofNat n') t a := by
          ext t
          have h := integralI_add_two hm t ha
          rwa [show ((n' : ℤ) + 2) = Int.ofNat (n' + 2) by rfl] at h
        rw [hfun]
        have h1 := (hasDerivAt_mul_rAux_zpow (n' : ℤ) x ha).div_const (((n' : ℤ) : ℝ) + 3)
        have h2 := (ih n' (by omega) x).const_mul
          ((((n' : ℤ) : ℝ) + 2) / (((n' : ℤ) : ℝ) + 3) * a ^ 2)
        have h3 := h1.add h2
        have hne : (((n' : ℤ) : ℝ) + 3) ≠ 0 := by positivity
        refine h3.congr_deriv ?_
        rw [show Int.ofNat (n' + 2) = (n' : ℤ) + 2 by rfl]
        simp only [Int.ofNat_eq_natCast]
        field_simp
        ring
  | negSucc k =>
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      rcases k with _ | _ | _ | k'
      · exact hasDerivAt_integralI_neg_one x ha
      · exact hasDerivAt_integralI_neg_two x ha
      · exact hasDerivAt_integralI_neg_three x ha
      · let m : ℤ := Int.negSucc (k' + 3)
        have hm_eq : m = -((k' + 4 : ℕ) : ℤ) := rfl
        have hm_ne : m ≠ -3 := by rw [hm_eq]; omega
        have hm2_nonneg : ((m : ℝ) + 2) ≠ 0 := by rw [hm_eq]; push_cast; linarith
        have hm3_nonneg : ((m : ℝ) + 3) ≠ 0 := by rw [hm_eq]; push_cast; linarith
        have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
        have hfun : (fun t ↦ integralI m t a) =
            fun t ↦ ((((m : ℝ) + 3) * integralI (m + 2) t a - t * rAux t a ^ (m + 2)) /
              (((m : ℝ) + 2) * a ^ 2)) := by
          ext t
          have h := integralI_add_two hm_ne t ha
          field_simp at h
          rw [eq_div_iff (mul_ne_zero hm2_nonneg ha2)]
          linear_combination -h
        rw [hfun]
        have hm2_eq : m + 2 = Int.negSucc (k' + 1) := by dsimp [m]; omega
        have hih : HasDerivAt (fun t ↦ integralI (m + 2) t a) (rAux x a ^ (m + 2)) x := by
          rw [hm2_eq]
          exact ih (k' + 1) (by omega) x
        have h1 := hih.const_mul ((m : ℝ) + 3)
        have h2 := hasDerivAt_mul_rAux_zpow m x ha
        have h3 := (h1.sub h2).div_const (((m : ℝ) + 2) * a ^ 2)
        refine h3.congr_deriv ?_
        change (((m : ℝ) + 3) * rAux x a ^ (m + 2) -
          (((m : ℝ) + 3) * rAux x a ^ (m + 2) - ((m : ℝ) + 2) * a ^ 2 * rAux x a ^ m)) /
          (((m : ℝ) + 2) * a ^ 2) = rAux x a ^ m
        field_simp
        ring

/-- Definite interval integral $\int_{x_1}^{x_2} r(x, a)^m \, dx = i_m(x_2; a) - i_m(x_1; a)$
for all $m \in \mathbb{Z}$ and $a \ne 0$. -/
theorem intervalIntegral_rAux_zpow (m : ℤ) (x₁ x₂ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∫ t in x₁..x₂, rAux t a ^ m = integralI m x₂ a - integralI m x₁ a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_integralI m t ha) ?_
  have hcont : Continuous (fun t ↦ rAux t a ^ m) :=
    (continuous_rAux a).zpow₀ m (fun t ↦ Or.inl (rAux_ne_zero_of_ne_zero ha))
  exact hcont.intervalIntegrable x₁ x₂

/-- Even-index closed form Eq. `(A2)` in binomial coefficient form:
$i_{2n}(x; a) = \sum_{l=0}^n \binom{n}{l} \frac{a^{2(n-l)} x^{2l+1}}{2l + 1}$. -/
theorem integralI_two_mul_choose (n : ℕ) (x a : ℝ) :
    integralI (2 * (n : ℤ)) x a =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℝ) * a ^ (2 * (n - l)) * x ^ (2 * l + 1) / (2 * (l : ℝ) + 1) := by
  by_cases ha : a = 0
  · subst ha
    have hm : (2 * (n : ℤ)) ≠ -1 := by omega
    rw [integralI_zero_of_ne_neg_one hm]
    rw [Finset.sum_eq_single n]
    · simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul]
      have habs : |x| ^ (2 * (n : ℤ)) = x ^ (2 * n) := by
        rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast, pow_mul, sq_abs,
          ← pow_mul]
      rw [habs]
      push_cast
      ring
    · intro l hl hne
      have hlt : l < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne
      have hpos : 2 * (n - l) ≠ 0 := by omega
      simp [zero_pow hpos]
    · simp
  · induction n with
    | zero =>
      simp [integralI_zero]
    | succ n ih =>
      have hm_ne : (2 * (n : ℤ)) ≠ -3 := by omega
      have hstep := integralI_add_two hm_ne x ha
      rw [show (2 * ((n + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 2 by omega, hstep, ih]
      have hr_pow : rAux x a ^ (2 * (n : ℤ) + 2) = (x ^ 2 + a ^ 2) ^ (n + 1) := by
        rw [show (2 * (n : ℤ) + 2) = ((2 * (n + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul,
          rAux_sq]
      rw [hr_pow, add_pow]
      push_cast
      have hbin : (x * ∑ m ∈ Finset.range (n + 1 + 1),
          (x ^ 2) ^ m * (a ^ 2) ^ (n + 1 - m) * (Nat.choose (n + 1) m : ℝ)) /
            (2 * (n : ℝ) + 3) =
          ∑ l ∈ Finset.range (n + 1 + 1),
            (Nat.choose (n + 1) l : ℝ) * a ^ (2 * (n + 1 - l)) * x ^ (2 * l + 1) /
              (2 * (n : ℝ) + 3) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun l _ ↦ ?_)
        rw [← pow_mul, ← pow_mul]
        ring
      have hind : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3) * a ^ 2 *
          (∑ l ∈ Finset.range (n + 1),
            (Nat.choose n l : ℝ) * a ^ (2 * (n - l)) * x ^ (2 * l + 1) / (2 * (l : ℝ) + 1)) =
          ∑ l ∈ Finset.range (n + 1),
            ((2 * (n : ℝ) + 2) / ((2 * (n : ℝ) + 3) * (2 * (l : ℝ) + 1)) *
              (Nat.choose n l : ℝ) * a ^ (2 * (n + 1 - l)) * x ^ (2 * l + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l hl ↦ ?_)
        have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hsub : 2 * (n + 1 - l) = 2 + 2 * (n - l) := by omega
        have h2n3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
        have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        rw [hsub, pow_add]
        field_simp [h2n3, h2l1]
        ring
      rw [hbin, hind]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ (n := n + 1)]
      conv_rhs =>
        rw [Finset.sum_range_succ (n := n + 1)]
      have htop : (Nat.choose (n + 1) (n + 1) : ℝ) * a ^ (2 * (n + 1 - (n + 1))) *
            x ^ (2 * (n + 1) + 1) / (2 * (n : ℝ) + 3) =
          (Nat.choose (n + 1) (n + 1) : ℝ) * a ^ (2 * (n + 1 - (n + 1))) *
            x ^ (2 * (n + 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [htop]
      have hreassoc : ∀ A B C : ℝ, (A + B) + C = (A + C) + B := fun A B C ↦ by ring
      rw [hreassoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l hl ↦ ?_)
      have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hchoose_nat : Nat.choose (n + 1) l * (n + 1 - l) = (n + 1) * Nat.choose n l := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show l ≤ n + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial hle
        have h3 : (n + 1 - l).factorial = (n + 1 - l) * (n - l).factorial := by
          rw [show n + 1 - l = (n - l) + 1 by omega, Nat.factorial_succ]
        rw [h3] at h1
        have hpos : 0 < l.factorial * (n - l).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have heq : (Nat.choose (n + 1) l * (n + 1 - l)) * (l.factorial * (n - l).factorial) =
            ((n + 1) * Nat.choose n l) * (l.factorial * (n - l).factorial) := by
          calc
            (Nat.choose (n + 1) l * (n + 1 - l)) * (l.factorial * (n - l).factorial)
                = Nat.choose (n + 1) l * l.factorial * ((n + 1 - l) * (n - l).factorial) := by
                  ring
            _ = (n + 1).factorial := h1
            _ = (n + 1) * n.factorial := Nat.factorial_succ n
            _ = (n + 1) * (Nat.choose n l * l.factorial * (n - l).factorial) := by rw [← h2]
            _ = ((n + 1) * Nat.choose n l) * (l.factorial * (n - l).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      have hchoose : (Nat.choose (n + 1) l : ℝ) * ((n + 1 - l : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n l : ℝ) := by
        exact_mod_cast hchoose_nat
      have hsub_cast : ((n + 1 - l : ℕ) : ℝ) = (n : ℝ) + 1 - (l : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hsub_ne : (n : ℝ) + 1 - (l : ℝ) ≠ 0 := by
        linarith [show (l : ℝ) ≤ (n : ℝ) by exact_mod_cast hle]
      have h2n3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      have hrel : (Nat.choose (n + 1) l : ℝ) =
          ((n : ℝ) + 1) / ((n : ℝ) + 1 - (l : ℝ)) * (Nat.choose n l : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hsub_ne]
        calc
          (Nat.choose (n + 1) l : ℝ) * ((n : ℝ) + 1 - (l : ℝ))
              = (Nat.choose (n + 1) l : ℝ) * ((n + 1 - l : ℕ) : ℝ) := by rw [hsub_cast]
          _ = ((n + 1 : ℕ) : ℝ) * (Nat.choose n l : ℝ) := hchoose
          _ = ((n : ℝ) + 1) * (Nat.choose n l : ℝ) := by push_cast; ring
      rw [hrel]
      field_simp [h2n3, h2l1]
      ring

/-- Even-index closed form Eq. `(A2)` written explicitly with factorials:
$i_{2n}(x; a) = \sum_{l=0}^n \frac{n! \, a^{2(n-l)} x^{2l+1}}{l! (n - l)! (2l + 1)}$. -/
theorem integralI_two_mul (n : ℕ) (x a : ℝ) :
    integralI (2 * (n : ℤ)) x a =
      ∑ l ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) * a ^ (2 * (n - l)) * x ^ (2 * l + 1)) /
          ((l.factorial : ℝ) * ((n - l).factorial : ℝ) * (2 * (l : ℝ) + 1)) := by
  rw [integralI_two_mul_choose]
  refine Finset.sum_congr rfl (fun l hl ↦ ?_)
  have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (Nat.choose n l : ℝ) * ((l.factorial : ℝ) * ((n - l).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfac_ne : (l.factorial : ℝ) * ((n - l).factorial : ℝ) ≠ 0 := by positivity
  have h2l_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hfac_ne h2l_ne)]
  calc
    (Nat.choose n l : ℝ) * a ^ (2 * (n - l)) * x ^ (2 * l + 1) / (2 * (l : ℝ) + 1) *
        ((l.factorial : ℝ) * ((n - l).factorial : ℝ) * (2 * (l : ℝ) + 1))
        = ((Nat.choose n l : ℝ) * ((l.factorial : ℝ) * ((n - l).factorial : ℝ))) *
            a ^ (2 * (n - l)) * x ^ (2 * l + 1) := by field_simp
    _ = (n.factorial : ℝ) * a ^ (2 * (n - l)) * x ^ (2 * l + 1) := by rw [hch]

/-- Odd-index recurrence Eq. `(A5)`:
$i_{2n+1}(x; a) = \frac{1}{2n+2}\bigl[x r^{2n+1} + (2n + 1) a^2 i_{2n-1}(x; a)\bigr]$
for $a \ne 0$. -/
theorem integralI_two_mul_add_one_rec (n : ℕ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (2 * (n : ℤ) + 1) x a =
      (1 / (2 * (n : ℝ) + 2)) *
        (x * rAux x a ^ (2 * n + 1) +
          (2 * (n : ℝ) + 1) * a ^ 2 * integralI (2 * (n : ℤ) - 1) x a) := by
  have hm_ne : (2 * (n : ℤ) - 1) ≠ -3 := by omega
  have hstep := integralI_add_two hm_ne x ha
  have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  rw [show (2 * (n : ℤ) - 1 + 2) = 2 * (n : ℤ) + 1 by omega] at hstep
  rw [hstep, show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast
  have h3 : (2 * (n : ℝ) - 1 + 3) = 2 * (n : ℝ) + 2 := by ring
  have h2 : (2 * (n : ℝ) - 1 + 2) = 2 * (n : ℝ) + 1 := by ring
  rw [h3, h2]
  field_simp

/-- Odd-index closed form Eq. `(A6)`:
$i_{2n+1}(x; a) = x \sum_{l=0}^n \frac{2^{2l} (2n+2)! (l!)^2}{2^{2n+2} (2l+1)! [(n+1)!]^2}
r^{2l+1} a^{2(n-l)} + \frac{(2n+2)!}{2^{2n+2} [(n+1)!]^2} a^{2n+2} \ln |r + x|$
for $a \ne 0$. -/
theorem integralI_two_mul_add_one (n : ℕ) (x : ℝ) {a : ℝ} (ha : a ≠ 0) :
    integralI (2 * (n : ℤ) + 1) x a =
      x * ∑ l ∈ Finset.range (n + 1),
        (((2 : ℝ) ^ (2 * l) * ((2 * n + 2).factorial : ℝ) * ((l.factorial : ℝ) ^ 2)) /
          ((2 : ℝ) ^ (2 * n + 2) * ((2 * l + 1).factorial : ℝ) *
            (((n + 1).factorial : ℝ) ^ 2)) *
          rAux x a ^ (2 * l + 1) * a ^ (2 * (n - l))) +
      (((2 * n + 2).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * n + 2) * (((n + 1).factorial : ℝ) ^ 2))) *
        a ^ (2 * n + 2) * Real.log |rAux x a + x| := by
  induction n with
  | zero =>
    have h1 : integralI (2 * ((0 : ℕ) : ℤ) + 1) x a = integralI 1 x a := rfl
    rw [h1, integralI_one x ha, integralI_neg_one x ha, Finset.sum_range_one]
    norm_num
    ring
  | succ n ih =>
    rw [integralI_two_mul_add_one_rec (n + 1) x ha,
      show 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 by omega, ih]
    have hfac_n : ((2 * (n + 1) + 2).factorial : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ) := by
      have h1 : 2 * (n + 1) + 2 = (2 * n + 3) + 1 := by omega
      have h2 : 2 * n + 3 = (2 * n + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      push_cast
      ring
    have hfac_d : (((n + 1 + 1).factorial : ℝ)) =
        ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      have h1 : n + 1 + 1 = (n + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast
      ring
    have hpow2 : (2 : ℝ) ^ (2 * (n + 1) + 2) = 4 * (2 : ℝ) ^ (2 * n + 2) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]
      norm_num
      ring
    rw [Finset.sum_range_succ (n := n + 1)]
    have htop :
        (((2 : ℝ) ^ (2 * (n + 1)) * ((2 * (n + 1) + 2).factorial : ℝ) *
            (((n + 1).factorial : ℝ) ^ 2)) /
          ((2 : ℝ) ^ (2 * (n + 1) + 2) * ((2 * (n + 1) + 1).factorial : ℝ) *
            (((n + 1 + 1).factorial : ℝ) ^ 2)) *
          rAux x a ^ (2 * (n + 1) + 1) * a ^ (2 * (n + 1 - (n + 1)))) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 2)) * rAux x a ^ (2 * (n + 1) + 1) := by
      have h2n3 : ((2 * (n + 1) + 1).factorial : ℝ) =
          ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have hpow2' : (2 : ℝ) ^ (2 * (n + 1) + 2) = 4 * (2 : ℝ) ^ (2 * (n + 1)) := by
        rw [pow_add]
        norm_num
        ring
      rw [hfac_n, hfac_d, h2n3, hpow2']
      simp only [Nat.sub_self]
      have hne : (2 : ℝ) ^ (2 * (n + 1)) * ((2 * n + 3 : ℕ) : ℝ) *
          ((2 * n + 2).factorial : ℝ) * (((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ^ 2 *
          (2 * ((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [htop]
    have hsum_eq :
        ∑ l ∈ Finset.range (n + 1),
          (((2 : ℝ) ^ (2 * l) * ((2 * (n + 1) + 2).factorial : ℝ) * ((l.factorial : ℝ) ^ 2)) /
            ((2 : ℝ) ^ (2 * (n + 1) + 2) * ((2 * l + 1).factorial : ℝ) *
              (((n + 1 + 1).factorial : ℝ) ^ 2)) *
            rAux x a ^ (2 * l + 1) * a ^ (2 * (n + 1 - l))) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 2)) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * a ^ 2) *
          ∑ l ∈ Finset.range (n + 1),
            (((2 : ℝ) ^ (2 * l) * ((2 * n + 2).factorial : ℝ) * ((l.factorial : ℝ) ^ 2)) /
              ((2 : ℝ) ^ (2 * n + 2) * ((2 * l + 1).factorial : ℝ) *
                (((n + 1).factorial : ℝ) ^ 2)) *
              rAux x a ^ (2 * l + 1) * a ^ (2 * (n - l))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l hl ↦ ?_)
      have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsub : 2 * (n + 1 - l) = 2 + 2 * (n - l) := by omega
      rw [hfac_n, hfac_d, hpow2, hsub, pow_add]
      have hne : (2 : ℝ) ^ (2 * n + 2) * ((2 * l + 1).factorial : ℝ) *
          (((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ^ 2 *
          (2 * ((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    have hlog_eq :
        (((2 * (n + 1) + 2).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * (n + 1) + 2) * (((n + 1 + 1).factorial : ℝ) ^ 2))) *
          a ^ (2 * (n + 1) + 2) =
        (1 / (2 * ((n + 1 : ℕ) : ℝ) + 2)) * ((2 * ((n + 1 : ℕ) : ℝ) + 1) * a ^ 2) *
          (((2 * n + 2).factorial : ℝ) /
            ((2 : ℝ) ^ (2 * n + 2) * (((n + 1).factorial : ℝ) ^ 2))) *
          a ^ (2 * n + 2) := by
      rw [hfac_n, hfac_d, hpow2,
        show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add]
      have hne : (2 : ℝ) ^ (2 * n + 2) * (((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) ^ 2 *
          (2 * ((n + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [hsum_eq, hlog_eq]
    ring

/-- Derivative of $i_m(x; 0)$ is $|x|^m$ for all $m \in \mathbb{Z}$ and $x \ne 0$ (Eq. `(A6.1)`). -/
theorem hasDerivAt_integralI_zero_of_ne_zero (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ integralI m t 0) (|x| ^ m) x := by
  by_cases hm : m = -1
  · subst hm
    have hfun : (fun t ↦ integralI (-1) t 0) = fun t ↦ (SignType.sign t : ℝ) * Real.log |t| :=
      funext integralI_neg_one_zero
    rw [hfun]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hev : (fun t ↦ (SignType.sign t : ℝ) * Real.log |t|) =ᶠ[nhds x]
          fun t ↦ -Real.log (-t) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        simp [sign_neg ht, abs_of_neg ht]
      have hneg : HasDerivAt (fun t ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have hd := (HasDerivAt.comp x (Real.hasDerivAt_log (neg_ne_zero.mpr hlt.ne)) hneg).neg
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [zpow_neg_one, abs_of_neg hlt]
      ring
    · exact absurd rfl hx
    · have hev : (fun t ↦ (SignType.sign t : ℝ) * Real.log |t|) =ᶠ[nhds x]
          fun t ↦ Real.log t := by
        filter_upwards [eventually_gt_nhds hgt] with t ht
        simp [sign_pos ht, abs_of_pos ht]
      have hd := Real.hasDerivAt_log hgt.ne'
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [zpow_neg_one, abs_of_pos hgt]
  · have hm1 : (m : ℝ) + 1 ≠ 0 := by
      intro h0
      apply hm
      have : (m : ℝ) = (-1 : ℤ) := by push_cast; linarith
      exact Int.cast_injective this
    have hfun : (fun t ↦ integralI m t 0) = fun t ↦ t * |t| ^ m / ((m : ℝ) + 1) :=
      funext (integralI_zero_of_ne_neg_one hm)
    rw [hfun]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hev : (fun t ↦ t * |t| ^ m / ((m : ℝ) + 1)) =ᶠ[nhds x]
          fun t ↦ -((-t) ^ (m + 1) / ((m : ℝ) + 1)) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        rw [abs_of_neg ht, zpow_add_one₀ (neg_ne_zero.mpr ht.ne)]
        ring
      have hneg : HasDerivAt (fun t ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have hp := HasDerivAt.comp x
        (hasDerivAt_zpow (m + 1) (-x) (Or.inl (neg_ne_zero.mpr hlt.ne))) hneg
      have hd := (hp.div_const ((m : ℝ) + 1)).neg
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hlt, add_sub_cancel_right]
      push_cast
      field_simp
    · exact absurd rfl hx
    · have hev : (fun t ↦ t * |t| ^ m / ((m : ℝ) + 1)) =ᶠ[nhds x]
          fun t ↦ t ^ (m + 1) / ((m : ℝ) + 1) := by
        filter_upwards [eventually_gt_nhds hgt] with t ht
        rw [abs_of_pos ht, zpow_add_one₀ ht.ne']
        ring
      have hp := hasDerivAt_zpow (m + 1) x (Or.inl hgt.ne')
      have hd := hp.div_const ((m : ℝ) + 1)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hgt, add_sub_cancel_right]
      push_cast
      field_simp

/-- Derivative of $i_m(x; 0)$ is $|x|^m$ for all $m \ge 0$ and all $x \in \mathbb{R}$
(Eq. `(A6.1)`). -/
theorem hasDerivAt_integralI_zero_of_nonneg {m : ℤ} (hm : 0 ≤ m) (x : ℝ) :
    HasDerivAt (fun t ↦ integralI m t 0) (|x| ^ m) x := by
  by_cases hx : x = 0
  · subst hx
    lift m to ℕ using hm
    have hm_ne : (m : ℤ) ≠ -1 := by omega
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (integralI (m : ℤ) (0 + t) 0 - integralI (m : ℤ) 0 0)) =ᶠ[
        nhdsWithin 0 {0}ᶜ] fun t : ℝ ↦ |t| ^ m / ((m : ℝ) + 1) := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [zero_add]
      simp only [smul_eq_mul, integralI_zero_of_ne_neg_one hm_ne, zero_mul, abs_zero, zero_div,
        sub_zero, zpow_natCast]
      push_cast
      field_simp
    refine Filter.Tendsto.congr' hev.symm ?_
    rcases m with _ | m'
    · simp only [abs_zero, zpow_zero, pow_zero, Nat.cast_zero, zero_add, div_one]
      exact tendsto_const_nhds
    · simp only [abs_zero, zpow_natCast, zero_pow (Nat.succ_ne_zero m')]
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (m' + 1) / (((m' + 1 : ℕ) : ℝ) + 1)) := by
        fun_prop
      have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (hcont.tendsto 0)
      simpa using hlim
  · exact hasDerivAt_integralI_zero_of_ne_zero m hx

end Papers.arxiv_2103_17196
