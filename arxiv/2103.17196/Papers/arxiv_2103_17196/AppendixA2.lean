module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.AppendixA1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.NhdsWithin

/-!
# Elementary Angular-Radial Integrals $k_m(x; y', z')$

Formalizes Appendix A.2 of Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 391–440).

## Main declarations

* `Papers.arxiv_2103_17196.r3D`: three-dimensional distance
  $r(x, y', z') = \sqrt{x^2 + y'^2 + z'^2}$.
* `Papers.arxiv_2103_17196.integralK`: closed-form and recursive antiderivative
  $k_m(x; y', z') = z' \int \frac{r^m}{x^2 + z'^2} \, dx$ for all $m \in \mathbb{Z}$
  (`(B1)`–`(B1.3)`).
* `Papers.arxiv_2103_17196.hasDerivAt_integralK`: Fundamental Theorem of Calculus derivative
  $\frac{d}{dx} k_m(x; y', z') = \frac{z' r(x, y', z')^m}{x^2 + z'^2}$ for all $m \in \mathbb{Z}$
  and $z' \ne 0$.
* `Papers.arxiv_2103_17196.integralK_add_two`: two-step recurrence `(B1.1)`
  $k_{m+2}(x; y', z') = z' i_m(x; \sqrt{y'^2 + z'^2}) + y'^2 k_m(x; y', z')$.
* `Papers.arxiv_2103_17196.integralK_neg_one_eq_sub`: relation `(B1.3)` between $k_{-1}$,
  $k_1$, and $i_{-1}$.
* `Papers.arxiv_2103_17196.abs_mul_integralK_neg_one_le`: uniform bound
  $|y' k_{-1}(x; y', z')| \le \frac{\pi}{2}$ near $y' = z' = 0$.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(B1)`, `(B1.0)`, `(B1.1)`,
  `(B1.2)`, and `(B1.3)`.

## Formalization notes

In Eq. `(B1.1)` (`line 410`), the intermediate integrand prints $\rho^m$ instead of $r^m$
before writing $i_m(x; \sqrt{y'^2 + z'^2})$ on `line 411`. All formal statements use the exact
radial distance $r = \sqrt{x^2 + y'^2 + z'^2}$ of Eqs. `(B1)` and `(B1.1)`.
-/

public section

namespace Papers.arxiv_2103_17196

open Real

/-- Three-dimensional distance $r(x, y', z') = \sqrt{x^2 + y'^2 + z'^2}$ of Eq. `(B1)`. -/
@[expose] noncomputable def r3D (x y' z' : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y' ^ 2 + z' ^ 2)

theorem r3D_def (x y' z' : ℝ) : r3D x y' z' = Real.sqrt (x ^ 2 + y' ^ 2 + z' ^ 2) :=
  rfl

@[simp]
theorem r3D_nonneg (x y' z' : ℝ) : 0 ≤ r3D x y' z' :=
  Real.sqrt_nonneg _

@[simp]
theorem r3D_sq (x y' z' : ℝ) : r3D x y' z' ^ 2 = x ^ 2 + y' ^ 2 + z' ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem r3D_eq_rAux (x y' z' : ℝ) : r3D x y' z' = rAux x (Real.sqrt (y' ^ 2 + z' ^ 2)) := by
  rw [r3D_def, rAux_def, Real.sq_sqrt (by positivity), add_assoc]

theorem r3D_pos_of_z_ne_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) : 0 < r3D x y' z' := by
  rw [r3D_def, Real.sqrt_pos]
  linarith [sq_nonneg x, sq_nonneg y', sq_pos_of_ne_zero hz]

theorem r3D_ne_zero_of_z_ne_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) : r3D x y' z' ≠ 0 :=
  (r3D_pos_of_z_ne_zero x y' hz).ne'

theorem r3D_pos_of_y_ne_zero (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) (z' : ℝ) : 0 < r3D x y' z' := by
  rw [r3D_def, Real.sqrt_pos]
  linarith [sq_nonneg x, sq_pos_of_ne_zero hy, sq_nonneg z']

theorem r3D_zero_y (x z' : ℝ) : r3D x 0 z' = rAux x |z'| := by
  rw [r3D_eq_rAux]
  simp [Real.sqrt_sq_eq_abs]

theorem r3D_add_self_pos_of_z_ne_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    0 < r3D x y' z' + x := by
  have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := by
    rw [ne_eq, Real.sqrt_eq_zero (by positivity)]
    linarith [sq_nonneg y', sq_pos_of_ne_zero hz]
  rw [r3D_eq_rAux]
  exact rAux_add_self_pos_of_ne_zero x ha

theorem r3D_add_self_ne_zero_of_z_ne_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    r3D x y' z' + x ≠ 0 :=
  (r3D_add_self_pos_of_z_ne_zero x y' hz).ne'

theorem continuous_r3D_x (y' z' : ℝ) : Continuous (fun x ↦ r3D x y' z') := by
  have hfun : (fun x ↦ r3D x y' z') = fun x ↦ rAux x (Real.sqrt (y' ^ 2 + z' ^ 2)) :=
    funext (fun x ↦ r3D_eq_rAux x y' z')
  rw [hfun]
  exact continuous_rAux _

theorem hasDerivAt_r3D_x (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ r3D t y' z') (x / r3D x y' z') x := by
  have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := by
    rw [ne_eq, Real.sqrt_eq_zero (by positivity)]
    linarith [sq_nonneg y', sq_pos_of_ne_zero hz]
  have hfun : (fun t ↦ r3D t y' z') = fun t ↦ rAux t (Real.sqrt (y' ^ 2 + z' ^ 2)) :=
    funext (fun t ↦ r3D_eq_rAux t y' z')
  rw [hfun, r3D_eq_rAux]
  exact hasDerivAt_rAux x ha

/-- Helper `sign(z) / |z| = z⁻¹` for $z \ne 0$. -/
private lemma sign_div_abs_eq_inv {z' : ℝ} (hz : z' ≠ 0) :
    (SignType.sign z' : ℝ) / |z'| = z'⁻¹ := by
  rcases lt_trichotomy z' 0 with hlt | rfl | hgt
  · simp [sign_neg hlt, abs_of_neg hlt]
  · exact absurd rfl hz
  · simp [sign_pos hgt, abs_of_pos hgt]

private lemma sign_mul_abs_eq {z' : ℝ} :
    (SignType.sign z' : ℝ) * |z'| = z' := by
  rcases lt_trichotomy z' 0 with hlt | rfl | hgt
  · simp [sign_neg hlt, abs_of_neg hlt]
  · simp
  · simp [sign_pos hgt, abs_of_pos hgt]

/-- Recursive helper for `integralK` on non-negative integer indices $n \ge 0$ when $y' \ne 0$,
implementing Eqs. `(B1.1)` and `(B1.2)`. -/
@[expose] noncomputable def integralKNat (x y' z' : ℝ) : ℕ → ℝ
  | 0 => (SignType.sign z' : ℝ) * Real.arctan (x / |z'|)
  | 1 =>
      y' * (SignType.sign z' : ℝ) * Real.arctan ((y' * x) / (|z'| * r3D x y' z')) +
        z' * Real.log |r3D x y' z' + x|
  | n + 2 =>
      z' * integralI (n : ℤ) x (Real.sqrt (y' ^ 2 + z' ^ 2)) +
        y' ^ 2 * integralKNat x y' z' n

/-- Recursive helper for `integralK` on indices $m \le -2$ via downward recurrence from Eq. `(B1.1)`
when $y' \ne 0$. -/
@[expose] noncomputable def integralKNeg (x y' z' : ℝ) : ℕ → ℝ
  | 0 => (SignType.sign z' : ℝ) * Real.arctan (x / |z'|)
  | 1 => ((SignType.sign z' : ℝ) / y') * Real.arctan ((y' * x) / (|z'| * r3D x y' z'))
  | k + 2 =>
      let m : ℤ := -((k + 2 : ℕ) : ℤ)
      (integralKNeg x y' z' k - z' * integralI m x (Real.sqrt (y' ^ 2 + z' ^ 2))) / y' ^ 2

/-- Antiderivative $k_m(x; y', z') = z' \int \frac{r^m}{x^2 + z'^2} \, dx$ for all
$m \in \mathbb{Z}$, defined by Eqs. `(B1.0)`–`(B1.3)`. -/
@[expose] noncomputable def integralK (m : ℤ) (x y' z' : ℝ) : ℝ :=
  if y' = 0 then
    z' * integralI (m - 2) x |z'|
  else
    match m with
    | Int.ofNat n => integralKNat x y' z' n
    | Int.negSucc 0 =>
        ((SignType.sign z' : ℝ) / y') * Real.arctan ((y' * x) / (|z'| * r3D x y' z'))
    | Int.negSucc (k + 1) => integralKNeg x y' z' (k + 2)

/-- Eq. `(B1.0)`: for $y' = 0$, $k_m(x; 0, z') = z' i_{m-2}(x; |z'|)$. -/
theorem integralK_zero_y (m : ℤ) (x z' : ℝ) :
    integralK m x 0 z' = z' * integralI (m - 2) x |z'| := by
  simp [integralK]

/-- Eq. `(B1.2)` for $m = 0$: $k_0(x; y', z') = \mathrm{sgn}(z') \arctan \frac{x}{|z'|}$
for all $z' \ne 0$ (including $y' = 0$). -/
theorem integralK_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    integralK 0 x y' z' = (SignType.sign z' : ℝ) * Real.arctan (x / |z'|) := by
  by_cases hy : y' = 0
  · subst hy
    have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
    rw [integralK_zero_y, show (0 : ℤ) - 2 = -2 by rfl, integralI_neg_two x habs]
    have hsign : z' * (1 / |z'|) = (SignType.sign z' : ℝ) := by
      rcases lt_trichotomy z' 0 with hlt | rfl | hgt
      · simp [sign_neg hlt, abs_of_neg hlt, mul_inv_cancel₀ hlt.ne]
      · exact absurd rfl hz
      · simp [sign_pos hgt, abs_of_pos hgt, mul_inv_cancel₀ hgt.ne']
    rw [← mul_assoc, hsign]
  · simp [integralK, hy, integralKNat]

/-- Eq. `(B1.2)` for $m = 1$:
$k_1(x; y', z') = y' \mathrm{sgn}(z') \arctan \frac{y' x}{|z'| r} + z' \ln |r + x|$
for all $z' \ne 0$ (including $y' = 0$). -/
theorem integralK_one (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    integralK 1 x y' z' =
      y' * (SignType.sign z' : ℝ) * Real.arctan ((y' * x) / (|z'| * r3D x y' z')) +
        z' * Real.log |r3D x y' z' + x| := by
  by_cases hy : y' = 0
  · subst hy
    have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
    rw [integralK_zero_y, show (1 : ℤ) - 2 = -1 by rfl, integralI_neg_one x habs, r3D_zero_y]
    ring
  · simp [integralK, hy, integralKNat]

/-- Eq. `(B1.3)` explicit formula for $m = -1$ ($y' \ne 0$):
$k_{-1}(x; y', z') = \frac{\mathrm{sgn}(z')}{y'} \arctan \frac{y' x}{|z'| r}$. -/
theorem integralK_neg_one (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) (z' : ℝ) :
    integralK (-1) x y' z' =
      ((SignType.sign z' : ℝ) / y') * Real.arctan ((y' * x) / (|z'| * r3D x y' z')) := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  simp only [integralK, hy, ↓reduceIte]

/-- Eq. `(B1.3)` recurrence relation for $m = -1$ ($y' \ne 0, z' \ne 0$):
$k_{-1}(x; y', z') = \frac{1}{y'^2}\bigl[k_1(x; y', z') -
z' i_{-1}(x; \sqrt{y'^2 + z'^2})\bigr]$. -/
theorem integralK_neg_one_eq_sub (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) {z' : ℝ} (hz : z' ≠ 0) :
    integralK (-1) x y' z' =
      (1 / y' ^ 2) *
        (integralK 1 x y' z' - z' * integralI (-1) x (Real.sqrt (y' ^ 2 + z' ^ 2))) := by
  have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := by
    rw [ne_eq, Real.sqrt_eq_zero (by positivity)]
    linarith [sq_pos_of_ne_zero hy, sq_nonneg z']
  rw [integralK_neg_one x hy z', integralK_one x y' hz, integralI_neg_one x ha, ← r3D_eq_rAux]
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy
  field_simp
  ring

/-- Two-step recurrence Eq. `(B1.1)`:
$k_{m+2}(x; y', z') = z' i_m(x; \sqrt{y'^2 + z'^2}) + y'^2 k_m(x; y', z')$
for all $m \in \mathbb{Z}$, $x, y' \in \mathbb{R}$, and $z' \ne 0$. -/
theorem integralK_add_two (m : ℤ) (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    integralK (m + 2) x y' z' =
      z' * integralI m x (Real.sqrt (y' ^ 2 + z' ^ 2)) + y' ^ 2 * integralK m x y' z' := by
  by_cases hy : y' = 0
  · subst hy
    simp [integralK_zero_y, Real.sqrt_sq_eq_abs, show m + 2 - 2 = m by ring]
  · cases m with
    | ofNat n =>
      have hm2 : (Int.ofNat n + 2) = Int.ofNat (n + 2) := rfl
      rw [hm2]
      simp [integralK, hy, integralKNat]
    | negSucc k =>
      rcases k with _ | k'
      · have h1 : Int.negSucc 0 + 2 = (1 : ℤ) := rfl
        have h0 : Int.negSucc 0 = (-1 : ℤ) := rfl
        rw [h1, h0]
        have hsub := integralK_neg_one_eq_sub x hy hz
        have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy
        field_simp at hsub
        linear_combination -hsub
      · have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy
        have hlhs : integralK (Int.negSucc (k' + 1)) x y' z' =
            integralKNeg x y' z' (k' + 2) := by
          simp only [integralK, hy, ↓reduceIte]
        have hrhs : integralK (Int.negSucc (k' + 1) + 2) x y' z' =
            integralKNeg x y' z' k' := by
          cases k' with
          | zero =>
            have h2 : Int.negSucc 1 + 2 = (0 : ℤ) := rfl
            rw [h2, integralK_zero x y' hz]
            simp only [integralKNeg]
          | succ k'' =>
            have h2 : Int.negSucc (k'' + 2) + 2 = Int.negSucc k'' := by omega
            rw [h2]
            cases k'' with
            | zero =>
              rw [show Int.negSucc 0 = (-1 : ℤ) from rfl, integralK_neg_one x hy z']
              simp only [integralKNeg]
            | succ k''' =>
              simp only [integralK, hy, ↓reduceIte]
        have hm_eq : (Int.negSucc (k' + 1) : ℤ) = -((k' + 2 : ℕ) : ℤ) := rfl
        rw [hlhs, hrhs]
        simp only [integralKNeg]
        rw [← hm_eq]
        field_simp
        ring

/-- Derivative of $k_0(x; y', z')$ is $\frac{z'}{x^2 + z'^2}$ for $z' \ne 0$. -/
theorem hasDerivAt_integralK_zero (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ integralK 0 t y' z') (z' * r3D x y' z' ^ (0 : ℤ) / (x ^ 2 + z' ^ 2)) x := by
  have hfun : (fun t ↦ integralK 0 t y' z') =
      fun t ↦ (SignType.sign z' : ℝ) * Real.arctan (t / |z'|) :=
    funext (fun t ↦ integralK_zero t y' hz)
  rw [hfun, zpow_zero, mul_one]
  have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
  have hdiv : HasDerivAt (fun t ↦ t / |z'|) (1 / |z'|) x := (hasDerivAt_id x).div_const |z'|
  have harc := HasDerivAt.comp x (Real.hasDerivAt_arctan (x / |z'|)) hdiv
  have hmul := harc.const_mul (SignType.sign z' : ℝ)
  refine hmul.congr_deriv ?_
  have hsign := sign_div_abs_eq_inv hz
  have hden : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
  calc
    (SignType.sign z' : ℝ) * (1 / (1 + (x / |z'|) ^ 2) * (1 / |z'|))
        = ((SignType.sign z' : ℝ) / |z'|) * (1 / (1 + x ^ 2 / |z'| ^ 2)) := by ring
    _ = z'⁻¹ * (1 / (1 + x ^ 2 / |z'| ^ 2)) := by rw [hsign]
    _ = z' / (x ^ 2 + z' ^ 2) := by
          rw [sq_abs]
          field_simp
          ring

/-- Helper derivative for the arctangent term in $k_1$ and $k_{-1}$:
$\frac{d}{dx} \arctan \frac{y' x}{|z'| r(x, y', z')} = \frac{y' |z'|}{(x^2 + z'^2) r(x, y', z')}$
when $z' \ne 0$. -/
theorem hasDerivAt_arctan_y_mul_x_div_abs_z_mul_r3D (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan ((y' * t) / (|z'| * r3D t y' z')))
      ((y' * |z'|) / ((x ^ 2 + z' ^ 2) * r3D x y' z')) x := by
  have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
  have hr_ne : r3D x y' z' ≠ 0 := r3D_ne_zero_of_z_ne_zero x y' hz
  have hden_ne : |z'| * r3D x y' z' ≠ 0 := mul_ne_zero habs hr_ne
  have hnum : HasDerivAt (fun t ↦ y' * t) y' x := by
    simpa using (hasDerivAt_id x).const_mul y'
  have hden : HasDerivAt (fun t ↦ |z'| * r3D t y' z') (|z'| * (x / r3D x y' z')) x :=
    (hasDerivAt_r3D_x x y' hz).const_mul |z'|
  have hquot := hnum.div hden hden_ne
  have harc := HasDerivAt.comp x (Real.hasDerivAt_arctan ((y' * x) / (|z'| * r3D x y' z'))) hquot
  refine harc.congr_deriv ?_
  have hr2 : r3D x y' z' ^ 2 = x ^ 2 + y' ^ 2 + z' ^ 2 := r3D_sq x y' z'
  have h1 : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
  rw [div_pow, mul_pow]
  field_simp
  rw [hr2, sq_abs]
  ring

/-- Derivative of $k_1(x; y', z')$ is $\frac{z' r(x, y', z')}{x^2 + z'^2}$ for $z' \ne 0$. -/
theorem hasDerivAt_integralK_one (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ integralK 1 t y' z')
      (z' * r3D x y' z' ^ (1 : ℤ) / (x ^ 2 + z' ^ 2)) x := by
  have hfun : (fun t ↦ integralK 1 t y' z') =
      fun t ↦ y' * (SignType.sign z' : ℝ) * Real.arctan ((y' * t) / (|z'| * r3D t y' z')) +
        z' * Real.log (r3D t y' z' + t) := by
    ext t
    rw [integralK_one t y' hz, Real.log_abs]
  rw [hfun, zpow_one]
  have hr_ne : r3D x y' z' ≠ 0 := r3D_ne_zero_of_z_ne_zero x y' hz
  have hsum_ne : r3D x y' z' + x ≠ 0 := r3D_add_self_ne_zero_of_z_ne_zero x y' hz
  have h1 := (hasDerivAt_arctan_y_mul_x_div_abs_z_mul_r3D x y' hz).const_mul
    (y' * (SignType.sign z' : ℝ))
  have hsum : HasDerivAt (fun t ↦ r3D t y' z' + t) (x / r3D x y' z' + 1) x :=
    (hasDerivAt_r3D_x x y' hz).add (hasDerivAt_id x)
  have h2 := (hsum.log hsum_ne).const_mul z'
  refine (h1.add h2).congr_deriv ?_
  have hr2 : r3D x y' z' ^ 2 = x ^ 2 + y' ^ 2 + z' ^ 2 := r3D_sq x y' z'
  have hsign : (SignType.sign z' : ℝ) * |z'| = z' := sign_mul_abs_eq
  have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
  calc
    y' * (SignType.sign z' : ℝ) *
        (y' * |z'| / ((x ^ 2 + z' ^ 2) * r3D x y' z')) +
        z' * ((x / r3D x y' z' + 1) / (r3D x y' z' + x))
        = (y' ^ 2 * ((SignType.sign z' : ℝ) * |z'|)) /
            ((x ^ 2 + z' ^ 2) * r3D x y' z') +
          z' / r3D x y' z' := by
          congr 1
          · ring
          · field_simp
            ring
    _ = (y' ^ 2 * z') / ((x ^ 2 + z' ^ 2) * r3D x y' z') +
          z' / r3D x y' z' := by rw [hsign]
    _ = z' * r3D x y' z' / (x ^ 2 + z' ^ 2) := by
          field_simp
          rw [hr2]
          ring

/-- Derivative of $k_{-1}(x; y', z')$ is $\frac{z' r(x, y', z')^{-1}}{x^2 + z'^2}$
for $z' \ne 0$ (both $y' = 0$ and $y' \ne 0$). -/
theorem hasDerivAt_integralK_neg_one (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ integralK (-1) t y' z')
      (z' * r3D x y' z' ^ (-1 : ℤ) / (x ^ 2 + z' ^ 2)) x := by
  by_cases hy : y' = 0
  · subst hy
    have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
    have hfun : (fun t ↦ integralK (-1) t 0 z') = fun t ↦ z' * integralI (-3) t |z'| :=
      funext (fun t ↦ integralK_zero_y (-1) t z')
    rw [hfun, r3D_zero_y]
    have hd := (hasDerivAt_integralI (-3) x habs).const_mul z'
    refine hd.congr_deriv ?_
    have hr_ne : rAux x |z'| ≠ 0 := rAux_ne_zero_of_ne_zero habs
    have hr2 : rAux x |z'| ^ 2 = x ^ 2 + z' ^ 2 := by rw [rAux_sq, sq_abs]
    have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast, zpow_neg_one]
    field_simp
    rw [hr2]
  · have hfun : (fun t ↦ integralK (-1) t y' z') =
        fun t ↦ ((SignType.sign z' : ℝ) / y') * Real.arctan ((y' * t) / (|z'| * r3D t y' z')) :=
      funext (fun t ↦ integralK_neg_one t hy z')
    rw [hfun]
    have hd := (hasDerivAt_arctan_y_mul_x_div_abs_z_mul_r3D x y' hz).const_mul
      ((SignType.sign z' : ℝ) / y')
    refine hd.congr_deriv ?_
    have hr_ne : r3D x y' z' ≠ 0 := r3D_ne_zero_of_z_ne_zero x y' hz
    have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
    have hsign : (SignType.sign z' : ℝ) * |z'| = z' := sign_mul_abs_eq
    rw [zpow_neg_one]
    calc
      (SignType.sign z' : ℝ) / y' *
          (y' * |z'| / ((x ^ 2 + z' ^ 2) * r3D x y' z'))
          = ((SignType.sign z' : ℝ) * |z'|) /
              ((x ^ 2 + z' ^ 2) * r3D x y' z') := by
            field_simp
      _ = z' / ((x ^ 2 + z' ^ 2) * r3D x y' z') := by rw [hsign]
      _ = z' * (r3D x y' z')⁻¹ / (x ^ 2 + z' ^ 2) := by
            field_simp

/-- Fundamental Theorem of Calculus derivative
$\frac{d}{dx} k_m(x; y', z') = \frac{z' r(x, y', z')^m}{x^2 + z'^2}$
for every integer $m \in \mathbb{Z}$ and $z' \ne 0$. -/
theorem hasDerivAt_integralK (m : ℤ) (x y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    HasDerivAt (fun t ↦ integralK m t y' z') (z' * r3D x y' z' ^ m / (x ^ 2 + z' ^ 2)) x := by
  by_cases hy : y' = 0
  · subst hy
    have habs : |z'| ≠ 0 := abs_ne_zero.mpr hz
    have hfun : (fun t ↦ integralK m t 0 z') = fun t ↦ z' * integralI (m - 2) t |z'| :=
      funext (fun t ↦ integralK_zero_y m t z')
    rw [hfun, r3D_zero_y]
    have hd := (hasDerivAt_integralI (m - 2) x habs).const_mul z'
    refine hd.congr_deriv ?_
    have hr_ne : rAux x |z'| ≠ 0 := rAux_ne_zero_of_ne_zero habs
    have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
    have hsplit : rAux x |z'| ^ m = rAux x |z'| ^ (m - 2) * (x ^ 2 + z' ^ 2) := by
      calc
        rAux x |z'| ^ m = rAux x |z'| ^ ((m - 2) + 2) := by ring_nf
        _ = rAux x |z'| ^ (m - 2) * rAux x |z'| ^ (2 : ℤ) := zpow_add₀ hr_ne _ _
        _ = rAux x |z'| ^ (m - 2) * (x ^ 2 + z' ^ 2) := by
              rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, rAux_sq, sq_abs]
    rw [hsplit]
    field_simp
  · have ha : Real.sqrt (y' ^ 2 + z' ^ 2) ≠ 0 := by
      rw [ne_eq, Real.sqrt_eq_zero (by positivity)]
      linarith [sq_nonneg y', sq_pos_of_ne_zero hz]
    have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy
    cases m with
    | ofNat n =>
      induction n using Nat.strong_induction_on generalizing x with
      | ind n ih =>
        rcases n with _ | _ | n'
        · exact hasDerivAt_integralK_zero x y' hz
        · exact hasDerivAt_integralK_one x y' hz
        · have hr_ne : r3D x y' z' ≠ 0 := r3D_ne_zero_of_z_ne_zero x y' hz
          have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
          have hfun : (fun t ↦ integralK (Int.ofNat (n' + 2)) t y' z') =
              fun t ↦ z' * integralI (Int.ofNat n') t (Real.sqrt (y' ^ 2 + z' ^ 2)) +
                y' ^ 2 * integralK (Int.ofNat n') t y' z' :=
            funext (fun t ↦ integralK_add_two (Int.ofNat n') t y' hz)
          rw [hfun]
          have h1 := (hasDerivAt_integralI (Int.ofNat n') x ha).const_mul z'
          have h2 := (ih n' (by omega) x).const_mul (y' ^ 2)
          refine (h1.add h2).congr_deriv ?_
          rw [← r3D_eq_rAux]
          have hsplit : r3D x y' z' ^ Int.ofNat (n' + 2) =
              r3D x y' z' ^ Int.ofNat n' * (x ^ 2 + y' ^ 2 + z' ^ 2) := by
            have hm2 : Int.ofNat (n' + 2) = Int.ofNat n' + 2 := rfl
            rw [hm2, zpow_add₀ hr_ne, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, r3D_sq]
          rw [hsplit]
          field_simp
          ring
    | negSucc k =>
      induction k using Nat.strong_induction_on generalizing x with
      | ind k ih =>
        rcases k with _ | k'
        · exact hasDerivAt_integralK_neg_one x y' hz
        · have hr_ne : r3D x y' z' ≠ 0 := r3D_ne_zero_of_z_ne_zero x y' hz
          have hxz : x ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg x, sq_pos_of_ne_zero hz]
          let m : ℤ := Int.negSucc (k' + 1)
          have hfun : (fun t ↦ integralK m t y' z') =
              fun t ↦ (integralK (m + 2) t y' z' -
                z' * integralI m t (Real.sqrt (y' ^ 2 + z' ^ 2))) / y' ^ 2 := by
            ext t
            have h := integralK_add_two m t y' hz
            rw [eq_div_iff hy2]
            linarith
          rw [hfun]
          have hih : HasDerivAt (fun t ↦ integralK (m + 2) t y' z')
              (z' * r3D x y' z' ^ (m + 2) / (x ^ 2 + z' ^ 2)) x := by
            cases k' with
            | zero =>
              have hm2 : m + 2 = (0 : ℤ) := by dsimp [m]
              rw [hm2]
              exact hasDerivAt_integralK_zero x y' hz
            | succ k'' =>
              have hm2 : m + 2 = Int.negSucc k'' := by dsimp [m]; omega
              rw [hm2]
              exact ih k'' (by omega) x
          have h2 := (hasDerivAt_integralI m x ha).const_mul z'
          refine ((hih.sub h2).div_const (y' ^ 2)).congr_deriv ?_
          rw [← r3D_eq_rAux]
          have hsplit : r3D x y' z' ^ (m + 2) =
              r3D x y' z' ^ m * (x ^ 2 + y' ^ 2 + z' ^ 2) := by
            rw [zpow_add₀ hr_ne, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, r3D_sq]
          rw [hsplit]
          field_simp
          ring

/-- Definite interval integral
$\int_{x_1}^{x_2} \frac{z' r(x, y', z')^m}{x^2 + z'^2} \, dx = k_m(x_2; y', z') - k_m(x_1; y', z')$
for all $m \in \mathbb{Z}$ and $z' \ne 0$. -/
theorem intervalIntegral_r3D_div (m : ℤ) (x₁ x₂ y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    ∫ t in x₁..x₂, z' * r3D t y' z' ^ m / (t ^ 2 + z' ^ 2) =
      integralK m x₂ y' z' - integralK m x₁ y' z' := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_integralK m t y' hz) ?_
  have hcont_num : Continuous (fun t ↦ z' * r3D t y' z' ^ m) :=
    continuous_const.mul ((continuous_r3D_x y' z').zpow₀ m
      (fun t ↦ Or.inl (r3D_ne_zero_of_z_ne_zero t y' hz)))
  have hcont_den : Continuous (fun t ↦ t ^ 2 + z' ^ 2) := by fun_prop
  have hden_ne : ∀ t, t ^ 2 + z' ^ 2 ≠ 0 :=
    fun t ↦ by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]
  exact (hcont_num.div hcont_den hden_ne).intervalIntegrable x₁ x₂

/-- Regularity product $y' k_{-1}(x; y', z') = \mathrm{sgn}(z') \arctan \frac{y' x}{|z'| r}$
entering Eqs. `(H9)` and `(B1.3)` for $y' \ne 0$. -/
theorem mul_integralK_neg_one (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) (z' : ℝ) :
    y' * integralK (-1) x y' z' =
      (SignType.sign z' : ℝ) * Real.arctan ((y' * x) / (|z'| * r3D x y' z')) := by
  rw [integralK_neg_one x hy z']
  field_simp

/-- Uniform boundedness $|y' k_{-1}(x; y', z')| \le \frac{\pi}{2}$ across all $x, z' \in \mathbb{R}$
and $y' \ne 0$, confirming non-singularity as $(y', z') \to (0, 0)$ (lines 436–439). -/
theorem abs_mul_integralK_neg_one_le (x : ℝ) {y' : ℝ} (hy : y' ≠ 0) (z' : ℝ) :
    |y' * integralK (-1) x y' z'| ≤ Real.pi / 2 := by
  rw [mul_integralK_neg_one x hy z', abs_mul]
  have hsign_le : |(SignType.sign z' : ℝ)| ≤ 1 := by
    rcases lt_trichotomy z' 0 with hlt | rfl | hgt
    · simp [sign_neg hlt]
    · simp
    · simp [sign_pos hgt]
  have harc_le : |Real.arctan ((y' * x) / (|z'| * r3D x y' z'))| ≤ Real.pi / 2 :=
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  calc
    |(SignType.sign z' : ℝ)| * |Real.arctan ((y' * x) / (|z'| * r3D x y' z'))|
        ≤ 1 * (Real.pi / 2) :=
          mul_le_mul hsign_le harc_le (abs_nonneg _) zero_le_one
    _ = Real.pi / 2 := one_mul _

/-- All angular-radial integrals $k_m(x; y', 0) = 0$ vanish identically when $z' = 0$. -/
@[simp]
theorem integralK_zero_z (m : ℤ) (x y' : ℝ) :
    integralK m x y' 0 = 0 := by
  by_cases hy : y' = 0
  · subst hy
    simp [integralK_zero_y]
  · cases m with
    | ofNat n =>
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | _ | n'
        · simp [integralK, hy, integralKNat]
        · simp [integralK, hy, integralKNat]
        · have hstep : integralKNat x y' 0 (n' + 2) =
              0 * integralI (Int.ofNat n') x (Real.sqrt (y' ^ 2 + 0 ^ 2)) +
                y' ^ 2 * integralKNat x y' 0 n' := rfl
          have hih : integralKNat x y' 0 n' = 0 := by
            have := ih n' (by omega)
            simpa [integralK, hy] using this
          simp [integralK, hy, hstep, hih]
    | negSucc k =>
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | k'
        · simp [integralK, hy]
        · simp [integralK, hy, integralKNeg]
        · have hlhs : integralK (Int.negSucc (k' + 2)) x y' 0 =
              integralKNeg x y' 0 (k' + 3) := by
            simp [integralK, hy]
          have hstep : integralKNeg x y' 0 (k' + 3) =
              (integralKNeg x y' 0 (k' + 1) -
                0 * integralI (Int.negSucc (k' + 2)) x (Real.sqrt (y' ^ 2 + 0 ^ 2))) /
                y' ^ 2 := rfl
          have hih : integralKNeg x y' 0 (k' + 1) = 0 := by
            rcases k' with _ | k''
            · simp [integralKNeg]
            · have := ih (k'' + 1) (by omega)
              simpa [integralK, hy] using this
          rw [hlhs, hstep, hih]
          ring

/-- Path-dependent limit of $y' k_{-1}(x; y', z')$ as $(y', z') \to (0, 0)$ along the ray
$y' = \alpha z'$ ($z' \to 0^+$): $\lim_{z' \to 0^+} (\alpha z') k_{-1}(x; \alpha z', z') =
\arctan(\alpha \, \mathrm{sgn}(x))$ for $\alpha \ne 0$ and $x \ne 0$ (lines 436–439). -/
theorem tendsto_mul_integralK_neg_one_along_ray (x α : ℝ) (hx : x ≠ 0) (hα : α ≠ 0) :
    Filter.Tendsto (fun z' : ℝ ↦ (α * z') * integralK (-1) x (α * z') z')
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.arctan (α * (SignType.sign x : ℝ)))) := by
  have hev :
      (fun z' : ℝ ↦ Real.arctan ((α * x) / r3D x (α * z') z')) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun z' : ℝ ↦ (α * z') * integralK (-1) x (α * z') z' := by
    refine eventually_nhdsWithin_of_forall fun z' hz ↦ ?_
    have hz_pos : 0 < z' := hz
    have hy : α * z' ≠ 0 := mul_ne_zero hα hz_pos.ne'
    dsimp only
    rw [mul_integralK_neg_one x hy z', sign_pos hz_pos, abs_of_pos hz_pos]
    simp only [SignType.coe_one, one_mul]
    congr 1
    calc
      (α * x) / r3D x (α * z') z'
          = (z' * (α * x)) / (z' * r3D x (α * z') z') :=
            (mul_div_mul_left (α * x) (r3D x (α * z') z') hz_pos.ne').symm
      _ = (α * z' * x) / (z' * r3D x (α * z') z') := by
            congr 1
            ring
  have hr_cont : Continuous (fun z' : ℝ ↦ r3D x (α * z') z') := by
    simp only [r3D_def]
    exact ((continuous_const.add ((continuous_const.mul continuous_id).pow 2)).add
      (continuous_id.pow 2)).sqrt
  have hr_at0 : r3D x (α * 0) 0 = |x| := by
    rw [r3D_def, mul_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hr_tendsto : Filter.Tendsto (fun z' : ℝ ↦ r3D x (α * z') z') (nhds 0) (nhds |x|) :=
    hr_cont.tendsto' 0 |x| hr_at0
  have hdiv : Filter.Tendsto (fun z' : ℝ ↦ (α * x) / r3D x (α * z') z')
      (nhds 0) (nhds ((α * x) / |x|)) :=
    tendsto_const_nhds.div hr_tendsto (abs_ne_zero.mpr hx)
  have hlim : (α * x) / |x| = α * (SignType.sign x : ℝ) := by
    have hx_abs : |x| ≠ 0 := abs_ne_zero.mpr hx
    calc
      (α * x) / |x| = (α * ((SignType.sign x : ℝ) * |x|)) / |x| := by
        rw [sign_mul_abs_eq]
      _ = α * (SignType.sign x : ℝ) := by
        rw [← mul_assoc, mul_div_cancel_right₀ _ hx_abs]
  rw [hlim] at hdiv
  have harc : Filter.Tendsto (fun z' : ℝ ↦ Real.arctan ((α * x) / r3D x (α * z') z'))
      (nhds 0) (nhds (Real.arctan (α * (SignType.sign x : ℝ)))) :=
    (Real.continuous_arctan.tendsto _).comp hdiv
  exact Filter.Tendsto.congr' hev (tendsto_nhdsWithin_of_tendsto_nhds harc)

end Papers.arxiv_2103_17196
