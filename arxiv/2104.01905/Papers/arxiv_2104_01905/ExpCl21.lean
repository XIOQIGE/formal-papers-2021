module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Determinant

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivector Exponential in the 3D Clifford Algebra `Cl(2, 1)`

This module formalizes Section 5 of Dargys and Acus (`arXiv:2104.01905`), establishing the closed
coordinate formula for `NormedSpace.exp A` in `CliffordAlgebra (TauCeti.realCliffordForm 2 1)`
(`Theorem 5.1`, `Eq. (5.1)`), the determinant factorization `Det(v + B) = a₊^2 a₋^2` (`Eq. (5.2)`),
the center square-root decomposition (`Eq. (5.3)`), and the special cases `a₊^2 = 0`,
`a₋^2 = 0`, and `a₊^2 = a₋^2 = 0`.

## Main declarations

- `Papers.arxiv_2104_01905.cl21Si`, `cl21Co`: piecewise hyperbolic/trigonometric kernel functions
  `si(x)` and `co(x)` (`Eq. (5.1)`), continuously extended by `1` at `x = 0`.
- `Papers.arxiv_2104_01905.expCl21APosSq`, `expCl21ANegSq`: signed frequency squares `a₊^2`,
  `a₋^2` in `Cl(2, 1)` (`Eq. (5.1)`).
- `Papers.arxiv_2104_01905.expCl21Coeffs`: closed coordinate expression for `exp A` in `Cl(2, 1)`.
- `Papers.arxiv_2104_01905.exp_cl21_at_t`, `exp_cl21`, `exp_cl21_of_ne_zero`: `Theorem 5.1`
  (`Eq. (5.1)`).
- `Papers.arxiv_2104_01905.cl21_vec_biv_sq`, `cl21_det_vec_biv`, `cl21_det_center`,
  `cl21_center_sqrt_pos_branch`, `cl21_center_sqrt_neg_branch`: center and determinant identities
  (`Eqs. (5.2)–(5.3)`).
- `Papers.arxiv_2104_01905.exp_cl21_of_aPosSq_eq_zero`, `exp_cl21_of_aNegSq_eq_zero`,
  `exp_cl21_of_both_zero`: special-case formulas (`Subsection 5.1`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Piecewise Hyperbolic/Trigonometric Functions `si` and `co` (`Eq. (5.1)`) -/

/-- Piecewise cardinal sine/hyperbolic sine `si(x)` (`Eq. (5.1)`), continuously extended by `1`
at `x = 0`. -/
noncomputable def cl21Si (x : ℝ) : ℝ :=
  if 0 ≤ x then sinhc (Real.sqrt x) else Real.sinc (Real.sqrt (-x))

theorem cl21Si_def (x : ℝ) :
    cl21Si x = if 0 ≤ x then sinhc (Real.sqrt x) else Real.sinc (Real.sqrt (-x)) := by
  unfold cl21Si; rfl

/-- Piecewise cosine/hyperbolic cosine `co(x)` (`Eq. (5.1)`), equal to `1` at `x = 0`. -/
noncomputable def cl21Co (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x))

theorem cl21Co_def (x : ℝ) :
    cl21Co x = if 0 ≤ x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x)) := by
  unfold cl21Co; rfl

@[simp]
theorem cl21Si_zero : cl21Si 0 = 1 := by
  simp [cl21Si_def]

@[simp]
theorem cl21Co_zero : cl21Co 0 = 1 := by
  simp [cl21Co_def]

theorem cl21Si_of_pos {x : ℝ} (hx : 0 < x) :
    cl21Si x = Real.sinh (Real.sqrt x) / Real.sqrt x := by
  simp [cl21Si_def, hx.le, sinhc_of_ne_zero (Real.sqrt_ne_zero'.mpr hx)]

theorem cl21Si_of_neg {x : ℝ} (hx : x < 0) :
    cl21Si x = Real.sin (Real.sqrt (-x)) / Real.sqrt (-x) := by
  simp [cl21Si_def, not_le.mpr hx, Real.sinc_of_ne_zero (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hx))]

theorem cl21Co_of_pos {x : ℝ} (hx : 0 < x) :
    cl21Co x = Real.cosh (Real.sqrt x) := by
  simp [cl21Co_def, hx.le]

theorem cl21Co_of_neg {x : ℝ} (hx : x < 0) :
    cl21Co x = Real.cos (Real.sqrt (-x)) := by
  simp [cl21Co_def, not_le.mpr hx]

private lemma cl21Si_eq_piecewise {x : ℝ} (hx : x ≠ 0) :
    cl21Si x = if 0 < x then Real.sinh (Real.sqrt x) / Real.sqrt x
      else Real.sin (Real.sqrt (-x)) / Real.sqrt (-x) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [cl21Si_of_neg h]; simp [not_lt.mpr h.le]
  · exact absurd rfl hx
  · rw [cl21Si_of_pos h]; simp [h]

private lemma cl21Co_eq_piecewise {x : ℝ} (hx : x ≠ 0) :
    cl21Co x = if 0 < x then Real.cosh (Real.sqrt x) else Real.cos (Real.sqrt (-x)) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [cl21Co_of_neg h]; simp [not_lt.mpr h.le]
  · exact absurd rfl hx
  · rw [cl21Co_of_pos h]; simp [h]

private lemma sinc_abs (y : ℝ) : Real.sinc |y| = Real.sinc y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy]
    by_cases h : y = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h), Real.sinc_of_ne_zero h, Real.sin_neg,
        neg_div_neg_eq]

private lemma sinhc_abs (y : ℝ) : sinhc |y| = sinhc y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy]
    by_cases h : y = 0
    · simp [h]
    · rw [sinhc_of_ne_zero (neg_ne_zero.mpr h), sinhc_of_ne_zero h, Real.sinh_neg, neg_div_neg_eq]

private lemma cl21Si_mul_sq_of_neg {x : ℝ} (hx : x < 0) (u : ℝ) :
    cl21Si (u ^ 2 * x) = Real.sinc (u * Real.sqrt (-x)) := by
  set ω := Real.sqrt (-x)
  have hω : ω ^ 2 = -x := Real.sq_sqrt (neg_pos.mpr hx).le
  have hsq : -(u ^ 2 * x) = (u * ω) ^ 2 := by
    calc
      -(u ^ 2 * x) = u ^ 2 * (-x) := by ring
      _ = u ^ 2 * ω ^ 2 := by rw [hω]
      _ = (u * ω) ^ 2 := by ring
  by_cases hu : u = 0
  · subst hu; simp
  · have hneg : u ^ 2 * x < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hx
    rw [cl21Si_def, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hneg)),
      hsq, Real.sqrt_sq_eq_abs, sinc_abs]

private lemma cl21Co_mul_sq_of_neg {x : ℝ} (hx : x < 0) (u : ℝ) :
    cl21Co (u ^ 2 * x) = Real.cos (u * Real.sqrt (-x)) := by
  set ω := Real.sqrt (-x)
  have hω : ω ^ 2 = -x := Real.sq_sqrt (neg_pos.mpr hx).le
  have hsq : -(u ^ 2 * x) = (u * ω) ^ 2 := by
    calc
      -(u ^ 2 * x) = u ^ 2 * (-x) := by ring
      _ = u ^ 2 * ω ^ 2 := by rw [hω]
      _ = (u * ω) ^ 2 := by ring
  by_cases hu : u = 0
  · subst hu; simp
  · have hneg : u ^ 2 * x < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hx
    rw [cl21Co_def, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hneg)),
      hsq, Real.sqrt_sq_eq_abs, Real.cos_abs]

private lemma cl21Si_mul_sq_of_pos {x : ℝ} (hx : 0 < x) (u : ℝ) :
    cl21Si (u ^ 2 * x) = sinhc (u * Real.sqrt x) := by
  set ω := Real.sqrt x
  have hω : ω ^ 2 = x := Real.sq_sqrt hx.le
  have hsq : u ^ 2 * x = (u * ω) ^ 2 := by
    calc
      u ^ 2 * x = u ^ 2 * ω ^ 2 := by rw [hω]
      _ = (u * ω) ^ 2 := by ring
  have hnonneg : 0 ≤ u ^ 2 * x := mul_nonneg (sq_nonneg u) hx.le
  rw [cl21Si_def, ite_eq_left_iff.mpr (fun h => absurd hnonneg h),
    hsq, Real.sqrt_sq_eq_abs, sinhc_abs]

private lemma cl21Co_mul_sq_of_pos {x : ℝ} (hx : 0 < x) (u : ℝ) :
    cl21Co (u ^ 2 * x) = Real.cosh (u * Real.sqrt x) := by
  set ω := Real.sqrt x
  have hω : ω ^ 2 = x := Real.sq_sqrt hx.le
  have hsq : u ^ 2 * x = (u * ω) ^ 2 := by
    calc
      u ^ 2 * x = u ^ 2 * ω ^ 2 := by rw [hω]
      _ = (u * ω) ^ 2 := by ring
  have hnonneg : 0 ≤ u ^ 2 * x := mul_nonneg (sq_nonneg u) hx.le
  rw [cl21Co_def, ite_eq_left_iff.mpr (fun h => absurd hnonneg h),
    hsq, Real.sqrt_sq_eq_abs, Real.cosh_abs]

/-- Uniform derivative `(d/du)(u * si(u^2 x)) = co(t^2 x)` valid for all `x, t : ℝ`. -/
theorem hasDerivAt_id_mul_cl21Si (x t : ℝ) :
    HasDerivAt (fun u : ℝ => u * cl21Si (u ^ 2 * x)) (cl21Co (t ^ 2 * x)) t := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun u : ℝ => u * cl21Si (u ^ 2 * x)) =
        (fun u : ℝ => u * Real.sinc (u * Real.sqrt (-x))) := by
      ext u; rw [cl21Si_mul_sq_of_neg hx]
    rw [heq, cl21Co_mul_sq_of_neg hx]
    exact hasDerivAt_id_mul_sinc (Real.sqrt (-x)) t
  · simp only [mul_zero, cl21Si_zero, mul_one, cl21Co_zero]
    exact hasDerivAt_id t
  · have heq : (fun u : ℝ => u * cl21Si (u ^ 2 * x)) =
        (fun u : ℝ => u * sinhc (u * Real.sqrt x)) := by
      ext u; rw [cl21Si_mul_sq_of_pos hx]
    rw [heq, cl21Co_mul_sq_of_pos hx]
    exact hasDerivAt_id_mul_sinhc (Real.sqrt x) t

/-- Uniform derivative `(d/du)(co(u^2 x)) = x * (t * si(t^2 x))` valid for all `x, t : ℝ`. -/
theorem hasDerivAt_cl21Co_mul (x t : ℝ) :
    HasDerivAt (fun u : ℝ => cl21Co (u ^ 2 * x)) (x * (t * cl21Si (t ^ 2 * x))) t := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : (fun u : ℝ => cl21Co (u ^ 2 * x)) =
        (fun u : ℝ => Real.cos (u * Real.sqrt (-x))) := by
      ext u; rw [cl21Co_mul_sq_of_neg hx]
    rw [heq, cl21Si_mul_sq_of_neg hx]
    convert hasDerivAt_cos_mul (Real.sqrt (-x)) t using 1
    have hsq : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (neg_pos.mpr hx).le
    rw [hsq]
    ring
  · simp only [mul_zero, cl21Co_zero, zero_mul]
    exact hasDerivAt_const t (1 : ℝ)
  · have heq : (fun u : ℝ => cl21Co (u ^ 2 * x)) =
        (fun u : ℝ => Real.cosh (u * Real.sqrt x)) := by
      ext u; rw [cl21Co_mul_sq_of_pos hx]
    rw [heq, cl21Si_mul_sq_of_pos hx]
    convert hasDerivAt_cosh_mul (Real.sqrt x) t using 1
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    rw [hsq]

/-! ### 2. Signed Frequency Squares and Exponential Formula in `Cl(2, 1)` (`Theorem 5.1`) -/

/-- Signed characteristic square `a₊^2 = -(a₃ - a₁₂)^2 + (a₂ - a₁₃)^2 + (a₁ + a₂₃)^2` in
`Cl(2, 1)` (`Eq. (5.1)`). -/
def expCl21APosSq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  -(a₃ - a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2

theorem expCl21APosSq_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      -(a₃ - a₁₂) ^ 2 + (a₂ - a₁₃) ^ 2 + (a₁ + a₂₃) ^ 2 := by
  unfold expCl21APosSq; rfl

/-- Signed characteristic square `a₋^2 = -(a₃ + a₁₂)^2 + (a₂ + a₁₃)^2 + (a₁ - a₂₃)^2` in
`Cl(2, 1)` (`Eq. (5.1)`). -/
def expCl21ANegSq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  -(a₃ + a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2

theorem expCl21ANegSq_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      -(a₃ + a₁₂) ^ 2 + (a₂ + a₁₃) ^ 2 + (a₁ - a₂₃) ^ 2 := by
  unfold expCl21ANegSq; rfl

/-- Closed coordinate formula for `exp(A)` in `Cl(2, 1)` (`Eq. (5.1)`), expressed with `cl21Si`
and `cl21Co` so that it holds uniformly including when `a₊^2 = 0` or `a₋^2 = 0`. -/
noncomputable def expCl21Coeffs (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  let ep := Real.exp a₁₂₃
  let em := Real.exp (-a₁₂₃)
  let s := (1 / 2 : ℝ) * Real.exp a₀
  mkMV 2 1 rfl
    (s * (ep * cl21Co ap2 + em * cl21Co am2))
    (s * (ep * (a₁ + a₂₃) * cl21Si ap2 + em * (a₁ - a₂₃) * cl21Si am2))
    (s * (ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃) * cl21Si am2))
    (s * (ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂) * cl21Si am2))
    (s * (-ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂) * cl21Si am2))
    (s * (-ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃) * cl21Si am2))
    (s * (ep * (a₁ + a₂₃) * cl21Si ap2 - em * (a₁ - a₂₃) * cl21Si am2))
    (s * (ep * cl21Co ap2 - em * cl21Co am2))

theorem expCl21Coeffs_def (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    expCl21Coeffs a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let ep := Real.exp a₁₂₃
      let em := Real.exp (-a₁₂₃)
      let s := (1 / 2 : ℝ) * Real.exp a₀
      mkMV 2 1 rfl
        (s * (ep * cl21Co ap2 + em * cl21Co am2))
        (s * (ep * (a₁ + a₂₃) * cl21Si ap2 + em * (a₁ - a₂₃) * cl21Si am2))
        (s * (ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃) * cl21Si am2))
        (s * (ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂) * cl21Si am2))
        (s * (-ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂) * cl21Si am2))
        (s * (-ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃) * cl21Si am2))
        (s * (ep * (a₁ + a₂₃) * cl21Si ap2 - em * (a₁ - a₂₃) * cl21Si am2))
        (s * (ep * cl21Co ap2 - em * cl21Co am2)) := by
  unfold expCl21Coeffs; rfl

private lemma expCl21APosSq_smul (t a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21APosSq (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) =
      t ^ 2 * expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl21APosSq_def, expCl21APosSq_def]
  ring

private lemma expCl21ANegSq_smul (t a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21ANegSq (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) =
      t ^ 2 * expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl21ANegSq_def, expCl21ANegSq_def]
  ring

private lemma expCl21Coeffs_smul (t a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    expCl21Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃) (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃) =
      let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
      let ep := Real.exp (t * a₁₂₃)
      let em := Real.exp (-(t * a₁₂₃))
      let s := (1 / 2 : ℝ) * Real.exp (t * a₀)
      mkMV 2 1 rfl
        (s * (ep * cl21Co (t ^ 2 * ap2) + em * cl21Co (t ^ 2 * am2)))
        (s * (ep * (a₁ + a₂₃) * (t * cl21Si (t ^ 2 * ap2)) +
          em * (a₁ - a₂₃) * (t * cl21Si (t ^ 2 * am2))))
        (s * (ep * (a₂ - a₁₃) * (t * cl21Si (t ^ 2 * ap2)) +
          em * (a₂ + a₁₃) * (t * cl21Si (t ^ 2 * am2))))
        (s * (ep * (a₃ - a₁₂) * (t * cl21Si (t ^ 2 * ap2)) +
          em * (a₃ + a₁₂) * (t * cl21Si (t ^ 2 * am2))))
        (s * (-ep * (a₃ - a₁₂) * (t * cl21Si (t ^ 2 * ap2)) +
          em * (a₃ + a₁₂) * (t * cl21Si (t ^ 2 * am2))))
        (s * (-ep * (a₂ - a₁₃) * (t * cl21Si (t ^ 2 * ap2)) +
          em * (a₂ + a₁₃) * (t * cl21Si (t ^ 2 * am2))))
        (s * (ep * (a₁ + a₂₃) * (t * cl21Si (t ^ 2 * ap2)) -
          em * (a₁ - a₂₃) * (t * cl21Si (t ^ 2 * am2))))
        (s * (ep * cl21Co (t ^ 2 * ap2) - em * cl21Co (t ^ 2 * am2))) := by
  rw [expCl21Coeffs_def]
  dsimp only
  rw [expCl21APosSq_smul, expCl21ANegSq_smul]
  congr 1 <;> ring

private lemma hasDerivAt_exp_mul_cl21 (c t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u * c)) (c * Real.exp (t * c)) t := by
  have hmul : HasDerivAt (fun u : ℝ => u * c) (1 * c) t := (hasDerivAt_id t).mul_const c
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * c)) (Real.exp (t * c) * (1 * c)) t :=
    show HasDerivAt (Real.exp ∘ fun u : ℝ => u * c) (Real.exp (t * c) * (1 * c)) t from
      (Real.hasDerivAt_exp (t * c)).comp t hmul
  convert hexp using 1
  ring

private lemma hasDerivAt_exp_neg_mul_cl21 (c t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u * c))) (-c * Real.exp (-(t * c))) t := by
  have hmul : HasDerivAt (fun u : ℝ => -(u * c)) (-(1 * c)) t :=
    ((hasDerivAt_id t).mul_const c).neg
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u * c)))
      (Real.exp (-(t * c)) * (-(1 * c))) t :=
    show HasDerivAt (Real.exp ∘ fun u : ℝ => -(u * c))
        (Real.exp (-(t * c)) * (-(1 * c))) t from
      (Real.hasDerivAt_exp (-(t * c))).comp t hmul
  convert hexp using 1
  ring

private lemma hasDerivAt_expCl21Curve (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ t : ℝ) :
    HasDerivAt
      (fun u : ℝ => expCl21Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
        (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃))
      (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
        expCl21Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃)
          (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃)) t := by
  have heq :
      (fun u : ℝ => expCl21Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
        (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃)) =
      (fun u : ℝ =>
        let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
        let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
        let ep := Real.exp (u * a₁₂₃)
        let em := Real.exp (-(u * a₁₂₃))
        let s := (1 / 2 : ℝ) * Real.exp (u * a₀)
        mkMV 2 1 rfl
          (s * (ep * cl21Co (u ^ 2 * ap2) + em * cl21Co (u ^ 2 * am2)))
          (s * (ep * (a₁ + a₂₃) * (u * cl21Si (u ^ 2 * ap2)) +
            em * (a₁ - a₂₃) * (u * cl21Si (u ^ 2 * am2))))
          (s * (ep * (a₂ - a₁₃) * (u * cl21Si (u ^ 2 * ap2)) +
            em * (a₂ + a₁₃) * (u * cl21Si (u ^ 2 * am2))))
          (s * (ep * (a₃ - a₁₂) * (u * cl21Si (u ^ 2 * ap2)) +
            em * (a₃ + a₁₂) * (u * cl21Si (u ^ 2 * am2))))
          (s * (-ep * (a₃ - a₁₂) * (u * cl21Si (u ^ 2 * ap2)) +
            em * (a₃ + a₁₂) * (u * cl21Si (u ^ 2 * am2))))
          (s * (-ep * (a₂ - a₁₃) * (u * cl21Si (u ^ 2 * ap2)) +
            em * (a₂ + a₁₃) * (u * cl21Si (u ^ 2 * am2))))
          (s * (ep * (a₁ + a₂₃) * (u * cl21Si (u ^ 2 * ap2)) -
            em * (a₁ - a₂₃) * (u * cl21Si (u ^ 2 * am2))))
          (s * (ep * cl21Co (u ^ 2 * ap2) - em * cl21Co (u ^ 2 * am2)))) := by
    ext u
    exact expCl21Coeffs_smul u a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃
  rw [heq, expCl21Coeffs_smul, mkMV_mul]
  dsimp only
  set ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  set am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
  have hE0 := (hasDerivAt_exp_mul_cl21 a₀ t).const_mul (1 / 2 : ℝ)
  have hEp := hasDerivAt_exp_mul_cl21 a₁₂₃ t
  have hEm := hasDerivAt_exp_neg_mul_cl21 a₁₂₃ t
  have hCp := hasDerivAt_cl21Co_mul ap2 t
  have hCm := hasDerivAt_cl21Co_mul am2 t
  have hSp := hasDerivAt_id_mul_cl21Si ap2 t
  have hSm := hasDerivAt_id_mul_cl21Si am2 t
  have hd0 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * cl21Co (u ^ 2 * ap2) +
          Real.exp (-(u * a₁₂₃)) * cl21Co (u ^ 2 * am2)))
      _ t := hE0.mul ((hEp.mul hCp).add (hEm.mul hCm))
  have hd1 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₁ + a₂₃) * (u * cl21Si (u ^ 2 * ap2)) +
          Real.exp (-(u * a₁₂₃)) * (a₁ - a₂₃) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.mul_const (a₁ + a₂₃)).mul hSp).add ((hEm.mul_const (a₁ - a₂₃)).mul hSm))
  have hd2 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₂ - a₁₃) * (u * cl21Si (u ^ 2 * ap2)) +
          Real.exp (-(u * a₁₂₃)) * (a₂ + a₁₃) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.mul_const (a₂ - a₁₃)).mul hSp).add ((hEm.mul_const (a₂ + a₁₃)).mul hSm))
  have hd3 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₃ - a₁₂) * (u * cl21Si (u ^ 2 * ap2)) +
          Real.exp (-(u * a₁₂₃)) * (a₃ + a₁₂) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.mul_const (a₃ - a₁₂)).mul hSp).add ((hEm.mul_const (a₃ + a₁₂)).mul hSm))
  have hd12 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (-Real.exp (u * a₁₂₃) * (a₃ - a₁₂) * (u * cl21Si (u ^ 2 * ap2)) +
          Real.exp (-(u * a₁₂₃)) * (a₃ + a₁₂) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.neg.mul_const (a₃ - a₁₂)).mul hSp).add ((hEm.mul_const (a₃ + a₁₂)).mul hSm))
  have hd13 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (-Real.exp (u * a₁₂₃) * (a₂ - a₁₃) * (u * cl21Si (u ^ 2 * ap2)) +
          Real.exp (-(u * a₁₂₃)) * (a₂ + a₁₃) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.neg.mul_const (a₂ - a₁₃)).mul hSp).add ((hEm.mul_const (a₂ + a₁₃)).mul hSm))
  have hd23 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * (a₁ + a₂₃) * (u * cl21Si (u ^ 2 * ap2)) -
          Real.exp (-(u * a₁₂₃)) * (a₁ - a₂₃) * (u * cl21Si (u ^ 2 * am2))))
      _ t :=
    hE0.mul (((hEp.mul_const (a₁ + a₂₃)).mul hSp).sub ((hEm.mul_const (a₁ - a₂₃)).mul hSm))
  have hd123 : HasDerivAt
      (fun u : ℝ => ((1 / 2 : ℝ) * Real.exp (u * a₀)) *
        (Real.exp (u * a₁₂₃) * cl21Co (u ^ 2 * ap2) -
          Real.exp (-(u * a₁₂₃)) * cl21Co (u ^ 2 * am2)))
      _ t := hE0.mul ((hEp.mul hCp).sub (hEm.mul hCm))
  convert hasDerivAt_mkMV 2 1 rfl hd0 hd1 hd2 hd3 hd12 hd13 hd23 hd123 using 1
  simp only [Pi.neg_apply, sigWeight_21, ap2, am2, expCl21APosSq_def, expCl21ANegSq_def]
  congr 1 <;> ring

/-- Scalar-parameter exponential `exp(t A)` in `Cl(2, 1)`. -/
theorem exp_cl21_at_t (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ t : ℝ) :
    NormedSpace.exp (t • mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl21Coeffs (t * a₀) (t * a₁) (t * a₂) (t * a₃)
        (t * a₁₂) (t * a₁₃) (t * a₂₃) (t * a₁₂₃) := by
  have h0 : expCl21Coeffs ((0 : ℝ) * a₀) ((0 : ℝ) * a₁) ((0 : ℝ) * a₂) ((0 : ℝ) * a₃)
      ((0 : ℝ) * a₁₂) ((0 : ℝ) * a₁₃) ((0 : ℝ) * a₂₃) ((0 : ℝ) * a₁₂₃) = 1 := by
    rw [expCl21Coeffs_smul]
    dsimp only
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      cl21Co_zero, Real.exp_zero, neg_zero, mul_one, mul_zero]
    norm_num
  exact ((eq_exp_of_hasDerivAt (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)
    (fun u => expCl21Coeffs (u * a₀) (u * a₁) (u * a₂) (u * a₃)
      (u * a₁₂) (u * a₁₃) (u * a₂₃) (u * a₁₂₃))
    h0 (hasDerivAt_expCl21Curve a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)).1 t).symm

/-- **Theorem 5.1 (`Eq. (5.1)`)**: Closed-form coordinate exponential of a general multivector
`A = a₀ + a₁ e₁ + a₂ e₂ + a₃ e₃ + a₁₂ e₁₂ + a₁₃ e₁₃ + a₂₃ e₂₃ + a₁₂₃ I` in `Cl(2, 1)`. -/
theorem exp_cl21 (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    NormedSpace.exp (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      expCl21Coeffs a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ := by
  have h1 := exp_cl21_at_t a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ 1
  simpa only [one_smul, one_mul] using h1

/-- Explicit piecewise hyperbolic/trigonometric form of `Theorem 5.1` (`Eq. (5.1)`) when
`a₊^2 ≠ 0` and `a₋^2 ≠ 0`. -/
theorem exp_cl21_of_ne_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0)
    (ham : expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ≠ 0) :
    let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let siP := if 0 < ap2 then Real.sinh (Real.sqrt ap2) / Real.sqrt ap2
      else Real.sin (Real.sqrt (-ap2)) / Real.sqrt (-ap2)
    let siM := if 0 < am2 then Real.sinh (Real.sqrt am2) / Real.sqrt am2
      else Real.sin (Real.sqrt (-am2)) / Real.sqrt (-am2)
    let coP := if 0 < ap2 then Real.cosh (Real.sqrt ap2) else Real.cos (Real.sqrt (-ap2))
    let coM := if 0 < am2 then Real.cosh (Real.sqrt am2) else Real.cos (Real.sqrt (-am2))
    let c := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 2 1 rfl
        (c * (Real.exp a₁₂₃ * coP + Real.exp (-a₁₂₃) * coM))
        (c * (Real.exp a₁₂₃ * (a₁ + a₂₃) * siP + Real.exp (-a₁₂₃) * (a₁ - a₂₃) * siM))
        (c * (Real.exp a₁₂₃ * (a₂ - a₁₃) * siP + Real.exp (-a₁₂₃) * (a₂ + a₁₃) * siM))
        (c * (Real.exp a₁₂₃ * (a₃ - a₁₂) * siP + Real.exp (-a₁₂₃) * (a₃ + a₁₂) * siM))
        (c * (-Real.exp a₁₂₃ * (a₃ - a₁₂) * siP + Real.exp (-a₁₂₃) * (a₃ + a₁₂) * siM))
        (c * (-Real.exp a₁₂₃ * (a₂ - a₁₃) * siP + Real.exp (-a₁₂₃) * (a₂ + a₁₃) * siM))
        (c * (Real.exp a₁₂₃ * (a₁ + a₂₃) * siP - Real.exp (-a₁₂₃) * (a₁ - a₂₃) * siM))
        (c * (Real.exp a₁₂₃ * coP - Real.exp (-a₁₂₃) * coM)) := by
  rw [exp_cl21, expCl21Coeffs_def]
  dsimp only
  rw [cl21Si_eq_piecewise hap, cl21Si_eq_piecewise ham,
    cl21Co_eq_piecewise hap, cl21Co_eq_piecewise ham]

/-! ### 3. Determinant, Center Square Root, and Special Cases (`Subsection 5.1`) -/

/-- Scalar part `a_S = (v + B) · (v + B)` of `(v + B)^2` in `Cl(2, 1)` (`Subsection 5.1`). -/
def expCl21AS (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 - a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2

theorem expCl21AS_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 - a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := by
  unfold expCl21AS; rfl

/-- Pseudoscalar coefficient `a_I = 2(a₃ a₁₂ - a₂ a₁₃ + a₁ a₂₃)` of `(v + B)^2` in `Cl(2, 1)`
(`Subsection 5.1`). -/
def expCl21AI (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) : ℝ :=
  2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃)

theorem expCl21AI_def (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by
  unfold expCl21AI; rfl

/-- Center identity `(v + B)(v + B) = a_S + a_I I` in `Cl(2, 1)` (`Subsection 5.1`). -/
theorem cl21_vec_biv_sq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mkMV 2 1 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 * mkMV 2 1 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0 =
      algebraMap ℝ _ (expCl21AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
        expCl21AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI 2 1 rfl := by
  rw [mkMV_mul]
  dsimp only
  simp only [sigWeight_21]
  rw [mkMV_def, expCl21AS_def, expCl21AI_def]
  have h1 : 0 * 0 + 1 * a₁ * a₁ + 1 * a₂ * a₂ + -1 * a₃ * a₃ - 1 * 1 * a₁₂ * a₁₂ -
      1 * -1 * a₁₃ * a₁₃ - 1 * -1 * a₂₃ * a₂₃ - 1 * 1 * -1 * 0 * 0 =
      a₁ ^ 2 + a₂ ^ 2 - a₃ ^ 2 - a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 := by ring
  have h2 : 0 * 0 + 0 * 0 + a₁ * a₂₃ + a₂₃ * a₁ - a₂ * a₁₃ - a₁₃ * a₂ + a₃ * a₁₂ + a₁₂ * a₃ =
      2 * (a₃ * a₁₂ - a₂ * a₁₃ + a₁ * a₂₃) := by ring
  have hv1 : 0 * a₁ + a₁ * 0 - 1 * a₂ * a₁₂ + 1 * a₁₂ * a₂ - -1 * a₃ * a₁₃ + -1 * a₁₃ * a₃ -
      1 * -1 * a₂₃ * 0 - 1 * -1 * 0 * a₂₃ = 0 := by ring
  have hv2 : 0 * a₂ + a₂ * 0 + 1 * a₁ * a₁₂ - 1 * a₁₂ * a₁ - -1 * a₃ * a₂₃ + -1 * a₂₃ * a₃ +
      1 * -1 * a₁₃ * 0 + 1 * -1 * 0 * a₁₃ = 0 := by ring
  have hv3 : 0 * a₃ + a₃ * 0 + 1 * a₁ * a₁₃ - 1 * a₁₃ * a₁ + 1 * a₂ * a₂₃ - 1 * a₂₃ * a₂ -
      1 * 1 * a₁₂ * 0 - 1 * 1 * 0 * a₁₂ = 0 := by ring
  have hb12 : 0 * a₁₂ + a₁₂ * 0 + a₁ * a₂ - a₂ * a₁ - -1 * a₁₃ * a₂₃ + -1 * a₂₃ * a₁₃ +
      -1 * a₃ * 0 + -1 * 0 * a₃ = 0 := by ring
  have hb13 : 0 * a₁₃ + a₁₃ * 0 + a₁ * a₃ - a₃ * a₁ + 1 * a₁₂ * a₂₃ - 1 * a₂₃ * a₁₂ -
      1 * a₂ * 0 - 1 * 0 * a₂ = 0 := by ring
  have hb23 : 0 * a₂₃ + a₂₃ * 0 + a₂ * a₃ - a₃ * a₂ - 1 * a₁₂ * a₁₃ + 1 * a₁₃ * a₁₂ +
      1 * a₁ * 0 + 1 * 0 * a₁ = 0 := by ring
  rw [h1, h2, hv1, hv2, hv3, hb12, hb13, hb23]
  simp only [zero_smul, add_zero]

/-- Determinant of the vector-plus-bivector part `Det(v + B) = a₊^2 a₋^2` in `Cl(2, 1)`
(`Eq. (5.2)`). -/
theorem cl21_det_vec_biv (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mvDetReal (mkMV 2 1 rfl 0 a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ 0) =
      expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ * expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [mvDetReal_mkMV, expCl21APosSq_def, expCl21ANegSq_def]
  simp only [sigWeight_21]
  ring

/-- `a₊^2 = a_S + a_I` in `Cl(2, 1)` (`Subsection 5.1`). -/
theorem cl21_aPosSq_eq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      expCl21AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ + expCl21AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl21APosSq_def, expCl21AS_def, expCl21AI_def]
  ring

/-- `a₋^2 = a_S - a_I` in `Cl(2, 1)` (`Subsection 5.1`). -/
theorem cl21_aNegSq_eq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ =
      expCl21AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ - expCl21AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ := by
  rw [expCl21ANegSq_def, expCl21AS_def, expCl21AI_def]
  ring

/-- Determinant of a central element `a_S + a_I I` in `Cl(2, 1)` (`Subsection 5.1`). -/
theorem cl21_det_center (aS aI : ℝ) :
    mvDetReal (algebraMap ℝ _ aS + aI • pseudoscalarI 2 1 rfl) =
      (aS - aI) ^ 2 * (aS + aI) ^ 2 := by
  have hmk : algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) aS +
      aI • pseudoscalarI 2 1 rfl = mkMV 2 1 rfl aS 0 0 0 0 0 0 aI := by
    rw [mkMV_def]
    simp only [zero_smul, add_zero]
  rw [hmk, mvDetReal_mkMV]
  simp only [sigWeight_21]
  ring

/-- Determinant of `a_S + a_I I` expressed in terms of `a₊^2` and `a₋^2` (`Subsection 5.1`). -/
theorem cl21_det_center_eq_aPosSq_aNegSq (a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ : ℝ) :
    mvDetReal (algebraMap ℝ _ (expCl21AS a₁ a₂ a₃ a₁₂ a₁₃ a₂₃) +
        expCl21AI a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ • pseudoscalarI 2 1 rfl) =
      expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 * expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ ^ 2 := by
  rw [cl21_det_center, ← cl21_aPosSq_eq, ← cl21_aNegSq_eq]

private lemma cl21_center_mul_self (aR aP : ℝ) :
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) aR + aP • pseudoscalarI 2 1 rfl) *
      (algebraMap ℝ _ aR + aP • pseudoscalarI 2 1 rfl) =
    algebraMap ℝ _ (aR ^ 2 + aP ^ 2) + (2 * aR * aP) • pseudoscalarI 2 1 rfl := by
  have hmk : ∀ r p : ℝ,
      algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) r + p • pseudoscalarI 2 1 rfl =
        mkMV 2 1 rfl r 0 0 0 0 0 0 p := by
    intro r p
    rw [mkMV_def]
    simp only [zero_smul, add_zero]
  rw [hmk, hmk, mkMV_mul]
  simp only [sigWeight_21]
  congr 1 <;> ring

/-- Positive square-root branch of the center `a_S + a_I I` in `Cl(2, 1)` (`Eq. (5.3)`). -/
theorem cl21_center_sqrt_pos_branch {aS aI ε : ℝ} (hgt : aI ^ 2 < aS ^ 2)
    (hpos : 0 < aS + Real.sqrt (aS ^ 2 - aI ^ 2)) (hε : ε ^ 2 = 1) :
    let d := Real.sqrt (aS ^ 2 - aI ^ 2)
    let denom := Real.sqrt 2 * Real.sqrt (aS + d)
    let aR := ε * ((aS + d) / denom)
    let aP := ε * (aI / denom)
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) aR + aP • pseudoscalarI 2 1 rfl) *
        (algebraMap ℝ _ aR + aP • pseudoscalarI 2 1 rfl) =
      algebraMap ℝ _ aS + aI • pseudoscalarI 2 1 rfl ∧
    (aR + aP) ^ 2 = aS + aI ∧
    (aR - aP) ^ 2 = aS - aI := by
  dsimp only
  set d := Real.sqrt (aS ^ 2 - aI ^ 2)
  have hd_sq : d ^ 2 = aS ^ 2 - aI ^ 2 := Real.sq_sqrt (by linarith)
  have hden_sq : (Real.sqrt 2 * Real.sqrt (aS + d)) ^ 2 = 2 * (aS + d) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le]
  set denom := Real.sqrt 2 * Real.sqrt (aS + d)
  set aR := ε * ((aS + d) / denom)
  set aP := ε * (aI / denom)
  have hsum_sq : aR ^ 2 + aP ^ 2 = aS := by
    have h1 : aR ^ 2 + aP ^ 2 = ε ^ 2 * (((aS + d) ^ 2 + aI ^ 2) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    linear_combination hd_sq
  have hprod : 2 * aR * aP = aI := by
    have h1 : 2 * aR * aP = ε ^ 2 * ((2 * (aS + d) * aI) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cl21_center_mul_self, hsum_sq, hprod]
  · linear_combination hsum_sq + hprod
  · linear_combination hsum_sq - hprod

/-- Negative square-root branch of the center `a_S + a_I I` in `Cl(2, 1)` (`Eq. (5.3)`). -/
theorem cl21_center_sqrt_neg_branch {aS aI ε : ℝ} (hgt : aI ^ 2 < aS ^ 2)
    (hpos : 0 < aS - Real.sqrt (aS ^ 2 - aI ^ 2)) (hε : ε ^ 2 = 1) :
    let d := Real.sqrt (aS ^ 2 - aI ^ 2)
    let denom := Real.sqrt 2 * Real.sqrt (aS - d)
    let aR := ε * ((aS - d) / denom)
    let aP := ε * (aI / denom)
    (algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) aR + aP • pseudoscalarI 2 1 rfl) *
        (algebraMap ℝ _ aR + aP • pseudoscalarI 2 1 rfl) =
      algebraMap ℝ _ aS + aI • pseudoscalarI 2 1 rfl ∧
    (aR + aP) ^ 2 = aS + aI ∧
    (aR - aP) ^ 2 = aS - aI := by
  dsimp only
  set d := Real.sqrt (aS ^ 2 - aI ^ 2)
  have hd_sq : d ^ 2 = aS ^ 2 - aI ^ 2 := Real.sq_sqrt (by linarith)
  have hden_sq : (Real.sqrt 2 * Real.sqrt (aS - d)) ^ 2 = 2 * (aS - d) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le]
  set denom := Real.sqrt 2 * Real.sqrt (aS - d)
  set aR := ε * ((aS - d) / denom)
  set aP := ε * (aI / denom)
  have hsum_sq : aR ^ 2 + aP ^ 2 = aS := by
    have h1 : aR ^ 2 + aP ^ 2 = ε ^ 2 * (((aS - d) ^ 2 + aI ^ 2) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    linear_combination hd_sq
  have hprod : 2 * aR * aP = aI := by
    have h1 : 2 * aR * aP = ε ^ 2 * ((2 * (aS - d) * aI) / denom ^ 2) := by
      simp only [aR, aP]
      ring
    rw [h1, hε, one_mul, hden_sq, div_eq_iff (by linarith)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cl21_center_mul_self, hsum_sq, hprod]
  · linear_combination hsum_sq + hprod
  · linear_combination hsum_sq - hprod

/-- Special case `a₊^2 = 0` of `Theorem 5.1`, replacing `co(a₊^2)` and `si(a₊^2)` by `1`
(`Subsection 5.1`). -/
theorem exp_cl21_of_aPosSq_eq_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let am2 := expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let ep := Real.exp a₁₂₃
    let em := Real.exp (-a₁₂₃)
    let s := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 2 1 rfl
        (s * (ep + em * cl21Co am2))
        (s * (ep * (a₁ + a₂₃) + em * (a₁ - a₂₃) * cl21Si am2))
        (s * (ep * (a₂ - a₁₃) + em * (a₂ + a₁₃) * cl21Si am2))
        (s * (ep * (a₃ - a₁₂) + em * (a₃ + a₁₂) * cl21Si am2))
        (s * (-ep * (a₃ - a₁₂) + em * (a₃ + a₁₂) * cl21Si am2))
        (s * (-ep * (a₂ - a₁₃) + em * (a₂ + a₁₃) * cl21Si am2))
        (s * (ep * (a₁ + a₂₃) - em * (a₁ - a₂₃) * cl21Si am2))
        (s * (ep - em * cl21Co am2)) := by
  rw [exp_cl21, expCl21Coeffs_def]
  dsimp only
  rw [hap, cl21Co_zero, cl21Si_zero]
  simp only [mul_one]

/-- Special case `a₋^2 = 0` of `Theorem 5.1`, replacing `co(a₋^2)` and `si(a₋^2)` by `1`
(`Subsection 5.1`). -/
theorem exp_cl21_of_aNegSq_eq_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (ham : expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let ap2 := expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃
    let ep := Real.exp a₁₂₃
    let em := Real.exp (-a₁₂₃)
    let s := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 2 1 rfl
        (s * (ep * cl21Co ap2 + em))
        (s * (ep * (a₁ + a₂₃) * cl21Si ap2 + em * (a₁ - a₂₃)))
        (s * (ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃)))
        (s * (ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂)))
        (s * (-ep * (a₃ - a₁₂) * cl21Si ap2 + em * (a₃ + a₁₂)))
        (s * (-ep * (a₂ - a₁₃) * cl21Si ap2 + em * (a₂ + a₁₃)))
        (s * (ep * (a₁ + a₂₃) * cl21Si ap2 - em * (a₁ - a₂₃)))
        (s * (ep * cl21Co ap2 - em)) := by
  rw [exp_cl21, expCl21Coeffs_def]
  dsimp only
  rw [ham, cl21Co_zero, cl21Si_zero]
  simp only [mul_one]

/-- Special case `a₊^2 = a₋^2 = 0` of `Theorem 5.1` (`Subsection 5.1`). -/
theorem exp_cl21_of_both_zero (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ)
    (hap : expCl21APosSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0)
    (ham : expCl21ANegSq a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ = 0) :
    let ep := Real.exp a₁₂₃
    let em := Real.exp (-a₁₂₃)
    let s := (1 / 2 : ℝ) * Real.exp a₀
    NormedSpace.exp (mkMV 2 1 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV 2 1 rfl
        (s * (ep + em))
        (s * (ep * (a₁ + a₂₃) + em * (a₁ - a₂₃)))
        (s * (ep * (a₂ - a₁₃) + em * (a₂ + a₁₃)))
        (s * (ep * (a₃ - a₁₂) + em * (a₃ + a₁₂)))
        (s * (-ep * (a₃ - a₁₂) + em * (a₃ + a₁₂)))
        (s * (-ep * (a₂ - a₁₃) + em * (a₂ + a₁₃)))
        (s * (ep * (a₁ + a₂₃) - em * (a₁ - a₂₃)))
        (s * (ep - em)) := by
  rw [exp_cl21_of_aPosSq_eq_zero a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ hap]
  dsimp only
  rw [ham, cl21Co_zero, cl21Si_zero]
  simp only [mul_one]

end Papers.arxiv_2104_01905
