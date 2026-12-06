module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Complex Logarithm Branches, Fractional Powers, and Section 2 Remarks for `arXiv:2104.06124`

Branches of the argument in `[0, 2π)`, indexed logarithm branches `cauchyBranchLog k`, complex
powers `cauchyBranchPow k z p = exp (p * cauchyBranchLog k z)`, regularity on the slit plane
`ℂ \ [0, ∞)` and the closed upper half-plane, and the two Section 2 remarks of Yuichi Akaoka,
Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*,
`arXiv:2104.06124` (`3-confidence_disc-revised.tex`).

## Main declarations

* `cauchyBranchArg`: `[0, 2π)` argument on `ℂ`.
* `cauchyBranchLog`: `k`-indexed complex logarithm on `ℂ \ {0}` (totalized to `0` at `0`).
* `cauchyBranchPow`: `k`-indexed real-exponent complex power on `ℂ`.
* `remark_branch_one_third_table`, `remark_branch_one_third_not_simul`: Section 2 remark on
  branches of `1 ^ (1 / 3)` and `(-1) ^ (1 / 3)`.
* `remark_geometricMean_ne_pow_prod`: Section 2 remark showing `∏ X_j ^ (1 / N)` differs in
  general from `(∏ X_j) ^ (1 / N)`.

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`):
* Section 2 (`lines 204–215`): `cauchyBranchArg`, `cauchyBranchLog`, `cauchyBranchPow`.
* Section 2 Remark (`lines 216–238`): `remark_branch_one_third_table`,
  `remark_branch_one_third_not_simul`.
* Section 2 Remark 2.2 (`lines 290–295`):
  `remark_geometricMean_ne_pow_prod`.

## Formalization Notes

None in this module; see `README.md ## Formalization Notes` for paper notes.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Argument Branch `[0, 2π)` on `ℂ` -/

/-- Argument in `[0, 2π)` corresponding to `0 ≤ arg z < 2π` on `ℂ`. -/
@[nolint defsWithUnderscore]
def cauchyBranchArg (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

theorem cauchyBranchArg_def (z : ℂ) :
    cauchyBranchArg z =
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by rfl

/-- `cauchyBranchArg z` is always nonnegative. -/
theorem cauchyBranchArg_nonneg (z : ℂ) : 0 ≤ cauchyBranchArg z := by
  rw [cauchyBranchArg_def]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z]

/-- `cauchyBranchArg z` is strictly less than `2 * π`. -/
theorem cauchyBranchArg_lt_two_pi (z : ℂ) : cauchyBranchArg z < 2 * Real.pi := by
  rw [cauchyBranchArg_def]
  split_ifs with h
  · exact (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos])
  · linarith [not_le.mp h]

/-- On the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`, `cauchyBranchArg z` equals
`Complex.arg z`. -/
theorem cauchyBranchArg_eq_arg_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    cauchyBranchArg z = Complex.arg z := by
  rw [cauchyBranchArg_def, ite_eq_left_iff.mpr]
  intro hnot
  exact False.elim (hnot (Complex.arg_nonneg_iff.mpr hz))

/-- On the open lower half-plane `{z : ℂ | z.im < 0}`, `cauchyBranchArg z = Complex.arg z + 2π`. -/
theorem cauchyBranchArg_eq_arg_add_two_pi_of_im_neg {z : ℂ} (hz : z.im < 0) :
    cauchyBranchArg z = Complex.arg z + 2 * Real.pi := by
  rw [cauchyBranchArg_def, ite_eq_right_iff.mpr]
  intro hle
  exact False.elim ((not_le.mpr (Complex.arg_neg_iff.mpr hz)) hle)

/-- For `z` in the open upper half-plane (`0 < z.im`), `0 < cauchyBranchArg z`. -/
theorem cauchyBranchArg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < cauchyBranchArg z := by
  rw [cauchyBranchArg_eq_arg_of_im_nonneg hz.le]
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) ?_
  intro h
  exact hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2

/-- For `z` in the open upper half-plane (`0 < z.im`), `cauchyBranchArg z < π`. -/
theorem cauchyBranchArg_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) : cauchyBranchArg z < Real.pi := by
  rw [cauchyBranchArg_eq_arg_of_im_nonneg hz.le]
  exact Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')

/-- For `z` in the open upper half-plane (`0 < z.im`), `cauchyBranchArg z ∈ (0, π)`. -/
theorem cauchyBranchArg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    cauchyBranchArg z ∈ Ioo 0 Real.pi :=
  ⟨cauchyBranchArg_pos_of_im_pos hz, cauchyBranchArg_lt_pi_of_im_pos hz⟩

@[simp]
theorem cauchyBranchArg_ofReal_pos {x : ℝ} (hx : 0 < x) : cauchyBranchArg (x : ℂ) = 0 := by
  rw [cauchyBranchArg_eq_arg_of_im_nonneg (by simp), Complex.arg_ofReal_of_nonneg hx.le]

@[simp]
theorem cauchyBranchArg_ofReal_neg {x : ℝ} (hx : x < 0) :
    cauchyBranchArg (x : ℂ) = Real.pi := by
  rw [cauchyBranchArg_eq_arg_of_im_nonneg (by simp), Complex.arg_ofReal_of_neg hx]

/-- Off `[0, ∞)`, `cauchyBranchArg z = Complex.arg (-z) + π`. -/
theorem cauchyBranchArg_eq_arg_neg_add_pi {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0)) :
    cauchyBranchArg z = Complex.arg (-z) + Real.pi := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [cauchyBranchArg_eq_arg_add_two_pi_of_im_neg him,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
    ring
  · have hre : z.re < 0 := lt_of_not_ge fun h ↦ hz ⟨h, him⟩
    rw [cauchyBranchArg_eq_arg_of_im_nonneg him.symm.le,
      Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨him, hre⟩)]
    ring
  · rw [cauchyBranchArg_eq_arg_of_im_nonneg him.le,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
    ring

/-- For `0 < z.im`, `cauchyBranchArg (conj z) = 2 * π - cauchyBranchArg z`. -/
theorem cauchyBranchArg_conj_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    cauchyBranchArg (conj z) = 2 * Real.pi - cauchyBranchArg z := by
  have him_neg : (conj z).im < 0 := by simp [hz]
  rw [cauchyBranchArg_eq_arg_add_two_pi_of_im_neg him_neg,
    cauchyBranchArg_eq_arg_of_im_nonneg hz.le, Complex.arg_conj]
  have hne : z.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  ring

/-- For `0 < z.im`, `cauchyBranchArg (-z) = cauchyBranchArg z + π`. -/
theorem cauchyBranchArg_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    cauchyBranchArg (-z) = cauchyBranchArg z + Real.pi := by
  have him_neg : (-z).im < 0 := by simp [hz]
  rw [cauchyBranchArg_eq_arg_add_two_pi_of_im_neg him_neg,
    cauchyBranchArg_eq_arg_of_im_nonneg hz.le, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  ring

/-- For `0 < z.im`, `cauchyBranchArg (conj z) = cauchyBranchArg (-conj z) + π`. -/
theorem cauchyBranchArg_conj_eq_neg_conj_add_pi {z : ℂ} (hz : 0 < z.im) :
    cauchyBranchArg (conj z) = cauchyBranchArg (-conj z) + Real.pi := by
  have him_pos : 0 < (-conj z).im := by simp [hz]
  simpa using cauchyBranchArg_neg_of_im_pos him_pos

/-- On `{z : ℂ | 0 ≤ z.im} \ {0}`, `cauchyBranchArg z = Real.arccos (z.re / ‖z‖)`. -/
theorem cauchyBranchArg_eq_arccos_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) :
    cauchyBranchArg z = Real.arccos (z.re / ‖z‖) := by
  rw [cauchyBranchArg_eq_arg_of_im_nonneg hz, ← Complex.cos_arg hz0]
  exact (Real.arccos_cos (Complex.arg_nonneg_iff.mpr hz) (Complex.arg_le_pi z)).symm

/-- `cauchyBranchArg` is continuous on `{z : ℂ | 0 ≤ z.im} \ {0}`. -/
theorem continuousOn_cauchyBranchArg_uhp_cl :
    ContinuousOn cauchyBranchArg ({z : ℂ | 0 ≤ z.im} \ {0}) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ Real.arccos (z.re / ‖z‖))
      ({z : ℂ | 0 ≤ z.im} \ {0}) :=
    Real.continuous_arccos.comp_continuousOn
      (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn fun z hz ↦
        norm_ne_zero_iff.mpr hz.2)
  exact hcont.congr fun z hz ↦ cauchyBranchArg_eq_arccos_of_im_nonneg hz.1 hz.2

/-- `cauchyBranchArg` is Borel measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_cauchyBranchArg : Measurable cauchyBranchArg := by
  have heq : cauchyBranchArg = fun z ↦
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi :=
    funext cauchyBranchArg_def
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const Complex.measurable_arg)
    Complex.measurable_arg (Complex.measurable_arg.add_const (2 * Real.pi))

/-! ### 2. Indexed Logarithm Branches `cauchyBranchLog k` -/

/-- The `k`-th branch of the complex logarithm on `ℂ \ {0}` using `0 ≤ arg z < 2π`
(totalized to `0` at `z = 0`). -/
@[nolint defsWithUnderscore]
def cauchyBranchLog (k : ℤ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else (Real.log ‖z‖ : ℂ) +
    ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I

theorem cauchyBranchLog_def (k : ℤ) :
    cauchyBranchLog k = fun z ↦
      if z = 0 then 0
      else (Real.log ‖z‖ : ℂ) +
        ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by rfl

@[simp]
theorem cauchyBranchLog_zero (k : ℤ) : cauchyBranchLog k 0 = 0 := by
  simp [cauchyBranchLog_def]

theorem cauchyBranchLog_of_ne_zero (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    cauchyBranchLog k z =
      (Real.log ‖z‖ : ℂ) +
        ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  rw [cauchyBranchLog_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)

@[simp]
theorem cauchyBranchLog_re (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (cauchyBranchLog k z).re = Real.log ‖z‖ := by
  rw [cauchyBranchLog_of_ne_zero k hz]
  simp

@[simp]
theorem cauchyBranchLog_im (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (cauchyBranchLog k z).im = cauchyBranchArg z + 2 * (k : ℝ) * Real.pi := by
  rw [cauchyBranchLog_of_ne_zero k hz]
  simp

/-- Branch shift relation: `cauchyBranchLog k z = cauchyBranchLog 0 z + 2kπi` for `z ≠ 0`. -/
theorem cauchyBranchLog_eq_zero_add (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    cauchyBranchLog k z =
      cauchyBranchLog 0 z + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [cauchyBranchLog_re _ hz]
  · simp [cauchyBranchLog_im _ hz]

/-- On `{z : ℂ | 0 ≤ z.im} \ {0}`, `cauchyBranchLog k z = Complex.log z + 2kπi`. -/
theorem cauchyBranchLog_eq_log_add_of_im_nonneg (k : ℤ) {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) :
    cauchyBranchLog k z =
      Complex.log z + ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [cauchyBranchLog_re _ hz0, Complex.log_re]
  · rw [cauchyBranchLog_im _ hz0, cauchyBranchArg_eq_arg_of_im_nonneg hz]
    simp [Complex.log_im]

/-- Off `[0, ∞)`, `cauchyBranchLog k z = Complex.log (-z) + (2k + 1)πi`. -/
theorem cauchyBranchLog_eq_log_neg_add (k : ℤ) {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0)) :
    cauchyBranchLog k z =
      Complex.log (-z) + (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  apply Complex.ext
  · simp [cauchyBranchLog_re _ hz0, Complex.log_re]
  · rw [cauchyBranchLog_im _ hz0, cauchyBranchArg_eq_arg_neg_add_pi hz]
    simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    ring

/-- `Complex.exp (cauchyBranchLog k z) = z` for all `z ≠ 0` and all branches `k : ℤ`. -/
@[simp]
theorem exp_cauchyBranchLog (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (cauchyBranchLog k z) = z := by
  rw [cauchyBranchLog_of_ne_zero k hz, Complex.exp_add, Complex.exp_ofReal_mul_I,
    ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
  have hcos : Real.cos (cauchyBranchArg z + 2 * (k : ℝ) * Real.pi) = Real.cos (Complex.arg z) := by
    rw [cauchyBranchArg_def]
    split_ifs
    · convert Real.cos_add_int_mul_two_pi (Complex.arg z) k using 2; ring
    · convert Real.cos_add_int_mul_two_pi (Complex.arg z) (k + 1) using 2; push_cast; ring
  have hsin : Real.sin (cauchyBranchArg z + 2 * (k : ℝ) * Real.pi) = Real.sin (Complex.arg z) := by
    rw [cauchyBranchArg_def]
    split_ifs
    · convert Real.sin_add_int_mul_two_pi (Complex.arg z) k using 2; ring
    · convert Real.sin_add_int_mul_two_pi (Complex.arg z) (k + 1) using 2; push_cast; ring
  rw [hcos, hsin, Complex.cos_arg hz, Complex.sin_arg]
  apply Complex.ext <;> simp <;> field_simp [norm_ne_zero_iff.mpr hz]

/-- On real `x ≠ 0`, `cauchyBranchLog k x = log |x| + (1_{x < 0} π + 2kπ) i`. -/
theorem cauchyBranchLog_ofReal (k : ℤ) {x : ℝ} (hx : x ≠ 0) :
    cauchyBranchLog k (x : ℂ) =
      (Real.log |x| : ℂ) +
        (((if x < 0 then Real.pi else 0) + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  rw [cauchyBranchLog_of_ne_zero k (Complex.ofReal_ne_zero.mpr hx)]
  rcases hx.lt_or_gt with hlt | hgt
  · rw [cauchyBranchArg_ofReal_neg hlt]
    simp [hlt, Real.norm_eq_abs]
  · rw [cauchyBranchArg_ofReal_pos hgt]
    simp [not_lt.mpr hgt.le, Real.norm_eq_abs]

/-- Primary branch (`k = 0`) logarithm on real `x ≠ 0`: `log |x| + 1_{x < 0} π i`. -/
theorem cauchyBranchLog_zero_ofReal {x : ℝ} (hx : x ≠ 0) :
    cauchyBranchLog 0 (x : ℂ) =
      (Real.log |x| : ℂ) + (if x < 0 then (Real.pi : ℂ) * Complex.I else 0) := by
  rw [cauchyBranchLog_ofReal 0 hx]
  split_ifs <;> simp

/-- Derivative `z⁻¹` of `cauchyBranchLog k` everywhere on `ℂ \ [0, ∞)`. -/
theorem hasDerivAt_cauchyBranchLog (k : ℤ) {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0)) :
    HasDerivAt (cauchyBranchLog k) z⁻¹ z := by
  have hslit : -z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : z.im = 0
    · exact Or.inl (by simp [lt_of_not_ge fun h ↦ hz ⟨h, him⟩])
    · exact Or.inr (by simp [him])
  have hlog : HasDerivAt (fun w : ℂ ↦
      Complex.log (-w) + (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I) z⁻¹ z := by
    have hcomp : HasDerivAt (fun w : ℂ ↦ Complex.log (-w)) ((-z)⁻¹ * -1) z :=
      (Complex.hasDerivAt_log hslit).comp z (hasDerivAt_id z).neg
    have hinv : (-z)⁻¹ * -1 = z⁻¹ := by rw [inv_neg, neg_mul_neg, mul_one]
    rw [hinv] at hcomp
    simpa using hcomp.add_const ((((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I)
  have hev : (fun w ↦ Complex.log (-w) +
      (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I) =ᶠ[𝓝 z] cauchyBranchLog k := by
    have hopen : IsOpen {w : ℂ | -w ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage continuous_neg
    filter_upwards [hopen.mem_nhds hslit] with w hw
    have hw' : ¬ (0 ≤ w.re ∧ w.im = 0) := by
      have hw_mem : -w ∈ Complex.slitPlane := hw
      rw [Complex.mem_slitPlane_iff] at hw_mem
      rintro ⟨hre, him⟩
      rcases hw_mem with hlt | hne
      · simp at hlt; linarith
      · simp [him] at hne
    exact (cauchyBranchLog_eq_log_neg_add k hw').symm
  exact hlog.congr_of_eventuallyEq hev.symm

/-- `cauchyBranchLog k` is holomorphic on `ℂ \ [0, ∞)`. -/
theorem differentiableOn_cauchyBranchLog_compl_nonneg (k : ℤ) :
    DifferentiableOn ℂ (cauchyBranchLog k) {z : ℂ | ¬ (0 ≤ z.re ∧ z.im = 0)} :=
  fun _ hz ↦ (hasDerivAt_cauchyBranchLog k hz).differentiableAt.differentiableWithinAt

/-- `cauchyBranchLog k` is holomorphic on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_cauchyBranchLog_uhp (k : ℤ) :
    DifferentiableOn ℂ (cauchyBranchLog k) {z : ℂ | 0 < z.im} :=
  (differentiableOn_cauchyBranchLog_compl_nonneg k).mono fun _ hz h ↦ hz.ne' h.2

/-- `cauchyBranchLog k` is continuous on `{z : ℂ | 0 ≤ z.im} \ {0}`. -/
theorem continuousOn_cauchyBranchLog_uhp_cl (k : ℤ) :
    ContinuousOn (cauchyBranchLog k) ({z : ℂ | 0 ≤ z.im} \ {0}) := by
  have h1 : ContinuousOn (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) ({z : ℂ | 0 ≤ z.im} \ {0}) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuousOn_log.comp continuous_norm.continuousOn) fun z hz ↦
        norm_ne_zero_iff.mpr hz.2)
  have h2 : ContinuousOn
      (fun z : ℂ ↦ ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)
      ({z : ℂ | 0 ≤ z.im} \ {0}) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_cauchyBranchArg_uhp_cl.add continuousOn_const)).mul continuousOn_const
  exact (h1.add h2).congr fun z hz ↦ cauchyBranchLog_of_ne_zero k hz.2

@[fun_prop]
theorem measurable_cauchyBranchLog (k : ℤ) : Measurable (cauchyBranchLog k) := by
  rw [cauchyBranchLog_def]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have h1 : Measurable (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp continuous_norm.measurable)
  have h2 : Measurable (fun z : ℂ ↦
      ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_cauchyBranchArg.add measurable_const)).mul_const Complex.I
  exact h1.add h2

/-- Norm bound on `cauchyBranchLog k z` for `z ≠ 0`. -/
theorem norm_cauchyBranchLog_le (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖cauchyBranchLog k z‖ ≤ |Real.log ‖z‖| + (|2 * (k : ℝ)| + 2) * Real.pi := by
  rw [cauchyBranchLog_of_ne_zero k hz]
  have h2 : ‖((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖ =
      |cauchyBranchArg z + 2 * (k : ℝ) * Real.pi| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc ‖(Real.log ‖z‖ : ℂ) +
        ((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(Real.log ‖z‖ : ℂ)‖ +
          ‖((cauchyBranchArg z + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |cauchyBranchArg z + 2 * (k : ℝ) * Real.pi| := by
        rw [Complex.norm_real, Real.norm_eq_abs, h2]
    _ ≤ |Real.log ‖z‖| + (|cauchyBranchArg z| + |2 * (k : ℝ) * Real.pi|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ |Real.log ‖z‖| + (2 * Real.pi + |2 * (k : ℝ)| * Real.pi) := by
        have h1 : |cauchyBranchArg z| ≤ 2 * Real.pi := by
          rw [abs_of_nonneg (cauchyBranchArg_nonneg z)]
          exact (cauchyBranchArg_lt_two_pi z).le
        have h3 : |2 * (k : ℝ) * Real.pi| = |2 * (k : ℝ)| * Real.pi := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
        linarith
    _ = |Real.log ‖z‖| + (|2 * (k : ℝ)| + 2) * Real.pi := by ring

/-! ### 3. Indexed Complex Powers `cauchyBranchPow k z p` -/

/-- The `k`-th branch of `z ^ p` for `z : ℂ`, `p : ℝ`, defined as `exp (p * cauchyBranchLog k z)`
for `z ≠ 0` (and `1` if `p = 0`, `0` otherwise when `z = 0`). -/
@[nolint defsWithUnderscore]
def cauchyBranchPow (k : ℤ) (z : ℂ) (p : ℝ) : ℂ :=
  if z = 0 then (if p = 0 then 1 else 0)
  else Complex.exp ((p : ℂ) * cauchyBranchLog k z)

theorem cauchyBranchPow_def (k : ℤ) (z : ℂ) (p : ℝ) :
    cauchyBranchPow k z p =
      if z = 0 then (if p = 0 then 1 else 0)
      else Complex.exp ((p : ℂ) * cauchyBranchLog k z) := by rfl

@[simp]
theorem cauchyBranchPow_zero_base (k : ℤ) {p : ℝ} (hp : p ≠ 0) :
    cauchyBranchPow k 0 p = 0 := by
  simp [cauchyBranchPow_def, hp]

@[simp]
theorem cauchyBranchPow_exp_zero (k : ℤ) (z : ℂ) :
    cauchyBranchPow k z 0 = 1 := by
  rw [cauchyBranchPow_def]
  by_cases hz : z = 0 <;> simp [hz]

theorem cauchyBranchPow_of_ne_zero (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    cauchyBranchPow k z p = Complex.exp ((p : ℂ) * cauchyBranchLog k z) := by
  rw [cauchyBranchPow_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)

@[simp]
theorem cauchyBranchPow_ne_zero (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    cauchyBranchPow k z p ≠ 0 := by
  rw [cauchyBranchPow_of_ne_zero k hz p]
  exact Complex.exp_ne_zero _

/-- For `z ≠ 0`, `‖cauchyBranchPow k z p‖ = ‖z‖ ^ p`. -/
theorem norm_cauchyBranchPow (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    ‖cauchyBranchPow k z p‖ = ‖z‖ ^ p := by
  rw [cauchyBranchPow_of_ne_zero k hz p, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    cauchyBranchLog_re k hz, mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-- For real `x` and `p > 0`, `‖cauchyBranchPow k (x : ℂ) p‖ = |x| ^ p`. -/
theorem norm_cauchyBranchPow_ofReal (k : ℤ) (x : ℝ) {p : ℝ} (hp : 0 < p) :
    ‖cauchyBranchPow k (x : ℂ) p‖ = |x| ^ p := by
  by_cases hx : x = 0
  · subst hx
    rw [Complex.ofReal_zero, cauchyBranchPow_zero_base k hp.ne', norm_zero, abs_zero,
      Real.zero_rpow hp.ne']
  · rw [norm_cauchyBranchPow k (Complex.ofReal_ne_zero.mpr hx) p, Complex.norm_real,
      Real.norm_eq_abs]

/-- Power-addition law for `cauchyBranchPow k z` (`z ≠ 0`). -/
theorem cauchyBranchPow_add (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p q : ℝ) :
    cauchyBranchPow k z (p + q) = cauchyBranchPow k z p * cauchyBranchPow k z q := by
  simp only [cauchyBranchPow_of_ne_zero k hz, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Negation exponent law for `cauchyBranchPow k z` (`z ≠ 0`). -/
theorem cauchyBranchPow_neg (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    cauchyBranchPow k z (-p) = (cauchyBranchPow k z p)⁻¹ := by
  simp only [cauchyBranchPow_of_ne_zero k hz, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

/-- Natural-power law `(cauchyBranchPow k z p) ^ n = cauchyBranchPow k z (n * p)` for `n ≥ 1`. -/
theorem cauchyBranchPow_pow_nat (k : ℤ) (z : ℂ) (p : ℝ) {n : ℕ} (hn : 0 < n) :
    cauchyBranchPow k z p ^ n = cauchyBranchPow k z ((n : ℝ) * p) := by
  by_cases hz : z = 0
  · subst hz
    by_cases hp : p = 0
    · subst hp; simp
    · have hnp : (n : ℝ) * p ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hp
      simp [hp, hnp, zero_pow hn.ne']
  · simp only [cauchyBranchPow_of_ne_zero k hz, ← Complex.exp_nat_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, mul_assoc]

@[simp]
theorem cauchyBranchPow_one (k : ℤ) (z : ℂ) : cauchyBranchPow k z 1 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [cauchyBranchPow_of_ne_zero k hz 1, Complex.ofReal_one, one_mul, exp_cauchyBranchLog k hz]

/-- `(cauchyBranchPow k z (N⁻¹)) ^ N = z` for `0 < N`. -/
theorem cauchyBranchPow_inv_pow_nat (k : ℤ) (z : ℂ) {N : ℕ} (hN : 0 < N) :
    cauchyBranchPow k z ((N : ℝ)⁻¹) ^ N = z := by
  rw [cauchyBranchPow_pow_nat k z ((N : ℝ)⁻¹) hN,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), cauchyBranchPow_one]

/-- Branch shift for `cauchyBranchPow`: for `z ≠ 0`, switching from branch `0` to `k` multiplies
by `exp (2 * k * p * π * I)`. -/
theorem cauchyBranchPow_eq_zero_mul (k : ℤ) {z : ℂ} (hz : z ≠ 0) (p : ℝ) :
    cauchyBranchPow k z p =
      Complex.exp (((2 * (k : ℝ) * p * Real.pi : ℝ) : ℂ) * Complex.I) *
        cauchyBranchPow 0 z p := by
  rw [cauchyBranchPow_of_ne_zero k hz p, cauchyBranchPow_of_ne_zero 0 hz p,
    cauchyBranchLog_eq_zero_add k hz, mul_add, Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1; congr 1
  push_cast; ring

/-- On positive reals `0 < x`, the primary branch `k = 0` coincides with `Real.rpow`. -/
theorem cauchyBranchPow_zero_ofReal_pos {x : ℝ} (hx : 0 < x) (p : ℝ) :
    cauchyBranchPow 0 (x : ℂ) p = ((x ^ p : ℝ) : ℂ) := by
  rw [cauchyBranchPow_of_ne_zero 0 (Complex.ofReal_ne_zero.mpr hx.ne') p,
    cauchyBranchLog_zero_ofReal hx.ne']
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hx.le) h)), add_zero,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx, abs_of_pos hx, mul_comm]

/-- On negative reals `x < 0`, the primary branch `k = 0` is `exp (p * π * I) * (-x) ^ p`. -/
theorem cauchyBranchPow_zero_ofReal_neg {x : ℝ} (hx : x < 0) (p : ℝ) :
    cauchyBranchPow 0 (x : ℂ) p =
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) * ((((-x) ^ p : ℝ)) : ℂ) := by
  rw [cauchyBranchPow_of_ne_zero 0 (Complex.ofReal_ne_zero.mpr hx.ne) p,
    cauchyBranchLog_zero_ofReal hx.ne]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), abs_of_neg hx, mul_add, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm p (Real.log (-x)),
    ← Real.rpow_def_of_pos (neg_pos.mpr hx), mul_comm (Complex.exp _)]
  congr 1; congr 1; ring

/-- For `0 < z.im`, `cauchyBranchPow k (-z) p = exp (p * π * I) * cauchyBranchPow k z p`. -/
theorem cauchyBranchPow_neg_of_im_pos (k : ℤ) {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    cauchyBranchPow k (-z) p =
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) * cauchyBranchPow k z p := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  rw [cauchyBranchPow_of_ne_zero k hnz0 p, cauchyBranchPow_of_ne_zero k hz0 p,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [cauchyBranchLog_re _ hz0, cauchyBranchLog_re _ hnz0]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.add_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, cauchyBranchLog_im _ hz0, cauchyBranchLog_im _ hnz0,
      cauchyBranchArg_neg_of_im_pos hz]
    ring

/-- For `0 < z.im`, `cauchyBranchPow k (conj z) p` equals
`exp (p * π * I) * cauchyBranchPow k (-conj z) p`. -/
theorem cauchyBranchPow_conj_of_im_pos (k : ℤ) {z : ℂ} (hz : 0 < z.im) (p : ℝ) :
    cauchyBranchPow k (conj z) p =
      Complex.exp ((p : ℂ) * (Real.pi : ℂ) * Complex.I) * cauchyBranchPow k (-conj z) p := by
  have him : 0 < (-conj z).im := by simp [hz]
  simpa using cauchyBranchPow_neg_of_im_pos k him p

/-- Derivative `(p : ℂ) * cauchyBranchPow k z p * z⁻¹` of `z ↦ cauchyBranchPow k z p` on
`ℂ \ [0, ∞)`. -/
theorem hasDerivAt_cauchyBranchPow (k : ℤ) (p : ℝ) {z : ℂ} (hz : ¬ (0 ≤ z.re ∧ z.im = 0)) :
    HasDerivAt (fun w ↦ cauchyBranchPow k w p) ((p : ℂ) * cauchyBranchPow k z p * z⁻¹) z := by
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hexp : HasDerivAt (fun w ↦ Complex.exp ((p : ℂ) * cauchyBranchLog k w))
      ((p : ℂ) * Complex.exp ((p : ℂ) * cauchyBranchLog k z) * z⁻¹) z := by
    have hd := ((hasDerivAt_cauchyBranchLog k hz).const_mul (p : ℂ)).cexp
    convert hd using 1; ring
  have hev : (fun w ↦ Complex.exp ((p : ℂ) * cauchyBranchLog k w)) =ᶠ[𝓝 z]
      fun w ↦ cauchyBranchPow k w p := by
    filter_upwards [(isOpen_compl_singleton.mem_nhds hz0)] with w hw
    exact (cauchyBranchPow_of_ne_zero k hw p).symm
  rw [← cauchyBranchPow_of_ne_zero k hz0 p] at hexp
  exact hexp.congr_of_eventuallyEq hev.symm

/-- `z ↦ cauchyBranchPow k z p` is holomorphic on `ℂ \ [0, ∞)`. -/
theorem differentiableOn_cauchyBranchPow_compl_nonneg (k : ℤ) (p : ℝ) :
    DifferentiableOn ℂ (fun z ↦ cauchyBranchPow k z p) {z : ℂ | ¬ (0 ≤ z.re ∧ z.im = 0)} :=
  fun _ hz ↦ (hasDerivAt_cauchyBranchPow k p hz).differentiableAt.differentiableWithinAt

/-- `z ↦ cauchyBranchPow k z p` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_cauchyBranchPow_uhp (k : ℤ) (p : ℝ) :
    DifferentiableOn ℂ (fun z ↦ cauchyBranchPow k z p) {z : ℂ | 0 < z.im} :=
  (differentiableOn_cauchyBranchPow_compl_nonneg k p).mono fun _ hz h ↦ hz.ne' h.2

/-- `z ↦ cauchyBranchPow k z p` is continuous on `{z : ℂ | 0 ≤ z.im} \ {0}`. -/
theorem continuousOn_cauchyBranchPow_uhp_cl (k : ℤ) (p : ℝ) :
    ContinuousOn (fun z ↦ cauchyBranchPow k z p) ({z : ℂ | 0 ≤ z.im} \ {0}) := by
  have hcont : ContinuousOn (fun z ↦ Complex.exp ((p : ℂ) * cauchyBranchLog k z))
      ({z : ℂ | 0 ≤ z.im} \ {0}) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_cauchyBranchLog_uhp_cl k))
  exact hcont.congr fun z hz ↦ cauchyBranchPow_of_ne_zero k hz.2 p

/-- When `p > 0`, `z ↦ cauchyBranchPow k z p` is continuous on all of `{z : ℂ | 0 ≤ z.im}`. -/
theorem continuousOn_cauchyBranchPow_uhp_cl_of_pos (k : ℤ) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun z ↦ cauchyBranchPow k z p) {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε _, fun w _ hlt ↦ ?_⟩
    rw [cauchyBranchPow_zero_base k hp.ne', dist_zero_right]
    by_cases hw0 : w = 0
    · subst hw0; simp [hp.ne', hε]
    · rw [norm_cauchyBranchPow k hw0 p]
      rw [dist_zero_right] at hlt
      calc ‖w‖ ^ p < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow (norm_nonneg w) hlt hp
        _ = ε := by
          rw [← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel hp.ne', Real.rpow_one]
  · have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hsub := continuousOn_cauchyBranchPow_uhp_cl k p z ⟨hz, hz0⟩
    exact hsub.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hopen.mem_nhds hz0))

@[fun_prop]
theorem measurable_cauchyBranchPow (k : ℤ) (p : ℝ) :
    Measurable (fun z ↦ cauchyBranchPow k z p) := by
  simp only [cauchyBranchPow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_cauchyBranchLog k)))

/-! ### 4. Section 2 Remarks -/

private lemma exp_two_pi_mul_I_mul_div (m : ℤ) :
    Complex.exp (((m : ℝ) * (2 * Real.pi / 3) : ℝ) * Complex.I) =
      if m % 3 = 0 then (1 : ℂ)
      else if m % 3 = 1 then (-1 / 2 + Real.sqrt 3 / 2 * Complex.I : ℂ)
      else (-1 / 2 - Real.sqrt 3 / 2 * Complex.I : ℂ) := by
  let q : ℤ := m / 3
  let r : ℤ := m % 3
  have hm : (m : ℝ) = 3 * (q : ℝ) + (r : ℝ) := by
    have hdiv : 3 * (m / 3) + m % 3 = m := by omega
    exact_mod_cast hdiv.symm
  have hper : Complex.exp (((m : ℝ) * (2 * Real.pi / 3) : ℝ) * Complex.I) =
      Complex.exp (((r : ℝ) * (2 * Real.pi / 3) : ℝ) * Complex.I) := by
    rw [hm, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h3 : Complex.exp ((((3 * (q : ℝ)) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I q using 2
      push_cast; ring
    rw [h3, one_mul]
  rw [hper]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · have hm0 : m % 3 = 0 := hr0
    simp [r, hr0]
  · have hm0 : ¬ m % 3 = 0 := by omega
    have hm1 : m % 3 = 1 := hr1
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm1)), hr1]
    have harg : (((1 : ℤ) : ℝ) * (2 * Real.pi / 3)) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
    ring
  · have hm0 : ¬ m % 3 = 0 := by omega
    have hm1 : ¬ m % 3 = 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm1 h)), hr2]
    have harg : (((2 : ℤ) : ℝ) * (2 * Real.pi / 3)) = Real.pi / 3 + Real.pi := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
    ring

/-- Explicit values of `1 ^ (1 / 3)` and `(-1) ^ (1 / 3)` across branches `k ≡ 0, 1, 2 (mod 3)`. -/
theorem remark_branch_one_third_table (k : ℤ) :
    (k % 3 = 0 →
      cauchyBranchPow k 1 (1 / 3) = 1 ∧
      cauchyBranchPow k (-1) (1 / 3) = 1 / 2 + Real.sqrt 3 / 2 * Complex.I) ∧
    (k % 3 = 1 →
      cauchyBranchPow k 1 (1 / 3) = -1 / 2 + Real.sqrt 3 / 2 * Complex.I ∧
      cauchyBranchPow k (-1) (1 / 3) = -1) ∧
    (k % 3 = 2 →
      cauchyBranchPow k 1 (1 / 3) = -1 / 2 - Real.sqrt 3 / 2 * Complex.I ∧
      cauchyBranchPow k (-1) (1 / 3) = 1 / 2 - Real.sqrt 3 / 2 * Complex.I) := by
  have h1 : cauchyBranchPow k 1 (1 / 3) =
      Complex.exp (((k : ℝ) * (2 * Real.pi / 3) : ℝ) * Complex.I) := by
    rw [cauchyBranchPow_of_ne_zero k one_ne_zero (1 / 3),
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      cauchyBranchLog_ofReal k (x := 1) one_ne_zero]
    have hpos : ¬ (1 : ℝ) < 0 := by norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h))]
    congr 1; simp; ring
  have hm1 : cauchyBranchPow k (-1) (1 / 3) =
      Complex.exp (((Real.pi / 3 : ℝ) + (k : ℝ) * (2 * Real.pi / 3) : ℝ) * Complex.I) := by
    rw [cauchyBranchPow_of_ne_zero k (by norm_num) (1 / 3),
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      cauchyBranchLog_ofReal k (x := -1) (by norm_num)]
    have hneg : (-1 : ℝ) < 0 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg))]
    congr 1; simp; ring
  have hm1_alt : cauchyBranchPow k (-1) (1 / 3) =
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * cauchyBranchPow k 1 (1 / 3) := by
    rw [hm1, h1, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp_pi3 : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      1 / 2 + Real.sqrt 3 / 2 * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [hm1_alt, hexp_pi3, h1, exp_two_pi_mul_I_mul_div k]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · simp [hk]
  · have hk0 : ¬ k % 3 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
    refine ⟨rfl, ?_⟩
    apply Complex.ext <;> simp
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring
  · have hk0 : ¬ k % 3 = 0 := by omega
    have hk1 : ¬ k % 3 = 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hk1 h))]
    refine ⟨rfl, ?_⟩
    apply Complex.ext <;> simp
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring

/-- On every branch `k : ℤ`, `1 ^ (1 / 3) = 1` and `(-1) ^ (1 / 3) = -1` never hold
simultaneously. -/
theorem remark_branch_one_third_not_simul :
    ∀ k : ℤ, ¬ (cauchyBranchPow k 1 (1 / 3) = 1 ∧ cauchyBranchPow k (-1) (1 / 3) = -1) := by
  intro k ⟨h1, h2⟩
  have htab := remark_branch_one_third_table k
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hk | hk | hk
  · have hm := (htab.1 hk).2
    rw [h2] at hm
    have := congrArg Complex.re hm
    norm_num at this
  · have hp := (htab.2.1 hk).1
    rw [h1] at hp
    have := congrArg Complex.re hp
    norm_num at this
  · have hp := (htab.2.2 hk).1
    rw [h1] at hp
    have := congrArg Complex.re hp
    norm_num at this

/-- For every branch `k : ℤ` and sample size `N ≥ 2`, `∏ j < N, X_j ^ (1 / N)` differs in
general from `(∏ j < N, X_j) ^ (1 / N)`. -/
theorem remark_geometricMean_ne_pow_prod (k : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ x : ℕ → ℝ,
      (∀ j < N, x j ≠ 0) ∧
      (∏ j ∈ Finset.range N, cauchyBranchPow k (x j : ℂ) ((N : ℝ)⁻¹)) ≠
        cauchyBranchPow k (∏ j ∈ Finset.range N, (x j : ℂ)) ((N : ℝ)⁻¹) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hp1 : cauchyBranchPow k (1 : ℂ) ((N : ℝ)⁻¹) =
      Complex.exp (((2 * (k : ℝ) * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
    rw [cauchyBranchPow_of_ne_zero k one_ne_zero _,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, cauchyBranchLog_ofReal k one_ne_zero]
    have hpos : ¬ (1 : ℝ) < 0 := by norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos h))]
    congr 1; simp; ring
  have hm1 : cauchyBranchPow k (-1 : ℂ) ((N : ℝ)⁻¹) =
      Complex.exp (((Real.pi + 2 * (k : ℝ) * Real.pi) / N : ℝ) * Complex.I) := by
    rw [cauchyBranchPow_of_ne_zero k (by norm_num) _,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, cauchyBranchLog_ofReal k (by norm_num)]
    have hneg : (-1 : ℝ) < 0 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg))]
    congr 1; simp; ring
  by_cases hdiv : (N : ℤ) ∣ k
  · refine ⟨fun j ↦ if j < 2 then -1 else 1, fun j _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hprod_in : ∏ j ∈ Finset.range N, ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) = 1 := by
      have hsub : Finset.range 2 ⊆ Finset.range N := Finset.range_mono hN
      rw [← Finset.prod_sdiff hsub]
      have hs1 : ∏ j ∈ Finset.range 2, ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) = 1 := by
        simp [Finset.prod_range_succ]
      have hs2 : ∏ j ∈ Finset.range N \ Finset.range 2,
          ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj2 : ¬ j < 2 := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hj; omega
        simp [hj2]
      rw [hs1, hs2, mul_one]
    have hlhs : ∏ j ∈ Finset.range N,
        cauchyBranchPow k ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
        Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      have hsub : Finset.range 2 ⊆ Finset.range N := Finset.range_mono hN
      rw [← Finset.prod_sdiff hsub]
      have hs1 : ∏ j ∈ Finset.range 2,
          cauchyBranchPow k ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
          (cauchyBranchPow k (-1 : ℂ) ((N : ℝ)⁻¹)) ^ 2 := by
        simp [Finset.prod_range_succ, pow_two]
      have hs2 : ∏ j ∈ Finset.range N \ Finset.range 2,
          cauchyBranchPow k ((if j < 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
          (cauchyBranchPow k (1 : ℂ) ((N : ℝ)⁻¹)) ^ (N - 2) := by
        have hcard : (Finset.range N \ Finset.range 2).card = N - 2 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj2 : ¬ j < 2 := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hj; omega
        simp [hj2]
      rw [hs1, hs2, hm1, hp1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      obtain ⟨m, hm⟩ := hdiv
      have hm_eq :
          ((N - 2 : ℕ) : ℂ) * ((((2 * (k : ℝ) * Real.pi / N : ℝ)) : ℂ) * Complex.I) +
            ((2 : ℕ) : ℂ) * (((((Real.pi + 2 * (k : ℝ) * Real.pi) / N : ℝ)) : ℂ) * Complex.I) =
          (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) +
            (((N : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN_cast : ((N - 2 : ℕ) : ℂ) = (N : ℂ) - 2 := by
          rw [Nat.cast_sub hN]; norm_num
        have hk_cast : (k : ℂ) = (N : ℂ) * (m : ℂ) := by exact_mod_cast hm
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hN_cast]
        push_cast
        rw [hk_cast]
        field_simp [hNc]
        ring
      rw [hm_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I ((N : ℤ) * m), mul_one]
    have hrhs : cauchyBranchPow k (1 : ℂ) ((N : ℝ)⁻¹) = 1 := by
      obtain ⟨m, hm⟩ := hdiv
      rw [hp1]
      have hk_cast : (k : ℂ) = (N : ℂ) * (m : ℂ) := by exact_mod_cast hm
      convert Complex.exp_int_mul_two_pi_mul_I m using 2
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; rw [hk_cast]; field_simp [hNc]
    rw [hprod_in, hlhs, hrhs]
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    obtain ⟨m, hm⟩ := heq
    have hm_im : 2 * Real.pi / (N : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    have hinv : (N : ℝ)⁻¹ = (m : ℝ) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      calc (N : ℝ)⁻¹ = ((2 * Real.pi / N) / (2 * Real.pi)) := by field_simp [h2pi]
        _ = (m : ℝ) * (2 * Real.pi) / (2 * Real.pi) := by rw [hm_im]
        _ = (m : ℝ) := by field_simp [h2pi]
    have hm_pos : 0 < (m : ℝ) := hinv ▸ inv_pos.mpr hN_pos
    have hm_ge : (1 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m from Int.cast_pos.mp hm_pos)
    have hm_le : (m : ℝ) < 1 := hinv ▸ (inv_lt_one_iff₀.mpr (Or.inr (by exact_mod_cast hN)))
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge]
  · refine ⟨fun j ↦ if j = 0 then -1 else 1, fun j _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hprod_in : ∏ j ∈ Finset.range N, ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) = -1 := by
      have hsub : Finset.range 1 ⊆ Finset.range N := Finset.range_mono (by omega)
      rw [← Finset.prod_sdiff hsub]
      have hs1 : ∏ j ∈ Finset.range 1, ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) = -1 := by
        simp
      have hs2 : ∏ j ∈ Finset.range N \ Finset.range 1,
          ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hj; omega
        simp [hj0]
      rw [hs1, hs2, one_mul]
    have hlhs : ∏ j ∈ Finset.range N,
        cauchyBranchPow k ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
        Complex.exp (((Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      have hsub : Finset.range 1 ⊆ Finset.range N := Finset.range_mono (by omega)
      rw [← Finset.prod_sdiff hsub]
      have hs1 : ∏ j ∈ Finset.range 1,
          cauchyBranchPow k ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
          cauchyBranchPow k (-1 : ℂ) ((N : ℝ)⁻¹) := by
        simp
      have hs2 : ∏ j ∈ Finset.range N \ Finset.range 1,
          cauchyBranchPow k ((if j = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) ((N : ℝ)⁻¹) =
          (cauchyBranchPow k (1 : ℂ) ((N : ℝ)⁻¹)) ^ (N - 1) := by
        have hcard : (Finset.range N \ Finset.range 1).card = N - 1 := by
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hj; omega
        simp [hj0]
      rw [hs1, hs2, hm1, hp1, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hm_eq :
          ((N - 1 : ℕ) : ℂ) * ((((2 * (k : ℝ) * Real.pi / N : ℝ)) : ℂ) * Complex.I) +
            ((((Real.pi + 2 * (k : ℝ) * Real.pi) / N : ℝ) : ℂ) * Complex.I) =
          (((Real.pi / N : ℝ) : ℂ) * Complex.I) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN_cast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hN_cast]
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hNc]
        ring
      rw [hm_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one]
    rw [hprod_in, hlhs, hm1]
    intro heq
    have hq : Complex.exp
        ((((Real.pi + 2 * (k : ℝ) * Real.pi) / N : ℝ) : ℂ) * Complex.I -
          (((Real.pi / N : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hq
    obtain ⟨m, hm⟩ := hq
    have hm_im :
        (Real.pi + 2 * (k : ℝ) * Real.pi) / (N : ℝ) - Real.pi / (N : ℝ) =
          (m : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    have hk_eq : (k : ℝ) = (N : ℝ) * (m : ℝ) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have hsub_eq :
          (Real.pi + 2 * (k : ℝ) * Real.pi) / N - Real.pi / N =
            2 * (k : ℝ) * Real.pi / N := by ring
      rw [hsub_eq] at hm_im
      calc (k : ℝ) = ((2 * (k : ℝ) * Real.pi / N) * N) / (2 * Real.pi) := by
            field_simp [h2pi, hN_ne]
        _ = (((m : ℝ) * (2 * Real.pi)) * N) / (2 * Real.pi) := by rw [hm_im]
        _ = (N : ℝ) * (m : ℝ) := by field_simp [h2pi]
    exact hdiv ⟨m, by exact_mod_cast hk_eq⟩

end Papers.arxiv_2104_06124

end
