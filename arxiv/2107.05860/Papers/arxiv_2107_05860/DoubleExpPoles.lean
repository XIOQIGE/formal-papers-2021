module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_05860.DoubleExpTransform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Double-Exponential Pole Classification, Uniqueness, and Asymptotics

This module formalizes the complete pole classification, closest-pole optimality, holomorphicity on
horizontal strips, uniqueness below the second pole branch, and asymptotic imaginary-part bounds
from Section 4.3 of Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to
approximate fractional powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.dePole_iff_exists_int`, `dePrincipalPole_im_le_abs_im_of_pole`,
  `eq_dePrincipalPole_of_pole_in_strip`, `eq_dePrincipalPole_of_pole_le_two_im`: complete pole
  classification, closest-pole optimality, and uniqueness below the second branch.
* `Papers.arxiv_2107_05860.sin_sq_add_tan_sq_dePrincipalPole_im`,
  `abs_log_div_pi_eq_cos_sq_div_sin`, `dePrincipalPole_im_bounds_of_ne`,
  `tendsto_dePrincipalPole_im_div_atTop_lam`, `tendsto_dePrincipalPole_one_im_div_atTop_tau`:
  exact trigonometric pole identities, two-sided non-asymptotic bounds, and pole asymptotics.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_05860

open Filter Set Quadrature
open scoped Topology ComplexConjugate

/-! ### Pole classification, closest-pole optimality, uniqueness, and substrip bounds -/

/-- Complete characterization of the poles of `deIntegrandComplex`. -/
theorem dePole_iff_exists_int {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (z : ℂ) :
    (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = 0 ↔
      ∃ k : ℤ, Complex.sinh z =
        ((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + ((2 * k + 1 : ℤ) : ℂ) * Complex.I := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrhs : -((τ : ℂ) / (lam : ℂ)) =
      Complex.exp ((Real.log (τ / lam) : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log (div_pos hτ hlam), Complex.ofReal_div]; ring
  have hstep1 : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = 0 ↔
      Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = -((τ : ℂ) / (lam : ℂ)) :=
    ⟨fun h ↦ by rw [← neg_div]; exact eq_div_of_mul_eq hlam_c (by linear_combination h),
      fun h ↦ by
        have h' := congr_arg ((lam : ℂ) * ·) h
        rw [mul_neg, mul_div_cancel₀ _ hlam_c] at h'; linear_combination h'⟩
  rw [hstep1, hrhs, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · apply mul_left_cancel₀ hpi_c; rw [hk]; push_cast; field_simp [hpi_c]; ring
  · rw [hk]; push_cast; field_simp [hpi_c]; ring

/-- `dePrincipalPole lam τ` is a root of $\tau + \lambda\exp(\pi\sinh z) = 0$ ($k = 0$ pole). -/
theorem isPole_dePrincipalPole {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh (dePrincipalPole lam τ)) =
      0 :=
  (dePole_iff_exists_int hlam hτ _).mpr ⟨0, by simp⟩

/-- The conjugate $\overline{x_0}$ is a root of $\tau + \lambda\exp(\pi\sinh z) = 0$ ($k = -1$). -/
theorem isPole_conj_dePrincipalPole {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (τ : ℂ) + (lam : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh (conj (dePrincipalPole lam τ))) = 0 := by
  rw [dePole_iff_exists_int hlam hτ]
  exact ⟨-1, by
    rw [Complex.sinh_conj, sinh_dePrincipalPole, map_add, Complex.conj_ofReal, Complex.conj_I]
    norm_num⟩

private lemma sin_sq_add_tan_sq_abs_im {z : ℂ} (hz : |z.im| < Real.pi / 2) :
    Real.sin |z.im| ^ 2 + (Complex.sinh z).re ^ 2 * Real.tan |z.im| ^ 2 =
      (Complex.sinh z).im ^ 2 := by
  have hcos : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz)
  have hsin_sq : Real.sin |z.im| ^ 2 = Real.sin z.im ^ 2 := by
    rcases le_total 0 z.im with h0 | h0 <;> simp [abs_of_nonneg, abs_of_nonpos, h0]
  rw [hsin_sq, Real.tan_eq_sin_div_cos, div_pow, hsin_sq, Real.cos_abs, complex_sinh_re,
    complex_sinh_im]
  field_simp [hcos.ne']; nlinarith [Real.cosh_sq_sub_sinh_sq z.re]

private lemma first_quadrant_of_add_cpow_half {s b : ℝ} (hs : s ≠ 0) (hb : 0 < b) :
    let w : ℂ := (s : ℂ) + (b : ℂ) * Complex.I
    let r : ℂ := (w ^ 2 + 1) ^ (1 / 2 : ℂ)
    0 < (w + r).re ∧ 0 < (w + r).im := by
  intro w r
  have hw2_im : (w ^ 2 + 1).im = 2 * s * b := by simp [w, sq]; ring
  have hw2_im_ne : (w ^ 2 + 1).im ≠ 0 :=
    hw2_im ▸ mul_ne_zero (mul_ne_zero two_ne_zero hs) hb.ne'
  have hw2_ne : w ^ 2 + 1 ≠ 0 := fun h ↦ hw2_im_ne (by simp [h])
  have harg_lt : Complex.arg (w ^ 2 + 1) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ hw2_im_ne (Complex.arg_eq_pi_iff.mp h).2
  have harg_gt : -Real.pi < Complex.arg (w ^ 2 + 1) := Complex.neg_pi_lt_arg _
  have hu_pos : 0 < r.re := by
    rw [show r = Complex.exp (Complex.log (w ^ 2 + 1) * (1 / 2 : ℂ)) from
      Complex.cpow_def_of_ne_zero hw2_ne (1 / 2 : ℂ), Complex.exp_re,
      show (Complex.log (w ^ 2 + 1) * (1 / 2 : ℂ)).im = Complex.arg (w ^ 2 + 1) / 2 by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_comm, Complex.im_ofReal_mul,
          Complex.log_im]; ring]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hr_sq : r ^ 2 = w ^ 2 + 1 := cpow_half_sq (w ^ 2 + 1)
  have hre_eq : r.re ^ 2 - r.im ^ 2 = s ^ 2 - b ^ 2 + 1 := by
    have h := congr_arg Complex.re hr_sq; simp [w, sq] at h; linarith
  have him_eq : r.re * r.im = s * b := by
    have h := congr_arg Complex.im hr_sq; simp [w, sq] at h; linarith
  have h_u2_s2 : (r.re ^ 2 - s ^ 2) * (r.re ^ 2 + b ^ 2) = r.re ^ 2 := by
    linear_combination r.re ^ 2 * hre_eq + (r.re * r.im + s * b) * him_eq
  have h_b2_v2 : (b ^ 2 - r.im ^ 2) * (r.re ^ 2 + b ^ 2) = b ^ 2 := by
    linear_combination b ^ 2 * hre_eq - (r.re * r.im + s * b) * him_eq
  have hden_pos : 0 < r.re ^ 2 + b ^ 2 := by positivity
  have hs_sq_lt : |s| ^ 2 < r.re ^ 2 := by
    rw [sq_abs]; linarith [pos_of_mul_pos_left (by rw [h_u2_s2]; positivity) hden_pos.le]
  have hv_sq_lt : |r.im| ^ 2 < b ^ 2 := by
    rw [sq_abs]; linarith [pos_of_mul_pos_left (by rw [h_b2_v2]; positivity) hden_pos.le]
  have habs_s : |s| < r.re := by nlinarith [abs_nonneg s]
  have habs_v : |r.im| < b := by nlinarith [abs_nonneg r.im]
  rw [show (w + r).re = s + r.re by simp [w], show (w + r).im = b + r.im by simp [w]]
  exact ⟨by linarith [(abs_lt.mp habs_s).1], by linarith [(abs_lt.mp habs_v).1]⟩

/-- For $s \ne 0$ and $b > 0$, $\mathrm{Im}(\mathrm{arsinh}(s + ib)) \in (0, \pi / 2)$. -/
theorem complexArsinh_add_mul_I_im_mem_Ioo {s b : ℝ} (hs : s ≠ 0) (hb : 0 < b) :
    (complexArsinh ((s : ℂ) + (b : ℂ) * Complex.I)).im ∈ Ioo 0 (Real.pi / 2) := by
  obtain ⟨hre, him⟩ := first_quadrant_of_add_cpow_half hs hb
  rw [complexArsinh_apply, Complex.log_im]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h ↦ ?_,
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2⟩
  linarith [(Complex.arg_eq_zero_iff.mp h.symm).2]

/-- For $s \ne 0$ and $b > 0$, $y = \mathrm{Im}(\mathrm{arsinh}(s + ib))$ satisfies
$\sin^2 y + s^2 \tan^2 y = b^2$. -/
theorem sin_sq_add_tan_sq_complexArsinh_im {s b : ℝ} (hs : s ≠ 0) (hb : 0 < b) :
    let y := (complexArsinh ((s : ℂ) + (b : ℂ) * Complex.I)).im
    Real.sin y ^ 2 + s ^ 2 * Real.tan y ^ 2 = b ^ 2 := by
  intro y
  have hy : y ∈ Ioo 0 (Real.pi / 2) := complexArsinh_add_mul_I_im_mem_Ioo hs hb
  have hid := sin_sq_add_tan_sq_abs_im (z := complexArsinh ((s : ℂ) + (b : ℂ) * Complex.I))
    (by change |y| < Real.pi / 2; rw [abs_of_pos hy.1]; exact hy.2)
  change Real.sin |y| ^ 2 + _ = _ at hid
  rw [abs_of_pos hy.1, sinh_complexArsinh] at hid; simpa using hid

private lemma complexArsinh_I :
    complexArsinh Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  rw [complexArsinh_apply, show Complex.I ^ 2 + 1 = 0 by simp [Complex.I_sq],
    show (0 : ℂ) ^ (1 / 2 : ℂ) = 0 by norm_num, add_zero, Complex.log_I]; push_cast; ring

/-- `0 < (dePrincipalPole lam τ).im` for all $\lambda, \tau \in \mathbb{R}$. -/
theorem dePrincipalPole_im_pos (lam τ : ℝ) : 0 < (dePrincipalPole lam τ).im := by
  rw [dePrincipalPole_apply]
  rcases eq_or_ne (Real.log (τ / lam) / Real.pi) 0 with hs | hs
  · rw [hs, Complex.ofReal_zero, zero_add, complexArsinh_I]; simp [Real.pi_pos]
  · simpa using (complexArsinh_add_mul_I_im_mem_Ioo hs zero_lt_one).1

/-- `(dePrincipalPole lam τ).im ≤ Real.pi / 2` for all $\lambda, \tau \in \mathbb{R}$. -/
theorem dePrincipalPole_im_le_pi_div_two (lam τ : ℝ) :
    (dePrincipalPole lam τ).im ≤ Real.pi / 2 := by
  rw [dePrincipalPole_apply]
  rcases eq_or_ne (Real.log (τ / lam) / Real.pi) 0 with hs | hs
  · rw [hs, Complex.ofReal_zero, zero_add, complexArsinh_I]; simp
  · simpa using (complexArsinh_add_mul_I_im_mem_Ioo hs zero_lt_one).2.le

/-- `Real.log (τ / lam) / Real.pi = 0` iff `lam = τ` for `0 < lam, 0 < τ`. -/
theorem log_div_pi_eq_zero_iff {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    Real.log (τ / lam) / Real.pi = 0 ↔ lam = τ := by
  rw [div_eq_zero_iff, or_iff_left Real.pi_ne_zero, Real.log_eq_zero]
  refine ⟨?_, fun h ↦ by subst h; exact Or.inr (Or.inl (div_self hlam.ne'))⟩
  rintro (h | h | h)
  · linarith [div_pos hτ hlam]
  · exact ((div_eq_one_iff_eq hlam.ne').mp h).symm
  · linarith [div_pos hτ hlam]

/-- For $\lambda, \tau > 0$, $\mathrm{Im}\,x_0 = \pi / 2$ iff $\lambda = \tau$. -/
theorem dePrincipalPole_im_eq_pi_div_two_iff {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (dePrincipalPole lam τ).im = Real.pi / 2 ↔ lam = τ := by
  rw [dePrincipalPole_apply, ← log_div_pi_eq_zero_iff hlam hτ]
  set s := Real.log (τ / lam) / Real.pi
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs, complexArsinh_I]
  · refine ⟨fun h ↦ False.elim ?_, fun h0 ↦ False.elim (hs h0)⟩
    have hlt : (complexArsinh ((s : ℂ) + Complex.I)).im < Real.pi / 2 := by
      simpa using (complexArsinh_add_mul_I_im_mem_Ioo hs zero_lt_one).2
    linarith

/-- For $\lambda, \tau > 0$, $\mathrm{Im}\,x_0 < \pi / 2$ iff $\lambda \ne \tau$. -/
theorem dePrincipalPole_im_lt_pi_div_two_iff {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (dePrincipalPole lam τ).im < Real.pi / 2 ↔ lam ≠ τ := by
  rw [lt_iff_le_and_ne, and_iff_right (dePrincipalPole_im_le_pi_div_two lam τ), ne_eq,
    dePrincipalPole_im_eq_pi_div_two_iff hlam hτ]

/-- Exact trigonometric equation $\sin^2 y_0 + \left(\frac{\ln(\tau/\lambda)}{\pi}\right)^2
\tan^2 y_0 = 1$ for $y_0 = \mathrm{Im}\,x_0$. -/
theorem sin_sq_add_tan_sq_dePrincipalPole_im {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    Real.sin (dePrincipalPole lam τ).im ^ 2 +
      (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan (dePrincipalPole lam τ).im ^ 2 = 1 := by
  rcases eq_or_ne lam τ with rfl | hne
  · rw [(dePrincipalPole_im_eq_pi_div_two_iff hlam hlam).mpr rfl, div_self hlam.ne', Real.log_one,
      zero_div, Real.sin_pi_div_two]; norm_num
  · simpa [dePrincipalPole_apply] using
      sin_sq_add_tan_sq_complexArsinh_im (mt (log_div_pi_eq_zero_iff hlam hτ).mp hne) zero_lt_one

/-- Exact identity $\left|\frac{\ln(\tau/\lambda)}{\pi}\right| = \frac{\cos^2 y_0}{\sin y_0}$ for
$y_0 = \mathrm{Im}\,x_0$. -/
theorem abs_log_div_pi_eq_cos_sq_div_sin {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    |Real.log (τ / lam) / Real.pi| =
      Real.cos (dePrincipalPole lam τ).im ^ 2 / Real.sin (dePrincipalPole lam τ).im := by
  rcases eq_or_ne lam τ with rfl | hne
  · rw [div_self hlam.ne', Real.log_one, zero_div, abs_zero,
      (dePrincipalPole_im_eq_pi_div_two_iff hlam hlam).mpr rfl, Real.cos_pi_div_two]; norm_num
  · set y₀ := (dePrincipalPole lam τ).im
    have hy_pos : 0 < y₀ := dePrincipalPole_im_pos lam τ
    have hy_lt : y₀ < Real.pi / 2 := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
    have hsin_pos : 0 < Real.sin y₀ :=
      Real.sin_pos_of_pos_of_lt_pi hy_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos y₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy_lt⟩
    have hid := sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ
    change Real.sin y₀ ^ 2 + (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan y₀ ^ 2 = 1 at hid
    rw [Real.tan_eq_sin_div_cos] at hid
    have hsq : (Real.log (τ / lam) / Real.pi) ^ 2 = (Real.cos y₀ ^ 2 / Real.sin y₀) ^ 2 := by
      have hsc : 1 - Real.sin y₀ ^ 2 = Real.cos y₀ ^ 2 := by linarith [Real.sin_sq_add_cos_sq y₀]
      field_simp [hsin_pos.ne', hcos_pos.ne'] at hid ⊢
      calc Real.sin y₀ ^ 2 * Real.log (τ / lam) ^ 2
          = Real.pi ^ 2 * Real.cos y₀ ^ 2 * (1 - Real.sin y₀ ^ 2) := by linarith
        _ = Real.pi ^ 2 * Real.cos y₀ ^ 4 := by rw [hsc]; ring
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by positivity)]

/-- Strict monotonicity of $y \mapsto \sin^2 y + s^2 \tan^2 y$ on $[0, \pi/2)$. -/
theorem strictMonoOn_sin_sq_add_tan_sq (s : ℝ) :
    StrictMonoOn (fun y : ℝ ↦ Real.sin y ^ 2 + s ^ 2 * Real.tan y ^ 2)
      (Ico 0 (Real.pi / 2)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [hy₁.1, Real.pi_pos], hy₁.2.le⟩
    ⟨by linarith [hy₂.1, Real.pi_pos], hy₂.2.le⟩ hlt
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hy₁.1 (by linarith [hy₁.2, Real.pi_pos])
  have htan_lt := Real.strictMonoOn_tan ⟨by linarith [hy₁.1, Real.pi_pos], hy₁.2⟩
    ⟨by linarith [hy₂.1, Real.pi_pos], hy₂.2⟩ hlt
  have htan_nn : 0 ≤ Real.tan y₁ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nn
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy₁.1, Real.pi_pos], hy₁.2⟩).le
  linarith [pow_lt_pow_left₀ hsin_lt hsin_nn two_ne_zero,
    mul_le_mul_of_nonneg_left (pow_lt_pow_left₀ htan_lt htan_nn two_ne_zero).le (sq_nonneg s)]

/-- Symmetry of `(dePrincipalPole lam τ).im` under swapping $\lambda$ and $\tau$. -/
theorem dePrincipalPole_im_comm {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (dePrincipalPole lam τ).im = (dePrincipalPole τ lam).im := by
  rcases eq_or_ne lam τ with rfl | hne
  · rfl
  · refine (strictMonoOn_sin_sq_add_tan_sq (Real.log (τ / lam) / Real.pi)).injOn
      ⟨(dePrincipalPole_im_pos lam τ).le, (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne⟩
      ⟨(dePrincipalPole_im_pos τ lam).le,
        (dePrincipalPole_im_lt_pi_div_two_iff hτ hlam).mpr hne.symm⟩ ?_
    have hlog_neg : Real.log (τ / lam) = -Real.log (lam / τ) := by rw [← inv_div, Real.log_inv]
    rw [sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ,
      show (Real.log (τ / lam) / Real.pi) ^ 2 = (Real.log (lam / τ) / Real.pi) ^ 2 by
        rw [hlog_neg, neg_div, neg_sq],
      sin_sq_add_tan_sq_dePrincipalPole_im hτ hlam]

/-- `Complex.sinh` is injective on `openStrip (Real.pi / 2)`. -/
theorem injOn_sinh_openStrip_pi_div_two :
    InjOn Complex.sinh (openStrip (Real.pi / 2)) := by
  intro z₁ hz₁ z₂ hz₂ hsinh
  rw [mem_openStrip_iff] at hz₁ hz₂
  have hcos₂ : 0 < Real.cos z₂.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp hz₂)
  have hre : Real.sinh z₁.re * Real.cos z₁.im = Real.sinh z₂.re * Real.cos z₂.im := by
    simpa [complex_sinh_re] using congr_arg Complex.re hsinh
  have him : Real.cosh z₁.re * Real.sin z₁.im = Real.cosh z₂.re * Real.sin z₂.im := by
    simpa [complex_sinh_im] using congr_arg Complex.im hsinh
  have habs_eq : |z₁.im| = |z₂.im| :=
    (strictMonoOn_sin_sq_add_tan_sq (Complex.sinh z₁).re).injOn ⟨abs_nonneg _, hz₁⟩
      ⟨abs_nonneg _, hz₂⟩
      (by rw [sin_sq_add_tan_sq_abs_im hz₁, hsinh, sin_sq_add_tan_sq_abs_im hz₂])
  have him_eq : z₁.im = z₂.im := by
    rcases abs_eq_abs.mp habs_eq with h1 | h1
    · exact h1
    · rw [h1, Real.sin_neg] at him
      have hsin2 : Real.sin z₂.im = 0 := by nlinarith [Real.cosh_pos z₁.re, Real.cosh_pos z₂.re]
      have hz2_zero : z₂.im = 0 := Real.injOn_sin ⟨(abs_lt.mp hz₂).1.le, (abs_lt.mp hz₂).2.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hsin2.trans Real.sin_zero.symm)
      simp [h1, hz2_zero]
  rw [him_eq] at hre
  exact Complex.ext (Real.sinh_injective (mul_right_cancel₀ hcos₂.ne' hre)) him_eq

/-- Closest-pole optimality: every root $z$ of $\tau + \lambda\exp(\pi\sinh z) = 0$ satisfies
$|\mathrm{Im}\,z| \ge \mathrm{Im}\,x_0$. -/
theorem dePrincipalPole_im_le_abs_im_of_pole {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) {z : ℂ}
    (hpole : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = 0) :
    (dePrincipalPole lam τ).im ≤ |z.im| := by
  rcases le_or_gt (Real.pi / 2) |z.im| with hge | hlt
  · exact (dePrincipalPole_im_le_pi_div_two lam τ).trans hge
  · obtain ⟨k, hk⟩ := (dePole_iff_exists_int hlam hτ z).mp hpole
    set s₀ := Real.log (τ / lam) / Real.pi
    have heq_y : Real.sin |z.im| ^ 2 + s₀ ^ 2 * Real.tan |z.im| ^ 2 =
        ((2 * k + 1 : ℤ) : ℝ) ^ 2 := by
      have h := sin_sq_add_tan_sq_abs_im hlt; rw [hk] at h; simpa [s₀] using h
    have hodd_sq : (1 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) ^ 2 := by
      have hk_abs : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (show (2 * k + 1 : ℤ) ≠ 0 by omega)
      nlinarith [sq_abs (((2 * k + 1 : ℤ) : ℝ))]
    rcases eq_or_ne lam τ with rfl | hne
    · rw [show s₀ = 0 by simp [s₀, div_self hlam.ne']] at heq_y
      have hsin_lt : Real.sin |z.im| < 1 := Real.sin_pi_div_two ▸
        Real.strictMonoOn_sin ⟨by linarith [abs_nonneg z.im, Real.pi_pos], hlt.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])]
    · have hy₀_lt := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
      have hy₀_eq := sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ
      by_contra hgt; push Not at hgt
      linarith [strictMonoOn_sin_sq_add_tan_sq s₀ ⟨abs_nonneg _, hlt⟩
        ⟨(dePrincipalPole_im_pos lam τ).le, hy₀_lt⟩ hgt]

/-- `deIntegrandComplex α lam τ` is holomorphic on `openStrip (dePrincipalPole lam τ).im`. -/
theorem differentiableOn_deIntegrandComplex_openStrip (α : ℝ) {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) :
    DifferentiableOn ℂ (deIntegrandComplex α lam τ) (openStrip (dePrincipalPole lam τ).im) := by
  rw [deIntegrandComplex_def]; intro z hz
  have hden_ne : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) ≠ 0 :=
    fun hpole ↦ not_le_of_gt (mem_openStrip_iff.mp hz)
      (dePrincipalPole_im_le_abs_im_of_pole hlam hτ hpole)
  have hd_exp (c : ℂ) : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (c * Complex.sinh w)) z :=
    Complex.differentiable_exp.differentiableAt.comp z
      ((differentiableAt_const c).mul Complex.differentiable_sinh.differentiableAt)
  exact ((((differentiableAt_const _).mul (hd_exp _)).mul
    (((differentiableAt_const _).add ((differentiableAt_const _).mul (hd_exp _))).inv
      hden_ne)).mul Complex.differentiable_cosh.differentiableAt).differentiableWithinAt

/-- `deIntegrandComplex α lam τ` is holomorphic on `openStrip d` for $d \le \mathrm{Im}\,x_0$. -/
theorem differentiableOn_deIntegrandComplex_of_le (α : ℝ) {lam τ d : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hd : d ≤ (dePrincipalPole lam τ).im) :
    DifferentiableOn ℂ (deIntegrandComplex α lam τ) (openStrip d) :=
  (differentiableOn_deIntegrandComplex_openStrip α hlam hτ).mono
    fun _ hz ↦ (mem_openStrip_iff.mp hz).trans_le hd

/-- `deIntegrandComplex α lam τ` is continuous on `closedStrip d` for $d < \mathrm{Im}\,x_0$. -/
theorem continuousOn_deIntegrandComplex_closedStrip (α : ℝ) {lam τ d : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hd : d < (dePrincipalPole lam τ).im) :
    ContinuousOn (deIntegrandComplex α lam τ) (closedStrip d) :=
  ((differentiableOn_deIntegrandComplex_openStrip α hlam hτ).continuousOn).mono
    fun _ hz ↦ (mem_closedStrip_iff.mp hz).trans_lt hd

/-- Uniqueness of `dePrincipalPole` in $[0, \pi/2)$ below $\sin^2 y + s_0^2 \tan^2 y = 9$. -/
theorem eq_dePrincipalPole_of_pole_in_strip {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) {z : ℂ}
    (hz0 : 0 ≤ z.im) (hz_pi : z.im < Real.pi / 2)
    (hz_lt9 : Real.sin z.im ^ 2 + (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan z.im ^ 2 < 9)
    (hpole : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = 0) :
    z = dePrincipalPole lam τ := by
  have hy₀_le : (dePrincipalPole lam τ).im ≤ z.im := by
    simpa [abs_of_nonneg hz0] using dePrincipalPole_im_le_abs_im_of_pole hlam hτ hpole
  have hne : lam ≠ τ := fun h_eq ↦ by
    linarith [(dePrincipalPole_im_eq_pi_div_two_iff hlam hτ).mpr h_eq]
  obtain ⟨k, hk⟩ := (dePole_iff_exists_int hlam hτ z).mp hpole
  have him : Real.cosh z.re * Real.sin z.im = ((2 * k + 1 : ℤ) : ℝ) := by
    have h := congr_arg Complex.im hk; rw [complex_sinh_im] at h; simpa using h
  have hodd_nn : (0 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := him ▸ mul_nonneg (Real.cosh_pos z.re).le
    (Real.sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith [Real.pi_pos]))
  have hk_nn : 0 ≤ k := by have : (0 : ℤ) ≤ 2 * k + 1 := by exact_mod_cast hodd_nn;
                           omega
  have heq_y : Real.sin z.im ^ 2 +
      (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan z.im ^ 2 = ((2 * k + 1 : ℤ) : ℝ) ^ 2 := by
    have h := sin_sq_add_tan_sq_abs_im (z := z) (by rwa [abs_of_nonneg hz0])
    rw [abs_of_nonneg hz0, hk] at h; simpa using h
  have hk_zero : k = 0 := by
    by_contra hk_ne
    have : (3 : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ) := by exact_mod_cast (show (3 : ℤ) ≤ 2 * k + 1 by omega)
    nlinarith
  rw [hk_zero] at hk; simp only [mul_zero, zero_add, Int.cast_one, one_mul] at hk
  exact injOn_sinh_openStrip_pi_div_two
    (by rw [mem_openStrip_iff, abs_of_nonneg hz0]; exact hz_pi)
    (by rw [mem_openStrip_iff, abs_of_pos (dePrincipalPole_im_pos lam τ)]
        exact (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne)
    (hk.trans (sinh_dePrincipalPole lam τ).symm)

/-- When $\lambda \ne \tau$, $y_2 = \mathrm{Im}(\mathrm{arsinh}(s_0 + 2i))$ separates
$\mathrm{Im}\,x_0$ from $\pi / 2$. -/
theorem dePrincipalPole_im_lt_complexArsinh_two_im {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hne : lam ≠ τ) :
    (dePrincipalPole lam τ).im <
      (complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + 2 * Complex.I)).im ∧
    (complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + 2 * Complex.I)).im <
      Real.pi / 2 := by
  set s₀ := Real.log (τ / lam) / Real.pi
  have hs₀ : s₀ ≠ 0 := mt (log_div_pi_eq_zero_iff hlam hτ).mp hne
  have h2_eq : ((s₀ : ℂ) + 2 * Complex.I) = (s₀ : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by norm_num
  have hy₂_mem : (complexArsinh ((s₀ : ℂ) + 2 * Complex.I)).im ∈ Ioo 0 (Real.pi / 2) :=
    h2_eq ▸ complexArsinh_add_mul_I_im_mem_Ioo hs₀ two_pos
  refine ⟨?_, hy₂_mem.2⟩
  have hy₀_lt := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
  have heq₀ := sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ
  have heq₂ : Real.sin (complexArsinh ((s₀ : ℂ) + 2 * Complex.I)).im ^ 2 +
      s₀ ^ 2 * Real.tan (complexArsinh ((s₀ : ℂ) + 2 * Complex.I)).im ^ 2 = 4 := by
    rw [h2_eq]; have h := sin_sq_add_tan_sq_complexArsinh_im hs₀ two_pos; norm_num at h; exact h
  by_contra hle; push Not at hle
  linarith [(strictMonoOn_sin_sq_add_tan_sq s₀).monotoneOn
    ⟨hy₂_mem.1.le, hy₂_mem.2⟩ ⟨(dePrincipalPole_im_pos lam τ).le, hy₀_lt⟩ hle]

/-- Uniqueness of `dePrincipalPole` on $[0, \mathrm{Im}(\mathrm{arsinh}(s_0 + 2i))]$. -/
theorem eq_dePrincipalPole_of_pole_le_two_im {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hne : lam ≠ τ) {z : ℂ} (hz0 : 0 ≤ z.im)
    (hz_le : z.im ≤
      (complexArsinh (((Real.log (τ / lam) / Real.pi : ℝ) : ℂ) + 2 * Complex.I)).im)
    (hpole : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) = 0) :
    z = dePrincipalPole lam τ := by
  set s₀ := Real.log (τ / lam) / Real.pi
  have hs₀ : s₀ ≠ 0 := mt (log_div_pi_eq_zero_iff hlam hτ).mp hne
  obtain ⟨_, hy₂_lt⟩ := dePrincipalPole_im_lt_complexArsinh_two_im hlam hτ hne
  have heq₂ : Real.sin (complexArsinh ((s₀ : ℂ) + 2 * Complex.I)).im ^ 2 +
      s₀ ^ 2 * Real.tan (complexArsinh ((s₀ : ℂ) + 2 * Complex.I)).im ^ 2 = 4 := by
    rw [show ((s₀ : ℂ) + 2 * Complex.I) = (s₀ : ℂ) + ((2 : ℝ) : ℂ) * Complex.I by norm_num]
    have h := sin_sq_add_tan_sq_complexArsinh_im hs₀ two_pos; norm_num at h; exact h
  have hle4 : Real.sin z.im ^ 2 + s₀ ^ 2 * Real.tan z.im ^ 2 ≤ 4 :=
    heq₂ ▸ (strictMonoOn_sin_sq_add_tan_sq s₀).monotoneOn
      ⟨hz0, hz_le.trans_lt hy₂_lt⟩ ⟨hz0.trans hz_le, hy₂_lt⟩ hz_le
  exact eq_dePrincipalPole_of_pole_in_strip hlam hτ hz0 (hz_le.trans_lt hy₂_lt)
    (hle4.trans_lt (by norm_num)) hpole

/-! ### Asymptotics of the principal pole imaginary part -/

private lemma arctan_bounds_of_pos {t : ℝ} (ht : 0 < t) :
    t / (1 + t ^ 2) ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  obtain ⟨c, hc, h_mvt⟩ := exists_deriv_eq_slope Real.arctan ht
    Real.continuous_arctan.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_arctan x).differentiableAt.differentiableWithinAt)
  rw [Real.arctan_zero, sub_zero, sub_zero, (Real.hasDerivAt_arctan c).deriv,
    eq_div_iff ht.ne'] at h_mvt
  rw [show Real.arctan t = t / (1 + c ^ 2) by rw [← h_mvt]; ring]
  refine ⟨?_, div_le_self ht.le (by nlinarith)⟩
  have hc_sq : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc.1.le hc.2.le 2
  exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)

/-- Quantitative two-sided bounds on $\mathrm{Im}\,x_0$ for $\lambda, \tau > 0$ with
$\lambda \ne \tau$: setting $\rho = \pi / |\ln(\lambda / \tau)|$,
$\frac{\rho}{1 + 2\rho^2} < \mathrm{Im}\,x_0 < \rho$. -/
theorem dePrincipalPole_im_bounds_of_ne {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hne : lam ≠ τ) :
    (Real.pi / |Real.log (lam / τ)|) / (1 + 2 * (Real.pi / |Real.log (lam / τ)|) ^ 2) <
        (dePrincipalPole lam τ).im ∧
      (dePrincipalPole lam τ).im < Real.pi / |Real.log (lam / τ)| := by
  set y₀ := (dePrincipalPole lam τ).im
  have hy_pos : 0 < y₀ := dePrincipalPole_im_pos lam τ
  have hy_lt : y₀ < Real.pi / 2 := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
  have hcos_pos : 0 < Real.cos y₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy_lt⟩
  have hcos_lt_one : Real.cos y₀ < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hy_pos.le, by linarith [Real.pi_pos]⟩ hy_pos
  have htan_pos : 0 < Real.tan y₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hy_pos hy_lt
  have hlog_ne : Real.log (lam / τ) ≠ 0 :=
    fun h0 ↦ hne ((log_div_pi_eq_zero_iff hτ hlam).mp (by rw [h0, zero_div])).symm
  set s := |Real.log (lam / τ)| / Real.pi
  have hs_pos : 0 < s := div_pos (abs_pos.mpr hlog_ne) Real.pi_pos
  have hs_sq : s ^ 2 = (Real.log (τ / lam) / Real.pi) ^ 2 := by
    dsimp [s]
    rw [div_pow, sq_abs, show Real.log (τ / lam) = -Real.log (lam / τ) by
      rw [← inv_div, Real.log_inv], div_pow, neg_sq]
  have hid := sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ
  change Real.sin y₀ ^ 2 + (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan y₀ ^ 2 = 1 at hid
  rw [← hs_sq, show Real.sin y₀ = Real.tan y₀ * Real.cos y₀ by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']] at hid
  have htan_lt : Real.tan y₀ < 1 / s := by
    have : (Real.tan y₀ * s) ^ 2 < 1 := by
      nlinarith [sq_pos_of_pos hcos_pos, sq_pos_of_pos htan_pos]
    exact (lt_div_iff₀ hs_pos).mpr (by nlinarith [mul_pos htan_pos hs_pos])
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have htan_gt : 1 / Real.sqrt (1 + s ^ 2) < Real.tan y₀ := by
    have hcos_sq_lt : Real.cos y₀ ^ 2 < 1 := by nlinarith [hcos_pos, hcos_lt_one]
    rw [div_lt_iff₀ hsqrt_pos]
    have : 1 < (Real.tan y₀ * Real.sqrt (1 + s ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos htan_pos]
    nlinarith [mul_pos htan_pos hsqrt_pos]
  have hy_arctan : Real.arctan (Real.tan y₀) = y₀ := Real.arctan_tan (by linarith) hy_lt
  rw [show Real.pi / |Real.log (lam / τ)| = 1 / s by
    dsimp [s]; field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hlog_ne]]
  refine ⟨?_, ?_⟩
  · set t := 1 / Real.sqrt (1 + s ^ 2)
    have ht_def : t = 1 / Real.sqrt (1 + s ^ 2) := rfl
    have ht_pos : 0 < t := div_pos zero_lt_one hsqrt_pos
    have hy_gt_at : Real.arctan t < y₀ := hy_arctan ▸ Real.arctan_strictMono htan_gt
    have hat_ge := (arctan_bounds_of_pos ht_pos).1
    have hs_lt_sqrt : s < Real.sqrt (1 + s ^ 2) :=
      (Real.sqrt_sq hs_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith))
    have hleft : (1 / s) / (1 + 2 * (1 / s) ^ 2) = s / (2 + s ^ 2) := by
      field_simp [hs_pos.ne']; ring_nf
    have ht_sq : t ^ 2 = 1 / (1 + s ^ 2) := by
      rw [ht_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hright : t / (1 + t ^ 2) = Real.sqrt (1 + s ^ 2) / (2 + s ^ 2) := by
      rw [ht_sq, ht_def]
      field_simp [hsqrt_pos.ne', show (1 : ℝ) + s ^ 2 ≠ 0 by positivity]
      rw [Real.sq_sqrt (by positivity)]; ring
    have hrat : (1 / s) / (1 + 2 * (1 / s) ^ 2) < t / (1 + t ^ 2) := by
      rw [hleft, hright]; gcongr
    linarith
  · calc y₀ = Real.arctan (Real.tan y₀) := hy_arctan.symm
      _ < Real.arctan (1 / s) := Real.arctan_strictMono htan_lt
      _ ≤ 1 / s := (arctan_bounds_of_pos (div_pos zero_lt_one hs_pos)).2

/-- Quantitative two-sided bounds on $\mathrm{Im}\,x_0$ in the regime $\lambda > \tau > 0$. -/
theorem dePrincipalPole_im_bounds_of_gt {lam τ : ℝ} (hτ : 0 < τ) (hgt : τ < lam) :
    (Real.pi / Real.log (lam / τ)) / (1 + 2 * (Real.pi / Real.log (lam / τ)) ^ 2) <
        (dePrincipalPole lam τ).im ∧
      (dePrincipalPole lam τ).im < Real.pi / Real.log (lam / τ) := by
  simpa [abs_of_pos (Real.log_pos ((one_lt_div hτ).mpr hgt))] using
    dePrincipalPole_im_bounds_of_ne (hτ.trans hgt) hτ hgt.ne'

/-- Quantitative two-sided bounds on $\mathrm{Im}\,x_0(1, \tau)$ for $\tau > 1$. -/
theorem dePrincipalPole_one_im_bounds {τ : ℝ} (hτ : 1 < τ) :
    (Real.pi / Real.log τ) / (1 + 2 * (Real.pi / Real.log τ) ^ 2) <
        (dePrincipalPole 1 τ).im ∧
      (dePrincipalPole 1 τ).im < Real.pi / Real.log τ := by
  have h := dePrincipalPole_im_bounds_of_ne zero_lt_one (zero_lt_one.trans hτ) hτ.ne
  rwa [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hτ)] at h

private lemma tendsto_div_one_of_rho_bounds {f ρ : ℝ → ℝ}
    (hρ0 : Tendsto ρ atTop (𝓝 0))
    (hbd : ∀ᶠ x in atTop, 0 < ρ x ∧ ρ x / (1 + 2 * ρ x ^ 2) < f x ∧ f x < ρ x) :
    Tendsto (fun x ↦ f x / ρ x) atTop (𝓝 1) := by
  have hlow : Tendsto (fun x ↦ 1 / (1 + 2 * ρ x ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun x ↦ 1 + 2 * ρ x ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hρ0.pow 2).const_mul 2)
    simpa [one_div] using hsq.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hbd] with x ⟨hpos, hl, _⟩
    rw [show 1 / (1 + 2 * ρ x ^ 2) = (ρ x / (1 + 2 * ρ x ^ 2)) / ρ x by
      rw [div_right_comm, div_self hpos.ne']]
    exact (div_le_div_iff_of_pos_right hpos).mpr hl.le
  · filter_upwards [hbd] with x ⟨hpos, _, hu⟩
    exact (div_le_one hpos).mpr hu.le

/-- Asymptotic formula $\mathrm{Im}\,x_0(\lambda, \tau) \sim \frac{\pi}{\ln(\lambda/\tau)}$ as
$\lambda \to +\infty$ for fixed $\tau > 0$. -/
theorem tendsto_dePrincipalPole_im_div_atTop_lam {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun lam : ℝ ↦ (dePrincipalPole lam τ).im / (Real.pi / Real.log (lam / τ)))
      atTop (𝓝 1) := by
  refine tendsto_div_one_of_rho_bounds
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hτ))) ?_
  filter_upwards [eventually_gt_atTop τ] with lam hgt
  exact ⟨div_pos Real.pi_pos (Real.log_pos ((one_lt_div hτ).mpr hgt)),
    dePrincipalPole_im_bounds_of_gt hτ hgt⟩

/-- Asymptotic formula $\mathrm{Im}\,x_0(1, \tau) \sim \frac{\pi}{\ln \tau}$ as
$\tau \to +\infty$. -/
theorem tendsto_dePrincipalPole_one_im_div_atTop_tau :
    Tendsto (fun τ : ℝ ↦ (dePrincipalPole 1 τ).im / (Real.pi / Real.log τ))
      atTop (𝓝 1) := by
  refine tendsto_div_one_of_rho_bounds
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hgt
  exact ⟨div_pos Real.pi_pos (Real.log_pos hgt), dePrincipalPole_one_im_bounds hgt⟩

end Papers.arxiv_2107_05860
