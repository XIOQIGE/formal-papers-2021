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

public import Papers.arxiv_2107_05860.DoubleExpPoles

/-!
# Double-Exponential Uniform Substrip Bounds and Strip Decay

This module formalizes uniform substrip denominator lower bounds, envelope modulus bounds,
`HasBiExpStripDecay` membership for `deIntegrandComplex`, and compiling counterexamples to the
intermediate pointwise inequalities L559 and L565 from Section 4.1 of Lidia Aceto and Paolo Novati,
*"Exponentially convergent trapezoidal rules to approximate fractional powers of operators"*
(`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.exists_substrip_denom_lower_bound`,
  `Papers.arxiv_2107_05860.exists_substrip_modulus_bound_deIntegrandComplex`,
  `Papers.arxiv_2107_05860.exists_hasBiExpStripDecay_deIntegrandComplex`: uniform substrip bounds
  and bi-exponential strip decay on $|\mathrm{Im}\,z| \le d < \mathrm{Im}\,x_0$.
* `Papers.arxiv_2107_05860.not_forall_deDenomBound_L559`,
  `Papers.arxiv_2107_05860.not_forall_deModulusBound_L565`: compiling counterexamples to
  Section 4.1 intermediate lines L559 and L565.

## Formalization Notes

* Section 4.1 intermediate lines L559 and L565 (`arXiv:2107.05860v1`): the pointwise inequalities
  fail globally across $|\eta| < \mathrm{Im}\,x_0$ when $\lambda \ne \tau$
  (`not_forall_deDenomBound_L559`, `not_forall_deModulusBound_L565`); on every closed substrip
  $|\mathrm{Im}\,z| \le \eta < \mathrm{Im}\,x_0$, `exists_substrip_denom_lower_bound` yields
  `exists_hasBiExpStripDecay_deIntegrandComplex`.
-/

public section

namespace Papers.arxiv_2107_05860

open Filter Set Quadrature
open scoped Topology

/-- Real and imaginary decomposition of $1 + (\lambda/\tau)\exp(\pi\sinh(x + i y))$. -/
theorem deDenom_eq_add_mul_I (lam τ x y : ℝ) :
    (1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)) =
    ((1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
        Real.cos (Real.pi * Real.cosh x * Real.sin y) : ℝ) : ℂ) +
      ((lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
        Real.sin (Real.pi * Real.cosh x * Real.sin y) : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    show ((Real.pi : ℝ) : ℂ) * ((Real.sinh x : ℂ) * (Real.cos y : ℂ) +
      (Real.cosh x : ℂ) * ((Real.sin y : ℂ) * Complex.I)) =
      ((Real.pi * Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast; ring

private lemma tanh_half_mul_one_add_exp_le {a v : ℝ} (ha : 0 < a) (hv : a ≤ |v|) :
    (Real.exp a - 1) / (Real.exp a + 1) * (1 + Real.exp v) ≤ |1 - Real.exp v| := by
  have hea : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  rcases le_total 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv
    have hev : Real.exp a ≤ Real.exp v := Real.exp_le_exp.mpr hv
    rw [abs_of_nonpos (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  · rw [abs_of_nonpos hv0] at hv
    have hev : Real.exp v ≤ (Real.exp a)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have hev1 : Real.exp v ≤ 1 := hev.trans (inv_le_one_of_one_le₀ hea.le)
    rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hmul : Real.exp a * Real.exp v ≤ 1 := by
      simpa [mul_inv_cancel₀ (Real.exp_pos a).ne'] using
        mul_le_mul_of_nonneg_left hev (Real.exp_pos a).le
    nlinarith [Real.exp_pos v]

private lemma sq_mul_one_add_le_norm_sq {u c t : ℝ} (hu : 0 < u) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hct : c ≤ t) : (c * (1 + u)) ^ 2 ≤ (1 - u) ^ 2 + 4 * u * t ^ 2 := by
  have h1 : c ^ 2 ≤ 1 := by nlinarith
  have h2 : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc0 hct 2
  have h3 := mul_le_of_le_one_left (sq_nonneg (1 - u)) h1
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * u)
  linarith [show (c * (1 + u)) ^ 2 = c ^ 2 * (1 - u) ^ 2 + 4 * u * c ^ 2 by ring]

/-- Uniform substrip denominator lower bound on $|\mathrm{Im}\,z| \le \eta < \mathrm{Im}\,x_0$. -/
theorem exists_substrip_denom_lower_bound {lam τ η : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hη0 : 0 ≤ η) (hη : η < (dePrincipalPole lam τ).im) :
    ∃ c > 0, ∀ x y : ℝ, |y| ≤ η →
      c * (1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y)) ≤
        ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
  have hη_pi : η < Real.pi / 2 := hη.trans_le (dePrincipalPole_im_le_pi_div_two lam τ)
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀ : ℝ, s₀ = Real.log (τ / lam) / Real.pi := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀_def, hr₀_nonneg, hr₀_lt_one⟩ :
      ∃ r₀ : ℝ, r₀ = Real.sin η ^ 2 + s₀ ^ 2 * Real.tan η ^ 2 ∧ 0 ≤ r₀ ∧ r₀ < 1 := by
    refine ⟨Real.sin η ^ 2 + s₀ ^ 2 * Real.tan η ^ 2, rfl, by positivity, ?_⟩
    rw [hs₀_def]
    rcases eq_or_ne lam τ with rfl | hne
    · rw [div_self hlam.ne', Real.log_one, zero_div]
      have hsin_lt : Real.sin η < 1 := Real.sin_pi_div_two ▸
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hη_pi.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hη_pi
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hη0 (by linarith [Real.pi_pos])]
    · rw [← sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ]
      exact strictMonoOn_sin_sq_add_tan_sq _ ⟨hη0, hη_pi⟩
        ⟨(dePrincipalPole_im_pos lam τ).le,
          (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne⟩ hη
  obtain ⟨δ, hδ_pos, hr₁_le⟩ :
      ∃ δ > 0, Real.sin η ^ 2 + (|s₀| + δ) ^ 2 * Real.tan η ^ 2 ≤ (1 + r₀) / 2 := by
    let K := (2 * |s₀| + 1) * (Real.tan η ^ 2 + 1)
    have hK_pos : 0 < K := by positivity
    let δ₀ := min 1 ((1 - r₀) / (2 * K))
    have hδ_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have hδ_le_one : δ₀ ≤ 1 := min_le_left _ _
    have hδ_bound : δ₀ * K ≤ (1 - r₀) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le).trans_eq
        (by field_simp [hK_pos.ne'])
    have hsq : (|s₀| + δ₀) ^ 2 = s₀ ^ 2 + δ₀ * (2 * |s₀| + δ₀) := by linear_combination sq_abs s₀
    have hle1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 2 * |s₀| + δ₀ ≤ 2 * |s₀| + 1 by linarith) hδ_pos.le)
      (sq_nonneg (Real.tan η))
    have hexpand : (|s₀| + δ₀) ^ 2 * Real.tan η ^ 2 ≤ s₀ ^ 2 * Real.tan η ^ 2 + δ₀ * K := by
      rw [hsq, add_mul]; dsimp [K]; nlinarith [hδ_pos, abs_nonneg s₀]
    exact ⟨δ₀, hδ_pos, by linarith⟩
  obtain ⟨cA, hcA_def, hcA_pos⟩ :
      ∃ cA : ℝ, cA = (Real.exp (Real.pi * δ) - 1) / (Real.exp (Real.pi * δ) + 1) ∧ 0 < cA := by
    have hexp_gt := Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hδ_pos)
    exact ⟨_, rfl, div_pos (by linarith) (by linarith)⟩
  have hsqrt_lt : Real.sqrt ((1 + r₀) / 2) < 1 :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one
  have harg_pos : 0 ≤ Real.pi / 2 * Real.sqrt ((1 + r₀) / 2) := by positivity
  have harg_lt : Real.pi / 2 * Real.sqrt ((1 + r₀) / 2) < Real.pi / 2 :=
    mul_lt_of_lt_one_right (half_pos Real.pi_pos) hsqrt_lt
  obtain ⟨cB, hcB_def, hcB_pos, hcB_le_one⟩ :
      ∃ cB : ℝ, cB = Real.cos (Real.pi / 2 * Real.sqrt ((1 + r₀) / 2)) ∧ 0 < cB ∧ cB ≤ 1 :=
    ⟨_, rfl, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩, Real.cos_le_one _⟩
  refine ⟨min cA cB, lt_min hcA_pos hcB_pos, fun x y hy ↦ ?_⟩
  have hy_pi : |y| < Real.pi / 2 := hy.trans_lt hη_pi
  have hcos_y : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (abs_lt.mp hy_pi)
  obtain ⟨u, hu_def, hu_pos⟩ :
      ∃ u : ℝ, u = lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y) ∧ 0 < u :=
    ⟨_, rfl, mul_pos (div_pos hlam hτ) (Real.exp_pos _)⟩
  have hu_eq_exp : u = Real.exp (Real.pi * (Real.sinh x * Real.cos y - s₀)) := by
    rw [hu_def, hs₀_def, show lam / τ = Real.exp (-Real.log (τ / lam)) by
      rw [Real.exp_neg, Real.exp_log (div_pos hτ hlam), inv_div], ← Real.exp_add]
    congr 1; field_simp [Real.pi_ne_zero]; ring
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = Real.pi * Real.cosh x * Real.sin y := ⟨_, rfl⟩
  have hnorm_sq : ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ 2 =
      (1 - u) ^ 2 + 4 * u * Real.cos (θ / 2) ^ 2 := by
    rw [deDenom_eq_add_mul_I, ← hu_def, ← hθ_def, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hhalf : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [← hu_def]
  rcases le_or_gt δ |Real.sinh x * Real.cos y - s₀| with hfar | hnear
  · have hnorm_ge_abs : |1 - u| ≤ ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hcA_bound : cA * (1 + u) ≤ |1 - u| := by
      rw [hcA_def, hu_eq_exp]
      refine tanh_half_mul_one_add_exp_le (mul_pos Real.pi_pos hδ_pos) ?_
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left hfar Real.pi_pos.le
    exact (mul_le_mul_of_nonneg_right (min_le_left cA cB) (by linarith)).trans
      (hcA_bound.trans hnorm_ge_abs)
  · have hsinh_le : |Real.sinh x| ≤ (|s₀| + δ) / Real.cos y := by
      rw [le_div_iff₀ hcos_y, ← abs_of_pos hcos_y, ← abs_mul,
        show Real.sinh x * Real.cos y = s₀ + (Real.sinh x * Real.cos y - s₀) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hsin_nonneg_abs : 0 ≤ Real.sin |y| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [hy_pi, Real.pi_pos])
    have hsin_sq_abs : Real.sin y ^ 2 = Real.sin |y| ^ 2 := by
      rcases le_total 0 y with h0 | h0 <;> simp [abs_of_nonneg, abs_of_nonpos, h0]
    have hsin_le : Real.sin y ^ 2 ≤ Real.sin η ^ 2 :=
      hsin_sq_abs ▸ pow_le_pow_left₀ hsin_nonneg_abs
        (Real.monotoneOn_sin ⟨by linarith [abs_nonneg y, Real.pi_pos], hy_pi.le⟩
          ⟨by linarith [Real.pi_pos], hη_pi.le⟩ hy) 2
    have htan_le : Real.tan y ^ 2 ≤ Real.tan η ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, hsin_sq_abs, ← Real.cos_abs, ← div_pow,
        ← Real.tan_eq_sin_div_cos]
      exact pow_le_pow_left₀
        (by rw [Real.tan_eq_sin_div_cos, Real.cos_abs]; exact div_nonneg hsin_nonneg_abs hcos_y.le)
        (Real.strictMonoOn_tan.monotoneOn ⟨by linarith [abs_nonneg y, Real.pi_pos], hy_pi⟩
          ⟨by linarith [Real.pi_pos], hη_pi⟩ hy) 2
    have htheta_sq : (θ / Real.pi) ^ 2 ≤ (1 + r₀) / 2 := by
      rw [hθ_def, show Real.pi * Real.cosh x * Real.sin y / Real.pi = Real.cosh x * Real.sin y by
        field_simp [Real.pi_ne_zero], mul_pow]
      have hcs : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
      have hsinh_sq : Real.sinh x ^ 2 ≤ ((|s₀| + δ) / Real.cos y) ^ 2 := by
        rw [← sq_abs (Real.sinh x)]; exact pow_le_pow_left₀ (abs_nonneg _) hsinh_le 2
      calc Real.cosh x ^ 2 * Real.sin y ^ 2
          = Real.sin y ^ 2 + Real.sinh x ^ 2 * Real.sin y ^ 2 := by rw [hcs]; ring
        _ ≤ Real.sin y ^ 2 + ((|s₀| + δ) / Real.cos y) ^ 2 * Real.sin y ^ 2 := by gcongr
        _ = Real.sin y ^ 2 + (|s₀| + δ) ^ 2 * Real.tan y ^ 2 := by
            rw [Real.tan_eq_sin_div_cos, div_pow, div_pow]; ring
        _ ≤ Real.sin η ^ 2 + (|s₀| + δ) ^ 2 * Real.tan η ^ 2 := by gcongr
        _ ≤ (1 + r₀) / 2 := hr₁_le
    have htheta_half : |θ / 2| ≤ Real.pi / 2 * Real.sqrt ((1 + r₀) / 2) := by
      have h1 : |θ / Real.pi| ≤ Real.sqrt ((1 + r₀) / 2) :=
        (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt htheta_sq)
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos] at h1
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    have hcos_ge : cB ≤ Real.cos (θ / 2) := by
      rw [hcB_def, ← Real.cos_abs (θ / 2)]
      exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨harg_pos, by linarith [Real.pi_pos]⟩ htheta_half
    have hsq_ge : (cB * (1 + u)) ^ 2 ≤ ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ ^ 2 := by
      rw [hnorm_sq]; exact sq_mul_one_add_le_norm_sq hu_pos hcB_pos.le hcB_le_one hcos_ge
    have hcB_bound : cB * (1 + u) ≤ ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ cB * (1 + u)), ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_ge
    exact (mul_le_mul_of_nonneg_right (min_le_right cA cB) (by linarith)).trans hcB_bound

private lemma exp_sinh_cosh_le_exp_neg {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-a * Real.sinh t) * Real.cosh t ≤ Real.exp (8 / a) * Real.exp (-t) := by
  have hexp_half : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hexp_t : 1 + t + t ^ 2 / 4 ≤ Real.exp t := by
    have hsq := pow_le_pow_left₀ (by linarith) hexp_half 2
    have hexp2 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [show (1 + t / 2) ^ 2 = 1 + t + t ^ 2 / 4 by ring]
  have hexp_neg_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsinh_ge : t ^ 2 / 8 ≤ Real.sinh t := by rw [Real.sinh_eq]; linarith
  have hcosh_le : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  have hexp_arg : -a * Real.sinh t + t ≤ 8 / a - t := by
    have hquad : 0 ≤ a / 8 * (t - 8 / a) ^ 2 := by positivity
    have hid : a / 8 * (t - 8 / a) ^ 2 = a * (t ^ 2 / 8) - 2 * t + 8 / a := by
      field_simp [ha.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hsinh_ge ha.le]
  calc Real.exp (-a * Real.sinh t) * Real.cosh t
      ≤ Real.exp (-a * Real.sinh t) * Real.exp t :=
        mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos _).le
    _ = Real.exp (-a * Real.sinh t + t) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (8 / a - t) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (8 / a) * Real.exp (-t) := by rw [sub_eq_add_neg, Real.exp_add]

/-- Exact modulus factorization of `deIntegrandComplex` along horizontal lines. -/
theorem norm_deIntegrandComplex_eq (α : ℝ) {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (x y : ℝ) :
    ‖deIntegrandComplex α lam τ ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.pi / 2 * lam ^ (-α) * (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ α *
        ‖((1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)))‖⁻¹ *
        ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  rw [deIntegrandComplex_apply]
  have hpre_pos : 0 < Real.pi / 2 * τ ^ (1 - α) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hτ _)
  have hden_factor : (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z) =
      (τ : ℂ) *
        ((1 : ℂ) + ((lam / τ : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z)) := by
    have hτ_c : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    push_cast; field_simp [hτ_c]
  rw [hden_factor, norm_mul, norm_mul, norm_mul, norm_inv, norm_mul,
    Complex.norm_of_nonneg hpre_pos.le, Complex.norm_of_nonneg hτ.le, mul_inv,
    norm_exp_alpha_pi_sinh_add_mul_I]
  have hdiv : 0 < lam / τ := div_pos hlam hτ
  have halg : Real.pi / 2 * τ ^ (1 - α) * Real.exp (α * Real.pi * Real.sinh x * Real.cos y) *
      τ⁻¹ = Real.pi / 2 * lam ^ (-α) *
        (lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ α := by
    rw [Real.mul_rpow hdiv.le (Real.exp_pos _).le, Real.div_rpow hlam.le hτ.le, ← Real.exp_mul,
      div_eq_mul_inv (lam ^ α) (τ ^ α), ← Real.rpow_neg hτ.le, ← Real.rpow_neg_one τ,
      show Real.pi * Real.sinh x * Real.cos y * α = α * Real.pi * Real.sinh x * Real.cos y
        by ring]
    have hlam_c : lam ^ (-α) * lam ^ α = 1 := by rw [← Real.rpow_add hlam]; simp
    have hτ_c : τ ^ (1 - α) * τ ^ (-1 : ℝ) = τ ^ (-α) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    calc Real.pi / 2 * τ ^ (1 - α) * Real.exp (α * Real.pi * Real.sinh x * Real.cos y) *
          τ ^ (-1 : ℝ)
        = Real.pi / 2 * (lam ^ (-α) * lam ^ α) * (τ ^ (1 - α) * τ ^ (-1 : ℝ)) *
            Real.exp (α * Real.pi * Real.sinh x * Real.cos y) := by rw [hlam_c]; ring
      _ = Real.pi / 2 * lam ^ (-α) *
            (lam ^ α * τ ^ (-α) * Real.exp (α * Real.pi * Real.sinh x * Real.cos y)) := by
            rw [hτ_c]; ring
  calc Real.pi / 2 * τ ^ (1 - α) * Real.exp (α * Real.pi * Real.sinh x * Real.cos y) *
        (τ⁻¹ * ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z)‖⁻¹) *
        ‖Complex.cosh z‖
      = (Real.pi / 2 * τ ^ (1 - α) * Real.exp (α * Real.pi * Real.sinh x * Real.cos y) * τ⁻¹) *
          ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z)‖⁻¹ *
          ‖Complex.cosh z‖ := by ring
    _ = _ := by rw [halg]

/-- Uniform substrip envelope modulus bound on `closedStrip d` for $0 \le d < \mathrm{Im}\,x_0$. -/
theorem exists_substrip_modulus_bound_deIntegrandComplex (α : ℝ) {lam τ d : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hd0 : 0 ≤ d) (hdd : d < (dePrincipalPole lam τ).im) :
    ∃ K₀ > 0, ∀ z ∈ closedStrip d,
      ‖deIntegrandComplex α lam τ z‖ ≤
        K₀ * deEnvelopeG α lam τ z.re z.im * Real.cosh z.re := by
  obtain ⟨c, hc_pos, hc⟩ := exists_substrip_denom_lower_bound hlam hτ hd0 hdd
  refine ⟨Real.pi / 2 * lam ^ (-α) / c,
    div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hlam _)) hc_pos, fun z hz ↦ ?_⟩
  rw [mem_closedStrip_iff] at hz
  conv_lhs => rw [← Complex.re_add_im z]
  rw [norm_deIntegrandComplex_eq α hlam hτ z.re z.im]
  set u := lam / τ * Real.exp (Real.pi * Real.sinh z.re * Real.cos z.im)
  have hu_pos : 0 < u := mul_pos (div_pos hlam hτ) (Real.exp_pos _)
  have hinv_le := inv_anti₀ (mul_pos hc_pos (by linarith)) (hc z.re z.im hz)
  have hcosh_le := norm_cosh_add_mul_I_le z.re z.im
  calc Real.pi / 2 * lam ^ (-α) * u ^ α *
        ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) * Complex.exp
          ((Real.pi : ℝ) * Complex.sinh ((z.re : ℂ) + (z.im : ℂ) * Complex.I))‖⁻¹ *
        ‖Complex.cosh ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      ≤ Real.pi / 2 * lam ^ (-α) * u ^ α * (c * (1 + u))⁻¹ * Real.cosh z.re := by gcongr
    _ = (Real.pi / 2 * lam ^ (-α) / c) * deEnvelopeG α lam τ z.re z.im * Real.cosh z.re := by
          rw [deEnvelopeG_apply,
            show lam / τ * Real.exp (Real.pi * Real.sinh z.re * Real.cos z.im) = u from rfl]
          field_simp [hc_pos.ne', (show 0 < 1 + u by linarith).ne']

private lemma cos_ge_of_mem_closedStrip {d : ℝ} (hd0 : 0 ≤ d) (hd_pi : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ closedStrip d) : Real.cos d ≤ Real.cos z.im := by
  rw [← Real.cos_abs z.im]
  exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [mem_closedStrip_iff.mp hz, Real.pi_pos]⟩
    ⟨hd0, by linarith [Real.pi_pos]⟩ (mem_closedStrip_iff.mp hz)

/-- For $\alpha \in (0, 1)$, $\lambda, \tau > 0$, and $0 < d < \mathrm{Im}\,x_0$,
`deIntegrandComplex α lam τ` satisfies `HasBiExpStripDecay` on `closedStrip d`. -/
theorem exists_hasBiExpStripDecay_deIntegrandComplex {α lam τ d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) :
    ∃ C > 0, HasBiExpStripDecay (deIntegrandComplex α lam τ) d 1 1 C := by
  obtain ⟨K₀, hK₀, hmod⟩ := exists_substrip_modulus_bound_deIntegrandComplex α hlam hτ hd0.le hdd
  have hd_pi : d < Real.pi / 2 := hdd.trans_le (dePrincipalPole_im_le_pi_div_two lam τ)
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_pi⟩
  set a₁ := α * Real.pi * Real.cos d
  set a₂ := (1 - α) * Real.pi * Real.cos d
  have ha₁ : 0 < a₁ := mul_pos (mul_pos hα0 Real.pi_pos) hcos_d
  have ha₂ : 0 < a₂ := mul_pos (mul_pos (by linarith) Real.pi_pos) hcos_d
  have hdiv : 0 < lam / τ := div_pos hlam hτ
  set C := K₀ * max ((lam / τ) ^ α * Real.exp (8 / a₁))
    ((lam / τ) ^ (α - 1) * Real.exp (8 / a₂))
  have hC_pos : 0 < C :=
    mul_pos hK₀ (lt_of_lt_of_le
      (mul_pos (Real.rpow_pos_of_pos hdiv _) (Real.exp_pos _)) (le_max_left _ _))
  refine ⟨C, hC_pos, differentiableOn_deIntegrandComplex_of_le α hlam hτ hdd.le,
    continuousOn_deIntegrandComplex_closedStrip α hlam hτ hdd, ?_, ?_⟩
  · intro z hz hx
    have hcos_ge := cos_ge_of_mem_closedStrip hd0.le hd_pi hz
    have hexp_le : Real.exp (α * Real.pi * Real.cos z.im * Real.sinh z.re) ≤
        Real.exp (-a₁ * Real.sinh (-z.re)) := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcos_ge (mul_nonneg hα0.le Real.pi_pos.le))
        (Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ -z.re))
      rw [Real.sinh_neg] at h1 ⊢; dsimp [a₁]; linarith
    have htail := exp_sinh_cosh_le_exp_neg ha₁ (by linarith : 0 ≤ -z.re)
    rw [Real.cosh_neg, neg_neg] at htail
    have henv := deEnvelopeG_le_left (α := α) hlam hτ z.re z.im
    have hmax := le_max_left ((lam / τ) ^ α * Real.exp (8 / a₁))
      ((lam / τ) ^ (α - 1) * Real.exp (8 / a₂))
    calc ‖deIntegrandComplex α lam τ z‖
        ≤ K₀ * ((lam / τ) ^ α * Real.exp (-a₁ * Real.sinh (-z.re))) * Real.cosh z.re :=
          (hmod z hz).trans (by gcongr; exact henv.trans (by gcongr))
      _ = K₀ * (lam / τ) ^ α * (Real.exp (-a₁ * Real.sinh (-z.re)) * Real.cosh z.re) := by ring
      _ ≤ K₀ * (lam / τ) ^ α * (Real.exp (8 / a₁) * Real.exp z.re) := by gcongr
      _ = K₀ * ((lam / τ) ^ α * Real.exp (8 / a₁)) * Real.exp (1 * z.re) := by ring
      _ ≤ C * Real.exp (1 * z.re) := by dsimp [C]; gcongr
  · intro z hz hx
    have hcos_ge := cos_ge_of_mem_closedStrip hd0.le hd_pi hz
    have h1mα : 0 ≤ 1 - α := by linarith
    have hexp_le : Real.exp (-(1 - α) * Real.pi * Real.cos z.im * Real.sinh z.re) ≤
        Real.exp (-a₂ * Real.sinh z.re) := by
      apply Real.exp_le_exp.mpr
      have h1 : (1 - α) * Real.pi * Real.cos d * Real.sinh z.re ≤
          (1 - α) * Real.pi * Real.cos z.im * Real.sinh z.re :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcos_ge (mul_nonneg h1mα Real.pi_pos.le))
          (Real.sinh_nonneg_iff.mpr hx)
      dsimp [a₂]; linarith
    have htail := exp_sinh_cosh_le_exp_neg ha₂ hx
    have henv := deEnvelopeG_le_right (α := α) hlam hτ z.re z.im
    have hmax := le_max_right ((lam / τ) ^ α * Real.exp (8 / a₁))
      ((lam / τ) ^ (α - 1) * Real.exp (8 / a₂))
    calc ‖deIntegrandComplex α lam τ z‖
        ≤ K₀ * ((lam / τ) ^ (α - 1) * Real.exp (-a₂ * Real.sinh z.re)) * Real.cosh z.re :=
          (hmod z hz).trans (by gcongr; exact henv.trans (by gcongr))
      _ = K₀ * (lam / τ) ^ (α - 1) * (Real.exp (-a₂ * Real.sinh z.re) * Real.cosh z.re) := by ring
      _ ≤ K₀ * (lam / τ) ^ (α - 1) * (Real.exp (8 / a₂) * Real.exp (-z.re)) := by gcongr
      _ = K₀ * ((lam / τ) ^ (α - 1) * Real.exp (8 / a₂)) * Real.exp (-1 * z.re) := by ring
      _ ≤ C * Real.exp (-1 * z.re) := by dsimp [C]; gcongr

private lemma counterexample_setup_exp_pi :
    let lam := Real.exp Real.pi
    let τ : ℝ := 1
    let η := Real.pi / 6
    let x := Real.arsinh (-2 / Real.sqrt 3)
    1 ≤ lam ∧ 0 < τ ∧ lam ≠ τ ∧ |η| < (dePrincipalPole lam τ).im ∧
      lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η) = 1 ∧
      0 < ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ ∧
      ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ < 1 := by
  intro lam τ η x
  have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hne : lam ≠ τ := hlam_gt.ne'
  have hs₀ : Real.log (τ / lam) / Real.pi = -1 := by
    dsimp [lam, τ]; rw [one_div, Real.log_inv, Real.log_exp, neg_div, div_self Real.pi_ne_zero]
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_pi : η < Real.pi / 2 := by dsimp [η]; linarith [Real.pi_pos]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have htan_η_sq : Real.tan η ^ 2 = 1 / 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hη_lt_pole : |η| < (dePrincipalPole lam τ).im := by
    rw [abs_of_pos hη_pos]
    have hy₀_lt :=
      (dePrincipalPole_im_lt_pi_div_two_iff (zero_lt_one.trans hlam_gt) zero_lt_one).mpr hne
    have heq₀ := sin_sq_add_tan_sq_dePrincipalPole_im (zero_lt_one.trans hlam_gt) zero_lt_one
    have hval_η : Real.sin η ^ 2 + (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan η ^ 2 < 1 := by
      rw [Real.sin_pi_div_six, hs₀, htan_η_sq]; norm_num
    by_contra hle; push Not at hle
    linarith [(strictMonoOn_sin_sq_add_tan_sq (Real.log (τ / lam) / Real.pi)).monotoneOn
      ⟨(dePrincipalPole_im_pos lam τ).le, hy₀_lt⟩ ⟨hη_pos.le, hη_pi⟩ hle]
  have hu_one : lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η) = 1 := by
    dsimp [lam, τ, x, η]
    rw [Real.sinh_arsinh, Real.cos_pi_div_six, div_one,
      show Real.pi * (-2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = -Real.pi by
        field_simp [hsqrt3_pos.ne'],
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcosh_x : Real.cosh x = Real.sqrt (7 / 3) := by
    dsimp [x]; rw [Real.cosh_arsinh, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; norm_num
  set θ := Real.pi * Real.cosh x * Real.sin η
  have hθ_val : θ = Real.pi * (Real.sqrt (7 / 3) / 2) := by
    dsimp [θ, η]; rw [hcosh_x, Real.sin_pi_div_six]; ring
  have h_gt_34 : (3 / 4 : ℝ) < Real.sqrt (7 / 3) / 2 := by
    have : (3 / 4 : ℝ) ^ 2 < (Real.sqrt (7 / 3) / 2) ^ 2 := by
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 3)]; norm_num
    nlinarith [Real.sqrt_nonneg (7 / 3)]
  have h_lt_1 : Real.sqrt (7 / 3) / 2 < 1 := by
    have : (Real.sqrt (7 / 3) / 2) ^ 2 < 1 := by
      simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 3)]; norm_num
    nlinarith [Real.sqrt_nonneg (7 / 3)]
  have hθ_gt : 3 * Real.pi / 4 < θ := by rw [hθ_val]; nlinarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi := by rw [hθ_val]; nlinarith [Real.pi_pos]
  have hD_eq : (1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I)) =
      ((1 + Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [deDenom_eq_add_mul_I, hu_one, one_mul, one_mul]
  have hsin_θ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_lt
  have hcos_θ_lt : Real.cos θ < -1 / 2 := by
    have hcos_34 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]; ring
    have hsqrt2 : 1 < Real.sqrt 2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_lt.le⟩ hθ_gt]
  have hD_norm_pos : 0 < ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ := by
    rw [norm_pos_iff]; intro h0
    have him0 := congr_arg Complex.im (hD_eq.symm.trans h0)
    simp [Complex.sin_ofReal_re] at him0; linarith
  have hD_norm_lt : ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ < 1 := by
    have hsq : ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖ ^ 2 < 1 := by
      rw [hD_eq, Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg ((1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I)))]
  exact ⟨hlam_gt.le, zero_lt_one, hne, hη_lt_pole, hu_one, hD_norm_pos, hD_norm_lt⟩

/-- Counterexample to Section 4.1 L559 when $\lambda \ne \tau$. -/
theorem not_forall_deDenomBound_L559 :
    ∃ lam τ x η : ℝ, 1 ≤ lam ∧ 0 < τ ∧ lam ≠ τ ∧ |η| < (dePrincipalPole lam τ).im ∧
      ¬ (‖((1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
            Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I)))⁻¹‖ ≤
          1 / (1 + lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos η) *
            Real.cos (Real.pi / 2 * Real.sin η))) := by
  obtain ⟨hlam1, hτ, hne, hη, hu1, hD_pos, hD_lt⟩ := counterexample_setup_exp_pi
  refine ⟨Real.exp Real.pi, 1, Real.arsinh (-2 / Real.sqrt 3), Real.pi / 6,
    hlam1, hτ, hne, hη, ?_⟩
  rw [norm_inv, hu1, one_mul, Real.sin_pi_div_six,
    show Real.pi / 2 * (1 / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  intro hle
  have hgt1 := (one_lt_inv₀ hD_pos).mpr hD_lt
  have hlt1 : 1 / (1 + Real.sqrt 2 / 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  linarith

/-- Counterexample to Section 4.1 L565 when $\lambda \ne \tau$. -/
theorem not_forall_deModulusBound_L565 {α : ℝ} :
    ∃ lam τ x η : ℝ, 1 ≤ lam ∧ 0 < τ ∧ lam ≠ τ ∧ |η| < (dePrincipalPole lam τ).im ∧
      ¬ (‖deIntegrandComplex α lam τ ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤
          Real.pi / 2 * lam ^ (-α) *
            (Real.cosh x / Real.cos (Real.pi / 2 * Real.sin η)) *
            deEnvelopeG α lam τ x η) := by
  obtain ⟨hlam1, hτ, hne, hη, hu1, hD_pos, hD_lt⟩ := counterexample_setup_exp_pi
  set lam := Real.exp Real.pi; set x := Real.arsinh (-2 / Real.sqrt 3); set η := Real.pi / 6
  refine ⟨lam, 1, x, η, hlam1, hτ, hne, hη, ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  rw [norm_deIntegrandComplex_eq α hlam_pos zero_lt_one x η, deEnvelopeG_apply, hu1,
    Real.one_rpow, mul_one]
  have hcosh_x : Real.cosh x = Real.sqrt (7 / 3) := by
    dsimp [x]; rw [Real.cosh_arsinh, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; norm_num
  have hcosh_z : ‖Complex.cosh ((x : ℂ) + (η : ℂ) * Complex.I)‖ = Real.sqrt (25 / 12) := by
    rw [norm_cosh_add_mul_I, hcosh_x, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    dsimp [η]; rw [Real.sin_pi_div_six]; congr 1; norm_num
  have hcos_η : Real.cos (Real.pi / 2 * Real.sin η) = Real.sqrt 2 / 2 := by
    dsimp [η]; rw [Real.sin_pi_div_six, show Real.pi / 2 * (1 / 2) = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
  rw [hcosh_x, hcosh_z, hcos_η]; intro hle
  have hpre_pos : 0 < Real.pi / 2 * lam ^ (-α) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hlam_pos _)
  have hgt1 := (one_lt_inv₀ hD_pos).mpr hD_lt
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_eq : (Real.sqrt (7 / 3) / (Real.sqrt 2 / 2)) * ((1 : ℝ) / (1 + 1)) =
      Real.sqrt (14 / 12) := by
    rw [show (Real.sqrt (7 / 3) / (Real.sqrt 2 / 2)) * ((1 : ℝ) / (1 + 1)) =
        Real.sqrt (7 / 3) / Real.sqrt 2 by field_simp [hsqrt2_pos.ne']; norm_num,
      ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    congr 1; norm_num
  have hle' : Real.pi / 2 * lam ^ (-α) *
      (‖(1 : ℂ) + ((lam / 1 : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖⁻¹ *
        Real.sqrt (25 / 12)) ≤
      Real.pi / 2 * lam ^ (-α) * Real.sqrt (14 / 12) := by
    calc Real.pi / 2 * lam ^ (-α) *
          (‖(1 : ℂ) + ((lam / 1 : ℝ) : ℂ) *
            Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (η : ℂ) * Complex.I))‖⁻¹ *
            Real.sqrt (25 / 12))
        ≤ Real.pi / 2 * lam ^ (-α) *
            ((Real.sqrt (7 / 3) / (Real.sqrt 2 / 2)) * ((1 : ℝ) / (1 + 1))) := by linarith
      _ = Real.pi / 2 * lam ^ (-α) * Real.sqrt (14 / 12) := by rw [hrhs_eq]
  have hcancel := le_of_mul_le_mul_left hle' hpre_pos
  have hsqrt_lt : Real.sqrt (14 / 12) < Real.sqrt (25 / 12) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 25 / 12)]

end Papers.arxiv_2107_05860
