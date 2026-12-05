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

public import PaperLib.NumericalAnalysis.Quadrature.HardyStrip
public import Papers.arxiv_2107_05860.DoubleExpSubstrip

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Double-Exponential Scalar Quadrature Error Bounds (Proposition 1 and Section 4.2)

This module formalizes Hardy-strip membership, explicit uniform boundary-$L^1$ norm bounds,
tail truncation estimates, Proposition 1, and the Section 4.2 step-size and combined error
estimates from Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to
approximate fractional powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.memHardyStrip_deIntegrandComplex`,
  `Papers.arxiv_2107_05860.hardyStripNorm_deIntegrandComplex_eq`: membership of
  `deIntegrandComplex α lam τ` in `MemHardyStrip` and boundary-$L^1$ norm identity.
* `Papers.arxiv_2107_05860.sin_sq_add_tan_sq_le_sin_sq_mul`,
  `Papers.arxiv_2107_05860.deStripBoundConst`,
  `Papers.arxiv_2107_05860.hardyStripNorm_deIntegrandComplex_le_const`,
  `Papers.arxiv_2107_05860.hardyStripNorm_deIntegrandComplex_le_xi_of_le_third`: geometric
  pole-gap inequality, uniform `hardyStripNorm` bound for any fraction $r \in (0, 1)$, and the
  exact Section 4.2 $\xi(d)$ bound for $0 < d \le \frac{1}{3}\mathrm{Im}\,x_0$.
* `Papers.arxiv_2107_05860.deLeftTailBound`, `deRightTailBound`, `deDiscBound`,
  `leftTruncError_deIntegrand_le`, `rightTruncError_deIntegrand_le`,
  `leftTruncError_deIntegrand_le_unconditional`, `rightTruncError_deIntegrand_le_unconditional`:
  left/right truncation bounds in the monotone regime and unconditionally for all
  $\alpha \in (0, 1)$.
* `Papers.arxiv_2107_05860.quadError_deIntegrand_le_prop1`,
  `Papers.arxiv_2107_05860.quadError_deIntegrand_le_unconditional`,
  `Papers.arxiv_2107_05860.quadError_deIntegrand_le_const_of_large_MN`: exact Proposition 1 and
  unconditional scalar quadrature error bounds.
* `Papers.arxiv_2107_05860.deStepSize_pos`, `exp_div_two_sinh_le_deStepSize`,
  `exp_neg_mul_exp_mul_deStepSize`, `quadError_deIntegrand_le_stepSize`: Section 4.2 step-size
  identities and combined error bounds for $h = \frac{1}{n}\ln(4 d n / \mu)$.

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L595–632 (``): `memHardyStrip_deIntegrandComplex`,
  `hardyStripNorm_deIntegrandComplex_le_xi_of_le_third`,
  `hardyStripNorm_deIntegrandComplex_le_const`, `discretizationError_deIntegrand_le`.
* `Aceto_Novati_ArXiv2021.tex` L634–659: `deLeftTailBound`, `deRightTailBound`,
  `leftTruncError_deIntegrand_le`, `rightTruncError_deIntegrand_le`.
* `Aceto_Novati_ArXiv2021.tex` L663–676 (Proposition 1, ``–``):
  `quadError_deIntegrand_le_prop1`, `quadError_deIntegrand_le_unconditional`.
* `Aceto_Novati_ArXiv2021.tex` L678–718 (``, ``, ``,
  ``, ``): `deStepSize_pos`, `exp_div_two_sinh_le_deStepSize`,
  `exp_neg_mul_exp_mul_deStepSize`, `quadError_deIntegrand_le_stepSize`.

## Formalization Notes

* Counterexamples to the unrestricted forms of L610, L645, and L654 (`arXiv:2107.05860v1`) are
  formalized in `Papers.arxiv_2107_05860.DoubleExpScalarErrata`.
-/

public section

namespace Papers.arxiv_2107_05860

open MeasureTheory Filter Set Quadrature
open scoped Topology

/-! ### Hardy-strip membership and geometric pole-gap inequality -/

/-- For $\alpha \in (0, 1)$, $\lambda, \tau > 0$, and $0 < d < \mathrm{Im}\,x_0$,
`deIntegrandComplex α lam τ` belongs to `MemHardyStrip` on `openStrip d`. -/
theorem memHardyStrip_deIntegrandComplex {α lam τ d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) :
    MemHardyStrip (deIntegrandComplex α lam τ) d := by
  obtain ⟨C, hC, hbi⟩ := exists_hasBiExpStripDecay_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd
  exact hbi.memHardyStrip hd0 zero_lt_one zero_lt_one hC.le

/-- For $\alpha \in (0, 1)$, $\lambda, \tau > 0$, and $0 < d < \mathrm{Im}\,x_0$,
`hardyStripNorm (deIntegrandComplex α lam τ) d = stripBoundaryL1 (deIntegrandComplex α lam τ) d`.
-/
theorem hardyStripNorm_deIntegrandComplex_eq {α lam τ d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) :
    hardyStripNorm (deIntegrandComplex α lam τ) d =
      stripBoundaryL1 (deIntegrandComplex α lam τ) d := by
  obtain ⟨_, _, hbi⟩ := exists_hasBiExpStripDecay_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd
  exact hbi.hardyStripNorm_eq hd0 zero_lt_one zero_lt_one

private lemma tan_mul_le_mul_tan {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hy0 : 0 ≤ y) (hy : y < Real.pi / 2) : Real.tan (r * y) ≤ r * Real.tan y := by
  let f : ℝ → ℝ := fun t ↦ Real.tan (r * t) - r * Real.tan t
  have hcos : ∀ t ∈ Icc 0 y, Real.cos t ≠ 0 ∧ Real.cos (r * t) ≠ 0 := fun t ht ↦
    ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2.trans_lt hy⟩).ne',
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, hy]⟩).ne'⟩
  have hderiv : ∀ t ∈ Icc 0 y,
      HasDerivAt f (r * (1 / Real.cos (r * t) ^ 2 - 1 / Real.cos t ^ 2)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.tan (r * s)) (r * (1 / Real.cos (r * t) ^ 2)) t :=
      ((Real.hasDerivAt_tan (hcos t ht).2).comp t ((hasDerivAt_id t).const_mul r)).congr_deriv
        (by ring)
    exact (h1.sub ((Real.hasDerivAt_tan (hcos t ht).1).const_mul r)).congr_deriv (by ring)
  have hanti : AntitoneOn f (Icc 0 y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; have hmem := Ioo_subset_Icc_self ht; rw [(hderiv t hmem).deriv]
    have hcos_t : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2.trans_lt hy⟩
    have hcos_le : Real.cos t ≤ Real.cos (r * t) :=
      Real.antitoneOn_cos ⟨by nlinarith [hmem.1], by nlinarith [hmem.2, hy, Real.pi_pos]⟩
        ⟨hmem.1, by linarith [hmem.2, hy, Real.pi_pos]⟩ (by nlinarith [hmem.1])
    have hinv : 1 / Real.cos (r * t) ^ 2 ≤ 1 / Real.cos t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hcos_t) (pow_le_pow_left₀ hcos_t.le hcos_le 2)
    nlinarith
  have h0y := hanti ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0; dsimp [f] at h0y; simp at h0y; linarith

private lemma sin_mul_ge_mul_sin {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ Real.pi) : r * Real.sin u ≤ Real.sin (r * u) := by
  let h : ℝ → ℝ := fun t ↦ Real.sin (r * t) - r * Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt h (r * (Real.cos (r * t) - Real.cos t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sin (r * s)) (Real.cos (r * t) * r) t :=
      (((hasDerivAt_id t).const_mul r).sin).congr_deriv (by simp [mul_comm])
    exact (h1.sub ((Real.hasDerivAt_sin t).const_mul r)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hcos_le : Real.cos t ≤ Real.cos (r * t) :=
      Real.antitoneOn_cos ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        ⟨ht.1.le, ht.2.le⟩ (by nlinarith [ht.1])
    nlinarith
  have h0u := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hu⟩ hu0; dsimp [h] at h0u; simp at h0u; linarith

private lemma sin_sq_mul_sub_le {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hy0 : 0 ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.sin (r * y) ^ 2 - r ^ 2 * Real.sin y ^ 2 ≤ Real.sin (r * Real.pi / 2) ^ 2 - r ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (r * t) ^ 2 - r ^ 2 * Real.sin t ^ 2
  have hderiv : ∀ t : ℝ,
      HasDerivAt g (r * (Real.sin (r * (2 * t)) - r * Real.sin (2 * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sin (r * s) ^ 2)
        (2 * Real.sin (r * t) * (Real.cos (r * t) * r)) t :=
      ((((hasDerivAt_id t).const_mul r).sin).pow 2).congr_deriv (by simp [mul_assoc, mul_comm])
    have h2 : HasDerivAt (fun s ↦ r ^ 2 * Real.sin s ^ 2)
        (r ^ 2 * (2 * Real.sin t * Real.cos t)) t :=
      (((Real.hasDerivAt_sin t).pow 2).const_mul (r ^ 2)).congr_deriv (by simp [mul_comm])
    exact (h1.sub h2).congr_deriv (by
      rw [show r * (2 * t) = 2 * (r * t) by ring, Real.sin_two_mul, Real.sin_two_mul]; ring)
  have hmono : MonotoneOn g (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    exact mul_nonneg hr0
      (sub_nonneg.mpr (sin_mul_ge_mul_sin hr0 hr1 (by linarith [ht.1]) (by linarith [ht.2])))
  have hle := hmono ⟨hy0, hy⟩ ⟨by positivity, le_rfl⟩ hy; dsimp [g] at hle
  rwa [Real.sin_pi_div_two, one_pow, mul_one, show r * (Real.pi / 2) = r * Real.pi / 2 by ring]
    at hle

/-- Geometric pole-gap inequality: for $0 < r < 1$, $\lambda, \tau > 0$, and
$0 < d \le r\,\mathrm{Im}\,x_0$,
$\sin^2 d + (\ln(\tau/\lambda)/\pi)^2 \tan^2 d \le \sin^2(r \pi / 2) < 1$. -/
theorem sin_sq_add_tan_sq_le_sin_sq_mul {r lam τ d : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im) :
    Real.sin d ^ 2 + (Real.log (τ / lam) / Real.pi) ^ 2 * Real.tan d ^ 2 ≤
        Real.sin (r * Real.pi / 2) ^ 2 ∧
      Real.sin (r * Real.pi / 2) ^ 2 < 1 := by
  set y₀ := (dePrincipalPole lam τ).im
  have hy₀_pos : 0 < y₀ := dePrincipalPole_im_pos lam τ
  have hy₀_le : y₀ ≤ Real.pi / 2 := dePrincipalPole_im_le_pi_div_two lam τ
  have hry₀_lt : r * y₀ < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_lt_one : Real.sin (r * Real.pi / 2) < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by nlinarith [Real.pi_pos])
  have hsin_nn : 0 ≤ Real.sin (r * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  refine ⟨?_, by nlinarith⟩
  refine ((strictMonoOn_sin_sq_add_tan_sq _).monotoneOn
      ⟨hd0.le, hd.trans_lt hry₀_lt⟩ ⟨by positivity, hry₀_lt⟩ hd).trans ?_
  rcases eq_or_ne lam τ with rfl | hne
  · rw [div_self hlam.ne', Real.log_one, zero_div, zero_pow two_ne_zero, zero_mul, add_zero,
      show y₀ = Real.pi / 2 from (dePrincipalPole_im_eq_pi_div_two_iff hlam hlam).mpr rfl,
      show r * (Real.pi / 2) = r * Real.pi / 2 by ring]
  · have hy₀_lt : y₀ < Real.pi / 2 := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
    have htan_nn : 0 ≤ Real.tan (r * y₀) :=
      (Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos hr0 hy₀_pos) hry₀_lt).le
    have htan_sq : Real.tan (r * y₀) ^ 2 ≤ r ^ 2 * Real.tan y₀ ^ 2 := by
      simpa [mul_pow] using
        pow_le_pow_left₀ htan_nn (tan_mul_le_mul_tan hr0.le hr1.le hy₀_pos.le hy₀_lt) 2
    have hpole := sin_sq_add_tan_sq_dePrincipalPole_im hlam hτ
    have hsub := sin_sq_mul_sub_le hr0.le hr1.le hy₀_pos.le hy₀_le
    nlinarith [sq_nonneg (Real.log (τ / lam) / Real.pi)]

/-! ### Uniform boundary-$L^1$ norm bounds on horizontal substrips -/

private lemma norm_deIntegrandComplex_sub_mul_I (α : ℝ) {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) (x y : ℝ) :
    ‖deIntegrandComplex α lam τ ((x : ℂ) - (y : ℂ) * Complex.I)‖ =
      ‖deIntegrandComplex α lam τ ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hsub : (x : ℂ) - (y : ℂ) * Complex.I = (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub, norm_deIntegrandComplex_eq α hlam hτ x (-y),
    norm_deIntegrandComplex_eq α hlam hτ x y, norm_cosh_add_mul_I, norm_cosh_add_mul_I,
    Real.cos_neg, Real.sin_neg, neg_sq]
  congr 2; congr 1
  rw [Complex.norm_def, Complex.norm_def, deDenom_eq_add_mul_I, deDenom_eq_add_mul_I,
    Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, mul_neg, neg_sq]

private lemma norm_deDenom_sq {lam τ x d t : ℝ}
    (hu : lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos d) = Real.exp t) :
    ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖ ^ 2 =
      (1 - Real.exp t) ^ 2 +
        4 * Real.exp t * Real.cos (Real.pi * Real.cosh x * Real.sin d / 2) ^ 2 := by
  set θ := Real.pi * Real.cosh x * Real.sin d
  rw [deDenom_eq_add_mul_I, hu, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hhalf : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
  linear_combination Real.exp t ^ 2 * Real.sin_sq_add_cos_sq θ + 2 * Real.exp t * hhalf

private lemma exp_rpow_div_one_sub_le {α d₀ t : ℝ} (hd₀ : 0 < d₀) (ht : d₀ ≤ |t|) :
    Real.exp (α * t) / |1 - Real.exp t| ≤
      (1 - Real.exp (-d₀))⁻¹ * (if t ≤ 0 then Real.exp (α * t) else Real.exp (-(1 - α) * t)) := by
  have hpos : 0 < 1 - Real.exp (-d₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd₀))
  split_ifs with ht0
  · rw [abs_of_nonpos ht0] at ht
    have h1t : 1 - Real.exp (-d₀) ≤ |1 - Real.exp t| := by
      rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr ht0])]
      linarith [Real.exp_le_exp.mpr (by linarith : t ≤ -d₀)]
    rw [div_eq_mul_inv, mul_comm (Real.exp (α * t))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos h1t) (Real.exp_pos _).le
  · push Not at ht0; rw [abs_of_pos ht0] at ht
    have h1t : (1 - Real.exp (-d₀)) * Real.exp t ≤ |1 - Real.exp t| := by
      rw [abs_of_neg (by linarith [Real.one_lt_exp_iff.mpr ht0]), sub_mul, one_mul]
      have hmul := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith : -t ≤ -d₀)) (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
    have heq : Real.exp (α * t) * (Real.exp t)⁻¹ = Real.exp (-(1 - α) * t) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    calc Real.exp (α * t) / |1 - Real.exp t|
        ≤ Real.exp (α * t) / ((1 - Real.exp (-d₀)) * Real.exp t) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hpos (Real.exp_pos t)) h1t
      _ = (1 - Real.exp (-d₀))⁻¹ * Real.exp (-(1 - α) * t) := by
          rw [div_eq_mul_inv, mul_inv, ← heq]; ring

private lemma exp_rpow_div_one_add_le (α t : ℝ) :
    Real.exp (α * t) / (1 + Real.exp t) ≤
      if t ≤ 0 then Real.exp (α * t) else Real.exp (-(1 - α) * t) := by
  split_ifs with ht
  · exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos t])
  · rw [show Real.exp (-(1 - α) * t) = Real.exp (α * t) / Real.exp t by
      rw [← Real.exp_sub]; congr 1; ring]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos t) (by linarith)

private lemma integral_biExpEnv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let env : ℝ → ℝ := fun t ↦ if t ≤ 0 then Real.exp (α * t) else Real.exp (-(1 - α) * t)
    Integrable env ∧ ∫ t : ℝ, env t = 1 / (α * (1 - α)) := by
  intro env
  have hint : Integrable env := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (IntegrableOn.congr_fun (integrableOn_exp_mul_Iic hα0 0)
        (fun t (ht : t ≤ 0) ↦ by simp only [env, ht, ↓reduceIte]) measurableSet_Iic).union
      (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (by linarith : -(1 - α) < 0) 0)
        (fun t (ht : 0 < t) ↦ by simp only [env, not_le_of_gt ht, ↓reduceIte]) measurableSet_Ioi)
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hL : ∫ t in Iic (0 : ℝ), env t = 1 / α := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun t ↦ Real.exp (α * t))
        (fun t (ht : t ≤ 0) ↦ by simp only [env, ht, ↓reduceIte]),
      integral_exp_mul_Iic hα0 0, mul_zero, Real.exp_zero]
  have hR : ∫ t in Ioi (0 : ℝ), env t = 1 / (1 - α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ Real.exp (-(1 - α) * t))
        (fun t (ht : 0 < t) ↦ by simp only [env, not_le_of_gt ht, ↓reduceIte]),
      integral_exp_mul_Ioi (by linarith : -(1 - α) < 0) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [hL, hR]; field_simp [hα0.ne', (show 1 - α ≠ 0 by linarith)]; ring

private lemma near_denom_lower_bound {lam τ r d d₀ x : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r < 1)
    (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im) (hd₀ : 0 < d₀)
    (hangle : Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2) < 1)
    (hnear : |Real.pi * (Real.sinh x * Real.cos d - Real.log (τ / lam) / Real.pi)| < d₀) :
    let t := Real.pi * (Real.sinh x * Real.cos d - Real.log (τ / lam) / Real.pi)
    let θ_max := Real.pi / 2 *
      (Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2))
    Real.cos θ_max * (1 + Real.exp t) ≤
      ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖ := by
  intro t θ_max
  set s₀ := Real.log (τ / lam) / Real.pi
  have hd_pi : d < Real.pi / 2 :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ,
      dePrincipalPole_im_le_pi_div_two lam τ])
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_pi⟩
  have hr_pos : 0 < r * Real.pi / 2 := by positivity
  have hr_pi : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hd_le_rpi : d ≤ r * Real.pi / 2 :=
    hd.trans ((mul_le_mul_of_nonneg_left (dePrincipalPole_im_le_pi_div_two lam τ) hr0.le).trans_eq
      (by ring))
  have hsin_nn : 0 ≤ Real.sin (r * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le (by linarith [Real.pi_pos])
  have htan_d_nn : 0 ≤ Real.tan d := (Real.tan_pos_of_pos_of_lt_pi_div_two hd0 hd_pi).le
  have htan_d_le : Real.tan d ≤ Real.tan (r * Real.pi / 2) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hd_pi⟩
      ⟨by linarith [Real.pi_pos], hr_pi⟩ hd_le_rpi
  have hθ_nn : 0 ≤ θ_max := by
    have := (Real.tan_pos_of_pos_of_lt_pi_div_two hr_pos hr_pi).le; dsimp [θ_max]; positivity
  have hθ_lt : θ_max < Real.pi / 2 := by dsimp [θ_max]; nlinarith [Real.pi_pos]
  have hcos_θ : 0 < Real.cos θ_max := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  set θ := Real.pi * Real.cosh x * Real.sin d
  have hsinh : Real.sinh x = (s₀ + t / Real.pi) / Real.cos d := by
    dsimp [t, s₀]; field_simp [Real.pi_ne_zero, hcos_d.ne']; ring
  have habs_s : |s₀ + t / Real.pi| ≤ |s₀| + d₀ / Real.pi := by
    have h1 : |t / Real.pi| ≤ d₀ / Real.pi := by
      rw [abs_div, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right hnear.le Real.pi_pos.le
    linarith [abs_add_le s₀ (t / Real.pi)]
  set A := Real.sin d ^ 2 + s₀ ^ 2 * Real.tan d ^ 2
  set S := Real.sqrt A
  have hS_sq : S ^ 2 = A := Real.sq_sqrt (by dsimp [A]; positivity)
  have hS_le : S ≤ Real.sin (r * Real.pi / 2) :=
    (Real.sqrt_le_sqrt (sin_sq_add_tan_sq_le_sin_sq_mul hr0 hr1 hlam hτ hd0 hd).1).trans_eq
      (Real.sqrt_sq hsin_nn)
  have hst_le_S : |s₀| * Real.tan d ≤ S := by
    rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg s₀) htan_d_nn), mul_pow, sq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hθ_le_sq : (θ / Real.pi) ^ 2 ≤ (S + d₀ / Real.pi * Real.tan d) ^ 2 := by
    have hθ_eq : (θ / Real.pi) ^ 2 = Real.sin d ^ 2 + (s₀ + t / Real.pi) ^ 2 * Real.tan d ^ 2 := by
      dsimp [θ]
      rw [show Real.pi * Real.cosh x * Real.sin d / Real.pi = Real.cosh x * Real.sin d by
        field_simp [Real.pi_ne_zero], mul_pow,
        show Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq x],
        hsinh, Real.tan_eq_sin_div_cos, div_pow, div_pow]; ring
    have hsq1 : (s₀ + t / Real.pi) ^ 2 ≤ (|s₀| + d₀ / Real.pi) ^ 2 := by
      rw [← sq_abs (s₀ + t / Real.pi)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_s 2
    have hmul : (d₀ / Real.pi * Real.tan d) * (|s₀| * Real.tan d) ≤
        (d₀ / Real.pi * Real.tan d) * S := mul_le_mul_of_nonneg_left hst_le_S (by positivity)
    rw [hθ_eq]
    have h1 := add_le_add_right (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (Real.tan d)))
      (Real.sin d ^ 2)
    have h2 : Real.sin d ^ 2 + (|s₀| + d₀ / Real.pi) ^ 2 * Real.tan d ^ 2 =
        A + 2 * (d₀ / Real.pi * Real.tan d) * (|s₀| * Real.tan d) +
          (d₀ / Real.pi * Real.tan d) ^ 2 := by
      dsimp [A]; linear_combination Real.tan d ^ 2 * sq_abs s₀
    linarith [hS_sq, show (S + d₀ / Real.pi * Real.tan d) ^ 2 =
      S ^ 2 + 2 * (d₀ / Real.pi * Real.tan d) * S + (d₀ / Real.pi * Real.tan d) ^ 2 by ring]
  have hθ_half : |θ / 2| ≤ θ_max := by
    have h1 : |θ / Real.pi| ≤ S + d₀ / Real.pi * Real.tan d :=
      (Real.sqrt_sq_eq_abs _).symm.trans_le
        ((Real.sqrt_le_sqrt hθ_le_sq).trans_eq (Real.sqrt_sq (by positivity)))
    have h2 : d₀ / Real.pi * Real.tan d ≤ d₀ / Real.pi * Real.tan (r * Real.pi / 2) :=
      mul_le_mul_of_nonneg_left htan_d_le (by positivity)
    have h3 : |θ / Real.pi| ≤
        Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2) := by linarith
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos] at h3
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; dsimp [θ_max]; linarith
  have hcos_ge : Real.cos θ_max ≤ Real.cos (θ / 2) := by
    rw [← Real.cos_abs (θ / 2)]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨hθ_nn, by linarith [Real.pi_pos]⟩ hθ_half
  have hu : lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos d) = Real.exp t := by
    dsimp [t, s₀]
    rw [show lam / τ = Real.exp (-Real.log (τ / lam)) by
      rw [Real.exp_neg, Real.exp_log (div_pos hτ hlam), inv_div], ← Real.exp_add]
    congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [← Real.sqrt_sq (mul_nonneg hcos_θ.le (by positivity)),
    ← Real.sqrt_sq (norm_nonneg _), norm_deDenom_sq hu]
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.cos θ_max ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one θ_max]
  have h2 : Real.cos θ_max ^ 2 ≤ Real.cos (θ / 2) ^ 2 := pow_le_pow_left₀ hcos_θ.le hcos_ge 2
  have h3 := mul_le_of_le_one_left (sq_nonneg (1 - Real.exp t)) h1
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.exp t by positivity)
  linarith [show (Real.cos θ_max * (1 + Real.exp t)) ^ 2 =
    Real.cos θ_max ^ 2 * (1 - Real.exp t) ^ 2 + 4 * Real.exp t * Real.cos θ_max ^ 2 by ring]

private lemma hardyStripNorm_deIntegrandComplex_le_of_split {α lam τ r d d₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im)
    (hd₀ : 0 < d₀)
    (hangle : Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2) < 1) :
    let θ_max := Real.pi / 2 *
      (Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2))
    let M := max (1 - Real.exp (-d₀))⁻¹ (Real.cos θ_max)⁻¹
    hardyStripNorm (deIntegrandComplex α lam τ) d ≤
      (M / Real.cos d) / (α * (1 - α)) * lam ^ (-α) := by
  intro θ_max M
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  have hd_pi : d < Real.pi / 2 := hdd.trans_le (dePrincipalPole_im_le_pi_div_two lam τ)
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_pi⟩
  have hr_pos : 0 < r * Real.pi / 2 := by positivity
  have hr_pi : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_θ : 0 < Real.cos θ_max := by
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le (by linarith [Real.pi_pos])
    have htan_nn := (Real.tan_pos_of_pos_of_lt_pi_div_two hr_pos hr_pi).le
    have hθ_nn : 0 ≤ θ_max := by dsimp [θ_max]; positivity
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by dsimp [θ_max]; nlinarith [Real.pi_pos]⟩
  have hM_nn : 0 ≤ M := le_trans (inv_nonneg.mpr hcos_θ.le) (le_max_right _ _)
  set s₀ := Real.log (τ / lam) / Real.pi
  let ψ : ℝ → ℝ := fun x ↦ Real.pi * (Real.sinh x * Real.cos d - s₀)
  let ψ' : ℝ → ℝ := fun x ↦ Real.pi * Real.cos d * Real.cosh x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦
    ((((Real.hasDerivAt_sinh x).mul_const (Real.cos d)).sub_const s₀).const_mul
      Real.pi).congr_deriv (by dsimp [ψ']; ring)
  have hψ'_pos : ∀ x : ℝ, 0 < ψ' x := fun x ↦
    mul_pos (mul_pos Real.pi_pos hcos_d) (Real.cosh_pos x)
  have hψ_mono : StrictMono ψ :=
    strictMono_of_deriv_pos fun x ↦ by rw [(hψ_deriv x).deriv]; exact hψ'_pos x
  have hψ_range : ψ '' univ = univ :=
    Set.image_univ_of_surjective fun t ↦ ⟨Real.arsinh ((t / Real.pi + s₀) / Real.cos d), by
      dsimp [ψ]; rw [Real.sinh_arsinh]; field_simp [Real.pi_ne_zero, hcos_d.ne']; ring⟩
  let env : ℝ → ℝ := fun t ↦ if t ≤ 0 then Real.exp (α * t) else Real.exp (-(1 - α) * t)
  obtain ⟨henv_int, henv_val⟩ := integral_biExpEnv hα0 hα1
  have hcov : ∫ x : ℝ, env (ψ x) * ψ' x = ∫ t : ℝ, env t := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt) hψ_mono.injective.injOn env
    rw [hψ_range, Measure.restrict_univ] at hjac
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [abs_of_pos (hψ'_pos x), smul_eq_mul, mul_comm])).trans hjac.symm
  have hcov_int : Integrable (fun x : ℝ ↦ env (ψ x) * ψ' x) := by
    have hjac := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := univ) (f := ψ) (f' := ψ') (g := env) MeasurableSet.univ
      (fun x _ ↦ (hψ_deriv x).hasDerivWithinAt) hψ_mono.injective.injOn
    rw [hψ_range, integrableOn_univ, integrableOn_univ] at hjac
    exact (hjac.mp henv_int).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [abs_of_pos (hψ'_pos x), smul_eq_mul, mul_comm])
  have hpt : ∀ x : ℝ,
      ‖deIntegrandComplex α lam τ ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
        (M / (2 * Real.cos d) * lam ^ (-α)) * (env (ψ x) * ψ' x) := by
    intro x
    set t := ψ x
    have hu : lam / τ * Real.exp (Real.pi * Real.sinh x * Real.cos d) = Real.exp t := by
      dsimp [t, ψ, s₀]
      rw [show lam / τ = Real.exp (-Real.log (τ / lam)) by
        rw [Real.exp_neg, Real.exp_log (div_pos hτ hlam), inv_div], ← Real.exp_add]
      congr 1; field_simp [Real.pi_ne_zero]; ring
    have hfrac_le : Real.exp (α * t) / ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖ ≤
        M * env t := by
      rcases le_or_gt d₀ |t| with hfar | hnear
      · have hD_ge : |1 - Real.exp t| ≤ ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
            Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), norm_deDenom_sq hu]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
        have hpos_sub : 0 < |1 - Real.exp t| := abs_pos.mpr (sub_ne_zero.mpr fun h1 ↦ by
          have ht0 : t = 0 := Real.exp_injective (by linarith [Real.exp_zero])
          rw [ht0, abs_zero] at hfar; linarith)
        have henv_nn : 0 ≤ env t := by dsimp only [env]; split_ifs <;> positivity
        exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hpos_sub hD_ge).trans
          ((exp_rpow_div_one_sub_le hd₀ hfar).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) henv_nn))
      · have hD_ge := near_denom_lower_bound hlam hτ hr0 hr1 hd0 hd hd₀ hangle hnear
        calc Real.exp (α * t) / ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
              Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖
            ≤ Real.exp (α * t) / (Real.cos θ_max * (1 + Real.exp t)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hcos_θ (by positivity)) hD_ge
          _ = (Real.cos θ_max)⁻¹ * (Real.exp (α * t) / (1 + Real.exp t)) := by
              rw [div_eq_mul_inv, mul_inv]; ring
          _ ≤ M * env t := mul_le_mul (le_max_right _ _) (exp_rpow_div_one_add_le α t)
              (div_nonneg (Real.exp_pos _).le (by positivity)) hM_nn
    rw [norm_deIntegrandComplex_eq α hlam hτ x d, hu, ← Real.exp_mul, mul_comm t α]
    have hcosh_le := norm_cosh_add_mul_I_le x d
    calc Real.pi / 2 * lam ^ (-α) * Real.exp (α * t) *
          ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
            Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖⁻¹ *
          ‖Complex.cosh ((x : ℂ) + (d : ℂ) * Complex.I)‖
        ≤ Real.pi / 2 * lam ^ (-α) *
            (Real.exp (α * t) / ‖(1 : ℂ) + ((lam / τ : ℝ) : ℂ) *
              Complex.exp ((Real.pi : ℝ) * Complex.sinh ((x : ℂ) + (d : ℂ) * Complex.I))‖) *
            Real.cosh x := by
          rw [mul_assoc (Real.pi / 2 * lam ^ (-α)), ← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hcosh_le
            (by have := Real.rpow_pos_of_pos hlam (-α); positivity)
      _ ≤ Real.pi / 2 * lam ^ (-α) * (M * env t) * Real.cosh x := by
          have := Real.rpow_pos_of_pos hlam (-α); have := Real.cosh_pos x; gcongr
      _ = M / (2 * Real.cos d) * lam ^ (-α) * (env t * ψ' x) := by
          dsimp [ψ']; field_simp [hcos_d.ne', Real.pi_ne_zero]
  rw [hardyStripNorm_deIntegrandComplex_eq hα0 hα1 hlam hτ hd0 hdd, stripBoundaryL1_def,
    integral_congr_ae (Eventually.of_forall fun x ↦
      norm_deIntegrandComplex_sub_mul_I α hlam hτ x d)]
  obtain ⟨_, _, hbi⟩ := exists_hasBiExpStripDecay_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd
  have hint_pos : Integrable (fun x : ℝ ↦
      ‖deIntegrandComplex α lam τ ((x : ℂ) + (d : ℂ) * Complex.I)‖) :=
    (hbi.integrable_horiz zero_lt_one zero_lt_one (by rw [abs_of_pos hd0])).norm
  have hint_le := MeasureTheory.integral_mono hint_pos
    (hcov_int.const_mul (M / (2 * Real.cos d) * lam ^ (-α))) hpt
  rw [integral_const_mul, hcov, henv_val] at hint_le
  linarith [show (M / (2 * Real.cos d) * lam ^ (-α) * (1 / (α * (1 - α)))) +
      (M / (2 * Real.cos d) * lam ^ (-α) * (1 / (α * (1 - α)))) =
      (M / Real.cos d) / (α * (1 - α)) * lam ^ (-α) by ring]

/-- Uniform strip-norm constant $C(r)$ for any strip fraction $r \in (0, 1)$, independent of
$\alpha$, $\lambda$, and $\tau$. -/
noncomputable def deStripBoundConst (r : ℝ) : ℝ :=
  max (1 - Real.exp (-(Real.pi * (1 - Real.sin (r * Real.pi / 2)) /
      (2 * Real.tan (r * Real.pi / 2)))))⁻¹
    (Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)))⁻¹ /
    Real.cos (r * Real.pi / 2)

theorem deStripBoundConst_def :
    deStripBoundConst = fun r : ℝ ↦
      max (1 - Real.exp (-(Real.pi * (1 - Real.sin (r * Real.pi / 2)) /
          (2 * Real.tan (r * Real.pi / 2)))))⁻¹
        (Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)))⁻¹ /
        Real.cos (r * Real.pi / 2) := by rfl

@[simp, grind =] theorem deStripBoundConst_apply (r : ℝ) :
    deStripBoundConst r =
      max (1 - Real.exp (-(Real.pi * (1 - Real.sin (r * Real.pi / 2)) /
          (2 * Real.tan (r * Real.pi / 2)))))⁻¹
        (Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)))⁻¹ /
        Real.cos (r * Real.pi / 2) := by rfl

/-- `deStripBoundConst r` is strictly positive for every $r \in (0, 1)$. -/
theorem deStripBoundConst_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < deStripBoundConst r := by
  rw [deStripBoundConst_apply]
  have hr_pos : 0 < r * Real.pi / 2 := by positivity
  have hr_pi : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_r : 0 < Real.cos (r * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_pi⟩
  have hsin_lt : Real.sin (r * Real.pi / 2) < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hr_pi.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hr_pi
  have hsin_nn : 0 ≤ Real.sin (r * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le (by linarith [Real.pi_pos])
  have hcos_θ : 0 < Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  exact div_pos (lt_of_lt_of_le (inv_pos.mpr hcos_θ) (le_max_right _ _)) hcos_r

/-- Uniform Hardy-strip norm bound for every strip fraction $r \in (0, 1)$:
$\mathcal{N}(g_{\lambda,\psi_{DE}}, d) \le \frac{C(r)}{\alpha(1-\alpha)}\lambda^{-\alpha}$ for all
$0 < d \le r\,\mathrm{Im}\,x_0$, with $C(r)$ independent of $\alpha$, $\lambda$, and $\tau$. -/
theorem hardyStripNorm_deIntegrandComplex_le_const {α lam τ r d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im) :
    hardyStripNorm (deIntegrandComplex α lam τ) d ≤
      deStripBoundConst r / (α * (1 - α)) * lam ^ (-α) := by
  have hr_pos : 0 < r * Real.pi / 2 := by positivity
  have hr_pi : r * Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (r * Real.pi / 2) < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hr_pi.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hr_pi
  have hsin_nn : 0 ≤ Real.sin (r * Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan (r * Real.pi / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hr_pos hr_pi
  set d₀ := Real.pi * (1 - Real.sin (r * Real.pi / 2)) / (2 * Real.tan (r * Real.pi / 2))
  have hd₀ : 0 < d₀ := div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
  have hsum_eq : Real.sin (r * Real.pi / 2) + d₀ / Real.pi * Real.tan (r * Real.pi / 2) =
      (1 + Real.sin (r * Real.pi / 2)) / 2 := by
    dsimp [d₀]; field_simp [Real.pi_ne_zero, htan_pos.ne']; ring
  have hsplit := hardyStripNorm_deIntegrandComplex_le_of_split hα0 hα1 hlam hτ hr0 hr1 hd0 hd hd₀
    (by rw [hsum_eq]; linarith)
  dsimp only at hsplit; rw [hsum_eq] at hsplit
  have hcos_r : 0 < Real.cos (r * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_pi⟩
  have hd_le_rpi : d ≤ r * Real.pi / 2 :=
    hd.trans ((mul_le_mul_of_nonneg_left (dePrincipalPole_im_le_pi_div_two lam τ) hr0.le
      ).trans_eq (by ring))
  have hcos_ge : Real.cos (r * Real.pi / 2) ≤ Real.cos d :=
    Real.antitoneOn_cos ⟨hd0.le, by linarith [Real.pi_pos]⟩ ⟨hr_pos.le, by linarith [Real.pi_pos]⟩
      hd_le_rpi
  have hcos_θ : 0 < Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hdiv_le : max (1 - Real.exp (-d₀))⁻¹
      (Real.cos (Real.pi / 2 * ((1 + Real.sin (r * Real.pi / 2)) / 2)))⁻¹ / Real.cos d ≤
      deStripBoundConst r := by
    rw [deStripBoundConst_apply]
    exact div_le_div_of_nonneg_left (le_trans (inv_nonneg.mpr hcos_θ.le) (le_max_right _ _))
      hcos_r hcos_ge
  refine hsplit.trans ?_
  have hα_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hlam_pos : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam (-α)
  gcongr

/-- Exact Section 4.2 L610 bound in the substrip $0 < d \le \frac{1}{3}\mathrm{Im}\,x_0$:
$\mathcal{N}(g_{\lambda,\psi_{DE}}, d) \le \frac{\xi(d)}{\alpha(1-\alpha)}\lambda^{-\alpha}$. -/
theorem hardyStripNorm_deIntegrandComplex_le_xi_of_le_third {α lam τ d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hd : d ≤ (1 / 3 : ℝ) * (dePrincipalPole lam τ).im) :
    hardyStripNorm (deIntegrandComplex α lam τ) d ≤
      deXi d / (α * (1 - α)) * lam ^ (-α) := by
  have harg_eq : (1 / 3 : ℝ) * Real.pi / 2 = Real.pi / 6 := by ring
  have hsin_val : Real.sin ((1 / 3 : ℝ) * Real.pi / 2) = 1 / 2 := by
    rw [harg_eq, Real.sin_pi_div_six]
  have htan_val : Real.tan ((1 / 3 : ℝ) * Real.pi / 2) = 1 / Real.sqrt 3 := by
    rw [harg_eq, Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hsqrt3_gt : (8 / 5 : ℝ) < Real.sqrt 3 := by
    have : (8 / 5 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have ht_lt : Real.sin ((1 / 3 : ℝ) * Real.pi / 2) +
      (4 / 5 : ℝ) / Real.pi * Real.tan ((1 / 3 : ℝ) * Real.pi / 2) < 2 / 3 := by
    rw [hsin_val, htan_val]
    have hprod : (24 / 5 : ℝ) < Real.pi * Real.sqrt 3 := by nlinarith [Real.pi_gt_three]
    have hdiv : (4 / 5 : ℝ) / Real.pi * (1 / Real.sqrt 3) < 1 / 6 := by
      rw [show (4 / 5 : ℝ) / Real.pi * (1 / Real.sqrt 3) = (4 / 5 : ℝ) / (Real.pi * Real.sqrt 3)
        by ring, div_lt_iff₀ (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))]
      linarith
    linarith
  have ht_nn : 0 ≤ Real.sin ((1 / 3 : ℝ) * Real.pi / 2) +
      (4 / 5 : ℝ) / Real.pi * Real.tan ((1 / 3 : ℝ) * Real.pi / 2) := by
    rw [hsin_val, htan_val]; positivity
  have hsplit := hardyStripNorm_deIntegrandComplex_le_of_split hα0 hα1 hlam hτ
    (r := 1 / 3) (d₀ := 4 / 5) (by norm_num) (by norm_num) hd0 hd (by norm_num) (by linarith)
  dsimp only at hsplit
  have hinv1_le : (1 - Real.exp (-(4 / 5 : ℝ)))⁻¹ ≤ 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have he_lt : Real.exp (-(4 / 5 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    exact (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
  have hinv2_le : (Real.cos (Real.pi / 2 * (Real.sin ((1 / 3 : ℝ) * Real.pi / 2) +
      (4 / 5 : ℝ) / Real.pi * Real.tan ((1 / 3 : ℝ) * Real.pi / 2))))⁻¹ ≤ 2 := by
    have hcos_gt : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 2 *
        (Real.sin ((1 / 3 : ℝ) * Real.pi / 2) +
          (4 / 5 : ℝ) / Real.pi * Real.tan ((1 / 3 : ℝ) * Real.pi / 2))) := by
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
    exact (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
  have hd_pi : d < Real.pi / 2 :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ,
      dePrincipalPole_im_le_pi_div_two lam τ])
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_pi⟩
  have hcos_sin_pos : 0 < Real.cos (Real.pi / 2 * Real.sin d) := by
    have hsin_lt : Real.sin d < 1 := Real.sin_pi_div_two ▸
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hd_pi.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hd_pi
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_pos])
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hdiv_le : max (1 - Real.exp (-(4 / 5 : ℝ)))⁻¹
      (Real.cos (Real.pi / 2 * (Real.sin ((1 / 3 : ℝ) * Real.pi / 2) +
        (4 / 5 : ℝ) / Real.pi * Real.tan ((1 / 3 : ℝ) * Real.pi / 2))))⁻¹ / Real.cos d ≤
      deXi d := by
    refine (div_le_div_of_nonneg_right (max_le hinv1_le hinv2_le) hcos_d.le).trans ?_
    rw [deXi_apply]
    exact div_le_div_of_nonneg_left two_pos.le (mul_pos hcos_d hcos_sin_pos)
      (mul_le_of_le_one_right hcos_d.le (Real.cos_le_one _))
  refine hsplit.trans ?_
  have hα_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  have hlam_pos : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam (-α)
  gcongr

/-! ### Truncation and discretization error bounds -/

/-- Left truncation error bound from Section 4.2 (``). -/
noncomputable def deLeftTailBound (τ α : ℝ) (M : ℕ) (h : ℝ) : ℝ :=
  τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
    Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h))

theorem deLeftTailBound_def :
    deLeftTailBound = fun τ α (M : ℕ) h ↦ τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
      Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h)) := by rfl

@[simp, grind =] theorem deLeftTailBound_apply (τ α : ℝ) (M : ℕ) (h : ℝ) :
    deLeftTailBound τ α M h = τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
      Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h)) := by rfl

/-- Right truncation error bound from Section 4.2 (``). -/
noncomputable def deRightTailBound (lam τ α : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2) *
    Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h))

theorem deRightTailBound_def :
    deRightTailBound = fun lam τ α (N : ℕ) h ↦
      lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2) *
        Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h)) := by rfl

@[simp, grind =] theorem deRightTailBound_apply (lam τ α : ℝ) (N : ℕ) (h : ℝ) :
    deRightTailBound lam τ α N h =
      lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2) *
        Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h)) := by rfl

/-- Discretization error bound from Section 4.2 (``). -/
noncomputable def deDiscBound (α lam d h : ℝ) : ℝ :=
  (1 / (α * (1 - α))) * deXi d * lam ^ (-α) *
    (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)))

theorem deDiscBound_def :
    deDiscBound = fun α lam d h ↦ (1 / (α * (1 - α))) * deXi d * lam ^ (-α) *
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) := by rfl

@[simp, grind =] theorem deDiscBound_apply (α lam d h : ℝ) :
    deDiscBound α lam d h = (1 / (α * (1 - α))) * deXi d * lam ^ (-α) *
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) := by rfl

private lemma deIntegrand_le_left_env {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (x : ℝ) :
    deIntegrand α lam τ x ≤
      Real.pi / 2 * τ ^ (-α) * (Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x) := by
  rw [deIntegrand_apply]
  have hden_ge : τ ≤ τ + lam * Real.exp (Real.pi * Real.sinh x) := by
    linarith [mul_pos hlam (Real.exp_pos (Real.pi * Real.sinh x))]
  have hτ_pow : τ ^ (1 - α) * τ⁻¹ = τ ^ (-α) := by
    rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ]; congr 1; ring
  have hfrac := div_le_div_of_nonneg_left (Real.exp_pos (α * Real.pi * Real.sinh x)).le hτ hden_ge
  calc Real.pi / 2 * τ ^ (1 - α) *
        (Real.exp (α * Real.pi * Real.sinh x) / (τ + lam * Real.exp (Real.pi * Real.sinh x))) *
        Real.cosh x
      ≤ Real.pi / 2 * τ ^ (1 - α) * (Real.exp (α * Real.pi * Real.sinh x) / τ) * Real.cosh x := by
        have := Real.rpow_pos_of_pos hτ (1 - α); have := Real.cosh_pos x; gcongr
    _ = Real.pi / 2 * (τ ^ (1 - α) * τ⁻¹) *
          (Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hτ_pow]

private lemma hasDerivAt_exp_sinh_antideriv (α x : ℝ) (hα0 : 0 < α) :
    HasDerivAt (fun t ↦ (α * Real.pi)⁻¹ * Real.exp (α * Real.pi * Real.sinh t))
      (Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x) x :=
  (((Real.hasDerivAt_sinh x).const_mul (α * Real.pi)).exp.const_mul (α * Real.pi)⁻¹).congr_deriv
    (by field_simp [hα0.ne', Real.pi_ne_zero])

private lemma hasDerivAt_exp_sinh_cosh (α x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (α * Real.pi * Real.sinh t) * Real.cosh t)
      (Real.exp (α * Real.pi * Real.sinh x) * (α * Real.pi * Real.cosh x ^ 2 + Real.sinh x)) x :=
  ((((Real.hasDerivAt_sinh x).const_mul (α * Real.pi)).exp).mul
    (Real.hasDerivAt_cosh x)).congr_deriv (by ring)

private lemma left_exp_sinh_le_exp_exp {α : ℝ} (hα0 : 0 < α) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-α * Real.pi * Real.sinh u) ≤
      Real.exp (α * Real.pi / 2) * Real.exp (-(α * Real.pi / 2) * Real.exp u) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsinh : Real.exp u / 2 - 1 / 2 ≤ Real.sinh u := by
    rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  nlinarith [mul_pos hα0 Real.pi_pos]

private lemma mvt_mono_le {f F : ℝ → ℝ} {u v : ℝ} (hF : ∀ t, HasDerivAt F (f t) t) (huv : u ≤ v)
    (hmono : ∀ c ∈ Icc u v, f u ≤ f c) : (v - u) * f u ≤ F v - F u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope F hlt
      (fun t _ ↦ (hF t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF t).differentiableAt.differentiableWithinAt)
    rw [(hF c).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmvt
    have := hmono c ⟨hc.1.le, hc.2.le⟩; rw [← hmvt]; nlinarith

private lemma mvt_anti_le {f F : ℝ → ℝ} {u v : ℝ} (hF : ∀ t, HasDerivAt F (f t) t) (huv : u ≤ v)
    (hanti : ∀ c ∈ Icc u v, f v ≤ f c) : (v - u) * f v ≤ F v - F u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope F hlt
      (fun t _ ↦ (hF t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF t).differentiableAt.differentiableWithinAt)
    rw [(hF c).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmvt
    have := hanti c ⟨hc.1.le, hc.2.le⟩; rw [← hmvt]; nlinarith

private lemma sum_le_antideriv_of_monotoneOn {f F : ℝ → ℝ} {xmax h : ℝ} (hh : 0 < h)
    (hF : ∀ t, HasDerivAt F (f t) t) (hF_nn : ∀ t, 0 ≤ F t)
    (hf_mono : MonotoneOn f (Iic xmax)) (K : ℕ) :
    h * ∑ k ∈ Finset.range K, f (xmax - ((k + 1 : ℕ) : ℝ) * h) ≤ F xmax := by
  have hstep : ∀ k : ℕ, h * f (xmax - ((k + 1 : ℕ) : ℝ) * h) ≤
      F (xmax - (k : ℝ) * h) - F (xmax - ((k + 1 : ℕ) : ℝ) * h) := fun k ↦ by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiff : (xmax - (k : ℝ) * h) - (xmax - ((k + 1 : ℕ) : ℝ) * h) = h := by push_cast; ring
    have hle : xmax - ((k + 1 : ℕ) : ℝ) * h ≤ xmax - (k : ℝ) * h := by linarith
    have hm := mvt_mono_le hF hle fun c hc ↦
      hf_mono (show xmax - ((k + 1 : ℕ) : ℝ) * h ≤ xmax by push_cast; nlinarith)
        (hc.2.trans (by nlinarith)) hc.1
    rwa [hdiff] at hm
  have htel : ∑ k ∈ Finset.range K,
      (F (xmax - (k : ℝ) * h) - F (xmax - ((k + 1 : ℕ) : ℝ) * h)) =
      F xmax - F (xmax - (K : ℝ) * h) := by
    induction K with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := Finset.range K) fun k _ ↦ hstep k
  rw [htel] at hsum; linarith [hF_nn (xmax - (K : ℝ) * h)]

private lemma sum_le_antideriv_add_peak_of_three_piece {f F : ℝ → ℝ} {a b Mstar xmax h : ℝ}
    (hh : 0 < h) (hF : ∀ t, HasDerivAt F (f t) t) (hF_nn : ∀ t, 0 ≤ F t)
    (hf_nn : ∀ t, 0 ≤ f t) (hM : ∀ t ≤ b, f t ≤ Mstar)
    (h1 : MonotoneOn f (Iic a)) (h2 : AntitoneOn f (Icc a b)) (h3 : MonotoneOn f (Ici b))
    (K : ℕ) :
    h * ∑ k ∈ Finset.range K, f (xmax - ((k + 1 : ℕ) : ℝ) * h) ≤ F xmax + h * Mstar := by
  have hF_mono : Monotone F := monotone_of_deriv_nonneg (fun t ↦ (hF t).differentiableAt)
    fun t ↦ by rw [(hF t).deriv]; exact hf_nn t
  let pen : ℝ → ℝ := fun x ↦ if b ≤ x then 0 else if a < x then h * f x else h * Mstar
  have hpen_nn : ∀ x, 0 ≤ pen x := fun x ↦ by
    dsimp [pen]; split_ifs
    · exact le_rfl
    · exact mul_nonneg hh.le (hf_nn x)
    · exact mul_nonneg hh.le ((hf_nn b).trans (hM b le_rfl))
  have hpen_le : ∀ x, pen x ≤ h * Mstar := fun x ↦ by
    dsimp [pen]; split_ifs with hbx hax
    · exact mul_nonneg hh.le ((hf_nn b).trans (hM b le_rfl))
    · exact mul_le_mul_of_nonneg_left (hM x (le_of_not_ge hbx)) hh.le
    · exact le_rfl
  let t : ℕ → ℝ := fun k ↦ xmax - (k : ℝ) * h
  have hind : ∀ n : ℕ, h * ∑ k ∈ Finset.range n, f (t (k + 1)) ≤ F xmax - F (t n) + pen (t n) := by
    intro n; induction n with
    | zero => simp [t, hpen_nn]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hdiff : t n - t (n + 1) = h := by dsimp [t]; push_cast; ring
      have hlt : t (n + 1) ≤ t n := by linarith
      have hloc : pen (t n) + h * f (t (n + 1)) ≤ F (t n) - F (t (n + 1)) + pen (t (n + 1)) := by
        dsimp [pen]; split_ifs with hbn hbn1 han1 han hbn1' han1' han'
        · simpa [hdiff] using mvt_mono_le hF hlt fun c hc ↦ h3 hbn1 (hbn1.trans hc.1) hc.1
        · linarith [hF_mono hlt]
        · have hf1 := hM (t (n + 1)) (le_of_not_ge hbn1)
          have hF1 := hF_mono hlt; nlinarith
        · linarith
        · have := mvt_anti_le hF hlt fun c hc ↦
            h2 ⟨(le_of_lt han1').trans hc.1, hc.2.trans (le_of_not_ge hbn)⟩
              ⟨(le_of_lt han).trans le_rfl, le_of_not_ge hbn⟩ hc.2
          rw [hdiff] at this; linarith
        · have hL := mvt_mono_le hF (le_of_not_gt han1') fun c hc ↦
            h1 (le_of_not_gt han1') hc.2 hc.1
          have hR := mvt_anti_le hF (le_of_lt han) fun c hc ↦
            h2 ⟨hc.1, hc.2.trans (le_of_not_ge hbn)⟩ ⟨le_of_lt han, le_of_not_ge hbn⟩ hc.2
          have hf1 : f (t (n + 1)) ≤ Mstar := hM _ (le_of_not_ge hbn1')
          have hf2 : f (t n) ≤ Mstar := hM _ (le_of_not_ge hbn)
          have hq1 : (t n - a) * f (t (n + 1)) ≤ (t n - a) * Mstar :=
            mul_le_mul_of_nonneg_left hf1 (by linarith)
          have hq2 : (a - t (n + 1)) * f (t n) ≤ (a - t (n + 1)) * Mstar :=
            mul_le_mul_of_nonneg_left hf2 (by linarith)
          linarith [show (a - t (n + 1)) * f (t (n + 1)) + (t n - a) * f (t (n + 1)) =
              h * f (t (n + 1)) by rw [← add_mul, show a - t (n + 1) + (t n - a) = h by linarith],
            show (t n - a) * f (t n) + (a - t (n + 1)) * f (t n) = h * f (t n) by
              rw [← add_mul, show t n - a + (a - t (n + 1)) = h by linarith],
            show (t n - a) * Mstar + (a - t (n + 1)) * Mstar = h * Mstar by
              rw [← add_mul, show t n - a + (a - t (n + 1)) = h by linarith]]
        · linarith
        · linarith
        · have := mvt_mono_le hF hlt fun c hc ↦
            h1 (hlt.trans (le_of_not_gt han)) (hc.2.trans (le_of_not_gt han)) hc.1
          rw [hdiff] at this; linarith
      linarith
  have hK := hind K
  have h1 := hpen_le (t K)
  have h2 := hF_nn (t K)
  simpa [t] using show h * ∑ k ∈ Finset.range K, f (t (k + 1)) ≤ F xmax + h * Mstar by linarith

private lemma summable_exp_sinh_cosh_left {α : ℝ} (hα0 : 0 < α) (M : ℕ) {h : ℝ} (hh : 0 < h) :
    Summable (fun k : ℕ ↦
      Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
        Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x
  have hmono : MonotoneOn f (Iic (-Real.arsinh (1 / (α * Real.pi)))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Iic] at hx; rw [(hasDerivAt_exp_sinh_cosh α x).deriv]
    have hsinh_le : Real.sinh x ≤ -(1 / (α * Real.pi)) :=
      (Real.sinh_le_sinh.mpr hx.le).trans_eq (by rw [Real.sinh_neg, Real.sinh_arsinh])
    have hpos : 0 < α * Real.pi := mul_pos hα0 Real.pi_pos
    have hmul : α * Real.pi * Real.sinh x ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hsinh_le hpos.le
      rwa [mul_neg, mul_one_div_cancel hpos.ne'] at this
    have hsinh_neg : Real.sinh x ≤ 0 := by nlinarith
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith [Real.cosh_sq_sub_sinh_sq x])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.arsinh (1 / (α * Real.pi)) / h)
  have hshift : Summable (fun k : ℕ ↦ f (-(((M + N₀) + 1 + k : ℕ) : ℝ) * h)) := by
    refine summable_of_sum_range_le
      (c := ((α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh (((M + N₀ : ℕ) : ℝ) * h))) / h)
      (fun _ ↦ by dsimp [f]; positivity) fun K ↦ ?_
    have hle_M : -((M + N₀ : ℕ) : ℝ) * h ≤ -Real.arsinh (1 / (α * Real.pi)) := by
      have := (div_lt_iff₀ hh).mp hN₀; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hm := sum_le_antideriv_of_monotoneOn (f := f)
      (F := fun x ↦ (α * Real.pi)⁻¹ * Real.exp (α * Real.pi * Real.sinh x))
      hh (fun t ↦ hasDerivAt_exp_sinh_antideriv α t hα0) (fun t ↦ by positivity)
      (hmono.mono (Iic_subset_Iic.mpr hle_M)) K
    rw [le_div_iff₀' hh]
    have hsum_eq : ∑ k ∈ Finset.range K, f (-(((M + N₀) + 1 + k : ℕ) : ℝ) * h) =
        ∑ k ∈ Finset.range K, f (-((M + N₀ : ℕ) : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
    have hrhs_eq : (α * Real.pi)⁻¹ * Real.exp (α * Real.pi * Real.sinh (-((M + N₀ : ℕ) : ℝ) * h)) =
        (α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh (((M + N₀ : ℕ) : ℝ) * h)) := by
      rw [neg_mul, Real.sinh_neg]; congr 2; ring
    rw [hsum_eq, ← hrhs_eq]; exact hm
  exact (summable_nat_add_iff N₀).mp (hshift.congr fun k ↦ by
    dsimp [f]
    have harg : -(((M + N₀) + 1 + k : ℕ) : ℝ) * h = -((M + 1 + (k + N₀) : ℕ) : ℝ) * h := by
      push_cast; ring
    rw [harg])

private lemma leftTruncError_le_of_env_tsum {α lam τ B : ℝ} (hα0 : 0 < α) (hlam : 0 < lam)
    (hτ : 0 < τ) (M : ℕ) {h : ℝ} (hh : 0 < h)
    (henv : h * ∑' k : ℕ, Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
        Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h) ≤ B) :
    leftTruncError M h (deIntegrand α lam τ) ≤ Real.pi / 2 * τ ^ (-α) * B := by
  have hsum_env := summable_exp_sinh_cosh_left hα0 M hh
  have hpt : ∀ k : ℕ, |deIntegrand α lam τ ((-((M + 1 + k : ℕ) : ℤ) : ℝ) * h)| ≤
      Real.pi / 2 * τ ^ (-α) *
        (Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
          Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) := fun k ↦ by
    rw [abs_of_pos (deIntegrand_pos hlam hτ _)]
    simpa [Int.cast_neg, Int.cast_natCast] using
      deIntegrand_le_left_env (α := α) hlam hτ (-((M + 1 + k : ℕ) : ℝ) * h)
  have hsumm_g := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt (hsum_env.mul_left _)
  have htsum_le := hsumm_g.tsum_le_tsum hpt (hsum_env.mul_left _)
  rw [tsum_mul_left] at htsum_le
  rw [leftTruncError_def]
  calc h * ∑' k : ℕ, |deIntegrand α lam τ ((-((M + 1 + k : ℕ) : ℤ) : ℝ) * h)|
      ≤ h * (Real.pi / 2 * τ ^ (-α) *
          ∑' k : ℕ, Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
            Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) := mul_le_mul_of_nonneg_left htsum_le hh.le
    _ = Real.pi / 2 * τ ^ (-α) * (h * ∑' k : ℕ,
          Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
            Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) := by ring
    _ ≤ Real.pi / 2 * τ ^ (-α) * B :=
        mul_le_mul_of_nonneg_left henv (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hτ _).le)

private lemma leftTrunc_env_sum_le_monotone {α : ℝ} (hα0 : 0 < α) (M : ℕ) {h : ℝ} (hh : 0 < h)
    (hcond : 1 / (2 * Real.pi) ≤ α ∨ Real.arsinh (1 / (α * Real.pi)) ≤ (M : ℝ) * h) :
    h * ∑' k : ℕ, Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
        Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h) ≤
      (α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x
  let F : ℝ → ℝ := fun x ↦ (α * Real.pi)⁻¹ * Real.exp (α * Real.pi * Real.sinh x)
  have hf_mono : MonotoneOn f (Iic (-(M : ℝ) * h)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Iic] at hx; rw [(hasDerivAt_exp_sinh_cosh α x).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    rcases hcond with hα_ge | hM_ge
    · have h1 : (1 / 2 : ℝ) ≤ α * Real.pi := by
        have := (div_le_iff₀ (mul_pos two_pos Real.pi_pos)).mp hα_ge; linarith
      nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sinh x + 1)]
    · have hxi : x < -(M : ℝ) * h := hx
      have hsinh_le : Real.sinh x ≤ -(1 / (α * Real.pi)) :=
        (Real.sinh_le_sinh.mpr (show x ≤ -Real.arsinh (1 / (α * Real.pi)) by linarith)).trans_eq
          (by rw [Real.sinh_neg, Real.sinh_arsinh])
      have hpos : 0 < α * Real.pi := mul_pos hα0 Real.pi_pos
      have hmul : α * Real.pi * Real.sinh x ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hsinh_le hpos.le
        rwa [mul_neg, mul_one_div_cancel hpos.ne'] at this
      have hsinh_neg : Real.sinh x ≤ 0 := by nlinarith
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) fun K ↦ ?_
  have hbound := sum_le_antideriv_of_monotoneOn hh (fun t ↦ hasDerivAt_exp_sinh_antideriv α t hα0)
    (fun t ↦ by positivity) hf_mono K
  rw [Finset.mul_sum] at hbound
  have hsum_eq : ∑ k ∈ Finset.range K,
      h * (Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
        Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) =
      ∑ k ∈ Finset.range K, h * f (-(M : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h) :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [f]
      have harg : -((M + 1 + k : ℕ) : ℝ) * h = -(M : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; ring
      rw [harg]
  have hrhs_eq : F (-(M : ℝ) * h) =
      (α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) := by
    dsimp [F]; rw [neg_mul, Real.sinh_neg]; congr 2; ring
  rw [hsum_eq, ← hrhs_eq]; exact hbound

/-- Left truncation error bound (Section 4.2, ``): valid whenever
$1 / (2 \pi) \le \alpha$ or $\mathrm{arsinh}(1 / (\alpha \pi)) \le M h$. -/
theorem leftTruncError_deIntegrand_le {α lam τ : ℝ} (hα0 : 0 < α) (hlam : 0 < lam) (hτ : 0 < τ)
    (M : ℕ) {h : ℝ} (hh : 0 < h)
    (hcond : 1 / (2 * Real.pi) ≤ α ∨ Real.arsinh (1 / (α * Real.pi)) ≤ (M : ℝ) * h) :
    leftTruncError M h (deIntegrand α lam τ) ≤ deLeftTailBound τ α M h := by
  have h1 := leftTruncError_le_of_env_tsum hα0 hlam hτ M hh
    (leftTrunc_env_sum_le_monotone hα0 M hh hcond)
  rw [deLeftTailBound_apply]
  have hstep := left_exp_sinh_le_exp_exp hα0 (mul_nonneg (Nat.cast_nonneg M) hh.le)
  calc leftTruncError M h (deIntegrand α lam τ)
      ≤ Real.pi / 2 * τ ^ (-α) *
          ((α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h))) := h1
    _ = τ ^ (-α) / (2 * α) * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) := by
        field_simp [hα0.ne', Real.pi_ne_zero]
    _ ≤ τ ^ (-α) / (2 * α) * (Real.exp (α * Real.pi / 2) *
          Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h))) := by
        have := Real.rpow_pos_of_pos hτ (-α); gcongr
    _ = _ := by ring

/-- Unconditional left truncation error bound valid for ALL $\alpha \in (0, 1)$,
$M \in \mathbb{N}$, and $h > 0$. -/
theorem leftTruncError_deIntegrand_le_unconditional {α lam τ : ℝ} (hα0 : 0 < α)
    (hlam : 0 < lam) (hτ : 0 < τ) (M : ℕ) {h : ℝ} (hh : 0 < h) :
    leftTruncError M h (deIntegrand α lam τ) ≤
      deLeftTailBound τ α M h + h * (Real.pi / 2 * τ ^ (-α) * (1 + 1 / (α * Real.pi))) := by
  rcases le_or_gt (1 / (2 * Real.pi)) α with hα_ge | hα_lt
  · exact (leftTruncError_deIntegrand_le hα0 hlam hτ M hh (Or.inl hα_ge)).trans
      (le_add_of_nonneg_right (by have := Real.rpow_pos_of_pos hτ (-α); positivity))
  · let f : ℝ → ℝ := fun x ↦ Real.exp (α * Real.pi * Real.sinh x) * Real.cosh x
    let F : ℝ → ℝ := fun x ↦ (α * Real.pi)⁻¹ * Real.exp (α * Real.pi * Real.sinh x)
    set p := α * Real.pi
    have hp0 : 0 < p := mul_pos hα0 Real.pi_pos
    have hp_lt : 2 * p < 1 := by
      have := (lt_div_iff₀ (mul_pos two_pos Real.pi_pos)).mp hα_lt; dsimp [p]; linarith
    set disc := Real.sqrt (1 - 4 * p ^ 2)
    have hdisc_pos : 0 < disc := Real.sqrt_pos.mpr (by nlinarith)
    have hdisc_sq : disc ^ 2 = 1 - 4 * p ^ 2 := Real.sq_sqrt (by nlinarith)
    have hdisc_lt1 : disc < 1 := by nlinarith [hdisc_sq, sq_pos_of_pos hp0]
    set s₁ := (-1 - disc) / (2 * p)
    set s₂ := (-1 + disc) / (2 * p)
    have hs₁₂ : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hs₁_gt : -(1 / p) < s₁ := by
      dsimp [s₁]; rw [show -(1 / p) = (-2) / (2 * p) by field_simp [hp0.ne']]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hs₁_lt0 : s₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hquad : ∀ s : ℝ, p * (1 + s ^ 2) + s = p * (s - s₁) * (s - s₂) := fun s ↦ by
      dsimp [s₁, s₂]; field_simp [hp0.ne']; nlinarith [hdisc_sq]
    set a := Real.arsinh s₁; set b := Real.arsinh s₂
    have hab : a ≤ b := Real.arsinh_le_arsinh.mpr hs₁₂
    have hderiv_sign : ∀ x : ℝ, deriv f x =
        Real.exp (p * Real.sinh x) * (p * (Real.sinh x - s₁) * (Real.sinh x - s₂)) := fun x ↦ by
      rw [(hasDerivAt_exp_sinh_cosh α x).deriv,
        show Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq x],
        show α * Real.pi = p from rfl, hquad]
    have hm1 : MonotoneOn f (Iic a) := monotoneOn_of_deriv_nonneg (convex_Iic a)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Iic] at hx; rw [hderiv_sign]
        have hs := (Real.sinh_le_sinh.mpr hx.le).trans_eq (Real.sinh_arsinh s₁)
        have hprod : 0 ≤ (Real.sinh x - s₁) * (Real.sinh x - s₂) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        exact mul_nonneg (Real.exp_pos _).le (by rw [mul_assoc]; exact mul_nonneg hp0.le hprod)
    have hm2 : AntitoneOn f (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [hderiv_sign]
        have hlo := (Real.sinh_arsinh s₁).symm.trans_le (Real.sinh_le_sinh.mpr hx.1.le)
        have hhi := (Real.sinh_le_sinh.mpr hx.2.le).trans_eq (Real.sinh_arsinh s₂)
        have hprod : (Real.sinh x - s₁) * (Real.sinh x - s₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hp0.le hprod)
    have hm3 : MonotoneOn f (Ici b) := monotoneOn_of_deriv_nonneg (convex_Ici b)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_exp_sinh_cosh α x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx; rw [hderiv_sign]
        have hs := (Real.sinh_arsinh s₂).symm.trans_le (Real.sinh_le_sinh.mpr hx.le)
        have hprod : 0 ≤ (Real.sinh x - s₁) * (Real.sinh x - s₂) :=
          mul_nonneg (by linarith) (by linarith)
        exact mul_nonneg (Real.exp_pos _).le (by rw [mul_assoc]; exact mul_nonneg hp0.le hprod)
    have hfa : f a ≤ 1 + 1 / p := by
      dsimp [f, a]; rw [Real.sinh_arsinh, Real.cosh_arsinh]
      have hexp1 : Real.exp (p * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hcosh1 : Real.sqrt (1 + s₁ ^ 2) ≤ 1 + 1 / p := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + 1 / p)]
        exact Real.sqrt_le_sqrt (by nlinarith [div_pos one_pos hp0])
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hexp1).trans hcosh1
    have hM : ∀ t ≤ b, f t ≤ 1 + 1 / p := fun t ht ↦ by
      rcases le_or_gt t a with hta | hta
      · exact (hm1 hta le_rfl hta).trans hfa
      · exact (hm2 ⟨le_rfl, hab⟩ ⟨hta.le, ht⟩ hta.le).trans hfa
    have henv : h * ∑' k : ℕ, Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
        Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h) ≤
        (α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) +
          h * (1 + 1 / (α * Real.pi)) := by
      rw [← tsum_mul_left]
      refine Real.tsum_le_of_sum_range_le (fun k ↦ by positivity) fun K ↦ ?_
      have hbound := sum_le_antideriv_add_peak_of_three_piece hh
        (fun t ↦ hasDerivAt_exp_sinh_antideriv α t hα0)
        (fun t ↦ by positivity) (fun t ↦ by positivity)
        hM hm1 hm2 hm3 (xmax := -(M : ℝ) * h) K
      rw [Finset.mul_sum] at hbound
      have hsum_eq : ∑ k ∈ Finset.range K,
          h * (Real.exp (α * Real.pi * Real.sinh (-((M + 1 + k : ℕ) : ℝ) * h)) *
            Real.cosh (-((M + 1 + k : ℕ) : ℝ) * h)) =
          ∑ k ∈ Finset.range K, h * f (-(M : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h) :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [f]
          have harg : -((M + 1 + k : ℕ) : ℝ) * h = -(M : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h := by
            push_cast; ring
          rw [harg]
      have hrhs_eq : F (-(M : ℝ) * h) + h * (1 + 1 / p) =
          (α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) +
            h * (1 + 1 / (α * Real.pi)) := by
        dsimp [F, p]; rw [neg_mul, Real.sinh_neg]; congr 3; ring
      rw [hsum_eq, ← hrhs_eq]; exact hbound
    have h1 := leftTruncError_le_of_env_tsum hα0 hlam hτ M hh henv
    have hstep := left_exp_sinh_le_exp_exp hα0 (mul_nonneg (Nat.cast_nonneg M) hh.le)
    rw [deLeftTailBound_apply]
    have hrew : Real.pi / 2 * τ ^ (-α) *
        ((α * Real.pi)⁻¹ * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) +
          h * (1 + 1 / (α * Real.pi))) =
        τ ^ (-α) / (2 * α) * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) +
          h * (Real.pi / 2 * τ ^ (-α) * (1 + 1 / (α * Real.pi))) := by
      field_simp [hα0.ne', Real.pi_ne_zero]
    have h2 : τ ^ (-α) / (2 * α) * Real.exp (-α * Real.pi * Real.sinh ((M : ℝ) * h)) ≤
        τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
          Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h)) :=
      (mul_le_mul_of_nonneg_left hstep
        (div_nonneg (Real.rpow_pos_of_pos hτ (-α)).le (mul_pos two_pos hα0).le)).trans_eq (by ring)
    linarith

private lemma rightTruncError_deIntegrand_eq_left {α lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (N : ℕ) (h : ℝ) :
    rightTruncError N h (deIntegrand α lam τ) =
      τ ^ (1 - α) * lam ^ (-α) * leftTruncError N h (deIntegrand (1 - α) τ lam) := by
  rw [rightTruncError_def, leftTruncError_def]
  have htsum : ∑' k : ℕ, |deIntegrand α lam τ (((N + 1 + k : ℕ) : ℝ) * h)| =
      τ ^ (1 - α) * lam ^ (-α) *
        ∑' k : ℕ, |deIntegrand (1 - α) τ lam ((-((N + 1 + k : ℕ) : ℤ) : ℝ) * h)| := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hneg := deIntegrand_neg (α := α) (τ := τ) hlam (-(((N + 1 + k : ℕ) : ℝ) * h))
    rw [neg_neg] at hneg
    rw [hneg, abs_mul,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hlam _))]
    congr 1; refine congr_arg abs (congr_arg (deIntegrand (1 - α) τ lam) ?_); push_cast; ring
  rw [htsum]; ring

private lemma mul_deLeftTailBound_eq_deRightTailBound {α lam τ : ℝ} (hlam : 0 < lam)
    (N : ℕ) (h : ℝ) :
    τ ^ (1 - α) * lam ^ (-α) * deLeftTailBound lam (1 - α) N h =
      deRightTailBound lam τ α N h := by
  rw [deLeftTailBound_apply, deRightTailBound_apply]
  have hlam_pow : lam ^ (-α) * lam ^ (-(1 - α)) = lam⁻¹ := by
    rw [← Real.rpow_add hlam, ← Real.rpow_neg_one lam]; congr 1; ring
  calc τ ^ (1 - α) * lam ^ (-α) * (lam ^ (-(1 - α)) / (2 * (1 - α)) *
        Real.exp ((1 - α) * Real.pi / 2) *
        Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h)))
      = (lam ^ (-α) * lam ^ (-(1 - α))) * τ ^ (1 - α) / (2 * (1 - α)) *
          Real.exp ((1 - α) * Real.pi / 2) *
          Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h)) := by ring
    _ = _ := by rw [hlam_pow]

/-- Right truncation error bound (Section 4.2, ``): valid whenever
$1 / (2 \pi) \le 1 - \alpha$ or $\mathrm{arsinh}(1 / ((1 - \alpha) \pi)) \le N h$. -/
theorem rightTruncError_deIntegrand_le {α lam τ : ℝ} (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (N : ℕ) {h : ℝ} (hh : 0 < h)
    (hcond : 1 / (2 * Real.pi) ≤ 1 - α ∨ Real.arsinh (1 / ((1 - α) * Real.pi)) ≤ (N : ℝ) * h) :
    rightTruncError N h (deIntegrand α lam τ) ≤ deRightTailBound lam τ α N h := by
  rw [rightTruncError_deIntegrand_eq_left hlam hτ, ← mul_deLeftTailBound_eq_deRightTailBound hlam]
  exact mul_le_mul_of_nonneg_left
    (leftTruncError_deIntegrand_le (by linarith) hτ hlam N hh hcond)
    (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hlam _)).le

/-- Unconditional right truncation error bound valid for ALL $\alpha \in (0, 1)$,
$N \in \mathbb{N}$, and $h > 0$. -/
theorem rightTruncError_deIntegrand_le_unconditional {α lam τ : ℝ} (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    rightTruncError N h (deIntegrand α lam τ) ≤
      deRightTailBound lam τ α N h +
        h * (Real.pi / 2 * lam⁻¹ * τ ^ (1 - α) * (1 + 1 / ((1 - α) * Real.pi))) := by
  rw [rightTruncError_deIntegrand_eq_left hlam hτ]
  have hfac_nn : 0 ≤ τ ^ (1 - α) * lam ^ (-α) :=
    (mul_pos (Real.rpow_pos_of_pos hτ (1 - α)) (Real.rpow_pos_of_pos hlam (-α))).le
  have hbound := mul_le_mul_of_nonneg_left
    (leftTruncError_deIntegrand_le_unconditional (by linarith : 0 < 1 - α) hτ hlam N hh) hfac_nn
  have hlam_pow : lam ^ (-α) * lam ^ (-(1 - α)) = lam⁻¹ := by
    rw [← Real.rpow_add hlam, ← Real.rpow_neg_one lam]; congr 1; ring
  refine hbound.trans_eq ?_
  rw [mul_add, mul_deLeftTailBound_eq_deRightTailBound hlam]
  congr 1
  calc τ ^ (1 - α) * lam ^ (-α) *
        (h * (Real.pi / 2 * lam ^ (-(1 - α)) * (1 + 1 / ((1 - α) * Real.pi))))
      = h * (Real.pi / 2 * (lam ^ (-α) * lam ^ (-(1 - α))) * τ ^ (1 - α) *
          (1 + 1 / ((1 - α) * Real.pi))) := by ring
    _ = _ := by rw [hlam_pow]

/-- Discretization error bound for `deIntegrand` in terms of `hardyStripNorm`. -/
theorem discretizationError_deIntegrand_le_hardyStripNorm {α lam τ d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) (hh : 0 < h) :
    discretizationError h (deIntegrand α lam τ) ≤
      (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) *
        hardyStripNorm (deIntegrandComplex α lam τ) d := by
  have hmem := memHardyStrip_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd
  have hre : (fun x : ℝ ↦ (deIntegrandComplex α lam τ (x : ℂ)).re) = deIntegrand α lam τ :=
    funext (deIntegrandComplex_ofReal_re α lam τ)
  rw [discretizationError_def, ← hre]
  exact abs_integral_re_sub_sincQuadInf_le_of_memHardyStrip hmem hh

/-- Exact Section 4.2 discretization error bound for $0 < d \le \frac{1}{3}\mathrm{Im}\,x_0$. -/
theorem discretizationError_deIntegrand_le {α lam τ d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hd : d ≤ (1 / 3 : ℝ) * (dePrincipalPole lam τ).im) (hh : 0 < h) :
    discretizationError h (deIntegrand α lam τ) ≤ deDiscBound α lam d h := by
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  have hsinh : 0 < Real.sinh (Real.pi * d / h) := Real.sinh_pos_iff.mpr (by positivity)
  refine (discretizationError_deIntegrand_le_hardyStripNorm hα0 hα1 hlam hτ hd0 hdd hh).trans ?_
  rw [deDiscBound_apply]
  exact (mul_le_mul_of_nonneg_left
    (hardyStripNorm_deIntegrandComplex_le_xi_of_le_third hα0 hα1 hlam hτ hd0 hd)
    (by positivity)).trans_eq (by ring)

/-- Uniform discretization error bound for any strip fraction $r \in (0, 1)$. -/
theorem discretizationError_deIntegrand_le_const {α lam τ r d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im)
    (hh : 0 < h) :
    discretizationError h (deIntegrand α lam τ) ≤
      (1 / (α * (1 - α))) * deStripBoundConst r * lam ^ (-α) *
        (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) := by
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  have hsinh : 0 < Real.sinh (Real.pi * d / h) := Real.sinh_pos_iff.mpr (by positivity)
  refine (discretizationError_deIntegrand_le_hardyStripNorm hα0 hα1 hlam hτ hd0 hdd hh).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (hardyStripNorm_deIntegrandComplex_le_const hα0 hα1 hlam hτ hr0 hr1 hd0 hd)
    (by positivity)).trans_eq (by ring)

/-! ### Proposition 1 and Section 4.2 step-size error bounds -/

private lemma summable_deIntegrand_sample {α lam τ d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) (hh : 0 < h) :
    Summable (fun ℓ : ℤ ↦ deIntegrand α lam τ (ℓ * h)) :=
  ((memHardyStrip_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd).summable_re_sample hh).congr
    fun ℓ ↦ by
      rw [show (ℓ : ℂ) * (h : ℂ) = (((ℓ : ℝ) * h : ℝ) : ℂ) by push_cast; rfl,
        deIntegrandComplex_ofReal_re]

/-- **Proposition 1** (``–``): exact double-exponential scalar quadrature
error bound for $0 < d \le \frac{1}{3}\mathrm{Im}\,x_0$ under the monotone tail conditions. -/
theorem quadError_deIntegrand_le_prop1 {α lam τ d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hd : d ≤ (1 / 3 : ℝ) * (dePrincipalPole lam τ).im)
    (M N : ℕ) (hh : 0 < h)
    (hL : 1 / (2 * Real.pi) ≤ α ∨ Real.arsinh (1 / (α * Real.pi)) ≤ (M : ℝ) * h)
    (hR : 1 / (2 * Real.pi) ≤ 1 - α ∨ Real.arsinh (1 / ((1 - α) * Real.pi)) ≤ (N : ℝ) * h) :
    quadError M N h (deIntegrand α lam τ) ≤
      deDiscBound α lam d h + deLeftTailBound τ α M h + deRightTailBound lam τ α N h := by
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  exact (quadError_le_discretizationError_add_trunc M N hh.le
      (summable_deIntegrand_sample hα0 hα1 hlam hτ hd0 hdd hh)).trans <|
    add_le_add (add_le_add (discretizationError_deIntegrand_le hα0 hα1 hlam hτ hd0 hd hh)
      (leftTruncError_deIntegrand_le hα0 hlam hτ M hh hL))
      (rightTruncError_deIntegrand_le hα1 hlam hτ N hh hR)

/-- Fully unconditional double-exponential scalar quadrature error bound for ALL
$\alpha \in (0, 1)$, $\lambda, \tau > 0$, $r \in (0, 1)$, $0 < d \le r\,\mathrm{Im}\,x_0$,
$M, N \in \mathbb{N}$, and $h > 0$. -/
theorem quadError_deIntegrand_le_unconditional {α lam τ r d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im)
    (M N : ℕ) (hh : 0 < h) :
    quadError M N h (deIntegrand α lam τ) ≤
      (1 / (α * (1 - α))) * deStripBoundConst r * lam ^ (-α) *
        (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) +
      (deLeftTailBound τ α M h + h * (Real.pi / 2 * τ ^ (-α) * (1 + 1 / (α * Real.pi)))) +
      (deRightTailBound lam τ α N h +
        h * (Real.pi / 2 * lam⁻¹ * τ ^ (1 - α) * (1 + 1 / ((1 - α) * Real.pi)))) := by
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  exact (quadError_le_discretizationError_add_trunc M N hh.le
      (summable_deIntegrand_sample hα0 hα1 hlam hτ hd0 hdd hh)).trans <|
    add_le_add (add_le_add (discretizationError_deIntegrand_le_const hα0 hα1 hlam hτ hr0 hr1 hd0
      hd hh) (leftTruncError_deIntegrand_le_unconditional hα0 hlam hτ M hh))
      (rightTruncError_deIntegrand_le_unconditional hα1 hlam hτ N hh)

/-- Clean unconditional-in-$r$ bound once $M h \ge \mathrm{arsinh}(1/(\alpha\pi))$ and
$N h \ge \mathrm{arsinh}(1/((1-\alpha)\pi))$ (vanishing peak terms). -/
theorem quadError_deIntegrand_le_const_of_large_MN {α lam τ r d h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hd : d ≤ r * (dePrincipalPole lam τ).im)
    (M N : ℕ) (hh : 0 < h)
    (hL : Real.arsinh (1 / (α * Real.pi)) ≤ (M : ℝ) * h)
    (hR : Real.arsinh (1 / ((1 - α) * Real.pi)) ≤ (N : ℝ) * h) :
    quadError M N h (deIntegrand α lam τ) ≤
      (1 / (α * (1 - α))) * deStripBoundConst r * lam ^ (-α) *
        (Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h))) +
      deLeftTailBound τ α M h + deRightTailBound lam τ α N h := by
  have hdd : d < (dePrincipalPole lam τ).im :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ])
  exact (quadError_le_discretizationError_add_trunc M N hh.le
      (summable_deIntegrand_sample hα0 hα1 hlam hτ hd0 hdd hh)).trans <|
    add_le_add (add_le_add (discretizationError_deIntegrand_le_const hα0 hα1 hlam hτ hr0 hr1 hd0
      hd hh) (leftTruncError_deIntegrand_le hα0 hlam hτ M hh (Or.inr hL)))
      (rightTruncError_deIntegrand_le hα1 hlam hτ N hh (Or.inr hR))

/-- Positivity of `deStepSize d μ n` (``) whenever $4 d n \ge \mu e$. -/
theorem deStepSize_pos {d μ : ℝ} {n : ℕ} (hd : 0 < d) (hμ : 0 < μ)
    (hn : μ * Real.exp 1 ≤ 4 * d * (n : ℝ)) : 0 < deStepSize d μ n := by
  rw [deStepSize_apply]
  have hn_pos : 0 < (n : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hμ (Real.exp_pos 1)) hn) (by positivity)
  have hlog : 1 ≤ Real.log (4 * d * (n : ℝ) / μ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hμ).mpr (by linarith))
  exact div_pos (by linarith) hn_pos

/-- Section 4.2 inequality (``): for $h = \frac{1}{n}\ln(4 d n / \mu)$ with
$4 d n \ge \mu e$,
$\frac{e^{-\pi d / h}}{2\sinh(\pi d / h)} \le \frac{1}{1 - e^{-\frac{\pi}{2}\mu e}}
\exp\!\left(\frac{-2\pi d n}{\ln(4 d n / \mu)}\right)$. -/
theorem exp_div_two_sinh_le_deStepSize {d μ : ℝ} {n : ℕ} (hd : 0 < d) (hμ : 0 < μ)
    (hn : μ * Real.exp 1 ≤ 4 * d * (n : ℝ)) :
    let h := deStepSize d μ n
    Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) ≤
      (1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1))⁻¹ *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / μ)) := by
  intro h
  have hh : 0 < h := deStepSize_pos hd hμ hn
  have hn_pos : 0 < (n : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hμ (Real.exp_pos 1)) hn) (by positivity)
  set x := 4 * d * (n : ℝ) / μ
  have hx_ge : Real.exp 1 ≤ x := (le_div_iff₀ hμ).mpr (by linarith)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge
  have hlog_pos : 0 < Real.log x := by
    have : 1 ≤ Real.log x := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hx_ge; linarith
  have hlog_le : Real.log x ≤ x / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
    rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1; linarith
  set y := Real.pi * d / h
  have h2y_eq : 2 * y = 2 * Real.pi * d * (n : ℝ) / Real.log x := by
    dsimp [y, h, x]; rw [deStepSize_apply]; field_simp [hn_pos.ne', hlog_pos.ne']
  have h2y_ge : Real.pi / 2 * μ * Real.exp 1 ≤ 2 * y := by
    rw [h2y_eq, le_div_iff₀ hlog_pos]
    refine (mul_le_mul_of_nonneg_left hlog_le
      (mul_pos (mul_pos (half_pos Real.pi_pos) hμ) (Real.exp_pos 1)).le).trans_eq ?_
    dsimp [x]; field_simp [hμ.ne', (Real.exp_pos 1).ne']; ring
  have hrewrite : Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) =
      (1 - Real.exp (-2 * y))⁻¹ * Real.exp (-2 * y) := by
    rw [show -Real.pi * d / h = -y by dsimp [y]; ring, Real.sinh_eq]
    have hden_eq : 2 * ((Real.exp y - Real.exp (-y)) / 2) =
        Real.exp y * (1 - Real.exp (-2 * y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    rw [hden_eq, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
    calc Real.exp (-y) * (Real.exp (-y) * (1 - Real.exp (-2 * y))⁻¹)
        = (1 - Real.exp (-2 * y))⁻¹ * (Real.exp (-y) * Real.exp (-y)) := by ring
      _ = (1 - Real.exp (-2 * y))⁻¹ * Real.exp (-2 * y) := by rw [← Real.exp_add]; congr 2; ring
  have hden_pos : 0 < 1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      have := mul_pos (mul_pos (half_pos Real.pi_pos) hμ) (Real.exp_pos 1); linarith))
  have hden_le : 1 - Real.exp (-(Real.pi / 2) * μ * Real.exp 1) ≤ 1 - Real.exp (-2 * y) := by
    linarith [Real.exp_le_exp.mpr (show -2 * y ≤ -(Real.pi / 2) * μ * Real.exp 1 by linarith)]
  have hneg_eq : -2 * y = -2 * Real.pi * d * (n : ℝ) / Real.log x := by
    have := congr_arg Neg.neg h2y_eq; simpa [neg_div, neg_mul] using this
  rw [hrewrite, ← hneg_eq]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hden_le) (Real.exp_pos _).le

/-- Section 4.2 truncation exponent identity (L693):
$\exp(-c \exp(n h)) = \exp(-4 c d n / \mu)$ for $h = \frac{1}{n}\ln(4 d n / \mu)$. -/
theorem exp_neg_mul_exp_mul_deStepSize {d μ : ℝ} {n : ℕ} (hd : 0 < d) (hμ : 0 < μ)
    (hn : 0 < n) (c : ℝ) :
    Real.exp (-c * Real.exp ((n : ℝ) * deStepSize d μ n)) =
      Real.exp (-4 * c * d * (n : ℝ) / μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [deStepSize_apply, mul_div_cancel₀ _ hn_pos.ne',
    Real.exp_log (div_pos (mul_pos (mul_pos (by norm_num) hd) hn_pos) hμ)]
  congr 1; ring

/-- Section 4.2 combined scalar error bound (`` / ``) for $M = N = n$ and
$h = \mathrm{deStepSize}\,d\,(\mathrm{deMu}\,\alpha)\,n$ on
$0 < d \le \frac{1}{3}\mathrm{Im}\,x_0$, matching
$K_\alpha \xi(d) \lambda^{-\alpha} \exp(-2 \pi d n / \ln(4 d n / \mu))$ plus faster-decaying
truncation tails. -/
theorem quadError_deIntegrand_le_stepSize {α lam τ d : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hd : d ≤ (1 / 3 : ℝ) * (dePrincipalPole lam τ).im)
    (hn : deMu α * Real.exp 1 ≤ 4 * d * (n : ℝ))
    (hL : 1 / (2 * Real.pi) ≤ α ∨
      Real.arsinh (1 / (α * Real.pi)) ≤ (n : ℝ) * deStepSize d (deMu α) n)
    (hR : 1 / (2 * Real.pi) ≤ 1 - α ∨
      Real.arsinh (1 / ((1 - α) * Real.pi)) ≤ (n : ℝ) * deStepSize d (deMu α) n) :
    let h := deStepSize d (deMu α) n
    quadError n n h (deIntegrand α lam τ) ≤
      (deConstK α * deXi d * lam ^ (-α) +
        τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) +
        lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2)) *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) := by
  intro h
  have hμ : 0 < deMu α := deMu_pos hα0 hα1
  have hh : 0 < h := deStepSize_pos hd0 hμ hn
  have hn_pos_r : 0 < (n : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hμ (Real.exp_pos 1)) hn) (by positivity)
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_r
  have hlog_ge : 1 ≤ Real.log (4 * d * (n : ℝ) / deMu α) := Real.log_exp 1 ▸
    Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hμ).mpr (by linarith))
  have hprop := quadError_deIntegrand_le_prop1 hα0 hα1 hlam hτ hd0 hd n n hh hL hR
  have hkk := exp_div_two_sinh_le_deStepSize hd0 hμ hn
  have hd_pi : d < Real.pi / 2 :=
    hd.trans_lt (by nlinarith [dePrincipalPole_im_pos lam τ,
      dePrincipalPole_im_le_pi_div_two lam τ])
  have hxi_pos : 0 < deXi d := deXi_pos (by rw [abs_of_pos hd0]; exact hd_pi)
  have h1mα : 0 < 1 - α := by linarith
  have hdisc_le : deDiscBound α lam d h ≤
      deConstK α * deXi d * lam ^ (-α) *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) := by
    rw [deDiscBound_apply, deConstK_apply]
    have hpre_nn : 0 ≤ 1 / (α * (1 - α)) * deXi d * lam ^ (-α) :=
      mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_pos hα0 h1mα).le) hxi_pos.le)
        (Real.rpow_pos_of_pos hlam (-α)).le
    exact (mul_le_mul_of_nonneg_left hkk hpre_nn).trans_eq (by ring)
  have htail_exp : ∀ β : ℝ, deMu α ≤ β →
      Real.exp (-(β * Real.pi / 2) * Real.exp ((n : ℝ) * h)) ≤
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) := by
    intro β hβ
    rw [exp_neg_mul_exp_mul_deStepSize hd0 hμ hn_pos (β * Real.pi / 2)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α) ≤
        2 * Real.pi * d * (n : ℝ) := div_le_self (by positivity) hlog_ge
    have h2 : 2 * Real.pi * d * (n : ℝ) ≤ 4 * (β * Real.pi / 2) * d * (n : ℝ) / deMu α := by
      rw [le_div_iff₀ hμ]; nlinarith [mul_pos (mul_pos Real.pi_pos hd0) hn_pos_r]
    linarith [show -4 * (β * Real.pi / 2) * d * (n : ℝ) / deMu α =
        -(4 * (β * Real.pi / 2) * d * (n : ℝ) / deMu α) by ring,
      show -2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α) =
        -(2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) by ring]
  have hL_le : deLeftTailBound τ α n h ≤
      τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) := by
    rw [deLeftTailBound_apply]
    exact mul_le_mul_of_nonneg_left (htail_exp α (by rw [deMu_apply]; exact min_le_left _ _))
      (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hτ (-α)).le (by positivity))
        (Real.exp_pos _).le)
  have hR_le : deRightTailBound lam τ α n h ≤
      lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2) *
        Real.exp (-2 * Real.pi * d * (n : ℝ) / Real.log (4 * d * (n : ℝ) / deMu α)) := by
    rw [deRightTailBound_apply]
    exact mul_le_mul_of_nonneg_left
      (htail_exp (1 - α) (by rw [deMu_apply]; exact min_le_right _ _))
      (mul_nonneg (div_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le)
        (Real.rpow_pos_of_pos hτ (1 - α)).le) (by positivity)) (Real.exp_pos _).le)
  linarith

end Papers.arxiv_2107_05860
