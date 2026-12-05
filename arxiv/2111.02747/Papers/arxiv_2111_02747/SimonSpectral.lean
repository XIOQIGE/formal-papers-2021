module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.CompletelyMonotone.HankelKernel
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace

/-!
# Simon's Spectral Representation and Log-Concavity/Convexity on $(0, 2]$

Formalizes the first part of Section 2 of Stefan Gerhold and Thomas Simon, *A converse to the
neo-classical inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`):
superadditivity of convex functions vanishing at $0$, Simon's spectral Laplace representations for
$E_\alpha(x^\alpha)$ and $E_\beta(-x^\beta)$, complete monotonicity of $\varphi_\alpha$,
$1/E_\alpha(x^\alpha)$, and $\psi_\alpha$, log-concavity and log-convexity of
$x \mapsto E_\alpha(x^\alpha)$ for $\alpha \in (0, 2]$ (Theorem 2.2), and the resulting
multiplicativity inequalities on $(0, 2]$.

## Main declarations

* `convexOn_Ici_zero_superadditive`, `concaveOn_Ici_zero_subadditive`: superadditivity and
  subadditivity on $[0, \infty)$ for convex and concave functions vanishing at $0$.
* `mittagLefflerPhi`, `mittagLefflerPsi`, `integrableOn_mittagLefflerPhi_integrand`,
  `integrableOn_mittagLefflerPsi_integrand`, `mittagLefflerOne_rpow_eq_exp_div_sub_phi`,
  `mittagLefflerOne_neg_rpow_eq_integral`: Simon's spectral remainders and representations.
* `isCompletelyMonotoneOnIoi_mittagLefflerPhi`,
  `isCompletelyMonotoneOnIoi_inv_mittagLefflerOne_rpow`,
  `isCompletelyMonotoneOnIoi_mittagLefflerPsi`: complete monotonicity on $(0, \infty)$.
* `concaveOn_log_mittagLefflerOne_rpow`, `concaveOn_Ici_log_mittagLefflerOne_rpow`,
  `convexOn_log_mittagLefflerOne_rpow`, `convexOn_Ici_log_mittagLefflerOne_rpow`,
  `mittagLefflerOne_two_rpow_two`, `convexOn_log_mittagLefflerOne_two_rpow_two`,
  `mittagLefflerOne_add_rpow_le_mul_of_lt_one`,
  `mul_le_mittagLefflerOne_add_rpow_of_le_two`: log-concavity, log-convexity, and
  multiplicativity inequalities for $x \mapsto E_\alpha(x^\alpha)$ with $\alpha \in (0, 2]$.

## Source correspondence

In `mittag-leffler06.tex` (`\label{se:ml proofs}`):
* Lemma 2.1 (superadditivity of convex $f$ with $f(0) = 0$): `convexOn_Ici_zero_superadditive`,
  `concaveOn_Ici_zero_subadditive`.
* Theorem 2.2 (`\label{thm:logcc}`): `mittagLefflerPhi`, `mittagLefflerPsi`,
  `mittagLefflerOne_rpow_eq_exp_div_sub_phi`, `mittagLefflerOne_neg_rpow_eq_integral`,
  `isCompletelyMonotoneOnIoi_mittagLefflerPhi`,
  `isCompletelyMonotoneOnIoi_inv_mittagLefflerOne_rpow`,
  `isCompletelyMonotoneOnIoi_mittagLefflerPsi`, `concaveOn_log_mittagLefflerOne_rpow`,
  `convexOn_log_mittagLefflerOne_rpow`, `mittagLefflerOne_add_rpow_le_mul_of_lt_one`,
  `mul_le_mittagLefflerOne_add_rpow_of_le_two`.
* Boundary $\alpha = 2$ remark: `mittagLefflerOne_two_rpow_two`,
  `convexOn_log_mittagLefflerOne_two_rpow_two`.
-/

public section

open Filter Function MeasureTheory Real Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Superadditivity and Subadditivity from Convexity at Zero -/

/-- Convexity on $[0, \infty)$ with $f(0) = 0$ implies superadditivity on $[0, \infty)$. -/
theorem convexOn_Ici_zero_superadditive {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (hf0 : f 0 = 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : f x + f y ≤ f (x + y) := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  rcases hxy.eq_or_lt with hzero | hpos
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩; simp [hf0]
  · have hscale : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = x + y → f u ≤ u / (x + y) * f (x + y) :=
      fun u v hu hv huv ↦ by
        have hc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxy)
          (div_nonneg hv hpos.le) (div_nonneg hu hpos.le) (by field_simp [hpos.ne']; linarith)
        have harg : v / (x + y) * 0 + u / (x + y) * (x + y) = u := by field_simp [hpos.ne']; ring
        simp only [smul_eq_mul, hf0] at hc; rw [harg] at hc; linarith
    calc f x + f y ≤ x / (x + y) * f (x + y) + y / (x + y) * f (x + y) :=
          add_le_add (hscale x y hx hy rfl) (hscale y x hy hx (add_comm y x))
      _ = ((x + y) / (x + y)) * f (x + y) := by ring
      _ = f (x + y) := by rw [div_self hpos.ne', one_mul]

/-- Concavity on $[0, \infty)$ with $f(0) = 0$ implies subadditivity on $[0, \infty)$. -/
theorem concaveOn_Ici_zero_subadditive {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hf0 : f 0 = 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x + y) ≤ f x + f y := by
  have h := convexOn_Ici_zero_superadditive hf.neg (by simp [hf0]) hx hy
  simp only [Pi.neg_apply] at h; linarith

/-! ### Simon's Spectral Laplace Remainder Functions $\varphi_\alpha$ and $\psi_\alpha$ -/

/-- Spectral Laplace remainder $\varphi_\alpha(x)$ in Simon's representation of
$E_\alpha(x^\alpha)$. -/
noncomputable def mittagLefflerPhi (α x : ℝ) : ℝ :=
  sin (α * π) / π * ∫ t in Ioi (0 : ℝ),
    t ^ (α - 1) * exp (-x * t) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)

/-- Definitional unfolding of `mittagLefflerPhi`. -/
lemma mittagLefflerPhi_def (α x : ℝ) :
    mittagLefflerPhi α x = sin (α * π) / π * ∫ t in Ioi (0 : ℝ),
      t ^ (α - 1) * exp (-x * t) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1) := by
  unfold mittagLefflerPhi; rfl

/-- Normalized spectral remainder $\psi_\alpha(x) = 1 - \alpha \mathrm{e}^{-x} \varphi_\alpha(x)$
for $1 < \alpha < 2$. -/
noncomputable def mittagLefflerPsi (α x : ℝ) : ℝ :=
  1 - α * sin (α * π) / π * ∫ t in Ioi (0 : ℝ),
    t ^ (α - 1) * exp (-x * (1 + t)) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)

/-- Definitional unfolding of `mittagLefflerPsi`. -/
lemma mittagLefflerPsi_def (α x : ℝ) :
    mittagLefflerPsi α x = 1 - α * sin (α * π) / π * ∫ t in Ioi (0 : ℝ),
      t ^ (α - 1) * exp (-x * (1 + t)) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1) := by
  unfold mittagLefflerPsi; rfl

private lemma one_sub_cos_mul_pi_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    0 < 1 - cos (α * π) := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hcos := strictAntiOn_cos ⟨le_rfl, pi_nonneg⟩
      ⟨by positivity, by nlinarith [pi_pos]⟩ (by positivity : 0 < α * π)
    rw [cos_zero] at hcos; linarith
  · have hsym : cos (α * π) = cos ((2 - α) * π) := by
      rw [show α * π = -((2 - α) * π) + 2 * π by ring, cos_add_two_pi, cos_neg]
    have hcos := strictAntiOn_cos ⟨le_rfl, pi_nonneg⟩
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ (by nlinarith [pi_pos] : 0 < (2 - α) * π)
    rw [cos_zero, ← hsym] at hcos; linarith

private lemma phiDenom_ge_rpow {α t : ℝ} (ht : 0 < t) :
    (1 - cos (α * π)) / 2 * (t ^ α + 1) ^ 2 ≤ t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1 := by
  rw [show t ^ (2 * α) = (t ^ α) ^ 2 by
    rw [← rpow_natCast (t ^ α), ← rpow_mul ht.le]; congr 1; ring]
  have hsq : 0 ≤ (1 + cos (α * π)) / 2 * (t ^ α - 1) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith [neg_one_le_cos (α * π)]) zero_le_two) (sq_nonneg _)
  linarith

private lemma phiDenom_pos {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (ht : 0 < t) :
    0 < t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1 := by
  have := one_sub_cos_mul_pi_pos hα0 hα2 hα1; have := rpow_pos_of_pos ht α
  exact lt_of_lt_of_le (by positivity) (phiDenom_ge_rpow ht)

private noncomputable def phiBaseKernel (α t : ℝ) : ℝ :=
  t ^ (α - 1) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)

private lemma phiBaseKernel_nonneg {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (ht : 0 < t) : 0 ≤ phiBaseKernel α t := by
  have := phiDenom_pos hα0 hα2 hα1 ht; dsimp only [phiBaseKernel]; positivity

private lemma measurable_phiBaseKernel (α : ℝ) : Measurable (phiBaseKernel α) :=
  (measurable_id.pow_const (α - 1)).div (((measurable_id.pow_const (2 * α)).sub
    (measurable_const.mul (measurable_id.pow_const α))).add measurable_const)

private lemma integrableOn_phiBaseKernel {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    IntegrableOn (phiBaseKernel α) (Ioi 0) := by
  have hc := one_sub_cos_mul_pi_pos hα0 hα2 hα1; set C : ℝ := 2 / (1 - cos (α * π))
  have hmeas := (measurable_phiBaseKernel α).aestronglyMeasurable (μ := volume.restrict (Ioi 0))
  have h1 : IntegrableOn (phiBaseKernel α) (Ioc 0 1) := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul C).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_of_nonneg (phiBaseKernel_nonneg hα0 hα2 hα1 ht.1)]
    have hge1 : (1 - cos (α * π)) / 2 ≤ t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1 := by
      have := phiDenom_ge_rpow (α := α) ht.1
      have : (1 : ℝ) ≤ (t ^ α + 1) ^ 2 := by have := rpow_nonneg ht.1.le α; nlinarith
      nlinarith
    dsimp only [phiBaseKernel, C]
    exact (div_le_div_of_nonneg_left (rpow_nonneg ht.1.le _) (by positivity) hge1).trans_eq
      (by field_simp [hc.ne'])
  have h2 : IntegrableOn (phiBaseKernel α) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul
      C).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_of_nonneg (phiBaseKernel_nonneg hα0 hα2 hα1 ht0)]
    have hge : (1 - cos (α * π)) / 2 * (t ^ α) ^ 2 ≤ t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1 := by
      have := phiDenom_ge_rpow (α := α) ht0
      have : (t ^ α) ^ 2 ≤ (t ^ α + 1) ^ 2 := by have := rpow_nonneg ht0.le α; nlinarith
      nlinarith
    have h2pow : t ^ (α - 1) / (t ^ α) ^ 2 = t ^ (-α - 1) := by
      rw [← rpow_natCast (t ^ α), ← rpow_mul ht0.le, ← rpow_sub ht0]; congr 1; ring
    dsimp only [phiBaseKernel, C]
    exact (div_le_div_of_nonneg_left (rpow_nonneg ht0.le _) (by positivity) hge).trans_eq
      (by rw [← h2pow]; field_simp [hc.ne'])
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

/-- Half-line integrability of the integrand of `mittagLefflerPhi` for $0 < \alpha < 2$,
$\alpha \ne 1$, and $x \ge 0$. -/
theorem integrableOn_mittagLefflerPhi_integrand {α x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * exp (-x * t) /
      (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ ↦ exp (-x * t) * phiBaseKernel α t) :=
    (measurable_exp.comp (measurable_const.mul measurable_id)).mul (measurable_phiBaseKernel α)
  refine IntegrableOn.congr_fun ((integrableOn_phiBaseKernel hα0 hα2 hα1).mono'
    hm.aestronglyMeasurable ?_) (fun _ _ ↦ by dsimp only [phiBaseKernel]; ring) measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (phiBaseKernel_nonneg hα0 hα2 hα1 ht0))]
  exact mul_le_of_le_one_left (phiBaseKernel_nonneg hα0 hα2 hα1 ht0)
    (exp_le_one_iff.mpr (by nlinarith))

/-- Half-line integrability of the integrand of `mittagLefflerPsi` for $0 < \alpha < 2$,
$\alpha \ne 1$, and $x \ge 0$. -/
theorem integrableOn_mittagLefflerPsi_integrand {α x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * exp (-x * (1 + t)) /
      (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_mittagLefflerPhi_integrand hα0 hα2 hα1 hx).const_mul
    (exp (-x))) (fun t _ ↦ by rw [show -x * (1 + t) = -x + -x * t by ring, exp_add]; ring)
    measurableSet_Ioi

/-! ### Log-Polar Cauchy--Goursat Evaluation of the Stieltjes Transform of $\varphi_\alpha$ -/

section SimonContour
open Complex (I)

private lemma cexp_sub_ofReal_ne_zero_of_abs_im_lt_two_pi {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : |w.im| < 2 * π) (hne : w ≠ (log s : ℂ)) : Complex.exp w - (s : ℂ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp w = Complex.exp (log s : ℂ) by
      rw [← Complex.ofReal_exp, exp_log hs]; exact sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
    add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hk0 : k = 0 := by
    have : |w.im| = |(k : ℝ)| * (2 * π) := by
      rw [show w.im = (k : ℝ) * (2 * π) by linarith, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π)]
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0 <;> [rw [abs_of_nonneg h0] at hki; rw [abs_of_neg h0] at hki]
      <;> omega
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hne hk

private lemma cexp_sub_one_ne_zero_of_abs_im_lt_two_pi {z : ℂ} (hz : |z.im| < 2 * π)
    (hz0 : z ≠ 0) : Complex.exp z - 1 ≠ 0 := by
  simpa using cexp_sub_ofReal_ne_zero_of_abs_im_lt_two_pi zero_lt_one hz
    (by simpa [log_one] using hz0)

private noncomputable def bernoulliInvSlope (z : ℂ) : ℂ :=
  dslope (fun w : ℂ ↦ (dslope (fun u : ℂ ↦ Complex.exp u - 1) 0 w)⁻¹) 0 z

private lemma differentiableOn_bernoulliInvSlope :
    DifferentiableOn ℂ bernoulliInvSlope {z : ℂ | |z.im| < 2 * π} := by
  let S₀ : Set ℂ := {z : ℂ | |z.im| < 2 * π}
  have hS₀_open : IsOpen S₀ :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hd1 : DifferentiableOn ℂ (dslope (fun u : ℂ ↦ Complex.exp u - 1) 0) univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr
      (Complex.differentiable_exp.sub_const 1).differentiableOn
  have hne : ∀ z ∈ S₀, dslope (fun u : ℂ ↦ Complex.exp u - 1) 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, ((Complex.hasDerivAt_exp 0).sub_const 1).deriv, Complex.exp_zero]
      exact one_ne_zero
    · rw [dslope_of_ne _ hz0, slope_def_field, Complex.exp_zero, sub_self, sub_zero, sub_zero]
      exact div_ne_zero (cexp_sub_one_ne_zero_of_abs_im_lt_two_pi hz hz0) hz0
  exact (Complex.differentiableOn_dslope (hS₀_open.mem_nhds (by simp [S₀, pi_pos]))).mpr
    ((hd1.mono (subset_univ _)).inv hne)

private lemma bernoulliInvSlope_eq_of_ne {z : ℂ} (hz : |z.im| < 2 * π) (hz0 : z ≠ 0) :
    bernoulliInvSlope z = (Complex.exp z - 1)⁻¹ - z⁻¹ := by
  have hexp_ne := cexp_sub_one_ne_zero_of_abs_im_lt_two_pi hz hz0
  have hd0 : dslope (fun u : ℂ ↦ Complex.exp u - 1) 0 0 = 1 := by
    rw [dslope_same, ((Complex.hasDerivAt_exp 0).sub_const 1).deriv, Complex.exp_zero]
  have hdz : dslope (fun u : ℂ ↦ Complex.exp u - 1) 0 z = (Complex.exp z - 1) / z := by
    rw [dslope_of_ne _ hz0, slope_def_field, Complex.exp_zero, sub_self, sub_zero, sub_zero]
  dsimp only [bernoulliInvSlope]
  rw [dslope_of_ne _ hz0, slope_def_field, hdz, hd0, inv_one, sub_zero]; field_simp [hz0, hexp_ne]

private noncomputable def simonLogNum (α : ℝ) (w : ℂ) : ℂ :=
  (1 - (α : ℂ)⁻¹) + bernoulliInvSlope ((α : ℂ) * w) - (α : ℂ)⁻¹ * bernoulliInvSlope w

private noncomputable def simonLogKernel (α s : ℝ) (w : ℂ) : ℂ :=
  dslope (simonLogNum α) (log s : ℂ) w / dslope (fun z : ℂ ↦ Complex.exp z - (s : ℂ)) (log s : ℂ) w

private lemma mem_simonStrip_of_abs_im_le_pi {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {w : ℂ}
    (hw : |w.im| ≤ π) : |w.im| < 2 * π ∧ |α * w.im| < 2 * π :=
  ⟨by linarith [pi_pos], by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul_of_nonneg_left hw hα0.le).trans_lt (by nlinarith [pi_pos])⟩

private lemma differentiableOn_simonLogKernel {α s : ℝ} (hs : 1 < s) :
    DifferentiableOn ℂ (simonLogKernel α s) {w : ℂ | |w.im| < 2 * π ∧ |α * w.im| < 2 * π} := by
  let U : Set ℂ := {w : ℂ | |w.im| < 2 * π ∧ |α * w.im| < 2 * π}
  have hU_open : IsOpen U := (isOpen_lt (continuous_abs.comp Complex.continuous_im)
    continuous_const).inter (isOpen_lt (continuous_abs.comp (continuous_const.mul
      Complex.continuous_im)) continuous_const)
  have hw₀_mem : (log s : ℂ) ∈ U := by simp [U, pi_pos]
  have hG : DifferentiableOn ℂ (simonLogNum α) U := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ ↦ bernoulliInvSlope ((α : ℂ) * w)) U :=
      differentiableOn_bernoulliInvSlope.comp (differentiableOn_id.const_mul (α : ℂ))
        fun _ hw ↦ by simpa [Set.mem_ofPred] using hw.2
    have h2 : DifferentiableOn ℂ bernoulliInvSlope U :=
      differentiableOn_bernoulliInvSlope.mono fun _ hw ↦ hw.1
    exact ((differentiableOn_const _).add h1).sub (h2.const_mul _)
  have hdG := (Complex.differentiableOn_dslope (hU_open.mem_nhds hw₀_mem)).mpr hG
  have hdE : DifferentiableOn ℂ (dslope (fun z : ℂ ↦ Complex.exp z - (s : ℂ)) (log s : ℂ)) univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr
      (Complex.differentiable_exp.sub_const (s : ℂ)).differentiableOn
  have hs0 : 0 < s := by linarith
  refine hdG.div (hdE.mono (subset_univ _)) fun w hw ↦ ?_
  by_cases hw0 : w = (log s : ℂ)
  · subst hw0
    rw [dslope_same, ((Complex.hasDerivAt_exp _).sub_const (s : ℂ)).deriv,
      ← Complex.ofReal_exp, exp_log hs0]
    exact Complex.ofReal_ne_zero.mpr hs0.ne'
  · rw [dslope_of_ne _ hw0, slope_def_field, ← Complex.ofReal_exp, exp_log hs0, sub_self, sub_zero]
    exact div_ne_zero (cexp_sub_ofReal_ne_zero_of_abs_im_lt_two_pi hs0 hw.1 hw0)
      (sub_ne_zero.mpr hw0)

private lemma simonLogNum_eq_of_ne {α : ℝ} (hα0 : 0 < α) {w : ℂ} (hw1 : |w.im| < 2 * π)
    (hw2 : |α * w.im| < 2 * π) (hw0 : w ≠ 0) :
    simonLogNum α w = Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - 1) -
      (α : ℂ)⁻¹ * (Complex.exp w / (Complex.exp w - 1)) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hαw0 : (α : ℂ) * w ≠ 0 := mul_ne_zero hαc hw0
  have hαw_im : |((α : ℂ) * w).im| < 2 * π := by simpa using hw2
  have he1 := cexp_sub_one_ne_zero_of_abs_im_lt_two_pi hw1 hw0
  have heα := cexp_sub_one_ne_zero_of_abs_im_lt_two_pi hαw_im hαw0; dsimp only [simonLogNum]
  rw [bernoulliInvSlope_eq_of_ne hαw_im hαw0, bernoulliInvSlope_eq_of_ne hw1 hw0]
  field_simp [hαc, hw0, he1, heα]; ring

private lemma simonLogNum_log {α s : ℝ} (hα0 : 0 < α) (hs : 1 < s) :
    simonLogNum α (log s : ℂ) = ((s ^ α / (s ^ α - 1) - (α * (s - 1))⁻¹ * s : ℝ) : ℂ) := by
  have hs0 : 0 < s := by linarith
  rw [simonLogNum_eq_of_ne hα0 (by simp [pi_pos]) (by simp [pi_pos])
    (Complex.ofReal_ne_zero.mpr (log_pos hs).ne')]
  have hew : Complex.exp (log s : ℂ) = (s : ℂ) := by rw [← Complex.ofReal_exp, exp_log hs0]
  have heαw : Complex.exp ((α : ℂ) * (log s : ℂ)) = ((s ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, rpow_def_of_pos hs0, mul_comm]
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hsα1 : ((s ^ α : ℝ) : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (one_lt_rpow hs hα0)).ne'
  rw [hew, heαw]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα0.ne', hs1, hsα1]

private lemma simonLogKernel_eq_of_ne {α s : ℝ} (hα0 : 0 < α) (hs : 1 < s) {w : ℂ}
    (hw : |w.im| < 2 * π ∧ |α * w.im| < 2 * π) (hw0 : w ≠ 0) (hws : w ≠ (log s : ℂ)) :
    simonLogKernel α s w = (Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - 1) -
      (α : ℂ)⁻¹ * (Complex.exp w / (Complex.exp w - 1)) - simonLogNum α (log s : ℂ)) /
      (Complex.exp w - (s : ℂ)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have he_sub := cexp_sub_ofReal_ne_zero_of_abs_im_lt_two_pi hs0 hw.1 hws
  rw [simonLogKernel, dslope_of_ne _ hws, dslope_of_ne _ hws, slope_def_field, slope_def_field,
    ← Complex.ofReal_exp, exp_log hs0, sub_self, sub_zero, simonLogNum_eq_of_ne hα0 hw.1 hw.2 hw0]
  field_simp [sub_ne_zero.mpr hws, he_sub]

private lemma simonLogKernel_horiz_diff {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hs : 1 < s) (x : ℝ) :
    simonLogKernel α s ((x : ℂ) + (-π : ℝ) * I) - simonLogKernel α s ((x : ℂ) + (π : ℝ) * I) =
      -2 * I * (sin (α * π) : ℂ) * ((exp (α * x) / ((exp x + s) *
        (exp (2 * α * x) - 2 * cos (α * π) * exp (α * x) + 1)) : ℝ) : ℂ) := by
  set z₁ : ℂ := (x : ℂ) + (-π : ℝ) * I; set z₂ : ℂ := (x : ℂ) + (π : ℝ) * I
  have hz₁_st := mem_simonStrip_of_abs_im_le_pi hα0 hα2 (w := z₁) (by simp [z₁, abs_of_pos pi_pos])
  have hz₂_st := mem_simonStrip_of_abs_im_le_pi hα0 hα2 (w := z₂) (by simp [z₂, abs_of_pos pi_pos])
  have hz₁_0 : z₁ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [z₁, pi_ne_zero] at this
  have hz₂_0 : z₂ ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [z₂, pi_ne_zero] at this
  have hz₁_s : z₁ ≠ (log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [z₁, pi_ne_zero] at this
  have hz₂_s : z₂ ≠ (log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [z₂, pi_ne_zero] at this
  rw [simonLogKernel_eq_of_ne hα0 hs hz₁_st hz₁_0 hz₁_s,
    simonLogKernel_eq_of_ne hα0 hs hz₂_st hz₂_0 hz₂_s]
  set a : ℂ := (exp (α * x) : ℂ); set e : ℂ := Complex.exp (((α * π : ℝ) : ℂ) * I)
  set e' : ℂ := Complex.exp (-(((α * π : ℝ) : ℂ) * I))
  have hex1 : Complex.exp z₁ = -(exp x : ℂ) := by
    dsimp only [z₁]; rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp z₂ = -(exp x : ℂ) := by
    dsimp only [z₂]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hαx1 : Complex.exp ((α : ℂ) * z₁) = a * e' := by
    dsimp only [a, e', z₁]
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; congr 2; push_cast
    ring
  have hαx2 : Complex.exp ((α : ℂ) * z₂) = a * e := by
    dsimp only [a, e, z₂]
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; congr 2; push_cast
    ring
  have hE1 : a * e' - 1 ≠ 0 := by
    rw [← hαx1]; exact cexp_sub_one_ne_zero_of_abs_im_lt_two_pi (by simpa using hz₁_st.2)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα0.ne') hz₁_0)
  have hE2 : a * e - 1 ≠ 0 := by
    rw [← hαx2]; exact cexp_sub_one_ne_zero_of_abs_im_lt_two_pi (by simpa using hz₂_st.2)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα0.ne') hz₂_0)
  have hDpos : (exp x : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod : (a * e' - 1) * (a * e - 1) =
      ((exp (2 * α * x) - 2 * cos (α * π) * exp (α * x) + 1 : ℝ) : ℂ) := by
    have he_inv : e' * e = 1 := by
      dsimp only [e, e']; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcos : e + e' = 2 * (cos (α * π) : ℂ) := by
      dsimp only [e, e']; rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    have hsq : a * a = (exp (2 * α * x) : ℂ) := by
      dsimp only [a]; rw [← Complex.ofReal_mul, ← exp_add]; congr 2; ring
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    change (a * e' - 1) * (a * e - 1) = (exp (2 * α * x) : ℂ) - 2 * (cos (α * π) : ℂ) * a + 1
    linear_combination a * a * he_inv - a * hcos + hsq
  have hsin : e - e' = 2 * I * (sin (α * π) : ℂ) := by
    dsimp only [e, e']; rw [Complex.ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination -(Complex.exp (-((α * π : ℝ) : ℂ) * I) -
      Complex.exp (((α * π : ℝ) : ℂ) * I)) * Complex.I_sq
  have hrhs : ((exp (α * x) / ((exp x + s) *
      (exp (2 * α * x) - 2 * cos (α * π) * exp (α * x) + 1)) : ℝ) : ℂ) =
      a / (((exp x : ℂ) + (s : ℂ)) * ((a * e' - 1) * (a * e - 1))) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← hprod]
  rw [hex1, hex2, hαx1, hαx2, show -(exp x : ℂ) - (s : ℂ) = -((exp x : ℂ) + (s : ℂ)) by ring, hrhs]
  field_simp [hDpos, hE1, hE2]; linear_combination -a * hsin

private lemma norm_exp_sub_ge_of_ge {z : ℂ} {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ exp z.re) :
    exp z.re / 2 ≤ ‖Complex.exp z - (r : ℂ)‖ := by
  have htri := norm_sub_norm_le (Complex.exp z) (r : ℂ)
  rw [Complex.norm_exp, Complex.norm_real, norm_of_nonneg hr.le] at htri; linarith

private lemma norm_exp_sub_ge_of_le {z : ℂ} {r : ℝ} (hr : 0 < r) (h : exp z.re ≤ r / 2) :
    r / 2 ≤ ‖Complex.exp z - (r : ℂ)‖ := by
  have htri := norm_sub_norm_le (r : ℂ) (Complex.exp z)
  rw [norm_sub_rev, Complex.norm_exp, Complex.norm_real, norm_of_nonneg hr.le] at htri; linarith

private lemma tendsto_simonLogKernel_right_edge {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hs : 1 < s) : Tendsto (fun M : ℝ ↦
      I • ∫ y : ℝ in (-π)..π, simonLogKernel α s ((M : ℂ) + y * I)) atTop (𝓝 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs; set c₀ : ℂ := simonLogNum α (log s : ℂ)
  set B : ℝ := 2 + 2 / α + ‖c₀‖; rw [show (0 : ℂ) = I • (0 : ℂ) by simp]
  refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_
    (by simpa using ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (2 * B)).mul_const (2 * π))))
  filter_upwards [eventually_ge_atTop (max (max (|log s| + 1) (log (2 * s))) (log 2 / α))]
    with M hM
  have hM1 : |log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have heM : 2 * s ≤ exp M := exp_log (by positivity : 0 < 2 * s) ▸
    exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
  have heαM : 2 ≤ exp (α * M) := exp_log (by norm_num : (0 : ℝ) < 2) ▸ exp_le_exp.mpr
    (((div_le_iff₀ hα0).mp (le_trans (le_max_right _ _) hM)).trans_eq (mul_comm _ _))
  rw [norm_norm]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ simonLogKernel α s ((M : ℂ) + (y : ℂ) * I)) (a := -π) (b := π)
    (C := 2 * B * exp (-M)) fun y hy ↦ ?_
  · simpa [abs_of_pos (by linarith [pi_pos] : 0 < π - -π), show π - -π = 2 * π by ring] using hle
  · rw [uIoc_of_le (by linarith [pi_pos] : -π ≤ π)] at hy
    set z : ℂ := (M : ℂ) + (y : ℂ) * I; have hzre : z.re = M := by simp [z]
    have hαre : ((α : ℂ) * z).re = α * M := by simp [z]
    have hz0 : z ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [z] at this; linarith [abs_nonneg (log s)]
    have hzs : z ≠ (log s : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp [z] at this; linarith [le_abs_self (log s)]
    rw [simonLogKernel_eq_of_ne hα0 hs (mem_simonStrip_of_abs_im_le_pi hα0 hα2 (w := z)
      (by rw [show z.im = y by simp [z]]; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)) hz0 hzs, norm_div]
    have hD : exp M / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ :=
      hzre ▸ norm_exp_sub_ge_of_ge hs0 (by rw [hzre]; exact heM)
    have hEα : exp (α * M) / 2 ≤ ‖Complex.exp ((α : ℂ) * z) - 1‖ := by
      simpa [hαre] using norm_exp_sub_ge_of_ge zero_lt_one (z := (α : ℂ) * z)
        (by rw [hαre]; linarith)
    have hE1 : exp M / 2 ≤ ‖Complex.exp z - 1‖ := by
      simpa [hzre] using norm_exp_sub_ge_of_ge zero_lt_one (z := z) (by rw [hzre]; linarith)
    have hb1 : ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1)‖ ≤ 2 := by
      rw [norm_div, Complex.norm_exp, hαre, div_le_iff₀ (lt_of_lt_of_le (by positivity) hEα)]
      linarith
    have hb2 : ‖(α : ℂ)⁻¹ * (Complex.exp z / (Complex.exp z - 1))‖ ≤ 2 / α := by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_of_nonneg hα0.le, norm_div, Complex.norm_exp,
        hzre]
      have hq : exp M / ‖Complex.exp z - 1‖ ≤ 2 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hE1)]; linarith
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
    have hN : ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1) -
        (α : ℂ)⁻¹ * (Complex.exp z / (Complex.exp z - 1)) - c₀‖ ≤ B :=
      (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) _)
    exact (div_le_div₀ (by positivity) hN (by positivity) hD).trans_eq (by rw [exp_neg]; field_simp)

private lemma tendsto_simonLogKernel_left_edge {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hs : 1 < s) : Tendsto (fun M : ℝ ↦
        I • ∫ y : ℝ in (-π)..π, simonLogKernel α s ((-M : ℝ) + y * I))
      atTop (𝓝 (2 * (π : ℂ) * I * (simonLogNum α (log s : ℂ) / (s : ℂ)))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs; set c₀ : ℂ := simonLogNum α (log s : ℂ)
  rw [show 2 * (π : ℂ) * I * (c₀ / (s : ℂ)) = I • ∫ _y : ℝ in (-π)..π, (c₀ / (s : ℂ)) by
    simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]; push_cast; ring]
  refine tendsto_const_nhds.smul ?_
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    have h1 := (tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα0))).const_mul (4 / s)
    have h2 := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      ((4 / (α * s)) + 2 * ‖c₀‖ / s ^ 2)
    simpa using (h1.add h2).mul_const (2 * π))
  filter_upwards [eventually_ge_atTop (max (max (|log s| + 1) (log 2)) (log 2 / α))] with M hM
  have hM1 : |log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have heM2 : exp (-M) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos M)]
    have : 2 ≤ exp M := exp_log (by norm_num : (0 : ℝ) < 2) ▸
      exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
    linarith
  have heαM : exp (-(α * M)) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have : 2 ≤ exp (α * M) := exp_log (by norm_num : (0 : ℝ) < 2) ▸ exp_le_exp.mpr
      (((div_le_iff₀ hα0).mp (le_trans (le_max_right _ _) hM)).trans_eq (mul_comm _ _))
    linarith
  have hint_q : IntervalIntegrable (fun y : ℝ ↦ simonLogKernel α s ((-M : ℝ) + (y : ℂ) * I))
      volume (-π) π := by
    have hline : Continuous (fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * I) := by fun_prop
    refine ContinuousOn.intervalIntegrable
      ((differentiableOn_simonLogKernel hs).continuousOn.comp hline.continuousOn fun y hy ↦ ?_)
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)] at hy
    have him : (((-M : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
    exact mem_simonStrip_of_abs_im_le_pi hα0 hα2 (by rw [him]; exact abs_le.mpr ⟨hy.1, hy.2⟩)
  rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ simonLogKernel α s ((-M : ℝ) + (y : ℂ) * I) - c₀ / (s : ℂ)) (a := -π) (b := π)
    (C := (4 / s) * exp (-(α * M)) + ((4 / (α * s)) + 2 * ‖c₀‖ / s ^ 2) * exp (-M)) fun y hy ↦ ?_
  · simpa [abs_of_pos (by linarith [pi_pos] : 0 < π - -π), show π - -π = 2 * π by ring] using hle
  · rw [uIoc_of_le (by linarith [pi_pos] : -π ≤ π)] at hy
    set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * I; have hzre : z.re = -M := by simp [z]
    have hαz_re : ((α : ℂ) * z).re = -(α * M) := by simp [z, mul_neg]
    have hz0 : z ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [z] at this; linarith [abs_nonneg (log s)]
    have hzs : z ≠ (log s : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp [z] at this; linarith [neg_le_abs (log s)]
    rw [simonLogKernel_eq_of_ne hα0 hs (mem_simonStrip_of_abs_im_le_pi hα0 hα2 (w := z)
      (by rw [show z.im = y by simp [z]]; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)) hz0 hzs]
    have hD : s / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ :=
      norm_exp_sub_ge_of_le hs0 (by rw [hzre]; linarith)
    have hEα : 1 / 2 ≤ ‖Complex.exp ((α : ℂ) * z) - 1‖ := by
      simpa using norm_exp_sub_ge_of_le zero_lt_one (z := (α : ℂ) * z) (by rw [hαz_re]; exact heαM)
    have hE1 : 1 / 2 ≤ ‖Complex.exp z - 1‖ := by
      simpa using norm_exp_sub_ge_of_le zero_lt_one (z := z) (by rw [hzre]; exact heM2)
    have hDne : Complex.exp z - (s : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hD)
    rw [show (Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) - 1) -
          (α : ℂ)⁻¹ * (Complex.exp z / (Complex.exp z - 1)) - c₀) /
            (Complex.exp z - (s : ℂ)) - c₀ / (s : ℂ) =
        Complex.exp ((α : ℂ) * z) / ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) - 1)) -
          ((α : ℂ)⁻¹ * (Complex.exp z / ((Complex.exp z - (s : ℂ)) * (Complex.exp z - 1))) +
            c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))) by
      field_simp [hDne, Complex.ofReal_ne_zero.mpr hs0.ne']; ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_mul, Complex.norm_exp, hαz_re]
      exact (div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
        (mul_le_mul hD hEα (by positivity) (norm_nonneg _))).trans_eq (by ring)
    · rw [add_mul]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_inv, Complex.norm_real, norm_of_nonneg hα0.le, norm_div, norm_mul,
          Complex.norm_exp, hzre]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (mul_le_mul hD hE1 (by positivity) (norm_nonneg _))) (by positivity)).trans_eq (by ring)
      · rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, hzre,
          show ‖(s : ℂ)‖ = s by rw [Complex.norm_real, norm_of_nonneg hs0.le]]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hD hs0.le)).trans_eq (by ring)

private lemma integrableOn_phiBaseKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (hs : 0 < s) : IntegrableOn (fun t : ℝ ↦ phiBaseKernel α t / (s + t)) (Ioi 0) :=
  by
  have hK := integrableOn_phiBaseKernel hα0 hα2 hα1
  refine (hK.const_mul s⁻¹).mono'
    (hK.1.mul (measurable_const.add measurable_id).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [norm_of_nonneg (div_nonneg (phiBaseKernel_nonneg hα0 hα2 hα1 ht0) (by linarith)),
    div_eq_mul_inv, mul_comm s⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (by linarith))
    (phiBaseKernel_nonneg hα0 hα2 hα1 ht0)

private lemma integral_phi_stieltjes {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hs : 1 < s) : sin (α * π) / π * (∫ t in Ioi (0 : ℝ), phiBaseKernel α t / (s + t)) =
      (α * (s - 1))⁻¹ - s ^ (α - 1) / (s ^ α - 1) := by
  have hs0 : 0 < s := by linarith
  let h : ℝ → ℝ := fun x ↦ exp (α * x) / ((exp x + s) *
    (exp (2 * α * x) - 2 * cos (α * π) * exp (α * x) + 1))
  have himg : exp '' univ = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ exp_pos x, fun ht ↦ ⟨log t, exp_log ht⟩⟩
  have hcov_eq : ∀ x : ℝ, |exp x| • (phiBaseKernel α (exp x) / (s + exp x)) = h x := fun x ↦ by
    have hexp := exp_pos x
    have h1 : exp x ^ (α - 1) = exp (α * x) / exp x := by
      rw [rpow_def_of_pos hexp, log_exp, mul_sub, mul_one, exp_sub, mul_comm x α]
    have h2 : exp x ^ α = exp (α * x) := by rw [rpow_def_of_pos hexp, log_exp, mul_comm]
    have h3 : exp x ^ (2 * α) = exp (2 * α * x) := by rw [rpow_def_of_pos hexp, log_exp, mul_comm]
    dsimp only [phiBaseKernel, h]; rw [smul_eq_mul, abs_of_pos hexp, h1, h2, h3]
    field_simp [hexp.ne']; ring
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
      (fun t : ℝ ↦ phiBaseKernel α t / (s + t))).mp
      (by rw [himg]; exact integrableOn_phiBaseKernel_div_add hα0 hα2 hα1 hs0)
    rw [integrableOn_univ] at hcov; exact hcov.congr (ae_of_all _ hcov_eq)
  have hrect : ∀ M : ℝ, (∫ x : ℝ in (-M)..M, simonLogKernel α s ((x : ℂ) + (-π : ℝ) * I)) -
      (∫ x : ℝ in (-M)..M, simonLogKernel α s ((x : ℂ) + (π : ℝ) * I)) +
      I • (∫ y : ℝ in (-π)..π, simonLogKernel α s ((M : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in (-π)..π, simonLogKernel α s ((-M : ℝ) + (y : ℂ) * I)) = 0 := fun M ↦
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (simonLogKernel α s) ⟨-M, -π⟩ ⟨M, π⟩
      ((differentiableOn_simonLogKernel hs).mono fun _ hw ↦ by
        rw [Complex.mem_reProdIm, uIcc_of_le (by linarith [pi_pos] : -π ≤ π)] at hw
        exact mem_simonStrip_of_abs_im_le_pi hα0 hα2 (abs_le.mpr hw.2))
  have hhoriz : Tendsto (fun M : ℝ ↦
        (∫ x : ℝ in (-M)..M, simonLogKernel α s ((x : ℂ) + (-π : ℝ) * I)) -
        (∫ x : ℝ in (-M)..M, simonLogKernel α s ((x : ℂ) + (π : ℝ) * I)))
      atTop (𝓝 (-2 * I * (sin (α * π) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    refine ((tendsto_const_nhds (x := -2 * I * (sin (α * π) : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hh_int tendsto_neg_atTop_atBot tendsto_id))).congr
      fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, |c| ≤ π →
        IntervalIntegrable (fun x : ℝ ↦ simonLogKernel α s ((x : ℂ) + (c : ℂ) * I)) volume (-M) M :=
      fun c hcpi ↦ ContinuousOn.intervalIntegrable
        ((differentiableOn_simonLogKernel hs).continuousOn.comp
          (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * I).continuousOn fun _ _ ↦
            mem_simonStrip_of_abs_im_le_pi hα0 hα2 (by simpa using hcpi))
    rw [← intervalIntegral.integral_sub (hc_edge (-π) (by simp [abs_of_pos pi_pos]))
      (hc_edge π (by simp [abs_of_pos pi_pos]))]
    simp_rw [simonLogKernel_horiz_diff hα0 hα2 hs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]; rfl
  have heq_c : -2 * I * (sin (α * π) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) -
      2 * (π : ℂ) * I * (simonLogNum α (log s : ℂ) / (s : ℂ)) = 0 := by
    simpa [add_zero] using tendsto_nhds_unique
      ((hhoriz.add (tendsto_simonLogKernel_right_edge hα0 hα2 hs)).sub
        (tendsto_simonLogKernel_left_edge hα0 hα2 hs))
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
  rw [simonLogNum_log hα0 hs] at heq_c
  have hc_cancel : (sin (α * π) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      -(π : ℂ) * (((s ^ α / (s ^ α - 1) - (α * (s - 1))⁻¹ * s : ℝ) : ℂ) / (s : ℂ)) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination -heq_c)
  have hr := congrArg Complex.re hc_cancel
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_neg, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hr
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq)]
  calc sin (α * π) / π * ∫ x : ℝ, h x = (sin (α * π) * ∫ x : ℝ, h x) / π := by ring
    _ = (-π * ((s ^ α / (s ^ α - 1) - (α * (s - 1))⁻¹ * s) / s)) / π := by rw [hr]
    _ = (α * (s - 1))⁻¹ - (s ^ α / s) / (s ^ α - 1) := by field_simp [pi_ne_zero, hs0.ne']; ring
    _ = (α * (s - 1))⁻¹ - s ^ (α - 1) / (s ^ α - 1) := by rw [rpow_sub hs0, rpow_one]

end SimonContour

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ exp (-(a * u))) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ exp (-x)) 0 ha).mpr
    (by simpa [mul_zero] using integrableOn_exp_neg_Ioi 0)

private noncomputable def laplaceDensityMeasure (w : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (w t))).map toNNReal

private lemma representsLaplace_integral_exp_neg_mul {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ t > 0, 0 ≤ w t) (hw_int : IntegrableOn w (Ioi 0)) :
    TauCeti.RepresentsLaplace (laplaceDensityMeasure w)
      (fun x ↦ ∫ t in Ioi (0 : ℝ), exp (-x * t) * w t) := by
  let ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (w t))
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hw_nn t ht)]
    exact ENNReal.ofReal_lt_top⟩
  refine TauCeti.representsLaplace_iff.mpr ⟨⟨by
    rw [laplaceDensityMeasure, Measure.map_apply continuous_real_toNNReal.measurable
      MeasurableSet.univ]; exact measure_lt_top ν _⟩, fun x _ ↦ ?_⟩
  rw [TauCeti.laplaceTransform_apply, laplaceDensityMeasure,
    integral_map continuous_real_toNNReal.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn t ht0), coe_toNNReal t ht0.le, neg_mul, mul_comm]

/-- Simon's spectral representation $E_\alpha(x^\alpha) = \mathrm{e}^x / \alpha -
\varphi_\alpha(x)$ for $0 < \alpha < 2$, $\alpha \ne 1$, and $x > 0$. -/
theorem mittagLefflerOne_rpow_eq_exp_div_sub_phi {α x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (hx : 0 < x) :
    mittagLefflerOne α (x ^ α) = exp x / α - mittagLefflerPhi α x := by
  let f : ℝ → ℝ := fun u ↦ mittagLefflerOne α (u ^ α)
  let g : ℝ → ℝ := fun u ↦ exp u / α - mittagLefflerPhi α u
  let J : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), exp (-u * t) * phiBaseKernel α t
  have hrep := representsLaplace_integral_exp_neg_mul (measurable_phiBaseKernel α)
    (fun t ht ↦ phiBaseKernel_nonneg hα0 hα2 hα1 ht) (integrableOn_phiBaseKernel hα0 hα2 hα1)
  have hμ_fin : IsFiniteMeasure (laplaceDensityMeasure (phiBaseKernel α)) := hrep.isFiniteMeasure
  have hphi_eq : ∀ u : ℝ, mittagLefflerPhi α u = sin (α * π) / π * J u := fun u ↦ by
    rw [mittagLefflerPhi_def]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [phiBaseKernel]; ring
  have hphi_cont : ContinuousOn (mittagLefflerPhi α) (Ioi 0) :=
    (funext hphi_eq) ▸ continuousOn_const.mul
      (hrep.isContinuousCompletelyMonotoneOnIoi.continuousOn.mono Ioi_subset_Ici_self)
  have hphi_lap : ∀ s : ℝ, 1 < s →
      IntegrableOn (fun u : ℝ ↦ exp (-(s * u)) * mittagLefflerPhi α u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * mittagLefflerPhi α u) =
        (α * (s - 1))⁻¹ - s ^ (α - 1) / (s ^ α - 1) := fun s hs ↦ by
    have hs0 : 0 < s := by linarith
    have hc : Continuous (fun p : ℝ≥0 ↦ (s + (p : ℝ))⁻¹) :=
      (continuous_const.add NNReal.continuous_coe).inv₀ fun p ↦
        (add_pos_of_pos_of_nonneg hs0 p.coe_nonneg).ne'
    have hint_st : Integrable (fun p : ℝ≥0 ↦ (s + (p : ℝ))⁻¹)
        (laplaceDensityMeasure (phiBaseKernel α)) :=
      Integrable.of_bound hc.aestronglyMeasurable s⁻¹ (ae_of_all _ fun p ↦ by
        rw [norm_of_nonneg (inv_nonneg.mpr (add_pos_of_pos_of_nonneg hs0 p.coe_nonneg).le)]
        exact inv_anti₀ hs0 (by linarith [p.coe_nonneg]))
    refine ⟨IntegrableOn.congr_fun ((hrep.representsLaplaceOnIoi.integrableOn_exp_neg_mul_mul hs0
      hint_st).const_mul (sin (α * π) / π)) (fun u _ ↦ by rw [hphi_eq u]; ring) measurableSet_Ioi,
      ?_⟩
    have hpull : (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * mittagLefflerPhi α u) =
        sin (α * π) / π * ∫ u in Ioi (0 : ℝ), exp (-(s * u)) * J u := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [hphi_eq u]; ring
    have hst_eq : (∫ p : ℝ≥0, (s + (p : ℝ))⁻¹ ∂laplaceDensityMeasure (phiBaseKernel α)) =
        ∫ t in Ioi (0 : ℝ), phiBaseKernel α t / (s + t) := by
      rw [laplaceDensityMeasure, integral_map continuous_real_toNNReal.aemeasurable
        hc.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
        (measurable_phiBaseKernel α).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [smul_eq_mul, ENNReal.toReal_ofReal (phiBaseKernel_nonneg hα0 hα2 hα1 ht0),
        coe_toNNReal t ht0.le, div_eq_mul_inv]
    rw [hpull, hrep.representsLaplaceOnIoi.integral_exp_neg_mul_mul hs0 hint_st, hst_eq,
      integral_phi_stieltjes hα0 hα2 hα1 hs]
  have hf_int2 : IntegrableOn (fun u : ℝ ↦ exp (-((2 : ℝ) * u)) * f u) (Ioi 0) :=
    (integrableOn_exp_neg_mul_mittagLefflerOne (w := 1) hα0 (by norm_num : (0 : ℝ) < 2)
      (by rw [abs_one]; exact one_lt_rpow (by norm_num) hα0)).congr_fun
      (fun _ _ ↦ by dsimp only [f]; rw [one_mul, neg_mul]) measurableSet_Ioi
  have hexp_int : ∀ s : ℝ, 1 < s → IntegrableOn (fun u : ℝ ↦ exp (-(s * u)) * (exp u / α)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * (exp u / α)) = (α * (s - 1))⁻¹ := fun s hs ↦ by
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hcongr : ∀ u : ℝ, exp (-(s * u)) * (exp u / α) = α⁻¹ * exp (-((s - 1) * u)) := fun u ↦ by
      rw [div_eq_mul_inv, mul_comm (exp u) α⁻¹, ← mul_assoc, mul_comm _ α⁻¹, mul_assoc, ← exp_add]
      congr 2; ring
    have hint_e : (∫ u in Ioi (0 : ℝ), exp (-((s - 1) * u))) = (s - 1)⁻¹ := by
      simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using
        MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦ exp (-y)) 0 hs1
    refine ⟨IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_Ioi hs1).const_mul α⁻¹)
      (fun u _ ↦ (hcongr u).symm) measurableSet_Ioi, ?_⟩
    simp_rw [hcongr, integral_const_mul, hint_e, ← mul_inv]
  have hg_int2 : IntegrableOn (fun u : ℝ ↦ exp (-((2 : ℝ) * u)) * g u) (Ioi 0) :=
    IntegrableOn.congr_fun ((hexp_int 2 (by norm_num)).1.sub (hphi_lap 2 (by norm_num)).1)
      (fun _ _ ↦ by simp only [Pi.sub_apply, g]; ring) measurableSet_Ioi
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne')
  have hg_cont : ContinuousOn g (Ioi 0) := (continuous_exp.continuousOn.div_const α).sub hphi_cont
  refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int2 hg_int2 (fun s hs ↦ ?_) hx
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hf_val : (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * f u) = s ^ (α - 1) / (s ^ α - 1) := by
    simpa only [one_mul, neg_mul, f] using integral_exp_neg_mul_mittagLefflerOne (w := 1) hα0
      hs0 (by rw [abs_one]; exact one_lt_rpow hs1 hα0)
  have hsub : (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * g u) =
      (∫ u in Ioi (0 : ℝ), exp (-(s * u)) * (exp u / α)) -
        ∫ u in Ioi (0 : ℝ), exp (-(s * u)) * mittagLefflerPhi α u := by
    rw [← integral_sub (hexp_int s hs1).1 (hphi_lap s hs1).1]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g]; ring
  rw [hf_val, hsub, (hexp_int s hs1).2, (hphi_lap s hs1).2]; ring

/-- Branch-cut integral representation of $E_\beta(-x^\beta)$ for $0 < \beta < 1$, $x > 0$. -/
theorem mittagLefflerOne_neg_rpow_eq_integral {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) : mittagLefflerOne β (-x ^ β) = sin (β * π) / π * ∫ t in Ioi (0 : ℝ),
      t ^ (β - 1) * exp (-x * t) / (t ^ (2 * β) + 2 * cos (β * π) * t ^ β + 1) := by
  have hxβ : 0 < x ^ β := rpow_pos_of_pos hx β
  rw [Real.mittagLefflerOne_neg_eq_branchCutIntegral hβ0 hβ1 hxβ, mul_comm π β]; congr 1
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ x ^ β * u ^ (β - 1) * exp (-u) /
      (u ^ (2 * β) + 2 * u ^ β * x ^ β * cos (β * π) + (x ^ β) ^ 2)) 0 hx
  simp only [mul_zero, smul_eq_mul] at hchg
  rw [show (∫ u in Ioi (0 : ℝ), x ^ β * u ^ (β - 1) * exp (-u) /
        (u ^ (2 * β) + 2 * u ^ β * x ^ β * cos (β * π) + (x ^ β) ^ 2)) =
      x * ∫ t in Ioi (0 : ℝ), x ^ β * (x * t) ^ (β - 1) * exp (-(x * t)) /
        ((x * t) ^ (2 * β) + 2 * (x * t) ^ β * x ^ β * cos (β * π) + (x ^ β) ^ 2) by
      rw [hchg, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul], ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have h2β : x ^ (2 * β) = (x ^ β) ^ 2 := by
    rw [← rpow_natCast (x ^ β), ← rpow_mul hx.le]; congr 1; ring
  have hx1 : x * x ^ (β - 1) = x ^ β := by
    rw [← Real.rpow_one_add' hx.le (by linarith : 1 + (β - 1) ≠ 0)]; congr 1; ring
  rw [mul_rpow hx.le ht0.le, mul_rpow hx.le ht0.le, mul_rpow hx.le ht0.le, h2β, neg_mul,
    show (x ^ β) ^ 2 * t ^ (2 * β) + 2 * (x ^ β * t ^ β) * x ^ β * cos (β * π) + (x ^ β) ^ 2 =
      (x ^ β) ^ 2 * (t ^ (2 * β) + 2 * cos (β * π) * t ^ β + 1) by ring,
    show x * (x ^ β * (x ^ (β - 1) * t ^ (β - 1)) * exp (-(x * t)) /
        ((x ^ β) ^ 2 * (t ^ (2 * β) + 2 * cos (β * π) * t ^ β + 1))) =
      ((x * x ^ (β - 1)) * x ^ β * (t ^ (β - 1) * exp (-(x * t)))) /
        ((x ^ β) ^ 2 * (t ^ (2 * β) + 2 * cos (β * π) * t ^ β + 1)) by ring,
    hx1, show x ^ β * x ^ β = (x ^ β) ^ 2 by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hxβ.ne')]

/-! ### Complete Monotonicity of $\varphi_\alpha$, $1 / E_\alpha(x^\alpha)$, and $\psi_\alpha$ -/

/-- For $0 < \alpha < 1$, $\varphi_\alpha$ is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_mittagLefflerPhi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (mittagLefflerPhi α) := by
  have hsin := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos] : α * π < π)
  have hcm := (representsLaplace_integral_exp_neg_mul
    (w := fun t ↦ (sin (α * π) / π) * phiBaseKernel α t)
    (measurable_const.mul (measurable_phiBaseKernel α))
    (fun t ht ↦ mul_nonneg (by positivity) (phiBaseKernel_nonneg hα0 (by linarith) hα1.ne ht))
    ((integrableOn_phiBaseKernel hα0 (by linarith) hα1.ne).const_mul
      _)).isContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi
  refine hcm.congr fun x _ ↦ ?_
  rw [mittagLefflerPhi_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [phiBaseKernel]; ring

/-- For $0 < \alpha < 1$, $x \mapsto (E_\alpha(x^\alpha))^{-1}$ is completely monotone on $(0,
\infty)$. -/
theorem isCompletelyMonotoneOnIoi_inv_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ (mittagLefflerOne α (x ^ α))⁻¹) := by
  let e : ℝ → ℝ := fun x ↦ α * exp (-x); let q : ℝ → ℝ := fun x ↦ e x * mittagLefflerPhi α x
  have he_cm : TauCeti.IsCompletelyMonotoneOnIoi e :=
    ((TauCeti.isCompletelyMonotone_exp_neg_mul (x := 1)
      zero_le_one).smul hα0.le).isCompletelyMonotoneOnIoi.congr fun _ _ ↦ by simp [e, smul_eq_mul]
  have hphi_cm := isCompletelyMonotoneOnIoi_mittagLefflerPhi hα0 hα1
  have hq_cm : TauCeti.IsCompletelyMonotoneOnIoi q := he_cm.mul hphi_cm
  have hsum_cm : ∀ N : ℕ, TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ ∑ n ∈ Finset.range N, (q x) ^ n) := fun N ↦ by
    induction N with
    | zero =>
        simpa using (TauCeti.isCompletelyMonotone_const (c := 0) le_rfl).isCompletelyMonotoneOnIoi
    | succ N ih =>
        exact (ih.add (hq_cm.pow N)).congr fun _ _ ↦ by
          rw [Finset.sum_range_succ, Pi.add_apply, Pi.pow_apply]
  refine TauCeti.isCompletelyMonotoneOnIoi_of_tendsto (L := atTop)
    (Filter.Eventually.of_forall fun N ↦ he_cm.mul (hsum_cm N)) fun x hx ↦ ?_
  have hml_eq := mittagLefflerOne_rpow_eq_exp_div_sub_phi hα0 (by linarith) hα1.ne hx
  have hml_pos := Real.mittagLefflerOne_pos hα0 (rpow_pos_of_pos hx α).le
  have hq_nn : 0 ≤ q x := mul_nonneg (by dsimp [e]; positivity) (hphi_cm.nonneg hx)
  have h1_sub_q : 1 - q x = e x * mittagLefflerOne α (x ^ α) := by
    dsimp only [q, e]; rw [hml_eq]
    have hexp_c : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    field_simp [hα0.ne']; linear_combination -hexp_c
  have hq_lt : q x < 1 := by
    have : 0 < 1 - q x := by rw [h1_sub_q]; dsimp only [e]; positivity
    linarith
  have he_ne : e x ≠ 0 := by dsimp only [e]; positivity
  rw [show (mittagLefflerOne α (x ^ α))⁻¹ = e x * (1 - q x)⁻¹ by
    rw [h1_sub_q, mul_inv, ← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]]
  exact ((hasSum_geometric_of_lt_one hq_nn hq_lt).tendsto_sum_nat).const_mul (e x)

/-- For $1 < \alpha < 2$, $\psi_\alpha$ is completely monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_mittagLefflerPsi {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    TauCeti.IsCompletelyMonotoneOnIoi (mittagLefflerPsi α) := by
  have hα0 : 0 < α := by linarith
  have hsin_neg : sin (α * π) < 0 := by
    rw [show α * π = (α - 1) * π + π by ring, sin_add_pi]
    exact neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
  have hc_pos : 0 < -(α * sin (α * π) / π) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 hsin_neg) pi_pos)
  have hw_cm := (representsLaplace_integral_exp_neg_mul
    (w := fun t ↦ (-(α * sin (α * π) / π)) * phiBaseKernel α t)
    (measurable_const.mul (measurable_phiBaseKernel α))
    (fun t ht ↦ mul_nonneg hc_pos.le (phiBaseKernel_nonneg hα0 hα2 hα1.ne' ht))
    ((integrableOn_phiBaseKernel hα0 hα2 hα1.ne').const_mul
      _)).isContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi
  have hexp_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ exp (-x)) := by
    simpa using
      (TauCeti.isCompletelyMonotone_exp_neg_mul (x := 1) zero_le_one).isCompletelyMonotoneOnIoi
  refine ((TauCeti.isCompletelyMonotone_const zero_le_one).isCompletelyMonotoneOnIoi.add
    (hexp_cm.mul hw_cm)).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Pi.mul_apply]; rw [mittagLefflerPsi_def]
  have hp : exp (-x) * (∫ t in Ioi (0 : ℝ), exp (-x * t) *
        ((-(α * sin (α * π) / π)) * phiBaseKernel α t)) =
      -(α * sin (α * π) / π) * ∫ t in Ioi (0 : ℝ),
        t ^ (α - 1) * exp (-x * (1 + t)) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [phiBaseKernel]; rw [show -x * (1 + t) = -x + -x * t by ring, exp_add]; ring
  rw [hp]; ring

/-! ### Log-Concavity and Log-Convexity of $x \mapsto E_\alpha(x^\alpha)$ -/

private lemma convexOn_Ici_of_convexOn_Ioi_of_continuousOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioi 0) f) (hcont : ContinuousOn f (Ici 0)) : ConvexOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsh : ∀ z ∈ Ici (0 : ℝ), Tendsto (fun n : ℕ ↦ f (z + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (f z)) :=
    fun z hz ↦ by
      have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
      exact (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using tendsto_const_nhds.add ht0,
          Filter.Eventually.of_forall fun _ ↦ mem_Ici.mpr (add_nonneg hz (by positivity))⟩)
  refine le_of_tendsto_of_tendsto (hsh _ (convex_Ici 0 hx hy ha hb hab))
    (((hsh x hx).const_smul a).add ((hsh y hy).const_smul b))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [show a • x + b • y + ((n : ℝ) + 1)⁻¹ = a • (x + ((n : ℝ) + 1)⁻¹) + b • (y + ((n : ℝ) + 1)⁻¹)
    by simp only [smul_eq_mul]; linear_combination ((n : ℝ) + 1)⁻¹ * hab.symm]
  exact hf.2 (add_pos_of_nonneg_of_pos (mem_Ici.mp hx) (by positivity))
    (add_pos_of_nonneg_of_pos (mem_Ici.mp hy) (by positivity)) ha hb hab

private lemma continuousOn_Ici_log_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) :
    ContinuousOn (fun x ↦ log (mittagLefflerOne α (x ^ α))) (Ici 0) :=
  ((contDiff_mittagLefflerOne hα0).continuous.comp
    (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)).continuousOn.log fun _ hx ↦
    (Real.mittagLefflerOne_pos hα0 (rpow_nonneg (mem_Ici.mp hx) α)).ne'

/-- For $0 < \alpha < 1$, $x \mapsto \log E_\alpha(x^\alpha)$ is concave on $(0, \infty)$. -/
theorem concaveOn_log_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ (Ioi 0) (fun x ↦ log (mittagLefflerOne α (x ^ α))) :=
  ((isCompletelyMonotoneOnIoi_inv_mittagLefflerOne_rpow hα0 hα1).convexOn_log ⟨1, zero_lt_one,
    inv_ne_zero (Real.mittagLefflerOne_pos hα0 (rpow_nonneg zero_le_one α)).ne'⟩).neg.congr
    fun _ _ ↦ by simp [log_inv]

/-- For $0 < \alpha < 1$, $x \mapsto \log E_\alpha(x^\alpha)$ is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_log_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ (Ici 0) (fun x ↦ log (mittagLefflerOne α (x ^ α))) :=
  (convexOn_Ici_of_convexOn_Ioi_of_continuousOn (concaveOn_log_mittagLefflerOne_rpow hα0 hα1).neg
    (continuousOn_Ici_log_mittagLefflerOne_rpow hα0).neg).neg.congr fun _ _ ↦ by simp

/-- For $1 < \alpha < 2$, $x \mapsto \log E_\alpha(x^\alpha)$ is convex on $(0, \infty)$. -/
theorem convexOn_log_mittagLefflerOne_rpow {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ConvexOn ℝ (Ioi 0) (fun x ↦ log (mittagLefflerOne α (x ^ α))) := by
  have hα0 : 0 < α := by linarith
  have hpsi_eq : ∀ x > 0, mittagLefflerOne α (x ^ α) = exp x / α * mittagLefflerPsi α x :=
    fun x hx ↦ by
      have hphi := mittagLefflerOne_rpow_eq_exp_div_sub_phi hα0 hα2 hα1.ne' hx
      have hrel : mittagLefflerPsi α x = 1 - α * exp (-x) * mittagLefflerPhi α x := by
        rw [mittagLefflerPsi_def, mittagLefflerPhi_def]
        have hp : (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-x * (1 + t)) /
              (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1)) = exp (-x) * ∫ t in Ioi (0 : ℝ),
              t ^ (α - 1) * exp (-x * t) / (t ^ (2 * α) - 2 * cos (α * π) * t ^ α + 1) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [show -x * (1 + t) = -x + -x * t by ring, exp_add]; ring
        rw [hp]; ring
      have hexp_c : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [hphi, hrel]; field_simp [hα0.ne']; linear_combination mittagLefflerPhi α x * α * hexp_c
  have hpsi_pos : ∀ x > 0, 0 < mittagLefflerPsi α x := fun x hx ↦
    (mul_pos_iff_of_pos_left (by positivity : 0 < exp x / α)).mp
      (hpsi_eq x hx ▸ Real.mittagLefflerOne_pos hα0 (rpow_pos_of_pos hx α).le)
  have hlog_psi := (isCompletelyMonotoneOnIoi_mittagLefflerPsi hα1 hα2).convexOn_log
    ⟨1, zero_lt_one, (hpsi_pos 1 zero_lt_one).ne'⟩
  have haff : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x - log α) :=
    (convexOn_id (convex_Ioi 0)).add_const (-log α)
  refine (haff.add hlog_psi).congr fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [Pi.add_apply, hpsi_eq x hx0, log_mul (by positivity) (hpsi_pos x hx0).ne',
    log_div (exp_ne_zero x) hα0.ne', log_exp]

/-- For $1 < \alpha < 2$, $x \mapsto \log E_\alpha(x^\alpha)$ is convex on $[0, \infty)$. -/
theorem convexOn_Ici_log_mittagLefflerOne_rpow {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ConvexOn ℝ (Ici 0) (fun x ↦ log (mittagLefflerOne α (x ^ α))) :=
  convexOn_Ici_of_convexOn_Ioi_of_continuousOn (convexOn_log_mittagLefflerOne_rpow hα1 hα2)
    (continuousOn_Ici_log_mittagLefflerOne_rpow (by linarith))

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  rw [funext cosh_eq, sinh_eq]
  exact (((hasDerivAt_exp x).add
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  rw [funext sinh_eq, cosh_eq]
  exact (((hasDerivAt_exp x).sub
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

/-- Boundary evaluation $E_2(x^2) = \cosh x$ for real-power argument $x^{(2 : \mathbb{R})}$. -/
theorem mittagLefflerOne_two_rpow_two (x : ℝ) : mittagLefflerOne 2 (x ^ (2 : ℝ)) = cosh x := by
  rw [rpow_two, Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_sq]

/-- Global log-convexity of $x \mapsto E_2(x^2) = \cosh x$ on $\mathbb{R}$. -/
theorem convexOn_log_mittagLefflerOne_two_rpow_two :
    ConvexOn ℝ univ (fun x ↦ log (mittagLefflerOne 2 (x ^ (2 : ℝ)))) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ log (cosh y)) (sinh x / cosh x) x :=
    fun x ↦ (hasDerivAt_cosh_real x).log (cosh_pos x).ne'
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ sinh y / cosh y) ((cosh x) ^ 2)⁻¹ x := fun x ↦ by
    refine ((hasDerivAt_sinh_real x).div (hasDerivAt_cosh_real x) (cosh_pos x).ne').congr_deriv ?_
    rw [show cosh x * cosh x - sinh x * sinh x = 1 by linear_combination cosh_sq_sub_sinh_sq x,
      one_div]
  have hd1_eq : deriv (fun y : ℝ ↦ log (cosh y)) = fun y : ℝ ↦ sinh y / cosh y :=
    funext fun x ↦ (hd1 x).deriv
  refine (convexOn_of_deriv2_nonneg convex_univ (fun x _ ↦ (hd1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt)
    (by rw [hd1_eq]; exact fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt)
    fun x _ ↦ ?_).congr fun x _ ↦ by rw [mittagLefflerOne_two_rpow_two]
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1_eq, (hd2 x).deriv]; positivity

/-- Submultiplicativity $E_\alpha((x + y)^\alpha) \le E_\alpha(x^\alpha) E_\alpha(y^\alpha)$ for $0
< \alpha < 1$ and $x, y \ge 0$. -/
theorem mittagLefflerOne_add_rpow_le_mul_of_lt_one {α x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : mittagLefflerOne α ((x + y) ^ α) ≤
      mittagLefflerOne α (x ^ α) * mittagLefflerOne α (y ^ α) := by
  have hpos : ∀ u ≥ (0 : ℝ), 0 < mittagLefflerOne α (u ^ α) := fun _ hu ↦
    Real.mittagLefflerOne_pos hα0 (rpow_nonneg hu α)
  have hexp := exp_le_exp.mpr (concaveOn_Ici_zero_subadditive
    (concaveOn_Ici_log_mittagLefflerOne_rpow hα0 hα1) (by simp [zero_rpow hα0.ne']) hx hy)
  rwa [exp_add, exp_log (hpos (x + y) (add_nonneg hx hy)), exp_log (hpos x hx),
    exp_log (hpos y hy)] at hexp

/-- Supermultiplicativity $E_\alpha(x^\alpha) E_\alpha(y^\alpha) \le E_\alpha((x + y)^\alpha)$ for
$1 < \alpha \le 2$ and $x, y \ge 0$. -/
theorem mul_le_mittagLefflerOne_add_rpow_of_le_two {α x y : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : mittagLefflerOne α (x ^ α) * mittagLefflerOne α (y ^ α) ≤
      mittagLefflerOne α ((x + y) ^ α) := by
  have hα0 : 0 < α := by linarith
  have hf_conv : ConvexOn ℝ (Ici 0) (fun u ↦ log (mittagLefflerOne α (u ^ α))) := by
    rcases hα2.lt_or_eq with hlt | rfl
    · exact convexOn_Ici_log_mittagLefflerOne_rpow hα1 hlt
    · exact convexOn_log_mittagLefflerOne_two_rpow_two.subset (subset_univ _) (convex_Ici 0)
  have hpos : ∀ u ≥ (0 : ℝ), 0 < mittagLefflerOne α (u ^ α) := fun _ hu ↦
    Real.mittagLefflerOne_pos hα0 (rpow_nonneg hu α)
  have hexp := exp_le_exp.mpr (convexOn_Ici_zero_superadditive hf_conv
    (by simp [zero_rpow hα0.ne']) hx hy)
  rwa [exp_add, exp_log (hpos (x + y) (add_nonneg hx hy)), exp_log (hpos x hx),
    exp_log (hpos y hy)] at hexp

end Papers.arxiv_2111_02747
