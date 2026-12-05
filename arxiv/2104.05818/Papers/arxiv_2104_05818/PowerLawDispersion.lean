module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.Dispersion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Power-Law Kernel Dispersion, Fresnel–Euler Integrals, and Kernel Selection

Contour-integral proofs of the improper Fresnel–Euler Gamma integrals and comparison of one-sided
left Caputo vs. symmetric two-sided power-law dispersion relations (`Eq. (37b)`, `Main.tex:415,
418, 422`). General unbounded 1D dispersion and exponential-kernel dispersion (`Eq. (37a)`) are
developed in `Papers.arxiv_2104_05818.Dispersion`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: dispersion}` and
  `\label{sec: FI}` (`Main.tex:251, 415, 418, 422`):
  - Improper Fresnel–Euler Gamma integrals: `tendsto_integral_rpow_mul_exp_neg_I_mul`,
    `tendsto_integral_rpow_mul_exp_I_mul`.
  - One-sided left Caputo fractional operator and `Eq. (37b)`: `leftCaputoTrunc`,
    `leftCaputoTrunc_def`, `leftCaputoImproper`, `leftCaputoImproper_def`,
    `tendsto_leftCaputoTrunc_exp_ik`, `leftCaputoImproper_exp_ik`,
    `powerLaw_leftCaputo_dispersion_eq_37b`, `powerLaw_dispersion_im_neg`,
    `powerLaw_dispersion_re_pos`, `powerLaw_dispersion_local_recovery_at_one`.
  - Symmetric two-sided power-law operator (`\label{eq: constants_pl_kernel}`, `Main.tex:251`):
    `symmPowerLawTrunc`, `symmPowerLawTrunc_def`, `symmPowerLawImproper`,
    `symmPowerLawImproper_def`, `tendsto_symmPowerLawTrunc_exp_ik`,
    `powerLaw_symmTwoSided_dispersion_real_pos`.

## Formalization Notes

- **Erratum 5B** (`\label{eq: dispersion_pl}`, `Main.tex:415` vs. `\label{eq: constants_pl_kernel}`,
  `Main.tex:251`): the complex power-law dispersion relation with nonzero attenuation
  `\sin(\pi + \alpha\pi) = -\sin(\alpha\pi) < 0` arises from the one-sided left Caputo fractional
  operator on `(-∞, x)`, whereas the symmetric two-sided power-law kernel `|x - x'|^{-\alpha} /
  \Gamma(1 - \alpha)` of Section 3 cancels the imaginary part and produces a purely real positive
  dispersion ratio `(E / \rho) \sin^2(\alpha\pi / 2) (k l^*)^{2(\alpha - 1)}`.
-/

public section

namespace Papers.arxiv_2104_05818

open Complex Filter MeasureTheory
open scoped Topology Interval

/-! ### Improper Fresnel–Euler Gamma Integrals and Power-Law Dispersion (`Eq. (37b)`) -/

section PowerLawDispersion

private lemma deriv_exp_ik_spatial_pl (k x : ℝ) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x =
      Complex.I * k * Complex.exp (Complex.I * k * x) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * k) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * k))
  simpa [mul_comm] using (hd.cexp).deriv

private noncomputable def contourGammaIntegrand (α k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((α : ℂ) * Complex.log z + (k : ℂ) * z))

private lemma differentiableOn_contourGammaIntegrand (α k ε R : ℝ) (hε : 0 < ε)
    (hεR : ε ≤ R) :
    DifferentiableOn ℂ (contourGammaIntegrand α k) ([[ε, R]] ×ℂ [[(0 : ℝ), R]]) := by
  intro z hz
  have hre : 0 < z.re := by
    have h1 : z.re ∈ [[ε, R]] := hz.1
    rw [Set.mem_uIcc] at h1
    rcases h1 with ⟨hge, _⟩ | ⟨_, hle⟩ <;> linarith
  exact (((Complex.differentiableAt_log (Or.inl hre)).const_mul (α : ℂ)).add
    (differentiableAt_id.const_mul (k : ℂ))).neg.cexp.differentiableWithinAt

private lemma norm_contourGammaIntegrand (α k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖contourGammaIntegrand α k z‖ = ‖z‖ ^ (-α) * Real.exp (-k * z.re) := by
  rw [contourGammaIntegrand, Complex.norm_exp]
  have hre : (-((α : ℂ) * Complex.log z + (k : ℂ) * z)).re =
      -α * Real.log ‖z‖ + -k * z.re := by
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]; ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]; ring_nf

private lemma contourGammaIntegrand_ofReal_pos (α k x : ℝ) (hx : 0 < x) :
    contourGammaIntegrand α k (x : ℂ) = ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ) := by
  rw [contourGammaIntegrand, ← Complex.ofReal_log hx.le]
  have harg : -((α : ℂ) * (Real.log x : ℂ) + (k : ℂ) * (x : ℂ)) =
      (((-α * Real.log x + -k * x : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Real.exp_add, Real.rpow_def_of_pos hx,
    mul_comm (Real.log x)]

private lemma log_ofReal_mul_I {y : ℝ} (hy : 0 < y) :
    Complex.log ((y : ℂ) * Complex.I) = (Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
  have hexp : Complex.exp ((Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) =
      (y : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have him : ((Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I).im = Real.pi / 2 := by simp
  rw [← hexp, Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
    (by rw [him]; linarith [Real.pi_pos])]

private lemma tendsto_contourGammaIntegrand_left {α k y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε : ℝ ↦ contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (-Complex.I * k * y))) := by
  have hpt : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 ((y : ℂ) * Complex.I)) := by
    have hof : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero, zero_add] using
      hof.add (tendsto_const_nhds (x := (y : ℂ) * Complex.I))
  have hslit : (y : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inr (by simp [hy.ne'])
  have hlog : Tendsto (fun ε : ℝ ↦ Complex.log ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ((Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I)) := by
    rw [← log_ofReal_mul_I hy]
    exact (Complex.differentiableAt_log hslit).continuousAt.tendsto.comp hpt
  have hexp : Tendsto (fun ε : ℝ ↦ contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.exp (-((α : ℂ) * ((Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) +
        (k : ℂ) * ((y : ℂ) * Complex.I))))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hlog).add (tendsto_const_nhds.mul hpt)).neg
  have hlim : Complex.exp (-((α : ℂ) * ((Real.log y : ℂ) + (Real.pi / 2 : ℝ) * Complex.I) +
      (k : ℂ) * ((y : ℂ) * Complex.I))) =
      ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (-Complex.I * k * y) := by
    rw [Real.rpow_def_of_pos hy, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rwa [hlim] at hexp

private lemma tendsto_left_edge_integral {α k R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (hR : 0 < R) :
    Tendsto (fun ε : ℝ ↦ Complex.I * ∫ y in (0 : ℝ)..R,
        contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
        ∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y))) := by
  have hdom : IntegrableOn (fun y : ℝ ↦ y ^ (-α)) (Set.Ioc (0 : ℝ) R) := by
    have hi : IntervalIntegrable (fun y : ℝ ↦ y ^ (-α)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hi
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable
        (fun y : ℝ ↦ contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
        (volume.restrict (Set.Ioc (0 : ℝ) R)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : ContinuousOn
        (fun y : ℝ ↦ contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
        (Set.Ioc (0 : ℝ) R) :=
      (differentiableOn_contourGammaIntegrand α k ε (max ε R) hε
          (le_max_left _ _)).continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy ↦ by
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
            exact Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, le_max_left _ _⟩)
          · simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
              Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
            exact Set.mem_uIcc.mpr (Or.inl ⟨hy.1.le, hy.2.trans (le_max_right _ _)⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ y : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) R)),
      ‖contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I)‖ ≤ y ^ (-α) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun y (hy : y ∈ Set.Ioc (0 : ℝ) R) ↦ ?_
    have hzne : (ε : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun hz ↦ by
      have him := congrArg Complex.im hz; simp [hy.1.ne'] at him
    rw [norm_contourGammaIntegrand α k hzne]
    have hnorm_ge : y ≤ ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ := by
      calc y = |((ε : ℂ) + (y : ℂ) * Complex.I).im| := by simp [abs_of_pos hy.1]
        _ ≤ ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hexp_le : Real.exp (-k * ((ε : ℂ) + (y : ℂ) * Complex.I).re) ≤ 1 := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [Real.exp_le_one_iff]; nlinarith
    calc ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ ^ (-α) *
            Real.exp (-k * ((ε : ℂ) + (y : ℂ) * Complex.I).re)
        ≤ y ^ (-α) * 1 :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos hy.1 hnorm_ge (by linarith)) hexp_le
            (Real.exp_nonneg _) (Real.rpow_nonneg hy.1.le _)
      _ = y ^ (-α) := mul_one _
  have hae : ∀ᵐ y : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) R)),
      Tendsto (fun ε : ℝ ↦ contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
        (𝓝[>] 0)
        (𝓝 (((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
          Complex.exp (-Complex.I * k * y))) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun _ hy ↦ tendsto_contourGammaIntegrand_left hy.1
  have hlim_set := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ y ^ (-α)) hmeas hbound hdom hae
  have hlim_int : Tendsto (fun ε : ℝ ↦ Complex.I * ∫ y in (0 : ℝ)..R,
        contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.I * ∫ y in Set.Ioc (0 : ℝ) R,
        ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
          Complex.exp (-Complex.I * k * y))) := by
    have heq : (fun ε : ℝ ↦ Complex.I * ∫ y in (0 : ℝ)..R,
          contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I)) =
        fun ε : ℝ ↦ Complex.I * ∫ y in Set.Ioc (0 : ℝ) R,
          contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I) := funext fun ε ↦ by
      rw [intervalIntegral.integral_of_le hR.le]
    rw [heq]; exact tendsto_const_nhds.mul hlim_set
  have hI : Complex.I = Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hrhs : Complex.I * (∫ y in Set.Ioc (0 : ℝ) R,
        ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
          Complex.exp (-Complex.I * k * y)) =
      Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
        ∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y) := by
    rw [intervalIntegral.integral_of_le hR.le]
    have hfun : (fun y : ℝ ↦ ((y ^ (-α) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (Real.pi / 2 * α)) * Complex.exp (-Complex.I * k * y)) =
        fun y : ℝ ↦ Complex.exp (-Complex.I * (Real.pi / 2 * α)) *
          (((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y)) := funext fun _ ↦ by ring
    rw [hfun, integral_const_mul, ← mul_assoc]
    congr 1
    rw [show Complex.I * Complex.exp (-Complex.I * (Real.pi / 2 * α)) =
        Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) *
          Complex.exp (-Complex.I * (Real.pi / 2 * α)) by rw [← hI],
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rwa [hrhs] at hlim_int

private lemma norm_top_edge_le {α k ε R : ℝ} (hα0 : 0 < α) (hk : 0 < k)
    (hε : 0 < ε) (hεR : ε ≤ R) (hR1 : 1 ≤ R) :
    ‖∫ x in ε..R, contourGammaIntegrand α k ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
      R ^ (-α) / k := by
  have hbound : ∀ x ∈ Set.Ioc ε R,
      ‖contourGammaIntegrand α k ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
        R ^ (-α) * Real.exp (-k * x) :=
    fun x hx ↦ by
      have hzne : (x : ℂ) + (R : ℂ) * Complex.I ≠ 0 := fun hz ↦ by
        have hre := congrArg Complex.re hz; simp [(hε.trans hx.1).ne'] at hre
      rw [norm_contourGammaIntegrand α k hzne]
      have hnorm_ge : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
        calc R = |((x : ℂ) + (R : ℂ) * Complex.I).im| := by
              simp [abs_of_pos (zero_lt_one.trans_le hR1)]
          _ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR1) hnorm_ge (by linarith))
        (Real.exp_nonneg _)
  have hint_0ε : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-k * x)) volume 0 ε :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 ε
  have hint_εR : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-k * x)) volume ε R :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable ε R
  calc ‖∫ x in ε..R, contourGammaIntegrand α k ((x : ℂ) + (R : ℂ) * Complex.I)‖
      ≤ ∫ x in ε..R, R ^ (-α) * Real.exp (-k * x) :=
        intervalIntegral.norm_integral_le_of_norm_le hεR (Filter.Eventually.of_forall hbound)
          (hint_εR.const_mul _)
    _ = R ^ (-α) * ∫ x in ε..R, Real.exp (-k * x) := intervalIntegral.integral_const_mul _ _
    _ ≤ R ^ (-α) * ∫ x in (0 : ℝ)..R, Real.exp (-k * x) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (zero_le_one.trans hR1) _)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0ε hint_εR
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..ε, Real.exp (-k * x) :=
          intervalIntegral.integral_nonneg hε.le fun _ _ ↦ Real.exp_nonneg _
        linarith
    _ = R ^ (-α) * ((1 - Real.exp (-k * R)) / k) := by
        rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hk.ne'),
          integral_exp, smul_eq_mul, mul_zero, Real.exp_zero]
        congr 1; field_simp [hk.ne']; ring
    _ ≤ R ^ (-α) / k := by
        have hle1 : (1 - Real.exp (-k * R)) / k ≤ 1 / k :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-k * R)]) hk.le
        calc R ^ (-α) * ((1 - Real.exp (-k * R)) / k)
            ≤ R ^ (-α) * (1 / k) :=
              mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (zero_le_one.trans hR1) _)
          _ = R ^ (-α) / k := by ring

private lemma norm_right_edge_le {α k R : ℝ} (hα0 : 0 < α) (hR1 : 1 ≤ R) :
    ‖Complex.I * ∫ y in (0 : ℝ)..R, contourGammaIntegrand α k ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      R ^ (1 - α) * Real.exp (-k * R) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hbound : ∀ y ∈ Set.Ioc (0 : ℝ) R,
      ‖contourGammaIntegrand α k ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        R ^ (-α) * Real.exp (-k * R) := fun y _ ↦ by
    have hzne : (R : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun hz ↦ by
      have hre := congrArg Complex.re hz; simp [hRpos.ne'] at hre
    rw [norm_contourGammaIntegrand α k hzne]
    have hnorm_ge : R ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := by
      calc R = |((R : ℂ) + (y : ℂ) * Complex.I).re| := by simp [abs_of_pos hRpos]
        _ ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hRpos hnorm_ge (by linarith)) (Real.exp_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul]
  calc ‖∫ y in (0 : ℝ)..R, contourGammaIntegrand α k ((R : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (R ^ (-α) * Real.exp (-k * R)) * |R - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by rwa [Set.uIoc_of_le hRpos.le])
    _ = R ^ (1 - α) * Real.exp (-k * R) := by
        rw [sub_zero, abs_of_pos hRpos, show (1 - α : ℝ) = -α + 1 by ring,
          Real.rpow_add hRpos, Real.rpow_one]; ring

/-- Improper Fresnel–Euler Gamma integral (negative phase) for `0 < α < 1` and `k > 0`:
`lim_{R → ∞} ∫_0^R t^{-α} exp(-i k t) dt = Γ(1 - α) k^{α - 1} exp(-i π (1 - α) / 2)`. -/
theorem tendsto_integral_rpow_mul_exp_neg_I_mul {α k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t))
      atTop
      (𝓝 (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))))) := by
  have hreal_int : IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-k * t)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := -α) (p := 1) (b := k) (by linarith) zero_lt_one hk
    simpa only [Real.rpow_one] using h
  have hreal_val : (∫ t in Set.Ioi (0 : ℝ), t ^ (-α) * Real.exp (-k * t)) =
      Real.Gamma (1 - α) * k ^ (α - 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (r := k) (by linarith) hk
    rw [show (1 - α) - 1 = -α by ring] at h
    simp_rw [← neg_mul] at h
    rw [h, one_div, Real.inv_rpow hk.le, ← Real.rpow_neg hk.le,
      show -(1 - α) = α - 1 by ring, mul_comm]
  have hbot_eps : ∀ {R : ℝ}, 0 < R →
      Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, contourGammaIntegrand α k (x : ℂ))
        (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ))) := by
    intro R hR
    have hev : (fun ε : ℝ ↦ ∫ x in ε..R, contourGammaIntegrand α k (x : ℂ)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ x in ε..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le hε.2.le] at hx
      exact contourGammaIntegrand_ofReal_pos α k x (hε.1.trans hx.1)
    rw [tendsto_congr' hev]
    have hi : IntegrableOn (fun x : ℝ ↦ ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ))
        (Set.uIcc 0 R) volume := by
      rw [Set.uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (hreal_int.mono_set Set.Ioc_subset_Ioi_self).ofReal
    have hcont := (intervalIntegral.continuousOn_primitive_interval_left hi) 0 Set.left_mem_uIcc
    exact hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      rw [Set.uIcc_of_le hR.le]
      exact mem_of_superset (Ioo_mem_nhdsGT hR) Set.Ioo_subset_Icc_self))
  have hrect_bound : ∀ {R : ℝ}, 1 ≤ R →
      ‖Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
          (∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y)) -
        ∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ)‖ ≤
        R ^ (-α) / k + R ^ (1 - α) * Real.exp (-k * R) := by
    intro R hR1
    have hR : 0 < R := zero_lt_one.trans_le hR1
    have hlim_diff : Tendsto (fun ε : ℝ ↦
          (Complex.I * ∫ y in (0 : ℝ)..R,
              contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I)) -
            ∫ x in ε..R, contourGammaIntegrand α k (x : ℂ))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
            (∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y)) -
          ∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ))) :=
      (tendsto_left_edge_integral hα0 hα1 hk hR).sub (hbot_eps hR)
    have hev_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ‖(Complex.I * ∫ y in (0 : ℝ)..R,
            contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ x in ε..R, contourGammaIntegrand α k (x : ℂ)‖ ≤
          R ^ (-α) / k + R ^ (1 - α) * Real.exp (-k * R) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (contourGammaIntegrand α k) (ε : ℂ) ((R : ℂ) + (R : ℂ) * Complex.I)
        (by simpa using differentiableOn_contourGammaIntegrand α k ε R hε.1 hε.2.le)
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, mul_zero,
        sub_zero, zero_add, add_zero, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_one, Complex.add_im, Complex.mul_im, smul_eq_mul] at hcauchy
      have hdiff_eq : (Complex.I * ∫ y in (0 : ℝ)..R,
              contourGammaIntegrand α k ((ε : ℂ) + (y : ℂ) * Complex.I)) -
            ∫ x in ε..R, contourGammaIntegrand α k (x : ℂ) =
          -(∫ x in ε..R, contourGammaIntegrand α k ((x : ℂ) + (R : ℂ) * Complex.I)) +
            Complex.I * ∫ y in (0 : ℝ)..R,
              contourGammaIntegrand α k ((R : ℂ) + (y : ℂ) * Complex.I) := by
        linear_combination -hcauchy
      rw [hdiff_eq]
      exact (norm_add_le _ _).trans (by
        rw [norm_neg]
        exact add_le_add (norm_top_edge_le hα0 hk hε.1 hε.2.le hR1) (norm_right_edge_le hα0 hR1))
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim_diff) hev_le
  have hbound_zero : Tendsto (fun R : ℝ ↦ R ^ (-α) / k + R ^ (1 - α) * Real.exp (-k * R))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ R ^ (-α) / k) atTop (𝓝 0) := by
      simpa only [zero_div] using (tendsto_rpow_neg_atTop hα0).div_const k
    have h2 : Tendsto (fun R : ℝ ↦ R ^ (1 - α) * Real.exp (-k * R)) atTop (𝓝 0) := by
      refine (isLittleO_rpow_exp_pos_mul_atTop (1 - α) hk).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    simpa only [add_zero] using h1.add h2
  have hdiff_zero : Tendsto (fun R : ℝ ↦
        Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
            (∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y)) -
          ∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (?_ : ∀ᶠ R : ℝ in atTop, _ ≤ _) hbound_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    exact hrect_bound hR1
  have hbot_lim : Tendsto
      (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ))
      atTop (𝓝 (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ))) := by
    have hreal_lim : Tendsto
        (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, x ^ (-α) * Real.exp (-k * x))
        atTop (𝓝 (Real.Gamma (1 - α) * k ^ (α - 1))) := by
      rw [← hreal_val]; exact intervalIntegral_tendsto_integral_Ioi 0 hreal_int tendsto_id
    have heq : (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, ((x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ)) =
        fun R : ℝ ↦ ((∫ x in (0 : ℝ)..R, x ^ (-α) * Real.exp (-k * x) : ℝ) : ℂ) :=
      funext fun R ↦ intervalIntegral.integral_ofReal
    rw [heq]; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
  have hprod_lim : Tendsto (fun R : ℝ ↦
        Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
          ∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y))
      atTop (𝓝 (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ))) := by
    have hsum := hdiff_zero.add hbot_lim
    simp only [sub_add_cancel, zero_add] at hsum
    exact hsum
  have hfinal := hprod_lim.const_mul (Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))))
  have heq_left : (fun R : ℝ ↦ Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) *
        (Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) *
          ∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y))) =
      fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, ((y ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * y) :=
    funext fun R ↦ by rw [← mul_assoc, ← Complex.exp_add]; simp
  rw [heq_left] at hfinal
  rwa [mul_comm (Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))))] at hfinal

/-- Improper Fresnel–Euler Gamma integral (positive phase) for `0 < α < 1` and `k > 0`:
`lim_{R → ∞} ∫_0^R t^{-α} exp(i k t) dt = Γ(1 - α) k^{α - 1} exp(i π (1 - α) / 2)`. -/
theorem tendsto_integral_rpow_mul_exp_I_mul {α k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * k * t))
      atTop
      (𝓝 (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))))) := by
  have hneg : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t))
      atTop
      (𝓝 (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (1 - α) : ℝ) : ℂ)))) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_one] using tendsto_integral_rpow_mul_exp_neg_I_mul hα0 hα1 hk
  have hstar : Tendsto (fun R : ℝ ↦ star (∫ t in (0 : ℝ)..R,
        ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t)))
      atTop
      (𝓝 (star (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (1 - α) : ℝ) : ℂ))))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp hneg
  have hfun : (fun R : ℝ ↦ star (∫ t in (0 : ℝ)..R,
        ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t))) =
      fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * k * t) :=
    funext fun R ↦ by
      rw [Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
      ring
  have hrhs : star (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (1 - α) : ℝ) : ℂ))) =
      ((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, map_neg, Complex.conj_I]
    push_cast; ring
  rwa [hfun, hrhs] at hstar

private lemma iterated_planeWave_operator {L : (ℝ → ℂ) → ℝ → ℂ} {k : ℝ} {μ : ℂ}
    (hlin : ∀ (c : ℂ) (x : ℝ),
      L (fun s : ℝ ↦ c * Complex.exp (Complex.I * k * s)) x =
        c * L (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x)
    (heig : ∀ x : ℝ, L (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x =
      μ * Complex.exp (Complex.I * k * x))
    (u₀ ω : ℂ) (x t : ℝ) :
    L (L (fun s : ℝ ↦ planeWave u₀ k ω s t)) x = μ ^ 2 * planeWave u₀ k ω x t := by
  have hfun : (fun s : ℝ ↦ planeWave u₀ k ω s t) =
      fun s : ℝ ↦ (u₀ * Complex.exp (-Complex.I * ω * t)) *
        Complex.exp (Complex.I * k * s) := funext fun s ↦ by
    rw [planeWave_apply, mul_assoc u₀, ← Complex.exp_add]; congr 2; ring
  have h1 : L (fun s : ℝ ↦ planeWave u₀ k ω s t) =
      fun y : ℝ ↦ (u₀ * Complex.exp (-Complex.I * ω * t) * μ) *
        Complex.exp (Complex.I * k * y) := funext fun y ↦ by
    rw [hfun, hlin, heig]; ring
  rw [h1, hlin, heig, congrFun hfun x]; ring

/-- Truncated left-sided Caputo fractional derivative of order `α ∈ (0, 1)` on `(x - R, x)`. -/
noncomputable def leftCaputoTrunc (α R : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.Gamma (1 - α))⁻¹ : ℂ) *
    ∫ s' in (x - R)..x, (((x - s') ^ (-α) : ℝ) : ℂ) * deriv u s'
theorem leftCaputoTrunc_def (α R : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    leftCaputoTrunc α R u x = ((Real.Gamma (1 - α))⁻¹ : ℂ) *
      ∫ s' in (x - R)..x, (((x - s') ^ (-α) : ℝ) : ℂ) * deriv u s' := by rfl

/-- Improper left-sided Caputo fractional derivative `{}^C D_{-∞, x}^α u(x)` as `R → ∞`. -/
noncomputable def leftCaputoImproper (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder atTop (fun R : ℝ ↦ leftCaputoTrunc α R u x)
theorem leftCaputoImproper_def (α : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    leftCaputoImproper α u x = limUnder atTop (fun R : ℝ ↦ leftCaputoTrunc α R u x) := by rfl

/-- Limit of `leftCaputoTrunc α R (s ↦ exp(i k s)) x` as `R → ∞` for `0 < α < 1`, `k > 0`. -/
theorem tendsto_leftCaputoTrunc_exp_ik {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (x : ℝ) :
    Tendsto (fun R : ℝ ↦ leftCaputoTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x)
      atTop
      (𝓝 (((k ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (Complex.I * k * x))) := by
  have hrew : (fun R : ℝ ↦ leftCaputoTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x) =
      fun R : ℝ ↦ ((Real.Gamma (1 - α))⁻¹ : ℂ) *
          (Complex.I * k * Complex.exp (Complex.I * k * x)) *
        ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t) :=
    funext fun R ↦ by
      rw [leftCaputoTrunc_def]
      have hderiv : ∀ s : ℝ, deriv (fun r : ℝ ↦ Complex.exp (Complex.I * k * r)) s =
          Complex.I * k * Complex.exp (Complex.I * k * s) := deriv_exp_ik_spatial_pl k
      simp only [hderiv]
      have hsub : (∫ s' in (x - R)..x, (((x - s') ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
          ∫ s' in (x - R)..x, (((x - s') ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((x - (x - s') : ℝ) : ℂ))) :=
        intervalIntegral.integral_congr fun s' _ ↦ by rw [sub_sub_cancel]
      rw [hsub, intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) *
          (Complex.I * k * Complex.exp (Complex.I * k * ((x - t : ℝ) : ℂ)))) x,
        sub_self, sub_sub_cancel]
      have hfun : (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((x - t : ℝ) : ℂ)))) =
          fun t : ℝ ↦ (Complex.I * k * Complex.exp (Complex.I * k * x)) *
            (((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t)) := funext fun t ↦ by
        have hexp : Complex.exp (Complex.I * (k : ℂ) * ((x - t : ℝ) : ℂ)) =
            Complex.exp (Complex.I * k * x) * Complex.exp (-Complex.I * k * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hfun, intervalIntegral.integral_const_mul]; ring
  rw [hrew]
  have hlim := (tendsto_integral_rpow_mul_exp_neg_I_mul hα0 hα1 hk).const_mul
    (((Real.Gamma (1 - α))⁻¹ : ℂ) * (Complex.I * k * Complex.exp (Complex.I * k * x)))
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkpow : (k : ℂ) * ((k ^ (α - 1) : ℝ) : ℂ) = ((k ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_one_add' hk.le (by linarith : 1 + (α - 1) ≠ 0),
      show 1 + (α - 1) = α by ring]
  have hI : Complex.I = Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hphase : Complex.I * Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) =
      Complex.exp (Complex.I * (Real.pi / 2 * α)) := by
    rw [show Complex.I * Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) =
        Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) *
          Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) by rw [← hI],
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hval : ((Real.Gamma (1 - α))⁻¹ : ℂ) * (Complex.I * k * Complex.exp (Complex.I * k * x)) *
      (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α)))) =
      ((k ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (Complex.I * k * x) := by
    calc ((Real.Gamma (1 - α))⁻¹ : ℂ) * (Complex.I * k * Complex.exp (Complex.I * k * x)) *
            (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))))
        = (((Real.Gamma (1 - α))⁻¹ * Real.Gamma (1 - α) : ℝ) : ℂ) *
            ((k : ℂ) * ((k ^ (α - 1) : ℝ) : ℂ)) *
            (Complex.I * Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α)))) *
            Complex.exp (Complex.I * k * x) := by push_cast; ring
      _ = ((k ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 * α)) *
            Complex.exp (Complex.I * k * x) := by
          rw [inv_mul_cancel₀ hG, Complex.ofReal_one, one_mul, hkpow, hphase]
  rwa [hval] at hlim

/-- Exact evaluation of the improper left-sided Caputo fractional derivative
`{}^C D_{-∞, x}^α (exp(i k ·))(x) = k^α exp(i π α / 2) exp(i k x)` (`Main.tex:418`). -/
theorem leftCaputoImproper_exp_ik {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) (x : ℝ) :
    leftCaputoImproper α (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x =
      ((k ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (Complex.I * k * x) :=
  (tendsto_leftCaputoTrunc_exp_ik hα0 hα1 hk x).limUnder_eq

private lemma leftCaputoTrunc_const_mul (α R : ℝ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    leftCaputoTrunc α R (fun s : ℝ ↦ c * u s) x = c * leftCaputoTrunc α R u x := by
  rw [leftCaputoTrunc_def, leftCaputoTrunc_def,
    show deriv (fun s : ℝ ↦ c * u s) = fun s : ℝ ↦ c * deriv u s from
      funext fun _ ↦ deriv_const_mul_field _]
  have hfun : (fun s' : ℝ ↦ (((x - s') ^ (-α) : ℝ) : ℂ) * (c * deriv u s')) =
      fun s' : ℝ ↦ c * ((((x - s') ^ (-α) : ℝ) : ℂ) * deriv u s') := funext fun _ ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul]; ring

private lemma leftCaputoImproper_const_mul_exp_ik {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (c : ℂ) (x : ℝ) :
    leftCaputoImproper α (fun s : ℝ ↦ c * Complex.exp (Complex.I * k * s)) x =
      c * leftCaputoImproper α (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x := by
  rw [leftCaputoImproper_def, leftCaputoImproper_def,
    show (fun R : ℝ ↦
        leftCaputoTrunc α R (fun s : ℝ ↦ c * Complex.exp (Complex.I * k * s)) x) =
      fun R : ℝ ↦ c * leftCaputoTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x from
      funext fun R ↦ leftCaputoTrunc_const_mul α R c _ x]
  have hlim := tendsto_leftCaputoTrunc_exp_ik hα0 hα1 hk x
  rw [hlim.limUnder_eq]
  exact (hlim.const_mul c).limUnder_eq

/-- Left Caputo fractional dispersion relation (`Eq. (37b)`, `Main.tex:415` & `418`, Erratum 5B):
substituting the plane wave `u(x, t) = u₀ exp(i (k x - ω t))` (`u₀ ≠ 0`, `k > 0`) into the 1D
elastodynamic PDE with the one-sided left Caputo fractional operator
`E (l^*)^{2(α - 1)} ({}^C D_{-∞, x}^α)^2 u = ρ ∂_t^2 u` yields verbatim `Eq. (37b)`:
`(ω / k)^2 = (E / ρ) [cos(π + α π) + i sin(π + α π)] (k l^*)^{2(α - 1)}`. -/
theorem powerLaw_leftCaputo_dispersion_eq_37b {α k lStar E ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) (hl : 0 < lStar) (hρ : ρ ≠ 0)
    {u₀ : ℂ} (hu₀ : u₀ ≠ 0) (ω : ℂ) :
    (∀ x t : ℝ,
      (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
        leftCaputoImproper α (leftCaputoImproper α (fun s ↦ planeWave u₀ k ω s t)) x =
      (ρ : ℂ) * deriv (deriv (planeWave u₀ k ω x)) t) ↔
    (ω / (k : ℂ)) ^ 2 = ((E / ρ : ℝ) : ℂ) *
      ((Real.cos (Real.pi + α * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + α * Real.pi)) *
      (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set μ : ℂ := ((k ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 2 * α))
  have hμ2 : μ ^ 2 = -(k : ℂ) ^ 2 *
      ((Real.cos (Real.pi + α * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + α * Real.pi)) *
      ((k ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    have hkpow : ((k ^ α : ℝ) : ℂ) * ((k ^ α : ℝ) : ℂ) =
        (k : ℂ) ^ 2 * ((k ^ (2 * (α - 1)) : ℝ) : ℂ) := by
      have hk2 : (k : ℂ) ^ 2 = ((k ^ (2 : ℝ) : ℝ) : ℂ) := by norm_cast
      rw [hk2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hk, ← Real.rpow_add hk]
      congr 2; ring
    have heuler : Complex.exp (Complex.I * (Real.pi / 2 * α)) *
        Complex.exp (Complex.I * (Real.pi / 2 * α)) =
        -((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) := by
      rw [← Complex.exp_add, show Complex.I * (Real.pi / 2 * α) + Complex.I * (Real.pi / 2 * α) =
          ((α * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        add_comm Real.pi (α * Real.pi), Real.cos_add_pi, Real.sin_add_pi]
      push_cast; ring
    calc μ ^ 2 = (((k ^ α : ℝ) : ℂ) * ((k ^ α : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (Real.pi / 2 * α)) *
            Complex.exp (Complex.I * (Real.pi / 2 * α))) := by dsimp [μ]; ring
      _ = -(k : ℂ) ^ 2 *
            ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
              Complex.I * Real.sin (Real.pi + α * Real.pi)) *
            ((k ^ (2 * (α - 1)) : ℝ) : ℂ) := by rw [hkpow, heuler]; ring
  have hop : ∀ x t : ℝ,
      leftCaputoImproper α (leftCaputoImproper α (fun s ↦ planeWave u₀ k ω s t)) x =
      μ ^ 2 * planeWave u₀ k ω x t := fun x t ↦
    iterated_planeWave_operator
      (leftCaputoImproper_const_mul_exp_ik hα0 hα1 hk)
      (leftCaputoImproper_exp_ik hα0 hα1 hk) u₀ ω x t
  have hmul_pow : ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) * ((k ^ (2 * (α - 1)) : ℝ) : ℂ) =
      (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm, Real.mul_rpow hk.le hl.le]
  constructor
  · intro hPDE
    have h0 := hPDE 0 0
    rw [hop 0 0, hμ2, deriv_deriv_planeWave_time] at h0
    have hw : planeWave u₀ k ω 0 0 ≠ 0 := by simp [planeWave_apply, hu₀]
    have hcancel : (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
          (-(k : ℂ) ^ 2 *
            ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
              Complex.I * Real.sin (Real.pi + α * Real.pi)) *
            ((k ^ (2 * (α - 1)) : ℝ) : ℂ)) =
        (ρ : ℂ) * (-ω ^ 2) :=
      mul_right_cancel₀ hw (by linear_combination h0)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hkC)]
    have hdiv : ((E : ℂ) * ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
          (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2) / (ρ : ℂ) = ω ^ 2 := by
      rw [div_eq_iff hρC, ← hmul_pow]; linear_combination -hcancel
    rw [← hdiv]; push_cast; ring
  · intro hdisp x t
    rw [hop x t, hμ2, deriv_deriv_planeWave_time]
    have hω2 : ω ^ 2 = ((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2 := by
      have h1 := congrArg (· * (k : ℂ) ^ 2) hdisp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hkC)] at h1
      exact h1
    rw [hω2, ← hmul_pow]; push_cast; field_simp [hρC]

/-- Nonzero imaginary attenuation in `Eq. (37b)` (`Main.tex:415`, `422`): for `α ∈ (0, 1)` and
`E, ρ, k, l^* > 0`, `Im((ω / k)^2) = -(E / ρ) sin(α π) (k l^*)^{2(α - 1)} < 0`. -/
theorem powerLaw_dispersion_im_neg {α k lStar E ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hE : 0 < E) (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < lStar) :
    (((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ)).im =
      -(E / ρ) * Real.sin (α * Real.pi) * (k * lStar) ^ (2 * (α - 1)) ∧
    (((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ)).im < 0 := by
  have him : (((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ)).im =
      -(E / ρ) * Real.sin (α * Real.pi) * (k * lStar) ^ (2 * (α - 1)) := by
    rw [add_comm Real.pi (α * Real.pi), Real.sin_add_pi]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero,
      one_mul]; ring
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hα1)
  have hpow : 0 < (k * lStar) ^ (2 * (α - 1)) := Real.rpow_pos_of_pos (mul_pos hk hl) _
  have hneg : -(E / ρ) * Real.sin (α * Real.pi) * (k * lStar) ^ (2 * (α - 1)) < 0 := by
    have hpos := mul_pos (mul_pos (div_pos hE hρ) hsin) hpow; linarith
  exact ⟨him, him ▸ hneg⟩

/-- Positive real propagating part in `Eq. (37b)` for `α ∈ (1 / 2, 1)` (`Main.tex:415`, `422`). -/
theorem powerLaw_dispersion_re_pos {α k lStar E ρ : ℝ}
    (hαhalf : 1 / 2 < α) (hα1 : α < 1) (hE : 0 < E) (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < lStar) :
    0 < (((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ)).re := by
  have hre : (((E / ρ : ℝ) : ℂ) *
        ((Real.cos (Real.pi + α * Real.pi) : ℂ) +
          Complex.I * Real.sin (Real.pi + α * Real.pi)) *
        (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ)).re =
      -(E / ρ) * Real.cos (α * Real.pi) * (k * lStar) ^ (2 * (α - 1)) := by
    rw [add_comm Real.pi (α * Real.pi), Real.cos_add_pi]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero,
      one_mul]; ring
  have hcos : Real.cos (α * Real.pi) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpow : 0 < (k * lStar) ^ (2 * (α - 1)) := Real.rpow_pos_of_pos (mul_pos hk hl) _
  rw [hre]
  have hpos := mul_pos (mul_pos (div_pos hE hρ) (neg_pos.mpr hcos)) hpow
  linarith

/-- Classical local recovery of `Eq. (37b)` at `α = 1`: `(ω / k)^2 = E / ρ` (`Main.tex:415`). -/
theorem powerLaw_dispersion_local_recovery_at_one (E ρ k lStar : ℝ) :
    ((E / ρ : ℝ) : ℂ) *
      ((Real.cos (Real.pi + 1 * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + 1 * Real.pi)) *
      (((k * lStar) ^ (2 * (1 - 1 : ℝ)) : ℝ) : ℂ) =
    ((E / ρ : ℝ) : ℂ) := by
  rw [show Real.pi + 1 * Real.pi = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]; simp

/-- Symmetric two-sided truncated nonlocal derivative for the power-law kernel
`K(x, s') = |x - s'|^{-α} / Γ(1 - α)` of Section 3 (`Main.tex:251`). -/
noncomputable def symmPowerLawTrunc (α R : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((2 * Real.Gamma (1 - α))⁻¹ : ℂ) *
    ((∫ s' in (x - R)..x, ((|x - s'| ^ (-α) : ℝ) : ℂ) * deriv u s') +
      ∫ s' in x..(x + R), ((|x - s'| ^ (-α) : ℝ) : ℂ) * deriv u s')
theorem symmPowerLawTrunc_def (α R : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    symmPowerLawTrunc α R u x = ((2 * Real.Gamma (1 - α))⁻¹ : ℂ) *
      ((∫ s' in (x - R)..x, ((|x - s'| ^ (-α) : ℝ) : ℂ) * deriv u s') +
        ∫ s' in x..(x + R), ((|x - s'| ^ (-α) : ℝ) : ℂ) * deriv u s') := by rfl

/-- Symmetric two-sided improper nonlocal derivative for the power-law kernel as `R → ∞`. -/
noncomputable def symmPowerLawImproper (α : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder atTop (fun R : ℝ ↦ symmPowerLawTrunc α R u x)
theorem symmPowerLawImproper_def (α : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    symmPowerLawImproper α u x = limUnder atTop (fun R : ℝ ↦ symmPowerLawTrunc α R u x) := by rfl

/-- Limit of `symmPowerLawTrunc α R (s ↦ exp(i k s)) x` as `R → ∞` for `0 < α < 1`, `k > 0`:
left and right Fresnel–Euler phases combine into `cos(π (1 - α) / 2) = sin(α π / 2) ∈ ℝ`. -/
theorem tendsto_symmPowerLawTrunc_exp_ik {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (x : ℝ) :
    Tendsto (fun R : ℝ ↦ symmPowerLawTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x)
      atTop
      (𝓝 (Complex.I * ((k ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * k * x))) := by
  have hev : (fun R : ℝ ↦
        symmPowerLawTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x) =ᶠ[atTop]
      fun R : ℝ ↦ ((2 * Real.Gamma (1 - α))⁻¹ : ℂ) *
        (Complex.I * k * Complex.exp (Complex.I * k * x)) *
        ((∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t)) +
          ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * k * t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hderiv : ∀ s : ℝ, deriv (fun r : ℝ ↦ Complex.exp (Complex.I * k * r)) s =
        Complex.I * k * Complex.exp (Complex.I * k * s) := deriv_exp_ik_spatial_pl k
    rw [symmPowerLawTrunc_def]
    simp only [hderiv]
    have hL : (∫ s' in (x - R)..x, ((|x - s'| ^ (-α) : ℝ) : ℂ) *
          (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
        (Complex.I * k * Complex.exp (Complex.I * k * x)) *
          ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t) := by
      have hsub : (∫ s' in (x - R)..x, ((|x - s'| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
          ∫ s' in (x - R)..x, ((|x - s'| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((x - (x - s') : ℝ) : ℂ))) :=
        intervalIntegral.integral_congr fun s' _ ↦ by rw [sub_sub_cancel]
      rw [hsub, intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ ((|t| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((x - t : ℝ) : ℂ)))) x,
        sub_self, sub_sub_cancel]
      have hcongr : (∫ t in (0 : ℝ)..R, ((|t| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((x - t : ℝ) : ℂ)))) =
          ∫ t in (0 : ℝ)..R, (Complex.I * k * Complex.exp (Complex.I * k * x)) *
            (((t ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * k * t)) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hR] at ht; rw [abs_of_pos ht.1]
        have hexp : Complex.exp (Complex.I * (k : ℂ) * ((x - t : ℝ) : ℂ)) =
            Complex.exp (Complex.I * k * x) * Complex.exp (-Complex.I * k * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hR_int : (∫ s' in x..(x + R), ((|x - s'| ^ (-α) : ℝ) : ℂ) *
          (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
        (Complex.I * k * Complex.exp (Complex.I * k * x)) *
          ∫ t in (0 : ℝ)..R, ((t ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * k * t) := by
      have habs : (fun s' : ℝ ↦ ((|x - s'| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
          fun s' : ℝ ↦ ((|s' - x| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * s')) :=
        funext fun s' ↦ by rw [abs_sub_comm]
      have hsub : (∫ s' in x..(x + R), ((|s' - x| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * s'))) =
          ∫ s' in x..(x + R), ((|s' - x| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * (((s' - x) + x : ℝ) : ℂ))) :=
        intervalIntegral.integral_congr fun s' _ ↦ by rw [sub_add_cancel]
      rw [habs, hsub, intervalIntegral.integral_comp_sub_right
          (fun t : ℝ ↦ ((|t| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((t + x : ℝ) : ℂ)))) x,
        sub_self, add_sub_cancel_left]
      have hcongr : (∫ t in (0 : ℝ)..R, ((|t| ^ (-α) : ℝ) : ℂ) *
            (Complex.I * k * Complex.exp (Complex.I * k * ((t + x : ℝ) : ℂ)))) =
          ∫ t in (0 : ℝ)..R, (Complex.I * k * Complex.exp (Complex.I * k * x)) *
            (((t ^ (-α) : ℝ) : ℂ) * Complex.exp (Complex.I * k * t)) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hR] at ht; rw [abs_of_pos ht.1]
        have hexp : Complex.exp (Complex.I * (k : ℂ) * ((t + x : ℝ) : ℂ)) =
            Complex.exp (Complex.I * k * x) * Complex.exp (Complex.I * k * t) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [hL, hR_int]; ring
  rw [tendsto_congr' hev]
  have hsum := ((tendsto_integral_rpow_mul_exp_neg_I_mul hα0 hα1 hk).add
    (tendsto_integral_rpow_mul_exp_I_mul hα0 hα1 hk)).const_mul
    (((2 * Real.Gamma (1 - α))⁻¹ : ℂ) * (Complex.I * k * Complex.exp (Complex.I * k * x)))
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcos : Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) +
      Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) =
      2 * ((Real.sin (α * Real.pi / 2) : ℝ) : ℂ) := by
    have h1 : -Complex.I * (Real.pi / 2 * (1 - α)) =
        ((-(Real.pi / 2 * (1 - α)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (Real.pi / 2 * (1 - α)) =
        ((Real.pi / 2 * (1 - α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hsin : Real.cos (Real.pi / 2 * (1 - α)) = Real.sin (α * Real.pi / 2) := by
      rw [show Real.pi / 2 * (1 - α) = Real.pi / 2 - α * Real.pi / 2 by ring,
        Real.cos_pi_div_two_sub]
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hsin]
    push_cast; ring
  have hkpow : (k : ℂ) * ((k ^ (α - 1) : ℝ) : ℂ) = ((k ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_one_add' hk.le (by linarith : 1 + (α - 1) ≠ 0),
      show 1 + (α - 1) = α by ring]
  have hval : ((2 * Real.Gamma (1 - α))⁻¹ : ℂ) *
        (Complex.I * k * Complex.exp (Complex.I * k * x)) *
      ((((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α)))) +
        ((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi / 2 * (1 - α)))) =
      Complex.I * ((k ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * k * x) := by
    calc ((2 * Real.Gamma (1 - α))⁻¹ : ℂ) * (Complex.I * k * Complex.exp (Complex.I * k * x)) *
            ((((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α)))) +
              ((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))))
        = (((2 * Real.Gamma (1 - α))⁻¹ * (2 * Real.Gamma (1 - α)) : ℝ) : ℂ) *
            Complex.I * ((k : ℂ) * ((k ^ (α - 1) : ℝ) : ℂ)) *
            ((Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * k * x) := by
          rw [show (((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α)))) +
              ((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi / 2 * (1 - α))) =
              ((Real.Gamma (1 - α) * k ^ (α - 1) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (Real.pi / 2 * (1 - α))) +
                  Complex.exp (Complex.I * (Real.pi / 2 * (1 - α)))) by ring, hcos]
          push_cast; ring
      _ = Complex.I * ((k ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * k * x) := by
          rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hG), Complex.ofReal_one, one_mul, hkpow]
          push_cast; ring
  rwa [hval] at hsum

private lemma symmPowerLawTrunc_const_mul (α R : ℝ) (c : ℂ) (u : ℝ → ℂ) (x : ℝ) :
    symmPowerLawTrunc α R (fun s : ℝ ↦ c * u s) x = c * symmPowerLawTrunc α R u x := by
  rw [symmPowerLawTrunc_def, symmPowerLawTrunc_def,
    show deriv (fun s : ℝ ↦ c * u s) = fun s : ℝ ↦ c * deriv u s from
      funext fun _ ↦ deriv_const_mul_field _]
  have hfun : (fun s' : ℝ ↦ ((|x - s'| ^ (-α) : ℝ) : ℂ) * (c * deriv u s')) =
      fun s' : ℝ ↦ c * (((|x - s'| ^ (-α) : ℝ) : ℂ) * deriv u s') := funext fun _ ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

private lemma symmPowerLawImproper_const_mul_exp_ik {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (c : ℂ) (x : ℝ) :
    symmPowerLawImproper α (fun s : ℝ ↦ c * Complex.exp (Complex.I * k * s)) x =
      c * symmPowerLawImproper α (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x := by
  rw [symmPowerLawImproper_def, symmPowerLawImproper_def,
    show (fun R : ℝ ↦
        symmPowerLawTrunc α R (fun s : ℝ ↦ c * Complex.exp (Complex.I * k * s)) x) =
      fun R : ℝ ↦ c * symmPowerLawTrunc α R (fun s : ℝ ↦ Complex.exp (Complex.I * k * s)) x from
      funext fun R ↦ symmPowerLawTrunc_const_mul α R c _ x]
  have hlim := tendsto_symmPowerLawTrunc_exp_ik hα0 hα1 hk x
  rw [hlim.limUnder_eq]
  exact (hlim.const_mul c).limUnder_eq

/-- Symmetric two-sided power-law kernel comparison (`Main.tex:251`, `Erratum 5B`): for the
symmetric two-sided power-law kernel `K(x, x') = |x - x'|^{-α} / Γ(1 - α)` (`Main.tex:251`), the
imaginary parts cancel and `u(x, t) = u₀ exp(i (k x - ω t))` (`u₀ ≠ 0`, `k > 0`) yields a purely
real, strictly positive dispersion ratio `(ω / k)^2 = (E / ρ) sin^2(α π / 2) (k l^*)^{2(α - 1)}`,
differing from the complex attenuation relation `Eq. (37b)` (`Main.tex:415`). -/
theorem powerLaw_symmTwoSided_dispersion_real_pos {α k lStar E ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hE : 0 < E) (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < lStar)
    {u₀ : ℂ} (hu₀ : u₀ ≠ 0) (ω : ℂ)
    (hPDE : ∀ x t : ℝ,
      (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
        symmPowerLawImproper α (symmPowerLawImproper α (fun s ↦ planeWave u₀ k ω s t)) x =
      (ρ : ℂ) * deriv (deriv (planeWave u₀ k ω x)) t) :
    (ω / (k : ℂ)) ^ 2 =
      ((E / ρ * Real.sin (α * Real.pi / 2) ^ 2 * (k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) ∧
    ((ω / (k : ℂ)) ^ 2).im = 0 ∧
    0 < ((ω / (k : ℂ)) ^ 2).re ∧
    (ω / (k : ℂ)) ^ 2 ≠ ((E / ρ : ℝ) : ℂ) *
      ((Real.cos (Real.pi + α * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + α * Real.pi)) *
      (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  set μ : ℂ := Complex.I * ((k ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ)
  have hμ2 : μ ^ 2 = -(k : ℂ) ^ 2 *
      ((Real.sin (α * Real.pi / 2) ^ 2 * k ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    have hkpow : ((k ^ α : ℝ) : ℂ) * ((k ^ α : ℝ) : ℂ) =
        (k : ℂ) ^ 2 * ((k ^ (2 * (α - 1)) : ℝ) : ℂ) := by
      have hk2 : (k : ℂ) ^ 2 = ((k ^ (2 : ℝ) : ℝ) : ℂ) := by norm_cast
      rw [hk2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hk, ← Real.rpow_add hk]
      congr 2; ring
    calc μ ^ 2 = Complex.I ^ 2 * (((k ^ α : ℝ) : ℂ) * ((k ^ α : ℝ) : ℂ)) *
          ((Real.sin (α * Real.pi / 2) : ℝ) : ℂ) ^ 2 := by dsimp [μ]; push_cast; ring
      _ = -(k : ℂ) ^ 2 *
            ((Real.sin (α * Real.pi / 2) ^ 2 * k ^ (2 * (α - 1)) : ℝ) : ℂ) := by
          rw [Complex.I_sq, hkpow]; push_cast; ring
  have hop : ∀ x t : ℝ,
      symmPowerLawImproper α (symmPowerLawImproper α (fun s ↦ planeWave u₀ k ω s t)) x =
      μ ^ 2 * planeWave u₀ k ω x t := fun x t ↦
    iterated_planeWave_operator
      (symmPowerLawImproper_const_mul_exp_ik hα0 hα1 hk)
      (fun y ↦ (tendsto_symmPowerLawTrunc_exp_ik hα0 hα1 hk y).limUnder_eq) u₀ ω x t
  have h0 := hPDE 0 0
  rw [hop 0 0, hμ2, deriv_deriv_planeWave_time] at h0
  have hw : planeWave u₀ k ω 0 0 ≠ 0 := by simp [planeWave_apply, hu₀]
  have hcancel : (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
        (-(k : ℂ) ^ 2 * ((Real.sin (α * Real.pi / 2) ^ 2 * k ^ (2 * (α - 1)) : ℝ) : ℂ)) =
      (ρ : ℂ) * (-ω ^ 2) :=
    mul_right_cancel₀ hw (by linear_combination h0)
  have hmul_pow : ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) * ((k ^ (2 * (α - 1)) : ℝ) : ℂ) =
      (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm, Real.mul_rpow hk.le hl.le]
  have halg : ((E : ℂ) * ((Real.sin (α * Real.pi / 2) ^ 2 *
        (k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2) =
      (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
        ((k : ℂ) ^ 2 * ((Real.sin (α * Real.pi / 2) ^ 2 * k ^ (2 * (α - 1)) : ℝ) : ℂ)) := by
    calc (E : ℂ) * ((Real.sin (α * Real.pi / 2) ^ 2 *
            (k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2
        = (E : ℂ) * ((Real.sin (α * Real.pi / 2) ^ 2 : ℝ) : ℂ) *
            (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2 := by push_cast; ring
      _ = (E : ℂ) * ((lStar ^ (2 * (α - 1)) : ℝ) : ℂ) *
            ((k : ℂ) ^ 2 * ((Real.sin (α * Real.pi / 2) ^ 2 * k ^ (2 * (α - 1)) : ℝ) : ℂ)) := by
          rw [← hmul_pow]; push_cast; ring
  have hratio : (ω / (k : ℂ)) ^ 2 =
      ((E / ρ * Real.sin (α * Real.pi / 2) ^ 2 * (k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hkC)]
    have hdiv : ((E : ℂ) * ((Real.sin (α * Real.pi / 2) ^ 2 *
          (k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) * (k : ℂ) ^ 2) / (ρ : ℂ) = ω ^ 2 := by
      rw [div_eq_iff hρC, halg]; linear_combination -hcancel
    rw [← hdiv]; push_cast; ring
  have him : ((ω / (k : ℂ)) ^ 2).im = 0 := by rw [hratio, Complex.ofReal_im]
  have hsin : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [mul_lt_of_lt_one_left Real.pi_pos hα1, Real.pi_pos])
  have hpow : 0 < (k * lStar) ^ (2 * (α - 1)) := Real.rpow_pos_of_pos (mul_pos hk hl) _
  have hre : 0 < ((ω / (k : ℂ)) ^ 2).re := by
    rw [hratio, Complex.ofReal_re]
    exact mul_pos (mul_pos (div_pos hE hρ) (sq_pos_of_pos hsin)) hpow
  have hne : (ω / (k : ℂ)) ^ 2 ≠ ((E / ρ : ℝ) : ℂ) *
      ((Real.cos (Real.pi + α * Real.pi) : ℂ) + Complex.I * Real.sin (Real.pi + α * Real.pi)) *
      (((k * lStar) ^ (2 * (α - 1)) : ℝ) : ℂ) := by
    intro heq
    have him2 := (powerLaw_dispersion_im_neg hα0 hα1 hE hρ hk hl).2
    rw [← heq, him] at him2; exact lt_irrefl 0 him2
  exact ⟨hratio, him, hre, hne⟩

end PowerLawDispersion

end Papers.arxiv_2104_05818
