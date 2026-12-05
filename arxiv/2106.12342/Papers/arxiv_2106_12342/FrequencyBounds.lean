/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_12342.CharacteristicRoots
public import Papers.arxiv_2106_12342.FrequencyEstimates
public import Papers.arxiv_2106_12342.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Frequency-Localized $L^2$ Bounds for Structurally Damped $\sigma$-Evolution Equations

This module combines the pointwise kernel bounds (`CharacteristicRoots`) and radial multiplier /
weighted Fourier inequalities (`FrequencyEstimates`) to establish the low-frequency (`‖ξ‖ ≤ r₀`)
polynomial decay bounds and non-low-frequency (`r₀ < ‖ξ‖`) Sobolev exponential decay bounds of
Section 3 of Khaldi Saïd, *Pitt inequality for the linear structurally damped $\sigma$-evolution
equations* (`arXiv:2106.12342v1`).

## Main declarations

* `Papers.arxiv_2106_12342.norm_solKernel_nonLowFreq`: uniform Sobolev exponential decay bounds
  for `K₀, ∂_t K₀, K₁, ∂_t K₁` on the entire non-low-frequency region `lowFreqCutoff σ δ ≤ ‖ξ‖`
  (covering both the intermediate annulus `r₀ ≤ ‖ξ‖ < 1` and high frequencies `1 ≤ ‖ξ‖`).
* `Papers.arxiv_2106_12342.exists_highFreq_u0_L2_bound` and
  `Papers.arxiv_2106_12342.exists_highFreq_u1_L2_bound`: $L^2$ Sobolev exponential decay on
  `{ξ | lowFreqCutoff σ δ < ‖ξ‖}` (Section 3, line 314).
* `Papers.arxiv_2106_12342.norm_solKernel_nonLowFreq`: uniform Sobolev exponential decay bounds
  for `K₀, ∂_t K₀, K₁, ∂_t K₁` on the entire non-low-frequency region `lowFreqCutoff σ δ ≤ ‖ξ‖`
  (covering both the intermediate annulus `r₀ ≤ ‖ξ‖ < 1` and high frequencies `1 ≤ ‖ξ‖`).
* `Papers.arxiv_2106_12342.exists_highFreq_u0_L2_bound` and
  `Papers.arxiv_2106_12342.exists_highFreq_u1_L2_bound`: $L^2$ Sobolev exponential decay on
  `{ξ | lowFreqCutoff σ δ < ‖ξ‖}` (Section 3, line 314).
* `Papers.arxiv_2106_12342.exists_lowFreq_radial_mult_L2_le_two`,
  `Papers.arxiv_2106_12342.exists_lowFreq_radial_mult_L2_one`, and
  `Papers.arxiv_2106_12342.eLpNorm_lowFreq_twoTerm_le`: radial multiplier and two-term triangle
  combiners on the low-frequency ball `{ξ | ‖ξ‖ ≤ lowFreqCutoff σ δ}` (Section 3, lines 277–312).

## Source correspondence

* Section 3, non-low-frequency estimates (line 314): `norm_solKernel_nonLowFreq`,
  `exists_highFreq_u0_L2_bound`, `exists_highFreq_u1_L2_bound`.
* Section 3, low-frequency radial multiplier tools (lines 277–312):
  `exists_lowFreq_radial_mult_L2_le_two`, `exists_lowFreq_radial_mult_L2_one`,
  `eLpNorm_lowFreq_twoTerm_le`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace Papers.arxiv_2106_12342

section NonLowFrequencyBounds

/-- Divided-difference exponential bound `‖(e^{z₁ t} - e^{z₂ t}) / (z₁ - z₂)‖ ≤ t e^{-γ t}` for
any distinct `z₁, z₂ ∈ ℂ` with `Re z₁ ≤ -γ` and `Re z₂ ≤ -γ` and `t ≥ 0`. -/
private lemma norm_cexp_sub_div_le {z₁ z₂ : ℂ} {γ t : ℝ} (hz₁ : z₁.re ≤ -γ) (hz₂ : z₂.re ≤ -γ)
    (ht : 0 ≤ t) (hne : z₁ ≠ z₂) :
    ‖(Complex.exp (z₁ * (t : ℂ)) - Complex.exp (z₂ * (t : ℂ))) / (z₁ - z₂)‖ ≤
      t * Real.exp (-γ * t) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp ((z₂ + (s : ℂ) * (z₁ - z₂)) * (t : ℂ))
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g
        (Complex.exp ((z₂ + (s : ℂ) * (z₁ - z₂)) * (t : ℂ)) * ((z₁ - z₂) * (t : ℂ)))
        (Icc (0 : ℝ) 1) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ ↦ (z₂ + (x : ℂ) * (z₁ - z₂)) * (t : ℂ))
        ((z₁ - z₂) * (t : ℂ)) s := by
      simpa using ((h1.mul_const (z₁ - z₂)).const_add z₂).mul_const (t : ℂ)
    exact h2.cexp.hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖Complex.exp ((z₂ + (s : ℂ) * (z₁ - z₂)) * (t : ℂ)) * ((z₁ - z₂) * (t : ℂ))‖ ≤
        Real.exp (-γ * t) * (‖z₁ - z₂‖ * t) := by
    intro s hs
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hre : ((z₂ + (s : ℂ) * (z₁ - z₂)) * (t : ℂ)).re =
        ((1 - s) * z₂.re + s * z₁.re) * t := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, mul_zero, sub_zero]
      ring
    rw [hre]
    have hconvex : (1 - s) * z₂.re + s * z₁.re ≤ -γ := by
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      nlinarith
    exact mul_le_mul_of_nonneg_right hconvex ht
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = Complex.exp (z₁ * (t : ℂ)) := by simp [g]
  have hg0 : g 0 = Complex.exp (z₂ * (t : ℂ)) := by simp [g]
  rw [hg1, hg0, Real.norm_eq_abs, zero_sub, abs_neg, abs_one, mul_one] at hmv
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), norm_sub_rev]
  calc ‖Complex.exp (z₂ * (t : ℂ)) - Complex.exp (z₁ * (t : ℂ))‖
      ≤ Real.exp (-γ * t) * (‖z₁ - z₂‖ * t) := hmv
    _ = t * Real.exp (-γ * t) * ‖z₁ - z₂‖ := by ring

/-- Pointwise root bounds on the intermediate annulus `r₀ ≤ r ≤ 1`: both characteristic roots have
modulus at most `1` and real part at most `-γ` for a uniform `γ > 0`. -/
private lemma charRoot_annulus_bounds {σ δ r : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < σ)
    (hr_low : lowFreqCutoff σ δ ≤ r) (hr_high : r ≤ 1) :
    let γ : ℝ := min ((lowFreqCutoff σ δ) ^ (2 * (σ - δ))) ((lowFreqCutoff σ δ) ^ (2 * δ) / 2)
    0 < γ ∧
    (charRootOne σ δ r).re ≤ -γ ∧
    (charRootTwo σ δ r).re ≤ -γ ∧
    ‖charRootOne σ δ r‖ ≤ 1 ∧
    ‖charRootTwo σ δ r‖ ≤ 1 := by
  intro γ
  have hσ_pos : 0 < σ := by linarith
  have hr₀_pos : 0 < lowFreqCutoff σ δ := lowFreqCutoff_pos σ δ
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr_low
  have hγ_pos : 0 < γ := lt_min (Real.rpow_pos_of_pos hr₀_pos _) (by positivity)
  have hr2δ_le1 : r ^ (2 * δ) ≤ 1 := Real.rpow_le_one hr_pos.le hr_high (by positivity)
  have hr2σ_le1 : r ^ (2 * σ) ≤ 1 := Real.rpow_le_one hr_pos.le hr_high (by positivity)
  have hr2δ_low : (lowFreqCutoff σ δ) ^ (2 * δ) ≤ r ^ (2 * δ) :=
    Real.rpow_le_rpow hr₀_pos.le hr_low (by positivity)
  set Δ : ℝ := r ^ (4 * δ) - 4 * r ^ (2 * σ)
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · -- Complex conjugate roots (`Δ < 0`).
    set ω : ℝ := Real.sqrt (4 * r ^ (2 * σ) - r ^ (4 * δ))
    have hpos_val : 0 < 4 * r ^ (2 * σ) - r ^ (4 * δ) := by dsimp only [Δ] at hΔ_neg; linarith
    have hcpow : Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) = (ω : ℂ) * Complex.I := by
      have hdisc_eq : charDisc σ δ r = -(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ) := by
        rw [charDisc_def]; push_cast; ring
      rw [hdisc_eq]
      change (-(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (ω : ℂ) * Complex.I
      rw [Complex.cpow_def_of_ne_zero (by
        rw [neg_ne_zero, Complex.ofReal_ne_zero]; exact hpos_val.ne')]
      have hlog : Complex.log (-(((4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℝ) : ℂ)) =
          (Real.log (4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
        rw [← Complex.ofReal_neg]
        apply Complex.ext
        · rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hpos_val,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im]
          ring
        · rw [Complex.log_im, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hpos_val),
            Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im]
          ring
      rw [hlog, add_mul, Complex.exp_add]
      have hexp1 : Complex.exp ((Real.log (4 * r ^ (2 * σ) - r ^ (4 * δ)) : ℂ) * (1 / 2 : ℂ)) =
          (ω : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
          ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos_val,
          ← Real.sqrt_eq_rpow]
      have hexp2 : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
        have : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by ring
        rw [this, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
      rw [hexp1, hexp2]
    have hl1_eq :
        charRootOne σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) + ((ω / 2 : ℝ) : ℂ) * Complex.I := by
      rw [charRootOne_def, hcpow]; push_cast; ring
    have hl2_eq :
        charRootTwo σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) - ((ω / 2 : ℝ) : ℂ) * Complex.I := by
      rw [charRootTwo_def, hcpow]; push_cast; ring
    have hnorm_sq : (-r ^ (2 * δ) / 2) ^ 2 + (ω / 2) ^ 2 = (r ^ σ) ^ 2 := by
      have hωsq : ω ^ 2 = 4 * r ^ (2 * σ) - r ^ (4 * δ) := Real.sq_sqrt hpos_val.le
      have hsq4 : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      have hsq2 : (r ^ σ) ^ 2 = r ^ (2 * σ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      linarith [show (-r ^ (2 * δ) / 2) ^ 2 + (ω / 2) ^ 2 =
        ((r ^ (2 * δ)) ^ 2 + ω ^ 2) / 4 by ring]
    have hnorm1 : ‖charRootOne σ δ r‖ = r ^ σ := by
      rw [hl1_eq, ← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le σ), Complex.norm_def,
        Complex.normSq_add_mul_I, hnorm_sq]
    have hnorm2 : ‖charRootTwo σ δ r‖ = r ^ σ := by
      rw [hl2_eq, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg,
        ← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le σ), Complex.norm_def,
        Complex.normSq_add_mul_I]
      simp only [neg_sq]
      rw [hnorm_sq]
    have hrσ_le1 : r ^ σ ≤ 1 := Real.rpow_le_one hr_pos.le hr_high (by positivity)
    have hγ_le : γ ≤ (lowFreqCutoff σ δ) ^ (2 * δ) / 2 := min_le_right _ _
    refine ⟨hγ_pos, ?_, ?_, hnorm1.trans_le hrσ_le1, hnorm2.trans_le hrσ_le1⟩
    · rw [hl1_eq]; simp; linarith
    · rw [hl2_eq]; simp; linarith
  · -- Double root (`Δ = 0`).
    have hdisc0 : charDisc σ δ r = 0 := by rw [charDisc_def]; exact_mod_cast hΔ_zero
    have hzero : Complex.cpow 0 (1 / 2 : ℂ) = 0 := Complex.zero_cpow (by norm_num)
    have hl1_eq : charRootOne σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) := by
      rw [charRootOne_def, hdisc0, hzero]; push_cast; ring
    have hl2_eq : charRootTwo σ δ r = ((-r ^ (2 * δ) / 2 : ℝ) : ℂ) := by
      rw [charRootTwo_def, hdisc0, hzero]; push_cast; ring
    have hγ_le : γ ≤ (lowFreqCutoff σ δ) ^ (2 * δ) / 2 := min_le_right _ _
    refine ⟨hγ_pos, ?_, ?_, ?_, ?_⟩
    · rw [hl1_eq]; simp; linarith
    · rw [hl2_eq]; simp; linarith
    · rw [hl1_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [Real.rpow_nonneg hr_pos.le (2 * δ)])]; linarith
    · rw [hl2_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [Real.rpow_nonneg hr_pos.le (2 * δ)])]; linarith
  · -- Distinct real roots (`Δ > 0`).
    set D : ℝ := Real.sqrt Δ
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hΔ_pos
    have hcpow : Complex.cpow (charDisc σ δ r) (1 / 2 : ℂ) = (D : ℂ) := by
      have hdisc_eq : charDisc σ δ r = ((Δ : ℝ) : ℂ) := by rw [charDisc_def]
      rw [hdisc_eq]
      change ((Δ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Δ : ℂ)
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow hΔ_pos.le, ← Real.sqrt_eq_rpow]
    have hl1_eq : charRootOne σ δ r = (((-r ^ (2 * δ) + D) / 2 : ℝ) : ℂ) := by
      rw [charRootOne_def, hcpow]; push_cast; ring
    have hl2_eq : charRootTwo σ δ r = (((-r ^ (2 * δ) - D) / 2 : ℝ) : ℂ) := by
      rw [charRootTwo_def, hcpow]; push_cast; ring
    have hD_lt : D < r ^ (2 * δ) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg hr_pos.le (2 * δ))]
      refine Real.sqrt_lt_sqrt hΔ_pos.le ?_
      have hsq : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      dsimp only [Δ]
      linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)]
    have hl1_upp : (-r ^ (2 * δ) + D) / 2 ≤ -r ^ (2 * (σ - δ)) := by
      have hprod : (r ^ (2 * δ) - D) * (r ^ (2 * δ) + D) = 4 * r ^ (2 * σ) := by
        have hsq : (r ^ (2 * δ)) ^ 2 = r ^ (4 * δ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le]; congr 1; ring
        have hDsq : D ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
        dsimp only [Δ] at hDsq
        nlinarith
      have hsum_pos : 0 < r ^ (2 * δ) + D := by positivity
      have hsum_le : r ^ (2 * δ) + D ≤ 2 * r ^ (2 * δ) := by linarith
      have hsplit : r ^ (2 * σ) = r ^ (2 * δ) * r ^ (2 * (σ - δ)) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hr2δ_pos : 0 < r ^ (2 * δ) := Real.rpow_pos_of_pos hr_pos _
      have hr2σδ_pos : 0 < r ^ (2 * (σ - δ)) := Real.rpow_pos_of_pos hr_pos _
      nlinarith
    have hr2σδ_low : (lowFreqCutoff σ δ) ^ (2 * (σ - δ)) ≤ r ^ (2 * (σ - δ)) :=
      Real.rpow_le_rpow hr₀_pos.le hr_low (by linarith)
    have hγ_le1 : γ ≤ (lowFreqCutoff σ δ) ^ (2 * (σ - δ)) := min_le_left _ _
    have hγ_le2 : γ ≤ (lowFreqCutoff σ δ) ^ (2 * δ) / 2 := min_le_right _ _
    refine ⟨hγ_pos, ?_, ?_, ?_, ?_⟩
    · rw [hl1_eq]; simp; linarith
    · rw [hl2_eq]; simp; linarith
    · rw [hl1_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    · rw [hl2_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith

/-- **Uniform non-low-frequency Sobolev exponential decay** (Section 3, line 314): for
`0 < 2δ < σ` and `a ≥ 0`, there exist constants `C > 0` and `γ > 0` such that on the entire
non-low-frequency region `lowFreqCutoff σ δ ≤ ‖ξ‖` and for all `t ≥ 0`, the four solution kernels
satisfy exponential Sobolev decay bounds. -/
lemma norm_solKernel_nonLowFreq {n : ℕ} {σ δ a : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ ξ : Space n, lowFreqCutoff σ δ ≤ ‖ξ‖ →
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ‖ ≤
        C * sobolevWeight a ξ * Real.exp (-γ * t) ∧
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ‖ ≤
        C * sobolevWeight (a + σ) ξ * Real.exp (-γ * t) ∧
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ‖ ≤
        C * sobolevWeight (max (a - σ) 0) ξ * Real.exp (-γ * t) ∧
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ‖ ≤
        C * sobolevWeight a ξ * Real.exp (-γ * t) := by
  have hσ_pos : 0 < σ := by linarith
  have hr₀_pos : 0 < lowFreqCutoff σ δ := lowFreqCutoff_pos σ δ
  let γ₀ : ℝ := min ((lowFreqCutoff σ δ) ^ (2 * (σ - δ))) ((lowFreqCutoff σ δ) ^ (2 * δ) / 2)
  have hγ₀_pos : 0 < γ₀ :=
    lt_min (Real.rpow_pos_of_pos hr₀_pos _) (div_pos (Real.rpow_pos_of_pos hr₀_pos _) two_pos)
  let γ : ℝ := min (1 / 2 : ℝ) (γ₀ / 2)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  obtain ⟨C_t, hC_t_pos, hC_t⟩ := rpow_mul_exp_neg_le_const (p := 1) zero_le_one
  let C_ann : ℝ := 1 + C_t * (γ₀ / 2)⁻¹
  have hC_ann_pos : 0 < C_ann := by dsimp only [C_ann]; positivity
  refine ⟨max (2 / Real.sqrt 3) C_ann, by positivity, γ, hγ_pos, fun t ht ξ hξ ↦ ?_⟩
  have hr_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (lowFreqCutoff_pos σ δ) hξ
  have hC_le : 2 / Real.sqrt 3 ≤ max (2 / Real.sqrt 3) C_ann := le_max_left _ _
  have hCann_le : C_ann ≤ max (2 / Real.sqrt 3) C_ann := le_max_right _ _
  have hC_nonneg : 0 ≤ max (2 / Real.sqrt 3) C_ann := le_trans (by positivity) hC_le
  have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_le_ann : γ ≤ γ₀ / 2 := min_le_right _ _
  have hexp_half : Real.exp (-(1 / 2 : ℝ) * t) ≤ Real.exp (-γ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  by_cases hξ_ge1 : 1 ≤ ‖ξ‖
  · obtain ⟨h0, h0d⟩ := norm_solKernelZero_highFreq hδ h2δ ha ht hξ_ge1
    obtain ⟨h1, h1d⟩ := norm_solKernelOne_highFreq hδ h2δ ha ht hξ_ge1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact h0.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_le
        (sobolevWeight_pos _ _).le) hexp_half (Real.exp_pos _).le
        (mul_nonneg hC_nonneg (sobolevWeight_pos _ _).le))
    · exact h0d.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_le
        (sobolevWeight_pos _ _).le) hexp_half (Real.exp_pos _).le
        (mul_nonneg hC_nonneg (sobolevWeight_pos _ _).le))
    · exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_le
        (sobolevWeight_pos _ _).le) hexp_half (Real.exp_pos _).le
        (mul_nonneg hC_nonneg (sobolevWeight_pos _ _).le))
    · exact h1d.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_le
        (sobolevWeight_pos _ _).le) hexp_half (Real.exp_pos _).le
        (mul_nonneg hC_nonneg (sobolevWeight_pos _ _).le))
  · push Not at hξ_ge1
    obtain ⟨_, hre1, hre2, hn1, hn2⟩ := charRoot_annulus_bounds hδ h2δ hξ hξ_ge1.le
    have hte_bound : t * Real.exp (-γ₀ * t) ≤ (C_t * (γ₀ / 2)⁻¹) * Real.exp (-γ * t) := by
      have hgam := hC_t ((γ₀ / 2) * t) (by positivity)
      rw [Real.rpow_one] at hgam
      have hsplit : Real.exp (-γ₀ * t) =
          Real.exp (-((γ₀ / 2) * t)) * Real.exp (-(γ₀ / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he1 : Real.exp (-(γ₀ / 2) * t) ≤ Real.exp (-γ * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : t * Real.exp (-((γ₀ / 2) * t)) ≤ C_t * (γ₀ / 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]
        calc t * Real.exp (-((γ₀ / 2) * t)) * (γ₀ / 2)
            = (γ₀ / 2) * t * Real.exp (-((γ₀ / 2) * t)) := by ring
          _ ≤ C_t := hgam
      calc t * Real.exp (-γ₀ * t)
          = (t * Real.exp (-((γ₀ / 2) * t))) * Real.exp (-(γ₀ / 2) * t) := by rw [hsplit]; ring
        _ ≤ (C_t * (γ₀ / 2)⁻¹) * Real.exp (-γ * t) :=
            mul_le_mul h1 he1 (Real.exp_pos _).le (by positivity)
    have hexp_ann : Real.exp (-γ₀ * t) ≤ Real.exp (-γ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1t_bound : (1 + t) * Real.exp (-γ₀ * t) ≤ C_ann * Real.exp (-γ * t) := by
      dsimp only [C_ann]
      linarith
    have he1 : ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-γ₀ * t) := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have he2 : ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ ≤ Real.exp (-γ₀ * t) := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hr_pow_le1 : ‖ξ‖ ^ a ≤ 1 := Real.rpow_le_one hr_pos.le hξ_ge1.le ha
    have hsob_ge1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ sobolevWeight s ξ := fun s hs ↦
      one_le_sobolevWeight hs ξ
    classical
    have hK0 : ‖solKernelZero σ δ t ξ‖ ≤ C_ann * Real.exp (-γ * t) := by
      rw [solKernelZero_def]
      simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), ↓reduceIte]
      split_ifs with hl
      · calc ‖(1 - charRootOne σ δ ‖ξ‖ * (t : ℂ)) *
              Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖
            ≤ (1 + ‖charRootOne σ δ ‖ξ‖‖ * t) *
                ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc ‖1 - charRootOne σ δ ‖ξ‖ * (t : ℂ)‖
                  ≤ ‖(1 : ℂ)‖ + ‖charRootOne σ δ ‖ξ‖ * (t : ℂ)‖ := norm_sub_le _ _
                _ = 1 + ‖charRootOne σ δ ‖ξ‖‖ * t := by
                    simp [Complex.norm_real, abs_of_nonneg ht]
          _ ≤ (1 + 1 * t) * Real.exp (-γ₀ * t) := by gcongr
          _ = (1 + t) * Real.exp (-γ₀ * t) := by ring
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
      · have hsplit : (charRootOne σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
            charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))) /
            (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖) =
            Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
              charRootTwo σ δ ‖ξ‖ *
                ((Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                  Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                  (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)) := by
          have hd : charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖ ≠ 0 := sub_ne_zero.mpr hl
          field_simp [hd]; ring
        rw [hsplit]
        have hdd := norm_cexp_sub_div_le hre1 hre2 ht hl
        have htri : ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
            charRootTwo σ δ ‖ξ‖ *
              ((Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖))‖ ≤
            ‖Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))‖ +
              ‖charRootTwo σ δ ‖ξ‖‖ *
                ‖(Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                  Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                  (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)‖ := by
          rw [← norm_mul]
          exact norm_sub_le (Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) _
        calc _ ≤ _ := htri
          _ ≤ Real.exp (-γ₀ * t) + 1 * (t * Real.exp (-γ₀ * t)) := by gcongr
          _ = (1 + t) * Real.exp (-γ₀ * t) := by ring
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
    have hK0d : ‖solKernelZeroDeriv σ δ t ξ‖ ≤ C_ann * Real.exp (-γ * t) := by
      rw [solKernelZeroDeriv_def]
      simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), ↓reduceIte]
      split_ifs with hl
      · calc ‖-(charRootOne σ δ ‖ξ‖ ^ 2) * (t : ℂ) *
              Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖
            = ‖charRootOne σ δ ‖ξ‖‖ ^ 2 * t *
                ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              simp [Complex.norm_real, abs_of_nonneg ht]
          _ ≤ 1 ^ 2 * t * Real.exp (-γ₀ * t) := by gcongr
          _ ≤ (1 + t) * Real.exp (-γ₀ * t) := by
              nlinarith [Real.exp_pos (-γ₀ * t)]
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
      · have hnum_eq : charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖ *
              Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ)) -
            charRootTwo σ δ ‖ξ‖ * charRootOne σ δ ‖ξ‖ *
              Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) =
            -(charRootOne σ δ ‖ξ‖ * charRootTwo σ δ ‖ξ‖) *
              (Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) := by ring
        rw [hnum_eq, neg_mul, neg_div, norm_neg, mul_div_assoc, norm_mul, norm_mul]
        have hdd := norm_cexp_sub_div_le hre1 hre2 ht hl
        calc ‖charRootOne σ δ ‖ξ‖‖ * ‖charRootTwo σ δ ‖ξ‖‖ *
              ‖(Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)‖
            ≤ 1 * 1 * (t * Real.exp (-γ₀ * t)) := by gcongr
          _ ≤ (1 + t) * Real.exp (-γ₀ * t) := by nlinarith [Real.exp_pos (-γ₀ * t)]
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
    have hK1 : ‖solKernelOne σ δ t ξ‖ ≤ C_ann * Real.exp (-γ * t) := by
      rw [solKernelOne_def]
      simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), ↓reduceIte]
      split_ifs with hl
      · calc ‖(t : ℂ) * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖
            = t * ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              simp [Complex.norm_real, abs_of_nonneg ht]
          _ ≤ t * Real.exp (-γ₀ * t) := by gcongr
          _ ≤ (1 + t) * Real.exp (-γ₀ * t) := by nlinarith [Real.exp_pos (-γ₀ * t)]
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
      · exact (norm_cexp_sub_div_le hre1 hre2 ht hl).trans
          ((by nlinarith [Real.exp_pos (-γ₀ * t)] :
            t * Real.exp (-γ₀ * t) ≤ (1 + t) * Real.exp (-γ₀ * t)).trans h1t_bound)
    have hK1d : ‖solKernelOneDeriv σ δ t ξ‖ ≤ C_ann * Real.exp (-γ * t) := by
      rw [solKernelOneDeriv_def]
      simp only [norm_ne_zero_iff.mpr (norm_pos_iff.mp hr_pos), ↓reduceIte]
      split_ifs with hl
      · calc ‖(1 + charRootOne σ δ ‖ξ‖ * (t : ℂ)) *
              Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖
            ≤ (1 + ‖charRootOne σ δ ‖ξ‖‖ * t) *
                ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ := by
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc ‖1 + charRootOne σ δ ‖ξ‖ * (t : ℂ)‖
                  ≤ ‖(1 : ℂ)‖ + ‖charRootOne σ δ ‖ξ‖ * (t : ℂ)‖ := norm_add_le _ _
                _ = 1 + ‖charRootOne σ δ ‖ξ‖‖ * t := by
                    simp [Complex.norm_real, abs_of_nonneg ht]
          _ ≤ (1 + 1 * t) * Real.exp (-γ₀ * t) := by gcongr
          _ = (1 + t) * Real.exp (-γ₀ * t) := by ring
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
      · have hsplit : (charRootOne σ δ ‖ξ‖ * Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
            charRootTwo σ δ ‖ξ‖ * Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
            (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖) =
            Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) +
              charRootTwo σ δ ‖ξ‖ *
                ((Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                  Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                  (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)) := by
          have hd : charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖ ≠ 0 := sub_ne_zero.mpr hl
          field_simp [hd]; ring
        rw [hsplit]
        have hdd := norm_cexp_sub_div_le hre1 hre2 ht hl
        have htri : ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) +
            charRootTwo σ δ ‖ξ‖ *
              ((Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖))‖ ≤
            ‖Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))‖ +
              ‖charRootTwo σ δ ‖ξ‖‖ *
                ‖(Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ)) -
                  Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) /
                  (charRootOne σ δ ‖ξ‖ - charRootTwo σ δ ‖ξ‖)‖ := by
          rw [← norm_mul]
          exact norm_add_le (Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))) _
        calc _ ≤ _ := htri
          _ ≤ Real.exp (-γ₀ * t) + 1 * (t * Real.exp (-γ₀ * t)) := by gcongr
          _ = (1 + t) * Real.exp (-γ₀ * t) := by ring
          _ ≤ C_ann * Real.exp (-γ * t) := h1t_bound
    have hwrap : ∀ (K : ℂ) (s : ℝ), 0 ≤ s → ‖K‖ ≤ C_ann * Real.exp (-γ * t) →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * K‖ ≤
          max (2 / Real.sqrt 3) C_ann * sobolevWeight s ξ * Real.exp (-γ * t) :=
      fun K s hs hK ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        calc ‖ξ‖ ^ a * ‖K‖
            ≤ 1 * (C_ann * Real.exp (-γ * t)) :=
              mul_le_mul hr_pow_le1 hK (norm_nonneg _) zero_le_one
          _ ≤ max (2 / Real.sqrt 3) C_ann * sobolevWeight s ξ * Real.exp (-γ * t) := by
              have h1 : 1 * (C_ann * Real.exp (-γ * t)) =
                  (C_ann * 1) * Real.exp (-γ * t) := by ring
              rw [h1]
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul hCann_le (hsob_ge1 s hs) zero_le_one (by positivity)
    exact ⟨hwrap _ a ha hK0, hwrap _ (a + σ) (by positivity) hK0d,
      hwrap _ (max (a - σ) 0) (le_max_right _ _) hK1, hwrap _ a ha hK1d⟩

/-- Helper turning a pointwise Sobolev kernel bound on `lowFreqCutoff σ δ < ‖ξ‖` into an `L²`
bound on the high-frequency indicator. -/
private lemma eLpNorm_indicator_highFreq_le {n : ℕ} {σ δ s C γ t : ℝ}
    (hC : 0 ≤ C) {K : Space n → ℂ} (hK_meas : AEStronglyMeasurable K volume)
    (hK_bound : ∀ ξ : Space n, lowFreqCutoff σ δ ≤ ‖ξ‖ →
      ‖K ξ‖ ≤ C * sobolevWeight s ξ * Real.exp (-γ * t))
    (u : Space n → ℂ) :
    eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator (fun ξ ↦ K ξ * fourierL2 u ξ))
        2 volume ≤
      ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm s u := by
  have hmeas_set : MeasurableSet {ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hmeas_fn : AEStronglyMeasurable
      ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator (fun ξ ↦ K ξ * fourierL2 u ξ)) volume :=
    (hK_meas.mul (aestronglyMeasurable_fourierL2 u)).indicator hmeas_set
  have h_eq : ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm s u =
      eLpNorm (fun ξ : Space n ↦
        (C * Real.exp (-γ * t)) • (sobolevWeight s ξ • fourierL2 u ξ)) 2 volume := by
    rw [sobolevHNorm_def, ← Real.eNorm_of_nonneg (by positivity : 0 ≤ C * Real.exp (-γ * t)),
      ← eLpNorm_const_smul]
    rfl
  rw [h_eq]
  refine eLpNorm_mono_eNorm hmeas_fn fun ξ ↦ ?_
  by_cases hξ : ξ ∈ {ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}
  · simp only [Set.indicator_of_mem hξ, eNorm_mul, eNorm_smul,
      Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg (sobolevWeight_pos s ξ).le]
    have hpt := hK_bound ξ (le_of_lt hξ)
    have hpt_enorm : ‖K ξ‖ₑ ≤ ENNReal.ofReal (C * Real.exp (-γ * t)) *
        ENNReal.ofReal (sobolevWeight s ξ) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        have hcomm : C * sobolevWeight s ξ * Real.exp (-γ * t) =
            C * Real.exp (-γ * t) * sobolevWeight s ξ := by ring
        linarith)
    calc ‖K ξ‖ₑ * ‖fourierL2 u ξ‖ₑ
        ≤ (ENNReal.ofReal (C * Real.exp (-γ * t)) * ENNReal.ofReal (sobolevWeight s ξ)) *
            ‖fourierL2 u ξ‖ₑ := mul_le_mul_of_nonneg_right hpt_enorm zero_le
      _ = ENNReal.ofReal (C * Real.exp (-γ * t)) *
            (ENNReal.ofReal (sobolevWeight s ξ) * ‖fourierL2 u ξ‖ₑ) := by ring
      _ = ENNReal.ofReal C * ‖Real.exp (-γ * t)‖ₑ *
            (ENNReal.ofReal (sobolevWeight s ξ) * ‖fourierL2 u ξ‖ₑ) := by
          rw [ENNReal.ofReal_mul hC, Real.eNorm_of_nonneg (Real.exp_pos _).le]
  · simp [Set.indicator_of_notMem hξ]

/-- Measurability of the characteristic roots `λ₁(‖ξ‖)` and `λ₂(‖ξ‖)` on `Space n`. -/
lemma measurable_charRoots {n : ℕ} (σ δ : ℝ) :
    Measurable (fun ξ : Space n ↦ charRootOne σ δ ‖ξ‖) ∧
      Measurable (fun ξ : Space n ↦ charRootTwo σ δ ‖ξ‖) := by
  have hdisc : Measurable (fun ξ : Space n ↦ charDisc σ δ ‖ξ‖) := by
    simp only [charDisc_def]
    exact Complex.measurable_ofReal.comp
      ((measurable_norm.pow_const _).sub (measurable_const.mul (measurable_norm.pow_const _)))
  have hcpow : Measurable (fun ξ : Space n ↦ Complex.cpow (charDisc σ δ ‖ξ‖) (1 / 2 : ℂ)) := by
    have heq : (fun ξ : Space n ↦ Complex.cpow (charDisc σ δ ‖ξ‖) (1 / 2 : ℂ)) =
        fun ξ ↦ if charDisc σ δ ‖ξ‖ = 0 then 0
          else Complex.exp (Complex.log (charDisc σ δ ‖ξ‖) * (1 / 2 : ℂ)) := by
      ext ξ
      by_cases hz : charDisc σ δ ‖ξ‖ = 0
      · simp [hz]
      · simp [hz, Complex.cpow_def_of_ne_zero hz]
    rw [heq]
    refine Measurable.ite (measurableSet_eq_fun hdisc measurable_const) measurable_const ?_
    exact Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp hdisc).mul measurable_const)
  have hr2δ : Measurable (fun ξ : Space n ↦ -((‖ξ‖ ^ (2 * δ) : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).neg
  refine ⟨?_, ?_⟩
  · simp only [charRootOne_def]
    exact (hr2δ.add hcpow).div measurable_const
  · simp only [charRootTwo_def]
    exact (hr2δ.sub hcpow).div measurable_const

/-- Borel measurability of the four solution kernels `K₀, ∂_t K₀, K₁, ∂_t K₁` on `Space n`. -/
lemma measurable_solKernels {n : ℕ} (σ δ t : ℝ) :
    Measurable (solKernelZero (n := n) σ δ t) ∧
    Measurable (solKernelZeroDeriv (n := n) σ δ t) ∧
    Measurable (solKernelOne (n := n) σ δ t) ∧
    Measurable (solKernelOneDeriv (n := n) σ δ t) := by
  classical
  obtain ⟨hl1, hl2⟩ := measurable_charRoots (n := n) σ δ
  have he1 : Measurable (fun ξ : Space n ↦ Complex.exp (charRootOne σ δ ‖ξ‖ * (t : ℂ))) :=
    Complex.continuous_exp.measurable.comp (hl1.mul measurable_const)
  have he2 : Measurable (fun ξ : Space n ↦ Complex.exp (charRootTwo σ δ ‖ξ‖ * (t : ℂ))) :=
    Complex.continuous_exp.measurable.comp (hl2.mul measurable_const)
  have hs0 : MeasurableSet {ξ : Space n | ‖ξ‖ = 0} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have hsl : MeasurableSet {ξ : Space n | charRootOne σ δ ‖ξ‖ = charRootTwo σ δ ‖ξ‖} :=
    measurableSet_eq_fun hl1 hl2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Measurable (fun ξ : Space n ↦ solKernelZero σ δ t ξ)
    simp only [solKernelZero_def]
    refine Measurable.ite hs0 measurable_const (Measurable.ite hsl ?_ ?_)
    · exact (measurable_const.sub (hl1.mul measurable_const)).mul he1
    · exact ((hl1.mul he2).sub (hl2.mul he1)).div (hl1.sub hl2)
  · change Measurable (fun ξ : Space n ↦ solKernelZeroDeriv σ δ t ξ)
    simp only [solKernelZeroDeriv_def]
    refine Measurable.ite hs0 measurable_const (Measurable.ite hsl ?_ ?_)
    · exact (((hl1.pow_const 2).neg).mul measurable_const).mul he1
    · exact (((hl1.mul hl2).mul he2).sub ((hl2.mul hl1).mul he1)).div (hl1.sub hl2)
  · change Measurable (fun ξ : Space n ↦ solKernelOne σ δ t ξ)
    simp only [solKernelOne_def]
    refine Measurable.ite hs0 measurable_const (Measurable.ite hsl ?_ ?_)
    · exact measurable_const.mul he1
    · exact (he1.sub he2).div (hl1.sub hl2)
  · change Measurable (fun ξ : Space n ↦ solKernelOneDeriv σ δ t ξ)
    simp only [solKernelOneDeriv_def]
    refine Measurable.ite hs0 measurable_const (Measurable.ite hsl ?_ ?_)
    · exact (measurable_const.add (hl1.mul measurable_const)).mul he1
    · exact ((hl1.mul he1).sub (hl2.mul he2)).div (hl1.sub hl2)

/-- **Non-low-frequency `L²` Sobolev exponential decay for `u₀`** (Section 3, line 314): for
`0 < 2δ < σ`, `a ≥ 0`, and `i ∈ {0, 1}`, on `{ξ | lowFreqCutoff σ δ < ‖ξ‖}` both
`|ξ|^a K₀(t, ξ) û₀(ξ)` (`i = 0`) and `|ξ|^a ∂_t K₀(t, ξ) û₀(ξ)` (`i = 1`) decay exponentially as
`O(e^{-γ t} ‖u₀‖_{H^{a + i σ}})`. -/
theorem exists_highFreq_u0_L2_bound {n : ℕ} {σ δ a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm a u₀ ∧
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm (a + σ) u₀ := by
  obtain ⟨C, hC_pos, γ, hγ_pos, hK⟩ := norm_solKernel_nonLowFreq (n := n) hδ h2δ ha
  refine ⟨C, hC_pos, γ, hγ_pos, fun t ht u₀ ↦ ?_⟩
  obtain ⟨hK0_m, hK0d_m, _, _⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  exact ⟨eLpNorm_indicator_highFreq_le hC_pos.le (ha_m.mul hK0_m).aestronglyMeasurable
      (fun ξ hξ ↦ (hK t ht ξ hξ).1) u₀,
    eLpNorm_indicator_highFreq_le hC_pos.le (ha_m.mul hK0d_m).aestronglyMeasurable
      (fun ξ hξ ↦ (hK t ht ξ hξ).2.1) u₀⟩

/-- **Non-low-frequency `L²` Sobolev exponential decay for `u₁`** (Section 3, line 314): for
`0 < 2δ < σ`, `a ≥ 0`, and `i ∈ {0, 1}`, on `{ξ | lowFreqCutoff σ δ < ‖ξ‖}` both
`|ξ|^a K₁(t, ξ) û₁(ξ)` (`i = 0`) and `|ξ|^a ∂_t K₁(t, ξ) û₁(ξ)` (`i = 1`) decay exponentially as
`O(e^{-γ t} ‖u₁‖_{H^{\max\{a + (i - 1)σ, 0\}}})`. -/
theorem exists_highFreq_u1_L2_bound {n : ℕ} {σ δ a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm (max (a - σ) 0) u₁ ∧
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * sobolevHNorm a u₁ := by
  obtain ⟨C, hC_pos, γ, hγ_pos, hK⟩ := norm_solKernel_nonLowFreq (n := n) hδ h2δ ha
  refine ⟨C, hC_pos, γ, hγ_pos, fun t ht u₁ ↦ ?_⟩
  obtain ⟨_, _, hK1_m, hK1d_m⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  exact ⟨eLpNorm_indicator_highFreq_le hC_pos.le (ha_m.mul hK1_m).aestronglyMeasurable
      (fun ξ hξ ↦ (hK t ht ξ hξ).2.2.1) u₁,
    eLpNorm_indicator_highFreq_le hC_pos.le (ha_m.mul hK1d_m).aestronglyMeasurable
      (fun ξ hξ ↦ (hK t ht ξ hξ).2.2.2) u₁⟩

end NonLowFrequencyBounds

section LowFrequencyBounds

/-- Monotonicity of `(1 + t)^e` in the exponent `e` for `t ≥ 0`. -/
private lemma one_add_rpow_le_of_le {t e₁ e₂ : ℝ} (ht : 0 ≤ t) (he : e₁ ≤ e₂) :
    (1 + t) ^ e₁ ≤ (1 + t) ^ e₂ :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) he

/-- Helper bounding `‖indicator {‖ξ‖ ≤ r₀} (‖ξ‖^α e^{-(1/2) ‖ξ‖^β t} H(ξ))‖_{L²}` for `m ∈ (1, 2]`
given an `L^{m'}` bound `‖H‖_{L^{m'}} ≤ C_H W` (combining `product_inequality` /
`product_inequality_two` with `exists_radial_exp_Lp_bound` / `exists_radial_exp_Linf_bound`). -/
lemma exists_lowFreq_radial_mult_L2_le_two {n : ℕ} {σ δ m β α C_H : ℝ}
    (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_le : m ≤ 2) (hβ : 0 < β)
    (hα : ∀ (_ : m < 2), -(n : ℝ) < α * (2 * m / (2 - m)))
    (hα_two : m = 2 → 0 ≤ α) (hC_H : 0 < C_H) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ (H : Space n → ℂ) (W : ℝ≥0∞),
      AEStronglyMeasurable H volume →
      eLpNorm H (ENNReal.ofReal (m / (m - 1))) volume ≤ ENNReal.ofReal C_H * W →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β)) * W := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have hr₀_lt1 : lowFreqCutoff σ δ < 1 := lowFreqCutoff_lt_one h2δ
  have hexp_shift : ∀ (t : ℝ) (ξ : Space n), ‖ξ‖ ≤ lowFreqCutoff σ δ →
      ‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) ≤
        Real.exp (1 / 2 : ℝ) *
          (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by
    intro t ξ hξ
    have hξ_le1 : ‖ξ‖ ≤ 1 := hξ.trans hr₀_lt1.le
    have hξβ_le1 : ‖ξ‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg ξ) hξ_le1 hβ.le
    have hpow_eq : -(1 / 2 : ℝ) * ‖ξ‖ ^ β * t =
        (1 / 2 : ℝ) * ‖ξ‖ ^ β + -(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β := by ring
    rw [hpow_eq, Real.exp_add]
    have hexp_le : Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖ξ‖ ^ α * (Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) *
          Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β))
        = Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) *
            (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by ring
      _ ≤ Real.exp (1 / 2 : ℝ) *
            (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  rcases eq_or_lt_of_le hm_le with rfl | hm_lt
  · obtain ⟨C_rad, hC_rad_pos, hC_rad⟩ :=
      exists_radial_exp_Linf_bound (n := n) (β := β) (α := α) hβ (hα_two rfl)
    let C_tot : ℝ := Real.exp (1 / 2 : ℝ) * C_rad * C_H
    refine ⟨C_tot, by positivity, fun t ht H W hH_meas hH_bound ↦ ?_⟩
    set f_rad : Space n → ℂ := fun ξ ↦
      (((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) : ℝ) : ℂ))
    have hf_meas : AEStronglyMeasurable f_rad volume := by
      dsimp only [f_rad]; fun_prop
    have hmeas_ind : AEStronglyMeasurable
        ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) volume := by
      refine (AEStronglyMeasurable.mul ?_ hH_meas).indicator
        (measurableSet_le measurable_norm measurable_const)
      fun_prop
    have hmono : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
        ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := by
      have h_eq : ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume =
          eLpNorm (Real.exp (1 / 2 : ℝ) • (f_rad * H)) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
      rw [h_eq]
      refine eLpNorm_mono_eNorm hmeas_ind fun ξ ↦ ?_
      by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
      · simp only [Set.indicator_of_mem hξ, Pi.smul_apply, Pi.mul_apply, eNorm_mul, eNorm_smul,
          Real.eNorm_of_nonneg (Real.exp_pos _).le]
        dsimp only [f_rad]
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hexp_shift t ξ hξ, norm_nonneg (H ξ)])
      · simp [Set.indicator_of_notMem hξ]
    have hLinf : eLpNorm f_rad ⊤ volume ≤
        ENNReal.ofReal (C_rad * (1 + t) ^ (-α / β)) := by
      rw [eLpNorm_exponent_top hf_meas, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [f_rad]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hC_rad t ht ξ)
    have h2_eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h2_eq, ENNReal.ofReal_ofNat] at hH_bound
    have hexp_simp : -(n : ℝ) / β * (1 / (2 : ℝ) - 1 / 2) - α / β = -α / β := by ring
    rw [hexp_simp]
    calc eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator _) 2 volume
        ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := hmono
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
            (eLpNorm f_rad ⊤ volume * eLpNorm H 2 volume) :=
          mul_le_mul_right (product_inequality_two hf_meas hH_meas) _
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
            (ENNReal.ofReal (C_rad * (1 + t) ^ (-α / β)) * (ENNReal.ofReal C_H * W)) :=
          mul_le_mul_right (mul_le_mul hLinf hH_bound zero_le zero_le) _
      _ = ENNReal.ofReal (C_tot * (1 + t) ^ (-α / β)) * W := by
          dsimp only [C_tot]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg (· * W) (congrArg ENNReal.ofReal (by ring))
  · obtain ⟨C_rad, hC_rad_pos, hC_rad⟩ :=
      exists_radial_exp_Lp_bound (n := n) (m := m) (β := β) (α := α)
        hm_gt.le hm_lt hβ (hα hm_lt)
    let C_tot : ℝ := Real.exp (1 / 2 : ℝ) * C_rad * C_H
    refine ⟨C_tot, by positivity, fun t ht H W hH_meas hH_bound ↦ ?_⟩
    set f_rad : Space n → ℂ := fun ξ ↦
      (((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) : ℝ) : ℂ))
    have hf_meas : AEStronglyMeasurable f_rad volume := by
      dsimp only [f_rad]; fun_prop
    have hmeas_ind : AEStronglyMeasurable
        ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) volume := by
      refine (AEStronglyMeasurable.mul ?_ hH_meas).indicator
        (measurableSet_le measurable_norm measurable_const)
      fun_prop
    have hmono : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
        ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := by
      have h_eq : ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume =
          eLpNorm (Real.exp (1 / 2 : ℝ) • (f_rad * H)) 2 volume := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
      rw [h_eq]
      refine eLpNorm_mono_eNorm hmeas_ind fun ξ ↦ ?_
      by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
      · simp only [Set.indicator_of_mem hξ, Pi.smul_apply, Pi.mul_apply, eNorm_mul, eNorm_smul,
          Real.eNorm_of_nonneg (Real.exp_pos _).le]
        dsimp only [f_rad]
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hexp_shift t ξ hξ, norm_nonneg (H ξ)])
      · simp [Set.indicator_of_notMem hξ]
    have hconj : 1 / m + 1 / (m / (m - 1)) = 1 := by
      field_simp [hm_pos.ne', hm1.ne']; ring
    calc eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator _) 2 volume
        ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := hmono
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
            (eLpNorm f_rad (ENNReal.ofReal (2 * m / (2 - m))) volume *
              eLpNorm H (ENNReal.ofReal (m / (m - 1))) volume) :=
          mul_le_mul_right (product_inequality hm_gt hm_lt hconj hf_meas hH_meas) _
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
            (ENNReal.ofReal (C_rad * (1 + t) ^ (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β)) *
              (ENNReal.ofReal C_H * W)) :=
          mul_le_mul_right (mul_le_mul (hC_rad t ht) hH_bound zero_le zero_le) _
      _ = ENNReal.ofReal (C_tot * (1 + t) ^ (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β)) * W := by
          dsimp only [C_tot]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg (· * W) (congrArg ENNReal.ofReal (by ring))

/-- Helper bounding `‖indicator {‖ξ‖ ≤ r₀} (‖ξ‖^α e^{-(1/2) ‖ξ‖^β t} H(ξ))‖_{L²}` at the `m = 1`
endpoint (`product_inequality_one` + `exists_radial_exp_Lp_bound` at `m = 1`). -/
lemma exists_lowFreq_radial_mult_L2_one {n : ℕ} {σ δ β α : ℝ}
    (h2δ : 2 * δ < σ) (hβ : 0 < β) (hα : -(n : ℝ) < α * 2) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ H : Space n → ℂ,
      AEStronglyMeasurable H volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦
            ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / β * (1 - 1 / 2) - α / β)) *
          eLpNorm H ⊤ volume := by
  have hα' : -(n : ℝ) < α * (2 * (1 : ℝ) / (2 - (1 : ℝ))) := by
    have h2 : (2 * (1 : ℝ) / (2 - (1 : ℝ))) = 2 := by norm_num
    rw [h2]; exact hα
  obtain ⟨C_rad, hC_rad_pos, hC_rad⟩ :=
    exists_radial_exp_Lp_bound (n := n) (m := 1) (β := β) (α := α)
      le_rfl (by norm_num) hβ hα'
  have hr₀_lt1 : lowFreqCutoff σ δ < 1 := lowFreqCutoff_lt_one h2δ
  let C_tot : ℝ := Real.exp (1 / 2 : ℝ) * C_rad
  refine ⟨C_tot, by positivity, fun t ht H hH_meas ↦ ?_⟩
  set f_rad : Space n → ℂ := fun ξ ↦
    (((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) : ℝ) : ℂ))
  have hf_meas : AEStronglyMeasurable f_rad volume := by
    dsimp only [f_rad]; fun_prop
  have hmeas_ind : AEStronglyMeasurable
      ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦
          ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) volume := by
    refine (AEStronglyMeasurable.mul ?_ hH_meas).indicator
      (measurableSet_le measurable_norm measurable_const)
    fun_prop
  have hexp_shift : ∀ ξ : Space n, ‖ξ‖ ≤ lowFreqCutoff σ δ →
      ‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) ≤
        Real.exp (1 / 2 : ℝ) *
          (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by
    intro ξ hξ
    have hξ_le1 : ‖ξ‖ ≤ 1 := hξ.trans hr₀_lt1.le
    have hξβ_le1 : ‖ξ‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg ξ) hξ_le1 hβ.le
    have hpow_eq : -(1 / 2 : ℝ) * ‖ξ‖ ^ β * t =
        (1 / 2 : ℝ) * ‖ξ‖ ^ β + -(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β := by ring
    rw [hpow_eq, Real.exp_add]
    have hexp_le : Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖ξ‖ ^ α * (Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) *
          Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β))
        = Real.exp ((1 / 2 : ℝ) * ‖ξ‖ ^ β) *
            (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by ring
      _ ≤ Real.exp (1 / 2 : ℝ) *
            (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hmono : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦
          ((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
      ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := by
    have h_eq : ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume =
        eLpNorm (Real.exp (1 / 2 : ℝ) • (f_rad * H)) 2 volume := by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
    rw [h_eq]
    refine eLpNorm_mono_eNorm hmeas_ind fun ξ ↦ ?_
    by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
    · simp only [Set.indicator_of_mem hξ, Pi.smul_apply, Pi.mul_apply, eNorm_mul, eNorm_smul,
        Real.eNorm_of_nonneg (Real.exp_pos _).le]
      dsimp only [f_rad]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hexp_shift ξ hξ, norm_nonneg (H ξ)])
    · simp [Set.indicator_of_notMem hξ]
  have hrad := hC_rad t ht
  have h2_eq : (2 * (1 : ℝ) / (2 - (1 : ℝ))) = 2 := by norm_num
  have h1_div : (1 : ℝ) / (1 : ℝ) - 1 / 2 = 1 - 1 / 2 := by norm_num
  rw [h2_eq, ENNReal.ofReal_ofNat, h1_div] at hrad
  calc eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator _) 2 volume
      ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) * eLpNorm (f_rad * H) 2 volume := hmono
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
          (eLpNorm f_rad 2 volume * eLpNorm H ⊤ volume) :=
        mul_le_mul_right (product_inequality_one hf_meas hH_meas) _
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
          (ENNReal.ofReal (C_rad * (1 + t) ^ (-(n : ℝ) / β * (1 - 1 / 2) - α / β)) *
            eLpNorm H ⊤ volume) := by
        gcongr
    _ = ENNReal.ofReal (C_tot * (1 + t) ^ (-(n : ℝ) / β * (1 - 1 / 2) - α / β)) *
          eLpNorm H ⊤ volume := by
        dsimp only [C_tot]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact congrArg (· * eLpNorm H ⊤ volume) (congrArg ENNReal.ofReal (by ring))

/-- Two-term triangle-inequality combiner on `{ξ | ‖ξ‖ ≤ r₀}`: if `F` is dominated almost
everywhere on `{ξ | ‖ξ‖ ≤ r₀}` by
`c₁ |ξ|^{α₁} e^{-(1/2)|ξ|^{β₁}t} H + c₂ |ξ|^{α₂} e^{-(1/2)|ξ|^{β₂}t} H`
and each radial piece has `L²` bound `C_j (1 + t)^{e_j} W` with `e_j ≤ e`, then
`‖indicator {‖ξ‖ ≤ r₀} F‖_{L²} ≤ (c₁ C₁ + c₂ C₂) (1 + t)^e W`. -/
lemma eLpNorm_lowFreq_twoTerm_le {n : ℕ} {σ δ t c₁ c₂ α₁ α₂ β₁ β₂ C₁ C₂ e₁ e₂ e : ℝ}
    (ht : 0 ≤ t) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (he₁ : e₁ ≤ e) (he₂ : e₂ ≤ e)
    {F H : Space n → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hH_meas : AEStronglyMeasurable H volume) (W : ℝ≥0∞)
    (hpt : ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
      ‖F ξ‖ ≤
        (c₁ * (‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t)) +
         c₂ * (‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t))) * ‖H ξ‖)
    (hB₁ : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦
          ((‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
      ENNReal.ofReal (C₁ * (1 + t) ^ e₁) * W)
    (hB₂ : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦
          ((‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t) : ℝ) : ℂ) * H ξ)) 2 volume ≤
      ENNReal.ofReal (C₂ * (1 + t) ^ e₂) * W) :
    eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator F) 2 volume ≤
      ENNReal.ofReal ((c₁ * C₁ + c₂ * C₂) * (1 + t) ^ e) * W := by
  have hmeas_set : MeasurableSet {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ} :=
    measurableSet_le measurable_norm measurable_const
  set M₁ : Space n → ℂ := {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
    (fun ξ ↦
      (((c₁ * (‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t))) : ℝ) : ℂ) * H ξ)
  set M₂ : Space n → ℂ := {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
    (fun ξ ↦
      (((c₂ * (‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t))) : ℝ) : ℂ) * H ξ)
  have hM₁_meas : AEStronglyMeasurable M₁ volume := by
    refine (AEStronglyMeasurable.mul ?_ hH_meas).indicator hmeas_set
    fun_prop
  have hM₂_meas : AEStronglyMeasurable M₂ volume := by
    refine (AEStronglyMeasurable.mul ?_ hH_meas).indicator hmeas_set
    fun_prop
  have hae_le : ∀ᵐ ξ : Space n ∂volume,
      ‖{ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator F ξ‖ₑ ≤ ‖(M₁ + M₂) ξ‖ₑ := by
    filter_upwards [hpt] with ξ hξ_pt
    by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
    · simp only [Set.indicator_of_mem hξ, Pi.add_apply, M₁, M₂]
      have hsum_eq :
          (((c₁ * (‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t))) : ℝ) : ℂ) * H ξ +
          (((c₂ * (‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t))) : ℝ) : ℂ) * H ξ =
          (((c₁ * (‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t)) +
             c₂ * (‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t))) : ℝ) : ℂ) * H ξ := by
        push_cast; ring
      rw [hsum_eq, ← ofReal_norm, eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hξ_pt hξ)
    · simp [Set.indicator_of_notMem hξ, M₁, M₂]
  have hM₁_bound : eLpNorm M₁ 2 volume ≤ ENNReal.ofReal (c₁ * C₁ * (1 + t) ^ e) * W := by
    have hsmul : M₁ = c₁ • {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ α₁ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₁ * t) : ℝ) : ℂ) * H ξ) := by
      ext ξ
      by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
      · simp only [M₁, Set.indicator_of_mem hξ, Pi.smul_apply, Complex.real_smul]; push_cast; ring
      · simp [M₁, Set.indicator_of_notMem hξ]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_of_nonneg hc₁.le]
    have hpow := one_add_rpow_le_of_le ht he₁
    calc ENNReal.ofReal c₁ * eLpNorm _ 2 volume
        ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal (C₁ * (1 + t) ^ e₁) * W) := mul_le_mul_right hB₁ _
      _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal (C₁ * (1 + t) ^ e) * W) := by gcongr
      _ = ENNReal.ofReal (c₁ * C₁ * (1 + t) ^ e) * W := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg (· * W) (congrArg ENNReal.ofReal (by ring))
  have hM₂_bound : eLpNorm M₂ 2 volume ≤ ENNReal.ofReal (c₂ * C₂ * (1 + t) ^ e) * W := by
    have hsmul : M₂ = c₂ • {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ α₂ * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ β₂ * t) : ℝ) : ℂ) * H ξ) := by
      ext ξ
      by_cases hξ : ξ ∈ {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
      · simp only [M₂, Set.indicator_of_mem hξ, Pi.smul_apply, Complex.real_smul]; push_cast; ring
      · simp [M₂, Set.indicator_of_notMem hξ]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_of_nonneg hc₂.le]
    have hpow := one_add_rpow_le_of_le ht he₂
    calc ENNReal.ofReal c₂ * eLpNorm _ 2 volume
        ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal (C₂ * (1 + t) ^ e₂) * W) := mul_le_mul_right hB₂ _
      _ ≤ ENNReal.ofReal c₂ * (ENNReal.ofReal (C₂ * (1 + t) ^ e) * W) := by gcongr
      _ = ENNReal.ofReal (c₂ * C₂ * (1 + t) ^ e) * W := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          exact congrArg (· * W) (congrArg ENNReal.ofReal (by ring))
  calc eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator F) 2 volume
      ≤ eLpNorm (M₁ + M₂) 2 volume := eLpNorm_mono_eNorm_ae (hF_meas.indicator hmeas_set) hae_le
    _ ≤ eLpNorm M₁ 2 volume + eLpNorm M₂ 2 volume := eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (c₁ * C₁ * (1 + t) ^ e) * W +
          ENNReal.ofReal (c₂ * C₂ * (1 + t) ^ e) * W := add_le_add hM₁_bound hM₂_bound
    _ = ENNReal.ofReal ((c₁ * C₁ + c₂ * C₂) * (1 + t) ^ e) * W := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact congrArg (· * W) (congrArg ENNReal.ofReal (by ring))

end LowFrequencyBounds

end Papers.arxiv_2106_12342
