module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Indented Disc (`Δ`-Domain) and Keyhole Hankel Contour

This module defines the indented disc (`deltaDomain ρ R φ`) and constructs the piecewise-`C¹`
keyhole Hankel contour `keyholeContour` together with its domain containment, star-convexity,
winding number (`= 1` around `0`), and ray-integral estimate used in `TransferTheorem.lean` to
prove Theorem 1 (`thm:ApproxNewtonBinomial`, `main.tex:344-360`,
`arXiv:2103.13175`).

## Main definitions

* `deltaDomain ρ R φ` — the indented disc of radius factor `R > 1` and half-angle `φ ∈ (0, π / 2)`
  around a nonzero singularity `ρ ∈ ℂ`.
* `keyholeContour r₁ α₀ δ ε θ` — the four-segment piecewise-`C¹` Hankel keyhole contour on `[0, 4]`.

## Main results

* `mem_deltaDomain_iff_arg`, `isOpen_deltaDomain`, `ball_subset_deltaDomain`,
  `one_sub_div_mem_slitPlane_of_mem_deltaDomain`, `starConvex_zero_deltaDomain_one`.
* `keyholeContour_isPiecewiseC1On`, `keyholeContour_closed`, `keyholeContour_ne_zero`,
  `keyholeContour_windingNumber_zero`, `keyholeContour_mem_deltaDomain`, `ray_integral_bound`,
  `ofReal_mul_exp_I_re`, `ofReal_mul_exp_I_im`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2103_13175

/-- The indented disc (`Δ`-domain) around a nonzero singularity `ρ : ℂ` with radius factor `R > 1`
and half-angle `φ ∈ (0, π / 2)`, defined as the set of `z ∈ ℂ` with `‖z‖ < R * ‖ρ‖` lying outside
the closed wedge `|arg(z / ρ - 1)| ≤ φ` (equivalently `(z / ρ - 1).re < cos φ * ‖z / ρ - 1‖`). -/
public def deltaDomain (ρ : ℂ) (R φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R * ‖ρ‖ ∧ (z / ρ - 1).re < Real.cos φ * ‖z / ρ - 1‖}

/-- Membership characterization for `deltaDomain ρ R φ`. -/
public theorem mem_deltaDomain_iff {ρ : ℂ} {R φ : ℝ} {z : ℂ} :
    z ∈ deltaDomain ρ R φ ↔
      ‖z‖ < R * ‖ρ‖ ∧ (z / ρ - 1).re < Real.cos φ * ‖z / ρ - 1‖ :=
  Iff.rfl

/-- Real part of `exp (I * x)` for real `x`. -/
public lemma exp_I_mul_ofReal_re (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Imaginary part of `exp (I * x)` for real `x`. -/
public lemma exp_I_mul_ofReal_im (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- Real part of `exp (-(I * x))` for real `x`. -/
public lemma exp_neg_I_mul_ofReal_re (x : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ)))).re = Real.cos x := by
  rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    exp_I_mul_ofReal_re, Real.cos_neg]

/-- Norm of `exp (-(I * x))` for real `x`. -/
public lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-(Complex.I * (x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (-x)

/-- Real part of `(r : ℂ) * exp (I * x)` for real `r, x`. -/
public lemma ofReal_mul_exp_I_re (r x : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))).re = r * Real.cos x := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_I_mul_ofReal_re, zero_mul, sub_zero]

/-- Imaginary part of `(r : ℂ) * exp (I * x)` for real `r, x`. -/
public lemma ofReal_mul_exp_I_im (r x : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))).im = r * Real.sin x := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_mul_ofReal_im, zero_mul, add_zero]

/-- Real part of `(r : ℂ) * exp (-(I * x))` for real `r, x`. -/
public lemma ofReal_mul_exp_neg_I_re (r x : ℝ) :
    ((r : ℂ) * Complex.exp (-(Complex.I * (x : ℂ)))).re = r * Real.cos x := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_neg_I_mul_ofReal_re, zero_mul,
    sub_zero]

private lemma contDiff_ofReal_affine (a b : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ((a + b * t : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma contDiff_exp_I_affine (r a b : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * ((a + b * t : ℝ) : ℂ))) := by
  have hexp : ContDiff ℝ 1 (Complex.exp : ℂ → ℂ) :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := (1 : ℕ))).restrict_scalars ℝ
  exact contDiff_const.mul (hexp.comp (contDiff_const.mul (contDiff_ofReal_affine a b)))

private lemma contDiff_line_complex (c d : ℝ) (v : ℂ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (1 : ℂ) + ((c + d * t : ℝ) : ℂ) * v) :=
  contDiff_const.add ((contDiff_ofReal_affine c d).mul contDiff_const)

/-- Characterization of `deltaDomain ρ R φ` in terms of the complex argument `|(z / ρ - 1).arg|`,
matching Flajolet–Sedgewick's indented disc definition. -/
public theorem mem_deltaDomain_iff_arg {ρ : ℂ} {R φ : ℝ} (hρ : ρ ≠ 0) (hφ0 : 0 < φ)
    (hφ : φ < Real.pi / 2) {z : ℂ} :
    z ∈ deltaDomain ρ R φ ↔ ‖z‖ < R * ‖ρ‖ ∧ z ≠ ρ ∧ φ < |(z / ρ - 1).arg| := by
  constructor
  · rintro ⟨hnorm, hre⟩
    have hne : z / ρ - 1 ≠ 0 := by
      intro h0
      rw [h0] at hre
      simp at hre
    have hzρ : z ≠ ρ := by
      intro hz
      apply hne
      simp [hz, div_self hρ]
    refine ⟨hnorm, hzρ, ?_⟩
    have hcos_arg : Real.cos (z / ρ - 1).arg = (z / ρ - 1).re / ‖z / ρ - 1‖ :=
      Complex.cos_arg hne
    have hnorm_pos : 0 < ‖z / ρ - 1‖ := norm_pos_iff.mpr hne
    have hcos_lt : Real.cos |(z / ρ - 1).arg| < Real.cos φ := by
      rw [Real.cos_abs, hcos_arg, div_lt_iff₀ hnorm_pos]
      simpa [mul_comm] using hre
    by_contra hle
    push Not at hle
    have hmem₁ : |(z / ρ - 1).arg| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_arg_le_pi _⟩
    have hmem₂ : φ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hφ0, by linarith⟩
    exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn hmem₁ hmem₂ hle) hcos_lt
  · rintro ⟨hnorm, hzρ, harg⟩
    refine ⟨hnorm, ?_⟩
    have hne : z / ρ - 1 ≠ 0 := by
      intro h0
      apply hzρ
      have h1 : z / ρ = 1 := sub_eq_zero.mp h0
      exact (div_eq_one_iff_eq hρ).mp h1
    have hnorm_pos : 0 < ‖z / ρ - 1‖ := norm_pos_iff.mpr hne
    have hcos_arg : Real.cos (z / ρ - 1).arg = (z / ρ - 1).re / ‖z / ρ - 1‖ :=
      Complex.cos_arg hne
    have hmem₁ : φ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hφ0, by linarith⟩
    have hmem₂ : |(z / ρ - 1).arg| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_arg_le_pi _⟩
    have hcos_lt : Real.cos |(z / ρ - 1).arg| < Real.cos φ :=
      Real.strictAntiOn_cos hmem₁ hmem₂ harg
    rw [Real.cos_abs, hcos_arg, div_lt_iff₀ hnorm_pos] at hcos_lt
    simpa [mul_comm] using hcos_lt

/-- `deltaDomain ρ R φ` is an open subset of `ℂ`. -/
public theorem isOpen_deltaDomain (ρ : ℂ) (R φ : ℝ) : IsOpen (deltaDomain ρ R φ) := by
  change IsOpen ({z : ℂ | ‖z‖ < R * ‖ρ‖} ∩
    {z : ℂ | (z / ρ - 1).re < Real.cos φ * ‖z / ρ - 1‖})
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt (f := fun z : ℂ ↦ ‖z‖) (g := fun _ : ℂ ↦ R * ‖ρ‖)
      continuous_norm continuous_const
  · exact isOpen_lt
      (f := fun z : ℂ ↦ (z / ρ - 1).re)
      (g := fun z : ℂ ↦ Real.cos φ * ‖z / ρ - 1‖)
      (Complex.continuous_re.comp ((continuous_id.div_const ρ).sub continuous_const))
      (continuous_const.mul
        (continuous_norm.comp ((continuous_id.div_const ρ).sub continuous_const)))

/-- `deltaDomain ρ R φ` contains the open ball `Metric.ball 0 ‖ρ‖` whenever `1 < R` and
`0 < φ < π / 2`. -/
public theorem ball_subset_deltaDomain {ρ : ℂ} {R φ : ℝ} (hρ : ρ ≠ 0) (hR : 1 < R)
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    Metric.ball 0 ‖ρ‖ ⊆ deltaDomain ρ R φ := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  refine ⟨lt_trans hz (by nlinarith), ?_⟩
  have hdiv : ‖z / ρ‖ < 1 := by
    rw [norm_div, div_lt_one hρ_pos]
    exact hz
  have hre : (z / ρ - 1).re < 0 := by
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm (z / ρ)]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ⟩
  exact lt_of_lt_of_le hre (mul_nonneg (le_of_lt hcos) (norm_nonneg _))

/-- For every `z ∈ deltaDomain ρ R φ`, `1 - z / ρ ∈ Complex.slitPlane`. -/
public theorem one_sub_div_mem_slitPlane_of_mem_deltaDomain {ρ : ℂ} {R φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) {z : ℂ} (hz : z ∈ deltaDomain ρ R φ) :
    1 - z / ρ ∈ Complex.slitPlane := by
  have hcos_lt : Real.cos φ < 1 := by
    have h1 : Real.cos φ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨le_of_lt hφ0, by linarith⟩ hφ0
    simpa using h1
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre_le, him_eq⟩ := h
  have hw_im : (z / ρ - 1).im = 0 := by
    have : (1 - z / ρ).im = -(z / ρ - 1).im := by simp
    linarith
  have hw_re : 0 ≤ (z / ρ - 1).re := by
    have : (1 - z / ρ).re = -(z / ρ - 1).re := by simp
    linarith
  have hw_norm : ‖z / ρ - 1‖ = (z / ρ - 1).re := by
    rw [Complex.norm_def, Complex.normSq_apply, hw_im, mul_zero, add_zero,
      Real.sqrt_mul_self hw_re]
  have hlt := hz.2
  rw [hw_norm] at hlt
  have hle : Real.cos φ * (z / ρ - 1).re ≤ (z / ρ - 1).re :=
    mul_le_of_le_one_left hw_re (le_of_lt hcos_lt)
  linarith

/-- Scaling equivalence between `deltaDomain ρ R φ` and `deltaDomain 1 R φ`. -/
public theorem mul_mem_deltaDomain_iff {ρ : ℂ} {R φ : ℝ} (hρ : ρ ≠ 0) {w : ℂ} :
    ρ * w ∈ deltaDomain ρ R φ ↔ w ∈ deltaDomain 1 R φ := by
  simp only [deltaDomain, Set.mem_ofPred_eq, norm_mul, norm_one, mul_one,
    mul_div_cancel_left₀ _ hρ, div_one]
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, h2⟩

/-- `deltaDomain 1 R φ` is star-convex around `0` whenever `0 < φ < π / 2`. -/
public theorem starConvex_zero_deltaDomain_one {R φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    StarConvex ℝ 0 (deltaDomain 1 R φ) := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, Complex.real_smul]
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ⟩
  have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hb_le : b ≤ 1 := by linarith
  have hnorm : ‖(b : ℂ) * z‖ < R * ‖(1 : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    have hz_norm : ‖z‖ < R := by simpa using hz.1
    calc b * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < R := hz_norm
      _ = R * ‖(1 : ℂ)‖ := by simp
  refine ⟨hnorm, ?_⟩
  simp only [div_one] at hz ⊢
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Complex.ofReal_zero, zero_mul, zero_sub, neg_re, one_re, norm_neg, norm_one, mul_one]
    linarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hre_bz : ((b : ℂ) * z - 1).re = b * (z - 1).re - a := by
      have : (b : ℂ) * z - 1 = (b : ℂ) * (z - 1) - (a : ℂ) := by
        linear_combination habC
      rw [this]
      simp
    have htri : b * ‖z - 1‖ ≤ ‖(b : ℂ) * z - 1‖ + a := by
      have heq : (b : ℂ) * (z - 1) = ((b : ℂ) * z - 1) + (a : ℂ) := by
        linear_combination -habC
      have h1 : ‖(b : ℂ) * (z - 1)‖ ≤ ‖(b : ℂ) * z - 1‖ + ‖(a : ℂ)‖ := by
        rw [heq]
        exact norm_add_le _ _
      simpa [norm_mul, abs_of_nonneg hb, abs_of_nonneg ha] using h1
    have hmul : b * (z - 1).re < Real.cos φ * (b * ‖z - 1‖) := by
      have hlt := mul_lt_mul_of_pos_left hz.2 hb_pos
      simp only [div_one] at hlt
      linarith
    have h2 : Real.cos φ * (b * ‖z - 1‖) ≤ Real.cos φ * ‖(b : ℂ) * z - 1‖ + a := by
      calc Real.cos φ * (b * ‖z - 1‖)
          ≤ Real.cos φ * (‖(b : ℂ) * z - 1‖ + a) :=
            mul_le_mul_of_nonneg_left htri (le_of_lt hcos_pos)
        _ = Real.cos φ * ‖(b : ℂ) * z - 1‖ + Real.cos φ * a := mul_add _ _ _
        _ ≤ Real.cos φ * ‖(b : ℂ) * z - 1‖ + 1 * a := by gcongr
        _ = Real.cos φ * ‖(b : ℂ) * z - 1‖ + a := by ring
    linarith

/-- Lower bound `1 + s cos θ ≤ ‖1 + s exp (I * θ)‖` for `s ≥ 0` and `cos θ ≥ 0`. -/
public lemma norm_one_add_mul_exp_ge {s θ : ℝ} (hs : 0 ≤ s) (hcos : 0 ≤ Real.cos θ) :
    1 + s * Real.cos θ ≤ ‖(1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have h1 : 0 ≤ 1 + s * Real.cos θ := by positivity
  rw [← Real.sqrt_sq h1, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  have hre : ((1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 1 + s * Real.cos θ := by
    rw [Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re]
  have him : ((1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = s * Real.sin θ := by
    rw [Complex.add_im, Complex.one_im, zero_add, ofReal_mul_exp_I_im]
  rw [hre, him]
  nlinarith [sq_nonneg (s * Real.sin θ)]

/-- Lower bound `1 + s cos θ ≤ ‖1 + s exp (-(I * θ))‖` for `s ≥ 0` and `cos θ ≥ 0`. -/
public lemma norm_one_add_mul_exp_neg_ge {s θ : ℝ} (hs : 0 ≤ s) (hcos : 0 ≤ Real.cos θ) :
    1 + s * Real.cos θ ≤ ‖(1 : ℂ) + (s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖ := by
  have h := norm_one_add_mul_exp_ge hs (θ := -θ) (by simpa [Real.cos_neg] using hcos)
  simpa [Real.cos_neg, mul_neg] using h

private lemma descFactorial_ge_half_pow {n m : ℕ} (hn : 2 * m ≤ n) :
    ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range]
  push_cast
  have hle : ∀ i ∈ Finset.range m, (n : ℝ) / 2 ≤ ((n - i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsub : i ≤ n := by omega
    rw [Nat.cast_sub hsub]
    have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hi
    have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprod : ((n : ℝ) / 2) ^ m = ∏ _i ∈ Finset.range m, ((n : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hprod]
  gcongr with i hi
  exact hle i hi

private lemma one_add_pow_ge_const_mul {x : ℝ} (hx : 0 ≤ x) {n m : ℕ} (hn : 2 * m ≤ n) :
    ((n : ℝ) * x) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ (1 + x) ^ n := by
  have hbinom : (n.choose m : ℝ) * x ^ m ≤ (1 + x) ^ n := by
    have hsum : (1 + x) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k := by
      rw [add_comm, add_pow]
      congr 1; ext k; ring
    rw [hsum]
    exact Finset.single_le_sum (f := fun k ↦ (n.choose k : ℝ) * x ^ k)
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hch : (n.choose m : ℝ) = (n.descFactorial m : ℝ) / (m.factorial : ℝ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact Nat.cast_div (Nat.factorial_dvd_descFactorial n m)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hdesc := descFactorial_ge_half_pow hn
  have hmfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  calc ((n : ℝ) * x) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))
      = (((n : ℝ) / 2) ^ m / (m.factorial : ℝ)) * x ^ m := by
        rw [mul_pow, div_pow]; ring
    _ ≤ ((n.descFactorial m : ℝ) / (m.factorial : ℝ)) * x ^ m := by gcongr
    _ = (n.choose m : ℝ) * x ^ m := by rw [hch]
    _ ≤ (1 + x) ^ n := hbinom

/-- Core ray-integral estimate: for any real exponent `σ`, `c > 0`, and `η > 0`,
`∫ t in (1/n)..η, t^σ / (1 + t c)^(n+1) ≤ K * n^(-σ - 1)` for all sufficiently large `n`. -/
public lemma ray_integral_bound (σ : ℝ) {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∫ t in ((n : ℝ)⁻¹)..η, t ^ σ / (1 + t * c) ^ (n + 1) ≤ K * (n : ℝ) ^ (-σ - 1) := by
  let m : ℕ := max 2 (Nat.ceil σ + 2)
  have hm_ge : (σ : ℝ) + 2 ≤ (m : ℝ) := by
    have h1 : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
    have h2 : Nat.ceil σ + 2 ≤ m := le_max_right _ _
    have h3 : ((Nat.ceil σ + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hm_sub : 1 ≤ (m : ℝ) - σ - 1 := by linarith
  let K : ℝ := ((2 : ℝ) ^ m * (m.factorial : ℝ)) / (c ^ m * ((m : ℝ) - σ - 1))
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, hK_nonneg, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt η⁻¹
  filter_upwards [eventually_ge_atTop (max (2 * m) (max 1 N₀))] with n hn
  have hn2m : 2 * m ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le_η : (n : ℝ)⁻¹ ≤ η := by
    rw [inv_le_comm₀ hn_pos hη]
    have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₀
    linarith
  have h_le : ∀ t ∈ Set.Icc ((n : ℝ)⁻¹) η,
      t ^ σ / (1 + t * c) ^ (n + 1) ≤
        (((2 : ℝ) ^ m * (m.factorial : ℝ)) / c ^ m) * (n : ℝ) ^ (-(m : ℝ)) * t ^ (σ - (m : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hn_pos) ht.1
    have htc : 0 ≤ t * c := by positivity
    have h1tc : 1 ≤ 1 + t * c := by linarith
    have hpow1 : (1 + t * c) ^ n ≤ (1 + t * c) ^ (n + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) h1tc
    have hpow2 := one_add_pow_ge_const_mul htc hn2m
    have hlow_pos : 0 < ((n : ℝ) * (t * c)) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
      positivity
    have hpow_le : ((n : ℝ) * (t * c)) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤
        (1 + t * c) ^ (n + 1) := le_trans hpow2 hpow1
    have hdiv_le : t ^ σ / (1 + t * c) ^ (n + 1) ≤
        t ^ σ / (((n : ℝ) * (t * c)) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt ht_pos) σ) hlow_pos hpow_le
    refine le_trans hdiv_le (le_of_eq ?_)
    rw [Real.rpow_sub ht_pos, Real.rpow_neg (le_of_lt hn_pos),
      Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_pow]
    field_simp
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ t ^ σ / (1 + t * c) ^ (n + 1))
      volume ((n : ℝ)⁻¹) η := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hinv_le_η]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id
        (fun t ht ↦ Or.inl (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hn_pos) ht.1)))
    · exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow _
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hn_pos) ht.1
      exact ne_of_gt (by positivity)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (((2 : ℝ) ^ m * (m.factorial : ℝ)) / c ^ m) * (n : ℝ) ^ (-(m : ℝ)) *
        t ^ (σ - (m : ℝ))) volume ((n : ℝ)⁻¹) η := by
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hinv_le_η]
    exact ContinuousOn.rpow_const continuousOn_id
      (fun t ht ↦ Or.inl (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hn_pos) ht.1)))
  have hmono := intervalIntegral.integral_mono_on hinv_le_η hint_lhs hint_rhs h_le
  have hrpow_int : ∫ t in ((n : ℝ)⁻¹)..η, t ^ (σ - (m : ℝ)) =
      (η ^ (σ - (m : ℝ) + 1) - ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1)) / (σ - (m : ℝ) + 1) := by
    apply integral_rpow
    right
    refine ⟨by linarith, ?_⟩
    rw [Set.uIcc_of_le hinv_le_η]
    intro h0
    linarith [inv_pos.mpr hn_pos, h0.1]
  rw [intervalIntegral.integral_const_mul, hrpow_int] at hmono
  have hden_neg : σ - (m : ℝ) + 1 < 0 := by linarith
  have hnum_le : (η ^ (σ - (m : ℝ) + 1) - ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1)) / (σ - (m : ℝ) + 1) ≤
      ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1) / ((m : ℝ) - σ - 1) := by
    have hη_nonneg : 0 ≤ η ^ (σ - (m : ℝ) + 1) := Real.rpow_nonneg (le_of_lt hη) _
    have h1 : (η ^ (σ - (m : ℝ) + 1) - ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1)) / (σ - (m : ℝ) + 1) =
        (((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1) - η ^ (σ - (m : ℝ) + 1)) / ((m : ℝ) - σ - 1) := by
      have hne : σ - (m : ℝ) + 1 ≠ 0 := ne_of_lt hden_neg
      have hne' : (m : ℝ) - σ - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hinv_pow : ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1) = (n : ℝ) ^ ((m : ℝ) - σ - 1) := by
    rw [Real.inv_rpow (le_of_lt hn_pos), ← Real.rpow_neg (le_of_lt hn_pos)]
    congr 1; ring
  have hcomb : (n : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ ((m : ℝ) - σ - 1) = (n : ℝ) ^ (-σ - 1) := by
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  calc ∫ t in ((n : ℝ)⁻¹)..η, t ^ σ / (1 + t * c) ^ (n + 1)
      ≤ (((2 : ℝ) ^ m * (m.factorial : ℝ)) / c ^ m) * (n : ℝ) ^ (-(m : ℝ)) *
          ((η ^ (σ - (m : ℝ) + 1) - ((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1)) / (σ - (m : ℝ) + 1)) := hmono
    _ ≤ (((2 : ℝ) ^ m * (m.factorial : ℝ)) / c ^ m) * (n : ℝ) ^ (-(m : ℝ)) *
          (((n : ℝ)⁻¹) ^ (σ - (m : ℝ) + 1) / ((m : ℝ) - σ - 1)) := by
        gcongr
    _ = K * ((n : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ ((m : ℝ) - σ - 1)) := by
        rw [hinv_pow]; simp only [K]
        have hc0 : c ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hc)
        have hms0 : (m : ℝ) - σ - 1 ≠ 0 := by linarith
        field_simp [hc0, hms0]
    _ = K * (n : ℝ) ^ (-σ - 1) := by rw [hcomb]

/-- Keyhole Hankel contour parametrization on `[0, 4]` for the `o`-transfer proof. -/
public noncomputable def keyholeContour (r₁ α₀ δ ε θ : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 then
    (r₁ : ℂ) * Complex.exp (Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * t : ℝ) : ℂ))
  else if t ≤ 2 then
    1 + (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
  else if t ≤ 3 then
    1 + (ε : ℂ) * Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))
  else
    1 + (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Complementary small loop on `[0, 4]` lying in `{z | 0 < z.re}` whose winding number around `0`
is `0` and whose sum with `keyholeContour` equals the full circle of radius `r₁`. -/
private noncomputable def keyholeComplement (r₁ α₀ δ ε θ : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 then
    (r₁ : ℂ) * Complex.exp (Complex.I * ((-α₀ + 2 * α₀ * t : ℝ) : ℂ))
  else if t ≤ 2 then
    1 + (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  else if t ≤ 3 then
    1 + (ε : ℂ) *
      Complex.exp (Complex.I * ((θ - 2 * Real.pi + (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))
  else
    1 + (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))

private lemma exp_I_two_pi_sub (a : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - a : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * (a : ℂ))) := by
  have h1 : Complex.I * ((2 * Real.pi - a : ℝ) : ℂ) =
      -(Complex.I * (a : ℂ)) + (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_I_sub_two_pi (a : ℝ) :
    Complex.exp (Complex.I * ((a - 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (a : ℂ)) := by
  have h1 : Complex.I * ((a - 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (a : ℂ) - (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private lemma conj_pt {r₁ α₀ δ θ : ℝ}
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    (r₁ : ℂ) * Complex.exp (-(Complex.I * (α₀ : ℂ))) =
      1 + (δ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
  have hconj := congr_arg (starRingEnd ℂ) hpt
  simp only [map_mul, map_add, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, neg_mul] at hconj
  exact hconj

/-- Evaluation of `keyholeContour` on segment 1 (`t ≤ 1`). -/
public lemma keyholeContour_seg1 {r₁ α₀ δ ε θ t : ℝ} (ht : t ≤ 1) :
    keyholeContour r₁ α₀ δ ε θ t =
      (r₁ : ℂ) * Complex.exp (Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * t : ℝ) : ℂ)) := by
  simp only [keyholeContour, ht, ↓reduceIte]

/-- Evaluation of `keyholeContour` on segment 2 (`1 < t ≤ 2`). -/
public lemma keyholeContour_seg2 {r₁ α₀ δ ε θ t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) :
    keyholeContour r₁ α₀ δ ε θ t =
      1 + (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
  simp only [keyholeContour, not_le.mpr ht1, ht2, ↓reduceIte]

/-- Evaluation of `keyholeContour` on segment 3 (`2 < t ≤ 3`). -/
public lemma keyholeContour_seg3 {r₁ α₀ δ ε θ t : ℝ} (ht2 : 2 < t) (ht3 : t ≤ 3) :
    keyholeContour r₁ α₀ δ ε θ t =
      1 + (ε : ℂ) * Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ)) := by
  simp only [keyholeContour, show ¬(t ≤ 1) by linarith, not_le.mpr ht2, ht3, ↓reduceIte]

/-- Evaluation of `keyholeContour` on segment 4 (`3 < t`). -/
public lemma keyholeContour_seg4 {r₁ α₀ δ ε θ t : ℝ} (ht3 : 3 < t) :
    keyholeContour r₁ α₀ δ ε θ t =
      1 + (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  simp only [keyholeContour, show ¬(t ≤ 1) by linarith, show ¬(t ≤ 2) by linarith,
    not_le.mpr ht3, ↓reduceIte]

/-- `keyholeContour` is piecewise `C¹` on `[0, 4]`. -/
public lemma keyholeContour_isPiecewiseC1On {r₁ α₀ δ ε θ : ℝ}
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    TauCeti.IsPiecewiseC1On (keyholeContour r₁ α₀ δ ε θ) 0 4 := by
  have hpt_neg := conj_pt hpt
  have h1 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (r₁ : ℂ) *
        Complex.exp (Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * t : ℝ) : ℂ))) 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_exp_I_affine r₁ α₀ (2 * Real.pi - 2 * α₀)).contDiffOn
  have h2 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) +
        (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) 1 2 := by
    have hc := contDiff_line_complex (2 * δ - ε) (ε - δ) (Complex.exp (-(Complex.I * (θ : ℂ))))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 2; push_cast; ring
  have h3 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) + (ε : ℂ) *
        Complex.exp (Complex.I * ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))) 2 3 := by
    have hc : ContDiff ℝ 1 (fun t : ℝ ↦ (1 : ℂ) + (ε : ℂ) *
        Complex.exp (Complex.I *
          (((4 * Real.pi - 5 * θ) + (-(2 * Real.pi - 2 * θ)) * t : ℝ) : ℂ))) :=
      contDiff_const.add (contDiff_exp_I_affine ε (4 * Real.pi - 5 * θ) (-(2 * Real.pi - 2 * θ)))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 3; push_cast; ring
  have h4 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) +
        (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) 3 4 := by
    have hc := contDiff_line_complex (4 * ε - 3 * δ) (δ - ε) (Complex.exp (Complex.I * (θ : ℂ)))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 2; push_cast; ring
  have h34 := h3.if_le h4 (by norm_num) (by norm_num) (by
    have h4v : (4 - (3 : ℝ)) * ε + (3 - 3) * δ = ε := by ring
    have h3v : -θ - (2 * Real.pi - 2 * θ) * ((3 : ℝ) - 2) = θ - 2 * Real.pi := by ring
    rw [h4v, h3v, exp_I_sub_two_pi])
  have h234 := h2.if_le h34 (by norm_num) (by norm_num) (by
    simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
    have h2v : (2 - (2 : ℝ)) * δ + (2 - 1) * ε = ε := by ring
    have h3v : -θ - (2 * Real.pi - 2 * θ) * ((2 : ℝ) - 2) = -θ := by ring
    rw [h2v, h3v]
    congr 1; congr 1; congr 1; push_cast; ring)
  have h1234 := h1.if_le h234 (by norm_num) (by norm_num) (by
    simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    have h1v : α₀ + (2 * Real.pi - 2 * α₀) * (1 : ℝ) = 2 * Real.pi - α₀ := by ring
    have h2v : (2 - (1 : ℝ)) * δ + (1 - 1) * ε = δ := by ring
    rw [h1v, h2v, exp_I_two_pi_sub, hpt_neg])
  exact h1234.congr fun t _ ↦ rfl

private lemma keyholeComplement_isPiecewiseC1On {r₁ α₀ δ ε θ : ℝ}
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    TauCeti.IsPiecewiseC1On (keyholeComplement r₁ α₀ δ ε θ) 0 4 := by
  have h1 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (r₁ : ℂ) * Complex.exp (Complex.I * ((-α₀ + 2 * α₀ * t : ℝ) : ℂ))) 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_exp_I_affine r₁ (-α₀) (2 * α₀)).contDiffOn
  have h2 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) +
        (((2 - t) * δ + (t - 1) * ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) 1 2 := by
    have hc := contDiff_line_complex (2 * δ - ε) (ε - δ) (Complex.exp (Complex.I * (θ : ℂ)))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 2; push_cast; ring
  have h3 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) + (ε : ℂ) *
        Complex.exp (Complex.I * ((θ - 2 * Real.pi + (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ)))
      2 3 := by
    have hc : ContDiff ℝ 1 (fun t : ℝ ↦ (1 : ℂ) + (ε : ℂ) *
        Complex.exp (Complex.I *
          (((5 * θ - 6 * Real.pi) + (2 * Real.pi - 2 * θ) * t : ℝ) : ℂ))) :=
      contDiff_const.add (contDiff_exp_I_affine ε (5 * θ - 6 * Real.pi) (2 * Real.pi - 2 * θ))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 3; push_cast; ring
  have h4 : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (1 : ℂ) +
        (((4 - t) * ε + (t - 3) * δ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) 3 4 := by
    have hc := contDiff_line_complex (4 * ε - 3 * δ) (δ - ε) (Complex.exp (-(Complex.I * (θ : ℂ))))
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn hc.contDiffOn).congr fun t _ ↦ ?_
    congr 2; push_cast; ring
  have h34 := h3.if_le h4 (by norm_num) (by norm_num) (by
    have h3v : θ - 2 * Real.pi + (2 * Real.pi - 2 * θ) * ((3 : ℝ) - 2) = -θ := by ring
    have h4v : (4 - (3 : ℝ)) * ε + (3 - 3) * δ = ε := by ring
    rw [h3v, h4v]
    congr 1; congr 1; congr 1; push_cast; ring)
  have h234 := h2.if_le h34 (by norm_num) (by norm_num) (by
    simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
    have h2v : (2 - (2 : ℝ)) * δ + (2 - 1) * ε = ε := by ring
    have h3v : θ - 2 * Real.pi + (2 * Real.pi - 2 * θ) * ((2 : ℝ) - 2) = θ - 2 * Real.pi := by ring
    rw [h2v, h3v, exp_I_sub_two_pi])
  have h1234 := h1.if_le h234 (by norm_num) (by norm_num) (by
    simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    have h1v : -α₀ + 2 * α₀ * (1 : ℝ) = α₀ := by ring
    have h2v : (2 - (1 : ℝ)) * δ + (1 - 1) * ε = δ := by ring
    rw [h1v, h2v, hpt])
  exact h1234.congr fun t _ ↦ rfl

/-- `keyholeContour` is closed (`γ 0 = γ 4`). -/
public lemma keyholeContour_closed {r₁ α₀ δ ε θ : ℝ}
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    keyholeContour r₁ α₀ δ ε θ 0 = keyholeContour r₁ α₀ δ ε θ 4 := by
  simp only [keyholeContour, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
    show ¬((4 : ℝ) ≤ 1) by norm_num, show ¬((4 : ℝ) ≤ 2) by norm_num,
    show ¬((4 : ℝ) ≤ 3) by norm_num]
  have h0 : α₀ + (2 * Real.pi - 2 * α₀) * (0 : ℝ) = α₀ := by ring
  have h4 : (4 - (4 : ℝ)) * ε + (4 - 3) * δ = δ := by ring
  rw [h0, h4, hpt]

private lemma keyholeComplement_closed {r₁ α₀ δ ε θ : ℝ}
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    keyholeComplement r₁ α₀ δ ε θ 0 = keyholeComplement r₁ α₀ δ ε θ 4 := by
  have hpt_neg := conj_pt hpt
  simp only [keyholeComplement, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
    show ¬((4 : ℝ) ≤ 1) by norm_num, show ¬((4 : ℝ) ≤ 2) by norm_num,
    show ¬((4 : ℝ) ≤ 3) by norm_num]
  have h0 : -α₀ + 2 * α₀ * (0 : ℝ) = -α₀ := by ring
  have h4 : (4 - (4 : ℝ)) * ε + (4 - 3) * δ = δ := by ring
  rw [h0, h4, show Complex.I * ((-α₀ : ℝ) : ℂ) = -(Complex.I * (α₀ : ℂ)) by push_cast; ring,
    hpt_neg]

private lemma integral_deriv_div_self_rev {γ : ℝ → ℂ} {a b c : ℝ} :
    (∫ t in a..b, (γ t)⁻¹ * deriv γ t) +
      (∫ t in (c - b)..(c - a), (γ (c - t))⁻¹ * deriv (fun s ↦ γ (c - s)) t) = 0 := by
  have hderiv : ∀ t, deriv (fun s ↦ γ (c - s)) t = -deriv γ (c - t) := by
    intro t
    simpa using deriv_comp_const_sub (f := γ) c t
  simp_rw [hderiv, mul_neg, intervalIntegral.integral_neg]
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ (γ t)⁻¹ * deriv γ t) c
    (a := c - b) (b := c - a)
  simp only [sub_sub_cancel] at hsub
  rw [hsub]
  ring

/-- `keyholeContour` avoids the origin `0`. -/
public lemma keyholeContour_ne_zero {r₁ α₀ δ ε θ : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε_le : ε ≤ δ)
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) {t : ℝ} :
    keyholeContour r₁ α₀ δ ε θ t ≠ 0 := by
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  simp only [keyholeContour]
  split_ifs with h1 h2 h3
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr₁)) (Complex.exp_ne_zero _)
  · have hs : 0 ≤ (2 - t) * δ + (t - 1) * ε := by nlinarith
    intro h0
    have hge := norm_one_add_mul_exp_neg_ge hs (le_of_lt hcosθ)
    rw [h0, norm_zero] at hge
    nlinarith
  · intro h0
    have hre : (1 + (ε : ℂ) * Complex.exp (Complex.I *
        ((-θ - (2 * Real.pi - 2 * θ) * (t - 2) : ℝ) : ℂ))).re =
        1 + ε * Real.cos (-θ - (2 * Real.pi - 2 * θ) * (t - 2)) := by
      rw [Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re]
    have hre0 := congr_arg Complex.re h0
    rw [hre, zero_re] at hre0
    nlinarith [Real.neg_one_le_cos (-θ - (2 * Real.pi - 2 * θ) * (t - 2))]
  · have hs : 0 ≤ (4 - t) * ε + (t - 3) * δ := by nlinarith
    intro h0
    have hge := norm_one_add_mul_exp_ge hs (le_of_lt hcosθ)
    rw [h0, norm_zero] at hge
    nlinarith

/-- The winding number of `keyholeContour` around the origin is `1`. -/
public lemma keyholeContour_windingNumber_zero {r₁ α₀ δ ε θ : ℝ}
    (hr₁ : 0 < r₁) (hα₀0 : 0 < α₀) (hα₀ : α₀ < Real.pi / 2)
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε_le : ε ≤ δ)
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2)
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :
    TauCeti.Contour.windingNumber (keyholeContour r₁ α₀ δ ε θ) 0 4 0 = 1 := by
  set γ := keyholeContour r₁ α₀ δ ε θ
  set L := keyholeComplement r₁ α₀ δ ε θ
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hcosα : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα₀⟩
  have hγC1 : TauCeti.IsPiecewiseC1On γ 0 4 := keyholeContour_isPiecewiseC1On hpt
  have hLC1 : TauCeti.IsPiecewiseC1On L 0 4 := keyholeComplement_isPiecewiseC1On hpt
  have hL_re_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 4, 0 < (L t).re := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
    simp only [L, keyholeComplement]
    split_ifs with h1 h2 h3
    · have ha_lo : -α₀ ≤ -α₀ + 2 * α₀ * t := by nlinarith [ht.1]
      have ha_hi : -α₀ + 2 * α₀ * t ≤ α₀ := by nlinarith
      have hca : Real.cos α₀ ≤ Real.cos (-α₀ + 2 * α₀ * t) := by
        rw [← Real.cos_abs (-α₀ + 2 * α₀ * t)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [abs_le.mpr ⟨ha_lo, ha_hi⟩]⟩
          ⟨le_of_lt hα₀0, by linarith⟩
          (abs_le.mpr ⟨ha_lo, ha_hi⟩)
      rw [ofReal_mul_exp_I_re]
      nlinarith
    · have hs : 0 ≤ (2 - t) * δ + (t - 1) * ε := by nlinarith
      rw [Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re]
      nlinarith
    · rw [Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re]
      nlinarith [Real.neg_one_le_cos (θ - 2 * Real.pi + (2 * Real.pi - 2 * θ) * (t - 2))]
    · have hs : 0 ≤ (4 - t) * ε + (t - 3) * δ := by nlinarith
      rw [Complex.add_re, Complex.one_re, ofReal_mul_exp_neg_I_re]
      nlinarith
  have hL_wind : TauCeti.Contour.windingNumber L 0 4 0 = 0 := by
    have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · nlinarith
    exact TauCeti.Contour.windingNumber_eq_zero_of_starConvex
      (hconv.starConvex (show (1 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp))
      hLC1 (keyholeComplement_closed hpt) hL_re_pos (by simp)
  have hγ_ne : ∀ t ∈ Set.uIcc (0 : ℝ) 4, γ t ≠ 0 :=
    fun _ _ ↦ keyholeContour_ne_zero hr₁ hδ hε0 hε1 hε_le hθ0 hθ
  have hL_ne : ∀ t ∈ Set.uIcc (0 : ℝ) 4, L t ≠ 0 := fun t ht h0 ↦ by
    have := hL_re_pos t ht
    rw [h0, zero_re] at this
    exact lt_irrefl 0 this
  have hγ_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγC1.continuousOn hγ_ne
    hγC1.intervalIntegrable_deriv
  have hL_int := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hLC1.continuousOn hL_ne
    hLC1.intervalIntegrable_deriv
  rw [show TauCeti.Contour.windingNumber γ 0 4 0 =
      TauCeti.Contour.windingNumber γ 0 4 0 + TauCeti.Contour.windingNumber L 0 4 0 by
    rw [hL_wind, add_zero]]
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγC1.continuousOn hγ_ne hγ_int,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hLC1.continuousOn hL_ne hL_int]
  simp only [sub_zero]
  rw [← mul_add]
  have hsub04 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 → Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 4 := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Set.Icc_subset_Icc ha hb
  have hsplit : ∀ (f : ℝ → ℂ),
      IntervalIntegrable f volume 0 4 →
      ∫ t in (0 : ℝ)..4, f t =
        (∫ t in (0 : ℝ)..1, f t) + (∫ t in (1 : ℝ)..2, f t) +
        (∫ t in (2 : ℝ)..3, f t) + (∫ t in (3 : ℝ)..4, f t) := by
    intro f hf
    have h01 := hf.mono_set (hsub04 0 1 (by norm_num) (by norm_num) (by norm_num))
    have h12 := hf.mono_set (hsub04 1 2 (by norm_num) (by norm_num) (by norm_num))
    have h23 := hf.mono_set (hsub04 2 3 (by norm_num) (by norm_num) (by norm_num))
    have h34 := hf.mono_set (hsub04 3 4 (by norm_num) (by norm_num) (by norm_num))
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h12,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      intervalIntegral.integral_add_adjacent_intervals ((h01.trans h12).trans h23) h34]
  have hγ_int' : IntervalIntegrable (fun t ↦ (γ t)⁻¹ * deriv γ t) volume 0 4 := by
    simpa only [sub_zero] using hγ_int
  have hL_int' : IntervalIntegrable (fun t ↦ (L t)⁻¹ * deriv L t) volume 0 4 := by
    simpa only [sub_zero] using hL_int
  rw [hsplit _ hγ_int', hsplit _ hL_int']
  have hγ1 : ∫ t in (0 : ℝ)..1, (γ t)⁻¹ * deriv γ t =
      Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ) := by
    let g1 : ℝ → ℂ := fun t ↦
      (r₁ : ℂ) * Complex.exp (Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * t : ℝ) : ℂ))
    have hcongr : Set.EqOn (fun t ↦ (γ t)⁻¹ * deriv γ t)
        (fun _ ↦ Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ)) (Set.Ioo 0 1) := by
      intro t ht
      dsimp only
      have hnhds : γ =ᶠ[𝓝 t] g1 := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        simp only [γ, keyholeContour, g1, le_of_lt hs, ↓reduceIte]
      rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
      have hd : HasDerivAt g1 (g1 t * (Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ α₀ + (2 * Real.pi - 2 * α₀) * s)
            (2 * Real.pi - 2 * α₀) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi - 2 * α₀)).const_add α₀
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((α₀ + (2 * Real.pi - 2 * α₀) * s : ℝ) : ℂ))
            (Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ)) t := h1.ofReal_comp.const_mul Complex.I
        convert hlin.cexp.const_mul (r₁ : ℂ) using 1
        simp only [g1]; ring
      rw [hd.deriv]
      have hgne : g1 t ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr₁)) (Complex.exp_ne_zero _)
      field_simp [hgne]
    rw [intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hne ht
      exact hcongr ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩)]
    simp
  have hL1 : ∫ t in (0 : ℝ)..1, (L t)⁻¹ * deriv L t =
      Complex.I * ((2 * α₀ : ℝ) : ℂ) := by
    let g1 : ℝ → ℂ := fun t ↦ (r₁ : ℂ) * Complex.exp (Complex.I * ((-α₀ + 2 * α₀ * t : ℝ) : ℂ))
    have hcongr : Set.EqOn (fun t ↦ (L t)⁻¹ * deriv L t)
        (fun _ ↦ Complex.I * ((2 * α₀ : ℝ) : ℂ)) (Set.Ioo 0 1) := by
      intro t ht
      dsimp only
      have hnhds : L =ᶠ[𝓝 t] g1 := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        simp only [L, keyholeComplement, g1, le_of_lt hs, ↓reduceIte]
      rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
      have hd : HasDerivAt g1 (g1 t * (Complex.I * ((2 * α₀ : ℝ) : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -α₀ + 2 * α₀ * s) (2 * α₀) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * α₀)).const_add (-α₀)
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((-α₀ + 2 * α₀ * s : ℝ) : ℂ))
            (Complex.I * ((2 * α₀ : ℝ) : ℂ)) t := h1.ofReal_comp.const_mul Complex.I
        convert hlin.cexp.const_mul (r₁ : ℂ) using 1
        simp only [g1]; ring
      rw [hd.deriv]
      have hgne : g1 t ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr₁)) (Complex.exp_ne_zero _)
      field_simp [hgne]
    rw [intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hne ht
      exact hcongr ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩)]
    simp
  have hrev_cancel : ∀ (a b : ℝ), a < b →
      (∀ t ∈ Set.Ioo a b, L (5 - t) = γ t) →
      (∫ t in a..b, (γ t)⁻¹ * deriv γ t) +
        (∫ t in (5 - b)..(5 - a), (L t)⁻¹ * deriv L t) = 0 := by
    intro a b hab hmatch
    have hcongr_L : ∫ t in (5 - b)..(5 - a), (L t)⁻¹ * deriv L t =
        ∫ t in (5 - b)..(5 - a), (γ (5 - t))⁻¹ * deriv (fun s ↦ γ (5 - s)) t := by
      apply intervalIntegral.integral_congr_ae
      have hlt : 5 - b < 5 - a := by linarith
      rw [Set.uIoc_of_le (le_of_lt hlt)]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (5 - a))] with t hne ht
      have ht_oo : t ∈ Set.Ioo (5 - b) (5 - a) := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      have hnhds : L =ᶠ[𝓝 t] (fun s ↦ γ (5 - s)) := by
        filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
        have hs' : 5 - s ∈ Set.Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa [sub_sub_cancel] using hmatch (5 - s) hs'
      rw [hnhds.eq_of_nhds, hnhds.deriv_eq]
    rw [hcongr_L]
    exact integral_deriv_div_self_rev
  have hc24 : (∫ t in (1 : ℝ)..2, (γ t)⁻¹ * deriv γ t) +
      (∫ t in (3 : ℝ)..4, (L t)⁻¹ * deriv L t) = 0 := by
    have h := hrev_cancel 1 2 (by norm_num) (by
      intro t ht
      simp only [γ, L, keyholeContour, keyholeComplement,
        show ¬(5 - t ≤ 1) by linarith [ht.2], show ¬(5 - t ≤ 2) by linarith [ht.2],
        show ¬(5 - t ≤ 3) by linarith [ht.2], show ¬(t ≤ 1) by linarith [ht.1],
        show t ≤ 2 by linarith [ht.2], ↓reduceIte]
      congr 2; push_cast; ring)
    simpa [show (5 : ℝ) - 2 = 3 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] using h
  have hc33 : (∫ t in (2 : ℝ)..3, (γ t)⁻¹ * deriv γ t) +
      (∫ t in (2 : ℝ)..3, (L t)⁻¹ * deriv L t) = 0 := by
    have h := hrev_cancel 2 3 (by norm_num) (by
      intro t ht
      simp only [γ, L, keyholeContour, keyholeComplement,
        show ¬(5 - t ≤ 1) by linarith [ht.2], show ¬(5 - t ≤ 2) by linarith [ht.2],
        show 5 - t ≤ 3 by linarith [ht.1], show ¬(t ≤ 1) by linarith [ht.1],
        show ¬(t ≤ 2) by linarith [ht.1], show t ≤ 3 by linarith [ht.2], ↓reduceIte]
      congr 3; push_cast; ring)
    simpa [show (5 : ℝ) - 3 = 2 by norm_num, show (5 : ℝ) - 2 = 3 by norm_num] using h
  have hc42 : (∫ t in (3 : ℝ)..4, (γ t)⁻¹ * deriv γ t) +
      (∫ t in (1 : ℝ)..2, (L t)⁻¹ * deriv L t) = 0 := by
    have h := hrev_cancel 3 4 (by norm_num) (by
      intro t ht
      simp only [γ, L, keyholeContour, keyholeComplement,
        show ¬(5 - t ≤ 1) by linarith [ht.2], show 5 - t ≤ 2 by linarith [ht.1],
        show ¬(t ≤ 1) by linarith [ht.1], show ¬(t ≤ 2) by linarith [ht.1],
        show ¬(t ≤ 3) by linarith [ht.1], ↓reduceIte]
      congr 2; push_cast; ring)
    simpa [show (5 : ℝ) - 4 = 1 by norm_num, show (5 : ℝ) - 3 = 2 by norm_num] using h
  have htot :
      ((∫ t in (0 : ℝ)..1, (γ t)⁻¹ * deriv γ t) + (∫ t in (1 : ℝ)..2, (γ t)⁻¹ * deriv γ t) +
        (∫ t in (2 : ℝ)..3, (γ t)⁻¹ * deriv γ t) + (∫ t in (3 : ℝ)..4, (γ t)⁻¹ * deriv γ t)) +
      ((∫ t in (0 : ℝ)..1, (L t)⁻¹ * deriv L t) + (∫ t in (1 : ℝ)..2, (L t)⁻¹ * deriv L t) +
        (∫ t in (2 : ℝ)..3, (L t)⁻¹ * deriv L t) + (∫ t in (3 : ℝ)..4, (L t)⁻¹ * deriv L t)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hsum1 : Complex.I * ((2 * Real.pi - 2 * α₀ : ℝ) : ℂ) +
        Complex.I * ((2 * α₀ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    linear_combination hγ1 + hL1 + hc24 + hc33 + hc42 + hsum1
  rw [htot, inv_mul_cancel₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Every point of `keyholeContour` lies inside `deltaDomain 1 R φ`. -/
public lemma keyholeContour_mem_deltaDomain {R φ r₁ α₀ δ ε θ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2)
    (hθφ : φ < θ) (hθ : θ < Real.pi / 2)
    (hδ : 0 < δ) (hδR : 1 + δ < R) (hε0 : 0 < ε) (hε_le : ε ≤ δ)
    (hr₁_gt : 1 < r₁) (hr₁_lt : r₁ < R) (hα₀0 : 0 < α₀) (hα₀ : α₀ < Real.pi / 2)
    (hpt : (r₁ : ℂ) * Complex.exp (Complex.I * (α₀ : ℂ)) =
      1 + (δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 4) :
    keyholeContour r₁ α₀ δ ε θ t ∈ deltaDomain 1 R φ := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ⟩
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hcosθ_lt : Real.cos θ < Real.cos φ :=
    Real.strictAntiOn_cos ⟨le_of_lt hφ0, by linarith⟩ ⟨by linarith, by linarith⟩ hθφ
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpt_re : r₁ * Real.cos α₀ = 1 + δ * Real.cos θ := by
    have := congr_arg Complex.re hpt
    rw [ofReal_mul_exp_I_re, Complex.add_re, Complex.one_re, ofReal_mul_exp_I_re] at this
    exact this
  have hpt_im : r₁ * Real.sin α₀ = δ * Real.sin θ := by
    have := congr_arg Complex.im hpt
    rw [ofReal_mul_exp_I_im, Complex.add_im, Complex.one_im, zero_add, ofReal_mul_exp_I_im] at this
    exact this
  simp only [keyholeContour, deltaDomain, Set.mem_ofPred_eq, norm_one, mul_one, div_one]
  split_ifs with h1 h2 h3
  · set α : ℝ := α₀ + (2 * Real.pi - 2 * α₀) * t
    have hα_lo : α₀ ≤ α := by
      have : 0 ≤ (2 * Real.pi - 2 * α₀) * t := mul_nonneg (by linarith) ht.1
      linarith
    have hα_hi : α ≤ 2 * Real.pi - α₀ := by
      have : (2 * Real.pi - 2 * α₀) * t ≤ (2 * Real.pi - 2 * α₀) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hnorm : ‖(r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ = r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_exp_I_mul_ofReal, mul_one]
    refine ⟨lt_of_eq_of_lt hnorm hr₁_lt, ?_⟩
    set w : ℂ := (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - 1
    have hw_ne : w ≠ 0 := by
      intro h0
      have : (r₁ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) = 1 := sub_eq_zero.mp h0
      have := congr_arg norm this
      rw [hnorm, norm_one] at this
      linarith
    have hw_re : w.re = r₁ * Real.cos α - 1 := by
      rw [Complex.sub_re, ofReal_mul_exp_I_re, Complex.one_re]
    have hw_im : w.im = r₁ * Real.sin α := by
      rw [Complex.sub_im, ofReal_mul_exp_I_im, Complex.one_im, sub_zero]
    by_cases hre0 : w.re ≤ 0
    · exact lt_of_le_of_lt hre0 (mul_pos hcos_pos (norm_pos_iff.mpr hw_ne))
    · push Not at hre0
      have hcosα_ge : Real.cos α ≤ Real.cos α₀ := by
        by_cases hpi : α ≤ Real.pi
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨le_of_lt hα₀0, by linarith⟩ ⟨by linarith, hpi⟩ hα_lo
        · push Not at hpi
          rw [← Real.cos_two_pi_sub α]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨le_of_lt hα₀0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hsin_ge : Real.sin α₀ ≤ |Real.sin α| := by
        have hcos_pos_α : 0 < Real.cos α := by
          have : 0 < r₁ * Real.cos α := by linarith [hw_re]
          exact pos_of_mul_pos_right this (by linarith)
        have hcosα0_pos : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα₀⟩
        have hc2 : Real.cos α ^ 2 ≤ Real.cos α₀ ^ 2 := by nlinarith
        have hsq : Real.sin α₀ ^ 2 ≤ Real.sin α ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq α₀]
        have hsin0 : 0 ≤ Real.sin α₀ :=
          le_of_lt (Real.sin_pos_of_pos_of_lt_pi hα₀0 (by linarith))
        have habs_sq : Real.sin α₀ ^ 2 ≤ |Real.sin α| ^ 2 := by rwa [sq_abs]
        exact (sq_le_sq₀ hsin0 (abs_nonneg _)).mp habs_sq
      have hw_re_le : w.re ≤ δ * Real.cos θ := by nlinarith
      have hw_im_ge : δ * Real.sin θ ≤ |w.im| := by
        rw [hw_im, abs_mul, abs_of_pos (by linarith : 0 < r₁)]
        nlinarith
      have hcross : w.re * Real.sin θ ≤ Real.cos θ * |w.im| := by
        calc w.re * Real.sin θ ≤ (δ * Real.cos θ) * Real.sin θ :=
              mul_le_mul_of_nonneg_right hw_re_le (le_of_lt hsinθ_pos)
          _ = Real.cos θ * (δ * Real.sin θ) := by ring
          _ ≤ Real.cos θ * |w.im| := mul_le_mul_of_nonneg_left hw_im_ge (le_of_lt hcosθ_pos)
      have h1_sq : w.re ^ 2 * Real.sin θ ^ 2 ≤ Real.cos θ ^ 2 * w.im ^ 2 := by
        have h2_sq : (w.re * Real.sin θ) ^ 2 ≤ (Real.cos θ * |w.im|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcross 2
        simpa [mul_pow, sq_abs] using h2_sq
      have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsq_norm : w.re ^ 2 ≤ (Real.cos θ * ‖w‖) ^ 2 := by
        rw [mul_pow, hnorm_sq]
        have hsc := Real.sin_sq_add_cos_sq θ
        have hre_id : w.re ^ 2 = w.re ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [hsc, mul_one]
        linarith
      have hre_le_cosθ : w.re ≤ Real.cos θ * ‖w‖ :=
        (sq_le_sq₀ (le_of_lt hre0) (mul_nonneg (le_of_lt hcosθ_pos) (norm_nonneg w))).mp hsq_norm
      exact lt_of_le_of_lt hre_le_cosθ (mul_lt_mul_of_pos_right hcosθ_lt (norm_pos_iff.mpr hw_ne))
  · set s : ℝ := (2 - t) * δ + (t - 1) * ε
    have hs_pos : 0 < s := by nlinarith [ht.1, ht.2]
    have hs_le : s ≤ δ := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · calc ‖(1 : ℂ) + (s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))‖ := norm_add_le _ _
        _ = 1 + s := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
              norm_exp_neg_I_mul_ofReal, mul_one]
        _ ≤ 1 + δ := by linarith
        _ < R := hδR
    · simp only [add_sub_cancel_left]
      rw [ofReal_mul_exp_neg_I_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
        norm_exp_neg_I_mul_ofReal, mul_one]
      nlinarith
  · set β : ℝ := -θ - (2 * Real.pi - 2 * θ) * (t - 2)
    have h2pi_pos : 0 < 2 * Real.pi - 2 * θ := by linarith
    have ht2_ge : 0 ≤ t - 2 := by linarith
    have ht2_le : t - 2 ≤ 1 := by linarith
    have hβ_hi : β ≤ -θ := by
      have : 0 ≤ (2 * Real.pi - 2 * θ) * (t - 2) := mul_nonneg (le_of_lt h2pi_pos) ht2_ge
      change -θ - (2 * Real.pi - 2 * θ) * (t - 2) ≤ -θ
      linarith
    have hβ_lo : -(2 * Real.pi - θ) ≤ β := by
      have : (2 * Real.pi - 2 * θ) * (t - 2) ≤ (2 * Real.pi - 2 * θ) * 1 :=
        mul_le_mul_of_nonneg_left ht2_le (le_of_lt h2pi_pos)
      change -(2 * Real.pi - θ) ≤ -θ - (2 * Real.pi - 2 * θ) * (t - 2)
      linarith
    refine ⟨?_, ?_⟩
    · calc ‖(1 : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(ε : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ := norm_add_le _ _
        _ = 1 + ε := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
              Complex.norm_exp_I_mul_ofReal, mul_one]
        _ ≤ 1 + δ := by linarith
        _ < R := hδR
    · simp only [add_sub_cancel_left]
      rw [ofReal_mul_exp_I_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have hcosβ : Real.cos β ≤ Real.cos θ := by
        by_cases hneg : -Real.pi ≤ β
        · rw [← Real.cos_neg β]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        · push Not at hneg
          rw [← Real.cos_add_two_pi β]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      nlinarith
  · set s : ℝ := (4 - t) * ε + (t - 3) * δ
    have hs_pos : 0 < s := by nlinarith [ht.1, ht.2]
    have hs_le : s ≤ δ := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · calc ‖(1 : ℂ) + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := norm_add_le _ _
        _ = 1 + s := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
              Complex.norm_exp_I_mul_ofReal, mul_one]
        _ ≤ 1 + δ := by linarith
        _ < R := hδR
    · simp only [add_sub_cancel_left]
      rw [ofReal_mul_exp_I_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      nlinarith

end Papers.arxiv_2103_13175
