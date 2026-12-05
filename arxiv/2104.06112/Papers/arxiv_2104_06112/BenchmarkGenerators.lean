module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.Generators

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Benchmark Quasi-Arithmetic Mean Generators for the Cauchy Distribution

This module establishes the holomorphic branch-cut geometry, image convexity, growth bounds,
exponential moment integrability, and mean-equivalence identities for the benchmark families of
quasi-arithmetic mean generators in Section 1.1 of `arXiv:2104.06112v2` under standard Lean
axioms:

* Holomorphy, injectivity, right/left exponential inverses, and strip image characterizations of
  the upper-half-plane logarithm `uhpLog` on `uhpLogDomain`.
* Verification of `IsQuasiArithmeticGenerator` and `HasExpMoment` for the shifted logarithm
  family `shiftedLogGen γ` (`γ ∈ closedUHP`), including both the interior epigraph regime
  `0 < γ.im` and the boundary strip regime `γ.im = 0`.
* Verification of `IsQuasiArithmeticGenerator` and `HasExpMoment` for the shifted reciprocal
  family `shiftedInvGen γ` (`γ : ℍ`) and Cayley family `cayleyGen β` (`β : ℍ`), together with
  exact equality of quasi-arithmetic means `quasiArithTuple_shiftedInvGen_eq_cayleyGen`.

## Main declarations

* `Papers.«arxiv-2104.06112».exp_uhpLog`
* `Papers.«arxiv-2104.06112».uhpLog_exp`
* `Papers.«arxiv-2104.06112».shiftedLogGen`
* `Papers.«arxiv-2104.06112».isQuasiArithmeticGenerator_shiftedLogGen`
* `Papers.«arxiv-2104.06112».hasExpMoment_shiftedLogGen`
* `Papers.«arxiv-2104.06112».shiftedInvGen`
* `Papers.«arxiv-2104.06112».cayleyGen`
* `Papers.«arxiv-2104.06112».isQuasiArithmeticGenerator_cayleyGen`
* `Papers.«arxiv-2104.06112».hasExpMoment_cayleyGen`
* `Papers.«arxiv-2104.06112».isQuasiArithmeticGenerator_shiftedInvGen`
* `Papers.«arxiv-2104.06112».hasExpMoment_shiftedInvGen`
* `Papers.«arxiv-2104.06112».quasiArithTuple_shiftedInvGen_eq_cayleyGen`

## Source correspondence

* Section 1.1 (`2-LDP-GM-revision.tex`, lines 139–150, `\label{exp-moment}`):
  `shiftedLogGen`, `isQuasiArithmeticGenerator_shiftedLogGen`, `hasExpMoment_shiftedLogGen`,
  `shiftedInvGen`, `cayleyGen`, `isQuasiArithmeticGenerator_cayleyGen`,
  `hasExpMoment_cayleyGen`, `isQuasiArithmeticGenerator_shiftedInvGen`,
  `hasExpMoment_shiftedInvGen`, `quasiArithTuple_shiftedInvGen_eq_cayleyGen`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped ENNReal NNReal Real Interval UpperHalfPlane

/-! ### Holomorphic upper-half-plane logarithm `uhpLog` and `shiftedLogGen` -/

/-- The slit plane `uhpLogDomain` is open in `ℂ`. -/
theorem isOpen_uhpLogDomain : IsOpen uhpLogDomain := by
  rw [show uhpLogDomain = (fun w : ℂ ↦ -Complex.I * w) ⁻¹' Complex.slitPlane from
    Set.ext fun _ ↦ mem_uhpLogDomain_iff]
  exact Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)

private theorem neg_I_mul_exp_eq (z : ℂ) :
    -Complex.I * Complex.exp z = Complex.exp (z - Complex.I * (Real.pi / 2 : ℝ)) := by
  have hexp_neg_I : Complex.exp (-(Complex.I * (Real.pi / 2 : ℝ))) = -Complex.I := by
    rw [show -(Complex.I * (Real.pi / 2 : ℝ)) = ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [neg_div]
  rw [sub_eq_add_neg, Complex.exp_add, hexp_neg_I, mul_comm]

/-- If `Im(z) ∈ (-π / 2, 3π / 2)`, then `exp z ∈ uhpLogDomain`. -/
theorem exp_mem_uhpLogDomain {z : ℂ} (hz : z.im ∈ Set.Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    Complex.exp z ∈ uhpLogDomain := by
  rw [mem_uhpLogDomain_iff, neg_I_mul_exp_eq, Complex.exp_mem_slitPlane]
  intro hmod
  have him_lo : -Real.pi < (z - Complex.I * (Real.pi / 2 : ℝ)).im := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; linarith [hz.1]
  have him_hi : (z - Complex.I * (Real.pi / 2 : ℝ)).im < Real.pi := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; linarith [hz.2]
  rw [(toIocMod_eq_self Real.two_pi_pos).mpr ⟨him_lo, by linarith⟩] at hmod; linarith

/-- Exponential right-inverse identity `exp (uhpLog w) = w` on `uhpLogDomain`. -/
theorem exp_uhpLog {w : ℂ} (hw : w ∈ uhpLogDomain) : Complex.exp (uhpLog w) = w := by
  have hne : -Complex.I * w ≠ 0 := Complex.slitPlane_ne_zero (mem_uhpLogDomain_iff.mp hw)
  rw [uhpLog_apply, Complex.exp_add, Complex.exp_log hne, mul_comm Complex.I _,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
  calc -Complex.I * w * Complex.I = w * (-(Complex.I * Complex.I)) := by ring
    _ = w := by rw [Complex.I_mul_I]; ring

/-- The slit plane `uhpLogDomain` is preconnected. -/
theorem isPreconnected_uhpLogDomain : IsPreconnected uhpLogDomain := by
  let S : Set ℂ := {z : ℂ | z.im ∈ Set.Ioo (-Real.pi / 2) (3 * Real.pi / 2)}
  have hS_conv : Convex ℝ S :=
    (convex_Ioo (-Real.pi / 2) (3 * Real.pi / 2)).is_linear_preimage Complex.imLm.isLinear
  have himg : uhpLogDomain = Complex.exp '' S := by
    ext w; simp only [mem_image, S, mem_ofPred_eq]; constructor
    · intro hw; refine ⟨uhpLog w, ?_, exp_uhpLog hw⟩
      rw [uhpLog_apply, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      have harg_gt := Complex.neg_pi_lt_arg (-Complex.I * w)
      have harg_lt := lt_of_le_of_ne (Complex.arg_le_pi (-Complex.I * w))
        (Complex.slitPlane_arg_ne_pi (mem_uhpLogDomain_iff.mp hw))
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨z, hz, rfl⟩; exact exp_mem_uhpLogDomain hz
  rw [himg]; exact hS_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- Every point of `closedUHPSlit 0` belongs to `uhpLogDomain`. -/
theorem closedUHPSlit_zero_subset_uhpLogDomain : closedUHPSlit 0 ⊆ uhpLogDomain := by
  intro w hw
  rw [mem_closedUHPSlit_iff] at hw
  rw [mem_uhpLogDomain_iff, Complex.mem_slitPlane_iff]
  rw [show (-Complex.I * w).re = w.im by simp, show (-Complex.I * w).im = -w.re by simp]
  rcases lt_or_eq_of_le hw.1 with hpos | hzero
  · exact Or.inl hpos
  · exact Or.inr fun hre0 ↦ hw.2 (Complex.ext (by simp at *; linarith) hzero.symm)

/-- `uhpLog` is complex-differentiable on `uhpLogDomain`. -/
theorem differentiableOn_uhpLog : DifferentiableOn ℂ uhpLog uhpLogDomain := by
  rw [uhpLog_def]; intro w hw
  exact ((Complex.differentiableAt_log (mem_uhpLogDomain_iff.mp hw)).comp w
    (differentiableAt_id.const_mul (-Complex.I)) |>.add
      (differentiableAt_const _)).differentiableWithinAt

/-- `uhpLog` is injective on `uhpLogDomain`. -/
theorem injOn_uhpLog : Set.InjOn uhpLog uhpLogDomain :=
  fun _ hw₁ _ hw₂ hEq ↦ by rw [← exp_uhpLog hw₁, hEq, exp_uhpLog hw₂]

/-- Logarithm left-inverse identity `uhpLog (exp z) = z` for `Im(z) ∈ (-π / 2, 3π / 2)`. -/
theorem uhpLog_exp {z : ℂ} (hz : z.im ∈ Set.Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    uhpLog (Complex.exp z) = z := by
  rw [uhpLog_apply, neg_I_mul_exp_eq, Complex.log_exp]
  · ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; linarith [hz.1]
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; linarith [hz.2]

/-- Real part of `uhpLog w` equals `Real.log ‖w‖`. -/
theorem re_uhpLog (w : ℂ) : (uhpLog w).re = Real.log ‖w‖ := by
  simp [uhpLog_apply, Complex.log_re]

/-- Imaginary part of `uhpLog w` equals `arg (-i * w) + π / 2`. -/
theorem im_uhpLog (w : ℂ) : (uhpLog w).im = (-Complex.I * w).arg + Real.pi / 2 := by
  simp [uhpLog_apply, Complex.log_im]

/-- On `(0, ∞)`, `uhpLog` agrees with the real logarithm `Real.log`. -/
theorem uhpLog_ofReal_of_pos {x : ℝ} (hx : 0 < x) : uhpLog (x : ℂ) = Real.log x := by
  rw [show (x : ℂ) = Complex.exp (Real.log x : ℂ) by rw [← Complex.ofReal_exp, Real.exp_log hx],
    uhpLog_exp ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩]

/-- On `(-∞, 0)`, `uhpLog x = Real.log (-x) + π i`. -/
theorem uhpLog_ofReal_of_neg {x : ℝ} (hx : x < 0) :
    uhpLog (x : ℂ) = Real.log (-x) + Complex.I * Real.pi := by
  have hEq : (x : ℂ) = Complex.exp ((Real.log (-x) : ℂ) + Complex.I * Real.pi) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (neg_pos.mpr hx),
      mul_comm Complex.I _, Complex.exp_pi_mul_I]; push_cast; ring
  rw [hEq, uhpLog_exp ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩]

/-- Image of the open upper half-plane under `uhpLog` is the open strip `{ζ | Im(ζ) ∈ (0, π)}`. -/
theorem image_uhpLog_upperHalfPlane :
    uhpLog '' {w : ℂ | 0 < w.im} = {ζ : ℂ | ζ.im ∈ Set.Ioo 0 Real.pi} := by
  ext ζ; simp only [Set.mem_image, mem_ofPred_eq, Set.mem_Ioo]; constructor
  · rintro ⟨w, hw, rfl⟩
    have hlt := abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using hw : 0 < (-Complex.I * w).re)))
    rw [im_uhpLog]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.exp ζ, ?_, uhpLog_exp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- Image of `closedUHPSlit 0` under `uhpLog` is the closed strip `{ζ | Im(ζ) ∈ [0, π]}`. -/
theorem image_uhpLog_closedUHPSlit_zero :
    uhpLog '' closedUHPSlit 0 = {ζ : ℂ | ζ.im ∈ Set.Icc 0 Real.pi} := by
  ext ζ; simp only [Set.mem_image, mem_closedUHPSlit_iff, mem_ofPred_eq, Set.mem_Icc]; constructor
  · rintro ⟨w, ⟨hw0, hw_ne⟩, rfl⟩
    rcases lt_or_eq_of_le hw0 with hw_pos | hw_zero
    · have hm : uhpLog w ∈ uhpLog '' {z : ℂ | 0 < z.im} := ⟨w, hw_pos, rfl⟩
      rw [image_uhpLog_upperHalfPlane] at hm; exact ⟨hm.1.le, hm.2.le⟩
    · have hw_real : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw_zero.symm]
      have hre_ne : w.re ≠ 0 := fun h0 ↦ hw_ne (by rw [hw_real, h0]; simp)
      rw [hw_real]
      rcases lt_or_gt_of_ne hre_ne with hneg | hpos
      · rw [uhpLog_ofReal_of_neg hneg]; simp [Real.pi_pos.le]
      · rw [uhpLog_ofReal_of_pos hpos]; simp [Real.pi_pos.le]
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.exp ζ, ⟨?_, Complex.exp_ne_zero ζ⟩,
      uhpLog_exp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    rw [Complex.exp_im]; exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩)

/-- Shifted logarithm generator `z ↦ uhpLog (z + γ)` for `γ ∈ closedUHP`. -/
noncomputable def shiftedLogGen (γ : ℂ) (z : ℂ) : ℂ :=
  uhpLog (z + γ)

theorem shiftedLogGen_def (γ : ℂ) : shiftedLogGen γ = fun z : ℂ ↦ uhpLog (z + γ) := by rfl

@[simp]
theorem shiftedLogGen_apply (γ z : ℂ) : shiftedLogGen γ z = uhpLog (z + γ) := by rfl

/-- Domain `{z | z + γ ∈ uhpLogDomain}` of `shiftedLogGen γ`. -/
def shiftedLogDomain (γ : ℂ) : Set ℂ :=
  {z : ℂ | z + γ ∈ uhpLogDomain}

theorem shiftedLogDomain_def (γ : ℂ) :
    shiftedLogDomain γ = {z : ℂ | z + γ ∈ uhpLogDomain} := by rfl

@[simp]
theorem mem_shiftedLogDomain_iff {γ z : ℂ} :
    z ∈ shiftedLogDomain γ ↔ z + γ ∈ uhpLogDomain := by rfl

/-- Image of `{z | 0 < z.im}` under `shiftedLogGen γ` when `0 < γ.im`. -/
theorem image_shiftedLogGen_upperHalfPlane_of_im_pos {γ : ℂ} (hγ : 0 < γ.im) :
    shiftedLogGen γ '' {z : ℂ | 0 < z.im} =
      {ζ : ℂ | ζ.im ∈ Set.Ioo 0 Real.pi ∧ Real.log γ.im - Real.log (Real.sin ζ.im) < ζ.re} := by
  ext ζ; simp only [Set.mem_image, mem_ofPred_eq, shiftedLogGen_apply, Set.mem_Ioo]; constructor
  · rintro ⟨z, hz, rfl⟩
    have hw_pos : 0 < (z + γ).im := by simp only [Complex.add_im]; linarith
    have hstrip : (uhpLog (z + γ)).im ∈ Set.Ioo 0 Real.pi := by
      have hm : uhpLog (z + γ) ∈ uhpLog '' {w : ℂ | 0 < w.im} := ⟨z + γ, hw_pos, rfl⟩
      rwa [image_uhpLog_upperHalfPlane] at hm
    have hexp : Complex.exp (uhpLog (z + γ)) = z + γ :=
      exp_uhpLog (closedUHPSlit_zero_subset_uhpLogDomain
        (mem_closedUHPSlit_iff.mpr ⟨hw_pos.le, fun h0 ↦ by simp [h0] at hw_pos⟩))
    have him : Real.exp (uhpLog (z + γ)).re * Real.sin (uhpLog (z + γ)).im = z.im + γ.im := by
      simpa [Complex.exp_im] using congrArg Complex.im hexp
    have hsin : 0 < Real.sin (uhpLog (z + γ)).im := Real.sin_pos_of_pos_of_lt_pi hstrip.1 hstrip.2
    have hgt : γ.im / Real.sin (uhpLog (z + γ)).im < Real.exp (uhpLog (z + γ)).re :=
      (div_lt_iff₀ hsin).mpr (by linarith)
    have hlog := Real.log_lt_log (div_pos hγ hsin) hgt
    rw [Real.log_exp, Real.log_div hγ.ne' hsin.ne'] at hlog
    exact ⟨hstrip, hlog⟩
  · rintro ⟨⟨h1, h2⟩, hre⟩
    have hsin : 0 < Real.sin ζ.im := Real.sin_pos_of_pos_of_lt_pi h1 h2
    refine ⟨Complex.exp ζ - γ, ?_, by
      rw [sub_add_cancel]; exact uhpLog_exp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    simp only [Complex.sub_im, Complex.exp_im, sub_pos]
    rw [← Real.log_div hγ.ne' hsin.ne'] at hre
    have hexp := Real.exp_lt_exp.mpr hre
    rwa [Real.exp_log (div_pos hγ hsin), div_lt_iff₀ hsin] at hexp

/-- Image of `closedUHPSlit (-γ)` under `shiftedLogGen γ` when `0 < γ.im`. -/
theorem image_shiftedLogGen_closedUHPSlit_of_im_pos {γ : ℂ} (hγ : 0 < γ.im) :
    shiftedLogGen γ '' closedUHPSlit (-γ) =
      {ζ : ℂ | ζ.im ∈ Set.Ioo 0 Real.pi ∧ Real.log γ.im - Real.log (Real.sin ζ.im) ≤ ζ.re} := by
  ext ζ; simp only [Set.mem_image, mem_closedUHPSlit_iff, mem_ofPred_eq, shiftedLogGen_apply,
    Set.mem_Ioo]; constructor
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    have hw_pos : 0 < (z + γ).im := by simp only [Complex.add_im]; linarith
    have hstrip : (uhpLog (z + γ)).im ∈ Set.Ioo 0 Real.pi := by
      have hm : uhpLog (z + γ) ∈ uhpLog '' {w : ℂ | 0 < w.im} := ⟨z + γ, hw_pos, rfl⟩
      rwa [image_uhpLog_upperHalfPlane] at hm
    have hexp : Complex.exp (uhpLog (z + γ)) = z + γ :=
      exp_uhpLog (closedUHPSlit_zero_subset_uhpLogDomain
        (mem_closedUHPSlit_iff.mpr ⟨hw_pos.le, fun h0 ↦ by simp [h0] at hw_pos⟩))
    have him : Real.exp (uhpLog (z + γ)).re * Real.sin (uhpLog (z + γ)).im = z.im + γ.im := by
      simpa [Complex.exp_im] using congrArg Complex.im hexp
    have hsin : 0 < Real.sin (uhpLog (z + γ)).im := Real.sin_pos_of_pos_of_lt_pi hstrip.1 hstrip.2
    have hge : γ.im / Real.sin (uhpLog (z + γ)).im ≤ Real.exp (uhpLog (z + γ)).re :=
      (div_le_iff₀ hsin).mpr (by linarith)
    have hlog := Real.log_le_log (div_pos hγ hsin) hge
    rw [Real.log_exp, Real.log_div hγ.ne' hsin.ne'] at hlog
    exact ⟨hstrip, hlog⟩
  · rintro ⟨⟨h1, h2⟩, hre⟩
    have hsin : 0 < Real.sin ζ.im := Real.sin_pos_of_pos_of_lt_pi h1 h2
    refine ⟨Complex.exp ζ - γ, ⟨?_, fun hEq ↦ Complex.exp_ne_zero ζ (by linear_combination hEq)⟩,
      by rw [sub_add_cancel]
         exact uhpLog_exp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    simp only [Complex.sub_im, Complex.exp_im, sub_nonneg]
    rw [← Real.log_div hγ.ne' hsin.ne'] at hre
    have hexp := Real.exp_le_exp.mpr hre
    rwa [Real.exp_log (div_pos hγ hsin), div_le_iff₀ hsin] at hexp

/-- Image of `closedUHPSlit (-γ)` under `shiftedLogGen γ` when `γ.im = 0`. -/
theorem image_shiftedLogGen_closedUHPSlit_of_im_eq_zero {γ : ℂ} (hγ : γ.im = 0) :
    shiftedLogGen γ '' closedUHPSlit (-γ) = {ζ : ℂ | ζ.im ∈ Set.Icc 0 Real.pi} := by
  have hshift : (fun z : ℂ ↦ z + γ) '' closedUHPSlit (-γ) = closedUHPSlit 0 := by
    ext w; simp only [Set.mem_image, mem_closedUHPSlit_iff]; constructor
    · rintro ⟨z, ⟨hz0, hzne⟩, rfl⟩
      exact ⟨by simp [hz0, hγ], fun h0 ↦ hzne (by linear_combination h0)⟩
    · rintro ⟨hw0, hwne⟩
      exact ⟨w - γ, ⟨by simp [hw0, hγ], fun h0 ↦ hwne (by linear_combination h0)⟩,
        sub_add_cancel _ _⟩
  rw [shiftedLogGen_def, ← Set.image_image uhpLog (fun z : ℂ ↦ z + γ) (closedUHPSlit (-γ)),
    hshift, image_uhpLog_closedUHPSlit_zero]

/-- For every `γ ∈ closedUHP`, `shiftedLogGen γ` is a quasi-arithmetic generator with excluded
point `-γ` and domain `shiftedLogDomain γ`. -/
theorem isQuasiArithmeticGenerator_shiftedLogGen {γ : ℂ} (hγ : γ ∈ closedUHP) :
    IsQuasiArithmeticGenerator (-γ) (shiftedLogDomain γ) (shiftedLogGen γ) where
  im_nonpos := by simp [mem_closedUHP_iff.mp hγ]
  isOpen_domain := by
    rw [show shiftedLogDomain γ = (fun z : ℂ ↦ z + γ) ⁻¹' uhpLogDomain from
      Set.ext fun _ ↦ mem_shiftedLogDomain_iff]
    exact isOpen_uhpLogDomain.preimage (continuous_id.add continuous_const)
  isPreconnected_domain := by
    have himg : shiftedLogDomain γ = (fun w : ℂ ↦ w - γ) '' uhpLogDomain := by
      ext z; simp only [mem_shiftedLogDomain_iff, Set.mem_image]
      exact ⟨fun hz ↦ ⟨z + γ, hz, add_sub_cancel_right z γ⟩,
        fun ⟨w, hw, hEq⟩ ↦ by rwa [← hEq, sub_add_cancel]⟩
    rw [himg]
    exact isPreconnected_uhpLogDomain.image _ (continuous_id.sub continuous_const).continuousOn
  subset_domain := fun z hz ↦ by
    rw [mem_closedUHPSlit_iff] at hz; rw [mem_shiftedLogDomain_iff]
    exact closedUHPSlit_zero_subset_uhpLogDomain (mem_closedUHPSlit_iff.mpr
      ⟨by simp only [Complex.add_im]; linarith [mem_closedUHP_iff.mp hγ],
        fun h0 ↦ hz.2 (by linear_combination h0)⟩)
  differentiableOn :=
    differentiableOn_uhpLog.comp (differentiableOn_id.add (differentiableOn_const γ)) fun _ hz ↦ hz
  injOn := fun _ hz₁ _ hz₂ hEq ↦ add_right_cancel (injOn_uhpLog hz₁ hz₂ hEq)
  convex_image := by
    rcases lt_or_eq_of_le (mem_closedUHP_iff.mp hγ) with hpos | hzero
    · rw [image_shiftedLogGen_closedUHPSlit_of_im_pos hpos]
      intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
      have him_eq : (a • ζ₁ + b • ζ₂).im = a * ζ₁.im + b * ζ₂.im := by simp
      have hre_eq : (a • ζ₁ + b • ζ₂).re = a * ζ₁.re + b * ζ₂.re := by simp
      refine ⟨by rw [him_eq]; exact convex_Ioo 0 Real.pi hζ₁.1 hζ₂.1 ha hb hab, ?_⟩
      have hsin₁ : 0 < Real.sin ζ₁.im := Real.sin_pos_of_pos_of_lt_pi hζ₁.1.1 hζ₁.1.2
      have hsin₂ : 0 < Real.sin ζ₂.im := Real.sin_pos_of_pos_of_lt_pi hζ₂.1.1 hζ₂.1.2
      have hsin_combo := strictConcaveOn_sin_Icc.concaveOn.2 ⟨hζ₁.1.1.le, hζ₁.1.2.le⟩
        ⟨hζ₂.1.1.le, hζ₂.1.2.le⟩ ha hb hab
      have hsin_pos : 0 < a * Real.sin ζ₁.im + b * Real.sin ζ₂.im := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; linarith
        · nlinarith
      have hlog_combo : a * Real.log (Real.sin ζ₁.im) + b * Real.log (Real.sin ζ₂.im) ≤
          Real.log (Real.sin (a * ζ₁.im + b * ζ₂.im)) :=
        (strictConcaveOn_log_Ioi.concaveOn.2 hsin₁ hsin₂ ha hb hab).trans
          (Real.log_le_log hsin_pos hsin_combo)
      rw [him_eq, hre_eq]
      have hab_log : (a + b) * Real.log γ.im = Real.log γ.im := by rw [hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left hζ₁.2 ha, mul_le_mul_of_nonneg_left hζ₂.2 hb]
    · rw [image_shiftedLogGen_closedUHPSlit_of_im_eq_zero hzero.symm]
      exact (convex_Icc 0 Real.pi).is_linear_preimage Complex.imLm.isLinear
  tendsto_sub_mul_zero := by
    have hbound : ∀ w : ℂ, w ∈ closedUHPSlit 0 →
        ‖w * uhpLog w‖ ≤ |‖w‖ * Real.log ‖w‖| + Real.pi * ‖w‖ := fun w hw ↦ by
      have him_mem : (uhpLog w).im ∈ Set.Icc 0 Real.pi := by
        have hm : uhpLog w ∈ uhpLog '' closedUHPSlit 0 := ⟨w, hw, rfl⟩
        rwa [image_uhpLog_closedUHPSlit_zero] at hm
      rw [norm_mul]
      have h1 : ‖w‖ * ‖uhpLog w‖ ≤ ‖w‖ * (|Real.log ‖w‖| + Real.pi) :=
        (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (norm_nonneg w)).trans
          (by rw [re_uhpLog]
              exact mul_le_mul_of_nonneg_left
                (add_le_add_right (abs_le.mpr ⟨by linarith [him_mem.1, Real.pi_pos], him_mem.2⟩) _)
                (norm_nonneg w))
      exact h1.trans_eq (by rw [mul_add, abs_mul, abs_of_nonneg (norm_nonneg w), mul_comm Real.pi])
    have htend_log : Tendsto (fun t : ℝ ↦ |t * Real.log t| + Real.pi * t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) :=
        ((isLittleO_log_rpow_nhdsGT_zero (show (-1 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
          ).congr' (by filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
                       rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm])
      have hc : Continuous (fun t : ℝ ↦ Real.pi * t) := continuous_const.mul continuous_id
      simpa using h1.abs.add (by simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0).tendsto)
    have hnorm_tend : Tendsto (fun z : ℂ ↦ ‖z + γ‖) (𝓝[closedUHPSlit (-γ)] (-γ)) (𝓝[>] 0) := by
      have hc : Continuous (fun z : ℂ ↦ ‖z + γ‖) :=
        continuous_norm.comp (continuous_id.add continuous_const)
      refine tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using hc.continuousWithinAt (s := closedUHPSlit (-γ)) (x := -γ).tendsto,
        by filter_upwards [self_mem_nhdsWithin] with z hz
           exact norm_pos_iff.mpr fun h0 ↦ (mem_closedUHPSlit_iff.mp hz).2
             (by linear_combination h0)⟩
    refine squeeze_zero_norm' ?_ (htend_log.comp hnorm_tend)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [sub_neg_eq_add, shiftedLogGen_apply]
    exact hbound (z + γ) (mem_closedUHPSlit_iff.mpr
      ⟨by simp only [Complex.add_im]
          linarith [(mem_closedUHPSlit_iff.mp hz).1, mem_closedUHP_iff.mp hγ],
        fun h0 ↦ (mem_closedUHPSlit_iff.mp hz).2 (by linear_combination h0)⟩)
  tendsto_div_norm_atTop := by
    have htend_real : Tendsto (fun t : ℝ ↦ (Real.log (2 * t) + Real.pi) / t) atTop (𝓝 0) := by
      have hlog : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      have hconst : Tendsto (fun t : ℝ ↦ (Real.log 2 + Real.pi) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (hconst.add hlog).congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.log_mul two_ne_zero ht.ne']; ring)
    have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖)
        (Filter.cocompact ℂ ⊓ 𝓟 (closedUHPSlit (-γ))) atTop := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_cobounded_atTop.mono_left inf_le_left
    refine squeeze_zero_norm' ?_ (htend_real.comp hnorm_top)
    rw [Filter.eventually_inf_principal, ← Metric.cobounded_eq_cocompact]
    refine (Filter.HasBasis.cobounded_of_norm Filter.atTop_basis).eventually_iff.mpr
      ⟨‖γ‖ + 2, trivial, fun z hz hslit ↦ ?_⟩
    rw [mem_preimage, mem_Ici] at hz
    have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg γ]
    have hlo : 1 ≤ ‖z + γ‖ := by
      have h1 := norm_sub_norm_le z (-γ); rw [sub_neg_eq_add, norm_neg] at h1; linarith
    have hhi : ‖z + γ‖ ≤ 2 * ‖z‖ := (norm_add_le z γ).trans (by linarith)
    have him_mem : (uhpLog (z + γ)).im ∈ Set.Icc 0 Real.pi := by
      have hm : uhpLog (z + γ) ∈ uhpLog '' closedUHPSlit 0 := ⟨z + γ, mem_closedUHPSlit_iff.mpr
        ⟨by simp only [Complex.add_im]
            linarith [(mem_closedUHPSlit_iff.mp hslit).1, mem_closedUHP_iff.mp hγ],
          fun h0 ↦ (mem_closedUHPSlit_iff.mp hslit).2 (by linear_combination h0)⟩, rfl⟩
      rwa [image_uhpLog_closedUHPSlit_zero] at hm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, shiftedLogGen_apply]
    refine div_le_div_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) hz_pos.le
    rw [re_uhpLog, abs_of_nonneg (Real.log_nonneg hlo)]
    exact add_le_add (Real.log_le_log (by positivity) hhi)
      (abs_le.mpr ⟨by linarith [him_mem.1, Real.pi_pos], him_mem.2⟩)

private theorem integrableOn_abs_sub_rpow_shift {p a : ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, 0 ≤ t) (hsm : MeasurableSet s)
    (h : IntegrableOn (fun t : ℝ ↦ t ^ p) s volume) :
    IntegrableOn (fun x : ℝ ↦ |x - a| ^ p) ((fun x : ℝ ↦ x - a) ⁻¹' s) volume ∧
      IntegrableOn (fun x : ℝ ↦ |x - a| ^ p) ((fun x : ℝ ↦ a - x) ⁻¹' s) volume :=
  ⟨(((by simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-a) :
      MeasurePreserving (fun x : ℝ ↦ x - a) volume volume).integrableOn_comp_preimage
      (Homeomorph.subRight a).measurableEmbedding).mpr h).congr_fun
      (fun _ hx ↦ by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hs _ hx)])
      (hsm.preimage (continuous_id.sub continuous_const).measurable),
   (((Measure.measurePreserving_sub_left volume a).integrableOn_comp_preimage
      (Homeomorph.subLeft a).measurableEmbedding).mpr h).congr_fun
      (fun _ hx ↦ by dsimp only [Function.comp_apply]; rw [abs_sub_comm, abs_of_nonneg (hs _ hx)])
      (hsm.preimage (continuous_const.sub continuous_id).measurable)⟩

/-- Every `shiftedLogGen γ` (`γ ∈ closedUHP`) satisfies `HasExpMoment θ` for every `θ ∈ ℍ`. -/
theorem hasExpMoment_shiftedLogGen {γ : ℂ} (hγ : γ ∈ closedUHP) (θ : ℍ) :
    HasExpMoment θ (shiftedLogGen γ) := by
  rw [hasExpMoment_iff]; refine ⟨1 / 2, by norm_num, ?_⟩
  rw [cauchyUHP_def, TauCeti.Probability.integrable_cauchyMeasure_iff θ.re
    (cauchyScale_ne_zero θ)]
  simp_rw [← cauchyUHPPDFReal_def]
  let a : ℝ := -γ.re; let M : ℝ := Real.exp (Real.pi / 2)
  let dom : ℝ → ℝ := fun x ↦
    cauchyUHPPDFReal θ x * (M * (|x - a| ^ (-1 / 2 : ℝ) + (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ)))
  have hpdf_meas : AEStronglyMeasurable (cauchyUHPPDFReal θ) volume := by
    rw [cauchyUHPPDFReal_def]
    exact (TauCeti.Probability.contDiff_cauchyPDFReal θ.re (cauchyScale θ)
      (n := 0)).continuous.aestronglyMeasurable
  have hdom_meas : AEStronglyMeasurable dom volume :=
    hpdf_meas.mul (AEStronglyMeasurable.const_mul (AEStronglyMeasurable.add
      ((continuous_abs.comp (continuous_id.sub continuous_const)).aemeasurable.pow_const
        (-1 / 2 : ℝ)).aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦
        (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ)).aestronglyMeasurable) M)
  have hint_mid : IntegrableOn dom (Icc (a - 1) (a + 1)) volume := by
    have hpdf_bdd : ∀ x : ℝ, cauchyUHPPDFReal θ x ≤ (Real.pi * θ.im)⁻¹ := fun x ↦ by
      rw [cauchyUHPPDFReal_apply]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos θ.im_pos) (by nlinarith))
        (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne', θ.im_pos.ne'])
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_Icc_iff_integrableOn_Ioc] at h1
    obtain ⟨hpos, hneg⟩ := integrableOn_abs_sub_rpow_shift (a := a)
      (fun _ ht ↦ (mem_Icc.mp ht).1) measurableSet_Icc h1
    have hr1 : IntegrableOn (fun x : ℝ ↦ |x - a| ^ (-1 / 2 : ℝ)) (Icc (a - 1) (a + 1)) volume :=
      (hneg.union hpos).mono_set fun x hx ↦ by
        rcases le_total x a with hle | hge
        · exact Or.inl (show a - x ∈ Icc 0 1 from ⟨by linarith [hx.1], by linarith [hx.1]⟩)
        · exact Or.inr (show x - a ∈ Icc 0 1 from ⟨by linarith [hx.2], by linarith [hx.2]⟩)
    have hr2 : IntegrableOn (fun x : ℝ ↦ (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ))
        (Icc (a - 1) (a + 1)) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    refine ((hr1.add hr2).const_mul ((Real.pi * θ.im)⁻¹ * M)).mono' hdom_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (cauchyUHPPDFReal_nonneg θ x) (by positivity))]
    simpa only [Pi.add_apply] using
      (mul_le_mul_of_nonneg_right (hpdf_bdd x) (by positivity)).trans_eq (by ring)
  have hint_tail : IntegrableOn dom (Icc (a - 1) (a + 1))ᶜ volume := by
    let C₀ : ℝ := (|θ.re - a| + θ.im + 1) / θ.im
    let K : ℝ := 4 * Real.pi⁻¹ * θ.im * C₀ ^ 2 * M * (‖γ‖ + 2) ^ (1 / 2 : ℝ)
    have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) (Ioi (1 / 2 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    obtain ⟨hIoi', hIio'⟩ := integrableOn_abs_sub_rpow_shift (a := a)
      (fun _ ht ↦ by linarith [mem_Ioi.mp ht]) measurableSet_Ioi hIoi
    have hrpow_tail : IntegrableOn (fun x : ℝ ↦ |x - a| ^ (-3 / 2 : ℝ))
        (Icc (a - 1) (a + 1))ᶜ volume :=
      (hIio'.union hIoi').mono_set fun x hx ↦ by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
        exact hx.imp (fun hlt ↦ by change (1 / 2 : ℝ) < a - x; linarith)
          fun hgt ↦ by change (1 / 2 : ℝ) < x - a; linarith
    refine (hrpow_tail.const_mul K).mono' hdom_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
    have hu1 : 1 ≤ |x - a| := by
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hu_pos : 0 < |x - a| := lt_of_lt_of_le one_pos hu1
    rw [Real.norm_of_nonneg (mul_nonneg (cauchyUHPPDFReal_nonneg θ x) (by positivity))]
    have hpdf_tail : cauchyUHPPDFReal θ x ≤
        2 * (Real.pi⁻¹ * θ.im * C₀ ^ 2) * |x - a| ^ (-2 : ℝ) := by
      rw [cauchyUHPPDFReal_apply]
      have htri := abs_add_le (x - θ.re) (θ.re - a); rw [sub_add_sub_cancel] at htri
      have hC₀1 : 1 ≤ C₀ := by
        dsimp only [C₀]; rw [le_div_iff₀ θ.im_pos]; linarith [abs_nonneg (θ.re - a)]
      have hC₀2 : |θ.re - a| ≤ C₀ * θ.im := by
        dsimp only [C₀]; rw [div_mul_cancel₀ _ θ.im_pos.ne']; linarith [θ.im_pos]
      have hlin : |x - a| ≤ C₀ * (|x - θ.re| + θ.im) := by
        nlinarith [abs_nonneg (x - θ.re), θ.im_pos]
      have hden : |x - a| ^ 2 ≤ 2 * C₀ ^ 2 * ((x - θ.re) ^ 2 + θ.im ^ 2) := by
        have hsq : |x - a| ^ 2 ≤ (C₀ * (|x - θ.re| + θ.im)) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) hlin
        have h2 : (|x - θ.re| + θ.im) ^ 2 ≤ 2 * ((x - θ.re) ^ 2 + θ.im ^ 2) := by
          rw [← sq_abs (x - θ.re)]; nlinarith [sq_nonneg (|x - θ.re| - θ.im)]
        nlinarith [sq_nonneg C₀]
      have hinv : ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ ≤ 2 * C₀ ^ 2 * |x - a| ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
          Real.rpow_natCast, mul_comm (2 * C₀ ^ 2), ← div_eq_inv_mul,
          le_div_iff₀ (sq_pos_of_pos hu_pos), inv_mul_le_iff₀ (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
    have hfac_tail : |x - a| ^ (-1 / 2 : ℝ) + (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ) ≤
        2 * (‖γ‖ + 2) ^ (1 / 2 : ℝ) * |x - a| ^ (1 / 2 : ℝ) := by
      have hr1 := Real.rpow_le_rpow_of_exponent_le hu1 (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
      have hr2 : (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ) ≤
          (‖γ‖ + 2) ^ (1 / 2 : ℝ) * |x - a| ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg γ]) (by norm_num)
      have h1le := Real.one_le_rpow (by linarith [norm_nonneg γ] : 1 ≤ ‖γ‖ + 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [Real.rpow_nonneg (abs_nonneg (x - a)) (1 / 2 : ℝ)]
    have hrpow_combine : |x - a| ^ (-2 : ℝ) * |x - a| ^ (1 / 2 : ℝ) = |x - a| ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; norm_num
    exact (mul_le_mul hpdf_tail (mul_le_mul_of_nonneg_left hfac_tail (by positivity))
      (by positivity) (by positivity)).trans_eq (by rw [← hrpow_combine]; dsimp only [K]; ring)
  have hdom_int : Integrable dom volume := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (a - 1) (a + 1))]
    exact hint_mid.union hint_tail
  refine hdom_int.mono' (hpdf_meas.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
    (isQuasiArithmeticGenerator_shiftedLogGen hγ).measurable_ofReal.norm)).aestronglyMeasurable) ?_
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ a by rw [ae_iff]; simp] with x hx
  rw [smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (cauchyUHPPDFReal_nonneg θ x) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left ?_ (cauchyUHPPDFReal_nonneg θ x)
  let w : ℂ := (x : ℂ) + γ
  have hw_ne : w ≠ 0 := fun h0 ↦
    hx (by have hre : x + γ.re = 0 := by simpa [w] using congrArg Complex.re h0
           dsimp only [a]; linarith)
  have him_mem : (uhpLog w).im ∈ Set.Icc 0 Real.pi := by
    have hm : uhpLog w ∈ uhpLog '' closedUHPSlit 0 :=
      ⟨w, mem_closedUHPSlit_iff.mpr ⟨by simp [w, mem_closedUHP_iff.mp hγ], hw_ne⟩, rfl⟩
    rwa [image_uhpLog_closedUHPSlit_zero] at hm
  have hnorm_log : ‖shiftedLogGen γ (x : ℂ)‖ ≤ |Real.log ‖w‖| + Real.pi := by
    rw [shiftedLogGen_apply]; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [re_uhpLog]
    exact add_le_add_right (abs_le.mpr ⟨by linarith [him_mem.1, Real.pi_pos], him_mem.2⟩) _
  have hexp_le : Real.exp ((1 / 2 : ℝ) * ‖shiftedLogGen γ (x : ℂ)‖) ≤
      M * Real.exp ((1 / 2 : ℝ) * |Real.log ‖w‖|) := by
    calc Real.exp ((1 / 2 : ℝ) * ‖shiftedLogGen γ (x : ℂ)‖)
      _ ≤ Real.exp ((1 / 2 : ℝ) * |Real.log ‖w‖| + Real.pi / 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = M * Real.exp ((1 / 2 : ℝ) * |Real.log ‖w‖|) := by rw [Real.exp_add, mul_comm]
  have hxa_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hxa_le_w : |x - a| ≤ ‖w‖ := by
    have hre : w.re = x - a := by simp [w, a, sub_eq_add_neg]
    rw [← hre]; exact Complex.abs_re_le_norm w
  have hw_le_xa : ‖w‖ ≤ |x - a| + ‖γ‖ + 1 := by
    have hre : |w.re| = |x - a| := by simp [w, a, sub_eq_add_neg]
    have him : |w.im| ≤ ‖γ‖ := by simpa [w] using Complex.abs_im_le_norm γ
    linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hr_bound : Real.exp ((1 / 2 : ℝ) * |Real.log ‖w‖|) ≤
      |x - a| ^ (-1 / 2 : ℝ) + (|x - a| + ‖γ‖ + 1) ^ (1 / 2 : ℝ) := by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    by_cases hge1 : 1 ≤ ‖w‖
    · rw [abs_of_nonneg (Real.log_nonneg hge1), mul_comm (1 / 2 : ℝ),
        ← Real.rpow_def_of_pos hw_pos]
      linarith [Real.rpow_le_rpow hw_pos.le hw_le_xa (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.rpow_nonneg (abs_nonneg (x - a)) (-1 / 2 : ℝ)]
    · push Not at hge1
      rw [abs_of_neg (Real.log_neg hw_pos hge1),
        show (1 / 2 : ℝ) * -Real.log ‖w‖ = Real.log ‖w‖ * (-1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos hw_pos]
      linarith [Real.rpow_le_rpow_of_nonpos hxa_pos hxa_le_w (by norm_num : (-1 / 2 : ℝ) ≤ 0),
        Real.rpow_nonneg (by positivity : 0 ≤ |x - a| + ‖γ‖ + 1) (1 / 2 : ℝ)]
  exact hexp_le.trans (mul_le_mul_of_nonneg_left hr_bound (Real.exp_pos _).le)

/-! ### Shifted reciprocal `shiftedInvGen` and Cayley generator `cayleyGen` -/

/-- Shifted reciprocal generator `z ↦ (z + γ)⁻¹` for `γ ∈ ℍ`. -/
noncomputable def shiftedInvGen (γ : ℍ) (z : ℂ) : ℂ := (z + (γ : ℂ))⁻¹

theorem shiftedInvGen_def (γ : ℍ) : shiftedInvGen γ = fun z : ℂ ↦ (z + (γ : ℂ))⁻¹ := by rfl

@[simp]
theorem shiftedInvGen_apply (γ : ℍ) (z : ℂ) : shiftedInvGen γ z = (z + (γ : ℂ))⁻¹ := by rfl

/-- Cayley generator `z ↦ cayleyKernel z β = (z - β) / (z - conj β)` for `β ∈ ℍ`. -/
noncomputable def cayleyGen (β : ℍ) (z : ℂ) : ℂ := cayleyKernel z β

theorem cayleyGen_def (β : ℍ) : cayleyGen β = fun z : ℂ ↦ cayleyKernel z β := by rfl

@[simp]
theorem cayleyGen_apply (β : ℍ) (z : ℂ) : cayleyGen β z = cayleyKernel z β := by rfl

/-- Dual upper-half-plane parameter `-conj γ ∈ ℍ` associated with `γ ∈ ℍ`. -/
noncomputable def negConjUHP (γ : ℍ) : ℍ := ⟨-starRingEnd ℂ (γ : ℂ), by simp [γ.im_pos]⟩

@[simp]
theorem coe_negConjUHP (γ : ℍ) : (negConjUHP γ : ℂ) = -starRingEnd ℂ (γ : ℂ) := by rfl

/-- Exact complex-affine relation between `shiftedInvGen γ` and `cayleyGen (negConjUHP γ)`
away from `-γ`. -/
theorem shiftedInvGen_eq_affine_cayleyGen (γ : ℍ) {z : ℂ} (hz : z + (γ : ℂ) ≠ 0) :
    shiftedInvGen γ z = (-Complex.I / (2 * (γ.im : ℂ))) * (1 - cayleyGen (negConjUHP γ) z) := by
  have hconj : z - starRingEnd ℂ (negConjUHP γ : ℂ) = z + (γ : ℂ) := by
    rw [coe_negConjUHP, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, sub_neg_eq_add]
  have him_ne : (γ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr γ.im_pos.ne'
  have hdiff : (γ : ℂ) - starRingEnd ℂ (γ : ℂ) = 2 * (γ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [shiftedInvGen_apply, cayleyGen_apply, cayleyKernel_apply, hconj, coe_negConjUHP]
  field_simp [hz, him_ne]
  rw [show z + (γ : ℂ) - (z - -starRingEnd ℂ (γ : ℂ)) = (γ : ℂ) - starRingEnd ℂ (γ : ℂ) by ring,
    hdiff]
  calc 2 * (γ.im : ℂ) = -(2 * (γ.im : ℂ) * (Complex.I * Complex.I)) := by
          rw [Complex.I_mul_I]; ring
    _ = -(Complex.I * (2 * (γ.im : ℂ) * Complex.I)) := by ring

private theorem cayleyGen_normSq_sub (β : ℍ) (z : ℂ) :
    Complex.normSq (z - starRingEnd ℂ (β : ℂ)) - Complex.normSq (z - (β : ℂ)) =
      4 * z.im * β.im := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add]; ring

/-- `cayleyGen β z ∈ openUnitDisc` iff `0 < z.im` whenever `-β.im < z.im`. -/
theorem cayleyGen_mem_openUnitDisc_iff {β : ℍ} {z : ℂ} (hz : -β.im < z.im) :
    cayleyGen β z ∈ openUnitDisc ↔ 0 < z.im := by
  have hden : z - starRingEnd ℂ (β : ℂ) ≠ 0 := fun h0 ↦ by
    have him : z.im + β.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h0
    linarith
  rw [mem_openUnitDisc_iff, cayleyGen_apply, cayleyKernel_apply, norm_div,
    div_lt_one (norm_pos_iff.mpr hden), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← sub_pos, cayleyGen_normSq_sub]
  exact ⟨fun h ↦ by by_contra hle; push Not at hle; nlinarith [β.im_pos],
    fun h ↦ by nlinarith [β.im_pos]⟩

/-- `‖cayleyGen β z‖ ≤ 1` iff `0 ≤ z.im` whenever `-β.im < z.im`. -/
theorem norm_cayleyGen_le_one_iff {β : ℍ} {z : ℂ} (hz : -β.im < z.im) :
    ‖cayleyGen β z‖ ≤ 1 ↔ 0 ≤ z.im := by
  have hden : z - starRingEnd ℂ (β : ℂ) ≠ 0 := fun h0 ↦ by
    have him : z.im + β.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h0
    linarith
  rw [cayleyGen_apply, cayleyKernel_apply, norm_div, div_le_one (norm_pos_iff.mpr hden),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← sub_nonneg, cayleyGen_normSq_sub]
  exact ⟨fun h ↦ by by_contra hlt; push Not at hlt; nlinarith [β.im_pos],
    fun h ↦ by nlinarith [β.im_pos]⟩

/-- `cayleyGen β z` never takes the value `1`. -/
theorem cayleyGen_ne_one {β : ℍ} (z : ℂ) : cayleyGen β z ≠ 1 := by
  rw [cayleyGen_apply, cayleyKernel_apply]; intro h1
  by_cases hden : z - starRingEnd ℂ (β : ℂ) = 0
  · rw [hden, div_zero] at h1; exact zero_ne_one h1
  · rw [div_eq_one_iff_eq hden] at h1
    have him : z.im - β.im = z.im + β.im := by
      simpa [sub_neg_eq_add] using congrArg Complex.im h1
    linarith [β.im_pos]

/-- Left inverse `mobiusFromDisc β (cayleyGen β z) = z` for `-β.im < z.im`. -/
theorem mobiusFromDisc_cayleyGen {β : ℍ} {z : ℂ} (hz : -β.im < z.im) :
    mobiusFromDisc β (cayleyGen β z) = z := by
  have hden : z - starRingEnd ℂ (β : ℂ) ≠ 0 := fun h0 ↦ by
    have him : z.im + β.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h0
    linarith
  have him_ne : (β : ℂ) - starRingEnd ℂ (β : ℂ) ≠ 0 := fun h0 ↦ by
    have him : β.im + β.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h0
    linarith [β.im_pos]
  have hne1 : 1 - cayleyGen β z ≠ 0 := sub_ne_zero.mpr (cayleyGen_ne_one z).symm
  rw [mobiusFromDisc_apply, cayleyGen_apply, cayleyKernel_apply]
  rw [cayleyGen_apply, cayleyKernel_apply] at hne1
  field_simp [hden, hne1, him_ne]; ring

/-- Right inverse `cayleyGen β (mobiusFromDisc β w) = w` for `w ≠ 1`. -/
theorem cayleyGen_mobiusFromDisc {β : ℍ} {w : ℂ} (hw : w ≠ 1) :
    cayleyGen β (mobiusFromDisc β w) = w := by
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hdiff : (β : ℂ) - starRingEnd ℂ (β : ℂ) = 2 * (β.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have him_ne : (2 * (β.im : ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.ofReal_ne_zero.mpr β.im_pos.ne']
  rw [cayleyGen_apply, cayleyKernel_apply, mobiusFromDisc_apply,
    show ((β : ℂ) - starRingEnd ℂ (β : ℂ) * w) / (1 - w) - (β : ℂ) =
      w * ((β : ℂ) - starRingEnd ℂ (β : ℂ)) / (1 - w) by field_simp [hw1]; ring,
    show ((β : ℂ) - starRingEnd ℂ (β : ℂ) * w) / (1 - w) - starRingEnd ℂ (β : ℂ) =
      ((β : ℂ) - starRingEnd ℂ (β : ℂ)) / (1 - w) by field_simp [hw1]; ring, hdiff]
  field_simp [hw1, him_ne]
  exact mul_div_cancel_right₀ w (Complex.ofReal_ne_zero.mpr β.im_pos.ne')

/-- Image of `{z : ℂ | 0 < z.im}` under `cayleyGen β` is `openUnitDisc`. -/
theorem image_cayleyGen_upperHalfPlane (β : ℍ) :
    cayleyGen β '' {z : ℂ | 0 < z.im} = openUnitDisc := by
  ext w; simp only [Set.mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨z, hz, rfl⟩; exact (cayleyGen_mem_openUnitDisc_iff (by linarith [β.im_pos])).mpr hz
  · intro hw
    have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
    have hw1 : w ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hw_lt; exact lt_irrefl _ hw_lt
    refine ⟨mobiusFromDisc β w, ?_, cayleyGen_mobiusFromDisc hw1⟩
    rw [im_mobiusFromDisc β hw1]
    exact div_pos (mul_pos β.im_pos (by nlinarith [norm_nonneg w]))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm)))

/-- Image of `closedUHP` under `cayleyGen β` is `Metric.closedBall (0 : ℂ) 1 \ {1}`. -/
theorem image_cayleyGen_closedUHP (β : ℍ) :
    cayleyGen β '' closedUHP = Metric.closedBall (0 : ℂ) 1 \ {1} := by
  ext w
  simp only [Set.mem_image, mem_closedUHP_iff, Set.mem_sdiff, Metric.mem_closedBall,
    dist_zero_right, Set.mem_singleton_iff]; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(norm_cayleyGen_le_one_iff (by linarith [β.im_pos])).mpr hz, cayleyGen_ne_one z⟩
  · rintro ⟨hw_le, hw1⟩
    refine ⟨mobiusFromDisc β w, ?_, cayleyGen_mobiusFromDisc hw1⟩
    rw [im_mobiusFromDisc β hw1]
    exact div_nonneg (mul_nonneg β.im_pos.le (by nlinarith [norm_nonneg w])) (sq_nonneg _)

private theorem convex_closedBall_diff_one : Convex ℝ (Metric.closedBall (0 : ℂ) 1 \ {1}) := by
  rintro w₁ ⟨hw₁, hne₁⟩ w₂ ⟨hw₂, hne₂⟩ a b ha hb hab
  refine ⟨(convex_closedBall (0 : ℂ) 1) hw₁ hw₂ ha hb hab, fun h1 ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  have hre : a * w₁.re + b * w₂.re = 1 := by simpa using congrArg Complex.re h1
  have hre₁ : w₁.re ≤ 1 := (Complex.re_le_norm w₁).trans hw₁
  have hre₂ : w₂.re ≤ 1 := (Complex.re_le_norm w₂).trans hw₂
  have eq1 : ∀ w : ℂ, ‖w‖ ≤ 1 → w.re = 1 → w = 1 := fun w hw hrew ↦ by
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    exact Complex.ext (by simp [hrew]) (by simp; nlinarith [sq_nonneg w.im])
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; exact hne₂ (eq1 w₂ hw₂ (by linarith))
  · exact hne₁ (eq1 w₁ hw₁ (by nlinarith))

private theorem tendsto_div_norm_closedUHP_of_bdd {f : ℂ → ℂ} {C : ℝ}
    (hC : ∀ z ∈ closedUHP, ‖f z‖ ≤ C) :
    Tendsto (fun z : ℂ ↦ f z / (‖z‖ : ℂ)) (Filter.cocompact ℂ ⊓ 𝓟 closedUHP) (𝓝 0) := by
  have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖) (Filter.cocompact ℂ ⊓ 𝓟 closedUHP) atTop := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_cobounded_atTop.mono_left inf_le_left
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C).div_atTop tendsto_id).comp hnorm_top)
  rw [Filter.eventually_inf_principal, ← Metric.cobounded_eq_cocompact]
  refine (Filter.HasBasis.cobounded_of_norm Filter.atTop_basis).eventually_iff.mpr
    ⟨1, trivial, fun z hz hUHP ↦ ?_⟩
  rw [mem_preimage, mem_Ici] at hz
  have hz_pos : 0 < ‖z‖ := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
  exact div_le_div_of_nonneg_right (hC z hUHP) hz_pos.le

private theorem tendsto_sub_mul_closedUHP_of_bdd {f : ℂ → ℂ} {α : ℂ} {C : ℝ}
    (hC : ∀ z ∈ closedUHP, ‖f z‖ ≤ C) :
    Tendsto (fun z : ℂ ↦ (z - α) * f z) (𝓝[closedUHP] α) (𝓝 0) := by
  have hc : Continuous (fun z : ℂ ↦ ‖z - α‖ * C) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).mul continuous_const
  have htend := hc.continuousWithinAt (s := closedUHP) (x := α).tendsto
  rw [sub_self, norm_zero, zero_mul] at htend
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)

/-- For every `β ∈ ℍ`, `cayleyGen β` is a quasi-arithmetic generator with excluded point
`-(β.im / 2 : ℝ) * Complex.I` and domain `{z : ℂ | -(3 * β.im / 4) < z.im}`. -/
theorem isQuasiArithmeticGenerator_cayleyGen (β : ℍ) :
    IsQuasiArithmeticGenerator (-(β.im / 2 : ℝ) * Complex.I)
      {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) where
  im_nonpos := by have := β.im_pos; simp; linarith
  isOpen_domain := isOpen_lt continuous_const Complex.continuous_im
  isPreconnected_domain :=
    ((convex_Ioi (-(3 * β.im / 4))).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  subset_domain := fun z hz ↦ by
    rw [mem_closedUHPSlit_iff] at hz; simp only [mem_ofPred_eq]; linarith [hz.1, β.im_pos]
  differentiableOn := by
    rw [cayleyGen_def]; simp_rw [cayleyKernel_apply]
    refine ((differentiableOn_id.sub (differentiableOn_const (β : ℂ))).div
      (differentiableOn_id.sub (differentiableOn_const (starRingEnd ℂ (β : ℂ)))) fun z hz h0 ↦ ?_)
    have him : z.im + β.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h0
    have hz' : -(3 * β.im / 4) < z.im := hz; linarith [β.im_pos]
  injOn := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hz₁' : -β.im < z₁.im := by have : -(3 * β.im / 4) < z₁.im := hz₁; linarith [β.im_pos]
    have hz₂' : -β.im < z₂.im := by have : -(3 * β.im / 4) < z₂.im := hz₂; linarith [β.im_pos]
    rw [← mobiusFromDisc_cayleyGen hz₁', hEq, mobiusFromDisc_cayleyGen hz₂']
  convex_image := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [β.im_pos]), image_cayleyGen_closedUHP]
    exact convex_closedBall_diff_one
  tendsto_sub_mul_zero := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [β.im_pos])]
    exact tendsto_sub_mul_closedUHP_of_bdd (f := cayleyGen β) (C := 1) fun _ hz ↦
      (norm_cayleyGen_le_one_iff (by linarith [mem_closedUHP_iff.mp hz, β.im_pos])).mpr
        (mem_closedUHP_iff.mp hz)
  tendsto_div_norm_atTop := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [β.im_pos])]
    exact tendsto_div_norm_closedUHP_of_bdd (f := cayleyGen β) (C := 1) fun _ hz ↦
      (norm_cayleyGen_le_one_iff (by linarith [mem_closedUHP_iff.mp hz, β.im_pos])).mpr
        (mem_closedUHP_iff.mp hz)

/-- Every `cayleyGen β` (`β ∈ ℍ`) satisfies `HasExpMoment θ` for every `θ ∈ ℍ`. -/
theorem hasExpMoment_cayleyGen (β θ : ℍ) : HasExpMoment θ (cayleyGen β) := by
  rw [hasExpMoment_iff]; refine ⟨1, zero_lt_one, ?_⟩; simp_rw [one_mul]
  refine (integrable_const (Real.exp 1)).mono'
    (isQuasiArithmeticGenerator_cayleyGen β).measurable_ofReal.norm.exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        ((norm_cayleyGen_le_one_iff (by simp; linarith [β.im_pos])).mpr (by simp)))

private theorem norm_shiftedInvGen_le_of_mem_closedUHP (γ : ℍ) {z : ℂ} (hz : z ∈ closedUHP) :
    ‖shiftedInvGen γ z‖ ≤ γ.im⁻¹ := by
  rw [shiftedInvGen_apply, norm_inv]
  have him : γ.im ≤ (z + (γ : ℂ)).im := by
    simp only [Complex.add_im, UpperHalfPlane.coe_im]; linarith [mem_closedUHP_iff.mp hz]
  exact inv_anti₀ γ.im_pos ((him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _))

/-- For every `γ ∈ ℍ`, `shiftedInvGen γ` is a quasi-arithmetic generator with excluded point
`-(γ.im / 2 : ℝ) * Complex.I` and domain `{z : ℂ | -(3 * γ.im / 4) < z.im}`. -/
theorem isQuasiArithmeticGenerator_shiftedInvGen (γ : ℍ) :
    IsQuasiArithmeticGenerator (-(γ.im / 2 : ℝ) * Complex.I)
      {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) where
  im_nonpos := by have := γ.im_pos; simp; linarith
  isOpen_domain := isOpen_lt continuous_const Complex.continuous_im
  isPreconnected_domain :=
    ((convex_Ioi (-(3 * γ.im / 4))).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  subset_domain := fun z hz ↦ by
    rw [mem_closedUHPSlit_iff] at hz; simp only [mem_ofPred_eq]; linarith [hz.1, γ.im_pos]
  differentiableOn :=
    (differentiableOn_id.add (differentiableOn_const _)).inv fun z hz h0 ↦ by
      have him : z.im + γ.im = 0 := by simpa using congrArg Complex.im h0
      have hz' : -(3 * γ.im / 4) < z.im := hz; linarith [γ.im_pos]
  injOn := fun _ _ _ _ hEq ↦ add_right_cancel (inv_inj.mp hEq)
  convex_image := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [γ.im_pos])]
    let c : ℂ := -Complex.I / (2 * (γ.im : ℂ))
    have hne_uhp : ∀ z ∈ closedUHP, z + (γ : ℂ) ≠ 0 := fun z hz h0 ↦ by
      have him : z.im + γ.im = 0 := by simpa using congrArg Complex.im h0
      linarith [mem_closedUHP_iff.mp hz, γ.im_pos]
    have himg : shiftedInvGen γ '' closedUHP =
        (fun w : ℂ ↦ c * (1 - w)) '' (cayleyGen (negConjUHP γ) '' closedUHP) := by
      ext y; simp only [Set.mem_image]; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨cayleyGen (negConjUHP γ) z, ⟨z, hz, rfl⟩,
          (shiftedInvGen_eq_affine_cayleyGen γ (hne_uhp z hz)).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, shiftedInvGen_eq_affine_cayleyGen γ (hne_uhp z hz)⟩
    rw [himg, image_cayleyGen_closedUHP]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, convex_closedBall_diff_one hw₁ hw₂ ha hb hab, ?_⟩
    simp only [Complex.real_smul]
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (norm := ring) (-c) * hab'
  tendsto_sub_mul_zero := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [γ.im_pos])]
    exact tendsto_sub_mul_closedUHP_of_bdd (f := shiftedInvGen γ) (C := γ.im⁻¹) fun _ hz ↦
      norm_shiftedInvGen_le_of_mem_closedUHP γ hz
  tendsto_div_norm_atTop := by
    rw [closedUHPSlit_eq_closedUHP_of_im_neg (by simp [γ.im_pos])]
    exact tendsto_div_norm_closedUHP_of_bdd (f := shiftedInvGen γ) (C := γ.im⁻¹) fun _ hz ↦
      norm_shiftedInvGen_le_of_mem_closedUHP γ hz

/-- Every `shiftedInvGen γ` (`γ ∈ ℍ`) satisfies `HasExpMoment θ` for every `θ ∈ ℍ`. -/
theorem hasExpMoment_shiftedInvGen (γ θ : ℍ) : HasExpMoment θ (shiftedInvGen γ) := by
  rw [hasExpMoment_iff]; refine ⟨1, zero_lt_one, ?_⟩; simp_rw [one_mul]
  refine (integrable_const (Real.exp γ.im⁻¹)).mono'
    (isQuasiArithmeticGenerator_shiftedInvGen γ).measurable_ofReal.norm.exp.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (norm_shiftedInvGen_le_of_mem_closedUHP γ (mem_closedUHP_iff.mpr (by simp))))

/-- Exact equality of quasi-arithmetic means generated by `shiftedInvGen γ` and
`cayleyGen ⟨-conj γ, _⟩` (Section 1.1, lines 147–149). -/
theorem quasiArithTuple_shiftedInvGen_eq_cayleyGen (γ : ℍ) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) :
    quasiArithTuple {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) x =
      quasiArithTuple {z : ℂ | -(3 * (negConjUHP γ).im / 4) < z.im}
        (cayleyGen (negConjUHP γ)) x := by
  let β : ℍ := negConjUHP γ
  let U : Set ℂ := {z : ℂ | -(3 * γ.im / 4) < z.im}
  have hβ_gen := isQuasiArithmeticGenerator_cayleyGen β
  have hγ_gen := isQuasiArithmeticGenerator_shiftedInvGen γ
  have hαβ : (-(β.im / 2 : ℝ) * Complex.I).im < 0 := by simp [β.im_pos]
  have hxβ : ∀ j : Fin n, (x j : ℂ) ≠ -(β.im / 2 : ℝ) * Complex.I := fun _ hEq ↦ by
    have him : (0 : ℝ) = -(β.im / 2) := by simpa using congrArg Complex.im hEq
    linarith [β.im_pos]
  obtain ⟨hz₁_slit, hfz₁⟩ := quasiArithTuple_mem_closedUHPSlit hβ_gen hn hxβ
  rw [closedUHPSlit_eq_closedUHP_of_im_neg hαβ] at hz₁_slit
  let z₁ : ℂ := quasiArithTuple {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) x
  have hz₁_U : z₁ ∈ U := by
    simp only [U, mem_ofPred_eq]; linarith [mem_closedUHP_iff.mp hz₁_slit, γ.im_pos]
  have hne_z₁ : z₁ + (γ : ℂ) ≠ 0 := fun h0 ↦ by
    have him : z₁.im + γ.im = 0 := by simpa using congrArg Complex.im h0
    linarith [mem_closedUHP_iff.mp hz₁_slit, γ.im_pos]
  let c : ℂ := -Complex.I / (2 * (γ.im : ℂ))
  have hmean_eq : sampleGenMean (shiftedInvGen γ) x = c * (1 - sampleGenMean (cayleyGen β) x) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [sampleGenMean_apply]
    have hterm : ∀ j : Fin n, shiftedInvGen γ (x j : ℂ) = c * (1 - cayleyGen β (x j : ℂ)) :=
      fun _ ↦ shiftedInvGen_eq_affine_cayleyGen γ fun h0 ↦ by
        have him : γ.im = 0 := by simpa using congrArg Complex.im h0
        linarith [γ.im_pos]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn_ne]
  have hfz₁_inv : shiftedInvGen γ z₁ = sampleGenMean (shiftedInvGen γ) x := by
    rw [shiftedInvGen_eq_affine_cayleyGen γ hne_z₁,
      show cayleyGen β z₁ = sampleGenMean (cayleyGen β) x from hfz₁, hmean_eq]
  rw [quasiArithTuple_apply, ← hfz₁_inv, genInv_apply_image hγ_gen.injOn hz₁_U]

end Papers.arxiv_2104_06112
