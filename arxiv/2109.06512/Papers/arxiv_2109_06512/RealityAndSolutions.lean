module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_06512.FirstIntegralPDE

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Pfaff Reality Symmetry, Implicit Function Theorem Solutions, and Trajectory Witnesses

This module develops the Pfaff conjugation reality symmetry and local Implicit Function Theorem
for Kudashev's Abel equation from Section 2 of B. I. Suleimanov and A. M. Shavlukov,
*Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries equation*
(`arXiv:2109.06512v1`), under standard Lean axioms:

1. **Pfaff conjugation symmetry and exact reality on `abDomainℝ`**:
   - Complex conjugation and Pfaff identities for `coeffC1`, `hgSol1`, `hgSol2`, and their
     derivatives (`coeffC1_conj_eq_pfaff`, `hgSol1_pfaff`, `deriv_hgSol1_pfaff`,
     `cpow_one_third_pfaff_pos`, `cpow_one_third_pfaff_neg`, `hgSol2_pfaff_pos`,
     `hgSol2_pfaff_neg`, `deriv_hgSol2_pfaff_pos`, `deriv_hgSol2_pfaff_neg`), proving that
     `Complex.exp (∓ Complex.I * Real.pi / 3) * suleimanovFirstIntegral R z` is real-valued on
     `abDomainℝ` (`im_exp_neg_pi_div_three_mul_suleimanovFirstIntegral`,
     `im_exp_pos_pi_div_three_mul_suleimanovFirstIntegral`) and defining the real-valued rotated
     first integral `suleimanovRealFirstIntegral`.
2. **Local general solutions of Abel's equation via the Implicit Function Theorem**:
   - Complex holomorphic Implicit Function Theorem (`exists_isAbelODESolℂ_of_firstIntegral`): near
     any `(R₀, z₀) ∈ abDomainℂ` with `partialZCoeffPoly R₀ z₀ (i √15 branchSqrt R₀) ≠ 0`, the
     level sets `suleimanovFirstIntegral R (z R) = C` locally determine a 1-parameter family of
     holomorphic solutions of Abel's equation Eq. (2.6).
   - Real smooth Implicit Function Theorem (`exists_isAbelODESol_of_realFirstIntegral`): near any
     `(R₀, z₀) ∈ abDomainℝ` with `partialZCoeffPoly R₀ z₀ (i √15 branchSqrt R₀) ≠ 0`, the real
     level sets `suleimanovRealFirstIntegral σ R (z R) = c` locally determine a 1-parameter family
     of smooth solutions `z(R)` of Abel's equation Eq. (2.6).

## Main declarations

* `coeffC1_conj_eq_pfaff`, `hgSol1_pfaff`, `deriv_hgSol1_pfaff`, `cpow_one_third_pfaff_pos`,
  `cpow_one_third_pfaff_neg`, `hgSol2_pfaff_pos`, `hgSol2_pfaff_neg`, `deriv_hgSol2_pfaff_pos`,
  `deriv_hgSol2_pfaff_neg`, `coeffC1_im_ne_zero_of_mem_abDomainℝ`,
  `im_exp_neg_pi_div_three_mul_suleimanovFirstIntegral`,
  `im_exp_pos_pi_div_three_mul_suleimanovFirstIntegral`.
* `suleimanovRealFirstIntegral`, `suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos`,
  `suleimanovFirstIntegral_eq_cexp_mul_real_of_im_neg`.
* `exists_isAbelODESolℂ_of_firstIntegral`, `exists_isAbelODESol_of_realFirstIntegral`.

## Source correspondence

* `main.tex` (Abstract, Section 2, `arXiv:2109.06512v1`):
  - Reality of `exp(∓ i π / 3) * I(R, z)` on real trajectories:
    `im_exp_neg_pi_div_three_mul_suleimanovFirstIntegral`,
    `im_exp_pos_pi_div_three_mul_suleimanovFirstIntegral`, `suleimanovRealFirstIntegral`.
  - General solution depending on an arbitrary parameter via the Implicit Function Theorem:
    `exists_isAbelODESolℂ_of_firstIntegral`, `exists_isAbelODESol_of_realFirstIntegral`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped ContDiff Topology

/-! ### 1. Pfaff Conjugation Symmetry and Exact Reality on `abDomainℝ` -/

/-- Complex conjugation acts on `coeffC1` for real `(R, z)` (`1 / 3 < R ^ 2`) as the Pfaff
Möbius involution `w ↦ w / (w - 1)`. -/
theorem coeffC1_conj_eq_pfaff {R z : ℝ} (hR : 1 / 3 < R ^ 2) :
    star (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))) =
      coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) /
        (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) - 1) := by
  rw [coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq (R : ℂ))
    (coeffB1_ne_zero_of_real hR) (coeffB2_ne_zero_of_real hR)]
  set Y : ℝ := 2 * (3 * R ^ 2 - 1) * Real.sqrt 15 * Real.sqrt (3 * R ^ 4 - R ^ 2)
  set X : ℝ := 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2
  have hY_pos : 0 < Y := by
    have h3R : 0 < 3 * R ^ 2 - 1 := by linarith
    have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have hsrad : 0 < Real.sqrt (3 * R ^ 4 - R ^ 2) :=
      Real.sqrt_pos.mpr (three_mul_pow_four_sub_sq_pos hR)
    dsimp only [Y]; positivity
  have hnum_eq : coreCNum (R : ℂ) (branchSqrt (R : ℂ)) = (2 * Y : ℂ) * Complex.I := by
    rw [coreCNum_def, branchSqrt_ofReal_eq hR]; dsimp only [Y]; push_cast; ring
  have hden_eq : coreCDen (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) = (X : ℂ) + (Y : ℂ) * Complex.I := by
    rw [coreCDen_def, coeffB1_def, branchSqrt_ofReal_eq hR]; dsimp only [X, Y]; push_cast; ring
  rw [hnum_eq, hden_eq]
  have hstar_num : star ((2 * Y : ℂ) * Complex.I) = -(2 * Y : ℂ) * Complex.I := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  have hstar_den : star ((X : ℂ) + (Y : ℂ) * Complex.I) = (X : ℂ) - (Y : ℂ) * Complex.I := by
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  have hden_ne : (X : ℂ) + (Y : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hsden_ne : (X : ℂ) - (Y : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hyx_ne : (Y : ℂ) * Complex.I - (X : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have h2 : (2 * (Y : ℂ) * Complex.I) / ((X : ℂ) + (Y : ℂ) * Complex.I) - 1 =
      ((Y : ℂ) * Complex.I - (X : ℂ)) / ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    field_simp [hden_ne]; ring
  rw [star_div₀, hstar_num, hstar_den, h2, div_div_div_cancel_right₀ hden_ne,
    div_eq_div_iff hsden_ne hyx_ne]
  ring

/-- Pfaff transformation identity for `hgSol1`. -/
theorem hgSol1_pfaff {y : ℂ} (hy : ‖y‖ < 1) (hy' : ‖y / (y - 1)‖ < 1) :
    hgSol1 (y / (y - 1)) = (1 - y) ^ (-7 / 6 : ℂ) * (hgSol1 y - 6 * y * deriv hgSol1 y) := by
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h1y_re : 0 < (1 - y).re := Complex.re_one_sub_pos_of_norm_lt_one hy
  have h1y_ne : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1y_re)
  set w : ℂ := y / (y - 1)
  have hw1 : w - 1 ≠ 0 := by
    dsimp only [w]
    intro h0
    have := div_eq_one_iff_eq (sub_ne_zero.mpr hy_ne1) |>.mp (sub_eq_zero.mp h0)
    exact one_ne_zero (by linear_combination this)
  have hww : w / (w - 1) = y := by
    dsimp only [w]
    field_simp [sub_ne_zero.mpr hy_ne1, hw1]
    ring
  have h1w : 1 - w = (1 - y)⁻¹ := by
    dsimp only [w]
    field_simp [sub_ne_zero.mpr hy_ne1, h1y_ne]
    ring
  have harg : (1 - y).arg ≠ Real.pi := fun h ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp h).1, h1y_re]
  have hpfaff := Complex.ordinaryHypergeometric_pfaff_transform (-7 / 6 : ℂ) (-1 / 6 : ℂ)
    two_thirds_add_nat_ne_zero hy' (by rwa [hww])
  rw [hww, h1w, Complex.inv_cpow (1 - y) (-(-7 / 6 : ℂ)) harg,
    show -(-7 / 6 : ℂ) = 7 / 6 by ring, ← Complex.cpow_neg (1 - y) (7 / 6 : ℂ),
    show (2 / 3 : ℂ) - (-1 / 6 : ℂ) = (-1 / 6 : ℂ) + 1 by norm_num] at hpfaff
  have hshift := ordinaryHypergeometric_add_one_second_div (-7 / 6 : ℂ) (b := (-1 / 6 : ℂ))
    (by norm_num) two_thirds_add_nat_ne_zero hy
  have hdiv : y / (-1 / 6 : ℂ) = -6 * y := by field_simp
  rw [hgSol1_apply, hgSol1_apply, hgSol1_def, hpfaff, hshift, hdiv]
  ring_nf

private lemma deriv_pfaff_of_cleared_ode {f : ℂ → ℂ} {C y : ℂ}
    (hf_ana_y : AnalyticAt ℂ f y) (hf_ana_w : AnalyticAt ℂ f (y / (y - 1)))
    (hy : ‖y‖ < 1)
    (heq : (fun w ↦ f (w / (w - 1))) =ᶠ[𝓝 y]
      fun w ↦ C * (1 - w) ^ (-7 / 6 : ℂ) * (f w - 6 * w * deriv f w))
    (hode : 36 * y * (1 - y) * deriv (deriv f) y = 7 * f y - 12 * (2 + y) * deriv f y) :
    deriv f (y / (y - 1)) = C * (1 - y) ^ (-1 / 6 : ℂ) * deriv f y := by
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h1y_slit : 1 - y ∈ Complex.slitPlane := Complex.slitPlane_one_sub_of_norm_lt_one hy
  have h1y_ne : 1 - y ≠ 0 := Complex.slitPlane_ne_zero h1y_slit
  have hu : HasDerivAt (fun w : ℂ ↦ w / (w - 1)) (-1 / (1 - y) ^ 2) y := by
    have h := (hasDerivAt_id y).fun_div ((hasDerivAt_id y).sub_const 1) (sub_ne_zero.mpr hy_ne1)
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp [sub_ne_zero.mpr hy_ne1, h1y_ne]
    ring
  have hlhs := hf_ana_w.differentiableAt.hasDerivAt.comp y hu
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-7 / 6 : ℂ))
      ((7 / 6 : ℂ) * (1 - y) ^ (-13 / 6 : ℂ)) y := by
    have h := (Complex.hasStrictDerivAt_cpow_const (x := 1 - y) (c := (-7 / 6 : ℂ))
      h1y_slit).hasDerivAt.comp y ((hasDerivAt_id y).const_sub 1)
    refine h.congr_deriv ?_
    rw [show (-7 / 6 : ℂ) - 1 = -13 / 6 by norm_num]
    ring
  have hinner : HasDerivAt (fun w : ℂ ↦ f w - 6 * w * deriv f w)
      (-5 * deriv f y - 6 * y * deriv (deriv f) y) y := by
    have h1 := hf_ana_y.differentiableAt.hasDerivAt
    have h2 := ((hasDerivAt_id y).const_mul (6 : ℂ)).fun_mul
      hf_ana_y.deriv.differentiableAt.hasDerivAt
    simp only [id_eq] at h2
    exact (h1.sub h2).congr_deriv (by ring)
  have hrhs := (hcpow.fun_mul hinner).const_mul C
  have heq_deriv : deriv (fun w ↦ f (w / (w - 1))) y =
      deriv (fun w ↦ C * ((1 - w) ^ (-7 / 6 : ℂ) * (f w - 6 * w * deriv f w))) y := by
    simpa only [mul_assoc] using heq.deriv_eq
  dsimp only [Function.comp_def] at hlhs
  rw [hlhs.deriv, hrhs.deriv] at heq_deriv
  have hpow1 : (1 - y) ^ (-7 / 6 : ℂ) = (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) := by
    calc (1 - y) ^ (-7 / 6 : ℂ) = (1 - y) ^ ((-13 / 6 : ℂ) + (1 : ℂ)) := by ring_nf
      _ = (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) ^ (1 : ℂ) := Complex.cpow_add _ _ h1y_ne
      _ = (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) := by rw [Complex.cpow_one]
  have hdd : 6 * y * (1 - y) * deriv (deriv f) y =
      (7 / 6 : ℂ) * f y - 2 * (2 + y) * deriv f y := by
    linear_combination hode / 6
  have hrhs_simp :
      C * ((7 / 6 : ℂ) * (1 - y) ^ (-13 / 6 : ℂ) * (f y - 6 * y * deriv f y) +
        (1 - y) ^ (-7 / 6 : ℂ) * (-5 * deriv f y - 6 * y * deriv (deriv f) y)) =
      -(C * (1 - y) ^ (-13 / 6 : ℂ) * deriv f y) := by
    rw [hpow1]
    linear_combination C * (1 - y) ^ (-13 / 6 : ℂ) * (-hdd)
  rw [hrhs_simp] at heq_deriv
  have hpow2 : (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) ^ 2 = (1 - y) ^ (-1 / 6 : ℂ) := by
    calc (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) ^ (2 : ℕ)
        = (1 - y) ^ (-13 / 6 : ℂ) * (1 - y) ^ ((2 : ℕ) : ℂ) := by rw [Complex.cpow_natCast]
      _ = (1 - y) ^ ((-13 / 6 : ℂ) + ((2 : ℕ) : ℂ)) := (Complex.cpow_add _ _ h1y_ne).symm
      _ = (1 - y) ^ (-1 / 6 : ℂ) := by push_cast; ring_nf
  have hmul' : deriv f (y / (y - 1)) =
      -((deriv f (y / (y - 1)) * (-1 / (1 - y) ^ 2)) * (1 - y) ^ 2) := by
    field_simp [h1y_ne]
  rw [hmul', heq_deriv, ← hpow2]
  ring

/-- Pfaff transformation identity for `deriv hgSol1`. -/
theorem deriv_hgSol1_pfaff {y : ℂ} (hy : ‖y‖ < 1) (hy' : ‖y / (y - 1)‖ < 1) :
    deriv hgSol1 (y / (y - 1)) = (1 - y) ^ (-1 / 6 : ℂ) * deriv hgSol1 y := by
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h1 : ∀ᶠ w : ℂ in 𝓝 y, ‖w‖ < 1 :=
    continuous_norm.continuousAt (isOpen_Iio.mem_nhds hy)
  have h2 : ∀ᶠ w : ℂ in 𝓝 y, ‖w / (w - 1)‖ < 1 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ ‖w / (w - 1)‖) y :=
      (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hy_ne1)).norm
    exact hcont (isOpen_Iio.mem_nhds hy')
  have hev : (fun w ↦ hgSol1 (w / (w - 1))) =ᶠ[𝓝 y]
      fun w ↦ (1 : ℂ) * (1 - w) ^ (-7 / 6 : ℂ) * (hgSol1 w - 6 * w * deriv hgSol1 w) := by
    filter_upwards [h1, h2] with w hw1 hw2
    rw [one_mul]
    exact hgSol1_pfaff hw1 hw2
  have hode := hgSol1_cleared_ode one_ne_zero (div_one y).symm hy
  simp only [mul_one, one_pow] at hode
  have hd := deriv_pfaff_of_cleared_ode (analyticAt_hgSol1 hy) (analyticAt_hgSol1 hy') hy hev hode
  rwa [one_mul] at hd

private lemma cpow_one_third_pfaff_branch {y : ℂ} (hy : ‖y‖ < 1)
    (hy_im_ne : y.im ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (harg_bound : -Real.pi < y.arg - (1 - y).arg - σ * Real.pi ∧
      y.arg - (1 - y).arg - σ * Real.pi ≤ Real.pi) :
    (y / (y - 1)) ^ (1 / 3 : ℂ) =
      Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) *
        y ^ (1 / 3 : ℂ) * (1 - y) ^ (-1 / 3 : ℂ) := by
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hy_im_ne; exact hy_im_ne rfl
  have h1y_re : 0 < (1 - y).re := Complex.re_one_sub_pos_of_norm_lt_one hy
  have h1y0 : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1y_re)
  have hy1_ne : y - 1 ≠ 0 := fun h ↦ h1y0 (by linear_combination -h)
  have hdiv0 : y / (y - 1) ≠ 0 := div_ne_zero hy0 hy1_ne
  set w : ℂ := Complex.log y - Complex.log (1 - y) - (σ : ℂ) * Complex.I * Real.pi
  have hexp_pi : Complex.exp (-((σ : ℂ) * Complex.I * Real.pi)) = -1 := by
    rcases hσ with rfl | rfl
    · simpa [mul_comm (Real.pi : ℂ) Complex.I, mul_assoc] using Complex.exp_neg_pi_mul_I
    · simpa [mul_comm (Real.pi : ℂ) Complex.I, mul_assoc] using Complex.exp_pi_mul_I
  have hexp_w : Complex.exp w = y / (y - 1) := by
    dsimp only [w]
    rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_log hy0, Complex.exp_log h1y0, hexp_pi]
    field_simp [h1y0, hy1_ne]
    ring
  have him_w : w.im = y.arg - (1 - y).arg - σ * Real.pi := by
    dsimp only [w]
    simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hlog : Complex.log (y / (y - 1)) = w := by
    rw [← hexp_w]
    exact Complex.log_exp (by rw [him_w]; exact harg_bound.1) (by rw [him_w]; exact harg_bound.2)
  rw [Complex.cpow_def_of_ne_zero hdiv0, Complex.cpow_def_of_ne_zero hy0,
    Complex.cpow_def_of_ne_zero h1y0, hlog]
  dsimp only [w]
  rw [show (Complex.log y - Complex.log (1 - y) - (σ : ℂ) * Complex.I * Real.pi) * (1 / 3 : ℂ) =
      -(σ : ℂ) * Complex.I * Real.pi / 3 + Complex.log y * (1 / 3 : ℂ) +
        Complex.log (1 - y) * (-1 / 3 : ℂ) by ring,
    Complex.exp_add, Complex.exp_add]

/-- Branch identity for `(y / (y - 1)) ^ (1 / 3)` in the upper half-plane (`0 < y.im`). -/
theorem cpow_one_third_pfaff_pos {y : ℂ} (hy_im : 0 < y.im) (hy_re : 0 < y.re) (hy : ‖y‖ < 1) :
    (y / (y - 1)) ^ (1 / 3 : ℂ) =
      Complex.exp (-Complex.I * Real.pi / 3) * y ^ (1 / 3 : ℂ) * (1 - y) ^ (-1 / 3 : ℂ) := by
  have hy_arg_nn : 0 ≤ y.arg := Complex.arg_nonneg_iff.mpr hy_im.le
  have hy_arg_lt : y.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy_re))).2
  have h1y_re : 0 < (1 - y).re := Complex.re_one_sub_pos_of_norm_lt_one hy
  have h1y_im : (1 - y).im < 0 := by simp [hy_im]
  have h1y_arg_neg : (1 - y).arg < 0 := Complex.arg_neg_iff.mpr h1y_im
  have h1y_arg_gt : -(Real.pi / 2) < (1 - y).arg :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1y_re))).1
  have h := cpow_one_third_pfaff_branch hy hy_im.ne' (Or.inl rfl)
    ⟨by linarith, by linarith [Real.pi_pos]⟩
  simpa using h

/-- Branch identity for `(y / (y - 1)) ^ (1 / 3)` in the lower half-plane (`y.im < 0`). -/
theorem cpow_one_third_pfaff_neg {y : ℂ} (hy_im : y.im < 0) (hy_re : 0 < y.re) (hy : ‖y‖ < 1) :
    (y / (y - 1)) ^ (1 / 3 : ℂ) =
      Complex.exp (Complex.I * Real.pi / 3) * y ^ (1 / 3 : ℂ) * (1 - y) ^ (-1 / 3 : ℂ) := by
  have hy_arg_neg : y.arg < 0 := Complex.arg_neg_iff.mpr hy_im
  have hy_arg_gt : -(Real.pi / 2) < y.arg :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy_re))).1
  have h1y_re : 0 < (1 - y).re := Complex.re_one_sub_pos_of_norm_lt_one hy
  have h1y_im : 0 ≤ (1 - y).im := by simp [hy_im.le]
  have h1y_arg_nn : 0 ≤ (1 - y).arg := Complex.arg_nonneg_iff.mpr h1y_im
  have h1y_arg_lt : (1 - y).arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1y_re))).2
  have h := cpow_one_third_pfaff_branch hy hy_im.ne (Or.inr rfl)
    ⟨by linarith [Real.pi_pos], by linarith⟩
  simpa using h

private lemma pfaff_im_ne_zero {y : ℂ} (hy_im : y.im ≠ 0) (hy_ne1 : y ≠ 1) :
    (y / (y - 1)).im ≠ 0 := by
  have hy1_ne : y - 1 ≠ 0 := sub_ne_zero.mpr hy_ne1
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq (y - 1) := Complex.normSq_pos.mpr hy1_ne
  rw [← sub_div, div_ne_zero_iff]
  refine ⟨?_, hns.ne'⟩
  have hnum : y.im * (y - 1).re - y.re * (y - 1).im = -y.im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
  rw [hnum]
  exact neg_ne_zero.mpr hy_im

private lemma hgSol2_pfaff_core {y : ℂ} (hy : ‖y‖ < 1)
    (hy' : ‖y / (y - 1)‖ < 1) (hy_im_ne : y.im ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hcpow : (y / (y - 1)) ^ (1 / 3 : ℂ) =
      Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) *
        y ^ (1 / 3 : ℂ) * (1 - y) ^ (-1 / 3 : ℂ)) :
    hgSol2 (y / (y - 1)) =
      Complex.exp ((σ : ℂ) * 2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-7 / 6 : ℂ) *
        (hgSol2 y - 6 * y * deriv hgSol2 y) := by
  have hy_slit : y ∈ Complex.slitPlane := Or.inr hy_im_ne
  have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy_slit
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h1y_re : 0 < (1 - y).re := Complex.re_one_sub_pos_of_norm_lt_one hy
  have h1y_ne : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h1y_re)
  set w : ℂ := y / (y - 1)
  have hw1 : w - 1 ≠ 0 := by
    dsimp only [w]
    intro h0
    have := div_eq_one_iff_eq (sub_ne_zero.mpr hy_ne1) |>.mp (sub_eq_zero.mp h0)
    exact one_ne_zero (by linear_combination this)
  have hww : w / (w - 1) = y := by
    dsimp only [w]; field_simp [sub_ne_zero.mpr hy_ne1, hw1]; ring
  have h1w : 1 - w = (1 - y)⁻¹ := by
    dsimp only [w]; field_simp [sub_ne_zero.mpr hy_ne1, h1y_ne]; ring
  have harg : (1 - y).arg ≠ Real.pi := fun h ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp h).1, h1y_re]
  have hpfaff := Complex.ordinaryHypergeometric_pfaff_transform (-5 / 6 : ℂ) (1 / 6 : ℂ)
    four_thirds_add_nat_ne_zero hy' (by rwa [hww])
  rw [hww, h1w, Complex.inv_cpow (1 - y) (-(-5 / 6 : ℂ)) harg,
    show -(-5 / 6 : ℂ) = 5 / 6 by ring, ← Complex.cpow_neg (1 - y) (5 / 6 : ℂ),
    show (4 / 3 : ℂ) - (1 / 6 : ℂ) = (1 / 6 : ℂ) + 1 by norm_num] at hpfaff
  have hshift := ordinaryHypergeometric_add_one_second_div (-5 / 6 : ℂ) (b := (1 / 6 : ℂ))
    (by norm_num) four_thirds_add_nat_ne_zero hy
  have hdg := (hasDerivAt_ordinaryHypergeometric (-5 / 6 : ℂ) (1 / 6 : ℂ)
    four_thirds_add_nat_ne_zero hy).deriv
  have hg2_val : hgSol2 y = y ^ (1 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y := by
    rw [hgSol2_apply, Complex.hypergeometricSecondSol_apply]
    congr 1
    · rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num]
    · rw [show (-7 / 6 : ℂ) - 2 / 3 + 1 = -5 / 6 by norm_num,
        show (-1 / 6 : ℂ) - 2 / 3 + 1 = 1 / 6 by norm_num,
        show (2 : ℂ) - 2 / 3 = 4 / 3 by norm_num]
  have hpow_y : y * y ^ (-2 / 3 : ℂ) = y ^ (1 / 3 : ℂ) := by
    calc y * y ^ (-2 / 3 : ℂ) = y ^ (1 : ℂ) * y ^ (-2 / 3 : ℂ) := by rw [Complex.cpow_one]
      _ = y ^ ((1 : ℂ) + (-2 / 3 : ℂ)) := (Complex.cpow_add 1 (-2 / 3) hy0).symm
      _ = y ^ (1 / 3 : ℂ) := by ring_nf
  have hderiv_rel : hgSol2 y - 6 * y * deriv hgSol2 y =
      -(y ^ (1 / 3 : ℂ) * (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y +
        y / (1 / 6 : ℂ) * deriv (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ)) y)) := by
    rw [deriv_hgSol2 hy_slit hy, hdg, hg2_val]
    have hconst : (-5 / 6 : ℂ) * (1 / 6 : ℂ) / (4 / 3 : ℂ) = -(5 / 48 : ℂ) := by norm_num
    rw [hconst, show (-5 / 6 : ℂ) + 1 = (1 / 6 : ℂ) by norm_num,
      show (1 / 6 : ℂ) + 1 = (7 / 6 : ℂ) by norm_num,
      show (4 / 3 : ℂ) + 1 = (7 / 3 : ℂ) by norm_num]
    linear_combination -2 * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y * hpow_y
  have hpow1y : (1 - y) ^ (-1 / 3 : ℂ) * (1 - y) ^ (-5 / 6 : ℂ) = (1 - y) ^ (-7 / 6 : ℂ) := by
    rw [← Complex.cpow_add (-1 / 3 : ℂ) (-5 / 6 : ℂ) h1y_ne]
    ring_nf
  have hexp_rel : -Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) =
      Complex.exp ((σ : ℂ) * 2 * Complex.I * Real.pi / 3) := by
    rcases hσ with rfl | rfl
    · calc -Complex.exp (-(1 : ℂ) * Complex.I * Real.pi / 3)
          = Complex.exp (Real.pi * Complex.I) *
              Complex.exp (-(1 : ℂ) * Complex.I * Real.pi / 3) := by
            rw [Complex.exp_pi_mul_I]; ring
        _ = Complex.exp ((1 : ℂ) * 2 * Complex.I * Real.pi / 3) := by
            rw [← Complex.exp_add]; congr 1; ring
    · calc -Complex.exp (-((-1 : ℝ) : ℂ) * Complex.I * Real.pi / 3)
          = Complex.exp (-(Real.pi * Complex.I)) *
              Complex.exp (-((-1 : ℝ) : ℂ) * Complex.I * Real.pi / 3) := by
            rw [Complex.exp_neg_pi_mul_I]; ring
        _ = Complex.exp (((-1 : ℝ) : ℂ) * 2 * Complex.I * Real.pi / 3) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hg2_w : hgSol2 w = w ^ (1 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) w := by
    rw [hgSol2_apply, Complex.hypergeometricSecondSol_apply]
    congr 1
    · rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num]
    · rw [show (-7 / 6 : ℂ) - 2 / 3 + 1 = -5 / 6 by norm_num,
        show (-1 / 6 : ℂ) - 2 / 3 + 1 = 1 / 6 by norm_num,
        show (2 : ℂ) - 2 / 3 = 4 / 3 by norm_num]
  change hgSol2 w = _
  rw [hg2_w, hpfaff, hshift, hcpow, hderiv_rel]
  calc Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) * y ^ (1 / 3 : ℂ) *
        (1 - y) ^ (-1 / 3 : ℂ) *
        ((1 - y) ^ (-(5 / 6 : ℂ)) * (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y +
          y / (1 / 6 : ℂ) * deriv (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ)) y))
      = (-Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3)) *
          ((1 - y) ^ (-1 / 3 : ℂ) * (1 - y) ^ (-(5 / 6 : ℂ))) *
          (-(y ^ (1 / 3 : ℂ) * (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y +
            y / (1 / 6 : ℂ) * deriv (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ)) y))) := by ring
    _ = Complex.exp ((σ : ℂ) * 2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-7 / 6 : ℂ) *
          (-(y ^ (1 / 3 : ℂ) * (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) y +
            y / (1 / 6 : ℂ) * deriv (₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ)) y))) := by
        rw [hexp_rel, show -(5 / 6 : ℂ) = (-5 / 6 : ℂ) by norm_num, hpow1y]

/-- Pfaff transformation identity for `hgSol2` on the upper half-plane (`0 < y.im`). -/
theorem hgSol2_pfaff_pos {y : ℂ} (hy_im : 0 < y.im) (hy_re : 0 < y.re) (hy : ‖y‖ < 1)
    (hy' : ‖y / (y - 1)‖ < 1) :
    hgSol2 (y / (y - 1)) =
      Complex.exp (2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-7 / 6 : ℂ) *
        (hgSol2 y - 6 * y * deriv hgSol2 y) := by
  have h := hgSol2_pfaff_core hy hy' hy_im.ne' (Or.inl rfl)
    (by simpa using cpow_one_third_pfaff_pos hy_im hy_re hy)
  simpa [mul_assoc] using h

/-- Pfaff transformation identity for `hgSol2` on the lower half-plane (`y.im < 0`). -/
theorem hgSol2_pfaff_neg {y : ℂ} (hy_im : y.im < 0) (hy_re : 0 < y.re) (hy : ‖y‖ < 1)
    (hy' : ‖y / (y - 1)‖ < 1) :
    hgSol2 (y / (y - 1)) =
      Complex.exp (-2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-7 / 6 : ℂ) *
        (hgSol2 y - 6 * y * deriv hgSol2 y) := by
  have h := hgSol2_pfaff_core hy hy' hy_im.ne (Or.inr rfl)
    (by simpa using cpow_one_third_pfaff_neg hy_im hy_re hy)
  simpa [show ((-1 : ℝ) : ℂ) * 2 * Complex.I * Real.pi / 3 =
    -2 * Complex.I * Real.pi / 3 by push_cast; ring] using h

/-- Pfaff transformation identity for `deriv hgSol2` on the upper half-plane (`0 < y.im`). -/
theorem deriv_hgSol2_pfaff_pos {y : ℂ} (hy_im : 0 < y.im) (hy_re : 0 < y.re) (hy : ‖y‖ < 1)
    (hy' : ‖y / (y - 1)‖ < 1) :
    deriv hgSol2 (y / (y - 1)) =
      Complex.exp (2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-1 / 6 : ℂ) * deriv hgSol2 y := by
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h_im : ∀ᶠ w : ℂ in 𝓝 y, 0 < w.im :=
    Complex.continuous_im.continuousAt (isOpen_Ioi.mem_nhds hy_im)
  have h_re : ∀ᶠ w : ℂ in 𝓝 y, 0 < w.re :=
    Complex.continuous_re.continuousAt (isOpen_Ioi.mem_nhds hy_re)
  have h_ball : ∀ᶠ w : ℂ in 𝓝 y, ‖w‖ < 1 :=
    continuous_norm.continuousAt (isOpen_Iio.mem_nhds hy)
  have h_div : ∀ᶠ w : ℂ in 𝓝 y, ‖w / (w - 1)‖ < 1 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ ‖w / (w - 1)‖) y :=
      (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hy_ne1)).norm
    exact hcont (isOpen_Iio.mem_nhds hy')
  have hev : (fun w ↦ hgSol2 (w / (w - 1))) =ᶠ[𝓝 y]
      fun w ↦ Complex.exp (2 * Complex.I * Real.pi / 3) * (1 - w) ^ (-7 / 6 : ℂ) *
        (hgSol2 w - 6 * w * deriv hgSol2 w) := by
    filter_upwards [h_im, h_re, h_ball, h_div] with w hw1 hw2 hw3 hw4
    exact hgSol2_pfaff_pos hw1 hw2 hw3 hw4
  have hy_slit : y ∈ Complex.slitPlane := Or.inr hy_im.ne'
  have hw_slit : y / (y - 1) ∈ Complex.slitPlane :=
    Or.inr (pfaff_im_ne_zero hy_im.ne' hy_ne1)
  have hode := hgSol2_cleared_ode one_ne_zero (div_one y).symm hy_slit hy
  simp only [mul_one, one_pow] at hode
  exact deriv_pfaff_of_cleared_ode (analyticAt_hgSol2 hy_slit hy)
    (analyticAt_hgSol2 hw_slit hy') hy hev hode

/-- Pfaff transformation identity for `deriv hgSol2` on the lower half-plane (`y.im < 0`). -/
theorem deriv_hgSol2_pfaff_neg {y : ℂ} (hy_im : y.im < 0) (hy_re : 0 < y.re) (hy : ‖y‖ < 1)
    (hy' : ‖y / (y - 1)‖ < 1) :
    deriv hgSol2 (y / (y - 1)) =
      Complex.exp (-2 * Complex.I * Real.pi / 3) * (1 - y) ^ (-1 / 6 : ℂ) * deriv hgSol2 y := by
  have hy_ne1 : y ≠ 1 := fun h ↦ by rw [h, norm_one] at hy; exact lt_irrefl 1 hy
  have h_im : ∀ᶠ w : ℂ in 𝓝 y, w.im < 0 :=
    Complex.continuous_im.continuousAt (isOpen_Iio.mem_nhds hy_im)
  have h_re : ∀ᶠ w : ℂ in 𝓝 y, 0 < w.re :=
    Complex.continuous_re.continuousAt (isOpen_Ioi.mem_nhds hy_re)
  have h_ball : ∀ᶠ w : ℂ in 𝓝 y, ‖w‖ < 1 :=
    continuous_norm.continuousAt (isOpen_Iio.mem_nhds hy)
  have h_div : ∀ᶠ w : ℂ in 𝓝 y, ‖w / (w - 1)‖ < 1 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ ‖w / (w - 1)‖) y :=
      (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hy_ne1)).norm
    exact hcont (isOpen_Iio.mem_nhds hy')
  have hev : (fun w ↦ hgSol2 (w / (w - 1))) =ᶠ[𝓝 y]
      fun w ↦ Complex.exp (-2 * Complex.I * Real.pi / 3) * (1 - w) ^ (-7 / 6 : ℂ) *
        (hgSol2 w - 6 * w * deriv hgSol2 w) := by
    filter_upwards [h_im, h_re, h_ball, h_div] with w hw1 hw2 hw3 hw4
    exact hgSol2_pfaff_neg hw1 hw2 hw3 hw4
  have hy_slit : y ∈ Complex.slitPlane := Or.inr hy_im.ne
  have hw_slit : y / (y - 1) ∈ Complex.slitPlane :=
    Or.inr (pfaff_im_ne_zero hy_im.ne hy_ne1)
  have hode := hgSol2_cleared_ode one_ne_zero (div_one y).symm hy_slit hy
  simp only [mul_one, one_pow] at hode
  exact deriv_pfaff_of_cleared_ode (analyticAt_hgSol2 hy_slit hy)
    (analyticAt_hgSol2 hw_slit hy') hy hev hode

private lemma star_ascPochhammer_eval (n : ℕ) (x : ℂ) :
    star ((ascPochhammer ℂ n).eval x) = (ascPochhammer ℂ n).eval (star x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, star_mul, star_add, star_natCast, ih]
    ring

private lemma star_ordinaryHypergeometric (a b c y : ℂ) :
    star (₂F₁ a b c y) = ₂F₁ (star a) (star b) (star c) (star y) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, tsum_star]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, star_mul, star_inv₀, star_pow, star_natCast, star_ascPochhammer_eval]
  ring

private lemma star_hgSol1 (y : ℂ) : star (hgSol1 y) = hgSol1 (star y) := by
  rw [hgSol1_apply, hgSol1_apply, star_ordinaryHypergeometric]
  congr 1 <;>
    simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, neg_div]

private lemma star_deriv_hgSol1 {y : ℂ} (hy : ‖y‖ < 1) :
    star (deriv hgSol1 y) = deriv hgSol1 (star y) := by
  have hy' : ‖star y‖ < 1 := by rwa [norm_star]
  rw [deriv_hgSol1 hy, deriv_hgSol1 hy', star_mul, star_ordinaryHypergeometric]
  simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, neg_div]
  ring

private lemma star_cpow_of_mem_slitPlane {y : ℂ} (hy : y ∈ Complex.slitPlane) (n : ℂ) :
    star (y ^ n) = (star y) ^ (star n) := by
  have harg : y.arg ≠ Real.pi := fun h ↦ by
    rcases hy with hre | him
    · linarith [(Complex.arg_eq_pi_iff.mp h).1]
    · exact him (Complex.arg_eq_pi_iff.mp h).2
  have h := (Complex.conj_cpow y ((starRingEnd ℂ) n) harg).symm
  rw [Complex.conj_conj] at h
  exact h

private lemma star_hgSol2 {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    star (hgSol2 y) = hgSol2 (star y) := by
  rw [hgSol2_apply, hgSol2_apply, Complex.hypergeometricSecondSol_apply,
    Complex.hypergeometricSecondSol_apply, star_mul, star_cpow_of_mem_slitPlane hy,
    star_ordinaryHypergeometric]
  simp only [Complex.star_def, map_sub, map_add, map_neg, map_div₀, map_one, map_ofNat]
  norm_num
  ring

private lemma star_deriv_hgSol2 {y : ℂ} (hy_slit : y ∈ Complex.slitPlane) (hy : ‖y‖ < 1) :
    star (deriv hgSol2 y) = deriv hgSol2 (star y) := by
  have hy_slit' : star y ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hy_slit ⊢
    rcases hy_slit with hre | him
    · exact Or.inl (by simpa [Complex.star_def] using hre)
    · exact Or.inr (by simpa [Complex.star_def] using him)
  have hy' : ‖star y‖ < 1 := by rwa [norm_star]
  rw [deriv_hgSol2 hy_slit hy, deriv_hgSol2 hy_slit' hy']
  simp only [star_sub, star_mul, star_cpow_of_mem_slitPlane hy_slit, star_ordinaryHypergeometric,
    Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, neg_div]
  ring

/-- On `abDomainℝ`, the hypergeometric argument `coeffC1 R z (branchSqrt R)` is nonreal. -/
theorem coeffC1_im_ne_zero_of_mem_abDomainℝ {R z : ℝ} (hp : (R, z) ∈ abDomainℝ) :
    (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im ≠ 0 := by
  rw [mem_abDomainℝ_iff] at hp
  dsimp only at hp
  have hnorm_lt0 : ‖coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))‖ < 1 := hp.2.1
  rw [coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq (R : ℂ))
    (coeffB1_ne_zero_of_real hp.1) (coeffB2_ne_zero_of_real hp.1)] at hnorm_lt0 ⊢
  set Y : ℝ := 2 * (3 * R ^ 2 - 1) * Real.sqrt 15 * Real.sqrt (3 * R ^ 4 - R ^ 2)
  set X : ℝ := 126 * R ^ 4 + 9 * z * R - 36 * R ^ 2
  have hY_pos : 0 < Y := by
    have h3R : 0 < 3 * R ^ 2 - 1 := by linarith [hp.1]
    have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have hsrad : 0 < Real.sqrt (3 * R ^ 4 - R ^ 2) :=
      Real.sqrt_pos.mpr (three_mul_pow_four_sub_sq_pos hp.1)
    dsimp only [Y]; positivity
  have hnum_eq : coreCNum (R : ℂ) (branchSqrt (R : ℂ)) = (2 * Y : ℂ) * Complex.I := by
    rw [coreCNum_def, branchSqrt_ofReal_eq hp.1]; dsimp only [Y]; push_cast; ring
  have hden_eq : coreCDen (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) = (X : ℂ) + (Y : ℂ) * Complex.I := by
    rw [coreCDen_def, coeffB1_def, branchSqrt_ofReal_eq hp.1]; dsimp only [X, Y]; push_cast; ring
  have hnorm_lt : ‖((2 * Y : ℂ) * Complex.I) / ((X : ℂ) + (Y : ℂ) * Complex.I)‖ < 1 := by
    rw [← hnum_eq, ← hden_eq]
    exact hnorm_lt0
  have hnorm_sq : ‖((2 * Y : ℂ) * Complex.I) / ((X : ℂ) + (Y : ℂ) * Complex.I)‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (((2 * Y : ℂ) * Complex.I) / ((X : ℂ) + (Y : ℂ) * Complex.I))]
  have hden_norm_pos : 0 < ‖(X : ℂ) + (Y : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; positivity
  rw [norm_div, div_pow, div_lt_one hden_norm_pos, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I] at hnorm_sq
  have hnum_ns : Complex.normSq ((2 * Y : ℂ) * Complex.I) = 4 * Y ^ 2 := by
    rw [show (2 * Y : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + ((2 * Y : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.normSq_add_mul_I]
    ring
  rw [hnum_ns] at hnorm_sq
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0] at hnorm_sq; nlinarith [sq_pos_of_pos hY_pos]
  rw [hnum_eq, hden_eq, Complex.div_im]
  have hns_pos : 0 < Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    rw [Complex.normSq_add_mul_I]; positivity
  have him : ((2 * Y : ℂ) * Complex.I).im * ((X : ℂ) + (Y : ℂ) * Complex.I).re /
      Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) -
      ((2 * Y : ℂ) * Complex.I).re * ((X : ℂ) + (Y : ℂ) * Complex.I).im /
      Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) =
      2 * X * Y / Complex.normSq ((X : ℂ) + (Y : ℂ) * Complex.I) := by
    simp; ring
  rw [him]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hX_ne) hY_pos.ne') hns_pos.ne'

private lemma star_suleimanovFirstIntegral_of_pfaff {R z : ℝ} (hp : (R, z) ∈ abDomainℝ)
    {C : ℂ}
    (hhg2 : hgSol2 (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) /
        (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) - 1)) =
      C * (1 - coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))) ^ (-7 / 6 : ℂ) *
        (hgSol2 (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))) -
          6 * coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) *
            deriv hgSol2 (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)))))
    (hdhg2 : deriv hgSol2 (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) /
        (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) - 1)) =
      C * (1 - coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))) ^ (-1 / 6 : ℂ) *
        deriv hgSol2 (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)))) :
    star (suleimanovFirstIntegral (R : ℂ) (z : ℂ)) =
      C⁻¹ * suleimanovFirstIntegral (R : ℂ) (z : ℂ) := by
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp
  obtain ⟨_, _, _, hcD_ne, _, _, hc1_eq⟩ := core_nondegenerate_of_mem_abDomainℂ hpC
  have hL₂_ne : coreL2 (R : ℂ) (z : ℂ) ≠ 0 := coreL2_ne_zero_of_mem_abDomainℂ hpC
  set s : ℂ := branchSqrt (R : ℂ)
  set c₁ : ℂ := coeffC1 (R : ℂ) (z : ℂ) s
  set A : ℂ := coreA0 (R : ℂ) (z : ℂ) s
  set Am : ℂ := coreA0 (R : ℂ) (z : ℂ) (-s)
  set B : ℂ := coreB0 (R : ℂ)
  set cN : ℂ := coreCNum (R : ℂ) s
  set cD : ℂ := coreCDen (R : ℂ) (z : ℂ) s
  have hL₂_ne' : abelOp A B hgSol2 c₁ ≠ 0 := hL₂_ne
  have hB_ne : B ≠ 0 := hpC.2.2.2.2.2.1
  have hc1_slit : c₁ ∈ Complex.slitPlane := hpC.2.2.2.1
  have hc1_norm : ‖c₁‖ < 1 := hpC.2.2.2.2.1
  have hc1_conj : star c₁ = c₁ / (c₁ - 1) := coeffC1_conj_eq_pfaff hp.1
  have hc1_pfaff_norm : ‖c₁ / (c₁ - 1)‖ < 1 := by
    rw [← hc1_conj, norm_star]; exact hc1_norm
  have h1c_ne : 1 - c₁ ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hc1_norm)
  have hs_real : star s = s := by
    dsimp only [s]
    rw [branchSqrt_ofReal_eq hp.1, Complex.star_def, Complex.conj_ofReal]
  have hB_real : star B = B := by
    dsimp only [B]
    rw [coreB0_def]
    simp
  have hA_conj : star A = Am := by
    dsimp only [A, Am]
    rw [coreA0_def, coreA0_def]
    simp only [star_add, star_mul, star_sub, star_one, hs_real, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_pow]
    ring
  have hpow1c : (1 - c₁) ^ (-1 / 6 : ℂ) = (1 - c₁) ^ (-7 / 6 : ℂ) * (1 - c₁) := by
    calc (1 - c₁) ^ (-1 / 6 : ℂ) = (1 - c₁) ^ ((-7 / 6 : ℂ) + (1 : ℂ)) := by ring_nf
      _ = (1 - c₁) ^ (-7 / 6 : ℂ) * (1 - c₁) ^ (1 : ℂ) := Complex.cpow_add _ _ h1c_ne
      _ = (1 - c₁) ^ (-7 / 6 : ℂ) * (1 - c₁) := by rw [Complex.cpow_one]
  have hpfaff_poly := coreA0_pfaff_poly (R := (R : ℂ)) (z := (z : ℂ)) (branchSqrt_sq (R : ℂ))
  have hFI := suleimanovFirstIntegral_eq_core hpC.2.1 hpC.2.2.1 hc1_slit hc1_norm
    hB_ne hpC.2.2.2.2.2.2.1
  change suleimanovFirstIntegral (R : ℂ) (z : ℂ) =
    (1 / 2 : ℂ) * abelOp A B hgSol1 c₁ / abelOp A B hgSol2 c₁ at hFI
  rw [hFI, star_div₀, star_mul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hL1_star : star (abelOp A B hgSol1 c₁) =
      Am * ((1 - c₁) ^ (-7 / 6 : ℂ) * (hgSol1 c₁ - 6 * c₁ * deriv hgSol1 c₁)) +
        B * ((1 - c₁) ^ (-1 / 6 : ℂ) * deriv hgSol1 c₁) := by
    rw [abelOp_apply, star_add, star_mul, star_mul, hA_conj, hB_real,
      star_hgSol1 c₁, star_deriv_hgSol1 hc1_norm, hc1_conj,
      hgSol1_pfaff hc1_norm hc1_pfaff_norm, deriv_hgSol1_pfaff hc1_norm hc1_pfaff_norm]
    ring
  have hL2_star : star (abelOp A B hgSol2 c₁) =
      C * (Am * ((1 - c₁) ^ (-7 / 6 : ℂ) * (hgSol2 c₁ - 6 * c₁ * deriv hgSol2 c₁)) +
        B * ((1 - c₁) ^ (-1 / 6 : ℂ) * deriv hgSol2 c₁)) := by
    rw [abelOp_apply, star_add, star_mul, star_mul, hA_conj, hB_real,
      star_hgSol2 hc1_slit, star_deriv_hgSol2 hc1_slit hc1_norm, hc1_conj, hhg2, hdhg2]
    ring
  rw [hhalf, hL1_star, hL2_star]
  by_cases hA0 : A = 0
  · have hAm0 : Am = 0 := by
      have h0 : A * (B * (cD - cN) - 6 * cN * Am) = B * cD * Am := hpfaff_poly
      rw [hA0, zero_mul] at h0
      exact ((mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hB_ne hcD_ne))
    have hp16_ne : (1 - c₁) ^ (-1 / 6 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h1c_ne)
    rw [neg_div] at hp16_ne
    rw [hAm0, abelOp_apply, abelOp_apply, hA0]
    simp only [zero_mul, zero_add]
    field_simp [hp16_ne, hB_ne, hL₂_ne']
  · have hAm_ne : Am ≠ 0 := by rw [← hA_conj]; exact star_ne_zero.mpr hA0
    have hcoeff_rel : B * (1 - c₁) - 6 * c₁ * Am = (Am / A) * B := by
      have h0 : A * (B * (cD - cN) - 6 * cN * Am) = B * cD * Am := hpfaff_poly
      change c₁ = cN / cD at hc1_eq
      rw [hc1_eq]
      field_simp [hcD_ne, hA0]
      linear_combination h0
    have hfactor : ∀ y : ℂ → ℂ,
        Am * ((1 - c₁) ^ (-7 / 6 : ℂ) * (y c₁ - 6 * c₁ * deriv y c₁)) +
          B * ((1 - c₁) ^ (-1 / 6 : ℂ) * deriv y c₁) =
        (1 - c₁) ^ (-7 / 6 : ℂ) * (Am / A) * abelOp A B y c₁ := fun y ↦ by
      rw [hpow1c, abelOp_apply]
      calc Am * ((1 - c₁) ^ (-7 / 6 : ℂ) * (y c₁ - 6 * c₁ * deriv y c₁)) +
            B * ((1 - c₁) ^ (-7 / 6 : ℂ) * (1 - c₁) * deriv y c₁)
          = (1 - c₁) ^ (-7 / 6 : ℂ) * (Am * y c₁ + (B * (1 - c₁) - 6 * c₁ * Am) * deriv y c₁) := by
            ring
        _ = (1 - c₁) ^ (-7 / 6 : ℂ) * (Am * y c₁ + (Am / A) * B * deriv y c₁) := by
            rw [hcoeff_rel]
        _ = (1 - c₁) ^ (-7 / 6 : ℂ) * (Am / A) * (A * y c₁ + B * deriv y c₁) := by
            field_simp [hA0]
    have hp76_ne : (1 - c₁) ^ (-7 / 6 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h1c_ne)
    rw [neg_div] at hp76_ne
    rw [hfactor hgSol1, hfactor hgSol2]
    field_simp [hp76_ne, hAm_ne, hA0, hL₂_ne']

/-- On `abDomainℝ`, when `0 < (coeffC1 R z (branchSqrt R)).im`,
`Complex.exp (-Complex.I * Real.pi / 3) * suleimanovFirstIntegral R z` is real. -/
theorem im_exp_neg_pi_div_three_mul_suleimanovFirstIntegral {R z : ℝ} (hp : (R, z) ∈ abDomainℝ)
    (him : 0 < (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im) :
    (Complex.exp (-Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ)).im = 0 := by
  have hc1_re : 0 < (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).re :=
    coeffC1_re_pos_of_real hp.1
  have hc1_norm : ‖coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))‖ < 1 := hp.2.1
  have hc1_pfaff_norm :
      ‖coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) /
        (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) - 1)‖ < 1 := by
    rw [← coeffC1_conj_eq_pfaff hp.1, norm_star]; exact hc1_norm
  have hstar_FI := star_suleimanovFirstIntegral_of_pfaff hp
    (hgSol2_pfaff_pos him hc1_re hc1_norm hc1_pfaff_norm)
    (deriv_hgSol2_pfaff_pos him hc1_re hc1_norm hc1_pfaff_norm)
  have hstar_exp : star (Complex.exp (-Complex.I * Real.pi / 3)) =
      Complex.exp (Complex.I * Real.pi / 3) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hinv_exp : (Complex.exp (2 * Complex.I * Real.pi / 3))⁻¹ =
      Complex.exp (-2 * Complex.I * Real.pi / 3) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hself : star (Complex.exp (-Complex.I * Real.pi / 3) *
        suleimanovFirstIntegral (R : ℂ) (z : ℂ)) =
      Complex.exp (-Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ) := by
    rw [star_mul, hstar_exp, hstar_FI, hinv_exp, mul_right_comm, ← Complex.exp_add]
    congr 1
    rw [show -2 * Complex.I * Real.pi / 3 + Complex.I * Real.pi / 3 =
      -Complex.I * Real.pi / 3 by ring]
  have him_eq := congrArg Complex.im hself
  simp only [Complex.star_def, Complex.conj_im] at him_eq
  linarith

/-- On `abDomainℝ`, when `(coeffC1 R z (branchSqrt R)).im < 0`,
`Complex.exp (Complex.I * Real.pi / 3) * suleimanovFirstIntegral R z` is real. -/
theorem im_exp_pos_pi_div_three_mul_suleimanovFirstIntegral {R z : ℝ} (hp : (R, z) ∈ abDomainℝ)
    (him : (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im < 0) :
    (Complex.exp (Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ)).im = 0 := by
  have hc1_re : 0 < (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).re :=
    coeffC1_re_pos_of_real hp.1
  have hc1_norm : ‖coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))‖ < 1 := hp.2.1
  have hc1_pfaff_norm :
      ‖coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) /
        (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ)) - 1)‖ < 1 := by
    rw [← coeffC1_conj_eq_pfaff hp.1, norm_star]; exact hc1_norm
  have hstar_FI := star_suleimanovFirstIntegral_of_pfaff hp
    (hgSol2_pfaff_neg him hc1_re hc1_norm hc1_pfaff_norm)
    (deriv_hgSol2_pfaff_neg him hc1_re hc1_norm hc1_pfaff_norm)
  have hstar_exp : star (Complex.exp (Complex.I * Real.pi / 3)) =
      Complex.exp (-Complex.I * Real.pi / 3) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have hinv_exp : (Complex.exp (-2 * Complex.I * Real.pi / 3))⁻¹ =
      Complex.exp (2 * Complex.I * Real.pi / 3) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hself : star (Complex.exp (Complex.I * Real.pi / 3) *
        suleimanovFirstIntegral (R : ℂ) (z : ℂ)) =
      Complex.exp (Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ) := by
    rw [star_mul, hstar_exp, hstar_FI, hinv_exp, mul_right_comm, ← Complex.exp_add]
    congr 1
    rw [show 2 * Complex.I * Real.pi / 3 + -Complex.I * Real.pi / 3 =
      Complex.I * Real.pi / 3 by ring]
  have him_eq := congrArg Complex.im hself
  simp only [Complex.star_def, Complex.conj_im] at him_eq
  linarith

/-- Real-valued rotated first integral `Re(exp(-σ i π / 3) * I(R, z))` (`σ = ±1`). -/
def suleimanovRealFirstIntegral (σ : ℝ) (R z : ℝ) : ℝ :=
  (Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) *
    suleimanovFirstIntegral (R : ℂ) (z : ℂ)).re

lemma suleimanovRealFirstIntegral_def (σ : ℝ) (R z : ℝ) :
    suleimanovRealFirstIntegral σ R z =
      (Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3) *
        suleimanovFirstIntegral (R : ℂ) (z : ℂ)).re := rfl

/-- On `abDomainℝ`, when `0 < (coeffC1 R z (branchSqrt R)).im`, `suleimanovFirstIntegral R z`
equals `exp(i π / 3) * suleimanovRealFirstIntegral 1 R z`. -/
theorem suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos {R z : ℝ} (hp : (R, z) ∈ abDomainℝ)
    (him : 0 < (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im) :
    suleimanovFirstIntegral (R : ℂ) (z : ℂ) =
      Complex.exp (Complex.I * Real.pi / 3) * (suleimanovRealFirstIntegral 1 R z : ℂ) := by
  set w : ℂ := Complex.exp (-Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ)
  have hw_im : w.im = 0 := im_exp_neg_pi_div_three_mul_suleimanovFirstIntegral hp him
  have hw_eq : w = (suleimanovRealFirstIntegral 1 R z : ℂ) := by
    apply Complex.ext
    · simp [w, suleimanovRealFirstIntegral_def]
    · simp [hw_im]
  calc suleimanovFirstIntegral (R : ℂ) (z : ℂ)
      = (Complex.exp (Complex.I * Real.pi / 3) * Complex.exp (-Complex.I * Real.pi / 3)) *
          suleimanovFirstIntegral (R : ℂ) (z : ℂ) := by
        rw [← Complex.exp_add, show Complex.I * Real.pi / 3 + -Complex.I * Real.pi / 3 = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp (Complex.I * Real.pi / 3) * w := by dsimp only [w]; ring
    _ = Complex.exp (Complex.I * Real.pi / 3) * (suleimanovRealFirstIntegral 1 R z : ℂ) := by
        rw [hw_eq]

/-- On `abDomainℝ`, when `(coeffC1 R z (branchSqrt R)).im < 0`, `suleimanovFirstIntegral R z`
equals `exp(-i π / 3) * suleimanovRealFirstIntegral (-1) R z`. -/
theorem suleimanovFirstIntegral_eq_cexp_mul_real_of_im_neg {R z : ℝ} (hp : (R, z) ∈ abDomainℝ)
    (him : (coeffC1 (R : ℂ) (z : ℂ) (branchSqrt (R : ℂ))).im < 0) :
    suleimanovFirstIntegral (R : ℂ) (z : ℂ) =
      Complex.exp (-Complex.I * Real.pi / 3) * (suleimanovRealFirstIntegral (-1) R z : ℂ) := by
  set w : ℂ := Complex.exp (Complex.I * Real.pi / 3) * suleimanovFirstIntegral (R : ℂ) (z : ℂ)
  have hw_im : w.im = 0 := im_exp_pos_pi_div_three_mul_suleimanovFirstIntegral hp him
  have hw_eq : w = (suleimanovRealFirstIntegral (-1) R z : ℂ) := by
    apply Complex.ext
    · simp [w, suleimanovRealFirstIntegral_def]
    · simp [hw_im]
  calc suleimanovFirstIntegral (R : ℂ) (z : ℂ)
      = (Complex.exp (-Complex.I * Real.pi / 3) * Complex.exp (Complex.I * Real.pi / 3)) *
          suleimanovFirstIntegral (R : ℂ) (z : ℂ) := by
        rw [← Complex.exp_add, show -Complex.I * Real.pi / 3 + Complex.I * Real.pi / 3 = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * Real.pi / 3) * w := by dsimp only [w]; ring
    _ = Complex.exp (-Complex.I * Real.pi / 3) * (suleimanovRealFirstIntegral (-1) R z : ℂ) := by
        rw [hw_eq]

/-! ### 2. Local General Solutions via the Implicit Function Theorem -/

/-- **Complex Implicit Function Theorem for Kudashev's Abel equation Eq. (2.6)**: near any point
`(R₀, z₀) ∈ abDomainℂ` where `partialZCoeffPoly R₀ z₀ (i √15 branchSqrt R₀) ≠ 0`, the level
sets `suleimanovFirstIntegral R (z R) = C` locally determine a 1-parameter family `z(R; C)` of
holomorphic solutions of Eq. (2.6) with `z(R₀; I(R₀, z₀)) = z₀`. -/
theorem exists_isAbelODESolℂ_of_firstIntegral {R₀ z₀ : ℂ} (hp : (R₀, z₀) ∈ abDomainℂ)
    (hnondeg : partialZCoeffPoly R₀ z₀
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt R₀) ≠ 0) :
    ∃ (U W : Set ℂ) (z : ℂ → ℂ → ℂ),
      IsOpen U ∧ R₀ ∈ U ∧ IsOpen W ∧ suleimanovFirstIntegral R₀ z₀ ∈ W ∧
      z (suleimanovFirstIntegral R₀ z₀) R₀ = z₀ ∧
      ∀ C ∈ W, (∀ R ∈ U, (R, z C R) ∈ abDomainℂ) ∧
        (∀ R ∈ U, suleimanovFirstIntegral R (z C R) = C) ∧
        IsAbelODESolℂ (z C) U := by
  let I : ℂ × ℂ → ℂ := Function.uncurry suleimanovFirstIntegral
  let D : Set ((ℂ × ℂ) × ℂ) := {q | (q.1.1, q.2) ∈ abDomainℂ}
  have hD : IsOpen D :=
    isOpen_abDomainℂ.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hI_ana : ∀ p ∈ abDomainℂ, AnalyticAt ℂ I p := fun _ hp' ↦
    analyticAt_suleimanovFirstIntegral_uncurry hp'
  have hI_cd : ContDiffOn ℂ 1 I abDomainℂ := fun p hp' ↦
    (hI_ana p hp').contDiffAt.contDiffWithinAt
  let G : (ℂ × ℂ) × ℂ → ℂ := fun q ↦ I (q.1.1, q.2) - q.1.2
  have hG : ContDiffOn ℂ 1 G D :=
    (hI_cd.comp ((contDiff_fst.fst.prodMk contDiff_snd).contDiffOn)
      (fun _ hq ↦ hq)).sub contDiff_fst.snd.contDiffOn
  set C₀ : ℂ := suleimanovFirstIntegral R₀ z₀
  have hmem₀ : ((R₀, C₀), z₀) ∈ D := hp
  have hG0 : G ((R₀, C₀), z₀) = 0 := sub_self C₀
  set c : ℂ := deriv (fun w ↦ suleimanovFirstIntegral R₀ w) z₀
  have hc : c ≠ 0 := (deriv_snd_suleimanovFirstIntegral_ne_zero_iff hp).mpr hnondeg
  have hdG : HasFDerivAt (fun v : ℂ ↦ G ((R₀, C₀), v)) (c • ContinuousLinearMap.id ℂ ℂ) z₀ := by
    have hd1 : HasDerivAt (fun v : ℂ ↦ suleimanovFirstIntegral R₀ v - C₀) c z₀ :=
      ((analyticAt_suleimanovFirstIntegral_snd hp).differentiableAt.hasDerivAt).sub_const C₀
    rw [show c • ContinuousLinearMap.id ℂ ℂ = (1 : ℂ →L[ℂ] ℂ).smulRight c from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]]
    exact hd1.hasFDerivAt
  have hslice := ((hG.contDiffAt (hD.mem_nhds hmem₀)).differentiableAt
    one_ne_zero).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right (R₀, C₀) z₀) |>.unique hdG
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun v ↦ c * v, map_add' := mul_add c,
      map_smul' := fun a b ↦ by simp [mul_left_comm], invFun := fun v ↦ c⁻¹ * v,
      left_inv := fun v ↦ by simp [hc], right_inv := fun v ↦ by simp [hc],
      continuous_toFun := continuous_const_mul c, continuous_invFun := continuous_const_mul c⁻¹ }
  have hi : (fderiv ℂ G ((R₀, C₀), z₀) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible :=
    ⟨e, by rw [hslice]; exact ContinuousLinearMap.ext fun v ↦ by simp [e, smul_eq_mul]⟩
  obtain ⟨W₀, hW₀, hmemW₀, hψ⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG hD hmem₀ one_ne_zero hi
  let hAt := hG.contDiffAt (hD.mem_nhds hmem₀)
  let ψ : ℂ × ℂ → ℂ := hAt.implicitFunction one_ne_zero hi
  have hψ_self : ψ (R₀, C₀) = z₀ := hAt.implicitFunction_apply_self one_ne_zero hi
  have hψ_cont : ContinuousAt ψ (R₀, C₀) := (hψ.contDiffAt (hW₀.mem_nhds hmemW₀)).continuousAt
  have hψ_dom_ev : ∀ᶠ q in 𝓝 (R₀, C₀), (q.1, ψ q) ∈ abDomainℂ :=
    (continuousAt_fst.prodMk hψ_cont) (isOpen_abDomainℂ.mem_nhds (by simpa [hψ_self] using hp))
  have hψ_imp : ∀ᶠ q in 𝓝 (R₀, C₀), suleimanovFirstIntegral q.1 (ψ q) = q.2 := by
    filter_upwards [hAt.eventually_apply_implicitFunction one_ne_zero hi] with q hq
    exact sub_eq_zero.mp (hq.trans hG0)
  have hnondeg_ev : ∀ᶠ q in 𝓝 (R₀, C₀),
      partialZCoeffPoly q.1 (ψ q)
        (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt q.1) ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℂ × ℂ ↦
        partialZCoeffPoly q.1 (ψ q)
          (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt q.1)) (R₀, C₀) := by
      have hs_cont : ContinuousAt (fun q : ℂ × ℂ ↦ branchSqrt q.1) (R₀, C₀) :=
        ContinuousAt.comp (g := branchSqrt) (f := fun q : ℂ × ℂ ↦ q.1)
          ((analyticAt_branchSqrt_of_mem_slitPlane hp.1).continuousAt) continuousAt_fst
      have hfst : ContinuousAt (fun q : ℂ × ℂ ↦ q.1) (R₀, C₀) := continuousAt_fst
      simp only [partialZCoeffPoly_def, coreCDenT_def, coreCNumT_def, coreA0T_def, coreB0_def]
      fun_prop
    exact hcont.eventually_ne (by simpa [hψ_self] using hnondeg)
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hW₀.mem_nhds hmemW₀)
      (Filter.inter_mem hψ_dom_ev (Filter.inter_mem hψ_imp hnondeg_ev)))
  obtain ⟨U, W, hU, hW, hRU, hCW, hUW⟩ := isOpen_prod_iff.mp hW₁_open R₀ C₀ hW₁_mem
  refine ⟨U, W, fun C R ↦ ψ (R, C), hU, hRU, hW, hCW, hψ_self, fun C hC ↦ ?_⟩
  have hdomC : ∀ R ∈ U, (R, ψ (R, C)) ∈ abDomainℂ := fun R hR ↦
    (hW₁_sub (hUW (Set.mk_mem_prod hR hC))).2.1
  have himpC : ∀ R ∈ U, suleimanovFirstIntegral R (ψ (R, C)) = C := fun R hR ↦
    (hW₁_sub (hUW (Set.mk_mem_prod hR hC))).2.2.1
  rw [IsAbelODESolℂ_def]
  refine ⟨hdomC, himpC, hU, fun R hR ↦ ?_⟩
  have hRC : (R, C) ∈ W₁ := hUW (Set.mk_mem_prod hR hC)
  have hψ_diff_slice : DifferentiableAt ℂ (fun r ↦ ψ (r, C)) R :=
    ((hψ.contDiffAt (hW₀.mem_nhds (hW₁_sub hRC).1)).differentiableAt one_ne_zero).comp R
      (differentiableAt_id.prodMk (differentiableAt_const C))
  refine ⟨hψ_diff_slice, ?_⟩
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry (hdomC R hR)
  have hp_fderiv := hp_ana.differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) (R, ψ (R, C))
  have hR_line : HasDerivAt (fun r : ℂ ↦ (r, ψ (R, C))) ((1 : ℂ), (0 : ℂ)) R :=
    (hasDerivAt_id R).prodMk (hasDerivAt_const R (ψ (R, C)))
  have hz_line : HasDerivAt (fun w : ℂ ↦ (R, w)) ((0 : ℂ), (1 : ℂ)) (ψ (R, C)) :=
    (hasDerivAt_const (ψ (R, C)) R).prodMk (hasDerivAt_id (ψ (R, C)))
  have hR_deriv : deriv (fun r ↦ suleimanovFirstIntegral r (ψ (R, C))) R = L (1, 0) := by
    simpa [L, Function.comp_def] using (hp_fderiv.comp_hasDerivAt R hR_line).deriv
  have hz_deriv : deriv (fun w ↦ suleimanovFirstIntegral R w) (ψ (R, C)) = L (0, 1) := by
    simpa [L, Function.comp_def] using (hp_fderiv.comp_hasDerivAt (ψ (R, C)) hz_line).deriv
  have hcurve : HasDerivAt (fun r : ℂ ↦ (r, ψ (r, C)))
      ((1 : ℂ), deriv (fun r ↦ ψ (r, C)) R) R :=
    (hasDerivAt_id R).prodMk hψ_diff_slice.hasDerivAt
  have hcomp := hp_fderiv.comp_hasDerivAt R hcurve
  have hev_const : (fun r ↦ suleimanovFirstIntegral r (ψ (r, C))) =ᶠ[𝓝 R] fun _ ↦ C := by
    filter_upwards [hU.mem_nhds hR] with r hr using himpC r hr
  have hderiv_zero : L ((1 : ℂ), deriv (fun r ↦ ψ (r, C)) R) = 0 :=
    (hcomp.congr_of_eventuallyEq hev_const.symm).unique (hasDerivAt_const R C)
  have hvec : ((1 : ℂ), deriv (fun r ↦ ψ (r, C)) R) = (1 : ℂ) • ((1 : ℂ), (0 : ℂ)) +
      deriv (fun r ↦ ψ (r, C)) R • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    ← hR_deriv, ← hz_deriv] at hderiv_zero
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ (hdomC R hR)
  have hdz_ne : deriv (fun w ↦ suleimanovFirstIntegral R w) (ψ (R, C)) ≠ 0 :=
    (deriv_snd_suleimanovFirstIntegral_ne_zero_iff (hdomC R hR)).mpr (hW₁_sub hRC).2.2.2
  have hprod : deriv (fun w ↦ suleimanovFirstIntegral R w) (ψ (R, C)) *
      (kudashevNum R (ψ (R, C)) * deriv (fun r ↦ ψ (r, C)) R - abelRHS R (ψ (R, C))) = 0 := by
    linear_combination kudashevNum R (ψ (R, C)) * hderiv_zero - hpde
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdz_ne)

/-- Continuity of `Im(c₁(R, z))` on `abDomainℝ`. -/
theorem continuousAt_coeffC1_im_of_mem_abDomainℝ {p : ℝ × ℝ} (hp : p ∈ abDomainℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ (coeffC1 (q.1 : ℂ) (q.2 : ℂ) (branchSqrt (q.1 : ℂ))).im) p := by
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp
  have hs_cont : ContinuousAt (fun q : ℝ × ℝ ↦ branchSqrt (q.1 : ℂ)) p :=
    ContinuousAt.comp (g := branchSqrt) (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ))
      ((analyticAt_branchSqrt_of_mem_slitPlane hpC.1).continuousAt)
      (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst)
  have hq1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hq2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_snd
  have hb1 :
      ContinuousAt (fun q : ℝ × ℝ ↦ coeffB1 (q.1 : ℂ) (q.2 : ℂ) (branchSqrt (q.1 : ℂ))) p := by
    simp only [coeffB1_def]; fun_prop
  have hb2 : ContinuousAt (fun q : ℝ × ℝ ↦ coeffB2 (q.1 : ℂ) (branchSqrt (q.1 : ℂ))) p := by
    simp only [coeffB2_def]; fun_prop
  have hc1 :
      ContinuousAt (fun q : ℝ × ℝ ↦ coeffC1 (q.1 : ℂ) (q.2 : ℂ) (branchSqrt (q.1 : ℂ))) p := by
    simp only [coeffC1_def]
    refine ContinuousAt.div ?_ (hb1.mul hb2) (mul_ne_zero hpC.2.1 hpC.2.2.1)
    simp only [coeffA1_def, coeffB3_def, coeffA2_def, coeffA9_def]; fun_prop
  exact Complex.continuous_im.continuousAt.comp hc1

/-- Signed Real Implicit Function Theorem for Kudashev's Abel equation Eq. (2.6) on an open
region `D₀` where `suleimanovFirstIntegral` has constant phase `exp(σ i π / 3)`. -/
theorem exists_isAbelODESol_of_realFirstIntegral_signed {R₀ z₀ : ℝ} {σ : ℝ}
    {D₀ : Set (ℝ × ℝ)} (hp : (R₀, z₀) ∈ abDomainℝ) (hD₀ : IsOpen D₀) (hpD₀ : (R₀, z₀) ∈ D₀)
    (hsign : ∀ p : ℝ × ℝ, p ∈ abDomainℝ ∩ D₀ →
      suleimanovFirstIntegral (p.1 : ℂ) (p.2 : ℂ) =
        Complex.exp ((σ : ℂ) * Complex.I * Real.pi / 3) *
          (suleimanovRealFirstIntegral σ p.1 p.2 : ℂ))
    (hnondeg : partialZCoeffPoly (R₀ : ℂ) (z₀ : ℂ)
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (R₀ : ℂ)) ≠ 0) :
    ∃ (U W : Set ℝ) (z : ℝ → ℝ → ℝ),
      IsOpen U ∧ R₀ ∈ U ∧ IsOpen W ∧ suleimanovRealFirstIntegral σ R₀ z₀ ∈ W ∧
      z (suleimanovRealFirstIntegral σ R₀ z₀) R₀ = z₀ ∧
      ∀ c ∈ W, (∀ R ∈ U, (R, z c R) ∈ abDomainℝ) ∧
        (∀ R ∈ U, suleimanovRealFirstIntegral σ R (z c R) = c) ∧
        IsAbelODESol (z c) U := by
  let rot : ℂ := Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3)
  let Iℝ : ℝ × ℝ → ℝ := Function.uncurry (suleimanovRealFirstIntegral σ)
  let D : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2) ∈ abDomainℝ ∩ D₀}
  have hD : IsOpen D :=
    (isOpen_abDomainℝ.inter hD₀).preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hIℝ_cd : ContDiffOn ℝ 1 Iℝ abDomainℝ := by
    intro p hp'
    have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp'
    have hana := analyticAt_suleimanovFirstIntegral_uncurry hpC
    have hanaR : AnalyticAt ℝ (Function.uncurry suleimanovFirstIntegral) ((p.1 : ℂ), (p.2 : ℂ)) :=
      hana.restrictScalars
    have hcdC : ContDiffAt ℝ 1 (Function.uncurry suleimanovFirstIntegral)
        ((p.1 : ℂ), (p.2 : ℂ)) :=
      hanaR.contDiffAt (n := 1)
    have hemb : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) p :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd) |>.contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
        rot * (Function.uncurry suleimanovFirstIntegral ∘ fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) q)
        p :=
      contDiffAt_const.mul (hcdC.comp p hemb)
    exact (Complex.reCLM.contDiff.contDiffAt.comp p hcomp).contDiffWithinAt
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Iℝ (q.1.1, q.2) - q.1.2
  have hG : ContDiffOn ℝ 1 G D :=
    ((hIℝ_cd.mono Set.inter_subset_left).comp ((contDiff_fst.fst.prodMk contDiff_snd).contDiffOn)
      (fun _ hq ↦ hq)).sub contDiff_fst.snd.contDiffOn
  set c₀ : ℝ := suleimanovRealFirstIntegral σ R₀ z₀
  have hmem₀ : ((R₀, c₀), z₀) ∈ D := ⟨hp, hpD₀⟩
  have hG0 : G ((R₀, c₀), z₀) = 0 := sub_self c₀
  have hpC₀ := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp
  have hdzC_ne : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ) ≠ 0 :=
    (deriv_snd_suleimanovFirstIntegral_ne_zero_iff hpC₀).mpr hnondeg
  have hdz_rel :
      deriv (fun w : ℝ ↦ suleimanovRealFirstIntegral σ R₀ w) z₀ =
        (rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)).re := by
    have hd1 : HasDerivAt (fun w : ℝ ↦ suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ))
        (deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)) z₀ := by
      simpa [Function.comp_def] using
        ((analyticAt_suleimanovFirstIntegral_snd hpC₀).differentiableAt.hasDerivAt).comp_of_eq
          z₀ Complex.ofRealCLM.hasDerivAt rfl
    have hd2 : HasDerivAt (fun w : ℝ ↦ suleimanovRealFirstIntegral σ R₀ w)
        (Complex.reCLM (rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)))
        z₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z₀ (hd1.const_mul rot)
    simpa [Complex.reCLM_apply] using hd2.deriv
  have hdz_im_zero :
      (rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)).im = 0 := by
    have hev_dom : ∀ᶠ w : ℝ in 𝓝 z₀, (R₀, w) ∈ abDomainℝ ∩ D₀ :=
      (continuousAt_const.prodMk continuousAt_id)
        ((isOpen_abDomainℝ.inter hD₀).mem_nhds ⟨hp, hpD₀⟩)
    have hd1 : HasDerivAt (fun w : ℝ ↦ rot * suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ))
        (rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)) z₀ := by
      have h0 : HasDerivAt (fun w : ℝ ↦ suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ))
          (deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)) z₀ := by
        simpa [Function.comp_def] using
          ((analyticAt_suleimanovFirstIntegral_snd hpC₀).differentiableAt.hasDerivAt).comp_of_eq
            z₀ Complex.ofRealCLM.hasDerivAt rfl
      exact h0.const_mul rot
    have hev_real : (fun w : ℝ ↦ rot * suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ)) =ᶠ[𝓝 z₀]
        fun w : ℝ ↦ (suleimanovRealFirstIntegral σ R₀ w : ℂ) := by
      filter_upwards [hev_dom] with w hw
      rw [hsign (R₀, w) hw]
      dsimp only [rot]
      rw [← mul_assoc, ← Complex.exp_add,
        show -(σ : ℂ) * Complex.I * Real.pi / 3 + (σ : ℂ) * Complex.I * Real.pi / 3 = 0 by ring,
        Complex.exp_zero, one_mul]
    have hd_im : HasDerivAt (fun w : ℝ ↦ (rot * suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ)).im)
        (rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ)).im z₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt z₀ hd1
    have hev_im : (fun w : ℝ ↦ (rot * suleimanovFirstIntegral (R₀ : ℂ) (w : ℂ)).im) =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hev_real] with w hw
      simp [hw]
    exact (hd_im.congr_of_eventuallyEq hev_im.symm).unique (hasDerivAt_const z₀ (0 : ℝ))
  set c : ℝ := deriv (fun w : ℝ ↦ suleimanovRealFirstIntegral σ R₀ w) z₀
  have hc : c ≠ 0 := by
    intro h0
    apply hdzC_ne
    have hprod0 : rot * deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ) = 0 := by
      apply Complex.ext
      · rw [← hdz_rel]; exact h0
      · exact hdz_im_zero
    exact (mul_eq_zero.mp hprod0).resolve_left (Complex.exp_ne_zero _)
  have hdG : HasFDerivAt (fun v : ℝ ↦ G ((R₀, c₀), v)) (c • ContinuousLinearMap.id ℝ ℝ) z₀ := by
    have hd1 : HasDerivAt (fun v : ℝ ↦ suleimanovRealFirstIntegral σ R₀ v - c₀) c z₀ :=
      (((hIℝ_cd.contDiffAt (isOpen_abDomainℝ.mem_nhds hp)).comp z₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasDerivAt.sub_const
        c₀
    rw [show c • ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ).smulRight c from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]]
    exact hd1.hasFDerivAt
  have hslice := ((hG.contDiffAt (hD.mem_nhds hmem₀)).differentiableAt
    one_ne_zero).hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right (R₀, c₀) z₀) |>.unique hdG
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ c * v, map_add' := mul_add c,
      map_smul' := fun a b ↦ by simp [mul_left_comm], invFun := fun v ↦ c⁻¹ * v,
      left_inv := fun v ↦ by simp [hc], right_inv := fun v ↦ by simp [hc],
      continuous_toFun := continuous_const_mul c, continuous_invFun := continuous_const_mul c⁻¹ }
  have hi : (fderiv ℝ G ((R₀, c₀), z₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨e, by rw [hslice]; exact ContinuousLinearMap.ext fun v ↦ by simp [e, smul_eq_mul]⟩
  obtain ⟨W₀, hW₀, hmemW₀, hψ⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hG hD hmem₀ one_ne_zero hi
  let hAt := hG.contDiffAt (hD.mem_nhds hmem₀)
  let ψ : ℝ × ℝ → ℝ := hAt.implicitFunction one_ne_zero hi
  have hψ_self : ψ (R₀, c₀) = z₀ := hAt.implicitFunction_apply_self one_ne_zero hi
  have hψ_cont : ContinuousAt ψ (R₀, c₀) := (hψ.contDiffAt (hW₀.mem_nhds hmemW₀)).continuousAt
  have hψ_dom_ev : ∀ᶠ q in 𝓝 (R₀, c₀), (q.1, ψ q) ∈ abDomainℝ ∩ D₀ :=
    (continuousAt_fst.prodMk hψ_cont)
      ((isOpen_abDomainℝ.inter hD₀).mem_nhds (by simpa [hψ_self] using ⟨hp, hpD₀⟩))
  have hψ_imp : ∀ᶠ q in 𝓝 (R₀, c₀), suleimanovRealFirstIntegral σ q.1 (ψ q) = q.2 := by
    filter_upwards [hAt.eventually_apply_implicitFunction one_ne_zero hi] with q hq
    exact sub_eq_zero.mp (hq.trans hG0)
  have hnondeg_ev : ∀ᶠ q in 𝓝 (R₀, c₀),
      partialZCoeffPoly (q.1 : ℂ) (ψ q : ℂ)
        (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (q.1 : ℂ)) ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
        partialZCoeffPoly (q.1 : ℂ) (ψ q : ℂ)
          (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (q.1 : ℂ))) (R₀, c₀) := by
      have hs_cont : ContinuousAt (fun q : ℝ × ℝ ↦ branchSqrt (q.1 : ℂ)) (R₀, c₀) :=
        ContinuousAt.comp (g := branchSqrt) (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ))
          ((analyticAt_branchSqrt_of_mem_slitPlane hpC₀.1).continuousAt)
          (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst)
      have hfst : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) (R₀, c₀) :=
        Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
      have hsnd : ContinuousAt (fun q : ℝ × ℝ ↦ (ψ q : ℂ)) (R₀, c₀) :=
        Complex.continuous_ofReal.continuousAt.comp hψ_cont
      simp only [partialZCoeffPoly_def, coreCDenT_def, coreCNumT_def, coreA0T_def, coreB0_def]
      fun_prop
    exact hcont.eventually_ne (by simpa [hψ_self] using hnondeg)
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hW₀.mem_nhds hmemW₀)
      (Filter.inter_mem hψ_dom_ev (Filter.inter_mem hψ_imp hnondeg_ev)))
  obtain ⟨U, W, hU, hW, hRU, hcW, hUW⟩ := isOpen_prod_iff.mp hW₁_open R₀ c₀ hW₁_mem
  refine ⟨U, W, fun c' R ↦ ψ (R, c'), hU, hRU, hW, hcW, hψ_self, fun c' hc' ↦ ?_⟩
  have hdomC0 : ∀ R ∈ U, (R, ψ (R, c')) ∈ abDomainℝ ∩ D₀ := fun R hR ↦
    (hW₁_sub (hUW (Set.mk_mem_prod hR hc'))).2.1
  have hdomC : ∀ R ∈ U, (R, ψ (R, c')) ∈ abDomainℝ := fun R hR ↦ (hdomC0 R hR).1
  have himpC : ∀ R ∈ U, suleimanovRealFirstIntegral σ R (ψ (R, c')) = c' := fun R hR ↦
    (hW₁_sub (hUW (Set.mk_mem_prod hR hc'))).2.2.1
  rw [IsAbelODESol_def]
  refine ⟨hdomC, himpC, hU, fun R hR ↦ ?_⟩
  have hRc : (R, c') ∈ W₁ := hUW (Set.mk_mem_prod hR hc')
  have hψ_diff_slice : DifferentiableAt ℝ (fun r ↦ ψ (r, c')) R :=
    ((hψ.contDiffAt (hW₀.mem_nhds (hW₁_sub hRc).1)).differentiableAt one_ne_zero).comp R
      (differentiableAt_id.prodMk (differentiableAt_const c'))
  refine ⟨hψ_diff_slice, ?_⟩
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ (hdomC R hR)
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry hpC
  have hp_fderivC := hp_ana.differentiableAt.hasFDerivAt
  have hp_fderivR := hp_fderivC.restrictScalars ℝ
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) ((R : ℂ), (ψ (R, c') : ℂ))
  have hR_line : HasDerivAt (fun r : ℂ ↦ (r, (ψ (R, c') : ℂ))) ((1 : ℂ), (0 : ℂ)) (R : ℂ) :=
    (hasDerivAt_id (R : ℂ)).prodMk (hasDerivAt_const (R : ℂ) (ψ (R, c') : ℂ))
  have hz_line : HasDerivAt (fun w : ℂ ↦ ((R : ℂ), w)) ((0 : ℂ), (1 : ℂ)) (ψ (R, c') : ℂ) :=
    (hasDerivAt_const (ψ (R, c') : ℂ) (R : ℂ)).prodMk (hasDerivAt_id (ψ (R, c') : ℂ))
  have hR_deriv :
      deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (ψ (R, c') : ℂ)) (R : ℂ) = L (1, 0) := by
    simpa [L, Function.comp_def] using (hp_fderivC.comp_hasDerivAt (R : ℂ) hR_line).deriv
  have hz_deriv :
      deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R : ℂ) w) (ψ (R, c') : ℂ) = L (0, 1) := by
    simpa [L, Function.comp_def] using (hp_fderivC.comp_hasDerivAt (ψ (R, c') : ℂ) hz_line).deriv
  have hcurve : HasDerivAt (fun r : ℝ ↦ ((r : ℂ), (ψ (r, c') : ℂ)))
      ((1 : ℂ), ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ)) R :=
    Complex.ofRealCLM.hasDerivAt.prodMk hψ_diff_slice.hasDerivAt.ofReal_comp
  have hcomp := hp_fderivR.comp_hasDerivAt R hcurve
  have hev_const : (fun r : ℝ ↦ suleimanovFirstIntegral (r : ℂ) (ψ (r, c') : ℂ)) =ᶠ[𝓝 R]
      fun _ ↦ Complex.exp ((σ : ℂ) * Complex.I * Real.pi / 3) * (c' : ℂ) := by
    filter_upwards [hU.mem_nhds hR] with r hr
    rw [hsign (r, ψ (r, c')) (hdomC0 r hr), himpC r hr]
  have hderiv_zero : L ((1 : ℂ), ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ)) = 0 := by
    simpa [L, Function.comp_def] using
      (hcomp.congr_of_eventuallyEq hev_const.symm).unique (hasDerivAt_const R _)
  have hvec : ((1 : ℂ), ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ)) =
      (1 : ℂ) • ((1 : ℂ), (0 : ℂ)) +
        ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    ← hR_deriv, ← hz_deriv] at hderiv_zero
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ hpC
  have hdz_ne : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R : ℂ) w) (ψ (R, c') : ℂ) ≠ 0 :=
    (deriv_snd_suleimanovFirstIntegral_ne_zero_iff hpC).mpr (hW₁_sub hRc).2.2.2
  have hprod : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R : ℂ) w) (ψ (R, c') : ℂ) *
      (kudashevNum (R : ℂ) (ψ (R, c') : ℂ) * ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ) -
        abelRHS (R : ℂ) (ψ (R, c') : ℂ)) = 0 := by
    linear_combination kudashevNum (R : ℂ) (ψ (R, c') : ℂ) * hderiv_zero - hpde
  have habelC : kudashevNum (R : ℂ) (ψ (R, c') : ℂ) * ((deriv (fun r ↦ ψ (r, c')) R : ℝ) : ℂ) =
      abelRHS (R : ℂ) (ψ (R, c') : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdz_ne)
  exact Complex.ofReal_injective (by simpa [kudashevNum_def, abelRHS_def] using habelC)

/-- **Real Implicit Function Theorem for Kudashev's Abel equation Eq. (2.6)**: near any
`(R₀, z₀) ∈ abDomainℝ` with `partialZCoeffPoly R₀ z₀ (i √15 branchSqrt R₀) ≠ 0`, there is a sign
`σ ∈ {1, -1}` such that the real rotated first-integral level sets
`suleimanovRealFirstIntegral σ R (z R) = c` locally determine a 1-parameter family of smooth
solutions of Eq. (2.6) with `z(R₀; c₀) = z₀`. -/
theorem exists_isAbelODESol_of_realFirstIntegral {R₀ z₀ : ℝ} (hp : (R₀, z₀) ∈ abDomainℝ)
    (hnondeg : partialZCoeffPoly (R₀ : ℂ) (z₀ : ℂ)
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (R₀ : ℂ)) ≠ 0) :
    ∃ (σ : ℝ) (U W : Set ℝ) (z : ℝ → ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ IsOpen U ∧ R₀ ∈ U ∧ IsOpen W ∧
      suleimanovRealFirstIntegral σ R₀ z₀ ∈ W ∧
      z (suleimanovRealFirstIntegral σ R₀ z₀) R₀ = z₀ ∧
      ∀ c ∈ W, (∀ R ∈ U, (R, z c R) ∈ abDomainℝ) ∧
        (∀ R ∈ U, suleimanovRealFirstIntegral σ R (z c R) = c) ∧
        IsAbelODESol (z c) U := by
  have him_ne := coeffC1_im_ne_zero_of_mem_abDomainℝ hp
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · let D₀ : Set (ℝ × ℝ) :=
      abDomainℝ ∩ {p | (coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))).im < 0}
    have hD₀ : IsOpen D₀ := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hp', hp_im⟩
      exact Filter.inter_mem (isOpen_abDomainℝ.mem_nhds hp')
        ((continuousAt_coeffC1_im_of_mem_abDomainℝ hp').eventually_lt continuousAt_const hp_im)
    obtain ⟨U, W, z, hU, hRU, hW, hcW, hz0, hsol⟩ :=
      exists_isAbelODESol_of_realFirstIntegral_signed (σ := -1) (D₀ := D₀) hp hD₀ ⟨hp, him_neg⟩
        (fun p hp' ↦ by
          convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_neg hp'.1 hp'.2.2 using 2
          simp) hnondeg
    exact ⟨-1, U, W, z, Or.inr rfl, hU, hRU, hW, hcW, hz0, hsol⟩
  · let D₀ : Set (ℝ × ℝ) :=
      abDomainℝ ∩ {p | 0 < (coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))).im}
    have hD₀ : IsOpen D₀ := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨hp', hp_im⟩
      exact Filter.inter_mem (isOpen_abDomainℝ.mem_nhds hp')
        (continuousAt_const.eventually_lt (continuousAt_coeffC1_im_of_mem_abDomainℝ hp') hp_im)
    obtain ⟨U, W, z, hU, hRU, hW, hcW, hz0, hsol⟩ :=
      exists_isAbelODESol_of_realFirstIntegral_signed (σ := 1) (D₀ := D₀) hp hD₀ ⟨hp, him_pos⟩
        (fun p hp' ↦ by
          convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos hp'.1 hp'.2.2 using 2
          simp) hnondeg
    exact ⟨1, U, W, z, Or.inl rfl, hU, hRU, hW, hcW, hz0, hsol⟩

end Papers.arxiv_2109_06512
