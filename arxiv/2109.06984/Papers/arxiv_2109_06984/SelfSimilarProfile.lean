module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ben-Naim, P. L. Krapivsky, "Monotonicity
   in the averaging process", arXiv:2109.06984 (v1), https://arxiv.org/abs/2109.06984, DOI:
   https://doi.org/10.1088/1751-8121/ac354f. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2109_06984.AveragingProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Self-Similar Scaling Profile of the Averaging Process

This module formalizes the self-similar scaling profile `𝓕(V) = 2 / (π (1 + V²)²)` and exact
self-similar time-dependent solutions `F(v, t)` of the nonlinear kinetic rate equations for both
pure averaging (Section 2, `\eqref{Fvt-scaling}`) and partial averaging (Appendix A,
`\eqref{Fvt-scaling-p}`) from E. Ben-Naim and P. L. Krapivsky, *Monotonicity in the averaging
process* (`arXiv:2109.06984v1`).

## Main declarations

- `Papers.arxiv_2109_06984.scalingProfile`: universal scaling profile
  `𝓕(V) = (2 / π) / (1 + V²)²`.
- `Papers.arxiv_2109_06984.selfSimilarDensityPartial`: self-similar opinion density
  `F(v, t) = e^{p(1-p)t} 𝓕(v e^{p(1-p)t})` for partial averaging (`\eqref{Fvt-scaling-p}`).
- `Papers.arxiv_2109_06984.selfSimilarDensity`: self-similar opinion density
  `F(v, t) = e^{t/4} 𝓕(v e^{t/4})` for pure averaging (`\eqref{Fvt-scaling}`).
- `Papers.arxiv_2109_06984.integral_scalingProfile`,
  `Papers.arxiv_2109_06984.integral_mul_scalingProfile`, and
  `Papers.arxiv_2109_06984.integral_sq_mul_scalingProfile`: unit mass, zero mean, and unit
  variance of `𝓕(V)`.
- `Papers.arxiv_2109_06984.partialCollisionOp_scalingProfile`: exact nonlinear collision action
  `𝒬_p[𝓕](V) = p (1 - p) (𝓕(V) + V 𝓕'(V))`.
- `Papers.arxiv_2109_06984.selfSimilarDensityPartial_solves_rateEq` and
  `Papers.arxiv_2109_06984.selfSimilarDensity_solves_rateEq`: verification that `F(v, t)` solves
  `\eqref{Fvt-eq-p}` and `\eqref{Fvt-eq}` identically.

## Source correspondence

- `\eqref{Fvt-scaling}` (`monotonicity.tex:155`): `scalingProfile`, `selfSimilarDensity`,
  `integral_scalingProfile`, `selfSimilarDensity_solves_rateEq`.
- `\eqref{Fvt-scaling-p}` (`monotonicity.tex:626`): `selfSimilarDensityPartial`,
  `partialCollisionOp_scalingProfile`, `selfSimilarDensityPartial_solves_rateEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06984

open MeasureTheory Filter Topology

/-! ### Self-Similar Scaling Profile and Densities -/

/-- Universal self-similar scaling profile `𝓕(V) = 2 / (π (1 + V²)²)` (`\eqref{Fvt-scaling}`). -/
@[expose] noncomputable def scalingProfile (V : ℝ) : ℝ :=
  (2 / Real.pi) / (1 + V ^ 2) ^ 2

/-- Unapplied definition equation for `scalingProfile`. -/
theorem scalingProfile_def :
    scalingProfile = fun V : ℝ ↦ (2 / Real.pi) / (1 + V ^ 2) ^ 2 :=
  rfl

/-- Pointwise evaluation of `scalingProfile`. -/
@[simp]
theorem scalingProfile_apply (V : ℝ) :
    scalingProfile V = (2 / Real.pi) / (1 + V ^ 2) ^ 2 :=
  rfl

/-- Self-similar opinion density `F(v, t) = e^{p(1-p)t} 𝓕(v e^{p(1-p)t})` for partial averaging
with parameter `p` (`\eqref{Fvt-scaling-p}`). -/
@[expose] noncomputable def selfSimilarDensityPartial (p v t : ℝ) : ℝ :=
  Real.exp (p * (1 - p) * t) * scalingProfile (v * Real.exp (p * (1 - p) * t))

/-- Unapplied definition equation for `selfSimilarDensityPartial`. -/
theorem selfSimilarDensityPartial_def :
    selfSimilarDensityPartial = fun p v t : ℝ ↦
      Real.exp (p * (1 - p) * t) * scalingProfile (v * Real.exp (p * (1 - p) * t)) :=
  rfl

/-- Pointwise evaluation of `selfSimilarDensityPartial`. -/
@[simp]
theorem selfSimilarDensityPartial_apply (p v t : ℝ) :
    selfSimilarDensityPartial p v t =
      Real.exp (p * (1 - p) * t) * scalingProfile (v * Real.exp (p * (1 - p) * t)) :=
  rfl

/-- Self-similar opinion density `F(v, t) = e^{t/4} 𝓕(v e^{t/4})` for pure averaging
(`p = 1 / 2`, `\eqref{Fvt-scaling}`). -/
@[expose] noncomputable def selfSimilarDensity (v t : ℝ) : ℝ :=
  selfSimilarDensityPartial (1 / 2) v t

/-- Unapplied definition equation for `selfSimilarDensity`. -/
theorem selfSimilarDensity_def :
    selfSimilarDensity = fun v t : ℝ ↦ selfSimilarDensityPartial (1 / 2) v t :=
  rfl

/-- Pointwise evaluation of `selfSimilarDensity`. -/
@[simp]
theorem selfSimilarDensity_apply (v t : ℝ) :
    selfSimilarDensity v t = selfSimilarDensityPartial (1 / 2) v t :=
  rfl

/-- Explicit `e^{t/4}` scaling form of `selfSimilarDensity` (`\eqref{Fvt-scaling}`). -/
theorem selfSimilarDensity_eq_exp (v t : ℝ) :
    selfSimilarDensity v t = Real.exp (t / 4) * scalingProfile (v * Real.exp (t / 4)) := by
  have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) * t = t / 4 := by ring
  rw [selfSimilarDensity_apply, selfSimilarDensityPartial_apply, hquarter]

/-! ### Positivity, Parity, Differentiability, and Integrability -/

private lemma one_add_sq_pos (V : ℝ) : 0 < 1 + V ^ 2 := by
  nlinarith [sq_nonneg V]

private lemma one_add_sq_ne_zero (V : ℝ) : 1 + V ^ 2 ≠ 0 :=
  (one_add_sq_pos V).ne'

/-- The scaling profile `𝓕(V)` is strictly positive everywhere. -/
theorem scalingProfile_pos (V : ℝ) : 0 < scalingProfile V := by
  rw [scalingProfile_apply]
  exact div_pos (div_pos two_pos Real.pi_pos) (pow_pos (one_add_sq_pos V) 2)

/-- The scaling profile `𝓕(V)` is an even function of `V`. -/
theorem scalingProfile_neg (V : ℝ) : scalingProfile (-V) = scalingProfile V := by
  simp [scalingProfile_apply]

/-- Derivative of `𝓕(V)`: `𝓕'(V) = -(8 V / π) / (1 + V²)³`. -/
theorem hasDerivAt_scalingProfile (V : ℝ) :
    HasDerivAt scalingProfile (-(8 * V / Real.pi) / (1 + V ^ 2) ^ 3) V := by
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * V) V := by
    simpa using ((hasDerivAt_pow 2 V).const_add (1 : ℝ))
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2)
      (2 * (1 + V ^ 2) ^ 1 * (2 * V)) V :=
    hbase.pow 2
  have hinv : HasDerivAt (fun x : ℝ ↦ ((1 + x ^ 2) ^ 2)⁻¹)
      (-(2 * (1 + V ^ 2) ^ 1 * (2 * V)) / ((1 + V ^ 2) ^ 2) ^ 2) V :=
    hsq.inv (pow_ne_zero 2 (one_add_sq_ne_zero V))
  have hmul : HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * ((1 + x ^ 2) ^ 2)⁻¹)
      ((2 / Real.pi) * (-(2 * (1 + V ^ 2) ^ 1 * (2 * V)) / ((1 + V ^ 2) ^ 2) ^ 2)) V :=
    hinv.const_mul (2 / Real.pi)
  have hfun : (fun x : ℝ ↦ (2 / Real.pi) * ((1 + x ^ 2) ^ 2)⁻¹) = scalingProfile := by
    ext x
    simp [scalingProfile_apply, div_eq_mul_inv]
  rw [hfun] at hmul
  convert hmul using 1
  have hden : 1 + V ^ 2 ≠ 0 := one_add_sq_ne_zero V
  field_simp [hden]
  ring

/-- Pointwise `deriv` value of `scalingProfile`. -/
theorem deriv_scalingProfile (V : ℝ) :
    deriv scalingProfile V = -(8 * V / Real.pi) / (1 + V ^ 2) ^ 3 :=
  (hasDerivAt_scalingProfile V).deriv

private lemma continuous_scalingProfile : Continuous scalingProfile :=
  continuous_iff_continuousAt.mpr fun V ↦ (hasDerivAt_scalingProfile V).continuousAt

private lemma scalingProfile_le_dom (V : ℝ) :
    scalingProfile V ≤ (2 / Real.pi) * (1 + V ^ 2)⁻¹ := by
  have hpos : 0 < 1 + V ^ 2 := one_add_sq_pos V
  have hle : 1 + V ^ 2 ≤ (1 + V ^ 2) ^ 2 := by nlinarith [sq_nonneg V]
  have hinv : ((1 + V ^ 2) ^ 2)⁻¹ ≤ (1 + V ^ 2)⁻¹ :=
    inv_anti₀ hpos hle
  have hc : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  simpa [scalingProfile_apply, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hc

/-- The scaling profile `𝓕` is Lebesgue integrable on `ℝ`. -/
theorem integrable_scalingProfile : Integrable scalingProfile := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
    continuous_scalingProfile.aestronglyMeasurable (Filter.Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_of_nonneg (scalingProfile_pos V).le]
  exact scalingProfile_le_dom V

/-- The first-moment integrand `V ↦ V * 𝓕(V)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mul_scalingProfile : Integrable (fun V : ℝ ↦ V * scalingProfile V) := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
    (continuous_id.mul continuous_scalingProfile).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scalingProfile_pos V)]
  have habs : |V| ≤ 1 + V ^ 2 := by
    have hsq : |V| ^ 2 = V ^ 2 := sq_abs V
    nlinarith [abs_nonneg V, sq_nonneg (|V| - 1)]
  calc
    |V| * scalingProfile V ≤ (1 + V ^ 2) * scalingProfile V :=
      mul_le_mul_of_nonneg_right habs (scalingProfile_pos V).le
    _ = (2 / Real.pi) * (1 + V ^ 2)⁻¹ := by
      have hden : 1 + V ^ 2 ≠ 0 := one_add_sq_ne_zero V
      simp only [scalingProfile_apply]
      field_simp [hden]

/-- The second-moment integrand `V ↦ V² * 𝓕(V)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_mul_scalingProfile : Integrable (fun V : ℝ ↦ V ^ 2 * scalingProfile V) := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
    ((continuous_pow 2).mul continuous_scalingProfile).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V ↦ ?_)
  have hnonneg : 0 ≤ V ^ 2 * scalingProfile V :=
    mul_nonneg (sq_nonneg V) (scalingProfile_pos V).le
  rw [Real.norm_of_nonneg hnonneg]
  have hle : V ^ 2 ≤ 1 + V ^ 2 := by linarith
  calc
    V ^ 2 * scalingProfile V ≤ (1 + V ^ 2) * scalingProfile V :=
      mul_le_mul_of_nonneg_right hle (scalingProfile_pos V).le
    _ = (2 / Real.pi) * (1 + V ^ 2)⁻¹ := by
      have hden : 1 + V ^ 2 ≠ 0 := one_add_sq_ne_zero V
      simp only [scalingProfile_apply]
      field_simp [hden]

/-! ### Normalization and Moments of the Scaling Profile -/

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun V : ℝ ↦ V / (1 + V ^ 2)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun V : ℝ ↦ V⁻¹ + V) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun V hV ↦ le_add_of_nonneg_left (inv_nonneg.mpr hV))
      tendsto_id
  have h1 : Tendsto (fun V : ℝ ↦ (V⁻¹ + V)⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop hsum
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have hV0 : V ≠ 0 := hV.ne'
  have hden : 1 + V ^ 2 ≠ 0 := one_add_sq_ne_zero V
  field_simp [hV0, hden]

private lemma tendsto_div_one_add_sq_atBot :
    Tendsto (fun V : ℝ ↦ V / (1 + V ^ 2)) atBot (𝓝 0) := by
  have hneg : Tendsto (fun V : ℝ ↦ -((-V) / (1 + (-V) ^ 2))) atBot (𝓝 (-0)) :=
    (tendsto_div_one_add_sq_atTop.comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at hneg
  refine hneg.congr fun V ↦ ?_
  ring

/-- Unit normalization of the scaling profile: `∫_{-∞}^∞ 𝓕(V) dV = 1` (`\eqref{Fvt-scaling}`). -/
theorem integral_scalingProfile : (∫ V : ℝ, scalingProfile V) = 1 := by
  let F₀ : ℝ → ℝ := fun V ↦ (1 / Real.pi) * (V / (1 + V ^ 2) + Real.arctan V)
  have hderiv : ∀ V : ℝ, HasDerivAt F₀ (scalingProfile V) V := by
    intro V
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * V) V := by
      simpa using (hasDerivAt_pow 2 V).const_add (1 : ℝ)
    have hq := (hasDerivAt_id V).div hden (one_add_sq_ne_zero V)
    refine ((hq.add (Real.hasDerivAt_arctan V)).const_mul (1 / Real.pi)).congr_deriv ?_
    simp only [scalingProfile_apply, id_eq]
    field_simp [one_add_sq_ne_zero V, Real.pi_pos.ne']; ring
  have hbot : Tendsto F₀ atBot (𝓝 (-(1 / 2))) := by
    have hlim := (tendsto_div_one_add_sq_atBot.add
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)).const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (0 + -(Real.pi / 2)) = -(1 / 2) := by
      field_simp [Real.pi_pos.ne']; ring
    rwa [hval] at hlim
  have htop : Tendsto F₀ atTop (𝓝 (1 / 2)) := by
    have hlim := (tendsto_div_one_add_sq_atTop.add
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (0 + Real.pi / 2) = 1 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    rwa [hval] at hlim
  rw [integral_of_hasDerivAt_of_tendsto hderiv integrable_scalingProfile hbot htop]; norm_num

/-- Zero first moment of the scaling profile: `∫_{-∞}^∞ V 𝓕(V) dV = 0`. -/
theorem integral_mul_scalingProfile : (∫ V : ℝ, V * scalingProfile V) = 0 := by
  have hrefl := Measure.integral_comp_mul_left (fun V : ℝ ↦ V * scalingProfile V) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hrefl
  have hodd : (∫ V : ℝ, (-1 * V) * scalingProfile (-1 * V)) =
      -(∫ V : ℝ, V * scalingProfile V) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only; have hneg1 : -1 * V = -V := by ring
    rw [hneg1, scalingProfile_neg]; ring
  rw [hodd] at hrefl; linarith

/-- Unit second moment of the scaling profile: `∫_{-∞}^∞ V² 𝓕(V) dV = 1`. -/
theorem integral_sq_mul_scalingProfile : (∫ V : ℝ, V ^ 2 * scalingProfile V) = 1 := by
  let F₂ : ℝ → ℝ := fun V ↦ (1 / Real.pi) * (Real.arctan V - V / (1 + V ^ 2))
  have hderiv : ∀ V : ℝ, HasDerivAt F₂ (V ^ 2 * scalingProfile V) V := by
    intro V
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * V) V := by
      simpa using (hasDerivAt_pow 2 V).const_add (1 : ℝ)
    have hq := (hasDerivAt_id V).div hden (one_add_sq_ne_zero V)
    refine (((Real.hasDerivAt_arctan V).sub hq).const_mul (1 / Real.pi)).congr_deriv ?_
    simp only [scalingProfile_apply, id_eq]
    field_simp [one_add_sq_ne_zero V, Real.pi_pos.ne']; ring
  have hbot : Tendsto F₂ atBot (𝓝 (-(1 / 2))) := by
    have hlim := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).sub
      tendsto_div_one_add_sq_atBot).const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (-(Real.pi / 2) - 0) = -(1 / 2) := by
      field_simp [Real.pi_pos.ne']; ring
    rwa [hval] at hlim
  have htop : Tendsto F₂ atTop (𝓝 (1 / 2)) := by
    have hlim := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub
      tendsto_div_one_add_sq_atTop).const_mul (1 / Real.pi)
    have hval : (1 / Real.pi) * (Real.pi / 2 - 0) = 1 / 2 := by
      field_simp [Real.pi_pos.ne']; ring
    rwa [hval] at hlim
  rw [integral_of_hasDerivAt_of_tendsto hderiv integrable_sq_mul_scalingProfile hbot htop]
  norm_num

/-! ### Exact Collision Operator Action on the Scaling Profile -/

private lemma integrable_scalingProfile_prod_affine {p : ℝ} (hp1 : p < 1) (V : ℝ) :
    Integrable (fun U : ℝ ↦ scalingProfile U * scalingProfile ((V - p * U) / (1 - p))) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have haff : Continuous (fun U : ℝ ↦ (V - p * U) / (1 - p)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).div_const _
  have hcont : Continuous
      (fun U : ℝ ↦ scalingProfile U * scalingProfile ((V - p * U) / (1 - p))) :=
    continuous_scalingProfile.mul (continuous_scalingProfile.comp haff)
  refine (integrable_scalingProfile.const_mul (2 / Real.pi)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U ↦ ?_)
  have hpos1 : 0 ≤ scalingProfile U := (scalingProfile_pos U).le
  have hpos2 : 0 ≤ scalingProfile ((V - p * U) / (1 - p)) := (scalingProfile_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hpos1 hpos2)]
  have hbound : scalingProfile ((V - p * U) / (1 - p)) ≤ 2 / Real.pi := by
    rw [scalingProfile_apply]
    have hge : 1 ≤ (1 + ((V - p * U) / (1 - p)) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((V - p * U) / (1 - p))]
    exact div_le_self (div_nonneg zero_le_two Real.pi_pos.le) hge
  calc
    scalingProfile U * scalingProfile ((V - p * U) / (1 - p))
        ≤ scalingProfile U * (2 / Real.pi) :=
      mul_le_mul_of_nonneg_left hbound hpos1
    _ = (2 / Real.pi) * scalingProfile U := mul_comm _ _

private lemma integral_scalingProfile_conv_half_zero :
    (∫ U : ℝ, scalingProfile U * scalingProfile ((0 - (1 / 2 : ℝ) * U) / (1 - 1 / 2))) =
      5 / (4 * Real.pi) := by
  let Φ₀ : ℝ → ℝ := fun U ↦ (4 / Real.pi ^ 2) *
    (U / (6 * (1 + U ^ 2) ^ 3) + 5 * U / (24 * (1 + U ^ 2) ^ 2) +
      (5 / 16) * (U / (1 + U ^ 2) + Real.arctan U))
  have hderiv : ∀ U : ℝ, HasDerivAt Φ₀
      (scalingProfile U * scalingProfile ((0 - (1 / 2 : ℝ) * U) / (1 - 1 / 2))) U := by
    intro U
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * U) U := by
      simpa using (hasDerivAt_pow 2 U).const_add (1 : ℝ)
    have h1 := (hasDerivAt_id U).fun_div ((hden.fun_pow 3).const_mul 6)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (one_add_sq_ne_zero U)))
    have h2 := ((hasDerivAt_id U).const_mul 5).fun_div ((hden.fun_pow 2).const_mul 24)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_add_sq_ne_zero U)))
    have h3 := (hasDerivAt_id U).fun_div hden (one_add_sq_ne_zero U)
    have htot := ((h1.fun_add h2).fun_add
      ((h3.fun_add (Real.hasDerivAt_arctan U)).const_mul (5 / 16))).const_mul (4 / Real.pi ^ 2)
    have harg : (0 - (1 / 2 : ℝ) * U) / (1 - 1 / 2) = -U := by ring
    refine htot.congr_deriv ?_
    rw [harg]; simp only [scalingProfile_apply, id_eq]
    field_simp [one_add_sq_ne_zero U, Real.pi_pos.ne']; ring
  have hden_top : Tendsto (fun U : ℝ ↦ 1 + U ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun U ↦ by linarith) (tendsto_pow_atTop (n := 2) (by decide))
  have hinv_pow2 : Tendsto (fun U : ℝ ↦ U / (1 + U ^ 2) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_div_one_add_sq_atTop.mul (Tendsto.inv_tendsto_atTop hden_top)
    rw [mul_zero] at h
    refine h.congr fun U ↦ ?_; dsimp only [Pi.inv_apply]; field_simp [one_add_sq_ne_zero U]
  have hinv_pow3 : Tendsto (fun U : ℝ ↦ U / (1 + U ^ 2) ^ 3) atTop (𝓝 0) := by
    have h := hinv_pow2.mul (Tendsto.inv_tendsto_atTop hden_top)
    rw [mul_zero] at h
    refine h.congr fun U ↦ ?_; dsimp only [Pi.inv_apply]; field_simp [one_add_sq_ne_zero U]
  have hinv_pow2_bot : Tendsto (fun U : ℝ ↦ U / (1 + U ^ 2) ^ 2) atBot (𝓝 0) := by
    have h := (hinv_pow2.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h; refine h.congr fun U ↦ ?_; dsimp only [Function.comp_apply]; ring
  have hinv_pow3_bot : Tendsto (fun U : ℝ ↦ U / (1 + U ^ 2) ^ 3) atBot (𝓝 0) := by
    have h := (hinv_pow3.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h; refine h.congr fun U ↦ ?_; dsimp only [Function.comp_apply]; ring
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harc_bot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hbot : Tendsto Φ₀ atBot (𝓝 (-(5 / (8 * Real.pi)))) := by
    have hlim := (((hinv_pow3_bot.div_const 6).add ((hinv_pow2_bot.const_mul 5).div_const 24)).add
      ((tendsto_div_one_add_sq_atBot.add harc_bot).const_mul (5 / 16))).const_mul (4 / Real.pi ^ 2)
    have hval : (4 / Real.pi ^ 2) * (0 / 6 + 5 * 0 / 24 + (5 / 16) * (0 + -(Real.pi / 2))) =
        -(5 / (8 * Real.pi)) := by field_simp [Real.pi_pos.ne']; ring
    rw [hval] at hlim
    refine hlim.congr fun U ↦ ?_; dsimp only [Φ₀]; field_simp [one_add_sq_ne_zero U]
  have htop : Tendsto Φ₀ atTop (𝓝 (5 / (8 * Real.pi))) := by
    have hlim := (((hinv_pow3.div_const 6).add ((hinv_pow2.const_mul 5).div_const 24)).add
      ((tendsto_div_one_add_sq_atTop.add harc_top).const_mul (5 / 16))).const_mul (4 / Real.pi ^ 2)
    have hval : (4 / Real.pi ^ 2) * (0 / 6 + 5 * 0 / 24 + (5 / 16) * (0 + Real.pi / 2)) =
        5 / (8 * Real.pi) := by field_simp [Real.pi_pos.ne']; ring
    rw [hval] at hlim
    refine hlim.congr fun U ↦ ?_; dsimp only [Φ₀]; field_simp [one_add_sq_ne_zero U]
  rw [integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_scalingProfile_prod_affine (by norm_num) 0) hbot htop]; ring

private lemma inv_one_add_sq_sq_eq (U : ℝ) :
    ((1 + U ^ 2) ^ 2)⁻¹ = (Real.pi / 2) * scalingProfile U := by
  simp only [scalingProfile_apply]; field_simp [Real.pi_pos.ne']

private lemma div_one_add_sq_sq_eq (U : ℝ) :
    U / (1 + U ^ 2) ^ 2 = (Real.pi / 2) * (U * scalingProfile U) := by
  simp only [scalingProfile_apply]; field_simp [Real.pi_pos.ne']

private lemma integrable_inv_one_add_sq_sq : Integrable (fun U : ℝ ↦ ((1 + U ^ 2) ^ 2)⁻¹) := by
  simpa only [funext inv_one_add_sq_sq_eq] using integrable_scalingProfile.const_mul (Real.pi / 2)

private lemma integral_inv_one_add_sq_sq : (∫ U : ℝ, ((1 + U ^ 2) ^ 2)⁻¹) = Real.pi / 2 := by
  rw [funext inv_one_add_sq_sq_eq, integral_const_mul, integral_scalingProfile, mul_one]

private lemma integrable_div_one_add_sq_sq : Integrable (fun U : ℝ ↦ U / (1 + U ^ 2) ^ 2) := by
  simpa only [funext div_one_add_sq_sq_eq] using
    integrable_mul_scalingProfile.const_mul (Real.pi / 2)

private lemma integral_div_one_add_sq_sq : (∫ U : ℝ, U / (1 + U ^ 2) ^ 2) = 0 := by
  rw [funext div_one_add_sq_sq_eq, integral_const_mul, integral_mul_scalingProfile, mul_zero]

private lemma integrable_comp_inv_affine {g : ℝ → ℝ} (hg : Integrable g) {p q V : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) : Integrable (fun U : ℝ ↦ g ((V - p * U) / q)) := by
  have h1 : Integrable (fun x : ℝ ↦ g ((-p / q) * x)) :=
    hg.comp_mul_left' (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp0) hq0).ne
  refine (h1.comp_sub_right (V / p)).congr (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only; congr 1; field_simp [hp0.ne', hq0.ne']; ring

private lemma integral_comp_inv_affine (g : ℝ → ℝ) {p q V : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    (∫ U : ℝ, g ((V - p * U) / q)) = (q / p) * ∫ w : ℝ, g w := by
  have hshift : (∫ U : ℝ, g ((V - p * U) / q)) = ∫ x : ℝ, g ((-p / q) * x) := by
    rw [← integral_sub_right_eq_self (μ := volume) (fun x : ℝ ↦ g ((-p / q) * x)) (V / p)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only; congr 1; field_simp [hp0.ne', hq0.ne']; ring
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left g (-p / q)
  have hnorm : |(-p / q)⁻¹| = q / p := by
    rw [abs_inv, abs_div, abs_neg, abs_of_pos hp0, abs_of_pos hq0, inv_div]
  rwa [hnorm, smul_eq_mul] at hscale

private lemma integrable_log_ratio_deriv {p q V : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    Integrable (fun U : ℝ ↦ 2 * U / (1 + U ^ 2) +
      (2 * p / q) * ((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2)) := by
  let a : ℝ := -2 * V * p / q ^ 2
  let b : ℝ := 2 * (V ^ 2 - p ^ 2 + q ^ 2) / q ^ 2
  let c : ℝ := 2 * V * p / q ^ 2
  let C : ℝ := |a| + |b| + |c|
  have hWint : Integrable (fun U : ℝ ↦ (1 + ((V - p * U) / q) ^ 2)⁻¹) :=
    integrable_comp_inv_affine integrable_inv_one_add_sq hp0 hq0
  have hcont : Continuous (fun U : ℝ ↦ 2 * U / (1 + U ^ 2) +
      (2 * p / q) * ((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2)) := by
    have hW : Continuous (fun U : ℝ ↦ (V - p * U) / q) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).div_const q
    exact ((continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
      one_add_sq_ne_zero).add ((continuous_const.mul hW).div (continuous_const.add (hW.pow 2))
        fun U ↦ one_add_sq_ne_zero _)
  refine (hWint.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U ↦ ?_)
  have hid : 2 * U / (1 + U ^ 2) + (2 * p / q) * ((V - p * U) / q) /
      (1 + ((V - p * U) / q) ^ 2) =
        ((a * U ^ 2 + b * U + c) / (1 + U ^ 2)) * (1 + ((V - p * U) / q) ^ 2)⁻¹ := by
    simp only [a, b, c]; field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero _, hq0.ne']; ring
  rw [hid, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (one_add_sq_pos ((V - p * U) / q)))]
  have hnum : |a * U ^ 2 + b * U + c| ≤ C * (1 + U ^ 2) := by
    have h1 : |U ^ 2| ≤ 1 + U ^ 2 := by rw [abs_of_nonneg (sq_nonneg U)]; linarith
    have h2 : |U| ≤ 1 + U ^ 2 := by nlinarith [abs_nonneg U, sq_nonneg (|U| - 1), sq_abs U]
    have h3 : (1 : ℝ) ≤ 1 + U ^ 2 := by linarith [sq_nonneg U]
    calc
      |a * U ^ 2 + b * U + c| ≤ |a * U ^ 2 + b * U| + |c| := abs_add_le _ _
      _ ≤ |a * U ^ 2| + |b * U| + |c| := by linarith [abs_add_le (a * U ^ 2) (b * U)]
      _ = |a| * |U ^ 2| + |b| * |U| + |c| * 1 := by simp only [abs_mul, mul_one]
      _ ≤ |a| * (1 + U ^ 2) + |b| * (1 + U ^ 2) + |c| * (1 + U ^ 2) := by gcongr
      _ = C * (1 + U ^ 2) := by simp only [C]; ring
  have hfrac : |(a * U ^ 2 + b * U + c) / (1 + U ^ 2)| ≤ C := by
    rw [abs_div, abs_of_pos (one_add_sq_pos U), div_le_iff₀ (one_add_sq_pos U)]; exact hnum
  exact mul_le_mul_of_nonneg_right hfrac (inv_nonneg.mpr (one_add_sq_pos _).le)

private lemma integral_log_ratio_deriv_eq_zero {p q V : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) :
    (∫ U : ℝ, 2 * U / (1 + U ^ 2) +
      (2 * p / q) * ((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2)) = 0 := by
  let W : ℝ → ℝ := fun U ↦ (V - p * U) / q
  let g : ℝ → ℝ := fun U ↦ (1 + U ^ 2) / (1 + W U ^ 2)
  have hderiv : ∀ U : ℝ, HasDerivAt (fun x ↦ Real.log (g x))
      (2 * U / (1 + U ^ 2) + (2 * p / q) * W U / (1 + W U ^ 2)) U := by
    intro U
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * U) U := by
      simpa using (hasDerivAt_pow 2 U).const_add (1 : ℝ)
    have hW : HasDerivAt W (-p / q) U := by
      simpa [W, div_eq_mul_inv] using
        (((hasDerivAt_id U).const_mul p).const_sub V).div_const q
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + W x ^ 2) (2 * W U * (-p / q)) U := by
      simpa using ((hW.pow 2).const_add (1 : ℝ))
    refine ((hnum.div hden (one_add_sq_ne_zero (W U))).log
      (div_pos (one_add_sq_pos U) (one_add_sq_pos (W U))).ne').congr_deriv ?_
    dsimp only [g, Pi.div_apply]
    field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero (W U), hq0.ne']; ring
  have hinv_sq_top : Tendsto (fun U : ℝ ↦ (U ^ 2)⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop (tendsto_pow_atTop (n := 2) (by decide))
  have hinv_sq_bot : Tendsto (fun U : ℝ ↦ (U ^ 2)⁻¹) atBot (𝓝 0) := by
    refine (hinv_sq_top.comp tendsto_neg_atBot_atTop).congr fun U ↦ ?_; simp
  have hden0 : 0 + ((V * 0 - p) / q) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr hp0.ne') hq0.ne')
  have hval : (0 + 1) / (0 + ((V * 0 - p) / q) ^ 2) = q ^ 2 / p ^ 2 := by
    field_simp [hp0.ne', hq0.ne']; ring
  have hg_lim_top : Tendsto g atTop (𝓝 (q ^ 2 / p ^ 2)) := by
    have hq_lim := (hinv_sq_top.add (tendsto_const_nhds (x := (1 : ℝ)))).div
      (hinv_sq_top.add ((((tendsto_inv_atTop_zero.const_mul V).sub
        (tendsto_const_nhds (x := p))).div_const q).pow 2)) hden0
    rw [hval] at hq_lim
    refine hq_lim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun U hU ↦ ?_)
    dsimp only [g, W, Pi.div_apply]
    field_simp [hU.ne', one_add_sq_ne_zero (W U), hq0.ne']
  have hg_lim_bot : Tendsto g atBot (𝓝 (q ^ 2 / p ^ 2)) := by
    have hq_lim := (hinv_sq_bot.add (tendsto_const_nhds (x := (1 : ℝ)))).div
      (hinv_sq_bot.add ((((tendsto_inv_atBot_zero.const_mul V).sub
        (tendsto_const_nhds (x := p))).div_const q).pow 2)) hden0
    rw [hval] at hq_lim
    refine hq_lim.congr' (eventually_lt_atBot (0 : ℝ) |>.mono fun U hU ↦ ?_)
    dsimp only [g, W, Pi.div_apply]
    field_simp [hU.ne, one_add_sq_ne_zero (W U), hq0.ne']
  have hqp0 : q ^ 2 / p ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hq0.ne') (pow_ne_zero 2 hp0.ne')
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_log_ratio_deriv hp0 hq0)
    ((Real.continuousAt_log hqp0).tendsto.comp hg_lim_bot)
    ((Real.continuousAt_log hqp0).tendsto.comp hg_lim_top), sub_self]

private lemma partial_frac_sq_denom_one {p q V U : ℝ} (hq0 : q ≠ 0)
    (hD0 : (V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2) ≠ 0) :
    ((1 + U ^ 2) * (1 + ((V - p * U) / q) ^ 2))⁻¹ =
      ((2 * V * p * q ^ 2 / ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2)) * U +
          -q ^ 2 * (-V ^ 2 + p ^ 2 - q ^ 2) /
            ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2))) / (1 + U ^ 2)) +
        ((2 * V * p ^ 2 * q / ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2)) *
            ((V - p * U) / q) +
          p ^ 2 * (V ^ 2 + p ^ 2 - q ^ 2) /
            ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2))) /
          (1 + ((V - p * U) / q) ^ 2)) := by
  have hD1 : V ^ 2 + (p - q) ^ 2 ≠ 0 := left_ne_zero_of_mul hD0
  have hD2 : V ^ 2 + (p + q) ^ 2 ≠ 0 := right_ne_zero_of_mul hD0
  field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero _, hq0, hD1, hD2]; ring

private lemma partial_frac_quad_over_prod {p q V A B C U : ℝ} (hq0 : q ≠ 0)
    (hD0 : (V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2) ≠ 0) :
    (A * U ^ 2 + B * U + C) / ((1 + U ^ 2) * (1 + ((V - p * U) / q) ^ 2)) =
      (q ^ 2 * (-A * V ^ 2 + A * p ^ 2 - A * q ^ 2 - 2 * B * V * p +
          C * V ^ 2 - C * p ^ 2 + C * q ^ 2) /
          ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2))) * (1 + U ^ 2)⁻¹ +
        ((A * V ^ 4 + A * V ^ 2 * p ^ 2 + 2 * A * V ^ 2 * q ^ 2 - A * p ^ 2 * q ^ 2 +
            A * q ^ 4 + B * V ^ 3 * p + B * V * p ^ 3 + B * V * p * q ^ 2 +
            C * V ^ 2 * p ^ 2 + C * p ^ 4 - C * p ^ 2 * q ^ 2) /
          ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2))) *
          (1 + ((V - p * U) / q) ^ 2)⁻¹ +
        (-q ^ 2 * (2 * A * V * p - B * V ^ 2 + B * p ^ 2 - B * q ^ 2 - 2 * C * V * p) /
          (2 * ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2)))) *
          (2 * U / (1 + U ^ 2) +
            (2 * p / q) * ((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2)) := by
  have hD1 : V ^ 2 + (p - q) ^ 2 ≠ 0 := left_ne_zero_of_mul hD0
  have hD2 : V ^ 2 + (p + q) ^ 2 ≠ 0 := right_ne_zero_of_mul hD0
  field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero _, hq0, hD1, hD2]; ring

private lemma integral_scalingProfile_conv_general {p V : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hne : V ≠ 0 ∨ p ≠ 1 / 2) :
    (∫ U : ℝ, scalingProfile U * scalingProfile ((V - p * U) / (1 - p))) = (1 - p) *
      (scalingProfile V + p * (1 - p) * (scalingProfile V + V * deriv scalingProfile V)) := by
  let q : ℝ := 1 - p
  have hq : 0 < q := sub_pos.mpr hp1
  let D : ℝ := (V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2)
  have hD1_ne : V ^ 2 + (p - q) ^ 2 ≠ 0 := by
    rcases hne with hV | hp
    · positivity
    · have hne2 : p - q ≠ 0 := fun h ↦ hp (by simp only [q] at h; linarith)
      positivity
  have hD2_eq : V ^ 2 + (p + q) ^ 2 = 1 + V ^ 2 := by
    have hpq : p + q = 1 := by simp [q]
    rw [hpq]; ring
  have hD0 : D ≠ 0 := mul_ne_zero hD1_ne (by rw [hD2_eq]; exact one_add_sq_ne_zero V)
  let W : ℝ → ℝ := fun U ↦ (V - p * U) / q
  let c₁ : ℝ := 2 * V * p * q ^ 2 / D
  let d₁ : ℝ := -q ^ 2 * (-V ^ 2 + p ^ 2 - q ^ 2) / D
  let c₂ : ℝ := 2 * V * p ^ 2 * q / D
  let d₂ : ℝ := p ^ 2 * (V ^ 2 + p ^ 2 - q ^ 2) / D
  let A : ℝ := -2 * c₁ * c₂ * p / q
  let B : ℝ := 2 * (c₁ * c₂ * V / q + c₁ * d₂ - d₁ * c₂ * p / q)
  let C : ℝ := 2 * d₁ * (c₂ * V / q + d₂)
  let α₁ : ℝ := q ^ 2 * (-A * V ^ 2 + A * p ^ 2 - A * q ^ 2 - 2 * B * V * p +
    C * V ^ 2 - C * p ^ 2 + C * q ^ 2) / D
  let α₂ : ℝ := (A * V ^ 4 + A * V ^ 2 * p ^ 2 + 2 * A * V ^ 2 * q ^ 2 - A * p ^ 2 * q ^ 2 +
    A * q ^ 4 + B * V ^ 3 * p + B * V * p ^ 3 + B * V * p * q ^ 2 +
    C * V ^ 2 * p ^ 2 + C * p ^ 4 - C * p ^ 2 * q ^ 2) / D
  let β : ℝ := -q ^ 2 * (2 * A * V * p - B * V ^ 2 + B * p ^ 2 - B * q ^ 2 - 2 * C * V * p) /
    (2 * D)
  let t₁ : ℝ → ℝ := fun U ↦ c₁ ^ 2 * (1 + U ^ 2)⁻¹
  let t₂ : ℝ → ℝ := fun U ↦ (2 * c₁ * d₁) * (U / (1 + U ^ 2) ^ 2)
  let t₃ : ℝ → ℝ := fun U ↦ (d₁ ^ 2 - c₁ ^ 2) * ((1 + U ^ 2) ^ 2)⁻¹
  let t₄ : ℝ → ℝ := fun U ↦ c₂ ^ 2 * (1 + W U ^ 2)⁻¹
  let t₅ : ℝ → ℝ := fun U ↦ (2 * c₂ * d₂) * (W U / (1 + W U ^ 2) ^ 2)
  let t₆ : ℝ → ℝ := fun U ↦ (d₂ ^ 2 - c₂ ^ 2) * ((1 + W U ^ 2) ^ 2)⁻¹
  let t₇ : ℝ → ℝ := fun U ↦ α₁ * (1 + U ^ 2)⁻¹
  let t₈ : ℝ → ℝ := fun U ↦ α₂ * (1 + W U ^ 2)⁻¹
  let t₉ : ℝ → ℝ := fun U ↦ β * (2 * U / (1 + U ^ 2) + (2 * p / q) * W U / (1 + W U ^ 2))
  have ht1 : Integrable t₁ := integrable_inv_one_add_sq.const_mul _
  have ht2 : Integrable t₂ := integrable_div_one_add_sq_sq.const_mul _
  have ht3 : Integrable t₃ := integrable_inv_one_add_sq_sq.const_mul _
  have ht4 : Integrable t₄ :=
    (integrable_comp_inv_affine integrable_inv_one_add_sq hp0 hq).const_mul _
  have ht5 : Integrable t₅ :=
    (integrable_comp_inv_affine integrable_div_one_add_sq_sq hp0 hq).const_mul _
  have ht6 : Integrable t₆ :=
    (integrable_comp_inv_affine integrable_inv_one_add_sq_sq hp0 hq).const_mul _
  have ht7 : Integrable t₇ := integrable_inv_one_add_sq.const_mul _
  have ht8 : Integrable t₈ :=
    (integrable_comp_inv_affine integrable_inv_one_add_sq hp0 hq).const_mul _
  have ht9 : Integrable t₉ := (integrable_log_ratio_deriv hp0 hq).const_mul _
  have hsplit : ∀ U : ℝ, scalingProfile U * scalingProfile (W U) = (4 / Real.pi ^ 2) *
      (t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U + t₈ U + t₉ U) := by
    intro U
    have h1 := partial_frac_sq_denom_one (p := p) (q := q) (V := V) (U := U) hq.ne' hD0
    have h3 := partial_frac_quad_over_prod (p := p) (q := q) (V := V)
      (A := A) (B := B) (C := C) (U := U) hq.ne' hD0
    have hcross : 2 * ((c₁ * U + d₁) / (1 + U ^ 2)) * ((c₂ * W U + d₂) / (1 + W U ^ 2)) =
        (A * U ^ 2 + B * U + C) / ((1 + U ^ 2) * (1 + W U ^ 2)) := by
      simp only [W, A, B, C]; field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero (W U), hq.ne']
      ring
    have hsq1 : ((c₁ * U + d₁) / (1 + U ^ 2)) ^ 2 = t₁ U + t₂ U + t₃ U := by
      simp only [t₁, t₂, t₃]; field_simp [one_add_sq_ne_zero U]; ring
    have hsq2 : ((c₂ * W U + d₂) / (1 + W U ^ 2)) ^ 2 = t₄ U + t₅ U + t₆ U := by
      simp only [t₄, t₅, t₆]; field_simp [one_add_sq_ne_zero (W U)]; ring
    have hprod_inv : ((1 + U ^ 2) ^ 2 * (1 + W U ^ 2) ^ 2)⁻¹ =
        ((c₁ * U + d₁) / (1 + U ^ 2) + (c₂ * W U + d₂) / (1 + W U ^ 2)) ^ 2 := by
      have hp_eq : ((1 + U ^ 2) ^ 2 * (1 + W U ^ 2) ^ 2)⁻¹ =
          ((1 + U ^ 2) * (1 + W U ^ 2))⁻¹ ^ 2 := by
        field_simp [one_add_sq_ne_zero U, one_add_sq_ne_zero (W U)]
      exact hp_eq.trans (congrArg (· ^ 2) h1)
    have hquad_eq : (A * U ^ 2 + B * U + C) / ((1 + U ^ 2) * (1 + W U ^ 2)) =
        t₇ U + t₈ U + t₉ U := by simpa only [t₇, t₈, t₉, W, α₁, α₂, β] using h3
    calc
      scalingProfile U * scalingProfile (W U) =
          (4 / Real.pi ^ 2) * ((1 + U ^ 2) ^ 2 * (1 + W U ^ 2) ^ 2)⁻¹ := by
        simp only [scalingProfile_apply]; field_simp [Real.pi_pos.ne']; ring
      _ = (4 / Real.pi ^ 2) *
            (((c₁ * U + d₁) / (1 + U ^ 2) + (c₂ * W U + d₂) / (1 + W U ^ 2)) ^ 2) := by
        rw [hprod_inv]
      _ = (4 / Real.pi ^ 2) *
            (((c₁ * U + d₁) / (1 + U ^ 2)) ^ 2 + ((c₂ * W U + d₂) / (1 + W U ^ 2)) ^ 2 +
              2 * ((c₁ * U + d₁) / (1 + U ^ 2)) * ((c₂ * W U + d₂) / (1 + W U ^ 2))) := by ring
      _ = (4 / Real.pi ^ 2) * (t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U + t₈ U + t₉ U) := by
        rw [hsq1, hsq2, hcross, hquad_eq]; ring
  have hfun_eq : (fun U : ℝ ↦ scalingProfile U * scalingProfile (W U)) = fun U : ℝ ↦
      (4 / Real.pi ^ 2) * (t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U + t₈ U + t₉ U) :=
    funext hsplit
  change (∫ U : ℝ, scalingProfile U * scalingProfile (W U)) = _
  rw [hfun_eq, integral_const_mul]
  have hsum : (∫ U : ℝ, t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U + t₈ U + t₉ U) =
      (∫ U : ℝ, t₁ U) + (∫ U : ℝ, t₂ U) + (∫ U : ℝ, t₃ U) + (∫ U : ℝ, t₄ U) +
        (∫ U : ℝ, t₅ U) + (∫ U : ℝ, t₆ U) + (∫ U : ℝ, t₇ U) + (∫ U : ℝ, t₈ U) +
        (∫ U : ℝ, t₉ U) := by
    have h12 : Integrable (fun U ↦ t₁ U + t₂ U) := ht1.add ht2
    have h123 : Integrable (fun U ↦ t₁ U + t₂ U + t₃ U) := h12.add ht3
    have h1234 : Integrable (fun U ↦ t₁ U + t₂ U + t₃ U + t₄ U) := h123.add ht4
    have h12345 : Integrable (fun U ↦ t₁ U + t₂ U + t₃ U + t₄ U + t₅ U) := h1234.add ht5
    have h123456 : Integrable (fun U ↦ t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U) := h12345.add ht6
    have h1234567 : Integrable (fun U ↦ t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U) :=
      h123456.add ht7
    have h12345678 :
        Integrable (fun U ↦ t₁ U + t₂ U + t₃ U + t₄ U + t₅ U + t₆ U + t₇ U + t₈ U) :=
      h1234567.add ht8
    rw [integral_add h12345678 ht9, integral_add h1234567 ht8, integral_add h123456 ht7,
      integral_add h12345 ht6, integral_add h1234 ht5, integral_add h123 ht4,
      integral_add h12 ht3, integral_add ht1 ht2]
  have hi1 : (∫ U : ℝ, t₁ U) = c₁ ^ 2 * Real.pi := by
    simp only [t₁, integral_const_mul, integral_univ_inv_one_add_sq]
  have hi2 : (∫ U : ℝ, t₂ U) = 0 := by
    simp only [t₂, integral_const_mul, integral_div_one_add_sq_sq, mul_zero]
  have hi3 : (∫ U : ℝ, t₃ U) = (d₁ ^ 2 - c₁ ^ 2) * (Real.pi / 2) := by
    simp only [t₃, integral_const_mul, integral_inv_one_add_sq_sq]
  have hi4 : (∫ U : ℝ, t₄ U) = c₂ ^ 2 * ((q / p) * Real.pi) := by
    change (∫ U : ℝ, c₂ ^ 2 * (1 + ((V - p * U) / q) ^ 2)⁻¹) = _
    rw [integral_const_mul, integral_comp_inv_affine (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) hp0 hq,
      integral_univ_inv_one_add_sq]
  have hi5 : (∫ U : ℝ, t₅ U) = 0 := by
    change (∫ U : ℝ, (2 * c₂ * d₂) * (((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2) ^ 2)) = _
    rw [integral_const_mul, integral_comp_inv_affine (fun w : ℝ ↦ w / (1 + w ^ 2) ^ 2) hp0 hq,
      integral_div_one_add_sq_sq, mul_zero, mul_zero]
  have hi6 : (∫ U : ℝ, t₆ U) = (d₂ ^ 2 - c₂ ^ 2) * ((q / p) * (Real.pi / 2)) := by
    change (∫ U : ℝ, (d₂ ^ 2 - c₂ ^ 2) * ((1 + ((V - p * U) / q) ^ 2) ^ 2)⁻¹) = _
    rw [integral_const_mul, integral_comp_inv_affine (fun w : ℝ ↦ ((1 + w ^ 2) ^ 2)⁻¹) hp0 hq,
      integral_inv_one_add_sq_sq]
  have hi7 : (∫ U : ℝ, t₇ U) = α₁ * Real.pi := by
    simp only [t₇, integral_const_mul, integral_univ_inv_one_add_sq]
  have hi8 : (∫ U : ℝ, t₈ U) = α₂ * ((q / p) * Real.pi) := by
    change (∫ U : ℝ, α₂ * (1 + ((V - p * U) / q) ^ 2)⁻¹) = _
    rw [integral_const_mul, integral_comp_inv_affine (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) hp0 hq,
      integral_univ_inv_one_add_sq]
  have hi9 : (∫ U : ℝ, t₉ U) = 0 := by
    change (∫ U : ℝ, β * (2 * U / (1 + U ^ 2) +
      (2 * p / q) * ((V - p * U) / q) / (1 + ((V - p * U) / q) ^ 2))) = _
    rw [integral_const_mul, integral_log_ratio_deriv_eq_zero hp0 hq, mul_zero]
  rw [hsum, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9]
  have hc1d1 : c₁ ^ 2 + d₁ ^ 2 = q ^ 4 / D := by
    simp only [c₁, d₁]; field_simp [hD0]; simp only [D]; ring
  have hc2d2 : c₂ ^ 2 + d₂ ^ 2 = p ^ 4 / D := by
    simp only [c₂, d₂]; field_simp [hD0]; simp only [D]; ring
  have hD2_ne : V ^ 2 + (p + q) ^ 2 ≠ 0 := by rw [hD2_eq]; exact one_add_sq_ne_zero V
  have hα_comb : α₁ + (q / p) * α₂ = q * (A * (V ^ 2 + p * q + q ^ 2) +
      B * V * p + C * p * (p + q)) / (p * (V ^ 2 + (p + q) ^ 2)) := by
    simp only [α₁, α₂]; field_simp [hp0.ne', hD0, hD2_ne]; simp only [D]; ring
  have hABC_comb : A * (V ^ 2 + p * q + q ^ 2) + B * V * p + C * p * (p + q) =
      -2 * p ^ 3 * q ^ 2 * (p + q) * (-3 * V ^ 2 + (p + q) ^ 2) /
        ((V ^ 2 + (p - q) ^ 2) * (V ^ 2 + (p + q) ^ 2) ^ 2) := by
    simp only [A, B, C, c₁, d₁, c₂, d₂]; field_simp [hq.ne', hD0, hD1_ne, hD2_ne]
    simp only [D]; ring
  have hcomb : (c₁ ^ 2 * Real.pi + 0 + (d₁ ^ 2 - c₁ ^ 2) * (Real.pi / 2) +
      c₂ ^ 2 * (q / p * Real.pi) + 0 + (d₂ ^ 2 - c₂ ^ 2) * (q / p * (Real.pi / 2)) +
      α₁ * Real.pi + α₂ * (q / p * Real.pi) + 0) = Real.pi *
        ((c₁ ^ 2 + d₁ ^ 2) / 2 + (q / p) * (c₂ ^ 2 + d₂ ^ 2) / 2 + (α₁ + (q / p) * α₂)) := by
    ring
  rw [hcomb, hc1d1, hc2d2, hα_comb, hABC_comb, deriv_scalingProfile]
  have hpq : p + q = 1 := by simp [q]
  have hD_eq : D = (V ^ 2 + (p - q) ^ 2) * (1 + V ^ 2) := by simp only [D, hpq]; ring
  simp only [scalingProfile_apply]
  rw [hD_eq, hD2_eq, hpq]
  field_simp [Real.pi_pos.ne', hp0.ne', hq.ne', one_add_sq_ne_zero V, hD1_ne]
  simp only [q]; ring

/-- Action of the partial averaging collision operator on the scaling profile `𝓕`:
`𝒬_p[𝓕](V) = p (1 - p) (𝓕(V) + V 𝓕'(V))` for `0 < p < 1`. -/
theorem partialCollisionOp_scalingProfile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (V : ℝ) :
    partialCollisionOp p scalingProfile V =
      p * (1 - p) * (scalingProfile V + V * deriv scalingProfile V) := by
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hconv : (∫ U : ℝ, scalingProfile U * scalingProfile ((V - p * U) / (1 - p))) =
      (1 - p) * (scalingProfile V + p * (1 - p) *
        (scalingProfile V + V * deriv scalingProfile V)) := by
    by_cases h0 : V = 0 ∧ p = 1 / 2
    · rcases h0 with ⟨rfl, rfl⟩
      rw [integral_scalingProfile_conv_half_zero, deriv_scalingProfile]
      simp only [scalingProfile_apply]; field_simp [Real.pi_pos.ne']; ring
    · exact integral_scalingProfile_conv_general hp0 hp1 (not_and_or.mp h0)
  rw [partialCollisionOp_def, partialCollisionGain_def, hconv]
  field_simp [hq]; ring

/-! ### Exact Self-Similar Solutions to the Nonlinear Kinetic Rate Equations -/

/-- Time derivative of the partial-averaging self-similar density
`F(v, t) = e^{p(1-p)t} 𝓕(v e^{p(1-p)t})`. -/
theorem hasDerivAt_selfSimilarDensityPartial_t (p v t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ selfSimilarDensityPartial p v s)
      (p * (1 - p) * Real.exp (p * (1 - p) * t) *
        (scalingProfile (v * Real.exp (p * (1 - p) * t)) +
          (v * Real.exp (p * (1 - p) * t)) *
            deriv scalingProfile (v * Real.exp (p * (1 - p) * t)))) t := by
  let c : ℝ := p * (1 - p)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have harg : HasDerivAt (fun s : ℝ ↦ v * Real.exp (c * s)) (v * (Real.exp (c * t) * c)) t :=
    hexp.const_mul v
  have hprof : HasDerivAt (fun s : ℝ ↦ scalingProfile (v * Real.exp (c * s)))
      (deriv scalingProfile (v * Real.exp (c * t)) * (v * (Real.exp (c * t) * c))) t := by
    rw [deriv_scalingProfile]
    exact HasDerivAt.comp (h := fun s : ℝ ↦ v * Real.exp (c * s)) (h₂ := scalingProfile) t
      (hasDerivAt_scalingProfile (v * Real.exp (c * t))) harg
  have hprod := hexp.mul hprof
  convert hprod using 1
  · ext s; simp only [selfSimilarDensityPartial_apply, Pi.mul_apply, c]
  · simp only [c]; ring

/-- The self-similar density `F(v, t) = e^{p(1-p)t} 𝓕(v e^{p(1-p)t})` satisfies the partial
averaging nonlinear kinetic rate equation `\eqref{Fvt-eq-p}` for all `0 < p < 1`. -/
theorem selfSimilarDensityPartial_solves_rateEq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v t : ℝ) :
    deriv (fun s : ℝ ↦ selfSimilarDensityPartial p v s) t =
      partialCollisionOp p (fun u : ℝ ↦ selfSimilarDensityPartial p u t) v := by
  let s : ℝ := Real.exp (-(p * (1 - p) * t))
  have hs : 0 < s := Real.exp_pos _
  have hsinv : s⁻¹ = Real.exp (p * (1 - p) * t) := by
    simp only [s, Real.exp_neg, inv_inv]
  have hslice : (fun u : ℝ ↦ selfSimilarDensityPartial p u t) =
      fun u : ℝ ↦ s⁻¹ * scalingProfile (u / s) := by
    ext u; simp only [selfSimilarDensityPartial_apply, hsinv, div_eq_mul_inv]
  rw [(hasDerivAt_selfSimilarDensityPartial_t p v t).deriv, hslice,
    partialCollisionOp_dilate p hs scalingProfile v]
  simp only [hsinv, div_eq_mul_inv]
  rw [partialCollisionOp_scalingProfile hp0 hp1 (v * Real.exp (p * (1 - p) * t))]
  ring

/-- The self-similar density `F(v, t) = e^{t/4} 𝓕(v e^{t/4})` satisfies the pure averaging
nonlinear kinetic rate equation `\eqref{Fvt-eq}` (`\eqref{Fvt-scaling}`). -/
theorem selfSimilarDensity_solves_rateEq (v t : ℝ) :
    deriv (fun s : ℝ ↦ selfSimilarDensity v s) t =
      collisionOp (fun u : ℝ ↦ selfSimilarDensity u t) v := by
  have hfun : (fun s : ℝ ↦ selfSimilarDensity v s) =
      fun s : ℝ ↦ selfSimilarDensityPartial (1 / 2) v s := rfl
  have hslice : (fun u : ℝ ↦ selfSimilarDensity u t) =
      fun u : ℝ ↦ selfSimilarDensityPartial (1 / 2) u t := rfl
  rw [hfun, hslice, selfSimilarDensityPartial_solves_rateEq (by norm_num) (by norm_num) v t,
    partialCollisionOp_half]

end Papers.arxiv_2109_06984
