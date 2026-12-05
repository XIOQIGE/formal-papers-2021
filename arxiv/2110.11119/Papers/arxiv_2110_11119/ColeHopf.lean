module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2110_11119.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The Cole–Hopf Transforms Between `L²([0, 1])` and `𝒫₁`

This module formalizes the nonlinear Cole–Hopf transforms intertwining velocity profiles in
`L²(0, 1)` with strictly positive first-order Sobolev densities in `𝒫₊ ⊂ H¹(0, 1)` and unit-mean
positive densities in `𝒫₁ ⊂ H¹(0, 1)`, proved under standard Lean axioms:

1. **The Hopf transform `H : L²(0, 1) → 𝒫₁`**: the unnormalized exponential primitive profile
   `hopfExpProfile u x = exp(-(1/2) ∫₀ˣ u(s) ds)`, its strictly positive normalization constant
   `hopfNormConst u = ∫₀¹ hopfExpProfile u x dx`, and the genuine Sobolev class
   `hopfTransform u : H1UnitInterval` (`hopfToUnitMean u : UnitMeanPosH1`) together with its
   pointwise representative `evalH1_hopfTransform`, almost-everywhere value and weak-gradient
   formulas, strict positivity, unit spatial mean, and evaluation at `0`.
2. **The Cole transform `C : 𝒫₊ → L²(0, 1)`**: the logarithmic-derivative ratio
   `coleRaw v x = -2 ∂ₓv(x) / v(x)`, square-integrability `memLp_coleRaw_of_forall_evalH1_ne_zero`
   whenever `evalH1 v` is nonvanishing on `[0, 1]`, the `L²(0, 1)` operator `coleTransform`
   (`coleFromUnitMean`), and vanishing on constant functions.
3. **Mutual inverse identities and bijection**: `coleTransform (hopfTransform u) = u` on all of
   `L²(0, 1)`, `hopfTransform (coleTransform v) = (spatialMean v)⁻¹ • v` on `posH1Set`,
   `hopfTransform (coleTransform v) = v` on `unitMeanPosH1Set`, and the resulting equivalence
   `hopfEquiv : L2UnitInterval ≃ UnitMeanPosH1`.
4. **Fréchet differentiability and homeomorphism**: global Fréchet differentiability
   `differentiable_hopfTransform` of `hopfTransform : L2UnitInterval → H1UnitInterval` via the
   closed-graph value-gradient embedding into `L²(0, 1) × L²(0, 1)`, Fréchet differentiability
   `differentiableAt_coleTransform` and `differentiableOn_coleTransform` of `coleTransform` on the
   open positive cone `posH1Set`, continuity of both transforms, and the topological homeomorphism
   `hopfHomeomorph : L2UnitInterval ≃ₜ UnitMeanPosH1`.
5. **Scaling invariance and uniqueness up to spatial constants**: invariance
   `coleTransform (δ • v) = coleTransform v` for every nonzero scalar `δ ≠ 0` and `v ∈ posH1Set`,
   and the converse proportionality `spatialMean v₁ • v₂ = spatialMean v₂ • v₁` (hence spatial
   constancy of `v₁ / v₂`) whenever `coleTransform v₁ = coleTransform v₂` on `posH1Set`.
6. **Classical smoothness preservation**: the classical Cole operator
   `classicalCole f x = -2 f'(x) / f(x)` mapping strictly positive `C^{s+1}([0, 1])` (resp.
   `C^∞([0, 1])`) functions into `C^s([0, 1])` (resp. `C^∞([0, 1])`), and the canonical `C¹` to
   `H¹(0, 1)` lift `h1OfContDiffOn_one` intertwining `coleTransform` with `classicalCole`.

## Main declarations

* `Papers.arxiv_2110_11119.hopfExpProfile`, `Papers.arxiv_2110_11119.hopfNormConst`,
  `Papers.arxiv_2110_11119.hopfTransform`, `Papers.arxiv_2110_11119.hopfToUnitMean`
* `Papers.arxiv_2110_11119.evalH1_hopfTransform`,
  `Papers.arxiv_2110_11119.value_hopfTransform_ae_eq`,
  `Papers.arxiv_2110_11119.gradient_hopfTransform_ae_eq`,
  `Papers.arxiv_2110_11119.hopfTransform_mem_unitMeanPosH1Set`
* `Papers.arxiv_2110_11119.coleRaw`, `Papers.arxiv_2110_11119.coleTransform`,
  `Papers.arxiv_2110_11119.coleFromUnitMean`,
  `Papers.arxiv_2110_11119.memLp_coleRaw_of_forall_evalH1_ne_zero`
* `Papers.arxiv_2110_11119.coleTransform_hopfTransform`,
  `Papers.arxiv_2110_11119.hopfTransform_coleTransform_of_mem_posH1Set`,
  `Papers.arxiv_2110_11119.hopfTransform_coleTransform`,
  `Papers.arxiv_2110_11119.hopfEquiv`, `Papers.arxiv_2110_11119.bijective_hopfToUnitMean`
* `Papers.arxiv_2110_11119.differentiable_hopfTransform`,
  `Papers.arxiv_2110_11119.differentiableAt_coleTransform`,
  `Papers.arxiv_2110_11119.differentiableOn_coleTransform`,
  `Papers.arxiv_2110_11119.hopfHomeomorph`
* `Papers.arxiv_2110_11119.coleTransform_smul`,
  `Papers.arxiv_2110_11119.smul_eq_smul_of_coleTransform_eq`,
  `Papers.arxiv_2110_11119.evalH1_div_eq_spatialMean_div_of_coleTransform_eq`
* `Papers.arxiv_2110_11119.classicalCole`, `Papers.arxiv_2110_11119.contDiffOn_classicalCole`,
  `Papers.arxiv_2110_11119.contDiffOn_infty_classicalCole`,
  `Papers.arxiv_2110_11119.h1OfContDiffOn_one`,
  `Papers.arxiv_2110_11119.coleTransform_h1OfContDiffOn_one`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 2 `\label{sCH}`, Eq. (4) `\label{CH}`: definitions of `hopfTransform` (`H`) and
  `coleTransform` (`C`), target spaces `unitMeanPosH1Set` (`\mathcal{P}_1`) and `posH1Set`
  (`\mathcal{P}_+`), mutual inverse relations `C(H(u)) = u` and `H(C(v)) = v`, bijection
  `hopfEquiv`, Fréchet differentiability of both transforms, and `hopfHomeomorph`.
* Section 2, Eq. (5) `\label{inv}`: scaling invariance `C(\delta v) = C(v)` and proportionality
  `g(v_1) v_2 = g(v_2) v_1` when `C(v_1) = C(v_2)` on `\mathcal{P}_+`.
* Section 5.1 `\label{ssregB}` and Section 5.2, Eq. (48) `\label{steadyB}`: classical `C^{s+1}` to
  `C^s` and `C^\infty` regularity preservation under `C`, and classical representation of `C` on
  `C^1([0, 1])` positive profiles.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

open scoped Papers.arxiv_2110_11119

/-! ### 1. The Hopf Transform `H : L²([0, 1]) → 𝒫₁` -/

section HopfTransform

/-- Unnormalized exponential profile $\exp\bigl(-\frac{1}{2}\int_0^x u(s)\,ds\bigr)$ associated
with a velocity profile `u : L2UnitInterval`. -/
def hopfExpProfile (u : L2UnitInterval) (x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, u s)

/-- Unfolding identity for `hopfExpProfile`. -/
theorem hopfExpProfile_def (u : L2UnitInterval) :
    hopfExpProfile u = fun x ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, u s) := rfl

@[simp, grind =]
theorem hopfExpProfile_apply (u : L2UnitInterval) (x : ℝ) :
    hopfExpProfile u x = Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x, u s) := rfl

/-- At `x = 0`, `hopfExpProfile u 0 = 1` for every `u : L2UnitInterval`. -/
theorem hopfExpProfile_zero_right (u : L2UnitInterval) : hopfExpProfile u 0 = 1 := by
  simp

/-- Strict positivity `0 < hopfExpProfile u x` at every `x : ℝ`. -/
theorem hopfExpProfile_pos (u : L2UnitInterval) (x : ℝ) : 0 < hopfExpProfile u x :=
  Real.exp_pos _

/-- Nonvanishing `hopfExpProfile u x ≠ 0` at every `x : ℝ`. -/
theorem hopfExpProfile_ne_zero (u : L2UnitInterval) (x : ℝ) : hopfExpProfile u x ≠ 0 :=
  (hopfExpProfile_pos u x).ne'

private lemma integrableOn_l2UnitInterval (u : L2UnitInterval) :
    IntegrableOn (u : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
  (Lp.memLp u).integrable one_le_two

private lemma intervalIntegrable_l2UnitInterval (u : L2UnitInterval) :
    IntervalIntegrable (u : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_l2UnitInterval u)

/-- Absolute continuity of `hopfExpProfile u` on the closed unit interval `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_hopfExpProfile (u : L2UnitInterval) :
    AbsolutelyContinuousOnInterval (hopfExpProfile u) 0 1 := by
  have hprim : AbsolutelyContinuousOnInterval (fun x ↦ ∫ s in (0 : ℝ)..x, u s) 0 1 :=
    (intervalIntegrable_l2UnitInterval u).absolutelyContinuousOnInterval_intervalIntegral'
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
  have hφ : ContDiff ℝ 1 (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact hprim.comp_of_contDiffAt fun _ _ ↦ hφ.contDiffAt

/-- Continuity of `hopfExpProfile u` on `[0, 1]`. -/
theorem continuousOn_hopfExpProfile (u : L2UnitInterval) :
    ContinuousOn (hopfExpProfile u) (Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using
    (absolutelyContinuousOnInterval_hopfExpProfile u).continuousOn

/-- Global continuity on `ℝ` of `hopfExpProfile u` extended constantly outside `[0, 1]` via
`Set.projIcc 0 1`. -/
theorem continuous_hopfExpProfile_projIcc (u : L2UnitInterval) :
    Continuous (fun x ↦ hopfExpProfile u (Set.projIcc (0 : ℝ) 1 zero_le_one x)) :=
  (continuousOn_hopfExpProfile u).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦
      (Set.projIcc (0 : ℝ) 1 zero_le_one x).property

/-- Almost everywhere on `(0, 1)`, `hopfExpProfile u` has classical derivative
`-(1 / 2) * u x * hopfExpProfile u x`. -/
theorem ae_hasDerivAt_hopfExpProfile (u : L2UnitInterval) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (hopfExpProfile u) (-(1 / 2 : ℝ) * u x * hopfExpProfile u x) x := by
  filter_upwards [(intervalIntegrable_l2UnitInterval u).ae_hasDerivAt_integral] with x hx hxI
  have hxU : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hxI
  have h0U : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  have hd : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (u x) x := hx hxU 0 h0U
  have hd_lin : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, u s)
      (-(1 / 2 : ℝ) * u x) x := hd.const_mul (-(1 / 2 : ℝ))
  have hd_exp := hd_lin.exp
  rw [← hopfExpProfile_def u] at hd_exp
  refine hd_exp.congr_deriv ?_
  rw [hopfExpProfile_apply]
  ring

/-- Weak line derivative of `hopfExpProfile u` on `(0, 1)`: its weak derivative in direction `1`
is `x ↦ -(1 / 2) * u x * hopfExpProfile u x`. -/
theorem hasWeakLineDerivOn_hopfExpProfile (u : L2UnitInterval) :
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval (hopfExpProfile u)
      (fun x ↦ -(1 / 2 : ℝ) * u x * hopfExpProfile u x) 1 := by
  have hw := (absolutelyContinuousOnInterval_hopfExpProfile u).hasWeakLineDerivOn
  refine hw.congr_ae_deriv ?_
  rw [EventuallyEq, coe_unitOpenInterval, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_hasDerivAt_hopfExpProfile u] with x hx hxI
  exact (hx hxI).deriv

/-- Normalization constant $\int_0^1 \exp\bigl(-\frac{1}{2}\int_0^x u(s)\,ds\bigr)\,dx$ of the
Hopf transform. -/
def hopfNormConst (u : L2UnitInterval) : ℝ :=
  ∫ x in (0 : ℝ)..1, hopfExpProfile u x

/-- Unfolding identity for `hopfNormConst`. -/
theorem hopfNormConst_def (u : L2UnitInterval) :
    hopfNormConst u = ∫ x in (0 : ℝ)..1, hopfExpProfile u x := rfl

/-- Strict positivity `0 < hopfNormConst u` for every `u : L2UnitInterval`. -/
theorem hopfNormConst_pos (u : L2UnitInterval) : 0 < hopfNormConst u := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_hopfExpProfile u)
  have hx₀_pos : 0 < hopfExpProfile u x₀ := hopfExpProfile_pos u x₀
  have hint : IntervalIntegrable (hopfExpProfile u) volume 0 1 :=
    (continuousOn_hopfExpProfile u).intervalIntegrable_of_Icc zero_le_one
  have hle : hopfExpProfile u x₀ ≤ hopfNormConst u := by
    rw [hopfNormConst_def]
    have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
      fun x hx ↦ hmin hx
    simpa using hmono
  exact hx₀_pos.trans_le hle

/-- Nonvanishing `hopfNormConst u ≠ 0` for every `u : L2UnitInterval`. -/
theorem hopfNormConst_ne_zero (u : L2UnitInterval) : hopfNormConst u ≠ 0 :=
  (hopfNormConst_pos u).ne'

private lemma hopfExpProfile_zero_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hopfExpProfile 0 x = 1 := by
  rw [hopfExpProfile_apply]
  have hint0 : ∫ s in (0 : ℝ)..x, (0 : L2UnitInterval) s = 0 := by
    rw [intervalIntegral.integral_of_le hx.1]
    have hsub : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hx.2
    have hae0 : ((0 : L2UnitInterval) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact Lp.coeFn_zero ℝ 2 _
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hae0)]
    simp
  rw [hint0, mul_zero, Real.exp_zero]

private lemma memLp_hopfGradRaw (u : L2UnitInterval) :
    MemLp (fun x ↦ -(1 / 2 : ℝ) * u x * (hopfExpProfile u x / hopfNormConst u)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (fun x ↦ hopfExpProfile u x / hopfNormConst u) (Icc (0 : ℝ) 1) :=
    (continuousOn_hopfExpProfile u).div_const (hopfNormConst u)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ((Lp.memLp u).norm.const_mul ((1 / 2 : ℝ) * M)).mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun x ↦ -(1 / 2 : ℝ) * u x)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.aestronglyMeasurable u).const_mul (-(1 / 2 : ℝ))
    have hm2 : AEStronglyMeasurable (fun x ↦ hopfExpProfile u x / hopfNormConst u)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact hm1.mul hm2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hMx : ‖hopfExpProfile u x / hopfNormConst u‖ ≤ M := hM x (Ioo_subset_Icc_self hx)
    calc ‖-(1 / 2 : ℝ) * u x * (hopfExpProfile u x / hopfNormConst u)‖
        = (1 / 2 : ℝ) * ‖u x‖ * ‖hopfExpProfile u x / hopfNormConst u‖ := by
          simp only [norm_mul, norm_neg, norm_div, Real.norm_ofNat, norm_one]
      _ ≤ (1 / 2 : ℝ) * ‖u x‖ * M := by gcongr
      _ = (1 / 2 : ℝ) * M * ‖u x‖ := by ring

private lemma hasWeakFDerivOn_hopfTransform_aux (u : L2UnitInterval) :
    TauCeti.HasWeakFDerivOn volume unitOpenInterval
      (l2OfContinuousOn (fun x ↦ hopfExpProfile u x / hopfNormConst u)
        ((continuousOn_hopfExpProfile u).div_const (hopfNormConst u)))
      (fun x ↦ innerSL ℝ
        ((memLp_hopfGradRaw u).toLp
          (fun y ↦ -(1 / 2 : ℝ) * u y * (hopfExpProfile u y / hopfNormConst u)) x)) := by
  have hw0 := (hasWeakLineDerivOn_hopfExpProfile u).clm_comp
    ((hopfNormConst u)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hw1 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (fun x ↦ hopfExpProfile u x / hopfNormConst u)
      (fun x ↦ -(1 / 2 : ℝ) * u x * (hopfExpProfile u x / hopfNormConst u)) 1 := by
    refine (hw0.congr_ae ?_).congr_ae_deriv ?_
    · exact Eventually.of_forall fun x ↦ by simp [div_eq_inv_mul]
    · exact Eventually.of_forall fun x ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        ring
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  have hv := hw1.smul_direction v
  simp only [smul_eq_mul, mul_one] at hv
  refine (hv.congr_ae
    (coeFn_l2OfContinuousOn (fun x ↦ hopfExpProfile u x / hopfNormConst u)
      ((continuousOn_hopfExpProfile u).div_const (hopfNormConst u))).symm).congr_ae_deriv ?_
  filter_upwards [(memLp_hopfGradRaw u).coeFn_toLp] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

/-- The Hopf transform $H : L^2(0, 1) \to H^1(0, 1)$ sending `u` to the unit-mean positive Sobolev
class with continuous representative `x ↦ hopfExpProfile u x / hopfNormConst u`. -/
def hopfTransform (u : L2UnitInterval) : H1UnitInterval :=
  TauCeti.W1p.mk
    (l2OfContinuousOn (fun x ↦ hopfExpProfile u x / hopfNormConst u)
      ((continuousOn_hopfExpProfile u).div_const (hopfNormConst u)))
    (MemLp.toLp (fun x ↦ -(1 / 2 : ℝ) * u x * (hopfExpProfile u x / hopfNormConst u))
      (by exact memLp_hopfGradRaw u))
    (by exact hasWeakFDerivOn_hopfTransform_aux u)

/-- Almost everywhere on `(0, 1)`, the value of `hopfTransform u` equals
`x ↦ hopfExpProfile u x / hopfNormConst u`. -/
theorem value_hopfTransform_ae_eq (u : L2UnitInterval) :
    (TauCeti.W1p.value (hopfTransform u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ hopfExpProfile u x / hopfNormConst u := by
  rw [hopfTransform, TauCeti.W1p.value_mk]
  exact coeFn_l2OfContinuousOn _ _

/-- Almost everywhere on `(0, 1)`, the weak gradient of `hopfTransform u` equals
`x ↦ -(1 / 2) * u x * (hopfExpProfile u x / hopfNormConst u)`. -/
theorem gradient_hopfTransform_ae_eq (u : L2UnitInterval) :
    (TauCeti.W1p.gradient (hopfTransform u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -(1 / 2 : ℝ) * u x * (hopfExpProfile u x / hopfNormConst u) := by
  rw [hopfTransform, TauCeti.W1p.gradient_mk]
  exact (memLp_hopfGradRaw u).coeFn_toLp

/-- Pointwise evaluation of the continuous representative of `hopfTransform u` on `[0, 1]`. -/
@[simp, grind =]
theorem evalH1_hopfTransform (u : L2UnitInterval) (x : Icc (0 : ℝ) 1) :
    evalH1 (hopfTransform u) x = hopfExpProfile u x.val / hopfNormConst u :=
  evalH1_eq_of_continuousOn (hopfTransform u)
    ((continuousOn_hopfExpProfile u).div_const (hopfNormConst u))
    (value_hopfTransform_ae_eq u) x

/-- Every image `hopfTransform u` belongs to the strictly positive cone `posH1Set`. -/
theorem hopfTransform_mem_posH1Set (u : L2UnitInterval) :
    hopfTransform u ∈ posH1Set := fun x ↦ by
  rw [evalH1_hopfTransform]
  exact div_pos (hopfExpProfile_pos u x.val) (hopfNormConst_pos u)

/-- Every image `hopfTransform u` has unit spatial mean `spatialMean (hopfTransform u) = 1`. -/
@[simp, grind =]
theorem spatialMean_hopfTransform (u : L2UnitInterval) :
    spatialMean (hopfTransform u) = 1 := by
  rw [spatialMean_eq_intervalIntegral_evalH1]
  have hcongr : EqOn
      (fun s ↦ evalH1 (hopfTransform u) (Set.projIcc 0 1 zero_le_one s))
      (fun s ↦ hopfExpProfile u s / hopfNormConst u) (uIcc (0 : ℝ) 1) := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    dsimp only
    rw [evalH1_hopfTransform, Set.projIcc_of_mem zero_le_one hs]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
    ← hopfNormConst_def, div_self (hopfNormConst_ne_zero u)]

/-- Every image `hopfTransform u` belongs to the unit-mean positive manifold `unitMeanPosH1Set`. -/
theorem hopfTransform_mem_unitMeanPosH1Set (u : L2UnitInterval) :
    hopfTransform u ∈ unitMeanPosH1Set :=
  ⟨hopfTransform_mem_posH1Set u, spatialMean_hopfTransform u⟩

/-- The Hopf transform bundled with codomain `UnitMeanPosH1 = ↥unitMeanPosH1Set`. -/
def hopfToUnitMean (u : L2UnitInterval) : UnitMeanPosH1 :=
  ⟨hopfTransform u, hopfTransform_mem_unitMeanPosH1Set u⟩

/-- Unfolding identity for `hopfToUnitMean`. -/
theorem hopfToUnitMean_def (u : L2UnitInterval) :
    hopfToUnitMean u = ⟨hopfTransform u, hopfTransform_mem_unitMeanPosH1Set u⟩ := rfl

/-- Coercion of `hopfToUnitMean u` to `H1UnitInterval` recovers `hopfTransform u`. -/
@[simp, grind =]
theorem coe_hopfToUnitMean (u : L2UnitInterval) :
    (hopfToUnitMean u : H1UnitInterval) = hopfTransform u := rfl

/-- At `u = 0`, the Hopf normalization constant equals `1`. -/
@[simp]
theorem hopfNormConst_zero : hopfNormConst 0 = 1 := by
  rw [hopfNormConst_def]
  have hcongr : EqOn (hopfExpProfile 0) (fun _ ↦ (1 : ℝ)) (uIcc (0 : ℝ) 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    exact hopfExpProfile_zero_on_Icc hx
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- At `u = 0`, `hopfTransform 0` is the constant unit profile `TauCeti.W1p.const 1`. -/
@[simp]
theorem hopfTransform_zero : hopfTransform 0 = TauCeti.W1p.const 1 := by
  apply evalH1_injective
  ext x
  rw [evalH1_hopfTransform, hopfExpProfile_zero_on_Icc x.property, hopfNormConst_zero, div_one,
    evalH1_const, ContinuousMap.const_apply]

end HopfTransform

/-! ### 2. The Cole Transform `C : 𝒫₊ → L²([0, 1])` -/

section ColeTransform

/-- Raw pointwise logarithmic-derivative expression
$-2\,\partial_x v(x) / v(\mathrm{proj}_{[0,1]}(x))$ defining the Cole transform. -/
def coleRaw (v : H1UnitInterval) (x : ℝ) : ℝ :=
  -2 * TauCeti.W1p.gradient v x / evalH1 v (Set.projIcc 0 1 zero_le_one x)

/-- Unfolding identity for `coleRaw`. -/
theorem coleRaw_def (v : H1UnitInterval) (x : ℝ) :
    coleRaw v x = -2 * TauCeti.W1p.gradient v x / evalH1 v (Set.projIcc 0 1 zero_le_one x) := rfl

/-- Whenever the continuous representative `evalH1 v` has no zeros on `[0, 1]`, `coleRaw v` belongs
to `L²(0, 1)`. -/
theorem memLp_coleRaw_of_forall_evalH1_ne_zero {v : H1UnitInterval}
    (hv : ∀ x : Icc (0 : ℝ) 1, evalH1 v x ≠ 0) :
    MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let wInv : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (evalH1 v x)⁻¹, (evalH1 v).continuous.inv₀ hv⟩
  have hw_cont : Continuous (fun x ↦ wInv (Set.projIcc 0 1 zero_le_one x)) :=
    wInv.continuous.comp continuous_projIcc
  refine ((Lp.memLp (TauCeti.W1p.gradient v)).norm.const_mul (2 * ‖wInv‖)).mono' ?_ ?_
  · have hm : AEStronglyMeasurable
        (fun x ↦ -2 * TauCeti.W1p.gradient v x * wInv (Set.projIcc 0 1 zero_le_one x))
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).const_mul (-2)).mul
        hw_cont.aestronglyMeasurable
    exact hm.congr (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  · exact Eventually.of_forall fun x ↦ by
      have hbound : ‖wInv (Set.projIcc 0 1 zero_le_one x)‖ ≤ ‖wInv‖ :=
        wInv.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)
      calc ‖coleRaw v x‖
          = 2 * ‖TauCeti.W1p.gradient v x‖ * ‖wInv (Set.projIcc 0 1 zero_le_one x)‖ := by
            simp only [coleRaw, div_eq_mul_inv, wInv, ContinuousMap.coe_mk, norm_mul, norm_neg,
              Real.norm_ofNat]
        _ ≤ 2 * ‖TauCeti.W1p.gradient v x‖ * ‖wInv‖ := by gcongr
        _ = 2 * ‖wInv‖ * ‖TauCeti.W1p.gradient v x‖ := by ring

/-- Every `v ∈ posH1Set` satisfies `MemLp (coleRaw v) 2 (volume.restrict (Ioo 0 1))`. -/
theorem memLp_coleRaw_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_coleRaw_of_forall_evalH1_ne_zero fun x ↦ (hv x).ne'

/-- The Cole transform $C(v) = -2\,\partial_x v / v \in L^2(0, 1)$, defined via `MemLp.toLp`
whenever `coleRaw v` is square-integrable on `(0, 1)` (in particular on `posH1Set`) and `0`
otherwise. -/
def coleTransform (v : H1UnitInterval) : L2UnitInterval :=
  let _ := Classical.propDecidable (MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
  if h : MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)) then h.toLp (coleRaw v) else 0

/-- Unfolding identity for `coleTransform`. -/
theorem coleTransform_def (v : H1UnitInterval) :
    coleTransform v =
      let _ := Classical.propDecidable (MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      if h : MemLp (coleRaw v) 2 (volume.restrict (Ioo (0 : ℝ) 1)) then
        h.toLp (coleRaw v)
      else 0 := rfl

/-- Almost-everywhere evaluation of `coleTransform v` when `evalH1 v` is nonvanishing on
`[0, 1]`. -/
theorem coeFn_coleTransform_of_forall_evalH1_ne_zero {v : H1UnitInterval}
    (hv : ∀ x : Icc (0 : ℝ) 1, evalH1 v x ≠ 0) :
    (coleTransform v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] coleRaw v := by
  have hm := memLp_coleRaw_of_forall_evalH1_ne_zero hv
  rw [coleTransform_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact hm.coeFn_toLp

/-- Almost-everywhere evaluation of `coleTransform v` for `v ∈ posH1Set`. -/
theorem coeFn_coleTransform_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    (coleTransform v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] coleRaw v :=
  coeFn_coleTransform_of_forall_evalH1_ne_zero fun x ↦ (hv x).ne'

/-- The Cole transform vanishes on every spatially constant Sobolev function. -/
@[simp, grind =]
theorem coleTransform_const (c : ℝ) : coleTransform (TauCeti.W1p.const c) = 0 := by
  have hae : coleRaw (TauCeti.W1p.const c) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hg : (TauCeti.W1p.gradient (TauCeti.W1p.const c : H1UnitInterval) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      rw [TauCeti.W1p.gradient_const]
      exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hg] with x hx
    rw [Pi.zero_apply] at hx ⊢
    rw [coleRaw_def, hx, mul_zero, zero_div]
  have hm : MemLp (coleRaw (TauCeti.W1p.const c)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (MemLp.zero (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))).ae_eq hae.symm
  rw [coleTransform_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  apply Lp.ext
  exact hm.coeFn_toLp.trans (hae.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Restriction of the Cole transform to the unit-mean positive manifold `UnitMeanPosH1`. -/
def coleFromUnitMean (v : UnitMeanPosH1) : L2UnitInterval :=
  coleTransform v.val

/-- Unfolding identity for `coleFromUnitMean`. -/
theorem coleFromUnitMean_def (v : UnitMeanPosH1) :
    coleFromUnitMean v = coleTransform v.val := rfl

/-- Evaluation of `coleFromUnitMean` via the ambient `coleTransform`. -/
@[simp, grind =]
theorem coleFromUnitMean_apply (v : UnitMeanPosH1) :
    coleFromUnitMean v = coleTransform v.val := rfl

end ColeTransform

/-! ### 3. Mutual Inverse Identities and Bijection -/

section InverseAndBijection

/-- Left-inverse identity `C(H(u)) = u` for every `u ∈ L²(0, 1)`. -/
@[simp, grind =]
theorem coleTransform_hopfTransform (u : L2UnitInterval) :
    coleTransform (hopfTransform u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_coleTransform_of_mem_posH1Set (hopfTransform_mem_posH1Set u),
    gradient_hopfTransform_ae_eq u, ae_restrict_mem measurableSet_Ioo] with x hcole hgrad hx
  rw [hcole, coleRaw_def, hgrad, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx),
    evalH1_hopfTransform]
  have h1 : hopfExpProfile u x ≠ 0 := hopfExpProfile_ne_zero u x
  have h2 : hopfNormConst u ≠ 0 := hopfNormConst_ne_zero u
  field_simp [h1, h2]

/-- For every `v ∈ posH1Set`, `hopfTransform (coleTransform v)` normalizes `v` by its spatial mean:
`H(C(v)) = (spatialMean v)⁻¹ • v`. -/
theorem hopfTransform_coleTransform_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    hopfTransform (coleTransform v) = (spatialMean v)⁻¹ • v := by
  let S : ℝ → ℝ := fun t ↦ evalH1 v (Set.projIcc 0 1 zero_le_one t)
  have hS_ac : AbsolutelyContinuousOnInterval S 0 1 := by
    change AbsolutelyContinuousOnInterval
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one v
        (Set.projIcc 0 1 zero_le_one t)) 0 1
    exact TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v
  have hS_pos : ∀ t : ℝ, 0 < S t := fun t ↦ hv (Set.projIcc 0 1 zero_le_one t)
  have hS_der : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → HasDerivAt S (TauCeti.W1p.gradient v t) t :=
    ae_hasDerivAt_evalH1 v
  have hcole_ae : (coleTransform v : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] coleRaw v := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact coeFn_coleTransform_of_mem_posH1Set hv
  have hexp : ∀ x : Icc (0 : ℝ) 1,
      hopfExpProfile (coleTransform v) x.val = evalH1 v x / S 0 := by
    intro x
    have hsub_uIcc : uIcc (0 : ℝ) x.val ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le x.property.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right x.property.2
    have hS_ac_x : AbsolutelyContinuousOnInterval S 0 x.val := hS_ac.mono hsub_uIcc
    have hS_ne_x : ∀ t ∈ uIcc (0 : ℝ) x.val, S t ≠ 0 := fun t _ ↦ (hS_pos t).ne'
    have hS_der_x : ∀ᵐ t, t ∈ uIoc (0 : ℝ) x.val → HasDerivAt S (TauCeti.W1p.gradient v t) t := by
      filter_upwards [hS_der] with t ht hmem
      rw [uIoc_of_le x.property.1] at hmem
      exact ht ⟨hmem.1, hmem.2.trans x.property.2⟩
    have hlog := hS_ac_x.integral_div_eq_log_sub_log hS_ne_x hS_der_x
    have hint_eq : -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..x.val, coleTransform v s =
        ∫ s in (0 : ℝ)..x.val, TauCeti.W1p.gradient v s / S s := by
      have hcongr : ∫ s in (0 : ℝ)..x.val, coleTransform v s =
          ∫ s in (0 : ℝ)..x.val, (-2 * (TauCeti.W1p.gradient v s / S s)) := by
        rw [intervalIntegral.integral_of_le x.property.1,
          intervalIntegral.integral_of_le x.property.1]
        have hae_x := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioc_right x.property.2) hcole_ae
        refine integral_congr_ae (hae_x.mono fun s hs ↦ ?_)
        rw [hs, coleRaw_def, mul_div_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul]
      ring
    rw [hopfExpProfile_apply, hint_eq, hlog, Real.exp_sub, Real.exp_log (hS_pos x.val),
      Real.exp_log (hS_pos 0)]
    simp only [S, Set.projIcc_of_mem zero_le_one x.property]
  have hnorm : hopfNormConst (coleTransform v) = spatialMean v / S 0 := by
    rw [hopfNormConst_def, spatialMean_eq_intervalIntegral_evalH1]
    have hcongr : EqOn (hopfExpProfile (coleTransform v)) (fun t ↦ S t / S 0)
        (uIcc (0 : ℝ) 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simpa only [S, Set.projIcc_of_mem zero_le_one ht] using hexp ⟨t, ht⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
  apply evalH1_injective
  ext x
  have hS0 : S 0 ≠ 0 := (hS_pos 0).ne'
  have hm : spatialMean v ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv).ne'
  rw [evalH1_hopfTransform, hexp x, hnorm, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  field_simp [hS0, hm]

/-- On the unit-mean positive manifold `unitMeanPosH1Set`, `H(C(v)) = v`. -/
theorem hopfTransform_coleTransform {v : H1UnitInterval} (hv : v ∈ unitMeanPosH1Set) :
    hopfTransform (coleTransform v) = v := by
  rw [hopfTransform_coleTransform_of_mem_posH1Set hv.1, hv.2, inv_one, one_smul]

/-- Left-inverse identity `coleFromUnitMean (hopfToUnitMean u) = u`. -/
@[grind =]
theorem coleFromUnitMean_hopfToUnitMean (u : L2UnitInterval) :
    coleFromUnitMean (hopfToUnitMean u) = u :=
  coleTransform_hopfTransform u

/-- Right-inverse identity `hopfToUnitMean (coleFromUnitMean v) = v` on `UnitMeanPosH1`. -/
@[grind =]
theorem hopfToUnitMean_coleFromUnitMean (v : UnitMeanPosH1) :
    hopfToUnitMean (coleFromUnitMean v) = v :=
  Subtype.ext (hopfTransform_coleTransform v.property)

/-- Right-inverse simp normal-form identity `hopfToUnitMean (coleTransform v.val) = v`. -/
@[simp, grind =]
theorem hopfToUnitMean_coleTransform (v : UnitMeanPosH1) :
    hopfToUnitMean (coleTransform v.val) = v :=
  hopfToUnitMean_coleFromUnitMean v

/-- Equivalence `L2UnitInterval ≃ UnitMeanPosH1` given by `hopfToUnitMean` and its inverse
`coleFromUnitMean`. -/
def hopfEquiv : L2UnitInterval ≃ UnitMeanPosH1 where
  toFun := hopfToUnitMean
  invFun := coleFromUnitMean
  left_inv := coleFromUnitMean_hopfToUnitMean
  right_inv := hopfToUnitMean_coleFromUnitMean

/-- Forward evaluation of `hopfEquiv`. -/
@[simp, grind =]
theorem hopfEquiv_apply (u : L2UnitInterval) : hopfEquiv u = hopfToUnitMean u := rfl

/-- Inverse evaluation of `hopfEquiv`. -/
@[simp, grind =]
theorem hopfEquiv_symm_apply (v : UnitMeanPosH1) : hopfEquiv.symm v = coleFromUnitMean v := rfl

/-- Bijectivity of `hopfToUnitMean : L2UnitInterval → UnitMeanPosH1`. -/
theorem bijective_hopfToUnitMean : Function.Bijective hopfToUnitMean :=
  hopfEquiv.bijective

/-- Bijectivity of `coleFromUnitMean : UnitMeanPosH1 → L2UnitInterval`. -/
theorem bijective_coleFromUnitMean : Function.Bijective coleFromUnitMean :=
  hopfEquiv.symm.bijective

end InverseAndBijection

/-! ### 4. Fréchet Differentiability, Continuity, and Homeomorphism -/

section Differentiability

private def primContMap (u : L2UnitInterval) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ ∫ s in (0 : ℝ)..x.val, u s,
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_l2UnitInterval u) (left_mem_Icc.mpr zero_le_one)).domRestrict⟩

private def primCLM : L2UnitInterval →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := primContMap
      map_add' := fun u v ↦ by
        ext x
        change ∫ s in (0 : ℝ)..x.val, (u + v : L2UnitInterval) s =
          (∫ s in (0 : ℝ)..x.val, u s) + ∫ s in (0 : ℝ)..x.val, v s
        have hsub : Ioc (0 : ℝ) x.val ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right x.property.2
        have hae_add : ((u + v : L2UnitInterval) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
            u + v := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact Lp.coeFn_add u v
        have hcongr : ∫ s in (0 : ℝ)..x.val, (u + v : L2UnitInterval) s =
            ∫ s in (0 : ℝ)..x.val, (u s + v s) := by
          rw [intervalIntegral.integral_of_le x.property.1,
            intervalIntegral.integral_of_le x.property.1]
          exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hae_add)
        have hxU : x.val ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]
          exact x.property
        have huI : IntervalIntegrable (u : ℝ → ℝ) volume 0 x.val :=
          (intervalIntegrable_l2UnitInterval u).mono_set
            (uIcc_subset_uIcc (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1) hxU)
        have hvI : IntervalIntegrable (v : ℝ → ℝ) volume 0 x.val :=
          (intervalIntegrable_l2UnitInterval v).mono_set
            (uIcc_subset_uIcc (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1) hxU)
        rw [hcongr, intervalIntegral.integral_add huI hvI]
      map_smul' := fun c u ↦ by
        ext x
        change ∫ s in (0 : ℝ)..x.val, (c • u : L2UnitInterval) s = c * ∫ s in (0 : ℝ)..x.val, u s
        have hsub : Ioc (0 : ℝ) x.val ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right x.property.2
        have hae_smul : ((c • u : L2UnitInterval) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
            c • (u : ℝ → ℝ) := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact Lp.coeFn_smul c u
        have hcongr : ∫ s in (0 : ℝ)..x.val, (c • u : L2UnitInterval) s =
            ∫ s in (0 : ℝ)..x.val, c * u s := by
          rw [intervalIntegral.integral_of_le x.property.1,
            intervalIntegral.integral_of_le x.property.1]
          exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hae_smul)
        rw [hcongr, intervalIntegral.integral_const_mul] }
    1 fun u ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun x ↦ ?_
      change ‖∫ s in (0 : ℝ)..x.val, u s‖ ≤ ‖u‖
      have hu_norm : IntegrableOn (fun s ↦ ‖u s‖) (Ioc (0 : ℝ) 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (integrableOn_l2UnitInterval u).norm
      have h1 : ‖∫ s in (0 : ℝ)..x.val, u s‖ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖u s‖ := by
        calc ‖∫ s in (0 : ℝ)..x.val, u s‖
            ≤ ∫ s in (0 : ℝ)..x.val, ‖u s‖ :=
              intervalIntegral.norm_integral_le_integral_norm x.property.1
          _ = ∫ s in Ioc (0 : ℝ) x.val, ‖u s‖ := intervalIntegral.integral_of_le x.property.1
          _ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖u s‖ :=
              setIntegral_mono_set hu_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc_right x.property.2 hs)
          _ = ∫ s in Ioo (0 : ℝ) 1, ‖u s‖ := integral_Ioc_eq_integral_Ioo
      have h2 : ∫ s in Ioo (0 : ℝ) 1, ‖u s‖ ≤ ‖u‖ := by
        have h := Lp.integral_norm_le_mul_norm u
        simpa [Measure.restrict_apply_univ, Real.volume_Ioo] using h
      exact h1.trans h2

private lemma primCLM_apply (u : L2UnitInterval) (x : Icc (0 : ℝ) 1) :
    primCLM u x = ∫ s in (0 : ℝ)..x.val, u s := rfl

private def contToL2CLM : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] L2UnitInterval :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        l2OfContinuousOn (fun t ↦ w (Set.projIcc 0 1 zero_le_one t))
          (w.continuous.comp continuous_projIcc).continuousOn
      map_add' := fun w₁ w₂ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_l2OfContinuousOn (fun t ↦ (w₁ + w₂) (Set.projIcc 0 1 zero_le_one t))
            ((w₁ + w₂).continuous.comp continuous_projIcc).continuousOn,
          Lp.coeFn_add
            (l2OfContinuousOn (fun t ↦ w₁ (Set.projIcc 0 1 zero_le_one t))
              (w₁.continuous.comp continuous_projIcc).continuousOn)
            (l2OfContinuousOn (fun t ↦ w₂ (Set.projIcc 0 1 zero_le_one t))
              (w₂.continuous.comp continuous_projIcc).continuousOn),
          coeFn_l2OfContinuousOn (fun t ↦ w₁ (Set.projIcc 0 1 zero_le_one t))
            (w₁.continuous.comp continuous_projIcc).continuousOn,
          coeFn_l2OfContinuousOn (fun t ↦ w₂ (Set.projIcc 0 1 zero_le_one t))
            (w₂.continuous.comp continuous_projIcc).continuousOn] with t h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, ContinuousMap.add_apply]
      map_smul' := fun c w ↦ by
        apply Lp.ext
        filter_upwards [coeFn_l2OfContinuousOn (fun t ↦ (c • w) (Set.projIcc 0 1 zero_le_one t))
            ((c • w).continuous.comp continuous_projIcc).continuousOn,
          Lp.coeFn_smul c
            (l2OfContinuousOn (fun t ↦ w (Set.projIcc 0 1 zero_le_one t))
              (w.continuous.comp continuous_projIcc).continuousOn),
          coeFn_l2OfContinuousOn (fun t ↦ w (Set.projIcc 0 1 zero_le_one t))
            (w.continuous.comp continuous_projIcc).continuousOn] with t hcw hsmul hw
        rw [hcw, RingHom.id_apply, hsmul, Pi.smul_apply, hw, ContinuousMap.smul_apply] }
    1 fun w ↦ by
      rw [one_mul]
      have hsq : ‖l2OfContinuousOn (fun t ↦ w (Set.projIcc 0 1 zero_le_one t))
          (w.continuous.comp continuous_projIcc).continuousOn‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [norm_l2OfContinuousOn_sq]
        have hint : IntervalIntegrable (fun t ↦ w (Set.projIcc 0 1 zero_le_one t) ^ 2)
            volume 0 1 :=
          ((w.continuous.comp continuous_projIcc).pow 2).intervalIntegrable 0 1
        have hmono := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          (g := fun _ ↦ ‖w‖ ^ 2) fun t _ ↦ by
            rw [← sq_abs (w (Set.projIcc 0 1 zero_le_one t))]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((Real.norm_eq_abs _).symm.trans_le
                (w.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t))) 2
        simpa using hmono
      exact le_of_sq_le_sq hsq (norm_nonneg w)

private lemma coeFn_contToL2CLM (w : C(Icc (0 : ℝ) 1, ℝ)) :
    (contToL2CLM w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ w (Set.projIcc 0 1 zero_le_one t) :=
  coeFn_l2OfContinuousOn (fun t ↦ w (Set.projIcc 0 1 zero_le_one t))
    (w.continuous.comp continuous_projIcc).continuousOn

private lemma memLp_mulContL2 (w : C(Icc (0 : ℝ) 1, ℝ)) (u : L2UnitInterval) :
    MemLp (fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * u t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ((Lp.memLp u).norm.const_mul ‖w‖).mono' ?_ ?_
  · exact (w.continuous.comp continuous_projIcc).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun t ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm _) (norm_nonneg _)

private def mulContL2Fun (w : C(Icc (0 : ℝ) 1, ℝ)) (u : L2UnitInterval) : L2UnitInterval :=
  (memLp_mulContL2 w u).toLp (fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * u t)

private lemma coeFn_mulContL2Fun (w : C(Icc (0 : ℝ) 1, ℝ)) (u : L2UnitInterval) :
    (mulContL2Fun w u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * u t :=
  (memLp_mulContL2 w u).coeFn_toLp

private def mulContL2 : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] L2UnitInterval →L[ℝ] L2UnitInterval :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ mulContL2Fun
      (fun w₁ w₂ u ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulContL2Fun (w₁ + w₂) u,
          Lp.coeFn_add (mulContL2Fun w₁ u) (mulContL2Fun w₂ u),
          coeFn_mulContL2Fun w₁ u, coeFn_mulContL2Fun w₂ u]
          with t h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, ContinuousMap.add_apply, add_mul])
      (fun c w u ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulContL2Fun (c • w) u,
          Lp.coeFn_smul c (mulContL2Fun w u),
          coeFn_mulContL2Fun w u] with t hcw hsmul hw
        rw [hcw, hsmul, Pi.smul_apply, hw, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_assoc])
      (fun w u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulContL2Fun w (u₁ + u₂), Lp.coeFn_add u₁ u₂,
          Lp.coeFn_add (mulContL2Fun w u₁) (mulContL2Fun w u₂),
          coeFn_mulContL2Fun w u₁, coeFn_mulContL2Fun w u₂]
          with t h12 hu hadd h1 h2
        rw [h12, hu, Pi.add_apply, hadd, Pi.add_apply, h1, h2, mul_add])
      (fun c w u ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulContL2Fun w (c • u), Lp.coeFn_smul c u,
          Lp.coeFn_smul c (mulContL2Fun w u),
          coeFn_mulContL2Fun w u] with t hcu hu hsmul hw
        rw [hcu, hu, Pi.smul_apply, hsmul, Pi.smul_apply, hw, smul_eq_mul, smul_eq_mul]
        ring))
    1 fun w u ↦ by
      rw [one_mul]
      have hsq : ‖mulContL2Fun w u‖ ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 := by
        rw [mulContL2Fun, (memLp_mulContL2 w u).norm_toLp_sq]
        have hint_lhs : Integrable (fun t ↦ ‖w (Set.projIcc 0 1 zero_le_one t) * u t‖ ^ 2)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          (memLp_two_iff_integrable_sq_norm
            (memLp_mulContL2 w u).aestronglyMeasurable).mp (memLp_mulContL2 w u)
        have hint_rhs : Integrable (fun t ↦ ‖w‖ ^ 2 * ‖u t‖ ^ 2)
            (volume.restrict (Ioo (0 : ℝ) 1)) :=
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp
            (Lp.memLp u)).const_mul (‖w‖ ^ 2)
        calc ∫ t in Ioo (0 : ℝ) 1, ‖w (Set.projIcc 0 1 zero_le_one t) * u t‖ ^ 2
            ≤ ∫ t in Ioo (0 : ℝ) 1, ‖w‖ ^ 2 * ‖u t‖ ^ 2 := by
              refine integral_mono_ae hint_lhs hint_rhs (Eventually.of_forall fun t ↦ ?_)
              dsimp only
              rw [norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (w.norm_coe_le_norm _) 2) (sq_nonneg _)
          _ = ‖w‖ ^ 2 * ∫ t in Ioo (0 : ℝ) 1, ‖u t‖ ^ 2 := integral_const_mul _ _
          _ = (‖w‖ * ‖u‖) ^ 2 := by
              rw [Lp.integral_norm_sq_eq_norm_sq u, mul_pow]
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg w) (norm_nonneg u))

private lemma coeFn_mulContL2 (w : C(Icc (0 : ℝ) 1, ℝ)) (u : L2UnitInterval) :
    (mulContL2 w u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * u t :=
  coeFn_mulContL2Fun w u

private lemma exp_continuousMap_apply (w : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    (NormedSpace.exp w : C(Icc (0 : ℝ) 1, ℝ)) x = Real.exp (w x) := by
  let ev : C(Icc (0 : ℝ) 1, ℝ) →+* ℝ :=
    { toFun := fun f ↦ f x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev := (ContinuousMap.evalCLM ℝ x).continuous
  change ev (NormedSpace.exp w) = Real.exp (ev w)
  rw [NormedSpace.map_exp ev hev w, Real.exp_eq_exp_ℝ]

private lemma differentiableAt_w1p_of_value_gradient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → H1UnitInterval} {x₀ : E}
    (hv : DifferentiableAt ℝ (fun x ↦ TauCeti.W1p.value (Φ x)) x₀)
    (hg : DifferentiableAt ℝ (fun x ↦ TauCeti.W1p.gradient (Φ x)) x₀) :
    DifferentiableAt ℝ Φ x₀ := by
  let D₁ : E →L[ℝ] L2UnitInterval := fderiv ℝ (fun x ↦ TauCeti.W1p.value (Φ x)) x₀
  let D₂ : E →L[ℝ] L2UnitInterval := fderiv ℝ (fun x ↦ TauCeti.W1p.gradient (Φ x)) x₀
  have hex : ∀ w : E, ∃ y : H1UnitInterval,
      TauCeti.W1p.value y = D₁ w ∧ TauCeti.W1p.gradient y = D₂ w := fun w ↦ by
    let tSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let q : ℕ → H1UnitInterval := fun n ↦ (tSeq n)⁻¹ • (Φ (x₀ + tSeq n • w) - Φ x₀)
    have ht0 : Tendsto tSeq atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa only [tSeq, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) _ _)
      · exact inv_ne_zero (by positivity)
    have haff : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hg0 : x₀ + (0 : ℝ) • w = x₀ := by simp
    have hval_line : HasDerivAt (fun t : ℝ ↦ TauCeti.W1p.value (Φ (x₀ + t • w))) (D₁ w) 0 := by
      have hvx : HasFDerivAt (fun x ↦ TauCeti.W1p.value (Φ x)) D₁ (x₀ + (0 : ℝ) • w) :=
        hg0.symm ▸ hv.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hvx haff
    have hgrad_line : HasDerivAt (fun t : ℝ ↦ TauCeti.W1p.gradient (Φ (x₀ + t • w))) (D₂ w) 0 := by
      have hgx : HasFDerivAt (fun x ↦ TauCeti.W1p.gradient (Φ x)) D₂ (x₀ + (0 : ℝ) • w) :=
        hg0.symm ▸ hg.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hgx haff
    have hval_lim : Tendsto (fun n ↦ TauCeti.W1p.value (q n)) atTop (𝓝 (D₁ w)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hval_line).comp ht0).congr fun n ↦ ?_
      simp only [Function.comp_apply, zero_add, q, ← TauCeti.W1p.valueL_apply, map_smul, map_sub,
        hg0]
    have hgrad_lim : Tendsto (fun n ↦ TauCeti.W1p.gradient (q n)) atTop (𝓝 (D₂ w)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hgrad_line).comp ht0).congr fun n ↦ ?_
      simp only [Function.comp_apply, zero_add, q, ← TauCeti.W1p.gradientL_apply, map_smul, map_sub,
        hg0]
    have hcauchy : CauchySeq q := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hval_lim.cauchySeq (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hgrad_lim.cauchySeq (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (q m - q n)
      have hv_mn : ‖TauCeti.W1p.value (q m - q n)‖ < ε / 2 := by
        simpa only [← TauCeti.W1p.valueL_apply, map_sub, ← dist_eq_norm] using
          hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
      have hg_mn : ‖TauCeti.W1p.gradient (q m - q n)‖ < ε / 2 := by
        simpa only [← TauCeti.W1p.gradientL_apply, map_sub, ← dist_eq_norm] using
          hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hy_val : Tendsto (fun n ↦ TauCeti.W1p.value (q n)) atTop (𝓝 (TauCeti.W1p.value y)) := by
      simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
        (TauCeti.W1p.valueL.continuous.tendsto y).comp hy
    have hy_grad :
        Tendsto (fun n ↦ TauCeti.W1p.gradient (q n)) atTop (𝓝 (TauCeti.W1p.gradient y)) := by
      simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL.continuous.tendsto y).comp hy
    exact ⟨y, tendsto_nhds_unique hy_val hval_lim, tendsto_nhds_unique hy_grad hgrad_lim⟩
  let Lfun : E → H1UnitInterval := fun w ↦ (hex w).choose
  have hLv : ∀ w : E, TauCeti.W1p.value (Lfun w) = D₁ w := fun w ↦ (hex w).choose_spec.1
  have hLg : ∀ w : E, TauCeti.W1p.gradient (Lfun w) = D₂ w := fun w ↦ (hex w).choose_spec.2
  let D₀ : E →L[ℝ] H1UnitInterval :=
    LinearMap.mkContinuous
      { toFun := Lfun
        map_add' := fun w₁ w₂ ↦ by
          apply TauCeti.W1p.ext
          · rw [hLv, map_add, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
              TauCeti.W1p.valueL_apply, hLv, hLv]
          · rw [hLg, map_add, TauCeti.W1p.gradient_add, hLg, hLg]
        map_smul' := fun c w ↦ by
          apply TauCeti.W1p.ext
          · rw [RingHom.id_apply, hLv, map_smul, ← TauCeti.W1p.valueL_apply, map_smul,
              TauCeti.W1p.valueL_apply, hLv]
          · rw [RingHom.id_apply, hLg, map_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
              TauCeti.W1p.gradientL_apply, hLg] }
      (‖D₁‖ + ‖D₂‖) fun w ↦ by
        have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (Lfun w)
        rw [hLv, hLg] at hle
        have h1 := D₁.le_opNorm w
        have h2 := D₂.le_opNorm w
        change ‖Lfun w‖ ≤ (‖D₁‖ + ‖D₂‖) * ‖w‖
        linarith
  have hD₀v : ∀ w : E, TauCeti.W1p.value (D₀ w) = D₁ w := hLv
  have hD₀g : ∀ w : E, TauCeti.W1p.gradient (D₀ w) = D₂ w := hLg
  refine ⟨D₀, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  have hdv := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hv.hasFDerivAt)
  have hdg := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt)
  intro c hc
  filter_upwards [hdv (half_pos hc), hdg (half_pos hc)] with h hhv hhg
  have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (Φ (x₀ + h) - Φ x₀ - D₀ h)
  have hval_sub : TauCeti.W1p.value (Φ (x₀ + h) - Φ x₀ - D₀ h) =
      TauCeti.W1p.value (Φ (x₀ + h)) - TauCeti.W1p.value (Φ x₀) - D₁ h := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hD₀v]
  have hgrad_sub : TauCeti.W1p.gradient (Φ (x₀ + h) - Φ x₀ - D₀ h) =
      TauCeti.W1p.gradient (Φ (x₀ + h)) - TauCeti.W1p.gradient (Φ x₀) - D₂ h := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_sub, hD₀g]
  rw [hval_sub, hgrad_sub] at hle
  linarith

/-- Global Fréchet differentiability of the normalization functional
`hopfNormConst : L2UnitInterval → ℝ`. -/
theorem differentiable_hopfNormConst : Differentiable ℝ hopfNormConst := by
  have hexp0 : Differentiable ℝ
      (NormedSpace.exp : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) :=
    fun _ ↦ hasFDerivAt_exp.differentiableAt
  let expMap : L2UnitInterval → C(Icc (0 : ℝ) 1, ℝ) :=
    fun u ↦ NormedSpace.exp ((-(1 / 2 : ℝ)) • primCLM u)
  have hexp : Differentiable ℝ expMap :=
    hexp0.comp ((-(1 / 2 : ℝ)) • primCLM).differentiable
  have heq : hopfNormConst = fun u ↦ (spatialMeanL2.comp contToL2CLM) (expMap u) := by
    ext u
    rw [ContinuousLinearMap.comp_apply, spatialMeanL2_eq_setIntegral, hopfNormConst_def,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine Eq.trans ?_ (integral_congr_ae (coeFn_contToL2CLM (expMap u))).symm
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    simp only [expMap, exp_continuousMap_apply, ContinuousMap.smul_apply, primCLM_apply,
      smul_eq_mul, hopfExpProfile_apply]
  rw [heq]
  exact (spatialMeanL2.comp contToL2CLM).differentiable.comp hexp

/-- Global Fréchet differentiability of `hopfTransform : L2UnitInterval → H1UnitInterval`. -/
theorem differentiable_hopfTransform : Differentiable ℝ hopfTransform := by
  have hexp0 : Differentiable ℝ
      (NormedSpace.exp : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ)) :=
    fun _ ↦ hasFDerivAt_exp.differentiableAt
  let expMap : L2UnitInterval → C(Icc (0 : ℝ) 1, ℝ) :=
    fun u ↦ NormedSpace.exp ((-(1 / 2 : ℝ)) • primCLM u)
  have hexp : Differentiable ℝ expMap :=
    hexp0.comp ((-(1 / 2 : ℝ)) • primCLM).differentiable
  have hinvNorm : Differentiable ℝ (fun u ↦ (hopfNormConst u)⁻¹) :=
    differentiable_hopfNormConst.inv hopfNormConst_ne_zero
  let normExpMap : L2UnitInterval → C(Icc (0 : ℝ) 1, ℝ) :=
    fun u ↦ (hopfNormConst u)⁻¹ • expMap u
  have hnormExp : Differentiable ℝ normExpMap := hinvNorm.smul hexp
  have hnormExp_apply : ∀ (u : L2UnitInterval) (x : Icc (0 : ℝ) 1),
      normExpMap u x = hopfExpProfile u x.val / hopfNormConst u := fun u x ↦ by
    simp only [normExpMap, expMap, ContinuousMap.smul_apply, exp_continuousMap_apply,
      primCLM_apply, smul_eq_mul, hopfExpProfile_apply, div_eq_inv_mul]
  have hval_eq : (fun u ↦ TauCeti.W1p.value (hopfTransform u)) =
      fun u ↦ contToL2CLM (normExpMap u) := by
    ext1 u
    apply Lp.ext
    filter_upwards [value_hopfTransform_ae_eq u, coeFn_contToL2CLM (normExpMap u),
      ae_restrict_mem measurableSet_Ioo] with t hv hc ht
    rw [hv, hc, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
      hnormExp_apply u ⟨t, Ioo_subset_Icc_self ht⟩]
  have hgrad_eq : (fun u ↦ TauCeti.W1p.gradient (hopfTransform u)) =
      fun u ↦ mulContL2 ((-(1 / 2 : ℝ)) • normExpMap u) u := by
    ext1 u
    apply Lp.ext
    filter_upwards [gradient_hopfTransform_ae_eq u,
      coeFn_mulContL2 ((-(1 / 2 : ℝ)) • normExpMap u) u,
      ae_restrict_mem measurableSet_Ioo] with t hg hm ht
    rw [hg, hm, ContinuousMap.smul_apply, smul_eq_mul,
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
      hnormExp_apply u ⟨t, Ioo_subset_Icc_self ht⟩]
    ring
  have hval_diff : Differentiable ℝ (fun u ↦ TauCeti.W1p.value (hopfTransform u)) := by
    rw [hval_eq]
    exact contToL2CLM.differentiable.comp hnormExp
  have hgrad_diff : Differentiable ℝ (fun u ↦ TauCeti.W1p.gradient (hopfTransform u)) := by
    rw [hgrad_eq]
    exact (mulContL2.differentiable.comp (hnormExp.const_smul (-(1 / 2 : ℝ)))).clm_apply
      differentiable_id
  exact fun u ↦ differentiableAt_w1p_of_value_gradient (hval_diff u) (hgrad_diff u)

/-- Continuity of `hopfTransform : L2UnitInterval → H1UnitInterval`. -/
theorem continuous_hopfTransform : Continuous hopfTransform :=
  differentiable_hopfTransform.continuous

/-- Continuity of `hopfToUnitMean : L2UnitInterval → UnitMeanPosH1`. -/
theorem continuous_hopfToUnitMean : Continuous hopfToUnitMean :=
  continuous_hopfTransform.subtype_mk hopfTransform_mem_unitMeanPosH1Set

private def invContMap (w : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  let _ := Classical.propDecidable (∀ x : Icc (0 : ℝ) 1, w x ≠ 0)
  if hw : ∀ x : Icc (0 : ℝ) 1, w x ≠ 0 then
    ⟨fun x ↦ (w x)⁻¹, w.continuous.inv₀ hw⟩
  else 0

private lemma invContMap_apply_of_ne_zero {w : C(Icc (0 : ℝ) 1, ℝ)}
    (hw : ∀ x : Icc (0 : ℝ) 1, w x ≠ 0) (x : Icc (0 : ℝ) 1) :
    invContMap w x = (w x)⁻¹ := by
  rw [invContMap, dite_eq_left_of_eq_true (eq_true hw)]
  rfl

private lemma differentiableAt_invContMap_of_pos {w₀ : C(Icc (0 : ℝ) 1, ℝ)}
    (hw₀ : ∀ x : Icc (0 : ℝ) 1, 0 < w₀ x) :
    DifferentiableAt ℝ invContMap w₀ := by
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty w₀.continuous.continuousOn
  set m : ℝ := w₀ x₀
  have hm : 0 < m := hw₀ x₀
  have hle_w₀ : ∀ x : Icc (0 : ℝ) 1, m ≤ w₀ x := fun x ↦ hmin (mem_univ x)
  have hw₀_ne : ∀ x : Icc (0 : ℝ) 1, w₀ x ≠ 0 := fun x ↦ (hw₀ x).ne'
  let L : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    -(ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, ℝ) (invContMap w₀ * invContMap w₀))
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := 2 / m ^ 3
  have hK : 0 < K := by positivity
  set δ : ℝ := min (m / 2) (c / K)
  have hδ : 0 < δ := lt_min (half_pos hm) (div_pos hc hK)
  filter_upwards [Metric.ball_mem_nhds (0 : C(Icc (0 : ℝ) 1, ℝ)) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_half : ‖h‖ < m / 2 := hh.trans_le (min_le_left _ _)
  have hh_cK : ‖h‖ ≤ c / K := (hh.trans_le (min_le_right _ _)).le
  have hw_pos : ∀ x : Icc (0 : ℝ) 1, m / 2 ≤ (w₀ + h) x := fun x ↦ by
    have hx_lb : -‖h‖ ≤ h x := h.neg_norm_le_apply x
    have hw_lb : m ≤ w₀ x := hle_w₀ x
    simp only [ContinuousMap.add_apply]
    linarith
  have hw_ne : ∀ x : Icc (0 : ℝ) 1, (w₀ + h) x ≠ 0 := fun x ↦
    ((half_pos hm).trans_le (hw_pos x)).ne'
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))).mpr fun x ↦ ?_
  have hval : (invContMap (w₀ + h) - invContMap w₀ - L h) x =
      (h x) ^ 2 / ((w₀ x) ^ 2 * ((w₀ + h) x)) := by
    have hL : (L h) x = -(w₀ x)⁻¹ ^ 2 * h x := by
      change ((-(ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, ℝ)
        (invContMap w₀ * invContMap w₀))) h) x = _
      simp only [neg_apply, ContinuousMap.neg_apply,
        ContinuousLinearMap.mul_apply', ContinuousMap.mul_apply,
        invContMap_apply_of_ne_zero hw₀_ne]
      ring
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply,
      invContMap_apply_of_ne_zero hw_ne, invContMap_apply_of_ne_zero hw₀_ne, hL]
    have h1 : w₀ x ≠ 0 := hw₀_ne x
    have h2 : (w₀ + h) x ≠ 0 := hw_ne x
    simp only [ContinuousMap.add_apply] at h2 ⊢
    field_simp [h1, h2]
    ring
  rw [hval, Real.norm_eq_abs, abs_div, abs_pow]
  have hden_pos : 0 < m ^ 2 * (m / 2) := by positivity
  have hden_le : m ^ 2 * (m / 2) ≤ |w₀ x ^ 2 * (w₀ + h) x| := by
    rw [abs_of_pos (mul_pos (sq_pos_of_pos (hw₀ x)) ((half_pos hm).trans_le (hw_pos x)))]
    exact mul_le_mul (pow_le_pow_left₀ hm.le (hle_w₀ x) 2) (hw_pos x) (half_pos hm).le
      (sq_nonneg _)
  have hnum_le : |h x| ^ 2 ≤ ‖h‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm x)) 2
  calc |h x| ^ 2 / |w₀ x ^ 2 * (w₀ + h) x|
      ≤ ‖h‖ ^ 2 / (m ^ 2 * (m / 2)) := div_le_div₀ (sq_nonneg _) hnum_le hden_pos hden_le
    _ = (K * ‖h‖) * ‖h‖ := by
        simp only [K]
        field_simp [hm.ne']
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        exact (le_div_iff₀' hK).mp hh_cK

/-- Fréchet differentiability of `coleTransform` at every `v ∈ posH1Set`. -/
theorem differentiableAt_coleTransform {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    DifferentiableAt ℝ coleTransform v := by
  let Φ : H1UnitInterval → L2UnitInterval :=
    fun w ↦ mulContL2 ((-2 : ℝ) • invContMap (evalH1 w)) (TauCeti.W1p.gradientL w)
  have hΦ_diff : DifferentiableAt ℝ Φ v := by
    have hinv : DifferentiableAt ℝ (fun w ↦ invContMap (evalH1 w)) v :=
      (differentiableAt_invContMap_of_pos hv).comp v evalH1.differentiableAt
    exact (mulContL2.differentiableAt.comp v (hinv.const_smul (-2 : ℝ))).clm_apply
      TauCeti.W1p.gradientL.differentiableAt
  refine hΦ_diff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posH1Set.mem_nhds hv] with w hw
  apply Lp.ext
  have hw_ne : ∀ x : Icc (0 : ℝ) 1, evalH1 w x ≠ 0 := fun x ↦ (hw x).ne'
  filter_upwards [coeFn_coleTransform_of_mem_posH1Set hw,
    coeFn_mulContL2 ((-2 : ℝ) • invContMap (evalH1 w)) (TauCeti.W1p.gradientL w)] with t hc hm
  rw [hc, coleRaw_def, hm, ContinuousMap.smul_apply, smul_eq_mul,
    invContMap_apply_of_ne_zero hw_ne, TauCeti.W1p.gradientL_apply, div_eq_mul_inv]
  ring

/-- Fréchet differentiability of `coleTransform` on the open positive cone `posH1Set`. -/
theorem differentiableOn_coleTransform : DifferentiableOn ℝ coleTransform posH1Set :=
  fun _ hv ↦ (differentiableAt_coleTransform hv).differentiableWithinAt

/-- Continuity of `coleTransform` at every `v ∈ posH1Set`. -/
theorem continuousAt_coleTransform {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    ContinuousAt coleTransform v :=
  (differentiableAt_coleTransform hv).continuousAt

/-- Continuity of `coleTransform` on `posH1Set`. -/
theorem continuousOn_coleTransform : ContinuousOn coleTransform posH1Set :=
  fun _ hv ↦ (continuousAt_coleTransform hv).continuousWithinAt

/-- Continuity of `coleFromUnitMean : UnitMeanPosH1 → L2UnitInterval`. -/
theorem continuous_coleFromUnitMean : Continuous coleFromUnitMean :=
  continuousOn_coleTransform.comp_continuous continuous_subtype_val fun v ↦ v.property.1

/-- Topological homeomorphism `L2UnitInterval ≃ₜ UnitMeanPosH1` given by the Hopf transform
`hopfToUnitMean` and its inverse Cole transform `coleFromUnitMean`. -/
def hopfHomeomorph : L2UnitInterval ≃ₜ UnitMeanPosH1 where
  toEquiv := hopfEquiv
  continuous_toFun := continuous_hopfToUnitMean
  continuous_invFun := continuous_coleFromUnitMean

/-- Forward evaluation of `hopfHomeomorph`. -/
@[simp, grind =]
theorem hopfHomeomorph_apply (u : L2UnitInterval) :
    hopfHomeomorph u = hopfToUnitMean u := rfl

/-- Inverse evaluation of `hopfHomeomorph`. -/
@[simp, grind =]
theorem hopfHomeomorph_symm_apply (v : UnitMeanPosH1) :
    hopfHomeomorph.symm v = coleFromUnitMean v := rfl

/-- The underlying `Equiv` of `hopfHomeomorph` is `hopfEquiv`. -/
theorem hopfHomeomorph_toEquiv : hopfHomeomorph.toEquiv = hopfEquiv := rfl

end Differentiability

/-! ### 5. Scaling Invariance and Converse Proportionality -/

section ScalingInvariance

/-- Scaling invariance `coleTransform (δ • v) = coleTransform v` for any `δ ≠ 0` and any
`v : H1UnitInterval` whose continuous representative has no zeros on `[0, 1]`. -/
theorem coleTransform_smul_of_forall_evalH1_ne_zero {δ : ℝ} (hδ : δ ≠ 0) {v : H1UnitInterval}
    (hv : ∀ x : Icc (0 : ℝ) 1, evalH1 v x ≠ 0) :
    coleTransform (δ • v) = coleTransform v := by
  have hδv : ∀ x : Icc (0 : ℝ) 1, evalH1 (δ • v) x ≠ 0 := fun x ↦ by
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero hδ (hv x)
  apply Lp.ext
  have hg : (TauCeti.W1p.gradient (δ • v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      δ • (TauCeti.W1p.gradient v : ℝ → ℝ) := by
    simpa only [← TauCeti.W1p.gradientL_apply, map_smul, coe_unitOpenInterval] using
      Lp.coeFn_smul δ (TauCeti.W1p.gradient v)
  filter_upwards [coeFn_coleTransform_of_forall_evalH1_ne_zero hδv,
    coeFn_coleTransform_of_forall_evalH1_ne_zero hv, hg] with t hc1 hc2 hgt
  rw [hc1, hc2, coleRaw_def, coleRaw_def, hgt, Pi.smul_apply, smul_eq_mul, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul]
  have hne : evalH1 v (Set.projIcc 0 1 zero_le_one t) ≠ 0 := hv _
  field_simp [hδ, hne]

/-- Scaling invariance `coleTransform (δ • v) = coleTransform v` for every nonzero scalar `δ ≠ 0`
and `v ∈ posH1Set`. -/
theorem coleTransform_smul {δ : ℝ} (hδ : δ ≠ 0) {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    coleTransform (δ • v) = coleTransform v :=
  coleTransform_smul_of_forall_evalH1_ne_zero hδ fun x ↦ (hv x).ne'

/-- Positive-scalar specialization of `coleTransform_smul` for `0 < δ` and `v ∈ posH1Set`. -/
theorem coleTransform_smul_of_pos {δ : ℝ} (hδ : 0 < δ) {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    coleTransform (δ • v) = coleTransform v :=
  coleTransform_smul hδ.ne' hv

/-- Converse to scaling invariance: if `v₁, v₂ ∈ posH1Set` satisfy
`coleTransform v₁ = coleTransform v₂`, then `spatialMean v₁ • v₂ = spatialMean v₂ • v₁`. -/
theorem smul_eq_smul_of_coleTransform_eq {v₁ v₂ : H1UnitInterval}
    (hv₁ : v₁ ∈ posH1Set) (hv₂ : v₂ ∈ posH1Set) (hC : coleTransform v₁ = coleTransform v₂) :
    spatialMean v₁ • v₂ = spatialMean v₂ • v₁ := by
  have h1 := hopfTransform_coleTransform_of_mem_posH1Set hv₁
  have h2 := hopfTransform_coleTransform_of_mem_posH1Set hv₂
  rw [hC, h2] at h1
  have hm₁ : spatialMean v₁ ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv₁).ne'
  have hm₂ : spatialMean v₂ ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv₂).ne'
  have h3 := congrArg (fun w : H1UnitInterval ↦ (spatialMean v₁ * spatialMean v₂) • w) h1
  simp only [smul_smul] at h3
  have hc₁ : (spatialMean v₁ * spatialMean v₂) * (spatialMean v₁)⁻¹ = spatialMean v₂ := by
    field_simp [hm₁]
  have hc₂ : (spatialMean v₁ * spatialMean v₂) * (spatialMean v₂)⁻¹ = spatialMean v₁ := by
    field_simp [hm₂]
  rw [hc₁, hc₂] at h3
  exact h3

/-- Pointwise proportionality `spatialMean v₁ * evalH1 v₂ x = spatialMean v₂ * evalH1 v₁ x` on
`[0, 1]` whenever `v₁, v₂ ∈ posH1Set` have equal Cole transforms. -/
theorem evalH1_mul_spatialMean_eq_of_coleTransform_eq {v₁ v₂ : H1UnitInterval}
    (hv₁ : v₁ ∈ posH1Set) (hv₂ : v₂ ∈ posH1Set) (hC : coleTransform v₁ = coleTransform v₂)
    (x : Icc (0 : ℝ) 1) :
    spatialMean v₁ * evalH1 v₂ x = spatialMean v₂ * evalH1 v₁ x := by
  have h := congrArg (fun w : H1UnitInterval ↦ evalH1 w x)
    (smul_eq_smul_of_coleTransform_eq hv₁ hv₂ hC)
  simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using h

/-- Spatial constancy of the ratio `evalH1 v₁ x / evalH1 v₂ x = spatialMean v₁ / spatialMean v₂`
across all `x ∈ [0, 1]` whenever `v₁, v₂ ∈ posH1Set` have equal Cole transforms. -/
theorem evalH1_div_eq_spatialMean_div_of_coleTransform_eq {v₁ v₂ : H1UnitInterval}
    (hv₁ : v₁ ∈ posH1Set) (hv₂ : v₂ ∈ posH1Set) (hC : coleTransform v₁ = coleTransform v₂)
    (x : Icc (0 : ℝ) 1) :
    evalH1 v₁ x / evalH1 v₂ x = spatialMean v₁ / spatialMean v₂ := by
  have hv₂x : evalH1 v₂ x ≠ 0 := (hv₂ x).ne'
  have hm₂ : spatialMean v₂ ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv₂).ne'
  rw [div_eq_div_iff hv₂x hm₂]
  linarith [evalH1_mul_spatialMean_eq_of_coleTransform_eq hv₁ hv₂ hC x]

end ScalingInvariance

/-! ### 6. Classical Smoothness Preservation -/

section ClassicalSmoothness

/-- Pointwise classical Cole operator $f \mapsto -2\,f'_{|[0,1]}(x) / f(x)$ on `[0, 1]`. -/
def classicalCole (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * derivWithin f (Icc (0 : ℝ) 1) x / f x

/-- Unfolding identity for `classicalCole`. -/
theorem classicalCole_def (f : ℝ → ℝ) :
    classicalCole f = fun x ↦ -2 * derivWithin f (Icc (0 : ℝ) 1) x / f x := rfl

@[simp, grind =]
theorem classicalCole_apply (f : ℝ → ℝ) (x : ℝ) :
    classicalCole f x = -2 * derivWithin f (Icc (0 : ℝ) 1) x / f x := rfl

/-- At interior points `x ∈ (0, 1)`, `classicalCole f x = -2 * deriv f x / f x`. -/
theorem classicalCole_eq_of_mem_Ioo (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    classicalCole f x = -2 * deriv f x / f x := by
  rw [classicalCole_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Classical finite-order regularity preservation: if `f` is `C^{s+1}` and nonvanishing on
`[0, 1]`, then `classicalCole f` is `C^s` on `[0, 1]`. -/
theorem contDiffOn_classicalCole {s : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((s + 1 : ℕ) : ℕ∞ω) f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) :
    ContDiffOn ℝ (s : ℕ∞ω) (classicalCole f) (Icc (0 : ℝ) 1) :=
  (contDiffOn_const.mul (hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast))).div
    (hf.of_le (by norm_cast; omega)) hne

/-- Classical smooth regularity preservation: if `f` is `C^∞` and nonvanishing on `[0, 1]`, then
`classicalCole f` is `C^∞` on `[0, 1]`. -/
theorem contDiffOn_infty_classicalCole {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) :
    ContDiffOn ℝ ∞ (classicalCole f) (Icc (0 : ℝ) 1) :=
  (contDiffOn_const.mul (hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))).div hf hne

/-- Continuity of `classicalCole f` on `[0, 1]` whenever `f` is `C¹` and nonvanishing on
`[0, 1]`. -/
theorem continuousOn_classicalCole {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) :
    ContinuousOn (classicalCole f) (Icc (0 : ℝ) 1) := by
  simpa using contDiffOn_classicalCole (s := 0) (by simpa using hf) hne

private lemma hasWeakFDerivOn_h1OfContDiffOn_one_aux (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    TauCeti.HasWeakFDerivOn volume unitOpenInterval
      (l2OfContinuousOn f hf.continuousOn)
      (fun x ↦ innerSL ℝ
        (l2OfContinuousOn (derivWithin f (Icc (0 : ℝ) 1))
          (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl) x)) := by
  have hdf : ContinuousOn (derivWithin f (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hw : TauCeti.HasWeakLineDerivOn volume unitOpenInterval f
      (derivWithin f (Icc (0 : ℝ) 1)) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hf.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hdf.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdiff : DifferentiableAt ℝ f x :=
      ((hf x (Ioo_subset_Icc_self hx)).contDiffAt hnhds).differentiableAt one_ne_zero
    rw [derivWithin_of_mem_nhds hnhds]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  have hv := hw.smul_direction v
  simp only [smul_eq_mul, mul_one] at hv
  refine (hv.congr_ae (coeFn_l2OfContinuousOn f hf.continuousOn).symm).congr_ae_deriv ?_
  filter_upwards [coeFn_l2OfContinuousOn (derivWithin f (Icc (0 : ℝ) 1)) hdf] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

/-- Canonical `H¹(0, 1)` lift of a function `f : ℝ → ℝ` that is `C¹` on `[0, 1]`. -/
def h1OfContDiffOn_one (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) : H1UnitInterval :=
  TauCeti.W1p.mk (l2OfContinuousOn f hf.continuousOn)
    (l2OfContinuousOn (derivWithin f (Icc (0 : ℝ) 1))
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    (by exact hasWeakFDerivOn_h1OfContDiffOn_one_aux f hf)

/-- Almost everywhere on `(0, 1)`, the value of `h1OfContDiffOn_one f hf` agrees with `f`. -/
theorem value_h1OfContDiffOn_one_ae_eq (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    (TauCeti.W1p.value (h1OfContDiffOn_one f hf) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] f := by
  rw [h1OfContDiffOn_one, TauCeti.W1p.value_mk]
  exact coeFn_l2OfContinuousOn f hf.continuousOn

/-- Almost everywhere on `(0, 1)`, the weak gradient of `h1OfContDiffOn_one f hf` agrees with
`derivWithin f (Icc 0 1)`. -/
theorem gradient_h1OfContDiffOn_one_ae_eq (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    (TauCeti.W1p.gradient (h1OfContDiffOn_one f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      derivWithin f (Icc (0 : ℝ) 1) := by
  rw [h1OfContDiffOn_one, TauCeti.W1p.gradient_mk]
  exact coeFn_l2OfContinuousOn _ _

/-- Pointwise evaluation of the continuous representative of `h1OfContDiffOn_one f hf`. -/
@[simp, grind =]
theorem evalH1_h1OfContDiffOn_one (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (x : Icc (0 : ℝ) 1) :
    evalH1 (h1OfContDiffOn_one f hf) x = f x.val :=
  evalH1_eq_of_continuousOn (h1OfContDiffOn_one f hf) hf.continuousOn
    (value_h1OfContDiffOn_one_ae_eq f hf) x

/-- Spatial mean of `h1OfContDiffOn_one f hf` as the interval integral `∫ x in 0..1, f x`. -/
@[simp, grind =]
theorem spatialMean_h1OfContDiffOn_one (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    spatialMean (h1OfContDiffOn_one f hf) = ∫ x in (0 : ℝ)..1, f x := by
  rw [spatialMean_eq_intervalIntegral_evalH1]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [evalH1_h1OfContDiffOn_one, Set.projIcc_of_mem zero_le_one hx]

/-- Whenever `f` is `C¹` and strictly positive on `[0, 1]`, `h1OfContDiffOn_one f hf` belongs to
`posH1Set`. -/
theorem h1OfContDiffOn_one_mem_posH1Set {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) :
    h1OfContDiffOn_one f hf ∈ posH1Set := fun x ↦ by
  rw [evalH1_h1OfContDiffOn_one]
  exact hpos x.val x.property

/-- On any nonvanishing `C¹([0, 1])` profile `f`, `coleTransform (h1OfContDiffOn_one f hf)` equals
the `L²(0, 1)` class of `classicalCole f`. -/
theorem coleTransform_h1OfContDiffOn_one {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) :
    coleTransform (h1OfContDiffOn_one f hf) =
      l2OfContinuousOn (classicalCole f) (continuousOn_classicalCole hf hne) := by
  have hv_ne : ∀ x : Icc (0 : ℝ) 1, evalH1 (h1OfContDiffOn_one f hf) x ≠ 0 := fun x ↦ by
    rw [evalH1_h1OfContDiffOn_one]
    exact hne x.val x.property
  apply Lp.ext
  filter_upwards [coeFn_coleTransform_of_forall_evalH1_ne_zero hv_ne,
    gradient_h1OfContDiffOn_one_ae_eq f hf,
    coeFn_l2OfContinuousOn (classicalCole f) (continuousOn_classicalCole hf hne),
    ae_restrict_mem measurableSet_Ioo] with x hc hg hl hx
  rw [hc, coleRaw_def, hg, evalH1_h1OfContDiffOn_one,
    Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx), hl, classicalCole_apply]

/-- Normalized steady-state specialization: for any strictly positive `C¹([0, 1])` profile `f`,
`coleTransform` of the unit-mean normalization `(spatialMean v)⁻¹ • v` agrees with the `L²(0, 1)`
class of `classicalCole f`. -/
theorem coleTransform_inv_spatialMean_smul_h1OfContDiffOn_one {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) :
    coleTransform
        ((spatialMean (h1OfContDiffOn_one f hf))⁻¹ • h1OfContDiffOn_one f hf) =
      l2OfContinuousOn (classicalCole f)
        (continuousOn_classicalCole hf fun x hx ↦ (hpos x hx).ne') := by
  have hv : h1OfContDiffOn_one f hf ∈ posH1Set := h1OfContDiffOn_one_mem_posH1Set hf hpos
  have hm : spatialMean (h1OfContDiffOn_one f hf) ≠ 0 :=
    (spatialMean_pos_of_mem_posH1Set hv).ne'
  rw [coleTransform_smul (inv_ne_zero hm) hv]
  exact coleTransform_h1OfContDiffOn_one hf fun x hx ↦ (hpos x hx).ne'

end ClassicalSmoothness

end Papers.arxiv_2110_11119
