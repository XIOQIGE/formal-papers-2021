module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.SingularIntegralRigidity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Planar
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Disk Integral Operators and Calderón–Zygmund Beurling Operators

This module formalizes the unit-disk Green's function, Poisson boundary extension operator
$\mathcal{P}$, Green-derivative operator $\mathcal{K}$, planar Calderón–Zygmund Beurling
operator $K$, and disk Beurling operators $\mathcal{K}_z$ and $\mathcal{K}_{\overline{z}}$.
(Carathéodory boundary homeomorphism, conformal pullback, and the perturbation recursion are in
`Papers.arxiv-2105.13063.PerturbationRecursion`.)

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `unitDisk`: open unit disk `Metric.ball (0 : ℂ) 1` as `Opens ℂ`.
* `unitDiskGreen`: Green's function
  $G(\zeta, z) = \frac{2}{\pi} \log \left|\frac{\zeta - z}{1 - \zeta \overline{z}}\right|$.
* `diskCauchyKernel`: kernel
  $(\zeta - z)^{-1} + \overline{z}(1 - \zeta \overline{z})^{-1}$.
* `diskPoissonOp`: Poisson boundary extension operator $\mathcal{P}$.
* `diskPoissonOp_erratum_one_zero`: witness that omitting $i^{-1}$
  in `\eqref{ind-oper-2}` yields $i \ne 1$ on $\varphi = 1$ at $z = 0$.
* `diskGreenDerivOp`: Green-derivative operator $\mathcal{K}$.
* `calderonZygmundBeurlingOp`: planar Calderón–Zygmund Beurling
  operator $K = -\mathrm{Beurling}$ on $L^p(\mathbb{C})$ (`1 < p < ∞`), with `‖K‖₂ = 1` and
  agreement with `singularIntegralPV` on $C^\infty_c$.
* `diskBeurlingZOp`, `diskBeurlingConjOp`: disk operators $\mathcal{K}_z$ on $L^p(\mathbb{D})$
  and $\mathcal{K}_{\overline{z}}$.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): `\eqref{Green-func}`,
`\eqref{ind-oper}`, `\eqref{ind-oper-2}`, `\eqref{der-oper}`, `\eqref{der-oper-2}`,
`\eqref{polar-oper}`.

## Formalization Notes

In `main.tex` line 238 (`\eqref{ind-oper-2}`), the prefactor for $\mathcal{P}[\varphi(z)]$ is
printed as $\frac{1}{2\pi}$ instead of $\frac{1}{2\pi i}$ obtained from substituting
$\partial_\zeta G(\zeta, z)$ into `\eqref{ind-oper}`. We formalize the corrected prefactor
$(2\pi i)^{-1}$ in `diskPoissonOp` and record the discrepancy on $\varphi = 1, z = 0$ in
`diskPoissonOp_erratum_one_zero`. Note also that `diskGreenDerivOp_eq_cauchyTransform_sub`
requires local integrability of $(\zeta - z)^{-1} \varphi(\zeta)$ on `ball 0 1` at `z ≠ 0`
(automatically satisfied for `φ ∈ L^p(B_1)` with `p > 2` and for almost every `z` when
`φ ∈ L^1(B_1)`), because Lean's Bochner integral defaults to `0` on non-integrable summands.
-/

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Real Topology

noncomputable section

@[expose] public section

namespace Papers.arxiv_2105_13063

/-! ### Unit disk, Green's function, and kernels -/

/-- The open unit disk `𝔻 = {z ∈ ℂ | ‖z‖ < 1}` as a `TopologicalSpace.Opens ℂ`. -/
def unitDisk : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Defining formula for `unitDisk`. -/
theorem unitDisk_def : (unitDisk : Set ℂ) = Metric.ball 0 1 := rfl

/-- Membership in `unitDisk` characterizes `‖z‖ < 1`. -/
@[simp] theorem mem_unitDisk_iff (z : ℂ) : z ∈ unitDisk ↔ ‖z‖ < 1 := by simp [unitDisk]

/-- The Dirichlet Green's function of the unit disk for $\partial \overline{\partial} = \Delta/4$:
$G(\zeta, z) = \frac{2}{\pi} \log \left|\frac{\zeta - z}{1 - \zeta \overline{z}}\right|$. -/
def unitDiskGreen (ζ z : ℂ) : ℝ :=
  (2 / Real.pi) * Real.log ‖(ζ - z) / (1 - ζ * starRingEnd ℂ z)‖

/-- Defining formula for `unitDiskGreen`. -/
theorem unitDiskGreen_def (ζ z : ℂ) :
    unitDiskGreen ζ z = (2 / Real.pi) * Real.log ‖(ζ - z) / (1 - ζ * starRingEnd ℂ z)‖ := rfl

/-- Away from `ζ = z` and `1 - ζ * conj z = 0`, `unitDiskGreen` equals
`-4 * TauCeti.planarGreenKernel ζ z`. -/
theorem unitDiskGreen_eq_neg_four_mul_planarGreenKernel {ζ z : ℂ}
    (hζz : ζ ≠ z) (hden : 1 - ζ * starRingEnd ℂ z ≠ 0) :
    unitDiskGreen ζ z = -4 * TauCeti.planarGreenKernel ζ z := by
  rw [unitDiskGreen_def, norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζz))
      (norm_ne_zero_iff.mpr hden), TauCeti.planarGreenKernel_def,
    TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def, norm_sub_rev z ζ,
    show ‖1 - starRingEnd ℂ ζ * z‖ = ‖1 - ζ * starRingEnd ℂ z‖ by
      rw [Complex.norm_one_sub_conj_mul_comm, mul_comm]]
  field_simp [Real.pi_ne_zero]; ring

/-- The unit-disk Green's function vanishes on the unit circle `‖ζ‖ = 1` for `‖z‖ < 1`. -/
@[simp] theorem unitDiskGreen_eq_zero_of_norm_eq_one {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) :
    unitDiskGreen ζ z = 0 := by
  have hden : 1 - ζ * starRingEnd ℂ z ≠ 0 := by
    rw [mul_comm]; exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ.le hz
  have hsym : TauCeti.planarGreenKernel ζ z = TauCeti.planarGreenKernel z ζ := by
    rw [TauCeti.planarGreenKernel_def, TauCeti.planarGreenKernel_def,
      TauCeti.planarNewtonianKernel_sub_comm z ζ]
    congr 1; exact TauCeti.planarNewtonianKernel_eq_of_norm_eq
      (Complex.norm_one_sub_conj_mul_comm z ζ)
  rw [unitDiskGreen_eq_neg_four_mul_planarGreenKernel (fun h ↦ by linarith [h ▸ hζ]) hden, hsym,
    TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one hζ, mul_zero]

/-- The Green-derivative kernel `(\zeta - z)^{-1} + \overline{z} / (1 - \zeta \overline{z})`,
equal to $\pi \partial_\zeta G(\zeta, z)$. -/
def diskCauchyKernel (ζ z : ℂ) : ℂ :=
  (ζ - z)⁻¹ + starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)

/-- Defining formula for `diskCauchyKernel`. -/
theorem diskCauchyKernel_def (ζ z : ℂ) :
    diskCauchyKernel ζ z = (ζ - z)⁻¹ + starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z) := rfl

/-- On the boundary circle `‖z‖ = 1`, `diskCauchyKernel ζ z` vanishes for every `‖ζ‖ < 1`. -/
@[simp] theorem diskCauchyKernel_eq_zero_of_norm_eq_one {ζ z : ℂ} (hz : ‖z‖ = 1) (hζ : ‖ζ‖ < 1) :
    diskCauchyKernel ζ z = 0 := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hζ]
  have hden : 1 - ζ * starRingEnd ℂ z ≠ 0 := fun h ↦ by
    have h1 : ‖(1 : ℂ)‖ = ‖ζ * starRingEnd ℂ z‖ := by rw [sub_eq_zero.mp h]
    rw [norm_one, norm_mul, Complex.norm_conj, hz, mul_one] at h1; linarith
  have hterm : starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z) = -(ζ - z)⁻¹ := by
    apply (div_eq_iff hden).mpr
    have hrel : z * (1 - ζ * starRingEnd ℂ z) = -(ζ - z) := by
      calc z * (1 - ζ * starRingEnd ℂ z) = z - ζ * (z * starRingEnd ℂ z) := by ring
        _ = -(ζ - z) := by rw [hmul, mul_one]; ring
    calc starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right hmul
      _ = -(ζ - z)⁻¹ * (-(ζ - z) / z) := by field_simp [hζz, hz0]
      _ = -(ζ - z)⁻¹ * (1 - ζ * starRingEnd ℂ z) := by
          congr 1; exact ((eq_div_iff hz0).mpr (by rw [mul_comm]; exact hrel)).symm
  rw [diskCauchyKernel_def, hterm, add_neg_cancel]

private lemma wirtingerDeriv_ofReal_log_norm {g : ℂ → ℂ} {ζ : ℂ}
    (hg : DifferentiableAt ℂ g ζ) (hg0 : g ζ ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (Real.log ‖g w‖ : ℂ)) ζ 1 =
      (2 : ℂ)⁻¹ * (deriv g ζ / g ζ) := by
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp ζ
    ((TauCeti.hasFDerivAt_log_norm_of_ne hg0).comp ζ (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ))
  have hfderiv : ∀ v : ℂ,
      fderiv ℝ (fun w ↦ (Real.log ‖g w‖ : ℂ)) ζ v = ((deriv g ζ / g ζ * v).re : ℂ) := by
    intro v
    have hfd : fderiv ℝ (fun w ↦ (Real.log ‖g w‖ : ℂ)) ζ =
        Complex.ofRealCLM.comp
          (((‖g ζ‖ ^ 2)⁻¹ • innerSL ℝ (g ζ)).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g ζ)).restrictScalars ℝ)) :=
      hcomp.fderiv
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    congr 1
    have hnormSq : (‖g ζ‖ ^ 2 : ℂ) = g ζ * starRingEnd ℂ (g ζ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj : starRingEnd ℂ (g ζ) ≠ 0 := by simp [hg0]
    have hdiv : deriv g ζ / g ζ * v =
        ((v * deriv g ζ) * starRingEnd ℂ (g ζ)) / (g ζ * starRingEnd ℂ (g ζ)) := by
      field_simp [hg0, hconj]
    rw [hdiv, ← hnormSq, div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    simp only [Complex.inner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [TauCeti.wirtingerDeriv_apply, show Complex.I • (1 : ℂ) = Complex.I by simp,
    hfderiv 1, hfderiv Complex.I]
  have hI : (deriv g ζ / g ζ * Complex.I).re = -(deriv g ζ / g ζ).im := by
    simp [Complex.mul_re]
  simp only [mul_one, hI, Complex.ofReal_neg, smul_eq_mul, mul_neg, sub_neg_eq_add]
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma differentiableAt_ofReal_log_norm {g : ℂ → ℂ} {ζ : ℂ}
    (hg : DifferentiableAt ℂ g ζ) (hg0 : g ζ ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (Real.log ‖g w‖ : ℂ)) ζ :=
  (Complex.ofRealCLM.hasFDerivAt.comp ζ
    ((TauCeti.hasFDerivAt_log_norm_of_ne hg0).comp (g := fun y : ℂ ↦ Real.log ‖y‖) ζ
      (hg.hasFDerivAt.restrictScalars ℝ))).differentiableAt

/-- Complex Wirtinger derivative of the unit-disk Green's function (`main.tex` lines 226--240):
`∂_ζ G(ζ, z) = π⁻¹ * diskCauchyKernel ζ z` away from `ζ = z` and `1 - ζ * conj z = 0`. -/
theorem wirtingerDeriv_unitDiskGreen_eq {ζ z : ℂ} (hζz : ζ ≠ z)
    (hden : 1 - ζ * starRingEnd ℂ z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ (unitDiskGreen w z : ℂ)) ζ 1 =
      (Real.pi : ℂ)⁻¹ * diskCauchyKernel ζ z := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - z) ζ :=
    differentiableAt_id.sub (differentiableAt_const z)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w * starRingEnd ℂ z) ζ :=
    (differentiableAt_const 1).sub (differentiableAt_id.mul (differentiableAt_const _))
  have h1_ne : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
  have hev : (fun w ↦ (unitDiskGreen w z : ℂ)) =ᶠ[𝓝 ζ]
      fun w ↦ ((2 / Real.pi : ℝ) : ℂ) *
        ((Real.log ‖w - z‖ : ℂ) - (Real.log ‖1 - w * starRingEnd ℂ z‖ : ℂ)) := by
    have hne1 : ∀ᶠ w in 𝓝 ζ, w - z ≠ 0 := h1.continuousAt.eventually_ne h1_ne
    have hne2 : ∀ᶠ w in 𝓝 ζ, 1 - w * starRingEnd ℂ z ≠ 0 := h2.continuousAt.eventually_ne hden
    filter_upwards [hne1, hne2] with w hw1 hw2
    simp only [unitDiskGreen_def, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hw1) (norm_ne_zero_iff.mpr hw2),
      Complex.ofReal_mul, Complex.ofReal_sub]
  rw [hev.wirtingerDeriv_eq]
  have hd1 := differentiableAt_ofReal_log_norm h1 h1_ne
  have hd2 := differentiableAt_ofReal_log_norm h2 hden
  have hconst : TauCeti.wirtingerDeriv (fun w ↦ ((2 / Real.pi : ℝ) : ℂ) *
      ((Real.log ‖w - z‖ : ℂ) - (Real.log ‖1 - w * starRingEnd ℂ z‖ : ℂ))) ζ 1 =
      ((2 / Real.pi : ℝ) : ℂ) *
        TauCeti.wirtingerDeriv ((fun w ↦ (Real.log ‖w - z‖ : ℂ)) -
          (fun w ↦ (Real.log ‖1 - w * starRingEnd ℂ z‖ : ℂ))) ζ 1 := by
    have hsmul := TauCeti.wirtingerDeriv_smul_apply
      (differentiableAt_const ((2 / Real.pi : ℝ) : ℂ)) (hd1.sub hd2) (1 : ℂ)
    have h0 : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ ((2 / Real.pi : ℝ) : ℂ)) ζ 1 = 0 := by
      simp
    have heq : (fun w ↦ ((2 / Real.pi : ℝ) : ℂ) *
        ((Real.log ‖w - z‖ : ℂ) - (Real.log ‖1 - w * starRingEnd ℂ z‖ : ℂ))) =
        fun y ↦ ((2 / Real.pi : ℝ) : ℂ) • ((fun w ↦ (Real.log ‖w - z‖ : ℂ)) -
          (fun w ↦ (Real.log ‖1 - w * starRingEnd ℂ z‖ : ℂ))) y := rfl
    rw [heq, hsmul, h0]
    simp
  rw [hconst, TauCeti.wirtingerDeriv_sub hd1 hd2, sub_apply,
    wirtingerDeriv_ofReal_log_norm h1 h1_ne, wirtingerDeriv_ofReal_log_norm h2 hden]
  have hderiv1 : deriv (fun w : ℂ ↦ w - z) ζ = 1 := by
    have h : HasDerivAt (fun w : ℂ ↦ w - z) (1 - 0) ζ :=
      (hasDerivAt_id ζ).sub (hasDerivAt_const ζ z)
    rw [sub_zero] at h
    exact h.deriv
  have hderiv2 : deriv (fun w : ℂ ↦ 1 - w * starRingEnd ℂ z) ζ = -starRingEnd ℂ z := by
    have h : HasDerivAt (fun w : ℂ ↦ 1 - w * starRingEnd ℂ z) (0 - 1 * starRingEnd ℂ z) ζ :=
      (hasDerivAt_const ζ (1 : ℂ)).sub ((hasDerivAt_id ζ).mul_const (starRingEnd ℂ z))
    rw [one_mul, zero_sub] at h
    exact h.deriv
  rw [hderiv1, hderiv2, diskCauchyKernel_def]
  push_cast
  ring

private lemma hasDerivAt_sub_inv_right {ζ z : ℂ} (hζz : ζ ≠ z) :
    HasDerivAt (fun w : ℂ ↦ (ζ - w)⁻¹) ((ζ - z)⁻¹ ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ ζ - w) (0 - 1) z :=
    (hasDerivAt_const z ζ).sub (hasDerivAt_id z)
  rw [zero_sub] at h1
  convert h1.inv (sub_ne_zero.mpr hζz) using 1
  rw [inv_pow]
  ring

private lemma hasFDerivAt_conj_div_one_sub_mul {ζ z : ℂ} (hden : 1 - ζ * starRingEnd ℂ z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ w / (1 - ζ * starRingEnd ℂ w))
      ((ContinuousLinearMap.toSpanSingleton ℂ ((1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2)).restrictScalars ℝ
        |>.comp Complex.conjCLE.toContinuousLinearMap) z := by
  set u₀ : ℂ := starRingEnd ℂ z
  have hnum : HasDerivAt (fun u : ℂ ↦ u) 1 u₀ := hasDerivAt_id u₀
  have hden_d : HasDerivAt (fun u : ℂ ↦ 1 - ζ * u) (0 - ζ * 1) u₀ :=
    (hasDerivAt_const u₀ (1 : ℂ)).sub ((hasDerivAt_id u₀).const_mul ζ)
  rw [mul_one, zero_sub] at hden_d
  have hquot : HasDerivAt (fun u : ℂ ↦ u / (1 - ζ * u)) ((1 - ζ * u₀)⁻¹ ^ 2) u₀ := by
    convert hnum.div hden_d hden using 1
    rw [inv_pow]
    field_simp [hden]
    ring
  exact (hquot.hasFDerivAt.restrictScalars ℝ).comp z Complex.conjCLE.hasFDerivAt

/-- Holomorphic `z`-derivative of `diskCauchyKernel ζ z`
(`main.tex` `\eqref{der-oper}`--`\eqref{der-oper-2}`):
`∂_z (π ∂_ζ G(ζ, z)) = (ζ - z)⁻¹ ^ 2`. -/
theorem wirtingerDeriv_diskCauchyKernel_eq {ζ z : ℂ} (hζz : ζ ≠ z)
    (hden : 1 - ζ * starRingEnd ℂ z ≠ 0) :
    TauCeti.wirtingerDeriv (fun w ↦ diskCauchyKernel ζ w) z 1 = (ζ - z)⁻¹ ^ 2 := by
  have hf1 := hasDerivAt_sub_inv_right hζz
  have hf2 := hasFDerivAt_conj_div_one_sub_mul hden
  have hsum : (fun w ↦ diskCauchyKernel ζ w) =
      (fun w : ℂ ↦ (ζ - w)⁻¹) +
        (fun w : ℂ ↦ starRingEnd ℂ w / (1 - ζ * starRingEnd ℂ w)) := rfl
  rw [hsum,
    TauCeti.wirtingerDeriv_add (hf1.differentiableAt.restrictScalars ℝ) hf2.differentiableAt,
    add_apply, hf1.differentiableAt.wirtingerDeriv_eq_fderiv, hf1.hasFDerivAt.fderiv]
  have hw2 : TauCeti.wirtingerDeriv
      (fun w : ℂ ↦ starRingEnd ℂ w / (1 - ζ * starRingEnd ℂ w)) z 1 = 0 := by
    rw [TauCeti.wirtingerDeriv_apply, hf2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_one, Complex.conj_I, smul_eq_mul, mul_one]
    have hI2 : Complex.I * (-Complex.I * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2) =
        (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by
      calc Complex.I * (-Complex.I * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2)
          = -(Complex.I * Complex.I) * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by ring
        _ = (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by rw [Complex.I_mul_I]; ring
    rw [hI2]
    ring
  rw [hw2]
  simp

/-- Antiholomorphic `z`-derivative of `diskCauchyKernel ζ z`
(`main.tex` `\eqref{der-oper}`--`\eqref{der-oper-2}`):
`∂̄_z (π ∂_ζ G(ζ, z)) = (1 - ζ * conj z)⁻¹ ^ 2`. -/
theorem conjWirtingerDeriv_diskCauchyKernel_eq {ζ z : ℂ} (hζz : ζ ≠ z)
    (hden : 1 - ζ * starRingEnd ℂ z ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun w ↦ diskCauchyKernel ζ w) z 1 =
      (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by
  have hf1 := hasDerivAt_sub_inv_right hζz
  have hf2 := hasFDerivAt_conj_div_one_sub_mul hden
  have hsum : (fun w ↦ diskCauchyKernel ζ w) =
      (fun w : ℂ ↦ (ζ - w)⁻¹) +
        (fun w : ℂ ↦ starRingEnd ℂ w / (1 - ζ * starRingEnd ℂ w)) := rfl
  rw [hsum,
    TauCeti.conjWirtingerDeriv_add (hf1.differentiableAt.restrictScalars ℝ) hf2.differentiableAt,
    add_apply, hf1.differentiableAt.conjWirtingerDeriv_eq_zero,
    zero_apply, zero_add, TauCeti.conjWirtingerDeriv_apply, hf2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, smul_eq_mul, mul_one]
  have hI2 : Complex.I * (-Complex.I * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2) =
      (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by
    calc Complex.I * (-Complex.I * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2)
        = -(Complex.I * Complex.I) * (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by ring
      _ = (1 - ζ * starRingEnd ℂ z)⁻¹ ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [hI2]
  ring

private lemma circleMap_mul_diskCauchyKernel_eq_poissonKernel {ζ z : ℂ}
    (hζ : ‖ζ‖ = 1) (hz : ‖z‖ < 1) : ζ * diskCauchyKernel ζ z = (poissonKernel 0 z ζ : ℂ) := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hz]
  have hden : 1 - ζ * starRingEnd ℂ z ≠ 0 := by
    rw [mul_comm]; exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ.le hz
  have hζconj : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  have hden_fac : (ζ - z) * (1 - ζ * starRingEnd ℂ z) = ζ * (‖ζ - z‖ ^ 2 : ℂ) := by
    rw [show (‖ζ - z‖ ^ 2 : ℂ) = (ζ - z) * starRingEnd ℂ (ζ - z) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
    calc (ζ - z) * (1 - ζ * starRingEnd ℂ z)
        = (ζ - z) * (ζ * starRingEnd ℂ ζ - ζ * starRingEnd ℂ z) := by rw [hζconj]
      _ = ζ * ((ζ - z) * starRingEnd ℂ (ζ - z)) := by simp only [map_sub]; ring
  have hznorm : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [diskCauchyKernel_def, poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]; push_cast
  calc ζ * ((ζ - z)⁻¹ + starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z))
      = (ζ * (1 - ζ * starRingEnd ℂ z) + ζ * starRingEnd ℂ z * (ζ - z)) /
          ((ζ - z) * (1 - ζ * starRingEnd ℂ z)) := by field_simp [hζz, hden]
    _ = (ζ * (1 - (‖z‖ : ℂ) ^ 2)) / (ζ * (‖ζ - z‖ : ℂ) ^ 2) := by
        rw [hden_fac]; congr 1
        calc ζ * (1 - ζ * starRingEnd ℂ z) + ζ * starRingEnd ℂ z * (ζ - z)
            = ζ * (1 - z * starRingEnd ℂ z) := by ring
          _ = ζ * (1 - (‖z‖ : ℂ) ^ 2) := by rw [hznorm]
    _ = (1 - (‖z‖ : ℂ) ^ 2) / (‖ζ - z‖ : ℂ) ^ 2 := mul_div_mul_left _ _ hζ0

/-! ### Poisson boundary extension operator $\mathcal{P}$ -/

/-- The Poisson boundary extension operator $\mathcal{P}$ on the unit circle (`\eqref{ind-oper}`,
`\eqref{ind-oper-2}` with corrected prefactor `(2πi)⁻¹`). -/
def diskPoissonOp (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then
    (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
          φ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ))
  else φ z

/-- Defining formula for `diskPoissonOp`. -/
theorem diskPoissonOp_def (φ : ℂ → ℂ) (z : ℂ) :
    diskPoissonOp φ z =
      if ‖z‖ < 1 then
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
              φ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ))
      else φ z := rfl

/-- Erratum witness for `\eqref{ind-oper-2}`: using `(2π)⁻¹` instead of `(2πi)⁻¹` gives
`I ≠ 1` on `φ = 1` at `z = 0`. -/
theorem diskPoissonOp_erratum_one_zero :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          diskCauchyKernel (Complex.exp (Complex.I * θ)) 0 * (1 : ℂ) *
            (Complex.I * Complex.exp (Complex.I * θ)) = Complex.I ∧
      Complex.I ≠ (1 : ℂ) := by
  have hint : ∀ θ : ℝ, diskCauchyKernel (Complex.exp (Complex.I * θ)) 0 * (1 : ℂ) *
      (Complex.I * Complex.exp (Complex.I * θ)) = Complex.I := fun θ ↦ by
    have hexp : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
    simp only [diskCauchyKernel_def, sub_zero, map_zero, zero_div, add_zero]; field_simp [hexp]
  simp_rw [hint, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  refine ⟨?_, by simp [Complex.ext_iff]⟩
  calc (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℝ) * Complex.I)
      = ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi : ℂ)) * Complex.I := by push_cast; ring
    _ = Complex.I := by rw [inv_mul_cancel₀ hpi, one_mul]

/-- On `ball 0 1`, for circle-integrable boundary data `φ`, `diskPoissonOp φ z` equals the
complex-valued planar Poisson integral `(P[Re φ](z) : ℂ) + i P[Im φ](z)`. -/
theorem diskPoissonOp_eq_complexPoissonIntegral {φ : ℂ → ℂ}
    (hφ : CircleIntegrable φ 0 1) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    diskPoissonOp φ z =
      (TauCeti.planarPoissonIntegral (fun w ↦ (φ w).re) 0 1 z : ℂ) +
        Complex.I * (TauCeti.planarPoissonIntegral (fun w ↦ (φ w).im) 0 1 z : ℂ) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hK : ContinuousOn (fun w ↦ (poissonKernel 0 z w : ℂ)) (sphere 0 |1|) :=
    Complex.continuous_ofReal.comp_continuousOn
      (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball (by simpa)))
  have hφK : CircleIntegrable (fun w ↦ poissonKernel 0 z w • φ w) 0 1 :=
    (hφ.continuousOn_smul hK).congr fun θ _ ↦ by simp [Complex.real_smul]
  have hint_eq : (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
          φ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ)) =
      Real.circleAverage (fun w ↦ poissonKernel 0 z w • φ w) 0 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
            φ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ)) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel 0 z (circleMap 0 1 θ) • φ (circleMap 0 1 θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) by simp [circleMap, mul_comm],
        Complex.real_smul, ← circleMap_mul_diskCauchyKernel_eq_poissonKernel (by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ) hz1]
      ring
    rw [hcongr, Real.circleAverage_def, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc]; congr 1; field_simp
  rw [diskPoissonOp_def]; split_ifs; rw [hint_eq]
  have hre_avg := (Complex.reCLM.circleAverage_comp_comm hφK).symm
  have him_avg := (Complex.imCLM.circleAverage_comp_comm hφK).symm
  rw [show (Complex.reCLM ∘ fun w ↦ poissonKernel 0 z w • φ w) =
      poissonKernel 0 z • fun w ↦ (φ w).re by ext w; simp [Complex.real_smul],
    ← TauCeti.planarPoissonIntegral_def] at hre_avg
  rw [show (Complex.imCLM ∘ fun w ↦ poissonKernel 0 z w • φ w) =
      poissonKernel 0 z • fun w ↦ (φ w).im by ext w; simp [Complex.real_smul],
    ← TauCeti.planarPoissonIntegral_def] at him_avg
  rw [← hre_avg, ← him_avg, mul_comm Complex.I]; exact (Complex.re_add_im _).symm

/-- Outside the open unit disk, `diskPoissonOp φ z` equals `φ z`. -/
theorem diskPoissonOp_of_one_le_norm (φ : ℂ → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    diskPoissonOp φ z = φ z := by
  by_cases hlt : ‖z‖ < 1
  · linarith
  · simp [diskPoissonOp_def, hlt]

/-- On the unit circle `sphere 0 1`, `diskPoissonOp φ` agrees with `φ`. -/
theorem diskPoissonOp_eqOn_sphere (φ : ℂ → ℂ) :
    Set.EqOn (diskPoissonOp φ) φ (Metric.sphere 0 1) := fun _ hz ↦
  diskPoissonOp_of_one_le_norm φ (mem_sphere_zero_iff_norm.mp hz).ge

/-- Boundary values agreeing on the unit circle give the same `diskPoissonOp` on
`closedBall 0 1`. -/
theorem diskPoissonOp_congr_sphere {φ₁ φ₂ : ℂ → ℂ} (h : Set.EqOn φ₁ φ₂ (Metric.sphere 0 1)) :
    Set.EqOn (diskPoissonOp φ₁) (diskPoissonOp φ₂) (Metric.closedBall 0 1) := by
  intro z hz
  by_cases hz1 : ‖z‖ < 1
  · rw [diskPoissonOp_def, diskPoissonOp_def]; split_ifs; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * θ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [h hexp]
  · have hz_eq : z ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp hz1)
    rw [diskPoissonOp_eqOn_sphere φ₁ hz_eq, diskPoissonOp_eqOn_sphere φ₂ hz_eq, h hz_eq]

/-- `diskPoissonOp` of the zero function is zero. -/
@[simp] theorem diskPoissonOp_zero (z : ℂ) : diskPoissonOp (fun _ ↦ 0) z = 0 := by
  simp [diskPoissonOp_def]

/-- `diskPoissonOp` commutes with complex scalar multiplication. -/
@[simp] theorem diskPoissonOp_smul (c : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    diskPoissonOp (c • φ) z = c • diskPoissonOp φ z := by
  by_cases hz : ‖z‖ < 1
  · rw [diskPoissonOp_def, diskPoissonOp_def]; split_ifs
    rw [show (fun θ : ℝ ↦ diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
          (c • φ) (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ))) =
        fun θ : ℝ ↦ c * (diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
          φ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ))) by
      ext θ; simp only [Pi.smul_apply, smul_eq_mul]; ring,
      intervalIntegral.integral_const_mul, smul_eq_mul]; ring
  · simp [diskPoissonOp_def, hz]

/-- `diskPoissonOp` preserves constant functions everywhere on `ℂ`. -/
@[simp]
theorem diskPoissonOp_const (c z : ℂ) : diskPoissonOp (fun _ ↦ c) z = c := by
  by_cases hz : ‖z‖ < 1
  · have hci : CircleIntegrable (fun _ : ℂ ↦ c) 0 1 := continuousOn_const.circleIntegrable'
    have hball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
    rw [diskPoissonOp_eq_complexPoissonIntegral hci hball,
      TauCeti.planarPoissonIntegral_const (by simpa using hball),
      TauCeti.planarPoissonIntegral_const (by simpa using hball), mul_comm Complex.I,
      Complex.re_add_im]
  · exact diskPoissonOp_of_one_le_norm _ (not_lt.mp hz)

/-- `diskPoissonOp` is additive on circle-integrable boundary data. -/
theorem diskPoissonOp_add {φ₁ φ₂ : ℂ → ℂ} (h₁ : CircleIntegrable φ₁ 0 1)
    (h₂ : CircleIntegrable φ₂ 0 1) (z : ℂ) :
    diskPoissonOp (φ₁ + φ₂) z = diskPoissonOp φ₁ z + diskPoissonOp φ₂ z := by
  by_cases hz : ‖z‖ < 1
  · have hK : ContinuousOn (fun w ↦ diskCauchyKernel w z) (sphere 0 |1|) :=
      (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ sub_ne_zero.mpr fun h ↦ by
        rw [h, mem_sphere_zero_iff_norm, abs_one] at hw; linarith).add
        (ContinuousOn.div continuousOn_const (by fun_prop) fun w hw ↦ by
          rw [mem_sphere_zero_iff_norm, abs_one] at hw; rw [mul_comm]
          exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le hz)
    have hint : ∀ {ψ : ℂ → ℂ}, CircleIntegrable ψ 0 1 →
        IntervalIntegrable (fun θ : ℝ ↦ diskCauchyKernel (Complex.exp (Complex.I * θ)) z *
          ψ (Complex.exp (Complex.I * θ)) * (Complex.I * Complex.exp (Complex.I * θ)))
          volume 0 (2 * Real.pi) := fun {ψ} hψ ↦ by
      refine (hψ.continuousOn_smul hK).out.congr_ae (ae_of_all _ fun θ ↦ ?_)
      simp only [deriv_circleMap, smul_eq_mul, Pi.mul_apply,
        show circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) by simp [circleMap, mul_comm]]
      ring
    rw [diskPoissonOp_def, diskPoissonOp_def, diskPoissonOp_def]; split_ifs
    rw [← mul_add, ← intervalIntegral.integral_add (hint h₁) (hint h₂)]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [Pi.add_apply]; ring
  · simp [diskPoissonOp_def, hz]

/-- The real part of `diskPoissonOp φ` is harmonic on `ball 0 1` for circle-integrable `φ`. -/
theorem harmonicOnNhd_re_diskPoissonOp {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    HarmonicOnNhd (fun z ↦ (diskPoissonOp φ z).re) (Metric.ball 0 1) := by
  have hre : CircleIntegrable (fun w ↦ (φ w).re) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hφ ⊢
    exact Complex.reCLM.integrable_comp hφ
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral hre
  intro z hz
  have hzsp : z ∈ (Metric.sphere (0 : ℂ) |1|)ᶜ := by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]; exact (mem_ball_zero_iff.mp hz).ne
  refine (harmonicAt_congr_nhds ?_).2 (hharm z hzsp)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [diskPoissonOp_eq_complexPoissonIntegral hφ hw]; simp

/-- The imaginary part of `diskPoissonOp φ` is harmonic on `ball 0 1` for circle-integrable
`φ`. -/
theorem harmonicOnNhd_im_diskPoissonOp {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    HarmonicOnNhd (fun z ↦ (diskPoissonOp φ z).im) (Metric.ball 0 1) := by
  have him : CircleIntegrable (fun w ↦ (φ w).im) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hφ ⊢
    exact Complex.imCLM.integrable_comp hφ
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral him
  intro z hz
  have hzsp : z ∈ (Metric.sphere (0 : ℂ) |1|)ᶜ := by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]; exact (mem_ball_zero_iff.mp hz).ne
  refine (harmonicAt_congr_nhds ?_).2 (hharm z hzsp)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [diskPoissonOp_eq_complexPoissonIntegral hφ hw]; simp

section Smoothness
open scoped ContDiff

/-- For circle-integrable `φ`, `diskPoissonOp φ` is smooth (`C^∞`) on the open unit disk. -/
theorem contDiffOn_ball_diskPoissonOp {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    ContDiffOn ℝ ∞ (diskPoissonOp φ) (Metric.ball 0 1) := by
  have hre : ContDiffOn ℝ ∞ (fun z ↦ (diskPoissonOp φ z).re) (Metric.ball 0 1) := fun z hz ↦
    ((_root_.HarmonicAt.analyticAt
      (harmonicOnNhd_re_diskPoissonOp hφ z hz)).contDiffAt.of_le le_top).contDiffWithinAt
  have him : ContDiffOn ℝ ∞ (fun z ↦ (diskPoissonOp φ z).im) (Metric.ball 0 1) := fun z hz ↦
    ((_root_.HarmonicAt.analyticAt
      (harmonicOnNhd_im_diskPoissonOp hφ z hz)).contDiffAt.of_le le_top).contDiffWithinAt
  rw [show diskPoissonOp φ = fun z ↦ Complex.ofRealCLM (diskPoissonOp φ z).re +
      Complex.I • Complex.ofRealCLM (diskPoissonOp φ z).im by
    ext z; simp [Complex.ofRealCLM_apply, smul_eq_mul, mul_comm Complex.I]]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).const_smul Complex.I)

end Smoothness

/-- For boundary data `φ` continuous on `sphere 0 1`, `diskPoissonOp φ` is continuous on the
closed unit disk `closedBall 0 1`. -/
theorem continuousOn_closedBall_diskPoissonOp {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (Metric.sphere 0 1)) :
    ContinuousOn (diskPoissonOp φ) (Metric.closedBall 0 1) := by
  have hφ_abs : ContinuousOn φ (Metric.sphere 0 |1|) := by rwa [abs_one]
  have hci : CircleIntegrable φ 0 1 := hφ_abs.circleIntegrable'
  have hball : ContinuousOn (diskPoissonOp φ) (Metric.ball 0 1) :=
    (contDiffOn_ball_diskPoissonOp hci).continuousOn
  have hre_c : ContinuousOn (fun w ↦ (φ w).re) (Metric.sphere 0 |1|) :=
    Complex.continuous_re.comp_continuousOn hφ_abs
  have him_c : ContinuousOn (fun w ↦ (φ w).im) (Metric.sphere 0 |1|) :=
    Complex.continuous_im.comp_continuousOn hφ_abs
  rw [← Metric.ball_union_sphere]; intro z hz
  rcases hz with hz | hz
  · exact (hball.continuousAt (isOpen_ball.mem_nhds hz)).continuousWithinAt
  · refine continuousWithinAt_union.2 ⟨?_, (hφ z hz).congr
        (fun w hw ↦ diskPoissonOp_eqOn_sphere φ hw) (diskPoissonOp_eqOn_sphere φ hz)⟩
    have ht1 := TauCeti.tendsto_planarPoissonIntegral hre_c (by simpa using hz)
    have ht2 := TauCeti.tendsto_planarPoissonIntegral him_c (by simpa using hz)
    have hlim : Tendsto (fun w ↦
          (TauCeti.planarPoissonIntegral (fun u ↦ (φ u).re) 0 1 w : ℂ) +
            Complex.I * (TauCeti.planarPoissonIntegral (fun u ↦ (φ u).im) 0 1 w : ℂ))
        (𝓝[Metric.ball 0 1] z) (𝓝 (φ z)) := by
      simpa [mul_comm Complex.I, Complex.re_add_im] using
        ((Complex.continuous_ofReal.tendsto _).comp ht1).add
          (((Complex.continuous_ofReal.tendsto _).comp ht2).const_mul Complex.I)
    rw [ContinuousWithinAt, diskPoissonOp_eqOn_sphere φ hz]
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw ↦
      (diskPoissonOp_eq_complexPoissonIntegral hci hw).symm)

/-! ### Green-derivative operator $\mathcal{K}$ -/

/-- The Green-derivative operator $\mathcal{K}$ on the unit disk:
$\mathcal{K}[\varphi](z) = \frac{1}{\pi} \int_{\mathbb{D}}
\left(\frac{1}{\zeta - z} + \frac{\overline{z}}{1 - \zeta \overline{z}}\right)
\varphi(\zeta)\, d\mu(\zeta)$. -/
def diskGreenDerivOp (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, diskCauchyKernel ζ z * φ ζ

/-- Defining formula for `diskGreenDerivOp`. -/
theorem diskGreenDerivOp_def (φ : ℂ → ℂ) (z : ℂ) :
    diskGreenDerivOp φ z =
      (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, diskCauchyKernel ζ z * φ ζ := rfl

/-- `diskGreenDerivOp` of the zero function is zero. -/
@[simp]
theorem diskGreenDerivOp_zero (z : ℂ) : diskGreenDerivOp (fun _ ↦ 0) z = 0 := by
  simp [diskGreenDerivOp_def]

/-- `diskGreenDerivOp` commutes with complex scalar multiplication. -/
@[simp]
theorem diskGreenDerivOp_smul (c : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    diskGreenDerivOp (c • φ) z = c • diskGreenDerivOp φ z := by
  rw [diskGreenDerivOp_def, diskGreenDerivOp_def]
  have heq : (fun ζ ↦ diskCauchyKernel ζ z * (c • φ) ζ) =
      fun ζ ↦ c * (diskCauchyKernel ζ z * φ ζ) := by
    ext ζ; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, integral_const_mul, smul_eq_mul]; ring

/-- On the unit circle `‖z‖ = 1`, `diskGreenDerivOp φ z = 0`. -/
@[simp]
theorem diskGreenDerivOp_eq_zero_of_norm_eq_one (φ : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    diskGreenDerivOp φ z = 0 := by
  rw [diskGreenDerivOp_def, setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ by
    rw [diskCauchyKernel_eq_zero_of_norm_eq_one hz (mem_ball_zero_iff.mp hζ), zero_mul], mul_zero]

/-- At `z = 0`, `diskGreenDerivOp φ 0 = -TauCeti.cauchyTransform ((ball 0 1).indicator φ) 0`. -/
theorem diskGreenDerivOp_zero_eq_neg_cauchyTransform (φ : ℂ → ℂ) :
    diskGreenDerivOp φ 0 = -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) 0 := by
  rw [diskGreenDerivOp_def, TauCeti.cauchyTransform_apply, smul_eq_mul, ← mul_neg]
  congr 1
  rw [show (fun ζ : ℂ ↦ (0 - ζ)⁻¹ • (Metric.ball (0 : ℂ) 1).indicator φ ζ) =
      (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ -(ζ⁻¹ * φ ζ)) by
    ext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1 <;> simp [Set.indicator, hζ],
    integral_indicator measurableSet_ball, integral_neg, neg_neg]
  exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by simp [diskCauchyKernel_def]

private lemma integrableOn_reflectedKernel_mul {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    IntegrableOn (fun ζ ↦ (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ)
      (Metric.ball (0 : ℂ) 1) := by
  have hcont : ContinuousOn (fun ζ ↦ starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z))
      (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun ζ hζ ↦ by
      rw [mul_comm]
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hζ) hz
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine (hφ.norm.const_mul C).mono'
    (((hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ζ (ball_subset_closedBall hζ)) (norm_nonneg _)

/-- For `z ≠ 0` in `closedBall 0 1`, assuming `φ` and `ζ ↦ (ζ - z)⁻¹ * φ ζ` are integrable on
`ball 0 1`, `diskGreenDerivOp φ z` decomposes as the difference of planar Cauchy transforms
`-T(1_{B_1} φ)(z) + T(1_{B_1} φ)(1 / conj z)`. -/
theorem diskGreenDerivOp_eq_cauchyTransform_sub {φ : ℂ → ℂ} {z : ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1))
    (hφ_sub : IntegrableOn (fun ζ ↦ (ζ - z)⁻¹ * φ ζ) (Metric.ball (0 : ℂ) 1))
    (hz0 : z ≠ 0) (hz1 : z ∈ Metric.closedBall (0 : ℂ) 1) :
    diskGreenDerivOp φ z =
      -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z +
        TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ)
          (1 / starRingEnd ℂ z) := by
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz1) with hz_eq | hz_lt
  · have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_eq]; norm_num
    rw [show 1 / starRingEnd ℂ z = z by
      rw [one_div, eq_inv_of_mul_eq_one_right hmul, inv_inv],
      neg_add_cancel, diskGreenDerivOp_eq_zero_of_norm_eq_one φ hz_eq]
  · have hconj : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr hz0
    have hT1 : -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z =
        (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, (ζ - z)⁻¹ * φ ζ := by
      rw [TauCeti.cauchyTransform_apply, smul_eq_mul, ← mul_neg]; congr 1
      rw [show (fun ζ : ℂ ↦ (z - ζ)⁻¹ • (Metric.ball (0 : ℂ) 1).indicator φ ζ) =
          (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ -((ζ - z)⁻¹ * φ ζ)) by
        ext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
        · simp only [Set.indicator_of_mem hζ, smul_eq_mul]; rw [← neg_sub ζ z, inv_neg, neg_mul]
        · simp [Set.indicator_of_notMem hζ],
        integral_indicator measurableSet_ball, integral_neg, neg_neg]
    have hT2 : TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ)
          (1 / starRingEnd ℂ z) =
        (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1,
          (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ := by
      rw [TauCeti.cauchyTransform_apply, smul_eq_mul]; congr 1
      rw [show (fun ζ : ℂ ↦
            (1 / starRingEnd ℂ z - ζ)⁻¹ • (Metric.ball (0 : ℂ) 1).indicator φ ζ) =
          (Metric.ball (0 : ℂ) 1).indicator
            (fun ζ ↦ (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ) by
        ext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
        · simp only [Set.indicator_of_mem hζ, smul_eq_mul]; congr 1; field_simp [hconj]
        · simp [Set.indicator_of_notMem hζ], integral_indicator measurableSet_ball]
    rw [diskGreenDerivOp_def, show (fun ζ ↦ diskCauchyKernel ζ z * φ ζ) =
        (fun ζ ↦ (ζ - z)⁻¹ * φ ζ + (starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)) * φ ζ) by
      ext ζ; simp only [diskCauchyKernel_def, add_mul],
      integral_add hφ_sub (integrableOn_reflectedKernel_mul hφ hz_lt), mul_add, hT1, hT2]

private lemma conjExponent_lt_two_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) :
    ENNReal.conjExponent p < 2 := by
  rw [ENNReal.conjExponent]
  by_cases htop : p = ⊤
  · subst htop; simp [show (1 : ℝ≥0∞) < 2 by norm_num]
  · have h1p : 1 < p - 1 := by
      have hp_real : 2 < p.toReal := by
        exact_mod_cast (ENNReal.toReal_lt_toReal (by simp) htop).2 hp
      rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.sub_ne_top htop),
        ENNReal.toReal_sub_of_le ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le) htop,
        ENNReal.toReal_one]
      linarith
    calc 1 + (p - 1)⁻¹ < 1 + 1 := ENNReal.add_lt_add_left (by simp) (ENNReal.inv_lt_one.2 h1p)
      _ = 2 := by norm_num

/-- For `φ ∈ L^p(ball 0 1)` with `2 < p` and `z ∈ closedBall 0 1`, `z ≠ 0`,
`diskGreenDerivOp φ z` equals `-T(1_{B_1} φ)(z) + T(1_{B_1} φ)(1 / conj z)`. -/
theorem diskGreenDerivOp_eq_cauchyTransform_sub_of_memLp {φ : ℂ → ℂ} {p : ℝ≥0∞} (hp : 2 < p)
    (hφ : MemLp φ p (volume.restrict (Metric.ball (0 : ℂ) 1))) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ∈ Metric.closedBall (0 : ℂ) 1) :
    diskGreenDerivOp φ z =
      -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z +
        TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) (1 / starRingEnd ℂ z) := by
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp.le
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) := ⟨by simp⟩
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have hint := TauCeti.integrable_sub_inv_smul_of_memLp (c := (0 : ℂ)) (r := 1)
    (conjExponent_lt_two_of_two_lt hp)
    ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hφ)
    (Set.support_indicator_subset.trans ball_subset_closedBall) z
  refine diskGreenDerivOp_eq_cauchyTransform_sub (hφ.integrable hp1)
    (hint.integrableOn.neg.congr_fun (fun ζ hζ ↦ by
      rw [Pi.neg_apply, Set.indicator_of_mem hζ, smul_eq_mul, ← neg_sub ζ z, inv_neg, neg_mul,
        neg_neg]) measurableSet_ball) hz0 hz1

/-- For `φ ∈ L¹(ball 0 1)`, `diskGreenDerivOp φ z` agrees almost everywhere on `closedBall 0 1`
(away from `z = 0`) with `-T(1_{B_1} φ)(z) + T(1_{B_1} φ)(1 / conj z)`. -/
theorem diskGreenDerivOp_ae_eq_cauchyTransform_sub {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) 1), z ≠ 0 →
      diskGreenDerivOp φ z =
        -TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) z +
          TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator φ) (1 / starRingEnd ℂ z) := by
  have hprod := TauCeti.integrable_prod_sub_inv_smul
    ((integrable_indicator_iff measurableSet_ball).mpr hφ)
    (s := Metric.closedBall (0 : ℂ) 1) measure_closedBall_lt_top.ne
  filter_upwards [ae_restrict_mem measurableSet_closedBall, hprod.prod_right_ae]
    with z hz1 hslice hz0
  exact diskGreenDerivOp_eq_cauchyTransform_sub hφ (hslice.integrableOn.neg.congr_fun
    (fun ζ hζ ↦ by rw [Pi.neg_apply, Set.indicator_of_mem hζ, smul_eq_mul, ← neg_sub ζ z,
      inv_neg, neg_mul, neg_neg]) measurableSet_ball) hz0 hz1

/-- For every `z ∈ closedBall 0 1`, `diskGreenDerivOp (fun _ ↦ 1) z = 0`. -/
theorem diskGreenDerivOp_one {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    diskGreenDerivOp (fun _ ↦ 1) z = 0 := by
  have hT : ∀ w : ℂ,
      TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1)) w =
        if ‖w‖ ≤ 1 then starRingEnd ℂ w else w⁻¹ := fun w ↦ by
    rw [TauCeti.cauchyTransform_apply, smul_eq_mul,
      show (fun ζ : ℂ ↦ (w - ζ)⁻¹ • (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ (1 : ℂ)) ζ) =
        (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ (w - ζ)⁻¹) by
      ext ζ; by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1 <;> simp [Set.indicator, hζ],
      integral_indicator measurableSet_ball]
    exact Complex.pi_inv_mul_integral_sub_inv_unit_ball w
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [diskGreenDerivOp_zero_eq_neg_cauchyTransform, hT 0]; simp
  · have hmem : MemLp (fun _ : ℂ ↦ (1 : ℂ)) (⊤ : ℝ≥0∞)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ by simp)
    rw [diskGreenDerivOp_eq_cauchyTransform_sub_of_memLp
      (by norm_num : (2 : ℝ≥0∞) < ⊤) hmem hz0 hz]
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [show TauCeti.cauchyTransform ((Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1)) z =
        starRingEnd ℂ z by rw [hT z]; split_ifs; rfl, hT (1 / starRingEnd ℂ z)]
    rcases eq_or_lt_of_le hz_le with hz_eq | hz_lt
    · have hnorm_inv : ‖1 / starRingEnd ℂ z‖ = 1 := by simp [one_div, norm_inv, hz_eq]
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_eq]; norm_num
      have hconj_z : starRingEnd ℂ (1 / starRingEnd ℂ z) = starRingEnd ℂ z := by
        rw [one_div, map_inv₀, starRingEnd_self_apply, eq_inv_of_mul_eq_one_right hmul]
      split_ifs with h2
      · rw [hconj_z, neg_add_cancel]
      · exact (h2 hnorm_inv.le).elim
    · have hnorm_gt : ¬ ‖1 / starRingEnd ℂ z‖ ≤ 1 := by
        rw [one_div, norm_inv, Complex.norm_conj, not_le]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz_lt
      split_ifs; rw [one_div, inv_inv, neg_add_cancel]

/-! ### Calderón–Zygmund operator $K$ and disk operators $\mathcal{K}_z$,
$\mathcal{K}_{\overline{z}}$ -/

/-- The planar Calderón–Zygmund Beurling operator
$K \varphi(z) = \frac{1}{\pi} \mathrm{v.p.} \int_{\mathbb{C}}
\frac{\varphi(\zeta)}{(\zeta - z)^2}\, d\mu(\zeta)$
on $L^p(\mathbb{C})$ for $1 < p < \infty$, realized as `-TauCeti.beurlingLp`. -/
def calderonZygmundBeurlingOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  -TauCeti.beurlingLp (F := ℂ) p hp hptop

/-- Defining formula for `calderonZygmundBeurlingOp`. -/
theorem calderonZygmundBeurlingOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    calderonZygmundBeurlingOp p hp hptop = -TauCeti.beurlingLp (F := ℂ) p hp hptop := rfl

/-- On $L^2(\mathbb{C})$, the Calderón–Zygmund Beurling operator has operator norm `1`. -/
theorem norm_calderonZygmundBeurlingOp_two :
    ‖calderonZygmundBeurlingOp 2 (by norm_num) (by norm_num)‖ = 1 := by
  rw [calderonZygmundBeurlingOp_def, TauCeti.beurlingLp_two, norm_neg]
  refine le_antisymm TauCeti.norm_beurlingL2_le ?_
  have hmem : MemLp ((Metric.ball (0 : ℂ) 1).indicator fun _ ↦ (1 : ℂ)) 2 volume := by
    refine (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr ?_
    let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) := ⟨by simp⟩
    exact memLp_const (1 : ℂ)
  let u : Lp ℂ 2 (volume : Measure ℂ) := hmem.toLp _
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hu0' : (u : ℂ → ℂ) =ᵐ[volume] 0 := by
      simpa [hu0] using (Lp.coeFn_zero ℂ (2 : ℝ≥0∞) (volume : Measure ℂ))
    have hae : ∀ᵐ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 → (1 : ℂ) = 0 := by
      filter_upwards [hmem.coeFn_toLp, hu0'] with z h1 h2 hz
      change (u : ℂ → ℂ) z = _ at h1; rw [h1, Set.indicator_of_mem hz] at h2; exact h2
    have hint : ∫ z in Metric.ball (0 : ℂ) 1, (1 : ℂ) = 0 := setIntegral_eq_zero_of_ae_eq_zero hae
    rw [setIntegral_const, measureReal_def, Complex.volume_ball] at hint
    simp [Real.pi_ne_zero] at hint
  have hisom : ‖TauCeti.beurlingL2 ℂ u‖ = ‖u‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (TauCeti.beurlingL2 ℂ u), TauCeti.fourier_beurlingL2,
      ← MeasureTheory.Lp.norm_fourier_eq u, Lp.norm_def, Lp.norm_def]
    congr 1
    have hsm : ⇑(TauCeti.beurlingSymbolLinf • FourierTransform.fourier u :
        Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] fun ξ ↦ TauCeti.beurlingSymbolLinf ξ •
          (FourierTransform.fourier u : Lp ℂ 2 (volume : Measure ℂ)) ξ := Lp.coeFn_lpSMul _ _
    refine le_antisymm (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    · filter_upwards [hsm, TauCeti.coeFn_beurlingSymbolLinf] with ξ h1 h2
      rw [h1, h2, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_beurlingSymbol_le ξ)
    · filter_upwards [hsm, TauCeti.coeFn_beurlingSymbolLinf,
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with ξ h1 h2 hξ0
      rw [h1, h2, smul_eq_mul, norm_mul, TauCeti.norm_beurlingSymbol (by simpa using hξ0), one_mul]
  have hle : 1 * ‖u‖ ≤ ‖TauCeti.beurlingL2 ℂ‖ * ‖u‖ := by
    simpa only [one_mul, hisom] using (TauCeti.beurlingL2 ℂ).le_opNorm u
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu_ne)

private lemma hasCompactSupport_wirtingerDeriv_one {g : ℂ → ℂ} (hc : HasCompactSupport g) :
    HasCompactSupport (fun ξ ↦ TauCeti.wirtingerDeriv g ξ 1) := by
  refine hc.mono' fun ξ hξ ↦ ?_; by_contra hnot; apply hξ
  simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
  rw [fderiv_of_notMem_tsupport ℝ hnot]; simp

private lemma polar_wirtingerDeriv_identity {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • ((circleMap 0 r θ)⁻¹ * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1) =
      (2 : ℂ)⁻¹ * Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ)) -
        Complex.I * (2 * (r : ℂ))⁻¹ * Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ) := by
  let u := Complex.exp (Complex.I * θ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hξ_eq : circleMap (0 : ℂ) r θ = (r : ℂ) * u := by simp [u, circleMap, mul_comm]
  have hlin : fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ) =
      (r : ℂ) * fderiv ℝ g (circleMap 0 r θ) (Complex.I * u) := by
    rw [show Complex.I * circleMap (0 : ℂ) r θ = r • (Complex.I * u) by
      rw [hξ_eq, Complex.real_smul]; ring, map_smul, Complex.real_smul]
  have hu_mul : u * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1 =
      TauCeti.wirtingerDeriv g (circleMap 0 r θ) u := by
    simpa only [smul_eq_mul, mul_one] using
      ((TauCeti.wirtingerDeriv g (circleMap 0 r θ)).map_smul u (1 : ℂ)).symm
  have hexp2 : u⁻¹ * u⁻¹ = Complex.exp (-2 * Complex.I * θ) := by
    simp only [u, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have h1 : r • ((circleMap 0 r θ)⁻¹ * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1) =
      Complex.exp (-2 * Complex.I * θ) * (u * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1) := by
    rw [Complex.real_smul, hξ_eq, ← hexp2]; field_simp [hrC, hu_ne]
  rw [h1, hu_mul, TauCeti.wirtingerDeriv_apply, show Complex.I • u = Complex.I * u by simp,
    smul_eq_mul, hlin]; field_simp [hrC]; ring

private lemma exp_neg_two_I_pi_eq :
    Complex.exp (-2 * Complex.I * Real.pi) = 1 ∧ Complex.exp (-2 * Complex.I * (-Real.pi)) = 1 :=
  ⟨by rw [show -2 * Complex.I * (Real.pi : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
   by rw [show -2 * Complex.I * (-(Real.pi : ℂ)) = (1 : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]⟩

private lemma integral_exp_neg_two_I_mul_deriv_circleMap {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ) =
      (2 * Complex.I) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ) := by
  let F : ℝ → ℂ := fun θ ↦ Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ)
  let F' : ℝ → ℂ := fun θ ↦ (-2 * Complex.I) * Complex.exp (-2 * Complex.I * θ) *
    g (circleMap 0 r θ) + Complex.exp (-2 * Complex.I * θ) *
      fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ)
  have hderiv : ∀ θ : ℝ, HasDerivAt F (F' θ) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * t))
        ((-2 * Complex.I) * Complex.exp (-2 * Complex.I * θ)) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * Complex.I * (t : ℂ)) (-2 * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-2 * Complex.I)
      convert hlin.cexp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 r t))
        (fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ)) θ :=
      ((hg.differentiable one_ne_zero) (circleMap 0 r θ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_circleMap 0 r θ).congr_deriv (mul_comm _ _))
    convert h1.mul h2 using 1
  have hcm : Continuous (circleMap (0 : ℂ) r) := by fun_prop
  have hfd := hg.continuous_fderiv one_ne_zero
  have hi1 : IntervalIntegrable (fun θ ↦ (-2 * Complex.I) * Complex.exp (-2 * Complex.I * θ) *
      g (circleMap 0 r θ)) volume (-Real.pi) Real.pi :=
    ((continuous_const.mul (by fun_prop)).mul (hg.continuous.comp hcm)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ Complex.exp (-2 * Complex.I * θ) *
      fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ)) volume (-Real.pi) Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-2 * Complex.I * θ)).mul
      ((hfd.comp hcm).clm_apply (continuous_const.mul hcm))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) (hi1.add hi2)
  have hend : F Real.pi = F (-Real.pi) := by
    dsimp only [F]; rw [Complex.ofReal_neg, exp_neg_two_I_pi_eq.1, exp_neg_two_I_pi_eq.2,
      show circleMap (0 : ℂ) r Real.pi = circleMap (0 : ℂ) r (-Real.pi) by simp [circleMap]]
  rw [hend, sub_self] at hftc
  change ∫ θ in (-Real.pi)..Real.pi, ((-2 * Complex.I) * Complex.exp (-2 * Complex.I * θ) *
    g (circleMap 0 r θ) + Complex.exp (-2 * Complex.I * θ) *
      fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ)) = 0 at hftc
  rw [intervalIntegral.integral_add hi1 hi2, show (∫ θ in (-Real.pi)..Real.pi,
      (-2 * Complex.I) * Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ)) =
      -(2 * Complex.I) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ) by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun θ _ ↦ by
      ring] at hftc
  exact eq_of_sub_eq_zero (by linear_combination hftc)

private lemma intervalIntegrable_of_continuousOn_Icc_prod {ε R : ℝ} {G : ℝ → ℝ → ℂ} (hεR : ε ≤ R)
    (hG : Continuous (Function.uncurry fun (r : ↥(Icc ε R)) θ ↦ G r.1 θ)) :
    IntervalIntegrable (fun r ↦ r • ∫ θ in (-Real.pi)..Real.pi, G r θ) volume ε R := by
  have hcont : ContinuousOn (fun r ↦ r • ∫ θ in (-Real.pi)..Real.pi, G r θ) (Icc ε R) :=
    continuousOn_id.smul (continuousOn_iff_continuous_domRestrict.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (r : ↥(Icc ε R)) θ ↦ G r.1 θ) hG (-Real.pi) Real.pi))
  exact hcont.intervalIntegrable_of_Icc hεR

private lemma integral_diff_annulus_eq_polar {g : ℂ → ℂ} {ε R : ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_out : ∀ θ : ℝ, g (circleMap 0 R θ) = 0)
    (hε : 0 < ε) (hεR : ε ≤ R) :
    (∫ ξ in {ξ : ℂ | ε ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) -
        (∫ ξ in {ξ : ℂ | ε ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}, ξ⁻¹ ^ 2 * g ξ) =
      -(2 : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ) := by
  let S : Set ℂ := {ξ : ℂ | ε ≤ ‖ξ - 0‖ ∧ ‖ξ - 0‖ ≤ R}
  have hne0 : ∀ ξ ∈ S, ξ ≠ 0 := fun ξ hξ ↦ norm_pos_iff.mp (hε.trans_le (by simpa [S] using hξ.1))
  have hfd_cont : Continuous (fderiv ℝ g) := hg_cd.continuous_fderiv one_ne_zero
  have hw_cont : Continuous (fun ξ ↦ TauCeti.wirtingerDeriv g ξ 1) := by
    simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
    exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).sub
      (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
  have hC1 : ContinuousOn (fun ξ : ℂ ↦ ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) S :=
    (ContinuousOn.inv₀ continuousOn_id hne0).mul hw_cont.continuousOn
  have hC2 : ContinuousOn (fun ξ : ℂ ↦ ξ⁻¹ ^ 2 * g ξ) S :=
    ((ContinuousOn.inv₀ continuousOn_id hne0).pow 2).mul hg_cd.continuous.continuousOn
  rw [show {ξ : ℂ | ε ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} = S by simp [S],
    TauCeti.integral_annulus_eq_integral_circleMap (f := fun ξ ↦
      ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) hε.le hεR hC1,
    TauCeti.integral_annulus_eq_integral_circleMap (f := fun ξ ↦ ξ⁻¹ ^ 2 * g ξ) hε.le hεR hC2]
  have hcm : Continuous (fun p : ℝ × ℝ ↦ circleMap (0 : ℂ) p.1 p.2) := by
    simp only [circleMap]; fun_prop
  have hcm_sub : Continuous (fun p : ↥(Icc ε R) × ℝ ↦ circleMap (0 : ℂ) p.1.1 p.2) :=
    hcm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hne_sub : ∀ p : ↥(Icc ε R) × ℝ, circleMap (0 : ℂ) p.1.1 p.2 ≠ 0 :=
    fun p ↦ circleMap_ne_center (hε.trans_le p.1.2.1).ne'
  have hr1 := intervalIntegrable_of_continuousOn_Icc_prod hεR
    (G := fun r θ ↦ (circleMap 0 r θ)⁻¹ * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1)
    ((hcm_sub.inv₀ hne_sub).mul (hw_cont.comp hcm_sub))
  have h2_c : Continuous (Function.uncurry fun (r : ↥(Icc ε R)) θ ↦
      (circleMap (0 : ℂ) r.1 θ)⁻¹ ^ 2 * g (circleMap 0 r.1 θ)) :=
    ((hcm_sub.inv₀ hne_sub).pow 2).mul (hg_cd.continuous.comp hcm_sub)
  have hr2 := intervalIntegrable_of_continuousOn_Icc_prod hεR
    (G := fun r θ ↦ (circleMap 0 r θ)⁻¹ ^ 2 * g (circleMap 0 r θ)) h2_c
  rw [← intervalIntegral.integral_sub hr1 hr2]
  have hslice : ∀ r ∈ uIcc ε R,
      (r • ∫ θ in (-Real.pi)..Real.pi,
          (circleMap 0 r θ)⁻¹ * TauCeti.wirtingerDeriv g (circleMap 0 r θ) 1) -
        (r • ∫ θ in (-Real.pi)..Real.pi, (circleMap 0 r θ)⁻¹ ^ 2 * g (circleMap 0 r θ)) =
      (2 : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ)) := fun r hr ↦ by
    rw [uIcc_of_le hεR] at hr
    have hr_pos : 0 < r := hε.trans_le hr.1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hcm_r : Continuous (circleMap (0 : ℂ) r) := by fun_prop
    have hi_a : IntervalIntegrable (fun θ ↦ (2 : ℂ)⁻¹ * Complex.exp (-2 * Complex.I * θ) *
        fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ))) volume (-Real.pi) Real.pi :=
      ((continuous_const.mul (by fun_prop)).mul ((hfd_cont.comp hcm_r).clm_apply
        (by fun_prop))).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun θ ↦ Complex.I * (2 * (r : ℂ))⁻¹ *
        Complex.exp (-2 * Complex.I * θ) *
        fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ)) volume (-Real.pi) Real.pi :=
      ((continuous_const.mul (by fun_prop)).mul ((hfd_cont.comp hcm_r).clm_apply
        (continuous_const.mul hcm_r))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_congr (fun θ _ ↦ polar_wirtingerDeriv_identity hr_pos θ),
      intervalIntegral.integral_sub hi_a hi_b]
    have hpart1 : (∫ θ in (-Real.pi)..Real.pi, (2 : ℂ)⁻¹ * Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ))) = (2 : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) *
          fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hpart2 : (∫ θ in (-Real.pi)..Real.pi, Complex.I * (2 * (r : ℂ))⁻¹ *
          Complex.exp (-2 * Complex.I * θ) * fderiv ℝ g (circleMap 0 r θ)
            (Complex.I * circleMap 0 r θ)) = -(r : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ) := by
      rw [show (∫ θ in (-Real.pi)..Real.pi, Complex.I * (2 * (r : ℂ))⁻¹ *
            Complex.exp (-2 * Complex.I * θ) * fderiv ℝ g (circleMap 0 r θ)
              (Complex.I * circleMap 0 r θ)) = Complex.I * (2 * (r : ℂ))⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) *
            fderiv ℝ g (circleMap 0 r θ) (Complex.I * circleMap 0 r θ) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by ring,
        integral_exp_neg_two_I_mul_deriv_circleMap hg_cd r, ← mul_assoc,
        show Complex.I * (2 * (r : ℂ))⁻¹ * (2 * Complex.I) = -(r : ℂ)⁻¹ by
          calc Complex.I * (2 * (r : ℂ))⁻¹ * (2 * Complex.I) =
                (2 * Complex.I ^ 2) * (2 * (r : ℂ))⁻¹ := by ring
            _ = -(r : ℂ)⁻¹ := by rw [Complex.I_sq]; field_simp [hrC]]
    have hpart3 : (∫ θ in (-Real.pi)..Real.pi,
          r • ((circleMap 0 r θ)⁻¹ ^ 2 * g (circleMap 0 r θ))) = (r : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 r θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hexp2 : (Complex.exp (Complex.I * θ))⁻¹ ^ 2 = Complex.exp (-2 * Complex.I * θ) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
      rw [Complex.real_smul, show circleMap (0 : ℂ) r θ = (r : ℂ) * Complex.exp (Complex.I * θ) by
        simp [circleMap, mul_comm], ← hexp2]; field_simp [hrC]
    rw [hpart1, hpart2, hpart3]; ring
  rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_const_mul]
  let H : ℝ → ℝ → ℂ := fun r θ ↦
    Complex.exp (-2 * Complex.I * θ) * fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ))
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc ε R)).prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-2 * Complex.I * p.2)).mul
      ((hfd_cont.comp hcm).clm_apply (by fun_prop))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hswap : (∫ r in ε..R, ∫ θ in (-Real.pi)..Real.pi, H r θ) =
      -∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ) := by
    rw [intervalIntegral.integral_of_le hεR]; simp_rw [intervalIntegral.integral_of_le hpi_le]
    change (∫ r in Ioc ε R, ∫ θ in Ioc (-Real.pi) Real.pi, Function.uncurry H (r, θ)) = _
    rw [← MeasureTheory.integral_prod (Function.uncurry H) hH_int,
      MeasureTheory.integral_prod_symm (Function.uncurry H) hH_int,
      ← intervalIntegral.integral_of_le hpi_le, ← intervalIntegral.integral_of_le hpi_le]
    change (∫ θ in (-Real.pi)..Real.pi, ∫ r in Ioc ε R, H r θ) = _
    have hinner : ∀ θ : ℝ, (∫ r in Ioc ε R, H r θ) =
          -(Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ)) := fun θ ↦ by
      rw [← intervalIntegral.integral_of_le hεR]; dsimp only [H]
      rw [intervalIntegral.integral_const_mul]
      have hderiv_r : ∀ r : ℝ, HasDerivAt (fun r' : ℝ ↦ g (circleMap 0 r' θ))
          (fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ))) r := fun r ↦
        (hg_cd.differentiable one_ne_zero (circleMap 0 r θ)).hasFDerivAt.comp_hasDerivAt r
          (by simpa [circleMap, mul_comm] using
            (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (Complex.I * θ)))
      have hcont_r : Continuous (fun r : ℝ ↦
          fderiv ℝ g (circleMap 0 r θ) (Complex.exp (Complex.I * θ))) :=
        (hfd_cont.comp (hcm.comp (continuous_id.prodMk continuous_const))).clm_apply
          continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv_r r)
        (hcont_r.intervalIntegrable _ _), hg_out θ, zero_sub]; ring
    simp_rw [hinner]; rw [intervalIntegral.integral_neg]
  rw [hswap]; ring

section BeurlingSmooth
open scoped ContDiff

private lemma tendsto_singularIntegralTrunc_beurling {φ : ℂ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (z : ℂ) :
    Tendsto (fun ε ↦ MeasureTheory.singularIntegralTrunc volume
        (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) ε φ z)
      (𝓝[>] 0) (𝓝 (-TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) z 1)) := by
  let g : ℂ → ℂ := fun ξ ↦ φ (z - ξ)
  have hg_cd : ContDiff ℝ ∞ g := hφ_cd.comp (contDiff_const.sub contDiff_id)
  have hg_supp : HasCompactSupport g := hφ_supp.comp_homeomorph (Homeomorph.subLeft z)
  have hT_eq : -TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) z 1 =
      (Real.pi : ℂ)⁻¹ * ∫ ξ, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1 := by
    have hint1 : Integrable (fun w ↦ (z - w)⁻¹ * fderiv ℝ φ w 1) :=
      (Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hφ_supp.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L 1) rfl)
    have hintI : Integrable (fun w ↦ (z - w)⁻¹ * fderiv ℝ φ w Complex.I) :=
      (Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hφ_supp.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I) rfl)
    have hw_eq : TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) z 1 =
        (Real.pi : ℂ)⁻¹ * ∫ w, (z - w)⁻¹ * TauCeti.wirtingerDeriv φ w 1 := by
      rw [TauCeti.wirtingerDeriv_apply, show Complex.I • (1 : ℂ) = Complex.I by simp,
        hφ_supp.fderiv_cauchyTransform_apply (hφ_cd.of_le (by simp)) z 1,
        hφ_supp.fderiv_cauchyTransform_apply (hφ_cd.of_le (by simp)) z Complex.I,
        TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
      simp only [smul_eq_mul]
      calc (2 : ℂ)⁻¹ * ((Real.pi : ℂ)⁻¹ * (∫ w, (z - w)⁻¹ * fderiv ℝ φ w 1) -
            Complex.I * ((Real.pi : ℂ)⁻¹ * (∫ w, (z - w)⁻¹ * fderiv ℝ φ w Complex.I)))
          = (Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((∫ w, (z - w)⁻¹ * fderiv ℝ φ w 1) -
              Complex.I * (∫ w, (z - w)⁻¹ * fderiv ℝ φ w Complex.I))) := by ring
        _ = (Real.pi : ℂ)⁻¹ * ∫ w, (z - w)⁻¹ * TauCeti.wirtingerDeriv φ w 1 := by
            rw [← integral_const_mul, ← integral_sub hint1 (hintI.const_mul Complex.I),
              ← integral_const_mul]
            congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
            rw [TauCeti.wirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]; ring
    have hg_deriv : ∀ ξ : ℂ,
        TauCeti.wirtingerDeriv g ξ 1 = -TauCeti.wirtingerDeriv φ (z - ξ) 1 := fun ξ ↦ by
      have hfd_g : fderiv ℝ g ξ = -(fderiv ℝ φ (z - ξ)) := by
        have hsub : HasFDerivAt (fun x : ℂ ↦ z - x) (-(ContinuousLinearMap.id ℝ ℂ)) ξ := by
          convert (hasFDerivAt_id ξ).const_sub z using 1; ext; simp
        have hφat := ((hφ_cd.differentiable (by simp)) (z - ξ)).hasFDerivAt
        rw [show g = φ ∘ fun x : ℂ ↦ z - x from rfl, (hφat.comp ξ hsub).fderiv]; ext v; simp
      rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfd_g]
      simp only [neg_apply, smul_eq_mul]; ring
    rw [hw_eq, ← integral_sub_left_eq_self (fun w ↦ (z - w)⁻¹ * TauCeti.wirtingerDeriv φ w 1)
      volume z, ← mul_neg, ← integral_neg]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    rw [sub_sub_cancel, hg_deriv ξ, mul_neg]
  have hg_w_cont : Continuous (fun ξ ↦ TauCeti.wirtingerDeriv g ξ 1) := by
    have hfd : Continuous (fderiv ℝ g) := hg_cd.continuous_fderiv (by simp)
    simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
    exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have hint_full : Integrable (fun ξ : ℂ ↦ ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) :=
    Complex.locallyIntegrable_inv.integrable_smul_right_of_hasCompactSupport
      hg_w_cont (hasCompactSupport_wirtingerDeriv_one hg_supp)
  have htend_full : Tendsto (fun ε : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℂ | ε < ‖ξ‖}, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1)
      (𝓝[>] 0) (𝓝 (-TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) z 1)) := by
    rw [hT_eq]; refine tendsto_const_nhds.mul ?_
    have heq_ind : ∀ ε : ℝ, (∫ ξ in {ξ : ℂ | ε < ‖ξ‖}, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) =
        ∫ ξ, ({ξ : ℂ | ε < ‖ξ‖}.indicator
          (fun ξ ↦ ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1)) ξ := fun ε ↦
      (integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet).symm
    simp_rw [heq_ind]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ ‖ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1‖)
      (Eventually.of_forall fun _ ↦ hint_full.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hint_full.norm ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with ξ hξ0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (norm_pos_iff.mpr (by simpa using hξ0)))]
      with ε hε; rw [Set.indicator_of_mem (mem_Iio.mp hε)]
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_ball (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right one_pos
  have hsupp_R : tsupport g ⊆ Metric.ball (0 : ℂ) R :=
    hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hg_out : ∀ ξ : ℂ, R ≤ ‖ξ‖ → g ξ = 0 ∧ TauCeti.wirtingerDeriv g ξ 1 = 0 := fun ξ hξ ↦ by
    have hnot : ξ ∉ tsupport g := fun hm ↦ by linarith [mem_ball_zero_iff.mp (hsupp_R hm)]
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
    rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
  have hcut_eq : ∀ {F : ℂ → ℂ} {ε : ℝ}, 0 < ε → (∀ ξ : ℂ, R ≤ ‖ξ‖ → F ξ = 0) →
      (∫ ξ in {ξ : ℂ | ε < ‖ξ‖}, F ξ) = ∫ ξ in {ξ : ℂ | ε ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}, F ξ := by
    intro F ε _ hFout
    have hm1 : MeasurableSet {ξ : ℂ | ε < ‖ξ‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hm2 : MeasurableSet {ξ : ℂ | ε ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    rw [← integral_indicator hm1, ← integral_indicator hm2]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume.addHaar_sphere (0 : ℂ) ε)] with ξ hξsp
    have hne : ‖ξ‖ ≠ ε := by simpa [mem_sphere_zero_iff_norm] using hξsp
    by_cases hR : R ≤ ‖ξ‖
    · simp [Set.indicator, hFout ξ hR]
    · have hRlt : ‖ξ‖ ≤ R := (not_le.mp hR).le
      by_cases hlt : ε < ‖ξ‖
      · simp [Set.indicator, hlt, hlt.le, hRlt]
      · have hle : ¬ ε ≤ ‖ξ‖ := fun h ↦ hlt (lt_of_le_of_ne h hne.symm)
        simp [Set.indicator, hlt, hle]
  have hdiff_id : ∀ᶠ ε in 𝓝[>] 0,
      ((Real.pi : ℂ)⁻¹ * ∫ ξ in {ξ : ℂ | ε < ‖ξ‖}, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) -
        MeasureTheory.singularIntegralTrunc volume
          (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) ε φ z =
      -(Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR_pos)] with ε hεpos hεR
    have hker_eq : ∀ ξ : ℂ, ε < ‖ξ‖ →
        (((Real.pi : ℂ)⁻¹ * (starRingEnd ℂ (‖ξ‖⁻¹ • ξ)) ^ 2) /
          (‖ξ‖ : ℂ) ^ Module.finrank ℝ ℂ) • φ (z - ξ) = (Real.pi : ℂ)⁻¹ * (ξ⁻¹ ^ 2 * g ξ) := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (hεpos.trans hξ)
      have hconj_ne : starRingEnd ℂ ξ ≠ 0 := (map_ne_zero _).mpr hξ0
      rw [Complex.finrank_real_complex, smul_eq_mul, Complex.real_smul, map_mul,
        Complex.conj_ofReal, mul_pow, Complex.ofReal_inv, inv_pow]
      dsimp only [g]
      rw [show (‖ξ‖ : ℂ) ^ 2 = ξ * starRingEnd ℂ ξ by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]]
      field_simp [hξ0, hconj_ne]
    rw [hcut_eq hεpos fun ξ hξ ↦ by rw [(hg_out ξ hξ).2, mul_zero],
      MeasureTheory.singularIntegralTrunc_def,
      setIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet hker_eq,
      integral_const_mul, hcut_eq hεpos fun ξ hξ ↦ by rw [(hg_out ξ hξ).1, mul_zero], ← mul_sub,
      integral_diff_annulus_eq_polar (hg_cd.of_le (by simp))
        (fun θ ↦ (hg_out _ (by simp [abs_of_pos hR_pos])).1) hεpos hεR.le]; ring
  have hrem_zero : Tendsto (fun ε : ℝ ↦ -(Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcm_p : Continuous (fun p : ℝ × ℝ ↦ circleMap (0 : ℂ) p.1 p.2) := by
      simp only [circleMap]; fun_prop
    have hcont_int : Continuous (fun ε : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ε θ ↦ Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ))
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-2 * Complex.I * p.2)).mul
          (hg_cd.continuous.comp hcm_p)) (-Real.pi) Real.pi
    have h0_val : ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 0 θ) = 0 := by
      rw [show (fun θ : ℝ ↦ Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 0 θ)) =
          fun θ : ℝ ↦ Complex.exp (-2 * Complex.I * θ) * g 0 from by
        ext θ; simp [circleMap_zero_radius], intervalIntegral.integral_mul_const]
      have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ (-2 * Complex.I)⁻¹ *
          Complex.exp (-2 * Complex.I * t)) (Complex.exp (-2 * Complex.I * θ)) θ := fun θ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ -2 * Complex.I * (t : ℂ)) (-2 * Complex.I) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-2 * Complex.I)
        convert (hlin.cexp).const_mul (-2 * Complex.I)⁻¹ using 1
        field_simp [mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) Complex.I_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp (-2 * Complex.I * θ)).intervalIntegrable _ _),
        Complex.ofReal_neg, exp_neg_two_I_pi_eq.1, exp_neg_two_I_pi_eq.2, sub_self, zero_mul]
    have hlim0 : Tendsto (fun ε : ℝ ↦ -(Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 ε θ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-2 * Complex.I * θ) * g (circleMap 0 0 θ)))) :=
      (((hcont_int.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (2 : ℂ)⁻¹).const_mul
        (-(Real.pi : ℂ)⁻¹)
    rw [h0_val, mul_zero, mul_zero] at hlim0; exact hlim0
  have hsub_lim : Tendsto (fun ε : ℝ ↦
      ((Real.pi : ℂ)⁻¹ * ∫ ξ in {ξ : ℂ | ε < ‖ξ‖}, ξ⁻¹ * TauCeti.wirtingerDeriv g ξ 1) -
        MeasureTheory.singularIntegralTrunc volume
          (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) ε φ z)
      (𝓝[>] 0) (𝓝 0) := hrem_zero.congr' (hdiff_id.mono fun _ h ↦ h.symm)
  simpa only [sub_zero] using (htend_full.sub hsub_lim).congr fun ε ↦ by ring

/-- On smooth compactly supported data `φ ∈ C^∞_c(ℂ)`, `calderonZygmundBeurlingOp` agrees almost
everywhere with the principal-value Calderón–Zygmund singular integral
`singularIntegralPV volume (fun u ↦ π⁻¹ * (conj u)^2) φ`. -/
theorem calderonZygmundBeurlingOp_ae_eq_singularIntegralPV {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hmem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp) :
    (calderonZygmundBeurlingOp p hp hptop (hmem.toLp φ) : ℂ → ℂ) =ᵐ[volume]
      MeasureTheory.singularIntegralPV volume
        (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) φ := by
  have hpv : ∀ z : ℂ, MeasureTheory.singularIntegralPV volume
        (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) φ z =
      -TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) z 1 := fun z ↦ by
    rw [MeasureTheory.singularIntegralPV_def]
    exact (tendsto_singularIntegralTrunc_beurling hφ_cd hφ_supp z).limUnder_eq
  filter_upwards [hφ_supp.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hφ_cd hp hptop,
    Lp.coeFn_neg (TauCeti.beurlingLp (F := ℂ) p hp hptop (hmem.toLp φ))] with z h1 h2
  rw [calderonZygmundBeurlingOp_def, neg_apply, h2, Pi.neg_apply, ← h1, hpv z]

end BeurlingSmooth

/-- The disk Beurling operator $\mathcal{K}_z : L^p(\mathbb{D}) \to L^p(\mathbb{D})$. -/
def diskBeurlingZOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) →L[ℂ]
      Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) :=
  (MeasureTheory.LpToLpRestrictCLM ℂ ℂ ℂ volume p (unitDisk : Set ℂ)).comp
    ((calderonZygmundBeurlingOp p hp hptop).comp
      ((TauCeti.castLpₗᵢ (𝕜 := ℂ)
          Measure.restrict_univ).toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
          unitDisk.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ _)).toContinuousLinearMap))

/-- Defining formula for `diskBeurlingZOp`. -/
theorem diskBeurlingZOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    diskBeurlingZOp p hp hptop =
      (MeasureTheory.LpToLpRestrictCLM ℂ ℂ ℂ volume p (unitDisk : Set ℂ)).comp
        ((calderonZygmundBeurlingOp p hp hptop).comp
          ((TauCeti.castLpₗᵢ (𝕜 := ℂ)
              Measure.restrict_univ).toLinearIsometry.toContinuousLinearMap.comp
            (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
              unitDisk.isOpen.measurableSet.nullMeasurableSet
              (Set.subset_univ _)).toContinuousLinearMap)) := rfl

/-- The operator norm of `diskBeurlingZOp` on `L^p(𝔻)` is at most `‖calderonZygmundBeurlingOp‖`. -/
theorem norm_diskBeurlingZOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    ‖diskBeurlingZOp p hp hptop‖ ≤ ‖calderonZygmundBeurlingOp p hp hptop‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [diskBeurlingZOp_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  refine (MeasureTheory.norm_Lp_toLp_restrict_le (unitDisk : Set ℂ) _).trans ?_
  have hnorm : ‖TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
      (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) f)‖ = ‖f‖ := by
    rw [(TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ).norm_map,
      (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)).norm_map]
  exact ((calderonZygmundBeurlingOp p hp hptop).le_opNorm _).trans_eq (by rw [hnorm])

/-- On `unitDisk`, `diskBeurlingZOp` agrees a.e. with `calderonZygmundBeurlingOp` applied to
the extension by zero. -/
theorem coeFn_diskBeurlingZOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤)
    (f : Lp ℂ p ((volume : Measure ℂ).restrict unitDisk)) :
    (diskBeurlingZOp p hp hptop f : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
      (calderonZygmundBeurlingOp p hp hptop
        (TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
          (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
            unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) f)) : ℂ → ℂ) := by
  rw [diskBeurlingZOp_def]; exact MeasureTheory.LpToLpRestrictCLM_coeFn ℂ (unitDisk : Set ℂ) _

open scoped ContDiff in
/-- On `unitDisk`, for smooth compactly supported data `φ ∈ C^∞_c(𝔻)`, `diskBeurlingZOp` agrees
almost everywhere with the principal-value singular integral `singularIntegralPV`. -/
theorem diskBeurlingZOp_ae_eq_singularIntegralPV {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ (unitDisk : Set ℂ))
    (hmem : MemLp φ p ((volume : Measure ℂ).restrict unitDisk) :=
      (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict unitDisk) :
    (diskBeurlingZOp p hp hptop (hmem.toLp φ) : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict
        unitDisk]
      MeasureTheory.singularIntegralPV volume
        (fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2) φ := by
  let hmem_univ : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  have hcast : TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
      (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) (hmem.toLp φ)) =
      hmem_univ.toLp φ := by
    ext1
    have hext : (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
        (hmem.toLp φ) : ℂ → ℂ) =ᵐ[volume]
        (unitDisk : Set ℂ).indicator (hmem.toLp φ : ℂ → ℂ) := by
      have h0 := TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ)
        unitDisk.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _) (hmem.toLp φ)
      simpa only [Measure.restrict_univ] using h0
    have hind : (unitDisk : Set ℂ).indicator (hmem.toLp φ : ℂ → ℂ) =ᵐ[volume]
        (unitDisk : Set ℂ).indicator φ := by
      have hsub : ∀ᵐ z ∂volume, z ∈ (unitDisk : Set ℂ) → (hmem.toLp φ : ℂ → ℂ) z = φ z :=
        (ae_restrict_iff' unitDisk.isOpen.measurableSet).mp hmem.coeFn_toLp
      filter_upwards [hsub] with z hz
      by_cases hmem_z : z ∈ (unitDisk : Set ℂ)
      · simp [Set.indicator_of_mem hmem_z, hz hmem_z]
      · simp [Set.indicator_of_notMem hmem_z]
    have hsupp_ind : (unitDisk : Set ℂ).indicator φ = φ :=
      Set.indicator_eq_self.mpr ((subset_tsupport φ).trans hφ_sub)
    filter_upwards [hext, hind, hmem_univ.coeFn_toLp] with z hz1 hz2 hz3
    rw [TauCeti.coeFn_castLpₗᵢ, hz1, hz2, hsupp_ind, ← hz3]
  filter_upwards [coeFn_diskBeurlingZOp p hp hptop (hmem.toLp φ),
    ae_restrict_of_ae (calderonZygmundBeurlingOp_ae_eq_singularIntegralPV hp hptop hφ_cd hφ_supp
      hmem_univ)] with z hz1 hz2
  rw [hz1, hcast, hz2]

/-- The conjugate disk Beurling operator $\mathcal{K}_{\overline{z}}$ on the unit disk. -/
def diskBeurlingConjOp (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, φ ζ / (1 - ζ * starRingEnd ℂ z) ^ 2

/-- Defining formula for `diskBeurlingConjOp`. -/
theorem diskBeurlingConjOp_def (φ : ℂ → ℂ) (z : ℂ) :
    diskBeurlingConjOp φ z =
      (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, φ ζ / (1 - ζ * starRingEnd ℂ z) ^ 2 := rfl

/-- `diskBeurlingConjOp` of the zero function is zero. -/
@[simp] theorem diskBeurlingConjOp_zero (z : ℂ) : diskBeurlingConjOp (fun _ ↦ 0) z = 0 := by
  simp [diskBeurlingConjOp_def]

/-- `diskBeurlingConjOp` commutes with complex scalar multiplication. -/
@[simp] theorem diskBeurlingConjOp_smul (c : ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    diskBeurlingConjOp (c • φ) z = c • diskBeurlingConjOp φ z := by
  rw [diskBeurlingConjOp_def, diskBeurlingConjOp_def,
    show (fun ζ ↦ (c • φ) ζ / (1 - ζ * starRingEnd ℂ z) ^ 2) =
      fun ζ ↦ c * (φ ζ / (1 - ζ * starRingEnd ℂ z) ^ 2) by
    ext ζ; simp only [Pi.smul_apply, smul_eq_mul]; ring, integral_const_mul, smul_eq_mul]; ring

/-- For every `z ∈ ball 0 1`, `diskBeurlingConjOp (fun _ ↦ 1) z = 1`. -/
theorem diskBeurlingConjOp_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskBeurlingConjOp (fun _ ↦ 1) z = 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let f : ℂ → ℂ := fun ζ ↦ (1 : ℂ) / (1 - ζ * starRingEnd ℂ z) ^ 2
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 1) := fun ζ hζ ↦ by
    have hne : 1 - ζ * starRingEnd ℂ z ≠ 0 := by
      rw [mul_comm]; exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hζ) hz1
    exact (by dsimp only [f]; fun_prop (disch := exact pow_ne_zero 2 hne) :
      DifferentiableAt ℂ f ζ).differentiableWithinAt
  have hf_cont : ContinuousOn f {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ 1} :=
    hf_diff.continuousOn.mono fun ζ hζ ↦ by simpa [mem_closedBall_zero_iff] using hζ.2
  have hmean : ∀ r ∈ Icc (0 : ℝ) 1, ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 r θ) =
      (2 * Real.pi : ℂ) := fun r hr ↦ by
    have hsub : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.closedBall 0 1 :=
      closedBall_subset_closedBall (by rw [abs_of_nonneg hr.1]; exact hr.2)
    have havg : Real.circleAverage f 0 r = 1 := by
      simpa [f] using (⟨hf_diff.mono (ball_subset_closedBall.trans hsub),
        hf_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩ :
          DiffContOnCl ℂ f (Metric.ball 0 |r|)).circleAverage
    have hper : Function.Periodic (fun θ ↦ f (circleMap 0 r θ)) (2 * Real.pi) := fun θ ↦ by
      simp [periodic_circleMap 0 r θ]
    have hpi_shift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hpi_shift
    rw [Real.circleAverage_def, ← hpi_shift, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at havg
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact (inv_mul_eq_iff_eq_mul₀ h2pi).mp havg |>.trans (mul_one _)
  have hball_eq : ∫ ζ in Metric.ball (0 : ℂ) 1, f ζ =
      ∫ ζ in {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ 1}, f ζ := by
    rw [show {ζ : ℂ | 0 ≤ ‖ζ - 0‖ ∧ ‖ζ - 0‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 by
        ext ζ; simp [norm_nonneg],
      Measure.restrict_congr_set ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball 0 1)]
  rw [diskBeurlingConjOp_def,
    show (fun ζ ↦ (1 : ℂ) / (1 - ζ * starRingEnd ℂ z) ^ 2) = f from rfl, hball_eq,
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl zero_le_one hf_cont,
    intervalIntegral.integral_congr (fun r hr ↦ by
      rw [hmean r (by simpa [uIcc_of_le zero_le_one] using hr), Complex.real_smul]),
    intervalIntegral.integral_mul_const]
  have hid : ∫ r in (0 : ℝ)..1, (r : ℂ) = (2 : ℂ)⁻¹ := by
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((continuous_id : Continuous (id : ℝ → ℝ)).intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.ofRealCLM_apply, id_eq] at hcomm
    rw [hcomm, show ∫ r in (0 : ℝ)..1, r = (2 : ℝ)⁻¹ by rw [integral_id]; norm_num]; norm_num
  rw [hid]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end Papers.arxiv_2105_13063
end
end
