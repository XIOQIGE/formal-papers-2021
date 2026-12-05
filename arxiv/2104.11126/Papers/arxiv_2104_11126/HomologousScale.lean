module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2104_11126.Defs
public import Papers.arxiv_2104_11126.DynamicalEquiv
public import Papers.arxiv_2104_11126.PolytropicBase

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homologous Motion Ansatz, Scale-Factor ODE, and Pressure Scaling

Formalization of the homologous ansatz reduction, `\gamma = 4/3` pressure scaling, and exact
solutions of the homologous scale-factor ODE from Section 4.2 of Simone
Calogero, *On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Homologous ansatz and system reduction**:
  - `homologousU`, `homologousDelta`, `homologousEta`: homologous velocity, density, and average
    density profiles.
  - `avgDensity_homologous`, `eta0_eq_integral_of_ode`: change-of-variables formula for the
    average density `η` and integral recovery from `\label{eqeta0pol}`.
  - `homologous_continuity_eq`, `homologous_materialAccel`, `homologous_momentum_equiv`:
    exact satisfaction of `\label{continuityeq}` and equivalence of `\label{equ}` with
    `\label{homologsys}`.
  - `homologous_separated_of_scaleInv`: reduction of `\label{homologsys2}` under `γ = 4/3`
    scale invariance to `IsElasticMotionEq` with self-gravitating Newtonian force.
  - `polyFRad_homologous_scaling`, `polyFTan_homologous_scaling`, `aHat_poly_scaleInv`,
    `bHat_poly_scaleInv`: `ω(t)⁻⁴` pressure scaling and `ε⁻¹/³` coefficient
    scaling for `γ = 4/3`.
* **Exact global expanding scale factor (`\label{eqphi}`, `α > 0`)**:
  - `expandingTime`, `expandingParam`, `expandingScale`: exact parametric solution
    `ω(t) = cosh²(s(t))` of `ω² ω'' = c > 0` with `ω(0) = 1`, `ω'(0) = 0`.
  - `hasDerivAt_expandingScale`, `hasDerivAt_deriv_expandingScale`, `contDiff_expandingScale`,
    `expandingScale_ode`, `tendsto_expandingScale_atTop`, `eqOn_expandingScale_of_ode`.
* **Exact finite-time collapsing scale factor (`\label{eqphi}`, `α < 0`)**:
  - `collapsingHorizon`, `collapsingTime`, `collapsingParam`, `collapsingScale`: exact parametric
    solution `ω(t) = cos²(s(t))` of `ω² ω'' = -a < 0` on `[0, T)` with `ω(0) = 1`, `ω'(0) = 0`,
    `ω(t) → 0` as `t → T⁻`, and uniqueness `eqOn_collapsingScale_of_ode`.

## Source correspondence

* `Polytropic_prestressed12.tex` §4.2 (`\label{homosec}`, lines 1945–2008):
  - Equation `\label{homansatz2}` — `homologousU`, `homologousDelta`, `homologousEta`,
    `avgDensity_homologous`, `homologous_continuity_eq`.
  - Equation `\label{homologsys}` — `homologous_materialAccel`, `homologous_momentum_equiv`.
  - Equations `\label{homologsys2}`
    — `homologous_separated_of_scaleInv`, `eta0_eq_integral_of_ode`.
  - Discussion of `\label{eqphi}` (line 1982) — `expandingScale`, `eqOn_expandingScale_of_ode`,
    `collapsingScale`, `eqOn_collapsingScale_of_ode`.
  - Equation `\label{label}` — `polyFRad_homologous_scaling`, `polyFTan_homologous_scaling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_11126

/-! ### 1. Homologous Ansatz, System Reduction, and Polytropic Scaling -/

section HomologousAnsatz

/-- Homologous velocity field `u(t, r) = (\dot{ω}(t) / ω(t)) r` from `\label{homansatz2}`
(`Polytropic_prestressed12.tex`, line 1949). -/
def homologousU (ω : ℝ → ℝ) (t r : ℝ) : ℝ := (deriv ω t / ω t) * r

/-- Defining equation for `homologousU`. -/
theorem homologousU_def (ω : ℝ → ℝ) (t r : ℝ) :
    homologousU ω t r = (deriv ω t / ω t) * r := rfl

/-- The homologous velocity vanishes at the center `r = 0`. -/
@[simp, grind =]
theorem homologousU_zero_radius (ω : ℝ → ℝ) (t : ℝ) : homologousU ω t 0 = 0 := by
  simp [homologousU_def]

/-- Homologous dimensionless density `δ(t, r) = ω(t)⁻³ δ₀(r / ω(t))` from `\label{homansatz2}`
(`Polytropic_prestressed12.tex`, line 1949). -/
def homologousDelta (ω δ₀ : ℝ → ℝ) (t r : ℝ) : ℝ := (ω t ^ 3)⁻¹ * δ₀ (r / ω t)

/-- Defining equation for `homologousDelta`. -/
theorem homologousDelta_def (ω δ₀ : ℝ → ℝ) (t r : ℝ) :
    homologousDelta ω δ₀ t r = (ω t ^ 3)⁻¹ * δ₀ (r / ω t) := rfl

/-- Homologous average density `η(t, r) = ω(t)⁻³ η₀(r / ω(t))` from `\label{homansatz2}`
(`Polytropic_prestressed12.tex`, line 1949). -/
def homologousEta (ω η₀ : ℝ → ℝ) (t r : ℝ) : ℝ := (ω t ^ 3)⁻¹ * η₀ (r / ω t)

/-- Defining equation for `homologousEta`. -/
theorem homologousEta_def (ω η₀ : ℝ → ℝ) (t r : ℝ) :
    homologousEta ω η₀ t r = (ω t ^ 3)⁻¹ * η₀ (r / ω t) := rfl

/-- Average density of a homologous density profile via the change of variables `s = ω(t) z`
(`\label{homansatz2}`, line 1953). -/
theorem avgDensity_homologous {K t r : ℝ} {ω δ₀ : ℝ → ℝ} {rho : ℝ → ℝ → ℝ}
    (hK : 0 < K) (hω : 0 < ω t) (hr : 0 < r)
    (hrho : ∀ s ∈ Set.Icc 0 r, rho t s = K * homologousDelta ω δ₀ t s) :
    avgDensity K rho t r =
      (ω t ^ 3)⁻¹ * ((3 / (r / ω t) ^ 3) * ∫ s in (0 : ℝ)..(r / ω t), δ₀ s * s ^ 2) := by
  have hωne := hω.ne'
  have hrne := hr.ne'
  have hKne := hK.ne'
  rw [avgDensity_eq_integral hKne rho t hrne]
  have hcongr : ∫ s in (0 : ℝ)..r, rho t s * s ^ 2 =
      K * (ω t ^ 3)⁻¹ * ∫ s in (0 : ℝ)..r, δ₀ (s / ω t) * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.le] at hs
    rw [hrho s hs, homologousDelta_def]; ring
  have hsub : ∫ s in (0 : ℝ)..r, δ₀ (s / ω t) * s ^ 2 =
      ω t ^ 3 * ∫ z in (0 : ℝ)..(r / ω t), δ₀ z * z ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun z ↦ δ₀ z * (ω t * z) ^ 2) (a := 0) (b := r) hωne
    simp only [zero_div, smul_eq_mul] at hcomp
    have hleft : ∫ s in (0 : ℝ)..r, δ₀ (s / ω t) * (ω t * (s / ω t)) ^ 2 =
        ∫ s in (0 : ℝ)..r, δ₀ (s / ω t) * s ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel₀ s hωne]
    have hright : ∫ z in (0 : ℝ)..(r / ω t), δ₀ z * (ω t * z) ^ 2 =
        ω t ^ 2 * ∫ z in (0 : ℝ)..(r / ω t), δ₀ z * z ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    rw [hleft, hright] at hcomp
    calc ∫ s in (0 : ℝ)..r, δ₀ (s / ω t) * s ^ 2
        = ω t * (ω t ^ 2 * ∫ z in (0 : ℝ)..(r / ω t), δ₀ z * z ^ 2) := hcomp
      _ = ω t ^ 3 * ∫ z in (0 : ℝ)..(r / ω t), δ₀ z * z ^ 2 := by ring
  rw [hcongr, hsub]
  field_simp

/-- Recovering the integral identity `\label{homansatz2}` for `η₀` from the radial ODE
`\label{eqeta0pol}` (`Polytropic_prestressed12.tex`, line 1975). -/
theorem eta0_eq_integral_of_ode {Z : ℝ} {δ₀ η₀ : ℝ → ℝ}
    (hδ₀_cont : ContinuousOn δ₀ (Set.Icc 0 Z))
    (hη₀_cont : ContinuousOn η₀ (Set.Icc 0 Z))
    (hη₀_ode : ∀ z ∈ Set.Ioo 0 Z, HasDerivAt η₀ (-(3 / z) * (η₀ z - δ₀ z)) z)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 Z) :
    η₀ z = (3 / z ^ 3) * ∫ s in (0 : ℝ)..z, δ₀ s * s ^ 2 := by
  have hg_cont : ContinuousOn (fun s ↦ s ^ 3 * η₀ s) (Set.Icc 0 z) :=
    (continuousOn_id.pow 3).mul (hη₀_cont.mono (Set.Icc_subset_Icc_right hz.2.le))
  have hg_der : ∀ s ∈ Set.Ioo 0 z,
      HasDerivAt (fun x ↦ x ^ 3 * η₀ x) (3 * (δ₀ s * s ^ 2)) s := fun s hs ↦ by
    have hne := hs.1.ne'
    have hmul := (hasDerivAt_pow 3 s).mul (hη₀_ode s ⟨hs.1, hs.2.trans hz.2⟩)
    refine hmul.congr_deriv ?_
    field_simp; ring
  have hint : IntervalIntegrable (fun s ↦ 3 * (δ₀ s * s ^ 2)) volume 0 z :=
    (continuousOn_const.mul ((hδ₀_cont.mono (Set.Icc_subset_Icc_right hz.2.le)).mul
      (continuousOn_id.pow 2))).intervalIntegrable_of_Icc hz.1.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1.le hg_cont hg_der hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hzne := hz.1.ne'
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hftc
  field_simp; linarith

private lemma hasDerivAt_homologousDelta_t {ω δ₀ : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hω_diff : DifferentiableAt ℝ ω t)
    (hδ₀_diff : DifferentiableAt ℝ δ₀ (r / ω t)) :
    HasDerivAt (fun τ ↦ homologousDelta ω δ₀ τ r)
      (-(deriv ω t / ω t ^ 4) * (3 * δ₀ (r / ω t) + (r / ω t) * deriv δ₀ (r / ω t))) t := by
  have hωne := hω_pos.ne'
  have h1 : HasDerivAt (fun τ ↦ (ω τ ^ 3)⁻¹) (-(3 * ω t ^ 2 * deriv ω t) / (ω t ^ 3) ^ 2) t := by
    have hp := (hω_diff.hasDerivAt.pow 3).inv (pow_ne_zero 3 hωne)
    refine hp.congr_deriv ?_; simp only [Pi.pow_apply]; ring
  have hdiv : HasDerivAt (fun τ ↦ r / ω τ) (-(r * deriv ω t) / ω t ^ 2) t := by
    simpa [div_eq_mul_inv, neg_div] using ((hω_diff.hasDerivAt.inv hωne).const_mul r).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun τ ↦ δ₀ (r / ω τ)) (deriv δ₀ (r / ω t) * (-(r * deriv ω t) / ω t ^ 2))
      t := by simpa only [Function.comp_def] using hδ₀_diff.hasDerivAt.comp t hdiv
  refine (h1.mul h2).congr_deriv ?_
  field_simp; ring

private lemma hasDerivAt_homologousDelta_r {ω δ₀ : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hδ₀_diff : DifferentiableAt ℝ δ₀ (r / ω t)) :
    HasDerivAt (homologousDelta ω δ₀ t) ((ω t ^ 4)⁻¹ * deriv δ₀ (r / ω t)) r := by
  have hωne := hω_pos.ne'
  have hlin : HasDerivAt (fun s ↦ s / ω t) (ω t)⁻¹ r := by
    simpa using (hasDerivAt_id' r).div_const (ω t)
  have hcomp : HasDerivAt (fun s ↦ δ₀ (s / ω t)) (deriv δ₀ (r / ω t) * (ω t)⁻¹) r := by
    simpa only [Function.comp_def] using hδ₀_diff.hasDerivAt.comp r hlin
  refine (hcomp.const_mul (ω t ^ 3)⁻¹).congr_deriv ?_
  field_simp

private lemma hasDerivAt_homologousFlux_r {ω δ₀ : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hδ₀_diff : DifferentiableAt ℝ δ₀ (r / ω t)) :
    HasDerivAt (fun s ↦ s ^ 2 * homologousDelta ω δ₀ t s * homologousU ω t s)
      ((deriv ω t / ω t ^ 4) * r ^ 2 * (3 * δ₀ (r / ω t) + (r / ω t) * deriv δ₀ (r / ω t))) r := by
  have hωne := hω_pos.ne'
  have hlin : HasDerivAt (fun s ↦ s / ω t) (ω t)⁻¹ r := by
    simpa using (hasDerivAt_id' r).div_const (ω t)
  have hcomp : HasDerivAt (fun s ↦ δ₀ (s / ω t)) (deriv δ₀ (r / ω t) * (ω t)⁻¹) r := by
    simpa only [Function.comp_def] using hδ₀_diff.hasDerivAt.comp r hlin
  have hmul := ((hasDerivAt_pow 3 r).fun_mul hcomp).const_mul (deriv ω t / ω t ^ 4)
  have heq : (fun s ↦ s ^ 2 * homologousDelta ω δ₀ t s * homologousU ω t s) =ᶠ[𝓝 r]
      fun s ↦ (deriv ω t / ω t ^ 4) * (s ^ 3 * δ₀ (s / ω t)) :=
    Eventually.of_forall fun s ↦ by simp only [homologousDelta_def, homologousU_def]; field_simp
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp; ring

/-- The homologous ansatz `(homologousDelta, homologousU)` satisfies the continuity equation
`\label{continuityeq}` identically (`Polytropic_prestressed12.tex`, lines 1947–1956). -/
theorem homologous_continuity_eq {ω δ₀ : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hr : r ≠ 0)
    (hω_diff : DifferentiableAt ℝ ω t) (hδ₀_diff : DifferentiableAt ℝ δ₀ (r / ω t)) :
    deriv (fun τ ↦ homologousDelta ω δ₀ τ r) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * homologousDelta ω δ₀ t s * homologousU ω t s) r = 0 := by
  rw [(hasDerivAt_homologousDelta_t hω_pos hω_diff hδ₀_diff).deriv,
    (hasDerivAt_homologousFlux_r hω_pos hδ₀_diff).deriv]
  field_simp; ring

private lemma hasDerivAt_homologousU_t {ω : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hω_diff : DifferentiableAt ℝ ω t)
    (hω'_diff : DifferentiableAt ℝ (deriv ω) t) :
    HasDerivAt (fun τ ↦ homologousU ω τ r)
      ((deriv (deriv ω) t / ω t - (deriv ω t / ω t) ^ 2) * r) t := by
  have hωne := hω_pos.ne'
  have hq := (hω'_diff.hasDerivAt.div hω_diff.hasDerivAt hωne).mul_const r
  refine hq.congr_deriv ?_
  field_simp

/-- Material acceleration of a homologous velocity field:
`∂_t u + u ∂_r u = (ω''(t) / ω(t)) r`. -/
theorem homologous_materialAccel {ω : ℝ → ℝ} {t r : ℝ}
    (hω_pos : 0 < ω t) (hω_diff : DifferentiableAt ℝ ω t)
    (hω'_diff : DifferentiableAt ℝ (deriv ω) t) :
    deriv (fun τ ↦ homologousU ω τ r) t + homologousU ω t r * deriv (homologousU ω t) r =
      (deriv (deriv ω) t / ω t) * r := by
  have hur : HasDerivAt (homologousU ω t) (deriv ω t / ω t) r :=
    ((hasDerivAt_id' r).const_mul (deriv ω t / ω t)).congr_deriv (mul_one _)
  rw [(hasDerivAt_homologousU_t hω_pos hω_diff hω'_diff).deriv, hur.deriv, homologousU_def]
  ring

/-- Equivalence between the Euler momentum equation `\label{equ}` with self-gravitating force and
the homologous momentum equation `\label{homologsys}` (`Polytropic_prestressed12.tex`,
lines 1958–1963). -/
theorem homologous_momentum_equiv {G K t r : ℝ} {ω δ₀ η₀ : ℝ → ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hω_pos : 0 < ω t) (hr : 0 < r)
    (hω_diff : DifferentiableAt ℝ ω t) (hω'_diff : DifferentiableAt ℝ (deriv ω) t)
    (hδ₀_diff : DifferentiableAt ℝ δ₀ (r / ω t)) :
    let z := r / ω t
    let δ := homologousDelta ω δ₀
    let η := homologousEta ω η₀
    let u := homologousU ω
    (K * δ t r * (deriv (fun τ ↦ u τ r) t + u t r * deriv (u t) r) =
      -aHat pRadHat (δ t r) (η t r) * deriv (δ t) r +
        bHat pRadHat pTanHat (δ t r) (η t r) * ((η t r - δ t r) / r) +
        K * δ t r * (-(4 * Real.pi * G / 3) * K * r * η t r)) ↔
    (K * z * δ₀ z * ω t * deriv (deriv ω) t =
      -aHat pRadHat ((ω t ^ 3)⁻¹ * δ₀ z) ((ω t ^ 3)⁻¹ * η₀ z) * deriv δ₀ z +
        bHat pRadHat pTanHat ((ω t ^ 3)⁻¹ * δ₀ z) ((ω t ^ 3)⁻¹ * η₀ z) *
          ((η₀ z - δ₀ z) / z) -
        (4 * Real.pi * G / 3) * K ^ 2 * z * δ₀ z * η₀ z * (ω t)⁻¹) := by
  dsimp only
  have hωne := hω_pos.ne'
  have hrne := hr.ne'
  have hω4 : ω t ^ 4 ≠ 0 := pow_ne_zero 4 hωne
  rw [homologous_materialAccel hω_pos hω_diff hω'_diff,
    (hasDerivAt_homologousDelta_r hω_pos hδ₀_diff).deriv]
  simp only [homologousDelta_def, homologousEta_def]
  have hlhs : ω t ^ 4 * (K * ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) * (deriv (deriv ω) t / ω t * r)) =
      K * (r / ω t) * δ₀ (r / ω t) * ω t * deriv (deriv ω) t := by field_simp
  have hrhs : ω t ^ 4 * (-aHat pRadHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t))
        ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) * ((ω t ^ 4)⁻¹ * deriv δ₀ (r / ω t)) +
      bHat pRadHat pTanHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) *
        (((ω t ^ 3)⁻¹ * η₀ (r / ω t) - (ω t ^ 3)⁻¹ * δ₀ (r / ω t)) / r) +
      K * ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) *
        (-(4 * Real.pi * G / 3) * K * r * ((ω t ^ 3)⁻¹ * η₀ (r / ω t)))) =
      -aHat pRadHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) *
        deriv δ₀ (r / ω t) +
      bHat pRadHat pTanHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) *
        ((η₀ (r / ω t) - δ₀ (r / ω t)) / (r / ω t)) -
      4 * Real.pi * G / 3 * K ^ 2 * (r / ω t) * δ₀ (r / ω t) * η₀ (r / ω t) * (ω t)⁻¹ := by
    field_simp; ring
  constructor
  · intro h; rw [← hlhs, ← hrhs, h]
  · intro h; exact mul_left_cancel₀ hω4 (by rw [hlhs, hrhs, h])

private lemma inv_cube_rpow_neg_third {w : ℝ} (hw : 0 < w) :
    ((w ^ 3)⁻¹) ^ (-(1 : ℝ) / 3) = w := by
  have h1 : (w ^ 3)⁻¹ = w ^ (-3 : ℝ) := by rw [Real.rpow_neg hw.le]; norm_cast
  rw [h1, ← Real.rpow_mul hw.le]; norm_num

private lemma inv_cube_rpow_four_thirds {w : ℝ} (hw : 0 < w) :
    ((w ^ 3)⁻¹) ^ ((4 : ℝ) / 3) = (w ^ 4)⁻¹ := by
  have h1 : (w ^ 3)⁻¹ = w ^ (-3 : ℝ) := by rw [Real.rpow_neg hw.le]; norm_cast
  rw [h1, ← Real.rpow_mul hw.le]
  have h2 : (-3 : ℝ) * (4 / 3) = -4 := by norm_num
  rw [h2, Real.rpow_neg hw.le]; norm_cast

/-- Separation of `\label{homologsys}` into `\label{homologsys2}` under the `γ = 4/3` scaling
condition (`Polytropic_prestressed12.tex`, lines 1965–1978): any solution `(ω, δ₀, η₀)` of
`\label{eqphi}`–`\label{eqeta0pol}` yields a self-gravitating solution of `IsElasticMotionEq`. -/
theorem homologous_separated_of_scaleInv {G K T Z α : ℝ} {ω δ₀ η₀ : ℝ → ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hK : 0 < K) (hT : 0 < T)
    (hω_pos : ∀ t ∈ Set.Icc 0 T, 0 < ω t)
    (hω_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ ω t)
    (hω'_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (deriv ω) t)
    (hω_ode : ∀ t ∈ Set.Icc 0 T, ω t ^ 2 * deriv (deriv ω) t = (4 * Real.pi * G / 3) * K * α)
    (hδ₀_cont : ContinuousOn δ₀ (Set.Icc 0 Z))
    (hη₀_cont : ContinuousOn η₀ (Set.Icc 0 Z))
    (hδ₀_pos : ∀ z ∈ Set.Ioo 0 Z, 0 < δ₀ z)
    (hη₀_pos : ∀ z ∈ Set.Ioo 0 Z, 0 < η₀ z)
    (hδ₀_diff : ∀ z ∈ Set.Ioo 0 Z, DifferentiableAt ℝ δ₀ z)
    (ha_scale : ∀ ε > 0, ∀ δ > 0, ∀ η > 0,
      ε ^ (-(1 : ℝ) / 3) * aHat pRadHat (ε * δ) (ε * η) = aHat pRadHat δ η)
    (hb_scale : ∀ ε > 0, ∀ δ > 0, ∀ η > 0,
      ε ^ (-(1 : ℝ) / 3) * bHat pRadHat pTanHat (ε * δ) (ε * η) = bHat pRadHat pTanHat δ η)
    (hδ₀_ode : ∀ z ∈ Set.Ioo 0 Z,
      aHat pRadHat (δ₀ z) (η₀ z) * deriv δ₀ z =
        bHat pRadHat pTanHat (δ₀ z) (η₀ z) * ((η₀ z - δ₀ z) / z) -
          (4 * Real.pi * G / 3) * K ^ 2 * z * δ₀ z * (η₀ z + α))
    (hη₀_ode : ∀ z ∈ Set.Ioo 0 Z, HasDerivAt η₀ (-(3 / z) * (η₀ z - δ₀ z)) z) :
    IsElasticMotionEq K T (fun t ↦ Z * ω t)
      (fun t r ↦ K * homologousDelta ω δ₀ t r) (homologousU ω) pRadHat pTanHat
      (newtonianForce G (fun t r ↦ K * homologousDelta ω δ₀ t r)) := by
  intro t ht r hr
  have hωt := hω_pos t ht
  have hz : r / ω t ∈ Set.Ioo 0 Z := ⟨div_pos hr.1 hωt, (div_lt_iff₀ hωt).mpr hr.2⟩
  have hKne := hK.ne'
  have hrne := hr.1.ne'
  have hωne := hωt.ne'
  have hdt_δ : derivWithin (fun τ ↦ homologousDelta ω δ₀ τ r) (Set.Icc 0 T) t =
      deriv (fun τ ↦ homologousDelta ω δ₀ τ r) t := by
    have hd := hasDerivAt_homologousDelta_t hωt (hω_diff t ht) (hδ₀_diff _ hz)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), hd.deriv]
  have hdt_u : derivWithin (fun τ ↦ homologousU ω τ r) (Set.Icc 0 T) t =
      deriv (fun τ ↦ homologousU ω τ r) t := by
    have hd := hasDerivAt_homologousU_t (r := r) hωt (hω_diff t ht) (hω'_diff t ht)
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), hd.deriv]
  have havg : avgDensity K (fun t r ↦ K * homologousDelta ω δ₀ t r) t r =
      homologousEta ω η₀ t r := by
    rw [avgDensity_homologous hK hωt hr.1 (fun _ _ ↦ rfl),
      ← eta0_eq_integral_of_ode hδ₀_cont hη₀_cont hη₀_ode hz, homologousEta_def]
  have hforce : newtonianForce G (fun t r ↦ K * homologousDelta ω δ₀ t r) t r =
      -(4 * Real.pi * G / 3) * K * r * homologousEta ω η₀ t r := by
    rw [← havg, newtonianForce_def, avgDensity_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  refine ⟨?_, ?_⟩
  · simp_rw [mul_div_cancel_left₀ _ hKne]
    rw [hdt_δ]
    exact homologous_continuity_eq hωt hrne (hω_diff t ht) (hδ₀_diff _ hz)
  · simp_rw [mul_div_cancel_left₀ _ hKne]
    rw [hdt_u, havg, hforce]
    refine (homologous_momentum_equiv hωt hr.1 (hω_diff t ht) (hω'_diff t ht)
      (hδ₀_diff _ hz)).mpr ?_
    have hε : 0 < (ω t ^ 3)⁻¹ := inv_pos.mpr (pow_pos hωt 3)
    have ha := ha_scale _ hε _ (hδ₀_pos _ hz) _ (hη₀_pos _ hz)
    have hb := hb_scale _ hε _ (hδ₀_pos _ hz) _ (hη₀_pos _ hz)
    rw [inv_cube_rpow_neg_third hωt] at ha hb
    have ha' : aHat pRadHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) =
        (ω t)⁻¹ * aHat pRadHat (δ₀ (r / ω t)) (η₀ (r / ω t)) := by
      rw [← ha, inv_mul_cancel_left₀ hωne]
    have hb' : bHat pRadHat pTanHat ((ω t ^ 3)⁻¹ * δ₀ (r / ω t)) ((ω t ^ 3)⁻¹ * η₀ (r / ω t)) =
        (ω t)⁻¹ * bHat pRadHat pTanHat (δ₀ (r / ω t)) (η₀ (r / ω t)) := by
      rw [← hb, inv_mul_cancel_left₀ hωne]
    rw [ha', hb']
    have hode_t := hω_ode t ht
    have hode_z := hδ₀_ode (r / ω t) hz
    have hlhs : K * (r / ω t) * δ₀ (r / ω t) * ω t * deriv (deriv ω) t =
        (ω t)⁻¹ * (K * (r / ω t) * δ₀ (r / ω t) * (ω t ^ 2 * deriv (deriv ω) t)) := by
      field_simp
    rw [hlhs, hode_t]
    have hmul : (ω t)⁻¹ * (aHat pRadHat (δ₀ (r / ω t)) (η₀ (r / ω t)) * deriv δ₀ (r / ω t)) =
        (ω t)⁻¹ * (bHat pRadHat pTanHat (δ₀ (r / ω t)) (η₀ (r / ω t)) *
          ((η₀ (r / ω t) - δ₀ (r / ω t)) / (r / ω t)) -
          4 * Real.pi * G / 3 * K ^ 2 * (r / ω t) * δ₀ (r / ω t) * (η₀ (r / ω t) + α)) :=
      congrArg (fun x ↦ (ω t)⁻¹ * x) hode_z
    linarith

/-- Radial pressure scaling `\label{label}` (`Polytropic_prestressed12.tex`, line 1998) for
`γ = 4/3`: `F_rad(w⁻³ δ₀, w⁻³ η₀) = w⁻⁴ F_rad(δ₀, η₀)`. -/
theorem polyFRad_homologous_scaling {κ ν β w δ₀ η₀ : ℝ} (hw : 0 < w) (hη₀ : 0 < η₀) :
    polyFRad κ ν (4 / 3) β ((w ^ 3)⁻¹ * δ₀) ((w ^ 3)⁻¹ * η₀) =
      (w ^ 4)⁻¹ * polyFRad κ ν (4 / 3) β δ₀ η₀ := by
  have hinv_ne : (w ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 3 hw.ne')
  rw [polyFRad_eq, polyFRad_eq, mul_div_mul_left δ₀ η₀ hinv_ne,
    Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hw.le 3)) hη₀.le,
    inv_cube_rpow_four_thirds hw]
  ring

/-- Tangential pressure scaling `\label{label}` (`Polytropic_prestressed12.tex`, line 1999) for
`γ = 4/3`: `F_tan(w⁻³ δ₀, w⁻³ η₀) = w⁻⁴ F_tan(δ₀, η₀)`. -/
theorem polyFTan_homologous_scaling {κ ν β w δ₀ η₀ : ℝ} (hw : 0 < w) (hη₀ : 0 < η₀) :
    polyFTan κ ν (4 / 3) β ((w ^ 3)⁻¹ * δ₀) ((w ^ 3)⁻¹ * η₀) =
      (w ^ 4)⁻¹ * polyFTan κ ν (4 / 3) β δ₀ η₀ := by
  have hinv_ne : (w ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 3 hw.ne')
  have hsplit : ∀ δ η, polyFTan κ ν (4 / 3) β δ η =
      polyFRad κ ν (4 / 3) β δ η +
        κ * (3 * (1 - δ / η) * polyQ ν (4 / 3) β (δ / η) * η ^ (4 / 3 : ℝ)) := fun δ η ↦ by
    rw [polyFTan_def, polyPTan_def, polyFRad_def]; ring
  rw [hsplit, hsplit, polyFRad_homologous_scaling hw hη₀, mul_div_mul_left δ₀ η₀ hinv_ne,
    Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hw.le 3)) hη₀.le,
    inv_cube_rpow_four_thirds hw]
  ring

/-- The polytropic `γ = 4/3` radial coefficient `\widehat{a}` satisfies the `ε⁻¹/³` scaling
condition from `Polytropic_prestressed12.tex`, line 1967. -/
theorem aHat_poly_scaleInv {κ ν β ε δ η : ℝ} (hβ : β ≠ 0) (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ε ^ (-(1 : ℝ) / 3) * aHat (polyPRad κ ν (4 / 3) β) (ε * δ) (ε * η) =
      aHat (polyPRad κ ν (4 / 3) β) δ η := by
  rw [aHat_def, aHat_def, partialDelta_polyPRad hβ (mul_pos hε hδ) (mul_pos hε hη),
    partialDelta_polyPRad hβ hδ hη, mul_div_mul_left δ η hε.ne', Real.mul_rpow hε.le hη.le]
  have hpow : ε ^ (-(1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3 - 1) = 1 := by
    rw [← Real.rpow_add hε]; norm_num
  calc ε ^ (-(1 : ℝ) / 3) * (3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) *
        (ε ^ ((4 : ℝ) / 3 - 1) * η ^ ((4 : ℝ) / 3 - 1)))
      = (ε ^ (-(1 : ℝ) / 3) * ε ^ ((4 : ℝ) / 3 - 1)) *
          (3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ ((4 : ℝ) / 3 - 1)) := by ring
    _ = 3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ ((4 : ℝ) / 3 - 1) := by
      rw [hpow, one_mul]

/-- The polytropic `γ = 4/3` shear coefficient `\widehat{b}` satisfies the `ε⁻¹/³` scaling
condition from `Polytropic_prestressed12.tex`, line 1967. -/
theorem bHat_poly_scaleInv {κ ν β ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ε ^ (-(1 : ℝ) / 3) * bHat (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) (ε * δ) (ε * η) =
      bHat (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) δ η := by
  by_cases hEq : δ = η
  · subst hEq; simp
  · have hEq' : ε * δ ≠ ε * η := fun h ↦ hEq (mul_left_cancel₀ hε.ne' h)
    have hdiff_rad : DifferentiableAt ℝ (polyPRad κ ν (4 / 3) β δ) η :=
      (((contDiffOn_polyPRad κ ν (4 / 3) β).comp (contDiff_prodMk_right δ).contDiffOn
        fun _ ht ↦ ⟨hδ, ht⟩).differentiableOn (by norm_num) η hη).differentiableAt
        (isOpen_Ioi.mem_nhds hη)
    have hdiff_rad' : DifferentiableAt ℝ (polyPRad κ ν (4 / 3) β (ε * δ)) (ε * η) :=
      (((contDiffOn_polyPRad κ ν (4 / 3) β).comp (contDiff_prodMk_right (ε * δ)).contDiffOn
        fun _ ht ↦ ⟨mul_pos hε hδ, ht⟩).differentiableOn (by norm_num) (ε * η)
        (mul_pos hε hη)).differentiableAt (isOpen_Ioi.mem_nhds (mul_pos hε hη))
    have hsc : (fun t ↦ polyPRad κ ν (4 / 3) β (ε * δ) (ε * t)) =ᶠ[𝓝 η]
        fun t ↦ ε ^ ((4 : ℝ) / 3) * polyFRad κ ν (4 / 3) β δ t - κ / (4 / 3) := by
      filter_upwards [Ioi_mem_nhds hη] with t ht
      have heq := polyFRad_eq κ ν (4 / 3) β (ε * δ) (ε * t)
      rw [mul_div_mul_left δ t hε.ne', Real.mul_rpow hε.le ht.le] at heq
      have h1 : polyFRad κ ν (4 / 3) β (ε * δ) (ε * t) =
          ε ^ ((4 : ℝ) / 3) * polyFRad κ ν (4 / 3) β δ t := by
        rw [heq, polyFRad_eq]; ring
      rw [polyFRad_def] at h1; linarith
    have hpe : partialEta (polyPRad κ ν (4 / 3) β) (ε * δ) (ε * η) =
        ε ^ ((1 : ℝ) / 3) * partialEta (polyPRad κ ν (4 / 3) β) δ η := by
      have hL : HasDerivAt (fun t ↦ polyPRad κ ν (4 / 3) β (ε * δ) (ε * t))
          (partialEta (polyPRad κ ν (4 / 3) β) (ε * δ) (ε * η) * ε) η := by
        rw [partialEta_def]
        simpa only [Function.comp_def, mul_one] using
          hdiff_rad'.hasDerivAt.comp η ((hasDerivAt_id' η).const_mul ε)
      have hR : HasDerivAt (fun t ↦ ε ^ ((4 : ℝ) / 3) * polyFRad κ ν (4 / 3) β δ t - κ / (4 / 3))
          (ε ^ ((4 : ℝ) / 3) * partialEta (polyPRad κ ν (4 / 3) β) δ η) η := by
        rw [partialEta_def]
        simpa [polyFRad_def] using
          ((hdiff_rad.hasDerivAt.const_add (κ / (4 / 3))).const_mul (ε ^ ((4 : ℝ) / 3))).sub_const
            (κ / (4 / 3))
      have heq_d : partialEta (polyPRad κ ν (4 / 3) β) (ε * δ) (ε * η) * ε =
          ε ^ ((4 : ℝ) / 3) * partialEta (polyPRad κ ν (4 / 3) β) δ η := by
        rw [← hL.deriv, hsc.deriv_eq, hR.deriv]
      have hpow : ε ^ ((1 : ℝ) / 3) * ε = ε ^ ((4 : ℝ) / 3) := by
        conv_rhs => rw [show (4 : ℝ) / 3 = 1 / 3 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]
      exact mul_right_cancel₀ hε.ne' (by rw [heq_d, mul_right_comm, hpow])
    have hdiff_p : (polyPTan κ ν (4 / 3) β (ε * δ) (ε * η) -
          polyPRad κ ν (4 / 3) β (ε * δ) (ε * η)) / (ε * η - ε * δ) =
        ε ^ ((1 : ℝ) / 3) *
          ((polyPTan κ ν (4 / 3) β δ η - polyPRad κ ν (4 / 3) β δ η) / (η - δ)) := by
      rw [polyPTan_sub_polyPRad_div (mul_pos hε hη) (Ne.symm hEq'),
        polyPTan_sub_polyPRad_div hη (Ne.symm hEq), mul_div_mul_left δ η hε.ne',
        Real.mul_rpow hε.le hη.le]
      rw [show (4 : ℝ) / 3 - 1 = 1 / 3 by norm_num]; ring
    rw [bHat_of_ne hEq', bHat_of_ne hEq, hpe, mul_div_assoc, hdiff_p]
    have hpow : ε ^ (-(1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hε]; norm_num
    calc ε ^ (-(1 : ℝ) / 3) * (2 * (ε ^ ((1 : ℝ) / 3) *
          ((polyPTan κ ν (4 / 3) β δ η - polyPRad κ ν (4 / 3) β δ η) / (η - δ))) +
          3 * (ε ^ ((1 : ℝ) / 3) * partialEta (polyPRad κ ν (4 / 3) β) δ η))
        = (ε ^ (-(1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)) *
            (2 * (polyPTan κ ν (4 / 3) β δ η - polyPRad κ ν (4 / 3) β δ η) / (η - δ) +
              3 * partialEta (polyPRad κ ν (4 / 3) β) δ η) := by ring
      _ = 2 * (polyPTan κ ν (4 / 3) β δ η - polyPRad κ ν (4 / 3) β δ η) / (η - δ) +
            3 * partialEta (polyPRad κ ν (4 / 3) β) δ η := by rw [hpow, one_mul]

end HomologousAnsatz

/-! ### 2. Exact Global Expanding Solution of `\label{eqphi}` (`α > 0`) -/

section ExpandingScale

/-- Parametric time map `t(s) = (s + sinh s cosh s) / √(2 c)` for the expanding scale factor
ODE `\label{eqphi}` with `c = (4π G / 3) K α > 0` (`Polytropic_prestressed12.tex`, line 1982). -/
def expandingTime (c s : ℝ) : ℝ := (s + Real.sinh s * Real.cosh s) / Real.sqrt (2 * c)

/-- Defining equation for `expandingTime`. -/
theorem expandingTime_def (c s : ℝ) :
    expandingTime c s = (s + Real.sinh s * Real.cosh s) / Real.sqrt (2 * c) := rfl

/-- `expandingTime c 0 = 0`. -/
@[simp, grind =]
theorem expandingTime_zero (c : ℝ) : expandingTime c 0 = 0 := by simp [expandingTime_def]

/-- Oddness of `expandingTime c`. -/
theorem expandingTime_neg (c s : ℝ) : expandingTime c (-s) = -expandingTime c s := by
  simp [expandingTime_def, Real.sinh_neg, Real.cosh_neg]; ring

/-- Derivative `t'(s) = 2 cosh²(s) / √(2 c)`. -/
theorem hasDerivAt_expandingTime (c s : ℝ) :
    HasDerivAt (expandingTime c) (2 * Real.cosh s ^ 2 / Real.sqrt (2 * c)) s := by
  have h := ((hasDerivAt_id' s).add
    ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s))).div_const (Real.sqrt (2 * c))
  refine h.congr_deriv ?_
  have hch := Real.cosh_sq_sub_sinh_sq s
  congr 1; linarith

/-- `expandingTime c` is strictly increasing on `ℝ` for `c > 0`. -/
theorem strictMono_expandingTime {c : ℝ} (hc : 0 < c) : StrictMono (expandingTime c) :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [(hasDerivAt_expandingTime c s).deriv]
    exact div_pos (mul_pos two_pos (sq_pos_of_pos (Real.cosh_pos s)))
      (Real.sqrt_pos.mpr (by positivity))

/-- `expandingTime c` is strictly increasing on `[0, ∞)` for `c > 0`. -/
theorem strictMonoOn_expandingTime {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (expandingTime c) (Set.Ici 0) :=
  (strictMono_expandingTime hc).strictMonoOn _

/-- `expandingTime c s → +∞` as `s → +∞` for `c > 0`. -/
theorem tendsto_expandingTime_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (expandingTime c) atTop atTop := by
  have hsq : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by positivity)
  have hlin : Tendsto (fun s : ℝ ↦ s / Real.sqrt (2 * c)) atTop atTop :=
    Filter.Tendsto.atTop_div_const hsq tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [expandingTime_def]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (Real.sinh_nonneg_iff.mpr hs) (Real.cosh_pos s).le))
    hsq.le

/-- `expandingTime c s → -∞` as `s → -∞` for `c > 0`. -/
theorem tendsto_expandingTime_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (expandingTime c) atBot atBot := by
  have h := tendsto_neg_atTop_atBot.comp
    ((tendsto_expandingTime_atTop hc).comp tendsto_neg_atBot_atTop)
  refine h.congr fun s ↦ ?_
  simp only [Function.comp_apply, expandingTime_neg, neg_neg]

/-- `expandingTime c : ℝ → ℝ` is a global bijection for `c > 0`. -/
theorem bijective_expandingTime {c : ℝ} (hc : 0 < c) : Function.Bijective (expandingTime c) :=
  ⟨(strictMono_expandingTime hc).injective,
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_expandingTime c s).continuousAt).surjective
      (tendsto_expandingTime_atTop hc) (tendsto_expandingTime_atBot hc)⟩

/-- `expandingTime c` maps `[0, ∞)` bijectively onto `[0, ∞)` for `c > 0`. -/
theorem bijOn_expandingTime_Ici {c : ℝ} (hc : 0 < c) :
    Set.BijOn (expandingTime c) (Set.Ici 0) (Set.Ici 0) := by
  refine ⟨fun s hs ↦ ?_, (strictMono_expandingTime hc).injective.injOn, fun t ht ↦ ?_⟩
  · simpa [expandingTime_zero] using (strictMono_expandingTime hc).monotone hs
  · obtain ⟨s, rfl⟩ := (bijective_expandingTime hc).2 t
    refine ⟨s, ?_, rfl⟩
    rw [Set.mem_Ici]
    by_contra hlt
    push Not at hlt
    have : expandingTime c s < 0 := by
      simpa [expandingTime_zero] using strictMono_expandingTime hc hlt
    linarith [Set.mem_Ici.mp ht]

/-- Inverse parameter `s(t)` of `expandingTime c` on `ℝ`. -/
def expandingParam (c t : ℝ) : ℝ := Function.invFun (expandingTime c) t

/-- Defining equation for `expandingParam`. -/
theorem expandingParam_def (c t : ℝ) : expandingParam c t = Function.invFun (expandingTime c) t :=
  rfl

/-- Right-inverse identity `expandingTime c (expandingParam c t) = t` for `c > 0`. -/
theorem expandingTime_expandingParam {c : ℝ} (hc : 0 < c) (t : ℝ) :
    expandingTime c (expandingParam c t) = t :=
  Function.invFun_eq ((bijective_expandingTime hc).2 t)

/-- Left-inverse identity `expandingParam c (expandingTime c s) = s` for `c > 0`. -/
theorem expandingParam_expandingTime {c : ℝ} (hc : 0 < c) (s : ℝ) :
    expandingParam c (expandingTime c s) = s :=
  Function.leftInverse_invFun (strictMono_expandingTime hc).injective s

/-- `expandingParam c 0 = 0` for `c > 0`. -/
theorem expandingParam_zero {c : ℝ} (hc : 0 < c) : expandingParam c 0 = 0 := by
  nth_rw 1 [← expandingTime_zero c]
  exact expandingParam_expandingTime hc 0

/-- `expandingParam c` is strictly increasing on `ℝ` for `c > 0`. -/
theorem strictMono_expandingParam {c : ℝ} (hc : 0 < c) : StrictMono (expandingParam c) := by
  intro t₁ t₂ hlt
  by_contra hge
  push Not at hge
  have := (strictMono_expandingTime hc).monotone hge
  rw [expandingTime_expandingParam hc, expandingTime_expandingParam hc] at this
  linarith

/-- Nonnegativity of `expandingParam c t` for `t ≥ 0` (`c > 0`). -/
theorem expandingParam_nonneg {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : 0 ≤ expandingParam c t := by
  rw [← expandingParam_zero hc]; exact (strictMono_expandingParam hc).monotone ht

/-- Positivity of `expandingParam c t` for `t > 0` (`c > 0`). -/
theorem expandingParam_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : 0 < expandingParam c t := by
  rw [← expandingParam_zero hc]; exact strictMono_expandingParam hc ht

/-- Continuity of `expandingParam c` on `ℝ` for `c > 0`. -/
theorem continuous_expandingParam {c : ℝ} (hc : 0 < c) : Continuous (expandingParam c) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let s := expandingParam c t
  have h1 : expandingTime c (s - ε) < t := by
    rw [← expandingTime_expandingParam hc t]; exact strictMono_expandingTime hc (by linarith)
  have h2 : t < expandingTime c (s + ε) := by
    rw [← expandingTime_expandingParam hc t]; exact strictMono_expandingTime hc (by linarith)
  let δ := min (t - expandingTime c (s - ε)) (expandingTime c (s + ε) - t)
  refine ⟨δ, lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have hy1 : expandingTime c (s - ε) < y := by
    linarith [min_le_left (t - expandingTime c (s - ε)) (expandingTime c (s + ε) - t)]
  have hy2 : y < expandingTime c (s + ε) := by
    linarith [min_le_right (t - expandingTime c (s - ε)) (expandingTime c (s + ε) - t)]
  have hp1 := strictMono_expandingParam hc hy1
  have hp2 := strictMono_expandingParam hc hy2
  rw [expandingParam_expandingTime hc] at hp1 hp2
  exact ⟨by linarith, by linarith⟩

/-- Derivative `s'(t) = √(2 c) / (2 cosh²(s(t)))` for all `t ∈ ℝ` (`c > 0`). -/
theorem hasDerivAt_expandingParam {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (expandingParam c)
      (Real.sqrt (2 * c) / (2 * Real.cosh (expandingParam c t) ^ 2)) t := by
  have hder := hasDerivAt_expandingTime c (expandingParam c t)
  have hne : 2 * Real.cosh (expandingParam c t) ^ 2 / Real.sqrt (2 * c) ≠ 0 :=
    (div_pos (mul_pos two_pos (sq_pos_of_pos (Real.cosh_pos _)))
      (Real.sqrt_pos.mpr (by positivity))).ne'
  have hinv := hder.of_local_left_inverse (continuous_expandingParam hc).continuousAt hne
    (Eventually.of_forall (expandingTime_expandingParam hc))
  simpa [inv_div] using hinv

/-- `expandingParam c t → +∞` as `t → +∞` for `c > 0`. -/
theorem tendsto_expandingParam_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (expandingParam c) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (expandingTime c M)] with t ht
  simpa [expandingParam_expandingTime hc] using (strictMono_expandingParam hc).monotone ht

/-- Exact global expanding solution `ω(t) = cosh²(s(t))` of `ω² ω'' = c > 0` with `ω(0) = 1`,
`ω'(0) = 0` (`\label{eqphi}`, `Polytropic_prestressed12.tex`, lines 1972 & 1982). -/
def expandingScale (c t : ℝ) : ℝ := Real.cosh (expandingParam c t) ^ 2

/-- Defining equation for `expandingScale`. -/
theorem expandingScale_def (c t : ℝ) :
    expandingScale c t = Real.cosh (expandingParam c t) ^ 2 := rfl

/-- Initial value `expandingScale c 0 = 1` for `c > 0`. -/
theorem expandingScale_zero {c : ℝ} (hc : 0 < c) : expandingScale c 0 = 1 := by
  simp [expandingScale_def, expandingParam_zero hc]

/-- Lower bound `1 ≤ expandingScale c t` for all `c, t`. -/
theorem one_le_expandingScale (c t : ℝ) : 1 ≤ expandingScale c t := by
  rw [expandingScale_def]
  have h := Real.one_le_cosh (expandingParam c t)
  nlinarith

/-- Strict bound `1 < expandingScale c t` for `t ≠ 0` and `c > 0`. -/
theorem one_lt_expandingScale {c t : ℝ} (hc : 0 < c) (ht : t ≠ 0) : 1 < expandingScale c t := by
  rw [expandingScale_def]
  have hs : expandingParam c t ≠ 0 := fun h ↦ ht <| by
    rw [← expandingTime_expandingParam hc t, h, expandingTime_zero]
  have hsh : Real.sinh (expandingParam c t) ≠ 0 := by rwa [ne_eq, Real.sinh_eq_zero]
  have hsq := Real.cosh_sq_sub_sinh_sq (expandingParam c t)
  nlinarith [sq_pos_of_ne_zero hsh]

/-- Positivity `0 < expandingScale c t` for all `c, t`. -/
theorem expandingScale_pos (c t : ℝ) : 0 < expandingScale c t :=
  lt_of_lt_of_le zero_lt_one (one_le_expandingScale c t)

/-- First derivative `ω'(t) = √(2 c) tanh(s(t))` on all of `ℝ` (`c > 0`). -/
theorem hasDerivAt_expandingScale {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (expandingScale c) (Real.sqrt (2 * c) * Real.tanh (expandingParam c t)) t := by
  have h1 : HasDerivAt (fun s ↦ Real.cosh s ^ 2)
      (2 * Real.cosh (expandingParam c t) * Real.sinh (expandingParam c t))
      (expandingParam c t) := by
    refine ((Real.hasDerivAt_cosh (expandingParam c t)).pow 2).congr_deriv ?_; ring
  have hcomp : HasDerivAt (expandingScale c) _ t := h1.comp t (hasDerivAt_expandingParam hc t)
  refine hcomp.congr_deriv ?_
  have hch := (Real.cosh_pos (expandingParam c t)).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Initial velocity `deriv (expandingScale c) 0 = 0` for `c > 0`. -/
theorem deriv_expandingScale_zero {c : ℝ} (hc : 0 < c) : deriv (expandingScale c) 0 = 0 := by
  rw [(hasDerivAt_expandingScale hc 0).deriv, expandingParam_zero hc, Real.tanh_zero, mul_zero]

/-- Strict expansion `0 < deriv (expandingScale c) t` for `t > 0` (`c > 0`). -/
theorem deriv_expandingScale_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < deriv (expandingScale c) t := by
  rw [(hasDerivAt_expandingScale hc t).deriv, Real.tanh_eq_sinh_div_cosh]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (div_pos (Real.sinh_pos_iff.mpr (expandingParam_pos hc ht)) (Real.cosh_pos _))

/-- Strict increase of `expandingScale c` on `[0, ∞)` (`c > 0`). -/
theorem strictMonoOn_expandingScale {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (expandingScale c) (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_expandingScale hc t).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((hasDerivAt_expandingScale hc t).deriv.symm ▸
      hasDerivAt_expandingScale hc t).hasDerivWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; exact deriv_expandingScale_pos hc ht

private lemma hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext fun x ↦
    Real.tanh_eq_sinh_div_cosh x
  rw [heq]
  refine ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne').congr_deriv
    ?_
  have hch := Real.cosh_sq_sub_sinh_sq s
  congr 1; linarith

/-- Second derivative `ω''(t) = c / ω(t)²` on all of `ℝ` (`c > 0`). -/
theorem hasDerivAt_deriv_expandingScale {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (deriv (expandingScale c)) (c / expandingScale c t ^ 2) t := by
  have heq : deriv (expandingScale c) =
      fun τ ↦ Real.sqrt (2 * c) * Real.tanh (expandingParam c τ) :=
    funext fun τ ↦ (hasDerivAt_expandingScale hc τ).deriv
  rw [heq]
  have hcomp := ((hasDerivAt_tanh (expandingParam c t)).comp t
    (hasDerivAt_expandingParam hc t)).const_mul (Real.sqrt (2 * c))
  refine hcomp.congr_deriv ?_
  have hch := (Real.cosh_pos (expandingParam c t)).ne'
  have hsq : Real.sqrt (2 * c) * Real.sqrt (2 * c) = 2 * c := Real.mul_self_sqrt (by positivity)
  rw [expandingScale_def]
  calc Real.sqrt (2 * c) * (1 / Real.cosh (expandingParam c t) ^ 2 *
        (Real.sqrt (2 * c) / (2 * Real.cosh (expandingParam c t) ^ 2)))
      = (Real.sqrt (2 * c) * Real.sqrt (2 * c)) /
          (2 * (Real.cosh (expandingParam c t) ^ 2) ^ 2) := by field_simp
    _ = c / (Real.cosh (expandingParam c t) ^ 2) ^ 2 := by rw [hsq]; field_simp

/-- `expandingScale c` is `C²` on `ℝ` for `c > 0`. -/
theorem contDiff_expandingScale {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (expandingScale c) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_expandingScale hc t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_expandingScale hc t).differentiableAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiff_zero]
  have heq : deriv (deriv (expandingScale c)) = fun t ↦ c / expandingScale c t ^ 2 :=
    funext fun t ↦ (hasDerivAt_deriv_expandingScale hc t).deriv
  rw [heq]
  have hcont : Continuous (expandingScale c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expandingScale hc t).continuousAt
  exact continuous_const.div (hcont.pow 2) fun t ↦ pow_ne_zero 2 (expandingScale_pos c t).ne'

/-- Scale-factor ODE `\label{eqphi}`: `ω(t)² ω''(t) = c` on `ℝ` (`c > 0`). -/
theorem expandingScale_ode {c : ℝ} (hc : 0 < c) (t : ℝ) :
    expandingScale c t ^ 2 * deriv (deriv (expandingScale c)) t = c := by
  rw [(hasDerivAt_deriv_expandingScale hc t).deriv,
    mul_div_cancel₀ _ (pow_ne_zero 2 (expandingScale_pos c t).ne')]

/-- Global expansion `expandingScale c t → +∞` as `t → +∞` (`c > 0`). -/
theorem tendsto_expandingScale_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (expandingScale c) atTop atTop := by
  have hcosh : Tendsto (fun s : ℝ ↦ Real.cosh s ^ 2) atTop atTop := by
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp s / 2) atTop atTop :=
      Filter.Tendsto.atTop_div_const two_pos Real.tendsto_exp_atTop
    refine tendsto_atTop_mono (fun s ↦ ?_) hexp
    have h1 : Real.exp s / 2 ≤ Real.cosh s := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
    have h2 : Real.cosh s ≤ Real.cosh s ^ 2 := by nlinarith [Real.one_le_cosh s]
    exact h1.trans h2
  exact hcosh.comp (tendsto_expandingParam_atTop hc)

private lemma locallyLipschitzOn_scaleField (c : ℝ) :
    LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.1} (fun p : ℝ × ℝ ↦ (p.2, c / p.1 ^ 2)) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 < p.1} := by
    intro p hp q hq a b ha hb hab
    change 0 < a * p.1 + b * q.1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp only [zero_mul, zero_add, hab, one_mul]; exact hq
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp) (mul_nonneg hb hq.le)
  have hc1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, c / p.1 ^ 2)) {p : ℝ × ℝ | 0 < p.1} :=
    contDiffOn_snd.prodMk (contDiffOn_const.div (contDiffOn_fst.pow 2) fun _ hp ↦
      pow_ne_zero 2 hp.ne')
  exact hc1.locallyLipschitzOn hconv

/-- Uniqueness of the positive global solution to `ω² ω'' = c > 0` with `ω(0) = 1`, `ω'(0) = 0`
on `[0, ∞)` (`Polytropic_prestressed12.tex`, line 1982). -/
theorem eqOn_expandingScale_of_ode {c : ℝ} {ω ω' : ℝ → ℝ} (hc : 0 < c)
    (hω0 : ω 0 = 1) (hω'0 : ω' 0 = 0)
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < ω t)
    (hdω : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ω (ω' t) (Set.Ici 0) t)
    (hdω' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ω' (c / ω t ^ 2) (Set.Ici 0) t) :
    Set.EqOn ω (expandingScale c) (Set.Ici 0) := by
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, c / p.1 ^ 2)
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1}
  have hx : ODE.IsGlobalForwardODESol v Ω (1, 0) (fun t ↦ (ω t, ω' t)) :=
    ⟨Prod.ext hω0 hω'0, fun t ht ↦ hpos t ht, fun t ht ↦ (hdω t ht).prodMk (hdω' t ht)⟩
  have hy : ODE.IsGlobalForwardODESol v Ω (1, 0)
      (fun t ↦ (expandingScale c t, deriv (expandingScale c) t)) :=
    ⟨Prod.ext (expandingScale_zero hc) (deriv_expandingScale_zero hc),
      fun t _ ↦ expandingScale_pos c t,
      fun t _ ↦
        have hd1 := hasDerivAt_expandingScale hc t
        have hd2 := hasDerivAt_deriv_expandingScale hc t
        (hd1.deriv.symm ▸ hd1.hasDerivWithinAt).prodMk hd2.hasDerivWithinAt⟩
  intro t ht
  exact congrArg Prod.fst (ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_scaleField c)
    hx hy ht)

end ExpandingScale

/-! ### 3. Collapsing Solution of `\label{eqphi}` (`α < 0`) -/

section CollapsingScale

/-- Finite collapse time `T(a) = π / (2 √(2 a))` for `\label{eqphi}` with `c = -a < 0`. -/
def collapsingHorizon (a : ℝ) : ℝ := Real.pi / (2 * Real.sqrt (2 * a))

/-- Defining equation for `collapsingHorizon`. -/
theorem collapsingHorizon_def (a : ℝ) :
    collapsingHorizon a = Real.pi / (2 * Real.sqrt (2 * a)) := rfl

/-- Positivity of `collapsingHorizon a` for `a > 0`. -/
theorem collapsingHorizon_pos {a : ℝ} (ha : 0 < a) : 0 < collapsingHorizon a :=
  div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Parametric time map `t(s) = (s + sin s cos s) / √(2 a)` for the collapsing scale factor ODE
`\label{eqphi}` with `c = -a < 0` (`Polytropic_prestressed12.tex`, line 1982). -/
def collapsingTime (a s : ℝ) : ℝ := (s + Real.sin s * Real.cos s) / Real.sqrt (2 * a)

/-- Defining equation for `collapsingTime`. -/
theorem collapsingTime_def (a s : ℝ) :
    collapsingTime a s = (s + Real.sin s * Real.cos s) / Real.sqrt (2 * a) := rfl

/-- `collapsingTime a 0 = 0`. -/
@[simp, grind =]
theorem collapsingTime_zero (a : ℝ) : collapsingTime a 0 = 0 := by simp [collapsingTime_def]

/-- Endpoint value `collapsingTime a (π / 2) = collapsingHorizon a`. -/
theorem collapsingTime_half_pi (a : ℝ) :
    collapsingTime a (Real.pi / 2) = collapsingHorizon a := by
  simp [collapsingTime_def, collapsingHorizon_def, Real.cos_pi_div_two]; ring

/-- Endpoint value `collapsingTime a (-(π / 2)) = -collapsingHorizon a`. -/
theorem collapsingTime_neg_half_pi (a : ℝ) :
    collapsingTime a (-(Real.pi / 2)) = -collapsingHorizon a := by
  simp [collapsingTime_def, collapsingHorizon_def, Real.cos_pi_div_two]; ring

/-- Derivative `t'(s) = 2 cos²(s) / √(2 a)`. -/
theorem hasDerivAt_collapsingTime (a s : ℝ) :
    HasDerivAt (collapsingTime a) (2 * Real.cos s ^ 2 / Real.sqrt (2 * a)) s := by
  have h := ((hasDerivAt_id' s).add ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))).div_const
    (Real.sqrt (2 * a))
  refine h.congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq s
  congr 1; linarith

/-- `collapsingTime a` is strictly increasing on `[-π / 2, π / 2]` for `a > 0`. -/
theorem strictMonoOn_collapsingTime {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (collapsingTime a) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun s _ ↦ (hasDerivAt_collapsingTime a s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_collapsingTime a s).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  exact div_pos (mul_pos two_pos (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hs)))
    (Real.sqrt_pos.mpr (by positivity))

private lemma bijOn_collapsingTime_Ioo {a : ℝ} (ha : 0 < a) :
    Set.BijOn (collapsingTime a) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) := by
  have hmono := strictMonoOn_collapsingTime ha
  have hpi : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨fun s hs ↦ ?_, (hmono.mono Set.Ioo_subset_Icc_self).injOn, fun t ht ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← collapsingTime_neg_half_pi a]
      exact hmono ⟨le_rfl, hpi⟩ (Set.Ioo_subset_Icc_self hs) hs.1
    · rw [← collapsingTime_half_pi a]
      exact hmono (Set.Ioo_subset_Icc_self hs) ⟨hpi, le_rfl⟩ hs.2
  · have hcont : ContinuousOn (collapsingTime a) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      fun s _ ↦ (hasDerivAt_collapsingTime a s).continuousAt.continuousWithinAt
    have hmem : t ∈ Set.Icc (collapsingTime a (-(Real.pi / 2))) (collapsingTime a (Real.pi / 2)) :=
      by rw [collapsingTime_neg_half_pi, collapsingTime_half_pi]; exact ⟨ht.1.le, ht.2.le⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hpi hcont hmem
    refine ⟨s, ⟨?_, ?_⟩, hst⟩
    · exact lt_of_le_of_ne hs.1 fun h ↦ by
        rw [← h, collapsingTime_neg_half_pi] at hst; linarith [ht.1]
    · exact lt_of_le_of_ne hs.2 fun h ↦ by
        rw [h, collapsingTime_half_pi] at hst; linarith [ht.2]

/-- `collapsingTime a` maps `[0, π / 2)` bijectively onto `[0, collapsingHorizon a)` for `a > 0`. -/
theorem bijOn_collapsingTime_Ico {a : ℝ} (ha : 0 < a) :
    Set.BijOn (collapsingTime a) (Set.Ico 0 (Real.pi / 2)) (Set.Ico 0 (collapsingHorizon a)) := by
  have hmono := strictMonoOn_collapsingTime ha
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hsub : Set.Ico 0 (Real.pi / 2) ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦
    ⟨by linarith [hs.1], hs.2.le⟩
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, (hmono.mono hsub).injOn, fun t ht ↦ ?_⟩
  · rw [← collapsingTime_zero a]
    exact (hmono.monotoneOn) ⟨by linarith, hpi.le⟩ (hsub hs) hs.1
  · rw [← collapsingTime_half_pi a]
    exact hmono (hsub hs) ⟨by linarith, le_rfl⟩ hs.2
  · obtain ⟨s, hs, hst⟩ := (bijOn_collapsingTime_Ioo ha).2.2
      ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
    refine ⟨s, ⟨?_, hs.2⟩, hst⟩
    by_contra hlt
    push Not at hlt
    have : collapsingTime a s < 0 := by
      rw [← collapsingTime_zero a]
      exact hmono (Set.Ioo_subset_Icc_self hs) ⟨by linarith, hpi.le⟩ hlt
    linarith [ht.1]

/-- Inverse parameter `s(t)` of `collapsingTime a` on
`(-collapsingHorizon a, collapsingHorizon a)`. -/
def collapsingParam (a t : ℝ) : ℝ :=
  Function.invFunOn (collapsingTime a) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) t

/-- Defining equation for `collapsingParam`. -/
theorem collapsingParam_def (a t : ℝ) :
    collapsingParam a t =
      Function.invFunOn (collapsingTime a) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) t := rfl

/-- `collapsingParam a t ∈ (-π / 2, π / 2)` for `t ∈ (-T, T)` (`a > 0`). -/
theorem collapsingParam_mem_Ioo {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    collapsingParam a t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Function.invFunOn_mem ((bijOn_collapsingTime_Ioo ha).2.2 ht)

/-- Right-inverse identity `collapsingTime a (collapsingParam a t) = t` on `(-T, T)`. -/
theorem collapsingTime_collapsingParam {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    collapsingTime a (collapsingParam a t) = t :=
  Function.invFunOn_eq ((bijOn_collapsingTime_Ioo ha).2.2 ht)

/-- Left-inverse identity `collapsingParam a (collapsingTime a s) = s` on `(-π / 2, π / 2)`. -/
theorem collapsingParam_collapsingTime {a s : ℝ} (ha : 0 < a)
    (hs : s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    collapsingParam a (collapsingTime a s) = s := by
  have ht := (bijOn_collapsingTime_Ioo ha).1 hs
  exact (bijOn_collapsingTime_Ioo ha).2.1 (collapsingParam_mem_Ioo ha ht) hs
    (collapsingTime_collapsingParam ha ht)

/-- `collapsingParam a 0 = 0` for `a > 0`. -/
theorem collapsingParam_zero {a : ℝ} (ha : 0 < a) : collapsingParam a 0 = 0 := by
  nth_rw 1 [← collapsingTime_zero a]
  exact collapsingParam_collapsingTime ha ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩

private lemma strictMonoOn_collapsingParam {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (collapsingParam a) (Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hge
  push Not at hge
  have h := (strictMonoOn_collapsingTime ha).monotoneOn
    (Set.Ioo_subset_Icc_self (collapsingParam_mem_Ioo ha ht₂))
    (Set.Ioo_subset_Icc_self (collapsingParam_mem_Ioo ha ht₁)) hge
  rw [collapsingTime_collapsingParam ha ht₂, collapsingTime_collapsingParam ha ht₁] at h
  linarith

private lemma continuousAt_collapsingParam {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    ContinuousAt (collapsingParam a) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let s := collapsingParam a t
  have hs := collapsingParam_mem_Ioo ha ht
  let m := min (Real.pi / 2 - s) (s + Real.pi / 2)
  let δ₁ := min ε m / 2
  have hδ₁ : 0 < δ₁ := half_pos (lt_min hε (lt_min (by linarith [hs.2]) (by linarith [hs.1])))
  have hδ₁_eps : δ₁ < ε := by dsimp only [δ₁, m]; linarith [min_le_left ε m]
  have hδ₁_hi : δ₁ < Real.pi / 2 - s := by
    dsimp only [δ₁, m]
    linarith [hs.2, min_le_right ε (min (Real.pi / 2 - s) (s + Real.pi / 2)),
      min_le_left (Real.pi / 2 - s) (s + Real.pi / 2)]
  have hδ₁_lo : δ₁ < s + Real.pi / 2 := by
    dsimp only [δ₁, m]
    linarith [hs.1, min_le_right ε (min (Real.pi / 2 - s) (s + Real.pi / 2)),
      min_le_right (Real.pi / 2 - s) (s + Real.pi / 2)]
  have hsm : s - δ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith [hs.2]⟩
  have hsp : s + δ₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hs.1], by linarith⟩
  have ht1 : collapsingTime a (s - δ₁) < t := by
    rw [← collapsingTime_collapsingParam ha ht]
    exact strictMonoOn_collapsingTime ha (Set.Ioo_subset_Icc_self hsm)
      (Set.Ioo_subset_Icc_self hs) (by linarith)
  have ht2 : t < collapsingTime a (s + δ₁) := by
    rw [← collapsingTime_collapsingParam ha ht]
    exact strictMonoOn_collapsingTime ha (Set.Ioo_subset_Icc_self hs)
      (Set.Ioo_subset_Icc_self hsp) (by linarith)
  have htm1 := (bijOn_collapsingTime_Ioo ha).1 hsm
  have htm2 := (bijOn_collapsingTime_Ioo ha).1 hsp
  let δ := min (t - collapsingTime a (s - δ₁)) (collapsingTime a (s + δ₁) - t)
  refine ⟨δ, lt_min (sub_pos.mpr ht1) (sub_pos.mpr ht2), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have hy1 : collapsingTime a (s - δ₁) < y := by
    linarith [min_le_left (t - collapsingTime a (s - δ₁)) (collapsingTime a (s + δ₁) - t)]
  have hy2 : y < collapsingTime a (s + δ₁) := by
    linarith [min_le_right (t - collapsingTime a (s - δ₁)) (collapsingTime a (s + δ₁) - t)]
  have hym : y ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨htm1.1.trans hy1, hy2.trans htm2.2⟩
  have hp1 := strictMonoOn_collapsingParam ha htm1 hym hy1
  have hp2 := strictMonoOn_collapsingParam ha hym htm2 hy2
  rw [collapsingParam_collapsingTime ha hsm] at hp1
  rw [collapsingParam_collapsingTime ha hsp] at hp2
  exact ⟨by linarith, by linarith⟩

/-- Derivative `s'(t) = √(2 a) / (2 cos²(s(t)))` on `(-T, T)` (`a > 0`). -/
theorem hasDerivAt_collapsingParam {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    HasDerivAt (collapsingParam a)
      (Real.sqrt (2 * a) / (2 * Real.cos (collapsingParam a t) ^ 2)) t := by
  have hder := hasDerivAt_collapsingTime a (collapsingParam a t)
  have hcos := Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha ht)
  have hne : 2 * Real.cos (collapsingParam a t) ^ 2 / Real.sqrt (2 * a) ≠ 0 :=
    (div_pos (mul_pos two_pos (sq_pos_of_pos hcos)) (Real.sqrt_pos.mpr (by positivity))).ne'
  have hev : ∀ᶠ y in 𝓝 t, collapsingTime a (collapsingParam a y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
      collapsingTime_collapsingParam ha hy
  simpa [inv_div] using hder.of_local_left_inverse (continuousAt_collapsingParam ha ht) hne hev

/-- Limit `collapsingParam a t → π / 2` as `t → T⁻` (`a > 0`). -/
theorem tendsto_collapsingParam_nhdsLT {a : ℝ} (ha : 0 < a) :
    Tendsto (collapsingParam a) (𝓝[<] collapsingHorizon a) (𝓝 (Real.pi / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let s₀ := max 0 (Real.pi / 2 - ε / 2)
  have hs₀ : s₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [le_max_left 0 (Real.pi / 2 - ε / 2), Real.pi_pos],
      max_lt (half_pos Real.pi_pos) (by linarith)⟩
  have ht₀_lt : collapsingTime a s₀ < collapsingHorizon a := ((bijOn_collapsingTime_Ioo ha).1 hs₀).2
  filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
  have htm : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨((bijOn_collapsingTime_Ioo ha).1 hs₀).1.trans ht.1, ht.2⟩
  have hgt : s₀ < collapsingParam a t := by
    rw [← collapsingParam_collapsingTime ha hs₀]
    exact strictMonoOn_collapsingParam ha ((bijOn_collapsingTime_Ioo ha).1 hs₀) htm ht.1
  have hlt : collapsingParam a t < Real.pi / 2 := (collapsingParam_mem_Ioo ha htm).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right 0 (Real.pi / 2 - ε / 2)], by linarith⟩

/-- Exact finite-time collapsing solution `ω(t) = cos²(s(t))` of `ω² ω'' = -a < 0` on
`[0, collapsingHorizon a)` with `ω(0) = 1`, `ω'(0) = 0` (`\label{eqphi}`, line 1982). -/
def collapsingScale (a t : ℝ) : ℝ := Real.cos (collapsingParam a t) ^ 2

/-- Defining equation for `collapsingScale`. -/
theorem collapsingScale_def (a t : ℝ) :
    collapsingScale a t = Real.cos (collapsingParam a t) ^ 2 := rfl

/-- Initial value `collapsingScale a 0 = 1` for `a > 0`. -/
theorem collapsingScale_zero {a : ℝ} (ha : 0 < a) : collapsingScale a 0 = 1 := by
  simp [collapsingScale_def, collapsingParam_zero ha]

/-- Positivity `0 < collapsingScale a t` on `[0, collapsingHorizon a)` (`a > 0`). -/
theorem collapsingScale_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Set.Ico 0 (collapsingHorizon a)) :
    0 < collapsingScale a t := by
  have htm : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
  exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha htm))

/-- First derivative `ω'(t) = -√(2 a) tan(s(t))` on `(-T, T)` (`a > 0`). -/
theorem hasDerivAt_collapsingScale {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    HasDerivAt (collapsingScale a) (-Real.sqrt (2 * a) * Real.tan (collapsingParam a t)) t := by
  have h1 : HasDerivAt (fun s ↦ Real.cos s ^ 2)
      (-2 * Real.cos (collapsingParam a t) * Real.sin (collapsingParam a t))
      (collapsingParam a t) := by
    refine ((Real.hasDerivAt_cos (collapsingParam a t)).pow 2).congr_deriv ?_; ring
  have hcomp : HasDerivAt (collapsingScale a) _ t := h1.comp t (hasDerivAt_collapsingParam ha ht)
  refine hcomp.congr_deriv ?_
  have hcos := (Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha ht)).ne'
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- Initial velocity `deriv (collapsingScale a) 0 = 0` for `a > 0`. -/
theorem deriv_collapsingScale_zero {a : ℝ} (ha : 0 < a) : deriv (collapsingScale a) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨neg_lt_zero.mpr (collapsingHorizon_pos ha), collapsingHorizon_pos ha⟩
  rw [(hasDerivAt_collapsingScale ha h0).deriv, collapsingParam_zero ha, Real.tan_zero, mul_zero]

/-- Strict collapse `deriv (collapsingScale a) t < 0` on `(0, collapsingHorizon a)` (`a > 0`). -/
theorem deriv_collapsingScale_neg {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo 0 (collapsingHorizon a)) : deriv (collapsingScale a) t < 0 := by
  have htm : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
    ⟨neg_lt_zero.mpr (collapsingHorizon_pos ha), collapsingHorizon_pos ha⟩
  have hs_pos : 0 < collapsingParam a t := by
    rw [← collapsingParam_zero ha]
    exact strictMonoOn_collapsingParam ha h0 htm ht.1
  have hs_mem := collapsingParam_mem_Ioo ha htm
  rw [(hasDerivAt_collapsingScale ha htm).deriv, Real.tan_eq_sin_div_cos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [hs_mem.2, Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo hs_mem
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by positivity)))
    (div_pos hsin hcos)

/-- Strict decrease of `collapsingScale a` on `[0, collapsingHorizon a)` (`a > 0`). -/
theorem strictAntiOn_collapsingScale {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (collapsingScale a) (Set.Ico 0 (collapsingHorizon a)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 (collapsingHorizon a))
    (fun t ht ↦ (hasDerivAt_collapsingScale ha
      ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      have htm : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
        ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
      exact ((hasDerivAt_collapsingScale ha htm).deriv.symm ▸
        hasDerivAt_collapsingScale ha htm).hasDerivWithinAt)
    fun t ht ↦ by rw [interior_Ico] at ht; exact deriv_collapsingScale_neg ha ht

/-- Second derivative `ω''(t) = -a / ω(t)²` on `(-T, T)` (`a > 0`). -/
theorem hasDerivAt_deriv_collapsingScale {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    HasDerivAt (deriv (collapsingScale a)) (-a / collapsingScale a t ^ 2) t := by
  have hev : deriv (collapsingScale a) =ᶠ[𝓝 t]
      fun τ ↦ -Real.sqrt (2 * a) * Real.tan (collapsingParam a τ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦
      (hasDerivAt_collapsingScale ha hτ).deriv
  have hcos := (Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha ht)).ne'
  have hcomp := ((Real.hasDerivAt_tan hcos).comp t
    (hasDerivAt_collapsingParam ha ht)).const_mul (-Real.sqrt (2 * a))
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : Real.sqrt (2 * a) * Real.sqrt (2 * a) = 2 * a := Real.mul_self_sqrt (by positivity)
  rw [collapsingScale_def]
  calc -Real.sqrt (2 * a) * (1 / Real.cos (collapsingParam a t) ^ 2 *
        (Real.sqrt (2 * a) / (2 * Real.cos (collapsingParam a t) ^ 2)))
      = -(Real.sqrt (2 * a) * Real.sqrt (2 * a)) /
          (2 * (Real.cos (collapsingParam a t) ^ 2) ^ 2) := by field_simp
    _ = -a / (Real.cos (collapsingParam a t) ^ 2) ^ 2 := by rw [hsq]; field_simp

/-- Collapsing scale-factor ODE `\label{eqphi}`: `ω(t)² ω''(t) = -a` on `(-T, T)` (`a > 0`). -/
theorem collapsingScale_ode {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)) :
    collapsingScale a t ^ 2 * deriv (deriv (collapsingScale a)) t = -a := by
  have hpos : 0 < collapsingScale a t :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha ht))
  rw [(hasDerivAt_deriv_collapsingScale ha ht).deriv, mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')]

/-- `collapsingScale a` is `C²` on `[0, collapsingHorizon a)` for `a > 0`. -/
theorem contDiffOn_collapsingScale {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (collapsingScale a) (Set.Ico 0 (collapsingHorizon a)) := by
  let U := Set.Ioo (-collapsingHorizon a) (collapsingHorizon a)
  have hU_open : IsOpen U := isOpen_Ioo
  have hsub : Set.Ico 0 (collapsingHorizon a) ⊆ U := fun t ht ↦
    ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
  refine (ContDiffOn.mono ?_ hsub)
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hU_open]
  refine ⟨fun t ht ↦ (hasDerivAt_collapsingScale ha ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hU_open]
  refine ⟨fun t ht ↦
    (hasDerivAt_deriv_collapsingScale ha ht).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  have hcont : ContinuousOn (collapsingScale a) U :=
    fun t ht ↦ (hasDerivAt_collapsingScale ha ht).continuousAt.continuousWithinAt
  exact (continuousOn_const.div (hcont.pow 2) fun t ht ↦
    pow_ne_zero 2 (sq_pos_of_pos
      (Real.cos_pos_of_mem_Ioo (collapsingParam_mem_Ioo ha ht))).ne').congr
    fun t ht ↦ (hasDerivAt_deriv_collapsingScale ha ht).deriv

/-- Finite-time collapse `collapsingScale a t → 0` as `t → collapsingHorizon a⁻` (`a > 0`). -/
theorem tendsto_collapsingScale_nhdsLT {a : ℝ} (ha : 0 < a) :
    Tendsto (collapsingScale a) (𝓝[<] collapsingHorizon a) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ ↦ Real.cos s ^ 2) (Real.pi / 2) :=
    (Real.continuous_cos.pow 2).continuousAt
  change Tendsto ((fun s : ℝ ↦ Real.cos s ^ 2) ∘ collapsingParam a) (𝓝[<] collapsingHorizon a) (𝓝 0)
  simpa [Real.cos_pi_div_two] using hc.tendsto.comp (tendsto_collapsingParam_nhdsLT ha)

/-- Uniqueness of the positive collapsing solution to `ω² ω'' = -a < 0` with `ω(0) = 1`,
`ω'(0) = 0` on `[0, collapsingHorizon a)`. -/
theorem eqOn_collapsingScale_of_ode {a : ℝ} {ω ω' : ℝ → ℝ} (ha : 0 < a)
    (hω0 : ω 0 = 1) (hω'0 : ω' 0 = 0)
    (hpos : ∀ t ∈ Set.Ico 0 (collapsingHorizon a), 0 < ω t)
    (hdω : ∀ t ∈ Set.Ico 0 (collapsingHorizon a),
      HasDerivWithinAt ω (ω' t) (Set.Ico 0 (collapsingHorizon a)) t)
    (hdω' : ∀ t ∈ Set.Ico 0 (collapsingHorizon a),
      HasDerivWithinAt ω' (-a / ω t ^ 2) (Set.Ico 0 (collapsingHorizon a)) t) :
    Set.EqOn ω (collapsingScale a) (Set.Ico 0 (collapsingHorizon a)) := by
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -a / p.1 ^ 2)
  let Ω : Set (ℝ × ℝ) := {p | 0 < p.1}
  have hx : ODE.IsForwardODESolIco v Ω (1, 0) (collapsingHorizon a) (fun t ↦ (ω t, ω' t)) :=
    ⟨collapsingHorizon_pos ha, Prod.ext hω0 hω'0, fun t ht ↦ hpos t ht,
      fun t ht ↦ (hdω t ht).prodMk (hdω' t ht)⟩
  have hy : ODE.IsForwardODESolIco v Ω (1, 0) (collapsingHorizon a)
      (fun t ↦ (collapsingScale a t, deriv (collapsingScale a) t)) :=
    ⟨collapsingHorizon_pos ha,
      Prod.ext (collapsingScale_zero ha) (deriv_collapsingScale_zero ha),
      fun t ht ↦ collapsingScale_pos ha ht,
      fun t ht ↦
        have htm : t ∈ Set.Ioo (-collapsingHorizon a) (collapsingHorizon a) :=
          ⟨by linarith [ht.1, collapsingHorizon_pos ha], ht.2⟩
        have hd1 := hasDerivAt_collapsingScale ha htm
        have hd2 := hasDerivAt_deriv_collapsingScale ha htm
        (hd1.deriv.symm ▸ hd1.hasDerivWithinAt).prodMk hd2.hasDerivWithinAt⟩
  intro t ht
  exact congrArg Prod.fst (ODE.eqOn_Ico_of_locallyLipschitzOn (locallyLipschitzOn_scaleField (-a))
    hx hy ht)

end CollapsingScale

end Papers.arxiv_2104_11126
