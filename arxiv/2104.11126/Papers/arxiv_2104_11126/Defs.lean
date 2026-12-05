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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Eulerian Representation of Elastic Balls and Basic Constitutive Models

Foundational definitions and verified constitutive examples for Section 2 of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`), covering the Eulerian
description of spherically symmetric balls with strongly regular center, the field equations of
self-gravitating motion, elastic and hyperelastic constitutive functions, fluid constitutive
functions, the polytropic fluid model, and the Saint-Venant Kirchhoff elastic model.

## Main declarations

* **Partial derivative calculus on `(0, ∞)²`**:
  - `partialDelta`, `partialEta`: first- and second-variable partial derivatives on `ℝ → ℝ → ℝ`.
  - `partialDelta_eq_fderiv`, `partialEta_eq_fderiv`: identification with directional Fréchet
    derivatives along `(1, 0)` and `(0, 1)`.
  - `contDiffOn_partialDelta`, `contDiffOn_partialEta`: `ContDiffOn ℝ n` regularity from
    `ContDiffOn ℝ (n + 1)` on `Set.Ioi 0 ×ˢ Set.Ioi 0`.
  - `partialEta_partialDelta_eq_partialDelta_partialEta`: Schwarz symmetry of mixed partial
    derivatives for `C²` maps on `Set.Ioi 0 ×ˢ Set.Ioi 0`.
* **Eulerian balls, strong regularity, and field equations**:
  - `ballRegionClosed`, `ballRegionOpen`: the space-time ball domains `Ω_T` and `Ω^*_T`.
  - `IsStronglyRegularBallWith`, `IsStronglyRegularBall`: balls of matter with strongly regular
    center.
  - `enclosedMass`, `newtonianForce`: enclosed mass and self-gravitating Newtonian radial force.
  - `IsBallMotionEq`, `IsSelfGravitatingBall`, `HasComovingVacuumBoundary`: continuity/momentum
    equations and boundary conditions.
* **Elastic constitutive functions and hyperelasticity**:
  - `IsElasticConstitutive`: `C²` regularity on `(0, ∞)²`, center regularity, natural-state
    normalization, and linear-elasticity compatibility.
  - `IsHyperelasticWith`, `IsHyperelastic`: stored energy functions and radial/tangential stress
    relations.
  - `avgDensity`, `IsElasticBallWith`, `IsElasticBall`: average density `η` and homogeneous
    elastic balls.
* **Fluid constitutive functions and polytropic fluids**:
  - `IsFluidConstitutive`, `IsFluidBallWith`, `IsFluidBall`, `IsFluidConstitutive.nu_eq_half`,
    `IsFluidConstitutive.deriv_one`, `IsFluidConstitutive.isHyperelastic`.
  - `polytropicFluidPressure`, `polytropicFluidPRad`, `polytropicFluidPTan`,
    `polytropicFluidRefPressure`, `polytropicFluidStoredEnergy`, and verification of elasticity,
    fluidity, and hyperelasticity for all `κ > 0, γ > 0`.
* **Saint-Venant Kirchhoff constitutive model**:
  - `svkStoredEnergy`, `svkPRad`, `svkPTan`, with proofs of hyperelasticity, elasticity, and
    non-fluidity for `ν < 1 / 2`.

## Source correspondence

* `Polytropic_prestressed12.tex` §2:
  - Definition `\label{strongregball}` — `ballRegionClosed`, `ballRegionOpen`,
    `IsStronglyRegularBallWith`, `IsStronglyRegularBall`.
  - Equations `\label{sssystem}`–`\label{bccond}` — `IsBallMotionEq`, `enclosedMass`,
    `newtonianForce`, `IsSelfGravitatingBall`, `HasComovingVacuumBoundary`.
  - Definition `\label{elasticmaterialmodeldef}` (`\label{regularcentercond}`–
    `\label{hyperelasticconst}`) — `IsElasticConstitutive`, `IsHyperelasticWith`, `IsHyperelastic`.
  - Definition `\label{elasticball}` — `avgDensity`,
    `IsElasticBallWith`, `IsElasticBall`.
* `Polytropic_prestressed12.tex` §2.1:
  - Definition `\label{fluiddef}` and Remark after it —
    `IsFluidConstitutive`, `IsFluidBallWith`, `IsFluidBall`, `IsFluidConstitutive.nu_eq_half`,
    `IsFluidConstitutive.deriv_one`, `IsFluidConstitutive.isHyperelastic`.
  - Equations `\label{constpolyfluid}`–`\label{polystored}` — `polytropicFluidPressure`,
    `polytropicFluidPRad`, `polytropicFluidPTan`, `polytropicFluidRefPressure`,
    `polytropicFluidStoredEnergy`, `isElasticConstitutive_polytropicFluid`,
    `isFluidConstitutive_polytropicFluid`, `isHyperelasticWith_polytropicFluid`.
* `Polytropic_prestressed12.tex` §2.2:
  - Equation `\label{SVK}` — `svkStoredEnergy`, `svkPRad`, `svkPTan`,
    `isHyperelasticWith_svk`, `isElasticConstitutive_svk`, `not_isFluidConstitutive_svk`.

## Formalization Notes

* In Definition `\label{elasticmaterialmodeldef}` (`Polytropic_prestressed12.tex`, line 296), the
  Poisson ratio range is printed as $1 < \nu \le 1/2$, which is an empty interval; throughout the
  rest of the paper (Abstract, Definition `\label{polytropicdef}`), the
  intended condition is $-1 < \nu \le 1/2$, which `IsElasticConstitutive` adopts.
* In `\label{polystored}` (`Polytropic_prestressed12.tex`, line 512), the stored energy formula for
  polytropic fluids is written as $\frac{\kappa}{\gamma}(\frac{\delta^{\gamma-1}-1}{\gamma-1} +
  \delta^{-1} - 1)$ without explicitly separating the $\gamma = 1$ logarithmic branch
  $\kappa(\log\delta + \delta^{-1} - 1)$ (which is written out explicitly later in `\label{W}` and
  Table `\label{wpoly}`). Here `polytropicFluidStoredEnergy` handles `γ = 1` by the logarithmic
  formula so that hyperelasticity holds for all `κ > 0` and `γ > 0`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### 1. Partial Derivatives and Regularity on `(0, ∞)²` -/

section PartialDeriv

private lemma isOpen_posProd : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.prod isOpen_Ioi

private lemma contDiffOn_fst_pos {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_fst

private lemma contDiffOn_snd_pos {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_snd

private lemma contDiffOn_fst_rpow {p : ℝ} {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ x.1 ^ p) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_fst_pos.rpow_const_of_ne fun _ hx ↦ hx.1.ne'

private lemma contDiffOn_snd_rpow {p : ℝ} {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ x.2 ^ p) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_snd_pos.rpow_const_of_ne fun _ hx ↦ hx.2.ne'

private lemma contDiffOn_fst_inv {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ x.1⁻¹) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_fst_pos.inv fun _ hx ↦ hx.1.ne'

private lemma contDiffOn_fst_pow_inv {k : ℕ} {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun x : ℝ × ℝ ↦ (x.1 ^ k)⁻¹) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (contDiffOn_fst_pos.pow k).inv fun _ hx ↦ pow_ne_zero k hx.1.ne'

private lemma hasDerivAt_const_mul_rpow {x c p : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun s ↦ c * s ^ p) (c * p * x ^ (p - 1)) x := by
  simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hx)).const_mul c

private lemma deriv_two_rpow {x c₁ p₁ c₂ p₂ : ℝ} (hx : x ≠ 0) :
    deriv (fun s ↦ c₁ * s ^ p₁ + c₂ * s ^ p₂) x =
      c₁ * p₁ * x ^ (p₁ - 1) + c₂ * p₂ * x ^ (p₂ - 1) :=
  ((hasDerivAt_const_mul_rpow hx).add (hasDerivAt_const_mul_rpow hx)).deriv

private lemma deriv_three_rpow {x c₁ p₁ c₂ p₂ c₃ p₃ : ℝ} (hx : x ≠ 0) :
    deriv (fun s ↦ c₁ * s ^ p₁ + c₂ * s ^ p₂ + c₃ * s ^ p₃) x =
      c₁ * p₁ * x ^ (p₁ - 1) + c₂ * p₂ * x ^ (p₂ - 1) + c₃ * p₃ * x ^ (p₃ - 1) :=
  (((hasDerivAt_const_mul_rpow hx).add (hasDerivAt_const_mul_rpow hx)).add
    (hasDerivAt_const_mul_rpow hx)).deriv

private lemma deriv_two_rpow_add_const {x c₁ p₁ c₂ p₂ c₀ : ℝ} (hx : x ≠ 0) :
    deriv (fun s ↦ c₁ * s ^ p₁ + c₂ * s ^ p₂ + c₀) x =
      c₁ * p₁ * x ^ (p₁ - 1) + c₂ * p₂ * x ^ (p₂ - 1) :=
  (((hasDerivAt_const_mul_rpow hx).add (hasDerivAt_const_mul_rpow hx)).add
    (hasDerivAt_const x c₀)).deriv.trans (add_zero _)

private lemma deriv_five_rpow_add_const {x c₁ p₁ c₂ p₂ c₃ p₃ c₄ p₄ c₅ p₅ c₀ : ℝ}
    (hx : x ≠ 0) :
    deriv (fun s ↦ c₁ * s ^ p₁ + c₂ * s ^ p₂ + c₃ * s ^ p₃ +
        c₄ * s ^ p₄ + c₅ * s ^ p₅ + c₀) x =
      c₁ * p₁ * x ^ (p₁ - 1) + c₂ * p₂ * x ^ (p₂ - 1) + c₃ * p₃ * x ^ (p₃ - 1) +
        c₄ * p₄ * x ^ (p₄ - 1) + c₅ * p₅ * x ^ (p₅ - 1) :=
  ((((((hasDerivAt_const_mul_rpow hx).add (hasDerivAt_const_mul_rpow hx)).add
    (hasDerivAt_const_mul_rpow hx)).add (hasDerivAt_const_mul_rpow hx)).add
    (hasDerivAt_const_mul_rpow hx)).add (hasDerivAt_const x c₀)).deriv.trans (add_zero _)

private lemma pos_mul_rpow {x p q : ℝ} (hx : 0 < x) (hpq : 1 + p = q) :
    x * x ^ p = x ^ q := by
  calc
    x * x ^ p = x ^ (1 : ℝ) * x ^ p := by rw [Real.rpow_one]
    _ = x ^ (1 + p) := (Real.rpow_add hx _ _).symm
    _ = x ^ q := by rw [hpq]

private lemma pos_sq_mul_rpow {x p q : ℝ} (hx : 0 < x) (hpq : 2 + p = q) :
    x ^ 2 * x ^ p = x ^ q := by
  calc
    x ^ 2 * x ^ p = x ^ (2 : ℝ) * x ^ p := by norm_cast
    _ = x ^ (2 + p) := (Real.rpow_add hx _ _).symm
    _ = x ^ q := by rw [hpq]

private lemma pos_rpow_mul_rpow {x p q r : ℝ} (hx : 0 < x) (hpqr : p + q = r) :
    x ^ p * x ^ q = x ^ r := by
  rw [← Real.rpow_add hx, hpqr]

/-- Partial derivative with respect to the first variable (`δ`). -/
def partialDelta (f : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  deriv (fun s ↦ f s η) δ

/-- Defining equation for `partialDelta`. -/
theorem partialDelta_def (f : ℝ → ℝ → ℝ) (δ η : ℝ) :
    partialDelta f δ η = deriv (fun s ↦ f s η) δ := rfl

/-- Partial derivative with respect to the second variable (`η`). -/
def partialEta (f : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  deriv (f δ) η

/-- Defining equation for `partialEta`. -/
theorem partialEta_def (f : ℝ → ℝ → ℝ) (δ η : ℝ) :
    partialEta f δ η = deriv (f δ) η := rfl

/-- Evaluating `partialDelta` from an explicit `HasDerivAt` witness along the first variable. -/
theorem partialDelta_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {δ η d : ℝ}
    (hf : HasDerivAt (fun s ↦ f s η) d δ) :
    partialDelta f δ η = d :=
  hf.deriv

/-- Evaluating `partialEta` from an explicit `HasDerivAt` witness along the second variable. -/
theorem partialEta_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {δ η d : ℝ}
    (hf : HasDerivAt (f δ) d η) :
    partialEta f δ η = d :=
  hf.deriv

/-- `partialDelta` agrees with the directional Fréchet derivative along `(1, 0)` where `f` is
differentiable. -/
theorem partialDelta_eq_fderiv {f : ℝ → ℝ → ℝ} {δ η : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (δ, η)) :
    partialDelta f δ η = fderiv ℝ (Function.uncurry f) (δ, η) (1, 0) :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry hf).deriv

/-- `partialEta` agrees with the directional Fréchet derivative along `(0, 1)` where `f` is
differentiable. -/
theorem partialEta_eq_fderiv {f : ℝ → ℝ → ℝ} {δ η : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (δ, η)) :
    partialEta f δ η = fderiv ℝ (Function.uncurry f) (δ, η) (0, 1) :=
  (TauCeti.hasDerivAt_timeSlice_uncurry hf).deriv

/-- Congruence of `partialDelta` for functions agreeing on `(0, ∞)²`. -/
theorem partialDelta_congr_pos {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ δ > 0, ∀ η > 0, f δ η = g δ η) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    partialDelta f δ η = partialDelta g δ η := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hδ] with s hs
  exact hfg s hs η hη

/-- Congruence of `partialEta` for functions agreeing on `(0, ∞)²`. -/
theorem partialEta_congr_pos {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ δ > 0, ∀ η > 0, f δ η = g δ η) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    partialEta f δ η = partialEta g δ η := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hη] with t ht
  exact hfg δ hδ t ht

/-- Differentiating a `C^(n+1)` function on `(0, ∞)²` in `δ` yields a `C^n` function on
`(0, ∞)²`. -/
theorem contDiffOn_partialDelta {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ (n + 1) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ n (Function.uncurry (partialDelta f)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hL : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f s p.2) p.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hf.fderiv_left isOpen_Ioi
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f s p.2) p.1 1)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hL.clm_apply contDiffOn_const
  refine h1.congr fun p _ ↦ ?_
  rw [Function.uncurry_apply_pair, partialDelta_def, fderiv_apply_one_eq_deriv]

/-- Differentiating a `C^(n+1)` function on `(0, ∞)²` in `η` yields a `C^n` function on
`(0, ∞)²`. -/
theorem contDiffOn_partialEta {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ (n + 1) (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ n (Function.uncurry (partialEta f)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hR : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ fderiv ℝ (f p.1) p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hf.fderiv_right isOpen_Ioi
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (f p.1) p.2 1)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hR.clm_apply contDiffOn_const
  refine h1.congr fun p _ ↦ ?_
  rw [Function.uncurry_apply_pair, partialEta_def, fderiv_apply_one_eq_deriv]

/-- Schwarz symmetry of mixed partial derivatives on `(0, ∞)²` for `C²` functions. -/
theorem partialEta_partialDelta_eq_partialDelta_partialEta {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    partialEta (partialDelta f) δ η = partialDelta (partialEta f) δ η := by
  have hAt : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry f) (δ, η) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact hf.contDiffAt (isOpen_posProd.mem_nhds ⟨hδ, hη⟩)
  change deriv (fun r ↦ partialDelta f δ r) η = deriv (fun s ↦ partialEta f s η) δ
  simp_rw [partialDelta_def, partialEta_def]
  exact (deriv_deriv_comm hAt).symm

end PartialDeriv

/-! ### 2. Eulerian Ball Domains, Strong Regularity, and Field Equations -/

section BallAndEquations

/-- Closed space-time interior-plus-boundary domain `Ω_T = ⋃_{t ∈ [0, T]} {t} × [0, R(t)]` from
Definition `\ref{strongregball}` (`Polytropic_prestressed12.tex`, line 220). -/
def ballRegionClosed (T : ℝ) (R : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 (R p.1) }

/-- Defining equation for `ballRegionClosed`. -/
theorem ballRegionClosed_def (T : ℝ) (R : ℝ → ℝ) :
    ballRegionClosed T R = { p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 (R p.1) } := rfl

/-- Membership characterization for `ballRegionClosed`. -/
@[simp, grind =]
theorem mem_ballRegionClosed {T : ℝ} {R : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ ballRegionClosed T R ↔ p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 (R p.1) := Iff.rfl

/-- Space-time ball interior `Ω^*_T = ⋃_{t ∈ [0, T]} {t} × [0, R(t))` from Definition
`\ref{strongregball}` (`Polytropic_prestressed12.tex`, line 220). -/
def ballRegionOpen (T : ℝ) (R : ℝ → ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Ico 0 (R p.1) }

/-- Defining equation for `ballRegionOpen`. -/
theorem ballRegionOpen_def (T : ℝ) (R : ℝ → ℝ) :
    ballRegionOpen T R = { p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Ico 0 (R p.1) } := rfl

/-- Membership characterization for `ballRegionOpen`. -/
@[simp, grind =]
theorem mem_ballRegionOpen {T : ℝ} {R : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ ballRegionOpen T R ↔ p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Ico 0 (R p.1) := Iff.rfl

/-- `Ω^*_T ⊆ Ω_T`. -/
theorem ballRegionOpen_subset_ballRegionClosed (T : ℝ) (R : ℝ → ℝ) :
    ballRegionOpen T R ⊆ ballRegionClosed T R := by
  intro p hp
  exact ⟨hp.1, Set.Ico_subset_Icc_self hp.2⟩

/-- Ball of matter with strongly regular center on `[0, T]` with explicit boundary radius `R`,
matching Definition `\ref{strongregball}` (`Polytropic_prestressed12.tex`, lines 214–236). -/
def IsStronglyRegularBallWith (T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Set.Icc 0 T, 0 < R t) ∧ ContDiffOn ℝ 1 R (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ico 0 (R t), 0 < rho t r ∧ 0 < pRad t r ∧ 0 < pTan t r) ∧
  (ContinuousOn (Function.uncurry rho) (ballRegionClosed T R) ∧
    ContDiffOn ℝ 1 (Function.uncurry rho) (ballRegionOpen T R)) ∧
  (ContinuousOn (Function.uncurry pRad) (ballRegionClosed T R) ∧
    ContDiffOn ℝ 1 (Function.uncurry pRad) (ballRegionOpen T R)) ∧
  (ContinuousOn (Function.uncurry pTan) (ballRegionClosed T R) ∧
    ContDiffOn ℝ 1 (Function.uncurry pTan) (ballRegionOpen T R)) ∧
  (ContinuousOn (Function.uncurry u) (ballRegionClosed T R) ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (ballRegionOpen T R)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ r ≥ 0, R t < r →
    rho t r = 0 ∧ pRad t r = 0 ∧ pTan t r = 0 ∧ u t r = 0) ∧
  (∀ t ∈ Set.Icc 0 T, pRad t 0 = pTan t 0 ∧
    derivWithin (fun τ ↦ pRad τ 0) (Set.Icc 0 T) t =
      derivWithin (fun τ ↦ pTan τ 0) (Set.Icc 0 T) t ∧
    u t 0 = 0 ∧ derivWithin (fun τ ↦ u τ 0) (Set.Icc 0 T) t = 0) ∧
  (∀ t ∈ Set.Icc 0 T, Tendsto (deriv (rho t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (deriv (pRad t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (deriv (pTan t)) (𝓝[>] 0) (𝓝 0)) ∧
  (∃ velSlope : ℝ → ℝ, ContinuousOn velSlope (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
    Tendsto (deriv (u t)) (𝓝[>] 0) (𝓝 (velSlope t)) ∧
    Tendsto (fun r ↦ u t r / r) (𝓝[>] 0) (𝓝 (velSlope t)))

/-- Defining equation for `IsStronglyRegularBallWith`. -/
theorem isStronglyRegularBallWith_def (T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsStronglyRegularBallWith T R rho pRad pTan u ↔
      0 < T ∧ (∀ t ∈ Set.Icc 0 T, 0 < R t) ∧ ContDiffOn ℝ 1 R (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ico 0 (R t),
        0 < rho t r ∧ 0 < pRad t r ∧ 0 < pTan t r) ∧
      (ContinuousOn (Function.uncurry rho) (ballRegionClosed T R) ∧
        ContDiffOn ℝ 1 (Function.uncurry rho) (ballRegionOpen T R)) ∧
      (ContinuousOn (Function.uncurry pRad) (ballRegionClosed T R) ∧
        ContDiffOn ℝ 1 (Function.uncurry pRad) (ballRegionOpen T R)) ∧
      (ContinuousOn (Function.uncurry pTan) (ballRegionClosed T R) ∧
        ContDiffOn ℝ 1 (Function.uncurry pTan) (ballRegionOpen T R)) ∧
      (ContinuousOn (Function.uncurry u) (ballRegionClosed T R) ∧
        ContDiffOn ℝ 1 (Function.uncurry u) (ballRegionOpen T R)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ r ≥ 0, R t < r →
        rho t r = 0 ∧ pRad t r = 0 ∧ pTan t r = 0 ∧ u t r = 0) ∧
      (∀ t ∈ Set.Icc 0 T, pRad t 0 = pTan t 0 ∧
        derivWithin (fun τ ↦ pRad τ 0) (Set.Icc 0 T) t =
          derivWithin (fun τ ↦ pTan τ 0) (Set.Icc 0 T) t ∧
        u t 0 = 0 ∧ derivWithin (fun τ ↦ u τ 0) (Set.Icc 0 T) t = 0) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto (deriv (rho t)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (deriv (pRad t)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (deriv (pTan t)) (𝓝[>] 0) (𝓝 0)) ∧
      (∃ velSlope : ℝ → ℝ, ContinuousOn velSlope (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
        Tendsto (deriv (u t)) (𝓝[>] 0) (𝓝 (velSlope t)) ∧
        Tendsto (fun r ↦ u t r / r) (𝓝[>] 0) (𝓝 (velSlope t))) := Iff.rfl

/-- Ball of matter with strongly regular center on `[0, T]` (Definition `\ref{strongregball}`). -/
def IsStronglyRegularBall (T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  ∃ R, IsStronglyRegularBallWith T R rho pRad pTan u

/-- Defining equation for `IsStronglyRegularBall`. -/
theorem isStronglyRegularBall_def (T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsStronglyRegularBall T rho pRad pTan u ↔
      ∃ R, IsStronglyRegularBallWith T R rho pRad pTan u := Iff.rfl

/-- Enclosed mass `m(t, r) = 4π ∫₀ʳ ρ(t, s) s² ds` from `\label{mdef}`
(`Polytropic_prestressed12.tex`, line 253). -/
def enclosedMass (rho : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, rho t s * s ^ 2

/-- Defining equation for `enclosedMass`. -/
theorem enclosedMass_def (rho : ℝ → ℝ → ℝ) (t r : ℝ) :
    enclosedMass rho t r = 4 * Real.pi * ∫ s in (0 : ℝ)..r, rho t s * s ^ 2 := rfl

/-- The enclosed mass at `r = 0` vanishes. -/
@[simp]
theorem enclosedMass_zero (rho : ℝ → ℝ → ℝ) (t : ℝ) :
    enclosedMass rho t 0 = 0 := by
  simp [enclosedMass_def]

private lemma integral_sq_zero_right (r : ℝ) : ∫ s in (0 : ℝ)..r, s ^ 2 = r ^ 3 / 3 := by
  have hd : ∀ x ∈ Set.uIcc 0 r, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
    intro x _
    simpa [mul_comm] using ((hasDerivAt_id x).pow 3).div_const 3
  have hc : IntervalIntegrable (fun s : ℝ ↦ s ^ 2) MeasureTheory.volume 0 r :=
    (continuous_id.pow 2).intervalIntegrable 0 r
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc

private theorem continuousOn_slice {T : ℝ} {R : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry g) (ballRegionClosed T R))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (g t) (Set.Icc 0 (R t)) :=
  hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩

private theorem IsStronglyRegularBallWith.rho_nonneg_on_Icc
    {T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {s : ℝ} (hs : s ∈ Set.Icc 0 (R t)) :
    0 ≤ rho t s := by
  rcases eq_or_lt_of_le hs.2 with hEq | hlt
  · have hR : 0 < R t := hball.2.1 t ht
    have hc : ContinuousWithinAt (rho t) (Set.Ico 0 (R t)) (R t) :=
      ((continuousOn_slice hball.2.2.2.2.1.1 ht) (R t) ⟨hR.le, le_rfl⟩).mono
        Set.Ico_subset_Icc_self
    have hnb : NeBot (𝓝[Set.Ico 0 (R t)] (R t)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hR.ne]
      exact ⟨hR.le, le_rfl⟩
    have hnonneg : ∀ y ∈ Set.Ico 0 (R t), 0 ≤ rho t y := fun y hy ↦
      (hball.2.2.2.1 t ht y hy).1.le
    rw [hEq]
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun y hy ↦ hnonneg y hy)
  · exact (hball.2.2.2.1 t ht s ⟨hs.1, hlt⟩).1.le

/-- In a ball with strongly regular center, the enclosed mass is positive for `0 < r ≤ R(t)`. -/
theorem IsStronglyRegularBallWith.enclosedMass_pos
    {T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioc 0 (R t)) :
    0 < enclosedMass rho t r := by
  have hcont : ContinuousOn (fun s ↦ rho t s * s ^ 2) (Set.Icc 0 r) :=
    ((continuousOn_slice hball.2.2.2.2.1.1 ht).mono (Set.Icc_subset_Icc_right hr.2)).mul
      (continuous_id.pow 2).continuousOn
  have hle : ∀ s ∈ Set.Ioc 0 r, 0 ≤ rho t s * s ^ 2 := fun s hs ↦
    mul_nonneg (hball.rho_nonneg_on_Icc ht ⟨hs.1.le, hs.2.trans hr.2⟩) (sq_nonneg s)
  have hlt : ∃ c ∈ Set.Icc 0 r, 0 < rho t c * c ^ 2 := by
    refine ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.1]⟩, ?_⟩
    have hc_rho : 0 < rho t (r / 2) :=
      (hball.2.2.2.1 t ht (r / 2) ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩).1
    exact mul_pos hc_rho (sq_pos_of_pos (by linarith [hr.1]))
  rw [enclosedMass_def]
  exact mul_pos (by positivity) (intervalIntegral.integral_pos hr.1 hcont hle hlt)

/-- Self-gravitating Newtonian radial force `f(t, r) = -G m(t, r) / r²` from `\label{Newtonforce}`
(`Polytropic_prestressed12.tex`, line 256). -/
def newtonianForce (G : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  -G * enclosedMass rho t r / r ^ 2

/-- Defining equation for `newtonianForce`. -/
theorem newtonianForce_def (G : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) :
    newtonianForce G rho t r = -G * enclosedMass rho t r / r ^ 2 := rfl

/-- Spherically symmetric continuity and Euler momentum equations `\label{sssystem}`
(`Polytropic_prestressed12.tex`, lines 239–245) on `(0, R(t))` for `t ∈ [0, T]`. -/
def IsBallMotionEq (T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
    derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * rho t s * u t s) r = 0 ∧
    rho t r * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t +
        u t r * deriv (u t) r) =
      -deriv (pRad t) r + (2 / r) * (pTan t r - pRad t r) + rho t r * f t r

/-- Defining equation for `IsBallMotionEq`. -/
theorem isBallMotionEq_def (T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u f : ℝ → ℝ → ℝ) :
    IsBallMotionEq T R rho pRad pTan u f ↔
      ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
        derivWithin (fun τ ↦ rho τ r) (Set.Icc 0 T) t +
          (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * rho t s * u t s) r = 0 ∧
        rho t r * (derivWithin (fun τ ↦ u τ r) (Set.Icc 0 T) t +
            u t r * deriv (u t) r) =
          -deriv (pRad t) r + (2 / r) * (pTan t r - pRad t r) + rho t r * f t r := Iff.rfl

/-- Self-gravitating ball equations (`IsBallMotionEq` coupled to `newtonianForce G rho`). -/
def IsSelfGravitatingBall (G T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  IsBallMotionEq T R rho pRad pTan u (newtonianForce G rho)

/-- Defining equation for `IsSelfGravitatingBall`. -/
theorem isSelfGravitatingBall_def (G T : ℝ) (R : ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsSelfGravitatingBall G T R rho pRad pTan u ↔
      IsBallMotionEq T R rho pRad pTan u (newtonianForce G rho) := Iff.rfl

/-- Comoving and vacuum boundary conditions `\label{bccond}` (`Polytropic_prestressed12.tex`,
line 262): `u(t, R(t)) = \dot{R}(t)` and `p_\mathrm{rad}(t, R(t)) = 0` for `t ∈ [0, T]`. -/
def HasComovingVacuumBoundary (T : ℝ) (R : ℝ → ℝ) (pRad u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, u t (R t) = derivWithin R (Set.Icc 0 T) t ∧ pRad t (R t) = 0

/-- Defining equation for `HasComovingVacuumBoundary`. -/
theorem hasComovingVacuumBoundary_def (T : ℝ) (R : ℝ → ℝ) (pRad u : ℝ → ℝ → ℝ) :
    HasComovingVacuumBoundary T R pRad u ↔
      ∀ t ∈ Set.Icc 0 T, u t (R t) = derivWithin R (Set.Icc 0 T) t ∧ pRad t (R t) = 0 :=
  Iff.rfl

end BallAndEquations

/-! ### 3. Elastic Constitutive Functions, Hyperelasticity, and Elastic Balls -/

section ElasticConstitutive

/-- Elastic constitutive function `(pRad, pTan)` for spherically symmetric bodies with bulk
modulus `κ > 0` and Poisson ratio `-1 < ν ≤ 1 / 2`, matching Definition
`\ref{elasticmaterialmodeldef}` (`Polytropic_prestressed12.tex`, lines 295–315) with the intended
lower bound `-1 < ν`. -/
def IsElasticConstitutive (κ ν : ℝ) (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  0 < κ ∧
  -1 < ν ∧
  ν ≤ 1 / 2 ∧
  ContDiffOn ℝ 2 (Function.uncurry pRad) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
  ContDiffOn ℝ 2 (Function.uncurry pTan) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
  (∀ δ > 0, pRad δ δ = pTan δ δ ∧
    partialEta (fun s t ↦ pRad s t + 2 * pTan s t) δ δ = 0) ∧
  pRad 1 1 = 0 ∧
  pTan 1 1 = 0 ∧
  κ⁻¹ * partialDelta pRad 1 1 = 3 * (1 - ν) / (1 + ν) ∧
  κ⁻¹ * partialEta pRad 1 1 = -(2 * (1 - 2 * ν) / (1 + ν)) ∧
  κ⁻¹ * partialDelta pTan 1 1 = 3 * ν / (1 + ν) ∧
  κ⁻¹ * partialEta pTan 1 1 = (1 - 2 * ν) / (1 + ν)

/-- Defining equation for `IsElasticConstitutive`. -/
theorem isElasticConstitutive_def (κ ν : ℝ) (pRad pTan : ℝ → ℝ → ℝ) :
    IsElasticConstitutive κ ν pRad pTan ↔
      0 < κ ∧ -1 < ν ∧ ν ≤ 1 / 2 ∧
      ContDiffOn ℝ 2 (Function.uncurry pRad) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContDiffOn ℝ 2 (Function.uncurry pTan) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      (∀ δ > 0, pRad δ δ = pTan δ δ ∧
        partialEta (fun s t ↦ pRad s t + 2 * pTan s t) δ δ = 0) ∧
      pRad 1 1 = 0 ∧ pTan 1 1 = 0 ∧
      κ⁻¹ * partialDelta pRad 1 1 = 3 * (1 - ν) / (1 + ν) ∧
      κ⁻¹ * partialEta pRad 1 1 = -(2 * (1 - 2 * ν) / (1 + ν)) ∧
      κ⁻¹ * partialDelta pTan 1 1 = 3 * ν / (1 + ν) ∧
      κ⁻¹ * partialEta pTan 1 1 = (1 - 2 * ν) / (1 + ν) := Iff.rfl

/-- Bulk modulus positivity from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.kappa_pos {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) : 0 < κ := h.1

/-- Poisson ratio lower bound `-1 < ν` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.nu_gt_neg_one {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) : -1 < ν := h.2.1

/-- Poisson ratio upper bound `ν ≤ 1 / 2` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.nu_le_half {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) : ν ≤ 1 / 2 := h.2.2.1

/-- `0 < 1 + ν` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.one_add_nu_pos {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) : 0 < 1 + ν := by
  linarith [h.nu_gt_neg_one]

/-- `C²` regularity of `pRad` on `(0, ∞)²` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.contDiffOn_pRad {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    ContDiffOn ℝ 2 (Function.uncurry pRad) (Set.Ioi 0 ×ˢ Set.Ioi 0) := h.2.2.2.1

/-- `C²` regularity of `pTan` on `(0, ∞)²` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.contDiffOn_pTan {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) :
    ContDiffOn ℝ 2 (Function.uncurry pTan) (Set.Ioi 0 ×ˢ Set.Ioi 0) := h.2.2.2.2.1

/-- Diagonal isotropy `pRad δ δ = pTan δ δ` from `IsElasticConstitutive`. -/
theorem IsElasticConstitutive.pRad_diag_eq_pTan {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) {δ : ℝ} (hδ : 0 < δ) :
    pRad δ δ = pTan δ δ := (h.2.2.2.2.2.1 δ hδ).1

/-- Linearized diagonal condition `∂_η pRad(δ, δ) + 2 ∂_η pTan(δ, δ) = 0` from
`IsElasticConstitutive`. -/
theorem IsElasticConstitutive.partialEta_diag_add_two_mul {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (h : IsElasticConstitutive κ ν pRad pTan) {δ : ℝ} (hδ : 0 < δ) :
    partialEta pRad δ δ + 2 * partialEta pTan δ δ = 0 := by
  have hr : DifferentiableAt ℝ (pRad δ) δ :=
    (((h.contDiffOn_pRad).comp (contDiff_prodMk_right δ).contDiffOn
      fun t ht ↦ ⟨hδ, ht⟩).differentiableOn (by norm_num) δ hδ).differentiableAt
        (isOpen_Ioi.mem_nhds hδ)
  have ht : DifferentiableAt ℝ (pTan δ) δ :=
    (((h.contDiffOn_pTan).comp (contDiff_prodMk_right δ).contDiffOn
      fun t ht ↦ ⟨hδ, ht⟩).differentiableOn (by norm_num) δ hδ).differentiableAt
        (isOpen_Ioi.mem_nhds hδ)
  have hzero := (h.2.2.2.2.2.1 δ hδ).2
  rw [partialEta_def] at hzero
  rw [partialEta_def, partialEta_def, ← hzero]
  exact ((hr.hasDerivAt.add (ht.hasDerivAt.const_mul 2)).deriv).symm

/-- Hyperelasticity with explicit `C³` stored energy function `wHat` satisfying `\label{normalcond}`
and `\label{hyperelasticconst}` (`Polytropic_prestressed12.tex`, lines 316–324). -/
def IsHyperelasticWith (pRad pTan wHat : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 (Function.uncurry wHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
  wHat 1 1 = 0 ∧
  ∀ δ > 0, ∀ η > 0,
    pRad δ η = δ ^ 2 * partialDelta wHat δ η ∧
    pTan δ η = pRad δ η + (3 / 2) * δ * η * partialEta wHat δ η

/-- Defining equation for `IsHyperelasticWith`. -/
theorem isHyperelasticWith_def (pRad pTan wHat : ℝ → ℝ → ℝ) :
    IsHyperelasticWith pRad pTan wHat ↔
      ContDiffOn ℝ 3 (Function.uncurry wHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      wHat 1 1 = 0 ∧
      ∀ δ > 0, ∀ η > 0,
        pRad δ η = δ ^ 2 * partialDelta wHat δ η ∧
        pTan δ η = pRad δ η + (3 / 2) * δ * η * partialEta wHat δ η := Iff.rfl

/-- Hyperelasticity: existence of a `C³` stored energy function witnessing `IsHyperelasticWith`. -/
def IsHyperelastic (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  ∃ wHat, IsHyperelasticWith pRad pTan wHat

/-- Defining equation for `IsHyperelastic`. -/
theorem isHyperelastic_def (pRad pTan : ℝ → ℝ → ℝ) :
    IsHyperelastic pRad pTan ↔ ∃ wHat, IsHyperelasticWith pRad pTan wHat := Iff.rfl

/-- Average dimensionless density `η(t, r) = m(t, r) / ((4π / 3) K r³)` from `\label{defeta}`
(`Polytropic_prestressed12.tex`, line 345). -/
def avgDensity (K : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  enclosedMass rho t r / ((4 * Real.pi / 3) * K * r ^ 3)

/-- Defining equation for `avgDensity`. -/
theorem avgDensity_def (K : ℝ) (rho : ℝ → ℝ → ℝ) (t r : ℝ) :
    avgDensity K rho t r = enclosedMass rho t r / ((4 * Real.pi / 3) * K * r ^ 3) := rfl

/-- Integral expression `η(t, r) = (3 / (K r³)) ∫₀ʳ ρ(t, s) s² ds` for `K ≠ 0` and `r ≠ 0`. -/
theorem avgDensity_eq_integral {K : ℝ} (hK : K ≠ 0) (rho : ℝ → ℝ → ℝ) (t : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    avgDensity K rho t r = (3 / (K * r ^ 3)) * ∫ s in (0 : ℝ)..r, rho t s * s ^ 2 := by
  rw [avgDensity_def, enclosedMass_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Positivity of the average density `η(t, r)` for `0 < r ≤ R(t)` in a strongly regular ball. -/
theorem IsStronglyRegularBallWith.avgDensity_pos
    {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 T) {r : ℝ} (hr : r ∈ Set.Ioc 0 (R t)) :
    0 < avgDensity K rho t r := by
  rw [avgDensity_def]
  exact div_pos (hball.enclosedMass_pos ht hr)
    (mul_pos (mul_pos (by positivity) hK) (pow_pos hr.1 3))

/-- Right-hand limit `η(t, r) → ρ(t, 0) / K` as `r → 0⁺` for a strongly regular ball. -/
theorem IsStronglyRegularBallWith.tendsto_avgDensity_zero
    {K T : ℝ} {R : ℝ → ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hball : IsStronglyRegularBallWith T R rho pRad pTan u)
    (hK : 0 < K) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (avgDensity K rho t) (𝓝[>] 0) (𝓝 (rho t 0 / K)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hR : 0 < R t := hball.2.1 t ht
  have hcont : ContinuousOn (rho t) (Set.Icc 0 (R t)) :=
    continuousOn_slice hball.2.2.2.2.1.1 ht
  have hc0 : ContinuousWithinAt (rho t) (Set.Icc 0 (R t)) 0 :=
    hcont 0 ⟨le_rfl, hR.le⟩
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousWithinAt_iff.1 hc0 ((ε / 2) * K) (by positivity)
  refine ⟨min δ₁ (R t), lt_min hδ₁ hR, fun r hr hdist ↦ ?_⟩
  have hr0 : 0 < r := hr
  have hrR : r < R t := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hdist
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hrδ₁ : r < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hdist
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hint_const : ∫ s in (0 : ℝ)..r, rho t 0 * s ^ 2 = rho t 0 * (r ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_sq_zero_right]
  have hint_sub :
      avgDensity K rho t r - rho t 0 / K =
        (3 / (K * r ^ 3)) * ∫ s in (0 : ℝ)..r, (rho t s - rho t 0) * s ^ 2 := by
    rw [avgDensity_eq_integral hK.ne' rho t hr0.ne']
    have hint1 : IntervalIntegrable (fun s ↦ rho t s * s ^ 2) MeasureTheory.volume 0 r :=
      ((hcont.mono (Set.Icc_subset_Icc_right hrR.le)).mul
        (continuous_id.pow 2).continuousOn).intervalIntegrable_of_Icc hr0.le
    have hint2 : IntervalIntegrable (fun s ↦ rho t 0 * s ^ 2) MeasureTheory.volume 0 r :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r
    have hdiff : ∫ s in (0 : ℝ)..r, (rho t s - rho t 0) * s ^ 2 =
        (∫ s in (0 : ℝ)..r, rho t s * s ^ 2) - ∫ s in (0 : ℝ)..r, rho t 0 * s ^ 2 := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub hint1 hint2
    rw [hdiff, hint_const]
    field_simp
  have hle_on : ∀ s ∈ Set.Icc 0 r,
      |(rho t s - rho t 0) * s ^ 2| ≤ ((ε / 2) * K) * s ^ 2 := by
    intro s hs
    have hs_mem : s ∈ Set.Icc 0 (R t) := ⟨hs.1, hs.2.trans hrR.le⟩
    have hs_dist : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hrδ₁
    have hlt : |rho t s - rho t 0| < (ε / 2) * K := by
      simpa [Real.dist_eq] using hclose hs_mem hs_dist
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg s)
  have hint_abs_le :
      |∫ s in (0 : ℝ)..r, (rho t s - rho t 0) * s ^ 2| ≤ ((ε / 2) * K) * (r ^ 3 / 3) := by
    calc
      |∫ s in (0 : ℝ)..r, (rho t s - rho t 0) * s ^ 2|
          ≤ ∫ s in (0 : ℝ)..r, |(rho t s - rho t 0) * s ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs hr0.le
      _ ≤ ∫ s in (0 : ℝ)..r, ((ε / 2) * K) * s ^ 2 := by
        refine intervalIntegral.integral_mono_on hr0.le ?_ ?_ hle_on
        · exact (((hcont.mono (Set.Icc_subset_Icc_right hrR.le)).sub
            continuousOn_const).mul
            (continuous_id.pow 2).continuousOn).abs.intervalIntegrable_of_Icc hr0.le
        · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r
      _ = ((ε / 2) * K) * (r ^ 3 / 3) := by
        rw [intervalIntegral.integral_const_mul, integral_sq_zero_right]
  rw [Real.dist_eq, hint_sub, abs_mul, abs_of_pos (show 0 < 3 / (K * r ^ 3) by positivity)]
  have hstep : (3 / (K * r ^ 3)) * |∫ s in (0 : ℝ)..r, (rho t s - rho t 0) * s ^ 2| ≤
      (3 / (K * r ^ 3)) * (((ε / 2) * K) * (r ^ 3 / 3)) :=
    mul_le_mul_of_nonneg_left hint_abs_le (by positivity)
  have hsimp : (3 / (K * r ^ 3)) * (((ε / 2) * K) * (r ^ 3 / 3)) = ε / 2 := by
    field_simp
  linarith

/-- Homogeneous elastic ball with strongly regular center, reference density `K > 0`, reference
pressure `P ≥ 0`, radius `R`, and elastic constitutive function `(pRadHat, pTanHat)`
(Definition `\ref{elasticball}`). -/
def IsElasticBallWith (K P T : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ) : Prop :=
  0 < K ∧
  0 ≤ P ∧
  IsStronglyRegularBallWith T R rho pRad pTan u ∧
  (∃ κ ν, IsElasticConstitutive κ ν pRadHat pTanHat) ∧
  ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
    pRad t r = P + pRadHat (rho t r / K) (avgDensity K rho t r) ∧
    pTan t r = P + pTanHat (rho t r / K) (avgDensity K rho t r)

/-- Defining equation for `IsElasticBallWith`. -/
theorem isElasticBallWith_def (K P T : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ) :
    IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat ↔
      0 < K ∧ 0 ≤ P ∧ IsStronglyRegularBallWith T R rho pRad pTan u ∧
      (∃ κ ν, IsElasticConstitutive κ ν pRadHat pTanHat) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
        pRad t r = P + pRadHat (rho t r / K) (avgDensity K rho t r) ∧
        pTan t r = P + pTanHat (rho t r / K) (avgDensity K rho t r) := Iff.rfl

/-- Homogeneous elastic ball (existential radius and constitutive function, Definition
`\ref{elasticball}`). -/
def IsElasticBall (K P T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  ∃ R pRadHat pTanHat, IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat

/-- Defining equation for `IsElasticBall`. -/
theorem isElasticBall_def (K P T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsElasticBall K P T rho pRad pTan u ↔
      ∃ R pRadHat pTanHat, IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat := Iff.rfl

private theorem IsElasticBallWith.p_zero_eq_aux {K P T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u pRadHat pTanHat pF pHat : ℝ → ℝ → ℝ}
    (hel : IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat)
    (hpF_cont : ContinuousOn (Function.uncurry pF) (ballRegionClosed T R))
    (hpHat_cont : ContinuousOn (Function.uncurry pHat) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (heos : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
      pF t r = P + pHat (rho t r / K) (avgDensity K rho t r))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pF t 0 = P + pHat (rho t 0 / K) (rho t 0 / K) := by
  have hK : 0 < K := hel.1
  have hball := hel.2.2.1
  have hR : 0 < R t := hball.2.1 t ht
  have hrho_c : ContinuousWithinAt (rho t) (Set.Icc 0 (R t)) 0 :=
    (continuousOn_slice hball.2.2.2.2.1.1 ht) 0 ⟨le_rfl, hR.le⟩
  have hp_c : ContinuousWithinAt (pF t) (Set.Icc 0 (R t)) 0 :=
    (continuousOn_slice hpF_cont ht) 0 ⟨le_rfl, hR.le⟩
  have h_nhds : Ioo 0 (R t) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hR
  have hnhds_eq : 𝓝[Set.Ioo 0 (R t)] (0 : ℝ) = 𝓝[>] 0 := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hR))]
  have htend_lhs : Tendsto (pF t) (𝓝[>] 0) (𝓝 (pF t 0)) :=
    (hp_c.tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds_eq.ge
  have htend_rho : Tendsto (fun r ↦ rho t r / K) (𝓝[>] 0) (𝓝 (rho t 0 / K)) :=
    ((hrho_c.tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left
      hnhds_eq.ge).div_const K
  have htend_eta : Tendsto (avgDensity K rho t) (𝓝[>] 0) (𝓝 (rho t 0 / K)) :=
    hball.tendsto_avgDensity_zero hK ht
  have hpos_center : 0 < rho t 0 / K :=
    div_pos (hball.2.2.2.1 t ht 0 ⟨le_rfl, hR⟩).1 hK
  have hcont_at : ContinuousAt (Function.uncurry pHat) (rho t 0 / K, rho t 0 / K) :=
    hpHat_cont.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hpos_center, hpos_center⟩)
  have htend_rhs :
      Tendsto (fun r ↦ P + pHat (rho t r / K) (avgDensity K rho t r)) (𝓝[>] 0)
        (𝓝 (P + pHat (rho t 0 / K) (rho t 0 / K))) :=
    tendsto_const_nhds.add
      (hcont_at.tendsto.comp (htend_rho.prodMk_nhds htend_eta))
  have hev : pF t =ᶠ[𝓝[>] 0] fun r ↦ P + pHat (rho t r / K) (avgDensity K rho t r) :=
    eventually_of_mem h_nhds fun r hr ↦ heos t ht r hr
  exact tendsto_nhds_unique (htend_lhs.congr' hev) htend_rhs

/-- At the center `r = 0`, the radial pressure of an elastic ball equals
`P + pRadHat (rho t 0 / K) (rho t 0 / K)`. -/
theorem IsElasticBallWith.pRad_zero_eq {K P T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hel : IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pRad t 0 = P + pRadHat (rho t 0 / K) (rho t 0 / K) := by
  rcases hel.2.2.2.1 with ⟨_, _, hconst⟩
  exact hel.p_zero_eq_aux hel.2.2.1.2.2.2.2.2.1.1 hconst.contDiffOn_pRad.continuousOn
    (fun s hs r hr ↦ (hel.2.2.2.2 s hs r hr).1) ht

/-- At the center `r = 0`, the tangential pressure of an elastic ball equals
`P + pTanHat (rho t 0 / K) (rho t 0 / K)`. -/
theorem IsElasticBallWith.pTan_zero_eq {K P T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hel : IsElasticBallWith K P T R rho pRad pTan u pRadHat pTanHat)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pTan t 0 = P + pTanHat (rho t 0 / K) (rho t 0 / K) := by
  rcases hel.2.2.2.1 with ⟨_, _, hconst⟩
  exact hel.p_zero_eq_aux hel.2.2.1.2.2.2.2.2.2.1.1 hconst.contDiffOn_pTan.continuousOn
    (fun s hs r hr ↦ (hel.2.2.2.2 s hs r hr).2) ht

end ElasticConstitutive

/-! ### 4. Fluid Constitutive Functions and Polytropic Fluid Model -/

section FluidAndPolytropic

/-- Barotropic fluid constitutive function (Definition `\ref{fluiddef}`,
`Polytropic_prestressed12.tex`, lines 488–492). -/
def IsFluidConstitutive (pRad pTan : ℝ → ℝ → ℝ) : Prop :=
  (∃ κ ν, IsElasticConstitutive κ ν pRad pTan) ∧
  ∃ pHat : ℝ → ℝ, ∀ δ > 0, ∀ η > 0, pRad δ η = pHat δ ∧ pTan δ η = pHat δ

/-- Defining equation for `IsFluidConstitutive`. -/
theorem isFluidConstitutive_def (pRad pTan : ℝ → ℝ → ℝ) :
    IsFluidConstitutive pRad pTan ↔
      (∃ κ ν, IsElasticConstitutive κ ν pRad pTan) ∧
      ∃ pHat : ℝ → ℝ, ∀ δ > 0, ∀ η > 0, pRad δ η = pHat δ ∧ pTan δ η = pHat δ := Iff.rfl

/-- Fluid ball with reference density `K > 0`, reference pressure `P ≥ 0`, radius `R`, and fluid
constitutive function `pHat` (Definition `\ref{fluiddef}`, line 495). -/
def IsFluidBallWith (K P T : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) (pHat : ℝ → ℝ) : Prop :=
  0 < K ∧
  0 ≤ P ∧
  IsStronglyRegularBallWith T R rho pRad pTan u ∧
  IsFluidConstitutive (fun δ _ ↦ pHat δ) (fun δ _ ↦ pHat δ) ∧
  ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
    pRad t r = P + pHat (rho t r / K) ∧
    pTan t r = P + pHat (rho t r / K)

/-- Defining equation for `IsFluidBallWith`. -/
theorem isFluidBallWith_def (K P T : ℝ) (R : ℝ → ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) (pHat : ℝ → ℝ) :
    IsFluidBallWith K P T R rho pRad pTan u pHat ↔
      0 < K ∧ 0 ≤ P ∧ IsStronglyRegularBallWith T R rho pRad pTan u ∧
      IsFluidConstitutive (fun δ _ ↦ pHat δ) (fun δ _ ↦ pHat δ) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo 0 (R t),
        pRad t r = P + pHat (rho t r / K) ∧
        pTan t r = P + pHat (rho t r / K) := Iff.rfl

/-- Fluid ball (existential radius and barotropic fluid constitutive function, Definition
`\ref{fluiddef}`). -/
def IsFluidBall (K P T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  ∃ R pHat, IsFluidBallWith K P T R rho pRad pTan u pHat

/-- Defining equation for `IsFluidBall`. -/
theorem isFluidBall_def (K P T : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsFluidBall K P T rho pRad pTan u ↔
      ∃ R pHat, IsFluidBallWith K P T R rho pRad pTan u pHat := Iff.rfl

/-- Every fluid ball with `pHat` is an elastic ball with `(fun δ _ ↦ pHat δ, fun δ _ ↦ pHat δ)`. -/
theorem IsFluidBallWith.isElasticBallWith {K P T : ℝ} {R : ℝ → ℝ}
    {rho pRad pTan u : ℝ → ℝ → ℝ} {pHat : ℝ → ℝ}
    (hfl : IsFluidBallWith K P T R rho pRad pTan u pHat) :
    IsElasticBallWith K P T R rho pRad pTan u (fun δ _ ↦ pHat δ) (fun δ _ ↦ pHat δ) :=
  ⟨hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2.1.1, hfl.2.2.2.2⟩

/-- Every fluid ball is an elastic ball. -/
theorem IsFluidBall.isElasticBall {K P T : ℝ} {rho pRad pTan u : ℝ → ℝ → ℝ}
    (hfl : IsFluidBall K P T rho pRad pTan u) :
    IsElasticBall K P T rho pRad pTan u := by
  rcases hfl with ⟨R, pHat, h⟩
  exact ⟨R, fun δ _ ↦ pHat δ, fun δ _ ↦ pHat δ, h.isElasticBallWith⟩

/-- Remark after Definition `\ref{fluiddef}` (`Polytropic_prestressed12.tex`, line 499): any
fluid constitutive function has Poisson ratio `ν = 1 / 2`. -/
theorem IsFluidConstitutive.nu_eq_half {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (hfl : IsFluidConstitutive pRad pTan) (hel : IsElasticConstitutive κ ν pRad pTan) :
    ν = 1 / 2 := by
  rcases hfl.2 with ⟨pHat, hpHat⟩
  have hη : partialEta pRad 1 1 = 0 := by
    have hev : pRad 1 =ᶠ[𝓝 1] fun _ ↦ pHat 1 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with η hη
      exact (hpHat 1 zero_lt_one η hη).1
    rw [partialEta_def, hev.deriv_eq, deriv_const]
  have hcomp : κ⁻¹ * partialEta pRad 1 1 = -(2 * (1 - 2 * ν) / (1 + ν)) := hel.2.2.2.2.2.2.2.2.2.1
  rw [hη, mul_zero] at hcomp
  have h1ν : 1 + ν ≠ 0 := hel.one_add_nu_pos.ne'
  have h0 : -(2 * (1 - 2 * ν) / (1 + ν)) = 0 := hcomp.symm
  field_simp at h0
  linarith

/-- Remark after Definition `\ref{fluiddef}` (`Polytropic_prestressed12.tex`, line 499): for a
fluid constitutive function with bulk modulus `κ`, `∂_δ pRad(1, 1) = κ`. -/
theorem IsFluidConstitutive.partialDelta_one {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ}
    (hfl : IsFluidConstitutive pRad pTan) (hel : IsElasticConstitutive κ ν pRad pTan) :
    partialDelta pRad 1 1 = κ := by
  have hν : ν = 1 / 2 := hfl.nu_eq_half hel
  have hcomp : κ⁻¹ * partialDelta pRad 1 1 = 3 * (1 - ν) / (1 + ν) := hel.2.2.2.2.2.2.2.2.1
  rw [hν] at hcomp
  have hκ : κ ≠ 0 := hel.kappa_pos.ne'
  field_simp at hcomp
  linarith

/-- Remark after Definition `\ref{fluiddef}` (`Polytropic_prestressed12.tex`, line 499): for a
fluid constitutive function with barotropic pressure `pHat` and bulk modulus `κ`, `pHat'(1) = κ`. -/
theorem IsFluidConstitutive.deriv_one {κ ν : ℝ} {pRad pTan : ℝ → ℝ → ℝ} {pHat : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRad pTan)
    (hpHat : ∀ δ > 0, ∀ η > 0, pRad δ η = pHat δ ∧ pTan δ η = pHat δ) :
    deriv pHat 1 = κ := by
  have hfl : IsFluidConstitutive pRad pTan := ⟨⟨κ, ν, hel⟩, ⟨pHat, hpHat⟩⟩
  have hev : pHat =ᶠ[𝓝 1] fun s ↦ pRad s 1 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact (hpHat s hs 1 zero_lt_one).1.symm
  rw [hev.deriv_eq, ← partialDelta_def, hfl.partialDelta_one hel]

/-- Remark after Definition `\ref{fluiddef}` (`Polytropic_prestressed12.tex`, line 499): every
fluid constitutive function is hyperelastic. -/
theorem IsFluidConstitutive.isHyperelastic {pRad pTan : ℝ → ℝ → ℝ}
    (hfl : IsFluidConstitutive pRad pTan) :
    IsHyperelastic pRad pTan := by
  rcases hfl.1 with ⟨κ, ν, hel⟩
  rcases hfl.2 with ⟨pHat, hpHat⟩
  let g : ℝ → ℝ := fun s ↦ pHat s / s ^ 2
  let F : ℝ → ℝ := fun δ ↦ ∫ s in (1 : ℝ)..δ, g s
  let wHat : ℝ → ℝ → ℝ := fun δ _ ↦ F δ
  have hpRad_slice : ContDiffOn ℝ 2 (fun s ↦ pRad s 1) (Set.Ioi 0) :=
    hel.contDiffOn_pRad.comp (contDiff_prodMk_left 1).contDiffOn fun s hs ↦ ⟨hs, zero_lt_one⟩
  have hpHat_c2 : ContDiffOn ℝ 2 pHat (Set.Ioi 0) :=
    hpRad_slice.congr fun s hs ↦ (hpHat s hs 1 zero_lt_one).1.symm
  have hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0) :=
    hpHat_c2.div (contDiffOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.ne'
  have hF_deriv : ∀ δ ∈ Set.Ioi (0 : ℝ), HasDerivAt F (g δ) δ := by
    intro δ hδ
    have huIcc : Set.uIcc 1 δ ⊆ Set.Ioi 0 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le zero_lt_one h1
      · exact lt_of_lt_of_le hδ h1
    have hcont : ContinuousOn g (Set.uIcc 1 δ) := hg_c2.continuousOn.mono huIcc
    have hint : IntervalIntegrable g MeasureTheory.volume 1 δ := hcont.intervalIntegrable
    have hcat : ContinuousAt g δ := hg_c2.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hδ)
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hg_c2.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi δ hδ) hcat
  have hF_c3 : ContDiffOn ℝ 3 F (Set.Ioi 0) := by
    rw [show (3 : WithTop ℕ∞) = ((2 : WithTop ℕ∞) + 1) from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun δ hδ ↦ (hF_deriv δ hδ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    exact hg_c2.congr fun δ hδ ↦ (hF_deriv δ hδ).deriv
  have hw_c3 : ContDiffOn ℝ 3 (Function.uncurry wHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hF_c3.comp contDiffOn_fst_pos fun _ hp ↦ hp.1
  refine ⟨wHat, hw_c3, ?_, ?_⟩
  · simp [wHat, F]
  · intro δ hδ η hη
    have hd : partialDelta wHat δ η = g δ :=
      partialDelta_eq_of_hasDerivAt (hF_deriv δ hδ)
    have he : partialEta wHat δ η = 0 := by
      rw [partialEta_def, deriv_const]
    have h1 : pRad δ η = δ ^ 2 * partialDelta wHat δ η := by
      rw [hd, show g δ = pHat δ / δ ^ 2 from rfl, mul_div_cancel₀ _ (pow_ne_zero 2 hδ.ne'),
        (hpHat δ hδ η hη).1]
    have h2 : pTan δ η = pRad δ η + (3 / 2) * δ * η * partialEta wHat δ η := by
      rw [he, mul_zero, add_zero, (hpHat δ hδ η hη).1, (hpHat δ hδ η hη).2]
    exact ⟨h1, h2⟩

/-- Polytropic fluid constitutive function `\widehat{p}(δ) = (κ / γ)(δ^γ - 1)` from
`\label{constpolyfluid}` (`Polytropic_prestressed12.tex`, line 508). -/
def polytropicFluidPressure (κ γ δ : ℝ) : ℝ :=
  (κ / γ) * (δ ^ γ - 1)

/-- Defining equation for `polytropicFluidPressure`. -/
theorem polytropicFluidPressure_def (κ γ δ : ℝ) :
    polytropicFluidPressure κ γ δ = (κ / γ) * (δ ^ γ - 1) := rfl

/-- Radial pressure function `(δ, η) ↦ \widehat{p}(δ)` for polytropic fluids. -/
def polytropicFluidPRad (κ γ δ _η : ℝ) : ℝ :=
  polytropicFluidPressure κ γ δ

/-- Defining equation for `polytropicFluidPRad`. -/
theorem polytropicFluidPRad_def (κ γ δ η : ℝ) :
    polytropicFluidPRad κ γ δ η = polytropicFluidPressure κ γ δ := rfl

/-- Tangential pressure function `(δ, η) ↦ \widehat{p}(δ)` for polytropic fluids. -/
def polytropicFluidPTan (κ γ δ _η : ℝ) : ℝ :=
  polytropicFluidPressure κ γ δ

/-- Defining equation for `polytropicFluidPTan`. -/
theorem polytropicFluidPTan_def (κ γ δ η : ℝ) :
    polytropicFluidPTan κ γ δ η = polytropicFluidPressure κ γ δ := rfl

/-- Polytropic fluid reference pressure `\mathcal{P} = κ / γ` from `\label{constpolyfluid}`
(`Polytropic_prestressed12.tex`, line 508). -/
def polytropicFluidRefPressure (κ γ : ℝ) : ℝ :=
  κ / γ

/-- Defining equation for `polytropicFluidRefPressure`. -/
theorem polytropicFluidRefPressure_def (κ γ : ℝ) :
    polytropicFluidRefPressure κ γ = κ / γ := rfl

/-- Stored energy function `\widehat{w}_\mathrm{pf}(δ, η)` for polytropic fluid balls from
`\label{polystored}` (`Polytropic_prestressed12.tex`, line 512), including the `γ = 1`
logarithmic limit `κ (log δ + δ⁻¹ - 1)`. -/
def polytropicFluidStoredEnergy (κ γ δ _η : ℝ) : ℝ :=
  if γ = 1 then κ * (Real.log δ + δ⁻¹ - 1)
  else (κ / γ) * ((δ ^ (γ - 1) - 1) / (γ - 1) + δ⁻¹ - 1)

/-- Defining equation for `polytropicFluidStoredEnergy`. -/
theorem polytropicFluidStoredEnergy_def (κ γ δ η : ℝ) :
    polytropicFluidStoredEnergy κ γ δ η =
      if γ = 1 then κ * (Real.log δ + δ⁻¹ - 1)
      else (κ / γ) * ((δ ^ (γ - 1) - 1) / (γ - 1) + δ⁻¹ - 1) := rfl

private lemma contDiffOn_polytropicFluidPressure {κ γ : ℝ} {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ polytropicFluidPressure κ γ p.1)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_fst_rpow.sub contDiffOn_const)

/-- For all `κ > 0` and `γ > 0`, `(polytropicFluidPRad κ γ, polytropicFluidPTan κ γ)` is an
elastic constitutive function with bulk modulus `κ` and Poisson ratio `ν = 1 / 2`. -/
theorem isElasticConstitutive_polytropicFluid {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    IsElasticConstitutive κ (1 / 2)
      (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ) := by
  have hc2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ polytropicFluidPressure κ γ p.1)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := contDiffOn_polytropicFluidPressure
  have hd : partialDelta (polytropicFluidPRad κ γ) 1 1 = κ := by
    refine partialDelta_eq_of_hasDerivAt ?_
    have hraw : HasDerivAt (fun s : ℝ ↦ (κ / γ) * (s ^ γ - 1))
        ((κ / γ) * (γ * (1 : ℝ) ^ (γ - 1) - 0)) 1 :=
      ((Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).sub (hasDerivAt_const 1 1)).const_mul
        (κ / γ)
    refine hraw.congr_deriv ?_
    rw [Real.one_rpow, sub_zero, mul_one, div_mul_cancel₀ _ hγ.ne']
  have he_rad : partialEta (polytropicFluidPRad κ γ) 1 1 = 0 := by
    rw [partialEta_def]; exact deriv_const 1 _
  have he_tan : partialEta (polytropicFluidPTan κ γ) 1 1 = 0 := by
    rw [partialEta_def]; exact deriv_const 1 _
  refine ⟨hκ, by norm_num, le_rfl, hc2, hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ _
    refine ⟨rfl, ?_⟩
    rw [partialEta_def]
    simp only [polytropicFluidPRad_def, polytropicFluidPTan_def]
    exact deriv_const δ _
  · simp [polytropicFluidPRad_def, polytropicFluidPressure_def]
  · simp [polytropicFluidPTan_def, polytropicFluidPressure_def]
  · rw [hd, inv_mul_cancel₀ hκ.ne']; norm_num
  · rw [he_rad]; norm_num
  · change κ⁻¹ * partialDelta (polytropicFluidPRad κ γ) 1 1 = _
    rw [hd, inv_mul_cancel₀ hκ.ne']; norm_num
  · rw [he_tan]; norm_num

/-- For all `κ > 0` and `γ > 0`, `(polytropicFluidPRad κ γ, polytropicFluidPTan κ γ)` is a fluid
constitutive function. -/
theorem isFluidConstitutive_polytropicFluid {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    IsFluidConstitutive (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ) :=
  ⟨⟨κ, 1 / 2, isElasticConstitutive_polytropicFluid hκ hγ⟩,
    ⟨polytropicFluidPressure κ γ, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- For all `κ > 0` and `γ > 0`, `polytropicFluidStoredEnergy κ γ` witnesses hyperelasticity of
`(polytropicFluidPRad κ γ, polytropicFluidPTan κ γ)`. -/
theorem isHyperelasticWith_polytropicFluid {κ γ : ℝ} (_hκ : 0 < κ) (hγ : 0 < γ) :
    IsHyperelasticWith (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ)
      (polytropicFluidStoredEnergy κ γ) := by
  by_cases hγ1 : γ = 1
  · subst hγ1
    have hw_eq : Function.uncurry (polytropicFluidStoredEnergy κ 1) =
        fun p : ℝ × ℝ ↦ κ * (Real.log p.1 + p.1⁻¹ - 1) := by
      ext p; simp [Function.uncurry, polytropicFluidStoredEnergy_def]
    have hc3 : ContDiffOn ℝ 3 (Function.uncurry (polytropicFluidStoredEnergy κ 1))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      rw [hw_eq]
      exact contDiffOn_const.mul
        (((contDiffOn_fst_pos.log fun _ hp ↦ hp.1.ne').add contDiffOn_fst_inv).sub
          contDiffOn_const)
    refine ⟨hc3, by simp [polytropicFluidStoredEnergy_def], fun δ hδ η _ ↦ ?_⟩
    have hlog : HasDerivAt Real.log δ⁻¹ δ := Real.hasDerivAt_log hδ.ne'
    have hinv : HasDerivAt Inv.inv (-(δ ^ 2)⁻¹) δ := hasDerivAt_inv hδ.ne'
    have hder : HasDerivAt (fun s ↦ polytropicFluidStoredEnergy κ 1 s η)
        (κ * (δ⁻¹ + -(δ ^ 2)⁻¹ - 0)) δ := by
      simpa [polytropicFluidStoredEnergy_def] using
        ((hlog.add hinv).sub (hasDerivAt_const δ 1)).const_mul κ
    have hd : partialDelta (polytropicFluidStoredEnergy κ 1) δ η = κ * (δ⁻¹ - (δ ^ 2)⁻¹) := by
      simpa [sub_eq_add_neg] using partialDelta_eq_of_hasDerivAt hder
    have he : partialEta (polytropicFluidStoredEnergy κ 1) δ η = 0 := by
      rw [partialEta_def]; exact deriv_const η _
    have h1 : polytropicFluidPRad κ 1 δ η =
        δ ^ 2 * partialDelta (polytropicFluidStoredEnergy κ 1) δ η := by
      rw [hd, polytropicFluidPRad_def, polytropicFluidPressure_def, Real.rpow_one, div_one]
      have hδne : δ ≠ 0 := hδ.ne'
      field_simp
    have h2 : polytropicFluidPTan κ 1 δ η =
        polytropicFluidPRad κ 1 δ η +
          (3 / 2) * δ * η * partialEta (polytropicFluidStoredEnergy κ 1) δ η := by
      rw [he, mul_zero, add_zero, polytropicFluidPTan_def, polytropicFluidPRad_def]
    exact ⟨h1, h2⟩
  · have hγm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
    have hw_eq : Function.uncurry (polytropicFluidStoredEnergy κ γ) =
        fun p : ℝ × ℝ ↦ (κ / γ) * ((p.1 ^ (γ - 1) - 1) / (γ - 1) + p.1⁻¹ - 1) := by
      ext p; simp [Function.uncurry, polytropicFluidStoredEnergy_def, hγ1]
    have hc3 : ContDiffOn ℝ 3 (Function.uncurry (polytropicFluidStoredEnergy κ γ))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      rw [hw_eq]
      exact contDiffOn_const.mul
        ((((contDiffOn_fst_rpow.sub contDiffOn_const).div_const (γ - 1)).add
          contDiffOn_fst_inv).sub contDiffOn_const)
    refine ⟨hc3, ?_, fun δ hδ η _ ↦ ?_⟩
    · simp [polytropicFluidStoredEnergy_def, hγ1]
    · have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ (γ - 1) - 1) / (γ - 1)) (δ ^ (γ - 2)) δ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (γ - 1) - 1) ((γ - 1) * δ ^ (γ - 1 - 1) - 0) δ :=
          (Real.hasDerivAt_rpow_const (Or.inl hδ.ne')).sub (hasDerivAt_const δ 1)
        refine (h1.div_const (γ - 1)).congr_deriv ?_
        rw [sub_zero, mul_div_cancel_left₀ _ hγm1, show γ - 1 - 1 = γ - 2 by ring]
      have hinv : HasDerivAt Inv.inv (-(δ ^ 2)⁻¹) δ := hasDerivAt_inv hδ.ne'
      have hder : HasDerivAt (fun s ↦ polytropicFluidStoredEnergy κ γ s η)
          ((κ / γ) * (δ ^ (γ - 2) + -(δ ^ 2)⁻¹ - 0)) δ := by
        simpa [polytropicFluidStoredEnergy_def, hγ1] using
          ((hpow.add hinv).sub (hasDerivAt_const δ 1)).const_mul (κ / γ)
      have hd : partialDelta (polytropicFluidStoredEnergy κ γ) δ η =
          (κ / γ) * (δ ^ (γ - 2) - (δ ^ 2)⁻¹) := by
        simpa [sub_eq_add_neg] using partialDelta_eq_of_hasDerivAt hder
      have he : partialEta (polytropicFluidStoredEnergy κ γ) δ η = 0 := by
        rw [partialEta_def]; exact deriv_const η _
      have hδne : δ ≠ 0 := hδ.ne'
      have hpow_mul : δ ^ 2 * δ ^ (γ - 2) = δ ^ γ :=
        pos_sq_mul_rpow hδ (by ring)
      have h1 : polytropicFluidPRad κ γ δ η =
          δ ^ 2 * partialDelta (polytropicFluidStoredEnergy κ γ) δ η := by
        rw [hd, polytropicFluidPRad_def, polytropicFluidPressure_def]
        calc
          (κ / γ) * (δ ^ γ - 1) = (κ / γ) * (δ ^ 2 * δ ^ (γ - 2) - δ ^ 2 * (δ ^ 2)⁻¹) := by
            rw [hpow_mul, mul_inv_cancel₀ (pow_ne_zero 2 hδne)]
          _ = δ ^ 2 * ((κ / γ) * (δ ^ (γ - 2) - (δ ^ 2)⁻¹)) := by ring
      have h2 : polytropicFluidPTan κ γ δ η =
          polytropicFluidPRad κ γ δ η +
            (3 / 2) * δ * η * partialEta (polytropicFluidStoredEnergy κ γ) δ η := by
        rw [he, mul_zero, add_zero, polytropicFluidPTan_def, polytropicFluidPRad_def]
      exact ⟨h1, h2⟩

/-- Hyperelasticity of the polytropic fluid constitutive function for all `κ > 0` and `γ > 0`. -/
theorem isHyperelastic_polytropicFluid {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) :
    IsHyperelastic (polytropicFluidPRad κ γ) (polytropicFluidPTan κ γ) :=
  ⟨polytropicFluidStoredEnergy κ γ, isHyperelasticWith_polytropicFluid hκ hγ⟩

end FluidAndPolytropic

/-! ### 5. Saint-Venant Kirchhoff Constitutive Model -/

section SVK

/-- Saint-Venant Kirchhoff stored energy function `\widehat{w}_\mathrm{SVK}` from `\label{SVK}`
(`Polytropic_prestressed12.tex`, lines 943–946). -/
def svkStoredEnergy (κ ν δ η : ℝ) : ℝ :=
  κ * (η ^ (-(4 / 3 : ℝ)) * (3 * (1 - ν) / (8 * (1 + ν)) * (δ / η) ^ (-4 : ℤ) +
      3 * ν / (2 * (1 + ν)) * (δ / η) ^ (-2 : ℤ) + 3 / (4 * (1 + ν))) +
    η ^ (-(2 / 3 : ℝ)) * (-(3 / 4) * (δ / η) ^ (-2 : ℤ) - 3 / 2) + 9 / 8)

/-- Defining equation for `svkStoredEnergy`. -/
theorem svkStoredEnergy_def (κ ν δ η : ℝ) :
    svkStoredEnergy κ ν δ η =
      κ * (η ^ (-(4 / 3 : ℝ)) * (3 * (1 - ν) / (8 * (1 + ν)) * (δ / η) ^ (-4 : ℤ) +
          3 * ν / (2 * (1 + ν)) * (δ / η) ^ (-2 : ℤ) + 3 / (4 * (1 + ν))) +
        η ^ (-(2 / 3 : ℝ)) * (-(3 / 4) * (δ / η) ^ (-2 : ℤ) - 3 / 2) + 9 / 8) := rfl

/-- Radial pressure function `\widehat{p}_\mathrm{rad,SVK}` associated to `\label{SVK}`. -/
def svkPRad (κ ν δ η : ℝ) : ℝ :=
  κ * (-(3 * (1 - ν) / (2 * (1 + ν))) * (δ ^ 3)⁻¹ * η ^ (8 / 3 : ℝ) -
    3 * ν / (1 + ν) * δ⁻¹ * η ^ (2 / 3 : ℝ) + (3 / 2) * δ⁻¹ * η ^ (4 / 3 : ℝ))

/-- Defining equation for `svkPRad`. -/
theorem svkPRad_def (κ ν δ η : ℝ) :
    svkPRad κ ν δ η =
      κ * (-(3 * (1 - ν) / (2 * (1 + ν))) * (δ ^ 3)⁻¹ * η ^ (8 / 3 : ℝ) -
        3 * ν / (1 + ν) * δ⁻¹ * η ^ (2 / 3 : ℝ) + (3 / 2) * δ⁻¹ * η ^ (4 / 3 : ℝ)) := rfl

/-- Tangential pressure function `\widehat{p}_\mathrm{tan,SVK}` associated to `\label{SVK}`. -/
def svkPTan (κ ν δ η : ℝ) : ℝ :=
  κ * (-(3 * ν / (2 * (1 + ν))) * δ⁻¹ * η ^ (2 / 3 : ℝ) -
    3 / (2 * (1 + ν)) * δ * η ^ (-(4 / 3 : ℝ)) + (3 / 2) * δ * η ^ (-(2 / 3 : ℝ)))

/-- Defining equation for `svkPTan`. -/
theorem svkPTan_def (κ ν δ η : ℝ) :
    svkPTan κ ν δ η =
      κ * (-(3 * ν / (2 * (1 + ν))) * δ⁻¹ * η ^ (2 / 3 : ℝ) -
        3 / (2 * (1 + ν)) * δ * η ^ (-(4 / 3 : ℝ)) + (3 / 2) * δ * η ^ (-(2 / 3 : ℝ))) := rfl

private lemma svkStoredEnergy_eq_expanded {κ ν δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    svkStoredEnergy κ ν δ η =
      κ * (3 * (1 - ν) / (8 * (1 + ν))) * δ ^ (-4 : ℝ) * η ^ (8 / 3 : ℝ) +
      κ * (3 * ν / (2 * (1 + ν))) * δ ^ (-2 : ℝ) * η ^ (2 / 3 : ℝ) +
      κ * (3 / (4 * (1 + ν))) * η ^ (-(4 / 3 : ℝ)) +
      κ * (-(3 / 4)) * δ ^ (-2 : ℝ) * η ^ (4 / 3 : ℝ) +
      κ * (-(3 / 2)) * η ^ (-(2 / 3 : ℝ)) +
      κ * (9 / 8) := by
  have hz4 : (δ / η) ^ (-4 : ℤ) = δ ^ (-4 : ℝ) * η ^ (4 : ℝ) := by
    rw [zpow_neg, div_zpow, inv_div, div_eq_mul_inv, Real.rpow_neg hδ.le]
    norm_cast
    rw [mul_comm]
  have hz2 : (δ / η) ^ (-2 : ℤ) = δ ^ (-2 : ℝ) * η ^ (2 : ℝ) := by
    rw [zpow_neg, div_zpow, inv_div, div_eq_mul_inv, Real.rpow_neg hδ.le]
    norm_cast
    rw [mul_comm]
  have he8 : η ^ (-(4 / 3 : ℝ)) * η ^ (4 : ℝ) = η ^ (8 / 3 : ℝ) :=
    pos_rpow_mul_rpow hη (by norm_num)
  have he2 : η ^ (-(4 / 3 : ℝ)) * η ^ (2 : ℝ) = η ^ (2 / 3 : ℝ) :=
    pos_rpow_mul_rpow hη (by norm_num)
  have he4 : η ^ (-(2 / 3 : ℝ)) * η ^ (2 : ℝ) = η ^ (4 / 3 : ℝ) :=
    pos_rpow_mul_rpow hη (by norm_num)
  rw [svkStoredEnergy_def, hz4, hz2]
  calc
    κ * (η ^ (-(4 / 3 : ℝ)) *
        (3 * (1 - ν) / (8 * (1 + ν)) * (δ ^ (-4 : ℝ) * η ^ (4 : ℝ)) +
          3 * ν / (2 * (1 + ν)) * (δ ^ (-2 : ℝ) * η ^ (2 : ℝ)) + 3 / (4 * (1 + ν))) +
      η ^ (-(2 / 3 : ℝ)) * (-(3 / 4) * (δ ^ (-2 : ℝ) * η ^ (2 : ℝ)) - 3 / 2) + 9 / 8)
        = κ * (3 * (1 - ν) / (8 * (1 + ν))) * δ ^ (-4 : ℝ) * (η ^ (-(4 / 3 : ℝ)) * η ^ (4 : ℝ)) +
          κ * (3 * ν / (2 * (1 + ν))) * δ ^ (-2 : ℝ) * (η ^ (-(4 / 3 : ℝ)) * η ^ (2 : ℝ)) +
          κ * (3 / (4 * (1 + ν))) * η ^ (-(4 / 3 : ℝ)) +
          κ * (-(3 / 4)) * δ ^ (-2 : ℝ) * (η ^ (-(2 / 3 : ℝ)) * η ^ (2 : ℝ)) +
          κ * (-(3 / 2)) * η ^ (-(2 / 3 : ℝ)) + κ * (9 / 8) := by ring
    _ = _ := by rw [he8, he2, he4]

private lemma svkPRad_eq_expanded {κ ν δ η : ℝ} (hδ : 0 < δ) :
    svkPRad κ ν δ η =
      κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-3 : ℝ) * η ^ (8 / 3 : ℝ) +
      κ * (-(3 * ν / (1 + ν))) * δ ^ (-1 : ℝ) * η ^ (2 / 3 : ℝ) +
      κ * (3 / 2) * δ ^ (-1 : ℝ) * η ^ (4 / 3 : ℝ) := by
  have hd3 : (δ ^ 3)⁻¹ = δ ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hδ.le]; norm_cast
  have hd1 : δ⁻¹ = δ ^ (-1 : ℝ) := (Real.rpow_neg_one δ).symm
  rw [svkPRad_def, hd3, hd1]
  ring

private lemma svkPTan_eq_expanded {κ ν δ η : ℝ} :
    svkPTan κ ν δ η =
      κ * (-(3 * ν / (2 * (1 + ν)))) * δ ^ (-1 : ℝ) * η ^ (2 / 3 : ℝ) +
      κ * (-(3 / (2 * (1 + ν)))) * δ ^ (1 : ℝ) * η ^ (-(4 / 3 : ℝ)) +
      κ * (3 / 2) * δ ^ (1 : ℝ) * η ^ (-(2 / 3 : ℝ)) := by
  have hd1 : δ⁻¹ = δ ^ (-1 : ℝ) := (Real.rpow_neg_one δ).symm
  rw [svkPTan_def, hd1, Real.rpow_one]
  ring

private lemma partialDelta_svkStoredEnergy {κ ν δ η : ℝ}
    (hν : 1 + ν ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    partialDelta (svkStoredEnergy κ ν) δ η =
      κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-5 : ℝ) * η ^ (8 / 3 : ℝ) +
      κ * (-(3 * ν / (1 + ν))) * δ ^ (-3 : ℝ) * η ^ (2 / 3 : ℝ) +
      κ * (3 / 2) * δ ^ (-3 : ℝ) * η ^ (4 / 3 : ℝ) := by
  have hev : (fun s ↦ svkStoredEnergy κ ν s η) =ᶠ[𝓝 δ] fun s ↦
      κ * (3 * (1 - ν) / (8 * (1 + ν))) * η ^ (8 / 3 : ℝ) * s ^ (-4 : ℝ) +
      (κ * (3 * ν / (2 * (1 + ν))) * η ^ (2 / 3 : ℝ) +
        κ * (-(3 / 4)) * η ^ (4 / 3 : ℝ)) * s ^ (-2 : ℝ) +
      (κ * (3 / (4 * (1 + ν))) * η ^ (-(4 / 3 : ℝ)) +
        κ * (-(3 / 2)) * η ^ (-(2 / 3 : ℝ)) + κ * (9 / 8)) := by
    filter_upwards [Ioi_mem_nhds hδ] with s hs; rw [svkStoredEnergy_eq_expanded hs hη]; ring
  rw [partialDelta_def, hev.deriv_eq, deriv_two_rpow_add_const hδ.ne']
  norm_num only; field_simp; ring

private lemma partialEta_svkStoredEnergy {κ ν δ η : ℝ}
    (hν : 1 + ν ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    partialEta (svkStoredEnergy κ ν) δ η =
      κ * ((1 - ν) / (1 + ν)) * δ ^ (-4 : ℝ) * η ^ (5 / 3 : ℝ) +
      κ * (ν / (1 + ν)) * δ ^ (-2 : ℝ) * η ^ (-(1 / 3 : ℝ)) +
      κ * (-(1 / (1 + ν))) * η ^ (-(7 / 3 : ℝ)) +
      κ * (-1) * δ ^ (-2 : ℝ) * η ^ (1 / 3 : ℝ) + κ * 1 * η ^ (-(5 / 3 : ℝ)) := by
  have hev : svkStoredEnergy κ ν δ =ᶠ[𝓝 η] fun t ↦
      (κ * (3 * (1 - ν) / (8 * (1 + ν))) * δ ^ (-4 : ℝ)) * t ^ (8 / 3 : ℝ) +
      (κ * (3 * ν / (2 * (1 + ν))) * δ ^ (-2 : ℝ)) * t ^ (2 / 3 : ℝ) +
      (κ * (3 / (4 * (1 + ν)))) * t ^ (-(4 / 3 : ℝ)) +
      (κ * (-(3 / 4)) * δ ^ (-2 : ℝ)) * t ^ (4 / 3 : ℝ) +
      (κ * (-(3 / 2))) * t ^ (-(2 / 3 : ℝ)) + κ * (9 / 8) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht; rw [svkStoredEnergy_eq_expanded hδ ht]
  rw [partialEta_def, hev.deriv_eq, deriv_five_rpow_add_const hη.ne']; norm_num only; field_simp

private lemma contDiffOn_svkStoredEnergy {κ ν : ℝ} :
    ContDiffOn ℝ 3 (Function.uncurry (svkStoredEnergy κ ν)) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hdiv : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.1 / p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_fst_pos.div contDiffOn_snd_pos fun _ hp ↦ hp.2.ne'
  have hdiv_ne : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), p.1 / p.2 ≠ 0 :=
    fun _ hp ↦ div_ne_zero hp.1.ne' hp.2.ne'
  have hz4 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-4 : ℤ))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := hdiv.zpow (Or.inl hdiv_ne)
  have hz2 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-2 : ℤ))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := hdiv.zpow (Or.inl hdiv_ne)
  exact contDiffOn_const.mul
    (((contDiffOn_snd_rpow.mul (((contDiffOn_const.mul hz4).add
      (contDiffOn_const.mul hz2)).add contDiffOn_const)).add
      (contDiffOn_snd_rpow.mul ((contDiffOn_const.mul hz2).sub contDiffOn_const))).add
      contDiffOn_const)

/-- For `1 + ν ≠ 0`, `svkStoredEnergy κ ν` witnesses hyperelasticity of
`(svkPRad κ ν, svkPTan κ ν)`. -/
theorem isHyperelasticWith_svk {κ ν : ℝ} (hν : 1 + ν ≠ 0) :
    IsHyperelasticWith (svkPRad κ ν) (svkPTan κ ν) (svkStoredEnergy κ ν) := by
  refine ⟨contDiffOn_svkStoredEnergy, ?_, fun δ hδ η hη ↦ ?_⟩
  · rw [svkStoredEnergy_def]
    simp only [Real.one_rpow, div_one, one_zpow, mul_one]
    field_simp; ring
  · have hd : δ ^ 2 * partialDelta (svkStoredEnergy κ ν) δ η = svkPRad κ ν δ η := by
      rw [partialDelta_svkStoredEnergy hν hδ hη, svkPRad_eq_expanded hδ]
      have h5 : δ ^ 2 * δ ^ (-5 : ℝ) = δ ^ (-3 : ℝ) := pos_sq_mul_rpow hδ (by norm_num)
      have h3 : δ ^ 2 * δ ^ (-3 : ℝ) = δ ^ (-1 : ℝ) := pos_sq_mul_rpow hδ (by norm_num)
      calc
        δ ^ 2 * (κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-5 : ℝ) * η ^ (8 / 3 : ℝ) +
            κ * (-(3 * ν / (1 + ν))) * δ ^ (-3 : ℝ) * η ^ (2 / 3 : ℝ) +
            κ * (3 / 2) * δ ^ (-3 : ℝ) * η ^ (4 / 3 : ℝ))
            = κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * (δ ^ 2 * δ ^ (-5 : ℝ)) * η ^ (8 / 3 : ℝ) +
              κ * (-(3 * ν / (1 + ν))) * (δ ^ 2 * δ ^ (-3 : ℝ)) * η ^ (2 / 3 : ℝ) +
              κ * (3 / 2) * (δ ^ 2 * δ ^ (-3 : ℝ)) * η ^ (4 / 3 : ℝ) := by ring
        _ = _ := by rw [h5, h3]
    have ht : svkPTan κ ν δ η =
        svkPRad κ ν δ η + (3 / 2) * δ * η * partialEta (svkStoredEnergy κ ν) δ η := by
      rw [partialEta_svkStoredEnergy hν hδ hη, svkPRad_eq_expanded hδ, svkPTan_eq_expanded]
      have hd4 : δ * δ ^ (-4 : ℝ) = δ ^ (-3 : ℝ) := pos_mul_rpow hδ (by norm_num)
      have hd2 : δ * δ ^ (-2 : ℝ) = δ ^ (-1 : ℝ) := pos_mul_rpow hδ (by norm_num)
      have he8 : η * η ^ (5 / 3 : ℝ) = η ^ (8 / 3 : ℝ) := pos_mul_rpow hη (by norm_num)
      have he2 : η * η ^ (-(1 / 3 : ℝ)) = η ^ (2 / 3 : ℝ) := pos_mul_rpow hη (by norm_num)
      have he43n : η * η ^ (-(7 / 3 : ℝ)) = η ^ (-(4 / 3 : ℝ)) := pos_mul_rpow hη (by norm_num)
      have he4 : η * η ^ (1 / 3 : ℝ) = η ^ (4 / 3 : ℝ) := pos_mul_rpow hη (by norm_num)
      have he23n : η * η ^ (-(5 / 3 : ℝ)) = η ^ (-(2 / 3 : ℝ)) := pos_mul_rpow hη (by norm_num)
      calc
        κ * (-(3 * ν / (2 * (1 + ν)))) * δ ^ (-1 : ℝ) * η ^ (2 / 3 : ℝ) +
            κ * (-(3 / (2 * (1 + ν)))) * δ ^ (1 : ℝ) * η ^ (-(4 / 3 : ℝ)) +
            κ * (3 / 2) * δ ^ (1 : ℝ) * η ^ (-(2 / 3 : ℝ))
            = (κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-3 : ℝ) * η ^ (8 / 3 : ℝ) +
                κ * (-(3 * ν / (1 + ν))) * δ ^ (-1 : ℝ) * η ^ (2 / 3 : ℝ) +
                κ * (3 / 2) * δ ^ (-1 : ℝ) * η ^ (4 / 3 : ℝ)) +
              (3 / 2) * (κ * ((1 - ν) / (1 + ν)) * (δ * δ ^ (-4 : ℝ)) * (η * η ^ (5 / 3 : ℝ)) +
                κ * (ν / (1 + ν)) * (δ * δ ^ (-2 : ℝ)) * (η * η ^ (-(1 / 3 : ℝ))) +
                κ * (-(1 / (1 + ν))) * δ * (η * η ^ (-(7 / 3 : ℝ))) +
                κ * (-1) * (δ * δ ^ (-2 : ℝ)) * (η * η ^ (1 / 3 : ℝ)) +
                κ * 1 * δ * (η * η ^ (-(5 / 3 : ℝ)))) := by
          rw [hd4, hd2, he8, he2, he43n, he4, he23n, Real.rpow_one]; field_simp; ring
        _ = _ := by ring
    exact ⟨hd.symm, ht⟩

private lemma partialDelta_svkPRad {κ ν δ η : ℝ} (hν : 1 + ν ≠ 0) (hδ : 0 < δ) :
    partialDelta (svkPRad κ ν) δ η =
      κ * (9 * (1 - ν) / (2 * (1 + ν))) * δ ^ (-4 : ℝ) * η ^ (8 / 3 : ℝ) +
      κ * (3 * ν / (1 + ν)) * δ ^ (-2 : ℝ) * η ^ (2 / 3 : ℝ) -
      κ * (3 / 2) * δ ^ (-2 : ℝ) * η ^ (4 / 3 : ℝ) := by
  have hev : (fun s ↦ svkPRad κ ν s η) =ᶠ[𝓝 δ] fun s ↦
      (κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * η ^ (8 / 3 : ℝ)) * s ^ (-3 : ℝ) +
      (κ * (-(3 * ν / (1 + ν))) * η ^ (2 / 3 : ℝ) +
        κ * (3 / 2) * η ^ (4 / 3 : ℝ)) * s ^ (-1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hδ] with s hs; rw [svkPRad_eq_expanded hs]; ring
  rw [partialDelta_def, hev.deriv_eq, deriv_two_rpow hδ.ne']; norm_num only; field_simp; ring

private lemma partialEta_svkPRad {κ ν δ η : ℝ} (hν : 1 + ν ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    partialEta (svkPRad κ ν) δ η =
      κ * (-(4 * (1 - ν) / (1 + ν))) * δ ^ (-3 : ℝ) * η ^ (5 / 3 : ℝ) +
      κ * (-(2 * ν / (1 + ν))) * δ ^ (-1 : ℝ) * η ^ (-(1 / 3 : ℝ)) +
      κ * 2 * δ ^ (-1 : ℝ) * η ^ (1 / 3 : ℝ) := by
  have hev : svkPRad κ ν δ =ᶠ[𝓝 η] fun t ↦
      (κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-3 : ℝ)) * t ^ (8 / 3 : ℝ) +
      (κ * (-(3 * ν / (1 + ν))) * δ ^ (-1 : ℝ)) * t ^ (2 / 3 : ℝ) +
      (κ * (3 / 2) * δ ^ (-1 : ℝ)) * t ^ (4 / 3 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hη] with t _; rw [svkPRad_eq_expanded hδ]
  rw [partialEta_def, hev.deriv_eq, deriv_three_rpow hη.ne']; norm_num only; field_simp; ring

private lemma partialDelta_svkPTan {κ ν δ η : ℝ} (hν : 1 + ν ≠ 0) (hδ : 0 < δ) :
    partialDelta (svkPTan κ ν) δ η =
      κ * (3 * ν / (2 * (1 + ν))) * δ ^ (-2 : ℝ) * η ^ (2 / 3 : ℝ) -
      κ * (3 / (2 * (1 + ν))) * η ^ (-(4 / 3 : ℝ)) + κ * (3 / 2) * η ^ (-(2 / 3 : ℝ)) := by
  have hev : (fun s ↦ svkPTan κ ν s η) =ᶠ[𝓝 δ] fun s ↦
      (κ * (-(3 * ν / (2 * (1 + ν)))) * η ^ (2 / 3 : ℝ)) * s ^ (-1 : ℝ) +
      (κ * (-(3 / (2 * (1 + ν)))) * η ^ (-(4 / 3 : ℝ)) +
        κ * (3 / 2) * η ^ (-(2 / 3 : ℝ))) * s ^ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hδ] with s _; rw [svkPTan_eq_expanded]; ring
  rw [partialDelta_def, hev.deriv_eq, deriv_two_rpow hδ.ne']
  norm_num only; rw [Real.rpow_zero]; field_simp; ring

private lemma partialEta_svkPTan {κ ν δ η : ℝ} (hν : 1 + ν ≠ 0) (hη : 0 < η) :
    partialEta (svkPTan κ ν) δ η =
      κ * (-(ν / (1 + ν))) * δ ^ (-1 : ℝ) * η ^ (-(1 / 3 : ℝ)) +
      κ * (2 / (1 + ν)) * δ * η ^ (-(7 / 3 : ℝ)) - κ * δ * η ^ (-(5 / 3 : ℝ)) := by
  have hev : svkPTan κ ν δ =ᶠ[𝓝 η] fun t ↦
      (κ * (-(3 * ν / (2 * (1 + ν)))) * δ ^ (-1 : ℝ)) * t ^ (2 / 3 : ℝ) +
      (κ * (-(3 / (2 * (1 + ν)))) * δ ^ (1 : ℝ)) * t ^ (-(4 / 3 : ℝ)) +
      (κ * (3 / 2) * δ ^ (1 : ℝ)) * t ^ (-(2 / 3 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hη] with t _; rw [svkPTan_eq_expanded]
  rw [partialEta_def, hev.deriv_eq, deriv_three_rpow hη.ne']
  norm_num only; rw [Real.rpow_one]; field_simp; ring

/-- For `κ > 0` and `-1 < ν ≤ 1 / 2`, `(svkPRad κ ν, svkPTan κ ν)` is an elastic constitutive
function. -/
theorem isElasticConstitutive_svk {κ ν : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) :
    IsElasticConstitutive κ ν (svkPRad κ ν) (svkPTan κ ν) := by
  have h1ν : 1 + ν ≠ 0 := by linarith
  have hκne : κ ≠ 0 := hκ.ne'
  have hc2_rad : ContDiffOn ℝ 2 (Function.uncurry (svkPRad κ ν)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_const.mul
      ((((contDiffOn_const.mul contDiffOn_fst_pow_inv).mul contDiffOn_snd_rpow).sub
        ((contDiffOn_const.mul contDiffOn_fst_inv).mul contDiffOn_snd_rpow)).add
        ((contDiffOn_const.mul contDiffOn_fst_inv).mul contDiffOn_snd_rpow))
  have hc2_tan : ContDiffOn ℝ 2 (Function.uncurry (svkPTan κ ν)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_const.mul
      ((((contDiffOn_const.mul contDiffOn_fst_inv).mul contDiffOn_snd_rpow).sub
        ((contDiffOn_const.mul contDiffOn_fst_pos).mul contDiffOn_snd_rpow)).add
        ((contDiffOn_const.mul contDiffOn_fst_pos).mul contDiffOn_snd_rpow))
  refine ⟨hκ, hν1, hν2, hc2_rad, hc2_tan, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have hdiag : svkPRad κ ν δ δ = svkPTan κ ν δ δ := by
      rw [svkPRad_eq_expanded hδ, svkPTan_eq_expanded]
      have ha := pos_rpow_mul_rpow hδ (by norm_num : (-3 : ℝ) + 8 / 3 = -(1 / 3))
      have hb := pos_rpow_mul_rpow hδ (by norm_num : (-1 : ℝ) + 2 / 3 = -(1 / 3))
      have hc := pos_rpow_mul_rpow hδ (by norm_num : (-1 : ℝ) + 4 / 3 = 1 / 3)
      have hd := pos_rpow_mul_rpow hδ (by norm_num : (1 : ℝ) + -(4 / 3) = -(1 / 3))
      have he := pos_rpow_mul_rpow hδ (by norm_num : (1 : ℝ) + -(2 / 3) = 1 / 3)
      calc
        κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * δ ^ (-3 : ℝ) * δ ^ (8 / 3 : ℝ) +
            κ * (-(3 * ν / (1 + ν))) * δ ^ (-1 : ℝ) * δ ^ (2 / 3 : ℝ) +
            κ * (3 / 2) * δ ^ (-1 : ℝ) * δ ^ (4 / 3 : ℝ)
            = κ * (-(3 * (1 - ν) / (2 * (1 + ν)))) * (δ ^ (-3 : ℝ) * δ ^ (8 / 3 : ℝ)) +
              κ * (-(3 * ν / (1 + ν))) * (δ ^ (-1 : ℝ) * δ ^ (2 / 3 : ℝ)) +
              κ * (3 / 2) * (δ ^ (-1 : ℝ) * δ ^ (4 / 3 : ℝ)) := by ring
        _ = κ * (-(3 * ν / (2 * (1 + ν)))) * (δ ^ (-1 : ℝ) * δ ^ (2 / 3 : ℝ)) +
              κ * (-(3 / (2 * (1 + ν)))) * (δ ^ (1 : ℝ) * δ ^ (-(4 / 3 : ℝ))) +
              κ * (3 / 2) * (δ ^ (1 : ℝ) * δ ^ (-(2 / 3 : ℝ))) := by
          rw [ha, hb, hc, hd, he]; field_simp; ring
        _ = _ := by ring
    refine ⟨hdiag, ?_⟩
    have hr : DifferentiableAt ℝ (svkPRad κ ν δ) δ :=
      (((hc2_rad.comp (contDiff_prodMk_right δ).contDiffOn fun t ht ↦ ⟨hδ, ht⟩).differentiableOn
        (by norm_num) δ hδ).differentiableAt (isOpen_Ioi.mem_nhds hδ))
    have ht : DifferentiableAt ℝ (svkPTan κ ν δ) δ :=
      (((hc2_tan.comp (contDiff_prodMk_right δ).contDiffOn fun t ht ↦ ⟨hδ, ht⟩).differentiableOn
        (by norm_num) δ hδ).differentiableAt (isOpen_Ioi.mem_nhds hδ))
    have hsum : deriv (fun t ↦ svkPRad κ ν δ t + 2 * svkPTan κ ν δ t) δ =
        partialEta (svkPRad κ ν) δ δ + 2 * partialEta (svkPTan κ ν) δ δ := by
      rw [partialEta_def, partialEta_def, deriv_fun_add hr (ht.const_mul 2), deriv_const_mul 2 ht]
    rw [partialEta_def, hsum, partialEta_svkPRad h1ν hδ hδ, partialEta_svkPTan h1ν hδ]
    have h1 := pos_rpow_mul_rpow hδ (by norm_num : (-3 : ℝ) + 5 / 3 = -(4 / 3))
    have h2 := pos_rpow_mul_rpow hδ (by norm_num : (-1 : ℝ) + -(1 / 3) = -(4 / 3))
    have h3 := pos_rpow_mul_rpow hδ (by norm_num : (-1 : ℝ) + 1 / 3 = -(2 / 3))
    have h4 := pos_mul_rpow hδ (by norm_num : 1 + -(7 / 3 : ℝ) = -(4 / 3))
    have h5 := pos_mul_rpow hδ (by norm_num : 1 + -(5 / 3 : ℝ) = -(2 / 3))
    calc
      (κ * (-(4 * (1 - ν) / (1 + ν))) * δ ^ (-3 : ℝ) * δ ^ (5 / 3 : ℝ) +
          κ * (-(2 * ν / (1 + ν))) * δ ^ (-1 : ℝ) * δ ^ (-(1 / 3 : ℝ)) +
          κ * 2 * δ ^ (-1 : ℝ) * δ ^ (1 / 3 : ℝ)) +
        2 * (κ * (-(ν / (1 + ν))) * δ ^ (-1 : ℝ) * δ ^ (-(1 / 3 : ℝ)) +
          κ * (2 / (1 + ν)) * δ * δ ^ (-(7 / 3 : ℝ)) - κ * δ * δ ^ (-(5 / 3 : ℝ)))
          = (κ * (-(4 * (1 - ν) / (1 + ν))) * (δ ^ (-3 : ℝ) * δ ^ (5 / 3 : ℝ)) +
              κ * (-(2 * ν / (1 + ν))) * (δ ^ (-1 : ℝ) * δ ^ (-(1 / 3 : ℝ))) +
              κ * 2 * (δ ^ (-1 : ℝ) * δ ^ (1 / 3 : ℝ))) +
            2 * (κ * (-(ν / (1 + ν))) * (δ ^ (-1 : ℝ) * δ ^ (-(1 / 3 : ℝ))) +
              κ * (2 / (1 + ν)) * (δ * δ ^ (-(7 / 3 : ℝ))) -
              κ * (δ * δ ^ (-(5 / 3 : ℝ)))) := by ring
      _ = 0 := by rw [h1, h2, h3, h4, h5]; field_simp; ring
  · rw [svkPRad_def]; simp only [one_pow, inv_one, mul_one, Real.one_rpow]; field_simp; ring
  · rw [svkPTan_def]; simp only [inv_one, mul_one, Real.one_rpow]; field_simp; ring
  · rw [partialDelta_svkPRad h1ν zero_lt_one]; simp only [Real.one_rpow, mul_one]; field_simp; ring
  · rw [partialEta_svkPRad h1ν zero_lt_one zero_lt_one]
    simp only [Real.one_rpow, mul_one]; field_simp; ring
  · rw [partialDelta_svkPTan h1ν zero_lt_one]; simp only [Real.one_rpow, mul_one]; field_simp; ring
  · rw [partialEta_svkPTan h1ν zero_lt_one]; simp only [Real.one_rpow, mul_one]; field_simp; ring

/-- For `κ > 0` and `-1 < ν < 1 / 2`, the Saint-Venant Kirchhoff constitutive function is not a
fluid constitutive function. -/
theorem not_isFluidConstitutive_svk {κ ν : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν < 1 / 2) :
    ¬ IsFluidConstitutive (svkPRad κ ν) (svkPTan κ ν) := by
  intro hfl
  have hnu := hfl.nu_eq_half (isElasticConstitutive_svk hκ hν1 hν2.le)
  linarith

end SVK

end Papers.arxiv_2104_11126
