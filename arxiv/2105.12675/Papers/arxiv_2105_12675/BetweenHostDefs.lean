module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Between-Host Cholera Model Definitions and Characteristic Calculus

This module defines the size-structured between-host cholera model from Section 3 of Beryl Musundi's
immuno-epidemiological cholera paper, together with the characteristic transit-age coordinate,
survival kernel, basic reproduction number, linearized disease-free characteristic function,
characteristic PDE density formula, mild and classical solution predicates, and concrete
subcritical/supercritical parameter benchmarks.

1. **Between-host parameters and admissibility**: `Cholera.BetweenHostParams` bundles the eight
   scalar parameters `(ω₀, r, μ₁, μ₃, ρ, βh, βe, σ)` and four immune-status functions
   `(P, g, μ₂, ξ)` with zero `Prop` fields. `Cholera.BetweenHostParams.IsAdmissible` captures
   positivity of `(ω₀, r, μ₁, μ₃, σ)`, nonnegativity of `(ρ, βh, βe)`, continuity of
   `(P, g, μ₂, ξ)` on `[0, ω₀]`, strict positivity of `g` on `[0, ω₀]`, and nonnegativity of
   `(P, μ₂, ξ)` on `[0, ω₀]`, while `Cholera.BetweenHostParams.IsNoWaning` records `ρ = 0`.
2. **Characteristic transit age and inverse**: `Cholera.charAge`, `Cholera.maxTransitAge`, and
   `Cholera.charAgeInv` define $G(\omega) = \int_0^\omega g(\tau)^{-1}\,\mathrm{d}\tau$,
   $G(\omega_0)$, and $G^{-1}$ on $[0, G(\omega_0)]$, together with differentiability, strict
   monotonicity, surjectivity onto $[0, G(\omega_0)]$, continuity and differentiability of
   `charAgeInv`, and the exact change-of-variables identities
   `Cholera.intervalIntegral_comp_charAgeInv` and `Cholera.intervalIntegral_comp_charAgeInv_sub`.
3. **Survival kernel, force of infection, $\mathcal{R}_0$, and DFE**: `Cholera.survivalKernel`
   defines $\pi(\omega) = g(\omega)^{-1} \exp(-\int_0^\omega \mu_2(\tau)/g(\tau)\,\mathrm{d}\tau)$
   satisfying $(g\pi)' = -\mu_2\pi$ (`Cholera.hasDerivWithinAt_g_mul_survivalKernel`), alongside
   `Cholera.betweenHostForce`, `Cholera.reproductionNumber`, `Cholera.dfeS`, `Cholera.dfeCharFn`,
   and the threshold identity `Cholera.dfeCharFn_zero_eq`.
4. **Characteristic density and solution predicates**: `Cholera.charDensity` formalizes the
   characteristic representation of `I(t, ω)` (including nonnegativity and joint continuity on
   `[0, ∞) × [0, ω₀]` under the boundary compatibility `q.g 0 * φ 0 = H 0`), accompanied by
   `Cholera.IsBetweenHostMildSol` and `Cholera.IsBetweenHostClassicalSol`.
5. **Concrete cholera benchmarks**: `Cholera.choleraSubcritParams` ($\mathcal{R}_0 < 1$) and
   `Cholera.choleraSupercritParams` ($1 < \mathcal{R}_0$) provide admissible no-waning cholera
   parameter realizations with strictly positive biological rates and functions.

## Main declarations

- `Cholera.BetweenHostParams`, `Cholera.BetweenHostParams.IsAdmissible`,
  `Cholera.BetweenHostParams.IsNoWaning`
- `Cholera.charAge`, `Cholera.maxTransitAge`, `Cholera.charAgeInv`,
  `Cholera.hasDerivWithinAt_charAge`, `Cholera.hasDerivAt_charAge`,
  `Cholera.strictMonoOn_charAge`, `Cholera.surjOn_charAge`, `Cholera.continuousOn_charAgeInv`,
  `Cholera.hasDerivWithinAt_charAgeInv`, `Cholera.intervalIntegral_comp_charAgeInv`,
  `Cholera.intervalIntegral_comp_charAgeInv_sub`
- `Cholera.survivalKernel`, `Cholera.hasDerivWithinAt_g_mul_survivalKernel`,
  `Cholera.betweenHostForce`, `Cholera.reproductionNumber`, `Cholera.dfeS`,
  `Cholera.dfeCharFn`, `Cholera.dfeCharFn_zero_eq`
- `Cholera.charDensity`, `Cholera.continuousOn_charDensity_of_compatible`,
  `Cholera.IsBetweenHostMildSol`, `Cholera.IsBetweenHostClassicalSol`
- `Cholera.choleraSubcritParams`, `Cholera.choleraSupercritParams`,
  `Cholera.reproductionNumber_choleraSubcritParams_lt_one`,
  `Cholera.one_lt_reproductionNumber_choleraSupercritParams`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.
- Size-structured PDE-ODE system `\label{3.1}`: `Cholera.BetweenHostParams`,
  `Cholera.betweenHostForce`, `Cholera.IsBetweenHostMildSol`,
  `Cholera.IsBetweenHostClassicalSol`.
- Characteristic solution representation (Proposition `\label{prop 3.1}`): `Cholera.charAge`,
  `Cholera.maxTransitAge`, `Cholera.charAgeInv`, `Cholera.survivalKernel`, `Cholera.charDensity`.
- Disease-free equilibrium, basic reproduction number, and characteristic function `\label{3.5}`
  (Section 3.2): `Cholera.dfeS`, `Cholera.reproductionNumber`, `Cholera.dfeCharFn`,
  `Cholera.dfeCharFn_zero_eq`.

## Formalization Notes

- In Proposition `\label{prop 3.1}` of `arXiv:2105.12675v1`, the two branches of the piecewise
  formula for `I(t, ω)` omit the branch-condition inequalities `t < G(ω)` and `t ≥ G(ω)` in the
  LaTeX `\begin{cases}` block; `Cholera.charDensity` restores the standard characteristic split
  `t < charAge q ω` versus `charAge q ω ≤ t` (equivalently `ω < G⁻¹(t)` versus `G⁻¹(t) ≤ ω`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Between-Host Parameters and Admissibility -/

/-- Parameters and immune-status coefficient functions for the size-structured between-host
cholera model on `[0, ω₀]`. -/
@[ext]
structure BetweenHostParams where
  /-- Recovery immune-status threshold `ω₀`. -/
  ω₀ : ℝ
  /-- Recruitment rate `r` of susceptible hosts. -/
  r : ℝ
  /-- Natural death rate `μ₁` of susceptible hosts. -/
  μ₁ : ℝ
  /-- Natural death rate `μ₃` of recovered/immune hosts. -/
  μ₃ : ℝ
  /-- Rate `ρ` of loss of immunity. -/
  ρ : ℝ
  /-- Direct human-to-human transmission rate `βh`. -/
  βh : ℝ
  /-- Indirect environmental transmission rate `βe`. -/
  βe : ℝ
  /-- Decay/death rate `σ` of environmental bacteria. -/
  σ : ℝ
  /-- Within-host pathogen load `P(ω)` as a function of immune status `ω`. -/
  P : ℝ → ℝ
  /-- Individual immune growth rate `g(ω)` along the infection stage `[0, ω₀]`. -/
  g : ℝ → ℝ
  /-- Immune-status-dependent mortality rate `μ₂(ω)` of infected hosts. -/
  μ₂ : ℝ → ℝ
  /-- Environmental bacterial shedding rate `ξ(ω)` of infected hosts. -/
  ξ : ℝ → ℝ

namespace BetweenHostParams

/-- Admissibility of between-host cholera model parameters: strict positivity of
`(ω₀, r, μ₁, μ₃, σ)`, nonnegativity of `(ρ, βh, βe)`, continuity of `(P, g, μ₂, ξ)` on `[0, ω₀]`,
strict positivity of `g` on `[0, ω₀]`, and nonnegativity of `(P, μ₂, ξ)` on `[0, ω₀]`. -/
def IsAdmissible (q : BetweenHostParams) : Prop :=
  0 < q.ω₀ ∧ 0 < q.r ∧ 0 < q.μ₁ ∧ 0 < q.μ₃ ∧
    0 ≤ q.ρ ∧ 0 ≤ q.βh ∧ 0 ≤ q.βe ∧ 0 < q.σ ∧
    ContinuousOn q.P (Icc 0 q.ω₀) ∧ ContinuousOn q.g (Icc 0 q.ω₀) ∧
    ContinuousOn q.μ₂ (Icc 0 q.ω₀) ∧ ContinuousOn q.ξ (Icc 0 q.ω₀) ∧
    (∀ ω ∈ Icc 0 q.ω₀, 0 < q.g ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.P ω) ∧
    (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.μ₂ ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.ξ ω)

/-- Defining equality for `Cholera.BetweenHostParams.IsAdmissible`. -/
theorem isAdmissible_def (q : BetweenHostParams) :
    q.IsAdmissible =
      (0 < q.ω₀ ∧ 0 < q.r ∧ 0 < q.μ₁ ∧ 0 < q.μ₃ ∧
        0 ≤ q.ρ ∧ 0 ≤ q.βh ∧ 0 ≤ q.βe ∧ 0 < q.σ ∧
        ContinuousOn q.P (Icc 0 q.ω₀) ∧ ContinuousOn q.g (Icc 0 q.ω₀) ∧
        ContinuousOn q.μ₂ (Icc 0 q.ω₀) ∧ ContinuousOn q.ξ (Icc 0 q.ω₀) ∧
        (∀ ω ∈ Icc 0 q.ω₀, 0 < q.g ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.P ω) ∧
        (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.μ₂ ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.ξ ω)) := rfl

@[grind =]
theorem isAdmissible_iff {q : BetweenHostParams} :
    q.IsAdmissible ↔
      0 < q.ω₀ ∧ 0 < q.r ∧ 0 < q.μ₁ ∧ 0 < q.μ₃ ∧
        0 ≤ q.ρ ∧ 0 ≤ q.βh ∧ 0 ≤ q.βe ∧ 0 < q.σ ∧
        ContinuousOn q.P (Icc 0 q.ω₀) ∧ ContinuousOn q.g (Icc 0 q.ω₀) ∧
        ContinuousOn q.μ₂ (Icc 0 q.ω₀) ∧ ContinuousOn q.ξ (Icc 0 q.ω₀) ∧
        (∀ ω ∈ Icc 0 q.ω₀, 0 < q.g ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.P ω) ∧
        (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.μ₂ ω) ∧ (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ q.ξ ω) := Iff.rfl

/-- Permanent immunity / no-waning condition `ρ = 0`. -/
def IsNoWaning (q : BetweenHostParams) : Prop := q.ρ = 0

/-- Defining equality for `Cholera.BetweenHostParams.IsNoWaning`. -/
theorem isNoWaning_def (q : BetweenHostParams) : q.IsNoWaning = (q.ρ = 0) := rfl

@[simp, grind =]
theorem isNoWaning_iff {q : BetweenHostParams} : q.IsNoWaning ↔ q.ρ = 0 := Iff.rfl

section AdmissibleAccessors

variable {q : BetweenHostParams}

/-- Positivity `0 < q.ω₀` for admissible parameters. -/
theorem IsAdmissible.ω₀_pos (hq : q.IsAdmissible) : 0 < q.ω₀ := hq.1
/-- Positivity `0 < q.r` for admissible parameters. -/
theorem IsAdmissible.r_pos (hq : q.IsAdmissible) : 0 < q.r := hq.2.1
/-- Positivity `0 < q.μ₁` for admissible parameters. -/
theorem IsAdmissible.μ₁_pos (hq : q.IsAdmissible) : 0 < q.μ₁ := hq.2.2.1
/-- Positivity `0 < q.μ₃` for admissible parameters. -/
theorem IsAdmissible.μ₃_pos (hq : q.IsAdmissible) : 0 < q.μ₃ := hq.2.2.2.1
/-- Nonnegativity `0 ≤ q.ρ` for admissible parameters. -/
theorem IsAdmissible.ρ_nonneg (hq : q.IsAdmissible) : 0 ≤ q.ρ := hq.2.2.2.2.1
/-- Nonnegativity `0 ≤ q.βh` for admissible parameters. -/
theorem IsAdmissible.βh_nonneg (hq : q.IsAdmissible) : 0 ≤ q.βh := hq.2.2.2.2.2.1
/-- Nonnegativity `0 ≤ q.βe` for admissible parameters. -/
theorem IsAdmissible.βe_nonneg (hq : q.IsAdmissible) : 0 ≤ q.βe := hq.2.2.2.2.2.2.1
/-- Positivity `0 < q.σ` for admissible parameters. -/
theorem IsAdmissible.σ_pos (hq : q.IsAdmissible) : 0 < q.σ := hq.2.2.2.2.2.2.2.1
/-- Continuity of `q.P` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.P_cont (hq : q.IsAdmissible) : ContinuousOn q.P (Icc 0 q.ω₀) :=
  hq.2.2.2.2.2.2.2.2.1
/-- Continuity of `q.g` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.g_cont (hq : q.IsAdmissible) : ContinuousOn q.g (Icc 0 q.ω₀) :=
  hq.2.2.2.2.2.2.2.2.2.1
/-- Continuity of `q.μ₂` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.μ₂_cont (hq : q.IsAdmissible) : ContinuousOn q.μ₂ (Icc 0 q.ω₀) :=
  hq.2.2.2.2.2.2.2.2.2.2.1
/-- Continuity of `q.ξ` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.ξ_cont (hq : q.IsAdmissible) : ContinuousOn q.ξ (Icc 0 q.ω₀) :=
  hq.2.2.2.2.2.2.2.2.2.2.2.1
/-- Strict positivity of `q.g` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.g_pos (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 < q.g ω :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.1 ω hω
/-- Nonnegativity of `q.P` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.P_nonneg (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ q.P ω :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω hω
/-- Nonnegativity of `q.μ₂` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.μ₂_nonneg (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ q.μ₂ ω :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω hω
/-- Nonnegativity of `q.ξ` on `[0, q.ω₀]` for admissible parameters. -/
theorem IsAdmissible.ξ_nonneg (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 ≤ q.ξ ω :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ω hω

/-- Uniform positive lower bound for `q.g` on the compact interval `[0, q.ω₀]`. -/
theorem IsAdmissible.exists_pos_le_g (hq : q.IsAdmissible) :
    ∃ c > 0, ∀ ω ∈ Icc 0 q.ω₀, c ≤ q.g ω := by
  have hne : (Icc (0 : ℝ) q.ω₀).Nonempty := ⟨0, le_rfl, hq.ω₀_pos.le⟩
  obtain ⟨ω_min, hω_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hq.g_cont
  exact ⟨q.g ω_min, hq.g_pos hω_min, fun ω hω ↦ isMinOn_iff.mp hmin ω hω⟩

/-- Uniform upper bound for `q.g` on the compact interval `[0, q.ω₀]`. -/
theorem IsAdmissible.exists_g_le (hq : q.IsAdmissible) :
    ∃ C > 0, ∀ ω ∈ Icc 0 q.ω₀, q.g ω ≤ C := by
  have hne : (Icc (0 : ℝ) q.ω₀).Nonempty := ⟨0, le_rfl, hq.ω₀_pos.le⟩
  obtain ⟨ω_max, hω_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hq.g_cont
  exact ⟨q.g ω_max, hq.g_pos hω_max, fun ω hω ↦ isMaxOn_iff.mp hmax ω hω⟩

end AdmissibleAccessors

end BetweenHostParams

/-! ## 2. Characteristic Transit Age and Inverse Coordinate -/

/-- Characteristic transit age $G(\omega) = \int_0^\omega g(\tau)^{-1}\,\mathrm{d}\tau$ measuring
the time required for an infected individual to progress from immune status `0` to `ω`. -/
def charAge (q : BetweenHostParams) (ω : ℝ) : ℝ := ∫ τ in (0 : ℝ)..ω, (q.g τ)⁻¹

/-- Defining equality for `Cholera.charAge`. -/
theorem charAge_def (q : BetweenHostParams) (ω : ℝ) :
    charAge q ω = ∫ τ in (0 : ℝ)..ω, (q.g τ)⁻¹ := rfl

/-- Maximal transit time $G(\omega_0)$ across the infection stage `[0, ω₀]`. -/
def maxTransitAge (q : BetweenHostParams) : ℝ := charAge q q.ω₀

/-- Defining equality for `Cholera.maxTransitAge`. -/
theorem maxTransitAge_def (q : BetweenHostParams) : maxTransitAge q = charAge q q.ω₀ := rfl

/-- Characteristic inverse coordinate $G^{-1}(\tau)$ on `[0, q.ω₀]`, defined via
`Function.invFunOn (charAge q) (Icc 0 q.ω₀)`. -/
def charAgeInv (q : BetweenHostParams) (τ : ℝ) : ℝ := Function.invFunOn (charAge q) (Icc 0 q.ω₀) τ

/-- Defining equality for `Cholera.charAgeInv`. -/
theorem charAgeInv_def (q : BetweenHostParams) (τ : ℝ) :
    charAgeInv q τ = Function.invFunOn (charAge q) (Icc 0 q.ω₀) τ := rfl

@[simp, grind =]
theorem charAge_zero (q : BetweenHostParams) : charAge q 0 = 0 := by simp [charAge_def]

private lemma continuousOn_inv_g {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun τ ↦ (q.g τ)⁻¹) (Icc 0 q.ω₀) :=
  hq.g_cont.inv₀ fun _ hτ ↦ (hq.g_pos hτ).ne'

private lemma continuousOn_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
  hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'

private lemma intervalIntegrable_inv_g {q : BetweenHostParams} (hq : q.IsAdmissible)
    {a b : ℝ} (ha : a ∈ Icc 0 q.ω₀) (hb : b ∈ Icc 0 q.ω₀) :
    IntervalIntegrable (fun τ ↦ (q.g τ)⁻¹) volume a b :=
  ((continuousOn_inv_g hq).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible)
    {a b : ℝ} (ha : a ∈ Icc 0 q.ω₀) (hb : b ∈ Icc 0 q.ω₀) :
    IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume a b :=
  ((continuousOn_div_μ₂_g hq).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Under `q.IsAdmissible`, `charAge q` has derivative `(q.g ω)⁻¹` within `[0, q.ω₀]` at every
`ω ∈ [0, q.ω₀]`. -/
theorem hasDerivWithinAt_charAge {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (charAge q) (q.g ω)⁻¹ (Icc 0 q.ω₀) ω := by
  have hint : IntervalIntegrable (fun τ ↦ (q.g τ)⁻¹) volume 0 ω :=
    intervalIntegrable_inv_g hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ (q.g τ)⁻¹) (𝓝[Icc 0 q.ω₀] ω) :=
    (continuousOn_inv_g hq).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω
  have hcont : ContinuousWithinAt (fun τ ↦ (q.g τ)⁻¹) (Icc 0 q.ω₀) ω :=
    (continuousOn_inv_g hq) ω hω
  exact integral_hasDerivWithinAt_right hint hmeas hcont

/-- Under `q.IsAdmissible`, `charAge q` has two-sided derivative `(q.g ω)⁻¹` at every interior
point `ω ∈ (0, q.ω₀)`. -/
theorem hasDerivAt_charAge {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Ioo 0 q.ω₀) :
    HasDerivAt (charAge q) (q.g ω)⁻¹ ω :=
  (hasDerivWithinAt_charAge hq (Ioo_subset_Icc_self hω)).hasDerivAt (Icc_mem_nhds hω.1 hω.2)

/-- Under `q.IsAdmissible`, `charAge q` is continuous on `[0, q.ω₀]`. -/
theorem continuousOn_charAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (charAge q) (Icc 0 q.ω₀) := fun _ hω ↦
  (hasDerivWithinAt_charAge hq hω).continuousWithinAt

/-- Under `q.IsAdmissible`, `charAge q` is strictly increasing on `[0, q.ω₀]`. -/
theorem strictMonoOn_charAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    StrictMonoOn (charAge q) (Icc 0 q.ω₀) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun ω ↦ (q.g ω)⁻¹)
    (convex_Icc 0 q.ω₀) (continuousOn_charAge hq) (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
  · rw [interior_Icc] at hω
    exact (hasDerivAt_charAge hq hω).hasDerivWithinAt
  · rw [interior_Icc] at hω
    exact inv_pos.mpr (hq.g_pos (Ioo_subset_Icc_self hω))

/-- Under `q.IsAdmissible`, the maximal transit time `maxTransitAge q` is strictly positive. -/
theorem maxTransitAge_pos {q : BetweenHostParams} (hq : q.IsAdmissible) :
    0 < maxTransitAge q := by
  rw [maxTransitAge_def, ← charAge_zero q]
  exact strictMonoOn_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩ ⟨hq.ω₀_pos.le, le_rfl⟩ hq.ω₀_pos

/-- Under `q.IsAdmissible`, `charAge q` maps `[0, q.ω₀]` into `[0, maxTransitAge q]`. -/
theorem mapsTo_charAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    MapsTo (charAge q) (Icc 0 q.ω₀) (Icc 0 (maxTransitAge q)) := by
  intro ω hω
  have hmono := (strictMonoOn_charAge hq).monotoneOn
  refine ⟨?_, hmono hω ⟨hq.ω₀_pos.le, le_rfl⟩ hω.2⟩
  simpa only [charAge_zero] using hmono ⟨le_rfl, hq.ω₀_pos.le⟩ hω hω.1

/-- Under `q.IsAdmissible`, `charAge q` is surjective from `[0, q.ω₀]` onto
`[0, maxTransitAge q]`. -/
theorem surjOn_charAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    SurjOn (charAge q) (Icc 0 q.ω₀) (Icc 0 (maxTransitAge q)) := by
  intro τ hτ
  have hsub := intermediate_value_Icc hq.ω₀_pos.le (continuousOn_charAge hq)
  rw [charAge_zero, ← maxTransitAge_def] at hsub
  exact hsub hτ

/-- Under `q.IsAdmissible`, `charAge q` is a bijection from `[0, q.ω₀]` onto
`[0, maxTransitAge q]`. -/
theorem bijOn_charAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    BijOn (charAge q) (Icc 0 q.ω₀) (Icc 0 (maxTransitAge q)) :=
  ⟨mapsTo_charAge hq, (strictMonoOn_charAge hq).injOn, surjOn_charAge hq⟩

/-- Image of `[0, q.ω₀]` under `charAge q` equals `[0, maxTransitAge q]`. -/
theorem image_charAge_Icc {q : BetweenHostParams} (hq : q.IsAdmissible) :
    charAge q '' Icc 0 q.ω₀ = Icc 0 (maxTransitAge q) :=
  (bijOn_charAge hq).image_eq

/-- For every `τ ∈ [0, maxTransitAge q]`, `charAgeInv q τ ∈ [0, q.ω₀]`. -/
theorem charAgeInv_mem_Icc {q : BetweenHostParams} (hq : q.IsAdmissible)
    {τ : ℝ} (hτ : τ ∈ Icc 0 (maxTransitAge q)) : charAgeInv q τ ∈ Icc 0 q.ω₀ :=
  (surjOn_charAge hq).mapsTo_invFunOn hτ

/-- `charAgeInv q` maps `[0, maxTransitAge q]` into `[0, q.ω₀]`. -/
theorem mapsTo_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible) :
    MapsTo (charAgeInv q) (Icc 0 (maxTransitAge q)) (Icc 0 q.ω₀) :=
  fun _ hτ ↦ charAgeInv_mem_Icc hq hτ

/-- Right inverse property `charAge q (charAgeInv q τ) = τ` for `τ ∈ [0, maxTransitAge q]`. -/
@[simp, grind =]
theorem charAge_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {τ : ℝ} (hτ : τ ∈ Icc 0 (maxTransitAge q)) : charAge q (charAgeInv q τ) = τ :=
  (surjOn_charAge hq).rightInvOn_invFunOn hτ

/-- Left inverse property `charAgeInv q (charAge q ω) = ω` for `ω ∈ [0, q.ω₀]`. -/
@[simp, grind =]
theorem charAgeInv_charAge {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : charAgeInv q (charAge q ω) = ω :=
  (strictMonoOn_charAge hq).injOn.leftInvOn_invFunOn hω

/-- At `τ = 0`, `charAgeInv q 0 = 0`. -/
@[simp, grind =]
theorem charAgeInv_zero {q : BetweenHostParams} (hq : q.IsAdmissible) : charAgeInv q 0 = 0 := by
  simpa only [charAge_zero] using charAgeInv_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩

/-- At `τ = maxTransitAge q`, `charAgeInv q (maxTransitAge q) = q.ω₀`. -/
@[simp, grind =]
theorem charAgeInv_maxTransitAge {q : BetweenHostParams} (hq : q.IsAdmissible) :
    charAgeInv q (maxTransitAge q) = q.ω₀ := by
  simpa only [maxTransitAge_def] using charAgeInv_charAge hq ⟨hq.ω₀_pos.le, le_rfl⟩

/-- `charAgeInv q` is strictly increasing on `[0, maxTransitAge q]`. -/
theorem strictMonoOn_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible) :
    StrictMonoOn (charAgeInv q) (Icc 0 (maxTransitAge q)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  by_contra hle
  have hG := (strictMonoOn_charAge hq).monotoneOn (charAgeInv_mem_Icc hq hτ₂)
    (charAgeInv_mem_Icc hq hτ₁) (le_of_not_gt hle)
  rw [charAge_charAgeInv hq hτ₂, charAge_charAgeInv hq hτ₁] at hG
  exact hlt.not_ge hG

/-- `charAgeInv q` is continuous on `[0, maxTransitAge q]`. -/
theorem continuousOn_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (charAgeInv q) (Icc 0 (maxTransitAge q)) := by
  have hc := continuousOn_invFunOn_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := q.ω₀))
    (continuousOn_charAge hq) (strictMonoOn_charAge hq).injOn
  rwa [image_charAge_Icc hq] at hc

/-- Under `q.IsAdmissible`, `charAgeInv q` has derivative `q.g (charAgeInv q τ)` within
`[0, maxTransitAge q]` at every `τ ∈ [0, maxTransitAge q]`. -/
theorem hasDerivWithinAt_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {τ : ℝ} (hτ : τ ∈ Icc 0 (maxTransitAge q)) :
    HasDerivWithinAt (charAgeInv q) (q.g (charAgeInv q τ)) (Icc 0 (maxTransitAge q)) τ := by
  set ω := charAgeInv q τ
  have hω : ω ∈ Icc 0 q.ω₀ := charAgeInv_mem_Icc hq hτ
  have hg_ne : q.g ω ≠ 0 := (hq.g_pos hω).ne'
  have htend : Tendsto (charAgeInv q) (𝓝[Icc 0 (maxTransitAge q)] τ) (𝓝[Icc 0 q.ω₀] ω) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousOn_charAgeInv hq τ hτ,
      eventually_nhdsWithin_of_forall fun _ hu ↦ charAgeInv_mem_Icc hq hu⟩
  have hev : ∀ᶠ u in 𝓝[Icc 0 (maxTransitAge q)] τ, charAge q (charAgeInv q u) = u :=
    eventually_nhdsWithin_of_forall fun _ hu ↦ charAge_charAgeInv hq hu
  have hfd := HasFDerivWithinAt.of_comp_of_leftInverse htend
    (hasDerivWithinAt_charAge hq hω).hasFDerivWithinAt
    (hasDerivWithinAt_id τ (Icc 0 (maxTransitAge q))).hasFDerivWithinAt hev
    (f'symm := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q.g ω))
    (fun _ ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hg_ne, mul_one]) hτ
  simpa using hfd.hasDerivWithinAt

/-- Under `q.IsAdmissible`, `charAgeInv q` has two-sided derivative `q.g (charAgeInv q τ)` at
every interior point `τ ∈ (0, maxTransitAge q)`. -/
theorem hasDerivAt_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (maxTransitAge q)) :
    HasDerivAt (charAgeInv q) (q.g (charAgeInv q τ)) τ :=
  (hasDerivWithinAt_charAgeInv hq (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)

/-- Change-of-variables formula on subintervals `[a, b] ⊆ [0, q.ω₀]` for the characteristic
coordinate `τ = charAge q ω`:
`∫ τ in (charAge q a)..(charAge q b), h (charAgeInv q τ) * q.g (charAgeInv q τ) = ∫ ω in a..b, h ω`.
-/
theorem intervalIntegral_comp_charAgeInv_sub {q : BetweenHostParams} (hq : q.IsAdmissible)
    {a b : ℝ} (ha : a ∈ Icc 0 q.ω₀) (hb : b ∈ Icc 0 q.ω₀)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 q.ω₀)) :
    ∫ τ in (charAge q a)..(charAge q b), h (charAgeInv q τ) * q.g (charAgeInv q τ) =
      ∫ ω in a..b, h ω := by
  have hcomp_cont : ContinuousOn (fun τ ↦ h (charAgeInv q τ) * q.g (charAgeInv q τ))
      (Icc 0 (maxTransitAge q)) :=
    (hh.comp (continuousOn_charAgeInv hq) (mapsTo_charAgeInv hq)).mul
      (hq.g_cont.comp (continuousOn_charAgeInv hq) (mapsTo_charAgeInv hq))
  have hG_cont : ContinuousOn (charAge q) (uIcc a b) :=
    (continuousOn_charAge hq).mono (uIcc_subset_Icc ha hb)
  have hG_deriv : ∀ ω ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt (charAge q) (q.g ω)⁻¹ (Ioi ω) ω := fun ω hω ↦ by
    have hω_Ioo : ω ∈ Ioo 0 q.ω₀ :=
      ⟨lt_of_le_of_lt (le_min ha.1 hb.1) hω.1, lt_of_lt_of_le hω.2 (max_le ha.2 hb.2)⟩
    exact (hasDerivAt_charAge hq hω_Ioo).hasDerivWithinAt
  have hG_dcont : ContinuousOn (fun ω ↦ (q.g ω)⁻¹) (uIcc a b) :=
    (continuousOn_inv_g hq).mono (uIcc_subset_Icc ha hb)
  have himg_sub : charAge q '' uIcc a b ⊆ Icc 0 (maxTransitAge q) :=
    (image_mono (uIcc_subset_Icc ha hb)).trans (mapsTo_charAge hq).image_subset
  have hsub := intervalIntegral.integral_comp_mul_deriv'' hG_cont hG_deriv hG_dcont
    (hcomp_cont.mono himg_sub)
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ω hω ↦ ?_
  have hω_mem : ω ∈ Icc 0 q.ω₀ := uIcc_subset_Icc ha hb hω
  dsimp only [Function.comp_apply]
  rw [charAgeInv_charAge hq hω_mem]
  have hg_ne : q.g ω ≠ 0 := (hq.g_pos hω_mem).ne'
  field_simp [hg_ne]

/-- Global change-of-variables formula on `[0, q.ω₀]` between immune status `ω` and transit age
`τ = charAge q ω`:
`∫ τ in (0 : ℝ)..(maxTransitAge q), h (charAgeInv q τ) * q.g (charAgeInv q τ) =`
`∫ ω in (0 : ℝ)..q.ω₀, h ω`. -/
theorem intervalIntegral_comp_charAgeInv {q : BetweenHostParams} (hq : q.IsAdmissible)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 q.ω₀)) :
    ∫ τ in (0 : ℝ)..(maxTransitAge q), h (charAgeInv q τ) * q.g (charAgeInv q τ) =
      ∫ ω in (0 : ℝ)..q.ω₀, h ω := by
  simpa only [charAge_zero, maxTransitAge_def] using
    intervalIntegral_comp_charAgeInv_sub hq ⟨le_rfl, hq.ω₀_pos.le⟩ ⟨hq.ω₀_pos.le, le_rfl⟩ hh

/-! ## 3. Survival Kernel, Force of Infection, $\mathcal{R}_0$, and DFE -/

/-- Infected-stage survival kernel
$\pi(\omega) = g(\omega)^{-1} \exp\bigl(-\int_0^\omega \frac{\mu_2(\tau)}{g(\tau)}\,
\mathrm{d}\tau\bigr)$. -/
def survivalKernel (q : BetweenHostParams) (ω : ℝ) : ℝ :=
  (q.g ω)⁻¹ * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)

/-- Defining equality for `Cholera.survivalKernel`. -/
theorem survivalKernel_def (q : BetweenHostParams) (ω : ℝ) :
    survivalKernel q ω = (q.g ω)⁻¹ * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) := rfl

/-- At `ω = 0`, `survivalKernel q 0 = (q.g 0)⁻¹`. -/
@[simp, grind =]
theorem survivalKernel_zero (q : BetweenHostParams) :
    survivalKernel q 0 = (q.g 0)⁻¹ := by
  simp [survivalKernel_def]

/-- Under `q.IsAdmissible`, `survivalKernel q ω > 0` for all `ω ∈ [0, q.ω₀]`. -/
theorem survivalKernel_pos {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 < survivalKernel q ω :=
  mul_pos (inv_pos.mpr (hq.g_pos hω)) (Real.exp_pos _)

/-- Under `q.IsAdmissible`, `survivalKernel q` is continuous on `[0, q.ω₀]`. -/
theorem continuousOn_survivalKernel {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (survivalKernel q) (Icc 0 q.ω₀) := by
  have hint : IntegrableOn (fun τ ↦ q.μ₂ τ / q.g τ) (uIcc 0 q.ω₀) := by
    rw [uIcc_of_le hq.ω₀_pos.le]
    exact (continuousOn_div_μ₂_g hq).integrableOn_Icc
  have hprim : ContinuousOn (fun ω ↦ ∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) := by
    have h1 := continuousOn_primitive_interval hint
    rwa [uIcc_of_le hq.ω₀_pos.le] at h1
  exact (continuousOn_inv_g hq).mul (Real.continuous_exp.comp_continuousOn hprim.neg)

/-- Product identity `q.g ω * survivalKernel q ω = Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)`
for `ω ∈ [0, q.ω₀]` under `q.IsAdmissible`. -/
@[simp, grind =]
theorem g_mul_survivalKernel_eq {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    q.g ω * survivalKernel q ω = Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) := by
  rw [survivalKernel_def, ← mul_assoc, mul_inv_cancel₀ (hq.g_pos hω).ne', one_mul]

/-- Differential equation `(q.g ω * survivalKernel q ω)' = -q.μ₂ ω * survivalKernel q ω` within
`[0, q.ω₀]` at every `ω ∈ [0, q.ω₀]`. -/
theorem hasDerivWithinAt_g_mul_survivalKernel {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun x ↦ q.g x * survivalKernel q x)
      (-q.μ₂ ω * survivalKernel q ω) (Icc 0 q.ω₀) ω := by
  have hint : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 ω :=
    intervalIntegrable_div_μ₂_g hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ q.μ₂ τ / q.g τ) (𝓝[Icc 0 q.ω₀] ω) :=
    (continuousOn_div_μ₂_g hq).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω
  have hprim : HasDerivWithinAt (fun x ↦ -∫ τ in (0 : ℝ)..x, q.μ₂ τ / q.g τ)
      (-(q.μ₂ ω / q.g ω)) (Icc 0 q.ω₀) ω :=
    (integral_hasDerivWithinAt_right hint hmeas ((continuousOn_div_μ₂_g hq) ω hω)).neg
  have hexp : HasDerivWithinAt (fun x ↦ Real.exp (-∫ τ in (0 : ℝ)..x, q.μ₂ τ / q.g τ))
      (-q.μ₂ ω * survivalKernel q ω) (Icc 0 q.ω₀) ω :=
    hprim.exp.congr_deriv (by rw [survivalKernel_def]; ring)
  exact hexp.congr (fun x hx ↦ g_mul_survivalKernel_eq hq hx) (g_mul_survivalKernel_eq hq hω)

/-- Total between-host force of infection
$\Lambda(I, B) = \beta_h \int_0^{\omega_0} P(\omega) I(\omega)\,\mathrm{d}\omega + \beta_e B$. -/
def betweenHostForce (q : BetweenHostParams) (I : ℝ → ℝ) (B : ℝ) : ℝ :=
  q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I ω) + q.βe * B

/-- Defining equality for `Cholera.betweenHostForce`. -/
theorem betweenHostForce_def (q : BetweenHostParams) (I : ℝ → ℝ) (B : ℝ) :
    betweenHostForce q I B = q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I ω) + q.βe * B := rfl

/-- Basic reproduction number
$\mathcal{R}_0 = \frac{r \beta_h}{\mu_1} \int_0^{\omega_0} P(\omega)\pi(\omega)\,\mathrm{d}\omega
+ \frac{r \beta_e}{\mu_1 \sigma} \int_0^{\omega_0} \xi(\omega) P(\omega)\pi(\omega)\,
\mathrm{d}\omega$. -/
def reproductionNumber (q : BetweenHostParams) : ℝ :=
  (q.r * q.βh / q.μ₁) * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) +
    (q.r * q.βe / (q.μ₁ * q.σ)) * (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω)

/-- Defining equality for `Cholera.reproductionNumber`. -/
theorem reproductionNumber_def (q : BetweenHostParams) :
    reproductionNumber q =
      (q.r * q.βh / q.μ₁) * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) +
        (q.r * q.βe / (q.μ₁ * q.σ)) *
          ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := rfl

/-- Susceptible component $S_0^* = r / \mu_1$ of the disease-free equilibrium $\mathcal{E}_0$. -/
def dfeS (q : BetweenHostParams) : ℝ := q.r / q.μ₁

/-- Defining equality for `Cholera.dfeS`. -/
theorem dfeS_def (q : BetweenHostParams) : dfeS q = q.r / q.μ₁ := rfl

/-- Linearized DFE characteristic function $G(\lambda)$ from the between-host eigenvalue problem. -/
def dfeCharFn (q : BetweenHostParams) (lam : ℂ) : ℂ :=
  ((q.r / q.μ₁ : ℝ) : ℂ) *
    ((q.βh : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀,
        ((q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))) +
      (q.βe : ℂ) / (lam + (q.σ : ℂ)) * (∫ ω in (0 : ℝ)..q.ω₀,
        ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))))

/-- Defining equality for `Cholera.dfeCharFn`. -/
theorem dfeCharFn_def (q : BetweenHostParams) (lam : ℂ) :
    dfeCharFn q lam =
      ((q.r / q.μ₁ : ℝ) : ℂ) *
        ((q.βh : ℂ) * (∫ ω in (0 : ℝ)..q.ω₀,
            ((q.P ω * survivalKernel q ω : ℝ) : ℂ) * Complex.exp (-lam * (charAge q ω : ℂ))) +
          (q.βe : ℂ) / (lam + (q.σ : ℂ)) * (∫ ω in (0 : ℝ)..q.ω₀,
            ((q.ξ ω * q.P ω * survivalKernel q ω : ℝ) : ℂ) *
              Complex.exp (-lam * (charAge q ω : ℂ)))) := rfl

/-- At `lam = 0`, the DFE characteristic function equals `reproductionNumber q`. -/
theorem dfeCharFn_zero_eq (q : BetweenHostParams) :
    dfeCharFn q 0 = (reproductionNumber q : ℂ) := by
  rw [dfeCharFn_def, reproductionNumber_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, zero_add,
    intervalIntegral.integral_ofReal]
  push_cast
  ring

/-! ## 4. Characteristic Density and Between-Host Solution Predicates -/

/-- Method-of-characteristics representation of the infected density `I(t, ω)` with initial profile
`φ(ω) = I(0, ω)` and boundary inflow `H(t) = g(0) I(t, 0)`. -/
def charDensity (q : BetweenHostParams) (φ H : ℝ → ℝ) (t ω : ℝ) : ℝ :=
  if t < charAge q ω then
    φ (charAgeInv q (charAge q ω - t)) * (q.g (charAgeInv q (charAge q ω - t)) / q.g ω) *
      Real.exp (-∫ τ in (charAgeInv q (charAge q ω - t))..ω, q.μ₂ τ / q.g τ)
  else
    H (t - charAge q ω) * survivalKernel q ω

/-- Defining equality for `Cholera.charDensity`. -/
theorem charDensity_def (q : BetweenHostParams) (φ H : ℝ → ℝ) (t ω : ℝ) :
    charDensity q φ H t ω =
      if t < charAge q ω then
        φ (charAgeInv q (charAge q ω - t)) * (q.g (charAgeInv q (charAge q ω - t)) / q.g ω) *
          Real.exp (-∫ τ in (charAgeInv q (charAge q ω - t))..ω, q.μ₂ τ / q.g τ)
      else
        H (t - charAge q ω) * survivalKernel q ω := rfl

/-- Evaluation of `Cholera.charDensity` on the initial-data characteristic region
`t < charAge q ω`. -/
theorem charDensity_of_lt {q : BetweenHostParams} {φ H : ℝ → ℝ} {t ω : ℝ}
    (hlt : t < charAge q ω) :
    charDensity q φ H t ω =
      φ (charAgeInv q (charAge q ω - t)) * (q.g (charAgeInv q (charAge q ω - t)) / q.g ω) *
        Real.exp (-∫ τ in (charAgeInv q (charAge q ω - t))..ω, q.μ₂ τ / q.g τ) := by
  rw [charDensity_def]
  split_ifs
  rfl

/-- Evaluation of `Cholera.charDensity` on the boundary-inflow characteristic region
`charAge q ω ≤ t`. -/
theorem charDensity_of_le {q : BetweenHostParams} {φ H : ℝ → ℝ} {t ω : ℝ}
    (hle : charAge q ω ≤ t) :
    charDensity q φ H t ω = H (t - charAge q ω) * survivalKernel q ω := by
  rw [charDensity_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hle)
  · rfl

/-- At `t = 0`, `charDensity q φ H 0 ω = φ ω` for all `ω ∈ [0, q.ω₀]` provided `q.g 0 * φ 0 = H 0`
(at `ω = 0` where `charAge q 0 = 0`, `charDensity` evaluates the inflow branch). -/
theorem charDensity_zero_time {q : BetweenHostParams} (hq : q.IsAdmissible) {φ H : ℝ → ℝ}
    (hcompat : q.g 0 * φ 0 = H 0) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    charDensity q φ H 0 ω = φ ω := by
  rcases eq_or_lt_of_le hω.1 with rfl | hω_pos
  · rw [charDensity_of_le (by simp), charAge_zero, sub_zero, survivalKernel_zero, ← hcompat]
    have hg0 : q.g 0 ≠ 0 := (hq.g_pos hω).ne'
    field_simp [hg0]
  · have hG_pos : 0 < charAge q ω := by
      rw [← charAge_zero q]
      exact strictMonoOn_charAge hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω hω_pos
    rw [charDensity_of_lt hG_pos, sub_zero, charAgeInv_charAge hq hω,
      div_self (hq.g_pos hω).ne', intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      mul_one, mul_one]

/-- Along the inflow boundary `ω = 0`, `q.g 0 * charDensity q φ H t 0 = H t` for all `t ≥ 0`. -/
theorem charDensity_zero_omega {q : BetweenHostParams} (hq : q.IsAdmissible) {φ H : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    q.g 0 * charDensity q φ H t 0 = H t := by
  have hG0 : charAge q 0 ≤ t := by simpa only [charAge_zero] using ht
  rw [charDensity_of_le hG0, charAge_zero, sub_zero, survivalKernel_zero, ← mul_assoc,
    mul_comm (q.g 0) (H t), mul_assoc, mul_inv_cancel₀ (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩).ne',
    mul_one]

/-- Nonnegativity of `charDensity q φ H t ω` for `t ≥ 0` and `ω ∈ [0, q.ω₀]` when `φ ≥ 0` on
`[0, q.ω₀]` and `H ≥ 0` on `[0, ∞)`. -/
theorem charDensity_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible) {φ H : ℝ → ℝ}
    (hφ : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ φ ω) (hH : ∀ t ∈ Ici 0, 0 ≤ H t)
    {t ω : ℝ} (ht : 0 ≤ t) (hω : ω ∈ Icc 0 q.ω₀) :
    0 ≤ charDensity q φ H t ω := by
  by_cases hlt : t < charAge q ω
  · rw [charDensity_of_lt hlt]
    have hτ : charAge q ω - t ∈ Icc 0 (maxTransitAge q) :=
      ⟨sub_nonneg.mpr hlt.le, sub_le_self _ ht |>.trans (mapsTo_charAge hq hω).2⟩
    have hinv_mem : charAgeInv q (charAge q ω - t) ∈ Icc 0 q.ω₀ := charAgeInv_mem_Icc hq hτ
    exact mul_nonneg
      (mul_nonneg (hφ _ hinv_mem) (div_nonneg (hq.g_pos hinv_mem).le (hq.g_pos hω).le))
      (Real.exp_pos _).le
  · rw [charDensity_of_le (le_of_not_gt hlt)]
    exact mul_nonneg (hH _ (sub_nonneg.mpr (le_of_not_gt hlt))) (survivalKernel_pos hq hω).le

/-- Joint continuity of `(t, ω) ↦ charDensity q φ H t ω` on `[0, ∞) × [0, q.ω₀]` whenever `φ` is
continuous on `[0, q.ω₀]`, `H` is continuous on `[0, ∞)`, and the boundary-compatibility condition
`q.g 0 * φ 0 = H 0` holds. -/
theorem continuousOn_charDensity_of_compatible {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 q.ω₀)) (hH : ContinuousOn H (Ici 0))
    (hcompat : q.g 0 * φ 0 = H 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charDensity q φ H p.1 p.2) (Ici 0 ×ˢ Icc 0 q.ω₀) := by
  let D : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc 0 q.ω₀
  let L : ℝ × ℝ → ℝ := fun p ↦ charAgeInv q (charAge q p.2 - p.1)
  let F₁ : ℝ × ℝ → ℝ := fun p ↦
    φ (L p) * (q.g (L p) / q.g p.2) * Real.exp (-∫ τ in (L p)..p.2, q.μ₂ τ / q.g τ)
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ H (p.1 - charAge q p.2) * survivalKernel q p.2
  let D₁ : Set (ℝ × ℝ) := {p ∈ D | p.1 ≤ charAge q p.2}
  let D₂ : Set (ℝ × ℝ) := {p ∈ D | charAge q p.2 ≤ p.1}
  have hchar_snd : ContinuousOn (fun p : ℝ × ℝ ↦ charAge q p.2) D :=
    (continuousOn_charAge hq).comp continuousOn_snd fun _ hp ↦ hp.2
  have hL_maps : MapsTo L D₁ (Icc 0 q.ω₀) := fun p hp ↦ by
    have hpD : p ∈ D := hp.1
    have hτ : charAge q p.2 - p.1 ∈ Icc 0 (maxTransitAge q) :=
      ⟨sub_nonneg.mpr hp.2, (sub_le_self _ hpD.1).trans (mapsTo_charAge hq hpD.2).2⟩
    exact charAgeInv_mem_Icc hq hτ
  have hL_cont : ContinuousOn L D₁ := by
    have hD₁_sub : D₁ ⊆ D := fun _ hp ↦ hp.1
    refine (continuousOn_charAgeInv hq).comp
      ((hchar_snd.mono hD₁_sub).sub continuousOn_fst) fun p hp ↦ ?_
    have hpD : p ∈ D := hp.1
    exact ⟨sub_nonneg.mpr hp.2, (sub_le_self _ hpD.1).trans (mapsTo_charAge hq hpD.2).2⟩
  have hprim_μ₂ : ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..x, q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) := by
    have hI : IntegrableOn (fun τ ↦ q.μ₂ τ / q.g τ) (uIcc 0 q.ω₀) := by
      rw [uIcc_of_le hq.ω₀_pos.le]
      exact (continuousOn_div_μ₂_g hq).integrableOn_Icc
    have h1 := continuousOn_primitive_interval hI
    rwa [uIcc_of_le hq.ω₀_pos.le] at h1
  have hF₁_cont : ContinuousOn F₁ D₁ := by
    have hφL : ContinuousOn (fun p ↦ φ (L p)) D₁ := hφ.comp hL_cont hL_maps
    have hgL : ContinuousOn (fun p ↦ q.g (L p)) D₁ := hq.g_cont.comp hL_cont hL_maps
    have hgsnd : ContinuousOn (fun p : ℝ × ℝ ↦ q.g p.2) D₁ :=
      hq.g_cont.comp continuousOn_snd fun _ hp ↦ hp.1.2
    have hdiv : ContinuousOn (fun p ↦ q.g (L p) / q.g p.2) D₁ :=
      hgL.div hgsnd fun p hp ↦ (hq.g_pos hp.1.2).ne'
    have hI_eq : EqOn (fun p ↦ ∫ τ in (L p)..p.2, q.μ₂ τ / q.g τ)
        (fun p ↦ (∫ τ in (0 : ℝ)..p.2, q.μ₂ τ / q.g τ) -
          ∫ τ in (0 : ℝ)..(L p), q.μ₂ τ / q.g τ) D₁ := fun p hp ↦ by
      have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
      exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
        (intervalIntegrable_div_μ₂_g hq h0 (hL_maps hp))
        (intervalIntegrable_div_μ₂_g hq (hL_maps hp) hp.1.2))
    have hsnd_maps : MapsTo Prod.snd D₁ (Icc 0 q.ω₀) := fun _ hp ↦ hp.1.2
    have hI_cont : ContinuousOn (fun p ↦ ∫ τ in (L p)..p.2, q.μ₂ τ / q.g τ) D₁ :=
      ((hprim_μ₂.comp continuousOn_snd hsnd_maps).sub
        (hprim_μ₂.comp hL_cont hL_maps)).congr hI_eq
    exact (hφL.mul hdiv).mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hF₂_cont : ContinuousOn F₂ D₂ := by
    have hD₂_sub : D₂ ⊆ D := fun _ hp ↦ hp.1
    have hH_comp : ContinuousOn (fun p : ℝ × ℝ ↦ H (p.1 - charAge q p.2)) D₂ :=
      hH.comp (continuousOn_fst.sub (hchar_snd.mono hD₂_sub)) fun _ hp ↦
        sub_nonneg.mpr hp.2
    have hπ_comp : ContinuousOn (fun p : ℝ × ℝ ↦ survivalKernel q p.2) D₂ :=
      (continuousOn_survivalKernel hq).comp continuousOn_snd fun _ hp ↦ hp.1.2
    exact hH_comp.mul hπ_comp
  have hagree : EqOn F₁ F₂ (D₁ ∩ D₂) := fun p hp ↦ by
    have heq : p.1 = charAge q p.2 := le_antisymm hp.1.2 hp.2.2
    have hLp : L p = 0 := by dsimp only [L]; rw [heq, sub_self, charAgeInv_zero hq]
    dsimp only [F₁, F₂]
    rw [hLp, heq, sub_self, ← hcompat, survivalKernel_def]
    have hg0 : q.g 0 ≠ 0 := (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩).ne'
    have hg2 : q.g p.2 ≠ 0 := (hq.g_pos hp.1.1.2).ne'
    field_simp [hg0, hg2]
  have hD_union : D = D₁ ∪ D₂ := by
    ext p
    exact ⟨fun hp ↦ (le_total p.1 (charAge q p.2)).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
      by rintro (hp | hp) <;> exact hp.1⟩
  have h_eq₁ : EqOn (fun p : ℝ × ℝ ↦ charDensity q φ H p.1 p.2) F₁ D₁ := fun p hp ↦
    (lt_or_eq_of_le hp.2).elim charDensity_of_lt fun heq ↦
      (charDensity_of_le heq.symm.le).trans (hagree ⟨hp, hp.1, heq.symm.le⟩).symm
  have h_eq₂ : EqOn (fun p : ℝ × ℝ ↦ charDensity q φ H p.1 p.2) F₂ D₂ := fun _ hp ↦
    charDensity_of_le hp.2
  have h_on₁ : ContinuousOn (fun p : ℝ × ℝ ↦ charDensity q φ H p.1 p.2) D₁ :=
    hF₁_cont.congr h_eq₁
  have h_on₂ : ContinuousOn (fun p : ℝ × ℝ ↦ charDensity q φ H p.1 p.2) D₂ :=
    hF₂_cont.congr h_eq₂
  intro p hp
  rcases lt_trichotomy p.1 (charAge q p.2) with hlt | heq | hgt
  · have ht : Tendsto (fun x : ℝ × ℝ ↦ x.1 - charAge q x.2) (𝓝[D] p) (𝓝 (p.1 - charAge q p.2)) :=
      (continuousOn_fst p hp).sub (hchar_snd p hp)
    refine (h_on₁ p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [eventually_mem_nhdsWithin, ht.eventually (Iio_mem_nhds (sub_neg.mpr hlt))]
      with x hxD hxlt using ⟨hxD, (sub_neg.mp hxlt).le⟩
  · simpa only [← hD_union] using (h_on₁ p ⟨hp, heq.le⟩).union (h_on₂ p ⟨hp, heq.symm.le⟩)
  · have ht : Tendsto (fun x : ℝ × ℝ ↦ charAge q x.2 - x.1) (𝓝[D] p) (𝓝 (charAge q p.2 - p.1)) :=
      (hchar_snd p hp).sub (continuousOn_fst p hp)
    refine (h_on₂ p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [eventually_mem_nhdsWithin, ht.eventually (Iio_mem_nhds (sub_neg.mpr hgt))]
      with x hxD hxlt using ⟨hxD, (sub_neg.mp hxlt).le⟩

/-- Mild solution predicate for the size-structured between-host cholera system on
`[0, ∞) × [0, q.ω₀]`: `S, V, B` are continuous on `[0, ∞)` satisfying the coupled Volterra-ODE
integral equations with initial values `S₀, V₀, B₀`, and `I` is jointly continuous on
`[0, ∞) × [0, q.ω₀]` matching `charDensity q φ (fun t ↦ S t * betweenHostForce q (I t) (B t))`
with initial profile `I 0 ω = φ ω`. -/
def IsBetweenHostMildSol (q : BetweenHostParams) (S₀ : ℝ) (φ : ℝ → ℝ) (V₀ B₀ : ℝ)
    (S : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (V B : ℝ → ℝ) : Prop :=
  ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
    ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
    S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
    (∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
      I t ω = charDensity q φ (fun s ↦ S s * betweenHostForce q (I s) (B s)) t ω) ∧
    (∀ t ∈ Ici 0, S t = S₀ + ∫ s in (0 : ℝ)..t,
      (q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s)) ∧
    (∀ t ∈ Ici 0, V t = V₀ + ∫ s in (0 : ℝ)..t,
      (q.g q.ω₀ * I s q.ω₀ - (q.ρ + q.μ₃) * V s)) ∧
    (∀ t ∈ Ici 0, B t = B₀ + ∫ s in (0 : ℝ)..t,
      ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) - q.σ * B s))

/-- Defining equality for `Cholera.IsBetweenHostMildSol`. -/
theorem isBetweenHostMildSol_def (q : BetweenHostParams) (S₀ : ℝ) (φ : ℝ → ℝ) (V₀ B₀ : ℝ)
    (S : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (V B : ℝ → ℝ) :
    IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B =
      (ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
        ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
        S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
        (∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
          I t ω = charDensity q φ (fun s ↦ S s * betweenHostForce q (I s) (B s)) t ω) ∧
        (∀ t ∈ Ici 0, S t = S₀ + ∫ s in (0 : ℝ)..t,
          (q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s)) ∧
        (∀ t ∈ Ici 0, V t = V₀ + ∫ s in (0 : ℝ)..t,
          (q.g q.ω₀ * I s q.ω₀ - (q.ρ + q.μ₃) * V s)) ∧
        (∀ t ∈ Ici 0, B t = B₀ + ∫ s in (0 : ℝ)..t,
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) - q.σ * B s))) := rfl

@[grind =]
theorem isBetweenHostMildSol_iff {q : BetweenHostParams} {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
    {S : ℝ → ℝ} {I : ℝ → ℝ → ℝ} {V B : ℝ → ℝ} :
    IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B ↔
      ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
        ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
        S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
        (∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
          I t ω = charDensity q φ (fun s ↦ S s * betweenHostForce q (I s) (B s)) t ω) ∧
        (∀ t ∈ Ici 0, S t = S₀ + ∫ s in (0 : ℝ)..t,
          (q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s)) ∧
        (∀ t ∈ Ici 0, V t = V₀ + ∫ s in (0 : ℝ)..t,
          (q.g q.ω₀ * I s q.ω₀ - (q.ρ + q.μ₃) * V s)) ∧
        (∀ t ∈ Ici 0, B t = B₀ + ∫ s in (0 : ℝ)..t,
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) - q.σ * B s)) := Iff.rfl

/-- Classical solution predicate for the size-structured between-host cholera system on
`[0, ∞) × [0, q.ω₀]`: `S, V, B` are continuous on `[0, ∞)` satisfying the differential equations
within `[0, ∞)`, `I` is jointly continuous on `[0, ∞) × [0, q.ω₀]` with time derivative `It` and
spatial flux derivative `gIω` satisfying `It t ω + gIω t ω = -q.μ₂ ω * I t ω`, and initial/boundary
conditions hold everywhere. -/
def IsBetweenHostClassicalSol (q : BetweenHostParams) (S₀ : ℝ) (φ : ℝ → ℝ) (V₀ B₀ : ℝ)
    (S : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (V B : ℝ → ℝ) : Prop :=
  ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
    ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
    S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
    (∀ t ∈ Ici 0, q.g 0 * I t 0 = S t * betweenHostForce q (I t) (B t)) ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt S
      (q.r - q.μ₁ * S t - S t * betweenHostForce q (I t) (B t) + q.ρ * V t) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt V
      (q.g q.ω₀ * I t q.ω₀ - (q.ρ + q.μ₃) * V t) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt B
      ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I t ω) - q.σ * B t) (Ici 0) t) ∧
    ∃ It gIω : ℝ → ℝ → ℝ, ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
      HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω ∧
      It t ω + gIω t ω = -q.μ₂ ω * I t ω

/-- Defining equality for `Cholera.IsBetweenHostClassicalSol`. -/
theorem isBetweenHostClassicalSol_def (q : BetweenHostParams) (S₀ : ℝ) (φ : ℝ → ℝ) (V₀ B₀ : ℝ)
    (S : ℝ → ℝ) (I : ℝ → ℝ → ℝ) (V B : ℝ → ℝ) :
    IsBetweenHostClassicalSol q S₀ φ V₀ B₀ S I V B =
      (ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
        ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
        S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
        (∀ t ∈ Ici 0, q.g 0 * I t 0 = S t * betweenHostForce q (I t) (B t)) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt S
          (q.r - q.μ₁ * S t - S t * betweenHostForce q (I t) (B t) + q.ρ * V t) (Ici 0) t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt V
          (q.g q.ω₀ * I t q.ω₀ - (q.ρ + q.μ₃) * V t) (Ici 0) t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt B
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I t ω) - q.σ * B t) (Ici 0) t) ∧
        ∃ It gIω : ℝ → ℝ → ℝ, ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t ∧
          HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω ∧
          It t ω + gIω t ω = -q.μ₂ ω * I t ω) := rfl

@[grind =]
theorem isBetweenHostClassicalSol_iff {q : BetweenHostParams} {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
    {S : ℝ → ℝ} {I : ℝ → ℝ → ℝ} {V B : ℝ → ℝ} :
    IsBetweenHostClassicalSol q S₀ φ V₀ B₀ S I V B ↔
      ContinuousOn S (Ici 0) ∧ ContinuousOn V (Ici 0) ∧ ContinuousOn B (Ici 0) ∧
        ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
        S 0 = S₀ ∧ V 0 = V₀ ∧ B 0 = B₀ ∧ (∀ ω ∈ Icc 0 q.ω₀, I 0 ω = φ ω) ∧
        (∀ t ∈ Ici 0, q.g 0 * I t 0 = S t * betweenHostForce q (I t) (B t)) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt S
          (q.r - q.μ₁ * S t - S t * betweenHostForce q (I t) (B t) + q.ρ * V t) (Ici 0) t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt V
          (q.g q.ω₀ * I t q.ω₀ - (q.ρ + q.μ₃) * V t) (Ici 0) t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt B
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I t ω) - q.σ * B t) (Ici 0) t) ∧
        ∃ It gIω : ℝ → ℝ → ℝ, ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t ∧
          HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω ∧
          It t ω + gIω t ω = -q.μ₂ ω * I t ω := Iff.rfl

/-! ## 5. Concrete Subcritical and Supercritical Cholera Parameter Benchmarks -/

/-- Concrete admissible no-waning cholera parameter realization in the subcritical regime
`reproductionNumber choleraSubcritParams < 1` with strictly positive rates and constant positive
coefficients `P ≡ 1`, `g ≡ 1`, `μ₂ ≡ 1`, `ξ ≡ 1`. -/
def choleraSubcritParams : BetweenHostParams :=
  ⟨1, 1, 2, 1, 0, 1 / 4, 1 / 4, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩

/-- Defining equality for `Cholera.choleraSubcritParams`. -/
theorem choleraSubcritParams_def :
    choleraSubcritParams =
      ⟨1, 1, 2, 1, 0, 1 / 4, 1 / 4, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- `Cholera.choleraSubcritParams` is admissible. -/
theorem choleraSubcritParams_isAdmissible : choleraSubcritParams.IsAdmissible := by
  rw [BetweenHostParams.isAdmissible_iff]
  dsimp [choleraSubcritParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ zero_le_one⟩

/-- `Cholera.choleraSubcritParams` satisfies permanent immunity (`ρ = 0`). -/
theorem choleraSubcritParams_isNoWaning : choleraSubcritParams.IsNoWaning := rfl

/-- The subcritical benchmark satisfies `reproductionNumber choleraSubcritParams < 1`. -/
theorem reproductionNumber_choleraSubcritParams_lt_one :
    reproductionNumber choleraSubcritParams < 1 := by
  have hpi : ∀ ω ∈ Icc (0 : ℝ) 1, survivalKernel choleraSubcritParams ω ≤ 1 := fun ω hω ↦ by
    rw [survivalKernel_def]
    simp only [choleraSubcritParams, div_one, inv_one, one_mul, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω.1)
  have hint : IntervalIntegrable (survivalKernel choleraSubcritParams) volume 0 1 := by
    have hc : ContinuousOn (survivalKernel choleraSubcritParams) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact continuousOn_survivalKernel choleraSubcritParams_isAdmissible
    exact hc.intervalIntegrable
  have hint1 : ∫ ω in (0 : ℝ)..1, survivalKernel choleraSubcritParams ω ≤ 1 := by
    calc ∫ ω in (0 : ℝ)..1, survivalKernel choleraSubcritParams ω
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          integral_mono_on (zero_le_one' ℝ) hint intervalIntegrable_const hpi
      _ = 1 := by norm_num
  have hR : reproductionNumber choleraSubcritParams =
      (1 / 4 : ℝ) * ∫ ω in (0 : ℝ)..1, survivalKernel choleraSubcritParams ω := by
    rw [reproductionNumber_def]
    change (1 * (1 / 4) / 2 : ℝ) * (∫ ω in (0 : ℝ)..1, 1 * survivalKernel choleraSubcritParams ω) +
      (1 * (1 / 4) / (2 * 1) : ℝ) *
        (∫ ω in (0 : ℝ)..1, 1 * 1 * survivalKernel choleraSubcritParams ω) = _
    simp only [one_mul]
    ring
  rw [hR]
  linarith

/-- Concrete admissible no-waning cholera parameter realization in the supercritical regime
`1 < reproductionNumber choleraSupercritParams` with strictly positive rates and constant positive
coefficients `P ≡ 1`, `g ≡ 1`, `μ₂ ≡ 1`, `ξ ≡ 1`. -/
def choleraSupercritParams : BetweenHostParams :=
  ⟨1, 8, 1, 1, 0, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩

/-- Defining equality for `Cholera.choleraSupercritParams`. -/
theorem choleraSupercritParams_def :
    choleraSupercritParams =
      ⟨1, 8, 1, 1, 0, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- `Cholera.choleraSupercritParams` is admissible. -/
theorem choleraSupercritParams_isAdmissible : choleraSupercritParams.IsAdmissible := by
  rw [BetweenHostParams.isAdmissible_iff]
  dsimp [choleraSupercritParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, continuousOn_const, continuousOn_const, continuousOn_const,
    continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ zero_le_one⟩

/-- `Cholera.choleraSupercritParams` satisfies permanent immunity (`ρ = 0`). -/
theorem choleraSupercritParams_isNoWaning : choleraSupercritParams.IsNoWaning := rfl

/-- The supercritical benchmark satisfies `1 < reproductionNumber choleraSupercritParams`. -/
theorem one_lt_reproductionNumber_choleraSupercritParams :
    1 < reproductionNumber choleraSupercritParams := by
  have hpi : ∀ ω ∈ Icc (0 : ℝ) 1, Real.exp (-1) ≤ survivalKernel choleraSupercritParams ω :=
    fun ω hω ↦ by
      rw [survivalKernel_def]
      simp only [choleraSupercritParams, div_one, inv_one, one_mul, intervalIntegral.integral_const,
        smul_eq_mul, mul_one, sub_zero]
      exact Real.exp_le_exp.mpr (neg_le_neg hω.2)
  have hint : IntervalIntegrable (survivalKernel choleraSupercritParams) volume 0 1 := by
    have hc : ContinuousOn (survivalKernel choleraSupercritParams) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact continuousOn_survivalKernel choleraSupercritParams_isAdmissible
    exact hc.intervalIntegrable
  have hint1 : Real.exp (-1) ≤ ∫ ω in (0 : ℝ)..1, survivalKernel choleraSupercritParams ω :=
    (by norm_num : Real.exp (-1) = ∫ _ in (0 : ℝ)..1, Real.exp (-1)).trans_le
      (integral_mono_on (zero_le_one' ℝ) intervalIntegrable_const hint hpi)
  have hexp : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        Real.add_one_le_exp (-1 / 2 : ℝ)
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_le_mul h2 h2 (by norm_num) (by positivity)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hR : reproductionNumber choleraSupercritParams =
      16 * ∫ ω in (0 : ℝ)..1, survivalKernel choleraSupercritParams ω := by
    rw [reproductionNumber_def]
    change (8 * 1 / 1 : ℝ) * (∫ ω in (0 : ℝ)..1, 1 * survivalKernel choleraSupercritParams ω) +
      (8 * 1 / (1 * 1) : ℝ) *
        (∫ ω in (0 : ℝ)..1, 1 * 1 * survivalKernel choleraSupercritParams ω) = _
    simp only [one_mul]; ring
  rw [hR]; linarith

end

end Papers.arxiv_2105_12675.Cholera

end
