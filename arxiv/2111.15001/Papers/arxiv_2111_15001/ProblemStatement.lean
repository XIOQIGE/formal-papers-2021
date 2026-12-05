module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, Yu. Petrova, N.
   Rastegaev, "Impact of dissipation ratio on vanishing viscosity solutions of the Riemann
   problem for chemical flooding model", arXiv:2111.15001, https://arxiv.org/abs/2111.15001,
   DOI: https://doi.org/10.1142/S0219891623500121. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Problem Statement, Riemann Structure, and Traveling-Wave Reduction

Formalizes Section 2 and Section 3 of `arXiv:2111.15001v1`: standing assumptions `(F1)`--`(F4)`,
`(A1)`--`(A3)`, and capillary pressure positivity; Rankine--Hugoniot conditions, $c$-shocks,
upper-concave-envelope $s$-waves, and speed compatibility; and traveling-wave
vanishing-viscosity admissibility with the
PDE-to-ODE reduction for both non-equilibrium adsorption and diffusion systems.

## Main declarations

* `Papers.arxiv_2111_15001.partialS`, `partialSS`, `partialC`: partial derivatives on `[0, 1]^2`.
* `Papers.arxiv_2111_15001.FractionalFlowAssumptions`, `AdsorptionAssumptions`,
  `CapillaryAssumptions`: standing model hypotheses.
* `Papers.arxiv_2111_15001.IsRankineHugoniot`, `IsShockWave`, `IsCShock`,
  `adsorptionChordSlope`, `adsorptionIntercept`, `rankineHugoniot_iff_of_c_ne`.
* `Papers.arxiv_2111_15001.upperConcaveEnvelope`, `sWaveRightStateSpeed`, `sWaveLeftStateSpeed`,
  `IsSWave`, `IsRiemannTripleCompatible`, `riemannTripleCompatible_of_majorant`,
  `remark1_velocity_admissibility`.
* `Papers.arxiv_2111_15001.IsDissipativePDESolNonEq`, `IsDissipativePDESolDiff`,
  `IsTravelingWaveNonEq`, `IsTravelingWaveDiff`, `IsAdmissibleCShockNonEq`,
  `IsAdmissibleCShockDiff`, `travelingWave_pde_to_ode_nonEq`, `travelingWave_pde_to_ode_diff`,
  `tendsto_vanishingViscosity_of_travelingWave`.

## Source correspondence

* `02-Problem-statement.tex`: `(F1)`--`(F4)`, `(A1)`--`(A3)`, Definitions 1--4,
  `\label{prop:solution-RP}`.
* `03-Formulation-result.tex`: Definition 5, `\label{rm:velocity-admiss}`.
* `04-Dyn-system.tex` §3.1: PDE-to-ODE integration.

## Formalization Notes

None in these sections.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2111_15001

/-! ### 1. Standing Hypotheses `(F1)`--`(F4)`, `(A1)`--`(A3)`, and `A(s, c)` -/

section StandingAssumptions

/-- First partial derivative `f_s(s, c)` within `[0, 1]`. -/
def partialS (f : ℝ × ℝ → ℝ) (s c : ℝ) : ℝ :=
  derivWithin (fun x ↦ f (x, c)) (Icc 0 1) s

theorem partialS_def (f : ℝ × ℝ → ℝ) (s : ℝ) :
    partialS f s = fun c ↦ derivWithin (fun x ↦ f (x, c)) (Icc 0 1) s := rfl

@[simp]
theorem partialS_apply (f : ℝ × ℝ → ℝ) (s c : ℝ) :
    partialS f s c = derivWithin (fun x ↦ f (x, c)) (Icc 0 1) s := rfl

/-- Second partial derivative `f_{ss}(s, c)` within `[0, 1]`. -/
def partialSS (f : ℝ × ℝ → ℝ) (s c : ℝ) : ℝ :=
  derivWithin (fun x ↦ partialS f x c) (Icc 0 1) s

theorem partialSS_def (f : ℝ × ℝ → ℝ) (s : ℝ) :
    partialSS f s = fun c ↦ derivWithin (fun x ↦ partialS f x c) (Icc 0 1) s := rfl

@[simp]
theorem partialSS_apply (f : ℝ × ℝ → ℝ) (s c : ℝ) :
    partialSS f s c = derivWithin (fun x ↦ partialS f x c) (Icc 0 1) s := rfl

/-- First partial derivative `f_c(s, c)` within `[0, 1]`. -/
def partialC (f : ℝ × ℝ → ℝ) (s c : ℝ) : ℝ :=
  derivWithin (fun y ↦ f (s, y)) (Icc 0 1) c

theorem partialC_def (f : ℝ × ℝ → ℝ) (s : ℝ) :
    partialC f s = fun c ↦ derivWithin (fun y ↦ f (s, y)) (Icc 0 1) c := rfl

@[simp]
theorem partialC_apply (f : ℝ × ℝ → ℝ) (s c : ℝ) :
    partialC f s c = derivWithin (fun y ↦ f (s, y)) (Icc 0 1) c := rfl

/-- Standing assumptions `(F1)`--`(F4)` on the Buckley--Leverett fractional flow `f(s, c)`. -/
def FractionalFlowAssumptions (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, f (0, c) = 0 ∧ f (1, c) = 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, 0 < partialS f s c) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, partialS f 0 c = 0 ∧ partialS f 1 c = 0) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, ∃! sI ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Ioo 0 sI, 0 < partialSS f s c) ∧ (∀ s ∈ Ioo sI 1, partialSS f s c < 0)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∃ cStar ∈ Ioo (0 : ℝ) 1,
      (∀ c ∈ Ioo 0 cStar, partialC f s c < 0) ∧ (∀ c ∈ Ioo cStar 1, 0 < partialC f s c))

theorem fractionalFlowAssumptions_def (f : ℝ × ℝ → ℝ) :
    FractionalFlowAssumptions f =
      (ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, f (0, c) = 0 ∧ f (1, c) = 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, 0 < partialS f s c) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, partialS f 0 c = 0 ∧ partialS f 1 c = 0) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, ∃! sI ∈ Ioo (0 : ℝ) 1,
          (∀ s ∈ Ioo 0 sI, 0 < partialSS f s c) ∧ (∀ s ∈ Ioo sI 1, partialSS f s c < 0)) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∃ cStar ∈ Ioo (0 : ℝ) 1,
          (∀ c ∈ Ioo 0 cStar, partialC f s c < 0) ∧ (∀ c ∈ Ioo cStar 1, 0 < partialC f s c))) :=
  rfl

theorem fractionalFlowAssumptions_iff {f : ℝ × ℝ → ℝ} :
    FractionalFlowAssumptions f ↔
      ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, f (0, c) = 0 ∧ f (1, c) = 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, 0 < partialS f s c) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, partialS f 0 c = 0 ∧ partialS f 1 c = 0) ∧
        (∀ c ∈ Icc (0 : ℝ) 1, ∃! sI ∈ Ioo (0 : ℝ) 1,
          (∀ s ∈ Ioo 0 sI, 0 < partialSS f s c) ∧ (∀ s ∈ Ioo sI 1, partialSS f s c < 0)) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, ∃ cStar ∈ Ioo (0 : ℝ) 1,
          (∀ c ∈ Ioo 0 cStar, partialC f s c < 0) ∧
          (∀ c ∈ Ioo cStar 1, 0 < partialC f s c)) :=
  Iff.rfl

/-- Standing assumptions `(A1)`--`(A3)` on the adsorption isotherm `a(c)`. -/
def AdsorptionAssumptions (a : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 a (Icc (0 : ℝ) 1) ∧ a 0 = 0 ∧
    (∀ c ∈ Ioo (0 : ℝ) 1, 0 < deriv a c) ∧
    (∀ c ∈ Ioo (0 : ℝ) 1, deriv (deriv a) c < 0)

theorem adsorptionAssumptions_def (a : ℝ → ℝ) :
    AdsorptionAssumptions a =
      (ContDiffOn ℝ 2 a (Icc (0 : ℝ) 1) ∧ a 0 = 0 ∧
        (∀ c ∈ Ioo (0 : ℝ) 1, 0 < deriv a c) ∧
        (∀ c ∈ Ioo (0 : ℝ) 1, deriv (deriv a) c < 0)) := rfl

theorem adsorptionAssumptions_iff {a : ℝ → ℝ} :
    AdsorptionAssumptions a ↔
      ContDiffOn ℝ 2 a (Icc (0 : ℝ) 1) ∧ a 0 = 0 ∧
        (∀ c ∈ Ioo (0 : ℝ) 1, 0 < deriv a c) ∧
        (∀ c ∈ Ioo (0 : ℝ) 1, deriv (deriv a) c < 0) := Iff.rfl

/-- Capillary pressure function `A(s, c)`: `C¹`, positive, and bounded on `[0, 1]^2`. -/
def CapillaryAssumptions (A : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < A p

theorem capillaryAssumptions_def (A : ℝ × ℝ → ℝ) :
    CapillaryAssumptions A =
      (ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < A p) := rfl

theorem capillaryAssumptions_iff {A : ℝ × ℝ → ℝ} :
    CapillaryAssumptions A ↔
      ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < A p := Iff.rfl

/-- Compactness of `[0, 1]^2` yields positive lower and upper bounds `0 < m ≤ A(s, c) ≤ M`. -/
theorem exists_bounds_of_capillaryAssumptions {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) :
    ∃ m M : ℝ, 0 < m ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m ≤ A p ∧ A p ≤ M := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨pmin, hpmin, hmin⟩ := hcomp.exists_isMinOn hne hA.1.continuousOn
  obtain ⟨pmax, _, hmax⟩ := hcomp.exists_isMaxOn hne hA.1.continuousOn
  exact ⟨A pmin, A pmax, hA.2 pmin hpmin, fun p hp ↦ ⟨hmin hp, hmax hp⟩⟩

end StandingAssumptions

/-! ### 2. Rankine--Hugoniot Conditions, Shocks, and Adsorption Parameters -/

section RankineHugoniot

/-- Adsorption chord slope `d₁ = (a(c⁻) - a(c⁺)) / (c⁻ - c⁺)`. -/
def adsorptionChordSlope (a : ℝ → ℝ) (cMinus cPlus : ℝ) : ℝ :=
  (a cMinus - a cPlus) / (cMinus - cPlus)

theorem adsorptionChordSlope_def (a : ℝ → ℝ) (cMinus : ℝ) :
    adsorptionChordSlope a cMinus = fun cPlus ↦ (a cMinus - a cPlus) / (cMinus - cPlus) := rfl

@[simp]
theorem adsorptionChordSlope_apply (a : ℝ → ℝ) (cMinus cPlus : ℝ) :
    adsorptionChordSlope a cMinus cPlus = (a cMinus - a cPlus) / (cMinus - cPlus) := rfl

/-- Adsorption intercept `d₂ = (c⁺ a(c⁻) - c⁻ a(c⁺)) / (c⁻ - c⁺)`. -/
def adsorptionIntercept (a : ℝ → ℝ) (cMinus cPlus : ℝ) : ℝ :=
  (cPlus * a cMinus - cMinus * a cPlus) / (cMinus - cPlus)

theorem adsorptionIntercept_def (a : ℝ → ℝ) (cMinus : ℝ) :
    adsorptionIntercept a cMinus =
      fun cPlus ↦ (cPlus * a cMinus - cMinus * a cPlus) / (cMinus - cPlus) := rfl

@[simp]
theorem adsorptionIntercept_apply (a : ℝ → ℝ) (cMinus cPlus : ℝ) :
    adsorptionIntercept a cMinus cPlus =
      (cPlus * a cMinus - cMinus * a cPlus) / (cMinus - cPlus) := rfl

/-- For the canonical Riemann data `(c⁻, c⁺) = (1, 0)` with `a(0) = 0`, `d₁ = a(1)` and `d₂ = 0`. -/
theorem adsorptionChordSlope_one_zero {a : ℝ → ℝ} (ha0 : a 0 = 0) :
    adsorptionChordSlope a 1 0 = a 1 := by
  simp [adsorptionChordSlope_apply, ha0]

theorem adsorptionIntercept_one_zero {a : ℝ → ℝ} (ha0 : a 0 = 0) :
    adsorptionIntercept a 1 0 = 0 := by
  simp [adsorptionIntercept_apply, ha0]

/-- Rankine--Hugoniot conditions `\eqref{eq:RH-1}` between `u⁻ = (s⁻, c⁻)` and `u⁺ = (s⁺, c⁺)`
with shock speed `v`. -/
def IsRankineHugoniot (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) : Prop :=
  v * (uMinus.1 - uPlus.1) = f uMinus - f uPlus ∧
    v * (uMinus.2 * uMinus.1 + a uMinus.2 - (uPlus.2 * uPlus.1 + a uPlus.2)) =
      uMinus.2 * f uMinus - uPlus.2 * f uPlus

theorem isRankineHugoniot_def (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) :
    IsRankineHugoniot f a uMinus uPlus v =
      (v * (uMinus.1 - uPlus.1) = f uMinus - f uPlus ∧
        v * (uMinus.2 * uMinus.1 + a uMinus.2 - (uPlus.2 * uPlus.1 + a uPlus.2)) =
          uMinus.2 * f uMinus - uPlus.2 * f uPlus) := rfl

theorem isRankineHugoniot_iff {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {uMinus uPlus : ℝ × ℝ} {v : ℝ} :
    IsRankineHugoniot f a uMinus uPlus v ↔
      v * (uMinus.1 - uPlus.1) = f uMinus - f uPlus ∧
        v * (uMinus.2 * uMinus.1 + a uMinus.2 - (uPlus.2 * uPlus.1 + a uPlus.2)) =
          uMinus.2 * f uMinus - uPlus.2 * f uPlus := Iff.rfl

/-- Algebraic equivalence between the Rankine--Hugoniot system `\eqref{eq:RH-1}` (when `c⁻ ≠ c⁺`)
and the simultaneous equilibrium equations `f(s±, c±) = v(s± + d₁)`. -/
theorem rankineHugoniot_iff_of_c_ne (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ)
    {uMinus uPlus : ℝ × ℝ} (hc : uMinus.2 ≠ uPlus.2) (v : ℝ) :
    IsRankineHugoniot f a uMinus uPlus v ↔
      f uMinus = v * (uMinus.1 + adsorptionChordSlope a uMinus.2 uPlus.2) ∧
        f uPlus = v * (uPlus.1 + adsorptionChordSlope a uMinus.2 uPlus.2) := by
  have hne : uMinus.2 - uPlus.2 ≠ 0 := sub_ne_zero.mpr hc
  rw [isRankineHugoniot_iff, adsorptionChordSlope_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : f uPlus = v * (uPlus.1 + (a uMinus.2 - a uPlus.2) / (uMinus.2 - uPlus.2)) := by
      have hcomb : (uPlus.2 - uMinus.2) * f uPlus =
          uMinus.2 * (f uMinus - f uPlus) - (uMinus.2 * f uMinus - uPlus.2 * f uPlus) := by ring
      rw [← h1, ← h2] at hcomb
      have hrhs : uMinus.2 * (v * (uMinus.1 - uPlus.1)) -
          v * (uMinus.2 * uMinus.1 + a uMinus.2 - (uPlus.2 * uPlus.1 + a uPlus.2)) =
          (uPlus.2 - uMinus.2) *
            (v * (uPlus.1 + (a uMinus.2 - a uPlus.2) / (uMinus.2 - uPlus.2))) := by
        field_simp [hne]
        ring
      rw [hrhs] at hcomb
      exact mul_left_cancel₀ (neg_ne_zero.mpr hne ∘ fun h ↦ by linarith) hcomb
    refine ⟨?_, hp⟩
    rw [hp] at h1
    have hm : f uMinus = v * (uMinus.1 - uPlus.1) +
        v * (uPlus.1 + (a uMinus.2 - a uPlus.2) / (uMinus.2 - uPlus.2)) :=
      eq_add_of_sub_eq h1.symm
    rw [hm]
    ring
  · rintro ⟨hM, hP⟩
    rw [hM, hP]
    refine ⟨by ring, ?_⟩
    field_simp [hne]
    ring

/-- A shock wave between `u⁻` and `u⁺` with velocity `v` (Definition 1). -/
def IsShockWave (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) : Prop :=
  uMinus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
    uPlus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
    IsRankineHugoniot f a uMinus uPlus v

theorem isShockWave_def (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) :
    IsShockWave f a uMinus uPlus v =
      (uMinus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        uPlus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        IsRankineHugoniot f a uMinus uPlus v) := rfl

theorem isShockWave_iff {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {uMinus uPlus : ℝ × ℝ} {v : ℝ} :
    IsShockWave f a uMinus uPlus v ↔
      uMinus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        uPlus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        IsRankineHugoniot f a uMinus uPlus v := Iff.rfl

/-- A `c`-shock wave is a shock wave with `c⁻ ≠ c⁺` (Definition 2). -/
def IsCShock (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) : Prop :=
  IsShockWave f a uMinus uPlus v ∧ uMinus.2 ≠ uPlus.2

theorem isCShock_def (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (uMinus uPlus : ℝ × ℝ) (v : ℝ) :
    IsCShock f a uMinus uPlus v =
      (IsShockWave f a uMinus uPlus v ∧ uMinus.2 ≠ uPlus.2) := rfl

theorem isCShock_iff {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {uMinus uPlus : ℝ × ℝ} {v : ℝ} :
    IsCShock f a uMinus uPlus v ↔
      IsShockWave f a uMinus uPlus v ∧ uMinus.2 ≠ uPlus.2 := Iff.rfl

/-- Strict concavity and `a'(c) > 0` on `(0, 1)` yield `0 < a'(1) < d₁ < a'(0)` and
`d₁ * c - d₂ - a(c) < 0` on `(c⁺, c⁻)`. -/
theorem adsorption_chord_inequalities {a : ℝ → ℝ} (ha : AdsorptionAssumptions a)
    {cPlus cMinus : ℝ} (hcP0 : 0 ≤ cPlus) (hcPM : cPlus < cMinus) (hcM1 : cMinus ≤ 1) :
    0 < adsorptionChordSlope a cMinus cPlus ∧
      (∀ c ∈ Ioo cPlus cMinus,
        adsorptionChordSlope a cMinus cPlus * c - adsorptionIntercept a cMinus cPlus - a c < 0) ∧
      derivWithin a (Icc 0 1) cMinus < adsorptionChordSlope a cMinus cPlus ∧
      adsorptionChordSlope a cMinus cPlus < derivWithin a (Icc 0 1) cPlus := by
  have hdiff : DifferentiableOn ℝ a (Icc 0 1) := ha.1.differentiableOn (by decide)
  have hcont : ContinuousOn a (Icc 0 1) := ha.1.continuousOn
  have hsub : Icc cPlus cMinus ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hcP0 hcM1
  have hderiv_Ioo : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt a (deriv a c) c := fun c hc ↦
    ((hdiff c (Ioo_subset_Icc_self hc)).differentiableAt (Icc_mem_nhds hc.1 hc.2)).hasDerivAt
  let g : ℝ → ℝ := derivWithin a (Icc 0 1)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ha.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by decide)
  have hg_eq : ∀ c ∈ Ioo (0 : ℝ) 1, g c = deriv a c := fun c hc ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)
  have hcont_Ioo : ContinuousOn (deriv a) (Ioo 0 1) :=
    (hg_cont.mono Ioo_subset_Icc_self).congr fun c hc ↦ (hg_eq c hc).symm
  have hstrictAnti_Ioo : StrictAntiOn (deriv a) (Ioo (0 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont_Ioo
      (fun c hc ↦ ha.2.2.2 c (interior_subset hc))
  have hg_strictAnti : StrictAntiOn g (Icc 0 1) := by
    intro x hx y hy hxy
    have hx1 : x + (y - x) / 3 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hy.2]⟩
    have hy1 : x + 2 * (y - x) / 3 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hy.2]⟩
    have hmid : g (x + 2 * (y - x) / 3) < g (x + (y - x) / 3) := by
      rw [hg_eq _ hx1, hg_eq _ hy1]
      exact hstrictAnti_Ioo hx1 hy1 (by linarith)
    have hleft : g (x + (y - x) / 3) ≤ g x := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      have htend : Tendsto (fun t : ℝ ↦ g (x + t * ((y - x) / 3)))
          (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
        have hcomp : Tendsto (fun t : ℝ ↦ x + t * ((y - x) / 3))
            (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] x) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcont0 : Continuous (fun t : ℝ ↦ x + t * ((y - x) / 3)) := by fun_prop
            simpa using (hcont0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [hIoo] with t ht
            exact ⟨by nlinarith [hx.1, ht.1], by nlinarith [hy.2, ht.2]⟩
        exact (hg_cont x hx).tendsto.comp hcomp
      refine ge_of_tendsto htend ?_
      filter_upwards [hIoo] with t ht
      have hxt : x + t * ((y - x) / 3) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hx.1, ht.1], by nlinarith [hy.2, ht.2]⟩
      rw [hg_eq _ hxt, hg_eq _ hx1]
      exact (hstrictAnti_Ioo hxt hx1 (by nlinarith [ht.2])).le
    have hright : g y ≤ g (x + 2 * (y - x) / 3) := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      have htend : Tendsto (fun t : ℝ ↦ g (y - t * ((y - x) / 3)))
          (𝓝[>] (0 : ℝ)) (𝓝 (g y)) := by
        have hcomp : Tendsto (fun t : ℝ ↦ y - t * ((y - x) / 3))
            (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] y) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hcont0 : Continuous (fun t : ℝ ↦ y - t * ((y - x) / 3)) := by fun_prop
            simpa using (hcont0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [hIoo] with t ht
            exact ⟨by nlinarith [hx.1, ht.2], by nlinarith [hy.2, ht.1]⟩
        exact (hg_cont y hy).tendsto.comp hcomp
      refine le_of_tendsto htend ?_
      filter_upwards [hIoo] with t ht
      have hyt : y - t * ((y - x) / 3) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hx.1, ht.2], by nlinarith [hy.2, ht.1]⟩
      rw [hg_eq _ hy1, hg_eq _ hyt]
      exact (hstrictAnti_Ioo hy1 hyt (by nlinarith [ht.2])).le
    exact hright.trans_lt (hmid.trans_le hleft)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope a (deriv a) hcPM
    (hcont.mono hsub) (fun c hc ↦ hderiv_Ioo c (Ioo_subset_Ioo hcP0 hcM1 hc))
  have hd1_eq : adsorptionChordSlope a cMinus cPlus = g ξ := by
    rw [adsorptionChordSlope_apply, ← hξeq, hg_eq ξ (Ioo_subset_Ioo hcP0 hcM1 hξ)]
  have hd1_pos : 0 < adsorptionChordSlope a cMinus cPlus := by
    rw [hd1_eq, hg_eq ξ (Ioo_subset_Ioo hcP0 hcM1 hξ)]
    exact ha.2.2.1 ξ (Ioo_subset_Ioo hcP0 hcM1 hξ)
  have hchord_neg : ∀ c ∈ Ioo cPlus cMinus,
      adsorptionChordSlope a cMinus cPlus * c - adsorptionIntercept a cMinus cPlus - a c < 0 := by
    intro c hc
    obtain ⟨ξ₁, hξ₁, hξ₁eq⟩ := exists_hasDerivAt_eq_slope a (deriv a) hc.1
      (hcont.mono (Icc_subset_Icc hcP0 (hc.2.le.trans hcM1)))
      (fun x hx ↦ hderiv_Ioo x (Ioo_subset_Ioo hcP0 (hc.2.le.trans hcM1) hx))
    obtain ⟨ξ₂, hξ₂, hξ₂eq⟩ := exists_hasDerivAt_eq_slope a (deriv a) hc.2
      (hcont.mono (Icc_subset_Icc (hcP0.trans hc.1.le) hcM1))
      (fun x hx ↦ hderiv_Ioo x (Ioo_subset_Ioo (hcP0.trans hc.1.le) hcM1 hx))
    have hlt : deriv a ξ₂ < deriv a ξ₁ := hstrictAnti_Ioo
      (Ioo_subset_Ioo hcP0 (hc.2.le.trans hcM1) hξ₁)
      (Ioo_subset_Ioo (hcP0.trans hc.1.le) hcM1 hξ₂) (hξ₁.2.trans hξ₂.1)
    rw [hξ₁eq, hξ₂eq] at hlt
    have h1 : 0 < c - cPlus := sub_pos.mpr hc.1
    have h2 : 0 < cMinus - c := sub_pos.mpr hc.2
    have h3 : 0 < cMinus - cPlus := sub_pos.mpr hcPM
    rw [div_lt_div_iff₀ h2 h1] at hlt
    rw [adsorptionChordSlope_apply, adsorptionIntercept_apply]
    have halg : (a cMinus - a cPlus) / (cMinus - cPlus) * c -
        (cPlus * a cMinus - cMinus * a cPlus) / (cMinus - cPlus) - a c =
        ((a cMinus - a c) * (c - cPlus) - (a c - a cPlus) * (cMinus - c)) / (cMinus - cPlus) := by
      field_simp [h3.ne']
      ring
    rw [halg]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) h3
  have hcP_mem : cPlus ∈ Icc (0 : ℝ) 1 := ⟨hcP0, hcPM.le.trans hcM1⟩
  have hcM_mem : cMinus ∈ Icc (0 : ℝ) 1 := ⟨hcP0.trans hcPM.le, hcM1⟩
  have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_subset_Ioo hcP0 hcM1 hξ)
  exact ⟨hd1_pos, hchord_neg,
    hd1_eq ▸ hg_strictAnti hξ_mem hcM_mem hξ.2,
    hd1_eq ▸ hg_strictAnti hcP_mem hξ_mem hξ.1⟩

end RankineHugoniot

/-! ### 3. Upper Concave Envelope, `s`-Waves, and Speed Compatibility -/

section SWavesAndCompatibility

/-- Upper concave envelope of `g : ℝ → ℝ` on `[a, b]`: pointwise infimum of all concave
functions on `[a, b]` that majorize `g` on `[a, b]`. -/
def upperConcaveEnvelope (g : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ H : ℝ → ℝ, ConcaveOn ℝ (Icc a b) H ∧ (∀ x ∈ Icc a b, g x ≤ H x) ∧ H s = y}

theorem upperConcaveEnvelope_def (g : ℝ → ℝ) (a b : ℝ) :
    upperConcaveEnvelope g a b = fun s ↦
      sInf {y : ℝ | ∃ H : ℝ → ℝ, ConcaveOn ℝ (Icc a b) H ∧ (∀ x ∈ Icc a b, g x ≤ H x) ∧ H s = y} :=
  rfl

private lemma concaveOn_affine_Icc (a b c m : ℝ) :
    ConcaveOn ℝ (Icc a b) (fun x ↦ c + m * x) := by
  refine ⟨convex_Icc a b, fun x _ y _ p q _ _ hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have halg : p * (c + m * x) + q * (c + m * y) = (p + q) * c + m * (p * x + q * y) := by ring
  rw [halg, hpq, one_mul]

private lemma bddBelow_upperConcaveEnvelope_set (g : ℝ → ℝ) (a b s : ℝ) (hs : s ∈ Icc a b) :
    BddBelow {y : ℝ | ∃ H : ℝ → ℝ, ConcaveOn ℝ (Icc a b) H ∧
      (∀ x ∈ Icc a b, g x ≤ H x) ∧ H s = y} :=
  ⟨g s, fun _ ⟨_H, _, hgH, hHs⟩ ↦ hHs ▸ hgH s hs⟩

private lemma nonempty_upperConcaveEnvelope_set {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (s : ℝ) :
    {y : ℝ | ∃ H : ℝ → ℝ, ConcaveOn ℝ (Icc a b) H ∧
      (∀ x ∈ Icc a b, g x ≤ H x) ∧ H s = y}.Nonempty := by
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg
  refine ⟨g xmax, fun _ ↦ g xmax, ⟨convex_Icc a b, fun x _ y _ p q _ _ hpq ↦ ?_⟩,
    fun x hx ↦ hmax hx, rfl⟩
  simp only [smul_eq_mul]
  rw [← add_mul, hpq, one_mul]

/-- The upper concave envelope majorizes `g` on `[a, b]`. -/
theorem le_upperConcaveEnvelope {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    g s ≤ upperConcaveEnvelope g a b s :=
  le_csInf (nonempty_upperConcaveEnvelope_set hab hg s)
    (fun _ ⟨_H, _, hgH, hHs⟩ ↦ hHs ▸ hgH s hs)

/-- Any concave majorant `H` of `g` on `[a, b]` lies above `upperConcaveEnvelope g a b`. -/
theorem upperConcaveEnvelope_le {g H : ℝ → ℝ} {a b : ℝ}
    (hH : ConcaveOn ℝ (Icc a b) H) (hgH : ∀ x ∈ Icc a b, g x ≤ H x) {s : ℝ} (hs : s ∈ Icc a b) :
    upperConcaveEnvelope g a b s ≤ H s :=
  csInf_le (bddBelow_upperConcaveEnvelope_set g a b s hs) ⟨H, hH, hgH, rfl⟩

/-- `upperConcaveEnvelope g a b` is concave on `[a, b]`. -/
theorem concaveOn_upperConcaveEnvelope {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ConcaveOn ℝ (Icc a b) (upperConcaveEnvelope g a b) := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy : p * x + q * y ∈ Icc a b := (convex_Icc a b) hx hy hp hq hpq
  refine le_csInf (nonempty_upperConcaveEnvelope_set hab hg (p * x + q * y)) ?_
  rintro _ ⟨H, hH, hgH, rfl⟩
  have hx' := upperConcaveEnvelope_le hH hgH hx
  have hy' := upperConcaveEnvelope_le hH hgH hy
  have hconc := hH.2 hx hy hp hq hpq
  simp only [smul_eq_mul] at hconc
  exact (add_le_add (mul_le_mul_of_nonneg_left hx' hp) (mul_le_mul_of_nonneg_left hy' hq)).trans
    hconc

private lemma exists_deriv_bounds_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) :
    ∃ L K : ℝ, ∀ ⦃x y : ℝ⦄, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y →
      L * (y - x) ≤ g y - g x ∧ g y - g x ≤ K * (y - x) := by
  have hg' : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨xmin, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg'
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg'
  refine ⟨derivWithin g (Icc 0 1) xmin, derivWithin g (Icc 0 1) xmax, fun x y hx hy hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hdiff := hg.differentiableOn one_ne_zero
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (hg.continuousOn.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ ((hdiff z (Ioo_subset_Icc_self (Ioo_subset_Ioo hx.1 hy.2 hz))).differentiableAt
        (Icc_mem_nhds (hx.1.trans_lt hz.1) (hz.2.trans_le hy.2))).hasDerivAt)
    have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_subset_Ioo hx.1 hy.2 hξ)
    have hdeq : deriv g ξ = derivWithin g (Icc 0 1) ξ :=
      (derivWithin_of_mem_nhds (Icc_mem_nhds (hx.1.trans_lt hξ.1) (hξ.2.trans_le hy.2))).symm
    have hlo : derivWithin g (Icc 0 1) xmin ≤ (g y - g x) / (y - x) := by
      rw [← hξeq, hdeq]; exact hmin hξ_mem
    have hhi : (g y - g x) / (y - x) ≤ derivWithin g (Icc 0 1) xmax := by
      rw [← hξeq, hdeq]; exact hmax hξ_mem
    have hyx : 0 < y - x := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hyx).mp hlo, (div_le_iff₀ hyx).mp hhi⟩

/-- `upperConcaveEnvelope g a b` equals `g` at both endpoints `a` and `b`. -/
theorem upperConcaveEnvelope_endpoints {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    upperConcaveEnvelope g a b a = g a ∧ upperConcaveEnvelope g a b b = g b := by
  obtain ⟨L, K, hLK⟩ := exists_deriv_bounds_Icc hg
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hcont : ContinuousOn g (Icc a b) := hg.continuousOn.mono hsub
  refine ⟨le_antisymm ?_ (le_upperConcaveEnvelope hab hcont (left_mem_Icc.mpr hab)),
    le_antisymm ?_ (le_upperConcaveEnvelope hab hcont (right_mem_Icc.mpr hab))⟩
  · have hH : ConcaveOn ℝ (Icc a b) (fun x ↦ (g a - K * a) + K * x) :=
      concaveOn_affine_Icc a b _ K
    have hmaj : ∀ x ∈ Icc a b, g x ≤ (g a - K * a) + K * x := fun x hx ↦ by
      linarith [(hLK (hsub (left_mem_Icc.mpr hab)) (hsub hx) hx.1).2]
    have hle := upperConcaveEnvelope_le hH hmaj (left_mem_Icc.mpr hab)
    linarith
  · have hH : ConcaveOn ℝ (Icc a b) (fun x ↦ (g b - L * b) + L * x) :=
      concaveOn_affine_Icc a b _ L
    have hmaj : ∀ x ∈ Icc a b, g x ≤ (g b - L * b) + L * x := fun x hx ↦ by
      linarith [(hLK (hsub hx) (hsub (right_mem_Icc.mpr hab)) hx.2).1]
    have hle := upperConcaveEnvelope_le hH hmaj (right_mem_Icc.mpr hab)
    linarith

/-- Wave speed of an `s`-wave on `[a, b]` (with `a ≤ b`) at the right state `a` (right slope of
the upper concave envelope `f_U` at `a`). -/
def sWaveRightStateSpeed (f : ℝ × ℝ → ℝ) (c a b : ℝ) : ℝ :=
  if a < b then
    sSup {m : ℝ | ∃ x ∈ Ioo a b,
      m = (upperConcaveEnvelope (fun s ↦ f (s, c)) a b x -
        upperConcaveEnvelope (fun s ↦ f (s, c)) a b a) / (x - a)}
  else partialS f a c

/-- Wave speed of an `s`-wave on `[a, b]` (with `a ≤ b`) at the left state `b` (left slope of
the upper concave envelope `f_U` at `b`). -/
def sWaveLeftStateSpeed (f : ℝ × ℝ → ℝ) (c a b : ℝ) : ℝ :=
  if a < b then
    sInf {m : ℝ | ∃ x ∈ Ioo a b,
      m = (upperConcaveEnvelope (fun s ↦ f (s, c)) a b b -
        upperConcaveEnvelope (fun s ↦ f (s, c)) a b x) / (b - x)}
  else partialS f b c

private lemma contDiffOn_slice_s {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ContDiffOn ℝ 1 (fun s ↦ f (s, c)) (Icc 0 1) :=
  (hf.1.comp ((contDiffOn_id : ContDiffOn ℝ 2 id (Icc (0 : ℝ) 1)).prodMk contDiffOn_const)
    fun s hs ↦ ⟨hs, hc⟩).of_le (by decide)

/-- On `[a, b]` with `a < b`, the `s`-wave right-state speed satisfies `f_s(a, c) ≤ speed`, and
any affine upper bound `f(s, c) ≤ f(a, c) + v * (s - a)` on `[a, b]` gives `speed ≤ v`. -/
theorem sWaveRightStateSpeed_bounds {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    partialS f a c ≤ sWaveRightStateSpeed f c a b ∧
      (∀ v : ℝ, (∀ s ∈ Icc a b, f (s, c) ≤ f (a, c) + v * (s - a)) →
        sWaveRightStateSpeed f c a b ≤ v) := by
  let g : ℝ → ℝ := fun s ↦ f (s, c)
  have hg : ContDiffOn ℝ 1 g (Icc 0 1) := contDiffOn_slice_s hf hc
  let U : ℝ → ℝ := upperConcaveEnvelope g a b
  have hU_end := upperConcaveEnvelope_endpoints hg ha0 hab.le hb1
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hcont : ContinuousOn g (Icc a b) := hg.continuousOn.mono hsub
  obtain ⟨_, K, hLK⟩ := exists_deriv_bounds_Icc hg
  let S : Set ℝ := {m : ℝ | ∃ x ∈ Ioo a b, m = (U x - U a) / (x - a)}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := exists_between hab
    exact ⟨(U x - U a) / (x - a), x, hx, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro m ⟨x, hx, rfl⟩
    have hH : ConcaveOn ℝ (Icc a b) (fun s ↦ (g a - K * a) + K * s) :=
      concaveOn_affine_Icc a b _ K
    have hmaj : ∀ s ∈ Icc a b, g s ≤ (g a - K * a) + K * s := fun s hs ↦ by
      linarith [(hLK (hsub (left_mem_Icc.mpr hab.le)) (hsub hs) hs.1).2]
    have hUx : U x ≤ g a - K * a + K * x := upperConcaveEnvelope_le hH hmaj (Ioo_subset_Icc_self hx)
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    rw [show U a = g a from hU_end.1]
    exact (div_le_iff₀ hxa).mpr (by linarith)
  have hspeed_eq : sWaveRightStateSpeed f c a b = sSup S := by
    simp only [sWaveRightStateSpeed, hab, ↓reduceIte, S, U, g]
  rw [hspeed_eq]
  refine ⟨?_, fun v hv ↦ csSup_le hS_ne ?_⟩
  · have hdiff := (hg.differentiableOn one_ne_zero a
      (hsub (left_mem_Icc.mpr hab.le))).hasDerivWithinAt
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hlim : Tendsto (slope g a) (𝓝[Ioo a b] a) (𝓝 (partialS f a c)) := by
      rw [partialS_apply]
      exact hslope.mono_left
        (nhdsWithin_mono a fun x hx ↦ ⟨hsub (Ioo_subset_Icc_self hx), hx.1.ne'⟩)
    have hne_bot : (𝓝[Ioo a b] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
      exact left_mem_Icc.mpr hab.le
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hle : (g x - g a) / (x - a) ≤ (U x - U a) / (x - a) := by
      rw [show U a = g a from hU_end.1]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (le_upperConcaveEnvelope hab.le hcont (Ioo_subset_Icc_self hx)) _) hxa.le
    exact hle.trans (le_csSup hS_bdd ⟨x, hx, rfl⟩)
  · rintro m ⟨x, hx, rfl⟩
    have hH : ConcaveOn ℝ (Icc a b) (fun s ↦ (g a - v * a) + v * s) :=
      concaveOn_affine_Icc a b _ v
    have hmaj : ∀ s ∈ Icc a b, g s ≤ (g a - v * a) + v * s := fun s hs ↦ by
      linarith [hv s hs]
    have hUx : U x ≤ g a - v * a + v * x := upperConcaveEnvelope_le hH hmaj (Ioo_subset_Icc_self hx)
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    rw [show U a = g a from hU_end.1]
    exact (div_le_iff₀ hxa).mpr (by linarith)

/-- On `[a, b]` with `a < b`, the `s`-wave left-state speed satisfies `speed ≤ f_s(b, c)`, and
any affine upper bound `f(s, c) ≤ f(b, c) + v * (s - b)` on `[a, b]` gives `v ≤ speed`. -/
theorem sWaveLeftStateSpeed_bounds {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    sWaveLeftStateSpeed f c a b ≤ partialS f b c ∧
      (∀ v : ℝ, (∀ s ∈ Icc a b, f (s, c) ≤ f (b, c) + v * (s - b)) →
        v ≤ sWaveLeftStateSpeed f c a b) := by
  let g : ℝ → ℝ := fun s ↦ f (s, c)
  have hg : ContDiffOn ℝ 1 g (Icc 0 1) := contDiffOn_slice_s hf hc
  let U : ℝ → ℝ := upperConcaveEnvelope g a b
  have hU_end := upperConcaveEnvelope_endpoints hg ha0 hab.le hb1
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
  have hcont : ContinuousOn g (Icc a b) := hg.continuousOn.mono hsub
  obtain ⟨L, _, hLK⟩ := exists_deriv_bounds_Icc hg
  let S : Set ℝ := {m : ℝ | ∃ x ∈ Ioo a b, m = (U b - U x) / (b - x)}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := exists_between hab
    exact ⟨(U b - U x) / (b - x), x, hx, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨L, ?_⟩
    rintro m ⟨x, hx, rfl⟩
    have hH : ConcaveOn ℝ (Icc a b) (fun s ↦ (g b - L * b) + L * s) :=
      concaveOn_affine_Icc a b _ L
    have hmaj : ∀ s ∈ Icc a b, g s ≤ (g b - L * b) + L * s := fun s hs ↦ by
      linarith [(hLK (hsub hs) (hsub (right_mem_Icc.mpr hab.le)) hs.2).1]
    have hUx : U x ≤ g b - L * b + L * x := upperConcaveEnvelope_le hH hmaj (Ioo_subset_Icc_self hx)
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    rw [show U b = g b from hU_end.2]
    exact (le_div_iff₀ hbx).mpr (by linarith)
  have hspeed_eq : sWaveLeftStateSpeed f c a b = sInf S := by
    simp only [sWaveLeftStateSpeed, hab, ↓reduceIte, S, U, g]
  rw [hspeed_eq]
  refine ⟨?_, fun v hv ↦ le_csInf hS_ne ?_⟩
  · have hdiff := (hg.differentiableOn one_ne_zero b
      (hsub (right_mem_Icc.mpr hab.le))).hasDerivWithinAt
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hlim : Tendsto (slope g b) (𝓝[Ioo a b] b) (𝓝 (partialS f b c)) := by
      rw [partialS_apply]
      exact hslope.mono_left (nhdsWithin_mono b fun x hx ↦ ⟨hsub (Ioo_subset_Icc_self hx), hx.2.ne⟩)
    have hne_bot : (𝓝[Ioo a b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
      exact right_mem_Icc.mpr hab.le
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hslope_eq : (g x - g b) / (x - b) = (g b - g x) / (b - x) := by
      rw [← neg_sub (g b) (g x), ← neg_sub b x, neg_div_neg_eq]
    rw [hslope_eq]
    have hle : (U b - U x) / (b - x) ≤ (g b - g x) / (b - x) := by
      rw [show U b = g b from hU_end.2]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (le_upperConcaveEnvelope hab.le hcont (Ioo_subset_Icc_self hx)) _) hbx.le
    exact (csInf_le hS_bdd ⟨x, hx, rfl⟩).trans hle
  · rintro m ⟨x, hx, rfl⟩
    have hH : ConcaveOn ℝ (Icc a b) (fun s ↦ (g b - v * b) + v * s) :=
      concaveOn_affine_Icc a b _ v
    have hmaj : ∀ s ∈ Icc a b, g s ≤ (g b - v * b) + v * s := fun s hs ↦ by
      linarith [hv s hs]
    have hUx : U x ≤ g b - v * b + v * x := upperConcaveEnvelope_le hH hmaj (Ioo_subset_Icc_self hx)
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    rw [show U b = g b from hU_end.2]
    exact (le_div_iff₀ hbx).mpr (by linarith)

/-- An `s`-wave connecting `uL = (sL, c)` to `uR = (sR, c)` (`0 ≤ sR ≤ sL ≤ 1`, Def. 3). -/
def IsSWave (uL uR : ℝ × ℝ) : Prop :=
  uL.2 = uR.2 ∧ uL.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ uR.1 ∧ uR.1 ≤ uL.1 ∧ uL.1 ≤ 1

theorem isSWave_def (uL uR : ℝ × ℝ) :
    IsSWave uL uR = (uL.2 = uR.2 ∧ uL.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ uR.1 ∧ uR.1 ≤ uL.1 ∧ uL.1 ≤ 1) :=
  rfl

/-- Speed compatibility for the Riemann wave sequence
`uL = (1, 1) →^s u⁻ = (s⁻, 1) →^{c-shock} u⁺ = (s⁺, 0) →^s uR = (0, 0)` (Definition 4). -/
def IsRiemannTripleCompatible (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (sMinus sPlus v : ℝ) : Prop :=
  sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧
    IsCShock f a (sMinus, 1) (sPlus, 0) v ∧
    sWaveRightStateSpeed f 1 sMinus 1 ≤ v ∧
    v ≤ sWaveLeftStateSpeed f 0 0 sPlus

theorem isRiemannTripleCompatible_def (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (sMinus sPlus v : ℝ) :
    IsRiemannTripleCompatible f a sMinus sPlus v =
      (sMinus ∈ Icc (0 : ℝ) 1 ∧ sPlus ∈ Icc (0 : ℝ) 1 ∧
        IsCShock f a (sMinus, 1) (sPlus, 0) v ∧
        sWaveRightStateSpeed f 1 sMinus 1 ≤ v ∧
        v ≤ sWaveLeftStateSpeed f 0 0 sPlus) := rfl

/-- **Remark 1**: if a `c`-shock from `u⁻ = (s⁻, 1)` to
`u⁺ = (s⁺, 0)` with speed `v` is compatible by speeds in `(1, 1) →^s u⁻ →^{c-shock} u⁺ →^s (0, 0)`
with both `s`-waves present (`s⁻ < 1` and `0 < s⁺`), then `f_s(u⁻) ≤ v ≤ f_s(u⁺)`. -/
theorem remark1_velocity_admissibility {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} {sMinus sPlus v : ℝ}
    (hcomp : IsRiemannTripleCompatible f a sMinus sPlus v)
    (hsM : sMinus < 1) (hsP : 0 < sPlus) :
    partialS f sMinus 1 ≤ v ∧ v ≤ partialS f sPlus 0 := by
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hR := (sWaveRightStateSpeed_bounds hf hc1 hcomp.1.1 hsM le_rfl).1
  have hL := (sWaveLeftStateSpeed_bounds hf hc0 le_rfl hsP hcomp.2.1.2).1
  exact ⟨hR.trans hcomp.2.2.2.1, hcomp.2.2.2.2.trans hL⟩

/-- Sufficient chord-majorant condition for speed compatibility of
`(1, 1) →^s (s⁻, 1) →^{c-shock} (s⁺, 0) →^s (0, 0)` (used in Proposition 1 and Theorem 1). -/
theorem riemannTripleCompatible_of_majorant {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (hd1 : 0 < adsorptionChordSlope a 1 0) {sMinus sPlus v : ℝ}
    (hsM : sMinus ∈ Icc (0 : ℝ) 1) (hsP : sPlus ∈ Icc (0 : ℝ) 1) (hv : 0 ≤ v)
    (hRH1 : f (sMinus, 1) = v * (sMinus + adsorptionChordSlope a 1 0))
    (hRH0 : f (sPlus, 0) = v * (sPlus + adsorptionChordSlope a 1 0))
    (hmaj1 : ∀ s ∈ Icc sMinus 1, f (s, 1) ≤ v * (s + adsorptionChordSlope a 1 0))
    (hmaj0 : ∀ s ∈ Icc 0 sPlus, f (s, 0) ≤ v * (s + adsorptionChordSlope a 1 0)) :
    IsRiemannTripleCompatible f a sMinus sPlus v := by
  have hc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hfs01 := hf.2.2.2.1
  have hcshock : IsCShock f a (sMinus, 1) (sPlus, 0) v := by
    refine ⟨⟨⟨hsM, hc1⟩, ⟨hsP, hc0⟩, ?_⟩, one_ne_zero⟩
    exact (rankineHugoniot_iff_of_c_ne f a one_ne_zero v).mpr ⟨hRH1, hRH0⟩
  have hspeed1 : sWaveRightStateSpeed f 1 sMinus 1 ≤ v := by
    rcases eq_or_lt_of_le hsM.2 with rfl | hsM_lt
    · simp only [sWaveRightStateSpeed, lt_self_iff_false, ↓reduceIte, (hfs01 1 hc1).2, hv]
    · refine (sWaveRightStateSpeed_bounds hf hc1 hsM.1 hsM_lt le_rfl).2 v fun s hs ↦ ?_
      linarith [hmaj1 s hs]
  have hspeed0 : v ≤ sWaveLeftStateSpeed f 0 0 sPlus := by
    rcases eq_or_lt_of_le hsP.1 with hsP_eq | hsP_pos
    · rw [← hsP_eq]
      simp only [sWaveLeftStateSpeed, lt_self_iff_false, ↓reduceIte, (hfs01 0 hc0).1]
      have h0 : f (0, 0) = 0 := (hf.2.1 0 hc0).1
      rw [← hsP_eq, h0, zero_add] at hRH0
      rcases mul_eq_zero.mp hRH0.symm with rfl | hd0
      · exact le_rfl
      · exact absurd hd0 hd1.ne'
    · refine (sWaveLeftStateSpeed_bounds hf hc0 le_rfl hsP_pos hsP.2).2 v fun s hs ↦ ?_
      linarith [hmaj0 s hs]
  exact ⟨hsM, hsP, hcshock, hspeed1, hspeed0⟩

end SWavesAndCompatibility

/-! ### 4. Traveling-Wave Vanishing Viscosity and PDE-to-ODE Equivalence -/

section TravelingWaves

/-- Traveling-wave PDE system `\eqref{eq:main_system_smooth_cap_non-eq}` in similarity variable
`ξ = ε_c⁻¹ (x - v t)` with fixed ratio `κ = ε_r / ε_c`. -/
def IsTravelingWaveNonEq (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  ∃ s c α : ℝ → ℝ,
    ContDiff ℝ 1 s ∧ ContDiff ℝ 1 c ∧ ContDiff ℝ 1 α ∧
    (∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto s atBot (𝓝 uMinus.1) ∧ Tendsto s atTop (𝓝 uPlus.1) ∧
    Tendsto c atBot (𝓝 uMinus.2) ∧ Tendsto c atTop (𝓝 uPlus.2) ∧
    Tendsto α atBot (𝓝 (a uMinus.2)) ∧ Tendsto α atTop (𝓝 (a uPlus.2)) ∧
    Tendsto (deriv s) atBot (𝓝 0) ∧ Tendsto (deriv s) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, HasDerivAt
      (fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r) 0 ξ) ∧
    (∀ ξ : ℝ, HasDerivAt
      (fun r ↦ -v * (c r * s r + α r) + c r * f (s r, c r) -
        c r * A (s r, c r) * deriv s r) 0 ξ) ∧
    (∀ ξ : ℝ, -v * κ * deriv α ξ = a (c ξ) - α ξ)

/-- Traveling-wave PDE system `\eqref{eq:main_system_smooth_cap_diff}` in similarity variable
`ξ = ε_c⁻¹ (x - v t)` with fixed ratio `κ = ε_d / ε_c`. -/
def IsTravelingWaveDiff (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  ∃ s c : ℝ → ℝ,
    ContDiff ℝ 1 s ∧ ContDiff ℝ 1 c ∧
    (∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto s atBot (𝓝 uMinus.1) ∧ Tendsto s atTop (𝓝 uPlus.1) ∧
    Tendsto c atBot (𝓝 uMinus.2) ∧ Tendsto c atTop (𝓝 uPlus.2) ∧
    Tendsto (deriv s) atBot (𝓝 0) ∧ Tendsto (deriv s) atTop (𝓝 0) ∧
    Tendsto (deriv c) atBot (𝓝 0) ∧ Tendsto (deriv c) atTop (𝓝 0) ∧
    (∀ ξ : ℝ, HasDerivAt
      (fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r) 0 ξ) ∧
    (∀ ξ : ℝ, HasDerivAt
      (fun r ↦ -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
        c r * A (s r, c r) * deriv s r - κ * deriv c r) 0 ξ)

/-- Planar traveling-wave ODE `\eqref{eq:dyn_sys_cap_non-eq}` connecting `u⁻` and `u⁺`. -/
def IsTravelingWaveODENonEq (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  let d₁ := adsorptionChordSlope a uMinus.2 uPlus.2
  let d₂ := adsorptionIntercept a uMinus.2 uPlus.2
  ∃ s c : ℝ → ℝ,
    ContDiff ℝ 1 s ∧ ContDiff ℝ 1 c ∧
    (∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto s atBot (𝓝 uMinus.1) ∧ Tendsto s atTop (𝓝 uPlus.1) ∧
    Tendsto c atBot (𝓝 uMinus.2) ∧ Tendsto c atTop (𝓝 uPlus.2) ∧
    (∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ = f (s ξ, c ξ) - v * (s ξ + d₁)) ∧
    (∀ ξ : ℝ, κ * deriv c ξ = (v * d₁)⁻¹ * (d₁ * c ξ - d₂ - a (c ξ)))

/-- Planar traveling-wave ODE `\eqref{eq:dyn_sys_cap_diff}` connecting `u⁻` and `u⁺`. -/
def IsTravelingWaveODEDiff (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  let d₁ := adsorptionChordSlope a uMinus.2 uPlus.2
  let d₂ := adsorptionIntercept a uMinus.2 uPlus.2
  ∃ s c : ℝ → ℝ,
    ContDiff ℝ 1 s ∧ ContDiff ℝ 1 c ∧
    (∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
    Tendsto s atBot (𝓝 uMinus.1) ∧ Tendsto s atTop (𝓝 uPlus.1) ∧
    Tendsto c atBot (𝓝 uMinus.2) ∧ Tendsto c atTop (𝓝 uPlus.2) ∧
    (∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ = f (s ξ, c ξ) - v * (s ξ + d₁)) ∧
    (∀ ξ : ℝ, κ * deriv c ξ = v * (d₁ * c ξ - d₂ - a (c ξ)))

/-- Vanishing viscosity admissibility (Definition 5) for `\eqref{eq:main_system_smooth_cap_non-eq}`:
a `c`-shock `u⁻ → u⁺` with speed `v` is `κ`-admissible via a traveling-wave profile. -/
def IsAdmissibleCShockNonEq (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  IsCShock f a uMinus uPlus v ∧ IsTravelingWaveNonEq f a A uMinus uPlus v κ

/-- Vanishing viscosity admissibility (Definition 5) for
`\eqref{eq:main_system_smooth_cap_diff}`. -/
def IsAdmissibleCShockDiff (f : ℝ × ℝ → ℝ) (a : ℝ → ℝ) (A : ℝ × ℝ → ℝ)
    (uMinus uPlus : ℝ × ℝ) (v κ : ℝ) : Prop :=
  IsCShock f a uMinus uPlus v ∧ IsTravelingWaveDiff f a A uMinus uPlus v κ

private lemma eq_const_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ ξ : ℝ, HasDerivAt g 0 ξ) (ξ : ℝ) :
    g ξ = g 0 :=
  is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt) (fun x ↦ (hg x).deriv) ξ 0

private lemma deriv_tendsto_zero_of_tendsto_atTop {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {L₁ L₂ : ℝ} (h1 : Tendsto g atTop (𝓝 L₁)) (h2 : Tendsto (deriv g) atTop (𝓝 L₂)) :
    L₂ = 0 := by
  have hdiff : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 (L₁ - L₁)) :=
    (h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (h1.comp tendsto_natCast_atTop_atTop)
  rw [sub_self] at hdiff
  have hmvt : ∀ n : ℕ, ∃ ξ : ℝ, (n : ℝ) < ξ ∧ ξ < (n : ℝ) + 1 ∧
      g ((n : ℝ) + 1) - g (n : ℝ) = deriv g ξ := by
    intro n
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (deriv g)
      (show (n : ℝ) < (n : ℝ) + 1 by linarith) hg.continuous.continuousOn
      (fun x _ ↦ (hg x).hasDerivAt)
    rw [add_sub_cancel_left, div_one] at hξeq
    exact ⟨ξ, hξ.1, hξ.2, hξeq.symm⟩
  choose ξ hξ_gt hξ_lt hξ_eq using hmvt
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ_gt n).le) tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1) - g (n : ℝ)) atTop (𝓝 L₂) :=
    (h2.comp hξ_top).congr fun n ↦ (hξ_eq n).symm
  exact tendsto_nhds_unique hlim2 hdiff

private lemma deriv_tendsto_zero_of_tendsto_atBot {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {L₁ L₂ : ℝ} (h1 : Tendsto g atBot (𝓝 L₁)) (h2 : Tendsto (deriv g) atBot (𝓝 L₂)) :
    L₂ = 0 := by
  let h : ℝ → ℝ := fun x ↦ g (-x)
  have hh_diff : Differentiable ℝ h := hg.comp differentiable_neg
  have hdh : deriv h = fun x ↦ -deriv g (-x) := funext fun x ↦ by
    simpa [h, Function.comp_def] using ((hg (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv
  have h1' : Tendsto h atTop (𝓝 L₁) := h1.comp tendsto_neg_atTop_atBot
  have h2' : Tendsto (deriv h) atTop (𝓝 (-L₂)) := by
    rw [hdh]
    exact (h2.comp tendsto_neg_atTop_atBot).neg
  have hneg : -L₂ = 0 := deriv_tendsto_zero_of_tendsto_atTop hh_diff h1' h2'
  linarith

private lemma tendsto_deriv_and_eq_of_ode {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {s c : ℝ → ℝ}
    (hs : ContDiff ℝ 1 s)
    (hmem : ∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    {u0 : ℝ × ℝ} (hu0 : u0 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hs_lim : Tendsto s atTop (𝓝 u0.1)) (hc_lim : Tendsto c atTop (𝓝 u0.2))
    {v d₁ : ℝ} (hode : ∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ = f (s ξ, c ξ) - v * (s ξ + d₁)) :
    Tendsto (deriv s) atTop (𝓝 0) ∧ f u0 = v * (u0.1 + d₁) := by
  have hγ : Tendsto (fun r ↦ (s r, c r)) atTop (𝓝 u0) := hs_lim.prodMk_nhds hc_lim
  have hf_lim : Tendsto (fun r ↦ f (s r, c r)) atTop (𝓝 (f u0)) :=
    (hf.1.continuousOn.continuousWithinAt hu0).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall hmem⟩)
  have hA_lim : Tendsto (fun r ↦ A (s r, c r)) atTop (𝓝 (A u0)) :=
    (hA.1.continuousOn.continuousWithinAt hu0).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall hmem⟩)
  have hnum_lim : Tendsto (fun r ↦ f (s r, c r) - v * (s r + d₁)) atTop
      (𝓝 (f u0 - v * (u0.1 + d₁))) :=
    hf_lim.sub ((hs_lim.add_const d₁).const_mul v)
  have hA0 : A u0 ≠ 0 := (hA.2 u0 hu0).ne'
  have hds_eq : deriv s = fun r ↦ (f (s r, c r) - v * (s r + d₁)) / A (s r, c r) := by
    funext r
    have hAr : A (s r, c r) ≠ 0 := (hA.2 _ (hmem r)).ne'
    exact eq_div_of_mul_eq hAr (by rw [mul_comm]; exact hode r)
  have hds_lim : Tendsto (deriv s) atTop (𝓝 ((f u0 - v * (u0.1 + d₁)) / A u0)) := by
    rw [hds_eq]
    exact hnum_lim.div hA_lim hA0
  have hq0 : (f u0 - v * (u0.1 + d₁)) / A u0 = 0 :=
    deriv_tendsto_zero_of_tendsto_atTop (hs.differentiable one_ne_zero) hs_lim hds_lim
  have hnum0 : f u0 - v * (u0.1 + d₁) = 0 := (div_eq_zero_iff.mp hq0).resolve_right hA0
  rw [hq0] at hds_lim
  exact ⟨hds_lim, sub_eq_zero.mp hnum0⟩

private lemma tendsto_deriv_and_eq_of_ode_atBot {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A) {s c : ℝ → ℝ}
    (hs : ContDiff ℝ 1 s)
    (hmem : ∀ ξ : ℝ, (s ξ, c ξ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    {u0 : ℝ × ℝ} (hu0 : u0 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hs_lim : Tendsto s atBot (𝓝 u0.1)) (hc_lim : Tendsto c atBot (𝓝 u0.2))
    {v d₁ : ℝ} (hode : ∀ ξ : ℝ, A (s ξ, c ξ) * deriv s ξ = f (s ξ, c ξ) - v * (s ξ + d₁)) :
    Tendsto (deriv s) atBot (𝓝 0) ∧ f u0 = v * (u0.1 + d₁) := by
  have hγ : Tendsto (fun r ↦ (s r, c r)) atBot (𝓝 u0) := hs_lim.prodMk_nhds hc_lim
  have hf_lim : Tendsto (fun r ↦ f (s r, c r)) atBot (𝓝 (f u0)) :=
    (hf.1.continuousOn.continuousWithinAt hu0).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall hmem⟩)
  have hA_lim : Tendsto (fun r ↦ A (s r, c r)) atBot (𝓝 (A u0)) :=
    (hA.1.continuousOn.continuousWithinAt hu0).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall hmem⟩)
  have hnum_lim : Tendsto (fun r ↦ f (s r, c r) - v * (s r + d₁)) atBot
      (𝓝 (f u0 - v * (u0.1 + d₁))) :=
    hf_lim.sub ((hs_lim.add_const d₁).const_mul v)
  have hA0 : A u0 ≠ 0 := (hA.2 u0 hu0).ne'
  have hds_eq : deriv s = fun r ↦ (f (s r, c r) - v * (s r + d₁)) / A (s r, c r) := by
    funext r
    have hAr : A (s r, c r) ≠ 0 := (hA.2 _ (hmem r)).ne'
    exact eq_div_of_mul_eq hAr (by rw [mul_comm]; exact hode r)
  have hds_lim : Tendsto (deriv s) atBot (𝓝 ((f u0 - v * (u0.1 + d₁)) / A u0)) := by
    rw [hds_eq]
    exact hnum_lim.div hA_lim hA0
  have hq0 : (f u0 - v * (u0.1 + d₁)) / A u0 = 0 :=
    deriv_tendsto_zero_of_tendsto_atBot (hs.differentiable one_ne_zero) hs_lim hds_lim
  have hnum0 : f u0 - v * (u0.1 + d₁) = 0 := (div_eq_zero_iff.mp hq0).resolve_right hA0
  rw [hq0] at hds_lim
  exact ⟨hds_lim, sub_eq_zero.mp hnum0⟩

/-- Exact equivalence between the non-equilibrium PDE traveling-wave problem
`\eqref{eq:main_system_smooth_cap_non-eq}` and the planar ODE `\eqref{eq:dyn_sys_cap_non-eq}`. -/
theorem travelingWave_pde_to_ode_nonEq {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (_ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {uMinus uPlus : ℝ × ℝ} (huM : uMinus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (huP : uPlus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hc : uMinus.2 ≠ uPlus.2) {v κ : ℝ} (hv : v ≠ 0)
    (hd1 : adsorptionChordSlope a uMinus.2 uPlus.2 ≠ 0) :
    IsTravelingWaveNonEq f a A uMinus uPlus v κ ↔
      IsTravelingWaveODENonEq f a A uMinus uPlus v κ := by
  set d₁ := adsorptionChordSlope a uMinus.2 uPlus.2
  set d₂ := adsorptionIntercept a uMinus.2 uPlus.2
  have hne : uMinus.2 - uPlus.2 ≠ 0 := sub_ne_zero.mpr hc
  have hd2_minus : d₁ * uMinus.2 - d₂ = a uMinus.2 := by
    simp only [d₁, d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
    field_simp [hne]; ring
  have hd2_plus : d₁ * uPlus.2 - d₂ = a uPlus.2 := by
    simp only [d₁, d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
    field_simp [hne]; ring
  constructor
  · rintro ⟨s, c, α, hs, hc1, _, hmem, hsB, hsT, hcB, hcT,
      hαB, hαT, hdsB, hdsT, hode1, hode2, hode3⟩
    set I₁ : ℝ → ℝ := fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r
    have hI₁_const : ∀ ξ : ℝ, I₁ ξ = I₁ 0 := eq_const_of_hasDerivAt_zero hode1
    have hγT : Tendsto (fun r ↦ (s r, c r)) atTop (𝓝 uPlus) := hsT.prodMk_nhds hcT
    have hfT : Tendsto (fun r ↦ f (s r, c r)) atTop (𝓝 (f uPlus)) :=
      (hf.1.continuousOn.continuousWithinAt huP).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγT, Eventually.of_forall hmem⟩)
    have hAT : Tendsto (fun r ↦ A (s r, c r)) atTop (𝓝 (A uPlus)) :=
      (hA.1.continuousOn.continuousWithinAt huP).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγT, Eventually.of_forall hmem⟩)
    have hlim1 : Tendsto I₁ atTop (𝓝 (-v * uPlus.1 + f uPlus - A uPlus * 0)) :=
      ((hsT.const_mul (-v)).add hfT).sub (hAT.mul hdsT)
    have hI₁_val : I₁ 0 = -v * uPlus.1 + f uPlus := by
      have h := tendsto_nhds_unique (hlim1.congr fun ξ ↦ hI₁_const ξ) tendsto_const_nhds
      linarith
    have hγB : Tendsto (fun r ↦ (s r, c r)) atBot (𝓝 uMinus) := hsB.prodMk_nhds hcB
    have hfB : Tendsto (fun r ↦ f (s r, c r)) atBot (𝓝 (f uMinus)) :=
      (hf.1.continuousOn.continuousWithinAt huM).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγB, Eventually.of_forall hmem⟩)
    have hAB : Tendsto (fun r ↦ A (s r, c r)) atBot (𝓝 (A uMinus)) :=
      (hA.1.continuousOn.continuousWithinAt huM).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγB, Eventually.of_forall hmem⟩)
    have hlim1B : Tendsto I₁ atBot (𝓝 (-v * uMinus.1 + f uMinus - A uMinus * 0)) :=
      ((hsB.const_mul (-v)).add hfB).sub (hAB.mul hdsB)
    have hI₁_valB : I₁ 0 = -v * uMinus.1 + f uMinus := by
      have h := tendsto_nhds_unique (hlim1B.congr fun ξ ↦ hI₁_const ξ) tendsto_const_nhds
      linarith
    set I₂ : ℝ → ℝ := fun r ↦
      -v * (c r * s r + α r) + c r * f (s r, c r) - c r * A (s r, c r) * deriv s r
    have hI₂_const : ∀ ξ : ℝ, I₂ ξ = I₂ 0 := eq_const_of_hasDerivAt_zero hode2
    have hI₂_eq : ∀ ξ : ℝ, I₂ ξ = c ξ * I₁ ξ - v * α ξ := fun ξ ↦ by
      simp only [I₁, I₂]; ring
    have hlim2T : Tendsto I₂ atTop (𝓝 (-v * (uPlus.2 * uPlus.1 + a uPlus.2) +
        uPlus.2 * f uPlus - uPlus.2 * A uPlus * 0)) :=
      ((((hcT.mul hsT).add hαT).const_mul (-v)).add (hcT.mul hfT)).sub ((hcT.mul hAT).mul hdsT)
    have hlim2B : Tendsto I₂ atBot (𝓝 (-v * (uMinus.2 * uMinus.1 + a uMinus.2) +
        uMinus.2 * f uMinus - uMinus.2 * A uMinus * 0)) :=
      ((((hcB.mul hsB).add hαB).const_mul (-v)).add (hcB.mul hfB)).sub ((hcB.mul hAB).mul hdsB)
    have hI₂T : I₂ 0 = -v * (uPlus.2 * uPlus.1 + a uPlus.2) + uPlus.2 * f uPlus := by
      have h := tendsto_nhds_unique (hlim2T.congr fun ξ ↦ hI₂_const ξ) tendsto_const_nhds
      linarith
    have hI₂B : I₂ 0 = -v * (uMinus.2 * uMinus.1 + a uMinus.2) + uMinus.2 * f uMinus := by
      have h := tendsto_nhds_unique (hlim2B.congr fun ξ ↦ hI₂_const ξ) tendsto_const_nhds
      linarith
    have hRH : IsRankineHugoniot f a uMinus uPlus v := ⟨by linarith, by linarith⟩
    have hP := ((rankineHugoniot_iff_of_c_ne f a hc v).mp hRH).2
    have hI₁_eq_vd1 : ∀ ξ : ℝ, I₁ ξ = v * d₁ := fun ξ ↦ by
      rw [hI₁_const ξ, hI₁_val, hP]
      ring
    have hI₂_eq_vd2 : I₂ 0 = v * d₂ := by
      rw [hI₂T, hP]
      simp only [d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
      field_simp [hne]; ring
    have hα_eq : ∀ ξ : ℝ, α ξ = d₁ * c ξ - d₂ := fun ξ ↦ by
      have h := hI₂_const ξ
      rw [hI₂_eq, hI₁_eq_vd1, hI₂_eq_vd2] at h
      exact mul_left_cancel₀ hv (by linarith)
    have hdα : ∀ ξ : ℝ, deriv α ξ = d₁ * deriv c ξ := fun ξ ↦ by
      have hc_diff : DifferentiableAt ℝ c ξ := (hc1.differentiable one_ne_zero) ξ
      have hd : HasDerivAt (fun r ↦ d₁ * c r - d₂) (d₁ * deriv c ξ) ξ :=
        (hc_diff.hasDerivAt.const_mul d₁).sub_const d₂
      rw [show α = fun r ↦ d₁ * c r - d₂ from funext hα_eq]
      exact hd.deriv
    refine ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · have h := hI₁_eq_vd1 ξ
      dsimp only [I₁] at h
      linarith
    · have h3 := hode3 ξ
      rw [hα_eq ξ, hdα ξ] at h3
      have hvd1 : v * d₁ ≠ 0 := mul_ne_zero hv hd1
      rw [eq_inv_mul_iff_mul_eq₀ hvd1]
      linarith
  · rintro ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, hode1, hode2⟩
    let α : ℝ → ℝ := fun ξ ↦ d₁ * c ξ - d₂
    have hα : ContDiff ℝ 1 α := ((contDiff_const (c := d₁)).mul hc1).sub contDiff_const
    have hαB : Tendsto α atBot (𝓝 (a uMinus.2)) := by
      simpa [α, hd2_minus] using (hcB.const_mul d₁).sub_const d₂
    have hαT : Tendsto α atTop (𝓝 (a uPlus.2)) := by
      simpa [α, hd2_plus] using (hcT.const_mul d₁).sub_const d₂
    obtain ⟨hdsT, _⟩ := tendsto_deriv_and_eq_of_ode hf hA hs hmem huP hsT hcT hode1
    obtain ⟨hdsB, _⟩ := tendsto_deriv_and_eq_of_ode_atBot hf hA hs hmem huM hsB hcB hode1
    refine ⟨s, c, α, hs, hc1, hα, hmem, hsB, hsT, hcB, hcT, hαB, hαT, hdsB, hdsT, ?_, ?_, ?_⟩
    · intro ξ
      have heq : (fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r) =
          fun _ ↦ v * d₁ := funext fun r ↦ by linarith [hode1 r]
      rw [heq]
      exact hasDerivAt_const ξ (v * d₁)
    · intro ξ
      have heq : (fun r ↦ -v * (c r * s r + α r) + c r * f (s r, c r) -
          c r * A (s r, c r) * deriv s r) = fun _ ↦ v * d₂ := funext fun r ↦ by
        have h1 : A (s r, c r) * deriv s r = f (s r, c r) - v * (s r + d₁) := hode1 r
        dsimp only [α]
        calc -v * (c r * s r + (d₁ * c r - d₂)) + c r * f (s r, c r) -
              c r * A (s r, c r) * deriv s r
            = -v * (c r * s r + (d₁ * c r - d₂)) + c r * f (s r, c r) -
                c r * (A (s r, c r) * deriv s r) := by ring
          _ = -v * (c r * s r + (d₁ * c r - d₂)) + c r * f (s r, c r) -
                c r * (f (s r, c r) - v * (s r + d₁)) := by rw [h1]
          _ = v * d₂ := by ring
      rw [heq]
      exact hasDerivAt_const ξ (v * d₂)
    · intro ξ
      have hc_diff : DifferentiableAt ℝ c ξ := (hc1.differentiable one_ne_zero) ξ
      have hdα : deriv α ξ = d₁ * deriv c ξ :=
        ((hc_diff.hasDerivAt.const_mul d₁).sub_const d₂).deriv
      rw [hdα]
      have h2 := hode2 ξ
      have hvd1 : v * d₁ ≠ 0 := mul_ne_zero hv hd1
      have hmul : v * d₁ * (κ * deriv c ξ) = d₁ * c ξ - d₂ - a (c ξ) := by
        rw [h2, mul_inv_cancel_left₀ hvd1]
      dsimp only [α]
      linarith

/-- Exact equivalence between the capillary-diffusion PDE traveling-wave problem
`\eqref{eq:main_system_smooth_cap_diff}` and the planar ODE `\eqref{eq:dyn_sys_cap_diff}`. -/
theorem travelingWave_pde_to_ode_diff {f : ℝ × ℝ → ℝ} (hf : FractionalFlowAssumptions f)
    {a : ℝ → ℝ} (ha : AdsorptionAssumptions a) {A : ℝ × ℝ → ℝ} (hA : CapillaryAssumptions A)
    {uMinus uPlus : ℝ × ℝ} (huM : uMinus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (huP : uPlus ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hc : uMinus.2 ≠ uPlus.2) {v κ : ℝ} (hκ : κ ≠ 0) :
    IsTravelingWaveDiff f a A uMinus uPlus v κ ↔
      IsTravelingWaveODEDiff f a A uMinus uPlus v κ := by
  set d₁ := adsorptionChordSlope a uMinus.2 uPlus.2
  set d₂ := adsorptionIntercept a uMinus.2 uPlus.2
  have hne : uMinus.2 - uPlus.2 ≠ 0 := sub_ne_zero.mpr hc
  have hd2_minus : d₁ * uMinus.2 - d₂ = a uMinus.2 := by
    simp only [d₁, d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
    field_simp [hne]; ring
  have hd2_plus : d₁ * uPlus.2 - d₂ = a uPlus.2 := by
    simp only [d₁, d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
    field_simp [hne]; ring
  constructor
  · rintro ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, hdsB, hdsT, hdcB, hdcT, hode1, hode2⟩
    set I₁ : ℝ → ℝ := fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r
    have hI₁_const : ∀ ξ : ℝ, I₁ ξ = I₁ 0 := eq_const_of_hasDerivAt_zero hode1
    have hγT : Tendsto (fun r ↦ (s r, c r)) atTop (𝓝 uPlus) := hsT.prodMk_nhds hcT
    have hfT : Tendsto (fun r ↦ f (s r, c r)) atTop (𝓝 (f uPlus)) :=
      (hf.1.continuousOn.continuousWithinAt huP).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγT, Eventually.of_forall hmem⟩)
    have hAT : Tendsto (fun r ↦ A (s r, c r)) atTop (𝓝 (A uPlus)) :=
      (hA.1.continuousOn.continuousWithinAt huP).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγT, Eventually.of_forall hmem⟩)
    have hlim1 : Tendsto I₁ atTop (𝓝 (-v * uPlus.1 + f uPlus - A uPlus * 0)) :=
      ((hsT.const_mul (-v)).add hfT).sub (hAT.mul hdsT)
    have hI₁_val : I₁ 0 = -v * uPlus.1 + f uPlus := by
      have h := tendsto_nhds_unique (hlim1.congr fun ξ ↦ hI₁_const ξ) tendsto_const_nhds
      linarith
    have hγB : Tendsto (fun r ↦ (s r, c r)) atBot (𝓝 uMinus) := hsB.prodMk_nhds hcB
    have hfB : Tendsto (fun r ↦ f (s r, c r)) atBot (𝓝 (f uMinus)) :=
      (hf.1.continuousOn.continuousWithinAt huM).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγB, Eventually.of_forall hmem⟩)
    have hAB : Tendsto (fun r ↦ A (s r, c r)) atBot (𝓝 (A uMinus)) :=
      (hA.1.continuousOn.continuousWithinAt huM).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγB, Eventually.of_forall hmem⟩)
    have hlim1B : Tendsto I₁ atBot (𝓝 (-v * uMinus.1 + f uMinus - A uMinus * 0)) :=
      ((hsB.const_mul (-v)).add hfB).sub (hAB.mul hdsB)
    have hI₁_valB : I₁ 0 = -v * uMinus.1 + f uMinus := by
      have h := tendsto_nhds_unique (hlim1B.congr fun ξ ↦ hI₁_const ξ) tendsto_const_nhds
      linarith
    set I₂ : ℝ → ℝ := fun r ↦
      -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
        c r * A (s r, c r) * deriv s r - κ * deriv c r
    have hI₂_const : ∀ ξ : ℝ, I₂ ξ = I₂ 0 := eq_const_of_hasDerivAt_zero hode2
    have hI₂_eq : ∀ ξ : ℝ, I₂ ξ = c ξ * I₁ ξ - v * a (c ξ) - κ * deriv c ξ := fun ξ ↦ by
      simp only [I₁, I₂]; ring
    have haT : Tendsto (fun r ↦ a (c r)) atTop (𝓝 (a uPlus.2)) :=
      (ha.1.continuousOn.continuousWithinAt huP.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcT, Eventually.of_forall fun ξ ↦ (hmem ξ).2⟩)
    have haB : Tendsto (fun r ↦ a (c r)) atBot (𝓝 (a uMinus.2)) :=
      (ha.1.continuousOn.continuousWithinAt huM.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcB, Eventually.of_forall fun ξ ↦ (hmem ξ).2⟩)
    have hlim2T : Tendsto I₂ atTop (𝓝 (-v * (uPlus.2 * uPlus.1 + a uPlus.2) +
        uPlus.2 * f uPlus - uPlus.2 * A uPlus * 0 - κ * 0)) :=
      (((((hcT.mul hsT).add haT).const_mul (-v)).add (hcT.mul hfT)).sub
        ((hcT.mul hAT).mul hdsT)).sub (hdcT.const_mul κ)
    have hlim2B : Tendsto I₂ atBot (𝓝 (-v * (uMinus.2 * uMinus.1 + a uMinus.2) +
        uMinus.2 * f uMinus - uMinus.2 * A uMinus * 0 - κ * 0)) :=
      (((((hcB.mul hsB).add haB).const_mul (-v)).add (hcB.mul hfB)).sub
        ((hcB.mul hAB).mul hdsB)).sub (hdcB.const_mul κ)
    have hI₂T : I₂ 0 = -v * (uPlus.2 * uPlus.1 + a uPlus.2) + uPlus.2 * f uPlus := by
      have h := tendsto_nhds_unique (hlim2T.congr fun ξ ↦ hI₂_const ξ) tendsto_const_nhds
      linarith
    have hI₂B : I₂ 0 = -v * (uMinus.2 * uMinus.1 + a uMinus.2) + uMinus.2 * f uMinus := by
      have h := tendsto_nhds_unique (hlim2B.congr fun ξ ↦ hI₂_const ξ) tendsto_const_nhds
      linarith
    have hRH : IsRankineHugoniot f a uMinus uPlus v := ⟨by linarith, by linarith⟩
    have hP := ((rankineHugoniot_iff_of_c_ne f a hc v).mp hRH).2
    have hI₁_eq_vd1 : ∀ ξ : ℝ, I₁ ξ = v * d₁ := fun ξ ↦ by
      rw [hI₁_const ξ, hI₁_val, hP]
      ring
    have hI₂_eq_vd2 : I₂ 0 = v * d₂ := by
      rw [hI₂T, hP]
      simp only [d₂, adsorptionChordSlope_apply, adsorptionIntercept_apply]
      field_simp [hne]; ring
    refine ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
    · have h := hI₁_eq_vd1 ξ
      dsimp only [I₁] at h
      linarith
    · have h := hI₂_const ξ
      rw [hI₂_eq, hI₁_eq_vd1, hI₂_eq_vd2] at h
      linarith
  · rintro ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, hode1, hode2⟩
    obtain ⟨hdsT, _⟩ := tendsto_deriv_and_eq_of_ode hf hA hs hmem huP hsT hcT hode1
    obtain ⟨hdsB, _⟩ := tendsto_deriv_and_eq_of_ode_atBot hf hA hs hmem huM hsB hcB hode1
    have haT : Tendsto (fun r ↦ a (c r)) atTop (𝓝 (a uPlus.2)) :=
      (ha.1.continuousOn.continuousWithinAt huP.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcT, Eventually.of_forall fun ξ ↦ (hmem ξ).2⟩)
    have haB : Tendsto (fun r ↦ a (c r)) atBot (𝓝 (a uMinus.2)) :=
      (ha.1.continuousOn.continuousWithinAt huM.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcB, Eventually.of_forall fun ξ ↦ (hmem ξ).2⟩)
    have hdcT : Tendsto (deriv c) atTop (𝓝 0) := by
      have hdc_eq : deriv c = fun r ↦ κ⁻¹ * (v * (d₁ * c r - d₂ - a (c r))) := funext fun r ↦ by
        rw [← hode2 r, inv_mul_cancel_left₀ hκ]
      rw [hdc_eq]
      have hlim : Tendsto (fun r ↦ κ⁻¹ * (v * (d₁ * c r - d₂ - a (c r)))) atTop
          (𝓝 (κ⁻¹ * (v * (d₁ * uPlus.2 - d₂ - a uPlus.2)))) :=
        (((hcT.const_mul d₁).sub_const d₂).sub haT).const_mul v |>.const_mul κ⁻¹
      simpa [hd2_plus] using hlim
    have hdcB : Tendsto (deriv c) atBot (𝓝 0) := by
      have hdc_eq : deriv c = fun r ↦ κ⁻¹ * (v * (d₁ * c r - d₂ - a (c r))) := funext fun r ↦ by
        rw [← hode2 r, inv_mul_cancel_left₀ hκ]
      rw [hdc_eq]
      have hlim : Tendsto (fun r ↦ κ⁻¹ * (v * (d₁ * c r - d₂ - a (c r)))) atBot
          (𝓝 (κ⁻¹ * (v * (d₁ * uMinus.2 - d₂ - a uMinus.2)))) :=
        (((hcB.const_mul d₁).sub_const d₂).sub haB).const_mul v |>.const_mul κ⁻¹
      simpa [hd2_minus] using hlim
    refine ⟨s, c, hs, hc1, hmem, hsB, hsT, hcB, hcT, hdsB, hdsT, hdcB, hdcT, ?_, ?_⟩
    · intro ξ
      have heq : (fun r ↦ -v * s r + f (s r, c r) - A (s r, c r) * deriv s r) =
          fun _ ↦ v * d₁ := funext fun r ↦ by linarith [hode1 r]
      rw [heq]
      exact hasDerivAt_const ξ (v * d₁)
    · intro ξ
      have heq : (fun r ↦ -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
          c r * A (s r, c r) * deriv s r - κ * deriv c r) = fun _ ↦ v * d₂ := funext fun r ↦ by
        have h1 : A (s r, c r) * deriv s r = f (s r, c r) - v * (s r + d₁) := hode1 r
        have h2 : κ * deriv c r = v * (d₁ * c r - d₂ - a (c r)) := hode2 r
        calc -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
              c r * A (s r, c r) * deriv s r - κ * deriv c r
            = -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
                c r * (A (s r, c r) * deriv s r) - κ * deriv c r := by ring
          _ = -v * (c r * s r + a (c r)) + c r * f (s r, c r) -
                c r * (f (s r, c r) - v * (s r + d₁)) - v * (d₁ * c r - d₂ - a (c r)) := by
              rw [h1, h2]
          _ = v * d₂ := by ring
      rw [heq]
      exact hasDerivAt_const ξ (v * d₂)

/-- Vanishing-viscosity convergence: as `ε_c → 0⁺`, the rescaled traveling wave
`ξ = ε_c⁻¹ (x - v t)` converges pointwise off the shock `x = v t` to the Riemann shock `u⁻, u⁺`. -/
theorem tendsto_vanishingViscosity_of_travelingWave {s c : ℝ → ℝ} {uMinus uPlus : ℝ × ℝ}
    (hsB : Tendsto s atBot (𝓝 uMinus.1)) (hsT : Tendsto s atTop (𝓝 uPlus.1))
    (hcB : Tendsto c atBot (𝓝 uMinus.2)) (hcT : Tendsto c atTop (𝓝 uPlus.2))
    (v x t : ℝ) :
    (x < v * t → Tendsto (fun ε : ℝ ↦ (s (ε⁻¹ * (x - v * t)), c (ε⁻¹ * (x - v * t))))
      (𝓝[>] 0) (𝓝 uMinus)) ∧
    (v * t < x → Tendsto (fun ε : ℝ ↦ (s (ε⁻¹ * (x - v * t)), c (ε⁻¹ * (x - v * t))))
      (𝓝[>] 0) (𝓝 uPlus)) := by
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have harg : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (x - v * t)) (𝓝[>] 0) atBot := by
      rw [show (fun ε : ℝ ↦ ε⁻¹ * (x - v * t)) = fun ε ↦ -(ε⁻¹ * (v * t - x)) by
        funext ε; ring]
      exact tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero.atTop_mul_const (sub_pos.mpr hlt))
    exact (hsB.prodMk_nhds hcB).comp harg
  · have harg : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (x - v * t)) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_mul_const (sub_pos.mpr hgt)
    exact (hsT.prodMk_nhds hcT).comp harg

end TravelingWaves

end Papers.arxiv_2111_15001
