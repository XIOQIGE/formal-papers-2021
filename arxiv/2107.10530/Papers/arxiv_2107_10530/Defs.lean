module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Foundations for Diffusion-Convection-Reaction Equations with Sign-Changing Diffusivity

This module defines the standing hypotheses `(f)`, `(D)`, `(g)`, weak/classical/sharp
traveling-wave and wavefront predicates, growth conditions at `γ`, plateau stretchings,
difference quotients, and the singular first-order reduction problems `(3.4)` and `(3.5)` for
Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`, Sections 1–3).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10530`.

* **Standing assumptions**: `IsConvectionFlux`, `IsSignChangingDiffusivity`,
  `IsBistableReaction`, `IsSignChangingBistableSystem`.
* **Traveling waves and wavefronts**: `diffusivityPrimitive`, `IsTravelingWave`,
  `IsGlobalTW`, `IsClassicalTWOn`, `IsSharpTWAt`, `IsClassicalTWAt`, `IsWavefront`,
  `admissibleSpeedSet`, `IsSemiWavefrontToOne`, `IsSemiWavefrontToZero`,
  `IsSemiWavefrontFromOne`, `IsSemiWavefrontFromZero`.
* **Growth, stretching, and difference quotients**: `diffQuotient`, `IsSublinearAtGamma`,
  `IsIntegrableSteepAtGamma`, `stretchProfile`, `IsUniqueUpToShift`,
  `IsUniqueUpToShiftAndStretch`.
* **First-order problems**: `reflFun`, `negReflFun`, `reflPt`, `IsFirstOrderRedSol`,
  `IsFirstOrderRedSolPrime`.

## Source correspondence

* `BCM3_21_07_21.tex` (`arXiv:2107.10530v1`):
  - Section 1 (`(f)`, `(D)`, `(g)`, `(1.3)`): `IsConvectionFlux`, `IsSignChangingDiffusivity`,
    `IsBistableReaction`, `IsSignChangingBistableSystem`, `IsWavefront`.
  - Section 2 (``, `(2.1)`–`(2.3)`, `(2.5)`): `IsTravelingWave`, `IsGlobalTW`,
    `IsClassicalTWOn`, `IsSharpTWAt`, `IsClassicalTWAt`, `admissibleSpeedSet`, `diffQuotient`,
    `IsSublinearAtGamma`, `IsIntegrableSteepAtGamma`, `stretchProfile`, `IsUniqueUpToShift`,
    `IsUniqueUpToShiftAndStretch`.
  - Section 3 (``, ``): `IsFirstOrderRedSol`,
    `IsFirstOrderRedSolPrime`.
  - Section 4 (``): `reflFun`, `negReflFun`, `reflPt`.

## Formalization notes

None for the definitions; see `Papers/arxiv_2107_10530/README.md` (`## Formalization Notes`) for
downstream statement discrepancies and standard formalization conventions. Note that
`IsTravelingWave` includes the standard PDE regularity requirement that `ρ ↦ ∫₀^ρ D` composed with
`φ` is locally absolutely continuous with weak/a.e. derivative `D(φ) φ'` (matching the weak
divergence formulation `(D(ρ)ρ_x)_x = (∫^ρ D)_{xx}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Standing Hypotheses `(f)`, `(D)`, `(g)` -/

section StandingHypotheses

/-- Standing assumption `(f)`: `f ∈ C¹([0, 1])` with `f(0) = 0`. -/
def IsConvectionFlux (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0

theorem isConvectionFlux_def (f : ℝ → ℝ) :
    IsConvectionFlux f = (ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0) := rfl

@[simp, grind =]
theorem isConvectionFlux_iff {f : ℝ → ℝ} :
    IsConvectionFlux f ↔ ContDiffOn ℝ 1 f (Icc 0 1) ∧ f 0 = 0 := Iff.rfl

theorem IsConvectionFlux.contDiffOn {f : ℝ → ℝ} (hf : IsConvectionFlux f) :
    ContDiffOn ℝ 1 f (Icc 0 1) := hf.1

theorem IsConvectionFlux.continuousOn {f : ℝ → ℝ} (hf : IsConvectionFlux f) :
    ContinuousOn f (Icc 0 1) := hf.1.continuousOn

theorem IsConvectionFlux.map_zero {f : ℝ → ℝ} (hf : IsConvectionFlux f) : f 0 = 0 := hf.2

theorem IsConvectionFlux.continuousOn_derivWithin {f : ℝ → ℝ} (hf : IsConvectionFlux f) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  hf.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

theorem IsConvectionFlux.hasDerivWithinAt {f : ℝ → ℝ} (hf : IsConvectionFlux f) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt f (derivWithin f (Icc 0 1) x) (Icc 0 1) x :=
  (hf.1.differentiableOn one_ne_zero x hx).hasDerivWithinAt

theorem IsConvectionFlux.hasDerivAt {f : ℝ → ℝ} (hf : IsConvectionFlux f) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (derivWithin f (Icc 0 1) x) x :=
  (hf.hasDerivWithinAt (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Standing assumption `(D)`: `α ∈ (0, 1)`, `D ∈ C¹([0, 1])`, `D > 0` on `(0, α)`, and
`D < 0` on `(α, 1)`. -/
def IsSignChangingDiffusivity (D : ℝ → ℝ) (α : ℝ) : Prop :=
  α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
    (∀ ρ ∈ Ioo (0 : ℝ) α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0)

theorem isSignChangingDiffusivity_def (D : ℝ → ℝ) (α : ℝ) :
    IsSignChangingDiffusivity D α = (α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0)) := rfl

@[simp, grind =]
theorem isSignChangingDiffusivity_iff {D : ℝ → ℝ} {α : ℝ} :
    IsSignChangingDiffusivity D α ↔ α ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) α, 0 < D ρ) ∧ (∀ ρ ∈ Ioo α 1, D ρ < 0) := Iff.rfl

theorem IsSignChangingDiffusivity.alpha_mem {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : α ∈ Ioo (0 : ℝ) 1 := hD.1

theorem IsSignChangingDiffusivity.alpha_pos {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : 0 < α := hD.1.1

theorem IsSignChangingDiffusivity.alpha_lt_one {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : α < 1 := hD.1.2

theorem IsSignChangingDiffusivity.contDiffOn {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : ContDiffOn ℝ 1 D (Icc 0 1) := hD.2.1

theorem IsSignChangingDiffusivity.continuousOn {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : ContinuousOn D (Icc 0 1) := hD.2.1.continuousOn

theorem IsSignChangingDiffusivity.pos_left {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) α) : 0 < D ρ :=
  hD.2.2.1 ρ hρ

theorem IsSignChangingDiffusivity.neg_right {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) {ρ : ℝ} (hρ : ρ ∈ Ioo α 1) : D ρ < 0 :=
  hD.2.2.2 ρ hρ

theorem IsSignChangingDiffusivity.apply_alpha {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : D α = 0 := by
  have hcont := hD.continuousOn.continuousAt (Icc_mem_nhds hD.alpha_pos hD.alpha_lt_one)
  have hle : 0 ≤ D α := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hD.alpha_pos) fun ρ hρ ↦ (hD.pos_left hρ).le)
  have hge : D α ≤ 0 := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT hD.alpha_lt_one) fun ρ hρ ↦ (hD.neg_right hρ).le)
  exact le_antisymm hge hle

theorem IsSignChangingDiffusivity.nonneg_zero {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : 0 ≤ D 0 := by
  have : (𝓝[Ioo (0 : ℝ) α] 0).NeBot := left_nhdsWithin_Ioo_neBot hD.alpha_pos
  have hcont := hD.continuousOn 0 (left_mem_Icc.mpr zero_le_one)
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono 0 (s := Ioo (0 : ℝ) α)
    fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hD.alpha_lt_one.le⟩)) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (hD.pos_left hρ).le

theorem IsSignChangingDiffusivity.nonpos_one {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : D 1 ≤ 0 := by
  have : (𝓝[Ioo α 1] 1).NeBot := right_nhdsWithin_Ioo_neBot hD.alpha_lt_one
  have hcont := hD.continuousOn 1 (right_mem_Icc.mpr zero_le_one)
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono 1 (s := Ioo α 1)
    fun _ hx ↦ ⟨hD.alpha_pos.le.trans hx.1.le, hx.2.le⟩)) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (hD.neg_right hρ).le

theorem IsSignChangingDiffusivity.deriv_alpha_nonpos {D : ℝ → ℝ} {α : ℝ}
    (hD : IsSignChangingDiffusivity D α) : deriv D α ≤ 0 := by
  have : (𝓝[Ioo α 1] α).NeBot := left_nhdsWithin_Ioo_neBot hD.alpha_lt_one
  have hd : HasDerivAt D (derivWithin D (Icc 0 1) α) α :=
    ((hD.contDiffOn.differentiableOn one_ne_zero α
      (Ioo_subset_Icc_self hD.alpha_mem)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hD.alpha_pos hD.alpha_lt_one)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  rw [hd.deriv]
  refine le_of_tendsto (hslope.mono_left (nhdsWithin_mono α fun _ (hx : _ ∈ Ioo α 1) ↦
    ne_of_gt hx.1)) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [slope_def_field, hD.apply_alpha, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hD.neg_right hρ).le (sub_pos.mpr hρ.1).le

/-- Standing assumption `(g)`: `γ ∈ (0, 1)`, `g ∈ C⁰([0, 1])`, `g < 0` on `(0, γ)`,
`g > 0` on `(γ, 1)`, and `g(0) = g(γ) = g(1) = 0`. -/
def IsBistableReaction (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  γ ∈ Ioo (0 : ℝ) 1 ∧ ContinuousOn g (Icc 0 1) ∧
    (∀ ρ ∈ Ioo (0 : ℝ) γ, g ρ < 0) ∧ (∀ ρ ∈ Ioo γ 1, 0 < g ρ) ∧
    g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0

theorem isBistableReaction_def (g : ℝ → ℝ) (γ : ℝ) :
    IsBistableReaction g γ = (γ ∈ Ioo (0 : ℝ) 1 ∧ ContinuousOn g (Icc 0 1) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) γ, g ρ < 0) ∧ (∀ ρ ∈ Ioo γ 1, 0 < g ρ) ∧
      g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0) := rfl

@[simp, grind =]
theorem isBistableReaction_iff {g : ℝ → ℝ} {γ : ℝ} :
    IsBistableReaction g γ ↔ γ ∈ Ioo (0 : ℝ) 1 ∧ ContinuousOn g (Icc 0 1) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) γ, g ρ < 0) ∧ (∀ ρ ∈ Ioo γ 1, 0 < g ρ) ∧
      g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0 := Iff.rfl

theorem IsBistableReaction.gamma_mem {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    γ ∈ Ioo (0 : ℝ) 1 := hg.1

theorem IsBistableReaction.gamma_pos {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    0 < γ := hg.1.1

theorem IsBistableReaction.gamma_lt_one {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    γ < 1 := hg.1.2

theorem IsBistableReaction.continuousOn {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    ContinuousOn g (Icc 0 1) := hg.2.1

theorem IsBistableReaction.neg_left {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) γ) : g ρ < 0 := hg.2.2.1 ρ hρ

theorem IsBistableReaction.pos_right {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo γ 1) : 0 < g ρ := hg.2.2.2.1 ρ hρ

theorem IsBistableReaction.map_zero {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    g 0 = 0 := hg.2.2.2.2.1

theorem IsBistableReaction.map_gamma {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    g γ = 0 := hg.2.2.2.2.2.1

theorem IsBistableReaction.map_one {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ) :
    g 1 = 0 := hg.2.2.2.2.2.2

theorem IsBistableReaction.eq_zero_iff {g : ℝ → ℝ} {γ : ℝ} (hg : IsBistableReaction g γ)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) : g ρ = 0 ↔ ρ = 0 ∨ ρ = γ ∨ ρ = 1 := by
  constructor
  · intro h0
    rcases lt_trichotomy ρ γ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hρ.1 with rfl | hpos
      · exact Or.inl rfl
      · exact absurd h0 (hg.neg_left ⟨hpos, hlt⟩).ne
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hρ.2 with rfl | hlt1
      · exact Or.inr (Or.inr rfl)
      · exact absurd h0 (hg.pos_right ⟨hgt, hlt1⟩).ne'
  · rintro (rfl | rfl | rfl) <;> simp [hg.map_zero, hg.map_gamma, hg.map_one]

/-- Combined standing assumptions `(f)`, `(D)`, `(g)` for the diffusion-convection-reaction
equation `ρ_t + f(ρ)_x = (D(ρ) ρ_x)_x + g(ρ)` on `[0, 1]`. -/
def IsSignChangingBistableSystem (f D g : ℝ → ℝ) (α γ : ℝ) : Prop :=
  IsConvectionFlux f ∧ IsSignChangingDiffusivity D α ∧ IsBistableReaction g γ

theorem isSignChangingBistableSystem_def (f D g : ℝ → ℝ) (α γ : ℝ) :
    IsSignChangingBistableSystem f D g α γ =
      (IsConvectionFlux f ∧ IsSignChangingDiffusivity D α ∧ IsBistableReaction g γ) := rfl

@[simp, grind =]
theorem isSignChangingBistableSystem_iff {f D g : ℝ → ℝ} {α γ : ℝ} :
    IsSignChangingBistableSystem f D g α γ ↔
      IsConvectionFlux f ∧ IsSignChangingDiffusivity D α ∧ IsBistableReaction g γ := Iff.rfl

theorem IsSignChangingBistableSystem.convection {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : IsConvectionFlux f := hs.1

theorem IsSignChangingBistableSystem.diffusivity {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : IsSignChangingDiffusivity D α := hs.2.1

theorem IsSignChangingBistableSystem.reaction {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : IsBistableReaction g γ := hs.2.2

end StandingHypotheses

/-! ### 2. Traveling Waves, Classical/Sharp Profiles, Wavefronts, and Stretchings -/

section TravelingWaves

/-- Canonical primitive `A(ρ) = ∫₀^ρ D(s) ds` of the diffusivity `D`. -/
def diffusivityPrimitive (D : ℝ → ℝ) (ρ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ρ, D s

theorem diffusivityPrimitive_def (D : ℝ → ℝ) :
    diffusivityPrimitive D = fun ρ ↦ ∫ s in (0 : ℝ)..ρ, D s := rfl

@[simp, grind =]
theorem diffusivityPrimitive_apply (D : ℝ → ℝ) (ρ : ℝ) :
    diffusivityPrimitive D ρ = ∫ s in (0 : ℝ)..ρ, D s := rfl

theorem diffusivityPrimitive_hasDerivAt {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (diffusivityPrimitive D) (D ρ) ρ := by
  have hint : IntervalIntegrable D volume 0 ρ :=
    (hD.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
      (Ioo_subset_Icc_self hρ))).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hD.mono Ioo_subset_Icc_self) ρ hρ)
    (hD.continuousAt (Icc_mem_nhds hρ.1 hρ.2))

theorem diffusivityPrimitive_hasDerivWithinAt {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1))
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (diffusivityPrimitive D) (D ρ) (Icc 0 1) ρ := by
  have : Fact (ρ ∈ Icc (0 : ℝ) 1) := ⟨hρ⟩
  have hint : IntervalIntegrable D volume 0 ρ :=
    (hD.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hρ)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hD.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ρ)
    (hD.continuousWithinAt hρ)

/-- **Traveling-wave solution (Definition 2.1)**: on an open interval `I ⊆ ℝ`, `φ` is continuous
on `I` with values in `[0, 1]`, differentiable a.e. on `I`, `D(φ) φ'` is locally integrable on `I`
and represents the weak derivative of `A(φ)` (`A(ρ) = ∫₀^ρ D`), and for every smooth compactly
supported test function `ψ ∈ C_c^∞(I)`,
`∫_I ((D(φ) φ' - f(φ) + c φ) ψ' - g(φ) ψ) = 0`. -/
def IsTravelingWave (f D g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsOpen I ∧ ContinuousOn φ I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1) ∧
    (∀ᵐ ξ ∂(volume.restrict I), DifferentiableAt ℝ φ ξ) ∧
    LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) I volume ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≤ b → Icc a b ⊆ I →
      diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) =
        ∫ ξ in a..b, D (φ ξ) * deriv φ ξ) ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
      ∫ ξ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ - g (φ ξ) * ψ ξ) = 0

theorem isTravelingWave_def (f D g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsTravelingWave f D g I c φ =
      (IsOpen I ∧ ContinuousOn φ I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ ξ ∂(volume.restrict I), DifferentiableAt ℝ φ ξ) ∧
        LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) I volume ∧
        (∀ a ∈ I, ∀ b ∈ I, a ≤ b → Icc a b ⊆ I →
          diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) =
            ∫ ξ in a..b, D (φ ξ) * deriv φ ξ) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
          ∫ ξ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
            g (φ ξ) * ψ ξ) = 0) := rfl

@[simp, grind =]
theorem isTravelingWave_iff {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsTravelingWave f D g I c φ ↔
      IsOpen I ∧ ContinuousOn φ I ∧ (∀ ξ ∈ I, φ ξ ∈ Icc (0 : ℝ) 1) ∧
        (∀ᵐ ξ ∂(volume.restrict I), DifferentiableAt ℝ φ ξ) ∧
        LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) I volume ∧
        (∀ a ∈ I, ∀ b ∈ I, a ≤ b → Icc a b ⊆ I →
          diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) =
            ∫ ξ in a..b, D (φ ξ) * deriv φ ξ) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ I →
          ∫ ξ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ -
            g (φ ξ) * ψ ξ) = 0 := Iff.rfl

theorem IsTravelingWave.isOpen {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) : IsOpen I := h.1

theorem IsTravelingWave.continuousOn {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) : ContinuousOn φ I := h.2.1

theorem IsTravelingWave.mem_Icc {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) {ξ : ℝ} (hξ : ξ ∈ I) : φ ξ ∈ Icc (0 : ℝ) 1 := h.2.2.1 ξ hξ

theorem IsTravelingWave.ae_differentiableAt {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) : ∀ᵐ ξ ∂(volume.restrict I), DifferentiableAt ℝ φ ξ :=
  h.2.2.2.1

theorem IsTravelingWave.locallyIntegrableOn {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) :
    LocallyIntegrableOn (fun ξ ↦ D (φ ξ) * deriv φ ξ) I volume := h.2.2.2.2.1

theorem IsTravelingWave.primitive_sub_eq {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hsub : Icc a b ⊆ I) :
    diffusivityPrimitive D (φ b) - diffusivityPrimitive D (φ a) =
      ∫ ξ in a..b, D (φ ξ) * deriv φ ξ := h.2.2.2.2.2.1 a ha b hb hab hsub

theorem IsTravelingWave.weak_eq {f D g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ I) :
    ∫ ξ, ((D (φ ξ) * deriv φ ξ - f (φ ξ) + c * φ ξ) * deriv ψ ξ - g (φ ξ) * ψ ξ) = 0 :=
  h.2.2.2.2.2.2 ψ hψ hcs hsupp

theorem IsTravelingWave.mono {f D g : ℝ → ℝ} {I J : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWave f D g I c φ) (hJ : IsOpen J) (hJI : J ⊆ I) :
    IsTravelingWave f D g J c φ :=
  ⟨hJ, h.continuousOn.mono hJI, fun _ hξ ↦ h.mem_Icc (hJI hξ),
    ae_restrict_of_ae_restrict_of_subset hJI h.ae_differentiableAt,
    h.locallyIntegrableOn.mono_set hJI,
    fun _ ha _ hb hab hsub ↦ h.primitive_sub_eq (hJI ha) (hJI hb) hab (hsub.trans hJI),
    fun _ hψ hcs hsupp ↦ h.weak_eq hψ hcs (hsupp.trans hJI)⟩

/-- A traveling wave is **global** if `I = Set.univ`. -/
def IsGlobalTW (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g univ c φ

theorem isGlobalTW_def (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsGlobalTW f D g c φ = IsTravelingWave f D g univ c φ := rfl

@[simp, grind =]
theorem isGlobalTW_iff {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsGlobalTW f D g c φ ↔ IsTravelingWave f D g univ c φ := Iff.rfl

/-- A traveling wave on `J` is **classical** on `J` if `φ` is differentiable on `J`,
`D(φ) φ'` is locally absolutely continuous on `J` (`∫_a^b (D(φ)φ')' = D(φ b)φ'(b) - D(φ a)φ'(a)`),
and `(D(φ) φ')' + (c - h(φ)) φ' + g(φ) = 0` holds a.e. on `J`. -/
def IsClassicalTWOn (f D g : ℝ → ℝ) (J : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g J c φ ∧ (∀ ξ ∈ J, DifferentiableAt ℝ φ ξ) ∧
    (∀ a ∈ J, ∀ b ∈ J, a ≤ b → Icc a b ⊆ J →
      (D (φ b) * deriv φ b - D (φ a) * deriv φ a =
        ∫ ξ in a..b, deriv (fun s ↦ D (φ s) * deriv φ s) ξ) ∧
      IntervalIntegrable (fun ξ ↦ deriv (fun s ↦ D (φ s) * deriv φ s) ξ) volume a b) ∧
    ∀ᵐ ξ ∂(volume.restrict J),
      deriv (fun s ↦ D (φ s) * deriv φ s) ξ +
        (c - derivWithin f (Icc 0 1) (φ ξ)) * deriv φ ξ + g (φ ξ) = 0

/-- A traveling wave is **sharp at level `ℓ`** if there exists `ξ_ℓ ∈ I` with `φ(ξ_ℓ) = ℓ`
such that `φ` is classical on `I \ {ξ_ℓ}` and not differentiable at `ξ_ℓ`. -/
def IsSharpTWAt (f D g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ ξ₀ ∈ I, φ ξ₀ = ℓ ∧ IsClassicalTWOn f D g (I \ {ξ₀}) c φ ∧ ¬ DifferentiableAt ℝ φ ξ₀

/-- A traveling wave is **classical at level `ℓ`** if at every `ξ_ℓ ∈ I` with `φ(ξ_ℓ) = ℓ`,
it is classical on an open neighborhood of `ξ_ℓ` inside `I`. -/
def IsClassicalTWAt (f D g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ ξ₀ ∈ I, φ ξ₀ = ℓ → ∃ U, IsOpen U ∧ ξ₀ ∈ U ∧ U ⊆ I ∧ IsClassicalTWOn f D g U c φ

/-- **Wavefront** satisfying `(1.3)`: global traveling-wave solution on `ℝ` whose profile `φ` is
monotone non-increasing (`Antitone`) with `φ(-∞) = 1` and `φ(+∞) = 0`. -/
def IsWavefront (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsGlobalTW f D g c φ ∧ Antitone φ ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)

theorem isWavefront_def (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsWavefront f D g c φ =
      (IsGlobalTW f D g c φ ∧ Antitone φ ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isWavefront_iff {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront f D g c φ ↔
      IsGlobalTW f D g c φ ∧ Antitone φ ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) :=
  Iff.rfl

theorem IsWavefront.globalTW {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) : IsGlobalTW f D g c φ := h.1

theorem IsWavefront.continuous {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) : Continuous φ :=
  continuousOn_univ.mp h.1.continuousOn

theorem IsWavefront.antitone {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) : Antitone φ := h.2.1

theorem IsWavefront.tendsto_atBot {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) : Tendsto φ atBot (𝓝 1) := h.2.2.1

theorem IsWavefront.tendsto_atTop {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) : Tendsto φ atTop (𝓝 0) := h.2.2.2

theorem IsWavefront.range_subset_Icc {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) (ξ : ℝ) : φ ξ ∈ Icc (0 : ℝ) 1 := h.1.mem_Icc (mem_univ ξ)

theorem IsWavefront.translate {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (h : IsWavefront f D g c φ) (τ : ℝ) : IsWavefront f D g c (fun ξ ↦ φ (ξ + τ)) := by
  refine ⟨⟨isOpen_univ, (h.continuous.comp (continuous_id.add continuous_const)).continuousOn,
    fun ξ _ ↦ h.1.mem_Icc (mem_univ (ξ + τ)), ?_, ?_, ?_, ?_⟩,
    fun a b hab ↦ h.antitone (add_le_add_left hab τ),
    h.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    h.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  · rw [Measure.restrict_univ]
    have hae := h.1.ae_differentiableAt
    rw [Measure.restrict_univ] at hae
    have hcomp : ∀ᵐ ξ ∂volume, DifferentiableAt ℝ φ (ξ + τ) :=
      (measurePreserving_add_right volume τ).quasiMeasurePreserving.ae hae
    filter_upwards [hcomp] with ξ hξ
    exact hξ.comp ξ ((differentiableAt_id).add_const τ)
  · have hloc : LocallyIntegrable (fun ξ ↦ D (φ ξ) * deriv φ ξ) volume :=
      locallyIntegrableOn_univ.mp h.1.locallyIntegrableOn
    have heq : (fun ξ ↦ D (φ (ξ + τ)) * deriv (fun s ↦ φ (s + τ)) ξ) =
        (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∘ (Homeomorph.addRight τ) := by
      ext ξ; simp [deriv_comp_add_const]
    rw [locallyIntegrableOn_univ, heq, ← locallyIntegrable_map_homeomorph (Homeomorph.addRight τ)]
    simpa [(measurePreserving_add_right volume τ).map_eq] using hloc
  · intro a _ b _ hab _
    have heq : (fun ξ ↦ D (φ (ξ + τ)) * deriv (fun s ↦ φ (s + τ)) ξ) =
        fun ξ ↦ D (φ (ξ + τ)) * deriv φ (ξ + τ) := by
      ext ξ; rw [deriv_comp_add_const]
    rw [heq, intervalIntegral.integral_comp_add_right (fun s ↦ D (φ s) * deriv φ s) τ]
    exact h.1.primitive_sub_eq (mem_univ _) (mem_univ _) (add_le_add_left hab τ) (subset_univ _)
  · intro ψ hψ hcs _
    let ψ_s : ℝ → ℝ := fun y ↦ ψ (y - τ)
    have hψs : ContDiff ℝ ∞ ψ_s := hψ.comp (contDiff_id.sub contDiff_const)
    have hcss : HasCompactSupport ψ_s := hcs.comp_homeomorph (Homeomorph.subRight τ)
    have hweak := h.1.weak_eq hψs hcss (subset_univ _)
    have heq : ∀ ξ,
        ((D (φ (ξ + τ)) * deriv (fun s ↦ φ (s + τ)) ξ - f (φ (ξ + τ)) + c * φ (ξ + τ)) *
          deriv ψ ξ - g (φ (ξ + τ)) * ψ ξ) =
        ((D (φ (ξ + τ)) * deriv φ (ξ + τ) - f (φ (ξ + τ)) + c * φ (ξ + τ)) *
          deriv ψ_s (ξ + τ) - g (φ (ξ + τ)) * ψ_s (ξ + τ)) := by
      intro ξ
      rw [deriv_comp_add_const]
      have hdψ : deriv ψ_s (ξ + τ) = deriv ψ ξ := by
        simpa [ψ_s] using deriv_comp_sub_const ψ τ (ξ + τ)
      simp only [ψ_s, add_sub_cancel_right, hdψ]
    simp_rw [heq]
    rw [integral_add_right_eq_self
      (fun y ↦ (D (φ y) * deriv φ y - f (φ y) + c * φ y) * deriv ψ_s y - g (φ y) * ψ_s y) τ]
    exact hweak

/-- Set of admissible wavefront speeds `𝒥` for `(f, D, g)`. -/
def admissibleSpeedSet (f D g : ℝ → ℝ) : Set ℝ :=
  {c : ℝ | ∃ φ : ℝ → ℝ, IsWavefront f D g c φ}

theorem admissibleSpeedSet_def (f D g : ℝ → ℝ) :
    admissibleSpeedSet f D g = {c : ℝ | ∃ φ : ℝ → ℝ, IsWavefront f D g c φ} := rfl

@[simp, grind =]
theorem mem_admissibleSpeedSet {f D g : ℝ → ℝ} {c : ℝ} :
    c ∈ admissibleSpeedSet f D g ↔ ∃ φ : ℝ → ℝ, IsWavefront f D g c φ := Iff.rfl

/-- Semi-wavefront to `1` on `(a, ∞)`. -/
def IsSemiWavefrontToOne (f D g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g (Ioi a) c φ ∧ (AntitoneOn φ (Ioi a) ∨ MonotoneOn φ (Ioi a)) ∧
    (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atTop (𝓝 1)

/-- Semi-wavefront to `0` on `(a, ∞)`. -/
def IsSemiWavefrontToZero (f D g : ℝ → ℝ) (a c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g (Ioi a) c φ ∧ (AntitoneOn φ (Ioi a) ∨ MonotoneOn φ (Ioi a)) ∧
    (∃ ξ₁ ∈ Ioi a, ∃ ξ₂ ∈ Ioi a, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atTop (𝓝 0)

/-- Semi-wavefront from `1` on `(-∞, b)`. -/
def IsSemiWavefrontFromOne (f D g : ℝ → ℝ) (b c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g (Iio b) c φ ∧ (AntitoneOn φ (Iio b) ∨ MonotoneOn φ (Iio b)) ∧
    (∃ ξ₁ ∈ Iio b, ∃ ξ₂ ∈ Iio b, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 1)

/-- Semi-wavefront from `0` on `(-∞, b)`. -/
def IsSemiWavefrontFromZero (f D g : ℝ → ℝ) (b c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsTravelingWave f D g (Iio b) c φ ∧ (AntitoneOn φ (Iio b) ∨ MonotoneOn φ (Iio b)) ∧
    (∃ ξ₁ ∈ Iio b, ∃ ξ₂ ∈ Iio b, φ ξ₁ ≠ φ ξ₂) ∧ Tendsto φ atBot (𝓝 0)

/-! ### 3. Difference Quotients, Growth at `γ`, and Stretching Equivalence -/

/-- Difference quotient `δ(F, φ₀)(φ) = (F φ - F φ₀) / (φ - φ₀)`. -/
def diffQuotient (F : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ :=
  (F φ - F φ₀) / (φ - φ₀)

theorem diffQuotient_def (F : ℝ → ℝ) (φ₀ : ℝ) :
    diffQuotient F φ₀ = fun φ ↦ (F φ - F φ₀) / (φ - φ₀) := rfl

@[simp, grind =]
theorem diffQuotient_apply (F : ℝ → ℝ) (φ₀ φ : ℝ) :
    diffQuotient F φ₀ φ = (F φ - F φ₀) / (φ - φ₀) := rfl

theorem diffQuotient_eq_slope (F : ℝ → ℝ) (φ₀ φ : ℝ) :
    diffQuotient F φ₀ φ = slope F φ₀ φ := by
  simp [diffQuotient_apply, slope_def_field]

/-- Growth condition `(2.2)` at `γ`: `|g φ| ≤ L |φ - γ|` in a left- or right-neighborhood of `γ`. -/
def IsSublinearAtGamma (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ L > 0, ∃ δ > 0, (∀ φ ∈ Ioc (γ - δ) γ, |g φ| ≤ L * |φ - γ|) ∨
    (∀ φ ∈ Ico γ (γ + δ), |g φ| ≤ L * |φ - γ|)

theorem isSublinearAtGamma_def (g : ℝ → ℝ) (γ : ℝ) :
    IsSublinearAtGamma g γ = (∃ L > 0, ∃ δ > 0,
      (∀ φ ∈ Ioc (γ - δ) γ, |g φ| ≤ L * |φ - γ|) ∨
      (∀ φ ∈ Ico γ (γ + δ), |g φ| ≤ L * |φ - γ|)) := rfl

@[simp, grind =]
theorem isSublinearAtGamma_iff {g : ℝ → ℝ} {γ : ℝ} :
    IsSublinearAtGamma g γ ↔ ∃ L > 0, ∃ δ > 0,
      (∀ φ ∈ Ioc (γ - δ) γ, |g φ| ≤ L * |φ - γ|) ∨
      (∀ φ ∈ Ico γ (γ + δ), |g φ| ≤ L * |φ - γ|) := Iff.rfl

/-- Steepness / integrability condition `(2.3)` at `γ`: there exist `L > 0`, `τ ∈ (0, 1)`,
and `δ > 0` such that `|g φ| ≥ L |φ - γ|^τ` on `(γ - δ, γ + δ)`. -/
def IsIntegrableSteepAtGamma (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ L > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0,
    ∀ φ ∈ Ioo (γ - δ) (γ + δ), L * |φ - γ| ^ τ ≤ |g φ|

theorem isIntegrableSteepAtGamma_def (g : ℝ → ℝ) (γ : ℝ) :
    IsIntegrableSteepAtGamma g γ = (∃ L > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0,
      ∀ φ ∈ Ioo (γ - δ) (γ + δ), L * |φ - γ| ^ τ ≤ |g φ|) := rfl

@[simp, grind =]
theorem isIntegrableSteepAtGamma_iff {g : ℝ → ℝ} {γ : ℝ} :
    IsIntegrableSteepAtGamma g γ ↔ ∃ L > 0, ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ δ > 0,
      ∀ φ ∈ Ioo (γ - δ) (γ + δ), L * |φ - γ| ^ τ ≤ |g φ| := Iff.rfl

/-- Stretching of a profile `φ` at level `γ` around `ξ_γ` with parameters `δ₁, δ₂ ≥ 0`,
matching equation `(2.5)`: `φ(ξ + δ₁)` for `ξ < ξ_γ - δ₁`, `γ` on `[ξ_γ - δ₁, ξ_γ + δ₂]`, and
`φ(ξ - δ₂)` for `ξ > ξ_γ + δ₂`. -/
def stretchProfile (φ : ℝ → ℝ) (γ ξ_γ δ₁ δ₂ : ℝ) (ξ : ℝ) : ℝ :=
  if ξ < ξ_γ - δ₁ then φ (ξ + δ₁)
  else if ξ ≤ ξ_γ + δ₂ then γ
  else φ (ξ - δ₂)

theorem stretchProfile_def (φ : ℝ → ℝ) (γ ξ_γ δ₁ δ₂ : ℝ) :
    stretchProfile φ γ ξ_γ δ₁ δ₂ = fun ξ ↦
      if ξ < ξ_γ - δ₁ then φ (ξ + δ₁)
      else if ξ ≤ ξ_γ + δ₂ then γ
      else φ (ξ - δ₂) := rfl

@[simp, grind =]
theorem stretchProfile_apply (φ : ℝ → ℝ) (γ ξ_γ δ₁ δ₂ ξ : ℝ) :
    stretchProfile φ γ ξ_γ δ₁ δ₂ ξ =
      if ξ < ξ_γ - δ₁ then φ (ξ + δ₁)
      else if ξ ≤ ξ_γ + δ₂ then γ
      else φ (ξ - δ₂) := rfl

theorem stretchProfile_of_lt {φ : ℝ → ℝ} {γ ξ_γ δ₁ δ₂ ξ : ℝ} (h : ξ < ξ_γ - δ₁) :
    stretchProfile φ γ ξ_γ δ₁ δ₂ ξ = φ (ξ + δ₁) := by simp [h]

theorem stretchProfile_of_mem_Icc {φ : ℝ → ℝ} {γ ξ_γ δ₁ δ₂ ξ : ℝ}
    (h1 : ξ_γ - δ₁ ≤ ξ) (h2 : ξ ≤ ξ_γ + δ₂) :
    stretchProfile φ γ ξ_γ δ₁ δ₂ ξ = γ := by simp [not_lt.mpr h1, h2]

theorem stretchProfile_of_gt {φ : ℝ → ℝ} {γ ξ_γ δ₁ δ₂ ξ : ℝ}
    (h1 : ξ_γ - δ₁ ≤ ξ) (h2 : ξ_γ + δ₂ < ξ) :
    stretchProfile φ γ ξ_γ δ₁ δ₂ ξ = φ (ξ - δ₂) := by
  simp [not_lt.mpr h1, not_le.mpr h2]

/-- Two profiles agree **up to space shift** if `∃ τ, ∀ ξ, φ₂ ξ = φ₁ (ξ + τ)`. -/
def IsUniqueUpToShift (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  ∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ + τ)

theorem isUniqueUpToShift_def (φ₁ φ₂ : ℝ → ℝ) :
    IsUniqueUpToShift φ₁ φ₂ = (∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ + τ)) := rfl

@[simp, grind =]
theorem isUniqueUpToShift_iff {φ₁ φ₂ : ℝ → ℝ} :
    IsUniqueUpToShift φ₁ φ₂ ↔ ∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ + τ) := Iff.rfl

/-- Two non-increasing profiles connecting `1` to `0` agree **up to shifts and stretchings at
level `γ`** if their above-`γ` branches `{ξ | φᵢ ξ > γ}` agree up to a shift and their
below-`γ` branches `{ξ | φᵢ ξ < γ}` agree up to a shift (equivalently, each is obtained from the
collapsed plateau-free representative by choosing a plateau `[τ₁, τ₂]` at level `γ`). -/
def IsUniqueUpToShiftAndStretch (γ : ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  (∃ τ₁ : ℝ, ∀ ξ : ℝ, γ < φ₂ ξ ∨ γ < φ₁ (ξ + τ₁) → φ₂ ξ = φ₁ (ξ + τ₁)) ∧
    (∃ τ₂ : ℝ, ∀ ξ : ℝ, φ₂ ξ < γ ∨ φ₁ (ξ + τ₂) < γ → φ₂ ξ = φ₁ (ξ + τ₂))

theorem isUniqueUpToShiftAndStretch_def (γ : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsUniqueUpToShiftAndStretch γ φ₁ φ₂ =
      ((∃ τ₁ : ℝ, ∀ ξ : ℝ, γ < φ₂ ξ ∨ γ < φ₁ (ξ + τ₁) → φ₂ ξ = φ₁ (ξ + τ₁)) ∧
        (∃ τ₂ : ℝ, ∀ ξ : ℝ, φ₂ ξ < γ ∨ φ₁ (ξ + τ₂) < γ → φ₂ ξ = φ₁ (ξ + τ₂))) := rfl

@[simp, grind =]
theorem isUniqueUpToShiftAndStretch_iff {γ : ℝ} {φ₁ φ₂ : ℝ → ℝ} :
    IsUniqueUpToShiftAndStretch γ φ₁ φ₂ ↔
      (∃ τ₁ : ℝ, ∀ ξ : ℝ, γ < φ₂ ξ ∨ γ < φ₁ (ξ + τ₁) → φ₂ ξ = φ₁ (ξ + τ₁)) ∧
        (∃ τ₂ : ℝ, ∀ ξ : ℝ, φ₂ ξ < γ ∨ φ₁ (ξ + τ₂) < γ → φ₂ ξ = φ₁ (ξ + τ₂)) := Iff.rfl

theorem IsUniqueUpToShift.toShiftAndStretch {φ₁ φ₂ : ℝ → ℝ} (γ : ℝ)
    (h : IsUniqueUpToShift φ₁ φ₂) : IsUniqueUpToShiftAndStretch γ φ₁ φ₂ := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨⟨τ, fun ξ _ ↦ hτ ξ⟩, ⟨τ, fun ξ _ ↦ hτ ξ⟩⟩

/-! ### 4. First-Order Reduction Problems `(3.4)` and `(3.5)` and Reflection Notation -/

/-- Reflection notation `(4.7)`: `bar{F}(φ) = F(1 - φ)`. -/
def reflFun (F : ℝ → ℝ) (φ : ℝ) : ℝ := F (1 - φ)

/-- Reflection-negation notation `(4.7)`: `tilde{F}(φ) = -F(1 - φ)`. -/
def negReflFun (F : ℝ → ℝ) (φ : ℝ) : ℝ := -F (1 - φ)

/-- Point reflection notation `(4.7)`: `bar{ω} = 1 - ω`. -/
def reflPt (x : ℝ) : ℝ := 1 - x

@[simp, grind =]
theorem reflFun_apply (F : ℝ → ℝ) (φ : ℝ) : reflFun F φ = F (1 - φ) := rfl

@[simp, grind =]
theorem negReflFun_apply (F : ℝ → ℝ) (φ : ℝ) : negReflFun F φ = -F (1 - φ) := rfl

@[simp, grind =]
theorem reflPt_eq (x : ℝ) : reflPt x = 1 - x := rfl

theorem reflPt_reflPt (x : ℝ) : reflPt (reflPt x) = x := by simp [reflPt]

theorem reflFun_reflFun (F : ℝ → ℝ) (φ : ℝ) : reflFun (reflFun F) φ = F φ := by
  simp [reflFun]

theorem negReflFun_negReflFun (F : ℝ → ℝ) (φ : ℝ) : negReflFun (negReflFun F) φ = F φ := by
  simp [negReflFun]

/-- First-order problem `(3.4)`: `z ∈ C⁰([0, 1]) ∩ C¹((0, 1) \ {α})`, `z < 0` on `(0, α)`,
`z > 0` on `(α, 1)`, `z(0) = z(α) = z(1) = 0`, and `z'(φ) = h(φ) - c - q(φ)/z(φ)` on
`(0, α) ∪ (α, 1)`. -/
def IsFirstOrderRedSol (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 1) ∧
    (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
    (∀ φ ∈ Ioo α 1, 0 < z φ) ∧
    z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
    ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α},
      HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isFirstOrderRedSol_def (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) :
    IsFirstOrderRedSol f D g α c z =
      (ContinuousOn z (Icc 0 1) ∧
        (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
        (∀ φ ∈ Ioo α 1, 0 < z φ) ∧
        z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
        ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α},
          HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ) := rfl

@[simp, grind =]
theorem isFirstOrderRedSol_iff {f D g : ℝ → ℝ} {α c : ℝ} {z : ℝ → ℝ} :
    IsFirstOrderRedSol f D g α c z ↔
      ContinuousOn z (Icc 0 1) ∧
        (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
        (∀ φ ∈ Ioo α 1, 0 < z φ) ∧
        z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
        ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α},
          HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := Iff.rfl

/-- Weakened first-order problem `(3.5)`: `z ∈ C⁰([0, 1]) ∩ C¹((0, 1) \ {α, γ})`, `z < 0` on
`(0, α)`, `z > 0` on `(α, γ) ∪ (γ, 1)`, `z(0) = z(α) = z(1) = 0`, and
`z'(φ) = h(φ) - c - q(φ)/z(φ)` on `(0, α) ∪ (α, γ) ∪ (γ, 1)`. -/
def IsFirstOrderRedSolPrime (f D g : ℝ → ℝ) (α γ c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 1) ∧
    (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
    (∀ φ ∈ Ioo α γ ∪ Ioo γ 1, 0 < z φ) ∧
    z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
    ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α, γ},
      HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isFirstOrderRedSolPrime_def (f D g : ℝ → ℝ) (α γ c : ℝ) (z : ℝ → ℝ) :
    IsFirstOrderRedSolPrime f D g α γ c z =
      (ContinuousOn z (Icc 0 1) ∧
        (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
        (∀ φ ∈ Ioo α γ ∪ Ioo γ 1, 0 < z φ) ∧
        z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
        ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α, γ},
          HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ) := rfl

@[simp, grind =]
theorem isFirstOrderRedSolPrime_iff {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ} :
    IsFirstOrderRedSolPrime f D g α γ c z ↔
      ContinuousOn z (Icc 0 1) ∧
        (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧
        (∀ φ ∈ Ioo α γ ∪ Ioo γ 1, 0 < z φ) ∧
        z 0 = 0 ∧ z α = 0 ∧ z 1 = 0 ∧
        ∀ φ ∈ Ioo (0 : ℝ) 1 \ {α, γ},
          HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := Iff.rfl

theorem IsFirstOrderRedSol.toPrime {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α ≤ γ) (hz : IsFirstOrderRedSol f D g α c z) :
    IsFirstOrderRedSolPrime f D g α γ c z := by
  refine ⟨hz.1, hz.2.1, fun φ hφ ↦ hz.2.2.1 φ ?_, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
    fun φ hφ ↦ hz.2.2.2.2.2.2 φ ⟨hφ.1, fun h ↦ hφ.2 (Or.inl h)⟩⟩
  rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.trans hγ.2⟩
  · exact ⟨hαγ.trans_lt h1, h2⟩

end TravelingWaves

end Papers.arxiv_2107_10530

end
