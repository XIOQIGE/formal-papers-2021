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


public import Mathlib.Order.WithBot
public import Papers.arxiv_2104_11126.Defs
public import Papers.arxiv_2104_11126.DynamicalEquiv
public import Papers.arxiv_2104_11126.PolytropicBase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Polytropic Radial ODE Definitions, Smooth Factorization, and Center Regularity

Unified radial ODE definitions, smooth factorization `B(y) = (1 - y)^2 H(y)`, strong center
regularity (`\delta''(0)`, `\eta''(0)`), and monotonicity (`\delta < \eta`, `\eta' < 0`) for
both the static self-gravitating polytropic system (`\eqref{deltastat}`, `\alpha = 0`) and the
homologous radial system (`\eqref{deltahom}`, `\gamma = 4/3`) in Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`, §2.6, §4.1, §4.2, Appendix).

## Main declarations

* `staticInterval`, `staticIntervalOpen`, `avgDensityStatic`, `polyRadialRHS`, `IsPolyRadialSol`,
  `IsStronglyRegularPolyRadialSol`, `IsMaximalPolyRadialSol`.
* `polyH`, `polyH_one`, `polyB_eq_sq_mul_polyH`, `contDiffOn_polyH`, `polyRadialRHS_eq_polyH`.
* `IsPolyRadialSol.stronglyRegular_and_secondDeriv`,
  `IsPolyRadialSol.lt_avgDensityStatic_and_deriv_neg`.

## Source correspondence

* `Polytropic_prestressed12.tex` §2.6, §4.1,
  §4.2 (`\label{deltahom}`, proof of Theorem `\label{mainhomo}`), Appendix (lines 2100–2132).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff unitInterval NNReal

namespace Papers.arxiv_2104_11126


/-! ### 1. Intervals, Average Density, Polytropic Radial RHS, and Solution Predicates -/

section BasicDefs

/-- Radial interval `[0, R)` for `R : WithTop ℝ`. -/
def staticInterval (R : WithTop ℝ) : Set ℝ := {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < R}

/-- Defining equation for `staticInterval`. -/
theorem staticInterval_def (R : WithTop ℝ) :
    staticInterval R = {r : ℝ | 0 ≤ r ∧ (r : WithTop ℝ) < R} := rfl

/-- Membership characterization for `staticInterval`. -/
@[simp, grind =]
theorem mem_staticInterval {R : WithTop ℝ} {r : ℝ} :
    r ∈ staticInterval R ↔ 0 ≤ r ∧ (r : WithTop ℝ) < R := Iff.rfl

/-- For finite `R₀ : ℝ`, `staticInterval R₀ = Set.Ico 0 R₀`. -/
@[simp]
theorem staticInterval_coe (R₀ : ℝ) : staticInterval (R₀ : WithTop ℝ) = Set.Ico 0 R₀ := by
  ext r; simp [WithTop.coe_lt_coe]

/-- For `R = ⊤`, `staticInterval ⊤ = Set.Ici 0`. -/
@[simp]
theorem staticInterval_top : staticInterval ⊤ = Set.Ici 0 := by
  ext r; simp [WithTop.coe_lt_top]

/-- `0 ∈ staticInterval R` whenever `0 < R`. -/
theorem zero_mem_staticInterval {R : WithTop ℝ} (hR : 0 < R) : (0 : ℝ) ∈ staticInterval R :=
  ⟨le_rfl, by simpa using hR⟩

/-- Monotonicity of `staticInterval` in `R`. -/
theorem staticInterval_mono {R₁ R₂ : WithTop ℝ} (h : R₁ ≤ R₂) :
    staticInterval R₁ ⊆ staticInterval R₂ := fun _ hr ↦ ⟨hr.1, lt_of_lt_of_le hr.2 h⟩

/-- Open radial interval `(0, R)` for `R : WithTop ℝ`. -/
def staticIntervalOpen (R : WithTop ℝ) : Set ℝ := {r : ℝ | 0 < r ∧ (r : WithTop ℝ) < R}

/-- Defining equation for `staticIntervalOpen`. -/
theorem staticIntervalOpen_def (R : WithTop ℝ) :
    staticIntervalOpen R = {r : ℝ | 0 < r ∧ (r : WithTop ℝ) < R} := rfl

/-- Membership characterization for `staticIntervalOpen`. -/
@[simp, grind =]
theorem mem_staticIntervalOpen {R : WithTop ℝ} {r : ℝ} :
    r ∈ staticIntervalOpen R ↔ 0 < r ∧ (r : WithTop ℝ) < R := Iff.rfl

/-- For finite `R₀ : ℝ`, `staticIntervalOpen R₀ = Set.Ioo 0 R₀`. -/
@[simp]
theorem staticIntervalOpen_coe (R₀ : ℝ) : staticIntervalOpen (R₀ : WithTop ℝ) = Set.Ioo 0 R₀ := by
  ext r; simp [WithTop.coe_lt_coe]

/-- For `R = ⊤`, `staticIntervalOpen ⊤ = Set.Ioi 0`. -/
@[simp]
theorem staticIntervalOpen_top : staticIntervalOpen ⊤ = Set.Ioi 0 := by
  ext r; simp [WithTop.coe_lt_top]

/-- `staticIntervalOpen R ⊆ staticInterval R`. -/
theorem staticIntervalOpen_subset_staticInterval (R : WithTop ℝ) :
    staticIntervalOpen R ⊆ staticInterval R := fun _ hr ↦ ⟨hr.1.le, hr.2⟩

/-- `staticIntervalOpen R` is open in `ℝ`. -/
theorem isOpen_staticIntervalOpen (R : WithTop ℝ) : IsOpen (staticIntervalOpen R) := by
  cases R with
  | top => simpa using isOpen_Ioi
  | coe R₀ => simpa using isOpen_Ioo

/-- Closed interval `[0, r]` lies inside `staticInterval R` when `r ∈ staticInterval R`. -/
theorem icc_subset_staticInterval {R : WithTop ℝ} {r : ℝ} (hr : r ∈ staticInterval R) :
    Set.Icc 0 r ⊆ staticInterval R := fun _ hs ↦
  ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hr.2⟩

private lemma uniqueDiffOn_staticInterval {R : WithTop ℝ} : UniqueDiffOn ℝ (staticInterval R) := by
  cases R with
  | top => simpa using uniqueDiffOn_Ici (0 : ℝ)
  | coe R₀ => simpa using uniqueDiffOn_Ico (0 : ℝ) R₀

private lemma exists_pos_lt_of_pos_withTop {R : WithTop ℝ} (hR : 0 < R) :
    ∃ r₀ > (0 : ℝ), (r₀ : WithTop ℝ) < R := by
  cases R with
  | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top 1⟩
  | coe R₀ =>
    have hR₀ : (0 : ℝ) < R₀ := by exact_mod_cast hR
    exact ⟨R₀ / 2, half_pos hR₀, WithTop.coe_lt_coe.mpr (half_lt_self hR₀)⟩

/-- Right limit at `0` implies continuity within `staticInterval R` at `0`. -/
theorem continuousWithinAt_zero_of_tendsto_nhdsGT {R : WithTop ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : ContinuousWithinAt f (staticInterval R) 0 := by
  have hsub : staticInterval R ⊆ insert (0 : ℝ) (Set.Ioi 0) := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl h.symm) Or.inr
  refine (tendsto_sup.mpr ⟨tendsto_pure_nhds f 0, hf⟩).mono_left ?_
  rw [← nhdsWithin_insert]; exact nhdsWithin_mono 0 hsub

private lemma tendsto_nhdsGT_zero_of_continuousOn_Icc {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Set.Icc 0 a)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have hnhds : 𝓝[Set.Ioo 0 a] (0 : ℝ) = 𝓝[>] 0 := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ha))]
  exact ((hf 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
    (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds.ge

private lemma hasDerivAt_integral_zero_of_continuousOn_Ioo {f : ℝ → ℝ} {a r : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 a)) (hr : r ∈ Set.Ioo 0 a) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hf.mono Set.Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))

/-- Dimensionless radial average density `η(r) = (3 / r³) ∫₀ʳ δ(s) s² ds` for `r ≠ 0`, extended
continuously by `δ 0` at `r = 0` (`\eqref{staticsystem}`, `\eqref{homansatz2}`). -/
def avgDensityStatic (δ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then δ 0 else (3 / r ^ 3) * ∫ s in (0 : ℝ)..r, δ s * s ^ 2

/-- Defining equation for `avgDensityStatic`. -/
theorem avgDensityStatic_def (δ : ℝ → ℝ) (r : ℝ) :
    avgDensityStatic δ r =
      if r = 0 then δ 0 else (3 / r ^ 3) * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := rfl

/-- Value of `avgDensityStatic` at the center `r = 0`. -/
@[simp, grind =]
theorem avgDensityStatic_zero (δ : ℝ → ℝ) : avgDensityStatic δ 0 = δ 0 := by
  simp [avgDensityStatic_def]

/-- Integral formula for `avgDensityStatic` at `r > 0`. -/
theorem avgDensityStatic_of_pos (δ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    avgDensityStatic δ r = (3 / r ^ 3) * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
  simp [avgDensityStatic_def, hr.ne']

/-- Change-of-variables representation `η(r) = 3 ∫₀¹ δ(r t) t² dt` for all `r ≥ 0`. -/
theorem avgDensityStatic_eq_unit_integral (δ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    avgDensityStatic δ r = 3 * ∫ t in (0 : ℝ)..1, δ (r * t) * t ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [avgDensityStatic_zero, integral_pow]; ring
  · rw [avgDensityStatic_of_pos δ hrpos]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ δ s * s ^ 2) hrpos.ne'
      (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hrew : (∫ t in (0 : ℝ)..1, δ (r * t) * (r * t) ^ 2) =
        r ^ 2 * ∫ t in (0 : ℝ)..1, δ (r * t) * t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hrew] at hcomp
    have hmul : r * (r ^ 2 * ∫ t in (0 : ℝ)..1, δ (r * t) * t ^ 2) =
        ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
    rw [← hmul]; field_simp [hrpos.ne']

/-- Agreement between `avgDensityStatic` and `avgDensity` from `Defs.lean` at `r > 0`. -/
theorem avgDensityStatic_eq_avgDensity {K : ℝ} (hK : K ≠ 0) (rho : ℝ → ℝ → ℝ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    avgDensityStatic (fun s ↦ rho t s / K) r = avgDensity K rho t r := by
  rw [avgDensityStatic_of_pos _ hr, avgDensity_eq_integral hK rho t hr.ne']
  have heq : (∫ s in (0 : ℝ)..r, rho t s / K * s ^ 2) =
      K⁻¹ * ∫ s in (0 : ℝ)..r, rho t s * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [heq]; field_simp [hr.ne']

/-- Congruence of `avgDensityStatic` on `staticInterval R`. -/
theorem avgDensityStatic_congr {R : WithTop ℝ} {δ₁ δ₂ : ℝ → ℝ}
    (heq : Set.EqOn δ₁ δ₂ (staticInterval R)) :
    Set.EqOn (avgDensityStatic δ₁) (avgDensityStatic δ₂) (staticInterval R) := fun r hr ↦ by
  rw [avgDensityStatic_eq_unit_integral δ₁ hr.1, avgDensityStatic_eq_unit_integral δ₂ hr.1]
  congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [heq (icc_subset_staticInterval hr ⟨mul_nonneg hr.1 ht.1, mul_le_of_le_one_right hr.1 ht.2⟩)]

/-- Positivity of `avgDensityStatic δ` on `staticInterval R` for continuous positive `δ`. -/
theorem avgDensityStatic_pos {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) (hpos : ∀ r ∈ staticInterval R, 0 < δ r)
    {r : ℝ} (hr : r ∈ staticInterval R) : 0 < avgDensityStatic δ r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · simpa using hpos 0 hr
  · rw [avgDensityStatic_of_pos δ hrpos]
    have hc : ContinuousOn (fun s ↦ δ s * s ^ 2) (Set.Icc 0 r) :=
      (hcont.mono (icc_subset_staticInterval hr)).mul (continuous_id.pow 2).continuousOn
    exact mul_pos (by positivity) (intervalIntegral.integral_pos hrpos hc
      (fun s hs ↦ mul_nonneg (hpos s (icc_subset_staticInterval hr ⟨hs.1.le, hs.2⟩)).le
        (sq_nonneg s)) ⟨r, ⟨hrpos.le, le_rfl⟩, mul_pos (hpos r hr) (sq_pos_of_pos hrpos)⟩)

/-- Radial derivative `η'(r) = -(3 / r) * (η(r) - δ(r))` on `staticIntervalOpen R`. -/
theorem hasDerivAt_avgDensityStatic {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    HasDerivAt (avgDensityStatic δ) (-(3 / r) * (avgDensityStatic δ r - δ r)) r := by
  have hco : ContinuousOn (fun s ↦ δ s * s ^ 2) (staticIntervalOpen R) :=
    (hcont.mono (staticIntervalOpen_subset_staticInterval R)).mul
      (continuousOn_id.pow 2)
  have hint : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
    ((hcont.mono (icc_subset_staticInterval (staticIntervalOpen_subset_staticInterval R hr))).mul
      (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hr.1.le
  have hF : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, δ s * s ^ 2) (δ r * r ^ 2) r :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hco.stronglyMeasurableAtFilter (isOpen_staticIntervalOpen R) r hr)
      (hco.continuousAt ((isOpen_staticIntervalOpen R).mem_nhds hr))
  have hG : HasDerivAt (fun s ↦ 3 / s ^ 3) (-(9 / r ^ 4)) r :=
    ((hasDerivAt_const r 3).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr.1.ne')).congr_deriv
      (by field_simp [hr.1.ne']; ring)
  have hev : avgDensityStatic δ =ᶠ[𝓝 r] fun s ↦ (3 / s ^ 3) * ∫ x in (0 : ℝ)..s, δ x * x ^ 2 :=
    eventually_of_mem (Ioi_mem_nhds hr.1) fun s hs ↦ avgDensityStatic_of_pos δ hs
  refine ((hG.mul hF).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [avgDensityStatic_of_pos δ hr.1]; field_simp [hr.1.ne']; ring

/-- Right-hand limit `avgDensityStatic δ r → δ 0` as `r → 0⁺`. -/
theorem tendsto_avgDensityStatic_zero {R : WithTop ℝ} {δ : ℝ → ℝ} (hR : 0 < R)
    (hcont : ContinuousOn δ (staticInterval R)) :
    Tendsto (avgDensityStatic δ) (𝓝[>] 0) (𝓝 (δ 0)) := by
  obtain ⟨r₁, hr₁, hr₁R⟩ := exists_pos_lt_of_pos_withTop hR
  have hsub : Set.Icc 0 r₁ ⊆ staticInterval R := icc_subset_staticInterval ⟨hr₁.le, hr₁R⟩
  have hfc : ContinuousOn (fun s ↦ δ s * s ^ 2) (Set.Icc 0 r₁) :=
    (hcont.mono hsub).mul (continuousOn_id.pow 2)
  have hFcont : ContinuousOn (fun r ↦ 3 * ∫ s in (0 : ℝ)..r, δ s * s ^ 2) (Set.Icc 0 r₁) :=
    continuousOn_const.mul (Set.uIcc_of_le hr₁.le ▸
      intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [Set.uIcc_of_le hr₁.le]; exact hfc.integrableOn_Icc))
  have hF0 : Tendsto (fun r ↦ 3 * ∫ s in (0 : ℝ)..r, δ s * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousOn_Icc hr₁ hFcont
  have hG0 : Tendsto (fun r : ℝ ↦ r ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).pow 3
  have hdiv : Tendsto (fun r : ℝ ↦ (3 * (δ r * r ^ 2)) / (3 * r ^ 2)) (𝓝[>] 0) (𝓝 (δ 0)) :=
    (tendsto_nhdsGT_zero_of_continuousOn_Icc hr₁ (hcont.mono hsub)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by field_simp [hr.ne'])
  have hlh := HasDerivAt.lhopital_zero_right_on_Ioo hr₁
    (f' := fun r ↦ 3 * (δ r * r ^ 2)) (g' := fun r ↦ 3 * r ^ 2)
    (fun r hr ↦ (hasDerivAt_integral_zero_of_continuousOn_Ioo hfc hr).const_mul 3)
    (fun r _ ↦ by simpa using hasDerivAt_pow 3 r)
    (fun r hr ↦ by have hp := hr.1; positivity) hF0 hG0 hdiv
  exact hlh.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by
    rw [avgDensityStatic_of_pos δ hr]; ring)

/-- Continuity of `avgDensityStatic δ` on `staticInterval R` for continuous `δ`. -/
theorem continuousOn_avgDensityStatic {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) :
    ContinuousOn (avgDensityStatic δ) (staticInterval R) := fun r hr ↦ by
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · exact continuousWithinAt_zero_of_tendsto_nhdsGT (by
      simpa [avgDensityStatic_zero] using tendsto_avgDensityStatic_zero (by simpa using hr.2) hcont)
  · exact (hasDerivAt_avgDensityStatic hcont ⟨hrpos, hr.2⟩).continuousAt.continuousWithinAt

/-- Unified right-hand side of the polytropic radial ODE covering both `\eqref{deltastat}`
(`α = 0`, arbitrary `γ ∈ ℝ`) and `\eqref{deltahom}` (`γ = 4 / 3`, arbitrary `α ∈ ℝ`). -/
def polyRadialRHS (γ β θ α r δ η : ℝ) : ℝ :=
  (δ / η) ^ (1 - β) *
    (3 * (β - γ) / r * polyB β (δ / η) * η - θ * r * η ^ (1 - γ) * δ * (η + α))

/-- Defining equation for `polyRadialRHS`. -/
theorem polyRadialRHS_def (γ β θ α r δ η : ℝ) :
    polyRadialRHS γ β θ α r δ η =
      (δ / η) ^ (1 - β) *
        (3 * (β - γ) / r * polyB β (δ / η) * η - θ * r * η ^ (1 - γ) * δ * (η + α)) := rfl

/-- At `α = 0` and `η > 0`, `polyRadialRHS` matches the static equation `\eqref{deltastat}`. -/
theorem polyRadialRHS_static {γ β θ r δ η : ℝ} (hη : 0 < η) :
    polyRadialRHS γ β θ 0 r δ η =
      (δ / η) ^ (1 - β) *
        (3 * (β - γ) / r * polyB β (δ / η) * η - θ * r * η ^ (2 - γ) * δ) := by
  rw [polyRadialRHS_def, add_zero]
  have hpow : η ^ (1 - γ) * η = η ^ (2 - γ) := by
    calc η ^ (1 - γ) * η = η ^ (1 - γ) * η ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = η ^ (1 - γ + 1) := (Real.rpow_add hη _ _).symm
      _ = η ^ (2 - γ) := by ring_nf
  rw [show θ * r * η ^ (1 - γ) * δ * η = θ * r * (η ^ (1 - γ) * η) * δ by ring, hpow]

/-- At `γ = 4 / 3`, `polyRadialRHS` matches the homologous equation `\eqref{deltahom}`. -/
theorem polyRadialRHS_homologous (β θ α r δ η : ℝ) :
    polyRadialRHS (4 / 3) β θ α r δ η =
      (δ / η) ^ (1 - β) *
        (3 * (β - 4 / 3) / r * polyB β (δ / η) * η -
          θ * r * η ^ (-(1 / 3 : ℝ)) * δ * (η + α)) := by
  rw [polyRadialRHS_def]; norm_num

/-- Regular solution `δ` of the polytropic radial ODE on `[0, R)` (`§2.6`, `§4.1`, `§4.2`). -/
def IsPolyRadialSol (γ β θ α : ℝ) (R : WithTop ℝ) (δ : ℝ → ℝ) : Prop :=
  0 < R ∧ ContinuousOn δ (staticInterval R) ∧ ContDiffOn ℝ 1 δ (staticIntervalOpen R) ∧
  (∀ r ∈ staticInterval R, 0 < δ r) ∧
  ∀ r ∈ staticIntervalOpen R,
    HasDerivAt δ (polyRadialRHS γ β θ α r (δ r) (avgDensityStatic δ r)) r

/-- Defining equation for `IsPolyRadialSol`. -/
theorem isPolyRadialSol_def (γ β θ α : ℝ) (R : WithTop ℝ) (δ : ℝ → ℝ) :
    IsPolyRadialSol γ β θ α R δ ↔
      0 < R ∧ ContinuousOn δ (staticInterval R) ∧ ContDiffOn ℝ 1 δ (staticIntervalOpen R) ∧
      (∀ r ∈ staticInterval R, 0 < δ r) ∧
      ∀ r ∈ staticIntervalOpen R,
        HasDerivAt δ (polyRadialRHS γ β θ α r (δ r) (avgDensityStatic δ r)) r := Iff.rfl

/-- Strongly regular solution `δ` of the polytropic radial ODE on `[0, R)`. -/
def IsStronglyRegularPolyRadialSol (γ β θ α : ℝ) (R : WithTop ℝ) (δ : ℝ → ℝ) : Prop :=
  IsPolyRadialSol γ β θ α R δ ∧ ContDiffOn ℝ 1 δ (staticInterval R) ∧
  Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0)

/-- Defining equation for `IsStronglyRegularPolyRadialSol`. -/
theorem isStronglyRegularPolyRadialSol_def (γ β θ α : ℝ) (R : WithTop ℝ) (δ : ℝ → ℝ) :
    IsStronglyRegularPolyRadialSol γ β θ α R δ ↔
      IsPolyRadialSol γ β θ α R δ ∧ ContDiffOn ℝ 1 δ (staticInterval R) ∧
      Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Maximal strongly regular solution `δ` with central density `δc` on `[0, R_max)`. -/
def IsMaximalPolyRadialSol (γ β θ α δc : ℝ) (R_max : WithTop ℝ) (δ : ℝ → ℝ) : Prop :=
  IsStronglyRegularPolyRadialSol γ β θ α R_max δ ∧ δ 0 = δc ∧
  ∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ),
    IsPolyRadialSol γ β θ α R' δ' → δ' 0 = δc →
      R' ≤ R_max ∧ Set.EqOn δ' δ (staticInterval R')

/-- Defining equation for `IsMaximalPolyRadialSol`. -/
theorem isMaximalPolyRadialSol_def (γ β θ α δc : ℝ) (R_max : WithTop ℝ) (δ : ℝ → ℝ) :
    IsMaximalPolyRadialSol γ β θ α δc R_max δ ↔
      IsStronglyRegularPolyRadialSol γ β θ α R_max δ ∧ δ 0 = δc ∧
      ∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ),
        IsPolyRadialSol γ β θ α R' δ' → δ' 0 = δc →
          R' ≤ R_max ∧ Set.EqOn δ' δ (staticInterval R') := Iff.rfl

/-- Positivity of `δ 0` for a regular solution. -/
theorem IsPolyRadialSol.pos_zero {γ β θ α : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) : 0 < δ 0 :=
  h.2.2.2.1 0 (zero_mem_staticInterval h.1)

/-- Positivity of `avgDensityStatic δ` on `staticInterval R` for a regular solution. -/
theorem IsPolyRadialSol.avgDensityStatic_pos {γ β θ α : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) {r : ℝ} (hr : r ∈ staticInterval R) :
    0 < avgDensityStatic δ r :=
  Papers.arxiv_2104_11126.avgDensityStatic_pos h.2.1 h.2.2.2.1 hr

/-- Continuity of `avgDensityStatic δ` on `staticInterval R` for a regular solution. -/
theorem IsPolyRadialSol.continuousOn_avgDensityStatic {γ β θ α : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) : ContinuousOn (avgDensityStatic δ) (staticInterval R) :=
  Papers.arxiv_2104_11126.continuousOn_avgDensityStatic h.2.1

/-- Radial derivative of `avgDensityStatic δ` on `staticIntervalOpen R` for a regular solution. -/
theorem IsPolyRadialSol.hasDerivAt_avgDensityStatic {γ β θ α : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    HasDerivAt (avgDensityStatic δ) (-(3 / r) * (avgDensityStatic δ r - δ r)) r :=
  Papers.arxiv_2104_11126.hasDerivAt_avgDensityStatic h.2.1 hr

/-- Restricting a regular solution to a smaller positive radius `R' ≤ R`. -/
theorem IsPolyRadialSol.mono {γ β θ α : ℝ} {R R' : WithTop ℝ} {δ : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) (hR' : 0 < R') (hle : R' ≤ R) :
    IsPolyRadialSol γ β θ α R' δ :=
  ⟨hR', h.2.1.mono (staticInterval_mono hle),
    h.2.2.1.mono (fun _ hr ↦ ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩),
    fun _ hr ↦ h.2.2.2.1 _ (staticInterval_mono hle hr),
    fun _ hr ↦ h.2.2.2.2 _ ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩⟩

/-- Congruence of `IsPolyRadialSol` for functions agreeing on `staticInterval R`. -/
theorem IsPolyRadialSol.congr {γ β θ α : ℝ} {R : WithTop ℝ} {δ δ' : ℝ → ℝ}
    (h : IsPolyRadialSol γ β θ α R δ) (heq : Set.EqOn δ' δ (staticInterval R)) :
    IsPolyRadialSol γ β θ α R δ' := by
  have heqO := heq.mono (staticIntervalOpen_subset_staticInterval R)
  have hη := avgDensityStatic_congr heq
  refine ⟨h.1, h.2.1.congr heq, h.2.2.1.congr heqO,
    fun r hr ↦ by rw [heq hr]; exact h.2.2.2.1 r hr, fun r hr ↦ ?_⟩
  have hrm := staticIntervalOpen_subset_staticInterval R hr
  rw [heq hrm, hη hrm]
  exact (h.2.2.2.2 r hr).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_staticIntervalOpen R).mem_nhds hr) fun _ hs ↦ heqO hs)

end BasicDefs

/-! ### 2. Smooth Factorization `polyB β y = (1 - y) ^ 2 * polyH β y` -/

section PolyHFactorization

/-- Smooth remainder kernel `H(β, y)` satisfying `polyB β y = (1 - y) ^ 2 * polyH β y` for all
`β ≠ 0` and `y > 0`, with `polyH β 1 = 1 / 2`. -/
def polyH (β y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) *
    ((β + 1) * (1 + t * (y - 1)) ^ (β - 1) - β * (1 + t * (y - 1)) ^ (β - 2))

/-- Defining equation for `polyH`. -/
theorem polyH_def (β y : ℝ) :
    polyH β y = ∫ t in (0 : ℝ)..1, (1 - t) *
      ((β + 1) * (1 + t * (y - 1)) ^ (β - 1) - β * (1 + t * (y - 1)) ^ (β - 2)) := rfl

/-- Normalization `polyH β 1 = 1 / 2`. -/
@[simp, grind =]
theorem polyH_one (β : ℝ) : polyH β 1 = 1 / 2 := by
  rw [polyH_def]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 - t) *
      ((β + 1) * (1 + t * (1 - 1)) ^ (β - 1) - β * (1 + t * (1 - 1)) ^ (β - 2)) =
      ∫ t in (0 : ℝ)..1, (1 - t) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [Real.one_rpow]
  have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
  rw [hcongr, h1, intervalIntegral.integral_const, integral_id]; norm_num

private lemma one_add_t_mul_sub_one_pos' {y t : ℝ} (hy : 0 < y) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + t * (y - 1) := by
  rw [show 1 + t * (y - 1) = (1 - t) + t * y by ring]
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · linarith
  · linarith [sub_nonneg.mpr ht.2, mul_pos htpos hy]

private lemma rpow_add_one_eq {x p q : ℝ} (hx : 0 < x) (h : p + 1 = q) : x ^ p * x = x ^ q := by
  calc x ^ p * x = x ^ p * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (p + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ q := by rw [h]

private def polyB' (β s : ℝ) : ℝ :=
  if β = 1 then 2 * s - Real.log s - 2
  else (1 + (β - 1) * (β + 1) * s ^ β - β ^ 2 * s ^ (β - 1)) / (β * (β - 1))

private lemma hasDerivAt_polyB_first {β s : ℝ} (hβ : β ≠ 0) (hs : 0 < s) :
    HasDerivAt (polyB β) (polyB' β s) s := by
  by_cases h1 : β = 1
  · subst h1
    have hfun : polyB 1 = fun x ↦ x * (x - Real.log x - 1) := by ext x; simp [polyB_def]
    rw [hfun, polyB', ite_eq_left rfl]
    exact ((hasDerivAt_id' s).fun_mul (((hasDerivAt_id' s).fun_sub
      (Real.hasDerivAt_log hs.ne')).sub_const 1)).congr_deriv (by field_simp [hs.ne']; ring)
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hfun : polyB β = fun x ↦ (x + (β - 1) * x ^ (1 + β) - β * x ^ β) / (β * (β - 1)) := by
      ext x; simp [polyB_def, h1]
    rw [hfun, polyB', ite_eq_right h1]
    have h1' := (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := 1 + β)).const_mul (β - 1)
    have h2' := (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := β)).const_mul β
    refine ((((hasDerivAt_id' s).fun_add h1').fun_sub h2').div_const (β * (β - 1))).congr_deriv ?_
    rw [show 1 + β - 1 = β by ring]; ring

private lemma hasDerivAt_polyB_second {β s : ℝ} (hβ : β ≠ 0) (hs : 0 < s) :
    HasDerivAt (polyB' β) ((β + 1) * s ^ (β - 1) - β * s ^ (β - 2)) s := by
  by_cases h1 : β = 1
  · subst h1
    have hfun : polyB' 1 = fun x ↦ 2 * x - Real.log x - 2 := by ext x; simp [polyB']
    rw [hfun]
    refine ((((hasDerivAt_id' s).const_mul 2).fun_sub (Real.hasDerivAt_log hs.ne')).sub_const
      2).congr_deriv ?_
    rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hfun : polyB' β =
        fun x ↦ (1 + (β - 1) * (β + 1) * x ^ β - β ^ 2 * x ^ (β - 1)) / (β * (β - 1)) := by
      ext x; simp [polyB', h1]
    rw [hfun]
    have h1' := (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := β)).const_mul ((β - 1) * (β + 1))
    have h2' := (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := β - 1)).const_mul (β ^ 2)
    refine (((h1'.const_add 1).fun_sub h2').div_const (β * (β - 1))).congr_deriv ?_
    rw [show β - 1 - 1 = β - 2 by ring]; field_simp

/-- Exact second-order factorization `polyB β y = (1 - y) ^ 2 * polyH β y` for all `β ≠ 0` and
`y > 0` (covering both `β = 1` and `β ≠ 1`). -/
theorem polyB_eq_sq_mul_polyH {β y : ℝ} (hβ : β ≠ 0) (hy : 0 < y) :
    polyB β y = (1 - y) ^ 2 * polyH β y := by
  have hB'1 : polyB' β 1 = 0 := by
    by_cases h1 : β = 1
    · simp [polyB', h1]
    · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
      simp only [polyB', h1, ↓reduceIte, Real.one_rpow, mul_one]; field_simp; ring
  let h : ℝ → ℝ := fun t ↦ polyB β (1 + t * (y - 1)) +
    (1 - t) * (y - 1) * polyB' β (1 + t * (y - 1))
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h ((1 - y) ^ 2 * ((1 - t) *
      ((β + 1) * (1 + t * (y - 1)) ^ (β - 1) - β * (1 + t * (y - 1)) ^ (β - 2)))) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos := one_add_t_mul_sub_one_pos' hy ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s * (y - 1)) (y - 1) t := by
      simpa using ((hasDerivAt_id' t).mul_const (y - 1)).const_add 1
    have hd1 : HasDerivAt (fun s ↦ polyB β (1 + s * (y - 1)))
        (polyB' β (1 + t * (y - 1)) * (y - 1)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_polyB_first hβ hpos).comp t hlin
    have hd2 : HasDerivAt (fun s ↦ polyB' β (1 + s * (y - 1)))
        (((β + 1) * (1 + t * (y - 1)) ^ (β - 1) -
          β * (1 + t * (y - 1)) ^ (β - 2)) * (y - 1)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_polyB_second hβ hpos).comp t hlin
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (y - 1)) (-(y - 1)) t := by
      simpa using ((hasDerivAt_id' t).const_sub 1).mul_const (y - 1)
    exact (hd1.fun_add (hd3.fun_mul hd2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - y) ^ 2 * ((1 - t) *
      ((β + 1) * (1 + t * (y - 1)) ^ (β - 1) - β * (1 + t * (y - 1)) ^ (β - 2)))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hl : ContinuousOn (fun t : ℝ ↦ 1 + t * (y - 1)) (Set.Icc 0 1) := by fun_prop
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.mul (hl.rpow_const fun _ ht ↦
        Or.inl (one_add_t_mul_sub_one_pos' hy ht).ne')).sub
        (continuousOn_const.mul (hl.rpow_const fun _ ht ↦
          Or.inl (one_add_t_mul_sub_one_pos' hy ht).ne'))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hh1 : h 1 = polyB β y := by simp [h]
  have hh0 : h 0 = 0 := by simp [h, polyB_one, hB'1]
  rw [hh1, hh0, sub_zero] at hftc; exact hftc.symm

/-- `polyH β` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_polyH (β : ℝ) : ContDiffOn ℝ ∞ (polyH β) (Set.Ioi 0) := by
  let W : Set (ℝ × ℝ) := { p | 0 < 1 + p.2 * (p.1 - 1) }
  have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 1 + p.2 * (p.1 - 1)) := by fun_prop
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.2) *
      ((β + 1) * (1 + p.2 * (p.1 - 1)) ^ (β - 1) -
        β * (1 + p.2 * (p.1 - 1)) ^ (β - 2))) W :=
    (contDiffOn_const.sub contDiffOn_snd).mul
      ((contDiffOn_const.mul (hlin.contDiffOn.rpow_const_of_ne fun _ hp ↦ ne_of_gt hp)).sub
        (contDiffOn_const.mul (hlin.contDiffOn.rpow_const_of_ne fun _ hp ↦ ne_of_gt hp)))
  exact (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val) (integrable_const 1) continuous_subtype_val
    (isOpen_lt continuous_const hlin.continuous) hG
    fun _ hy t ↦ one_add_t_mul_sub_one_pos' hy t.2).congr fun _ _ ↦ by
      simp [polyH_def, TauCeti.intervalIntegral_eq_integral_unitInterval]

end PolyHFactorization

/-! ### 3. Center Regularity and Monotonicity (`§2.6` Lemma `\ref{propostatic}`, `§4.2`) -/

section CenterRegularity

/-- Factorization of `polyRadialRHS` using `polyB β y = (1 - y)^2 * polyH β y`. -/
theorem polyRadialRHS_eq_polyH {γ β θ α r δ η : ℝ}
    (hβ : β ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    polyRadialRHS γ β θ α r δ η =
      (δ / η) ^ (1 - β) *
        (3 * (β - γ) * polyH β (δ / η) / η * ((η - δ) ^ 2 / r) -
          θ * r * η ^ (1 - γ) * δ * (η + α)) := by
  rw [polyRadialRHS_def, polyB_eq_sq_mul_polyH hβ (div_pos hδ hη)]
  have hsq : (1 - δ / η) ^ 2 * η = (η - δ) ^ 2 / η := by field_simp [hη.ne']
  congr 1
  calc 3 * (β - γ) / r * ((1 - δ / η) ^ 2 * polyH β (δ / η)) * η -
        θ * r * η ^ (1 - γ) * δ * (η + α)
      = 3 * (β - γ) / r * polyH β (δ / η) * ((1 - δ / η) ^ 2 * η) -
        θ * r * η ^ (1 - γ) * δ * (η + α) := by ring
    _ = 3 * (β - γ) * polyH β (δ / η) / η * ((η - δ) ^ 2 / r) -
        θ * r * η ^ (1 - γ) * δ * (η + α) := by rw [hsq]; ring

private lemma abs_le_of_deriv_bound_bootstrap {v δ : ℝ → ℝ} {r₁ K C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hv_cont : ContinuousOn v (Set.Icc 0 r₁)) (hv0 : v 0 = 0)
    (hKv : ∀ s ∈ Set.Icc 0 r₁, K * |v s| ≤ 1)
    (hw_der : ∀ s ∈ Set.Ioo 0 r₁, HasDerivAt (fun x ↦ x ^ 3 * v x) (-(s ^ 3 * deriv δ s)) s)
    (hδ_bdd : ∀ s ∈ Set.Ioo 0 r₁, |deriv δ s| ≤ K * (v s) ^ 2 / s + C₁ * s)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 r₁) : |v r| ≤ (3 * C₁ / 10) * r ^ 2 := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1.le⟩
    (hv_cont.mono (Set.Icc_subset_Icc_right hr.2)).abs
  set M : ℝ := |v s₀|
  have hMr : |v r| ≤ M := hmax ⟨hr.1.le, le_rfl⟩
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀pos
  · have hM0 : M = 0 := by simp [M, hv0]
    rw [hM0] at hMr; exact hMr.trans (by positivity)
  · let w : ℝ → ℝ := fun x ↦ x ^ 3 * v x
    let φ : ℝ → ℝ := fun x ↦ M * x ^ 3 / 3 + C₁ * x ^ 5 / 5
    have hw_cont : ContinuousOn w (Set.Icc 0 s₀) :=
      (continuous_id.pow 3).continuousOn.mul
        (hv_cont.mono (Set.Icc_subset_Icc_right (hs₀.2.trans hr.2)))
    have hφ_der : ∀ s : ℝ, HasDerivAt φ (M * s ^ 2 + C₁ * s ^ 4) s := fun s ↦
      ((((hasDerivAt_pow 3 s).const_mul M).div_const 3).congr_deriv (by ring)).add
        ((((hasDerivAt_pow 5 s).const_mul C₁).div_const 5).congr_deriv (by ring))
    have hbw : ∀ s ∈ Set.Ioo 0 s₀, |-(s ^ 3 * deriv δ s)| ≤ M * s ^ 2 + C₁ * s ^ 4 := fun s hs ↦ by
      have hsI : s ∈ Set.Ioo 0 r₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (hs₀.2.trans hr.2)⟩
      have hKv_le : K * (v s) ^ 2 ≤ M := by
        calc K * (v s) ^ 2 = (K * |v s|) * |v s| := by rw [← sq_abs (v s)]; ring
          _ ≤ 1 * M := mul_le_mul (hKv s ⟨hs.1.le, hsI.2.le⟩) (hmax ⟨hs.1.le, hs.2.le.trans hs₀.2⟩)
              (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      rw [abs_neg, abs_mul, abs_of_pos (pow_pos hs.1 3)]
      have h1 := mul_le_mul_of_nonneg_left (hδ_bdd s hsI) (pow_nonneg hs.1.le 3)
      have h2 : s ^ 3 * (K * (v s) ^ 2 / s + C₁ * s) ≤ s ^ 3 * (M / s + C₁ * s) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right hKv_le hs.1.le) le_rfl) (pow_nonneg hs.1.le 3)
      have h3 : s ^ 3 * (M / s + C₁ * s) = M * s ^ 2 + C₁ * s ^ 4 := by field_simp [hs.1.ne']
      linarith
    have hmono : ∀ (sgn : ℝ), |sgn| = 1 → MonotoneOn (fun x ↦ φ x + sgn * w x) (Set.Icc 0 s₀) :=
      fun sgn hsgn ↦ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₀)
        ((continuous_iff_continuousAt.mpr fun x ↦ (hφ_der x).continuousAt).continuousOn.add
          (continuousOn_const.mul hw_cont))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hφ_der s).add ((hw_der s ⟨hs.1, lt_of_lt_of_le hs.2 (hs₀.2.trans hr.2)⟩).const_mul
            sgn)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsb : |sgn * -(s ^ 3 * deriv δ s)| ≤ M * s ^ 2 + C₁ * s ^ 4 := by
            rw [abs_mul, hsgn, one_mul]; exact hbw s hs
          linarith [(abs_le.mp hsb).1])
    have h1 := hmono 1 (by norm_num) ⟨le_rfl, hs₀pos.le⟩ ⟨hs₀pos.le, le_rfl⟩ hs₀pos.le
    have h2 := hmono (-1) (by norm_num) ⟨le_rfl, hs₀pos.le⟩ ⟨hs₀pos.le, le_rfl⟩ hs₀pos.le
    simp only [φ, w, hv0, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      zero_div, add_zero, one_mul, neg_one_mul] at h1 h2
    have hw_le : s₀ ^ 3 * M ≤ M * s₀ ^ 3 / 3 + C₁ * s₀ ^ 5 / 5 := by
      have habs : |s₀ ^ 3 * v s₀| ≤ M * s₀ ^ 3 / 3 + C₁ * s₀ ^ 5 / 5 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      simpa [M, abs_mul, abs_of_pos (pow_pos hs₀pos 3)] using habs
    have hdiv : M ≤ M / 3 + (C₁ / 5) * s₀ ^ 2 := le_of_mul_le_mul_left (by
      linarith [show s₀ ^ 3 * (M / 3 + (C₁ / 5) * s₀ ^ 2) =
        M * s₀ ^ 3 / 3 + C₁ * s₀ ^ 5 / 5 by ring]) (pow_pos hs₀pos 3)
    have hs₀_sq : s₀ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hr.1]) hs₀.2
    exact hMr.trans (by nlinarith)

/-- Every regular solution of the polytropic radial ODE is automatically strongly regular, obeys
`|δ'(r)| ≤ C r` near `0`, and satisfies the exact center second-derivative limits
`δ'(r)/r → -θ δ(0)^(2-γ)(δ(0)+α)`, `(δ(r)-δ(0))/r² → -(1/2) θ δ(0)^(2-γ)(δ(0)+α)`, and
`η'(r)/r → -(3/5) θ δ(0)^(2-γ)(δ(0)+α)` (Lemma `\ref{propostatic}`(i) / §4.2). -/
theorem IsPolyRadialSol.stronglyRegular_and_secondDeriv {γ β θ α : ℝ} {R : WithTop ℝ}
    {δ : ℝ → ℝ} (hβ : β ≠ 0) (hsol : IsPolyRadialSol γ β θ α R δ) :
    IsStronglyRegularPolyRadialSol γ β θ α R δ ∧
    (∃ C > (0 : ℝ), ∃ r₁ > (0 : ℝ), (r₁ : WithTop ℝ) ≤ R ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) r₁, |deriv δ r| ≤ C * r) ∧
    Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 (-θ * (δ 0) ^ (2 - γ) * (δ 0 + α))) ∧
    Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0)
      (𝓝 (-(1 / 2) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α))) ∧
    Tendsto (fun r ↦ deriv (avgDensityStatic δ) r / r) (𝓝[>] 0)
      (𝓝 (-(3 / 5) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α))) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  let v : ℝ → ℝ := fun r ↦ η r - δ r
  let L : ℝ := -θ * (δ 0) ^ (2 - γ) * (δ 0 + α)
  have hδ0 : 0 < δ 0 := hsol.pos_zero
  have hη_cont : ContinuousOn η (staticInterval R) := hsol.continuousOn_avgDensityStatic
  have hv_cont : ContinuousOn v (staticInterval R) := hη_cont.sub hsol.2.1
  have hv0 : v 0 = 0 := by simp [v, η]
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hsol.1
  have hIcc_sub : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  let A : ℝ → ℝ := fun r ↦ (δ r / η r) ^ (1 - β) * (3 * (β - γ) * polyH β (δ r / η r) / η r)
  let B : ℝ → ℝ := fun r ↦ -(δ r / η r) ^ (1 - β) * (θ * (η r) ^ (1 - γ) * δ r * (η r + α))
  have hratio_pos : ∀ r ∈ Set.Icc 0 rₐ, 0 < δ r / η r := fun r hr ↦
    div_pos (hsol.2.2.2.1 r (hIcc_sub hr)) (hsol.avgDensityStatic_pos (hIcc_sub hr))
  have hratio_cont : ContinuousOn (fun r ↦ δ r / η r) (Set.Icc 0 rₐ) :=
    (hsol.2.1.mono hIcc_sub).div (hη_cont.mono hIcc_sub)
      fun r hr ↦ (hsol.avgDensityStatic_pos (hIcc_sub hr)).ne'
  have hA_cont : ContinuousOn A (Set.Icc 0 rₐ) :=
    (hratio_cont.rpow_const fun r hr ↦ Or.inl (hratio_pos r hr).ne').mul
      ((continuousOn_const.mul ((contDiffOn_polyH β).continuousOn.comp hratio_cont
        hratio_pos)).div (hη_cont.mono hIcc_sub)
        fun r hr ↦ (hsol.avgDensityStatic_pos (hIcc_sub hr)).ne')
  have hB_cont : ContinuousOn B (Set.Icc 0 rₐ) :=
    (hratio_cont.rpow_const fun r hr ↦ Or.inl (hratio_pos r hr).ne').neg.mul
      (((continuousOn_const.mul ((hη_cont.mono hIcc_sub).rpow_const fun r hr ↦
        Or.inl (hsol.avgDensityStatic_pos (hIcc_sub hr)).ne')).mul
        (hsol.2.1.mono hIcc_sub)).mul ((hη_cont.mono hIcc_sub).add continuousOn_const))
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨C₁₀, hC₁₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  set K : ℝ := max K₀ 1; set C₁ : ℝ := max C₁₀ 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨d, hd, hclose⟩ := Metric.continuousWithinAt_iff.1
    ((hv_cont.mono hIcc_sub) 0 ⟨le_rfl, hrₐpos.le⟩) (1 / K) (by positivity)
  let r₁ : ℝ := min (d / 2) rₐ
  have hr₁pos : 0 < r₁ := lt_min (half_pos hd) hrₐpos
  have hr₁le : r₁ ≤ rₐ := min_le_right _ _
  have hr₁R : (r₁ : WithTop ℝ) < R := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr₁le) hrₐR
  have hIcc1 : Set.Icc 0 r₁ ⊆ Set.Icc 0 rₐ := Set.Icc_subset_Icc_right hr₁le
  have hKv : ∀ s ∈ Set.Icc 0 r₁, K * |v s| ≤ 1 := fun s hs ↦ by
    have hdist : dist s 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd))
    exact (le_div_iff₀' hKpos).mp (by simpa [Real.dist_eq, hv0] using (hclose (hIcc1 hs) hdist).le)
  have hδ'_eq : ∀ s ∈ Set.Ioo 0 rₐ, deriv δ s = A s * ((v s) ^ 2 / s) + B s * s := fun s hs ↦ by
    have hsO : s ∈ staticIntervalOpen R := ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2)
      hrₐR.le⟩
    rw [(hsol.2.2.2.2 s hsO).deriv, polyRadialRHS_eq_polyH hβ
      (hsol.2.2.2.1 s (staticIntervalOpen_subset_staticInterval R hsO))
      (hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval R hsO))]
    dsimp only [A, B, v, η]; ring
  have hw_der : ∀ s ∈ Set.Ioo 0 r₁, HasDerivAt (fun x ↦ x ^ 3 * v x) (-(s ^ 3 * deriv δ s)) s :=
    fun s hs ↦ by
      have hsO : s ∈ staticIntervalOpen R := ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2)
        hr₁R.le⟩
      have hδd : HasDerivAt δ (deriv δ s) s := (hsol.2.2.2.2 s hsO).deriv ▸ hsol.2.2.2.2 s hsO
      refine ((hasDerivAt_pow 3 s).mul ((hsol.hasDerivAt_avgDensityStatic hsO).sub hδd)).congr_deriv
        ?_
      simp only [Pi.sub_apply]; field_simp [hs.1.ne']; ring
  have hδ_bdd : ∀ s ∈ Set.Ioo 0 r₁, |deriv δ s| ≤ K * (v s) ^ 2 / s + C₁ * s := fun s hs ↦ by
    have hsI : s ∈ Set.Icc 0 rₐ := hIcc1 ⟨hs.1.le, hs.2.le⟩
    rw [hδ'_eq s ⟨hs.1, lt_of_lt_of_le hs.2 hr₁le⟩]
    have h1 : |A s| ≤ K := (hK₀ s hsI).trans (le_max_left _ _)
    have h2 : |B s| ≤ C₁ := (hC₁₀ s hsI).trans (le_max_left _ _)
    calc |A s * ((v s) ^ 2 / s) + B s * s|
        ≤ |A s| * |(v s) ^ 2 / s| + |B s| * |s| := by
          rw [← abs_mul (A s), ← abs_mul (B s)]; exact abs_add_le _ _
      _ = |A s| * ((v s) ^ 2 / s) + |B s| * s := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hs.1.le), abs_of_pos hs.1]
      _ ≤ K * ((v s) ^ 2 / s) + C₁ * s := add_le_add
          (mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg _) hs.1.le))
          (mul_le_mul_of_nonneg_right h2 hs.1.le)
      _ = K * (v s) ^ 2 / s + C₁ * s := by ring
  have hv_quad : ∀ r ∈ Set.Ioc 0 r₁, |v r| ≤ (3 * C₁ / 10) * r ^ 2 := fun r hr ↦
    abs_le_of_deriv_bound_bootstrap hC₁pos.le (hv_cont.mono (hIcc1.trans hIcc_sub)) hv0 hKv
      hw_der hδ_bdd hr
  have hA_tend : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hA_cont
  have hB0 : B 0 = L := by
    simp only [B, L, η, avgDensityStatic_zero, div_self hδ0.ne', Real.one_rpow, neg_mul, one_mul]
    rw [show θ * δ 0 ^ (1 - γ) * δ 0 * (δ 0 + α) = θ * (δ 0 ^ (1 - γ) * δ 0) * (δ 0 + α) by ring,
      rpow_add_one_eq hδ0 (by ring : 1 - γ + 1 = 2 - γ)]
  have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 L) :=
    hB0 ▸ tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hB_cont
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hv_sq_tend : Tendsto (fun r : ℝ ↦ (v r) ^ 2 / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ ((3 * C₁ / 10) ^ 2) * r ^ 2) ?_
      (by simpa using (hid0.pow 2).const_mul ((3 * C₁ / 10) ^ 2))
    filter_upwards [Ioo_mem_nhdsGT hr₁pos] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      div_le_iff₀ (sq_pos_of_pos hr.1)]
    have hsq : (v r) ^ 2 ≤ ((3 * C₁ / 10) * r ^ 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv_quad r ⟨hr.1, hr.2.le⟩) 2
    linarith [show ((3 * C₁ / 10) * r ^ 2) ^ 2 = (3 * C₁ / 10) ^ 2 * r ^ 2 * r ^ 2 by ring]
  have hderiv_div : Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L) := by
    have hev : (fun r ↦ deriv δ r / r) =ᶠ[𝓝[>] 0] fun r ↦ A r * ((v r) ^ 2 / r ^ 2) + B r := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr; rw [hδ'_eq r hr]; field_simp [hr.1.ne']
    simpa using ((hA_tend.mul hv_sq_tend).add hB_tend).congr' hev.symm
  have hderiv_zero : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) := by
    have hev : deriv δ =ᶠ[𝓝[>] 0] fun r ↦ r * (deriv δ r / r) :=
      eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ (mul_div_cancel₀ _ hr.ne').symm
    simpa using (hid0.mul hderiv_div).congr' hev.symm
  have hδ0_t : Tendsto (fun r ↦ δ r - δ 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos (hsol.2.1.mono hIcc_sub)).sub
      (tendsto_const_nhds (x := δ 0))
  have hdelta_quad : Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos (f' := deriv δ) (g' := fun r ↦ 2 * r)
      (fun r hr ↦ by
        have hsO : r ∈ staticIntervalOpen R := ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2)
          hrₐR.le⟩
        exact ((hsol.2.2.2.2 r hsO).deriv ▸ hsol.2.2.2.2 r hsO).sub_const (δ 0))
      (fun r _ ↦ by simpa using hasDerivAt_pow 2 r) (fun r hr ↦ by have hp := hr.1; positivity)
      hδ0_t (by simpa using hid0.pow 2)
      ((hderiv_div.div_const 2).congr' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by ring))
  have heta_quad : Tendsto (fun r ↦ (η r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 ((3 / 10) * L)) := by
    have hfc : ContinuousOn (fun s ↦ (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
      ((hsol.2.1.mono hIcc_sub).sub continuousOn_const).mul (continuousOn_id.pow 2)
    have hFcont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
      Set.uIcc_of_le hrₐpos.le ▸ intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rw [Set.uIcc_of_le hrₐpos.le]; exact hfc.integrableOn_Icc)
    have hF0 : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hFcont
    have hlh := HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos
      (f' := fun r ↦ (δ r - δ 0) * r ^ 2) (g' := fun r ↦ 5 * r ^ 4)
      (fun r hr ↦ hasDerivAt_integral_zero_of_continuousOn_Ioo hfc hr)
      (fun r _ ↦ by simpa using hasDerivAt_pow 5 r) (fun r hr ↦ by have hp := hr.1; positivity)
      hF0 (by simpa using hid0.pow 5)
      ((hdelta_quad.div_const 5).congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦
        by field_simp [hr.ne']))
    have hev : (fun r ↦ (η r - δ 0) / r ^ 2) =ᶠ[𝓝[>] 0]
        fun r ↦ 3 * ((∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) / r ^ 5) := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
      have hsub_r : Set.Icc 0 r ⊆ staticInterval R :=
        (Set.Icc_subset_Icc_right hr.2.le).trans hIcc_sub
      have hi1 : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
        ((hsol.2.1.mono hsub_r).mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hr.1.le
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ δ 0 * s ^ 2) volume 0 r :=
        (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r
      have hdiff : ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2 =
          (∫ s in (0 : ℝ)..r, δ s * s ^ 2) - δ 0 * (r ^ 3 / 3) := by
        simp_rw [sub_mul]
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          integral_pow]; norm_num
      rw [hdiff]; dsimp only [η]; rw [avgDensityStatic_of_pos δ hr.1]; field_simp [hr.1.ne']
    exact (show 3 * (L / 2 / 5) = (3 / 10) * L by ring) ▸ (hlh.const_mul 3).congr' hev.symm
  have heta_deriv_div : Tendsto (fun r ↦ deriv η r / r) (𝓝[>] 0) (𝓝 ((3 / 5) * L)) := by
    have hev : (fun r ↦ deriv η r / r) =ᶠ[𝓝[>] 0]
        fun r ↦ 3 * ((δ r - δ 0) / r ^ 2 - (η r - δ 0) / r ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
      rw [(hsol.hasDerivAt_avgDensityStatic ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2)
        hrₐR.le⟩).deriv]
      dsimp only [η]; field_simp [hr.1.ne']; ring
    exact (show 3 * (L / 2 - (3 / 10) * L) = (3 / 5) * L by ring) ▸
      ((hdelta_quad.sub heta_quad).const_mul 3).congr' hev.symm
  have hhd0 : HasDerivWithinAt δ 0 (staticInterval R) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsub : staticInterval R \ {0} ⊆ Set.Ioi 0 := fun r hr ↦
      lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
    exact ((show Tendsto (fun r : ℝ ↦ r * ((δ r - δ 0) / r ^ 2)) (𝓝[>] 0) (𝓝 0) by
      simpa using hid0.mul hdelta_quad).mono_left (nhdsWithin_mono _ hsub)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        have hrpos : 0 < r := hsub hr; rw [slope_def_field, sub_zero]; field_simp [hrpos.ne'])
  have hderivW_eq_open : ∀ r ∈ staticIntervalOpen R,
      derivWithin δ (staticInterval R) r = deriv δ r := fun r hr ↦
    ((hsol.2.2.2.2 r hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_staticInterval r
      (staticIntervalOpen_subset_staticInterval R hr))).trans (hsol.2.2.2.2 r hr).deriv.symm
  have hC1 : ContDiffOn ℝ 1 δ (staticInterval R) :=
    (contDiffOn_one_iff_derivWithin uniqueDiffOn_staticInterval).mpr
      ⟨fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hhd0.differentiableWithinAt)
          fun hrp ↦ (hsol.2.2.2.2 r ⟨hrp, hr.2⟩).differentiableAt.differentiableWithinAt,
       fun r hr ↦ by
         rcases eq_or_lt_of_le hr.1 with rfl | hrpos
         · refine continuousWithinAt_zero_of_tendsto_nhdsGT ?_
           rw [hhd0.derivWithin (uniqueDiffOn_staticInterval 0 (zero_mem_staticInterval hsol.1))]
           exact hderiv_zero.congr' (eventually_of_mem (Ioo_mem_nhdsGT hrₐpos) fun s hs ↦
             (hderivW_eq_open s ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hrₐR.le⟩).symm)
         · have hrO : r ∈ staticIntervalOpen R := ⟨hrpos, hr.2⟩
           have hcO :=
             ((contDiffOn_one_iff_derivWithin (isOpen_staticIntervalOpen R).uniqueDiffOn).mp
               hsol.2.2.1).2
           have hev : derivWithin δ (staticInterval R) =ᶠ[𝓝 r]
               derivWithin δ (staticIntervalOpen R) :=
             eventually_of_mem ((isOpen_staticIntervalOpen R).mem_nhds hrO) fun s hs ↦ by
               rw [hderivW_eq_open s hs, derivWithin_of_isOpen (isOpen_staticIntervalOpen R) hs]
           exact ((hcO.continuousAt ((isOpen_staticIntervalOpen R).mem_nhds hrO)).congr
             hev.symm).continuousWithinAt⟩
  have hlin_bound : ∃ C > (0 : ℝ), ∃ r₂ > (0 : ℝ), (r₂ : WithTop ℝ) ≤ R ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) r₂, |deriv δ r| ≤ C * r := by
    obtain ⟨d₂, hd₂, hcl₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv_div 1 zero_lt_one
    refine ⟨|L| + 1, by positivity, min d₂ rₐ, lt_min hd₂ hrₐpos,
      le_trans (WithTop.coe_le_coe.mpr (min_le_right _ _)) hrₐR.le, fun r hr ↦ ?_⟩
    have hdist : dist r 0 < d₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact lt_of_lt_of_le hr.2 (min_le_left _ _)
    have habs : |deriv δ r / r - L| < 1 := by simpa [Real.dist_eq] using hcl₂ hr.1 hdist
    have hdiv_le : |deriv δ r / r| ≤ |L| + 1 := by
      calc |deriv δ r / r| = |(deriv δ r / r - L) + L| := by ring_nf
        _ ≤ |deriv δ r / r - L| + |L| := abs_add_le _ _
        _ ≤ |L| + 1 := by linarith
    rwa [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1] at hdiv_le
  exact ⟨⟨hsol, hC1, hderiv_zero⟩, hlin_bound, hderiv_div,
    (show L / 2 = -(1 / 2) * θ * δ 0 ^ (2 - γ) * (δ 0 + α) by dsimp [L]; ring) ▸ hdelta_quad,
    (show (3 / 5) * L = -(3 / 5) * θ * δ 0 ^ (2 - γ) * (δ 0 + α) by dsimp [L]; ring) ▸
      heta_deriv_div⟩

/-- Positivity of shear `δ(r) < avgDensityStatic δ r` and strict decrease
`deriv (avgDensityStatic δ) r < 0` on `(0, R)` whenever `β ≠ 0`, `θ > 0`, `α ≥ 0`
(Lemma `\ref{propostatic}`(ii) generalized to `α ≥ 0`). -/
theorem IsPolyRadialSol.lt_avgDensityStatic_and_deriv_neg {γ β θ α : ℝ} {R : WithTop ℝ}
    {δ : ℝ → ℝ} (hβ : β ≠ 0) (hθ : 0 < θ) (hα : 0 ≤ α)
    (hsol : IsPolyRadialSol γ β θ α R δ) :
    ∀ r ∈ staticIntervalOpen R, δ r < avgDensityStatic δ r ∧ deriv (avgDensityStatic δ) r < 0 := by
  let η : ℝ → ℝ := avgDensityStatic δ
  let v : ℝ → ℝ := fun r ↦ η r - δ r
  have hreg := hsol.stronglyRegular_and_secondDeriv hβ
  have hv_quad : Tendsto (fun r ↦ v r / r ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 5) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α))) := by
    obtain ⟨rₐ, hrₐ, hrₐR⟩ := exists_pos_lt_of_pos_withTop hsol.1
    have hev : (fun r ↦ v r / r ^ 2) =ᶠ[𝓝[>] 0] fun r ↦ -(deriv η r / r) / 3 := by
      filter_upwards [Ioo_mem_nhdsGT hrₐ] with r hr
      rw [(hsol.hasDerivAt_avgDensityStatic ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2)
        hrₐR.le⟩).deriv]
      dsimp only [η, v]; field_simp [hr.1.ne']
    have hlim : -(-(3 / 5) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α)) / 3 =
        (1 / 5) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α) := by ring
    exact (hlim ▸ (hreg.2.2.2.2.neg.div_const 3)).congr' hev.symm
  have hpos_lim : 0 < (1 / 5) * θ * (δ 0) ^ (2 - γ) * (δ 0 + α) := by
    have h1 := Real.rpow_pos_of_pos hsol.pos_zero (2 - γ)
    have h2 : 0 < δ 0 + α := by linarith [hsol.pos_zero]
    positivity
  obtain ⟨ε₀, hε₀, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (hv_quad.eventually (Ioi_mem_nhds hpos_lim))
  have hv_pos : ∀ r ∈ staticIntervalOpen R, 0 < v r := fun r hr ↦ by
    by_contra hle; push Not at hle
    let a : ℝ := min (ε₀ / 2) (r / 2)
    have ha_pos : 0 < a := lt_min (half_pos hε₀) (half_pos hr.1)
    have har : a < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr.1)
    let S : Set ℝ := {s ∈ Set.Icc a r | v s ≤ 0}
    have hv_Icc : ContinuousOn v (Set.Icc a r) :=
      (hsol.continuousOn_avgDensityStatic.sub hsol.2.1).mono fun s hs ↦
        ⟨ha_pos.le.trans hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hr.2⟩
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hv_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hs ↦ hs.1)
    obtain ⟨r₀, hr₀S, hr₀min⟩ := hS_comp.exists_isMinOn ⟨r, ⟨har.le, le_rfl⟩, hle⟩ continuousOn_id
    have hr₀O : r₀ ∈ staticIntervalOpen R :=
      ⟨ha_pos.trans_le hr₀S.1.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr₀S.1.2) hr.2⟩
    have hv_gt_left : ∀ s ∈ Set.Ioo 0 r₀, 0 < v s := fun s hs ↦ by
      by_cases hsa : s < a
      · have hsB : s ∈ Metric.ball 0 ε₀ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hsa.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀))
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos hs.1)).mp (hsmall ⟨hsB, hs.1⟩)
      · push Not at hsa; by_contra hsle; push Not at hsle
        have hmin : r₀ ≤ s := hr₀min ⟨⟨hsa, hs.2.le.trans hr₀S.1.2⟩, hsle⟩
        linarith [hs.2]
    have hv_r₀_ge : 0 ≤ v r₀ := ge_of_tendsto
      ((((hsol.continuousOn_avgDensityStatic.sub hsol.2.1).mono
        (staticIntervalOpen_subset_staticInterval R)).continuousAt
        ((isOpen_staticIntervalOpen R).mem_nhds hr₀O)).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀O.1) fun s hs ↦ (hv_gt_left s hs).le)
    have hv_r₀_eq : v r₀ = 0 := le_antisymm hr₀S.2 hv_r₀_ge
    have hδ_eq_η : δ r₀ = η r₀ := by dsimp only [v] at hv_r₀_eq; linarith
    have hηpos : 0 < η r₀ := hsol.avgDensityStatic_pos
      (staticIntervalOpen_subset_staticInterval R hr₀O)
    have hv_der : HasDerivAt v (θ * r₀ * (η r₀) ^ (2 - γ) * (η r₀ + α)) r₀ := by
      refine ((hsol.hasDerivAt_avgDensityStatic hr₀O).sub (hsol.2.2.2.2 r₀ hr₀O)).congr_deriv ?_
      change -(3 / r₀) * (η r₀ - δ r₀) - polyRadialRHS γ β θ α r₀ (δ r₀) (η r₀) = _
      rw [polyRadialRHS_def, hδ_eq_η, sub_self, mul_zero, zero_sub, div_self hηpos.ne',
        Real.one_rpow, polyB_one, mul_zero, zero_mul, zero_sub, one_mul, neg_neg,
        show θ * r₀ * η r₀ ^ (1 - γ) * η r₀ * (η r₀ + α) =
          θ * r₀ * (η r₀ ^ (1 - γ) * η r₀) * (η r₀ + α) by ring,
        rpow_add_one_eq hηpos (by ring : 1 - γ + 1 = 2 - γ)]
    have hv'_pos : 0 < θ * r₀ * (η r₀) ^ (2 - γ) * (η r₀ + α) := by
      have h1 := Real.rpow_pos_of_pos hηpos (2 - γ)
      have h2 : 0 < η r₀ + α := by linarith
      have hr₀p : 0 < r₀ := hr₀O.1; positivity
    have hv'_le : θ * r₀ * (η r₀) ^ (2 - γ) * (η r₀ + α) ≤ 0 := by
      have hsub : Set.Iio r₀ ⊆ ({r₀} : Set ℝ)ᶜ := fun _ hs ↦ ne_of_lt hs
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hv_der).mono_left (nhdsWithin_mono r₀ hsub)
      exact le_of_tendsto hsl <| Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀O.1) fun s hs ↦ by
        change slope v r₀ s ≤ 0; rw [slope_def_field, hv_r₀_eq, sub_zero]
        exact (div_neg_of_pos_of_neg (hv_gt_left s hs) (sub_neg.mpr hs.2)).le
    linarith
  intro r hr
  have hvpos : 0 < v r := hv_pos r hr
  refine ⟨by dsimp only [v] at hvpos; linarith, ?_⟩
  rw [(hsol.hasDerivAt_avgDensityStatic hr).deriv]
  have h3r : 0 < 3 / r := div_pos (by norm_num) hr.1
  dsimp only [η, v] at hvpos ⊢; nlinarith

end CenterRegularity


end Papers.arxiv_2104_11126
