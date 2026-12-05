module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Euler–Bernoulli Beam Operator with Local Degenerate Kelvin–Voigt Damping

This module formalizes the Hilbert-space operator setup of Section 2 in Fathi
Hassine, *Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt
damping* (`arXiv:2111.06431v1`):

1. **Degenerate damping hypotheses and piecewise coefficient (`(2.1)`, `(2.3)`)**:
   `DampingAssumption a α κ` and piecewise `b(x) = a(x) 𝟏_{(0, 1)}(x)`.
2. **Energy Hilbert space `ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)`**:
   Constructed canonically on `MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo (-1) 1))` via the
   isometric identification `u ↦ u''` onto the closed codimension-2 subspace of `L²(-1, 1; ℂ)`
   orthogonal to `1` and `x`.
3. **Second-order space `H²(-1, 1; ℂ)` and Kelvin–Voigt beam generator `𝒜` (`(2.2)`)**:
   `beamGenerator a` maps `(u, v) ↦ (v, -M'')` on
   `{(u, v) ∈ ℋ : v ∈ H₀²(-1, 1), M = u'' + b v'' ∈ H²(-1, 1)}`, encoding interface continuity
   of `u, u', v, v', M, M'` at `x = 0` (`(4.11)`–`(4.14)`).
4. **Transmission conditions (`(4.11)`–`(4.14)`) and dissipativity (`(4.5)`)**:
   Proves `beamDomain_transmission_conditions`, `Re ⟪𝒜 U, U⟫_ℋ = -∫_0^1 a(x) ‖v''(x)‖² dx ≤ 0`,
   and dissipativity of `𝒜`.

## Main declarations

* `DampingAssumption`, `DampingAssumptionUnrepaired`, `dampingCoeff`: damping hypotheses & `b(x)`.
* `BeamL2`, `BeamH2Zero`, `BeamEnergySpace`: canonical Hilbert spaces `L²(-1, 1; ℂ)`,
  `H₀²(-1, 1; ℂ)`, and `ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)`.
* `IsBeamH2Pair`, `IsInBeamH2`: second-order complex Sobolev space `H²(-1, 1; ℂ)`.
* `beamDomain`, `beamGenerator`: domain and first-order generator `𝒜`.
* `beamDomain_transmission_conditions`: interface transmission conditions at `x = 0`.
* `re_inner_beamGenerator_self`, `isDissipative_beamGenerator`: energy inner-product identity
  and dissipativity.

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 2 and Section 4):
  - `(2.1)`, `(2.3)`: `DampingAssumption`, `dampingCoeff`.
  - `(2.2)`: `BeamH2Zero`, `BeamEnergySpace`, `beamDomain`, `beamGenerator`.
  - `(4.5)`: `re_inner_beamGenerator_self`, `isDissipative_beamGenerator`.
  - `(4.11)`–`(4.14)`: `beamDomain_transmission_conditions`.

## Formalization notes

* The source text states `κ ≥ 0` and omits an explicit `L^∞(0, 1)` upper bound
  `BddAbove (a '' Ico (0 : ℝ) 1)`; `DampingAssumption` requires `0 < κ` and
  `BddAbove (a '' Ico (0 : ℝ) 1)`, while `DampingAssumptionUnrepaired` retains `0 ≤ κ` and omits
  `BddAbove` for the counterexamples in `MainTheorem.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology InnerProductSpace

/-! ### Section 1: Degenerate damping hypotheses and piecewise damping coefficient -/

section Damping

/-- Standing and local assumptions on the damping profile `a : ℝ → ℝ` on `[0, 1)`,
with strict positivity `0 < κ` and `L^∞(0, 1)` upper bound `BddAbove (a '' Ico (0 : ℝ) 1)`. -/
@[expose]
def DampingAssumption (a : ℝ → ℝ) (α κ : ℝ) : Prop :=
  0 < α ∧ α < 5 ∧ 0 < κ ∧
    (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) ∧
    MonotoneOn a (Ico (0 : ℝ) 1) ∧
    BddAbove (a '' Ico (0 : ℝ) 1) ∧
    ContinuousOn a (Ico (0 : ℝ) 1) ∧
    ContDiffOn ℝ 2 a (Ioo (0 : ℝ) 1) ∧
    Tendsto (fun x ↦ a x / x ^ α) (𝓝[>] 0) (𝓝 κ)

/-- Unfolding equation for `DampingAssumption`. -/
theorem dampingAssumption_def (a : ℝ → ℝ) (α κ : ℝ) :
    DampingAssumption a α κ =
      (0 < α ∧ α < 5 ∧ 0 < κ ∧
        (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) ∧
        MonotoneOn a (Ico (0 : ℝ) 1) ∧
        BddAbove (a '' Ico (0 : ℝ) 1) ∧
        ContinuousOn a (Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2 a (Ioo (0 : ℝ) 1) ∧
        Tendsto (fun x ↦ a x / x ^ α) (𝓝[>] 0) (𝓝 κ)) := rfl

/-- Literally stated hypotheses for the damping profile with `0 ≤ κ` (allowing `κ = 0`) and
without `BddAbove (a '' Ico (0 : ℝ) 1)`. -/
@[expose]
def DampingAssumptionUnrepaired (a : ℝ → ℝ) (α κ : ℝ) : Prop :=
  0 < α ∧ α < 5 ∧ 0 ≤ κ ∧
    (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) ∧
    MonotoneOn a (Ico (0 : ℝ) 1) ∧
    ContinuousOn a (Ico (0 : ℝ) 1) ∧
    ContDiffOn ℝ 2 a (Ioo (0 : ℝ) 1) ∧
    Tendsto (fun x ↦ a x / x ^ α) (𝓝[>] 0) (𝓝 κ)

/-- Unfolding equation for `DampingAssumptionUnrepaired`. -/
theorem dampingAssumptionUnrepaired_def (a : ℝ → ℝ) (α κ : ℝ) :
    DampingAssumptionUnrepaired a α κ =
      (0 < α ∧ α < 5 ∧ 0 ≤ κ ∧
        (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) ∧
        MonotoneOn a (Ico (0 : ℝ) 1) ∧
        ContinuousOn a (Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2 a (Ioo (0 : ℝ) 1) ∧
        Tendsto (fun x ↦ a x / x ^ α) (𝓝[>] 0) (𝓝 κ)) := rfl

/-- Every `DampingAssumption` satisfies `DampingAssumptionUnrepaired`. -/
theorem DampingAssumption.toUnrepaired {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ) :
    DampingAssumptionUnrepaired a α κ :=
  ⟨ha.1, ha.2.1, ha.2.2.1.le, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.2⟩

/-- Near `0⁺`, `DampingAssumption` implies `a x ≥ (κ / 2) * x ^ α`. -/
theorem DampingAssumption.eventually_ge_half_mul_rpow {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) :
    ∀ᶠ x in 𝓝[>] 0, (κ / 2) * x ^ α ≤ a x := by
  have hκ : 0 < κ := ha.2.2.1
  have hlim := ha.2.2.2.2.2.2.2.2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (κ / 2) (half_pos hκ)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with x hxball hxpos
  have hlt : κ / 2 < a x / x ^ α := by
    have hdist := hδ hxpos hxball
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hxpow : 0 < x ^ α := Real.rpow_pos_of_pos hxpos α
  exact (le_div_iff₀ hxpow).mp hlt.le

/-- Near `0⁺`, `DampingAssumption` implies `a x ≤ (2 * κ) * x ^ α`. -/
theorem DampingAssumption.eventually_le_two_mul_rpow {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) :
    ∀ᶠ x in 𝓝[>] 0, a x ≤ (2 * κ) * x ^ α := by
  have hκ : 0 < κ := ha.2.2.1
  have hlim := ha.2.2.2.2.2.2.2.2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim κ hκ
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with x hxball hxpos
  have hlt : a x / x ^ α < 2 * κ := by
    have hdist := hδ hxpos hxball
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hxpow : 0 < x ^ α := Real.rpow_pos_of_pos hxpos α
  exact (div_le_iff₀ hxpow).mp hlt.le

/-- `DampingAssumption` implies `0 < a x` for every `x ∈ (0, 1)`. -/
theorem DampingAssumption.pos_on_Ioo {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < a x := by
  have hκ : 0 < κ := ha.2.2.1
  have hmon := ha.2.2.2.2.1
  have hev := ha.eventually_ge_half_mul_rpow
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  set y := min (x / 2) (δ / 2)
  have hypos : 0 < y := lt_min (half_pos hx.1) (half_pos hδpos)
  have hyx : y ≤ x := (min_le_left _ _).trans (by linarith [hx.1])
  have hyd : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hypos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have hy_ge : (κ / 2) * y ^ α ≤ a y := hδ hyd hypos
  have hy_pos_val : 0 < (κ / 2) * y ^ α := mul_pos (half_pos hκ) (Real.rpow_pos_of_pos hypos α)
  exact (hy_pos_val.trans_le hy_ge).trans_le
    (hmon ⟨hypos.le, hyx.trans_lt hx.2⟩ ⟨hx.1.le, hx.2⟩ hyx)

/-- `DampingAssumption` gives a uniform upper bound `M_a > 0` on `[0, 1)`. -/
theorem DampingAssumption.exists_upper_bound {a : ℝ → ℝ} {α κ : ℝ} (ha : DampingAssumption a α κ) :
    ∃ M_a > 0, ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a := by
  obtain ⟨B, hB⟩ := ha.2.2.2.2.2.1
  refine ⟨max B 1, by positivity, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left B 1)⟩

/-- The localized Kelvin–Voigt damping coefficient `b(x)` on `(-1, 1)`, equal to `0` on `(-1, 0)`
and `a(x)` on `(0, 1)`. -/
@[expose]
def dampingCoeff (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then a x else 0

/-- Definitional formula for `dampingCoeff`. -/
theorem dampingCoeff_def (a : ℝ → ℝ) (x : ℝ) :
    dampingCoeff a x = if 0 < x then a x else 0 := rfl

@[simp, grind =]
theorem dampingCoeff_of_nonpos (a : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : dampingCoeff a x = 0 := by
  simp [dampingCoeff, not_lt.mpr hx]

@[simp, grind =]
theorem dampingCoeff_of_pos (a : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : dampingCoeff a x = a x := by
  simp [dampingCoeff, hx]

theorem dampingCoeff_nonneg {a : ℝ → ℝ} (ha : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) {x : ℝ}
    (hx : x < 1) : 0 ≤ dampingCoeff a x := by
  by_cases hpos : 0 < x
  · rw [dampingCoeff_of_pos a hpos]; exact ha x ⟨hpos.le, hx⟩
  · rw [dampingCoeff_of_nonpos a (not_lt.mp hpos)]

theorem aestronglyMeasurable_dampingCoeff {a : ℝ → ℝ} (ha : ContinuousOn a (Ico (0 : ℝ) 1)) :
    AEStronglyMeasurable (dampingCoeff a) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hpiece : dampingCoeff a = Set.indicator (Ioi (0 : ℝ)) a := by
    ext x
    by_cases hx : 0 < x
    · simp [hx]
    · simp [not_lt.mp hx]
  rw [hpiece, aestronglyMeasurable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hmono : Ioi (0 : ℝ) ∩ Ioo (-1 : ℝ) 1 ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1.le, hx.2.2⟩
  exact (ha.mono hmono).aestronglyMeasurable (measurableSet_Ioi.inter measurableSet_Ioo)

end Damping

/-! ### Section 2: Energy Hilbert space `ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)` -/

section EnergySpaces

/-- The Lebesgue measure restricted to `(-1, 1)`. -/
abbrev beamMeasure : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

theorem beamMeasure_def : beamMeasure = volume.restrict (Ioo (-1 : ℝ) 1) := rfl

/-- The complex Lebesgue space `L²(-1, 1; ℂ)` as a Mathlib `Lp` Hilbert space. -/
abbrev BeamL2 : Type := Lp ℂ 2 beamMeasure

private lemma isFiniteMeasure_beamMeasure : IsFiniteMeasure beamMeasure :=
  ⟨by simp [beamMeasure]⟩

private lemma integrable_beamL2 (g : BeamL2) : Integrable (fun x : ℝ ↦ g x) beamMeasure := by
  have : IsFiniteMeasure beamMeasure := isFiniteMeasure_beamMeasure
  exact (Lp.memLp g).integrable one_le_two

private lemma intervalIntegrable_beamL2 (g : BeamL2) {c d : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) (hd : d ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ g x) volume c d := by
  have hi : IntegrableOn (fun x : ℝ ↦ g x) (Ioo (-1) 1) volume := integrable_beamL2 g
  rcases le_total c d with hcd | hdc
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
    exact hi.mono_set (Ioo_subset_Ioo hc.1 hd.2)
  · refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hdc]
    exact hi.mono_set (Ioo_subset_Ioo hd.1 hc.2)

theorem memLp_coord_beamMeasure : MemLp (fun x : ℝ ↦ (x : ℂ)) 2 beamMeasure := by
  have : IsFiniteMeasure beamMeasure := isFiniteMeasure_beamMeasure
  refine (memLp_top_of_bound (by fun_prop) 1 ?_).mono_exponent (by norm_num)
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2.le⟩

/-- The constant function `1` in `L²(-1, 1; ℂ)`. -/
@[expose]
def beamConstOneL2 : BeamL2 :=
  MemLp.toLp (fun _ : ℝ ↦ (1 : ℂ)) (memLp_const (1 : ℂ))

/-- The coordinate function `x ↦ x` in `L²(-1, 1; ℂ)`. -/
@[expose]
def beamCoordL2 : BeamL2 :=
  MemLp.toLp (fun x : ℝ ↦ (x : ℂ)) memLp_coord_beamMeasure

/-- The continuous linear functional `g ↦ ∫_{-1}^1 g(x) dx` on `L²(-1, 1; ℂ)`. -/
@[expose]
def beamMomentZeroCLM : BeamL2 →L[ℂ] ℂ :=
  innerSL ℂ beamConstOneL2

theorem beamMomentZeroCLM_apply (g : BeamL2) :
    beamMomentZeroCLM g = ∫ x in Ioo (-1 : ℝ) 1, g x := by
  rw [beamMomentZeroCLM, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with x hx
  change g x * starRingEnd ℂ ((MemLp.toLp (fun _ : ℝ ↦ (1 : ℂ)) (memLp_const (1 : ℂ))) x) = g x
  rw [hx]; simp

/-- The continuous linear functional `g ↦ ∫_{-1}^1 x g(x) dx` on `L²(-1, 1; ℂ)`. -/
@[expose]
def beamMomentOneCLM : BeamL2 →L[ℂ] ℂ :=
  innerSL ℂ beamCoordL2

theorem beamMomentOneCLM_apply (g : BeamL2) :
    beamMomentOneCLM g = ∫ x in Ioo (-1 : ℝ) 1, (x : ℂ) * g x := by
  rw [beamMomentOneCLM, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp memLp_coord_beamMeasure] with x hx
  change g x * starRingEnd ℂ ((MemLp.toLp (fun x : ℝ ↦ (x : ℂ)) memLp_coord_beamMeasure) x) =
    (x : ℂ) * g x
  rw [hx, Complex.conj_ofReal, mul_comm]

/-- The closed codimension-2 subspace `{g ∈ L²(-1, 1; ℂ) : ∫_{-1}^1 g = 0 ∧ ∫_{-1}^1 x g = 0}`
corresponding to `u''` for `u ∈ H₀²(-1, 1; ℂ)`. -/
@[expose]
def beamSecondDerivSubmodule : Submodule ℂ BeamL2 :=
  LinearMap.ker beamMomentZeroCLM.toLinearMap ⊓ LinearMap.ker beamMomentOneCLM.toLinearMap

theorem isClosed_beamSecondDerivSubmodule : IsClosed (beamSecondDerivSubmodule : Set BeamL2) :=
  (isClosed_eq beamMomentZeroCLM.continuous continuous_const).inter
    (isClosed_eq beamMomentOneCLM.continuous continuous_const)

/-- Completeness of `beamSecondDerivSubmodule` in `BeamL2`. -/
instance instCompleteSpaceBeamSecondDeriv : CompleteSpace beamSecondDerivSubmodule :=
  isClosed_beamSecondDerivSubmodule.completeSpace_coe

/-- The clamped Sobolev Hilbert space `H₀²(-1, 1; ℂ)`, identified isometrically via `u ↦ u''`
with the closed codimension-2 subspace `beamSecondDerivSubmodule` of `L²(-1, 1; ℂ)`. -/
abbrev BeamH2Zero : Type := beamSecondDerivSubmodule

/-- The canonical first-derivative representative `u'(x) = ∫_{-1}^x u''(s) ds` of
`u ∈ H₀²(-1, 1; ℂ)`. -/
@[expose]
def BeamH2Zero.derivFun (u : BeamH2Zero) (x : ℝ) : ℂ :=
  ∫ s in (-1 : ℝ)..x, (u.1 : BeamL2) s

theorem BeamH2Zero.derivFun_def (u : BeamH2Zero) (x : ℝ) :
    u.derivFun x = ∫ s in (-1 : ℝ)..x, (u.1 : BeamL2) s := rfl

/-- The canonical function representative `u(x) = ∫_{-1}^x u'(t) dt` of `u ∈ H₀²(-1, 1; ℂ)`. -/
@[expose]
def BeamH2Zero.toFun (u : BeamH2Zero) (x : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..x, u.derivFun t

theorem BeamH2Zero.toFun_def (u : BeamH2Zero) (x : ℝ) :
    u.toFun x = ∫ t in (-1 : ℝ)..x, u.derivFun t := rfl

@[simp]
theorem BeamH2Zero.derivFun_neg_one (u : BeamH2Zero) : u.derivFun (-1) = 0 :=
  intervalIntegral.integral_same

@[simp]
theorem BeamH2Zero.toFun_neg_one (u : BeamH2Zero) : u.toFun (-1) = 0 :=
  intervalIntegral.integral_same

@[simp]
theorem BeamH2Zero.derivFun_one (u : BeamH2Zero) : u.derivFun 1 = 0 := by
  rw [BeamH2Zero.derivFun, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  have h0 : (u.1 : BeamL2) ∈ LinearMap.ker beamMomentZeroCLM.toLinearMap := u.2.1
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentZeroCLM_apply] at h0
  exact h0

theorem BeamH2Zero.continuousOn_derivFun (u : BeamH2Zero) :
    ContinuousOn u.derivFun (Icc (-1) 1) := by
  have hi : IntegrableOn (fun x : ℝ ↦ (u.1 : BeamL2) x) (Ioo (-1) 1) volume :=
    integrable_beamL2 u.1
  have hicc : IntegrableOn (fun x : ℝ ↦ (u.1 : BeamL2) x) (uIcc (-1) 1) volume := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hi.congr_set_ae Ioo_ae_eq_Icc.symm
  exact uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
    intervalIntegral.continuousOn_primitive_interval hicc

theorem BeamH2Zero.isInH1ZeroInterval_derivFun (u : BeamH2Zero) :
    TauCeti.IsInH1ZeroInterval (-1) 1 u.derivFun := by
  rw [TauCeti.isInH1ZeroInterval_iff]
  refine ⟨TauCeti.isInH1Interval_of_integral_eq_sub u.continuousOn_derivFun (Lp.memLp u.1)
    fun _ _ ↦ by rw [u.derivFun_neg_one, sub_zero]; rfl, u.derivFun_neg_one, u.derivFun_one⟩

theorem BeamH2Zero.deriv_derivFun_ae_eq (u : BeamH2Zero) :
    deriv u.derivFun =ᵐ[beamMeasure] (u.1 : BeamL2) := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      u.derivFun (fun x : ℝ ↦ (u.1 : BeamL2) x) 1 := by
    have h1 := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := (-1 : ℝ)) (b := 1)
      (integrable_beamL2 u.1)
    exact h1.congr_ae (Eventually.of_forall fun _ ↦ rfl)
  exact (u.isInH1ZeroInterval_derivFun.isInH1Interval.ae_eq_deriv hweak).symm

theorem BeamH2Zero.hasDerivAt_toFun (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt u.toFun (u.derivFun x) x := by
  have hcont : ContinuousOn u.derivFun (Icc (-1) 1) := u.continuousOn_derivFun
  have hint : IntervalIntegrable u.derivFun volume (-1) 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  exact intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hx.2.le))
    ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem BeamH2Zero.continuousOn_toFun (u : BeamH2Zero) :
    ContinuousOn u.toFun (Icc (-1) 1) := by
  have hicc : IntegrableOn u.derivFun (uIcc (-1) 1) volume := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact u.continuousOn_derivFun.integrableOn_Icc
  exact uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
    intervalIntegral.continuousOn_primitive_interval hicc

theorem BeamH2Zero.toFun_eq_integral_sub (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    u.toFun x = ∫ s in (-1 : ℝ)..x, ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s := by
  let w : ℝ → ℂ := fun s ↦ ((x - s : ℝ) : ℂ)
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 w :=
    TauCeti.isInH1Interval_of_contDiff
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ x - s))
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (-1 : ℂ) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ x - r) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id' s).const_sub x
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp
  have hsub : uIcc (-1 : ℝ) x ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right hx.2
  have hftc :=
    (u.isInH1ZeroInterval_derivFun.isInH1Interval.absolutelyContinuousOnInterval (by norm_num)).mono
      hsub
  have hw_ac := (hw_h1.absolutelyContinuousOnInterval (by norm_num)).mono hsub
  have hprod := hftc.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac
    ((u.isInH1ZeroInterval_derivFun.isInH1Interval.ae_hasDerivAt (by norm_num)).mono
      fun s hs hmem ↦ by
        rw [uIoc_of_le hx.1] at hmem
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        exact hs ⟨hmem.1, hmem.2.trans hx.2⟩)
    (Eventually.of_forall fun s _ ↦ hw_deriv s)
  simp only [u.derivFun_neg_one, w, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, mul_neg_one, intervalIntegral.integral_neg] at hprod
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc (-1) x →
      deriv u.derivFun s * ((x - s : ℝ) : ℂ) = ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae1 : deriv u.derivFun =ᵐ[volume.restrict (Ioo (-1) x)] fun s ↦ (u.1 : BeamL2) s :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) u.deriv_derivFun_ae_eq
    filter_upwards [hae1] with s hs
    rw [hs, mul_comm]
  have hint_eq := intervalIntegral.integral_congr_ae hae
  rw [hint_eq] at hprod
  change ∫ s in (-1 : ℝ)..x, u.derivFun s =
    ∫ s in (-1 : ℝ)..x, ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s
  linear_combination -hprod

@[simp]
theorem BeamH2Zero.toFun_one (u : BeamH2Zero) : u.toFun 1 = 0 := by
  rw [u.toFun_eq_integral_sub ⟨by norm_num, le_rfl⟩,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have h0 : (u.1 : BeamL2) ∈ LinearMap.ker beamMomentZeroCLM.toLinearMap := u.2.1
  have h1 : (u.1 : BeamL2) ∈ LinearMap.ker beamMomentOneCLM.toLinearMap := u.2.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentZeroCLM_apply] at h0
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, beamMomentOneCLM_apply] at h1
  have hint0 : IntegrableOn (fun s : ℝ ↦ (u.1 : BeamL2) s) (Ioo (-1) 1) volume :=
    integrable_beamL2 u.1
  have hint1 : IntegrableOn (fun s : ℝ ↦ (s : ℂ) * (u.1 : BeamL2) s) (Ioo (-1) 1) volume :=
    memLp_coord_beamMeasure.integrable_mul (p := 2) (q := 2) (Lp.memLp u.1)
  have heq : ∫ s in Ioo (-1 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (u.1 : BeamL2) s =
      (∫ s in Ioo (-1 : ℝ) 1, (u.1 : BeamL2) s) -
        ∫ s in Ioo (-1 : ℝ) 1, (s : ℂ) * (u.1 : BeamL2) s := by
    rw [← integral_sub hint0 hint1]
    congr 1; ext s; push_cast; ring
  rw [heq, h0, h1, sub_self]

theorem BeamH2Zero.isInH1ZeroInterval_toFun (u : BeamH2Zero) :
    TauCeti.IsInH1ZeroInterval (-1) 1 u.toFun := by
  rw [TauCeti.isInH1ZeroInterval_iff]
  exact ⟨TauCeti.isInH1Interval_of_integral_eq_sub u.continuousOn_toFun
      (TauCeti.isInL2Interval_iff.mp u.isInH1ZeroInterval_derivFun.isInH1Interval.isInL2Interval)
      fun _ _ ↦ by rw [u.toFun_neg_one, sub_zero]; rfl, u.toFun_neg_one, u.toFun_one⟩

/-- Canonical `L²(-1, 1; ℂ)` representative of `u ∈ H₀²(-1, 1; ℂ)`. -/
@[expose]
def BeamH2Zero.toBeamL2 (u : BeamH2Zero) : BeamL2 :=
  MemLp.toLp u.toFun
    (TauCeti.isInL2Interval_iff.mp u.isInH1ZeroInterval_toFun.isInH1Interval.isInL2Interval)

theorem BeamH2Zero.toBeamL2_ae_eq (u : BeamH2Zero) :
    (u.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] u.toFun :=
  MemLp.coeFn_toLp _

theorem BeamH2Zero.toFun_add (u v : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (u + v).toFun x = u.toFun x + v.toFun x := by
  rw [BeamH2Zero.toFun_eq_integral_sub (u + v) hx, u.toFun_eq_integral_sub hx,
    v.toFun_eq_integral_sub hx]
  have hi_u : IntervalIntegrable
      (fun s : ℝ ↦ ((x - s : ℝ) : ℂ) * (u.1 : BeamL2) s) volume (-1) x := by
    have h1 := intervalIntegrable_beamL2 u.1 ⟨le_rfl, by norm_num⟩ hx
    have hcont : Continuous fun s : ℝ ↦ ((x - s : ℝ) : ℂ) :=
      Complex.ofRealCLM.continuous.comp (continuous_const.sub continuous_id)
    exact h1.continuousOn_mul hcont.continuousOn
  have hi_v : IntervalIntegrable
      (fun s : ℝ ↦ ((x - s : ℝ) : ℂ) * (v.1 : BeamL2) s) volume (-1) x := by
    have h1 := intervalIntegrable_beamL2 v.1 ⟨le_rfl, by norm_num⟩ hx
    have hcont : Continuous fun s : ℝ ↦ ((x - s : ℝ) : ℂ) :=
      Complex.ofRealCLM.continuous.comp (continuous_const.sub continuous_id)
    exact h1.continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_add hi_u hi_v]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
    (Lp.coeFn_add u.1 v.1)
  filter_upwards [hae] with s hs
  change ((x - s : ℝ) : ℂ) * ((u.1 + v.1 : BeamL2) s) = _
  rw [hs]; simp [mul_add]

theorem BeamH2Zero.toFun_smul (c : ℂ) (u : BeamH2Zero) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (c • u).toFun x = c * u.toFun x := by
  rw [BeamH2Zero.toFun_eq_integral_sub (c • u) hx, u.toFun_eq_integral_sub hx,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
    (Lp.coeFn_smul c u.1)
  filter_upwards [hae] with s hs
  change ((x - s : ℝ) : ℂ) * ((c • u.1 : BeamL2) s) = _
  rw [hs]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem BeamH2Zero.toBeamL2_add (u v : BeamH2Zero) :
    (u + v).toBeamL2 = u.toBeamL2 + v.toBeamL2 := by
  apply Lp.ext
  filter_upwards [(u + v).toBeamL2_ae_eq, Lp.coeFn_add u.toBeamL2 v.toBeamL2,
    u.toBeamL2_ae_eq, v.toBeamL2_ae_eq,
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
      BeamH2Zero.toFun_add u v (Ioo_subset_Icc_self hx))] with x h1 h2 h3 h4 h5
  rw [h1, h5, ← h3, ← h4]
  exact h2.symm

theorem BeamH2Zero.toBeamL2_smul (c : ℂ) (u : BeamH2Zero) :
    (c • u).toBeamL2 = c • u.toBeamL2 := by
  apply Lp.ext
  filter_upwards [(c • u).toBeamL2_ae_eq, Lp.coeFn_smul c u.toBeamL2,
    u.toBeamL2_ae_eq,
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
      BeamH2Zero.toFun_smul c u (Ioo_subset_Icc_self hx))] with x h1 h2 h3 h4
  rw [h1, h4, ← h3]
  exact h2.symm

private theorem eq_on_Ioo_of_ae_eq_beamMeasure {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ioo (-1 : ℝ) 1)) (hg : ContinuousOn g (Ioo (-1 : ℝ) 1))
    (hae : f =ᵐ[beamMeasure] g) : ∀ x ∈ Ioo (-1 : ℝ) 1, f x = g x := by
  intro x hx
  by_contra hne
  have hcont_sub : ContinuousOn (fun y ↦ f y - g y) (Ioo (-1 : ℝ) 1) := hf.sub hg
  have hopen : IsOpen {y ∈ Ioo (-1 : ℝ) 1 | f y ≠ g y} := by
    have heq : {y ∈ Ioo (-1 : ℝ) 1 | f y ≠ g y} =
        Ioo (-1 : ℝ) 1 ∩ (fun y ↦ f y - g y) ⁻¹' {0}ᶜ := by
      ext y; simp [sub_eq_zero]
    rw [heq]
    exact hcont_sub.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hpos : 0 < volume {y ∈ Ioo (-1 : ℝ) 1 | f y ≠ g y} :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hnull : volume {y ∈ Ioo (-1 : ℝ) 1 | f y ≠ g y} = 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
    exact measure_mono_null (fun y (hy : y ∈ Ioo (-1 : ℝ) 1 ∧ f y ≠ g y) ↦ by
      simp only [mem_ofPred_eq, not_imp]
      exact ⟨hy.1, hy.2⟩) hae
  exact hpos.ne' hnull

theorem BeamH2Zero.eq_zero_of_toFun_ae_eq_zero {u : BeamH2Zero}
    (h : u.toFun =ᵐ[beamMeasure] 0) : u = 0 := by
  have hzero_Ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, u.toFun x = 0 :=
    eq_on_Ioo_of_ae_eq_beamMeasure (u.continuousOn_toFun.mono Ioo_subset_Icc_self)
      continuousOn_const h
  have hderiv_Ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, u.derivFun x = 0 := fun x hx ↦ by
    have hd := u.hasDerivAt_toFun hx
    have hd0 : HasDerivAt u.toFun 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hzero_Ioo y hy)
    exact hd.unique hd0
  have hd2_ae : (u.1 : BeamL2) =ᵐ[beamMeasure] ((0 : BeamL2) : ℝ → ℂ) := by
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 beamMeasure).symm
    filter_upwards [u.deriv_derivFun_ae_eq,
      (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        have hd0 : HasDerivAt u.derivFun 0 x :=
          (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hderiv_Ioo y hy)
        exact hd0.deriv)] with x h1 h2
    rw [← h1, h2]; rfl
  exact Subtype.ext (Lp.ext hd2_ae)

theorem BeamH2Zero.eq_of_toBeamL2_ae_eq {u v : BeamH2Zero}
    (h : (u.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] (v.toBeamL2 : ℝ → ℂ)) : u = v := by
  rw [← sub_eq_zero]
  apply BeamH2Zero.eq_zero_of_toFun_ae_eq_zero
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hu := (ae_restrict_iff' measurableSet_Ioo).mp u.toBeamL2_ae_eq
  have hv := (ae_restrict_iff' measurableSet_Ioo).mp v.toBeamL2_ae_eq
  have hh := (ae_restrict_iff' measurableSet_Ioo).mp h
  filter_upwards [hu, hv, hh] with x h2 h3 h4 hx
  have hneg : (-v).toFun x = -v.toFun x := by
    simpa using BeamH2Zero.toFun_smul (-1) v (Ioo_subset_Icc_self hx)
  change (u - v).toFun x = 0
  rw [sub_eq_add_neg, BeamH2Zero.toFun_add u (-v) (Ioo_subset_Icc_self hx), hneg,
    ← h2 hx, ← h3 hx, h4 hx, add_neg_cancel]

/-- The energy Hilbert space `ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)` endowed with the inner product
`⟪(u, v), (ũ, ṽ)⟫_ℋ = ∫_{-1}^1 u'' \overline{ũ''} dx + ∫_{-1}^1 v \overline{ṽ} dx`. -/
abbrev BeamEnergySpace : Type := WithLp 2 (BeamH2Zero × BeamL2)

end EnergySpaces

/-! ### Section 3: Second-order space `H²(-1, 1; ℂ)` and Kelvin–Voigt beam generator `𝒜` -/

section Generator

/-- Pair predicate `(M, M')` witnessing that `M` is the primitive of `M' ∈ H¹(-1, 1; ℂ)` on
`[-1, 1]`, so `M ∈ H²(-1, 1; ℂ)` with `C¹([-1, 1])` representative `(M, M')`. -/
@[expose]
def IsBeamH2Pair (M M' : ℝ → ℂ) : Prop :=
  (∀ x ∈ Icc (-1 : ℝ) 1, M x = M (-1) + ∫ s in (-1 : ℝ)..x, M' s) ∧
    TauCeti.IsInH1Interval (-1) 1 M'

/-- Membership predicate for `H²(-1, 1; ℂ)`. -/
@[expose]
def IsInBeamH2 (M : ℝ → ℂ) : Prop :=
  ∃ M' : ℝ → ℂ, IsBeamH2Pair M M'

theorem isBeamH2Pair_zero : IsBeamH2Pair 0 0 :=
  ⟨fun _ _ ↦ by simp, TauCeti.isInH1Interval_zero (-1) 1⟩

theorem IsBeamH2Pair.add {M₁ M₁' M₂ M₂' : ℝ → ℂ} (h₁ : IsBeamH2Pair M₁ M₁')
    (h₂ : IsBeamH2Pair M₂ M₂') : IsBeamH2Pair (M₁ + M₂) (M₁' + M₂') := by
  refine ⟨fun x hx ↦ ?_, h₁.2.add h₂.2⟩
  simp only [Pi.add_apply]
  rw [h₁.1 x hx, h₂.1 x hx, intervalIntegral.integral_add
    ((h₁.2.isInL2Interval.intervalIntegrable (by norm_num)).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hx.2))
    ((h₂.2.isInL2Interval.intervalIntegrable (by norm_num)).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right hx.2))]
  ring

theorem IsBeamH2Pair.const_smul {M M' : ℝ → ℂ} (h : IsBeamH2Pair M M') (c : ℂ) :
    IsBeamH2Pair (c • M) (c • M') := by
  refine ⟨fun x hx ↦ ?_, h.2.const_smul c⟩
  simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, h.1 x hx]
  ring

theorem IsBeamH2Pair.isInH1Interval {M M' : ℝ → ℂ} (h : IsBeamH2Pair M M') :
    TauCeti.IsInH1Interval (-1) 1 M := by
  have hcont : ContinuousOn M (Icc (-1) 1) := by
    have hprim : ContinuousOn (fun x ↦ ∫ s in (-1 : ℝ)..x, M' s) (Icc (-1) 1) := by
      have hicc : IntegrableOn M' (uIcc (-1) 1) volume := by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact h.2.continuousOn.integrableOn_Icc
      exact uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval hicc
    exact (continuousOn_const.add hprim).congr fun x hx ↦ h.1 x hx
  exact TauCeti.isInH1Interval_of_integral_eq_sub hcont
    (TauCeti.isInL2Interval_iff.mp h.2.isInL2Interval)
    fun t ht ↦ by rw [h.1 t (Ioo_subset_Icc_self ht), add_sub_cancel_left]

theorem IsBeamH2Pair.deriv_eq_on_Ioo {M M' : ℝ → ℂ} (h : IsBeamH2Pair M M')
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv M x = M' x := by
  have hint : IntervalIntegrable M' volume (-1) 1 :=
    h.2.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hd : HasDerivAt (fun t ↦ M (-1) + ∫ s in (-1 : ℝ)..t, M' s) (M' x) x :=
    (intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right hx.2.le))
      ((h.2.continuousOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (h.2.continuousOn.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add (M (-1))
  exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
    fun t ht ↦ h.1 t (Ioo_subset_Icc_self ht))).deriv

theorem IsBeamH2Pair.deriv_deriv_ae_eq {M₁ M₁' M₂ M₂' : ℝ → ℂ}
    (h₁ : IsBeamH2Pair M₁ M₁') (h₂ : IsBeamH2Pair M₂ M₂')
    (hae : M₁ =ᵐ[beamMeasure] M₂) :
    deriv M₁' =ᵐ[beamMeasure] deriv M₂' := by
  have hM_eq_Ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, M₁ x = M₂ x :=
    eq_on_Ioo_of_ae_eq_beamMeasure
      (h₁.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self)
      (h₂.isInH1Interval.continuousOn.mono Ioo_subset_Icc_self) hae
  have hM'_eq_Ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, M₁' x = M₂' x := fun x hx ↦ by
    rw [← h₁.deriv_eq_on_Ioo hx, ← h₂.deriv_eq_on_Ioo hx]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hM_eq_Ioo)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hM'_eq_Ioo)

/-- Predicate characterizing membership in `𝒟(𝒜)`. -/
@[expose]
def IsBeamDomainElement (a : ℝ → ℝ) (U : BeamEnergySpace) : Prop :=
  ∃ (vH : BeamH2Zero) (M M' : ℝ → ℂ),
    (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp U).2 : ℝ → ℂ) ∧
    IsBeamH2Pair M M' ∧
    M =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp U).1.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x

/-- The domain `𝒟(𝒜)` of the Kelvin–Voigt beam operator. -/
@[expose]
def beamDomain (a : ℝ → ℝ) : Submodule ℂ BeamEnergySpace where
  carrier := {U | IsBeamDomainElement a U}
  zero_mem' := ⟨0, 0, 0, by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (0 : BeamH2Zero).toBeamL2_ae_eq
    have h2 := (ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_zero ℂ 2 beamMeasure)
    filter_upwards [h1, h2] with x hx1 hx2 hx
    have h0 : (WithLp.ofLp (0 : BeamEnergySpace)).2 = (0 : BeamL2) := rfl
    have hfun0 : (0 : BeamH2Zero).toFun x = 0 := by
      simpa using BeamH2Zero.toFun_smul 0 0 (Ioo_subset_Icc_self hx)
    rw [hx1 hx, hfun0, h0, hx2 hx]; rfl, isBeamH2Pair_zero, by
    filter_upwards [Lp.coeFn_zero ℂ 2 beamMeasure] with x h1
    have h0u : (WithLp.ofLp (0 : BeamEnergySpace)).1.1 = (0 : BeamL2) := rfl
    have h0v : ((0 : BeamH2Zero).1 : BeamL2) = (0 : BeamL2) := rfl
    change (0 : ℂ) = ((WithLp.ofLp (0 : BeamEnergySpace)).1.1 : BeamL2) x +
      (dampingCoeff a x : ℂ) * (((0 : BeamH2Zero).1 : BeamL2) x)
    rw [h0u, h0v, h1]; simp⟩
  add_mem' := by
    rintro U₁ U₂ ⟨v₁, M₁, M₁', hv₁, hM₁, heq₁⟩ ⟨v₂, M₂, M₂', hv₂, hM₂, heq₂⟩
    refine ⟨v₁ + v₂, M₁ + M₂, M₁' + M₂', ?_, hM₁.add hM₂, ?_⟩
    · rw [BeamH2Zero.toBeamL2_add]
      filter_upwards [Lp.coeFn_add v₁.toBeamL2 v₂.toBeamL2, hv₁, hv₂,
        Lp.coeFn_add (WithLp.ofLp U₁).2 (WithLp.ofLp U₂).2] with x h1 h2 h3 h4
      change ((v₁.toBeamL2 + v₂.toBeamL2 : BeamL2) x) =
        (((WithLp.ofLp U₁).2 + (WithLp.ofLp U₂).2 : BeamL2) x)
      rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]
    · filter_upwards [heq₁, heq₂,
        Lp.coeFn_add (WithLp.ofLp U₁).1.1 (WithLp.ofLp U₂).1.1,
        Lp.coeFn_add v₁.1 v₂.1] with x h1 h2 h3 h4
      change M₁ x + M₂ x = (((WithLp.ofLp U₁).1.1 + (WithLp.ofLp U₂).1.1 : BeamL2) x) +
        (dampingCoeff a x : ℂ) * ((v₁.1 + v₂.1 : BeamL2) x)
      rw [h1, h2, h3, h4]; simp [mul_add]; ring
  smul_mem' := by
    rintro c U ⟨vH, M, M', hv, hM, heq⟩
    refine ⟨c • vH, c • M, c • M', ?_, hM.const_smul c, ?_⟩
    · rw [BeamH2Zero.toBeamL2_smul]
      filter_upwards [Lp.coeFn_smul c vH.toBeamL2, hv,
        Lp.coeFn_smul c (WithLp.ofLp U).2] with x h1 h2 h3
      change ((c • vH.toBeamL2 : BeamL2) x) = ((c • (WithLp.ofLp U).2 : BeamL2) x)
      rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply]
    · filter_upwards [heq, Lp.coeFn_smul c (WithLp.ofLp U).1.1,
        Lp.coeFn_smul c vH.1] with x h1 h2 h3
      change c * M x = ((c • (WithLp.ofLp U).1.1 : BeamL2) x) +
        (dampingCoeff a x : ℂ) * ((c • vH.1 : BeamL2) x)
      rw [h1, h2, h3]; simp; ring

theorem mem_beamDomain_iff {a : ℝ → ℝ} {U : BeamEnergySpace} :
    U ∈ beamDomain a ↔ IsBeamDomainElement a U := Iff.rfl

private theorem beamGenerator_wellDefined {a : ℝ → ℝ} {U₁ U₂ : BeamEnergySpace}
    (hU : U₁ = U₂) {v₁ v₂ : BeamH2Zero} {M₁ M₁' M₂ M₂' : ℝ → ℂ}
    (hv₁ : (v₁.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp U₁).2 : ℝ → ℂ))
    (hp₁ : IsBeamH2Pair M₁ M₁')
    (heq₁ : M₁ =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp U₁).1.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (v₁.1 : BeamL2) x)
    (hv₂ : (v₂.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp U₂).2 : ℝ → ℂ))
    (hp₂ : IsBeamH2Pair M₂ M₂')
    (heq₂ : M₂ =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp U₂).1.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (v₂.1 : BeamL2) x) :
    (WithLp.toLp 2 (v₁, -MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv) : BeamEnergySpace) =
      WithLp.toLp 2 (v₂, -MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv) := by
  subst hU
  have hv_eq : v₁ = v₂ := BeamH2Zero.eq_of_toBeamL2_ae_eq (hv₁.trans hv₂.symm)
  have hM_ae : M₁ =ᵐ[beamMeasure] M₂ := by
    filter_upwards [heq₁, heq₂] with x h1 h2
    rw [h1, h2, hv_eq]
  have hM''_ae := IsBeamH2Pair.deriv_deriv_ae_eq hp₁ hp₂ hM_ae
  apply WithLp.ofLp_injective 2
  refine Prod.ext hv_eq ?_
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv),
    MemLp.coeFn_toLp hp₁.2.memLp_deriv,
    Lp.coeFn_neg (MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv),
    MemLp.coeFn_toLp hp₂.2.memLp_deriv, hM''_ae] with x h1 h2 h3 h4 h5
  change (-MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv : BeamL2) x =
    (-MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv : BeamL2) x
  rw [h1, Pi.neg_apply, h2, h3, Pi.neg_apply, h4, h5]

private theorem beamGenerator_map_add (a : ℝ → ℝ) (U₁ U₂ : beamDomain a) :
    (let hex := mem_beamDomain_iff.mp (U₁ + U₂).2
     let vH : BeamH2Zero := Classical.choose hex
     let hM : ∃ _ _, _ := Classical.choose_spec hex
     let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
     let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
     WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)) =
    (let hex := mem_beamDomain_iff.mp U₁.2
     let vH : BeamH2Zero := Classical.choose hex
     let hM : ∃ _ _, _ := Classical.choose_spec hex
     let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
     let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
     WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)) +
    (let hex := mem_beamDomain_iff.mp U₂.2
     let vH : BeamH2Zero := Classical.choose hex
     let hM : ∃ _ _, _ := Classical.choose_spec hex
     let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
     let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
     WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)) := by
  have hspec₁ := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp U₁.2)))
  have hspec₂ := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp U₂.2)))
  have hspec₁₂ := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp (U₁ + U₂).2)))
  obtain ⟨v₁, M₁, M₁', hv₁, hp₁, heq₁⟩ := mem_beamDomain_iff.mp U₁.2
  obtain ⟨v₂, M₂, M₂', hv₂, hp₂, heq₂⟩ := mem_beamDomain_iff.mp U₂.2
  rw [beamGenerator_wellDefined rfl hspec₁.1 hspec₁.2.1 hspec₁.2.2 hv₁ hp₁ heq₁,
    beamGenerator_wellDefined rfl hspec₂.1 hspec₂.2.1 hspec₂.2.2 hv₂ hp₂ heq₂]
  have hv12 : ((v₁ + v₂).toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp ((U₁ + U₂ : beamDomain a) : BeamEnergySpace)).2 : ℝ → ℂ) := by
    rw [BeamH2Zero.toBeamL2_add]
    filter_upwards [Lp.coeFn_add v₁.toBeamL2 v₂.toBeamL2, hv₁, hv₂,
      Lp.coeFn_add (WithLp.ofLp U₁.1).2 (WithLp.ofLp U₂.1).2] with x h1 h2 h3 h4
    change ((v₁.toBeamL2 + v₂.toBeamL2 : BeamL2) x) =
      (((WithLp.ofLp U₁.1).2 + (WithLp.ofLp U₂.1).2 : BeamL2) x)
    rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]
  have heq12 : M₁ + M₂ =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp ((U₁ + U₂ : beamDomain a) : BeamEnergySpace)).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * ((v₁ + v₂).1 : BeamL2) x := by
    filter_upwards [heq₁, heq₂, Lp.coeFn_add (WithLp.ofLp U₁.1).1.1 (WithLp.ofLp U₂.1).1.1,
      Lp.coeFn_add v₁.1 v₂.1] with x h1 h2 h3 h4
    change M₁ x + M₂ x = (((WithLp.ofLp U₁.1).1.1 + (WithLp.ofLp U₂.1).1.1 : BeamL2) x) +
      (dampingCoeff a x : ℂ) * ((v₁.1 + v₂.1 : BeamL2) x)
    rw [h1, h2, h3, h4]; simp [mul_add]; ring
  have hderiv_add : deriv (M₁' + M₂') =ᵐ[beamMeasure] fun x ↦ deriv M₁' x + deriv M₂' x := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hp₁.2.ae_hasDerivAt (by norm_num),
      hp₂.2.ae_hasDerivAt (by norm_num)] with x hd1 hd2 hx
    have hmem : x ∈ uIoc (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)]; exact ⟨hx.1, hx.2.le⟩
    exact ((hd1 hmem).add (hd2 hmem)).deriv
  rw [beamGenerator_wellDefined rfl hspec₁₂.1 hspec₁₂.2.1 hspec₁₂.2.2 hv12
    (hp₁.add hp₂) heq12]
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (MemLp.toLp (deriv (M₁' + M₂')) (hp₁.add hp₂).2.memLp_deriv),
    MemLp.coeFn_toLp (hp₁.add hp₂).2.memLp_deriv,
    Lp.coeFn_add (-MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv)
      (-MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv),
    Lp.coeFn_neg (MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv),
    Lp.coeFn_neg (MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv),
    MemLp.coeFn_toLp hp₁.2.memLp_deriv,
    MemLp.coeFn_toLp hp₂.2.memLp_deriv, hderiv_add] with x h1 h2 h3 h4 h5 h6 h7 h8
  change (-MemLp.toLp (deriv (M₁' + M₂')) (hp₁.add hp₂).2.memLp_deriv : BeamL2) x =
    ((-MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv +
      -MemLp.toLp (deriv M₂') hp₂.2.memLp_deriv : BeamL2) x)
  rw [h1, Pi.neg_apply, h2, h3, Pi.add_apply, h4, Pi.neg_apply, h5, Pi.neg_apply,
    h6, h7, h8]
  ring

private theorem beamGenerator_map_smul (a : ℝ → ℝ) (c : ℂ) (U : beamDomain a) :
    (let hex := mem_beamDomain_iff.mp (c • U).2
     let vH : BeamH2Zero := Classical.choose hex
     let hM : ∃ _ _, _ := Classical.choose_spec hex
     let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
     let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
     WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)) =
    RingHom.id ℂ c •
    (let hex := mem_beamDomain_iff.mp U.2
     let vH : BeamH2Zero := Classical.choose hex
     let hM : ∃ _ _, _ := Classical.choose_spec hex
     let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
     let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
     WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)) := by
  have hspec₁ := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp U.2)))
  have hspecc := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp (c • U).2)))
  obtain ⟨v₁, M₁, M₁', hv₁, hp₁, heq₁⟩ := mem_beamDomain_iff.mp U.2
  rw [beamGenerator_wellDefined rfl hspec₁.1 hspec₁.2.1 hspec₁.2.2 hv₁ hp₁ heq₁]
  have hvc : ((c • v₁).toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp ((c • U : beamDomain a) : BeamEnergySpace)).2 : ℝ → ℂ) := by
    rw [BeamH2Zero.toBeamL2_smul]
    filter_upwards [Lp.coeFn_smul c v₁.toBeamL2, hv₁,
      Lp.coeFn_smul c (WithLp.ofLp U.1).2] with x h1 h2 h3
    change ((c • v₁.toBeamL2 : BeamL2) x) = ((c • (WithLp.ofLp U.1).2 : BeamL2) x)
    rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply]
  have heqc : c • M₁ =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp ((c • U : beamDomain a) : BeamEnergySpace)).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * ((c • v₁).1 : BeamL2) x := by
    filter_upwards [heq₁, Lp.coeFn_smul c (WithLp.ofLp U.1).1.1,
      Lp.coeFn_smul c v₁.1] with x h1 h2 h3
    change c * M₁ x = ((c • (WithLp.ofLp U.1).1.1 : BeamL2) x) +
      (dampingCoeff a x : ℂ) * ((c • v₁.1 : BeamL2) x)
    rw [h1, h2, h3]; simp; ring
  have hderiv_smul : deriv (c • M₁') =ᵐ[beamMeasure] fun x ↦ c * deriv M₁' x := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hp₁.2.ae_hasDerivAt (by norm_num)] with x hd1 hx
    have hmem : x ∈ uIoc (-1 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num)]; exact ⟨hx.1, hx.2.le⟩
    simpa using ((hd1 hmem).const_smul c).deriv
  rw [beamGenerator_wellDefined rfl hspecc.1 hspecc.2.1 hspecc.2.2 hvc
    (hp₁.const_smul c) heqc]
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_neg (MemLp.toLp (deriv (c • M₁')) (hp₁.const_smul c).2.memLp_deriv),
    MemLp.coeFn_toLp (hp₁.const_smul c).2.memLp_deriv,
    Lp.coeFn_smul (RingHom.id ℂ c) (-MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv),
    Lp.coeFn_neg (MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv),
    MemLp.coeFn_toLp hp₁.2.memLp_deriv, hderiv_smul] with x h1 h2 h3 h4 h5 h6
  change (-MemLp.toLp (deriv (c • M₁')) (hp₁.const_smul c).2.memLp_deriv : BeamL2) x =
    ((RingHom.id ℂ c • -MemLp.toLp (deriv M₁') hp₁.2.memLp_deriv : BeamL2) x)
  rw [h1, Pi.neg_apply, h2, h3, Pi.smul_apply, h4, Pi.neg_apply, h5, h6]
  simp

/-- The Kelvin–Voigt beam generator `𝒜 : ℋ →ₗ.[ℂ] ℋ`, mapping
`(u, v) ↦ (v, -M'')` where `M = u'' + b v'' ∈ H²(-1, 1; ℂ)`. -/
noncomputable def beamGenerator (a : ℝ → ℝ) : BeamEnergySpace →ₗ.[ℂ] BeamEnergySpace where
  domain := beamDomain a
  toFun :=
    { toFun := fun U ↦
        let hex := mem_beamDomain_iff.mp U.2
        let vH : BeamH2Zero := Classical.choose hex
        let hM : ∃ _ _, _ := Classical.choose_spec hex
        let M' : ℝ → ℂ := Classical.choose (Classical.choose_spec hM)
        let hpair : IsBeamH2Pair _ M' := (Classical.choose_spec (Classical.choose_spec hM)).2.1
        WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hpair.2.memLp_deriv)
      map_add' := beamGenerator_map_add a
      map_smul' := beamGenerator_map_smul a }

/-- Membership in `(beamGenerator a).domain` is `IsBeamDomainElement a U`. -/
theorem mem_beamGenerator_domain_iff {a : ℝ → ℝ} {U : BeamEnergySpace} :
    U ∈ (beamGenerator a).domain ↔ IsBeamDomainElement a U :=
  ⟨fun h ↦ mem_beamDomain_iff.mp h, fun h ↦ mem_beamDomain_iff.mpr h⟩

/-- Characterization of `beamGenerator a U` for any witness `(vH, M, M')`. -/
theorem beamGenerator_apply_eq {a : ℝ → ℝ} (U : (beamGenerator a).domain)
    {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    (hp : IsBeamH2Pair M M')
    (heq : M =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) :
    beamGenerator a U = WithLp.toLp 2 (vH, -MemLp.toLp (deriv M') hp.2.memLp_deriv) := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (mem_beamDomain_iff.mp U.2)))
  exact beamGenerator_wellDefined rfl hspec.1 hspec.2.1 hspec.2.2 hv hp heq

/-- Energy dissipation inner-product identity:
for every `(u, v) ∈ 𝒟(𝒜)` with velocity `vH ∈ H₀²(-1, 1; ℂ)`,
`Re ⟪𝒜 (u, v), (u, v)⟫_ℋ = -∫_0^1 a(x) ‖vH''(x)‖² dx`. -/
theorem re_inner_beamGenerator_self {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    (U : (beamGenerator a).domain) {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ)) :
    (⟪beamGenerator a U, (U : BeamEnergySpace)⟫_ℂ).re =
      -∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 := by
  obtain ⟨v₀, M, M', hv₀, hp, heq⟩ := mem_beamDomain_iff.mp U.2
  have hv_eq : v₀ = vH := BeamH2Zero.eq_of_toBeamL2_ae_eq (hv₀.trans hv.symm)
  subst v₀
  rw [beamGenerator_apply_eq U hv₀ hp heq, WithLp.prod_inner_apply]
  simp only [inner_neg_left, Complex.add_re, Complex.neg_re]
  set u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
  have hinner2 : ⟪MemLp.toLp (deriv M') hp.2.memLp_deriv, (WithLp.ofLp (U : BeamEnergySpace)).2⟫_ℂ =
      ∫ x in Ioo (-1 : ℝ) 1, (vH.1 : BeamL2) x * star (M x) := by
    simp only [L2.inner_def, RCLike.inner_apply, starRingEnd_apply]
    have hae1 : (fun x : ℝ ↦ (WithLp.ofLp (U : BeamEnergySpace)).2 x *
        star ((MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) x)) =ᵐ[beamMeasure]
        fun x ↦ vH.toFun x * star (deriv M' x) := by
      filter_upwards [hv₀, vH.toBeamL2_ae_eq, MemLp.coeFn_toLp hp.2.memLp_deriv] with x h1 h2 h3
      rw [← h1, h2, h3]
    rw [integral_congr_ae hae1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hibp1 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hp.2 vH.isInH1ZeroInterval_toFun
    have hibp2 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
      (by norm_num) hp.isInH1Interval vH.isInH1ZeroInterval_derivFun
    have hstep1 : ∫ t in (-1 : ℝ)..1, vH.toFun t * star (deriv M' t) =
        -∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
      have hc := congrArg Star.star hibp1
      simp only [star_neg] at hc
      have hlhs : star (∫ t in (-1 : ℝ)..1, deriv M' t * star (vH.toFun t)) =
          ∫ t in (-1 : ℝ)..1, vH.toFun t * star (deriv M' t) := by
        simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← starRingEnd_apply, ← _root_.integral_conj]
        congr 1; ext t; simp [mul_comm]
      have hrhs : star (∫ t in (-1 : ℝ)..1, M' t * star (deriv vH.toFun t)) =
          ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
        simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← starRingEnd_apply, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [(vH.hasDerivAt_toFun ht).deriv]; simp [mul_comm]
      rw [hlhs, hrhs] at hc; exact hc
    have hstep2 : ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) =
        -∫ t in (-1 : ℝ)..1, (vH.1 : BeamL2) t * star (M t) := by
      have hc := congrArg Star.star hibp2
      simp only [star_neg] at hc
      have hlhs : star (∫ t in (-1 : ℝ)..1, deriv M t * star (vH.derivFun t)) =
          ∫ t in (-1 : ℝ)..1, vH.derivFun t * star (M' t) := by
        simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← starRingEnd_apply, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [hp.deriv_eq_on_Ioo ht]; simp [mul_comm]
      have hrhs : star (∫ t in (-1 : ℝ)..1, M t * star (deriv vH.derivFun t)) =
          ∫ t in (-1 : ℝ)..1, (vH.1 : BeamL2) t * star (M t) := by
        simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← starRingEnd_apply, ← _root_.integral_conj, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [vH.deriv_derivFun_ae_eq] with t ht
        rw [ht]; simp [mul_comm]
      rw [hlhs, hrhs] at hc; exact hc
    rw [hstep1, hstep2, neg_neg, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  rw [hinner2]
  have hM_split : ∫ x in Ioo (-1 : ℝ) 1, (vH.1 : BeamL2) x * star (M x) =
      ⟪u, vH⟫_ℂ + ((∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ) := by
    have hae : (fun x : ℝ ↦ (vH.1 : BeamL2) x * star (M x)) =ᵐ[beamMeasure]
        fun x ↦ (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x) +
          ((dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [heq] with x hx
      rw [hx, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, mul_add]
      congr 1
      rw [← mul_assoc, mul_comm ((vH.1 : BeamL2) x), mul_assoc,
        Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    have hi1 : Integrable (fun x : ℝ ↦ (vH.1 : BeamL2) x * star ((u.1 : BeamL2) x)) beamMeasure :=
      (Lp.memLp vH.1).integrable_mul (p := 2) (q := 2) (Lp.memLp u.1).star
    have hi2_real : Integrable (fun x : ℝ ↦ dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2)
        beamMeasure := by
      have hM_mem : MemLp M 2 beamMeasure :=
        TauCeti.isInL2Interval_iff.mp hp.isInH1Interval.isInL2Interval
      have hg_mem : MemLp (fun x : ℝ ↦ M x - (u.1 : BeamL2) x) 2 beamMeasure :=
        hM_mem.sub (Lp.memLp u.1)
      have hprod_int : Integrable
          (fun x : ℝ ↦ (M x - (u.1 : BeamL2) x) * star ((vH.1 : BeamL2) x)) beamMeasure :=
        hg_mem.integrable_mul (p := 2) (q := 2) (Lp.memLp vH.1).star
      have hm : AEStronglyMeasurable
          (fun x : ℝ ↦ dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2) beamMeasure :=
        (aestronglyMeasurable_dampingCoeff ha_cont).mul
          ((Lp.memLp vH.1).aestronglyMeasurable.norm.pow 2)
      refine hprod_int.norm.mono' hm ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      have heq_ioo := (ae_restrict_iff' measurableSet_Ioo).mp heq
      filter_upwards [heq_ioo] with x hx_ae hx_mem
      have hsub : M x - (u.1 : BeamL2) x = (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x :=
        sub_eq_iff_eq_add'.mpr (hx_ae hx_mem)
      have hb_nn : 0 ≤ dampingCoeff a x := dampingCoeff_nonneg ha_nn hx_mem.2
      rw [Real.norm_of_nonneg (mul_nonneg hb_nn (sq_nonneg _)),
        hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_nn,
        norm_star, sq, mul_assoc]
    have hi2 : Integrable (fun x : ℝ ↦
        ((dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 : ℝ) : ℂ)) beamMeasure :=
      Complex.ofRealCLM.integrable_comp hi2_real
    have hcomm := Complex.ofRealCLM.integral_comp_comm hi2_real
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [integral_congr_ae hae, integral_add hi1 hi2]
    congr 1
    · rw [hcomm]
      congr 1
      have hzero_left : ∫ x in Ioo (-1 : ℝ) 0, dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [dampingCoeff_of_nonpos a hx.2.le, zero_mul]
      have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo 0 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
      have hIoo_ae : Ioo (-1 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 := by
        rw [ae_eq_set]
        constructor
        · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
          have h1 : 0 ≤ x := hx.2.1 hx.1.1
          have h2 : x ≤ 0 := not_lt.mp fun hlt ↦ not_lt_of_ge (hx.2.2 hlt) hx.1.2
          exact le_antisymm h2 h1
        · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt] at hx
          rcases hx.1 with h1 | h2
          · exact False.elim (not_lt_of_ge (hx.2 h1.1) (h1.2.trans zero_lt_one))
          · exact False.elim (not_lt_of_ge (hx.2 (by linarith [h2.1])) h2.2)
      have hsq_int : IntegrableOn (fun x : ℝ ↦ dampingCoeff a x * ‖(vH.1 : BeamL2) x‖ ^ 2)
          (Ioo (-1 : ℝ) 1) volume := hi2_real
      rw [setIntegral_congr_set hIoo_ae,
        setIntegral_union hdisj measurableSet_Ioo
          (hsq_int.mono_set (Ioo_subset_Ioo_right zero_le_one))
          (hsq_int.mono_set (Ioo_subset_Ioo_left (by norm_num))),
        hzero_left, zero_add]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [dampingCoeff_of_pos a hx.1]
  rw [hM_split, Complex.add_re, Complex.ofReal_re, ← inner_conj_symm u vH, Complex.conj_re]
  ring

/-- The real restriction of `beamGenerator a` is dissipative whenever `a ≥ 0` on `[0, 1)`. -/
theorem isDissipative_beamGenerator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) :
    TauCeti.Semigroups.IsDissipative ((beamGenerator a).restrictScalars ℝ) := by
  intro lam hlam U
  rw [(beamGenerator a).restrictScalars_apply ℝ U]
  have hU_mem : (U : BeamEnergySpace) ∈ (beamGenerator a).domain :=
    (LinearPMap.mem_restrictScalars_domain ℝ _).mp U.2
  obtain ⟨vH, _, _, hv, _, _⟩ := mem_beamDomain_iff.mp hU_mem
  set x : BeamEnergySpace := (U : BeamEnergySpace)
  set y : BeamEnergySpace := beamGenerator a ⟨x, hU_mem⟩
  have hre : (⟪y, x⟫_ℂ).re ≤ 0 := by
    rw [re_inner_beamGenerator_self ha_nn ha_cont ⟨x, hU_mem⟩ hv]
    have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, a t * ‖(vH.1 : BeamL2) t‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (ha_nn t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)
    linarith
  have hsmul : lam • x = (lam : ℂ) • x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subtype.ext (Lp.ext ?_)) (Lp.ext ?_)
    · filter_upwards [Lp.coeFn_smul lam (WithLp.ofLp x).1.1,
        Lp.coeFn_smul (lam : ℂ) (WithLp.ofLp x).1.1] with t h1 h2
      change (lam • (WithLp.ofLp x).1.1 : BeamL2) t = ((lam : ℂ) • (WithLp.ofLp x).1.1 : BeamL2) t
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul lam (WithLp.ofLp x).2,
        Lp.coeFn_smul (lam : ℂ) (WithLp.ofLp x).2] with t h1 h2
      change (lam • (WithLp.ofLp x).2 : BeamL2) t = ((lam : ℂ) • (WithLp.ofLp x).2 : BeamL2) t
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hsq : (lam * ‖x‖) ^ 2 ≤ ‖lam • x - y‖ ^ 2 := by
    rw [hsmul, @norm_sub_sq ℂ _ _ _ _ ((lam : ℂ) • x) y, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlam, inner_smul_left, Complex.conj_ofReal]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rw [← inner_conj_symm x y, Complex.conj_re]
    have hcross : 0 ≤ lam * -(⟪y, x⟫_ℂ).re := mul_nonneg hlam.le (by linarith)
    nlinarith [sq_nonneg ‖y‖]
  nlinarith [norm_nonneg x, norm_nonneg (lam • x - y), mul_nonneg hlam.le (norm_nonneg x)]

/-- Interface transmission conditions:
every `U = (u, v) ∈ 𝒟(𝒜)` with velocity `vH ∈ H₀²(-1, 1; ℂ)` and bending moment
`M = u'' + b v'' ∈ H²(-1, 1; ℂ)` satisfies continuity of `u, u', v, v', M, M'` across `x = 0`,
together with `u'' = M` and `u''' = M'` on `(-1, 0)` and `M = u'' + a v''` a.e. on `(0, 1)`. -/
theorem beamDomain_transmission_conditions {a : ℝ → ℝ} (U : (beamGenerator a).domain)
    {vH : BeamH2Zero} {M M' : ℝ → ℂ}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ))
    (hp : IsBeamH2Pair M M')
    (hM_ae : M =ᵐ[beamMeasure] fun x ↦
      ((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) x +
        (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x) :
    let u : BeamH2Zero := (WithLp.ofLp (U : BeamEnergySpace)).1
    (ContinuousAt u.toFun 0 ∧ ContinuousAt u.derivFun 0) ∧
    (ContinuousAt vH.toFun 0 ∧ ContinuousAt vH.derivFun 0 ∧
      ∀ w : BeamH2Zero,
        (w.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure] ((WithLp.ofLp (U : BeamEnergySpace)).2 : ℝ → ℂ) →
        w = vH) ∧
    ((∀ x ∈ Ioo (-1 : ℝ) 0, deriv u.derivFun x = M x) ∧
      Tendsto (deriv u.derivFun) (𝓝[<] 0) (𝓝 (M 0)) ∧
      ContinuousAt M 0 ∧
      M =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ (u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x) ∧
    ((∀ x ∈ Ioo (-1 : ℝ) 0, deriv (deriv u.derivFun) x = M' x) ∧
      Tendsto (deriv (deriv u.derivFun)) (𝓝[<] 0) (𝓝 (M' 0)) ∧
      ContinuousAt M' 0) := by
  intro u
  have h0_nhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hM_cont0 : ContinuousAt M 0 := hp.isInH1Interval.continuousOn.continuousAt h0_nhds
  have hM'_cont0 : ContinuousAt M' 0 := hp.2.continuousOn.continuousAt h0_nhds
  have hM_left : M =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] fun x ↦ (u.1 : BeamL2) x := by
    have hsub : M =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] fun x ↦
        (u.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hM_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hsub ⊢
    filter_upwards [hsub] with x hx hmem
    rw [hx hmem, dampingCoeff_of_nonpos a hmem.2.le, Complex.ofReal_zero, zero_mul, add_zero]
  have hu_eq_M : ∀ t ∈ Ioo (-1 : ℝ) 0, u.derivFun t = ∫ s in (-1 : ℝ)..t, M s := by
    intro t ht
    rw [BeamH2Zero.derivFun, intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hM_left.symm)
  have hdu_eq_M : ∀ x ∈ Ioo (-1 : ℝ) 0, deriv u.derivFun x = M x := by
    intro x hx
    have hcontM : ContinuousOn M (Icc (-1) 1) := hp.isInH1Interval.continuousOn
    have hintM : IntervalIntegrable M volume (-1) 1 :=
      hcontM.intervalIntegrable_of_Icc (by norm_num)
    have hx1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans zero_lt_one⟩
    have hd_prim : HasDerivAt (fun t ↦ ∫ s in (-1 : ℝ)..t, M s) (M x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hintM.mono_set (by
          rw [uIcc_of_le hx.1.le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact Icc_subset_Icc_right hx1.2.le))
        ((hcontM.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx1)
        (hcontM.continuousAt (Icc_mem_nhds hx1.1 hx1.2))
    exact (hd_prim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hu_eq_M)).deriv
  have hev_du : deriv u.derivFun =ᶠ[𝓝[<] 0] M :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) hdu_eq_M
  have hd2u_eq_M' : ∀ x ∈ Ioo (-1 : ℝ) 0, deriv (deriv u.derivFun) x = M' x := by
    intro x hx
    have hev_x : deriv u.derivFun =ᶠ[𝓝 x] M :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hdu_eq_M
    exact (Filter.EventuallyEq.deriv_eq hev_x).trans
      (hp.deriv_eq_on_Ioo ⟨hx.1, hx.2.trans zero_lt_one⟩)
  have hev_d2u : deriv (deriv u.derivFun) =ᶠ[𝓝[<] 0] M' :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) hd2u_eq_M'
  have hM_right : M =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (u.1 : BeamL2) x + (a x : ℂ) * (vH.1 : BeamL2) x := by
    have hsub : M =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
        (u.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num)) hM_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hsub ⊢
    filter_upwards [hsub] with x hx hmem
    rw [hx hmem, dampingCoeff_of_pos a hmem.1]
  refine ⟨⟨u.continuousOn_toFun.continuousAt h0_nhds,
      u.continuousOn_derivFun.continuousAt h0_nhds⟩,
    ⟨vH.continuousOn_toFun.continuousAt h0_nhds,
      vH.continuousOn_derivFun.continuousAt h0_nhds,
      fun w hw ↦ BeamH2Zero.eq_of_toBeamL2_ae_eq (hw.trans hv.symm)⟩,
    ⟨hdu_eq_M, (hM_cont0.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_du.symm,
      hM_cont0, hM_right⟩,
    ⟨hd2u_eq_M', (hM'_cont0.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_d2u.symm,
      hM'_cont0⟩⟩

end Generator

end Papers.arxiv_2111_06431
