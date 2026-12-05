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

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Foundational Function Spaces, Potentials, and Koopman Multi-Indices

This module establishes the foundational function-space carriers, positive Sobolev cones,
regular strictly positive potentials, and countable Koopman multi-index sets used throughout the
formalization of the forced one-dimensional Burgers dynamical system and its Koopman
decomposition on `[0, 1]`, proved under standard Lean axioms:

1. **Unit-interval Lebesgue and Sobolev spaces**: the open interval `unitOpenInterval = (0, 1)`,
   the Hilbert space `L2UnitInterval = L²(0, 1)` and Sobolev spaces `H1UnitInterval = H¹(0, 1)`
   and `HsUnitInterval s = H^s(0, 1)`, the canonical continuous representative operator
   `evalH1 : H¹(0, 1) →L[ℝ] C([0, 1], ℝ)` with sharp constant `√2` Sobolev embedding bounds,
   continuous-to-`L²` embedding `l2OfContinuousOn`, and bounded spatial-mean functionals
   `spatialMeanL2` and `spatialMean`.
2. **Positive Sobolev cone and unit-mean manifold**: the open cone `posH1Set` (`PosH1`) of
   elements of `H¹(0, 1)` whose continuous representative is strictly positive on `[0, 1]`,
   extremal functionals `infH1` and `supH1`, positivity of the spatial mean on `posH1Set`, and
   the unit-mean positive submanifold `unitMeanPosH1Set` (`UnitMeanPosH1`) with scaling
   retraction `(spatialMean v)⁻¹ • v`.
3. **Regular strictly positive potentials**: smooth strictly positive potentials
   `IsRegularPosPotential V` on `[0, 1]`, extremal bounds `infPot V`, `supPot V`, and
   `potConst V = max 1 (supPot V)`, their `L²(0, 1)` embedding `potentialL2` with strictly
   positive `L²` norm, and concrete positive and non-positive benchmark witnesses.
4. **Koopman multi-indices**: the countable index type `KoopmanIndex` modeling tuples
   `ν = (q₀, q₁, ..., q_m) ∈ ℕ × (ℕ \ {0})^m`, together with decidable equality, countability,
   base index `zeroKoopmanIndex`, and canonical `Sigma` equivalences in both `(q₀, m, tail)` and
   `(m, q₀, tail)` summation orders.

## Main declarations

* `Papers.arxiv_2110_11119.unitOpenInterval`, `Papers.arxiv_2110_11119.L2UnitInterval`,
  `Papers.arxiv_2110_11119.H1UnitInterval`, `Papers.arxiv_2110_11119.HsUnitInterval`
* `Papers.arxiv_2110_11119.evalH1`, `Papers.arxiv_2110_11119.abs_evalH1_le`,
  `Papers.arxiv_2110_11119.norm_evalH1_le`, `Papers.arxiv_2110_11119.evalH1_eq_of_continuousOn`
* `Papers.arxiv_2110_11119.l2OfContinuousOn`, `Papers.arxiv_2110_11119.spatialMeanL2`,
  `Papers.arxiv_2110_11119.spatialMean`
* `Papers.arxiv_2110_11119.posH1Set`, `Papers.arxiv_2110_11119.PosH1`,
  `Papers.arxiv_2110_11119.isOpen_posH1Set`, `Papers.arxiv_2110_11119.infH1`,
  `Papers.arxiv_2110_11119.supH1`, `Papers.arxiv_2110_11119.unitMeanPosH1Set`,
  `Papers.arxiv_2110_11119.UnitMeanPosH1`
* `Papers.arxiv_2110_11119.IsRegularPosPotential`, `Papers.arxiv_2110_11119.supPot`,
  `Papers.arxiv_2110_11119.infPot`, `Papers.arxiv_2110_11119.potConst`,
  `Papers.arxiv_2110_11119.potentialL2`
* `Papers.arxiv_2110_11119.KoopmanIndex`, `Papers.arxiv_2110_11119.zeroKoopmanIndex`,
  `Papers.arxiv_2110_11119.koopmanIndexEquivSigma`,
  `Papers.arxiv_2110_11119.koopmanIndexEquivSigmaMFirst`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* `\label{burgers}`--`\label{eqH}` (Introduction): ambient Hilbert spaces `L2UnitInterval`,
  `H1UnitInterval`, and `HsUnitInterval`.
* `\label{sCH}`, `\label{CH}`: positive cone `posH1Set` (`\mathcal{P}_+`), unit-mean positive
  set `unitMeanPosH1Set` (`\mathcal{P}_1`), and spatial-mean functional `spatialMean` (`g(v)`).
* `\label{sslHf}`, `\label{minoration}`, `\label{S(t)}`: regular strictly positive potentials
  `IsRegularPosPotential`, `infPot`, `supPot`, `potConst` (`C_V = \max(1, \sup_{[0,1]} V)`),
  and `potentialL2`.
* `\label{vpKN2}`, `\label{KDN}`, `\label{sssAKN}`: Koopman multi-index set
  `KoopmanIndex` (`\mathcal{B} = \bigcup_{m \ge 0} \mathcal{B}_m`) and `Sigma` reindexings
  `koopmanIndexEquivSigma` and `koopmanIndexEquivSigmaMFirst`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Canonical Unit-Interval Function Spaces -/

section FunctionSpaces

/-- The open unit interval `(0, 1) ⊂ ℝ` packaged as an element of `TopologicalSpace.Opens ℝ`. -/
@[reducible] def unitOpenInterval : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Unfolding identity for `unitOpenInterval`. -/
theorem unitOpenInterval_def : unitOpenInterval = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := rfl

@[simp, grind =]
theorem coe_unitOpenInterval : (unitOpenInterval : Set ℝ) = Ioo (0 : ℝ) 1 := rfl

/-- Membership in `unitOpenInterval` is membership in `Ioo (0 : ℝ) 1`. -/
@[grind =]
theorem mem_unitOpenInterval {x : ℝ} : x ∈ unitOpenInterval ↔ x ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Lebesgue measure restricted to `unitOpenInterval` is finite, enabling constant Sobolev
classes `TauCeti.W1p.const` on `(0, 1)`. -/
scoped instance instIsFiniteMeasureRestrictUnitOpenInterval :
    IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
  ⟨by simp⟩

open scoped Papers.arxiv_2110_11119

/-- Real Hilbert space $L^2(0, 1)$ of square-integrable functions on the open unit interval. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- First-order real Hilbert--Sobolev space $H^1(0, 1) = W^{1,2}(0, 1)$ on `(0, 1)`. -/
abbrev H1UnitInterval : Type := TauCeti.W1p volume unitOpenInterval 2

/-- Arbitrary-order real Sobolev space $H^s(0, 1) = W^{s,2}(0, 1)$ of order `s : ℕ` on `(0, 1)`. -/
abbrev HsUnitInterval (s : ℕ) : Type := TauCeti.Wkp volume unitOpenInterval 2 s

/-- Continuous linear embedding $H^1(0, 1) \to C([0, 1], \mathbb{R})$ mapping every Sobolev
class `v : H1UnitInterval` to its unique continuous representative on `[0, 1]`. -/
def evalH1 : H1UnitInterval →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

/-- Unfolding identity for `evalH1`. -/
theorem evalH1_def :
    evalH1 = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one := rfl

/-- Continuous linear map taking `w : HsUnitInterval 2` ($H^2(0, 1)$) to the unique continuous
representative on `[0, 1]` of its weak first derivative. -/
def evalDerivH2 : HsUnitInterval 2 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one

/-- Unfolding identity for `evalDerivH2`. -/
theorem evalDerivH2_def :
    evalDerivH2 = TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) zero_lt_one := rfl

/-- The continuous representative map `evalH1` is injective on `H1UnitInterval`. -/
theorem evalH1_injective : Function.Injective evalH1 :=
  TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one

@[simp, grind =]
theorem evalH1_const (c : ℝ) :
    evalH1 (TauCeti.W1p.const c) = ContinuousMap.const (Icc (0 : ℝ) 1) c :=
  TauCeti.W1p.intervalRepresentativeL_const zero_lt_one c

/-- Pointwise Sobolev inequality on `[0, 1]`: for every `v : H1UnitInterval` and `x ∈ [0, 1]`,
`|evalH1 v x| ≤ √2 * ‖v‖`. -/
theorem abs_evalH1_le (v : H1UnitInterval) (x : Icc (0 : ℝ) 1) :
    |evalH1 v x| ≤ Real.sqrt 2 * ‖v‖ := by
  rw [evalH1_def]
  refine (TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one v x).trans_eq
    ?_
  rw [sub_zero, TauCeti.sobolevIntervalConst_one]

/-- Supremum-norm Sobolev inequality on `[0, 1]`: for every `v : H1UnitInterval`,
`‖evalH1 v‖ ≤ √2 * ‖v‖`. -/
theorem norm_evalH1_le (v : H1UnitInterval) :
    ‖evalH1 v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  rw [evalH1_def]
  refine (TauCeti.W1p.norm_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one v).trans_eq
    ?_
  rw [sub_zero, TauCeti.sobolevIntervalConst_one]

/-- Almost everywhere on `(0, 1)`, `TauCeti.W1p.value v` agrees with `evalH1 v`. -/
theorem value_ae_eq_evalH1 (v : H1UnitInterval) :
    (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ evalH1 v (Set.projIcc 0 1 zero_le_one s) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v

/-- Fundamental theorem of calculus for `evalH1`: for every `v : H1UnitInterval` and
`x, y ∈ [0, 1]`, the interval integral of the weak gradient from `x` to `y` equals
`evalH1 v y - evalH1 v x`. -/
theorem integral_gradient_eq_evalH1_sub (v : H1UnitInterval) (x y : Icc (0 : ℝ) 1) :
    ∫ s in x.val..y.val, TauCeti.W1p.gradient v s = evalH1 v y - evalH1 v x :=
  TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v x y

/-- Almost everywhere on `(0, 1]`, `evalH1 v` extended via `Set.projIcc 0 1` has classical
derivative equal to `TauCeti.W1p.gradient v`. -/
theorem ae_hasDerivAt_evalH1 (v : H1UnitInterval) :
    ∀ᵐ s, s ∈ Ioc (0 : ℝ) 1 → HasDerivAt
      (fun t ↦ evalH1 v (Set.projIcc 0 1 zero_le_one t)) (TauCeti.W1p.gradient v s) s := by
  rw [evalH1_def]
  exact (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v).mono fun s hs hsI ↦
    hs (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hsI)

/-- If `h : ℝ → ℝ` is continuous on `[0, 1]` and agrees almost everywhere on `(0, 1)` with
`TauCeti.W1p.value v`, then `evalH1 v x = h x` at every `x ∈ [0, 1]`. -/
theorem evalH1_eq_of_continuousOn (v : H1UnitInterval) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc (0 : ℝ) 1))
    (hae : (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h)
    (x : Icc (0 : ℝ) 1) :
    evalH1 v x = h x.val :=
  TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one v hc hae x.property

/-- Squared Hilbert norm of `v : H1UnitInterval` as an interval integral over `0..1`. -/
theorem norm_h1_sq_eq_intervalIntegral (v : H1UnitInterval) :
    ‖v‖ ^ 2 = ∫ s in (0 : ℝ)..1, (TauCeti.W1p.value v s ^ 2 + TauCeti.W1p.gradient v s ^ 2) :=
  TauCeti.W1p.norm_sq_eq_intervalIntegral zero_le_one v

/-- Every continuous function on `[0, 1]` belongs to `MemLp · 2` on `(0, 1)`. -/
theorem memLp_two_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
    ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Canonical `L²(0, 1)` equivalence class associated with a function `f` continuous on `[0, 1]`. -/
def l2OfContinuousOn (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : L2UnitInterval :=
  (memLp_two_of_continuousOn hf).toLp f

/-- Unfolding identity for `l2OfContinuousOn`. -/
theorem l2OfContinuousOn_def (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    l2OfContinuousOn f hf = (memLp_two_of_continuousOn hf).toLp f := rfl

/-- Almost-everywhere evaluation of `l2OfContinuousOn f hf` on `(0, 1)`. -/
theorem coeFn_l2OfContinuousOn (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (l2OfContinuousOn f hf : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
  (memLp_two_of_continuousOn hf).coeFn_toLp

/-- Squared `L²(0, 1)` norm of `l2OfContinuousOn f hf` as a set integral over `(0, 1)`. -/
theorem norm_l2OfContinuousOn_sq_eq_setIntegral (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ‖l2OfContinuousOn f hf‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := by
  rw [l2OfContinuousOn_def, MemLp.norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Squared `L²(0, 1)` norm of `l2OfContinuousOn f hf` as an interval integral over `0..1`. -/
theorem norm_l2OfContinuousOn_sq (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ‖l2OfContinuousOn f hf‖ ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  rw [norm_l2OfContinuousOn_sq_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- The `L²(0, 1)` inner product of `l2OfContinuousOn f hf` with `g : L2UnitInterval` as a set
integral over `(0, 1)`. -/
theorem inner_l2OfContinuousOn_eq_setIntegral (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (g : L2UnitInterval) :
    ⟪l2OfContinuousOn f hf, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2OfContinuousOn f hf] with x hx
  rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- The `L²(0, 1)` inner product of `l2OfContinuousOn f hf` with `g : L2UnitInterval` as an
interval integral over `0..1`. -/
theorem inner_l2OfContinuousOn (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (g : L2UnitInterval) :
    ⟪l2OfContinuousOn f hf, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [inner_l2OfContinuousOn_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

@[simp, grind =]
theorem norm_l2OfContinuousOn_one :
    ‖l2OfContinuousOn (fun _ ↦ (1 : ℝ)) continuousOn_const‖ = 1 := by
  have hsq : ‖l2OfContinuousOn (fun _ ↦ (1 : ℝ)) continuousOn_const‖ ^ 2 = 1 := by
    rw [norm_l2OfContinuousOn_sq]
    simp
  nlinarith [norm_nonneg (l2OfContinuousOn (fun _ ↦ (1 : ℝ)) continuousOn_const)]

/-- Continuous linear functional `u ↦ ∫₀¹ u(s) ds` on `L²(0, 1)`, realized as inner product
against the constant function `1`. -/
def spatialMeanL2 : L2UnitInterval →L[ℝ] ℝ :=
  innerSL ℝ (l2OfContinuousOn (fun _ ↦ 1) continuousOn_const)

/-- Unfolding identity for `spatialMeanL2`. -/
theorem spatialMeanL2_def :
    spatialMeanL2 = innerSL ℝ (l2OfContinuousOn (fun _ ↦ 1) continuousOn_const) := rfl

/-- Set-integral representation of `spatialMeanL2` over `(0, 1)`. -/
theorem spatialMeanL2_eq_setIntegral (u : L2UnitInterval) :
    spatialMeanL2 u = ∫ s in Ioo (0 : ℝ) 1, u s := by
  rw [spatialMeanL2_def, innerSL_apply_apply,
    inner_l2OfContinuousOn_eq_setIntegral (fun _ ↦ 1) continuousOn_const u]
  simp only [one_mul]

/-- Interval-integral representation of `spatialMeanL2` over `0..1`. -/
theorem spatialMeanL2_eq_intervalIntegral (u : L2UnitInterval) :
    spatialMeanL2 u = ∫ s in (0 : ℝ)..1, u s := by
  rw [spatialMeanL2_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- Cauchy--Schwarz bound `|∫₀¹ u(s) ds| ≤ ‖u‖_{L²(0, 1)}` for `spatialMeanL2`. -/
theorem abs_spatialMeanL2_le (u : L2UnitInterval) :
    |spatialMeanL2 u| ≤ ‖u‖ := by
  rw [spatialMeanL2_def, innerSL_apply_apply]
  calc |⟪l2OfContinuousOn (fun _ ↦ 1) continuousOn_const, u⟫_ℝ|
      ≤ ‖l2OfContinuousOn (fun _ ↦ 1) continuousOn_const‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ := by rw [norm_l2OfContinuousOn_one, one_mul]

@[simp, grind =]
theorem spatialMeanL2_const (c : ℝ) :
    spatialMeanL2 (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c) = c := by
  rw [spatialMeanL2_eq_setIntegral]
  have hae : (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c :=
    Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

@[simp]
theorem spatialMeanL2_l2OfContinuousOn_const (c : ℝ) :
    spatialMeanL2 (l2OfContinuousOn (fun _ ↦ c) continuousOn_const) = c := by
  rw [spatialMeanL2_eq_setIntegral,
    integral_congr_ae (coeFn_l2OfContinuousOn (fun _ ↦ c) continuousOn_const),
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- Continuous linear spatial-mean functional `v ↦ ∫₀¹ v(s) ds` on `H¹(0, 1)`. -/
def spatialMean : H1UnitInterval →L[ℝ] ℝ :=
  spatialMeanL2.comp TauCeti.W1p.valueL

/-- Unfolding identity for `spatialMean`. -/
theorem spatialMean_def : spatialMean = spatialMeanL2.comp TauCeti.W1p.valueL := rfl

/-- Evaluation of `spatialMean v` agrees with `spatialMeanL2 (TauCeti.W1p.value v)`. -/
@[grind =]
theorem spatialMean_apply_eq_spatialMeanL2 (v : H1UnitInterval) :
    spatialMean v = spatialMeanL2 (TauCeti.W1p.value v) := by
  rw [spatialMean_def, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]

/-- Set-integral representation of `spatialMean v` in terms of `TauCeti.W1p.value v`. -/
theorem spatialMean_eq_setIntegral_value (v : H1UnitInterval) :
    spatialMean v = ∫ s in Ioo (0 : ℝ) 1, TauCeti.W1p.value v s := by
  rw [spatialMean_apply_eq_spatialMeanL2, spatialMeanL2_eq_setIntegral]

/-- Interval-integral representation of `spatialMean v` in terms of `TauCeti.W1p.value v`. -/
theorem spatialMean_eq_intervalIntegral_value (v : H1UnitInterval) :
    spatialMean v = ∫ s in (0 : ℝ)..1, TauCeti.W1p.value v s := by
  rw [spatialMean_apply_eq_spatialMeanL2, spatialMeanL2_eq_intervalIntegral]

/-- Interval-integral representation of `spatialMean v` in terms of the continuous
representative `evalH1 v`. -/
theorem spatialMean_eq_intervalIntegral_evalH1 (v : H1UnitInterval) :
    spatialMean v = ∫ s in (0 : ℝ)..1, evalH1 v (Set.projIcc 0 1 zero_le_one s) := by
  rw [spatialMean_eq_setIntegral_value, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (value_ae_eq_evalH1 v)

/-- `L²` norm bound `|spatialMean v| ≤ ‖TauCeti.W1p.value v‖` for `v : H1UnitInterval`. -/
theorem abs_spatialMean_le_norm_value (v : H1UnitInterval) :
    |spatialMean v| ≤ ‖TauCeti.W1p.value v‖ := by
  rw [spatialMean_apply_eq_spatialMeanL2]
  exact abs_spatialMeanL2_le (TauCeti.W1p.value v)

/-- Sobolev norm bound `|spatialMean v| ≤ ‖v‖` for `v : H1UnitInterval`. -/
theorem abs_spatialMean_le (v : H1UnitInterval) :
    |spatialMean v| ≤ ‖v‖ :=
  (abs_spatialMean_le_norm_value v).trans (TauCeti.W1p.norm_value_le v)

@[simp, grind =]
theorem spatialMean_const (c : ℝ) : spatialMean (TauCeti.W1p.const c) = c := by
  rw [spatialMean_eq_intervalIntegral_evalH1]
  simp

end FunctionSpaces

/-! ### 2. Positive Cone `𝒫₊` and Unit-Mean Manifold `𝒫₁` -/

section PositiveCones

/-- The open positive cone $\mathcal{P}_+ \subset H^1(0, 1)$ consisting of Sobolev classes whose
continuous representative on `[0, 1]` is strictly positive at every point of `[0, 1]`. -/
def posH1Set : Set H1UnitInterval :=
  { v : H1UnitInterval | ∀ x : Icc (0 : ℝ) 1, 0 < evalH1 v x }

/-- Unfolding identity for `posH1Set`. -/
theorem posH1Set_def :
    posH1Set = { v : H1UnitInterval | ∀ x : Icc (0 : ℝ) 1, 0 < evalH1 v x } := rfl

@[simp, grind =]
theorem mem_posH1Set_iff {v : H1UnitInterval} :
    v ∈ posH1Set ↔ ∀ x : Icc (0 : ℝ) 1, 0 < evalH1 v x := Iff.rfl

/-- Subtype carrier for the positive Sobolev cone $\mathcal{P}_+ \subset H^1(0, 1)$. -/
abbrev PosH1 : Type := ↥posH1Set

/-- Minimum value $\inf_{x \in [0, 1]} v(x)$ of the continuous representative `evalH1 v` on
`[0, 1]`. -/
def infH1 (v : H1UnitInterval) : ℝ := sInf (Set.range (evalH1 v))

/-- Unfolding identity for `infH1`. -/
theorem infH1_def (v : H1UnitInterval) : infH1 v = sInf (Set.range (evalH1 v)) := rfl

/-- Maximum value $\sup_{x \in [0, 1]} v(x)$ of the continuous representative `evalH1 v` on
`[0, 1]`. -/
def supH1 (v : H1UnitInterval) : ℝ := sSup (Set.range (evalH1 v))

/-- Unfolding identity for `supH1`. -/
theorem supH1_def (v : H1UnitInterval) : supH1 v = sSup (Set.range (evalH1 v)) := rfl

private lemma isCompact_range_evalH1 (v : H1UnitInterval) :
    IsCompact (Set.range (evalH1 v)) :=
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  isCompact_range (evalH1 v).continuous

private lemma nonempty_range_evalH1 (v : H1UnitInterval) :
    (Set.range (evalH1 v)).Nonempty :=
  ⟨evalH1 v ⟨0, left_mem_Icc.2 zero_le_one⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, rfl⟩

/-- Pointwise lower bound `infH1 v ≤ evalH1 v x` for every `x ∈ [0, 1]`. -/
theorem infH1_le_evalH1 (v : H1UnitInterval) (x : Icc (0 : ℝ) 1) :
    infH1 v ≤ evalH1 v x :=
  csInf_le (isCompact_range_evalH1 v).bddBelow ⟨x, rfl⟩

/-- Pointwise upper bound `evalH1 v x ≤ supH1 v` for every `x ∈ [0, 1]`. -/
theorem evalH1_le_supH1 (v : H1UnitInterval) (x : Icc (0 : ℝ) 1) :
    evalH1 v x ≤ supH1 v :=
  le_csSup (isCompact_range_evalH1 v).bddAbove ⟨x, rfl⟩

/-- Universal lower-bound characterization of `infH1 v`. -/
theorem le_infH1_iff {v : H1UnitInterval} {c : ℝ} :
    c ≤ infH1 v ↔ ∀ x : Icc (0 : ℝ) 1, c ≤ evalH1 v x := by
  rw [infH1_def, le_csInf_iff (isCompact_range_evalH1 v).bddBelow (nonempty_range_evalH1 v),
    Set.forall_mem_range]

/-- Universal upper-bound characterization of `supH1 v`. -/
theorem supH1_le_iff {v : H1UnitInterval} {c : ℝ} :
    supH1 v ≤ c ↔ ∀ x : Icc (0 : ℝ) 1, evalH1 v x ≤ c := by
  rw [supH1_def, csSup_le_iff (isCompact_range_evalH1 v).bddAbove (nonempty_range_evalH1 v),
    Set.forall_mem_range]

/-- For every `v : H1UnitInterval`, `infH1 v ≤ supH1 v`. -/
theorem infH1_le_supH1 (v : H1UnitInterval) : infH1 v ≤ supH1 v :=
  (infH1_le_evalH1 v ⟨0, left_mem_Icc.2 zero_le_one⟩).trans
    (evalH1_le_supH1 v ⟨0, left_mem_Icc.2 zero_le_one⟩)

/-- Every `v : H1UnitInterval` attains its minimum `infH1 v` at some point of `[0, 1]`. -/
theorem exists_evalH1_eq_infH1 (v : H1UnitInterval) :
    ∃ x : Icc (0 : ℝ) 1, evalH1 v x = infH1 v :=
  (isCompact_range_evalH1 v).isClosed.csInf_mem (nonempty_range_evalH1 v)
    (isCompact_range_evalH1 v).bddBelow

/-- Every `v ∈ posH1Set` has a strictly positive minimum `0 < infH1 v` on `[0, 1]`. -/
theorem infH1_pos_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    0 < infH1 v := by
  obtain ⟨x, hx⟩ := exists_evalH1_eq_infH1 v
  rw [← hx]
  exact hv x

/-- The positive cone `posH1Set` is an open subset of `H1UnitInterval`. -/
theorem isOpen_posH1Set : IsOpen posH1Set := by
  rw [Metric.isOpen_iff]
  intro v hv
  have hm : 0 < infH1 v := infH1_pos_of_mem_posH1Set hv
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  refine ⟨infH1 v / (2 * Real.sqrt 2), div_pos hm (mul_pos zero_lt_two hsqrt), fun w hw x ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hdiff : |evalH1 w x - evalH1 v x| ≤ Real.sqrt 2 * ‖w - v‖ := by
    simpa only [map_sub, ContinuousMap.sub_apply] using abs_evalH1_le (w - v) x
  have hlt : Real.sqrt 2 * ‖w - v‖ < infH1 v / 2 := by
    calc Real.sqrt 2 * ‖w - v‖
        < Real.sqrt 2 * (infH1 v / (2 * Real.sqrt 2)) := mul_lt_mul_of_pos_left hw hsqrt
      _ = infH1 v / 2 := by field_simp [hsqrt.ne']
  have hvx : infH1 v ≤ evalH1 v x := infH1_le_evalH1 v x
  linarith [(abs_lt.mp (hdiff.trans_lt hlt)).1]

/-- The spatial mean of `v : H1UnitInterval` is bounded below by its minimum `infH1 v`. -/
theorem spatialMean_ge_infH1 (v : H1UnitInterval) : infH1 v ≤ spatialMean v := by
  rw [spatialMean_eq_intervalIntegral_evalH1]
  have hint : IntervalIntegrable (fun s ↦ evalH1 v (Set.projIcc 0 1 zero_le_one s)) volume 0 1 :=
    ((evalH1 v).continuous.comp continuous_projIcc).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
    fun s _ ↦ infH1_le_evalH1 v (Set.projIcc 0 1 zero_le_one s)
  simpa using hmono

/-- The spatial mean of `v : H1UnitInterval` is bounded above by its maximum `supH1 v`. -/
theorem spatialMean_le_supH1 (v : H1UnitInterval) : spatialMean v ≤ supH1 v := by
  rw [spatialMean_eq_intervalIntegral_evalH1]
  have hint : IntervalIntegrable (fun s ↦ evalH1 v (Set.projIcc 0 1 zero_le_one s)) volume 0 1 :=
    ((evalH1 v).continuous.comp continuous_projIcc).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    fun s _ ↦ evalH1_le_supH1 v (Set.projIcc 0 1 zero_le_one s)
  simpa using hmono

/-- Every `v ∈ posH1Set` has strictly positive spatial mean `0 < spatialMean v`. -/
theorem spatialMean_pos_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    0 < spatialMean v :=
  (infH1_pos_of_mem_posH1Set hv).trans_le (spatialMean_ge_infH1 v)

/-- Positive scalar multiples preserve membership in `posH1Set`. -/
theorem smul_mem_posH1Set {c : ℝ} (hc : 0 < c) {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    c • v ∈ posH1Set := fun x ↦ by
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_pos hc (hv x)

/-- Any strictly positive constant `c > 0` defines an element `TauCeti.W1p.const c ∈ posH1Set`. -/
theorem const_mem_posH1Set {c : ℝ} (hc : 0 < c) :
    TauCeti.W1p.const c ∈ posH1Set := fun x ↦ by
  simp [hc]

/-- Almost everywhere on `(0, 1)`, any `v ∈ posH1Set` satisfies `0 < TauCeti.W1p.value v s`. -/
theorem value_ae_pos_of_mem_posH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < TauCeti.W1p.value v s := by
  filter_upwards [value_ae_eq_evalH1 v] with s hs
  rw [hs]
  exact hv (Set.projIcc 0 1 zero_le_one s)

/-- The unit-mean positive Sobolev manifold
$\mathcal{P}_1 = \{v \in \mathcal{P}_+ \mid \int_0^1 v(s)\,ds = 1\} \subset H^1(0, 1)$. -/
def unitMeanPosH1Set : Set H1UnitInterval :=
  { v : H1UnitInterval | v ∈ posH1Set ∧ spatialMean v = 1 }

/-- Unfolding identity for `unitMeanPosH1Set`. -/
theorem unitMeanPosH1Set_def :
    unitMeanPosH1Set = { v : H1UnitInterval | v ∈ posH1Set ∧ spatialMean v = 1 } := rfl

@[simp, grind =]
theorem mem_unitMeanPosH1Set_iff {v : H1UnitInterval} :
    v ∈ unitMeanPosH1Set ↔ v ∈ posH1Set ∧ spatialMean v = 1 := Iff.rfl

/-- Subtype carrier for the unit-mean positive manifold $\mathcal{P}_1 \subset H^1(0, 1)$. -/
abbrev UnitMeanPosH1 : Type := ↥unitMeanPosH1Set

/-- Inclusion `unitMeanPosH1Set ⊆ posH1Set`. -/
theorem unitMeanPosH1Set_subset_posH1Set : unitMeanPosH1Set ⊆ posH1Set :=
  fun _ hv ↦ hv.1

/-- The constant function `1` belongs to `unitMeanPosH1Set`. -/
theorem const_one_mem_unitMeanPosH1Set :
    TauCeti.W1p.const (1 : ℝ) ∈ unitMeanPosH1Set :=
  ⟨const_mem_posH1Set zero_lt_one, spatialMean_const 1⟩

/-- Nonemptiness of the positive cone `PosH1`, witnessed by the constant function `1`. -/
instance instNonemptyPosH1 : Nonempty PosH1 :=
  ⟨⟨TauCeti.W1p.const 1, const_one_mem_unitMeanPosH1Set.1⟩⟩

/-- Nonemptiness of the unit-mean positive manifold `UnitMeanPosH1`, witnessed by `1`. -/
instance instNonemptyUnitMeanPosH1 : Nonempty UnitMeanPosH1 :=
  ⟨⟨TauCeti.W1p.const 1, const_one_mem_unitMeanPosH1Set⟩⟩

/-- Normalizing any `v ∈ posH1Set` by `(spatialMean v)⁻¹` produces an element of
`unitMeanPosH1Set`. -/
theorem inv_spatialMean_smul_mem_unitMeanPosH1Set {v : H1UnitInterval} (hv : v ∈ posH1Set) :
    (spatialMean v)⁻¹ • v ∈ unitMeanPosH1Set := by
  have hm : 0 < spatialMean v := spatialMean_pos_of_mem_posH1Set hv
  refine ⟨smul_mem_posH1Set (inv_pos.mpr hm) hv, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']

end PositiveCones

/-! ### 3. Regular Strictly Positive Potentials `V` -/

section Potentials

/-- A potential $V : \mathbb{R} \to \mathbb{R}$ is regular and strictly positive on `[0, 1]` when
it is smooth ($C^\infty$) on `[0, 1]` and strictly positive at every point of `[0, 1]`. -/
def IsRegularPosPotential (V : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ V (Icc (0 : ℝ) 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < V x

/-- Unfolding identity for `IsRegularPosPotential`. -/
theorem isRegularPosPotential_def (V : ℝ → ℝ) :
    IsRegularPosPotential V =
      (ContDiffOn ℝ ∞ V (Icc (0 : ℝ) 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < V x) := rfl

@[simp, grind =]
theorem isRegularPosPotential_iff {V : ℝ → ℝ} :
    IsRegularPosPotential V ↔
      ContDiffOn ℝ ∞ V (Icc (0 : ℝ) 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < V x := Iff.rfl

/-- Supremum $\sup_{x \in [0, 1]} V(x)$ of a potential `V` over `[0, 1]`. -/
def supPot (V : ℝ → ℝ) : ℝ := sSup (V '' Icc (0 : ℝ) 1)

/-- Unfolding identity for `supPot`. -/
theorem supPot_def (V : ℝ → ℝ) : supPot V = sSup (V '' Icc (0 : ℝ) 1) := rfl

/-- Infimum $\inf_{x \in [0, 1]} V(x)$ of a potential `V` over `[0, 1]`. -/
def infPot (V : ℝ → ℝ) : ℝ := sInf (V '' Icc (0 : ℝ) 1)

/-- Unfolding identity for `infPot`. -/
theorem infPot_def (V : ℝ → ℝ) : infPot V = sInf (V '' Icc (0 : ℝ) 1) := rfl

/-- Potential constant $C_V = \max(1, \sup_{x \in [0, 1]} V(x))$ controlling spectral and
Koopman absolute-convergence estimates. -/
def potConst (V : ℝ → ℝ) : ℝ := max 1 (supPot V)

/-- Unfolding identity for `potConst`. -/
theorem potConst_def (V : ℝ → ℝ) : potConst V = max 1 (supPot V) := rfl

/-- `L²(0, 1)` class of a continuous potential `V` on `[0, 1]`. -/
def potentialL2 (V : ℝ → ℝ) (hV : ContinuousOn V (Icc (0 : ℝ) 1)) : L2UnitInterval :=
  l2OfContinuousOn V hV

/-- Unfolding identity for `potentialL2`. -/
theorem potentialL2_def (V : ℝ → ℝ) (hV : ContinuousOn V (Icc (0 : ℝ) 1)) :
    potentialL2 V hV = l2OfContinuousOn V hV := rfl

/-- Smoothness ($C^\infty$) of a regular strictly positive potential on `[0, 1]`. -/
theorem IsRegularPosPotential.contDiffOn {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContDiffOn ℝ ∞ V (Icc (0 : ℝ) 1) := hV.1

/-- Finite-order $C^k$ smoothness on `[0, 1]` for every `k : ℕ` of a regular strictly positive
potential. -/
theorem IsRegularPosPotential.contDiffOn_nat {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (k : ℕ) :
    ContDiffOn ℝ k V (Icc (0 : ℝ) 1) :=
  hV.1.of_le (by simp)

/-- Pointwise strict positivity `0 < V x` on `[0, 1]`. -/
theorem IsRegularPosPotential.pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < V x :=
  hV.2 x hx

/-- Pointwise nonnegativity `0 ≤ V x` on `[0, 1]`. -/
theorem IsRegularPosPotential.nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ V x :=
  (hV.pos hx).le

/-- Continuity on `[0, 1]` of a regular strictly positive potential. -/
theorem IsRegularPosPotential.continuousOn {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn V (Icc (0 : ℝ) 1) :=
  hV.1.continuousOn

private lemma isCompact_image_pot {V : ℝ → ℝ} (hc : ContinuousOn V (Icc (0 : ℝ) 1)) :
    IsCompact (V '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn hc

private lemma nonempty_image_pot (V : ℝ → ℝ) : (V '' Icc (0 : ℝ) 1).Nonempty :=
  (nonempty_Icc.mpr zero_le_one).image V

/-- Pointwise lower bound `infPot V ≤ V x` on `[0, 1]` under `IsRegularPosPotential V`. -/
theorem IsRegularPosPotential.infPot_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : infPot V ≤ V x :=
  csInf_le (isCompact_image_pot hV.continuousOn).bddBelow (mem_image_of_mem V hx)

/-- Pointwise upper bound `V x ≤ supPot V` on `[0, 1]` under `IsRegularPosPotential V`. -/
theorem IsRegularPosPotential.le_supPot {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : V x ≤ supPot V :=
  le_csSup (isCompact_image_pot hV.continuousOn).bddAbove (mem_image_of_mem V hx)

/-- Strict positivity `0 < infPot V` of the minimum of a regular positive potential on `[0, 1]`. -/
theorem IsRegularPosPotential.infPot_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    0 < infPot V := by
  obtain ⟨x, hx, hVx⟩ :=
    (isCompact_image_pot hV.continuousOn).isClosed.csInf_mem (nonempty_image_pot V)
      (isCompact_image_pot hV.continuousOn).bddBelow
  rw [← infPot_def] at hVx
  rw [← hVx]
  exact hV.pos hx

/-- Ordering `infPot V ≤ supPot V` for any regular positive potential on `[0, 1]`. -/
theorem IsRegularPosPotential.infPot_le_supPot {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    infPot V ≤ supPot V :=
  (hV.infPot_le (left_mem_Icc.mpr zero_le_one)).trans (hV.le_supPot (left_mem_Icc.mpr zero_le_one))

/-- Strict positivity `0 < supPot V` of the maximum of a regular positive potential on `[0, 1]`. -/
theorem IsRegularPosPotential.supPot_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    0 < supPot V :=
  hV.infPot_pos.trans_le hV.infPot_le_supPot

/-- Lower bound `1 ≤ potConst V` for every `V : ℝ → ℝ`. -/
theorem one_le_potConst (V : ℝ → ℝ) : 1 ≤ potConst V :=
  le_max_left 1 (supPot V)

/-- Strict positivity `0 < potConst V` for every `V : ℝ → ℝ`. -/
theorem potConst_pos (V : ℝ → ℝ) : 0 < potConst V :=
  zero_lt_one.trans_le (one_le_potConst V)

/-- Upper bound `supPot V ≤ potConst V` for every `V : ℝ → ℝ`. -/
theorem supPot_le_potConst (V : ℝ → ℝ) : supPot V ≤ potConst V :=
  le_max_right 1 (supPot V)

/-- Pointwise bound `V x ≤ potConst V` on `[0, 1]` under `IsRegularPosPotential V`. -/
theorem IsRegularPosPotential.le_potConst {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : V x ≤ potConst V :=
  (hV.le_supPot hx).trans (supPot_le_potConst V)

/-- The `L²(0, 1)` norm of a regular positive potential is bounded below by `infPot V`. -/
theorem IsRegularPosPotential.infPot_le_norm_potentialL2 {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) :
    infPot V ≤ ‖potentialL2 V hV.continuousOn‖ := by
  have hsq : infPot V ^ 2 ≤ ‖potentialL2 V hV.continuousOn‖ ^ 2 := by
    rw [potentialL2_def, norm_l2OfContinuousOn_sq]
    have hint : IntervalIntegrable (fun x ↦ V x ^ 2) volume 0 1 :=
      (hV.continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
      fun x hx ↦ pow_le_pow_left₀ hV.infPot_pos.le (hV.infPot_le hx) 2
    simpa using hmono
  nlinarith [norm_nonneg (potentialL2 V hV.continuousOn), hV.infPot_pos]

/-- Strict positivity `0 < ‖potentialL2 V hV.continuousOn‖` for any regular positive potential. -/
theorem IsRegularPosPotential.norm_potentialL2_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    0 < ‖potentialL2 V hV.continuousOn‖ :=
  hV.infPot_pos.trans_le hV.infPot_le_norm_potentialL2

/-- Every strictly positive constant `c > 0` defines a regular positive potential on `[0, 1]`. -/
theorem isRegularPosPotential_const {c : ℝ} (hc : 0 < c) :
    IsRegularPosPotential (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ ↦ hc⟩

/-- Non-constant smooth polynomial witness `x ↦ 1 + x ^ 2` for `IsRegularPosPotential`. -/
theorem isRegularPosPotential_one_add_sq :
    IsRegularPosPotential (fun x : ℝ ↦ 1 + x ^ 2) :=
  ⟨contDiffOn_const.add (contDiffOn_id.pow 2), fun x _ ↦ by positivity⟩

/-- The identically zero function is not a regular strictly positive potential. -/
theorem not_isRegularPosPotential_zero : ¬ IsRegularPosPotential (0 : ℝ → ℝ) := fun h ↦
  lt_irrefl (0 : ℝ) (h.pos (left_mem_Icc.mpr zero_le_one))

end Potentials

/-! ### 4. Koopman Multi-Index Set `ℬ = ⋃_m ℬ_m` -/

section KoopmanIndices

/-- Multi-index $\nu = (q_0, q_1, \dots, q_m) \in \mathbb{N} \times (\mathbb{N} \setminus \{0\})^m$
indexing the Koopman eigenvalues and eigen-observables of the nonlinear heat and forced Burgers
flows, storing the leading index `q₀ : ℕ`, tail length `m : ℕ`, and positive tail
`tail : Fin m → ℕ+`. -/
@[ext]
structure KoopmanIndex : Type where
  /-- Leading spectral mode index $q_0 \in \mathbb{N}$. -/
  q₀ : ℕ
  /-- Length $m \in \mathbb{N}$ of the positive tail tuple. -/
  m : ℕ
  /-- Positive mode indices $(q_1, \dots, q_m) \in (\mathbb{N} \setminus \{0\})^m$. -/
  tail : Fin m → ℕ+

/-- Canonical equivalence between `KoopmanIndex` and `(_q₀ : ℕ) × (m : ℕ) × (Fin m → ℕ+)`,
matching the iterated summation order `∑_{q₀ ≥ 0} ∑_{m ≥ 0} ∑_{(q₁,...,q_m)}`. -/
def koopmanIndexEquivSigma : KoopmanIndex ≃ Σ (_q₀ : ℕ) (m : ℕ), (Fin m → ℕ+) where
  toFun ν := ⟨ν.q₀, ν.m, ν.tail⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

@[simp, grind =]
theorem koopmanIndexEquivSigma_apply (ν : KoopmanIndex) :
    koopmanIndexEquivSigma ν = ⟨ν.q₀, ν.m, ν.tail⟩ := rfl

@[simp, grind =]
theorem koopmanIndexEquivSigma_symm_apply (s : Σ (_q₀ : ℕ) (m : ℕ), (Fin m → ℕ+)) :
    koopmanIndexEquivSigma.symm s = ⟨s.1, s.2.1, s.2.2⟩ := rfl

/-- Canonical equivalence between `KoopmanIndex` and `(m : ℕ) × (_q₀ : ℕ) × (Fin m → ℕ+)`,
matching the graded decomposition $\mathcal{B} = \bigcup_{m = 0}^\infty \mathcal{B}_m$. -/
def koopmanIndexEquivSigmaMFirst : KoopmanIndex ≃ Σ (m : ℕ) (_q₀ : ℕ), (Fin m → ℕ+) where
  toFun ν := ⟨ν.m, ν.q₀, ν.tail⟩
  invFun s := ⟨s.2.1, s.1, s.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

@[simp, grind =]
theorem koopmanIndexEquivSigmaMFirst_apply (ν : KoopmanIndex) :
    koopmanIndexEquivSigmaMFirst ν = ⟨ν.m, ν.q₀, ν.tail⟩ := rfl

@[simp, grind =]
theorem koopmanIndexEquivSigmaMFirst_symm_apply (s : Σ (m : ℕ) (_q₀ : ℕ), (Fin m → ℕ+)) :
    koopmanIndexEquivSigmaMFirst.symm s = ⟨s.2.1, s.1, s.2.2⟩ := rfl

/-- Decidable equality on `KoopmanIndex`, transported across `koopmanIndexEquivSigma`. -/
instance instDecidableEqKoopmanIndex : DecidableEq KoopmanIndex :=
  koopmanIndexEquivSigma.decidableEq

/-- Countability of `KoopmanIndex`, transported across `koopmanIndexEquivSigma`. -/
instance instCountableKoopmanIndex : Countable KoopmanIndex :=
  koopmanIndexEquivSigma.injective.countable

/-- The base Koopman multi-index `(q₀, m) = (0, 0)` corresponding to the stationary sink mode. -/
def zeroKoopmanIndex : KoopmanIndex := ⟨0, 0, Fin.elim0⟩

/-- Unfolding identity for `zeroKoopmanIndex`. -/
theorem zeroKoopmanIndex_def : zeroKoopmanIndex = ⟨0, 0, Fin.elim0⟩ := rfl

@[simp, grind =]
theorem zeroKoopmanIndex_q₀ : zeroKoopmanIndex.q₀ = 0 := rfl

@[simp, grind =]
theorem zeroKoopmanIndex_m : zeroKoopmanIndex.m = 0 := rfl

@[simp]
theorem zeroKoopmanIndex_tail : zeroKoopmanIndex.tail = Fin.elim0 := rfl

/-- Canonical `Inhabited` instance on `KoopmanIndex` with default `zeroKoopmanIndex`. -/
instance instInhabitedKoopmanIndex : Inhabited KoopmanIndex := ⟨zeroKoopmanIndex⟩

end KoopmanIndices

end Papers.arxiv_2110_11119
