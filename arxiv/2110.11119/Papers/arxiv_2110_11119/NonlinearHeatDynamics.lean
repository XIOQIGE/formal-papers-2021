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

public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.LinearHeatEstimates
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.NonlinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis
public import Papers.arxiv_2110_11119.SturmLiouvilleForm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

/-!
# Nonlinear Heat Flow Dynamics: Positivity, Trichotomy, Regularity, Blow-Up, and Global Sink

This module develops the qualitative dynamics of the nonlocal nonlinear Neumann heat flow
`nonlinearHeatFlow V hV t` on `[0, 1]` (`main.tex` §4.2.1–§4.2.6), proved in Lean with standard
axioms:

1. **Duhamel minoration, positivity, and spatial mean trichotomy**: pointwise bound
   `linearHeatEval ≤ nonlinearHeatEval` within the lifespan, invariance of `posH1Set` and
   `unitMeanPosH1Set`, exact ODE `g̃'(t) = (∫₀¹ V ṽ)(g̃(t) - 1)`, and the trichotomy for `g̃₀ > 1`,
   `g̃₀ = 1`, and `0 < g̃₀ < 1`.
2. **Global existence (`g̃₀ ≤ 1`), `C^∞` spatial regularity (`g̃₀ = 1`), and simultaneous blow-up
   (`g̃₀ > 1`)**: global `L²` exponential growth bound for `g̃₀ ≤ 1`, spatial `C^∞([0, 1])`
   regularity for `t > 0`, and existence of a finite blow-up time `T_* > 0` with simultaneous
   pointwise blow-up at every `x ∈ [0, 1]` when `g̃₀ > 1`.
3. **Steady states and global sink**: unique steady state `steadyStateN V = e₀ / ∫₀¹ e₀` in
   `posH1Set` and `unitMeanPosH1Set`, and pointwise convergence `ṽ(t, x) → steadyStateN V x` as
   `t → ∞` for every `v₀ ∈ unitMeanPosH1Set`.

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.2.1 `\label{sssNpos}`, Eq. `\label{duhamel}`, Eq. `\label{tildev>0}`: Duhamel
  minoration and positivity invariance of `\mathcal{P}_+`.
* Section 4.2.2 `\label{sssNmean}`, Eq. `\label{eqmean}`, Eq. `\label{intgtilde}`, Eq. `\label{fN}`:
  spatial mean evolution, trichotomy, and invariance of `\mathcal{P}_1`.
* Section 4.2.3 `\label{globN}`, Eq. `\label{exglob}`, and Section 4.2.4 `\label{gtilde0=1}`,
  Eq. `\label{vetvtilde}`: global existence for `g̃₀ ≤ 1` and `C^∞` regularity for `g̃₀ = 1`.
* Section 4.2.5 `\label{blowup}`: Riccati inequality, finite-time blow-up for `g̃₀ > 1`, and
  global rescaled profile `z̃ = ṽ / g̃`.
* Section 4.2.6 `\label{steadyN}`, Eq. `\label{quasieq}`--`\label{quasistate}`: unique steady
  state `f̃₀` in `\mathcal{P}_+` and `\mathcal{P}_1`, and global sink convergence.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Duhamel Minoration, Positivity, and Spatial Mean Trichotomy -/

section PositivityAndMeanTrichotomy

/-- Pointwise continuous representative `ṽ(t, x)` of `nonlinearHeatFlow V hV t v₀` on `[0, 1]`
(extended constantly outside `[0, 1]` via `Set.projIcc 0 1`). -/
def nonlinearHeatEval (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t x : ℝ) : ℝ :=
  evalH1 (nonlinearHeatFlow V hV t v₀) (Set.projIcc 0 1 zero_le_one x)

/-- Unfolding identity for `nonlinearHeatEval`. -/
theorem nonlinearHeatEval_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t x : ℝ) :
    nonlinearHeatEval V hV v₀ t x =
      evalH1 (nonlinearHeatFlow V hV t v₀) (Set.projIcc 0 1 zero_le_one x) := by
  rw [nonlinearHeatEval]

/-- Rescaled pointwise formula `ṽ(t, x) = D(t)⁻¹ v(t, x)` for `t ≥ 0`. -/
theorem nonlinearHeatEval_eq_inv_denom_mul {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    nonlinearHeatEval V hV v₀ t x =
      (nonlinearHeatDenom V hV v₀ t)⁻¹ * linearHeatEval V hV v₀ t x := by
  rw [nonlinearHeatEval_def, nonlinearHeatFlow_eq_inv_denom_smul hV ht v₀, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul, evalH1_linearHeatFlow_projIcc_eq hV v₀ ht x]

/-- Duhamel minoration (`main.tex` §4.2.1 Eq. `\label{duhamel}`): within the lifespan
`0 < nonlinearHeatDenom V hV v₀ t` (`t ≥ 0`), `ṽ(t, x) ≥ v(t, x) ≥ e^{-t sup V} inf_{[0, 1]} v₀`
for all `v₀ ∈ posH1Set` and `x ∈ [0, 1]`. -/
theorem linearHeatEval_le_nonlinearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    linearHeatEval V hV v₀ t x ≤ nonlinearHeatEval V hV v₀ t x := by
  have hD_le : nonlinearHeatDenom V hV v₀ t ≤ 1 := by
    simpa only [nonlinearHeatDenom_zero] using
      antitoneOn_nonlinearHeatDenom hV hv₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [nonlinearHeatEval_eq_inv_denom_mul hV v₀ ht x]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_inv₀ hD).mpr hD_le)
    (linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht hx).le

/-- Pointwise strict positivity `0 < nonlinearHeatEval V hV v₀ t x` (`main.tex` §4.2.1
Eq. `\label{tildev>0}`). -/
theorem nonlinearHeatEval_pos_of_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < nonlinearHeatEval V hV v₀ t x :=
  (linearHeatEval_pos_of_mem_posH1Set hV hv₀ ht hx).trans_le
    (linearHeatEval_le_nonlinearHeatEval hV hv₀ ht hD hx)

/-- Positivity invariance of `posH1Set` under `nonlinearHeatFlow` within the lifespan
`0 < nonlinearHeatDenom V hV v₀ t` (`t ≥ 0`). -/
theorem nonlinearHeatFlow_mem_posH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) :
    nonlinearHeatFlow V hV t v₀ ∈ posH1Set := fun x ↦ by
  have h := nonlinearHeatEval_pos_of_mem_posH1Set hV hv₀ ht hD x.property
  rwa [nonlinearHeatEval_def, Set.projIcc_of_mem zero_le_one x.property] at h

/-- Spatial mean `g̃(t) = ∫₀¹ ṽ(t, ξ) dξ` of the nonlinear heat solution (`main.tex` §4.2.2). -/
def nonlinearHeatMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) : ℝ :=
  spatialMean (nonlinearHeatFlow V hV t v₀)

/-- Unfolding identity for `nonlinearHeatMean`. -/
theorem nonlinearHeatMean_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval)
    (t : ℝ) :
    nonlinearHeatMean V hV v₀ t = spatialMean (nonlinearHeatFlow V hV t v₀) := by
  rw [nonlinearHeatMean]

/-- Initial value `nonlinearHeatMean V hV v₀ 0 = spatialMean v₀`. -/
@[simp, grind =]
theorem nonlinearHeatMean_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (v₀ : H1UnitInterval) :
    nonlinearHeatMean V hV v₀ 0 = spatialMean v₀ := by
  rw [nonlinearHeatMean_def, nonlinearHeatFlow_zero]

/-- Quotient representation `g̃(t) = g(t) / D(t)` for `t ≥ 0`. -/
theorem nonlinearHeatMean_eq_div_denom {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatMean V hV v₀ t = linearHeatMean V hV v₀ t / nonlinearHeatDenom V hV v₀ t := by
  rw [nonlinearHeatMean_def, nonlinearHeatFlow_eq_inv_denom_smul hV ht v₀, map_smul, smul_eq_mul,
    div_eq_inv_mul, linearHeatMean_def]

/-- Exact algebraic shift `g̃(t) - 1 = (g̃₀ - 1) / D(t)` whenever `t ≥ 0` and `D(t) ≠ 0`. -/
theorem nonlinearHeatMean_sub_one_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 ≤ t) (hD : nonlinearHeatDenom V hV v₀ t ≠ 0) :
    nonlinearHeatMean V hV v₀ t - 1 = (spatialMean v₀ - 1) / nonlinearHeatDenom V hV v₀ t := by
  rw [nonlinearHeatMean_eq_div_denom hV v₀ ht,
    nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]
  rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht] at hD
  field_simp [hD]; ring

/-- Differential equation `g̃'(t) = (∫₀¹ V ṽ) (g̃(t) - 1)` for `t > 0` with `D(t) ≠ 0`
(`main.tex` §4.2.2 Eq. `\label{eqmean}`). -/
theorem hasDerivAt_nonlinearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) (hD : nonlinearHeatDenom V hV v₀ t ≠ 0) :
    HasDerivAt (nonlinearHeatMean V hV v₀)
      (⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (nonlinearHeatFlow V hV t v₀)⟫_ℝ *
        (nonlinearHeatMean V hV v₀ t - 1)) t := by
  have h1 := hasDerivAt_linearHeatMean hV v₀ ht
  rw [← inner_potentialL2_linearHeatFlow_eq_integral hV v₀ ht.le] at h1
  have hdiv := h1.div (hasDerivAt_nonlinearHeatDenom hV v₀ ht.le) hD
  have hev : (fun s ↦ linearHeatMean V hV v₀ s / nonlinearHeatDenom V hV v₀ s) =ᶠ[𝓝 t]
      nonlinearHeatMean V hV v₀ :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (nonlinearHeatMean_eq_div_denom hV v₀ hs.le).symm
  refine (hdiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hval_smul :
      TauCeti.W1p.value ((nonlinearHeatDenom V hV v₀ t)⁻¹ • linearHeatFlow V hV t v₀) =
        (nonlinearHeatDenom V hV v₀ t)⁻¹ • TauCeti.W1p.value (linearHeatFlow V hV t v₀) := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [nonlinearHeatMean_eq_div_denom hV v₀ ht.le, nonlinearHeatFlow_of_pos hV ht v₀, hval_smul,
    inner_smul_right]
  field_simp [hD]; ring

/-- Trichotomy case `g̃₀ > 1` (`main.tex` Eq. `\label{intgtilde}`): `g̃(t) > 1` within the
lifespan `0 < D(t)` (`t ≥ 0`). -/
theorem nonlinearHeatMean_gt_one_of_one_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hm : 1 < spatialMean v₀) {t : ℝ} (ht : 0 ≤ t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) :
    1 < nonlinearHeatMean V hV v₀ t := by
  linarith [nonlinearHeatMean_sub_one_eq hV v₀ ht hD.ne', div_pos (sub_pos.mpr hm) hD]

/-- Strict monotonicity of `g̃(t)` on `[0, T]` when `v₀ ∈ posH1Set`, `1 < spatialMean v₀`, and
`0 < nonlinearHeatDenom V hV v₀ T`. -/
theorem strictMonoOn_nonlinearHeatMean_of_one_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : 1 < spatialMean v₀) {T : ℝ}
    (hDT : 0 < nonlinearHeatDenom V hV v₀ T) :
    StrictMonoOn (nonlinearHeatMean V hV v₀) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hD₁ : 0 < nonlinearHeatDenom V hV v₀ t₁ :=
    hDT.trans_le (antitoneOn_nonlinearHeatDenom hV hv₀ (mem_Ici.mpr ht₁.1)
      (mem_Ici.mpr (ht₁.1.trans (hlt.le.trans ht₂.2))) (hlt.le.trans ht₂.2))
  have hD₂ : 0 < nonlinearHeatDenom V hV v₀ t₂ :=
    hDT.trans_le (antitoneOn_nonlinearHeatDenom hV hv₀ (mem_Ici.mpr ht₂.1)
      (mem_Ici.mpr (ht₁.1.trans (hlt.le.trans ht₂.2))) ht₂.2)
  have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hm) hD₂
    (strictAntiOn_nonlinearHeatDenom hV hv₀ (mem_Ici.mpr ht₁.1) (mem_Ici.mpr ht₂.1) hlt)
  linarith [nonlinearHeatMean_sub_one_eq hV v₀ ht₁.1 hD₁.ne',
    nonlinearHeatMean_sub_one_eq hV v₀ ht₂.1 hD₂.ne']

/-- Trichotomy case `g̃₀ = 1` (`main.tex` Eq. `\label{intgtilde}`): `g̃(t) = 1` for all `t ≥ 0`
whenever `v₀ ∈ unitMeanPosH1Set`. -/
theorem nonlinearHeatMean_eq_one_of_eq_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatMean V hV v₀ t = 1 := by
  rw [nonlinearHeatMean_eq_div_denom hV v₀ ht, nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht]
  exact div_self (linearHeatMean_pos_of_mem_posH1Set hV ht hv₀.1).ne'

/-- Invariance of `unitMeanPosH1Set` (`\mathcal{P}_1`, `main.tex` Eq. `\label{fN}`):
`nonlinearHeatFlow V hV t` maps `unitMeanPosH1Set` into itself for every `t ≥ 0`. -/
theorem nonlinearHeatFlow_mem_unitMeanPosH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatFlow V hV t v₀ ∈ unitMeanPosH1Set := by
  have hD : 0 < nonlinearHeatDenom V hV v₀ t := by
    rw [nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht]
    exact linearHeatMean_pos_of_mem_posH1Set hV ht hv₀.1
  exact ⟨nonlinearHeatFlow_mem_posH1Set hV hv₀.1 ht hD,
    nonlinearHeatMean_eq_one_of_eq_one hV hv₀ ht⟩

/-- Semiflow law `Φ^{t+s}_𝒩(v₀) = Φ^t_𝒩(Φ^s_𝒩(v₀))` on `unitMeanPosH1Set` for `t, s ≥ 0`. -/
theorem nonlinearHeatFlow_add_of_mem_unitMeanPosH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    nonlinearHeatFlow V hV (t + s) v₀ =
      nonlinearHeatFlow V hV t (nonlinearHeatFlow V hV s v₀) := by
  have hvs := nonlinearHeatFlow_mem_unitMeanPosH1Set hV hv₀ hs
  have hadd : linearHeatFlow V hV (t + s) v₀ =
      linearHeatFlow V hV t (linearHeatFlow V hV s v₀) := by
    rw [linearHeatFlow_add hV ht hs, ContinuousLinearMap.comp_apply]
  rw [nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV hv₀ (add_nonneg ht hs),
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV hvs ht,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV hv₀ hs]
  have hmean_s : linearHeatMean V hV
      ((linearHeatMean V hV v₀ s)⁻¹ • linearHeatFlow V hV s v₀) t =
      (linearHeatMean V hV v₀ s)⁻¹ * linearHeatMean V hV v₀ (t + s) := by
    simp only [linearHeatMean_def, map_smul, smul_eq_mul, ← hadd]
  have hgs : linearHeatMean V hV v₀ s ≠ 0 :=
    (linearHeatMean_pos_of_mem_posH1Set hV hs hv₀.1).ne'
  rw [hmean_s, map_smul, ← hadd, smul_smul, mul_inv]
  congr 1; field_simp [hgs]

/-- Trichotomy case `0 < g̃₀ < 1` lower bound (`main.tex` Eq. `\label{intgtilde}`):
`g̃₀ e^{-t sup V} ≤ g̃(t)` for all `v₀ ∈ posH1Set` with `spatialMean v₀ ≤ 1` and `t ≥ 0`. -/
theorem exp_neg_supPot_mul_spatialMean_le_nonlinearHeatMean {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set)
    (hm : spatialMean v₀ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    spatialMean v₀ * Real.exp (-supPot V * t) ≤ nonlinearHeatMean V hV v₀ t := by
  have hD_pos : 0 < nonlinearHeatDenom V hV v₀ t := by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]
    linarith [linearHeatMean_pos_of_mem_posH1Set hV ht hv₀]
  have hD_le : nonlinearHeatDenom V hV v₀ t ≤ 1 := by
    simpa only [nonlinearHeatDenom_zero] using
      antitoneOn_nonlinearHeatDenom hV hv₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [nonlinearHeatMean_eq_div_denom hV v₀ ht]
  have h1 := le_div_self (linearHeatMean_pos_of_mem_posH1Set hV ht hv₀).le hD_pos hD_le
  linarith [exp_neg_supPot_mul_spatialMean_le_linearHeatMean hV ht hv₀]

/-- Trichotomy case `0 < g̃₀ < 1` upper bound (`main.tex` Eq. `\label{intgtilde}`):
`g̃(t) < 1` for all `t ≥ 0` whenever `v₀ ∈ posH1Set` and `spatialMean v₀ < 1`. -/
theorem nonlinearHeatMean_lt_one_of_lt_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : spatialMean v₀ < 1) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatMean V hV v₀ t < 1 := by
  have hD_pos : 0 < nonlinearHeatDenom V hV v₀ t := by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]
    linarith [linearHeatMean_pos_of_mem_posH1Set hV ht hv₀]
  linarith [nonlinearHeatMean_sub_one_eq hV v₀ ht hD_pos.ne',
    div_neg_of_neg_of_pos (sub_neg.mpr hm) hD_pos]

/-- Strict anti-monotonicity of `g̃(t)` on `[0, ∞)` when `v₀ ∈ posH1Set` and
`spatialMean v₀ < 1`. -/
theorem strictAntiOn_nonlinearHeatMean_of_lt_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : spatialMean v₀ < 1) :
    StrictAntiOn (nonlinearHeatMean V hV v₀) (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hD₁ : 0 < nonlinearHeatDenom V hV v₀ t₁ := by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht₁]
    linarith [linearHeatMean_pos_of_mem_posH1Set hV ht₁ hv₀]
  have hD₂ : 0 < nonlinearHeatDenom V hV v₀ t₂ := by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht₂]
    linarith [linearHeatMean_pos_of_mem_posH1Set hV ht₂ hv₀]
  have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hm) hD₂
    (strictAntiOn_nonlinearHeatDenom hV hv₀ ht₁ ht₂ hlt)
  have he₁ := nonlinearHeatMean_sub_one_eq hV v₀ ht₁ hD₁.ne'
  have he₂ := nonlinearHeatMean_sub_one_eq hV v₀ ht₂ hD₂.ne'
  have hneg : ∀ d : ℝ, (spatialMean v₀ - 1) / d = -((1 - spatialMean v₀) / d) := fun d ↦ by ring
  rw [hneg] at he₁ he₂; linarith

end PositivityAndMeanTrichotomy

/-! ### 2. Global Existence (`g̃₀ ≤ 1`), `C^∞` Regularity (`g̃₀ = 1`), and Blow-Up (`g̃₀ > 1`) -/

section GlobalExistenceRegularityAndBlowup

/-- For `v₀ ∈ posH1Set` with `spatialMean v₀ ≤ 1`, the denominator `nonlinearHeatDenom V hV v₀ t`
remains strictly positive for all `t ≥ 0`. -/
theorem pos_nonlinearHeatDenom_of_spatialMean_le_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : spatialMean v₀ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < nonlinearHeatDenom V hV v₀ t := by
  rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]
  linarith [linearHeatMean_pos_of_mem_posH1Set hV ht hv₀]

/-- Global existence in `H¹(0, 1)` (`main.tex` §4.2.3 `\label{globN}`): for every `v₀ ∈ posH1Set`
with `spatialMean v₀ ≤ 1` and every `T ≥ 0`, `nonlinearHeatFlow` is a strong-in-time `H¹` solution
on `[0, T]`. -/
theorem isNonlinearHeatSolutionOn_nonlinearHeatFlow_of_spatialMean_le_one {V : ℝ → ℝ}
    (hV : IsRegularPosPotential V) {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set)
    (hm : spatialMean v₀ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    IsNonlinearHeatSolutionOn V hV T v₀ (fun t ↦ nonlinearHeatFlow V hV t v₀)
      (nonlinearHeatTimeDeriv V hV v₀) :=
  isNonlinearHeatSolutionOn_nonlinearHeatFlow hV hT fun _ ht ↦
    pos_nonlinearHeatDenom_of_spatialMean_le_one hV hv₀ hm ht.1

/-- Global `L²(0, 1)` exponential growth bound (`main.tex` §4.2.3 Eq. `\label{exglob}`):
`‖ṽ(t)‖_{L²} ≤ e^{t sup V} ‖v₀‖_{L²}` for all `v₀ ∈ posH1Set` with `spatialMean v₀ ≤ 1` and
`t ≥ 0`. -/
theorem norm_value_nonlinearHeatFlow_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : spatialMean v₀ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.W1p.value (nonlinearHeatFlow V hV t v₀)‖ ≤
      Real.exp (supPot V * t) * ‖TauCeti.W1p.value v₀‖ := by
  have hexp_le : Real.exp (-supPot V * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hV.supPot_pos.le) ht)
  have hD_lb : Real.exp (-supPot V * t) ≤ nonlinearHeatDenom V hV v₀ t := by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]
    nlinarith [exp_neg_supPot_mul_spatialMean_le_linearHeatMean hV ht hv₀]
  have hinv_le : (nonlinearHeatDenom V hV v₀ t)⁻¹ ≤ Real.exp (supPot V * t) := by
    have h1 := inv_anti₀ (Real.exp_pos _) hD_lb; rwa [← Real.exp_neg, neg_mul, neg_neg] at h1
  have hv_le : ‖TauCeti.W1p.value (linearHeatFlow V hV t v₀)‖ ≤ ‖TauCeti.W1p.value v₀‖ := by
    have hen := linearHeat_energy_identity ht (isLinearHeatSolutionOn_linearHeatFlow hV ht v₀)
      (right_mem_Icc.2 ht)
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, schrodingerForm V hV
        (linearHeatFlow V hV s v₀) (linearHeatFlow V hV s v₀) :=
      intervalIntegral.integral_nonneg ht fun s _ ↦
        (isCoercive_schrodingerForm hV).apply_self_nonneg _
    have hsq : ‖TauCeti.W1p.value (linearHeatFlow V hV t v₀)‖ ^ 2 ≤
        ‖TauCeti.W1p.value v₀‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (TauCeti.W1p.value (linearHeatFlow V hV t v₀)),
      norm_nonneg (TauCeti.W1p.value v₀)]
  rw [nonlinearHeatFlow_eq_inv_denom_smul hV ht v₀, ← TauCeti.W1p.valueL_apply, map_smul,
    TauCeti.W1p.valueL_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pos_nonlinearHeatDenom_of_spatialMean_le_one hV hv₀ hm ht))]
  exact mul_le_mul hinv_le hv_le (norm_nonneg _) (Real.exp_pos _).le

private def dIccN (f : ℝ → ℝ) : ℝ → ℝ := derivWithin f (Icc (0 : ℝ) 1)

private lemma isFiniteMeasure_Ioo_dyn (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma dIccN_iterate_congr {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccN^[k] f) (dIccN^[k] g) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply, dIccN]
    exact derivWithin_congr ih (ih hx)

private lemma contDiffOn_dIccN_iterate {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (dIccN^[k] f) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) (dIccN^[k] f) (Icc (0 : ℝ) 1) := by simpa using ih
    exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h1).2.2

private lemma dIccN_iterate_sub {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccN^[k] (f - g)) (dIccN^[k] f - dIccN^[k] g) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply]
    rw [dIccN, derivWithin_congr ih (ih hx)]
    exact (((contDiffOn_dIccN_iterate hf k).differentiableOn (by simp) x hx).hasDerivWithinAt.sub
      ((contDiffOn_dIccN_iterate hg k).differentiableOn
        (by simp) x hx).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma dIccN_iterate_const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    EqOn (dIccN^[k] (fun x ↦ c * f x)) (fun x ↦ c * dIccN^[k] f x) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx; simp only [Function.iterate_succ', Function.comp_apply]
    rw [dIccN, derivWithin_congr ih (ih hx)]
    exact (((contDiffOn_dIccN_iterate hf k).differentiableOn
      (by simp) x hx).hasDerivWithinAt.const_mul c).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma dIccN_iterate_mul_le {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 1, |dIccN^[j] g x| ≤ B) →
      ∀ x ∈ Icc (0 : ℝ) 1, |dIccN^[k] (fun y ↦ f y * g y) x| ≤ C * B := by
  induction k generalizing f with
  | zero =>
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 0 M, le_max_left 0 M, fun {_} _ {_} _ hB x hx ↦ ?_⟩
    rw [Function.iterate_zero_apply, abs_mul]
    exact mul_le_mul ((hM x hx).trans (le_max_right 0 M)) (hB 0 (Nat.zero_le _) x hx)
      (abs_nonneg _) (le_max_left 0 M)
  | succ k ih =>
    obtain ⟨C₁, hC₁, hih1⟩ := ih hf
    obtain ⟨C₂, hC₂, hih2⟩ := ih (contDiffOn_dIccN_iterate hf 1)
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {g} hg {B} hB_nn hB x hx ↦ ?_⟩
    have hprod_d : EqOn (dIccN (fun y ↦ f y * g y))
        (fun y ↦ dIccN f y * g y + f y * dIccN g y) (Icc (0 : ℝ) 1) := fun y hy ↦
      (((hf.differentiableOn (by simp) y hy).hasDerivWithinAt).mul
        ((hg.differentiableOn (by simp) y hy).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one y hy)
    have hsum_d : dIccN^[k] (fun y ↦ dIccN f y * g y + f y * dIccN g y) x =
        dIccN^[k] (fun z ↦ dIccN f z * g z) x + dIccN^[k] (fun z ↦ f z * dIccN g z) x := by
      have hsub := dIccN_iterate_sub ((contDiffOn_dIccN_iterate hf 1).mul hg)
        ((contDiffOn_const (c := (-1 : ℝ))).mul (hf.mul (contDiffOn_dIccN_iterate hg 1))) k hx
      have h1 := dIccN_iterate_congr (fun z _ ↦ show dIccN f z * g z + f z * dIccN g z =
        ((fun w ↦ dIccN f w * g w) - fun w ↦ -1 * (f w * dIccN g w)) z by
          simp only [Pi.sub_apply]; ring) k hx
      have h3 := dIccN_iterate_const_mul (-1 : ℝ) (hf.mul (contDiffOn_dIccN_iterate hg 1)) k hx
      simp only [Function.iterate_one, Pi.sub_apply] at hsub h3
      rw [h1, hsub, h3]; ring
    have h2' : |dIccN^[k] (fun z ↦ dIccN f z * g z) x| ≤ C₂ * B :=
      (congrArg abs (dIccN_iterate_congr (fun z _ ↦
        show dIccN f z * g z = dIccN^[1] f z * g z by rw [Function.iterate_one]) k hx)).le.trans
        (hih2 hg hB_nn (fun j hj y hy ↦ hB j (Nat.le_succ_of_le hj) y hy) x hx)
    have h1' : |dIccN^[k] (fun z ↦ f z * dIccN g z) x| ≤ C₁ * B :=
      hih1 (contDiffOn_dIccN_iterate hg 1) hB_nn
        (fun j hj y hy ↦ by
          rw [← Function.iterate_add_apply]
          exact hB (j + 1) (Nat.succ_le_succ hj) y hy) x hx
    rw [Function.iterate_succ_apply, dIccN_iterate_congr hprod_d k hx, hsum_d]
    exact (abs_add_le _ _).trans ((add_le_add h2' h1').trans_eq (by ring))

private lemma abs_dIccN_iterate_eigenfunc_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 1,
      |dIccN^[j] (eigenfunc V n) x| ≤ C * (1 + eigenval V n) ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · refine ⟨2, by norm_num, fun n j hj x hx ↦ ?_⟩
      cases Nat.eq_zero_of_le_zero hj; rw [Function.iterate_zero_apply, pow_one]
      have hsq : Real.sqrt (eigenval V n) ≤ 1 + eigenval V n := by
        nlinarith [Real.sqrt_nonneg (eigenval V n), Real.sq_sqrt (eigenval_pos hV n).le]
      linarith [abs_eigenfunc_le hV n hx, hsq, (eigenval_pos hV n).le]
    · refine ⟨max 2 (potConst V), by positivity, fun n j hj x hx ↦ ?_⟩
      have hμ := (eigenval_pos hV n).le; have hbase1 : 1 ≤ 1 + eigenval V n := by linarith
      rcases Nat.of_le_succ hj with hj0 | rfl
      · cases Nat.eq_zero_of_le_zero hj0; rw [Function.iterate_zero_apply]
        have hsq : Real.sqrt (eigenval V n) ≤ 1 + eigenval V n := by
          nlinarith [Real.sqrt_nonneg (eigenval V n), Real.sq_sqrt hμ]
        have h0 : |eigenfunc V n x| ≤ 2 * (1 + eigenval V n) ^ 1 := by
          rw [pow_one]; linarith [abs_eigenfunc_le hV n hx, hsq]
        exact h0.trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ hbase1 (by norm_num)) (by positivity) (by positivity))
      · rw [Function.iterate_one]
        have hpos : 0 ≤ potConst V * (1 + eigenval V n) :=
          mul_nonneg (potConst_pos V).le (zero_le_one.trans hbase1)
        have h1 : |dIccN (eigenfunc V n) x| ≤ potConst V * (1 + eigenval V n) ^ 2 :=
          (abs_derivWithin_eigenfunc_le hV n hx).trans (by nlinarith)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · obtain ⟨C₁, hC₁, hbound_k⟩ := ih k (by omega)
      obtain ⟨C₁', hC₁', hbound_k1⟩ := ih (k + 1) (by omega)
      obtain ⟨C₂, hC₂, hmul⟩ := dIccN_iterate_mul_le hV.contDiffOn k
      refine ⟨max C₁' (C₂ * C₁ + C₁), le_trans hC₁' (le_max_left _ _), fun n j hj x hx ↦ ?_⟩
      have hμ := (eigenval_pos hV n).le; have hbase1 : 1 ≤ 1 + eigenval V n := by linarith
      rcases Nat.of_le_succ hj with hj' | rfl
      · exact (hbound_k1 n j hj' x hx).trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ hbase1 (by omega)) (by positivity) (by positivity))
      · have hode : EqOn (dIccN^[2] (eigenfunc V n))
            ((fun y ↦ V y * eigenfunc V n y) - fun y ↦ eigenval V n * eigenfunc V n y)
            (Icc (0 : ℝ) 1) := fun y hy ↦ by
          rw [Function.iterate_succ_apply, Function.iterate_one, Pi.sub_apply]; dsimp only [dIccN]
          linarith [secondDerivWithin_eigenfunc_sub_mul_eq hV n hy]
        have hsub := dIccN_iterate_sub (hV.contDiffOn.mul (contDiffOn_eigenfunc hV n))
          ((contDiffOn_const (c := eigenval V n)).mul (contDiffOn_eigenfunc hV n)) k hx
        have hcmul := dIccN_iterate_const_mul (eigenval V n) (contDiffOn_eigenfunc hV n) k hx
        rw [show (k + 1).succ = k + 2 by omega, Function.iterate_add_apply,
          dIccN_iterate_congr hode k hx]
        dsimp only [Pi.sub_apply] at hsub; rw [hsub, hcmul]
        have h1 := hmul (contDiffOn_eigenfunc hV n) (by positivity) (hbound_k n) x hx
        have h2 : |eigenval V n * dIccN^[k] (eigenfunc V n) x| ≤
            C₁ * (1 + eigenval V n) ^ (k + 2) := by
          rw [abs_mul, abs_of_nonneg hμ]
          calc eigenval V n * |dIccN^[k] (eigenfunc V n) x|
              ≤ (1 + eigenval V n) * (C₁ * (1 + eigenval V n) ^ (k + 1)) :=
                mul_le_mul (by linarith) (hbound_k n k le_rfl x hx) (abs_nonneg _) (by positivity)
            _ = C₁ * (1 + eigenval V n) ^ (k + 2) := by rw [pow_succ]; ring
        have hpow13 := pow_le_pow_right₀ hbase1 (show k + 1 ≤ k + 3 by omega)
        have hpow23 := pow_le_pow_right₀ hbase1 (show k + 2 ≤ k + 3 by omega)
        calc _ ≤ |dIccN^[k] (fun y ↦ V y * eigenfunc V n y) x| +
                |eigenval V n * dIccN^[k] (eigenfunc V n) x| := abs_sub _ _
          _ ≤ C₂ * (C₁ * (1 + eigenval V n) ^ (k + 3)) +
                C₁ * (1 + eigenval V n) ^ (k + 3) :=
              add_le_add (h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow13 hC₁) hC₂))
                (h2.trans (mul_le_mul_of_nonneg_left hpow23 hC₁))
          _ ≤ max C₁' (C₂ * C₁ + C₁) * (1 + eigenval V n) ^ (k + 3) := by
              rw [← mul_assoc, ← add_mul]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma hasDerivWithinAt_tsum_Icc_nh {f f' : ℕ → ℝ → ℝ} {u u' : ℕ → ℝ}
    (hf_cont : ∀ n, ContinuousOn (f n) (Icc 0 1)) (hf'_cont : ∀ n, ContinuousOn (f' n) (Icc 0 1))
    (hf_deriv : ∀ n, ∀ ξ ∈ Ioo (0 : ℝ) 1, HasDerivAt (f n) (f' n ξ) ξ)
    (hu_sum : Summable u) (hu_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f n x‖ ≤ u n)
    (hu'_sum : Summable u') (hu'_bd : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖f' n x‖ ≤ u' n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) (Icc 0 1) x := by
  have hcont' : ContinuousOn (fun y ↦ ∑' n, f' n y) (Icc 0 1) :=
    continuousOn_tsum hf'_cont hu'_sum hu'_bd
  have hftc : ∀ y ∈ Icc (0 : ℝ) 1,
      (∑' n, f n y) = (∑' n, f n 0) + ∫ ξ in (0 : ℝ)..y, ∑' n, f' n ξ := fun y hy ↦ by
    have hsub : Ioo (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)
    have hswap : ∫ ξ in (0 : ℝ)..y, (∑' n, f' n ξ) = ∑' n, ∫ ξ in (0 : ℝ)..y, f' n ξ := by
      simp_rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
      refine (integral_tsum_of_summable_integral_norm
        (fun n ↦ (hf'_cont n).integrableOn_Icc.mono_set hsub) ?_).symm
      have := isFiniteMeasure_Ioo_dyn 0 y
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hu'_sum.mul_left y)
      rw [← (show (∫ _ in Ioo (0 : ℝ) y, u' n) = y * u' n by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hy.1])]
      exact setIntegral_mono_on ((hf'_cont n).norm.integrableOn_Icc.mono_set hsub)
        (integrableOn_const (hs := by simp)) measurableSet_Ioo
        fun ξ hξ ↦ hu'_bd n ξ ⟨hξ.1.le, hξ.2.le.trans hy.2⟩
    rw [hswap]; simp_rw [fun n ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      ((hf_cont n).mono (Icc_subset_Icc_right hy.2))
      (fun ξ hξ ↦ hf_deriv n ξ ⟨hξ.1, hξ.2.trans_le hy.2⟩)
      (((hf'_cont n).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)]
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n y hy).tsum_sub
      (Summable.of_norm_bounded hu_sum fun n ↦ hu_bd n 0 (left_mem_Icc.2 zero_le_one))]; ring
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    ((hcont'.intervalIntegrable_of_Icc zero_le_one).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    ⟨Icc 0 1, self_mem_nhdsWithin, hcont'.aestronglyMeasurable measurableSet_Icc⟩
    (hcont' x hx)).const_add (∑' n, f n 0)).congr hftc (hftc x hx)

private lemma summable_one_add_eigenval_pow_mul_exp_nh {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (p : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n ↦ (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
  let K : ℝ := (infPot V)⁻¹ + 1
  have hK_nn : 0 ≤ K := by dsimp [K]; have := hV.infPot_pos; positivity
  refine Summable.of_nonneg_of_le (fun n ↦ by have := (eigenval_pos hV n).le; positivity)
    (fun n ↦ ?_)
    ((summable_one_div_eigenval hV).mul_left (K ^ p * ((p + 1).factorial / t ^ (p + 1))))
  have hμ := eigenval_pos hV n
  have h1 : 1 ≤ (infPot V)⁻¹ * eigenval V n := by
    rw [inv_mul_eq_div, one_le_div hV.infPot_pos]; exact infPot_le_eigenval hV n
  have hpow : (1 + eigenval V n) ^ p ≤ K ^ p * (eigenval V n) ^ p :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + eigenval V n ≤ K * eigenval V n)
      p).trans_eq (mul_pow _ _ _)
  have hexp :
      (eigenval V n * t) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤ (p + 1).factorial := by
    have hA := (div_le_iff₀' (by positivity : (0 : ℝ) < (p + 1).factorial)).mp
      (Real.pow_div_factorial_le_exp (eigenval V n * t) (by positivity) (p + 1))
    exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hμ_exp : (eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t) ≤
      (p + 1).factorial / t ^ (p + 1) := by
    rw [mul_pow] at hexp; rw [le_div_iff₀ (pow_pos ht _)]
    exact (by ring : eigenval V n ^ (p + 1) * Real.exp (-eigenval V n * t) * t ^ (p + 1) =
      eigenval V n ^ (p + 1) * t ^ (p + 1) * Real.exp (-eigenval V n * t)).le.trans hexp
  calc (1 + eigenval V n) ^ p * Real.exp (-eigenval V n * t)
      ≤ K ^ p * ((eigenval V n) ^ p * Real.exp (-eigenval V n * t)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = K ^ p * (((eigenval V n) ^ (p + 1) * Real.exp (-eigenval V n * t)) *
          (1 / eigenval V n)) := by rw [pow_succ]; field_simp [hμ.ne']
    _ ≤ (K ^ p * ((p + 1).factorial / t ^ (p + 1))) * (1 / eigenval V n) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_exp (by positivity))
          (pow_nonneg hK_nn p)).trans_eq (by ring)

/-- Spatial `ContDiffOn ℝ ∞` regularity on `[0, 1]` of `linearHeatEval V hV v₀ t` for `t > 0`. -/
theorem contDiffOn_infty_space_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun x ↦ linearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) := by
  let u₀ := TauCeti.W1p.value v₀
  have hc_le : ∀ n, |fourierCoeffL2 V n u₀| ≤ ‖u₀‖ := fun n ↦ by
    rw [fourierCoeffL2_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV n, one_mul])
  have hterm_bd : ∀ m : ℕ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIccN^[m] (eigenfunc V n) x‖ ≤ u n := fun m ↦ by
    obtain ⟨C, _, hbd⟩ := abs_dIccN_iterate_eigenfunc_le hV m
    refine ⟨fun n ↦ (‖u₀‖ * C) * ((1 + eigenval V n) ^ (m + 1) * Real.exp (-eigenval V n * t)),
      (summable_one_add_eigenval_pow_mul_exp_nh hV (m + 1) ht).mul_left (‖u₀‖ * C),
      fun n x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc_le n) (Real.exp_pos _).le)
      (hbd n m le_rfl x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hd_all : ∀ (m : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
          dIccN^[m] (eigenfunc V n) y)
        (∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
          dIccN^[m + 1] (eigenfunc V n) x) (Icc 0 1) x := fun m x hx ↦ by
    obtain ⟨u₁, hu₁_sum, hu₁_bd⟩ := hterm_bd m
    obtain ⟨u₂, hu₂_sum, hu₂_bd⟩ := hterm_bd (m + 1)
    exact hasDerivWithinAt_tsum_Icc_nh
      (fun n ↦ (continuousOn_const (c := Real.exp (-eigenval V n * t) *
        fourierCoeffL2 V n u₀)).mul
        (contDiffOn_dIccN_iterate (contDiffOn_eigenfunc hV n) m).continuousOn)
      (fun n ↦ (continuousOn_const (c := Real.exp (-eigenval V n * t) *
        fourierCoeffL2 V n u₀)).mul
        (contDiffOn_dIccN_iterate (contDiffOn_eigenfunc hV n) (m + 1)).continuousOn)
      (fun n ξ hξ ↦ by
        rw [Function.iterate_succ_apply']
        exact (((contDiffOn_dIccN_iterate (contDiffOn_eigenfunc hV n) m).differentiableOn
          (by simp) ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hξ.1 hξ.2)).const_mul _)
      hu₁_sum hu₁_bd hu₂_sum hu₂_bd hx
  have hseries_cd : ∀ (j m : ℕ), ContDiffOn ℝ j
      (fun y ↦ ∑' n, Real.exp (-eigenval V n * t) * fourierCoeffL2 V n u₀ *
        dIccN^[m] (eigenfunc V n) y) (Icc (0 : ℝ) 1) := by
    intro j; induction j with
    | zero =>
      intro m; obtain ⟨u₁, hu₁_sum, hu₁_bd⟩ := hterm_bd m
      rw [Nat.cast_zero, contDiffOn_zero]
      exact continuousOn_tsum (fun n ↦ (continuousOn_const (c := Real.exp (-eigenval V n * t) *
        fourierCoeffL2 V n u₀)).mul
        (contDiffOn_dIccN_iterate (contDiffOn_eigenfunc hV n) m).continuousOn) hu₁_sum hu₁_bd
    | succ j ihj =>
      intro m; have hud := uniqueDiffOn_Icc zero_lt_one
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hud]
      refine ⟨fun x hx ↦ (hd_all m x hx).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
      exact (ihj (m + 1)).congr fun x hx ↦ (hd_all m x hx).derivWithin (hud x hx)
  exact (contDiffOn_infty.mpr fun j ↦ hseries_cd j 0).congr fun x _ ↦ by
    dsimp only [Function.iterate_zero_apply]
    rw [linearHeatEval_eq_linearHeatEvalOfL2 hV v₀ ht x]
    exact (hasSum_linearHeatEvalOfL2 hV u₀ ht x).tsum_eq.symm

/-- Spatial `ContDiffOn ℝ ∞` regularity on `[0, 1]` of `nonlinearHeatEval V hV v₀ t` for
`v₀ ∈ unitMeanPosH1Set` and `t > 0` (`main.tex` §4.2.4 `\label{gtilde0=1}`). -/
theorem contDiffOn_space_nonlinearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (_hv₀ : v₀ ∈ unitMeanPosH1Set) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun x ↦ nonlinearHeatEval V hV v₀ t x) (Icc (0 : ℝ) 1) :=
  (contDiffOn_const.mul (contDiffOn_infty_space_linearHeatEval hV v₀ ht)).congr
    fun x _ ↦ nonlinearHeatEval_eq_inv_denom_mul hV v₀ ht.le x

/-- Riccati lower bound `infPot V * (g̃(t) - 1) * g̃(t) ≤ g̃'(t)` for `v₀ ∈ posH1Set` with
`1 ≤ spatialMean v₀` (`main.tex` §4.2.5 `\label{blowup}`). -/
theorem riccati_le_deriv_nonlinearHeatMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : 1 ≤ spatialMean v₀) {t : ℝ} (ht : 0 < t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) :
    infPot V * (nonlinearHeatMean V hV v₀ t - 1) * nonlinearHeatMean V hV v₀ t ≤
      ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (nonlinearHeatFlow V hV t v₀)⟫_ℝ *
        (nonlinearHeatMean V hV v₀ t - 1) := by
  have hg_ge : 0 ≤ nonlinearHeatMean V hV v₀ t - 1 := by
    rw [nonlinearHeatMean_sub_one_eq hV v₀ ht.le hD.ne']
    exact div_nonneg (sub_nonneg.mpr hm) hD.le
  have hpos := nonlinearHeatFlow_mem_posH1Set hV hv₀ ht.le hD
  have hint_lb : infPot V * nonlinearHeatMean V hV v₀ t ≤
      ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (nonlinearHeatFlow V hV t v₀)⟫_ℝ := by
    rw [inner_potentialL2_value_eq_integral V hV, nonlinearHeatMean_def,
      spatialMean_eq_intervalIntegral_evalH1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul ((evalH1 (nonlinearHeatFlow V hV t v₀)).continuous.comp
        continuous_projIcc)).intervalIntegrable 0 1)
      ((hV.continuousOn.mul ((evalH1 (nonlinearHeatFlow V hV t v₀)).continuous.comp
        continuous_projIcc).continuousOn).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      fun x hx ↦ mul_le_mul_of_nonneg_right (hV.infPot_le hx) (hpos _).le
  calc infPot V * (nonlinearHeatMean V hV v₀ t - 1) * nonlinearHeatMean V hV v₀ t
      = (infPot V * nonlinearHeatMean V hV v₀ t) * (nonlinearHeatMean V hV v₀ t - 1) := by ring
    _ ≤ ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value (nonlinearHeatFlow V hV t v₀)⟫_ℝ *
          (nonlinearHeatMean V hV v₀ t - 1) := mul_le_mul_of_nonneg_right hint_lb hg_ge

/-- Exponential upper bound `D(t) ≤ 1 - spatialMean v₀ * (1 - e^{-infPot V * t})` on the
denominator for `v₀ ∈ posH1Set` and `t ≥ 0`. -/
theorem nonlinearHeatDenom_le_of_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t) :
    nonlinearHeatDenom V hV v₀ t ≤
      1 - spatialMean v₀ * (1 - Real.exp (-infPot V * t)) := by
  suffices hg_le : linearHeatMean V hV v₀ t ≤ spatialMean v₀ * Real.exp (-infPot V * t) by
    rw [nonlinearHeatDenom_eq_one_sub_spatialMean_add_linearHeatMean hV v₀ ht]; linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · suffices h : Real.exp (infPot V * t) * linearHeatMean V hV v₀ t ≤ spatialMean v₀ by
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-infPot V * t)).le
      rwa [← mul_assoc, ← Real.exp_add, show -infPot V * t + infPot V * t = 0 by ring,
        Real.exp_zero, one_mul, mul_comm] at hmul
    let φ : ℝ → ℝ := fun s ↦ Real.exp (infPot V * s) * linearHeatMean V hV v₀ s
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) t) :=
      (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (infPot V * s))).mul
        ((continuousOn_linearHeatMean hV v₀).mono Icc_subset_Ici_self)
    have hφ_hd : ∀ s ∈ interior (Icc (0 : ℝ) t),
        HasDerivAt φ (Real.exp (infPot V * s) * (infPot V * linearHeatMean V hV v₀ s +
          (-∫ x in (0 : ℝ)..1, V x * linearHeatEval V hV v₀ s x))) s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have he : HasDerivAt (fun r ↦ Real.exp (infPot V * r))
          (infPot V * Real.exp (infPot V * s)) s :=
        (((hasDerivAt_id' s).const_mul (infPot V)).congr_deriv (mul_one _)).exp.congr_deriv
          (by ring)
      exact (he.mul (hasDerivAt_linearHeatMean hV v₀ hs.1)).congr_deriv (by ring)
    have h0t := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont
      (fun s hs ↦ (hφ_hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hφ_hd s hs).deriv]; rw [interior_Icc] at hs
        have hmono := intervalIntegral.integral_mono_on zero_le_one
          (((contDiffOn_space_linearHeatEval hV v₀ hs.1).continuousOn.const_mul
            (infPot V)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          ((hV.continuousOn.mul
            (contDiffOn_space_linearHeatEval hV v₀ hs.1).continuousOn).intervalIntegrable_of_Icc
            (μ := volume) zero_le_one)
          fun x hx ↦ mul_le_mul_of_nonneg_right (hV.infPot_le hx)
            (linearHeatEval_pos_of_mem_posH1Set hV hv₀ hs.1.le hx).le
        simp only [Pi.mul_apply] at hmono
        rw [intervalIntegral.integral_const_mul,
          ← linearHeatMean_eq_intervalIntegral hV v₀ hs.1.le] at hmono
        nlinarith [Real.exp_pos (infPot V * s)])
      (left_mem_Icc.2 ht_pos.le) (right_mem_Icc.2 ht_pos.le) ht_pos.le
    dsimp only [φ] at h0t; simpa [linearHeatMean_zero] using h0t

private lemma tendsto_nonlinearHeatDenom_nhdsGT_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {T_star : ℝ} (hT : 0 < T_star)
    (hD_zero : nonlinearHeatDenom V hV v₀ T_star = 0)
    (hD_pos : ∀ t ∈ Ico 0 T_star, 0 < nonlinearHeatDenom V hV v₀ t) :
    Tendsto (nonlinearHeatDenom V hV v₀) (𝓝[<] T_star) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hlim0 : Tendsto (nonlinearHeatDenom V hV v₀) (𝓝[<] T_star) (𝓝 0) := by
    have h := ((continuous_nonlinearHeatDenom hV v₀).continuousAt (x := T_star)).tendsto.mono_left
      (nhdsWithin_le_nhds (a := T_star) (s := Iio T_star))
    rwa [hD_zero] at h
  exact ⟨hlim0, Filter.mem_of_superset (Ioo_mem_nhdsLT hT) fun t ht ↦ hD_pos t ⟨ht.1.le, ht.2⟩⟩

/-- Finite-time blow-up (`main.tex` §4.2.5 `\label{blowup}`): for every `v₀ ∈ posH1Set` with
`1 < spatialMean v₀`, there exists a unique finite blow-up time `T_* > 0` where
`nonlinearHeatDenom V hV v₀ T_* = 0`, `0 < nonlinearHeatDenom V hV v₀ t` for `t ∈ [0, T_*)`, and
`Tendsto (nonlinearHeatMean V hV v₀) (𝓝[<] T_*) atTop`. -/
theorem exists_finite_blowup_time {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) (hm : 1 < spatialMean v₀) :
    ∃! T_star : ℝ, 0 < T_star ∧ nonlinearHeatDenom V hV v₀ T_star = 0 ∧
      (∀ t ∈ Ico 0 T_star, 0 < nonlinearHeatDenom V hV v₀ t) ∧
      Tendsto (nonlinearHeatMean V hV v₀) (𝓝[<] T_star) atTop := by
  have hlim_neg : Tendsto (fun t : ℝ ↦ 1 - spatialMean v₀ * (1 - Real.exp (-infPot V * t)))
      atTop (𝓝 (1 - spatialMean v₀)) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-infPot V * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hV.infPot_pos))
    have hlim : Tendsto (fun t : ℝ ↦ 1 - spatialMean v₀ * (1 - Real.exp (-infPot V * t)))
        atTop (𝓝 (1 - spatialMean v₀ * (1 - 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub h1))
    simpa only [sub_zero, mul_one] using hlim
  obtain ⟨t₁, ht₁_neg, ht₁_pos⟩ :=
    (((hlim_neg.eventually (eventually_lt_nhds (show 1 - spatialMean v₀ < 0 by linarith))).and
      (eventually_gt_atTop (0 : ℝ)))).exists
  have hD_t₁ : nonlinearHeatDenom V hV v₀ t₁ < 0 :=
    (nonlinearHeatDenom_le_of_nonneg hV hv₀ ht₁_pos.le).trans_lt ht₁_neg
  obtain ⟨T_star, hT_mem, hT_zero⟩ := intermediate_value_Icc' ht₁_pos.le
    (continuous_nonlinearHeatDenom hV v₀).continuousOn
    ⟨hD_t₁.le, by rw [nonlinearHeatDenom_zero]; exact zero_le_one⟩
  have hT_pos : 0 < T_star := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    rw [← h0, nonlinearHeatDenom_zero] at hT_zero; norm_num at hT_zero
  have hD_pos_Ico : ∀ t ∈ Ico 0 T_star, 0 < nonlinearHeatDenom V hV v₀ t := fun t ht ↦ by
    rw [← hT_zero]; exact strictAntiOn_nonlinearHeatDenom hV hv₀ ht.1 hT_pos.le ht.2
  have hg_tendsto : Tendsto (nonlinearHeatMean V hV v₀) (𝓝[<] T_star) atTop := by
    have hquot : Tendsto
        (fun t ↦ 1 + (spatialMean v₀ - 1) / nonlinearHeatDenom V hV v₀ t) (𝓝[<] T_star) atTop :=
      tendsto_atTop_add_const_left (𝓝[<] T_star) 1
        (Tendsto.const_mul_atTop (sub_pos.mpr hm)
          (tendsto_inv_nhdsGT_zero.comp
            (tendsto_nonlinearHeatDenom_nhdsGT_zero hV v₀ hT_pos hT_zero hD_pos_Ico)))
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    linarith [nonlinearHeatMean_sub_one_eq hV v₀ ht.1.le (hD_pos_Ico t ⟨ht.1.le, ht.2⟩).ne']
  refine ⟨T_star, ⟨hT_pos, hT_zero, hD_pos_Ico, hg_tendsto⟩, fun S hS ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hD_pos_Ico S ⟨hS.1.le, hlt⟩, hS.2.1]
  · linarith [hS.2.2.1 T_star ⟨hT_pos.le, hgt⟩, hT_zero]

/-- Normalized profile identity (`main.tex` §4.2.5): for `v₀ ∈ posH1Set` and `t ≥ 0` within the
lifespan `0 < nonlinearHeatDenom V hV v₀ t`, the unit-mean rescaling
`z̃(t) = g̃(t)⁻¹ • ṽ(t)` coincides with the global solution `Φ^t_𝒩(g̃₀⁻¹ • v₀)` starting in
`unitMeanPosH1Set`. -/
theorem rescaled_nonlinearHeatFlow_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {t : ℝ} (ht : 0 ≤ t)
    (hD : 0 < nonlinearHeatDenom V hV v₀ t) :
    (nonlinearHeatMean V hV v₀ t)⁻¹ • nonlinearHeatFlow V hV t v₀ =
      nonlinearHeatFlow V hV t ((spatialMean v₀)⁻¹ • v₀) := by
  have hw₀ : (spatialMean v₀)⁻¹ • v₀ ∈ unitMeanPosH1Set :=
    inv_spatialMean_smul_mem_unitMeanPosH1Set hv₀
  have hm₀ : spatialMean v₀ ≠ 0 := (spatialMean_pos_of_mem_posH1Set hv₀).ne'
  have hgw : linearHeatMean V hV ((spatialMean v₀)⁻¹ • v₀) t =
      (spatialMean v₀)⁻¹ * linearHeatMean V hV v₀ t := by
    rw [linearHeatMean_def, linearHeatMean_def, map_smul, map_smul, smul_eq_mul]
  rw [nonlinearHeatMean_eq_div_denom hV v₀ ht, inv_div,
    nonlinearHeatFlow_eq_inv_denom_smul hV ht v₀,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV hw₀ ht,
    hgw, map_smul, smul_smul, smul_smul]
  congr 1; field_simp [hm₀, hD.ne']

/-- Simultaneous pointwise blow-up (`main.tex` §4.2.5 `\label{blowup}`): for `v₀ ∈ posH1Set` with
`1 < spatialMean v₀`, at the finite blow-up time `T_* > 0` (`nonlinearHeatDenom V hV v₀ T_* = 0`),
`nonlinearHeatEval V hV v₀ t x → +∞` as `t → T_*⁻` at every spatial point `x ∈ [0, 1]`. -/
theorem tendsto_nonlinearHeatEval_nhdsLT_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ posH1Set) {T_star : ℝ} (hT : 0 < T_star)
    (hD_zero : nonlinearHeatDenom V hV v₀ T_star = 0)
    (hD_pos : ∀ t ∈ Ico 0 T_star, 0 < nonlinearHeatDenom V hV v₀ t)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ nonlinearHeatEval V hV v₀ t x) (𝓝[<] T_star) atTop := by
  have hv_cont : ContinuousAt (fun t ↦ linearHeatEval V hV v₀ t x) T_star := by
    let δ : H1UnitInterval →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one x)).comp evalH1
    have h1 : ContinuousAt (fun t ↦ evalH1 (linearHeatFlow V hV t v₀)
        (Set.projIcc 0 1 zero_le_one x)) T_star :=
      (δ.continuous.comp_continuousOn (continuousOn_linearHeatFlow hV v₀) T_star
        hT.le).continuousAt (Ici_mem_nhds hT)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hT) fun t ht ↦
      (evalH1_linearHeatFlow_projIcc_eq hV v₀ ht.le x).symm)
  have hv_pos : 0 < linearHeatEval V hV v₀ T_star x :=
    linearHeatEval_pos_of_mem_posH1Set hV hv₀ hT.le hx
  have hprod := Tendsto.atTop_mul_pos hv_pos
    (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nonlinearHeatDenom_nhdsGT_zero hV v₀ hT hD_zero hD_pos))
    (hv_cont.tendsto.mono_left nhdsWithin_le_nhds)
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact (nonlinearHeatEval_eq_inv_denom_mul hV v₀ ht.1.le x).symm

end GlobalExistenceRegularityAndBlowup

/-! ### 3. Steady States and Global Sink (`\label{steadyN}`) -/

section SteadyStatesAndGlobalSink

/-- Unique positive unit-mean steady state
`f̃₀(x) = e₀(x) / ∫₀¹ e₀(ξ) dξ ∈ 𝒫₁` of the nonlinear heat flow (`main.tex` §4.2.6
Eq. `\label{quasistate}`). -/
def steadyStateN (V : ℝ → ℝ) : H1UnitInterval :=
  (spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0

/-- Unfolding identity for `steadyStateN`. -/
theorem steadyStateN_def (V : ℝ → ℝ) :
    steadyStateN V = (spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0 := by
  rw [steadyStateN]

/-- The steady state `steadyStateN V` belongs to `unitMeanPosH1Set` (`\mathcal{P}_1`). -/
theorem steadyStateN_mem_unitMeanPosH1Set {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    steadyStateN V ∈ unitMeanPosH1Set :=
  inv_spatialMean_smul_mem_unitMeanPosH1Set (eigenfuncH1_zero_mem_posH1Set hV)

/-- Equivalent spectral representation `f̃₀ = (μ₀ / ∫₀¹ V e₀) e₀` (`main.tex` §4.2.6
Eq. `\label{equasistate}`). -/
theorem steadyStateN_eq_eigenval_div_inner_smul {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    steadyStateN V =
      (eigenval V 0 / ⟪potentialL2 V hV.continuousOn, eigenfuncL2 V 0⟫_ℝ) • eigenfuncH1 V 0 := by
  rw [steadyStateN_def, spatialMean_eigenfuncH1_eq_div_eigenval hV 0, inv_div, fourierCoeffL2_apply,
    real_inner_comm]

/-- Invariance of `steadyStateN V` under `nonlinearHeatFlow V hV t` for all `t ≥ 0`. -/
theorem nonlinearHeatFlow_steadyStateN {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ}
    (ht : 0 ≤ t) :
    nonlinearHeatFlow V hV t (steadyStateN V) = steadyStateN V := by
  have hlin_e0 : linearHeatFlow V hV t (eigenfuncH1 V 0) =
      Real.exp (-eigenval V 0 * t) • eigenfuncH1 V 0 := by
    refine (hasSum_linearHeatFlow hV ht (eigenfuncH1 V 0)).unique ?_
    have h0 : (Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 (eigenfuncH1 V 0)) •
        eigenfuncH1 V 0 = Real.exp (-eigenval V 0 * t) • eigenfuncH1 V 0 := by
      simp [fourierCoeff_eigenfuncH1 hV 0 0]
    rw [← h0]
    exact hasSum_single 0 fun n hn ↦ by simp [fourierCoeff_eigenfuncH1 hV n 0, hn]
  have hlin_f0 : linearHeatFlow V hV t (steadyStateN V) =
      Real.exp (-eigenval V 0 * t) • steadyStateN V := by
    rw [steadyStateN_def, map_smul, hlin_e0, smul_comm]
  have hmean_f0 : linearHeatMean V hV (steadyStateN V) t = Real.exp (-eigenval V 0 * t) := by
    rw [linearHeatMean_def, hlin_f0, map_smul, smul_eq_mul,
      (steadyStateN_mem_unitMeanPosH1Set hV).2, mul_one]
  rw [nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV (steadyStateN_mem_unitMeanPosH1Set hV) ht,
    hmean_f0, hlin_f0, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- Uniqueness of steady states in `posH1Set` (`main.tex` §4.2.6 Eq. `\label{quasieq}`): any
`s ∈ posH1Set` solving `-∂_{xx}^2 s + V s = (∫₀¹ V s) s` weakly in `H¹(0, 1)` coincides with
`steadyStateN V`. -/
theorem eq_steadyStateN_of_steady {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {s : H1UnitInterval} (hs : s ∈ posH1Set)
    (hsteady : ∀ w : H1UnitInterval,
      schrodingerForm V hV s w =
        ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value s⟫_ℝ *
          ⟪TauCeti.W1p.value s, TauCeti.W1p.value w⟫_ℝ) :
    s = steadyStateN V := by
  obtain ⟨hμ, hs_smul⟩ := eq_eigenval_zero_and_smul_of_mem_posH1Set hV hs hsteady
  have hinner_eq : ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value s⟫_ℝ =
      fourierCoeff V 0 s * (eigenval V 0 * spatialMean (eigenfuncH1 V 0)) := by
    calc ⟪potentialL2 V hV.continuousOn, TauCeti.W1p.value s⟫_ℝ
        = ⟪potentialL2 V hV.continuousOn,
            TauCeti.W1p.value (fourierCoeff V 0 s • eigenfuncH1 V 0)⟫_ℝ := by rw [← hs_smul]
      _ = fourierCoeff V 0 s * ⟪potentialL2 V hV.continuousOn, eigenfuncL2 V 0⟫_ℝ := by
            rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, inner_smul_right,
              eigenfuncL2_def]
      _ = fourierCoeff V 0 s * (eigenval V 0 * spatialMean (eigenfuncH1 V 0)) := by
            rw [spatialMean_eigenfuncH1_eq_div_eigenval hV 0, fourierCoeffL2_apply,
              real_inner_comm, mul_div_cancel₀ _ (eigenval_pos hV 0).ne']
  have hc0_eq : fourierCoeff V 0 s = (spatialMean (eigenfuncH1 V 0))⁻¹ :=
    eq_inv_of_mul_eq_one_left ((mul_left_cancel₀ (eigenval_pos hV 0).ne' (by linarith)).symm)
  rw [hs_smul, hc0_eq, steadyStateN_def]

/-- Global sink convergence (`main.tex` §4.2.6 line 428): for every `v₀ ∈ unitMeanPosH1Set` and
`x ∈ [0, 1]`, `nonlinearHeatEval V hV v₀ t x → evalH1 (steadyStateN V) ⟨x, hx⟩` as `t → ∞`. -/
theorem tendsto_nonlinearHeatEval_steadyStateN {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {v₀ : H1UnitInterval} (hv₀ : v₀ ∈ unitMeanPosH1Set) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ nonlinearHeatEval V hV v₀ t x) atTop
      (𝓝 (evalH1 (steadyStateN V) ⟨x, hx⟩)) := by
  have hc0 : 0 < fourierCoeff V 0 v₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV hv₀.1
  have hm_e0 : 0 < spatialMean (eigenfuncH1 V 0) :=
    spatialMean_pos_of_mem_posH1Set (eigenfuncH1_zero_mem_posH1Set hV)
  have hnum : Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) * linearHeatEval V hV v₀ t x) atTop
      (𝓝 (fourierCoeff V 0 v₀ * eigenfunc V 0 x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ abs_exp_mul_linearHeatEval_sub_le hV ht v₀ hx)
      ?_)
    simpa only [mul_zero] using (tendsto_h1Fun_atTop hV).const_mul
      ‖TauCeti.W1p.value v₀ - fourierCoeff V 0 v₀ • eigenfuncL2 V 0‖
  have hden : Tendsto (fun t ↦ Real.exp (eigenval V 0 * t) * linearHeatMean V hV v₀ t) atTop
      (𝓝 (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0))) := by
    have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(eigenval V 1 - eigenval V 0) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ abs_exp_mul_linearHeatMean_sub_le hV ht v₀)
      (by simpa only [zero_mul] using (h0.mul_const _).mul_const _))
  have hdiv := hnum.div hden (mul_ne_zero hc0.ne' hm_e0.ne')
  have hlim_eq : (fourierCoeff V 0 v₀ * eigenfunc V 0 x) /
      (fourierCoeff V 0 v₀ * spatialMean (eigenfuncH1 V 0)) =
      evalH1 (steadyStateN V) ⟨x, hx⟩ := by
    rw [steadyStateN_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      ← Set.projIcc_of_mem zero_le_one hx, ← eigenfunc_apply, div_eq_inv_mul]
    field_simp [hc0.ne', hm_e0.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.div_apply]
  rw [nonlinearHeatEval_eq_inv_denom_mul hV v₀ ht.le x,
    nonlinearHeatDenom_eq_linearHeatMean hV hv₀ ht.le, div_eq_inv_mul,
    mul_inv, mul_comm (Real.exp (eigenval V 0 * t))⁻¹, ← mul_assoc,
    mul_assoc (linearHeatMean V hV v₀ t)⁻¹, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

end SteadyStatesAndGlobalSink

end Papers.arxiv_2110_11119
