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

public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.NonlinearHeatDynamics
public import Papers.arxiv_2110_11119.NonlinearHeatSpectral
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2110_11119.LinearHeatEstimates
import Papers.arxiv_2110_11119.NonlinearHeatFlow
import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

/-!
# Nonlinear Heat Koopman Flow and Spectral Decompositions

Formalization under standard Lean axioms of the Koopman flow `𝒦^t_𝒩` associated with the
nonlocal nonlinear Neumann heat flow on the unit-mean positive manifold `UnitMeanPosH1`, its
multiplicative spectral eigen-observables, and the ordered and unconditional Koopman series
decompositions of `nonlinearHeatEval`:

1. **Nonlinear heat flow on `UnitMeanPosH1` and Koopman operator `𝒦^t_𝒩`**: continuity of the
   restricted semiflow `nonlinearHeatFlowUnitMean`, algebraic and semigroup laws of
   `nonlinearHeatKoopman` on `C(UnitMeanPosH1, ℝ)`, continuity of Fourier-ratio observables
   `fourierRatioUnitMean`, and eigen-observable relations for `fourierRatioUnitMean` and
   `psiObservableUnitMean`.
2. **Kernel series representation and Koopman decompositions**: positivity of
   `1 + nonlinearHeatKernel V v₀.1 t`, the normalized eigenfunction series expansion
   `hasSum_nonlinearHeatEval_kernel`, the ordered Koopman decomposition
   `hasSum_ordered_nonlinearHeatKoopman_eval` (valid for all `t ≥ 0` on `nhdOmegaN V`),
   identification of the stationary `(0, 0)` sink term, and unconditional `sup`-norm convergent
   Koopman decompositions `hasSum_nonlinearHeatKoopman_eval_of_tauTildeN_lt` and
   `hasSum_nonlinearHeatKoopman_eval_of_mem_nhdOmegaTildeN`.

## Main declarations

* `Papers.«arxiv-2110.11119».nonlinearHeatFlowUnitMean`,
  `Papers.«arxiv-2110.11119».continuous_nonlinearHeatFlowUnitMean`,
  `Papers.«arxiv-2110.11119».nonlinearHeatFlowUnitMeanCM`
* `Papers.«arxiv-2110.11119».nonlinearHeatKoopman`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_apply`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_add`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_smul`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_mul`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_one`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_zero_time`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_time_add`
* `Papers.«arxiv-2110.11119».fourierRatioUnitMean`,
  `Papers.«arxiv-2110.11119».psiObservableUnitMean`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_fourierRatioUnitMean`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_psiObservableUnitMean`
* `Papers.«arxiv-2110.11119».one_add_nonlinearHeatKernel_eq`,
  `Papers.«arxiv-2110.11119».one_add_nonlinearHeatKernel_pos`,
  `Papers.«arxiv-2110.11119».hasSum_nonlinearHeatEval_kernel`,
  `Papers.«arxiv-2110.11119».nonlinearHeatEval_eq_tsum_kernel`
* `Papers.«arxiv-2110.11119».hasSum_ordered_nonlinearHeatKoopman_eval`,
  `Papers.«arxiv-2110.11119».hasSum_ordered_nonlinearHeatKoopman_eval_of_mem_nhdOmegaN`,
  `Papers.«arxiv-2110.11119».nonlinearHeatKoopman_zeroIndex_term`,
  `Papers.«arxiv-2110.11119».hasSum_nonlinearHeatKoopman_eval_of_tauTildeN_lt`,
  `Papers.«arxiv-2110.11119».hasSum_nonlinearHeatKoopman_eval_of_mem_nhdOmegaTildeN`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.2.7 `\label{sssSKN}`, Eq. `\label{KON}`--`\label{vpKN3}`: Section 1.
* Section 4.2.8 `\label{sssKN}`, Eq. `\label{petitdevN}`, Eq. `\label{KDN}`, Eq. `\label{vicinN}`:
  Section 2.
* Section 4.2.9 `\label{sssAKN}`, Eq. `\label{KN}`, Eq. `\label{Omegatilde}`: Section 2.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Nonlinear Heat Koopman Flow `𝒦^t_𝒩` on `C(UnitMeanPosH1, ℝ)` -/

section NonlinearHeatKoopmanFlow

/-- Restriction of `nonlinearHeatFlow V hV t` to the invariant unit-mean positive manifold
`UnitMeanPosH1` for `t ≥ 0` (`id` for `t < 0`). -/
def nonlinearHeatFlowUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (v₀ : UnitMeanPosH1) : UnitMeanPosH1 :=
  if ht : 0 ≤ t then
    ⟨nonlinearHeatFlow V hV t v₀.1, nonlinearHeatFlow_mem_unitMeanPosH1Set hV v₀.2 ht⟩
  else v₀

/-- Unfolding identity for `nonlinearHeatFlowUnitMean`. -/
theorem nonlinearHeatFlowUnitMean_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (v₀ : UnitMeanPosH1) :
    nonlinearHeatFlowUnitMean V hV t v₀ =
      if ht : 0 ≤ t then
        ⟨nonlinearHeatFlow V hV t v₀.1, nonlinearHeatFlow_mem_unitMeanPosH1Set hV v₀.2 ht⟩
      else v₀ := by
  rw [nonlinearHeatFlowUnitMean]

/-- Underlying `H¹(0, 1)` value of `nonlinearHeatFlowUnitMean V hV t v₀` for `t ≥ 0`. -/
@[simp, grind =]
theorem val_nonlinearHeatFlowUnitMean_of_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : UnitMeanPosH1) :
    (nonlinearHeatFlowUnitMean V hV t v₀ : H1UnitInterval) = nonlinearHeatFlow V hV t v₀.1 := by
  rw [nonlinearHeatFlowUnitMean_def, dite_eq_left ht]

/-- Initial identity `nonlinearHeatFlowUnitMean V hV 0 v₀ = v₀`. -/
@[simp, grind =]
theorem nonlinearHeatFlowUnitMean_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) :
    nonlinearHeatFlowUnitMean V hV 0 v₀ = v₀ := by
  apply Subtype.ext
  rw [val_nonlinearHeatFlowUnitMean_of_nonneg hV le_rfl, nonlinearHeatFlow_zero]

/-- Semiflow law `Φ^{t+s}_𝒩(v₀) = Φ^t_𝒩(Φ^s_𝒩(v₀))` on `UnitMeanPosH1` for `t, s ≥ 0`. -/
theorem nonlinearHeatFlowUnitMean_add {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (v₀ : UnitMeanPosH1) :
    nonlinearHeatFlowUnitMean V hV (t + s) v₀ =
      nonlinearHeatFlowUnitMean V hV t (nonlinearHeatFlowUnitMean V hV s v₀) := by
  apply Subtype.ext
  rw [val_nonlinearHeatFlowUnitMean_of_nonneg hV (add_nonneg ht hs),
    val_nonlinearHeatFlowUnitMean_of_nonneg hV ht,
    val_nonlinearHeatFlowUnitMean_of_nonneg hV hs,
    nonlinearHeatFlow_add_of_mem_unitMeanPosH1Set hV v₀.2 ht hs]

/-- Continuity of `nonlinearHeatFlowUnitMean V hV t` on `UnitMeanPosH1` for every `t : ℝ`. -/
theorem continuous_nonlinearHeatFlowUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    Continuous (nonlinearHeatFlowUnitMean V hV t) := by
  by_cases ht : 0 ≤ t
  · have heq : nonlinearHeatFlowUnitMean V hV t = fun v₀ : UnitMeanPosH1 ↦
        ⟨nonlinearHeatFlow V hV t v₀.1, nonlinearHeatFlow_mem_unitMeanPosH1Set hV v₀.2 ht⟩ :=
      funext fun v₀ ↦ by rw [nonlinearHeatFlowUnitMean_def, dite_eq_left ht]
    rw [heq]
    refine Continuous.subtype_mk ?_ _
    have hmean : Continuous fun v₀ : UnitMeanPosH1 ↦ linearHeatMean V hV v₀.1 t :=
      (spatialMean.continuous.comp
        ((linearHeatFlow V hV t).continuous.comp continuous_subtype_val)).congr fun v₀ ↦
          (linearHeatMean_def V hV v₀.1 t).symm
    have hflow : Continuous fun v₀ : UnitMeanPosH1 ↦ linearHeatFlow V hV t v₀.1 :=
      (linearHeatFlow V hV t).continuous.comp continuous_subtype_val
    exact ((hmean.inv₀ fun v₀ ↦
      (linearHeatMean_pos_of_mem_posH1Set hV ht v₀.2.1).ne').smul hflow).congr fun v₀ ↦
      (nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV v₀.2 ht).symm
  · have heq : nonlinearHeatFlowUnitMean V hV t = id :=
      funext fun v₀ ↦ by rw [nonlinearHeatFlowUnitMean_def, dite_eq_right ht, id_eq]
    rw [heq]
    exact continuous_id

/-- Continuous self-map of `UnitMeanPosH1` induced by `nonlinearHeatFlowUnitMean V hV t`. -/
def nonlinearHeatFlowUnitMeanCM (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    C(UnitMeanPosH1, UnitMeanPosH1) :=
  ⟨nonlinearHeatFlowUnitMean V hV t, continuous_nonlinearHeatFlowUnitMean V hV t⟩

/-- Unfolding identity for `nonlinearHeatFlowUnitMeanCM`. -/
theorem nonlinearHeatFlowUnitMeanCM_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    nonlinearHeatFlowUnitMeanCM V hV t =
      ⟨nonlinearHeatFlowUnitMean V hV t, continuous_nonlinearHeatFlowUnitMean V hV t⟩ := by
  rw [nonlinearHeatFlowUnitMeanCM]

/-- Pointwise evaluation of `nonlinearHeatFlowUnitMeanCM`. -/
@[simp, grind =]
theorem nonlinearHeatFlowUnitMeanCM_apply (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (v₀ : UnitMeanPosH1) :
    nonlinearHeatFlowUnitMeanCM V hV t v₀ = nonlinearHeatFlowUnitMean V hV t v₀ := by
  rw [nonlinearHeatFlowUnitMeanCM_def]; rfl

/-- Nonlinear heat Koopman operator `𝒦^t_𝒩` on `C(UnitMeanPosH1, ℝ)` (`main.tex` §4.2.7
Eq. `\label{KON}`). -/
def nonlinearHeatKoopman (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(UnitMeanPosH1, ℝ)) : C(UnitMeanPosH1, ℝ) :=
  ϕ.comp (nonlinearHeatFlowUnitMeanCM V hV t)

/-- Unfolding identity for `nonlinearHeatKoopman`. -/
theorem nonlinearHeatKoopman_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV t ϕ = ϕ.comp (nonlinearHeatFlowUnitMeanCM V hV t) := by
  rw [nonlinearHeatKoopman]

/-- Pointwise evaluation `(𝒦^t_𝒩 ϕ)(v₀) = ϕ(Φ^t_𝒩(v₀))` (`main.tex` Eq. `\label{KON}`). -/
@[simp, grind =]
theorem nonlinearHeatKoopman_apply (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ : C(UnitMeanPosH1, ℝ)) (v₀ : UnitMeanPosH1) :
    nonlinearHeatKoopman V hV t ϕ v₀ = ϕ (nonlinearHeatFlowUnitMean V hV t v₀) := by
  rw [nonlinearHeatKoopman_def, ContinuousMap.comp_apply, nonlinearHeatFlowUnitMeanCM_apply]

/-- Additivity `𝒦^t_𝒩(ϕ₁ + ϕ₂) = 𝒦^t_𝒩(ϕ₁) + 𝒦^t_𝒩(ϕ₂)` of `nonlinearHeatKoopman`. -/
theorem nonlinearHeatKoopman_add (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV t (ϕ₁ + ϕ₂) =
      nonlinearHeatKoopman V hV t ϕ₁ + nonlinearHeatKoopman V hV t ϕ₂ := by
  ext v₀; simp

/-- Homogeneity `𝒦^t_𝒩(r • ϕ) = r • 𝒦^t_𝒩(ϕ)` of `nonlinearHeatKoopman`. -/
theorem nonlinearHeatKoopman_smul (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t r : ℝ)
    (ϕ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV t (r • ϕ) = r • nonlinearHeatKoopman V hV t ϕ := by
  ext v₀; simp

/-- Multiplicativity `𝒦^t_𝒩(ϕ₁ * ϕ₂) = 𝒦^t_𝒩(ϕ₁) * 𝒦^t_𝒩(ϕ₂)` of `nonlinearHeatKoopman`. -/
theorem nonlinearHeatKoopman_mul (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ)
    (ϕ₁ ϕ₂ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV t (ϕ₁ * ϕ₂) =
      nonlinearHeatKoopman V hV t ϕ₁ * nonlinearHeatKoopman V hV t ϕ₂ := by
  ext v₀; simp

/-- Preservation of `1` by `nonlinearHeatKoopman`. -/
theorem nonlinearHeatKoopman_one (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (t : ℝ) :
    nonlinearHeatKoopman V hV t 1 = 1 := by
  ext v₀; simp

/-- Initial identity `𝒦⁰_𝒩 ϕ = ϕ`. -/
theorem nonlinearHeatKoopman_zero_time (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (ϕ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV 0 ϕ = ϕ := by
  ext v₀; simp

/-- Semigroup composition law `𝒦^{t+s}_𝒩 ϕ = 𝒦^s_𝒩(𝒦^t_𝒩 ϕ)` for `t, s ≥ 0`. -/
theorem nonlinearHeatKoopman_time_add (V : ℝ → ℝ) (hV : IsRegularPosPotential V) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (ϕ : C(UnitMeanPosH1, ℝ)) :
    nonlinearHeatKoopman V hV (t + s) ϕ =
      nonlinearHeatKoopman V hV s (nonlinearHeatKoopman V hV t ϕ) := by
  ext v₀
  simp only [nonlinearHeatKoopman_apply]
  rw [nonlinearHeatFlowUnitMean_add hV ht hs v₀]

/-- Continuity of the modal Fourier ratio `v₀ ↦ c_q(v₀) / c_0(v₀)` on `UnitMeanPosH1`
(`main.tex` §4.2.7 Eq. `\label{cnsc0}`). -/
theorem continuous_fourierRatioUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (q : ℕ) :
    Continuous fun v₀ : UnitMeanPosH1 ↦ fourierCoeff V q v₀.1 / fourierCoeff V 0 v₀.1 :=
  ((fourierCoeff V q).continuous.comp continuous_subtype_val).div
    ((fourierCoeff V 0).continuous.comp continuous_subtype_val)
    fun v₀ ↦ (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'

/-- Single-mode Fourier ratio observable `c_q / c_0 ∈ C(UnitMeanPosH1, ℝ)` (`main.tex` §4.2.7
Eq. `\label{cnsc0}`). -/
def fourierRatioUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (q : ℕ) :
    C(UnitMeanPosH1, ℝ) :=
  ⟨fun v₀ ↦ fourierCoeff V q v₀.1 / fourierCoeff V 0 v₀.1,
    continuous_fourierRatioUnitMean V hV q⟩

/-- Unfolding identity for `fourierRatioUnitMean`. -/
theorem fourierRatioUnitMean_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (q : ℕ) :
    fourierRatioUnitMean V hV q =
      ⟨fun v₀ ↦ fourierCoeff V q v₀.1 / fourierCoeff V 0 v₀.1,
        continuous_fourierRatioUnitMean V hV q⟩ := by
  rw [fourierRatioUnitMean]

/-- Pointwise evaluation of `fourierRatioUnitMean`. -/
@[simp, grind =]
theorem fourierRatioUnitMean_apply (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (q : ℕ)
    (v₀ : UnitMeanPosH1) :
    fourierRatioUnitMean V hV q v₀ = fourierCoeff V q v₀.1 / fourierCoeff V 0 v₀.1 := by
  rw [fourierRatioUnitMean_def]; rfl

/-- At `q = 0`, `fourierRatioUnitMean V hV 0 = 1`. -/
@[simp, grind =]
theorem fourierRatioUnitMean_zero (V : ℝ → ℝ) (hV : IsRegularPosPotential V) :
    fourierRatioUnitMean V hV 0 = 1 := by
  ext v₀
  exact div_self (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'

/-- Multi-index nonlinear heat Koopman observable `ψ_ν ∈ C(UnitMeanPosH1, ℝ)`
(`main.tex` §4.2.7 Eq. `\label{vpKN3}`). -/
def psiObservableUnitMean (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    C(UnitMeanPosH1, ℝ) :=
  ⟨fun v₀ ↦ psiObservable V ν v₀.1, continuous_psiObservable_unitMeanPosH1 hV ν⟩

/-- Unfolding identity for `psiObservableUnitMean`. -/
theorem psiObservableUnitMean_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    psiObservableUnitMean V hV ν =
      ⟨fun v₀ ↦ psiObservable V ν v₀.1, continuous_psiObservable_unitMeanPosH1 hV ν⟩ := by
  rw [psiObservableUnitMean]

/-- Pointwise evaluation of `psiObservableUnitMean`. -/
@[simp, grind =]
theorem psiObservableUnitMean_apply (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (ν : KoopmanIndex)
    (v₀ : UnitMeanPosH1) :
    psiObservableUnitMean V hV ν v₀ = psiObservable V ν v₀.1 := by
  rw [psiObservableUnitMean_def]; rfl

/-- Product factorization of `psiObservableUnitMean` into single-mode Fourier ratio observables. -/
theorem psiObservableUnitMean_eq_prod (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) :
    psiObservableUnitMean V hV ν =
      fourierRatioUnitMean V hV ν.q₀ *
        ∏ i : Fin ν.m, fourierRatioUnitMean V hV (ν.tail i : ℕ) := by
  ext v₀
  rw [psiObservableUnitMean_apply, psiObservable_apply, ContinuousMap.mul_apply,
    ContinuousMap.prod_apply, fourierRatioUnitMean_apply]
  rfl

/-- Eigen-observable relation `𝒦^t_𝒩(c_q / c_0) = e^{-(μ_q - μ_0) t} (c_q / c_0)` for `t ≥ 0`
(`main.tex` §4.2.7 Eq. `\label{vpKN1}`). -/
theorem nonlinearHeatKoopman_fourierRatioUnitMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (q : ℕ) :
    nonlinearHeatKoopman V hV t (fourierRatioUnitMean V hV q) =
      Real.exp (-(eigenval V q - eigenval V 0) * t) • fourierRatioUnitMean V hV q := by
  ext v₀
  have hg : linearHeatMean V hV v₀.1 t ≠ 0 :=
    (linearHeatMean_pos_of_mem_posH1Set hV ht v₀.2.1).ne'
  have hc₀ : fourierCoeff V 0 v₀.1 ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'
  simp only [nonlinearHeatKoopman_apply, fourierRatioUnitMean_apply,
    val_nonlinearHeatFlowUnitMean_of_nonneg hV ht,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV v₀.2 ht, map_smul, smul_eq_mul,
    fourierCoeff_linearHeatFlow hV ht v₀.1, ContinuousMap.smul_apply]
  have hinv : (linearHeatMean V hV v₀.1 t)⁻¹ ≠ 0 := inv_ne_zero hg
  rw [mul_div_mul_left _ _ hinv,
    show -(eigenval V q - eigenval V 0) * t = -eigenval V q * t - (-eigenval V 0 * t) by ring,
    Real.exp_sub]
  field_simp [hc₀]

private lemma koopmanEigenval_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    koopmanEigenval V ν = (eigenval V ν.q₀ - eigenval V 0) +
      ∑ i : Fin ν.m, (eigenval V (ν.tail i : ℕ) - eigenval V 0) := by
  classical
  let S : Finset ℕ := insert ν.q₀ (Finset.univ.image fun i : Fin ν.m ↦ (ν.tail i : ℕ))
  let v : H1UnitInterval := ∑ q ∈ S, eigenfuncH1 V q
  have hfc : ∀ k ∈ S, fourierCoeff V k v = 1 := fun k hk ↦ by
    simp_rw [v, map_sum, fun q ↦ fourierCoeff_eigenfuncH1 hV k q]
    rw [Finset.sum_ite_eq, ite_eq_left hk]
  have hprod : linearHeatProductObs V ν v = 1 := by
    rw [linearHeatProductObs_apply, hfc ν.q₀ (Finset.mem_insert_self _ _), one_mul]
    exact Finset.prod_eq_one fun i _ ↦ hfc _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hev := congrFun (congrArg DFunLike.coe
    (linearHeatKoopmanH1_linearHeatProductObs hV zero_le_one ν)) v
  rw [linearHeatKoopmanH1_apply, ContinuousMap.smul_apply, smul_eq_mul, hprod, mul_one,
    linearHeatProductObs_apply, fourierCoeff_linearHeatFlow hV zero_le_one v,
    hfc ν.q₀ (Finset.mem_insert_self _ _), mul_one] at hev
  rw [Finset.prod_congr rfl (fun i _ ↦ by
      rw [fourierCoeff_linearHeatFlow hV zero_le_one v,
        hfc _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        mul_one]),
    ← Real.exp_sum, ← Real.exp_add] at hev
  have hinj := Real.exp_injective hev
  simp only [mul_one, Finset.sum_neg_distrib] at hinj
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [linearHeatEigenSum_eq_koopmanEigenval_add V ν]

/-- Eigen-observable relation `𝒦^t_𝒩(ψ_ν) = e^{-λ_ν t} ψ_ν` for `t ≥ 0`
(`main.tex` §4.2.7 Eq. `\label{vpKN2}`–`\label{vpKN3}`). -/
theorem nonlinearHeatKoopman_psiObservableUnitMean {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {t : ℝ} (ht : 0 ≤ t) (ν : KoopmanIndex) :
    nonlinearHeatKoopman V hV t (psiObservableUnitMean V hV ν) =
      Real.exp (-koopmanEigenval V ν * t) • psiObservableUnitMean V hV ν := by
  ext v₀
  have hinv : (linearHeatMean V hV v₀.1 t)⁻¹ ≠ 0 :=
    inv_ne_zero (linearHeatMean_pos_of_mem_posH1Set hV ht v₀.2.1).ne'
  have hc₀ : fourierCoeff V 0 v₀.1 ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'
  simp only [nonlinearHeatKoopman_apply, psiObservableUnitMean_apply,
    val_nonlinearHeatFlowUnitMean_of_nonneg hV ht,
    nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV v₀.2 ht, psiObservable_smul V ν hinv,
    psiObservable_apply, fourierCoeff_linearHeatFlow hV ht v₀.1, ContinuousMap.smul_apply,
    smul_eq_mul]
  have hterm : ∀ q : ℕ,
      (Real.exp (-eigenval V q * t) * fourierCoeff V q v₀.1) /
          (Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀.1) =
        Real.exp (-(eigenval V q - eigenval V 0) * t) *
          (fourierCoeff V q v₀.1 / fourierCoeff V 0 v₀.1) := fun q ↦ by
    rw [show -(eigenval V q - eigenval V 0) * t = -eigenval V q * t - (-eigenval V 0 * t) by ring,
      Real.exp_sub]
    field_simp [hc₀]
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, koopmanEigenval_eq hV]
  rw [neg_add, add_mul, Real.exp_add, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

end NonlinearHeatKoopmanFlow

/-! ### 2. Kernel Series Representation and Koopman Decompositions -/

section KoopmanDecompositions

/-- Exact relation `1 + k̃(t) = g(t) / (e^{-μ₀ t} c₀(v₀) ∫₀¹ e₀)` for `v₀ : UnitMeanPosH1`
and `t ≥ 0` (`main.tex` §4.2.8). -/
theorem one_add_nonlinearHeatKernel_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) :
    1 + nonlinearHeatKernel V v₀.1 t =
      linearHeatMean V hV v₀.1 t /
        (Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀.1 *
          spatialMean (eigenfuncH1 V 0)) := by
  have hc₀ : fourierCoeff V 0 v₀.1 ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'
  have hs₀ : spatialMean (eigenfuncH1 V 0) ≠ 0 :=
    (spatialMean_eigenfuncH1_zero_pos hV).ne'
  let d : ℝ :=
    Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 v₀.1 * spatialMean (eigenfuncH1 V 0)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hc₀) hs₀
  have hsum_eq : HasSum (fun n ↦ Real.exp (-eigenval V n * t) *
      fourierCoeff V n v₀.1 * spatialMean (eigenfuncH1 V n))
      ((linearHeatMean V hV v₀.1 t - d) +
        ∑ i ∈ Finset.range 1, Real.exp (-eigenval V i * t) *
          fourierCoeff V i v₀.1 * spatialMean (eigenfuncH1 V i)) := by
    simpa only [Finset.sum_range_one, d, sub_add_cancel] using hasSum_linearHeatMean hV v₀.1 ht
  have htail := ((hasSum_nat_add_iff (f := fun n ↦ Real.exp (-eigenval V n * t) *
    fourierCoeff V n v₀.1 * spatialMean (eigenfuncH1 V n)) 1).mpr hsum_eq).mul_left d⁻¹
  have hker : HasSum (fun n : ℕ ↦ Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
      (fourierCoeff V (n + 1) v₀.1 / fourierCoeff V 0 v₀.1) * eigenMeanRatio V (n + 1))
      (d⁻¹ * (linearHeatMean V hV v₀.1 t - d)) := by
    refine htail.congr_fun fun n ↦ ?_
    dsimp only [d]
    rw [eigenMeanRatio_apply,
      show -(eigenval V (n + 1) - eigenval V 0) * t =
        -eigenval V (n + 1) * t - (-eigenval V 0 * t) by ring, Real.exp_sub]
    field_simp [hc₀, hs₀]
  rw [nonlinearHeatKernel_apply, hker.tsum_eq]
  change 1 + d⁻¹ * (linearHeatMean V hV v₀.1 t - d) = linearHeatMean V hV v₀.1 t / d
  field_simp [hd]
  ring

/-- Strict positivity `0 < 1 + nonlinearHeatKernel V v₀.1 t` for all `v₀ : UnitMeanPosH1`
and `t ≥ 0`. -/
theorem one_add_nonlinearHeatKernel_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + nonlinearHeatKernel V v₀.1 t := by
  rw [one_add_nonlinearHeatKernel_eq hV v₀ ht]
  exact div_pos (linearHeatMean_pos_of_mem_posH1Set hV ht v₀.2.1)
    (mul_pos (mul_pos (Real.exp_pos _) (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1))
      (spatialMean_eigenfuncH1_zero_pos hV))

/-- Kernel-normalized eigenfunction series expansion (`main.tex` §4.2.8 Eq. `(23)`
`\label{petitdevN}`): for `v₀ : UnitMeanPosH1`, `t ≥ 0`, and `x : ℝ`,
`ṽ(t, x) = (∫₀¹ e₀)⁻¹ ∑_{n=0}^∞ (e^{-(μ_n - μ_0) t} / (1 + k̃(t))) (c_n(v₀) / c_0(v₀)) e_n(x)`. -/
theorem hasSum_nonlinearHeatEval_kernel {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (spatialMean (eigenfuncH1 V 0))⁻¹ *
        ((Real.exp (-(eigenval V n - eigenval V 0) * t) /
          (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V n v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V n x))
      (nonlinearHeatEval V hV v₀.1 t x) := by
  have hg : linearHeatMean V hV v₀.1 t ≠ 0 :=
    (linearHeatMean_pos_of_mem_posH1Set hV ht v₀.2.1).ne'
  have hc₀ : fourierCoeff V 0 v₀.1 ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'
  have hs₀ : spatialMean (eigenfuncH1 V 0) ≠ 0 :=
    (spatialMean_eigenfuncH1_zero_pos hV).ne'
  have h1k := one_add_nonlinearHeatKernel_eq hV v₀ ht
  have heval : (linearHeatMean V hV v₀.1 t)⁻¹ * linearHeatEval V hV v₀.1 t x =
      nonlinearHeatEval V hV v₀.1 t x := by
    rw [nonlinearHeatEval_def, nonlinearHeatFlow_eq_inv_linearHeatMean_smul hV v₀.2 ht, map_smul,
      ContinuousMap.smul_apply, smul_eq_mul, evalH1_linearHeatFlow_projIcc_eq hV v₀.1 ht x]
  rw [← heval]
  refine ((hasSum_linearHeatEval hV v₀.1 ht x).mul_left (linearHeatMean V hV v₀.1 t)⁻¹).congr_fun
    fun n ↦ ?_
  rw [h1k, show -(eigenval V n - eigenval V 0) * t =
      -eigenval V n * t - (-eigenval V 0 * t) by ring, Real.exp_sub]
  field_simp [hg, hc₀, hs₀]

/-- `tsum` form of the kernel-normalized eigenfunction expansion (`main.tex` Eq. `(23)`
`\label{petitdevN}`). -/
theorem nonlinearHeatEval_eq_tsum_kernel {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    nonlinearHeatEval V hV v₀.1 t x =
      (spatialMean (eigenfuncH1 V 0))⁻¹ * ∑' n : ℕ,
        (Real.exp (-(eigenval V n - eigenval V 0) * t) /
          (1 + nonlinearHeatKernel V v₀.1 t)) *
        (fourierCoeff V n v₀.1 / fourierCoeff V 0 v₀.1) * eigenfunc V n x := by
  rw [← (hasSum_nonlinearHeatEval_kernel hV v₀ ht x).tsum_eq, ← tsum_mul_left]

/-- Ordered Nonlinear Heat Koopman decomposition (`main.tex` §4.2.8 Eq. `(26)` `\label{KDN}`):
for `v₀ : UnitMeanPosH1` and `t ≥ 0` with `(t : WithBot ℝ) > tauN V v₀`,
`ṽ(t, x) = ∑_{q₀=0}^∞ ∑_{m=0}^∞ ∑_{(q₁,...,q_m)} e^{-λ_ν t} ψ_ν(v₀) b_ν(x)`. -/
theorem hasSum_ordered_nonlinearHeatKoopman_eval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 ≤ t) (htau : tauN V v₀ < (t : WithBot ℝ)) (x : ℝ) :
    HasSum (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
        Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) *
          psiObservable V ⟨q₀, m, tail⟩ v₀.1 * nonlinearHeatMode V ⟨q₀, m, tail⟩ x)
      (nonlinearHeatEval V hV v₀.1 t x) := by
  rw [nonlinearHeatEval_eq_tsum_kernel hV v₀ ht x]
  exact hasSum_ordered_koopmanSeries hV v₀ ht htau x

/-- Global-in-time ordered Nonlinear Heat Koopman decomposition on the neighborhood `nhdOmegaN V`
(`main.tex` §4.2.8 Eq. `\label{vicinN}`): for `v₀ ∈ nhdOmegaN V` and all `t ≥ 0`, the ordered
Koopman series converges to `nonlinearHeatEval V hV v₀.1 t x`. -/
theorem hasSum_ordered_nonlinearHeatKoopman_eval_of_mem_nhdOmegaN
    {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {v₀ : UnitMeanPosH1}
    (hv₀ : v₀ ∈ nhdOmegaN V) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasSum (fun q₀ : ℕ ↦ ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
        Real.exp (-koopmanEigenval V ⟨q₀, m, tail⟩ * t) *
          psiObservable V ⟨q₀, m, tail⟩ v₀.1 * nonlinearHeatMode V ⟨q₀, m, tail⟩ x)
      (nonlinearHeatEval V hV v₀.1 t x) :=
  hasSum_ordered_nonlinearHeatKoopman_eval hV v₀ ht
    ((tauN_lt_zero_of_mem_nhdOmegaN hV hv₀).trans_le (WithBot.coe_le_coe.mpr ht)) x

/-- The `(q₀, m) = (0, 0)` Koopman term equals the stationary sink `steadyStateN V`
(`main.tex` §4.2.8 line 491). -/
theorem nonlinearHeatKoopman_zeroIndex_term {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : UnitMeanPosH1) (t x : ℝ) :
    Real.exp (-koopmanEigenval V zeroKoopmanIndex * t) *
        psiObservable V zeroKoopmanIndex v₀.1 * nonlinearHeatMode V zeroKoopmanIndex x =
      evalH1 (steadyStateN V) (Set.projIcc 0 1 zero_le_one x) := by
  have hc₀ : fourierCoeff V 0 v₀.1 ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV v₀.2.1).ne'
  have hlam : koopmanEigenval V zeroKoopmanIndex = 0 := by
    rw [koopmanEigenval_eq hV, zeroKoopmanIndex_def]; simp
  have hpsi : psiObservable V zeroKoopmanIndex v₀.1 = 1 := by
    simp only [psiObservable_apply, zeroKoopmanIndex_def, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
    exact div_self hc₀
  rw [hlam, neg_zero, zero_mul, Real.exp_zero, hpsi, one_mul, one_mul,
    nonlinearHeatMode_m_zero V zeroKoopmanIndex_m x, zeroKoopmanIndex_q₀, steadyStateN_def,
    map_smul, ContinuousMap.smul_apply, smul_eq_mul, eigenfunc_apply, div_eq_inv_mul]

/-- Unconditional (`sup`-norm absolute) Nonlinear Heat Koopman decomposition (`main.tex` §4.2.9
Eq. `(29)` `\label{KN}`): for `v₀ : UnitMeanPosH1` and `t > max(τ̃_𝒩(v₀), τ_𝒩(v₀))`,
`HasSum (fun ν : KoopmanIndex ↦ e^{-λ_ν t} ψ_ν(v₀) b_ν(x)) (nonlinearHeatEval V hV v₀.1 t x)`. -/
theorem hasSum_nonlinearHeatKoopman_eval_of_tauTildeN_lt
    {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (v₀ : UnitMeanPosH1) {t : ℝ} (ht : 0 < t)
    (htau : tauN V v₀ < (t : WithBot ℝ)) (htauTilde : tauTildeN V v₀ < t) (x : ℝ) :
    HasSum (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * psiObservable V ν v₀.1 *
          nonlinearHeatMode V ν x)
      (nonlinearHeatEval V hV v₀.1 t x) := by
  rw [nonlinearHeatEval_eq_tsum_kernel hV v₀ ht.le x]
  exact hasSum_koopmanSeries_of_tauTildeN_lt hV v₀ htau htauTilde x

/-- Unconditional Nonlinear Heat Koopman decomposition for all `t > 0` on `nhdOmegaTildeN V`
(`main.tex` §4.2.9 Eq. `\label{Omegatilde}`). -/
theorem hasSum_nonlinearHeatKoopman_eval_of_mem_nhdOmegaTildeN
    {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {v₀ : UnitMeanPosH1}
    (hv₀ : v₀ ∈ nhdOmegaTildeN V) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * psiObservable V ν v₀.1 *
          nonlinearHeatMode V ν x)
      (nonlinearHeatEval V hV v₀.1 t x) := by
  rw [nonlinearHeatEval_eq_tsum_kernel hV v₀ ht.le x]
  exact hasSum_koopmanSeries_of_mem_nhdOmegaTildeN hV hv₀ ht x

end KoopmanDecompositions

end Papers.arxiv_2110_11119
