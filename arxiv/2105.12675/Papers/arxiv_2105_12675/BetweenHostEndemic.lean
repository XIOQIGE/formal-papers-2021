module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endemic Equilibrium of the Size-Structured Between-Host Cholera Model

This module formalizes the steady-state analysis of the size-structured between-host cholera model
from Section 3.3 of Beryl Musundi's immuno-epidemiological cholera paper:

1. **Steady-state predicate**: `Cholera.IsBetweenHostEquilibrium` formalizes the equilibrium
   ODE-integral-boundary system `\label{3.6}`. Every steady state yields a stationary classical
   solution (`Cholera.IsBetweenHostEquilibrium.isBetweenHostClassicalSol`), and under admissibility
   its infected profile obeys `I(ω) = g(0) I(0) π(ω)` (`eq_inflow_mul_survivalKernel`), yielding a
   stationary mild solution (`Cholera.IsBetweenHostEquilibrium.isBetweenHostMildSol`). The
   disease-free equilibrium `(dfeS q, 0, 0, 0)` always satisfies `Cholera.IsBetweenHostEquilibrium`
   whenever `q.μ₁ ≠ 0` (`Cholera.dfe_isBetweenHostEquilibrium`).
2. **Explicit endemic equilibrium construction**: `Cholera.endemicForceDenom`,
   `Cholera.endemicReturnFactor`, `Cholera.endemicInflow`, `Cholera.endemicS`, `Cholera.endemicI`,
   `Cholera.endemicV`, and `Cholera.endemicB` define the closed-form steady state `\label{3.8}`.
   Under admissibility, `0 < endemicReturnFactor q ≤ 1` (equaling `1` under `q.IsNoWaning`), and
   `reproductionNumber q = (q.r / q.μ₁) * endemicForceDenom q`.
3. **Threshold existence, positivity, uniqueness, and nonexistence (Proposition 5)**:
   When `q.IsAdmissible` and `1 < reproductionNumber q`, the endemic state satisfies
   `0 < endemicS q < dfeS q`, `0 < endemicInflow q`, `0 < endemicI q ω` on `[0, q.ω₀]`,
   `0 < endemicV q`, `0 ≤ endemicB q` (and `0 < endemicB q` whenever `q.ξ * q.P` is positive
   somewhere on `[0, q.ω₀]`), and solves `Cholera.IsBetweenHostEquilibrium` (hence both
   `Cholera.IsBetweenHostClassicalSol` and `Cholera.IsBetweenHostMildSol`). Conversely, any
   equilibrium with `0 < I 0` (or `0 < S * betweenHostForce q I B`) forces
   `1 < reproductionNumber q` and equals `(endemicS, endemicI, endemicV, endemicB)` on `[0, q.ω₀]`
   (`Cholera.endemic_unique`). When `reproductionNumber q ≤ 1`, no equilibrium with `0 < I 0`
   exists (`Cholera.no_positive_equilibrium_of_reproductionNumber_le_one`), and every equilibrium
   with `0 ≤ I 0` (in particular every nonnegative equilibrium) equals the disease-free equilibrium
   on `[0, q.ω₀]`.
4. **Concrete benchmarks**: `Cholera.choleraSupercritParams_endemic_benchmark` instantiates the
   unique strictly positive endemic equilibrium on `Cholera.choleraSupercritParams`, while
   `Cholera.choleraSubcritParams_no_positive_equilibrium_benchmark` verifies collapse to the
   disease-free equilibrium on `Cholera.choleraSubcritParams`.

## Main declarations

- `Cholera.IsBetweenHostEquilibrium`, `Cholera.isBetweenHostEquilibrium_def`,
  `Cholera.isBetweenHostEquilibrium_iff`,
  `Cholera.IsBetweenHostEquilibrium.eq_inflow_mul_survivalKernel`,
  `Cholera.IsBetweenHostEquilibrium.isBetweenHostClassicalSol`,
  `Cholera.IsBetweenHostEquilibrium.isBetweenHostMildSol`,
  `Cholera.dfe_isBetweenHostEquilibrium`, `Cholera.dfe_isBetweenHostEquilibrium_of_isAdmissible`
- `Cholera.endemicForceDenom`, `Cholera.endemicReturnFactor`, `Cholera.endemicInflow`,
  `Cholera.endemicS`, `Cholera.endemicI`, `Cholera.endemicV`, `Cholera.endemicB`,
  `Cholera.reproductionNumber_eq_mul_endemicForceDenom`,
  `Cholera.endemicS_eq_inv_endemicForceDenom`,
  `Cholera.endemicReturnFactor_pos`, `Cholera.endemicReturnFactor_le_one`,
  `Cholera.endemicReturnFactor_eq_one_of_isNoWaning`
- `Cholera.endemicS_pos`, `Cholera.endemicS_lt_dfeS`, `Cholera.endemicInflow_pos`,
  `Cholera.endemicI_pos`, `Cholera.endemicV_pos`, `Cholera.endemicB_nonneg`,
  `Cholera.endemicB_pos`, `Cholera.endemic_isBetweenHostEquilibrium`,
  `Cholera.endemic_isBetweenHostClassicalSol`, `Cholera.endemic_isBetweenHostMildSol`,
  `Cholera.endemic_unique`, `Cholera.endemic_unique_of_force_pos`,
  `Cholera.eq_dfe_of_isBetweenHostEquilibrium_of_I_zero`,
  `Cholera.eq_dfe_of_reproductionNumber_le_one`,
  `Cholera.no_positive_equilibrium_of_reproductionNumber_le_one`
- `Cholera.choleraSupercritParams_endemic_benchmark`,
  `Cholera.choleraSubcritParams_no_positive_equilibrium_benchmark`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.3.
- Steady-state system `\label{3.6}` and rewritten susceptible balance `\label{3.7}`:
  `Cholera.IsBetweenHostEquilibrium`, `Cholera.IsBetweenHostEquilibrium.isBetweenHostClassicalSol`,
  `Cholera.IsBetweenHostEquilibrium.isBetweenHostMildSol`.
- Explicit endemic steady state `\label{3.8}` and Proposition 5:
  `Cholera.endemicForceDenom`, `Cholera.endemicReturnFactor`, `Cholera.endemicInflow`,
  `Cholera.endemicS`, `Cholera.endemicI`, `Cholera.endemicV`, `Cholera.endemicB`,
  `Cholera.endemic_isBetweenHostEquilibrium`, `Cholera.endemic_unique`,
  `Cholera.no_positive_equilibrium_of_reproductionNumber_le_one`.

## Formalization Notes

- Proposition 5 in `arXiv:2105.12675v1` states that a unique positive endemic equilibrium
  `(S*, I*(ω), V*, B*)` exists if `R₀ > 1` (and concludes "only if `R₀ > 1`" at the end of the
  proof). When `ξ * P ≡ 0` on `[0, ω₀]` while `βh > 0` and `R₀ > 1`, one has `S*, I*, V* > 0`
  but `B* = 0`; strict positivity `0 < endemicB q` holds whenever
  `∃ ω ∈ [0, q.ω₀], 0 < q.ξ ω * q.P ω` (`Cholera.endemicB_pos`).
- On line 470 of `template.tex`, the proof of Proposition 5 writes the upper integration limit in
  `ρ g(ω₀) π(ω₀) / (ρ + μ₃)` as `ω` instead of `ω₀`, and writes `< 1` without explicitly noting the
  positivity assumption `μ₃ > 0` (recorded in `Cholera.BetweenHostParams.IsAdmissible`).
- Without sign restrictions (`0 ≤ I 0`), the algebraic formulas `(endemicS, endemicI, endemicV,
  endemicB)` also formally satisfy `\label{3.6}` when `0 < R₀ < 1` with `I*, V* < 0`; uniqueness
  and threshold nonexistence (`Cholera.endemic_unique`,
  `Cholera.no_positive_equilibrium_of_reproductionNumber_le_one`) hold under `0 < I 0` or
  nonnegativity `0 ≤ I 0`.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

/-! ## 1. Between-Host Steady-State Predicate -/

/-- Steady-state predicate for the size-structured between-host cholera system on `[0, q.ω₀]`:
`I` is continuous on `[0, q.ω₀]`, `(S, I, V, B)` satisfies the stationary susceptible, recovered,
and bacterial balance equations, the boundary inflow law `q.g 0 * I 0 = S * betweenHostForce q I B`,
and the spatial flux ODE `(q.g * I)' = -q.μ₂ * I` within `[0, q.ω₀]`. -/
def IsBetweenHostEquilibrium (q : BetweenHostParams) (S : ℝ) (I : ℝ → ℝ) (V B : ℝ) : Prop :=
  ContinuousOn I (Icc 0 q.ω₀) ∧
    q.r - q.μ₁ * S - S * betweenHostForce q I B + q.ρ * V = 0 ∧
    q.g 0 * I 0 = S * betweenHostForce q I B ∧
    (∀ ω ∈ Icc 0 q.ω₀,
      HasDerivWithinAt (fun y ↦ q.g y * I y) (-q.μ₂ ω * I ω) (Icc 0 q.ω₀) ω) ∧
    q.g q.ω₀ * I q.ω₀ - (q.ρ + q.μ₃) * V = 0 ∧
    (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I ω) - q.σ * B = 0

/-- Defining equality for `Cholera.IsBetweenHostEquilibrium`. -/
theorem isBetweenHostEquilibrium_def (q : BetweenHostParams) (S : ℝ) (I : ℝ → ℝ) (V B : ℝ) :
    IsBetweenHostEquilibrium q S I V B =
      (ContinuousOn I (Icc 0 q.ω₀) ∧
        q.r - q.μ₁ * S - S * betweenHostForce q I B + q.ρ * V = 0 ∧
        q.g 0 * I 0 = S * betweenHostForce q I B ∧
        (∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun y ↦ q.g y * I y) (-q.μ₂ ω * I ω) (Icc 0 q.ω₀) ω) ∧
        q.g q.ω₀ * I q.ω₀ - (q.ρ + q.μ₃) * V = 0 ∧
        (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I ω) - q.σ * B = 0) := rfl

@[simp, grind =]
theorem isBetweenHostEquilibrium_iff {q : BetweenHostParams} {S : ℝ} {I : ℝ → ℝ} {V B : ℝ} :
    IsBetweenHostEquilibrium q S I V B ↔
      ContinuousOn I (Icc 0 q.ω₀) ∧
        q.r - q.μ₁ * S - S * betweenHostForce q I B + q.ρ * V = 0 ∧
        q.g 0 * I 0 = S * betweenHostForce q I B ∧
        (∀ ω ∈ Icc 0 q.ω₀,
          HasDerivWithinAt (fun y ↦ q.g y * I y) (-q.μ₂ ω * I ω) (Icc 0 q.ω₀) ω) ∧
        q.g q.ω₀ * I q.ω₀ - (q.ρ + q.μ₃) * V = 0 ∧
        (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I ω) - q.σ * B = 0 := Iff.rfl

private lemma continuousOn_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible) :
    ContinuousOn (fun τ ↦ q.μ₂ τ / q.g τ) (Icc 0 q.ω₀) :=
  hq.μ₂_cont.div hq.g_cont fun _ hτ ↦ (hq.g_pos hτ).ne'

private lemma intervalIntegrable_div_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible)
    {a b : ℝ} (ha : a ∈ Icc 0 q.ω₀) (hb : b ∈ Icc 0 q.ω₀) :
    IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume a b :=
  ((continuousOn_div_μ₂_g hq).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma hasDerivWithinAt_exp_int_μ₂_g {q : BetweenHostParams} (hq : q.IsAdmissible)
    {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    HasDerivWithinAt (fun y ↦ Real.exp (∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ))
      ((q.μ₂ ω / q.g ω) * Real.exp (∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)) (Icc 0 q.ω₀) ω := by
  have hint : IntervalIntegrable (fun τ ↦ q.μ₂ τ / q.g τ) volume 0 ω :=
    intervalIntegrable_div_μ₂_g hq ⟨le_rfl, hq.ω₀_pos.le⟩ hω
  have : Fact (ω ∈ Icc 0 q.ω₀) := ⟨hω⟩
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ q.μ₂ τ / q.g τ) (𝓝[Icc 0 q.ω₀] ω) :=
    (continuousOn_div_μ₂_g hq).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ω
  have hprim : HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ)
      (q.μ₂ ω / q.g ω) (Icc 0 q.ω₀) ω :=
    integral_hasDerivWithinAt_right hint hmeas ((continuousOn_div_μ₂_g hq) ω hω)
  exact hprim.exp.congr_deriv (by ring)

/-- Integrating-factor solution of the steady-state flux ODE: under `q.IsAdmissible`, any
equilibrium infected density `I` satisfies `I ω = (q.g 0 * I 0) * survivalKernel q ω` on
`[0, q.ω₀]`. -/
theorem IsBetweenHostEquilibrium.eq_inflow_mul_survivalKernel {q : BetweenHostParams}
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ} (heq : IsBetweenHostEquilibrium q S I V B)
    (hq : q.IsAdmissible) {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) :
    I ω = (q.g 0 * I 0) * survivalKernel q ω := by
  let E : ℝ → ℝ := fun y ↦ Real.exp (∫ τ in (0 : ℝ)..y, q.μ₂ τ / q.g τ)
  let F : ℝ → ℝ := fun y ↦ (q.g y * I y) * E y
  have hF_deriv : ∀ y ∈ Icc 0 q.ω₀, HasDerivWithinAt F 0 (Icc 0 q.ω₀) y := fun y hy ↦ by
    have h1 := heq.2.2.2.1 y hy
    have h2 := hasDerivWithinAt_exp_int_μ₂_g hq hy
    refine (h1.mul h2).congr_deriv ?_
    have hgy : q.g y ≠ 0 := (hq.g_pos hy).ne'
    field_simp [hgy]
    ring
  have hF_cont : ContinuousOn F (Icc 0 q.ω₀) := fun y hy ↦ (hF_deriv y hy).continuousWithinAt
  have hF_right : ∀ y ∈ Ico 0 q.ω₀, HasDerivWithinAt F 0 (Ici y) y := fun y hy ↦
    (hF_deriv y (mem_Icc_of_Ico hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
  have hconst := constant_of_has_deriv_right_zero hF_cont hF_right ω hω
  have hF0 : F 0 = q.g 0 * I 0 := by simp [F, E]
  rw [hF0] at hconst
  have hgω : q.g ω ≠ 0 := (hq.g_pos hω).ne'
  have hE_ne : E ω ≠ 0 := (Real.exp_pos _).ne'
  rw [survivalKernel_def]
  have hdiv : q.g ω * I ω = (q.g 0 * I 0) * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact eq_div_of_mul_eq hE_ne hconst
  calc I ω = (q.g ω * I ω) * (q.g ω)⁻¹ := by field_simp [hgω]
    _ = ((q.g 0 * I 0) * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)) * (q.g ω)⁻¹ := by
        rw [hdiv]
    _ = (q.g 0 * I 0) * ((q.g ω)⁻¹ * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)) := by ring

/-- Any steady state `IsBetweenHostEquilibrium q S I V B` defines a stationary classical solution
of the between-host cholera system. -/
theorem IsBetweenHostEquilibrium.isBetweenHostClassicalSol {q : BetweenHostParams}
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ} (heq : IsBetweenHostEquilibrium q S I V B) :
    IsBetweenHostClassicalSol q S I V B (fun _ ↦ S) (fun _ ↦ I) (fun _ ↦ V) (fun _ ↦ B) := by
  rcases heq with ⟨hIcont, hS_eq, hbd_eq, hI_deriv, hV_eq, hB_eq⟩
  rw [isBetweenHostClassicalSol_iff]
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, ?_,
    rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ hbd_eq, ?_, ?_, ?_, ?_⟩
  · exact hIcont.comp continuousOn_snd fun _ hp ↦ hp.2
  · intro t _
    simpa only [hS_eq] using hasDerivWithinAt_const t (Ici 0) S
  · intro t _
    simpa only [hV_eq] using hasDerivWithinAt_const t (Ici 0) V
  · intro t _
    simpa only [hB_eq] using hasDerivWithinAt_const t (Ici 0) B
  · refine ⟨fun _ _ ↦ 0, fun _ ω ↦ -q.μ₂ ω * I ω, fun t _ ω hω ↦ ?_⟩
    exact ⟨hasDerivWithinAt_const t (Ici 0) (I ω), hI_deriv ω hω, zero_add _⟩

/-- Under `q.IsAdmissible`, any steady state `IsBetweenHostEquilibrium q S I V B` defines a
stationary mild solution of the between-host cholera system. -/
theorem IsBetweenHostEquilibrium.isBetweenHostMildSol {q : BetweenHostParams}
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ} (heq : IsBetweenHostEquilibrium q S I V B)
    (hq : q.IsAdmissible) :
    IsBetweenHostMildSol q S I V B (fun _ ↦ S) (fun _ ↦ I) (fun _ ↦ V) (fun _ ↦ B) := by
  have hI_ker : ∀ ω ∈ Icc 0 q.ω₀, I ω = (q.g 0 * I 0) * survivalKernel q ω :=
    fun _ hω ↦ heq.eq_inflow_mul_survivalKernel hq hω
  rcases heq with ⟨hIcont, hS_eq, hbd_eq, _, hV_eq, hB_eq⟩
  rw [isBetweenHostMildSol_iff]
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const,
    hIcont.comp continuousOn_snd fun _ hp ↦ hp.2,
    rfl, rfl, rfl, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht ω hω
    by_cases hlt : t < charAge q ω
    · rw [charDensity_of_lt hlt]
      have hτ : charAge q ω - t ∈ Icc 0 (maxTransitAge q) :=
        ⟨sub_nonneg.mpr hlt.le, (sub_le_self _ ht).trans (mapsTo_charAge hq hω).2⟩
      set u : ℝ := charAgeInv q (charAge q ω - t)
      have hu : u ∈ Icc 0 q.ω₀ := charAgeInv_mem_Icc hq hτ
      have hIu : I u = (q.g 0 * I 0) * survivalKernel q u := hI_ker u hu
      have hIω : I ω = (q.g 0 * I 0) * survivalKernel q ω := hI_ker ω hω
      have hgu : q.g u ≠ 0 := (hq.g_pos hu).ne'
      have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
      have hadj : (∫ τ in (0 : ℝ)..u, q.μ₂ τ / q.g τ) + (∫ τ in u..ω, q.μ₂ τ / q.g τ) =
          ∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ :=
        integral_add_adjacent_intervals
          (intervalIntegrable_div_μ₂_g hq h0 hu) (intervalIntegrable_div_μ₂_g hq hu hω)
      rw [hIω, hIu, survivalKernel_def, survivalKernel_def]
      symm
      calc ((q.g 0 * I 0) * ((q.g u)⁻¹ * Real.exp (-∫ τ in (0 : ℝ)..u, q.μ₂ τ / q.g τ))) *
            (q.g u / q.g ω) * Real.exp (-∫ τ in u..ω, q.μ₂ τ / q.g τ)
          = (q.g 0 * I 0) * ((q.g u)⁻¹ * q.g u / q.g ω) *
              (Real.exp (-∫ τ in (0 : ℝ)..u, q.μ₂ τ / q.g τ) *
                Real.exp (-∫ τ in u..ω, q.μ₂ τ / q.g τ)) := by ring
        _ = (q.g 0 * I 0) * ((q.g ω)⁻¹ * Real.exp (-∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ)) := by
            rw [inv_mul_cancel₀ hgu, one_div, ← Real.exp_add,
              show -(∫ τ in (0 : ℝ)..u, q.μ₂ τ / q.g τ) + -(∫ τ in u..ω, q.μ₂ τ / q.g τ) =
                -(∫ τ in (0 : ℝ)..ω, q.μ₂ τ / q.g τ) by linarith [hadj]]
            ring
    · rw [charDensity_of_le (le_of_not_gt hlt), ← hbd_eq, hI_ker ω hω]
  · intro t _
    simp only [hS_eq, intervalIntegral.integral_zero, add_zero]
  · intro t _
    simp only [hV_eq, intervalIntegral.integral_zero, add_zero]
  · intro t _
    simp only [hB_eq, intervalIntegral.integral_zero, add_zero]

/-- Whenever `q.μ₁ ≠ 0`, the disease-free state `(dfeS q, fun _ ↦ 0, 0, 0)` is a steady state
of the size-structured between-host cholera system. -/
theorem dfe_isBetweenHostEquilibrium {q : BetweenHostParams} (hμ₁ : q.μ₁ ≠ 0) :
    IsBetweenHostEquilibrium q (dfeS q) (fun _ ↦ 0) 0 0 := by
  rw [isBetweenHostEquilibrium_iff]
  have hF0 : betweenHostForce q (fun _ ↦ 0) 0 = 0 := by
    rw [betweenHostForce_def]
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero]
  refine ⟨continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dfeS_def, hF0, mul_zero, sub_zero, mul_zero, add_zero, mul_div_cancel₀ _ hμ₁, sub_self]
  · rw [hF0, mul_zero, mul_zero]
  · intro ω _
    simpa only [mul_zero, neg_zero, zero_mul] using hasDerivWithinAt_const ω (Icc 0 q.ω₀) (0 : ℝ)
  · ring
  · simp only [mul_zero, intervalIntegral.integral_zero, sub_zero]

/-- Under `q.IsAdmissible`, the disease-free state `(dfeS q, fun _ ↦ 0, 0, 0)` is a steady
state of the size-structured between-host cholera system. -/
theorem dfe_isBetweenHostEquilibrium_of_isAdmissible {q : BetweenHostParams}
    (hq : q.IsAdmissible) :
    IsBetweenHostEquilibrium q (dfeS q) (fun _ ↦ 0) 0 0 :=
  dfe_isBetweenHostEquilibrium hq.μ₁_pos.ne'

/-! ## 2. Explicit Endemic Equilibrium Construction -/

/-- Effective per-unit-inflow force-of-infection denominator
`βh * ∫₀^{ω₀} P(ω) π(ω) dω + (βe / σ) * ∫₀^{ω₀} ξ(ω) P(ω) π(ω) dω`. -/
def endemicForceDenom (q : BetweenHostParams) : ℝ :=
  q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) +
    (q.βe / q.σ) * (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω)

/-- Defining equality for `Cholera.endemicForceDenom`. -/
theorem endemicForceDenom_def (q : BetweenHostParams) :
    endemicForceDenom q =
      q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω) +
        (q.βe / q.σ) * (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω) := rfl

/-- Net fraction of newly infected individuals not returning to the susceptible pool via recovery
and waning immunity: `1 - ρ g(ω₀) π(ω₀) / (ρ + μ₃)`. -/
def endemicReturnFactor (q : BetweenHostParams) : ℝ :=
  1 - q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ / (q.ρ + q.μ₃)

/-- Defining equality for `Cholera.endemicReturnFactor`. -/
theorem endemicReturnFactor_def (q : BetweenHostParams) :
    endemicReturnFactor q = 1 - q.ρ * q.g q.ω₀ * survivalKernel q q.ω₀ / (q.ρ + q.μ₃) := rfl

/-- Endemic boundary inflow `H* = g(0) I*(0) = r (1 - 1 / R₀) / endemicReturnFactor q`. -/
def endemicInflow (q : BetweenHostParams) : ℝ :=
  q.r * (1 - 1 / reproductionNumber q) / endemicReturnFactor q

/-- Defining equality for `Cholera.endemicInflow`. -/
theorem endemicInflow_def (q : BetweenHostParams) :
    endemicInflow q = q.r * (1 - 1 / reproductionNumber q) / endemicReturnFactor q := rfl

/-- Susceptible component `S* = r / (μ₁ R₀)` of the endemic equilibrium. -/
def endemicS (q : BetweenHostParams) : ℝ :=
  q.r / (q.μ₁ * reproductionNumber q)

/-- Defining equality for `Cholera.endemicS`. -/
theorem endemicS_def (q : BetweenHostParams) :
    endemicS q = q.r / (q.μ₁ * reproductionNumber q) := rfl

/-- Infected immune-status density `I*(ω) = endemicInflow q * survivalKernel q ω` of the endemic
equilibrium. -/
def endemicI (q : BetweenHostParams) (ω : ℝ) : ℝ :=
  endemicInflow q * survivalKernel q ω

/-- Defining equality for `Cholera.endemicI`. -/
theorem endemicI_def (q : BetweenHostParams) (ω : ℝ) :
    endemicI q ω = endemicInflow q * survivalKernel q ω := rfl

/-- Immune/recovered component `V* = g(ω₀) endemicInflow q * π(ω₀) / (ρ + μ₃)` of the endemic
equilibrium. -/
def endemicV (q : BetweenHostParams) : ℝ :=
  q.g q.ω₀ * endemicInflow q * survivalKernel q q.ω₀ / (q.ρ + q.μ₃)

/-- Defining equality for `Cholera.endemicV`. -/
theorem endemicV_def (q : BetweenHostParams) :
    endemicV q = q.g q.ω₀ * endemicInflow q * survivalKernel q q.ω₀ / (q.ρ + q.μ₃) := rfl

/-- Environmental bacterial concentration
`B* = endemicInflow q * ∫₀^{ω₀} (ξ(ω) / σ) P(ω) π(ω) dω` of the endemic equilibrium. -/
def endemicB (q : BetweenHostParams) : ℝ :=
  endemicInflow q * (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω)

/-- Defining equality for `Cholera.endemicB`. -/
theorem endemicB_def (q : BetweenHostParams) :
    endemicB q =
      endemicInflow q * (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) := rfl

/-- Factorization `reproductionNumber q = (q.r / q.μ₁) * endemicForceDenom q`. -/
theorem reproductionNumber_eq_mul_endemicForceDenom (q : BetweenHostParams) :
    reproductionNumber q = (q.r / q.μ₁) * endemicForceDenom q := by
  rw [reproductionNumber_def, endemicForceDenom_def]
  ring

/-- Whenever `0 < reproductionNumber q`, the endemic susceptible level satisfies
`endemicS q = (endemicForceDenom q)⁻¹`. -/
theorem endemicS_eq_inv_endemicForceDenom {q : BetweenHostParams}
    (hR : 0 < reproductionNumber q) :
    endemicS q = (endemicForceDenom q)⁻¹ := by
  have hR_ne : reproductionNumber q ≠ 0 := hR.ne'
  have hfac : reproductionNumber q = (q.r / q.μ₁) * endemicForceDenom q :=
    reproductionNumber_eq_mul_endemicForceDenom q
  have hdiv_ne : q.r / q.μ₁ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hfac; exact hR_ne hfac
  have hr_ne : q.r ≠ 0 := fun h ↦ by rw [h, zero_div] at hdiv_ne; exact hdiv_ne rfl
  have hμ₁_ne : q.μ₁ ≠ 0 := fun h ↦ by rw [h, div_zero] at hdiv_ne; exact hdiv_ne rfl
  have hD_ne : endemicForceDenom q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hfac; exact hR_ne hfac
  rw [endemicS_def, hfac]
  field_simp [hr_ne, hμ₁_ne, hD_ne]

/-- Under `q.IsAdmissible`, `0 ≤ endemicForceDenom q`. -/
theorem endemicForceDenom_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible) :
    0 ≤ endemicForceDenom q := by
  rw [endemicForceDenom_def]
  have hI₁ : 0 ≤ ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω :=
    intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
      mul_nonneg (hq.P_nonneg hω) (survivalKernel_pos hq hω).le
  have hI₂ : 0 ≤ ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω :=
    intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
      mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω)) (survivalKernel_pos hq hω).le
  exact add_nonneg (mul_nonneg hq.βh_nonneg hI₁)
    (mul_nonneg (div_nonneg hq.βe_nonneg hq.σ_pos.le) hI₂)

/-- Under `q.IsAdmissible` and `0 < reproductionNumber q`, `0 < endemicForceDenom q`. -/
theorem endemicForceDenom_pos {q : BetweenHostParams} (hq : q.IsAdmissible)
    (hR : 0 < reproductionNumber q) : 0 < endemicForceDenom q := by
  have hR_eq := reproductionNumber_eq_mul_endemicForceDenom q
  have hnn := endemicForceDenom_nonneg hq
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, mul_zero] at hR_eq
    linarith
  · exact hpos

/-- Under `q.IsAdmissible`, `0 ≤ reproductionNumber q`. -/
theorem reproductionNumber_nonneg {q : BetweenHostParams} (hq : q.IsAdmissible) :
    0 ≤ reproductionNumber q := by
  rw [reproductionNumber_eq_mul_endemicForceDenom]
  exact mul_nonneg (div_nonneg hq.r_pos.le hq.μ₁_pos.le) (endemicForceDenom_nonneg hq)

private lemma g_mul_survivalKernel_at_ω₀_pos_and_le_one {q : BetweenHostParams}
    (hq : q.IsAdmissible) :
    0 < q.g q.ω₀ * survivalKernel q q.ω₀ ∧ q.g q.ω₀ * survivalKernel q q.ω₀ ≤ 1 := by
  have hω₀ : q.ω₀ ∈ Icc 0 q.ω₀ := ⟨hq.ω₀_pos.le, le_rfl⟩
  rw [g_mul_survivalKernel_eq hq hω₀]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  exact intervalIntegral.integral_nonneg hq.ω₀_pos.le fun τ hτ ↦
    div_nonneg (hq.μ₂_nonneg hτ) (hq.g_pos hτ).le

/-- Under `q.IsAdmissible`, `0 < endemicReturnFactor q`. -/
theorem endemicReturnFactor_pos {q : BetweenHostParams} (hq : q.IsAdmissible) :
    0 < endemicReturnFactor q := by
  rw [endemicReturnFactor_def, sub_pos]
  obtain ⟨_, hle⟩ := g_mul_survivalKernel_at_ω₀_pos_and_le_one hq
  have hden : 0 < q.ρ + q.μ₃ := add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos
  have hnum : q.ρ * (q.g q.ω₀ * survivalKernel q q.ω₀) < q.ρ + q.μ₃ := by
    calc q.ρ * (q.g q.ω₀ * survivalKernel q q.ω₀) ≤ q.ρ * 1 :=
          mul_le_mul_of_nonneg_left hle hq.ρ_nonneg
      _ = q.ρ := mul_one _
      _ < q.ρ + q.μ₃ := lt_add_of_pos_right q.ρ hq.μ₃_pos
  rw [mul_assoc, div_lt_one hden]
  exact hnum

/-- Under `q.IsAdmissible`, `endemicReturnFactor q ≤ 1`. -/
theorem endemicReturnFactor_le_one {q : BetweenHostParams} (hq : q.IsAdmissible) :
    endemicReturnFactor q ≤ 1 := by
  rw [endemicReturnFactor_def, sub_le_self_iff]
  obtain ⟨hpos, _⟩ := g_mul_survivalKernel_at_ω₀_pos_and_le_one hq
  have hden : 0 < q.ρ + q.μ₃ := add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos
  rw [mul_assoc]
  exact div_nonneg (mul_nonneg hq.ρ_nonneg hpos.le) hden.le

/-- Under permanent immunity (`q.IsNoWaning`, i.e., `q.ρ = 0`), `endemicReturnFactor q = 1`. -/
theorem endemicReturnFactor_eq_one_of_isNoWaning {q : BetweenHostParams} (hnw : q.IsNoWaning) :
    endemicReturnFactor q = 1 := by
  rw [BetweenHostParams.isNoWaning_iff] at hnw
  rw [endemicReturnFactor_def, hnw]
  simp only [zero_mul, zero_div, sub_zero]

/-- Under `q.IsAdmissible`, the endemic boundary flux satisfies
`q.g 0 * endemicI q 0 = endemicInflow q`. -/
theorem g_zero_mul_endemicI_zero {q : BetweenHostParams} (hq : q.IsAdmissible) :
    q.g 0 * endemicI q 0 = endemicInflow q := by
  have hg0 : q.g 0 ≠ 0 := (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩).ne'
  rw [endemicI_def, survivalKernel_zero]
  field_simp [hg0]

/-- The force of infection evaluated at `(endemicI q, endemicB q)` equals
`endemicInflow q * endemicForceDenom q`. -/
theorem betweenHostForce_endemicI_endemicB (q : BetweenHostParams) :
    betweenHostForce q (endemicI q) (endemicB q) = endemicInflow q * endemicForceDenom q := by
  rw [betweenHostForce_def, endemicB_def, endemicForceDenom_def]
  have hload : (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * endemicI q ω) =
      endemicInflow q * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω := by
    have hcongr : (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * endemicI q ω) =
        ∫ ω in (0 : ℝ)..q.ω₀, endemicInflow q * (q.P ω * survivalKernel q ω) :=
      intervalIntegral.integral_congr fun ω _ ↦ by rw [endemicI_def]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hshed : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
      q.σ⁻¹ * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
    have hcongr : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
        ∫ ω in (0 : ℝ)..q.ω₀, q.σ⁻¹ * (q.ξ ω * q.P ω * survivalKernel q ω) :=
      intervalIntegral.integral_congr fun ω _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hload, hshed]
  ring

/-! ## 3. Existence, Positivity, Uniqueness, and Threshold Nonexistence -/

section Supercritical

variable {q : BetweenHostParams} (hq : q.IsAdmissible) (hR : 1 < reproductionNumber q)
include hq hR

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `0 < endemicS q`. -/
theorem endemicS_pos : 0 < endemicS q := by
  rw [endemicS_def]
  exact div_pos hq.r_pos (mul_pos hq.μ₁_pos (lt_trans zero_lt_one hR))

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `endemicS q < dfeS q`. -/
theorem endemicS_lt_dfeS : endemicS q < dfeS q := by
  rw [endemicS_def, dfeS_def, ← div_div]
  exact div_lt_self (div_pos hq.r_pos hq.μ₁_pos) hR

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `0 < endemicInflow q`. -/
theorem endemicInflow_pos : 0 < endemicInflow q := by
  rw [endemicInflow_def]
  have hsub : 0 < 1 - 1 / reproductionNumber q := by
    rw [sub_pos, div_lt_one (lt_trans zero_lt_one hR)]
    exact hR
  exact div_pos (mul_pos hq.r_pos hsub) (endemicReturnFactor_pos hq)

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `0 < endemicI q ω` for every
`ω ∈ [0, q.ω₀]`. -/
theorem endemicI_pos {ω : ℝ} (hω : ω ∈ Icc 0 q.ω₀) : 0 < endemicI q ω := by
  rw [endemicI_def]
  exact mul_pos (endemicInflow_pos hq hR) (survivalKernel_pos hq hω)

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `0 < endemicV q`. -/
theorem endemicV_pos : 0 < endemicV q := by
  rw [endemicV_def]
  have hω₀ : q.ω₀ ∈ Icc 0 q.ω₀ := ⟨hq.ω₀_pos.le, le_rfl⟩
  have hnum : 0 < q.g q.ω₀ * endemicInflow q * survivalKernel q q.ω₀ :=
    mul_pos (mul_pos (hq.g_pos hω₀) (endemicInflow_pos hq hR)) (survivalKernel_pos hq hω₀)
  exact div_pos hnum (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos)

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, `0 ≤ endemicB q`. -/
theorem endemicB_nonneg : 0 ≤ endemicB q := by
  rw [endemicB_def]
  refine mul_nonneg (endemicInflow_pos hq hR).le ?_
  exact intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
    mul_nonneg (mul_nonneg (div_nonneg (hq.ξ_nonneg hω) hq.σ_pos.le) (hq.P_nonneg hω))
      (survivalKernel_pos hq hω).le

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, if `q.ξ ω * q.P ω > 0` at some
`ω ∈ [0, q.ω₀]`, then `0 < endemicB q`. -/
theorem endemicB_pos (hξP : ∃ ω ∈ Icc 0 q.ω₀, 0 < q.ξ ω * q.P ω) : 0 < endemicB q := by
  rw [endemicB_def]
  refine mul_pos (endemicInflow_pos hq hR) ?_
  obtain ⟨ω₁, hω₁, hpos⟩ := hξP
  let f : ℝ → ℝ := fun ω ↦ (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω
  have hf_cont : ContinuousOn f (Icc 0 q.ω₀) :=
    ((hq.ξ_cont.div_const q.σ).mul hq.P_cont).mul (continuousOn_survivalKernel hq)
  have hf_nn : ∀ ω ∈ Ioc 0 q.ω₀, 0 ≤ f ω := fun ω hω ↦
    mul_nonneg (mul_nonneg (div_nonneg (hq.ξ_nonneg (Ioc_subset_Icc_self hω)) hq.σ_pos.le)
      (hq.P_nonneg (Ioc_subset_Icc_self hω))) (survivalKernel_pos hq (Ioc_subset_Icc_self hω)).le
  have hf_pos : 0 < f ω₁ := by
    have hrewrite : f ω₁ = (q.ξ ω₁ * q.P ω₁) * (survivalKernel q ω₁ / q.σ) := by dsimp [f]; ring
    rw [hrewrite]
    exact mul_pos hpos (div_pos (survivalKernel_pos hq hω₁) hq.σ_pos)
  exact intervalIntegral.integral_pos hq.ω₀_pos hf_cont hf_nn ⟨ω₁, hω₁, hf_pos⟩

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, the constructed endemic tuple
`(endemicS q, endemicI q, endemicV q, endemicB q)` satisfies `Cholera.IsBetweenHostEquilibrium`. -/
theorem endemic_isBetweenHostEquilibrium :
    IsBetweenHostEquilibrium q (endemicS q) (endemicI q) (endemicV q) (endemicB q) := by
  have hR_pos : 0 < reproductionNumber q := lt_trans zero_lt_one hR
  have hR_ne : reproductionNumber q ≠ 0 := hR_pos.ne'
  have hD_pos : 0 < endemicForceDenom q := endemicForceDenom_pos hq hR_pos
  have hS_inv : endemicS q = (endemicForceDenom q)⁻¹ := endemicS_eq_inv_endemicForceDenom hR_pos
  have hF_eq : betweenHostForce q (endemicI q) (endemicB q) =
      endemicInflow q * endemicForceDenom q := betweenHostForce_endemicI_endemicB q
  have hSF_eq : endemicS q * betweenHostForce q (endemicI q) (endemicB q) = endemicInflow q := by
    rw [hS_inv, hF_eq]
    field_simp [hD_pos.ne']
  rw [isBetweenHostEquilibrium_iff]
  refine ⟨continuousOn_const.mul (continuousOn_survivalKernel hq), ?_, ?_, ?_, ?_, ?_⟩
  · have hμS : q.μ₁ * endemicS q = q.r / reproductionNumber q := by
      rw [endemicS_def]
      field_simp [hq.μ₁_pos.ne', hR_ne]
    have hρV : q.ρ * endemicV q = endemicInflow q * (1 - endemicReturnFactor q) := by
      rw [endemicV_def, endemicReturnFactor_def]
      have hden : q.ρ + q.μ₃ ≠ 0 := (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos).ne'
      field_simp [hden]
      ring
    have hret_ne : endemicReturnFactor q ≠ 0 := (endemicReturnFactor_pos hq).ne'
    rw [hSF_eq, hμS, hρV]
    have hH_mul : endemicInflow q * endemicReturnFactor q =
        q.r * (1 - 1 / reproductionNumber q) := by
      rw [endemicInflow_def, div_mul_cancel₀ _ hret_ne]
    linarith [hH_mul, show q.r * (1 - 1 / reproductionNumber q) =
      q.r - q.r / reproductionNumber q by ring]
  · rw [hSF_eq, g_zero_mul_endemicI_zero hq]
  · intro ω hω
    have hd := (hasDerivWithinAt_g_mul_survivalKernel hq hω).const_mul (endemicInflow q)
    refine (hd.congr (fun y _ ↦ ?_) ?_).congr_deriv ?_
    · rw [endemicI_def]; ring
    · rw [endemicI_def]; ring
    · rw [endemicI_def]; ring
  · rw [endemicI_def, endemicV_def]
    have hden : q.ρ + q.μ₃ ≠ 0 := (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos).ne'
    field_simp [hden]
    ring
  · rw [endemicB_def]
    have hcongr : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * endemicI q ω) =
        endemicInflow q * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * endemicI q ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, endemicInflow q * (q.ξ ω * q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω _ ↦ by rw [endemicI_def]; ring
      rw [hc, intervalIntegral.integral_const_mul]
    have hcongrB : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
        q.σ⁻¹ * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, q.σ⁻¹ * (q.ξ ω * q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω _ ↦ by ring
      rw [hc, intervalIntegral.integral_const_mul]
    rw [hcongr, hcongrB]
    have hσ_ne : q.σ ≠ 0 := hq.σ_pos.ne'
    field_simp [hσ_ne]
    ring

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, the stationary endemic state defines a
classical solution of the between-host cholera system. -/
theorem endemic_isBetweenHostClassicalSol :
    IsBetweenHostClassicalSol q (endemicS q) (endemicI q) (endemicV q) (endemicB q)
      (fun _ ↦ endemicS q) (fun _ ↦ endemicI q) (fun _ ↦ endemicV q) (fun _ ↦ endemicB q) :=
  (endemic_isBetweenHostEquilibrium hq hR).isBetweenHostClassicalSol

/-- Under `q.IsAdmissible` and `1 < reproductionNumber q`, the stationary endemic state defines a
mild solution of the between-host cholera system. -/
theorem endemic_isBetweenHostMildSol :
    IsBetweenHostMildSol q (endemicS q) (endemicI q) (endemicV q) (endemicB q)
      (fun _ ↦ endemicS q) (fun _ ↦ endemicI q) (fun _ ↦ endemicV q) (fun _ ↦ endemicB q) :=
  (endemic_isBetweenHostEquilibrium hq hR).isBetweenHostMildSol hq

end Supercritical

private lemma equilibrium_components_from_inflow {q : BetweenHostParams} (hq : q.IsAdmissible)
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ} (heq : IsBetweenHostEquilibrium q S I V B) :
    let H := q.g 0 * I 0
    (∀ ω ∈ Icc 0 q.ω₀, I ω = H * survivalKernel q ω) ∧
      V = q.g q.ω₀ * H * survivalKernel q q.ω₀ / (q.ρ + q.μ₃) ∧
      B = H * (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) ∧
      betweenHostForce q I B = H * endemicForceDenom q := by
  intro H
  have hI : ∀ ω ∈ Icc 0 q.ω₀, I ω = H * survivalKernel q ω :=
    fun ω hω ↦ heq.eq_inflow_mul_survivalKernel hq hω
  rcases heq with ⟨_, _, _, _, hV_eq, hB_eq⟩
  have hω₀ : q.ω₀ ∈ Icc 0 q.ω₀ := ⟨hq.ω₀_pos.le, le_rfl⟩
  have hden : q.ρ + q.μ₃ ≠ 0 := (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos).ne'
  have hV : V = q.g q.ω₀ * H * survivalKernel q q.ω₀ / (q.ρ + q.μ₃) := by
    rw [hI q.ω₀ hω₀] at hV_eq
    have hmul : (q.ρ + q.μ₃) * V = q.g q.ω₀ * H * survivalKernel q q.ω₀ := by linarith
    exact (eq_div_iff hden).mpr (by linarith)
  have hB : B = H * (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) := by
    have hintI : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I ω) =
        H * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, H * (q.ξ ω * q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω hω ↦ by
          rw [uIcc_of_le hq.ω₀_pos.le] at hω
          rw [hI ω hω]; ring
      rw [hc, intervalIntegral.integral_const_mul]
    have hintB : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
        q.σ⁻¹ * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, q.σ⁻¹ * (q.ξ ω * q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω _ ↦ by ring
      rw [hc, intervalIntegral.integral_const_mul]
    have hσ_ne : q.σ ≠ 0 := hq.σ_pos.ne'
    have hσB : q.σ * B = H * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      linarith [hB_eq, hintI]
    rw [hintB]
    calc B = q.σ⁻¹ * (q.σ * B) := by field_simp [hσ_ne]
      _ = q.σ⁻¹ * (H * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω) := by rw [hσB]
      _ = H * (q.σ⁻¹ * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω) := by ring
  have hF : betweenHostForce q I B = H * endemicForceDenom q := by
    rw [betweenHostForce_def, endemicForceDenom_def, hB]
    have hload : (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I ω) =
        H * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, H * (q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω hω ↦ by
          rw [uIcc_of_le hq.ω₀_pos.le] at hω
          rw [hI ω hω]; ring
      rw [hc, intervalIntegral.integral_const_mul]
    have hintB : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
        q.σ⁻¹ * ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω := by
      have hc : (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω / q.σ) * q.P ω * survivalKernel q ω) =
          ∫ ω in (0 : ℝ)..q.ω₀, q.σ⁻¹ * (q.ξ ω * q.P ω * survivalKernel q ω) :=
        intervalIntegral.integral_congr fun ω _ ↦ by ring
      rw [hc, intervalIntegral.integral_const_mul]
    rw [hload, hintB]
    ring
  exact ⟨hI, hV, hB, hF⟩

/-- Uniqueness and threshold necessity for positive-inflow equilibria: under `q.IsAdmissible`,
any steady state `IsBetweenHostEquilibrium q S I V B` with `0 < I 0` forces
`1 < reproductionNumber q` and agrees with `(endemicS q, endemicI q, endemicV q, endemicB q)` on
`[0, q.ω₀]`. -/
theorem endemic_unique {q : BetweenHostParams} (hq : q.IsAdmissible)
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ}
    (heq : IsBetweenHostEquilibrium q S I V B) (hI0 : 0 < I 0) :
    1 < reproductionNumber q ∧
      S = endemicS q ∧
      (∀ ω ∈ Icc 0 q.ω₀, I ω = endemicI q ω) ∧
      V = endemicV q ∧
      B = endemicB q := by
  obtain ⟨hI, hV, hB, hF⟩ := equilibrium_components_from_inflow hq heq
  rcases heq with ⟨_, hS_eq, hbd_eq, _, _, _⟩
  set H : ℝ := q.g 0 * I 0
  have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
  have hH_pos : 0 < H := mul_pos (hq.g_pos h0) hI0
  have hSD_one : S * endemicForceDenom q = 1 := by
    have hmul : H * (S * endemicForceDenom q) = H * 1 := by
      calc H * (S * endemicForceDenom q) = S * (H * endemicForceDenom q) := by ring
        _ = S * betweenHostForce q I B := by rw [← hF]
        _ = H := hbd_eq.symm
        _ = H * 1 := (mul_one H).symm
    exact mul_left_cancel₀ hH_pos.ne' hmul
  have hD_ne : endemicForceDenom q ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hSD_one
    exact zero_ne_one hSD_one
  have hD_pos : 0 < endemicForceDenom q :=
    lt_of_le_of_ne (endemicForceDenom_nonneg hq) hD_ne.symm
  have hR_pos : 0 < reproductionNumber q := by
    rw [reproductionNumber_eq_mul_endemicForceDenom]
    exact mul_pos (div_pos hq.r_pos hq.μ₁_pos) hD_pos
  have hS : S = endemicS q := by
    rw [endemicS_eq_inv_endemicForceDenom hR_pos]
    exact eq_inv_of_mul_eq_one_left hSD_one
  have hH_eq : H = endemicInflow q := by
    have hμS : q.μ₁ * S = q.r / reproductionNumber q := by
      rw [hS, endemicS_def]
      field_simp [hq.μ₁_pos.ne', hR_pos.ne']
    have hρV : q.ρ * V = H * (1 - endemicReturnFactor q) := by
      rw [hV, endemicReturnFactor_def]
      have hden : q.ρ + q.μ₃ ≠ 0 := (add_pos_of_nonneg_of_pos hq.ρ_nonneg hq.μ₃_pos).ne'
      field_simp [hden]
      ring
    have hbal : H * endemicReturnFactor q = q.r * (1 - 1 / reproductionNumber q) := by
      linarith [hS_eq, hbd_eq, hμS, hρV, show q.r * (1 - 1 / reproductionNumber q) =
        q.r - q.r / reproductionNumber q by ring]
    rw [endemicInflow_def]
    exact eq_div_of_mul_eq (endemicReturnFactor_pos hq).ne' hbal
  have hR_gt_one : 1 < reproductionNumber q := by
    have hpos : 0 < q.r * (1 - 1 / reproductionNumber q) / endemicReturnFactor q := by
      rw [← endemicInflow_def, ← hH_eq]
      exact hH_pos
    have hnum_pos : 0 < q.r * (1 - 1 / reproductionNumber q) := by
      have := mul_pos hpos (endemicReturnFactor_pos hq)
      rwa [div_mul_cancel₀ _ (endemicReturnFactor_pos hq).ne'] at this
    have hsub_pos : 0 < 1 - 1 / reproductionNumber q :=
      pos_of_mul_pos_right hnum_pos hq.r_pos.le
    rw [sub_pos, div_lt_one hR_pos] at hsub_pos
    exact hsub_pos
  refine ⟨hR_gt_one, hS, ?_, ?_, ?_⟩
  · intro ω hω
    rw [hI ω hω, hH_eq, endemicI_def]
  · rw [hV, hH_eq, endemicV_def]
  · rw [hB, hH_eq, endemicB_def]

/-- Force-positivity variant of `Cholera.endemic_unique`: under `q.IsAdmissible`, any steady state
`IsBetweenHostEquilibrium q S I V B` with `0 < S * betweenHostForce q I B` forces
`1 < reproductionNumber q` and agrees with `(endemicS q, endemicI q, endemicV q, endemicB q)` on
`[0, q.ω₀]`. -/
theorem endemic_unique_of_force_pos {q : BetweenHostParams} (hq : q.IsAdmissible)
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ}
    (heq : IsBetweenHostEquilibrium q S I V B) (hF : 0 < S * betweenHostForce q I B) :
    1 < reproductionNumber q ∧
      S = endemicS q ∧
      (∀ ω ∈ Icc 0 q.ω₀, I ω = endemicI q ω) ∧
      V = endemicV q ∧
      B = endemicB q := by
  have h0 : (0 : ℝ) ∈ Icc 0 q.ω₀ := ⟨le_rfl, hq.ω₀_pos.le⟩
  have hgI0 : 0 < q.g 0 * I 0 := by rw [heq.2.2.1]; exact hF
  have hI0 : 0 < I 0 := pos_of_mul_pos_right hgI0 (hq.g_pos h0).le
  exact endemic_unique hq heq hI0

/-- Under `q.IsAdmissible`, any steady state `IsBetweenHostEquilibrium q S I V B` with `I 0 = 0`
equals the disease-free equilibrium `(dfeS q, 0, 0, 0)` on `[0, q.ω₀]`. -/
theorem eq_dfe_of_isBetweenHostEquilibrium_of_I_zero {q : BetweenHostParams}
    (hq : q.IsAdmissible) {S : ℝ} {I : ℝ → ℝ} {V B : ℝ}
    (heq : IsBetweenHostEquilibrium q S I V B) (hI0 : I 0 = 0) :
    S = dfeS q ∧ (∀ ω ∈ Icc 0 q.ω₀, I ω = 0) ∧ V = 0 ∧ B = 0 := by
  obtain ⟨hI, hV, hB, hF⟩ := equilibrium_components_from_inflow hq heq
  rcases heq with ⟨_, hS_eq, _, _, _, _⟩
  have hH0 : q.g 0 * I 0 = 0 := by rw [hI0, mul_zero]
  have hI_zero : ∀ ω ∈ Icc 0 q.ω₀, I ω = 0 := fun ω hω ↦ by rw [hI ω hω, hH0, zero_mul]
  have hV_zero : V = 0 := by rw [hV, hH0, mul_zero, zero_mul, zero_div]
  have hB_zero : B = 0 := by rw [hB, hH0, zero_mul]
  have hF_zero : betweenHostForce q I B = 0 := by rw [hF, hH0, zero_mul]
  have hS_dfe : S = dfeS q := by
    rw [hF_zero, mul_zero, sub_zero, hV_zero, mul_zero, add_zero] at hS_eq
    rw [dfeS_def]
    exact eq_div_of_mul_eq hq.μ₁_pos.ne' (by linarith)
  exact ⟨hS_dfe, hI_zero, hV_zero, hB_zero⟩

/-- Under `q.IsAdmissible` and `reproductionNumber q ≤ 1`, any steady state
`IsBetweenHostEquilibrium q S I V B` with `0 ≤ I 0` equals the disease-free equilibrium
`(dfeS q, 0, 0, 0)` on `[0, q.ω₀]`. -/
theorem eq_dfe_of_reproductionNumber_le_one {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR : reproductionNumber q ≤ 1)
    {S : ℝ} {I : ℝ → ℝ} {V B : ℝ}
    (heq : IsBetweenHostEquilibrium q S I V B) (hI0 : 0 ≤ I 0) :
    S = dfeS q ∧ (∀ ω ∈ Icc 0 q.ω₀, I ω = 0) ∧ V = 0 ∧ B = 0 := by
  rcases eq_or_lt_of_le hI0 with h0 | hpos
  · exact eq_dfe_of_isBetweenHostEquilibrium_of_I_zero hq heq h0.symm
  · exact absurd (endemic_unique hq heq hpos).1 (not_lt_of_ge hR)

/-- Under `q.IsAdmissible` and `reproductionNumber q ≤ 1`, no steady state
`IsBetweenHostEquilibrium q S I V B` with `0 < I 0` exists. -/
theorem no_positive_equilibrium_of_reproductionNumber_le_one {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hR : reproductionNumber q ≤ 1) :
    ¬ ∃ S I V B, IsBetweenHostEquilibrium q S I V B ∧ 0 < I 0 := by
  rintro ⟨S, I, V, B, heq, hI0⟩
  exact absurd (endemic_unique hq heq hI0).1 (not_lt_of_ge hR)

/-! ## 4. Concrete Supercritical and Subcritical Benchmarks -/

/-- Supercritical cholera benchmark `Cholera.choleraSupercritParams` (`1 < R₀`): computes its
exact survival kernel `exp (-ω)` and `R₀ = 16 (1 - exp (-1))`, verifies strict positivity of all
four equilibrium components `(endemicS, endemicI, endemicV, endemicB)`, verifies
`IsBetweenHostEquilibrium`, stationary `IsBetweenHostClassicalSol` and `IsBetweenHostMildSol`,
and uniqueness of the positive equilibrium. -/
theorem choleraSupercritParams_endemic_benchmark :
    reproductionNumber choleraSupercritParams = 16 * (1 - Real.exp (-1)) ∧
      1 < reproductionNumber choleraSupercritParams ∧
      endemicReturnFactor choleraSupercritParams = 1 ∧
      0 < endemicS choleraSupercritParams ∧
      endemicS choleraSupercritParams < dfeS choleraSupercritParams ∧
      0 < endemicInflow choleraSupercritParams ∧
      (∀ ω ∈ Icc 0 choleraSupercritParams.ω₀, 0 < endemicI choleraSupercritParams ω) ∧
      0 < endemicV choleraSupercritParams ∧
      0 < endemicB choleraSupercritParams ∧
      IsBetweenHostEquilibrium choleraSupercritParams
        (endemicS choleraSupercritParams) (endemicI choleraSupercritParams)
        (endemicV choleraSupercritParams) (endemicB choleraSupercritParams) ∧
      IsBetweenHostClassicalSol choleraSupercritParams
        (endemicS choleraSupercritParams) (endemicI choleraSupercritParams)
        (endemicV choleraSupercritParams) (endemicB choleraSupercritParams)
        (fun _ ↦ endemicS choleraSupercritParams) (fun _ ↦ endemicI choleraSupercritParams)
        (fun _ ↦ endemicV choleraSupercritParams) (fun _ ↦ endemicB choleraSupercritParams) ∧
      IsBetweenHostMildSol choleraSupercritParams
        (endemicS choleraSupercritParams) (endemicI choleraSupercritParams)
        (endemicV choleraSupercritParams) (endemicB choleraSupercritParams)
        (fun _ ↦ endemicS choleraSupercritParams) (fun _ ↦ endemicI choleraSupercritParams)
        (fun _ ↦ endemicV choleraSupercritParams) (fun _ ↦ endemicB choleraSupercritParams) ∧
      (∀ S I V B, IsBetweenHostEquilibrium choleraSupercritParams S I V B → 0 < I 0 →
        S = endemicS choleraSupercritParams ∧
          (∀ ω ∈ Icc 0 choleraSupercritParams.ω₀, I ω = endemicI choleraSupercritParams ω) ∧
          V = endemicV choleraSupercritParams ∧ B = endemicB choleraSupercritParams) := by
  have hadm := choleraSupercritParams_isAdmissible
  have hR := one_lt_reproductionNumber_choleraSupercritParams
  have hnw := choleraSupercritParams_isNoWaning
  have hker : ∀ ω : ℝ, survivalKernel choleraSupercritParams ω = Real.exp (-ω) := fun ω ↦ by
    rw [survivalKernel_def]
    simp [choleraSupercritParams_def]
  have hint_exp : (∫ ω in (0 : ℝ)..1, Real.exp (-ω)) = 1 - Real.exp (-1) := by
    have hprim : ∀ ω ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-ω)) ω :=
      fun ω _ ↦ ((hasDerivAt_neg ω).exp.neg).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hint]
    norm_num
    ring
  have hR_val : reproductionNumber choleraSupercritParams = 16 * (1 - Real.exp (-1)) := by
    rw [reproductionNumber_def]
    have hω₀ : choleraSupercritParams.ω₀ = 1 := by rw [choleraSupercritParams_def]
    have hP : ∀ ω, choleraSupercritParams.P ω = 1 := fun _ ↦ by rw [choleraSupercritParams_def]
    have hξ : ∀ ω, choleraSupercritParams.ξ ω = 1 := fun _ ↦ by rw [choleraSupercritParams_def]
    have hmul : choleraSupercritParams.r * choleraSupercritParams.βh / choleraSupercritParams.μ₁ =
        8 := by norm_num [choleraSupercritParams_def]
    have hmul2 : choleraSupercritParams.r * choleraSupercritParams.βe /
        (choleraSupercritParams.μ₁ * choleraSupercritParams.σ) = 8 := by
      norm_num [choleraSupercritParams_def]
    simp_rw [hω₀, hP, hξ, hker, one_mul, hmul, hmul2, hint_exp]
    ring
  have hξP : ∃ ω ∈ Icc 0 choleraSupercritParams.ω₀,
      0 < choleraSupercritParams.ξ ω * choleraSupercritParams.P ω :=
    ⟨0, ⟨le_rfl, hadm.ω₀_pos.le⟩, by norm_num [choleraSupercritParams_def]⟩
  refine ⟨hR_val, hR, endemicReturnFactor_eq_one_of_isNoWaning hnw,
    endemicS_pos hadm hR, endemicS_lt_dfeS hadm hR, endemicInflow_pos hadm hR,
    fun ω hω ↦ endemicI_pos hadm hR hω, endemicV_pos hadm hR, endemicB_pos hadm hR hξP,
    endemic_isBetweenHostEquilibrium hadm hR,
    endemic_isBetweenHostClassicalSol hadm hR,
    endemic_isBetweenHostMildSol hadm hR,
    fun S I V B heq hI0 ↦ (endemic_unique hadm heq hI0).2⟩

/-- Subcritical cholera benchmark `Cholera.choleraSubcritParams` (`R₀ < 1`): admits no steady
state with `0 < I 0`, and every steady state with `0 ≤ I 0` equals `(dfeS choleraSubcritParams,
0, 0, 0)` on `[0, 1]`. -/
theorem choleraSubcritParams_no_positive_equilibrium_benchmark :
    (¬ ∃ S I V B, IsBetweenHostEquilibrium choleraSubcritParams S I V B ∧ 0 < I 0) ∧
      (∀ S I V B, IsBetweenHostEquilibrium choleraSubcritParams S I V B → 0 ≤ I 0 →
        S = dfeS choleraSubcritParams ∧
          (∀ ω ∈ Icc 0 choleraSubcritParams.ω₀, I ω = 0) ∧ V = 0 ∧ B = 0) :=
  ⟨no_positive_equilibrium_of_reproductionNumber_le_one
      choleraSubcritParams_isAdmissible reproductionNumber_choleraSubcritParams_lt_one.le,
    fun _ _ _ _ heq hI0 ↦
      eq_dfe_of_reproductionNumber_le_one
        choleraSubcritParams_isAdmissible reproductionNumber_choleraSubcritParams_lt_one.le
        heq hI0⟩

end

end Papers.arxiv_2105_12675.Cholera

end
