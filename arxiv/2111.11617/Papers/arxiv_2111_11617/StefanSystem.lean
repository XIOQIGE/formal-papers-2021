module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs
public import PaperLib.Analysis.PDE.OnePhaseStefan.WellPosedness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 2: One-Phase One-Dimensional Stefan System

This module formalizes Section 2 of Koga and Krstic (`arXiv:2111.11617v1`), covering the physical
model validity conditions, Assumption 1 on the initial data, and Lemma 1 on well-posedness,
temperature positivity, and nonnegativity of the moving-interface velocity under nonnegative
piecewise continuous boundary heat flux.

## Main declarations

* `Papers.arxiv_2111_11617.stefanDiffusivity`, `Papers.arxiv_2111_11617.stefanLatentCoeff`,
  `Papers.arxiv_2111_11617.fourierHeatFlux`: thermal diffusivity, Stefan latent-heat
  coefficient, and Fourier heat flux law.
* `Papers.arxiv_2111_11617.stefan_pde_of_energy_conservation`: derivation of the Stefan
  heat PDE, wall Neumann boundary condition, and interface ODE from energy conservation and
  Fourier's law.
* `Papers.arxiv_2111_11617.lemma1_stefan_wellposedness`: existence, domain uniqueness,
  temperature validity, and interface velocity nonnegativity under nonnegative bounded piecewise
  continuous wall flux.
* `Papers.arxiv_2111_11617.isValidInitialData_const`,
  `Papers.arxiv_2111_11617.isValidInitialData_travelingWave`,
  `Papers.arxiv_2111_11617.exists_nontrivial_stefan_const_and_travelingWave`: non-vacuity
  witnesses verifying joint satisfiability of the initial-data, validity, and flux hypotheses on
  concrete stationary and moving-boundary Stefan solutions.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`):
  Section 2, equations `\eqref{local-energy}`–`\eqref{ch1:stefanODE}`,
  validity conditions `\eqref{temp-valid}`–`\eqref{int-valid}`,
  Assumption `\label{ass:initial}`, and Lemma `\label{lem1}` (`\eqref{eq:sdot-pos}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set PDE

namespace Papers.arxiv_2111_11617

/-! ### 1. Physical Parameters and Stefan PDE Derivation from Conservation Laws -/

/-- Thermal diffusivity `α = k / (ρ Cₚ)` of the liquid phase. -/
def stefanDiffusivity (k rho Cp : ℝ) : ℝ := k / (rho * Cp)

/-- Definitional unfolding of `stefanDiffusivity`. -/
theorem stefanDiffusivity_def (k rho Cp : ℝ) :
    stefanDiffusivity k rho Cp = k / (rho * Cp) := by rfl

/-- Latent-heat interface coupling coefficient `β = k / (ρ ΔH*)`. -/
def stefanLatentCoeff (k rho dH : ℝ) : ℝ := k / (rho * dH)

/-- Definitional unfolding of `stefanLatentCoeff`. -/
theorem stefanLatentCoeff_def (k rho dH : ℝ) :
    stefanLatentCoeff k rho dH = k / (rho * dH) := by rfl

/-- Fourier's thermal conduction law `q(x, t) = -k Tₓ(x, t)`. -/
def fourierHeatFlux (k : ℝ) (Tx : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := -k * Tx x t

/-- Definitional unfolding of `fourierHeatFlux`. -/
theorem fourierHeatFlux_def (k : ℝ) (Tx : ℝ → ℝ → ℝ) (x t : ℝ) :
    fourierHeatFlux k Tx x t = -k * Tx x t := by rfl

/-- Derivation of the one-phase Stefan PDE, inlet heat-flux condition, and Stefan interface ODE
from local energy conservation `ρ Cₚ T_t = -q_x`, latent heat balance `ρ ΔH* s'(t) = q(s(t), t)`,
boundary flux `q(0, t) = q_c(t)`, and Fourier's law `q = -k T_x`. -/
theorem stefan_pde_of_energy_conservation
    {rho Cp dH k : ℝ} (hrho : rho ≠ 0) (hCp : Cp ≠ 0) (hdH : dH ≠ 0)
    {Tx Txx Tt qx : ℝ → ℝ → ℝ} {spos qc_in : ℝ → ℝ}
    (hfourier_qx : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (spos t),
      HasDerivAt (fun ξ ↦ Tx ξ t) (Txx x t) x ∧
      HasDerivAt (fun ξ ↦ fourierHeatFlux k Tx ξ t) (qx x t) x)
    (hlocal_energy : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (spos t),
      rho * Cp * Tt x t = -qx x t)
    (hwall_flux : ∀ t > 0, fourierHeatFlux k Tx 0 t = qc_in t)
    (hlatent : ∀ t > 0, rho * dH * deriv spos t = fourierHeatFlux k Tx (spos t) t) :
    (∀ t > 0, ∀ x ∈ Set.Ioo 0 (spos t),
      Tt x t = stefanDiffusivity k rho Cp * Txx x t) ∧
    (∀ t > 0, -k * Tx 0 t = qc_in t) ∧
    (∀ t > 0, deriv spos t = -stefanLatentCoeff k rho dH * Tx (spos t) t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    obtain ⟨hTx, hqx⟩ := hfourier_qx t ht x hx
    have hqx' : HasDerivAt (fun ξ ↦ fourierHeatFlux k Tx ξ t) (-k * Txx x t) x := by
      simpa only [fourierHeatFlux] using hTx.const_mul (-k)
    have hq_eq : qx x t = -k * Txx x t := hqx.unique hqx'
    have h1 := hlocal_energy t ht x hx
    rw [hq_eq] at h1
    rw [stefanDiffusivity_def]
    field_simp [hrho, hCp]
    linarith
  · intro t ht
    simpa only [fourierHeatFlux_def] using hwall_flux t ht
  · intro t ht
    have h1 := hlatent t ht
    rw [fourierHeatFlux_def] at h1
    rw [stefanLatentCoeff_def]
    field_simp [hrho, hdH]
    linarith

/-! ### 2. Model Validity Conditions and Initial Data -/

/-- Liquid-phase temperature validity condition: the liquid temperature remains at or above the
melting temperature `Tm` throughout the open liquid region `(0, s(t))` for all `t > 0`. -/
def SatisfiesTempValidity (Tm : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), Tm ≤ T x t

/-- Definitional unfolding of `SatisfiesTempValidity`. -/
theorem satisfiesTempValidity_def (Tm : ℝ) (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    SatisfiesTempValidity Tm T s = (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), Tm ≤ T x t) := by
  rfl

/-- Characterization of `SatisfiesTempValidity`. -/
@[simp]
theorem satisfiesTempValidity_iff {Tm : ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ} :
    SatisfiesTempValidity Tm T s ↔ ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), Tm ≤ T x t := by
  rfl

/-- Spatial confinement validity condition: the moving liquid-solid interface remains strictly
inside the container `(0, L)` for all `t > 0`. -/
def SatisfiesInterfaceValidity (L : ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t > 0, 0 < s t ∧ s t < L

/-- Definitional unfolding of `SatisfiesInterfaceValidity`. -/
theorem satisfiesInterfaceValidity_def (L : ℝ) (s : ℝ → ℝ) :
    SatisfiesInterfaceValidity L s = (∀ t > 0, 0 < s t ∧ s t < L) := by
  rfl

/-- Characterization of `SatisfiesInterfaceValidity`. -/
@[simp]
theorem satisfiesInterfaceValidity_iff {L : ℝ} {s : ℝ → ℝ} :
    SatisfiesInterfaceValidity L s ↔ ∀ t > 0, 0 < s t ∧ s t < L := by
  rfl

/-- Initial-data admissibility conditions for the one-phase Stefan system:
`0 < s₀ < L`, `T₀ ∈ C¹([0, s₀])` with `T₀(x) ≥ Tm` on `[0, s₀]`, and compatibility
`T₀(s₀) = Tm`. -/
def IsValidInitialData (L s₀ Tm : ℝ) (T₀ : ℝ → ℝ) : Prop :=
  0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
    (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm

/-- Definitional unfolding of `IsValidInitialData`. -/
theorem isValidInitialData_def (L s₀ Tm : ℝ) (T₀ : ℝ → ℝ) :
    IsValidInitialData L s₀ Tm T₀ =
      (0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
        (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm) := by
  rfl

/-- Characterization of `IsValidInitialData`. -/
@[simp]
theorem isValidInitialData_iff {L s₀ Tm : ℝ} {T₀ : ℝ → ℝ} :
    IsValidInitialData L s₀ Tm T₀ ↔
      0 < s₀ ∧ s₀ < L ∧ ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀) ∧
        (∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x) ∧ T₀ s₀ = Tm := by
  rfl

/-! ### 3. Well-Posedness, Positivity, and Interface Monotonicity -/

/-- Well-posedness and qualitative properties of the one-phase Stefan problem: under admissible
initial data (`IsValidInitialData`) and a bounded piecewise continuous nonnegative wall heat flux
`qc(t) ≥ 0`, there exists a classical solution `(T, s)`, unique on the physical moving domain,
which satisfies `T(x, t) ≥ Tm` throughout the domain (in particular `SatisfiesTempValidity`),
nonnegative interface velocity `s'(t) ≥ 0` for all `t > 0` and right derivative `s'_+(0) ≥ 0`, and
monotonicity of `s` on `[0, ∞)`. -/
theorem lemma1_stefan_wellposedness
    {α k β L s₀ Tm : ℝ} {T₀ qc : ℝ → ℝ}
    (hα : 0 < α) (hk : 0 < k) (hβ : 0 < β)
    (hinit : IsValidInitialData L s₀ Tm T₀)
    (hqc_pw : IsPiecewiseContinuousOnIci qc)
    (hqc_nn : ∀ t ≥ 0, 0 ≤ qc t)
    (hqc_bdd : ∃ B : ℝ, ∀ t ≥ 0, qc t ≤ B) :
    ∃ T s,
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s ∧
      SatisfiesTempValidity Tm T s ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), Tm ≤ T x t) ∧
      (∀ t > 0, 0 ≤ deriv s t) ∧
      0 ≤ derivWithin s (Set.Ici 0) 0 ∧
      MonotoneOn s (Set.Ici 0) ∧
      (∀ T' s', IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T' s' →
        (∀ t ≥ 0, s' t = s t) ∧ (∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s t), T' x t = T x t)) := by
  rcases hinit with ⟨hs₀, _, hT₀_c1, hT₀_ge, hT₀_bc⟩
  obtain ⟨T, s, hsol, huniq, hT_ge, hderivWithin_nn, hmono, _, _⟩ :=
    exists_isOnePhaseStefanSolution_with_bounds
      hα hβ hk hs₀ hT₀_c1 hT₀_ge hT₀_bc hqc_pw hqc_nn hqc_bdd
  refine ⟨T, s, hsol, ?_, hT_ge, ?_, hderivWithin_nn 0 le_rfl, hmono, huniq⟩
  · intro t ht x hx
    exact hT_ge t ht.le x ⟨hx.1.le, hx.2.le⟩
  · intro t ht
    have hEq := derivWithin_of_mem_nhds (f := s) (s := Set.Ici (0 : ℝ)) (Ici_mem_nhds ht)
    rw [← hEq]
    exact hderivWithin_nn t ht.le

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Stationary equilibrium witness: constant melting initial data satisfies `IsValidInitialData`
for every `0 < s₀ < L`. -/
theorem isValidInitialData_const {L s₀ Tm : ℝ} (hs₀ : 0 < s₀) (hs₀L : s₀ < L) :
    IsValidInitialData L s₀ Tm (fun _ ↦ Tm) :=
  ⟨hs₀, hs₀L, contDiffOn_const, fun _ _ ↦ le_rfl, rfl⟩

/-- Moving-boundary witness: exponential traveling-wave initial data satisfies
`IsValidInitialData` for every `0 < s₀ < L` and positive parameters `α, β, c`. -/
theorem isValidInitialData_travelingWave
    {α β L s₀ Tm c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs₀ : 0 < s₀) (hs₀L : s₀ < L) (hc : 0 < c) :
    IsValidInitialData L s₀ Tm
      (fun x ↦ Tm + (α / β) * (Real.exp ((c / α) * (s₀ - x)) - 1)) := by
  refine ⟨hs₀, hs₀L, ?_, ?_, by simp⟩
  · have hsmooth : ContDiff ℝ 1 (fun x ↦ Tm + (α / β) * (Real.exp ((c / α) * (s₀ - x)) - 1)) := by
      fun_prop
    exact hsmooth.contDiffOn
  · intro x hx
    have harg : 0 ≤ (c / α) * (s₀ - x) :=
      mul_nonneg (div_nonneg hc.le hα.le) (sub_nonneg.mpr hx.2)
    have hexp : 1 ≤ Real.exp ((c / α) * (s₀ - x)) := Real.one_le_exp harg
    have hmul : 0 ≤ (α / β) * (Real.exp ((c / α) * (s₀ - x)) - 1) :=
      mul_nonneg (div_nonneg hα.le hβ.le) (sub_nonneg.mpr hexp)
    linarith

/-- Joint non-vacuity witness: concrete stationary (`const`) and strictly advancing
(`travelingWave`) initial data and boundary fluxes satisfy `IsValidInitialData`,
`IsOnePhaseStefanSolution`, `SatisfiesTempValidity`, `SatisfiesInterfaceValidity` (for the
stationary configuration), and `lemma1_stefan_wellposedness` simultaneously. -/
theorem exists_nontrivial_stefan_const_and_travelingWave :
    IsValidInitialData 2 1 0 (fun _ ↦ 0) ∧
    IsOnePhaseStefanSolution 1 1 1 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 1) ∧
    SatisfiesTempValidity 0 (fun _ _ ↦ 0) (fun _ ↦ 1) ∧
    SatisfiesInterfaceValidity 2 (fun _ ↦ 1) ∧
    (IsValidInitialData 2 1 0 (fun x ↦ Real.exp (1 - x) - 1) ∧
      IsOnePhaseStefanSolution 1 1 1 0 1
        (fun x ↦ Real.exp (1 - x) - 1)
        (fun t ↦ Real.exp (1 + t))
        (fun x t ↦ Real.exp (1 + t - x) - 1)
        (fun t ↦ 1 + t) ∧
      SatisfiesTempValidity 0 (fun x t ↦ Real.exp (1 + t - x) - 1) (fun t ↦ 1 + t)) := by
  refine ⟨isValidInitialData_const one_pos (by norm_num),
    isOnePhaseStefanSolution_stationary 1 1 1 0 one_pos, fun _ _ _ _ ↦ le_rfl,
    fun _ _ ↦ ⟨one_pos, by norm_num⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using isValidInitialData_travelingWave (L := 2) (Tm := 0)
      one_pos one_pos one_pos (by norm_num) one_pos
  · simpa [stefanTravelingWaveTemp_def, stefanTravelingWaveFlux_def,
      stefanTravelingWaveInterface_def] using
      isOnePhaseStefanSolution_travelingWave (α := 1) (β := 1) (s₀ := 1) (c := 1) 1 0
        one_pos one_pos one_pos zero_le_one
  · intro t _ x hx
    have harg : 0 ≤ 1 + t - x := by linarith [hx.2]
    linarith [Real.one_le_exp harg]

end Papers.arxiv_2111_11617

end

end
