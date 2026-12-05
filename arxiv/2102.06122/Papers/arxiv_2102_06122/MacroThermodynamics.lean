module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Gujrati, "A Novel Trick to Overcome
   the Phase Space Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the
   Free Expansion", arXiv:2102.06122 (v1), https://arxiv.org/abs/2102.06122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2102_06122.BasicConcepts

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Macroscopic Nonequilibrium Thermodynamics (MNEQT)

This module formalizes Section III of P. D. Gujrati, *A Novel Trick to Overcome the Phase Space
Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the Free Expansion*
(`arXiv:2102.06122v1`), along with the constant-medium-temperature exchange-work bounds of
Section I.B.

## Main declarations

- `Papers.arxiv_2102_06122.irrevRate`, `Papers.arxiv_2102_06122.irrevRate_energy_eq_zero`,
  `Papers.arxiv_2102_06122.irrevRate_heat_eq_irrevRate_work`: irreversible rate decomposition,
  $d_{\mathrm{i}} E = 0$, and $d_{\mathrm{i}} Q = d_{\mathrm{i}} W$.
- `Papers.arxiv_2102_06122.siMacroWorkRate`, `Papers.arxiv_2102_06122.siMacroHeatRate`,
  `Papers.arxiv_2102_06122.miMacroWorkRate`, `Papers.arxiv_2102_06122.miMacroHeatRate`,
  `Papers.arxiv_2102_06122.thermoWorkForce`, `Papers.arxiv_2102_06122.thermalForce`,
  `Papers.arxiv_2102_06122.genThermoForce`, `Papers.arxiv_2102_06122.hasDerivAt_ieqEntropy`,
  `Papers.arxiv_2102_06122.ieq_siFirstLaw`: macrowork, macroheat, thermodynamic forces, entropy
  chain rule, first law, and irreversible heat/entropy decompositions.
- `Papers.arxiv_2102_06122.isolated_ieqTemp_mul_entropyRate_eq`,
  `Papers.arxiv_2102_06122.isolated_entropyRate_and_work_zero_of_internal_zero`,
  `Papers.arxiv_2102_06122.isolated_subsingleton_cumulative_entropy_and_work_const`: isolated
  system identity $T d_{\mathrm{i}} S = d_{\mathrm{i}} W = \mathbf{A} \cdot d\boldsymbol{\xi}$
  and constancy of entropy without internal-variable evolution.
- `Papers.arxiv_2102_06122.helmholtzFreeEnergy`, `Papers.arxiv_2102_06122.siFreeEnergy`,
  `Papers.arxiv_2102_06122.cumulative_macroWork_eq`,
  `Papers.arxiv_2102_06122.cumulative_exchMacroWork_eq`,
  `Papers.arxiv_2102_06122.isothermal_cumulative_macroWork_eq`,
  `Papers.arxiv_2102_06122.isolated_cumulative_irrevMacroWork_eq`: free energies, cumulative
  macroworks, isothermal specializations, and second-law exchange-work bounds.
- `Papers.arxiv_2102_06122.singleIV_temp_mul_irrevEntropy_eq`,
  `Papers.arxiv_2102_06122.errata_eq14_thermal_sign_counterexample`,
  `Papers.arxiv_2102_06122.idealGasModelEntropy`: $(V, \xi)$ specialization, thermal-sign
  discrepancy counterexample and repaired identity, and smooth ideal-gas-like instantiation.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- Subsection III.A (`\label{FirstLaw-SI}`,
  lines 968–1116): `irrevRate`, `irrevRate_energy_eq_zero`, `irrevRate_heat_eq_irrevRate_work`,
  `siMacroHeatRate`, `miMacroWorkRate`, `miMacroHeatRate`, `thermalForce`,
  `irrevRate_macroHeat_eq_exch_form`, `irrevRate_macroHeat_eq_total_form`,
  `closed_or_isothermal_irrevHeat_eq`, `siMacroWorkRate`, `thermoWorkForce`, `genThermoForce`,
  `genThermoForce_eq_zero_of_equilibrium`, `hasDerivAt_ieqEntropy`, `ieq_siFirstLaw`,
  `irrevRate_macroWork_eq_thermoWorkForce`, `irrevEntropy_eq_div_temp`,
  `irrevEntropy_eq_div_mediumTemp`, `irrevEntropy_nonneg`.
- Subsection III.B (`\label{Theorem-diW-diS-Isolated}`, lines 1117–1164):
  `isolated_ieqTemp_mul_entropyRate_eq`,
  `isolated_affinity_nonneg`, `isolated_entropyRate_and_work_zero_of_internal_zero`,
  `isolated_subsingleton_entropyRate_and_work_zero`,
  `isolated_cumulative_entropy_and_work_const_of_internal_zero`,
  `isolated_subsingleton_cumulative_entropy_and_work_const`.
- Subsection III.C and Section I.B (`\label{Exchange-Macrowork}`, lines 427–439 and 1165–1303):
  `helmholtzFreeEnergy`, `siFreeEnergy`, `siFreeEnergy_eq_helmholtzFreeEnergy_of_eq`,
  `mediumExchWork`, `dissipatedMacroWork`, `hasDerivAt_helmholtzFreeEnergy`,
  `infinitesimal_macroWork_eq`, `infinitesimal_exchMacroWork_eq`,
  `infinitesimal_irrevMacroWork_eq`, `cumulative_irrevRate_eq`, `cumulative_macroWork_eq`,
  `cumulative_exchMacroWork_eq`, `cumulative_irrevMacroWork_eq`,
  `isothermal_cumulative_macroWork_eq`, `const_mediumTemp_cumulative_exchMacroWork_eq`,
  `isothermal_cumulative_irrevMacroWork_eq`, `isothermal_cumulative_irrevMacroHeat_eq`,
  `dissipatedMacroWork_eq_temp_mul_irrevEntropy`, `le_mediumExchWork_of_const_mediumTemp`,
  `isolated_cumulative_irrevMacroWork_eq`, `isolated_cumulative_irrevMacroWork_nonneg`.
- Subsection III.D (`\label{Sec-Example}`,
  lines 1304–1332): `ieqPressure`, `ieqScalarAffinity`, `pressureForce`,
  `siMacroWorkRate_singleIV_eq`, `miMacroWorkRate_singleIV_eq`,
  `irrevRate_macroWork_singleIV_eq`, `singleIV_temp_mul_irrevEntropy_eq`,
  `singleIV_isochoric_temp_mul_irrevEntropy_eq`, `singleIV_adiabatic_temp_mul_irrevEntropy_eq`,
  `singleIV_isolated_temp_mul_irrevEntropy_eq`, `idealGasModelEntropy`,
  `differentiableAt_idealGasModelEntropy`, `idealGasModelEntropy_fields_eq`,
  `errata_eq14_thermal_sign_counterexample`, `idealGasModelEntropy_isolated_relaxation_witness`.

## Formalization Notes

In Subsection III.D (`\label{EntropyDiff-Isolated-SingleIV}`, line 1320, and line 1324 of
`arXiv:2102.06122v1`), rearranging $(T - T_0) d_{\mathrm{e}} S + T d_{\mathrm{i}} S =
(P - P_0) dV + A d\xi$ retains $(T - T_0) d_{\mathrm{e}} S$ instead of $(T_0 - T) d_{\mathrm{e}} S$
(cf. `\label{diS}`, line 1085). See `errata_eq14_thermal_sign_counterexample` and repaired
`singleIV_temp_mul_irrevEntropy_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06122

noncomputable section

open MeasureTheory Set

/-! ### 1. Irreversible rates, macrowork, macroheat, and thermodynamic forces -/

section IrrevRateAndScalarRates

/-- Irreversible rate $d_{\mathrm{i}} Z = dZ - d_{\mathrm{e}} Z$ between system-intrinsic rate $dZ$
and medium-exchange rate $d_{\mathrm{e}} Z$. -/
def irrevRate (dZ dZe : ℝ) : ℝ := dZ - dZe

lemma irrevRate_def (dZ dZe : ℝ) : irrevRate dZ dZe = dZ - dZe := rfl

@[simp, grind =] lemma irrevRate_self (dZ : ℝ) : irrevRate dZ dZ = 0 := sub_self dZ
@[simp, grind =] lemma irrevRate_zero_right (dZ : ℝ) : irrevRate dZ 0 = dZ := sub_zero dZ

/-- Absence of internal energy generation $d_{\mathrm{i}} E = 0$ when $d_{\mathrm{e}} E = dE$. -/
theorem irrevRate_energy_eq_zero {dE dEe : ℝ} (hEe : dEe = dE) : irrevRate dE dEe = 0 := by
  rw [irrevRate_def, hEe, sub_self]

/-- Universal equality $d_{\mathrm{i}} Q = d_{\mathrm{i}} W$ deduced from $dE = dQ - dW$ and
$dE = d_{\mathrm{e}} Q - d_{\mathrm{e}} W$. -/
theorem irrevRate_heat_eq_irrevRate_work {dE dQ dW dQe dWe : ℝ}
    (hSI : dE = dQ - dW) (hMI : dE = dQe - dWe) : irrevRate dQ dQe = irrevRate dW dWe := by
  rw [irrevRate_def, irrevRate_def]; linarith

/-- System-intrinsic macroheat rate $dQ = T dS$ in an internal-equilibrium state $(E, x, \xi)$. -/
def siMacroHeatRate {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (S' : ℝ) : ℝ :=
  ieqTemp S E x ξ * S'

lemma siMacroHeatRate_def {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (S' : ℝ) :
    siMacroHeatRate S E x ξ S' = ieqTemp S E x ξ * S' := rfl

/-- Medium-intrinsic (exchange) macrowork rate $d_{\mathrm{e}} W = \mathbf{F}_0 \cdot x'$. -/
def miMacroWorkRate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F₀ : X →L[ℝ] ℝ) (x' : X) : ℝ := F₀ x'

lemma miMacroWorkRate_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F₀ : X →L[ℝ] ℝ) (x' : X) : miMacroWorkRate F₀ x' = F₀ x' := rfl

@[simp, grind =] lemma miMacroWorkRate_zero_right {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F₀ : X →L[ℝ] ℝ) : miMacroWorkRate F₀ 0 = 0 := F₀.map_zero

/-- Medium-intrinsic (exchange) macroheat rate $d_{\mathrm{e}} Q = T_0 d_{\mathrm{e}} S$. -/
def miMacroHeatRate (T₀ deS : ℝ) : ℝ := T₀ * deS

lemma miMacroHeatRate_def (T₀ deS : ℝ) : miMacroHeatRate T₀ deS = T₀ * deS := rfl

@[simp, grind =] lemma miMacroHeatRate_zero_right (T₀ : ℝ) : miMacroHeatRate T₀ 0 = 0 :=
  mul_zero T₀

/-- Thermal thermodynamic force $F_{\mathrm{t}}^{\mathrm{h}} = T_0 - T$. -/
def thermalForce (T₀ T : ℝ) : ℝ := T₀ - T

lemma thermalForce_def (T₀ T : ℝ) : thermalForce T₀ T = T₀ - T := rfl

@[simp, grind =] lemma thermalForce_self (T : ℝ) : thermalForce T T = 0 := sub_self T

/-- First form of irreversible macroheat: $d_{\mathrm{i}} Q = (T - T_0) d_{\mathrm{e}} S +
T d_{\mathrm{i}} S$ for $dS = d_{\mathrm{e}} S + d_{\mathrm{i}} S$. -/
theorem irrevRate_macroHeat_eq_exch_form {T T₀ dS deS diS : ℝ} (hdS : dS = deS + diS) :
    irrevRate (T * dS) (miMacroHeatRate T₀ deS) = (T - T₀) * deS + T * diS := by
  rw [irrevRate_def, miMacroHeatRate_def, hdS]; ring

/-- Second form of irreversible macroheat: $d_{\mathrm{i}} Q = (T - T_0) dS +
T_0 d_{\mathrm{i}} S$ for $dS = d_{\mathrm{e}} S + d_{\mathrm{i}} S$. -/
theorem irrevRate_macroHeat_eq_total_form {T T₀ dS deS diS : ℝ} (hdS : dS = deS + diS) :
    irrevRate (T * dS) (miMacroHeatRate T₀ deS) = (T - T₀) * dS + T₀ * diS := by
  rw [irrevRate_def, miMacroHeatRate_def, hdS]; ring

/-- Without heat exchange ($d_{\mathrm{e}} S = 0$) or isothermally ($T = T_0$),
$d_{\mathrm{i}} Q = T d_{\mathrm{i}} S = d_{\mathrm{i}} W$. -/
theorem closed_or_isothermal_irrevHeat_eq {dE T T₀ dS deS diS dW dWe : ℝ}
    (hdS : dS = deS + diS) (hSI : dE = T * dS - dW) (hMI : dE = miMacroHeatRate T₀ deS - dWe)
    (hcond : deS = 0 ∨ T = T₀) :
    irrevRate (T * dS) (miMacroHeatRate T₀ deS) = T * diS ∧ T * diS = irrevRate dW dWe := by
  have hQ : irrevRate (T * dS) (miMacroHeatRate T₀ deS) = T * diS := by
    rw [irrevRate_macroHeat_eq_exch_form hdS]; rcases hcond with rfl | rfl <;> ring
  exact ⟨hQ, hQ.symm.trans (irrevRate_heat_eq_irrevRate_work hSI hMI)⟩

end IrrevRateAndScalarRates

section IEQWorkAndChainRule

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

/-- System-intrinsic macrowork rate
$dW = T (\partial S / \partial \mathbf{X}^E) \cdot x' + \mathbf{A} \cdot \xi'$. -/
def siMacroWorkRate (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (x' : X) (ξ' : Ξ) : ℝ :=
  obsForce S E x ξ x' + affinity S E x ξ ξ'

lemma siMacroWorkRate_def (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (x' : X) (ξ' : Ξ) :
    siMacroWorkRate S E x ξ x' ξ' = obsForce S E x ξ x' + affinity S E x ξ ξ' := rfl

@[simp, grind =] lemma siMacroWorkRate_zero_obs
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (ξ' : Ξ) :
    siMacroWorkRate S E x ξ 0 ξ' = affinity S E x ξ ξ' := by simp [siMacroWorkRate_def]

@[simp, grind =] lemma siMacroWorkRate_zero_internal
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (x' : X) :
    siMacroWorkRate S E x ξ x' 0 = obsForce S E x ξ x' := by simp [siMacroWorkRate_def]

/-- Thermodynamic work force covector $\mathbf{F}_{\mathrm{t}}^{\mathrm{w}} =
(\mathbf{F} - \mathbf{F}_0, \mathbf{A})$ on $X \times \Xi$. -/
def thermoWorkForce (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (F₀ : X →L[ℝ] ℝ) :
    (X × Ξ) →L[ℝ] ℝ :=
  (obsForce S E x ξ - F₀).coprod (affinity S E x ξ)

lemma thermoWorkForce_def (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (F₀ : X →L[ℝ] ℝ) :
    thermoWorkForce S E x ξ F₀ = (obsForce S E x ξ - F₀).coprod (affinity S E x ξ) := rfl

@[simp, grind =] lemma thermoWorkForce_apply
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (F₀ : X →L[ℝ] ℝ) (v : X × Ξ) :
    thermoWorkForce S E x ξ F₀ v =
      (obsForce S E x ξ v.1 - F₀ v.1) + affinity S E x ξ v.2 := by simp [thermoWorkForce_def]

/-- Generalized thermodynamic force $\mathbf{F}_{\mathrm{t}} = (F_{\mathrm{t}}^{\mathrm{h}},
\mathbf{F}_{\mathrm{t}}^{\mathrm{w}})$ combining thermal and work-parameter imbalances. -/
def genThermoForce (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (T₀ : ℝ) (F₀ : X →L[ℝ] ℝ) :
    ℝ × ((X × Ξ) →L[ℝ] ℝ) :=
  (thermalForce T₀ (ieqTemp S E x ξ), thermoWorkForce S E x ξ F₀)

lemma genThermoForce_def (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (T₀ : ℝ) (F₀ : X →L[ℝ] ℝ) :
    genThermoForce S E x ξ T₀ F₀ =
      (thermalForce T₀ (ieqTemp S E x ξ), thermoWorkForce S E x ξ F₀) := rfl

/-- In full equilibrium ($T = T_0$, $\mathbf{F} = \mathbf{F}_0$, $\mathbf{A} = 0$), the
generalized thermodynamic force vanishes. -/
theorem genThermoForce_eq_zero_of_equilibrium {S : ℝ × X × Ξ → ℝ} {E T₀ : ℝ} {x : X} {ξ : Ξ}
    {F₀ : X →L[ℝ] ℝ} (hT : ieqTemp S E x ξ = T₀) (hF : obsForce S E x ξ = F₀)
    (hA : affinity S E x ξ = 0) : genThermoForce S E x ξ T₀ F₀ = 0 := by
  rw [genThermoForce_def]
  exact Prod.ext (by simp [hT]) (ContinuousLinearMap.ext fun v ↦ by simp [hF, hA])

private lemma ieqInvTemp_eq_fderiv_apply {S : ℝ × X × Ξ → ℝ} {E : ℝ} {x : X} {ξ : Ξ}
    (hS : DifferentiableAt ℝ S (E, x, ξ)) :
    ieqInvTemp S E x ξ = fderiv ℝ S (E, x, ξ) (1, 0, 0) := by
  have hemb : HasDerivAt (fun e : ℝ ↦ (e, (x, ξ))) (1, (0, 0)) E :=
    (hasDerivAt_id E).prodMk (hasDerivAt_const E (x, ξ))
  have hcomp : HasDerivAt (fun e ↦ S (e, x, ξ)) (fderiv ℝ S (E, x, ξ) (1, 0, 0)) E :=
    hS.hasFDerivAt.comp_hasDerivAt E hemb
  rw [ieqInvTemp_def, hcomp.deriv]

private lemma fderiv_obs_slice_apply {S : ℝ × X × Ξ → ℝ} {E : ℝ} {x x' : X} {ξ : Ξ}
    (hS : DifferentiableAt ℝ S (E, x, ξ)) :
    fderiv ℝ (fun u ↦ S (E, u, ξ)) x x' = fderiv ℝ S (E, x, ξ) (0, x', 0) := by
  let inlX : X →L[ℝ] ℝ × X × Ξ :=
    (0 : X →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] Ξ))
  have hgx : HasFDerivAt (fun u : X ↦ (E, (u, ξ))) inlX x := by
    convert inlX.hasFDerivAt.const_add (E, (0, ξ)) using 1; ext u <;> simp [inlX]
  have hcomp : HasFDerivAt (fun u ↦ S (E, u, ξ)) (fderiv ℝ S (E, x, ξ) ∘SL inlX) x :=
    hS.hasFDerivAt.comp x hgx
  rw [hcomp.fderiv]; simp [inlX]

private lemma fderiv_internal_slice_apply {S : ℝ × X × Ξ → ℝ} {E : ℝ} {x : X} {ξ ξ' : Ξ}
    (hS : DifferentiableAt ℝ S (E, x, ξ)) :
    fderiv ℝ (fun v ↦ S (E, x, v)) ξ ξ' = fderiv ℝ S (E, x, ξ) (0, 0, ξ') := by
  let inlΞ : Ξ →L[ℝ] ℝ × X × Ξ :=
    (0 : Ξ →L[ℝ] ℝ).prod ((0 : Ξ →L[ℝ] X).prod (ContinuousLinearMap.id ℝ Ξ))
  have hgξ : HasFDerivAt (fun v : Ξ ↦ (E, (x, v))) inlΞ ξ := by
    convert inlΞ.hasFDerivAt.const_add (E, (x, 0)) using 1; ext v <;> simp [inlΞ]
  have hcomp : HasFDerivAt (fun v ↦ S (E, x, v)) (fderiv ℝ S (E, x, ξ) ∘SL inlΞ) ξ :=
    hS.hasFDerivAt.comp ξ hgξ
  rw [hcomp.fderiv]; simp [inlΞ]

/-- Multivariable internal-equilibrium entropy chain rule along a differentiable trajectory
$(E(t), x(t), \xi(t))$:
$S' = \beta E' + (\partial S / \partial x) x' + (\partial S / \partial \xi) \xi'$. -/
theorem hasDerivAt_ieqEntropy {S : ℝ × X × Ξ → ℝ} {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ}
    {E' t : ℝ} {x' : X} {ξ' : Ξ} (hS : DifferentiableAt ℝ S (E t, x t, ξ t))
    (hE : HasDerivAt E E' t) (hx : HasDerivAt x x' t) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s ↦ S (E s, x s, ξ s))
      (ieqInvTemp S (E t) (x t) (ξ t) * E' +
        fderiv ℝ (fun u ↦ S (E t, u, ξ t)) (x t) x' +
        fderiv ℝ (fun v ↦ S (E t, x t, v)) (ξ t) ξ') t := by
  have hcomp : HasDerivAt (fun s ↦ S (E s, x s, ξ s))
      (fderiv ℝ S (E t, x t, ξ t) (E', x', ξ')) t :=
    hS.hasFDerivAt.comp_hasDerivAt t (hE.prodMk (hx.prodMk hξ))
  convert hcomp using 1
  rw [ieqInvTemp_eq_fderiv_apply hS, fderiv_obs_slice_apply hS, fderiv_internal_slice_apply hS]
  set L := fderiv ℝ S (E t, x t, ξ t)
  have hsplit : ((E', (x', ξ')) : ℝ × X × Ξ) =
      E' • ((1 : ℝ), ((0 : X), (0 : Ξ))) + (0, (x', 0)) + (0, (0, ξ')) := by ext <;> simp
  rw [hsplit, L.map_add, L.map_add, L.map_smul, smul_eq_mul, mul_comm E']

/-- System-intrinsic first law $E' = dQ - dW$ derived from the internal-equilibrium entropy chain
rule when $\beta = \partial S / \partial E \neq 0$. -/
theorem ieq_siFirstLaw {S : ℝ × X × Ξ → ℝ} {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ}
    {E' S' t : ℝ} {x' : X} {ξ' : Ξ} (hS : DifferentiableAt ℝ S (E t, x t, ξ t))
    (hE : HasDerivAt E E' t) (hx : HasDerivAt x x' t) (hξ : HasDerivAt ξ ξ' t)
    (hS' : HasDerivAt (fun s ↦ S (E s, x s, ξ s)) S' t)
    (hβ : ieqInvTemp S (E t) (x t) (ξ t) ≠ 0) :
    E' = siMacroHeatRate S (E t) (x t) (ξ t) S' -
      siMacroWorkRate S (E t) (x t) (ξ t) x' ξ' := by
  have hchain := (hasDerivAt_ieqEntropy hS hE hx hξ).unique hS'
  rw [siMacroHeatRate_def, siMacroWorkRate_def, obsForce_def, affinity_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hmul : ieqTemp S (E t) (x t) (ξ t) * S' =
      ieqTemp S (E t) (x t) (ξ t) * ieqInvTemp S (E t) (x t) (ξ t) * E' +
        ieqTemp S (E t) (x t) (ξ t) * fderiv ℝ (fun u ↦ S (E t, u, ξ t)) (x t) x' +
        ieqTemp S (E t) (x t) (ξ t) * fderiv ℝ (fun v ↦ S (E t, x t, v)) (ξ t) ξ' := by
    rw [← hchain]; ring
  rw [ieqTemp_mul_ieqInvTemp hβ, one_mul] at hmul; linarith

/-- Irreversible macrowork rate $d_{\mathrm{i}} W = dW - d_{\mathrm{e}} W$ equals
$\mathbf{F}_{\mathrm{t}}^{\mathrm{w}} \cdot (x', \xi')$. -/
theorem irrevRate_macroWork_eq_thermoWorkForce
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) (F₀ : X →L[ℝ] ℝ) (x' : X) (ξ' : Ξ) :
    irrevRate (siMacroWorkRate S E x ξ x' ξ') (miMacroWorkRate F₀ x') =
      thermoWorkForce S E x ξ F₀ (x', ξ') := by
  rw [irrevRate_def, siMacroWorkRate_def, miMacroWorkRate_def, thermoWorkForce_apply]; ring

/-- Irreversible entropy rate $d_{\mathrm{i}} S = ((T_0 - T) d_{\mathrm{e}} S +
\mathbf{F}_{\mathrm{t}}^{\mathrm{w}} \cdot (x', \xi')) / T$ for $T \neq 0$. -/
theorem irrevEntropy_eq_div_temp {S : ℝ × X × Ξ → ℝ} {E T T₀ dS deS diS : ℝ}
    {x x' : X} {ξ ξ' : Ξ} {F₀ : X →L[ℝ] ℝ} (hT : T ≠ 0) (hdS : dS = deS + diS)
    (hbal : T * dS - T₀ * deS = thermoWorkForce S E x ξ F₀ (x', ξ')) :
    diS = ((T₀ - T) * deS + thermoWorkForce S E x ξ F₀ (x', ξ')) / T := by
  rw [eq_div_iff hT]; linear_combination hbal - T * hdS

/-- Irreversible entropy rate $d_{\mathrm{i}} S = ((T_0 - T) dS +
\mathbf{F}_{\mathrm{t}}^{\mathrm{w}} \cdot (x', \xi')) / T_0$ for $T_0 \neq 0$. -/
theorem irrevEntropy_eq_div_mediumTemp {S : ℝ × X × Ξ → ℝ} {E T T₀ dS deS diS : ℝ}
    {x x' : X} {ξ ξ' : Ξ} {F₀ : X →L[ℝ] ℝ} (hT₀ : T₀ ≠ 0) (hdS : dS = deS + diS)
    (hbal : T * dS - T₀ * deS = thermoWorkForce S E x ξ F₀ (x', ξ')) :
    diS = ((T₀ - T) * dS + thermoWorkForce S E x ξ F₀ (x', ξ')) / T₀ := by
  rw [eq_div_iff hT₀]; linear_combination hbal - T₀ * hdS

/-- Second-law nonnegativity $d_{\mathrm{i}} S \ge 0$ when $T > 0$, $(T_0 - T) d_{\mathrm{e}} S
\ge 0$, and $\mathbf{F}_{\mathrm{t}}^{\mathrm{w}} \cdot (x', \xi') \ge 0$. -/
theorem irrevEntropy_nonneg {S : ℝ × X × Ξ → ℝ} {E T T₀ dS deS diS : ℝ}
    {x x' : X} {ξ ξ' : Ξ} {F₀ : X →L[ℝ] ℝ} (hT : 0 < T) (hdS : dS = deS + diS)
    (hbal : T * dS - T₀ * deS = thermoWorkForce S E x ξ F₀ (x', ξ'))
    (htherm : 0 ≤ (T₀ - T) * deS) (hwork : 0 ≤ thermoWorkForce S E x ξ F₀ (x', ξ')) :
    0 ≤ diS := by
  rw [irrevEntropy_eq_div_temp hT.ne' hdS hbal]
  exact div_nonneg (add_nonneg htherm hwork) hT.le

/-! ### 2. Internal variables and isolated systems -/

/-- In an isolated internal-equilibrium system ($E' = 0$, $x' = 0$, $d_{\mathrm{e}} S = 0$,
$d_{\mathrm{e}} W = 0$), $T S' = dW = \mathbf{A} \cdot \xi'$. -/
theorem isolated_ieqTemp_mul_entropyRate_eq {S : ℝ × X × Ξ → ℝ}
    {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {S' t : ℝ} {ξ' : Ξ}
    (hS : DifferentiableAt ℝ S (E t, x t, ξ t)) (hE : HasDerivAt E 0 t) (hx : HasDerivAt x 0 t)
    (hξ : HasDerivAt ξ ξ' t) (hS' : HasDerivAt (fun s ↦ S (E s, x s, ξ s)) S' t)
    (hβ : ieqInvTemp S (E t) (x t) (ξ t) ≠ 0) :
    ieqTemp S (E t) (x t) (ξ t) * S' = siMacroWorkRate S (E t) (x t) (ξ t) 0 ξ' ∧
      siMacroWorkRate S (E t) (x t) (ξ t) 0 ξ' = affinity S (E t) (x t) (ξ t) ξ' := by
  have hfirst := ieq_siFirstLaw hS hE hx hξ hS' hβ
  rw [siMacroHeatRate_def] at hfirst
  exact ⟨by linarith, siMacroWorkRate_zero_obs S (E t) (x t) (ξ t) ξ'⟩

/-- Second-law nonnegativity $\mathbf{A} \cdot \xi' \ge 0$ in an isolated internal-equilibrium
system with $T > 0$ and $S' \ge 0$. -/
theorem isolated_affinity_nonneg {S : ℝ × X × Ξ → ℝ}
    {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {S' t : ℝ} {ξ' : Ξ}
    (hS : DifferentiableAt ℝ S (E t, x t, ξ t)) (hE : HasDerivAt E 0 t) (hx : HasDerivAt x 0 t)
    (hξ : HasDerivAt ξ ξ' t) (hS' : HasDerivAt (fun s ↦ S (E s, x s, ξ s)) S' t)
    (hT : 0 < ieqTemp S (E t) (x t) (ξ t)) (hS'_nonneg : 0 ≤ S') :
    0 ≤ affinity S (E t) (x t) (ξ t) ξ' := by
  have hβ : ieqInvTemp S (E t) (x t) (ξ t) ≠ 0 := by
    intro h0; rw [ieqTemp_def, h0, inv_zero] at hT; exact lt_irrefl 0 hT
  rcases isolated_ieqTemp_mul_entropyRate_eq hS hE hx hξ hS' hβ with ⟨h1, h2⟩
  rw [← h2, ← h1]; exact mul_nonneg hT.le hS'_nonneg

/-- In an isolated internal-equilibrium system with stationary internal variables ($\xi' = 0$),
both $S'$ and $d_{\mathrm{i}} W$ vanish. -/
theorem isolated_entropyRate_and_work_zero_of_internal_zero {S : ℝ × X × Ξ → ℝ}
    {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {S' t : ℝ} (F₀ : X →L[ℝ] ℝ)
    (hS : DifferentiableAt ℝ S (E t, x t, ξ t)) (hE : HasDerivAt E 0 t) (hx : HasDerivAt x 0 t)
    (hξ : HasDerivAt ξ 0 t) (hS' : HasDerivAt (fun s ↦ S (E s, x s, ξ s)) S' t) :
    S' = 0 ∧ irrevRate (siMacroWorkRate S (E t) (x t) (ξ t) 0 0) (miMacroWorkRate F₀ 0) = 0 := by
  have hchain := hasDerivAt_ieqEntropy hS hE hx hξ
  simp only [mul_zero, map_zero, add_zero] at hchain
  exact ⟨hS'.unique hchain, by simp⟩

/-- When $\Xi$ is subsingleton (no internal variables), any isolated internal-equilibrium
trajectory has zero entropy rate and zero irreversible macrowork. -/
theorem isolated_subsingleton_entropyRate_and_work_zero [Subsingleton Ξ] {S : ℝ × X × Ξ → ℝ}
    {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {S' t : ℝ} (F₀ : X →L[ℝ] ℝ) (ξ' : Ξ)
    (hS : DifferentiableAt ℝ S (E t, x t, ξ t)) (hE : HasDerivAt E 0 t) (hx : HasDerivAt x 0 t)
    (hS' : HasDerivAt (fun s ↦ S (E s, x s, ξ s)) S' t) :
    S' = 0 ∧ irrevRate (siMacroWorkRate S (E t) (x t) (ξ t) 0 ξ') (miMacroWorkRate F₀ 0) = 0 := by
  have hξ_eq : ξ = fun _ ↦ 0 := funext fun s ↦ Subsingleton.elim (ξ s) 0
  have hξ' : ξ' = 0 := Subsingleton.elim ξ' 0
  subst hξ'
  exact isolated_entropyRate_and_work_zero_of_internal_zero F₀ hS hE hx
    (hξ_eq ▸ hasDerivAt_const t (0 : Ξ)) hS'

/-- Over $[t_0, t_1]$, an isolated internal-equilibrium trajectory with $\xi'(t) = 0$ preserves
entropy and accumulates zero dissipated macrowork. -/
theorem isolated_cumulative_entropy_and_work_const_of_internal_zero {S : ℝ × X × Ξ → ℝ}
    {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {t₀ t₁ : ℝ} (F₀ : ℝ → X →L[ℝ] ℝ)
    (hS : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ S (E t, x t, ξ t))
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E 0 t) (hx : ∀ t ∈ uIcc t₀ t₁, HasDerivAt x 0 t)
    (hξ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt ξ 0 t) :
    S (E t₁, x t₁, ξ t₁) = S (E t₀, x t₀, ξ t₀) ∧
      (∫ t in t₀..t₁,
        irrevRate (siMacroWorkRate S (E t) (x t) (ξ t) 0 0) (miMacroWorkRate (F₀ t) 0)) = 0 := by
  have hderiv : ∀ t ∈ uIcc t₀ t₁, HasDerivAt (fun s ↦ S (E s, x s, ξ s)) 0 t :=
    fun t ht ↦ by simpa using hasDerivAt_ieqEntropy (hS t ht) (hE t ht) (hx t ht) (hξ t ht)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  exact ⟨sub_eq_zero.mp hint.symm, by simp⟩

/-- Without internal variables (`[Subsingleton Ξ]`), every isolated internal-equilibrium process
over $[t_0, t_1]$ has constant entropy and zero cumulative dissipated macrowork. -/
theorem isolated_subsingleton_cumulative_entropy_and_work_const [Subsingleton Ξ]
    {S : ℝ × X × Ξ → ℝ} {E : ℝ → ℝ} {x : ℝ → X} {ξ : ℝ → Ξ} {t₀ t₁ : ℝ}
    (F₀ : ℝ → X →L[ℝ] ℝ) (ξ' : ℝ → Ξ)
    (hS : ∀ t ∈ uIcc t₀ t₁, DifferentiableAt ℝ S (E t, x t, ξ t))
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E 0 t) (hx : ∀ t ∈ uIcc t₀ t₁, HasDerivAt x 0 t) :
    S (E t₁, x t₁, ξ t₁) = S (E t₀, x t₀, ξ t₀) ∧
      (∫ t in t₀..t₁, irrevRate (siMacroWorkRate S (E t) (x t) (ξ t) 0 (ξ' t))
        (miMacroWorkRate (F₀ t) 0)) = 0 := by
  have hξ_eq : ξ = fun _ ↦ 0 := funext fun s ↦ Subsingleton.elim (ξ s) 0
  have hconst := isolated_cumulative_entropy_and_work_const_of_internal_zero F₀ hS hE hx
    (fun t _ ↦ hξ_eq ▸ hasDerivAt_const t (0 : Ξ))
  have hzero : ∀ t, ξ' t = 0 := fun t ↦ Subsingleton.elim (ξ' t) 0
  exact ⟨hconst.1, by simp [hzero]⟩

end IEQWorkAndChainRule

/-! ### 3. Free energies and cumulative macroquantities along thermodynamic processes -/

section FreeEnergyDefs

/-- Helmholtz free energy $\overline{F} = E - T_0 S$ in a medium at temperature $T_0$. -/
def helmholtzFreeEnergy (E T₀ S : ℝ) : ℝ := E - T₀ * S

lemma helmholtzFreeEnergy_def (E T₀ S : ℝ) : helmholtzFreeEnergy E T₀ S = E - T₀ * S := rfl

/-- System-intrinsic free energy $F = E - T S + \mathbf{A} \cdot \boldsymbol{\xi}$. -/
def siFreeEnergy {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (E T S : ℝ) (A : Ξ →L[ℝ] ℝ) (ξ : Ξ) : ℝ := E - T * S + A ξ

lemma siFreeEnergy_def {Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (E T S : ℝ) (A : Ξ →L[ℝ] ℝ) (ξ : Ξ) : siFreeEnergy E T S A ξ = E - T * S + A ξ := rfl

@[simp, grind =] lemma siFreeEnergy_zero_affinity {Ξ : Type*} [NormedAddCommGroup Ξ]
    [NormedSpace ℝ Ξ] (E T S : ℝ) (ξ : Ξ) :
    siFreeEnergy E T S (0 : Ξ →L[ℝ] ℝ) ξ = helmholtzFreeEnergy E T S := by
  simp [siFreeEnergy_def, helmholtzFreeEnergy_def]

/-- In equilibrium ($T = T_0$ and $\mathbf{A} = 0$), $F$ agrees with $\overline{F}$. -/
theorem siFreeEnergy_eq_helmholtzFreeEnergy_of_eq {Ξ : Type*} [NormedAddCommGroup Ξ]
    [NormedSpace ℝ Ξ] {E T T₀ S : ℝ} {A : Ξ →L[ℝ] ℝ} (ξ : Ξ) (hT : T = T₀) (hA : A = 0) :
    siFreeEnergy E T S A ξ = helmholtzFreeEnergy E T₀ S := by
  rw [hT, hA, siFreeEnergy_zero_affinity]

/-- Exchange work $R = -\Delta_{\mathrm{e}} W$ performed by the medium on the system. -/
def mediumExchWork (ΔWe : ℝ) : ℝ := -ΔWe

lemma mediumExchWork_def (ΔWe : ℝ) : mediumExchWork ΔWe = -ΔWe := rfl

/-- Cumulative dissipated macrowork $\Delta_{\mathrm{diss}} W = R - \Delta \overline{F}$. -/
def dissipatedMacroWork (R ΔFbar : ℝ) : ℝ := R - ΔFbar

lemma dissipatedMacroWork_def (R ΔFbar : ℝ) : dissipatedMacroWork R ΔFbar = R - ΔFbar := rfl

end FreeEnergyDefs

section CumulativeMacroquantities

/-- Derivative $\overline{F}' = E' - T_0' S - T_0 S'$ of `helmholtzFreeEnergy` along a process. -/
theorem hasDerivAt_helmholtzFreeEnergy {E T₀ S : ℝ → ℝ} {E' T₀' S' t : ℝ}
    (hE : HasDerivAt E E' t) (hT₀ : HasDerivAt T₀ T₀' t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun u ↦ helmholtzFreeEnergy (E u) (T₀ u) (S u))
      (E' - T₀' * S t - T₀ t * S') t := by
  change HasDerivAt (fun u ↦ E u - T₀ u * S u) _ t
  convert hE.fun_sub (hT₀.fun_mul hS) using 1; ring

/-- Infinitesimal macrowork relation $dW = (T - T_0) S' - S T_0' - \overline{F}'$. -/
theorem infinitesimal_macroWork_eq {E T₀ S : ℝ → ℝ} {E' T₀' S' F' T dW t : ℝ}
    (hE : HasDerivAt E E' t) (hT₀ : HasDerivAt T₀ T₀' t) (hS : HasDerivAt S S' t)
    (hF : HasDerivAt (fun u ↦ helmholtzFreeEnergy (E u) (T₀ u) (S u)) F' t)
    (hSI : E' = T * S' - dW) : dW = (T - T₀ t) * S' - S t * T₀' - F' := by
  have hF' := (hasDerivAt_helmholtzFreeEnergy hE hT₀ hS).unique hF; linarith

/-- Infinitesimal exchange macrowork relation
$d_{\mathrm{e}} W = -(T_0 d_{\mathrm{i}} S + S T_0') - \overline{F}'$. -/
theorem infinitesimal_exchMacroWork_eq {E T₀ S : ℝ → ℝ} {E' T₀' S' F' deS diS dWe t : ℝ}
    (hE : HasDerivAt E E' t) (hT₀ : HasDerivAt T₀ T₀' t) (hS : HasDerivAt S S' t)
    (hF : HasDerivAt (fun u ↦ helmholtzFreeEnergy (E u) (T₀ u) (S u)) F' t)
    (hMI : E' = miMacroHeatRate (T₀ t) deS - dWe) (hdS : S' = deS + diS) :
    dWe = -(T₀ t * diS + S t * T₀') - F' := by
  have hF' := (hasDerivAt_helmholtzFreeEnergy hE hT₀ hS).unique hF
  rw [miMacroHeatRate_def] at hMI; linear_combination hMI - hF' - T₀ t * hdS

/-- Infinitesimal irreversible macrowork relation $d_{\mathrm{i}} W = T S' - T_0 d_{\mathrm{e}} S$.
-/
theorem infinitesimal_irrevMacroWork_eq {E' T T₀ S' deS dW dWe : ℝ}
    (hSI : E' = T * S' - dW) (hMI : E' = miMacroHeatRate T₀ deS - dWe) :
    irrevRate dW dWe = T * S' - T₀ * deS := by
  have h := irrevRate_heat_eq_irrevRate_work hSI hMI
  rw [irrevRate_def, miMacroHeatRate_def] at h; exact h.symm

/-- Linearity of cumulative integration with respect to `irrevRate`:
$\Delta_{\mathrm{i}} Z = \Delta Z - \Delta_{\mathrm{e}} Z$. -/
theorem cumulative_irrevRate_eq {dZ dZe : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hdZ : IntervalIntegrable dZ volume t₀ t₁) (hdZe : IntervalIntegrable dZe volume t₀ t₁) :
    (∫ t in t₀..t₁, irrevRate (dZ t) (dZe t)) =
      irrevRate (∫ t in t₀..t₁, dZ t) (∫ t in t₀..t₁, dZe t) :=
  intervalIntegral.integral_sub hdZ hdZe

/-- Cumulative system-intrinsic macrowork identity
$\Delta W = \int_{t_0}^{t_1} [(T - T_0) S' - S T_0']\,dt - \Delta \overline{F}$. -/
theorem cumulative_macroWork_eq {E T₀ S E' T₀' S' T dW : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t)
    (hT₀ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt T₀ (T₀' t) t)
    (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hSI : ∀ t ∈ uIcc t₀ t₁, E' t = T t * S' t - dW t)
    (hdW_int : IntervalIntegrable dW volume t₀ t₁)
    (htherm_int : IntervalIntegrable (fun t ↦ (T t - T₀ t) * S' t - S t * T₀' t) volume t₀ t₁) :
    (∫ t in t₀..t₁, dW t) =
      (∫ t in t₀..t₁, ((T t - T₀ t) * S' t - S t * T₀' t)) -
        (helmholtzFreeEnergy (E t₁) (T₀ t₁) (S t₁) -
          helmholtzFreeEnergy (E t₀) (T₀ t₀) (S t₀)) := by
  let F' : ℝ → ℝ := fun t ↦ E' t - T₀' t * S t - T₀ t * S' t
  have hF_deriv : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt (fun u ↦ helmholtzFreeEnergy (E u) (T₀ u) (S u)) (F' t) t :=
    fun t ht ↦ hasDerivAt_helmholtzFreeEnergy (hE t ht) (hT₀ t ht) (hS t ht)
  have hF_eq : ∀ t ∈ uIcc t₀ t₁, F' t = ((T t - T₀ t) * S' t - S t * T₀' t) - dW t := by
    intro t ht; have h1 := hSI t ht; dsimp [F']; linarith
  have hF_int : IntervalIntegrable F' volume t₀ t₁ :=
    (htherm_int.sub hdW_int).congr fun t ht ↦ (hF_eq t (uIoc_subset_uIcc ht)).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  rw [intervalIntegral.integral_congr hF_eq,
    intervalIntegral.integral_sub htherm_int hdW_int] at hFTC
  linarith

/-- Cumulative exchange macrowork identity
$\Delta_{\mathrm{e}} W = -\int_{t_0}^{t_1} [T_0 d_{\mathrm{i}} S + S T_0']\,dt -
\Delta \overline{F}$. -/
theorem cumulative_exchMacroWork_eq {E T₀ S E' T₀' S' deS diS dWe : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t)
    (hT₀ : ∀ t ∈ uIcc t₀ t₁, HasDerivAt T₀ (T₀' t) t)
    (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate (T₀ t) (deS t) - dWe t)
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁)
    (hirrev_int : IntervalIntegrable (fun t ↦ T₀ t * diS t + S t * T₀' t) volume t₀ t₁) :
    (∫ t in t₀..t₁, dWe t) =
      -(∫ t in t₀..t₁, (T₀ t * diS t + S t * T₀' t)) -
        (helmholtzFreeEnergy (E t₁) (T₀ t₁) (S t₁) -
          helmholtzFreeEnergy (E t₀) (T₀ t₀) (S t₀)) := by
  let F' : ℝ → ℝ := fun t ↦ E' t - T₀' t * S t - T₀ t * S' t
  have hF_deriv : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt (fun u ↦ helmholtzFreeEnergy (E u) (T₀ u) (S u)) (F' t) t :=
    fun t ht ↦ hasDerivAt_helmholtzFreeEnergy (hE t ht) (hT₀ t ht) (hS t ht)
  have hF_eq : ∀ t ∈ uIcc t₀ t₁, F' t = -((T₀ t * diS t + S t * T₀' t) + dWe t) := by
    intro t ht; have h1 := hMI t ht; rw [miMacroHeatRate_def] at h1; have h2 := hdS t ht
    dsimp [F']; linear_combination h1 - T₀ t * h2
  have hF_int : IntervalIntegrable F' volume t₀ t₁ :=
    (hirrev_int.add hdWe_int).neg.congr fun t ht ↦ (hF_eq t (uIoc_subset_uIcc ht)).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  rw [intervalIntegral.integral_congr hF_eq, intervalIntegral.integral_neg,
    intervalIntegral.integral_add hirrev_int hdWe_int] at hFTC
  linarith

/-- Cumulative irreversible macrowork identity
$\Delta_{\mathrm{i}} W = \int_{t_0}^{t_1} [T(t) S'(t) - T_0(t) d_{\mathrm{e}} S(t)]\,dt$. -/
theorem cumulative_irrevMacroWork_eq {E' T T₀ S' deS dW dWe : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hSI : ∀ t ∈ uIcc t₀ t₁, E' t = T t * S' t - dW t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate (T₀ t) (deS t) - dWe t)
    (hdW_int : IntervalIntegrable dW volume t₀ t₁)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁) :
    irrevRate (∫ t in t₀..t₁, dW t) (∫ t in t₀..t₁, dWe t) =
        (∫ t in t₀..t₁, (T t * S' t - T₀ t * deS t)) ∧
      (∫ t in t₀..t₁, irrevRate (dW t) (dWe t)) =
        ∫ t in t₀..t₁, (T t * S' t - T₀ t * deS t) := by
  have h2 : (∫ t in t₀..t₁, irrevRate (dW t) (dWe t)) =
      ∫ t in t₀..t₁, (T t * S' t - T₀ t * deS t) :=
    intervalIntegral.integral_congr fun t ht ↦
      infinitesimal_irrevMacroWork_eq (hSI t ht) (hMI t ht)
  exact ⟨(cumulative_irrevRate_eq hdW_int hdWe_int).symm.trans h2, h2⟩

/-- Isothermal cumulative macrowork: when $T(t) = T_0$ is constant,
$\Delta W_{\mathrm{isoth}} = -\Delta \overline{F}$. -/
theorem isothermal_cumulative_macroWork_eq {E S E' S' dW : ℝ → ℝ} {T₀ t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t) (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hSI : ∀ t ∈ uIcc t₀ t₁, E' t = T₀ * S' t - dW t)
    (hdW_int : IntervalIntegrable dW volume t₀ t₁) :
    (∫ t in t₀..t₁, dW t) =
      -(helmholtzFreeEnergy (E t₁) T₀ (S t₁) - helmholtzFreeEnergy (E t₀) T₀ (S t₀)) := by
  simpa using cumulative_macroWork_eq (T₀ := fun _ ↦ T₀) (T₀' := fun _ ↦ 0) (T := fun _ ↦ T₀)
    hE (fun t _ ↦ hasDerivAt_const t T₀) hS hSI hdW_int (by simp)

/-- Constant-medium-temperature cumulative exchange macrowork:
$\Delta_{\mathrm{e}} W = -T_0 \Delta_{\mathrm{i}} S - \Delta \overline{F}$. -/
theorem const_mediumTemp_cumulative_exchMacroWork_eq {E S E' S' deS diS dWe : ℝ → ℝ}
    {T₀ t₀ t₁ : ℝ} (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t)
    (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate T₀ (deS t) - dWe t)
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁)
    (hdiS_int : IntervalIntegrable diS volume t₀ t₁) :
    (∫ t in t₀..t₁, dWe t) = -T₀ * (∫ t in t₀..t₁, diS t) -
      (helmholtzFreeEnergy (E t₁) T₀ (S t₁) - helmholtzFreeEnergy (E t₀) T₀ (S t₀)) := by
  have hirrev_int : IntervalIntegrable (fun t ↦ T₀ * diS t + S t * 0) volume t₀ t₁ := by
    simpa using hdiS_int.const_mul T₀
  have h := cumulative_exchMacroWork_eq (T₀ := fun _ ↦ T₀) (T₀' := fun _ ↦ 0)
    hE (fun t _ ↦ hasDerivAt_const t T₀) hS hMI hdS hdWe_int hirrev_int
  simpa [intervalIntegral.integral_const_mul, neg_mul] using h

/-- Isothermal cumulative irreversible macrowork:
$\Delta_{\mathrm{i}} W_{\mathrm{isoth}} = T_0 \Delta_{\mathrm{i}} S$. -/
theorem isothermal_cumulative_irrevMacroWork_eq {E' S' deS diS dW dWe : ℝ → ℝ} {T₀ t₀ t₁ : ℝ}
    (hSI : ∀ t ∈ uIcc t₀ t₁, E' t = T₀ * S' t - dW t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate T₀ (deS t) - dWe t)
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hdW_int : IntervalIntegrable dW volume t₀ t₁)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁) :
    irrevRate (∫ t in t₀..t₁, dW t) (∫ t in t₀..t₁, dWe t) = T₀ * (∫ t in t₀..t₁, diS t) ∧
      (∫ t in t₀..t₁, irrevRate (dW t) (dWe t)) = T₀ * ∫ t in t₀..t₁, diS t := by
  rcases cumulative_irrevMacroWork_eq (T := fun _ ↦ T₀) (T₀ := fun _ ↦ T₀)
      hSI hMI hdW_int hdWe_int with ⟨h1, h2⟩
  have hcongr : (∫ t in t₀..t₁, (T₀ * S' t - T₀ * deS t)) = T₀ * ∫ t in t₀..t₁, diS t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht ↦ by rw [hdS t ht]; ring
  exact ⟨h1.trans hcongr, h2.trans hcongr⟩

/-- Isothermal cumulative irreversible macroheat:
$\Delta_{\mathrm{i}} Q_{\mathrm{isoth}} = T_0 \Delta_{\mathrm{i}} S$. -/
theorem isothermal_cumulative_irrevMacroHeat_eq {S' deS diS : ℝ → ℝ} {T₀ t₀ t₁ : ℝ}
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hS'_int : IntervalIntegrable S' volume t₀ t₁)
    (hdeS_int : IntervalIntegrable deS volume t₀ t₁) :
    irrevRate (∫ t in t₀..t₁, T₀ * S' t) (∫ t in t₀..t₁, miMacroHeatRate T₀ (deS t)) =
        T₀ * (∫ t in t₀..t₁, diS t) ∧
      (∫ t in t₀..t₁, irrevRate (T₀ * S' t) (miMacroHeatRate T₀ (deS t))) =
        T₀ * ∫ t in t₀..t₁, diS t := by
  have hsplit : (∫ t in t₀..t₁, irrevRate (T₀ * S' t) (miMacroHeatRate T₀ (deS t))) =
      irrevRate (∫ t in t₀..t₁, T₀ * S' t) (∫ t in t₀..t₁, miMacroHeatRate T₀ (deS t)) :=
    cumulative_irrevRate_eq (hS'_int.const_mul T₀)
      (by simpa [miMacroHeatRate_def] using hdeS_int.const_mul T₀)
  have h2 : (∫ t in t₀..t₁, irrevRate (T₀ * S' t) (miMacroHeatRate T₀ (deS t))) =
      T₀ * ∫ t in t₀..t₁, diS t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [irrevRate_macroHeat_eq_exch_form (hdS t ht)]; ring
  exact ⟨hsplit.symm.trans h2, h2⟩

/-- At constant medium temperature $T_0$, $\Delta_{\mathrm{diss}} W = R - \Delta \overline{F} =
T_0 \Delta_{\mathrm{i}} S$. -/
theorem dissipatedMacroWork_eq_temp_mul_irrevEntropy {E S E' S' deS diS dWe : ℝ → ℝ}
    {T₀ t₀ t₁ : ℝ} (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t)
    (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate T₀ (deS t) - dWe t)
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁)
    (hdiS_int : IntervalIntegrable diS volume t₀ t₁) :
    dissipatedMacroWork (mediumExchWork (∫ t in t₀..t₁, dWe t))
        (helmholtzFreeEnergy (E t₁) T₀ (S t₁) - helmholtzFreeEnergy (E t₀) T₀ (S t₀)) =
      T₀ * ∫ t in t₀..t₁, diS t := by
  rw [dissipatedMacroWork_def, mediumExchWork_def,
    const_mediumTemp_cumulative_exchMacroWork_eq hE hS hMI hdS hdWe_int hdiS_int]; ring

/-- Second-law exchange-work inequality $R \ge \Delta \overline{F}$ at constant medium temperature
$T_0 \ge 0$ when $\Delta_{\mathrm{i}} S \ge 0$. -/
theorem le_mediumExchWork_of_const_mediumTemp {E S E' S' deS diS dWe : ℝ → ℝ} {T₀ t₀ t₁ : ℝ}
    (hE : ∀ t ∈ uIcc t₀ t₁, HasDerivAt E (E' t) t) (hS : ∀ t ∈ uIcc t₀ t₁, HasDerivAt S (S' t) t)
    (hMI : ∀ t ∈ uIcc t₀ t₁, E' t = miMacroHeatRate T₀ (deS t) - dWe t)
    (hdS : ∀ t ∈ uIcc t₀ t₁, S' t = deS t + diS t)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁)
    (hdiS_int : IntervalIntegrable diS volume t₀ t₁)
    (hT₀ : 0 ≤ T₀) (hΔiS : 0 ≤ ∫ t in t₀..t₁, diS t) :
    helmholtzFreeEnergy (E t₁) T₀ (S t₁) - helmholtzFreeEnergy (E t₀) T₀ (S t₀) ≤
      mediumExchWork (∫ t in t₀..t₁, dWe t) := by
  have hdiss := dissipatedMacroWork_eq_temp_mul_irrevEntropy hE hS hMI hdS hdWe_int hdiS_int
  rw [dissipatedMacroWork_def] at hdiss
  have hnonneg : 0 ≤ T₀ * ∫ t in t₀..t₁, diS t := mul_nonneg hT₀ hΔiS
  linarith

/-- Isolated cumulative dissipated macrowork decomposed around reference temperature $T_0$:
$\Delta_{\mathrm{i}} W = \int_{t_0}^{t_1} T d_{\mathrm{i}} S\,dt = T_0 \Delta_{\mathrm{i}} S +
\int_{t_0}^{t_1} (T - T_0) d_{\mathrm{i}} S\,dt$. -/
theorem isolated_cumulative_irrevMacroWork_eq {T diS dW dWe : ℝ → ℝ} {t₀ t₁ : ℝ} (T₀ : ℝ)
    (hiso : ∀ t ∈ uIcc t₀ t₁, irrevRate (dW t) (dWe t) = T t * diS t)
    (hTdiS_int : IntervalIntegrable (fun t ↦ T t * diS t) volume t₀ t₁)
    (hdiS_int : IntervalIntegrable diS volume t₀ t₁) :
    (∫ t in t₀..t₁, irrevRate (dW t) (dWe t)) = (∫ t in t₀..t₁, T t * diS t) ∧
      (∫ t in t₀..t₁, T t * diS t) =
        T₀ * (∫ t in t₀..t₁, diS t) + ∫ t in t₀..t₁, (T t - T₀) * diS t := by
  refine ⟨intervalIntegral.integral_congr hiso, ?_⟩
  have hdiff_int : IntervalIntegrable (fun t ↦ (T t - T₀) * diS t) volume t₀ t₁ := by
    convert hTdiS_int.sub (hdiS_int.const_mul T₀) using 1; ext t; ring
  have hsum : (∫ t in t₀..t₁, T t * diS t) =
      (∫ t in t₀..t₁, T₀ * diS t) + ∫ t in t₀..t₁, (T t - T₀) * diS t := by
    rw [← intervalIntegral.integral_add (hdiS_int.const_mul T₀) hdiff_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rwa [intervalIntegral.integral_const_mul] at hsum

/-- Nonnegativity of cumulative dissipated macrowork $\Delta_{\mathrm{i}} W \ge 0$ in an isolated
process over $[t_0, t_1]$ ($t_0 \le t_1$) with $T(t) \ge 0$ and $d_{\mathrm{i}} S(t) \ge 0$. -/
theorem isolated_cumulative_irrevMacroWork_nonneg {T diS dW dWe : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hiso : ∀ t ∈ Icc t₀ t₁, irrevRate (dW t) (dWe t) = T t * diS t)
    (hT : ∀ t ∈ Icc t₀ t₁, 0 ≤ T t) (hdiS : ∀ t ∈ Icc t₀ t₁, 0 ≤ diS t)
    (hdW_int : IntervalIntegrable dW volume t₀ t₁)
    (hdWe_int : IntervalIntegrable dWe volume t₀ t₁) :
    0 ≤ irrevRate (∫ t in t₀..t₁, dW t) (∫ t in t₀..t₁, dWe t) ∧
      0 ≤ ∫ t in t₀..t₁, irrevRate (dW t) (dWe t) := by
  have h2 : 0 ≤ ∫ t in t₀..t₁, irrevRate (dW t) (dWe t) :=
    intervalIntegral.integral_nonneg ht fun t hmem ↦ by
      rw [hiso t hmem]; exact mul_nonneg (hT t hmem) (hdiS t hmem)
  exact ⟨cumulative_irrevRate_eq hdW_int hdWe_int ▸ h2, h2⟩

end CumulativeMacroquantities

/-! ### 4. Single internal variable $(V, \xi)$, thermal-sign erratum, and ideal-gas witness -/

section SingleInternalVariable

/-- Scalar internal-equilibrium pressure $P = T (\partial S / \partial V)$ on $S(E, V, \xi)$. -/
def ieqPressure (S : ℝ × ℝ × ℝ → ℝ) (E V ξ : ℝ) : ℝ := obsForce S E V ξ 1

lemma ieqPressure_def (S : ℝ × ℝ × ℝ → ℝ) (E V ξ : ℝ) : ieqPressure S E V ξ = obsForce S E V ξ 1 :=
  rfl

/-- Scalar internal-equilibrium affinity $A = T (\partial S / \partial \xi)$ on $S(E, V, \xi)$. -/
def ieqScalarAffinity (S : ℝ × ℝ × ℝ → ℝ) (E V ξ : ℝ) : ℝ := affinity S E V ξ 1

lemma ieqScalarAffinity_def (S : ℝ × ℝ × ℝ → ℝ) (E V ξ : ℝ) :
    ieqScalarAffinity S E V ξ = affinity S E V ξ 1 := rfl

/-- External medium pressure covector $V' \mapsto P_0 V'$. -/
def pressureForce (P₀ : ℝ) : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀

lemma pressureForce_def (P₀ : ℝ) : pressureForce P₀ = (ContinuousLinearMap.id ℝ ℝ).smulRight P₀ :=
  rfl

@[simp, grind =] lemma pressureForce_apply (P₀ V' : ℝ) : pressureForce P₀ V' = P₀ * V' := by
  simp [pressureForce_def, mul_comm]

/-- For $(X, \Xi) = (\mathbb{R}, \mathbb{R})$, $dW = P V' + A \xi'$. -/
theorem siMacroWorkRate_singleIV_eq (S : ℝ × ℝ × ℝ → ℝ) (E V ξ V' ξ' : ℝ) :
    siMacroWorkRate S E V ξ V' ξ' =
      ieqPressure S E V ξ * V' + ieqScalarAffinity S E V ξ * ξ' := by
  rw [siMacroWorkRate_def, ieqPressure_def, ieqScalarAffinity_def]
  have hV : obsForce S E V ξ V' = V' * obsForce S E V ξ 1 := by
    simpa using (obsForce S E V ξ).map_smul V' (1 : ℝ)
  have hξ : affinity S E V ξ ξ' = ξ' * affinity S E V ξ 1 := by
    simpa using (affinity S E V ξ).map_smul ξ' (1 : ℝ)
  rw [hV, hξ]; ring

/-- For $X = \mathbb{R}$ with medium pressure $P_0$, $d_{\mathrm{e}} W = P_0 V'$. -/
theorem miMacroWorkRate_singleIV_eq (P₀ V' : ℝ) :
    miMacroWorkRate (pressureForce P₀) V' = P₀ * V' := by simp [miMacroWorkRate_def]

/-- For $(X, \Xi) = (\mathbb{R}, \mathbb{R})$, $d_{\mathrm{i}} W = (P - P_0) V' + A \xi'$. -/
theorem irrevRate_macroWork_singleIV_eq (S : ℝ × ℝ × ℝ → ℝ) (E V ξ P₀ V' ξ' : ℝ) :
    irrevRate (siMacroWorkRate S E V ξ V' ξ') (miMacroWorkRate (pressureForce P₀) V') =
      (ieqPressure S E V ξ - P₀) * V' + ieqScalarAffinity S E V ξ * ξ' := by
  rw [irrevRate_def, siMacroWorkRate_singleIV_eq, miMacroWorkRate_singleIV_eq]; ring

/-- Repaired single-internal-variable entropy-production relation:
$T d_{\mathrm{i}} S = (T_0 - T) d_{\mathrm{e}} S + (P - P_0) V' + A \xi'$. -/
theorem singleIV_temp_mul_irrevEntropy_eq {S : ℝ × ℝ × ℝ → ℝ}
    {E V ξ dE T₀ P₀ dS deS diS V' ξ' : ℝ} (hdS : dS = deS + diS)
    (hSI : dE = siMacroHeatRate S E V ξ dS - siMacroWorkRate S E V ξ V' ξ')
    (hMI : dE = miMacroHeatRate T₀ deS - miMacroWorkRate (pressureForce P₀) V') :
    ieqTemp S E V ξ * diS =
      (T₀ - ieqTemp S E V ξ) * deS + (ieqPressure S E V ξ - P₀) * V' +
        ieqScalarAffinity S E V ξ * ξ' := by
  have hQW := irrevRate_heat_eq_irrevRate_work hSI hMI
  rw [siMacroHeatRate_def, irrevRate_macroHeat_eq_exch_form hdS,
    irrevRate_macroWork_singleIV_eq] at hQW
  linarith

/-- When no exchange macrowork is performed ($V' = 0$), the repaired single-internal-variable
relation reduces to $T d_{\mathrm{i}} S = (T_0 - T) d_{\mathrm{e}} S + A \xi'$. -/
theorem singleIV_isochoric_temp_mul_irrevEntropy_eq {S : ℝ × ℝ × ℝ → ℝ}
    {E V ξ dE T₀ P₀ dS deS diS ξ' : ℝ} (hdS : dS = deS + diS)
    (hSI : dE = siMacroHeatRate S E V ξ dS - siMacroWorkRate S E V ξ 0 ξ')
    (hMI : dE = miMacroHeatRate T₀ deS - miMacroWorkRate (pressureForce P₀) 0) :
    ieqTemp S E V ξ * diS =
      (T₀ - ieqTemp S E V ξ) * deS + ieqScalarAffinity S E V ξ * ξ' := by
  have h := singleIV_temp_mul_irrevEntropy_eq hdS hSI hMI; linarith

/-- Without exchange macroheat ($d_{\mathrm{e}} S = 0$), the single-internal-variable relation
reduces to $T d_{\mathrm{i}} S = (P - P_0) V' + A \xi'$. -/
theorem singleIV_adiabatic_temp_mul_irrevEntropy_eq {S : ℝ × ℝ × ℝ → ℝ}
    {E V ξ dE T₀ P₀ dS diS V' ξ' : ℝ} (hdS : dS = 0 + diS)
    (hSI : dE = siMacroHeatRate S E V ξ dS - siMacroWorkRate S E V ξ V' ξ')
    (hMI : dE = miMacroHeatRate T₀ 0 - miMacroWorkRate (pressureForce P₀) V') :
    ieqTemp S E V ξ * diS =
      (ieqPressure S E V ξ - P₀) * V' + ieqScalarAffinity S E V ξ * ξ' := by
  have h := singleIV_temp_mul_irrevEntropy_eq hdS hSI hMI; linarith

/-- In an isolated single-internal-variable system ($d_{\mathrm{e}} S = 0$, $V' = 0$),
$T d_{\mathrm{i}} S = A \xi'$. -/
theorem singleIV_isolated_temp_mul_irrevEntropy_eq {S : ℝ × ℝ × ℝ → ℝ}
    {E V ξ dE T₀ P₀ dS diS ξ' : ℝ} (hdS : dS = 0 + diS)
    (hSI : dE = siMacroHeatRate S E V ξ dS - siMacroWorkRate S E V ξ 0 ξ')
    (hMI : dE = miMacroHeatRate T₀ 0 - miMacroWorkRate (pressureForce P₀) 0) :
    ieqTemp S E V ξ * diS = ieqScalarAffinity S E V ξ * ξ' := by
  have h := singleIV_temp_mul_irrevEntropy_eq hdS hSI hMI; linarith

/-- Smooth ideal-gas-like internal-equilibrium entropy $S(E, V, \xi) = \ln E + \ln V - \xi^2 / 2$.
-/
def idealGasModelEntropy (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.log p.1 + Real.log p.2.1 - p.2.2 ^ 2 / 2

lemma idealGasModelEntropy_def (p : ℝ × ℝ × ℝ) :
    idealGasModelEntropy p = Real.log p.1 + Real.log p.2.1 - p.2.2 ^ 2 / 2 := rfl

private lemma hasFDerivAt_idealGasModelEntropy {E V : ℝ} (ξ : ℝ) (hE : E ≠ 0) (hV : V ≠ 0) :
    HasFDerivAt idealGasModelEntropy
      (E⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        V⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
        ξ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (E, V, ξ) := by
  let prE : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let prV : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let prξ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (E⁻¹ • prE) (E, V, ξ) :=
    (prE.hasFDerivAt (x := (E, V, ξ))).log hE
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.1) (V⁻¹ • prV) (E, V, ξ) :=
    (prV.hasFDerivAt (x := (E, V, ξ))).log hV
  have hquad : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ξ ξ := by
    convert (hasDerivAt_pow 2 ξ).div_const 2 using 1; ring
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 / 2) (ξ • prξ) (E, V, ξ) := by
    convert hquad.comp_hasFDerivAt (E, V, ξ) prξ.hasFDerivAt using 1; ext p; simp [prξ]
  exact (h1.add h2).sub h3

/-- `idealGasModelEntropy` is Fréchet-differentiable at every $(E, V, \xi)$ with $E, V \neq 0$. -/
theorem differentiableAt_idealGasModelEntropy {E V ξ : ℝ} (hE : E ≠ 0) (hV : V ≠ 0) :
    DifferentiableAt ℝ idealGasModelEntropy (E, V, ξ) :=
  (hasFDerivAt_idealGasModelEntropy ξ hE hV).differentiableAt

/-- Closed-form fields $\beta = E^{-1}$, $T = E$, $P = E / V$, $A = -E \xi$ of
`idealGasModelEntropy` for $E \neq 0$ and $V \neq 0$. -/
theorem idealGasModelEntropy_fields_eq {E V ξ : ℝ} (hE : E ≠ 0) (hV : V ≠ 0) :
    ieqInvTemp idealGasModelEntropy E V ξ = E⁻¹ ∧ ieqTemp idealGasModelEntropy E V ξ = E ∧
      ieqPressure idealGasModelEntropy E V ξ = E / V ∧
      ieqScalarAffinity idealGasModelEntropy E V ξ = -E * ξ := by
  have hd := hasFDerivAt_idealGasModelEntropy ξ hE hV
  have hdiff := hd.differentiableAt
  have hβ : ieqInvTemp idealGasModelEntropy E V ξ = E⁻¹ := by
    rw [ieqInvTemp_eq_fderiv_apply hdiff, hd.fderiv]; simp
  have hT : ieqTemp idealGasModelEntropy E V ξ = E := by rw [ieqTemp_def, hβ, inv_inv]
  have hP : ieqPressure idealGasModelEntropy E V ξ = E / V := by
    rw [ieqPressure_def, obsForce_def, smul_apply, smul_eq_mul, hT,
      fderiv_obs_slice_apply hdiff, hd.fderiv]; simp [div_eq_mul_inv]
  have hA : ieqScalarAffinity idealGasModelEntropy E V ξ = -E * ξ := by
    rw [ieqScalarAffinity_def, affinity_def, smul_apply, smul_eq_mul, hT,
      fderiv_internal_slice_apply hdiff, hd.fderiv]; simp [mul_comm]
  exact ⟨hβ, hT, hP, hA⟩

/-- Counterexample to the flipped thermal-exchange sign term $(T - T_0) d_{\mathrm{e}} S$: along
$(E(t), V(t), \xi(t)) = (200 + 300 t, 1, 0)$ of `idealGasModelEntropy` at $t = 0$ in a medium at
$T_0 = 300$ ($T = 200 > 0$, $d_{\mathrm{e}} Q = 300$, $d_{\mathrm{e}} S = 1 > 0$, $dS = 3/2$,
$d_{\mathrm{i}} S = 1/2 > 0$), both first laws hold and $T d_{\mathrm{i}} S = 100 > 0$, whereas
$(T - T_0) d_{\mathrm{e}} S + (P - P_0) V' + A \xi' = -100 < 0$. -/
theorem errata_eq14_thermal_sign_counterexample (P₀ : ℝ) :
    0 < ieqTemp idealGasModelEntropy 200 1 0 ∧
      0 < (300 - ieqTemp idealGasModelEntropy 200 1 0) * (1 : ℝ) ∧
      HasDerivAt (fun t : ℝ ↦ idealGasModelEntropy (200 + 300 * t, 1, 0)) (3 / 2) 0 ∧
      (300 : ℝ) = siMacroHeatRate idealGasModelEntropy 200 1 0 (3 / 2) -
        siMacroWorkRate idealGasModelEntropy 200 1 0 0 0 ∧
      (300 : ℝ) = miMacroHeatRate 300 1 - miMacroWorkRate (pressureForce P₀) 0 ∧
      ieqTemp idealGasModelEntropy 200 1 0 * (1 / 2 : ℝ) = 100 ∧
      (ieqTemp idealGasModelEntropy 200 1 0 - 300) * (1 : ℝ) +
          (ieqPressure idealGasModelEntropy 200 1 0 - P₀) * 0 +
          ieqScalarAffinity idealGasModelEntropy 200 1 0 * 0 = -100 ∧
      ieqTemp idealGasModelEntropy 200 1 0 * (1 / 2 : ℝ) ≠
        (ieqTemp idealGasModelEntropy 200 1 0 - 300) * (1 : ℝ) +
          (ieqPressure idealGasModelEntropy 200 1 0 - P₀) * 0 +
          ieqScalarAffinity idealGasModelEntropy 200 1 0 * 0 := by
  rcases idealGasModelEntropy_fields_eq (E := 200) (V := 1) (ξ := 0)
    (by norm_num) (by norm_num) with ⟨_, hT, _, _⟩
  have hE_deriv : HasDerivAt (fun t : ℝ ↦ 200 + 300 * t) 300 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 300).const_add 200
  have hS_deriv : HasDerivAt
      (fun t : ℝ ↦ idealGasModelEntropy (200 + 300 * t, 1, 0)) (3 / 2) 0 := by
    have hch := hasDerivAt_ieqEntropy
      (differentiableAt_idealGasModelEntropy (E := 200 + 300 * 0) (V := 1) (ξ := 0)
        (by norm_num) (by norm_num))
      hE_deriv (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    convert hch using 1
    rcases idealGasModelEntropy_fields_eq (E := 200 + 300 * 0) (V := 1) (ξ := 0)
      (by norm_num) (by norm_num) with ⟨hβ0, _, _, _⟩
    rw [hβ0]; norm_num
  rw [siMacroHeatRate_def, hT, siMacroWorkRate_zero_obs, map_zero,
    miMacroHeatRate_def, miMacroWorkRate_zero_right]
  exact ⟨by norm_num, by norm_num, hS_deriv, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Non-degenerate intended-domain witness: isolated relaxation of `idealGasModelEntropy` along
$(E(t), V(t), \xi(t)) = (E_0, V_0, 1 - t)$ over $[0, 1]$ ($E_0, V_0 > 0$) has $T = E_0 > 0$,
$P = E_0 / V_0 > 0$, $A(0) = -E_0 \neq 0$, satisfies $T S'(t) = dW(t) = E_0 (1 - t)$, increases
entropy by $1/2 > 0$, and dissipates $\Delta_{\mathrm{i}} W = E_0 / 2 > 0$. -/
theorem idealGasModelEntropy_isolated_relaxation_witness {E₀ V₀ : ℝ}
    (hE₀ : 0 < E₀) (hV₀ : 0 < V₀) :
    ieqTemp idealGasModelEntropy E₀ V₀ 1 = E₀ ∧
      ieqPressure idealGasModelEntropy E₀ V₀ 1 = E₀ / V₀ ∧
      ieqScalarAffinity idealGasModelEntropy E₀ V₀ 1 = -E₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ieqTemp idealGasModelEntropy E₀ V₀ (1 - t) * (1 - t) =
          siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1) ∧
        siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1) = E₀ * (1 - t)) ∧
      idealGasModelEntropy (E₀, V₀, 0) - idealGasModelEntropy (E₀, V₀, 1) = 1 / 2 ∧
      (∫ t in (0 : ℝ)..1,
        irrevRate (siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1)) 0) = E₀ / 2 ∧
      0 < E₀ / 2 := by
  rcases idealGasModelEntropy_fields_eq (ξ := 1) hE₀.ne' hV₀.ne' with ⟨_, hT1, hP1, hA1⟩
  have hpoint : ∀ t : ℝ,
      ieqTemp idealGasModelEntropy E₀ V₀ (1 - t) * (1 - t) =
        siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1) ∧
      siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1) = E₀ * (1 - t) := by
    intro t
    rcases idealGasModelEntropy_fields_eq (ξ := 1 - t) hE₀.ne' hV₀.ne' with ⟨_, hTt, _, hAt⟩
    rw [hTt, siMacroWorkRate_singleIV_eq, hAt]; exact ⟨by ring, by ring⟩
  have hΔS : idealGasModelEntropy (E₀, V₀, 0) - idealGasModelEntropy (E₀, V₀, 1) = 1 / 2 := by
    simp only [idealGasModelEntropy_def]; ring
  have hint : (∫ t in (0 : ℝ)..1,
      irrevRate (siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1)) 0) = E₀ / 2 := by
    have hcongr : (∫ t in (0 : ℝ)..1,
        irrevRate (siMacroWorkRate idealGasModelEntropy E₀ V₀ (1 - t) 0 (-1)) 0) =
        ∫ t in (0 : ℝ)..1, E₀ * (1 - t) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [irrevRate_zero_right, (hpoint t).2]
    rw [hcongr]
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ E₀ * (s - s ^ 2 / 2)) (E₀ * (1 - t)) t := by
      intro t _
      have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      simpa using ((hasDerivAt_id t).fun_sub hquad).const_mul E₀
    have hcont : IntervalIntegrable (fun t : ℝ ↦ E₀ * (1 - t)) volume 0 1 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont]; ring
  exact ⟨hT1, hP1, by simpa using hA1, fun t _ ↦ hpoint t, hΔS, hint, by positivity⟩

end SingleInternalVariable

end

end Papers.arxiv_2102_06122
