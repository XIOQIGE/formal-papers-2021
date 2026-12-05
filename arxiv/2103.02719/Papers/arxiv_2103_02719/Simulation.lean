/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín A. Itzá-Ortiz, Raúl
   Villafuerte-Segura, Eduardo Alvarado-Santos, "Delay-dependent and delay-independent stability
   of Cournot duopoly model with tax evasion and time-delay", arXiv:2103.02719 (v1),
   https://arxiv.org/abs/2103.02719, DOI: https://doi.org/10.1016/j.cnsns.2020.105274. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import Papers.arxiv_2103_02719.GeneralStability
public import Papers.arxiv_2103_02719.HopfBifurcation
public import Papers.arxiv_2103_02719.MarginalCostRegimes
public import Papers.arxiv_2103_02719.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Benchmark Model and Crossing Verification (`Section 4`)

This module formalizes Section 4 of Itzá-Ortiz, Villafuerte-Segura, and Alvarado-Santos
(`arXiv:2103.02719v1`), specializing the delayed Cournot duopoly to the benchmark parameters
$\sigma = 0.1$, $s = 40$, $q_1 = q_2 = 0.5$, $k_1 = k_2 = k_3 = k_4 = 1$, $c_1 = 0.1$, and
$c_2 = \mu c_1$:

1. **Benchmark nonlinear model and equilibrium**:
   `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly`, exact coordinate expansion matching the
   four-dimensional delayed ODE (`simulationDuopoly_delayRHS_eq`), the equilibrium
   `Papers.«arxiv-2103.02719».Duopoly.simulationEq`, uniqueness, and representative values from
   Tables 2 and 3.
2. **Exact linearization and stability across all $\mu > 0$**:
   `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatA`,
   `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatB`, Fréchet differentiability
   (`Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_simulationDuopoly`), exact quasi-polynomial
   parameters (`Papers.«arxiv-2103.02719».delayCharQuasipoly_simulation_eq`), delay-independent
   stability on $[3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$
   (`Papers.«arxiv-2103.02719».isDelayIndepStable_simulation`), and delay-dependent stability on
   $(0, 3 - 2\sqrt{2}) \cup (3 + 2\sqrt{2}, \infty)$
   (`Papers.«arxiv-2103.02719».isDelayDepStable_simulation`).
3. **Rigorous crossing and nonlinear Hopf bifurcation verification at $\mu = 10$**:
   `Papers.«arxiv-2103.02719».simulation_mu_ten_crossing` proves that at $\mu = 10$ the critical
   frequency lies in $(0.37887, 0.37888)$ and the first critical crossing delay lies in
   $(4.809, 4.810)$ (matching $\tau^* \approx 4.80945$ in Table 3), with $N_1(\omega_0) < 0$,
   $N_2(\omega_0) > 0$, strictly positive reduced-polynomial derivative, and transverse
   imaginary-axis crossing; `Papers.«arxiv-2103.02719».simulation_mu_ten_hopf_bifurcation` upgrades
   this to a genuine bifurcating branch of non-constant $(2\pi/\omega)$-periodic $C^1$ solutions of
   the nonlinear delayed Cournot gradient system at the same critical pair $(\omega_0, \tau_0)$.

## Main declarations

* `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly`,
  `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly_delayRHS_eq`.
* `Papers.«arxiv-2103.02719».Duopoly.simulationEq`,
  `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_simulationEq`,
  `Papers.«arxiv-2103.02719».Duopoly.eq_simulationEq_of_isEquilibrium`,
  `Papers.«arxiv-2103.02719».Duopoly.simulationEq_table_samples`.
* `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatA`,
  `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatB`,
  `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatA_and_B_eq`,
  `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_simulationDuopoly`.
* `Papers.«arxiv-2103.02719».delayCharQuasipoly_simulation_eq`,
  `Papers.«arxiv-2103.02719».isHurwitzStable_simulation_zero_delay`,
  `Papers.«arxiv-2103.02719».isDelayIndepStable_simulation`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_simulation`.
* `Papers.«arxiv-2103.02719».simulation_mu_ten_crossing`,
  `Papers.«arxiv-2103.02719».simulation_mu_ten_hopf_bifurcation`.

## Source correspondence

- Source file: `arXivCNSNS.tex`, Section 4 (lines 898–1154):
  - Eq. `\eqref{NLS_simulation}`: `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly`,
    `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly_delayRHS_eq`.
  - Eq. `\eqref{equilibrium_DelayIndep}`, Tables `\ref{m_indep}` and `\ref{m_dep}`:
    `Papers.«arxiv-2103.02719».Duopoly.simulationEq`,
    `Papers.«arxiv-2103.02719».Duopoly.simulationEq_table_samples`.
  - Linearization matrices and eq. `\eqref{Q_simulation}`:
    `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatA_and_B_eq`,
    `Papers.«arxiv-2103.02719».delayCharQuasipoly_simulation_eq`.
  - Sections 4.1–4.2 (`\mu = 10`, $\tau^* \approx 4.809451548$):
    `Papers.«arxiv-2103.02719».isDelayIndepStable_simulation`,
    `Papers.«arxiv-2103.02719».isDelayDepStable_simulation`,
    `Papers.«arxiv-2103.02719».simulation_mu_ten_crossing`,
    `Papers.«arxiv-2103.02719».simulation_mu_ten_hopf_bifurcation`.

## Formalization notes

The printed system matrices and parameter lines (`arXivCNSNS.tex` lines 930–949,
`arXiv:2103.02719v1`) round fractions such as $2/9$ and $(1 - 0.1)^{-1}$ (printing `0.4\mu + 0.2`
at $A_{02}$ instead of $2/9$), Table 2 prints `1.18` at $\mu = 2.5$ instead of $90/49 \approx
1.8367$, and Table 3 prints `-0.2` for $z_1^*$ at $\mu = 0$ instead of $-0.025$; the numerical
critical delay $\tau^* \approx 4.809451548$ at $\mu = 10$ agrees with the exact model verified
here. See `Papers/arxiv-2103.02719/README.md` for full formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE Real Set

namespace Duopoly

/-! ### 1. Benchmark Model, Equilibria, and Linearization -/

/-- Benchmark Cournot duopoly ($\sigma = 0.1$, $s = 40$, $q_1 = q_2 = 0.5$,
$k_1 = k_2 = k_3 = k_4 = 1$, $c_1 = 0.1$, $c_2 = 0.1 \mu$). -/
noncomputable def simulationDuopoly (μ : ℝ) : Duopoly :=
  assumptionB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.simulationDuopoly`. -/
lemma simulationDuopoly_def (μ : ℝ) :
    simulationDuopoly μ = assumptionB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 := rfl

/-- Explicit coordinate formula for `simulationDuopoly`'s delayed vector field. -/
theorem simulationDuopoly_delayRHS_eq (μ : ℝ) (x xτ : Fin 4 → ℝ) :
    (simulationDuopoly μ).delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
        (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ μ * (1 / 10)) x xτ 0 =
      ((x 0 + x 1)⁻¹ - x 0 / (x 0 + x 1) ^ 2) *
        (19 / 20 - 2 * (x 0 / (x 0 + x 1) - x 2)) - 1 / 10 ∧
    (simulationDuopoly μ).delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
        (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ μ * (1 / 10)) x xτ 1 =
      ((xτ 0 + x 1)⁻¹ - x 1 / (xτ 0 + x 1) ^ 2) *
        (19 / 20 - 2 * (x 1 / (xτ 0 + x 1) - x 3)) - μ * (1 / 10) ∧
    (simulationDuopoly μ).delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
        (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ μ * (1 / 10)) x xτ 2 =
      2 * (x 0 / (x 0 + x 1) - x 2) - 1 / 20 ∧
    (simulationDuopoly μ).delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
        (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ μ * (1 / 10)) x xτ 3 =
      2 * (x 1 / (xτ 0 + x 1) - x 3) - 1 / 20 := by
  simp only [simulationDuopoly_def, assumptionB_def, delayRHS_zero, delayRHS_one, delayRHS_two,
    delayRHS_three, grad₁X_def, grad₂X_def, grad₁Z_def, grad₂Z_def, assumptionA_invDemand,
    assumptionA_taxRate, assumptionA_auditProb₁, assumptionA_auditProb₂, assumptionA_speed₁,
    assumptionA_speed₂, assumptionA_speed₃, assumptionA_speed₄]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Explicit equilibrium point of the benchmark duopoly as a function of $\mu$. -/
noncomputable def simulationEq (μ : ℝ) : Fin 4 → ℝ :=
  assumptionBEq (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.simulationEq`. -/
lemma simulationEq_def (μ : ℝ) :
    simulationEq μ = assumptionBEq (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) := rfl

@[simp, grind =]
lemma simulationEq_zero (μ : ℝ) : simulationEq μ 0 = 9 * μ / (1 + μ) ^ 2 := by
  rw [simulationEq_def, assumptionBEq_zero]
  calc μ * (1 - 1 / 10) / (1 / 10 * (1 + μ) ^ 2)
      = μ * (9 / 10) * (1 / 10 * (1 + μ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = μ * (9 / 10) * ((1 / 10 : ℝ)⁻¹ * ((1 + μ) ^ 2)⁻¹) := by rw [mul_inv]
    _ = 9 * μ / (1 + μ) ^ 2 := by rw [div_eq_mul_inv]; ring

@[simp, grind =]
lemma simulationEq_one (μ : ℝ) : simulationEq μ 1 = 9 / (1 + μ) ^ 2 := by
  rw [simulationEq_def, assumptionBEq_one]
  calc (1 - 1 / 10) / (1 / 10 * (1 + μ) ^ 2)
      = (9 / 10) * (1 / 10 * (1 + μ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = (9 / 10) * ((1 / 10 : ℝ)⁻¹ * ((1 + μ) ^ 2)⁻¹) := by rw [mul_inv]
    _ = 9 / (1 + μ) ^ 2 := by rw [div_eq_mul_inv]; ring

@[simp, grind =]
lemma simulationEq_two (μ : ℝ) : simulationEq μ 2 = μ / (1 + μ) - 1 / 40 := by
  rw [simulationEq_def, assumptionBEq_two]; ring

@[simp, grind =]
lemma simulationEq_three (μ : ℝ) : simulationEq μ 3 = 1 / (1 + μ) - 1 / 40 := by
  rw [simulationEq_def, assumptionBEq_three]; ring

/-- Existence of the benchmark equilibrium for every $\mu \ne -1$. -/
theorem isEquilibrium_simulationEq {μ : ℝ} (hμ : 1 + μ ≠ 0) :
    (simulationDuopoly μ).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 / 10 : ℝ))
      (fun _ ↦ μ * (1 / 10)) (simulationEq μ) :=
  isEquilibrium_assumptionBEq (by norm_num) hμ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Uniqueness of the benchmark equilibrium in the region $x_1 + x_2 \ne 0$. -/
theorem eq_simulationEq_of_isEquilibrium {μ : ℝ} {x : Fin 4 → ℝ} (hμ : 1 + μ ≠ 0)
    (hy : x 0 + x 1 ≠ 0)
    (heq : (simulationDuopoly μ).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 / 10 : ℝ))
      (fun _ ↦ μ * (1 / 10)) x) :
    x = simulationEq μ :=
  eq_assumptionBEq_of_isEquilibrium (by norm_num) hμ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hy heq

/-- Exact rational equilibrium coordinates of `simulationEq` at representative values
$\mu = 0, 1, 2, 5/2, 10$. -/
theorem simulationEq_table_samples :
    (simulationEq 0 0 = 0 ∧ simulationEq 0 1 = 9 ∧
      simulationEq 0 2 = -1 / 40 ∧ simulationEq 0 3 = 39 / 40) ∧
    (simulationEq 1 0 = 9 / 4 ∧ simulationEq 1 1 = 9 / 4 ∧
      simulationEq 1 2 = 19 / 40 ∧ simulationEq 1 3 = 19 / 40) ∧
    (simulationEq 2 0 = 2 ∧ simulationEq 2 1 = 1 ∧
      simulationEq 2 2 = 77 / 120 ∧ simulationEq 2 3 = 37 / 120) ∧
    (simulationEq (5 / 2) 0 = 90 / 49 ∧ simulationEq (5 / 2) 1 = 36 / 49 ∧
      simulationEq (5 / 2) 2 = 193 / 280 ∧ simulationEq (5 / 2) 3 = 73 / 280) ∧
    (simulationEq 10 0 = 90 / 121 ∧ simulationEq 10 1 = 9 / 121 ∧
      simulationEq 10 2 = 389 / 440 ∧ simulationEq 10 3 = 29 / 440) := by
  simp only [simulationEq_zero, simulationEq_one, simulationEq_two, simulationEq_three]
  norm_num

/-- Instantaneous $4 \times 4$ Jacobian matrix of the benchmark duopoly. -/
noncomputable def simulationLinMatA (μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  linMatAB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1

/-- Delayed $4 \times 4$ Jacobian matrix of the benchmark duopoly. -/
noncomputable def simulationLinMatB (μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  linMatBB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatA`. -/
lemma simulationLinMatA_def (μ : ℝ) :
    simulationLinMatA μ = linMatAB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 := rfl

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.simulationLinMatB`. -/
lemma simulationLinMatB_def (μ : ℝ) :
    simulationLinMatB μ = linMatBB (1 / 10) μ 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 := rfl

/-- Exact entrywise formulas for the benchmark linearization matrices `simulationLinMatA μ` and
`simulationLinMatB μ`. -/
theorem simulationLinMatA_and_B_eq {μ : ℝ} (hμ : 1 + μ ≠ 0) :
    simulationLinMatA μ = Matrix.of (fun i j : Fin 4 ↦ match i, j with
      | 0, 0 => -(9 * μ + 19) / 405
      | 0, 1 => (9 * μ ^ 2 + 20 * μ - 9) / 810
      | 0, 2 => 2 / 9
      | 1, 1 => -(38 * μ ^ 2 + 18 * μ) / 810
      | 1, 3 => 2 * μ / 9
      | 2, 0 => 2 / 9
      | 2, 1 => -(2 * μ) / 9
      | 2, 2 => -2
      | 3, 1 => 2 * μ / 9
      | 3, 3 => -2
      | _, _ => 0) ∧
    simulationLinMatB μ = Matrix.of (fun i j : Fin 4 ↦ match i, j with
      | 1, 0 => (-9 * μ ^ 2 + 20 * μ + 9) / 810
      | 3, 0 => -(2 / 9)
      | _, _ => 0) := by
  constructor
  · ext i j
    simp only [simulationLinMatA_def, linMatAB_def, linMatA_def, assumptionB_def,
      assumptionA_speed₁, assumptionA_speed₂, assumptionA_speed₃, assumptionA_speed₄,
      assumptionA_auditProb₁, assumptionA_auditProb₂, assumptionA_taxRate,
      assumptionBEq_zero, assumptionBEq_one, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> (first | rfl | (field_simp [hμ]; ring_nf; rfl))
  · ext i j
    simp only [simulationLinMatB_def, linMatBB_def, linMatB_def, assumptionB_def,
      assumptionA_speed₂, assumptionA_speed₄, assumptionA_auditProb₂, assumptionA_taxRate,
      assumptionBEq_one, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> (first | rfl | (field_simp [hμ]; ring_nf; rfl))

/-- Fréchet linearization of the benchmark nonlinear system at `simulationEq μ`. -/
theorem hasFDerivAt_simulationDuopoly {μ : ℝ} (hμ : 1 + μ ≠ 0) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (simulationDuopoly μ).delayRHS (fun t ↦ -(t ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
          (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ μ * (1 / 10)) v.1 v.2)
      ((mulVecCLM (simulationLinMatA μ)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (mulVecCLM (simulationLinMatB μ)).comp
          (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)))
      (simulationEq μ, simulationEq μ) :=
  hasFDerivAt_assumptionB (by norm_num) hμ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Duopoly

/-! ### 2. Characteristic Quasi-Polynomial and Global Stability Regimes -/

/-- Exact characteristic quasi-polynomial of the benchmark linearized model in terms of $\mu$. -/
theorem delayCharQuasipoly_simulation_eq {μ : ℝ} (hμ : 1 + μ ≠ 0) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (Duopoly.simulationLinMatA μ) (Duopoly.simulationLinMatB μ) τ z =
      cournotQuasipoly (2 / 45 * (μ + 1)) (-(1 / 45 * μ + 829 / 405))
        (2 / 45 * μ * (μ + 1)) (-(38 / 810 * μ ^ 2 + 18 / 810 * μ + 2))
        ((9 * μ ^ 2 + 20 * μ - 9) / 810) (-(μ - 1) * (μ + 1) / 45)
        ((-9 * μ ^ 2 + 20 * μ + 9) / 810) ((μ - 1) * (μ + 1) / 45) τ z := by
  have hq := delayCharQuasipoly_assumptionB_eq (c₁ := 1 / 10) (μ := μ) (s := 40) (σ := 1 / 10)
    (q₁ := 1 / 2) (q₂ := 1 / 2) (k₁ := 1) (k₂ := 1) (k₃ := 1) (k₄ := 1)
    (by norm_num) hμ (by norm_num) (by norm_num) (by norm_num) τ z
  rw [Duopoly.simulationLinMatA_def, Duopoly.simulationLinMatB_def, hq]
  have hα₀ : regimeAlpha0 (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 = 2 / 45 * (μ + 1) := by
    rw [regimeAlpha0_def]; ring
  have hα₁ : regimeAlpha1 (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 = -(1 / 45 * μ + 829 / 405) := by
    rw [regimeAlpha1_def]; ring
  have hβ₀ : regimeBeta0 (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 = 2 / 45 * μ * (μ + 1) := by
    rw [regimeBeta0_def]; ring
  have hβ₁ : regimeBeta1 (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 =
      -(38 / 810 * μ ^ 2 + 18 / 810 * μ + 2) := by
    rw [regimeBeta1_def]; ring
  have ha : regimeA (1 / 10) μ 40 (1 / 10) (1 / 2) 1 = (9 * μ ^ 2 + 20 * μ - 9) / 810 := by
    rw [regimeA_def]; ring
  have hb : regimeB (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 = -(μ - 1) * (μ + 1) / 45 := by
    rw [regimeB_def]; ring
  have hc : regimeC (1 / 10) μ 40 (1 / 10) (1 / 2) 1 = (-9 * μ ^ 2 + 20 * μ + 9) / 810 := by
    rw [regimeC_def]; ring
  have hd : regimeD (1 / 10) μ 40 (1 / 10) (1 / 2) 1 1 = (μ - 1) * (μ + 1) / 45 := by
    rw [regimeD_def]; ring
  rw [hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd]

/-- Unconditional zero-delay Hurwitz stability of the benchmark model for every $\mu > 0$. -/
theorem isHurwitzStable_simulation_zero_delay {μ : ℝ} (hμ : 0 < μ) :
    (Duopoly.simulationLinMatA μ + Duopoly.simulationLinMatB μ).IsHurwitzStable :=
  isHurwitzStable_assumptionB_zero_delay (by norm_num) hμ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Delay-independent stability of the benchmark model for all
$\mu \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$. -/
theorem isDelayIndepStable_simulation {μ : ℝ}
    (hμ : μ ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2)) :
    IsDelayIndepStable (Duopoly.simulationLinMatA μ) (Duopoly.simulationLinMatB μ) := by
  have hμ_pos : 0 < μ := by
    have hlo : 0 < 3 - 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact hlo.trans_le hμ.1
  exact (isDelayIndepStable_of_assumptionB_regime2_symm (by norm_num) hμ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isHurwitzStable_simulation_zero_delay hμ_pos)).1

/-- Delay-dependent stability of the benchmark model for all
$\mu \in (0, 3 - 2\sqrt{2}) \cup (3 + 2\sqrt{2}, \infty)$. -/
theorem isDelayDepStable_simulation {μ : ℝ}
    (hμ : μ ∈ Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Ioi (3 + 2 * Real.sqrt 2)) :
    IsDelayDepStable (Duopoly.simulationLinMatA μ) (Duopoly.simulationLinMatB μ) := by
  have hμ_pos : 0 < μ := by
    rcases hμ with ⟨h0, _⟩ | h2
    · exact h0
    · have hord : 0 < 3 + 2 * Real.sqrt 2 := by positivity
      exact hord.trans h2
  exact (isDelayDepStable_of_assumptionB_regime1 (by norm_num) hμ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (isHurwitzStable_simulation_zero_delay hμ_pos)).1

/-! ### 3. Rigorous $\mu = 10$ Critical Frequency, Crossing Delay, and Transversality -/

private lemma sin_le_sub_cube_add_pow5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f₄ : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf₄_deriv : ∀ t : ℝ, HasDerivAt f₄ (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2)).fun_add ((hasDerivAt_pow 4 t).div_const 24)
    have h2 := h1.fun_sub (Real.hasDerivAt_cos t)
    convert h2 using 1
    push_cast; ring
  have hf₄_mono : MonotoneOn f₄ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
    · exact fun t _ ↦ (hf₄_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf₄_deriv t).deriv]
      have ht_pos : 0 < t := mem_Ioi.mp ((interior_Ici (a := (0 : ℝ))) ▸ ht)
      exact sub_nonneg.mpr (Real.sin_gt_sub_cube ht_pos).le
  have hf₄_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f₄ t := fun t ht ↦ by
    have h0 : f₄ 0 = 0 := by simp [f₄]
    exact h0 ▸ hf₄_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  let f₅ : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hf₅_deriv : ∀ t : ℝ, HasDerivAt f₅ (f₄ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)
    have h2 := h1.fun_sub (Real.hasDerivAt_sin t)
    convert h2 using 1
    · ext s; dsimp [f₅]
    · dsimp [f₄]; ring
  have hf₅_mono : MonotoneOn f₅ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
    · exact fun t _ ↦ (hf₅_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf₅_deriv t).deriv]
      exact hf₄_nonneg t (mem_Ioi.mp ((interior_Ici (a := (0 : ℝ))) ▸ ht)).le
  have h0 : f₅ 0 = 0 := by simp [f₅]
  have hle := hf₅_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [h0] at hle
  exact sub_nonneg.mp hle

private lemma mu_ten_reduced_poly_eq (u : ℝ) :
    cournotReducedPoly (22 / 45) (-(919 / 405)) (44 / 9) (-(560 / 81)) (1091 / 810) (-(11 / 5))
        (-(691 / 810)) (11 / 5) u =
      u ^ 4 + 6920381 / 164025 * u ^ 3 + 8676697890071 / 47829690000 * u ^ 2 +
        64092494719 / 664301250 * u - 72634001 / 4100625 := by
  rw [cournotReducedPoly_def]
  ring

private lemma mu_ten_N₁_eq (w : ℝ) :
    cournotN₁ (22 / 45) (-(919 / 405)) (44 / 9) (-(560 / 81)) (1091 / 810) (-(11 / 5))
        (-(691 / 810)) (11 / 5) w =
      753881 / 656100 * w ^ 6 + 165721556659 / 10761680250 * w ^ 4 +
        2301944656 / 66430125 * w ^ 2 - 117128 / 10125 := by
  rw [cournotN₁_def, cournotPhi_def, cournotTheta_def]
  ring

private lemma mu_ten_N₂_eq (w : ℝ) :
    cournotN₂ (22 / 45) (-(919 / 405)) (44 / 9) (-(560 / 81)) (1091 / 810) (-(11 / 5))
        (-(691 / 810)) (11 / 5) w =
      1517596219 / 265720500 * w ^ 5 + 24442607662 / 597871125 * w ^ 3 +
        5329324 / 91125 * w := by
  rw [cournotN₂_def, cournotPhi_def, cournotTheta_def]
  ring

private lemma mu_ten_Q_eq (w : ℝ) :
    cournotQ (1091 / 810) (-(11 / 5)) (-(691 / 810)) (11 / 5) w =
      568336562161 / 430467210000 * w ^ 4 + 100899601 / 8201250 * w ^ 2 + 14641 / 625 := by
  rw [cournotQ_def]
  ring

/-- At $\mu = 10$, the benchmark model has a positive crossing frequency
$\omega_0 \in (0.37887, 0.37888)$ with $N_1(\omega_0) < 0 < N_2(\omega_0)$, strictly positive
reduced-polynomial derivative at $\omega_0^2$, critical crossing delay $\tau_0 \in (4.809, 4.810)$,
and delay-dependent instability. -/
theorem simulation_mu_ten_crossing :
    let α₀ : ℝ := 22 / 45
    let α₁ : ℝ := -(919 / 405)
    let β₀ : ℝ := 44 / 9
    let β₁ : ℝ := -(560 / 81)
    let a : ℝ := 1091 / 810
    let b : ℝ := -(11 / 5)
    let c : ℝ := -(691 / 810)
    let d : ℝ := 11 / 5
    ∃ ω₀ ∈ Ioo (37887 / 100000 : ℝ) (37888 / 100000),
      ∃ τ₀ ∈ Ioo (4809 / 1000 : ℝ) (4810 / 1000),
        cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0 ∧
        0 < cournotQ a b c d ω₀ ∧
        cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ < 0 ∧
        0 < cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ ∧
        Real.cos (ω₀ * τ₀) = cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀ ∧
        Real.sin (ω₀ * τ₀) = cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀ ∧
        0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2) ∧
        delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
          τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
        IsDelayDepStable (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10) := by
  let α₀ : ℝ := 22 / 45
  let α₁ : ℝ := -(919 / 405)
  let β₀ : ℝ := 44 / 9
  let β₁ : ℝ := -(560 / 81)
  let a : ℝ := 1091 / 810
  let b : ℝ := -(11 / 5)
  let c : ℝ := -(691 / 810)
  let d : ℝ := 11 / 5
  let G : ℝ → ℝ := cournotReducedPoly α₀ α₁ β₀ β₁ a b c d
  let u_lo : ℝ := (37887 / 100000 : ℝ) ^ 2
  let u_hi : ℝ := (37888 / 100000 : ℝ) ^ 2
  have hu_le : u_lo ≤ u_hi := by norm_num [u_lo, u_hi]
  have hG_lo : G u_lo < 0 := by
    dsimp [G, α₀, α₁, β₀, β₁, a, b, c, d, u_lo]
    rw [mu_ten_reduced_poly_eq]
    norm_num
  have hG_hi : 0 < G u_hi := by
    dsimp [G, α₀, α₁, β₀, β₁, a, b, c, d, u_hi]
    rw [mu_ten_reduced_poly_eq]
    norm_num
  have hG_cont : Continuous G := by
    change Continuous fun u ↦ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u
    simp only [cournotReducedPoly_def]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_root⟩ :=
    intermediate_value_Icc hu_le hG_cont.continuousOn ⟨hG_lo.le, hG_hi.le⟩
  have hu₀_Ioo : u₀ ∈ Ioo u_lo u_hi := by
    refine ⟨lt_of_le_of_ne hu₀_mem.1 ?_, lt_of_le_of_ne hu₀_mem.2 ?_⟩
    · intro h; rw [h, hu₀_root] at hG_lo; exact lt_irrefl 0 hG_lo
    · intro h; rw [← h, hu₀_root] at hG_hi; exact lt_irrefl 0 hG_hi
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num [u_lo]) hu₀_Ioo.1
  let ω₀ : ℝ := Real.sqrt u₀
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hu₀_pos
  have hω₀_sq : ω₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hω₀_Ioo : ω₀ ∈ Ioo (37887 / 100000 : ℝ) (37888 / 100000) := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 37887 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) hu₀_Ioo.1
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 37888 / 100000)]
      exact Real.sqrt_lt_sqrt hu₀_pos.le hu₀_Ioo.2
  have hP_zero : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0 := by
    rw [cournotPoly_eq_Q_mul_reduced, hω₀_sq]
    change cournotQ a b c d ω₀ * G u₀ = 0
    rw [hu₀_root, mul_zero]
  have hQ_pos : 0 < cournotQ a b c d ω₀ := by
    dsimp [a, b, c, d]
    rw [mu_ten_Q_eq]
    positivity
  have hN₁_bounds : -(627346 / 100000 : ℝ) < cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ ∧
      cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ < -(627315 / 100000 : ℝ) := by
    dsimp [α₀, α₁, β₀, β₁, a, b, c, d]
    rw [mu_ten_N₁_eq]
    have hw2_lo : (37887 / 100000 : ℝ) ^ 2 < ω₀ ^ 2 :=
      pow_lt_pow_left₀ hω₀_Ioo.1 (by norm_num) two_ne_zero
    have hw2_hi : ω₀ ^ 2 < (37888 / 100000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hω₀_Ioo.2 hω₀_pos.le two_ne_zero
    have hw4_lo : (37887 / 100000 : ℝ) ^ 4 < ω₀ ^ 4 :=
      pow_lt_pow_left₀ hω₀_Ioo.1 (by norm_num) (by norm_num)
    have hw4_hi : ω₀ ^ 4 < (37888 / 100000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hω₀_Ioo.2 hω₀_pos.le (by norm_num)
    have hw6_lo : (37887 / 100000 : ℝ) ^ 6 < ω₀ ^ 6 :=
      pow_lt_pow_left₀ hω₀_Ioo.1 (by norm_num) (by norm_num)
    have hw6_hi : ω₀ ^ 6 < (37888 / 100000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hω₀_Ioo.2 hω₀_pos.le (by norm_num)
    constructor <;> linarith
  have hQ_bounds : (252188 / 10000 : ℝ) < cournotQ a b c d ω₀ ∧
      cournotQ a b c d ω₀ < (252189 / 10000 : ℝ) := by
    dsimp [a, b, c, d]
    rw [mu_ten_Q_eq]
    have hw2_lo : (37887 / 100000 : ℝ) ^ 2 < ω₀ ^ 2 :=
      pow_lt_pow_left₀ hω₀_Ioo.1 (by norm_num) two_ne_zero
    have hw2_hi : ω₀ ^ 2 < (37888 / 100000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hω₀_Ioo.2 hω₀_pos.le two_ne_zero
    have hw4_lo : (37887 / 100000 : ℝ) ^ 4 < ω₀ ^ 4 :=
      pow_lt_pow_left₀ hω₀_Ioo.1 (by norm_num) (by norm_num)
    have hw4_hi : ω₀ ^ 4 < (37888 / 100000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hω₀_Ioo.2 hω₀_pos.le (by norm_num)
    constructor <;> linarith
  have hN₁_neg : cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ < 0 := by linarith [hN₁_bounds.2]
  have hN₂_pos : 0 < cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ := by
    dsimp [α₀, α₁, β₀, β₁, a, b, c, d]
    rw [mu_ten_N₂_eq]
    positivity
  have hratio_bounds : (24874 / 100000 : ℝ) <
      -(cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀) ∧
      -(cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀) < (24877 / 100000 : ℝ) := by
    constructor
    · rw [← neg_div]
      have hdiv : -(cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀) >
          (24874 / 100000 : ℝ) * cournotQ a b c d ω₀ := by
        linarith [hN₁_bounds.2, hQ_bounds.2]
      exact (lt_div_iff₀ hQ_pos).mpr hdiv
    · rw [← neg_div]
      have hdiv : -(cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀) <
          (24877 / 100000 : ℝ) * cournotQ a b c d ω₀ := by
        linarith [hN₁_bounds.1, hQ_bounds.1]
      exact (div_lt_iff₀ hQ_pos).mpr hdiv
  have h0_stab : (Duopoly.simulationLinMatA 10 + Duopoly.simulationLinMatB 10).IsHurwitzStable :=
    isHurwitzStable_simulation_zero_delay (by norm_num)
  have hq_sim : ∀ τ : ℝ, ∀ z : ℂ,
      delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10) τ z =
        cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z := by
    intro τ z
    rw [delayCharQuasipoly_simulation_eq (by norm_num)]
    congr 1 <;> norm_num [α₀, α₁, β₀, β₁, a, b, c, d]
  have hq0_ne : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    intro hz
    rw [← hq_sim] at hz
    have hre := ((isDelayAsympStable_zero_iff _ _).mpr h0_stab) (Complex.I * (ω₀ : ℂ)) hz
    simp at hre
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, hcos_τ, hsin_τ, hq_τ₀⟩ :=
    exists_delay_of_cournotPoly_eq_zero hω₀_pos hP_zero hQ_pos.ne' hq0_ne
  have hθ_Ioo : ω₀ * τ₀ ∈ Ioo (Real.pi / 2) Real.pi := by
    have hθ_pos : 0 < ω₀ * τ₀ := mul_pos hω₀_pos hτ₀_pos
    have hθ_lt : ω₀ * τ₀ < 2 * Real.pi := (lt_div_iff₀' hω₀_pos).mp hτ₀_lt
    have hcos_neg : Real.cos (ω₀ * τ₀) < 0 := by
      rw [hcos_τ]; exact div_neg_of_neg_of_pos hN₁_neg hQ_pos
    have hsin_pos : 0 < Real.sin (ω₀ * τ₀) := by
      rw [hsin_τ]; exact div_pos hN₂_pos hQ_pos
    constructor
    · by_contra hle
      push Not at hle
      have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    · by_contra hle
      push Not at hle
      have hsub : ω₀ * τ₀ - Real.pi ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hsub.1 hsub.2
      rw [Real.sin_sub_pi] at hs
      linarith
  let ψ : ℝ := ω₀ * τ₀ - Real.pi / 2
  have hψ_Ioo : ψ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨sub_pos.mpr hθ_Ioo.1, by dsimp [ψ]; linarith [hθ_Ioo.2]⟩
  have hsin_ψ : Real.sin ψ = -(cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotQ a b c d ω₀) := by
    have heq : ω₀ * τ₀ = Real.pi / 2 - (-ψ) := by dsimp [ψ]; ring
    rw [← hcos_τ, heq, Real.cos_pi_div_two_sub, Real.sin_neg]
    ring
  have hτ₀_Ioo : τ₀ ∈ Ioo (4809 / 1000 : ℝ) (4810 / 1000) := by
    constructor
    · by_contra hle
      push Not at hle
      have hψ_le : ψ ≤ 251284 / 1000000 := by
        have hmul : ω₀ * τ₀ ≤ (37888 / 100000 : ℝ) * (4809 / 1000) :=
          mul_le_mul hω₀_Ioo.2.le hle hτ₀_pos.le (by norm_num)
        dsimp [ψ]
        linarith [Real.pi_gt_d4]
      have hsin_le := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hψ_Ioo.1], hψ_Ioo.2.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d4]⟩ hψ_le
      have h5' : Real.sin ψ ≤
          (251284 / 1000000 : ℝ) - (251284 / 1000000) ^ 3 / 6 + (251284 / 1000000) ^ 5 / 120 :=
        hsin_le.trans (sin_le_sub_cube_add_pow5 (by norm_num))
      rw [hsin_ψ] at h5'
      linarith [hratio_bounds.1]
    · by_contra hle
      push Not at hle
      have hψ_ge : (251564 / 1000000 : ℝ) ≤ ψ := by
        have hmul : (37887 / 100000 : ℝ) * (4810 / 1000) ≤ ω₀ * τ₀ :=
          mul_le_mul hω₀_Ioo.1.le hle (by norm_num) hω₀_pos.le
        dsimp [ψ]
        linarith [Real.pi_lt_d4]
      have hsin_ge : Real.sin (251564 / 1000000) ≤ Real.sin ψ :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d4]⟩
          ⟨by linarith [Real.pi_pos, hψ_Ioo.1], hψ_Ioo.2.le⟩ hψ_ge
      have hgt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 251564 / 1000000)
      rw [hsin_ψ] at hsin_ge
      linarith [hratio_bounds.2]
  have hderiv_pos : 0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (ω₀ ^ 2) := by
    rw [(hasDerivAt_cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (ω₀ ^ 2)).deriv]
    have heq : (2 * (ω₀ ^ 2 - α₀) + α₁ ^ 2) * ((ω₀ ^ 2 - β₀) ^ 2 + β₁ ^ 2 * ω₀ ^ 2) +
          ((ω₀ ^ 2 - α₀) ^ 2 + α₁ ^ 2 * ω₀ ^ 2) * (2 * (ω₀ ^ 2 - β₀) + β₁ ^ 2) -
          (c ^ 2 * (a ^ 2 * ω₀ ^ 2 + b ^ 2) + (c ^ 2 * ω₀ ^ 2 + d ^ 2) * a ^ 2) =
        4 * (ω₀ ^ 2) ^ 3 + 3 * (6920381 / 164025) * (ω₀ ^ 2) ^ 2 +
          2 * (8676697890071 / 47829690000) * (ω₀ ^ 2) + 64092494719 / 664301250 := by
      dsimp [α₀, α₁, β₀, β₁, a, b, c, d]; ring
    rw [heq]
    positivity
  have hdep_res := isDelayDepStable_of_cournotPoly_crossing h0_stab hq_sim hω₀_pos hP_zero
    hQ_pos.ne' hderiv_pos
  exact ⟨ω₀, hω₀_Ioo, τ₀, hτ₀_Ioo, hP_zero, hQ_pos, hN₁_neg, hN₂_pos, hcos_τ, hsin_τ,
    hderiv_pos, (hq_sim τ₀ (Complex.I * (ω₀ : ℂ))).trans hq_τ₀, hdep_res.1⟩

/-- Unconditional nonlinear Hopf bifurcation at the Section 4 benchmark parameter $\mu = 10$:
at the critical pair $\omega_0 \in (0.37887, 0.37888)$ and $\tau_0 \in (4.809, 4.810)$ (matching
Table 3's $\tau^* \approx 4.80945$), the nonlinear delayed Cournot gradient system
`Duopoly.simulationDuopoly 10` admits a bifurcating family of non-constant $(2\pi/\omega)$-periodic
$C^1$ solutions around `Duopoly.simulationEq 10`. -/
theorem simulation_mu_ten_hopf_bifurcation :
    ∃ ω₀ ∈ Ioo (37887 / 100000 : ℝ) (37888 / 100000),
      ∃ τ₀ ∈ Ioo (4809 / 1000 : ℝ) (4810 / 1000),
        delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
          τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
        ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          ∃ (τ ω : ℝ) (y : ℝ → Fin 4 → ℝ),
            0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
            Function.Periodic y (2 * Real.pi / ω) ∧
            (∃ t₁ t₂ : ℝ, y t₁ ≠ y t₂) ∧
            (∀ t : ℝ, ‖y t - Duopoly.simulationEq 10‖ ≤ C * ε) ∧
            (∀ t : ℝ, HasDerivAt y
              ((Duopoly.simulationDuopoly 10).delayRHS
                (fun s ↦ -(s ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
                (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 10 * (1 / 10 : ℝ))
                (y t) (y (t - τ))) t) := by
  let α₀ : ℝ := 22 / 45
  let α₁ : ℝ := -(919 / 405)
  let β₀ : ℝ := 44 / 9
  let β₁ : ℝ := -(560 / 81)
  let a : ℝ := 1091 / 810
  let b : ℝ := -(11 / 5)
  let c : ℝ := -(691 / 810)
  let d : ℝ := 11 / 5
  obtain ⟨ω₀, hω₀_Ioo, τ₀, hτ₀_Ioo, hP_zero, hQ_pos, _, hN₂_pos, hcos_τ, _, hderiv_pos,
    hchar_τ₀, _⟩ := simulation_mu_ten_crossing
  have hω₀_pos : 0 < ω₀ := lt_trans (by norm_num) hω₀_Ioo.1
  have hτ₀_pos : 0 < τ₀ := lt_trans (by norm_num) hτ₀_Ioo.1
  have hq_sim : ∀ τ : ℝ, ∀ z : ℂ,
      delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10) τ z =
        cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z := by
    intro τ z
    rw [delayCharQuasipoly_simulation_eq (by norm_num)]
    congr 1 <;> norm_num [α₀, α₁, β₀, β₁, a, b, c, d]
  have hG_cont : Continuous (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) := by
    change Continuous fun u ↦ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u
    simp only [cournotReducedPoly_def]
    fun_prop
  have hG_deriv_pos : ∀ u : ℝ, 0 ≤ u → 0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) u := by
    intro u hu
    rw [(hasDerivAt_cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u).deriv]
    have heq : (2 * (u - α₀) + α₁ ^ 2) * ((u - β₀) ^ 2 + β₁ ^ 2 * u) +
          ((u - α₀) ^ 2 + α₁ ^ 2 * u) * (2 * (u - β₀) + β₁ ^ 2) -
          (c ^ 2 * (a ^ 2 * u + b ^ 2) + (c ^ 2 * u + d ^ 2) * a ^ 2) =
        4 * u ^ 3 + 3 * (6920381 / 164025) * u ^ 2 +
          2 * (8676697890071 / 47829690000) * u + 64092494719 / 664301250 := by
      dsimp [α₀, α₁, β₀, β₁, a, b, c, d]; ring
    rw [heq]
    positivity
  have hG_mono : StrictMonoOn (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hG_cont.continuousOn fun u hu ↦
      hG_deriv_pos u (mem_Ioi.mp ((interior_Ici (a := (0 : ℝ))) ▸ hu)).le
  have hG_root : cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (ω₀ ^ 2) = 0 := by
    rw [cournotPoly_eq_Q_mul_reduced] at hP_zero
    exact (mul_eq_zero.mp hP_zero).resolve_left hQ_pos.ne'
  have hnonres : ∀ n : ℕ, 2 ≤ n → cournotPoly α₀ α₁ β₀ β₁ a b c d ((n : ℝ) * ω₀) ≠ 0 := by
    intro n hn
    rw [cournotPoly_eq_Q_mul_reduced]
    have hQ_n : 0 < cournotQ a b c d ((n : ℝ) * ω₀) := by
      dsimp [a, b, c, d]; rw [mu_ten_Q_eq]; positivity
    have hlt : ω₀ ^ 2 < ((n : ℝ) * ω₀) ^ 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_sq : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      calc ω₀ ^ 2 = 1 * ω₀ ^ 2 := (one_mul _).symm
        _ < (n : ℝ) ^ 2 * ω₀ ^ 2 := mul_lt_mul_of_pos_right hn_sq (sq_pos_of_pos hω₀_pos)
        _ = ((n : ℝ) * ω₀) ^ 2 := by ring
    have hG_pos : 0 < cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (((n : ℝ) * ω₀) ^ 2) := by
      have := hG_mono (sq_nonneg ω₀) (sq_nonneg _) hlt
      rwa [hG_root] at this
    exact (mul_pos hQ_n hG_pos).ne'
  obtain ⟨τ₁, hτ₁_mem, hchar_τ₁, ε₀, hε₀, C, hC, hbranch⟩ :=
    exists_hopf_periodic_branch_of_delayRHS
      (Duopoly.simulationDuopoly 10)
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
      (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 10 * (1 / 10 : ℝ))
      (Duopoly.simulationEq 10)
      (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
      α₀ α₁ β₀ β₁ a b c d ω₀
      (Duopoly.isEquilibrium_simulationEq (by norm_num))
      (analyticAt_delayRHS_assumptionB (by norm_num) (by norm_num) (by norm_num))
      (Duopoly.hasFDerivAt_simulationDuopoly (by norm_num))
      (isHurwitzStable_simulation_zero_delay (by norm_num))
      hq_sim hω₀_pos hP_zero hQ_pos.ne' hderiv_pos hnonres
  have htrig₁ :=
    (cournotQuasipoly_mul_I_eq_zero_iff hQ_pos.ne').mp ((hq_sim τ₁ _).symm.trans hchar_τ₁)
  have hθ₀_Icc : ω₀ * τ₀ ∈ Icc 0 Real.pi := by
    refine ⟨(mul_pos hω₀_pos hτ₀_pos).le, ?_⟩
    have hmul : ω₀ * τ₀ ≤ (37888 / 100000 : ℝ) * (4810 / 1000) :=
      mul_le_mul hω₀_Ioo.2.le hτ₀_Ioo.2.le hτ₀_pos.le (by norm_num)
    linarith [Real.pi_gt_three]
  have hθ₁_Icc : ω₀ * τ₁ ∈ Icc 0 Real.pi := by
    refine ⟨(mul_pos hω₀_pos hτ₁_mem.1).le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hθ₁_lt : ω₀ * τ₁ < 2 * Real.pi := (lt_div_iff₀' hω₀_pos).mp hτ₁_mem.2
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hgt.le) (by linarith)
    rw [Real.sin_sub_pi] at hsin_nn
    have hsin_pos : 0 < Real.sin (ω₀ * τ₁) := by
      rw [htrig₁.2]; exact div_pos hN₂_pos hQ_pos
    linarith
  have hθ_eq : ω₀ * τ₁ = ω₀ * τ₀ :=
    Real.strictAntiOn_cos.injOn hθ₁_Icc hθ₀_Icc (htrig₁.1.trans hcos_τ.symm)
  have hτ_eq : τ₁ = τ₀ := mul_left_cancel₀ hω₀_pos.ne' hθ_eq
  rw [hτ_eq] at hbranch
  exact ⟨ω₀, hω₀_Ioo, τ₀, hτ₀_Ioo, hchar_τ₀, ε₀, hε₀, C, hC, hbranch⟩

end Papers.arxiv_2103_02719

end
