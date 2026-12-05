module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/


public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall
public import Papers.arxiv_2102_06485.LinearEvolutionRegularity

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fully Discrete Space-Time Convergence of the Newmark-$\beta$ Peridynamic Scheme

This module formalizes Section 3.1 fully discrete space-time convergence (Lemma 4
`\label{lm:normsigmas}` and Theorem 2 `\label{th:tconv}`) together with the concrete
two-dimensional joint non-vacuity witness on $[0, 1]^2$ from Luciano Lopez and Sabrina Francesca
Pellegrino, *"A space-time discretization of a nonlinear peridynamic model on a 2D lamina"*
(`arXiv:2102.06485v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.06485».lemma4_projection_error_L2`,
  `Papers.«arxiv-2102.06485».lemma4_projection_error_H2`:
  Lemma 4 (`\label{lm:normsigmas}`) discrete Newmark energy Grönwall estimate for
  $\sigma_s = u_s^N - P_N u(t_s)$ in $L^2(V)$ and $H^2_p(V)$ for $\beta \in [1/4, 1/2]$.
* `Papers.«arxiv-2102.06485».exists_not_theorem2_H2_of_H2_data`,
  `Papers.«arxiv-2102.06485».theorem2_fullyDiscrete_convergence_L2`,
  `Papers.«arxiv-2102.06485».theorem2_fullyDiscrete_convergence_H2`:
  high-frequency counterexample showing $H^2_p(V)$ convergence requires $H^4_p(V)$ initial data,
  paired with repaired Theorem 2 (`\label{th:tconv}`) $O((\Delta x)^2 + (\Delta t)^2)$ convergence
  in $L^2(V)$ for $H^2_p(V)$ data and in $H^2_p(V)$ for $H^4_p(V)$ data.
* `Papers.«arxiv-2102.06485».joint_nonvacuity_witness_2d`:
  simultaneous non-degenerate 2D witness on $[0, 1]^2$ with $\delta = 1/5$, $r = 3$, $\beta = 1/4$,
  $\Delta t = 1/10$, $N = 4$, and $u_0(x) = \cos(2\pi x_1)$.

## Source correspondence

* `arXiv:2102.06485v1`, Section 3.1 (`\label{sec:time-conv}`, lines 680--858):
  * `\label{lm:normsigmas}` (`\eqref{eq:normsigmas}`): `lemma4_projection_error_L2`,
    `lemma4_projection_error_H2`.
  * `\label{th:tconv}` (`\eqref{eq:tdifference}`): `exists_not_theorem2_H2_of_H2_data`,
    `theorem2_fullyDiscrete_convergence_L2`, `theorem2_fullyDiscrete_convergence_H2`.
* `arXiv:2102.06485v1`, Section 4.1 (`\label{sec:validation}`, lines 959--962):
  * Concrete 2D lamina benchmark parameters: `joint_nonvacuity_witness_2d`.

## Formalization Notes

* In Theorem 2 (`\label{th:tconv}`, `\eqref{eq:tdifference}`), obtaining $O((\Delta x)^2)$ spatial
  projection error in $H^2_p(V)$ via Lemma 1 (`\label{lm:rhostima}`) requires
  $u_0, v_0 \in H^4_p(V)$ rather than $u_0, v_0 \in H^2_p(V)$ alone
  (`exists_not_theorem2_H2_of_H2_data`); for $u_0, v_0 \in H^2_p(V)$, the
  $O((\Delta x)^2 + (\Delta t)^2)$ estimate holds in $L^2(V)$
  (`theorem2_fullyDiscrete_convergence_L2`), while for $u_0, v_0 \in H^4_p(V)$ it holds in
  $H^2_p(V)$ (`theorem2_fullyDiscrete_convergence_H2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff InnerProductSpace Real

namespace Papers.arxiv_2102_06485

/-! ### Part 3. Lemma 4 (`\label{lm:normsigmas}`) — Discrete Energy Grönwall Estimate -/

section Lemma4ProjectionError

private theorem inner_mul_two_add_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {dt T Φ : ℝ} (hdt : 0 < dt) (hdtT : dt ≤ T)
    (ψ σ : E) (hψ : ‖ψ‖ ^ 2 ≤ Φ) (hσ : ‖σ‖ ^ 2 ≤ Φ) :
    ⟪ψ, (2 : ℝ) • σ + dt • ψ⟫_ℝ ≤ (2 + T) * Φ := by
  have h1 : ⟪ψ, (2 : ℝ) • σ + dt • ψ⟫_ℝ ≤ ‖ψ‖ * (2 * ‖σ‖ + dt * ‖ψ‖) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos two_pos, abs_of_pos hdt]
  have h2ab : 2 * (‖ψ‖ * ‖σ‖) ≤ ‖ψ‖ ^ 2 + ‖σ‖ ^ 2 := by nlinarith [sq_nonneg (‖ψ‖ - ‖σ‖)]
  have hdt_sq : dt * ‖ψ‖ ^ 2 ≤ T * Φ :=
    mul_le_mul hdtT hψ (sq_nonneg _) (le_trans hdt.le hdtT)
  exact h1.trans (by nlinarith)

private theorem inner_add_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R ψ₁ ψ₀ : E) {B Φ₁ Φ₀ : ℝ} (hR : ‖R‖ ≤ B) (hψ₁ : ‖ψ₁‖ ^ 2 ≤ Φ₁) (hψ₀ : ‖ψ₀‖ ^ 2 ≤ Φ₀) :
    ⟪R, ψ₁ + ψ₀⟫_ℝ ≤ B ^ 2 + (1 / 2) * Φ₁ + (1 / 2) * Φ₀ := by
  have h1 := (real_inner_le_norm R (ψ₁ + ψ₀)).trans
    (mul_le_mul_of_nonneg_left (norm_add_le ψ₁ ψ₀) (norm_nonneg R))
  nlinarith [norm_nonneg R, norm_nonneg ψ₁, norm_nonneg ψ₀,
    sq_nonneg (‖R‖ - ‖ψ₁‖), sq_nonneg (‖R‖ - ‖ψ₀‖)]

private theorem norm_newmarkResolventCLM_le {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) (m N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (dt : ℝ)
    (u : PeriodicSobolev 2 L m) :
    ‖newmarkResolventCLM C hInt hNonneg m N hβ dt u‖ ≤ ‖u‖ := by
  have hsq : ‖newmarkResolventCLM C hInt hNonneg m N hβ dt u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [torusCosCoeff_newmarkResolventCLM, torusSinCoeff_newmarkResolventCLM]
    have hsym : newmarkResolventSymbol L C N β dt k ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_newmarkResolventSymbol_le_one hInt hNonneg N hβ dt k)
    have hw : 0 ≤ L ^ 2 * (1 + periodicFreqSq L k) ^ m :=
      mul_nonneg (pow_nonneg hL.out.le 2) (one_add_periodicFreqSq_pow_pos L m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    calc L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            ((newmarkResolventSymbol L C N β dt k * torusCosCoeff u.val k) ^ 2 +
              (newmarkResolventSymbol L C N β dt k * torusSinCoeff u.val k) ^ 2)
        = newmarkResolventSymbol L C N β dt k ^ 2 *
            (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
      _ ≤ 1 * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
            mul_le_mul_of_nonneg_right hsym (mul_nonneg hw hcs)
      _ = L ^ 2 * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := one_mul _
  nlinarith [norm_nonneg (newmarkResolventCLM C hInt hNonneg m N hβ dt u), norm_nonneg u]

private theorem norm_add_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) :
    ‖x + c • y‖ ^ 2 - ‖x‖ ^ 2 = c * ⟪y, (2 : ℝ) • x + c • y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, two_smul,
    inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm y x, real_inner_comm (c • y) y]
  ring

private theorem newmarkDiscreteEnergy_sub_of_forced_trinomial {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (m N : ℕ) {β dt : ℝ} (hdt : dt ≠ 0) (σ₀ σ₁ σ₂ R : PeriodicSobolev 2 L m)
    (htri : ((dt ^ 2)⁻¹) • (σ₂ - (2 : ℝ) • σ₁ + σ₀) =
      β • discretePeridynamicCLM C hInt m N σ₂ +
        (1 - 2 * β) • discretePeridynamicCLM C hInt m N σ₁ +
        β • discretePeridynamicCLM C hInt m N σ₀ + R) :
    newmarkDiscreteEnergy C hInt m N β dt σ₁ σ₂ -
        newmarkDiscreteEnergy C hInt m N β dt σ₀ σ₁ =
      dt * ⟪R, dt⁻¹ • (σ₂ - σ₁) + dt⁻¹ • (σ₁ - σ₀)⟫_ℝ := by
  let L_N := discretePeridynamicCLM C hInt m N
  let ψ₁ := dt⁻¹ • (σ₂ - σ₁)
  let ψ₀ := dt⁻¹ • (σ₁ - σ₀)
  let w₁ := (1 / 2 : ℝ) • (σ₂ + σ₁)
  let w₀ := (1 / 2 : ℝ) • (σ₁ + σ₀)
  have hpsi_sub : dt⁻¹ • (ψ₁ - ψ₀) = ((dt ^ 2)⁻¹) • (σ₂ - (2 : ℝ) • σ₁ + σ₀) := by
    dsimp only [ψ₁, ψ₀]; rw [← smul_sub, smul_smul, show dt⁻¹ * dt⁻¹ = (dt ^ 2)⁻¹ by ring]
    congr 1; rw [two_smul]; abel
  have hpsi_add : ψ₁ + ψ₀ = (2 * dt⁻¹) • (w₁ - w₀) := by
    dsimp only [ψ₁, ψ₀, w₁, w₀]
    rw [← smul_add, ← smul_sub, smul_smul, show (2 * dt⁻¹) * (1 / 2 : ℝ) = dt⁻¹ by ring]
    congr 1; abel
  have hcombo : β • σ₂ + (1 - 2 * β) • σ₁ + β • σ₀ =
      (1 / 2 : ℝ) • (w₁ + w₀) + ((β - 1 / 4) * dt) • (ψ₁ - ψ₀) := by
    dsimp only [w₁, w₀, ψ₁, ψ₀]
    rw [← smul_add, ← smul_sub, smul_smul, smul_smul,
      show ((β - 1 / 4) * dt) * dt⁻¹ = β - 1 / 4 by field_simp [hdt]]
    module
  have hrhs : β • L_N σ₂ + (1 - 2 * β) • L_N σ₁ + β • L_N σ₀ =
      (1 / 2 : ℝ) • (L_N w₁ + L_N w₀) + ((β - 1 / 4) * dt) • (L_N ψ₁ - L_N ψ₀) := by
    have hlin : L_N (β • σ₂ + (1 - 2 * β) • σ₁ + β • σ₀) =
        β • L_N σ₂ + (1 - 2 * β) • L_N σ₁ + β • L_N σ₀ := by simp only [map_add, map_smul]
    rw [← hlin, hcombo, map_add, map_smul, map_smul, map_add, map_sub]
  have hinner_eq : ⟪dt⁻¹ • (ψ₁ - ψ₀), ψ₁ + ψ₀⟫_ℝ =
      ⟪(1 / 2 : ℝ) • (L_N w₁ + L_N w₀) + ((β - 1 / 4) * dt) • (L_N ψ₁ - L_N ψ₀) + R,
        ψ₁ + ψ₀⟫_ℝ := by rw [hpsi_sub, htri, hrhs]
  have hlhs_eval : ⟪dt⁻¹ • (ψ₁ - ψ₀), ψ₁ + ψ₀⟫_ℝ = dt⁻¹ * (‖ψ₁‖ ^ 2 - ‖ψ₀‖ ^ 2) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ψ₀ ψ₁]; ring
  have hw_symm : ⟪L_N w₀, w₁⟫_ℝ = ⟪L_N w₁, w₀⟫_ℝ := by
    rw [inner_discretePeridynamicCLM_symm, real_inner_comm]
  have hpsi_symm : ⟪L_N ψ₀, ψ₁⟫_ℝ = ⟪L_N ψ₁, ψ₀⟫_ℝ := by
    rw [inner_discretePeridynamicCLM_symm, real_inner_comm]
  have hrhs1_eval : ⟪(1 / 2 : ℝ) • (L_N w₁ + L_N w₀), ψ₁ + ψ₀⟫_ℝ =
      dt⁻¹ * (⟪L_N w₁, w₁⟫_ℝ - ⟪L_N w₀, w₀⟫_ℝ) := by
    rw [hpsi_add, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_add_left, inner_sub_right, inner_sub_right, hw_symm]; ring
  have hrhs2_eval : ⟪((β - 1 / 4) * dt) • (L_N ψ₁ - L_N ψ₀), ψ₁ + ψ₀⟫_ℝ =
      ((β - 1 / 4) * dt) * (⟪L_N ψ₁, ψ₁⟫_ℝ - ⟪L_N ψ₀, ψ₀⟫_ℝ) := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_sub_left, inner_sub_left,
      hpsi_symm]; ring
  rw [hlhs_eval, inner_add_left, inner_add_left, hrhs1_eval, hrhs2_eval] at hinner_eq
  have hmul := congrArg (fun x : ℝ ↦ dt * x) hinner_eq
  rw [show dt * (dt⁻¹ * (‖ψ₁‖ ^ 2 - ‖ψ₀‖ ^ 2)) = ‖ψ₁‖ ^ 2 - ‖ψ₀‖ ^ 2 by field_simp [hdt],
    mul_add, mul_add,
    show dt * (dt⁻¹ * (⟪L_N w₁, w₁⟫_ℝ - ⟪L_N w₀, w₀⟫_ℝ)) =
      ⟪L_N w₁, w₁⟫_ℝ - ⟪L_N w₀, w₀⟫_ℝ by field_simp [hdt],
    show dt * (((β - 1 / 4) * dt) * (⟪L_N ψ₁, ψ₁⟫_ℝ - ⟪L_N ψ₀, ψ₀⟫_ℝ)) =
      (β - 1 / 4) * dt ^ 2 * (⟪L_N ψ₁, ψ₁⟫_ℝ - ⟪L_N ψ₀, ψ₀⟫_ℝ) by ring] at hmul
  rw [newmarkDiscreteEnergy_def, newmarkDiscreteEnergy_def]
  change ‖ψ₁‖ ^ 2 - ⟪L_N w₁, w₁⟫_ℝ - (β - 1 / 4) * dt ^ 2 * ⟪L_N ψ₁, ψ₁⟫_ℝ -
    (‖ψ₀‖ ^ 2 - ⟪L_N w₀, w₀⟫_ℝ - (β - 1 / 4) * dt ^ 2 * ⟪L_N ψ₀, ψ₀⟫_ℝ) = dt * ⟪R, ψ₁ + ψ₀⟫_ℝ
  linarith

private theorem gronwall_quadratic_step_bound {T dt C_Φ0 C_R : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hdt1 : dt < 1) (hC_Φ0 : 0 ≤ C_Φ0) (_hC_R : 0 ≤ C_R)
    {Φ : ℕ → ℝ} (hΦ_nn : ∀ j, 0 ≤ Φ j) (hΦ0 : Φ 0 ≤ C_Φ0 * dt ^ 4)
    {k : ℕ} (hkT : ((k + 2 : ℕ) : ℝ) * dt ≤ T)
    (hstep : ∀ j ≤ k,
      Φ (j + 1) - Φ j ≤ dt * ((C_R * dt ^ 2) ^ 2 + (1 / 2) * Φ (j + 1) + (5 / 2 + T) * Φ j)) :
    Φ (k + 1) ≤ (C_Φ0 + C_R ^ 2 / (3 + T)) * Real.exp (2 * (3 + T) * T) * dt ^ 4 := by
  let A : ℝ := 2 * (3 + T)
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * dt := by linarith
  have hstep_Φ : ∀ j ≤ k, Φ (j + 1) ≤ (1 + A * dt) * Φ j + (2 * (C_R * dt ^ 2) ^ 2) * dt := by
    intro j hj
    have hdiv_step : Φ (j + 1) ≤
        ((1 + (5 / 2 + T) * dt) * Φ j + (C_R * dt ^ 2) ^ 2 * dt) / (1 - (1 / 2 : ℝ) * dt) := by
      rw [le_div_iff₀ hdenom_pos, mul_comm]; linarith [hstep j hj]
    have hcoeff_le : (1 + (5 / 2 + T) * dt) / (1 - (1 / 2 : ℝ) * dt) ≤ 1 + A * dt := by
      rw [div_le_iff₀ hdenom_pos]
      have hdiff_nn : 0 ≤ (3 + T) * dt * (1 - dt) := by positivity
      have hid : (1 + A * dt) * (1 - (1 / 2 : ℝ) * dt) - (1 + (5 / 2 + T) * dt) =
          (3 + T) * dt * (1 - dt) := by dsimp only [A]; ring
      linarith
    have hrem_le : ((C_R * dt ^ 2) ^ 2 * dt) / (1 - (1 / 2 : ℝ) * dt) ≤
        (2 * (C_R * dt ^ 2) ^ 2) * dt := by
      rw [div_le_iff₀ hdenom_pos]
      have hnn : 0 ≤ (C_R * dt ^ 2) ^ 2 * dt * (1 - dt) := by positivity
      have hid : (2 * (C_R * dt ^ 2) ^ 2) * dt * (1 - (1 / 2 : ℝ) * dt) -
          (C_R * dt ^ 2) ^ 2 * dt = (C_R * dt ^ 2) ^ 2 * dt * (1 - dt) := by ring
      linarith
    calc Φ (j + 1)
        ≤ ((1 + (5 / 2 + T) * dt) * Φ j + (C_R * dt ^ 2) ^ 2 * dt) / (1 - (1 / 2 : ℝ) * dt) :=
            hdiv_step
      _ = ((1 + (5 / 2 + T) * dt) / (1 - (1 / 2 : ℝ) * dt)) * Φ j +
            ((C_R * dt ^ 2) ^ 2 * dt) / (1 - (1 / 2 : ℝ) * dt) := by ring
      _ ≤ (1 + A * dt) * Φ j + (2 * (C_R * dt ^ 2) ^ 2) * dt :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff_le (hΦ_nn j)) hrem_le
  let B_rem : ℝ := 2 * (C_R * dt ^ 2) ^ 2
  let z : ℕ → ℝ := fun j ↦ Φ j + B_rem / A
  let α : ℝ := A / (1 + A * dt)
  have h1Adt : 0 < 1 + A * dt := by positivity
  have hz_bound := le_mul_inv_pow_of_step_le (dt := dt) (α := α) (z := z) (k := k + 1)
    (by dsimp only [α]; rw [← mul_div_assoc, div_lt_one h1Adt]; linarith) fun n hn ↦ by
      obtain ⟨hn1, hnk1⟩ := Finset.mem_Icc.1 hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [show 1 - dt * α = (1 + A * dt)⁻¹ by dsimp only [α]; field_simp [h1Adt.ne']; ring,
        Nat.add_sub_cancel, inv_mul_le_iff₀ h1Adt]
      dsimp only [z]
      have hst := hstep_Φ j (by omega)
      have hBA : (1 + A * dt) * (B_rem / A) = B_rem / A + B_rem * dt := by field_simp [hA_pos.ne']
      linarith
  rw [show (1 - dt * α)⁻¹ = 1 + A * dt by dsimp only [α]; field_simp [h1Adt.ne']; ring] at hz_bound
  have hpow_exp : (1 + A * dt) ^ (k + 1) ≤ Real.exp (A * T) := by
    have hk1T : A * (((k + 1 : ℕ) : ℝ) * dt) ≤ A * T :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ (k + 1)) hdt.le).trans hkT) hA_pos.le
    calc (1 + A * dt) ^ (k + 1)
        ≤ Real.exp (A * dt) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (A * dt)]) _
      _ = Real.exp (A * (((k + 1 : ℕ) : ℝ) * dt)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (A * T) := Real.exp_le_exp.2 hk1T
  have hrem_eq : B_rem / A = (C_R ^ 2 / (3 + T)) * dt ^ 4 := by
    dsimp only [B_rem, A]
    have h1 : 3 + T ≠ 0 := by linarith
    have h2 : 2 * (3 + T) ≠ 0 := by linarith
    field_simp [h1, h2]
  have hz0 : z 0 ≤ (C_Φ0 + C_R ^ 2 / (3 + T)) * dt ^ 4 := by
    dsimp only [z]; rw [hrem_eq]; linarith
  have hBA_nn : 0 ≤ B_rem / A := by positivity
  calc Φ (k + 1)
      ≤ z (k + 1) := by dsimp [z]; linarith
    _ ≤ z 0 * (1 + A * dt) ^ (k + 1) := hz_bound
    _ ≤ ((C_Φ0 + C_R ^ 2 / (3 + T)) * dt ^ 4) * Real.exp (A * T) :=
          mul_le_mul hz0 hpow_exp (pow_nonneg (by positivity) _) (by positivity)
    _ = (C_Φ0 + C_R ^ 2 / (3 + T)) * Real.exp (2 * (3 + T) * T) * dt ^ 4 := by
          dsimp only [A]; ring

private theorem norm_le_of_isNewmarkPeridynamicSeq_one_le_dt {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {N : ℕ} {β dt : ℝ} (hdt1 : 1 ≤ dt) (hdtT : dt ≤ T)
    (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    (u₀ v₀ : PeriodicSobolev 2 L 2) {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2}
    (hseq : IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq)
    (huSeq0 : uSeq 0 = projSNSobolev N u₀) (hvSeq0 : vSeq 0 = projSNSobolev N v₀)
    {s : ℕ} (hsT : (s : ℝ) * dt ≤ T) :
    let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
    let U₁ : ℝ := ‖u₀‖ + T * ‖v₀‖ + T ^ 2 * (1 / 2 - β) * (2 * γ) * ‖u₀‖
    let Ψ₀ : ℝ := ‖v₀‖ + T * ((1 / 2 - β) * (2 * γ) * ‖u₀‖ + β * (2 * γ) * U₁)
    let E_max : ℝ := Ψ₀ ^ 2 + (2 * γ) * ((1 / 2) * (U₁ + ‖u₀‖)) ^ 2 +
      (β - 1 / 4) * T ^ 2 * ((2 * γ) * Ψ₀ ^ 2)
    ‖uSeq s‖ ≤ ‖u₀‖ + Real.sqrt E_max * T := by
  intro γ U₁ Ψ₀ E_max
  have hdt : 0 < dt := lt_of_lt_of_le zero_lt_one hdt1
  have hβ0 : 0 ≤ β := by linarith
  have h12β : 0 ≤ 1 / 2 - β := by linarith
  have hγ_nn : 0 ≤ γ := integral_nonneg fun _ ↦ abs_nonneg _
  have hγ_eq : γ = ∫ z, C z ∂(periodicBoxMeasure 2 L) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ abs_of_nonneg (hNonneg z))
  let L_N := discretePeridynamicCLM C hInt 2 N
  have h0 := ((isNewmarkPeridynamicSeq_iff C hInt 2 N β dt uSeq vSeq).1 hseq 0).1
  have hu0_n : ‖uSeq 0‖ ≤ ‖u₀‖ := by rw [huSeq0]; exact norm_projSNSobolev_le N u₀
  have hv0_n : ‖vSeq 0‖ ≤ ‖v₀‖ := by rw [hvSeq0]; exact norm_projSNSobolev_le N v₀
  have hLN0 : ‖L_N (uSeq 0)‖ ≤ (2 * γ) * ‖u₀‖ :=
    (norm_discretePeridynamicCLM_le hInt 2 N _).trans
      (mul_le_mul_of_nonneg_left hu0_n (by positivity))
  have hu1_n : ‖uSeq 1‖ ≤ U₁ := by
    have hres : (ContinuousLinearMap.id ℝ (PeriodicSobolev 2 L 2) - (β * dt ^ 2) • L_N)
        (uSeq 1) = uSeq 0 + dt • vSeq 0 + (dt ^ 2 * (1 / 2 - β)) • L_N (uSeq 0) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]; conv_lhs => lhs; rw [h0]
      simp only [smul_add, smul_smul, mul_comm (dt ^ 2) β]; abel
    rw [show uSeq 1 = newmarkResolventCLM C hInt hNonneg 2 N hβ0 dt
      (uSeq 0 + dt • vSeq 0 + (dt ^ 2 * (1 / 2 - β)) • L_N (uSeq 0)) by
      rw [← hres, newmarkResolventCLM_sub_smul_apply]]
    calc ‖newmarkResolventCLM C hInt hNonneg 2 N hβ0 dt _‖
        ≤ ‖uSeq 0‖ + ‖dt • vSeq 0‖ + ‖(dt ^ 2 * (1 / 2 - β)) • L_N (uSeq 0)‖ :=
            (norm_newmarkResolventCLM_le C hInt hNonneg 2 N hβ0 dt _).trans
              ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
      _ ≤ ‖u₀‖ + T * ‖v₀‖ + T ^ 2 * (1 / 2 - β) * ((2 * γ) * ‖u₀‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdt,
              abs_of_nonneg (mul_nonneg (sq_nonneg dt) h12β)]
            exact add_le_add
              (add_le_add hu0_n (mul_le_mul hdtT hv0_n (norm_nonneg _) (by linarith)))
              (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdt.le hdtT 2) h12β) hLN0
                (norm_nonneg _) (by positivity))
      _ = U₁ := by dsimp only [U₁]; ring
  have hψ0_n : ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ≤ Ψ₀ := by
    have hdiff : uSeq 1 - uSeq 0 = dt • vSeq 0 +
        (dt ^ 2) • ((1 / 2 - β) • L_N (uSeq 0) + β • L_N (uSeq 1)) := by
      conv_lhs => lhs; rw [show uSeq 1 = uSeq (0 + 1) from rfl, h0]
      rw [add_assoc]; exact add_sub_cancel_left (uSeq 0) _
    rw [show dt⁻¹ • (uSeq 1 - uSeq 0) = vSeq 0 +
      dt • ((1 / 2 - β) • L_N (uSeq 0) + β • L_N (uSeq 1)) by
      rw [hdiff, smul_add, smul_smul, inv_mul_cancel₀ hdt.ne', one_smul, smul_smul,
        show dt⁻¹ * dt ^ 2 = dt by field_simp [hdt.ne']]]
    have hLN1 : ‖L_N (uSeq 1)‖ ≤ (2 * γ) * U₁ :=
      (norm_discretePeridynamicCLM_le hInt 2 N _).trans
        (mul_le_mul_of_nonneg_left hu1_n (by positivity))
    calc ‖vSeq 0 + dt • ((1 / 2 - β) • L_N (uSeq 0) + β • L_N (uSeq 1))‖
        ≤ ‖vSeq 0‖ + dt * (‖(1 / 2 - β) • L_N (uSeq 0)‖ + ‖β • L_N (uSeq 1)‖) := by
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hdt.le
      _ ≤ ‖v₀‖ + T * ((1 / 2 - β) * ((2 * γ) * ‖u₀‖) + β * ((2 * γ) * U₁)) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h12β, abs_of_nonneg hβ0]
            exact add_le_add hv0_n (mul_le_mul hdtT
              (add_le_add (mul_le_mul_of_nonneg_left hLN0 h12β)
                (mul_le_mul_of_nonneg_left hLN1 hβ0))
              (by positivity) (by linarith))
      _ = Ψ₀ := by dsimp only [Ψ₀]; ring
  let E₀ := newmarkDiscreteEnergy C hInt 2 N β dt (uSeq 0) (uSeq 1)
  have hE₀_nn : 0 ≤ E₀ := newmarkDiscreteEnergy_nonneg hNonneg 2 N hβ_lo dt (uSeq 0) (uSeq 1)
  have hE₀_le : E₀ ≤ E_max := by
    have hw0_n : ‖(1 / 2 : ℝ) • (uSeq 1 + uSeq 0)‖ ≤ (1 / 2) * (U₁ + ‖u₀‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_add_le (uSeq 1) (uSeq 0)]
    have hw_inn : -⟪L_N ((1 / 2 : ℝ) • (uSeq 1 + uSeq 0)), (1 / 2 : ℝ) • (uSeq 1 + uSeq 0)⟫_ℝ ≤
        (2 * γ) * ‖(1 / 2 : ℝ) • (uSeq 1 + uSeq 0)‖ ^ 2 := by
      rw [← inner_neg_left, hγ_eq]
      exact (inner_neg_discretePeridynamicCLM_bounds hInt hNonneg 2 N _).2
    have hψ_inn : -⟪L_N (dt⁻¹ • (uSeq 1 - uSeq 0)), dt⁻¹ • (uSeq 1 - uSeq 0)⟫_ℝ ≤
        (2 * γ) * ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ^ 2 := by
      rw [← inner_neg_left, hγ_eq]
      exact (inner_neg_discretePeridynamicCLM_bounds hInt hNonneg 2 N _).2
    have hβ_diff : 0 ≤ (β - 1 / 4) * dt ^ 2 := mul_nonneg (by linarith) (sq_nonneg dt)
    have hdt_sq : dt ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hdt.le hdtT 2
    have hβ_sub : 0 ≤ β - 1 / 4 := by linarith
    dsimp only [E₀, E_max]; rw [newmarkDiscreteEnergy_def]
    have h2 : -((β - 1 / 4) * dt ^ 2 *
        ⟪L_N (dt⁻¹ • (uSeq 1 - uSeq 0)), dt⁻¹ • (uSeq 1 - uSeq 0)⟫_ℝ) ≤
        (β - 1 / 4) * dt ^ 2 * ((2 * γ) * ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ^ 2) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hψ_inn hβ_diff
    calc ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ^ 2 -
            ⟪L_N ((1 / 2 : ℝ) • (uSeq 1 + uSeq 0)), (1 / 2 : ℝ) • (uSeq 1 + uSeq 0)⟫_ℝ -
            (β - 1 / 4) * dt ^ 2 *
              ⟪L_N (dt⁻¹ • (uSeq 1 - uSeq 0)), dt⁻¹ • (uSeq 1 - uSeq 0)⟫_ℝ
        ≤ ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ^ 2 +
            (2 * γ) * ‖(1 / 2 : ℝ) • (uSeq 1 + uSeq 0)‖ ^ 2 +
            (β - 1 / 4) * dt ^ 2 * ((2 * γ) * ‖dt⁻¹ • (uSeq 1 - uSeq 0)‖ ^ 2) := by linarith
      _ ≤ Ψ₀ ^ 2 + (2 * γ) * ((1 / 2) * (U₁ + ‖u₀‖)) ^ 2 +
            (β - 1 / 4) * T ^ 2 * ((2 * γ) * Ψ₀ ^ 2) := by gcongr
  have hstep (j : ℕ) : ‖uSeq (j + 1) - uSeq j‖ ≤ Real.sqrt E_max * dt := by
    have hsq : ‖dt⁻¹ • (uSeq (j + 1) - uSeq j)‖ ^ 2 ≤ E₀ := by
      dsimp only [E₀]; rw [← newmarkDiscreteEnergy_eq_zero hdt.ne' hseq j]
      exact norm_sub_div_dt_sq_le_newmarkDiscreteEnergy hNonneg 2 N hβ_lo dt (uSeq j) (uSeq (j + 1))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hdt), mul_pow] at hsq
    have hsq' : ‖uSeq (j + 1) - uSeq j‖ ^ 2 ≤ (Real.sqrt E_max * dt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hE₀_nn.trans hE₀_le)]
      calc ‖uSeq (j + 1) - uSeq j‖ ^ 2
          = ((dt⁻¹) ^ 2 * ‖uSeq (j + 1) - uSeq j‖ ^ 2) * dt ^ 2 := by field_simp [hdt.ne']
        _ ≤ E₀ * dt ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg dt)
        _ ≤ E_max * dt ^ 2 := mul_le_mul_of_nonneg_right hE₀_le (sq_nonneg dt)
    nlinarith [norm_nonneg (uSeq (j + 1) - uSeq j), mul_nonneg (Real.sqrt_nonneg E_max) hdt.le]
  have hind (j : ℕ) : ‖uSeq j‖ ≤ ‖u₀‖ + Real.sqrt E_max * ((j : ℝ) * dt) := by
    induction j with
    | zero => simp [hu0_n]
    | succ j ih =>
      calc ‖uSeq (j + 1)‖
          ≤ ‖uSeq j‖ + ‖uSeq (j + 1) - uSeq j‖ := by
              simpa [add_sub_cancel] using norm_add_le (uSeq j) (uSeq (j + 1) - uSeq j)
        _ ≤ (‖u₀‖ + Real.sqrt E_max * ((j : ℝ) * dt)) + Real.sqrt E_max * dt :=
              add_le_add ih (hstep j)
        _ = ‖u₀‖ + Real.sqrt E_max * (((j + 1 : ℕ) : ℝ) * dt) := by push_cast; ring
  exact (hind s).trans (add_le_add_right (mul_le_mul_of_nonneg_left hsT (Real.sqrt_nonneg _)) _)

/-- **Lemma 4 (`\label{lm:normsigmas}`) in $H^2_p(V)$ from $H^2_p(V)$ initial data**:
for `1 / 4 ≤ β ≤ 1 / 2`, `0 < dt`, and `u₀, v₀ ∈ PeriodicSobolev 2 L 2`, there exists `M > 0`
independent of `N ≥ 1` and `dt > 0` such that for every `s : ℕ` with `(s : ℝ) * dt ≤ T`,
`‖uSeq s - projSNSobolev N (u ((s : ℝ) * dt))‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2)`. -/
theorem lemma4_projection_error_H2_of_H2_data {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖uSeq s - projSNSobolev N (u ((s : ℝ) * dt))‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) := by
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨M₃, hM₃_pos, hlem3⟩ := lemma3_oneStep_projection_error hInt hNonneg hβ0 hβ_hi hu
  obtain ⟨hu_c4, -, -⟩ := contDiffOn_four_of_isLinearPeridynamicEvolution hu
  have hbd := norm_bound_of_isLinearPeridynamicEvolution hu
  rw [isLinearPeridynamicEvolution_def] at hu
  rcases hu with ⟨hT, -, hu0, hv0, hu_pde⟩
  let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  have hγ_nn : 0 ≤ γ := integral_nonneg fun _ ↦ abs_nonneg _
  have hγ_eq : γ = ∫ z, C z ∂(periodicBoxMeasure 2 L) :=
    integral_congr_ae (Eventually.of_forall fun z ↦ abs_of_nonneg (hNonneg z))
  let B₀ : ℝ := (‖u₀‖ + ‖v₀‖) * Real.exp ((1 + 2 * γ) * T)
  let C₄ : ℝ := (2 * γ) ^ 2 * B₀
  let C_R : ℝ := (1 / 3 + 2 * β) * C₄
  let C_init : ℝ := M₃ * (‖u₀‖ + ‖v₀‖)
  let C_Φ0 : ℝ := C_init ^ 2 * (1 + γ / 2 * T ^ 2 + (β - 1 / 4) * (2 * γ))
  let B_grid : ℝ := (1 + T) * Real.sqrt ((C_Φ0 + C_R ^ 2 / (3 + T)) * Real.exp (2 * (3 + T) * T))
  let U₁ : ℝ := ‖u₀‖ + T * ‖v₀‖ + T ^ 2 * (1 / 2 - β) * (2 * γ) * ‖u₀‖
  let Ψ₀ : ℝ := ‖v₀‖ + T * ((1 / 2 - β) * (2 * γ) * ‖u₀‖ + β * (2 * γ) * U₁)
  let E_max : ℝ := Ψ₀ ^ 2 + (2 * γ) * ((1 / 2) * (U₁ + ‖u₀‖)) ^ 2 +
    (β - 1 / 4) * T ^ 2 * ((2 * γ) * Ψ₀ ^ 2)
  let B_large : ℝ := ‖u₀‖ + Real.sqrt E_max * T + B₀
  let M : ℝ := max (B_grid + 1) (max (C_init * T + 1) (B_large + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M, hM_pos, fun {N} hN {dt} hdt {uSeq vSeq} hseq huSeq0 hvSeq0 s hsT ↦ ?_⟩
  let P_N := projSNSobolev (d := 2) (L := L) (m := 2) N
  let L_N := discretePeridynamicCLM C hInt 2 N
  let σ : ℕ → PeriodicSobolev 2 L 2 := fun k ↦ uSeq k - P_N (u ((k : ℝ) * dt))
  have hσ0 : σ 0 = 0 := by simp [σ, P_N, huSeq0, hu0]
  rcases s with _ | s1
  · simp only [CharP.cast_eq_zero, zero_mul, huSeq0, hu0, sub_self, norm_zero]
    positivity
  rcases s1 with _ | k
  · have hdtT : dt ≤ T := by simpa using hsT
    have hM_ge : C_init * T ≤ M :=
      (le_add_of_nonneg_right zero_le_one).trans ((le_max_left _ _).trans (le_max_right _ _))
    calc ‖uSeq 1 - P_N (u ((1 : ℕ) * dt))‖
        = ‖uSeq 1 - P_N (u dt)‖ := by simp
      _ ≤ M₃ * dt ^ 3 * (‖u₀‖ + ‖v₀‖) := (hlem3 hN hdt hdtT hseq huSeq0 hvSeq0).1
      _ = (C_init * dt) * dt ^ 2 := by dsimp only [C_init]; ring
      _ ≤ (C_init * T) * dt ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdtT (by positivity))
              (sq_nonneg dt)
      _ ≤ M * dt ^ 2 := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg dt)
      _ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hM_pos.le
  have hdtT : dt ≤ T := by
    have hk2 : (2 : ℝ) * dt ≤ ((k + 2 : ℕ) : ℝ) * dt := by push_cast; nlinarith
    linarith
  by_cases hdt1 : 1 ≤ dt
  · have huSeq_bd := norm_le_of_isNewmarkPeridynamicSeq_one_le_dt hInt hNonneg hdt1 hdtT
      hβ_lo hβ_hi u₀ v₀ hseq huSeq0 hvSeq0 hsT
    have hu_bd : ‖P_N (u (((k + 2 : ℕ) : ℝ) * dt))‖ ≤ B₀ :=
      (norm_projSNSobolev_le N _).trans (hbd _ ⟨by positivity, hsT⟩).1
    have hM_ge : B_large ≤ M :=
      (le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖uSeq (k + 2) - P_N (u (((k + 2 : ℕ) : ℝ) * dt))‖
        ≤ ‖uSeq (k + 2)‖ + ‖P_N (u (((k + 2 : ℕ) : ℝ) * dt))‖ := norm_sub_le _ _
      _ ≤ B_large := by dsimp only [B_large, U₁, Ψ₀, E_max]; linarith
      _ ≤ M * 1 := by linarith
      _ ≤ M * dt ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hdt1) hM_pos.le
      _ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hM_pos.le
  push Not at hdt1
  let E_err : ℕ → ℝ := fun j ↦ newmarkDiscreteEnergy C hInt 2 N β dt (σ j) (σ (j + 1))
  let Φ : ℕ → ℝ := fun j ↦ E_err j + ‖σ j‖ ^ 2
  have hE_nonneg (j : ℕ) : 0 ≤ E_err j :=
    newmarkDiscreteEnergy_nonneg hNonneg 2 N hβ_lo dt (σ j) (σ (j + 1))
  have hΦ_nonneg (j : ℕ) : 0 ≤ Φ j := add_nonneg (hE_nonneg j) (sq_nonneg _)
  have hψ_le_Φ (j : ℕ) : ‖dt⁻¹ • (σ (j + 1) - σ j)‖ ^ 2 ≤ Φ j :=
    (norm_sub_div_dt_sq_le_newmarkDiscreteEnergy hNonneg 2 N hβ_lo dt (σ j) (σ (j + 1))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hσ_le_Φ (j : ℕ) : ‖σ j‖ ^ 2 ≤ Φ j := le_add_of_nonneg_left (hE_nonneg j)
  have hσ1_norm : ‖σ 1‖ ≤ C_init * dt ^ 3 := by
    simpa [σ, P_N, C_init, mul_comm, mul_left_comm, mul_assoc] using
      (hlem3 hN hdt hdtT hseq huSeq0 hvSeq0).1
  have hψ0_err : ‖dt⁻¹ • (σ 1 - σ 0)‖ ≤ C_init * dt ^ 2 := by
    rw [hσ0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdt]
    exact (mul_le_mul_of_nonneg_left hσ1_norm (by positivity)).trans_eq (by field_simp [hdt.ne'])
  have hσ1_dt2 : ‖σ 1‖ ≤ (C_init * T) * dt ^ 2 := by
    calc ‖σ 1‖ ≤ C_init * dt ^ 3 := hσ1_norm
      _ = (C_init * dt) * dt ^ 2 := by ring
      _ ≤ (C_init * T) * dt ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdtT (by positivity))
              (sq_nonneg dt)
  have hΦ0_le : Φ 0 ≤ C_Φ0 * dt ^ 4 := by
    have hw0_norm : ‖(1 / 2 : ℝ) • (σ 1 + σ 0)‖ ≤ (1 / 2) * (C_init * T) * dt ^ 2 := by
      rw [hσ0, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hw0_inn : -⟪L_N ((1 / 2 : ℝ) • (σ 1 + σ 0)), (1 / 2 : ℝ) • (σ 1 + σ 0)⟫_ℝ ≤
        (2 * γ) * ‖(1 / 2 : ℝ) • (σ 1 + σ 0)‖ ^ 2 := by
      rw [← inner_neg_left, hγ_eq]
      exact (inner_neg_discretePeridynamicCLM_bounds hInt hNonneg 2 N _).2
    have hψ0_inn : -⟪L_N (dt⁻¹ • (σ 1 - σ 0)), dt⁻¹ • (σ 1 - σ 0)⟫_ℝ ≤
        (2 * γ) * ‖dt⁻¹ • (σ 1 - σ 0)‖ ^ 2 := by
      rw [← inner_neg_left, hγ_eq]
      exact (inner_neg_discretePeridynamicCLM_bounds hInt hNonneg 2 N _).2
    have hβ_diff : 0 ≤ (β - 1 / 4) * dt ^ 2 := mul_nonneg (by linarith) (sq_nonneg dt)
    have hdt_le1 : dt ^ 2 ≤ 1 := by nlinarith
    dsimp only [Φ, E_err]
    rw [newmarkDiscreteEnergy_def, hσ0, norm_zero]
    simp only [Nat.zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [hσ0, add_zero] at hw0_norm hw0_inn
    rw [hσ0] at hψ0_inn hψ0_err
    calc ‖dt⁻¹ • (σ 1 - 0)‖ ^ 2 -
            ⟪L_N ((1 / 2 : ℝ) • σ 1), (1 / 2 : ℝ) • σ 1⟫_ℝ -
            (β - 1 / 4) * dt ^ 2 * ⟪L_N (dt⁻¹ • (σ 1 - 0)), dt⁻¹ • (σ 1 - 0)⟫_ℝ
        ≤ ‖dt⁻¹ • (σ 1 - 0)‖ ^ 2 + (2 * γ) * ‖(1 / 2 : ℝ) • σ 1‖ ^ 2 +
            (β - 1 / 4) * dt ^ 2 * ((2 * γ) * ‖dt⁻¹ • (σ 1 - 0)‖ ^ 2) := by
          have h2 : -((β - 1 / 4) * dt ^ 2 * ⟪L_N (dt⁻¹ • (σ 1 - 0)), dt⁻¹ • (σ 1 - 0)⟫_ℝ) ≤
              (β - 1 / 4) * dt ^ 2 * ((2 * γ) * ‖dt⁻¹ • (σ 1 - 0)‖ ^ 2) := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hψ0_inn hβ_diff
          linarith
      _ ≤ (C_init * dt ^ 2) ^ 2 +
            (2 * γ) * ((1 / 2) * (C_init * T) * dt ^ 2) ^ 2 +
            (β - 1 / 4) * 1 * ((2 * γ) * (C_init * dt ^ 2) ^ 2) := by gcongr
      _ = C_Φ0 * dt ^ 4 := by dsimp only [C_Φ0]; ring
  have hstep_Φ : ∀ j ≤ k,
      Φ (j + 1) - Φ j ≤ dt * ((C_R * dt ^ 2) ^ 2 + (1 / 2) * Φ (j + 1) + (5 / 2 + T) * Φ j) := by
    intro j hj
    have hj2T : ((j + 2 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 2) hdt.le).trans hsT
    have ht_prev : 0 ≤ (j : ℝ) * dt := by positivity
    have ht_next : (j : ℝ) * dt + 2 * dt ≤ T := by
      rwa [show (j : ℝ) * dt + 2 * dt = ((j + 2 : ℕ) : ℝ) * dt by push_cast; ring]
    let R_j : PeriodicSobolev 2 L 2 :=
      P_N (iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + dt) -
        ((dt ^ 2)⁻¹) • (u ((j : ℝ) * dt + 2 * dt) - (2 : ℝ) • u ((j : ℝ) * dt + dt) +
          u ((j : ℝ) * dt))) +
      (β • P_N (iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + 2 * dt) -
        (2 : ℝ) • iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + dt) +
        iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt)))
    have hR_norm : ‖R_j‖ ≤ C_R * dt ^ 2 := by
      have h1 := norm_central_second_diff_remainder_le (f := u) (T := T)
        (t_prev := (j : ℝ) * dt) (dt := dt) (C₄ := C₄) ht_prev hdt ht_next hu_c4
        (fun t ht ↦ (hbd t ht).2.2.2.2)
      have h2 := norm_second_diff_second_deriv_le (f := u) (T := T)
        (t_prev := (j : ℝ) * dt) (dt := dt) (C₄ := C₄) ht_prev hdt ht_next hu_c4
        (fun t ht ↦ (hbd t ht).2.2.2.2)
      have h1' : ‖iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + dt) -
          ((dt ^ 2)⁻¹) • (u ((j : ℝ) * dt + 2 * dt) - (2 : ℝ) • u ((j : ℝ) * dt + dt) +
            u ((j : ℝ) * dt))‖ ≤ (C₄ / 3) * dt ^ 2 := by simpa only [norm_sub_rev] using h1
      calc ‖R_j‖
          ≤ ‖P_N _‖ + ‖β • P_N _‖ := norm_add_le _ _
        _ ≤ (C₄ / 3) * dt ^ 2 + β * (2 * C₄ * dt ^ 2) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
              exact add_le_add ((norm_projSNSobolev_le N _).trans h1')
                (mul_le_mul_of_nonneg_left ((norm_projSNSobolev_le N _).trans h2) hβ0)
        _ = C_R * dt ^ 2 := by dsimp only [C_R]; ring
    have hσ_tri : ((dt ^ 2)⁻¹) • (σ (j + 2) - (2 : ℝ) • σ (j + 1) + σ j) =
        β • L_N (σ (j + 2)) + (1 - 2 * β) • L_N (σ (j + 1)) + β • L_N (σ j) + R_j := by
      have htri := newmarkPeridynamic_trinomial hdt.ne' hseq j
      have ht1 : ((j + 1 : ℕ) : ℝ) * dt = (j : ℝ) * dt + dt := by push_cast; ring
      have ht2 : ((j + 2 : ℕ) : ℝ) * dt = (j : ℝ) * dt + 2 * dt := by push_cast; ring
      have hpde0 := hu_pde ((j : ℝ) * dt) ⟨ht_prev, by linarith⟩
      have hpde1 := hu_pde ((j : ℝ) * dt + dt) ⟨by linarith, by linarith⟩
      have hpde2 := hu_pde ((j : ℝ) * dt + 2 * dt) ⟨by linarith, ht_next⟩
      have hcomm (w : PeriodicSobolev 2 L 2) :
          L_N (P_N w) = P_N (linearPeridynamicCLM C hInt 2 w) :=
        discretePeridynamicCLM_projSNSobolev C hInt 2 N w
      have hlhs : ((dt ^ 2)⁻¹) • (σ (j + 2) - (2 : ℝ) • σ (j + 1) + σ j) =
          ((dt ^ 2)⁻¹) • (uSeq (j + 2) - (2 : ℝ) • uSeq (j + 1) + uSeq j) -
            P_N (((dt ^ 2)⁻¹) • (u ((j : ℝ) * dt + 2 * dt) -
              (2 : ℝ) • u ((j : ℝ) * dt + dt) + u ((j : ℝ) * dt))) := by
        simp only [σ, ht1, ht2, map_add, map_sub, map_smul, smul_add, smul_sub]; abel
      have hrhs : β • L_N (σ (j + 2)) + (1 - 2 * β) • L_N (σ (j + 1)) + β • L_N (σ j) =
          (β • L_N (uSeq (j + 2)) + (1 - 2 * β) • L_N (uSeq (j + 1)) + β • L_N (uSeq j)) -
            (β • P_N (iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + 2 * dt)) +
              (1 - 2 * β) • P_N (iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt + dt)) +
              β • P_N (iteratedDerivWithin 2 u (Set.Icc 0 T) ((j : ℝ) * dt))) := by
        dsimp only [σ]
        rw [ht1, ht2, map_sub, map_sub, map_sub, hcomm, hcomm, hcomm, ← hpde0, ← hpde1, ← hpde2,
          smul_sub, smul_sub, smul_sub]
        abel
      rw [hlhs, htri, hrhs]; dsimp only [R_j, L_N]
      simp only [map_add, map_sub, map_smul, smul_add, smul_sub]; module
    have hE_diff := newmarkDiscreteEnergy_sub_of_forced_trinomial hInt 2 N hdt.ne'
      (σ j) (σ (j + 1)) (σ (j + 2)) R_j hσ_tri
    have hnorm_diff : ‖σ (j + 1)‖ ^ 2 - ‖σ j‖ ^ 2 =
        dt * ⟪dt⁻¹ • (σ (j + 1) - σ j), (2 : ℝ) • σ j + dt • (dt⁻¹ • (σ (j + 1) - σ j))⟫_ℝ := by
      conv_lhs => lhs; rw [show σ (j + 1) = σ j + dt • (dt⁻¹ • (σ (j + 1) - σ j)) by
        rw [smul_inv_smul₀ hdt.ne']; abel]
      exact norm_add_smul_sq (σ j) (dt⁻¹ • (σ (j + 1) - σ j)) dt
    have hcs1 := inner_add_norm_le R_j (dt⁻¹ • (σ (j + 2) - σ (j + 1))) (dt⁻¹ • (σ (j + 1) - σ j))
      hR_norm (hψ_le_Φ (j + 1)) (hψ_le_Φ j)
    have hcs2 := inner_mul_two_add_smul_le hdt hdtT (dt⁻¹ • (σ (j + 1) - σ j)) (σ j)
      (hψ_le_Φ j) (hσ_le_Φ j)
    dsimp only [Φ]
    rw [show E_err (j + 1) + ‖σ (j + 1)‖ ^ 2 - (E_err j + ‖σ j‖ ^ 2) =
      (E_err (j + 1) - E_err j) + (‖σ (j + 1)‖ ^ 2 - ‖σ j‖ ^ 2) by ring,
      hE_diff, hnorm_diff, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hdt.le
  have hΦ_k1 := gronwall_quadratic_step_bound hT hdt hdt1 (by positivity) (by positivity)
    hΦ_nonneg hΦ0_le hsT hstep_Φ
  let R_grid := Real.sqrt ((C_Φ0 + C_R ^ 2 / (3 + T)) * Real.exp (2 * (3 + T) * T))
  have hR_nn : 0 ≤ R_grid := Real.sqrt_nonneg _
  have hdt4 : (dt ^ 2) ^ 2 = dt ^ 4 := by ring
  have hσ_k1 : ‖σ (k + 1)‖ ≤ R_grid * dt ^ 2 := by
    have hsq : ‖σ (k + 1)‖ ^ 2 ≤ (R_grid * dt ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hdt4]; exact (hσ_le_Φ (k + 1)).trans hΦ_k1
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg hR_nn (sq_nonneg dt)))
  have hψ_k1 : ‖dt⁻¹ • (σ (k + 2) - σ (k + 1))‖ ≤ R_grid * dt ^ 2 := by
    have hsq : ‖dt⁻¹ • (σ (k + 2) - σ (k + 1))‖ ^ 2 ≤ (R_grid * dt ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hdt4]; exact (hψ_le_Φ (k + 1)).trans hΦ_k1
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg hR_nn (sq_nonneg dt)))
  have hσ_k2 : ‖σ (k + 2)‖ ≤ B_grid * dt ^ 2 := by
    have heq : σ (k + 2) = σ (k + 1) + dt • (dt⁻¹ • (σ (k + 2) - σ (k + 1))) := by
      rw [smul_inv_smul₀ hdt.ne']; abel
    have hdt_psi : ‖dt • (dt⁻¹ • (σ (k + 2) - σ (k + 1)))‖ ≤
        dt * ‖dt⁻¹ • (σ (k + 2) - σ (k + 1))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
    have htri' : ‖σ (k + 2)‖ ≤ ‖σ (k + 1)‖ + ‖dt • (dt⁻¹ • (σ (k + 2) - σ (k + 1)))‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hprod : dt * ‖dt⁻¹ • (σ (k + 2) - σ (k + 1))‖ ≤ T * (R_grid * dt ^ 2) :=
      mul_le_mul hdtT hψ_k1 (norm_nonneg _) hT.le
    calc ‖σ (k + 2)‖ ≤ R_grid * dt ^ 2 + T * (R_grid * dt ^ 2) := by linarith
      _ = B_grid * dt ^ 2 := by dsimp only [B_grid, R_grid]; ring
  have hM_ge : B_grid ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  calc ‖uSeq (k + 2) - P_N (u (((k + 2 : ℕ) : ℝ) * dt))‖
      = ‖σ (k + 2)‖ := rfl
    _ ≤ B_grid * dt ^ 2 := hσ_k2
    _ ≤ M * dt ^ 2 := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg dt)
    _ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hM_pos.le

/-- **Lemma 4 (`\label{lm:normsigmas}`, `\eqref{eq:normsigmas}`) in $L^2(V)$**:
for `1 / 4 ≤ β ≤ 1 / 2`, `0 < dt`, and `u₀, v₀ ∈ PeriodicSobolev 2 L 2`, there exists `M > 0`
independent of `N ≥ 1` and `dt > 0` such that
`‖(uSeq s).val - (projSNSobolev N (u ((s : ℝ) * dt))).val‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2)`
for all `s : ℕ` with `(s : ℝ) * dt ≤ T`. -/
theorem lemma4_projection_error_L2 {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖(uSeq s).val - (projSNSobolev N (u ((s : ℝ) * dt))).val‖ ≤
            M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) := by
  obtain ⟨M, hM_pos, hH2⟩ := lemma4_projection_error_H2_of_H2_data hInt hNonneg hβ_lo hβ_hi hu
  refine ⟨M, hM_pos, fun {N} hN {dt} hdt {uSeq vSeq} hseq huSeq0 hvSeq0 s hsT ↦ ?_⟩
  rw [← PeriodicSobolev.val_sub]
  exact (PeriodicSobolev.norm_val_le _).trans (hH2 hN hdt hseq huSeq0 hvSeq0 s hsT)

/-- **Lemma 4 (`\label{lm:normsigmas}`, `\eqref{eq:normsigmas}`) in $H^2_p(V)$**:
for `1 / 4 ≤ β ≤ 1 / 2`, `0 < dt`, and `u₀, v₀ ∈ PeriodicSobolev 2 L 4`, there exists `M > 0`
independent of `N ≥ 1` and `dt > 0` such that
`‖uSeq s - projSNSobolev N (u ((s : ℝ) * dt))‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2)`
for all `s : ℕ` with `(s : ℝ) * dt ≤ T`. -/
theorem lemma4_projection_error_H2 {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 4} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T
      (PeriodicSobolev.toLower (by omega : 2 ≤ 4) u₀)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 4) v₀) u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N (PeriodicSobolev.toLower (by omega : 2 ≤ 4) u₀) →
        vSeq 0 = projSNSobolev N (PeriodicSobolev.toLower (by omega : 2 ≤ 4) v₀) →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖uSeq s - projSNSobolev N (u ((s : ℝ) * dt))‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) :=
  lemma4_projection_error_H2_of_H2_data hInt hNonneg hβ_lo hβ_hi hu

end Lemma4ProjectionError

/-! ### Part 4. Theorem 2 (`\label{th:tconv}`) — Counterexample & Fully Discrete Convergence -/

section Theorem2FullyDiscreteConvergence

/-- **Counterexample to $H^2_p(V)$ convergence under $H^2_p(V)$ initial data alone**
(`\label{th:tconv}`, `\eqref{eq:tdifference}`):
taking `C = 0`, `v₀ = 0`, and `u₀(x) = cos(2π (N + 1) x₁ / L) ∈ PeriodicSobolev 2 L 2` gives
`‖u 0 - uSeq 0‖ = ‖u₀‖ > 0` while `M * (L / N)^2 * ‖u₀‖ + M * dt^2 < ‖u₀‖` for large `N` and
small `dt`. -/
theorem exists_not_theorem2_H2_of_H2_data {L T : ℝ} [hL : Fact (0 < L)] (hT : 0 < T) :
    ¬ ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt → dt ≤ T →
      ∀ (u₀ v₀ : PeriodicSobolev 2 L 2) (u : ℝ → PeriodicSobolev 2 L 2)
        (uSeq vSeq : ℕ → PeriodicSobolev 2 L 2),
        IsLinearPeridynamicEvolution 0 (integrable_zero _ _ _) T u₀ v₀ u →
        IsNewmarkPeridynamicSeq 0 (integrable_zero _ _ _) 2 N (1 / 4) dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖u ((s : ℝ) * dt) - uSeq s‖ ≤
            M * (L / (N : ℝ)) ^ 2 * (‖u₀‖ + ‖v₀‖) + M * dt ^ 2 := by
  rintro ⟨M, hM, hbound⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.sqrt M * L)
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have hN_gt : 2 * Real.sqrt M * L < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
  let kHi : Fin 2 → ℤ := ![((N : ℤ) + 1), 0]
  have hkHi_notMem : kHi ∉ freqBox 2 N := by
    rw [mem_freqBox_iff]; push Not; exact ⟨0, fun _ ↦ by simp [kHi]⟩
  let u₀ : PeriodicSobolev 2 L 2 := cosModeSobolev 2 kHi
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 (cosModeSobolev_ne_zero 2 kHi)
  let dt : ℝ := min T (Real.sqrt (‖u₀‖ / (4 * M)))
  have hdt_pos : 0 < dt := lt_min hT (Real.sqrt_pos.2 (by positivity))
  have hL_zero : linearPeridynamicCLM (0 : UnitAddTorus (Fin 2) → ℝ)
      (integrable_zero (UnitAddTorus (Fin 2)) ℝ (periodicBoxMeasure 2 L)) 2 = 0 := by
    ext w : 1; apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_linearPeridynamicCLM, peridynamicSymbol_def,
        zero_apply, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic hL.out]; simp
    · rw [torusSinCoeff_linearPeridynamicCLM, peridynamicSymbol_def,
        zero_apply, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic hL.out]; simp
  have hproj_u0 : projSNSobolev N u₀ = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [val_projSNSobolev, torusCosCoeff_projSNL2, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic hL.out]
      by_cases hk : k ∈ freqBox 2 N
      · have hne1 : k ≠ kHi := fun h ↦ hkHi_notMem (h ▸ hk)
        have hne2 : k ≠ -kHi := fun h ↦ hkHi_notMem (by simpa [h] using neg_mem_freqBox_iff.2 hk)
        simp [hk, u₀, hne1, hne2]
      · simp [hk]
    · rw [val_projSNSobolev, torusSinCoeff_projSNL2, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic hL.out]
      by_cases hk : k ∈ freqBox 2 N <;> simp [hk, u₀]
  have hu_sol : IsLinearPeridynamicEvolution 0 (integrable_zero _ _ _) T u₀ 0 (fun _ ↦ u₀) := by
    rw [isLinearPeridynamicEvolution_def]
    refine ⟨hT, contDiffOn_const, rfl, ?_, fun t _ ↦ ?_⟩
    · rw [derivWithin_fun_const]; rfl
    · rw [iteratedDerivWithin_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        hL_zero, zero_apply]
  have hL0 : discretePeridynamicCLM (0 : UnitAddTorus (Fin 2) → ℝ)
      (integrable_zero _ _ _) 2 N (0 : PeriodicSobolev 2 L 2) = 0 :=
    map_zero _
  have hseq0 : IsNewmarkPeridynamicSeq 0 (integrable_zero _ _ _) 2 N (1 / 4) dt
      (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isNewmarkPeridynamicSeq_iff _ _ _ _ _ _ _ _).2 fun _ ↦ by rw [hL0]; simp
  have h0 := hbound hN1 hdt_pos (min_le_left _ _) u₀ 0 (fun _ ↦ u₀) (fun _ ↦ 0) (fun _ ↦ 0)
    hu_sol hseq0 hproj_u0.symm (by simp) 0 (by simp [hT.le])
  simp only [sub_zero, norm_zero, add_zero] at h0
  have hterm1 : M * (L / (N : ℝ)) ^ 2 * ‖u₀‖ ≤ (1 / 4) * ‖u₀‖ := by
    have hsq_gt := pow_lt_pow_left₀ hN_gt (mul_nonneg (by positivity) hL.out.le) (by decide : 2 ≠ 0)
    have hsq_eq : (2 * Real.sqrt M * L) ^ 2 = 4 * M * L ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]; ring
    rw [hsq_eq] at hsq_gt
    have h1 : M * (L / (N : ℝ)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hN_pos)]; linarith
    exact mul_le_mul_of_nonneg_right h1 hu₀_pos.le
  have hterm2 : M * dt ^ 2 ≤ (1 / 4) * ‖u₀‖ := by
    have hp := pow_le_pow_left₀ hdt_pos.le (min_le_right T (Real.sqrt (‖u₀‖ / (4 * M)))) 2
    rw [Real.sq_sqrt (by positivity)] at hp
    exact (mul_le_mul_of_nonneg_left hp hM.le).trans_eq (by field_simp [hM.ne'])
  linarith

private theorem combine_spatial_temporal_error {E : Type*} [NormedAddCommGroup E]
    (x y z : E) {M_mesh B M₄ L N dt : ℝ} (hMm : 0 ≤ M_mesh) (hB : 0 ≤ B)
    (h1 : ‖x - y‖ ≤ M_mesh * (L / N) ^ 2 * B)
    (h2 : ‖z - y‖ ≤ M₄ * ((L / N) ^ 2 + dt ^ 2)) :
    ‖x - z‖ ≤ (M_mesh * B + M₄) * ((L / N) ^ 2 + dt ^ 2) := by
  have h1' : M_mesh * (L / N) ^ 2 * B ≤ (M_mesh * B) * ((L / N) ^ 2 + dt ^ 2) := by
    calc M_mesh * (L / N) ^ 2 * B = (M_mesh * B) * (L / N) ^ 2 := by ring
      _ ≤ (M_mesh * B) * ((L / N) ^ 2 + dt ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg dt)) (mul_nonneg hMm hB)
  have htri := norm_sub_le (x - y) (z - y)
  rw [show x - z = (x - y) - (z - y) by abel]
  linarith

/-- **Repaired Theorem 2 (`\label{th:tconv}`, `\eqref{eq:tdifference}`) in $L^2(V)$**:
for `1 / 4 ≤ β ≤ 1 / 2`, `1 ≤ N`, `0 < dt`, and `u₀, v₀ ∈ PeriodicSobolev 2 L 2`, there exists
`M > 0` independent of `N` and `dt` such that for all `s : ℕ` with `(s : ℝ) * dt ≤ T`,
`‖(u ((s : ℝ) * dt)).val - (uSeq s).val‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2)`. -/
theorem theorem2_fullyDiscrete_convergence_L2 {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 2} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T u₀ v₀ u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N u₀ → vSeq 0 = projSNSobolev N v₀ →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖(u ((s : ℝ) * dt)).val - (uSeq s).val‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) := by
  obtain ⟨M₄, hM₄_pos, hlem4⟩ := lemma4_projection_error_L2 hInt hNonneg hβ_lo hβ_hi hu
  obtain ⟨_, M_mesh, _, hMm_pos, hproj⟩ :=
    exists_norm_sub_projSNSobolev_le (d := 2) (L := L) (hm := (by omega : 0 ≤ 2))
  have hbd := norm_bound_of_isLinearPeridynamicEvolution hu
  have hu' := hu; rw [isLinearPeridynamicEvolution_def] at hu'
  rcases hu' with ⟨hT, -, -, -, -⟩
  let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  let B₀ : ℝ := (‖u₀‖ + ‖v₀‖) * Real.exp ((1 + 2 * γ) * T)
  refine ⟨M_mesh * B₀ + M₄, by positivity,
    fun {N} hN {dt} hdt {uSeq vSeq} hseq huSeq0 hvSeq0 s hsT ↦ ?_⟩
  let t_s : ℝ := (s : ℝ) * dt
  have ht_s_mem : t_s ∈ Set.Icc 0 T := ⟨by positivity, hsT⟩
  have h1 : ‖(u t_s).val - (projSNSobolev N (u t_s)).val‖ ≤ M_mesh * (L / (N : ℝ)) ^ 2 * B₀ := by
    rw [← PeriodicSobolev.val_sub, ← show
      ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (u t_s) -
        projSNSobolev N (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (u t_s))‖ =
        ‖((u t_s) - projSNSobolev N (u t_s)).val‖ by
      rw [← toLower_projSNSobolev, ← map_sub, PeriodicSobolev.norm_zero_order,
        PeriodicSobolev.toL2_apply, PeriodicSobolev.val_toLower]]
    exact (hproj hN (u t_s)).2.trans
      (mul_le_mul_of_nonneg_left (hbd t_s ht_s_mem).1 (mul_nonneg hMm_pos.le (sq_nonneg _)))
  exact combine_spatial_temporal_error (u t_s).val (projSNSobolev N (u t_s)).val (uSeq s).val
    hMm_pos.le (by positivity) h1 (hlem4 hN hdt hseq huSeq0 hvSeq0 s hsT)

/-- **Repaired Theorem 2 (`\label{th:tconv}`, `\eqref{eq:tdifference}`) in $H^2_p(V)$**:
for `1 / 4 ≤ β ≤ 1 / 2`, `1 ≤ N`, `0 < dt`, and `u₀, v₀ ∈ PeriodicSobolev 2 L 4`, there exists
`M > 0` independent of `N` and `dt` such that for all `s : ℕ` with `(s : ℝ) * dt ≤ T`,
`‖u ((s : ℝ) * dt) - uSeq s‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2)`. -/
theorem theorem2_fullyDiscrete_convergence_H2 {L T : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) {β : ℝ} (hβ_lo : 1 / 4 ≤ β) (hβ_hi : β ≤ 1 / 2)
    {u₀ v₀ : PeriodicSobolev 2 L 4} {u : ℝ → PeriodicSobolev 2 L 2}
    (hu : IsLinearPeridynamicEvolution C hInt T
      (PeriodicSobolev.toLower (by omega : 2 ≤ 4) u₀)
      (PeriodicSobolev.toLower (by omega : 2 ≤ 4) v₀) u) :
    ∃ M > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {dt : ℝ}, 0 < dt →
      ∀ {uSeq vSeq : ℕ → PeriodicSobolev 2 L 2},
        IsNewmarkPeridynamicSeq C hInt 2 N β dt uSeq vSeq →
        uSeq 0 = projSNSobolev N (PeriodicSobolev.toLower (by omega : 2 ≤ 4) u₀) →
        vSeq 0 = projSNSobolev N (PeriodicSobolev.toLower (by omega : 2 ≤ 4) v₀) →
        ∀ s : ℕ, (s : ℝ) * dt ≤ T →
          ‖u ((s : ℝ) * dt) - uSeq s‖ ≤ M * ((L / (N : ℝ)) ^ 2 + dt ^ 2) := by
  have hu' := hu; rw [isLinearPeridynamicEvolution_def] at hu'
  have hT : 0 < T := hu'.1
  obtain ⟨u₄, -, -, -, -, hu₄_bd, hu₄_sol⟩ :=
    exists_isLinearPeridynamicEvolution_of_sobolev C hInt hT (by omega : 2 ≤ 4) u₀ v₀
  have hu_eq := eq_of_isLinearPeridynamicEvolution hu₄_sol hu
  obtain ⟨M₄, hM₄_pos, hlem4⟩ := lemma4_projection_error_H2 hInt hNonneg hβ_lo hβ_hi hu
  obtain ⟨_, M_mesh, _, hMm_pos, hproj⟩ :=
    exists_norm_sub_projSNSobolev_le (d := 2) (L := L) (hm := (by omega : 2 ≤ 4))
  let γ : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  let B₄ : ℝ := (‖u₀‖ + ‖v₀‖) * Real.exp ((1 + 2 * γ) * T)
  refine ⟨M_mesh * B₄ + M₄, by positivity,
    fun {N} hN {dt} hdt {uSeq vSeq} hseq huSeq0 hvSeq0 s hsT ↦ ?_⟩
  let t_s : ℝ := (s : ℝ) * dt
  have ht_s_mem : t_s ∈ Set.Icc 0 T := ⟨by positivity, hsT⟩
  have h1 : ‖u t_s - projSNSobolev N (u t_s)‖ ≤ M_mesh * (L / (N : ℝ)) ^ 2 * B₄ := by
    rw [← hu_eq t_s ht_s_mem]
    exact (hproj hN (u₄ t_s)).2.trans
      (mul_le_mul_of_nonneg_left (hu₄_bd t_s ht_s_mem) (mul_nonneg hMm_pos.le (sq_nonneg _)))
  exact combine_spatial_temporal_error (u t_s) (projSNSobolev N (u t_s)) (uSeq s)
    hMm_pos.le (by positivity) h1 (hlem4 hN hdt hseq huSeq0 hvSeq0 s hsT)

end Theorem2FullyDiscreteConvergence

/-! ### Part 5. Concrete 2D Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- **Concrete 2D joint non-vacuity witness** (`arXiv:2102.06485v1`, Section 4.1 parameters):
on the unit square $[0, 1]^2$ (`L = 1`) with horizon `δ = 1 / 5`, micromodulus
`C = tentMicromodulus 1 (1 / 5)`, odd power `r = 3`, Newmark parameter `β = 1 / 4`, time step
`dt = 1 / 10`, spectral cutoff `N = 4`, non-constant initial displacement `u₀(x) = cos(2π x₁)`,
and `v₀ = 0`, there simultaneously exist:
1. a Euclidean horizon-cutoff micromodulus `C_eucl` satisfying `IsMicromodulus (1 / 5) C_eucl` and
   agreeing with `tentMicromodulus 1 (1 / 5) ∘ laminaTorusChart 0 1` on the horizon ball;
2. `Odd 3`;
3. a fully discrete Newmark-$\beta$ trajectory `(uSeq, vSeq)` with `uSeq 0 = P_4 u₀`,
   `vSeq 0 = P_4 v₀`, and `uSeq 0 ≠ uSeq 1`; and
4. a continuous linear peridynamic evolution `u` on `[0, 1]` with `u 0 ≠ u (1 / 10)`. -/
theorem joint_nonvacuity_witness_2d :
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let C_torus := tentMicromodulus 1 (1 / 5)
    let hInt := integrable_tentMicromodulus 1 (1 / 5)
    ∃ (C_eucl : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u₀ : PeriodicSobolev 2 1 2)
      (uSeq vSeq : ℕ → PeriodicSobolev 2 1 2)
      (u : ℝ → PeriodicSobolev 2 1 2),
      u₀ ≠ 0 ∧
      IsMicromodulus (1 / 5) C_eucl ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ≤ 1 / 5 →
        C_eucl ξ = C_torus (laminaTorusChart 0 1 ξ)) ∧
      Odd (3 : ℕ) ∧
      IsNewmarkPeridynamicSeq C_torus hInt 2 4 (1 / 4) (1 / 10) uSeq vSeq ∧
      uSeq 0 = projSNSobolev 4 u₀ ∧
      vSeq 0 = projSNSobolev 4 0 ∧
      uSeq 0 ≠ uSeq 1 ∧
      IsLinearPeridynamicEvolution C_torus hInt 1 u₀ 0 u ∧
      u 0 ≠ u (1 / 10) := by
  intro _
  let C_torus := tentMicromodulus 1 (1 / 5)
  let hInt := integrable_tentMicromodulus 1 (1 / 5)
  let k₁₀ : Fin 2 → ℤ := ![1, 0]
  let u₀ : PeriodicSobolev 2 1 2 := cosModeSobolev (L := 1) 2 k₁₀
  have hu₀_ne : u₀ ≠ 0 := cosModeSobolev_ne_zero (L := 1) 2 k₁₀
  have hk₁₀_ne0 : k₁₀ ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k₁₀] at this
  have hk₁₀_mem : k₁₀ ∈ freqBox 2 4 := by
    rw [mem_freqBox_iff]; intro i; fin_cases i <;> simp [k₁₀]
  have hproj_u0 : projSNSobolev 4 u₀ = u₀ := by
    rw [← memTrigPoly_iff_projSNSobolev_eq, memTrigPoly_iff]
    intro k hk
    have h1 : k ≠ k₁₀ := fun h ↦ hk (h ▸ hk₁₀_mem)
    have h2 : k ≠ -k₁₀ := fun h ↦ hk (by simpa [h] using neg_mem_freqBox_iff.2 hk₁₀_mem)
    simp [u₀, h1, h2]
  let C_eucl : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    if ‖ξ‖ ≤ 1 / 5 then C_torus (laminaTorusChart 0 1 ξ) else 0
  have hC_micro : IsMicromodulus (1 / 5) C_eucl := by
    rw [isMicromodulus_iff]
    refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · dsimp only [C_eucl]; split_ifs
      · exact tentMicromodulus_nonneg 1 (1 / 5) _
      · exact le_rfl
    · have hchart : laminaTorusChart 0 1 (-ξ) = -laminaTorusChart 0 1 ξ := by
        ext i; simp [laminaTorusChart_apply]
      dsimp only [C_eucl, C_torus]; rw [norm_neg, hchart, tentMicromodulus_neg]
    · dsimp only [C_eucl]; rw [ite_eq_right_iff]; intro hle; linarith
  have hC_agree : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ≤ 1 / 5 →
      C_eucl ξ = C_torus (laminaTorusChart 0 1 ξ) := fun ξ hξ ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  obtain ⟨⟨uSeq, vSeq⟩, ⟨hseq, huSeq0, hvSeq0⟩, _⟩ :=
    existsUnique_newmarkPeridynamicSeq C_torus hInt (tentMicromodulus_nonneg 1 (1 / 5))
      2 4 (by norm_num : (0 : ℝ) ≤ 1 / 4) (1 / 10) (projSNSobolev 4 u₀) (projSNSobolev 4 0)
  dsimp only at huSeq0 hvSeq0
  let lam : ℝ := -peridynamicSymbol 1 C_torus k₁₀
  have hlam_pos : 0 < lam :=
    neg_peridynamicSymbol_tentMicromodulus_pos zero_lt_one (by norm_num) hk₁₀_ne0
  have hLN_u0 : discretePeridynamicCLM C_torus hInt 2 4 u₀ = (-lam) • u₀ := by
    rw [discretePeridynamicCLM_apply, linearPeridynamicCLM_cosModeSobolev, map_smul, hproj_u0]
    simp [lam]
  have huSeq1_ne : uSeq 0 ≠ uSeq 1 := by
    have h0u :=
      ((isNewmarkPeridynamicSeq_iff C_torus hInt 2 4 (1 / 4) (1 / 10) uSeq vSeq).1 hseq 0).1
    rw [huSeq0, hvSeq0, hproj_u0, map_zero, smul_zero, add_zero] at h0u
    intro heq
    rw [huSeq0, hproj_u0] at heq
    rw [← heq, hLN_u0, smul_smul, smul_smul, ← add_smul, smul_smul] at h0u
    have hsc : ((1 / 10 : ℝ) ^ 2 * ((1 / 2 - 1 / 4) * -lam + (1 / 4) * -lam)) • u₀ = 0 :=
      add_eq_left.1 h0u.symm
    rcases smul_eq_zero.1 hsc with hc | hu0'
    · linarith
    · exact absurd hu0' hu₀_ne
  let freq : ℝ := Real.sqrt lam
  have hfreq_pos : 0 < freq := Real.sqrt_pos.2 hlam_pos
  let u : ℝ → PeriodicSobolev 2 1 2 := fun t ↦ Real.cos (freq * t) • u₀
  have hu_sol : IsLinearPeridynamicEvolution C_torus hInt 1 u₀ 0 u :=
    isLinearPeridynamicEvolution_cosMode zero_lt_one C_torus hInt k₁₀ hlam_pos
  have hu_ne : u 0 ≠ u (1 / 10) := by
    intro heq
    have hcos_eq : Real.cos (freq * (1 / 10)) = 1 := by
      have hsc : (Real.cos (freq * (1 / 10)) - 1) • u₀ = 0 := by
        rw [sub_smul, one_smul]; dsimp only [u] at heq; simp only [mul_zero, Real.cos_zero,
          one_smul] at heq; exact sub_eq_zero.2 heq.symm
      rcases smul_eq_zero.1 hsc with hc | hu0'
      · linarith
      · exact absurd hu0' hu₀_ne
    have hlam_le : lam ≤ 2 / 25 := by
      have h1 := (peridynamicSymbol_bounds_of_nonneg hInt (tentMicromodulus_nonneg 1 (1 / 5)) k₁₀).1
      have h2 : ∫ z, C_torus z ∂(periodicBoxMeasure 2 1) ≤ 1 / 25 := by
        rw [integral_periodicBoxMeasure_real zero_le_one, one_pow, one_mul]
        calc ∫ z : UnitAddTorus (Fin 2), C_torus z
            ≤ ∫ _ : UnitAddTorus (Fin 2), (1 / 25 : ℝ) :=
              integral_mono_of_nonneg (Eventually.of_forall (tentMicromodulus_nonneg 1 (1 / 5)))
                (integrable_const _) (Eventually.of_forall fun z ↦ by
                  dsimp only [C_torus]; rw [tentMicromodulus_def]
                  exact max_le (by norm_num) (by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]))
          _ = 1 / 25 := by simp
      dsimp only [lam]; linarith
    have hfreq_lt1 : freq < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlam_pos.le (by linarith)
    have hsin : 0 < Real.sin ((freq * (1 / 10)) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    have hc := Real.cos_two_mul ((freq * (1 / 10)) / 2)
    rw [show 2 * ((freq * (1 / 10)) / 2) = freq * (1 / 10) by ring] at hc
    nlinarith [Real.sin_sq_add_cos_sq (freq * (1 / 10) / 2), sq_pos_of_ne_zero hsin.ne']
  exact ⟨C_eucl, u₀, uSeq, vSeq, u, hu₀_ne, hC_micro, hC_agree, by decide, hseq, huSeq0, hvSeq0,
    huSeq1_ne, hu_sol, hu_ne⟩

end JointNonVacuityWitness

end Papers.arxiv_2102_06485
